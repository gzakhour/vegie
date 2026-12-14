use std::collections::{BTreeMap, BTreeSet};

use crate::lang::ast::{Expr, Pattern, IdentId, VarId};
use crate::lang::order::{StructuralOrd, lex_decreasing};

type Env = BTreeMap<VarId, (usize, StructuralOrd)>;

pub enum TerminationError {
  ArityMismatch(IdentId, IdentId),
  NotDecreasing(IdentId, IdentId),
}

fn callees(e: &Expr, out: &mut BTreeSet<IdentId>) {//{{{
  match e {
    Expr::Var(_) => {},
    Expr::Cons(_, args) => for a in args { callees(a, out) },
    Expr::App(f, args) => {
      out.insert(*f);
      for a in args { callees(a, out) }
    },
    Expr::Case(scrutinee, arms) => {
      callees(scrutinee, out);
      for (_, body) in arms { callees(body, out) }
    },
  }
}//}}}

pub fn reachable(f: IdentId, defs: &BTreeMap<IdentId, (Vec<VarId>, Expr)>) -> BTreeSet<IdentId> {//{{{
  let mut seen = BTreeSet::new();
  let mut stack = vec![ f ];
  while let Some(g) = stack.pop() {
    let Some((_, body)) = defs.get(&g) else { continue };
    let mut next = BTreeSet::new();
    callees(body, &mut next);
    for h in next {
      if seen.insert(h) { stack.push(h); }
    }
  }
  seen
}//}}}

fn bind_pattern(pat: &Pattern, info: Option<(usize, StructuralOrd)>, nested: bool, env: &mut Env, saved: &mut Vec<(VarId, Option<(usize, StructuralOrd)>)>) {//{{{
  match pat {
    Pattern::Var(x) => {
      saved.push((*x, env.get(x).copied()));
      match info {
        Some((i, ord)) => { env.insert(*x, (i, if nested { StructuralOrd::LE } else { ord })); }
        None => { env.remove(x); }
      }
    },
    Pattern::App(_, args) => {
      for a in args { bind_pattern(a, info, true, env, saved); }
    },
  }
}//}}}

fn decreasing(args: &Vec<Expr>, env: &Env) -> bool {//{{{
  lex_decreasing(args.iter().enumerate().map(|(k, a)| match a {
    Expr::Var(x) => env.get(x).filter(|(i, _)| *i == k).map(|(_, ord)| *ord).unwrap_or(StructuralOrd::UNKNOWN),
    _ => StructuralOrd::UNKNOWN,
  }))
}//}}}

fn check_body(caller: IdentId, e: &Expr, scc: &BTreeSet<IdentId>, env: &mut Env) -> Result<(), TerminationError> {//{{{
  match e {
    Expr::Var(_) => Ok(()),
    Expr::Cons(_, args) => {
      for a in args { check_body(caller, a, scc, env)?; }
      Ok(())
    },
    Expr::App(f, args) => {
      for a in args { check_body(caller, a, scc, env)?; }
      if scc.contains(f) && !decreasing(args, env) {
        return Err(TerminationError::NotDecreasing(caller, *f));
      }
      Ok(())
    },
    Expr::Case(scrutinee, arms) => {
      check_body(caller, scrutinee, scc, env)?;
      let info = match scrutinee.as_ref() {
        Expr::Var(x) => env.get(x).copied(),
        _ => None,
      };
      for (pat, body) in arms {
        let mut saved = vec![];
        bind_pattern(pat, info, false, env, &mut saved);
        let result = check_body(caller, body, scc, env);
        for (x, old) in saved.into_iter().rev() {
          match old {
            Some(v) => { env.insert(x, v); }
            None => { env.remove(&x); }
          }
        }
        result?;
      }
      Ok(())
    },
  }
}//}}}

pub fn check(f: IdentId, defs: &BTreeMap<IdentId, (Vec<VarId>, Expr)>) -> Result<(), TerminationError> {//{{{
  let scc: BTreeSet<IdentId> = reachable(f, defs).into_iter()
    .filter(|g| defs.contains_key(g) && reachable(*g, defs).contains(&f))
    .collect();

  for g in &scc {
    for h in &scc {
      if defs[g].0.len() != defs[h].0.len() {
        return Err(TerminationError::ArityMismatch(*g, *h));
      }
    }
  }

  for g in &scc {
    let (params, body) = &defs[g];
    let mut env: Env = params.iter().enumerate().map(|(i, x)| (*x, (i, StructuralOrd::EQ))).collect();
    check_body(*g, body, &scc, &mut env)?;
  }

  Ok(())
}//}}}
