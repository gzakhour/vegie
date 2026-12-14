#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum StructuralOrd {
  UNKNOWN, EQ, LE
}

pub fn lex_decreasing(ords: impl IntoIterator<Item = StructuralOrd>) -> bool {//{{{
  for ord in ords {
    match ord {
      StructuralOrd::EQ => continue,
      StructuralOrd::LE => return true,
      StructuralOrd::UNKNOWN => return false,
    }
  }
  false
}//}}}
