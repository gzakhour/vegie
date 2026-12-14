(datatype nat zero (succ nat))
(datatype bool true false)

(type even (nat) bool)
(type odd (nat) bool)

(def even (?x) (case ?x
  (zero true)
  ((succ ?x) (odd ?x))))

(def odd (?x) (case ?x
  (zero false)
  ((succ ?x) (even ?x))))

(theorem even_plus_2 ((?x nat))
  (even (succ (succ ?x)))
  (even ?x))
