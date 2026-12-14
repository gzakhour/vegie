(datatype nat zero (succ nat))

(type g (nat) nat)
(def g (?x) zero)

(type f (nat) nat)
(def f (?x) (case ?x
  (zero zero)
  ((succ ?a) (g ?a))))

(theorem f_is_zero ((?x nat))
  (f ?x)
  zero)

(type h (nat) nat)
(def h (?x) (case ?x
  (zero zero)
  ((succ ?a) (h ?a))))

(type k (nat) nat)
(def k (?x) (case ?x
  (zero zero)
  ((succ ?a) (h ?a))))

(theorem k_is_zero ((?x nat))
  (k ?x)
  zero)
