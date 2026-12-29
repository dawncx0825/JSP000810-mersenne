import JSP810

open Filter

example : Tendsto (fun n : ℕ ↦ (Nat.maxPrimeFac (2 ^ n - 1) : ℝ) / n) atTop atTop :=
  Erdos977.erdos_977

#print axioms OAI.NumberTheory.ABC.abc.variants.lt_constant_mul
#print axioms Erdos977.erdos_977
