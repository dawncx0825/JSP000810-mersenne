import JSP810.Growth
import OAI.NumberTheory.ABC.Main

/-!
# The greatest prime factor of a Mersenne number

The target is the main question in Erdős Problem 977. The only input beyond
Mathlib is the constant-multiple form of abc proved by the OAI library.
-/

open Filter
open OAI.NumberTheory.ABC

namespace Erdos977

/-- The ratio tends to infinity along all natural exponents. -/
theorem erdos_977 :
    Tendsto (fun n : ℕ ↦ (Nat.maxPrimeFac (2 ^ n - 1) : ℝ) / n) atTop atTop := by
  obtain ⟨K, hK⟩ := abc.variants.lt_constant_mul 1 (by norm_num)
  apply JSP810.ratio_limit (K := max K 1) (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  intro n hn
  have hm := JSP810.mersenne_pos hn
  have habc := hK 1 (2^n - 1) (2^n) zero_lt_one hm (by positivity)
    (JSP810.triple hn) (by omega)
  rw [show (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    Nat.cast_pow, Nat.cast_ofNat] at habc
  exact habc.trans_le (mul_le_mul_of_nonneg_right (le_max_left K 1) (sq_nonneg _))

end Erdos977
