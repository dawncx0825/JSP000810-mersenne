import JSP810.Orders
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A uniform bound for the logarithm under a linear cap on the prime factors. -/
namespace JSP810
open Finset Filter Real

private lemma divisor_real {n : ℕ} (hn : 0 < n) :
    (#n.divisors : ℝ) ≤ 64^8 * (n : ℝ) ^ (1/3 : ℝ) := by
  apply le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) (by positivity)
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ n),
    show (1/3 : ℝ) * (↑(3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  have h : (#n.divisors : ℝ)^3 ≤ 64^8 * (n : ℝ) := by exact_mod_cast divisor_bound hn
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

private lemma count_real {n C : ℕ} (hn : 0 < n) (hc : 0 < C)
    (hmax : (2^n - 1).maxPrimeFac ≤ C * n) :
    (#(2^n - 1).primeFactors : ℝ) ≤ (2 * 64^8 * C : ℝ) * (n : ℝ)^(5/6 : ℝ) := by
  have h₁ : (n.sqrt : ℝ) ≤ √(n : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact_mod_cast Nat.sqrt_le n
  have h₂ : (1 : ℝ) ≤ √(n : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    rw [one_pow]
    exact_mod_cast hn
  have hs : (n.sqrt : ℝ) + 1 ≤ 2 * (n : ℝ) ^ (1/2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    linarith
  calc
    _ ≤ (#n.divisors : ℝ) * (C * ((n.sqrt : ℝ) + 1)) := by
      exact_mod_cast factor_count hn hc hmax
    _ ≤ 64^8 * (n : ℝ)^(1/3 : ℝ) * (C * (2 * (n : ℝ) ^ (1/2 : ℝ))) := by
      gcongr
      exact divisor_real hn
    _ = _ := by
      rw [show (5/6 : ℝ) = 1/3 + 1/2 by norm_num, Real.rpow_add (by positivity : (0 : ℝ) < n)]
      ring

theorem eventually_bound {C : ℕ} (hc : 0 < C) (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, (2^n - 1).maxPrimeFac ≤ C*n →
      log K + 2 * log 2 + 4 * (#(2^n - 1).primeFactors : ℝ) * log n ≤ n * log 2 := by
  let B : ℝ := 2 * 64^8 * C
  have hb : 0 < B := by unfold B; positivity
  have ht : 0 < log 2 := Real.log_pos (by norm_num)
  have hlog := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1/6 by norm_num)).bound
    (show 0 < log 2 / (8*B) by positivity)
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hlog,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop ((log K + 2 * log 2) / (log 2 / 2)))] with n hn hl hk
  intro hmax
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) := by linarith
  have hln := Real.log_nonneg hn'
  simp only [Real.norm_eq_abs, abs_of_nonneg hln,
    abs_of_nonneg (Real.rpow_nonneg hp.le _)] at hl
  have hr : (#(2^n - 1).primeFactors : ℝ) ≤ B * (n : ℝ) ^ (5/6 : ℝ) :=
    count_real hn hc hmax
  have hhalf : 4 * (#(2^n - 1).primeFactors : ℝ) * log n ≤ (n : ℝ) * log 2 / 2 := by
    calc
      _ ≤ 4 * (B * (n : ℝ) ^ (5/6 : ℝ)) *
          (log 2 / (8 * B) * (n : ℝ) ^ (1/6 : ℝ)) := by gcongr
      _ = log 2 / 2 * ((n : ℝ) ^ (5/6 : ℝ) * (n : ℝ) ^ (1/6 : ℝ)) := by
          field_simp
          norm_num
      _ = _ := by
        rw [← Real.rpow_add hp, show (5/6 : ℝ) + 1/6 = 1 by norm_num, Real.rpow_one]
        ring
  have hconst := (div_le_iff₀ (by positivity : 0 < log 2 / 2)).mp hk
  linarith

end JSP810
