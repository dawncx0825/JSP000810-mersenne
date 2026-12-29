import JSP810.Estimate

/-! The radical of the triple and the passage to a limit. -/
namespace JSP810
open Finset Filter Real

lemma adjacent {n : ℕ} (hn : 0 < n) : Nat.Coprime (2^n - 1) (2^n) := by
  have h : 1 + (2^n - 1) = 2^n := by have := mersenne_pos hn; omega
  have hc := Nat.coprime_add_self_right.mpr (Nat.coprime_one_right (2^n - 1))
  rw [h] at hc
  exact hc

lemma triple {n : ℕ} (hn : 0 < n) :
    ({1, 2^n - 1, 2^n} : Set ℕ).Pairwise Nat.Coprime := by
  intro x hx y hy hne
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | exact (hne rfl).elim | exact Nat.coprime_one_left _ | exact Nat.coprime_one_right _
          | exact adjacent hn | exact (adjacent hn).symm

lemma radical_bound {n C : ℕ} (hn : 0 < n) (hcn : C ≤ n)
    (hmax : (2^n - 1).maxPrimeFac ≤ C * n) :
    (1 * (2^n - 1) * 2^n).primeFactors.prod id ≤
      2 * n^(2 * #(2^n - 1).primeFactors) := by
  rw [one_mul, (adjacent hn).primeFactors_mul,
    prod_union (adjacent hn).disjoint_primeFactors,
    Nat.primeFactors_prime_pow hn.ne' Nat.prime_two, prod_singleton, mul_comm, pow_mul,
    ← prod_const]
  apply Nat.mul_le_mul_left
  apply Finset.prod_le_prod
  intro p hp
  exact (Nat.le_maxPrimeFac (mersenne_pos hn).ne' (Nat.prime_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hp)).trans (hmax.trans (by rw [sq]; exact Nat.mul_le_mul_right n hcn))

lemma log_lower {n C : ℕ} {K : ℝ} (hn : 0 < n) (hcn : C ≤ n) (hk : 0 < K)
    (hmax : (2^n - 1).maxPrimeFac ≤ C * n)
    (h : (2 : ℝ)^n < K * (((1 * (2^n - 1) * 2^n).primeFactors.prod id : ℕ) : ℝ)^2) :
    n * log 2 < log K + 2 * log 2 + 4 * (#(2^n - 1).primeFactors : ℝ) * log n := by
  have hrad : (((1 * (2^n - 1) * 2^n).primeFactors.prod id : ℕ) : ℝ) ≤
      2 * (n : ℝ)^(2 * #(2^n - 1).primeFactors) := by
    exact_mod_cast radical_bound hn hcn hmax
  have h' : (2 : ℝ)^n < K * (2 * (n : ℝ)^(2 * #(2^n - 1).primeFactors))^2 :=
    h.trans_le (by gcongr)
  have hlog := Real.log_lt_log (by positivity) h'
  rw [Real.log_pow, Real.log_mul hk.ne' (by positivity), Real.log_pow,
    Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog
  push_cast at hlog
  linarith

theorem ratio_limit {K : ℝ} (hk : 0 < K)
    (lower : ∀ n : ℕ, 0 < n →
      (2 : ℝ)^n < K * (((1 * (2^n - 1) * 2^n).primeFactors.prod id : ℕ) : ℝ)^2) :
    Tendsto (fun n : ℕ ↦ (Nat.maxPrimeFac (2^n - 1) : ℝ) / n) atTop atTop := by
  apply tendsto_atTop.2
  intro a
  obtain ⟨C, hC⟩ := exists_nat_gt (max a 0)
  have hc : 0 < C := by exact_mod_cast (lt_of_le_of_lt (le_max_right a 0) hC)
  filter_upwards [eventually_ge_atTop C, eventually_bound hc K] with n hcn hu
  have hn := lt_of_lt_of_le hc hcn
  have hbig : C * n < (2^n - 1).maxPrimeFac := by
    by_contra! h
    exact (log_lower hn hcn hk h (lower n hn)).not_ge (hu h)
  apply le_trans ((le_max_left a 0).trans hC.le)
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < n)).mpr
  exact_mod_cast hbig.le

end JSP810
