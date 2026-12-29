import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.MaxPrimeFac
import Mathlib.Data.Nat.Squarefree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! Counting distinct prime factors by the multiplicative order of two. -/
namespace JSP810
open Finset

private lemma small_factor (a : ℕ) : (a + 1)^3 ≤ 64 * 2^a := by
  induction a with
  | zero => norm_num
  | succ a ih =>
    by_cases ha : a < 3
    · interval_cases a <;> norm_num
    have h : (a + 1 + 1)^3 ≤ 2 * (a + 1)^3 := by
      obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ a by omega)
      nlinarith [Nat.zero_le (b^3), Nat.zero_le (b^2)]
    rw [pow_succ (2 : ℕ)]
    exact h.trans ((Nat.mul_le_mul_left 2 ih).trans_eq (by ring))

lemma divisor_bound {n : ℕ} (hn : 0 < n) : #n.divisors ^ 3 ≤ 64^8 * n := by
  rw [Nat.card_divisors hn.ne', ← prod_pow]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (if p < 8 then 64 else 1) * p ^ n.factorization p := by
      refine prod_le_prod fun p hp => ?_
      split_ifs with h
      · exact (small_factor _).trans (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le _))
      rw [one_mul]
      calc
        _ ≤ (2 ^ n.factorization p) ^ 3 :=
          Nat.pow_le_pow_left Nat.lt_two_pow_self _
        _ = 8 ^ n.factorization p := by rw [← pow_mul, mul_comm, pow_mul]; rfl
        _ ≤ _ := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := by
      rw [prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hn.ne',
        ← prod_filter, prod_const]
      have hsub : {p ∈ n.primeFactors | p < 8} ⊆ range 8 :=
        fun p hp => mem_range.mpr (mem_filter.mp hp).2
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
        ((card_le_card hsub).trans_eq (card_range 8)))

noncomputable def ord (p : ℕ) := orderOf (2 : ZMod p)

lemma mersenne_pos {n : ℕ} (hn : 0 < n) : 0 < 2 ^ n - 1 := by
  have : n < 2 ^ n := Nat.lt_two_pow_self
  omega

private lemma pow_mod (p n : ℕ) : (2 : ZMod p)^n = 1 ↔ p ∣ 2^n - 1 := by
  rw [← Nat.modEq_iff_dvd' (one_le_pow₀ (by decide : (1 : ℕ) ≤ 2)),
    ← ZMod.natCast_eq_natCast_iff]
  simp [eq_comm]

private lemma ord_data {n p : ℕ} (hn : 0 < n) (hp : p ∈ (2^n - 1).primeFactors) :
    ord p ∈ n.divisors ∧ ord p ∣ p - 1 := by
  have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  have h := (pow_mod p n).mpr (Nat.dvd_of_mem_primeFactors hp)
  have hne : (2 : ZMod p) ≠ 0 := by
    intro hz
    rw [hz, zero_pow hn.ne'] at h
    exact zero_ne_one h
  exact ⟨Nat.mem_divisors.mpr ⟨orderOf_dvd_of_pow_eq_one h, hn.ne'⟩,
    ZMod.orderOf_dvd_card_sub_one hne⟩

private lemma small_group {n d : ℕ} (hd : 0 < d) :
    #{p ∈ (2^n - 1).primeFactors | ord p = d} ≤ d := by
  let s : Finset ℕ := {p ∈ (2^n - 1).primeFactors | ord p = d}
  have hsub : s ⊆ (2^d - 1).primeFactors := by
    intro p hp
    obtain ⟨hp, he⟩ := mem_filter.mp hp
    refine Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, ?_,
      (mersenne_pos hd).ne'⟩
    rw [← pow_mod, ← he]
    exact pow_orderOf_eq_one _
  have hle : 2 ^ #s ≤ 2^d - 1 := calc
    _ = ∏ _p ∈ s, 2 := (prod_const _).symm
    _ ≤ ∏ p ∈ s, p := prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors (hsub hp)).two_le
    _ ≤ _ := Nat.le_of_dvd (mersenne_pos hd)
      ((prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd _))
  by_contra! h
  have hh : 2 ^ d < 2 ^ #s := pow_lt_pow_right₀ (by decide) h
  exact (not_lt_of_ge (hle.trans (Nat.sub_le _ _))) hh

private lemma large_group {n d C : ℕ} (hn : 0 < n) (hc : 0 < C)
    (hmax : (2^n - 1).maxPrimeFac ≤ C * n) (hd : n.sqrt < d) :
    #{p ∈ (2^n - 1).primeFactors | ord p = d} ≤ C * (n.sqrt + 1) := by
  let s : Finset ℕ := {p ∈ (2^n - 1).primeFactors | ord p = d}
  have dec : ∀ p ∈ s, d * ((p - 1) / d) = p - 1 := by
    intro p hp
    obtain ⟨hp, he⟩ := mem_filter.mp hp
    exact Nat.mul_div_cancel' (he ▸ (ord_data hn hp).2)
  refine le_trans (card_le_card_of_injOn (s := s) (fun p => (p-1)/d) ?_ ?_)
    (card_range (C * (n.sqrt + 1))).le
  · intro p hp
    have hp' := (mem_filter.mp hp).1
    have hpmax := (Nat.le_maxPrimeFac (mersenne_pos hn).ne'
      (Nat.prime_of_mem_primeFactors hp') (Nat.dvd_of_mem_primeFactors hp')).trans hmax
    apply mem_range.mpr
    apply (Nat.lt_of_mul_lt_mul_left (a := d))
    rw [dec p hp]
    calc
      p - 1 ≤ C * n := by omega
      _ < C * ((n.sqrt + 1) * (n.sqrt + 1)) := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_sqrt _) hc
      _ ≤ C * (d * (n.sqrt + 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hd)
      _ = _ := by ring
  · intro p hp q hq he
    change p ∈ s at hp
    change q ∈ s at hq
    change (p-1)/d = (q-1)/d at he
    have h := dec p hp
    rw [he, dec q hq] at h
    have := (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).two_le
    have := (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1).two_le
    omega

theorem factor_count {n C : ℕ} (hn : 0 < n) (hc : 0 < C)
    (hmax : (2^n - 1).maxPrimeFac ≤ C * n) :
    #(2^n - 1).primeFactors ≤ #n.divisors * (C * (n.sqrt + 1)) := by
  have hm : Set.MapsTo ord (↑(2^n - 1).primeFactors) (↑n.divisors) :=
    fun _ hp => (ord_data hn hp).1
  rw [card_eq_sum_card_fiberwise hm, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun d hd => ?_
  rcases le_or_gt d n.sqrt with h|h
  · exact (small_group (Nat.pos_of_mem_divisors hd)).trans
      ((Nat.le_succ_of_le h).trans (Nat.le_mul_of_pos_left _ hc))
  exact large_group hn hc hmax h

end JSP810
