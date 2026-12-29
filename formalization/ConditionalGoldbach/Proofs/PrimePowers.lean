module

public import Mathlib.NumberTheory.Chebyshev
public import ConditionalGoldbach.Proofs.Weights

/-! Removal of pairs containing a proper prime power from the weighted correlation. -/
@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate Topology ContDiff
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach
attribute [local instance] Classical.propDecidable

/-- The part of the original weighted correlation with at least one nonprime entry.
The original range, coprimality filter, and both weights are retained. -/
def badGoldbachMass (N : ℕ) (φ : ℝ → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1),
    if (0 < n ∧ n < N ∧ Nat.Coprime (n * (N - n)) N) ∧
        (¬n.Prime ∨ ¬(N - n).Prime) then
      mangoldt n * mangoldt (N - n) * φ (n / N) * φ ((N - n : ℕ) / N)
    else 0

theorem mangoldt_le_log_of_le {n N : ℕ} (hN : 0 < N) (hn : n ≤ N) :
    mangoldt n ≤ Real.log N := by
  by_cases hzero : n = 0
  · subst n
    simpa [mangoldt] using Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast hN)
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hzero
    exact ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log (by exact_mod_cast hnpos) (by exact_mod_cast hn))

theorem sum_nonprime_mangoldt_eq_psi_sub_theta (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1), if ¬n.Prime then mangoldt n else 0) =
      Chebyshev.psi N - Chebyshev.theta N := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, Finset.sum_filter]
  change (∑ n ∈ Finset.range (N + 1), if ¬n.Prime then mangoldt n else 0) =
    ∑ n ∈ Finset.Ioc 0 N, if ¬n.Prime then mangoldt n else 0
  symm
  apply Finset.sum_subset
  · intro n hn
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Ioc.mp hn).2)
  · intro n hn hnot
    have hn0 : n = 0 := by
      simp only [Finset.mem_range, Finset.mem_Ioc, not_and] at hn hnot
      omega
    subst n
    simp [mangoldt]

theorem badGoldbachMass_le_psi_sub_theta (N : ℕ) (hN : 0 < N)
    (φ : ℝ → ℝ) (hφ : IsWeight φ) :
    badGoldbachMass N φ ≤ (2 * Real.log N / N) *
      (Chebyshev.psi N - Chebyshev.theta N) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hterm (n : ℕ) (hn : n ∈ Finset.range (N + 1)) :
      (if (0 < n ∧ n < N ∧ Nat.Coprime (n * (N - n)) N) ∧
          (¬n.Prime ∨ ¬(N - n).Prime) then
        mangoldt n * mangoldt (N - n) * φ (n / N) * φ ((N - n : ℕ) / N)
        else 0) ≤
      Real.log N * (if ¬n.Prime then mangoldt n else 0) +
        Real.log N * (if ¬(N - n).Prime then mangoldt (N - n) else 0) := by
    have hnle : n ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    have hvn : 0 ≤ mangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    have hvm : 0 ≤ mangoldt (N - n) := ArithmeticFunction.vonMangoldt_nonneg
    have hnlog := mangoldt_le_log_of_le hN hnle
    have hmlog := mangoldt_le_log_of_le hN (Nat.sub_le N n)
    have hprod : 0 ≤ mangoldt n * mangoldt (N - n) := mul_nonneg hvn hvm
    have hweight : mangoldt n * mangoldt (N - n) * φ (n / N) *
        φ ((N - n : ℕ) / N) ≤ mangoldt n * mangoldt (N - n) := by
      calc
        _ ≤ mangoldt n * mangoldt (N - n) * φ (n / N) :=
          mul_le_of_le_one_right (mul_nonneg hprod (hφ.nonneg _)) (hφ.le_one _)
        _ ≤ _ := mul_le_of_le_one_right hprod (hφ.le_one _)
    have hleft : mangoldt n * mangoldt (N - n) * φ (n / N) *
        φ ((N - n : ℕ) / N) ≤ Real.log N * mangoldt n := by
      exact hweight.trans (by nlinarith)
    have hright : mangoldt n * mangoldt (N - n) * φ (n / N) *
        φ ((N - n : ℕ) / N) ≤ Real.log N * mangoldt (N - n) := by
      exact hweight.trans (mul_le_mul_of_nonneg_right hnlog hvm)
    have hnpart : 0 ≤ Real.log N * (if ¬n.Prime then mangoldt n else 0) := by
      split_ifs <;> positivity
    have hmpart : 0 ≤ Real.log N * (if ¬(N - n).Prime then mangoldt (N - n) else 0) := by
      split_ifs <;> positivity
    by_cases h : (0 < n ∧ n < N ∧ Nat.Coprime (n * (N - n)) N) ∧
        (¬n.Prime ∨ ¬(N - n).Prime)
    · rw [ite_eq_left h]
      rcases h.2 with hnp | hmp
      · simpa only [ite_eq_left hnp] using le_add_of_le_of_nonneg hleft hmpart
      · simpa only [ite_eq_left hmp] using le_add_of_nonneg_of_le hnpart hright
    · rw [ite_eq_right h]
      exact add_nonneg hnpart hmpart
  have hreflect : (∑ n ∈ Finset.range (N + 1),
      if ¬(N - n).Prime then mangoldt (N - n) else 0) =
      ∑ n ∈ Finset.range (N + 1), if ¬n.Prime then mangoldt n else 0 := by
    simpa using Finset.sum_range_reflect
      (fun n => if ¬n.Prime then mangoldt n else 0) (N + 1)
  unfold badGoldbachMass
  calc
    _ ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1),
        (Real.log N * (if ¬n.Prime then mangoldt n else 0) +
          Real.log N * (if ¬(N - n).Prime then mangoldt (N - n) else 0)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (inv_nonneg.mpr hNpos.le)
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hreflect,
        sum_nonprime_mangoldt_eq_psi_sub_theta]
      ring

theorem badGoldbachMass_le_sqrt (N : ℕ) (hN : 0 < N)
    (φ : ℝ → ℝ) (hφ : IsWeight φ) :
    badGoldbachMass N φ ≤ 4 * Real.log N ^ 2 / Real.sqrt N := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hsqrt : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  calc
    _ ≤ (2 * Real.log N / N) * (Chebyshev.psi N - Chebyshev.theta N) :=
      badGoldbachMass_le_psi_sub_theta N hN φ hφ
    _ ≤ (2 * Real.log N / N) * (2 * Real.sqrt N * Real.log N) :=
      mul_le_mul_of_nonneg_left (Chebyshev.psi_sub_theta_le hN1)
        (div_nonneg (mul_nonneg (by norm_num) hlog) hNpos.le)
    _ = _ := by
      field_simp
      have hs := congrArg (fun x : ℝ => 4 * Real.log N ^ 2 * x) (Real.sq_sqrt hNpos.le)
      nlinarith only [hs]


theorem goldbach_le_badGoldbachMass_add_primePairCount (N : ℕ) (hN : 0 < N)
    (φ : ℝ → ℝ) (hφ : IsWeight φ) :
    goldbach N φ ≤ badGoldbachMass N φ +
      (Real.log N ^ 2 / N) * (PrimePairCount N : ℝ) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  let good : ℕ → Prop := fun n => n.Prime ∧ (N - n).Prime ∧
    (N : ℝ) / 3 ≤ n ∧ (n : ℝ) ≤ 2 * N / 3
  have hind (n : ℕ) : 0 ≤ (if good n then Real.log N ^ 2 else 0) := by
    split_ifs <;> positivity
  have hterm (n : ℕ) (hn : n ∈ Finset.range (N + 1)) :
      (if 0 < n ∧ n < N ∧ Nat.Coprime (n * (N - n)) N then
        mangoldt n * mangoldt (N - n) * φ (n / N) * φ ((N - n : ℕ) / N)
        else 0) ≤
      (if (0 < n ∧ n < N ∧ Nat.Coprime (n * (N - n)) N) ∧
          (¬n.Prime ∨ ¬(N - n).Prime) then
        mangoldt n * mangoldt (N - n) * φ (n / N) * φ ((N - n : ℕ) / N)
        else 0) + (if good n then Real.log N ^ 2 else 0) := by
    by_cases hc : 0 < n ∧ n < N ∧ Nat.Coprime (n * (N - n)) N
    · rw [ite_eq_left hc]
      by_cases hb : ¬n.Prime ∨ ¬(N - n).Prime
      · rw [ite_eq_left ⟨hc, hb⟩]
        exact le_add_of_nonneg_right (hind n)
      · have hbad : ¬((0 < n ∧ n < N ∧ Nat.Coprime (n * (N - n)) N) ∧
            (¬n.Prime ∨ ¬(N - n).Prime)) := fun h => hb h.2
        rw [ite_eq_right hbad, zero_add]
        by_cases hz : φ ((n : ℝ) / N) = 0
        · simp only [hz, mul_zero, zero_mul]
          exact hind n
        · have hs := hφ.mem_support_interval hz
          have hg : good n := by
            have hp : n.Prime ∧ (N - n).Prime := by tauto
            refine ⟨hp.1, hp.2, ?_, ?_⟩
            · have hh := (le_div_iff₀ hNpos).mp hs.1
              linarith
            · have hh := (div_le_iff₀ hNpos).mp hs.2
              linarith
          rw [ite_eq_left hg]
          have hnle : n ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
          have hvn : 0 ≤ mangoldt n := ArithmeticFunction.vonMangoldt_nonneg
          have hvm : 0 ≤ mangoldt (N - n) := ArithmeticFunction.vonMangoldt_nonneg
          have hnlog := mangoldt_le_log_of_le hN hnle
          have hmlog := mangoldt_le_log_of_le hN (Nat.sub_le N n)
          have hprod : 0 ≤ mangoldt n * mangoldt (N - n) := mul_nonneg hvn hvm
          calc
            _ ≤ mangoldt n * mangoldt (N - n) * φ (n / N) :=
              mul_le_of_le_one_right (mul_nonneg hprod (hφ.nonneg _)) (hφ.le_one _)
            _ ≤ mangoldt n * mangoldt (N - n) :=
              mul_le_of_le_one_right hprod (hφ.le_one _)
            _ ≤ Real.log N * Real.log N :=
              mul_le_mul hnlog hmlog hvm hlog
            _ = _ := by ring
    · rw [ite_eq_right hc, ite_eq_right (fun h => hc h.1), zero_add]
      exact hind n
  have hcount : (∑ n ∈ Finset.range (N + 1), if good n then Real.log N ^ 2 else 0) =
      (PrimePairCount N : ℝ) * Real.log N ^ 2 := by
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul]
    rfl
  unfold goldbach badGoldbachMass
  calc
    _ ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1),
      ((if (0 < n ∧ n < N ∧ Nat.Coprime (n * (N - n)) N) ∧
          (¬n.Prime ∨ ¬(N - n).Prime) then
        mangoldt n * mangoldt (N - n) * φ (n / N) * φ ((N - n : ℕ) / N)
        else 0) + (if good n then Real.log N ^ 2 else 0)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (inv_nonneg.mpr hNpos.le)
    _ = _ := by
      rw [Finset.sum_add_distrib, mul_add, hcount]
      ring


end ConditionalGoldbach

/-!
# A one-logarithm bound on the contribution from proper prime powers

For a prime p whose largest exponent up to N is k, the contribution to
ψ(N) - θ(N) has multiplicity k - 1. This is at most twice the multiplicity
at the integer square root of N. We keep the upstream estimate for small N.
-/

@[expose] public section

open Finset Chebyshev
namespace ConditionalGoldbach

private theorem log_le_twice_log_sqrt_add_one {p : ℕ} (hp : p.Prime) (N : ℕ) :
    Nat.log p N ≤ 2 * Nat.log p N.sqrt + 1 := by
  have h := Nat.sqrt_lt.mp (Nat.lt_pow_succ_log_self hp.one_lt N.sqrt)
  rw [← pow_add] at h
  have h' := Nat.log_lt_of_lt_pow' (by omega) h
  omega

theorem psi_sub_theta_le_twice_psi_sqrt (N : ℕ) :
    psi N - theta N ≤ 2 * psi N.sqrt := by
  have extend : psi N.sqrt =
      ∑ p ∈ Nat.primesLE N, (Nat.log p N.sqrt : ℝ) * Real.log p := by
    rw [psi_eq_sum_mul_log_prime]
    apply sum_subset (Nat.primesLE_mono (Nat.sqrt_le_self N))
    intro p hp hsmall
    have hlt : N.sqrt < p := by
      exact lt_of_not_ge fun h => hsmall (Nat.mem_primesLE.mpr ⟨h, Nat.prime_of_mem_primesLE hp⟩)
    simp [Nat.log_of_lt hlt]
  rw [psi_eq_sum_mul_log_prime, theta_eq_sum_primesLE_log, ← sum_sub_distrib, extend, mul_sum]
  apply sum_le_sum
  intro p hp
  have h := Nat.prime_of_mem_primesLE hp
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast h.one_le)
  have hmul : (Nat.log p N : ℝ) ≤ 2 * Nat.log p N.sqrt + 1 := by
    exact_mod_cast log_le_twice_log_sqrt_add_one h N
  linarith only [mul_le_mul_of_nonneg_right hmul hlog]

/-- A bound of order log N / √N, uniform over all admissible weights. -/
theorem badGoldbachMass_le_log (N : ℕ) (hN : 0 < N) (φ : ℝ → ℝ) (hφ : IsWeight φ) :
    badGoldbachMass N φ ≤ 4 * (Real.log 4 + 4) * Real.log N / Real.sqrt N := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hl : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr hn
  have hψ : psi N.sqrt ≤ (Real.log 4 + 4) * Real.sqrt N :=
    (psi_le_const_mul_self (by positivity)).trans
      (mul_le_mul_of_nonneg_left Real.nat_sqrt_le_real_sqrt (by positivity))
  calc
    _ ≤ _ := badGoldbachMass_le_psi_sub_theta N hN φ hφ
    _ ≤ (2 * Real.log N / N) * (2 * ((Real.log 4 + 4) * Real.sqrt N)) :=
      mul_le_mul_of_nonneg_left ((psi_sub_theta_le_twice_psi_sqrt N).trans
        (mul_le_mul_of_nonneg_left hψ (by norm_num))) (by positivity)
    _ = _ := by
      field_simp
      rw [Real.sq_sqrt hn.le]
      ring

/-- Use the better of the two explicit errors at each N. -/
noncomputable def primePowerLoss (N : ℕ) : ℝ :=
  min (4 * Real.log N ^ 2 / Real.sqrt N)
    (4 * (Real.log 4 + 4) * Real.log N / Real.sqrt N)

theorem badGoldbachMass_le_loss (N : ℕ) (hN : 0 < N) (φ : ℝ → ℝ) (hφ : IsWeight φ) :
    badGoldbachMass N φ ≤ primePowerLoss N :=
  le_min (badGoldbachMass_le_sqrt N hN φ hφ) (badGoldbachMass_le_log N hN φ hφ)

theorem loss_lt_of_log_gt (N : ℕ) (hN : 6 < Real.log N) :
    primePowerLoss N < 4 * Real.log N ^ 2 / Real.sqrt N := by
  have hn : N ≠ 0 := by rintro rfl; norm_num at hN
  have h4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply lt_of_le_of_lt (min_le_right _ _)
  apply div_lt_div_of_pos_right _ (by positivity)
  rw [sq, ← mul_assoc]
  exact mul_lt_mul_of_pos_right (by linarith) (by linarith)

end ConditionalGoldbach

-- Close the preceding sections to keep their open namespaces local.
end
end
end

/-!
# Proper prime powers in the support of a Goldbach weight

For an even modulus the unit restriction rules out the base 2. Thus an interval
of ratio two contains at most one relevant power of each prime. When N = 1
modulo 3 a square either has base 3 or forces a multiple of 3 on the other side.
This permits a cube-root cutoff without a separate exceptional term.
-/

@[expose] public section
set_option autoImplicit false

open Finset
namespace ConditionalGoldbach.PowerBand

/-- A prime square is the only exponent that can force a square-root cutoff. -/
def order (N : ℕ) : ℕ := if N % 3 = 1 then 3 else 2

theorem order_ge_two (N : ℕ) : 2 ≤ order N := by
  unfold order
  split <;> decide

/-- A contribution can be charged to this end of the ordered pair. -/
def eligible (N n : ℕ) : Prop :=
  IsPrimePow n ∧ n.Coprime N ∧ N ≤ 3 * n ∧ 3 * n ≤ 2 * N ∧
    3 * n.minFac ^ order N ≤ 2 * N

instance (N n : ℕ) : Decidable (eligible N n) := by
  unfold eligible
  infer_instance

def powers (N : ℕ) : Finset ℕ :=
  (range (N + 1)).filter (eligible N)

def bases (N : ℕ) : Finset ℕ := (powers N).image Nat.minFac

private theorem prime_power_repr {n : ℕ} (h : IsPrimePow n) :
    ∃ k : ℕ, 0 < k ∧ n.minFac ^ k = n := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp h
  exact ⟨k, hk, by rw [hp.pow_minFac hk.ne']⟩

private theorem base_ge_three {n N : ℕ} (he : Even N)
    (h : IsPrimePow n) (hc : n.Coprime N) : 3 ≤ n.minFac := by
  have h2 := (Nat.minFac_prime h.one_lt.ne').two_le
  by_contra! hlt
  have hp := Nat.Coprime.of_dvd_left (Nat.minFac_dvd n) hc
  rw [show n.minFac = 2 by omega] at hp
  exact (Nat.prime_two.coprime_iff_not_dvd.mp hp) (even_iff_two_dvd.mp he)

private theorem powers_separated {p i j : ℕ} (hp : 3 ≤ p) (hij : i < j) :
    3 * p ^ i ≤ p ^ j := by
  calc
    _ ≤ p * p ^ i := Nat.mul_le_mul_right _ hp
    _ = p ^ (i + 1) := by rw [pow_succ, Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) hij

/-- On this band the logarithmic mass can be counted by base, with multiplicity one. -/
theorem minFac_injective (N : ℕ) (he : Even N) :
    Set.InjOn Nat.minFac (powers N : Set ℕ) := by
  intro n hn m hm h
  obtain ⟨hnp, hnc, hnlo, hnhi, _⟩ := (mem_filter.mp hn).2
  obtain ⟨hmp, _, hmlo, hmhi, _⟩ := (mem_filter.mp hm).2
  obtain ⟨i, _, hi⟩ := prime_power_repr hnp
  obtain ⟨j, _, hj⟩ := prime_power_repr hmp
  have hp := base_ge_three he hnp hnc
  rw [← h] at hj
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hl := powers_separated hp hlt
    have := hnp.pos
    omega
  · exact hi.symm.trans hj
  · have hl := powers_separated hp hgt
    have := hmp.pos
    omega

private theorem square_mod_three (p : ℕ) : p ^ 2 % 3 = 0 ∨ p ^ 2 % 3 = 1 := by
  rw [Nat.pow_mod]
  have h : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases h with h | h | h <;> rw [h] <;> decide

private theorem small_base_of_three {n N : ℕ} (hN : 41 ≤ N) (h : n % 3 = 0) :
    3 * n.minFac ^ 3 ≤ 2 * N := by
  have hm := Nat.minFac_le_of_dvd (by decide : 2 ≤ 3) (Nat.dvd_iff_mod_eq_zero.mpr h)
  have hpow := Nat.pow_le_pow_left hm 3
  omega

private theorem charge_nonprime {N n m : ℕ} (hN : 41 ≤ N) (hs : n + m = N)
    (hn : IsPrimePow n) (hp : ¬n.Prime) (hhi : 3 * n ≤ 2 * N) :
    3 * n.minFac ^ order N ≤ 2 * N ∨ 3 * m.minFac ^ order N ≤ 2 * N := by
  obtain ⟨k, hk, heq⟩ := prime_power_repr hn
  have h2 : 2 ≤ k := by
    by_contra! hlt
    rw [show k = 1 by omega, pow_one] at heq
    exact hp (heq ▸ (Nat.minFac_prime hn.one_lt.ne'))
  by_cases h : order N ≤ k
  · left
    have := Nat.pow_le_pow_right (Nat.minFac_pos n) h
    omega
  have hmod : N % 3 = 1 := by
    by_contra hmod
    simp [order, hmod, h2] at h
  simp only [order, ite_eq_left hmod] at h ⊢
  rw [show k = 2 by omega] at heq
  rcases square_mod_three n.minFac with hsq | hsq
  · exact .inl (small_base_of_three hN (by omega))
  · exact .inr (small_base_of_three hN (by omega))

/-- Even in the square case, one of the two bases is at most the prescribed cutoff. -/
theorem eligible_or_reflected {N n m : ℕ} (hN : 41 ≤ N) (hs : n + m = N)
    (hc : Nat.Coprime (n * m) N) (hn : IsPrimePow n) (hm : IsPrimePow m)
    (hlo : N ≤ 3 * n) (hhi : 3 * n ≤ 2 * N) (hbad : ¬n.Prime ∨ ¬m.Prime) :
    eligible N n ∨ eligible N m := by
  obtain ⟨hcn, hcm⟩ := Nat.coprime_mul_iff_left.mp hc
  have hb : 3 * n.minFac ^ order N ≤ 2 * N ∨ 3 * m.minFac ^ order N ≤ 2 * N := by
    rcases hbad with h | h
    · exact charge_nonprime hN hs hn h hhi
    · exact (charge_nonprime hN ((Nat.add_comm m n).trans hs) hm h (by omega)).symm
  rcases hb with h | h
  · exact .inl ⟨hn, hcn, hlo, hhi, h⟩
  · exact .inr ⟨hm, hcm, by omega, by omega, h⟩

noncomputable section

/-- Keep the actual weights at the few possible exceptional powers. -/
def entry (N : ℕ) (φ : ℝ → ℝ) (n : ℕ) : ℝ :=
  if eligible N n then mangoldt n * φ (n / N) * φ ((N - n : ℕ) / N) else 0

def weightedLoss (N : ℕ) (φ : ℝ → ℝ) : ℝ :=
  (2 * Real.log N / N) * ∑ n ∈ range (N + 1), entry N φ n

def mass (N : ℕ) : ℝ := ∑ p ∈ bases N, Real.log p

def loss (N : ℕ) : ℝ := (2 * Real.log N / N) * mass N

private theorem entry_nonneg (N : ℕ) {φ : ℝ → ℝ} (hw : IsWeight φ) (n : ℕ) :
    0 ≤ entry N φ n := by
  unfold entry
  split
  · exact mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (hw.nonneg _))
      (hw.nonneg _)
  · exact le_rfl

private theorem support_band {N n : ℕ} (hN : 0 < N) {φ : ℝ → ℝ} (hw : IsWeight φ)
    (hx : φ (n / N) ≠ 0) : N ≤ 3 * n ∧ 3 * n ≤ 2 * N := by
  obtain ⟨hl, hu⟩ := hw.mem_support_interval hx
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hl' := (le_div_iff₀ hn).mp hl
  have hu' := (div_le_iff₀ hn).mp hu
  constructor
  · exact_mod_cast (show (N : ℝ) ≤ 3 * n by linarith)
  · exact_mod_cast (show 3 * (n : ℝ) ≤ 2 * N by linarith)

private theorem term_bound (N : ℕ) (hN : 41 ≤ N) {φ : ℝ → ℝ} (hw : IsWeight φ)
    (n : ℕ) (hn : n ∈ range (N + 1)) :
    (if (0 < n ∧ n < N ∧ Nat.Coprime (n * (N - n)) N) ∧
        (¬n.Prime ∨ ¬(N - n).Prime) then
      mangoldt n * mangoldt (N - n) * φ (n / N) * φ ((N - n : ℕ) / N)
    else 0) ≤ Real.log N * entry N φ n + Real.log N * entry N φ (N - n) := by
  have hnle := Nat.le_of_lt_succ (mem_range.mp hn)
  have hp : 0 < N := by omega
  have hl : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hp)
  have hneg (i : ℕ) := mul_nonneg hl (entry_nonneg N hw i)
  have hzero := add_nonneg (hneg n) (hneg (N - n))
  split
  · rename_i hc
    by_cases hx : φ (n / N) = 0
    · simpa only [hx, mul_zero, zero_mul] using hzero
    by_cases hln : mangoldt n = 0
    · simpa only [hln, zero_mul] using hzero
    by_cases hlm : mangoldt (N - n) = 0
    · simpa only [hlm, mul_zero, zero_mul] using hzero
    obtain ⟨hlo, hhi⟩ := support_band hp hw hx
    have hchoice := eligible_or_reflected hN (Nat.add_sub_of_le hnle) hc.1.2.2
      (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hln)
      (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hlm) hlo hhi hc.2
    rcases hchoice with h | h
    · apply le_add_of_le_of_nonneg _ (hneg (N - n))
      apply le_trans _ (mul_le_mul_of_nonneg_right
        (mangoldt_le_log_of_le hp (Nat.sub_le N n)) (entry_nonneg N hw n))
      rw [entry, ite_eq_left h]
      exact le_of_eq (by ring)
    · apply le_add_of_nonneg_of_le (hneg n)
      apply le_trans _ (mul_le_mul_of_nonneg_right
        (mangoldt_le_log_of_le hp hnle) (entry_nonneg N hw (N - n)))
      rw [entry, ite_eq_left h, Nat.sub_sub_self hnle]
      exact le_of_eq (by ring)
  · exact hzero

/-- This estimate only charges a weighted contribution at an eligible endpoint. -/
theorem bad_le_weighted (N : ℕ) (hN : 41 ≤ N) (φ : ℝ → ℝ) (hw : IsWeight φ) :
    badGoldbachMass N φ ≤ weightedLoss N φ := by
  have hsum := sum_le_sum (term_bound N hN hw)
  have hreflect : (∑ n ∈ range (N + 1), entry N φ (N - n)) =
      ∑ n ∈ range (N + 1), entry N φ n := by
    simpa using sum_range_reflect (entry N φ) (N + 1)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, hreflect] at hsum
  unfold badGoldbachMass weightedLoss
  refine (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (N : ℝ)⁻¹)).trans ?_
  exact le_of_eq (by ring)

theorem mass_eq_sum (N : ℕ) (he : Even N) :
    mass N = ∑ n ∈ powers N, mangoldt n := by
  unfold mass bases
  rw [sum_image (minFac_injective N he)]
  apply sum_congr rfl
  intro n hn
  exact (ArithmeticFunction.vonMangoldt_apply.trans
    (ite_eq_left (mem_filter.mp hn).2.1)).symm

theorem weighted_le_loss (N : ℕ) (hN : 0 < N) (he : Even N)
    (φ : ℝ → ℝ) (hw : IsWeight φ) : weightedLoss N φ ≤ loss N := by
  have hlog := Real.log_nonneg (show 1 ≤ (N : ℝ) by exact_mod_cast hN)
  unfold weightedLoss loss
  rw [mass_eq_sum N he, powers, sum_filter]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro n _
  unfold entry
  split
  · have hΛ : 0 ≤ mangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    exact (mul_le_of_le_one_right (mul_nonneg hΛ (hw.nonneg _)) (hw.le_one _)).trans
      (mul_le_of_le_one_right hΛ (hw.le_one _))
  · exact le_rfl

theorem bad_le_loss (N : ℕ) (hN : 41 ≤ N) (he : Even N) (φ : ℝ → ℝ) (hw : IsWeight φ) :
    badGoldbachMass N φ ≤ loss N :=
  (bad_le_weighted N hN φ hw).trans (weighted_le_loss N (by omega) he φ hw)

/-- The endpoint is a cube root for N = 1 modulo 3 and a square root otherwise. -/
def radius (N : ℕ) : ℝ := (2 * (N : ℝ) / 3) ^ (order N : ℝ)⁻¹

private theorem mem_bases {N p : ℕ} (he : Even N) (hp : p ∈ bases N) :
    p.Prime ∧ 3 ≤ p ∧ 3 * p ^ order N ≤ 2 * N := by
  obtain ⟨n, hn, rfl⟩ := mem_image.mp hp
  obtain ⟨hnp, hc, _, _, hb⟩ := (mem_filter.mp hn).2
  exact ⟨Nat.minFac_prime hnp.one_lt.ne', base_ge_three he hnp hc, hb⟩

private theorem bound_by_theta {N : ℕ} (he : Even N) {x : ℝ}
    (hx : 2 ≤ x) (hsub : ∀ p ∈ bases N, (p : ℝ) ≤ x) :
    mass N + Real.log 2 ≤ Chebyshev.theta x := by
  have hs : insert 2 (bases N) ⊆ Nat.primesLE ⌊x⌋₊ := by
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact Nat.mem_primesLE.mpr ⟨Nat.le_floor (by simpa), Nat.prime_two⟩
    · exact Nat.mem_primesLE.mpr ⟨Nat.le_floor (hsub p hp), (mem_bases he hp).1⟩
  have h2 : 2 ∉ bases N := fun h => by have := (mem_bases he h).2.1; omega
  rw [Chebyshev.theta_eq_sum_primesLE]
  calc
    _ = ∑ p ∈ insert 2 (bases N), Real.log p := by
      rw [sum_insert h2, Nat.cast_ofNat, add_comm, mass]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs fun p hp _ =>
      Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le)

theorem mass_add_log_two_le_theta (N : ℕ) (hN : 41 ≤ N) (he : Even N) :
    mass N + Real.log 2 ≤ Chebyshev.theta (radius N) := by
  have hn : (41 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : (0 : ℝ) < order N := by exact_mod_cast (show 0 < order N by
    have := order_ge_two N
    omega)
  have hr (p : ℕ) (hp : 3 * p ^ order N ≤ 2 * N) : (p : ℝ) ≤ radius N := by
    apply (Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) hpos).mpr
    rw [Real.rpow_natCast]
    have h : (3 : ℝ) * p ^ order N ≤ 2 * N := by exact_mod_cast hp
    linarith only [h]
  have h2 : 3 * 2 ^ order N ≤ 2 * N := by
    unfold order
    split <;> omega
  exact bound_by_theta he (by simpa using hr 2 h2) fun p hp => hr p (mem_bases he hp).2.2

theorem loss_le_explicit (N : ℕ) (hN : 41 ≤ N) (he : Even N) :
    loss N ≤ (2 * Real.log N / N) * (Real.log 4 * radius N - Real.log 2) := by
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast (show 1 ≤ N by omega))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_sub_iff_add_le.mpr
  exact (mass_add_log_two_le_theta N hN he).trans
    (Chebyshev.theta_le_log4_mul_x (by unfold radius; positivity))

/-- In this residue class the error is O(log N / N^(2/3)). -/
theorem bad_le_cube_root (N : ℕ) (hN : 41 ≤ N) (he : Even N) (hmod : N % 3 = 1)
    (φ : ℝ → ℝ) (hw : IsWeight φ) :
    badGoldbachMass N φ ≤ (2 * Real.log N / N) *
      (Real.log 4 * (2 * (N : ℝ) / 3) ^ (3 : ℝ)⁻¹ - Real.log 2) := by
  simpa only [radius, order, ite_eq_left hmod, Nat.cast_ofNat] using
    (bad_le_loss N hN he φ hw).trans (loss_le_explicit N hN he)

/-- The new bound is strictly smaller than the global Chebyshev loss, for
every even N in range. The missing base 2 alone gives a strict saving. -/
theorem loss_lt_global (N : ℕ) (hN : 41 ≤ N) (he : Even N) :
    loss N < (2 * Real.log N / N) * (Chebyshev.psi N - Chebyshev.theta N) := by
  have hn : (41 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 0 < Real.log N := Real.log_pos (by linarith)
  have hpos : 0 < (N : ℝ) := by linarith
  have hθ : mass N + Real.log 2 ≤ Chebyshev.theta (Real.sqrt N) := by
    apply bound_by_theta he (Real.le_sqrt_of_sq_le (by linarith))
    intro p hp
    have ha := mem_bases he hp
    have hb := Nat.pow_le_pow_right ha.1.pos (order_ge_two N)
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast (show p ^ 2 ≤ N by omega)
  have hψ := Chebyshev.psi_sub_theta_ge_psi_add_psi_add_psi hpos.le
  rw [← one_div (2 : ℝ), ← Real.sqrt_eq_rpow] at hψ
  have h3 := Chebyshev.psi_nonneg ((N : ℝ) ^ (3 : ℝ)⁻¹)
  have h7 := Chebyshev.psi_nonneg ((N : ℝ) ^ (7 : ℝ)⁻¹)
  apply mul_lt_mul_of_pos_left _ (by positivity)
  linarith only [hθ, Chebyshev.theta_le_psi (Real.sqrt N), hψ, h3, h7,
    Real.log_pos (by norm_num : (1 : ℝ) < 2)]

end
end ConditionalGoldbach.PowerBand

end

/-!
# Smooth weights with prescribed values on the Goldbach mesh

At each eligible power we cut out a small neighborhood, together with its
reflection. No adjacent mesh point is affected. A plateau at the center
retains every ordered prime pair strictly inside the middle third.
-/

@[expose] public noncomputable section

set_option autoImplicit false
open Finset
open scoped ContDiff

namespace ConditionalGoldbach.PowerBand

def bump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private theorem bump_at_ints (n k : ℕ) :
    bump ((n : ℝ) - k) = if n = k then 1 else 0 := by
  split
  · rename_i h
    rw [h, sub_self]
    exact bump.one_of_mem_closedBall (by simp [Metric.mem_closedBall, bump])
  · rename_i h
    by_contra hne
    have hm : (n : ℝ) - k ∈ Function.support (⇑bump) := hne
    rw [bump.support_eq] at hm
    have ha : |(n : ℝ) - k| < 1 / 2 := by
      simpa [Metric.mem_ball, Real.dist_eq, bump] using hm
    obtain ⟨hl, hu⟩ := abs_lt.mp ha
    rcases lt_or_gt_of_ne h with h | h
    · have : (n : ℝ) + 1 ≤ k := by exact_mod_cast h
      linarith
    · have : (k : ℝ) + 1 ≤ n := by exact_mod_cast h
      linarith

/-- One factor per eligible power. Distances here are measured in mesh steps. -/
def mask (N : ℕ) (x : ℝ) : ℝ :=
  ∏ k ∈ powers N, (1 - bump (N * x - k))

theorem mask_at (N : ℕ) (hp : 0 < N) (n : ℕ) :
    mask N ((n : ℝ) / N) = if n ∈ powers N then 0 else 1 := by
  have hn : (N : ℝ) ≠ 0 := by positivity
  unfold mask
  simp_rw [mul_div_cancel₀ _ hn, bump_at_ints]
  split
  · rename_i h
    exact prod_eq_zero h (by simp)
  · rename_i h
    apply prod_eq_one
    intro k hk
    simp [show n ≠ k by rintro rfl; exact h hk]

private theorem mask_mem (N : ℕ) (x : ℝ) : 0 ≤ mask N x ∧ mask N x ≤ 1 := by
  have hlo (i : ℕ) (_ : i ∈ powers N) : 0 ≤ 1 - bump (N * x - i) := sub_nonneg.mpr bump.le_one
  exact ⟨prod_nonneg hlo, prod_le_one₀ hlo fun _ _ => sub_le_self _ bump.nonneg⟩

private theorem mask_smooth (N : ℕ) : ContDiff ℝ ∞ (mask N) := by
  unfold mask
  apply contDiff_prod
  intro i _
  exact contDiff_const.sub (bump.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))

def plateau (N : ℕ) (hN : 41 ≤ N) : ContDiffBump (1 / 2 : ℝ) :=
  ⟨1 / 6 - 1 / (3 * N), 1 / 6, by
    have hn : (41 : ℝ) ≤ N := by exact_mod_cast hN
    have hd : (0 : ℝ) < N := by linarith
    rw [sub_pos, div_lt_iff₀ (by positivity)]
    linarith, by
    have hp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    exact sub_lt_self _ (by positivity)⟩

private theorem plateau_at (N : ℕ) (hN : 41 ≤ N) {n : ℕ}
    (hl : N < 3 * n) (hu : 3 * n < 2 * N) :
    plateau N hN ((n : ℝ) / N) = 1 := by
  have hp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h1 : (N : ℝ) + 1 ≤ 3 * n := by exact_mod_cast hl
  have h2 : 3 * (n : ℝ) + 1 ≤ 2 * N := by exact_mod_cast hu
  apply (plateau N hN).one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
  change -(1 / 6 - 1 / (3 * (N : ℝ))) ≤ n / (N : ℝ) - 1 / 2 ∧
    n / (N : ℝ) - 1 / 2 ≤ 1 / 6 - 1 / (3 * (N : ℝ))
  constructor <;> field_simp <;> linarith

/-- A single symmetric smooth weight, defined from N alone. -/
def meshWeight (N : ℕ) (hN : 41 ≤ N) (x : ℝ) : ℝ :=
  plateau N hN x * (mask N x * mask N (1 - x))

private theorem reflected_grid {N n : ℕ} (hp : 0 < N) (hn : n ≤ N) :
    (1 : ℝ) - n / (N : ℝ) = ((N - n : ℕ) : ℝ) / N := by
  rw [Nat.cast_sub hn, sub_div, div_self (by positivity : (N : ℝ) ≠ 0)]

theorem mesh_one (N : ℕ) (hN : 41 ≤ N) {n : ℕ} (hl : N < 3 * n) (hu : 3 * n < 2 * N)
    (hn : n ∉ powers N) (hm : N - n ∉ powers N) :
    meshWeight N hN ((n : ℝ) / N) = 1 := by
  have hp : 0 < N := by omega
  rw [meshWeight, plateau_at N hN hl hu, reflected_grid hp (by omega : n ≤ N),
    mask_at N hp, mask_at N hp, ite_eq_right hn, ite_eq_right hm, one_mul, one_mul]

theorem mesh_zero (N : ℕ) (hN : 41 ≤ N) {n : ℕ} (hn : n ∈ powers N) :
    meshWeight N hN ((n : ℝ) / N) = 0 := by
  rw [meshWeight, mask_at N (by omega), ite_eq_left hn, zero_mul, mul_zero]

theorem mesh_support {N : ℕ} (hN : 41 ≤ N) {x : ℝ} (hx : meshWeight N hN x ≠ 0) :
    1 / 3 < x ∧ x < 2 / 3 := by
  have hm : x ∈ Function.support (⇑(plateau N hN)) := by
    exact fun hz => hx (by simp [meshWeight, hz])
  rw [(plateau N hN).support_eq] at hm
  have ha : |x - 1 / 2| < (1 / 6 : ℝ) := by
    simpa [Metric.mem_ball, Real.dist_eq, plateau] using hm
  obtain ⟨hl, hu⟩ := abs_lt.mp ha
  constructor <;> linarith

theorem mesh_isWeight (N : ℕ) (hN : 41 ≤ N) (he : Even N) :
    IsWeight (meshWeight N hN) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (plateau N hN).contDiff.mul
      ((mask_smooth N).mul ((mask_smooth N).comp (contDiff_const.sub contDiff_id)))
  · intro x hx
    obtain ⟨hl, hu⟩ := mesh_support hN hx
    exact ⟨hl.le, hu.le⟩
  · intro x
    have h1 := mask_mem N x
    have h2 := mask_mem N (1 - x)
    have hm := mul_nonneg h1.1 h2.1
    exact ⟨mul_nonneg (plateau N hN).nonneg hm,
      (mul_le_of_le_one_left hm (plateau N hN).le_one).trans
        ((mul_le_of_le_one_right h1.1 h2.2).trans h1.2)⟩
  · intro x
    have h : plateau N hN x = plateau N hN (1 - x) := by
      convert ((plateau N hN).sub (x - 1 / 2)).symm using 1 <;> congr 1 <;> ring
    rw [meshWeight, meshWeight, h, sub_sub_cancel, mul_comm (mask N x)]
  · intro hz
    have h2 := Nat.two_mul_div_two_of_even he
    have hmid : N / 2 ∉ powers N := by
      intro hm
      have hc := (mem_filter.mp hm).2.2.1
      have hd : N / 2 ∣ N := ⟨2, by omega⟩
      have := hc.eq_one_of_dvd hd
      omega
    have ho := mesh_one N hN (n := N / 2) (by omega) (by omega) hmid
      (by rwa [show N - N / 2 = N / 2 by omega])
    rw [hz, Pi.zero_apply] at ho
    exact zero_ne_one ho

theorem weightedLoss_mesh (N : ℕ) (hN : 41 ≤ N) : weightedLoss N (meshWeight N hN) = 0 := by
  unfold weightedLoss
  suffices (∑ n ∈ range (N + 1), entry N (meshWeight N hN) n) = 0 by rw [this, mul_zero]
  apply sum_eq_zero
  intro n hn
  unfold entry
  split
  · rename_i h
    rw [mesh_zero N hN (mem_filter.mpr ⟨hn, h⟩), mul_zero, zero_mul]
  · rfl

end ConditionalGoldbach.PowerBand

end

/-!
# The weighted correlation counts only primes

There is no estimate for zeros in this file. The equality is finite and
holds even at a prime midpoint, which the coprimality filter removes.
-/

@[expose] public section
set_option autoImplicit false
open Finset
namespace ConditionalGoldbach.PowerBand

/-- Ordered distinct prime pairs strictly inside the middle third, indexed by p. -/
def central (N : ℕ) : Finset ℕ :=
  (range (N + 1)).filter fun p =>
    p.Prime ∧ (N - p).Prime ∧ p ≠ N - p ∧ N < 3 * p ∧ 3 * p < 2 * N

theorem prime_not_mem {N p : ℕ} (hN : 41 ≤ N) (hp : p.Prime) : p ∉ powers N := by
  intro h
  obtain ⟨_, _, hl, _, hb⟩ := (mem_filter.mp h).2
  rw [hp.minFac_eq] at hb
  have h2 := Nat.pow_le_pow_right hp.pos (order_ge_two N)
  have h3 := Nat.mul_le_mul_right p (show 3 ≤ p by omega)
  rw [sq] at h2
  omega

private theorem coprime_pair {N p : ℕ} (hle : p ≤ N) (hp : p.Prime) (hq : (N - p).Prime) :
    Nat.Coprime (p * (N - p)) N ↔ p ≠ N - p := by
  have aux (p q : ℕ) (ha : p.Prime) (hb : q.Prime) :
      Nat.Coprime (p * q) (p + q) ↔ p ≠ q := by
    rw [Nat.coprime_mul_iff_left, Nat.coprime_self_add_right, Nat.coprime_add_self_right,
      Nat.coprime_comm (n := q), and_self, Nat.coprime_primes ha hb]
  simpa only [Nat.add_sub_of_le hle] using aux p (N - p) hp hq

/-- Endpoints would force a prime to be twice another prime. -/
theorem central_card (N : ℕ) (hN : 41 ≤ N) (hmid : ¬(N / 2).Prime) :
    (central N).card = PrimePairCount N := by
  unfold central PrimePairCount
  congr 1
  ext p
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨hr, hp, hq, -, hl, hu⟩
    have hl' : (N : ℝ) < 3 * p := by exact_mod_cast hl
    have hu' : 3 * (p : ℝ) < 2 * N := by exact_mod_cast hu
    exact ⟨hr, hp, hq, by linarith, by linarith⟩
  · rintro ⟨hr, hp, hq, hl, hu⟩
    have hl' : N ≤ 3 * p := by exact_mod_cast (show (N : ℝ) ≤ 3 * p by linarith)
    have hu' : 3 * p ≤ 2 * N := by exact_mod_cast (show 3 * (p : ℝ) ≤ 2 * N by linarith)
    refine ⟨hr, hp, hq, ?_, ?_, ?_⟩
    · intro h
      exact hmid ((show p = N / 2 by omega) ▸ hp)
    · by_contra! h
      exact Nat.not_prime_of_dvd_of_lt (show 2 ∣ N - p from ⟨p, by omega⟩)
        (by decide) (by omega) hq
    · by_contra! h
      exact Nat.not_prime_of_dvd_of_lt (show 2 ∣ p from ⟨N - p, by omega⟩)
        (by decide) (by omega) hp

/-- Exact evaluation. Each ordered pair has both weights equal to one. -/
theorem goldbach_mesh (N : ℕ) (hN : 41 ≤ N) :
    goldbach N (meshWeight N hN) =
      (N : ℝ)⁻¹ * ∑ p ∈ central N, Real.log p * Real.log (N - p : ℕ) := by
  unfold goldbach central
  rw [sum_filter]
  congr 1
  apply sum_congr rfl
  intro n hn
  have hnle := Nat.le_of_lt_succ (mem_range.mp hn)
  by_cases h : n.Prime ∧ (N - n).Prime ∧ n ≠ N - n ∧ N < 3 * n ∧ 3 * n < 2 * N
  · rw [ite_eq_left h]
    obtain ⟨hp, hq, hd, hl, hu⟩ := h
    have hc := (coprime_pair hnle hp hq).mpr hd
    have hn' := prime_not_mem hN hp
    have hm' := prime_not_mem hN hq
    rw [ite_eq_left (And.intro hp.pos (And.intro (by omega : n < N) hc)),
      mesh_one N hN hl hu hn' hm', mesh_one N hN (n := N - n) (by omega) (by omega) hm'
        (by rwa [Nat.sub_sub_self hnle]), mul_one, mul_one]
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp, ArithmeticFunction.vonMangoldt_apply_prime hq]
  rw [ite_eq_right h]
  split
  · rename_i hc
    by_contra hne
    have hx : meshWeight N hN (n / N) ≠ 0 := by intro hz; simp [hz] at hne
    obtain ⟨hl,hu⟩ := mesh_support hN hx
    have hpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hl' := (lt_div_iff₀ hpos).mp hl
    have hu' := (div_lt_iff₀ hpos).mp hu
    have hlo : N < 3 * n := by exact_mod_cast (show (N : ℝ) < 3 * n by linarith)
    have hhi : 3 * n < 2 * N := by exact_mod_cast (show 3 * (n : ℝ) < 2 * N by linarith)
    have hbad : ¬n.Prime ∨ ¬(N - n).Prime := by
      by_contra! hb
      exact h ⟨hb.1, hb.2, (coprime_pair hnle hb.1 hb.2).mp hc.2.2, hlo, hhi⟩
    have hln : mangoldt n ≠ 0 := by intro hz; simp [hz] at hne
    have hlm : mangoldt (N - n) ≠ 0 := by intro hz; simp [hz] at hne
    rcases eligible_or_reflected hN (Nat.add_sub_of_le hnle) hc.2.2
        (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hln)
        (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hlm) hlo.le hhi.le hbad with hn' | hm'
    · exact hx (mesh_zero N hN (mem_filter.mpr ⟨hn, hn'⟩))
    · exact hne (by rw [mesh_zero N hN (mem_filter.mpr ⟨mem_range.mpr (by omega), hm'⟩), mul_zero])
  · rfl

theorem goldbach_mesh_pos_iff (N : ℕ) (hN : 41 ≤ N) :
    0 < goldbach N (meshWeight N hN) ↔ 0 < (central N).card := by
  rw [goldbach_mesh]
  constructor
  · intro hp
    by_contra! h
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero h), sum_empty, mul_zero] at hp
    exact lt_irrefl _ hp
  · intro hc
    have hp : 0 < N := by omega
    apply mul_pos (by positivity)
    apply sum_pos _ (card_pos.mp hc)
    intro p h
    obtain ⟨_, hp, hq, _⟩ := mem_filter.mp h
    exact mul_pos (Real.log_pos (by exact_mod_cast hp.one_lt))
      (Real.log_pos (by exact_mod_cast hq.one_lt))

end ConditionalGoldbach.PowerBand

end

/-!
# How much mass is retained?

Each removed interval has length 1/N. The reflection doubles the total
length at most, and distinct centers have distinct prime bases.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open MeasureTheory Set
namespace ConditionalGoldbach.PowerBand

theorem card_powers_sq (N : ℕ) (he : Even N) : 3 * (powers N).card ^ 2 ≤ 2 * N := by
  have hs : bases N ⊆ Finset.Icc 1 (2 * N / 3).sqrt := by
    intro p hp
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hp
    have hb := (Finset.mem_filter.mp hn).2.2.2.2.2
    have h2 := Nat.pow_le_pow_right (Nat.minFac_pos n) (order_ge_two N)
    rw [sq] at h2
    exact Finset.mem_Icc.mpr ⟨Nat.minFac_pos n, Nat.le_sqrt.mpr (by omega)⟩
  have hc := Finset.card_le_card hs
  rw [bases, Finset.card_image_of_injOn (minFac_injective N he), Nat.card_Icc,
    Nat.add_sub_cancel] at hc
  have := (Nat.pow_le_pow_left hc 2).trans (Nat.sqrt_le' _)
  omega

private def cuts (N : ℕ) (c : ℕ → ℝ) : Set ℝ :=
  ⋃ k ∈ powers N, Icc (c k - 1 / (2 * N)) (c k + 1 / (2 * N))

private theorem cuts_compact (N : ℕ) (c : ℕ → ℝ) : IsCompact (cuts N c) := by
  exact (powers N).finite_toSet.isCompact_biUnion (fun _ _ => isCompact_Icc)

private theorem cuts_measure (N : ℕ) (c : ℕ → ℝ) :
    volume.real (cuts N c) ≤ (powers N).card / (N : ℝ) := by
  unfold cuts
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  calc
    _ ≤ ∑ _k ∈ powers N, 1 / (N : ℝ) := by
      apply Finset.sum_le_sum
      intro k _
      rw [Real.volume_real_Icc, max_le_iff]
      exact ⟨by ring_nf; exact le_rfl, by positivity⟩
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

private theorem mask_one_of_far (N : ℕ) {x : ℝ}
    (hfar : ∀ k ∈ powers N, ¬ |(N : ℝ) * x - k| < 1 / 2) : mask N x = 1 := by
  apply Finset.prod_eq_one
  intro k hk
  suffices bump (N * x - k) = 0 by rw [this, sub_zero]
  by_contra hn
  have hs : (N : ℝ) * x - k ∈ Function.support (⇑bump) := hn
  rw [bump.support_eq] at hs
  exact hfar k hk (by simpa [Metric.mem_ball, Real.dist_eq, bump] using hs)

private theorem level_measure {φ : ℝ → ℝ} (hw : IsWeight φ) :
    volume.real (Icc 0 1 ∩ {x | φ x = 1}) ≤ weightMass φ := by
  let s := Icc 0 1 ∩ {x | φ x = 1}
  have hmeas : MeasurableSet s :=
    measurableSet_Icc.inter (isClosed_eq hw.continuous continuous_const).measurableSet
  rw [weightMass, intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
  calc
    _ = ∫ _x in s, (1 : ℝ) := by rw [setIntegral_const, smul_eq_mul, mul_one]
    _ = ∫ x in s, φ x ^ 2 := by
      apply setIntegral_congr_fun hmeas
      intro x hx
      simp [show φ x = 1 from hx.2]
    _ ≤ _ := setIntegral_mono_set (hw.continuous.pow 2).integrableOn_Icc
      (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ fun _ hx => hx.1)

/-- The bound depends only on the number of centers, without estimating
overlaps between the original and reflected intervals. -/
theorem mesh_mass (N : ℕ) (hN : 41 ≤ N) (he : Even N) :
    1 / 3 - 2 / (3 * (N : ℝ)) - 2 * (powers N).card / (N : ℝ) ≤
      weightMass (meshWeight N hN) := by
  have hp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hw := mesh_isWeight N hN he
  let c : ℕ → ℝ := fun k => (k : ℝ) / N
  let d : ℕ → ℝ := fun k => 1 - c k
  let s := Icc 0 1 ∩ {x | meshWeight N hN x = 1}
  let a : ℝ := 1 / 3 + 1 / (3 * N)
  let b : ℝ := 2 / 3 - 1 / (3 * N)
  have hs : IsCompact s := isCompact_Icc.inter_right (isClosed_eq hw.continuous continuous_const)
  have hcover : Icc a b ⊆ s ∪ (cuts N c ∪ cuts N d) := by
    intro x hx
    obtain ⟨hl, hu⟩ := hx
    unfold a at hl
    unfold b at hu
    by_cases h : x ∈ cuts N c ∪ cuts N d
    · exact Or.inr h
    have h0 : 0 < 1 / (3 * (N : ℝ)) := by positivity
    left
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    have hpl : plateau N hN x = 1 := by
      apply (plateau N hN).one_of_mem_closedBall
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      change -(1 / 6 - 1 / (3 * (N : ℝ))) ≤ x - 1 / 2 ∧
        x - 1 / 2 ≤ 1 / 6 - 1 / (3 * (N : ℝ))
      constructor <;> linarith
    have hm : mask N x = 1 := by
      apply mask_one_of_far
      intro k hk hh
      obtain ⟨h1, h2⟩ := abs_lt.mp hh
      apply h
      left
      refine mem_iUnion₂.mpr ⟨k, hk, ?_⟩
      unfold c
      constructor <;> field_simp <;> linarith
    have hm' : mask N (1 - x) = 1 := by
      apply mask_one_of_far
      intro k hk hh
      obtain ⟨h1, h2⟩ := abs_lt.mp hh
      apply h
      right
      refine mem_iUnion₂.mpr ⟨k, hk, ?_⟩
      unfold d c
      constructor <;> field_simp <;> linarith
    change meshWeight N hN x = 1
    rw [meshWeight, hpl, hm, hm', one_mul, one_mul]
  have ht := (hs.union ((cuts_compact N c).union (cuts_compact N d))).measure_lt_top (μ := volume)
  have hle := (measureReal_mono hcover ht.ne).trans (measureReal_union_le _ _)
  have hh := (measureReal_union_le (μ := volume) (cuts N c) (cuts N d)).trans
    (add_le_add (cuts_measure N c) (cuts_measure N d))
  have hlevel : volume.real s ≤ weightMass (meshWeight N hN) := level_measure hw
  rw [Real.volume_real_Icc] at hle
  have hlen := (le_max_left _ _).trans hle
  unfold a b at hlen
  simp only [div_eq_mul_inv] at hlen hh ⊢
  linarith only [hlen, hh, hlevel]

/-- A uniform lower bound throughout the analytic range. -/
theorem mesh_mass_tail (N : ℕ) (hN : 22027 ≤ N) (he : Even N) :
    (8 : ℝ) / 25 ≤ weightMass (meshWeight N (by omega)) := by
  have hn : (22027 : ℝ) ≤ N := by exact_mod_cast hN
  have hp : (0 : ℝ) < N := by linarith
  have hsq : (3 : ℝ) * (powers N).card ^ 2 ≤ 2 * N := by exact_mod_cast card_powers_sq N he
  have hm : 180 * ((powers N).card : ℝ) ≤ N := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show (0 : ℝ) < 180 * (powers N).card + N by linarith)]
  apply le_trans _ (mesh_mass N (by omega) he)
  field_simp
  linarith

end ConditionalGoldbach.PowerBand

end
