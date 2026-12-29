module

public import ConditionalGoldbach.Proofs.Main
public import ConditionalGoldbach.Proofs.Asymptotics
public import ConditionalGoldbach.Proofs.PrimePowers

/-! The paper's unnumbered prime-pair consequence, combining prime-power removal,
counting inequalities, and the proved conditional asymptotic in Theorem 1.1. -/
public section

set_option autoImplicit false
noncomputable section
open scoped Topology
open Filter
namespace ConditionalGoldbach

theorem primePair_consequence (φ : ℝ → ℝ) (hφ : IsWeight φ)
    (hGRH : EvenEventually GRH) (hSpectral : HypothesisR ∨ ∃ h, HypothesisS h) :
    ∃ C : ℝ, 0 < C ∧ EvenEventually (fun N =>
      C * singularSeries N * N / Real.log N ^ 2 ≤ (PrimePairCount N : ℝ)) := by
  have hexS : ∃ h, HypothesisS h := by
    rcases hSpectral with hR | hS
    · exact ⟨fun N => Real.log (N : ℝ),
        theorem_1_2_hypothesisR_implies_S hR _ isAdmissible_log⟩
    · exact hS
  obtain ⟨h, hS⟩ := hexS
  obtain ⟨K, _, hK⟩ := theorem_1_1 φ hφ
  have hasym := (hK h hGRH hS).2 (1 / 2) (by norm_num)
  have hm : 0 < weightMass φ := weightMass_pos hφ
  have hε : 0 < weightMass φ * C2 / 2 := div_pos (mul_pos hm C2_pos) (by norm_num)
  have hbad := evenEventually_of_eventually
    ((tendsto_order.1 tendsto_prime_power_error).2 (weightMass φ * C2 / 2) hε)
  refine ⟨weightMass φ / 4, by positivity, ?_⟩
  obtain ⟨k, hk⟩ := hasym.and (hbad.and evenEventually_large)
  refine ⟨k, fun N hNk he => ?_⟩
  rcases hk N hNk he with ⟨happrox, hbadsmall, hlarge⟩
  rcases large_parameters hlarge with ⟨hN4, hlog, _⟩
  have hN : 0 < N := by omega
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
  have hden : 0 < weightMass φ * singularSeries N := mul_pos hm (singularSeries_pos N)
  change |goldbach N φ / (weightMass φ * singularSeries N) - 1| < 1 / 2 at happrox
  have hratio : (1 / 2 : ℝ) < goldbach N φ / (weightMass φ * singularSeries N) := by
    linarith [(abs_lt.1 happrox).1]
  have hgold := (lt_div_iff₀ hden).1 hratio
  have hbadupper : badGoldbachMass N φ ≤ weightMass φ * singularSeries N / 4 := by
    have hbase := mul_le_mul_of_nonneg_left (singularSeries_uniform_lower N) hm.le
    calc
      _ ≤ 4 * Real.log N ^ 2 / Real.sqrt N := badGoldbachMass_le_sqrt N hN φ hφ
      _ ≤ weightMass φ * C2 / 2 := hbadsmall.le
      _ ≤ weightMass φ * singularSeries N / 4 := by linarith
  have hcount := goldbach_le_badGoldbachMass_add_primePairCount N hN φ hφ
  have hcountprod : (weightMass φ / 4) * singularSeries N ≤
      (Real.log N ^ 2 / N) * (PrimePairCount N : ℝ) := by linarith
  apply (div_le_iff₀ (sq_pos_of_pos hlog)).2
  calc
    _ ≤ ((Real.log N ^ 2 / N) * (PrimePairCount N : ℝ)) * N :=
      mul_le_mul_of_nonneg_right hcountprod hNR.le
    _ = (PrimePairCount N : ℝ) * Real.log N ^ 2 := by
      field_simp

end ConditionalGoldbach

/-!
# A one-sided sufficient criterion for prime-pair lower bounds

Test the residual operator only on the Riesz vector of one fixed weight.
The criterion assumes a positive fixed margin. It does not establish that margin.
-/

@[expose] public section

open Filter
namespace ConditionalGoldbach

noncomputable def signedResidual (N : ℕ) [NeZero N] (ha : alpha N < beta) (φ : ℝ → ℝ) : ℝ :=
  (paperInner (residualOperator ha N (rieszVector N φ)) (rieszVector N φ)).re

theorem signedResidual_eq (N : ℕ) [NeZero N] (he : Even N)
    (hlarge : Real.exp 10 < (N : ℝ)) (hg : GRH N)
    (φ : ℝ → ℝ) (hw : IsWeight φ) (ha : alpha N < beta) :
    signedResidual N ha φ = weightMass φ * singularSeries N - goldbach N φ := by
  simpa only [signedResidual, Complex.ofReal_re] using
    congrArg Complex.re (theorem_7_1 N he hlarge hg φ hw ha).1.symm

/-- A bound at a single N. The sign is important here. -/
theorem count_bound_of_residual (N : ℕ) [NeZero N] (he : Even N)
    (hlarge : Real.exp 10 < (N : ℝ)) (hg : GRH N)
    (φ : ℝ → ℝ) (hw : IsWeight φ) (ha : alpha N < beta) :
    weightMass φ * singularSeries N - signedResidual N ha φ - primePowerLoss N ≤
      (Real.log N ^ 2 / N) * (PrimePairCount N : ℝ) := by
  have hp : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  rw [signedResidual_eq N he hlarge hg φ hw ha, sub_sub_cancel]
  linarith only [badGoldbachMass_le_loss N hp φ hw,
    goldbach_le_badGoldbachMass_add_primePairCount N hp φ hw]

/-- A one-sided estimate in one direction with a fixed margin δ. -/
def ResidualMargin (φ : ℝ → ℝ) (δ : ℝ) : Prop :=
  EvenEventually fun N => ∀ (nz : NeZero N) (ha : alpha N < beta),
    @signedResidual N nz ha φ ≤ (weightMass φ - δ) * singularSeries N

/-- A sufficient operator estimate. Its right hand side need not be o(𝔖(N)). -/
def NormMargin (φ : ℝ → ℝ) (δ : ℝ) : Prop :=
  EvenEventually fun N => ∀ (nz : NeZero N) (ha : alpha N < beta),
    Real.exp 2 * weightEnergy φ * ‖@residualOperator (alpha N) ha N nz‖ ≤
      (weightMass φ - δ) * singularSeries N

theorem NormMargin.toResidual {φ : ℝ → ℝ} {δ : ℝ} (h : NormMargin φ δ)
    (hw : IsWeight φ) (hg : EvenEventually GRH) : ResidualMargin φ δ := by
  obtain ⟨k, hk⟩ := EvenEventually.and h (hg.and evenEventually_large)
  refine ⟨k, fun N hn he nz ha => ?_⟩
  obtain ⟨hbound, hG, hlarge⟩ := hk N hn he
  rw [signedResidual_eq N he hlarge hG φ hw ha]
  exact (le_abs_self _).trans ((theorem_7_1_uniform N he hlarge hG φ hw ha).trans
    (hbound nz ha))

/-- Every c below the margin is admissible. The threshold may depend on c. -/
theorem primePair_lower_of_margin {φ : ℝ → ℝ} {δ c : ℝ} (hw : IsWeight φ)
    (hg : EvenEventually GRH) (h : ResidualMargin φ δ) (hlt : c < δ) :
    EvenEventually (fun N =>
      c * singularSeries N * N / Real.log N ^ 2 ≤ (PrimePairCount N : ℝ)) := by
  have hdiff := sub_pos.mpr hlt
  have hsmall := evenEventually_of_eventually
    ((tendsto_order.1 tendsto_prime_power_error).2 ((δ - c) * (2 * C2))
      (mul_pos hdiff (mul_pos (by norm_num) C2_pos)))
  obtain ⟨k, hk⟩ := EvenEventually.and h (hg.and (hsmall.and evenEventually_large))
  refine ⟨k, fun N hn he => ?_⟩
  obtain ⟨hmargin, hG, herror, hlarge⟩ := hk N hn he
  obtain ⟨h4, hlog, ha⟩ := large_parameters hlarge
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  let : NeZero N := ⟨by omega⟩
  have hloss : primePowerLoss N ≤ (δ - c) * singularSeries N :=
    (min_le_left _ _).trans (herror.le.trans
      (mul_le_mul_of_nonneg_left (singularSeries_uniform_lower N) hdiff.le))
  have hcount : c * singularSeries N ≤ (Real.log N ^ 2 / N) * (PrimePairCount N : ℝ) := by
    linarith only [hloss, hmargin inferInstance ha,
      count_bound_of_residual N he hlarge hG φ hw ha]
  apply (div_le_iff₀ (sq_pos_of_pos hlog)).mpr
  calc
    _ ≤ (Real.log N ^ 2 / N * (PrimePairCount N : ℝ)) * N :=
      mul_le_mul_of_nonneg_right hcount hN.le
    _ = (PrimePairCount N : ℝ) * Real.log N ^ 2 := by field_simp

end ConditionalGoldbach

-- Close the preceding sections to keep their open namespaces local.
end
end
end

/-!
# A residual with an explicit main term and no prime-power loss

The lower bound on the main term is unconditional. A strict upper bound
on the signed residual is a separate hypothesis, even under GRH.
-/

@[expose] public section

set_option autoImplicit false
open Finset
namespace ConditionalGoldbach.PowerBand

theorem mesh_main_lower (N : ℕ) (hN : 22027 ≤ N) (he : Even N) :
    (9 : ℝ) / 25 ≤ weightMass (meshWeight N (by omega)) * singularSeries N := by
  have hs : (9 : ℝ) / 8 ≤ singularSeries N := by
    linarith only [singularSeries_uniform_lower N, C2_lower]
  exact (show (9 : ℝ) / 25 = 8 / 25 * (9 / 8) by norm_num).le.trans
    (mul_le_mul (mesh_mass_tail N hN he) hs (by norm_num)
      (weightMass_nonneg _))

/-- At fixed N, characterize precisely what a strict inequality buys. -/
theorem mesh_residual_iff (N : ℕ) [NeZero N] (hN : 41 ≤ N) (he : Even N)
    (hlarge : Real.exp 10 < (N : ℝ)) (hg : GRH N) (ha : alpha N < beta) :
    signedResidual N ha (meshWeight N hN) < weightMass (meshWeight N hN) * singularSeries N ↔
      0 < (central N).card := by
  rw [signedResidual_eq N he hlarge hg _ (mesh_isWeight N hN he) ha,
    sub_lt_self_iff, goldbach_mesh_pos_iff]

/-- Any successful test with the localized loss yields an ordered pair
when the midpoint is not prime. This direction does not use GRH. -/
theorem central_of_weighted (N : ℕ) (hN : 41 ≤ N) (hmid : ¬(N / 2).Prime)
    {φ : ℝ → ℝ} (hw : IsWeight φ) (h : weightedLoss N φ < goldbach N φ) :
    0 < (central N).card := by
  rw [central_card N hN hmid]
  by_contra! hzero
  have hc := goldbach_le_badGoldbachMass_add_primePairCount N (by omega) φ hw
  rw [Nat.eq_zero_of_le_zero hzero, Nat.cast_zero, mul_zero, add_zero] at hc
  exact h.not_ge (hc.trans (bad_le_weighted N hN φ hw))

/-- The main term minus the signed residual already counts only primes. -/
theorem mesh_count_bound (N : ℕ) [NeZero N] (hN : 22027 ≤ N) (he : Even N)
    (hlarge : Real.exp 10 < (N : ℝ)) (hg : GRH N) (ha : alpha N < beta) :
    9 / 25 - signedResidual N ha (meshWeight N (by omega)) ≤
      (Real.log N ^ 2 / N) * (PrimePairCount N : ℝ) := by
  have h41 : 41 ≤ N := by omega
  have hw := mesh_isWeight N h41 he
  have hc := goldbach_le_badGoldbachMass_add_primePairCount N (by omega) _ hw
  have hb := bad_le_weighted N h41 _ hw
  rw [weightedLoss_mesh] at hb
  rw [signedResidual_eq N he hlarge hg _ hw ha]
  linarith only [mesh_main_lower N hN he, hb, hc]

end ConditionalGoldbach.PowerBand

end

/-!
# A limitation of the adaptive weight

The transition near the left endpoint has length at most 2/N. This forces
linear growth of the actual weightEnergy in the upstream norm inequality.
The result imposes no lower bound on the signed residual itself.
-/

@[expose] public section
set_option autoImplicit false
open MeasureTheory Set
namespace ConditionalGoldbach.PowerBand

private theorem even_not_mem {n N : ℕ} (he : Even N) (hn : Even n) : n ∉ powers N := by
  intro h
  exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) (even_iff_two_dvd.mp hn)
    (even_iff_two_dvd.mp he) (Finset.mem_filter.mp h).2.2.1

theorem mesh_transition (N : ℕ) (hN : 41 ≤ N) (he : Even N) :
    ∃ y : ℝ, 1 / 3 < y ∧ y ≤ 1 ∧ (y - 1 / 3) * N ≤ 2 ∧ meshWeight N hN y = 1 := by
  let n := 2 * (N / 6 + 1)
  have hl : N < 3 * n := by unfold n; omega
  have hu : 3 * n < 2 * N := by unfold n; omega
  have hi : 3 * n ≤ N + 6 := by unfold n; omega
  have hn : Even n := even_iff_two_dvd.mpr ⟨N / 6 + 1, rfl⟩
  have hm : Even (N - n) := (Nat.even_sub (by omega : n ≤ N)).mpr (iff_of_true he hn)
  have hp : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hl' : (N : ℝ) < 3 * n := by exact_mod_cast hl
  have hu' : 3 * (n : ℝ) < 2 * N := by exact_mod_cast hu
  have hi' : 3 * (n : ℝ) ≤ N + 6 := by exact_mod_cast hi
  refine ⟨n / (N : ℝ), ?_, ?_, ?_, mesh_one N hN hl hu (even_not_mem he hn) (even_not_mem he hm)⟩
  · rw [lt_div_iff₀ hp]
    linarith
  · rw [div_le_iff₀ hp]
    linarith
  · rw [sub_mul, div_mul_cancel₀ _ hp.ne']
    linarith

private theorem energy_pointwise (u v t : ℝ) (hu : 1 / 3 ≤ u) :
    t * (-v / u ^ 2) ≤ 27 * (v ^ 2 / u) + (t / 2) ^ 2 := by
  have hp : 0 < u := by linarith
  have h3 : 1 ≤ 27 * u ^ 3 := by
    linarith only [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 3) hu 3]
  have hs : (-v / u ^ 2) ^ 2 ≤ 27 * (v ^ 2 / u) := by
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right h3 (sq_nonneg v)]
  nlinarith only [hs, sq_nonneg (-v / u ^ 2 - t / 2)]

/-- A lower bound for any admissible weight making the same rapid transition. -/
theorem energy_of_transition {φ : ℝ → ℝ} (hw : IsWeight φ) {y t : ℝ}
    (hy : 1 / 3 < y) (h1 : y ≤ 1) (ht : 0 < t) (hshort : (y - 1 / 3) * t ≤ 2)
    (ha : φ (1 / 3) = 0) (hb : φ y = 1) :
    t ≤ 108 * Real.pi * weightEnergy φ := by
  let f := fun u => companion φ u / u
  let g := fun u => -derivativeWeight φ u / u ^ 2
  let e := fun u => derivativeWeight φ u ^ 2 / u
  have hp (u : ℝ) (hu : u ∈ Icc (1 / 3) y) : 0 < u := by linarith [hu.1]
  have hg : IntervalIntegrable g volume (1 / 3) y := by
    apply ContinuousOn.intervalIntegrable_of_Icc hy.le
    exact (derivativeWeight_continuous hw).neg.continuousOn.div
      (continuous_id.pow 2).continuousOn fun u hu => pow_ne_zero _ (hp u hu).ne'
  have hder (u : ℝ) (hu : u ∈ uIcc (1 / 3) y) : HasDerivAt f (g u) u := by
    rw [uIcc_of_le hy.le] at hu
    have hd := ((companion_contDiff hw).differentiable (by norm_num) u).hasDerivAt
    have h := hd.div (hasDerivAt_id' u) (hp u hu).ne'
    convert h using 1
    simp only [g, derivativeWeight]
    ring
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hg
  have hfa : f (1 / 3) = 0 := by simp only [f, companion, ha, mul_zero, zero_div]
  have hfy : 1 ≤ f y := by
    have hpos : 0 < y := by linarith
    simp only [f, companion, hb, mul_one]
    rw [le_div_iff₀ hpos, one_mul]
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  rw [hfa, sub_zero] at hft
  have he : IntegrableOn e (Ioi 0) :=
    (proposition_7_4_norm_integrals 1 (by decide) φ hw 0).1
  have hsub : Ioc (1 / 3) y ⊆ Ioi (0 : ℝ) := fun _ hu => lt_trans (by norm_num) hu.1
  have hi : IntervalIntegrable e volume (1 / 3) y :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hy.le).mpr (he.mono_set hsub)
  have htop : (∫ u in (1 / 3)..y, e u) ≤ ∫ u in Ioi (0 : ℝ), e u := by
    rw [intervalIntegral.integral_of_le hy.le]
    exact setIntegral_mono_set he
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu =>
        div_nonneg (sq_nonneg _) (le_of_lt hu))
      (ae_of_all _ fun _ hu => hsub hu)
  have hc : IntervalIntegrable (fun _ => (t / 2) ^ 2) volume (1 / 3) y := intervalIntegrable_const
  have hle := intervalIntegral.integral_mono_on hy.le (hg.const_mul t)
    ((hi.const_mul 27).add hc)
    (fun u hu => energy_pointwise u (derivativeWeight φ u) t hu.1)
  rw [intervalIntegral.integral_const_mul, hft, intervalIntegral.integral_add (hi.const_mul 27) hc,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hle
  have haux : t ≤ 54 * ∫ u in Ioi (0 : ℝ), e u := by
    nlinarith only [hle, htop, mul_le_mul_of_nonneg_left hfy ht.le,
      mul_le_mul_of_nonneg_right hshort ht.le]
  refine haux.trans_eq ?_
  unfold weightEnergy e
  field_simp
  ring

theorem mesh_energy_lower (N : ℕ) (hN : 41 ≤ N) (he : Even N) :
    (N : ℝ) ≤ 108 * Real.pi * weightEnergy (meshWeight N hN) := by
  obtain ⟨y, hy, h1, ht, hb⟩ := mesh_transition N hN he
  refine energy_of_transition (mesh_isWeight N hN he) hy h1
    (by exact_mod_cast (show 0 < N by omega)) ht ?_ hb
  by_contra hn
  exact lt_irrefl _ (mesh_support hN hn).1

theorem mesh_mass_upper (N : ℕ) (hN : 41 ≤ N) (he : Even N) :
    weightMass (meshWeight N hN) ≤ 1 / 3 := by
  have hw := mesh_isWeight N hN he
  let f := fun u => meshWeight N hN u ^ 2
  have hs : Function.support f ⊆ Ioc (1 / 3) (2 / 3) := by
    intro x hx
    have hn : meshWeight N hN x ≠ 0 := fun hz => hx (by simp [f, hz])
    obtain ⟨hl, hu⟩ := mesh_support hN hn
    exact ⟨hl, hu.le⟩
  have hs' : Function.support f ⊆ Ioc 0 1 :=
    hs.trans (Ioc_subset_Ioc (by norm_num) (by norm_num))
  change (∫ u in (0 : ℝ)..1, f u) ≤ 1 / 3
  rw [intervalIntegral.integral_eq_integral_of_support_subset hs',
    ← intervalIntegral.integral_eq_integral_of_support_subset hs]
  have hi : IntervalIntegrable f volume (1 / 3) (2 / 3) :=
    (hw.continuous.pow 2).intervalIntegrable _ _
  calc
    _ ≤ ∫ _u in (1 / 3 : ℝ)..(2 / 3), (1 : ℝ) := by
      apply intervalIntegral.integral_mono_on (by norm_num) hi intervalIntegrable_const
      intro u _
      exact pow_le_one₀ (hw.nonneg u) (hw.le_one u)
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num

/-- Any successful use of the upstream uniform norm bound with this weight
forces the normalized operator norm to be less than 36π/(exp(2) N). -/
theorem mesh_norm_necessary (N : ℕ) [NeZero N] (hN : 41 ≤ N) (he : Even N)
    (ha : alpha N < beta)
    (h : Real.exp 2 * weightEnergy (meshWeight N hN) * ‖residualOperator ha N‖ <
      weightMass (meshWeight N hN) * singularSeries N) :
    Real.exp 2 * N * ‖residualOperator ha N‖ < 36 * Real.pi * singularSeries N := by
  have hp := mul_le_mul_of_nonneg_right (mesh_mass_upper N hN he) (singularSeries_pos N).le
  have hle := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mesh_energy_lower N hN he) (Real.exp_pos 2).le)
    (norm_nonneg (residualOperator ha N))
  have hlt := mul_lt_mul_of_pos_left (h.trans_le hp) Real.pi_pos
  linarith only [hle, hlt]

end ConditionalGoldbach.PowerBand

end
