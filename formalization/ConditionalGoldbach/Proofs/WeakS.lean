module

public import ConditionalGoldbach.Proofs.PrimePairs
public import ConditionalGoldbach.Proofs.Elementary
public import ConditionalGoldbach.Definitions.Hypotheses

/-!
Weak form of the spectral zero-free hypothesis.

Hypothesis S of the paper fixes a positive function `h` tending to infinity and
asks that the spectral function have no zero in `Re q > 1 - zeroFreeWidth N h`,
where

`zeroFreeWidth N h = h N ^ 2 * (log N) ^ 3 / (N * singularSeries N)`.

GRH alone already yields a zero-free region of the same shape, but with a width
that falls short of the one demanded by Hypothesis S. The formal shadow of that
region is the family of hypotheses below: for a fixed factor `0 < c ≤ 1`, the
width is `c * zeroFreeWidth N h`. Nothing else about the spectral data changes.

The main result, `goldbach_of_weakS`, shows that any positive factor `c` still
gives the paper's prime-pair consequence, at the cost of replacing `h` by
`sqrt c * h` (equivalently, of inflating the implied constant by `1 / sqrt c`).
The central-third representation statement follows as
`centralThird_of_weakS`.
-/

public section

set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate Topology
open MeasureTheory Filter Set Complex
namespace ConditionalGoldbach
attribute [local instance] Classical.propDecidable

/-- The height rescaled by `sqrt c`. -/
def scaledHeight (c : ℝ) (h : ℕ → ℝ) : ℕ → ℝ := fun N => Real.sqrt c * h N

/-- Hypothesis S with the zero-free width scaled by a fixed factor `c`. -/
def WeakS (c : ℝ) (h : ℕ → ℝ) : Prop :=
  IsAdmissible h ∧ EvenEventually (fun N => GRH N →
    ∀ (_hN : NeZero N) (ha : alpha N < beta),
      @SpectralZeroFree N _hN (alpha N) ha (c * zeroFreeWidth N h))

/-- The same weak hypothesis at a general cutoff parameter `c₀`. -/
def WeakSAt (c₀ c : ℝ) (h : ℕ → ℝ) : Prop :=
  IsAdmissible h ∧ EvenEventually (fun N => GRH N →
    ∀ (_ : NeZero N) (ha : alpha N c₀ < beta),
      SpectralZeroFree N (alpha N c₀) ha (c * zeroFreeWidth N h))

/-- Scaling `h` by `sqrt c` scales the zero-free width by `c`. -/
theorem zeroFreeWidth_scaledHeight {c : ℝ} (hc : 0 ≤ c) (h : ℕ → ℝ) (N : ℕ) :
    zeroFreeWidth N (scaledHeight c h) = c * zeroFreeWidth N h := by
  have hsq : (scaledHeight c h N) ^ 2 = c * h N ^ 2 := by
    simp only [scaledHeight, mul_pow, Real.sq_sqrt hc]
  unfold zeroFreeWidth
  rw [hsq]
  ring

/-- Hypothesis S is the weak hypothesis with factor one. -/
theorem weakS_of_hypothesisS {h : ℕ → ℝ} (hS : HypothesisS h) : WeakS 1 h := by
  obtain ⟨hAdm, hZero⟩ := hS
  refine ⟨hAdm, ?_⟩
  refine EvenEventually.mono hZero (fun N hN => ?_)
  intro hGRH hN' ha
  have hz := hN hGRH hN' ha
  simpa using hz

/-- A weak zero-free region with any positive factor is Hypothesis S for the
rescaled height `sqrt c * h`. -/
theorem hypothesisS_of_weakS {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) {h : ℕ → ℝ}
    (hW : WeakS c h) : HypothesisS (scaledHeight c h) := by
  obtain ⟨hAdm, hZero⟩ := hW
  obtain ⟨hpos, htend, hwidth⟩ := hAdm
  have hcpos : 0 < Real.sqrt c := Real.sqrt_pos.2 hc0
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro N hEven h4
    exact mul_pos hcpos (hpos N hEven h4)
  · intro B
    obtain ⟨N₀, hN₀⟩ := htend (B / Real.sqrt c)
    refine ⟨N₀, fun N hN he => ?_⟩
    change B ≤ scaledHeight c h N
    have hle : B / Real.sqrt c ≤ h N := hN₀ N hN he
    have hB : B = Real.sqrt c * (B / Real.sqrt c) :=
      (mul_div_cancel₀ B (ne_of_gt hcpos)).symm
    have hval : scaledHeight c h N = Real.sqrt c * h N := rfl
    rw [hval, hB]
    exact mul_le_mul_of_nonneg_left hle hcpos.le
  · obtain ⟨N₀, hN₀⟩ := hwidth
    refine ⟨N₀, fun N hN he => ?_⟩
    have hw : zeroFreeWidth N h ≤ 1 / 4 := hN₀ N hN he
    change zeroFreeWidth N (scaledHeight c h) ≤ 1 / 4
    rw [zeroFreeWidth_scaledHeight hc0.le]
    rcases le_total 0 (zeroFreeWidth N h) with hnn | hnonpos
    · have hle : c * zeroFreeWidth N h ≤ 1 * (1 / 4) :=
        mul_le_mul hc1 hw hnn zero_le_one
      linarith
    · have hlt : c * zeroFreeWidth N h ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hc0.le hnonpos
      linarith
  · obtain ⟨N₀, hN₀⟩ := hZero
    refine ⟨N₀, fun N hNge he => ?_⟩
    intro hGRH hNne ha
    have hz := hN₀ N hNge he hGRH hNne ha
    rw [← zeroFreeWidth_scaledHeight hc0.le h] at hz
    exact hz

/-- Weak Hypothesis S yields the paper's prime-pair consequence: eventually a
positive proportion of the central-third sums are prime pairs. -/
theorem goldbach_of_weakS (φ : ℝ → ℝ) (hφ : IsWeight φ) {c : ℝ} (hc0 : 0 < c)
    (hc1 : c ≤ 1) (hGRH : EvenEventually GRH) {h : ℕ → ℝ} (hW : WeakS c h) :
    ∃ C : ℝ, 0 < C ∧ EvenEventually (fun N =>
      C * singularSeries N * N / Real.log N ^ 2 ≤ (PrimePairCount N : ℝ)) :=
  primePair_consequence φ hφ hGRH
    (Or.inr ⟨scaledHeight c h, hypothesisS_of_weakS hc0 hc1 hW⟩)

/-- Every sufficiently large even `N` has a prime pair in its central third,
assuming a weak spectral zero-free region and GRH. -/
theorem centralThird_of_weakS (φ : ℝ → ℝ) (hφ : IsWeight φ) {c : ℝ} (hc0 : 0 < c)
    (hc1 : c ≤ 1) (hGRH : EvenEventually GRH) {h : ℕ → ℝ} (hW : WeakS c h) :
    EvenEventually (fun N => 0 < PrimePairCount N) := by
  obtain ⟨C, _hC, hbound⟩ := goldbach_of_weakS φ hφ hc0 hc1 hGRH hW
  obtain ⟨N₀, hN₀⟩ := hbound
  refine ⟨max N₀ 5, fun N hN he => ?_⟩
  have hb : C * singularSeries N * N / Real.log (N : ℝ) ^ 2 ≤ (PrimePairCount N : ℝ) :=
    hN₀ N (le_trans (le_max_left N₀ 5) hN) he
  have hN5 : 5 ≤ N := le_trans (le_max_right N₀ 5) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNgt : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos hNgt
  have hsq : 0 < Real.log (N : ℝ) ^ 2 := sq_pos_of_pos hlog
  have hSpos : 0 < singularSeries N := singularSeries_pos N
  have hnum : 0 < C * singularSeries N * N := by positivity
  have hpos : 0 < C * singularSeries N * N / Real.log (N : ℝ) ^ 2 := div_pos hnum hsq
  have hreal : (0 : ℝ) < (PrimePairCount N : ℝ) := lt_of_lt_of_le hpos hb
  exact_mod_cast hreal

end ConditionalGoldbach
