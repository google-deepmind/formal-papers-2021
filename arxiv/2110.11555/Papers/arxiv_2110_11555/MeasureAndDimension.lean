module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Dalaklis, Kiko Kawamura, Tobey
   Mathis, Michalis Paizanis, "The partial derivative of Okamoto's functions with respect to the
   parameter", arXiv:2110.11555, https://arxiv.org/abs/2110.11555. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Geometric.MeasureDimension
public import PaperLib.NumberTheory.NormalNumber.Cylinders
public import PaperLib.Probability.RandomWalk.CauchyRecurrence
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Papers.arxiv_2110_11555.InfiniteDerivatives
public import TauCeti.Probability.StrongLaw

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.MeasureTheory.Measure.Hausdorff
import TauCeti.Probability.Independence.InfinitePi

/-!
# Digit-1 Frequency Criterion, Lebesgue Measure Zero, and Hausdorff Dimension One

This module formalizes the second half of Section 3 (`` and Corollary 3.2) of
Dalaklis, Kawamura, Mathis, and Paizanis (`arXiv:2110.11555v2`), together with concrete boundary
and interior witnesses:

1. **Asymptotic digit-1 frequency `p_1(x)` and Corollary 3.1 (``)**:
   defining `hasTernaryOneFreq x p` (`I_1(1, n; x) / n → p`) and `ternaryOneFreq x`, we prove
   that for `x ∈ [0, 1]`, `p_1(x) < 1 / 3` implies `K'(x) = K'_+(x) = K'_-(x) = +∞` and
   `p_1(x) > 1 / 3` implies `K'(x) = K'_+(x) = K'_-(x) = -∞`.
2. **Lebesgue measure zero of `F := {x ∈ [0, 1] : K'(x) = ±∞}` (Corollary 3.2, Part I)**:
   on the uniform ternary product space `(ℕ → Fin 3)`, the step sequence `1 - 3 · 1_{ω_i = 1}`
   forms a mean-zero i.i.d. random walk whose return probabilities at horizons `m = 3 k` are
   `C(3k, k) 4^k / 27^k ≥ 4 / (9 k)`, hence non-summable. By the Chung–Fuchs renewal recurrence
   criterion (`ProbabilityTheory.frequently_abs_sum_lt_of_not_summable_visit_prob`), the walk
   re-enters `(-1, 1)` infinitely often almost surely; transferring finite-horizon cylinder sets
   to `Real.radixCylinder 3` yields `MeasureTheory.volume infiniteDerivSet = 0`.
3. **Hausdorff dimension one of `F` (Corollary 3.2, Part II)**:
   using symmetric biased ternary Bernoulli product measures `ternaryFin3Measure` with digit-1
   weight `α ∈ (0, 1 / 3)`, `TauCeti.Probability.strong_law_ae_infinitePi`, carry-free
   ball-to-cylinder containment `Metric.ball x (3⁻ᵐ) ⊆ Real.radixCylinder 3`, and the mass
   distribution principle (`MeasureTheory.ofReal_le_dimH_of_forall_le_lowerPointwiseDim`), we show
   `dimH infiniteDerivSet ≥ H(α) / log 3` and let `α → (1 / 3)⁻` to prove
   `MeasureTheory.dimH infiniteDerivSet = 1`.
4. **Non-vacuity and boundary witnesses**:
   * `x = 0` (`p_1(0) = 0 < 1 / 3`) has `K'(0) = +∞`.
   * `x = 1 / 2` (`1 / 2 = 0.111..._3`, `p_1(1 / 2) = 1 > 1 / 3`) has `K'(1 / 2) = -∞`.
   * `x = 11 / 26` (`11 / 26 = 0.102102..._3`, `p_1(11 / 26) = 1 / 3`) lies in the boundary case
     where `n - 3 I_1(1, n; 11 / 26)` oscillates in `{-2, -1, 0}` and `K'` is neither `+∞` nor
     `-∞`.

## Main declarations

* `hasTernaryOneFreq`, `existsTernaryOneFreq`, `ternaryOneFreq`, `hasTernaryOneFreq_ternaryOneFreq`,
  `hasTernaryOneFreq.ternaryOneFreq_eq`.
* `kawamuraFun_hasPosInfDeriv_of_freq_lt`, `kawamuraFun_hasNegInfDeriv_of_freq_gt`,
  `kawamuraFun_hasPosInfDeriv_of_ternaryOneFreq_lt`,
  `kawamuraFun_hasNegInfDeriv_of_ternaryOneFreq_gt`.
* `infiniteDerivPosSet`, `infiniteDerivNegSet`, `infiniteDerivSet`,
  `volume_infiniteDerivSet_eq_zero`, `dimH_infiniteDerivSet_eq_one`.
* `hasTernaryOneFreq_zero`, `zero_mem_infiniteDerivPosSet`, `hasTernaryOneFreq_one_half`,
  `one_half_mem_infiniteDerivNegSet`, `hasTernaryOneFreq_eleven_twenty_sixths`.

## Source correspondence

* `Draft-Okamoto-partial_derivative.tex` (`arXiv:2110.11555v2`):
  * Section 3, `` (Corollary 3.1) — `hasTernaryOneFreq`, `ternaryOneFreq`,
    `kawamuraFun_hasPosInfDeriv_of_freq_lt`, `kawamuraFun_hasNegInfDeriv_of_freq_gt`,
    `kawamuraFun_hasPosInfDeriv_of_ternaryOneFreq_lt`,
    `kawamuraFun_hasNegInfDeriv_of_ternaryOneFreq_gt`.
  * Section 3, Corollary 3.2 — `infiniteDerivPosSet`, `infiniteDerivNegSet`, `infiniteDerivSet`,
    `volume_infiniteDerivSet_eq_zero`, `dimH_infiniteDerivSet_eq_one`.

## Formalization Notes

None.
-/

@[expose] public section
open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped ENNReal NNReal BigOperators
namespace Papers.arxiv_2110_11555

/-! ### 1. Asymptotic Digit-1 Frequency `p_1(x)` and Corollary 3.1 (``) -/

section CorollaryOne

/-- `hasTernaryOneFreq x p` states that the asymptotic frequency of digit `1` in the canonical
ternary expansion of `x` exists and equals `p`: `I_1(1, n; x) / n → p` as `n → ∞`. -/
def hasTernaryOneFreq (x p : ℝ) : Prop :=
  Tendsto (fun n : ℕ ↦ (ternaryOneCount 1 n x : ℝ) / (n : ℝ)) atTop (𝓝 p)

/-- Definitional expansion of `hasTernaryOneFreq`. -/
theorem hasTernaryOneFreq_def (x p : ℝ) :
    hasTernaryOneFreq x p =
      Tendsto (fun n : ℕ ↦ (ternaryOneCount 1 n x : ℝ) / (n : ℝ)) atTop (𝓝 p) :=
  rfl

/-- `existsTernaryOneFreq x` states that `p_1(x) := lim_{n → ∞} I_1(1, n; x) / n` exists. -/
def existsTernaryOneFreq (x : ℝ) : Prop :=
  ∃ p : ℝ, hasTernaryOneFreq x p

/-- Definitional expansion of `existsTernaryOneFreq`. -/
theorem existsTernaryOneFreq_def (x : ℝ) :
    existsTernaryOneFreq x = ∃ p : ℝ, hasTernaryOneFreq x p :=
  rfl

/-- Asymptotic frequency `p_1(x) := lim_{n → ∞} I_1(1, n; x) / n` (defaulting to `0` when the
limit does not exist). -/
noncomputable def ternaryOneFreq (x : ℝ) : ℝ :=
  limUnder atTop (fun n : ℕ ↦ (ternaryOneCount 1 n x : ℝ) / (n : ℝ))

/-- Uniqueness of the asymptotic digit-1 frequency `p_1(x)`. -/
theorem hasTernaryOneFreq.eq {x p q : ℝ} (hp : hasTernaryOneFreq x p) (hq : hasTernaryOneFreq x q) :
    p = q :=
  tendsto_nhds_unique hp hq

/-- If `hasTernaryOneFreq x p`, then `ternaryOneFreq x = p`. -/
theorem hasTernaryOneFreq.ternaryOneFreq_eq {x p : ℝ} (hp : hasTernaryOneFreq x p) :
    ternaryOneFreq x = p :=
  hp.limUnder_eq

/-- If `existsTernaryOneFreq x`, then `hasTernaryOneFreq x (ternaryOneFreq x)`. -/
theorem hasTernaryOneFreq_ternaryOneFreq {x : ℝ} (hx : existsTernaryOneFreq x) :
    hasTernaryOneFreq x (ternaryOneFreq x) := by
  obtain ⟨p, hp⟩ := hx
  rwa [hp.ternaryOneFreq_eq]

/-- If `p_1(x) < 1 / 3`, then `n - 3 I_1(1, n; x) → +∞` as `n → ∞`. -/
theorem tendsto_sub_three_mul_ternaryOneCount_atTop_of_freq_lt {x p : ℝ}
    (hp : hasTernaryOneFreq x p) (hlt : p < 1 / 3) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) - 3 * (ternaryOneCount 1 n x : ℝ)) atTop atTop := by
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 3 * ((ternaryOneCount 1 n x : ℝ) / (n : ℝ)))
      atTop (𝓝 (1 - 3 * p)) :=
    tendsto_const_nhds.sub (hp.const_mul 3)
  have hmul := Filter.Tendsto.atTop_mul_pos (by linarith : 0 < 1 - 3 * p)
    tendsto_natCast_atTop_atTop h1
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn_ne]

/-- If `p_1(x) > 1 / 3`, then `n - 3 I_1(1, n; x) → -∞` as `n → ∞`. -/
theorem tendsto_sub_three_mul_ternaryOneCount_atBot_of_freq_gt {x p : ℝ}
    (hp : hasTernaryOneFreq x p) (hgt : 1 / 3 < p) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) - 3 * (ternaryOneCount 1 n x : ℝ)) atTop atBot := by
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 3 * ((ternaryOneCount 1 n x : ℝ) / (n : ℝ)))
      atTop (𝓝 (1 - 3 * p)) :=
    tendsto_const_nhds.sub (hp.const_mul 3)
  have hmul := Filter.Tendsto.atTop_mul_neg (by linarith : 1 - 3 * p < 0)
    tendsto_natCast_atTop_atTop h1
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn_ne]

/-- **Corollary 3.1 (``, `+∞` case)**:
for any `x ∈ [0, 1]`, if `p_1(x) = p < 1 / 3`, then `K'(x) = K'_+(x) = K'_-(x) = +∞`. -/
theorem kawamuraFun_hasPosInfDeriv_of_freq_lt {x p : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hp : hasTernaryOneFreq x p) (hlt : p < 1 / 3) :
    Tendsto (fun h : ℝ ↦ (kawamuraFun (x + h) - kawamuraFun x) / h) (𝓝[≠] 0) atTop ∧
    Tendsto (fun h : ℝ ↦ (kawamuraFun (x + h) - kawamuraFun x) / h) (𝓝[>] 0) atTop ∧
    Tendsto (fun h : ℝ ↦ (kawamuraFun (x + h) - kawamuraFun x) / h) (𝓝[<] 0) atTop := by
  have hlim := tendsto_sub_three_mul_ternaryOneCount_atTop_of_freq_lt hp hlt
  have hiff := kawamuraFun_hasPosInfDeriv_iff hx
  exact ⟨hiff.1.mpr hlim, hiff.2.1.mpr hlim, hiff.2.2.mpr hlim⟩

/-- **Corollary 3.1 (``, `-∞` case)**:
for any `x ∈ [0, 1]`, if `p_1(x) = p > 1 / 3`, then `K'(x) = K'_+(x) = K'_-(x) = -∞`. -/
theorem kawamuraFun_hasNegInfDeriv_of_freq_gt {x p : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hp : hasTernaryOneFreq x p) (hgt : 1 / 3 < p) :
    Tendsto (fun h : ℝ ↦ (kawamuraFun (x + h) - kawamuraFun x) / h) (𝓝[≠] 0) atBot ∧
    Tendsto (fun h : ℝ ↦ (kawamuraFun (x + h) - kawamuraFun x) / h) (𝓝[>] 0) atBot ∧
    Tendsto (fun h : ℝ ↦ (kawamuraFun (x + h) - kawamuraFun x) / h) (𝓝[<] 0) atBot := by
  have hlim := tendsto_sub_three_mul_ternaryOneCount_atBot_of_freq_gt hp hgt
  have hiff := kawamuraFun_hasNegInfDeriv_iff hx
  exact ⟨hiff.1.mpr hlim, hiff.2.1.mpr hlim, hiff.2.2.mpr hlim⟩

/-- **Corollary 3.1 (``, `+∞` case via `ternaryOneFreq`)**:
if `p_1(x)` exists and `p_1(x) < 1 / 3`, then `K'(x) = +∞`. -/
theorem kawamuraFun_hasPosInfDeriv_of_ternaryOneFreq_lt {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hex : existsTernaryOneFreq x) (hlt : ternaryOneFreq x < 1 / 3) :
    Tendsto (fun h : ℝ ↦ (kawamuraFun (x + h) - kawamuraFun x) / h) (𝓝[≠] 0) atTop :=
  (kawamuraFun_hasPosInfDeriv_of_freq_lt hx (hasTernaryOneFreq_ternaryOneFreq hex) hlt).1

/-- **Corollary 3.1 (``, `-∞` case via `ternaryOneFreq`)**:
if `p_1(x)` exists and `p_1(x) > 1 / 3`, then `K'(x) = -∞`. -/
theorem kawamuraFun_hasNegInfDeriv_of_ternaryOneFreq_gt {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hex : existsTernaryOneFreq x) (hgt : 1 / 3 < ternaryOneFreq x) :
    Tendsto (fun h : ℝ ↦ (kawamuraFun (x + h) - kawamuraFun x) / h) (𝓝[≠] 0) atBot :=
  (kawamuraFun_hasNegInfDeriv_of_freq_gt hx (hasTernaryOneFreq_ternaryOneFreq hex) hgt).1

end CorollaryOne

/-! ### 2. Set `F := {x ∈ [0, 1] : K'(x) = ±∞}` and Symmetric Ternary Product Measures -/

section TernaryProductMeasures

/-- Set of points in `[0, 1]` where `K'(x) = +∞`. -/
noncomputable def infiniteDerivPosSet : Set ℝ :=
  {x ∈ Icc (0 : ℝ) 1 |
    Tendsto (fun h : ℝ ↦ (kawamuraFun (x + h) - kawamuraFun x) / h) (𝓝[≠] 0) atTop}

/-- Set of points in `[0, 1]` where `K'(x) = -∞`. -/
noncomputable def infiniteDerivNegSet : Set ℝ :=
  {x ∈ Icc (0 : ℝ) 1 |
    Tendsto (fun h : ℝ ↦ (kawamuraFun (x + h) - kawamuraFun x) / h) (𝓝[≠] 0) atBot}

/-- Set `F := {x ∈ [0, 1] : K'(x) = ±∞}` from Corollary 3.2. -/
noncomputable def infiniteDerivSet : Set ℝ :=
  infiniteDerivPosSet ∪ infiniteDerivNegSet

/-- Membership characterization for `infiniteDerivSet`. -/
theorem mem_infiniteDerivSet_iff {x : ℝ} :
    x ∈ infiniteDerivSet ↔
      x ∈ Icc (0 : ℝ) 1 ∧
        (Tendsto (fun h : ℝ ↦ (kawamuraFun (x + h) - kawamuraFun x) / h) (𝓝[≠] 0) atTop ∨
          Tendsto (fun h : ℝ ↦ (kawamuraFun (x + h) - kawamuraFun x) / h) (𝓝[≠] 0) atBot) := by
  simp only [infiniteDerivSet, infiniteDerivPosSet, infiniteDerivNegSet, Set.mem_union,
    Set.mem_ofPred_eq]
  tauto

/-- `infiniteDerivSet` is contained in `[0, 1]`. -/
theorem infiniteDerivSet_subset_Icc : infiniteDerivSet ⊆ Icc (0 : ℝ) 1 := by
  intro x hx
  exact (mem_infiniteDerivSet_iff.mp hx).1

private noncomputable def ternaryFin3Measure (p0 p1 p2 : ℝ) : Measure (Fin 3) :=
  ENNReal.ofReal p0 • Measure.dirac 0 +
    ENNReal.ofReal p1 • Measure.dirac 1 +
    ENNReal.ofReal p2 • Measure.dirac 2

private lemma ternaryFin3Measure_singleton_zero {p0 p1 p2 : ℝ} :
    ternaryFin3Measure p0 p1 p2 {0} = ENNReal.ofReal p0 := by
  simp [ternaryFin3Measure]

private lemma ternaryFin3Measure_singleton_one {p0 p1 p2 : ℝ} :
    ternaryFin3Measure p0 p1 p2 {1} = ENNReal.ofReal p1 := by
  simp [ternaryFin3Measure]

private lemma ternaryFin3Measure_singleton_two {p0 p1 p2 : ℝ} :
    ternaryFin3Measure p0 p1 p2 {2} = ENNReal.ofReal p2 := by
  simp [ternaryFin3Measure]

private lemma isProbabilityMeasure_ternaryFin3Measure {p0 p1 p2 : ℝ}
    (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hsum : p0 + p1 + p2 = 1) :
    IsProbabilityMeasure (ternaryFin3Measure p0 p1 p2) where
  measure_univ := by
    simp only [ternaryFin3Measure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hp0 hp1, ← ENNReal.ofReal_add (add_nonneg hp0 hp1) hp2, hsum,
      ENNReal.ofReal_one]

private noncomputable def ternaryProductMeasure (p0 p1 p2 : ℝ) : Measure (ℕ → Fin 3) :=
  Measure.infinitePi fun _ : ℕ ↦ ternaryFin3Measure p0 p1 p2

private lemma isProbabilityMeasure_ternaryProductMeasure {p0 p1 p2 : ℝ}
    (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hsum : p0 + p1 + p2 = 1) :
    IsProbabilityMeasure (ternaryProductMeasure p0 p1 p2) := by
  have : IsProbabilityMeasure (ternaryFin3Measure p0 p1 p2) :=
    isProbabilityMeasure_ternaryFin3Measure hp0 hp1 hp2 hsum
  dsimp [ternaryProductMeasure]
  infer_instance

private lemma measurable_ofDigits_fin3 : Measurable (fun ω : ℕ → Fin 3 ↦ Real.ofDigits ω) := by
  have heq : (fun ω : ℕ → Fin 3 ↦ Real.ofDigits ω) =
      fun ω ↦ ∑' i : ℕ, Real.ofDigitsTerm ω i := rfl
  rw [heq]
  refine measurable_of_tendsto_metrizable (f := fun n (ω : ℕ → Fin 3) ↦
      ∑ i ∈ Finset.range n, Real.ofDigitsTerm ω i) (fun n ↦ ?_) ?_
  · refine Finset.measurable_sum _ fun i _ ↦ ?_
    simp only [Real.ofDigitsTerm]
    have hfin : Measurable (fun d : Fin 3 ↦ ((d : ℕ) : ℝ)) := measurable_from_top
    exact (hfin.comp (measurable_pi_apply i)).mul_const _
  · rw [tendsto_pi_nhds]
    intro ω
    exact (Real.summable_ofDigitsTerm (digits := ω)).hasSum.tendsto_sum_nat

private lemma ternaryProductMeasure_cylinder_eq {p0 p1 p2 : ℝ}
    (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hsum : p0 + p1 + p2 = 1)
    {n : ℕ} (v : Fin n → Fin 3) :
    ternaryProductMeasure p0 p1 p2 {ω : ℕ → Fin 3 | ∀ i : Fin n, ω i = v i} =
      ∏ i : Fin n, ternaryFin3Measure p0 p1 p2 {v i} := by
  have : IsProbabilityMeasure (ternaryFin3Measure p0 p1 p2) :=
    isProbabilityMeasure_ternaryFin3Measure hp0 hp1 hp2 hsum
  let Q := ternaryFin3Measure p0 p1 p2
  let u₀ : Finset.range n → Fin 3 := fun i ↦ v ⟨i.1, Finset.mem_range.mp i.2⟩
  have hpre : {ω : ℕ → Fin 3 | ∀ i : Fin n, ω i = v i} =
      (Finset.range n).restrict ⁻¹' ({u₀} : Set (Finset.range n → Fin 3)) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, funext_iff,
      Finset.restrict, u₀]
    exact ⟨fun h i ↦ h ⟨i.1, Finset.mem_range.mp i.2⟩, fun h i ↦ h ⟨i.1, Finset.mem_range.mpr i.2⟩⟩
  rw [hpre, ternaryProductMeasure, ← Measure.map_apply (Finset.measurable_restrict (Finset.range n))
    (measurableSet_singleton u₀), Measure.infinitePi_map_restrict, Measure.pi_singleton]
  let e : Fin n ≃ Finset.range n :=
    { toFun := fun i ↦ ⟨i.1, Finset.mem_range.mpr i.2⟩
      invFun := fun i ↦ ⟨i.1, Finset.mem_range.mp i.2⟩
      left_inv := fun i ↦ Fin.ext rfl
      right_inv := fun i ↦ Subtype.ext rfl }
  exact (e.prod_comp fun j : Finset.range n ↦ Q {u₀ j}).symm

private lemma ternaryProductMeasure_not_isProperDigits_eq_zero {p0 p1 p2 : ℝ}
    (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hp2_lt : p2 < 1) (hsum : p0 + p1 + p2 = 1) :
    ternaryProductMeasure p0 p1 p2 {ω : ℕ → Fin 3 | ¬ Real.IsProperDigits ω} = 0 := by
  have : IsProbabilityMeasure (ternaryProductMeasure p0 p1 p2) :=
    isProbabilityMeasure_ternaryProductMeasure hp0 hp1 hp2 hsum
  have : IsProbabilityMeasure (ternaryFin3Measure p0 p1 p2) :=
    isProbabilityMeasure_ternaryFin3Measure hp0 hp1 hp2 hsum
  have hsub : {ω : ℕ → Fin 3 | ¬ Real.IsProperDigits ω} =
      ⋃ N : ℕ, ⋂ k : ℕ, {ω : ℕ → Fin 3 | ∀ j < k, ω (N + j) = 2} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Real.not_isProperDigits_iff, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · rintro ⟨N, hN⟩
      refine ⟨N, fun k j _ ↦ Fin.ext ?_⟩
      have := hN (N + j) (by omega)
      omega
    · rintro ⟨N, hN⟩
      refine ⟨N, fun n hn ↦ ?_⟩
      have h2 := hN (n - N + 1) (n - N) (by omega)
      rw [show N + (n - N) = n by omega] at h2
      simp [h2]
  rw [hsub]
  refine measure_iUnion_null fun N ↦ ?_
  let A : ℕ → Set (ℕ → Fin 3) := fun k ↦ {ω : ℕ → Fin 3 | ∀ j < k, ω (N + j) = 2}
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦ by
    have heq : A k = ⋂ j ∈ Finset.range k, (fun ω : ℕ → Fin 3 ↦ ω (N + j)) ⁻¹' {2} := by
      ext ω
      simp [A]
    rw [heq]
    exact MeasurableSet.biInter (Finset.countable_toSet (Finset.range k)) fun j _ ↦
      (measurable_pi_apply (N + j)) (measurableSet_singleton 2)
  have hA_anti : Antitone A := fun k₁ k₂ hk ω hω j hj ↦ hω j (hj.trans_le hk)
  have hA_meas_val : ∀ k : ℕ, ternaryProductMeasure p0 p1 p2 (A k) = (ENNReal.ofReal p2) ^ k := by
    intro k
    let s : Finset ℕ := (Finset.range k).image (fun j ↦ N + j)
    let u₂ : s → Fin 3 := fun _ ↦ 2
    have hpre : A k = s.restrict ⁻¹' ({u₂} : Set (s → Fin 3)) := by
      ext ω
      simp only [A, s, u₂, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, funext_iff,
        Finset.restrict]
      constructor
      · intro h i
        obtain ⟨j, hj, hij⟩ := Finset.mem_image.mp i.2
        rw [← hij]
        exact h j (Finset.mem_range.mp hj)
      · intro h j hj
        exact h ⟨N + j, Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩⟩
    rw [hpre, ternaryProductMeasure, ← Measure.map_apply (Finset.measurable_restrict s)
      (measurableSet_singleton u₂), Measure.infinitePi_map_restrict, Measure.pi_singleton]
    simp only [u₂, ternaryFin3Measure_singleton_two, Finset.prod_const, Finset.card_univ,
      Fintype.card_coe]
    have hcard : s.card = k := by
      rw [Finset.card_image_of_injective _ (add_right_injective N), Finset.card_range]
    rw [hcard]
  have htend : Tendsto (fun k : ℕ ↦ ternaryProductMeasure p0 p1 p2 (A k)) atTop (𝓝 0) := by
    simp_rw [hA_meas_val]
    exact ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ENNReal.ofReal_lt_one.mpr hp2_lt)
  exact tendsto_nhds_unique (tendsto_measure_iInter_atTop (fun k ↦ (hA_meas k).nullMeasurableSet)
    hA_anti ⟨0, measure_ne_top _ _⟩) htend

private lemma ternaryProductMeasure_preimage_radixCylinder_eq {p0 p1 p2 : ℝ}
    (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hp2_lt : p2 < 1) (hsum : p0 + p1 + p2 = 1)
    {n : ℕ} (v : Fin n → Fin 3) :
    ternaryProductMeasure p0 p1 p2
        ((fun ω : ℕ → Fin 3 ↦ Real.ofDigits ω) ⁻¹' Real.radixCylinder 3 v) =
      ∏ i : Fin n, ternaryFin3Measure p0 p1 p2 {v i} := by
  let P := ternaryProductMeasure p0 p1 p2
  let E_imp : Set (ℕ → Fin 3) := {ω | ¬ Real.IsProperDigits ω}
  let Cyl : Set (ℕ → Fin 3) := {ω | ∀ i : Fin n, ω i = v i}
  let Pre : Set (ℕ → Fin 3) := (fun ω : ℕ → Fin 3 ↦ Real.ofDigits ω) ⁻¹' Real.radixCylinder 3 v
  have hE0 : P E_imp = 0 := ternaryProductMeasure_not_isProperDigits_eq_zero hp0 hp1 hp2 hp2_lt hsum
  have hsub1 : Pre ⊆ Cyl ∪ E_imp := by
    intro ω hω
    by_cases hprop : Real.IsProperDigits ω
    · left
      intro i
      have hdig := Real.digits_ofDigits_of_isProperDigits (b := 3) (by norm_num) hprop
      have hmem := (Real.mem_radixCylinder_iff.mp hω).2 i
      rwa [hdig] at hmem
    · exact Or.inr hprop
  have hsub2 : Cyl ⊆ Pre ∪ E_imp := by
    intro ω hω
    by_cases hprop : Real.IsProperDigits ω
    · left
      rw [Set.mem_preimage, Real.mem_radixCylinder_iff]
      refine ⟨hprop.ofDigits_mem_Ico (by norm_num), fun i ↦ ?_⟩
      rw [Real.digits_ofDigits_of_isProperDigits (b := 3) (by norm_num) hprop]
      exact hω i
    · exact Or.inr hprop
  have hle1 : P Pre ≤ P Cyl := by
    calc P Pre ≤ P (Cyl ∪ E_imp) := measure_mono hsub1
      _ ≤ P Cyl + P E_imp := measure_union_le _ _
      _ = P Cyl := by rw [hE0, add_zero]
  have hle2 : P Cyl ≤ P Pre := by
    calc P Cyl ≤ P (Pre ∪ E_imp) := measure_mono hsub2
      _ ≤ P Pre + P E_imp := measure_union_le _ _
      _ = P Pre := by rw [hE0, add_zero]
  exact (le_antisymm hle1 hle2).trans (ternaryProductMeasure_cylinder_eq hp0 hp1 hp2 hsum v)

end TernaryProductMeasures

/-! ### 3. Lebesgue Measure Zero of `F` (Corollary 3.2, Part I) -/

section MeasureZero

private lemma central_trinomial_ratio_step (k : ℕ) (hk : 1 ≤ k) :
    (k : ℝ) * (((3 * k).choose k : ℝ) * 2 ^ (3 * k - k) / 3 ^ (3 * k)) ≤
      ((k + 1 : ℕ) : ℝ) *
        (((3 * (k + 1)).choose (k + 1) : ℝ) * 2 ^ (3 * (k + 1) - (k + 1)) / 3 ^ (3 * (k + 1))) := by
  have hk_ne : k ≠ 0 := by omega
  have hchoose_id : (3 * (k + 1)).choose (k + 1) * ((k + 1) * (2 * k + 2) * (2 * k + 1)) =
      (3 * k).choose k * ((3 * k + 3) * (3 * k + 2) * (3 * k + 1)) := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ 3 * (k + 1) by omega)
    have h2 := Nat.choose_mul_factorial_mul_factorial (show k ≤ 3 * k by omega)
    have hsub1 : 3 * (k + 1) - (k + 1) = 2 * k + 2 := by omega
    have hsub2 : 3 * k - k = 2 * k := by omega
    rw [hsub1] at h1
    rw [hsub2] at h2
    have hf_k1 : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
    have hf_2k2 : (2 * k + 2).factorial = (2 * k + 2) * ((2 * k + 1) * (2 * k).factorial) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]
    have hf_3k3 : (3 * (k + 1)).factorial =
        (3 * k + 3) * ((3 * k + 2) * ((3 * k + 1) * (3 * k).factorial)) := by
      have heq : 3 * (k + 1) = 3 * k + 3 := by omega
      rw [heq, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    have hprod_pos : 0 < k.factorial * (2 * k).factorial :=
      Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (2 * k))
    refine Nat.eq_of_mul_eq_mul_right hprod_pos ?_
    calc (3 * (k + 1)).choose (k + 1) * ((k + 1) * (2 * k + 2) * (2 * k + 1)) *
          (k.factorial * (2 * k).factorial)
        = (3 * (k + 1)).choose (k + 1) * ((k + 1) * k.factorial) *
            ((2 * k + 2) * ((2 * k + 1) * (2 * k).factorial)) := by ring
      _ = (3 * (k + 1)).choose (k + 1) * (k + 1).factorial * (2 * k + 2).factorial := by
            rw [← hf_k1, ← hf_2k2]
      _ = (3 * (k + 1)).factorial := h1
      _ = (3 * k + 3) * ((3 * k + 2) * ((3 * k + 1) * (3 * k).factorial)) := hf_3k3
      _ = (3 * k + 3) * ((3 * k + 2) * ((3 * k + 1) * ((3 * k).choose k * k.factorial *
            (2 * k).factorial))) := by rw [← h2]
      _ = (3 * k).choose k * ((3 * k + 3) * (3 * k + 2) * (3 * k + 1)) *
            (k.factorial * (2 * k).factorial) := by ring
  have hchoose_real : ((3 * (k + 1)).choose (k + 1) : ℝ) =
      ((3 * k).choose k : ℝ) *
        (((3 * (k : ℝ) + 3) * (3 * (k : ℝ) + 2) * (3 * (k : ℝ) + 1)) /
          (((k : ℝ) + 1) * (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1))) := by
    have hcast : ((3 * (k + 1)).choose (k + 1) : ℝ) *
        (((k : ℝ) + 1) * (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1)) =
        ((3 * k).choose k : ℝ) *
          ((3 * (k : ℝ) + 3) * (3 * (k : ℝ) + 2) * (3 * (k : ℝ) + 1)) := by
      exact_mod_cast hchoose_id
    have hden_ne : (((k : ℝ) + 1) * (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1)) ≠ 0 := by positivity
    rw [← mul_div_assoc, eq_div_iff hden_ne]
    linarith
  have hpow2 : (2 : ℝ) ^ (3 * (k + 1) - (k + 1)) = 4 * (2 : ℝ) ^ (3 * k - k) := by
    have heq : 3 * (k + 1) - (k + 1) = (3 * k - k) + 2 := by omega
    rw [heq, pow_add]; norm_num; ring
  have hpow3 : (3 : ℝ) ^ (3 * (k + 1)) = 27 * (3 : ℝ) ^ (3 * k) := by
    have heq : 3 * (k + 1) = (3 * k) + 3 := by omega
    rw [heq, pow_add]; norm_num; ring
  rw [hchoose_real, hpow2, hpow3]
  have hnonneg : 0 ≤ ((3 * k).choose k : ℝ) * (2 : ℝ) ^ (3 * k - k) / (3 : ℝ) ^ (3 * k) := by
    positivity
  have hfactor : (k : ℝ) ≤
      ((k + 1 : ℕ) : ℝ) *
        ((((3 * (k : ℝ) + 3) * (3 * (k : ℝ) + 2) * (3 * (k : ℝ) + 1)) /
          (((k : ℝ) + 1) * (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1))) * (4 / 27)) := by
    let D : ℝ := ((k : ℝ) + 1) * (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) * 27
    have hD : 0 < D := by positivity
    have hrhs : ((k + 1 : ℕ) : ℝ) *
        ((((3 * (k : ℝ) + 3) * (3 * (k : ℝ) + 2) * (3 * (k : ℝ) + 1)) /
          (((k : ℝ) + 1) * (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1))) * (4 / 27)) =
        (((k : ℝ) + 1) * (3 * (k : ℝ) + 3) * (3 * (k : ℝ) + 2) * (3 * (k : ℝ) + 1) * 4) / D := by
      dsimp [D]; push_cast; field_simp
    rw [hrhs, le_div_iff₀ hD]
    have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    dsimp [D]
    nlinarith
  calc (k : ℝ) * (((3 * k).choose k : ℝ) * 2 ^ (3 * k - k) / 3 ^ (3 * k))
      ≤ (((k + 1 : ℕ) : ℝ) *
          ((((3 * (k : ℝ) + 3) * (3 * (k : ℝ) + 2) * (3 * (k : ℝ) + 1)) /
            (((k : ℝ) + 1) * (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1))) * (4 / 27))) *
          (((3 * k).choose k : ℝ) * 2 ^ (3 * k - k) / 3 ^ (3 * k)) :=
        mul_le_mul_of_nonneg_right hfactor hnonneg
    _ = ((k + 1 : ℕ) : ℝ) *
          (((3 * k).choose k : ℝ) *
            (((3 * (k : ℝ) + 3) * (3 * (k : ℝ) + 2) * (3 * (k : ℝ) + 1)) /
              (((k : ℝ) + 1) * (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1))) *
            (4 * 2 ^ (3 * k - k)) / (27 * 3 ^ (3 * k))) := by ring

private lemma four_ninths_div_le_central_trinomial (k : ℕ) (hk : 1 ≤ k) :
    (4 : ℝ) / (9 * (k : ℝ)) ≤
      ((3 * k).choose k : ℝ) * 2 ^ (3 * k - k) / 3 ^ (3 * k) := by
  have hmono : ∀ d : ℕ,
      (1 : ℝ) * (((3 * 1).choose 1 : ℝ) * 2 ^ (3 * 1 - 1) / 3 ^ (3 * 1)) ≤
        ((1 + d : ℕ) : ℝ) *
          (((3 * (1 + d)).choose (1 + d) : ℝ) *
            2 ^ (3 * (1 + d) - (1 + d)) / 3 ^ (3 * (1 + d))) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      exact ih.trans
        (by simpa [Nat.add_assoc] using central_trinomial_ratio_step (1 + d) (by omega))
  have hspec := hmono (k - 1)
  rw [show 1 + (k - 1) = k by omega] at hspec
  have hbase : (1 : ℝ) * (((3 * 1).choose 1 : ℝ) * 2 ^ (3 * 1 - 1) / 3 ^ (3 * 1)) = 4 / 9 := by
    norm_num
  rw [hbase] at hspec
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_iff₀' (by positivity)]
  linarith

private lemma uniform_ternary_frequently_abs_sum_lt :
    ∀ᵐ ω ∂(ternaryProductMeasure (1 / 3) (1 / 3) (1 / 3)),
      ∃ᶠ n : ℕ in atTop,
        |(n : ℝ) - 3 * (((Finset.range n).filter (fun i ↦ ω i = 1)).card : ℝ)| < 1 := by
  let Q := ternaryFin3Measure (1 / 3) (1 / 3) (1 / 3)
  let P := ternaryProductMeasure (1 / 3) (1 / 3) (1 / 3)
  have : IsProbabilityMeasure Q :=
    isProbabilityMeasure_ternaryFin3Measure (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have : IsProbabilityMeasure P :=
    isProbabilityMeasure_ternaryProductMeasure
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let step : Fin 3 → ℝ := fun d ↦ if d = 1 then -2 else 1
  let X : ℕ → (ℕ → Fin 3) → ℝ := fun n ω ↦ step (ω n)
  have hstep_meas : Measurable step := measurable_from_top
  have hX_meas : ∀ n : ℕ, Measurable (X n) := fun n ↦ hstep_meas.comp (measurable_pi_apply n)
  have hX_indep : iIndepFun X P :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ Q)).comp
      (fun _ ↦ step) (fun _ ↦ hstep_meas)
  have hX_ident : ∀ n : ℕ, IdentDistrib (X n) (X 0) P P := fun n ↦
    (Q.identDistrib_eval_infinitePi n 0).comp hstep_meas
  have hsum_eq : ∀ (m : ℕ) (ω : ℕ → Fin 3),
      (∑ i ∈ Finset.range m, X i ω) =
        (m : ℝ) - 3 * (((Finset.range m).filter (fun i ↦ ω i = 1)).card : ℝ) := by
    intro m ω
    have hpt : ∀ i : ℕ, X i ω = 1 - 3 * (if ω i = 1 then (1 : ℝ) else 0) := fun i ↦ by
      dsimp [X, step]; split_ifs <;> norm_num
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one, ← Finset.mul_sum, Finset.sum_boole]
  have hnot_summ : ∀ δ > 0,
      ¬ Summable (fun m : ℕ ↦ P.real {ω | |∑ i ∈ Finset.range m, X i ω| < δ}) := by
    intro δ hδ hsumm
    have hsub3 : Summable (fun k : ℕ ↦ P.real {ω | |∑ i ∈ Finset.range (3 * k), X i ω| < δ}) :=
      hsumm.comp_injective (mul_right_injective₀ (by norm_num))
    have hge : ∀ k : ℕ, 1 ≤ k →
        (4 : ℝ) / (9 * (k : ℝ)) ≤ P.real {ω | |∑ i ∈ Finset.range (3 * k), X i ω| < δ} := by
      intro k hk
      let S_w : Finset (Fin (3 * k) → Fin 3) := Finset.univ.filter (fun w : Fin (3 * k) → Fin 3 ↦
        (Finset.univ.filter (fun i : Fin (3 * k) ↦ w i = 1)).card = k)
      let E_k : Set (ℕ → Fin 3) := ⋃ w ∈ S_w, {ω : ℕ → Fin 3 | ∀ i : Fin (3 * k), ω i = w i}
      have hE_sub : E_k ⊆ {ω | |∑ i ∈ Finset.range (3 * k), X i ω| < δ} := by
        intro ω hω
        simp only [E_k, S_w, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_ofPred_eq] at hω ⊢
        obtain ⟨w, hw_cnt, hw_eq⟩ := hω
        rw [hsum_eq]
        have hcard : ((Finset.range (3 * k)).filter (fun i ↦ ω i = 1)).card = k := by
          rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩] at hw_cnt
          convert hw_cnt using 2
          ext x
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, Finset.mem_univ, true_and,
            Function.Embedding.coeFn_mk]
          exact ⟨fun ⟨hx, h1⟩ ↦ ⟨⟨x, hx⟩, by rwa [hw_eq ⟨x, hx⟩] at h1, rfl⟩,
            fun ⟨i, hi, hix⟩ ↦ by subst hix; exact ⟨i.isLt, by rwa [hw_eq i]⟩⟩
        rw [hcard, Nat.cast_mul, Nat.cast_ofNat]
        norm_num [abs_zero]
        exact hδ
      have hdisj : (S_w : Set (Fin (3 * k) → Fin 3)).PairwiseDisjoint
          (fun w ↦ {ω : ℕ → Fin 3 | ∀ i : Fin (3 * k), ω i = w i}) := by
        intro w₁ _ w₂ _ hne
        rw [Function.onFun, Set.disjoint_left]
        intro ω h1 h2
        apply hne
        funext i
        exact (h1 i).symm.trans (h2 i)
      have hmeas_w : ∀ w : Fin (3 * k) → Fin 3,
          MeasurableSet {ω : ℕ → Fin 3 | ∀ i : Fin (3 * k), ω i = w i} := fun w ↦ by
        have heq : {ω : ℕ → Fin 3 | ∀ i : Fin (3 * k), ω i = w i} =
            ⋂ i : Fin (3 * k), (fun ω : ℕ → Fin 3 ↦ ω i) ⁻¹' {w i} := by
          ext ω; simp
        rw [heq]
        exact MeasurableSet.iInter fun i ↦
          (measurable_pi_apply (i : ℕ)) (measurableSet_singleton (w i))
      have hPE :
          P E_k = ENNReal.ofReal (((3 * k).choose k : ℝ) * 2 ^ (3 * k - k) / 3 ^ (3 * k)) := by
        rw [MeasureTheory.measure_biUnion_finset hdisj (fun w _ ↦ hmeas_w w)]
        have hterm : ∀ w ∈ S_w, P {ω : ℕ → Fin 3 | ∀ i : Fin (3 * k), ω i = w i} =
            ENNReal.ofReal (1 / (3 : ℝ) ^ (3 * k)) := fun w _ ↦ by
          rw [ternaryProductMeasure_cylinder_eq (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) w]
          have hfin3 : ∀ i : Fin (3 * k),
              ternaryFin3Measure (1 / 3) (1 / 3) (1 / 3) {w i} =
                ENNReal.ofReal (1 / 3) := fun i ↦ by
            generalize hx : w i = x
            fin_cases x <;> simp [ternaryFin3Measure]
          rw [Finset.prod_congr rfl (fun i _ ↦ hfin3 i)]
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div]
          rw [← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 3⁻¹), inv_pow]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        dsimp [S_w]
        rw [Fin.card_filter_count_eq (by norm_num : 1 < 3) (1 : Fin 3) (3 * k) k, Nat.cast_mul,
          Nat.cast_pow, show (3 - 1 : ℕ) = 2 by norm_num, Nat.cast_ofNat]
        ring
      have hPE_real : P.real E_k = ((3 * k).choose k : ℝ) * 2 ^ (3 * k - k) / 3 ^ (3 * k) := by
        rw [Measure.real, hPE, ENNReal.toReal_ofReal (by positivity)]
      exact (four_ninths_div_le_central_trinomial k hk).trans
        (hPE_real ▸ MeasureTheory.measureReal_mono hE_sub)
    have hinv_summ : Summable (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) := by
      have hshift : Summable (fun k : ℕ ↦ (4 / 9 : ℝ) * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ))) := by
        refine (hsub3.comp_injective (add_left_injective 1)).of_nonneg_of_le
          (fun k ↦ by positivity) (fun k ↦ ?_)
        dsimp only [Function.comp_def]
        have h1 := hge (k + 1) (by omega)
        convert h1 using 1
        ring
      have h1 := hshift.mul_left (9 / 4 : ℝ)
      have h2 : Summable (fun k : ℕ ↦ (1 : ℝ) / (((k + 1 : ℕ) : ℝ))) := by
        convert h1 using 1; ext k; push_cast; ring
      exact (summable_nat_add_iff 1 (f := fun k : ℕ ↦ (1 : ℝ) / (k : ℝ))).mp h2
    exact Real.not_summable_natCast_inv (by simpa [one_div] using hinv_summ)
  have hfreq := ProbabilityTheory.frequently_abs_sum_lt_of_not_summable_visit_prob
    hX_meas hX_indep hX_ident hnot_summ (ε := 1) zero_lt_one
  filter_upwards [hfreq] with ω hω
  exact hω.mono fun m hm ↦ by rwa [hsum_eq m ω] at hm

/-- **Corollary 3.2 (Lebesgue measure zero)**:
the set `F := {x ∈ [0, 1] : K'(x) = ±∞}` has Lebesgue measure `0`. -/
theorem volume_infiniteDerivSet_eq_zero :
    MeasureTheory.volume infiniteDerivSet = 0 := by
  let P := ternaryProductMeasure (1 / 3) (1 / 3) (1 / 3)
  have : IsProbabilityMeasure P :=
    isProbabilityMeasure_ternaryProductMeasure
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let B : ℕ → Set ℝ := fun N ↦
    {x ∈ Ico (0 : ℝ) 1 | ∀ n ≥ N, 1 ≤ |(n : ℝ) - 3 * (ternaryOneCount 1 n x : ℝ)|}
  have hsub : infiniteDerivSet ⊆ {1} ∪ ⋃ N : ℕ, B N := by
    intro x hx
    obtain ⟨hx_icc, hderiv⟩ := mem_infiniteDerivSet_iff.mp hx
    rcases eq_or_lt_of_le hx_icc.2 with rfl | hx1
    · exact Or.inl (mem_singleton 1)
    · right
      rw [Set.mem_iUnion]
      have hx_ico : x ∈ Ico (0 : ℝ) 1 := ⟨hx_icc.1, hx1⟩
      rcases hderiv with htop | hbot
      · have hlim := (kawamuraFun_hasPosInfDeriv_iff hx_icc).1.mp htop
        obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually_ge_atTop 1)
        refine ⟨N, hx_ico, fun n hn ↦ ?_⟩
        have h1 := hN n hn
        exact h1.trans (le_abs_self _)
      · have hlim := (kawamuraFun_hasNegInfDeriv_iff hx_icc).1.mp hbot
        obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually_le_atBot (-1))
        refine ⟨N, hx_ico, fun n hn ↦ ?_⟩
        have h1 := hN n hn
        have habs : (1 : ℝ) ≤ -((n : ℝ) - 3 * (ternaryOneCount 1 n x : ℝ)) := by linarith
        exact habs.trans (neg_le_abs _)
  have hBN_zero : ∀ N : ℕ, MeasureTheory.volume (B N) = 0 := by
    intro N
    let Bk : ℕ → Set ℝ := fun k ↦
      {x ∈ Ico (0 : ℝ) 1 | ∀ n ∈ Finset.Ico N (N + k),
        1 ≤ |(n : ℝ) - 3 * (ternaryOneCount 1 n x : ℝ)|}
    let Wk : (k : ℕ) → Finset (Fin (N + k) → Fin 3) := fun k ↦
      Finset.univ.filter (fun w : Fin (N + k) → Fin 3 ↦
        ∀ n ∈ Finset.Ico N (N + k),
          1 ≤ |(n : ℝ) - 3 * (((Finset.range n).filter (fun i ↦
            if h : i < N + k then w ⟨i, h⟩ = 1 else False)).card : ℝ)|)
    have hBk_eq : ∀ k : ℕ, Bk k = ⋃ w ∈ Wk k, Real.radixCylinder 3 w := by
      intro k
      ext x
      simp only [Bk, Wk, Set.mem_ofPred_eq, Set.mem_iUnion, Real.mem_radixCylinder_iff]
      have hcnt_gen : ∀ (hx : x ∈ Ico (0 : ℝ) 1) (w : Fin (N + k) → Fin 3)
          (hdig : ∀ i : Fin (N + k), Real.digits x 3 i.1 = w i) {n : ℕ} (hn2 : n < N + k),
          ternaryOneCount 1 n x = ((Finset.range n).filter (fun i ↦
            if h : i < N + k then w ⟨i, h⟩ = 1 else False)).card := by
        intro hx w hdig n hn2
        rw [ternaryOneCount_def, ternaryDigitCount_def]
        refine Finset.card_bij (fun j _ ↦ j - 1) ?_ ?_ ?_
        · intro j hj
          have hj_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
          have hj1 : 1 ≤ j := (Finset.mem_filter.mp hj).2.1
          have hdigj : ternaryDigit x j = 1 := (Finset.mem_filter.mp hj).2.2
          have hi_lt : j - 1 < N + k := by omega
          simp only [Finset.mem_filter, Finset.mem_range, hi_lt, ↓reduceDIte]
          refine ⟨by omega, ?_⟩
          rw [ternaryDigit_of_ne_one hx.2.ne hj1, hdig ⟨j - 1, hi_lt⟩] at hdigj
          exact Fin.ext hdigj
        · intro a ha b hb hab
          have ha1 : 1 ≤ a := (Finset.mem_filter.mp ha).2.1
          have hb1 : 1 ≤ b := (Finset.mem_filter.mp hb).2.1
          omega
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_range] at hi
          rcases hi with ⟨hi_n, hif⟩
          have hi_lt : i < N + k := by omega
          simp only [hi_lt, ↓reduceDIte] at hif
          refine ⟨i + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
            by omega, ?_⟩, by omega⟩
          rw [ternaryDigit_of_ne_one hx.2.ne (by omega), show i + 1 - 1 = i by omega,
            hdig ⟨i, hi_lt⟩]
          exact congr_arg Fin.val hif
      constructor
      · rintro ⟨hx, hcond⟩
        refine ⟨fun i : Fin (N + k) ↦ Real.digits x 3 i.1, ?_, hx, fun _ ↦ rfl⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun n hn ↦ ?_⟩
        rw [← hcnt_gen hx _ (fun _ ↦ rfl) (Finset.mem_Ico.mp hn).2]
        exact hcond n hn
      · rintro ⟨w, hw, hx, hdig⟩
        rw [Finset.mem_filter] at hw
        refine ⟨hx, fun n hn ↦ ?_⟩
        rw [hcnt_gen hx w hdig (Finset.mem_Ico.mp hn).2]
        exact hw.2 n hn
    have hBk_vol_eq_P : ∀ k : ℕ,
        MeasureTheory.volume (Bk k) =
          P ((fun ω : ℕ → Fin 3 ↦ Real.ofDigits ω) ⁻¹' Bk k) := by
      intro k
      rw [hBk_eq k, Set.preimage_iUnion₂]
      have hdisj_vol : (Wk k : Set (Fin (N + k) → Fin 3)).PairwiseDisjoint (Real.radixCylinder 3) :=
        (Real.pairwiseDisjoint_radixCylinder 3 (N + k)).subset (Set.subset_univ _)
      have hdisj_P : (Wk k : Set (Fin (N + k) → Fin 3)).PairwiseDisjoint
          (fun w ↦ (fun ω : ℕ → Fin 3 ↦ Real.ofDigits ω) ⁻¹' Real.radixCylinder 3 w) :=
        fun w₁ hw₁ w₂ hw₂ hne ↦ (hdisj_vol hw₁ hw₂ hne).preimage _
      rw [MeasureTheory.measure_biUnion_finset hdisj_vol
          (fun w _ ↦ Real.measurableSet_radixCylinder 3 w),
        MeasureTheory.measure_biUnion_finset hdisj_P
          (fun w _ ↦ measurable_ofDigits_fin3 (Real.measurableSet_radixCylinder 3 w))]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Real.volume_radixCylinder,
        ternaryProductMeasure_preimage_radixCylinder_eq (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) w]
      have hfin3 : ∀ i : Fin (N + k),
          ternaryFin3Measure (1 / 3) (1 / 3) (1 / 3) {w i} = ENNReal.ofReal (1 / 3) := fun i ↦ by
        generalize hx : w i = x
        fin_cases x <;> simp [ternaryFin3Measure]
      rw [Finset.prod_congr rfl (fun i _ ↦ hfin3 i)]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div, Nat.cast_ofNat]
      rw [← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 3⁻¹), inv_pow]
    have hB_iInter : B N = ⋂ k : ℕ, Bk k := by
      ext x
      simp only [B, Bk, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_Ico]
      refine ⟨fun ⟨hx, h⟩ k ↦ ⟨hx, fun n hn ↦ h n hn.1⟩, fun h ↦ ?_⟩
      refine ⟨(h 0).1, fun n hn ↦ (h (n + 1 - N)).2 n ⟨hn, by omega⟩⟩
    have hBk_anti : Antitone Bk := fun k₁ k₂ hk x ⟨hx, h⟩ ↦
      ⟨hx, fun n hn ↦ h n (Finset.Ico_subset_Ico_right (by omega) hn)⟩
    have hBk_meas : ∀ k : ℕ, MeasurableSet (Bk k) := fun k ↦ by
      rw [hBk_eq k]
      exact MeasurableSet.biUnion (Finset.countable_toSet _) fun w _ ↦
        Real.measurableSet_radixCylinder 3 w
    have hBk_fin : MeasureTheory.volume (Bk 0) ≠ ⊤ := by
      have hle : MeasureTheory.volume (Bk 0) ≤ MeasureTheory.volume (Ico (0 : ℝ) 1) :=
        measure_mono fun _ h ↦ h.1
      rw [Real.volume_Ico] at hle
      exact (hle.trans_lt (by norm_num)).ne
    have hPB_zero : P ((fun ω : ℕ → Fin 3 ↦ Real.ofDigits ω) ⁻¹' B N) = 0 := by
      refine measure_mono_null
        (t := {ω : ℕ → Fin 3 | ¬ Real.IsProperDigits ω} ∪
          {ω : ℕ → Fin 3 | ¬ ∃ᶠ n : ℕ in atTop,
            |(n : ℝ) - 3 * (((Finset.range n).filter (fun i ↦ ω i = 1)).card : ℝ)| < 1})
        (fun ω hω ↦ ?_) ?_
      · by_cases hprop : Real.IsProperDigits ω
        · right
          intro hfreq
          obtain ⟨n, hn_lt, hn_ge⟩ := (hfreq.and_eventually (eventually_ge_atTop N)).exists
          have hdig := Real.digits_ofDigits_of_isProperDigits (b := 3) (by norm_num) hprop
          have hne1 : Real.ofDigits ω ≠ 1 := (hprop.ofDigits_mem_Ico (by norm_num)).2.ne
          have hcnt : ternaryOneCount 1 n (Real.ofDigits ω) =
              ((Finset.range n).filter (fun i ↦ ω i = 1)).card := by
            rw [ternaryOneCount_def, ternaryDigitCount_def]
            refine Finset.card_bij (fun k _ ↦ k - 1) ?_ ?_ ?_
            · intro k hk
              have hk_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
              have hk1 : 1 ≤ k := (Finset.mem_filter.mp hk).2.1
              have hdigk : ternaryDigit (Real.ofDigits ω) k = 1 := (Finset.mem_filter.mp hk).2.2
              rw [ternaryDigit_of_ne_one hne1 hk1, hdig] at hdigk
              exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Fin.ext hdigk⟩
            · intro a ha b hb hab
              have ha1 : 1 ≤ a := (Finset.mem_filter.mp ha).2.1
              have hb1 : 1 ≤ b := (Finset.mem_filter.mp hb).2.1
              omega
            · intro i hi
              have hi_rng := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
              have hi_eq : ω i = 1 := (Finset.mem_filter.mp hi).2
              refine ⟨i + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
                by omega, ?_⟩, by omega⟩
              rw [ternaryDigit_of_ne_one hne1 (by omega), hdig, show i + 1 - 1 = i by omega]
              exact congr_arg Fin.val hi_eq
          have hge1 := hω.2 n hn_ge
          rw [hcnt] at hge1
          linarith
        · exact Or.inl hprop
      · rw [measure_union_null_iff]
        exact ⟨ternaryProductMeasure_not_isProperDigits_eq_zero (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num),
          ae_iff.mp uniform_ternary_frequently_abs_sum_lt⟩
    have htend_vol : Tendsto (fun k : ℕ ↦ MeasureTheory.volume (Bk k)) atTop
        (𝓝 (MeasureTheory.volume (B N))) := by
      rw [hB_iInter]
      exact tendsto_measure_iInter_atTop (fun k ↦ (hBk_meas k).nullMeasurableSet) hBk_anti
        ⟨0, hBk_fin⟩
    have htend_P : Tendsto (fun k : ℕ ↦ P ((fun ω : ℕ → Fin 3 ↦ Real.ofDigits ω) ⁻¹' Bk k)) atTop
        (𝓝 (P ((fun ω : ℕ → Fin 3 ↦ Real.ofDigits ω) ⁻¹' B N))) := by
      rw [hB_iInter, Set.preimage_iInter]
      exact tendsto_measure_iInter_atTop
        (fun k ↦ (measurable_ofDigits_fin3 (hBk_meas k)).nullMeasurableSet)
        (fun _ _ h ↦ Set.preimage_mono (hBk_anti h)) ⟨0, measure_ne_top _ _⟩
    simp_rw [hBk_vol_eq_P] at htend_vol
    exact (tendsto_nhds_unique htend_vol htend_P).trans hPB_zero
  refine measure_mono_null hsub ?_
  rw [measure_union_null_iff]
  exact ⟨measure_singleton 1, measure_iUnion_null hBN_zero⟩

end MeasureZero

/-! ### 4. Hausdorff Dimension One of `F` (Corollary 3.2, Part II) -/

section HausdorffDimensionOne

private noncomputable def ternaryEntropy (α : ℝ) : ℝ :=
  -(1 - α) * Real.log ((1 - α) / 2) - α * Real.log α

private lemma tendsto_ternaryEntropy_div_log_three :
    Tendsto (fun α : ℝ ↦ ternaryEntropy α / Real.log 3) (𝓝[<] (1 / 3 : ℝ)) (𝓝 1) := by
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hcont1 : ContinuousAt (fun α : ℝ ↦ -(1 - α) * Real.log ((1 - α) / 2)) (1 / 3 : ℝ) := by
    refine ContinuousAt.mul (by fun_prop) ?_
    exact (Real.continuousAt_log (by norm_num)).comp (by fun_prop)
  have hcont2 : ContinuousAt (fun α : ℝ ↦ α * Real.log α) (1 / 3 : ℝ) :=
    continuousAt_id.mul (Real.continuousAt_log (by norm_num))
  have hcont : ContinuousAt (fun α : ℝ ↦ ternaryEntropy α / Real.log 3) (1 / 3 : ℝ) :=
    (hcont1.sub hcont2).div_const (Real.log 3)
  have hval : ternaryEntropy (1 / 3 : ℝ) / Real.log 3 = 1 := by
    dsimp [ternaryEntropy]
    have h1 : (1 - (1 / 3 : ℝ)) / 2 = (3 : ℝ)⁻¹ := by norm_num
    have h2 : (1 / 3 : ℝ) = (3 : ℝ)⁻¹ := by norm_num
    rw [h1, h2, Real.log_inv]
    field_simp [hlog3_pos.ne']
    ring
  have hlim : Tendsto (fun α : ℝ ↦ ternaryEntropy α / Real.log 3) (𝓝 (1 / 3 : ℝ)) (𝓝 1) :=
    Filter.Tendsto.mono_right hcont.tendsto (le_of_eq (congr_arg 𝓝 hval))
  exact tendsto_nhdsWithin_of_tendsto_nhds hlim

private lemma ball_subset_radixCylinder_of_nondeg_digits (ω : ℕ → Fin 3) {n m : ℕ}
    (hs : ∃ s ∈ Finset.Ico n m, ω s ≠ 0)
    (ht : ∃ t ∈ Finset.Ico n m, ω t ≠ 2) :
    Metric.ball (Real.ofDigits ω) (((3 : ℝ) ^ m)⁻¹) ⊆
      Real.radixCylinder 3 (fun i : Fin n ↦ ω i) := by
  let a_n : ℝ := ∑ i ∈ Finset.range n, Real.ofDigitsTerm ω i
  have hcyl_eq : Real.radixCylinder 3 (fun i : Fin n ↦ ω i) =
      Set.Ico a_n (a_n + ((3 : ℝ) ^ n)⁻¹) := by
    rw [Real.radixCylinder_eq_Ico]
    have hblk : (Fin.radixBlockToNat (fun i : Fin n ↦ ω i) : ℝ) / ((3 : ℕ) : ℝ) ^ n = a_n := by
      have hblk0 : (Fin.radixBlockToNat (fun i : Fin n ↦ ω i) : ℝ) / ((3 ^ n : ℕ) : ℝ) = a_n := by
        rw [Fin.radixBlockToNat_def, Nat.cast_sum, Finset.sum_div]
        symm
        refine Finset.sum_bij (fun (i : ℕ) hi ↦ (⟨i, Finset.mem_range.mp hi⟩ : Fin n)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro _ _ _ _ h; exact Fin.mk.inj h
        · intro i _; exact ⟨i.1, Finset.mem_range.mpr i.2, Fin.ext rfl⟩
        · intro i hi
          have hlt : i < n := Finset.mem_range.mp hi
          simp only [Real.ofDigitsTerm, Nat.cast_mul, Nat.cast_pow, div_eq_mul_inv]
          have hpow : (3 : ℝ) ^ n = (3 : ℝ) ^ (n - 1 - i) * (3 : ℝ) ^ (i + 1) := by
            rw [← pow_add]; congr 1; omega
          calc (ω i : ℝ) * ((3 : ℝ) ^ (i + 1))⁻¹
              = (ω i : ℝ) * ((3 : ℝ) ^ (n - 1 - i) * ((3 : ℝ) ^ (n - 1 - i))⁻¹) *
                  ((3 : ℝ) ^ (i + 1))⁻¹ := by
                rw [mul_inv_cancel₀ (by positivity), mul_one]
            _ = (ω i : ℝ) * (3 : ℝ) ^ (n - 1 - i) *
                  (((3 : ℝ) ^ (n - 1 - i))⁻¹ * ((3 : ℝ) ^ (i + 1))⁻¹) := by ring
            _ = (ω i : ℝ) * (3 : ℝ) ^ (n - 1 - i) * ((3 : ℝ) ^ n)⁻¹ := by
                rw [hpow, mul_inv]
      simpa only [Nat.cast_pow] using hblk0
    rw [add_div, one_div, hblk]
    simp only [Nat.cast_ofNat]
  obtain ⟨s, hs_mem, hs_ne⟩ := hs
  obtain ⟨t, ht_mem, ht_ne⟩ := ht
  rw [Finset.mem_Ico] at hs_mem ht_mem
  have hx_s := Real.ofDigits_eq_sum_add_ofDigits ω s
  have ha_s_ge : a_n ≤ ∑ i ∈ Finset.range s, Real.ofDigitsTerm ω i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hs_mem.1)
      (fun _ _ _ ↦ Real.ofDigitsTerm_nonneg)
  have htail_s : ((3 : ℝ) ^ (s + 1))⁻¹ ≤
      ((3 : ℝ) ^ s)⁻¹ * Real.ofDigits (fun i ↦ ω (i + s)) := by
    have h0 := Real.ofDigits_eq_sum_add_ofDigits (fun i ↦ ω (i + s)) 1
    rw [Finset.sum_range_one, Real.ofDigitsTerm] at h0
    have hs1 : (1 : ℝ) ≤ (ω s : ℝ) := by
      have : 1 ≤ (ω s : ℕ) := by have := (ω s).isLt; omega
      exact_mod_cast this
    have hnonneg : 0 ≤ ((3 : ℝ))⁻¹ * Real.ofDigits (fun i ↦ ω (i + 1 + s)) :=
      mul_nonneg (by positivity) (Real.ofDigits_nonneg _)
    have hmul_third : (3 : ℝ)⁻¹ ≤ (ω s : ℝ) * (3 : ℝ)⁻¹ :=
      by nlinarith [show (0 : ℝ) < (3 : ℝ)⁻¹ by positivity]
    have hge_third : (3 : ℝ)⁻¹ ≤ Real.ofDigits (fun i ↦ ω (i + s)) := by
      simp only [zero_add, pow_one] at h0
      linarith
    calc ((3 : ℝ) ^ (s + 1))⁻¹ = ((3 : ℝ) ^ s)⁻¹ * (3 : ℝ)⁻¹ := by rw [pow_succ, mul_inv]
      _ ≤ ((3 : ℝ) ^ s)⁻¹ * Real.ofDigits (fun i ↦ ω (i + s)) :=
          mul_le_mul_of_nonneg_left hge_third (by positivity)
  have hm_le_s : ((3 : ℝ) ^ m)⁻¹ ≤ ((3 : ℝ) ^ (s + 1))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have hx_lower : a_n + ((3 : ℝ) ^ m)⁻¹ ≤ Real.ofDigits ω := by linarith
  have hx_t := Real.ofDigits_eq_sum_add_ofDigits ω t
  have hb_t_le : (∑ i ∈ Finset.range t, Real.ofDigitsTerm ω i) + ((3 : ℝ) ^ t)⁻¹ ≤
      a_n + ((3 : ℝ) ^ n)⁻¹ := by
    have hsplit_t' := Finset.sum_range_add_sum_Ico (fun i ↦ Real.ofDigitsTerm ω i) ht_mem.1
    have hico_le : (∑ i ∈ Finset.Ico n t, Real.ofDigitsTerm ω i) ≤
        ((3 : ℝ) ^ n)⁻¹ - ((3 : ℝ) ^ t)⁻¹ := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ht_mem.1
      rw [hd]
      clear hx_s hx_t hsplit_t' hs_mem ht_mem ht_ne t hd
      induction d with
      | zero => simp
      | succ d ih =>
        rw [show n + (d + 1) = (n + d) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
        have hterm : Real.ofDigitsTerm ω (n + d) ≤
            ((3 : ℝ) ^ (n + d))⁻¹ - ((3 : ℝ) ^ (n + d + 1))⁻¹ := by
          simp only [Real.ofDigitsTerm]
          have hwk : (ω (n + d) : ℝ) ≤ 2 := by
            have := (ω (n + d)).isLt; exact_mod_cast (show (ω (n + d) : ℕ) ≤ 2 by omega)
          have hpow : ((3 : ℝ) ^ (n + d + 1))⁻¹ = ((3 : ℝ) ^ (n + d))⁻¹ * (3 : ℝ)⁻¹ := by
            rw [pow_succ, mul_inv]
          rw [hpow]
          nlinarith [show (0 : ℝ) < ((3 : ℝ) ^ (n + d))⁻¹ by positivity]
        linarith
    dsimp [a_n]
    linarith
  have htail_t : ((3 : ℝ) ^ t)⁻¹ * Real.ofDigits (fun i ↦ ω (i + t)) ≤
      ((3 : ℝ) ^ t)⁻¹ - ((3 : ℝ) ^ (t + 1))⁻¹ := by
    have h0 := Real.ofDigits_eq_sum_add_ofDigits (fun i ↦ ω (i + t)) 1
    rw [Finset.sum_range_one, Real.ofDigitsTerm] at h0
    have hwt : (ω t : ℝ) ≤ 1 := by
      have : (ω t : ℕ) ≤ 1 := by have := (ω t).isLt; omega
      exact_mod_cast this
    have hle1 : Real.ofDigits (fun i ↦ ω (i + 1 + t)) ≤ 1 := Real.ofDigits_le_one _
    have hmul1 : (ω t : ℝ) * (3 : ℝ)⁻¹ ≤ (3 : ℝ)⁻¹ := by
      nlinarith [show (0 : ℝ) < (3 : ℝ)⁻¹ by positivity]
    have hmul2 : ((3 : ℝ))⁻¹ * Real.ofDigits (fun i ↦ ω (i + 1 + t)) ≤ (3 : ℝ)⁻¹ := by
      nlinarith [show (0 : ℝ) < (3 : ℝ)⁻¹ by positivity]
    have hle_two_thirds : Real.ofDigits (fun i ↦ ω (i + t)) ≤ 2 / 3 := by
      simp only [zero_add, pow_one] at h0
      linarith
    calc ((3 : ℝ) ^ t)⁻¹ * Real.ofDigits (fun i ↦ ω (i + t))
        ≤ ((3 : ℝ) ^ t)⁻¹ * (2 / 3) := mul_le_mul_of_nonneg_left hle_two_thirds (by positivity)
      _ = ((3 : ℝ) ^ t)⁻¹ - ((3 : ℝ) ^ (t + 1))⁻¹ := by rw [pow_succ, mul_inv]; ring
  have hm_le_t : ((3 : ℝ) ^ m)⁻¹ ≤ ((3 : ℝ) ^ (t + 1))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have hx_upper : Real.ofDigits ω + ((3 : ℝ) ^ m)⁻¹ ≤ a_n + ((3 : ℝ) ^ n)⁻¹ := by linarith
  intro y hy
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
  rw [hcyl_eq, Set.mem_Ico]
  exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

private lemma biased_ternary_ae_block_nondeg {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 3) :
    ∀ᵐ ω ∂(ternaryProductMeasure ((1 - α) / 2) α ((1 - α) / 2)),
      ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
        (∃ s ∈ Finset.Ico n (n + ⌊(1 / ((k + 1 : ℕ) : ℝ)) * (n : ℝ)⌋₊ + 1), ω s ≠ 0) ∧
        (∃ t ∈ Finset.Ico n (n + ⌊(1 / ((k + 1 : ℕ) : ℝ)) * (n : ℝ)⌋₊ + 1), ω t ≠ 2) := by
  let q : ℝ := (1 - α) / 2
  let P := ternaryProductMeasure q α q
  have hq0 : 0 < q := by dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q]; linarith
  have hsum : q + α + q = 1 := by dsimp [q]; ring
  have : IsProbabilityMeasure P :=
    isProbabilityMeasure_ternaryProductMeasure hq0.le hα0.le hq0.le hsum
  have : IsProbabilityMeasure (ternaryFin3Measure q α q) :=
    isProbabilityMeasure_ternaryFin3Measure hq0.le hα0.le hq0.le hsum
  rw [ae_all_iff]
  intro k
  let ε : ℝ := 1 / ((k + 1 : ℕ) : ℝ)
  have hε_pos : 0 < ε := by positivity
  let L : ℕ → ℕ := fun n ↦ ⌊ε * (n : ℝ)⌋₊ + 1
  let Bad : ℕ → Set (ℕ → Fin 3) := fun n ↦
    {ω : ℕ → Fin 3 | (∀ s ∈ Finset.Ico n (n + L n), ω s = 0) ∨
      (∀ t ∈ Finset.Ico n (n + L n), ω t = 2)}
  have hBad_tsum : ∑' n : ℕ, P (Bad n) ≠ ⊤ := by
    have hL_ge : ∀ n : ℕ, ε * (n : ℝ) ≤ (L n : ℝ) := fun n ↦ by
      dsimp [L]; push_cast; exact (Nat.lt_floor_add_one _).le
    have hBad_le : ∀ n : ℕ, P (Bad n) ≤ ENNReal.ofReal (2 * (q ^ ε) ^ n) := fun n ↦ by
      let B0 : Set (ℕ → Fin 3) := {ω | ∀ s ∈ Finset.Ico n (n + L n), ω s = 0}
      let B2 : Set (ℕ → Fin 3) := {ω | ∀ t ∈ Finset.Ico n (n + L n), ω t = 2}
      have hB0_meas : P B0 = (ENNReal.ofReal q) ^ (L n) := by
        let s : Finset ℕ := Finset.Ico n (n + L n)
        let u₀ : s → Fin 3 := fun _ ↦ 0
        have hpre : B0 = s.restrict ⁻¹' ({u₀} : Set (s → Fin 3)) := by
          ext ω; simp [B0, s, u₀, funext_iff]
        dsimp [P, ternaryProductMeasure]
        rw [hpre, ← Measure.map_apply (Finset.measurable_restrict s) (measurableSet_singleton u₀),
          Measure.infinitePi_map_restrict, Measure.pi_singleton]
        simp [u₀, ternaryFin3Measure_singleton_zero, s, Nat.card_Ico]
      have hB2_meas : P B2 = (ENNReal.ofReal q) ^ (L n) := by
        let s : Finset ℕ := Finset.Ico n (n + L n)
        let u₂ : s → Fin 3 := fun _ ↦ 2
        have hpre : B2 = s.restrict ⁻¹' ({u₂} : Set (s → Fin 3)) := by
          ext ω; simp [B2, s, u₂, funext_iff]
        dsimp [P, ternaryProductMeasure]
        rw [hpre, ← Measure.map_apply (Finset.measurable_restrict s) (measurableSet_singleton u₂),
          Measure.infinitePi_map_restrict, Measure.pi_singleton]
        simp [u₂, ternaryFin3Measure_singleton_two, s, Nat.card_Ico]
      have hpow_le : (ENNReal.ofReal q) ^ (L n) ≤ ENNReal.ofReal ((q ^ ε) ^ n) := by
        rw [← ENNReal.ofReal_pow hq0.le]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Real.rpow_natCast q (L n), ← Real.rpow_natCast (q ^ ε) n,
          ← Real.rpow_mul hq0.le]
        exact Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le (hL_ge n)
      calc P (Bad n) = P (B0 ∪ B2) := rfl
        _ ≤ P B0 + P B2 := measure_union_le B0 B2
        _ ≤ ENNReal.ofReal ((q ^ ε) ^ n) + ENNReal.ofReal ((q ^ ε) ^ n) := add_le_add
            (hB0_meas.le.trans hpow_le) (hB2_meas.le.trans hpow_le)
        _ = ENNReal.ofReal (2 * (q ^ ε) ^ n) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity), two_mul]
    have hqε_lt : q ^ ε < 1 := Real.rpow_lt_one hq0.le hq1 hε_pos
    have hreal : Summable (fun n : ℕ ↦ 2 * (q ^ ε) ^ n) :=
      (summable_geometric_of_lt_one (by positivity) hqε_lt).mul_left (2 : ℝ)
    exact (calc ∑' n : ℕ, P (Bad n)
        ≤ ∑' n : ℕ, ENNReal.ofReal (2 * (q ^ ε) ^ n) :=
            tsum_le_tsum hBad_le
      _ = ENNReal.ofReal (∑' n : ℕ, 2 * (q ^ ε) ^ n) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hreal).symm
      _ < ⊤ := ENNReal.ofReal_lt_top).ne
  have hbc := MeasureTheory.ae_eventually_notMem hBad_tsum
  filter_upwards [hbc] with ω hω
  filter_upwards [hω] with n hn
  simp only [Bad, Set.mem_ofPred_eq, not_or, not_forall, exists_prop] at hn
  exact hn

private lemma ternaryEntropy_div_log_three_le_dimH {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 3) :
    ENNReal.ofReal (ternaryEntropy α / Real.log 3) ≤ dimH infiniteDerivSet := by
  let q : ℝ := (1 - α) / 2
  let P := ternaryProductMeasure q α q
  let Q := ternaryFin3Measure q α q
  have hq0 : 0 < q := by dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q]; linarith
  have hsum : q + α + q = 1 := by dsimp [q]; ring
  have : IsProbabilityMeasure Q :=
    isProbabilityMeasure_ternaryFin3Measure hq0.le hα0.le hq0.le hsum
  have : IsProbabilityMeasure P :=
    isProbabilityMeasure_ternaryProductMeasure hq0.le hα0.le hq0.le hsum
  let φ : (ℕ → Fin 3) → ℝ := fun ω ↦ Real.ofDigits ω
  let μ : Measure ℝ := P.map φ
  have : IsProbabilityMeasure μ := ⟨by
    rw [Measure.map_apply measurable_ofDigits_fin3 MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  let w : Fin 3 → ℝ := fun d ↦ if d = 1 then α else q
  have hw_pos : ∀ d : Fin 3, 0 < w d := fun d ↦ by fin_cases d <;> simp [w, hq0, hα0]
  have hw_lt : ∀ d : Fin 3, w d < 1 := fun d ↦ by
    fin_cases d <;> simp [w, hq1, (show α < 1 by linarith)]
  have hQ_eq : ∀ d : Fin 3, Q {d} = ENNReal.ofReal (w d) := fun d ↦ by
    fin_cases d <;> simp [Q, w, ternaryFin3Measure]
  -- 1. Strong Law for digit-1 frequency `α` and Shannon information `-log w(ω_i)`.
  let f1 : Fin 3 → ℝ := fun d ↦ if d = 1 then 1 else 0
  let g : Fin 3 → ℝ := fun d ↦ -Real.log (w d)
  have hf1_int : Integrable f1 Q := Integrable.of_finite
  have hg_int : Integrable g Q := Integrable.of_finite
  have hf1_mean : ∫ y, f1 y ∂Q = α := by
    rw [integral_fintype hf1_int, Fin.sum_univ_three]
    simp [Measure.real, f1, Q, ternaryFin3Measure, ENNReal.toReal_ofReal hq0.le,
      ENNReal.toReal_ofReal hα0.le]
  have hg_mean : ∫ y, g y ∂Q = ternaryEntropy α := by
    rw [integral_fintype hg_int, Fin.sum_univ_three]
    simp [Measure.real, g, w, Q, q, ternaryEntropy, ternaryFin3Measure,
      ENNReal.toReal_ofReal hq0.le, ENNReal.toReal_ofReal hα0.le]
    ring
  have hsll1 := TauCeti.Probability.strong_law_ae_infinitePi Q hf1_int
  have hsllg := TauCeti.Probability.strong_law_ae_infinitePi Q hg_int
  have hprop_ae : ∀ᵐ ω ∂P, Real.IsProperDigits ω := by
    rw [ae_iff]
    exact ternaryProductMeasure_not_isProperDigits_eq_zero hq0.le hα0.le hq0.le hq1 hsum
  have hblock_ae := biased_ternary_ae_block_nondeg hα0 hα1
  let s : ℝ := ternaryEntropy α / Real.log 3
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  -- 2. For `P`-a.e. `ω`, `φ ω ∈ infiniteDerivPosSet` and `ENNReal.ofReal s ≤ lowerPointwiseDim`.
  have hae_good : ∀ᵐ ω ∂P,
      φ ω ∈ infiniteDerivPosSet ∧ ENNReal.ofReal s ≤ MeasureTheory.lowerPointwiseDim μ (φ ω) := by
    filter_upwards [hsll1, hsllg, hprop_ae, hblock_ae] with ω h1 hg hprop hblk
    rw [hf1_mean] at h1
    rw [hg_mean] at hg
    have hx_ico : φ ω ∈ Ico (0 : ℝ) 1 := hprop.ofDigits_mem_Ico (by norm_num)
    have hdig : Real.digits (φ ω) 3 = ω :=
      Real.digits_ofDigits_of_isProperDigits (b := 3) (by norm_num) hprop
    have hfreq : hasTernaryOneFreq (φ ω) α := by
      have hcnt : ∀ n : ℕ, (ternaryOneCount 1 n (φ ω) : ℝ) / (n : ℝ) =
          (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f1 (ω i) := fun n ↦ by
        rw [mul_comm, ← div_eq_mul_inv]
        congr 1
        have hcard :
            ternaryOneCount 1 n (φ ω) = ((Finset.range n).filter (fun i ↦ ω i = 1)).card := by
          rw [ternaryOneCount_def, ternaryDigitCount_def]
          refine Finset.card_bij (fun k _ ↦ k - 1) ?_ ?_ ?_
          · intro k hk
            have hk_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
            have hk1 : 1 ≤ k := (Finset.mem_filter.mp hk).2.1
            have hdigk : ternaryDigit (φ ω) k = 1 := (Finset.mem_filter.mp hk).2.2
            rw [ternaryDigit_of_ne_one hx_ico.2.ne hk1, hdig] at hdigk
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Fin.ext hdigk⟩
          · intro a ha b hb hab
            have ha1 : 1 ≤ a := (Finset.mem_filter.mp ha).2.1
            have hb1 : 1 ≤ b := (Finset.mem_filter.mp hb).2.1
            omega
          · intro i hi
            have hi_rng := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
            have hi_eq : ω i = 1 := (Finset.mem_filter.mp hi).2
            refine ⟨i + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
              by omega, ?_⟩, by omega⟩
            rw [ternaryDigit_of_ne_one hx_ico.2.ne (by omega), hdig, show i + 1 - 1 = i by omega]
            exact congr_arg Fin.val hi_eq
        rw [hcard, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_const_zero,
          add_zero]
      simpa only [hasTernaryOneFreq, smul_eq_mul, ← hcnt] using h1
    refine ⟨⟨Ico_subset_Icc_self hx_ico,
      (kawamuraFun_hasPosInfDeriv_of_freq_lt (Ico_subset_Icc_self hx_ico) hfreq hα1).1⟩, ?_⟩
    -- Prove `ENNReal.ofReal ((1 / (1 + ε)) * s) ≤ lowerPointwiseDim μ (φ ω)` for every `k : ℕ`.
    have hk_bound : ∀ k : ℕ,
        ENNReal.ofReal ((1 / (1 + 1 / ((k + 1 : ℕ) : ℝ))) * s) ≤
          MeasureTheory.lowerPointwiseDim μ (φ ω) := by
      intro k
      let ε : ℝ := 1 / ((k + 1 : ℕ) : ℝ)
      have hε_pos : 0 < ε := by positivity
      let m : ℕ → ℕ := fun n ↦ n + ⌊ε * (n : ℝ)⌋₊ + 1
      let r : ℕ → ℝ := fun n ↦ ((3 : ℝ) ^ m n)⁻¹
      have hr_pos : ∀ n : ℕ, 0 < r n := fun n ↦ by dsimp [r]; positivity
      have hr_zero : Tendsto r atTop (𝓝 0) := by
        have hm_top : Tendsto m atTop atTop :=
          tendsto_atTop_mono (fun n : ℕ ↦ (by dsimp [m]; omega : n ≤ m n)) tendsto_id
        have hpow : Tendsto (fun n : ℕ ↦ (1 / 3 : ℝ) ^ m n) atTop (𝓝 0) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hm_top
        simpa only [r, one_div, inv_pow, Function.comp_def] using hpow
      have hm_step : ∀ n : ℕ, m n ≤ m (n + 1) ∧ m (n + 1) ≤ m n + (⌊ε⌋₊ + 2) := fun n ↦ by
        have hfl_mono : ⌊ε * (n : ℝ)⌋₊ ≤ ⌊ε * ((n + 1 : ℕ) : ℝ)⌋₊ :=
          Nat.floor_mono (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ n) hε_pos.le)
        have hfl_add : ⌊ε * ((n + 1 : ℕ) : ℝ)⌋₊ ≤ ⌊ε * (n : ℝ)⌋₊ + ⌊ε⌋₊ + 1 := by
          refine Nat.le_of_lt_succ ((Nat.floor_lt (by positivity)).mpr ?_)
          have h1 : ε * (n : ℝ) < (⌊ε * (n : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
          have h2 : ε < (⌊ε⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
          have hmul : ε * (((n + 1 : ℕ) : ℝ)) = ε * (n : ℝ) + ε := by push_cast; ring
          push_cast
          linarith
        dsimp [m]
        omega
      let c : ℝ := ((3 : ℝ) ^ (⌊ε⌋₊ + 2))⁻¹
      have hc_pos : 0 < c := by dsimp [c]; positivity
      have hr_step : ∀ n : ℕ, c * r n ≤ r (n + 1) ∧ r (n + 1) ≤ r n := fun n ↦ by
        obtain ⟨h1, h2⟩ := hm_step n
        refine ⟨?_, inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) h1)⟩
        dsimp [c, r]
        rw [← mul_inv, ← pow_add]
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
      rw [MeasureTheory.lowerPointwiseDim_eq_liminf_of_ratio_bound
        μ (φ ω) hc_pos hr_pos hr_zero hr_step]
      have hscale : Tendsto (fun n : ℕ ↦ (n : ℝ) / (m n : ℝ)) atTop (𝓝 (1 / (1 + ε))) := by
        have hinv : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 (1 + ε)) := by
          have hlo : ∀ᶠ n : ℕ in atTop, 1 + ε ≤ (m n : ℝ) / (n : ℝ) := by
            filter_upwards [eventually_ge_atTop 1] with n hn
            have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
            rw [le_div_iff₀ hn_pos]
            have hfl : ε * (n : ℝ) ≤ (⌊ε * (n : ℝ)⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one _).le
            dsimp [m]; push_cast; nlinarith
          have hhi : ∀ᶠ n : ℕ in atTop, (m n : ℝ) / (n : ℝ) ≤ 1 + ε + 1 / (n : ℝ) := by
            filter_upwards [eventually_ge_atTop 1] with n hn
            have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
            rw [div_le_iff₀ hn_pos]
            have hfl : (⌊ε * (n : ℝ)⌋₊ : ℝ) ≤ ε * (n : ℝ) := Nat.floor_le (by positivity)
            dsimp [m]; push_cast
            have h1 : (1 / (n : ℝ)) * (n : ℝ) = 1 := one_div_mul_cancel hn_pos.ne'
            nlinarith
          have ht1 : Tendsto (fun _ : ℕ ↦ 1 + ε) atTop (𝓝 (1 + ε)) := tendsto_const_nhds
          have ht2 : Tendsto (fun n : ℕ ↦ 1 + ε + 1 / (n : ℝ)) atTop (𝓝 (1 + ε)) := by
            simpa only [add_zero] using
              (tendsto_const_nhds (x := 1 + ε)).add tendsto_one_div_atTop_nhds_zero_nat
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht1 ht2 hlo hhi
        simpa only [one_div, inv_div] using hinv.inv₀ (by positivity : 1 + ε ≠ 0)
      have hg' : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (ω i))
          atTop (𝓝 (ternaryEntropy α)) := by
        simpa only [smul_eq_mul] using hg
      have hprod_lim : Tendsto
          (fun n : ℕ ↦ ((n : ℝ) / (m n : ℝ)) *
            (((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (ω i)) / Real.log 3))
          atTop (𝓝 ((1 / (1 + ε)) * s)) :=
        hscale.mul (hg'.div_const (Real.log 3))
      have hev_le : ∀ᶠ n : ℕ in atTop,
          ENNReal.ofReal (((n : ℝ) / (m n : ℝ)) *
            (((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (ω i)) / Real.log 3)) ≤
            MeasureTheory.pointwiseDimRatio μ (φ ω) (r n) := by
        filter_upwards [hblk k, eventually_ge_atTop 1] with n ⟨hs, ht⟩ hn1
        have hball_sub : Metric.ball (φ ω) (r n) ⊆
            Real.radixCylinder 3 (fun i : Fin n ↦ ω i) :=
          ball_subset_radixCylinder_of_nondeg_digits ω hs ht
        have hcyl_meas : μ (Real.radixCylinder 3 (fun i : Fin n ↦ ω i)) =
            ENNReal.ofReal (∏ i ∈ Finset.range n, w (ω i)) := by
          rw [Measure.map_apply measurable_ofDigits_fin3 (Real.measurableSet_radixCylinder 3 _),
            ternaryProductMeasure_preimage_radixCylinder_eq hq0.le hα0.le hq0.le hq1 hsum _]
          simp_rw [show ∀ d : Fin 3, ternaryFin3Measure q α q {d} = ENNReal.ofReal (w d) from hQ_eq]
          rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (hw_pos _).le),
            Fin.prod_univ_eq_prod_range (fun i ↦ w (ω i)) n]
        have hball_le : μ (Metric.ball (φ ω) (r n)) ≤
            ENNReal.ofReal (∏ i ∈ Finset.range n, w (ω i)) :=
          (measure_mono hball_sub).trans_eq hcyl_meas
        have hprod_pos : 0 < ∏ i ∈ Finset.range n, w (ω i) :=
          Finset.prod_pos fun i _ ↦ hw_pos (ω i)
        by_cases hμ0 : μ (Metric.ball (φ ω) (r n)) = 0
        · simp [hμ0]
        have hμtop : μ (Metric.ball (φ ω) (r n)) ≠ ⊤ := measure_ne_top _ _
        simp only [MeasureTheory.pointwiseDimRatio_def, Measure.real, hμ0, hμtop, ↓reduceIte]
        refine ENNReal.ofReal_le_ofReal ?_
        have htoReal : (μ (Metric.ball (φ ω) (r n))).toReal ≤ ∏ i ∈ Finset.range n, w (ω i) := by
          simpa [ENNReal.toReal_ofReal hprod_pos.le] using
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hball_le
        have hlog_le : Real.log (μ (Metric.ball (φ ω) (r n))).toReal ≤
            -∑ i ∈ Finset.range n, g (ω i) := by
          calc Real.log (μ (Metric.ball (φ ω) (r n))).toReal
              ≤ Real.log (∏ i ∈ Finset.range n, w (ω i)) :=
                Real.log_le_log (ENNReal.toReal_pos hμ0 hμtop) htoReal
            _ = ∑ i ∈ Finset.range n, Real.log (w (ω i)) :=
                Real.log_prod fun i _ ↦ (hw_pos (ω i)).ne'
            _ = -∑ i ∈ Finset.range n, g (ω i) := by
                simp [g, Finset.sum_neg_distrib]
        have hlog_r : Real.log (r n) = -(m n : ℝ) * Real.log 3 := by
          dsimp [r]; rw [Real.log_inv, Real.log_pow]; ring
        have hm_pos : (0 : ℝ) < (m n : ℝ) := by dsimp [m]; positivity
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hden_neg : -(m n : ℝ) * Real.log 3 < 0 := by nlinarith
        have hcalc : ((n : ℝ) / (m n : ℝ)) *
            (((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (ω i)) / Real.log 3) *
            (-(m n : ℝ) * Real.log 3) = -∑ i ∈ Finset.range n, g (ω i) := by
          field_simp [hm_pos.ne', hn_pos.ne', hlog3_pos.ne']
        rw [hlog_r, div_eq_mul_inv (Real.log (μ (Metric.ball (φ ω) (r n))).toReal)]
        have hinv_neg : (-(m n : ℝ) * Real.log 3)⁻¹ < 0 := inv_lt_zero.mpr hden_neg
        have hmul_le := mul_le_mul_of_nonpos_right hlog_le hinv_neg.le
        have hcancel_lhs : ((n : ℝ) / (m n : ℝ)) *
            (((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (ω i)) / Real.log 3) =
            (-∑ i ∈ Finset.range n, g (ω i)) * (-(m n : ℝ) * Real.log 3)⁻¹ := by
          rw [← hcalc, mul_assoc, mul_inv_cancel₀ hden_neg.ne, mul_one]
        linarith
      have hlim_enn : Tendsto
          (fun n : ℕ ↦ ENNReal.ofReal (((n : ℝ) / (m n : ℝ)) *
            (((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (ω i)) / Real.log 3)))
          atTop (𝓝 (ENNReal.ofReal ((1 / (1 + ε)) * s))) :=
        (ENNReal.continuous_ofReal.tendsto _).comp hprod_lim
      exact hlim_enn.liminf_eq ▸
        Filter.liminf_le_liminf hev_le (by isBoundedDefault) (by isBoundedDefault)
    -- Pass `k → ∞` so `(1 / (1 + 1 / (k + 1))) * s → s`.
    have hlim_k : Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((1 / (1 + 1 / ((k + 1 : ℕ) : ℝ))) * s))
        atTop (𝓝 (ENNReal.ofReal s)) := by
      refine (ENNReal.continuous_ofReal.tendsto s).comp ?_
      have h1 : Tendsto (fun k : ℕ ↦ 1 / (1 + 1 / ((k + 1 : ℕ) : ℝ))) atTop (𝓝 1) := by
        have hden : Tendsto (fun k : ℕ ↦ 1 + 1 / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
          simpa only [Nat.cast_add, Nat.cast_one, add_zero] using
            (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using hden.inv₀ one_ne_zero
      simpa using h1.mul_const s
    exact le_of_tendsto hlim_k (Eventually.of_forall hk_bound)
  -- 3. Restrict to `E_α := {x ∈ infiniteDerivPosSet | ENNReal.ofReal s ≤ lowerPointwiseDim μ x}`.
  let E_α : Set ℝ :=
    {x ∈ infiniteDerivPosSet | ENNReal.ofReal s ≤ MeasureTheory.lowerPointwiseDim μ x}
  have hE_sub : E_α ⊆ infiniteDerivSet := fun x hx ↦ Or.inl hx.1
  have hcomp : P (φ ⁻¹' E_α)ᶜ = 0 := by
    rw [ae_iff] at hae_good
    refine measure_mono_null (fun ω hω ↦ ?_) hae_good
    simpa [E_α] using hω
  have hpre_ge_one : (1 : ℝ≥0∞) ≤ P (φ ⁻¹' E_α) := by
    have huniv : P Set.univ = 1 := measure_univ
    calc (1 : ℝ≥0∞) = P Set.univ := huniv.symm
      _ ≤ P ((φ ⁻¹' E_α) ∪ (φ ⁻¹' E_α)ᶜ) := measure_mono (Set.union_compl_self _).symm.subset
      _ ≤ P (φ ⁻¹' E_α) + P (φ ⁻¹' E_α)ᶜ := measure_union_le _ _
      _ = P (φ ⁻¹' E_α) := by rw [hcomp, add_zero]
  have hμE_pos : 0 < μ E_α :=
    zero_lt_one.trans_le
      (hpre_ge_one.trans (Measure.le_map_apply measurable_ofDigits_fin3.aemeasurable E_α))
  exact (MeasureTheory.ofReal_le_dimH_of_forall_le_lowerPointwiseDim hμE_pos fun _ hx ↦ hx.2).trans
    (dimH_mono hE_sub)

/-- **Corollary 3.2 (Hausdorff dimension one)**:
the set `F := {x ∈ [0, 1] : K'(x) = ±∞}` has Hausdorff dimension `1`. -/
theorem dimH_infiniteDerivSet_eq_one :
    dimH infiniteDerivSet = 1 := by
  refine le_antisymm ?_ ?_
  · exact (dimH_mono (Set.subset_univ infiniteDerivSet)).trans_eq Real.dimH_univ
  · have hlim : Tendsto (fun α : ℝ ↦ ENNReal.ofReal (ternaryEntropy α / Real.log 3))
        (𝓝[<] (1 / 3 : ℝ)) (𝓝 1) := by
      simpa only [ENNReal.ofReal_one, Function.comp_def] using
        (ENNReal.continuous_ofReal.tendsto 1).comp tendsto_ternaryEntropy_div_log_three
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 3)] with α hα
    exact ternaryEntropy_div_log_three_le_dimH hα.1 hα.2

end HausdorffDimensionOne

/-! ### 5. Concrete Non-Vacuity and Boundary Witnesses -/

section Witnesses

/-- At `x = 0`, the ternary digit-1 frequency is `p_1(0) = 0 < 1 / 3`. -/
theorem hasTernaryOneFreq_zero : hasTernaryOneFreq 0 0 := by
  have hcnt : ∀ n : ℕ, ternaryOneCount 1 n 0 = 0 := fun n ↦ by
    rw [ternaryOneCount_def, ternaryDigitCount_def, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro k _
    simp
  simp [hasTernaryOneFreq, hcnt]

/-- Non-vacuity witness (`+∞` derivative): `0 ∈ infiniteDerivPosSet ⊆ infiniteDerivSet` and
`K'(0) = +∞`. -/
theorem zero_mem_infiniteDerivPosSet :
    (0 : ℝ) ∈ infiniteDerivPosSet ∧ (0 : ℝ) ∈ infiniteDerivSet := by
  have hmem : (0 : ℝ) ∈ infiniteDerivPosSet :=
    ⟨left_mem_Icc.mpr zero_le_one,
      (kawamuraFun_hasPosInfDeriv_of_freq_lt (left_mem_Icc.mpr zero_le_one)
        hasTernaryOneFreq_zero (by norm_num)).1⟩
  exact ⟨hmem, Or.inl hmem⟩

private lemma digits_one_half_three : Real.digits (1 / 2 : ℝ) 3 = fun _ : ℕ ↦ (1 : Fin 3) := by
  let d : ℕ → Fin 3 := fun _ ↦ 1
  have hd_prop : Real.IsProperDigits d := fun N ↦ ⟨N, le_rfl, by simp [d]⟩
  have hd_val : Real.ofDigits d = 1 / 2 := by
    have hgeom : (∑' i : ℕ, (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ i) = 1 / 2 := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    rw [← hgeom]
    refine tsum_congr fun i ↦ ?_
    simp only [Real.ofDigitsTerm, d, Fin.val_one, Nat.cast_one, pow_succ, mul_inv, one_div, inv_pow]
    ring
  rw [← hd_val, Real.digits_ofDigits_of_isProperDigits (b := 3) (by norm_num) hd_prop]

/-- At `x = 1 / 2 = 0.111..._3`, the ternary digit-1 frequency is `p_1(1 / 2) = 1 > 1 / 3`. -/
theorem hasTernaryOneFreq_one_half : hasTernaryOneFreq (1 / 2) 1 := by
  have hcnt : ∀ n : ℕ, ternaryOneCount 1 n (1 / 2) = n := fun n ↦ by
    rw [ternaryOneCount_def, ternaryDigitCount_def]
    have hfilt :
        (Finset.Icc 1 n).filter (fun k ↦ 1 ≤ k ∧ ternaryDigit (1 / 2) k = 1) =
          Finset.Icc 1 n := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, and_iff_left_iff_imp]
      intro hk
      refine ⟨hk.1, ?_⟩
      rw [ternaryDigit_of_ne_one (by norm_num) hk.1, digits_one_half_three]
      rfl
    rw [hfilt, Nat.card_Icc]
    omega
  rw [hasTernaryOneFreq]
  refine tendsto_atTop_nhds.mpr fun U hU h1U ↦ ?_
  refine ⟨1, fun n hn ↦ ?_⟩
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hval : (ternaryOneCount 1 n (1 / 2) : ℝ) / (n : ℝ) = 1 := by
    rw [hcnt n, div_self hn_ne]
  rwa [hval]

/-- Non-vacuity witness (`-∞` derivative): `1 / 2 ∈ infiniteDerivNegSet ⊆ infiniteDerivSet` and
`K'(1 / 2) = -∞`. -/
theorem one_half_mem_infiniteDerivNegSet :
    (1 / 2 : ℝ) ∈ infiniteDerivNegSet ∧ (1 / 2 : ℝ) ∈ infiniteDerivSet := by
  have hx : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hmem : (1 / 2 : ℝ) ∈ infiniteDerivNegSet :=
    ⟨hx, (kawamuraFun_hasNegInfDeriv_of_freq_gt hx hasTernaryOneFreq_one_half (by norm_num)).1⟩
  exact ⟨hmem, Or.inr hmem⟩

private def digitsElevenTwentySixths : ℕ → Fin 3 :=
  fun i ↦ if i % 3 = 0 then 1 else if i % 3 = 1 then 0 else 2

private lemma digits_eleven_twenty_sixths_three :
    Real.digits (11 / 26 : ℝ) 3 = digitsElevenTwentySixths := by
  have hd_prop : Real.IsProperDigits digitsElevenTwentySixths := fun N ↦
    ⟨3 * N, by omega, by simp [digitsElevenTwentySixths]⟩
  have hd_val : Real.ofDigits digitsElevenTwentySixths = 11 / 26 := by
    have hlim_part : Tendsto (fun k : ℕ ↦ ∑ i ∈ Finset.range (3 * k),
        Real.ofDigitsTerm digitsElevenTwentySixths i) atTop (𝓝 (11 / 26 : ℝ)) := by
      have hblock : ∀ k : ℕ, (∑ i ∈ Finset.range (3 * k),
          Real.ofDigitsTerm digitsElevenTwentySixths i) =
          ∑ m ∈ Finset.range k, (11 / 27 : ℝ) * (1 / 27 : ℝ) ^ m := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [show 3 * (k + 1) = 3 * k + 1 + 1 + 1 by omega, Finset.sum_range_succ,
            Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
          have h0 : digitsElevenTwentySixths (3 * k) = 1 := by simp [digitsElevenTwentySixths]
          have h1 : digitsElevenTwentySixths (3 * k + 1) = 0 := by
            simp [digitsElevenTwentySixths, show (3 * k + 1) % 3 = 1 by omega]
          have h2 : digitsElevenTwentySixths (3 * k + 1 + 1) = 2 := by
            simp [digitsElevenTwentySixths, show (3 * k + 1 + 1) % 3 = 2 by omega]
          simp only [Real.ofDigitsTerm, h0, h1, h2, Fin.val_one, Fin.val_zero, Fin.val_two,
            Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat, zero_mul, add_zero]
          have hp1 : (3 : ℝ) ^ (3 * k + 1) = 3 * (27 : ℝ) ^ k := by
            rw [pow_succ, pow_mul]; norm_num; ring
          have hp2 : (3 : ℝ) ^ (3 * k + 1 + 1 + 1) = 27 * (27 : ℝ) ^ k := by
            rw [show 3 * k + 1 + 1 + 1 = 3 * k + 3 by omega, pow_add, pow_mul]; norm_num; ring
          rw [hp1, hp2, one_div, inv_pow]
          ring
      simp_rw [hblock]
      have hgeom : HasSum (fun m : ℕ ↦ (11 / 27 : ℝ) * (1 / 27 : ℝ) ^ m) (11 / 26 : ℝ) := by
        have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 27)
          (by norm_num)).mul_left (11 / 27 : ℝ)
        convert hg using 1
        norm_num
      exact hgeom.tendsto_sum_nat
    have hlim_full := (Real.summable_ofDigitsTerm
      (digits := digitsElevenTwentySixths)).hasSum.tendsto_sum_nat
    have hmul3 : Tendsto (fun k : ℕ ↦ 3 * k) atTop atTop :=
      Filter.tendsto_atTop_atTop_of_monotone (fun _ _ hab ↦ Nat.mul_le_mul_left 3 hab)
        (fun b ↦ ⟨b, by omega⟩)
    exact tendsto_nhds_unique (hlim_full.comp hmul3) hlim_part
  rw [← hd_val, Real.digits_ofDigits_of_isProperDigits (b := 3) (by norm_num) hd_prop]

private lemma ternaryOneCount_eleven_twenty_sixths (n : ℕ) :
    ternaryOneCount 1 n (11 / 26) = (n + 2) / 3 := by
  induction n with
  | zero => simp [ternaryDigitCount_def]
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [ternaryOneCount_def, ternaryDigitCount_def, hIcc, Finset.filter_insert]
    have hdig : ternaryDigit (11 / 26) (n + 1) =
        if n % 3 = 0 then 1 else if n % 3 = 1 then 0 else 2 := by
      rw [ternaryDigit_of_ne_one (by norm_num) (by omega), digits_eleven_twenty_sixths_three]
      dsimp [digitsElevenTwentySixths]
      split_ifs <;> simp
    have hprev :
        ((Finset.Icc 1 n).filter (fun k ↦ 1 ≤ k ∧ ternaryDigit (11 / 26) k = 1)).card =
          ternaryOneCount 1 n (11 / 26) := by
      rw [ternaryOneCount_def, ternaryDigitCount_def]
    split_ifs with h1
    · rw [Finset.card_insert_of_notMem (by simp), hprev, ih]
      rw [hdig] at h1
      split_ifs at h1 with hm0 hm1 <;> simp at h1
      omega
    · rw [hprev, ih]
      rw [hdig] at h1
      split_ifs at h1 with hm0 hm1
      · simp at h1
      · omega
      · omega

/-- Boundary witness (`p_1(x) = 1 / 3`): at `x = 11 / 26 = 0.102102..._3`, the digit-1 frequency
exists and equals `1 / 3`, while `n - 3 I_1(1, n; 11 / 26) ∈ {-2, -1, 0}` oscillates and
`11 / 26 ∉ infiniteDerivSet`. -/
theorem hasTernaryOneFreq_eleven_twenty_sixths :
    hasTernaryOneFreq (11 / 26) (1 / 3) ∧ (11 / 26 : ℝ) ∉ infiniteDerivSet := by
  have hfreq : hasTernaryOneFreq (11 / 26) (1 / 3) := by
    have hlo : ∀ᶠ n : ℕ in atTop, (1 / 3 : ℝ) ≤
        (ternaryOneCount 1 n (11 / 26) : ℝ) / (n : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [ternaryOneCount_eleven_twenty_sixths, div_le_div_iff₀ (by norm_num) hn_pos]
      have hdiv : 1 * n ≤ ((n + 2) / 3) * 3 := by omega
      exact_mod_cast hdiv
    have hhi : ∀ᶠ n : ℕ in atTop, (ternaryOneCount 1 n (11 / 26) : ℝ) / (n : ℝ) ≤
        1 / 3 + 2 / (3 * (n : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [ternaryOneCount_eleven_twenty_sixths, div_le_iff₀ hn_pos]
      have hdiv : 3 * ((n + 2) / 3) ≤ n + 2 := by omega
      have hdivR : 3 * (((n + 2) / 3 : ℕ) : ℝ) ≤ (n : ℝ) + 2 := by exact_mod_cast hdiv
      have hcancel : (1 / 3 + 2 / (3 * (n : ℝ))) * (n : ℝ) = ((n : ℝ) + 2) / 3 := by
        field_simp [hn_pos.ne']
      linarith
    have ht1 : Tendsto (fun _ : ℕ ↦ (1 / 3 : ℝ)) atTop (𝓝 (1 / 3)) := tendsto_const_nhds
    have ht2 : Tendsto (fun n : ℕ ↦ (1 / 3 : ℝ) + 2 / (3 * (n : ℝ))) atTop (𝓝 (1 / 3)) := by
      have h0 : Tendsto (fun n : ℕ ↦ (2 / 3 : ℝ) * (1 / (n : ℝ))) atTop (𝓝 0) := by
        simpa using tendsto_one_div_atTop_nhds_zero_nat.const_mul (2 / 3 : ℝ)
      have h1 := tendsto_const_nhds (x := (1 / 3 : ℝ)).add h0
      rw [add_zero] at h1; convert h1 using 1; ext n; ring
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht1 ht2 hlo hhi
  refine ⟨hfreq, fun hmem ↦ ?_⟩
  have hx : (11 / 26 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hbounds : ∀ n : ℕ, (-2 : ℝ) ≤ (n : ℝ) - 3 * (ternaryOneCount 1 n (11 / 26) : ℝ) ∧
      (n : ℝ) - 3 * (ternaryOneCount 1 n (11 / 26) : ℝ) ≤ 0 := fun n ↦ by
    rw [ternaryOneCount_eleven_twenty_sixths]
    have h1R : (n : ℝ) ≤ 3 * (((n + 2) / 3 : ℕ) : ℝ) := by
      exact_mod_cast (show n ≤ 3 * ((n + 2) / 3) by omega)
    have h2R : 3 * (((n + 2) / 3 : ℕ) : ℝ) ≤ (n : ℝ) + 2 := by
      exact_mod_cast (show 3 * ((n + 2) / 3) ≤ n + 2 by omega)
    exact ⟨by linarith, by linarith⟩
  rcases (mem_infiniteDerivSet_iff.mp hmem).2 with htop | hbot
  · obtain ⟨n, hn⟩ :=
      (((kawamuraFun_hasPosInfDeriv_iff hx).1.mp htop).eventually_gt_atTop 0).exists
    linarith [(hbounds n).2]
  · obtain ⟨n, hn⟩ :=
      (((kawamuraFun_hasNegInfDeriv_iff hx).1.mp hbot).eventually_lt_atBot (-2)).exists
    linarith [(hbounds n).1]
end Witnesses
end Papers.arxiv_2110_11555
