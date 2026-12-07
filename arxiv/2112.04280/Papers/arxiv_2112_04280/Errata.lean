module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rangel Baldasso, Roberto I. Oliveira, Alan
   Pereira, Guilherme Reis, "A proof of Sanov's Theorem via discretizations", arXiv:2112.04280v2,
   https://arxiv.org/abs/2112.04280v1, DOI: https://doi.org/10.1007/s10959-022-01174-0. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.LargeDeviations.BoundedLipschitzMetric
public import Papers.arxiv_2112_04280.Discretization

import PaperLib.InformationTheory.KullbackLeibler.SubSigma
import PaperLib.Probability.LargeDeviations.SanovPolish
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Counterexamples and Repaired Bounds for Baldasso–Oliveira–Pereira–Reis (`arXiv:2112.04280`)

Lean 4 counterexamples on genuine Polish Borel spaces (`ℝ` and full-support closed Polish
subspaces) and repaired bounds for the three compiled-source discrepancies in
`Sanov.tex`:

1. **Lemma 4.3 (lines 247–251) and Eq. (6.1) (lines 515–516)**:
   - `erratum_supinf_gaussianReal`: For the standard Gaussian `μ₀ := (gaussianReal 0 1)` on `ℝ`,
     every `D : TaggedPartitionSeq μ₀` (which automatically satisfies
     `closure (⋃ m, D.compactSet m) = Set.univ`), and every starting level `m₀ : ℕ`, there exists
     `υ : ProbabilityMeasure ℝ` with `sanovRate μ₀ υ ≠ ⊤` such that the `m₀`-ball infimum
     already collapses to `⊤`, forcing
     `(⨆ (m : ℕ) (_ : m₀ ≤ m), ⨅ σ ∈ boundedLipClosedBall υ (1 / Real.sqrt (m + 1 : ℝ)),
       sanovRate (D.discMeasure m μ₀) σ) = ⊤ ≠ sanovRate μ₀ υ`.
   - `erratum_supinf_ge_sanovRate_scale_two`: Even under the additional finite-rate scale
     condition `(sanovRate μ υ).toReal ≤ (m₀ + 1 : ℝ)` invoked in the proof of Proposition 4.6
     (line 376) and the exhaustion condition `closure (⋃ m, D.compactSet m) = Set.univ` (line
     176), on the closed Polish subspace `({0, 2, 4} : Set ℝ)` with full-support law
     `μ = (299/300) δ₀ + (1/320) δ₂ + (1/4800) δ₄`, `υ = (5/8) δ₀ + (3/8) δ₂`, explicit
     `D : TaggedPartitionSeq μ`, and `m₀ = 1`, we have `sanovRate μ υ ≠ ⊤`,
     `(sanovRate μ υ).toReal ≤ (m₀ + 1 : ℝ)`, the `m₀`-ball infimum equals `⊤`, and the supremum
     from `m₀` differs from `sanovRate μ υ`.
2. **Eq. (4.16) (lines 363–366)**:
   - `erratum_eq_bound_I_scale_two`: On the same full-support Polish space `({0, 2, 4} : Set ℝ)`,
     `(μ, υ, D)` at `m = 1` satisfies `closure (⋃ m, D.compactSet m) = Set.univ` and `HasLDP` with
     rate `I := sanovRate μ` by `hasLDP_empiricalMeasure_polish`, yet Eq. (4.16) fails directly.
   - `three_div_le_inv_sqrt_iff`: Sharp threshold
     `3 / (m + 1 : ℝ) ≤ 1 / Real.sqrt (m + 1 : ℝ) ↔ 8 ≤ m`.
3. **Proof of Lemma 5.2 (line 468)**:
   - `erratum_martingale_tail_bound_real` and `erratum_martingale_tail_bound_fullSupport`: On `ℝ`
     (and on the full-support Polish subspace `({0, 1} : Set ℝ)` where
     `closure (⋃ k, D.compactSet k) = Set.univ` holds automatically for every `D`) with
     `μ = (1/4) δ₀ + (3/4) δ₁` and `υ = (1/2) δ₀ + (1/2) δ₁`, for every `D : TaggedPartitionSeq μ`
     and every `m : ℕ`, the paper's uncorrected tail bound `K / Real.log 2` strictly undercuts
     `∫ x in {x | (2 : ℝ) ≤ S m x}, S m x ∂μ` at `M = 2 > 1`.
   - `neg_exp_neg_one_le_mul_log` & `setIntegral_ge_le_of_mul_log`: Lower bound
     `-exp (-1) ≤ x log x` for `0 ≤ x` and the repaired tail bound
     `∫ x in {x | M ≤ S x}, S x ∂μ ≤ ((∫ x, S x * Real.log (S x) ∂μ) + Real.exp (-1)) / Real.log M`
     for `M > 1`.

## Main declarations

- `Papers.arxiv_2112_04280.erratum_supinf_gaussianReal`
- `Papers.arxiv_2112_04280.erratum_supinf_ge_sanovRate_scale_two`
- `Papers.arxiv_2112_04280.erratum_eq_bound_I_scale_two`
- `Papers.arxiv_2112_04280.three_div_le_inv_sqrt_iff`
- `Papers.arxiv_2112_04280.neg_exp_neg_one_le_mul_log`
- `Papers.arxiv_2112_04280.setIntegral_ge_le_of_mul_log`
- `Papers.arxiv_2112_04280.erratum_martingale_tail_bound_real`
- `Papers.arxiv_2112_04280.erratum_martingale_tail_bound_fullSupport`

## Source correspondence

- `Sanov.tex` (compiled text before `\end{document}`):
  - Lemma 4.3 (lines 247–251) and Eq. (6.1) (lines 515–516):
    `Papers.arxiv_2112_04280.erratum_supinf_gaussianReal`,
    `Papers.arxiv_2112_04280.erratum_supinf_ge_sanovRate_scale_two`.
  - Eq. (4.16) (lines 363–366) and line 376:
    `Papers.arxiv_2112_04280.erratum_eq_bound_I_scale_two`,
    `Papers.arxiv_2112_04280.three_div_le_inv_sqrt_iff`.
  - Proof of Lemma 5.2 (line 468):
    `Papers.arxiv_2112_04280.erratum_martingale_tail_bound_real`,
    `Papers.arxiv_2112_04280.erratum_martingale_tail_bound_fullSupport`,
    `Papers.arxiv_2112_04280.neg_exp_neg_one_le_mul_log`,
    `Papers.arxiv_2112_04280.setIntegral_ge_le_of_mul_log`.

## Formalization Notes

All three compiled-source discrepancies are documented and proved in this module.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2112_04280

open Filter Topology MeasureTheory ProbabilityTheory InformationTheory Set Metric Function
  TauCeti.Probability
open scoped ENNReal NNReal

/-! ### Shared discrete probability measures and bounded-Lipschitz separation helpers -/

section Helpers

private lemma one_div_sqrt_nat_succ_le_one (m : ℕ) :
    1 / Real.sqrt (m + 1 : ℝ) ≤ 1 := by
  have hm : (1 : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast Nat.succ_pos m
  have hsqrt : 1 ≤ Real.sqrt (m + 1 : ℝ) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hm
  exact div_le_one_of_le₀ hsqrt (by positivity)

private noncomputable def twoPointProb {M : Type*} [MeasurableSpace M]
    (p q : ℝ≥0) (hpq : p + q = 1) (x y : M) : ProbabilityMeasure M :=
  ⟨(p : ℝ≥0∞) • Measure.dirac x + (q : ℝ≥0∞) • Measure.dirac y, ⟨by
    simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.coe_add, hpq, ENNReal.coe_one]⟩⟩

private lemma twoPointProb_toMeasure {M : Type*} [MeasurableSpace M]
    (p q : ℝ≥0) (hpq : p + q = 1) (x y : M) :
    (twoPointProb p q hpq x y : Measure M) =
      (p : ℝ≥0∞) • Measure.dirac x + (q : ℝ≥0∞) • Measure.dirac y := rfl

private lemma twoPointProb_singleton_left {M : Type*} [MeasurableSpace M]
    [MeasurableSingletonClass M] (p q : ℝ≥0) (hpq : p + q = 1) {x y : M} (hxy : x ≠ y) :
    (twoPointProb p q hpq x y : Measure M) {x} = (p : ℝ≥0∞) := by
  rw [twoPointProb_toMeasure, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton _),
    Measure.dirac_apply' _ (measurableSet_singleton _),
    Set.indicator_of_mem (Set.mem_singleton _),
    Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hxy.symm),
    Pi.one_apply, mul_one, mul_zero, add_zero]

private lemma twoPointProb_singleton_right {M : Type*} [MeasurableSpace M]
    [MeasurableSingletonClass M] (p q : ℝ≥0) (hpq : p + q = 1) {x y : M} (hxy : x ≠ y) :
    (twoPointProb p q hpq x y : Measure M) {y} = (q : ℝ≥0∞) := by
  rw [twoPointProb_toMeasure, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton _),
    Measure.dirac_apply' _ (measurableSet_singleton _),
    Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hxy),
    Set.indicator_of_mem (Set.mem_singleton _),
    Pi.one_apply, mul_zero, zero_add, mul_one]

private lemma integral_twoPointProb {M : Type*} [MeasurableSpace M]
    (p q : ℝ≥0) (hpq : p + q = 1) (x y : M) {f : M → ℝ} (hf : StronglyMeasurable f)
    (hf_bdd : ∃ C, ∀ z, |f z| ≤ C) :
    ∫ z, f z ∂(twoPointProb p q hpq x y : Measure M) = (p : ℝ) * f x + (q : ℝ) * f y := by
  obtain ⟨C, hC⟩ := hf_bdd
  have hint : ∀ z : M, Integrable f (Measure.dirac z) := fun z ↦
    .of_bound hf.aestronglyMeasurable C (ae_of_all _ fun w ↦ by simpa [Real.norm_eq_abs] using hC w)
  rw [twoPointProb_toMeasure,
    integral_add_measure ((hint x).smul_measure ENNReal.coe_ne_top)
      ((hint y).smul_measure ENNReal.coe_ne_top),
    integral_smul_measure, integral_smul_measure,
    integral_dirac' f x hf, integral_dirac' f y hf]
  simp [ENNReal.coe_toReal]

private noncomputable def threePointProb {M : Type*} [MeasurableSpace M]
    (p q r : ℝ≥0) (hpqr : p + q + r = 1) (x y z : M) : ProbabilityMeasure M :=
  ⟨(p : ℝ≥0∞) • Measure.dirac x + (q : ℝ≥0∞) • Measure.dirac y +
    (r : ℝ≥0∞) • Measure.dirac z, ⟨by
      simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
      rw [← ENNReal.coe_add, ← ENNReal.coe_add, hpqr, ENNReal.coe_one]⟩⟩

private lemma threePointProb_toMeasure {M : Type*} [MeasurableSpace M]
    (p q r : ℝ≥0) (hpqr : p + q + r = 1) (x y z : M) :
    (threePointProb p q r hpqr x y z : Measure M) =
      (p : ℝ≥0∞) • Measure.dirac x + (q : ℝ≥0∞) • Measure.dirac y +
        (r : ℝ≥0∞) • Measure.dirac z := rfl

private lemma sanovRate_twoPointProb {M : Type*} [MeasurableSpace M] [MeasurableSingletonClass M]
    {p₁ q₁ p₂ q₂ : ℝ≥0} (hpq₁ : p₁ + q₁ = 1) (hpq₂ : p₂ + q₂ = 1)
    (hp₁ : p₁ ≠ 0) (hq₁ : q₁ ≠ 0) {x y : M} (hxy : x ≠ y) :
    sanovRate (twoPointProb p₁ q₁ hpq₁ x y) (twoPointProb p₂ q₂ hpq₂ x y) =
      ENNReal.ofReal
        ((p₂ : ℝ) * Real.log ((p₂ : ℝ) / (p₁ : ℝ)) +
          (q₂ : ℝ) * Real.log ((q₂ : ℝ) / (q₁ : ℝ))) := by
  let b₂ : ProbabilityMeasure Bool := twoPointProb p₂ q₂ hpq₂ true false
  let b₁ : ProbabilityMeasure Bool := twoPointProb p₁ q₁ hpq₁ true false
  let g : Bool → M := fun b ↦ if b then x else y
  have hg_inj : Function.Injective g := fun a b hab ↦ by
    cases a <;> cases b <;> first | rfl | exact False.elim (hxy (by simpa [g] using hab)) |
      exact False.elim (hxy.symm (by simpa [g] using hab))
  have hg_meas : Measurable g := measurable_of_countable g
  have hg_emb : MeasurableEmbedding g :=
    ⟨hg_inj, hg_meas, fun {s} _ ↦ (Set.toFinite (g '' s)).measurableSet⟩
  have hmap : ∀ p q hpq, (twoPointProb p q hpq true false).map g = twoPointProb p q hpq x y :=
    fun p q hpq ↦ ProbabilityMeasure.toMeasure_injective <| by
      rw [ProbabilityMeasure.toMeasure_map, twoPointProb_toMeasure, twoPointProb_toMeasure,
        Measure.map_add _ _ hg_meas,
        Measure.map_smul _ hg_meas.aemeasurable, Measure.map_smul _ hg_meas.aemeasurable,
        Measure.map_dirac' hg_meas true, Measure.map_dirac' hg_meas false]
      rfl
  rw [← hmap p₁ q₁ hpq₁, ← hmap p₂ q₂ hpq₂, sanovRate_def,
    ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    klDiv_map_eq_klDiv_trim_comap (b₂ : Measure Bool) (b₁ : Measure Bool) hg_meas]
  have hcomap : (inferInstance : MeasurableSpace M).comap g =
      (inferInstance : MeasurableSpace Bool) := by
    refine le_antisymm hg_meas.comap_le fun s hs ↦
      ⟨g '' s, hg_emb.measurableSet_image' hs, hg_inj.preimage_image s⟩
  have heq : ∀ {m₁ m₂ : MeasurableSpace Bool} (h : m₁ = m₂)
      (hm₁ : m₁ ≤ (inferInstance : MeasurableSpace Bool))
      (hm₂ : m₂ ≤ (inferInstance : MeasurableSpace Bool))
      (ν μ : Measure Bool), klDiv (ν.trim hm₁) (μ.trim hm₁) = klDiv (ν.trim hm₂) (μ.trim hm₂) :=
    fun h _ _ _ _ ↦ by subst h; rfl
  rw [heq hcomap hg_meas.comap_le le_rfl _ _, trim_eq_self, trim_eq_self]
  have hsupp : ∀ b : Bool, (b₁ : Measure Bool) {b} ≠ 0 := fun b ↦ by
    cases b <;> simp [b₁, twoPointProb_toMeasure, hp₁, hq₁]
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hsupp, probReal_univ, probReal_univ,
    add_sub_cancel_right, Fintype.sum_bool]
  congr 1
  simp [b₁, b₂, Measure.real, twoPointProb_toMeasure, ENNReal.coe_toReal]

private lemma sanovRate_threePointProb_twoPointProb {M : Type*} [MeasurableSpace M]
    [MeasurableSingletonClass M] {p₁ q₁ r₁ p₂ q₂ : ℝ≥0}
    (hpqr₁ : p₁ + q₁ + r₁ = 1) (hpq₂ : p₂ + q₂ = 1)
    (hp₁ : p₁ ≠ 0) (hq₁ : q₁ ≠ 0) (hr₁ : r₁ ≠ 0)
    {x y z : M} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    sanovRate (threePointProb p₁ q₁ r₁ hpqr₁ x y z) (twoPointProb p₂ q₂ hpq₂ x y) =
      ENNReal.ofReal
        ((p₂ : ℝ) * Real.log ((p₂ : ℝ) / (p₁ : ℝ)) +
          (q₂ : ℝ) * Real.log ((q₂ : ℝ) / (q₁ : ℝ))) := by
  let μ₃ : ProbabilityMeasure (Fin 3) := threePointProb p₁ q₁ r₁ hpqr₁ 0 1 2
  let υ₃ : ProbabilityMeasure (Fin 3) := twoPointProb p₂ q₂ hpq₂ 0 1
  let g : Fin 3 → M := ![x, y, z]
  have hg_inj : Function.Injective g := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first
      | rfl
      | exact False.elim (hxy (by simpa [g] using hab))
      | exact False.elim (hxz (by simpa [g] using hab))
      | exact False.elim (hxy.symm (by simpa [g] using hab))
      | exact False.elim (hyz (by simpa [g] using hab))
      | exact False.elim (hxz.symm (by simpa [g] using hab))
      | exact False.elim (hyz.symm (by simpa [g] using hab))
  have hg_meas : Measurable g := measurable_of_countable g
  have hg_emb : MeasurableEmbedding g :=
    ⟨hg_inj, hg_meas, fun {s} _ ↦ (Set.toFinite (g '' s)).measurableSet⟩
  have hmap_μ : μ₃.map g = threePointProb p₁ q₁ r₁ hpqr₁ x y z :=
    ProbabilityMeasure.toMeasure_injective <| by
      rw [ProbabilityMeasure.toMeasure_map, threePointProb_toMeasure, threePointProb_toMeasure,
        Measure.map_add _ _ hg_meas, Measure.map_add _ _ hg_meas,
        Measure.map_smul _ hg_meas.aemeasurable, Measure.map_smul _ hg_meas.aemeasurable,
        Measure.map_smul _ hg_meas.aemeasurable,
        Measure.map_dirac' hg_meas 0, Measure.map_dirac' hg_meas 1, Measure.map_dirac' hg_meas 2]
      rfl
  have hmap_υ : υ₃.map g = twoPointProb p₂ q₂ hpq₂ x y :=
    ProbabilityMeasure.toMeasure_injective <| by
      rw [ProbabilityMeasure.toMeasure_map, twoPointProb_toMeasure, twoPointProb_toMeasure,
        Measure.map_add _ _ hg_meas,
        Measure.map_smul _ hg_meas.aemeasurable, Measure.map_smul _ hg_meas.aemeasurable,
        Measure.map_dirac' hg_meas 0, Measure.map_dirac' hg_meas 1]
      rfl
  rw [← hmap_μ, ← hmap_υ, sanovRate_def,
    ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    klDiv_map_eq_klDiv_trim_comap (υ₃ : Measure (Fin 3)) (μ₃ : Measure (Fin 3)) hg_meas]
  have hcomap : (inferInstance : MeasurableSpace M).comap g =
      (inferInstance : MeasurableSpace (Fin 3)) := by
    refine le_antisymm hg_meas.comap_le fun s hs ↦
      ⟨g '' s, hg_emb.measurableSet_image' hs, hg_inj.preimage_image s⟩
  have heq : ∀ {m₁ m₂ : MeasurableSpace (Fin 3)} (h : m₁ = m₂)
      (hm₁ : m₁ ≤ (inferInstance : MeasurableSpace (Fin 3)))
      (hm₂ : m₂ ≤ (inferInstance : MeasurableSpace (Fin 3)))
      (ν μ : Measure (Fin 3)),
      klDiv (ν.trim hm₁) (μ.trim hm₁) = klDiv (ν.trim hm₂) (μ.trim hm₂) :=
    fun h _ _ _ _ ↦ by subst h; rfl
  rw [heq hcomap hg_meas.comap_le le_rfl _ _, trim_eq_self, trim_eq_self]
  have hsupp : ∀ i : Fin 3, (μ₃ : Measure (Fin 3)) {i} ≠ 0 := fun i ↦ by
    fin_cases i <;> simp [μ₃, threePointProb_toMeasure, hp₁, hq₁, hr₁]
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hsupp, probReal_univ, probReal_univ,
    add_sub_cancel_right, Fin.sum_univ_three]
  congr 1
  simp [μ₃, υ₃, Measure.real, threePointProb_toMeasure, twoPointProb_toMeasure,
    ENNReal.coe_toReal]

private lemma boundedLipDist_lower_of_test {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    {μ ν : ProbabilityMeasure M} {f : M → ℝ}
    (hf_lip : LipschitzWith 1 f) (hf_bdd : ∀ x, |f x| ≤ 1) {r : ℝ}
    (hr : r ≤ |∫ x, f x ∂(μ : Measure M) - ∫ x, f x ∂(ν : Measure M)|) :
    r ≤ boundedLipDist (μ : Measure M) (ν : Measure M) :=
  hr.trans (abs_integral_sub_le_boundedLipDist
    (Metric.mem_lipschitzUnitSet_iff_lipschitzWith_one.mpr
      ⟨hf_lip, fun x ↦ by simpa using hf_bdd x⟩))

private lemma lipschitzWith_one_clamp_sub (c : ℝ) :
    LipschitzWith 1 (fun x : ℝ ↦ max (-1 : ℝ) (min 1 (x - c))) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
  have hmin : |min 1 (x - c) - min 1 (y - c)| ≤ |(x - c) - (y - c)| := by
    have := abs_min_sub_min_le_max (1 : ℝ) (x - c) 1 (y - c)
    simpa [abs_nonneg] using this
  have hmax : |max (-1 : ℝ) (min 1 (x - c)) - max (-1 : ℝ) (min 1 (y - c))| ≤
      |min 1 (x - c) - min 1 (y - c)| := by
    have := abs_max_sub_max_le_max (-1 : ℝ) (min 1 (x - c)) (-1 : ℝ) (min 1 (y - c))
    simpa [abs_nonneg] using this
  exact hmax.trans (hmin.trans_eq (by ring_nf))

private lemma abs_max_neg_one_min_one_le (u : ℝ) : |max (-1 : ℝ) (min 1 u)| ≤ 1 :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

end Helpers

/-! ### 1. Erratum 1: Failure of `\label{lemma:supinf}` and `\eqref{eq:sanov:defIstar}` -/

section ErratumSupInf

private lemma gaussianReal_Icc_pos (a : ℝ) :
    0 < gaussianReal 0 1 (Set.Icc a (a + 1)) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, withDensity_apply _ measurableSet_Icc]
  refine (setLIntegral_pos_iff (measurable_gaussianPDF 0 1)).2 ?_
  have hsub : Set.Ioo a (a + 1) ⊆ {x | gaussianPDF 0 1 x ≠ 0} ∩ Set.Icc a (a + 1) :=
    fun x hx ↦ ⟨(gaussianPDF_pos 0 one_ne_zero x).ne', hx.1.le, hx.2.le⟩
  exact (isOpen_Ioo.measure_pos volume ⟨a + 1 / 2, by linarith, by linarith⟩).trans_le
    (measure_mono hsub)

/-- For the standard Gaussian measure `μ₀` on `ℝ`, every `D : TaggedPartitionSeq μ₀` automatically
satisfies `closure (⋃ m, D.compactSet m) = Set.univ`, yet for every `m₀ : ℕ` there exists
`υ : ProbabilityMeasure ℝ` with finite Sanov rate `sanovRate μ₀ υ ≠ ⊤` whose closed-ball infimum
at `m₀` (and hence supremum from `m₀`) collapses to `⊤ ≠ sanovRate μ₀ υ`. -/
theorem erratum_supinf_gaussianReal
    (D : TaggedPartitionSeq (gaussianReal 0 1).toProbabilityMeasure) (m₀ : ℕ) :
    let μ₀ : ProbabilityMeasure ℝ := (gaussianReal 0 1).toProbabilityMeasure
    closure (⋃ m : ℕ, D.compactSet m) = Set.univ ∧
      ∃ υ : ProbabilityMeasure ℝ, sanovRate μ₀ υ ≠ ⊤ ∧
        (⨅ σ ∈ boundedLipClosedBall υ (1 / Real.sqrt (m₀ + 1 : ℝ)),
          sanovRate (D.discMeasure m₀ μ₀) σ) = ⊤ ∧
        (⨆ (m : ℕ) (_ : m₀ ≤ m),
          ⨅ σ ∈ boundedLipClosedBall υ (1 / Real.sqrt (m + 1 : ℝ)),
            sanovRate (D.discMeasure m μ₀) σ) = ⊤ ∧
        (⨆ (m : ℕ) (_ : m₀ ≤ m),
          ⨅ σ ∈ boundedLipClosedBall υ (1 / Real.sqrt (m + 1 : ℝ)),
            sanovRate (D.discMeasure m μ₀) σ) ≠ sanovRate μ₀ υ := by
  intro μ₀
  have hclosure : closure (⋃ m : ℕ, D.compactSet m) = Set.univ := by
    obtain ⟨hF_closed, hF_compl, _, _, _⟩ :=
      closed_support_reduction μ₀ D.measure_compl_compactSet_le
    by_contra hne
    have hne_compl : (closure (⋃ m : ℕ, D.compactSet m))ᶜ.Nonempty := by
      rw [Set.nonempty_compl]
      exact hne
    obtain ⟨a, ha⟩ := hne_compl
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hF_closed.isOpen_compl a ha
    have hpos_ball : 0 < (μ₀ : Measure ℝ) (Metric.ball a r) := by
      change 0 < gaussianReal 0 1 (Metric.ball a r)
      rw [gaussianReal_of_var_ne_zero _ one_ne_zero, withDensity_apply _ measurableSet_ball]
      refine (setLIntegral_pos_iff (measurable_gaussianPDF 0 1)).2 ?_
      have hsub : Metric.ball a r ⊆ {x | gaussianPDF 0 1 x ≠ 0} ∩ Metric.ball a r :=
        fun x hx ↦ ⟨(gaussianPDF_pos 0 one_ne_zero x).ne', hx⟩
      exact (Metric.isOpen_ball.measure_pos volume ⟨a, Metric.mem_ball_self hr_pos⟩).trans_le
        (measure_mono hsub)
    exact ((measure_mono hr_sub).trans_eq hF_compl |> hpos_ball.trans_le).false
  let S_tag : Finset ℝ := Finset.univ.image (D.tag m₀)
  have hS_ne : S_tag.Nonempty := ⟨D.tag m₀ 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  let x₀ : ℝ := S_tag.sup' hS_ne id + 3
  let I : Set ℝ := Set.Icc x₀ (x₀ + 1)
  have hI_pos : 0 < (μ₀ : Measure ℝ) I := gaussianReal_Icc_pos x₀
  have hI_ne0 : (μ₀ : Measure ℝ) I ≠ 0 := hI_pos.ne'
  have hυ_prob : IsProbabilityMeasure ((μ₀ : Measure ℝ)[|I]) := cond_isProbabilityMeasure hI_ne0
  let υ : ProbabilityMeasure ℝ := ((μ₀ : Measure ℝ)[|I]).toProbabilityMeasure
  have hυ_fin : sanovRate μ₀ υ ≠ ⊤ := by
    rw [sanovRate_def]
    exact klDiv_cond_ne_top measurableSet_Icc hI_ne0 (by simp)
  let f : ℝ → ℝ := fun x ↦ max (-1 : ℝ) (min 1 (x - (x₀ - 1)))
  have hf_lip : LipschitzWith 1 f := lipschitzWith_one_clamp_sub (x₀ - 1)
  have hf_bdd : ∀ x, |f x| ≤ 1 := fun x ↦ abs_max_neg_one_min_one_le _
  have hυ_int : ∫ x, f x ∂(υ : Measure ℝ) = 1 := by
    have hae : f =ᵐ[(υ : Measure ℝ)] fun _ ↦ (1 : ℝ) := by
      filter_upwards [ae_cond_mem (μ := (μ₀ : Measure ℝ)) measurableSet_Icc] with x hx
      have hge : 1 ≤ x - (x₀ - 1) := by linarith [hx.1]
      simp [f, min_eq_left hge]
    rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, mul_one]
  have hinf_top : (⨅ σ ∈ boundedLipClosedBall υ (1 / Real.sqrt (m₀ + 1 : ℝ)),
      sanovRate (D.discMeasure m₀ μ₀) σ) = ⊤ := by
    refine le_antisymm le_top (le_iInf fun σ ↦ le_iInf fun hσ ↦ ?_)
    by_contra hne
    have hcompl0 : (σ : Measure ℝ) (Set.range (D.tag m₀))ᶜ = 0 := by
      by_contra hc
      exact hne (sanovRate_discMeasure_eq_top_of_compl_ne_zero D m₀ hc).ge
    have hσ_ae : f =ᵐ[(σ : Measure ℝ)] fun _ ↦ (-1 : ℝ) := by
      have hae_range : ∀ᵐ x ∂(σ : Measure ℝ), x ∈ Set.range (D.tag m₀) := by
        rw [ae_iff]
        exact hcompl0
      filter_upwards [hae_range] with x hx
      obtain ⟨i, rfl⟩ := hx
      have hle_sup : D.tag m₀ i ≤ S_tag.sup' hS_ne id :=
        Finset.le_sup' id (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      have hle_neg1 : D.tag m₀ i - (x₀ - 1) ≤ -1 := by dsimp only [x₀]; linarith
      have hmin : min 1 (D.tag m₀ i - (x₀ - 1)) = D.tag m₀ i - (x₀ - 1) :=
        min_eq_right (by linarith)
      simp only [f, hmin]
      exact max_eq_left hle_neg1
    have hσ_int : ∫ x, f x ∂(σ : Measure ℝ) = -1 := by
      rw [integral_congr_ae hσ_ae, integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hbl_ge : (2 : ℝ) ≤ boundedLipDist (σ : Measure ℝ) (υ : Measure ℝ) :=
      boundedLipDist_lower_of_test hf_lip hf_bdd (by rw [hσ_int, hυ_int]; norm_num)
    have hbl_le : boundedLipDist (σ : Measure ℝ) (υ : Measure ℝ) ≤
        1 / Real.sqrt (m₀ + 1 : ℝ) := (mem_boundedLipClosedBall_iff).mp hσ
    linarith [one_div_sqrt_nat_succ_le_one m₀]
  have hsup_top : (⨆ (m : ℕ) (_ : m₀ ≤ m),
      ⨅ σ ∈ boundedLipClosedBall υ (1 / Real.sqrt (m + 1 : ℝ)),
        sanovRate (D.discMeasure m μ₀) σ) = ⊤ :=
    le_antisymm le_top (le_iSup₂_of_le m₀ le_rfl hinf_top.ge)
  exact ⟨hclosure, υ, hυ_fin, hinf_top, hsup_top, hsup_top.symm ▸ hυ_fin.symm⟩

private lemma one_div_300_le_exp_neg_sq_add_one_div (m : ℕ) (hm : m ≤ 1) :
    (1 / 300 : ℝ) ≤ Real.exp (-((m + 1 : ℝ) ^ 2 + 1)) / (m + 1 : ℝ) := by
  have hexp5 : Real.exp 5 < 150 := by
    have h1 : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
    have hpow : Real.exp 1 ^ 5 < (2.72 : ℝ) ^ 5 :=
      pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
    have h5 : Real.exp 5 = Real.exp 1 ^ 5 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h5]
    exact hpow.trans (by norm_num)
  have hbase : (1 / 300 : ℝ) ≤ Real.exp (-5) / 2 := by
    calc (1 / 300 : ℝ)
        ≤ (2 * 150)⁻¹ := by norm_num
      _ ≤ (2 * Real.exp 5)⁻¹ :=
          inv_anti₀ (mul_pos two_pos (Real.exp_pos 5)) (by linarith)
      _ = Real.exp (-5) / 2 := by rw [Real.exp_neg]; ring
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
  · refine hbase.trans ?_
    push_cast
    norm_num only
    have h52 : Real.exp (-5) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by norm_num)
    linarith [Real.exp_pos (-5)]
  · refine hbase.trans_eq ?_
    push_cast
    norm_num

private lemma polishSpace_threePoint : PolishSpace ({0, 2, 4} : Set ℝ) :=
  (((Set.finite_singleton (4 : ℝ)).insert 2).insert 0).isClosed.polishSpace

private lemma threePoint_erratum_witness :
    ∃ (μ υ : ProbabilityMeasure ({0, 2, 4} : Set ℝ)) (D : TaggedPartitionSeq μ),
      (∀ x : ({0, 2, 4} : Set ℝ), 0 < (μ : Measure ({0, 2, 4} : Set ℝ)) {x}) ∧
      closure (⋃ m : ℕ, D.compactSet m) = Set.univ ∧
      sanovRate μ υ ≠ ⊤ ∧ (sanovRate μ υ).toReal < 2 ∧
      (⨅ σ ∈ boundedLipClosedBall υ (1 / Real.sqrt (1 + 1 : ℝ)),
        sanovRate (D.discMeasure 1 μ) σ) = ⊤ := by
  let M : Type := ({0, 2, 4} : Set ℝ)
  have hM_fin : ({0, 2, 4} : Set ℝ).Finite :=
    ((Set.finite_singleton (4 : ℝ)).insert 2).insert 0
  have hFinM : Finite M := hM_fin.to_subtype
  let x₀ : M := ⟨0, by simp⟩
  let x₂ : M := ⟨2, by simp⟩
  let x₄ : M := ⟨4, by simp⟩
  have hx02 : x₀ ≠ x₂ := fun h ↦ by have := congrArg Subtype.val h; norm_num at this
  have hx04 : x₀ ≠ x₄ := fun h ↦ by have := congrArg Subtype.val h; norm_num at this
  have hx24 : x₂ ≠ x₄ := fun h ↦ by have := congrArg Subtype.val h; norm_num at this
  have hall : ∀ x : M, x = x₀ ∨ x = x₂ ∨ x = x₄ := fun x ↦ by
    rcases x with ⟨r, hr⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have hμ_sum : (299 / 300 : ℝ≥0) + 1 / 320 + 1 / 4800 = 1 := by ext; norm_num
  have hυ_sum : (5 / 8 : ℝ≥0) + 3 / 8 = 1 := by ext; norm_num
  let μ : ProbabilityMeasure M :=
    threePointProb (299 / 300) (1 / 320) (1 / 4800) hμ_sum x₀ x₂ x₄
  let υ : ProbabilityMeasure M := twoPointProb (5 / 8) (3 / 8) hυ_sum x₀ x₂
  have hμ_supp : ∀ x : M, 0 < (μ : Measure M) {x} := fun x ↦ by
    rcases hall x with rfl | rfl | rfl
    · simp [μ, threePointProb_toMeasure, hx02, hx04]
    · simp [μ, threePointProb_toMeasure, hx02.symm, hx24]
    · simp [μ, threePointProb_toMeasure, hx04.symm, hx24.symm]
  let compactSet : ℕ → Set M := fun m ↦ if m ≤ 1 then {x₀} else Set.univ
  let ellSucc : ℕ → ℕ := fun m ↦ if m ≤ 1 then 1 else 2
  let tildeEll : ℕ → ℕ := fun m ↦ if m ≤ 1 then 1 else 3
  let cell : (m : ℕ) → Fin (ellSucc m + 1) → Set M := fun m i ↦
    if m ≤ 1 then (if i.1 = 0 then {x₀} else {x₂, x₄})
    else (if i.1 = 0 then {x₀} else if i.1 = 1 then {x₂} else {x₄})
  let tag : (m : ℕ) → Fin (ellSucc m + 1) → M := fun m i ↦
    if m ≤ 1 then (if i.1 = 0 then x₀ else x₄)
    else (if i.1 = 0 then x₀ else if i.1 = 1 then x₂ else x₄)
  have hcomp : ∀ m, IsCompact (compactSet m) := fun m ↦ (Set.toFinite _).isCompact
  have hmeas_compl : ∀ m, (μ : Measure M) (compactSet m)ᶜ ≤
      ENNReal.ofReal (Real.exp (-((m + 1 : ℝ) ^ 2 + 1)) / (m + 1 : ℝ)) := fun m ↦ by
    by_cases hm : m ≤ 1
    · have hK : compactSet m = {x₀} := ite_eq_left hm
      rw [hK]
      have h0 : x₀ ∉ ({x₀} : Set M)ᶜ := by simp
      have h2 : x₂ ∈ ({x₀} : Set M)ᶜ := by simp [hx02.symm]
      have h4 : x₄ ∈ ({x₀} : Set M)ᶜ := by simp [hx04.symm]
      have hc : (μ : Measure M) ({x₀}ᶜ) = ENNReal.ofReal (1 / 300 : ℝ) := by
        rw [threePointProb_toMeasure, add_apply, add_apply, smul_apply, smul_apply, smul_apply,
          smul_eq_mul, smul_eq_mul, smul_eq_mul,
          Measure.dirac_apply' _ (measurableSet_singleton x₀).compl,
          Measure.dirac_apply' _ (measurableSet_singleton x₀).compl,
          Measure.dirac_apply' _ (measurableSet_singleton x₀).compl,
          Set.indicator_of_notMem h0, Set.indicator_of_mem h2, Set.indicator_of_mem h4,
          Pi.one_apply, Pi.one_apply, mul_zero, zero_add, mul_one, mul_one, ← ENNReal.coe_add]
        norm_num [ENNReal.ofReal_div_of_pos]
      rw [hc]
      exact ENNReal.ofReal_le_ofReal (one_div_300_le_exp_neg_sq_add_one_div m hm)
    · have hK : compactSet m = Set.univ := ite_eq_right hm
      simp [hK]
  have hcell_meas : ∀ m i, MeasurableSet (cell m i) := fun m i ↦ (Set.toFinite _).measurableSet
  have hcell_disj : ∀ m, Pairwise (Disjoint on cell m) := fun m i j hij ↦ by
    have hval : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
    by_cases hm : m ≤ 1
    · have hi : i.1 = 0 ∨ i.1 = 1 := by
        have := i.isLt
        simp only [ellSucc, ite_eq_left hm] at this
        omega
      have hj : j.1 = 0 ∨ j.1 = 1 := by
        have := j.isLt
        simp only [ellSucc, ite_eq_left hm] at this
        omega
      dsimp only [Function.onFun, cell]
      simp_rw [ite_eq_left hm]
      rcases hi with hi0 | hi1 <;> rcases hj with hj0 | hj1
      · exact (hval (hi0.trans hj0.symm)).elim
      · rw [ite_eq_left hi0, ite_eq_right (by omega : j.1 ≠ 0)]
        exact Set.disjoint_left.mpr fun _ h₁ h₂ ↦ by
          rcases h₁ with rfl
          rcases h₂ with h | h
          · exact hx02 h
          · exact hx04 h
      · rw [ite_eq_right (by omega : i.1 ≠ 0), ite_eq_left hj0]
        exact Set.disjoint_right.mpr fun _ h₁ h₂ ↦ by
          rcases h₁ with rfl
          rcases h₂ with h | h
          · exact hx02 h
          · exact hx04 h
      · exact (hval (hi1.trans hj1.symm)).elim
    · have hi : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 := by
        have := i.isLt
        simp only [ellSucc, ite_eq_right hm] at this
        omega
      have hj : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 := by
        have := j.isLt
        simp only [ellSucc, ite_eq_right hm] at this
        omega
      dsimp only [Function.onFun, cell]
      simp_rw [ite_eq_right hm]
      rcases hi with hi0 | hi1 | hi2 <;> rcases hj with hj0 | hj1 | hj2
      · exact (hval (hi0.trans hj0.symm)).elim
      · rw [ite_eq_left hi0, ite_eq_right (by omega : j.1 ≠ 0), ite_eq_left hj1]
        exact Set.disjoint_singleton_left.mpr hx02
      · rw [ite_eq_left hi0, ite_eq_right (by omega : j.1 ≠ 0),
          ite_eq_right (by omega : j.1 ≠ 1)]
        exact Set.disjoint_singleton_left.mpr hx04
      · rw [ite_eq_right (by omega : i.1 ≠ 0), ite_eq_left hi1, ite_eq_left hj0]
        exact Set.disjoint_singleton_left.mpr hx02.symm
      · exact (hval (hi1.trans hj1.symm)).elim
      · rw [ite_eq_right (by omega : i.1 ≠ 0), ite_eq_left hi1,
          ite_eq_right (by omega : j.1 ≠ 0), ite_eq_right (by omega : j.1 ≠ 1)]
        exact Set.disjoint_singleton_left.mpr hx24
      · rw [ite_eq_right (by omega : i.1 ≠ 0), ite_eq_right (by omega : i.1 ≠ 1),
          ite_eq_left hj0]
        exact Set.disjoint_singleton_left.mpr hx04.symm
      · rw [ite_eq_right (by omega : i.1 ≠ 0), ite_eq_right (by omega : i.1 ≠ 1),
          ite_eq_right (by omega : j.1 ≠ 0), ite_eq_left hj1]
        exact Set.disjoint_singleton_left.mpr hx24.symm
      · exact (hval (hi2.trans hj2.symm)).elim
  have hcell_union : ∀ m, (⋃ i, cell m i) = Set.univ := fun m ↦ by
    refine Set.eq_univ_iff_forall.mpr fun x ↦ Set.mem_iUnion.mpr ?_
    by_cases hm : m ≤ 1
    · have h0lt : 0 < ellSucc m + 1 := by simp [ellSucc, hm]
      have h1lt : 1 < ellSucc m + 1 := by simp [ellSucc, hm]
      rcases hall x with rfl | rfl | rfl
      · refine ⟨⟨0, h0lt⟩, ?_⟩
        dsimp only [cell]; rw [ite_eq_left hm, ite_eq_left rfl]; exact rfl
      · refine ⟨⟨1, h1lt⟩, ?_⟩
        dsimp only [cell]; rw [ite_eq_left hm, ite_eq_right (by norm_num)]; exact Or.inl rfl
      · refine ⟨⟨1, h1lt⟩, ?_⟩
        dsimp only [cell]; rw [ite_eq_left hm, ite_eq_right (by norm_num)]; exact Or.inr rfl
    · have h0lt : 0 < ellSucc m + 1 := by simp [ellSucc, hm]
      have h1lt : 1 < ellSucc m + 1 := by simp [ellSucc, hm]
      have h2lt : 2 < ellSucc m + 1 := by simp [ellSucc, hm]
      rcases hall x with rfl | rfl | rfl
      · refine ⟨⟨0, h0lt⟩, ?_⟩
        dsimp only [cell]; rw [ite_eq_right hm, ite_eq_left rfl]; exact rfl
      · refine ⟨⟨1, h1lt⟩, ?_⟩
        dsimp only [cell]; rw [ite_eq_right hm, ite_eq_right (by norm_num), ite_eq_left rfl]
        exact rfl
      · refine ⟨⟨2, h2lt⟩, ?_⟩
        dsimp only [cell]
        rw [ite_eq_right hm, ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
        exact rfl
  have hcell_ne : ∀ m i, (cell m i).Nonempty := fun m i ↦ by
    dsimp only [cell]
    split_ifs <;> first
      | exact ⟨x₀, rfl⟩
      | exact ⟨x₂, Or.inl rfl⟩
      | exact ⟨x₂, rfl⟩
      | exact ⟨x₄, rfl⟩
  have hsub_K : ∀ m (i : Fin (ellSucc m + 1)), i.1 < tildeEll m →
      cell m i ⊆ compactSet m := fun m i hi ↦ by
    by_cases hm : m ≤ 1
    · have hi0 : i.1 = 0 := by simp only [tildeEll, ite_eq_left hm] at hi; omega
      dsimp only [cell, compactSet]
      rw [ite_eq_left hm, ite_eq_left hm, ite_eq_left hi0]
    · dsimp only [compactSet]
      rw [ite_eq_right hm]
      exact Set.subset_univ _
  have hdiam : ∀ m (i : Fin (ellSucc m + 1)), i.1 < tildeEll m →
      Metric.diam (cell m i) < 1 / (m + 1 : ℝ) := fun m i hi ↦ by
    have hzero : Metric.diam (cell m i) ≤ 0 := by
      by_cases hm : m ≤ 1
      · have hi0 : i.1 = 0 := by simp only [tildeEll, ite_eq_left hm] at hi; omega
        dsimp only [cell]
        rw [ite_eq_left hm, ite_eq_left hi0, diam_singleton]
      · dsimp only [cell]
        rw [ite_eq_right hm]
        split_ifs <;> simp
    exact hzero.trans_lt (by positivity)
  have hbad_K : ∀ m, (⋃ (i : Fin (ellSucc m + 1)) (_ : tildeEll m ≤ i.1), cell m i) =
      (compactSet m)ᶜ := fun m ↦ by
    by_cases hm : m ≤ 1
    · have h1lt : 1 < ellSucc m + 1 := by simp [ellSucc, hm]
      refine Set.Subset.antisymm (Set.iUnion₂_subset fun i hi ↦ ?_) fun x hx ↦ ?_
      · have hi1 : i.1 = 1 := by
          have := i.isLt
          simp only [ellSucc, tildeEll, ite_eq_left hm] at hi this
          omega
        dsimp only [cell, compactSet]
        rw [ite_eq_left hm, ite_eq_left hm, ite_eq_right (by omega : i.1 ≠ 0)]
        rintro y (rfl | rfl)
        · exact hx02.symm
        · exact hx04.symm
      · rcases hall x with rfl | rfl | rfl
        · exact False.elim (hx (by dsimp only [compactSet]; rw [ite_eq_left hm]; exact rfl))
        · refine Set.mem_iUnion₂.mpr ⟨⟨1, h1lt⟩, by simp [tildeEll, hm], ?_⟩
          dsimp only [cell]; rw [ite_eq_left hm, ite_eq_right (by norm_num)]; exact Or.inl rfl
        · refine Set.mem_iUnion₂.mpr ⟨⟨1, h1lt⟩, by simp [tildeEll, hm], ?_⟩
          dsimp only [cell]; rw [ite_eq_left hm, ite_eq_right (by norm_num)]; exact Or.inr rfl
    · refine Set.Subset.antisymm (Set.iUnion₂_subset fun i hi ↦ ?_) fun x hx ↦ ?_
      · have := i.isLt
        simp only [ellSucc, tildeEll, ite_eq_right hm] at hi this
        omega
      · simp [compactSet, hm] at hx
  have href : ∀ m (j : Fin (ellSucc (m + 1) + 1)),
      ∃ i : Fin (ellSucc m + 1), cell (m + 1) j ⊆ cell m i := fun m j ↦ by
    rcases Nat.lt_trichotomy m 1 with hm0 | rfl | hm2
    · have hm : m = 0 := by omega
      subst hm
      exact ⟨⟨j.1, by simpa [ellSucc] using j.isLt⟩, by
        dsimp only [cell]
        rw [ite_eq_left (by omega : 0 ≤ 1), ite_eq_left (by omega : 0 + 1 ≤ 1)]⟩
    · have hj : j.1 < 3 := by simp [ellSucc]
      have h0lt : 0 < ellSucc 1 + 1 := by simp [ellSucc]
      have h1lt : 1 < ellSucc 1 + 1 := by simp [ellSucc]
      have h2_not : ¬ (1 + 1 ≤ 1) := by omega
      have h1_le : 1 ≤ 1 := le_rfl
      rcases (by omega : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2) with hj0 | hj1 | hj2
      · refine ⟨⟨0, h0lt⟩, ?_⟩
        dsimp only [cell]
        rw [ite_eq_right h2_not, ite_eq_left hj0, ite_eq_left h1_le, ite_eq_left rfl]
      · refine ⟨⟨1, h1lt⟩, ?_⟩
        dsimp only [cell]
        rw [ite_eq_right h2_not, ite_eq_right (by omega : j.1 ≠ 0), ite_eq_left hj1,
          ite_eq_left h1_le, ite_eq_right (by norm_num)]
        exact Set.singleton_subset_iff.mpr (Or.inl rfl)
      · refine ⟨⟨1, h1lt⟩, ?_⟩
        dsimp only [cell]
        rw [ite_eq_right h2_not, ite_eq_right (by omega : j.1 ≠ 0),
          ite_eq_right (by omega : j.1 ≠ 1), ite_eq_left h1_le, ite_eq_right (by norm_num)]
        exact Set.singleton_subset_iff.mpr (Or.inr rfl)
    · have hm_not : ¬ m ≤ 1 := by omega
      have hm1_not : ¬ m + 1 ≤ 1 := by omega
      exact ⟨⟨j.1, by simpa [ellSucc, hm_not, hm1_not] using j.isLt⟩, by
        dsimp only [cell]
        rw [ite_eq_right hm_not, ite_eq_right hm1_not]⟩
  have hsup : (⨆ m : ℕ, MeasurableSpace.generateFrom (Set.range (cell m))) =
      (inferInstance : MeasurableSpace M) := by
    refine le_antisymm (iSup_le fun m ↦ MeasurableSpace.generateFrom_le fun _ ⟨i, hi⟩ ↦
      hi ▸ hcell_meas m i) fun s _ ↦ ?_
    have h2 : ¬ (2 ≤ 1) := by norm_num
    have h0lt : 0 < ellSucc 2 + 1 := by simp [ellSucc]
    have h1lt : 1 < ellSucc 2 + 1 := by simp [ellSucc]
    have h2lt : 2 < ellSucc 2 + 1 := by simp [ellSucc]
    have hx_mem : ∀ x : M, {x} ∈ Set.range (cell 2) := fun x ↦ by
      rcases hall x with rfl | rfl | rfl
      · refine ⟨⟨0, h0lt⟩, ?_⟩
        dsimp only [cell]; rw [ite_eq_right h2, ite_eq_left rfl]
      · refine ⟨⟨1, h1lt⟩, ?_⟩
        dsimp only [cell]; rw [ite_eq_right h2, ite_eq_right (by norm_num), ite_eq_left rfl]
      · refine ⟨⟨2, h2lt⟩, ?_⟩
        dsimp only [cell]
        rw [ite_eq_right h2, ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
    have hrep : s = ⋃ x ∈ s, ({x} : Set M) := by ext y; simp
    have hmeas_s : MeasurableSet[MeasurableSpace.generateFrom (Set.range (cell 2))] s := by
      rw [hrep]
      exact @MeasurableSet.biUnion M M
        (MeasurableSpace.generateFrom (Set.range (cell 2))) _ (fun x ↦ x ∈ s)
        (Set.toFinite s).countable fun x _ ↦
          MeasurableSpace.measurableSet_generateFrom (hx_mem x)
    exact le_iSup (fun m ↦ MeasurableSpace.generateFrom (Set.range (cell m))) 2 s hmeas_s
  have htag_mem : ∀ m i, tag m i ∈ cell m i := fun m i ↦ by
    dsimp only [tag, cell]
    split_ifs <;> simp
  have htag_mono : ∀ m, Set.range (tag m) ⊆ Set.range (tag (m + 1)) := fun m _ ⟨i, hx⟩ ↦ by
    subst hx
    by_cases hm1 : m + 1 ≤ 1
    · have hm0 : m = 0 := by omega
      subst hm0
      refine ⟨⟨i.1, by simpa [ellSucc] using i.isLt⟩, ?_⟩
      dsimp only [tag]
      rw [ite_eq_left (by omega : 0 ≤ 1), ite_eq_left (by omega : 0 + 1 ≤ 1)]
    · have h0lt : 0 < ellSucc (m + 1) + 1 := by simp [ellSucc, hm1]
      have h1lt : 1 < ellSucc (m + 1) + 1 := by simp [ellSucc, hm1]
      have h2lt : 2 < ellSucc (m + 1) + 1 := by simp [ellSucc, hm1]
      rcases hall (tag m i) with h | h | h
      · refine ⟨⟨0, h0lt⟩, ?_⟩
        rw [h]; dsimp only [tag]; rw [ite_eq_right hm1, ite_eq_left rfl]
      · refine ⟨⟨1, h1lt⟩, ?_⟩
        rw [h]; dsimp only [tag]; rw [ite_eq_right hm1, ite_eq_right (by norm_num), ite_eq_left rfl]
      · refine ⟨⟨2, h2lt⟩, ?_⟩
        rw [h]; dsimp only [tag]
        rw [ite_eq_right hm1, ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
  let D : TaggedPartitionSeq μ :=
    { compactSet := compactSet
      isCompact_compactSet := hcomp
      measure_compl_compactSet_le := hmeas_compl
      ellSucc := ellSucc
      tildeEll := tildeEll
      tildeEll_le := fun m ↦ by dsimp only [tildeEll, ellSucc]; split_ifs <;> norm_num
      cell := cell
      measurableSet_cell := hcell_meas
      pairwise_disjoint_cell := hcell_disj
      iUnion_cell := hcell_union
      nonempty_cell := hcell_ne
      cell_subset_compactSet := hsub_K
      diam_cell_lt := hdiam
      iUnion_bad_cells := hbad_K
      refines := href
      iSup_sigma_eq := hsup
      tag := tag
      tag_mem := htag_mem
      range_tag_mono := htag_mono }
  have hD_closure : closure (⋃ m : ℕ, D.compactSet m) = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun _ ↦
      subset_closure (Set.mem_iUnion.mpr ⟨2, by simp [D, compactSet]⟩)
  have hD_range : Set.range (D.tag 1) = {x₀, x₄} := by
    ext x
    simp only [D, tag, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, rfl⟩
      by_cases hi : i.1 = 0
      · rw [ite_eq_left (by omega : (1 : ℕ) ≤ 1), ite_eq_left hi]; exact Or.inl rfl
      · rw [ite_eq_left (by omega : (1 : ℕ) ≤ 1), ite_eq_right hi]; exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨⟨0, by simp [ellSucc]⟩, rfl⟩
      · exact ⟨⟨1, by simp [ellSucc]⟩, rfl⟩
  have hrate_eq : sanovRate μ υ = ENNReal.ofReal
      ((5 / 8 : ℝ) * Real.log (375 / 598 : ℝ) + (3 / 8 : ℝ) * Real.log (120 : ℝ)) := by
    have h := sanovRate_threePointProb_twoPointProb hμ_sum hυ_sum
      (by norm_num) (by norm_num) (by norm_num) hx02 hx04 hx24
    convert h using 3 <;> norm_num
  have hrate_lt_two_real :
      (5 / 8 : ℝ) * Real.log (375 / 598 : ℝ) + (3 / 8 : ℝ) * Real.log (120 : ℝ) < 2 := by
    have hlog1 : Real.log (375 / 598 : ℝ) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
    have hlog2 : Real.log (120 : ℝ) ≤ 7 * Real.log 2 := by
      calc Real.log (120 : ℝ)
          ≤ Real.log ((2 : ℝ) ^ (7 : ℕ)) := Real.log_le_log (by norm_num) (by norm_num)
        _ = 7 * Real.log 2 := by rw [Real.log_pow]; norm_num
    have h21 : (21 / 8 : ℝ) * Real.log 2 < 2 := by linarith [Real.log_two_lt_d9]
    nlinarith
  have hrate_ne_top : sanovRate μ υ ≠ ⊤ := by
    rw [hrate_eq]
    exact ENNReal.ofReal_ne_top
  have hrate_toReal_lt : (sanovRate μ υ).toReal < 2 := by
    have hlt_enn : sanovRate μ υ < ENNReal.ofReal 2 := by
      rw [hrate_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hrate_lt_two_real
    exact (ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hlt_enn).trans_eq
      (ENNReal.toReal_ofReal (by norm_num))
  let f : M → ℝ := fun x ↦ max (-1 : ℝ) (min 1 (1 - |(x : ℝ) - 2|))
  have hf_lip : LipschitzWith 1 f := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
    have h1 : |(1 - |(x : ℝ) - 2|) - (1 - |(y : ℝ) - 2|)| ≤ |(x : ℝ) - (y : ℝ)| := by
      rw [show (1 - |(x : ℝ) - 2|) - (1 - |(y : ℝ) - 2|) = |(y : ℝ) - 2| - |(x : ℝ) - 2| by ring]
      exact (abs_abs_sub_abs_le_abs_sub ((y : ℝ) - 2) ((x : ℝ) - 2)).trans_eq
        (by rw [show (y : ℝ) - 2 - ((x : ℝ) - 2) = -((x : ℝ) - (y : ℝ)) by ring, abs_neg])
    have h2 : |min 1 (1 - |(x : ℝ) - 2|) - min 1 (1 - |(y : ℝ) - 2|)| ≤
        |(1 - |(x : ℝ) - 2|) - (1 - |(y : ℝ) - 2|)| := by
      have h := abs_min_sub_min_le_max (1 : ℝ) (1 - |(x : ℝ) - 2|) 1 (1 - |(y : ℝ) - 2|)
      simp only [sub_self, abs_zero] at h
      exact h.trans_eq (max_eq_right (abs_nonneg _))
    have h3 : |f x - f y| ≤ |min 1 (1 - |(x : ℝ) - 2|) - min 1 (1 - |(y : ℝ) - 2|)| := by
      have h := abs_max_sub_max_le_max (-1 : ℝ) (min 1 (1 - |(x : ℝ) - 2|))
        (-1 : ℝ) (min 1 (1 - |(y : ℝ) - 2|))
      simp only [sub_self, abs_zero] at h
      exact h.trans_eq (max_eq_right (abs_nonneg _))
    exact h3.trans (h2.trans h1)
  have hf_bdd : ∀ x : M, |f x| ≤ 1 := fun x ↦ abs_max_neg_one_min_one_le _
  have hf_meas : StronglyMeasurable f := hf_lip.continuous.stronglyMeasurable
  have hf0 : f x₀ = -1 := by norm_num [f, x₀]
  have hf2 : f x₂ = 1 := by norm_num [f, x₂]
  have hf4 : f x₄ = -1 := by norm_num [f, x₄]
  have hυ_int : ∫ x, f x ∂(υ : Measure M) = -1 / 4 := by
    rw [integral_twoPointProb (5 / 8) (3 / 8) hυ_sum x₀ x₂ hf_meas ⟨1, hf_bdd⟩, hf0, hf2]
    norm_num
  have hinf_top : (⨅ σ ∈ boundedLipClosedBall υ (1 / Real.sqrt (1 + 1 : ℝ)),
      sanovRate (D.discMeasure 1 μ) σ) = ⊤ := by
    refine le_antisymm le_top (le_iInf fun σ ↦ le_iInf fun hσ ↦ ?_)
    by_contra hne
    have hcompl0 : (σ : Measure M) (Set.range (D.tag 1))ᶜ = 0 := by
      by_contra hc
      exact hne (sanovRate_discMeasure_eq_top_of_compl_ne_zero D 1 hc).ge
    have hσ_ae : f =ᵐ[(σ : Measure M)] fun _ ↦ (-1 : ℝ) := by
      have hae_range : ∀ᵐ x ∂(σ : Measure M), x ∈ ({x₀, x₄} : Set M) := by
        rw [← hD_range, ae_iff]
        exact hcompl0
      filter_upwards [hae_range] with x hx
      rcases hx with rfl | rfl
      · exact hf0
      · exact hf4
    have hσ_int : ∫ x, f x ∂(σ : Measure M) = -1 := by
      rw [integral_congr_ae hσ_ae, integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hbl_ge : (3 / 4 : ℝ) ≤ boundedLipDist (σ : Measure M) (υ : Measure M) :=
      boundedLipDist_lower_of_test hf_lip hf_bdd (by rw [hσ_int, hυ_int]; norm_num)
    have hbl_le : boundedLipDist (σ : Measure M) (υ : Measure M) ≤
        1 / Real.sqrt (1 + 1 : ℝ) := (mem_boundedLipClosedBall_iff).mp hσ
    have hlt : 1 / Real.sqrt (1 + 1 : ℝ) < 3 / 4 := by
      have hsq : (1 / Real.sqrt (1 + 1 : ℝ)) ^ 2 < (3 / 4 : ℝ) ^ 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
    linarith
  exact ⟨μ, υ, D, hμ_supp, hD_closure, hrate_ne_top, hrate_toReal_lt, hinf_top⟩

/-- Even on the full-support Polish subspace `({0, 2, 4} : Set ℝ)` with
`closure (⋃ m, D.compactSet m) = Set.univ` and finite-rate condition
`(sanovRate μ υ).toReal ≤ (m₀ + 1 : ℝ)` at `m₀ = 1`, the `m₀`-ball infimum equals `⊤`, hence the
tail supremum from `m₀` equals `⊤ ≠ sanovRate μ υ`. -/
theorem erratum_supinf_ge_sanovRate_scale_two :
    let M : Type := ({0, 2, 4} : Set ℝ)
    PolishSpace M ∧
    ∃ (μ υ : ProbabilityMeasure M) (D : TaggedPartitionSeq μ),
      (∀ x : M, 0 < (μ : Measure M) {x}) ∧
      closure (⋃ m : ℕ, D.compactSet m) = Set.univ ∧
      let m₀ : ℕ := 1
      sanovRate μ υ ≠ ⊤ ∧ (sanovRate μ υ).toReal ≤ (m₀ + 1 : ℝ) ∧
        (⨅ σ ∈ boundedLipClosedBall υ (1 / Real.sqrt (m₀ + 1 : ℝ)),
          sanovRate (D.discMeasure m₀ μ) σ) = ⊤ ∧
        (⨆ (m : ℕ) (_ : m₀ ≤ m),
          ⨅ σ ∈ boundedLipClosedBall υ (1 / Real.sqrt (m + 1 : ℝ)),
            sanovRate (D.discMeasure m μ) σ) ≠ sanovRate μ υ := by
  obtain ⟨μ, υ, D, hsupp, hclosure, hfin, hlt, hinf_top⟩ := threePoint_erratum_witness
  have hinf_top' : (⨅ σ ∈ boundedLipClosedBall υ (1 / Real.sqrt (((1 : ℕ) : ℝ) + 1)),
      sanovRate (D.discMeasure 1 μ) σ) = ⊤ := by
    simpa only [Nat.cast_one] using hinf_top
  have hsup_top : (⨆ (m : ℕ) (_ : (1 : ℕ) ≤ m),
      ⨅ σ ∈ boundedLipClosedBall υ (1 / Real.sqrt (m + 1 : ℝ)),
        sanovRate (D.discMeasure m μ) σ) = ⊤ :=
    le_antisymm le_top (le_iSup₂_of_le 1 le_rfl hinf_top'.ge)
  exact ⟨polishSpace_threePoint, μ, υ, D, hsupp, hclosure, hfin, hlt.le.trans (by norm_num),
    hinf_top', hsup_top.symm ▸ hfin.symm⟩

end ErratumSupInf

/-! ### 2. Erratum 2: Failure of Eq. `\eqref{eq:bound_I}` at scale `m = 1` & sharp threshold -/

section ErratumBoundI

/-- On the full-support Polish Borel subspace `M := ({0, 2, 4} : Set ℝ)` with
`closure (⋃ m, D.compactSet m) = Set.univ` at scale `m = 1`, the empirical measures satisfy
`HasLDP` with rate `I := sanovRate μ` by `hasLDP_empiricalMeasure_polish`, yet the closed-ball
inequality `-(I υ) ≤ max (-(⨅ σ ∈ ...)) (-(m + 1))` fails even though `sanovRate μ υ ≠ ⊤` and
`(sanovRate μ υ).toReal ≤ 2`. -/
theorem erratum_eq_bound_I_scale_two :
    let M : Type := ({0, 2, 4} : Set ℝ)
    PolishSpace M ∧
    ∃ (μ υ : ProbabilityMeasure M) (D : TaggedPartitionSeq μ),
      (∀ x : M, 0 < (μ : Measure M) {x}) ∧
      closure (⋃ m : ℕ, D.compactSet m) = Set.univ ∧
      let I : ProbabilityMeasure M → ℝ≥0∞ := sanovRate μ
      HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
        (fun n ↦ (Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure M)).map
          empiricalMeasureOfFintype) I ∧
      sanovRate μ υ ≠ ⊤ ∧ (sanovRate μ υ).toReal ≤ (1 + 1 : ℝ) ∧
      ¬ (-((I υ : ℝ≥0∞) : EReal) ≤
        max
          (-((⨅ σ ∈ boundedLipClosedBall υ (1 / Real.sqrt (1 + 1 : ℝ)),
            sanovRate (D.discMeasure 1 μ) σ : ℝ≥0∞) : EReal))
          (-(((1 + 1 : ℕ) : ℝ≥0∞) : EReal))) := by
  obtain ⟨μ, υ, D, hsupp, hclosure, hfin, hlt, hinf_top⟩ := threePoint_erratum_witness
  let hPolish : PolishSpace ({0, 2, 4} : Set ℝ) := polishSpace_threePoint
  refine ⟨hPolish, μ, υ, D, hsupp, hclosure,
    @hasLDP_empiricalMeasure_polish ({0, 2, 4} : Set ℝ) _ hPolish _ inferInstance μ,
    hfin, hlt.le.trans (by norm_num), ?_⟩
  rw [hinf_top, EReal.coe_ennreal_top, EReal.neg_top, max_eq_right bot_le,
    ← EReal.coe_ennreal_toReal hfin]
  have hcoe2 : (((1 + 1 : ℕ) : ℝ≥0∞) : EReal) = ((2 : ℝ) : EReal) := by norm_cast
  rw [hcoe2, ← EReal.coe_neg, ← EReal.coe_neg, EReal.coe_le_coe_iff]
  linarith

/-- Sharp repair threshold for `3 / (m + 1) ≤ 1 / √(m + 1)`: it holds if and only if `8 ≤ m`. -/
theorem three_div_le_inv_sqrt_iff (m : ℕ) :
    3 / (m + 1 : ℝ) ≤ 1 / Real.sqrt (m + 1 : ℝ) ↔ 8 ≤ m := by
  have hm_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  have hs_pos : 0 < Real.sqrt (m + 1 : ℝ) := Real.sqrt_pos.mpr hm_pos
  rw [div_le_div_iff₀ hm_pos hs_pos, one_mul]
  constructor
  · intro h
    have hsq : (3 * Real.sqrt (m + 1 : ℝ)) ^ 2 ≤ (m + 1 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h 2
    rw [mul_pow, Real.sq_sqrt hm_pos.le] at hsq
    have h9 : (9 : ℝ) ≤ (m + 1 : ℝ) := by nlinarith
    have hnat : 9 ≤ m + 1 := by exact_mod_cast h9
    omega
  · intro hm
    have h9 : (9 : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast (by omega : 9 ≤ m + 1)
    have hsq : (3 * Real.sqrt (m + 1 : ℝ)) ^ 2 ≤ (m + 1 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hm_pos.le]
      nlinarith
    exact le_of_pow_le_pow_left₀ (by positivity) hm_pos.le hsq

end ErratumBoundI

/-! ### 3. Erratum 3: Uncorrected tail bound in `\label{lemma:martingale}` (line 468) and repair -/

section ErratumMartingale

/-- Sharp global lower bound `-Real.exp (-1) ≤ x * Real.log x` for `0 ≤ x`, proved from
`klFun (x * Real.exp 1) ≥ 0`. -/
theorem neg_exp_neg_one_le_mul_log {x : ℝ} (hx : 0 ≤ x) :
    -Real.exp (-1) ≤ x * Real.log x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp [(Real.exp_pos (-1)).le]
  · have hkl : 0 ≤ klFun (x * Real.exp 1) :=
      klFun_nonneg (mul_nonneg hx_pos.le (Real.exp_pos 1).le)
    rw [klFun_apply, Real.log_mul hx_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at hkl
    have hmul := mul_le_mul_of_nonneg_left hkl (Real.exp_pos (-1)).le
    rw [mul_zero] at hmul
    have hexp_cancel : Real.exp (-1) * Real.exp 1 = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have halg : Real.exp (-1) * (x * Real.exp 1 * (Real.log x + 1) + 1 - x * Real.exp 1) =
        x * Real.log x + Real.exp (-1) := by
      calc Real.exp (-1) * (x * Real.exp 1 * (Real.log x + 1) + 1 - x * Real.exp 1)
          = (Real.exp (-1) * Real.exp 1) * (x * Real.log x) + Real.exp (-1) := by ring
        _ = x * Real.log x + Real.exp (-1) := by rw [hexp_cancel, one_mul]
    linarith

/-- Repaired tail bound for a nonnegative random variable `S` with `S * log S` integrable: for any
threshold `M > 1`,
`∫ x in {x | M ≤ S x}, S x ∂μ ≤ ((∫ x, S x * Real.log (S x) ∂μ) + Real.exp (-1)) / Real.log M`. -/
theorem setIntegral_ge_le_of_mul_log {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {S : Ω → ℝ}
    (hS_meas : AEStronglyMeasurable S μ) (hS_nonneg : ∀ x, 0 ≤ S x)
    (hS_int : Integrable (fun x ↦ S x * Real.log (S x)) μ)
    {M : ℝ} (hM : 1 < M) :
    ∫ x in {x | M ≤ S x}, S x ∂μ ≤
      ((∫ x, S x * Real.log (S x) ∂μ) + Real.exp (-1)) / Real.log M := by
  let A : Set Ω := {x | M ≤ S x}
  have hA_null : NullMeasurableSet A μ :=
    nullMeasurableSet_le aemeasurable_const hS_meas.aemeasurable
  have hlogM_pos : 0 < Real.log M := Real.log_pos hM
  have hS_dom : ∀ x ∈ A, ‖S x‖ ≤ S x * Real.log (S x) / Real.log M := fun x hx ↦ by
    have hxM : M ≤ S x := hx
    have hlogS : Real.log M ≤ Real.log (S x) := Real.log_le_log (by linarith) hxM
    have hS_pos : 0 ≤ S x := hS_nonneg x
    rw [Real.norm_of_nonneg hS_pos, le_div_iff₀ hlogM_pos]
    exact mul_le_mul_of_nonneg_left hlogS hS_pos
  have hdiv_int : IntegrableOn (fun x ↦ S x * Real.log (S x) / Real.log M) A μ :=
    (hS_int.div_const (Real.log M)).integrableOn
  have hS_on : IntegrableOn S A μ := by
    refine Integrable.mono' hdiv_int hS_meas.restrict ?_
    exact (ae_restrict_iff'₀ hA_null).2 (ae_of_all _ hS_dom)
  have hmono_A : ∫ x in A, S x ∂μ ≤ (∫ x in A, S x * Real.log (S x) ∂μ) / Real.log M := by
    calc ∫ x in A, S x ∂μ
        ≤ ∫ x in A, S x * Real.log (S x) / Real.log M ∂μ := by
          refine integral_mono_ae hS_on hdiv_int ((ae_restrict_iff'₀ hA_null).2
            (ae_of_all _ fun x hx ↦ ?_))
          have hlogS : Real.log M ≤ Real.log (S x) := Real.log_le_log (by linarith) hx
          exact (le_div_iff₀ hlogM_pos).2 (mul_le_mul_of_nonneg_left hlogS (hS_nonneg x))
      _ = (∫ x in A, S x * Real.log (S x) ∂μ) / Real.log M := integral_div _ _
  have hcompl_ge : -Real.exp (-1) ≤ ∫ x in Aᶜ, S x * Real.log (S x) ∂μ := by
    have hneg_le : ∫ x in Aᶜ, (-Real.exp (-1) : ℝ) ∂μ ≤ ∫ x in Aᶜ, S x * Real.log (S x) ∂μ :=
      integral_mono (integrable_const _) hS_int.integrableOn fun x ↦
        neg_exp_neg_one_le_mul_log (hS_nonneg x)
    have hconst_ge : -Real.exp (-1) ≤ ∫ x in Aᶜ, (-Real.exp (-1) : ℝ) ∂μ := by
      rw [integral_const, smul_eq_mul]
      have hprob_le : μ.real Aᶜ ≤ 1 := by
        simpa [Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := μ))
      have hexp_neg : -Real.exp (-1) ≤ 0 := neg_nonpos.mpr (Real.exp_pos _).le
      have huniv : (μ.restrict Aᶜ).real Set.univ = μ.real Aᶜ := by simp [Measure.real]
      rw [huniv]
      nlinarith
    exact hconst_ge.trans hneg_le
  have hsplit := integral_add_compl₀ hA_null hS_int
  have hA_le : ∫ x in A, S x * Real.log (S x) ∂μ ≤
      (∫ x, S x * Real.log (S x) ∂μ) + Real.exp (-1) := by linarith
  exact hmono_A.trans (div_le_div_of_nonneg_right hA_le hlogM_pos.le)

private lemma twoPoint_martingale_tail_bound_counterexample {M : Type*} [MetricSpace M]
    [MeasurableSpace M] [BorelSpace M] {x₀ x₁ : M} (hdist : dist x₀ x₁ = 1)
    {hμ_sum : (1 / 4 : ℝ≥0) + 3 / 4 = 1} {hυ_sum : (1 / 2 : ℝ≥0) + 1 / 2 = 1}
    (D : TaggedPartitionSeq (twoPointProb (1 / 4) (3 / 4) hμ_sum x₀ x₁)) (m : ℕ) :
    let μ : ProbabilityMeasure M := twoPointProb (1 / 4) (3 / 4) hμ_sum x₀ x₁
    let υ : ProbabilityMeasure M := twoPointProb (1 / 2) (1 / 2) hυ_sum x₀ x₁
    let S : ℕ → M → ℝ := fun k x ↦
      ((D.discMeasure k υ : Measure M).rnDeriv
        (D.discMeasure k μ : Measure M) (D.proj k x)).toReal
    let K : ℝ := (⨆ k : ℕ, sanovRate (D.discMeasure k μ) (D.discMeasure k υ)).toReal
    (⨆ k : ℕ, sanovRate (D.discMeasure k μ) (D.discMeasure k υ)) ≠ ⊤ ∧
    K / Real.log 2 < ∫ x in {x | (2 : ℝ) ≤ S m x}, S m x ∂(μ : Measure M) := by
  intro μ υ S K
  have hne01 : x₀ ≠ x₁ := fun h ↦ by rw [h, dist_self] at hdist; norm_num at hdist
  have hexp_lt : Real.exp (-2) < 1 / 4 := by
    have h2 : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
    have h4 : (4 : ℝ) < Real.exp 2 := by
      have : (2 : ℝ) ^ 2 < Real.exp 1 ^ 2 := by nlinarith
      rwa [show (2 : ℝ) ^ 2 = 4 by norm_num, ← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at this
    rw [Real.exp_neg]
    exact ((inv_lt_inv₀ (Real.exp_pos 2) (by norm_num)).2 h4).trans_eq (by norm_num)
  have hproj_ne : ∀ k : ℕ, D.proj k x₀ ≠ D.proj k x₁ := fun k heq ↦ by
    have hcompl_lt : (μ : Measure M) (D.compactSet k)ᶜ < ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
      refine (D.measure_compl_compactSet_le k).trans_lt ?_
      have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast Nat.succ_pos k
      have hexp_le : Real.exp (-((k + 1 : ℝ) ^ 2 + 1)) / (k + 1 : ℝ) ≤ Real.exp (-2) := by
        refine div_le_of_le_mul₀ (by positivity) (Real.exp_pos (-2)).le ?_
        have harg : -((k + 1 : ℝ) ^ 2 + 1) ≤ -2 := by nlinarith
        exact (Real.exp_le_exp.mpr harg).trans (le_mul_of_one_le_right (Real.exp_pos (-2)).le hk1)
      refine (ENNReal.ofReal_le_ofReal hexp_le).trans_lt ?_
      rw [show ((1 / 4 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 / 4 : ℝ) by
        norm_num [ENNReal.ofReal_div_of_pos]]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hexp_lt
    have h0_mem : x₀ ∈ D.compactSet k := by
      by_contra h0
      have hle : ((1 / 4 : ℝ≥0) : ℝ≥0∞) ≤ (μ : Measure M) (D.compactSet k)ᶜ := by
        calc ((1 / 4 : ℝ≥0) : ℝ≥0∞)
            ≤ (μ : Measure M) {x₀} :=
              (twoPointProb_singleton_left (1 / 4) (3 / 4) hμ_sum hne01).ge
          _ ≤ (μ : Measure M) (D.compactSet k)ᶜ := measure_mono (Set.singleton_subset_iff.mpr h0)
      exact (hle.trans_lt hcompl_lt).false
    have h1_mem : x₁ ∈ D.compactSet k := by
      by_contra h1
      have hle : ((1 / 4 : ℝ≥0) : ℝ≥0∞) ≤ (μ : Measure M) (D.compactSet k)ᶜ := by
        calc ((1 / 4 : ℝ≥0) : ℝ≥0∞)
            ≤ ((3 / 4 : ℝ≥0) : ℝ≥0∞) := by
                rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe]; norm_num
          _ ≤ (μ : Measure M) {x₁} :=
              (twoPointProb_singleton_right (1 / 4) (3 / 4) hμ_sum hne01).ge
          _ ≤ (μ : Measure M) (D.compactSet k)ᶜ := measure_mono (Set.singleton_subset_iff.mpr h1)
      exact (hle.trans_lt hcompl_lt).false
    have hcell_eq : D.cellIndex k x₀ = D.cellIndex k x₁ := (D.tag_injective k) heq
    have h1_cell : x₁ ∈ D.cell k (D.cellIndex k x₀) :=
      hcell_eq ▸ D.mem_cell_cellIndex k x₁
    have hlt_tilde : (D.cellIndex k x₀).1 < D.tildeEll k :=
      (D.mem_compactSet_iff_cellIndex_lt k x₀).mp h0_mem
    have hbdd : Bornology.IsBounded (D.cell k (D.cellIndex k x₀)) :=
      (D.isCompact_compactSet k).isBounded.subset (D.cell_subset_compactSet k _ hlt_tilde)
    have hdist_lt : dist x₀ x₁ < 1 / (k + 1 : ℝ) :=
      (Metric.dist_le_diam_of_mem hbdd (D.mem_cell_cellIndex k x₀) h1_cell).trans_lt
        (D.diam_cell_lt k _ hlt_tilde)
    have h1_div : 1 / (k + 1 : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast Nat.succ_pos k) (by positivity)
    linarith
  have hdisc_μ : ∀ k : ℕ, D.discMeasure k μ = twoPointProb (1 / 4) (3 / 4) hμ_sum
      (D.proj k x₀) (D.proj k x₁) := fun k ↦ ProbabilityMeasure.toMeasure_injective <| by
    rw [D.toMeasure_discMeasure, twoPointProb_toMeasure, twoPointProb_toMeasure,
      Measure.map_add _ _ (D.measurable_proj k),
      Measure.map_smul _ (D.measurable_proj k).aemeasurable,
      Measure.map_smul _ (D.measurable_proj k).aemeasurable,
      Measure.map_dirac' (D.measurable_proj k) x₀, Measure.map_dirac' (D.measurable_proj k) x₁]
  have hdisc_υ : ∀ k : ℕ, D.discMeasure k υ = twoPointProb (1 / 2) (1 / 2) hυ_sum
      (D.proj k x₀) (D.proj k x₁) := fun k ↦ ProbabilityMeasure.toMeasure_injective <| by
    rw [D.toMeasure_discMeasure, twoPointProb_toMeasure, twoPointProb_toMeasure,
      Measure.map_add _ _ (D.measurable_proj k),
      Measure.map_smul _ (D.measurable_proj k).aemeasurable,
      Measure.map_smul _ (D.measurable_proj k).aemeasurable,
      Measure.map_dirac' (D.measurable_proj k) x₀, Measure.map_dirac' (D.measurable_proj k) x₁]
  let c : ℝ := (1 / 2 : ℝ) * Real.log 2 + (1 / 2 : ℝ) * Real.log (2 / 3 : ℝ)
  have hrate_const : ∀ k : ℕ,
      sanovRate (D.discMeasure k μ) (D.discMeasure k υ) = ENNReal.ofReal c := fun k ↦ by
    rw [hdisc_μ k, hdisc_υ k,
      sanovRate_twoPointProb hμ_sum hυ_sum (by norm_num) (by norm_num) (hproj_ne k)]
    congr 1
    norm_num [c]
  have hsup_eq :
      (⨆ k : ℕ, sanovRate (D.discMeasure k μ) (D.discMeasure k υ)) = ENNReal.ofReal c := by
    simp_rw [hrate_const]
    exact ciSup_const
  refine ⟨by rw [hsup_eq]; exact ENNReal.ofReal_ne_top, ?_⟩
  have hS0 : S m x₀ = 2 := by
    dsimp only [S]
    have hμ0 : (D.discMeasure m μ : Measure M) {D.proj m x₀} = ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
      rw [hdisc_μ m]
      exact twoPointProb_singleton_left (1 / 4) (3 / 4) hμ_sum (hproj_ne m)
    have hυ0 : (D.discMeasure m υ : Measure M) {D.proj m x₀} = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
      rw [hdisc_υ m]
      exact twoPointProb_singleton_left (1 / 2) (1 / 2) hυ_sum (hproj_ne m)
    rw [Measure.rnDeriv_eq_measure_singleton_div (by rw [hμ0]; simp) (measure_ne_top _ _),
      hυ0, hμ0, ENNReal.toReal_div]
    norm_num
  have hS1 : S m x₁ = 2 / 3 := by
    dsimp only [S]
    have hμ1 : (D.discMeasure m μ : Measure M) {D.proj m x₁} = ((3 / 4 : ℝ≥0) : ℝ≥0∞) := by
      rw [hdisc_μ m]
      exact twoPointProb_singleton_right (1 / 4) (3 / 4) hμ_sum (hproj_ne m)
    have hυ1 : (D.discMeasure m υ : Measure M) {D.proj m x₁} = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
      rw [hdisc_υ m]
      exact twoPointProb_singleton_right (1 / 2) (1 / 2) hυ_sum (hproj_ne m)
    rw [Measure.rnDeriv_eq_measure_singleton_div (by rw [hμ1]; simp) (measure_ne_top _ _),
      hυ1, hμ1, ENNReal.toReal_div]
    norm_num
  let A : Set M := {x | (2 : ℝ) ≤ S m x}
  have hS_meas : Measurable (S m) :=
    ENNReal.measurable_toReal.comp ((Measure.measurable_rnDeriv _ _).comp (D.measurable_proj m))
  have hA_meas : MeasurableSet A := measurableSet_le measurable_const hS_meas
  have h0_mem : x₀ ∈ A := by simp [A, hS0]
  have h1_notMem : x₁ ∉ A := by simp [A, hS1]; norm_num
  have hint_rhs : ∫ x in A, S m x ∂(μ : Measure M) = 1 / 2 := by
    rw [← integral_indicator hA_meas]
    have h_ae : A.indicator (S m) =ᵐ[(μ : Measure M)] A.indicator (fun _ ↦ (2 : ℝ)) := by
      have hsupp : ∀ᵐ x ∂(μ : Measure M), x = x₀ ∨ x = x₁ := by
        rw [ae_iff]
        have hset : {x : M | ¬ (x = x₀ ∨ x = x₁)} = ({x₀, x₁} : Set M)ᶜ := by
          ext x; simp [not_or]
        rw [hset]
        simp [μ, twoPointProb_toMeasure]
      filter_upwards [hsupp] with x hx
      rcases hx with rfl | rfl
      · simp [h0_mem, hS0]
      · simp [h1_notMem]
    rw [integral_congr_ae h_ae]
    have hconst_meas : StronglyMeasurable (A.indicator fun _ : M ↦ (2 : ℝ)) :=
      (measurable_const.indicator hA_meas).stronglyMeasurable
    rw [integral_twoPointProb (1 / 4) (3 / 4) hμ_sum x₀ x₁ hconst_meas ⟨2, fun x ↦ by
      by_cases hx : x ∈ A <;> simp [hx]⟩]
    simp only [h0_mem, Set.indicator_of_mem, h1_notMem, not_false_eq_true,
      Set.indicator_of_notMem, mul_zero, add_zero]
    norm_num
  have hc_nonneg : 0 ≤ c := by
    have hc_eq : c = (1 / 2 : ℝ) * Real.log (4 / 3 : ℝ) := by
      dsimp only [c]
      rw [← mul_add, ← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    rw [hc_eq]
    exact mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  have hK_eq : K = c := by
    dsimp only [K]
    rw [hsup_eq, ENNReal.toReal_ofReal hc_nonneg]
  rw [hK_eq, hint_rhs]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog23_neg : Real.log (2 / 3 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hlhs : c / Real.log 2 = 1 / 2 + ((1 / 2 : ℝ) * Real.log (2 / 3 : ℝ)) / Real.log 2 := by
    dsimp only [c]
    field_simp
  rw [hlhs]
  have hneg : ((1 / 2 : ℝ) * Real.log (2 / 3 : ℝ)) / Real.log 2 < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hlog23_neg) hlog2_pos
  linarith

/-- On `ℝ` with `μ = (1/4) δ₀ + (3/4) δ₁` and `υ = (1/2) δ₀ + (1/2) δ₁`, for every
`D : TaggedPartitionSeq μ` and every `m : ℕ`, `K := (⨆ k, sanovRate (D.discMeasure k μ) ...).toReal`
is finite and at `M = 2 > 1` the bound `K / Real.log 2` is strictly smaller than
`∫ x in {x | (2 : ℝ) ≤ S m x}, S m x ∂μ`. -/
theorem erratum_martingale_tail_bound_real :
    ∃ (μ υ : ProbabilityMeasure ℝ),
      (μ : Measure ℝ) =
        ((1 / 4 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (0 : ℝ) +
          ((3 / 4 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (1 : ℝ) ∧
      (υ : Measure ℝ) =
        ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (0 : ℝ) +
          ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (1 : ℝ) ∧
      ∀ (D : TaggedPartitionSeq μ) (m : ℕ),
        let S : ℕ → ℝ → ℝ := fun k x ↦
          ((D.discMeasure k υ : Measure ℝ).rnDeriv
            (D.discMeasure k μ : Measure ℝ) (D.proj k x)).toReal
        let K : ℝ := (⨆ k : ℕ, sanovRate (D.discMeasure k μ) (D.discMeasure k υ)).toReal
        (⨆ k : ℕ, sanovRate (D.discMeasure k μ) (D.discMeasure k υ)) ≠ ⊤ ∧
        K / Real.log 2 < ∫ x in {x | (2 : ℝ) ≤ S m x}, S m x ∂(μ : Measure ℝ) := by
  have hμ_sum : (1 / 4 : ℝ≥0) + 3 / 4 = 1 := by ext; norm_num
  have hυ_sum : (1 / 2 : ℝ≥0) + 1 / 2 = 1 := by ext; norm_num
  let μ : ProbabilityMeasure ℝ := twoPointProb (1 / 4) (3 / 4) hμ_sum 0 1
  let υ : ProbabilityMeasure ℝ := twoPointProb (1 / 2) (1 / 2) hυ_sum 0 1
  exact ⟨μ, υ, rfl, rfl, fun D m ↦
    twoPoint_martingale_tail_bound_counterexample (by simp [Real.dist_eq]) D m⟩

/-- Full-support Polish-space corollary: on the closed Polish subspace `M := ({0, 1} : Set ℝ)`
with `μ = (1/4) δ₀ + (3/4) δ₁` and `υ = (1/2) δ₀ + (1/2) δ₁`, `μ` has full support on `M`,
`TaggedPartitionSeq μ` is nonempty, and for every `D : TaggedPartitionSeq μ` and every `m : ℕ`,
`closure (⋃ k, D.compactSet k) = Set.univ` holds while `K / Real.log 2` strictly undercuts
`∫ x in {x | (2 : ℝ) ≤ S m x}, S m x ∂μ`. -/
theorem erratum_martingale_tail_bound_fullSupport :
    let M : Type := ({0, 1} : Set ℝ)
    PolishSpace M ∧
    ∃ (μ υ : ProbabilityMeasure M),
      (∀ x : M, 0 < (μ : Measure M) {x}) ∧
      Nonempty (TaggedPartitionSeq μ) ∧
      ∀ (D : TaggedPartitionSeq μ) (m : ℕ),
        closure (⋃ k : ℕ, D.compactSet k) = Set.univ ∧
        let S : ℕ → M → ℝ := fun k x ↦
          ((D.discMeasure k υ : Measure M).rnDeriv
            (D.discMeasure k μ : Measure M) (D.proj k x)).toReal
        let K : ℝ := (⨆ k : ℕ, sanovRate (D.discMeasure k μ) (D.discMeasure k υ)).toReal
        (⨆ k : ℕ, sanovRate (D.discMeasure k μ) (D.discMeasure k υ)) ≠ ⊤ ∧
        K / Real.log 2 < ∫ x in {x | (2 : ℝ) ≤ S m x}, S m x ∂(μ : Measure M) := by
  let M : Type := ({0, 1} : Set ℝ)
  have hM_fin : ({0, 1} : Set ℝ).Finite := (Set.finite_singleton (1 : ℝ)).insert 0
  have hPolish : PolishSpace M := hM_fin.isClosed.polishSpace
  let x₀ : M := ⟨0, by simp⟩
  let x₁ : M := ⟨1, by simp⟩
  have hne : x₀ ≠ x₁ := fun h ↦ by have := congrArg Subtype.val h; norm_num at this
  have hμ_sum : (1 / 4 : ℝ≥0) + 3 / 4 = 1 := by ext; norm_num
  have hυ_sum : (1 / 2 : ℝ≥0) + 1 / 2 = 1 := by ext; norm_num
  let μ : ProbabilityMeasure M := twoPointProb (1 / 4) (3 / 4) hμ_sum x₀ x₁
  let υ : ProbabilityMeasure M := twoPointProb (1 / 2) (1 / 2) hυ_sum x₀ x₁
  have hsupp : ∀ x : M, 0 < (μ : Measure M) {x} := fun x ↦ by
    rcases x with ⟨r, hr⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl
    · change 0 < (μ : Measure M) {x₀}
      simp [μ, twoPointProb_toMeasure, hne]
    · change 0 < (μ : Measure M) {x₁}
      simp [μ, twoPointProb_toMeasure, hne.symm]
  have hD_ne : Nonempty (TaggedPartitionSeq μ) :=
    @exists_taggedPartitionSeq M _ hPolish _ inferInstance μ
  refine ⟨hPolish, μ, υ, hsupp, hD_ne, fun D m ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨_, hF_compl, _, _, _⟩ := closed_support_reduction μ D.measure_compl_compactSet_le
    by_contra hne_univ
    obtain ⟨x, hx⟩ := Set.nonempty_compl.mpr hne_univ
    have hlt : (0 : ℝ≥0∞) < 0 :=
      (hsupp x).trans_le ((measure_mono (Set.singleton_subset_iff.mpr hx)).trans_eq hF_compl)
    exact hlt.false
  · exact twoPoint_martingale_tail_bound_counterexample
      (by simp [Subtype.dist_eq, Real.dist_eq, x₀, x₁]) D m

end ErratumMartingale

end Papers.arxiv_2112_04280
