module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingya Long, Zhengbang Li, Wei Zhang,
   Qizhai Li, "The Cauchy Combination Test under Arbitrary Dependence Structures",
   arXiv:2107.06040 (v4), https://arxiv.org/abs/2107.06040. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.Copula.Archimedean.AliMikhailHaq
public import PaperLib.Probability.Copula.Archimedean.GumbelBarnett
public import PaperLib.Probability.Copula.Measure
public import PaperLib.Statistics.Dependence.Copula.Basic
public import PaperLib.Statistics.Dependence.Copula.Sklar
public import Papers.arxiv_2107_06040.BivariateNormalTail
public import Papers.arxiv_2107_06040.Defs
public import Papers.arxiv_2107_06040.GaussianLemmas
public import Papers.arxiv_2107_06040.TailNull

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Six Bivariate Copula Families and Verification of Conditions (D1) and (D2)

Formalization of the bivariate copula models and Section 5 verification of conditions (D1) and
(D2) from `arXiv:2107.06040v4` (*The Cauchy Combination Test under Arbitrary Dependence Structures*
by Mingya Long, Zhengbang Li, Wei Zhang, and Qizhai Li):

1. **Pairwise Bivariate Copula Specification & Quadrant Probabilities**:
   `HasPairwiseCopulas P p C` specifies uniform marginals `p_i ~ U(0, 1)` and bivariate copula
   laws `(p_i, p_j) ~ C_{ij}` for `i ≠ j`, yielding exact open-quadrant probabilities
   `P(0 < p_i < a, 0 < p_j < b) = C_{ij}(a, b)` and
   `P(0 < p_i < a, 1 - b < p_j < 1) = a - C_{ij}(a, 1 - b)` for `a, b ∈ [0, 1]`.
2. **Six Copula Families on `ProbabilityTheory.Copula`** (`ArkivCCT.tex:136–149`):
   - Product copula `productCopula` (`C(u, v) = u v`),
   - Farlie–Gumbel–Morgenstern (FGM) copula `fgmCopula θ hθ` (`θ ∈ [-1, 1]`),
   - Cuadras–Augé copula `cuadrasAugeCopula θ hθ` (`θ ∈ [0, 1]`),
   - Normal (Gaussian) copula `normalCopula ρ hρ` (`ρ ∈ (-1, 1)`),
   - Ali–Mikhail–Haq (AMH) copula `amhCopula θ hθ` (`θ ∈ [-1, 1]`),
   - Survival (Gumbel–Barnett) copula `survivalGBCopula θ hθ` (`θ ∈ [0, 1]`).
3. **Verification of Conditions (D1) and (D2)** (`ArkivCCT.tex:509–699`):
   Proofs that all six copula families satisfy `(D1)` (fixed dimension `m`) and `(D2)` (divergent
   dimension `m(t) = O(t^{γ/2})`) in their interior parameter regimes, yielding the standard Cauchy
   tail approximation via `theorem1_cct_tail_fixed_m` and `theorem2_cct_tail_divergent_m`.
4. **Boundary Counterexamples**:
   Proofs that `(D1)` fails at the boundary `θ = 1` for Cuadras–Augé (`C(u, v) = min(u, v)`) and
   AMH (`C(u, v) = u v / (u + v - u v)`), and that `(D2)` fails for Cuadras–Augé (`θ ∈ (0, 1)`) at
   `γ = 1`, `m(t) = ⌊t^{1/2}⌋₊`.

## Main declarations

- `Papers.«arxiv-2107.06040».HasPairwiseCopulas`,
  `Papers.«arxiv-2107.06040».hasPairwiseCopulas_iff_jointCdf`,
  `Papers.«arxiv-2107.06040».HasPairwiseCopulas.measureReal_Ioo_copula`,
  `Papers.«arxiv-2107.06040».HasPairwiseCopulas.measureReal_Ioo_one_sub_copula`
- `Papers.«arxiv-2107.06040».productCopula`,
  `Papers.«arxiv-2107.06040».fgmCopula`,
  `Papers.«arxiv-2107.06040».cuadrasAugeCopula`,
  `Papers.«arxiv-2107.06040».normalCopula`,
  `Papers.«arxiv-2107.06040».amhCopula`,
  `Papers.«arxiv-2107.06040».survivalGBCopula`
- `Papers.«arxiv-2107.06040».productCopula_satisfiesCondD1`,
  `Papers.«arxiv-2107.06040».productCopula_satisfiesCondD2`,
  `Papers.«arxiv-2107.06040».fgmCopula_satisfiesCondD1`,
  `Papers.«arxiv-2107.06040».fgmCopula_satisfiesCondD2`,
  `Papers.«arxiv-2107.06040».cuadrasAugeCopula_satisfiesCondD1`,
  `Papers.«arxiv-2107.06040».cuadrasAugeCopula_satisfiesCondD2`,
  `Papers.«arxiv-2107.06040».normalCopula_satisfiesCondD1`,
  `Papers.«arxiv-2107.06040».normalCopula_satisfiesCondD2`,
  `Papers.«arxiv-2107.06040».amhCopula_satisfiesCondD1`,
  `Papers.«arxiv-2107.06040».amhCopula_satisfiesCondD2`,
  `Papers.«arxiv-2107.06040».survivalGBCopula_satisfiesCondD1`,
  `Papers.«arxiv-2107.06040».survivalGBCopula_satisfiesCondD2`
- `Papers.«arxiv-2107.06040».cuadrasAugeCopula_one_not_satisfiesCondD1`,
  `Papers.«arxiv-2107.06040».cuadrasAugeCopula_not_satisfiesCondD2_at_one`,
  `Papers.«arxiv-2107.06040».amhCopula_one_not_satisfiesCondD1`

## Source correspondence

- `ArkivCCT.tex` (`arXiv:2107.06040v4`):
  - Section 2.1 (`ArkivCCT.tex:133–151`): `HasPairwiseCopulas`, `productCopula`, `fgmCopula`,
    `cuadrasAugeCopula`, `normalCopula`, `amhCopula`, `survivalGBCopula`.
  - Section 5 (`ArkivCCT.tex:509–699`): verification of `(D1)` and `(D2)` for all six copulas.

## Formalization notes

- For `(D2)` (`ArkivCCT.tex:162–172, 529–697`), with general weights `ω_i` and
  `m(t) = O(t^{γ/2})`, the threshold `(ω_i / π)(m / t)` scales like `m / t` when a single
  coordinate carries non-vanishing weight, restricting the exponent range for general weights
  (e.g., `γ < 1 / 2` for Product, FGM, AMH, and Survival copulas; `γ < 2(1 - θ) / (4 - θ)` for
  Cuadras–Augé; and `γ < (1 - ρ_max) / (2 + ρ_max)` for Normal), whereas under equal weights
  `ω_i = 1 / m` the full range `0 < γ < 1` (and `γ < (1 - ρ_max) / (1 + ρ_max)` for Normal)
  holds; at `γ = 1` with `m(t) = ⌊t^{1/2}⌋₊`, `(D2)` fails even for Cuadras–Augé (`θ ∈ (0, 1)`).
- At `θ = 1`, `(D1)` fails for both the Cuadras–Augé copula (`C(u, v) = min(u, v)`) and the AMH
  copula (`C(u, v) = u v / (u + v - u v)`).
-/

public section

noncomputable section

namespace Papers.arxiv_2107_06040

open Filter MeasureTheory ProbabilityTheory Real Set Asymptotics TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. Pairwise Bivariate Copula Specification and Quadrant Probabilities -/

/-- Pairwise bivariate copula specification (`ArkivCCT.tex:133–135`): each coordinate `p i` has
the standard uniform distribution `unitUniformMeasure` on `(0, 1)`, and every distinct pair
`(p i, p j)` (`i ≠ j`) has joint law `(C i j).measure`. -/
def HasPairwiseCopulas {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (p : Fin m → Ω → ℝ) (C : Fin m → Fin m → Copula) : Prop :=
  (∀ i : Fin m, HasLaw (p i) unitUniformMeasure P) ∧
    ∀ ⦃i j : Fin m⦄, i ≠ j → HasLaw (fun ω ↦ (p i ω, p j ω)) (C i j).measure P

/-- Definitional unfolding of `HasPairwiseCopulas`. -/
theorem hasPairwiseCopulas_def {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (p : Fin m → Ω → ℝ) (C : Fin m → Fin m → Copula) :
    HasPairwiseCopulas P p C ↔
      (∀ i : Fin m, HasLaw (p i) unitUniformMeasure P) ∧
        ∀ ⦃i j : Fin m⦄, i ≠ j → HasLaw (fun ω ↦ (p i ω, p j ω)) (C i j).measure P :=
  Iff.rfl

/-- `simp`-normal equivalence characterization of `HasPairwiseCopulas`. -/
@[simp]
theorem hasPairwiseCopulas_iff {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (p : Fin m → Ω → ℝ) (C : Fin m → Fin m → Copula) :
    HasPairwiseCopulas P p C ↔
      (∀ i : Fin m, HasLaw (p i) unitUniformMeasure P) ∧
        ∀ ⦃i j : Fin m⦄, i ≠ j → HasLaw (fun ω ↦ (p i ω, p j ω)) (C i j).measure P :=
  Iff.rfl

/-- Joint-CDF characterization of `HasPairwiseCopulas` on a probability space. -/
theorem hasPairwiseCopulas_iff_jointCdf {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : Fin m → Ω → ℝ}
    {C : Fin m → Fin m → Copula} (hp : ∀ i : Fin m, AEMeasurable (p i) P) :
    HasPairwiseCopulas P p C ↔
      (∀ i : Fin m, HasLaw (p i) unitUniformMeasure P) ∧
        ∀ ⦃i j : Fin m⦄, i ≠ j → ∀ u v : ℝ,
          P.real {ω | p i ω ≤ u ∧ p j ω ≤ v} = (C i j).cdf u v := by
  constructor
  · rintro ⟨hunif, hpair⟩
    refine ⟨hunif, fun i j hij u v ↦ ?_⟩
    have hlaw := hpair hij
    have hset : MeasurableSet (Iic u ×ˢ Iic v) := measurableSet_Iic.prod measurableSet_Iic
    have hpre : (fun ω ↦ (p i ω, p j ω)) ⁻¹' (Iic u ×ˢ Iic v) =
        {ω | p i ω ≤ u ∧ p j ω ≤ v} := rfl
    rw [← hpre, ← map_measureReal_apply_of_aemeasurable hlaw.aemeasurable hset, hlaw.map_eq]
    simpa [jointCdf_def] using (C i j).jointCdf_measure u v
  · rintro ⟨hunif, hcdf⟩
    refine ⟨hunif, fun i j hij ↦ ?_⟩
    have haemeas : AEMeasurable (fun ω ↦ (p i ω, p j ω)) P := (hp i).prodMk (hp j)
    refine ⟨haemeas, ?_⟩
    have : IsProbabilityMeasure (P.map fun ω ↦ (p i ω, p j ω)) :=
      (Measure.isProbabilityMeasure_map_iff haemeas).mpr inferInstance
    rw [Copula.eq_measure_iff_jointCdf]
    intro u v
    have hset : MeasurableSet (Iic u ×ˢ Iic v) := measurableSet_Iic.prod measurableSet_Iic
    have hpre : (fun ω ↦ (p i ω, p j ω)) ⁻¹' (Iic u ×ˢ Iic v) =
        {ω | p i ω ≤ u ∧ p j ω ≤ v} := rfl
    rw [jointCdf_def, map_measureReal_apply_of_aemeasurable haemeas hset, hpre]
    exact hcdf hij u v

/-- Canonical two-variable realization of a symmetric bivariate copula `C` on `ℝ × ℝ` equipped
with `C.measure`. -/
theorem hasPairwiseCopulas_two_of_swap_eq {C : Copula} (hswap : C.swap = C) :
    HasPairwiseCopulas C.measure
      (fun i : Fin 2 ↦ if i = 0 then Prod.fst else Prod.snd) (fun _ _ ↦ C) := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i
    · exact ⟨measurable_fst.aemeasurable, C.fst_measure⟩
    · exact ⟨measurable_snd.aemeasurable, C.snd_measure⟩
  · have hmeas : Measurable (fun ω : ℝ × ℝ ↦
        ((if i = 0 then Prod.fst else Prod.snd) ω,
          (if j = 0 then Prod.fst else Prod.snd) ω)) :=
      (by fin_cases i <;> dsimp <;> fun_prop :
          Measurable (if i = 0 then Prod.fst else Prod.snd)).prodMk
        (by fin_cases j <;> dsimp <;> fun_prop :
          Measurable (if j = 0 then Prod.fst else Prod.snd))
    refine ⟨hmeas.aemeasurable, ?_⟩
    rw [Copula.eq_measure_iff_jointCdf]
    intro u v
    have hset : MeasurableSet (Iic u ×ˢ Iic v) := measurableSet_Iic.prod measurableSet_Iic
    rw [jointCdf_def, map_measureReal_apply hmeas hset]
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · simpa [jointCdf_def] using C.jointCdf_measure u v
    · have hpre : (fun ω : ℝ × ℝ ↦ (ω.2, ω.1)) ⁻¹' (Iic u ×ˢ Iic v) = Iic v ×ˢ Iic u := by
        ext ⟨x, y⟩; simp [and_comm]
      have hfn : (fun ω : ℝ × ℝ ↦
          ((if (⟨1, by omega⟩ : Fin 2) = 0 then Prod.fst else Prod.snd) ω,
            (if (⟨0, by omega⟩ : Fin 2) = 0 then Prod.fst else Prod.snd) ω)) =
          fun ω : ℝ × ℝ ↦ (ω.2, ω.1) := by ext ω <;> simp
      change C.measure.real ((fun ω : ℝ × ℝ ↦
        ((if (⟨1, by omega⟩ : Fin 2) = 0 then Prod.fst else Prod.snd) ω,
          (if (⟨0, by omega⟩ : Fin 2) = 0 then Prod.fst else Prod.snd) ω)) ⁻¹'
        (Iic u ×ˢ Iic v)) = C.cdf u v
      rw [hfn, hpre]
      have h1 : C.measure.real (Iic v ×ˢ Iic u) = C.cdf v u := by
        simpa [jointCdf_def] using C.jointCdf_measure v u
      rw [h1, Copula.cdf_def, Copula.cdf_def]
      calc C (projIcc 0 1 zero_le_one v) (projIcc 0 1 zero_le_one u)
          = C.swap (projIcc 0 1 zero_le_one u) (projIcc 0 1 zero_le_one v) :=
            (C.swap_apply _ _).symm
        _ = C (projIcc 0 1 zero_le_one u) (projIcc 0 1 zero_le_one v) := by rw [hswap]
    · exact False.elim (hij rfl)

private theorem measure_eq_zero_of_hasLaw_unitUniformMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (hX : HasLaw X unitUniformMeasure P) (c : ℝ) :
    P {ω | X ω = c} = 0 := by
  change P (X ⁻¹' {c}) = 0
  rw [← Measure.map_apply_of_aemeasurable hX.aemeasurable (measurableSet_singleton c),
    hX.map_eq, measure_singleton]

private theorem measure_le_zero_of_hasLaw_unitUniformMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (hX : HasLaw X unitUniformMeasure P) :
    P {ω | X ω ≤ 0} = 0 := by
  change P (X ⁻¹' Iic 0) = 0
  rw [← Measure.map_apply_of_aemeasurable hX.aemeasurable measurableSet_Iic, hX.map_eq]
  have hreal := measureReal_Iic_unitUniformMeasure_of_mem_Icc ⟨le_rfl, zero_le_one⟩
  rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hreal
  exact hreal.resolve_right (measure_ne_top _ _)

private theorem measure_one_le_of_hasLaw_unitUniformMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (hX : HasLaw X unitUniformMeasure P) :
    P {ω | 1 ≤ X ω} = 0 := by
  change P (X ⁻¹' Ici 1) = 0
  rw [← Measure.map_apply_of_aemeasurable hX.aemeasurable measurableSet_Ici, hX.map_eq]
  have hae : (Ici (1 : ℝ) : Set ℝ) =ᵐ[unitUniformMeasure] (Iic 1)ᶜ := by
    rw [compl_Iic]; exact (Ioi_ae_eq_Ici' (measure_singleton 1)).symm
  rw [measure_congr hae, measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ]
  have h1 : unitUniformMeasure (Iic 1) = 1 := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top unitUniformMeasure (Iic 1)), ← measureReal_def,
      measureReal_Iic_unitUniformMeasure_of_mem_Icc ⟨zero_le_one, le_rfl⟩, ENNReal.ofReal_one]
  rw [h1, tsub_self]

/-- Lower-lower open-quadrant probability under `HasPairwiseCopulas`: for `i ≠ j` and
`a, b ∈ [0, 1]`, `P(0 < p_i < a, 0 < p_j < b) = C_{ij}(a, b)`. -/
theorem HasPairwiseCopulas.measureReal_Ioo_copula {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : Fin m → Ω → ℝ} {C : Fin m → Fin m → Copula}
    (hC : HasPairwiseCopulas P p C) {i j : Fin m} (hij : i ≠ j)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    P.real {ω | 0 < p i ω ∧ p i ω < a ∧ 0 < p j ω ∧ p j ω < b} =
      C i j ⟨a, ha⟩ ⟨b, hb⟩ := by
  have : IsProbabilityMeasure P := (hC.1 i).isProbabilityMeasure
  set S : Set Ω := {ω | 0 < p i ω ∧ p i ω < a ∧ 0 < p j ω ∧ p j ω < b}
  set T : Set Ω := {ω | p i ω ≤ a ∧ p j ω ≤ b}
  have hdiff_sub : T \ S ⊆
      ({ω | p i ω ≤ 0} ∪ {ω | p i ω = a}) ∪ ({ω | p j ω ≤ 0} ∪ {ω | p j ω = b}) := by
    rintro ω ⟨⟨hia, hjb⟩, hnotS⟩
    by_cases hi0 : p i ω ≤ 0; · exact Or.inl (Or.inl hi0)
    by_cases hia_eq : p i ω = a; · exact Or.inl (Or.inr hia_eq)
    by_cases hj0 : p j ω ≤ 0; · exact Or.inr (Or.inl hj0)
    by_cases hjb_eq : p j ω = b; · exact Or.inr (Or.inr hjb_eq)
    exact False.elim (hnotS ⟨lt_of_not_ge hi0, lt_of_le_of_ne hia hia_eq,
      lt_of_not_ge hj0, lt_of_le_of_ne hjb hjb_eq⟩)
  have hdiff_null : P (T \ S) = 0 := by
    refine measure_mono_null hdiff_sub ?_
    simp only [measure_union_null_iff]
    exact ⟨⟨measure_le_zero_of_hasLaw_unitUniformMeasure (hC.1 i),
        measure_eq_zero_of_hasLaw_unitUniformMeasure (hC.1 i) a⟩,
      ⟨measure_le_zero_of_hasLaw_unitUniformMeasure (hC.1 j),
        measure_eq_zero_of_hasLaw_unitUniformMeasure (hC.1 j) b⟩⟩
  have hsub_empty : S \ T = ∅ := by
    ext ω; simp only [S, T, Set.mem_sdiff, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨⟨_, hia, _, hjb⟩, hnot⟩; exact hnot ⟨hia.le, hjb.le⟩
  have hsub_null : P (S \ T) = 0 := by rw [hsub_empty, measure_empty]
  have hST : S =ᵐ[P] T := ae_eq_set.mpr ⟨hsub_null, hdiff_null⟩
  rw [measureReal_congr hST,
    ((hasPairwiseCopulas_iff_jointCdf (fun k ↦ (hC.1 k).aemeasurable)).mp hC).2 hij a b,
    Copula.cdf_of_mem_Icc _ ha hb]

/-- Lower-upper open-quadrant probability under `HasPairwiseCopulas`: for `i ≠ j` and
`a, b ∈ [0, 1]`, `P(0 < p_i < a, 1 - b < p_j < 1) = a - C_{ij}(a, 1 - b)`. -/
theorem HasPairwiseCopulas.measureReal_Ioo_one_sub_copula {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : Fin m → Ω → ℝ} {C : Fin m → Fin m → Copula}
    (hC : HasPairwiseCopulas P p C) {i j : Fin m} (hij : i ≠ j)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    P.real {ω | 0 < p i ω ∧ p i ω < a ∧ 1 - b < p j ω ∧ p j ω < 1} =
      a - C i j ⟨a, ha⟩ ⟨1 - b, ⟨sub_nonneg.mpr hb.2, sub_le_self 1 hb.1⟩⟩ := by
  have : IsProbabilityMeasure P := (hC.1 i).isProbabilityMeasure
  have hb' : 1 - b ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hb.2, sub_le_self 1 hb.1⟩
  set A : Set Ω := {ω | p i ω ≤ a}
  set B : Set Ω := {ω | p i ω ≤ a ∧ p j ω ≤ 1 - b}
  set D : Set Ω := {ω | 0 < p i ω ∧ p i ω < a ∧ 1 - b < p j ω ∧ p j ω < 1}
  set E : Set Ω := {ω | p i ω ≤ a ∧ 1 - b < p j ω}
  have hB_meas : NullMeasurableSet B P :=
    ((hC.1 i).aemeasurable.nullMeasurable measurableSet_Iic).inter
      ((hC.1 j).aemeasurable.nullMeasurable measurableSet_Iic)
  have hA_split : A = B ∪ E := by
    ext ω; simp only [A, B, E, mem_ofPred_eq, mem_union]
    exact ⟨fun hia ↦ (le_or_gt (p j ω) (1 - b)).imp (fun h ↦ ⟨hia, h⟩) (fun h ↦ ⟨hia, h⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hBE_disj : Disjoint B E := Set.disjoint_left.mpr fun _ hB hE ↦ not_lt_of_ge hB.2 hE.2
  have hA_eq : P.real A = P.real B + P.real E := by
    have h := measureReal_union_add_inter₀ (μ := P) (s := E) hB_meas
    rw [union_comm, ← hA_split, hBE_disj.symm.inter_eq, measureReal_empty, add_zero] at h
    linarith
  have hED_sub : E \ D ⊆ ({ω | p i ω ≤ 0} ∪ {ω | p i ω = a}) ∪ {ω | 1 ≤ p j ω} := by
    rintro ω ⟨⟨hia, hjb⟩, hnotD⟩
    by_cases hi0 : p i ω ≤ 0; · exact Or.inl (Or.inl hi0)
    by_cases hia_eq : p i ω = a; · exact Or.inl (Or.inr hia_eq)
    by_cases hj1 : 1 ≤ p j ω; · exact Or.inr hj1
    exact False.elim (hnotD ⟨lt_of_not_ge hi0, lt_of_le_of_ne hia hia_eq, hjb, lt_of_not_ge hj1⟩)
  have hED_null : P (E \ D) = 0 := by
    refine measure_mono_null hED_sub ?_
    simp only [measure_union_null_iff]
    exact ⟨⟨measure_le_zero_of_hasLaw_unitUniformMeasure (hC.1 i),
        measure_eq_zero_of_hasLaw_unitUniformMeasure (hC.1 i) a⟩,
      measure_one_le_of_hasLaw_unitUniformMeasure (hC.1 j)⟩
  have hDE_empty : D \ E = ∅ := by
    ext ω; simp only [D, E, Set.mem_sdiff, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨⟨_, hia, hjb, _⟩, hnot⟩; exact hnot ⟨hia.le, hjb⟩
  have hDE_sub_null : P (D \ E) = 0 := by rw [hDE_empty, measure_empty]
  have hDE : D =ᵐ[P] E := ae_eq_set.mpr ⟨hDE_sub_null, hED_null⟩
  have hA_val : P.real A = a := by
    change P.real (p i ⁻¹' Iic a) = a
    rw [← map_measureReal_apply_of_aemeasurable (hC.1 i).aemeasurable measurableSet_Iic,
      (hC.1 i).map_eq]
    exact measureReal_Iic_unitUniformMeasure_of_mem_Icc ha
  have hB_val : P.real B = C i j ⟨a, ha⟩ ⟨1 - b, hb'⟩ := by
    rw [((hasPairwiseCopulas_iff_jointCdf (fun k ↦ (hC.1 k).aemeasurable)).mp hC).2 hij a (1 - b),
      Copula.cdf_of_mem_Icc _ ha hb']
  rw [measureReal_congr hDE]; linarith

/-! ### 2. Six Bivariate Copula Families (`ArkivCCT.tex:136–149`) -/

/-- **1) Product (independence) copula** (`ArkivCCT.tex:136`): `C(u, v) = u v`. -/
@[expose] def productCopula : Copula := Copula.indep

/-- Definitional unfolding of `productCopula`. -/
theorem productCopula_def : productCopula = Copula.indep := rfl

/-- Pointwise evaluation of `productCopula`. -/
@[simp, grind =]
theorem productCopula_apply (u v : unitInterval) :
    productCopula u v = (u : ℝ) * v :=
  Copula.indep_apply u v

/-- **2) Farlie–Gumbel–Morgenstern (FGM) copula** (`ArkivCCT.tex:138`):
`C(u, v) = u v (1 + θ (1 - u) (1 - v))` for `θ ∈ [-1, 1]`. -/
@[expose] def fgmCopula (θ : ℝ) (hθ : θ ∈ Icc (-1 : ℝ) 1) : Copula := Copula.fgm θ hθ

/-- Definitional unfolding of `fgmCopula`. -/
theorem fgmCopula_def (θ : ℝ) (hθ : θ ∈ Icc (-1 : ℝ) 1) :
    fgmCopula θ hθ = Copula.fgm θ hθ := rfl

/-- Pointwise evaluation of `fgmCopula`. -/
@[simp, grind =]
theorem fgmCopula_apply (θ : ℝ) (hθ : θ ∈ Icc (-1 : ℝ) 1) (u v : unitInterval) :
    fgmCopula θ hθ u v = (u : ℝ) * v * (1 + θ * (1 - u) * (1 - v)) := by
  rw [fgmCopula_def, Copula.fgm_apply]; ring

private def cuadrasAugeFun (θ : ℝ) (u v : unitInterval) : ℝ :=
  (min (u : ℝ) v) ^ θ * ((u : ℝ) * v) ^ (1 - θ)

private theorem cuadrasAugeFun_eq_piecewise {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (u v : unitInterval) :
    cuadrasAugeFun θ u v =
      if (u : ℝ) ≤ v then (u : ℝ) * (v : ℝ) ^ (1 - θ) else (u : ℝ) ^ (1 - θ) * (v : ℝ) := by
  dsimp only [cuadrasAugeFun]
  have hu0 : 0 ≤ (u : ℝ) := u.2.1
  have hv0 : 0 ≤ (v : ℝ) := v.2.1
  have h1θ0 : 0 ≤ 1 - θ := sub_nonneg.mpr hθ₁.le
  split_ifs with huv
  · rw [min_eq_left huv, Real.mul_rpow hu0 hv0, ← mul_assoc,
      ← Real.rpow_add_of_nonneg hu0 hθ₀.le h1θ0]; norm_num
  · rw [min_eq_right (le_of_not_ge huv), Real.mul_rpow hu0 hv0,
      mul_left_comm, ← Real.rpow_add_of_nonneg hv0 hθ₀.le h1θ0]; norm_num

private theorem cuadrasAuge_diag_rectVol_nonneg {α a b : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    0 ≤ (b * b ^ α - b ^ α * a - a * b ^ α + a * a ^ α) := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · have h0 : b * b ^ α - b ^ α * 0 - 0 * b ^ α + 0 * (0 : ℝ) ^ α = b * b ^ α := by ring
    rw [h0]
    exact mul_nonneg hab (Real.rpow_nonneg hab α)
  · have hb_pos : 0 < b := ha_pos.trans_le hab
    set r : ℝ := b / a
    have hr1 : 1 ≤ r := (one_le_div ha_pos).mpr hab
    have hr_pos : 0 < r := zero_lt_one.trans_le hr1
    have hfactor : b * b ^ α - b ^ α * a - a * b ^ α + a * a ^ α =
        (a * a ^ α) * (r * r ^ α - 2 * r ^ α + 1) := by
      have hb_eq : b = a * r := (mul_div_cancel₀ b ha_pos.ne').symm
      rw [hb_eq, Real.mul_rpow ha_pos.le hr_pos.le]; ring
    rw [hfactor]; refine mul_nonneg (by positivity) ?_
    rcases hr1.eq_or_lt with hr_eq | hr_gt1
    · rw [← hr_eq]; norm_num
    · let g : ℝ → ℝ := fun x ↦ x ^ (1 + α) - 2 * x ^ α + 1
      have hg_deriv : ∀ x ∈ Ioo (1 : ℝ) r,
          HasDerivAt g ((1 + α) * x ^ α - 2 * (α * x ^ (α - 1))) x := fun x hx ↦ by
        have hx0 : 0 < x := zero_lt_one.trans hx.1
        refine (((Real.hasDerivAt_rpow_const (Or.inl hx0.ne')).sub
          ((Real.hasDerivAt_rpow_const (Or.inl hx0.ne')).const_mul 2)).add_const 1).congr_deriv ?_
        ring_nf
      have hg_cont : ContinuousOn g (Icc 1 r) := fun x hx ↦
        (((Real.continuousAt_rpow_const _ _ (Or.inl (zero_lt_one.trans_le hx.1).ne')).sub
          ((Real.continuousAt_rpow_const _ _ (Or.inl (zero_lt_one.trans_le hx.1).ne')).const_mul
            2)).add continuousAt_const).continuousWithinAt
      obtain ⟨c, ⟨hc1, _⟩, hmv⟩ := exists_hasDerivAt_eq_slope g
        (fun x ↦ (1 + α) * x ^ α - 2 * (α * x ^ (α - 1))) hr_gt1 hg_cont hg_deriv
      have hg1 : g 1 = 0 := by simp [g]; norm_num
      have hgr : g r = r * r ^ α - 2 * r ^ α + 1 := by
        dsimp only [g]; rw [Real.rpow_add hr_pos, Real.rpow_one]
      rw [hg1, sub_zero, eq_div_iff (sub_ne_zero.mpr hr_gt1.ne')] at hmv
      have hc0 : 0 < c := zero_lt_one.trans hc1
      have hderiv_pos : 0 < (1 + α) * c ^ α - 2 * (α * c ^ (α - 1)) := by
        have hc_split : c ^ α = c * c ^ (α - 1) := by
          conv_lhs => rw [show α = 1 + (α - 1) by ring]
          rw [Real.rpow_add hc0, Real.rpow_one]
        rw [hc_split]
        have hcp : 0 < c ^ (α - 1) := Real.rpow_pos_of_pos hc0 _
        have hlin : 0 < ((1 + α) * c - 2 * α) * c ^ (α - 1) :=
          mul_pos (by nlinarith) hcp
        linarith
      nlinarith

private theorem cuadrasAuge_rectVol_nonneg {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    {u₁ u₂ v₁ v₂ : unitInterval} (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) :
    0 ≤ cuadrasAugeFun θ u₂ v₂ - cuadrasAugeFun θ u₂ v₁ -
      cuadrasAugeFun θ u₁ v₂ + cuadrasAugeFun θ u₁ v₁ := by
  have hα₀ : 0 < 1 - θ := sub_pos.mpr hθ₁
  have hα₁ : 1 - θ < 1 := by linarith
  have h_upper : ∀ {x₁ x₂ y₁ y₂ : unitInterval}, x₁ ≤ x₂ → y₁ ≤ y₂ → x₂ ≤ y₁ →
      0 ≤ cuadrasAugeFun θ x₂ y₂ - cuadrasAugeFun θ x₂ y₁ -
        cuadrasAugeFun θ x₁ y₂ + cuadrasAugeFun θ x₁ y₁ := by
    intro x₁ x₂ y₁ y₂ hx hy hxy
    have hf : ∀ {x y : unitInterval}, x ≤ y →
        cuadrasAugeFun θ x y = (x : ℝ) * (y : ℝ) ^ (1 - θ) := fun {x y} h ↦ by
      have h' : (x : ℝ) ≤ y := h
      rw [cuadrasAugeFun_eq_piecewise hθ₀ hθ₁, ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn h'))]
    rw [hf (hxy.trans hy), hf hxy, hf ((hx.trans hxy).trans hy), hf (hx.trans hxy)]
    have hfac : (x₂ : ℝ) * (y₂ : ℝ) ^ (1 - θ) - (x₂ : ℝ) * (y₁ : ℝ) ^ (1 - θ) -
        (x₁ : ℝ) * (y₂ : ℝ) ^ (1 - θ) + (x₁ : ℝ) * (y₁ : ℝ) ^ (1 - θ) =
        ((x₂ : ℝ) - x₁) * ((y₂ : ℝ) ^ (1 - θ) - (y₁ : ℝ) ^ (1 - θ)) := by ring
    rw [hfac]; exact mul_nonneg (sub_nonneg.mpr hx)
      (sub_nonneg.mpr (Real.rpow_le_rpow y₁.2.1 hy hα₀.le))
  have h_lower : ∀ {x₁ x₂ y₁ y₂ : unitInterval}, x₁ ≤ x₂ → y₁ ≤ y₂ → y₂ ≤ x₁ →
      0 ≤ cuadrasAugeFun θ x₂ y₂ - cuadrasAugeFun θ x₂ y₁ -
        cuadrasAugeFun θ x₁ y₂ + cuadrasAugeFun θ x₁ y₁ := by
    intro x₁ x₂ y₁ y₂ hx hy hyx
    have hf : ∀ {x y : unitInterval}, (y : ℝ) ≤ x →
        cuadrasAugeFun θ x y = (x : ℝ) ^ (1 - θ) * (y : ℝ) := by
      intro x y hyx'; rw [cuadrasAugeFun_eq_piecewise hθ₀ hθ₁]
      by_cases hxy' : (x : ℝ) ≤ y
      · rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hxy')), le_antisymm hxy' hyx', mul_comm]
      · rw [ite_eq_right_iff.mpr (fun hn ↦ False.elim (hxy' hn))]
    rw [hf (hyx.trans hx), hf ((hy.trans hyx).trans hx), hf (hy.trans hyx), hf hyx]
    have hfac : (x₂ : ℝ) ^ (1 - θ) * (y₂ : ℝ) - (x₂ : ℝ) ^ (1 - θ) * (y₁ : ℝ) -
        (x₁ : ℝ) ^ (1 - θ) * (y₂ : ℝ) + (x₁ : ℝ) ^ (1 - θ) * (y₁ : ℝ) =
        ((x₂ : ℝ) ^ (1 - θ) - (x₁ : ℝ) ^ (1 - θ)) * ((y₂ : ℝ) - y₁) := by ring
    rw [hfac]; exact mul_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow x₁.2.1 hx hα₀.le))
      (sub_nonneg.mpr hy)
  by_cases hu2v1 : u₂ ≤ v₁; · exact h_upper hu hv hu2v1
  by_cases hv2u1 : v₂ ≤ u₁; · exact h_lower hu hv hv2u1
  push Not at hu2v1 hv2u1
  let a : unitInterval := max u₁ v₁
  let b : unitInterval := min u₂ v₂
  have hab : a ≤ b := max_le (le_min hu hv2u1.le) (le_min hu2v1.le hv)
  let V : unitInterval → unitInterval → unitInterval → unitInterval → ℝ :=
    fun x₁ x₂ y₁ y₂ ↦ cuadrasAugeFun θ x₂ y₂ - cuadrasAugeFun θ x₂ y₁ -
      cuadrasAugeFun θ x₁ y₂ + cuadrasAugeFun θ x₁ y₁
  have htel : V u₁ u₂ v₁ v₂ =
      (V u₁ a v₁ a + V u₁ a a b + V u₁ a b v₂) +
      (V a b v₁ a + V a b a b + V a b b v₂) +
      (V b u₂ v₁ a + V b u₂ a b + V b u₂ b v₂) := by dsimp only [V]; ring
  have hv_00 : 0 ≤ V u₁ a v₁ a := by
    rcases le_total u₁ v₁ with h | h
    · have ha_eq : a = v₁ := max_eq_right h
      dsimp only [V]; rw [ha_eq]; ring_nf; exact le_rfl
    · have ha_eq : a = u₁ := max_eq_left h
      dsimp only [V]; rw [ha_eq]; ring_nf; exact le_rfl
  have hv_22 : 0 ≤ V b u₂ b v₂ := by
    rcases le_total u₂ v₂ with h | h
    · have hb_eq : b = u₂ := min_eq_left h
      dsimp only [V]; rw [hb_eq]; ring_nf; exact le_rfl
    · have hb_eq : b = v₂ := min_eq_right h
      dsimp only [V]; rw [hb_eq]; ring_nf; exact le_rfl
  have hv_11 : 0 ≤ V a b a b := by
    dsimp only [V]
    have hbb : cuadrasAugeFun θ b b = (b : ℝ) * (b : ℝ) ^ (1 - θ) := by
      rw [cuadrasAugeFun_eq_piecewise hθ₀ hθ₁,
        ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn le_rfl))]
    have haa : cuadrasAugeFun θ a a = (a : ℝ) * (a : ℝ) ^ (1 - θ) := by
      rw [cuadrasAugeFun_eq_piecewise hθ₀ hθ₁,
        ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn le_rfl))]
    have hab_eq : cuadrasAugeFun θ a b = (a : ℝ) * (b : ℝ) ^ (1 - θ) := by
      have hab' : (a : ℝ) ≤ b := hab
      rw [cuadrasAugeFun_eq_piecewise hθ₀ hθ₁, ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hab'))]
    have hba_eq : cuadrasAugeFun θ b a = (b : ℝ) ^ (1 - θ) * (a : ℝ) := by
      rw [cuadrasAugeFun_eq_piecewise hθ₀ hθ₁]
      split_ifs with hba
      · rw [le_antisymm hba hab, mul_comm]
      · rfl
    rw [hbb, haa, hab_eq, hba_eq]
    exact cuadrasAuge_diag_rectVol_nonneg hα₀ hα₁ a.2.1 hab
  have hv_01 := h_upper (le_max_left u₁ v₁) hab le_rfl
  have hv_02 := h_upper (le_max_left u₁ v₁) (min_le_right u₂ v₂) hab
  have hv_12 := h_upper hab (min_le_right u₂ v₂) le_rfl
  have hv_10 := h_lower hab (le_max_right u₁ v₁) le_rfl
  have hv_20 := h_lower (min_le_left u₂ v₂) (le_max_right u₁ v₁) hab
  have hv_21 := h_lower (min_le_left u₂ v₂) hab le_rfl
  linarith

private theorem isCopula_cuadrasAugeFun {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    IsCopula (cuadrasAugeFun θ) := by
  rcases hθ.1.eq_or_lt with rfl | hθ₀
  · have : cuadrasAugeFun 0 = Copula.indep := by ext u v; simp [cuadrasAugeFun]
    rw [this]; exact Copula.indep.isCopula
  rcases hθ.2.eq_or_lt with rfl | hθ₁
  · have : cuadrasAugeFun 1 = Copula.frechetUpper := by ext u v; simp [cuadrasAugeFun]
    rw [this]; exact Copula.frechetUpper.isCopula
  rw [isCopula_iff]
  have h1θ0 : 0 < 1 - θ := sub_pos.mpr hθ₁
  refine ⟨fun u ↦ ?_, fun v ↦ ?_, fun u ↦ ?_, fun v ↦ ?_,
    fun u₁ u₂ v₁ v₂ hu hv ↦ cuadrasAuge_rectVol_nonneg hθ₀ hθ₁ hu hv⟩
  · simp [cuadrasAugeFun, Real.zero_rpow h1θ0.ne']
  · simp [cuadrasAugeFun, Real.zero_rpow h1θ0.ne']
  · have hu1 : (u : ℝ) ≤ ((1 : unitInterval) : ℝ) := u.2.2
    rw [cuadrasAugeFun_eq_piecewise hθ₀ hθ₁ u 1,
      ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hu1))]
    simp
  · have hv1 : ((1 : unitInterval) : ℝ) ≤ (v : ℝ) → (v : ℝ) = 1 :=
      fun h ↦ le_antisymm v.2.2 h
    rw [cuadrasAugeFun_eq_piecewise hθ₀ hθ₁ 1 v]
    split_ifs with h
    · rw [hv1 h]; simp
    · simp

/-- **3) Cuadras–Augé copula** (`ArkivCCT.tex:140`):
`C(u, v) = (min(u, v))^θ (u v)^{1 - θ}` for `θ ∈ [0, 1]`. -/
def cuadrasAugeCopula (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) : Copula :=
  Copula.ofIsCopula (cuadrasAugeFun θ) (isCopula_cuadrasAugeFun hθ)

/-- Pointwise evaluation of `cuadrasAugeCopula`. -/
@[simp, grind =]
theorem cuadrasAugeCopula_apply (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) (u v : unitInterval) :
    cuadrasAugeCopula θ hθ u v = (min (u : ℝ) v) ^ θ * ((u : ℝ) * v) ^ (1 - θ) := by
  rw [cuadrasAugeCopula, Copula.ofIsCopula_apply, cuadrasAugeFun]

/-- At `θ = 0`, the Cuadras–Augé copula reduces to the product copula. -/
theorem cuadrasAugeCopula_zero (h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1) :
    cuadrasAugeCopula 0 h0 = productCopula := by
  ext u v; simp

/-- At `θ = 1`, the Cuadras–Augé copula reduces to the upper Fréchet–Hoeffding bound. -/
theorem cuadrasAugeCopula_one (h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1) :
    cuadrasAugeCopula 1 h1 = Copula.frechetUpper := by
  ext u v; simp [Copula.frechetUpper_apply]

/-! ### 3. Normal, AMH, and Survival (Gumbel–Barnett) Copulas -/

private def bivariateNormalMeasure (ρ : ℝ) : Measure (ℝ × ℝ) :=
  (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (bivariateCovMatrix 1 1 ρ)).map
    (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0, z 1))

private instance instIsProbabilityMeasureBivariateNormalMeasure (ρ : ℝ) :
    IsProbabilityMeasure (bivariateNormalMeasure ρ) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

private theorem charFunDual_bivariateNormalMeasure {ρ : ℝ} (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1)
    (L₀ : StrongDual ℝ (ℝ × ℝ)) :
    let t := (L₀ (1, 0), L₀ (0, 1))
    charFunDual (bivariateNormalMeasure ρ) L₀ =
      Complex.exp (-(((t.1 ^ 2 + 2 * ρ * t.1 * t.2 + t.2 ^ 2 : ℝ) : ℂ) / 2)) := by
  intro t
  have hS : (bivariateCovMatrix 1 1 ρ).PosSemidef :=
    posSemidef_bivariateCovMatrix zero_lt_one (by nlinarith)
  set μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (bivariateCovMatrix 1 1 ρ)
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    t.1 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
      t.2 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hL_apply : ∀ z : EuclideanSpace ℝ (Fin 2), L z = t.1 * z 0 + t.2 * z 1 := fun z ↦ by
    simp [L]
  have hL₀_apply : ∀ p : ℝ × ℝ, L₀ p = t.1 * p.1 + t.2 * p.2 := fun p ↦ by
    have hp : p = p.1 • (1, 0) + p.2 • (0, 1) := by ext <;> simp
    conv_lhs => rw [hp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hinner : charFunDual (bivariateNormalMeasure ρ) L₀ = charFunDual μ L := by
    rw [charFunDual_apply, charFunDual_apply, bivariateNormalMeasure,
      integral_map (by fun_prop) (by fun_prop)]
    congr 1; ext z; rw [hL₀_apply, hL_apply]
  rw [hinner, IsGaussian.charFunDual_eq, integral_complex_ofReal]
  have hmean : ∫ z : EuclideanSpace ℝ (Fin 2), L z ∂μ = 0 := by
    have hid1 : Integrable (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) μ :=
      (ProbabilityTheory.IsGaussian.memLp_id μ 1 (by simp)).integrable le_rfl
    have hcomm : ∫ z : EuclideanSpace ℝ (Fin 2), L z ∂μ = L (∫ z, z ∂μ) := by
      simpa only [id_eq] using L.integral_comp_comm hid1
    have hid0 : ∫ z : EuclideanSpace ℝ (Fin 2), z ∂μ = 0 :=
      integral_id_multivariateGaussian
    rw [hcomm, hid0, map_zero]
  have hvar : Var[L; μ] = t.1 ^ 2 + 2 * ρ * t.1 * t.2 + t.2 ^ 2 := by
    have hid : MemLp (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 2 μ :=
      ProbabilityTheory.IsGaussian.memLp_id μ 2 (by simp)
    have h0 : MemLp (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) 2 μ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp_memLp' hid
    have h1 : MemLp (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) 2 μ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp_memLp' hid
    have hLeq : (L : EuclideanSpace ℝ (Fin 2) → ℝ) =
        (fun z ↦ t.1 * z 0) + (fun z ↦ t.2 * z 1) := by ext z; exact hL_apply z
    rw [hLeq, variance_add (h0.const_mul t.1) (h1.const_mul t.2),
      variance_const_mul, variance_const_mul, covariance_const_mul_left, covariance_const_mul_right,
      ← covariance_self h0.aemeasurable, ← covariance_self h1.aemeasurable]
    have hc00 : cov[fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0,
        fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0; μ] = 1 := by
      simpa [μ] using covariance_eval_multivariateGaussian (μ := 0) hS 0 0
    have hc11 : cov[fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1,
        fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1; μ] = 1 := by
      simpa [μ] using covariance_eval_multivariateGaussian (μ := 0) hS 1 1
    have hc01 : cov[fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0,
        fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1; μ] = ρ := by
      simpa [μ] using covariance_eval_multivariateGaussian (μ := 0) hS 0 1
    rw [hc00, hc11, hc01]; ring
  rw [hmean, hvar]; simp [div_eq_mul_inv, mul_comm]

private theorem fst_bivariateNormalMeasure {ρ : ℝ} (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) :
    (bivariateNormalMeasure ρ).fst = gaussianReal 0 1 := by
  apply Measure.ext_of_charFun; ext t
  rw [Measure.fst, charFun_apply_real, integral_map measurable_fst.aemeasurable (by fun_prop)]
  let L₀ : StrongDual ℝ (ℝ × ℝ) := t • ContinuousLinearMap.fst ℝ ℝ ℝ
  have heq : (∫ x : ℝ × ℝ, Complex.exp ((t : ℂ) * (x.1 : ℂ) * Complex.I)
      ∂bivariateNormalMeasure ρ) = charFunDual (bivariateNormalMeasure ρ) L₀ := by
    rw [charFunDual_apply]; congr 1; ext p
    have hL₀ : L₀ p = t * p.1 := by simp [L₀]
    rw [hL₀]; push_cast; ring
  rw [heq, charFunDual_bivariateNormalMeasure hρ₁ hρ₂ L₀, charFun_gaussianReal]
  simp [L₀]

private theorem snd_bivariateNormalMeasure {ρ : ℝ} (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) :
    (bivariateNormalMeasure ρ).snd = gaussianReal 0 1 := by
  apply Measure.ext_of_charFun; ext t
  rw [Measure.snd, charFun_apply_real, integral_map measurable_snd.aemeasurable (by fun_prop)]
  let L₀ : StrongDual ℝ (ℝ × ℝ) := t • ContinuousLinearMap.snd ℝ ℝ ℝ
  have heq : (∫ x : ℝ × ℝ, Complex.exp ((t : ℂ) * (x.2 : ℂ) * Complex.I)
      ∂bivariateNormalMeasure ρ) = charFunDual (bivariateNormalMeasure ρ) L₀ := by
    rw [charFunDual_apply]; congr 1; ext p
    have hL₀ : L₀ p = t * p.2 := by simp [L₀]
    rw [hL₀]; push_cast; ring
  rw [heq, charFunDual_bivariateNormalMeasure hρ₁ hρ₂ L₀, charFun_gaussianReal]
  simp [L₀]

private theorem map_neg_neg_bivariateNormalMeasure {ρ : ℝ} (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) :
    (bivariateNormalMeasure ρ).map (fun p : ℝ × ℝ ↦ (-p.1, -p.2)) = bivariateNormalMeasure ρ := by
  apply Measure.ext_of_charFunDual; ext L₀
  rw [charFunDual_apply, integral_map (by fun_prop) (by fun_prop)]
  have h1 : (∫ a : ℝ × ℝ, Complex.exp ((L₀ (-a.1, -a.2) : ℂ) * Complex.I)
      ∂bivariateNormalMeasure ρ) = charFunDual (bivariateNormalMeasure ρ) (-L₀) := by
    rw [charFunDual_apply]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only []
    have hneg : (-p.1, -p.2) = -p := rfl
    rw [hneg]; simp
  rw [h1, charFunDual_bivariateNormalMeasure hρ₁ hρ₂ (-L₀),
    charFunDual_bivariateNormalMeasure hρ₁ hρ₂ L₀]
  congr 1
  simp only [neg_apply]
  congr 2
  exact_mod_cast (by ring :
    (-L₀ (1, 0)) ^ 2 + 2 * ρ * (-L₀ (1, 0)) * (-L₀ (0, 1)) + (-L₀ (0, 1)) ^ 2 =
      L₀ (1, 0) ^ 2 + 2 * ρ * L₀ (1, 0) * L₀ (0, 1) + L₀ (0, 1) ^ 2)

private theorem map_neg_pos_bivariateNormalMeasure {ρ : ℝ} (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) :
    (bivariateNormalMeasure ρ).map (fun p : ℝ × ℝ ↦ (-p.1, p.2)) = bivariateNormalMeasure (-ρ) := by
  apply Measure.ext_of_charFunDual; ext L₀
  let T : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  rw [charFunDual_apply, integral_map (by fun_prop) (by fun_prop)]
  have h1 : (∫ a : ℝ × ℝ, Complex.exp ((L₀ (-a.1, a.2) : ℂ) * Complex.I)
      ∂bivariateNormalMeasure ρ) = charFunDual (bivariateNormalMeasure ρ) (L₀.comp T) := by
    rw [charFunDual_apply]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    have hTp : T p = (-p.1, p.2) := by
      have hp1 : ContinuousLinearMap.fst ℝ ℝ ℝ p = p.1 := rfl
      have hp2 : ContinuousLinearMap.snd ℝ ℝ ℝ p = p.2 := rfl
      ext <;> simp [T, hp1, hp2]
    change Complex.exp ((L₀ (-p.1, p.2) : ℂ) * Complex.I) =
      Complex.exp ((L₀ (T p) : ℂ) * Complex.I)
    rw [hTp]
  rw [h1, charFunDual_bivariateNormalMeasure hρ₁ hρ₂ (L₀.comp T),
    charFunDual_bivariateNormalMeasure (by linarith) (by linarith) L₀]
  have hl1 : (L₀.comp T) (1, 0) = -L₀ (1, 0) := by
    change L₀ (T (1, 0)) = -L₀ (1, 0)
    have hT10 : T (1, 0) = -(1, 0) := by ext <;> simp [T]
    rw [hT10, map_neg]
  have hl2 : (L₀.comp T) (0, 1) = L₀ (0, 1) := by
    change L₀ (T (0, 1)) = L₀ (0, 1)
    have hT01 : T (0, 1) = (0, 1) := by ext <;> simp [T]
    rw [hT01]
  dsimp only []
  rw [hl1, hl2]
  congr 2
  exact_mod_cast (by ring :
    ((-L₀ (1, 0)) ^ 2 + 2 * ρ * (-L₀ (1, 0)) * L₀ (0, 1) + L₀ (0, 1) ^ 2) / 2 =
      (L₀ (1, 0) ^ 2 + 2 * (-ρ) * L₀ (1, 0) * L₀ (0, 1) + L₀ (0, 1) ^ 2) / 2)

/-- **4) Normal (Gaussian) copula** (`ArkivCCT.tex:142–144`): Sklar copula of the bivariate
standard normal distribution with correlation `ρ ∈ (-1, 1)`. -/
def normalCopula (ρ : ℝ) (hρ : ρ ∈ Ioo (-1 : ℝ) 1) : Copula :=
  @sklarCopula (bivariateNormalMeasure ρ) inferInstance
    (fst_bivariateNormalMeasure hρ.1 hρ.2 ▸ nullSingletonClass_gaussianReal one_ne_zero)
    (snd_bivariateNormalMeasure hρ.1 hρ.2 ▸ nullSingletonClass_gaussianReal one_ne_zero)

private theorem gaussianReal_quantile_one_sub {u : ℝ} (hu₀ : 0 < u) (hu₁ : u < 1) :
    (gaussianReal 0 1).quantile (1 - u) = -((gaussianReal 0 1).quantile u) := by
  have hcont : Continuous (cdf (gaussianReal 0 1)) :=
    (TauCeti.Probability.contDiff_cdf_gaussianReal 0 one_ne_zero (n := 1)).continuous
  have hsmono : StrictMonoOn (cdf (gaussianReal 0 1)) (cdf (gaussianReal 0 1) ⁻¹' Ioo 0 1) :=
    (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).strictMonoOn _
  have hcdf_neg : cdf (gaussianReal 0 1) (-((gaussianReal 0 1).quantile u)) = 1 - u := by
    rw [TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
      Measure.cdf_quantile (gaussianReal 0 1) hcont hu₀ hu₁]
  have hmem : -((gaussianReal 0 1).quantile u) ∈ cdf (gaussianReal 0 1) ⁻¹' Ioo 0 1 := by
    rw [Set.mem_preimage, hcdf_neg]; exact ⟨by linarith, by linarith⟩
  rw [← hcdf_neg, Measure.quantile_cdf (gaussianReal 0 1) hsmono hmem]

/-- Closed-form bivariate normal upper-tail representation of `(normalCopula ρ hρ).cdf u v`
for `u, v ∈ (0, 1)`:
`C_ρ(u, v) = P_ρ(Z_0 > Φ⁻¹(1 - u), Z_1 > Φ⁻¹(1 - v))` (`ArkivCCT.tex:590`). -/
theorem normalCopula_cdf_apply {ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 1)
    {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) :
    (normalCopula ρ hρ).cdf u v =
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (bivariateCovMatrix 1 1 ρ)).real
        {z : EuclideanSpace ℝ (Fin 2) |
          (gaussianReal 0 1).quantile (1 - u) < z 0 ∧
          (gaussianReal 0 1).quantile (1 - v) < z 1} := by
  have hcont : Continuous (cdf (gaussianReal 0 1)) :=
    (TauCeti.Probability.contDiff_cdf_gaussianReal 0 one_ne_zero (n := 1)).continuous
  set qu := (gaussianReal 0 1).quantile u
  set qv := (gaussianReal 0 1).quantile v
  have hqu_cdf : cdf (gaussianReal 0 1) qu = u :=
    Measure.cdf_quantile (gaussianReal 0 1) hcont hu.1 hu.2
  have hqv_cdf : cdf (gaussianReal 0 1) qv = v :=
    Measure.cdf_quantile (gaussianReal 0 1) hcont hv.1 hv.2
  have hsklar := @jointCdf_eq_sklarCopula (bivariateNormalMeasure ρ) inferInstance
    (fst_bivariateNormalMeasure hρ.1 hρ.2 ▸ nullSingletonClass_gaussianReal one_ne_zero)
    (snd_bivariateNormalMeasure hρ.1 hρ.2 ▸ nullSingletonClass_gaussianReal one_ne_zero) qu qv
  have hc1 : cdfUnit (bivariateNormalMeasure ρ).fst qu = ⟨u, Ioo_subset_Icc_self hu⟩ := by
    ext; rw [coe_cdfUnit, fst_bivariateNormalMeasure hρ.1 hρ.2, hqu_cdf]
  have hc2 : cdfUnit (bivariateNormalMeasure ρ).snd qv = ⟨v, Ioo_subset_Icc_self hv⟩ := by
    ext; rw [coe_cdfUnit, snd_bivariateNormalMeasure hρ.1 hρ.2, hqv_cdf]
  rw [hc1, hc2,
    ← Copula.cdf_of_mem_Icc _ (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self hv)] at hsklar
  change jointCdf (bivariateNormalMeasure ρ) qu qv = (normalCopula ρ hρ).cdf u v at hsklar
  rw [← hsklar, jointCdf_def]
  have hpre_neg : (fun p : ℝ × ℝ ↦ (-p.1, -p.2)) ⁻¹' (Iic qu ×ˢ Iic qv) =
      Ici (-qu) ×ˢ Ici (-qv) := by ext ⟨x, y⟩; simp [neg_le]
  have hae_rect : (Ici (-qu) ×ˢ Ici (-qv) : Set (ℝ × ℝ)) =ᵐ[bivariateNormalMeasure ρ]
      Ioi (-qu) ×ˢ Ioi (-qv) := by
    have h1 : (Ici (-qu) ×ˢ Ici (-qv) \ (Ioi (-qu) ×ˢ Ioi (-qv)) : Set (ℝ × ℝ)) ⊆
        (Prod.fst ⁻¹' {-qu}) ∪ (Prod.snd ⁻¹' {-qv}) := by
      rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, hnot⟩
      by_cases hx_eq : x = -qu; · exact Or.inl hx_eq
      exact Or.inr (le_antisymm (not_lt.mp fun hyt ↦ hnot
        ⟨lt_of_le_of_ne hx (Ne.symm hx_eq), hyt⟩) hy)
    have hnull1 : (bivariateNormalMeasure ρ) (Prod.fst ⁻¹' {-qu}) = 0 := by
      rw [← Measure.fst_apply (measurableSet_singleton _), fst_bivariateNormalMeasure hρ.1 hρ.2]
      exact @measure_singleton _ _ _ (nullSingletonClass_gaussianReal one_ne_zero) _
    have hnull2 : (bivariateNormalMeasure ρ) (Prod.snd ⁻¹' {-qv}) = 0 := by
      rw [← Measure.snd_apply (measurableSet_singleton _), snd_bivariateNormalMeasure hρ.1 hρ.2]
      exact @measure_singleton _ _ _ (nullSingletonClass_gaussianReal one_ne_zero) _
    refine ae_eq_set.mpr ⟨measure_mono_null h1 (by simp [hnull1, hnull2]), measure_mono_null
      (Set.sdiff_eq_empty.mpr (Set.prod_mono Ioi_subset_Ici_self Ioi_subset_Ici_self)).le (by simp)⟩
  calc (bivariateNormalMeasure ρ).real (Iic qu ×ˢ Iic qv)
      = ((bivariateNormalMeasure ρ).map fun p : ℝ × ℝ ↦ (-p.1, -p.2)).real
          (Iic qu ×ˢ Iic qv) := by rw [map_neg_neg_bivariateNormalMeasure hρ.1 hρ.2]
    _ = (bivariateNormalMeasure ρ).real (Ici (-qu) ×ˢ Ici (-qv)) := by
          rw [map_measureReal_apply (by fun_prop) (measurableSet_Iic.prod measurableSet_Iic),
            hpre_neg]
    _ = (bivariateNormalMeasure ρ).real (Ioi (-qu) ×ˢ Ioi (-qv)) := measureReal_congr hae_rect
    _ = _ := by
          rw [bivariateNormalMeasure,
            map_measureReal_apply (by fun_prop) (measurableSet_Ioi.prod measurableSet_Ioi),
            gaussianReal_quantile_one_sub hu.1 hu.2, gaussianReal_quantile_one_sub hv.1 hv.2]
          rfl

/-- Lower-upper quadrant identity for the normal copula (`ArkivCCT.tex:605–607`):
`u - C_ρ(u, 1 - v) = P_{-ρ}(Z_0 > Φ⁻¹(1 - u), Z_1 > Φ⁻¹(1 - v))` for `u, v ∈ (0, 1)`. -/
theorem normalCopula_sub_cdf_one_sub {ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 1)
    {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) :
    u - (normalCopula ρ hρ).cdf u (1 - v) =
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (bivariateCovMatrix 1 1 (-ρ))).real
        {z : EuclideanSpace ℝ (Fin 2) |
          (gaussianReal 0 1).quantile (1 - u) < z 0 ∧
          (gaussianReal 0 1).quantile (1 - v) < z 1} := by
  have hv' : 1 - v ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have hcont : Continuous (cdf (gaussianReal 0 1)) :=
    (TauCeti.Probability.contDiff_cdf_gaussianReal 0 one_ne_zero (n := 1)).continuous
  set qu := (gaussianReal 0 1).quantile u
  set qv := (gaussianReal 0 1).quantile v
  have hqu_cdf : cdf (gaussianReal 0 1) qu = u :=
    Measure.cdf_quantile (gaussianReal 0 1) hcont hu.1 hu.2
  have hsklar := @jointCdf_eq_sklarCopula (bivariateNormalMeasure ρ) inferInstance
    (fst_bivariateNormalMeasure hρ.1 hρ.2 ▸ nullSingletonClass_gaussianReal one_ne_zero)
    (snd_bivariateNormalMeasure hρ.1 hρ.2 ▸ nullSingletonClass_gaussianReal one_ne_zero) qu (-qv)
  have hc1 : cdfUnit (bivariateNormalMeasure ρ).fst qu = ⟨u, Ioo_subset_Icc_self hu⟩ := by
    ext; rw [coe_cdfUnit, fst_bivariateNormalMeasure hρ.1 hρ.2, hqu_cdf]
  have hc2 : cdfUnit (bivariateNormalMeasure ρ).snd (-qv) = ⟨1 - v, Ioo_subset_Icc_self hv'⟩ := by
    ext; rw [coe_cdfUnit, snd_bivariateNormalMeasure hρ.1 hρ.2,
      TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
      Measure.cdf_quantile (gaussianReal 0 1) hcont hv.1 hv.2]
  rw [hc1, hc2,
    ← Copula.cdf_of_mem_Icc _ (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self hv')] at hsklar
  change jointCdf (bivariateNormalMeasure ρ) qu (-qv) = (normalCopula ρ hρ).cdf u (1 - v) at hsklar
  have hu_eq : u = (bivariateNormalMeasure ρ).real (Iic qu ×ˢ univ) := by
    have hpre : (Iic qu ×ˢ univ : Set (ℝ × ℝ)) = Prod.fst ⁻¹' Iic qu := by ext ⟨x, y⟩; simp
    rw [hpre, ← map_measureReal_apply measurable_fst measurableSet_Iic, ← Measure.fst,
      fst_bivariateNormalMeasure hρ.1 hρ.2, ← cdf_eq_real, hqu_cdf]
  have hdiff : u - (normalCopula ρ hρ).cdf u (1 - v) =
      (bivariateNormalMeasure ρ).real (Iic qu ×ˢ Ioi (-qv)) := by
    rw [← hsklar, jointCdf_def, hu_eq]
    have hunion : (Iic qu ×ˢ univ : Set (ℝ × ℝ)) =
        (Iic qu ×ˢ Iic (-qv)) ∪ (Iic qu ×ˢ Ioi (-qv)) := by
      ext ⟨x, y⟩; simp only [mem_prod, mem_Iic, mem_univ, and_true, mem_union, mem_Ioi]
      exact ⟨fun hx ↦ (le_or_gt y (-qv)).imp (fun hy ↦ ⟨hx, hy⟩) (fun hy ↦ ⟨hx, hy⟩),
        fun h ↦ h.elim And.left And.left⟩
    have hdisj : Disjoint (Iic qu ×ˢ Iic (-qv)) (Iic qu ×ˢ Ioi (-qv)) :=
      Set.disjoint_left.mpr fun _ ⟨_, hy1⟩ ⟨_, hy2⟩ ↦ not_lt_of_ge hy1 hy2
    have hadd := measureReal_union_add_inter (μ := bivariateNormalMeasure ρ)
      (s := Iic qu ×ˢ Iic (-qv)) (t := Iic qu ×ˢ Ioi (-qv))
      (measurableSet_Iic.prod measurableSet_Ioi)
    rw [← hunion, hdisj.inter_eq, measureReal_empty, add_zero] at hadd; linarith
  rw [hdiff]
  have hpre_neg : (fun p : ℝ × ℝ ↦ (-p.1, p.2)) ⁻¹' (Iic qu ×ˢ Ioi (-qv)) =
      Ici (-qu) ×ˢ Ioi (-qv) := by ext ⟨x, y⟩; simp [neg_le]
  have hae_rect : (Ici (-qu) ×ˢ Ioi (-qv) : Set (ℝ × ℝ)) =ᵐ[bivariateNormalMeasure (-ρ)]
      Ioi (-qu) ×ˢ Ioi (-qv) := by
    have h1 : (Ici (-qu) ×ˢ Ioi (-qv) \ (Ioi (-qu) ×ˢ Ioi (-qv)) : Set (ℝ × ℝ)) ⊆
        Prod.fst ⁻¹' {-qu} := by
      rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, hnot⟩; exact le_antisymm (not_lt.mp fun hxt ↦ hnot ⟨hxt, hy⟩) hx
    have hnull1 : (bivariateNormalMeasure (-ρ)) (Prod.fst ⁻¹' {-qu}) = 0 := by
      rw [← Measure.fst_apply (measurableSet_singleton _),
        fst_bivariateNormalMeasure (by linarith [hρ.2]) (by linarith [hρ.1])]
      exact @measure_singleton _ _ _ (nullSingletonClass_gaussianReal one_ne_zero) _
    exact ae_eq_set.mpr ⟨measure_mono_null h1 hnull1, measure_mono_null
      (Set.sdiff_eq_empty.mpr (Set.prod_mono Ioi_subset_Ici_self Subset.rfl)).le (by simp)⟩
  have hsymm_ρ : (bivariateNormalMeasure (-ρ)).map (fun p : ℝ × ℝ ↦ (-p.1, p.2)) =
      bivariateNormalMeasure ρ := by
    simpa [neg_neg] using map_neg_pos_bivariateNormalMeasure (by linarith [hρ.2] : -1 < -ρ)
      (by linarith [hρ.1] : -ρ < 1)
  calc (bivariateNormalMeasure ρ).real (Iic qu ×ˢ Ioi (-qv))
      = ((bivariateNormalMeasure (-ρ)).map fun p : ℝ × ℝ ↦ (-p.1, p.2)).real
          (Iic qu ×ˢ Ioi (-qv)) := by rw [hsymm_ρ]
    _ = (bivariateNormalMeasure (-ρ)).real (Ici (-qu) ×ˢ Ioi (-qv)) := by
          rw [map_measureReal_apply (by fun_prop) (measurableSet_Iic.prod measurableSet_Ioi),
            hpre_neg]
    _ = (bivariateNormalMeasure (-ρ)).real (Ioi (-qu) ×ˢ Ioi (-qv)) := measureReal_congr hae_rect
    _ = _ := by
          rw [bivariateNormalMeasure,
            map_measureReal_apply (by fun_prop) (measurableSet_Ioi.prod measurableSet_Ioi),
            gaussianReal_quantile_one_sub hu.1 hu.2, gaussianReal_quantile_one_sub hv.1 hv.2]
          rfl

/-- **5) Ali–Mikhail–Haq (AMH) copula** (`ArkivCCT.tex:146`):
`C(u, v) = (u v) / (1 - θ (1 - u) (1 - v))` for `θ ∈ [-1, 1]`. -/
@[expose] def amhCopula (θ : ℝ) (hθ : θ ∈ Icc (-1 : ℝ) 1) : Copula :=
  Copula.aliMikhailHaq (-θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩

/-- Definitional unfolding of `amhCopula`. -/
theorem amhCopula_def (θ : ℝ) (hθ : θ ∈ Icc (-1 : ℝ) 1) :
    amhCopula θ hθ = Copula.aliMikhailHaq (-θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩ := rfl

/-- Pointwise evaluation of `amhCopula`. -/
@[simp, grind =]
theorem amhCopula_apply (θ : ℝ) (hθ : θ ∈ Icc (-1 : ℝ) 1) (u v : unitInterval) :
    amhCopula θ hθ u v =
      ((u : ℝ) * v) / (1 - θ * (1 - (u : ℝ)) * (1 - (v : ℝ))) := by
  have hneg : -θ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  calc (amhCopula θ hθ) u v = (Copula.aliMikhailHaq (-θ) hneg) u v := rfl
    _ = ((u : ℝ) * v) / (1 + (-θ) * (1 - (u : ℝ)) * (1 - (v : ℝ))) :=
        Copula.aliMikhailHaq_apply (-θ) hneg u v
    _ = ((u : ℝ) * v) / (1 - θ * (1 - (u : ℝ)) * (1 - (v : ℝ))) := by ring

/-- Symmetry of `amhCopula`. -/
theorem swap_amhCopula (θ : ℝ) (hθ : θ ∈ Icc (-1 : ℝ) 1) :
    (amhCopula θ hθ).swap = amhCopula θ hθ :=
  Copula.swap_aliMikhailHaq (-θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩

/-- **6) Survival (Gumbel–Barnett) copula** (`ArkivCCT.tex:148`):
`C(u, v) = u v exp(-θ log u log v)` for `θ ∈ [0, 1]`. -/
def survivalGBCopula (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) : Copula :=
  if h0 : θ = 0 then Copula.indep
  else Copula.gumbelBarnett θ (lt_of_le_of_ne hθ.1 (Ne.symm h0)) hθ.2

/-- At `θ = 0`, `survivalGBCopula` reduces to `Copula.indep`. -/
theorem survivalGBCopula_zero (h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1) :
    survivalGBCopula 0 h0 = Copula.indep := by
  dsimp only [survivalGBCopula]; split_ifs with h
  · rfl
  · exact absurd rfl h

/-- For `0 < θ ≤ 1`, `survivalGBCopula` agrees with `Copula.gumbelBarnett`. -/
theorem survivalGBCopula_of_pos {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) :
    survivalGBCopula θ ⟨hθ₀.le, hθ₁⟩ = Copula.gumbelBarnett θ hθ₀ hθ₁ := by
  dsimp only [survivalGBCopula]; split_ifs with h
  · exact absurd h hθ₀.ne'
  · rfl

/-- Pointwise evaluation of `survivalGBCopula` for strictly positive coordinates `u, v > 0`. -/
theorem survivalGBCopula_apply_of_pos (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1)
    {u v : unitInterval} (hu : 0 < (u : ℝ)) (hv : 0 < (v : ℝ)) :
    survivalGBCopula θ hθ u v =
      (u : ℝ) * v * Real.exp (-θ * Real.log u * Real.log v) := by
  rcases hθ.1.eq_or_lt with rfl | hθ₀
  · rw [survivalGBCopula_zero hθ, Copula.indep_apply]; simp
  · rw [survivalGBCopula_of_pos hθ₀ hθ.2,
      Copula.gumbelBarnett_apply_of_pos hθ₀ hθ.2 hu hv]

/-! ### 4. Reduction Drivers and Asymptotic Helpers for (D1) and (D2) -/

theorem thresh_mem_Icc_of_le_one {m : ℕ} {ω : Fin m → ℝ} (hω : IsCctWeights ω)
    {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ)
    (hm_t : (m : ℝ) / t ≤ 1) (hm_δt : (m : ℝ) / (δ * t) ≤ 1) (i j : Fin m) :
    ((ω i / π) * ((m : ℝ) / t)) ∈ Icc (0 : ℝ) 1 ∧
      ((ω j / π) * ((m : ℝ) / (δ * t))) ∈ Icc (0 : ℝ) 1 ∧
      ((ω i / π) * ((m : ℝ) / ((1 + δ) * t))) ∈ Icc (0 : ℝ) 1 := by
  have hpi1 : (1 : ℝ) ≤ π := by linarith [Real.pi_gt_three]
  have hwi : ω i / π ≤ 1 := div_le_one_of_le₀ ((hω.le_one i).trans hpi1) pi_pos.le
  have hwj : ω j / π ≤ 1 := div_le_one_of_le₀ ((hω.le_one j).trans hpi1) pi_pos.le
  have hwi0 : 0 ≤ ω i := hω.1 i
  have hwj0 : 0 ≤ ω j := hω.1 j
  have hm_1δt : (m : ℝ) / ((1 + δ) * t) ≤ (m : ℝ) / t :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg m) ht (by nlinarith)
  exact ⟨⟨by positivity, (mul_le_mul hwi hm_t (by positivity) zero_le_one).trans_eq (one_mul 1)⟩,
    ⟨by positivity, (mul_le_mul hwj hm_δt (by positivity) zero_le_one).trans_eq (one_mul 1)⟩,
    ⟨by positivity,
      (mul_le_mul hwi (hm_1δt.trans hm_t) (by positivity) zero_le_one).trans_eq (one_mul 1)⟩⟩

theorem satisfiesCondD1_of_uniform_copula_bound {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ω : Fin m → ℝ} {p : Fin m → Ω → ℝ} {C : Fin m → Fin m → Copula}
    (hω : IsCctWeights ω) (hC : HasPairwiseCopulas P p C)
    {δ B : ℝ → ℝ} (hδ_pos : ∀ᶠ t in atTop, 0 < δ t) (hδ_zero : Tendsto δ atTop (𝓝 0))
    (hδt : Tendsto (fun t ↦ δ t * t) atTop atTop)
    (hB : B =o[atTop] (fun t : ℝ ↦ 1 / t))
    (hbound : ∀ᶠ t in atTop, ∀ ⦃i j : Fin m⦄, i ≠ j →
      ∀ (ha : ((ω i / π) * ((m : ℝ) / t)) ∈ Icc (0 : ℝ) 1)
        (hb : ((ω j / π) * ((m : ℝ) / (δ t * t))) ∈ Icc (0 : ℝ) 1)
        (ha' : ((ω i / π) * ((m : ℝ) / ((1 + δ t) * t))) ∈ Icc (0 : ℝ) 1),
        C i j ⟨_, ha⟩ ⟨_, hb⟩ ≤ B t ∧
          ((ω i / π) * ((m : ℝ) / ((1 + δ t) * t))) -
            C i j ⟨_, ha'⟩ ⟨1 - _, ⟨sub_nonneg.mpr hb.2, sub_le_self 1 hb.1⟩⟩ ≤ B t) :
    SatisfiesCondD1 P ω p := by
  have hev_t : ∀ᶠ t in atTop, 0 < t ∧ 0 < δ t ∧
      (m : ℝ) / t ≤ 1 ∧ (m : ℝ) / (δ t * t) ≤ 1 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hδ_pos,
      (tendsto_const_nhds.div_atTop tendsto_id).eventually (Iic_mem_nhds zero_lt_one),
      (tendsto_const_nhds.div_atTop hδt).eventually (Iic_mem_nhds zero_lt_one)] with
      t ht hδ ht1 hδt1
    exact ⟨ht, hδ, ht1, hδt1⟩
  rw [satisfiesCondD1_def]
  refine ⟨δ, hδ_pos, hδ_zero, hδt, fun i j hij ↦ ⟨?_, ?_⟩⟩
  · refine Asymptotics.IsBigO.trans_isLittleO ?_ hB
    rw [Asymptotics.isBigO_iff]; refine ⟨1, ?_⟩
    filter_upwards [hev_t, hbound] with t ⟨ht, hδ, hm1, hm2⟩ hbnd
    obtain ⟨ha, hb, ha'⟩ := thresh_mem_Icc_of_le_one hω ht hδ hm1 hm2 i j
    rw [hC.measureReal_Ioo_copula hij ha hb, one_mul, Real.norm_of_nonneg ((C i j).nonneg _ _)]
    exact (hbnd hij ha hb ha').1.trans (le_abs_self _)
  · refine Asymptotics.IsBigO.trans_isLittleO ?_ hB
    rw [Asymptotics.isBigO_iff]; refine ⟨1, ?_⟩
    filter_upwards [hev_t, hbound] with t ⟨ht, hδ, hm1, hm2⟩ hbnd
    obtain ⟨ha, hb, ha'⟩ := thresh_mem_Icc_of_le_one hω ht hδ hm1 hm2 i j
    rw [hC.measureReal_Ioo_one_sub_copula hij ha' hb, one_mul,
      Real.norm_of_nonneg (sub_nonneg.mpr ((C i j).le_left ⟨_, ha'⟩ _))]
    exact (hbnd hij ha hb ha').2.trans (le_abs_self _)

private theorem sSup_pair_nonneg_and_le {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (E : Fin m → Fin m → Set Ω) (b : ℝ) (hb0 : 0 ≤ b)
    (hE : ∀ ⦃i j : Fin m⦄, i ≠ j → P.real (E i j) ≤ b) :
    0 ≤ sSup (Set.range fun q : {q : Fin m × Fin m // q.1 ≠ q.2} ↦ P.real (E q.1.1 q.1.2)) ∧
      sSup (Set.range fun q : {q : Fin m × Fin m // q.1 ≠ q.2} ↦ P.real (E q.1.1 q.1.2)) ≤ b := by
  by_cases hne : Nonempty {q : Fin m × Fin m // q.1 ≠ q.2}
  · have : Nonempty {q : Fin m × Fin m // q.1 ≠ q.2} := hne
    obtain ⟨q₀⟩ := hne
    refine ⟨measureReal_nonneg.trans (le_csSup ⟨1, ?_⟩ ⟨q₀, rfl⟩),
        csSup_le (Set.range_nonempty _) ?_⟩
    · rintro _ ⟨_, rfl⟩; exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
    · rintro _ ⟨⟨⟨i, j⟩, hij⟩, rfl⟩; exact hE hij
  · have : IsEmpty {q : Fin m × Fin m // q.1 ≠ q.2} := not_nonempty_iff.mp hne
    simp [Set.range_eq_empty, hb0]

theorem satisfiesCondD2_of_uniform_copula_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {γ : ℝ} {m : ℝ → ℕ}
    {ω : ∀ t, Fin (m t) → ℝ} {p : ∀ t, Fin (m t) → Ω → ℝ} {C : ∀ t, Fin (m t) → Fin (m t) → Copula}
    (hω : ∀ᶠ t in atTop, IsCctWeights (ω t))
    (hC : ∀ᶠ t in atTop, HasPairwiseCopulas P (p t) (C t))
    {δ B : ℝ → ℝ} (hδ_pos : ∀ᶠ t in atTop, 0 < δ t) (hδ_zero : Tendsto δ atTop (𝓝 0))
    (hδt : Tendsto (fun t ↦ δ t * t) atTop atTop)
    (hm_t : Tendsto (fun t : ℝ ↦ (m t : ℝ) / t) atTop (𝓝 0))
    (hm_δt : Tendsto (fun t : ℝ ↦ (m t : ℝ) / (δ t * t)) atTop (𝓝 0))
    (hB_nn : ∀ᶠ t in atTop, 0 ≤ B t)
    (hB : B =o[atTop] (fun t : ℝ ↦ 1 / t ^ (1 + γ)))
    (hbound : ∀ᶠ t in atTop, ∀ ⦃i j : Fin (m t)⦄, i ≠ j →
      ∀ (ha : ((ω t i / π) * ((m t : ℝ) / t)) ∈ Icc (0 : ℝ) 1)
        (hb : ((ω t j / π) * ((m t : ℝ) / (δ t * t))) ∈ Icc (0 : ℝ) 1)
        (ha' : ((ω t i / π) * ((m t : ℝ) / ((1 + δ t) * t))) ∈ Icc (0 : ℝ) 1),
        C t i j ⟨_, ha⟩ ⟨_, hb⟩ ≤ B t ∧
          ((ω t i / π) * ((m t : ℝ) / ((1 + δ t) * t))) -
            C t i j ⟨_, ha'⟩ ⟨1 - _, ⟨sub_nonneg.mpr hb.2, sub_le_self 1 hb.1⟩⟩ ≤ B t) :
    SatisfiesCondD2 P γ m ω p := by
  have hev_t : ∀ᶠ t in atTop, 0 < t ∧ 0 < δ t ∧
      (m t : ℝ) / t ≤ 1 ∧ (m t : ℝ) / (δ t * t) ≤ 1 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hδ_pos,
      hm_t.eventually (Iic_mem_nhds zero_lt_one),
      hm_δt.eventually (Iic_mem_nhds zero_lt_one)] with t ht hδ ht1 hδt1
    exact ⟨ht, hδ, ht1, hδt1⟩
  rw [satisfiesCondD2_def]
  refine ⟨δ, hδ_pos, hδ_zero, hδt, ?_, ?_⟩
  · refine Asymptotics.IsBigO.trans_isLittleO ?_ hB
    rw [Asymptotics.isBigO_iff]; refine ⟨1, ?_⟩
    filter_upwards [hev_t, hω, hC, hB_nn, hbound] with t ⟨ht, hδ, hm1, hm2⟩ hωt hCt hB0 hbnd
    by_cases hmt0 : m t = 0
    · have : IsEmpty {q : Fin (m t) × Fin (m t) // q.1 ≠ q.2} :=
        ⟨fun q ↦ Nat.not_lt_zero q.1.1.1 (hmt0 ▸ q.1.1.2)⟩
      simp [Set.range_eq_empty, Real.norm_of_nonneg hB0, hB0]
    · have : IsProbabilityMeasure P := (hCt.1 ⟨0, Nat.pos_of_ne_zero hmt0⟩).isProbabilityMeasure
      obtain ⟨hnn, hle⟩ := sSup_pair_nonneg_and_le _ (B t) hB0 fun i j hij ↦ by
        obtain ⟨ha, hb, ha'⟩ := thresh_mem_Icc_of_le_one hωt ht hδ hm1 hm2 i j
        rw [hCt.measureReal_Ioo_copula hij ha hb]; exact (hbnd hij ha hb ha').1
      rw [one_mul, Real.norm_of_nonneg hnn, Real.norm_of_nonneg hB0]; exact hle
  · refine Asymptotics.IsBigO.trans_isLittleO ?_ hB
    rw [Asymptotics.isBigO_iff]; refine ⟨1, ?_⟩
    filter_upwards [hev_t, hω, hC, hB_nn, hbound] with t ⟨ht, hδ, hm1, hm2⟩ hωt hCt hB0 hbnd
    by_cases hmt0 : m t = 0
    · have : IsEmpty {q : Fin (m t) × Fin (m t) // q.1 ≠ q.2} :=
        ⟨fun q ↦ Nat.not_lt_zero q.1.1.1 (hmt0 ▸ q.1.1.2)⟩
      simp [Set.range_eq_empty, Real.norm_of_nonneg hB0, hB0]
    · have : IsProbabilityMeasure P := (hCt.1 ⟨0, Nat.pos_of_ne_zero hmt0⟩).isProbabilityMeasure
      obtain ⟨hnn, hle⟩ := sSup_pair_nonneg_and_le _ (B t) hB0 fun i j hij ↦ by
        obtain ⟨ha, hb, ha'⟩ := thresh_mem_Icc_of_le_one hωt ht hδ hm1 hm2 i j
        rw [hCt.measureReal_Ioo_one_sub_copula hij ha' hb]; exact (hbnd hij ha hb ha').2
      rw [one_mul, Real.norm_of_nonneg hnn, Real.norm_of_nonneg hB0]; exact hle

theorem rpow_mul_self_eq {t α : ℝ} (ht : 0 < t) : t ^ α * t = t ^ (α + 1) := by
  conv_lhs => rhs; rw [← Real.rpow_one t]
  rw [← Real.rpow_add ht]

theorem tendsto_rpow_mul_self_atTop {α : ℝ} (h : 0 < α + 1) :
    Tendsto (fun t : ℝ ↦ t ^ α * t) atTop atTop :=
  (tendsto_rpow_atTop h).congr' (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; exact (rpow_mul_self_eq ht).symm)

theorem isLittleO_rpow_of_lt {α β : ℝ} (h : α < β) :
    (fun t : ℝ ↦ t ^ α) =o[atTop] (fun t : ℝ ↦ t ^ β) := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · refine (tendsto_rpow_neg_atTop (sub_pos.mpr h)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [← Real.rpow_sub ht, neg_sub]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht h0
    exact False.elim ((Real.rpow_pos_of_pos ht β).ne' h0)

theorem isLittleO_rpow_one_div {α β : ℝ} (h : α < -β) :
    (fun t : ℝ ↦ t ^ α) =o[atTop] (fun t : ℝ ↦ 1 / t ^ β) :=
  (isLittleO_rpow_of_lt h).congr' EventuallyEq.rfl (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; rw [Real.rpow_neg ht.le, one_div])

theorem tendsto_div_rpow_zero {m : ℝ → ℕ} {γ κ : ℝ}
    (hm : (fun t : ℝ ↦ (m t : ℝ)) =O[atTop] (fun t : ℝ ↦ t ^ (γ / 2))) (h : γ / 2 < κ) :
    Tendsto (fun t : ℝ ↦ (m t : ℝ) / t ^ κ) atTop (𝓝 0) := by
  have hstep : (fun t : ℝ ↦ (m t : ℝ) / t ^ κ) =O[atTop] (fun t : ℝ ↦ t ^ (γ / 2 - κ)) :=
    (hm.mul (isBigO_refl (fun t : ℝ ↦ (t ^ κ)⁻¹) atTop)).congr'
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _; rw [div_eq_mul_inv])
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
          rw [← Real.rpow_neg ht.le, ← Real.rpow_add ht]; ring_nf)
  exact (hstep.trans_isLittleO (by simpa using isLittleO_rpow_of_lt (sub_neg.mpr h))
    ).tendsto_div_nhds_zero.congr (fun _ ↦ div_one _)

theorem prod_thresh_le {m : ℕ} {ω : Fin m → ℝ} (hω : IsCctWeights ω)
    {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ) (i j : Fin m) :
    ((ω i / π) * ((m : ℝ) / t)) * ((ω j / π) * ((m : ℝ) / (δ * t))) ≤
      (m : ℝ) ^ 2 / (δ * t ^ 2) ∧
    ((ω i / π) * ((m : ℝ) / ((1 + δ) * t))) * ((ω j / π) * ((m : ℝ) / (δ * t))) ≤
      (m : ℝ) ^ 2 / (δ * t ^ 2) := by
  have hpi1 : (1 : ℝ) ≤ π := by linarith [Real.pi_gt_three]
  have hwi : ω i / π ≤ 1 := div_le_one_of_le₀ ((hω.le_one i).trans hpi1) pi_pos.le
  have hwj : ω j / π ≤ 1 := div_le_one_of_le₀ ((hω.le_one j).trans hpi1) pi_pos.le
  have hwi0 : 0 ≤ ω i / π := div_nonneg (hω.1 i) pi_pos.le
  have hwj0 : 0 ≤ ω j / π := div_nonneg (hω.1 j) pi_pos.le
  have ha : (ω i / π) * ((m : ℝ) / t) ≤ (m : ℝ) / t := mul_le_of_le_one_left (by positivity) hwi
  have ha' : (ω i / π) * ((m : ℝ) / ((1 + δ) * t)) ≤ (m : ℝ) / t :=
    (mul_le_mul hwi (div_le_div_of_nonneg_left (Nat.cast_nonneg m) ht (by nlinarith))
      (by positivity) zero_le_one).trans_eq (one_mul _)
  have hb : (ω j / π) * ((m : ℝ) / (δ * t)) ≤ (m : ℝ) / (δ * t) :=
    mul_le_of_le_one_left (by positivity) hwj
  have heq : ((m : ℝ) / t) * ((m : ℝ) / (δ * t)) = (m : ℝ) ^ 2 / (δ * t ^ 2) := by
    field_simp [ht.ne', hδ.ne']
  exact ⟨(mul_le_mul ha hb (by positivity) (by positivity)).trans_eq heq,
    (mul_le_mul ha' hb (by positivity) (by positivity)).trans_eq heq⟩

theorem prod_thresh_uniform_le {m : ℕ} {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ) (i j : Fin m) :
    ((uniformCctWeights m i / π) * ((m : ℝ) / t)) *
        ((uniformCctWeights m j / π) * ((m : ℝ) / (δ * t))) ≤ 1 / (δ * t ^ 2) ∧
    ((uniformCctWeights m i / π) * ((m : ℝ) / ((1 + δ) * t))) *
        ((uniformCctWeights m j / π) * ((m : ℝ) / (δ * t))) ≤ 1 / (δ * t ^ 2) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos i).ne'
  have hpi1 : (1 : ℝ) ≤ π := by linarith [Real.pi_gt_three]
  have h1 : (uniformCctWeights m i / π) * ((m : ℝ) / t) = 1 / (π * t) := by
    simp only [uniformCctWeights_apply]; field_simp [hm_ne, pi_ne_zero, ht.ne']
  have h2 : (uniformCctWeights m j / π) * ((m : ℝ) / (δ * t)) = 1 / (π * (δ * t)) := by
    simp only [uniformCctWeights_apply]; field_simp [hm_ne, pi_ne_zero, hδ.ne', ht.ne']
  have h3 : (uniformCctWeights m i / π) * ((m : ℝ) / ((1 + δ) * t)) =
      1 / (π * ((1 + δ) * t)) := by
    simp only [uniformCctWeights_apply]
    field_simp [hm_ne, pi_ne_zero, ht.ne', (show 1 + δ ≠ 0 by linarith)]
  have hb1 : 1 / (π * t) ≤ 1 / t :=
    div_le_div_of_nonneg_left zero_le_one ht (le_mul_of_one_le_left ht.le hpi1)
  have hb2 : 1 / (π * (δ * t)) ≤ 1 / (δ * t) :=
    div_le_div_of_nonneg_left zero_le_one (mul_pos hδ ht)
      (le_mul_of_one_le_left (mul_pos hδ ht).le hpi1)
  have hb3 : 1 / (π * ((1 + δ) * t)) ≤ 1 / t := by
    have h1δ : 1 ≤ (1 + δ) := by linarith
    have hmul : t ≤ π * ((1 + δ) * t) :=
      calc t ≤ (1 + δ) * t := le_mul_of_one_le_left ht.le h1δ
        _ ≤ π * ((1 + δ) * t) := le_mul_of_one_le_left (by positivity) hpi1
    exact div_le_div_of_nonneg_left zero_le_one ht hmul
  have heq : (1 / t) * (1 / (δ * t)) = 1 / (δ * t ^ 2) := by field_simp [ht.ne', hδ.ne']
  rw [h1, h2, h3]
  exact ⟨(mul_le_mul hb1 hb2 (by positivity) (by positivity)).trans_eq heq,
    (mul_le_mul hb3 hb2 (by positivity) (by positivity)).trans_eq heq⟩

theorem satisfiesCondD1_of_sq_div_bound {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ω : Fin m → ℝ} {p : Fin m → Ω → ℝ} {C : Fin m → Fin m → Copula}
    (hω : IsCctWeights ω) (hC : HasPairwiseCopulas P p C) {c : ℝ}
    (hbound : ∀ᶠ t in atTop, ∀ ⦃i j : Fin m⦄, i ≠ j →
      ∀ (ha : ((ω i / π) * ((m : ℝ) / t)) ∈ Icc (0 : ℝ) 1)
        (hb : ((ω j / π) * ((m : ℝ) / (t ^ (-(1 / 2 : ℝ)) * t))) ∈ Icc (0 : ℝ) 1)
        (ha' : ((ω i / π) * ((m : ℝ) / ((1 + t ^ (-(1 / 2 : ℝ))) * t))) ∈ Icc (0 : ℝ) 1),
        C i j ⟨_, ha⟩ ⟨_, hb⟩ ≤ c * ((m : ℝ) ^ 2 / (t ^ (-(1 / 2 : ℝ)) * t ^ 2)) ∧
          ((ω i / π) * ((m : ℝ) / ((1 + t ^ (-(1 / 2 : ℝ))) * t))) -
            C i j ⟨_, ha'⟩ ⟨1 - _, ⟨sub_nonneg.mpr hb.2, sub_le_self 1 hb.1⟩⟩ ≤
              c * ((m : ℝ) ^ 2 / (t ^ (-(1 / 2 : ℝ)) * t ^ 2))) :
    SatisfiesCondD1 P ω p := by
  have ho : (fun t : ℝ ↦ c * ((m : ℝ) ^ 2 / (t ^ (-(1 / 2 : ℝ)) * t ^ 2))) =o[atTop]
      (fun t : ℝ ↦ 1 / t) := by
    refine ((isLittleO_rpow_one_div (by norm_num : -(3 / 2 : ℝ) < -1)).const_mul_left
      (c * (m : ℝ) ^ 2)).congr' ?_ (by simp)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have h1 : t ^ (-(1 / 2 : ℝ)) * t ^ 2 = t ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht]; norm_num
    rw [h1, Real.rpow_neg ht.le, ← div_eq_mul_inv]; ring
  refine satisfiesCondD1_of_uniform_copula_bound hω hC
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; exact Real.rpow_pos_of_pos ht _)
    (tendsto_rpow_neg_atTop (by norm_num))
    (tendsto_rpow_mul_self_atTop (by norm_num)) ho hbound

private theorem isLittleO_sq_div_rpow {c γ : ℝ} (hc : 0 ≤ c) (hγ_half : γ < 1 / 2)
    {m : ℝ → ℕ} (hm : (fun t : ℝ ↦ (m t : ℝ)) =O[atTop] (fun t : ℝ ↦ t ^ (γ / 2))) :
    (fun t : ℝ ↦ c * ((m t : ℝ) ^ 2 / (t ^ (γ - 1 / 2) * t ^ 2))) =o[atTop]
      (fun t : ℝ ↦ 1 / t ^ (1 + γ)) := by
  obtain ⟨C, hC_pos, hC_bound⟩ := hm.exists_pos
  have hbig : (fun t : ℝ ↦ c * ((m t : ℝ) ^ 2 / (t ^ (γ - 1 / 2) * t ^ 2))) =O[atTop]
      (fun t : ℝ ↦ t ^ (-(3 / 2 : ℝ))) := by
    refine Asymptotics.IsBigO.of_bound (c * C ^ 2) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hC_bound.bound] with t ht hmt
    have hmt' : (m t : ℝ) ≤ C * t ^ (γ / 2) := by
      rwa [Real.norm_of_nonneg (Nat.cast_nonneg _),
        Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)] at hmt
    have hsq : (m t : ℝ) ^ 2 ≤ C ^ 2 * t ^ γ := by
      have hm0 : (0 : ℝ) ≤ m t := Nat.cast_nonneg _
      have hr0 : 0 ≤ C * t ^ (γ / 2) := mul_nonneg hC_pos.le (Real.rpow_nonneg ht.le _)
      calc (m t : ℝ) ^ 2 ≤ (C * t ^ (γ / 2)) ^ 2 := sq_le_sq' (by linarith) hmt'
        _ = C ^ 2 * t ^ γ := by
            rw [mul_pow, ← Real.rpow_natCast (t ^ (γ / 2)) 2, ← Real.rpow_mul ht.le]; norm_num
    have hden : t ^ (γ - 1 / 2) * t ^ 2 = t ^ (γ + 3 / 2) := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht, Nat.cast_ofNat,
        show (γ - 1 / 2 : ℝ) + (2 : ℝ) = γ + 3 / 2 by ring]
    have hpow_eq : t ^ γ / t ^ (γ + 3 / 2) = t ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_sub ht, show γ - (γ + 3 / 2) = -(3 / 2 : ℝ) by ring]
    have hden_pos : 0 < t ^ (γ - 1 / 2) * t ^ 2 :=
      mul_pos (Real.rpow_pos_of_pos ht _) (sq_pos_of_pos ht)
    have hB_nonneg : 0 ≤ c * ((m t : ℝ) ^ 2 / (t ^ (γ - 1 / 2) * t ^ 2)) :=
      mul_nonneg hc (div_nonneg (sq_nonneg _) hden_pos.le)
    rw [Real.norm_of_nonneg hB_nonneg, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
    calc c * ((m t : ℝ) ^ 2 / (t ^ (γ - 1 / 2) * t ^ 2))
        ≤ c * ((C ^ 2 * t ^ γ) / t ^ (γ + 3 / 2)) := by
          rw [hden]
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hsq (Real.rpow_pos_of_pos ht _).le) hc
      _ = c * C ^ 2 * (t ^ γ / t ^ (γ + 3 / 2)) := by ring
      _ = c * C ^ 2 * t ^ (-(3 / 2 : ℝ)) := by rw [hpow_eq]
  exact hbig.trans_isLittleO (isLittleO_rpow_one_div (by linarith))

private theorem satisfiesCondD2_of_explicit_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {γ : ℝ} {m : ℝ → ℕ}
    {ω : ∀ t, Fin (m t) → ℝ} {p : ∀ t, Fin (m t) → Ω → ℝ} {C : ∀ t, Fin (m t) → Fin (m t) → Copula}
    {δ B : ℝ → ℝ}
    (hω : ∀ᶠ t in atTop, IsCctWeights (ω t))
    (hC : ∀ᶠ t in atTop, HasPairwiseCopulas P (p t) (C t))
    (hδ_pos : ∀ᶠ t in atTop, 0 < δ t) (hδ_zero : Tendsto δ atTop (𝓝 0))
    (hδt : Tendsto (fun t ↦ δ t * t) atTop atTop)
    (hm_t : Tendsto (fun t : ℝ ↦ (m t : ℝ) / t) atTop (𝓝 0))
    (hm_δt : Tendsto (fun t : ℝ ↦ (m t : ℝ) / (δ t * t)) atTop (𝓝 0))
    (hB_nn : ∀ᶠ t in atTop, 0 ≤ B t)
    (hB : B =o[atTop] (fun t : ℝ ↦ 1 / t ^ (1 + γ)))
    (hbound : ∀ᶠ t in atTop, ∀ ⦃i j : Fin (m t)⦄, i ≠ j →
      ∀ (ha : ((ω t i / π) * ((m t : ℝ) / t)) ∈ Icc (0 : ℝ) 1)
        (hb : ((ω t j / π) * ((m t : ℝ) / (δ t * t))) ∈ Icc (0 : ℝ) 1)
        (ha' : ((ω t i / π) * ((m t : ℝ) / ((1 + δ t) * t))) ∈ Icc (0 : ℝ) 1),
        C t i j ⟨_, ha⟩ ⟨_, hb⟩ ≤ B t ∧
          ((ω t i / π) * ((m t : ℝ) / ((1 + δ t) * t))) -
            C t i j ⟨_, ha'⟩ ⟨1 - _, ⟨sub_nonneg.mpr hb.2, sub_le_self 1 hb.1⟩⟩ ≤ B t) :
    SatisfiesCondD2 P γ m ω p :=
  satisfiesCondD2_of_uniform_copula_bound hω hC hδ_pos hδ_zero hδt hm_t hm_δt hB_nn hB hbound

theorem satisfiesCondD2_of_sq_div_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {γ c : ℝ} {m : ℝ → ℕ}
    {ω : ∀ t, Fin (m t) → ℝ} {p : ∀ t, Fin (m t) → Ω → ℝ} {C : ∀ t, Fin (m t) → Fin (m t) → Copula}
    (hc : 0 ≤ c) (_hγ0 : 0 < γ) (hγ_half : γ < 1 / 2)
    (hm : (fun t : ℝ ↦ (m t : ℝ)) =O[atTop] (fun t : ℝ ↦ t ^ (γ / 2)))
    (hω : ∀ᶠ t in atTop, IsCctWeights (ω t))
    (hC : ∀ᶠ t in atTop, HasPairwiseCopulas P (p t) (C t))
    (hbound : ∀ᶠ t in atTop, ∀ ⦃i j : Fin (m t)⦄, i ≠ j →
      ∀ (ha : ((ω t i / π) * ((m t : ℝ) / t)) ∈ Icc (0 : ℝ) 1)
        (hb : ((ω t j / π) * ((m t : ℝ) / (t ^ (γ - 1 / 2) * t))) ∈ Icc (0 : ℝ) 1)
        (ha' : ((ω t i / π) * ((m t : ℝ) / ((1 + t ^ (γ - 1 / 2)) * t))) ∈ Icc (0 : ℝ) 1),
        C t i j ⟨_, ha⟩ ⟨_, hb⟩ ≤ c * ((m t : ℝ) ^ 2 / (t ^ (γ - 1 / 2) * t ^ 2)) ∧
          ((ω t i / π) * ((m t : ℝ) / ((1 + t ^ (γ - 1 / 2)) * t))) -
            C t i j ⟨_, ha'⟩ ⟨1 - _, ⟨sub_nonneg.mpr hb.2, sub_le_self 1 hb.1⟩⟩ ≤
              c * ((m t : ℝ) ^ 2 / (t ^ (γ - 1 / 2) * t ^ 2))) :
    SatisfiesCondD2 P γ m ω p := by
  have hδ_pos : ∀ᶠ t : ℝ in atTop, 0 < t ^ (γ - 1 / 2) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; exact Real.rpow_pos_of_pos ht _
  have hδ_zero : Tendsto (fun t : ℝ ↦ t ^ (γ - 1 / 2)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < 1 / 2 - γ)).congr (fun _ ↦ by congr 1; ring)
  have hδt : Tendsto (fun t : ℝ ↦ t ^ (γ - 1 / 2) * t) atTop atTop :=
    tendsto_rpow_mul_self_atTop (by linarith)
  have hm_t : Tendsto (fun t : ℝ ↦ (m t : ℝ) / t) atTop (𝓝 0) :=
    (tendsto_div_rpow_zero hm (by linarith : γ / 2 < 1)).congr (fun _ ↦ by rw [Real.rpow_one])
  have hm_δt : Tendsto (fun t : ℝ ↦ (m t : ℝ) / (t ^ (γ - 1 / 2) * t)) atTop (𝓝 0) :=
    (tendsto_div_rpow_zero hm (by linarith : γ / 2 < γ + 1 / 2)).congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [rpow_mul_self_eq ht, show γ - 1 / 2 + 1 = γ + 1 / 2 by ring])
  have hB_nn : ∀ᶠ t in atTop, 0 ≤ c * ((m t : ℝ) ^ 2 / (t ^ (γ - 1 / 2) * t ^ 2)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact mul_nonneg hc (div_nonneg (sq_nonneg _)
      (mul_pos (Real.rpow_pos_of_pos ht _) (sq_pos_of_pos ht)).le)
  exact satisfiesCondD2_of_explicit_bound hω hC hδ_pos hδ_zero hδt hm_t hm_δt hB_nn
    (isLittleO_sq_div_rpow hc hγ_half hm) hbound

private theorem isLittleO_inv_rpow {c γ : ℝ} (hγ1 : γ < 1) :
    (fun t : ℝ ↦ c * (1 / (t ^ ((γ - 1) / 2) * t ^ 2))) =o[atTop]
      (fun t : ℝ ↦ 1 / t ^ (1 + γ)) := by
  refine ((isLittleO_rpow_one_div (by linarith : -((3 + γ) / 2) < -(1 + γ))).const_mul_left
    c).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hden : t ^ ((γ - 1) / 2) * t ^ 2 = t ^ ((3 + γ) / 2) := by
    rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht, Nat.cast_ofNat,
      show (γ - 1) / 2 + (2 : ℝ) = (3 + γ) / 2 by ring]
  rw [hden, one_div, ← Real.rpow_neg ht.le]

theorem satisfiesCondD2_uniform_of_inv_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {γ c : ℝ} {m : ℝ → ℕ}
    {p : ∀ t, Fin (m t) → Ω → ℝ} {C : ∀ t, Fin (m t) → Fin (m t) → Copula}
    (hc : 0 ≤ c) (_hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hm_pos : ∀ᶠ t in atTop, 0 < m t)
    (hm : (fun t : ℝ ↦ (m t : ℝ)) =O[atTop] (fun t : ℝ ↦ t ^ (γ / 2)))
    (hC : ∀ᶠ t in atTop, HasPairwiseCopulas P (p t) (C t))
    (hbound : ∀ᶠ t in atTop, ∀ ⦃i j : Fin (m t)⦄, i ≠ j →
      ∀ (ha : ((uniformCctWeights (m t) i / π) * ((m t : ℝ) / t)) ∈ Icc (0 : ℝ) 1)
        (hb : ((uniformCctWeights (m t) j / π) * ((m t : ℝ) / (t ^ ((γ - 1) / 2) * t))) ∈
          Icc (0 : ℝ) 1)
        (ha' : ((uniformCctWeights (m t) i / π) * ((m t : ℝ) / ((1 + t ^ ((γ - 1) / 2)) * t))) ∈
          Icc (0 : ℝ) 1),
        C t i j ⟨_, ha⟩ ⟨_, hb⟩ ≤ c * (1 / (t ^ ((γ - 1) / 2) * t ^ 2)) ∧
          ((uniformCctWeights (m t) i / π) * ((m t : ℝ) / ((1 + t ^ ((γ - 1) / 2)) * t))) -
            C t i j ⟨_, ha'⟩ ⟨1 - _, ⟨sub_nonneg.mpr hb.2, sub_le_self 1 hb.1⟩⟩ ≤
              c * (1 / (t ^ ((γ - 1) / 2) * t ^ 2))) :
    SatisfiesCondD2 P γ m (fun t ↦ uniformCctWeights (m t)) p := by
  have hω : ∀ᶠ t in atTop, IsCctWeights (uniformCctWeights (m t)) := by
    filter_upwards [hm_pos] with t hmt
    have : NeZero (m t) := ⟨hmt.ne'⟩
    exact (isPosCctWeights_uniformCctWeights (m t)).isCctWeights
  have hδ_pos : ∀ᶠ t : ℝ in atTop, 0 < t ^ ((γ - 1) / 2) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; exact Real.rpow_pos_of_pos ht _
  have hδ_zero : Tendsto (fun t : ℝ ↦ t ^ ((γ - 1) / 2)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < (1 - γ) / 2)).congr (fun _ ↦ by congr 1; ring)
  have hδt : Tendsto (fun t : ℝ ↦ t ^ ((γ - 1) / 2) * t) atTop atTop :=
    tendsto_rpow_mul_self_atTop (by linarith)
  have hm_t : Tendsto (fun t : ℝ ↦ (m t : ℝ) / t) atTop (𝓝 0) :=
    (tendsto_div_rpow_zero hm (by linarith : γ / 2 < 1)).congr (fun _ ↦ by rw [Real.rpow_one])
  have hm_δt : Tendsto (fun t : ℝ ↦ (m t : ℝ) / (t ^ ((γ - 1) / 2) * t)) atTop (𝓝 0) :=
    (tendsto_div_rpow_zero hm (by linarith : γ / 2 < (γ + 1) / 2)).congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [rpow_mul_self_eq ht, show (γ - 1) / 2 + 1 = (γ + 1) / 2 by ring])
  have hB_nn : ∀ᶠ t in atTop, 0 ≤ c * (1 / (t ^ ((γ - 1) / 2) * t ^ 2)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact mul_nonneg hc (one_div_nonneg.mpr
      (mul_pos (Real.rpow_pos_of_pos ht _) (sq_pos_of_pos ht)).le)
  exact satisfiesCondD2_of_explicit_bound hω hC hδ_pos hδ_zero hδt hm_t hm_δt hB_nn
    (isLittleO_inv_rpow hγ1) hbound

end Papers.arxiv_2107_06040
