module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Song Liu, "Estimating the Arc Length of the
   Optimal ROC Curve and Lower Bounding the Maximal AUC", arXiv:2110.09651v3,
   https://arxiv.org/abs/2110.09651. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2110_09651.AucOptimalMixture
public import Papers.arxiv_2110_09651.RkhsConcentration

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Section 6.3 Squared AUC Surrogate Variance-Mean Decomposition (`\label{eq.ying}`)

Formalization of Section 6.3 Eq. (15) (`\label{eq.ying}`, lines 952–957) of Song Liu, *Estimating
the Arc Length of the Optimal ROC Curve and Lower Bounding the Maximal AUC* (`arXiv:2110.09651v3`,
`neurips_2022.tex`):

* **Population decomposition (`\label{eq.ying}`)**:
  - `yingSquaredSurrogatePopObj`: `1 + Var_{P_+}[⟪v, x⟫] + Var_{P_-}[⟪v, x⟫] +`
    `2 ⟪v, 𝔼_{P_-}[x] - 𝔼_{P_+}[x]⟫ + ⟪v, 𝔼_{P_-}[x] - 𝔼_{P_+}[x]⟫^2`.
  - `yingSquaredSurrogatePopObj_eq_prod_integral`: exact identity equating the product expectation
    `𝔼[(1 - (⟪v, x₊⟫ - ⟪v, x₋⟫))^2]` to `yingSquaredSurrogatePopObj`.
  - `one_sub_yingSquaredSurrogatePopObj_le_distributionalAuc`: AUC lower bound
    `1 - yingSquaredSurrogatePopObj PPos PNeg v ≤ distributionalAuc`.
* **Empirical estimator unbiasedness**:
  - `empiricalYingNegSurrogate`, `integral_sampleProdMeasure_empiricalYingNegSurrogate`: proof
    that the negative empirical pairwise squared objective is an unbiased estimate of
    `yingSquaredSurrogatePopObj` under `sampleProdMeasure PPos PNeg nPos nNeg`.
* **Concrete witness**:
  - `gaussian_yingSquaredSurrogate_witness`: `gaussianReal 1 1` vs `gaussianReal (-1) 1` at
    `v = 1 / 3` giving exact objective `1 / 3` and `2 / 3 ≤ distributionalAuc`.

## Main declarations

* `yingSquaredSurrogatePopObj`, `yingSquaredSurrogatePopObj_def`,
  `yingSquaredSurrogatePopObj_eq_prod_integral`,
  `one_sub_yingSquaredSurrogatePopObj_le_distributionalAuc`,
  `empiricalYingNegSurrogate`, `empiricalYingNegSurrogate_def`, `empiricalYingNegSurrogate_apply`,
  `integral_sampleProdMeasure_empiricalYingNegSurrogate`,
  `gaussian_yingSquaredSurrogate_witness`.

## Source correspondence

Anchored to `neurips_2022.tex` (`arXiv:2110.09651v3`):
* Section 6.3 (`\label{eq.ying}`): lines 952–957.

## Formalization notes

None.
-/

@[expose] public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal BigOperators

namespace Papers.arxiv_2110_09651

/-! ### Section 6.3 (`eq.ying`): Ying et al. Squared AUC Surrogate Decomposition -/

section YingSquaredSurrogate

/-- Population negative squared AUC surrogate objective from Section 6.3 Eq. (15)
(`\label{eq.ying}`):
`1 + Var_{P_+}[⟪v, x⟫] + Var_{P_-}[⟪v, x⟫] + 2 ⟪v, 𝔼_{P_-}[x] - 𝔼_{P_+}[x]⟫ +`
`⟪v, 𝔼_{P_-}[x] - 𝔼_{P_+}[x]⟫^2`. -/
noncomputable def yingSquaredSurrogatePopObj {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] (PPos PNeg : Measure H) (v : H) : ℝ :=
  1 + Var[fun x ↦ ⟪v, x⟫_ℝ; PPos] + Var[fun x ↦ ⟪v, x⟫_ℝ; PNeg] +
    2 * ⟪v, (∫ x, x ∂PNeg) - (∫ x, x ∂PPos)⟫_ℝ +
    ⟪v, (∫ x, x ∂PNeg) - (∫ x, x ∂PPos)⟫_ℝ ^ 2

/-- Unfolding identity for `yingSquaredSurrogatePopObj`. -/
theorem yingSquaredSurrogatePopObj_def {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] (PPos PNeg : Measure H) (v : H) :
    yingSquaredSurrogatePopObj PPos PNeg v =
      1 + Var[fun x ↦ ⟪v, x⟫_ℝ; PPos] + Var[fun x ↦ ⟪v, x⟫_ℝ; PNeg] +
        2 * ⟪v, (∫ x, x ∂PNeg) - (∫ x, x ∂PPos)⟫_ℝ +
        ⟪v, (∫ x, x ∂PNeg) - (∫ x, x ∂PPos)⟫_ℝ ^ 2 := rfl

/-- **Eq. (15) exact product expectation identity (`\label{eq.ying}`)**: for probability laws
`PPos, PNeg` on `H` with integrable means and square-integrable scalar projections `⟪v, ·⟫`,
`∫ p : H × H, (1 - (⟪v, p.1⟫ - ⟪v, p.2⟫)) ^ 2 ∂(PPos.prod PNeg) =`
`yingSquaredSurrogatePopObj PPos PNeg v`. -/
theorem yingSquaredSurrogatePopObj_eq_prod_integral {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H]
    {PPos PNeg : Measure H} [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg] {v : H}
    (hIntPos : Integrable id PPos) (hIntNeg : Integrable id PNeg)
    (hMemPos : MemLp (fun x : H ↦ ⟪v, x⟫_ℝ) 2 PPos)
    (hMemNeg : MemLp (fun x : H ↦ ⟪v, x⟫_ℝ) 2 PNeg) :
    ∫ p : H × H, (1 - (⟪v, p.1⟫_ℝ - ⟪v, p.2⟫_ℝ)) ^ 2 ∂(PPos.prod PNeg) =
      yingSquaredSurrogatePopObj PPos PNeg v := by
  let A : H → ℝ := fun x ↦ ⟪v, x⟫_ℝ
  let μPos : H := ∫ x, x ∂PPos
  let μNeg : H := ∫ x, x ∂PNeg
  let mPos : ℝ := ∫ x, A x ∂PPos
  let mNeg : ℝ := ∫ x, A x ∂PNeg
  have hmPos_eq : mPos = ⟪v, μPos⟫_ℝ := by
    simpa [mPos, μPos, A] using (innerSL ℝ v).integral_comp_comm hIntPos
  have hmNeg_eq : mNeg = ⟪v, μNeg⟫_ℝ := by
    simpa [mNeg, μNeg, A] using (innerSL ℝ v).integral_comp_comm hIntNeg
  have hA1 : Integrable (fun x ↦ A x - mPos) PPos :=
    (hMemPos.integrable one_le_two).sub (integrable_const mPos)
  have hA2 : Integrable (fun y ↦ A y - mNeg) PNeg :=
    (hMemNeg.integrable one_le_two).sub (integrable_const mNeg)
  have hA1_sq : Integrable (fun x ↦ (A x - mPos) ^ 2) PPos :=
    (hMemPos.sub (memLp_const mPos)).integrable_sq
  have hA2_sq : Integrable (fun y ↦ (A y - mNeg) ^ 2) PNeg :=
    (hMemNeg.sub (memLp_const mNeg)).integrable_sq
  let c : ℝ := 1 + (mNeg - mPos)
  have hexp : ∀ p : H × H, (1 - (⟪v, p.1⟫_ℝ - ⟪v, p.2⟫_ℝ)) ^ 2 =
      ((A p.1 - mPos) ^ 2 + (A p.2 - mNeg) ^ 2 + c ^ 2) -
        2 * ((A p.1 - mPos) * (A p.2 - mNeg)) -
        2 * c * (A p.1 - mPos) + 2 * c * (A p.2 - mNeg) := fun p ↦ by
    dsimp [c, A]; ring
  simp_rw [hexp]
  have h1 : Integrable (fun p : H × H ↦ (A p.1 - mPos) ^ 2) (PPos.prod PNeg) :=
    hA1_sq.comp_fst PNeg
  have h2 : Integrable (fun p : H × H ↦ (A p.2 - mNeg) ^ 2) (PPos.prod PNeg) :=
    hA2_sq.comp_snd PPos
  have h3 : Integrable (fun _ : H × H ↦ c ^ 2) (PPos.prod PNeg) := integrable_const _
  have h4 : Integrable
      (fun p : H × H ↦ 2 * ((A p.1 - mPos) * (A p.2 - mNeg))) (PPos.prod PNeg) :=
    (hA1.mul_prod hA2).const_mul 2
  have h5 : Integrable (fun p : H × H ↦ 2 * c * (A p.1 - mPos)) (PPos.prod PNeg) :=
    (hA1.comp_fst PNeg).const_mul (2 * c)
  have h6 : Integrable (fun p : H × H ↦ 2 * c * (A p.2 - mNeg)) (PPos.prod PNeg) :=
    (hA2.comp_snd PPos).const_mul (2 * c)
  have hz1 : ∫ x, A x - mPos ∂PPos = 0 := by
    rw [integral_sub (hMemPos.integrable one_le_two) (integrable_const mPos), integral_const,
      probReal_univ, smul_eq_mul, one_mul, sub_self]
  have hz2 : ∫ y, A y - mNeg ∂PNeg = 0 := by
    rw [integral_sub (hMemNeg.integrable one_le_two) (integrable_const mNeg), integral_const,
      probReal_univ, smul_eq_mul, one_mul, sub_self]
  have hi4 : ∫ p : H × H, 2 * ((A p.1 - mPos) * (A p.2 - mNeg)) ∂(PPos.prod PNeg) = 0 := by
    rw [integral_const_mul, integral_prod_mul (fun x ↦ A x - mPos) (fun y ↦ A y - mNeg),
      hz1, hz2, mul_zero, mul_zero]
  have hi5 : ∫ p : H × H, 2 * c * (A p.1 - mPos) ∂(PPos.prod PNeg) = 0 := by
    rw [integral_const_mul, integral_fun_fst (fun x ↦ A x - mPos), probReal_univ, smul_eq_mul,
      one_mul, hz1, mul_zero]
  have hi6 : ∫ p : H × H, 2 * c * (A p.2 - mNeg) ∂(PPos.prod PNeg) = 0 := by
    rw [integral_const_mul, integral_fun_snd (fun y ↦ A y - mNeg), probReal_univ, smul_eq_mul,
      one_mul, hz2, mul_zero]
  have hi1 : ∫ p : H × H, (A p.1 - mPos) ^ 2 ∂(PPos.prod PNeg) = Var[A; PPos] := by
    rw [integral_fun_fst (fun x ↦ (A x - mPos) ^ 2), probReal_univ, smul_eq_mul, one_mul,
      variance_eq_integral hMemPos.aemeasurable]
  have hi2 : ∫ p : H × H, (A p.2 - mNeg) ^ 2 ∂(PPos.prod PNeg) = Var[A; PNeg] := by
    rw [integral_fun_snd (fun y ↦ (A y - mNeg) ^ 2), probReal_univ, smul_eq_mul, one_mul,
      variance_eq_integral hMemNeg.aemeasurable]
  have hi3 : ∫ _ : H × H, c ^ 2 ∂(PPos.prod PNeg) = c ^ 2 := by simp
  have h12 : Integrable (fun p : H × H ↦ (A p.1 - mPos) ^ 2 + (A p.2 - mNeg) ^ 2)
      (PPos.prod PNeg) := h1.add h2
  have h123 : Integrable (fun p : H × H ↦ (A p.1 - mPos) ^ 2 + (A p.2 - mNeg) ^ 2 + c ^ 2)
      (PPos.prod PNeg) := h12.add h3
  have h1234 : Integrable (fun p : H × H ↦
      ((A p.1 - mPos) ^ 2 + (A p.2 - mNeg) ^ 2 + c ^ 2) - 2 * ((A p.1 - mPos) * (A p.2 - mNeg)))
      (PPos.prod PNeg) := h123.sub h4
  have h12345 : Integrable (fun p : H × H ↦
      ((A p.1 - mPos) ^ 2 + (A p.2 - mNeg) ^ 2 + c ^ 2) - 2 * ((A p.1 - mPos) * (A p.2 - mNeg)) -
        2 * c * (A p.1 - mPos)) (PPos.prod PNeg) := h1234.sub h5
  rw [integral_add h12345 h6, integral_sub h1234 h5, integral_sub h123 h4, integral_add h12 h3,
    integral_add h1 h2, hi1, hi2, hi3, hi4, hi5, hi6]
  have hc_sub : mNeg - mPos = ⟪v, μNeg - μPos⟫_ℝ := by rw [hmNeg_eq, hmPos_eq, inner_sub_right]
  rw [yingSquaredSurrogatePopObj_def]
  change Var[A; PPos] + Var[A; PNeg] + (1 + (mNeg - mPos)) ^ 2 - 0 - 0 + 0 = _
  rw [hc_sub]; ring

/-- Lower bounding `distributionalAuc` via Eq. (15):
`1 - yingSquaredSurrogatePopObj PPos PNeg v ≤`
`distributionalAuc (PPos.map ⟪v, ·⟫) (PNeg.map ⟪v, ·⟫)`. -/
theorem one_sub_yingSquaredSurrogatePopObj_le_distributionalAuc {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
    {PPos PNeg : Measure H} [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg] {v : H}
    (hIntPos : Integrable id PPos) (hIntNeg : Integrable id PNeg)
    (hMemPos : MemLp (fun x : H ↦ ⟪v, x⟫_ℝ) 2 PPos)
    (hMemNeg : MemLp (fun x : H ↦ ⟪v, x⟫_ℝ) 2 PNeg) :
    1 - yingSquaredSurrogatePopObj PPos PNeg v ≤
      distributionalAuc (PPos.map (fun x : H ↦ ⟪v, x⟫_ℝ)) (PNeg.map (fun x : H ↦ ⟪v, x⟫_ℝ)) := by
  have hint : Integrable (fun p : H × H ↦ (1 - (⟪v, p.1⟫_ℝ - ⟪v, p.2⟫_ℝ)) ^ 2)
      (PPos.prod PNeg) := by
    have h1 : MemLp (fun p : H × H ↦ ⟪v, p.1⟫_ℝ) 2 (PPos.prod PNeg) := hMemPos.comp_fst PNeg
    have h2 : MemLp (fun p : H × H ↦ ⟪v, p.2⟫_ℝ) 2 (PPos.prod PNeg) := hMemNeg.comp_snd PPos
    exact ((memLp_const (1 : ℝ)).sub (h1.sub h2)).integrable_sq
  have hsq_int : Integrable (fun p : H × H ↦ sqRocSurrogate ⟪v, p.1⟫_ℝ ⟪v, p.2⟫_ℝ)
      (PPos.prod PNeg) := by
    simp_rw [sqRocSurrogate_apply]; exact (integrable_const (1 : ℝ)).sub hint
  rw [← yingSquaredSurrogatePopObj_eq_prod_integral hIntPos hIntNeg hMemPos hMemNeg]
  have hsub : 1 - ∫ p : H × H, (1 - (⟪v, p.1⟫_ℝ - ⟪v, p.2⟫_ℝ)) ^ 2 ∂(PPos.prod PNeg) =
      ∫ p : H × H, sqRocSurrogate ⟪v, p.1⟫_ℝ ⟪v, p.2⟫_ℝ ∂(PPos.prod PNeg) := by
    simp_rw [sqRocSurrogate_apply]
    rw [integral_sub (integrable_const (1 : ℝ)) hint, integral_const, probReal_univ, smul_eq_mul,
      mul_one]
  rw [hsub]
  have hm_v : Measurable (fun x : H ↦ ⟪v, x⟫_ℝ) :=
    (continuous_const.inner continuous_id).measurable
  exact distributionalAuc_lowerbound_of_le_rocIndicator PPos PNeg sqRocSurrogate
    sqRocSurrogate_le_rocIndicator hm_v hsq_int

/-- Empirical negative squared AUC objective over linear scores `(⟪v, xPos i⟫, ⟪v, xNeg j⟫)` from
Section 6.3 (`neurips_2022.tex` line 952). -/
noncomputable def empiricalYingNegSurrogate {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {nPos nNeg : ℕ} (v : H) (xPos : Fin nPos → H)
    (xNeg : Fin nNeg → H) : ℝ :=
  ((nPos : ℝ) * (nNeg : ℝ))⁻¹ *
    ∑ i : Fin nPos, ∑ j : Fin nNeg, (1 - (⟪v, xPos i⟫_ℝ - ⟪v, xNeg j⟫_ℝ)) ^ 2

/-- Function-level unfolding of `empiricalYingNegSurrogate`. -/
theorem empiricalYingNegSurrogate_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {nPos nNeg : ℕ} (v : H) :
    empiricalYingNegSurrogate (nPos := nPos) (nNeg := nNeg) v = fun xPos xNeg ↦
      ((nPos : ℝ) * (nNeg : ℝ))⁻¹ *
        ∑ i : Fin nPos, ∑ j : Fin nNeg, (1 - (⟪v, xPos i⟫_ℝ - ⟪v, xNeg j⟫_ℝ)) ^ 2 := rfl

/-- Pointwise evaluation of `empiricalYingNegSurrogate`. -/
@[simp, grind =]
theorem empiricalYingNegSurrogate_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {nPos nNeg : ℕ} (v : H) (xPos : Fin nPos → H) (xNeg : Fin nNeg → H) :
    empiricalYingNegSurrogate v xPos xNeg =
      ((nPos : ℝ) * (nNeg : ℝ))⁻¹ *
        ∑ i : Fin nPos, ∑ j : Fin nNeg, (1 - (⟪v, xPos i⟫_ℝ - ⟪v, xNeg j⟫_ℝ)) ^ 2 := rfl

private lemma integrable_sum_of_forall {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_of_forall {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      simp only [Finset.sum_insert ha]
      rw [integral_add (hf a (Finset.mem_insert_self a t))
        (integrable_sum_of_forall t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Unbiasedness of `empiricalYingNegSurrogate` under i.i.d. product samples
`sampleProdMeasure PPos PNeg nPos nNeg` (Section 6.3 lines 952–956). -/
theorem integral_sampleProdMeasure_empiricalYingNegSurrogate {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H]
    {PPos PNeg : Measure H} [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg] {v : H}
    (hIntPos : Integrable id PPos) (hIntNeg : Integrable id PNeg)
    (hMemPos : MemLp (fun x : H ↦ ⟪v, x⟫_ℝ) 2 PPos)
    (hMemNeg : MemLp (fun x : H ↦ ⟪v, x⟫_ℝ) 2 PNeg)
    {nPos nNeg : ℕ} [NeZero nPos] [NeZero nNeg] :
    ∫ ω : (Fin nPos → H) × (Fin nNeg → H), empiricalYingNegSurrogate v ω.1 ω.2
        ∂sampleProdMeasure PPos PNeg nPos nNeg =
      yingSquaredSurrogatePopObj PPos PNeg v := by
  have hint_prod : Integrable (fun p : H × H ↦ (1 - (⟪v, p.1⟫_ℝ - ⟪v, p.2⟫_ℝ)) ^ 2)
      (PPos.prod PNeg) :=
    ((memLp_const (1 : ℝ)).sub ((hMemPos.comp_fst PNeg).sub (hMemNeg.comp_snd PPos))).integrable_sq
  have hmp (i : Fin nPos) (j : Fin nNeg) :
      MeasurePreserving (fun ω : (Fin nPos → H) × (Fin nNeg → H) ↦ (ω.1 i, ω.2 j))
        (sampleProdMeasure PPos PNeg nPos nNeg) (PPos.prod PNeg) := by
    rw [sampleProdMeasure_def]
    exact (measurePreserving_eval (fun _ : Fin nPos ↦ PPos) i).prod
      (measurePreserving_eval (fun _ : Fin nNeg ↦ PNeg) j)
  have hpair_int (i : Fin nPos) (j : Fin nNeg) :
      Integrable (fun ω : (Fin nPos → H) × (Fin nNeg → H) ↦
          (1 - (⟪v, ω.1 i⟫_ℝ - ⟪v, ω.2 j⟫_ℝ)) ^ 2)
        (sampleProdMeasure PPos PNeg nPos nNeg) := by
    have hmap := (hmp i j).map_eq
    have hi_map : Integrable (fun p : H × H ↦ (1 - (⟪v, p.1⟫_ℝ - ⟪v, p.2⟫_ℝ)) ^ 2)
        ((sampleProdMeasure PPos PNeg nPos nNeg).map fun ω ↦ (ω.1 i, ω.2 j)) :=
      hmap.symm ▸ hint_prod
    exact (integrable_map_measure hi_map.aestronglyMeasurable
      (hmp i j).measurable.aemeasurable).mp hi_map
  have hpair_eq (i : Fin nPos) (j : Fin nNeg) :
      ∫ ω : (Fin nPos → H) × (Fin nNeg → H),
          (1 - (⟪v, ω.1 i⟫_ℝ - ⟪v, ω.2 j⟫_ℝ)) ^ 2 ∂sampleProdMeasure PPos PNeg nPos nNeg =
        yingSquaredSurrogatePopObj PPos PNeg v := by
    have hmap := (hmp i j).map_eq
    calc ∫ ω : (Fin nPos → H) × (Fin nNeg → H),
            (1 - (⟪v, ω.1 i⟫_ℝ - ⟪v, ω.2 j⟫_ℝ)) ^ 2 ∂sampleProdMeasure PPos PNeg nPos nNeg
        = ∫ p : H × H, (1 - (⟪v, p.1⟫_ℝ - ⟪v, p.2⟫_ℝ)) ^ 2
            ∂((sampleProdMeasure PPos PNeg nPos nNeg).map fun ω ↦ (ω.1 i, ω.2 j)) :=
          (integral_map (hmp i j).measurable.aemeasurable
            (hmap.symm ▸ hint_prod.aestronglyMeasurable)).symm
      _ = ∫ p : H × H, (1 - (⟪v, p.1⟫_ℝ - ⟪v, p.2⟫_ℝ)) ^ 2 ∂(PPos.prod PNeg) := by rw [hmap]
      _ = yingSquaredSurrogatePopObj PPos PNeg v :=
          yingSquaredSurrogatePopObj_eq_prod_integral hIntPos hIntNeg hMemPos hMemNeg
  have houter_int : ∀ i ∈ (Finset.univ : Finset (Fin nPos)),
      Integrable (fun ω : (Fin nPos → H) × (Fin nNeg → H) ↦
          ∑ j : Fin nNeg, (1 - (⟪v, ω.1 i⟫_ℝ - ⟪v, ω.2 j⟫_ℝ)) ^ 2)
        (sampleProdMeasure PPos PNeg nPos nNeg) := fun i _ ↦
    integrable_sum_of_forall Finset.univ fun j _ ↦ hpair_int i j
  simp only [empiricalYingNegSurrogate_apply]
  rw [integral_const_mul, integral_sum_of_forall Finset.univ houter_int]
  have hsum_eq : (∑ i : Fin nPos, ∫ ω : (Fin nPos → H) × (Fin nNeg → H),
        ∑ j : Fin nNeg, (1 - (⟪v, ω.1 i⟫_ℝ - ⟪v, ω.2 j⟫_ℝ)) ^ 2
          ∂sampleProdMeasure PPos PNeg nPos nNeg) =
      ((nPos : ℝ) * (nNeg : ℝ)) * yingSquaredSurrogatePopObj PPos PNeg v := by
    calc ∑ i : Fin nPos, ∫ ω : (Fin nPos → H) × (Fin nNeg → H),
            ∑ j : Fin nNeg, (1 - (⟪v, ω.1 i⟫_ℝ - ⟪v, ω.2 j⟫_ℝ)) ^ 2
              ∂sampleProdMeasure PPos PNeg nPos nNeg
        = ∑ i : Fin nPos, ∑ j : Fin nNeg,
            ∫ ω : (Fin nPos → H) × (Fin nNeg → H),
              (1 - (⟪v, ω.1 i⟫_ℝ - ⟪v, ω.2 j⟫_ℝ)) ^ 2 ∂sampleProdMeasure PPos PNeg nPos nNeg := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact integral_sum_of_forall Finset.univ fun j _ ↦ hpair_int i j
      _ = ∑ _i : Fin nPos, ∑ _j : Fin nNeg, yingSquaredSurrogatePopObj PPos PNeg v := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hpair_eq i j
      _ = ((nPos : ℝ) * (nNeg : ℝ)) * yingSquaredSurrogatePopObj PPos PNeg v := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hpos_ne : (nPos : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne nPos)
  have hneg_ne : (nNeg : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne nNeg)
  rw [hsum_eq, ← mul_assoc, inv_mul_cancel₀ (mul_ne_zero hpos_ne hneg_ne), one_mul]

end YingSquaredSurrogate

/-! ### Concrete 1D Gaussian witness for Eq. (15) -/

section GaussianYingWitness

/-- **1D Gaussian witness for Section 6.3 Eq. (15) (`N(1, 1)` vs `N(-1, 1)`)**:
at the optimal linear weight `v = 1 / 3 : ℝ`, `yingSquaredSurrogatePopObj PPos PNeg (1 / 3) = 1 / 3`
and Eq. (15) yields the nontrivial lower bound `2 / 3 ≤ distributionalAuc PPos PNeg`. -/
theorem gaussian_yingSquaredSurrogate_witness :
    let PPos := gaussianReal 1 1
    let PNeg := gaussianReal (-1) 1
    yingSquaredSurrogatePopObj PPos PNeg (1 / 3 : ℝ) = 1 / 3 ∧
      (∫ p : ℝ × ℝ, (1 - (⟪(1 / 3 : ℝ), p.1⟫_ℝ - ⟪(1 / 3 : ℝ), p.2⟫_ℝ)) ^ 2
        ∂(PPos.prod PNeg)) = 1 / 3 ∧
      (2 / 3 : ℝ) ≤ distributionalAuc PPos PNeg := by
  let PPos := gaussianReal 1 1
  let PNeg := gaussianReal (-1) 1
  have hIntPos : Integrable id PPos := (memLp_id_gaussianReal 2).integrable one_le_two
  have hIntNeg : Integrable id PNeg := (memLp_id_gaussianReal 2).integrable one_le_two
  have hMemPos : MemLp (fun x : ℝ ↦ ⟪(1 / 3 : ℝ), x⟫_ℝ) 2 PPos := by
    simpa [RCLike.inner_apply, mul_comm] using
      (memLp_id_gaussianReal (μ := 1) (v := 1) 2).const_mul (1 / 3 : ℝ)
  have hMemNeg : MemLp (fun x : ℝ ↦ ⟪(1 / 3 : ℝ), x⟫_ℝ) 2 PNeg := by
    simpa [RCLike.inner_apply, mul_comm] using
      (memLp_id_gaussianReal (μ := -1) (v := 1) 2).const_mul (1 / 3 : ℝ)
  have hvarPos : Var[fun x : ℝ ↦ ⟪(1 / 3 : ℝ), x⟫_ℝ; PPos] = 1 / 9 := by
    have hfun : (fun x : ℝ ↦ ⟪(1 / 3 : ℝ), x⟫_ℝ) = fun x : ℝ ↦ (1 / 3 : ℝ) * x := by
      ext x; simp [RCLike.inner_apply, mul_comm]
    rw [hfun, variance_const_mul, variance_fun_id_gaussianReal]; norm_num
  have hvarNeg : Var[fun x : ℝ ↦ ⟪(1 / 3 : ℝ), x⟫_ℝ; PNeg] = 1 / 9 := by
    have hfun : (fun x : ℝ ↦ ⟪(1 / 3 : ℝ), x⟫_ℝ) = fun x : ℝ ↦ (1 / 3 : ℝ) * x := by
      ext x; simp [RCLike.inner_apply, mul_comm]
    rw [hfun, variance_const_mul, variance_fun_id_gaussianReal]; norm_num
  have hval : yingSquaredSurrogatePopObj PPos PNeg (1 / 3 : ℝ) = 1 / 3 := by
    rw [yingSquaredSurrogatePopObj_def, hvarPos, hvarNeg]
    change 1 + 1 / 9 + 1 / 9 + 2 * ⟪(1 / 3 : ℝ), (∫ x, x ∂PNeg) - (∫ x, x ∂PPos)⟫_ℝ +
      ⟪(1 / 3 : ℝ), (∫ x, x ∂PNeg) - (∫ x, x ∂PPos)⟫_ℝ ^ 2 = 1 / 3
    rw [integral_id_gaussianReal, integral_id_gaussianReal]
    simp [RCLike.inner_apply]; norm_num
  have hprod : (∫ p : ℝ × ℝ, (1 - (⟪(1 / 3 : ℝ), p.1⟫_ℝ - ⟪(1 / 3 : ℝ), p.2⟫_ℝ)) ^ 2
      ∂(PPos.prod PNeg)) = 1 / 3 :=
    (yingSquaredSurrogatePopObj_eq_prod_integral hIntPos hIntNeg hMemPos hMemNeg).trans hval
  have hlb := one_sub_yingSquaredSurrogatePopObj_le_distributionalAuc
    hIntPos hIntNeg hMemPos hMemNeg
  rw [hval] at hlb
  have hmono : StrictMono (fun x : ℝ ↦ ⟪(1 / 3 : ℝ), x⟫_ℝ) := fun x y hxy ↦ by
    simp only [RCLike.inner_apply, conj_trivial]; linarith
  rw [distributionalAuc_map_strictMono PPos PNeg hmono] at hlb
  refine ⟨hval, hprod, by linarith⟩

end GaussianYingWitness

end Papers.arxiv_2110_09651
