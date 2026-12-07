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

public import PaperLib.Probability.Concentration.VectorBernstein
public import Papers.arxiv_2110_09651.RkhsPopulation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.Spectrum

/-!
# Finite-Sample RKHS Gradient and Hessian Operator Concentration (Lemma 1)

Formalizes Appendix I (Lemma 1, repaired universal concentration constant `1 / 128` plus an exact
counterexample to the paper's unscaled exponent constant `1`) and Hilbert–Schmidt empirical
rank-one and Hessian operator norm concentration bounds in support of Section 4.3 of Song Liu,
*Estimating the Arc Length of the Optimal ROC Curve and Lower Bounding the Maximal AUC*
(`arXiv:2110.09651v3`, `neurips_2022.tex`).

## Main declarations

- `sampleProdMeasure`, `gradEmpiricalArcLoss_tail_le`,
  `gradEmpiricalArcLoss_ge_tail_le`,
  `exists_gradEmpiricalArcLoss_tail_gt_paper_bound`: product sample law,
  repaired Lemma 1 gradient concentration bound, and unit-constant counterexample.
- `empRankOneOp`, `popRankOneOp`,
  `empRankOneOp_sub_tail_le`,
  `empHessianOp_sub_hessianOp_tail_le`: empirical rank-one and Hessian operator
  norm concentration via Hilbert–Schmidt second moments.

## Source correspondence

`neurips_2022.tex`: Sec. 4.3 (`\label{sec.theory}`), App. I
(`\label{lem.probability.bound}`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal BigOperators

namespace Papers.arxiv_2110_09651

/-! ### Product sample measure and Lemma 1 gradient concentration -/

section SampleProductMeasure

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- I.i.d. two-sample product probability measure `PPos ^ nPos × PNeg ^ nNeg`. -/
noncomputable def sampleProdMeasure (PPos PNeg : Measure 𝒳) (nPos nNeg : ℕ) :
    Measure ((Fin nPos → 𝒳) × (Fin nNeg → 𝒳)) :=
  (Measure.pi fun _ : Fin nPos ↦ PPos).prod (Measure.pi fun _ : Fin nNeg ↦ PNeg)

/-- Unfolding identity for `sampleProdMeasure`. -/
theorem sampleProdMeasure_def (PPos PNeg : Measure 𝒳) (nPos nNeg : ℕ) :
    sampleProdMeasure PPos PNeg nPos nNeg =
      (Measure.pi fun _ : Fin nPos ↦ PPos).prod (Measure.pi fun _ : Fin nNeg ↦ PNeg) := rfl

instance instIsProbabilityMeasureSampleProdMeasure (PPos PNeg : Measure 𝒳)
    [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg] (nPos nNeg : ℕ) :
    IsProbabilityMeasure (sampleProdMeasure PPos PNeg nPos nNeg) := by
  rw [sampleProdMeasure_def]; infer_instance

end SampleProductMeasure

section LemmaOneConcentration

variable {𝒳 H : Type*} [MeasurableSpace 𝒳] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

omit [MeasurableSpace 𝒳] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] in
private lemma norm_gradEmpiricalArcLoss_le {nPos nNeg : ℕ} (φ : 𝒳 → H) (xPos : Fin nPos → 𝒳)
    (xNeg : Fin nNeg → 𝒳) {B : ℝ} (hB : 0 ≤ B) (hφ_bd : ∀ x, ‖φ x‖ ≤ B) (vStar : H) :
    ‖gradEmpiricalArcLoss φ xPos xNeg vStar‖ ≤ 2 * B := by
  have havg_bound {n : ℕ} (f : Fin n → H) (hf : ∀ i, ‖f i‖ ≤ B) :
      ‖(n : ℝ)⁻¹ • ∑ i : Fin n, f i‖ ≤ B := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using hB
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, f i‖
          ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖f i‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, B :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hf i) (by positivity)
        _ = B := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul]
  rw [gradEmpiricalArcLoss_apply]
  have h1 := havg_bound (fun i ↦ Real.cos ⟪vStar, φ (xPos i)⟫_ℝ • φ (xPos i)) fun i ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (norm_nonneg _)).trans
      ((one_mul _).trans_le (hφ_bd _))
  have h2 := havg_bound (fun j ↦ Real.sin ⟪vStar, φ (xNeg j)⟫_ℝ • φ (xNeg j)) fun j ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (norm_nonneg _)).trans
      ((one_mul _).trans_le (hφ_bd _))
  calc ‖-((nPos : ℝ)⁻¹ • ∑ i : Fin nPos, Real.cos ⟪vStar, φ (xPos i)⟫_ℝ • φ (xPos i)) +
        (nNeg : ℝ)⁻¹ • ∑ j : Fin nNeg, Real.sin ⟪vStar, φ (xNeg j)⟫_ℝ • φ (xNeg j)‖
      ≤ ‖-((nPos : ℝ)⁻¹ • ∑ i : Fin nPos, Real.cos ⟪vStar, φ (xPos i)⟫_ℝ • φ (xPos i))‖ +
          ‖(nNeg : ℝ)⁻¹ • ∑ j : Fin nNeg, Real.sin ⟪vStar, φ (xNeg j)⟫_ℝ • φ (xNeg j)‖ :=
        norm_add_le _ _
    _ = ‖(nPos : ℝ)⁻¹ • ∑ i : Fin nPos, Real.cos ⟪vStar, φ (xPos i)⟫_ℝ • φ (xPos i)‖ +
          ‖(nNeg : ℝ)⁻¹ • ∑ j : Fin nNeg, Real.sin ⟪vStar, φ (xNeg j)⟫_ℝ • φ (xNeg j)‖ := by
        rw [norm_neg]
    _ ≤ B + B := add_le_add h1 h2
    _ = 2 * B := by ring

private lemma single_sample_scaled_tail_le {P : Measure 𝒳} [IsProbabilityMeasure P]
    {g : 𝒳 → H} (hg_meas : AEMeasurable g P) {B : ℝ} (hB : 0 < B)
    (hg_bd : ∀ x, ‖g x‖ ≤ B) {n : ℕ} (hn : 0 < n) {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 2 * B) :
    (Measure.pi fun _ : Fin n ↦ P).real
        {ω : Fin n → 𝒳 | t ≤ ‖((n : ℝ)⁻¹ • ∑ i : Fin n, g (ω i)) - ∫ x, g x ∂P‖} ≤
      2 * Real.exp (-(n : ℝ) * t ^ 2 / (32 * B ^ 2)) := by
  let μπ : Measure (Fin n → 𝒳) := Measure.pi fun _ : Fin n ↦ P
  let f : 𝒳 → H := fun x ↦ B⁻¹ • g x
  have hf_meas : AEMeasurable f P := hg_meas.const_smul B⁻¹
  have hf_bd : ∀ x, ‖f x‖ ≤ 1 := fun x ↦ by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hB.le)]
    exact (inv_mul_le_iff₀ hB).mpr (by simpa [mul_one] using hg_bd x)
  let w : Fin n → (Fin n → 𝒳) → H := fun i ω ↦ f (ω i)
  have hw_indep : iIndepFun w μπ := iIndepFun_pi (fun _ ↦ hf_meas)
  have hw_meas : ∀ i, AEMeasurable (w i) μπ := fun i ↦
    hf_meas.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval _ i)
  have hw_mean : ∀ i, ∫ ω, w i ω ∂μπ = ∫ x, f x ∂P := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ P) i
    change ∫ ω, f (Function.eval i ω) ∂μπ = ∫ x, f x ∂P
    exact (integral_map hmp.measurable.aemeasurable
      (hmp.map_eq ▸ hf_meas.aestronglyMeasurable)).symm.trans (by rw [hmp.map_eq])
  have hw_bd : ∀ i, ∀ᵐ ω ∂μπ, ‖w i ω‖ ≤ 1 := fun i ↦ Eventually.of_forall fun ω ↦ hf_bd (ω i)
  have hvec := PaperLib.ProbabilityTheory.iIndepFun.measureReal_norm_average_sub_mean_ge_le
    hn hw_indep hw_meas hw_mean (R := 1) (t := t / B) zero_lt_one hw_bd (div_pos ht₀ hB)
    (by simpa only [mul_one] using (div_lt_iff₀ hB).mpr ht₁)
  simp only [one_pow, mul_one] at hvec
  have heq_set : {ω : Fin n → 𝒳 | t ≤ ‖((n : ℝ)⁻¹ • ∑ i : Fin n, g (ω i)) - ∫ x, g x ∂P‖} =
      {ω : Fin n → 𝒳 | t / B ≤ ‖((n : ℝ)⁻¹ • ∑ i : Fin n, w i ω) - ∫ x, f x ∂P‖} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    have hsmul : ((n : ℝ)⁻¹ • ∑ i : Fin n, w i ω) - ∫ x, f x ∂P =
        B⁻¹ • (((n : ℝ)⁻¹ • ∑ i : Fin n, g (ω i)) - ∫ x, g x ∂P) := by
      simp only [w, f, ← Finset.smul_sum, smul_comm (n : ℝ)⁻¹ B⁻¹, integral_smul, smul_sub]
    rw [hsmul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hB.le), div_eq_inv_mul,
      mul_le_mul_iff_right₀ (inv_pos.mpr hB)]
  have hexp_eq : -((t / B) ^ 2 * (n : ℝ)) / 32 + 1 / 4 =
      -(n : ℝ) * t ^ 2 / (32 * B ^ 2) + 1 / 4 := by
    field_simp [hB.ne']
  have hexp_quarter : Real.exp (1 / 4 : ℝ) ≤ 2 := by
    have hle : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
    have hinv : Real.exp (1 / 4 : ℝ) = (Real.exp (-(1 / 4 : ℝ)))⁻¹ := by rw [Real.exp_neg, inv_inv]
    rw [hinv]
    exact ((inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr hle).trans (by norm_num)
  rw [heq_set]
  refine hvec.trans ?_
  rw [hexp_eq, Real.exp_add]
  calc Real.exp (-(n : ℝ) * t ^ 2 / (32 * B ^ 2)) * Real.exp (1 / 4)
      ≤ Real.exp (-(n : ℝ) * t ^ 2 / (32 * B ^ 2)) * 2 :=
        mul_le_mul_of_nonneg_left hexp_quarter (Real.exp_pos _).le
    _ = 2 * Real.exp (-(n : ℝ) * t ^ 2 / (32 * B ^ 2)) := mul_comm _ _

/-- **Repaired Lemma 1 (`\label{lem.probability.bound}`, Appendix I)**: for i.i.d. probability
samples of sizes `nPos, nNeg > 0`, bounded features `‖φ x‖ ≤ B` (`B > 0`), and a stationary target
`popGradArcLoss PPos PNeg φ vStar = 0`, for every `δ ≥ 0`:
`P({ω | δ ≤ ‖gradEmpiricalArcLoss φ ω.1 ω.2 vStar‖}) ≤`
`4 * exp (-min nPos nNeg * δ^2 / (128 * B^2))`. -/
theorem gradEmpiricalArcLoss_ge_tail_le (PPos PNeg : Measure 𝒳) [IsProbabilityMeasure PPos]
    [IsProbabilityMeasure PNeg] {φ : 𝒳 → H}
    (hφPos : AEMeasurable φ PPos) (hφNeg : AEMeasurable φ PNeg)
    {B : ℝ} (hB : 0 < B) (hφ_bd : ∀ x, ‖φ x‖ ≤ B)
    {vStar : H} (hstat : popGradArcLoss PPos PNeg φ vStar = 0)
    {nPos nNeg : ℕ} (hnPos : 0 < nPos) (hnNeg : 0 < nNeg) {δ : ℝ} (hδ : 0 ≤ δ) :
    (sampleProdMeasure PPos PNeg nPos nNeg).real
        {ω | δ ≤ ‖gradEmpiricalArcLoss φ ω.1 ω.2 vStar‖} ≤
      4 * Real.exp (-((min nPos nNeg : ℝ) * δ ^ 2) / (128 * B ^ 2)) := by
  rcases hδ.eq_or_lt with rfl | hδ_pos
  · calc (sampleProdMeasure PPos PNeg nPos nNeg).real
          {ω | (0 : ℝ) ≤ ‖gradEmpiricalArcLoss φ ω.1 ω.2 vStar‖}
        ≤ 1 := measureReal_le_one
      _ ≤ 4 * Real.exp (-((min nPos nNeg : ℝ) * (0 : ℝ) ^ 2) / (128 * B ^ 2)) := by norm_num
  by_cases hbig : 2 * B < δ
  · have hempty : {ω : (Fin nPos → 𝒳) × (Fin nNeg → 𝒳) |
        δ ≤ ‖gradEmpiricalArcLoss φ ω.1 ω.2 vStar‖} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact (norm_gradEmpiricalArcLoss_le φ ω.1 ω.2 hB.le hφ_bd vStar).trans_lt hbig
    rw [hempty, measureReal_empty]; positivity
  push Not at hbig
  have hδ2_pos : 0 < δ / 2 := half_pos hδ_pos
  have hδ2_lt : δ / 2 < 2 * B := by linarith
  let gPos : 𝒳 → H := fun x ↦ -(Real.cos ⟪vStar, φ x⟫_ℝ • φ x)
  let gNeg : 𝒳 → H := fun x ↦ Real.sin ⟪vStar, φ x⟫_ℝ • φ x
  let mPos : H := ∫ x, gPos x ∂PPos
  let mNeg : H := ∫ x, gNeg x ∂PNeg
  have hm_sum : mPos + mNeg = 0 := by
    dsimp [mPos, mNeg, gPos, gNeg]
    rw [integral_neg]
    simpa [popGradArcLoss_apply] using hstat
  have hgPos_meas : AEMeasurable gPos PPos :=
    (((Real.continuous_cos.comp (continuous_const.inner continuous_id)).smul
      continuous_id).neg.measurable.comp_aemeasurable hφPos)
  have hgNeg_meas : AEMeasurable gNeg PNeg :=
    (((Real.continuous_sin.comp (continuous_const.inner continuous_id)).smul
      continuous_id).measurable.comp_aemeasurable hφNeg)
  have hgPos_bd : ∀ x, ‖gPos x‖ ≤ B := fun x ↦ by
    dsimp [gPos]; rw [norm_neg, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (norm_nonneg _)).trans
      ((one_mul _).trans_le (hφ_bd x))
  have hgNeg_bd : ∀ x, ‖gNeg x‖ ≤ B := fun x ↦ by
    dsimp [gNeg]; rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (norm_nonneg _)).trans
      ((one_mul _).trans_le (hφ_bd x))
  let EPos : Set (Fin nPos → 𝒳) :=
    {ω₁ | δ / 2 ≤ ‖((nPos : ℝ)⁻¹ • ∑ i : Fin nPos, gPos (ω₁ i)) - mPos‖}
  let ENeg : Set (Fin nNeg → 𝒳) :=
    {ω₂ | δ / 2 ≤ ‖((nNeg : ℝ)⁻¹ • ∑ j : Fin nNeg, gNeg (ω₂ j)) - mNeg‖}
  have hsub : {ω : (Fin nPos → 𝒳) × (Fin nNeg → 𝒳) |
      δ ≤ ‖gradEmpiricalArcLoss φ ω.1 ω.2 vStar‖} ⊆
      (EPos ×ˢ Set.univ) ∪ (Set.univ ×ˢ ENeg) := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    have heq_grad : gradEmpiricalArcLoss φ ω.1 ω.2 vStar =
        (((nPos : ℝ)⁻¹ • ∑ i : Fin nPos, gPos (ω.1 i)) - mPos) +
        (((nNeg : ℝ)⁻¹ • ∑ j : Fin nNeg, gNeg (ω.2 j)) - mNeg) := by
      rw [gradEmpiricalArcLoss_apply]
      simp only [gPos, gNeg, Finset.sum_neg_distrib, smul_neg]
      rw [sub_add_sub_comm, sub_eq_add_neg _ (mPos + mNeg), hm_sum, neg_zero, add_zero]
    rw [heq_grad] at hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_prod, Set.mem_univ, and_true, true_and, not_or,
      not_le, EPos, ENeg, Set.mem_ofPred_eq] at hnot
    linarith [norm_add_le
      (((nPos : ℝ)⁻¹ • ∑ i : Fin nPos, gPos (ω.1 i)) - mPos)
      (((nNeg : ℝ)⁻¹ • ∑ j : Fin nNeg, gNeg (ω.2 j)) - mNeg)]
  have hPos_tail := single_sample_scaled_tail_le hgPos_meas hB hgPos_bd hnPos hδ2_pos hδ2_lt
  have hNeg_tail := single_sample_scaled_tail_le hgNeg_meas hB hgNeg_bd hnNeg hδ2_pos hδ2_lt
  have hprodPos : (sampleProdMeasure PPos PNeg nPos nNeg).real (EPos ×ˢ Set.univ) =
      (Measure.pi fun _ : Fin nPos ↦ PPos).real EPos := by
    simp [sampleProdMeasure_def, measureReal_def, Measure.prod_prod]
  have hprodNeg : (sampleProdMeasure PPos PNeg nPos nNeg).real (Set.univ ×ˢ ENeg) =
      (Measure.pi fun _ : Fin nNeg ↦ PNeg).real ENeg := by
    simp [sampleProdMeasure_def, measureReal_def, Measure.prod_prod]
  have hminPos : -(nPos : ℝ) * (δ / 2) ^ 2 / (32 * B ^ 2) ≤
      -((min nPos nNeg : ℝ) * δ ^ 2) / (128 * B ^ 2) := by
    have hle : (min nPos nNeg : ℝ) ≤ nPos := by exact_mod_cast min_le_left nPos nNeg
    rw [show -(nPos : ℝ) * (δ / 2) ^ 2 / (32 * B ^ 2) =
        -((nPos : ℝ) * δ ^ 2) / (128 * B ^ 2) by ring]
    exact div_le_div_of_nonneg_right (neg_le_neg (mul_le_mul_of_nonneg_right hle (sq_nonneg δ)))
      (by positivity)
  have hminNeg : -(nNeg : ℝ) * (δ / 2) ^ 2 / (32 * B ^ 2) ≤
      -((min nPos nNeg : ℝ) * δ ^ 2) / (128 * B ^ 2) := by
    have hle : (min nPos nNeg : ℝ) ≤ nNeg := by exact_mod_cast min_le_right nPos nNeg
    rw [show -(nNeg : ℝ) * (δ / 2) ^ 2 / (32 * B ^ 2) =
        -((nNeg : ℝ) * δ ^ 2) / (128 * B ^ 2) by ring]
    exact div_le_div_of_nonneg_right (neg_le_neg (mul_le_mul_of_nonneg_right hle (sq_nonneg δ)))
      (by positivity)
  calc (sampleProdMeasure PPos PNeg nPos nNeg).real
          {ω | δ ≤ ‖gradEmpiricalArcLoss φ ω.1 ω.2 vStar‖}
      ≤ (sampleProdMeasure PPos PNeg nPos nNeg).real ((EPos ×ˢ Set.univ) ∪ (Set.univ ×ˢ ENeg)) :=
        measureReal_mono hsub
    _ ≤ (sampleProdMeasure PPos PNeg nPos nNeg).real (EPos ×ˢ Set.univ) +
          (sampleProdMeasure PPos PNeg nPos nNeg).real (Set.univ ×ˢ ENeg) :=
        measureReal_union_le _ _
    _ = (Measure.pi fun _ : Fin nPos ↦ PPos).real EPos +
          (Measure.pi fun _ : Fin nNeg ↦ PNeg).real ENeg := by rw [hprodPos, hprodNeg]
    _ ≤ 2 * Real.exp (-(nPos : ℝ) * (δ / 2) ^ 2 / (32 * B ^ 2)) +
          2 * Real.exp (-(nNeg : ℝ) * (δ / 2) ^ 2 / (32 * B ^ 2)) :=
        add_le_add hPos_tail hNeg_tail
    _ ≤ 2 * Real.exp (-((min nPos nNeg : ℝ) * δ ^ 2) / (128 * B ^ 2)) +
          2 * Real.exp (-((min nPos nNeg : ℝ) * δ ^ 2) / (128 * B ^ 2)) :=
        add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hminPos) (by norm_num))
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hminNeg) (by norm_num))
    _ = 4 * Real.exp (-((min nPos nNeg : ℝ) * δ ^ 2) / (128 * B ^ 2)) := by ring

/-- Strict-inequality tail bound form of **Repaired Lemma 1 (`\label{lem.probability.bound}`)**:
`P({ω | δ < ‖gradEmpiricalArcLoss φ ω.1 ω.2 vStar‖}) ≤`
`4 * exp (-min nPos nNeg * δ^2 / (128 * B^2))`. -/
theorem gradEmpiricalArcLoss_tail_le (PPos PNeg : Measure 𝒳) [IsProbabilityMeasure PPos]
    [IsProbabilityMeasure PNeg] {φ : 𝒳 → H}
    (hφPos : AEMeasurable φ PPos) (hφNeg : AEMeasurable φ PNeg)
    {B : ℝ} (hB : 0 < B) (hφ_bd : ∀ x, ‖φ x‖ ≤ B)
    {vStar : H} (hstat : popGradArcLoss PPos PNeg φ vStar = 0)
    {nPos nNeg : ℕ} (hnPos : 0 < nPos) (hnNeg : 0 < nNeg) {δ : ℝ} (hδ : 0 ≤ δ) :
    (sampleProdMeasure PPos PNeg nPos nNeg).real
        {ω | δ < ‖gradEmpiricalArcLoss φ ω.1 ω.2 vStar‖} ≤
      4 * Real.exp (-((min nPos nNeg : ℝ) * δ ^ 2) / (128 * B ^ 2)) :=
  (measureReal_mono fun _ hω ↦ le_of_lt (by simpa [Set.mem_ofPred_eq] using hω)).trans
    (gradEmpiricalArcLoss_ge_tail_le PPos PNeg hφPos hφNeg hB hφ_bd hstat hnPos hnNeg hδ)

/-- **Counterexample to the unscaled exponent in Lemma 1 (`\label{lem.probability.bound}`)**:
on `EuclideanSpace ℝ (Fin 2)` over `Bool` (`boolTwoMeasure`), with unit-norm features `φ b =
(1/100, ±√(9999/10000))`, `v* = (100π/4, 0)` satisfying Assumptions 1, 2, and 3, `B = 1`,
`nPos = nNeg = 10`, and `δ = 135/100`, the probability of `{‖∇_v ℓ(v*)‖ > δ}` strictly exceeds
`4 * exp (-n_{\min} δ^2 / B^2)`. -/
theorem exists_gradEmpiricalArcLoss_tail_gt_paper_bound :
    ∃ (φ : Bool → EuclideanSpace ℝ (Fin 2)) (vStar : EuclideanSpace ℝ (Fin 2)),
      (∀ b, ‖φ b‖ = 1) ∧
      IsStationaryScoreTarget boolTwoMeasure boolTwoMeasure φ vStar ∧
      HasLocalInteriorRegion boolTwoMeasure boolTwoMeasure φ vStar (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) ∧
      InHessianRangePow boolTwoMeasure boolTwoMeasure φ vStar 1 ∧
      4 * Real.exp (-((min (10 : ℕ) (10 : ℕ) : ℝ) * (135 / 100 : ℝ) ^ 2) / (1 : ℝ) ^ 2) <
        (sampleProdMeasure boolTwoMeasure boolTwoMeasure 10 10).real
          {ω | (135 / 100 : ℝ) < ‖gradEmpiricalArcLoss φ ω.1 ω.2 vStar‖} := by
  let s : ℝ := Real.sqrt (9999 / 10000)
  let φ : Bool → EuclideanSpace ℝ (Fin 2) := fun b ↦
    WithLp.toLp 2 ![1 / 100, if b then s else -s]
  let vStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![100 * Real.pi / 4, 0]
  have hs_sq : s * s = 9999 / 10000 := by
    dsimp [s]; rw [← sq, Real.sq_sqrt (by norm_num)]
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hinner_φ (u : EuclideanSpace ℝ (Fin 2)) (b : Bool) :
      ⟪u, φ b⟫_ℝ = u 0 * (1 / 100) + u 1 * (if b then s else -s) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [φ, mul_comm]
  have hφ_norm (b : Bool) : ‖φ b‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, hinner_φ]
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true, φ, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_neg, neg_mul, neg_neg]
    · have : (1 / 100 : ℝ) * (1 / 100) + s * s = 1 := by rw [hs_sq]; norm_num
      rw [this, Real.sqrt_one]
    · have : (1 / 100 : ℝ) * (1 / 100) + s * s = 1 := by rw [hs_sq]; norm_num
      rw [this, Real.sqrt_one]
  have hvStar_inner (b : Bool) : ⟪vStar, φ b⟫_ℝ = Real.pi / 4 := by
    rw [hinner_φ]; simp [vStar]; ring
  have hvStar_uniq : ∀ v : EuclideanSpace ℝ (Fin 2),
      (∀ b : Bool, ⟪v, φ b⟫_ℝ = Real.arctan (1 / 1)) → v = vStar := by
    intro v hv
    have ht := hv true; have hf := hv false
    rw [hinner_φ] at ht hf
    simp only [↓reduceIte, Bool.false_eq_true, div_one, Real.arctan_one] at ht hf
    have hv1 : v 1 = 0 := (mul_eq_zero.mp (by linarith : v 1 * s = 0)).resolve_right hs_pos.ne'
    have hv0 : v 0 = 100 * Real.pi / 4 := by rw [hv1, zero_mul, add_zero] at ht; linarith
    ext i; fin_cases i <;> [simpa [vStar] using hv0; simpa [vStar] using hv1]
  have hstat : IsStationaryScoreTarget boolTwoMeasure boolTwoMeasure φ vStar :=
    isStationaryScoreTarget_of_eq_arctan_ratio (ν := boolTwoMeasure)
      (by simp : boolTwoMeasure = boolTwoMeasure.withDensity fun _ ↦ ENNReal.ofReal 1)
      (by simp : boolTwoMeasure = boolTwoMeasure.withDensity fun _ ↦ ENNReal.ofReal 1)
      measurable_const measurable_const (fun _ ↦ zero_le_one) (fun _ ↦ zero_lt_one)
      continuous_of_discreteTopology Integrable.of_finite Integrable.of_finite
      (fun b ↦ by rw [hvStar_inner b, div_one, Real.arctan_one]) hvStar_uniq
  have hloc : HasLocalInteriorRegion boolTwoMeasure boolTwoMeasure φ vStar
      (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) :=
    hasLocalInteriorRegion_of_Icc_arctan boolTwoMeasure boolTwoMeasure (pPos := fun _ ↦ 1)
      (pNeg := fun _ ↦ 1) (R₁ := Real.pi / 8) (R₂ := 3 * Real.pi / 8)
      (fun b ↦ (hφ_norm b).le) (by positivity) (by linarith [Real.pi_pos])
      (fun _ ↦ by rw [div_one, Real.arctan_one]; exact ⟨by linarith [Real.pi_pos],
        by linarith [Real.pi_pos]⟩)
      (fun b ↦ by rw [hvStar_inner b, div_one, Real.arctan_one])
      (fun _ _ hmn ↦ by gcongr) (fun _ ↦ by positivity) (by simpa only [one_div] using
        (tendsto_one_div_add_atTop_nhds_zero_nat :
          Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) Filter.atTop (𝓝 0)))
  have hrange : InHessianRangePow boolTwoMeasure boolTwoMeasure φ vStar 1 := by
    let e := (EuclideanSpace.basisFun (Fin 2) ℝ).toHilbertBasis
    let sSet : Set (EuclideanSpace ℝ (Fin 2)) := Set.range e
    let eqv : Fin 2 ≃ sSet := Equiv.ofInjective e e.orthonormal.linearIndependent.injective
    let b := HilbertBasis.mk
      ((orthonormal_subtype_range e.orthonormal.linearIndependent.injective).2 e.orthonormal)
      (by rw [Subtype.range_coe]; exact le_of_eq e.dense_span.symm)
    let ν : sSet → ℝ := fun x ↦
      if eqv.symm x = 0 then Real.sqrt 2 / 10000 else 9999 * Real.sqrt 2 / 10000
    have he0 : e 0 = WithLp.toLp 2 ![1, 0] := by ext i; fin_cases i <;> simp [e]
    have he1 : e 1 = WithLp.toLp 2 ![0, 1] := by ext i; fin_cases i <;> simp [e]
    have hbool_int (f : Bool → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) :
        ∫ x : Bool, f x ∂boolTwoMeasure = (1 / 2 : ℝ) • f true + (1 / 2 : ℝ) • f false := by
      rw [integral_fintype .of_finite]
      have hr (x : Bool) : boolTwoMeasure.real {x} = (1 / 2 : ℝ) := by
        rw [measureReal_def, boolTwoMeasure_apply_singleton x]; simp
      simp [hr]
    have hhess (u : EuclideanSpace ℝ (Fin 2)) :
        hessianOp boolTwoMeasure boolTwoMeasure φ vStar u = (Real.sqrt 2 / 2) •
          (InnerProductSpace.rankOne ℝ (φ true) (φ true) u +
            InnerProductSpace.rankOne ℝ (φ false) (φ false) u) := by
      have hPos := hbool_int (fun x ↦ Real.sin ⟪vStar, φ x⟫_ℝ •
        InnerProductSpace.rankOne ℝ (φ x) (φ x))
      have hNeg := hbool_int (fun x ↦ Real.cos ⟪vStar, φ x⟫_ℝ •
        InnerProductSpace.rankOne ℝ (φ x) (φ x))
      have hsin (x : Bool) : Real.sin ⟪vStar, φ x⟫_ℝ = Real.sqrt 2 / 2 := by
        rw [hvStar_inner x, Real.sin_pi_div_four]
      have hcos (x : Bool) : Real.cos ⟪vStar, φ x⟫_ℝ = Real.sqrt 2 / 2 := by
        rw [hvStar_inner x, Real.cos_pi_div_four]
      rw [hessianOp_def]; simp_rw [hsin] at hPos ⊢; simp_rw [hcos] at hNeg ⊢
      rw [hPos]; simp only [add_apply, FunLike.coe_smul, Pi.smul_apply]; module
    have heig : ∀ x : sSet, hessianOp boolTwoMeasure boolTwoMeasure φ vStar (b x) = ν x • b x := by
      intro x
      have hx_eq : b x = e (eqv.symm x) := by
        rw [show b x = (x : EuclideanSpace ℝ (Fin 2)) by simp [b, HilbertBasis.coe_mk]]
        simpa [eqv] using
          (Equiv.apply_ofInjective_symm e.orthonormal.linearIndependent.injective x).symm
      rw [hx_eq, hhess]; by_cases hk : eqv.symm x = 0
      · have h0 (b' : Bool) : ⟪φ b', e 0⟫_ℝ = 1 / 100 := by
          rw [real_inner_comm, hinner_φ, he0]; simp
        rw [hk, show ν x = Real.sqrt 2 / 10000 by simp [ν, hk], InnerProductSpace.rankOne_apply,
          InnerProductSpace.rankOne_apply, h0, h0, he0]
        ext j; fin_cases j <;> simp [φ]; ring
      · have hk1 : eqv.symm x = 1 := by omega
        have h1 (b' : Bool) : ⟪φ b', e 1⟫_ℝ = if b' then s else -s := by
          rw [real_inner_comm, hinner_φ, he1]; simp
        rw [hk1, show ν x = 9999 * Real.sqrt 2 / 10000 by simp [ν, hk1],
          InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply, h1, h1, he1]
        ext j; fin_cases j
        · simp [φ]
        · simp only [φ, ↓reduceIte, Bool.false_eq_true, neg_smul, smul_add, smul_neg, Fin.mk_one,
            Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.neg_apply,
            Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one]
          rw [mul_neg, mul_neg, neg_neg, hs_sq]; ring
    have hν_pos : ∀ x : sSet, 0 < ν x := fun x ↦ by dsimp [ν]; split_ifs <;> positivity
    refine ⟨sSet, b, ν, heig, fun x ↦ (hν_pos x).le, fun x hx ↦ ?_, ?_⟩
    · rw [Real.rpow_one] at hx; exact absurd hx (hν_pos x).ne'
    · rw [HilbertBasis.inSpectralSpace_iff]
      let _ : Fintype sSet := Fintype.ofFinite sSet; exact (hasSum_fintype _).summable
  let ω₀ : (Fin 10 → Bool) × (Fin 10 → Bool) := (fun _ ↦ true, fun _ ↦ false)
  have hω₀_mem : ω₀ ∈ {ω : (Fin 10 → Bool) × (Fin 10 → Bool) |
      (135 / 100 : ℝ) < ‖gradEmpiricalArcLoss φ ω.1 ω.2 vStar‖} := by
    simp only [Set.mem_ofPred_eq, gradEmpiricalArcLoss_apply, ω₀, hvStar_inner,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hcoord1 : (-( (10 : ℝ)⁻¹ • ∑ _i : Fin 10, (Real.sqrt 2 / 2) • φ true) +
        (10 : ℝ)⁻¹ • ∑ _j : Fin 10, (Real.sqrt 2 / 2) • φ false) 1 = -(Real.sqrt 2 * s) := by
      simp [φ]; ring
    have habs_le_norm : |(-(Real.sqrt 2 * s))| ≤
        ‖-((10 : ℝ)⁻¹ • ∑ _i : Fin 10, (Real.sqrt 2 / 2) • φ true) +
          (10 : ℝ)⁻¹ • ∑ _j : Fin 10, (Real.sqrt 2 / 2) • φ false‖ := by
      simpa only [hcoord1, Real.norm_eq_abs] using PiLp.norm_apply_le
        (-((10 : ℝ)⁻¹ • ∑ _i : Fin 10, (Real.sqrt 2 / 2) • φ true) +
          (10 : ℝ)⁻¹ • ∑ _j : Fin 10, (Real.sqrt 2 / 2) • φ false) 1
    have hsq_lt : (135 / 100 : ℝ) ^ 2 < (Real.sqrt 2 * s) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two, show s ^ 2 = 9999 / 10000 by rw [sq, hs_sq]]; norm_num
    have hlt_abs : (135 / 100 : ℝ) < |-(Real.sqrt 2 * s)| := by
      rw [abs_neg, abs_of_pos (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hs_pos)]
      exact lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (Real.sqrt_nonneg _) hs_pos.le) hsq_lt
    exact lt_of_lt_of_le hlt_abs habs_le_norm
  have hsingle : (sampleProdMeasure boolTwoMeasure boolTwoMeasure 10 10).real {ω₀} =
      1 / 1048576 := by
    have hm1 (f : Fin 10 → Bool) : (Measure.pi fun _ : Fin 10 ↦ boolTwoMeasure) {f} =
        (2 : ℝ≥0∞)⁻¹ ^ 10 := by
      rw [show ({f} : Set (Fin 10 → Bool)) = Set.pi Set.univ fun i ↦ {f i} by
        ext g; simp [funext_iff]]
      rw [Measure.pi_pi]
      simp [boolTwoMeasure_apply_singleton]
    have hprod : (sampleProdMeasure boolTwoMeasure boolTwoMeasure 10 10) {ω₀} =
        (Measure.pi fun _ : Fin 10 ↦ boolTwoMeasure) {ω₀.1} *
          (Measure.pi fun _ : Fin 10 ↦ boolTwoMeasure) {ω₀.2} := by
      rw [sampleProdMeasure_def, show ({ω₀} : Set _) = {ω₀.1} ×ˢ {ω₀.2} by
        ext p; simp [Prod.ext_iff]]
      exact Measure.prod_prod _ _
    rw [measureReal_def, hprod, hm1, hm1, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
  have hprob_ge : (1 / 1048576 : ℝ) ≤
      (sampleProdMeasure boolTwoMeasure boolTwoMeasure 10 10).real
        {ω | (135 / 100 : ℝ) < ‖gradEmpiricalArcLoss φ ω.1 ω.2 vStar‖} := by
    rw [← hsingle]
    exact measureReal_mono (Set.singleton_subset_iff.mpr hω₀_mem)
  have hexp_ge : (5 / 2 : ℝ) ≤ Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum
    linarith
  have hexp_bound : 4 * Real.exp (-((min (10 : ℕ) (10 : ℕ) : ℝ) * (135 / 100 : ℝ) ^ 2) /
      (1 : ℝ) ^ 2) < 1 / 1048576 := by
    have hle18 : (-((min (10 : ℕ) (10 : ℕ) : ℝ) * (135 / 100 : ℝ) ^ 2) / (1 : ℝ) ^ 2) ≤ -18 := by
      norm_num
    have hexp18 : Real.exp (-18 : ℝ) ≤ (2 / 5 : ℝ) ^ 18 := by
      have h18 : (5 / 2 : ℝ) ^ 18 ≤ Real.exp 18 := by
        rw [show (18 : ℝ) = (18 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by norm_num) hexp_ge 18
      rw [Real.exp_neg]
      exact ((inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr h18).trans_eq (by norm_num)
    have hnum : 4 * (2 / 5 : ℝ) ^ 18 < 1 / 1048576 := by norm_num
    linarith [mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr hle18).trans hexp18)
      (by norm_num : (0 : ℝ) ≤ 4)]
  exact ⟨φ, vStar, hφ_norm, hstat, hloc, hrange, lt_of_lt_of_le hexp_bound hprob_ge⟩

end LemmaOneConcentration

/-! ### Empirical rank-one and Hessian operator norm concentration -/

section OperatorDefs

variable {𝒳 H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Empirical weighted rank-one operator `(n : ℝ)⁻¹ • ∑ i, c (x i) • rankOne ℝ (φ (x i)) (φ (x i))`.
-/
noncomputable def empRankOneOp (φ : 𝒳 → H) (c : 𝒳 → ℝ) {n : ℕ} (x : Fin n → 𝒳) : H →L[ℝ] H :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, c (x i) • InnerProductSpace.rankOne ℝ (φ (x i)) (φ (x i))

/-- Unfolding identity for `empRankOneOp`. -/
theorem empRankOneOp_def (φ : 𝒳 → H) (c : 𝒳 → ℝ) {n : ℕ} (x : Fin n → 𝒳) :
    empRankOneOp φ c x =
      (n : ℝ)⁻¹ • ∑ i : Fin n, c (x i) • InnerProductSpace.rankOne ℝ (φ (x i)) (φ (x i)) := rfl

@[simp, grind =]
theorem empRankOneOp_apply (φ : 𝒳 → H) (c : 𝒳 → ℝ) {n : ℕ} (x : Fin n → 𝒳) (u : H) :
    empRankOneOp φ c x u =
      (n : ℝ)⁻¹ • ∑ i : Fin n, (c (x i) * ⟪φ (x i), u⟫_ℝ) • φ (x i) := by
  simp [empRankOneOp, smul_smul]

/-- Population weighted rank-one integral operator
`∫ x, c x • rankOne ℝ (φ x) (φ x) ∂P`. -/
noncomputable def popRankOneOp [MeasurableSpace 𝒳] (P : Measure 𝒳) (φ : 𝒳 → H) (c : 𝒳 → ℝ) :
    H →L[ℝ] H :=
  ∫ x, c x • InnerProductSpace.rankOne ℝ (φ x) (φ x) ∂P

/-- Unfolding identity for `popRankOneOp`. -/
theorem popRankOneOp_def [MeasurableSpace 𝒳] (P : Measure 𝒳) (φ : 𝒳 → H) (c : 𝒳 → ℝ) :
    popRankOneOp P φ c = ∫ x, c x • InnerProductSpace.rankOne ℝ (φ x) (φ x) ∂P := rfl

end OperatorDefs

section OperatorConcentration

variable {𝒳 H : Type*} [MeasurableSpace 𝒳] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

omit [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
private lemma continuous_rankOne_pair :
    Continuous (fun p : H × H ↦ InnerProductSpace.rankOne ℝ p.1 p.2) := by
  refine continuous_iff_continuousAt.mpr fun p₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  let M : ℝ := max (‖p₀.1‖ + 1) (‖p₀.2‖ + 1)
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_trans (by linarith [norm_nonneg p₀.1])
    (le_max_left _ _))
  let δ : ℝ := min 1 (ε / (2 * M))
  refine ⟨δ, lt_min zero_lt_one (div_pos hε (by positivity)), fun q hq ↦ ?_⟩
  have hq_norm : max ‖q.1 - p₀.1‖ ‖q.2 - p₀.2‖ < δ := by
    simpa [dist_eq_norm, Prod.norm_def] using hq
  have hq1 : ‖q.1 - p₀.1‖ < δ := (le_max_left _ _).trans_lt hq_norm
  have hq2 : ‖q.2 - p₀.2‖ < δ := (le_max_right _ _).trans_lt hq_norm
  have hq1_le : ‖q.1‖ ≤ M := by
    have : ‖q.1‖ ≤ ‖q.1 - p₀.1‖ + ‖p₀.1‖ := by
      simpa using norm_add_le (q.1 - p₀.1) p₀.1
    linarith [hq1.trans_le (min_le_left _ _), le_max_left (‖p₀.1‖ + 1) (‖p₀.2‖ + 1)]
  have hp2_le : ‖p₀.2‖ ≤ M := by linarith [le_max_right (‖p₀.1‖ + 1) (‖p₀.2‖ + 1)]
  have hdiff : InnerProductSpace.rankOne ℝ q.1 q.2 - InnerProductSpace.rankOne ℝ p₀.1 p₀.2 =
      InnerProductSpace.rankOne ℝ (q.1 - p₀.1) p₀.2 +
        InnerProductSpace.rankOne ℝ q.1 (q.2 - p₀.2) := by
    ext u; simp [InnerProductSpace.rankOne_apply]
  rw [dist_eq_norm, hdiff]
  calc ‖InnerProductSpace.rankOne ℝ (q.1 - p₀.1) p₀.2 +
        InnerProductSpace.rankOne ℝ q.1 (q.2 - p₀.2)‖
      ≤ ‖InnerProductSpace.rankOne ℝ (q.1 - p₀.1) p₀.2‖ +
          ‖InnerProductSpace.rankOne ℝ q.1 (q.2 - p₀.2)‖ := norm_add_le _ _
    _ = ‖q.1 - p₀.1‖ * ‖p₀.2‖ + ‖q.1‖ * ‖q.2 - p₀.2‖ := by
        rw [InnerProductSpace.norm_rankOne, InnerProductSpace.norm_rankOne]
    _ ≤ ‖q.1 - p₀.1‖ * M + M * ‖q.2 - p₀.2‖ := by
        gcongr
    _ < δ * M + M * δ := by
        have h1 : ‖q.1 - p₀.1‖ * M < δ * M := mul_lt_mul_of_pos_right hq1 hM
        have h2 : M * ‖q.2 - p₀.2‖ < M * δ := mul_lt_mul_of_pos_left hq2 hM
        linarith
    _ = 2 * M * δ := by ring
    _ ≤ 2 * M * (ε / (2 * M)) := by gcongr; exact min_le_right _ _
    _ = ε := by field_simp [hM.ne']

omit [CompleteSpace H] in
private lemma integrable_smul_rankOne {P : Measure 𝒳} [IsFiniteMeasure P] {φ : 𝒳 → H}
    (hφ : AEMeasurable φ P) {c : 𝒳 → ℝ} (hc_meas : AEMeasurable c P)
    (hc_bd : ∀ x, |c x| ≤ 1) {B : ℝ} (hφ_bd : ∀ x, ‖φ x‖ ≤ B) :
    Integrable (fun x ↦ c x • InnerProductSpace.rankOne ℝ (φ x) (φ x)) P := by
  have hcont : Continuous (fun p : ℝ × H ↦ p.1 • InnerProductSpace.rankOne ℝ p.2 p.2) :=
    continuous_fst.smul (continuous_rankOne_pair.comp (continuous_snd.prodMk continuous_snd))
  have hae : AEStronglyMeasurable (fun x ↦ c x • InnerProductSpace.rankOne ℝ (φ x) (φ x)) P :=
    hcont.comp_aestronglyMeasurable (hc_meas.prodMk hφ).aestronglyMeasurable
  refine Integrable.of_bound hae (max B 0 ^ 2) (Eventually.of_forall fun x ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, InnerProductSpace.norm_rankOne, ← sq]
  calc |c x| * ‖φ x‖ ^ 2 ≤ 1 * ‖φ x‖ ^ 2 := mul_le_mul_of_nonneg_right (hc_bd x) (sq_nonneg _)
    _ = ‖φ x‖ ^ 2 := one_mul _
    _ ≤ max B 0 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ((hφ_bd x).trans (le_max_left B 0)) 2

/-- Monotonicity of quadratic forms `⟪popRankOneOp P φ c u, u⟫_ℝ` under pointwise scalar bounds
`m * c₁ x ≤ c₂ x`. -/
theorem mul_inner_popRankOneOp_self_le {P : Measure 𝒳} [IsFiniteMeasure P] {φ : 𝒳 → H}
    (hφ : AEMeasurable φ P) {c₁ c₂ : 𝒳 → ℝ} (hc₁_m : AEMeasurable c₁ P)
    (hc₂_m : AEMeasurable c₂ P) (hc₁_bd : ∀ x, |c₁ x| ≤ 1) (hc₂_bd : ∀ x, |c₂ x| ≤ 1)
    {B : ℝ} (hφ_bd : ∀ x, ‖φ x‖ ≤ B) {m : ℝ} (hm_le : ∀ x, m * c₁ x ≤ c₂ x) (u : H) :
    m * ⟪popRankOneOp P φ c₁ u, u⟫_ℝ ≤ ⟪popRankOneOp P φ c₂ u, u⟫_ℝ := by
  let ev : (H →L[ℝ] H) →L[ℝ] ℝ := (innerSL ℝ u).comp (ContinuousLinearMap.apply ℝ H u)
  have hI₁ := integrable_smul_rankOne hφ hc₁_m hc₁_bd hφ_bd
  have hI₂ := integrable_smul_rankOne hφ hc₂_m hc₂_bd hφ_bd
  have hev (d : 𝒳 → ℝ) (hd : Integrable (fun x ↦ d x • InnerProductSpace.rankOne ℝ (φ x) (φ x)) P) :
      ⟪popRankOneOp P φ d u, u⟫_ℝ = ∫ x, d x * ⟪φ x, u⟫_ℝ ^ 2 ∂P := by
    rw [popRankOneOp_def, real_inner_comm]
    change ev (∫ x, d x • InnerProductSpace.rankOne ℝ (φ x) (φ x) ∂P) = _
    rw [← ev.integral_comp_comm hd]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp [ev, InnerProductSpace.rankOne_apply, real_inner_comm, sq]
  rw [hev c₁ hI₁, hev c₂ hI₂, ← integral_const_mul]
  refine integral_mono (((ev.integrable_comp hI₁).congr (.of_forall fun x ↦ by
    simp [ev, InnerProductSpace.rankOne_apply, real_inner_comm, sq])).const_mul m)
    ((ev.integrable_comp hI₂).congr (.of_forall fun x ↦ by
      simp [ev, InnerProductSpace.rankOne_apply, real_inner_comm, sq])) fun x ↦ ?_
  dsimp only; rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hm_le x) (sq_nonneg _)

omit [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] in
private lemma countable_of_orthonormal' {ι : Type*} {v : ι → H} (hv : Orthonormal ℝ v) :
    Countable ι :=
  Pairwise.countable_of_isOpen_disjoint (s := fun i ↦ Metric.ball (v i) (2⁻¹ : ℝ))
    (fun i j hij ↦ Metric.ball_disjoint_ball (by
      have hsq : dist (v i) (v j) ^ 2 = 2 := by
        rw [dist_eq_norm, norm_sub_sq_real, hv.1 i, hv.1 j, hv.inner_eq_zero hij]; norm_num
      nlinarith [dist_nonneg (x := v i) (y := v j)]))
    (fun _ ↦ Metric.isOpen_ball) (fun i ↦ ⟨v i, Metric.mem_ball_self (by norm_num)⟩)

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
private lemma enorm_sq_op_le_tsum_basis {ι : Type*} (b : HilbertBasis ι ℝ H) (T : H →L[ℝ] H) :
    ‖T‖ₑ ^ 2 ≤ ∑' p : ι × ι, ‖⟪b p.1, T (b p.2)⟫_ℝ‖ₑ ^ 2 := by
  have hcol (j : ι) : ‖T.adjoint (b j)‖ₑ ^ 2 = ∑' k : ι, ‖⟪b j, T (b k)⟫_ℝ‖ₑ ^ 2 := by
    rw [← b.tsum_enorm_sq_inner (T.adjoint (b j))]
    refine tsum_congr fun k ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
  have hvec (u : H) : ‖T u‖ₑ ^ 2 ≤ (∑' p : ι × ι, ‖⟪b p.1, T (b p.2)⟫_ℝ‖ₑ ^ 2) * ‖u‖ₑ ^ 2 := by
    rw [← b.tsum_enorm_sq_inner (T u), tsum_prod', ← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun j ↦ ?_
    rw [← hcol j, ← ContinuousLinearMap.adjoint_inner_left]
    simpa only [← mul_pow] using pow_le_pow_left₀ zero_le (eNorm_inner_le_eNorm _ _) 2
  set M := (∑' p : ι × ι, ‖⟪b p.1, T (b p.2)⟫_ℝ‖ₑ ^ 2) ^ (2⁻¹ : ℝ)
  have hM : M ^ 2 = ∑' p : ι × ι, ‖⟪b p.1, T (b p.2)⟫_ℝ‖ₑ ^ 2 :=
    ENNReal.rpow_inv_natCast_pow two_ne_zero _
  rw [← hM]
  refine pow_le_pow_left₀ zero_le (T.opENorm_le_bound fun u ↦ ?_) 2
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, mul_pow, hM]
  exact hvec u

/-- Operator-norm concentration of `empRankOneOp` around
`popRankOneOp` via Hilbert–Schmidt second moments and Markov's inequality. -/
theorem empRankOneOp_sub_tail_le {P : Measure 𝒳} [IsProbabilityMeasure P] {φ : 𝒳 → H}
    (hφ : AEMeasurable φ P) {c : 𝒳 → ℝ} (hc_meas : AEMeasurable c P)
    (hc_bd : ∀ x, |c x| ≤ 1) {B : ℝ} (hφ_bd : ∀ x, ‖φ x‖ ≤ B)
    {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t) :
    (Measure.pi fun _ : Fin n ↦ P).real
        {ω | t ≤ ‖empRankOneOp φ c ω - popRankOneOp P φ c‖} ≤
      B ^ 4 / ((n : ℝ) * t ^ 2) := by
  let μπ : Measure (Fin n → 𝒳) := Measure.pi fun _ : Fin n ↦ P
  obtain ⟨s, b, -⟩ := exists_hilbertBasis ℝ H
  have hcount : Countable s := countable_of_orthonormal' b.orthonormal
  have : Nonempty 𝒳 := nonempty_of_isProbabilityMeasure P
  have hB : 0 ≤ B := (norm_nonneg _).trans (hφ_bd (Classical.arbitrary 𝒳))
  have hInt : Integrable (fun x ↦ c x • InnerProductSpace.rankOne ℝ (φ x) (φ x)) P :=
    integrable_smul_rankOne hφ hc_meas hc_bd hφ_bd
  let f : s × s → 𝒳 → ℝ := fun p x ↦ c x * ⟪b p.1, φ x⟫_ℝ * ⟪φ x, b p.2⟫_ℝ
  have hf_meas (p : s × s) : AEMeasurable (f p) P :=
    ((hc_meas.mul ((continuous_const.inner continuous_id).measurable.comp_aemeasurable hφ)).mul
      ((continuous_id.inner continuous_const).measurable.comp_aemeasurable hφ))
  have hf_bd (p : s × s) (x : 𝒳) : |f p x| ≤ B ^ 2 := by
    dsimp [f]
    rw [abs_mul, abs_mul]
    have h1 : |c x| * |⟪b p.1, φ x⟫_ℝ| ≤ B := by
      calc |c x| * |⟪b p.1, φ x⟫_ℝ| ≤ 1 * (‖b p.1‖ * ‖φ x‖) :=
            mul_le_mul (hc_bd x) (abs_real_inner_le_norm _ _) (abs_nonneg _) zero_le_one
        _ = ‖φ x‖ := by rw [b.orthonormal.1 p.1, one_mul, one_mul]
        _ ≤ B := hφ_bd x
    have h2 : |⟪φ x, b p.2⟫_ℝ| ≤ B := by
      calc |⟪φ x, b p.2⟫_ℝ| ≤ ‖φ x‖ * ‖b p.2‖ := abs_real_inner_le_norm _ _
        _ ≤ B * 1 := by
            rw [b.orthonormal.1 p.2]; exact mul_le_mul_of_nonneg_right (hφ_bd x) zero_le_one
        _ = B := mul_one B
    exact (mul_le_mul h1 h2 (abs_nonneg _) hB).trans_eq (by ring)
  have hpop_entry (p : s × s) : ⟪b p.1, popRankOneOp P φ c (b p.2)⟫_ℝ = ∫ x, f p x ∂P := by
    let ev : (H →L[ℝ] H) →L[ℝ] ℝ :=
      (innerSL ℝ (b p.1)).comp (ContinuousLinearMap.apply ℝ H (b p.2))
    rw [popRankOneOp_def]
    change ev (∫ x, c x • InnerProductSpace.rankOne ℝ (φ x) (φ x) ∂P) = ∫ x, f p x ∂P
    rw [← ev.integral_comp_comm hInt]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [ev, f, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      innerSL_apply_apply, smul_apply, inner_smul_right, InnerProductSpace.rankOne_apply]
    ring
  have hemp_entry (p : s × s) (ω : Fin n → 𝒳) :
      ⟪b p.1, empRankOneOp φ c ω (b p.2)⟫_ℝ = (n : ℝ)⁻¹ * ∑ i : Fin n, f p (ω i) := by
    simp only [empRankOneOp_def, f, smul_apply, FunLike.coe_sum, Finset.sum_apply,
      inner_smul_right, inner_sum, InnerProductSpace.rankOne_apply]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hentry_var (p : s × s) :
      ∫⁻ ω, ‖⟪b p.1, (empRankOneOp φ c ω - popRankOneOp P φ c) (b p.2)⟫_ℝ‖ₑ ^ 2 ∂μπ ≤
        ENNReal.ofReal ((n : ℝ)⁻¹ * ∫ x, f p x ^ 2 ∂P) := by
    let g : 𝒳 → ℝ := fun x ↦ f p x - ∫ y, f p y ∂P
    let X : Fin n → (Fin n → 𝒳) → ℝ := fun i ω ↦ g (ω i)
    have hg_meas : AEMeasurable g P := (hf_meas p).sub aemeasurable_const
    have hg_mean : ∫ x, g x ∂P = 0 := by
      dsimp [g]; rw [integral_sub (Integrable.of_bound (hf_meas p).aestronglyMeasurable (B ^ 2)
        (Eventually.of_forall fun y ↦ hf_bd p y)) (integrable_const _)]
      simp [measureReal_def]
    have hX_indep : iIndepFun X μπ := iIndepFun_pi (fun _ ↦ hg_meas)
    have hX_meas : ∀ i, AEMeasurable (X i) μπ := fun i ↦
      hg_meas.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval _ i)
    have hX_mean : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∫ ω, X i ω ∂μπ = 0 := fun i _ ↦ by
      have hmp := measurePreserving_eval (fun _ : Fin n ↦ P) i
      change ∫ ω, g (Function.eval i ω) ∂μπ = 0
      rw [← hg_mean]
      exact (integral_map hmp.measurable.aemeasurable
        (hmp.map_eq ▸ hg_meas.aestronglyMeasurable)).symm.trans (by rw [hmp.map_eq])
    have hX_bd : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ᵐ ω ∂μπ, ‖X i ω‖ ≤ 2 * B ^ 2 := fun i _ ↦
      Eventually.of_forall fun ω ↦ by
        have hmean_bd : |∫ y, f p y ∂P| ≤ B ^ 2 :=
          (norm_integral_le_integral_norm _).trans
            ((integral_mono_ae ((Integrable.of_bound (hf_meas p).aestronglyMeasurable (B ^ 2)
              (Eventually.of_forall fun y ↦ hf_bd p y)).norm) (integrable_const _)
              (Eventually.of_forall fun y ↦ hf_bd p y)).trans (by simp))
        change |f p (ω i) - ∫ y, f p y ∂P| ≤ 2 * B ^ 2
        linarith [abs_sub (f p (ω i)) (∫ y, f p y ∂P), hf_bd p (ω i)]
    have hsum_sq := PaperLib.ProbabilityTheory.iIndepFun.integral_norm_sum_sq_eq
      hX_indep hX_meas hX_mean hX_bd
    have hX_sq_eq (i : Fin n) : ∫ ω, ‖X i ω‖ ^ 2 ∂μπ = ∫ x, g x ^ 2 ∂P := by
      have hmp := measurePreserving_eval (fun _ : Fin n ↦ P) i
      simp only [Real.norm_eq_abs, sq_abs]
      change ∫ ω, (fun x ↦ g x ^ 2) (Function.eval i ω) ∂μπ = _
      exact (integral_map hmp.measurable.aemeasurable
        (hmp.map_eq ▸ (hg_meas.pow_const 2).aestronglyMeasurable)).symm.trans
        (by rw [hmp.map_eq])
    have hvar_le : ∫ x, g x ^ 2 ∂P ≤ ∫ x, f p x ^ 2 ∂P := by
      have hf_int : Integrable (f p) P := Integrable.of_bound (hf_meas p).aestronglyMeasurable
        (B ^ 2) (Eventually.of_forall fun x ↦ hf_bd p x)
      have hf_sq : Integrable (fun x ↦ f p x ^ 2) P := Integrable.of_bound
        ((hf_meas p).pow_const 2).aestronglyMeasurable (B ^ 4) (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          calc f p x ^ 2 = |f p x| ^ 2 := (sq_abs _).symm
            _ ≤ (B ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hf_bd p x) 2
            _ = B ^ 4 := by ring)
      set m : ℝ := ∫ y, f p y ∂P
      have heq : (fun x ↦ g x ^ 2) =
          fun x ↦ f p x ^ 2 - (2 * m * f p x - m ^ 2) := funext fun x ↦ by
        dsimp [g]; ring
      have hlin : Integrable (fun x ↦ 2 * m * f p x - m ^ 2) P :=
        (hf_int.const_mul (2 * m)).sub (integrable_const _)
      rw [heq, integral_sub hf_sq hlin,
        integral_sub (hf_int.const_mul (2 * m)) (integrable_const _),
        integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
      dsimp [m]; nlinarith [sq_nonneg m]
    have hfull_eq (ω : Fin n → 𝒳) :
        ‖⟪b p.1, (empRankOneOp φ c ω - popRankOneOp P φ c) (b p.2)⟫_ℝ‖ ^ 2 =
          (n : ℝ)⁻¹ ^ 2 * ‖∑ i : Fin n, X i ω‖ ^ 2 := by
      rw [FunLike.coe_sub, Pi.sub_apply, inner_sub_right, hemp_entry, hpop_entry]
      have hsub_eq : (n : ℝ)⁻¹ * ∑ i : Fin n, f p (ω i) - ∫ x, f p x ∂P =
          (n : ℝ)⁻¹ * ∑ i : Fin n, X i ω := by
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        simp only [X, g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul]
      rw [hsub_eq, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow]
    have hL2_le : ∫ ω, ‖⟪b p.1, (empRankOneOp φ c ω - popRankOneOp P φ c) (b p.2)⟫_ℝ‖ ^ 2 ∂μπ ≤
        (n : ℝ)⁻¹ * ∫ x, f p x ^ 2 ∂P := by
      simp_rw [hfull_eq, integral_const_mul, hsum_sq, hX_sq_eq, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [← mul_assoc, sq, mul_assoc (n : ℝ)⁻¹ (n : ℝ)⁻¹ (n : ℝ),
        inv_mul_cancel₀ hn_pos.ne', mul_one]
      exact mul_le_mul_of_nonneg_left hvar_le (by positivity)
    have hint_lhs : Integrable
        (fun ω ↦ ‖⟪b p.1, (empRankOneOp φ c ω - popRankOneOp P φ c) (b p.2)⟫_ℝ‖ ^ 2) μπ := by
      simp_rw [hfull_eq, Real.norm_eq_abs, sq_abs]
      have hsum_meas : AEMeasurable (fun ω ↦ ∑ i : Fin n, X i ω) μπ :=
        (Finset.aemeasurable_sum Finset.univ fun i _ ↦ hX_meas i).congr
          (Eventually.of_forall fun ω ↦ Finset.sum_apply ω Finset.univ _)
      exact ((MemLp.of_bound hsum_meas.aestronglyMeasurable
        ((n : ℝ) * (2 * B ^ 2)) (Eventually.of_forall fun ω ↦ by
          calc ‖∑ i : Fin n, X i ω‖ ≤ ∑ i : Fin n, ‖X i ω‖ := norm_sum_le _ _
            _ ≤ ∑ _i : Fin n, 2 * B ^ 2 := Finset.sum_le_sum fun i _ ↦ by
                have hmean_bd : |∫ y, f p y ∂P| ≤ B ^ 2 :=
                  (norm_integral_le_integral_norm _).trans
                    ((integral_mono_ae ((Integrable.of_bound (hf_meas p).aestronglyMeasurable
                      (B ^ 2) (Eventually.of_forall fun y ↦ hf_bd p y)).norm) (integrable_const _)
                      (Eventually.of_forall fun y ↦ hf_bd p y)).trans (by simp))
                change |f p (ω i) - ∫ y, f p y ∂P| ≤ 2 * B ^ 2
                linarith [abs_sub (f p (ω i)) (∫ y, f p y ∂P), hf_bd p (ω i)]
            _ = (n : ℝ) * (2 * B ^ 2) := by simp)).integrable_sq).const_mul _
    rw [show (fun ω ↦ ‖⟪b p.1, (empRankOneOp φ c ω - popRankOneOp P φ c) (b p.2)⟫_ℝ‖ₑ ^ 2) =
        fun ω ↦ ENNReal.ofReal
          (‖⟪b p.1, (empRankOneOp φ c ω - popRankOneOp P φ c) (b p.2)⟫_ℝ‖ ^ 2) from
      funext fun ω ↦ by rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_lhs (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hL2_le
  have hE_meas (p : s × s) : AEMeasurable
      (fun ω ↦ ‖⟪b p.1, (empRankOneOp φ c ω - popRankOneOp P φ c) (b p.2)⟫_ℝ‖ₑ ^ 2) μπ := by
    refine AEMeasurable.pow_const (AEMeasurable.eNorm ?_) 2
    have heq (ω : Fin n → 𝒳) :
        ⟪b p.1, (empRankOneOp φ c ω - popRankOneOp P φ c) (b p.2)⟫_ℝ =
          (n : ℝ)⁻¹ * ∑ i : Fin n, f p (ω i) - ∫ x, f p x ∂P := by
      rw [FunLike.coe_sub, Pi.sub_apply, inner_sub_right, hemp_entry, hpop_entry]
    simp_rw [heq]
    refine (AEMeasurable.const_mul ?_ _).sub aemeasurable_const
    exact (Finset.aemeasurable_sum Finset.univ fun i _ ↦
      (hf_meas p).comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval _ i)).congr
      (Eventually.of_forall fun ω ↦ Finset.sum_apply ω Finset.univ _)
  let E : (Fin n → 𝒳) → ℝ≥0∞ := fun ω ↦
    ∑' p : s × s, ‖⟪b p.1, (empRankOneOp φ c ω - popRankOneOp P φ c) (b p.2)⟫_ℝ‖ₑ ^ 2
  have hsum_f_sq (x : 𝒳) :
      (∑' p : s × s, ENNReal.ofReal (f p x ^ 2)) ≤ ENNReal.ofReal (B ^ 4) := by
    have hpt (p : s × s) : ENNReal.ofReal (f p x ^ 2) ≤
        ‖⟪b p.1, φ x⟫_ℝ‖ₑ ^ 2 * ‖⟪φ x, b p.2⟫_ℝ‖ₑ ^ 2 := by
      dsimp [f]
      rw [mul_pow, mul_pow, ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
        ENNReal.ofReal_mul (sq_nonneg _), ← ofReal_norm, ← ofReal_norm,
        ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      refine mul_le_mul_of_nonneg_right ?_ bot_le
      refine mul_le_of_le_one_left bot_le (ENNReal.ofReal_le_one.mpr ?_)
      have hsq : |c x| ^ 2 ≤ 1 := by
        simpa [one_pow] using pow_le_pow_left₀ (abs_nonneg (c x)) (hc_bd x) 2
      simpa only [sq_abs] using hsq
    refine (tsum_le_tsum hpt).trans ?_
    rw [tsum_prod']
    simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    rw [b.tsum_enorm_sq_inner (φ x)]
    have h2 : ∑' k : s, ‖⟪φ x, b k⟫_ℝ‖ₑ ^ 2 = ‖φ x‖ₑ ^ 2 := by
      simpa only [real_inner_comm (φ x)] using b.tsum_enorm_sq_inner (φ x)
    rw [h2, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by
      calc ‖φ x‖ ^ 2 * ‖φ x‖ ^ 2 = ‖φ x‖ ^ 4 := by ring
        _ ≤ B ^ 4 := pow_le_pow_left₀ (norm_nonneg _) (hφ_bd x) 4)
  have hE_int : ∫⁻ ω, E ω ∂μπ ≤ ENNReal.ofReal (B ^ 4 / (n : ℝ)) := by
    rw [lintegral_tsum (fun p ↦ hE_meas p)]
    refine (tsum_le_tsum hentry_var).trans ?_
    have hterm_eq (p : s × s) : ENNReal.ofReal ((n : ℝ)⁻¹ * ∫ x, f p x ^ 2 ∂P) =
        ENNReal.ofReal (n : ℝ)⁻¹ * ∫⁻ x, ENNReal.ofReal (f p x ^ 2) ∂P := by
      have hf_sq : Integrable (fun x ↦ f p x ^ 2) P := Integrable.of_bound
        ((hf_meas p).pow_const 2).aestronglyMeasurable (B ^ 4) (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          calc f p x ^ 2 = |f p x| ^ 2 := (sq_abs _).symm
            _ ≤ (B ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hf_bd p x) 2
            _ = B ^ 4 := by ring)
      rw [ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _)),
        ofReal_integral_eq_lintegral_ofReal hf_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    simp_rw [hterm_eq, ENNReal.tsum_mul_left]
    rw [← lintegral_tsum (f := fun p x ↦ ENNReal.ofReal (f p x ^ 2))
      (fun p ↦ (ENNReal.measurable_ofReal.comp_aemeasurable ((hf_meas p).pow_const 2)))]
    calc ENNReal.ofReal (n : ℝ)⁻¹ * ∫⁻ x, ∑' p : s × s, ENNReal.ofReal (f p x ^ 2) ∂P
        ≤ ENNReal.ofReal (n : ℝ)⁻¹ * ∫⁻ _x, ENNReal.ofReal (B ^ 4) ∂P :=
          mul_le_mul_of_nonneg_left (lintegral_mono hsum_f_sq) bot_le
      _ = ENNReal.ofReal (B ^ 4 / (n : ℝ)) := by
          rw [lintegral_const, measure_univ, mul_one,
            ← ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _))]
          congr 1; ring
  have hsub_markov : {ω : Fin n → 𝒳 | t ≤ ‖empRankOneOp φ c ω - popRankOneOp P φ c‖} ⊆
      {ω | ENNReal.ofReal (t ^ 2) ≤ E ω} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    calc ENNReal.ofReal (t ^ 2) ≤ ‖empRankOneOp φ c ω - popRankOneOp P φ c‖ₑ ^ 2 := by
          rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ht.le hω 2)
      _ ≤ E ω := enorm_sq_op_le_tsum_basis b _
  have hE_tot : AEMeasurable E μπ := AEMeasurable.tsum hE_meas
  have hmarkov := mul_meas_ge_le_lintegral₀ hE_tot (ENNReal.ofReal (t ^ 2))
  have hfin_lhs : ENNReal.ofReal (t ^ 2) *
      μπ {ω | t ≤ ‖empRankOneOp φ c ω - popRankOneOp P φ c‖} ≤ ENNReal.ofReal (B ^ 4 / (n : ℝ)) :=
    (mul_le_mul_of_nonneg_left (measure_mono hsub_markov) bot_le).trans (hmarkov.trans hE_int)
  have ht2_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (t ^ 2) := ENNReal.ofReal_pos.mpr (sq_pos_of_pos ht)
  have hdiv : μπ {ω | t ≤ ‖empRankOneOp φ c ω - popRankOneOp P φ c‖} ≤
      ENNReal.ofReal (B ^ 4 / ((n : ℝ) * t ^ 2)) := by
    rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl ht2_pos.ne')
      (Or.inl ENNReal.ofReal_ne_top)] at hfin_lhs
    refine hfin_lhs.trans_eq ?_
    rw [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos (sq_pos_of_pos ht),
      ← ENNReal.ofReal_mul (div_nonneg (pow_nonneg hB 4) (Nat.cast_nonneg _))]
    congr 1; ring
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hdiv).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- Operator-norm concentration of `empHessianOp` around `hessianOp`:
`P({ω | t ≤ ‖empHessianOp φ ω.1 ω.2 v₀ - hessianOp PPos PNeg φ v₀‖}) ≤
  8 * B ^ 4 / (min nPos nNeg * t ^ 2)`. -/
theorem empHessianOp_sub_hessianOp_tail_le (PPos PNeg : Measure 𝒳)
    [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg] {φ : 𝒳 → H}
    (hφPos : AEMeasurable φ PPos) (hφNeg : AEMeasurable φ PNeg)
    {B : ℝ} (hφ_bd : ∀ x, ‖φ x‖ ≤ B) (v₀ : H)
    {nPos nNeg : ℕ} (hnPos : 0 < nPos) (hnNeg : 0 < nNeg) {t : ℝ} (ht : 0 < t) :
    (sampleProdMeasure PPos PNeg nPos nNeg).real
        {ω | t ≤ ‖empHessianOp φ ω.1 ω.2 v₀ - hessianOp PPos PNeg φ v₀‖} ≤
      8 * B ^ 4 / ((min nPos nNeg : ℝ) * t ^ 2) := by
  let cPos : 𝒳 → ℝ := fun x ↦ Real.sin ⟪v₀, φ x⟫_ℝ
  let cNeg : 𝒳 → ℝ := fun x ↦ Real.cos ⟪v₀, φ x⟫_ℝ
  have hcPos_m : AEMeasurable cPos PPos :=
    Real.continuous_sin.measurable.comp_aemeasurable
      ((continuous_const.inner continuous_id).measurable.comp_aemeasurable hφPos)
  have hcNeg_m : AEMeasurable cNeg PNeg :=
    Real.continuous_cos.measurable.comp_aemeasurable
      ((continuous_const.inner continuous_id).measurable.comp_aemeasurable hφNeg)
  have h1 := empRankOneOp_sub_tail_le hφPos hcPos_m (fun x ↦ Real.abs_sin_le_one _) hφ_bd
    hnPos (half_pos ht)
  have h2 := empRankOneOp_sub_tail_le hφNeg hcNeg_m (fun x ↦ Real.abs_cos_le_one _) hφ_bd
    hnNeg (half_pos ht)
  let EPos : Set (Fin nPos → 𝒳) :=
    {ω₁ | t / 2 ≤ ‖empRankOneOp φ cPos ω₁ - popRankOneOp PPos φ cPos‖}
  let ENeg : Set (Fin nNeg → 𝒳) :=
    {ω₂ | t / 2 ≤ ‖empRankOneOp φ cNeg ω₂ - popRankOneOp PNeg φ cNeg‖}
  have hsub : {ω : (Fin nPos → 𝒳) × (Fin nNeg → 𝒳) |
      t ≤ ‖empHessianOp φ ω.1 ω.2 v₀ - hessianOp PPos PNeg φ v₀‖} ⊆
      (EPos ×ˢ Set.univ) ∪ (Set.univ ×ˢ ENeg) := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω
    have heq : empHessianOp φ ω.1 ω.2 v₀ - hessianOp PPos PNeg φ v₀ =
        (empRankOneOp φ cPos ω.1 - popRankOneOp PPos φ cPos) +
        (empRankOneOp φ cNeg ω.2 - popRankOneOp PNeg φ cNeg) := by
      simp only [empHessianOp_def, hessianOp_def, empRankOneOp_def, popRankOneOp_def]
      abel
    rw [heq] at hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_prod, Set.mem_univ, and_true, true_and, not_or, not_le,
      EPos, ENeg, Set.mem_ofPred_eq] at hnot
    linarith [norm_add_le
      (empRankOneOp φ cPos ω.1 - popRankOneOp PPos φ cPos)
      (empRankOneOp φ cNeg ω.2 - popRankOneOp PNeg φ cNeg)]
  have hprodPos : (sampleProdMeasure PPos PNeg nPos nNeg).real (EPos ×ˢ Set.univ) =
      (Measure.pi fun _ : Fin nPos ↦ PPos).real EPos := by
    simp [sampleProdMeasure_def, measureReal_def, Measure.prod_prod]
  have hprodNeg : (sampleProdMeasure PPos PNeg nPos nNeg).real (Set.univ ×ˢ ENeg) =
      (Measure.pi fun _ : Fin nNeg ↦ PNeg).real ENeg := by
    simp [sampleProdMeasure_def, measureReal_def, Measure.prod_prod]
  have : Nonempty 𝒳 := nonempty_of_isProbabilityMeasure PPos
  have hB : 0 ≤ B := (norm_nonneg _).trans (hφ_bd (Classical.arbitrary 𝒳))
  have hminPos : B ^ 4 / ((nPos : ℝ) * (t / 2) ^ 2) ≤
      4 * B ^ 4 / ((min nPos nNeg : ℝ) * t ^ 2) := by
    have hle : (min nPos nNeg : ℝ) ≤ nPos := by exact_mod_cast min_le_left nPos nNeg
    have hmin_pos : (0 : ℝ) < min nPos nNeg := by positivity
    rw [show B ^ 4 / ((nPos : ℝ) * (t / 2) ^ 2) = 4 * B ^ 4 / ((nPos : ℝ) * t ^ 2) by ring]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right hle (sq_nonneg t))
  have hminNeg : B ^ 4 / ((nNeg : ℝ) * (t / 2) ^ 2) ≤
      4 * B ^ 4 / ((min nPos nNeg : ℝ) * t ^ 2) := by
    have hle : (min nPos nNeg : ℝ) ≤ nNeg := by exact_mod_cast min_le_right nPos nNeg
    have hmin_pos : (0 : ℝ) < min nPos nNeg := by positivity
    rw [show B ^ 4 / ((nNeg : ℝ) * (t / 2) ^ 2) = 4 * B ^ 4 / ((nNeg : ℝ) * t ^ 2) by ring]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right hle (sq_nonneg t))
  calc (sampleProdMeasure PPos PNeg nPos nNeg).real
          {ω | t ≤ ‖empHessianOp φ ω.1 ω.2 v₀ - hessianOp PPos PNeg φ v₀‖}
      ≤ (sampleProdMeasure PPos PNeg nPos nNeg).real ((EPos ×ˢ Set.univ) ∪ (Set.univ ×ˢ ENeg)) :=
        measureReal_mono hsub
    _ ≤ (sampleProdMeasure PPos PNeg nPos nNeg).real (EPos ×ˢ Set.univ) +
          (sampleProdMeasure PPos PNeg nPos nNeg).real (Set.univ ×ˢ ENeg) :=
        measureReal_union_le _ _
    _ = (Measure.pi fun _ : Fin nPos ↦ PPos).real EPos +
          (Measure.pi fun _ : Fin nNeg ↦ PNeg).real ENeg := by rw [hprodPos, hprodNeg]
    _ ≤ B ^ 4 / ((nPos : ℝ) * (t / 2) ^ 2) + B ^ 4 / ((nNeg : ℝ) * (t / 2) ^ 2) :=
        add_le_add h1 h2
    _ ≤ 4 * B ^ 4 / ((min nPos nNeg : ℝ) * t ^ 2) + 4 * B ^ 4 / ((min nPos nNeg : ℝ) * t ^ 2) :=
        add_le_add hminPos hminNeg
    _ = 8 * B ^ 4 / ((min nPos nNeg : ℝ) * t ^ 2) := by ring

end OperatorConcentration

end Papers.arxiv_2110_09651
