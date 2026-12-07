module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linjian Ma, Edgar Solomonik, "Fast and
   Accurate Randomized Algorithms for Low-rank Tensor Decompositions", arXiv:2104.01101,
   https://arxiv.org/abs/2104.01101. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorSketch
public import Papers.arxiv_2104_01101.GaussianWishartBound

/-!
# Factor Matrix Initialization via Randomized Range Finder

This module formalizes the randomized range finder initialization (`Init-RRF`, Algorithm 3) and
subspace approximation theorem (Theorem 5.1) of Linjian Ma and Edgar Solomonik,
*Fast and Accurate Randomized Algorithms for Low-rank Tensor Decompositions*
(`arXiv:2104.01101v2`, Section 5, `contents/init.tex`), under standard Lean axioms:

1. **Composite sketching matrices (`compositeSketchMatrix`, `IsCompositeSketchingEnsemble`,
   `exists_compositeSketchingEnsemble`)**: formalization of Definition 5 (``),
   `S = T * G ∈ ℝ^{s × k₁}` where `T = (Matrix.countSketchOp h sign)ᵀ ∈ ℝ^{s × k₂}` is a
   CountSketch matrix and `G ∈ ℝ^{k₂ × k₁}` has i.i.d. centered normal entries of variance
   `1 / k₁`.
2. **Low-rank subspace approximation via composite sketching
   (`compositeSketch_good_lowrank_subspace`, `initRRF_good_lowrank_subspace`)**: proof of Theorem
   5.1 (``) and Algorithm 3 / eq. (5.1) (``,
   ``), combining CountSketch oblivious subspace embedding and approximate
   matrix multiplication with Gaussian-Wishart inverse-trace expectation to show
   `‖T - Q Qᵀ T‖_F^2 ≤ (1 + ε) ‖T - T_tilde‖_F^2` with probability at least `0.99` for
   `k₁ = O(R / ε)` and `k₂ = O(R^2 + R / ε)`.
-/

public section

namespace Papers.arxiv_2104_01101

open MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace ENNReal NNReal

/-! ### 1. Composite Sketching Matrix (``) -/

/-- Composite sketching matrix `S = T * G ∈ ℝ^{s × k₁}` (``), where
`T = (Matrix.countSketchOp h sign)ᵀ ∈ ℝ^{s × k₂}` is the transpose of a CountSketch matrix
and `G ∈ ℝ^{k₂ × k₁}` is a Gaussian matrix. -/
def compositeSketchMatrix {s k₂ k₁ : ℕ} (h : Fin s → Fin k₂) (sign : Fin s → ℝ)
    (G : Matrix (Fin k₂) (Fin k₁) ℝ) : Matrix (Fin s) (Fin k₁) ℝ :=
  (Matrix.countSketchOp h sign)ᵀ * G

/-- Definitional expansion of `compositeSketchMatrix`. -/
theorem compositeSketchMatrix_def {s k₂ k₁ : ℕ} (h : Fin s → Fin k₂) (sign : Fin s → ℝ)
    (G : Matrix (Fin k₂) (Fin k₁) ℝ) :
    compositeSketchMatrix h sign G = (Matrix.countSketchOp h sign)ᵀ * G := by rfl

/-- Entrywise evaluation of `compositeSketchMatrix`. -/
@[simp, grind =]
theorem compositeSketchMatrix_apply {s k₂ k₁ : ℕ} (h : Fin s → Fin k₂) (sign : Fin s → ℝ)
    (G : Matrix (Fin k₂) (Fin k₁) ℝ) (i : Fin s) (j : Fin k₁) :
    compositeSketchMatrix h sign G i j = sign i * G (h i) j := by
  rw [compositeSketchMatrix_def, Matrix.mul_apply]
  rw [Finset.sum_eq_single (h i)]
  · simp [Matrix.countSketchOp_apply]
  · intro b _ hb
    rw [Matrix.transpose_apply, Matrix.countSketchOp_apply,
      ite_eq_right (fun h_eq ↦ absurd h_eq hb), zero_mul]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Measurability of `compositeSketchMatrix` from measurability of `(h, sign, G)`. -/
theorem measurable_compositeSketchMatrix {Ω : Type*} [MeasurableSpace Ω] {s k₂ k₁ : ℕ}
    {h : Ω → Fin s → Fin k₂} {sign : Ω → Fin s → ℝ} {G : Ω → Matrix (Fin k₂) (Fin k₁) ℝ}
    (hh : ∀ i, Measurable fun ω ↦ h ω i) (hsign : ∀ i, Measurable fun ω ↦ sign ω i)
    (hG : Measurable G) :
    Measurable fun ω ↦ compositeSketchMatrix (h ω) (sign ω) (G ω) := by
  rw [Matrix.measurable_iff]
  intro i j
  simp_rw [compositeSketchMatrix_apply]
  have hGh : Measurable fun ω ↦ G ω (h ω i) j := by
    have hsum : (fun ω ↦ G ω (h ω i) j) =
        fun ω ↦ ∑ b : Fin k₂, if h ω i = b then G ω b j else 0 := by
      ext ω
      rw [Finset.sum_eq_single (h ω i)]
      · simp
      · intro b _ hb; simp [hb.symm]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hsum]
    exact Finset.measurable_sum Finset.univ fun b _ ↦
      Measurable.ite ((hh i) (measurableSet_singleton b))
        ((Matrix.measurable_iff.mp hG) b j) measurable_const
  exact (hsign i).mul hGh

/-- Joint distribution predicate for a composite sketching ensemble
`S = (countSketchOp h sign)ᵀ * G` (``): `(h, sign)` is an independent
pair of a 3-wise uniform hash family and a 4-wise independent Rademacher sign family, `G` has
measurable i.i.d. centered normal entries of variance `1 / k₁`, and `(h, sign)` is independent
of `G`. -/
def IsCompositeSketchingEnsemble {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {s k₂ k₁ : ℕ}
    (h : Ω → Fin s → Fin k₂) (sign : Ω → Fin s → ℝ)
    (G : Ω → Matrix (Fin k₂) (Fin k₁) ℝ) : Prop :=
  IndepFun h sign μ ∧
  Matrix.IsThreeWiseUniformHash μ h ∧
  Matrix.IsFourWiseRademacherSign μ sign ∧
  (∀ (i : Fin k₂) (j : Fin k₁), Measurable fun ω ↦ G ω i j) ∧
  iIndepFun (fun p : Fin k₂ × Fin k₁ ↦ fun ω ↦ G ω p.1 p.2) μ ∧
  (∀ (i : Fin k₂) (j : Fin k₁),
    HasLaw (fun ω ↦ G ω i j) (gaussianReal 0 ⟨1 / (k₁ : ℝ), by positivity⟩) μ) ∧
  IndepFun (fun ω ↦ (h ω, sign ω)) G μ

/-- Definitional expansion of `IsCompositeSketchingEnsemble`. -/
theorem isCompositeSketchingEnsemble_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {s k₂ k₁ : ℕ} (h : Ω → Fin s → Fin k₂) (sign : Ω → Fin s → ℝ)
    (G : Ω → Matrix (Fin k₂) (Fin k₁) ℝ) :
    IsCompositeSketchingEnsemble μ h sign G ↔
      IndepFun h sign μ ∧
      Matrix.IsThreeWiseUniformHash μ h ∧
      Matrix.IsFourWiseRademacherSign μ sign ∧
      (∀ (i : Fin k₂) (j : Fin k₁), Measurable fun ω ↦ G ω i j) ∧
      iIndepFun (fun p : Fin k₂ × Fin k₁ ↦ fun ω ↦ G ω p.1 p.2) μ ∧
      (∀ (i : Fin k₂) (j : Fin k₁),
        HasLaw (fun ω ↦ G ω i j) (gaussianReal 0 ⟨1 / (k₁ : ℝ), by positivity⟩) μ) ∧
      IndepFun (fun ω ↦ (h ω, sign ω)) G μ := by
  rfl

/-- Simplification characterization of `IsCompositeSketchingEnsemble`. -/
@[simp, grind =]
theorem isCompositeSketchingEnsemble_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s k₂ k₁ : ℕ} {h : Ω → Fin s → Fin k₂} {sign : Ω → Fin s → ℝ}
    {G : Ω → Matrix (Fin k₂) (Fin k₁) ℝ} :
    IsCompositeSketchingEnsemble μ h sign G ↔
      IndepFun h sign μ ∧
      Matrix.IsThreeWiseUniformHash μ h ∧
      Matrix.IsFourWiseRademacherSign μ sign ∧
      (∀ (i : Fin k₂) (j : Fin k₁), Measurable fun ω ↦ G ω i j) ∧
      iIndepFun (fun p : Fin k₂ × Fin k₁ ↦ fun ω ↦ G ω p.1 p.2) μ ∧
      (∀ (i : Fin k₂) (j : Fin k₁),
        HasLaw (fun ω ↦ G ω i j) (gaussianReal 0 ⟨1 / (k₁ : ℝ), by positivity⟩) μ) ∧
      IndepFun (fun ω ↦ (h ω, sign ω)) G μ := by
  rfl

/-- Measurability of `G` under `IsCompositeSketchingEnsemble`. -/
theorem IsCompositeSketchingEnsemble.measurable_G {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s k₂ k₁ : ℕ} {h : Ω → Fin s → Fin k₂} {sign : Ω → Fin s → ℝ}
    {G : Ω → Matrix (Fin k₂) (Fin k₁) ℝ}
    (hens : IsCompositeSketchingEnsemble μ h sign G) : Measurable G := by
  rw [Matrix.measurable_iff]
  exact hens.2.2.2.1

/-- Measurability of `compositeSketchMatrix` under `IsCompositeSketchingEnsemble`. -/
theorem IsCompositeSketchingEnsemble.measurable_compositeSketchMatrix {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {s k₂ k₁ : ℕ} {h : Ω → Fin s → Fin k₂}
    {sign : Ω → Fin s → ℝ} {G : Ω → Matrix (Fin k₂) (Fin k₁) ℝ}
    (hens : IsCompositeSketchingEnsemble μ h sign G) :
    Measurable fun ω ↦ compositeSketchMatrix (h ω) (sign ω) (G ω) :=
  Papers.arxiv_2104_01101.measurable_compositeSketchMatrix
    hens.2.1.measurable hens.2.2.1.measurable hens.measurable_G

private theorem indepFun_comp_fst_prod {Ω₁ Ω₂ α β : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace α] [MeasurableSpace β] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [IsProbabilityMeasure μ₂] {f : Ω₁ → α} {g : Ω₁ → β} (hfg : IndepFun f g μ₁) :
    IndepFun (fun ω : Ω₁ × Ω₂ ↦ f ω.1) (fun ω : Ω₁ × Ω₂ ↦ g ω.1) (μ₁.prod μ₂) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at hfg ⊢
  intro s t hs ht
  have h1 : (fun ω : Ω₁ × Ω₂ ↦ f ω.1) ⁻¹' s = (f ⁻¹' s) ×ˢ Set.univ := by ext; simp
  have h2 : (fun ω : Ω₁ × Ω₂ ↦ g ω.1) ⁻¹' t = (g ⁻¹' t) ×ˢ Set.univ := by ext; simp
  have hinter : (f ⁻¹' s) ×ˢ (Set.univ : Set Ω₂) ∩ (g ⁻¹' t) ×ˢ Set.univ =
      (f ⁻¹' s ∩ g ⁻¹' t) ×ˢ Set.univ := by ext; simp
  rw [h1, h2, hinter, Measure.prod_prod, Measure.prod_prod,
    Measure.prod_prod, measure_univ, mul_one, mul_one, mul_one]
  exact hfg s t hs ht

private theorem iIndepFun_comp_fst_prod {Ω₁ Ω₂ ι : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₂]
    {f : (i : ι) → Ω₁ → β i} (hf : iIndepFun f μ₁) :
    iIndepFun (fun i (ω : Ω₁ × Ω₂) ↦ f i ω.1) (μ₁.prod μ₂) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hf ⊢
  intro S s hs
  have hinter : (⋂ i ∈ S, (fun ω : Ω₁ × Ω₂ ↦ f i ω.1) ⁻¹' s i) =
      (⋂ i ∈ S, f i ⁻¹' s i) ×ˢ Set.univ := by
    ext ⟨ω₁, ω₂⟩; simp
  have hterm : ∀ i ∈ S, (μ₁.prod μ₂) ((fun ω : Ω₁ × Ω₂ ↦ f i ω.1) ⁻¹' s i) = μ₁ (f i ⁻¹' s i) := by
    intro i _
    have hpre : (fun ω : Ω₁ × Ω₂ ↦ f i ω.1) ⁻¹' s i = (f i ⁻¹' s i) ×ˢ Set.univ := by ext; simp
    rw [hpre, Measure.prod_prod, measure_univ, mul_one]
  rw [hinter, Measure.prod_prod, measure_univ, mul_one, Finset.prod_congr rfl hterm]
  exact hf S hs

/-- Non-vacuity and existence of a probability space carrying a composite sketching ensemble for
any dimensions `s, k₂, k₁` with `[NeZero k₂]`. -/
theorem exists_compositeSketchingEnsemble (s k₂ k₁ : ℕ) [NeZero k₂] :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (h : Ω → Fin s → Fin k₂) (sign : Ω → Fin s → ℝ)
      (G : Ω → Matrix (Fin k₂) (Fin k₁) ℝ),
      IsProbabilityMeasure μ ∧ IsCompositeSketchingEnsemble μ h sign G := by
  obtain ⟨Ω₁, mΩ₁, μ₁, H₁, S₁, hprob₁, _, hind₁, hH₁, hS₁⟩ :=
    Matrix.exists_tensorSketch_prob_space 1 k₂ (fun _ : Fin 1 ↦ Fin s)
  let v : ℝ≥0 := ⟨1 / (k₁ : ℝ), by positivity⟩
  let Ω₂ := Fin k₂ × Fin k₁ → ℝ
  let μ₂ : Measure Ω₂ := Measure.pi fun _ : Fin k₂ × Fin k₁ ↦ gaussianReal 0 v
  let G₂ : Ω₂ → Matrix (Fin k₂) (Fin k₁) ℝ := fun ω₂ i j ↦ ω₂ (i, j)
  have hG₂_meas : Measurable G₂ := by
    rw [Matrix.measurable_iff]
    exact fun i j ↦ measurable_pi_apply (i, j)
  let h : Ω₁ × Ω₂ → Fin s → Fin k₂ := fun ω ↦ H₁ 0 ω.1
  let sign : Ω₁ × Ω₂ → Fin s → ℝ := fun ω ↦ S₁ 0 ω.1
  let G : Ω₁ × Ω₂ → Matrix (Fin k₂) (Fin k₁) ℝ := fun ω ↦ G₂ ω.2
  have hh₁_meas : Measurable (H₁ 0) := (hH₁ 0).measurable_pi
  have hsign₁_meas : Measurable (S₁ 0) := (hS₁ 0).measurable_pi
  have hmp₁ : MeasurePreserving (Prod.fst : Ω₁ × Ω₂ → Ω₁) (μ₁.prod μ₂) μ₁ :=
    MeasureTheory.measurePreserving_fst
  have hH₁_unp := Matrix.isThreeWiseUniformHash_iff.mp (hH₁ 0)
  have hS₁_unp := Matrix.isFourWiseRademacherSign_iff.mp (hS₁ 0)
  refine ⟨Ω₁ × Ω₂, inferInstance, μ₁.prod μ₂, h, sign, G, inferInstance,
    indepFun_comp_fst_prod (hind₁ 0), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.isThreeWiseUniformHash_iff]
    refine ⟨fun i ↦ ((hH₁ 0).measurable i).comp measurable_fst, fun i b ↦ ?_,
      fun i₁ i₂ hne ↦ indepFun_comp_fst_prod (hH₁_unp.2.2.1 i₁ i₂ hne),
      fun i₁ i₂ i₃ h12 h13 h23 ↦ indepFun_comp_fst_prod (hH₁_unp.2.2.2 i₁ i₂ i₃ h12 h13 h23)⟩
    have hpre : {ω : Ω₁ × Ω₂ | h ω i = b} = {ω₁ | H₁ 0 ω₁ i = b} ×ˢ Set.univ := by ext; simp [h]
    rw [hpre, Measure.real, Measure.prod_prod, measure_univ, mul_one]
    exact (hH₁ 0).measureReal_eq i b
  · rw [Matrix.isFourWiseRademacherSign_iff]
    refine ⟨fun i ↦ ((hS₁ 0).measurable i).comp measurable_fst,
      fun ω i ↦ hS₁_unp.2.1 ω.1 i, fun i ↦ ?_,
      fun i₁ i₂ hne ↦ indepFun_comp_fst_prod (hS₁_unp.2.2.2.1 i₁ i₂ hne),
      fun i₁ i₂ i₃ hinj ↦ iIndepFun_comp_fst_prod (hS₁_unp.2.2.2.2.1 i₁ i₂ i₃ hinj),
      fun i₁ i₂ i₃ i₄ hinj ↦ iIndepFun_comp_fst_prod (hS₁_unp.2.2.2.2.2 i₁ i₂ i₃ i₄ hinj)⟩
    have hint_eq : (∫ ω : Ω₁ × Ω₂, sign ω i ∂(μ₁.prod μ₂)) = ∫ ω₁, S₁ 0 ω₁ i ∂μ₁ := by
      have hmap := integral_map (μ := μ₁.prod μ₂) (φ := Prod.fst)
        measurable_fst.aemeasurable ((hS₁ 0).measurable i).aestronglyMeasurable
      rw [hmp₁.map_eq] at hmap
      exact hmap.symm
    rw [hint_eq]
    exact hS₁_unp.2.2.1 i
  · exact fun i j ↦ (measurable_pi_apply (i, j)).comp measurable_snd
  · have hpi := iIndepFun_pi (μ := fun _ : Fin k₂ × Fin k₁ ↦ gaussianReal 0 v)
      (X := fun _ x ↦ x) (fun _ ↦ aemeasurable_id)
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hpi ⊢
    intro S s hs
    have hinter : (⋂ p ∈ S, (fun ω : Ω₁ × Ω₂ ↦ G ω p.1 p.2) ⁻¹' s p) =
        Set.univ ×ˢ (⋂ p ∈ S, (fun ω₂ : Ω₂ ↦ ω₂ p) ⁻¹' s p) := by
      ext ⟨ω₁, ω₂⟩; simp [G, G₂]
    have hterm : ∀ p ∈ S,
        (μ₁.prod μ₂) ((fun ω : Ω₁ × Ω₂ ↦ G ω p.1 p.2) ⁻¹' s p) =
          μ₂ ((fun ω₂ : Ω₂ ↦ ω₂ p) ⁻¹' s p) := by
      intro p _
      have hpre : (fun ω : Ω₁ × Ω₂ ↦ G ω p.1 p.2) ⁻¹' s p =
          Set.univ ×ˢ ((fun ω₂ : Ω₂ ↦ ω₂ p) ⁻¹' s p) := by ext; simp [G, G₂]
      rw [hpre, Measure.prod_prod, measure_univ, one_mul]
    rw [hinter, Measure.prod_prod, measure_univ, one_mul, Finset.prod_congr rfl hterm]
    exact hpi S hs
  · intro i j
    refine ⟨?_, ?_⟩
    · exact ((measurable_pi_apply (i, j)).comp measurable_snd).aemeasurable
    · rw [show (fun ω : Ω₁ × Ω₂ ↦ G ω i j) = (fun ω₂ : Ω₂ ↦ ω₂ (i, j)) ∘ Prod.snd by rfl,
        ← Measure.map_map (measurable_pi_apply (i, j)) measurable_snd, Measure.map_snd_prod]
      simp only [measure_univ, one_smul]
      exact (measurePreserving_eval (fun _ : Fin k₂ × Fin k₁ ↦ gaussianReal 0 v) (i, j)).map_eq
  · exact indepFun_prod (hh₁_meas.prodMk hsign₁_meas) hG₂_meas

/-! ### 2. Deterministic Subspace Projection Bound & Full SVD Split -/

private theorem deterministic_subspace_proj_bound {m n R q k₁ r : ℕ}
    (T : Matrix (Fin m) (Fin n) ℝ)
    {V₁ : Matrix (Fin n) (Fin R) ℝ} (hV₁ : V₁.IsOrthonormalCols)
    {V₂ : Matrix (Fin n) (Fin q) ℝ} (hV₂ : V₂.IsOrthonormalCols)
    (hV₁₂ : V₁ᵀ * V₂ = 0) (hV_sum : V₁ * V₁ᵀ + V₂ * V₂ᵀ = 1)
    (S : Matrix (Fin n) (Fin k₁) ℝ) (X₀ : Matrix (Fin k₁) (Fin R) ℝ)
    (hX₀ : (V₁ᵀ * S) * X₀ = 1)
    {U : Matrix (Fin m) (Fin r) ℝ} (hU : U.IsOrthonormalCols)
    (hUB : U * Uᵀ * (T * S) = T * S) :
    ‖T - U * Uᵀ * T‖ ^ 2 ≤ ‖T * V₂‖ ^ 2 + ‖(T * V₂) * (V₂ᵀ * S) * X₀‖ ^ 2 := by
  let P_orth : Matrix (Fin m) (Fin m) ℝ := 1 - U * Uᵀ
  have hP_B : P_orth * (T * S) = 0 := by
    simp [P_orth, Matrix.sub_mul, hUB]
  have hTU : T - U * Uᵀ * T = P_orth * (T - (T * S) * (X₀ * V₁ᵀ)) := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc P_orth (T * S) (X₀ * V₁ᵀ), hP_B, Matrix.zero_mul,
      sub_zero]
    simp [P_orth, Matrix.sub_mul]
  have hT_split : T = (T * V₁) * V₁ᵀ + (T * V₂) * V₂ᵀ := by
    calc T = T * (V₁ * V₁ᵀ + V₂ * V₂ᵀ) := by rw [hV_sum, Matrix.mul_one]
      _ = (T * V₁) * V₁ᵀ + (T * V₂) * V₂ᵀ := by simp [Matrix.mul_add, Matrix.mul_assoc]
  have hTS_split : T * S = (T * V₁) * (V₁ᵀ * S) + (T * V₂) * (V₂ᵀ * S) := by
    conv_lhs => rw [hT_split]
    simp [Matrix.add_mul, Matrix.mul_assoc]
  have hT_sub : T - (T * S) * (X₀ * V₁ᵀ) =
      (T * V₂) * V₂ᵀ - ((T * V₂) * (V₂ᵀ * S) * X₀) * V₁ᵀ := by
    have h1 : (T * S) * (X₀ * V₁ᵀ) = (T * V₁) * V₁ᵀ + ((T * V₂) * (V₂ᵀ * S) * X₀) * V₁ᵀ := by
      rw [hTS_split, Matrix.add_mul]
      congr 1
      · calc ((T * V₁) * (V₁ᵀ * S)) * (X₀ * V₁ᵀ)
            = (T * V₁) * ((V₁ᵀ * S) * X₀) * V₁ᵀ := by simp only [Matrix.mul_assoc]
          _ = (T * V₁) * V₁ᵀ := by rw [hX₀, Matrix.mul_one]
      · simp only [Matrix.mul_assoc]
    calc T - (T * S) * (X₀ * V₁ᵀ)
        = ((T * V₁) * V₁ᵀ + (T * V₂) * V₂ᵀ) -
            ((T * V₁) * V₁ᵀ + ((T * V₂) * (V₂ᵀ * S) * X₀) * V₁ᵀ) := by
          rw [← hT_split, h1]
      _ = (T * V₂) * V₂ᵀ - ((T * V₂) * (V₂ᵀ * S) * X₀) * V₁ᵀ := by abel
  calc ‖T - U * Uᵀ * T‖ ^ 2
      = ‖P_orth * (T - (T * S) * (X₀ * V₁ᵀ))‖ ^ 2 := by rw [hTU]
    _ ≤ ‖T - (T * S) * (X₀ * V₁ᵀ)‖ ^ 2 := frobenius_norm_sq_sub_orth_proj_le hU _
    _ = ‖(T * V₂) * V₂ᵀ - ((T * V₂) * (V₂ᵀ * S) * X₀) * V₁ᵀ‖ ^ 2 := by rw [hT_sub]
    _ = ‖T * V₂‖ ^ 2 + ‖(T * V₂) * (V₂ᵀ * S) * X₀‖ ^ 2 :=
      frobenius_norm_sq_orth_cols_sub hV₁ hV₂ hV₁₂ _ _

private theorem exists_rightSingular_split {m n R : ℕ}
    (T : Matrix (Fin m) (Fin n) ℝ) (hRn : R ≤ n)
    {Ttilde : Matrix (Fin m) (Fin n) ℝ} (hTtilde : IsBestRankApprox T Ttilde R) :
    ∃ (V₁ : Matrix (Fin n) (Fin R) ℝ) (V₂ : Matrix (Fin n) (Fin (n - R)) ℝ),
      V₁.IsOrthonormalCols ∧ V₂.IsOrthonormalCols ∧
      V₁ᵀ * V₂ = 0 ∧ V₁ * V₁ᵀ + V₂ * V₂ᵀ = 1 ∧
      ‖T * V₂‖ ^ 2 = ‖T - Ttilde‖ ^ 2 := by
  let D := Matrix.canonicalFullSVD T
  have hD : D.IsFullSVD T := Matrix.isFullSVD_canonicalFullSVD T
  have hU_orth : D.U ∈ Matrix.orthogonalGroup (Fin m) ℝ := hD.1
  have hV_orth : D.V ∈ Matrix.orthogonalGroup (Fin n) ℝ := hD.2.1
  have hUtU : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hU_orth
  have hVtV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hV_orth
  have hVVt : D.V * D.Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hV_orth
  let f₁ : Fin R → Fin n := Fin.castLE hRn
  let f₂ : Fin (n - R) → Fin n := fun j ↦ ⟨R + j.1, by omega⟩
  let V₁ : Matrix (Fin n) (Fin R) ℝ := D.V.submatrix id f₁
  let V₂ : Matrix (Fin n) (Fin (n - R)) ℝ := D.V.submatrix id f₂
  have hV₁ : V₁.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext a b
    have h := congrFun (congrFun hVtV (f₁ a)) (f₁ b)
    simpa [V₁, Matrix.mul_apply, Matrix.one_apply, f₁, Fin.ext_iff] using h
  have hV₂ : V₂.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext a b
    have h := congrFun (congrFun hVtV (f₂ a)) (f₂ b)
    simpa [V₂, Matrix.mul_apply, Matrix.one_apply, f₂, Fin.ext_iff] using h
  have hV₁₂ : V₁ᵀ * V₂ = 0 := by
    ext a b
    have h := congrFun (congrFun hVtV (f₁ a)) (f₂ b)
    have hne : f₁ a ≠ f₂ b := by
      intro heq
      have hval := congrArg Fin.val heq
      dsimp [f₁, f₂] at hval; omega
    simpa [V₁, V₂, Matrix.mul_apply, Matrix.one_apply, hne] using h
  have hV_sum : V₁ * V₁ᵀ + V₂ * V₂ᵀ = 1 := by
    ext i j
    have h := congrFun (congrFun hVVt i) j
    have hcast : R + (n - R) = n := by omega
    have hsum : ∑ c : Fin n, D.V i c * D.V j c =
        ∑ a : Fin R, D.V i (f₁ a) * D.V j (f₁ a) +
        ∑ b : Fin (n - R), D.V i (f₂ b) * D.V j (f₂ b) := by
      rw [← Equiv.sum_comp (finCongr hcast), Fin.sum_univ_add]
      congr 1
    simpa [V₁, V₂, Matrix.mul_apply, hsum] using h
  refine ⟨V₁, V₂, hV₁, hV₂, hV₁₂, hV_sum, ?_⟩
  have hU_cols : D.U.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr hUtU
  have hTV₂_eq : T * V₂ = D.U * (D.sigmaMatrix * (D.Vᵀ * V₂)) := by
    have hTeq : T = D.U * D.sigmaMatrix * D.Vᵀ := hD.2.2.2.2
    rw [hTeq]; simp only [Matrix.mul_assoc]
  rw [hTV₂_eq, hU_cols.frobenius_norm_mul_left_eq, norm_sub_rev T Ttilde,
    frobenius_norm_sub_sq_eq_tail_singularValue hTtilde]
  have hs_eq : ∀ idx : Fin (min m n), D.s idx = T.singularValue idx.1 := fun idx ↦ by
    have h := hD.toOrderedThinSVD.singularValues_eq idx
    simpa [Matrix.singularValue_def] using h
  have hentry : ∀ (i : Fin m) (b : Fin (n - R)),
      (D.sigmaMatrix * (D.Vᵀ * V₂)) i b =
        if i.1 = R + b.1 then T.singularValue i.1 else 0 := fun i b ↦ by
    have hcol : ∀ c : Fin n, (D.Vᵀ * V₂) c b = if c = f₂ b then 1 else 0 := fun c ↦ by
      have h := congrFun (congrFun hVtV c) (f₂ b)
      simpa [V₂, Matrix.mul_apply, Matrix.one_apply] using h
    rw [Matrix.mul_apply, Finset.sum_eq_single (f₂ b)]
    · simp only [hcol (f₂ b), ↓reduceIte, mul_one, Matrix.FullSVD.sigmaMatrix_apply]
      dsimp only [f₂]
      split_ifs with h
      · rw [hs_eq]
      · rfl
    · intro c _ hc
      rw [hcol c, ite_eq_right (fun h_eq ↦ absurd h_eq hc), mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [frobenius_norm_sq_eq_sum_sq_entries, Finset.sum_comm]
  have hinner : ∀ b : Fin (n - R),
      (∑ i : Fin m, (D.sigmaMatrix * (D.Vᵀ * V₂)) i b ^ 2) =
        if R + b.1 < m then T.singularValue (R + b.1) ^ 2 else 0 := fun b ↦ by
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨R + b.1, h⟩]
      · simp [hentry ⟨R + b.1, h⟩ b]
      · intro i _ hi
        have hne : i.1 ≠ R + b.1 := fun heq ↦ hi (Fin.ext heq)
        rw [hentry i b, ite_eq_right (fun h_eq ↦ absurd h_eq hne), sq, zero_mul]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : i.1 ≠ R + b.1 := by omega
      rw [hentry i b, ite_eq_right (fun h_eq ↦ absurd h_eq hne), sq, zero_mul]
  simp_rw [hinner]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij
    (fun (b : Fin (n - R)) (hb : b ∈ Finset.univ.filter (fun b : Fin (n - R) ↦ R + b.1 < m)) ↦
      (⟨R + b.1, Nat.lt_min.2 ⟨by omega, (Finset.mem_filter.mp hb).2⟩⟩ : Fin (min n m)))
    (fun b _ ↦ by simp)
    (fun b₁ _ b₂ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    (fun idx hidx ↦ by
      have hR_le : R ≤ idx.1 := (Finset.mem_filter.mp hidx).2
      have hlt_n : idx.1 < n := lt_of_lt_of_le idx.2 (Nat.min_le_left n m)
      have hlt_m : idx.1 < m := lt_of_lt_of_le idx.2 (Nat.min_le_right n m)
      exact ⟨⟨idx.1 - R, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
        Fin.ext (Nat.add_sub_of_le hR_le)⟩)
    (fun _ _ ↦ rfl)

/-! ### 3. Orthonormal Basis, Spectral Norm, and Algebraic Decomposition Helpers -/

private theorem frobenius_norm_sq_eq_sum_sq_fintype {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) : ‖M‖ ^ 2 = ∑ i : α, ∑ j : β, M i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.diag, Matrix.mul_apply, sq]

private theorem frobenius_norm_sq_transpose {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) : ‖Mᵀ‖ ^ 2 = ‖M‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq_fintype, frobenius_norm_sq_eq_sum_sq_fintype, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp

private theorem exists_orthonormal_colSpace_basis {m n : ℕ} (P : Matrix (Fin m) (Fin n) ℝ) :
    ∃ Q : Matrix (Fin m) (Fin P.rank) ℝ, Q.IsOrthonormalCols ∧
      LinearMap.range P.toEuclideanLin = LinearMap.range Q.toEuclideanLin := by
  obtain ⟨Q, R₀, hQ, hPQR⟩ := Matrix.exists_real_colSpace_factor P
  have hR₀_rank : R₀.rank = Fintype.card (Fin P.rank) := by
    refine le_antisymm R₀.rank_le_card_height ?_
    calc Fintype.card (Fin P.rank) = P.rank := Fintype.card_fin P.rank
      _ = (Q * R₀).rank := congrArg Matrix.rank hPQR
      _ ≤ R₀.rank := Matrix.rank_mul_le_right Q R₀
  have hsurj : Function.Surjective R₀.mulVec :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mpr hR₀_rank
  have hmulP : ∀ u : Fin n → ℝ, P *ᵥ u = Q *ᵥ (R₀ *ᵥ u) := fun u ↦ by
    rw [Matrix.mulVec_mulVec, ← hPQR]
  refine ⟨Q, hQ, le_antisymm ?_ ?_⟩
  · rintro _ ⟨x, rfl⟩
    refine ⟨R₀.toEuclideanLin x, WithLp.ofLp_injective 2 ?_⟩
    change Q *ᵥ (R₀ *ᵥ x.ofLp) = P *ᵥ x.ofLp
    exact (hmulP x.ofLp).symm
  · rintro _ ⟨y, rfl⟩
    obtain ⟨v, hv⟩ := hsurj y.ofLp
    refine ⟨WithLp.toLp 2 v, WithLp.ofLp_injective 2 ?_⟩
    change P *ᵥ v = Q *ᵥ y.ofLp
    rw [hmulP, hv]

private theorem proj_eq_of_isTopLeftSingularBasis_of_rank_le {m α : Type*} [Fintype m]
    [DecidableEq m] [Fintype α] [DecidableEq α] {M : Matrix m α ℝ} {r : ℕ} (hrank : M.rank ≤ r)
    {U : Matrix m (Fin r) ℝ} (hU : Matrix.IsTopLeftSingularBasis M r U) :
    U * Uᵀ * M = M := by
  rw [Matrix.isTopLeftSingularBasis_def] at hU
  have hker : ∀ y ∈ (LinearMap.range U.toEuclideanLin)ᗮ, Mᵀ.toEuclideanLin y = 0 := fun y hy ↦ by
    have hle := hU.2.2.2 y hy
    rw [Matrix.singularValue_eq_zero_of_rank_le hrank, zero_mul] at hle
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  have hle : LinearMap.range M.toEuclideanLin ≤ LinearMap.range U.toEuclideanLin := by
    rw [← Submodule.orthogonal_orthogonal (LinearMap.range U.toEuclideanLin)]
    rintro _ ⟨v, rfl⟩ y hy
    have hconj : Mᴴ = Mᵀ := by ext i j; simp
    rw [real_inner_comm, ← LinearMap.adjoint_inner_right,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hconj, hker y hy, inner_zero_right]
  apply Matrix.toEuclideanLin.injective; ext v i
  have hm : (U * Uᵀ * M).toEuclideanLin v = (U * Uᵀ).toEuclideanLin (M.toEuclideanLin v) :=
    WithLp.ofLp_injective 2 (by simp [Matrix.mulVec_mulVec])
  rw [hm]
  exact congrArg (fun w : EuclideanSpace ℝ m ↦ w i)
    ((ContinuousLinearMap.ext_iff.mp hU.1.toEuclideanLin_mul_transpose_eq_starProjection
      (M.toEuclideanLin v)).trans (Submodule.starProjection_eq_self_iff.mpr (hle ⟨v, rfl⟩)))

private theorem frobenius_norm_sq_le_of_proj_range {m r k n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) {B : Matrix (Fin m) (Fin k) ℝ}
    {U : Matrix (Fin m) (Fin r) ℝ} (hU : U.IsOrthonormalCols)
    (hUB : U * Uᵀ * B = B) :
    ‖M - U * Uᵀ * M‖ ^ 2 ≤ ‖M - colSpaceProjector B * M‖ ^ 2 := by
  have hP0 : (1 - U * Uᵀ) * colSpaceProjector B = 0 := by
    rw [colSpaceProjector_def, ← Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, hUB,
      sub_self, Matrix.zero_mul]
  have hfac : M - U * Uᵀ * M = (1 - U * Uᵀ) * (M - colSpaceProjector B * M) := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc (1 - U * Uᵀ) (colSpaceProjector B) M, hP0,
      Matrix.zero_mul, sub_zero, Matrix.sub_mul, Matrix.one_mul]
  rw [hfac]
  exact frobenius_norm_sq_sub_orth_proj_le hU _

private theorem spectralNorm_inv_le_sqrt_two_of_subspaceEmbedding {n R k₂ : ℕ}
    {V₁ : Matrix (Fin n) (Fin R) ℝ} (hV₁ : V₁.IsOrthonormalCols)
    {Φ : Matrix (Fin k₂) (Fin n) ℝ}
    (hemb : Φ.IsSubspaceEmbedding (LinearMap.range V₁.toEuclideanLin) (1 / 2))
    {Q₁ : Matrix (Fin k₂) (Fin R) ℝ} (hQ₁ : Q₁.IsOrthonormalCols)
    {R₁ : Matrix (Fin R) (Fin R) ℝ} (hR₁ : IsUnit R₁)
    (hQR : Φ * V₁ = Q₁ * R₁) :
    R₁⁻¹.spectralNorm ≤ Real.sqrt 2 := by
  open scoped Matrix.Norms.L2Operator in
  rw [Matrix.spectralNorm_eq_l2OpNorm, Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg 2) fun x ↦ ?_
  have hR₁_det : IsUnit R₁.det := (Matrix.isUnit_iff_isUnit_det R₁).mp hR₁
  have hmul_lin : ∀ {p q r : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
      (B : Matrix (Fin q) (Fin r) ℝ) (v : EuclideanSpace ℝ (Fin r)),
      (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := fun A B v ↦
    WithLp.ofLp_injective 2 (by simp [Matrix.mulVec_mulVec])
  let y : EuclideanSpace ℝ (Fin R) := R₁⁻¹.toEuclideanLin x
  have hR₁y : R₁.toEuclideanLin y = x := by
    apply WithLp.ofLp_injective 2
    change R₁ *ᵥ (R₁⁻¹ *ᵥ x.ofLp) = x.ofLp
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv R₁ hR₁_det, Matrix.one_mulVec]
  have hone : ∀ (k : ℕ) (v : EuclideanSpace ℝ (Fin k)),
      (1 : Matrix (Fin k) (Fin k) ℝ).toEuclideanLin v = v := fun k v ↦ by
    apply WithLp.ofLp_injective 2
    change (1 : Matrix (Fin k) (Fin k) ℝ) *ᵥ v.ofLp = v.ofLp
    rw [Matrix.one_mulVec]
  have hV₁y_norm : ‖V₁.toEuclideanLin y‖ = ‖y‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    have hconj : V₁ᴴ = V₁ᵀ := by ext i j; simp
    rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      hconj, ← hmul_lin, Matrix.isOrthonormalCols_iff.mp hV₁, hone R y]
  have hQ₁x_norm : ‖Q₁.toEuclideanLin x‖ = ‖x‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    have hconj : Q₁ᴴ = Q₁ᵀ := by ext i j; simp
    rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      hconj, ← hmul_lin, Matrix.isOrthonormalCols_iff.mp hQ₁, hone R x]
  have hΦV₁y : Φ.toEuclideanLin (V₁.toEuclideanLin y) = Q₁.toEuclideanLin x := by
    rw [← hmul_lin, hQR, hmul_lin, hR₁y]
  have hlow := (Matrix.isSubspaceEmbedding_iff.mp hemb).2.2 (V₁.toEuclideanLin y) ⟨y, rfl⟩ |>.1
  rw [hΦV₁y, hQ₁x_norm, hV₁y_norm] at hlow
  have hsq : ‖y‖ ^ 2 ≤ (Real.sqrt 2 * ‖x‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    linarith
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

private theorem compositeSketch_algebraic_decomp {m n R q k₂ k₁ : ℕ}
    (T : Matrix (Fin m) (Fin n) ℝ)
    {V₁ : Matrix (Fin n) (Fin R) ℝ} (hV₁ : V₁.IsOrthonormalCols)
    (V₂ : Matrix (Fin n) (Fin q) ℝ)
    {Φ : Matrix (Fin k₂) (Fin n) ℝ}
    (hemb : Φ.IsSubspaceEmbedding (LinearMap.range V₁.toEuclideanLin) (1 / 2))
    {Q₁ : Matrix (Fin k₂) (Fin R) ℝ} (hQ₁ : Q₁.IsOrthonormalCols)
    {R₁ : Matrix (Fin R) (Fin R) ℝ} (hR₁ : IsUnit R₁)
    (hQR : Φ * V₁ = Q₁ * R₁)
    (G' : Matrix (Fin k₂) (Fin k₁) ℝ)
    (hW_det : IsUnit ((Q₁ᵀ * G') * (Q₁ᵀ * G')ᵀ).det) :
    let W := (Q₁ᵀ * G') * (Q₁ᵀ * G')ᵀ
    let X₀ := (Q₁ᵀ * G')ᵀ * W⁻¹ * (R₁ᵀ)⁻¹
    (V₁ᵀ * (Φᵀ * G')) * X₀ = 1 ∧
    ‖(T * V₂) * (V₂ᵀ * (Φᵀ * G')) * X₀‖ ^ 2 ≤
      8 * ‖((T * V₂) * (V₂ᵀ * Φᵀ)) * (Φ * V₁)‖ ^ 2 +
      4 * ‖((T * V₂) * (V₂ᵀ * Φᵀ)) * (1 - Q₁ * Q₁ᵀ) * G' * (Q₁ᵀ * G')ᵀ * W⁻¹‖ ^ 2 := by
  intro W X₀
  have hR₁_det : IsUnit R₁.det := (Matrix.isUnit_iff_isUnit_det R₁).mp hR₁
  have hR₁t_det : IsUnit R₁ᵀ.det := by simpa [Matrix.det_transpose] using hR₁_det
  have hV₁t_Φt : V₁ᵀ * Φᵀ = R₁ᵀ * Q₁ᵀ := by
    rw [← Matrix.transpose_mul, hQR, Matrix.transpose_mul]
  have hX₀_id : (V₁ᵀ * (Φᵀ * G')) * X₀ = 1 := by
    calc (V₁ᵀ * (Φᵀ * G')) * X₀
        = (R₁ᵀ * (Q₁ᵀ * G')) * ((Q₁ᵀ * G')ᵀ * W⁻¹ * (R₁ᵀ)⁻¹) := by
          rw [← Matrix.mul_assoc V₁ᵀ Φᵀ G', hV₁t_Φt, Matrix.mul_assoc R₁ᵀ Q₁ᵀ G']
      _ = R₁ᵀ * (W * W⁻¹) * (R₁ᵀ)⁻¹ := by
          dsimp only [W]; simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.mul_nonsing_inv W hW_det, Matrix.mul_one,
            Matrix.mul_nonsing_inv R₁ᵀ hR₁t_det]
  refine ⟨hX₀_id, ?_⟩
  have hQ₁_eq : Q₁ = (Φ * V₁) * R₁⁻¹ := by
    rw [hQR, Matrix.mul_assoc, Matrix.mul_nonsing_inv R₁ hR₁_det, Matrix.mul_one]
  let M : Matrix (Fin m) (Fin k₂) ℝ := (T * V₂) * (V₂ᵀ * Φᵀ)
  let Term₁ : Matrix (Fin m) (Fin R) ℝ := (M * (Φ * V₁)) * R₁⁻¹ * (R₁ᵀ)⁻¹
  let Term₂ : Matrix (Fin m) (Fin R) ℝ :=
    (M * (1 - Q₁ * Q₁ᵀ) * G' * (Q₁ᵀ * G')ᵀ * W⁻¹) * (R₁ᵀ)⁻¹
  have hdecomp : (T * V₂) * (V₂ᵀ * (Φᵀ * G')) * X₀ = Term₁ + Term₂ := by
    have hsplit : (1 : Matrix (Fin k₂) (Fin k₂) ℝ) = Q₁ * Q₁ᵀ + (1 - Q₁ * Q₁ᵀ) := by abel
    have hM_G : (T * V₂) * (V₂ᵀ * (Φᵀ * G')) = M * G' := by
      dsimp only [M]; simp only [Matrix.mul_assoc]
    rw [hM_G]
    calc M * G' * X₀
        = M * (Q₁ * Q₁ᵀ + (1 - Q₁ * Q₁ᵀ)) * G' * X₀ := by rw [← hsplit, Matrix.mul_one]
      _ = M * Q₁ * ((Q₁ᵀ * G') * X₀) + M * (1 - Q₁ * Q₁ᵀ) * G' * X₀ := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
          simp only [Matrix.mul_assoc]
      _ = Term₁ + Term₂ := by
          congr 1
          · have hA_X₀ : (Q₁ᵀ * G') * X₀ = (R₁ᵀ)⁻¹ := by
              calc (Q₁ᵀ * G') * X₀
                  = (W * W⁻¹) * (R₁ᵀ)⁻¹ := by
                    dsimp only [W, X₀]; simp only [Matrix.mul_assoc]
                _ = (R₁ᵀ)⁻¹ := by rw [Matrix.mul_nonsing_inv W hW_det, Matrix.one_mul]
            rw [hA_X₀]
            conv_lhs => rw [hQ₁_eq]
            dsimp only [Term₁]; simp only [Matrix.mul_assoc]
          · dsimp only [Term₂, X₀]; simp only [Matrix.mul_assoc]
  have hR₁_inv_norm : R₁⁻¹.spectralNorm ≤ Real.sqrt 2 :=
    spectralNorm_inv_le_sqrt_two_of_subspaceEmbedding hV₁ hemb hQ₁ hR₁ hQR
  have hR₁t_inv_norm : (R₁ᵀ)⁻¹.spectralNorm ≤ Real.sqrt 2 := by
    rw [← Matrix.transpose_nonsing_inv, Matrix.spectralNorm_transpose]
    exact hR₁_inv_norm
  have hTerm₁_norm : ‖Term₁‖ ≤ 2 * ‖M * (Φ * V₁)‖ := by
    dsimp only [Term₁]
    calc ‖M * (Φ * V₁) * R₁⁻¹ * (R₁ᵀ)⁻¹‖
        ≤ ‖M * (Φ * V₁) * R₁⁻¹‖ * (R₁ᵀ)⁻¹.spectralNorm :=
          Matrix.frobenius_norm_mul_le_mul_spectralNorm _ _
      _ ≤ (‖M * (Φ * V₁)‖ * R₁⁻¹.spectralNorm) * (R₁ᵀ)⁻¹.spectralNorm :=
          mul_le_mul_of_nonneg_right
            (Matrix.frobenius_norm_mul_le_mul_spectralNorm _ _) (Matrix.spectralNorm_nonneg _)
      _ ≤ (‖M * (Φ * V₁)‖ * Real.sqrt 2) * Real.sqrt 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hR₁_inv_norm (norm_nonneg _))
            hR₁t_inv_norm (Matrix.spectralNorm_nonneg _) (by positivity)
      _ = 2 * ‖M * (Φ * V₁)‖ := by
          rw [mul_assoc, ← sq, Real.sq_sqrt (by norm_num)]; ring
  have hTerm₂_norm :
      ‖Term₂‖ ≤ ‖M * (1 - Q₁ * Q₁ᵀ) * G' * (Q₁ᵀ * G')ᵀ * W⁻¹‖ * Real.sqrt 2 := by
    dsimp only [Term₂]
    exact (Matrix.frobenius_norm_mul_le_mul_spectralNorm _ _).trans
      (mul_le_mul_of_nonneg_left hR₁t_inv_norm (norm_nonneg _))
  rw [hdecomp]
  have htri : ‖Term₁ + Term₂‖ ^ 2 ≤ 2 * ‖Term₁‖ ^ 2 + 2 * ‖Term₂‖ ^ 2 := by
    have h1 : ‖Term₁ + Term₂‖ ^ 2 ≤ (‖Term₁‖ + ‖Term₂‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le Term₁ Term₂) 2
    nlinarith [sq_nonneg (‖Term₁‖ - ‖Term₂‖)]
  have hsq₁ : ‖Term₁‖ ^ 2 ≤ 4 * ‖M * (Φ * V₁)‖ ^ 2 := by
    calc ‖Term₁‖ ^ 2 ≤ (2 * ‖M * (Φ * V₁)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hTerm₁_norm 2
      _ = 4 * ‖M * (Φ * V₁)‖ ^ 2 := by ring
  have hsq₂ : ‖Term₂‖ ^ 2 ≤ 2 * ‖M * (1 - Q₁ * Q₁ᵀ) * G' * (Q₁ᵀ * G')ᵀ * W⁻¹‖ ^ 2 := by
    calc ‖Term₂‖ ^ 2
        ≤ (‖M * (1 - Q₁ * Q₁ᵀ) * G' * (Q₁ᵀ * G')ᵀ * W⁻¹‖ * Real.sqrt 2) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hTerm₂_norm 2
      _ = 2 * ‖M * (1 - Q₁ * Q₁ᵀ) * G' * (Q₁ᵀ * G')ᵀ * W⁻¹‖ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
  dsimp only [M] at hsq₁ hsq₂
  linarith

private theorem measurable_prod_of_countable {α β γ : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSpace γ]
    {f : α × β → γ} (hf : ∀ a : α, Measurable fun b : β ↦ f (a, b)) :
    Measurable f := by
  intro s hs
  have heq : f ⁻¹' s = ⋃ a : α, ({a} : Set α) ×ˢ ((fun b : β ↦ f (a, b)) ⁻¹' s) := by
    ext ⟨a, b⟩; simp
  rw [heq]
  exact MeasurableSet.iUnion fun a ↦ (measurableSet_singleton a).prod (hf a hs)

private theorem measurable_matrix_inv_of_continuous {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {R : ℕ}
    {A : X → Matrix (Fin R) (Fin R) ℝ} (hA : Continuous A) :
    Measurable fun x ↦ (A x)⁻¹ := by
  have heq : (fun x ↦ (A x)⁻¹) = fun x ↦ ((A x).det)⁻¹ • (A x).adjugate := by
    ext x i j; simp [Matrix.inv_def]
  rw [heq, Matrix.measurable_iff]
  intro i j
  exact (measurable_inv.comp hA.matrix_det.measurable).mul
    ((Matrix.measurable_iff.mp hA.matrix_adjugate.measurable) i j)

private theorem integrable_frobenius_norm_sq_countSketch_mul {Ω n p : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ} [Fintype n] [Fintype p]
    {h : Ω → n → Fin m} {sign : Ω → n → ℝ}
    (hh : ∀ i, Measurable fun ω ↦ h ω i) (hsign : Matrix.IsFourWiseRademacherSign μ sign)
    (A : Matrix n p ℝ) :
    Integrable (fun ω ↦ ‖Matrix.countSketchOp (h ω) (sign ω) * A‖ ^ 2) μ := by
  have hΦ_meas : Measurable fun ω ↦ Matrix.countSketchOp (h ω) (sign ω) := by
    rw [Matrix.measurable_iff]
    intro b i
    simp_rw [Matrix.countSketchOp_apply]
    exact Measurable.ite (measurableSet_eq_fun measurable_const (hh i))
      (hsign.measurable i) measurable_const
  have hmul_meas : Measurable fun ω ↦ Matrix.countSketchOp (h ω) (sign ω) * A := by
    rw [Matrix.measurable_iff]
    intro b j
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun i _ ↦
      ((Matrix.measurable_iff.mp hΦ_meas) b i).mul measurable_const
  have hnorm_meas : Measurable fun ω ↦ ‖Matrix.countSketchOp (h ω) (sign ω) * A‖ ^ 2 := by
    simp_rw [frobenius_norm_sq_eq_sum_sq_fintype]
    exact Finset.measurable_sum Finset.univ fun b _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦
      ((Matrix.measurable_iff.mp hmul_meas) b j).pow_const 2
  refine Integrable.of_mem_Icc 0 ((Fintype.card n : ℝ) * ‖A‖ ^ 2) hnorm_meas.aemeasurable
    (Filter.Eventually.of_forall fun ω ↦ ⟨sq_nonneg _, ?_⟩)
  have hΦ_sq : ‖Matrix.countSketchOp (h ω) (sign ω)‖ ^ 2 ≤ (Fintype.card n : ℝ) := by
    rw [frobenius_norm_sq_eq_sum_sq_fintype, Finset.sum_comm]
    refine (Finset.sum_le_sum (g := fun _ : n ↦ (1 : ℝ)) fun i _ ↦ ?_).trans_eq (by simp)
    rw [Finset.sum_eq_single (h ω i)]
    · rcases (Matrix.isFourWiseRademacherSign_iff.mp hsign).2.1 ω i with hs1 | hsm1
      · simp [Matrix.countSketchOp_apply, hs1]
      · simp [Matrix.countSketchOp_apply, hsm1]
    · intro b _ hb
      rw [Matrix.countSketchOp_apply]
      split_ifs with heq
      · exact absurd heq hb
      · norm_num
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  calc ‖Matrix.countSketchOp (h ω) (sign ω) * A‖ ^ 2
      ≤ (‖Matrix.countSketchOp (h ω) (sign ω)‖ * ‖A‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (Matrix.frobenius_norm_mul _ _) 2
    _ = ‖Matrix.countSketchOp (h ω) (sign ω)‖ ^ 2 * ‖A‖ ^ 2 := mul_pow _ _ _
    _ ≤ (Fintype.card n : ℝ) * ‖A‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hΦ_sq (sq_nonneg _)

private theorem prod_goodPair_prob_bound {α_cs : Type*} [Countable α_cs] [MeasurableSpace α_cs]
    [MeasurableSingletonClass α_cs] {m R k₂ k₁ : ℕ}
    (μ_Z : Measure α_cs) [IsProbabilityMeasure μ_Z]
    (μ_G : Measure (Matrix (Fin k₂) (Fin k₁) ℝ)) [IsProbabilityMeasure μ_G]
    (E₁ E₂ : Set α_cs)
    (hE₁_compl : μ_Z.real E₁ᶜ ≤ 1 / 400)
    (hE₂_compl : μ_Z.real E₂ᶜ ≤ 1 / 400)
    (Q₁ : α_cs → Matrix (Fin k₂) (Fin R) ℝ)
    (hQ₁_orth : ∀ z ∈ E₁, (Q₁ z).IsOrthonormalCols)
    (M_cs : α_cs → Matrix (Fin m) (Fin k₂) ℝ)
    (c_norm : ℝ) (hc_norm_nn : 0 ≤ c_norm)
    (hM_int : (∫⁻ z, ENNReal.ofReal (‖M_cs z‖ ^ 2) ∂μ_Z) = ENNReal.ofReal c_norm)
    (hμG_meas : ∀ (i : Fin k₂) (j : Fin k₁),
      Measurable fun G' : Matrix (Fin k₂) (Fin k₁) ℝ ↦ G' i j)
    (hμG_indep : iIndepFun (fun p : Fin k₂ × Fin k₁ ↦
      fun G' : Matrix (Fin k₂) (Fin k₁) ℝ ↦ G' p.1 p.2) μ_G)
    (hμG_law : ∀ (i : Fin k₂) (j : Fin k₁),
      HasLaw (fun G' : Matrix (Fin k₂) (Fin k₁) ℝ ↦ G' i j)
        (gaussianReal 0 ⟨1 / (k₁ : ℝ), by positivity⟩) μ_G)
    {ε : ℝ} (hε : 0 < ε) (hR_pos : 0 < (R : ℝ))
    (hk₁ : (R : ℝ) + 2 + 1600 * (R : ℝ) / ε ≤ (k₁ : ℝ)) :
    let W_mat := fun (z : α_cs) (G' : Matrix (Fin k₂) (Fin k₁) ℝ) ↦
      ((Q₁ z)ᵀ * G') * ((Q₁ z)ᵀ * G')ᵀ
    let projTerm := fun (z : α_cs) (G' : Matrix (Fin k₂) (Fin k₁) ℝ) ↦
      M_cs z * (1 - Q₁ z * (Q₁ z)ᵀ) * G' * ((Q₁ z)ᵀ * G')ᵀ * (W_mat z G')⁻¹
    let GoodPair : Set (α_cs × Matrix (Fin k₂) (Fin k₁) ℝ) :=
      {p | p.1 ∈ E₁ ∧ p.1 ∈ E₂ ∧ (W_mat p.1 p.2).det ≠ 0 ∧
        ‖projTerm p.1 p.2‖ ^ 2 ≤ (ε / 8) * c_norm}
    MeasurableSet GoodPair ∧ (99 / 100 : ℝ) ≤ (μ_Z.prod μ_G).real GoodPair := by
  intro W_mat projTerm GoodPair
  classical
  have hE₁_meas : MeasurableSet E₁ := E₁.to_countable.measurableSet
  have hE₂_meas : MeasurableSet E₂ := E₂.to_countable.measurableSet
  have hW_cont : ∀ z : α_cs, Continuous (W_mat z) := fun z ↦ by
    have hA : Continuous (fun G' : Matrix (Fin k₂) (Fin k₁) ℝ ↦ (Q₁ z)ᵀ * G') :=
      Continuous.matrix_mul continuous_const continuous_id
    exact Continuous.matrix_mul hA hA.matrix_transpose
  have hprojTerm_meas : ∀ z : α_cs, Measurable (projTerm z) := fun z ↦ by
    have h1 : Continuous (fun G' : Matrix (Fin k₂) (Fin k₁) ℝ ↦
        M_cs z * (1 - Q₁ z * (Q₁ z)ᵀ) * G' * ((Q₁ z)ᵀ * G')ᵀ) := by
      have hA : Continuous (fun G' : Matrix (Fin k₂) (Fin k₁) ℝ ↦ (Q₁ z)ᵀ * G') :=
        Continuous.matrix_mul continuous_const continuous_id
      exact Continuous.matrix_mul
        (Continuous.matrix_mul continuous_const continuous_id) hA.matrix_transpose
    have hinv : Measurable (fun G' : Matrix (Fin k₂) (Fin k₁) ℝ ↦ (W_mat z G')⁻¹) :=
      measurable_matrix_inv_of_continuous (hW_cont z)
    rw [Matrix.measurable_iff]
    intro i r
    simp only [projTerm, Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun r' _ ↦
      ((Matrix.measurable_iff.mp h1.measurable) i r').mul
        ((Matrix.measurable_iff.mp hinv) r' r)
  have hR_k₁ : R + 2 ≤ k₁ := by
    have h1 : (R : ℝ) + 2 < (k₁ : ℝ) := by
      have hpos : 0 < 1600 * (R : ℝ) / ε := by positivity
      linarith
    have h2 : R + 2 < k₁ := by exact_mod_cast h1
    omega
  let Bad₃ : Set (α_cs × Matrix (Fin k₂) (Fin k₁) ℝ) :=
    {p | p.1 ∈ E₁ ∧ (W_mat p.1 p.2).det = 0}
  have hBad₃_meas : MeasurableSet Bad₃ := by
    have hdet_meas : Measurable fun p : α_cs × Matrix (Fin k₂) (Fin k₁) ℝ ↦
        (W_mat p.1 p.2).det :=
      measurable_prod_of_countable fun z ↦ (hW_cont z).matrix_det.measurable
    exact (hE₁_meas.preimage measurable_fst).inter (hdet_meas (measurableSet_singleton 0))
  have hBad₃_zero : (μ_Z.prod μ_G).real Bad₃ = 0 := by
    rw [Measure.real, Measure.prod_apply hBad₃_meas]
    have hinner0 : ∀ z : α_cs, μ_G (Prod.mk z ⁻¹' Bad₃) = 0 := fun z ↦ by
      by_cases hz : z ∈ E₁
      · have hsub : Prod.mk z ⁻¹' Bad₃ ⊆ {G' | ¬ (W_mat z G').PosDef} := fun G' hG' hpos ↦
          ((Matrix.isUnit_iff_isUnit_det _).mp hpos.isUnit).ne_zero hG'.2
        have hae := (gaussian_wishart_projection_lintegral_le hR_k₁ (M_cs z) (hQ₁_orth z hz)
          hμG_meas hμG_indep hμG_law).1
        exact measure_mono_null hsub (ae_iff.mp hae)
      · have hemp : Prod.mk z ⁻¹' Bad₃ = ∅ := by ext G'; simp [Bad₃, hz]
        rw [hemp, measure_empty]
    simp_rw [hinner0, lintegral_zero, ENNReal.toReal_zero]
  let Bad₄ : Set (α_cs × Matrix (Fin k₂) (Fin k₁) ℝ) :=
    {p | p.1 ∈ E₁ ∧ (ε / 8) * c_norm < ‖projTerm p.1 p.2‖ ^ 2}
  have hnorm_projTerm_meas :
      Measurable fun p : α_cs × Matrix (Fin k₂) (Fin k₁) ℝ ↦ ‖projTerm p.1 p.2‖ ^ 2 := by
    refine measurable_prod_of_countable fun z ↦ ?_
    simp_rw [frobenius_norm_sq_eq_sum_sq_entries]
    exact Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum Finset.univ fun r _ ↦
      ((Matrix.measurable_iff.mp (hprojTerm_meas z)) i r).pow_const 2
  have hBad₄_meas : MeasurableSet Bad₄ :=
    (hE₁_meas.preimage measurable_fst).inter
      (hnorm_projTerm_meas (measurableSet_Ioi (a := (ε / 8) * c_norm)))
  have hBad₄_le : (μ_Z.prod μ_G).real Bad₄ ≤ 1 / 200 := by
    by_cases hc0 : c_norm = 0
    · have hM0 : ∀ᵐ z ∂μ_Z, M_cs z = 0 := by
        rw [hc0, ENNReal.ofReal_zero] at hM_int
        have hae := (lintegral_eq_zero_iff (measurable_of_countable _)).mp hM_int
        filter_upwards [hae] with z hz
        have hsq0 : ‖M_cs z‖ ^ 2 = 0 := by
          have hle := (ENNReal.ofReal_eq_zero.mp hz)
          exact le_antisymm hle (sq_nonneg _)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      have hbad_sub : Bad₄ ⊆ {z | M_cs z ≠ 0} ×ˢ Set.univ := fun ⟨z, G'⟩ hp ↦ by
        refine ⟨fun hz0 ↦ ?_, Set.mem_univ _⟩
        have hp' := hp.2
        dsimp only [projTerm] at hp'
        rw [hz0] at hp'
        simp only [Matrix.zero_mul, norm_zero, zero_pow two_ne_zero, hc0, mul_zero,
          lt_irrefl] at hp'
      have hnull : (μ_Z.prod μ_G) Bad₄ = 0 := by
        refine measure_mono_null hbad_sub ?_
        rw [Measure.prod_prod, ae_iff.mp hM0, zero_mul]
      rw [Measure.real, hnull, ENNReal.toReal_zero]
      norm_num
    · have hc_pos_norm : 0 < c_norm := lt_of_le_of_ne hc_norm_nn (Ne.symm hc0)
      let c : ℝ := (ε / 8) * c_norm
      have hc_pos : 0 < c := by positivity
      let f : α_cs × Matrix (Fin k₂) (Fin k₁) ℝ → ℝ≥0∞ :=
        fun p ↦ if p.1 ∈ E₁ then ENNReal.ofReal (‖projTerm p.1 p.2‖ ^ 2) else 0
      have hf_meas : Measurable f :=
        Measurable.ite (hE₁_meas.preimage measurable_fst)
          hnorm_projTerm_meas.ennreal_ofReal measurable_const
      have hsub : Bad₄ ⊆ {p | ENNReal.ofReal c ≤ f p} := fun p hp ↦ by
        have hp' : p.1 ∈ E₁ ∧ (ε / 8) * c_norm < ‖projTerm p.1 p.2‖ ^ 2 := hp
        change ENNReal.ofReal c ≤ if p.1 ∈ E₁ then ENNReal.ofReal (‖projTerm p.1 p.2‖ ^ 2) else 0
        split_ifs with h
        · exact ENNReal.ofReal_le_ofReal hp'.2.le
        · exact absurd hp'.1 h
      have hmarkov : ENNReal.ofReal c * (μ_Z.prod μ_G) Bad₄ ≤ ∫⁻ p, f p ∂(μ_Z.prod μ_G) :=
        (mul_le_mul' (le_refl (ENNReal.ofReal c)) (measure_mono hsub)).trans
          (mul_meas_ge_le_lintegral₀ hf_meas.aemeasurable (ENNReal.ofReal c))
      let κ : ℝ := (R : ℝ) / ((k₁ : ℝ) - (R : ℝ) - 1)
      have hRk₁_real : (R : ℝ) + 2 ≤ (k₁ : ℝ) := by exact_mod_cast hR_k₁
      have hκ_nn : 0 ≤ κ := div_nonneg (Nat.cast_nonneg R) (by linarith)
      have hlint_le : (∫⁻ p, f p ∂(μ_Z.prod μ_G)) ≤ ENNReal.ofReal (κ * c_norm) := by
        rw [lintegral_prod f hf_meas.aemeasurable]
        have hinner_le : ∀ z : α_cs,
            (∫⁻ G', f (z, G') ∂μ_G) ≤ ENNReal.ofReal (κ * ‖M_cs z‖ ^ 2) := fun z ↦ by
          by_cases hz : z ∈ E₁
          · have hf_eq : (fun G' ↦ f (z, G')) =
                fun G' ↦ ENNReal.ofReal (‖projTerm z G'‖ ^ 2) := by
              ext G'; simp [f, hz]
            rw [hf_eq]
            have hgw := (gaussian_wishart_projection_lintegral_le
              hR_k₁ (M_cs z) (hQ₁_orth z hz) hμG_meas hμG_indep hμG_law).2
            simpa only [projTerm, κ, mul_comm (‖M_cs z‖ ^ 2)] using hgw
          · have hf_eq : (fun G' ↦ f (z, G')) = fun _ ↦ (0 : ℝ≥0∞) := by
              ext G'; simp [f, hz]
            rw [hf_eq, lintegral_zero]
            exact bot_le
        calc (∫⁻ z, ∫⁻ G', f (z, G') ∂μ_G ∂μ_Z)
            ≤ ∫⁻ z, ENNReal.ofReal (κ * ‖M_cs z‖ ^ 2) ∂μ_Z := lintegral_mono hinner_le
          _ = ∫⁻ z, ENNReal.ofReal κ * ENNReal.ofReal (‖M_cs z‖ ^ 2) ∂μ_Z := by
              simp_rw [ENNReal.ofReal_mul hκ_nn]
          _ = ENNReal.ofReal κ * ∫⁻ z, ENNReal.ofReal (‖M_cs z‖ ^ 2) ∂μ_Z :=
              lintegral_const_mul' (ENNReal.ofReal κ) _ ENNReal.ofReal_ne_top
          _ = ENNReal.ofReal κ * ENNReal.ofReal c_norm := by rw [hM_int]
          _ = ENNReal.ofReal (κ * c_norm) := (ENNReal.ofReal_mul hκ_nn).symm
      have hreal_bound : c * (μ_Z.prod μ_G).real Bad₄ ≤ κ * c_norm := by
        have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hmarkov.trans hlint_le)
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_pos.le,
          ENNReal.toReal_ofReal (mul_nonneg hκ_nn hc_norm_nn)] at h1
        exact h1
      have hdiv_bound : (μ_Z.prod μ_G).real Bad₄ ≤
          8 * (R : ℝ) / (ε * ((k₁ : ℝ) - (R : ℝ) - 1)) := by
        have h1 : (μ_Z.prod μ_G).real Bad₄ ≤ (κ * c_norm) / c :=
          (le_div_iff₀' hc_pos).mpr hreal_bound
        have h2 : (κ * c_norm) / c = 8 * (R : ℝ) / (ε * ((k₁ : ℝ) - (R : ℝ) - 1)) := by
          dsimp only [κ, c]
          field_simp [hε.ne', hc_pos_norm.ne', (show (k₁ : ℝ) - (R : ℝ) - 1 ≠ 0 by linarith)]
        rwa [h2] at h1
      have hdenom_pos : 0 < ε * ((k₁ : ℝ) - (R : ℝ) - 1) := by
        have : 0 < (k₁ : ℝ) - (R : ℝ) - 1 := by linarith
        positivity
      have hdenom_ge : 1600 * (R : ℝ) ≤ ε * ((k₁ : ℝ) - (R : ℝ) - 1) := by
        have h1 : 1600 * (R : ℝ) / ε ≤ (k₁ : ℝ) - (R : ℝ) - 1 := by linarith
        have h2 := (div_le_iff₀ hε).mp h1
        linarith
      calc (μ_Z.prod μ_G).real Bad₄
          ≤ 8 * (R : ℝ) / (ε * ((k₁ : ℝ) - (R : ℝ) - 1)) := hdiv_bound
        _ ≤ 8 * (R : ℝ) / (1600 * (R : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hdenom_ge
        _ = 1 / 200 := by field_simp [hR_pos.ne']; norm_num
  have hGoodPair_eq : GoodPair =
      ((E₁ ×ˢ Set.univ) ∩ (E₂ ×ˢ Set.univ)) ∩ (Bad₃ᶜ ∩ Bad₄ᶜ) := by
    ext ⟨z, G'⟩
    simp only [GoodPair, Bad₃, Bad₄, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true,
      Set.mem_compl_iff, Set.mem_ofPred_eq, not_and, not_lt]
    constructor
    · rintro ⟨hz₁, hz₂, hdet, hnorm⟩
      exact ⟨⟨hz₁, hz₂⟩, fun _ ↦ hdet, fun _ ↦ hnorm⟩
    · rintro ⟨⟨hz₁, hz₂⟩, hdet, hnorm⟩
      exact ⟨hz₁, hz₂, hdet hz₁, hnorm hz₁⟩
  have hGoodPair_meas : MeasurableSet GoodPair := by
    rw [hGoodPair_eq]
    exact (((hE₁_meas.prod MeasurableSet.univ).inter (hE₂_meas.prod MeasurableSet.univ)).inter
      (hBad₃_meas.compl.inter hBad₄_meas.compl))
  refine ⟨hGoodPair_meas, ?_⟩
  have hGoodPair_compl_sub : GoodPairᶜ ⊆
      ((E₁ᶜ ×ˢ Set.univ) ∪ (E₂ᶜ ×ˢ Set.univ)) ∪ (Bad₃ ∪ Bad₄) := by
    intro ⟨z, G'⟩ hp
    simp only [GoodPair, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and, not_le] at hp
    by_cases hz₁ : z ∈ E₁
    · by_cases hz₂ : z ∈ E₂
      · by_cases hdet : (W_mat z G').det = 0
        · exact Or.inr (Or.inl ⟨hz₁, hdet⟩)
        · exact Or.inr (Or.inr ⟨hz₁, hp hz₁ hz₂ hdet⟩)
      · exact Or.inl (Or.inr ⟨hz₂, Set.mem_univ _⟩)
    · exact Or.inl (Or.inl ⟨hz₁, Set.mem_univ _⟩)
  have hE₁_prod_compl : (μ_Z.prod μ_G).real (E₁ᶜ ×ˢ Set.univ) ≤ 1 / 400 := by
    rw [Measure.real, Measure.prod_prod, measure_univ, mul_one]
    exact hE₁_compl
  have hE₂_prod_compl : (μ_Z.prod μ_G).real (E₂ᶜ ×ˢ Set.univ) ≤ 1 / 400 := by
    rw [Measure.real, Measure.prod_prod, measure_univ, mul_one]
    exact hE₂_compl
  have hGoodPair_compl_le : (μ_Z.prod μ_G).real GoodPairᶜ ≤ 1 / 100 := by
    calc (μ_Z.prod μ_G).real GoodPairᶜ
        ≤ (μ_Z.prod μ_G).real (((E₁ᶜ ×ˢ Set.univ) ∪ (E₂ᶜ ×ˢ Set.univ)) ∪ (Bad₃ ∪ Bad₄)) :=
          measureReal_mono hGoodPair_compl_sub (measure_ne_top _ _)
      _ ≤ (μ_Z.prod μ_G).real ((E₁ᶜ ×ˢ Set.univ) ∪ (E₂ᶜ ×ˢ Set.univ)) +
            (μ_Z.prod μ_G).real (Bad₃ ∪ Bad₄) := measureReal_union_le _ _
      _ ≤ ((μ_Z.prod μ_G).real (E₁ᶜ ×ˢ Set.univ) + (μ_Z.prod μ_G).real (E₂ᶜ ×ˢ Set.univ)) +
            ((μ_Z.prod μ_G).real Bad₃ + (μ_Z.prod μ_G).real Bad₄) :=
          add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _)
      _ ≤ (1 / 400 + 1 / 400) + (0 + 1 / 200) := by
          linarith [hE₁_prod_compl, hE₂_prod_compl, hBad₃_zero, hBad₄_le]
      _ = 1 / 100 := by norm_num
  have hadd := measureReal_add_measureReal_compl (μ := μ_Z.prod μ_G) hGoodPair_meas
  rw [show (μ_Z.prod μ_G).real Set.univ = 1 by simp [Measure.real]] at hadd
  linarith

/-! ### 4. Main Low-Rank Subspace Approximation Theorem (``) -/

private theorem compositeSketch_good_lowrank_subspace_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m n k₂ k₁ : ℕ}
    (T : Matrix (Fin m) (Fin n) ℝ) {ε : ℝ} (hε : 0 < ε)
    {Ttilde : Matrix (Fin m) (Fin n) ℝ} (hTtilde : IsBestRankApprox T Ttilde 0)
    (h : Ω → Fin n → Fin k₂) (sign : Ω → Fin n → ℝ) (G : Ω → Matrix (Fin k₂) (Fin k₁) ℝ) :
    (99 / 100 : ℝ) ≤ μ.real {ω |
      let S := compositeSketchMatrix (h ω) (sign ω) (G ω)
      ‖T - colSpaceProjector (T * S) * T‖ ^ 2 ≤ (1 + ε) * ‖T - Ttilde‖ ^ 2 ∧
      ∀ (r : ℕ) (Q : Matrix (Fin m) (Fin r) ℝ), Q.IsOrthonormalCols →
        LinearMap.range (T * S).toEuclideanLin = LinearMap.range Q.toEuclideanLin →
        ‖T - Q * Qᵀ * T‖ ^ 2 ≤ (1 + ε) * ‖T - Ttilde‖ ^ 2} := by
  have hrank0 : Ttilde.rank = 0 := Nat.eq_zero_of_le_zero (isBestRankApprox_iff.mp hTtilde).1
  have hTtilde0 : Ttilde = 0 := by
    obtain ⟨Q, _, hrange⟩ := exists_orthonormal_colSpace_basis Ttilde
    ext i j
    have hmem : Ttilde.toEuclideanLin (WithLp.toLp 2 (Pi.single j (1 : ℝ))) ∈
        LinearMap.range Q.toEuclideanLin := hrange ▸ ⟨_, rfl⟩
    obtain ⟨y, hy⟩ := hmem
    have hy0 : y = 0 := WithLp.ofLp_injective 2 (funext fun c ↦ Fin.elim0 (hrank0 ▸ c))
    rw [hy0, map_zero] at hy
    have hentry : (Ttilde.toEuclideanLin (WithLp.toLp 2 (Pi.single j (1 : ℝ)))).ofLp i =
        Ttilde i j := by
      change (Ttilde *ᵥ Pi.single j (1 : ℝ)) i = Ttilde i j
      simp
    rw [← hentry, ← hy]
    rfl
  have huniv : {ω |
      let S := compositeSketchMatrix (h ω) (sign ω) (G ω)
      ‖T - colSpaceProjector (T * S) * T‖ ^ 2 ≤ (1 + ε) * ‖T - Ttilde‖ ^ 2 ∧
      ∀ (r : ℕ) (Q : Matrix (Fin m) (Fin r) ℝ), Q.IsOrthonormalCols →
        LinearMap.range (T * S).toEuclideanLin = LinearMap.range Q.toEuclideanLin →
        ‖T - Q * Qᵀ * T‖ ^ 2 ≤ (1 + ε) * ‖T - Ttilde‖ ^ 2} = Set.univ := by
    refine Set.eq_univ_of_forall fun ω ↦ ?_
    obtain ⟨Q₀, hQ₀, hrange₀⟩ :=
      exists_orthonormal_colSpace_basis (T * compositeSketchMatrix (h ω) (sign ω) (G ω))
    have hproj : colSpaceProjector (T * compositeSketchMatrix (h ω) (sign ω) (G ω)) =
        Q₀ * Q₀ᵀ :=
      colSpaceProjector_eq_mul_transpose_of_orthonormal_basis hQ₀ hrange₀
    have hbase : ‖T - colSpaceProjector (T * compositeSketchMatrix (h ω) (sign ω) (G ω)) * T‖ ^ 2 ≤
        (1 + ε) * ‖T - Ttilde‖ ^ 2 := by
      rw [hproj, hTtilde0, sub_zero,
        show T - Q₀ * Q₀ᵀ * T = (1 - Q₀ * Q₀ᵀ) * T by rw [Matrix.sub_mul, Matrix.one_mul]]
      calc ‖(1 - Q₀ * Q₀ᵀ) * T‖ ^ 2 ≤ ‖T‖ ^ 2 := frobenius_norm_sq_sub_orth_proj_le hQ₀ T
        _ ≤ ‖T‖ ^ 2 + ε * ‖T‖ ^ 2 := le_add_of_nonneg_right (mul_nonneg hε.le (sq_nonneg _))
        _ = (1 + ε) * ‖T‖ ^ 2 := by ring
    refine ⟨hbase, fun r Q hQ hrange ↦ ?_⟩
    rwa [← colSpaceProjector_eq_mul_transpose_of_orthonormal_basis hQ hrange]
  rw [huniv]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one]
  norm_num

private theorem compositeSketch_pointwise_subspace_bound {m n R q k₂ k₁ : ℕ}
    (T Ttilde : Matrix (Fin m) (Fin n) ℝ)
    {V₁ : Matrix (Fin n) (Fin R) ℝ} (hV₁ : V₁.IsOrthonormalCols)
    {V₂ : Matrix (Fin n) (Fin q) ℝ} (hV₂ : V₂.IsOrthonormalCols)
    (hV₁₂ : V₁ᵀ * V₂ = 0) (hV_sum : V₁ * V₁ᵀ + V₂ * V₂ᵀ = 1)
    (hTV₂_norm : ‖T * V₂‖ ^ 2 = ‖T - Ttilde‖ ^ 2)
    {ε : ℝ}
    (CS : Matrix (Fin k₂) (Fin n) ℝ)
    (hz₁ : CS.IsSubspaceEmbedding (LinearMap.range V₁.toEuclideanLin) (1 / 2))
    (hz₂ : ‖(T * V₂) * (V₂ᵀ * CSᵀ) * (CS * V₁)‖ ^ 2 ≤ (ε / 16) * ‖T * V₂‖ ^ 2)
    {Q₁ : Matrix (Fin k₂) (Fin R) ℝ} (hQ₁ : Q₁.IsOrthonormalCols)
    {R₁ : Matrix (Fin R) (Fin R) ℝ} (hR₁ : IsUnit R₁)
    (hQR : CS * V₁ = Q₁ * R₁)
    (G : Matrix (Fin k₂) (Fin k₁) ℝ)
    (hdet_ne : ((Q₁ᵀ * G) * (Q₁ᵀ * G)ᵀ).det ≠ 0)
    (hproj_le : ‖((T * V₂) * (V₂ᵀ * CSᵀ)) * (1 - Q₁ * Q₁ᵀ) * G * (Q₁ᵀ * G)ᵀ *
      ((Q₁ᵀ * G) * (Q₁ᵀ * G)ᵀ)⁻¹‖ ^ 2 ≤ (ε / 8) * ‖T * V₂‖ ^ 2) :
    let S := CSᵀ * G
    ‖T - colSpaceProjector (T * S) * T‖ ^ 2 ≤ (1 + ε) * ‖T - Ttilde‖ ^ 2 ∧
    ∀ (r : ℕ) (Q : Matrix (Fin m) (Fin r) ℝ), Q.IsOrthonormalCols →
      LinearMap.range (T * S).toEuclideanLin = LinearMap.range Q.toEuclideanLin →
      ‖T - Q * Qᵀ * T‖ ^ 2 ≤ (1 + ε) * ‖T - Ttilde‖ ^ 2 := by
  intro S
  have hW_det : IsUnit ((Q₁ᵀ * G) * (Q₁ᵀ * G)ᵀ).det := isUnit_iff_ne_zero.mpr hdet_ne
  obtain ⟨hX₀_id, hX₀_bd⟩ := compositeSketch_algebraic_decomp T hV₁ V₂ hz₁
    hQ₁ hR₁ hQR G hW_det
  change (V₁ᵀ * S) * ((Q₁ᵀ * G)ᵀ * ((Q₁ᵀ * G) * (Q₁ᵀ * G)ᵀ)⁻¹ * (R₁ᵀ)⁻¹) = 1 at hX₀_id
  change ‖(T * V₂) * (V₂ᵀ * S) * ((Q₁ᵀ * G)ᵀ * ((Q₁ᵀ * G) * (Q₁ᵀ * G)ᵀ)⁻¹ * (R₁ᵀ)⁻¹)‖ ^ 2 ≤
    8 * ‖((T * V₂) * (V₂ᵀ * CSᵀ)) * (CS * V₁)‖ ^ 2 +
    4 * ‖((T * V₂) * (V₂ᵀ * CSᵀ)) * (1 - Q₁ * Q₁ᵀ) * G * (Q₁ᵀ * G)ᵀ *
      ((Q₁ᵀ * G) * (Q₁ᵀ * G)ᵀ)⁻¹‖ ^ 2 at hX₀_bd
  let X₀ : Matrix (Fin k₁) (Fin R) ℝ :=
    (Q₁ᵀ * G)ᵀ * ((Q₁ᵀ * G) * (Q₁ᵀ * G)ᵀ)⁻¹ * (R₁ᵀ)⁻¹
  have hcross_bd : ‖(T * V₂) * (V₂ᵀ * S) * X₀‖ ^ 2 ≤ ε * ‖T * V₂‖ ^ 2 := by
    calc ‖(T * V₂) * (V₂ᵀ * S) * X₀‖ ^ 2
        ≤ 8 * ‖((T * V₂) * (V₂ᵀ * CSᵀ)) * (CS * V₁)‖ ^ 2 +
            4 * ‖((T * V₂) * (V₂ᵀ * CSᵀ)) * (1 - Q₁ * Q₁ᵀ) * G * (Q₁ᵀ * G)ᵀ *
              ((Q₁ᵀ * G) * (Q₁ᵀ * G)ᵀ)⁻¹‖ ^ 2 := hX₀_bd
      _ ≤ 8 * ((ε / 16) * ‖T * V₂‖ ^ 2) + 4 * ((ε / 8) * ‖T * V₂‖ ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hz₂ (by norm_num))
            (mul_le_mul_of_nonneg_left hproj_le (by norm_num))
      _ = ε * ‖T * V₂‖ ^ 2 := by ring
  obtain ⟨Q₀, hQ₀, hrange₀⟩ := exists_orthonormal_colSpace_basis (T * S)
  have hproj_eq : colSpaceProjector (T * S) = Q₀ * Q₀ᵀ :=
    colSpaceProjector_eq_mul_transpose_of_orthonormal_basis hQ₀ hrange₀
  have hQ₀_TS : Q₀ * Q₀ᵀ * (T * S) = T * S := by
    rw [← hproj_eq, colSpaceProjector_mul_self]
  have hstep := deterministic_subspace_proj_bound T hV₁ hV₂ hV₁₂ hV_sum S X₀ hX₀_id hQ₀ hQ₀_TS
  have hbase : ‖T - colSpaceProjector (T * S) * T‖ ^ 2 ≤ (1 + ε) * ‖T - Ttilde‖ ^ 2 := by
    rw [hproj_eq, ← hTV₂_norm]
    linarith [hstep, hcross_bd]
  refine ⟨hbase, fun r Q hQ hrange ↦ ?_⟩
  rwa [← colSpaceProjector_eq_mul_transpose_of_orthonormal_basis hQ hrange]

/-- **Theorem 5.1 (``): Good low-rank subspace via composite sketching.**
Let `T : Matrix (Fin m) (Fin n) ℝ`, `R < T.rank`, `ε > 0`, and let
`S = compositeSketchMatrix h sign G` be a composite sketching matrix
(`IsCompositeSketchingEnsemble μ h sign G`) with sketch dimensions `k₁ ≥ R + 2 + 1600 * R / ε`
and `k₂ ≥ 3200 * R^2 + 12800 * R / ε`. Let `Ttilde` be any best rank-`R` approximation to `T`
(`IsBestRankApprox T Ttilde R`). Then with probability at least `0.99`,
both the orthogonal column-space projector `colSpaceProjector (T * S)` and `Q * Qᵀ` for any
column-orthonormal basis `Q` of `range (T * S)` satisfy
`‖T - P * T‖_F^2 ≤ (1 + ε) * ‖T - Ttilde‖_F^2`. -/
theorem compositeSketch_good_lowrank_subspace {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n R k₂ k₁ : ℕ} [NeZero k₂]
    (T : Matrix (Fin m) (Fin n) ℝ) (hR_rank : R < T.rank)
    {ε : ℝ} (hε : 0 < ε)
    (hk₁ : (R : ℝ) + 2 + 1600 * (R : ℝ) / ε ≤ (k₁ : ℝ))
    (hk₂ : 3200 * (R : ℝ) ^ 2 + 12800 * (R : ℝ) / ε ≤ (k₂ : ℝ))
    {Ttilde : Matrix (Fin m) (Fin n) ℝ} (hTtilde : IsBestRankApprox T Ttilde R)
    {h : Ω → Fin n → Fin k₂} {sign : Ω → Fin n → ℝ} {G : Ω → Matrix (Fin k₂) (Fin k₁) ℝ}
    (hens : IsCompositeSketchingEnsemble μ h sign G) :
    (99 / 100 : ℝ) ≤ μ.real {ω |
      let S := compositeSketchMatrix (h ω) (sign ω) (G ω)
      ‖T - colSpaceProjector (T * S) * T‖ ^ 2 ≤ (1 + ε) * ‖T - Ttilde‖ ^ 2 ∧
      ∀ (r : ℕ) (Q : Matrix (Fin m) (Fin r) ℝ), Q.IsOrthonormalCols →
        LinearMap.range (T * S).toEuclideanLin = LinearMap.range Q.toEuclideanLin →
        ‖T - Q * Qᵀ * T‖ ^ 2 ≤ (1 + ε) * ‖T - Ttilde‖ ^ 2} := by
  by_cases hR0 : R = 0
  · subst hR0
    exact compositeSketch_good_lowrank_subspace_zero T hε hTtilde h sign G
  · have hR_pos : 0 < (R : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hR0)
    have hRn : R ≤ n := (lt_of_lt_of_le hR_rank (Matrix.rank_le_width T)).le
    obtain ⟨V₁, V₂, hV₁, hV₂, hV₁₂, hV_sum, hTV₂_norm⟩ :=
      exists_rightSingular_split T hRn hTtilde
    have hV₂₁ : V₂ᵀ * V₁ = 0 := by
      rw [← Matrix.transpose_zero, ← hV₁₂, Matrix.transpose_mul, Matrix.transpose_transpose]
    have hV₁_norm_sq : ‖V₁‖ ^ 2 = (R : ℝ) := by
      rw [frobenius_norm_sq_eq_trace_transpose_mul_self,
        Matrix.isOrthonormalCols_iff.mp hV₁, Matrix.trace_one, Fintype.card_fin]
    have hV₂TV₂_norm_sq : ‖V₂ * (T * V₂)ᵀ‖ ^ 2 = ‖T * V₂‖ ^ 2 := by
      rw [hV₂.frobenius_norm_mul_left_eq, frobenius_norm_sq_transpose]
    let α_cs := (Fin n → Fin k₂) × (Fin n → Bool)
    let toSign : (Fin n → Bool) → (Fin n → ℝ) := fun b i ↦ if b i then 1 else -1
    let encMap : (Fin n → Fin k₂) × (Fin n → ℝ) → α_cs :=
      fun p ↦ (p.1, fun i ↦ decide (0 ≤ p.2 i))
    let encZ : Ω → α_cs := fun ω ↦ encMap (h ω, sign ω)
    have htoSign_enc : ∀ ω : Ω, toSign (encZ ω).2 = sign ω := fun ω ↦ by
      ext i
      dsimp only [toSign, encZ, encMap]
      rcases (Matrix.isFourWiseRademacherSign_iff.mp hens.2.2.1).2.1 ω i with h1 | hm1
      · simp [h1]
      · simp [hm1]
    have hencMap_meas : Measurable encMap := by
      refine measurable_fst.prodMk (measurable_pi_iff.mpr fun i ↦ ?_)
      have hpred : MeasurableSet {p : (Fin n → Fin k₂) × (Fin n → ℝ) | 0 ≤ p.2 i} :=
        ((measurable_pi_apply i).comp measurable_snd) measurableSet_Ici
      have heq : (fun p : (Fin n → Fin k₂) × (Fin n → ℝ) ↦ decide (0 ≤ p.2 i)) =
          fun p ↦ if 0 ≤ p.2 i then true else false :=
        funext fun p ↦ by split_ifs with h <;> simp [h]
      rw [heq]
      exact Measurable.ite hpred measurable_const measurable_const
    have hencZ_meas : Measurable encZ :=
      hencMap_meas.comp ((measurable_pi_iff.mpr hens.2.1.measurable).prodMk
        (measurable_pi_iff.mpr hens.2.2.1.measurable))
    have hind_enc_G : IndepFun encZ G μ :=
      hens.2.2.2.2.2.2.comp hencMap_meas measurable_id
    let μ_Z : Measure α_cs := μ.map encZ
    let μ_G : Measure (Matrix (Fin k₂) (Fin k₁) ℝ) := μ.map G
    have : IsProbabilityMeasure μ_Z :=
      isProbabilityMeasure_iff.mpr (by rw [Measure.map_apply hencZ_meas MeasurableSet.univ]; simp)
    have : IsProbabilityMeasure μ_G :=
      isProbabilityMeasure_iff.mpr
        (by rw [Measure.map_apply hens.measurable_G MeasurableSet.univ]; simp)
    have hprod_eq : μ.map (fun ω ↦ (encZ ω, G ω)) = μ_Z.prod μ_G :=
      (indepFun_iff_map_prod_eq_prod_map_map hencZ_meas.aemeasurable
        hens.measurable_G.aemeasurable).mp hind_enc_G
    let CS : α_cs → Matrix (Fin k₂) (Fin n) ℝ := fun z ↦ Matrix.countSketchOp z.1 (toSign z.2)
    have hCS_enc : ∀ ω : Ω, CS (encZ ω) = Matrix.countSketchOp (h ω) (sign ω) := fun ω ↦ by
      dsimp only [CS]; rw [htoSign_enc ω]
    let E₁ : Set α_cs :=
      {z | (CS z).IsSubspaceEmbedding (LinearMap.range V₁.toEuclideanLin) (1 / 2)}
    let E₂ : Set α_cs :=
      {z | ‖(T * V₂) * (V₂ᵀ * (CS z)ᵀ) * (CS z * V₁)‖ ^ 2 ≤ (ε / 16) * ‖T * V₂‖ ^ 2}
    have hE₁_meas : MeasurableSet E₁ := E₁.to_countable.measurableSet
    have hE₂_meas : MeasurableSet E₂ := E₂.to_countable.measurableSet
    have hE₁_compl : μ_Z.real E₁ᶜ ≤ 1 / 400 := by
      have hk₂_ose : 2 * (R : ℝ) ^ 2 / ((1 / 2 : ℝ) ^ 2 * (1 / 400 : ℝ)) ≤ (k₂ : ℝ) := by
        have h1 : 2 * (R : ℝ) ^ 2 / ((1 / 2 : ℝ) ^ 2 * (1 / 400 : ℝ)) = 3200 * (R : ℝ) ^ 2 := by
          ring
        rw [h1]
        have hpos : 0 ≤ 12800 * (R : ℝ) / ε := by positivity
        linarith
      have hose := Matrix.measureReal_countSketch_subspaceEmbedding_orthonormal
        hens.1 hens.2.1 hens.2.2.1 hV₁ (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 400) hk₂_ose
      have hpre : encZ ⁻¹' E₁ = {ω | (Matrix.countSketchOp (h ω) (sign ω)).IsSubspaceEmbedding
          (LinearMap.range V₁.toEuclideanLin) (1 / 2)} := by
        ext ω; simp [E₁, hCS_enc ω]
      have hprob : 1 - (1 / 400 : ℝ) ≤ μ_Z.real E₁ := by
        rw [Measure.real, Measure.map_apply hencZ_meas hE₁_meas, hpre]
        exact hose
      have hadd := measureReal_add_measureReal_compl (μ := μ_Z) hE₁_meas
      rw [show μ_Z.real Set.univ = 1 by simp [Measure.real]] at hadd
      linarith
    have hE₂_compl : μ_Z.real E₂ᶜ ≤ 1 / 400 := by
      let ε_amm : ℝ := Real.sqrt (ε / (16 * (R : ℝ)))
      have hε_amm_pos : 0 < ε_amm := Real.sqrt_pos.mpr (by positivity)
      have hε_amm_sq : ε_amm ^ 2 = ε / (16 * (R : ℝ)) := Real.sq_sqrt (by positivity)
      have hk₂_amm : (2 : ℝ) / (ε_amm ^ 2 * (1 / 400 : ℝ)) ≤ (k₂ : ℝ) := by
        rw [hε_amm_sq]
        have h1 : (2 : ℝ) / (ε / (16 * (R : ℝ)) * (1 / 400 : ℝ)) = 12800 * (R : ℝ) / ε := by
          field_simp [hε.ne', hR_pos.ne']; ring
        rw [h1]
        have hpos : 0 ≤ 3200 * (R : ℝ) ^ 2 := by positivity
        linarith
      let P_amm : Matrix (Fin n) (Fin m) ℝ := V₂ * (T * V₂)ᵀ
      have hamm := Matrix.measureReal_frobenius_norm_sq_sub_countSketch_le
        hens.1 hens.2.1 hens.2.2.1 P_amm V₁ hε_amm_pos (by norm_num : (0 : ℝ) < 1 / 400) hk₂_amm
      have hpre : encZ ⁻¹' E₂ = {ω | ‖P_ammᵀ * (Matrix.countSketchOp (h ω) (sign ω))ᵀ *
          Matrix.countSketchOp (h ω) (sign ω) * V₁ - P_ammᵀ * V₁‖ ^ 2 ≤
          ε_amm ^ 2 * ‖P_amm‖ ^ 2 * ‖V₁‖ ^ 2} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, E₂]
        have hP_V₁ : P_ammᵀ * V₁ = 0 := by
          dsimp only [P_amm]
          rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, hV₂₁,
            Matrix.mul_zero]
        have hP_lhs : P_ammᵀ * (Matrix.countSketchOp (h ω) (sign ω))ᵀ *
            Matrix.countSketchOp (h ω) (sign ω) * V₁ - P_ammᵀ * V₁ =
            (T * V₂) * (V₂ᵀ * (CS (encZ ω))ᵀ) * (CS (encZ ω) * V₁) := by
          rw [hP_V₁, sub_zero, hCS_enc ω]
          dsimp only [P_amm]
          rw [Matrix.transpose_mul, Matrix.transpose_transpose]
          simp only [Matrix.mul_assoc]
        have hP_rhs : ε_amm ^ 2 * ‖P_amm‖ ^ 2 * ‖V₁‖ ^ 2 = (ε / 16) * ‖T * V₂‖ ^ 2 := by
          rw [hε_amm_sq, hV₂TV₂_norm_sq, hV₁_norm_sq]
          field_simp [hR_pos.ne']
        rw [hP_lhs, hP_rhs]
      have hprob : 1 - (1 / 400 : ℝ) ≤ μ_Z.real E₂ := by
        rw [Measure.real, Measure.map_apply hencZ_meas hE₂_meas, hpre]
        exact hamm
      have hadd := measureReal_add_measureReal_compl (μ := μ_Z) hE₂_meas
      rw [show μ_Z.real Set.univ = 1 by simp [Measure.real]] at hadd
      linarith
    have hpolar : ∀ z : α_cs, z ∈ E₁ → ∃ (Q₁ : Matrix (Fin k₂) (Fin R) ℝ)
        (R₁ : Matrix (Fin R) (Fin R) ℝ),
        Q₁.IsOrthonormalCols ∧ IsUnit R₁ ∧ CS z * V₁ = Q₁ * R₁ := fun z hz ↦ by
      have hinj : Function.Injective (CS z * V₁).mulVec :=
        Matrix.IsSubspaceEmbedding.mulVec_injective_mul hz (Matrix.isOrthonormalCols_iff.mp hV₁)
      obtain ⟨Q₁, R₁, hQ₁_unit, _, hR₁_unit, hQR⟩ :=
        Matrix.exists_thin_polar_of_mulVec_injective hinj
      have hQ₁_orth : Q₁.IsOrthonormalCols := by
        rw [Matrix.isOrthonormalCols_iff, show Q₁ᵀ = Q₁ᴴ by ext i j; simp]
        exact Matrix.isUnitaryCols_iff.mp hQ₁_unit
      exact ⟨Q₁, R₁, hQ₁_orth, hR₁_unit, hQR⟩
    classical
    let Q₁ : α_cs → Matrix (Fin k₂) (Fin R) ℝ :=
      fun z ↦ if hz : z ∈ E₁ then (hpolar z hz).choose else 0
    let R₁ : α_cs → Matrix (Fin R) (Fin R) ℝ :=
      fun z ↦ if hz : z ∈ E₁ then (hpolar z hz).choose_spec.choose else 1
    have hQ₁_orth : ∀ z ∈ E₁, (Q₁ z).IsOrthonormalCols := fun z hz ↦ by
      dsimp only [Q₁]; split_ifs; exact (hpolar z hz).choose_spec.choose_spec.1
    have hR₁_unit : ∀ z ∈ E₁, IsUnit (R₁ z) := fun z hz ↦ by
      dsimp only [R₁]; split_ifs; exact (hpolar z hz).choose_spec.choose_spec.2.1
    have hQR_eq : ∀ z ∈ E₁, CS z * V₁ = Q₁ z * R₁ z := fun z hz ↦ by
      dsimp only [Q₁, R₁]; split_ifs
      exact (hpolar z hz).choose_spec.choose_spec.2.2
    let M_cs : α_cs → Matrix (Fin m) (Fin k₂) ℝ := fun z ↦ (T * V₂) * (V₂ᵀ * (CS z)ᵀ)
    have hM_meas_Z : Measurable fun z : α_cs ↦ ENNReal.ofReal (‖M_cs z‖ ^ 2) :=
      (measurable_of_countable _).ennreal_ofReal
    have hM_int_eq : (∫⁻ z, ENNReal.ofReal (‖M_cs z‖ ^ 2) ∂μ_Z) =
        ENNReal.ofReal (‖T * V₂‖ ^ 2) := by
      rw [lintegral_map hM_meas_Z hencZ_meas]
      let A_cs : Matrix (Fin n) (Fin m) ℝ := V₂ * (T * V₂)ᵀ
      have hnorm_eq : ∀ ω : Ω,
          ‖M_cs (encZ ω)‖ ^ 2 = ‖Matrix.countSketchOp (h ω) (sign ω) * A_cs‖ ^ 2 := by
        intro ω
        have hmat : M_cs (encZ ω) = (Matrix.countSketchOp (h ω) (sign ω) * A_cs)ᵀ := by
          dsimp only [M_cs, A_cs]
          rw [hCS_enc ω, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
          simp only [Matrix.mul_assoc]
        rw [hmat, frobenius_norm_sq_transpose]
      have hint_g : Integrable
          (fun ω ↦ ‖Matrix.countSketchOp (h ω) (sign ω) * A_cs‖ ^ 2) μ :=
        integrable_frobenius_norm_sq_countSketch_mul hens.2.1.measurable hens.2.2.1 A_cs
      have hnn_g : 0 ≤ᵐ[μ] fun ω ↦ ‖Matrix.countSketchOp (h ω) (sign ω) * A_cs‖ ^ 2 :=
        Filter.Eventually.of_forall fun _ ↦ sq_nonneg _
      simp_rw [hnorm_eq]
      rw [← ofReal_integral_eq_lintegral_ofReal hint_g hnn_g,
        Matrix.integral_frobenius_norm_sq_countSketch_mul hens.2.1.measurable hens.2.2.1
          hens.1 A_cs, hV₂TV₂_norm_sq]
    have hμG_meas : ∀ (i : Fin k₂) (j : Fin k₁),
        Measurable fun G' : Matrix (Fin k₂) (Fin k₁) ℝ ↦ G' i j :=
      fun i j ↦ (Matrix.measurable_iff.mp measurable_id) i j
    have hμG_indep : iIndepFun (fun p : Fin k₂ × Fin k₁ ↦
        fun G' : Matrix (Fin k₂) (Fin k₁) ℝ ↦ G' p.1 p.2) μ_G := by
      rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
      intro S s hs
      have hmeas_inter : MeasurableSet
          (⋂ p ∈ S, (fun G' : Matrix (Fin k₂) (Fin k₁) ℝ ↦ G' p.1 p.2) ⁻¹' s p) :=
        MeasurableSet.biInter S.countable_toSet fun p hp ↦ (hμG_meas p.1 p.2) (hs p hp)
      rw [Measure.map_apply hens.measurable_G hmeas_inter]
      have hpre_eq : G ⁻¹' (⋂ p ∈ S, (fun G' : Matrix (Fin k₂) (Fin k₁) ℝ ↦ G' p.1 p.2) ⁻¹' s p) =
          ⋂ p ∈ S, (fun ω ↦ G ω p.1 p.2) ⁻¹' s p := by
        ext ω; simp
      rw [hpre_eq, iIndepFun_iff_measure_inter_preimage_eq_mul.mp hens.2.2.2.2.1 S hs]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      rw [Measure.map_apply hens.measurable_G ((hμG_meas p.1 p.2) (hs p hp))]
      rfl
    have hμG_law : ∀ (i : Fin k₂) (j : Fin k₁),
        HasLaw (fun G' : Matrix (Fin k₂) (Fin k₁) ℝ ↦ G' i j)
          (gaussianReal 0 ⟨1 / (k₁ : ℝ), by positivity⟩) μ_G := fun i j ↦ by
      refine ⟨(hμG_meas i j).aemeasurable, ?_⟩
      rw [Measure.map_map (hμG_meas i j) hens.measurable_G]
      exact (hens.2.2.2.2.2.1 i j).map_eq
    obtain ⟨hGoodPair_meas, hGoodPair_prob⟩ := prod_goodPair_prob_bound μ_Z μ_G E₁ E₂
      hE₁_compl hE₂_compl Q₁ hQ₁_orth M_cs (‖T * V₂‖ ^ 2) (sq_nonneg _) hM_int_eq
      hμG_meas hμG_indep hμG_law hε hR_pos hk₁
    have hmeas_pair : Measurable fun ω ↦ (encZ ω, G ω) := hencZ_meas.prodMk hens.measurable_G
    have hpre_prob := hGoodPair_prob
    rw [← hprod_eq, Measure.real, Measure.map_apply hmeas_pair hGoodPair_meas] at hpre_prob
    refine hpre_prob.trans (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top μ _))
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hω
    rcases hω with ⟨hz₁, hz₂, hdet_ne, hproj_le⟩
    have hS_eq : compositeSketchMatrix (h ω) (sign ω) (G ω) = (CS (encZ ω))ᵀ * G ω := by
      rw [compositeSketchMatrix_def, hCS_enc ω]
    have hpt := compositeSketch_pointwise_subspace_bound T Ttilde hV₁ hV₂ hV₁₂ hV_sum hTV₂_norm
      (CS (encZ ω)) hz₁
      (by simpa only [E₂, Set.mem_ofPred_eq, Matrix.mul_assoc] using hz₂)
      (hQ₁_orth (encZ ω) hz₁) (hR₁_unit (encZ ω) hz₁) (hQR_eq (encZ ω) hz₁)
      (G ω) hdet_ne hproj_le
    rw [← hS_eq] at hpt
    exact hpt

private theorem frobenius_norm_sq_submatrix_id_equiv {m N : ℕ} {β : Type*} [Fintype β]
    (A : Matrix (Fin m) β ℝ) (e : β ≃ Fin N) :
    ‖A.submatrix id e.symm‖ ^ 2 = ‖A‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq_fintype, frobenius_norm_sq_eq_sum_sq_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (e.symm.sum_comp (fun b : β ↦ A i b ^ 2)).trans (Finset.sum_congr rfl fun _ _ ↦ rfl)

private theorem submatrix_equiv_proj_bound {β : Type*} [Fintype β] {m N R k₁ : ℕ}
    (M Ttilde : Matrix (Fin m) (Fin N) ℝ) (A₀ : Matrix (Fin m) β ℝ) (e : β ≃ Fin N)
    (hM : M = A₀.submatrix id e.symm) (hTtilde : IsBestRankApprox M Ttilde R)
    (S : Matrix (Fin N) (Fin k₁) ℝ)
    (U : Matrix (Fin m) (Fin (min m k₁)) ℝ) (hU : U.IsOrthonormalCols)
    (htop : Matrix.IsTopLeftSingularBasis (A₀ * S.submatrix e id) (min m k₁) U)
    {ε : ℝ} (hε : 0 < ε)
    (hM_bd : ‖M - colSpaceProjector (M * S) * M‖ ^ 2 ≤ (1 + ε) * ‖M - Ttilde‖ ^ 2)
    (X : Matrix (Fin m) β ℝ) (hX : X.rank ≤ R) :
    ‖A₀ - U * Uᵀ * A₀‖ ^ 2 ≤ (1 + ε) * ‖A₀ - X‖ ^ 2 := by
  have hMS_eq : A₀ * S.submatrix e id = M * S := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply, ← e.sum_comp (fun c ↦ M i c * S c j)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hM, Matrix.submatrix_apply, Matrix.submatrix_apply, id_eq, id_eq, Equiv.symm_apply_apply]
  have hrank_MS : (A₀ * S.submatrix e id).rank ≤ min m k₁ :=
    le_min (Matrix.rank_le_height _) (Matrix.rank_le_width _)
  have hU_MS : U * Uᵀ * (M * S) = M * S := by
    rw [← hMS_eq]
    exact proj_eq_of_isTopLeftSingularBasis_of_rank_le hrank_MS htop
  have hU_M_le : ‖M - U * Uᵀ * M‖ ^ 2 ≤ (1 + ε) * ‖M - Ttilde‖ ^ 2 :=
    (frobenius_norm_sq_le_of_proj_range M hU hU_MS).trans hM_bd
  obtain ⟨X', hX'⟩ : ∃ X' : Matrix (Fin m) (Fin N) ℝ, X' = X.submatrix id e.symm := ⟨_, rfl⟩
  have hX'_rank : X'.rank ≤ R := by
    rw [hX']
    exact (Matrix.rank_submatrix X (Equiv.refl (Fin m)) e.symm).trans_le hX
  have hsv_le_norm : ‖M - Ttilde‖ ≤ ‖M - X'‖ := (isBestRankApprox_iff.mp hTtilde).2 X' hX'_rank
  have hsv_le : ‖M - Ttilde‖ ^ 2 ≤ ‖M - X'‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hsv_le_norm 2
  have hlhs_eq : ‖A₀ - U * Uᵀ * A₀‖ ^ 2 = ‖M - U * Uᵀ * M‖ ^ 2 := by
    have hmat : (A₀ - U * Uᵀ * A₀).submatrix id e.symm = M - U * Uᵀ * M := by
      ext i c
      rw [Matrix.submatrix_apply, id_eq, Matrix.sub_apply, Matrix.sub_apply, hM,
        Matrix.submatrix_apply, id_eq, Matrix.mul_apply, Matrix.mul_apply]
      refine sub_right_inj.mpr (Finset.sum_congr rfl fun r _ ↦ ?_)
      rw [Matrix.submatrix_apply, id_eq]
    exact (frobenius_norm_sq_submatrix_id_equiv (A₀ - U * Uᵀ * A₀) e).symm.trans
      (congrArg (fun Z ↦ ‖Z‖ ^ 2) hmat)
  have hrhs_eq : ‖A₀ - X‖ ^ 2 = ‖M - X'‖ ^ 2 := by
    have hmat : (A₀ - X).submatrix id e.symm = M - X' := by
      ext i c
      rw [Matrix.submatrix_apply, id_eq, Matrix.sub_apply, Matrix.sub_apply, hM, hX',
        Matrix.submatrix_apply, id_eq, Matrix.submatrix_apply, id_eq]
    exact (frobenius_norm_sq_submatrix_id_equiv (A₀ - X) e).symm.trans
      (congrArg (fun Z ↦ ‖Z‖ ^ 2) hmat)
  calc ‖A₀ - U * Uᵀ * A₀‖ ^ 2
      = ‖M - U * Uᵀ * M‖ ^ 2 := hlhs_eq
    _ ≤ (1 + ε) * ‖M - Ttilde‖ ^ 2 := hU_M_le
    _ ≤ (1 + ε) * ‖M - X'‖ ^ 2 := mul_le_mul_of_nonneg_left hsv_le (by positivity)
    _ = (1 + ε) * ‖A₀ - X‖ ^ 2 := congrArg ((1 + ε) * ·) hrhs_eq.symm

private theorem good_lowrank_subspace_equiv {Ω β : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype β] {m N R k₂ k₁ : ℕ} [NeZero k₂]
    (A : Matrix (Fin m) β ℝ) (hR_rank : R < A.rank)
    {ε : ℝ} (hε : 0 < ε)
    (hk₁ : (R : ℝ) + 2 + 1600 * (R : ℝ) / ε ≤ (k₁ : ℝ))
    (hk₂ : 3200 * (R : ℝ) ^ 2 + 12800 * (R : ℝ) / ε ≤ (k₂ : ℝ))
    (e : β ≃ Fin N)
    {h : Ω → Fin N → Fin k₂} {sign : Ω → Fin N → ℝ} {G : Ω → Matrix (Fin k₂) (Fin k₁) ℝ}
    (hens : IsCompositeSketchingEnsemble μ h sign G)
    (U : Ω → Matrix (Fin m) (Fin (min m k₁)) ℝ)
    (htop : ∀ ω : Ω, Matrix.IsTopLeftSingularBasis
      (A * (compositeSketchMatrix (h ω) (sign ω) (G ω)).submatrix e id) (min m k₁) (U ω)) :
    (∀ ω : Ω, (U ω).IsOrthonormalCols) ∧
    (99 / 100 : ℝ) ≤ μ.real {ω |
      ∀ X : Matrix (Fin m) β ℝ, X.rank ≤ R →
        ‖A - U ω * (U ω)ᵀ * A‖ ^ 2 ≤ (1 + ε) * ‖A - X‖ ^ 2} := by
  have hU_orth : ∀ ω : Ω, (U ω).IsOrthonormalCols :=
    fun ω ↦ ((Matrix.isTopLeftSingularBasis_def _ _ _).mp (htop ω)).1
  refine ⟨hU_orth, ?_⟩
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin m) (Fin N) ℝ, M = A.submatrix id e.symm := ⟨_, rfl⟩
  have hM_rank : R < M.rank := by
    rw [hM]
    exact (Matrix.rank_submatrix A (Equiv.refl (Fin m)) e.symm).symm ▸ hR_rank
  obtain ⟨Ttilde, hTtilde⟩ : ∃ Ttilde : Matrix (Fin m) (Fin N) ℝ, IsBestRankApprox M Ttilde R :=
    ⟨_, isBestRankApprox_truncatedSVD M R⟩
  have hmain := compositeSketch_good_lowrank_subspace M hM_rank hε hk₁ hk₂ hTtilde hens
  refine hmain.trans (measureReal_mono (fun ω hω X hX ↦ ?_) (measure_ne_top μ _))
  simp only [Set.mem_ofPred_eq] at hω
  exact submatrix_equiv_proj_bound M Ttilde A e hM hTtilde
    (compositeSketchMatrix (h ω) (sign ω) (G ω))
    (U ω) (hU_orth ω) (htop ω) hε hω.1 X hX

/-- **Randomized range finder initialization (`Init-RRF`, eq. (5.1), ``)**:
For any order-`d` tensor `T : ((k : Fin d) → Fin (s k)) → ℝ`, mode `n : Fin d`, target rank
`R < (Matrix.modeUnfold n T).rank`, accuracy `ε > 0`, and composite sketching ensemble
`(h, sign, G)` on the mode-`n` column index space with
`k₁ ≥ R + 2 + 1600 * R / ε` and `k₂ ≥ 3200 * R^2 + 12800 * R / ε`, let
`S_mode ω := (compositeSketchMatrix (h ω) (sign ω) (G ω)).submatrix (Fintype.equivFin _) id` and
`U ω := initRRF (Matrix.modeUnfold n T) (min (s n) k₁) (S_mode ω)`. Then `(U ω).IsOrthonormalCols`
for all `ω`, and with probability at least `0.99`,
`‖Matrix.modeUnfold n T - U ω * (U ω)ᵀ * Matrix.modeUnfold n T‖_F^2 ≤`
`(1 + ε) * ‖Matrix.modeUnfold n T - X‖_F^2`
for every matrix `X` of rank at most `R`. -/
theorem initRRF_good_lowrank_subspace {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d R k₂ k₁ : ℕ} [NeZero k₂] {s : Fin d → ℕ}
    (n : Fin d) (T : ((k : Fin d) → Fin (s k)) → ℝ)
    (hR_rank : R < (Matrix.modeUnfold n T).rank)
    {ε : ℝ} (hε : 0 < ε)
    (hk₁ : (R : ℝ) + 2 + 1600 * (R : ℝ) / ε ≤ (k₁ : ℝ))
    (hk₂ : 3200 * (R : ℝ) ^ 2 + 12800 * (R : ℝ) / ε ≤ (k₂ : ℝ))
    {h : Ω → Fin (Fintype.card ((j : {j : Fin d // j ≠ n}) → Fin (s j.1))) → Fin k₂}
    {sign : Ω → Fin (Fintype.card ((j : {j : Fin d // j ≠ n}) → Fin (s j.1))) → ℝ}
    {G : Ω → Matrix (Fin k₂) (Fin k₁) ℝ}
    (hens : IsCompositeSketchingEnsemble μ h sign G) :
    let e := Fintype.equivFin ((j : {j : Fin d // j ≠ n}) → Fin (s j.1))
    let S_mode := fun ω ↦ (compositeSketchMatrix (h ω) (sign ω) (G ω)).submatrix e id
    let U := fun ω ↦ initRRF (Matrix.modeUnfold n T) (min (s n) k₁) (S_mode ω)
    (∀ ω : Ω, (U ω).IsOrthonormalCols) ∧
    (99 / 100 : ℝ) ≤ μ.real {ω |
      ∀ X : Matrix (Fin (s n)) ((j : {j : Fin d // j ≠ n}) → Fin (s j.1)) ℝ,
        X.rank ≤ R →
        ‖Matrix.modeUnfold n T - U ω * (U ω)ᵀ * Matrix.modeUnfold n T‖ ^ 2 ≤
          (1 + ε) * ‖Matrix.modeUnfold n T - X‖ ^ 2} := by
  intro e S_mode U
  exact good_lowrank_subspace_equiv (Matrix.modeUnfold n T) hR_rank hε hk₁ hk₂ e hens U
    fun ω ↦ by
      dsimp only [U, S_mode]
      rw [initRRF_def]
      exact isTopLeftSingularBasis_leadingLeftSingularVectors _ (Nat.min_le_left _ _)

end Papers.arxiv_2104_01101
