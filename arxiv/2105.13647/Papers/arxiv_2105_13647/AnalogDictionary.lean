module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sung Hyuck Hong, Jaeyong Park, Sung-Jin
   Kim, Junil Choi, "Hybrid Beamforming for Intelligent Reflecting Surface Aided Millimeter Wave
   MIMO Systems", arXiv:2105.13647 (v5), https://arxiv.org/abs/2105.13647, DOI:
   https://doi.org/10.1109/TWC.2022.3157880. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_13647.AsymptoticSpectrum

/-!
# Candidate Analog Beamforming Dictionaries and Top-Score Column Selection

This module formalizes the candidate UPA steering dictionaries `A_t = [A_t^TR, A_t^TI]` and
`A_r = [A_r^TR, A_r^IR]`, column selection (`selectCols`), exact constant-modulus constraints,
uniform asymptotic semi-unitarity, and general top-`k` score selection (`IsTopScoreSelection`,
`topScoreSelection`, `subset_range_of_isTopScoreSelection`) from Section III.C (Eqs. (31)–(32))
and Section IV.C (Eqs. (44)–(47)) of `arXiv:2105.13647v5`.

## Main declarations

- `frobeniusNormSq_conjTranspose`, `frobeniusNormSq_upaDict_le`, `frobeniusNormSq_submatrix_le`:
  shared Frobenius norm helpers for UPA dictionaries and submatrices.
- `candidateTxAngles`, `candidateRxAngles`, `candidateTxArray`, `candidateRxArray`, `selectCols`:
  candidate transmit/receive UPA dictionaries and column submatrices.
- `hasConstantModulus_selectCols_txArray`, `hasConstantModulus_selectCols_rxArray`,
  `frobeniusNormSq_selectCols_sub_le`, `frobeniusNormSq_selectCols_gram_sub_one_le`,
  `tendsto_selectCols_gram_sub_one`: constant-modulus feasibility and uniform asymptotic
  semi-unitarity.
- `colNormSq`, `IsTopScoreSelection`, `topScoreSelection`, `isTopScoreSelection_topScoreSelection`,
  `subset_range_of_isTopScoreSelection`: general top-`k` column selection and pigeonhole capture.
-/

public section

noncomputable section

open scoped BigOperators ComplexConjugate ComplexOrder Matrix

namespace Papers.arxiv_2105_13647

/-! ### Shared Frobenius Norm and Dictionary Helpers -/

/-- Conjugation/transpose preserves squared Frobenius norm: `‖Xᴴ‖_F^2 = ‖X‖_F^2`. -/
theorem frobeniusNormSq_conjTranspose {a b : Type*} [Fintype a] [Fintype b]
    (X : Matrix a b ℂ) :
    frobeniusNormSq Xᴴ = frobeniusNormSq X := by
  apply Complex.ofReal_injective
  rw [frobeniusNormSq_eq_trace_mul_conjTranspose, frobeniusNormSq_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]

/-- Any `N × n` matrix of UPA steering vectors has `‖A‖_F^2 ≤ n`. -/
theorem frobeniusNormSq_upaDict_le {n : Type*} [Fintype n]
    {nH nV : ℕ} {ρ : ℝ} {φ θ : n → ℝ}
    (A : Matrix (Fin nH × Fin nV) n ℂ)
    (hA : ∀ u i, A u i = upaResponse nH nV ρ (φ i) (θ i) u) :
    frobeniusNormSq A ≤ (Fintype.card n : ℝ) := by
  rw [frobeniusNormSq_def, Finset.sum_comm]
  have hcol : ∀ i : n, ∑ u : Fin nH × Fin nV, ‖A u i‖ ^ 2 ≤ 1 := fun i ↦ by
    simpa only [vecNormSq_def, hA] using vecNormSq_upaResponse_le_one nH nV ρ (φ i) (θ i)
  calc ∑ i : n, ∑ u : Fin nH × Fin nV, ‖A u i‖ ^ 2
      ≤ ∑ _i : n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hcol i
    _ = (Fintype.card n : ℝ) := by simp

/-! ### Candidate Dictionaries, Column Selection, and Asymptotic Semi-Unitarity -/

/-- Candidate transmit AoD pairs `(φ^t, θ^t)` indexed by `Fin (nTR + nTI)`, concatenating
`P_TR` and `P_TI` (Section III.C). -/
def candidateTxAngles {nTR nTI : ℕ} (P_TR : ChannelPathData nTR) (P_TI : ChannelPathData nTI) :
    Fin (nTR + nTI) → ℝ × ℝ :=
  Fin.addCases (fun s ↦ (P_TR.azT s, P_TR.elT s)) (fun j ↦ (P_TI.azT j, P_TI.elT j))

theorem candidateTxAngles_def {nTR nTI : ℕ} (P_TR : ChannelPathData nTR)
    (P_TI : ChannelPathData nTI) :
    candidateTxAngles P_TR P_TI =
      Fin.addCases (fun s ↦ (P_TR.azT s, P_TR.elT s)) (fun j ↦ (P_TI.azT j, P_TI.elT j)) := by
  rfl

@[simp]
theorem candidateTxAngles_castAdd {nTR nTI : ℕ} (P_TR : ChannelPathData nTR)
    (P_TI : ChannelPathData nTI) (s : Fin nTR) :
    candidateTxAngles P_TR P_TI (Fin.castAdd nTI s) = (P_TR.azT s, P_TR.elT s) := by
  simp [candidateTxAngles_def]

@[simp]
theorem candidateTxAngles_natAdd {nTR nTI : ℕ} (P_TR : ChannelPathData nTR)
    (P_TI : ChannelPathData nTI) (j : Fin nTI) :
    candidateTxAngles P_TR P_TI (Fin.natAdd nTR j) = (P_TI.azT j, P_TI.elT j) := by
  simp [candidateTxAngles_def]

/-- Candidate receive AoA pairs `(φ^r, θ^r)` indexed by `Fin (nTR + nIR)`, concatenating
`P_TR` and `P_IR` (Section III.C). -/
def candidateRxAngles {nTR nIR : ℕ} (P_TR : ChannelPathData nTR) (P_IR : ChannelPathData nIR) :
    Fin (nTR + nIR) → ℝ × ℝ :=
  Fin.addCases (fun s ↦ (P_TR.azR s, P_TR.elR s)) (fun m ↦ (P_IR.azR m, P_IR.elR m))

theorem candidateRxAngles_def {nTR nIR : ℕ} (P_TR : ChannelPathData nTR)
    (P_IR : ChannelPathData nIR) :
    candidateRxAngles P_TR P_IR =
      Fin.addCases (fun s ↦ (P_TR.azR s, P_TR.elR s)) (fun m ↦ (P_IR.azR m, P_IR.elR m)) := by
  rfl

@[simp]
theorem candidateRxAngles_castAdd {nTR nIR : ℕ} (P_TR : ChannelPathData nTR)
    (P_IR : ChannelPathData nIR) (s : Fin nTR) :
    candidateRxAngles P_TR P_IR (Fin.castAdd nIR s) = (P_TR.azR s, P_TR.elR s) := by
  simp [candidateRxAngles_def]

@[simp]
theorem candidateRxAngles_natAdd {nTR nIR : ℕ} (P_TR : ChannelPathData nTR)
    (P_IR : ChannelPathData nIR) (m : Fin nIR) :
    candidateRxAngles P_TR P_IR (Fin.natAdd nTR m) = (P_IR.azR m, P_IR.elR m) := by
  simp [candidateRxAngles_def]

/-- Candidate transmit array response dictionary `A_t = [A_t^TR, A_t^TI]` (Section III.C). -/
def candidateTxArray {nTR nTI : ℕ} (tH tV : ℕ) (ρ : ℝ)
    (P_TR : ChannelPathData nTR) (P_TI : ChannelPathData nTI) :
    Matrix (Fin tH × Fin tV) (Fin (nTR + nTI)) ℂ :=
  Matrix.of fun v i ↦
    upaResponse tH tV ρ (candidateTxAngles P_TR P_TI i).1 (candidateTxAngles P_TR P_TI i).2 v

theorem candidateTxArray_def {nTR nTI : ℕ} (tH tV : ℕ) (ρ : ℝ)
    (P_TR : ChannelPathData nTR) (P_TI : ChannelPathData nTI) :
    candidateTxArray tH tV ρ P_TR P_TI = Matrix.of fun v i ↦
      upaResponse tH tV ρ (candidateTxAngles P_TR P_TI i).1
        (candidateTxAngles P_TR P_TI i).2 v := by
  rfl

@[simp]
theorem candidateTxArray_apply {nTR nTI : ℕ} (tH tV : ℕ) (ρ : ℝ)
    (P_TR : ChannelPathData nTR) (P_TI : ChannelPathData nTI)
    (v : Fin tH × Fin tV) (i : Fin (nTR + nTI)) :
    candidateTxArray tH tV ρ P_TR P_TI v i =
      upaResponse tH tV ρ (candidateTxAngles P_TR P_TI i).1
        (candidateTxAngles P_TR P_TI i).2 v := by
  rfl

/-- Candidate receive array response dictionary `A_r = [A_r^TR, A_r^IR]` (Section III.C). -/
def candidateRxArray {nTR nIR : ℕ} (rH rV : ℕ) (ρ : ℝ)
    (P_TR : ChannelPathData nTR) (P_IR : ChannelPathData nIR) :
    Matrix (Fin rH × Fin rV) (Fin (nTR + nIR)) ℂ :=
  Matrix.of fun u i ↦
    upaResponse rH rV ρ (candidateRxAngles P_TR P_IR i).1 (candidateRxAngles P_TR P_IR i).2 u

theorem candidateRxArray_def {nTR nIR : ℕ} (rH rV : ℕ) (ρ : ℝ)
    (P_TR : ChannelPathData nTR) (P_IR : ChannelPathData nIR) :
    candidateRxArray rH rV ρ P_TR P_IR = Matrix.of fun u i ↦
      upaResponse rH rV ρ (candidateRxAngles P_TR P_IR i).1
        (candidateRxAngles P_TR P_IR i).2 u := by
  rfl

@[simp]
theorem candidateRxArray_apply {nTR nIR : ℕ} (rH rV : ℕ) (ρ : ℝ)
    (P_TR : ChannelPathData nTR) (P_IR : ChannelPathData nIR)
    (u : Fin rH × Fin rV) (i : Fin (nTR + nIR)) :
    candidateRxArray rH rV ρ P_TR P_IR u i =
      upaResponse rH rV ρ (candidateRxAngles P_TR P_IR i).1
        (candidateRxAngles P_TR P_IR i).2 u := by
  rfl

/-- Column selection `[[A]_{:, emb 0}, ..., [A]_{:, emb (k-1)}]` (Eqs. (31)–(32), (46)–(47)). -/
def selectCols {m n k : Type*} (A : Matrix m n ℂ) (emb : k ↪ n) : Matrix m k ℂ :=
  A.submatrix id emb

theorem selectCols_def {m n k : Type*} (A : Matrix m n ℂ) (emb : k ↪ n) :
    selectCols A emb = A.submatrix id emb := by rfl

@[simp]
theorem selectCols_apply {m n k : Type*} (A : Matrix m n ℂ) (emb : k ↪ n) (i : m) (j : k) :
    selectCols A emb i j = A i (emb j) := by rfl

/-- Any column selection from `candidateTxArray` satisfies the constant-modulus constraint
`|[F_RF]_{m, n}| = 1 / √N_t` (Eq. (5e)). -/
theorem hasConstantModulus_selectCols_txArray {nTR nTI : ℕ} (tH tV : ℕ) (ρ : ℝ)
    (P_TR : ChannelPathData nTR) (P_TI : ChannelPathData nTI)
    {k : Type*} (emb : k ↪ Fin (nTR + nTI)) :
    HasConstantModulus (1 / Real.sqrt ((tH * tV : ℕ) : ℝ))
      (selectCols (candidateTxArray tH tV ρ P_TR P_TI) emb) := by
  rw [hasConstantModulus_iff]
  intro v j
  simp only [selectCols_apply, candidateTxArray_apply, one_div]
  exact norm_upaResponse_apply tH tV ρ _ _ v

/-- Any column selection from `candidateRxArray` satisfies the constant-modulus constraint
`|[W_RF]_{m, n}| = 1 / √N_r` (Eq. (5d)). -/
theorem hasConstantModulus_selectCols_rxArray {nTR nIR : ℕ} (rH rV : ℕ) (ρ : ℝ)
    (P_TR : ChannelPathData nTR) (P_IR : ChannelPathData nIR)
    {k : Type*} (emb : k ↪ Fin (nTR + nIR)) :
    HasConstantModulus (1 / Real.sqrt ((rH * rV : ℕ) : ℝ))
      (selectCols (candidateRxArray rH rV ρ P_TR P_IR) emb) := by
  rw [hasConstantModulus_iff]
  intro u j
  simp only [selectCols_apply, candidateRxArray_apply, one_div]
  exact norm_upaResponse_apply rH rV ρ _ _ u

/-- Selecting a subset of columns does not increase squared Frobenius norm difference. -/
theorem frobeniusNormSq_selectCols_sub_le {m n k : Type*}
    [Fintype m] [Fintype n] [Fintype k] (A B : Matrix m n ℂ) (emb : k ↪ n) :
    frobeniusNormSq (selectCols A emb - selectCols B emb) ≤ frobeniusNormSq (A - B) := by
  classical
  simp only [frobeniusNormSq_def, Matrix.sub_apply, selectCols_apply]
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset m))]
  rw [← Finset.sum_image (f := fun j : n ↦ ∑ i : m, ‖A i j - B i j‖ ^ 2)
    (g := emb) (s := Finset.univ) (fun a _ b _ h ↦ emb.injective h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Selecting a submatrix along row and column embeddings does not increase squared Frobenius
norm. -/
theorem frobeniusNormSq_submatrix_le {m n k l : Type*} [Fintype m] [Fintype n]
    [Fintype k] [Fintype l] (M : Matrix m n ℂ) (emb₁ : k ↪ m) (emb₂ : l ↪ n) :
    frobeniusNormSq (M.submatrix emb₁ emb₂) ≤ frobeniusNormSq M := by
  classical
  simp only [frobeniusNormSq_def, Matrix.submatrix_apply]
  have h1 : ∀ u : m, ∑ j : l, ‖M u (emb₂ j)‖ ^ 2 ≤ ∑ v : n, ‖M u v‖ ^ 2 := fun u ↦ by
    rw [← Finset.sum_image (f := fun v ↦ ‖M u v‖ ^ 2) (g := emb₂) (s := Finset.univ)
      (fun a _ b _ h ↦ emb₂.injective h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ ↦ sq_nonneg _)
  calc ∑ i : k, ∑ j : l, ‖M (emb₁ i) (emb₂ j)‖ ^ 2
      ≤ ∑ i : k, ∑ v : n, ‖M (emb₁ i) v‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ h1 (emb₁ i)
    _ = ∑ u ∈ Finset.univ.image emb₁, ∑ v : n, ‖M u v‖ ^ 2 := by
        rw [Finset.sum_image (fun a _ b _ h ↦ emb₁.injective h)]
    _ ≤ ∑ u : m, ∑ v : n, ‖M u v‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Uniform Gram-error bound for any column submatrix `selectCols A emb`. -/
theorem frobeniusNormSq_selectCols_gram_sub_one_le {m n k : Type*}
    [Fintype m] [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
    (A : Matrix m n ℂ) (emb : k ↪ n) :
    frobeniusNormSq ((selectCols A emb)ᴴ * selectCols A emb - 1) ≤
      frobeniusNormSq (Aᴴ * A - 1) := by
  have hsub : (selectCols A emb)ᴴ * selectCols A emb - 1 =
      (Aᴴ * A - 1).submatrix emb emb := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, selectCols_apply,
      Matrix.one_apply, Matrix.submatrix_apply, emb.injective.eq_iff]
  rw [hsub]
  exact frobeniusNormSq_submatrix_le (Aᴴ * A - 1) emb emb

/-- Uniform asymptotic semi-unitarity `‖Sᴴ S - I‖_F^2 → 0` for any sequence of column selections
from a non-aliased UPA dictionary. -/
theorem tendsto_selectCols_gram_sub_one {ι : Type*} {l : Filter ι} {n k : ℕ}
    {nH nV : ι → ℕ} {ρ : ℝ} (φ θ : Fin n → ℝ)
    (hnPos : ∀ᶠ m in l, 0 < nH m ∧ 0 < nV m)
    (hnTop : Filter.Tendsto (fun m ↦ nH m * nV m) l Filter.atTop)
    (hna : ∀ a b : Fin n, a ≠ b → AnglePairNonAliased ρ (φ a) (θ a) (φ b) (θ b))
    (emb : ι → (Fin k ↪ Fin n)) :
    Filter.Tendsto
      (fun m ↦
        let A : Matrix (Fin (nH m) × Fin (nV m)) (Fin n) ℂ :=
          Matrix.of fun u i ↦ upaResponse (nH m) (nV m) ρ (φ i) (θ i) u
        let S := selectCols A (emb m)
        frobeniusNormSq (Sᴴ * S - 1))
      l (nhds 0) := by
  refine squeeze_zero (fun _ ↦ frobeniusNormSq_nonneg _) (fun m ↦ ?_)
    (tendsto_upaGram_sub_one φ θ hnPos hnTop hna)
  exact frobeniusNormSq_selectCols_gram_sub_one_le _ (emb m)

/-! ### Top-Score Column Selection (Eqs. (31)–(32), (46)–(47)) -/

/-- Squared `ℓ₂`-norm of column `j` of a complex matrix `M`. -/
def colNormSq {m n : Type*} [Fintype m] (M : Matrix m n ℂ) (j : n) : ℝ :=
  vecNormSq (fun i ↦ M i j)

theorem colNormSq_def {m n : Type*} [Fintype m] (M : Matrix m n ℂ) (j : n) :
    colNormSq M j = vecNormSq (fun i ↦ M i j) := by rfl

theorem colNormSq_nonneg {m n : Type*} [Fintype m] (M : Matrix m n ℂ) (j : n) :
    0 ≤ colNormSq M j :=
  vecNormSq_nonneg _

/-- Predicate characterizing any injective selection of `k` elements from `α` achieving the `k`
largest values of `score : α → ℝ`. -/
def IsTopScoreSelection {α : Type*} {k : ℕ}
    (score : α → ℝ) (sel : Fin k ↪ α) : Prop :=
  ∀ (u : Fin k) (v : α), v ∉ Set.range sel → score v ≤ score (sel u)

theorem isTopScoreSelection_iff {α : Type*} {k : ℕ}
    (score : α → ℝ) (sel : Fin k ↪ α) :
    IsTopScoreSelection score sel ↔
      ∀ (u : Fin k) (v : α), v ∉ Set.range sel → score v ≤ score (sel u) := by rfl

/-- Canonical top-`k` selection built by sorting `score : α → ℝ` in descending order. -/
def topScoreSelection {α : Type*} [Fintype α] {k : ℕ} (hk : k ≤ Fintype.card α)
    (score : α → ℝ) : Fin k ↪ α :=
  (Fin.castLEEmb hk).trans (Classical.choose (exists_antitone_perm score)).toEmbedding

theorem topScoreSelection_apply {α : Type*} [Fintype α] {k : ℕ} (hk : k ≤ Fintype.card α)
    (score : α → ℝ) (u : Fin k) :
    topScoreSelection hk score u =
      Classical.choose (exists_antitone_perm score) (Fin.castLE hk u) := by rfl

theorem isTopScoreSelection_topScoreSelection {α : Type*} [Fintype α] {k : ℕ}
    (hk : k ≤ Fintype.card α) (score : α → ℝ) :
    IsTopScoreSelection score (topScoreSelection hk score) := by
  let π : Fin (Fintype.card α) ≃ α := Classical.choose (exists_antitone_perm score)
  have hπ : Antitone (score ∘ π) := Classical.choose_spec (exists_antitone_perm score)
  rw [isTopScoreSelection_iff]
  intro u v hv
  have hle : (u : ℕ) ≤ (π.symm v : ℕ) := by
    by_contra hlt
    push Not at hlt
    have hvlt : (π.symm v : ℕ) < k := lt_trans hlt u.isLt
    apply hv
    refine ⟨⟨(π.symm v : ℕ), hvlt⟩, ?_⟩
    simp [topScoreSelection_apply, π]
  rw [topScoreSelection_apply]
  have hle' : Fin.castLE hk u ≤ π.symm v := hle
  simpa [π] using hπ hle'

/-- Pigeonhole separation lemma: if `A_keep.card ≤ k` and every element of `A_keep` has strictly
larger `score` than every element outside `A_keep`, then any top-`k` selection captures all of
`A_keep`. -/
theorem subset_range_of_isTopScoreSelection {α : Type*} {k : ℕ}
    {score : α → ℝ} {sel : Fin k ↪ α} (hsel : IsTopScoreSelection score sel)
    {A_keep : Finset α} (hcard : A_keep.card ≤ k)
    (hsep : ∀ a ∈ A_keep, ∀ b ∉ A_keep, score b < score a) :
    ∀ a ∈ A_keep, a ∈ Set.range sel := by
  classical
  rw [isTopScoreSelection_iff] at hsel
  intro a ha
  by_contra han
  let S : Finset α := Finset.univ.image sel
  have hScard : S.card = k := by
    rw [Finset.card_image_of_injective _ sel.injective, Finset.card_univ, Fintype.card_fin]
  have haS : a ∉ S := by
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range] at han ⊢
    exact han
  have hnot_sub : ¬ S ⊆ A_keep := by
    intro hsub
    have hle : (insert a S).card ≤ A_keep.card :=
      Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨ha, hsub⟩)
    rw [Finset.card_insert_of_notMem haS, hScard] at hle
    omega
  rw [Finset.not_subset] at hnot_sub
  obtain ⟨b, hbS, hbA⟩ := hnot_sub
  simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hbS
  obtain ⟨u, rfl⟩ := hbS
  exact not_lt_of_ge (hsel u a han) (hsep a ha (sel u) hbA)

end Papers.arxiv_2105_13647

end
