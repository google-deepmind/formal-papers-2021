module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xing Qiu, Tao Xu, Babak Soltanalizadeh,
   Hulin Wu, "Identifiability Analysis of Linear Ordinary Differential Equation Systems with a
   Single Trajectory", arXiv:2103.05660v1, https://arxiv.org/abs/2103.05660v1. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_05660.PracticalScores

/-!
# Two-Stage Weight Matrices, Simulation Systems, and Linear-in-Parameters Systems

Continuation of `Papers.arxiv_2103_05660.PracticalScores` covering the finite-difference and
basis-smoothing two-stage matrices (Supplementary Section S7), the simulation systems SIM1 and
SIM2 (Sections 4.1–4.2), and the linear-in-parameters span identifiability criterion (Section 5)
of Qiu, Xu, Soltanalizadeh, and Wu, *Identifiability Analysis of Linear Ordinary Differential
Equation Systems with a Single Trajectory* (`arXiv:2103.05660v1`).

## Main declarations

- `simpleTwoStageS`, `simpleTwoStageL`, `mul_simpleTwoStageL_mul_transpose_apply`,
  `smoothTwoStageS`, `smoothTwoStageL`, `gramTrajectoryMatrix_smoothTwoStage`,
  `l2InnerMatrix_smoothTwoStage`: finite-difference and basis-smoothing two-stage matrices.
- `sim1A`, `sim1Decomp`, `isIdentifiableAt_sim1A_iff`, `sim2A`, `sim2B`, `sim2Decomp`,
  `isIdentifiableAt_sim2A_of_icis_pos`, `sim2InitB`, `not_isIdentifiableAt_sim2A_sim2InitB`,
  `not_isIdentifiableAt_sim2B`: exact algebraic identifiability analysis of SIM1 and SIM2 cases
  (A), (B), and (C).
- `linearInParameters_unique_iff_span_eq_top`: span criterion for linear-in-parameters systems
  $D\mathbf{x}(t) = A f(\mathbf{x}(t))$.

## Source correspondence

Formalizes `arXiv:2103.05660v1`:
- Supplementary Section S7 (Eqs. (S.25)–(S.26)): `simpleTwoStageS`, `simpleTwoStageL`,
  `smoothTwoStageS`, `smoothTwoStageL`.
- Section 4.1 (Eq. (38), SIM1): `sim1A`, `sim1Decomp`, `isIdentifiableAt_sim1A_iff`.
- Section 4.2 (Eqs. (39)–(41), SIM2): `sim2Block`, `sim2A`, `sim2B`, `sim2Decomp`, `sim2InitB`,
  cases (A), (B), and (C).
- Section 5 (Eq. (45)): `linearInParameters_unique_iff_span_eq_top`.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_05660

open Matrix MeasureTheory
open scoped Matrix Matrix.Norms.Frobenius

/-! ### 1. Simple and functional two-stage matrix constructions -/

section TwoStageConstructions

/-- Simple (finite-difference) two-stage weight matrix $S^{\mathrm{simple}} = I_n$. -/
def simpleTwoStageS (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := 1

/-- Definitional unfolding of `simpleTwoStageS`. -/
theorem simpleTwoStageS_def (n : ℕ) : simpleTwoStageS n = 1 := by rfl

/-- Symmetry of `simpleTwoStageS`. -/
theorem simpleTwoStageS_isSymm (n : ℕ) : (simpleTwoStageS n).IsSymm := by
  simp [simpleTwoStageS_def, Matrix.IsSymm]

/-- Simple forward-difference two-stage derivative weight matrix $L^{\mathrm{simple}}$ with
time step $\Delta t$. -/
def simpleTwoStageL (n : ℕ) (Δt : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if j.1 + 1 < n then
      if i.1 = j.1 then -1 / Δt else if i.1 = j.1 + 1 then 1 / Δt else 0
    else 0

/-- Definitional unfolding of `simpleTwoStageL`. -/
theorem simpleTwoStageL_def (n : ℕ) (Δt : ℝ) :
    simpleTwoStageL n Δt = Matrix.of fun i j ↦
      if j.1 + 1 < n then
        if i.1 = j.1 then -1 / Δt else if i.1 = j.1 + 1 then 1 / Δt else 0
      else 0 := by rfl

/-- Entrywise evaluation of `simpleTwoStageL`. -/
@[simp, grind =] theorem simpleTwoStageL_apply (n : ℕ) (Δt : ℝ) (i j : Fin n) :
    simpleTwoStageL n Δt i j =
      if j.1 + 1 < n then
        if i.1 = j.1 then -1 / Δt else if i.1 = j.1 + 1 then 1 / Δt else 0
      else 0 := by rfl

/-- Exact finite-difference inner-product formula for $Y L^{\mathrm{simple}} Y^\top$. -/
theorem mul_simpleTwoStageL_mul_transpose_apply {d n : ℕ} (Y : Matrix (Fin d) (Fin n) ℝ)
    (Δt : ℝ) (p q : Fin d) :
    (Y * simpleTwoStageL n Δt * Yᵀ) p q =
      ∑ j : Fin n, if h : j.1 + 1 < n then
        ((Y p ⟨j.1 + 1, h⟩ - Y p j) / Δt) * Y q j else 0 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j.1 + 1 < n
  · rw [dite_eq_left hj]
    let j' : Fin n := ⟨j.1 + 1, hj⟩
    have hne : j ≠ j' := fun h ↦ by have := congrArg Fin.val h; simp [j'] at this
    rw [Finset.sum_eq_add_of_mem j j' (Finset.mem_univ j) (Finset.mem_univ j') hne]
    · simp only [simpleTwoStageL_apply, hj, ↓reduceIte, j']
      have hne' : j.1 + 1 ≠ j.1 := by omega
      simp only [hne', ↓reduceIte]
      ring
    · intro i _ ⟨hi1, hi2⟩
      have h1 : i.1 ≠ j.1 := fun h ↦ hi1 (Fin.ext h)
      have h2 : i.1 ≠ j.1 + 1 := fun h ↦ hi2 (Fin.ext h)
      simp [simpleTwoStageL_apply, hj, h1, h2]
  · rw [dite_eq_right hj]
    simp [simpleTwoStageL_apply, hj]

/-- Functional two-stage smoothing weight matrix $S^{\mathrm{smooth}} = H J_\phi H^\top$. -/
def smoothTwoStageS {n B : ℕ} (H : Matrix (Fin n) (Fin B) ℝ)
    (Jφ : Matrix (Fin B) (Fin B) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  H * Jφ * Hᵀ

/-- Definitional unfolding of `smoothTwoStageS`. -/
theorem smoothTwoStageS_def {n B : ℕ} (H : Matrix (Fin n) (Fin B) ℝ)
    (Jφ : Matrix (Fin B) (Fin B) ℝ) : smoothTwoStageS H Jφ = H * Jφ * Hᵀ := by rfl

/-- `smoothTwoStageS H Jφ` is symmetric whenever `Jφ` is symmetric. -/
theorem smoothTwoStageS_isSymm {n B : ℕ} (H : Matrix (Fin n) (Fin B) ℝ)
    {Jφ : Matrix (Fin B) (Fin B) ℝ} (hJ : Jφ.IsSymm) : (smoothTwoStageS H Jφ).IsSymm := by
  rw [Matrix.IsSymm, smoothTwoStageS_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hJ.eq, Matrix.mul_assoc]

/-- Functional two-stage derivative weight matrix $L^{\mathrm{smooth}} = H D_\phi J_\phi H^\top$.
-/
def smoothTwoStageL {n B : ℕ} (H : Matrix (Fin n) (Fin B) ℝ)
    (Dφ Jφ : Matrix (Fin B) (Fin B) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  H * Dφ * Jφ * Hᵀ

/-- Definitional unfolding of `smoothTwoStageL`. -/
theorem smoothTwoStageL_def {n B : ℕ} (H : Matrix (Fin n) (Fin B) ℝ)
    (Dφ Jφ : Matrix (Fin B) (Fin B) ℝ) : smoothTwoStageL H Dφ Jφ = H * Dφ * Jφ * Hᵀ := by rfl

/-- Exact Gram-matrix representation of a basis-smoothed curve $\hat{\mathbf{x}}(t) =
(Y H) \bm{\phi}(t)$: $\Sigma_{\hat{\mathbf{x}}\hat{\mathbf{x}}} =
Y S^{\mathrm{smooth}} Y^\top$. -/
theorem gramTrajectoryMatrix_smoothTwoStage {d n B : ℕ} {T : ℝ} {φ : ℝ → Fin B → ℝ}
    (hφ : Continuous φ) (Y : Matrix (Fin d) (Fin n) ℝ) (H : Matrix (Fin n) (Fin B) ℝ) :
    gramTrajectoryMatrix T (fun t ↦ (Y * H) *ᵥ φ t) =
      Y * smoothTwoStageS H (gramTrajectoryMatrix T φ) * Yᵀ := by
  rw [gramTrajectoryMatrix_mulVec hφ (Y * H), smoothTwoStageS_def, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- Exact derivative-state inner-product representation for a basis-smoothed curve with
$D\bm{\phi}(t) = D_\phi \bm{\phi}(t)$: $\Sigma_{D\hat{\mathbf{x}}, \hat{\mathbf{x}}} =
Y L^{\mathrm{smooth}} Y^\top$. -/
theorem l2InnerMatrix_smoothTwoStage {d n B : ℕ} {T : ℝ} {φ : ℝ → Fin B → ℝ}
    (hφ : Continuous φ) (Y : Matrix (Fin d) (Fin n) ℝ) (H : Matrix (Fin n) (Fin B) ℝ)
    (Dφ : Matrix (Fin B) (Fin B) ℝ) :
    l2InnerMatrix T (fun t ↦ (Y * H) *ᵥ (Dφ *ᵥ φ t)) (fun t ↦ (Y * H) *ᵥ φ t) =
      Y * smoothTwoStageL H Dφ (gramTrajectoryMatrix T φ) * Yᵀ := by
  have hfun : (fun t ↦ (Y * H) *ᵥ (Dφ *ᵥ φ t)) = fun t ↦ (Y * H * Dφ) *ᵥ φ t :=
    funext fun t ↦ mulVec_mulVec (φ t) (Y * H) Dφ
  have hCφ : Continuous (fun t ↦ (Y * H * Dφ) *ᵥ φ t) :=
    continuous_pi fun _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
      continuous_const.mul ((continuous_apply j).comp hφ)
  rw [hfun, l2InnerMatrix_mulVec_right hCφ hφ (Y * H),
    l2InnerMatrix_mulVec_left hφ hφ (Y * H * Dφ), ← gramTrajectoryMatrix_def,
    smoothTwoStageL_def, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- Exact match between the functional two-stage integral estimator and `twoStageMatrixEst`. -/
theorem twoStageMatrixEst_smoothTwoStage {d n B : ℕ} {T : ℝ} {φ : ℝ → Fin B → ℝ}
    (hφ : Continuous φ) (Y : Matrix (Fin d) (Fin n) ℝ) (H : Matrix (Fin n) (Fin B) ℝ)
    (Dφ : Matrix (Fin B) (Fin B) ℝ) :
    l2InnerMatrix T (fun t ↦ (Y * H) *ᵥ (Dφ *ᵥ φ t)) (fun t ↦ (Y * H) *ᵥ φ t) *
        (gramTrajectoryMatrix T (fun t ↦ (Y * H) *ᵥ φ t))⁻¹ =
      twoStageMatrixEst Y (smoothTwoStageS H (gramTrajectoryMatrix T φ))
        (smoothTwoStageL H Dφ (gramTrajectoryMatrix T φ)) := by
  rw [l2InnerMatrix_smoothTwoStage hφ Y H Dφ, gramTrajectoryMatrix_smoothTwoStage hφ Y H,
    twoStageMatrixEst_def]

end TwoStageConstructions

/-! ### 2. Simulation systems SIM1, SIM2, and linear-in-parameters systems -/

section SimulationsAndLinearInParams

/-- The $3 \times 3$ system matrix of the first simulation study:
$\mathrm{diag}(\begin{pmatrix}-1/10 & 3 \\ -3 & -1/10\end{pmatrix}, -1/2)$. -/
def sim1A : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then -1 / 10 else if i = 0 ∧ j = 1 then 3
    else if i = 1 ∧ j = 0 then -3 else if i = 1 ∧ j = 1 then -1 / 10
    else if i = 2 ∧ j = 2 then -1 / 2 else 0

/-- Definitional unfolding of `sim1A`. -/
theorem sim1A_def : sim1A =
    Matrix.of fun i j : Fin 3 ↦
      if i = 0 ∧ j = 0 then -1 / 10 else if i = 0 ∧ j = 1 then 3
      else if i = 1 ∧ j = 0 then -3 else if i = 1 ∧ j = 1 then -1 / 10
      else if i = 2 ∧ j = 2 then -1 / 2 else 0 := by rfl

/-- Entrywise evaluation of `sim1A`. -/
@[simp, grind =] theorem sim1A_apply (i j : Fin 3) :
    sim1A i j =
      if i = 0 ∧ j = 0 then -1 / 10 else if i = 0 ∧ j = 1 then 3
      else if i = 1 ∧ j = 0 then -3 else if i = 1 ∧ j = 1 then -1 / 10
      else if i = 2 ∧ j = 2 then -1 / 2 else 0 := by rfl

private def permThree : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if (i = 2 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then 1 else 0

private lemma permThree_mul_transpose : permThree * permThreeᵀ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [permThree, Matrix.mul_apply]

private lemma permThree_inv : permThree⁻¹ = permThreeᵀ :=
  Matrix.inv_eq_right_inv permThree_mul_transpose

private lemma isUnit_permThree : IsUnit permThree :=
  ⟨⟨permThree, permThreeᵀ, permThree_mul_transpose, by
    ext i j; fin_cases i <;> fin_cases j <;> simp [permThree, Matrix.mul_apply]⟩, rfl⟩

private lemma mkDimEquiv_three_symm :
    let e := RealJordanDecomp.mkDimEquiv 1 1 (rfl : 1 + 2 * 1 = 3)
    e.symm 0 = Sum.inl 0 ∧ e.symm 1 = Sum.inr (0, 0) ∧ e.symm 2 = Sum.inr (0, 1) := by
  intro e
  refine ⟨e.symm_apply_eq.mpr (Fin.ext (by simp [e])),
    e.symm_apply_eq.mpr (Fin.ext (by simp [e])), e.symm_apply_eq.mpr (Fin.ext (by simp [e]))⟩

/-- Explicit real Jordan decomposition of `sim1A` with one real block ($-1/2$) and one complex
block ($-1/10 \pm 3i$). -/
def sim1Decomp : RealJordanDecomp sim1A where
  kReal := 1
  kComplex := 1
  dim_eq := rfl
  realEig := fun _ ↦ -1 / 2
  complexRe := fun _ ↦ -1 / 10
  complexIm := fun _ ↦ -3
  Q := permThree
  isUnit_Q := isUnit_permThree
  eq_conj := by
    rw [permThree_inv]; obtain ⟨h0, h1, h2⟩ := mkDimEquiv_three_symm
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sim1A_apply, permThree, RealJordanDecomp.mkJordanMatrix_def, Matrix.mul_apply,
        h0, h1, h2]

/-- `sim1Decomp` has distinct complex eigenvalues. -/
theorem sim1Decomp_hasDistinctEigenvalues : sim1Decomp.HasDistinctEigenvalues := by
  rw [RealJordanDecomp.hasDistinctEigenvalues_iff]
  refine ⟨fun i₁ i₂ _ ↦ Fin.ext (by
      have h1 := i₁.2; have h2 := i₂.2; dsimp [sim1Decomp] at h1 h2; omega),
    fun _ ↦ by dsimp [sim1Decomp]; norm_num,
    fun j₁ j₂ hne ↦ absurd (Fin.ext (by
      have h1 := j₁.2; have h2 := j₂.2; dsimp [sim1Decomp] at h1 h2; omega)) hne⟩

/-- The complex block invariant subspace of `sim1A` is
$\mathrm{span}\{\mathbf{e}_0, \mathbf{e}_1\}$. -/
theorem sim1Decomp_blockSubspace_complex (j : Fin sim1Decomp.kComplex) :
    sim1Decomp.blockSubspace (sim1Decomp.complexBlock j) =
      Submodule.span ℝ ({Pi.single 0 (1 : ℝ), Pi.single 1 1} : Set (Fin 3 → ℝ)) := by
  have hj0 : j.1 = 0 := by have h := j.2; dsimp [sim1Decomp] at h; omega
  have hfst : sim1Decomp.complexColFst j = 1 :=
    Fin.ext (by rw [RealJordanDecomp.val_complexColFst]; simp [sim1Decomp, hj0])
  have hsnd : sim1Decomp.complexColSnd j = 2 :=
    Fin.ext (by rw [RealJordanDecomp.val_complexColSnd]; simp [sim1Decomp, hj0])
  rw [sim1Decomp.blockSubspace_complexBlock j, hfst, hsnd]
  have hc1 : sim1Decomp.Q.col (1 : Fin 3) = Pi.single 0 (1 : ℝ) := by
    ext r; fin_cases r <;> simp [sim1Decomp, permThree]
  have hc2 : sim1Decomp.Q.col (2 : Fin 3) = Pi.single 1 (1 : ℝ) := by
    ext r; fin_cases r <;> simp [sim1Decomp, permThree]
  rw [hc1, hc2]

/-- The real block invariant subspace of `sim1A` is $\mathrm{span}\{\mathbf{e}_2\}$. -/
theorem sim1Decomp_blockSubspace_real (i : Fin sim1Decomp.kReal) :
    sim1Decomp.blockSubspace (sim1Decomp.realBlock i) =
      Submodule.span ℝ ({Pi.single 2 (1 : ℝ)} : Set (Fin 3 → ℝ)) := by
  have hi0 : i.1 = 0 := by have h := i.2; dsimp [sim1Decomp] at h; omega
  have hcol : sim1Decomp.realCol i = 0 := Fin.ext (by simp [hi0])
  rw [sim1Decomp.blockSubspace_realBlock i, hcol]
  have hc : sim1Decomp.Q.col (0 : Fin 3) = Pi.single 2 (1 : ℝ) := by
    ext r; fin_cases r <;> simp [sim1Decomp, permThree]
  rw [hc]

/-- Both coordinate subspaces $\mathrm{span}\{\mathbf{e}_0, \mathbf{e}_1\}$ and
$\mathrm{span}\{\mathbf{e}_2\}$ are `sim1A`-invariant. -/
theorem isInvariantSubspace_sim1A :
    IsInvariantSubspace sim1A
        (Submodule.span ℝ ({Pi.single 0 (1 : ℝ), Pi.single 1 1} : Set (Fin 3 → ℝ))) ∧
      IsInvariantSubspace sim1A
        (Submodule.span ℝ ({Pi.single 2 (1 : ℝ)} : Set (Fin 3 → ℝ))) := by
  let j0 : Fin sim1Decomp.kComplex := ⟨0, by simp [sim1Decomp]⟩
  let i0 : Fin sim1Decomp.kReal := ⟨0, by simp [sim1Decomp]⟩
  rw [← sim1Decomp_blockSubspace_complex j0, ← sim1Decomp_blockSubspace_real i0,
    ← mem_invtSubmodule_mulVecLin_iff, ← mem_invtSubmodule_mulVecLin_iff]
  exact ⟨sim1Decomp.blockSubspace_mem_invtSubmodule _,
    sim1Decomp.blockSubspace_mem_invtSubmodule _⟩

/-- Exact ICIS formula for `sim1A`:
$\mathrm{ICIS}(\mathbf{x}_0) = \min(|x_{0,2}|, \sqrt{x_{0,0}^2 + x_{0,1}^2})$. -/
theorem sim1Decomp_icis (x₀ : Fin 3 → ℝ) :
    sim1Decomp.icis x₀ = min |x₀ 2| (Real.sqrt (x₀ 0 ^ 2 + x₀ 1 ^ 2)) := by
  let i0 : Fin sim1Decomp.kReal := ⟨0, by simp [sim1Decomp]⟩
  let j0 : Fin sim1Decomp.kComplex := ⟨0, by simp [sim1Decomp]⟩
  have hQinv : sim1Decomp.Q⁻¹ = permThreeᵀ := permThree_inv
  have hcol0 : sim1Decomp.realCol i0 = 0 := Fin.ext (by simp [i0])
  have hcol1 : sim1Decomp.complexColFst j0 = 1 :=
    Fin.ext (by rw [RealJordanDecomp.val_complexColFst]; simp [sim1Decomp, j0])
  have hcol2 : sim1Decomp.complexColSnd j0 = 2 :=
    Fin.ext (by rw [RealJordanDecomp.val_complexColSnd]; simp [sim1Decomp, j0])
  have ht0 : sim1Decomp.tildeInit x₀ (sim1Decomp.realCol i0) = x₀ 2 := by
    rw [RealJordanDecomp.tildeInit_def, hQinv, hcol0]; simp [permThree, mulVec, dotProduct]
  have ht1 : sim1Decomp.tildeInit x₀ (sim1Decomp.complexColFst j0) = x₀ 0 := by
    rw [RealJordanDecomp.tildeInit_def, hQinv, hcol1]; simp [permThree, mulVec, dotProduct]
  have ht2 : sim1Decomp.tildeInit x₀ (sim1Decomp.complexColSnd j0) = x₀ 1 := by
    rw [RealJordanDecomp.tildeInit_def, hQinv, hcol2]; simp [permThree, mulVec, dotProduct]
  have hw0 : sim1Decomp.blockWeightNorm x₀ (sim1Decomp.realBlock i0) = |x₀ 2| := by
    rw [sim1Decomp.blockWeightNorm_realBlock x₀ i0, ht0]
  have hw1 : sim1Decomp.blockWeightNorm x₀ (sim1Decomp.complexBlock j0) =
      Real.sqrt (x₀ 0 ^ 2 + x₀ 1 ^ 2) := by
    rw [sim1Decomp.blockWeightNorm_complexBlock x₀ j0, ht1, ht2]
  rw [sim1Decomp.icis_eq_inf']
  refine le_antisymm
    (le_min ((Finset.inf'_le _ (Finset.mem_univ (sim1Decomp.realBlock i0))).trans_eq hw0)
      ((Finset.inf'_le _ (Finset.mem_univ (sim1Decomp.complexBlock j0))).trans_eq hw1)) ?_
  refine Finset.le_inf' _ _ fun k _ ↦ ?_
  obtain ⟨u, rfl⟩ := sim1Decomp.blockEquiv.surjective k
  rcases u with i | j
  · have hi : i = i0 := Fin.ext (by have h := i.2; dsimp [sim1Decomp, i0] at h ⊢; omega)
    rw [hi, sim1Decomp.blockEquiv_inl, hw0]; exact min_le_left _ _
  · have hj : j = j0 := Fin.ext (by have h := j.2; dsimp [sim1Decomp, j0] at h ⊢; omega)
    rw [hj, sim1Decomp.blockEquiv_inr, hw1]; exact min_le_right _ _

/-- Exact identifiability characterization for `sim1A`: on any positive horizon $T > 0$,
`sim1A` is identifiable at $\mathbf{x}_0$ iff $x_{0,0}^2 + x_{0,1}^2 \ne 0$ and
$x_{0,2} \ne 0$. -/
theorem isIdentifiableAt_sim1A_iff {x₀ : Fin 3 → ℝ} {T : ℝ} (hT : 0 < T) :
    IsIdentifiableAt sim1A x₀ T ↔ (x₀ 0 ^ 2 + x₀ 1 ^ 2 ≠ 0) ∧ x₀ 2 ≠ 0 := by
  rw [isIdentifiableAt_iff_forall_isProperInvariantSubspace hT]
  have hprop : (∀ L, IsProperInvariantSubspace sim1A L → x₀ ∉ L) ↔
      ¬ ∃ L : Submodule ℝ (Fin 3 → ℝ),
          L ∈ Module.End.invtSubmodule sim1A.mulVecLin ∧ L ≠ ⊤ ∧ x₀ ∈ L := by
    simp [isProperInvariantSubspace_iff, mem_invtSubmodule_mulVecLin_iff]
  rw [hprop, sim1Decomp.exists_proper_invtSubmodule_mem_iff_exists_blockWeightNorm_eq_zero
      sim1Decomp_hasDistinctEigenvalues x₀,
    sim1Decomp.exists_blockWeightNorm_eq_zero_iff_icis_eq_zero x₀, sim1Decomp_icis]
  have hsqrt : Real.sqrt (x₀ 0 ^ 2 + x₀ 1 ^ 2) = 0 ↔ x₀ 0 ^ 2 + x₀ 1 ^ 2 = 0 :=
    Real.sqrt_eq_zero (by positivity)
  have hmin : min |x₀ 2| (Real.sqrt (x₀ 0 ^ 2 + x₀ 1 ^ 2)) = 0 ↔
      |x₀ 2| = 0 ∨ Real.sqrt (x₀ 0 ^ 2 + x₀ 1 ^ 2) = 0 := by
    have h1 : 0 ≤ |x₀ 2| := abs_nonneg _
    have h2 : 0 ≤ Real.sqrt (x₀ 0 ^ 2 + x₀ 1 ^ 2) := Real.sqrt_nonneg _
    rcases le_total |x₀ 2| (Real.sqrt (x₀ 0 ^ 2 + x₀ 1 ^ 2)) with hle | hle
    · rw [min_eq_left hle]
      exact ⟨Or.inl, fun h ↦ h.elim id fun h0 ↦ le_antisymm (hle.trans h0.le) h1⟩
    · rw [min_eq_right hle]
      exact ⟨Or.inr, fun h ↦ h.elim (fun h0 ↦ le_antisymm (hle.trans h0.le) h2) id⟩
  rw [hmin, abs_eq_zero, hsqrt]; tauto

/-- Block-diagonal core matrix of the four-dimensional simulation study with complex pair
$-1/10 \pm b i$ and real eigenvalues $\lambda_3, \lambda_4$. -/
def sim2Block (b l₃ l₄ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then -1 / 10 else if i = 0 ∧ j = 1 then b
    else if i = 1 ∧ j = 0 then -b else if i = 1 ∧ j = 1 then -1 / 10
    else if i = 2 ∧ j = 2 then l₃ else if i = 3 ∧ j = 3 then l₄ else 0

/-- Definitional unfolding of `sim2Block`. -/
theorem sim2Block_def (b l₃ l₄ : ℝ) : sim2Block b l₃ l₄ =
    Matrix.of fun i j : Fin 4 ↦
      if i = 0 ∧ j = 0 then -1 / 10 else if i = 0 ∧ j = 1 then b
      else if i = 1 ∧ j = 0 then -b else if i = 1 ∧ j = 1 then -1 / 10
      else if i = 2 ∧ j = 2 then l₃ else if i = 3 ∧ j = 3 then l₄ else 0 := by rfl

/-- Entrywise evaluation of `sim2Block`. -/
@[simp, grind =] theorem sim2Block_apply (b l₃ l₄ : ℝ) (i j : Fin 4) :
    sim2Block b l₃ l₄ i j =
      if i = 0 ∧ j = 0 then -1 / 10 else if i = 0 ∧ j = 1 then b
      else if i = 1 ∧ j = 0 then -b else if i = 1 ∧ j = 1 then -1 / 10
      else if i = 2 ∧ j = 2 then l₃ else if i = 3 ∧ j = 3 then l₄ else 0 := by rfl

/-- Distinct-eigenvalue system matrix $A = Q \Lambda(b, \lambda_3, \lambda_4) Q^\top$ of the
second simulation study. -/
def sim2A (Q : Matrix (Fin 4) (Fin 4) ℝ) (b l₃ l₄ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Q * sim2Block b l₃ l₄ * Qᵀ

/-- Definitional unfolding of `sim2A`. -/
theorem sim2A_def (Q : Matrix (Fin 4) (Fin 4) ℝ) (b l₃ l₄ : ℝ) :
    sim2A Q b l₃ l₄ = Q * sim2Block b l₃ l₄ * Qᵀ := by rfl

/-- Repeated-eigenvalue system matrix $B = Q \Lambda(b, \lambda_3, \lambda_3) Q^\top$ of the
second simulation study. -/
def sim2B (Q : Matrix (Fin 4) (Fin 4) ℝ) (b l₃ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Q * sim2Block b l₃ l₃ * Qᵀ

/-- Definitional unfolding of `sim2B`. -/
theorem sim2B_def (Q : Matrix (Fin 4) (Fin 4) ℝ) (b l₃ : ℝ) :
    sim2B Q b l₃ = Q * sim2Block b l₃ l₃ * Qᵀ := by rfl

private def permFour : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if (i = 2 ∧ j = 0) ∨ (i = 3 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) then 1 else 0

private lemma permFour_mul_transpose : permFour * permFourᵀ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [permFour, Matrix.mul_apply]

private lemma transpose_mul_permFour : permFourᵀ * permFour = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [permFour, Matrix.mul_apply]

private lemma mkDimEquiv_four_symm :
    let e := RealJordanDecomp.mkDimEquiv 2 1 (rfl : 2 + 2 * 1 = 4)
    e.symm 0 = Sum.inl 0 ∧ e.symm 1 = Sum.inl 1 ∧
      e.symm 2 = Sum.inr (0, 0) ∧ e.symm 3 = Sum.inr (0, 1) := by
  intro e
  refine ⟨e.symm_apply_eq.mpr (Fin.ext (by simp [e])),
    e.symm_apply_eq.mpr (Fin.ext (by simp [e])),
    e.symm_apply_eq.mpr (Fin.ext (by simp [e])), e.symm_apply_eq.mpr (Fin.ext (by simp [e]))⟩

/-- Explicit real Jordan decomposition of `sim2A Q b l₃ l₄` for orthogonal $Q \in O(4)$. -/
def sim2Decomp {Q : Matrix (Fin 4) (Fin 4) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin 4) ℝ)
    (b l₃ l₄ : ℝ) : RealJordanDecomp (sim2A Q b l₃ l₄) where
  kReal := 2
  kComplex := 1
  dim_eq := rfl
  realEig := ![l₃, l₄]
  complexRe := fun _ ↦ -1 / 10
  complexIm := fun _ ↦ -b
  Q := Q * permFour
  isUnit_Q := by
    have hQt : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hQ
    have hQt' : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hQ
    refine ⟨⟨Q * permFour, permFourᵀ * Qᵀ, ?_, ?_⟩, rfl⟩
    · calc Q * permFour * (permFourᵀ * Qᵀ) = Q * (permFour * permFourᵀ) * Qᵀ := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [permFour_mul_transpose, Matrix.mul_one, hQt]
    · calc permFourᵀ * Qᵀ * (Q * permFour) = permFourᵀ * (Qᵀ * Q) * permFour := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hQt', Matrix.mul_one, transpose_mul_permFour]
  eq_conj := by
    have hQt : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hQ
    have hinv : (Q * permFour)⁻¹ = permFourᵀ * Qᵀ := Matrix.inv_eq_right_inv <| by
      calc Q * permFour * (permFourᵀ * Qᵀ) = Q * (permFour * permFourᵀ) * Qᵀ := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [permFour_mul_transpose, Matrix.mul_one, hQt]
    obtain ⟨h0, h1, h2, h3⟩ := mkDimEquiv_four_symm
    have hblk : permFour * RealJordanDecomp.mkJordanMatrix 2 1 rfl ![l₃, l₄]
        (fun _ ↦ -1 / 10) (fun _ ↦ -b) * permFourᵀ = sim2Block b l₃ l₄ := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [sim2Block_apply, permFour, RealJordanDecomp.mkJordanMatrix_def, Matrix.mul_apply,
          h0, h1, h2, h3]
    rw [hinv, sim2A_def, ← hblk]; simp only [Matrix.mul_assoc]

/-- Parameter ranges $b \in [2, 4]$, $\lambda_3 \in [-4/5, -2/5]$, $\lambda_4 \in [-2, -6/5]$
imply $b \ne 0$ and $\lambda_3 \ne \lambda_4$. -/
theorem sim2ParamRanges_distinct {b l₃ l₄ : ℝ} (hb : b ∈ Set.Icc (2 : ℝ) 4)
    (hl₃ : l₃ ∈ Set.Icc (-4 / 5 : ℝ) (-2 / 5)) (hl₄ : l₄ ∈ Set.Icc (-2 : ℝ) (-6 / 5)) :
    b ≠ 0 ∧ l₃ ≠ l₄ :=
  ⟨by linarith [hb.1], by linarith [hl₃.1, hl₄.2]⟩

/-- `sim2Decomp` has distinct complex eigenvalues whenever $b \ne 0$ and
$\lambda_3 \ne \lambda_4$. -/
theorem sim2Decomp_hasDistinctEigenvalues {Q : Matrix (Fin 4) (Fin 4) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 4) ℝ) {b l₃ l₄ : ℝ} (hb : b ≠ 0) (hl : l₃ ≠ l₄) :
    (sim2Decomp hQ b l₃ l₄).HasDistinctEigenvalues := by
  rw [RealJordanDecomp.hasDistinctEigenvalues_iff]
  refine ⟨fun i₁ i₂ h ↦ ?_, fun _ ↦ neg_ne_zero.mpr hb,
    fun j₁ j₂ hne ↦ absurd (Fin.ext (by
      have h1 := j₁.2; have h2 := j₂.2; dsimp [sim2Decomp] at h1 h2; omega)) hne⟩
  have h1 := i₁.2; have h2 := i₂.2; dsimp [sim2Decomp] at h1 h2 h
  have hc1 : i₁.1 = 0 ∨ i₁.1 = 1 := by omega
  have hc2 : i₂.1 = 0 ∨ i₂.1 = 1 := by omega
  rcases hc1 with h10 | h11 <;> rcases hc2 with h20 | h21
  · exact Fin.ext (h10.trans h20.symm)
  · exfalso; apply hl
    have hi1 : i₁ = (0 : Fin 2) := Fin.ext h10; have hi2 : i₂ = (1 : Fin 2) := Fin.ext h21
    simpa [hi1, hi2] using h
  · exfalso; apply hl.symm
    have hi1 : i₁ = (1 : Fin 2) := Fin.ext h11; have hi2 : i₂ = (0 : Fin 2) := Fin.ext h20
    simpa [hi1, hi2] using h
  · exact Fin.ext (h11.trans h21.symm)

/-- Simulation case (A): `sim2A Q b l₃ l₄` is identifiable at $\mathbf{x}_0^{(a)}$ over $T > 0$
whenever $\mathrm{ICIS}(\mathbf{x}_0^{(a)}) > 0$. -/
theorem isIdentifiableAt_sim2A_of_icis_pos {Q : Matrix (Fin 4) (Fin 4) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 4) ℝ) {b l₃ l₄ : ℝ} (hb : b ≠ 0) (hl : l₃ ≠ l₄)
    {x₀a : Fin 4 → ℝ} {T : ℝ} (hT : 0 < T) (hicis : 0 < (sim2Decomp hQ b l₃ l₄).icis x₀a) :
    IsIdentifiableAt (sim2A Q b l₃ l₄) x₀a T := by
  rw [isIdentifiableAt_iff_forall_isProperInvariantSubspace hT]
  intro L hL hxL
  obtain ⟨hLinv, hLne⟩ := isProperInvariantSubspace_iff.mp hL
  have hex : ∃ L' : Submodule ℝ (Fin 4 → ℝ),
      L' ∈ Module.End.invtSubmodule (sim2A Q b l₃ l₄).mulVecLin ∧ L' ≠ ⊤ ∧ x₀a ∈ L' :=
    ⟨L, mem_invtSubmodule_mulVecLin_iff.mpr hLinv, hLne, hxL⟩
  have h0 := ((sim2Decomp hQ b l₃ l₄).exists_blockWeightNorm_eq_zero_iff_icis_eq_zero x₀a).mp <|
    ((sim2Decomp hQ b l₃ l₄).exists_proper_invtSubmodule_mem_iff_exists_blockWeightNorm_eq_zero
      (sim2Decomp_hasDistinctEigenvalues hQ hb hl) x₀a).mp hex
  linarith

/-- Orthogonal projection $(I_4 - Q_{\cdot 3} Q_{\cdot 3}^\top)\mathbf{x}_0^{(a)}$ orthogonal to
the fourth column of $Q$. -/
def sim2ProjCol3 (Q : Matrix (Fin 4) (Fin 4) ℝ) (x₀a : Fin 4 → ℝ) : Fin 4 → ℝ :=
  (1 - Matrix.vecMulVec (Q.col 3) (Q.col 3)) *ᵥ x₀a

/-- Definitional unfolding of `sim2ProjCol3`. -/
theorem sim2ProjCol3_def (Q : Matrix (Fin 4) (Fin 4) ℝ) (x₀a : Fin 4 → ℝ) :
    sim2ProjCol3 Q x₀a = (1 - Matrix.vecMulVec (Q.col 3) (Q.col 3)) *ᵥ x₀a := by rfl

/-- Normalized projected initial condition $\mathbf{x}_0^{(b)}$ for simulation case (B). -/
def sim2InitB (Q : Matrix (Fin 4) (Fin 4) ℝ) (x₀a : Fin 4 → ℝ) : Fin 4 → ℝ :=
  (Real.sqrt (∑ i : Fin 4, (sim2ProjCol3 Q x₀a i) ^ 2))⁻¹ • sim2ProjCol3 Q x₀a

/-- Definitional unfolding of `sim2InitB`. -/
theorem sim2InitB_def (Q : Matrix (Fin 4) (Fin 4) ℝ) (x₀a : Fin 4 → ℝ) :
    sim2InitB Q x₀a =
      (Real.sqrt (∑ i : Fin 4, (sim2ProjCol3 Q x₀a i) ^ 2))⁻¹ • sim2ProjCol3 Q x₀a := by rfl

/-- Orthogonality $Q_{\cdot 3} \cdot \mathbf{x}_0^{(b)} = 0$ for orthogonal $Q \in O(4)$. -/
theorem dotProduct_col_three_sim2InitB {Q : Matrix (Fin 4) (Fin 4) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 4) ℝ) (x₀a : Fin 4 → ℝ) :
    Q.col 3 ⬝ᵥ sim2InitB Q x₀a = 0 := by
  have hcol3 : Q.col 3 ⬝ᵥ Q.col 3 = 1 := by
    have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hQ
    simpa [Matrix.mul_apply, dotProduct, Matrix.col_apply] using congrFun (congrFun hQtQ 3) 3
  have hproj : Q.col 3 ⬝ᵥ sim2ProjCol3 Q x₀a = 0 := by
    rw [sim2ProjCol3_def, sub_mulVec, one_mulVec, dotProduct_sub]
    have hvmv : Matrix.vecMulVec (Q.col 3) (Q.col 3) *ᵥ x₀a =
        (Q.col 3 ⬝ᵥ x₀a) • Q.col 3 := by
      ext i; simp [Matrix.vecMulVec_apply, mulVec, dotProduct, Finset.mul_sum, mul_comm,
        mul_left_comm]
    rw [hvmv, dotProduct_smul, hcol3, smul_eq_mul, mul_one, sub_self]
  rw [sim2InitB_def, dotProduct_smul, hproj, smul_zero]

/-- Simulation case (B): $\mathbf{x}_0^{(b)}$ has zero ICIS under `sim2Decomp`. -/
theorem sim2Decomp_icis_sim2InitB {Q : Matrix (Fin 4) (Fin 4) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 4) ℝ) (b l₃ l₄ : ℝ) (x₀a : Fin 4 → ℝ) :
    (sim2Decomp hQ b l₃ l₄).icis (sim2InitB Q x₀a) = 0 := by
  let D := sim2Decomp hQ b l₃ l₄
  rw [← D.exists_blockWeightNorm_eq_zero_iff_icis_eq_zero]
  let i1 : Fin D.kReal := ⟨1, by simp [D, sim2Decomp]⟩
  refine ⟨D.realBlock i1, ?_⟩
  rw [D.blockWeightNorm_realBlock (sim2InitB Q x₀a) i1, abs_eq_zero, D.tildeInit_def]
  have hQt : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hQ
  have hinv : D.Q⁻¹ = permFourᵀ * Qᵀ := Matrix.inv_eq_right_inv <| by
    change Q * permFour * (permFourᵀ * Qᵀ) = 1
    calc Q * permFour * (permFourᵀ * Qᵀ) = Q * (permFour * permFourᵀ) * Qᵀ := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [permFour_mul_transpose, Matrix.mul_one, hQt]
  have hcol1 : D.realCol i1 = 1 := Fin.ext (by simp [i1])
  rw [hinv, ← mulVec_mulVec, hcol1]
  have hrow : (permFourᵀ *ᵥ (Qᵀ *ᵥ sim2InitB Q x₀a)) 1 = (Qᵀ *ᵥ sim2InitB Q x₀a) 3 := by
    simp [permFour, mulVec, dotProduct, Fin.sum_univ_four]
  have hdot : (Qᵀ *ᵥ sim2InitB Q x₀a) 3 = Q.col 3 ⬝ᵥ sim2InitB Q x₀a := by
    simp [mulVec, dotProduct, Matrix.col_apply]
  rw [hrow, hdot, dotProduct_col_three_sim2InitB hQ x₀a]

/-- Simulation case (B): `sim2A Q b l₃ l₄` is unidentifiable at $\mathbf{x}_0^{(b)}$. -/
theorem not_isIdentifiableAt_sim2A_sim2InitB {Q : Matrix (Fin 4) (Fin 4) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 4) ℝ) {b l₃ l₄ : ℝ} (hb : b ≠ 0) (hl : l₃ ≠ l₄)
    (x₀a : Fin 4 → ℝ) {T : ℝ} (hT : 0 < T) :
    ¬ IsIdentifiableAt (sim2A Q b l₃ l₄) (sim2InitB Q x₀a) T := by
  rw [isIdentifiableAt_iff_forall_isProperInvariantSubspace hT]
  have h0 : (sim2Decomp hQ b l₃ l₄).icis (sim2InitB Q x₀a) = 0 :=
    sim2Decomp_icis_sim2InitB hQ b l₃ l₄ x₀a
  obtain ⟨L, hLinv, hLne, hxL⟩ :=
    ((sim2Decomp hQ b l₃ l₄).exists_proper_invtSubmodule_mem_iff_exists_blockWeightNorm_eq_zero
      (sim2Decomp_hasDistinctEigenvalues hQ hb hl) (sim2InitB Q x₀a)).mpr
      (((sim2Decomp hQ b l₃ l₄).exists_blockWeightNorm_eq_zero_iff_icis_eq_zero _).mpr h0)
  exact fun hall ↦ hall L
    (isProperInvariantSubspace_iff.mpr ⟨mem_invtSubmodule_mulVecLin_iff.mp hLinv, hLne⟩) hxL

/-- Simulation case (C): `sim2B Q b l₃` has repeated eigenvalue $\lambda_3$ and is therefore
unidentifiable at every initial state $\mathbf{x}_0 \in \mathbb{R}^4$. -/
theorem not_isIdentifiableAt_sim2B {Q : Matrix (Fin 4) (Fin 4) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 4) ℝ) (b l₃ : ℝ) (x₀ : Fin 4 → ℝ)
    {T : ℝ} (hT : 0 < T) : ¬ IsIdentifiableAt (sim2B Q b l₃) x₀ T := by
  have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hQ
  have hQQt : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hQ
  let M := sim2Block b l₃ l₃; let y₀ := Qᵀ *ᵥ x₀
  have hMpow (k : ℕ) : (sim2B Q b l₃) ^ k *ᵥ x₀ = Q *ᵥ (M ^ k *ᵥ y₀) := by
    have hconj : (sim2B Q b l₃) ^ k = Q * M ^ k * Qᵀ := by
      induction k with
      | zero => simp [hQQt]
      | succ k ih =>
        rw [pow_succ, ih, sim2B_def, pow_succ]
        calc Q * M ^ k * Qᵀ * (Q * M * Qᵀ) = Q * M ^ k * (Qᵀ * Q) * M * Qᵀ := by
              simp only [Matrix.mul_assoc]
          _ = Q * (M ^ k * M) * Qᵀ := by rw [hQtQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hconj, ← mulVec_mulVec, ← mulVec_mulVec]
  have hM23 (k : ℕ) : (M ^ k *ᵥ y₀) 2 = l₃ ^ k * y₀ 2 ∧ (M ^ k *ᵥ y₀) 3 = l₃ ^ k * y₀ 3 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← mulVec_mulVec]
      have h2 : (M *ᵥ (M ^ k *ᵥ y₀)) 2 = l₃ * (M ^ k *ᵥ y₀) 2 := by
        simp [M, mulVec, dotProduct, Fin.sum_univ_four]
      have h3 : (M *ᵥ (M ^ k *ᵥ y₀)) 3 = l₃ * (M ^ k *ᵥ y₀) 3 := by
        simp [M, mulVec, dotProduct, Fin.sum_univ_four]
      exact ⟨by rw [h2, ih.1]; ring, by rw [h3, ih.2]; ring⟩
  let c : Fin 4 → ℝ :=
    if y₀ 2 = 0 ∧ y₀ 3 = 0 then fun i ↦ if i = 2 then 1 else 0
    else fun i ↦ if i = 2 then y₀ 3 else if i = 3 then -y₀ 2 else 0
  have hc_ne : c ≠ 0 := by
    by_cases h0 : y₀ 2 = 0 ∧ y₀ 3 = 0
    · intro h; simpa [c, h0] using congrFun h 2
    · intro h
      have h2 : y₀ 3 = 0 := by simpa [c, h0] using congrFun h 2
      have h3 : -y₀ 2 = 0 := by simpa [c, h0] using congrFun h 3
      exact h0 ⟨neg_eq_zero.mp h3, h2⟩
  have hc_orth (k : ℕ) : c ⬝ᵥ (M ^ k *ᵥ y₀) = 0 := by
    obtain ⟨hk2, hk3⟩ := hM23 k
    by_cases h0 : y₀ 2 = 0 ∧ y₀ 3 = 0
    · simp [c, h0, dotProduct, hk2]
    · simp only [c, h0, ↓reduceIte, dotProduct, Fin.sum_univ_four, Fin.reduceEq, zero_mul,
        zero_add, hk2, hk3]; ring
  rw [isIdentifiableAt_iff_span_pow_eq_top hT]; intro htop
  let w := Q *ᵥ c
  have hw_ne : w ≠ 0 := fun h0 ↦ hc_ne <| by
    have := congrArg (Qᵀ *ᵥ ·) h0; simpa [w, mulVec_mulVec, hQtQ] using this
  let φ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ w ⬝ᵥ v, map_add' := dotProduct_add w,
      map_smul' := fun r v ↦ by simp [dotProduct_smul] }
  have hker : Submodule.span ℝ (Set.range fun k : ℕ ↦ (sim2B Q b l₃) ^ k *ᵥ x₀) ≤
      LinearMap.ker φ := Submodule.span_le.mpr <| by
    rintro _ ⟨k, rfl⟩; change (Q *ᵥ c) ⬝ᵥ ((sim2B Q b l₃) ^ k *ᵥ x₀) = 0
    rw [hMpow k, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hQtQ, one_mulVec,
      hc_orth k]
  rw [htop] at hker
  have hw0 : w ⬝ᵥ w = 0 := hker (Submodule.mem_top (x := w))
  apply hw_ne; ext i
  have hsq : ∑ j : Fin 4, (w j) ^ 2 = 0 := by simpa [dotProduct, sq] using hw0
  exact sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (w j)).mp hsq i (Finset.mem_univ i))

/-- Span criterion for linear-in-parameters ODE systems $D\mathbf{x}(t) = A f(\mathbf{x}(t))$:
for $d_1 \ge 1$, the matrix $A \in M_{d_1 \times d_2}(\mathbb{R})$ is uniquely determined by the
values $A f(\mathbf{x}(t))$ on $[0, T]$ if and only if $\{f(\mathbf{x}(t)) : t \in [0, T]\}$
spans $\mathbb{R}^{d_2}$. -/
theorem linearInParameters_unique_iff_span_eq_top {d₁ d₂ : ℕ} [NeZero d₁]
    (f : (Fin d₁ → ℝ) → (Fin d₂ → ℝ)) (A : Matrix (Fin d₁) (Fin d₂) ℝ)
    (x : ℝ → Fin d₁ → ℝ) (T : ℝ) :
    (∀ B : Matrix (Fin d₁) (Fin d₂) ℝ,
        (∀ t ∈ Set.Icc 0 T, B *ᵥ f (x t) = A *ᵥ f (x t)) → B = A) ↔
      Submodule.span ℝ (Set.range fun t : Set.Icc 0 T ↦ f (x t)) = ⊤ := by
  refine ⟨fun huniq ↦ ?_, fun htop B hB ↦ ?_⟩
  · by_contra hne
    obtain ⟨C, hCompl⟩ :=
      Submodule.exists_isCompl (Submodule.span ℝ (Set.range fun t : Set.Icc 0 T ↦ f (x t)))
    have hCne : C ≠ ⊥ := fun h0 ↦ hne (by simpa [h0] using hCompl.sup_eq_top)
    obtain ⟨w, hwC, hwne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hCne
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin d₂, w j₀ ≠ 0 := by
      by_contra h; push Not at h; exact hwne (funext h)
    let proj : (Fin d₂ → ℝ) →ₗ[ℝ] C :=
      C.projectionOnto (Submodule.span ℝ (Set.range fun t : Set.Icc 0 T ↦ f (x t))) hCompl.symm
    let φ : (Fin d₂ → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj j₀).comp (C.subtype.comp proj)
    let c : Fin d₂ → ℝ := fun j ↦ φ (Pi.single j 1)
    have hφ_eq (v : Fin d₂ → ℝ) : φ v = c ⬝ᵥ v := by
      have hv : v = ∑ j : Fin d₂, v j • Pi.single j (1 : ℝ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      rw [map_sum]; simp [dotProduct, c, mul_comm]
    have hc_ne : c ≠ 0 := fun h0 ↦ hj₀ <| by
      have h1 : φ w = w j₀ := by
        simp [φ, proj, Submodule.projectionOnto_apply_of_mem_left hCompl.symm hwC]
      have h2 : φ w = 0 := by rw [hφ_eq, h0, zero_dotProduct]
      exact h1.symm.trans h2
    let i₀ : Fin d₁ := ⟨0, NeZero.pos d₁⟩
    let E : Matrix (Fin d₁) (Fin d₂) ℝ := Matrix.of fun i j ↦ if i = i₀ then c j else 0
    have hE_ne : E ≠ 0 := fun h0 ↦ hc_ne <| funext fun j ↦ by
      simpa [E] using congrFun (congrFun h0 i₀) j
    have hE_orth (t : ℝ) (ht : t ∈ Set.Icc 0 T) : E *ᵥ f (x t) = 0 := by
      ext i
      by_cases hi : i = i₀
      · subst hi
        have hmem : f (x t) ∈ Submodule.span ℝ (Set.range fun s : Set.Icc 0 T ↦ f (x s)) :=
          Submodule.subset_span ⟨⟨t, ht⟩, rfl⟩
        have hφ0 : φ (f (x t)) = 0 := by
          simp [φ, proj, Submodule.projectionOnto_apply_of_mem_right hCompl.symm hmem]
        simpa [E, mulVec, dotProduct, hφ_eq] using hφ0
      · simp [E, mulVec, dotProduct, hi]
    have hBA : A + E = A := huniq (A + E) fun t ht ↦ by rw [add_mulVec, hE_orth t ht, add_zero]
    exact hE_ne (add_eq_left.mp hBA)
  · have hker : Submodule.span ℝ (Set.range fun t : Set.Icc 0 T ↦ f (x t)) ≤
        LinearMap.ker (B - A).mulVecLin := Submodule.span_le.mpr <| by
      rintro _ ⟨⟨t, ht⟩, rfl⟩; change (B - A) *ᵥ f (x t) = 0; rw [sub_mulVec, hB t ht, sub_self]
    rw [htop] at hker; ext i j
    have hij := congrFun (hker (Submodule.mem_top (x := Pi.single j (1 : ℝ)))) i
    simpa [mulVec_single_one, sub_eq_zero] using hij

end SimulationsAndLinearInParams

end Papers.arxiv_2103_05660

end
