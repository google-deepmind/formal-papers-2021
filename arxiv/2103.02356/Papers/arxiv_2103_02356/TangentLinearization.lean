module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henrik Eisenmann, Felix Krahmer, Max
   Pfeffer, André Uschmajew, "Riemannian thresholding methods for row-sparse and low-rank matrix
   recovery", arXiv:2103.02356, https://arxiv.org/abs/2103.02356. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Papers.arxiv_2103_02356.IHTAlgorithms

/-!
# Fixed-Support Tangent Spaces, Commutation, and Projection Linearization (`arXiv:2103.02356v2`)

Formalizes the fixed-support low-rank variety tangent space `T_{X^*} \mathcal{M}_{k,S^*}`,
commutation of row-support restriction `D_{S^*}` with the rank-`k` tangent projector
`P_{T_{X^*} \mathcal{M}_k}`, Wedin singular-subspace perturbation bounds on tangent projectors,
and first-order quadratic linearization of `\mathbf{P}_{\mathcal{M}_k}` and
`\mathbf{P}_{k,s} = \mathbf{T}_k \circ \mathbf{H}_s`.

## Main declarations

- `rowDiagProj`, `rowRestrictLinearMap`, `rowDiagProj_mul_colProj_eq`,
  `rowRestrict_lowRankTangentProj_comm`.
- `rowSupportSubmodule`, `fixedSupportTangentSubspace`, `fixedSupportTangentProj`,
  `norm_lowRankTangentProj_sub_le`.
- `norm_sub_lowRankProj_sub_lowRankTangentProj_le`,
  `norm_sub_quasiProj_sub_fixedSupportTangentProj_le`.

## Source correspondence (`main.tex`, `arXiv:2103.02356v2`)

- Fixed-support manifold & projection linearization (Proposition 2.6 & Proposition 3.3,
  lines 374–398, 512–525): `fixedSupportTangentSubspace`, `fixedSupportTangentProj`,
  `rowRestrict_lowRankTangentProj_comm`, `norm_lowRankTangentProj_sub_le`,
  `norm_sub_lowRankProj_sub_lowRankTangentProj_le`,
  `norm_sub_quasiProj_sub_fixedSupportTangentProj_le`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset Metric Set Topology
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2103_02356

/-! ### 3. Fixed-Support Low-Rank Tangent Space, Commutation, and Projection Linearization -/
section FixedSupportTangentAndLinearization

/-- Row-restriction diagonal projection matrix `D_S` (`1` on `S`, `0` off `S`). -/
def rowDiagProj {m : Type*} [DecidableEq m] (S : Finset m) : Matrix m m ℝ :=
  Matrix.diagonal fun i ↦ if i ∈ S then 1 else 0

theorem rowDiagProj_def {m : Type*} [DecidableEq m] (S : Finset m) :
    rowDiagProj S = Matrix.diagonal fun i ↦ if i ∈ S then 1 else 0 := rfl

theorem rowDiagProj_mul_eq_rowRestrict {m n : Type*} [Fintype m] [DecidableEq m]
    (S : Finset m) (Z : Matrix m n ℝ) : rowDiagProj S * Z = rowRestrict S Z := by
  ext i j; rw [rowDiagProj, Matrix.diagonal_mul, rowRestrict_apply]; split_ifs <;> simp

theorem rowDiagProj_transpose {m : Type*} [DecidableEq m] (S : Finset m) :
    (rowDiagProj S)ᵀ = rowDiagProj S := by
  simp [rowDiagProj]

theorem rowDiagProj_mul_self {m : Type*} [Fintype m] [DecidableEq m] (S : Finset m) :
    rowDiagProj S * rowDiagProj S = rowDiagProj S := by
  ext i j
  rw [rowDiagProj, Matrix.diagonal_mul_diagonal]
  simp only [Matrix.diagonal_apply]; split_ifs <;> simp

theorem rowRestrict_eq_self_of_subset {m n : Type*} [Fintype m]
    {S : Finset m} {Z : Matrix m n ℝ} (hZ : Z.nonzeroRowFinset ⊆ S) : rowRestrict S Z = Z :=
  rowRestrict_eq_self_of_nonzeroRowFinset_subset hZ

/-- Linear operator `D_S : Z ↦ rowRestrict S Z`. -/
def rowRestrictLinearMap (m n : Type*) (S : Finset m) :
    Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ where
  toFun := rowRestrict S
  map_add' X Y := by
    classical
    ext i j; simp only [rowRestrict_apply, Matrix.add_apply]; split_ifs <;> simp
  map_smul' c X := by
    classical
    ext i j; simp only [rowRestrict_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

@[simp, grind =]
theorem rowRestrictLinearMap_apply {m n : Type*} (S : Finset m)
    (Z : Matrix m n ℝ) : rowRestrictLinearMap m n S Z = rowRestrict S Z := rfl

theorem rowRestrict_idempotent {m n : Type*} (S : Finset m)
    (Z : Matrix m n ℝ) : rowRestrict S (rowRestrict S Z) = rowRestrict S Z := by
  classical
  ext i j; simp only [rowRestrict_apply]; split_ifs <;> rfl

theorem inner_rowRestrict_left {m n : Type*} [Fintype m] [Fintype n] (S : Finset m)
    (X Y : Matrix m n ℝ) : ⟪rowRestrict S X, Y⟫_ℝ = ⟪X, rowRestrict S Y⟫_ℝ := by
  classical
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, rowRestrict_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> ring

theorem norm_rowRestrict_le {m n : Type*} [Fintype m] [Fintype n] (S : Finset m)
    (Z : Matrix m n ℝ) : ‖rowRestrict S Z‖ ≤ ‖Z‖ := by
  classical
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_sum_entries, frobenius_norm_sq_eq_sum_entries]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  rw [rowRestrict_apply]; split_ifs
  · exact le_rfl
  · simpa using sq_nonneg (Z i j)

theorem frobenius_norm_sq_eq_rowRestrict_add_sub {m n : Type*} [Fintype m] [Fintype n]
    (S : Finset m) (Z : Matrix m n ℝ) :
    ‖Z‖ ^ 2 = ‖rowRestrict S Z‖ ^ 2 + ‖Z - rowRestrict S Z‖ ^ 2 := by
  classical
  rw [frobenius_norm_sq_eq_sum_entries, frobenius_norm_sq_eq_sum_entries,
    frobenius_norm_sq_eq_sum_entries, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.sub_apply, rowRestrict_apply]; split_ifs <;> ring

/-- When `Xstar.nonzeroRowFinset ⊆ S`, `D_S` leaves `colProj Xstar` invariant on the left and right:
`rowDiagProj S * colProj Xstar = colProj Xstar` and
`colProj Xstar * rowDiagProj S = colProj Xstar`. -/
theorem rowDiagProj_mul_colProj_eq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] {S : Finset m} {Xstar : Matrix m n ℝ} (hS : Xstar.nonzeroRowFinset ⊆ S) :
    rowDiagProj S * Matrix.colProj Xstar = Matrix.colProj Xstar ∧
      Matrix.colProj Xstar * rowDiagProj S = Matrix.colProj Xstar := by
  have hP : rowDiagProj S * Matrix.colProj Xstar = Matrix.colProj Xstar := by
    apply Matrix.toEuclideanLin.injective
    apply LinearMap.ext; intro y
    have hrange : LinearMap.range Xstar.toEuclideanLin ≤
        {v : EuclideanSpace ℝ m | ∀ i ∉ S, v.ofLp i = 0} := by
      rintro _ ⟨x, rfl⟩ i hi
      change (Xstar *ᵥ x.ofLp) i = 0
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hx0 : Xstar i j = 0 := by
        by_contra hne; exact hi (hS ((Xstar.mem_nonzeroRowFinset_iff i).mpr ⟨j, hne⟩))
      simp [hx0]
    have hmem : (Matrix.colProj Xstar).toEuclideanLin y ∈ LinearMap.range Xstar.toEuclideanLin := by
      change ((LinearMap.toContinuousLinearMap (Matrix.colProj Xstar).toEuclideanLin) y) ∈ _
      rw [Matrix.toEuclideanLin_colProj]
      exact Submodule.starProjection_apply_mem _ y
    have hzero := hrange hmem
    ext i
    change ((rowDiagProj S * Matrix.colProj Xstar) *ᵥ y.ofLp) i =
      ((Matrix.colProj Xstar) *ᵥ y.ofLp) i
    rw [← Matrix.mulVec_mulVec, rowDiagProj, Matrix.mulVec_diagonal]
    split_ifs with hi
    · simp
    · rw [zero_mul]
      exact (hzero i hi).symm
  have hP_right : Matrix.colProj Xstar * rowDiagProj S = Matrix.colProj Xstar := by
    have ht := congrArg Matrix.transpose hP
    rw [Matrix.transpose_mul, rowDiagProj_transpose,
      show (Matrix.colProj Xstar)ᵀ = Matrix.colProj Xstar by
        simpa using (Matrix.isHermitian_colProj Xstar).eq] at ht
    exact ht
  exact ⟨hP, hP_right⟩

/-- Commutation of support projection `D_S` and low-rank tangent projector `P_{T_{X^*} M_k}`. -/
theorem rowRestrict_lowRankTangentProj_comm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {S : Finset m} {Xstar : Matrix m n ℝ}
    (hS : Xstar.nonzeroRowFinset ⊆ S) (Z : Matrix m n ℝ) :
    rowRestrict S (Matrix.lowRankTangentProj Xstar Z) =
      Matrix.lowRankTangentProj Xstar (rowRestrict S Z) := by
  obtain ⟨hPL, hPR⟩ := rowDiagProj_mul_colProj_eq hS
  have h1 : rowRestrict S (Matrix.lowRankTangentProj Xstar Z) =
      rowDiagProj S * Matrix.colProj Xstar * Z + rowDiagProj S * Z * Matrix.rowProj Xstar -
        rowDiagProj S * Matrix.colProj Xstar * Z * Matrix.rowProj Xstar := by
    rw [← rowDiagProj_mul_eq_rowRestrict, Matrix.lowRankTangentProj_def, Matrix.mul_sub,
      Matrix.mul_add]
    simp only [Matrix.mul_assoc]
  have h2 : Matrix.lowRankTangentProj Xstar (rowRestrict S Z) =
      Matrix.colProj Xstar * rowDiagProj S * Z + rowDiagProj S * Z * Matrix.rowProj Xstar -
        Matrix.colProj Xstar * rowDiagProj S * Z * Matrix.rowProj Xstar := by
    rw [← rowDiagProj_mul_eq_rowRestrict, Matrix.lowRankTangentProj_def]
    simp only [Matrix.mul_assoc]
  rw [h1, h2, hPL, hPR]

/-- Submodule of `m × n` real matrices whose nonzero rows lie in `S`. -/
def rowSupportSubmodule {m n : Type*} [Fintype m] (S : Finset m) :
    Submodule ℝ (Matrix m n ℝ) where
  carrier := { Z : Matrix m n ℝ | Z.nonzeroRowFinset ⊆ S }
  add_mem' {X Y} hX hY i hi := by
    rw [Matrix.mem_nonzeroRowFinset_iff] at hi
    obtain ⟨j, hij⟩ := hi
    by_cases hXj : X i j = 0
    · have hYj : Y i j ≠ 0 := fun hy ↦ hij (by simp [hXj, hy])
      exact hY ((Y.mem_nonzeroRowFinset_iff i).mpr ⟨j, hYj⟩)
    · exact hX ((X.mem_nonzeroRowFinset_iff i).mpr ⟨j, hXj⟩)
  zero_mem' i hi := by simp at hi
  smul_mem' c X hX i hi := by
    rw [Matrix.mem_nonzeroRowFinset_iff] at hi
    obtain ⟨j, hcij⟩ := hi
    exact hX ((X.mem_nonzeroRowFinset_iff i).mpr ⟨j, right_ne_zero_of_mul hcij⟩)

/-- Canonical fixed-support tangent subspace
`T_{X^*} M_{k,S^*} = T_{X^*} M_k ∩ {Z | supp(Z) ⊆ S}`. -/
def fixedSupportTangentSubspace {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (Xstar : Matrix m n ℝ) (S : Finset m) :
    Submodule ℝ (Matrix m n ℝ) :=
  Matrix.lowRankTangentSubspace Xstar ⊓ rowSupportSubmodule S

theorem mem_fixedSupportTangentSubspace_iff {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {Xstar : Matrix m n ℝ} {S : Finset m} {Z : Matrix m n ℝ} :
    Z ∈ fixedSupportTangentSubspace Xstar S ↔
      Z ∈ Matrix.lowRankTangentSubspace Xstar ∧ Z.nonzeroRowFinset ⊆ S := Iff.rfl

theorem fixedSupportTangentSubspace_subset_lowRankRowSparseSet {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq m] [DecidableEq n] {k s : ℕ} {Xstar : Matrix m n ℝ}
    {S : Finset m} (hXstar : Xstar.rank ≤ k) (hS : S.card ≤ s)
    {Z : Matrix m n ℝ} (hZ : Z ∈ fixedSupportTangentSubspace Xstar S) :
    Z ∈ lowRankRowSparseSet (2 * k) s m n := by
  rw [mem_fixedSupportTangentSubspace_iff, Matrix.mem_lowRankTangentSubspace_iff] at hZ
  have hZr : Z.rank ≤ 2 * k := by
    rw [← hZ.1]
    exact (Matrix.rank_lowRankTangentProj_le Xstar Z).trans (Nat.mul_le_mul_left 2 hXstar)
  exact ⟨hZr, (Finset.card_le_card hZ.2).trans hS⟩

/-- Orthogonal projector `P_{T_{X^*} M_{k,S^*}} = D_S ∘ P_{T_{X^*} M_k}` onto
`T_{X^*} M_{k,S^*}` when `Xstar.nonzeroRowFinset ⊆ S`. -/
def fixedSupportTangentProj {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (Xstar : Matrix m n ℝ) (S : Finset m) : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ :=
  (rowRestrictLinearMap m n S).comp (Matrix.lowRankTangentProjLinearMap Xstar)

@[simp, grind =]
theorem fixedSupportTangentProj_apply {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (Xstar : Matrix m n ℝ) (S : Finset m) (Z : Matrix m n ℝ) :
    fixedSupportTangentProj Xstar S Z = rowRestrict S (Matrix.lowRankTangentProj Xstar Z) := rfl

theorem fixedSupportTangentProj_mem {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {Xstar : Matrix m n ℝ} {S : Finset m}
    (hS : Xstar.nonzeroRowFinset ⊆ S) (Z : Matrix m n ℝ) :
    fixedSupportTangentProj Xstar S Z ∈ fixedSupportTangentSubspace Xstar S := by
  rw [mem_fixedSupportTangentSubspace_iff, fixedSupportTangentProj_apply,
    Matrix.mem_lowRankTangentSubspace_iff]
  refine ⟨?_, fun i hi ↦ ?_⟩
  · rw [rowRestrict_lowRankTangentProj_comm hS, Matrix.lowRankTangentProj_idem]
  · rw [Matrix.mem_nonzeroRowFinset_iff] at hi
    obtain ⟨j, hij⟩ := hi
    by_contra hiS
    rw [rowRestrict_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hiS] at hij
    exact hij rfl

theorem fixedSupportTangentProj_inner_sub_eq_zero {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {Xstar : Matrix m n ℝ} {S : Finset m}
    (_hS : Xstar.nonzeroRowFinset ⊆ S) (Z W : Matrix m n ℝ)
    (hW : W ∈ fixedSupportTangentSubspace Xstar S) :
    ⟪Z - fixedSupportTangentProj Xstar S Z, W⟫_ℝ = 0 := by
  rw [mem_fixedSupportTangentSubspace_iff, Matrix.mem_lowRankTangentSubspace_iff] at hW
  have h1 : ⟪fixedSupportTangentProj Xstar S Z, W⟫_ℝ = ⟪Z, W⟫_ℝ := by
    rw [fixedSupportTangentProj_apply, inner_rowRestrict_left,
      rowRestrict_eq_self_of_subset hW.2]
    have hsym := Matrix.frobenius_inner_lowRankTangentProj_left Xstar Z W
    rw [hsym, hW.1]
  rw [← inner_frobeniusEquiv, map_sub, inner_sub_left, inner_frobeniusEquiv, inner_frobeniusEquiv,
    h1, sub_self]

theorem self_mem_fixedSupportTangentSubspace {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (Xstar : Matrix m n ℝ) {S : Finset m}
    (hS : Xstar.nonzeroRowFinset ⊆ S) : Xstar ∈ fixedSupportTangentSubspace Xstar S :=
  ⟨Matrix.self_mem_lowRankTangentSubspace Xstar, hS⟩

theorem fixedSupportTangentProj_self {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (Xstar : Matrix m n ℝ) {S : Finset m}
    (hS : Xstar.nonzeroRowFinset ⊆ S) : fixedSupportTangentProj Xstar S Xstar = Xstar := by
  rw [fixedSupportTangentProj_apply, Matrix.lowRankTangentProj_self,
    rowRestrict_eq_self_of_subset hS]

theorem norm_fixedSupportTangentProj_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (Xstar : Matrix m n ℝ) (S : Finset m) (Z : Matrix m n ℝ) :
    ‖fixedSupportTangentProj Xstar S Z‖ ≤ ‖Z‖ := by
  rw [fixedSupportTangentProj_apply]
  refine (norm_rowRestrict_le S _).trans ?_
  have h := Matrix.matrixFrobNorm_lowRankTangentProj_le Xstar Z
  rwa [Matrix.matrixFrobNorm_eq_frobenius_norm, Matrix.matrixFrobNorm_eq_frobenius_norm] at h

/-- First-order normal optimality of a rank-`≤ k` metric projection `Xhat` of `Y` when
`Xhat.rank = k`: `Y - Xhat` is Frobenius-orthogonal to `T_{Xhat} M_k`. -/
private lemma inner_sub_lowRankTangentProj_eq_zero_of_mem_metricProjSet {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {k : ℕ} {Y Xhat : Matrix m n ℝ}
    (hXhat : Xhat ∈ NormedSpace.metricProjSet (lowRankSet k m n) Y) (hRk : Xhat.rank = k)
    (H : Matrix m n ℝ) : ⟪Y - Xhat, Matrix.lowRankTangentProj Xhat H⟫_ℝ = 0 := by
  have hopt := ((NormedSpace.mem_metricProjSet_iff_forall_dist_le
    (lowRankSet_nonempty k m n)).mp hXhat).2
  have hline : ∀ Z : Matrix m n ℝ, (∀ t : ℝ, (Xhat + t • Z).rank ≤ k) →
      ⟪Y - Xhat, Z⟫_ℝ = 0 := fun Z hZ ↦ by
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * ‖Z‖ ^ 2 - 2 * t * ⟪Y - Xhat, Z⟫_ℝ := fun t ↦ by
      have hdist := pow_le_pow_left₀ (norm_nonneg _)
        (by simpa [dist_eq_norm] using hopt (Xhat + t • Z) (hZ t)) 2
      have hsp : Y - (Xhat + t • Z) = (Y - Xhat) - t • Z := by abel
      rw [hsp, ← (frobeniusEquiv m n).norm_map (Y - Xhat - t • Z),
        ← (frobeniusEquiv m n).norm_map (Y - Xhat)] at hdist
      have hsub_eq : frobeniusEquiv m n (Y - Xhat - t • Z) =
          frobeniusEquiv m n (Y - Xhat) - t • frobeniusEquiv m n Z := by
        rw [map_sub, map_smul]
      rw [hsub_eq, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        (frobeniusEquiv m n).norm_map, (frobeniusEquiv m n).norm_map,
        inner_smul_right, inner_frobeniusEquiv] at hdist
      linarith
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · let t := ⟪Y - Xhat, Z⟫_ℝ / (‖Z‖ ^ 2 + 1)
      have ht : t < 0 := div_neg_of_neg_of_pos hneg (by positivity)
      have hq := hquad t
      have hZ0 : t ^ 2 * ‖Z‖ ^ 2 - 2 * t * ⟪Y - Xhat, Z⟫_ℝ < 0 := by
        have h1 : t ^ 2 * ‖Z‖ ^ 2 ≤ t ^ 2 * (‖Z‖ ^ 2 + 1) := by nlinarith [sq_nonneg t]
        have h2 : t ^ 2 * (‖Z‖ ^ 2 + 1) = t * ⟪Y - Xhat, Z⟫_ℝ := by
          dsimp only [t]; field_simp
        have h3 : t * ⟪Y - Xhat, Z⟫_ℝ > 0 := mul_pos_of_neg_of_neg ht hneg
        linarith
      linarith
    · let t := ⟪Y - Xhat, Z⟫_ℝ / (‖Z‖ ^ 2 + 1)
      have ht : 0 < t := div_pos hpos (by positivity)
      have hq := hquad t
      have hZ0 : t ^ 2 * ‖Z‖ ^ 2 - 2 * t * ⟪Y - Xhat, Z⟫_ℝ < 0 := by
        have h1 : t ^ 2 * ‖Z‖ ^ 2 ≤ t ^ 2 * (‖Z‖ ^ 2 + 1) := by nlinarith [sq_nonneg t]
        have h2 : t ^ 2 * (‖Z‖ ^ 2 + 1) = t * ⟪Y - Xhat, Z⟫_ℝ := by
          dsimp only [t]; field_simp
        have h3 : t * ⟪Y - Xhat, Z⟫_ℝ > 0 := mul_pos ht hpos
        linarith
      linarith
  have hcol_rk : (Matrix.colProj Xhat).rank ≤ k :=
    hRk ▸ (Matrix.rank_colProj (𝕜 := ℝ) (L := Xhat)).le
  have hrow_rk : (Matrix.rowProj Xhat).rank ≤ k :=
    hRk ▸ (Matrix.rank_rowProj (𝕜 := ℝ) (L := Xhat)).le
  have hZ1 : ∀ t : ℝ, (Xhat + t • (Matrix.colProj Xhat * H)).rank ≤ k := fun t ↦ by
    have heq : Xhat + t • (Matrix.colProj Xhat * H) = Matrix.colProj Xhat * (Xhat + t • H) := by
      rw [Matrix.mul_add, Matrix.colProj_mul_self_matrix, Matrix.mul_smul]
    rw [heq]
    exact (Matrix.rank_mul_le_left _ _).trans hcol_rk
  have hZ2 : ∀ t : ℝ, (Xhat + t • ((1 - Matrix.colProj Xhat) * H * Matrix.rowProj Xhat)).rank ≤
      k := fun t ↦ by
    have heq : Xhat + t • ((1 - Matrix.colProj Xhat) * H * Matrix.rowProj Xhat) =
        (Xhat + t • ((1 - Matrix.colProj Xhat) * H)) * Matrix.rowProj Xhat := by
      rw [Matrix.add_mul, Matrix.mul_rowProj_self_matrix, Matrix.smul_mul]
    rw [heq]
    exact (Matrix.rank_mul_le_right _ _).trans hrow_rk
  rw [Matrix.lowRankTangentProj_eq_add_one_sub_colProj, ← inner_frobeniusEquiv, map_add,
    inner_add_right, inner_frobeniusEquiv, inner_frobeniusEquiv, hline _ hZ1, hline _ hZ2,
    add_zero]

/-- For matrices of identical rank `k ≥ 1`, `‖colProj Xhat - colProj Xstar‖_2` and
`‖rowProj Xhat - rowProj Xstar‖_2` are bounded by `2 * ‖Xhat - Xstar‖_2 / σ_k(Xstar)`. -/
private lemma spectralNorm_proj_sub_le_two_mul_div {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {k : ℕ} (hk : 1 ≤ k) {Xstar Xhat : Matrix m n ℝ}
    (hXstar : Xstar.rank = k) (hXhat : Xhat.rank = k) :
    Matrix.spectralNorm (Matrix.colProj Xstar - Matrix.colProj Xhat) ≤
      2 * Matrix.spectralNorm (Xhat - Xstar) / Xstar.minPosSingularValue ∧
    Matrix.spectralNorm (Matrix.rowProj Xstar - Matrix.rowProj Xhat) ≤
      2 * Matrix.spectralNorm (Xhat - Xstar) / Xstar.minPosSingularValue := by
  have hcol : Matrix.spectralNorm (Matrix.colProj Xstar - Matrix.colProj Xhat) ≤
      2 * Matrix.spectralNorm (Xhat - Xstar) / Xstar.minPosSingularValue := by
    obtain ⟨U, hU⟩ := Matrix.exists_isTopLeftSingularBasis Xstar
      (by simpa [hXstar] using (Matrix.rank_le_card_height Xstar))
    obtain ⟨Uhat, hUhat⟩ := Matrix.exists_isTopLeftSingularBasis Xhat
      (by simpa [hXhat] using (Matrix.rank_le_card_height Xhat))
    have hPU : U * Uᵀ = Matrix.colProj Xstar := by
      apply Matrix.toEuclideanLin.injective; apply LinearMap.ext; intro y
      have h1 : (LinearMap.toContinuousLinearMap (U * Uᵀ).toEuclideanLin) y =
          (LinearMap.range U.toEuclideanLin).starProjection y := by
        rw [hU.1.toEuclideanLin_mul_transpose_eq_starProjection]
      have h2 : (LinearMap.toContinuousLinearMap (Matrix.colProj Xstar).toEuclideanLin) y =
          (LinearMap.range Xstar.toEuclideanLin).starProjection y := by
        rw [Matrix.toEuclideanLin_colProj]
        rfl
      have hr : LinearMap.range U.toEuclideanLin = LinearMap.range Xstar.toEuclideanLin := by
        have hUA := (Matrix.isTopLeftSingularBasis_iff_of_rank_eq hXstar U).mp hU
        refine (Submodule.eq_of_le_of_finrank_eq
          (by rintro _ ⟨v, rfl⟩; exact ⟨(Uᵀ * Xstar).toEuclideanLin v, by
                have hmul : U.toEuclideanLin ((Uᵀ * Xstar).toEuclideanLin v) =
                    (U * (Uᵀ * Xstar)).toEuclideanLin v := by
                  ext i; exact congrFun (Matrix.mulVec_mulVec v.ofLp U (Uᵀ * Xstar)) i
                rw [hmul, ← Matrix.mul_assoc, hUA.2]⟩)
          (by rw [← Matrix.rank_eq_finrank_range_toEuclideanLin,
                ← Matrix.rank_eq_finrank_range_toEuclideanLin, hXstar, hU.1.rank_eq_card,
                Fintype.card_fin])).symm
      rw [← LinearMap.coe_toContinuousLinearMap' (U * Uᵀ).toEuclideanLin,
        ← LinearMap.coe_toContinuousLinearMap' (Matrix.colProj Xstar).toEuclideanLin, h1, h2]
      simp [hr]
    have hPUhat : Uhat * Uhatᵀ = Matrix.colProj Xhat := by
      apply Matrix.toEuclideanLin.injective; apply LinearMap.ext; intro y
      have h1 : (LinearMap.toContinuousLinearMap (Uhat * Uhatᵀ).toEuclideanLin) y =
          (LinearMap.range Uhat.toEuclideanLin).starProjection y := by
        rw [hUhat.1.toEuclideanLin_mul_transpose_eq_starProjection]
      have h2 : (LinearMap.toContinuousLinearMap (Matrix.colProj Xhat).toEuclideanLin) y =
          (LinearMap.range Xhat.toEuclideanLin).starProjection y := by
        rw [Matrix.toEuclideanLin_colProj]
        rfl
      have hr : LinearMap.range Uhat.toEuclideanLin = LinearMap.range Xhat.toEuclideanLin := by
        have hUA := (Matrix.isTopLeftSingularBasis_iff_of_rank_eq hXhat Uhat).mp hUhat
        refine (Submodule.eq_of_le_of_finrank_eq
          (by rintro _ ⟨v, rfl⟩; exact ⟨(Uhatᵀ * Xhat).toEuclideanLin v, by
                have hmul : Uhat.toEuclideanLin ((Uhatᵀ * Xhat).toEuclideanLin v) =
                    (Uhat * (Uhatᵀ * Xhat)).toEuclideanLin v := by
                  ext i; exact congrFun (Matrix.mulVec_mulVec v.ofLp Uhat (Uhatᵀ * Xhat)) i
                rw [hmul, ← Matrix.mul_assoc, hUA.2]⟩)
          (by rw [← Matrix.rank_eq_finrank_range_toEuclideanLin,
                ← Matrix.rank_eq_finrank_range_toEuclideanLin, hXhat, hUhat.1.rank_eq_card,
                Fintype.card_fin])).symm
      rw [← LinearMap.coe_toContinuousLinearMap' (Uhat * Uhatᵀ).toEuclideanLin,
        ← LinearMap.coe_toContinuousLinearMap' (Matrix.colProj Xhat).toEuclideanLin, h1, h2]
      simp [hr]
    rw [← hPU, ← hPUhat]
    have hw := Matrix.spectralNorm_proj_sub_le_two_mul_div hk hXstar hU hUhat
    change Matrix.spectralNorm (U * Uᵀ - Uhat * Uhatᵀ) ≤
      2 * Matrix.spectralNorm (Xhat - Xstar) / Xstar.singularValue (k - 1) at hw
    have hsig : Xstar.singularValue (k - 1) = Xstar.minPosSingularValue := by
      rw [Matrix.minPosSingularValue_def, ← Matrix.singularValue_def, hXstar]
    rwa [hsig] at hw
  have hrow : Matrix.spectralNorm (Matrix.rowProj Xstar - Matrix.rowProj Xhat) ≤
      2 * Matrix.spectralNorm (Xhat - Xstar) / Xstar.minPosSingularValue := by
    have hXstarT : Xstarᵀ.rank = k := by simpa using hXstar
    have hXhatT : Xhatᵀ.rank = k := by simpa using hXhat
    obtain ⟨U, hU⟩ := Matrix.exists_isTopLeftSingularBasis Xstarᵀ
      (by simpa [hXstarT] using (Matrix.rank_le_card_height Xstarᵀ))
    obtain ⟨Uhat, hUhat⟩ := Matrix.exists_isTopLeftSingularBasis Xhatᵀ
      (by simpa [hXhatT] using (Matrix.rank_le_card_height Xhatᵀ))
    have hPU : U * Uᵀ = Matrix.rowProj Xstar := by
      have hc : Matrix.colProj Xstarᵀ = Matrix.rowProj Xstar := by
        simp [Matrix.rowProj_def]
      rw [← hc]
      apply Matrix.toEuclideanLin.injective; apply LinearMap.ext; intro y
      have h1 := hU.1.toEuclideanLin_mul_transpose_eq_starProjection
      have h2 : (LinearMap.toContinuousLinearMap (Matrix.colProj Xstarᵀ).toEuclideanLin) y =
          (LinearMap.range Xstarᵀ.toEuclideanLin).starProjection y := by
        rw [Matrix.toEuclideanLin_colProj]
        rfl
      have hr : LinearMap.range U.toEuclideanLin = LinearMap.range Xstarᵀ.toEuclideanLin := by
        have hUA := (Matrix.isTopLeftSingularBasis_iff_of_rank_eq hXstarT U).mp hU
        refine (Submodule.eq_of_le_of_finrank_eq
          (by rintro _ ⟨v, rfl⟩; exact ⟨(Uᵀ * Xstarᵀ).toEuclideanLin v, by
                have hmul : U.toEuclideanLin ((Uᵀ * Xstarᵀ).toEuclideanLin v) =
                    (U * (Uᵀ * Xstarᵀ)).toEuclideanLin v := by
                  ext i; exact congrFun (Matrix.mulVec_mulVec v.ofLp U (Uᵀ * Xstarᵀ)) i
                rw [hmul, ← Matrix.mul_assoc, hUA.2]⟩)
          (by rw [← Matrix.rank_eq_finrank_range_toEuclideanLin,
                ← Matrix.rank_eq_finrank_range_toEuclideanLin, hXstarT, hU.1.rank_eq_card,
                Fintype.card_fin])).symm
      change (LinearMap.toContinuousLinearMap (U * Uᵀ).toEuclideanLin) y =
        (LinearMap.toContinuousLinearMap (Matrix.colProj Xstarᵀ).toEuclideanLin) y
      rw [h1, h2]
      simp [hr]
    have hPUhat : Uhat * Uhatᵀ = Matrix.rowProj Xhat := by
      have hc : Matrix.colProj Xhatᵀ = Matrix.rowProj Xhat := by
        simp [Matrix.rowProj_def]
      rw [← hc]
      apply Matrix.toEuclideanLin.injective; apply LinearMap.ext; intro y
      have h1 := hUhat.1.toEuclideanLin_mul_transpose_eq_starProjection
      have h2 : (LinearMap.toContinuousLinearMap (Matrix.colProj Xhatᵀ).toEuclideanLin) y =
          (LinearMap.range Xhatᵀ.toEuclideanLin).starProjection y := by
        rw [Matrix.toEuclideanLin_colProj]
        rfl
      have hr : LinearMap.range Uhat.toEuclideanLin = LinearMap.range Xhatᵀ.toEuclideanLin := by
        have hUA := (Matrix.isTopLeftSingularBasis_iff_of_rank_eq hXhatT Uhat).mp hUhat
        refine (Submodule.eq_of_le_of_finrank_eq
          (by rintro _ ⟨v, rfl⟩; exact ⟨(Uhatᵀ * Xhatᵀ).toEuclideanLin v, by
                have hmul : Uhat.toEuclideanLin ((Uhatᵀ * Xhatᵀ).toEuclideanLin v) =
                    (Uhat * (Uhatᵀ * Xhatᵀ)).toEuclideanLin v := by
                  ext i; exact congrFun (Matrix.mulVec_mulVec v.ofLp Uhat (Uhatᵀ * Xhatᵀ)) i
                rw [hmul, ← Matrix.mul_assoc, hUA.2]⟩)
          (by rw [← Matrix.rank_eq_finrank_range_toEuclideanLin,
                ← Matrix.rank_eq_finrank_range_toEuclideanLin, hXhatT, hUhat.1.rank_eq_card,
                Fintype.card_fin])).symm
      change (LinearMap.toContinuousLinearMap (Uhat * Uhatᵀ).toEuclideanLin) y =
        (LinearMap.toContinuousLinearMap (Matrix.colProj Xhatᵀ).toEuclideanLin) y
      rw [h1, h2]
      simp [hr]
    rw [← hPU, ← hPUhat]
    have hw := Matrix.spectralNorm_proj_sub_le_two_mul_div hk hXstarT hU hUhat
    change Matrix.spectralNorm (U * Uᵀ - Uhat * Uhatᵀ) ≤
      2 * Matrix.spectralNorm (Xhatᵀ - Xstarᵀ) / Xstarᵀ.singularValue (k - 1) at hw
    rw [← Matrix.transpose_sub, Matrix.spectralNorm_transpose] at hw
    have hsig : Xstarᵀ.singularValue (k - 1) = Xstar.minPosSingularValue := by
      rw [Matrix.singularValue_transpose, Matrix.minPosSingularValue_def,
        ← Matrix.singularValue_def, hXstar]
    rwa [hsig] at hw
  exact ⟨hcol, hrow⟩

/-- Perturbation bound on the tangent-space projectors `‖P_{T_{Xhat} M_k} - P_{T_{X^*} M_k}‖`:
when `X^*.rank = Xhat.rank = k ≥ 1`,
`‖P_{T_{Xhat} M_k}(Z) - P_{T_{X^*} M_k}(Z)‖_F ≤ (8 / σ_k(X^*)) * ‖Xhat - X^*‖_F * ‖Z‖_F`. -/
theorem norm_lowRankTangentProj_sub_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {k : ℕ} (hk : 1 ≤ k) {Xstar Xhat : Matrix m n ℝ}
    (hXstar : Xstar.rank = k) (hXhat : Xhat.rank = k) (Z : Matrix m n ℝ) :
    ‖Matrix.lowRankTangentProj Xhat Z - Matrix.lowRankTangentProj Xstar Z‖ ≤
      (4 / Xstar.minPosSingularValue) * ‖Xhat - Xstar‖ * ‖Z‖ := by
  have hσ_pos : 0 < Xstar.minPosSingularValue :=
    Matrix.minPosSingularValue_pos_iff_rank_pos.mpr (by omega)
  obtain ⟨hcol, hrow⟩ := spectralNorm_proj_sub_le_two_mul_div hk hXstar hXhat
  have hdiff : Matrix.lowRankTangentProj Xhat Z - Matrix.lowRankTangentProj Xstar Z =
      (Matrix.colProj Xhat - Matrix.colProj Xstar) * Z * (1 - Matrix.rowProj Xstar) +
        (1 - Matrix.colProj Xhat) * Z * (Matrix.rowProj Xhat - Matrix.rowProj Xstar) := by
    rw [Matrix.lowRankTangentProj_eq_sub_compl, Matrix.lowRankTangentProj_eq_sub_compl]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    abel
  have hc1 : Matrix.spectralNorm (Matrix.colProj Xhat - Matrix.colProj Xstar) ≤
      2 * ‖Xhat - Xstar‖ / Xstar.minPosSingularValue := by
    rw [Matrix.spectralNorm_sub_rev]
    refine hcol.trans (div_le_div_of_nonneg_right ?_ hσ_pos.le)
    exact mul_le_mul_of_nonneg_left (Matrix.spectralNorm_le_frobenius_norm _) zero_le_two
  have hr1 : Matrix.spectralNorm (Matrix.rowProj Xhat - Matrix.rowProj Xstar) ≤
      2 * ‖Xhat - Xstar‖ / Xstar.minPosSingularValue := by
    rw [Matrix.spectralNorm_sub_rev]
    refine hrow.trans (div_le_div_of_nonneg_right ?_ hσ_pos.le)
    exact mul_le_mul_of_nonneg_left (Matrix.spectralNorm_le_frobenius_norm _) zero_le_two
  have hc_one : Matrix.spectralNorm (1 - Matrix.colProj Xhat) ≤ 1 := by
    rw [Matrix.spectralNorm_eq_l2OpNorm]
    exact Matrix.norm_one_sub_colProj_le_one Xhat
  have hr_one : Matrix.spectralNorm (1 - Matrix.rowProj Xstar) ≤ 1 := by
    rw [Matrix.spectralNorm_eq_l2OpNorm]
    exact Matrix.norm_one_sub_rowProj_le_one Xstar
  have hmul_left_mn (L : Matrix m m ℝ) (R : Matrix m n ℝ) :
      ‖L * R‖ ≤ Matrix.spectralNorm L * ‖R‖ := by
    rw [← Matrix.matrixFrobNorm_eq_frobenius_norm, ← Matrix.matrixFrobNorm_eq_frobenius_norm,
      Matrix.spectralNorm_eq_l2OpNorm]
    exact Matrix.matrixFrobNorm_mul_le_l2_opNorm_mul L R
  have hmul_right_mn (L : Matrix m n ℝ) (R : Matrix n n ℝ) :
      ‖L * R‖ ≤ ‖L‖ * Matrix.spectralNorm R := by
    rw [← Matrix.matrixFrobNorm_eq_frobenius_norm, ← Matrix.matrixFrobNorm_eq_frobenius_norm,
      Matrix.spectralNorm_eq_l2OpNorm]
    exact Matrix.matrixFrobNorm_mul_le_mul_l2_opNorm L R
  have ht1 : ‖(Matrix.colProj Xhat - Matrix.colProj Xstar) * Z * (1 - Matrix.rowProj Xstar)‖ ≤
      (2 * ‖Xhat - Xstar‖ / Xstar.minPosSingularValue) * ‖Z‖ := by
    have h1 := hmul_right_mn ((Matrix.colProj Xhat - Matrix.colProj Xstar) * Z)
      ((1 : Matrix n n ℝ) - Matrix.rowProj Xstar)
    have h2 := hmul_left_mn (Matrix.colProj Xhat - Matrix.colProj Xstar) Z
    have h3 : ‖(Matrix.colProj Xhat - Matrix.colProj Xstar) * Z‖ *
          Matrix.spectralNorm ((1 : Matrix n n ℝ) - Matrix.rowProj Xstar) ≤
        (Matrix.spectralNorm (Matrix.colProj Xhat - Matrix.colProj Xstar) * ‖Z‖) * 1 :=
      mul_le_mul h2 hr_one (Matrix.spectralNorm_nonneg _)
        (mul_nonneg (Matrix.spectralNorm_nonneg _) (norm_nonneg _))
    have h4 : (Matrix.spectralNorm (Matrix.colProj Xhat - Matrix.colProj Xstar) * ‖Z‖) * 1 ≤
        (2 * ‖Xhat - Xstar‖ / Xstar.minPosSingularValue) * ‖Z‖ := by
      rw [mul_one]
      exact mul_le_mul_of_nonneg_right hc1 (norm_nonneg _)
    exact h1.trans (h3.trans h4)
  have ht2 : ‖(1 - Matrix.colProj Xhat) * Z * (Matrix.rowProj Xhat - Matrix.rowProj Xstar)‖ ≤
      (2 * ‖Xhat - Xstar‖ / Xstar.minPosSingularValue) * ‖Z‖ := by
    have h1 := hmul_right_mn (((1 : Matrix m m ℝ) - Matrix.colProj Xhat) * Z)
      (Matrix.rowProj Xhat - Matrix.rowProj Xstar)
    have h2 := hmul_left_mn ((1 : Matrix m m ℝ) - Matrix.colProj Xhat) Z
    have h3 : ‖((1 : Matrix m m ℝ) - Matrix.colProj Xhat) * Z‖ *
          Matrix.spectralNorm (Matrix.rowProj Xhat - Matrix.rowProj Xstar) ≤
        (Matrix.spectralNorm ((1 : Matrix m m ℝ) - Matrix.colProj Xhat) * ‖Z‖) *
          (2 * ‖Xhat - Xstar‖ / Xstar.minPosSingularValue) :=
      mul_le_mul h2 hr1 (Matrix.spectralNorm_nonneg _)
        (mul_nonneg (Matrix.spectralNorm_nonneg _) (norm_nonneg _))
    have h4 : (Matrix.spectralNorm ((1 : Matrix m m ℝ) - Matrix.colProj Xhat) * ‖Z‖) *
          (2 * ‖Xhat - Xstar‖ / Xstar.minPosSingularValue) ≤
        (1 * ‖Z‖) * (2 * ‖Xhat - Xstar‖ / Xstar.minPosSingularValue) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc_one (norm_nonneg _)) (by positivity)
    exact (h1.trans (h3.trans h4)).trans_eq (by ring)
  rw [hdiff]
  refine (norm_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq ?_)
  ring

/-- **Quadratic first-order linearization of best rank-`k` projection** (`P_{M_k}(Y)` around `X^*`):
if `X^*` has exact rank `k ≥ 1`, `X_hat ∈ argmin_{Z ∈ M_k} ‖Y - Z‖_F`, and
`‖Y - X^*‖_F < σ_k(X^*) / 4`, then
`‖X_hat - (X^* + P_{T_{X^*} M_k}(Y - X^*))‖_F ≤ (20 / σ_k(X^*)) * ‖Y - X^*‖_F ^ 2`. -/
theorem norm_sub_lowRankProj_sub_lowRankTangentProj_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {k : ℕ} (hk : 1 ≤ k) {Xstar Y Xhat : Matrix m n ℝ}
    (hXstar : Xstar.rank = k)
    (hXhat : Xhat ∈ NormedSpace.metricProjSet (lowRankSet k m n) Y)
    (hball : ‖Y - Xstar‖ < Xstar.minPosSingularValue / 4) :
    ‖Xhat - (Xstar + Matrix.lowRankTangentProj Xstar (Y - Xstar))‖ ≤
      (20 / Xstar.minPosSingularValue) * ‖Y - Xstar‖ ^ 2 := by
  have hσ_pos : 0 < Xstar.minPosSingularValue :=
    Matrix.minPosSingularValue_pos_iff_rank_pos.mpr (by omega)
  have hFrob (A : Matrix m n ℝ) : Matrix.matrixFrobNorm A = ‖A‖ :=
    Matrix.matrixFrobNorm_eq_frobenius_norm A
  have hopt_le : ‖Y - Xhat‖ ≤ ‖Y - Xstar‖ := by
    simpa [dist_eq_norm] using ((NormedSpace.mem_metricProjSet_iff_forall_dist_le
      (lowRankSet_nonempty k m n)).mp hXhat).2 Xstar (le_of_eq hXstar)
  have hXhat_sub_Xstar : ‖Xhat - Xstar‖ ≤ 2 * ‖Y - Xstar‖ := by
    calc ‖Xhat - Xstar‖ = ‖(Y - Xstar) - (Y - Xhat)‖ := by rw [show (Y - Xstar) - (Y - Xhat) =
            Xhat - Xstar by abel]
      _ ≤ ‖Y - Xstar‖ + ‖Y - Xhat‖ := norm_sub_le _ _
      _ ≤ 2 * ‖Y - Xstar‖ := by linarith
  have hXhat_op : open scoped Matrix.Norms.L2Operator in
      ‖Xhat - Xstar‖ < Xstar.minPosSingularValue := by
    have hspec : Matrix.spectralNorm (Xhat - Xstar) ≤ ‖Xhat - Xstar‖ :=
      Matrix.spectralNorm_le_frobenius_norm (Xhat - Xstar)
    rw [Matrix.spectralNorm_eq_l2OpNorm] at hspec
    linarith [hXhat_sub_Xstar, hball]
  have hXhat_rank : Xhat.rank = k :=
    Matrix.rank_eq_of_rank_le_of_norm_sub_lt_minPosSingularValue hXstar hk hXhat.1 hXhat_op
  have hXhat_sig_ge : Xstar.minPosSingularValue / 2 ≤ Xhat.minPosSingularValue := by
    have hw := (abs_sub_le_iff.mp (Matrix.abs_singularValue_sub_le Xstar Xhat (k - 1))).1
    have hs1 : Xstar.singularValue (k - 1) = Xstar.minPosSingularValue := by
      rw [Matrix.minPosSingularValue_def, ← Matrix.singularValue_def, hXstar]
    have hs2 : Xhat.singularValue (k - 1) = Xhat.minPosSingularValue := by
      rw [Matrix.minPosSingularValue_def, ← Matrix.singularValue_def, hXhat_rank]
    have hl2 : Matrix.spectralNorm (Xstar - Xhat) ≤ ‖Xhat - Xstar‖ := by
      rw [Matrix.spectralNorm_sub_rev]
      exact Matrix.spectralNorm_le_frobenius_norm (Xhat - Xstar)
    rw [hs1, hs2] at hw
    linarith [hXhat_sub_Xstar, hball]
  have hcurv_norm : ‖Xhat - (Xstar + Matrix.lowRankTangentProj Xstar (Xhat - Xstar))‖ ≤
      8 * ‖Y - Xstar‖ ^ 2 / Xstar.minPosSingularValue := by
    have hid : Xhat - (Xstar + Matrix.lowRankTangentProj Xstar (Xhat - Xstar)) =
        Xhat - Matrix.lowRankTangentProj Xstar Xhat := by
      rw [Matrix.lowRankTangentProj_sub, Matrix.lowRankTangentProj_self]
      abel
    rw [hid, ← hFrob]
    have hcurv0 := Matrix.matrixFrobNorm_sub_lowRankTangentProj_le_sq_div_minPosSingularValue
      Xstar (by omega : 0 < Xhat.rank) (X := Xhat)
    refine hcurv0.trans ?_
    rw [hFrob, norm_sub_rev Xstar Xhat]
    have hsq : ‖Xhat - Xstar‖ ^ 2 ≤ (2 * ‖Y - Xstar‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hXhat_sub_Xstar 2
    have hsq' : ‖Xhat - Xstar‖ ^ 2 ≤ 4 * ‖Y - Xstar‖ ^ 2 := hsq.trans_eq (by ring)
    have h1 : ‖Xhat - Xstar‖ ^ 2 / Xhat.minPosSingularValue ≤
        4 * ‖Y - Xstar‖ ^ 2 / Xhat.minPosSingularValue :=
      div_le_div_of_nonneg_right hsq' (Matrix.minPosSingularValue_nonneg Xhat)
    have h2 : 4 * ‖Y - Xstar‖ ^ 2 / Xhat.minPosSingularValue ≤
        4 * ‖Y - Xstar‖ ^ 2 / (Xstar.minPosSingularValue / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hXhat_sig_ge
    exact h1.trans (h2.trans_eq (by ring))
  let W : Matrix m n ℝ := Matrix.lowRankTangentProj Xstar (Y - Xhat)
  have hW_norm : ‖W‖ ≤ (8 / Xstar.minPosSingularValue) * ‖Y - Xstar‖ ^ 2 := by
    have hW_sq : ‖W‖ ^ 2 = ⟪Y - Xhat, W⟫_ℝ := by
      have hsym := Matrix.frobenius_inner_lowRankTangentProj_left Xstar (Y - Xhat) W
      have hidem : Matrix.lowRankTangentProj Xstar W = W :=
        Matrix.lowRankTangentProj_idem Xstar (Y - Xhat)
      rw [← (frobeniusEquiv m n).norm_map W, ← real_inner_self_eq_norm_sq, inner_frobeniusEquiv]
      have hW_eq : ⟪W, W⟫_ℝ = ⟪W, Matrix.lowRankTangentProj Xstar W⟫_ℝ := by rw [hidem]
      rw [hW_eq]
      change ⟪Matrix.lowRankTangentProj Xstar (Y - Xhat),
          Matrix.lowRankTangentProj Xstar W⟫_ℝ = ⟪Y - Xhat, W⟫_ℝ
      rw [hidem, hsym, hidem]
    have horth := inner_sub_lowRankTangentProj_eq_zero_of_mem_metricProjSet hXhat hXhat_rank W
    have hW_inner : ‖W‖ ^ 2 =
        ⟪Y - Xhat, Matrix.lowRankTangentProj Xstar W - Matrix.lowRankTangentProj Xhat W⟫_ℝ := by
      have hidem : Matrix.lowRankTangentProj Xstar W = W :=
        Matrix.lowRankTangentProj_idem Xstar (Y - Xhat)
      have hsub_inn : ⟪Y - Xhat, Matrix.lowRankTangentProj Xstar W -
            Matrix.lowRankTangentProj Xhat W⟫_ℝ =
          ⟪Y - Xhat, Matrix.lowRankTangentProj Xstar W⟫_ℝ -
            ⟪Y - Xhat, Matrix.lowRankTangentProj Xhat W⟫_ℝ := by
        rw [← inner_frobeniusEquiv (Y - Xhat),
          map_sub (frobeniusEquiv m n) (Matrix.lowRankTangentProj Xstar W)
            (Matrix.lowRankTangentProj Xhat W),
          inner_sub_right, inner_frobeniusEquiv, inner_frobeniusEquiv]
      rw [hW_sq, hsub_inn, horth, sub_zero, hidem]
    have hdiff_le : ‖Matrix.lowRankTangentProj Xstar W - Matrix.lowRankTangentProj Xhat W‖ ≤
        (4 / Xstar.minPosSingularValue) * ‖Xhat - Xstar‖ * ‖W‖ := by
      rw [← norm_neg, neg_sub]
      exact norm_lowRankTangentProj_sub_le hk hXstar hXhat_rank W
    have hcs : ‖W‖ ^ 2 ≤ ‖Y - Xhat‖ *
        ((4 / Xstar.minPosSingularValue) * ‖Xhat - Xstar‖ * ‖W‖) := by
      rw [hW_inner]
      have hcs0 : ⟪frobeniusEquiv m n (Y - Xhat),
          frobeniusEquiv m n (Matrix.lowRankTangentProj Xstar W -
            Matrix.lowRankTangentProj Xhat W)⟫_ℝ ≤
          ‖frobeniusEquiv m n (Y - Xhat)‖ *
            ‖frobeniusEquiv m n (Matrix.lowRankTangentProj Xstar W -
              Matrix.lowRankTangentProj Xhat W)‖ :=
        real_inner_le_norm _ _
      rw [inner_frobeniusEquiv, (frobeniusEquiv m n).norm_map, (frobeniusEquiv m n).norm_map]
        at hcs0
      exact hcs0.trans (mul_le_mul_of_nonneg_left hdiff_le (norm_nonneg _))
    by_cases hW0 : W = 0
    · rw [hW0, norm_zero]
      exact mul_nonneg (div_nonneg (by norm_num) hσ_pos.le) (sq_nonneg _)
    have hW_pos : 0 < ‖W‖ := norm_pos_iff.mpr hW0
    have hW_div : ‖W‖ ≤ ‖Y - Xhat‖ * ((4 / Xstar.minPosSingularValue) * ‖Xhat - Xstar‖) := by
      nlinarith
    have hprod : ‖Y - Xhat‖ * ((4 / Xstar.minPosSingularValue) * ‖Xhat - Xstar‖) ≤
        ‖Y - Xstar‖ * ((4 / Xstar.minPosSingularValue) * (2 * ‖Y - Xstar‖)) := by
      refine mul_le_mul hopt_le
        (mul_le_mul_of_nonneg_left hXhat_sub_Xstar (div_nonneg (by norm_num) hσ_pos.le))
        (mul_nonneg (div_nonneg (by norm_num) hσ_pos.le) (norm_nonneg _)) (norm_nonneg _)
    refine hW_div.trans (hprod.trans_eq ?_)
    ring
  have hsplit : Xhat - (Xstar + Matrix.lowRankTangentProj Xstar (Y - Xstar)) =
      (Xhat - (Xstar + Matrix.lowRankTangentProj Xstar (Xhat - Xstar))) - W := by
    have hsub : Matrix.lowRankTangentProj Xstar (Y - Xstar) -
        Matrix.lowRankTangentProj Xstar (Xhat - Xstar) = W := by
      rw [← Matrix.lowRankTangentProj_sub]
      congr 1; abel
    rw [← hsub]; abel
  rw [hsplit]
  refine (norm_sub_le _ _).trans ?_
  have h16 : 8 * ‖Y - Xstar‖ ^ 2 / Xstar.minPosSingularValue +
      (8 / Xstar.minPosSingularValue) * ‖Y - Xstar‖ ^ 2 =
      (16 / Xstar.minPosSingularValue) * ‖Y - Xstar‖ ^ 2 := by ring
  have h20 : (16 / Xstar.minPosSingularValue) * ‖Y - Xstar‖ ^ 2 ≤
      (20 / Xstar.minPosSingularValue) * ‖Y - Xstar‖ ^ 2 := by
    have hnn : 0 ≤ ‖Y - Xstar‖ ^ 2 / Xstar.minPosSingularValue :=
      div_nonneg (sq_nonneg _) hσ_pos.le
    calc (16 / Xstar.minPosSingularValue) * ‖Y - Xstar‖ ^ 2
        = 16 * (‖Y - Xstar‖ ^ 2 / Xstar.minPosSingularValue) := by ring
      _ ≤ 20 * (‖Y - Xstar‖ ^ 2 / Xstar.minPosSingularValue) := by linarith
      _ = (20 / Xstar.minPosSingularValue) * ‖Y - Xstar‖ ^ 2 := by ring
  linarith [hcurv_norm, hW_norm, h16, h20]

/-- **First-order linearization of `quasiProj k s Y = (T_k ∘ H_s)(Y)` around `X^*`**
(Propositions 2.5 and 3.3): when `X^* ∈ M_{k,s}` has `s` nonzero rows, `rank(X^*) = k ≥ 1`, and
`‖Y - X^*‖_F < min(μ / 2, σ_k(X^*) / 4)`, we have
`‖P_{k,s}(Y) - (X^* + P_{T_{X^*} M_{k,S^*}}(Y - X^*))‖_F ≤ (20 / σ_k(X^*)) * ‖Y - X^*‖_F ^ 2`. -/
theorem norm_sub_quasiProj_sub_fixedSupportTangentProj_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {k s : ℕ} (hk : 1 ≤ k) {Xstar Y : Matrix m n ℝ}
    (_hXstar_mem : Xstar ∈ lowRankRowSparseSet k s m n)
    (hXstar_rk : Xstar.rank = k) (hsupp : rowZeroCount Xstar = s)
    (hball_mu : ‖Y - Xstar‖ < minNonzeroRowNorm Xstar / 2)
    (hball_sig : ‖Y - Xstar‖ < Xstar.minPosSingularValue / 4) :
    ‖quasiProj k s Y -
        (Xstar + fixedSupportTangentProj Xstar Xstar.nonzeroRowFinset (Y - Xstar))‖ ≤
      (20 / Xstar.minPosSingularValue) * ‖Y - Xstar‖ ^ 2 := by
  let Sstar := Xstar.nonzeroRowFinset
  have hD_Y : rowHardThreshold s Y = rowRestrict Sstar Y :=
    rowHardThreshold_eq_rowRestrict_of_norm_sub_lt hsupp hball_mu
  have hP_eq : quasiProj k s Y = Matrix.bestRankApprox k (rowRestrict Sstar Y) := by
    rw [quasiProj_def, hD_Y]
  have hXhat_mem : quasiProj k s Y ∈
      NormedSpace.metricProjSet (lowRankSet k m n) (rowRestrict Sstar Y) := by
    rw [hP_eq]
    exact bestRankApprox_mem_metricProjSet_lowRankSet k (rowRestrict Sstar Y)
  have hDY_sub : rowRestrict Sstar Y - Xstar = rowRestrict Sstar (Y - Xstar) := by
    ext i j; simp only [Matrix.sub_apply, rowRestrict_apply]
    split_ifs with hi
    · rfl
    · have h0 : Xstar i j = 0 := by
        by_contra hne; exact hi ((Xstar.mem_nonzeroRowFinset_iff i).mpr ⟨j, hne⟩)
      simp [h0]
  have hDY_ball : ‖rowRestrict Sstar Y - Xstar‖ < Xstar.minPosSingularValue / 4 := by
    rw [hDY_sub]
    exact (norm_rowRestrict_le Sstar (Y - Xstar)).trans_lt hball_sig
  have hlin := norm_sub_lowRankProj_sub_lowRankTangentProj_le hk hXstar_rk hXhat_mem hDY_ball
  have hcomm : Matrix.lowRankTangentProj Xstar (rowRestrict Sstar Y - Xstar) =
      fixedSupportTangentProj Xstar Sstar (Y - Xstar) := by
    rw [hDY_sub, fixedSupportTangentProj_apply,
      rowRestrict_lowRankTangentProj_comm Finset.Subset.rfl]
  rw [hcomm] at hlin
  refine hlin.trans ?_
  have hσ_pos : 0 < Xstar.minPosSingularValue :=
    Matrix.minPosSingularValue_pos_iff_rank_pos.mpr (by omega)
  have hsq : ‖rowRestrict Sstar Y - Xstar‖ ^ 2 ≤ ‖Y - Xstar‖ ^ 2 := by
    rw [hDY_sub]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_rowRestrict_le Sstar (Y - Xstar)) 2
  exact mul_le_mul_of_nonneg_left hsq (div_nonneg (by norm_num) hσ_pos.le)

end FixedSupportTangentAndLinearization


end Papers.arxiv_2103_02356

end
