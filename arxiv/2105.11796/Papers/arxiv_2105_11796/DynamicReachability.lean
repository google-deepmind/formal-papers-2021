module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward Kim, Stanley Bak, Parasara Sridhar
   Duggirala, "Automatic Dynamic Parallelotope Bundles for Reachability Analysis of Nonlinear
   Systems", arXiv:2105.11796 (v2), https://arxiv.org/abs/2105.11796. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.Spectrum
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Papers.arxiv_2105_11796.StaticReachability

/-!
# Automatic Dynamic Parallelotope Bundle Reachability (Section 4.2, Algorithm 2)

This module formalizes the automatic dynamic parallelotope bundle reachability algorithm
(`Algorithm 2`, `alg:new`) from Section 4.2 (`theory.tex:117-190`, `algorithm_new.tex`) of Kim, Bak,
and Duggirala, *Automatic Dynamic Parallelotope Bundles for Reachability Analysis of Nonlinear
Systems* (`arXiv:2105.11796v2`):

- **Exact linear image of a half-space parallelotope (`linear_image_halfSpaceParallelotope`,
  `theory.tex:133`)**: under an invertible linear map `x ↦ A x`, `{x | c_l ≤ Λ x ≤ c_u}` maps
  onto `{y | c_l ≤ (Λ A⁻¹) y ≤ c_u}`.
- **Support points and bundle maximization (`IsSupportPoint`, `BundleSupportOracle`,
  `compactBundleSupportOracle`, `getSupportPoints`, `propagatePoints`, `algorithm_new.tex:50-59`)**:
  extracting extreme vertices of `Q` along `±P.Λᵢ` and propagating them through `f`.
- **Local linear approximation (`pointsToMatrix`, `approxLinearTrans`,
  `approxLinearTrans_exact_of_vecMul_injective`, `updateLinearTemplate`,
  `theory.tex:164-169`, `algorithm_new.tex:35-38`)**: least-squares regression `A = X' X†` via the
  Moore–Penrose pseudoinverse `Matrix.pinv` and nonsingular template update `Λ ↦ Λ A⁻¹`.
- **Principal component analysis (`sampleMean`, `centeredDataMatrix`, `sampleCovMatrix`,
  `pcaTemplate`, `isUnit_pcaTemplate`, `theory.tex:137-140, 170`, `algorithm_new.tex:39`)**:
  orthonormal eigenvector templates of the centered sample covariance matrix.
- **Multi-block transformation, lifespan `L`, and automatic dynamic reachability
  (`transformBundleBlocks`, `transformBundleBlocks_sound`, `transformBundleBlocks_anti_templates`,
  `DynamicReachState`, `dynamicReachStep`, `dynamicReachability`, `dynamicReachability_sound`,
  `theory.tex:142-190`, `algorithm_new.tex:23-48`)**.
-/

namespace Papers.arxiv_2105_11796

open Matrix

public section

/-! ### Exact Linear Image of a Half-Space Parallelotope (`theory.tex:133`) -/

/-- **Linear image of a half-space parallelotope (`theory.tex:133`)**: for an invertible matrix
`A ∈ ℝⁿˣⁿ`, the image of `{x | c_l ≤ Λ x ≤ c_u}` under `x ↦ A x` equals
`{y | c_l ≤ (Λ A⁻¹) y ≤ c_u}`. -/
theorem linear_image_halfSpaceParallelotope {n : ℕ} (A Λ : Matrix (Fin n) (Fin n) ℝ)
    (hA : IsUnit A) (c_l c_u : Fin n → ℝ) :
    (fun x ↦ A *ᵥ x) '' {x | ∀ i, c_l i ≤ (Λ *ᵥ x) i ∧ (Λ *ᵥ x) i ≤ c_u i} =
      {y | ∀ i, c_l i ≤ ((Λ * A⁻¹) *ᵥ y) i ∧ ((Λ * A⁻¹) *ᵥ y) i ≤ c_u i} := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hmul_inv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet
  have hinv_mul : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdet
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩ i
    have hlin : (Λ * A⁻¹) *ᵥ (A *ᵥ x) = Λ *ᵥ x := by
      rw [mulVec_mulVec, Matrix.mul_assoc, hinv_mul, Matrix.mul_one]
    rw [hlin]
    exact hx i
  · intro hy
    refine ⟨A⁻¹ *ᵥ y, fun i ↦ ?_, ?_⟩
    · rw [mulVec_mulVec]
      exact hy i
    · rw [mulVec_mulVec, hmul_inv, one_mulVec]

/-- **Row-vs-column template orientation witness (`algorithm_new.tex:29, 36, 38` vs
`prelims.tex:43, 71`, `theory.tex:133`)**: if Example 1's template directions `[1, -1]` and `[0, 1]`
were stacked as *columns* (`Λ = !![1, 0; -1, 1]`, representing `{x | 0 ≤ Λᵀ *ᵥ x ≤ 1}`), then
applying Algorithm 2's right-multiplicative update `Λ ↦ Λ * A⁻¹` for the invertible map
`A = !![2, 1; 0, 1]` maps the feasible point `x = ![1, 0]` to `A *ᵥ x = ![2, 0]`, which fails
`0 ≤ ((Λ * A⁻¹)ᵀ *ᵥ (A *ᵥ x)) 1`. This witnesses why `updateLinearTemplate` and
`dynamicReachStep` adopt the row-template convention `c_l ≤ Λ x ≤ c_u`. -/
theorem column_template_mul_inv_counterexample :
    let Λ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; -1, 1]
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 0, 1]
    let x : Fin 2 → ℝ := ![1, 0]
    IsUnit A ∧
      (∀ i : Fin 2, 0 ≤ (Λᵀ *ᵥ x) i ∧ (Λᵀ *ᵥ x) i ≤ 1) ∧
      ((Λ * A⁻¹)ᵀ *ᵥ (A *ᵥ x)) 1 < 0 := by
  intro Λ A x
  have hA : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det]
    norm_num [A, Matrix.det_fin_two]
  have hAinv : A⁻¹ = !![(1 / 2 : ℝ), -(1 / 2); 0, 1] := by
    apply Matrix.inv_eq_left_inv
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A]
  refine ⟨hA, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [Λ, x, Matrix.mulVec, dotProduct]
  · rw [hAinv]
    norm_num [Λ, A, x, Matrix.mulVec, dotProduct]

/-! ### Support Points, `Maximize`, `GetSupportPoints`, and `PropagatePointsOneStep` -/

/-- A point `p ∈ S` is a *support point* of `S ⊆ ℝⁿ` in direction `v ∈ ℝⁿ` if `p` maximizes
the linear functional `x ↦ v · x` over `S` (`theory.tex:123-125, 160`). -/
@[expose] def IsSupportPoint {n : ℕ} (S : Set (Fin n → ℝ)) (v p : Fin n → ℝ) : Prop :=
  p ∈ S ∧ ∀ x ∈ S, dotProduct v x ≤ dotProduct v p

/-- Definitional unfolding of `IsSupportPoint`. -/
theorem isSupportPoint_def {n : ℕ} (S : Set (Fin n → ℝ)) (v p : Fin n → ℝ) :
    IsSupportPoint S v p ↔ p ∈ S ∧ ∀ x ∈ S, dotProduct v x ≤ dotProduct v p :=
  Iff.rfl

/-- Characterization of `IsSupportPoint S v p`. -/
@[simp]
theorem isSupportPoint_iff {n : ℕ} {S : Set (Fin n → ℝ)} {v p : Fin n → ℝ} :
    IsSupportPoint S v p ↔ p ∈ S ∧ ∀ x ∈ S, dotProduct v x ≤ dotProduct v p :=
  Iff.rfl

private lemma isClosed_halfSpaceParallelotope_toSet {n : ℕ} (P : HalfSpaceParallelotope n) :
    IsClosed P.toSet := by
  have heq : P.toSet =
      ⋂ i : Fin n,
        ({x | P.lower i ≤ (P.template *ᵥ x) i} ∩ {x | (P.template *ᵥ x) i ≤ P.upper i}) := by
    ext x
    simp [HalfSpaceParallelotope.mem_toSet_iff]
  rw [heq]
  refine isClosed_iInter fun i ↦ IsClosed.inter ?_ ?_
  · have hcont : Continuous fun x : Fin n → ℝ ↦ (P.template *ᵥ x) i := by
      simp only [mulVec, dotProduct]
      fun_prop
    exact isClosed_le continuous_const hcont
  · have hcont : Continuous fun x : Fin n → ℝ ↦ (P.template *ᵥ x) i := by
      simp only [mulVec, dotProduct]
      fun_prop
    exact isClosed_le hcont continuous_const

private lemma isClosed_parallelotopeBundle_toSet {n : ℕ} (Q : ParallelotopeBundle n) :
    IsClosed Q.toSet := by
  rw [Q.toSet_def]
  exact isClosed_iInter fun P ↦ isClosed_iInter fun _ ↦ isClosed_halfSpaceParallelotope_toSet P

/-- Every parallelotope bundle containing at least one nonsingular constituent parallelotope
represents a compact subset of `ℝⁿ`. -/
theorem ParallelotopeBundle.isCompact_of_exists_isUnit {n : ℕ} {Q : ParallelotopeBundle n}
    (hinv : ∃ P ∈ Q.parallelotopes, IsUnit P.template) :
    IsCompact Q.toSet := by
  obtain ⟨P₀, hP₀_mem, hP₀_unit⟩ := hinv
  have hP₀_comp : IsCompact P₀.toSet := by
    rw [← P₀.toGenParallelotope_toSet_eq hP₀_unit]
    exact P₀.toGenParallelotope.isPolytope.isCompact
  exact hP₀_comp.of_isClosed_subset
    (isClosed_parallelotopeBundle_toSet Q) (Q.toSet_subset_of_mem hP₀_mem)

private lemma continuous_dotProduct_left {n : ℕ} (v : Fin n → ℝ) :
    Continuous fun x : Fin n → ℝ ↦ dotProduct v x := by
  unfold dotProduct
  fun_prop

/-- Every nonempty compact parallelotope bundle admits a support point in every direction `v`. -/
theorem ParallelotopeBundle.exists_isSupportPoint_of_isCompact {n : ℕ}
    {Q : ParallelotopeBundle n} (hQ : Q.toSet.Nonempty) (hcomp : IsCompact Q.toSet)
    (v : Fin n → ℝ) :
    ∃ p, IsSupportPoint Q.toSet v p := by
  obtain ⟨p, hp_mem, hp_max⟩ :=
    hcomp.exists_isMaxOn hQ (continuous_dotProduct_left v).continuousOn
  exact ⟨p, hp_mem, fun x hx ↦ hp_max hx⟩

/-- Linear-programming directional maximization oracle `Maximize(Q, v)` over a parallelotope
bundle `Q` (`theory.tex:160-162`, `algorithm_new.tex:54`). -/
structure BundleSupportOracle (n : ℕ) where
  /-- Returns a point `p ∈ Q` maximizing `v · p` when `Q` is nonempty and compact. -/
  maximize : ParallelotopeBundle n → (Fin n → ℝ) → Fin n → ℝ
  /-- Feasibility: `maximize Q v ∈ Q.toSet` whenever `Q.toSet` is nonempty. -/
  maximize_mem : ∀ Q : ParallelotopeBundle n, Q.toSet.Nonempty → ∀ v : Fin n → ℝ,
    maximize Q v ∈ Q.toSet
  /-- Optimality: `v · x ≤ v · maximize Q v` for all `x ∈ Q.toSet` whenever `Q.toSet` is nonempty
  and compact. -/
  le_maximize : ∀ Q : ParallelotopeBundle n, Q.toSet.Nonempty → IsCompact Q.toSet →
    ∀ v : Fin n → ℝ, ∀ x ∈ Q.toSet, dotProduct v x ≤ dotProduct v (maximize Q v)

/-- When `Q.toSet` is nonempty and compact, `oracle.maximize Q v` is a support point of `Q.toSet`
in direction `v`. -/
theorem BundleSupportOracle.isSupportPoint_maximize {n : ℕ} (oracle : BundleSupportOracle n)
    {Q : ParallelotopeBundle n} (hQ : Q.toSet.Nonempty) (hcomp : IsCompact Q.toSet)
    (v : Fin n → ℝ) :
    IsSupportPoint Q.toSet v (oracle.maximize Q v) :=
  ⟨oracle.maximize_mem Q hQ v, oracle.le_maximize Q hQ hcomp v⟩

/-- Canonical support-point oracle witnessing that `BundleSupportOracle n` is inhabited for every
dimension `n`: on nonempty compact bundles it selects an exact maximizer of `x ↦ v · x`, and on
general nonempty bundles it selects an arbitrary feasible point. -/
noncomputable def compactBundleSupportOracle (n : ℕ) : BundleSupportOracle n where
  maximize Q v := by
    classical
    exact if h : Q.toSet.Nonempty ∧ IsCompact Q.toSet then
      (Q.exists_isSupportPoint_of_isCompact h.1 h.2 v).choose
    else if hne : Q.toSet.Nonempty then
      hne.choose
    else
      0
  maximize_mem Q hQ v := by
    classical
    split_ifs with h
    · exact (Q.exists_isSupportPoint_of_isCompact h.1 h.2 v).choose_spec.1
    · exact hQ.choose_spec
  le_maximize Q hQ hcomp v x hx := by
    classical
    have h : Q.toSet.Nonempty ∧ IsCompact Q.toSet := ⟨hQ, hcomp⟩
    simp only [h, and_self, ↓reduceDIte]
    exact (Q.exists_isSupportPoint_of_isCompact hQ hcomp v).choose_spec.2 x hx

noncomputable instance {n : ℕ} : Inhabited (BundleSupportOracle n) :=
  ⟨compactBundleSupportOracle n⟩

/-- `GetSupportPoints(Q)` (`algorithm_new.tex:50-59`): collects `Maximize(Q, P.Λᵢ)` and
`Maximize(Q, -P.Λᵢ)` across every constituent parallelotope `P ∈ Q` and coordinate `i : Fin n`. -/
@[expose] def getSupportPoints {n : ℕ} (oracle : BundleSupportOracle n)
    (Q : ParallelotopeBundle n) : List (Fin n → ℝ) :=
  Q.parallelotopes.flatMap fun P ↦
    (List.finRange n).flatMap fun i ↦
      [oracle.maximize Q (P.template i), oracle.maximize Q (-P.template i)]

/-- Definitional unfolding of `getSupportPoints`. -/
theorem getSupportPoints_def {n : ℕ} (oracle : BundleSupportOracle n)
    (Q : ParallelotopeBundle n) :
    getSupportPoints oracle Q =
      Q.parallelotopes.flatMap fun P ↦
        (List.finRange n).flatMap fun i ↦
          [oracle.maximize Q (P.template i), oracle.maximize Q (-P.template i)] :=
  rfl

/-- Every point returned by `getSupportPoints oracle Q` belongs to `Q.toSet` whenever `Q.toSet`
is nonempty. -/
theorem getSupportPoints_mem_toSet {n : ℕ} (oracle : BundleSupportOracle n)
    {Q : ParallelotopeBundle n} (hQ : Q.toSet.Nonempty) {p : Fin n → ℝ}
    (hp : p ∈ getSupportPoints oracle Q) :
    p ∈ Q.toSet := by
  simp only [getSupportPoints, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
  obtain ⟨P, _, i, _, rfl | rfl⟩ := hp
  · exact oracle.maximize_mem Q hQ (P.template i)
  · exact oracle.maximize_mem Q hQ (-P.template i)

/-- `PropagatePointsOneStep(P_supp, f)` (`algorithm_new.tex:33`): maps each sample point `p` to
its one-step image `f p`. -/
@[expose] def propagatePoints {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (pts : List (Fin n → ℝ)) : List (Fin n → ℝ) :=
  pts.map f

/-- Definitional unfolding of `propagatePoints`. -/
theorem propagatePoints_def {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (pts : List (Fin n → ℝ)) :
    propagatePoints f pts = pts.map f := rfl

/-- Propagating the empty point list yields `[]`. -/
@[simp]
theorem propagatePoints_nil {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) :
    propagatePoints f [] = [] := rfl

/-- Propagating `p :: pts` applies `f` to `p` and recurses on `pts`. -/
@[simp]
theorem propagatePoints_cons {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (p : Fin n → ℝ) (pts : List (Fin n → ℝ)) :
    propagatePoints f (p :: pts) = f p :: propagatePoints f pts := rfl

/-- Every point in `propagatePoints f pts` belongs to `f '' S` whenever every point in `pts`
belongs to `S`. -/
theorem propagatePoints_mem_image {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    {S : Set (Fin n → ℝ)} {pts : List (Fin n → ℝ)} (hpts : ∀ p ∈ pts, p ∈ S)
    {y : Fin n → ℝ} (hy : y ∈ propagatePoints f pts) :
    y ∈ f '' S := by
  simp only [propagatePoints, List.mem_map] at hy
  obtain ⟨p, hp, rfl⟩ := hy
  exact ⟨p, hpts p hp, rfl⟩

/-! ### Local Linear Approximation (`ApproxLinearTrans`, `theory.tex:164-169`) -/

/-- Horizontal stacking (`hstack`, `theory.tex:156`) of `k` sample vectors `pts : Fin k → ℝⁿ`
into an `n × k` matrix whose `j`-th column is `pts j`. -/
@[expose] def pointsToMatrix {n k : ℕ} (pts : Fin k → (Fin n → ℝ)) :
    Matrix (Fin n) (Fin k) ℝ :=
  Matrix.of fun i j ↦ pts j i

/-- Definitional unfolding of `pointsToMatrix`. -/
theorem pointsToMatrix_def {n k : ℕ} (pts : Fin k → (Fin n → ℝ)) :
    pointsToMatrix pts = Matrix.of fun i j ↦ pts j i := rfl

/-- Entry evaluation of `pointsToMatrix`. -/
@[simp]
theorem pointsToMatrix_apply {n k : ℕ} (pts : Fin k → (Fin n → ℝ)) (i : Fin n) (j : Fin k) :
    pointsToMatrix pts i j = pts j i := rfl

/-- Converts a list `pts : List (Fin n → ℝ)` into an `n × pts.length` column-stacked matrix. -/
@[expose] def pointListToMatrix {n : ℕ} (pts : List (Fin n → ℝ)) :
    Matrix (Fin n) (Fin pts.length) ℝ :=
  pointsToMatrix fun j ↦ pts[j]

/-- Definitional unfolding of `pointListToMatrix`. -/
theorem pointListToMatrix_def {n : ℕ} (pts : List (Fin n → ℝ)) :
    pointListToMatrix pts = pointsToMatrix fun j ↦ pts[j] := rfl

/-- Entry evaluation of `pointListToMatrix`. -/
@[simp]
theorem pointListToMatrix_apply {n : ℕ} (pts : List (Fin n → ℝ))
    (i : Fin n) (j : Fin pts.length) :
    pointListToMatrix pts i j = pts[j] i := rfl

/-- `ApproxLinearTrans(X, X') = X' * X†` (`theory.tex:164-169`, `algorithm_new.tex:35`):
least-squares linear transition matrix fitting `X' ≈ A X` via the Moore–Penrose pseudoinverse. -/
@[expose] noncomputable def approxLinearTrans {n k : ℕ} (X X' : Matrix (Fin n) (Fin k) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  X' * X.pinv

/-- Definitional unfolding of `approxLinearTrans`. -/
theorem approxLinearTrans_def {n k : ℕ} (X X' : Matrix (Fin n) (Fin k) ℝ) :
    approxLinearTrans X X' = X' * X.pinv := rfl

/-- **Exact recovery on linear dynamics**: whenever `X` has full row rank (`X.vecMul` is
injective) and `X' = M * X`, `approxLinearTrans X X'` recovers `M` identically. -/
theorem approxLinearTrans_exact_of_vecMul_injective {n k : ℕ} {X : Matrix (Fin n) (Fin k) ℝ}
    (hX : Function.Injective X.vecMul) (M : Matrix (Fin n) (Fin n) ℝ) :
    approxLinearTrans X (M * X) = M := by
  have hunit : IsUnit (X * Xᴴ) :=
    (Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective X).mpr hX
  have hdet : IsUnit (X * Xᴴ).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hmul : (X * Xᴴ) * (X * Xᴴ)⁻¹ = 1 := Matrix.mul_nonsing_inv (X * Xᴴ) hdet
  calc approxLinearTrans X (M * X)
      = (M * X) * X.pinv := rfl
    _ = (M * X) * (Xᴴ * (X * Xᴴ)⁻¹) := by rw [Matrix.pinv_eq_of_vecMul_injective hX]
    _ = M * ((X * Xᴴ) * (X * Xᴴ)⁻¹) := by simp only [Matrix.mul_assoc]
    _ = M * 1 := by rw [hmul]
    _ = M := Matrix.mul_one M

/-- Nonsingular template update `Λ ↦ Λ · A⁻¹` (`theory.tex:135`, `algorithm_new.tex:36`), falling
back to `Λ` when `A` is singular so template invertibility is unconditionally preserved. -/
@[expose] noncomputable def updateLinearTemplate {n : ℕ} (Λ A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := by
  classical
  exact if IsUnit A then Λ * A⁻¹ else Λ

/-- Definitional unfolding of `updateLinearTemplate`. -/
theorem updateLinearTemplate_def {n : ℕ} (Λ A : Matrix (Fin n) (Fin n) ℝ) :
    updateLinearTemplate Λ A = by
      classical
      exact if IsUnit A then Λ * A⁻¹ else Λ :=
  rfl

/-- When `A` is invertible, `updateLinearTemplate Λ A = Λ * A⁻¹`. -/
@[simp]
theorem updateLinearTemplate_of_isUnit {n : ℕ} (Λ : Matrix (Fin n) (Fin n) ℝ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A) :
    updateLinearTemplate Λ A = Λ * A⁻¹ := by
  classical
  exact ite_eq_left_iff.mpr fun h ↦ absurd hA h

/-- When `A` is singular, `updateLinearTemplate Λ A = Λ`. -/
@[simp]
theorem updateLinearTemplate_of_not_isUnit {n : ℕ} (Λ : Matrix (Fin n) (Fin n) ℝ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : ¬ IsUnit A) :
    updateLinearTemplate Λ A = Λ := by
  classical
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hA

/-- `updateLinearTemplate` preserves invertibility of the template matrix `Λ`. -/
theorem isUnit_updateLinearTemplate {n : ℕ} {Λ A : Matrix (Fin n) (Fin n) ℝ} (hΛ : IsUnit Λ) :
    IsUnit (updateLinearTemplate Λ A) := by
  by_cases hA : IsUnit A
  · rw [updateLinearTemplate_of_isUnit Λ hA]
    have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
    have hAinv : IsUnit A⁻¹ :=
      ⟨⟨A⁻¹, A, Matrix.nonsing_inv_mul A hdet, Matrix.mul_nonsing_inv A hdet⟩, rfl⟩
    exact hΛ.mul hAinv
  · rw [updateLinearTemplate_of_not_isUnit Λ hA]
    exact hΛ

/-- In Mathlib's totalized matrix inverse, if `A : Matrix (Fin n) (Fin n) ℝ` is singular
(`¬ IsUnit A`), then `A⁻¹ = 0` and the unguarded update `Λ * A⁻¹` collapses to `0`. -/
theorem mul_inv_eq_zero_of_not_isUnit {n : ℕ} (Λ : Matrix (Fin n) (Fin n) ℝ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : ¬ IsUnit A) :
    Λ * A⁻¹ = 0 := by
  have hdet_not : ¬ IsUnit A.det := fun h ↦ hA ((Matrix.isUnit_iff_isUnit_det A).mpr h)
  have hdet0 : A.det = 0 := by
    by_contra hne
    exact hdet_not (Ne.isUnit hne)
  have hinv0 : A⁻¹ = 0 := by
    simp [Matrix.inv_def, hdet0]
  rw [hinv0, Matrix.mul_zero]

/-- Whenever `n ≠ 0` and `A` is singular, the unguarded update `Λ * A⁻¹` is never invertible. -/
theorem not_isUnit_mul_inv_of_not_isUnit {n : ℕ} [NeZero n] (Λ : Matrix (Fin n) (Fin n) ℝ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : ¬ IsUnit A) :
    ¬ IsUnit (Λ * A⁻¹) := by
  rw [mul_inv_eq_zero_of_not_isUnit Λ hA]
  exact not_isUnit_zero

/-- **Singular least-squares witness (`algorithm_new.tex:35-36`)**: for the non-degenerate unit box
`P₀ = ⟨1, 0, 1⟩` in `ℝ¹` and the continuous constant dynamics `f(x) = 0`, `approxLinearTrans`
returns `A = 0` (singular), so the unguarded update `P₀.template * A⁻¹ = 0` violates `IsUnit` and
causes `toGenParallelotope_toSet_eq` to fail (`{0} ≠ Set.univ`), whereas `updateLinearTemplate`
preserves invertibility (`IsUnit`). -/
theorem approxLinearTrans_singular_breaks_unguarded_update :
    let P₀ : HalfSpaceParallelotope 1 :=
      { template := 1
        lower := 0
        upper := 1
        lower_le_upper := fun _ ↦ zero_le_one }
    let f : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ ↦ 0
    let pSupp := getSupportPoints (compactBundleSupportOracle 1) ⟨[P₀]⟩
    let matX := pointsToMatrix fun j : Fin pSupp.length ↦ pSupp[j]
    let matX' := pointsToMatrix fun j : Fin pSupp.length ↦ f pSupp[j]
    let matA := approxLinearTrans matX matX'
    let Pbad : HalfSpaceParallelotope 1 :=
      { template := P₀.template * matA⁻¹
        lower := 0
        upper := 0
        lower_le_upper := fun _ ↦ le_rfl }
    ¬ IsUnit matA ∧
      ¬ IsUnit (P₀.template * matA⁻¹) ∧
      Pbad.toGenParallelotope.toSet ≠ Pbad.toSet ∧
      IsUnit (updateLinearTemplate P₀.template matA) := by
  intro P₀ f pSupp matX matX' matA Pbad
  have hX' : matX' = 0 := by
    ext i j
    simp [matX', f]
  have hA0 : matA = 0 := by
    dsimp only [matA]
    rw [approxLinearTrans_def, hX', Matrix.zero_mul]
  have hnot : ¬ IsUnit matA := by
    rw [hA0]
    exact not_isUnit_zero
  have hbad0 : Pbad.template = 0 := by
    simp [Pbad, hA0]
  have hset_ne : Pbad.toGenParallelotope.toSet ≠ Pbad.toSet := by
    intro heq
    have hmem : (fun _ : Fin 1 ↦ (1 : ℝ)) ∈ Pbad.toSet := by
      intro i
      rw [hbad0]
      simp [Pbad]
    rw [← heq, GenParallelotope.mem_toSet_iff] at hmem
    obtain ⟨α, _, hα⟩ := hmem
    have hzero : Pbad.toGenParallelotope.anchor = 0 := by
      rw [HalfSpaceParallelotope.toGenParallelotope_anchor, HalfSpaceParallelotope.vertexZero_def]
      simp [Pbad]
    have hgen : ∀ j, Pbad.toGenParallelotope.generators j = 0 := by
      intro j
      have hvo : Pbad.vertexOffset j = 0 := by
        ext i
        simp [Pbad]
      rw [HalfSpaceParallelotope.toGenParallelotope_generators,
        HalfSpaceParallelotope.vertexSucc_def, HalfSpaceParallelotope.vertexZero_def,
        hvo, Matrix.mulVec_zero]
      simp
    rw [hzero] at hα
    simp_rw [hgen, smul_zero, Finset.sum_const_zero, add_zero] at hα
    have h1 := congr_fun hα 0
    norm_num at h1
  refine ⟨hnot, not_isUnit_mul_inv_of_not_isUnit P₀.template hnot, hset_ne, ?_⟩
  exact isUnit_updateLinearTemplate isUnit_one

/-! ### Principal Component Analysis (`PCA`, `theory.tex:137-140, 170`) -/

/-- Sample mean `μ = (1 / k) ∑ j, pts j` of `k` sample vectors in `ℝⁿ` (with `0` when `k = 0`). -/
@[expose] noncomputable def sampleMean {n k : ℕ} (pts : Fin k → (Fin n → ℝ)) : Fin n → ℝ :=
  (k : ℝ)⁻¹ • ∑ j : Fin k, pts j

/-- Definitional unfolding of `sampleMean`. -/
theorem sampleMean_def {n k : ℕ} (pts : Fin k → (Fin n → ℝ)) :
    sampleMean pts = (k : ℝ)⁻¹ • ∑ j : Fin k, pts j := rfl

/-- Coordinate evaluation of `sampleMean`. -/
@[simp]
theorem sampleMean_apply {n k : ℕ} (pts : Fin k → (Fin n → ℝ)) (i : Fin n) :
    sampleMean pts i = (k : ℝ)⁻¹ * ∑ j : Fin k, pts j i := by
  simp [sampleMean_def]

/-- Mean-centered data matrix `X_c ∈ ℝⁿˣᵏ` with `(i, j)`-entry `pts j i - sampleMean pts i`. -/
@[expose] noncomputable def centeredDataMatrix {n k : ℕ} (pts : Fin k → (Fin n → ℝ)) :
    Matrix (Fin n) (Fin k) ℝ :=
  Matrix.of fun i j ↦ pts j i - sampleMean pts i

/-- Definitional unfolding of `centeredDataMatrix`. -/
theorem centeredDataMatrix_def {n k : ℕ} (pts : Fin k → (Fin n → ℝ)) :
    centeredDataMatrix pts = Matrix.of fun i j ↦ pts j i - sampleMean pts i := rfl

/-- Entry evaluation of `centeredDataMatrix`. -/
@[simp]
theorem centeredDataMatrix_apply {n k : ℕ} (pts : Fin k → (Fin n → ℝ)) (i : Fin n) (j : Fin k) :
    centeredDataMatrix pts i j = pts j i - sampleMean pts i := rfl

/-- Unnormalized sample scatter / covariance matrix `Σ = X_c * X_cᵀ ∈ ℝⁿˣⁿ`. -/
@[expose] noncomputable def sampleCovMatrix {n k : ℕ} (pts : Fin k → (Fin n → ℝ)) :
    Matrix (Fin n) (Fin n) ℝ :=
  centeredDataMatrix pts * (centeredDataMatrix pts)ᵀ

/-- Definitional unfolding of `sampleCovMatrix`. -/
theorem sampleCovMatrix_def {n k : ℕ} (pts : Fin k → (Fin n → ℝ)) :
    sampleCovMatrix pts = centeredDataMatrix pts * (centeredDataMatrix pts)ᵀ := rfl

/-- The sample covariance matrix `sampleCovMatrix pts` is symmetric / Hermitian. -/
theorem isHermitian_sampleCovMatrix {n k : ℕ} (pts : Fin k → (Fin n → ℝ)) :
    (sampleCovMatrix pts).IsHermitian := by
  have h : (centeredDataMatrix pts * (centeredDataMatrix pts)ᴴ).IsHermitian :=
    Matrix.isHermitian_mul_conjTranspose_self (centeredDataMatrix pts)
  simpa [sampleCovMatrix_def] using h

/-- `PCA(pts)` (`theory.tex:137-140, 170`, `algorithm_new.tex:39`): orthogonal template matrix whose
rows are the orthonormal eigenvectors of `sampleCovMatrix pts`. -/
@[expose] noncomputable def pcaTemplate {n k : ℕ} (pts : Fin k → (Fin n → ℝ)) :
    Matrix (Fin n) (Fin n) ℝ :=
  ((isHermitian_sampleCovMatrix pts).eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ

/-- Definitional unfolding of `pcaTemplate`. -/
theorem pcaTemplate_def {n k : ℕ} (pts : Fin k → (Fin n → ℝ)) :
    pcaTemplate pts =
      ((isHermitian_sampleCovMatrix pts).eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ :=
  rfl

/-- Every PCA template matrix `pcaTemplate pts` is orthogonal and hence invertible (`IsUnit`). -/
theorem isUnit_pcaTemplate {n k : ℕ} (pts : Fin k → (Fin n → ℝ)) :
    IsUnit (pcaTemplate pts) := by
  let U := (isHermitian_sampleCovMatrix pts).eigenvectorUnitary
  have hU1 : (U : Matrix (Fin n) (Fin n) ℝ) * star (U : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    Unitary.coe_mul_star_self U
  have hU2 : star (U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    Unitary.coe_star_mul_self U
  have hT1 :
      (U : Matrix (Fin n) (Fin n) ℝ)ᵀ * (star (U : Matrix (Fin n) (Fin n) ℝ))ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hU2, Matrix.transpose_one]
  have hT2 :
      (star (U : Matrix (Fin n) (Fin n) ℝ))ᵀ * (U : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hU1, Matrix.transpose_one]
  exact ⟨⟨(U : Matrix (Fin n) (Fin n) ℝ)ᵀ, (star (U : Matrix (Fin n) (Fin n) ℝ))ᵀ, hT1, hT2⟩, rfl⟩

/-! ### Multi-Block Transform, Lifespan `L`, and Automatic Dynamic Reachability (`Algorithm 2`) -/

/-- Transforms a parallelotope bundle `Q` across a list of `n × n` template blocks `templates`,
computing one `n`-directional parallelotope via `TransformBundle(f, Q, M)` for each `M ∈ templates`
(`theory.tex:154, 172`, `algorithm_new.tex:44`). -/
@[expose] noncomputable def transformBundleBlocks {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (solver : BoxUpperBoundSolver n) (Q : ParallelotopeBundle n)
    (templates : List (Matrix (Fin n) (Fin n) ℝ)) : ParallelotopeBundle n where
  parallelotopes := templates.flatMap fun M ↦ (transformBundle f solver Q M [id]).parallelotopes

/-- Definitional unfolding of `transformBundleBlocks`. -/
theorem transformBundleBlocks_def {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (solver : BoxUpperBoundSolver n) (Q : ParallelotopeBundle n)
    (templates : List (Matrix (Fin n) (Fin n) ℝ)) :
    transformBundleBlocks f solver Q templates =
      ⟨templates.flatMap fun M ↦ (transformBundle f solver Q M [id]).parallelotopes⟩ :=
  rfl

/-- Transforming across an empty template list yields the empty bundle representing `ℝⁿ`. -/
@[simp]
theorem transformBundleBlocks_nil {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (solver : BoxUpperBoundSolver n) (Q : ParallelotopeBundle n) :
    transformBundleBlocks f solver Q [] = ⟨[]⟩ := rfl

/-- **One-step soundness of `transformBundleBlocks`**: for any list of template matrices
`templates`, `f '' Q.toSet ⊆ (transformBundleBlocks f solver Q templates).toSet`. -/
theorem transformBundleBlocks_sound {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : Continuous f) (solver : BoxUpperBoundSolver n) {Q : ParallelotopeBundle n}
    (hne : Q.parallelotopes ≠ []) (hinv : ∀ P ∈ Q.parallelotopes, IsUnit P.template)
    (templates : List (Matrix (Fin n) (Fin n) ℝ)) :
    f '' Q.toSet ⊆ (transformBundleBlocks f solver Q templates).toSet := by
  intro y hy
  rw [ParallelotopeBundle.mem_toSet_iff]
  intro P' hP'
  simp only [transformBundleBlocks, List.mem_flatMap] at hP'
  obtain ⟨M, _, hP'M⟩ := hP'
  exact ((transformBundle f solver Q M [id]).mem_toSet_iff y).mp
    (transformBundle_sound hf solver hne hinv M [id] hy) P' hP'M

/-- Every constituent parallelotope in `transformBundleBlocks f solver Q templates` has an
invertible template matrix whenever every `M ∈ templates` is invertible. -/
theorem transformBundleBlocks_isUnit {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (solver : BoxUpperBoundSolver n) (Q : ParallelotopeBundle n)
    {templates : List (Matrix (Fin n) (Fin n) ℝ)} (hT : ∀ M ∈ templates, IsUnit M) :
    ∀ P' ∈ (transformBundleBlocks f solver Q templates).parallelotopes, IsUnit P'.template := by
  intro P' hP'
  simp only [transformBundleBlocks, List.mem_flatMap] at hP'
  obtain ⟨M, hM, hP'M⟩ := hP'
  refine transformBundle_isUnit f solver Q M ?_ P' hP'M
  intro I hI
  simp only [List.mem_singleton] at hI
  subst hI
  simpa using hT M hM

/-- **Lifespan refinement / anti-monotonicity (`theory.tex:146-148, 184`)**: adding more template
blocks (`templates₁ ⊆ templates₂`, such as increasing the template lifespan `L`) tightens the
resulting bundle overapproximation:
`(transformBundleBlocks f solver Q templates₂).toSet ⊆
 (transformBundleBlocks f solver Q templates₁).toSet`. -/
theorem transformBundleBlocks_anti_templates {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (solver : BoxUpperBoundSolver n) (Q : ParallelotopeBundle n)
    {templates₁ templates₂ : List (Matrix (Fin n) (Fin n) ℝ)}
    (hsub : ∀ M ∈ templates₁, M ∈ templates₂) :
    (transformBundleBlocks f solver Q templates₂).toSet ⊆
      (transformBundleBlocks f solver Q templates₁).toSet := by
  intro x hx
  rw [ParallelotopeBundle.mem_toSet_iff] at hx ⊢
  intro P' hP'
  simp only [transformBundleBlocks, List.mem_flatMap] at hP'
  obtain ⟨M, hM, hP'M⟩ := hP'
  refine hx P' ?_
  simp only [transformBundleBlocks, List.mem_flatMap]
  exact ⟨M, hsub M hM, hP'M⟩

/-- Internal state of `Algorithm 2` (`alg:new`) at step `k`, maintaining the current parallelotope
bundle `Q_k`, the evolving linear-approximation template matrix `Λ`, and the recent history
`[Λ_k, Λ_{k-1}, …]` of generated template blocks for lifespan `L`. -/
structure DynamicReachState (n : ℕ) where
  /-- Current parallelotope bundle overapproximation `Q_k`. -/
  bundle : ParallelotopeBundle n
  /-- Evolving linear-approximation template matrix `Λ` (`algorithm_new.tex:29, 36`). -/
  linTemplate : Matrix (Fin n) (Fin n) ℝ
  /-- History of per-step template block lists `[Λ_k, Λ_{k-1}, …]`, most recent first. -/
  templateHistory : List (List (Matrix (Fin n) (Fin n) ℝ))

/-- One iteration of the automatic dynamic reachability loop (`Algorithm 2`, lines 32–45) with
template lifespan `L` (`theory.tex:148, 184`, `algorithm_new.tex:32-45`): extracts support points,
propagates them under `f`, updates `Λ` via `ApproxLinearTrans`, computes `PCA` directions, and
transforms `st.bundle` using the templates from the current step and previous `L` steps. -/
@[expose] noncomputable def dynamicReachStep {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (solver : BoxUpperBoundSolver n) (oracle : BundleSupportOracle n) (L : ℕ)
    (st : DynamicReachState n) : DynamicReachState n :=
  let pSupp := getSupportPoints oracle st.bundle
  let matX := pointsToMatrix fun j : Fin pSupp.length ↦ pSupp[j]
  let matX' := pointsToMatrix fun j : Fin pSupp.length ↦ f pSupp[j]
  let matA := approxLinearTrans matX matX'
  let nextLin := updateLinearTemplate st.linTemplate matA
  let nextPca := pcaTemplate fun j : Fin pSupp.length ↦ f pSupp[j]
  let curTemplates := [nextLin, nextPca]
  let newHistory := curTemplates :: st.templateHistory
  let activeTemplates := (newHistory.take (L + 1)).flatten
  let nextBundle :=
    if st.bundle.parallelotopes = [] then ⟨[]⟩
    else transformBundleBlocks f solver st.bundle activeTemplates
  { bundle := nextBundle
    linTemplate := nextLin
    templateHistory := newHistory }

/-- Increasing the template lifespan `L₁ ≤ L₂` refines (shrinks) the one-step bundle produced by
`dynamicReachStep` (`theory.tex:148, 184`). -/
theorem dynamicReachStep_anti_lifespan {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (solver : BoxUpperBoundSolver n) (oracle : BundleSupportOracle n)
    (st : DynamicReachState n) {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂) :
    (dynamicReachStep f solver oracle L₂ st).bundle.toSet ⊆
      (dynamicReachStep f solver oracle L₁ st).bundle.toSet := by
  dsimp only [dynamicReachStep]
  split_ifs with hne
  · exact Set.Subset.rfl
  · refine transformBundleBlocks_anti_templates f solver st.bundle fun M hM ↦ ?_
    simp only [List.mem_flatten] at hM ⊢
    obtain ⟨Ts, hTs, hMTs⟩ := hM
    refine ⟨Ts, ?_, hMTs⟩
    exact (List.take_prefix_take_left (Nat.succ_le_succ hL)).subset hTs

/-- Full state trajectory of `Algorithm 2` (`alg:new`) starting from `Q₀ = {P₀}` and
`Λ₀ = P₀.template`. -/
@[expose] noncomputable def dynamicReachabilityState {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (solver : BoxUpperBoundSolver n) (oracle : BundleSupportOracle n)
    (P₀ : HalfSpaceParallelotope n) (L : ℕ) : ℕ → DynamicReachState n
  | 0 => ⟨⟨[P₀]⟩, P₀.template, []⟩
  | k + 1 => dynamicReachStep f solver oracle L (dynamicReachabilityState f solver oracle P₀ L k)

/-- Initial state of `dynamicReachabilityState` at step `0`. -/
@[simp]
theorem dynamicReachabilityState_zero {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (solver : BoxUpperBoundSolver n) (oracle : BundleSupportOracle n)
    (P₀ : HalfSpaceParallelotope n) (L : ℕ) :
    dynamicReachabilityState f solver oracle P₀ L 0 = ⟨⟨[P₀]⟩, P₀.template, []⟩ := rfl

/-- Step recurrence for `dynamicReachabilityState`. -/
@[simp]
theorem dynamicReachabilityState_succ {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (solver : BoxUpperBoundSolver n) (oracle : BundleSupportOracle n)
    (P₀ : HalfSpaceParallelotope n) (L k : ℕ) :
    dynamicReachabilityState f solver oracle P₀ L (k + 1) =
      dynamicReachStep f solver oracle L (dynamicReachabilityState f solver oracle P₀ L k) :=
  rfl

/-- The `k`-step automatic dynamic reachability overapproximation `Q_k` computed by `Algorithm 2`
(`alg:new`, `algorithm_new.tex:23-48`) with template lifespan `L`. -/
@[expose] noncomputable def dynamicReachability {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (solver : BoxUpperBoundSolver n) (oracle : BundleSupportOracle n)
    (P₀ : HalfSpaceParallelotope n) (L : ℕ) : ℕ → ParallelotopeBundle n :=
  fun k ↦ (dynamicReachabilityState f solver oracle P₀ L k).bundle

/-- At step `0`, `dynamicReachability` equals the singleton bundle `{P₀}`. -/
@[simp]
theorem dynamicReachability_zero {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (solver : BoxUpperBoundSolver n) (oracle : BundleSupportOracle n)
    (P₀ : HalfSpaceParallelotope n) (L : ℕ) :
    dynamicReachability f solver oracle P₀ L 0 = ⟨[P₀]⟩ := rfl

/-- Advancing `dynamicReachability` by one step applies `dynamicReachStep`. -/
@[simp]
theorem dynamicReachability_succ {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (solver : BoxUpperBoundSolver n) (oracle : BundleSupportOracle n)
    (P₀ : HalfSpaceParallelotope n) (L k : ℕ) :
    dynamicReachability f solver oracle P₀ L (k + 1) =
      (dynamicReachStep f solver oracle L
        (dynamicReachabilityState f solver oracle P₀ L k)).bundle :=
  rfl

private lemma dynamicReachabilityState_invariants {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : Continuous f) (solver : BoxUpperBoundSolver n) (oracle : BundleSupportOracle n)
    {Θ : Set (Fin n → ℝ)} {P₀ : HalfSpaceParallelotope n} (hΘ : Θ ⊆ P₀.toSet)
    (hP₀ : IsUnit P₀.template) (L k : ℕ) :
    let st := dynamicReachabilityState f solver oracle P₀ L k
    reachableSet f Θ k ⊆ st.bundle.toSet ∧
      st.bundle.parallelotopes ≠ [] ∧
      (∀ P ∈ st.bundle.parallelotopes, IsUnit P.template) ∧
      IsUnit st.linTemplate ∧
      (∀ Ts ∈ st.templateHistory, ∀ M ∈ Ts, IsUnit M) := by
  induction k with
  | zero =>
      dsimp only [dynamicReachabilityState_zero]
      refine ⟨?_, List.cons_ne_nil _ _, ?_, hP₀, ?_⟩
      · simpa [reachableSet_zero] using hΘ
      · intro P hP
        simp only [List.mem_singleton] at hP
        exact hP ▸ hP₀
      · intro Ts hTs
        simp at hTs
  | succ k ih =>
      obtain ⟨hsub, hne, hinv, hlin, hhist⟩ := ih
      let st := dynamicReachabilityState f solver oracle P₀ L k
      let pSupp := getSupportPoints oracle st.bundle
      let matX := pointsToMatrix fun j : Fin pSupp.length ↦ pSupp[j]
      let matX' := pointsToMatrix fun j : Fin pSupp.length ↦ f pSupp[j]
      let matA := approxLinearTrans matX matX'
      let nextLin := updateLinearTemplate st.linTemplate matA
      let nextPca := pcaTemplate fun j : Fin pSupp.length ↦ f pSupp[j]
      let curTemplates := [nextLin, nextPca]
      let newHistory := curTemplates :: st.templateHistory
      let activeTemplates := (newHistory.take (L + 1)).flatten
      have hnextLin : IsUnit nextLin := isUnit_updateLinearTemplate hlin
      have hnextPca : IsUnit nextPca := isUnit_pcaTemplate _
      have hcur : ∀ M ∈ curTemplates, IsUnit M := by
        intro M hM
        simp only [curTemplates, List.mem_cons, List.not_mem_nil, or_false] at hM
        rcases hM with rfl | rfl
        · exact hnextLin
        · exact hnextPca
      have hnewHist : ∀ Ts ∈ newHistory, ∀ M ∈ Ts, IsUnit M := by
        intro Ts hTs M hM
        simp only [newHistory, List.mem_cons] at hTs
        rcases hTs with rfl | hTs'
        · exact hcur M hM
        · exact hhist Ts hTs' M hM
      have hactive : ∀ M ∈ activeTemplates, IsUnit M := by
        intro M hM
        simp only [activeTemplates, List.mem_flatten] at hM
        obtain ⟨Ts, hTs, hMTs⟩ := hM
        exact hnewHist Ts (List.mem_of_mem_take hTs) M hMTs
      dsimp only [dynamicReachabilityState_succ, dynamicReachStep]
      split_ifs with hne'
      · exact absurd hne' hne
      · refine ⟨?_, ?_, transformBundleBlocks_isUnit f solver st.bundle hactive, hnextLin, hnewHist⟩
        · rw [reachableSet_succ]
          exact (Set.image_mono hsub).trans
            (transformBundleBlocks_sound hf solver hne hinv activeTemplates)
        · intro hemp
          simp only [transformBundleBlocks, List.flatMap_eq_nil_iff] at hemp
          have hmem : nextLin ∈ activeTemplates := by
            simp [activeTemplates, newHistory, curTemplates]
          exact transformBundle_parallelotopes_ne_nil f solver st.bundle nextLin
            (List.cons_ne_nil _ _) (hemp nextLin hmem)

/-- **Soundness of Automatic Dynamic Reachability (`Algorithm 2`, `alg:new`,
`theory.tex:117-190`)**: starting from an initial set `Θ ⊆ P₀` with nonsingular template
`P₀.template`, for every template lifespan `L` and discrete step `k`, the true reachable set
`Θ_k` is contained in the dynamically computed parallelotope bundle
`Q_k = dynamicReachability f solver oracle P₀ L k`. -/
theorem dynamicReachability_sound {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : Continuous f) (solver : BoxUpperBoundSolver n) (oracle : BundleSupportOracle n)
    {Θ : Set (Fin n → ℝ)} {P₀ : HalfSpaceParallelotope n} (hΘ : Θ ⊆ P₀.toSet)
    (hP₀ : IsUnit P₀.template) (L k : ℕ) :
    reachableSet f Θ k ⊆ (dynamicReachability f solver oracle P₀ L k).toSet :=
  (dynamicReachabilityState_invariants hf solver oracle hΘ hP₀ L k).1

end

end Papers.arxiv_2105_11796
