module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mengmeng Song, Hongying Liu, Yong Xia,
"On Local Minimizers of Quadratically Constrained Nonconvex Homogeneous Quadratic Optimization
with at Most Two Constraints", arXiv:2107.05816 (v2), https://arxiv.org/abs/2107.05816.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_05816.Defs
public import Mathlib.Analysis.Matrix.Spectrum

import Papers.arxiv_2107_05816.SingleConstraint
import Papers.arxiv_2107_05816.StrictLocalMinimizers

/-!
# Application to Ellipsoid-Regularized Total Least Squares `(ETLS)`

Formalization of the `(ETLS)` results in Section 4.3 of
`HCDT_20200429.tex` (`arXiv:2107.05816v2`):

1. Beck et al. regularity condition `\eqref{as_etrs}` (`HasBeckConditionETLS`) and its
   spectral characterization for any orthonormal kernel basis matrix (`beckAugMatrix`,
   `hasBeckConditionETLS_iff_eigenvalue`).
2. Lemma 4.7: every local minimizer of the homogenized `(ETLS)` problem
   satisfies `wStar (Sum.inr ()) ≠ 0` (`ne_zero_inr_of_isLocalMinOn_etlsHomog`).
3. Theorem 4.8: necessary and sufficient optimality conditions for strict local non-global
   minimizers of `(ETLS)` across all dimensions (`isStrictLocalNonGlobalMinOn_etls_iff`,
   `isStrictLocalNonGlobalMinOn_etls_iff_charnesCooper`,
   `exists_etls_strictLocalNonGlobalMin_witness_fin_two`).

## Source correspondence & errata

Section 4.3 (`\label{sec43}`, `\eqref{as_etrs}`, Lemma 4.7 `\label{le:z0}`, Theorem 4.8) of
`HCDT_20200429.tex` (`arXiv:2107.05816v2`). Errata: None.
-/

public section

open Filter Matrix Optimization Set
open scoped Topology BigOperators InnerProductSpace

namespace Papers.arxiv_2107_05816

section ETLSHelpers

private lemma symm_dot_mulVec {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.IsSymm) (u v : ι → ℝ) : u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (M *ᵥ u) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hM.eq, dotProduct_comm]

private lemma dot_mulVec_polar {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (u v : EuclideanSpace ℝ ι) :
    u.ofLp ⬝ᵥ M *ᵥ v.ofLp = (quadForm M (v + u) - quadForm M v - quadForm M u) / 2 := by
  rw [quadForm_add hM v u]; ring

private lemma dot_self_eq_norm_sq {ι : Type*} [Fintype ι] (u : EuclideanSpace ℝ ι) :
    u.ofLp ⬝ᵥ u.ofLp = ‖u‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]

private lemma posDef_of_quadForm_pos {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (hpos : ∀ x : EuclideanSpace ℝ ι, x ≠ 0 → 0 < quadForm M x) : M.PosDef :=
  PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hM) fun w hw ↦ by
    rw [star_trivial]; exact hpos (WithLp.toLp 2 w) fun h0 ↦
      hw (funext fun k ↦ congr_arg (fun z ↦ z k) h0)

private lemma norm_sq_split {ι : Type*} [Fintype ι] (w : EuclideanSpace ℝ (ι ⊕ Unit)) :
    ‖w‖ ^ 2 = ‖WithLp.toLp 2 (w.ofLp ∘ Sum.inl)‖ ^ 2 + (w (Sum.inr ())) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs]

private lemma norm_sq_sumElim {ι : Type*} [Fintype ι] (y : EuclideanSpace ℝ ι) (z : ℝ) :
    ‖WithLp.toLp 2 (Sum.elim y.ofLp (fun _ : Unit ↦ z))‖ ^ 2 = ‖y‖ ^ 2 + z ^ 2 := by
  rw [norm_sq_split]; rfl

private lemma quadForm_mul_transpose_self {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (t : EuclideanSpace ℝ n) :
    quadForm (Mᵀ * M) t = ‖M.toEuclideanLin t‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, quadForm_apply, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_transpose]
  change (M *ᵥ t.ofLp) ⬝ᵥ (M *ᵥ t.ofLp) = ∑ i : m, ‖(M *ᵥ t.ofLp) i‖ ^ 2
  simp [dotProduct, Real.norm_eq_abs, sq]

private lemma isSymm_conj {m n : Type*} [Fintype m] {F : Matrix m n ℝ} {M : Matrix m m ℝ}
    (hM : M.IsSymm) : (Fᵀ * M * F).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hM.eq, Matrix.mul_assoc]

private lemma quadForm_conj {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (F : Matrix m n ℝ) (M : Matrix m m ℝ) (u : EuclideanSpace ℝ n) :
    quadForm (Fᵀ * M * F) u = quadForm M (F.toEuclideanLin u) := by
  change u.ofLp ⬝ᵥ (Fᵀ * M * F) *ᵥ u.ofLp = (F *ᵥ u.ofLp) ⬝ᵥ M *ᵥ (F *ᵥ u.ofLp)
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

private lemma pullback_min_iff {E₁ E₂ : Type*} [TopologicalSpace E₁] [TopologicalSpace E₂]
    {f₁ : E₁ → ℝ} {S₁ : Set E₁} {f₂ : E₂ → ℝ} {S₂ : Set E₂} {lift : E₁ → E₂} {proj : E₂ → E₁}
    {U : Set E₂} {x : E₁} (hpl : ∀ u, proj (lift u) = u) (hlc : Continuous lift)
    (hpc : ContinuousAt proj (lift x)) (hlm : ∀ u, lift u ∈ S₂ ↔ u ∈ S₁) (hUo : IsOpen U)
    (hxU : lift x ∈ U) (hpm : ∀ w ∈ S₂ ∩ U, proj w ∈ S₁ ∧ lift (proj w) = w)
    (hobj : ∀ u, f₂ (lift u) = f₁ u) :
    (IsLocalMinOn f₁ S₁ x ↔ IsLocalMinOn f₂ S₂ (lift x)) ∧
      (IsStrictLocalMinOn f₁ S₁ x ↔ IsStrictLocalMinOn f₂ S₂ (lift x)) := by
  have htproj : Tendsto proj (𝓝[S₂ ∩ U] (lift x)) (𝓝[S₁] x) := tendsto_nhdsWithin_iff.2
    ⟨by simpa [hpl x] using hpc.tendsto.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_iff.2 (Eventually.of_forall fun w hw ↦ (hpm w hw).1)⟩
  have htlift : Tendsto lift (𝓝[S₁] x) (𝓝[S₂] (lift x)) := tendsto_nhdsWithin_iff.2
    ⟨(hlc.tendsto x).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_iff.2 (Eventually.of_forall fun u hu ↦ (hlm u).mpr hu)⟩
  have hnhds : 𝓝[S₂ ∩ U] (lift x) = 𝓝[S₂] (lift x) := by
    rw [Set.inter_comm, nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (hUo.mem_nhds hxU))]
  refine ⟨⟨fun hm ↦ ?_, fun hm ↦ ?_⟩, ?_⟩
  · change ∀ᶠ w in 𝓝[S₂] (lift x), f₂ (lift x) ≤ f₂ w; rw [← hnhds]
    filter_upwards [htproj.eventually hm, self_mem_nhdsWithin] with w hw hwm
    change f₁ x ≤ f₁ (proj w) at hw; rwa [← hobj x, ← hobj (proj w), (hpm w hwm).2] at hw
  · filter_upwards [htlift.eventually hm] with u hu
    change f₂ (lift x) ≤ f₂ (lift u) at hu; rwa [hobj x, hobj u] at hu
  · simp only [isStrictLocalMinOn_iff]; refine ⟨fun ⟨hxm, hs⟩ ↦ ⟨(hlm x).mpr hxm, ?_⟩,
      fun ⟨hxm, hs⟩ ↦ ⟨(hlm x).mp hxm, ?_⟩⟩
    · rw [← eventually_nhdsWithin_iff]; change ∀ᶠ w in 𝓝[S₂] (lift x), _; rw [← hnhds]
      filter_upwards [htproj.eventually (eventually_nhdsWithin_iff.2 hs),
        self_mem_nhdsWithin] with w hw hwm hwne
      have hweq := (hpm w hwm).2; have hlt := hw fun h0 ↦ hwne (by rw [← hweq, h0])
      rwa [← hobj x, ← hobj (proj w), hweq] at hlt
    · rw [← eventually_nhdsWithin_iff]
      filter_upwards [htlift.eventually (eventually_nhdsWithin_iff.2 hs)] with u hu hune
      have hlt := hu fun h0 ↦ hune (by rw [← hpl u, h0, hpl x]); rwa [hobj x, hobj u] at hlt

end ETLSHelpers

section ETLSApplication

/-- Beck et al. regularity condition (`\eqref{as_etrs}`) for `(ETLS)`. -/
@[expose] def HasBeckConditionETLS {m n r : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype r] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (L : Matrix r n ℝ) : Prop :=
  Fintype.card r = Fintype.card n ∨
    ∃ (y : EuclideanSpace ℝ n) (z : ℝ), L.toEuclideanLin y = 0 ∧ ‖y‖ ^ 2 + z ^ 2 = 1 ∧
      ∀ u : EuclideanSpace ℝ n, L.toEuclideanLin u = 0 → ‖u‖ ^ 2 = 1 →
        ‖A.toEuclideanLin y - z • b‖ ^ 2 < ‖A.toEuclideanLin u‖ ^ 2

theorem hasBeckConditionETLS_def {m n r : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype r] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (L : Matrix r n ℝ) :
    HasBeckConditionETLS A b L = (Fintype.card r = Fintype.card n ∨
      ∃ (y : EuclideanSpace ℝ n) (z : ℝ), L.toEuclideanLin y = 0 ∧ ‖y‖ ^ 2 + z ^ 2 = 1 ∧
        ∀ u : EuclideanSpace ℝ n, L.toEuclideanLin u = 0 → ‖u‖ ^ 2 = 1 →
          ‖A.toEuclideanLin y - z • b‖ ^ 2 < ‖A.toEuclideanLin u‖ ^ 2) := rfl

@[simp, grind =] theorem hasBeckConditionETLS_iff {m n r : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Fintype r] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (L : Matrix r n ℝ) :
    HasBeckConditionETLS A b L ↔ Fintype.card r = Fintype.card n ∨
      ∃ (y : EuclideanSpace ℝ n) (z : ℝ), L.toEuclideanLin y = 0 ∧ ‖y‖ ^ 2 + z ^ 2 = 1 ∧
        ∀ u : EuclideanSpace ℝ n, L.toEuclideanLin u = 0 → ‖u‖ ^ 2 = 1 →
          ‖A.toEuclideanLin y - z • b‖ ^ 2 < ‖A.toEuclideanLin u‖ ^ 2 := Iff.rfl

/-- Augmented symmetric matrix `[[Fᵀ Aᵀ A F, Fᵀ Aᵀ b], [bᵀ A F, ‖b‖²]]` in `\eqref{as_etrs}`. -/
@[expose] noncomputable def beckAugMatrix {m n k : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) (F : Matrix n k ℝ) : Matrix (k ⊕ Unit) (k ⊕ Unit) ℝ :=
  Matrix.fromBlocks (Fᵀ * Aᵀ * A * F) (Matrix.of fun i _ ↦ ((Fᵀ * Aᵀ) *ᵥ b.ofLp) i)
    (Matrix.of fun _ j ↦ ((Fᵀ * Aᵀ) *ᵥ b.ofLp) j) (Matrix.of fun _ _ ↦ ‖b‖ ^ 2)

theorem beckAugMatrix_def {m n k : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) (F : Matrix n k ℝ) :
    beckAugMatrix A b F = Matrix.fromBlocks (Fᵀ * Aᵀ * A * F)
      (Matrix.of fun i _ ↦ ((Fᵀ * Aᵀ) *ᵥ b.ofLp) i)
      (Matrix.of fun _ j ↦ ((Fᵀ * Aᵀ) *ᵥ b.ofLp) j) (Matrix.of fun _ _ ↦ ‖b‖ ^ 2) := rfl

theorem beckAugMatrix_isSymm {m n k : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (F : Matrix n k ℝ) :
    (beckAugMatrix A b F).IsSymm := by
  have htl : (Fᵀ * Aᵀ * A * F).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_transpose]; simp [Matrix.mul_assoc]
  ext (i | _) (j | _) <;> simp [beckAugMatrix, htl.apply]

private lemma quadForm_beckAugMatrix {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    [DecidableEq k] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (F : Matrix n k ℝ)
    (w : EuclideanSpace ℝ (k ⊕ Unit)) : quadForm (beckAugMatrix A b F) w =
    ‖(A * F).toEuclideanLin (WithLp.toLp 2 (w.ofLp ∘ Sum.inl)) + w (Sum.inr ()) • b‖ ^ 2 := by
  let y : EuclideanSpace ℝ k := WithLp.toLp 2 (w.ofLp ∘ Sum.inl); let z := w (Sum.inr ())
  have h1 : quadForm (beckAugMatrix A b F) w = y.ofLp ⬝ᵥ (Fᵀ * Aᵀ * A * F) *ᵥ y.ofLp +
      2 * z * (((Fᵀ * Aᵀ) *ᵥ b.ofLp) ⬝ᵥ y.ofLp) + z ^ 2 * ‖b‖ ^ 2 := by
    rw [beckAugMatrix, quadForm_apply]
    simp only [dotProduct, mulVec, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.of_apply, Fintype.sum_unique, PUnit.default_eq_unit, mul_add,
      Finset.sum_add_distrib, Function.comp_apply, y, z]
    rw [show (∑ x : k, w.ofLp (Sum.inl x) * ((∑ x_1 : m, (Fᵀ * Aᵀ) x x_1 * b.ofLp x_1) * z)) =
      z * ∑ x : k, (∑ x_1 : m, (Fᵀ * Aᵀ) x x_1 * b.ofLp x_1) * w.ofLp (Sum.inl x) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring
  rw [h1, norm_add_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right,
    show ‖(A * F).toEuclideanLin y‖ ^ 2 = y.ofLp ⬝ᵥ (Fᵀ * Aᵀ * A * F) *ᵥ y.ofLp from by
      rw [← quadForm_mul_transpose_self, Matrix.transpose_mul, ← Matrix.mul_assoc, quadForm_apply],
    show ⟪(A * F).toEuclideanLin y, b⟫_ℝ = ((Fᵀ * Aᵀ) *ᵥ b.ofLp) ⬝ᵥ y.ofLp from by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      change b.ofLp ⬝ᵥ ((A * F) *ᵥ y.ofLp) = _; rw [dotProduct_mulVec, ← mulVec_transpose,
        Matrix.transpose_mul], mul_pow, sq_abs]; ring

private lemma min_eigenvalue_le_quadForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {w : EuclideanSpace ℝ ι} (hw : ‖w‖ = 1) :
    sInf (Set.range hM.eigenvalues) ≤ quadForm M w := by
  let B := hM.eigenvectorBasis
  have hparseval : ∑ i : ι, ⟪B i, w⟫_ℝ ^ 2 = 1 := by
    have hnorm : ‖B.repr w‖ ^ 2 = 1 := by rw [B.repr.norm_map, hw, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hnorm
    simpa only [B.repr_apply_apply, Real.norm_eq_abs, sq_abs] using hnorm
  have hquad : quadForm M w = ∑ i : ι, hM.eigenvalues i * ⟪B i, w⟫_ℝ ^ 2 := by
    have hMw : M *ᵥ w.ofLp = ∑ i : ι, (⟪B i, w⟫_ℝ * hM.eigenvalues i) • (B i).ofLp := by
      rw [show M *ᵥ w.ofLp = ∑ i : ι, ⟪B i, w⟫_ℝ • (M *ᵥ (B i).ofLp) from by
        conv_lhs => rw [show w = ∑ i : ι, ⟪B i, w⟫_ℝ • B i from by
          simpa only [B.repr_apply_apply] using (B.sum_repr w).symm]
        simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, mulVec_sum, mulVec_smul]]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hM.mulVec_eigenvectorBasis i, smul_smul]
    rw [quadForm_apply, hMw, dotProduct_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dotProduct_smul, smul_eq_mul, show w.ofLp ⬝ᵥ (B i).ofLp = ⟪B i, w⟫_ℝ from by
      rw [← star_trivial (B i).ofLp, ← EuclideanSpace.inner_eq_star_dotProduct]]; ring
  rw [hquad, ← mul_one (sInf (Set.range hM.eigenvalues)), ← hparseval, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
    (csInf_le (Set.Finite.bddBelow (Set.finite_range _)) ⟨i, rfl⟩) (sq_nonneg _)

private lemma exists_unit_quadForm_eq_min_eigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    ∃ w : EuclideanSpace ℝ ι, ‖w‖ = 1 ∧ quadForm M w = sInf (Set.range hM.eigenvalues) := by
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min hM.eigenvalues
  refine ⟨hM.eigenvectorBasis i₀, hM.eigenvectorBasis.orthonormal.1 i₀, ?_⟩
  rw [quadForm_apply, hM.mulVec_eigenvectorBasis i₀, dotProduct_smul, smul_eq_mul,
    dot_self_eq_norm_sq, hM.eigenvectorBasis.orthonormal.1 i₀, one_pow, mul_one]
  exact le_antisymm (le_csInf (Set.range_nonempty _) (by rintro _ ⟨i, rfl⟩; exact hi₀ i))
    (csInf_le (Set.Finite.bddBelow (Set.finite_range _)) ⟨i₀, rfl⟩)

private lemma isometry_of_transpose_mul_self_eq_one {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq k] {F : Matrix n k ℝ} (hF : Fᵀ * F = 1) (t : EuclideanSpace ℝ k) :
    ‖F.toEuclideanLin t‖ = ‖t‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by rw [← quadForm_mul_transpose_self, hF, quadForm_one])

/-- Equivalence between `HasBeckConditionETLS` and Beck et al.'s eigenvalue gap condition
`\eqref{as_etrs}` for any orthonormal kernel basis matrix `F` of a full row-rank matrix `L`. -/
theorem hasBeckConditionETLS_iff_eigenvalue {m n r k : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Fintype r] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) {L : Matrix r n ℝ}
    (hL : Function.Surjective L.toEuclideanLin) {F : Matrix n k ℝ} (hF_orth : Fᵀ * F = 1)
    (hF_ker : LinearMap.range F.toEuclideanLin = LinearMap.ker L.toEuclideanLin) :
    HasBeckConditionETLS A b L ↔
      Fintype.card r = Fintype.card n ∨
        ∃ (_ : Nonempty k),
          sInf (Set.range (isHermitian_iff_isSymm.mpr (beckAugMatrix_isSymm A b F)).eigenvalues) <
            sInf (Set.range (isHermitian_conjTranspose_mul_self (A * F)).eigenvalues) := by
  let M₁ := beckAugMatrix A b F; let M₂ := (A * F)ᴴ * (A * F)
  have hM₁ : M₁.IsHermitian := isHermitian_iff_isSymm.mpr (beckAugMatrix_isSymm A b F)
  have hM₂ : M₂.IsHermitian := isHermitian_conjTranspose_mul_self (A * F)
  have hAF (t : EuclideanSpace ℝ k) :
      A.toEuclideanLin (F.toEuclideanLin t) = (A * F).toEuclideanLin t := by
    ext i; change (A *ᵥ (F *ᵥ t.ofLp)) i = ((A * F) *ᵥ t.ofLp) i; rw [mulVec_mulVec]
  rw [hasBeckConditionETLS_iff]; constructor
  · rintro (hcard | ⟨y, z, hyL, hyz1, hlt⟩); · exact Or.inl hcard
    · by_cases hkne : Nonempty k
      · right; obtain ⟨t₀, rfl⟩ := show y ∈ LinearMap.range F.toEuclideanLin from hF_ker.symm ▸ hyL
        obtain ⟨u₂, hu₂_norm, hu₂_eq⟩ := exists_unit_quadForm_eq_min_eigenvalue hM₂
        have hw₁_norm : ‖WithLp.toLp 2 (Sum.elim t₀.ofLp (fun _ : Unit ↦ -z))‖ = 1 :=
          (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [one_pow, norm_sq_sumElim, neg_sq,
            ← isometry_of_transpose_mul_self_eq_one hF_orth t₀]; exact hyz1)
        have hM₁_le : sInf (Set.range hM₁.eigenvalues) ≤
            ‖A.toEuclideanLin (F.toEuclideanLin t₀) - z • b‖ ^ 2 := by
          have h1 := min_eigenvalue_le_quadForm hM₁ hw₁_norm; rw [quadForm_beckAugMatrix] at h1
          change _ ≤ ‖(A * F).toEuclideanLin t₀ + (-z) • b‖ ^ 2 at h1
          rwa [neg_smul, ← sub_eq_add_neg, ← hAF] at h1
        have hlt' := hlt (F.toEuclideanLin u₂)
          (by rw [← LinearMap.mem_ker, ← hF_ker]; exact LinearMap.mem_range_self _ u₂)
          (by rw [isometry_of_transpose_mul_self_eq_one hF_orth, hu₂_norm, one_pow])
        have hM₂_eq : M₂ = (A * F)ᵀ * (A * F) := rfl
        rw [← hu₂_eq, hM₂_eq, quadForm_mul_transpose_self, ← hAF]; exact ⟨hkne, by linarith⟩
      · left; have hempty : IsEmpty k := not_nonempty_iff.mp hkne
        have hker_bot : LinearMap.ker L.toEuclideanLin = ⊥ := by
          rw [← hF_ker, eq_bot_iff]; rintro _ ⟨t, rfl⟩
          rw [show t = 0 from by ext j; exact hempty.elim j, map_zero, Submodule.mem_bot]
        have hsum := LinearMap.finrank_range_add_finrank_ker L.toEuclideanLin
        rwa [LinearMap.range_eq_top.mpr hL, finrank_top, hker_bot, finrank_bot, add_zero,
          finrank_euclideanSpace, finrank_euclideanSpace] at hsum
  · rintro (hcard | ⟨hkne, heig⟩); · exact Or.inl hcard
    · right; obtain ⟨w₁, hw₁_norm, hw₁_eq⟩ := exists_unit_quadForm_eq_min_eigenvalue hM₁
      let t₀ : EuclideanSpace ℝ k := WithLp.toLp 2 (w₁.ofLp ∘ Sum.inl)
      let z₀ := -(w₁ (Sum.inr ()))
      refine ⟨F.toEuclideanLin t₀, z₀,
        LinearMap.mem_ker.mp (hF_ker ▸ LinearMap.mem_range_self _ t₀), ?_, ?_⟩
      · rw [isometry_of_transpose_mul_self_eq_one hF_orth]
        have hsq := norm_sq_split w₁; rw [hw₁_norm, one_pow] at hsq; simpa [t₀, z₀] using hsq.symm
      · intro u huL hu_norm
        obtain ⟨t, rfl⟩ := show u ∈ LinearMap.range F.toEuclideanLin from hF_ker.symm ▸ huL
        have ht_norm : ‖t‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
          (by simpa [isometry_of_transpose_mul_self_eq_one hF_orth] using hu_norm)
        have hw₁_val : quadForm M₁ w₁ = ‖A.toEuclideanLin (F.toEuclideanLin t₀) - z₀ • b‖ ^ 2 := by
          rw [quadForm_beckAugMatrix, hAF]
          change ‖(A * F).toEuclideanLin t₀ + w₁ (Sum.inr ()) • b‖ ^ 2 = _
          rw [show w₁ (Sum.inr ()) = -z₀ by simp [z₀], neg_smul, ← sub_eq_add_neg]
        have ht_le :
            sInf (Set.range hM₂.eigenvalues) ≤ ‖A.toEuclideanLin (F.toEuclideanLin t)‖ ^ 2 := by
          have h1 := min_eigenvalue_le_quadForm hM₂ ht_norm
          have h2 : quadForm M₂ t = ‖A.toEuclideanLin (F.toEuclideanLin t)‖ ^ 2 := by
            rw [hAF, ← quadForm_mul_transpose_self]; rfl
          exact h1.trans h2.le
        linarith

private lemma exists_orthonormalKernelBasis_of_surjective {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] {L : Matrix r n ℝ} (hL : Function.Surjective L.toEuclideanLin) :
    ∃ (F : Matrix n (Fin (Fintype.card n - Fintype.card r)) ℝ),
      Fᵀ * F = 1 ∧ LinearMap.range F.toEuclideanLin = LinearMap.ker L.toEuclideanLin := by
  let K := LinearMap.ker L.toEuclideanLin
  have hfin : Module.finrank ℝ K = Fintype.card n - Fintype.card r := by
    have hsum := LinearMap.finrank_range_add_finrank_ker L.toEuclideanLin
    rw [LinearMap.range_eq_top.mpr hL, finrank_top, finrank_euclideanSpace,
      finrank_euclideanSpace] at hsum; exact Nat.eq_sub_of_add_eq' hsum
  let B := (stdOrthonormalBasis ℝ K).reindex (finCongr hfin)
  let F : Matrix n (Fin (Fintype.card n - Fintype.card r)) ℝ :=
    Matrix.of fun i j ↦ (B j : EuclideanSpace ℝ n) i
  have hvec (t : EuclideanSpace ℝ (Fin (Fintype.card n - Fintype.card r))) :
      F.toEuclideanLin t = ∑ j, t j • (B j : EuclideanSpace ℝ n) := by
    ext i; change (F *ᵥ t.ofLp) i = (∑ j, t j • (B j : EuclideanSpace ℝ n)).ofLp i
    rw [WithLp.ofLp_sum]; simp only [F, mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  refine ⟨F, ?_, ?_⟩
  · ext j₁ j₂
    rw [Matrix.mul_apply, Matrix.one_apply, ← orthonormal_iff_ite.mp B.orthonormal j₁ j₂]
    change _ = ⟪(B j₁ : EuclideanSpace ℝ n), (B j₂ : EuclideanSpace ℝ n)⟫_ℝ
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · ext y; rw [LinearMap.mem_range, LinearMap.mem_ker]; constructor
    · rintro ⟨t, rfl⟩; rw [hvec]; exact Submodule.sum_mem K fun j _ ↦ Submodule.smul_mem K _ (B j).2
    · intro hyK; refine ⟨WithLp.toLp 2 fun j ↦ ⟪B j, ⟨y, hyK⟩⟫_ℝ, ?_⟩
      rw [hvec]; simpa only [B.repr_apply_apply, Submodule.coe_sum, SetLike.val_smul] using
        congr_arg Subtype.val (B.sum_repr ⟨y, hyK⟩)

/-- **Lemma 4.7**: under full row rank of `L`, `0 < ρ`, and
`HasBeckConditionETLS A b L`, every local minimizer `wStar` of the homogenized `(ETLS)` problem
satisfies `wStar (Sum.inr ()) ≠ 0`. -/
theorem ne_zero_inr_of_isLocalMinOn_etlsHomog {m n r : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Fintype r]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) {L : Matrix r n ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) (hL : Function.Surjective L.toEuclideanLin)
    (hBeck : HasBeckConditionETLS A b L) {wStar : EuclideanSpace ℝ (n ⊕ Unit)}
    (hw_feas : wStar ∈ qq2FeasibleSet (tlsHomogA₁ (n := n)) (etlsHomogA₂ L ρ))
    (hw_min : IsLocalMinOn (quadForm (tlsHomogA₀ A b))
      (qq2FeasibleSet (tlsHomogA₁ (n := n)) (etlsHomogA₂ L ρ)) wStar) :
    wStar (Sum.inr ()) ≠ 0 := by
  classical
  intro hz0; let yStar : EuclideanSpace ℝ n := WithLp.toLp 2 (wStar.ofLp ∘ Sum.inl)
  rw [mem_qq2FeasibleSet_etlsHomog_iff] at hw_feas
  have hyStar_norm : ‖yStar‖ ^ 2 = 1 := by
    have h1 := hw_feas.1; rw [norm_sq_split, hz0] at h1; linarith
  have hyStar_ker : L.toEuclideanLin yStar = 0 := by
    have h2 := hw_feas.2; rw [hz0] at h2
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
  rcases hBeck with hcard | ⟨y₀, z₀, hy₀_ker, hyz₀_norm, hlt⟩
  · have hsum := LinearMap.finrank_range_add_finrank_ker L.toEuclideanLin
    rw [LinearMap.range_eq_top.mpr hL, finrank_top, finrank_euclideanSpace,
      finrank_euclideanSpace, hcard] at hsum
    have hy0 : yStar = 0 := LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
      (hyStar_ker.trans (map_zero _).symm)
    rw [hy0, norm_zero] at hyStar_norm; norm_num at hyStar_norm
  · obtain ⟨F, hF_orth, hF_ker⟩ := exists_orthonormalKernelBasis_of_surjective hL
    let k := Fin (Fintype.card n - Fintype.card r)
    let Ftilde : Matrix (n ⊕ Unit) (k ⊕ Unit) ℝ := Matrix.fromBlocks F 0 0 1
    have hFtilde_orth : Ftildeᵀ * Ftilde = 1 := by
      ext (i | _) (j | _)
      · simpa [Ftilde, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] using
          congr_fun (congr_fun hF_orth i) j
      all_goals simp [Ftilde, Matrix.mul_apply, Fintype.sum_sum_type]
    have hFtilde_norm := isometry_of_transpose_mul_self_eq_one hFtilde_orth
    have hFtilde_inl (u : EuclideanSpace ℝ (k ⊕ Unit)) :
        WithLp.toLp 2 ((Ftilde.toEuclideanLin u).ofLp ∘ Sum.inl) =
          F.toEuclideanLin (WithLp.toLp 2 (u.ofLp ∘ Sum.inl)) := by
      ext i; change (Ftilde *ᵥ u.ofLp) (Sum.inl i) = (F *ᵥ (u.ofLp ∘ Sum.inl)) i
      simp [Ftilde, mulVec, dotProduct, Fintype.sum_sum_type]; rfl
    have hFtilde_feas (u : EuclideanSpace ℝ (k ⊕ Unit))
        (hu : u ∈ qq1FeasibleSet (1 : Matrix _ _ ℝ)) :
        Ftilde.toEuclideanLin u ∈ qq2FeasibleSet (tlsHomogA₁ (n := n)) (etlsHomogA₂ L ρ) := by
      rw [mem_qq1FeasibleSet_iff, quadForm_one] at hu
      rw [mem_qq2FeasibleSet_etlsHomog_iff, hFtilde_norm, hu, hFtilde_inl,
        show L.toEuclideanLin (F.toEuclideanLin _) = 0 from
          LinearMap.mem_ker.mp (hF_ker ▸ LinearMap.mem_range_self _ _),
        norm_zero, zero_pow two_ne_zero, zero_sub, neg_nonpos]
      exact ⟨rfl, mul_nonneg hρ.le (sq_nonneg _)⟩
    have lift_ker {y : EuclideanSpace ℝ n} {z : ℝ} (hyL : L.toEuclideanLin y = 0)
        (hyz : ‖y‖ ^ 2 + z ^ 2 = 1) : ∃ u ∈ qq1FeasibleSet (1 : Matrix _ _ ℝ),
          Ftilde.toEuclideanLin u = WithLp.toLp 2 (Sum.elim y.ofLp (fun _ ↦ z)) := by
      obtain ⟨t, rfl⟩ := show y ∈ LinearMap.range F.toEuclideanLin from hF_ker.symm ▸ hyL
      let u : EuclideanSpace ℝ (k ⊕ Unit) := WithLp.toLp 2 (Sum.elim t.ofLp (fun _ ↦ z))
      have helim : Ftilde.toEuclideanLin u =
          WithLp.toLp 2 (Sum.elim (F.toEuclideanLin t).ofLp (fun _ ↦ z)) := by
        ext (i | _) <;> [exact congr_arg (fun v : EuclideanSpace ℝ n ↦ v i) (hFtilde_inl u);
          (change (Ftilde *ᵥ u.ofLp) (Sum.inr ()) = z; simp [Ftilde, u, mulVec, dotProduct,
            Fintype.sum_sum_type])]
      refine ⟨u, ?_, helim⟩
      rw [mem_qq1FeasibleSet_iff, quadForm_one, ← hFtilde_norm, helim, norm_sq_sumElim]; exact hyz
    have hwStar_eq : WithLp.toLp 2 (Sum.elim yStar.ofLp (fun _ ↦ 0)) = wStar := by
      ext (i | _) <;> [rfl; exact hz0.symm]
    obtain ⟨uStar, huStar_feas, huStar_eq⟩ :=
      lift_ker (z := 0) hyStar_ker (by rw [hyStar_norm]; norm_num)
    rw [hwStar_eq] at huStar_eq; obtain ⟨u₀, hu₀_feas, hu₀_eq⟩ := lift_ker hy₀_ker hyz₀_norm
    have huStar_min : IsLocalMinOn (quadForm (Ftildeᵀ * tlsHomogA₀ A b * Ftilde))
        (qq1FeasibleSet (1 : Matrix _ _ ℝ)) uStar := by
      have htend : Tendsto Ftilde.toEuclideanLin (𝓝[qq1FeasibleSet (1 : Matrix _ _ ℝ)] uStar)
          (𝓝[qq2FeasibleSet (tlsHomogA₁ (n := n)) (etlsHomogA₂ L ρ)] wStar) :=
        tendsto_nhdsWithin_iff.2 ⟨(huStar_eq ▸
            Ftilde.toEuclideanLin.continuous_of_finiteDimensional.tendsto uStar).mono_left
            nhdsWithin_le_nhds, eventually_nhdsWithin_iff.2 (Eventually.of_forall hFtilde_feas)⟩
      filter_upwards [htend.eventually hw_min] with u hu
      change quadForm (Ftildeᵀ * tlsHomogA₀ A b * Ftilde) uStar ≤ _
      rwa [quadForm_conj, quadForm_conj, huStar_eq]
    have hle := (isGlobalMinOn_of_isLocalMinOn_qq1 (isSymm_conj (tlsHomogA₀_isSymm A b))
      Matrix.isSymm_one huStar_feas huStar_min).isMinOn hu₀_feas
    change quadForm (Ftildeᵀ * tlsHomogA₀ A b * Ftilde) uStar ≤ _ at hle
    rw [quadForm_conj, quadForm_conj, huStar_eq, hu₀_eq, quadForm_tlsHomogA₀,
      quadForm_tlsHomogA₀, hz0, zero_smul, sub_zero] at hle
    exact not_lt_of_ge hle (hlt yStar hyStar_ker hyStar_norm)

private lemma charnesCooperInv_mem_etlsFeasibleSet_iff {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] (L : Matrix r n ℝ) (ρ : ℝ) {w : EuclideanSpace ℝ (n ⊕ Unit)}
    (hnorm : ‖w‖ ^ 2 = 1) (hz : w (Sum.inr ()) ≠ 0) :
    charnesCooperInv w ∈ etlsFeasibleSet L ρ ↔
      w ∈ qq2FeasibleSet (tlsHomogA₁ (n := n)) (etlsHomogA₂ L ρ) := by
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · rw [← show charnesCooperInv (-w) = charnesCooperInv w from by
        ext i; simp [charnesCooperInv_apply, neg_div_neg_eq], ← charnesCooper_mem_etlsHomog_iff,
      charnesCooper_charnesCooperInv (by simpa using hnorm) (by simp [hneg]),
      neg_mem_qq2FeasibleSet_iff]
  · rw [← charnesCooper_mem_etlsHomog_iff, charnesCooper_charnesCooperInv hnorm hpos]

private lemma etlsHomog_isStrictLocalMinOn_iff {m n r : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Fintype r] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (L : Matrix r n ℝ)
    (ρ : ℝ) (x : EuclideanSpace ℝ n) :
    IsStrictLocalMinOn (tlsObj A b) (etlsFeasibleSet L ρ) x ↔
      IsStrictLocalMinOn (quadForm (tlsHomogA₀ A b))
        (qq2FeasibleSet (tlsHomogA₁ (n := n)) (etlsHomogA₂ L ρ)) (charnesCooper x) :=
  (pullback_min_iff charnesCooperInv_charnesCooper continuous_charnesCooper
    (continuousAt_charnesCooperInv (charnesCooper_inr_pos x).ne')
    (charnesCooper_mem_etlsHomog_iff L ρ)
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ (Sum.inr ())))
    (charnesCooper_inr_pos x) (fun w ⟨hf, hp⟩ ↦ by
      have hn := ((mem_qq2FeasibleSet_etlsHomog_iff L ρ w).mp hf).1
      exact ⟨(charnesCooperInv_mem_etlsFeasibleSet_iff L ρ hn hp.ne').mpr hf,
        charnesCooper_charnesCooperInv hn hp⟩) (quadForm_tlsHomogA₀_charnesCooper A b)).2

private lemma etlsHomog_not_isMinOn_iff {m n r : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype r] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) {L : Matrix r n ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) (hL : Function.Surjective L.toEuclideanLin) (hBeck : HasBeckConditionETLS A b L)
    {x : EuclideanSpace ℝ n} (hx : x ∈ etlsFeasibleSet L ρ) :
    ¬ IsMinOn (tlsObj A b) (etlsFeasibleSet L ρ) x ↔
      ¬ IsMinOn (quadForm (tlsHomogA₀ A b))
        (qq2FeasibleSet (tlsHomogA₁ (n := n)) (etlsHomogA₂ L ρ)) (charnesCooper x) := by
  refine ⟨fun hnot hmin ↦ hnot fun y hy ↦ by
      have hle := hmin ((charnesCooper_mem_etlsHomog_iff L ρ y).mpr hy)
      change quadForm (tlsHomogA₀ A b) (charnesCooper x) ≤ quadForm (tlsHomogA₀ A b) _ at hle
      rwa [quadForm_tlsHomogA₀_charnesCooper, quadForm_tlsHomogA₀_charnesCooper] at hle,
    fun hnot hmin ↦ hnot fun w hw ↦ ?_⟩
  obtain ⟨wm, hwm_feas, hwm_min⟩ :=
    ((isCompact_sphere (0 : EuclideanSpace ℝ (n ⊕ Unit)) 1).of_isClosed_subset
      (isClosed_qq2FeasibleSet _ _) fun u hu ↦ mem_sphere_zero_iff_norm.mpr
        ((sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
          simpa using ((mem_qq2FeasibleSet_etlsHomog_iff L ρ u).mp hu).1))).exists_isMinOn
      ⟨charnesCooper x, (charnesCooper_mem_etlsHomog_iff L ρ x).mpr hx⟩
      (continuous_quadForm (tlsHomogA₀ A b)).continuousOn
  have hz_ne := ne_zero_inr_of_isLocalMinOn_etlsHomog A b hρ hL hBeck hwm_feas hwm_min.isLocalMinOn
  have hnorm : ‖wm‖ ^ 2 = 1 := ((mem_qq2FeasibleSet_etlsHomog_iff L ρ wm).mp hwm_feas).1
  have h1 := hmin ((charnesCooperInv_mem_etlsFeasibleSet_iff L ρ hnorm hz_ne).mpr hwm_feas)
  change tlsObj A b x ≤ tlsObj A b (charnesCooperInv wm) at h1
  rw [← quadForm_tlsHomogA₀_charnesCooper A b x,
    ← quadForm_tlsHomogA₀_eq_tlsObj_charnesCooperInv A b hnorm hz_ne] at h1
  exact h1.trans (hwm_min hw)

private lemma hasPencilPosDef_etlsHomog {n r : Type*} [Finite n] [DecidableEq n] [Fintype r]
    (L : Matrix r n ℝ) (ρ : ℝ) : HasPencilPosDef (tlsHomogA₁ (n := n)) (etlsHomogA₂ L ρ) := by
  have := Fintype.ofFinite n
  refine ⟨1, 0, posDef_of_quadForm_pos ((tlsHomogA₁_isSymm.smul 1).add
    ((etlsHomogA₂_isSymm L ρ).smul 0)) fun x hx ↦ by
      rw [quadForm_add_matrix, quadForm_smul_matrix, quadForm_smul_matrix, quadForm_tlsHomogA₁,
        one_mul, zero_mul, add_zero]; exact sq_pos_of_pos (norm_pos_iff.mpr hx)⟩

private lemma hasSlaterQQ2_etlsHomog {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r]
    (L : Matrix r n ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    HasSlaterQQ2 (tlsHomogA₁ (n := n)) (etlsHomogA₂ L ρ) := by
  refine ⟨charnesCooper 0, by rw [quadForm_tlsHomogA₁, charnesCooper_norm_sq], ?_⟩
  rw [quadForm_etlsHomogA₂, charnesCooper_norm_sq, charnesCooper_apply_inr,
    show (WithLp.toLp 2 ((charnesCooper (0 : EuclideanSpace ℝ n)).ofLp ∘ Sum.inl) :
      EuclideanSpace ℝ n) = 0 from by ext i; simp [charnesCooper_apply_inl]]
  simp [norm_zero]; linarith

/-- **Charnes–Cooper characterization of strict local non-global minimizers of `(ETLS)`**
(Theorem 4.8): under `0 < ρ`, full row rank of `L`, and `HasBeckConditionETLS A b L`, `x` is
a strict local non-global minimizer of `(ETLS)` iff `charnesCooper x` is one of `(CG-Q)`. -/
theorem isStrictLocalNonGlobalMinOn_etls_iff_charnesCooper {m n r : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Fintype r] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) {L : Matrix r n ℝ}
    {ρ : ℝ} (hρ : 0 < ρ) (hL : Function.Surjective L.toEuclideanLin)
    (hBeck : HasBeckConditionETLS A b L) (x : EuclideanSpace ℝ n) :
    IsStrictLocalNonGlobalMinOn (tlsObj A b) (etlsFeasibleSet L ρ) x ↔
      IsStrictLocalNonGlobalMinOn (quadForm (tlsHomogA₀ A b))
        (qq2FeasibleSet (tlsHomogA₁ (n := n)) (etlsHomogA₂ L ρ)) (charnesCooper x) := by
  rw [isStrictLocalNonGlobalMinOn_iff_not_isMinOn, isStrictLocalNonGlobalMinOn_iff_not_isMinOn,
    etlsHomog_isStrictLocalMinOn_iff]
  exact and_congr_right fun hs ↦ etlsHomog_not_isMinOn_iff A b hρ hL hBeck
    ((etlsHomog_isStrictLocalMinOn_iff A b L ρ x).mpr hs).mem

private lemma etls_card_eq_one_iff {m n r : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype r] (hcard_n : Fintype.card n = 1) (hcard_r : Fintype.card r = 1)
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) {L : Matrix r n ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hL : Function.Surjective L.toEuclideanLin) (x : EuclideanSpace ℝ n) :
    IsStrictLocalNonGlobalMinOn (quadForm (tlsHomogA₀ A b))
        (qq2FeasibleSet (tlsHomogA₁ (n := n)) (etlsHomogA₂ L ρ)) (charnesCooper x) ↔
      charnesCooper x ∈ qq2FeasibleSet (tlsHomogA₁ (n := n)) (etlsHomogA₂ L ρ) ∧
        ∃ α β : ℝ, 0 < β ∧
          (tlsHomogA₀ A b + α • tlsHomogA₁ + β • etlsHomogA₂ L ρ) *ᵥ (charnesCooper x).ofLp = 0 ∧
          quadForm (etlsHomogA₂ L ρ) (charnesCooper x) = 1 ∧
          ¬ (tlsHomogA₀ A b + α • tlsHomogA₁ + β • etlsHomogA₂ L ρ).PosSemidef ∧
          (∀ v : EuclideanSpace ℝ (n ⊕ Unit), v ≠ 0 →
            v.ofLp ⬝ᵥ tlsHomogA₁ *ᵥ (charnesCooper x).ofLp = 0 →
            v.ofLp ⬝ᵥ etlsHomogA₂ L ρ *ᵥ (charnesCooper x).ofLp = 0 →
            0 < v.ofLp ⬝ᵥ (tlsHomogA₀ A b + α • tlsHomogA₁ + β • etlsHomogA₂ L ρ) *ᵥ v.ofLp) := by
  classical
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card n)
  have huniq_n : ∀ j : n, j = i₀ := fun j ↦ Fintype.card_le_one_iff.mp hcard_n.le j i₀
  obtain ⟨r₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card r)
  have huniq_r : ∀ k : r, k = r₀ := fun k ↦ Fintype.card_le_one_iff.mp hcard_r.le k r₀
  let l : ℝ := L r₀ i₀
  have hl_ne : l ≠ 0 := by
    obtain ⟨v₀, hv₀⟩ := hL (WithLp.toLp 2 fun _ : r ↦ 1)
    have h0 := congr_arg (fun z : EuclideanSpace ℝ r ↦ z r₀) hv₀
    change (L *ᵥ v₀.ofLp) r₀ = 1 at h0
    have hsum_n : ∑ j : n, L r₀ j * v₀.ofLp j = l * v₀.ofLp i₀ :=
      Finset.sum_eq_single i₀ (fun j _ hj ↦ absurd (huniq_n j) hj)
        (fun h ↦ absurd (Finset.mem_univ _) h)
    rw [mulVec, dotProduct, hsum_n] at h0
    exact fun hl0 ↦ by rw [hl0, zero_mul] at h0; norm_num at h0
  let A₀ := tlsHomogA₀ A b; let A₁ := tlsHomogA₁ (n := n); let A₂ := etlsHomogA₂ L ρ
  let F := qq2FeasibleSet A₁ A₂; let w := charnesCooper x
  have hA₀s : A₀.IsSymm := tlsHomogA₀_isSymm A b
  have hA₁s : A₁.IsSymm := tlsHomogA₁_isSymm
  have hA₂s : A₂.IsSymm := etlsHomogA₂_isSymm L ρ
  let c1 : EuclideanSpace ℝ (n ⊕ Unit) → ℝ := fun p ↦ p (Sum.inl i₀)
  let c2 : EuclideanSpace ℝ (n ⊕ Unit) → ℝ := fun p ↦ p (Sum.inr ())
  have hsum_n : ∀ f : n → ℝ, ∑ j : n, f j = f i₀ := fun f ↦
    Finset.sum_eq_single i₀ (fun j _ hj ↦ absurd (huniq_n j) hj)
      (fun h ↦ absurd (Finset.mem_univ _) h)
  have hdot_p : ∀ p q : EuclideanSpace ℝ (n ⊕ Unit),
      p.ofLp ⬝ᵥ q.ofLp = c1 p * c1 q + c2 p * c2 q := fun p q ↦ by
    simp only [dotProduct, Fintype.sum_sum_type, hsum_n, Fintype.sum_unique,
      PUnit.default_eq_unit, c1, c2]
  have hqA₁ : ∀ p : EuclideanSpace ℝ (n ⊕ Unit), quadForm A₁ p = c1 p ^ 2 + c2 p ^ 2 := fun p ↦ by
    rw [quadForm_tlsHomogA₁, ← dot_self_eq_norm_sq, hdot_p p p]; ring
  have hqA₂ : ∀ p : EuclideanSpace ℝ (n ⊕ Unit),
      quadForm A₂ p = (1 + l ^ 2) * c1 p ^ 2 + (1 - ρ) * c2 p ^ 2 := fun p ↦ by
    rw [quadForm_etlsHomogA₂]
    have hn1 : ‖WithLp.toLp 2 (p.ofLp ∘ Sum.inl)‖ ^ 2 = c1 p ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, hsum_n]; simp [c1, Real.norm_eq_abs]
    have hn0 : ‖p‖ ^ 2 = c1 p ^ 2 + c2 p ^ 2 := by
      rw [norm_sq_split p, hn1]
    have hn2 : ‖L.toEuclideanLin (WithLp.toLp 2 (p.ofLp ∘ Sum.inl))‖ ^ 2 = l ^ 2 * c1 p ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hsum_r : ∀ f : r → ℝ, ∑ k : r, f k = f r₀ := fun f ↦
        Finset.sum_eq_single r₀ (fun k _ hk ↦ absurd (huniq_r k) hk)
          (fun h ↦ absurd (Finset.mem_univ _) h)
      rw [hsum_r]; change ‖(L *ᵥ (p.ofLp ∘ Sum.inl)) r₀‖ ^ 2 = _
      simp only [mulVec, dotProduct, hsum_n, Function.comp_apply, Real.norm_eq_abs, sq_abs]
      dsimp [l, c1]; ring
    rw [hn0, hn2]; dsimp [c2]; ring
  have hdot_A₁ : ∀ p q : EuclideanSpace ℝ (n ⊕ Unit),
      p.ofLp ⬝ᵥ A₁ *ᵥ q.ofLp = c1 p * c1 q + c2 p * c2 q := fun p q ↦ by
    rw [dot_mulVec_polar hA₁s, hqA₁ (q + p), hqA₁ q, hqA₁ p]; dsimp [c1, c2]; ring
  have hdot_A₂ : ∀ p q : EuclideanSpace ℝ (n ⊕ Unit),
      p.ofLp ⬝ᵥ A₂ *ᵥ q.ofLp = (1 + l ^ 2) * c1 p * c1 q + (1 - ρ) * c2 p * c2 q := fun p q ↦ by
    rw [dot_mulVec_polar hA₂s, hqA₂ (q + p), hqA₂ q, hqA₂ p]; dsimp [c1, c2]; ring
  let w₁ : ℝ := c1 w; let w₂ : ℝ := c2 w
  have hw_norm : w₁ ^ 2 + w₂ ^ 2 = 1 := by
    have h := charnesCooper_norm_sq x; rw [← dot_self_eq_norm_sq, hdot_p w w] at h
    dsimp [w₁, w₂]; linarith
  have hw₂_pos : 0 < w₂ := charnesCooper_inr_pos x
  let u : EuclideanSpace ℝ (n ⊕ Unit) :=
    WithLp.toLp 2 (Sum.elim (fun _ ↦ -w₂) (fun _ ↦ w₁))
  have hu_norm : u.ofLp ⬝ᵥ u.ofLp = 1 := by
    rw [hdot_p]; simp [u, c1, c2]; dsimp [w₁, w₂] at hw_norm; linarith
  have hwu : w.ofLp ⬝ᵥ u.ofLp = 0 := by rw [hdot_p]; simp [u, c1, c2, w₁, w₂]; ring
  have huw₁ : u.ofLp ⬝ᵥ A₁ *ᵥ w.ofLp = 0 := by
    rw [hdot_A₁]; simp [u, c1, c2, w₁, w₂]; ring
  have huw₂_eq : u.ofLp ⬝ᵥ A₂ *ᵥ w.ofLp = -(l ^ 2 + ρ) * w₁ * w₂ := by
    rw [hdot_A₂]; simp [u, c1, c2, w₁, w₂]; ring
  have hdecomp : ∀ p : EuclideanSpace ℝ (n ⊕ Unit),
      p = (w.ofLp ⬝ᵥ p.ofLp) • w + (u.ofLp ⬝ᵥ p.ofLp) • u := fun p ↦ by
    have hw12 : w (Sum.inl i₀) ^ 2 + w (Sum.inr ()) ^ 2 = 1 := hw_norm
    ext (j | _)
    · rw [huniq_n j, hdot_p w p, hdot_p u p]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, u, c1, c2, w₁, w₂]
      change p (Sum.inl i₀) = (w (Sum.inl i₀) * p (Sum.inl i₀) + w (Sum.inr ()) * p (Sum.inr ())) *
        w (Sum.inl i₀) + ((-w (Sum.inr ())) * p (Sum.inl i₀) + w (Sum.inl i₀) * p (Sum.inr ())) *
        (-w (Sum.inr ()))
      linear_combination -p (Sum.inl i₀) * hw12
    · rw [hdot_p w p, hdot_p u p]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, u, c1, c2, w₁, w₂]
      change p (Sum.inr ()) = (w (Sum.inl i₀) * p (Sum.inl i₀) + w (Sum.inr ()) * p (Sum.inr ())) *
        w (Sum.inr ()) + ((-w (Sum.inr ())) * p (Sum.inl i₀) + w (Sum.inl i₀) * p (Sum.inr ())) *
        w (Sum.inl i₀)
      linear_combination -p (Sum.inr ()) * hw12
  have hw₁_ne_of : quadForm A₂ w = 1 → w₁ ≠ 0 := fun hq2 ↦ by
    rw [hqA₂] at hq2
    have hbal : l ^ 2 * w₁ ^ 2 = ρ * w₂ ^ 2 := by
      have : w₁ ^ 2 + w₂ ^ 2 = 1 := hw_norm
      dsimp [w₁, w₂] at hq2 ⊢; linarith
    have hpos : 0 < l ^ 2 * w₁ ^ 2 := hbal.symm ▸ mul_pos hρ (sq_pos_of_pos hw₂_pos)
    intro h0; rw [h0, zero_pow two_ne_zero, mul_zero] at hpos; exact lt_irrefl 0 hpos
  have hssoc_vacuous : quadForm A₂ w = 1 → ∀ α β : ℝ,
      ∀ v : EuclideanSpace ℝ (n ⊕ Unit), v ≠ 0 →
        v.ofLp ⬝ᵥ A₁ *ᵥ w.ofLp = 0 → v.ofLp ⬝ᵥ A₂ *ᵥ w.ofLp = 0 →
        0 < v.ofLp ⬝ᵥ (A₀ + α • A₁ + β • A₂) *ᵥ v.ofLp := fun hq2 _ _ v hvne hv1 hv2 ↦ by
    have hw₁_ne := hw₁_ne_of hq2
    have hwp : w.ofLp ⬝ᵥ v.ofLp = 0 := by
      rw [hdot_p w v, ← hdot_A₁ w v, symm_dot_mulVec hA₁s]; exact hv1
    have hup : u.ofLp ⬝ᵥ v.ofLp = 0 := by
      have hdv : v = (u.ofLp ⬝ᵥ v.ofLp) • u := by
        have := hdecomp v; rw [hwp, zero_smul, zero_add] at this; exact this
      have hv2' : (u.ofLp ⬝ᵥ v.ofLp) * (u.ofLp ⬝ᵥ A₂ *ᵥ w.ofLp) = 0 := by
        calc (u.ofLp ⬝ᵥ v.ofLp) * (u.ofLp ⬝ᵥ A₂ *ᵥ w.ofLp)
            = ((u.ofLp ⬝ᵥ v.ofLp) • u).ofLp ⬝ᵥ A₂ *ᵥ w.ofLp := by
              rw [WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul]
          _ = v.ofLp ⬝ᵥ A₂ *ᵥ w.ofLp := by rw [← hdv]
          _ = 0 := hv2
      have huw₂_ne : u.ofLp ⬝ᵥ A₂ *ᵥ w.ofLp ≠ 0 := by
        rw [huw₂_eq]
        exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (by positivity)) hw₁_ne) hw₂_pos.ne'
      exact (mul_eq_zero.mp hv2').resolve_right huw₂_ne
    exfalso; apply hvne; rw [hdecomp v, hwp, hup, zero_smul, zero_smul, add_zero]
  constructor
  · intro hw_smin
    have hw_feas : w ∈ F := hw_smin.1.mem
    have hq2 : quadForm A₂ w = 1 :=
      eq_one_of_isLocalNonGlobalMinOn_qq2 hA₀s hA₁s hw_smin.isLocalNonGlobalMinOn
    have hw₁_ne := hw₁_ne_of hq2
    have huw₂_ne : u.ofLp ⬝ᵥ A₂ *ᵥ w.ofLp ≠ 0 := by
      rw [huw₂_eq]
      exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (by positivity)) hw₁_ne) hw₂_pos.ne'
    let β : ℝ := -(u.ofLp ⬝ᵥ A₀ *ᵥ w.ofLp) / (u.ofLp ⬝ᵥ A₂ *ᵥ w.ofLp)
    let α : ℝ := -(w.ofLp ⬝ᵥ A₀ *ᵥ w.ofLp) - β
    let G : Matrix (n ⊕ Unit) (n ⊕ Unit) ℝ := A₀ + α • A₁ + β • A₂
    have hGs : G.IsSymm := (hA₀s.add (hA₁s.smul α)).add (hA₂s.smul β)
    have hgrad : G *ᵥ w.ofLp = 0 := by
      have hwG : w.ofLp ⬝ᵥ G *ᵥ w.ofLp = 0 := by
        simp only [G, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
          ← quadForm_apply, hq2, mul_one]
        have hq1 : quadForm A₁ w = 1 := hw_feas.1
        rw [hq1]; dsimp [α]; ring
      have huG : u.ofLp ⬝ᵥ G *ᵥ w.ofLp = 0 := by
        simp only [G, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
          huw₁, mul_zero, add_zero]
        dsimp [β]; field_simp [huw₂_ne]; ring
      exact dotProduct_self_eq_zero.mp (by
        let gp : EuclideanSpace ℝ (n ⊕ Unit) := WithLp.toLp 2 (G *ᵥ w.ofLp)
        have hgp := hdecomp gp
        have h1 : w.ofLp ⬝ᵥ gp.ofLp = 0 := hwG
        have h2 : u.ofLp ⬝ᵥ gp.ofLp = 0 := huG
        rw [h1, h2, zero_smul, zero_smul, add_zero] at hgp
        change gp.ofLp ⬝ᵥ gp.ofLp = 0
        rw [hgp]; simp)
    have hdecomp_G : ∀ p : EuclideanSpace ℝ (n ⊕ Unit),
        quadForm G p = (u.ofLp ⬝ᵥ p.ofLp) ^ 2 * quadForm G u := fun p ↦ by
      have h1 : quadForm G w = 0 := by rw [quadForm_apply, hgrad, dotProduct_zero]
      conv_lhs => rw [hdecomp p]
      rw [quadForm_add hGs, quadForm_smul, quadForm_smul, h1, mul_zero, zero_add]
      have h3 : ((u.ofLp ⬝ᵥ p.ofLp) • u).ofLp ⬝ᵥ G *ᵥ ((w.ofLp ⬝ᵥ p.ofLp) • w).ofLp = 0 := by
        rw [WithLp.ofLp_smul, WithLp.ofLp_smul, mulVec_smul, smul_dotProduct, dotProduct_smul,
          smul_eq_mul, smul_eq_mul, hgrad, dotProduct_zero, mul_zero, mul_zero]
      rw [h3]; ring
    have hobj_diff : ∀ p : EuclideanSpace ℝ (n ⊕ Unit), quadForm A₁ p = 1 →
        quadForm A₀ p - quadForm A₀ w = quadForm G p + β * (1 - quadForm A₂ p) := fun p hp1 ↦ by
      have hwG : quadForm G w = 0 := by rw [quadForm_apply, hgrad, dotProduct_zero]
      have hG_eq : ∀ q, quadForm G q = quadForm A₀ q + α * quadForm A₁ q + β * quadForm A₂ q :=
        fun q ↦ by simp only [G, quadForm_add_matrix, quadForm_smul_matrix]
      rw [hG_eq p]; have hw0 := hG_eq w; rw [hwG, hw_feas.1, hq2, mul_one, mul_one] at hw0
      rw [hp1]; linarith
    let sgn : ℝ := if u.ofLp ⬝ᵥ A₂ *ᵥ w.ofLp < 0 then 1 else -1
    let u' : EuclideanSpace ℝ (n ⊕ Unit) := sgn • u
    have hsgn2 : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
    have hu'_dot : u'.ofLp ⬝ᵥ A₂ *ᵥ w.ofLp < 0 := by
      rw [WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul]; dsimp [sgn]; split_ifs with hneg
      · linarith
      · have hpos : 0 < u.ofLp ⬝ᵥ A₂ *ᵥ w.ofLp :=
          lt_of_le_of_ne (not_lt.mp hneg) huw₂_ne.symm
        linarith
    let γ : ℝ → EuclideanSpace ℝ (n ⊕ Unit) :=
      fun t ↦ (Real.sqrt (1 + t ^ 2))⁻¹ • (w + t • u')
    have hγ_tend : Tendsto γ (𝓝 0) (𝓝 w) := by
      have h1 : Tendsto (fun t : ℝ ↦ (Real.sqrt (1 + t ^ 2))⁻¹) (𝓝 0) (𝓝 1) := by
        have hc : Continuous (fun t : ℝ ↦ (Real.sqrt (1 + t ^ 2))⁻¹) :=
          (Real.continuous_sqrt.comp (by fun_prop)).inv₀
            fun t ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
        simpa using hc.tendsto 0
      have h2 : Tendsto (fun t : ℝ ↦ w + t • u') (𝓝 0) (𝓝 w) := by
        have hc : Continuous (fun t : ℝ ↦ w + t • u') := by fun_prop
        simpa using hc.tendsto 0
      simpa [γ] using h1.smul h2
    have hγ_A1 : ∀ t : ℝ, quadForm A₁ (γ t) = 1 := fun t ↦ by
      have hden : 0 < 1 + t ^ 2 := by positivity
      have hqu : quadForm A₁ u' = 1 := by
        rw [quadForm_smul, hsgn2, one_mul, hqA₁ u]; dsimp [u, c1, c2]; linarith [hw_norm]
      have htuw : (t • u').ofLp ⬝ᵥ A₁ *ᵥ w.ofLp = 0 := by
        rw [WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul, WithLp.ofLp_smul, smul_dotProduct,
          smul_eq_mul, huw₁, mul_zero, mul_zero]
      rw [quadForm_smul, inv_pow, Real.sq_sqrt hden.le, quadForm_add hA₁s, quadForm_smul,
        hw_feas.1, hqu, htuw, mul_zero, add_zero]
      field_simp [hden.ne']
    have hγ_A2 : ∀ t : ℝ, quadForm A₂ (γ t) =
        (1 + 2 * t * (u'.ofLp ⬝ᵥ A₂ *ᵥ w.ofLp) + t ^ 2 * quadForm A₂ u') / (1 + t ^ 2) :=
      fun t ↦ by
        have hden : 0 < 1 + t ^ 2 := by positivity
        rw [quadForm_smul, inv_pow, Real.sq_sqrt hden.le, quadForm_add hA₂s, quadForm_smul, hq2,
          WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul]
        field_simp [hden.ne']
    have hγ_feas : ∀ᶠ t : ℝ in 𝓝[>] 0, γ t ∈ F := by
      have hbound : 0 < -2 * (u'.ofLp ⬝ᵥ A₂ *ᵥ w.ofLp) / (|quadForm A₂ u' - 1| + 1) :=
        div_pos (by linarith) (by positivity)
      filter_upwards [Ioo_mem_nhdsGT hbound] with t ht
      refine ⟨hγ_A1 t, ?_⟩
      rw [hγ_A2 t, div_le_one (by positivity)]
      have h1 : t * (quadForm A₂ u' - 1) ≤ -2 * (u'.ofLp ⬝ᵥ A₂ *ᵥ w.ofLp) := by
        have hle1 : t * |quadForm A₂ u' - 1| ≤ -2 * (u'.ofLp ⬝ᵥ A₂ *ᵥ w.ofLp) := by
          have h := (lt_div_iff₀ (by positivity : 0 < |quadForm A₂ u' - 1| + 1)).mp ht.2
          nlinarith [ht.1]
        nlinarith [le_abs_self (quadForm A₂ u' - 1), ht.1]
      nlinarith [ht.1]
    have hγ_local : ∀ᶠ t : ℝ in 𝓝[>] 0, quadForm A₀ w ≤ quadForm A₀ (γ t) :=
      ((tendsto_nhdsWithin_iff.mpr ⟨hγ_tend.mono_left nhdsWithin_le_nhds, hγ_feas⟩).eventually
        hw_smin.1.isLocalMinOn)
    have hγ_eval : ∀ t : ℝ, quadForm A₀ (γ t) - quadForm A₀ w =
        t * (-2 * β * (u'.ofLp ⬝ᵥ A₂ *ᵥ w.ofLp) +
          t * (quadForm G u' - β * (quadForm A₂ u' - 1))) / (1 + t ^ 2) := fun t ↦ by
      rw [hobj_diff (γ t) (hγ_A1 t), hγ_A2 t, quadForm_smul, inv_pow,
        Real.sq_sqrt (by positivity : 0 ≤ 1 + t ^ 2), quadForm_add hGs, quadForm_smul,
        show quadForm G w = 0 from by rw [quadForm_apply, hgrad, dotProduct_zero],
        show (t • u').ofLp ⬝ᵥ G *ᵥ w.ofLp = 0 from by
          rw [WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul, hgrad, dotProduct_zero, mul_zero]]
      field_simp [(by positivity : 1 + t ^ 2 ≠ 0)]; ring
    have hβ_nn : 0 ≤ β := by
      by_contra hneg; push Not at hneg
      let c := -2 * β * (u'.ofLp ⬝ᵥ A₂ *ᵥ w.ofLp)
      let d := quadForm G u' - β * (quadForm A₂ u' - 1)
      have hc_neg : c < 0 := by dsimp [c]; nlinarith [hu'_dot]
      obtain ⟨δ, hδ_pos, hδ⟩ :=
        Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hγ_local)
      set t := min (δ / 2) ((-c) / (2 * (|d| + 1)))
      have ht_pos : 0 < t := lt_min (half_pos hδ_pos) (div_pos (neg_pos.mpr hc_neg) (by positivity))
      have hdist : dist t 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
      have hle := hδ hdist ht_pos
      have hev := hγ_eval t
      have htd : t * d < -c := by
        have h1 : t * |d| ≤ (-c) / 2 := by
          have ht_le : t ≤ (-c) / (2 * (|d| + 1)) := min_le_right _ _
          have h := (le_div_iff₀ (by positivity : 0 < 2 * (|d| + 1))).mp ht_le
          have h2 : t * |d| ≤ t * (|d| + 1) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ht_pos.le
          linarith only [h, h2]
        have h2 : t * d ≤ t * |d| := mul_le_mul_of_nonneg_left (le_abs_self d) ht_pos.le
        linarith only [h1, h2, hc_neg]
      have hnum : t * (c + t * d) < 0 := mul_neg_of_pos_of_neg ht_pos (by linarith)
      have hneg' := div_neg_of_neg_of_pos hnum (by positivity : 0 < 1 + t ^ 2)
      change quadForm A₀ (γ t) - quadForm A₀ w = t * (c + t * d) / (1 + t ^ 2) at hev
      linarith
    have hnot_psd : ¬ G.PosSemidef := by
      intro hpsd
      obtain ⟨q, hq_feas, hq_lt⟩ := hw_smin.2
      have h0 := hobj_diff q hq_feas.1
      have hGp := quadForm_nonneg_of_posSemidef hpsd q
      have hrem : 0 ≤ β * (1 - quadForm A₂ q) := mul_nonneg hβ_nn (by linarith [hq_feas.2])
      linarith
    have hGu_neg : quadForm G u < 0 := by
      by_contra hge; push Not at hge
      apply hnot_psd
      refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hGs) fun p ↦ ?_
      rw [star_trivial, ← quadForm_apply, hdecomp_G (WithLp.toLp 2 p)]
      exact mul_nonneg (sq_nonneg _) hge
    have hGu'_neg : quadForm G u' < 0 := by
      rwa [quadForm_smul, hsgn2, one_mul]
    have hβ_pos : 0 < β := by
      refine lt_of_le_of_ne hβ_nn (fun h0 ↦ ?_)
      obtain ⟨δ, hδ_pos, hδ⟩ :=
        Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hγ_local)
      have hle := hδ (by
        rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]
        exact half_lt_self hδ_pos) (half_pos hδ_pos)
      have hev := hγ_eval (δ / 2)
      rw [← h0] at hev
      have hneg' : (δ / 2) * (-2 * 0 * (u'.ofLp ⬝ᵥ A₂ *ᵥ w.ofLp) +
          (δ / 2) * (quadForm G u' - 0 * (quadForm A₂ u' - 1))) / (1 + (δ / 2) ^ 2) < 0 := by
        refine div_neg_of_neg_of_pos ?_ (by positivity)
        nlinarith [sq_pos_of_pos (half_pos hδ_pos), hGu'_neg]
      linarith
    exact ⟨hw_feas, α, β, hβ_pos, hgrad, hq2, hnot_psd, hssoc_vacuous hq2 α β⟩
  · rintro ⟨hw_feas, α, β, hβ_pos, hgrad, hq2, hnot_psd, _⟩
    let G : Matrix (n ⊕ Unit) (n ⊕ Unit) ℝ := A₀ + α • A₁ + β • A₂
    have hGs : G.IsSymm := (hA₀s.add (hA₁s.smul α)).add (hA₂s.smul β)
    have hdecomp_G : ∀ p : EuclideanSpace ℝ (n ⊕ Unit),
        quadForm G p = (u.ofLp ⬝ᵥ p.ofLp) ^ 2 * quadForm G u := fun p ↦ by
      have h1 : quadForm G w = 0 := by rw [quadForm_apply, hgrad, dotProduct_zero]
      conv_lhs => rw [hdecomp p]
      rw [quadForm_add hGs, quadForm_smul, quadForm_smul, h1, mul_zero, zero_add]
      have h3 : ((u.ofLp ⬝ᵥ p.ofLp) • u).ofLp ⬝ᵥ G *ᵥ ((w.ofLp ⬝ᵥ p.ofLp) • w).ofLp = 0 := by
        rw [WithLp.ofLp_smul, WithLp.ofLp_smul, mulVec_smul, smul_dotProduct, dotProduct_smul,
          smul_eq_mul, smul_eq_mul, hgrad, dotProduct_zero, mul_zero, mul_zero]
      rw [h3]; ring
    have hGu_neg : quadForm G u < 0 := by
      by_contra hge; push Not at hge
      apply hnot_psd
      refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hGs) fun p ↦ ?_
      rw [star_trivial, ← quadForm_apply, hdecomp_G (WithLp.toLp 2 p)]
      exact mul_nonneg (sq_nonneg _) hge
    have hobj_diff : ∀ p : EuclideanSpace ℝ (n ⊕ Unit), quadForm A₁ p = 1 →
        quadForm A₀ p - quadForm A₀ w = quadForm G p + β * (1 - quadForm A₂ p) := fun p hp1 ↦ by
      have hwG : quadForm G w = 0 := by rw [quadForm_apply, hgrad, dotProduct_zero]
      have hG_eq : ∀ q, quadForm G q = quadForm A₀ q + α * quadForm A₁ q + β * quadForm A₂ q :=
        fun q ↦ by simp only [G, quadForm_add_matrix, quadForm_smul_matrix]
      rw [hG_eq p]; have hw0 := hG_eq w; rw [hwG, hw_feas.1, hq2, mul_one, mul_one] at hw0
      rw [hp1]; linarith
    have hw₁_ne := hw₁_ne_of hq2
    have hwu₂_ne : w.ofLp ⬝ᵥ A₂ *ᵥ u.ofLp ≠ 0 := by
      rw [symm_dot_mulVec hA₂s, huw₂_eq]
      exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (by positivity)) hw₁_ne) hw₂_pos.ne'
    let m1 : ℝ := |w.ofLp ⬝ᵥ A₂ *ᵥ u.ofLp|
    have hm1_pos : 0 < m1 := abs_pos.mpr hwu₂_ne
    let δ : ℝ := min (1 / 4) (min (m1 / (2 * (|1 - quadForm A₂ u| + 1)))
      (β * m1 / (4 * (|quadForm G u| + 1))))
    have hδ_pos : 0 < δ := lt_min (by norm_num)
      (lt_min (div_pos hm1_pos (by positivity)) (div_pos (mul_pos hβ_pos hm1_pos) (by positivity)))
    have hstrict : IsStrictLocalMinOn (quadForm A₀) F w := by
      refine ⟨hw_feas, Metric.eventually_nhds_iff.mpr ⟨δ, hδ_pos, fun p hp hp_feas hp_ne ↦ ?_⟩⟩
      let a := w.ofLp ⬝ᵥ p.ofLp
      let c := u.ofLp ⬝ᵥ p.ofLp
      have hnorm_w : ‖w‖ = 1 :=
        (sq_eq_sq₀ (norm_nonneg w) zero_le_one).mp (by
          rw [one_pow, ← dot_self_eq_norm_sq, hdot_p]; dsimp [w₁, w₂] at hw_norm; linarith)
      have hnorm_u : ‖u‖ = 1 :=
        (sq_eq_sq₀ (norm_nonneg u) zero_le_one).mp (by
          rw [one_pow, ← dot_self_eq_norm_sq]; exact hu_norm)
      have ha_diff : |a - 1| < δ := by
        have h1 : a - 1 = w.ofLp ⬝ᵥ (p - w).ofLp := by
          rw [WithLp.ofLp_sub, dotProduct_sub]; dsimp [a]
          rw [dot_self_eq_norm_sq w, hnorm_w, one_pow]
        have hin : |w.ofLp ⬝ᵥ (p - w).ofLp| ≤ ‖w‖ * ‖p - w‖ := by
          simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
            abs_real_inner_le_norm w (p - w)
        rw [h1]; exact hin.trans_lt (by rw [hnorm_w, one_mul, ← dist_eq_norm]; exact hp)
      have ha_gt : 3 / 4 < a := by
        have := (abs_lt.mp ha_diff).1
        linarith [show δ ≤ 1 / 4 from min_le_left _ _]
      have hc_lt : |c| < δ := by
        have h1 : c = u.ofLp ⬝ᵥ (p - w).ofLp := by
          rw [WithLp.ofLp_sub, dotProduct_sub]; dsimp [c]
          rw [dotProduct_comm u.ofLp w.ofLp, hwu, sub_zero]
        have hin : |u.ofLp ⬝ᵥ (p - w).ofLp| ≤ ‖u‖ * ‖p - w‖ := by
          simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
            abs_real_inner_le_norm u (p - w)
        rw [h1]; exact hin.trans_lt (by rw [hnorm_u, one_mul, ← dist_eq_norm]; exact hp)
      have ha2c2 : a ^ 2 + c ^ 2 = 1 := by
        have h1 : p.ofLp ⬝ᵥ p.ofLp = 1 := by
          have := hp_feas.1; rwa [quadForm_tlsHomogA₁, ← dot_self_eq_norm_sq] at this
        conv_lhs at h1 => rw [hdecomp p]
        simp only [WithLp.ofLp_add, WithLp.ofLp_smul, add_dotProduct, dotProduct_add,
          smul_dotProduct, dotProduct_smul, smul_eq_mul] at h1
        have hww : w.ofLp ⬝ᵥ w.ofLp = 1 := by
          rw [hdot_p]; dsimp [w₁, w₂] at hw_norm; linarith
        rw [hww, hu_norm, dotProduct_comm u.ofLp w.ofLp, hwu] at h1
        linarith
      have hc_ne : c ≠ 0 := by
        intro hc0; rw [hc0, zero_pow two_ne_zero, add_zero] at ha2c2
        have ha1 : a = 1 := (sq_eq_one_iff.mp ha2c2).resolve_right (by linarith)
        apply hp_ne
        rw [hdecomp p, show w.ofLp ⬝ᵥ p.ofLp = 1 from ha1,
          show u.ofLp ⬝ᵥ p.ofLp = 0 from hc0, one_smul, zero_smul, add_zero]
      have hA2p : 1 - quadForm A₂ p =
          -2 * a * c * (w.ofLp ⬝ᵥ A₂ *ᵥ u.ofLp) + c ^ 2 * (1 - quadForm A₂ u) := by
        have hqp : quadForm A₂ p = a ^ 2 * quadForm A₂ w + 2 * a * c * (w.ofLp ⬝ᵥ A₂ *ᵥ u.ofLp) +
            c ^ 2 * quadForm A₂ u := by
          conv_lhs => rw [hdecomp p]
          rw [quadForm_add hA₂s, quadForm_smul, quadForm_smul,
            show (c • u).ofLp ⬝ᵥ A₂ *ᵥ (a • w).ofLp = a * c * (w.ofLp ⬝ᵥ A₂ *ᵥ u.ofLp) from by
              rw [WithLp.ofLp_smul, WithLp.ofLp_smul, mulVec_smul, smul_dotProduct, dotProduct_smul,
                smul_eq_mul, smul_eq_mul, symm_dot_mulVec hA₂s]; ring]
          ring
        rw [hqp, hq2]; linear_combination -ha2c2
      have hq_nn : 0 ≤ 1 - quadForm A₂ p := by linarith [hp_feas.2]
      have hquad_bound : |c| * |1 - quadForm A₂ u| ≤ m1 / 2 := by
        have h1 : δ ≤ m1 / (2 * (|1 - quadForm A₂ u| + 1)) :=
          (min_le_right _ _).trans (min_le_left _ _)
        have h2 : δ * (|1 - quadForm A₂ u| + 1) ≤ m1 / 2 := by
          have h := (le_div_iff₀ (by positivity : 0 < 2 * (|1 - quadForm A₂ u| + 1))).mp h1
          linarith only [h]
        calc |c| * |1 - quadForm A₂ u|
            ≤ δ * |1 - quadForm A₂ u| :=
              mul_le_mul_of_nonneg_right hc_lt.le (abs_nonneg _)
          _ ≤ δ * (|1 - quadForm A₂ u| + 1) :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ_pos.le
          _ ≤ m1 / 2 := h2
      have hlin_pos : 0 < -c * (w.ofLp ⬝ᵥ A₂ *ᵥ u.ofLp) := by
        by_contra hle; push Not at hle
        have h0 : 0 ≤ c * (w.ofLp ⬝ᵥ A₂ *ᵥ u.ofLp) := by linarith only [hle]
        have habs_prod : |c| * m1 = c * (w.ofLp ⬝ᵥ A₂ *ᵥ u.ofLp) := by
          rw [← abs_mul, abs_of_nonneg h0]
        have h1 : (3 / 2) * (|c| * m1) ≤ 2 * a * (c * (w.ofLp ⬝ᵥ A₂ *ᵥ u.ofLp)) := by
          rw [← habs_prod]
          exact mul_le_mul_of_nonneg_right (by linarith only [ha_gt])
            (mul_nonneg (abs_nonneg c) hm1_pos.le)
        have h2 : c ^ 2 * (1 - quadForm A₂ u) ≤ |c| * (m1 / 2) := by
          calc c ^ 2 * (1 - quadForm A₂ u) ≤ |c| ^ 2 * |1 - quadForm A₂ u| := by
                rw [sq_abs]; exact mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)
            _ = |c| * (|c| * |1 - quadForm A₂ u|) := by ring
            _ ≤ |c| * (m1 / 2) := mul_le_mul_of_nonneg_left hquad_bound (abs_nonneg c)
        have hcm_pos : 0 < |c| * m1 := mul_pos (abs_pos.mpr hc_ne) hm1_pos
        linarith only [hq_nn, hA2p, h1, h2, hcm_pos]
      have hq_lb : m1 * |c| ≤ 1 - quadForm A₂ p := by
        have habs_prod : |c| * m1 = -c * (w.ofLp ⬝ᵥ A₂ *ᵥ u.ofLp) := by
          rw [← abs_neg c, ← abs_mul, abs_of_pos hlin_pos]
        have h1 : (3 / 2) * (m1 * |c|) ≤ 2 * a * (-c * (w.ofLp ⬝ᵥ A₂ *ᵥ u.ofLp)) := by
          rw [mul_comm m1 |c|, habs_prod]
          exact mul_le_mul_of_nonneg_right (by linarith only [ha_gt]) hlin_pos.le
        have h2 : -(c ^ 2 * (1 - quadForm A₂ u)) ≤ |c| * (m1 / 2) := by
          calc -(c ^ 2 * (1 - quadForm A₂ u)) ≤ |c ^ 2 * (1 - quadForm A₂ u)| := neg_le_abs _
            _ = |c| * (|c| * |1 - quadForm A₂ u|) := by rw [abs_mul, abs_pow]; ring
            _ ≤ |c| * (m1 / 2) := mul_le_mul_of_nonneg_left hquad_bound (abs_nonneg c)
        linarith only [hA2p, h1, h2]
      have hGu_bound : |c| * |quadForm G u| ≤ β * m1 / 4 := by
        have h1 : δ ≤ β * m1 / (4 * (|quadForm G u| + 1)) :=
          (min_le_right _ _).trans (min_le_right _ _)
        have h2 : δ * (|quadForm G u| + 1) ≤ β * m1 / 4 := by
          have h := (le_div_iff₀ (by positivity : 0 < 4 * (|quadForm G u| + 1))).mp h1
          linarith only [h]
        calc |c| * |quadForm G u|
            ≤ δ * |quadForm G u| := mul_le_mul_of_nonneg_right hc_lt.le (abs_nonneg _)
          _ ≤ δ * (|quadForm G u| + 1) :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ_pos.le
          _ ≤ β * m1 / 4 := h2
      have hGp_lb : -(β * m1 / 4) * |c| ≤ quadForm G p := by
        rw [hdecomp_G p]
        have h1 : -(c ^ 2 * quadForm G u) ≤ |c| * (β * m1 / 4) := by
          calc -(c ^ 2 * quadForm G u) ≤ |c ^ 2 * quadForm G u| := neg_le_abs _
            _ = |c| * (|c| * |quadForm G u|) := by rw [abs_mul, abs_pow]; ring
            _ ≤ |c| * (β * m1 / 4) := mul_le_mul_of_nonneg_left hGu_bound (abs_nonneg c)
        calc -(β * m1 / 4) * |c| = -(|c| * (β * m1 / 4)) := by ring
          _ ≤ -(-(c ^ 2 * quadForm G u)) := neg_le_neg h1
          _ = (u.ofLp ⬝ᵥ p.ofLp) ^ 2 * quadForm G u := by dsimp [c]; ring
      have hpos_diff : 0 < quadForm A₀ p - quadForm A₀ w := by
        rw [hobj_diff p hp_feas.1]
        have hβ_lb : β * (m1 * |c|) ≤ β * (1 - quadForm A₂ p) :=
          mul_le_mul_of_nonneg_left hq_lb hβ_pos.le
        have hterm : 0 < β * m1 * |c| :=
          mul_pos (mul_pos hβ_pos hm1_pos) (abs_pos.mpr hc_ne)
        linarith only [hGp_lb, hβ_lb, hterm]
      linarith
    refine ⟨hstrict, ?_⟩
    let w' : EuclideanSpace ℝ (n ⊕ Unit) :=
      WithLp.toLp 2 (Sum.elim (fun _ ↦ -w₁) (fun _ ↦ w₂))
    have hw'1 : quadForm A₁ w' = 1 := by
      rw [hqA₁]; simp only [w', c1, c2, Sum.elim_inl, Sum.elim_inr, neg_sq]; exact hw_norm
    have hw'2 : quadForm A₂ w' = 1 := by
      rw [hqA₂]; simp only [w', c1, c2, Sum.elim_inl, Sum.elim_inr, neg_sq]
      rwa [hqA₂] at hq2
    have huw' : u.ofLp ⬝ᵥ w'.ofLp = 2 * w₁ * w₂ := by
      rw [hdot_p]; simp [u, w', c1, c2]; ring
    have hlt_w' : quadForm A₀ w' < quadForm A₀ w := by
      have h1 := hobj_diff w' hw'1
      rw [hw'2, sub_self, mul_zero, add_zero, hdecomp_G w', huw'] at h1
      have hpos : 0 < (2 * w₁ * w₂) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero
        (mul_ne_zero two_ne_zero hw₁_ne) hw₂_pos.ne')
      linarith [mul_neg_of_pos_of_neg hpos hGu_neg]
    exact ⟨w', ⟨hw'1, hw'2.le⟩, hlt_w'⟩

/-- **Explicit KKT, indefiniteness, and second-order optimality condition for `(ETLS)`**
(Theorem 4.8): under `0 < ρ`, full row rank of `L`, and `HasBeckConditionETLS A b L`, `x` is
a strict local non-global minimizer of `tlsObj A b` on `etlsFeasibleSet L ρ` iff
`x ∈ etlsFeasibleSet L ρ` and multipliers `α : ℝ`, `0 < β` satisfy stationarity at
`charnesCooper x`, `‖L.toEuclideanLin x‖ ^ 2 = ρ`, indefiniteness, and strict second-order
positivity on `{v | vᵀ A₁ x* = 0 ∧ vᵀ A₂ x* = 0}`. -/
theorem isStrictLocalNonGlobalMinOn_etls_iff {m n r : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Fintype r]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) {L : Matrix r n ℝ}
    {ρ : ℝ} (hρ : 0 < ρ) (hL : Function.Surjective L.toEuclideanLin)
    (hBeck : HasBeckConditionETLS A b L) (x : EuclideanSpace ℝ n) :
    IsStrictLocalNonGlobalMinOn (tlsObj A b) (etlsFeasibleSet L ρ) x ↔
      x ∈ etlsFeasibleSet L ρ ∧ ∃ α β : ℝ, 0 < β ∧
        (tlsHomogA₀ A b + α • tlsHomogA₁ + β • etlsHomogA₂ L ρ) *ᵥ (charnesCooper x).ofLp = 0 ∧
        ‖L.toEuclideanLin x‖ ^ 2 = ρ ∧
        ¬ (tlsHomogA₀ A b + α • tlsHomogA₁ + β • etlsHomogA₂ L ρ).PosSemidef ∧
        (∀ v : EuclideanSpace ℝ (n ⊕ Unit), v ≠ 0 →
          v.ofLp ⬝ᵥ tlsHomogA₁ *ᵥ (charnesCooper x).ofLp = 0 →
          v.ofLp ⬝ᵥ etlsHomogA₂ L ρ *ᵥ (charnesCooper x).ofLp = 0 →
          0 < v.ofLp ⬝ᵥ (tlsHomogA₀ A b + α • tlsHomogA₁ + β • etlsHomogA₂ L ρ) *ᵥ v.ofLp) := by
  have hact_iff :
      quadForm (etlsHomogA₂ L ρ) (charnesCooper x) = 1 ↔ ‖L.toEuclideanLin x‖ ^ 2 = ρ := by
    have hden : 0 < ‖x‖ ^ 2 + 1 := by positivity
    rw [quadForm_etlsHomogA₂, charnesCooper_norm_sq, show WithLp.toLp 2
        ((charnesCooper x).ofLp ∘ Sum.inl) = (Real.sqrt (‖x‖ ^ 2 + 1))⁻¹ • x from by
        ext i; simp [charnesCooper_apply_inl, div_eq_inv_mul, mul_comm],
      charnesCooper_apply_inr, map_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (by positivity)), mul_pow, inv_pow, one_div, inv_pow,
      Real.sq_sqrt hden.le]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; ring⟩
    have : (‖x‖ ^ 2 + 1)⁻¹ * (‖L.toEuclideanLin x‖ ^ 2 - ρ) = 0 := by linarith
    linarith [(mul_eq_zero.mp this).resolve_left (inv_ne_zero hden.ne')]
  by_cases hn : 2 ≤ Fintype.card n
  · have hn' : 3 ≤ Fintype.card (n ⊕ Unit) := by simp; omega
    rw [isStrictLocalNonGlobalMinOn_etls_iff_charnesCooper A b hρ hL hBeck x,
      isStrictLocalNonGlobalMinOn_qq2_iff hn' (tlsHomogA₀_isSymm A b) tlsHomogA₁_isSymm
        (etlsHomogA₂_isSymm L ρ) (hasPencilPosDef_etlsHomog L ρ) (hasSlaterQQ2_etlsHomog L hρ),
      charnesCooper_mem_etlsHomog_iff]
    simp only [hact_iff]
  · have hr_le : Fintype.card r ≤ Fintype.card n := by
      have h1 : Module.finrank ℝ (EuclideanSpace ℝ r) ≤ Module.finrank ℝ (EuclideanSpace ℝ n) :=
        LinearMap.finrank_le_finrank_of_surjective hL
      simpa only [finrank_euclideanSpace] using h1
    by_cases h0 : Fintype.card n = 0
    · have hempty : IsEmpty n := Fintype.card_eq_zero_iff.mp h0
      have hfeas_univ : etlsFeasibleSet L ρ = Set.univ := by
        ext y; simp only [mem_etlsFeasibleSet_iff, mem_univ, iff_true]
        have hy0 : y = 0 := Subsingleton.elim y 0
        rw [hy0, map_zero, norm_zero, zero_pow two_ne_zero]; exact hρ.le
      constructor
      · intro hx; exfalso
        rw [hfeas_univ] at hx
        exact not_isLocalNonGlobalMinOn_tlsObj A b x hx.isLocalNonGlobalMinOn
      · rintro ⟨_, α, β, _, _, hL0, _⟩; exfalso
        have hx0 : x = 0 := Subsingleton.elim x 0
        rw [hx0, map_zero, norm_zero, zero_pow two_ne_zero] at hL0
        linarith
    · have hcard_n : Fintype.card n = 1 := by omega
      by_cases hr0 : Fintype.card r = 0
      · have hempty_r : IsEmpty r := Fintype.card_eq_zero_iff.mp hr0
        have hfeas_univ : etlsFeasibleSet L ρ = Set.univ := by
          ext y; simp only [mem_etlsFeasibleSet_iff, mem_univ, iff_true]
          have hLy0 : L.toEuclideanLin y = 0 := Subsingleton.elim _ 0
          rw [hLy0, norm_zero, zero_pow two_ne_zero]; exact hρ.le
        constructor
        · intro hx; exfalso
          rw [hfeas_univ] at hx
          exact not_isLocalNonGlobalMinOn_tlsObj A b x hx.isLocalNonGlobalMinOn
        · rintro ⟨_, α, β, _, _, hL0, _⟩; exfalso
          have hLx0 : L.toEuclideanLin x = 0 := Subsingleton.elim _ 0
          rw [hLx0, norm_zero, zero_pow two_ne_zero] at hL0
          linarith
      · rw [isStrictLocalNonGlobalMinOn_etls_iff_charnesCooper A b hρ hL hBeck x,
          etls_card_eq_one_iff hcard_n (by omega) A b hρ hL x, charnesCooper_mem_etlsHomog_iff]
        simp only [hact_iff]

/-- Concrete `Fin 2` non-vacuity witness for `(ETLS)` (`Lemma 4.7` and `Theorem 4.8`):
`A = !![2, -3; 0, 1]`, `b = !₂[-3, 3]`, `L = !![0, 1]`, `ρ = 1` satisfies surjective `L`,
`HasBeckConditionETLS A b L`, and admits the strict local non-global minimizer
`xStar = !₂[0, 1]`. -/
theorem exists_etls_strictLocalNonGlobalMin_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, -3], ![0, 1]]
    let b : EuclideanSpace ℝ (Fin 2) := !₂[-3, 3]
    let L : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![0, 1]]
    let xStar : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    Function.Surjective L.toEuclideanLin ∧ HasBeckConditionETLS A b L ∧
      IsStrictLocalNonGlobalMinOn (tlsObj A b) (etlsFeasibleSet L 1) xStar := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, -3], ![0, 1]]
  let b : EuclideanSpace ℝ (Fin 2) := !₂[-3, 3]
  let L : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![0, 1]]
  let xStar : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  have hL_apply : ∀ u : EuclideanSpace ℝ (Fin 2), (L.toEuclideanLin u) 0 = u 1 := fun u ↦ by
    change (L *ᵥ u.ofLp) 0 = u.ofLp 1
    simp [L, mulVec, dotProduct, Fin.sum_univ_two]
  have hL : Function.Surjective L.toEuclideanLin := fun w ↦ ⟨!₂[0, w 0], by
    ext i; fin_cases i; exact (hL_apply !₂[0, w 0]).trans (by simp)⟩
  have hnorm2 : ∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := fun u ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
  have hA0 : ∀ u : EuclideanSpace ℝ (Fin 2),
      (A.toEuclideanLin u) 0 = 2 * u 0 - 3 * u 1 := fun u ↦ by
    change (A *ᵥ u.ofLp) 0 = 2 * u.ofLp 0 - 3 * u.ofLp 1
    simp [A, mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hA1 : ∀ u : EuclideanSpace ℝ (Fin 2), (A.toEuclideanLin u) 1 = u 1 := fun u ↦ by
    change (A *ᵥ u.ofLp) 1 = u.ofLp 1
    simp [A, mulVec, dotProduct, Fin.sum_univ_two]
  have hA_res : ∀ u : EuclideanSpace ℝ (Fin 2), ‖A.toEuclideanLin u - b‖ ^ 2 =
      (2 * u 0 - 3 * u 1 + 3) ^ 2 + (u 1 - 3) ^ 2 := fun u ↦ by
    rw [hnorm2]; simp only [PiLp.sub_apply, hA0, hA1]; simp [b]
  have hBeck : HasBeckConditionETLS A b L := by
    right; refine ⟨!₂[4 / 5, 0], -3 / 5,
      by ext i; fin_cases i; exact (hL_apply !₂[4 / 5, 0]).trans (by simp),
      by rw [hnorm2]; norm_num, fun u huL hu1 ↦ ?_⟩
    have hu_1 : u 1 = 0 := by
      have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) huL
      simpa [hL_apply] using h0
    have hu_0 : u 0 ^ 2 = 1 := by rw [hnorm2, hu_1] at hu1; linarith
    have hAu : ‖A.toEuclideanLin u‖ ^ 2 = 4 := by
      rw [hnorm2, hA0, hA1, hu_1]; nlinarith [hu_0]
    have hAy : ‖A.toEuclideanLin (!₂[4 / 5, 0]) - (-3 / 5 : ℝ) • b‖ ^ 2 = 82 / 25 := by
      rw [hnorm2]; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hA0, hA1]
      simp [b]; norm_num
    linarith
  have hxStar_feas : xStar ∈ etlsFeasibleSet L 1 := by
    rw [mem_etlsFeasibleSet_iff, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp only [Real.norm_eq_abs, sq_abs, hL_apply]; norm_num [xStar]
  have hxStar_val : tlsObj A b xStar = 2 := by
    rw [tlsObj_apply, hA_res, hnorm2]; norm_num [xStar]
  have hstrict : IsStrictLocalMinOn (tlsObj A b) (etlsFeasibleSet L 1) xStar := by
    refine ⟨hxStar_feas,
      Metric.eventually_nhds_iff.mpr ⟨1 / 4, by norm_num, fun x hx hfeas hne ↦ ?_⟩⟩
    rw [mem_etlsFeasibleSet_iff, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one] at hfeas
    simp only [Real.norm_eq_abs, sq_abs, hL_apply] at hfeas
    have hx1_le : x 1 ≤ 1 := by nlinarith
    have hx0_lt : |x 0| < 1 / 4 := by
      rw [dist_eq_norm] at hx
      simpa [xStar] using (PiLp.norm_apply_le (p := 2) (x - xStar) 0).trans_lt hx
    let δ := 1 - x 1
    have hδ_nn : 0 ≤ δ := sub_nonneg.mpr hx1_le
    have hne0 : x 0 ≠ 0 ∨ 0 < δ := by
      rcases eq_or_lt_of_le hδ_nn with h0 | hpos
      · left; exact fun hx0 ↦ hne (by
          have hx1 : x 1 = 1 := by dsimp [δ] at h0; linarith
          ext i; fin_cases i <;> [exact hx0; simpa [xStar] using hx1])
      · right; exact hpos
    have hnum_pos : 0 < ‖A.toEuclideanLin x - b‖ ^ 2 - 2 * (‖x‖ ^ 2 + 1) := by
      rw [hA_res, hnorm2, show x 1 = 1 - δ by dsimp [δ]; ring]
      have h12 : -3 * δ ≤ 12 * x 0 * δ := by nlinarith [(abs_lt.mp hx0_lt).1]
      have hid : (2 * x 0 - 3 * (1 - δ) + 3) ^ 2 + (1 - δ - 3) ^ 2 -
          2 * (x 0 ^ 2 + (1 - δ) ^ 2 + 1) =
          2 * x 0 ^ 2 + 12 * x 0 * δ + 8 * δ + 8 * δ ^ 2 := by ring
      rw [hid]; rcases hne0 with hx0 | hδp
      · nlinarith [sq_pos_of_ne_zero hx0, sq_nonneg δ]
      · nlinarith [sq_nonneg (x 0), sq_pos_of_pos hδp]
    rw [hxStar_val, tlsObj_apply, lt_div_iff₀ (by positivity)]; linarith
  have hbetter : (!₂[-3, -1] : EuclideanSpace ℝ (Fin 2)) ∈ etlsFeasibleSet L 1 ∧
      tlsObj A b !₂[-3, -1] < tlsObj A b xStar := by
    refine ⟨?_, ?_⟩
    · rw [mem_etlsFeasibleSet_iff, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp only [Real.norm_eq_abs, sq_abs, hL_apply]; norm_num
    · rw [hxStar_val, tlsObj_apply, hA_res, hnorm2]; norm_num
  exact ⟨hL, hBeck, hstrict, !₂[-3, -1], hbetter.1, hbetter.2⟩

end ETLSApplication

end Papers.arxiv_2107_05816
