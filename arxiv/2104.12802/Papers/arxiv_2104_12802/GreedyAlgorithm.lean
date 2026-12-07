module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sridhar Chellappa, Lihong Feng, Valentin de
   la Rubia, Peter Benner, "Inf-Sup-Constant-Free State Error Estimator for Model Order
   Reduction of Parametric Systems in Electromagnetics", arXiv:2104.12802 (v3),
   https://arxiv.org/abs/2104.12802. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2104_12802.ParametricSystem
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import PaperLib.NumericalAnalysis.ModelReduction.RationalKrylov
public import PaperLib.NumericalAnalysis.ModelReduction.ReducedBasisProjection
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Greedy ROM Construction, Basis Orthonormalization, Realification, and Maxwell FEM Pencils

Formalizes Section 3.1 (`eq:Ve` and redundant-`V_r` collapse), Remark 7 and Algorithm 1 Step 5
(complex-to-real basis realification preserving tangential interpolation and moment matching),
Section 3.2 (Algorithm 1 `alg:rom_errest`, snapshot reproduction, `μ* ≠ μ_e*` avoidance, and
finite-step termination), and Section 5 affine Maxwell FEM pencils of `arXiv:2104.12802v3`.

## Main declarations

- `range_mulVecLin_fromCols`, `exists_orth_unitaryCols_of_rank_eq`,
  `exists_span_preserving_unitaryCols`, `residualRomSol_eq_zero_of_orth_fromCols_of_range_le`.
- `realifyCols`, `range_mulVecLin_le_realEmbed_realifyCols`,
  `realEmbed_resolvent_tangential_interp_of_realifyCols_le`,
  `realEmbed_moment_match_infty_of_realifyCols_le`,
  `realEmbed_moment_match_zero_of_realifyCols_le`.
- `galerkinApprox`, `residualRomApprox`, `snapshot_reproduction_primary`,
  `snapshot_reproduction_residual`, `alg1GreedyStep`, `alg1GreedyIter`,
  `alg1NextErr_ne_of_residual_eq_zero`, `alg1GreedyIter_converges_at_card`,
  `alg1Linear_posDef_real_converges_at_card`, `alg1Realified_posDef_converges_at_card`.
- `maxwellAffineMatrix`, `maxwellAffineRhs`, `threeParamMaxwellMatrix`,
  `galerkinMatrix_maxwellAffineMatrix`, `exists_maxwell_alg1_fin_two_witness`,
  `exists_maxwell_alg1_fin_three_witness`.

## Source correspondence

- `InfSup_Free_Error_Estimation_MPITemplate.tex`
  (`arXiv:2104.12802v3`):
  - Eq. (`eq:Ve`) (`subsec:comp_errest`): `range_mulVecLin_fromCols`,
    `range_mulVecLin_fromCols_eq_of_range_le`, `range_mulVecLin_eq_of_orth_fromCols_of_range_le`,
    `exists_orth_unitaryCols_of_rank_eq`, `exists_span_preserving_unitaryCols`, `orthSpanMatrix`,
    `residualRomSol_eq_zero_of_orth_fromCols_of_range_le`.
  - Remark 7 (`L516-518`) & Algorithm 1 Step 5: `realifyCols`,
    `range_mulVecLin_le_realEmbed_realifyCols`, `galerkinMatrix_real_pencil_embed`,
    `realEmbed_resolvent_tangential_interp_of_realifyCols_le`,
    `realEmbed_moment_match_infty_of_realifyCols_le`,
    `realEmbed_moment_match_zero_of_realifyCols_le`.
  - Algorithm 1 (`alg:rom_errest`, `L347-378`): `galerkinApprox`, `residualRomApprox`,
    `snapshot_reproduction_primary`, `snapshot_reproduction_residual`, `alg1NextPrimary`,
    `alg1NextErr`, `alg1NextErr_ne_of_residual_eq_zero`, `alg1GreedyStep`, `alg1GreedyIter`,
    `alg1GreedyIter_converges_at_card`, `alg1Linear_converges_at_card`,
    `alg1Realified_posDef_converges_at_card`.
  - Section 5 (`sec:numer`, `L461-527`): `maxwellAffineMatrix`, `maxwellAffineRhs`,
    `threeParamMaxwellMatrix`, `galerkinMatrix_maxwellAffineMatrix`,
    `galerkinMatrix_threeParamMaxwellMatrix`, `exists_maxwell_alg1_fin_two_witness`,
    `exists_maxwell_alg1_fin_three_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_12802

open Matrix PaperLib
open scoped Matrix.Norms.L2Operator InnerProductSpace

/-! ### 1. Column Concatenation, `orth([V_r, V])`, and Redundant-Basis Collapse -/

section ColumnConcatenation
variable {n r₁ r₂ r_e 𝕜 : Type*} [Fintype r₁] [Fintype r₂] [CommSemiring 𝕜]

/-- The column space of `[V₁, V₂]` equals `range V₁.mulVecLin ⊔ range V₂.mulVecLin`. -/
theorem range_mulVecLin_fromCols (V₁ : Matrix n r₁ 𝕜) (V₂ : Matrix n r₂ 𝕜) :
    LinearMap.range (Matrix.fromCols V₁ V₂).mulVecLin =
      LinearMap.range V₁.mulVecLin ⊔ LinearMap.range V₂.mulVecLin := by
  classical
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rintro y ⟨v, rfl⟩; change Matrix.fromCols V₁ V₂ *ᵥ v ∈ _; rw [Matrix.fromCols_mulVec]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨v ∘ Sum.inl, rfl⟩)
      (Submodule.mem_sup_right ⟨v ∘ Sum.inr, rfl⟩)
  · rintro y ⟨u, rfl⟩; refine ⟨Sum.elim u 0, ?_⟩
    change Matrix.fromCols V₁ V₂ *ᵥ Sum.elim u 0 = V₁ *ᵥ u; rw [Matrix.fromCols_mulVec]
    change V₁ *ᵥ u + V₂ *ᵥ 0 = V₁ *ᵥ u; simp only [Matrix.mulVec_zero, add_zero]
  · rintro y ⟨w, rfl⟩; refine ⟨Sum.elim 0 w, ?_⟩
    change Matrix.fromCols V₁ V₂ *ᵥ Sum.elim 0 w = V₂ *ᵥ w; rw [Matrix.fromCols_mulVec]
    change V₁ *ᵥ 0 + V₂ *ᵥ w = V₂ *ᵥ w; simp only [Matrix.mulVec_zero, zero_add]

/-- When `colspan(V_r) ≤ colspan(V)`, concatenating `[V_r, V]` leaves `colspan(V)` unchanged. -/
theorem range_mulVecLin_fromCols_eq_of_range_le {V_r : Matrix n r₁ 𝕜} {V : Matrix n r₂ 𝕜}
    (hrange : LinearMap.range V_r.mulVecLin ≤ LinearMap.range V.mulVecLin) :
    LinearMap.range (Matrix.fromCols V_r V).mulVecLin = LinearMap.range V.mulVecLin := by
  rw [range_mulVecLin_fromCols, sup_eq_right.mpr hrange]

/-- Any `V_e` spanning `[V_r, V]` collapses to `colspan(V)` when `colspan(V_r) ≤ colspan(V)`. -/
theorem range_mulVecLin_eq_of_orth_fromCols_of_range_le [Fintype r_e] {V_r : Matrix n r₁ 𝕜}
    {V : Matrix n r₂ 𝕜} {V_e : Matrix n r_e 𝕜}
    (hrange : LinearMap.range V_r.mulVecLin ≤ LinearMap.range V.mulVecLin)
    (hVe : LinearMap.range V_e.mulVecLin = LinearMap.range (Matrix.fromCols V_r V).mulVecLin) :
    LinearMap.range V_e.mulVecLin = LinearMap.range V.mulVecLin :=
  hVe.trans (range_mulVecLin_fromCols_eq_of_range_le hrange)

end ColumnConcatenation

section Orthonormalization
variable {𝕜 : Type*} [RCLike 𝕜]

/-- Full-column-rank thin `orth(M)` via `Matrix.exists_thin_qr_factorization`. -/
theorem exists_orth_unitaryCols_of_rank_eq {n k : ℕ} (hk : k ≤ n) (M : Matrix (Fin n) (Fin k) 𝕜)
    (hrank : M.rank = k) :
    ∃ Q : Matrix (Fin n) (Fin k) 𝕜,
      Q.IsUnitaryCols ∧ Function.Injective Q.mulVecLin ∧
        LinearMap.range Q.mulVecLin = LinearMap.range M.mulVecLin := by
  obtain ⟨Q, R, hQ, _, _, hM, _⟩ := Matrix.exists_thin_qr_factorization hk M
  have hR_rank : R.rank = k := by
    have := hM ▸ Matrix.rank_mul_le_right Q R
    have := R.rank_le_card_width
    simp at *; omega
  have hR_det : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp
    (Matrix.mulVec_surjective_iff_isUnit.mp
      (Matrix.mulVec_surjective_iff_rank_eq_card.mpr (hR_rank.trans (Fintype.card_fin k).symm)))
  have hQ_eq : Q = M * R⁻¹ := by
    rw [hM, Matrix.mul_assoc, Matrix.mul_nonsing_inv R hR_det, Matrix.mul_one]
  refine ⟨Q, hQ, hQ.mulVecLin_injective, le_antisymm ?_ ?_⟩
  · rintro y ⟨v, rfl⟩
    exact ⟨R⁻¹ *ᵥ v, by change M *ᵥ (R⁻¹ *ᵥ v) = Q *ᵥ v; rw [Matrix.mulVec_mulVec, ← hQ_eq]⟩
  · rintro y ⟨v, rfl⟩
    exact ⟨R *ᵥ v, by change Q *ᵥ (R *ᵥ v) = M *ᵥ v; rw [Matrix.mulVec_mulVec, ← hM]⟩

/-- Rank-agnostic `orth(M)` for any finite column index type `ι`. -/
theorem exists_span_preserving_unitaryCols_of_fintype {n : ℕ} {ι : Type*} [Fintype ι]
    (M : Matrix (Fin n) ι 𝕜) :
    ∃ ℓ ≤ n, ∃ Q : Matrix (Fin n) (Fin ℓ) 𝕜,
      Q.IsUnitaryCols ∧ Function.Injective Q.mulVecLin ∧
        LinearMap.range Q.mulVecLin = LinearMap.range M.mulVecLin := by
  classical
  let U : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)) := LinearMap.range M.toEuclideanLin
  let ℓ : ℕ := Module.finrank 𝕜 U
  have hℓ : ℓ ≤ n := by simpa [ℓ, finrank_euclideanSpace_fin] using Submodule.finrank_le U
  let b : OrthonormalBasis (Fin ℓ) 𝕜 U := stdOrthonormalBasis 𝕜 U
  let Q : Matrix (Fin n) (Fin ℓ) 𝕜 :=
    Matrix.of fun i j ↦ ((b j : U) : EuclideanSpace 𝕜 (Fin n)).ofLp i
  have hQ : Q.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff]; ext j₁ j₂
    have hinner : (⟪(b j₁ : U), (b j₂ : U)⟫_𝕜) = ∑ i : Fin n, star (Q i j₁) * Q i j₂ := by
      change ⟪((b j₁ : U) : EuclideanSpace 𝕜 (Fin n)),
        ((b j₂ : U) : EuclideanSpace 𝕜 (Fin n))⟫_𝕜 = _
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa only [Matrix.conjTranspose_apply, ← hinner] using
      orthonormal_iff_ite.mp b.orthonormal j₁ j₂
  have hrange : LinearMap.range Q.mulVecLin = LinearMap.range M.mulVecLin := by
    have hcol : ∀ j : Fin ℓ, (fun i ↦ Q i j) ∈ LinearMap.range M.mulVecLin := fun j ↦ by
      obtain ⟨v, hv⟩ := (b j).2
      exact ⟨v.ofLp, by change M *ᵥ v.ofLp = _; simpa [Q] using congrArg WithLp.ofLp hv⟩
    refine le_antisymm ?_ ?_
    · rintro y ⟨c, rfl⟩
      have hsum : Q.mulVecLin c = ∑ j : Fin ℓ, c j • (fun i ↦ Q i j) := by
        ext i; simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      rw [hsum]; exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (c j) (hcol j)
    · rintro y ⟨v, rfl⟩
      let yE : EuclideanSpace 𝕜 (Fin n) := WithLp.toLp 2 (M *ᵥ v)
      let yU : U := ⟨yE, ⟨WithLp.toLp 2 v, WithLp.ofLp_injective 2 rfl⟩⟩
      let c : Fin ℓ → 𝕜 := fun j ↦ b.repr yU j
      refine ⟨c, ?_⟩
      have hE : ∑ j : Fin ℓ, c j • ((b j : U) : EuclideanSpace 𝕜 (Fin n)) = yE := by
        simpa [c, Submodule.coe_sum] using congrArg Subtype.val (b.toBasis.sum_repr yU)
      ext i; have hi := congrFun (congrArg WithLp.ofLp hE) i; change (Q *ᵥ c) i = (M *ᵥ v) i
      calc (Q *ᵥ c) i = ∑ j : Fin ℓ, c j * Q i j := by
            rw [Matrix.mulVec, dotProduct]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
        _ = (∑ j : Fin ℓ, c j • ((b j : U) : EuclideanSpace 𝕜 (Fin n))).ofLp i := by simp [Q]
        _ = (M *ᵥ v) i := hi
  exact ⟨ℓ, hℓ, Q, hQ, hQ.mulVecLin_injective, hrange⟩

/-- Rank-agnostic `orth(M)` for any matrix `M : Matrix (Fin n) (Fin k) 𝕜`. -/
theorem exists_span_preserving_unitaryCols {n k : ℕ} (M : Matrix (Fin n) (Fin k) 𝕜) :
    ∃ ℓ ≤ n, ∃ Q : Matrix (Fin n) (Fin ℓ) 𝕜,
      Q.IsUnitaryCols ∧ Function.Injective Q.mulVecLin ∧
        LinearMap.range Q.mulVecLin = LinearMap.range M.mulVecLin :=
  exists_span_preserving_unitaryCols_of_fintype M

/-- Dimension of an orthonormal column basis spanning `colspan(M)`. -/
noncomputable def orthSpanDim {n : ℕ} {ι : Type*} [Fintype ι] (M : Matrix (Fin n) ι 𝕜) : ℕ :=
  (exists_span_preserving_unitaryCols_of_fintype M).choose
/-- Explicit orthonormal-column matrix `Q : Matrix (Fin n) (Fin (orthSpanDim M)) 𝕜`. -/
noncomputable def orthSpanMatrix {n : ℕ} {ι : Type*} [Fintype ι] (M : Matrix (Fin n) ι 𝕜) :
    Matrix (Fin n) (Fin (orthSpanDim M)) 𝕜 :=
  (exists_span_preserving_unitaryCols_of_fintype M).choose_spec.2.choose
/-- The orthonormalized basis column dimension `orthSpanDim M` is at most the row dimension `n`. -/
theorem orthSpanDim_le {n : ℕ} {ι : Type*} [Fintype ι] (M : Matrix (Fin n) ι 𝕜) :
    orthSpanDim M ≤ n := (exists_span_preserving_unitaryCols_of_fintype M).choose_spec.1
/-- `orthSpanMatrix M` has unitary (orthonormal) columns. -/
theorem orthSpanMatrix_isUnitaryCols {n : ℕ} {ι : Type*} [Fintype ι] (M : Matrix (Fin n) ι 𝕜) :
    (orthSpanMatrix M).IsUnitaryCols :=
  (exists_span_preserving_unitaryCols_of_fintype M).choose_spec.2.choose_spec.1
/-- Left multiplication by `orthSpanMatrix M` is injective. -/
theorem orthSpanMatrix_mulVecLin_injective {n : ℕ} {ι : Type*} [Fintype ι]
    (M : Matrix (Fin n) ι 𝕜) : Function.Injective (orthSpanMatrix M).mulVecLin :=
  (exists_span_preserving_unitaryCols_of_fintype M).choose_spec.2.choose_spec.2.1
/-- `orthSpanMatrix M` spans the exact column space `LinearMap.range M.mulVecLin`. -/
theorem range_mulVecLin_orthSpanMatrix {n : ℕ} {ι : Type*} [Fintype ι]
    (M : Matrix (Fin n) ι 𝕜) :
    LinearMap.range (orthSpanMatrix M).mulVecLin = LinearMap.range M.mulVecLin :=
  (exists_span_preserving_unitaryCols_of_fintype M).choose_spec.2.choose_spec.2.2

end Orthonormalization

section CollapseUnderRange
variable {n r r_e 𝕜 : Type*} [Fintype n] [Fintype r] [Fintype r_e]
  [DecidableEq n] [DecidableEq r] [RCLike 𝕜]

/-- When `colspan(V_e) ≤ colspan(V)`, Galerkin orthogonality of `z` implies `V_eᵀ * r = 0`. -/
theorem galerkinRhs_linearResidual_eq_zero_of_range_le {A : Matrix n n 𝕜}
    {b : EuclideanSpace 𝕜 n} {V : Matrix n r 𝕜} {V_e : Matrix n r_e 𝕜}
    {z : EuclideanSpace 𝕜 r} (hz : IsGalerkinRomSol A b V z)
    (hrange : LinearMap.range V_e.mulVecLin ≤ LinearMap.range V.mulVecLin) :
    galerkinRhs (A.linearResidual b (liftReducedVec V z)) V_e = 0 := by
  obtain ⟨C, hVe⟩ := Matrix.exists_eq_mul_of_range_le hrange
  have hVr : Vᵀ *ᵥ (A.linearResidual b (liftReducedVec V z)).ofLp = 0 := by
    rw [← ofLp_galerkinRhs, galerkinRhs_linearResidual_eq_zero hz]; rfl
  apply WithLp.ofLp_injective 2
  rw [ofLp_galerkinRhs, hVe, Matrix.transpose_mul, ← Matrix.mulVec_mulVec, hVr,
    Matrix.mulVec_zero]; rfl

/-- **Collapse under redundant residual basis**: `colspan(V_e) ≤ colspan(V)` forces `ẽ = 0`. -/
theorem residualRomSol_eq_zero_of_range_le [DecidableEq r_e] {A : Matrix n n 𝕜}
    {b : EuclideanSpace 𝕜 n} {V : Matrix n r 𝕜} {V_e : Matrix n r_e 𝕜}
    {z : EuclideanSpace 𝕜 r} {z_e : EuclideanSpace 𝕜 r_e} (hz : IsGalerkinRomSol A b V z)
    (hrange : LinearMap.range V_e.mulVecLin ≤ LinearMap.range V.mulVecLin)
    (hAtilde : IsUnit (galerkinMatrix A V_e))
    (hz_e : IsGalerkinRomSol A (A.linearResidual b (liftReducedVec V z)) V_e z_e) :
    z_e = 0 ∧ liftReducedVec V_e z_e = 0 ∧ ‖liftReducedVec V_e z_e‖ = 0 := by
  have hz_e_eq : z_e = 0 := by
    rw [(isGalerkinRomSol_eq_inv_iff hAtilde).mp hz_e,
      galerkinRhs_linearResidual_eq_zero_of_range_le hz hrange, map_zero]
  have he_eq : liftReducedVec V_e z_e = 0 := by rw [hz_e_eq, liftReducedVec_zero]
  exact ⟨hz_e_eq, he_eq, by rw [he_eq, norm_zero]⟩

/-- **Residual estimator collapse for `V_e` spanning `[V_r, V]` when
`colspan(V_r) ≤ colspan(V)`**: redundant error-basis construction yields `ẽ = 0`. -/
theorem residualRomSol_eq_zero_of_orth_fromCols_of_range_le [DecidableEq r_e] {r_r : Type*}
    [Fintype r_r] {A : Matrix n n 𝕜} {b : EuclideanSpace 𝕜 n} {V_r : Matrix n r_r 𝕜}
    {V : Matrix n r 𝕜} {V_e : Matrix n r_e 𝕜} {z : EuclideanSpace 𝕜 r}
    {z_e : EuclideanSpace 𝕜 r_e} (hz : IsGalerkinRomSol A b V z)
    (hrange : LinearMap.range V_r.mulVecLin ≤ LinearMap.range V.mulVecLin)
    (hVe : LinearMap.range V_e.mulVecLin = LinearMap.range (Matrix.fromCols V_r V).mulVecLin)
    (hAtilde : IsUnit (galerkinMatrix A V_e))
    (hz_e : IsGalerkinRomSol A (A.linearResidual b (liftReducedVec V z)) V_e z_e) :
    z_e = 0 ∧ liftReducedVec V_e z_e = 0 ∧ ‖liftReducedVec V_e z_e‖ = 0 :=
  residualRomSol_eq_zero_of_range_le hz
    (range_mulVecLin_eq_of_orth_fromCols_of_range_le hrange hVe).le hAtilde hz_e

end CollapseUnderRange

/-! ### 2. Complex-to-Real Basis Realification and Krylov Moment Preservation (Remark 7) -/

section Realification
variable {n m p r rt : Type*}

/-- Realification `realifyCols V = [Re(V), Im(V)]` splitting real and imaginary parts into real
columns. -/
def realifyCols (V : Matrix n r ℂ) : Matrix n (r ⊕ r) ℝ :=
  Matrix.fromCols (V.map Complex.re) (V.map Complex.im)
/-- Definitional unfolding of `realifyCols`. -/
theorem realifyCols_def (V : Matrix n r ℂ) :
    realifyCols V = Matrix.fromCols (V.map Complex.re) (V.map Complex.im) := by rfl
@[simp, grind =] theorem realifyCols_apply_inl (V : Matrix n r ℂ) (i : n) (j : r) :
    realifyCols V i (Sum.inl j) = (V i j).re := by rfl
@[simp, grind =] theorem realifyCols_apply_inr (V : Matrix n r ℂ) (i : n) (j : r) :
    realifyCols V i (Sum.inr j) = (V i j).im := by rfl
/-- Entrywise characterization of `realifyCols V` over `r ⊕ r`. -/
theorem realifyCols_apply (V : Matrix n r ℂ) (i : n) (j : r ⊕ r) :
    realifyCols V i j = Sum.elim (fun k ↦ (V i k).re) (fun k ↦ (V i k).im) j := by
  cases j <;> rfl

/-- Complex column-space inclusion `colspan_ℂ(V) ≤ colspan_ℂ([Re(V), Im(V)])`. -/
theorem range_mulVecLin_le_realEmbed_realifyCols [Fintype r] (V : Matrix n r ℂ) :
    LinearMap.range V.mulVecLin ≤
      LinearMap.range (realEmbedMatrix (realifyCols V)).mulVecLin := by
  rintro y ⟨z, rfl⟩; refine ⟨Sum.elim z (Complex.I • z), ?_⟩
  change realEmbedMatrix (realifyCols V) *ᵥ Sum.elim z (Complex.I • z) = V *ᵥ z; ext i
  have hcomp : realEmbedMatrix (realifyCols V) = Matrix.fromCols
      ((V.map Complex.re).map Complex.ofReal) ((V.map Complex.im).map Complex.ofReal) := by
    rw [realEmbedMatrix_def, realifyCols_def, Matrix.fromCols_map]
  rw [hcomp, Matrix.fromCols_mulVec, Pi.add_apply]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Matrix.mulVec, dotProduct,
    Matrix.map_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc ((V i j).re : ℂ) * z j + ((V i j).im : ℂ) * (Complex.I * z j)
      = (((V i j).re : ℂ) + ((V i j).im : ℂ) * Complex.I) * z j := by ring
    _ = V i j * z j := by rw [Complex.re_add_im]

private lemma range_mulVecLin_realEmbedMatrix_le_of_le {n a b : Type*} [Fintype a] [Fintype b]
    {A : Matrix n a ℝ} {B : Matrix n b ℝ}
    (hab : LinearMap.range A.mulVecLin ≤ LinearMap.range B.mulVecLin) :
    LinearMap.range (realEmbedMatrix A).mulVecLin ≤
      LinearMap.range (realEmbedMatrix B).mulVecLin := by
  obtain ⟨Z, hZ⟩ := Matrix.exists_eq_mul_of_range_le hab
  have hZc : realEmbedMatrix A = realEmbedMatrix B * realEmbedMatrix Z := by
    ext i j; simp [realEmbedMatrix_apply, hZ, Matrix.mul_apply]
  rintro y ⟨v, rfl⟩; refine ⟨realEmbedMatrix Z *ᵥ v, ?_⟩
  change realEmbedMatrix B *ᵥ (realEmbedMatrix Z *ᵥ v) = realEmbedMatrix A *ᵥ v
  rw [Matrix.mulVec_mulVec, ← hZc]

/-- Equal real column spaces induce equal complex column spaces under `realEmbedMatrix`. -/
theorem range_mulVecLin_realEmbedMatrix_eq_of_eq [Fintype r] [Fintype rt]
    {Q : Matrix n r ℝ} {M : Matrix n rt ℝ}
    (h : LinearMap.range Q.mulVecLin = LinearMap.range M.mulVecLin) :
    LinearMap.range (realEmbedMatrix Q).mulVecLin =
      LinearMap.range (realEmbedMatrix M).mulVecLin :=
  le_antisymm (range_mulVecLin_realEmbedMatrix_le_of_le h.le)
    (range_mulVecLin_realEmbedMatrix_le_of_le h.symm.le)

/-- Complex Galerkin projection of real `S, U, T` on real `Vtilde` equals complexified real
reduced matrices. -/
theorem galerkinMatrix_real_pencil_embed [Fintype n] (S U T : Matrix n n ℝ)
    (Vtilde : Matrix n rt ℝ) (s : ℂ) :
    galerkinMatrix (S.map Complex.ofReal + s • U.map Complex.ofReal +
        (s ^ 2) • T.map Complex.ofReal) (realEmbedMatrix Vtilde) =
      (galerkinMatrix S Vtilde).map Complex.ofReal +
        s • (galerkinMatrix U Vtilde).map Complex.ofReal +
        (s ^ 2) • (galerkinMatrix T Vtilde).map Complex.ofReal := by
  rw [galerkinMatrix_add_left, galerkinMatrix_add_left, galerkinMatrix_smul_left,
    galerkinMatrix_smul_left, galerkinMatrix_realEmbedMatrix, galerkinMatrix_realEmbedMatrix,
    galerkinMatrix_realEmbedMatrix]

section Remark7MomentPreservation
variable [Fintype n] [Fintype r] [Fintype rt] [DecidableEq n] [DecidableEq rt]

/-- **Tangential resolvent and transfer-function interpolation preservation under realification**:
enlarging a complex basis `V` to a real basis `Vtilde` containing `colspan_ℂ([Re(V), Im(V)])`
preserves tangential resolvent and transfer-function interpolation. -/
theorem realEmbed_resolvent_tangential_interp_of_realifyCols_le [Fintype m]
    (E A : Matrix n n ℂ) (B : Matrix n m ℂ) (C : Matrix p n ℂ)
    (V : Matrix n r ℂ) (Vtilde : Matrix n rt ℝ) (Wtilde : Matrix n rt ℂ)
    (s : ℂ) (d : m → ℂ) (hfull : IsUnit (s • E - A))
    (hred : IsUnit (s • (Wtildeᵀ * E * realEmbedMatrix Vtilde) -
      Wtildeᵀ * A * realEmbedMatrix Vtilde))
    (hsub : LinearMap.range (realEmbedMatrix (realifyCols V)).mulVecLin ≤
      LinearMap.range (realEmbedMatrix Vtilde).mulVecLin)
    (hrange : (s • E - A)⁻¹ *ᵥ (B *ᵥ d) ∈ LinearMap.range V.mulVecLin) :
    (s • E - A)⁻¹ *ᵥ (B *ᵥ d) =
      realEmbedMatrix Vtilde *ᵥ
        ((s • (Wtildeᵀ * E * realEmbedMatrix Vtilde) -
          Wtildeᵀ * A * realEmbedMatrix Vtilde)⁻¹ *ᵥ ((Wtildeᵀ * B) *ᵥ d)) ∧
    Matrix.pencilTransfer E A B C s *ᵥ d =
      Matrix.pencilTransfer (Wtildeᵀ * E * realEmbedMatrix Vtilde)
        (Wtildeᵀ * A * realEmbedMatrix Vtilde) (Wtildeᵀ * B)
        (C * realEmbedMatrix Vtilde) s *ᵥ d := by
  have hrange' := hsub ((range_mulVecLin_le_realEmbed_realifyCols V) hrange)
  exact ⟨Matrix.petrovGalerkin_resolvent_tangential_interp E A B (realEmbedMatrix Vtilde)
      Wtilde s d hfull hred hrange',
    Matrix.petrovGalerkin_pencilTransfer_tangential_interp E A B C (realEmbedMatrix Vtilde)
      Wtilde s d hfull hred hrange'⟩

/-- **High-frequency moment-matching preservation under basis realification**:
enlarging `V` to a real basis `Vtilde` containing `colspan_ℂ([Re(V), Im(V)])` preserves
order-`k` Krylov moment matching at `s = ∞`. -/
theorem realEmbed_moment_match_infty_of_realifyCols_le [Fintype m]
    (E A : Matrix n n ℂ) (B : Matrix n m ℂ)
    (V : Matrix n r ℂ) (Vtilde : Matrix n rt ℝ) (Wtilde : Matrix n rt ℂ) (k : ℕ)
    (hE : IsUnit E) (hE_hat : IsUnit (Wtildeᵀ * E * realEmbedMatrix Vtilde))
    (hsub : LinearMap.range (realEmbedMatrix (realifyCols V)).mulVecLin ≤
      LinearMap.range (realEmbedMatrix Vtilde).mulVecLin)
    (hkrylov : Matrix.blockPosKrylovSubspace (E⁻¹ * A) (E⁻¹ * B) k ≤
      LinearMap.range V.mulVecLin) :
    ∀ j < k,
      (E⁻¹ * A) ^ j * (E⁻¹ * B) =
        realEmbedMatrix Vtilde *
          (((Wtildeᵀ * E * realEmbedMatrix Vtilde)⁻¹ *
            (Wtildeᵀ * A * realEmbedMatrix Vtilde)) ^ j *
            ((Wtildeᵀ * E * realEmbedMatrix Vtilde)⁻¹ * (Wtildeᵀ * B))) :=
  Matrix.petrovGalerkin_moment_match_infty E A B (realEmbedMatrix Vtilde) Wtilde k hE hE_hat
    (hkrylov.trans ((range_mulVecLin_le_realEmbed_realifyCols V).trans hsub))

/-- **Low-frequency moment-matching preservation under basis realification**:
enlarging `V` to a real basis `Vtilde` containing `colspan_ℂ([Re(V), Im(V)])` preserves
order-`k` Krylov moment matching at `s = 0`. -/
theorem realEmbed_moment_match_zero_of_realifyCols_le [Fintype m]
    (E A : Matrix n n ℂ) (B : Matrix n m ℂ)
    (V : Matrix n r ℂ) (Vtilde : Matrix n rt ℝ) (Wtilde : Matrix n rt ℂ) (k : ℕ)
    (hA : IsUnit A) (hA_hat : IsUnit (Wtildeᵀ * A * realEmbedMatrix Vtilde))
    (hsub : LinearMap.range (realEmbedMatrix (realifyCols V)).mulVecLin ≤
      LinearMap.range (realEmbedMatrix Vtilde).mulVecLin)
    (hkrylov : Matrix.blockPosKrylovSubspace (A⁻¹ * E) (A⁻¹ * B) k ≤
      LinearMap.range V.mulVecLin) :
    ∀ j < k,
      (A⁻¹ * E) ^ j * (A⁻¹ * B) =
        realEmbedMatrix Vtilde *
          (((Wtildeᵀ * A * realEmbedMatrix Vtilde)⁻¹ *
            (Wtildeᵀ * E * realEmbedMatrix Vtilde)) ^ j *
            ((Wtildeᵀ * A * realEmbedMatrix Vtilde)⁻¹ * (Wtildeᵀ * B))) :=
  Matrix.petrovGalerkin_moment_match_zero E A B (realEmbedMatrix Vtilde) Wtilde k hA hA_hat
    (hkrylov.trans ((range_mulVecLin_le_realEmbed_realifyCols V).trans hsub))

end Remark7MomentPreservation
end Realification

/-! ### 3. Algorithm 1 (`alg:rom_errest`): Snapshot Exactness and Paired Greedy Loop -/

section RomApproximations
variable {n r r_e 𝕜 : Type*} [Fintype n] [Fintype r] [Fintype r_e]
  [DecidableEq r] [DecidableEq r_e] [RCLike 𝕜]

/-- Full-order state approximation `x̂ = V ((Vᵀ A V)⁻¹ (Vᵀ b))`. -/
noncomputable def galerkinApprox (A : Matrix n n 𝕜) (b : EuclideanSpace 𝕜 n)
    (V : Matrix n r 𝕜) : EuclideanSpace 𝕜 n :=
  liftReducedVec V ((galerkinMatrix A V)⁻¹.toEuclideanLin (galerkinRhs b V))
/-- Definitional unfolding of `galerkinApprox`. -/
theorem galerkinApprox_def (A : Matrix n n 𝕜) (b : EuclideanSpace 𝕜 n) (V : Matrix n r 𝕜) :
    galerkinApprox A b V =
      liftReducedVec V ((galerkinMatrix A V)⁻¹.toEuclideanLin (galerkinRhs b V)) := by rfl

/-- When `galerkinMatrix A V` is invertible, `(Vᵀ A V)⁻¹ (Vᵀ b)` solves the Galerkin ROM. -/
theorem isGalerkinRomSol_galerkinApprox {A : Matrix n n 𝕜} (b : EuclideanSpace 𝕜 n)
    (V : Matrix n r 𝕜) (hAhat : IsUnit (galerkinMatrix A V)) :
    IsGalerkinRomSol A b V ((galerkinMatrix A V)⁻¹.toEuclideanLin (galerkinRhs b V)) :=
  (isGalerkinRomSol_eq_inv_iff hAhat).mpr rfl

/-- Any Galerkin ROM solution lifts to `galerkinApprox A b V` when `galerkinMatrix A V` is
invertible. -/
theorem liftReducedVec_eq_galerkinApprox {A : Matrix n n 𝕜} {b : EuclideanSpace 𝕜 n}
    {V : Matrix n r 𝕜} (hAhat : IsUnit (galerkinMatrix A V)) {z : EuclideanSpace 𝕜 r}
    (hz : IsGalerkinRomSol A b V z) : liftReducedVec V z = galerkinApprox A b V := by
  rw [galerkinApprox_def, (isGalerkinRomSol_eq_inv_iff hAhat).mp hz]

/-- Residual-ROM state error estimate `ẽ = V_e ((V_eᵀ A V_e)⁻¹ (V_eᵀ r))`. -/
noncomputable def residualRomApprox [DecidableEq n] (A : Matrix n n 𝕜) (b : EuclideanSpace 𝕜 n)
    (V : Matrix n r 𝕜) (V_e : Matrix n r_e 𝕜) : EuclideanSpace 𝕜 n :=
  galerkinApprox A (A.linearResidual b (galerkinApprox A b V)) V_e

/-- Definitional unfolding of `residualRomApprox`. -/
theorem residualRomApprox_def [DecidableEq n] (A : Matrix n n 𝕜) (b : EuclideanSpace 𝕜 n)
    (V : Matrix n r 𝕜) (V_e : Matrix n r_e 𝕜) :
    residualRomApprox A b V V_e =
      galerkinApprox A (A.linearResidual b (galerkinApprox A b V)) V_e := by rfl

/-- **Primary RBM snapshot reproduction**: when `A x = b` and `x ∈ colspan(V)` with invertible
reduced matrices, the Galerkin lift recovers `x`, the residual vanishes (`r = 0`), and `ẽ = 0`.
-/
theorem snapshot_reproduction_primary [DecidableEq n] {A : Matrix n n 𝕜}
    {b x : EuclideanSpace 𝕜 n} {V : Matrix n r 𝕜} {V_e : Matrix n r_e 𝕜}
    {z : EuclideanSpace 𝕜 r} {z_e : EuclideanSpace 𝕜 r_e} (hx : IsFomSol A b x)
    (hrange : x.ofLp ∈ LinearMap.range V.mulVecLin) (hAhat : IsUnit (galerkinMatrix A V))
    (hz : IsGalerkinRomSol A b V z) (hAtilde : IsUnit (galerkinMatrix A V_e))
    (hz_e : IsGalerkinRomSol A (A.linearResidual b (liftReducedVec V z)) V_e z_e) :
    liftReducedVec V z = x ∧
      A.linearResidual b (liftReducedVec V z) = 0 ∧ liftReducedVec V_e z_e = 0 := by
  obtain ⟨z0, hz0⟩ := hrange; change V *ᵥ z0 = x.ofLp at hz0
  let z0E : EuclideanSpace 𝕜 r := WithLp.toLp 2 z0
  have hlift0 : liftReducedVec V z0E = x :=
    WithLp.ofLp_injective 2 (by rw [ofLp_liftReducedVec]; exact hz0)
  have hz0_sol : IsGalerkinRomSol A b V z0E := by
    rw [isGalerkinRomSol_iff_mulVec, galerkinMatrix_def, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    change Vᵀ *ᵥ (A *ᵥ (V *ᵥ z0)) = Vᵀ *ᵥ b.ofLp; rw [hz0, isFomSol_iff_mulVec.mp hx]
  have hVx : liftReducedVec V z = x := by
    rw [((isGalerkinRomSol_eq_inv_iff hAhat).mp hz).trans
      ((isGalerkinRomSol_eq_inv_iff hAhat).mp hz0_sol).symm, hlift0]
  have hr0 : A.linearResidual b (liftReducedVec V z) = 0 := by
    rw [hVx, Matrix.linearResidual_eq_zero_iff]; exact isFomSol_iff.mp hx
  have hze0 : z_e = 0 := by
    rw [(isGalerkinRomSol_eq_inv_iff hAtilde).mp hz_e, hr0, galerkinRhs_zero_left, map_zero]
  exact ⟨hVx, hr0, by rw [hze0, liftReducedVec_zero]⟩

/-- Inverse-matrix form of primary RBM snapshot reproduction when `A` is invertible and
`A⁻¹ b ∈ colspan(V)`. -/
theorem snapshot_reproduction_primary_inv [DecidableEq n] {A : Matrix n n 𝕜}
    {b : EuclideanSpace 𝕜 n} {V : Matrix n r 𝕜} {V_e : Matrix n r_e 𝕜} (hA : IsUnit A)
    (hrange : A⁻¹ *ᵥ b.ofLp ∈ LinearMap.range V.mulVecLin)
    (hAhat : IsUnit (galerkinMatrix A V)) (hAtilde : IsUnit (galerkinMatrix A V_e)) :
    galerkinApprox A b V = A⁻¹.toEuclideanLin b ∧
      A.linearResidual b (galerkinApprox A b V) = 0 ∧ residualRomApprox A b V V_e = 0 :=
  snapshot_reproduction_primary ((isFomSol_eq_inv_iff hA).mpr rfl) hrange hAhat
    (isGalerkinRomSol_galerkinApprox b V hAhat) hAtilde
    (isGalerkinRomSol_galerkinApprox _ V_e hAtilde)

/-- **Residual-ROM snapshot reproduction**: `x ∈ colspan(V_r)` and
`colspan(V_r) ⊔ colspan(V) ≤ colspan(V_e)` yield `ẽ = e` and `r_e = 0`. -/
theorem snapshot_reproduction_residual [DecidableEq n] {r_r : Type*} [Fintype r_r]
    {A : Matrix n n 𝕜} {b x : EuclideanSpace 𝕜 n} {V_r : Matrix n r_r 𝕜} {V : Matrix n r 𝕜}
    {V_e : Matrix n r_e 𝕜} {z : EuclideanSpace 𝕜 r} {z_e : EuclideanSpace 𝕜 r_e}
    (hx : IsFomSol A b x) (hrange_r : x.ofLp ∈ LinearMap.range V_r.mulVecLin)
    (hVe : LinearMap.range V_r.mulVecLin ⊔ LinearMap.range V.mulVecLin ≤
      LinearMap.range V_e.mulVecLin) (hAtilde : IsUnit (galerkinMatrix A V_e))
    (hz_e : IsGalerkinRomSol A (A.linearResidual b (liftReducedVec V z)) V_e z_e) :
    liftReducedVec V_e z_e = x - liftReducedVec V z ∧
      A.linearResidual (A.linearResidual b (liftReducedVec V z))
        (liftReducedVec V_e z_e) = 0 := by
  let xHat := liftReducedVec V z
  obtain ⟨w, hw⟩ := Submodule.sub_mem (LinearMap.range V_e.mulVecLin)
    (hVe (Submodule.mem_sup_left hrange_r))
    (hVe (Submodule.mem_sup_right ⟨z.ofLp, (ofLp_liftReducedVec V z).symm⟩))
  change V_e *ᵥ w = (x.ofLp - xHat.ofLp) at hw
  let wE : EuclideanSpace 𝕜 r_e := WithLp.toLp 2 w
  have hlift_w : liftReducedVec V_e wE = x - xHat :=
    WithLp.ofLp_injective 2 (by rw [ofLp_liftReducedVec]; exact hw)
  have hres_eq := linearResidual_eq_toEuclideanLin_error hx xHat
  have hw_sol : IsGalerkinRomSol A (A.linearResidual b xHat) V_e wE := by
    rw [isGalerkinRomSol_iff_mulVec, galerkinMatrix_def, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    change V_eᵀ *ᵥ (A *ᵥ (V_e *ᵥ w)) = V_eᵀ *ᵥ (A.linearResidual b xHat).ofLp
    rw [hw, hres_eq]; rfl
  have heTilde_eq : liftReducedVec V_e z_e = x - xHat := by
    rw [((isGalerkinRomSol_eq_inv_iff hAtilde).mp hz_e).trans
      ((isGalerkinRomSol_eq_inv_iff hAtilde).mp hw_sol).symm, hlift_w]
  refine ⟨heTilde_eq, ?_⟩; rw [heTilde_eq, Matrix.linearResidual_eq_zero_iff]; exact hres_eq.symm

/-- Inverse-matrix form of residual-ROM snapshot reproduction when `A` is invertible,
`A⁻¹ b ∈ colspan(V_r)`, and `V_e` spans `[V_r, V]`. -/
theorem snapshot_reproduction_residual_inv [DecidableEq n] {r_r : Type*} [Fintype r_r]
    {A : Matrix n n 𝕜} {b : EuclideanSpace 𝕜 n} {V_r : Matrix n r_r 𝕜} {V : Matrix n r 𝕜}
    {V_e : Matrix n r_e 𝕜} (hA : IsUnit A)
    (hrange_r : A⁻¹ *ᵥ b.ofLp ∈ LinearMap.range V_r.mulVecLin)
    (hVe : LinearMap.range V_e.mulVecLin = LinearMap.range (Matrix.fromCols V_r V).mulVecLin)
    (hAtilde : IsUnit (galerkinMatrix A V_e)) :
    residualRomApprox A b V V_e = A⁻¹.toEuclideanLin b - galerkinApprox A b V ∧
      A.linearResidual (A.linearResidual b (galerkinApprox A b V))
        (residualRomApprox A b V V_e) = 0 :=
  snapshot_reproduction_residual ((isFomSol_eq_inv_iff hA).mpr rfl) hrange_r
    (by rw [hVe, range_mulVecLin_fromCols]) hAtilde
    (isGalerkinRomSol_galerkinApprox _ V_e hAtilde)

end RomApproximations

section PairedGreedyLoop
variable {P : Type*}

/-- Primary greedy parameter selector `μ* = argmax_{μ ∈ Ξ} η (S, S_e) μ`. -/
noncomputable def alg1NextPrimary (Ξ : Finset P) (hΞ : Ξ.Nonempty)
    (η : List P × List P → P → ℝ) (state : List P × List P) : P :=
  ReducedBasis.greedyArgmax Ξ hΞ (η state)

/-- Definitional unfolding of `alg1NextPrimary`. -/
theorem alg1NextPrimary_def (Ξ : Finset P) (hΞ : Ξ.Nonempty) (η : List P × List P → P → ℝ)
    (st : List P × List P) :
    alg1NextPrimary Ξ hΞ η st = ReducedBasis.greedyArgmax Ξ hΞ (η st) := by rfl

/-- Membership of the primary greedy selection `alg1NextPrimary Ξ hΞ η st` in `Ξ`. -/
theorem alg1NextPrimary_mem (Ξ : Finset P) (hΞ : Ξ.Nonempty) (η : List P × List P → P → ℝ)
    (st : List P × List P) : alg1NextPrimary Ξ hΞ η st ∈ Ξ :=
  ReducedBasis.greedyArgmax_mem Ξ hΞ (η st)

/-- Maximality of `alg1NextPrimary Ξ hΞ η st` over `Ξ`. -/
theorem le_alg1NextPrimary {Ξ : Finset P} (hΞ : Ξ.Nonempty) (η : List P × List P → P → ℝ)
    (st : List P × List P) {μ : P} (hμ : μ ∈ Ξ) :
    η st μ ≤ η st (alg1NextPrimary Ξ hΞ η st) :=
  ReducedBasis.le_apply_greedyArgmax hΞ (η st) hμ

/-- Residual-ROM greedy parameter selector `μ_e* = argmax_{μ ∈ Ξ} r_e_ind`. -/
noncomputable def alg1NextErr (Ξ : Finset P) (hΞ : Ξ.Nonempty)
    (r_e_ind : List P × List P → P → ℝ) (state : List P × List P) : P :=
  ReducedBasis.greedyArgmax Ξ hΞ (r_e_ind state)

/-- Definitional unfolding of `alg1NextErr`. -/
theorem alg1NextErr_def (Ξ : Finset P) (hΞ : Ξ.Nonempty) (r_e_ind : List P × List P → P → ℝ)
    (st : List P × List P) :
    alg1NextErr Ξ hΞ r_e_ind st = ReducedBasis.greedyArgmax Ξ hΞ (r_e_ind st) := by rfl

/-- Membership of the residual-ROM greedy selection `alg1NextErr Ξ hΞ r_e_ind st` in `Ξ`. -/
theorem alg1NextErr_mem (Ξ : Finset P) (hΞ : Ξ.Nonempty) (r_e_ind : List P × List P → P → ℝ)
    (st : List P × List P) : alg1NextErr Ξ hΞ r_e_ind st ∈ Ξ :=
  ReducedBasis.greedyArgmax_mem Ξ hΞ (r_e_ind st)

/-- Maximality of `alg1NextErr Ξ hΞ r_e_ind st` over `Ξ`. -/
theorem le_alg1NextErr {Ξ : Finset P} (hΞ : Ξ.Nonempty) (r_e_ind : List P × List P → P → ℝ)
    (st : List P × List P) {μ : P} (hμ : μ ∈ Ξ) :
    r_e_ind st μ ≤ r_e_ind st (alg1NextErr Ξ hΞ r_e_ind st) :=
  ReducedBasis.le_apply_greedyArgmax hΞ (r_e_ind st) hμ

/-- **`μ* ≠ μ_e*` avoidance lemma**: when the residual indicator is nonpositive at `μ_star` and
strictly positive somewhere in `Ξ`, `alg1NextErr` avoids `μ_star`. -/
theorem alg1NextErr_ne_of_le_zero_of_exists_pos {Ξ : Finset P} (hΞ : Ξ.Nonempty)
    {r_e_ind : List P × List P → P → ℝ} {state : List P × List P} {μ_star : P}
    (hzero : r_e_ind state μ_star ≤ 0) (hpos : ∃ μ' ∈ Ξ, 0 < r_e_ind state μ') :
    alg1NextErr Ξ hΞ r_e_ind state ≠ μ_star := by
  obtain ⟨μ', hμ', hpos'⟩ := hpos; intro heq
  have hle := le_alg1NextErr hΞ r_e_ind state hμ'; rw [heq] at hle
  exact (hpos'.trans_le hle).not_ge hzero

/-- **`μ* ≠ μ_e*` avoidance lemma for residual norms**: when `r_e state μ_star = 0` and some
parameter in `Ξ` has nonzero residual `r_e state μ' ≠ 0`, `alg1NextErr` avoids `μ_star`. -/
theorem alg1NextErr_ne_of_residual_eq_zero {E : Type*} [NormedAddCommGroup E]
    {Ξ : Finset P} (hΞ : Ξ.Nonempty) {r_e : List P × List P → P → E}
    {state : List P × List P} {μ_star : P} (hzero : r_e state μ_star = 0)
    (hne : ∃ μ' ∈ Ξ, r_e state μ' ≠ 0) :
    alg1NextErr Ξ hΞ (fun st μ ↦ ‖r_e st μ‖) state ≠ μ_star := by
  obtain ⟨μ', hμ', hne'⟩ := hne
  exact alg1NextErr_ne_of_le_zero_of_exists_pos hΞ
    (by simp [hzero]) ⟨μ', hμ', norm_pos_iff.mpr hne'⟩

/-- Maximum primary error indicator `ϵ = max_{μ ∈ Ξ} η (S, S_e) μ`. -/
noncomputable def alg1MaxIndicator (Ξ : Finset P) (hΞ : Ξ.Nonempty)
    (η : List P × List P → P → ℝ) (state : List P × List P) : ℝ :=
  η state (alg1NextPrimary Ξ hΞ η state)

/-- Definitional unfolding of `alg1MaxIndicator`. -/
theorem alg1MaxIndicator_def (Ξ : Finset P) (hΞ : Ξ.Nonempty) (η : List P × List P → P → ℝ)
    (st : List P × List P) :
    alg1MaxIndicator Ξ hΞ η st = η st (alg1NextPrimary Ξ hΞ η st) := by rfl

/-- Upper bound `η st μ ≤ alg1MaxIndicator Ξ hΞ η st` for every `μ ∈ Ξ`. -/
theorem le_alg1MaxIndicator {Ξ : Finset P} (hΞ : Ξ.Nonempty) (η : List P × List P → P → ℝ)
    (st : List P × List P) {μ : P} (hμ : μ ∈ Ξ) : η st μ ≤ alg1MaxIndicator Ξ hΞ η st :=
  le_alg1NextPrimary hΞ η st hμ

@[simp] theorem alg1MaxIndicator_le_iff {Ξ : Finset P} (hΞ : Ξ.Nonempty)
    {η : List P × List P → P → ℝ} {st : List P × List P} {tol : ℝ} :
    alg1MaxIndicator Ξ hΞ η st ≤ tol ↔ ∀ μ ∈ Ξ, η st μ ≤ tol :=
  ⟨fun h _ hμ ↦ (le_alg1MaxIndicator hΞ η st hμ).trans h,
    fun h ↦ h _ (alg1NextPrimary_mem Ξ hΞ η st)⟩

/-- One paired greedy enrichment step appending `(μ*, μ_e*)` to `(S, S_e)` while `tol < ϵ`. -/
noncomputable def alg1GreedyStep (Ξ : Finset P) (hΞ : Ξ.Nonempty)
    (η r_e_ind : List P × List P → P → ℝ) (tol : ℝ) (state : List P × List P) :
    List P × List P :=
  if tol < alg1MaxIndicator Ξ hΞ η state then
    (state.1 ++ [alg1NextPrimary Ξ hΞ η state], state.2 ++ [alg1NextErr Ξ hΞ r_e_ind state])
  else state

/-- Definitional unfolding of `alg1GreedyStep`. -/
theorem alg1GreedyStep_def (Ξ : Finset P) (hΞ : Ξ.Nonempty)
    (η r_e_ind : List P × List P → P → ℝ) (tol : ℝ) (st : List P × List P) :
    alg1GreedyStep Ξ hΞ η r_e_ind tol st =
      if tol < alg1MaxIndicator Ξ hΞ η st then
        (st.1 ++ [alg1NextPrimary Ξ hΞ η st], st.2 ++ [alg1NextErr Ξ hΞ r_e_ind st])
      else st := by rfl

@[simp] theorem alg1GreedyStep_eq_self_iff {Ξ : Finset P} (hΞ : Ξ.Nonempty)
    {η r_e_ind : List P × List P → P → ℝ} {tol : ℝ} {st : List P × List P} :
    alg1GreedyStep Ξ hΞ η r_e_ind tol st = st ↔ ∀ μ ∈ Ξ, η st μ ≤ tol := by
  rw [alg1GreedyStep_def]; split_ifs with hlt
  · refine ⟨fun heq ↦ ?_,
      fun hle ↦ False.elim (hlt.not_ge ((alg1MaxIndicator_le_iff hΞ).mpr hle))⟩
    have hlen := congrArg (fun p : List P × List P ↦ p.1.length) heq; simp at hlen
  · exact ⟨fun _ ↦ (alg1MaxIndicator_le_iff hΞ).mp (not_lt.mp hlt), fun _ ↦ rfl⟩

/-- The `k`-th paired greedy iterate starting from initial sample lists `([μ₀], [μ_e0])`. -/
noncomputable def alg1GreedyIter (Ξ : Finset P) (hΞ : Ξ.Nonempty)
    (η r_e_ind : List P × List P → P → ℝ) (tol : ℝ) (μ₀ μ_e0 : P) (k : ℕ) :
    List P × List P :=
  (alg1GreedyStep Ξ hΞ η r_e_ind tol)^[k] ([μ₀], [μ_e0])

/-- Definitional unfolding of `alg1GreedyIter`. -/
theorem alg1GreedyIter_def (Ξ : Finset P) (hΞ : Ξ.Nonempty)
    (η r_e_ind : List P × List P → P → ℝ) (tol : ℝ) (μ₀ μ_e0 : P) (k : ℕ) :
    alg1GreedyIter Ξ hΞ η r_e_ind tol μ₀ μ_e0 k =
      (alg1GreedyStep Ξ hΞ η r_e_ind tol)^[k] ([μ₀], [μ_e0]) := by rfl

@[simp, grind =] theorem alg1GreedyIter_zero (Ξ : Finset P) (hΞ : Ξ.Nonempty)
    (η r_e_ind : List P × List P → P → ℝ) (tol : ℝ) (μ₀ μ_e0 : P) :
    alg1GreedyIter Ξ hΞ η r_e_ind tol μ₀ μ_e0 0 = ([μ₀], [μ_e0]) := by rfl

/-- Step recurrence relating `alg1GreedyIter` at `k + 1` to one `alg1GreedyStep`. -/
theorem alg1GreedyIter_succ (Ξ : Finset P) (hΞ : Ξ.Nonempty)
    (η r_e_ind : List P × List P → P → ℝ) (tol : ℝ) (μ₀ μ_e0 : P) (k : ℕ) :
    alg1GreedyIter Ξ hΞ η r_e_ind tol μ₀ μ_e0 (k + 1) =
      alg1GreedyStep Ξ hΞ η r_e_ind tol (alg1GreedyIter Ξ hΞ η r_e_ind tol μ₀ μ_e0 k) :=
  Function.iterate_succ_apply' (alg1GreedyStep Ξ hΞ η r_e_ind tol) k ([μ₀], [μ_e0])

private lemma alg1GreedyIter_invariants {Ξ : Finset P} (hΞ : Ξ.Nonempty)
    {η r_e_ind : List P × List P → P → ℝ} {tol : ℝ} (htol : 0 ≤ tol)
    (hreprod : ∀ S S_e : List P, S.Nodup → (∀ ν ∈ S, ν ∈ Ξ) → (∀ ν ∈ S_e, ν ∈ Ξ) →
      ∀ μ ∈ S, η (S, S_e) μ ≤ 0)
    {μ₀ μ_e0 : P} (hμ₀ : μ₀ ∈ Ξ) (hμ_e0 : μ_e0 ∈ Ξ) (k : ℕ) :
    let st := alg1GreedyIter Ξ hΞ η r_e_ind tol μ₀ μ_e0 k
    st.1.Nodup ∧ (∀ μ ∈ st.1, μ ∈ Ξ) ∧ (∀ μ ∈ st.2, μ ∈ Ξ) ∧ st.1.length = st.2.length := by
  induction k with
  | zero =>
    rw [alg1GreedyIter_zero]
    exact ⟨List.nodup_singleton μ₀, fun _ hμ ↦ (List.mem_singleton.mp hμ) ▸ hμ₀,
      fun _ hμ ↦ (List.mem_singleton.mp hμ) ▸ hμ_e0, rfl⟩
  | succ k ih =>
    rw [alg1GreedyIter_succ, alg1GreedyStep_def]; split_ifs with hlt
    · have hnot : alg1NextPrimary Ξ hΞ η _ ∉ _ := fun hmem ↦
        hlt.not_ge ((hreprod _ _ ih.1 ih.2.1 ih.2.2.1 _ hmem).trans htol)
      refine ⟨List.Nodup.append ih.1 (List.nodup_singleton _)
          (List.disjoint_singleton.mpr hnot),
        fun μ hμ ↦ (List.mem_append.mp hμ).elim (ih.2.1 μ)
          (fun hs ↦ (List.mem_singleton.mp hs) ▸ alg1NextPrimary_mem Ξ hΞ η _),
        fun μ hμ ↦ (List.mem_append.mp hμ).elim (ih.2.2.1 μ)
          (fun hs ↦ (List.mem_singleton.mp hs) ▸ alg1NextErr_mem Ξ hΞ r_e_ind _),
        by simp [ih.2.2.2]⟩
    · exact ih

private lemma length_fst_alg1GreedyIter_succ_of_ne {Ξ : Finset P} (hΞ : Ξ.Nonempty)
    {η r_e_ind : List P × List P → P → ℝ} {tol : ℝ} {μ₀ μ_e0 : P} {k : ℕ}
    (hne : alg1GreedyStep Ξ hΞ η r_e_ind tol
        (alg1GreedyIter Ξ hΞ η r_e_ind tol μ₀ μ_e0 k) ≠
      alg1GreedyIter Ξ hΞ η r_e_ind tol μ₀ μ_e0 k) :
    (alg1GreedyIter Ξ hΞ η r_e_ind tol μ₀ μ_e0 (k + 1)).1.length = k + 2 := by
  have hfix : ∀ {j m}, alg1GreedyStep Ξ hΞ η r_e_ind tol
      (alg1GreedyIter Ξ hΞ η r_e_ind tol μ₀ μ_e0 j) =
      alg1GreedyIter Ξ hΞ η r_e_ind tol μ₀ μ_e0 j → j ≤ m →
      alg1GreedyIter Ξ hΞ η r_e_ind tol μ₀ μ_e0 m =
      alg1GreedyIter Ξ hΞ η r_e_ind tol μ₀ μ_e0 j := by
    intro j m hf hm; induction m, hm using Nat.le_induction with
    | base => rfl
    | succ _ _ ih => rw [alg1GreedyIter_succ, ih, hf]
  induction k with
  | zero =>
    rw [alg1GreedyIter_succ, alg1GreedyIter_zero, alg1GreedyStep_def]
    rw [alg1GreedyIter_zero, alg1GreedyStep_def] at hne
    split_ifs
    · rfl
    · exact False.elim (hne (by split_ifs; rfl))
  | succ k ih =>
    have hlen_prev := ih fun hf ↦ hne (by rw [hfix hf (Nat.le_succ k), hf])
    rw [alg1GreedyIter_succ, alg1GreedyStep_def]; split_ifs
    · rw [List.length_append, hlen_prev, List.length_singleton]
    · exact False.elim (hne (by rw [alg1GreedyStep_def]; split_ifs; rfl))

/-- **Finite-step convergence of the paired greedy loop (domain-restricted snapshot exactness)**:
within `Ξ.card` iterations under snapshot exactness on duplicate-free `Ξ`-subsets, `alg1GreedyIter`
reaches a fixed point satisfying `∀ μ ∈ Ξ, η final μ ≤ tol`. -/
theorem alg1GreedyIter_converges_at_card_within {Ξ : Finset P} (hΞ : Ξ.Nonempty)
    {η r_e_ind : List P × List P → P → ℝ} {tol : ℝ} (htol : 0 ≤ tol)
    (hreprod : ∀ S S_e : List P, S.Nodup → (∀ ν ∈ S, ν ∈ Ξ) → (∀ ν ∈ S_e, ν ∈ Ξ) →
      ∀ μ ∈ S, η (S, S_e) μ ≤ 0)
    {μ₀ μ_e0 : P} (hμ₀ : μ₀ ∈ Ξ) (hμ_e0 : μ_e0 ∈ Ξ) :
    let final := alg1GreedyIter Ξ hΞ η r_e_ind tol μ₀ μ_e0 Ξ.card
    alg1GreedyStep Ξ hΞ η r_e_ind tol final = final ∧
      final.1.Nodup ∧ (∀ μ ∈ final.1, μ ∈ Ξ) ∧ (∀ μ ∈ final.2, μ ∈ Ξ) ∧
      (1 ≤ final.1.length ∧ final.1.length ≤ Ξ.card) ∧
      final.1.length = final.2.length ∧ (∀ μ ∈ Ξ, η final μ ≤ tol) := by
  classical
  have hinv := alg1GreedyIter_invariants (r_e_ind := r_e_ind) hΞ htol hreprod hμ₀ hμ_e0 Ξ.card
  have hsucc := alg1GreedyIter_invariants (r_e_ind := r_e_ind) hΞ htol hreprod hμ₀ hμ_e0
    (Ξ.card + 1)
  have hlen_succ : (alg1GreedyIter Ξ hΞ η r_e_ind tol μ₀ μ_e0 (Ξ.card + 1)).1.length ≤ Ξ.card :=
    List.toFinset_card_of_nodup hsucc.1 ▸
      Finset.card_le_card (fun _ hμ ↦ hsucc.2.1 _ (List.mem_toFinset.mp hμ))
  have hfix : alg1GreedyStep Ξ hΞ η r_e_ind tol
      (alg1GreedyIter Ξ hΞ η r_e_ind tol μ₀ μ_e0 Ξ.card) =
      alg1GreedyIter Ξ hΞ η r_e_ind tol μ₀ μ_e0 Ξ.card := by
    by_contra hne; have := length_fst_alg1GreedyIter_succ_of_ne hΞ hne; omega
  have hge1 : 1 ≤ (alg1GreedyIter Ξ hΞ η r_e_ind tol μ₀ μ_e0 Ξ.card).1.length := by
    have hne0 : (alg1GreedyIter Ξ hΞ η r_e_ind tol μ₀ μ_e0 Ξ.card).1 ≠ [] := by
      induction Ξ.card with
      | zero => simp
      | succ _ ih => rw [alg1GreedyIter_succ, alg1GreedyStep_def]; split_ifs <;> simp [ih]
    exact List.length_pos_iff.mpr hne0
  have hlen_le : (alg1GreedyIter Ξ hΞ η r_e_ind tol μ₀ μ_e0 Ξ.card).1.length ≤ Ξ.card :=
    List.toFinset_card_of_nodup hinv.1 ▸
      Finset.card_le_card (fun _ hμ ↦ hinv.2.1 _ (List.mem_toFinset.mp hμ))
  exact ⟨hfix, hinv.1, hinv.2.1, hinv.2.2.1, ⟨hge1, hlen_le⟩,
    hinv.2.2.2, (alg1GreedyStep_eq_self_iff hΞ).mp hfix⟩

/-- **Unconditional finite-step convergence of the paired greedy loop**: under global snapshot
exactness `∀ S S_e, ∀ μ ∈ S, η (S, S_e) μ ≤ 0`, `alg1GreedyIter` terminates in at most `Ξ.card`
steps with `∀ μ ∈ Ξ, η final μ ≤ tol`. -/
theorem alg1GreedyIter_converges_at_card {Ξ : Finset P} (hΞ : Ξ.Nonempty)
    {η r_e_ind : List P × List P → P → ℝ} {tol : ℝ} (htol : 0 ≤ tol)
    (hreprod : ∀ S S_e : List P, ∀ μ ∈ S, η (S, S_e) μ ≤ 0)
    {μ₀ μ_e0 : P} (hμ₀ : μ₀ ∈ Ξ) (hμ_e0 : μ_e0 ∈ Ξ) :
    let final := alg1GreedyIter Ξ hΞ η r_e_ind tol μ₀ μ_e0 Ξ.card
    alg1GreedyStep Ξ hΞ η r_e_ind tol final = final ∧
      final.1.Nodup ∧ (∀ μ ∈ final.1, μ ∈ Ξ) ∧ (∀ μ ∈ final.2, μ ∈ Ξ) ∧
      (1 ≤ final.1.length ∧ final.1.length ≤ Ξ.card) ∧
      final.1.length = final.2.length ∧ (∀ μ ∈ Ξ, η final μ ≤ tol) :=
  alg1GreedyIter_converges_at_card_within hΞ htol (fun S S_e _ _ _ ↦ hreprod S S_e) hμ₀ hμ_e0

end PairedGreedyLoop

section ConcreteLinearSystemInstantiation
variable {P : Type*} {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- Snapshot matrix whose columns are `A(μ)⁻¹ b(μ)` at the parameter samples in `S`. -/
noncomputable def snapshotMatrix (A : P → Matrix (Fin n) (Fin n) 𝕜)
    (b : P → EuclideanSpace 𝕜 (Fin n)) (S : List P) : Matrix (Fin n) (Fin S.length) 𝕜 :=
  Matrix.of fun i j ↦ ((A (S.get j))⁻¹ *ᵥ (b (S.get j)).ofLp) i

/-- Definitional unfolding of `snapshotMatrix`. -/
theorem snapshotMatrix_def (A : P → Matrix (Fin n) (Fin n) 𝕜)
    (b : P → EuclideanSpace 𝕜 (Fin n)) (S : List P) :
    snapshotMatrix A b S =
      Matrix.of fun i j ↦ ((A (S.get j))⁻¹ *ᵥ (b (S.get j)).ofLp) i := by rfl

/-- Every sampled snapshot `A(μ)⁻¹ b(μ)` for `μ ∈ S` belongs to
`LinearMap.range (snapshotMatrix A b S).mulVecLin`. -/
theorem snapshot_mem_range_snapshotMatrix (A : P → Matrix (Fin n) (Fin n) 𝕜)
    (b : P → EuclideanSpace 𝕜 (Fin n)) {S : List P} {μ : P} (hμ : μ ∈ S) :
    (A μ)⁻¹ *ᵥ (b μ).ofLp ∈ LinearMap.range (snapshotMatrix A b S).mulVecLin := by
  classical
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hμ
  refine ⟨Pi.single j 1, ?_⟩
  change snapshotMatrix A b S *ᵥ Pi.single j 1 = (A (S.get j))⁻¹ *ᵥ (b (S.get j)).ofLp
  ext i; simp [Matrix.mulVec_single, snapshotMatrix_def]

/-- Orthonormalized primary ROM basis `V = orth(snapshotMatrix A b S)`. -/
noncomputable def alg1PrimaryBasis (A : P → Matrix (Fin n) (Fin n) 𝕜)
    (b : P → EuclideanSpace 𝕜 (Fin n)) (S : List P) :
    Matrix (Fin n) (Fin (orthSpanDim (snapshotMatrix A b S))) 𝕜 :=
  orthSpanMatrix (snapshotMatrix A b S)

/-- Orthonormalized error-ROM basis spanning `[V_r, V]`. -/
noncomputable def alg1ErrBasis (A : P → Matrix (Fin n) (Fin n) 𝕜)
    (b : P → EuclideanSpace 𝕜 (Fin n)) (S S_e : List P) :
    Matrix (Fin n) (Fin (orthSpanDim
      (Matrix.fromCols (snapshotMatrix A b S_e) (snapshotMatrix A b S)))) 𝕜 :=
  orthSpanMatrix (Matrix.fromCols (snapshotMatrix A b S_e) (snapshotMatrix A b S))

/-- Concrete primary state error estimator `η(S, S_e, μ) = ‖ẽ(μ)‖`. -/
noncomputable def alg1LinearEta (A : P → Matrix (Fin n) (Fin n) 𝕜)
    (b : P → EuclideanSpace 𝕜 (Fin n)) (state : List P × List P) (μ : P) : ℝ :=
  ‖residualRomApprox (A μ) (b μ) (alg1PrimaryBasis A b state.1)
    (alg1ErrBasis A b state.1 state.2)‖

/-- Concrete error-ROM residual indicator `‖r_e(μ)‖ = ‖r(μ) - A(μ) ẽ(μ)‖`. -/
noncomputable def alg1LinearErrResidualNorm (A : P → Matrix (Fin n) (Fin n) 𝕜)
    (b : P → EuclideanSpace 𝕜 (Fin n)) (state : List P × List P) (μ : P) : ℝ :=
  let V := alg1PrimaryBasis A b state.1; let V_e := alg1ErrBasis A b state.1 state.2
  ‖(A μ).linearResidual ((A μ).linearResidual (b μ) (galerkinApprox (A μ) (b μ) V))
    (residualRomApprox (A μ) (b μ) V V_e)‖

/-- Snapshot exactness of `alg1LinearEta` at any sampled primary parameter `μ ∈ S`. -/
theorem alg1LinearEta_eq_zero_of_mem_fst (A : P → Matrix (Fin n) (Fin n) 𝕜)
    (b : P → EuclideanSpace 𝕜 (Fin n)) {S S_e : List P} {μ : P} (hμ : μ ∈ S)
    (hA : IsUnit (A μ)) (hRed : IsUnit (galerkinMatrix (A μ) (alg1PrimaryBasis A b S)))
    (hRedE : IsUnit (galerkinMatrix (A μ) (alg1ErrBasis A b S S_e))) :
    alg1LinearEta A b (S, S_e) μ = 0 := by
  have hrange : (A μ)⁻¹ *ᵥ (b μ).ofLp ∈ LinearMap.range (alg1PrimaryBasis A b S).mulVecLin := by
    rw [alg1PrimaryBasis, range_mulVecLin_orthSpanMatrix]
    exact snapshot_mem_range_snapshotMatrix A b hμ
  rw [alg1LinearEta, (snapshot_reproduction_primary_inv hA hrange hRed hRedE).2.2, norm_zero]

/-- Vanishing of `alg1LinearErrResidualNorm` at any sampled residual parameter `μ ∈ S_e`. -/
theorem alg1LinearErrResidualNorm_eq_zero_of_mem_snd (A : P → Matrix (Fin n) (Fin n) 𝕜)
    (b : P → EuclideanSpace 𝕜 (Fin n)) {S S_e : List P} {μ : P} (hμ : μ ∈ S_e)
    (hA : IsUnit (A μ)) (hRedE : IsUnit (galerkinMatrix (A μ) (alg1ErrBasis A b S S_e))) :
    alg1LinearErrResidualNorm A b (S, S_e) μ = 0 := by
  have hVe : LinearMap.range (alg1ErrBasis A b S S_e).mulVecLin =
      LinearMap.range (Matrix.fromCols (snapshotMatrix A b S_e)
        (alg1PrimaryBasis A b S)).mulVecLin := by
    rw [alg1ErrBasis, range_mulVecLin_orthSpanMatrix, range_mulVecLin_fromCols,
      range_mulVecLin_fromCols, alg1PrimaryBasis, range_mulVecLin_orthSpanMatrix]
  rw [alg1LinearErrResidualNorm, (snapshot_reproduction_residual_inv hA
    (snapshot_mem_range_snapshotMatrix A b hμ) hVe hRedE).2, norm_zero]

/-- **Concrete linear-system finite-step convergence of the paired greedy loop** (`[RCLike 𝕜]`):
assuming nonsingularity of `A(μ)` and the reduced Galerkin matrices across `Ξ`, `alg1GreedyIter`
reaches a fixed point with `alg1LinearEta A b final μ ≤ tol` for all `μ ∈ Ξ`. -/
theorem alg1Linear_converges_at_card {Ξ : Finset P} (hΞ : Ξ.Nonempty)
    (A : P → Matrix (Fin n) (Fin n) 𝕜) (b : P → EuclideanSpace 𝕜 (Fin n))
    {tol : ℝ} (htol : 0 ≤ tol) {μ₀ μ_e0 : P} (hμ₀ : μ₀ ∈ Ξ) (hμ_e0 : μ_e0 ∈ Ξ)
    (hA : ∀ μ ∈ Ξ, IsUnit (A μ))
    (hRed : ∀ S : List P, S.Nodup → (∀ ν ∈ S, ν ∈ Ξ) → ∀ μ ∈ Ξ,
      IsUnit (galerkinMatrix (A μ) (alg1PrimaryBasis A b S)))
    (hRedE : ∀ S S_e : List P, S.Nodup → (∀ ν ∈ S, ν ∈ Ξ) → (∀ ν ∈ S_e, ν ∈ Ξ) →
      ∀ μ ∈ Ξ, IsUnit (galerkinMatrix (A μ) (alg1ErrBasis A b S S_e))) :
    let final := alg1GreedyIter Ξ hΞ (alg1LinearEta A b)
      (alg1LinearErrResidualNorm A b) tol μ₀ μ_e0 Ξ.card
    alg1GreedyStep Ξ hΞ (alg1LinearEta A b) (alg1LinearErrResidualNorm A b) tol final = final ∧
      final.1.Nodup ∧ (∀ μ ∈ final.1, μ ∈ Ξ) ∧ (∀ μ ∈ final.2, μ ∈ Ξ) ∧
      (1 ≤ final.1.length ∧ final.1.length ≤ Ξ.card) ∧
      (∀ μ ∈ Ξ, alg1LinearEta A b final μ ≤ tol) := by
  have hconv := alg1GreedyIter_converges_at_card_within hΞ htol
    (η := alg1LinearEta A b) (r_e_ind := alg1LinearErrResidualNorm A b)
    (fun S S_e hnodup hsub1 hsub2 μ hμ ↦ by
      have hμΞ := hsub1 μ hμ
      rw [alg1LinearEta_eq_zero_of_mem_fst A b hμ (hA μ hμΞ) (hRed S hnodup hsub1 μ hμΞ)
        (hRedE S S_e hnodup hsub1 hsub2 μ hμΞ)]) hμ₀ hμ_e0
  exact ⟨hconv.1, hconv.2.1, hconv.2.2.1, hconv.2.2.2.1, hconv.2.2.2.2.1, hconv.2.2.2.2.2.2⟩

private lemma isUnit_galerkinMatrix_real_of_posDef {n k : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) {Q : Matrix (Fin n) (Fin k) ℝ} (hQ : Function.Injective Q.mulVecLin) :
    IsUnit (galerkinMatrix G Q) := by
  rw [show galerkinMatrix G Q = ReducedBasis.galerkinMatrix G Q by
    rw [galerkinMatrix_def, ReducedBasis.galerkinMatrix_def]]
  exact ReducedBasis.isUnit_galerkinMatrix hG hQ

/-- **Unconditional SPD real linear-system convergence of the paired greedy loop**: when each
`A μ` (`μ ∈ Ξ`) is symmetric positive definite over `ℝ`, every reduced Galerkin matrix is
automatically invertible and the paired greedy loop converges within `Ξ.card` steps. -/
theorem alg1Linear_posDef_real_converges_at_card {Ξ : Finset P} (hΞ : Ξ.Nonempty)
    (A : P → Matrix (Fin n) (Fin n) ℝ) (b : P → EuclideanSpace ℝ (Fin n))
    {tol : ℝ} (htol : 0 ≤ tol) {μ₀ μ_e0 : P} (hμ₀ : μ₀ ∈ Ξ) (hμ_e0 : μ_e0 ∈ Ξ)
    (hPos : ∀ μ ∈ Ξ, (A μ).PosDef) :
    let final := alg1GreedyIter Ξ hΞ (alg1LinearEta A b)
      (alg1LinearErrResidualNorm A b) tol μ₀ μ_e0 Ξ.card
    alg1GreedyStep Ξ hΞ (alg1LinearEta A b) (alg1LinearErrResidualNorm A b) tol final = final ∧
      final.1.Nodup ∧ (∀ μ ∈ final.1, μ ∈ Ξ) ∧ (∀ μ ∈ final.2, μ ∈ Ξ) ∧
      (1 ≤ final.1.length ∧ final.1.length ≤ Ξ.card) ∧
      (∀ μ ∈ Ξ, alg1LinearEta A b final μ ≤ tol) :=
  alg1Linear_converges_at_card hΞ A b htol hμ₀ hμ_e0 (fun μ hμ ↦ (hPos μ hμ).isUnit)
    (fun _ _ _ μ hμ ↦ isUnit_galerkinMatrix_real_of_posDef (hPos μ hμ)
      (orthSpanMatrix_mulVecLin_injective _))
    (fun _ _ _ _ _ μ hμ ↦ isUnit_galerkinMatrix_real_of_posDef (hPos μ hμ)
      (orthSpanMatrix_mulVecLin_injective _))

end ConcreteLinearSystemInstantiation

section RealifiedComplexAlg1
variable {P : Type*} {n : ℕ}

/-- Realified orthonormal primary basis `realEmbedMatrix (orth([Re(V), Im(V)]))`. -/
noncomputable def alg1RealifiedPrimaryBasis (A : P → Matrix (Fin n) (Fin n) ℂ)
    (b : P → EuclideanSpace ℂ (Fin n)) (S : List P) :
    Matrix (Fin n) (Fin (orthSpanDim (realifyCols (snapshotMatrix A b S)))) ℂ :=
  realEmbedMatrix (orthSpanMatrix (realifyCols (snapshotMatrix A b S)))

/-- Realified orthonormal error basis `realEmbedMatrix (orth([Re(V_raw), Im(V_raw)]))`. -/
noncomputable def alg1RealifiedErrBasis (A : P → Matrix (Fin n) (Fin n) ℂ)
    (b : P → EuclideanSpace ℂ (Fin n)) (S S_e : List P) :
    Matrix (Fin n) (Fin (orthSpanDim (realifyCols
      (Matrix.fromCols (snapshotMatrix A b S_e) (snapshotMatrix A b S))))) ℂ :=
  realEmbedMatrix (orthSpanMatrix (realifyCols
    (Matrix.fromCols (snapshotMatrix A b S_e) (snapshotMatrix A b S))))

/-- Primary error estimator `η(S, S_e, μ) = ‖ẽ(μ)‖` using realified orthonormal bases. -/
noncomputable def alg1RealifiedEta (A : P → Matrix (Fin n) (Fin n) ℂ)
    (b : P → EuclideanSpace ℂ (Fin n)) (state : List P × List P) (μ : P) : ℝ :=
  ‖residualRomApprox (A μ) (b μ) (alg1RealifiedPrimaryBasis A b state.1)
    (alg1RealifiedErrBasis A b state.1 state.2)‖

/-- Residual-ROM indicator `‖r_e(μ)‖` using realified orthonormal bases. -/
noncomputable def alg1RealifiedErrResidualNorm (A : P → Matrix (Fin n) (Fin n) ℂ)
    (b : P → EuclideanSpace ℂ (Fin n)) (state : List P × List P) (μ : P) : ℝ :=
  let V := alg1RealifiedPrimaryBasis A b state.1
  let V_e := alg1RealifiedErrBasis A b state.1 state.2
  ‖(A μ).linearResidual ((A μ).linearResidual (b μ) (galerkinApprox (A μ) (b μ) V))
    (residualRomApprox (A μ) (b μ) V V_e)‖

private lemma range_alg1RealifiedPrimaryBasis (A : P → Matrix (Fin n) (Fin n) ℂ)
    (b : P → EuclideanSpace ℂ (Fin n)) (S : List P) :
    LinearMap.range (alg1RealifiedPrimaryBasis A b S).mulVecLin =
      LinearMap.range (realEmbedMatrix (realifyCols (snapshotMatrix A b S))).mulVecLin :=
  range_mulVecLin_realEmbedMatrix_eq_of_eq (range_mulVecLin_orthSpanMatrix _)
private lemma range_alg1RealifiedErrBasis (A : P → Matrix (Fin n) (Fin n) ℂ)
    (b : P → EuclideanSpace ℂ (Fin n)) (S S_e : List P) :
    LinearMap.range (alg1RealifiedErrBasis A b S S_e).mulVecLin =
      LinearMap.range (realEmbedMatrix (realifyCols
        (Matrix.fromCols (snapshotMatrix A b S_e) (snapshotMatrix A b S)))).mulVecLin :=
  range_mulVecLin_realEmbedMatrix_eq_of_eq (range_mulVecLin_orthSpanMatrix _)

private lemma isUnit_map_ofReal_of_posDef {m : Type*} [Fintype m] [DecidableEq m]
    {D : Matrix m m ℝ} (hD : D.PosDef) : IsUnit (D.map Complex.ofReal) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have heq : (D.map Complex.ofReal).det = Complex.ofRealHom D.det :=
    (RingHom.map_det Complex.ofRealHom D).symm
  rw [heq]; exact ((Matrix.isUnit_iff_isUnit_det D).mp hD.isUnit).map Complex.ofRealHom
private lemma isUnit_galerkinMatrix_realEmbed_of_posDef {k : ℕ}
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef) {Q : Matrix (Fin n) (Fin k) ℝ}
    (hQ : Function.Injective Q.mulVecLin) :
    IsUnit (galerkinMatrix (D.map Complex.ofReal) (realEmbedMatrix Q)) := by
  have hPosQ : (galerkinMatrix D Q).PosDef := by
    rw [show galerkinMatrix D Q = ReducedBasis.galerkinMatrix D Q by
      rw [galerkinMatrix_def, ReducedBasis.galerkinMatrix_def]]
    exact ReducedBasis.posDef_galerkinMatrix hD hQ
  rw [galerkinMatrix_realEmbedMatrix]; exact isUnit_map_ofReal_of_posDef hPosQ

/-- Snapshot exactness of `alg1RealifiedEta` at any sampled primary parameter `μ ∈ S`. -/
theorem alg1RealifiedEta_eq_zero_of_mem_fst (A : P → Matrix (Fin n) (Fin n) ℂ)
    (b : P → EuclideanSpace ℂ (Fin n)) {S S_e : List P} {μ : P} (hμ : μ ∈ S)
    (hA : IsUnit (A μ))
    (hRed : IsUnit (galerkinMatrix (A μ) (alg1RealifiedPrimaryBasis A b S)))
    (hRedE : IsUnit (galerkinMatrix (A μ) (alg1RealifiedErrBasis A b S S_e))) :
    alg1RealifiedEta A b (S, S_e) μ = 0 := by
  have hrange : (A μ)⁻¹ *ᵥ (b μ).ofLp ∈
      LinearMap.range (alg1RealifiedPrimaryBasis A b S).mulVecLin := by
    rw [range_alg1RealifiedPrimaryBasis]
    exact range_mulVecLin_le_realEmbed_realifyCols _ (snapshot_mem_range_snapshotMatrix A b hμ)
  rw [alg1RealifiedEta, (snapshot_reproduction_primary_inv hA hrange hRed hRedE).2.2, norm_zero]

/-- **Unconditional convergence of the realified paired greedy loop on real-SPD complex
pencils**: when each `A μ` equals `Complex.ofRealHom` mapped over a real positive definite
matrix `D μ`, realified Galerkin matrices remain invertible and the greedy loop converges
within `Ξ.card` steps. -/
theorem alg1Realified_posDef_converges_at_card {Ξ : Finset P} (hΞ : Ξ.Nonempty)
    (D : P → Matrix (Fin n) (Fin n) ℝ) (A : P → Matrix (Fin n) (Fin n) ℂ)
    (b : P → EuclideanSpace ℂ (Fin n)) {tol : ℝ} (htol : 0 ≤ tol) {μ₀ μ_e0 : P}
    (hμ₀ : μ₀ ∈ Ξ) (hμ_e0 : μ_e0 ∈ Ξ)
    (hAD : ∀ μ ∈ Ξ, A μ = (D μ).map Complex.ofReal) (hPos : ∀ μ ∈ Ξ, (D μ).PosDef) :
    let final := alg1GreedyIter Ξ hΞ (alg1RealifiedEta A b)
      (alg1RealifiedErrResidualNorm A b) tol μ₀ μ_e0 Ξ.card
    alg1GreedyStep Ξ hΞ (alg1RealifiedEta A b) (alg1RealifiedErrResidualNorm A b)
        tol final = final ∧
      final.1.Nodup ∧ (∀ μ ∈ final.1, μ ∈ Ξ) ∧ (∀ μ ∈ final.2, μ ∈ Ξ) ∧
      (1 ≤ final.1.length ∧ final.1.length ≤ Ξ.card) ∧
      (∀ μ ∈ Ξ, alg1RealifiedEta A b final μ ≤ tol) := by
  have hA : ∀ μ ∈ Ξ, IsUnit (A μ) := fun μ hμ ↦
    (hAD μ hμ).symm ▸ isUnit_map_ofReal_of_posDef (hPos μ hμ)
  have hconv := alg1GreedyIter_converges_at_card_within hΞ htol
    (η := alg1RealifiedEta A b) (r_e_ind := alg1RealifiedErrResidualNorm A b)
    (fun S S_e _ hsub1 _ μ hμ ↦ by
      have hμΞ := hsub1 μ hμ
      have hRed : IsUnit (galerkinMatrix (A μ) (alg1RealifiedPrimaryBasis A b S)) := by
        rw [hAD μ hμΞ]
        exact isUnit_galerkinMatrix_realEmbed_of_posDef (hPos μ hμΞ)
          (orthSpanMatrix_mulVecLin_injective _)
      have hRedE : IsUnit (galerkinMatrix (A μ) (alg1RealifiedErrBasis A b S S_e)) := by
        rw [hAD μ hμΞ]
        exact isUnit_galerkinMatrix_realEmbed_of_posDef (hPos μ hμΞ)
          (orthSpanMatrix_mulVecLin_injective _)
      rw [alg1RealifiedEta_eq_zero_of_mem_fst A b hμ (hA μ hμΞ) hRed hRedE])
    hμ₀ hμ_e0
  exact ⟨hconv.1, hconv.2.1, hconv.2.2.1, hconv.2.2.2.1, hconv.2.2.2.2.1, hconv.2.2.2.2.2.2⟩

end RealifiedComplexAlg1

/-! ### 4. Section 5 Affine Parametric Maxwell FEM Systems and Concrete Witnesses -/

section AffineMaxwellFEM
variable {n r p : Type*}

/-- Frequency-domain affine FEM Maxwell matrix `A(s) = S + s U + s² T`. -/
def maxwellAffineMatrix (S U T : Matrix n n ℂ) (s : ℂ) : Matrix n n ℂ := S + s • U + (s ^ 2) • T

/-- Definitional unfolding of `maxwellAffineMatrix`. -/
theorem maxwellAffineMatrix_def (S U T : Matrix n n ℂ) (s : ℂ) :
    maxwellAffineMatrix S U T s = S + s • U + (s ^ 2) • T := by rfl

@[simp, grind =] theorem maxwellAffineMatrix_apply (S U T : Matrix n n ℂ) (s : ℂ) (i j : n) :
    maxwellAffineMatrix S U T s i j = S i j + s * U i j + s ^ 2 * T i j := by
  simp [maxwellAffineMatrix_def]

@[simp, grind =] theorem maxwellAffineMatrix_zero_mid (S T : Matrix n n ℂ) (s : ℂ) :
    maxwellAffineMatrix S 0 T s = S + (s ^ 2) • T := by simp [maxwellAffineMatrix_def]

/-- Frequency-domain multi-port excitation matrix `B(s) = s Q`. -/
def maxwellAffineRhs (Q : Matrix n p ℂ) (s : ℂ) : Matrix n p ℂ := s • Q

/-- Definitional unfolding of `maxwellAffineRhs`. -/
theorem maxwellAffineRhs_def (Q : Matrix n p ℂ) (s : ℂ) : maxwellAffineRhs Q s = s • Q := by rfl

@[simp, grind =] theorem maxwellAffineRhs_apply (Q : Matrix n p ℂ) (s : ℂ) (i : n) (j : p) :
    maxwellAffineRhs Q s i j = s * Q i j := by rfl

/-- Three-parameter inline dielectric resonator filter FEM matrix
`S + s U + s² (T₀ + (d₁ / d_ref) T₁ + (d₂ / d_ref) T₂)`. -/
noncomputable def threeParamMaxwellMatrix (S U T₀ T₁ T₂ : Matrix n n ℂ)
    (d_ref s d₁ d₂ : ℂ) : Matrix n n ℂ :=
  S + s • U + (s ^ 2) • (T₀ + (d₁ / d_ref) • T₁ + (d₂ / d_ref) • T₂)

/-- Definitional unfolding of `threeParamMaxwellMatrix`. -/
theorem threeParamMaxwellMatrix_def (S U T₀ T₁ T₂ : Matrix n n ℂ) (d_ref s d₁ d₂ : ℂ) :
    threeParamMaxwellMatrix S U T₀ T₁ T₂ d_ref s d₁ d₂ =
      S + s • U + (s ^ 2) • (T₀ + (d₁ / d_ref) • T₁ + (d₂ / d_ref) • T₂) := by rfl

@[simp, grind =] theorem threeParamMaxwellMatrix_apply (S U T₀ T₁ T₂ : Matrix n n ℂ)
    (d_ref s d₁ d₂ : ℂ) (i j : n) :
    threeParamMaxwellMatrix S U T₀ T₁ T₂ d_ref s d₁ d₂ i j =
      S i j + s * U i j + s ^ 2 * (T₀ i j + (d₁ / d_ref) * T₁ i j + (d₂ / d_ref) * T₂ i j) := by
  simp [threeParamMaxwellMatrix_def]; ring

/-- Galerkin projection commutes with the frequency-domain affine Maxwell matrix pencil
`maxwellAffineMatrix`. -/
theorem galerkinMatrix_maxwellAffineMatrix [Fintype n] (S U T : Matrix n n ℂ)
    (V : Matrix n r ℂ) (s : ℂ) :
    galerkinMatrix (maxwellAffineMatrix S U T s) V =
      maxwellAffineMatrix (galerkinMatrix S V) (galerkinMatrix U V) (galerkinMatrix T V) s := by
  rw [maxwellAffineMatrix_def, galerkinMatrix_add_left, galerkinMatrix_add_left,
    galerkinMatrix_smul_left, galerkinMatrix_smul_left, maxwellAffineMatrix_def]

/-- Galerkin projection of a lossless cavity Maxwell pencil (`U = 0`). -/
theorem galerkinMatrix_maxwellAffineMatrix_cavity [Fintype n] (S T : Matrix n n ℂ)
    (V : Matrix n r ℂ) (s : ℂ) :
    galerkinMatrix (maxwellAffineMatrix S 0 T s) V =
      galerkinMatrix S V + (s ^ 2) • galerkinMatrix T V := by
  rw [galerkinMatrix_maxwellAffineMatrix, galerkinMatrix_zero_left, maxwellAffineMatrix_zero_mid]

/-- Galerkin projection commutes with the three-parameter Maxwell matrix pencil
`threeParamMaxwellMatrix`. -/
theorem galerkinMatrix_threeParamMaxwellMatrix [Fintype n] (S U T₀ T₁ T₂ : Matrix n n ℂ)
    (V : Matrix n r ℂ) (d_ref s d₁ d₂ : ℂ) :
    galerkinMatrix (threeParamMaxwellMatrix S U T₀ T₁ T₂ d_ref s d₁ d₂) V =
      threeParamMaxwellMatrix (galerkinMatrix S V) (galerkinMatrix U V)
        (galerkinMatrix T₀ V) (galerkinMatrix T₁ V) (galerkinMatrix T₂ V) d_ref s d₁ d₂ := by
  rw [threeParamMaxwellMatrix_def, galerkinMatrix_add_left, galerkinMatrix_add_left,
    galerkinMatrix_smul_left, galerkinMatrix_smul_left, galerkinMatrix_add_left,
    galerkinMatrix_add_left, galerkinMatrix_smul_left, galerkinMatrix_smul_left,
    threeParamMaxwellMatrix_def]

/-- Galerkin reduced right-hand side commutes with `maxwellAffineRhs`. -/
theorem galerkinMatrixRhs_maxwellAffineRhs [Fintype n] (Q : Matrix n p ℂ)
    (V : Matrix n r ℂ) (s : ℂ) :
    galerkinMatrixRhs (maxwellAffineRhs Q s) V = maxwellAffineRhs (galerkinMatrixRhs Q V) s := by
  rw [maxwellAffineRhs_def, galerkinMatrixRhs_def, Matrix.mul_smul, ← galerkinMatrixRhs_def,
    maxwellAffineRhs_def]

/-- Complex Galerkin projection of a real-matrix affine Maxwell pencil on a real-embedded basis
equals the complexified real Galerkin pencil. -/
theorem galerkinMatrix_maxwellAffineMatrix_realEmbed [Fintype n] (S U T : Matrix n n ℝ)
    (Vtilde : Matrix n r ℝ) (s : ℂ) :
    galerkinMatrix (maxwellAffineMatrix (S.map Complex.ofReal) (U.map Complex.ofReal)
        (T.map Complex.ofReal) s) (realEmbedMatrix Vtilde) =
      maxwellAffineMatrix ((galerkinMatrix S Vtilde).map Complex.ofReal)
        ((galerkinMatrix U Vtilde).map Complex.ofReal)
        ((galerkinMatrix T Vtilde).map Complex.ofReal) s := by
  rw [galerkinMatrix_maxwellAffineMatrix, galerkinMatrix_realEmbedMatrix,
    galerkinMatrix_realEmbedMatrix, galerkinMatrix_realEmbedMatrix]

end AffineMaxwellFEM

section Witnesses

private lemma inv_mulVec_eq_of_isUnit {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsUnit A) {b x : Fin n → ℂ} (hx : A *ᵥ x = b) : A⁻¹ *ᵥ b = x := by
  have hdet := (Matrix.isUnit_iff_isUnit_det A).mp hA
  rw [← hx, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]

/-- **Non-vacuous `Fin 2` witness of paired greedy convergence on a cavity Maxwell system**. -/
theorem exists_maxwell_alg1_fin_two_witness :
    let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun μ ↦
      maxwellAffineMatrix (diagonal ![5, 6]) 0 (diagonal ![1, 1])
        (if μ = 0 then Complex.I else 2 * Complex.I)
    let b : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun μ ↦
      if μ = 0 then WithLp.toLp 2 ![4, 0] else WithLp.toLp 2 ![0, 2]
    let Ξ : Finset (Fin 2) := Finset.univ; let hΞ : Ξ.Nonempty := ⟨0, Finset.mem_univ 0⟩
    let tol : ℝ := 1 / 2
    let final := alg1GreedyIter Ξ hΞ (alg1RealifiedEta A b)
      (alg1RealifiedErrResidualNorm A b) tol 0 1 Ξ.card
    (0 : Fin 2) ≠ 1 ∧
      alg1GreedyStep Ξ hΞ (alg1RealifiedEta A b)
        (alg1RealifiedErrResidualNorm A b) tol final = final ∧
      final.1.Nodup ∧ (1 ≤ final.1.length ∧ final.1.length ≤ Ξ.card) ∧
      ∀ μ ∈ Ξ, alg1RealifiedEta A b final μ ≤ tol := by
  let D : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun μ ↦
    if μ = 0 then diagonal ![4, 5] else diagonal ![1, 2]
  let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun μ ↦
    maxwellAffineMatrix (diagonal ![5, 6]) 0 (diagonal ![1, 1])
      (if μ = 0 then Complex.I else 2 * Complex.I)
  let b : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun μ ↦
    if μ = 0 then WithLp.toLp 2 ![4, 0] else WithLp.toLp 2 ![0, 2]
  have hAD : ∀ μ ∈ (Finset.univ : Finset (Fin 2)), A μ = (D μ).map Complex.ofReal := by
    intro μ _; fin_cases μ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [A, D, mul_pow, Complex.I_sq] <;> norm_num
  have hPos : ∀ μ ∈ (Finset.univ : Finset (Fin 2)), (D μ).PosDef := by
    intro μ _; fin_cases μ <;> exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hconv := alg1Realified_posDef_converges_at_card ⟨0, Finset.mem_univ 0⟩ D A b
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (Finset.mem_univ 0) (Finset.mem_univ 1) hAD hPos
  exact ⟨by decide, hconv.1, hconv.2.1, hconv.2.2.2.2.1, hconv.2.2.2.2.2⟩

/-- **Non-vacuous `Fin 3` witness of paired greedy enrichment with strict `μ* ≠ μ_e*` separation
and convergence**. -/
theorem exists_maxwell_alg1_fin_three_witness :
    let A : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ := fun μ ↦
      maxwellAffineMatrix (diagonal ![5, 5, 5]) 0 (diagonal ![1, 1, 1])
        (if μ = 0 then Complex.I else if μ = 1 then 2 * Complex.I else 0)
    let b : Fin 3 → EuclideanSpace ℂ (Fin 3) := fun μ ↦
      if μ = 0 then WithLp.toLp 2 ![4, 0, 0]
      else if μ = 1 then WithLp.toLp 2 ![0, 2, 0] else WithLp.toLp 2 ![0, 5, 5]
    let Ξ : Finset (Fin 3) := Finset.univ; let hΞ : Ξ.Nonempty := ⟨0, Finset.mem_univ 0⟩
    let tol : ℝ := 1 / 2
    let st0 := alg1GreedyIter Ξ hΞ (alg1RealifiedEta A b)
      (alg1RealifiedErrResidualNorm A b) tol 0 1 0
    let final := alg1GreedyIter Ξ hΞ (alg1RealifiedEta A b)
      (alg1RealifiedErrResidualNorm A b) tol 0 1 Ξ.card
    alg1NextPrimary Ξ hΞ (alg1RealifiedEta A b) st0 ≠
      alg1NextErr Ξ hΞ (alg1RealifiedErrResidualNorm A b) st0 ∧
      alg1GreedyStep Ξ hΞ (alg1RealifiedEta A b)
        (alg1RealifiedErrResidualNorm A b) tol final = final ∧
      final.1.Nodup ∧ ∀ μ ∈ Ξ, alg1RealifiedEta A b final μ ≤ tol := by
  let D : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ := fun μ ↦
    if μ = 0 then diagonal ![4, 4, 4]
    else if μ = 1 then diagonal ![1, 1, 1] else diagonal ![5, 5, 5]
  let A : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ := fun μ ↦
    maxwellAffineMatrix (diagonal ![5, 5, 5]) 0 (diagonal ![1, 1, 1])
      (if μ = 0 then Complex.I else if μ = 1 then 2 * Complex.I else 0)
  let b : Fin 3 → EuclideanSpace ℂ (Fin 3) := fun μ ↦
    if μ = 0 then WithLp.toLp 2 ![4, 0, 0]
    else if μ = 1 then WithLp.toLp 2 ![0, 2, 0] else WithLp.toLp 2 ![0, 5, 5]
  let Ξ : Finset (Fin 3) := Finset.univ; let hΞ : Ξ.Nonempty := ⟨0, Finset.mem_univ 0⟩
  have hAD : ∀ μ ∈ Ξ, A μ = (D μ).map Complex.ofReal := by
    intro μ _; fin_cases μ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [A, D, mul_pow, Complex.I_sq] <;> norm_num
  have hPos : ∀ μ ∈ Ξ, (D μ).PosDef := by
    intro μ _; fin_cases μ <;> exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hA : ∀ μ ∈ Ξ, IsUnit (A μ) := fun μ hμ ↦
    (hAD μ hμ).symm ▸ isUnit_map_ofReal_of_posDef (hPos μ hμ)
  have hRedE : ∀ S S_e (μ : Fin 3),
      IsUnit (galerkinMatrix (A μ) (alg1RealifiedErrBasis A b S S_e)) := fun S S_e μ ↦ by
    rw [hAD μ (Finset.mem_univ μ)]
    exact isUnit_galerkinMatrix_realEmbed_of_posDef (hPos μ (Finset.mem_univ μ))
      (orthSpanMatrix_mulVecLin_injective _)
  let V := alg1RealifiedPrimaryBasis A b [0]; let V_e := alg1RealifiedErrBasis A b [0] [1]
  have hAk (k : Fin 3) : A k = (D k).map Complex.ofReal := hAD k (Finset.mem_univ k)
  have hx0 : (A 0)⁻¹ *ᵥ (b 0).ofLp = ![1, 0, 0] := inv_mulVec_eq_of_isUnit
    (hA 0 (Finset.mem_univ 0))
    (by rw [hAk 0]; ext i; fin_cases i <;> simp [D, b, Matrix.mulVec_diagonal])
  have hx1 : (A 1)⁻¹ *ᵥ (b 1).ofLp = ![0, 2, 0] := inv_mulVec_eq_of_isUnit
    (hA 1 (Finset.mem_univ 1))
    (by rw [hAk 1]; ext i; fin_cases i <;> simp [D, b, Matrix.mulVec_diagonal])
  have hM0 : snapshotMatrix A b [0] = Matrix.of fun i _ ↦ (![1, 0, 0] : Fin 3 → ℂ) i := by
    ext i j; fin_cases j; change ((A 0)⁻¹ *ᵥ (b 0).ofLp) i = _; rw [hx0]; rfl
  have hM1 : snapshotMatrix A b [1] = Matrix.of fun i _ ↦ (![0, 2, 0] : Fin 3 → ℂ) i := by
    ext i j; fin_cases j; change ((A 1)⁻¹ *ᵥ (b 1).ofLp) i = _; rw [hx1]; rfl
  have hVe_coord : ∀ y : Fin 3 → ℂ, y ∈ LinearMap.range V_e.mulVecLin → y 2 = 0 := by
    intro y hy; rw [range_alg1RealifiedErrBasis, hM0, hM1] at hy; obtain ⟨c, hc⟩ := hy
    change realEmbedMatrix (realifyCols (Matrix.fromCols
      (Matrix.of fun i (_ : Fin 1) ↦ (![0, 2, 0] : Fin 3 → ℂ) i)
      (Matrix.of fun i (_ : Fin 1) ↦ (![1, 0, 0] : Fin 3 → ℂ) i))) *ᵥ c = y at hc
    rw [← hc]; simp [realEmbedMatrix_apply, realifyCols_apply, Matrix.mulVec, dotProduct]
  have hV_coord : ∀ y : Fin 3 → ℂ, y ∈ LinearMap.range V.mulVecLin → y 1 = 0 ∧ y 2 = 0 := by
    intro y hy; rw [range_alg1RealifiedPrimaryBasis, hM0] at hy; obtain ⟨c, hc⟩ := hy
    change realEmbedMatrix (realifyCols (Matrix.of fun i (_ : Fin 1) ↦
      (![1, 0, 0] : Fin 3 → ℂ) i)) *ᵥ c = y at hc
    rw [← hc]; simp [realEmbedMatrix_apply, realifyCols_apply, Matrix.mulVec, dotProduct]
  have hxhat_zero : ∀ k : Fin 3, (b k).ofLp 0 = 0 → galerkinApprox (A k) (b k) V = 0 := by
    intro k hk; rw [galerkinApprox_def]
    have hrhs0 : galerkinRhs (b k) V = 0 := by
      apply WithLp.ofLp_injective 2; ext j; rw [galerkinRhs_apply, PiLp.zero_apply]
      have hcol : V 1 j = 0 ∧ V 2 j = 0 :=
        hV_coord (V.col j) ⟨Pi.single j 1, by ext i; simp [Matrix.mulVec_single]⟩
      simp [dotProduct, Fin.sum_univ_three, hk, hcol.1, hcol.2]
    rw [hrhs0, map_zero, liftReducedVec_zero]
  have hxhat1 := hxhat_zero 1 rfl; have hxhat2 := hxhat_zero 2 rfl
  have heta0 : alg1RealifiedEta A b ([0], [1]) 0 = 0 := by
    have hRed0 : IsUnit (galerkinMatrix (A 0) V) := by
      rw [hAD 0 (Finset.mem_univ 0)]
      exact isUnit_galerkinMatrix_realEmbed_of_posDef (hPos 0 (Finset.mem_univ 0))
        (orthSpanMatrix_mulVecLin_injective _)
    exact alg1RealifiedEta_eq_zero_of_mem_fst A b (List.mem_singleton.mpr rfl)
      (hA 0 (Finset.mem_univ 0)) hRed0 (hRedE [0] [1] 0)
  have hres_rom_eq : ∀ (k : Fin 3) (v : Fin 3 → ℂ),
      v ∈ LinearMap.range V_e.mulVecLin → galerkinApprox (A k) (b k) V = 0 →
      (∀ y ∈ LinearMap.range V_e.mulVecLin, y ⬝ᵥ (A k *ᵥ v) = y ⬝ᵥ (b k).ofLp) →
      residualRomApprox (A k) (b k) V V_e = WithLp.toLp 2 v := by
    rintro k v ⟨w, hw⟩ hxhat hdot; change V_e *ᵥ w = v at hw
    have hsol : IsGalerkinRomSol (A k)
        ((A k).linearResidual (b k) (galerkinApprox (A k) (b k) V)) V_e (WithLp.toLp 2 w) := by
      rw [hxhat, Matrix.linearResidual_zero_right, isGalerkinRomSol_iff_mulVec,
        galerkinMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      change V_eᵀ *ᵥ (A k *ᵥ (V_e *ᵥ w)) = V_eᵀ *ᵥ (b k).ofLp; rw [hw]; ext j
      exact hdot (V_e.col j) ⟨Pi.single j 1, by ext i; simp [Matrix.mulVec_single]⟩
    rw [residualRomApprox_def, ← liftReducedVec_eq_galerkinApprox (hRedE [0] [1] k) hsol]
    exact WithLp.ofLp_injective 2 (by rw [ofLp_liftReducedVec]; exact hw)
  have hmem1 : (![0, 2, 0] : Fin 3 → ℂ) ∈ LinearMap.range V_e.mulVecLin := by
    rw [range_alg1RealifiedErrBasis]
    exact ((le_sup_left.trans_eq (range_mulVecLin_fromCols (snapshotMatrix A b [1])
      (snapshotMatrix A b [0])).symm).trans (range_mulVecLin_le_realEmbed_realifyCols _))
      (hx1 ▸ snapshot_mem_range_snapshotMatrix A b (List.mem_singleton.mpr rfl))
  have heTilde1 : residualRomApprox (A 1) (b 1) V V_e = WithLp.toLp 2 ![0, 2, 0] :=
    hres_rom_eq 1 ![0, 2, 0] hmem1 hxhat1 fun y _ ↦ by
      have hvec : A 1 *ᵥ ![0, 2, 0] = (b 1).ofLp := by
        rw [hAk 1]; ext i; fin_cases i <;> simp [D, b, Matrix.mulVec_diagonal]
      rw [hvec]
  have hnorm3 : ∀ (x : Fin 3 → ℂ) (r : ℝ), 0 ≤ r →
      ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2 = r ^ 2 → ‖WithLp.toLp 2 x‖ = r := by
    intro x r hr hsq
    have h : ‖WithLp.toLp 2 x‖ ^ 2 = r ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simpa [Fin.sum_univ_three] using hsq
    nlinarith [norm_nonneg (WithLp.toLp 2 x)]
  have heta1 : alg1RealifiedEta A b ([0], [1]) 1 = 2 := by
    rw [alg1RealifiedEta, heTilde1]; exact hnorm3 _ 2 (by norm_num) (by norm_num)
  have hre1 : alg1RealifiedErrResidualNorm A b ([0], [1]) 1 = 0 := by
    rw [alg1RealifiedErrResidualNorm, hxhat1, Matrix.linearResidual_zero_right, heTilde1]
    have hzero : (A 1).linearResidual (b 1) (WithLp.toLp 2 ![0, 2, 0]) = 0 := by
      rw [Matrix.linearResidual_eq_zero_iff]; apply WithLp.ofLp_injective 2
      change A 1 *ᵥ ![0, 2, 0] = (b 1).ofLp
      rw [hAk 1]; ext i; fin_cases i <;> simp [D, b, Matrix.mulVec_diagonal]
    rw [hzero, norm_zero]
  have hmem2 : (![0, 1, 0] : Fin 3 → ℂ) ∈ LinearMap.range V_e.mulVecLin := by
    have hsmul : (![0, 1, 0] : Fin 3 → ℂ) = (1 / 2 : ℂ) • ![0, 2, 0] := by
      ext i; fin_cases i <;> simp
    rw [hsmul]; exact Submodule.smul_mem _ _ hmem1
  have heTilde2 : residualRomApprox (A 2) (b 2) V V_e = WithLp.toLp 2 ![0, 1, 0] :=
    hres_rom_eq 2 ![0, 1, 0] hmem2 hxhat2 fun y hy ↦ by
      have hcol := hVe_coord y hy
      rw [hAk 2]; simp [D, dotProduct, Fin.sum_univ_three, b, Matrix.mulVec_diagonal, hcol]
  have heta2 : alg1RealifiedEta A b ([0], [1]) 2 = 1 := by
    rw [alg1RealifiedEta, heTilde2]; exact hnorm3 _ 1 (by norm_num) (by norm_num)
  have hre2 : alg1RealifiedErrResidualNorm A b ([0], [1]) 2 = 5 := by
    rw [alg1RealifiedErrResidualNorm, hxhat2, Matrix.linearResidual_zero_right, heTilde2]
    have hres2 : (A 2).linearResidual (b 2) (WithLp.toLp 2 ![0, 1, 0]) =
        WithLp.toLp 2 ![0, 0, 5] := by
      apply WithLp.ofLp_injective 2; rw [Matrix.ofLp_linearResidual, hAk 2]
      ext i; fin_cases i <;> simp [D, b, Matrix.mulVec_diagonal]
    rw [hres2]; exact hnorm3 _ 5 (by norm_num) (by norm_num)
  have hprim : alg1NextPrimary Ξ hΞ (alg1RealifiedEta A b) ([0], [1]) = 1 := by
    refine ReducedBasis.greedyArgmax_eq_of_forall_lt hΞ (Finset.mem_univ 1) fun μ _ hne ↦ ?_
    fin_cases μ
    · change alg1RealifiedEta A b ([0], [1]) 0 < alg1RealifiedEta A b ([0], [1]) 1
      rw [heta0, heta1]; norm_num
    · exact absurd rfl hne
    · change alg1RealifiedEta A b ([0], [1]) 2 < alg1RealifiedEta A b ([0], [1]) 1
      rw [heta2, heta1]; norm_num
  have herr : alg1NextErr Ξ hΞ (alg1RealifiedErrResidualNorm A b) ([0], [1]) ≠ 1 :=
    alg1NextErr_ne_of_le_zero_of_exists_pos hΞ (by rw [hre1])
      ⟨2, Finset.mem_univ 2, by rw [hre2]; norm_num⟩
  have hdiff : alg1NextPrimary Ξ hΞ (alg1RealifiedEta A b) ([0], [1]) ≠
      alg1NextErr Ξ hΞ (alg1RealifiedErrResidualNorm A b) ([0], [1]) := by
    rw [hprim]; exact herr.symm
  have hconv := alg1Realified_posDef_converges_at_card hΞ D A b
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (Finset.mem_univ 0) (Finset.mem_univ 1) hAD hPos
  exact ⟨hdiff, hconv.1, hconv.2.1, hconv.2.2.2.2.2⟩

end Witnesses

end Papers.arxiv_2104_12802
