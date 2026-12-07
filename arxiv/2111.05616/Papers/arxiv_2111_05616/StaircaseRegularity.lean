module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Candan Güdücü, Jörg Liesen, Volker
   Mehrmann, Daniel B. Szyld, "On Non-Hermitian Positive (Semi)Definite Linear Algebraic Systems
   Arising from Dissipative Hamiltonian DAEs", arXiv:2111.05616,
   https://arxiv.org/abs/2111.05616, DOI: https://doi.org/10.1137/21m1458594. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05616.StaircaseDAE

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Unitary Dimension Invariance, Regularity, and IVP Uniqueness

Formalization under standard Lean axioms of unitary block-dimension invariance, matrix-pencil
regularity, and initial-value problem trajectory uniqueness for constant-coefficient linear
dissipative Hamiltonian differential-algebraic systems from Candan Güdücü, Jörg Liesen, Volker
Mehrmann, and Daniel B. Szyld, *On Non-Hermitian Positive (Semi)Definite Linear Algebraic Systems
Arising from Dissipative Hamiltonian DAEs* (`arXiv:2111.05616v3`):

1. **Unitary invariance of block dimensions**: uniqueness of `(n₁, n₂, n₃, n₄, n₅)` across all
   staircase decompositions (`StaircaseForm.dims_unique`) via intrinsic subspace dimensions
   (`finrank_ker_E`, `finrank_range_E`, `finrank_ker_E_inf_comap_range_E`, `finrank_commonKer`).
2. **Pencil regularity and IVP trajectory uniqueness**: equivalence of pencil regularity with
   `n₅ = 0` and trivial common kernel (`isRegular_iff_n₅_eq_zero`, `isRegular_iff_ker_eq_bot`),
   invertibility of `λ E - (J - R)` for `Re λ > 0` and of the implicit midpoint matrix for `τ > 0`
   (`isUnit_pencil_of_isRegular`, `isUnit_midpointMatrix_of_isRegular`), and equivalence of
   `IsRegular` (`n₅ = 0`) with forward initial-value problem solution uniqueness
   (`ivp_unique_on_Ici_of_isRegular`, `exists_distinct_homogeneous_ivp_of_not_isRegular`,
   `isRegular_iff_ivp_unique_on_Ici`, `isRegular_iff_homogeneous_ivp_unique_on_Ici`).

## Source correspondence

- `glms.tex`:
  - Section 2, line 240: equivalence of unique solvability of the initial value problem (2.4)
    (versus arbitrary fifth-block coordinate $\tilde{x}_5$) with $n_5 = 0$ and regularity of
    $\lambda E - (J - R)$.
-/

public section

open Matrix
open scoped Matrix InnerProductSpace MatrixOrder ComplexOrder

namespace Papers.arxiv_2111_05616

namespace DHDAESystem

section Helpers
variable {ι : Type*} [Fintype ι] {𝕜 : Type*} [RCLike 𝕜]

private lemma isUnit_iff_forall_mulVec_eq_zero [DecidableEq ι] {M : Matrix ι ι 𝕜} :
    IsUnit M ↔ ∀ v : ι → 𝕜, M *ᵥ v = 0 → v = 0 := by
  refine ⟨fun hu v hv ↦ Matrix.eq_zero_of_mulVec_eq_zero
    ((Matrix.isUnit_iff_isUnit_det M).mp hu).ne_zero hv, fun h ↦ ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; intro hdet
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact hv_ne (h v hv0)

private lemma star_dotProduct_mulVec (M : Matrix ι ι 𝕜) (v : ι → 𝕜) :
    star (star v ⬝ᵥ M *ᵥ v) = star v ⬝ᵥ Mᴴ *ᵥ v := by
  simp only [dotProduct, Matrix.mulVec, conjTranspose_apply, Pi.star_apply, star_sum, star_mul',
    star_star, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma re_dotProduct_skew_eq_zero {S : Matrix ι ι 𝕜} (hS : S = -Sᴴ) (v : ι → 𝕜) :
    RCLike.re (star v ⬝ᵥ S *ᵥ v) = 0 := by
  have hSh : Sᴴ = -S := by conv_lhs => rw [hS]; rw [conjTranspose_neg, conjTranspose_conjTranspose]
  have hre := congr_arg RCLike.re (show star (star v ⬝ᵥ S *ᵥ v) = -(star v ⬝ᵥ S *ᵥ v) by
    rw [star_dotProduct_mulVec, hSh, neg_mulVec, dotProduct_neg])
  rw [RCLike.star_def, RCLike.conj_re, map_neg] at hre; linarith

end Helpers

/-! ### 1. Unitary invariance of staircase block dimensions -/

namespace StaircaseForm
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]
variable {sys : DHDAESystem I 𝕜} (st : sys.StaircaseForm)

private lemma isUnit_mulVec_eq_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι 𝕜} (hu : IsUnit M) (v : ι → 𝕜) : M *ᵥ v = 0 ↔ v = 0 :=
  ⟨isUnit_iff_forall_mulVec_eq_zero.mp hu v, fun h ↦ by simp [h]⟩

private lemma mulVec_V_eq_zero_iff (w : StaircaseIdx st.n₁ st.n₂ st.n₃ st.n₄ st.n₅ → 𝕜) :
    st.V *ᵥ w = 0 ↔ w = 0 :=
  ⟨fun h ↦ by simpa [mulVec_mulVec, st.conjTranspose_mul_V] using congr_arg (st.Vᴴ *ᵥ ·) h,
    fun h ↦ by simp [h]⟩

private lemma flowMatrix_mulVec_eq_zero_iff
    (w : StaircaseIdx st.n₁ st.n₂ st.n₃ st.n₄ st.n₅ → 𝕜) :
    st.flowMatrix *ᵥ w = 0 ↔ staircaseProj₁ w = 0 ∧ staircaseProj₂ w = 0 := by
  conv_lhs => rw [← staircaseVec_proj w, st.flowMatrix_def, staircaseFlow_mulVec_staircaseVec]
  rw [staircaseVec_eq_zero_iff]
  have hblk : (st.E₁₁ *ᵥ staircaseProj₁ w + st.E₁₂ *ᵥ staircaseProj₂ w = 0 ∧
      st.E₂₁ *ᵥ staircaseProj₁ w + st.E₂₂ *ᵥ staircaseProj₂ w = 0) ↔
      Matrix.fromBlocks st.E₁₁ st.E₁₂ st.E₂₁ st.E₂₂ *ᵥ
        Sum.elim (staircaseProj₁ w) (staircaseProj₂ w) = 0 := by
    rw [fromBlocks_mulVec]
    refine ⟨fun ⟨h1, h2⟩ ↦ by ext (i | j) <;> simp [h1, h2],
      fun h ↦ ⟨funext fun i ↦ congr_fun h (Sum.inl i), funext fun j ↦ congr_fun h (Sum.inr j)⟩⟩
  simp only [and_true, hblk, isUnit_mulVec_eq_zero_iff st.posDef_E₁₂.isUnit]
  refine ⟨fun h ↦ ⟨funext fun i ↦ congr_fun h (Sum.inl i),
    funext fun j ↦ congr_fun h (Sum.inr j)⟩, ?_⟩
  rintro ⟨h1, h2⟩; ext (i | j) <;> simp [h1, h2]

private lemma exists_flowMatrix_mulVec_iff
    (u : StaircaseIdx st.n₁ st.n₂ st.n₃ st.n₄ st.n₅ → 𝕜) :
    (∃ w, st.flowMatrix *ᵥ w = u) ↔
      staircaseProj₃ u = 0 ∧ staircaseProj₄ u = 0 ∧ staircaseProj₅ u = 0 := by
  constructor
  · rintro ⟨w, rfl⟩
    rw [← staircaseVec_proj w, st.flowMatrix_def, staircaseFlow_mulVec_staircaseVec]; simp
  · rintro ⟨h3, h4, h5⟩
    let M := Matrix.fromBlocks st.E₁₁ st.E₁₂ st.E₂₁ st.E₂₂
    have hM : M * M⁻¹ = 1 :=
      Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp st.posDef_E₁₂.isUnit)
    let y := M⁻¹ *ᵥ Sum.elim (staircaseProj₁ u) (staircaseProj₂ u)
    have hy : M *ᵥ Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr) =
        Sum.elim (staircaseProj₁ u) (staircaseProj₂ u) := by
      have hsum : Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr) = y := by ext (i | j) <;> rfl
      rw [hsum]; dsimp only [y]; rw [mulVec_mulVec, hM, one_mulVec]
    refine ⟨staircaseVec (y ∘ Sum.inl) (y ∘ Sum.inr) 0 0 0, ?_⟩
    rw [st.flowMatrix_def, staircaseFlow_mulVec_staircaseVec]
    have hy1 : st.E₁₁ *ᵥ (y ∘ Sum.inl) + st.E₁₂ *ᵥ (y ∘ Sum.inr) = staircaseProj₁ u := by
      ext i; simpa [M, fromBlocks_mulVec] using congr_fun hy (Sum.inl i)
    have hy2 : st.E₂₁ *ᵥ (y ∘ Sum.inl) + st.E₂₂ *ᵥ (y ∘ Sum.inr) = staircaseProj₂ u := by
      ext j; simpa [M, fromBlocks_mulVec] using congr_fun hy (Sum.inr j)
    rw [hy1, hy2, ← h3, ← h4, ← h5, staircaseVec_proj]

private lemma ker_E_iff (x : I → 𝕜) :
    sys.E *ᵥ x = 0 ↔ staircaseProj₁ (st.Vᴴ *ᵥ x) = 0 ∧ staircaseProj₂ (st.Vᴴ *ᵥ x) = 0 := by
  rw [st.eq_V_mul_flowMatrix_mul_conjTranspose, ← mulVec_mulVec, ← mulVec_mulVec,
    st.mulVec_V_eq_zero_iff, st.flowMatrix_mulVec_eq_zero_iff]

private lemma ker_E_and_drift_mem_range_iff (x : I → 𝕜) :
    (sys.E *ᵥ x = 0 ∧ ∃ y, (sys.J - sys.R) *ᵥ x = sys.E *ᵥ y) ↔
      staircaseProj₁ (st.Vᴴ *ᵥ x) = 0 ∧ staircaseProj₂ (st.Vᴴ *ᵥ x) = 0 ∧
        staircaseProj₃ (st.Vᴴ *ᵥ x) = 0 := by
  let w := st.Vᴴ *ᵥ x
  have hrange : (∃ y, (sys.J - sys.R) *ᵥ x = sys.E *ᵥ y) ↔
      ∃ z, st.flowMatrix *ᵥ z = st.driftMatrix *ᵥ w := by
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨st.Vᴴ *ᵥ y, ?_⟩
      have hv := congr_arg (st.Vᴴ *ᵥ ·) hy.symm
      simpa [w, st.eq_V_mul_flowMatrix_mul_conjTranspose,
        st.eq_V_mul_driftMatrix_mul_conjTranspose, mulVec_mulVec, ← Matrix.mul_assoc,
        st.conjTranspose_mul_V] using hv
    · rintro ⟨z, hz⟩
      refine ⟨st.V *ᵥ z, ?_⟩
      have hv := congr_arg (st.V *ᵥ ·) hz.symm
      simpa [w, st.eq_V_mul_flowMatrix_mul_conjTranspose,
        st.eq_V_mul_driftMatrix_mul_conjTranspose, mulVec_mulVec, st.V_mul_conjTranspose,
        ← Matrix.mul_assoc, Matrix.mul_assoc, st.conjTranspose_mul_V] using hv
  rw [st.ker_E_iff, hrange, st.exists_flowMatrix_mulVec_iff]
  refine ⟨fun ⟨⟨h1, h2⟩, h3, _, _⟩ ↦ ⟨h1, h2, ?_⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, ?_⟩⟩
  · have hw : w = staircaseVec 0 0 (staircaseProj₃ w) (staircaseProj₄ w) (staircaseProj₅ w) := by
      conv_lhs => rw [← staircaseVec_proj w, h1, h2]
    rw [hw, st.driftMatrix_def, staircaseDrift_mulVec_staircaseVec] at h3
    simpa [isUnit_mulVec_eq_zero_iff st.isUnit_J₃₃_sub_R₃₃] using h3
  · have hw : w = staircaseVec 0 0 0 (staircaseProj₄ w) (staircaseProj₅ w) := by
      conv_lhs => rw [← staircaseVec_proj w, h1, h2, h3]
    rw [hw, st.driftMatrix_def, staircaseDrift_mulVec_staircaseVec]; simp

private lemma commonKer_iff (x : I → 𝕜) :
    (sys.E *ᵥ x = 0 ∧ sys.J *ᵥ x = 0 ∧ sys.R *ᵥ x = 0) ↔
      staircaseProj₁ (st.Vᴴ *ᵥ x) = 0 ∧ staircaseProj₂ (st.Vᴴ *ᵥ x) = 0 ∧
        staircaseProj₃ (st.Vᴴ *ᵥ x) = 0 ∧ staircaseProj₄ (st.Vᴴ *ᵥ x) = 0 := by
  let w := st.Vᴴ *ᵥ x
  constructor
  · rintro ⟨hE, hJ, hR⟩
    obtain ⟨h1, h2⟩ := (st.ker_E_iff x).mp hE
    have hD0 : st.driftMatrix *ᵥ w = 0 := by
      have hv : st.Vᴴ *ᵥ ((sys.J - sys.R) *ᵥ x) = 0 := by simp [sub_mulVec, hJ, hR]
      simpa [w, st.eq_V_mul_driftMatrix_mul_conjTranspose, mulVec_mulVec, ← Matrix.mul_assoc,
        st.conjTranspose_mul_V] using hv
    have hw : w = staircaseVec 0 0 (staircaseProj₃ w) (staircaseProj₄ w) (staircaseProj₅ w) := by
      conv_lhs => rw [← staircaseVec_proj w, h1, h2]
    rw [hw, st.driftMatrix_def, staircaseDrift_mulVec_staircaseVec, staircaseVec_eq_zero_iff] at hD0
    have h3 : staircaseProj₃ w = 0 :=
      (isUnit_mulVec_eq_zero_iff st.isUnit_J₃₃_sub_R₃₃ _).mp (by simpa using hD0.2.2.1)
    rw [h3] at hD0
    exact ⟨h1, h2, h3, st.mulVec_J₁₄_eq_zero_iff _ |>.mp (by simpa using hD0.1)⟩
  · rintro ⟨h1, h2, h3, h4⟩
    have hx : x = st.V *ᵥ staircaseVec 0 0 0 0 (staircaseProj₅ w) := by
      calc x = st.V *ᵥ w := by simp [w, mulVec_mulVec, st.V_mul_conjTranspose]
        _ = st.V *ᵥ staircaseVec 0 0 0 0 (staircaseProj₅ w) := by
            conv_lhs => enter [2]; rw [← staircaseVec_proj w, h1, h2, h3, h4]
    rw [hx]
    refine ⟨?_, ?_, ?_⟩
    · rw [st.eq_V_mul_flowMatrix_mul_conjTranspose, mulVec_mulVec, Matrix.mul_assoc _ st.Vᴴ st.V,
        st.conjTranspose_mul_V, Matrix.mul_one, ← mulVec_mulVec, st.flowMatrix_def]; simp
    · rw [st.eq_V_mul_skewMatrix_mul_conjTranspose, mulVec_mulVec, Matrix.mul_assoc _ st.Vᴴ st.V,
        st.conjTranspose_mul_V, Matrix.mul_one, ← mulVec_mulVec, st.skewMatrix_def]; simp
    · rw [st.eq_V_mul_dissipMatrix_mul_conjTranspose, mulVec_mulVec, Matrix.mul_assoc _ st.Vᴴ st.V,
        st.conjTranspose_mul_V, Matrix.mul_one, ← mulVec_mulVec, st.dissipMatrix_def]; simp

/-- Adding an arbitrary fifth-block component `V *ᵥ [0; 0; 0; 0; y₅]` and derivative
`V *ᵥ [0; 0; 0; 0; y₅']` leaves the DAE `E x' = (J - R) x + f` unchanged. -/
theorem dae_invariant_add_block₅ (x x' f : I → 𝕜) (y₅ y₅' : Fin st.n₅ → 𝕜) :
    sys.E *ᵥ (x' + st.V *ᵥ staircaseVec 0 0 0 0 y₅') =
        (sys.J - sys.R) *ᵥ (x + st.V *ᵥ staircaseVec 0 0 0 0 y₅) + f ↔
      sys.E *ᵥ x' = (sys.J - sys.R) *ᵥ x + f := by
  have hE0 : sys.E *ᵥ (st.V *ᵥ staircaseVec 0 0 0 0 y₅') = 0 :=
    ((st.commonKer_iff _).mpr (by simp [mulVec_mulVec, st.conjTranspose_mul_V])).1
  obtain ⟨-, hJ0, hR0⟩ :=
    (st.commonKer_iff (st.V *ᵥ staircaseVec 0 0 0 0 y₅)).mpr
      (by simp [mulVec_mulVec, st.conjTranspose_mul_V])
  have hJR0 : (sys.J - sys.R) *ᵥ (st.V *ᵥ staircaseVec 0 0 0 0 y₅) = 0 := by
    rw [sub_mulVec, hJ0, hR0, sub_self]
  rw [mulVec_add, mulVec_add, hE0, hJR0, add_zero, add_zero]

private lemma finrank_eq_of_retract {α : Type*} [AddCommGroup α] [Module 𝕜 α]
    (W : Submodule 𝕜 (EuclideanSpace 𝕜 I))
    (f : α → (StaircaseIdx st.n₁ st.n₂ st.n₃ st.n₄ st.n₅ → 𝕜))
    (hf_add : ∀ a b, f (a + b) = f a + f b) (hf_smul : ∀ (c : 𝕜) a, f (c • a) = c • f a)
    (hf_mem : ∀ a, WithLp.toLp 2 (st.V *ᵥ f a) ∈ W)
    (g : (StaircaseIdx st.n₁ st.n₂ st.n₃ st.n₄ st.n₅ → 𝕜) → α) (hg_left : ∀ a, g (f a) = a)
    (hg_right : ∀ x : W, f (g (st.Vᴴ *ᵥ x.1.ofLp)) = st.Vᴴ *ᵥ x.1.ofLp) :
    Module.finrank 𝕜 W = Module.finrank 𝕜 α :=
  (LinearEquiv.symm
    { toFun := fun a ↦ ⟨WithLp.toLp 2 (st.V *ᵥ f a), hf_mem a⟩
      map_add' := fun a b ↦ Subtype.ext (WithLp.ofLp_injective 2 (by
        change st.V *ᵥ f (a + b) = st.V *ᵥ f a + st.V *ᵥ f b; rw [hf_add, mulVec_add]))
      map_smul' := fun c a ↦ Subtype.ext (WithLp.ofLp_injective 2 (by
        change st.V *ᵥ f (c • a) = c • (st.V *ᵥ f a); rw [hf_smul, mulVec_smul]))
      invFun := fun x ↦ g (st.Vᴴ *ᵥ x.1.ofLp)
      left_inv := fun a ↦ by simpa [mulVec_mulVec, st.conjTranspose_mul_V] using hg_left a
      right_inv := fun x ↦ Subtype.ext (WithLp.ofLp_injective 2 (by
        calc st.V *ᵥ f (g (st.Vᴴ *ᵥ x.1.ofLp))
            = st.V *ᵥ (st.Vᴴ *ᵥ x.1.ofLp) := by rw [hg_right x]
          _ = x.1.ofLp := by simp [mulVec_mulVec, st.V_mul_conjTranspose])) }).finrank_eq

/-- Nullity of `sys.E` equals `n₃ + n₄ + n₅`. -/
theorem finrank_ker_E :
    Module.finrank 𝕜 (LinearMap.ker sys.E.toEuclideanLin) = st.n₃ + st.n₄ + st.n₅ := by
  have h := st.finrank_eq_of_retract (α := (Fin st.n₃ → 𝕜) × (Fin st.n₄ → 𝕜) × (Fin st.n₅ → 𝕜))
    (LinearMap.ker sys.E.toEuclideanLin)
    (fun p ↦ staircaseVec 0 0 p.1 p.2.1 p.2.2)
    (fun p q ↦ by ext (((a | b) | c) | (d | f)) <;> simp [staircaseVec_def])
    (fun c p ↦ by ext (((a | b) | c) | (d | f)) <;> simp [staircaseVec_def])
    (fun p ↦ WithLp.ofLp_injective 2
      ((st.ker_E_iff _).mpr (by simp [mulVec_mulVec, st.conjTranspose_mul_V])))
    (fun w ↦ (staircaseProj₃ w, staircaseProj₄ w, staircaseProj₅ w))
    (fun p ↦ by simp)
    (fun ⟨x, hx⟩ ↦ by
      obtain ⟨h1, h2⟩ := (st.ker_E_iff x.ofLp).mp (congr_arg WithLp.ofLp hx)
      conv_rhs => rw [← staircaseVec_proj (st.Vᴴ *ᵥ x.ofLp), h1, h2])
  simpa [Module.finrank_prod, Module.finrank_fin_fun, add_assoc] using h

/-- Rank of `sys.E` equals `n₁ + n₂`. -/
theorem finrank_range_E :
    Module.finrank 𝕜 (LinearMap.range sys.E.toEuclideanLin) = st.n₁ + st.n₂ := by
  have hrn := LinearMap.finrank_range_add_finrank_ker sys.E.toEuclideanLin
  rw [st.finrank_ker_E, finrank_euclideanSpace, ← st.card_eq] at hrn
  omega

/-- Dimension of `{x ∈ ker E | (J - R) x ∈ range E}` equals `n₄ + n₅`. -/
theorem finrank_ker_E_inf_comap_range_E :
    Module.finrank 𝕜 ↥(LinearMap.ker sys.E.toEuclideanLin ⊓
      (LinearMap.range sys.E.toEuclideanLin).comap (sys.J - sys.R).toEuclideanLin) =
      st.n₄ + st.n₅ := by
  have h := st.finrank_eq_of_retract (α := (Fin st.n₄ → 𝕜) × (Fin st.n₅ → 𝕜))
    (LinearMap.ker sys.E.toEuclideanLin ⊓
      (LinearMap.range sys.E.toEuclideanLin).comap (sys.J - sys.R).toEuclideanLin)
    (fun p ↦ staircaseVec 0 0 0 p.1 p.2)
    (fun p q ↦ by ext (((a | b) | c) | (d | f)) <;> simp [staircaseVec_def])
    (fun c p ↦ by ext (((a | b) | c) | (d | f)) <;> simp [staircaseVec_def])
    (fun p ↦ by
      obtain ⟨hE, y, hy⟩ :=
        (st.ker_E_and_drift_mem_range_iff (st.V *ᵥ staircaseVec 0 0 0 p.1 p.2)).mpr
          (by simp [mulVec_mulVec, st.conjTranspose_mul_V])
      exact ⟨WithLp.ofLp_injective 2 hE, WithLp.toLp 2 y, WithLp.ofLp_injective 2 hy.symm⟩)
    (fun w ↦ (staircaseProj₄ w, staircaseProj₅ w))
    (fun p ↦ by simp)
    (fun ⟨x, hE, y, hy⟩ ↦ by
      obtain ⟨h1, h2, h3⟩ := (st.ker_E_and_drift_mem_range_iff x.ofLp).mp
        ⟨congr_arg WithLp.ofLp hE, y.ofLp, congr_arg WithLp.ofLp hy.symm⟩
      conv_rhs => rw [← staircaseVec_proj (st.Vᴴ *ᵥ x.ofLp), h1, h2, h3])
  simpa [Module.finrank_prod, Module.finrank_fin_fun] using h

/-- Dimension of the common nullspace `ker E ⊓ ker J ⊓ ker R` equals `n₅`. -/
theorem finrank_commonKer :
    Module.finrank 𝕜 ↥(LinearMap.ker sys.E.toEuclideanLin ⊓
      LinearMap.ker sys.J.toEuclideanLin ⊓ LinearMap.ker sys.R.toEuclideanLin) = st.n₅ := by
  have h := st.finrank_eq_of_retract (α := Fin st.n₅ → 𝕜)
    (LinearMap.ker sys.E.toEuclideanLin ⊓
      LinearMap.ker sys.J.toEuclideanLin ⊓ LinearMap.ker sys.R.toEuclideanLin)
    (fun p ↦ staircaseVec 0 0 0 0 p)
    (fun p q ↦ by ext (((a | b) | c) | (d | f)) <;> simp [staircaseVec_def])
    (fun c p ↦ by ext (((a | b) | c) | (d | f)) <;> simp [staircaseVec_def])
    (fun p ↦ by
      obtain ⟨hE, hJ, hR⟩ := (st.commonKer_iff (st.V *ᵥ staircaseVec 0 0 0 0 p)).mpr
        (by simp [mulVec_mulVec, st.conjTranspose_mul_V])
      exact ⟨⟨WithLp.ofLp_injective 2 hE, WithLp.ofLp_injective 2 hJ⟩,
        WithLp.ofLp_injective 2 hR⟩)
    staircaseProj₅
    (fun p ↦ by simp)
    (fun ⟨x, ⟨hE, hJ⟩, hR⟩ ↦ by
      obtain ⟨h1, h2, h3, h4⟩ := (st.commonKer_iff x.ofLp).mp
        ⟨congr_arg WithLp.ofLp hE, congr_arg WithLp.ofLp hJ, congr_arg WithLp.ofLp hR⟩
      conv_rhs => rw [← staircaseVec_proj (st.Vᴴ *ᵥ x.ofLp), h1, h2, h3, h4])
  simpa [Module.finrank_fin_fun] using h

/-- Unitary invariance of all five staircase block dimensions `(n₁, n₂, n₃, n₄, n₅)`. -/
theorem dims_unique (st₁ st₂ : sys.StaircaseForm) :
    st₁.n₁ = st₂.n₁ ∧ st₁.n₂ = st₂.n₂ ∧ st₁.n₃ = st₂.n₃ ∧
      st₁.n₄ = st₂.n₄ ∧ st₁.n₅ = st₂.n₅ := by
  have hker := st₁.finrank_ker_E.symm.trans st₂.finrank_ker_E
  have hran := st₁.finrank_range_E.symm.trans st₂.finrank_range_E
  have hcom := st₁.finrank_ker_E_inf_comap_range_E.symm.trans st₂.finrank_ker_E_inf_comap_range_E
  have hck := st₁.finrank_commonKer.symm.trans st₂.finrank_commonKer
  have h14₁ := st₁.eq_n₁_n₄
  have h14₂ := st₂.eq_n₁_n₄
  omega

end StaircaseForm

/-! ### 2. Pencil regularity and forward initial-value problem trajectory uniqueness -/

section RegularityAndIVP
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

private lemma pencil_mulVec_eq_zero_iff_of_re_pos (sys : DHDAESystem I 𝕜) {lam : 𝕜}
    (hlam : 0 < RCLike.re lam) (x : I → 𝕜) :
    sys.pencil lam *ᵥ x = 0 ↔ sys.E *ᵥ x = 0 ∧ sys.J *ᵥ x = 0 ∧ sys.R *ᵥ x = 0 := by
  refine ⟨fun hx ↦ ?_,
    fun ⟨hE, hJ, hR⟩ ↦ by simp [pencil_def, sub_mulVec, smul_mulVec, hE, hJ, hR]⟩
  have hqE_eq : (RCLike.re (star x ⬝ᵥ sys.E *ᵥ x) : 𝕜) = star x ⬝ᵥ sys.E *ᵥ x :=
    RCLike.conj_eq_iff_re.mp (by
      rw [← RCLike.star_def, star_dotProduct_mulVec, sys.isHermitian_E.eq])
  have hqR_eq : (RCLike.re (star x ⬝ᵥ sys.R *ᵥ x) : 𝕜) = star x ⬝ᵥ sys.R *ᵥ x :=
    RCLike.conj_eq_iff_re.mp (by
      rw [← RCLike.star_def, star_dotProduct_mulVec, sys.isHermitian_R.eq])
  have hre0 : RCLike.re (star x ⬝ᵥ sys.pencil lam *ᵥ x) = 0 := by
    rw [hx, dotProduct_zero, map_zero]
  rw [pencil_def, sub_mulVec, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, map_sub, map_sub,
    re_dotProduct_skew_eq_zero sys.skew_J x] at hre0
  have hlam_qE : RCLike.re (lam * (star x ⬝ᵥ sys.E *ᵥ x)) =
      RCLike.re lam * RCLike.re (star x ⬝ᵥ sys.E *ᵥ x) := by
    conv_lhs => rw [← hqE_eq]
    rw [mul_comm, ← RCLike.real_smul_eq_coe_mul, RCLike.smul_re, mul_comm]
  rw [hlam_qE] at hre0
  have hE_nn : 0 ≤ RCLike.re (star x ⬝ᵥ sys.E *ᵥ x) := sys.posSemidef_E.re_dotProduct_nonneg x
  have hR_nn : 0 ≤ RCLike.re (star x ⬝ᵥ sys.R *ᵥ x) := sys.posSemidef_R.re_dotProduct_nonneg x
  have hreE0 : RCLike.re (star x ⬝ᵥ sys.E *ᵥ x) = 0 := by nlinarith
  have hreR0 : RCLike.re (star x ⬝ᵥ sys.R *ᵥ x) = 0 := by nlinarith
  have hEx : sys.E *ᵥ x = 0 := sys.posSemidef_E.dotProduct_mulVec_zero_iff.mp
    (by rw [← hqE_eq, hreE0, RCLike.ofReal_zero])
  have hRx : sys.R *ᵥ x = 0 := sys.posSemidef_R.dotProduct_mulVec_zero_iff.mp
    (by rw [← hqR_eq, hreR0, RCLike.ofReal_zero])
  have hJx : sys.J *ᵥ x = 0 := by
    rw [pencil_def, sub_mulVec, sub_mulVec, smul_mulVec, hEx, hRx, smul_zero, sub_zero,
      zero_sub, neg_eq_zero] at hx
    exact hx
  exact ⟨hEx, hJx, hRx⟩

/-- The pencil `λ E - (J - R)` is regular iff `ker E ∩ ker J ∩ ker R = {0}`. -/
theorem isRegular_iff_ker_eq_bot (sys : DHDAESystem I 𝕜) :
    sys.IsRegular ↔ ∀ x : I → 𝕜, sys.E *ᵥ x = 0 → sys.J *ᵥ x = 0 → sys.R *ᵥ x = 0 → x = 0 := by
  rw [isRegular_iff]
  constructor
  · rintro ⟨lam, hlam⟩ x hE hJ hR
    apply isUnit_iff_forall_mulVec_eq_zero.mp hlam x
    simp [pencil_def, sub_mulVec, smul_mulVec, hE, hJ, hR]
  · intro hker
    refine ⟨1, isUnit_iff_forall_mulVec_eq_zero.mpr fun x hx ↦ ?_⟩
    obtain ⟨hE, hJ, hR⟩ := (sys.pencil_mulVec_eq_zero_iff_of_re_pos (by simp) x).mp hx
    exact hker x hE hJ hR

/-- For any regular dHDAE system and any `lam` with `Re lam > 0`, `sys.pencil lam` is
nonsingular. -/
theorem isUnit_pencil_of_isRegular {sys : DHDAESystem I 𝕜} (hreg : sys.IsRegular) {lam : 𝕜}
    (hlam : 0 < RCLike.re lam) : IsUnit (sys.pencil lam) := by
  refine isUnit_iff_forall_mulVec_eq_zero.mpr fun x hx ↦ ?_
  obtain ⟨hE, hJ, hR⟩ := (sys.pencil_mulVec_eq_zero_iff_of_re_pos hlam x).mp hx
  exact (sys.isRegular_iff_ker_eq_bot.mp hreg) x hE hJ hR

/-- For any regular dHDAE system and positive time step `τ > 0`, the implicit midpoint system
matrix `sys.midpointMatrix τ` is nonsingular. -/
theorem isUnit_midpointMatrix_of_isRegular {sys : DHDAESystem I 𝕜} (hreg : sys.IsRegular)
    {τ : ℝ} (hτ : 0 < τ) : IsUnit (sys.midpointMatrix τ) := by
  rw [sys.midpointMatrix_eq_smul_pencil hτ.ne']
  let u : 𝕜ˣ := Units.mk0 (((τ / 2 : ℝ) : 𝕜)) (RCLike.ofReal_ne_zero.mpr (by positivity))
  rw [show (((τ / 2 : ℝ) : 𝕜)) • sys.pencil (((2 / τ : ℝ) : 𝕜)) =
      u • sys.pencil (((2 / τ : ℝ) : 𝕜)) from (Units.smul_def u _).symm]
  exact (sys.isUnit_pencil_of_isRegular hreg (by rw [RCLike.ofReal_re]; positivity)).smul u

/-- In any staircase form `st`, pencil regularity holds iff `st.n₅ = 0`. -/
theorem StaircaseForm.isRegular_iff_n₅_eq_zero {sys : DHDAESystem I 𝕜} (st : sys.StaircaseForm) :
    sys.IsRegular ↔ st.n₅ = 0 := by
  rw [← st.finrank_commonKer, Submodule.finrank_eq_zero, Submodule.eq_bot_iff,
    sys.isRegular_iff_ker_eq_bot]
  constructor
  · intro h x ⟨⟨hE, hJ⟩, hR⟩
    apply WithLp.ofLp_injective 2
    exact h x.ofLp (congr_arg WithLp.ofLp hE) (congr_arg WithLp.ofLp hJ) (congr_arg WithLp.ofLp hR)
  · intro h x hE hJ hR
    have hx : WithLp.toLp 2 x = 0 :=
      h (WithLp.toLp 2 x) ⟨⟨WithLp.ofLp_injective 2 hE, WithLp.ofLp_injective 2 hJ⟩,
        WithLp.ofLp_injective 2 hR⟩
    exact congr_arg WithLp.ofLp hx

private lemma hasDerivWithinAt_energy_homogeneous (sys : DHDAESystem I 𝕜)
    {z : ℝ → EuclideanSpace 𝕜 I} {z' : EuclideanSpace 𝕜 I} {s : Set ℝ} {t : ℝ}
    (hz : HasDerivWithinAt z z' s t)
    (heq : sys.E.toEuclideanLin z' = (sys.J - sys.R).toEuclideanLin (z t)) :
    HasDerivWithinAt (fun r ↦ sys.energy (z r))
      (-RCLike.re ⟪z t, sys.R.toEuclideanLin (z t)⟫_𝕜) s t := by
  let L : EuclideanSpace 𝕜 I →L[ℝ] EuclideanSpace 𝕜 I :=
    (1 / 2 : ℝ) • LinearMap.toContinuousLinearMap (sys.E.toEuclideanLin.restrictScalars ℝ)
  have hLz : HasDerivWithinAt (fun r ↦ L (z r)) (L z') s t :=
    (ContinuousLinearMap.hasFDerivAt L).comp_hasDerivWithinAt t hz
  have hinner : HasDerivWithinAt (fun r ↦ ⟪z r, L (z r)⟫_ℝ) (⟪z t, L z'⟫_ℝ + ⟪z', L (z t)⟫_ℝ)
      s t := HasDerivWithinAt.inner ℝ hz hLz
  have hsymm : RCLike.re ⟪z', sys.E.toEuclideanLin (z t)⟫_𝕜 =
      RCLike.re ⟪z t, sys.E.toEuclideanLin z'⟫_𝕜 := by
    rw [← RCLike.conj_re, inner_conj_symm, ← LinearMap.adjoint_inner_right,
      ← toEuclideanLin_conjTranspose_eq_adjoint, sys.isHermitian_E.eq]
  have hJ0 : RCLike.re ⟪z t, sys.J.toEuclideanLin (z t)⟫_𝕜 = 0 := by
    have h1 : RCLike.re ⟪z t, sys.J.toEuclideanLin (z t)⟫_𝕜 =
        -RCLike.re ⟪z t, sys.J.toEuclideanLin (z t)⟫_𝕜 := by
      conv_lhs => rw [sys.skew_J]
      rw [map_neg, LinearMap.neg_apply, inner_neg_right, map_neg,
        toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
        ← RCLike.conj_re, inner_conj_symm]
    linarith
  have hval : (1 / 2 : ℝ) * RCLike.re ⟪z t, sys.E.toEuclideanLin z'⟫_𝕜 +
      (1 / 2 : ℝ) * RCLike.re ⟪z', sys.E.toEuclideanLin (z t)⟫_𝕜 =
      -RCLike.re ⟪z t, sys.R.toEuclideanLin (z t)⟫_𝕜 := by
    rw [hsymm, heq, map_sub, LinearMap.sub_apply, inner_sub_right, map_sub, hJ0]; ring
  have hre_inner : ∀ u v : EuclideanSpace 𝕜 I, ⟪u, v⟫_ℝ = RCLike.re ⟪u, v⟫_𝕜 := fun u v ↦ by
    simp [PiLp.inner_apply, real_inner_eq_re_inner]
  have hfun : (fun r ↦ ⟪z r, L (z r)⟫_ℝ) = (fun r ↦ sys.energy (z r)) := by
    ext r; rw [energy_def]
    change ⟪z r, (1 / 2 : ℝ) • sys.E.toEuclideanLin (z r)⟫_ℝ = _
    rw [real_inner_smul_right, hre_inner]
  have hderiv_eq : ⟪z t, L z'⟫_ℝ + ⟪z', L (z t)⟫_ℝ =
      -RCLike.re ⟪z t, sys.R.toEuclideanLin (z t)⟫_𝕜 := by
    change ⟪z t, (1 / 2 : ℝ) • sys.E.toEuclideanLin z'⟫_ℝ +
        ⟪z', (1 / 2 : ℝ) • sys.E.toEuclideanLin (z t)⟫_ℝ = _
    rw [real_inner_smul_right, real_inner_smul_right, hre_inner, hre_inner, hval]
  rwa [hfun, hderiv_eq] at hinner

private lemma re_inner_toEuclideanLin_eq_re_dotProduct (M : Matrix I I 𝕜)
    (v : EuclideanSpace 𝕜 I) :
    RCLike.re ⟪v, M.toEuclideanLin v⟫_𝕜 = RCLike.re (star v.ofLp ⬝ᵥ M *ᵥ v.ofLp) := by
  congr 1
  simp only [PiLp.inner_apply, toEuclideanLin, toLpLin_apply, RCLike.inner_apply,
    ← RCLike.star_def, dotProduct, Pi.star_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- **Forward IVP trajectory uniqueness under regularity** (`glms.tex`, line 240):
if `sys.IsRegular` (`n₅ = 0`), any two differentiable trajectories `x₁, x₂` on `Set.Ici t₀`
satisfying `E xᵢ'(t) = (J - R) xᵢ(t) + f(t)` with `x₁ t₀ = x₂ t₀` coincide for all `t ≥ t₀`. -/
theorem ivp_unique_on_Ici_of_isRegular {sys : DHDAESystem I 𝕜} (hreg : sys.IsRegular)
    {t₀ : ℝ} {x₁ x₂ x₁' x₂' f : ℝ → EuclideanSpace 𝕜 I}
    (hx₁ : ∀ t ∈ Set.Ici t₀, HasDerivWithinAt x₁ (x₁' t) (Set.Ici t₀) t)
    (hx₂ : ∀ t ∈ Set.Ici t₀, HasDerivWithinAt x₂ (x₂' t) (Set.Ici t₀) t)
    (heq₁ : ∀ t ∈ Set.Ici t₀,
      sys.E.toEuclideanLin (x₁' t) = (sys.J - sys.R).toEuclideanLin (x₁ t) + f t)
    (heq₂ : ∀ t ∈ Set.Ici t₀,
      sys.E.toEuclideanLin (x₂' t) = (sys.J - sys.R).toEuclideanLin (x₂ t) + f t)
    (hinit : x₁ t₀ = x₂ t₀) :
    ∀ t ∈ Set.Ici t₀, x₁ t = x₂ t := by
  let z : ℝ → EuclideanSpace 𝕜 I := fun t ↦ x₁ t - x₂ t
  let z' : ℝ → EuclideanSpace 𝕜 I := fun t ↦ x₁' t - x₂' t
  have hz : ∀ t ∈ Set.Ici t₀, HasDerivWithinAt z (z' t) (Set.Ici t₀) t :=
    fun t ht ↦ (hx₁ t ht).sub (hx₂ t ht)
  have hz_dae : ∀ t ∈ Set.Ici t₀,
      sys.E.toEuclideanLin (z' t) = (sys.J - sys.R).toEuclideanLin (z t) := fun t ht ↦ by
    change sys.E.toEuclideanLin (x₁' t - x₂' t) = (sys.J - sys.R).toEuclideanLin (x₁ t - x₂ t)
    rw [map_sub, map_sub, heq₁ t ht, heq₂ t ht, add_sub_add_right_eq_sub]
  have hEd : ∀ t ∈ Set.Ici t₀,
      HasDerivWithinAt (fun r ↦ sys.energy (z r))
        (-RCLike.re ⟪z t, sys.R.toEuclideanLin (z t)⟫_𝕜) (Set.Ici t₀) t :=
    fun t ht ↦ sys.hasDerivWithinAt_energy_homogeneous (hz t ht) (hz_dae t ht)
  have hanti : AntitoneOn (fun r ↦ sys.energy (z r)) (Set.Ici t₀) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici t₀)
      (f' := fun t ↦ -RCLike.re ⟪z t, sys.R.toEuclideanLin (z t)⟫_𝕜)
      (fun t ht ↦ (hEd t ht).continuousWithinAt) (fun t ht ↦ ?_) (fun t _ ↦ ?_)
    · rw [interior_Ici] at ht ⊢
      exact (hEd t (Set.Ioi_subset_Ici_self ht)).mono Set.Ioi_subset_Ici_self
    · rw [re_inner_toEuclideanLin_eq_re_dotProduct]
      linarith [sys.posSemidef_R.re_dotProduct_nonneg (z t).ofLp]
  have hz0 : z t₀ = 0 := sub_eq_zero.mpr hinit
  have hEz_zero : ∀ t ∈ Set.Ici t₀, sys.E.toEuclideanLin (z t) = 0 := fun t ht ↦ by
    have hle : sys.energy (z t) ≤ 0 := by
      have h1 := hanti (Set.mem_Ici.mpr le_rfl) ht ht
      simpa [hz0, energy_def] using h1
    have henergy0 : sys.energy (z t) = 0 := le_antisymm hle (sys.energy_nonneg (z t))
    rw [energy_def, re_inner_toEuclideanLin_eq_re_dotProduct] at henergy0
    have hre0 : RCLike.re (star (z t).ofLp ⬝ᵥ sys.E *ᵥ (z t).ofLp) = 0 := by linarith
    have hqE_eq : (RCLike.re (star (z t).ofLp ⬝ᵥ sys.E *ᵥ (z t).ofLp) : 𝕜) =
        star (z t).ofLp ⬝ᵥ sys.E *ᵥ (z t).ofLp :=
      RCLike.conj_eq_iff_re.mp (by
        rw [← RCLike.star_def, star_dotProduct_mulVec, sys.isHermitian_E.eq])
    have hEx0 : sys.E *ᵥ (z t).ofLp = 0 :=
      sys.posSemidef_E.dotProduct_mulVec_zero_iff.mp
        (by rw [← hqE_eq, hre0, RCLike.ofReal_zero])
    exact WithLp.ofLp_injective 2 hEx0
  let LE : EuclideanSpace 𝕜 I →L[ℝ] EuclideanSpace 𝕜 I :=
    LinearMap.toContinuousLinearMap (sys.E.toEuclideanLin.restrictScalars ℝ)
  have hEz'_zero : ∀ t ∈ Set.Ici t₀, sys.E.toEuclideanLin (z' t) = 0 := fun t ht ↦ by
    have hd₁ : HasDerivWithinAt (fun r ↦ LE (z r)) (LE (z' t)) (Set.Ici t₀) t :=
      (ContinuousLinearMap.hasFDerivAt LE).comp_hasDerivWithinAt t (hz t ht)
    have hd₂ : HasDerivWithinAt (fun r ↦ LE (z r)) 0 (Set.Ici t₀) t :=
      (hasDerivWithinAt_const t (Set.Ici t₀) (0 : EuclideanSpace 𝕜 I)).congr
        (fun r hr ↦ hEz_zero r hr) (hEz_zero t ht)
    exact (uniqueDiffOn_Ici t₀ t ht).eq_deriv _ hd₁ hd₂
  intro t ht
  have hJR0 : (sys.J - sys.R) *ᵥ (z t).ofLp = 0 :=
    congr_arg WithLp.ofLp ((hz_dae t ht).symm.trans (hEz'_zero t ht))
  have hE0 : sys.E *ᵥ (z t).ofLp = 0 := congr_arg WithLp.ofLp (hEz_zero t ht)
  have hp1 : sys.pencil 1 *ᵥ (z t).ofLp = 0 := by
    rw [pencil_def, one_smul, sub_mulVec, hE0, hJR0, sub_self]
  have hu1 : IsUnit (sys.pencil 1) := sys.isUnit_pencil_of_isRegular hreg (by simp)
  have hz_eq0 : z t = 0 :=
    WithLp.ofLp_injective 2 (isUnit_iff_forall_mulVec_eq_zero.mp hu1 (z t).ofLp hp1)
  exact sub_eq_zero.mp hz_eq0

/-- Global `HasDerivAt` corollary of `ivp_unique_on_Ici_of_isRegular`: any two differentiable
trajectories `x₁, x₂ : ℝ → EuclideanSpace 𝕜 I` solving `E xᵢ' = (J - R) xᵢ + f` with
`x₁ t₀ = x₂ t₀` coincide for all `t ≥ t₀`. -/
theorem ivp_unique_of_isRegular {sys : DHDAESystem I 𝕜} (hreg : sys.IsRegular)
    {t₀ : ℝ} {x₁ x₂ x₁' x₂' f : ℝ → EuclideanSpace 𝕜 I}
    (hx₁ : ∀ t, HasDerivAt x₁ (x₁' t) t) (hx₂ : ∀ t, HasDerivAt x₂ (x₂' t) t)
    (heq₁ : ∀ t, sys.E.toEuclideanLin (x₁' t) = (sys.J - sys.R).toEuclideanLin (x₁ t) + f t)
    (heq₂ : ∀ t, sys.E.toEuclideanLin (x₂' t) = (sys.J - sys.R).toEuclideanLin (x₂ t) + f t)
    (hinit : x₁ t₀ = x₂ t₀) :
    ∀ t ∈ Set.Ici t₀, x₁ t = x₂ t :=
  sys.ivp_unique_on_Ici_of_isRegular hreg (fun t _ ↦ (hx₁ t).hasDerivWithinAt)
    (fun t _ ↦ (hx₂ t).hasDerivWithinAt) (fun t _ ↦ heq₁ t) (fun t _ ↦ heq₂ t) hinit

/-- Arbitrary fifth-block trajectory gauge freedom (`glms.tex`, line 240): for any
staircase form `st` and differentiable fifth-block trajectory `y₅ : ℝ → Fin st.n₅ → 𝕜`,
adding `t ↦ V *ᵥ [0; 0; 0; 0; y₅(t)]` to any solution `x` yields another differentiable solution
of the same DAE `E x'(t) = (J - R) x(t) + f(t)`. -/
theorem StaircaseForm.dae_hasDerivAt_add_block₅ {sys : DHDAESystem I 𝕜} (st : sys.StaircaseForm)
    {x x' f : ℝ → EuclideanSpace 𝕜 I} {y₅ y₅' : ℝ → Fin st.n₅ → 𝕜} {t : ℝ}
    (hx : HasDerivAt x (x' t) t) (hy₅ : ∀ i, HasDerivAt (fun s ↦ y₅ s i) (y₅' t i) t) :
    let δ : ℝ → EuclideanSpace 𝕜 I :=
      fun s ↦ WithLp.toLp 2 (st.V *ᵥ staircaseVec 0 0 0 0 (y₅ s))
    let δ' : EuclideanSpace 𝕜 I := WithLp.toLp 2 (st.V *ᵥ staircaseVec 0 0 0 0 (y₅' t))
    HasDerivAt (fun s ↦ x s + δ s) (x' t + δ') t ∧
      (sys.E.toEuclideanLin (x' t + δ') =
          (sys.J - sys.R).toEuclideanLin (x t + δ t) + f t ↔
        sys.E.toEuclideanLin (x' t) = (sys.J - sys.R).toEuclideanLin (x t) + f t) := by
  let emb : (Fin st.n₅ → 𝕜) →ₗ[ℝ] EuclideanSpace 𝕜 I :=
    { toFun := fun v ↦ WithLp.toLp 2 (st.V *ᵥ staircaseVec 0 0 0 0 v)
      map_add' := fun u v ↦ WithLp.ofLp_injective 2 (by
        have hvec : staircaseVec (0 : Fin st.n₁ → 𝕜) (0 : Fin st.n₂ → 𝕜) (0 : Fin st.n₃ → 𝕜)
            (0 : Fin st.n₄ → 𝕜) (u + v) =
            staircaseVec 0 0 0 0 u + staircaseVec 0 0 0 0 v := by
          ext (((a | b) | c) | (d | e)) <;> simp [staircaseVec_def]
        change st.V *ᵥ staircaseVec 0 0 0 0 (u + v) =
          st.V *ᵥ staircaseVec 0 0 0 0 u + st.V *ᵥ staircaseVec 0 0 0 0 v
        rw [hvec, mulVec_add])
      map_smul' := fun c v ↦ WithLp.ofLp_injective 2 (by
        have hvec : staircaseVec (0 : Fin st.n₁ → 𝕜) (0 : Fin st.n₂ → 𝕜) (0 : Fin st.n₃ → 𝕜)
            (0 : Fin st.n₄ → 𝕜) (c • v) =
            (c : 𝕜) • staircaseVec 0 0 0 0 v := by
          ext (((a | b) | c') | (d | e)) <;>
            simp [staircaseVec_def, RCLike.real_smul_eq_coe_mul]
        change st.V *ᵥ staircaseVec 0 0 0 0 (c • v) = (c : ℝ) • (st.V *ᵥ staircaseVec 0 0 0 0 v)
        rw [hvec, mulVec_smul, RCLike.real_smul_eq_coe_smul (K := 𝕜)]) }
  let embC : (Fin st.n₅ → 𝕜) →L[ℝ] EuclideanSpace 𝕜 I := emb.toContinuousLinearMap
  have hsum_deriv : ∀ S : Finset (Fin st.n₅),
      HasDerivAt (fun s ↦ ∑ i ∈ S, embC (Pi.single i (y₅ s i)))
        (∑ i ∈ S, embC (Pi.single i (y₅' t i))) t := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact hasDerivAt_const t (0 : EuclideanSpace 𝕜 I)
    | insert j S hj ih =>
      let ej : 𝕜 →L[ℝ] (Fin st.n₅ → 𝕜) :=
        (LinearMap.single ℝ (fun _ : Fin st.n₅ ↦ 𝕜) j).toContinuousLinearMap
      have hj_d : HasDerivAt (fun s ↦ embC (Pi.single j (y₅ s j)))
          (embC (Pi.single j (y₅' t j))) t :=
        (ContinuousLinearMap.hasFDerivAt (embC.comp ej)).comp_hasDerivAt t (hy₅ j)
      have hfn : (fun s ↦ ∑ i ∈ insert j S, embC (Pi.single i (y₅ s i))) =
          fun s ↦ embC (Pi.single j (y₅ s j)) + ∑ i ∈ S, embC (Pi.single i (y₅ s i)) :=
        funext fun s ↦ Finset.sum_insert hj
      have hval_ins : (∑ i ∈ insert j S, embC (Pi.single i (y₅' t i))) =
          embC (Pi.single j (y₅' t j)) + ∑ i ∈ S, embC (Pi.single i (y₅' t i)) :=
        Finset.sum_insert hj
      rw [hfn, hval_ins]
      exact hj_d.add ih
  have hδ : HasDerivAt (fun s ↦ embC (y₅ s)) (embC (y₅' t)) t := by
    have hfun : (fun s ↦ embC (y₅ s)) =
        fun s ↦ ∑ i : Fin st.n₅, embC (Pi.single i (y₅ s i)) :=
      funext fun s ↦ by rw [← map_sum, Finset.univ_sum_single]
    have hval : embC (y₅' t) = ∑ i : Fin st.n₅, embC (Pi.single i (y₅' t i)) := by
      rw [← map_sum, Finset.univ_sum_single]
    rw [hfun, hval]
    exact hsum_deriv Finset.univ
  refine ⟨hx.add hδ, ?_⟩
  constructor <;> intro h <;> apply WithLp.ofLp_injective 2
  · exact (st.dae_invariant_add_block₅ (x t).ofLp (x' t).ofLp (f t).ofLp (y₅ t) (y₅' t)).mp
      (congr_arg WithLp.ofLp h)
  · exact (st.dae_invariant_add_block₅ (x t).ofLp (x' t).ofLp (f t).ofLp (y₅ t) (y₅' t)).mpr
      (congr_arg WithLp.ofLp h)

/-- When `¬ sys.IsRegular` (`n₅ > 0`), the homogeneous initial value problem `E x' = (J - R) x`,
`x(t₀) = 0` admits a nonzero globally differentiable solution on `ℝ` vanishing at `t₀` and
nonzero for every `t ≠ t₀` (`glms.tex`, line 240). -/
theorem exists_distinct_homogeneous_ivp_of_not_isRegular {sys : DHDAESystem I 𝕜}
    (hnot : ¬ sys.IsRegular) (t₀ : ℝ) :
    ∃ x x' : ℝ → EuclideanSpace 𝕜 I,
      (∀ t, HasDerivAt x (x' t) t) ∧
      (∀ t, sys.E.toEuclideanLin (x' t) = (sys.J - sys.R).toEuclideanLin (x t)) ∧
      x t₀ = 0 ∧ ∀ t ≠ t₀, x t ≠ 0 := by
  let st := Classical.choice sys.exists_staircaseForm
  have hn₅_ne : st.n₅ ≠ 0 := fun h0 ↦ hnot (st.isRegular_iff_n₅_eq_zero.mpr h0)
  have hn₅_pos : 0 < st.n₅ := Nat.pos_of_ne_zero hn₅_ne
  let i₀ : Fin st.n₅ := ⟨0, hn₅_pos⟩
  let y₅ : ℝ → Fin st.n₅ → 𝕜 := fun s i ↦ if i = i₀ then ((s - t₀ : ℝ) : 𝕜) else 0
  let y₅' : ℝ → Fin st.n₅ → 𝕜 := fun _ i ↦ if i = i₀ then 1 else 0
  have hy₅ : ∀ t i, HasDerivAt (fun s ↦ y₅ s i) (y₅' t i) t := fun t i ↦ by
    by_cases hi : i = i₀
    · subst hi
      simp only [y₅, y₅', ↓reduceIte]
      have hsub : HasDerivAt (fun s : ℝ ↦ s - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
      have hcast : HasDerivAt (fun r : ℝ ↦ (r : 𝕜)) 1 (t - t₀) := by
        simpa using (RCLike.ofRealCLM (K := 𝕜)).hasDerivAt (x := t - t₀)
      have hd := hcast.scomp t hsub
      rw [one_smul] at hd
      exact hd
    · simp only [y₅, y₅', hi, ↓reduceIte]
      exact hasDerivAt_const t (0 : 𝕜)
  let x : ℝ → EuclideanSpace 𝕜 I :=
    fun s ↦ WithLp.toLp 2 (st.V *ᵥ staircaseVec 0 0 0 0 (y₅ s))
  let x' : ℝ → EuclideanSpace 𝕜 I :=
    fun t ↦ WithLp.toLp 2 (st.V *ᵥ staircaseVec 0 0 0 0 (y₅' t))
  refine ⟨x, x', fun t ↦ ?_, fun t ↦ ?_, ?_, fun t ht hxt ↦ ?_⟩
  · obtain ⟨hd, -⟩ := st.dae_hasDerivAt_add_block₅ (x := fun _ ↦ 0) (x' := fun _ ↦ 0)
      (f := fun _ ↦ 0) (hasDerivAt_const t 0) (hy₅ t)
    simpa [x, x'] using hd
  · obtain ⟨-, hiff⟩ := st.dae_hasDerivAt_add_block₅ (x := fun _ ↦ 0) (x' := fun _ ↦ 0)
      (f := fun _ ↦ 0) (hasDerivAt_const t 0) (hy₅ t)
    simpa [x, x'] using hiff.mpr (by simp)
  · apply WithLp.ofLp_injective 2
    have hy0 : y₅ t₀ = 0 := by ext i; simp [y₅]
    change st.V *ᵥ staircaseVec 0 0 0 0 (y₅ t₀) = 0
    rw [hy0, staircaseVec_zero, mulVec_zero]
  · have hmul0 : st.V *ᵥ staircaseVec 0 0 0 0 (y₅ t) = 0 := congr_arg WithLp.ofLp hxt
    have hvec0 : staircaseVec (0 : Fin st.n₁ → 𝕜) (0 : Fin st.n₂ → 𝕜) (0 : Fin st.n₃ → 𝕜)
        (0 : Fin st.n₄ → 𝕜) (y₅ t) = 0 := by
      simpa [mulVec_mulVec, st.conjTranspose_mul_V] using congr_arg (st.Vᴴ *ᵥ ·) hmul0
    have hy_t0 : y₅ t = 0 := (staircaseVec_eq_zero_iff.mp hvec0).2.2.2.2
    have hval0 : y₅ t i₀ = 0 := congr_fun hy_t0 i₀
    simp only [y₅, ↓reduceIte, RCLike.ofReal_eq_zero, sub_eq_zero] at hval0
    exact ht hval0

/-- **Exact characterization of regularity by forward IVP solution uniqueness**
(`glms.tex`, line 240): `sys.IsRegular` holds iff for every `t₀ : ℝ` and source `f`, any two
differentiable trajectories on `Set.Ici t₀` solving `E x' = (J - R) x + f` with matching initial
state `x₁ t₀ = x₂ t₀` agree on `Set.Ici t₀`. -/
theorem isRegular_iff_ivp_unique_on_Ici (sys : DHDAESystem I 𝕜) :
    sys.IsRegular ↔
      ∀ (t₀ : ℝ) (x₁ x₂ x₁' x₂' f : ℝ → EuclideanSpace 𝕜 I),
        (∀ t ∈ Set.Ici t₀, HasDerivWithinAt x₁ (x₁' t) (Set.Ici t₀) t) →
        (∀ t ∈ Set.Ici t₀, HasDerivWithinAt x₂ (x₂' t) (Set.Ici t₀) t) →
        (∀ t ∈ Set.Ici t₀,
          sys.E.toEuclideanLin (x₁' t) = (sys.J - sys.R).toEuclideanLin (x₁ t) + f t) →
        (∀ t ∈ Set.Ici t₀,
          sys.E.toEuclideanLin (x₂' t) = (sys.J - sys.R).toEuclideanLin (x₂ t) + f t) →
        x₁ t₀ = x₂ t₀ →
        ∀ t ∈ Set.Ici t₀, x₁ t = x₂ t := by
  refine ⟨fun hreg t₀ x₁ x₂ x₁' x₂' f hx₁ hx₂ heq₁ heq₂ hinit ↦
    sys.ivp_unique_on_Ici_of_isRegular hreg hx₁ hx₂ heq₁ heq₂ hinit, fun huniq ↦ ?_⟩
  by_contra hnot
  obtain ⟨x, x', hx, heq, hx0, hne⟩ := sys.exists_distinct_homogeneous_ivp_of_not_isRegular hnot 0
  have h1 : x 1 = 0 := huniq 0 x (fun _ ↦ 0) x' (fun _ ↦ 0) (fun _ ↦ 0)
    (fun t _ ↦ (hx t).hasDerivWithinAt) (fun t _ ↦ hasDerivWithinAt_const t (Set.Ici 0) 0)
    (fun t _ ↦ by simpa using heq t) (fun _ _ ↦ by simp) hx0 1 (by norm_num)
  exact hne 1 one_ne_zero h1

/-- Homogeneous IVP uniqueness characterization of `sys.IsRegular` (`glms.tex`, line 240):
`sys.IsRegular` holds iff the homogeneous IVP `E x' = (J - R) x`, `x(0) = 0` has only the zero
trajectory on `[0, ∞)`. -/
theorem isRegular_iff_homogeneous_ivp_unique_on_Ici (sys : DHDAESystem I 𝕜) :
    sys.IsRegular ↔
      ∀ (x x' : ℝ → EuclideanSpace 𝕜 I),
        (∀ t, HasDerivAt x (x' t) t) →
        (∀ t, sys.E.toEuclideanLin (x' t) = (sys.J - sys.R).toEuclideanLin (x t)) →
        x 0 = 0 →
        ∀ t ∈ Set.Ici (0 : ℝ), x t = 0 := by
  refine ⟨fun hreg x x' hx heq hx0 ↦
    sys.ivp_unique_of_isRegular (f := fun _ ↦ 0) hreg hx (fun t ↦ hasDerivAt_const t 0)
      (fun t ↦ by simpa using heq t) (fun _ ↦ by simp) hx0, fun huniq ↦ ?_⟩
  by_contra hnot
  obtain ⟨x, x', hx, heq, hx0, hne⟩ := sys.exists_distinct_homogeneous_ivp_of_not_isRegular hnot 0
  exact hne 1 one_ne_zero (huniq x x' hx heq hx0 1 (by norm_num))

end RegularityAndIVP

end DHDAESystem

end Papers.arxiv_2111_05616
