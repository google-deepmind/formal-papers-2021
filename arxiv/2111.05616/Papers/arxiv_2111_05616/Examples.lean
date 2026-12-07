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

public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import Papers.arxiv_2111_05616.StaircaseIndex

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Linear dHDAE Cases: Case 1 (Index 0), Mechanical Systems, and Poroelasticity

Formalization under standard Lean axioms of Section 3 Case 1 ($E > 0$, index 0), Example 3.1,
Example 3.2, and Section 6.1 for
Candan Güdücü, Jörg Liesen, Volker Mehrmann, and Daniel B. Szyld, *On Non-Hermitian Positive
(Semi)Definite Linear Algebraic Systems Arising from Dissipative Hamiltonian DAEs*
(`arXiv:2111.05616v3`):

1. **Case 1 ($E > 0$, index 0)**: `caseOne_isRegular_diffIndex_and_midpointHermPart`.
2. **Example 3.1**: `mechanicalState`, `mechanicalDHDAE`,
   ODE equivalences (`mechanicalODE_iff_dhdae`, `mechanicalODE_hasDerivAt_iff_dhdae`,
   `mechanicalDHDAE_solution_iff_secondOrderODE`), and `Fin 2` brake-squeal witness
   `exists_mechanicalDHDAE_brake_fin_two_witness`.
3. **Example 3.2**: `poroelasticDHDAE` (equation (3.3)),
   regularity, index 0, positive definite midpoint Hermitian part, block-equation equivalence,
   and `Fin 2 ⊕ Fin 2 ⊕ Fin 1` witness.

Cases 2 and 3 are formalized in `ExamplesCaseTwo.lean` and `ExamplesCaseThree.lean`.

## Source correspondence

- `glms.tex`: Section 3 Case 1, lines 283--323; Section 6.1, lines 905--925.
-/

public section

open Matrix
open scoped Matrix InnerProductSpace MatrixOrder ComplexOrder

namespace Papers.arxiv_2111_05616

section PrivateHelpers

private lemma fromBlocks_sub {I₁ I₂ α : Type*} [Sub α] (A₁₁ B₁₁ : Matrix I₁ I₁ α)
    (A₁₂ B₁₂ : Matrix I₁ I₂ α) (A₂₁ B₂₁ : Matrix I₂ I₁ α) (A₂₂ B₂₂ : Matrix I₂ I₂ α) :
    Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ - Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂ =
      Matrix.fromBlocks (A₁₁ - B₁₁) (A₁₂ - B₁₂) (A₂₁ - B₂₁) (A₂₂ - B₂₂) := by
  ext (i | i) (j | j) <;> rfl

private lemma isHermitian_fromBlocks {I₁ I₂ 𝕜 : Type*} [Ring 𝕜] [StarRing 𝕜]
    {A₁₁ : Matrix I₁ I₁ 𝕜} {A₁₂ : Matrix I₁ I₂ 𝕜} {A₂₁ : Matrix I₂ I₁ 𝕜}
    {A₂₂ : Matrix I₂ I₂ 𝕜} (h₁₁ : A₁₁.IsHermitian) (h₂₁ : A₂₁ = A₁₂ᴴ)
    (h₂₂ : A₂₂.IsHermitian) : (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, h₁₁.eq, h₂₂.eq, h₂₁,
    conjTranspose_conjTranspose]

private lemma dotProduct_fromBlocks_diag {I₁ I₂ 𝕜 : Type*} [Fintype I₁] [Fintype I₂]
    [CommRing 𝕜] [StarRing 𝕜] (A₁ : Matrix I₁ I₁ 𝕜) (A₂ : Matrix I₂ I₂ 𝕜) (x : I₁ ⊕ I₂ → 𝕜) :
    star x ⬝ᵥ Matrix.fromBlocks A₁ 0 0 A₂ *ᵥ x =
      star (x ∘ Sum.inl) ⬝ᵥ A₁ *ᵥ (x ∘ Sum.inl) +
        star (x ∘ Sum.inr) ⬝ᵥ A₂ *ᵥ (x ∘ Sum.inr) := by
  rw [show x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) from by ext (i | j) <;> rfl,
    Matrix.fromBlocks_mulVec]
  simp [dotProduct, Fintype.sum_sum_type]

private lemma posSemidef_fromBlocks_diag {I₁ I₂ 𝕜 : Type*} [Finite I₁] [Finite I₂] [RCLike 𝕜]
    {A₁ : Matrix I₁ I₁ 𝕜} {A₂ : Matrix I₂ I₂ 𝕜} (h₁ : A₁.PosSemidef) (h₂ : A₂.PosSemidef) :
    (Matrix.fromBlocks A₁ 0 0 A₂).PosSemidef := by
  have := Fintype.ofFinite I₁; have := Fintype.ofFinite I₂
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_fromBlocks h₁.isHermitian (by simp) h₂.isHermitian, fun x ↦ ?_⟩
  rw [dotProduct_fromBlocks_diag]
  obtain ⟨hr₁, hi₁⟩ := RCLike.nonneg_iff.mp (h₁.dotProduct_mulVec_nonneg (x ∘ Sum.inl))
  obtain ⟨hr₂, hi₂⟩ := RCLike.nonneg_iff.mp (h₂.dotProduct_mulVec_nonneg (x ∘ Sum.inr))
  exact RCLike.nonneg_iff.mpr ⟨by simp; linarith, by simp [hi₁, hi₂]⟩

private lemma posDef_fromBlocks_diag {I₁ I₂ 𝕜 : Type*} [Finite I₁] [Finite I₂] [RCLike 𝕜]
    {A₁ : Matrix I₁ I₁ 𝕜} {A₂ : Matrix I₂ I₂ 𝕜} (h₁ : A₁.PosDef) (h₂ : A₂.PosDef) :
    (Matrix.fromBlocks A₁ 0 0 A₂).PosDef := by
  have := Fintype.ofFinite I₁; have := Fintype.ofFinite I₂
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_fromBlocks h₁.isHermitian (by simp) h₂.isHermitian, fun x hx ↦ ?_⟩
  rw [dotProduct_fromBlocks_diag]
  obtain ⟨hr₁, hi₁⟩ := RCLike.nonneg_iff.mp (h₁.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inl))
  obtain ⟨hr₂, hi₂⟩ := RCLike.nonneg_iff.mp (h₂.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inr))
  have hpos : 0 < RCLike.re (star (x ∘ Sum.inl) ⬝ᵥ A₁ *ᵥ (x ∘ Sum.inl)) +
      RCLike.re (star (x ∘ Sum.inr) ⬝ᵥ A₂ *ᵥ (x ∘ Sum.inr)) := by
    by_cases hx₁ : x ∘ Sum.inl = 0
    · have hx₂ : x ∘ Sum.inr ≠ 0 := fun h0 ↦
        hx (by ext (i | j); exacts [congrFun hx₁ i, congrFun h0 j])
      obtain ⟨hp, -⟩ := RCLike.pos_iff.mp (h₂.dotProduct_mulVec_pos hx₂); linarith
    · obtain ⟨hp, -⟩ := RCLike.pos_iff.mp (h₁.dotProduct_mulVec_pos hx₁); linarith
  exact RCLike.pos_iff.mpr ⟨by simp [hpos], by simp [hi₁, hi₂]⟩

private lemma posDef_fromBlocks3_diag {I₁ I₂ I₃ 𝕜 : Type*} [Finite I₁] [Finite I₂] [Finite I₃]
    [RCLike 𝕜] {A₁ : Matrix I₁ I₁ 𝕜} {A₂ : Matrix I₂ I₂ 𝕜} {A₃ : Matrix I₃ I₃ 𝕜}
    (h₁ : A₁.PosDef) (h₂ : A₂.PosDef) (h₃ : A₃.PosDef) :
    (Matrix.fromBlocks3 A₁ 0 0 0 A₂ 0 0 0 A₃).PosDef := by
  rw [Matrix.fromBlocks3_def, Matrix.fromRows_zero, Matrix.fromCols_zero]
  exact posDef_fromBlocks_diag (posDef_fromBlocks_diag h₁ h₂) h₃

private lemma posSemidef_fromBlocks3_diag {I₁ I₂ I₃ 𝕜 : Type*} [Finite I₁] [Finite I₂]
    [Finite I₃] [RCLike 𝕜] {A₁ : Matrix I₁ I₁ 𝕜} {A₂ : Matrix I₂ I₂ 𝕜} {A₃ : Matrix I₃ I₃ 𝕜}
    (h₁ : A₁.PosSemidef) (h₂ : A₂.PosSemidef) (h₃ : A₃.PosSemidef) :
    (Matrix.fromBlocks3 A₁ 0 0 0 A₂ 0 0 0 A₃).PosSemidef := by
  rw [Matrix.fromBlocks3_def, Matrix.fromRows_zero, Matrix.fromCols_zero]
  exact posSemidef_fromBlocks_diag (posSemidef_fromBlocks_diag h₁ h₂) h₃

end PrivateHelpers

/-! ### 1. Case 1 ($E > 0$, index 0), Example 3.1 (Section 6.1), and Example 3.2 -/

section CaseOne

/-- **Case 1** (`glms.tex`, lines 283--285): if `sys.E.PosDef`, then `sys` is regular,
has index `0`, every staircase form has `n₂ = Fintype.card I`, and `sys.midpointHermPart τ` is
positive definite for `τ ≥ 0`. -/
theorem caseOne_isRegular_diffIndex_and_midpointHermPart {I 𝕜 : Type*} [Fintype I] [DecidableEq I]
    [RCLike 𝕜] {sys : DHDAESystem I 𝕜} (hE : sys.E.PosDef) :
    sys.IsRegular ∧ sys.diffIndex = 0 ∧
      (∀ st : sys.StaircaseForm,
        st.n₁ = 0 ∧ st.n₂ = Fintype.card I ∧ st.n₃ = 0 ∧ st.n₄ = 0 ∧ st.n₅ = 0) ∧
      (∀ τ : ℝ, 0 ≤ τ → (sys.midpointHermPart τ).PosDef) := by
  obtain ⟨hreg, h0⟩ := sys.posDef_E_iff_isRegular_and_diffIndex_eq_zero.mp hE
  refine ⟨hreg, h0, fun st ↦ ?_, fun τ hτ ↦ sys.posDef_midpointHermPart_of_posDef_E hE hτ⟩
  obtain ⟨hn1, hn4, hn3⟩ := (st.diffIndex_eq_zero_iff hreg).mp h0
  exact ⟨hn1, (st.diffIndex_eq_zero_iff_n₂_eq_card hreg).mp h0, hn3, hn4,
    st.isRegular_iff_n₅_eq_zero.mp hreg⟩

section Example31Mechanical

/-- Block state vector `[x₁; x₂]` in `EuclideanSpace 𝕜 (I ⊕ I)` for equation (3.2). -/
def mechanicalState {I 𝕜 : Type*} (x₁ x₂ : EuclideanSpace 𝕜 I) : EuclideanSpace 𝕜 (I ⊕ I) :=
  WithLp.toLp 2 (Sum.elim x₁.ofLp x₂.ofLp)
/-- Definitional formula for `mechanicalState`. -/
theorem mechanicalState_def {I 𝕜 : Type*} (x₁ x₂ : EuclideanSpace 𝕜 I) :
    mechanicalState x₁ x₂ = WithLp.toLp 2 (Sum.elim x₁.ofLp x₂.ofLp) := by rfl
/-- Left-block entry of `mechanicalState`. -/
@[simp, grind =] theorem mechanicalState_apply_inl {I 𝕜 : Type*}
    (x₁ x₂ : EuclideanSpace 𝕜 I) (i : I) :
    (mechanicalState x₁ x₂).ofLp (Sum.inl i) = x₁.ofLp i := by rfl
/-- Right-block entry of `mechanicalState`. -/
@[simp, grind =] theorem mechanicalState_apply_inr {I 𝕜 : Type*}
    (x₁ x₂ : EuclideanSpace 𝕜 I) (i : I) :
    (mechanicalState x₁ x₂).ofLp (Sum.inr i) = x₂.ofLp i := by rfl

section MechAPI
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]
variable {M D K : Matrix I I 𝕜} (hM : M.PosDef) (hK : K.PosDef) (hD : D.PosSemidef)

/-- **Example 3.1** (equation (3.2), `glms.tex`, lines 287--306;
Section 6.1, lines 905--925): first-order dHDAE on `I ⊕ I` of
$M \ddot{x} + D \dot{x} + K x = f$. -/
def mechanicalDHDAE : DHDAESystem (I ⊕ I) 𝕜 where
  E := Matrix.fromBlocks M 0 0 K
  J := Matrix.fromBlocks 0 (-K) K 0
  R := Matrix.fromBlocks D 0 0 0
  posSemidef_E := posSemidef_fromBlocks_diag hM.posSemidef hK.posSemidef
  conjTranspose_J := by
    rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_neg, conjTranspose_zero,
      conjTranspose_neg, hK.isHermitian.eq, neg_neg, neg_zero]
  posSemidef_R := posSemidef_fromBlocks_diag hD Matrix.PosSemidef.zero

/-- Flow matrix of `mechanicalDHDAE`. -/
theorem mechanicalDHDAE_E : (mechanicalDHDAE hM hK hD).E = Matrix.fromBlocks M 0 0 K := by rfl
/-- Skew-Hermitian structure matrix of `mechanicalDHDAE`. -/
theorem mechanicalDHDAE_J : (mechanicalDHDAE hM hK hD).J = Matrix.fromBlocks 0 (-K) K 0 := by rfl
/-- Dissipation matrix of `mechanicalDHDAE`. -/
theorem mechanicalDHDAE_R : (mechanicalDHDAE hM hK hD).R = Matrix.fromBlocks D 0 0 0 := by rfl
/-- For `mechanicalDHDAE`, `E = diag(M, K)` is positive definite. -/
theorem posDef_E_mechanicalDHDAE : (mechanicalDHDAE hM hK hD).E.PosDef :=
  posDef_fromBlocks_diag hM hK
/-- `mechanicalDHDAE` is regular. -/
theorem isRegular_mechanicalDHDAE : (mechanicalDHDAE hM hK hD).IsRegular :=
  (caseOne_isRegular_diffIndex_and_midpointHermPart (posDef_E_mechanicalDHDAE hM hK hD)).1
/-- `mechanicalDHDAE` has differentiation index `0`. -/
theorem diffIndex_mechanicalDHDAE : (mechanicalDHDAE hM hK hD).diffIndex = 0 :=
  (caseOne_isRegular_diffIndex_and_midpointHermPart (posDef_E_mechanicalDHDAE hM hK hD)).2.1
/-- For every `τ ≥ 0`, `(mechanicalDHDAE hM hK hD).midpointHermPart τ` is positive definite. -/
theorem posDef_midpointHermPart_mechanicalDHDAE {τ : ℝ} (hτ : 0 ≤ τ) :
    ((mechanicalDHDAE hM hK hD).midpointHermPart τ).PosDef :=
  (caseOne_isRegular_diffIndex_and_midpointHermPart
    (posDef_E_mechanicalDHDAE hM hK hD)).2.2.2 τ hτ

private lemma mechanicalDHDAE_mulVec_iff (x₁' x₂' x₁ x₂ f : I → 𝕜) :
    (mechanicalDHDAE hM hK hD).E *ᵥ Sum.elim x₁' x₂' =
        ((mechanicalDHDAE hM hK hD).J - (mechanicalDHDAE hM hK hD).R) *ᵥ Sum.elim x₁ x₂ +
          Sum.elim f 0 ↔
      M *ᵥ x₁' + D *ᵥ x₁ + K *ᵥ x₂ = f ∧ K *ᵥ x₂' = K *ᵥ x₁ := by
  rw [mechanicalDHDAE_E, mechanicalDHDAE_J, mechanicalDHDAE_R, fromBlocks_sub, sub_zero,
    zero_sub, Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec]
  simp only [zero_mulVec, add_zero, zero_add]
  refine ⟨fun h ↦ ⟨?_, by ext i; simpa using congrFun h (Sum.inr i)⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have h1 : M *ᵥ x₁' = (-D) *ᵥ x₁ + (-K) *ᵥ x₂ + f := by
      ext i; simpa [add_assoc] using congrFun h (Sum.inl i)
    rw [h1]; simp [neg_mulVec]; abel
  · have h1' : M *ᵥ x₁' = (-D) *ᵥ x₁ + (-K) *ᵥ x₂ + f := by rw [← h1]; simp [neg_mulVec]; abel
    ext (i | j); exacts [by simpa using congrFun h1' i, by simpa using congrFun h2 j]

/-- Pointwise equivalence between equation (3.1) and equation (3.2) for
`(x_dot, x)`. -/
theorem mechanicalODE_iff_dhdae (x x_dot x_ddot f : EuclideanSpace 𝕜 I) :
    M *ᵥ x_ddot.ofLp + D *ᵥ x_dot.ofLp + K *ᵥ x.ofLp = f.ofLp ↔
      (mechanicalDHDAE hM hK hD).E.toEuclideanLin (mechanicalState x_ddot x_dot) =
        ((mechanicalDHDAE hM hK hD).J - (mechanicalDHDAE hM hK hD).R).toEuclideanLin
          (mechanicalState x_dot x) + mechanicalState f 0 := by
  rw [← (WithLp.ofLp_injective 2).eq_iff]
  change _ ↔ (mechanicalDHDAE hM hK hD).E *ᵥ Sum.elim x_ddot.ofLp x_dot.ofLp =
    ((mechanicalDHDAE hM hK hD).J - (mechanicalDHDAE hM hK hD).R) *ᵥ
      Sum.elim x_dot.ofLp x.ofLp + Sum.elim f.ofLp 0
  rw [mechanicalDHDAE_mulVec_iff hM hK hD]; exact ⟨fun h ↦ ⟨h, rfl⟩, And.left⟩

/-- Trajectory equivalence between equation (3.1) and equation (3.2). -/
theorem mechanicalODE_hasDerivAt_iff_dhdae {x x_dot x_ddot f : ℝ → EuclideanSpace 𝕜 I} {t : ℝ}
    (hx : HasDerivAt x (x_dot t) t) (hx_dot : HasDerivAt x_dot (x_ddot t) t) :
    HasDerivAt (fun s ↦ mechanicalState (x_dot s) (x s))
        (mechanicalState (x_ddot t) (x_dot t)) t ∧
      (M *ᵥ (x_ddot t).ofLp + D *ᵥ (x_dot t).ofLp + K *ᵥ (x t).ofLp = (f t).ofLp ↔
        (mechanicalDHDAE hM hK hD).E.toEuclideanLin (mechanicalState (x_ddot t) (x_dot t)) =
          ((mechanicalDHDAE hM hK hD).J - (mechanicalDHDAE hM hK hD).R).toEuclideanLin
            (mechanicalState (x_dot t) (x t)) + mechanicalState (f t) 0) := by
  let L : EuclideanSpace 𝕜 I × EuclideanSpace 𝕜 I →ₗ[ℝ] EuclideanSpace 𝕜 (I ⊕ I) :=
    { toFun := fun p ↦ mechanicalState p.1 p.2
      map_add' := fun _ _ ↦ WithLp.ofLp_injective 2 (by ext (i | i) <;> rfl)
      map_smul' := fun _ _ ↦ WithLp.ofLp_injective 2 (by ext (i | i) <;> rfl) }
  exact ⟨L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hx_dot.prodMk hx),
    mechanicalODE_iff_dhdae hM hK hD (x t) (x_dot t) (x_ddot t) (f t)⟩

/-- Every solution `(x₁, x₂)` of equation (3.2) has `x₂' = x₁` and solves
equation (3.1). -/
theorem mechanicalDHDAE_solution_iff_secondOrderODE
    {x₁ x₂ x₁' x₂' f : ℝ → EuclideanSpace 𝕜 I} {t : ℝ} :
    (mechanicalDHDAE hM hK hD).E.toEuclideanLin (mechanicalState (x₁' t) (x₂' t)) =
        ((mechanicalDHDAE hM hK hD).J - (mechanicalDHDAE hM hK hD).R).toEuclideanLin
          (mechanicalState (x₁ t) (x₂ t)) + mechanicalState (f t) 0 ↔
      x₂' t = x₁ t ∧
        M *ᵥ (x₁' t).ofLp + D *ᵥ (x₁ t).ofLp + K *ᵥ (x₂ t).ofLp = (f t).ofLp := by
  rw [← (WithLp.ofLp_injective 2).eq_iff]
  change (mechanicalDHDAE hM hK hD).E *ᵥ Sum.elim (x₁' t).ofLp (x₂' t).ofLp =
      ((mechanicalDHDAE hM hK hD).J - (mechanicalDHDAE hM hK hD).R) *ᵥ
        Sum.elim (x₁ t).ofLp (x₂ t).ofLp + Sum.elim (f t).ofLp 0 ↔ _
  rw [mechanicalDHDAE_mulVec_iff hM hK hD]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨WithLp.ofLp_injective 2 (hK.mulVec_injective h2), h1⟩,
    fun ⟨hx2, h1⟩ ↦ ⟨h1, congrArg (K *ᵥ WithLp.ofLp ·) hx2⟩⟩

end MechAPI

/-- Non-vacuity witness on `Fin 2` for Example 3.1 and Section 6.1. -/
theorem exists_mechanicalDHDAE_brake_fin_two_witness :
    ∃ (M D K : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.PosDef) (hK : K.PosDef) (hD : D.PosSemidef),
      D ≠ 0 ∧ (mechanicalDHDAE hM hK hD).IsRegular ∧
        (mechanicalDHDAE hM hK hD).diffIndex = 0 ∧
        ((mechanicalDHDAE hM hK hD).midpointHermPart (1 / 1000)).PosDef := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 3]
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 5]
  have hM : M.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hK : K.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hD : D.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  exact ⟨M, D, K, hM, hK, hD, fun h ↦ by simpa [D] using congr_fun₂ h 0 0,
    isRegular_mechanicalDHDAE hM hK hD, diffIndex_mechanicalDHDAE hM hK hD,
    posDef_midpointHermPart_mechanicalDHDAE hM hK hD (by norm_num)⟩

end Example31Mechanical

section Example32Poroelastic
section PoroAPI
variable {I_u I_p 𝕜 : Type*} [Fintype I_u] [DecidableEq I_u] [Fintype I_p] [DecidableEq I_p]
  [RCLike 𝕜] {Y A : Matrix I_u I_u 𝕜} {M K : Matrix I_p I_p 𝕜} (hY : Y.PosDef) (hA : A.PosDef)
  (hM : M.PosDef) (hK : K.PosSemidef) (D : Matrix I_p I_u 𝕜)

/-- **Example 3.2** (equation (3.3), `glms.tex`, lines 308--323):
poroelasticity dHDAE on `(I_u ⊕ I_u) ⊕ I_p` with `E = diag(Y, A, M) > 0` and `K ≥ 0`. -/
def poroelasticDHDAE : DHDAESystem ((I_u ⊕ I_u) ⊕ I_p) 𝕜 where
  E := Matrix.fromBlocks3 Y 0 0 0 A 0 0 0 M
  J := Matrix.fromBlocks3 0 (-A) Dᴴ A 0 0 (-D) 0 0
  R := Matrix.fromBlocks3 0 0 0 0 0 0 0 0 K
  posSemidef_E := posSemidef_fromBlocks3_diag hY.posSemidef hA.posSemidef hM.posSemidef
  conjTranspose_J := by
    rw [Matrix.fromBlocks3_conjTranspose, Matrix.fromBlocks3_neg]; simp [hA.isHermitian.eq]
  posSemidef_R := posSemidef_fromBlocks3_diag Matrix.PosSemidef.zero Matrix.PosSemidef.zero hK

/-- Flow matrix of `poroelasticDHDAE`. -/
theorem poroelasticDHDAE_E :
    (poroelasticDHDAE hY hA hM hK D).E = Matrix.fromBlocks3 Y 0 0 0 A 0 0 0 M := by rfl
/-- Structure matrix of `poroelasticDHDAE`. -/
theorem poroelasticDHDAE_J :
    (poroelasticDHDAE hY hA hM hK D).J = Matrix.fromBlocks3 0 (-A) Dᴴ A 0 0 (-D) 0 0 := by rfl
/-- Dissipation matrix of `poroelasticDHDAE`. -/
theorem poroelasticDHDAE_R :
    (poroelasticDHDAE hY hA hM hK D).R = Matrix.fromBlocks3 0 0 0 0 0 0 0 0 K := by rfl
/-- For `poroelasticDHDAE`, `E = diag(Y, A, M)` is positive definite. -/
theorem posDef_E_poroelasticDHDAE : (poroelasticDHDAE hY hA hM hK D).E.PosDef :=
  posDef_fromBlocks3_diag hY hA hM
/-- `poroelasticDHDAE` is regular. -/
theorem isRegular_poroelasticDHDAE : (poroelasticDHDAE hY hA hM hK D).IsRegular :=
  (caseOne_isRegular_diffIndex_and_midpointHermPart (posDef_E_poroelasticDHDAE hY hA hM hK D)).1
/-- `poroelasticDHDAE` has differentiation index `0`. -/
theorem diffIndex_poroelasticDHDAE : (poroelasticDHDAE hY hA hM hK D).diffIndex = 0 :=
  (caseOne_isRegular_diffIndex_and_midpointHermPart (posDef_E_poroelasticDHDAE hY hA hM hK D)).2.1
/-- For `τ ≥ 0`, `(poroelasticDHDAE hY hA hM hK D).midpointHermPart τ` is positive definite. -/
theorem posDef_midpointHermPart_poroelasticDHDAE {τ : ℝ} (hτ : 0 ≤ τ) :
    ((poroelasticDHDAE hY hA hM hK D).midpointHermPart τ).PosDef :=
  (caseOne_isRegular_diffIndex_and_midpointHermPart
    (posDef_E_poroelasticDHDAE hY hA hM hK D)).2.2.2 τ hτ

/-- Block-equation equivalence for equation (3.3). -/
theorem poroelasticDHDAE_mulVec_iff (w w' u u' f : I_u → 𝕜) (p p' g : I_p → 𝕜) :
    let sys := poroelasticDHDAE hY hA hM hK D
    sys.E *ᵥ Matrix.vec3 w' u' p' = (sys.J - sys.R) *ᵥ Matrix.vec3 w u p +
        Matrix.vec3 f 0 g ↔
      (Y *ᵥ w' = -(A *ᵥ u) + Dᴴ *ᵥ p + f ∧
       A *ᵥ u' = A *ᵥ w ∧ M *ᵥ p' = -(D *ᵥ w) - K *ᵥ p + g) := by
  intro sys
  rw [poroelasticDHDAE_E, poroelasticDHDAE_J, poroelasticDHDAE_R, Matrix.fromBlocks3_sub,
    Matrix.fromBlocks3_mulVec_vec3, Matrix.fromBlocks3_mulVec_vec3, Matrix.vec3_add_vec3,
    Matrix.vec3_ext_iff]
  simp [neg_mulVec, sub_eq_add_neg, add_assoc]

end PoroAPI

/-- Non-vacuity witness for `poroelasticDHDAE` on `I_u = Fin 2`, `I_p = Fin 1`. -/
theorem exists_poroelasticDHDAE_witness :
    ∃ (Y A : Matrix (Fin 2) (Fin 2) ℝ) (M K : Matrix (Fin 1) (Fin 1) ℝ)
      (D : Matrix (Fin 1) (Fin 2) ℝ) (hY : Y.PosDef) (hA : A.PosDef) (hM : M.PosDef)
      (hK : K.PosSemidef), D ≠ 0 ∧ K ≠ 0 ∧ (poroelasticDHDAE hY hA hM hK D).IsRegular ∧
        (poroelasticDHDAE hY hA hM hK D).diffIndex = 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 3]
  let D : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 2]]
  have hA : A.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  exact ⟨1, A, 1, 1, D, Matrix.PosDef.one, hA, Matrix.PosDef.one, Matrix.PosSemidef.one,
    fun h ↦ by simpa [D] using congr_fun₂ h 0 0, one_ne_zero,
    isRegular_poroelasticDHDAE Matrix.PosDef.one hA Matrix.PosDef.one Matrix.PosSemidef.one D,
    diffIndex_poroelasticDHDAE Matrix.PosDef.one hA Matrix.PosDef.one Matrix.PosSemidef.one D⟩

end Example32Poroelastic

end CaseOne

end Papers.arxiv_2111_05616
