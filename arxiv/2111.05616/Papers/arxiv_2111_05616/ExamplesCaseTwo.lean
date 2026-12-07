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

public import Papers.arxiv_2111_05616.StaircaseIndex

/-!
# Linear dHDAE Cases: Case 2 (Index 1), RLC Circuit, and Stabilized Stokes

Formalization under standard Lean axioms of Section 3 Case 2 (equation (3.4)), Example 3.3
(Figure 1), Example 3.4, and Section 6.2 for Candan Güdücü, Jörg
Liesen, Volker Mehrmann, and Daniel B. Szyld,
*On Non-Hermitian Positive (Semi)Definite Linear Algebraic Systems Arising from Dissipative
Hamiltonian DAEs* (`arXiv:2111.05616v3`):

1. **General Case 2 (equation (3.4), index 1)**: `caseTwoDHDAE`, regularity
   (`isRegular_caseTwoDHDAE`), index characterization (`diffIndex_caseTwoDHDAE`), positive
   definiteness of the implicit midpoint Hermitian part under `R₂₂.PosDef`
   (`posDef_midpointHermPart_of_posDef_R₂₂`), sharpness witness for `R₂₂ = 0`
   (`exists_caseTwo_singular_midpointHermPart`), and staircase nullspace splitting
   (`staircase_caseTwo_of_diffIndex_eq_one`).
2. **Example 3.3 (Figure 1)**: `circuitDHDAE`, KCL/KVL equivalence
   (`circuit_equations_iff`), Case 2 block identification, regularity/index 1 despite singular
   `E` and `R`, positive definite midpoint Hermitian part, and unit-parameter witness.
3. **Example 3.4 and Section 6.2**:
   `stokesSaddleMatrix`, `stokesStabDHDAE`, exact midpoint-to-saddle-matrix link, pure Stokes
   specialization, sign check `stokesStab_J₂₂_sub_R₂₂_eq_and_ne`, nonsingularity and
   positive-real spectrum of `stokesSaddleMatrix`, and `Fin 2 ⊕ Fin 1` witness.

## Source correspondence

- `glms.tex`: Section 3 Case 2, lines 326--389; Section 6.2, lines 1005--1014.
- In Example 3.4 (`glms.tex`, line 387), equation (3.5) gives
  $J_{22} = 0$ and $R_{22} = -C > 0$, so $J_{22} - R_{22} = 0 - (-C) = C$ (negative definite
  and nonsingular), whereas line 387 writes $J_{22} - R_{22} = -C$
  (`stokesStab_J₂₂_sub_R₂₂_eq_and_ne`).
-/

public section

open Matrix
open scoped Matrix InnerProductSpace MatrixOrder ComplexOrder

namespace Papers.arxiv_2111_05616

section CaseTwoHelpers

private lemma caseTwo_isUnit_iff_forall_mulVec_eq_zero {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
    [RCLike 𝕜] {M : Matrix ι ι 𝕜} : IsUnit M ↔ ∀ v : ι → 𝕜, M *ᵥ v = 0 → v = 0 := by
  refine ⟨fun hu v hv ↦ Matrix.eq_zero_of_mulVec_eq_zero
    ((Matrix.isUnit_iff_isUnit_det M).mp hu).ne_zero hv, fun h ↦ ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; intro hdet
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet; exact hv_ne (h v hv0)

private lemma caseTwo_fromBlocks_sub {I₁ I₂ α : Type*} [Sub α] (A₁₁ B₁₁ : Matrix I₁ I₁ α)
    (A₁₂ B₁₂ : Matrix I₁ I₂ α) (A₂₁ B₂₁ : Matrix I₂ I₁ α) (A₂₂ B₂₂ : Matrix I₂ I₂ α) :
    Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ - Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂ =
      Matrix.fromBlocks (A₁₁ - B₁₁) (A₁₂ - B₁₂) (A₂₁ - B₂₁) (A₂₂ - B₂₂) := by
  ext (i | i) (j | j) <;> rfl

private lemma caseTwo_isHermitian_fromBlocks {I₁ I₂ 𝕜 : Type*} [Ring 𝕜] [StarRing 𝕜]
    {A₁₁ : Matrix I₁ I₁ 𝕜} {A₁₂ : Matrix I₁ I₂ 𝕜} {A₂₁ : Matrix I₂ I₁ 𝕜}
    {A₂₂ : Matrix I₂ I₂ 𝕜} (h₁₁ : A₁₁.IsHermitian) (h₂₁ : A₂₁ = A₁₂ᴴ)
    (h₂₂ : A₂₂.IsHermitian) : (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, h₁₁.eq, h₂₂.eq, h₂₁,
    conjTranspose_conjTranspose]

private lemma caseTwo_dotProduct_fromBlocks_diag {I₁ I₂ 𝕜 : Type*} [Fintype I₁] [Fintype I₂]
    [CommRing 𝕜] [StarRing 𝕜] (A₁ : Matrix I₁ I₁ 𝕜) (A₂ : Matrix I₂ I₂ 𝕜) (x : I₁ ⊕ I₂ → 𝕜) :
    star x ⬝ᵥ Matrix.fromBlocks A₁ 0 0 A₂ *ᵥ x =
      star (x ∘ Sum.inl) ⬝ᵥ A₁ *ᵥ (x ∘ Sum.inl) +
        star (x ∘ Sum.inr) ⬝ᵥ A₂ *ᵥ (x ∘ Sum.inr) := by
  rw [show x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) from by ext (i | j) <;> rfl,
    Matrix.fromBlocks_mulVec]
  simp [dotProduct, Fintype.sum_sum_type]

private lemma caseTwo_posSemidef_fromBlocks_diag {I₁ I₂ 𝕜 : Type*} [Finite I₁] [Finite I₂]
    [RCLike 𝕜] {A₁ : Matrix I₁ I₁ 𝕜} {A₂ : Matrix I₂ I₂ 𝕜} (h₁ : A₁.PosSemidef)
    (h₂ : A₂.PosSemidef) : (Matrix.fromBlocks A₁ 0 0 A₂).PosSemidef := by
  have := Fintype.ofFinite I₁; have := Fintype.ofFinite I₂
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨caseTwo_isHermitian_fromBlocks h₁.isHermitian (by simp) h₂.isHermitian, fun x ↦ ?_⟩
  rw [caseTwo_dotProduct_fromBlocks_diag]
  obtain ⟨hr₁, hi₁⟩ := RCLike.nonneg_iff.mp (h₁.dotProduct_mulVec_nonneg (x ∘ Sum.inl))
  obtain ⟨hr₂, hi₂⟩ := RCLike.nonneg_iff.mp (h₂.dotProduct_mulVec_nonneg (x ∘ Sum.inr))
  exact RCLike.nonneg_iff.mpr ⟨by simp; linarith, by simp [hi₁, hi₂]⟩

private lemma caseTwo_posDef_fromBlocks_diag {I₁ I₂ 𝕜 : Type*} [Finite I₁] [Finite I₂] [RCLike 𝕜]
    {A₁ : Matrix I₁ I₁ 𝕜} {A₂ : Matrix I₂ I₂ 𝕜} (h₁ : A₁.PosDef) (h₂ : A₂.PosDef) :
    (Matrix.fromBlocks A₁ 0 0 A₂).PosDef := by
  have := Fintype.ofFinite I₁; have := Fintype.ofFinite I₂
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨caseTwo_isHermitian_fromBlocks h₁.isHermitian (by simp) h₂.isHermitian, fun x hx ↦ ?_⟩
  rw [caseTwo_dotProduct_fromBlocks_diag]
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

end CaseTwoHelpers

/-! ### 1. General Case 2 (index 1) -/

section CaseTwo

section GeneralCaseTwo
variable {I₁ I₂ 𝕜 : Type*} [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
  [RCLike 𝕜]

section CaseTwoAPI
variable {E₁₁ : Matrix I₁ I₁ 𝕜} {J₁₁ : Matrix I₁ I₁ 𝕜} {J₁₂ : Matrix I₁ I₂ 𝕜}
  {J₂₁ : Matrix I₂ I₁ 𝕜} {J₂₂ : Matrix I₂ I₂ 𝕜} {R₁₁ : Matrix I₁ I₁ 𝕜}
  {R₁₂ : Matrix I₁ I₂ 𝕜} {R₂₁ : Matrix I₂ I₁ 𝕜} {R₂₂ : Matrix I₂ I₂ 𝕜}
  (hE₁₁ : E₁₁.PosDef)
  (hJ : (Matrix.fromBlocks J₁₁ J₁₂ J₂₁ J₂₂)ᴴ = -Matrix.fromBlocks J₁₁ J₁₂ J₂₁ J₂₂)
  (hR : (Matrix.fromBlocks R₁₁ R₁₂ R₂₁ R₂₂).PosSemidef)

/-- **Case 2** (equation (3.4), `glms.tex`, lines 326--336): block-partitioned dHDAE on `I₁ ⊕ I₂`
with `E = diag(E₁₁, 0)` and `E₁₁ > 0`. -/
def caseTwoDHDAE : DHDAESystem (I₁ ⊕ I₂) 𝕜 where
  E := Matrix.fromBlocks E₁₁ 0 0 0
  J := Matrix.fromBlocks J₁₁ J₁₂ J₂₁ J₂₂
  R := Matrix.fromBlocks R₁₁ R₁₂ R₂₁ R₂₂
  posSemidef_E := caseTwo_posSemidef_fromBlocks_diag hE₁₁.posSemidef Matrix.PosSemidef.zero
  conjTranspose_J := hJ
  posSemidef_R := hR

/-- Flow matrix of `caseTwoDHDAE`. -/
theorem caseTwoDHDAE_E : (caseTwoDHDAE hE₁₁ hJ hR).E = Matrix.fromBlocks E₁₁ 0 0 0 := by rfl
/-- Skew-Hermitian structure matrix of `caseTwoDHDAE`. -/
theorem caseTwoDHDAE_J :
    (caseTwoDHDAE hE₁₁ hJ hR).J = Matrix.fromBlocks J₁₁ J₁₂ J₂₁ J₂₂ := by rfl
/-- Dissipation matrix of `caseTwoDHDAE`. -/
theorem caseTwoDHDAE_R :
    (caseTwoDHDAE hE₁₁ hJ hR).R = Matrix.fromBlocks R₁₁ R₁₂ R₂₁ R₂₂ := by rfl

private lemma caseTwo_ker_E_and_drift (h₂₂ : IsUnit (J₂₂ - R₂₂)) {x : I₁ ⊕ I₂ → 𝕜}
    (hE : (caseTwoDHDAE hE₁₁ hJ hR).E *ᵥ x = 0)
    (h₂ : (((caseTwoDHDAE hE₁₁ hJ hR).J - (caseTwoDHDAE hE₁₁ hJ hR).R) *ᵥ x) ∘
      Sum.inr = 0) : x = 0 := by
  have hx₁ : x ∘ Sum.inl = 0 := hE₁₁.mulVec_injective <| by
    simpa [caseTwoDHDAE_E, Matrix.fromBlocks_mulVec] using congr_arg (· ∘ Sum.inl) hE
  have hx_elim : x = Sum.elim (0 : I₁ → 𝕜) (x ∘ Sum.inr) := by
    ext (i | j); exacts [congrFun hx₁ i, rfl]
  have hx₂ : x ∘ Sum.inr = 0 := (caseTwo_isUnit_iff_forall_mulVec_eq_zero.mp h₂₂) _ <| by
    rw [hx_elim, caseTwoDHDAE_J, caseTwoDHDAE_R, caseTwo_fromBlocks_sub,
      Matrix.fromBlocks_mulVec] at h₂
    simpa using h₂
  ext (i | j); exacts [congrFun hx₁ i, congrFun hx₂ j]

/-- Every `caseTwoDHDAE` system with nonsingular `J₂₂ - R₂₂` is regular. -/
theorem isRegular_caseTwoDHDAE (h₂₂ : IsUnit (J₂₂ - R₂₂)) :
    (caseTwoDHDAE hE₁₁ hJ hR).IsRegular := by
  rw [(caseTwoDHDAE hE₁₁ hJ hR).isRegular_iff_ker_eq_bot]; intro x hE hJ0 hR0
  exact caseTwo_ker_E_and_drift hE₁₁ hJ hR h₂₂ hE (by simp [sub_mulVec, hJ0, hR0])

/-- Every `caseTwoDHDAE` system with nonsingular `J₂₂ - R₂₂` has differentiation index `1`
when `I₂` is nonempty (and `0` when `I₂` is empty). -/
theorem diffIndex_caseTwoDHDAE (h₂₂ : IsUnit (J₂₂ - R₂₂)) :
    (caseTwoDHDAE hE₁₁ hJ hR).diffIndex = if 0 < Fintype.card I₂ then 1 else 0 := by
  let sys := caseTwoDHDAE hE₁₁ hJ hR
  have hreg : sys.IsRegular := isRegular_caseTwoDHDAE hE₁₁ hJ hR h₂₂
  split_ifs with hpos
  · obtain ⟨j₀⟩ := Fintype.card_pos_iff.mp hpos
    refine (sys.diffIndex_eq_one_iff_ker_drift_disjoint_range hreg).mpr ⟨?_, ?_⟩
    · intro hu
      let v : I₁ ⊕ I₂ → 𝕜 := Sum.elim (0 : I₁ → 𝕜) (Pi.single j₀ 1)
      have hv0 : v = 0 := caseTwo_isUnit_iff_forall_mulVec_eq_zero.mp hu v
        (by ext (i | j) <;> simp [v, sys, caseTwoDHDAE_E])
      exact (one_ne_zero : (1 : 𝕜) ≠ 0) (by simpa [v] using congrFun hv0 (Sum.inr j₀))
    · intro x hE ⟨y, hy⟩
      have hEy2 : (sys.E *ᵥ y) ∘ Sum.inr = 0 := by
        ext j; simp [sys, caseTwoDHDAE_E, Matrix.fromBlocks_mulVec]
      exact caseTwo_ker_E_and_drift hE₁₁ hJ hR h₂₂ hE (by rw [hy, hEy2])
  · have : IsEmpty I₂ := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hpos)
    have h0_pd : (0 : Matrix I₂ I₂ 𝕜).PosDef := Matrix.posDef_iff_dotProduct_mulVec.mpr
      ⟨by simp [Matrix.IsHermitian], fun _ hx ↦ False.elim (hx (funext fun i ↦ isEmptyElim i))⟩
    exact (sys.posDef_E_iff_isRegular_and_diffIndex_eq_zero.mp
      (caseTwo_posDef_fromBlocks_diag hE₁₁ h0_pd)).2

/-- When `[Nonempty I₂]`, `caseTwoDHDAE` with nonsingular `J₂₂ - R₂₂` has index `1`. -/
theorem diffIndex_caseTwoDHDAE_of_nonempty [Nonempty I₂] (h₂₂ : IsUnit (J₂₂ - R₂₂)) :
    (caseTwoDHDAE hE₁₁ hJ hR).diffIndex = 1 := by
  rw [diffIndex_caseTwoDHDAE hE₁₁ hJ hR h₂₂]
  exact ite_eq_left_iff.mpr fun h ↦ absurd Fintype.card_pos h

/-- **Case 2 midpoint positive definiteness** (`glms.tex`, line 336): if `R₂₂.PosDef`
and `0 < τ`, then `(caseTwoDHDAE ...).midpointHermPart τ` is positive definite. -/
theorem posDef_midpointHermPart_of_posDef_R₂₂ (hR₂₂ : R₂₂.PosDef) {τ : ℝ} (hτ : 0 < τ) :
    ((caseTwoDHDAE hE₁₁ hJ hR).midpointHermPart τ).PosDef := by
  let sys := caseTwoDHDAE hE₁₁ hJ hR
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨sys.isHermitian_midpointHermPart τ, fun x hx ↦ ?_⟩
  let x₁ := x ∘ Sum.inl; let x₂ := x ∘ Sum.inr
  have hx_elim : x = Sum.elim x₁ x₂ := by ext (i | j) <;> rfl
  have hE_dot : star x ⬝ᵥ sys.E *ᵥ x = star x₁ ⬝ᵥ E₁₁ *ᵥ x₁ := by
    conv_lhs => rw [hx_elim, caseTwoDHDAE_E, Matrix.fromBlocks_mulVec]
    simp [dotProduct, Fintype.sum_sum_type]
  rw [DHDAESystem.midpointHermPart_def, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, hE_dot, ← RCLike.real_smul_eq_coe_mul]
  obtain ⟨hrE, hiE⟩ := RCLike.nonneg_iff.mp (hE₁₁.posSemidef.dotProduct_mulVec_nonneg x₁)
  obtain ⟨hrR, hiR⟩ := RCLike.nonneg_iff.mp (hR.dotProduct_mulVec_nonneg x)
  change 0 ≤ RCLike.re (star x ⬝ᵥ sys.R *ᵥ x) at hrR
  have hpos_re : 0 < RCLike.re (star x₁ ⬝ᵥ E₁₁ *ᵥ x₁) +
      (τ / 2) * RCLike.re (star x ⬝ᵥ sys.R *ᵥ x) := by
    by_cases hx₁ : x₁ = 0
    · have hx₂ : x₂ ≠ 0 := fun h0 ↦ hx (by ext (i | j); exacts [congrFun hx₁ i, congrFun h0 j])
      have hR_dot : star x ⬝ᵥ sys.R *ᵥ x = star x₂ ⬝ᵥ R₂₂ *ᵥ x₂ := by
        rw [hx_elim, hx₁, caseTwoDHDAE_R, Matrix.fromBlocks_mulVec]
        simp [dotProduct, Fintype.sum_sum_type]
      obtain ⟨hr₂, -⟩ := RCLike.pos_iff.mp (hR₂₂.dotProduct_mulVec_pos hx₂)
      rw [hR_dot]; nlinarith
    · obtain ⟨hr₁, -⟩ := RCLike.pos_iff.mp (hE₁₁.dotProduct_mulVec_pos hx₁); nlinarith
  exact RCLike.pos_iff.mpr ⟨by simpa [map_add, RCLike.smul_re] using hpos_re, by
    rw [map_add, RCLike.smul_im, hiE, show RCLike.im (star x ⬝ᵥ sys.R *ᵥ x) = 0 from hiR,
      mul_zero, add_zero]⟩

end CaseTwoAPI
end GeneralCaseTwo

/-- **Sharpness of `R₂₂.PosDef` in Case 2**: regular index-1 Case 2 system (`I₁ = Fin 1`,
`I₂ = Fin 2`, `R₂₂ = 0`, `J₂₂ = !![0, 1; -1, 0]`) with singular `midpointHermPart τ` for all
`τ : ℝ`. -/
theorem exists_caseTwo_singular_midpointHermPart (𝕜 : Type*) [RCLike 𝕜] :
    ∃ (E₁₁ : Matrix (Fin 1) (Fin 1) 𝕜)
      (J₁₁ : Matrix (Fin 1) (Fin 1) 𝕜) (J₁₂ : Matrix (Fin 1) (Fin 2) 𝕜)
      (J₂₁ : Matrix (Fin 2) (Fin 1) 𝕜) (J₂₂ : Matrix (Fin 2) (Fin 2) 𝕜)
      (R₁₁ : Matrix (Fin 1) (Fin 1) 𝕜) (R₁₂ : Matrix (Fin 1) (Fin 2) 𝕜)
      (R₂₁ : Matrix (Fin 2) (Fin 1) 𝕜) (R₂₂ : Matrix (Fin 2) (Fin 2) 𝕜)
      (hE₁₁ : E₁₁.PosDef)
      (hJ : (Matrix.fromBlocks J₁₁ J₁₂ J₂₁ J₂₂)ᴴ = -Matrix.fromBlocks J₁₁ J₁₂ J₂₁ J₂₂)
      (hR : (Matrix.fromBlocks R₁₁ R₁₂ R₂₁ R₂₂).PosSemidef),
      IsUnit (J₂₂ - R₂₂) ∧ R₂₂ = 0 ∧ (caseTwoDHDAE hE₁₁ hJ hR).IsRegular ∧
        (caseTwoDHDAE hE₁₁ hJ hR).diffIndex = 1 ∧
        ∀ τ : ℝ, ¬ ((caseTwoDHDAE hE₁₁ hJ hR).midpointHermPart τ).PosDef ∧
          ¬ IsUnit ((caseTwoDHDAE hE₁₁ hJ hR).midpointHermPart τ) := by
  let J₂₂ : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![0, 1], ![-1, 0]]
  have hE₁₁ : (1 : Matrix (Fin 1) (Fin 1) 𝕜).PosDef := Matrix.PosDef.one
  have hJ : (Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) 𝕜) 0 0 J₂₂)ᴴ =
      -Matrix.fromBlocks 0 0 0 J₂₂ := by
    ext (i | i) (j | j) <;> [simp; simp; simp; (fin_cases i <;> fin_cases j <;> simp [J₂₂])]
  have hR : (Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) 𝕜) 0 0
      (0 : Matrix (Fin 2) (Fin 2) 𝕜)).PosSemidef := by
    rw [Matrix.fromBlocks_zero]; exact Matrix.PosSemidef.zero
  have h₂₂ : IsUnit (J₂₂ - 0) := by
    rw [sub_zero]; refine caseTwo_isUnit_iff_forall_mulVec_eq_zero.mpr fun v hv ↦ ?_
    ext i; fin_cases i
    · simpa [J₂₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv 1
    · simpa [J₂₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv 0
  refine ⟨1, 0, 0, 0, J₂₂, 0, 0, 0, 0, hE₁₁, hJ, hR, h₂₂, rfl,
    isRegular_caseTwoDHDAE hE₁₁ hJ hR h₂₂, diffIndex_caseTwoDHDAE_of_nonempty hE₁₁ hJ hR h₂₂,
    fun τ ↦ ?_⟩
  have hsing : ¬ IsUnit ((caseTwoDHDAE hE₁₁ hJ hR).midpointHermPart τ) := fun hu ↦ by
    let v : Fin 1 ⊕ Fin 2 → 𝕜 := Sum.elim (0 : Fin 1 → 𝕜) 1
    have hv0 : v = 0 := caseTwo_isUnit_iff_forall_mulVec_eq_zero.mp hu v <| by
      rw [DHDAESystem.midpointHermPart_def, caseTwoDHDAE_E, caseTwoDHDAE_R, add_mulVec,
        smul_mulVec, Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec]
      ext (i | j) <;> simp [v]
    exact one_ne_zero (congrFun hv0 (Sum.inr 0))
  exact ⟨fun hpd ↦ hsing hpd.isUnit, hsing⟩

/-- **Unitary nullspace splitting for index-1 systems** (`glms.tex`, line 335):
every staircase form `st` of a regular index-1 dHDAE has `n₁ = n₄ = n₅ = 0`, `0 < n₃`,
`E₂₂.PosDef`, `IsUnit (J₃₃ - R₃₃)`, and conjugates `sys.E` to `fromBlocks st.E₂₂ 0 0 0`. -/
theorem staircase_caseTwo_of_diffIndex_eq_one {I 𝕜 : Type*} [Fintype I] [DecidableEq I]
    [RCLike 𝕜] {sys : DHDAESystem I 𝕜} (hreg : sys.IsRegular) (h1 : sys.diffIndex = 1)
    (st : sys.StaircaseForm) :
    st.n₁ = 0 ∧ st.n₄ = 0 ∧ st.n₅ = 0 ∧ 0 < st.n₃ ∧ st.E₂₂.PosDef ∧
      IsUnit (st.J₃₃ - st.R₃₃) ∧
      ∀ (i : Fin st.n₂ ⊕ Fin st.n₃) (j : Fin st.n₂ ⊕ Fin st.n₃),
        let idx : Fin st.n₂ ⊕ Fin st.n₃ → StaircaseIdx st.n₁ st.n₂ st.n₃ st.n₄ st.n₅ :=
          Sum.elim (fun a ↦ Sum.inl (Sum.inl (Sum.inr a))) (fun b ↦ Sum.inl (Sum.inr b))
        (st.Vᴴ * sys.E * st.V) (idx i) (idx j) = Matrix.fromBlocks st.E₂₂ 0 0 0 i j := by
  obtain ⟨hn1, hn4, hn3⟩ := (st.diffIndex_eq_one_iff hreg).mp h1
  refine ⟨hn1, hn4, st.isRegular_iff_n₅_eq_zero.mp hreg, hn3, st.posDef_E₂₂,
    st.isUnit_J₃₃_sub_R₃₃, fun i j ↦ ?_⟩
  intro idx; rw [st.conj_E, staircaseFlow_def]
  rcases i with a | b <;> rcases j with c | d <;> simp [idx]

/-! ### 2. Example 3.3: Five-state RLC circuit (Figure 1) -/

section Example33Circuit

/-- Flow matrix $E = \mathrm{diag}(L, C_1, C_2, 0, 0)$. -/
def circuitE (L C₁ C₂ : ℝ) : Matrix (Fin 5) (Fin 5) ℝ := Matrix.diagonal ![L, C₁, C₂, 0, 0]
/-- Definitional formula for `circuitE`. -/
theorem circuitE_def (L C₁ C₂ : ℝ) :
    circuitE L C₁ C₂ = Matrix.diagonal ![L, C₁, C₂, 0, 0] := by rfl
/-- Structure matrix $J$ of the RLC circuit (`glms.tex`, Example 3.3, line 364). -/
def circuitJ : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![![0, -1, 1, 0, 0], ![1, 0, 0, -1, 0], ![-1, 0, 0, 0, -1],
              ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0]]
/-- Definitional formula for `circuitJ`. -/
theorem circuitJ_def :
    circuitJ = Matrix.of ![![0, -1, 1, 0, 0], ![1, 0, 0, -1, 0], ![-1, 0, 0, 0, -1],
                           ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0]] := by rfl
/-- Dissipation matrix $R = \mathrm{diag}(R_L, 0, 0, R_G, R_R)$. -/
def circuitR (R_L R_G R_R : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.diagonal ![R_L, 0, 0, R_G, R_R]
/-- Definitional formula for `circuitR`. -/
theorem circuitR_def (R_L R_G R_R : ℝ) :
    circuitR R_L R_G R_R = Matrix.diagonal ![R_L, 0, 0, R_G, R_R] := by rfl

section CircuitAPI
variable {L C₁ C₂ R_G R_L R_R : ℝ} (hL : 0 < L) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
  (hRG : 0 < R_G) (hRL : 0 < R_L) (hRR : 0 < R_R)

/-- **Example 3.3** (Figure 1, `glms.tex`, lines 350--372): the five-state RLC
circuit modeled as a `DHDAESystem (Fin 5) ℝ` with $L, C_1, C_2, R_G, R_L, R_R > 0$. -/
def circuitDHDAE : DHDAESystem (Fin 5) ℝ where
  E := circuitE L C₁ C₂
  J := circuitJ
  R := circuitR R_L R_G R_R
  posSemidef_E :=
    Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> simp [hL.le, hC₁.le, hC₂.le]
  conjTranspose_J := by ext i j; fin_cases i <;> fin_cases j <;> simp [circuitJ_def]
  posSemidef_R :=
    Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> simp [hRL.le, hRG.le, hRR.le]

/-- Flow matrix of `circuitDHDAE`. -/
theorem circuitDHDAE_E : (circuitDHDAE hL hC₁ hC₂ hRG hRL hRR).E = circuitE L C₁ C₂ := by rfl
/-- Structure matrix of `circuitDHDAE`. -/
theorem circuitDHDAE_J : (circuitDHDAE hL hC₁ hC₂ hRG hRL hRR).J = circuitJ := by rfl
/-- Dissipation matrix of `circuitDHDAE`. -/
theorem circuitDHDAE_R : (circuitDHDAE hL hC₁ hC₂ hRG hRL hRR).R = circuitR R_L R_G R_R := by rfl

/-- Exact equivalence between the five RLC circuit KCL/KVL equations
(`glms.tex`, lines 353--359) and `circuitDHDAE`. -/
theorem circuit_equations_iff (I_L I_L' V₁ V₁' V₂ V₂' I_G I_G' I_R I_R' E_G : ℝ) :
    (L * I_L' = -R_L * I_L + V₂ - V₁ ∧ C₁ * V₁' = I_L - I_G ∧ C₂ * V₂' = -I_L - I_R ∧
     (0 : ℝ) = -R_G * I_G + V₁ + E_G ∧ (0 : ℝ) = -R_R * I_R + V₂) ↔
      (circuitDHDAE hL hC₁ hC₂ hRG hRL hRR).E *ᵥ ![I_L', V₁', V₂', I_G', I_R'] =
        ((circuitDHDAE hL hC₁ hC₂ hRG hRL hRR).J - (circuitDHDAE hL hC₁ hC₂ hRG hRL hRR).R) *ᵥ
          ![I_L, V₁, V₂, I_G, I_R] + ![0, 0, 0, E_G, 0] := by
  rw [circuitDHDAE_E, circuitDHDAE_J, circuitDHDAE_R, circuitE_def, circuitJ_def, circuitR_def]
  refine ⟨fun ⟨_, _, _, _, _⟩ ↦ by ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five] <;> linarith, fun h ↦ ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> [have hi := congrFun h 0; have hi := congrFun h 1;
    have hi := congrFun h 2; have hi := congrFun h 3; have hi := congrFun h 4] <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five] at hi <;> linarith

/-- Explicit Case 2 block identification of `circuitDHDAE` via `finSumFinEquiv`. -/
theorem circuitDHDAE_reindex_eq_caseTwo :
    let sys := circuitDHDAE hL hC₁ hC₂ hRG hRL hRR
    let E₁₁ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![L, C₁, C₂]
    let J₁₁ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, -1, 1], ![1, 0, 0], ![-1, 0, 0]]
    let J₁₂ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![0, 0], ![-1, 0], ![0, -1]]
    let J₂₁ : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![0, 1, 0], ![0, 0, 1]]
    let J₂₂ : Matrix (Fin 2) (Fin 2) ℝ := 0
    let R₁₁ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![R_L, 0, 0]
    let R₂₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![R_G, R_R]
    ∃ (hE₁₁ : E₁₁.PosDef)
      (hJ : (Matrix.fromBlocks J₁₁ J₁₂ J₂₁ J₂₂)ᴴ = -Matrix.fromBlocks J₁₁ J₁₂ J₂₁ J₂₂)
      (hR : (Matrix.fromBlocks R₁₁ 0 0 R₂₂).PosSemidef),
      IsUnit (J₂₂ - R₂₂) ∧ R₂₂.PosDef ∧
      sys.E.submatrix finSumFinEquiv finSumFinEquiv = (caseTwoDHDAE hE₁₁ hJ hR).E ∧
      sys.J.submatrix finSumFinEquiv finSumFinEquiv = (caseTwoDHDAE hE₁₁ hJ hR).J ∧
      sys.R.submatrix finSumFinEquiv finSumFinEquiv = (caseTwoDHDAE hE₁₁ hJ hR).R := by
  intro sys E₁₁ J₁₁ J₁₂ J₂₁ J₂₂ R₁₁ R₂₂
  have hE₁₁ : E₁₁.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> simp [hL, hC₁, hC₂]
  have hJ : (Matrix.fromBlocks J₁₁ J₁₂ J₂₁ J₂₂)ᴴ = -Matrix.fromBlocks J₁₁ J₁₂ J₂₁ J₂₂ := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [J₁₁, J₁₂, J₂₁, J₂₂]
  have hR₁₁ : R₁₁.PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> simp [hRL.le]
  have hR₂₂ : R₂₂.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> simp [hRG, hRR]
  have hR := caseTwo_posSemidef_fromBlocks_diag hR₁₁ hR₂₂.posSemidef
  have h₂₂ : IsUnit (J₂₂ - R₂₂) := by
    rw [show J₂₂ - R₂₂ = -R₂₂ from zero_sub R₂₂]; exact hR₂₂.isUnit.neg
  refine ⟨hE₁₁, hJ, hR, h₂₂, hR₂₂, ?_, ?_, ?_⟩ <;>
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [sys, circuitDHDAE_E, circuitDHDAE_J, circuitDHDAE_R, circuitE_def, circuitJ_def,
        circuitR_def, E₁₁, J₁₁, J₁₂, J₂₁, J₂₂, R₁₁, R₂₂, caseTwoDHDAE_E, caseTwoDHDAE_J,
        caseTwoDHDAE_R, finSumFinEquiv]

/-- `circuitDHDAE` is regular and has differentiation index `1`. -/
theorem isRegular_and_diffIndex_circuitDHDAE :
    (circuitDHDAE hL hC₁ hC₂ hRG hRL hRR).IsRegular ∧
      (circuitDHDAE hL hC₁ hC₂ hRG hRL hRR).diffIndex = 1 := by
  let sys := circuitDHDAE hL hC₁ hC₂ hRG hRL hRR
  have hkerE : ∀ x : Fin 5 → ℝ, sys.E *ᵥ x = 0 → x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 := fun x hE ↦ by
    have h0 := congrFun hE 0; have h1 := congrFun hE 1; have h2 := congrFun hE 2
    simp [sys, circuitDHDAE_E, circuitE_def, Matrix.mulVec_diagonal] at h0 h1 h2
    exact ⟨h0.resolve_left hL.ne', h1.resolve_left hC₁.ne', h2.resolve_left hC₂.ne'⟩
  have hreg : sys.IsRegular := by
    rw [sys.isRegular_iff_ker_eq_bot]; intro x hE _ hR
    obtain ⟨hx0, hx1, hx2⟩ := hkerE x hE
    have h3 := congrFun hR 3; have h4 := congrFun hR 4
    simp [sys, circuitDHDAE_R, circuitR_def, Matrix.mulVec_diagonal] at h3 h4
    have hx3 := h3.resolve_left hRG.ne'; have hx4 := h4.resolve_left hRR.ne'
    ext i; fin_cases i <;> assumption
  refine ⟨hreg, (sys.diffIndex_eq_one_iff_ker_drift_disjoint_range hreg).mpr ⟨?_, ?_⟩⟩
  · intro hu
    have h0 : ![0, 0, 0, (1 : ℝ), 0] = 0 :=
      caseTwo_isUnit_iff_forall_mulVec_eq_zero.mp hu _ <| by
        ext i; fin_cases i <;> simp [sys, circuitDHDAE_E, circuitE_def, Matrix.mulVec_diagonal]
    exact one_ne_zero (congrFun h0 3)
  · intro x hE ⟨y, hy⟩
    obtain ⟨hx0, hx1, hx2⟩ := hkerE x hE
    have hy3 := congrFun hy 3; have hy4 := congrFun hy 4
    simp [sys, circuitDHDAE_E, circuitDHDAE_J, circuitDHDAE_R, circuitE_def, circuitJ_def,
      circuitR_def, Matrix.mulVec, dotProduct, Fin.sum_univ_five, hx1, hx2] at hy3 hy4
    have hx3 := hy3.resolve_left hRG.ne'; have hx4 := hy4.resolve_left hRR.ne'
    ext i; fin_cases i <;> assumption

/-- Both `E` and `R` in `circuitDHDAE` are singular (`¬ IsUnit E` and `¬ IsUnit R`). -/
theorem not_isUnit_E_and_R_circuitDHDAE :
    ¬ IsUnit (circuitDHDAE hL hC₁ hC₂ hRG hRL hRR).E ∧
      ¬ IsUnit (circuitDHDAE hL hC₁ hC₂ hRG hRL hRR).R :=
  ⟨fun hu ↦ one_ne_zero (congrFun (caseTwo_isUnit_iff_forall_mulVec_eq_zero.mp hu ![0, 0, 0, 1, 0]
      (by ext i; fin_cases i <;> simp [circuitDHDAE_E, circuitE_def, Matrix.mulVec_diagonal])) 3),
   fun hu ↦ one_ne_zero (congrFun (caseTwo_isUnit_iff_forall_mulVec_eq_zero.mp hu ![0, 1, 0, 0, 0]
      (by ext i; fin_cases i <;> simp [circuitDHDAE_R, circuitR_def, Matrix.mulVec_diagonal])) 1)⟩

/-- Despite singularity of `E` and `R`, `(circuitDHDAE ...).midpointHermPart τ` is positive
definite for every `τ > 0`. -/
theorem posDef_midpointHermPart_circuitDHDAE {τ : ℝ} (hτ : 0 < τ) :
    ((circuitDHDAE hL hC₁ hC₂ hRG hRL hRR).midpointHermPart τ).PosDef := by
  rw [DHDAESystem.midpointHermPart_def, circuitDHDAE_E, circuitDHDAE_R, circuitE_def,
    circuitR_def, RCLike.ofReal_real_eq_id, id_eq, ← Matrix.diagonal_smul, Matrix.diagonal_add]
  refine Matrix.PosDef.diagonal fun i ↦ ?_; fin_cases i <;> simp [smul_eq_mul] <;> nlinarith

end CircuitAPI

/-- Non-vacuity witness for `circuitDHDAE` with unit component values. -/
theorem exists_circuitDHDAE_witness :
    let sys :=
      circuitDHDAE zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one
    sys.IsRegular ∧ sys.diffIndex = 1 ∧ ¬ IsUnit sys.R ∧ (sys.midpointHermPart 1).PosDef :=
  let o := zero_lt_one
  let h := isRegular_and_diffIndex_circuitDHDAE o o o o o o
  ⟨h.1, h.2, (not_isUnit_E_and_R_circuitDHDAE o o o o o o).2,
    posDef_midpointHermPart_circuitDHDAE o o o o o o o⟩

end Example33Circuit

/-! ### 3. Example 3.4: Stabilized Stokes and Section 6.2 -/

section Example34StokesAndSec62

/-- **Section 6.2 saddle-point matrix** (`glms.tex`, lines 1005--1011):
`T = [[A, B], [-B^*, C]]` on `I_v ⊕ I_p`. -/
def stokesSaddleMatrix {I_v I_p 𝕜 : Type*} [Neg 𝕜] [Star 𝕜] (A : Matrix I_v I_v 𝕜)
    (B : Matrix I_v I_p 𝕜) (C : Matrix I_p I_p 𝕜) : Matrix (I_v ⊕ I_p) (I_v ⊕ I_p) 𝕜 :=
  Matrix.fromBlocks A B (-Bᴴ) C

/-- Definitional formula for `stokesSaddleMatrix`. -/
theorem stokesSaddleMatrix_def {I_v I_p 𝕜 : Type*} [Neg 𝕜] [Star 𝕜] (A : Matrix I_v I_v 𝕜)
    (B : Matrix I_v I_p 𝕜) (C : Matrix I_p I_p 𝕜) :
    stokesSaddleMatrix A B C = Matrix.fromBlocks A B (-Bᴴ) C := by rfl

/-- When `C` is Hermitian, `hermPart (stokesSaddleMatrix A B C) = diag(hermPart A, C)`. -/
theorem hermPart_stokesSaddleMatrix_of_isHermitian {I_v I_p 𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix I_v I_v 𝕜) (B : Matrix I_v I_p 𝕜) {C : Matrix I_p I_p 𝕜} (hC : C.IsHermitian) :
    hermPart (stokesSaddleMatrix A B C) = Matrix.fromBlocks (hermPart A) 0 0 C := by
  ext (i | i) (j | j) <;> try (simp [stokesSaddleMatrix_def, hermPart_apply]; done)
  simp only [stokesSaddleMatrix_def, hermPart_apply, Matrix.fromBlocks_apply₂₂]
  rw [show star (C j i) = C i j from congr_fun₂ hC.eq i j, ← two_mul, ← mul_assoc,
    inv_mul_cancel₀ two_ne_zero, one_mul]

/-- If `(hermPart A).PosDef` and `C.PosDef`, then `hermPart (stokesSaddleMatrix A B C)` is
positive definite (Section 6.2, `glms.tex`, line 1011). -/
theorem posDef_hermPart_stokesSaddleMatrix {I_v I_p 𝕜 : Type*} [Finite I_v] [Finite I_p]
    [RCLike 𝕜] {A : Matrix I_v I_v 𝕜} (hA : (hermPart A).PosDef) (B : Matrix I_v I_p 𝕜)
    {C : Matrix I_p I_p 𝕜} (hC : C.PosDef) :
    (hermPart (stokesSaddleMatrix A B C)).PosDef := by
  rw [hermPart_stokesSaddleMatrix_of_isHermitian A B hC.isHermitian]
  exact caseTwo_posDef_fromBlocks_diag hA hC

variable {I_v I_p 𝕜 : Type*} [Fintype I_v] [DecidableEq I_v] [Fintype I_p] [DecidableEq I_p]
  [RCLike 𝕜]

section StokesStabAPI
variable {M A_S A_H : Matrix I_v I_v 𝕜} {C : Matrix I_p I_p 𝕜} (hM : M.PosDef)
  (hAS : A_S = -A_Sᴴ) (hAH : (-A_H).PosSemidef) (hC : (-C).PosDef) (B : Matrix I_v I_p 𝕜)

/-- **Example 3.4** (equation (3.5), `glms.tex`, lines 375--389):
stabilized unsteady incompressible Stokes / linearized Navier--Stokes dHDAE on `I_v ⊕ I_p`. -/
def stokesStabDHDAE : DHDAESystem (I_v ⊕ I_p) 𝕜 where
  E := Matrix.fromBlocks M 0 0 0
  J := Matrix.fromBlocks A_S B (-Bᴴ) 0
  R := Matrix.fromBlocks (-A_H) 0 0 (-C)
  posSemidef_E := caseTwo_posSemidef_fromBlocks_diag hM.posSemidef Matrix.PosSemidef.zero
  conjTranspose_J := by
    rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_neg, conjTranspose_neg,
      conjTranspose_conjTranspose, conjTranspose_zero, neg_neg, neg_zero,
      show A_Sᴴ = -A_S by conv_lhs => rw [hAS]; simp]
  posSemidef_R := caseTwo_posSemidef_fromBlocks_diag hAH hC.posSemidef

/-- Flow matrix of `stokesStabDHDAE`. -/
theorem stokesStabDHDAE_E :
    (stokesStabDHDAE hM hAS hAH hC B).E = Matrix.fromBlocks M 0 0 0 := by rfl
/-- Structure matrix of `stokesStabDHDAE`. -/
theorem stokesStabDHDAE_J :
    (stokesStabDHDAE hM hAS hAH hC B).J = Matrix.fromBlocks A_S B (-Bᴴ) 0 := by rfl
/-- Dissipation matrix of `stokesStabDHDAE`. -/
theorem stokesStabDHDAE_R :
    (stokesStabDHDAE hM hAS hAH hC B).R = Matrix.fromBlocks (-A_H) 0 0 (-C) := by rfl

/-- `stokesStabDHDAE` is definitionally a `caseTwoDHDAE` with `J₂₂ = 0`, `R₂₂ = -C`, and
`IsUnit ((0 : Matrix I_p I_p 𝕜) - (-C))`. -/
theorem stokesStabDHDAE_eq_caseTwo :
    ∃ (hJ : (Matrix.fromBlocks A_S B (-Bᴴ) (0 : Matrix I_p I_p 𝕜))ᴴ =
        -Matrix.fromBlocks A_S B (-Bᴴ) 0)
      (hR : (Matrix.fromBlocks (-A_H) 0 0 (-C)).PosSemidef),
      IsUnit ((0 : Matrix I_p I_p 𝕜) - (-C)) ∧
      stokesStabDHDAE hM hAS hAH hC B = caseTwoDHDAE hM hJ hR :=
  ⟨(stokesStabDHDAE hM hAS hAH hC B).conjTranspose_J,
   (stokesStabDHDAE hM hAS hAH hC B).posSemidef_R,
   by rw [zero_sub, neg_neg]; simpa using hC.isUnit.neg, rfl⟩

/-- `stokesStabDHDAE` is regular. -/
theorem isRegular_stokesStabDHDAE : (stokesStabDHDAE hM hAS hAH hC B).IsRegular := by
  obtain ⟨hJ, hR, h₂₂, heq⟩ := stokesStabDHDAE_eq_caseTwo hM hAS hAH hC B
  rw [heq]; exact isRegular_caseTwoDHDAE hM hJ hR h₂₂

/-- Differentiation index of `stokesStabDHDAE` (`1` whenever `Nonempty I_p`, `0` otherwise). -/
theorem diffIndex_stokesStabDHDAE :
    (stokesStabDHDAE hM hAS hAH hC B).diffIndex = if 0 < Fintype.card I_p then 1 else 0 := by
  obtain ⟨hJ, hR, h₂₂, heq⟩ := stokesStabDHDAE_eq_caseTwo hM hAS hAH hC B
  rw [heq]; exact diffIndex_caseTwoDHDAE hM hJ hR h₂₂

/-- For `[Nonempty I_p]`, `stokesStabDHDAE` has differentiation index `1`. -/
theorem diffIndex_stokesStabDHDAE_of_nonempty [Nonempty I_p] :
    (stokesStabDHDAE hM hAS hAH hC B).diffIndex = 1 := by
  rw [diffIndex_stokesStabDHDAE]
  exact ite_eq_left_iff.mpr fun h ↦ absurd Fintype.card_pos h

/-- For every `τ > 0`, the midpoint Hermitian part of `stokesStabDHDAE` is positive definite. -/
theorem posDef_midpointHermPart_stokesStabDHDAE {τ : ℝ} (hτ : 0 < τ) :
    ((stokesStabDHDAE hM hAS hAH hC B).midpointHermPart τ).PosDef := by
  obtain ⟨hJ, hR, -, heq⟩ := stokesStabDHDAE_eq_caseTwo hM hAS hAH hC B
  rw [heq]; exact posDef_midpointHermPart_of_posDef_R₂₂ hM hJ hR hC hτ

/-- Exact link between `stokesStabDHDAE.midpointMatrix τ` and `stokesSaddleMatrix`: for `τ > 0`,
the midpoint matrix has positive definite Hermitian
blocks. -/
theorem stokesStabDHDAE_midpointMatrix_eq_stokesSaddleMatrix {τ : ℝ} (hτ : 0 < τ) :
    let h := ((τ / 2 : ℝ) : 𝕜)
    let A_blk := M + h • (-A_H - A_S)
    let B_blk := -(h • B)
    let C_blk := h • (-C)
    (stokesStabDHDAE hM hAS hAH hC B).midpointMatrix τ =
        stokesSaddleMatrix A_blk B_blk C_blk ∧
      (hermPart A_blk).PosDef ∧ C_blk.PosDef := by
  intro h A_blk B_blk C_blk; refine ⟨?_, ?_, ?_⟩
  · rw [DHDAESystem.midpointMatrix_def, stokesStabDHDAE_E, stokesStabDHDAE_R, stokesStabDHDAE_J,
      stokesSaddleMatrix_def]; ext (i | i) (j | j) <;> simp [A_blk, B_blk, C_blk, h, sub_eq_add_neg]
  · have hA_herm : hermPart A_blk = M + h • (-A_H) := by
      have hskew : -(h • A_S) = -(-(h • A_S))ᴴ := by
        have hAS' : A_Sᴴ = -A_S := by conv_lhs => rw [hAS]; simp
        dsimp only [h]; rw [conjTranspose_neg, conjTranspose_smul, RCLike.star_def,
          RCLike.conj_ofReal, hAS', smul_neg, neg_neg]
      rw [show A_blk = (M + h • (-A_H)) + (-(h • A_S)) by
        simp only [A_blk, sub_eq_add_neg, smul_add, smul_neg, add_assoc]]
      exact hermPart_add_of_isHermitian_of_skew (hM.isHermitian.add (IsSelfAdjoint.smul
        (by rw [IsSelfAdjoint, RCLike.star_def, RCLike.conj_ofReal]) hAH.isHermitian)) hskew
    rw [hA_herm, ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    exact hM.add_posSemidef (hAH.smul (by positivity))
  · dsimp only [C_blk, h]; rw [← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    exact hC.smul (by positivity)

end StokesStabAPI

/-- Pure stabilized Stokes specialization `A_S = 0` (`glms.tex`, line 387). -/
theorem stokesStabDHDAE_pureStokes {M A_H : Matrix I_v I_v 𝕜} {C : Matrix I_p I_p 𝕜}
    (hM : M.PosDef) (hAH : (-A_H).PosSemidef) (hC : (-C).PosDef) (B : Matrix I_v I_p 𝕜) :
    let hAS : (0 : Matrix I_v I_v 𝕜) = -(0 : Matrix I_v I_v 𝕜)ᴴ := by simp
    let sys := stokesStabDHDAE hM hAS hAH hC B
    sys.IsRegular ∧ (Nonempty I_p → sys.diffIndex = 1) ∧
      ∀ τ : ℝ, 0 < τ → (sys.midpointHermPart τ).PosDef :=
  ⟨isRegular_stokesStabDHDAE hM (by simp) hAH hC B,
   fun _ ↦ diffIndex_stokesStabDHDAE_of_nonempty hM (by simp) hAH hC B,
   fun _ hτ ↦ posDef_midpointHermPart_stokesStabDHDAE hM (by simp) hAH hC B hτ⟩

/-- **Literal sign check at Example 3.4, line 387** (`glms.tex`, lines 375--389):
`J₂₂ = 0` and `R₂₂ = -C` yield `J₂₂ - R₂₂ = 0 - (-C) = C` (`IsUnit C`), and whenever
`Nonempty I_p`, `0 - (-C) ≠ -C` (`C ≠ -C` and `¬ C.PosSemidef`). -/
theorem stokesStab_J₂₂_sub_R₂₂_eq_and_ne {C : Matrix I_p I_p 𝕜} (hC : (-C).PosDef) :
    (0 : Matrix I_p I_p 𝕜) - (-C) = C ∧ IsUnit C ∧
      (Nonempty I_p → (0 : Matrix I_p I_p 𝕜) - (-C) ≠ -C ∧ ¬ C.PosSemidef) := by
  refine ⟨by rw [zero_sub, neg_neg], by simpa using hC.isUnit.neg, fun ⟨i⟩ ↦ ?_⟩
  obtain ⟨hr_pos, -⟩ := RCLike.pos_iff.mp (hC.diag_pos (i := i))
  simp only [Matrix.neg_apply, map_neg] at hr_pos
  refine ⟨by rw [zero_sub, neg_neg]; intro h; have hci := congr_arg RCLike.re (congr_fun₂ h i i)
             simp only [Matrix.neg_apply, map_neg] at hci; linarith,
          fun hpsd ↦ by obtain ⟨hr_nn, -⟩ := RCLike.nonneg_iff.mp (hpsd.diag_nonneg (i := i))
                        linarith⟩

/-- `stokesSaddleMatrix A B C` is nonsingular whenever `(hermPart A).PosDef` and `C.PosDef`. -/
theorem isUnit_stokesSaddleMatrix {A : Matrix I_v I_v 𝕜} (hA : (hermPart A).PosDef)
    (B : Matrix I_v I_p 𝕜) {C : Matrix I_p I_p 𝕜} (hC : C.PosDef) :
    IsUnit (stokesSaddleMatrix A B C) :=
  isUnit_of_posDef_hermPart (posDef_hermPart_stokesSaddleMatrix hA B hC)

/-- Over `ℂ`, every eigenvalue of `stokesSaddleMatrix A B C` has positive real part when
`(hermPart A).PosDef` and `C.PosDef`. -/
theorem re_pos_of_mem_spectrum_stokesSaddleMatrix {A : Matrix I_v I_v ℂ}
    (hA : (hermPart A).PosDef) (B : Matrix I_v I_p ℂ) {C : Matrix I_p I_p ℂ} (hC : C.PosDef)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (stokesSaddleMatrix A B C)) : 0 < μ.re := by
  rw [← hermPart_add_skewPart (stokesSaddleMatrix A B C)] at hμ
  exact re_pos_of_mem_spectrum_of_posDef (posDef_hermPart_stokesSaddleMatrix hA B hC)
    (skewPart_eq_neg_conjTranspose _) hμ

/-- Non-vacuity witness for Example 3.4 and Section 6.2 on `Fin 2 ⊕ Fin 1`. -/
theorem exists_stokesStabDHDAE_witness :
    ∃ (M A_S A_H : Matrix (Fin 2) (Fin 2) ℝ) (C : Matrix (Fin 1) (Fin 1) ℝ)
      (B : Matrix (Fin 2) (Fin 1) ℝ) (hM : M.PosDef) (hAS : A_S = -A_Sᴴ)
      (hAH : (-A_H).PosSemidef) (hC : (-C).PosDef),
      Function.Injective B.mulVec ∧ (stokesStabDHDAE hM hAS hAH hC B).IsRegular ∧
      (stokesStabDHDAE hM hAS hAH hC B).diffIndex = 1 ∧
      ((stokesStabDHDAE hM hAS hAH hC B).midpointHermPart 1).PosDef ∧
      (0 : Matrix (Fin 1) (Fin 1) ℝ) - (-C) = C ∧
      (0 : Matrix (Fin 1) (Fin 1) ℝ) - (-C) ≠ -C := by
  let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  have hAS : (0 : Matrix (Fin 2) (Fin 2) ℝ) = -(0 : Matrix (Fin 2) (Fin 2) ℝ)ᴴ := by simp
  have hAH : (-(-1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := by simpa using Matrix.PosSemidef.one
  have hC : (-(-1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef := by simpa using Matrix.PosDef.one
  have hB : Function.Injective B.mulVec := fun x y hxy ↦ by
    ext i; fin_cases i; simpa [B, Matrix.mulVec, dotProduct] using congrFun hxy 0
  obtain ⟨heq, -, hne⟩ := stokesStab_J₂₂_sub_R₂₂_eq_and_ne hC
  let o := Matrix.PosDef.one (R := ℝ) (n := Fin 2)
  exact ⟨1, 0, -1, -1, B, o, hAS, hAH, hC, hB, isRegular_stokesStabDHDAE o hAS hAH hC B,
    diffIndex_stokesStabDHDAE_of_nonempty o hAS hAH hC B,
    posDef_midpointHermPart_stokesStabDHDAE o hAS hAH hC B zero_lt_one, heq, (hne inferInstance).1⟩

end Example34StokesAndSec62

end CaseTwo

end Papers.arxiv_2111_05616
