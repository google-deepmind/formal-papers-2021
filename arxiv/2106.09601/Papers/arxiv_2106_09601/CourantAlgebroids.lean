module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Boffo, P. Schupp, "A gravitational
   action with stringy $Q$ and $R$ fluxes via deformed differential graded Poisson algebras",
   arXiv:2106.09601 (v1), https://arxiv.org/abs/2106.09601, DOI:
   https://doi.org/10.1007/JHEP12(2021)143. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.CourantAlgebroid.Dorfman
public import Papers.arxiv_2106_09601.CoordinateFluxes
public import Papers.arxiv_2106_09601.Defs

import TauCeti.Geometry.Manifold.VectorField.Derivation

/-!
# Courant Algebroids and Deformed Dorfman Brackets

This module formalizes Section 3 of `arXiv:2106.09601v1` (E. Boffo and P. Schupp), proved under
standard Lean axioms:

1. **Exact Courant algebroids and abelian 1-gerbe `B`-field gauge patching**:
   polarized consequences of `PreCourantAlgebroid`, the anchor-homomorphism identity forced by the
   Courant algebroid axioms, the short exact sequence `0 → Ω¹(M) → Γ(TM ⊕ T*M) → 𝔛(M) → 0`,
   the canonical `H`-twisted exact Courant algebroid `exactCourantAlgebroid`, and 1-gerbe `B`-field
   transition covariance (`gerbeFlux_eq_of_patch`, `gerbeTransition_twistedDorfmanBracket`) and
   2-gauge invariance (`gerbePatch_twoGauge_invariant`).
2. **Deformed Courant algebroids via frame equivalences `ℰ` and six-term Dorfman expansion**:
   isomorphism pullback `CourantAlgebroid.pullback`, the coordinate frame-connection formula for
   the deformed Dorfman bracket, and the global six-term expansion of `⟨[U, V]'_D, W⟩'` together
   with its undeformed reduction and coordinate Leibniz decomposition.

## Source correspondence

- `gradedPA_non-geom-fluxes2.tex` (`arXiv:2106.09601v1`):
  Section 3.1 (Definition 3.1, Eq. (3.1), lines 360–395), and Section 3.2 (Eqs. (3.2)–(3.3),
  lines 396–422).

## Formalization Notes

- Equation (3.3) (line 409) prints `+ ρ(V)^i ρ(W).(σ - (g - B)(X))_i` for the
  sixth term, omitting `+ (σ - (g - B)(X))_i ρ(W)(ρ(V)^i)` from `+ ρ(W)⟨σ - (g - B)(X), ρ(V)⟩`;
  see `dorfmanBracket_courantPairing_six_term` and `sixthTerm_coord_leibniz`.
-/

public section
noncomputable section

namespace Papers.arxiv_2106_09601

open Bundle Manifold Matrix TauCeti VectorField
open scoped ContDiff Manifold Matrix Topology

/-! ### 1. Exact Courant algebroids, short exact sequence, and 1-gerbe `B`-shifts (§3.1) -/

section ExactCourantAndGerbe
variable {E H M Γ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [AddCommGroup Γ] [Module ℝ Γ] [Module C^∞⟮I, M; ℝ⟯ Γ] [IsScalarTower ℝ C^∞⟮I, M; ℝ⟯ Γ]

/-- Polarized adjoint-invariance identity `ρ(U)⟨W₁, W₂⟩ = ⟨[U, W₁], W₂⟩ + ⟨W₁, [U, W₂]⟩`. -/
theorem PreCourantAlgebroid.pairing_adjoint (pca : PreCourantAlgebroid I M Γ) (U W₁ W₂ : Γ) :
    anchorDeriv pca.anchor U (pca.pairing W₁ W₂) =
      pca.pairing (pca.bracket U W₁) W₂ + pca.pairing W₁ (pca.bracket U W₂) := by
  ext x
  have h1 := congrArg (· x) (pca.pairing_adjoint_self U W₁)
  have h2 := congrArg (· x) (pca.pairing_adjoint_self U W₂)
  have h12 := congrArg (· x) (pca.pairing_adjoint_self U (W₁ + W₂))
  have hpair : pca.pairing (W₁ + W₂) (W₁ + W₂) =
      pca.pairing W₁ W₁ + pca.pairing W₂ W₂ + (pca.pairing W₁ W₂ + pca.pairing W₁ W₂) := by
    simp only [map_add, LinearMap.add_apply, pca.pairing_symm W₂ W₁]; abel
  rw [hpair, map_add, map_add] at h12
  simp only [map_add, LinearMap.add_apply, ContMDiffMap.coe_add, ContMDiffMap.coe_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, pca.pairing_symm (pca.bracket U W₂) W₁] at h1 h2 h12 ⊢
  linarith

/-- Polarized symmetric-bracket identity `ρ(U)⟨W₁, W₂⟩ = ⟨[W₁, W₂] + [W₂, W₁], U⟩`. -/
theorem PreCourantAlgebroid.pairing_add_swap (pca : PreCourantAlgebroid I M Γ) (U W₁ W₂ : Γ) :
    anchorDeriv pca.anchor U (pca.pairing W₁ W₂) =
      pca.pairing (pca.bracket W₁ W₂ + pca.bracket W₂ W₁) U := by
  ext x
  have h1 := congrArg (· x) (pca.pairing_bracket_self U W₁)
  have h2 := congrArg (· x) (pca.pairing_bracket_self U W₂)
  have h12 := congrArg (· x) (pca.pairing_bracket_self U (W₁ + W₂))
  have hpair : pca.pairing (W₁ + W₂) (W₁ + W₂) =
      pca.pairing W₁ W₁ + pca.pairing W₂ W₂ + (pca.pairing W₁ W₂ + pca.pairing W₁ W₂) := by
    simp only [map_add, LinearMap.add_apply, pca.pairing_symm W₂ W₁]; abel
  rw [hpair, map_add, map_add] at h12
  simp only [map_add, LinearMap.add_apply, ContMDiffMap.coe_add, ContMDiffMap.coe_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h12 ⊢
  linarith

/-- Paired left-Leibniz identity
`⟨[f • U, V], W⟩ = -(ρ(V) f) * ⟨U, W⟩ + f * ⟨[U, V], W⟩ + (ρ(W) f) * ⟨U, V⟩`. -/
theorem PreCourantAlgebroid.pairing_smul_left (pca : PreCourantAlgebroid I M Γ)
    (f : C^∞⟮I, M; ℝ⟯) (U V W : Γ) :
    pca.pairing (pca.bracket (f • U) V) W =
      -(anchorDeriv pca.anchor V f) * pca.pairing U W + f * pca.pairing (pca.bracket U V) W +
        (anchorDeriv pca.anchor W f) * pca.pairing U V := by
  have hsum := pca.pairing_add_swap W (f • U) V
  have hpf : pca.pairing (f • U) V = f * pca.pairing U V := by
    rw [pca.pairing.map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hbrV : pca.pairing (pca.bracket V (f • U)) W =
      anchorDeriv pca.anchor V f * pca.pairing U W + f * pca.pairing (pca.bracket V U) W := by
    rw [pca.leibniz_right, pca.pairing.map_add, LinearMap.add_apply, pca.pairing.map_smul,
      pca.pairing.map_smul, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
  rw [hpf, Derivation.leibniz, smul_eq_mul, smul_eq_mul, pca.pairing_add_swap W U V,
    pca.pairing.map_add, pca.pairing.map_add, LinearMap.add_apply, LinearMap.add_apply, hbrV]
    at hsum
  ext x
  have hx := congrArg (· x) hsum
  simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_mul, ContMDiffMap.coe_neg,
    Pi.add_apply, Pi.mul_apply, Pi.neg_apply] at hx ⊢
  linarith

/-- Left Loday–Jacobi and right Leibniz force
`(ρ(U)(ρ(V) f) - ρ(V)(ρ(U) f) - ρ([U, V]) f) • W = 0` for all `U, V, W` and smooth `f`. -/
theorem CourantAlgebroid.anchorDeriv_bracket_smul_eq_zero (ca : CourantAlgebroid I M Γ)
    (U V W : Γ) (f : C^∞⟮I, M; ℝ⟯) :
    (anchorDeriv ca.anchor U (anchorDeriv ca.anchor V f) -
      anchorDeriv ca.anchor V (anchorDeriv ca.anchor U f) -
      anchorDeriv ca.anchor (ca.bracket U V) f) • W = 0 := by
  have h := ca.left_leibniz U V (f • W)
  rw [ca.leibniz_right V W f, ca.leibniz_right U W f, ca.leibniz_right (ca.bracket U V) W f,
    map_add, map_add, ca.leibniz_right U W (anchorDeriv ca.anchor V f),
    ca.leibniz_right U (ca.bracket V W) f, ca.leibniz_right V W (anchorDeriv ca.anchor U f),
    ca.leibniz_right V (ca.bracket U W) f, ca.left_leibniz U V W, smul_add] at h
  rw [sub_smul, sub_smul, ← sub_eq_zero.mpr h]; abel

/-- When `C^∞(M)` acts faithfully on `Γ`, the anchor of any `CourantAlgebroid` intertwines the
Courant bracket with the commutator of derivations. -/
theorem CourantAlgebroid.anchorDeriv_bracket_of_faithful (ca : CourantAlgebroid I M Γ)
    (hfaith : ∀ g : C^∞⟮I, M; ℝ⟯, (∀ W : Γ, g • W = 0) → g = 0) (U V : Γ) :
    anchorDeriv ca.anchor (ca.bracket U V) =
      ⁅anchorDeriv ca.anchor U, anchorDeriv ca.anchor V⁆ := by
  ext f x
  have hx := congrArg (· x) <| hfaith _ (fun W ↦ ca.anchorDeriv_bracket_smul_eq_zero U V W f)
  simp only [Derivation.commutator_apply, ContMDiffMap.coe_sub, ContMDiffMap.coe_zero,
    Pi.sub_apply, Pi.zero_apply] at hx ⊢
  linarith

/-- Cotangent bundle inclusion `j : Ω¹(M) →ₗ[C^∞(M)] Γ(TM ⊕ T*M)` sending `σ` to `(0, σ)`. -/
def cotangentInclusion : SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] GeneralizedTangentSection I M :=
  LinearMap.inr C^∞⟮I, M; ℝ⟯ _ _

/-- Applying `cotangentInclusion` to a 1-form `σ` returns `(0, σ)`. -/
@[simp]
theorem cotangentInclusion_apply (σ : SmoothForm I M ℝ 1) :
    cotangentInclusion σ = (0, σ) := by rfl

/-- Injectivity of `cotangentInclusion` at the left end of the exact Courant sequence. -/
theorem cotangentInclusion_injective :
    Function.Injective (cotangentInclusion (I := I) (M := M)) := Prod.mk_right_injective 0

/-- Surjectivity of `courantAnchor` at the right end of the exact Courant sequence. -/
theorem courantAnchor_surjective :
    Function.Surjective (courantAnchor (I := I) (M := M)) :=
  fun X ↦ ⟨(X, 0), courantAnchor_apply (X, 0)⟩

/-- Vanishing composition `ρ ∘ j = 0` along the exact Courant sequence. -/
theorem courantAnchor_comp_cotangentInclusion :
    (courantAnchor (I := I) (M := M)).comp cotangentInclusion = 0 := by ext σ x; simp

/-- Exactness `range j = ker ρ` of `0 → Ω¹(M) → Γ(TM ⊕ T*M) → 𝔛(M) → 0`. -/
theorem range_cotangentInclusion_eq_ker_courantAnchor :
    LinearMap.range (cotangentInclusion (I := I) (M := M)) =
      LinearMap.ker (courantAnchor (I := I) (M := M)) := by
  ext ⟨X, σ⟩
  simp only [LinearMap.mem_range, LinearMap.mem_ker, cotangentInclusion_apply,
    courantAnchor_apply, Prod.mk.injEq]
  exact ⟨by rintro ⟨τ, hX, rfl⟩; exact hX.symm, fun hX ↦ ⟨σ, hX.symm, rfl⟩⟩

/-- Abelian 1-gerbe curvature invariance: if `B₁ = B₂ - d lam₁₂`, then `dB₁ = dB₂`. -/
theorem gerbeFlux_eq_of_patch {B₁ B₂ : SmoothForm I M ℝ 2} (lam₁₂ : SmoothForm I M ℝ 1)
    (hB : B₁ = B₂ - mextDerivₗ I 1 lam₁₂) : mextDerivₗ I 2 B₁ = mextDerivₗ I 2 B₂ := by
  have hd2 : mextDerivₗ I 2 (mextDerivₗ I 1 lam₁₂) = 0 :=
    LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I 1) lam₁₂
  rw [hB, map_sub, hd2, sub_zero]

/-- Abelian 1-gerbe 2-gauge invariance under `lam₁₂ ↦ lam₁₂ + df` for `f ∈ C^∞(M)`. -/
theorem gerbePatch_twoGauge_invariant (B₂ : SmoothForm I M ℝ 2) (lam₁₂ : SmoothForm I M ℝ 1)
    (f : C^∞⟮I, M; ℝ⟯) :
    B₂ - mextDerivₗ I 1 (lam₁₂ + mextDerivₗ I 0 (SmoothForm.ofFunction f)) =
      B₂ - mextDerivₗ I 1 lam₁₂ := by
  have hd2 : mextDerivₗ I 1 (mextDerivₗ I 0 (SmoothForm.ofFunction f)) = 0 :=
    LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I 0) (SmoothForm.ofFunction f)
  rw [map_add, hd2, add_zero]

section FiniteDimExactCourant
variable [FiniteDimensional ℝ E]

/-- Canonical `H`-twisted `PreCourantAlgebroid` on `GeneralizedTangentSection I M`. -/
def exactPreCourantAlgebroid (H_flux : SmoothForm I M ℝ 3) :
    PreCourantAlgebroid I M (GeneralizedTangentSection I M) where
  anchor := courantAnchor
  pairing := courantPairing
  bracket := twistedDorfmanBracket H_flux
  pairing_symm := courantPairing_symm
  leibniz_right U W f := by rw [twistedDorfmanBracket_smul_right, anchorDeriv_apply, add_comm]
  pairing_adjoint_self U W := by
    ext x
    have h := congrArg (· x) (vectorFieldDerivation_courantPairing H_flux U W W)
    rw [ContMDiffMap.coe_add, Pi.add_apply,
      courantPairing_symm W (twistedDorfmanBracket H_flux U W)] at h
    rw [anchorDeriv_apply, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, h]; ring
  pairing_bracket_self U W := by
    rw [twistedDorfmanBracket_self, LinearMap.map_smul_of_tower, LinearMap.smul_apply,
      courantPairing_courantDiffLift_left, anchorDeriv_apply]

/-- Anchor field of `exactPreCourantAlgebroid`. -/
@[simp]
theorem exactPreCourantAlgebroid_anchor (H_flux : SmoothForm I M ℝ 3) :
    (exactPreCourantAlgebroid H_flux).anchor = courantAnchor := by rfl

/-- Pairing field of `exactPreCourantAlgebroid`. -/
@[simp]
theorem exactPreCourantAlgebroid_pairing (H_flux : SmoothForm I M ℝ 3) :
    (exactPreCourantAlgebroid H_flux).pairing = courantPairing := by rfl

/-- Bracket field of `exactPreCourantAlgebroid`. -/
@[simp]
theorem exactPreCourantAlgebroid_bracket (H_flux : SmoothForm I M ℝ 3) :
    (exactPreCourantAlgebroid H_flux).bracket = twistedDorfmanBracket H_flux := by rfl

/-- Canonical `H`-twisted exact `CourantAlgebroid` on `GeneralizedTangentSection I M` for closed
`H_flux`. -/
def exactCourantAlgebroid {H_flux : SmoothForm I M ℝ 3} (hH : H_flux.IsClosed) :
    CourantAlgebroid I M (GeneralizedTangentSection I M) where
  toPreCourantAlgebroid := exactPreCourantAlgebroid H_flux
  left_leibniz := twistedDorfmanBracket_leibniz_of_isClosed hH

/-- Underlying `PreCourantAlgebroid` of `exactCourantAlgebroid`. -/
@[simp]
theorem exactCourantAlgebroid_toPreCourantAlgebroid {H_flux : SmoothForm I M ℝ 3}
    (hH : H_flux.IsClosed) :
    (exactCourantAlgebroid hH).toPreCourantAlgebroid = exactPreCourantAlgebroid H_flux := by rfl

/-- On a Hausdorff manifold, `exactPreCourantAlgebroid H_flux` obeys the left Loday–Jacobi
identity if and only if `H_flux` is closed. -/
theorem exactPreCourantAlgebroid_left_leibniz_iff_isClosed [T2Space M]
    (H_flux : SmoothForm I M ℝ 3) :
    (∀ e₁ e₂ e₃ : GeneralizedTangentSection I M,
      (exactPreCourantAlgebroid H_flux).bracket e₁
        ((exactPreCourantAlgebroid H_flux).bracket e₂ e₃) =
        (exactPreCourantAlgebroid H_flux).bracket
          ((exactPreCourantAlgebroid H_flux).bracket e₁ e₂) e₃ +
          (exactPreCourantAlgebroid H_flux).bracket e₂
            ((exactPreCourantAlgebroid H_flux).bracket e₁ e₃)) ↔
      H_flux.IsClosed := twistedDorfmanBracket_leibniz_iff_isClosed H_flux

/-- Abelian 1-gerbe `B`-field transition covariance: when `B₁ = B₂ - d lam₁₂`,
`bFieldGaugeEquiv (-d lam₁₂)` intertwines `twistedDorfmanBracket (dB₂)` and
`twistedDorfmanBracket (dB₁)`. -/
theorem gerbeTransition_twistedDorfmanBracket {B₁ B₂ : SmoothForm I M ℝ 2}
    (lam₁₂ : SmoothForm I M ℝ 1) (hB : B₁ = B₂ - mextDerivₗ I 1 lam₁₂)
    (e₁ e₂ : GeneralizedTangentSection I M) :
    twistedDorfmanBracket (mextDerivₗ I 2 B₁) (bFieldGaugeEquiv (-mextDerivₗ I 1 lam₁₂) e₁)
      (bFieldGaugeEquiv (-mextDerivₗ I 1 lam₁₂) e₂) =
      bFieldGaugeEquiv (-mextDerivₗ I 1 lam₁₂)
        (twistedDorfmanBracket (mextDerivₗ I 2 B₂) e₁ e₂) := by
  have hd2 : mextDerivₗ I 2 (mextDerivₗ I 1 lam₁₂) = 0 :=
    LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I 1) lam₁₂
  rw [bFieldGaugeEquiv_apply, bFieldGaugeEquiv_apply, bFieldGaugeEquiv_apply,
    twistedDorfmanBracket_bFieldGauge, map_neg, hd2, neg_zero, add_zero,
    gerbeFlux_eq_of_patch lam₁₂ hB]

end FiniteDimExactCourant
end ExactCourantAndGerbe

/-! ### 2. Deformed Courant algebroid via `ℰ`, connection form (3.2), and six-term form (3.3) -/

section DeformedCourantAlgebroid
section GlobalPullback
variable {E H M Γ Γ' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [AddCommGroup Γ] [Module ℝ Γ] [Module C^∞⟮I, M; ℝ⟯ Γ] [IsScalarTower ℝ C^∞⟮I, M; ℝ⟯ Γ]
  [AddCommGroup Γ'] [Module ℝ Γ'] [Module C^∞⟮I, M; ℝ⟯ Γ'] [IsScalarTower ℝ C^∞⟮I, M; ℝ⟯ Γ']

/-- Pullback of a `PreCourantAlgebroid` along a `C^∞(M)`-linear frame equivalence `ℰ : Γ' ≃ Γ`. -/
def PreCourantAlgebroid.pullback (pca : PreCourantAlgebroid I M Γ)
    (ℰ : Γ' ≃ₗ[C^∞⟮I, M; ℝ⟯] Γ) : PreCourantAlgebroid I M Γ' where
  anchor := pca.anchor.comp ℰ.toLinearMap
  pairing := (pca.pairing.comp ℰ.toLinearMap).compl₂ ℰ.toLinearMap
  bracket := LinearMap.mk₂ ℝ (fun U V ↦ ℰ.symm (pca.bracket (ℰ U) (ℰ V)))
    (fun _ _ _ ↦ by simp)
    (fun c U V ↦ by
      rw [← algebraMap_smul C^∞⟮I, M; ℝ⟯ c U, ℰ.map_smul, algebraMap_smul, LinearMap.map_smul,
        LinearMap.smul_apply, ← algebraMap_smul C^∞⟮I, M; ℝ⟯ c, ℰ.symm.map_smul, algebraMap_smul])
    (fun _ _ _ ↦ by simp)
    (fun c U V ↦ by
      rw [← algebraMap_smul C^∞⟮I, M; ℝ⟯ c V, ℰ.map_smul, algebraMap_smul, map_smul,
        ← algebraMap_smul C^∞⟮I, M; ℝ⟯ c, ℰ.symm.map_smul, algebraMap_smul])
  pairing_symm U W := pca.pairing_symm (ℰ U) (ℰ W)
  leibniz_right U W f := by
    change ℰ.symm (pca.bracket (ℰ U) (ℰ (f • W))) =
      anchorDeriv (pca.anchor.comp ℰ.toLinearMap) U f • W + f • ℰ.symm (pca.bracket (ℰ U) (ℰ W))
    rw [ℰ.map_smul, pca.leibniz_right, map_add, ℰ.symm.map_smul, ℰ.symm.map_smul,
      ℰ.symm_apply_apply, anchorDeriv_apply, anchorDeriv_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe]
  pairing_adjoint_self U W := by
    change (2⁻¹ : ℝ) • anchorDeriv (pca.anchor.comp ℰ.toLinearMap) U (pca.pairing (ℰ W) (ℰ W)) =
      pca.pairing (ℰ (ℰ.symm (pca.bracket (ℰ U) (ℰ W)))) (ℰ W)
    rw [ℰ.apply_symm_apply, anchorDeriv_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      ← anchorDeriv_apply, pca.pairing_adjoint_self]
  pairing_bracket_self U W := by
    change (2⁻¹ : ℝ) • anchorDeriv (pca.anchor.comp ℰ.toLinearMap) U (pca.pairing (ℰ W) (ℰ W)) =
      pca.pairing (ℰ (ℰ.symm (pca.bracket (ℰ W) (ℰ W)))) (ℰ U)
    rw [ℰ.apply_symm_apply, anchorDeriv_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      ← anchorDeriv_apply, pca.pairing_bracket_self]

/-- Anchor evaluation for `PreCourantAlgebroid.pullback`. -/
@[simp]
theorem PreCourantAlgebroid.pullback_anchor (pca : PreCourantAlgebroid I M Γ)
    (ℰ : Γ' ≃ₗ[C^∞⟮I, M; ℝ⟯] Γ) (U : Γ') : (pca.pullback ℰ).anchor U = pca.anchor (ℰ U) := by rfl

/-- Pairing evaluation for `PreCourantAlgebroid.pullback`. -/
@[simp]
theorem PreCourantAlgebroid.pullback_pairing (pca : PreCourantAlgebroid I M Γ)
    (ℰ : Γ' ≃ₗ[C^∞⟮I, M; ℝ⟯] Γ) (U V : Γ') :
    (pca.pullback ℰ).pairing U V = pca.pairing (ℰ U) (ℰ V) := by rfl

/-- Bracket evaluation for `PreCourantAlgebroid.pullback`. -/
@[simp]
theorem PreCourantAlgebroid.pullback_bracket (pca : PreCourantAlgebroid I M Γ)
    (ℰ : Γ' ≃ₗ[C^∞⟮I, M; ℝ⟯] Γ) (U V : Γ') :
    (pca.pullback ℰ).bracket U V = ℰ.symm (pca.bracket (ℰ U) (ℰ V)) := by rfl

/-- Pullback of a `CourantAlgebroid` along a `C^∞(M)`-linear frame equivalence `ℰ : Γ' ≃ Γ`. -/
def CourantAlgebroid.pullback (ca : CourantAlgebroid I M Γ)
    (ℰ : Γ' ≃ₗ[C^∞⟮I, M; ℝ⟯] Γ) : CourantAlgebroid I M Γ' where
  toPreCourantAlgebroid := ca.toPreCourantAlgebroid.pullback ℰ
  left_leibniz U W₁ W₂ := by
    simp only [PreCourantAlgebroid.pullback_bracket]
    rw [ℰ.apply_symm_apply, ℰ.apply_symm_apply, ℰ.apply_symm_apply, ca.left_leibniz, map_add]

/-- Underlying `PreCourantAlgebroid` of `CourantAlgebroid.pullback`. -/
@[simp]
theorem CourantAlgebroid.pullback_toPreCourantAlgebroid (ca : CourantAlgebroid I M Γ)
    (ℰ : Γ' ≃ₗ[C^∞⟮I, M; ℝ⟯] Γ) :
    (ca.pullback ℰ).toPreCourantAlgebroid = ca.toPreCourantAlgebroid.pullback ℰ := by rfl

end GlobalPullback

section CoordinateFrameDorfman

private lemma coordDeriv_sum {d : ℕ} {ι : Type*} (s : Finset ι) (m : Fin d)
    {f : ι → EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    coordDeriv m (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, coordDeriv m (f i) x := by
  have hfn : (fun y ↦ ∑ i ∈ s, f i y) = ∑ i ∈ s, f i :=
    funext fun y ↦ (Finset.sum_apply y s f).symm
  have hfd : HasFDerivAt (∑ i ∈ s, f i) (∑ i ∈ s, fderiv ℝ (f i) x) x :=
    HasFDerivAt.sum fun i hi ↦ (hf i hi).hasFDerivAt
  rw [coordDeriv_def, hfn, hfd.fderiv, sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ (coordDeriv_def m (f i) x).symm

/-- Pointwise canonical `O(d, d)` split pairing `⟨e₁, e₂⟩_η` on Euclidean coordinate sections. -/
def coordSplitPairing {d : ℕ} (e₁ e₂ : EuclideanSpace ℝ (Fin d) → (Fin d ⊕ Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := e₁ x ⬝ᵥ (splitPairingMatrix d *ᵥ e₂ x)

/-- Unfolding formula for `coordSplitPairing`. -/
theorem coordSplitPairing_def {d : ℕ} (e₁ e₂ : EuclideanSpace ℝ (Fin d) → (Fin d ⊕ Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    coordSplitPairing e₁ e₂ x = e₁ x ⬝ᵥ (splitPairingMatrix d *ᵥ e₂ x) := by rfl

private lemma coordSplitPairing_sum_eq {d : ℕ} (u v : (Fin d ⊕ Fin d) → ℝ) :
    u ⬝ᵥ (splitPairingMatrix d *ᵥ v) =
      ∑ i : Fin d, (u (Sum.inl i) * v (Sum.inr i) + u (Sum.inr i) * v (Sum.inl i)) := by
  simp only [dotProduct, Fintype.sum_sum_type, mulVec, splitPairingMatrix_inl_inl,
    splitPairingMatrix_inl_inr, splitPairingMatrix_inr_inl, splitPairingMatrix_inr_inr,
    Matrix.one_apply, zero_mul, ite_mul, one_mul, add_zero, zero_add, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_add_distrib]

/-- Canonical vector-field anchor `pr₁` on Euclidean generalized-tangent coordinate sections. -/
def coordCanonicalAnchor {d : ℕ} (e : EuclideanSpace ℝ (Fin d) → (Fin d ⊕ Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) : ℝ := e x (Sum.inl i)

/-- Component formula for `coordCanonicalAnchor`. -/
@[simp]
theorem coordCanonicalAnchor_apply {d : ℕ} (e : EuclideanSpace ℝ (Fin d) → (Fin d ⊕ Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    coordCanonicalAnchor e x i = e x (Sum.inl i) := by rfl

/-- Standard untwisted Dorfman bracket `[e₁, e₂]_D = ([X, Y], L_X κ - ι_Y dσ)` in coordinates. -/
def coordDorfmanBracket {d : ℕ} (e₁ e₂ : EuclideanSpace ℝ (Fin d) → (Fin d ⊕ Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : (Fin d ⊕ Fin d) → ℝ
  | Sum.inl i => ∑ m : Fin d, (e₁ x (Sum.inl m) * coordDeriv m (fun y ↦ e₂ y (Sum.inl i)) x -
      e₂ x (Sum.inl m) * coordDeriv m (fun y ↦ e₁ y (Sum.inl i)) x)
  | Sum.inr i => ∑ m : Fin d, (e₁ x (Sum.inl m) * coordDeriv m (fun y ↦ e₂ y (Sum.inr i)) x +
      e₂ x (Sum.inr m) * coordDeriv i (fun y ↦ e₁ y (Sum.inl m)) x -
      e₂ x (Sum.inl m) * coordDeriv m (fun y ↦ e₁ y (Sum.inr i)) x +
      e₂ x (Sum.inl m) * coordDeriv i (fun y ↦ e₁ y (Sum.inr m)) x)

/-- Tangent component of `coordDorfmanBracket`. -/
@[simp]
theorem coordDorfmanBracket_inl {d : ℕ} (e₁ e₂ : EuclideanSpace ℝ (Fin d) → (Fin d ⊕ Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    coordDorfmanBracket e₁ e₂ x (Sum.inl i) =
      ∑ m : Fin d, (e₁ x (Sum.inl m) * coordDeriv m (fun y ↦ e₂ y (Sum.inl i)) x -
        e₂ x (Sum.inl m) * coordDeriv m (fun y ↦ e₁ y (Sum.inl i)) x) := by rfl

/-- Cotangent component of `coordDorfmanBracket`. -/
@[simp]
theorem coordDorfmanBracket_inr {d : ℕ} (e₁ e₂ : EuclideanSpace ℝ (Fin d) → (Fin d ⊕ Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    coordDorfmanBracket e₁ e₂ x (Sum.inr i) =
      ∑ m : Fin d, (e₁ x (Sum.inl m) * coordDeriv m (fun y ↦ e₂ y (Sum.inr i)) x +
        e₂ x (Sum.inr m) * coordDeriv i (fun y ↦ e₁ y (Sum.inl m)) x -
        e₂ x (Sum.inl m) * coordDeriv m (fun y ↦ e₁ y (Sum.inr i)) x +
        e₂ x (Sum.inl m) * coordDeriv i (fun y ↦ e₁ y (Sum.inr m)) x) := by rfl

/-- Frame-deformed pairing `⟨U, V⟩' = ⟨ℰ U, ℰ V⟩_η` on Euclidean coordinate sections. -/
def coordDeformedPairing {d : ℕ}
    (ℰ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (U V : EuclideanSpace ℝ (Fin d) → (Fin d ⊕ Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  coordSplitPairing (fun y ↦ ℰ y *ᵥ U y) (fun y ↦ ℰ y *ᵥ V y) x

/-- Unfolding formula for `coordDeformedPairing`. -/
theorem coordDeformedPairing_def {d : ℕ}
    (ℰ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (U V : EuclideanSpace ℝ (Fin d) → (Fin d ⊕ Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    coordDeformedPairing ℰ U V x =
      coordSplitPairing (fun y ↦ ℰ y *ᵥ U y) (fun y ↦ ℰ y *ᵥ V y) x := by rfl

/-- For `deformationFrame (g x) (B x)`, `coordDeformedPairing` reduces to the block-diagonal
pairing `U x ⬝ᵥ (deformedPairingMatrix (g x) (B x) *ᵥ V x)`. -/
theorem coordDeformedPairing_deformationFrame {d : ℕ}
    (g B : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (U V : EuclideanSpace ℝ (Fin d) → (Fin d ⊕ Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hg_symm : (g x).IsSymm) (hB : (B x)ᵀ = -B x)
    (hgp : IsUnit (g x + B x).det) (hgm : IsUnit (g x - B x).det) :
    coordDeformedPairing (fun y ↦ deformationFrame (g y) (B y)) U V x =
      U x ⬝ᵥ (deformedPairingMatrix (g x) (B x) *ᵥ V x) := by
  rw [coordDeformedPairing_def, coordSplitPairing_def, dotProduct_comm, dotProduct_mulVec,
    ← mulVec_transpose, dotProduct_comm, mulVec_mulVec, mulVec_mulVec,
    transpose_deformationFrame_mul_splitPairing hg_symm hB hgp hgm]

/-- Frame-deformed anchor `ρ(U) = pr₁(ℰ U)` on Euclidean coordinate sections. -/
def coordDeformedAnchor {d : ℕ}
    (ℰ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (U : EuclideanSpace ℝ (Fin d) → (Fin d ⊕ Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Fin d → ℝ := coordCanonicalAnchor (fun y ↦ ℰ y *ᵥ U y) x

/-- Frame-deformed Dorfman bracket `[U, V]'_D = ℰ⁻¹ [ℰ U, ℰ V]_D` in coordinates. -/
def coordDeformedDorfman {d : ℕ}
    (ℰ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (U V : EuclideanSpace ℝ (Fin d) → (Fin d ⊕ Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : (Fin d ⊕ Fin d) → ℝ :=
  (ℰ x)⁻¹ *ᵥ coordDorfmanBracket (fun y ↦ ℰ y *ᵥ U y) (fun y ↦ ℰ y *ᵥ V y) x

/-- Flat frame covariant derivative `∇_v U = ℰ⁻¹ (∂_v (ℰ U))` induced by a frame `ℰ`. -/
def coordFrameCovDeriv {d : ℕ}
    (ℰ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (U : EuclideanSpace ℝ (Fin d) → (Fin d ⊕ Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : (Fin d ⊕ Fin d) → ℝ :=
  (ℰ x)⁻¹ *ᵥ fun β ↦ ∑ m : Fin d, v x m * coordDeriv m (fun y ↦ (ℰ y *ᵥ U y) β) x

private lemma coordDorfmanBracket_splitPairing_eq {d : ℕ}
    (e₁ e₂ e₃ : EuclideanSpace ℝ (Fin d) → (Fin d ⊕ Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    coordDorfmanBracket e₁ e₂ x ⬝ᵥ (splitPairingMatrix d *ᵥ e₃ x) =
      ((fun β ↦ ∑ m : Fin d, e₁ x (Sum.inl m) * coordDeriv m (fun y ↦ e₂ y β) x) -
        fun β ↦ ∑ m : Fin d, e₂ x (Sum.inl m) * coordDeriv m (fun y ↦ e₁ y β) x) ⬝ᵥ
        (splitPairingMatrix d *ᵥ e₃ x) +
      (fun β ↦ ∑ m : Fin d, e₃ x (Sum.inl m) * coordDeriv m (fun y ↦ e₁ y β) x) ⬝ᵥ
        (splitPairingMatrix d *ᵥ e₂ x) := by
  simp only [coordSplitPairing_sum_eq, coordDorfmanBracket_inl, coordDorfmanBracket_inr,
    Pi.sub_apply, Finset.sum_mul, sub_mul, add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hc1 : ∑ i : Fin d, ∑ m : Fin d,
      e₂ x (Sum.inr m) * coordDeriv i (fun y ↦ e₁ y (Sum.inl m)) x * e₃ x (Sum.inl i) =
    ∑ i : Fin d, ∑ m : Fin d,
      e₃ x (Sum.inl m) * coordDeriv m (fun y ↦ e₁ y (Sum.inl i)) x * e₂ x (Sum.inr i) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hc2 : ∑ i : Fin d, ∑ m : Fin d,
      e₂ x (Sum.inl m) * coordDeriv i (fun y ↦ e₁ y (Sum.inr m)) x * e₃ x (Sum.inl i) =
    ∑ i : Fin d, ∑ m : Fin d,
      e₃ x (Sum.inl m) * coordDeriv m (fun y ↦ e₁ y (Sum.inr i)) x * e₂ x (Sum.inl i) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hc1, hc2]; ring

/-- Coordinate Dorfman connection identity for any invertible frame `ℰ`:
`⟨[U, V]'_D, W⟩' = ⟨∇_{ρ(U)} V - ∇_{ρ(V)} U, W⟩' + ⟨∇_{ρ(W)} U, V⟩'`. -/
theorem coordDeformedDorfman_pairing_eq_frameCovDeriv {d : ℕ}
    (ℰ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (U V W : EuclideanSpace ℝ (Fin d) → (Fin d ⊕ Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (hℰ : IsUnit (ℰ x).det) :
    coordDeformedPairing ℰ (coordDeformedDorfman ℰ U V) W x =
      coordDeformedPairing ℰ
        (fun y ↦ coordFrameCovDeriv ℰ (coordDeformedAnchor ℰ U) V y -
          coordFrameCovDeriv ℰ (coordDeformedAnchor ℰ V) U y) W x +
        coordDeformedPairing ℰ (coordFrameCovDeriv ℰ (coordDeformedAnchor ℰ W) U) V x := by
  have hmul_inv : ∀ w : (Fin d ⊕ Fin d) → ℝ, ℰ x *ᵥ ((ℰ x)⁻¹ *ᵥ w) = w := fun w ↦ by
    rw [mulVec_mulVec, mul_nonsing_inv (ℰ x) hℰ, one_mulVec]
  change (ℰ x *ᵥ ((ℰ x)⁻¹ *ᵥ _)) ⬝ᵥ _ =
    (ℰ x *ᵥ ((ℰ x)⁻¹ *ᵥ _ - (ℰ x)⁻¹ *ᵥ _)) ⬝ᵥ _ + (ℰ x *ᵥ ((ℰ x)⁻¹ *ᵥ _)) ⬝ᵥ _
  rw [mulVec_sub, hmul_inv, hmul_inv, hmul_inv, hmul_inv]
  exact coordDorfmanBracket_splitPairing_eq
    (fun y ↦ ℰ y *ᵥ U y) (fun y ↦ ℰ y *ᵥ V y) (fun y ↦ ℰ y *ᵥ W y) x

end CoordinateFrameDorfman

section GlobalSixTermExpansion
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
private lemma interior_oneForm_eq_ofFunction_eval (α : SmoothForm I M ℝ 1)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    α.interior X = SmoothForm.ofFunction (SmoothForm.evalVectorField α X) := by
  ext x v
  rw [Subsingleton.elim v ![], SmoothForm.interior_apply, SmoothForm.coe_ofFunction,
    RoughForm.ofFunction_apply, SmoothForm.evalVectorField_apply,
    SmoothForm.degreeOneEquiv_apply_apply_vec]

private lemma evalVectorField_lieDeriv_one (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (α : SmoothForm I M ℝ 1) :
    SmoothForm.evalVectorField (SmoothForm.lieDeriv X α) Y =
      vectorFieldDerivation X (SmoothForm.evalVectorField α Y) -
        SmoothForm.evalVectorField α ((LieAlgebroid.tangent I M).bracket X Y) := by
  ext x
  rw [SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec,
    SmoothForm.lieDeriv_apply_one, ContMDiffMap.coe_sub, Pi.sub_apply,
    ContMDiffSection.vectorFieldDerivation_apply_apply, SmoothForm.evalVectorField_apply,
    SmoothForm.degreeOneEquiv_apply_apply_vec, LieAlgebroid.tangent_bracket_apply]
  have hfun : (fun y ↦ α.1 y ![Y y]) = ⇑(SmoothForm.evalVectorField α Y) := by
    ext y; rw [SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec]
  rw [hfun]

omit [FiniteDimensional ℝ E] in
private lemma evalVectorField_mextDeriv_zero_ofFunction (f : C^∞⟮I, M; ℝ⟯)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    SmoothForm.evalVectorField (mextDerivₗ I 0 (SmoothForm.ofFunction f)) Y =
      vectorFieldDerivation Y f := by
  ext x
  rw [SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_mextDeriv_ofFunction,
    ContMDiffSection.vectorFieldDerivation_apply_apply]

/-- Global six-term expansion of `courantPairing (dorfmanBracket (ρU, σtilde) (ρV, κtilde))
(ρW, ζtilde)` retaining `+ vectorFieldDerivation ρW (SmoothForm.evalVectorField σtilde ρV)`. -/
theorem dorfmanBracket_courantPairing_six_term
    (ρU ρV ρW : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (σtilde κtilde ζtilde : SmoothForm I M ℝ 1) :
    courantPairing (dorfmanBracket (ρU, σtilde) (ρV, κtilde)) (ρW, ζtilde) =
      SmoothForm.evalVectorField ζtilde ((LieAlgebroid.tangent I M).bracket ρU ρV) +
        SmoothForm.evalVectorField σtilde ((LieAlgebroid.tangent I M).bracket ρV ρW) -
        SmoothForm.evalVectorField κtilde ((LieAlgebroid.tangent I M).bracket ρU ρW) +
        vectorFieldDerivation ρU (SmoothForm.evalVectorField κtilde ρW) -
        vectorFieldDerivation ρV (SmoothForm.evalVectorField σtilde ρW) +
        vectorFieldDerivation ρW (SmoothForm.evalVectorField σtilde ρV) := by
  have hpair (e₁ e₂ : GeneralizedTangentSection I M) :
      courantPairing e₁ e₂ =
        SmoothForm.evalVectorField e₁.2 e₂.1 + SmoothForm.evalVectorField e₂.2 e₁.1 := by
    ext x; rw [courantPairing_def, ContMDiffMap.coe_add, Pi.add_apply,
      SmoothForm.evalVectorField_apply, SmoothForm.evalVectorField_apply]
  have hiYdσ : (mextDerivₗ I 1 σtilde).interior ρV =
      SmoothForm.lieDeriv ρV σtilde -
        mextDerivₗ I 0 (SmoothForm.ofFunction (SmoothForm.evalVectorField σtilde ρV)) := by
    have hc := SmoothForm.lieDeriv_eq_interior_mextDeriv_add ρV σtilde
    rw [interior_oneForm_eq_ofFunction_eval] at hc
    exact eq_sub_of_add_eq hc.symm
  rw [hpair, dorfmanBracket_fst, dorfmanBracket_snd, SmoothForm.evalVectorField_sub_left, hiYdσ,
    SmoothForm.evalVectorField_sub_left, evalVectorField_lieDeriv_one,
    evalVectorField_lieDeriv_one, evalVectorField_mextDeriv_zero_ofFunction]; abel

/-- Global six-term deformed Dorfman pairing expansion for canonical images `(ρU, σ - β X)`,
`(ρV, κ - β Y)`, `(ρW, ζ - β Z)`. -/
theorem deformedDorfman_courantPairing_comp2
    (β : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ →ₗ[C^∞⟮I, M; ℝ⟯] SmoothForm I M ℝ 1)
    (X Y Z ρU ρV ρW : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (σ κ ζ : SmoothForm I M ℝ 1) :
    courantPairing (dorfmanBracket (ρU, σ - β X) (ρV, κ - β Y)) (ρW, ζ - β Z) =
      SmoothForm.evalVectorField (ζ - β Z) ((LieAlgebroid.tangent I M).bracket ρU ρV) +
        SmoothForm.evalVectorField (σ - β X) ((LieAlgebroid.tangent I M).bracket ρV ρW) -
        SmoothForm.evalVectorField (κ - β Y) ((LieAlgebroid.tangent I M).bracket ρU ρW) +
        vectorFieldDerivation ρU (SmoothForm.evalVectorField (κ - β Y) ρW) -
        vectorFieldDerivation ρV (SmoothForm.evalVectorField (σ - β X) ρW) +
        vectorFieldDerivation ρW (SmoothForm.evalVectorField (σ - β X) ρV) :=
  dorfmanBracket_courantPairing_six_term ρU ρV ρW (σ - β X) (κ - β Y) (ζ - β Z)

/-- Undeformed limit (`β = 0`, `ρ(U) = X`) recovering `⟨[X, Y], ζ⟩ + ⟨L_X κ - ι_Y dσ, Z⟩`. -/
theorem deformedDorfman_courantPairing_zero_deformation
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (σ κ ζ : SmoothForm I M ℝ 1) :
    SmoothForm.evalVectorField ζ ((LieAlgebroid.tangent I M).bracket X Y) +
        SmoothForm.evalVectorField σ ((LieAlgebroid.tangent I M).bracket Y Z) -
        SmoothForm.evalVectorField κ ((LieAlgebroid.tangent I M).bracket X Z) +
        vectorFieldDerivation X (SmoothForm.evalVectorField κ Z) -
        vectorFieldDerivation Y (SmoothForm.evalVectorField σ Z) +
        vectorFieldDerivation Z (SmoothForm.evalVectorField σ Y) =
      SmoothForm.evalVectorField ζ ((LieAlgebroid.tangent I M).bracket X Y) +
        SmoothForm.evalVectorField (SmoothForm.lieDeriv X κ - (mextDerivₗ I 1 σ).interior Y) Z := by
  rw [← dorfmanBracket_courantPairing_six_term X Y Z σ κ ζ]; ext x
  rw [courantPairing_def, dorfmanBracket_fst, dorfmanBracket_snd, ContMDiffMap.coe_add,
    Pi.add_apply, SmoothForm.evalVectorField_apply, SmoothForm.evalVectorField_apply, add_comm]

/-- Euclidean coordinate Leibniz decomposition of the sixth term `ρ(W)⟨σtilde, ρ(V)⟩` into
`∑ i, ρ(V)^i * ρ(W)(σtilde_i)` plus `∑ i, σtilde_i * ρ(W)(ρ(V)^i)`. -/
theorem sixthTerm_coord_leibniz {d : ℕ}
    (ρV ρW σtilde : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hσ : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ σtilde y i) x)
    (hV : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ ρV y i) x) :
    (∑ m : Fin d, ρW x m * coordDeriv m (fun y ↦ ∑ i : Fin d, σtilde y i * ρV y i) x) =
      (∑ i : Fin d, ρV x i * ∑ m : Fin d, ρW x m * coordDeriv m (fun y ↦ σtilde y i) x) +
        ∑ i : Fin d, σtilde x i * ∑ m : Fin d, ρW x m * coordDeriv m (fun y ↦ ρV y i) x := by
  have hsum_deriv (m : Fin d) :
      coordDeriv m (fun y ↦ ∑ i : Fin d, σtilde y i * ρV y i) x =
        ∑ i : Fin d, (coordDeriv m (fun y ↦ σtilde y i) x * ρV x i +
          σtilde x i * coordDeriv m (fun y ↦ ρV y i) x) := by
    rw [coordDeriv_sum Finset.univ m (f := fun i y ↦ σtilde y i * ρV y i)
      (fun i _ ↦ (hσ i).fun_mul (hV i))]
    exact Finset.sum_congr rfl fun i _ ↦ coordDeriv_mul m (hσ i) (hV i)
  simp only [hsum_deriv, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring

end GlobalSixTermExpansion
end DeformedCourantAlgebroid

end Papers.arxiv_2106_09601

