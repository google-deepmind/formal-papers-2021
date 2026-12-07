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

public import Papers.arxiv_2106_09601.CoordinateFluxes
public import Papers.arxiv_2106_09601.CourantAlgebroids
public import Papers.arxiv_2106_09601.Defs

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Geometry.Manifold.VectorField.Derivation

/-!
# Generalized Lie Brackets, Anchor Differential, Torsion, and Connection Extraction

This module formalizes Section 4.1 of `arXiv:2106.09601v1` (E. Boffo and P. Schupp), proved under
standard Lean axioms:

1. **Generalized Lie brackets, holonomic model, and nilpotent operator `Q̌`**:
   skew-symmetric `C^∞(M)`-tensorial differences of `GeneralizedLieBracket`s, the holonomic
   coordinate generalized Lie bracket `coordGenLieBracket` and its Jacobi identity, and the
   nilpotent non-Hamiltonian odd operator `Q̌` and its antisymmetrized derived bracket.
2. **Anchor differential `d_ρ`, soldering form, torsion, and Proposition 4.4**:
   the anchor cochain differential `d_ρ` (`dRho0`, `dRho1`, `dRho2`) and soldering-form identity,
   tensoriality of `generalizedTorsion`, and the metric connection with totally skew-symmetric
   torsion extracted from `[·, ·] - ⟦·, ·⟧`.

## Source correspondence

- `gradedPA_non-geom-fluxes2.tex` (`arXiv:2106.09601v1`):
  Section 4.1 (Definitions 4.1–4.3, Proposition 4.4, Eqs. (4.1)–(4.10), lines 436–546).
-/

public section
noncomputable section

namespace Papers.arxiv_2106_09601

open Bundle Manifold Matrix TauCeti VectorField
open scoped ContDiff Manifold Matrix Topology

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

/-! ### 3. Generalized Lie brackets, holonomic model, and nilpotent operator `Q̌` (§4.1) -/

section GeneralizedLieAndNilpotentVQ
section AbstractGenLie
variable {E H M Γ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [AddCommGroup Γ] [Module ℝ Γ] [Module C^∞⟮I, M; ℝ⟯ Γ]
  {anchor : Γ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}

/-- Self-commutator `⟦U, U⟧ = 0` of any `GeneralizedLieBracket`. -/
@[simp]
theorem GeneralizedLieBracket.self_eq_zero (genLie : GeneralizedLieBracket anchor) (U : Γ) :
    genLie.bracket U U = 0 := by
  have h2 : (2 : ℝ) • genLie.bracket U U = 0 := by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr (genLie.skew U U)
  rw [← one_smul ℝ (genLie.bracket U U), ← inv_mul_cancel₀ (two_ne_zero' ℝ), ← smul_smul, h2,
    smul_zero]

/-- Left Leibniz rule `⟦f • U, V⟧ = -(ρ(V) f) • U + f • ⟦U, V⟧` of a `GeneralizedLieBracket`. -/
theorem GeneralizedLieBracket.leibniz_left (genLie : GeneralizedLieBracket anchor)
    (f : C^∞⟮I, M; ℝ⟯) (U V : Γ) :
    genLie.bracket (f • U) V = -(anchorDeriv anchor V f) • U + f • genLie.bracket U V := by
  rw [genLie.skew (f • U) V, genLie.leibniz_right V U f, genLie.skew V U, smul_neg, neg_add_rev,
    neg_neg, add_comm, neg_smul]

/-- Right `C^∞(M)`-linearity of the difference of two `GeneralizedLieBracket`s for `anchor`. -/
theorem GeneralizedLieBracket.sub_smul_right (L₁ L₂ : GeneralizedLieBracket anchor) (U V : Γ)
    (f : C^∞⟮I, M; ℝ⟯) :
    L₁.bracket U (f • V) - L₂.bracket U (f • V) = f • (L₁.bracket U V - L₂.bracket U V) := by
  rw [L₁.leibniz_right, L₂.leibniz_right, smul_sub]; abel

/-- Left `C^∞(M)`-linearity of the difference of two `GeneralizedLieBracket`s for `anchor`. -/
theorem GeneralizedLieBracket.sub_smul_left (L₁ L₂ : GeneralizedLieBracket anchor)
    (f : C^∞⟮I, M; ℝ⟯) (U V : Γ) :
    L₁.bracket (f • U) V - L₂.bracket (f • U) V = f • (L₁.bracket U V - L₂.bracket U V) := by
  rw [L₁.leibniz_left, L₂.leibniz_left, smul_sub]; abel

/-- Skew-symmetry of the difference of two `GeneralizedLieBracket`s for `anchor`. -/
theorem GeneralizedLieBracket.sub_skew (L₁ L₂ : GeneralizedLieBracket anchor) (U V : Γ) :
    L₁.bracket U V - L₂.bracket U V = -(L₁.bracket V U - L₂.bracket V U) := by
  rw [L₁.skew U V, L₂.skew U V]; abel

/-- Skew-symmetric `C^∞(M)`-bilinear 2-tensor formed by the difference `L₁ - L₂`. -/
def GeneralizedLieBracket.subBilinear (L₁ L₂ : GeneralizedLieBracket anchor) :
    Γ →ₗ[C^∞⟮I, M; ℝ⟯] Γ →ₗ[C^∞⟮I, M; ℝ⟯] Γ :=
  LinearMap.mk₂ C^∞⟮I, M; ℝ⟯ (fun U V ↦ L₁.bracket U V - L₂.bracket U V)
    (fun _ _ _ ↦ by simp; abel) (fun f U V ↦ GeneralizedLieBracket.sub_smul_left L₁ L₂ f U V)
    (fun _ _ _ ↦ by simp; abel) (fun f U V ↦ GeneralizedLieBracket.sub_smul_right L₁ L₂ U V f)

/-- Evaluation formula for `GeneralizedLieBracket.subBilinear`. -/
@[simp]
theorem GeneralizedLieBracket.subBilinear_apply (L₁ L₂ : GeneralizedLieBracket anchor) (U V : Γ) :
    GeneralizedLieBracket.subBilinear L₁ L₂ U V = L₁.bracket U V - L₂.bracket U V := by rfl

end AbstractGenLie

section HolonomicGenLieAndVQ

/-- Holonomic coordinate generalized Lie bracket
`⟦U, V⟧(x)^α = ∑ i, (ρ(U)_x^i ∂_i V^α(x) - ρ(V)_x^i ∂_i U^α(x))`. -/
def coordGenLieBracket {d : ℕ} {ι : Type*}
    (ρ : (EuclideanSpace ℝ (Fin d) → ι → ℝ) → EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (U V : EuclideanSpace ℝ (Fin d) → ι → ℝ) (x : EuclideanSpace ℝ (Fin d)) (α : ι) : ℝ :=
  ∑ i : Fin d, (ρ U x i * coordDeriv i (fun y ↦ V y α) x - ρ V x i * coordDeriv i (fun y ↦ U y α) x)

/-- Unfolding formula for `coordGenLieBracket`. -/
theorem coordGenLieBracket_def {d : ℕ} {ι : Type*}
    (ρ : (EuclideanSpace ℝ (Fin d) → ι → ℝ) → EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (U V : EuclideanSpace ℝ (Fin d) → ι → ℝ) (x : EuclideanSpace ℝ (Fin d)) (α : ι) :
    coordGenLieBracket ρ U V x α =
      ∑ i : Fin d, (ρ U x i * coordDeriv i (fun y ↦ V y α) x -
        ρ V x i * coordDeriv i (fun y ↦ U y α) x) := by rfl

/-- Skew-symmetry `⟦U, V⟧ = -⟦V, U⟧` of `coordGenLieBracket`. -/
theorem coordGenLieBracket_skew {d : ℕ} {ι : Type*}
    (ρ : (EuclideanSpace ℝ (Fin d) → ι → ℝ) → EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (U V : EuclideanSpace ℝ (Fin d) → ι → ℝ) (x : EuclideanSpace ℝ (Fin d)) (α : ι) :
    coordGenLieBracket ρ U V x α = -coordGenLieBracket ρ V U x α := by
  rw [coordGenLieBracket_def, coordGenLieBracket_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Vanishing self-bracket `⟦U, U⟧ = 0` of `coordGenLieBracket`. -/
@[simp]
theorem coordGenLieBracket_self {d : ℕ} {ι : Type*}
    (ρ : (EuclideanSpace ℝ (Fin d) → ι → ℝ) → EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (U : EuclideanSpace ℝ (Fin d) → ι → ℝ) : coordGenLieBracket ρ U U = 0 := by
  ext x α; simp [coordGenLieBracket_def]

/-- Vanishing of `coordGenLieBracket` on constant holonomic basis sections. -/
@[simp]
theorem coordGenLieBracket_const {d : ℕ} {ι : Type*}
    (ρ : (EuclideanSpace ℝ (Fin d) → ι → ℝ) → EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (c₁ c₂ : ι → ℝ) : coordGenLieBracket ρ (fun _ ↦ c₁) (fun _ ↦ c₂) = 0 := by
  ext x α; simp [coordGenLieBracket_def]

/-- Right Leibniz rule `⟦U, f • V⟧ = (ρ(U) f) V + f ⟦U, V⟧` for `coordGenLieBracket`. -/
theorem coordGenLieBracket_smul_right {d : ℕ} {ι : Type*}
    (ρ : (EuclideanSpace ℝ (Fin d) → ι → ℝ) → EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (U V : EuclideanSpace ℝ (Fin d) → ι → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (α : ι) (hf : DifferentiableAt ℝ f x)
    (hV : DifferentiableAt ℝ (fun y ↦ V y α) x)
    (hρ : ∀ i : Fin d, ρ (fun y β ↦ f y * V y β) x i = f x * ρ V x i) :
    coordGenLieBracket ρ U (fun y β ↦ f y * V y β) x α =
      (∑ i : Fin d, ρ U x i * coordDeriv i f x) * V x α + f x * coordGenLieBracket ρ U V x α := by
  rw [coordGenLieBracket_def, coordGenLieBracket_def, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coordDeriv_mul i hf hV, hρ i]; ring

/-- Coordinate Lie bracket `[X, Y]^j = ∑ i, (X^i ∂_i Y^j - Y^i ∂_i X^j)` of Euclidean vector
fields. -/
def coordVectorLieBracket {d : ℕ} (X Y : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) : ℝ :=
  ∑ i : Fin d, (X x i * coordDeriv i (fun y ↦ Y y j) x - Y x i * coordDeriv i (fun y ↦ X y j) x)

/-- Unfolding formula for `coordVectorLieBracket`. -/
theorem coordVectorLieBracket_def {d : ℕ} (X Y : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    coordVectorLieBracket X Y x j =
      ∑ i : Fin d,
        (X x i * coordDeriv i (fun y ↦ Y y j) x - Y x i * coordDeriv i (fun y ↦ X y j) x) := by rfl

private lemma differentiableAt_coordDeriv_of_contDiff {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ 2 g) (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (coordDeriv j g) x := by
  have hfg := (hg.fderiv_right (m := 1) (by decide)).differentiable (by decide) x
  rw [funext (coordDeriv_def j g)]
  exact hfg.clm_apply (differentiableAt_const _)

private lemma coordDeriv_comm_of_contDiff {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ 2 g) (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    coordDeriv i (coordDeriv j g) x = coordDeriv j (coordDeriv i g) x := by
  have hfg := (hg.fderiv_right (m := 1) (by decide)).differentiable (by decide) x
  have h2 (a b : Fin d) : coordDeriv a (coordDeriv b g) x =
      (fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single a 1)) (EuclideanSpace.single b 1) := by
    rw [coordDeriv_def, funext (coordDeriv_def b g),
      fderiv_clm_apply hfg (differentiableAt_const _)]; simp
  rw [h2 i j, h2 j i]
  exact (hg.contDiffAt.isSymmSndFDerivAt (by simp)).eq
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

private lemma coordDirDeriv_comm_sub_lie {d : ℕ}
    (X Y : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d))
    (hX : ∀ j : Fin d, DifferentiableAt ℝ (fun y ↦ X y j) x)
    (hY : ∀ j : Fin d, DifferentiableAt ℝ (fun y ↦ Y y j) x) (hg : ContDiff ℝ 2 g) :
    (∑ i : Fin d, X x i * coordDeriv i (fun y ↦ ∑ j : Fin d, Y y j * coordDeriv j g y) x) -
      (∑ i : Fin d, Y x i * coordDeriv i (fun y ↦ ∑ j : Fin d, X y j * coordDeriv j g y) x) =
      ∑ j : Fin d, coordVectorLieBracket X Y x j * coordDeriv j g x := by
  have hd_g (j : Fin d) := differentiableAt_coordDeriv_of_contDiff hg j x
  have hexp (A : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
      (hA : ∀ j : Fin d, DifferentiableAt ℝ (fun y ↦ A y j) x) (i : Fin d) :
      coordDeriv i (fun y ↦ ∑ j : Fin d, A y j * coordDeriv j g y) x =
        ∑ j : Fin d, (coordDeriv i (fun y ↦ A y j) x * coordDeriv j g x +
          A x j * coordDeriv i (coordDeriv j g) x) := by
    rw [coordDeriv_sum Finset.univ i (f := fun j y ↦ A y j * coordDeriv j g y)
      (fun j _ ↦ (hA j).fun_mul (hd_g j))]
    exact Finset.sum_congr rfl fun j _ ↦ coordDeriv_mul i (hA j) (hd_g j)
  simp only [hexp Y hY, hexp X hX, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  have hsymm : (∑ i : Fin d, ∑ j : Fin d, X x i * (Y x j * coordDeriv i (coordDeriv j g) x)) =
      ∑ i : Fin d, ∑ j : Fin d, Y x i * (X x j * coordDeriv i (coordDeriv j g) x) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coordDeriv_comm_of_contDiff hg i j x]; ring
  have hlie :
      (∑ i : Fin d, ∑ j : Fin d, X x i * (coordDeriv i (fun y ↦ Y y j) x * coordDeriv j g x)) -
        ∑ i : Fin d, ∑ j : Fin d, Y x i * (coordDeriv i (fun y ↦ X y j) x * coordDeriv j g x) =
      ∑ j : Fin d, coordVectorLieBracket X Y x j * coordDeriv j g x := by
    rw [Finset.sum_comm (f := fun i j ↦ X x i * _), Finset.sum_comm (f := fun i j ↦ Y x i * _),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coordVectorLieBracket_def, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- Jacobi identity for `coordGenLieBracket` on `C²` sections whenever `ρ` intertwines
`coordGenLieBracket` with `coordVectorLieBracket`. -/
theorem coordGenLieBracket_jacobi {d : ℕ} {ι : Type*}
    (ρ : (EuclideanSpace ℝ (Fin d) → ι → ℝ) → EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (U V W : EuclideanSpace ℝ (Fin d) → ι → ℝ) (x : EuclideanSpace ℝ (Fin d)) (α : ι)
    (hU : ContDiff ℝ 2 (fun y ↦ U y α)) (hV : ContDiff ℝ 2 (fun y ↦ V y α))
    (hW : ContDiff ℝ 2 (fun y ↦ W y α))
    (hρU : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ ρ U y i) x)
    (hρV : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ ρ V y i) x)
    (hρW : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ ρ W y i) x)
    (hUV : ρ (coordGenLieBracket ρ U V) x = coordVectorLieBracket (ρ U) (ρ V) x)
    (hVW : ρ (coordGenLieBracket ρ V W) x = coordVectorLieBracket (ρ V) (ρ W) x)
    (hWU : ρ (coordGenLieBracket ρ W U) x = coordVectorLieBracket (ρ W) (ρ U) x) :
    coordGenLieBracket ρ U (coordGenLieBracket ρ V W) x α +
      coordGenLieBracket ρ V (coordGenLieBracket ρ W U) x α +
      coordGenLieBracket ρ W (coordGenLieBracket ρ U V) x α = 0 := by
  have hsub (A B : EuclideanSpace ℝ (Fin d) → ι → ℝ) (hA : ContDiff ℝ 2 (fun y ↦ A y α))
      (hB : ContDiff ℝ 2 (fun y ↦ B y α))
      (hρA : ∀ j : Fin d, DifferentiableAt ℝ (fun y ↦ ρ A y j) x)
      (hρB : ∀ j : Fin d, DifferentiableAt ℝ (fun y ↦ ρ B y j) x) (i : Fin d) :
      coordDeriv i (fun y ↦ coordGenLieBracket ρ A B y α) x =
        coordDeriv i (fun y ↦ ∑ j : Fin d, ρ A y j * coordDeriv j (fun z ↦ B z α) y) x -
          coordDeriv i (fun y ↦ ∑ j : Fin d, ρ B y j * coordDeriv j (fun z ↦ A z α) y) x := by
    have hrew : (fun y ↦ coordGenLieBracket ρ A B y α) =
        fun y ↦ (∑ j : Fin d, ρ A y j * coordDeriv j (fun z ↦ B z α) y) -
          ∑ j : Fin d, ρ B y j * coordDeriv j (fun z ↦ A z α) y := by
      ext y; simp [coordGenLieBracket_def, Finset.sum_sub_distrib]
    rw [hrew]
    exact coordDeriv_sub i
      (DifferentiableAt.fun_sum fun j _ ↦
        (hρA j).fun_mul (differentiableAt_coordDeriv_of_contDiff hB j x))
      (DifferentiableAt.fun_sum fun j _ ↦
        (hρB j).fun_mul (differentiableAt_coordDeriv_of_contDiff hA j x))
  rw [coordGenLieBracket_def ρ U (coordGenLieBracket ρ V W),
    coordGenLieBracket_def ρ V (coordGenLieBracket ρ W U),
    coordGenLieBracket_def ρ W (coordGenLieBracket ρ U V)]
  simp only [hsub V W hV hW hρV hρW, hsub W U hW hU hρW hρU, hsub U V hU hV hρU hρV,
    hVW, hWU, hUV, mul_sub, Finset.sum_sub_distrib]
  have cW := coordDirDeriv_comm_sub_lie (ρ U) (ρ V) (fun y ↦ W y α) x hρU hρV hW
  have cU := coordDirDeriv_comm_sub_lie (ρ V) (ρ W) (fun y ↦ U y α) x hρV hρW hU
  have cV := coordDirDeriv_comm_sub_lie (ρ W) (ρ U) (fun y ↦ V y α) x hρW hρU hV
  linarith

/-- Canonical degree-2 graded Poisson bracket
`{v^i(x) p_i, V^α(x) ξ_α}_0 = ∑ i, v^i(x) ∂_i V^α(x)`. -/
def canonicalMomentumBracket {d : ℕ} {ι : Type*}
    (v : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) (V : EuclideanSpace ℝ (Fin d) → ι → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (α : ι) : ℝ :=
  ∑ i : Fin d, v x i * coordDeriv i (fun y ↦ V y α) x

/-- Action of `Q̌ = ∑_{α, i} ρ̃^{α i}(x) p_i ∂/∂ξ_α` on a degree-1 `ξ`-linear function `U`,
returning its momentum-linear coefficient `∑_α ρ̃^{α i}(x) U^α(x)`. -/
def vQDeg1 {d : ℕ} {ι : Type*} [Fintype ι]
    (ρtilde : EuclideanSpace ℝ (Fin d) → ι → Fin d → ℝ)
    (U : EuclideanSpace ℝ (Fin d) → ι → ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) : ℝ :=
  ∑ α : ι, ρtilde x α i * U x α

/-- Unfolding formula for `vQDeg1`. -/
theorem vQDeg1_def {d : ℕ} {ι : Type*} [Fintype ι]
    (ρtilde : EuclideanSpace ℝ (Fin d) → ι → Fin d → ℝ)
    (U : EuclideanSpace ℝ (Fin d) → ι → ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    vQDeg1 ρtilde U x i = ∑ α : ι, ρtilde x α i * U x α := by rfl

/-- Action of `Q̌ = ∑_{α, i} ρ̃^{α i}(x) p_i ∂/∂ξ_α` on momentum-only functions `v^i(x) p_i`. -/
def vQDeg2P {d : ℕ} {ι : Type*} (_ρtilde : EuclideanSpace ℝ (Fin d) → ι → Fin d → ℝ)
    (_v : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) (_x : EuclideanSpace ℝ (Fin d)) : Fin d → ℝ := 0

/-- Evaluation formula `vQDeg2P ρtilde v x = 0`. -/
@[simp]
theorem vQDeg2P_apply {d : ℕ} {ι : Type*} (ρtilde : EuclideanSpace ℝ (Fin d) → ι → Fin d → ℝ)
    (v : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    vQDeg2P ρtilde v x = 0 := by rfl

/-- Nilpotency `Q̌² = 0` on degree-1 functions `U^α(x) ξ_α`. -/
@[simp]
theorem vQ_sq_deg1 {d : ℕ} {ι : Type*} [Fintype ι]
    (ρtilde : EuclideanSpace ℝ (Fin d) → ι → Fin d → ℝ)
    (U : EuclideanSpace ℝ (Fin d) → ι → ℝ) : vQDeg2P ρtilde (vQDeg1 ρtilde U) = 0 := by rfl

/-- Nilpotency `Q̌² = 0` on degree-2 quadratic Grassmann functions `1/2 M^{αβ}(x) ξ_α ξ_β` for
skew-symmetric `M`. -/
theorem vQ_sq_quadXi {d : ℕ} {ι : Type*} [Fintype ι]
    (ρtilde : EuclideanSpace ℝ (Fin d) → ι → Fin d → ℝ)
    (M : EuclideanSpace ℝ (Fin d) → Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (p : Fin d → ℝ) (hM : (M x)ᵀ = -M x) :
    ∑ α : ι, ∑ β : ι,
      (∑ i : Fin d, ρtilde x α i * p i) * (∑ j : Fin d, ρtilde x β j * p j) * M x α β = 0 := by
  let w : ι → ℝ := fun α ↦ ∑ i : Fin d, ρtilde x α i * p i
  have hswap : (∑ α : ι, ∑ β : ι, w α * w β * M x α β) =
      -(∑ α : ι, ∑ β : ι, w α * w β * M x α β) := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    have hskew : M x β α = -M x α β := by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hM α) β
    rw [hskew]; ring
  linarith

/-- Mixed `(dp_i ∧ dξ_β)` exterior-derivative coefficient of `ι_{Q̌} ω_0`. -/
def vQContractionMixedExtDeriv {d : ℕ}
    (ρtilde : EuclideanSpace ℝ (Fin d) → (Fin d ⊕ Fin d) → Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) (β : Fin d ⊕ Fin d) : ℝ :=
  (splitPairingMatrix d *ᵥ fun α ↦ ρtilde x α i) β

/-- Non-Hamiltonian obstruction for `Q̌`: the `(dp_i ∧ dξ_β)` exterior-derivative components of
`ι_{Q̌} ω_0` vanish if and only if `ρtilde x = 0`, so `Q̌` fails to be Hamiltonian whenever
`ρtilde x ≠ 0`. -/
theorem vQ_closed_contraction_iff_eq_zero {d : ℕ}
    (ρtilde : EuclideanSpace ℝ (Fin d) → (Fin d ⊕ Fin d) → Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (∀ (i : Fin d) (β : Fin d ⊕ Fin d), vQContractionMixedExtDeriv ρtilde x i β = 0) ↔
      ρtilde x = 0 := by
  refine ⟨fun h ↦ ?_, fun h i β ↦ ?_⟩
  · ext α i
    have hvec : splitPairingMatrix d *ᵥ (fun γ ↦ ρtilde x γ i) = 0 := funext (h i)
    have hmul := congr_fun (congrArg (splitPairingMatrix d *ᵥ ·) hvec) α
    rw [mulVec_mulVec, splitPairingMatrix_mul_self, one_mulVec, mulVec_zero] at hmul
    rw [Pi.zero_apply, Pi.zero_apply]; simpa using hmul
  · change (splitPairingMatrix d *ᵥ fun α ↦ ρtilde x α i) β = 0
    rw [h]; change (splitPairingMatrix d *ᵥ 0) β = 0; rw [mulVec_zero]; rfl

/-- Antisymmetrized derived bracket `{Q̌ U, V}_0 - {Q̌ V, U}_0 = ⟦U, V⟧` reproducing
`coordGenLieBracket`. -/
theorem vQ_derivedBracket_antisymm_eq_coordGenLieBracket {d : ℕ} {ι : Type*} [Fintype ι]
    (ρtilde : EuclideanSpace ℝ (Fin d) → ι → Fin d → ℝ)
    (U V : EuclideanSpace ℝ (Fin d) → ι → ℝ) (x : EuclideanSpace ℝ (Fin d)) (α : ι) :
    canonicalMomentumBracket (vQDeg1 ρtilde U) V x α -
        canonicalMomentumBracket (vQDeg1 ρtilde V) U x α =
      coordGenLieBracket (vQDeg1 ρtilde) U V x α := by
  change (∑ i, vQDeg1 ρtilde U x i * _) - ∑ i, vQDeg1 ρtilde V x i * _ = _
  rw [coordGenLieBracket_def, Finset.sum_sub_distrib]

/-- `Q̌`-closure criterion: `vQDeg1 ρtilde Υ = 0` holds iff `Υ` lies pointwise in `ker ρ`. -/
theorem vQDeg1_eq_zero_iff {d : ℕ} {ι : Type*} [Fintype ι]
    (ρtilde : EuclideanSpace ℝ (Fin d) → ι → Fin d → ℝ)
    (Υ : EuclideanSpace ℝ (Fin d) → ι → ℝ) :
    vQDeg1 ρtilde Υ = 0 ↔ ∀ (x : EuclideanSpace ℝ (Fin d)) (i : Fin d),
      (∑ α : ι, ρtilde x α i * Υ x α) = 0 := by simp [funext_iff, vQDeg1_def]

/-- `Q̌`-closure of cotangent-graph sections `Υ = (-(G⁻¹ + Π) ς, ς)` in `ker ρ`. -/
theorem vQDeg1_kerAnchorCotangentGraph_eq_zero {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (ς : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) :
    vQDeg1 (fun x α i ↦ match α with | Sum.inl k => if k = i then 1 else 0 | Sum.inr j => A x j i)
      (fun x ↦ Sum.elim (fun k ↦ -∑ j : Fin d, A x j k * ς x j) (ς x)) = 0 := by
  ext x i; rw [vQDeg1_def, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Pi.zero_apply]; ring

end HolonomicGenLieAndVQ
end GeneralizedLieAndNilpotentVQ

/-! ### 4. Anchor differential `d_ρ`, soldering form, torsion, and Proposition 4.4 (§4.1) -/

section AnchorDifferentialTorsionAndProp44
variable {E H M Γ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [AddCommGroup Γ] [Module C^∞⟮I, M; ℝ⟯ Γ]

/-- Degree-0 anchor differential `d_ρ f : Γ →ₗ[C^∞(M)] C^∞(M)` sending `U` to `ρ(U) f`. -/
def dRho0 (anchor : Γ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (f : C^∞⟮I, M; ℝ⟯) : Γ →ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯ where
  toFun U := anchorDeriv anchor U f
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

/-- Evaluation formula for `dRho0`. -/
@[simp]
theorem dRho0_apply (anchor : Γ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (f : C^∞⟮I, M; ℝ⟯) (U : Γ) : dRho0 anchor f U = anchorDeriv anchor U f := by rfl

/-- Section-valued lift `g_E⁻¹(d_ρ f) : Γ` associated with a pairing equivalence `Φ`. -/
def dRho0Lift (Φ : Γ ≃ₗ[C^∞⟮I, M; ℝ⟯] (Γ →ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯))
    (anchor : Γ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (f : C^∞⟮I, M; ℝ⟯) : Γ := Φ.symm (dRho0 anchor f)

/-- Contracted characterization `⟨dRho0Lift Φ anchor f, e⟩ = ρ(e) f`. -/
@[simp]
theorem dRho0Lift_pairing (Φ : Γ ≃ₗ[C^∞⟮I, M; ℝ⟯] (Γ →ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯))
    (anchor : Γ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (f : C^∞⟮I, M; ℝ⟯) (e : Γ) : Φ (dRho0Lift Φ anchor f) e = anchorDeriv anchor e f := by
  change Φ (Φ.symm (dRho0 anchor f)) e = _; rw [Φ.apply_symm_apply, dRho0_apply]

section DRhoHigher
variable [Module ℝ Γ]

/-- Degree-1 anchor differential `(d_ρ ψ)(U, V) = ρ(U)(ψ V) - ρ(V)(ψ U) - ψ ⟦U, V⟧`. -/
def dRho1 (anchor : Γ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (genLie : GeneralizedLieBracket anchor) (ψ : Γ →ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯) :
    Γ →ₗ[C^∞⟮I, M; ℝ⟯] Γ →ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯ :=
  LinearMap.mk₂ C^∞⟮I, M; ℝ⟯
    (fun U V ↦ anchorDeriv anchor U (ψ V) - anchorDeriv anchor V (ψ U) - ψ (genLie.bracket U V))
    (fun _ _ _ ↦ by simp; abel)
    (fun f U V ↦ by
      rw [(anchorDeriv anchor).map_smul, smul_apply, ψ.map_smul, smul_eq_mul, smul_eq_mul,
        Derivation.leibniz, genLie.leibniz_left, ψ.map_add, ψ.map_smul, ψ.map_smul]
      ext x
      simp only [smul_eq_mul, ContMDiffMap.coe_add, ContMDiffMap.coe_sub, ContMDiffMap.coe_mul,
        ContMDiffMap.coe_neg, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply]; ring)
    (fun _ _ _ ↦ by simp; abel)
    (fun f U V ↦ by
      rw [ψ.map_smul, smul_eq_mul, Derivation.leibniz, (anchorDeriv anchor).map_smul,
        smul_apply, genLie.leibniz_right, ψ.map_add, ψ.map_smul, ψ.map_smul]
      ext x
      simp only [smul_eq_mul, ContMDiffMap.coe_add, ContMDiffMap.coe_sub, ContMDiffMap.coe_mul,
        Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; ring)

/-- Evaluation formula for `dRho1`. -/
@[simp]
theorem dRho1_apply (anchor : Γ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (genLie : GeneralizedLieBracket anchor) (ψ : Γ →ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯) (U V : Γ) :
    dRho1 anchor genLie ψ U V =
      anchorDeriv anchor U (ψ V) - anchorDeriv anchor V (ψ U) - ψ (genLie.bracket U V) := by rfl

/-- Skew-symmetry `(d_ρ ψ)(U, V) = -(d_ρ ψ)(V, U)` of `dRho1`. -/
theorem dRho1_skew (anchor : Γ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (genLie : GeneralizedLieBracket anchor) (ψ : Γ →ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯) (U V : Γ) :
    dRho1 anchor genLie ψ U V = -dRho1 anchor genLie ψ V U := by
  rw [dRho1_apply, dRho1_apply, genLie.skew U V, ψ.map_neg]; abel

/-- Degree-2 anchor differential `d_ρ η` on a `C^∞(M)`-bilinear 2-cochain `η`. -/
def dRho2 (anchor : Γ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (genLie : GeneralizedLieBracket anchor)
    (η : Γ →ₗ[C^∞⟮I, M; ℝ⟯] Γ →ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯) (U V W : Γ) : C^∞⟮I, M; ℝ⟯ :=
  anchorDeriv anchor U (η V W) - anchorDeriv anchor V (η U W) + anchorDeriv anchor W (η U V) -
    η (genLie.bracket U V) W + η (genLie.bracket U W) V - η (genLie.bracket V W) U

/-- Unfolding formula for `dRho2`. -/
theorem dRho2_def (anchor : Γ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (genLie : GeneralizedLieBracket anchor)
    (η : Γ →ₗ[C^∞⟮I, M; ℝ⟯] Γ →ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯) (U V W : Γ) :
    dRho2 anchor genLie η U V W =
      anchorDeriv anchor U (η V W) - anchorDeriv anchor V (η U W) +
        anchorDeriv anchor W (η U V) - η (genLie.bracket U V) W +
        η (genLie.bracket U W) V - η (genLie.bracket V W) U := by rfl

/-- Skew-symmetry of `dRho2` in its first two slots whenever `η` is skew-symmetric. -/
theorem dRho2_swap_first_two_of_skew
    (anchor : Γ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (genLie : GeneralizedLieBracket anchor)
    (η : Γ →ₗ[C^∞⟮I, M; ℝ⟯] Γ →ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯)
    (hη : ∀ X Y : Γ, η X Y = -η Y X) (U V W : Γ) :
    dRho2 anchor genLie η V U W = -dRho2 anchor genLie η U V W := by
  rw [dRho2_def, dRho2_def, hη V U, map_neg, genLie.skew V U, η.map_neg, LinearMap.neg_apply]; abel

/-- Right `C^∞(M)`-linearity of `dRho2` in its third slot whenever `η` is skew-symmetric. -/
theorem dRho2_smul_right_of_skew
    (anchor : Γ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (genLie : GeneralizedLieBracket anchor)
    (η : Γ →ₗ[C^∞⟮I, M; ℝ⟯] Γ →ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯)
    (hη : ∀ X Y : Γ, η X Y = -η Y X) (f : C^∞⟮I, M; ℝ⟯) (U V W : Γ) :
    dRho2 anchor genLie η U V (f • W) = f * dRho2 anchor genLie η U V W := by
  rw [dRho2_def, dRho2_def, (η V).map_smul, (η U).map_smul, (anchorDeriv anchor).map_smul,
    smul_apply, (η (genLie.bracket U V)).map_smul, smul_eq_mul, smul_eq_mul,
    Derivation.leibniz, Derivation.leibniz, genLie.leibniz_right, genLie.leibniz_right,
    η.map_add, η.map_add, LinearMap.add_apply, LinearMap.add_apply, η.map_smul, η.map_smul,
    η.map_smul, η.map_smul, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, hη W V, hη W U]
  ext x
  simp only [smul_eq_mul, ContMDiffMap.coe_add, ContMDiffMap.coe_sub, ContMDiffMap.coe_mul,
    ContMDiffMap.coe_neg, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply]; ring

/-- Exact curvature defect `(d_ρ (d_ρ f))(U, V) = ρ(U)(ρ(V) f) - ρ(V)(ρ(U) f) - ρ(⟦U, V⟧) f`. -/
theorem dRho1_dRho0_apply (anchor : Γ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (genLie : GeneralizedLieBracket anchor) (f : C^∞⟮I, M; ℝ⟯) (U V : Γ) :
    dRho1 anchor genLie (dRho0 anchor f) U V =
      anchorDeriv anchor U (anchorDeriv anchor V f) -
        anchorDeriv anchor V (anchorDeriv anchor U f) -
        anchorDeriv anchor (genLie.bracket U V) f := by
  rw [dRho1_apply anchor genLie]; rfl

/-- Sharp characterization of `d_ρ² = 0` on `Ω⁰(E)`: `dRho1 ∘ dRho0 = 0` holds for all
`f ∈ C^∞(M)` iff `anchorDeriv anchor` intertwines `genLie.bracket` with the derivation
commutator. -/
theorem dRho1_dRho0_eq_zero_iff
    (anchor : Γ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (genLie : GeneralizedLieBracket anchor) :
    (∀ f : C^∞⟮I, M; ℝ⟯, dRho1 anchor genLie (dRho0 anchor f) = 0) ↔
      ∀ U V : Γ, anchorDeriv anchor (genLie.bracket U V) =
        ⁅anchorDeriv anchor U, anchorDeriv anchor V⁆ := by
  refine ⟨fun h U V ↦ ?_, fun h f ↦ ?_⟩
  · ext f x
    have hf := congrArg (fun η ↦ η U V x) (h f)
    simp only [dRho1_dRho0_apply, LinearMap.zero_apply, ContMDiffMap.coe_sub,
      ContMDiffMap.coe_zero, Pi.sub_apply, Pi.zero_apply, Derivation.commutator_apply] at hf ⊢
    linarith
  · ext U V x; rw [dRho1_dRho0_apply, h U V, Derivation.commutator_apply, sub_self]; rfl

/-- Nilpotency `d_ρ² = 0` on 1-cochains `ψ` whenever `anchor` is a bracket homomorphism and
`genLie` satisfies the Jacobi identity. -/
theorem dRho2_dRho1_eq_zero
    (anchor : Γ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (genLie : GeneralizedLieBracket anchor)
    (h_hom : ∀ X Y : Γ,
      anchorDeriv anchor (genLie.bracket X Y) = ⁅anchorDeriv anchor X, anchorDeriv anchor Y⁆)
    (h_jac : ∀ U V W : Γ,
      genLie.bracket U (genLie.bracket V W) + genLie.bracket V (genLie.bracket W U) +
        genLie.bracket W (genLie.bracket U V) = 0)
    (ψ : Γ →ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯) (U V W : Γ) :
    dRho2 anchor genLie (dRho1 anchor genLie ψ) U V W = 0 := by
  have hjacψ : ψ (genLie.bracket U (genLie.bracket V W)) +
      ψ (genLie.bracket V (genLie.bracket W U)) +
      ψ (genLie.bracket W (genLie.bracket U V)) = 0 := by
    rw [← map_add, ← map_add, h_jac U V W, map_zero]
  have hUW : ψ (genLie.bracket V (genLie.bracket U W)) =
      -ψ (genLie.bracket V (genLie.bracket W U)) := by
    rw [genLie.skew U W, map_neg, map_neg]
  rw [dRho2_def]
  simp only [dRho1_apply, map_sub, h_hom U V, h_hom U W, h_hom V W, Derivation.commutator_apply,
    genLie.skew (genLie.bracket U V) W, genLie.skew (genLie.bracket U W) V,
    genLie.skew (genLie.bracket V W) U, ψ.map_neg]
  rw [hUW]
  ext x
  have hx := congrArg (· x) hjacψ
  simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_sub, ContMDiffMap.coe_neg,
    ContMDiffMap.coe_zero, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply] at hx ⊢
  linarith

/-- On a faithful `C^∞(M)`-module, global Jacobi on `genLie` forces `anchorDeriv anchor` to be
a bracket homomorphism (`Jac(U, V, f•W) - f•Jac(U, V, W) = ([ρ(U),ρ(V)] - ρ(⟦U,V⟧))(f)•W`). -/
theorem GeneralizedLieBracket.anchorDeriv_bracket_of_jacobi
    (anchor : Γ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (genLie : GeneralizedLieBracket anchor)
    (h_faith : ∀ f : C^∞⟮I, M; ℝ⟯, (∀ W : Γ, f • W = 0) → f = 0)
    (h_jac : ∀ U V W : Γ, genLie.bracket U (genLie.bracket V W) +
      genLie.bracket V (genLie.bracket W U) + genLie.bracket W (genLie.bracket U V) = 0)
    (U V : Γ) :
    anchorDeriv anchor (genLie.bracket U V) = ⁅anchorDeriv anchor U, anchorDeriv anchor V⁆ := by
  refine Derivation.ext fun f ↦ ?_
  have hdiff : anchorDeriv anchor U (anchorDeriv anchor V f) -
      anchorDeriv anchor V (anchorDeriv anchor U f) -
      anchorDeriv anchor (genLie.bracket U V) f = 0 := by
    refine h_faith _ fun W ↦ ?_
    have h1 := h_jac U V (f • W)
    have h2 : f • (genLie.bracket U (genLie.bracket V W) +
        genLie.bracket V (genLie.bracket W U) + genLie.bracket W (genLie.bracket U V)) = 0 := by
      rw [h_jac U V W, smul_zero]
    have ht1 : genLie.bracket U (genLie.bracket V (f • W)) =
        anchorDeriv anchor U (anchorDeriv anchor V f) • W +
          anchorDeriv anchor V f • genLie.bracket U W +
          anchorDeriv anchor U f • genLie.bracket V W +
          f • genLie.bracket U (genLie.bracket V W) := by
      rw [genLie.leibniz_right V W f, map_add, genLie.leibniz_right U W,
        genLie.leibniz_right U (genLie.bracket V W) f]
      abel
    have ht2 : genLie.bracket V (genLie.bracket (f • W) U) =
        -(anchorDeriv anchor V (anchorDeriv anchor U f) • W) -
          anchorDeriv anchor U f • genLie.bracket V W -
          anchorDeriv anchor V f • genLie.bracket U W +
          f • genLie.bracket V (genLie.bracket W U) := by
      rw [genLie.leibniz_left f W U, map_add, genLie.leibniz_right V W,
        genLie.leibniz_right V (genLie.bracket W U) f, map_neg, neg_smul, neg_smul,
        genLie.skew W U, smul_neg]
      abel
    have ht3 : genLie.bracket (f • W) (genLie.bracket U V) =
        -(anchorDeriv anchor (genLie.bracket U V) f • W) +
          f • genLie.bracket W (genLie.bracket U V) := by
      rw [genLie.leibniz_left f W (genLie.bracket U V), neg_smul]
    have hcomb : (anchorDeriv anchor U (anchorDeriv anchor V f) -
          anchorDeriv anchor V (anchorDeriv anchor U f) -
          anchorDeriv anchor (genLie.bracket U V) f) • W =
        (genLie.bracket U (genLie.bracket V (f • W)) +
          genLie.bracket V (genLie.bracket (f • W) U) +
          genLie.bracket (f • W) (genLie.bracket U V)) -
        f • (genLie.bracket U (genLie.bracket V W) +
          genLie.bracket V (genLie.bracket W U) +
          genLie.bracket W (genLie.bracket U V)) := by
      rw [sub_smul, sub_smul, ht1, ht2, ht3, smul_add, smul_add]
      abel
    rw [hcomb, h1, h2, sub_self]
  have h0 : anchorDeriv anchor (genLie.bracket U V) f =
      anchorDeriv anchor U (anchorDeriv anchor V f) -
        anchorDeriv anchor V (anchorDeriv anchor U f) :=
    (sub_eq_zero.mp hdiff).symm
  rw [h0, Derivation.commutator_apply]

/-- **Definition 4.2** (line 487): on a faithful `C^∞(M)`-module, global Jacobi
on `genLie` implies `d_ρ¹ ∘ d_ρ⁰ = 0` unconditionally. -/
theorem dRho1_dRho0_eq_zero_of_jacobi
    (anchor : Γ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (genLie : GeneralizedLieBracket anchor)
    (h_faith : ∀ f : C^∞⟮I, M; ℝ⟯, (∀ W : Γ, f • W = 0) → f = 0)
    (h_jac : ∀ U V W : Γ, genLie.bracket U (genLie.bracket V W) +
      genLie.bracket V (genLie.bracket W U) + genLie.bracket W (genLie.bracket U V) = 0)
    (f : C^∞⟮I, M; ℝ⟯) : dRho1 anchor genLie (dRho0 anchor f) = 0 :=
  (dRho1_dRho0_eq_zero_iff anchor genLie).mpr
    (genLie.anchorDeriv_bracket_of_jacobi anchor h_faith h_jac) f

/-- **Definition 4.2** (line 487): on a faithful `C^∞(M)`-module, global Jacobi
on `genLie` implies `d_ρ² ∘ d_ρ¹ = 0` unconditionally. -/
theorem dRho2_dRho1_eq_zero_of_jacobi
    (anchor : Γ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (genLie : GeneralizedLieBracket anchor)
    (h_faith : ∀ f : C^∞⟮I, M; ℝ⟯, (∀ W : Γ, f • W = 0) → f = 0)
    (h_jac : ∀ U V W : Γ, genLie.bracket U (genLie.bracket V W) +
      genLie.bracket V (genLie.bracket W U) + genLie.bracket W (genLie.bracket U V) = 0)
    (ψ : Γ →ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯) (U V W : Γ) :
    dRho2 anchor genLie (dRho1 anchor genLie ψ) U V W = 0 :=
  dRho2_dRho1_eq_zero anchor genLie
    (genLie.anchorDeriv_bracket_of_jacobi anchor h_faith h_jac) h_jac ψ U V W

/-- Soldering-form recovery identity
`ς_α(⟦U, V⟧) = ρ(U)(ς_α V) - ρ(V)(ς_α U) - (d_ρ ς_α)(U, V)`. -/
theorem soldering_bracket_eq
    (anchor : Γ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (genLie : GeneralizedLieBracket anchor) (ς_α : Γ →ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯) (U V : Γ) :
    ς_α (genLie.bracket U V) =
      anchorDeriv anchor U (ς_α V) - anchorDeriv anchor V (ς_α U) -
        dRho1 anchor genLie ς_α U V := by rw [dRho1_apply anchor genLie]; abel

/-- When `dRho1 anchor genLie ς_α = 0`, `ς_α(⟦U, V⟧) = ρ(U)(ς_α V) - ρ(V)(ς_α U)`. -/
theorem soldering_bracket_of_dRho1_eq_zero
    (anchor : Γ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (genLie : GeneralizedLieBracket anchor) (ς_α : Γ →ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯)
    (hς : dRho1 anchor genLie ς_α = 0) (U V : Γ) :
    ς_α (genLie.bracket U V) = anchorDeriv anchor U (ς_α V) - anchorDeriv anchor V (ς_α U) := by
  rw [soldering_bracket_eq anchor genLie ς_α U V, hς, LinearMap.zero_apply, LinearMap.zero_apply,
    sub_zero]

/-- Vanishing of `d_ρ` on the holonomic coordinate soldering functionals `U ↦ U^α`. -/
theorem coordSoldering_dRho1_eq_zero {d : ℕ} {ι : Type*}
    (ρ : (EuclideanSpace ℝ (Fin d) → ι → ℝ) → EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (U V : EuclideanSpace ℝ (Fin d) → ι → ℝ) (x : EuclideanSpace ℝ (Fin d)) (α : ι) :
    (∑ i : Fin d, ρ U x i * coordDeriv i (fun y ↦ V y α) x) -
      (∑ i : Fin d, ρ V x i * coordDeriv i (fun y ↦ U y α) x) -
      coordGenLieBracket ρ U V x α = 0 := by
  rw [coordGenLieBracket_def, Finset.sum_sub_distrib, sub_self]

section TorsionTensoriality
variable [SMulCommClass ℝ C^∞⟮I, M; ℝ⟯ Γ]
  {anchor : Γ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}

/-- Skew-symmetry `T(U, V) = -T(V, U)` of `generalizedTorsion`. -/
theorem generalizedTorsion_skew (conn : AnchoredConnection anchor)
    (genLie : GeneralizedLieBracket anchor) (U V : Γ) :
    generalizedTorsion conn genLie U V = -generalizedTorsion conn genLie V U := by
  rw [generalizedTorsion_apply conn genLie, generalizedTorsion_apply conn genLie,
    genLie.skew U V]; abel

/-- Vanishing diagonal `T(U, U) = 0` of `generalizedTorsion`. -/
theorem generalizedTorsion_self (conn : AnchoredConnection anchor)
    (genLie : GeneralizedLieBracket anchor) (U : Γ) :
    generalizedTorsion conn genLie U U = 0 := by
  rw [generalizedTorsion_apply conn genLie, genLie.self_eq_zero, sub_self, sub_zero]

/-- Right `C^∞(M)`-tensoriality `T(U, f • V) = f • T(U, V)` of `generalizedTorsion`. -/
theorem generalizedTorsion_smul_right (conn : AnchoredConnection anchor)
    (genLie : GeneralizedLieBracket anchor) (U V : Γ) (f : C^∞⟮I, M; ℝ⟯) :
    generalizedTorsion conn genLie U (f • V) = f • generalizedTorsion conn genLie U V := by
  rw [generalizedTorsion_apply, generalizedTorsion_apply, conn.leibniz U V f,
    conn.covDeriv.map_smul, LinearMap.smul_apply, genLie.leibniz_right U V f, smul_sub, smul_sub]
  abel

/-- Left `C^∞(M)`-tensoriality `T(f • U, V) = f • T(U, V)` of `generalizedTorsion`. -/
theorem generalizedTorsion_smul_left (conn : AnchoredConnection anchor)
    (genLie : GeneralizedLieBracket anchor) (f : C^∞⟮I, M; ℝ⟯) (U V : Γ) :
    generalizedTorsion conn genLie (f • U) V = f • generalizedTorsion conn genLie U V := by
  rw [generalizedTorsion_skew conn genLie (f • U) V, generalizedTorsion_smul_right,
    ← smul_neg, ← generalizedTorsion_skew]

/-- `generalizedTorsion` bundled as a `C^∞(M)`-bilinear tensor `Γ →ₗ[C^∞(M)] Γ →ₗ[C^∞(M)] Γ`. -/
def generalizedTorsionBilinear (conn : AnchoredConnection anchor)
    (genLie : GeneralizedLieBracket anchor) : Γ →ₗ[C^∞⟮I, M; ℝ⟯] Γ →ₗ[C^∞⟮I, M; ℝ⟯] Γ :=
  LinearMap.mk₂ C^∞⟮I, M; ℝ⟯ (generalizedTorsion conn genLie)
    (fun _ _ _ ↦ by simp [generalizedTorsion_apply]; abel)
    (fun f U V ↦ generalizedTorsion_smul_left conn genLie f U V)
    (fun _ _ _ ↦ by simp [generalizedTorsion_apply]; abel)
    (fun f U V ↦ generalizedTorsion_smul_right conn genLie U V f)

/-- Evaluation formula for `generalizedTorsionBilinear`. -/
@[simp]
theorem generalizedTorsionBilinear_apply (conn : AnchoredConnection anchor)
    (genLie : GeneralizedLieBracket anchor) (U V : Γ) :
    generalizedTorsionBilinear conn genLie U V = generalizedTorsion conn genLie U V := by rfl

/-- Converse link of Proposition 4.4: for any metric-compatible `AnchoredConnection` with
`⟨T(U, V), V⟩ = 0`, any bracket related by `⟨[U, V] - ⟦U, V⟧, W⟩ = ⟨∇_W U, V⟩` obeys both Courant
pairing axioms. -/
theorem preCourant_axioms_of_metric_skewTorsion
    (pairing : Γ →ₗ[C^∞⟮I, M; ℝ⟯] Γ →ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯)
    (hpair_symm : ∀ X Y : Γ, pairing X Y = pairing Y X) (bracket : Γ →ₗ[ℝ] Γ →ₗ[ℝ] Γ)
    (genLie : GeneralizedLieBracket anchor) (conn : AnchoredConnection anchor)
    (hmetric : conn.IsMetricCompatible pairing)
    (htors : ∀ U V : Γ, pairing (generalizedTorsion conn genLie U V) V = 0)
    (hrel : ∀ W U V : Γ, pairing (bracket U V - genLie.bracket U V) W =
      pairing (conn.covDeriv W U) V) (U V : Γ) :
    (2⁻¹ : ℝ) • anchorDeriv anchor U (pairing V V) = pairing (bracket U V) V ∧
      (2⁻¹ : ℝ) • anchorDeriv anchor U (pairing V V) = pairing (bracket V V) U := by
  have hm := (AnchoredConnection.isMetricCompatible_iff conn pairing).mp hmetric U V V
  rw [hpair_symm V (conn.covDeriv U V)] at hm
  have hdiag : (2⁻¹ : ℝ) • anchorDeriv anchor U (pairing V V) = pairing (conn.covDeriv U V) V := by
    ext x; have hx := congrArg (· x) hm
    simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at hx ⊢; linarith
  refine ⟨?_, ?_⟩
  · have h1 := hrel V U V; have ht := htors U V
    rw [generalizedTorsion_apply, pairing.map_sub, pairing.map_sub, LinearMap.sub_apply,
      LinearMap.sub_apply] at ht
    rw [pairing.map_sub, LinearMap.sub_apply] at h1
    rw [hdiag]; ext x
    have hx1 := congrArg (· x) h1; have hxt := congrArg (· x) ht
    simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_zero, Pi.sub_apply, Pi.zero_apply]
      at hx1 hxt ⊢; linarith
  · have h2 := hrel U V V; rw [genLie.self_eq_zero, sub_zero] at h2; rw [hdiag, ← h2]

end TorsionTensoriality

section ExtractedConnectionPairing
variable [IsScalarTower ℝ C^∞⟮I, M; ℝ⟯ Γ]

/-- Pairing-level extracted covariant-derivative functional
`⟨∇_W U, V⟩ := ⟨[U, V] - ⟦U, V⟧, W⟩`. -/
def extractedConnPairing (pca : PreCourantAlgebroid I M Γ)
    (genLie : GeneralizedLieBracket pca.anchor) (W U V : Γ) : C^∞⟮I, M; ℝ⟯ :=
  pca.pairing (pca.bracket U V - genLie.bracket U V) W

/-- Unfolding formula for `extractedConnPairing`. -/
theorem extractedConnPairing_def (pca : PreCourantAlgebroid I M Γ)
    (genLie : GeneralizedLieBracket pca.anchor) (W U V : Γ) :
    extractedConnPairing pca genLie W U V =
      pca.pairing (pca.bracket U V - genLie.bracket U V) W := by rfl

/-- Tensoriality (`C^∞(M)`-linearity) of `extractedConnPairing` in the direction `W`. -/
theorem extractedConnPairing_smul_dir (pca : PreCourantAlgebroid I M Γ)
    (genLie : GeneralizedLieBracket pca.anchor) (f : C^∞⟮I, M; ℝ⟯) (W U V : Γ) :
    extractedConnPairing pca genLie (f • W) U V =
      f * extractedConnPairing pca genLie W U V := by
  rw [extractedConnPairing_def pca genLie, extractedConnPairing_def pca genLie,
    map_smul, smul_eq_mul]

/-- Tensoriality (`C^∞(M)`-linearity) of `extractedConnPairing` in the test slot `V`. -/
theorem extractedConnPairing_smul_right (pca : PreCourantAlgebroid I M Γ)
    (genLie : GeneralizedLieBracket pca.anchor) (f : C^∞⟮I, M; ℝ⟯) (W U V : Γ) :
    extractedConnPairing pca genLie W U (f • V) =
      f * extractedConnPairing pca genLie W U V := by
  have hdiff : pca.bracket U (f • V) - genLie.bracket U (f • V) =
      f • (pca.bracket U V - genLie.bracket U V) := by
    rw [pca.leibniz_right, genLie.leibniz_right, smul_sub]; abel
  rw [extractedConnPairing_def, extractedConnPairing_def, hdiff, pca.pairing.map_smul,
    LinearMap.smul_apply, smul_eq_mul]

/-- Anchored Leibniz rule of `extractedConnPairing` in the differentiated section `U`:
`⟨∇_W (f • U), V⟩ = (ρ(W) f) * ⟨U, V⟩ + f * ⟨∇_W U, V⟩`. -/
theorem extractedConnPairing_smul_left (pca : PreCourantAlgebroid I M Γ)
    (genLie : GeneralizedLieBracket pca.anchor) (f : C^∞⟮I, M; ℝ⟯) (W U V : Γ) :
    extractedConnPairing pca genLie W (f • U) V =
      anchorDeriv pca.anchor W f * pca.pairing U V +
        f * extractedConnPairing pca genLie W U V := by
  rw [extractedConnPairing_def, extractedConnPairing_def, pca.pairing.map_sub, pca.pairing.map_sub,
    LinearMap.sub_apply, LinearMap.sub_apply, pca.pairing_smul_left, genLie.leibniz_left,
    pca.pairing.map_add, pca.pairing.map_smul, pca.pairing.map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
  ext x
  simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_sub, ContMDiffMap.coe_mul,
    ContMDiffMap.coe_neg, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply]; ring

/-- Metric compatibility of `extractedConnPairing`:
`ρ(W) ⟨U, V⟩ = ⟨∇_W U, V⟩ + ⟨U, ∇_W V⟩`. -/
theorem extractedConnPairing_metric_compat (pca : PreCourantAlgebroid I M Γ)
    (genLie : GeneralizedLieBracket pca.anchor) (W U V : Γ) :
    anchorDeriv pca.anchor W (pca.pairing U V) =
      extractedConnPairing pca genLie W U V + extractedConnPairing pca genLie W V U := by
  rw [extractedConnPairing_def, extractedConnPairing_def, ← LinearMap.add_apply,
    ← pca.pairing.map_add, pca.pairing_add_swap W U V]
  congr 2; rw [genLie.skew V U]; abel

private def extractedConnPairingLinear (pca : PreCourantAlgebroid I M Γ)
    (genLie : GeneralizedLieBracket pca.anchor) (W U : Γ) : Γ →ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯ where
  toFun V := extractedConnPairing pca genLie W U V
  map_add' V₁ V₂ := by
    rw [extractedConnPairing_def, extractedConnPairing_def, extractedConnPairing_def, map_add,
      map_add, ← sub_add_sub_comm, pca.pairing.map_add, LinearMap.add_apply]
  map_smul' f V := by simpa [smul_eq_mul] using extractedConnPairing_smul_right pca genLie f W U V

section ExtractedConnectionLift
variable [SMulCommClass ℝ C^∞⟮I, M; ℝ⟯ Γ]

/-- Any `AnchoredConnection` representing `extractedConnPairing` is metric-compatible. -/
theorem AnchoredConnection.isMetricCompatible_of_eq_extractedConnPairing
    (pca : PreCourantAlgebroid I M Γ) (genLie : GeneralizedLieBracket pca.anchor)
    (conn : AnchoredConnection pca.anchor)
    (hconn : ∀ W U V : Γ, pca.pairing (conn.covDeriv W U) V =
      extractedConnPairing pca genLie W U V) :
    conn.IsMetricCompatible pca.pairing := by
  rw [AnchoredConnection.isMetricCompatible_iff]; intro W U V
  rw [hconn W U V, pca.pairing_symm U (conn.covDeriv W V), hconn W V U,
    extractedConnPairing_metric_compat pca genLie]

/-- Total skew-symmetry diagonal identity `⟨T(U, V), V⟩ = 0` for any `AnchoredConnection`
representing `extractedConnPairing`. -/
theorem AnchoredConnection.pairing_generalizedTorsion_self_eq_zero
    (pca : PreCourantAlgebroid I M Γ) (genLie : GeneralizedLieBracket pca.anchor)
    (conn : AnchoredConnection pca.anchor)
    (hconn : ∀ W U V : Γ, pca.pairing (conn.covDeriv W U) V =
      extractedConnPairing pca genLie W U V) (U V : Γ) :
    pca.pairing (generalizedTorsion conn genLie U V) V = 0 := by
  rw [generalizedTorsion_apply conn genLie, pca.pairing.map_sub, pca.pairing.map_sub,
    LinearMap.sub_apply, LinearMap.sub_apply, hconn U V V, hconn V U V, extractedConnPairing_def,
    extractedConnPairing_def, genLie.self_eq_zero, sub_zero, pca.pairing.map_sub,
    LinearMap.sub_apply, ← pca.pairing_bracket_self U V, ← pca.pairing_adjoint_self U V]; abel

/-- Polarized total skew-symmetry `⟨T(U, V), W⟩ = -⟨T(U, W), V⟩` in the second and third slots. -/
theorem AnchoredConnection.pairing_generalizedTorsion_skew_right
    (pca : PreCourantAlgebroid I M Γ) (genLie : GeneralizedLieBracket pca.anchor)
    (conn : AnchoredConnection pca.anchor)
    (hconn : ∀ W U V : Γ, pca.pairing (conn.covDeriv W U) V =
      extractedConnPairing pca genLie W U V) (U V W : Γ) :
    pca.pairing (generalizedTorsion conn genLie U V) W =
      -pca.pairing (generalizedTorsion conn genLie U W) V := by
  have hVW := conn.pairing_generalizedTorsion_self_eq_zero pca genLie hconn U (V + W)
  have hlin : generalizedTorsion conn genLie U (V + W) =
      generalizedTorsion conn genLie U V + generalizedTorsion conn genLie U W := by
    simp only [← generalizedTorsionBilinear_apply, map_add]
  rw [hlin, pca.pairing.map_add, LinearMap.add_apply, map_add, map_add,
    conn.pairing_generalizedTorsion_self_eq_zero pca genLie hconn U V,
    conn.pairing_generalizedTorsion_self_eq_zero pca genLie hconn U W, zero_add, add_zero] at hVW
  exact eq_neg_of_add_eq_zero_left hVW

/-- Metric `AnchoredConnection` `∇̃` with totally skew-symmetric torsion canonically extracted
from `(pca, genLie)` via a non-degenerate pairing equivalence `Φ`. -/
def extractedConnection (pca : PreCourantAlgebroid I M Γ)
    (genLie : GeneralizedLieBracket pca.anchor)
    (Φ : Γ ≃ₗ[C^∞⟮I, M; ℝ⟯] (Γ →ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯))
    (hΦ : ∀ X Y : Γ, Φ X Y = pca.pairing X Y) : AnchoredConnection pca.anchor where
  covDeriv :=
    { toFun W :=
        { toFun U := Φ.symm (extractedConnPairingLinear pca genLie W U)
          map_add' U₁ U₂ := by
            apply Φ.injective; refine LinearMap.ext fun V ↦ ?_
            rw [map_add, LinearMap.add_apply, Φ.apply_symm_apply, Φ.apply_symm_apply,
              Φ.apply_symm_apply]
            change extractedConnPairing pca genLie W (U₁ + U₂) V =
              extractedConnPairing pca genLie W U₁ V + extractedConnPairing pca genLie W U₂ V
            rw [extractedConnPairing_def, extractedConnPairing_def, extractedConnPairing_def,
              LinearMap.map_add, LinearMap.add_apply, LinearMap.map_add, LinearMap.add_apply,
              ← sub_add_sub_comm, pca.pairing.map_add, LinearMap.add_apply]
          map_smul' c U := by
            apply Φ.injective; refine LinearMap.ext fun V ↦ ?_
            rw [Φ.apply_symm_apply, RingHom.id_apply,
              ← algebraMap_smul C^∞⟮I, M; ℝ⟯ c (Φ.symm (extractedConnPairingLinear pca genLie W U)),
              Φ.map_smul, algebraMap_smul, LinearMap.smul_apply, Φ.apply_symm_apply]
            change extractedConnPairing pca genLie W (c • U) V =
              c • extractedConnPairing pca genLie W U V
            rw [extractedConnPairing_def, extractedConnPairing_def, LinearMap.map_smul,
              LinearMap.smul_apply, LinearMap.map_smul, LinearMap.smul_apply, ← smul_sub,
              ← algebraMap_smul C^∞⟮I, M; ℝ⟯ c, pca.pairing.map_smul, LinearMap.smul_apply,
              algebraMap_smul] }
      map_add' W₁ W₂ := by
        refine LinearMap.ext fun U ↦ Φ.injective <| LinearMap.ext fun V ↦ ?_
        simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, map_add,
          Φ.apply_symm_apply]
        exact (pca.pairing _).map_add W₁ W₂
      map_smul' f W := by
        refine LinearMap.ext fun U ↦ Φ.injective <| LinearMap.ext fun V ↦ ?_
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Φ.apply_symm_apply,
          map_smul, RingHom.id_apply, smul_eq_mul]
        exact extractedConnPairing_smul_dir pca genLie f W U V }
  leibniz W U f := by
    apply Φ.injective; refine LinearMap.ext fun V ↦ ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Φ.apply_symm_apply, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hΦ]
    exact extractedConnPairing_smul_left pca genLie f W U V

/-- Defining pairing identity `⟨∇̃_W U, V⟩ = ⟨[U, V] - ⟦U, V⟧, W⟩` of `extractedConnection`. -/
theorem extractedConnection_pairing (pca : PreCourantAlgebroid I M Γ)
    (genLie : GeneralizedLieBracket pca.anchor)
    (Φ : Γ ≃ₗ[C^∞⟮I, M; ℝ⟯] (Γ →ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯))
    (hΦ : ∀ X Y : Γ, Φ X Y = pca.pairing X Y) (W U V : Γ) :
    pca.pairing ((extractedConnection pca genLie Φ hΦ).covDeriv W U) V =
      extractedConnPairing pca genLie W U V := by
  rw [← hΦ]; change Φ (Φ.symm (extractedConnPairingLinear pca genLie W U)) V = _
  rw [Φ.apply_symm_apply]; rfl

/-- Metric compatibility of `extractedConnection` with respect to `pca.pairing`. -/
theorem extractedConnection_isMetricCompatible (pca : PreCourantAlgebroid I M Γ)
    (genLie : GeneralizedLieBracket pca.anchor)
    (Φ : Γ ≃ₗ[C^∞⟮I, M; ℝ⟯] (Γ →ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯))
    (hΦ : ∀ X Y : Γ, Φ X Y = pca.pairing X Y) :
    (extractedConnection pca genLie Φ hΦ).IsMetricCompatible pca.pairing :=
  AnchoredConnection.isMetricCompatible_of_eq_extractedConnPairing pca genLie _
    (extractedConnection_pairing pca genLie Φ hΦ)

/-- Vanishing diagonal torsion pairing `⟨T(U, V), V⟩ = 0` for `extractedConnection`. -/
theorem extractedConnection_torsion_self (pca : PreCourantAlgebroid I M Γ)
    (genLie : GeneralizedLieBracket pca.anchor)
    (Φ : Γ ≃ₗ[C^∞⟮I, M; ℝ⟯] (Γ →ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯))
    (hΦ : ∀ X Y : Γ, Φ X Y = pca.pairing X Y) (U V : Γ) :
    pca.pairing (generalizedTorsion (extractedConnection pca genLie Φ hΦ) genLie U V) V = 0 :=
  AnchoredConnection.pairing_generalizedTorsion_self_eq_zero pca genLie _
    (extractedConnection_pairing pca genLie Φ hΦ) U V

/-- Uniqueness of `extractedConnection` among `AnchoredConnection`s satisfying
`⟨∇_W U, V⟩ = ⟨[U, V] - ⟦U, V⟧, W⟩`. -/
theorem extractedConnection_unique (pca : PreCourantAlgebroid I M Γ)
    (genLie : GeneralizedLieBracket pca.anchor)
    (Φ : Γ ≃ₗ[C^∞⟮I, M; ℝ⟯] (Γ →ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯))
    (hΦ : ∀ X Y : Γ, Φ X Y = pca.pairing X Y) (conn : AnchoredConnection pca.anchor)
    (hconn : ∀ W U V : Γ, pca.pairing (conn.covDeriv W U) V =
      extractedConnPairing pca genLie W U V) :
    conn = extractedConnection pca genLie Φ hΦ := by
  have hcov : conn.covDeriv = (extractedConnection pca genLie Φ hΦ).covDeriv := by
    refine LinearMap.ext fun W ↦ LinearMap.ext fun U ↦ Φ.injective <| LinearMap.ext fun V ↦ ?_
    rw [hΦ, hconn W U V, ← extractedConnection_pairing pca genLie Φ hΦ W U V, ← hΦ]
  rcases conn with ⟨c1, l1⟩; change c1 = _ at hcov; cases hcov; rfl

/-- Torsion-shift connection formula: when a starting connection `conn₀` satisfies
`⟨[U, V], W⟩ = ⟨∇⁰_U V - ∇⁰_V U, W⟩ + ⟨∇⁰_W U, V⟩`, the extracted connection pairing equals
`⟨T⁰(U, V), W⟩ + ⟨∇⁰_W U, V⟩`. -/
theorem extractedConnPairing_eq_torsion_add_covDeriv (pca : PreCourantAlgebroid I M Γ)
    (genLie : GeneralizedLieBracket pca.anchor) (conn₀ : AnchoredConnection pca.anchor)
    (hdorf : ∀ U V W : Γ, pca.pairing (pca.bracket U V) W =
      pca.pairing (conn₀.covDeriv U V - conn₀.covDeriv V U) W +
        pca.pairing (conn₀.covDeriv W U) V) (W U V : Γ) :
    extractedConnPairing pca genLie W U V =
      pca.pairing (generalizedTorsion conn₀ genLie U V) W +
        pca.pairing (conn₀.covDeriv W U) V := by
  rw [extractedConnPairing_def pca genLie, pca.pairing.map_sub, LinearMap.sub_apply, hdorf U V W,
    generalizedTorsion_apply conn₀ genLie, pca.pairing.map_sub, pca.pairing.map_sub,
    LinearMap.sub_apply, LinearMap.sub_apply, pca.pairing.map_sub, LinearMap.sub_apply]; abel

/-- Global coordinate-free Dorfman formula: if `conn₀` represents `extractedConnPairing` and has
vanishing torsion `generalizedTorsion conn₀ genLie`, then
`⟨[U, V], W⟩ = ⟨∇⁰_U V - ∇⁰_V U, W⟩ + ⟨∇⁰_W U, V⟩`. -/
theorem dorfman_pairing_eq_covDeriv_of_torsion_zero (pca : PreCourantAlgebroid I M Γ)
    (genLie : GeneralizedLieBracket pca.anchor) (conn₀ : AnchoredConnection pca.anchor)
    (hrel : ∀ W U V : Γ, pca.pairing (conn₀.covDeriv W U) V =
      extractedConnPairing pca genLie W U V)
    (htors : ∀ U V : Γ, generalizedTorsion conn₀ genLie U V = 0) (U V W : Γ) :
    pca.pairing (pca.bracket U V) W =
      pca.pairing (conn₀.covDeriv U V - conn₀.covDeriv V U) W +
        pca.pairing (conn₀.covDeriv W U) V := by
  have ht := htors U V; rw [generalizedTorsion_apply conn₀ genLie, sub_eq_zero] at ht
  have hr := hrel W U V
  rw [extractedConnPairing_def pca genLie, ← ht, pca.pairing.map_sub, LinearMap.sub_apply] at hr
  rw [hr]; abel

end ExtractedConnectionLift
end ExtractedConnectionPairing
end DRhoHigher
end AnchorDifferentialTorsionAndProp44

end Papers.arxiv_2106_09601
