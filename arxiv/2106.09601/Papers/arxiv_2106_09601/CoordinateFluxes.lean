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

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Coordinate Derivatives, Stringy Fluxes, and Contravariant Connection Symbols

This module defines the Euclidean directional coordinate derivative `coordDeriv`, the coordinate
three-form `H`-flux and non-geometric `Q`- and `R`-fluxes, and the contravariant cotangent
connection components and torsion tensor on `EuclideanSpace ℝ (Fin d)` for `arXiv:2106.09601v1`
(E. Boffo and P. Schupp), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_09601.coordDeriv`: directional coordinate derivative `∂_m f(x)` along the
  `m`-th standard basis vector of `EuclideanSpace ℝ (Fin d)`.
- `Papers.arxiv_2106_09601.hFluxCoord`, `Papers.arxiv_2106_09601.qFluxCoord`,
  `Papers.arxiv_2106_09601.rFluxCoord`: coordinate `H_{ijk}`, `Q^{ij}_k`, and `R^{ijk}` fluxes.
- `Papers.arxiv_2106_09601.contravariantChristoffel`,
  `Papers.arxiv_2106_09601.bivectorMetricShift`: contravariant Levi-Civita symbol `Γ_G^{ki}_j`
  and symmetric bivector metric-shift symbol `𝒴^{ki}_j`.
- `Papers.arxiv_2106_09601.qTorsionPart`, `Papers.arxiv_2106_09601.qTorsionPartPrinted`:
  repaired (`+1/2 Q^{ki}_j`) and printed (`-1/2 Q^{ki}_j`) `Q`-torsion components.
- `Papers.arxiv_2106_09601.contravariantConnSymbol`,
  `Papers.arxiv_2106_09601.contravariantSymConn`,
  `Papers.arxiv_2106_09601.contravariantTorsionCoord`: full contravariant connection symbol
  `Γ̃^{ki}_j`, symmetric part `Γ_G + 𝒴`, and raised torsion `T^{ijk} = 2 R^{ijk} + 4 𝒳^{ijk}`.

## Source correspondence

- `gradedPA_non-geom-fluxes2.tex` (`arXiv:2106.09601v1`):
  Section 2.1 Eq. (2.6) and Section 4.2 (cotangent connection, fluxes, and torsion, lines 613–631).

## Formalization notes

In `arXiv:2106.09601v1`, Section 4.2 (line 622) prints `-1/2 * Q^{ki}_j` in the first summand of
`𝒳^{ki}_j`, whereas expanding the cotangent connection formula gives `-1/2 * Q^{ik}_j = +1/2 *
Q^{ki}_j`.
Both `qTorsionPart` (repaired `+1/2`) and `qTorsionPartPrinted` (printed `-1/2`) are provided;
see `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_09601

open Matrix
open scoped Matrix

/-- Coordinate directional derivative `∂_m f(x)` along the `m`-th standard basis vector of
`EuclideanSpace ℝ (Fin d)`. -/
def coordDeriv {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (m : Fin d)
    (f : EuclideanSpace ℝ (Fin d) → F) (x : EuclideanSpace ℝ (Fin d)) : F :=
  fderiv ℝ f x (EuclideanSpace.single m 1)

theorem coordDeriv_def {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (m : Fin d)
    (f : EuclideanSpace ℝ (Fin d) → F) (x : EuclideanSpace ℝ (Fin d)) :
    coordDeriv m f x = fderiv ℝ f x (EuclideanSpace.single m 1) := by rfl

/-- Coordinate three-form `H`-flux `H_{ijk} = ∂_i B_{jk} + ∂_j B_{ki} + ∂_k B_{ij}` of a smooth
2-form matrix field `B`. -/
def hFluxCoord {d : ℕ} (B : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j k : Fin d) : ℝ :=
  coordDeriv i (fun y ↦ B y j k) x + coordDeriv j (fun y ↦ B y k i) x +
    coordDeriv k (fun y ↦ B y i j) x

theorem hFluxCoord_def {d : ℕ} (B : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j k : Fin d) :
    hFluxCoord B x i j k =
      coordDeriv i (fun y ↦ B y j k) x + coordDeriv j (fun y ↦ B y k i) x +
        coordDeriv k (fun y ↦ B y i j) x := by rfl

/-- Supergravity-frame non-geometric `Q`-flux `Q^{ij}_k = ∂_k Π^{ij}`. -/
def qFluxCoord {d : ℕ} (Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j k : Fin d) : ℝ :=
  coordDeriv k (fun y ↦ Pi y i j) x

theorem qFluxCoord_def {d : ℕ} (Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j k : Fin d) :
    qFluxCoord Pi x i j k = coordDeriv k (fun y ↦ Pi y i j) x := by rfl

/-- Supergravity-frame non-geometric `R`-flux trivector
`R^{ijk} = 3 Π^{[i|l} ∂_l Π^{|jk]}`, expanded as the cyclic sum over `(i, j, k)`. -/
def rFluxCoord {d : ℕ} (Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j k : Fin d) : ℝ :=
  ∑ l : Fin d,
    (Pi x i l * coordDeriv l (fun y ↦ Pi y j k) x +
      Pi x j l * coordDeriv l (fun y ↦ Pi y k i) x +
      Pi x k l * coordDeriv l (fun y ↦ Pi y i j) x)

theorem rFluxCoord_def {d : ℕ} (Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j k : Fin d) :
    rFluxCoord Pi x i j k =
      ∑ l : Fin d,
        (Pi x i l * coordDeriv l (fun y ↦ Pi y j k) x +
          Pi x j l * coordDeriv l (fun y ↦ Pi y k i) x +
          Pi x k l * coordDeriv l (fun y ↦ Pi y i j) x) := by rfl

/-- Contravariant Levi-Civita Christoffel symbol
`Γ_G^{ki}_j = 1/2 ∑_{l,m} G_{jl} (G^{km} ∂_m G^{il} + G^{im} ∂_m G^{lk} - G^{lm} ∂_m G^{ik})`. -/
def contravariantChristoffel {d : ℕ}
    (Ginv : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (k i j : Fin d) : ℝ :=
  (2⁻¹ : ℝ) * ∑ l : Fin d, (Ginv x)⁻¹ j l * ∑ m : Fin d,
    (Ginv x k m * coordDeriv m (fun y ↦ Ginv y i l) x +
      Ginv x i m * coordDeriv m (fun y ↦ Ginv y l k) x -
      Ginv x l m * coordDeriv m (fun y ↦ Ginv y i k) x)

theorem contravariantChristoffel_def {d : ℕ}
    (Ginv : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (k i j : Fin d) :
    contravariantChristoffel Ginv x k i j =
      (2⁻¹ : ℝ) * ∑ l : Fin d, (Ginv x)⁻¹ j l * ∑ m : Fin d,
        (Ginv x k m * coordDeriv m (fun y ↦ Ginv y i l) x +
          Ginv x i m * coordDeriv m (fun y ↦ Ginv y l k) x -
          Ginv x l m * coordDeriv m (fun y ↦ Ginv y i k) x) := by rfl

/-- Symmetric bivector metric-shift connection component
`𝒴^{ki}_j = 1/2 ∑_{l,m} G_{jl} (Π^{km} ∂_m G^{il} + Π^{im} ∂_m G^{lk} - Π^{lm} ∂_m G^{ik})`. -/
def bivectorMetricShift {d : ℕ}
    (Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (k i j : Fin d) : ℝ :=
  (2⁻¹ : ℝ) * ∑ l : Fin d, (Ginv x)⁻¹ j l * ∑ m : Fin d,
    (Pi x k m * coordDeriv m (fun y ↦ Ginv y i l) x +
      Pi x i m * coordDeriv m (fun y ↦ Ginv y l k) x -
      Pi x l m * coordDeriv m (fun y ↦ Ginv y i k) x)

theorem bivectorMetricShift_def {d : ℕ}
    (Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (k i j : Fin d) :
    bivectorMetricShift Ginv Pi x k i j =
      (2⁻¹ : ℝ) * ∑ l : Fin d, (Ginv x)⁻¹ j l * ∑ m : Fin d,
        (Pi x k m * coordDeriv m (fun y ↦ Ginv y i l) x +
          Pi x i m * coordDeriv m (fun y ↦ Ginv y l k) x -
          Pi x l m * coordDeriv m (fun y ↦ Ginv y i k) x) := by rfl

/-- Repaired antisymmetric `Q`-torsion connection component
`𝒳^{ki}_j = 1/2 Q^{ki}_j + 1/2 ∑_{l,m} G_{jl} (G^{km} Q^{il}_m - G^{im} Q^{kl}_m)`. -/
def qTorsionPart {d : ℕ}
    (Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (k i j : Fin d) : ℝ :=
  (2⁻¹ : ℝ) * qFluxCoord Pi x k i j +
    (2⁻¹ : ℝ) * ∑ l : Fin d, (Ginv x)⁻¹ j l * ∑ m : Fin d,
      (Ginv x k m * qFluxCoord Pi x i l m - Ginv x i m * qFluxCoord Pi x k l m)

theorem qTorsionPart_def {d : ℕ}
    (Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (k i j : Fin d) :
    qTorsionPart Ginv Pi x k i j =
      (2⁻¹ : ℝ) * qFluxCoord Pi x k i j +
        (2⁻¹ : ℝ) * ∑ l : Fin d, (Ginv x)⁻¹ j l * ∑ m : Fin d,
          (Ginv x k m * qFluxCoord Pi x i l m - Ginv x i m * qFluxCoord Pi x k l m) := by rfl

/-- Printed `Q`-torsion expression `-1/2 Q^{ki}_j + G_{jl} G^{[k|m} Q^{|i]l}_m` from
`arXiv:2106.09601v1` (Section 4.2), retained for the counterexample in
`README.md#formalization-notes`. -/
def qTorsionPartPrinted {d : ℕ}
    (Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (k i j : Fin d) : ℝ :=
  -(2⁻¹ : ℝ) * qFluxCoord Pi x k i j +
    (2⁻¹ : ℝ) * ∑ l : Fin d, (Ginv x)⁻¹ j l * ∑ m : Fin d,
      (Ginv x k m * qFluxCoord Pi x i l m - Ginv x i m * qFluxCoord Pi x k l m)

theorem qTorsionPartPrinted_def {d : ℕ}
    (Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (k i j : Fin d) :
    qTorsionPartPrinted Ginv Pi x k i j =
      -(2⁻¹ : ℝ) * qFluxCoord Pi x k i j +
        (2⁻¹ : ℝ) * ∑ l : Fin d, (Ginv x)⁻¹ j l * ∑ m : Fin d,
          (Ginv x k m * qFluxCoord Pi x i l m - Ginv x i m * qFluxCoord Pi x k l m) := by rfl

/-- Contravariant connection symbol `Γ̃^{ki}_j` on cotangent coordinate basis 1-forms,
built from `A = G⁻¹ + Π`. -/
def contravariantConnSymbol {d : ℕ}
    (Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (k i j : Fin d) : ℝ :=
  let A := fun y : EuclideanSpace ℝ (Fin d) ↦ Ginv y + Pi y
  (2⁻¹ : ℝ) * ∑ l : Fin d, (Ginv x)⁻¹ j l * ∑ m : Fin d,
    (A x i m * coordDeriv m (fun y ↦ A y l k) x -
      A x l m * coordDeriv m (fun y ↦ A y i k) x +
      A x k m * coordDeriv m (fun y ↦ A y i l) x)

theorem contravariantConnSymbol_def {d : ℕ}
    (Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (k i j : Fin d) :
    contravariantConnSymbol Ginv Pi x k i j =
      (2⁻¹ : ℝ) * ∑ l : Fin d, (Ginv x)⁻¹ j l * ∑ m : Fin d,
        ((Ginv x i m + Pi x i m) * coordDeriv m (fun y ↦ Ginv y l k + Pi y l k) x -
          (Ginv x l m + Pi x l m) * coordDeriv m (fun y ↦ Ginv y i k + Pi y i k) x +
          (Ginv x k m + Pi x k m) * coordDeriv m (fun y ↦ Ginv y i l + Pi y i l) x) := by
  simp [contravariantConnSymbol, Matrix.add_apply]

/-- Symmetric torsionless part `S^{ki}_j = Γ_G^{ki}_j + 𝒴^{ki}_j` of the contravariant
connection. -/
def contravariantSymConn {d : ℕ}
    (Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (k i j : Fin d) : ℝ :=
  contravariantChristoffel Ginv x k i j + bivectorMetricShift Ginv Pi x k i j

theorem contravariantSymConn_def {d : ℕ}
    (Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (k i j : Fin d) :
    contravariantSymConn Ginv Pi x k i j =
      contravariantChristoffel Ginv x k i j + bivectorMetricShift Ginv Pi x k i j := by rfl

/-- Raised contravariant torsion tensor `T^{ijk} = 2 R^{ijk} + 4 ∑_p G^{kp} 𝒳^{ij}_p`. -/
def contravariantTorsionCoord {d : ℕ}
    (Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j k : Fin d) : ℝ :=
  2 * rFluxCoord Pi x i j k + 4 * ∑ p : Fin d, Ginv x k p * qTorsionPart Ginv Pi x i j p

theorem contravariantTorsionCoord_def {d : ℕ}
    (Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j k : Fin d) :
    contravariantTorsionCoord Ginv Pi x i j k =
      2 * rFluxCoord Pi x i j k +
        4 * ∑ p : Fin d, Ginv x k p * qTorsionPart Ginv Pi x i j p := by rfl

@[simp]
theorem coordDeriv_const {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (m : Fin d) (c : F) (x : EuclideanSpace ℝ (Fin d)) :
    coordDeriv m (fun _ ↦ c) x = 0 := by
  simp [coordDeriv]

theorem coordDeriv_add {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (m : Fin d) {f g : EuclideanSpace ℝ (Fin d) → F} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    coordDeriv m (fun y ↦ f y + g y) x = coordDeriv m f x + coordDeriv m g x := by
  have h := (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv
  change fderiv ℝ (f + g) x (EuclideanSpace.single m 1) = _
  rw [h, add_apply]
  rfl

theorem coordDeriv_sub {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (m : Fin d) {f g : EuclideanSpace ℝ (Fin d) → F} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    coordDeriv m (fun y ↦ f y - g y) x = coordDeriv m f x - coordDeriv m g x := by
  have h := (hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv
  change fderiv ℝ (f - g) x (EuclideanSpace.single m 1) = _
  rw [h, sub_apply]
  rfl

theorem coordDeriv_neg {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (m : Fin d) (f : EuclideanSpace ℝ (Fin d) → F) (x : EuclideanSpace ℝ (Fin d)) :
    coordDeriv m (fun y ↦ -f y) x = -coordDeriv m f x := by
  change fderiv ℝ (-f) x (EuclideanSpace.single m 1) = _
  rw [fderiv_neg, neg_apply]
  rfl

theorem coordDeriv_const_smul {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (m : Fin d) (c : ℝ) {f : EuclideanSpace ℝ (Fin d) → F} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) :
    coordDeriv m (fun y ↦ c • f y) x = c • coordDeriv m f x := by
  have h := (hf.hasFDerivAt.const_smul c).fderiv
  change fderiv ℝ (c • f) x (EuclideanSpace.single m 1) = _
  rw [h, smul_apply]
  rfl

theorem coordDeriv_mul {d : ℕ} (m : Fin d) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    coordDeriv m (fun y ↦ f y * g y) x =
      coordDeriv m f x * g x + f x * coordDeriv m g x := by
  have h := (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  change fderiv ℝ (f * g) x (EuclideanSpace.single m 1) = _
  rw [h, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  simp only [coordDeriv]
  ring

theorem coordDeriv_coord {d : ℕ} (m i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    coordDeriv m (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) x = if m = i then 1 else 0 := by
  let proj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hclm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ proj y) proj x := proj.hasFDerivAt
  change fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ proj y) x (EuclideanSpace.single m 1) = _
  rw [hclm.fderiv]
  simp [proj, EuclideanSpace.proj, PiLp.single_apply, eq_comm]

end Papers.arxiv_2106_09601
