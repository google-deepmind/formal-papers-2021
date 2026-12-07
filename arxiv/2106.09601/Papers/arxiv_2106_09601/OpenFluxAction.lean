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
public import Papers.arxiv_2106_09601.DeformedPoisson
public import Papers.arxiv_2106_09601.FrameConnection
public import Papers.arxiv_2106_09601.SubbundleConnections

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2106_09601.Defs

/-!
# Open-String Ricci Decomposition, Half-Densities, and `D̃_G` Metricity (§5.1)

This module formalizes the local tensorial identities of Section 5.1 of `arXiv:2106.09601v1`
(E. Boffo and P. Schupp) leading up to the open-string `Q, R`-flux action under standard Lean
axioms:

1. **Contravariant Ricci decomposition (Eq. (5.3))**: expansion of
   `contravariantRicciCoord` into `contravariantSymRicciCoord`, symmetric quadratic `R`/`𝒳`
   contractions, and antisymmetric covariant divergences `contravariantDivSym21`.
2. **Trace and symmetry of `Ric_G` (line 682)**: `∑_k S^{kj}_k = 1/2 (G⁻¹ + Π)^{jl} ∂_l ln det G⁻¹`
   and the exact antisymmetry defect `Ric_G^{jk} - Ric_G^{kj} = -1/2 [ρ^j, ρ^k](ln det G⁻¹)`.
3. **Half-density identity (line 691)**: exact formula
   `(G⁻¹ + Π)^{jl} ∂_l (√det G⁻¹ w) = √det G⁻¹ ((∑_k S^{kj}_k) w + (G⁻¹ + Π)^{jl} ∂_l w)` and
   divergence identity `√det G⁻¹ D̃_G^i U_i = ∂_l((G⁻¹ + Π)^{jl} √det G⁻¹ U_j) - ...`.
4. **`D̃_G`-metricity**: `D̃_G G⁻¹ = 0` and `D̃_G G = 0` (used for the line-695 lowering and
   open-string action integral in `Papers.arxiv_2106_09601.OpenActionIntegral`).

## Source correspondence

- `gradedPA_non-geom-fluxes2.tex` (`arXiv:2106.09601v1`):
  Section 5.1 (Eq. (5.3), lines 667–696).

## Formalization Notes

See `README.md#formalization-notes` (Errata 2, 3, and 4) for the `[ρ^j, ρ^k]` antisymmetry
defect of `Ric_G`, the missing `∂_l w` and anchor-divergence terms at line 691, the total-skewness
hypothesis at line 695, and the sign repair in `qTorsionPart`.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_09601

open Matrix
open scoped Matrix Topology

/-! ### 1. Lowered `R`-flux, raised `𝒳`-torsion, `D̃_G` operators, and Eq. (5.3) -/

section ContravariantRicciDecomposition

variable {d : ℕ}

/-- Lowered `R`-flux tensor `R^{jk}_i = ∑_p G_{ip} R^{jkp}` with `G = (G⁻¹)⁻¹`. -/
def rFluxLowered (Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j k i : Fin d) : ℝ :=
  ∑ p : Fin d, (Ginv x)⁻¹ i p * rFluxCoord Pi x j k p

/-- Definitional unfolding of `rFluxLowered`. -/
theorem rFluxLowered_def (Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j k i : Fin d) :
    rFluxLowered Ginv Pi x j k i = ∑ p : Fin d, (Ginv x)⁻¹ i p * rFluxCoord Pi x j k p := by rfl

/-- Raised `Q`-torsion trivector `𝒳^{ijk} = ∑_p G^{kp} 𝒳^{ij}_p`. -/
def qTorsionRaised (Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j k : Fin d) : ℝ :=
  ∑ p : Fin d, Ginv x k p * qTorsionPart Ginv Pi x i j p

/-- Definitional unfolding of `qTorsionRaised`. -/
theorem qTorsionRaised_def (Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j k : Fin d) :
    qTorsionRaised Ginv Pi x i j k = ∑ p : Fin d, Ginv x k p * qTorsionPart Ginv Pi x i j p := by
  rfl

/-- Relation `T^{ijk} = 2 R^{ijk} + 4 𝒳^{ijk}` via `qTorsionRaised`. -/
theorem contravariantTorsionCoord_eq_two_rFlux_add_four_qTorsionRaised
    (Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j k : Fin d) :
    contravariantTorsionCoord Ginv Pi x i j k =
      2 * rFluxCoord Pi x i j k + 4 * qTorsionRaised Ginv Pi x i j k := by
  rw [contravariantTorsionCoord_def, qTorsionRaised_def]

/-- Skew-symmetry `𝒳^{jik} = -𝒳^{ijk}` of `qTorsionRaised` in its first two indices. -/
theorem qTorsionRaised_skew_01 (Ginv : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    {Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hPi : ∀ y, (Pi y)ᵀ = -Pi y) (x : EuclideanSpace ℝ (Fin d)) (i j k : Fin d) :
    qTorsionRaised Ginv Pi x j i k = -qTorsionRaised Ginv Pi x i j k := by
  rw [qTorsionRaised_def, qTorsionRaised_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [qTorsionPart_skew Ginv hPi x j i p, mul_neg]

/-- Cyclic invariance `𝒳^{jki} = 𝒳^{ijk}` of `qTorsionRaised`. -/
theorem qTorsionRaised_cyclic {Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hPi : ∀ y, (Pi y)ᵀ = -Pi y) (hdet : IsUnit (Ginv x).det)
    (i j k : Fin d) :
    qTorsionRaised Ginv Pi x j k i = qTorsionRaised Ginv Pi x i j k := by
  have hT := contravariantTorsionCoord_cyclic hPi hdet i j k
  have hR : rFluxCoord Pi x j k i = rFluxCoord Pi x i j k := by
    rw [rFluxCoord_def, rFluxCoord_def]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [contravariantTorsionCoord_eq_two_rFlux_add_four_qTorsionRaised,
    contravariantTorsionCoord_eq_two_rFlux_add_four_qTorsionRaised, hR] at hT
  linarith

/-- Skew-symmetry `𝒳^{ikj} = -𝒳^{ijk}` of `qTorsionRaised` in its last two indices. -/
theorem qTorsionRaised_skew_12 {Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hPi : ∀ y, (Pi y)ᵀ = -Pi y) (hdet : IsUnit (Ginv x).det)
    (i j k : Fin d) :
    qTorsionRaised Ginv Pi x i k j = -qTorsionRaised Ginv Pi x i j k := by
  rw [qTorsionRaised_cyclic hPi hdet j i k, qTorsionRaised_skew_01 Ginv hPi x i j k]

/-- Skew-symmetry `𝒳^{kji} = -𝒳^{ijk}` of `qTorsionRaised` in its outer two indices. -/
theorem qTorsionRaised_skew_02 {Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hPi : ∀ y, (Pi y)ᵀ = -Pi y) (hdet : IsUnit (Ginv x).det)
    (i j k : Fin d) :
    qTorsionRaised Ginv Pi x k j i = -qTorsionRaised Ginv Pi x i j k := by
  rw [← qTorsionRaised_cyclic hPi hdet k j i, qTorsionRaised_skew_01 Ginv hPi x i j k]

/-- Symmetric-connection covariant divergence `D̃_G^i T^{jk}_i` of a `(2,1)`-tensor `T^{jk}_i`. -/
def contravariantDivSym21 (Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (T : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j k : Fin d) : ℝ :=
  ∑ i : Fin d,
    (∑ m : Fin d, (Ginv x + Pi x) i m * coordDeriv m (fun y ↦ T y j k i) x +
      ∑ a : Fin d, contravariantSymConn Ginv Pi x i a i * T x j k a -
      ∑ a : Fin d, contravariantSymConn Ginv Pi x i j a * T x a k i -
      ∑ a : Fin d, contravariantSymConn Ginv Pi x i k a * T x j a i)

/-- Definitional unfolding of `contravariantDivSym21`. -/
theorem contravariantDivSym21_def
    (Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (T : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j k : Fin d) :
    contravariantDivSym21 Ginv Pi T x j k =
      ∑ i : Fin d,
        (∑ m : Fin d, (Ginv x + Pi x) i m * coordDeriv m (fun y ↦ T y j k i) x +
          ∑ a : Fin d, contravariantSymConn Ginv Pi x i a i * T x j k a -
          ∑ a : Fin d, contravariantSymConn Ginv Pi x i j a * T x a k i -
          ∑ a : Fin d, contravariantSymConn Ginv Pi x i k a * T x j a i) := by rfl

/-- Symmetric-connection covariant divergence `D̃_G^i U_i` of a covector field `U_i`. -/
def contravariantDivSym1 (Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (U : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d,
    (∑ m : Fin d, (Ginv x + Pi x) i m * coordDeriv m (fun y ↦ U y i) x +
      ∑ a : Fin d, contravariantSymConn Ginv Pi x i a i * U x a)

/-- Definitional unfolding of `contravariantDivSym1`. -/
theorem contravariantDivSym1_def
    (Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (U : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    contravariantDivSym1 Ginv Pi U x =
      ∑ i : Fin d,
        (∑ m : Fin d, (Ginv x + Pi x) i m * coordDeriv m (fun y ↦ U y i) x +
          ∑ a : Fin d, contravariantSymConn Ginv Pi x i a i * U x a) := by rfl

/-- Symmetric-connection covariant derivative `D̃_G^i M_{jk}` of a `(0,2)`-tensor `M_{jk}`. -/
def contravariantSymCovDeriv02 (Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j k : Fin d) : ℝ :=
  ∑ m : Fin d, (Ginv x + Pi x) i m * coordDeriv m (fun y ↦ M y j k) x +
    ∑ a : Fin d, (contravariantSymConn Ginv Pi x i a j * M x a k +
      contravariantSymConn Ginv Pi x i a k * M x j a)

/-- Definitional unfolding of `contravariantSymCovDeriv02`. -/
theorem contravariantSymCovDeriv02_def
    (Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j k : Fin d) :
    contravariantSymCovDeriv02 Ginv Pi M x i j k =
      ∑ m : Fin d, (Ginv x + Pi x) i m * coordDeriv m (fun y ↦ M y j k) x +
        ∑ a : Fin d, (contravariantSymConn Ginv Pi x i a j * M x a k +
          contravariantSymConn Ginv Pi x i a k * M x j a) := by rfl

/-- Symmetric-connection covariant derivative `D̃_G^i P^{ab}` of a `(2,0)`-tensor `P^{ab}`. -/
def contravariantSymCovDeriv20 (Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (P : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i a b : Fin d) : ℝ :=
  ∑ m : Fin d, (Ginv x + Pi x) i m * coordDeriv m (fun y ↦ P y a b) x -
    ∑ c : Fin d, (contravariantSymConn Ginv Pi x i a c * P x c b +
      contravariantSymConn Ginv Pi x i b c * P x a c)

/-- Definitional unfolding of `contravariantSymCovDeriv20`. -/
theorem contravariantSymCovDeriv20_def
    (Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (P : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i a b : Fin d) :
    contravariantSymCovDeriv20 Ginv Pi P x i a b =
      ∑ m : Fin d, (Ginv x + Pi x) i m * coordDeriv m (fun y ↦ P y a b) x -
        ∑ c : Fin d, (contravariantSymConn Ginv Pi x i a c * P x c b +
          contravariantSymConn Ginv Pi x i b c * P x a c) := by rfl

private lemma inv_symm_apply {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) (a b : Fin d) :
    A⁻¹ a b = A⁻¹ b a :=
  congr_fun (congr_fun (by rw [transpose_nonsing_inv, hA.eq] : (A⁻¹)ᵀ = A⁻¹) b) a

private lemma sum_inv_mul_eq_ite {A : Matrix (Fin d) (Fin d) ℝ} (hdet : IsUnit A.det)
    (a b : Fin d) : (∑ p : Fin d, A⁻¹ a p * A p b) = if a = b then 1 else 0 := by
  simpa [Matrix.mul_apply, Matrix.one_apply] using
    congr_fun (congr_fun (nonsing_inv_mul A hdet) a) b

private lemma sum_mul_inv_eq_ite {A : Matrix (Fin d) (Fin d) ℝ} (hdet : IsUnit A.det)
    (a b : Fin d) : (∑ p : Fin d, A a p * A⁻¹ p b) = if a = b then 1 else 0 := by
  simpa [Matrix.mul_apply, Matrix.one_apply] using
    congr_fun (congr_fun (mul_nonsing_inv A hdet) a) b

private lemma sum_inv_mul_left' {A : Matrix (Fin d) (Fin d) ℝ} (hdet : IsUnit A.det)
    (j : Fin d) (f : Fin d → ℝ) :
    (∑ l : Fin d, A⁻¹ j l * ∑ m : Fin d, A l m * f m) = f j := by
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  have h (m : Fin d) : (∑ l, A⁻¹ j l * (A l m * f m)) = (∑ l, A⁻¹ j l * A l m) * f m := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [h, sum_inv_mul_eq_ite hdet]; simp

private lemma rFluxCoord_skew_01 {Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hPi : ∀ y, (Pi y)ᵀ = -Pi y) (x : EuclideanSpace ℝ (Fin d)) (i j k : Fin d) :
    rFluxCoord Pi x j i k = -rFluxCoord Pi x i j k := by
  have hfn (a b : Fin d) : (fun y ↦ Pi y b a) = fun y ↦ -Pi y a b := funext fun y ↦ by
    simpa [transpose_apply] using congr_fun (congr_fun (hPi y) a) b
  rw [rFluxCoord_def, rFluxCoord_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [hfn i k, hfn j k, hfn i j, coordDeriv_neg, coordDeriv_neg, coordDeriv_neg]; ring

private lemma rFluxCoord_cyc {Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (x : EuclideanSpace ℝ (Fin d)) (i j k : Fin d) :
    rFluxCoord Pi x j k i = rFluxCoord Pi x i j k := by
  rw [rFluxCoord_def, rFluxCoord_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma rFluxCoord_skew_02 {Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hPi : ∀ y, (Pi y)ᵀ = -Pi y) (x : EuclideanSpace ℝ (Fin d)) (i j k : Fin d) :
    rFluxCoord Pi x k j i = -rFluxCoord Pi x i j k := by
  rw [← rFluxCoord_cyc x k j i, rFluxCoord_skew_01 hPi x i j k]

/-- Skew-symmetry `R^{kj}_i = -R^{jk}_i` of `rFluxLowered`. -/
theorem rFluxLowered_skew (Ginv : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    {Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hPi : ∀ y, (Pi y)ᵀ = -Pi y) (x : EuclideanSpace ℝ (Fin d)) (j k i : Fin d) :
    rFluxLowered Ginv Pi x k j i = -rFluxLowered Ginv Pi x j k i := by
  rw [rFluxLowered_def, rFluxLowered_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [rFluxCoord_skew_01 hPi x j k p, mul_neg]

/-- Zero trace `∑_l R^{lm}_l = 0` of `rFluxLowered` for symmetric `Ginv` and skew `Pi`. -/
theorem sum_rFluxLowered_trace_eq_zero
    {Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hGx : (Ginv x).IsSymm) (hPi : ∀ y, (Pi y)ᵀ = -Pi y)
    (m : Fin d) :
    ∑ l : Fin d, rFluxLowered Ginv Pi x l m l = 0 := by
  have hneg : (∑ l : Fin d, rFluxLowered Ginv Pi x l m l) =
      -∑ l : Fin d, rFluxLowered Ginv Pi x l m l := by
    simp only [rFluxLowered_def]
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [inv_symm_apply hGx l p, rFluxCoord_skew_02 hPi x p m l, mul_neg]
  linarith

/-- Skew-symmetry of `contravariantDivSym21` when the tensor `T` is skew-symmetric in its
first two indices. -/
theorem contravariantDivSym21_skew
    (Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (T : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → ℝ)
    (hT : ∀ y j k i, T y k j i = -T y j k i) (x : EuclideanSpace ℝ (Fin d)) (j k : Fin d) :
    contravariantDivSym21 Ginv Pi T x k j = -contravariantDivSym21 Ginv Pi T x j k := by
  have hfn (i : Fin d) : (fun y ↦ T y k j i) = fun y ↦ -T y j k i := funext fun y ↦ hT y j k i
  simp only [contravariantDivSym21, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : (∑ a : Fin d, contravariantSymConn Ginv Pi x i k a * T x a j i) =
      -∑ a : Fin d, contravariantSymConn Ginv Pi x i k a * T x j a i := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [hT x j a i]; ring
  have h2 : (∑ a : Fin d, contravariantSymConn Ginv Pi x i j a * T x k a i) =
      -∑ a : Fin d, contravariantSymConn Ginv Pi x i j a * T x a k i := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [hT x a k i]; ring
  simp_rw [hfn, coordDeriv_neg, hT x j k, mul_neg, Finset.sum_neg_distrib]
  rw [h1, h2]
  ring

private lemma diffAt_Ginv_inv {Ginv : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hG : ∀ a b, ContDiffAt ℝ 1 (fun y ↦ Ginv y a b) x)
    (hdet : IsUnit (Ginv x).det) (a b : Fin d) :
    DifferentiableAt ℝ (fun y ↦ (Ginv y)⁻¹ a b) x :=
  (contDiffAt_matrix_inv hG hdet a b).differentiableAt one_ne_zero

private lemma diffAt_coordDeriv_of_c2 {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ 2 f x) (m : Fin d) :
    DifferentiableAt ℝ (coordDeriv m f) x :=
  (contDiffAt_coordDeriv (n := 1) hf m).differentiableAt one_ne_zero

private lemma qTorsionPart_eq_sum_inv_qTorsionRaised
    {Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hdet : IsUnit (Ginv x).det) (a b c : Fin d) :
    qTorsionPart Ginv Pi x a b c =
      ∑ p : Fin d, (Ginv x)⁻¹ c p * qTorsionRaised Ginv Pi x a b p := by
  simp only [qTorsionRaised_def, sum_inv_mul_left' hdet c]

private lemma sum_qTorsionPart_mul_rFluxLowered_swap
    {Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hPi : ∀ y, (Pi y)ᵀ = -Pi y) (hdet : IsUnit (Ginv x).det)
    (j k : Fin d) :
    (∑ i : Fin d, ∑ m : Fin d, qTorsionPart Ginv Pi x j m i * rFluxLowered Ginv Pi x i k m) =
      ∑ i : Fin d, ∑ m : Fin d, rFluxLowered Ginv Pi x k m i * qTorsionPart Ginv Pi x i j m := by
  have hL :
      (∑ i : Fin d, ∑ m : Fin d, qTorsionPart Ginv Pi x j m i * rFluxLowered Ginv Pi x i k m) =
      ∑ i : Fin d, ∑ m : Fin d, ∑ p : Fin d, ∑ q : Fin d,
        (Ginv x)⁻¹ i p * (Ginv x)⁻¹ m q * qTorsionRaised Ginv Pi x j m p *
          rFluxCoord Pi x i k q := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    rw [qTorsionPart_eq_sum_inv_qTorsionRaised hdet j m i, rFluxLowered_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  have hR :
      (∑ i : Fin d, ∑ m : Fin d, rFluxLowered Ginv Pi x k m i * qTorsionPart Ginv Pi x i j m) =
      ∑ i : Fin d, ∑ m : Fin d, ∑ p : Fin d, ∑ q : Fin d,
        (Ginv x)⁻¹ i p * (Ginv x)⁻¹ m q * rFluxCoord Pi x k m p *
          qTorsionRaised Ginv Pi x i j q := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    rw [rFluxLowered_def, qTorsionPart_eq_sum_inv_qTorsionRaised hdet i j m, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hL, hR]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  rw [rFluxCoord_skew_01 hPi x k m p, qTorsionRaised_skew_01 Ginv hPi x i j q]
  ring

private lemma contravariantDivSym21_add {d : ℕ}
    (Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (T₁ T₂ : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → ℝ)
    {x : EuclideanSpace ℝ (Fin d)}
    (hT₁ : ∀ a b c, DifferentiableAt ℝ (fun y ↦ T₁ y a b c) x)
    (hT₂ : ∀ a b c, DifferentiableAt ℝ (fun y ↦ T₂ y a b c) x) (j k : Fin d) :
    contravariantDivSym21 Ginv Pi (fun y a b c ↦ T₁ y a b c + T₂ y a b c) x j k =
      contravariantDivSym21 Ginv Pi T₁ x j k + contravariantDivSym21 Ginv Pi T₂ x j k := by
  simp only [contravariantDivSym21]
  have hd (i m : Fin d) : coordDeriv m (fun y ↦ T₁ y j k i + T₂ y j k i) x =
      coordDeriv m (fun y ↦ T₁ y j k i) x + coordDeriv m (fun y ↦ T₂ y j k i) x :=
    coordDeriv_add m (hT₁ j k i) (hT₂ j k i)
  simp_rw [hd, mul_add, Finset.sum_add_distrib]
  have hring (a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ) :
      (a₁ + a₂) + (b₁ + b₂) - (c₁ + c₂) - (d₁ + d₂) =
        (a₁ + b₁ - c₁ - d₁) + (a₂ + b₂ - c₂ - d₂) := by ring
  simp_rw [hring, Finset.sum_add_distrib]

private lemma contravariantDivSym21_const_mul {d : ℕ}
    (Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (c : ℝ) (T : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → ℝ)
    {x : EuclideanSpace ℝ (Fin d)}
    (hT : ∀ a b p, DifferentiableAt ℝ (fun y ↦ T y a b p) x) (j k : Fin d) :
    contravariantDivSym21 Ginv Pi (fun y a b p ↦ c * T y a b p) x j k =
      c * contravariantDivSym21 Ginv Pi T x j k := by
  simp only [contravariantDivSym21, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hd (m : Fin d) : coordDeriv m (fun y ↦ c * T y j k i) x =
      c * coordDeriv m (fun y ↦ T y j k i) x := by
    simpa [smul_eq_mul] using coordDeriv_const_smul m c (hT j k i)
  simp_rw [hd, mul_sub, mul_add, Finset.mul_sum]
  have h1 : (∑ m : Fin d, (Ginv x + Pi x) i m * (c * coordDeriv m (fun y ↦ T y j k i) x)) =
      ∑ m : Fin d, c * ((Ginv x + Pi x) i m * coordDeriv m (fun y ↦ T y j k i) x) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : (∑ a : Fin d, contravariantSymConn Ginv Pi x i a i * (c * T x j k a)) =
      ∑ a : Fin d, c * (contravariantSymConn Ginv Pi x i a i * T x j k a) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  have h3 : (∑ a : Fin d, contravariantSymConn Ginv Pi x i j a * (c * T x a k i)) =
      ∑ a : Fin d, c * (contravariantSymConn Ginv Pi x i j a * T x a k i) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  have h4 : (∑ a : Fin d, contravariantSymConn Ginv Pi x i k a * (c * T x j a i)) =
      ∑ a : Fin d, c * (contravariantSymConn Ginv Pi x i k a * T x j a i) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h2, h3, h4]

/-- **Equation (5.3)**: exact decomposition of `contravariantRicciCoord` into
`contravariantSymRicciCoord`, symmetric quadratic `R`/`𝒳` flux contractions, and antisymmetric
covariant divergences `contravariantDivSym21`. -/
theorem contravariantRicciCoord_eq_decomp
    {Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hG : ∀ y, (Ginv y).IsSymm) (hPi : ∀ y, (Pi y)ᵀ = -Pi y)
    (hdet : IsUnit (Ginv x).det)
    (hG_cd : ∀ a b, ContDiffAt ℝ 2 (fun y ↦ Ginv y a b) x)
    (hPi_cd : ∀ a b, ContDiffAt ℝ 2 (fun y ↦ Pi y a b) x) (j k : Fin d) :
    contravariantRicciCoord Ginv Pi x j k =
      contravariantSymRicciCoord Ginv Pi x j k -
        (4⁻¹ : ℝ) * ∑ l : Fin d, ∑ m : Fin d,
          rFluxLowered Ginv Pi x j m l * rFluxLowered Ginv Pi x l k m -
        (2⁻¹ : ℝ) * ∑ i : Fin d, ∑ m : Fin d,
          (rFluxLowered Ginv Pi x j m i * qTorsionPart Ginv Pi x i k m +
            rFluxLowered Ginv Pi x k m i * qTorsionPart Ginv Pi x i j m) -
        ∑ i : Fin d, ∑ m : Fin d,
          qTorsionPart Ginv Pi x j m i * qTorsionPart Ginv Pi x i k m +
        (2⁻¹ : ℝ) * contravariantDivSym21 Ginv Pi (rFluxLowered Ginv Pi) x j k +
        contravariantDivSym21 Ginv Pi (qTorsionPart Ginv Pi) x j k := by
  have hG1 : ∀ a b, ContDiffAt ℝ 1 (fun y ↦ Ginv y a b) x :=
    fun a b ↦ (hG_cd a b).of_le (by norm_num)
  have hPi1 : ∀ a b, ContDiffAt ℝ 1 (fun y ↦ Pi y a b) x :=
    fun a b ↦ (hPi_cd a b).of_le (by norm_num)
  have hGinv_df (a b : Fin d) : DifferentiableAt ℝ (fun y ↦ Ginv y a b) x :=
    (hG1 a b).differentiableAt one_ne_zero
  have hPi_df (a b : Fin d) : DifferentiableAt ℝ (fun y ↦ Pi y a b) x :=
    (hPi1 a b).differentiableAt one_ne_zero
  have hInv_df (a b : Fin d) : DifferentiableAt ℝ (fun y ↦ (Ginv y)⁻¹ a b) x :=
    diffAt_Ginv_inv hG1 hdet a b
  have hR_df (a b c : Fin d) : DifferentiableAt ℝ (fun y ↦ rFluxCoord Pi y a b c) x := by
    simp only [rFluxCoord_def]
    refine diff_sum Finset.univ fun l _ ↦ ?_
    exact (((hPi_df a l).mul (diffAt_coordDeriv_of_c2 (hPi_cd b c) l)).add
      ((hPi_df b l).mul (diffAt_coordDeriv_of_c2 (hPi_cd c a) l))).add
      ((hPi_df c l).mul (diffAt_coordDeriv_of_c2 (hPi_cd a b) l))
  have hRl_df (a b c : Fin d) : DifferentiableAt ℝ (fun y ↦ rFluxLowered Ginv Pi y a b c) x := by
    simp only [rFluxLowered_def]
    exact diff_sum Finset.univ fun p _ ↦ (hInv_df c p).mul (hR_df a b p)
  have hQ_df (a b c : Fin d) : DifferentiableAt ℝ (fun y ↦ qFluxCoord Pi y a b c) x := by
    simpa only [qFluxCoord_def] using diffAt_coordDeriv_of_c2 (hPi_cd a b) c
  have hX_df (a b c : Fin d) : DifferentiableAt ℝ (fun y ↦ qTorsionPart Ginv Pi y a b c) x := by
    simp only [qTorsionPart_def]
    refine (differentiableAt_const _ |>.mul (hQ_df a b c)).add
      (differentiableAt_const _ |>.mul (diff_sum Finset.univ fun l _ ↦ (hInv_df c l).mul
        (diff_sum Finset.univ fun m _ ↦
          ((hGinv_df a m).mul (hQ_df b l m)).sub ((hGinv_df b m).mul (hQ_df a l m)))))
  have hS_df (a b c : Fin d) :
      DifferentiableAt ℝ (fun y ↦ contravariantSymConn Ginv Pi y a b c) x := by
    simp only [contravariantSymConn_def, contravariantChristoffel_def, bivectorMetricShift_def]
    refine (differentiableAt_const _ |>.mul (diff_sum Finset.univ fun l _ ↦ (hInv_df c l).mul
      (diff_sum Finset.univ fun m _ ↦
        (((hGinv_df a m).mul (diffAt_coordDeriv_of_c2 (hG_cd b l) m)).add
          ((hGinv_df b m).mul (diffAt_coordDeriv_of_c2 (hG_cd l a) m))).sub
          ((hGinv_df l m).mul (diffAt_coordDeriv_of_c2 (hG_cd b a) m))))).add
      (differentiableAt_const _ |>.mul (diff_sum Finset.univ fun l _ ↦ (hInv_df c l).mul
        (diff_sum Finset.univ fun m _ ↦
          (((hPi_df a m).mul (diffAt_coordDeriv_of_c2 (hG_cd b l) m)).add
            ((hPi_df b m).mul (diffAt_coordDeriv_of_c2 (hG_cd l a) m))).sub
            ((hPi_df l m).mul (diffAt_coordDeriv_of_c2 (hG_cd b a) m)))))
  have hdet_ev : ∀ᶠ y in 𝓝 x, IsUnit (Ginv y).det :=
    ((contDiffAt_matrix_det hG1).continuousAt.eventually_ne hdet.ne_zero).mono fun _ h ↦ h.isUnit
  have hG1_ev : ∀ᶠ y in 𝓝 x, ∀ p q : Fin d, DifferentiableAt ℝ (fun z ↦ Ginv z p q) y :=
    Filter.eventually_all.mpr fun p ↦ Filter.eventually_all.mpr fun q ↦
      ((hG1 p q).eventually (by simp)).mono fun _ h ↦ h.differentiableAt one_ne_zero
  have hPi1_ev : ∀ᶠ y in 𝓝 x, ∀ p q : Fin d, DifferentiableAt ℝ (fun z ↦ Pi z p q) y :=
    Filter.eventually_all.mpr fun p ↦ Filter.eventually_all.mpr fun q ↦
      ((hPi1 p q).eventually (by simp)).mono fun _ h ↦ h.differentiableAt one_ne_zero
  let D : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → ℝ :=
    fun y a b c ↦ (2⁻¹ : ℝ) * rFluxLowered Ginv Pi y a b c + qTorsionPart Ginv Pi y a b c
  have hD_df (a b c : Fin d) : DifferentiableAt ℝ (fun y ↦ D y a b c) x :=
    (differentiableAt_const _ |>.mul (hRl_df a b c)).add (hX_df a b c)
  have hGam_ev (a b c : Fin d) : (fun y ↦ contravariantConnSymbol Ginv Pi y a b c) =ᶠ[𝓝 x]
      fun y ↦ contravariantSymConn Ginv Pi y a b c + D y a b c := by
    filter_upwards [hdet_ev, hG1_ev, hPi1_ev] with y hy hyG hyPi
    rw [contravariantConnSymbol_eq_flux_decomp hPi hy hyG hyPi a b c,
      ← contravariantSymConn_def, ← rFluxLowered_def]
    dsimp only [D]
    ring
  have hGam_at (a b c : Fin d) : contravariantConnSymbol Ginv Pi x a b c =
      contravariantSymConn Ginv Pi x a b c + D x a b c :=
    (hGam_ev a b c).eq_of_nhds
  have hdGam (m a b c : Fin d) :
      coordDeriv m (fun y ↦ contravariantConnSymbol Ginv Pi y a b c) x =
        coordDeriv m (fun y ↦ contravariantSymConn Ginv Pi y a b c) x +
          coordDeriv m (fun y ↦ D y a b c) x := by
    rw [coordDeriv_def, (hGam_ev a b c).fderiv_eq, ← coordDeriv_def,
      coordDeriv_add m (hS_df a b c) (hD_df a b c)]
  have hD_tr (y : EuclideanSpace ℝ (Fin d)) (hy : IsUnit (Ginv y).det) (a : Fin d) :
      ∑ l : Fin d, D y l a l = 0 := by
    simp only [D, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_rFluxLowered_trace_eq_zero (hG y) hPi a,
      sum_qTorsionPart_trace_eq_zero (hG y) hy hPi a, mul_zero, add_zero]
  have hGam_tr_at (a : Fin d) :
      (∑ l : Fin d, contravariantConnSymbol Ginv Pi x l a l) =
        ∑ l : Fin d, contravariantSymConn Ginv Pi x l a l := by
    simp_rw [hGam_at, Finset.sum_add_distrib, hD_tr x hdet a, add_zero]
  have hGam_tr_ev (a : Fin d) :
      (fun y ↦ ∑ l : Fin d, contravariantConnSymbol Ginv Pi y l a l) =ᶠ[𝓝 x]
        fun y ↦ ∑ l : Fin d, contravariantSymConn Ginv Pi y l a l := by
    filter_upwards [hdet_ev, hG1_ev, hPi1_ev] with y hy hyG hyPi
    have hsum : ∑ l : Fin d, contravariantConnSymbol Ginv Pi y l a l =
        ∑ l : Fin d, (contravariantSymConn Ginv Pi y l a l + D y l a l) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [contravariantConnSymbol_eq_flux_decomp hPi hy hyG hyPi l a l,
        ← contravariantSymConn_def, ← rFluxLowered_def]
      dsimp only [D]; ring
    rw [hsum, Finset.sum_add_distrib, hD_tr y hy a, add_zero]
  have hGam_df (a b c : Fin d) :
      DifferentiableAt ℝ (fun y ↦ contravariantConnSymbol Ginv Pi y a b c) x :=
    ((hS_df a b c).add (hD_df a b c)).congr_of_eventuallyEq (hGam_ev a b c)
  have hd_tr (m a : Fin d) :
      (∑ l : Fin d, coordDeriv m (fun y ↦ contravariantConnSymbol Ginv Pi y l a l) x) =
        ∑ l : Fin d, coordDeriv m (fun y ↦ contravariantSymConn Ginv Pi y l a l) x := by
    rw [← coordDeriv_sum Finset.univ m fun l _ ↦ hGam_df l a l,
      ← coordDeriv_sum Finset.univ m fun l _ ↦ hS_df l a l,
      coordDeriv_def, (hGam_tr_ev a).fderiv_eq, coordDeriv_def]
  have h2_rew :
      (∑ l : Fin d, ∑ m : Fin d,
          (Ginv x + Pi x) j m * coordDeriv m (fun y ↦ contravariantConnSymbol Ginv Pi y l k l) x) =
        ∑ l : Fin d, ∑ m : Fin d,
          (Ginv x + Pi x) j m * coordDeriv m (fun y ↦ contravariantSymConn Ginv Pi y l k l) x := by
    rw [Finset.sum_comm, Finset.sum_comm (f := fun l m ↦ _ * coordDeriv m
      (fun y ↦ contravariantSymConn Ginv Pi y l k l) x)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp_rw [← Finset.mul_sum, hd_tr m k]
  have h3_rew :
      (∑ l : Fin d, ∑ m : Fin d,
          contravariantConnSymbol Ginv Pi x l m l * contravariantConnSymbol Ginv Pi x j k m) =
        ∑ m : Fin d, (∑ l : Fin d, contravariantSymConn Ginv Pi x l m l) *
          (contravariantSymConn Ginv Pi x j k m + D x j k m) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_mul, hGam_tr_at m, hGam_at j k m]
  have h4_rew :
      (∑ l : Fin d, ∑ m : Fin d,
          contravariantConnSymbol Ginv Pi x j m l * contravariantConnSymbol Ginv Pi x l k m) =
        ∑ l : Fin d, ∑ m : Fin d,
          (contravariantSymConn Ginv Pi x j m l * contravariantSymConn Ginv Pi x l k m +
            contravariantSymConn Ginv Pi x l j m * D x m k l +
            contravariantSymConn Ginv Pi x l k m * D x j m l +
            D x j m l * D x l k m) := by
    have hSD1 :
        (∑ l : Fin d, ∑ m : Fin d, contravariantSymConn Ginv Pi x j m l * D x l k m) =
          ∑ l : Fin d, ∑ m : Fin d, contravariantSymConn Ginv Pi x l j m * D x m k l := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ by
        rw [contravariantSymConn_symm Pi hG x l j m]
    have hSD2 :
        (∑ l : Fin d, ∑ m : Fin d, D x j m l * contravariantSymConn Ginv Pi x l k m) =
          ∑ l : Fin d, ∑ m : Fin d, contravariantSymConn Ginv Pi x l k m * D x j m l :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hexp (l m : Fin d) :
        contravariantConnSymbol Ginv Pi x j m l * contravariantConnSymbol Ginv Pi x l k m =
          contravariantSymConn Ginv Pi x j m l * contravariantSymConn Ginv Pi x l k m +
            contravariantSymConn Ginv Pi x j m l * D x l k m +
            D x j m l * contravariantSymConn Ginv Pi x l k m +
            D x j m l * D x l k m := by
      rw [hGam_at j m l, hGam_at l k m]; ring
    simp_rw [hexp, Finset.sum_add_distrib]
    rw [hSD1, hSD2]
  have hdiv_D : contravariantDivSym21 Ginv Pi D x j k =
      (2⁻¹ : ℝ) * contravariantDivSym21 Ginv Pi (rFluxLowered Ginv Pi) x j k +
        contravariantDivSym21 Ginv Pi (qTorsionPart Ginv Pi) x j k := by
    have hD_eq : D = fun y a b c ↦
        (2⁻¹ : ℝ) * rFluxLowered Ginv Pi y a b c + qTorsionPart Ginv Pi y a b c := rfl
    have hadd := contravariantDivSym21_add Ginv Pi
      (fun y a b c ↦ (2⁻¹ : ℝ) * rFluxLowered Ginv Pi y a b c) (qTorsionPart Ginv Pi)
      (fun a b c ↦ differentiableAt_const _ |>.mul (hRl_df a b c)) hX_df j k
    rw [hD_eq, hadd,
      contravariantDivSym21_const_mul Ginv Pi (2⁻¹ : ℝ) (rFluxLowered Ginv Pi) hRl_df]
  have hDD :
      (∑ l : Fin d, ∑ m : Fin d, D x j m l * D x l k m) =
        (4⁻¹ : ℝ) * ∑ l : Fin d, ∑ m : Fin d,
            rFluxLowered Ginv Pi x j m l * rFluxLowered Ginv Pi x l k m +
          (2⁻¹ : ℝ) * ∑ i : Fin d, ∑ m : Fin d,
            (rFluxLowered Ginv Pi x j m i * qTorsionPart Ginv Pi x i k m +
              rFluxLowered Ginv Pi x k m i * qTorsionPart Ginv Pi x i j m) +
          ∑ i : Fin d, ∑ m : Fin d,
            qTorsionPart Ginv Pi x j m i * qTorsionPart Ginv Pi x i k m := by
    have hmul (l m : Fin d) : D x j m l * D x l k m =
        (4⁻¹ : ℝ) * (rFluxLowered Ginv Pi x j m l * rFluxLowered Ginv Pi x l k m) +
          (2⁻¹ : ℝ) * (rFluxLowered Ginv Pi x j m l * qTorsionPart Ginv Pi x l k m) +
          (2⁻¹ : ℝ) * (qTorsionPart Ginv Pi x j m l * rFluxLowered Ginv Pi x l k m) +
          qTorsionPart Ginv Pi x j m l * qTorsionPart Ginv Pi x l k m := by
      dsimp only [D]; ring
    have hsplit :
        (∑ l : Fin d, ∑ m : Fin d, D x j m l * D x l k m) =
          (4⁻¹ : ℝ) * (∑ l : Fin d, ∑ m : Fin d,
              rFluxLowered Ginv Pi x j m l * rFluxLowered Ginv Pi x l k m) +
            (2⁻¹ : ℝ) * (∑ l : Fin d, ∑ m : Fin d,
              rFluxLowered Ginv Pi x j m l * qTorsionPart Ginv Pi x l k m) +
            (2⁻¹ : ℝ) * (∑ l : Fin d, ∑ m : Fin d,
              qTorsionPart Ginv Pi x j m l * rFluxLowered Ginv Pi x l k m) +
            ∑ l : Fin d, ∑ m : Fin d,
              qTorsionPart Ginv Pi x j m l * qTorsionPart Ginv Pi x l k m := by
      simp_rw [hmul, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hmid :
        (∑ i : Fin d, ∑ m : Fin d,
            (rFluxLowered Ginv Pi x j m i * qTorsionPart Ginv Pi x i k m +
              rFluxLowered Ginv Pi x k m i * qTorsionPart Ginv Pi x i j m)) =
          (∑ i : Fin d, ∑ m : Fin d,
              rFluxLowered Ginv Pi x j m i * qTorsionPart Ginv Pi x i k m) +
            ∑ i : Fin d, ∑ m : Fin d,
              rFluxLowered Ginv Pi x k m i * qTorsionPart Ginv Pi x i j m := by
      simp_rw [Finset.sum_add_distrib]
    rw [hsplit, sum_qTorsionPart_mul_rFluxLowered_swap hPi hdet j k, hmid]
    ring
  rw [contravariantRicciCoord_def]
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h2_rew, h3_rew, h4_rew]
  simp_rw [hdGam, mul_add, Finset.sum_add_distrib]
  have hRicG : contravariantSymRicciCoord Ginv Pi x j k =
      (∑ l : Fin d, ∑ m : Fin d,
          (Ginv x + Pi x) l m * coordDeriv m (fun y ↦ contravariantSymConn Ginv Pi y j k l) x -
        ∑ l : Fin d, ∑ m : Fin d,
          (Ginv x + Pi x) j m * coordDeriv m (fun y ↦ contravariantSymConn Ginv Pi y l k l) x) +
      (∑ m : Fin d, (∑ l : Fin d, contravariantSymConn Ginv Pi x l m l) *
          contravariantSymConn Ginv Pi x j k m -
        ∑ l : Fin d, ∑ m : Fin d,
          contravariantSymConn Ginv Pi x j m l * contravariantSymConn Ginv Pi x l k m) := by
    rw [contravariantSymRicciCoord_def]
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    congr 1; congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ by rw [← Finset.sum_mul]
  have hdiv_expand : contravariantDivSym21 Ginv Pi D x j k =
      (∑ l : Fin d, ∑ m : Fin d, (Ginv x + Pi x) l m * coordDeriv m (fun y ↦ D y j k l) x) +
      (∑ m : Fin d, (∑ l : Fin d, contravariantSymConn Ginv Pi x l m l) * D x j k m) -
      (∑ l : Fin d, ∑ m : Fin d, contravariantSymConn Ginv Pi x l j m * D x m k l) -
      (∑ l : Fin d, ∑ m : Fin d, contravariantSymConn Ginv Pi x l k m * D x j m l) := by
    simp only [contravariantDivSym21, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    congr 1; congr 1; congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ by rw [← Finset.sum_mul]
  have hDD' :
      (∑ l : Fin d, ∑ m : Fin d, D x j m l * D x l k m) =
        (4⁻¹ : ℝ) * ∑ l : Fin d, ∑ m : Fin d,
            rFluxLowered Ginv Pi x j m l * rFluxLowered Ginv Pi x l k m +
          (2⁻¹ : ℝ) * (∑ i : Fin d, ∑ m : Fin d,
              rFluxLowered Ginv Pi x j m i * qTorsionPart Ginv Pi x i k m) +
          (2⁻¹ : ℝ) * (∑ i : Fin d, ∑ m : Fin d,
              rFluxLowered Ginv Pi x k m i * qTorsionPart Ginv Pi x i j m) +
          ∑ i : Fin d, ∑ m : Fin d,
            qTorsionPart Ginv Pi x j m i * qTorsionPart Ginv Pi x i k m := by
    rw [hDD]
    simp_rw [Finset.sum_add_distrib]
    ring
  linarith [hRicG, hdiv_expand, hdiv_D, hDD']

end ContravariantRicciDecomposition

/-! ### 2. Trace & symmetry of `Ric_G` (line 682), half-densities (line 691), and `D̃_G` (695) -/

section HalfDensityAndSymCurvature

variable {d : ℕ}

private lemma diff_prod {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    DifferentiableAt ℝ (fun y ↦ ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hrew : (fun y ↦ ∏ i ∈ insert a s, f i y) = fun y ↦ f a y * ∏ i ∈ s, f i y := by
      ext y; exact Finset.prod_insert ha
    rw [hrew]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasDerivAt_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℝ → ℝ} {f' : ι → ℝ} {t₀ : ℝ} (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t₀) :
    HasDerivAt (fun t ↦ ∏ i ∈ s, f i t)
      (∑ i ∈ s, (∏ j ∈ s.erase i, f j t₀) * f' i) t₀ := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t₀ (1 : ℝ)
  | insert a s ha ih =>
    have hrew : (fun t ↦ ∏ i ∈ insert a s, f i t) = fun t ↦ f a t * ∏ i ∈ s, f i t := by
      ext t; exact Finset.prod_insert ha
    rw [hrew]
    have h1 := (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    convert h1 using 1
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
      rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha])]
      ring

private lemma diffAt_matrix_det {Ginv : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hG : ∀ a b, DifferentiableAt ℝ (fun y ↦ Ginv y a b) x) :
    DifferentiableAt ℝ (fun y ↦ (Ginv y).det) x := by
  have hunit : ∀ (u : ℤˣ) (r : ℝ), u • r = ((u : ℤ) : ℝ) * r := fun u r ↦ by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  have hrew : (fun y ↦ (Ginv y).det) =
      fun y ↦ ∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ i : Fin d, Ginv y (σ i) i := by
    ext y; simp [Matrix.det_apply, hunit]
  rw [hrew]
  exact diff_sum Finset.univ fun σ _ ↦ (differentiableAt_const _).mul
    (diff_prod Finset.univ fun i _ ↦ hG (σ i) i)

private lemma hasDerivAt_coordLine {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) (m : Fin d) :
    HasDerivAt (fun t : ℝ ↦ f (x + t • EuclideanSpace.single m 1)) (coordDeriv m f x) 0 := by
  have hγ : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.single m 1)
      (EuclideanSpace.single m 1) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single m (1 : ℝ))).const_add x
    simpa only [id_eq, one_smul] using h1
  have hx0 : x + (0 : ℝ) • EuclideanSpace.single m 1 = x := by simp
  have hf' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • EuclideanSpace.single m 1) := by
    rw [hx0]; exact hf.hasFDerivAt
  rw [coordDeriv_def]
  exact hf'.comp_hasDerivAt (0 : ℝ) hγ

private lemma coordDeriv_det_eq {Ginv : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hG : ∀ a b, DifferentiableAt ℝ (fun y ↦ Ginv y a b) x)
    (hdet : IsUnit (Ginv x).det) (m : Fin d) :
    coordDeriv m (fun y ↦ (Ginv y).det) x =
      (Ginv x).det * ∑ a : Fin d, ∑ b : Fin d,
        (Ginv x)⁻¹ a b * coordDeriv m (fun y ↦ Ginv y b a) x := by
  let M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ := fun y ↦ (Ginv x)⁻¹ * Ginv y
  have hM0 : M x = 1 := nonsing_inv_mul (Ginv x) hdet
  have hM_df (a b : Fin d) : DifferentiableAt ℝ (fun y ↦ M y a b) x := by
    have hrew : (fun y ↦ M y a b) = fun y ↦ ∑ p : Fin d, (Ginv x)⁻¹ a p * Ginv y p b := by
      ext y; simp [M, Matrix.mul_apply]
    rw [hrew]
    exact diff_sum Finset.univ fun p _ ↦ (differentiableAt_const _).mul (hG p b)
  have hM_deriv (a b : Fin d) :
      coordDeriv m (fun y ↦ M y a b) x =
        ∑ p : Fin d, (Ginv x)⁻¹ a p * coordDeriv m (fun y ↦ Ginv y p b) x := by
    have hrew : (fun y ↦ M y a b) = fun y ↦ ∑ p : Fin d, (Ginv x)⁻¹ a p * Ginv y p b := by
      ext y; simp [M, Matrix.mul_apply]
    have hcs := coordDeriv_sum Finset.univ (f := fun p y ↦ (Ginv x)⁻¹ a p * Ginv y p b) m
      fun p _ ↦ (differentiableAt_const _).mul (hG p b)
    rw [hrew, hcs]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simpa [smul_eq_mul] using coordDeriv_const_smul m ((Ginv x)⁻¹ a p) (hG p b)
  have hunit : ∀ (u : ℤˣ) (r : ℝ), u • r = ((u : ℤ) : ℝ) * r := fun u r ↦ by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  have hdet_eq (y : EuclideanSpace ℝ (Fin d)) : (Ginv y).det = (Ginv x).det * (M y).det := by
    have hmul : Ginv x * M y = Ginv y := by
      simp [M, ← Matrix.mul_assoc, mul_nonsing_inv (Ginv x) hdet]
    rw [← hmul, Matrix.det_mul]
  have hline_lhs : HasDerivAt (fun t : ℝ ↦ (Ginv (x + t • EuclideanSpace.single m 1)).det)
      (coordDeriv m (fun y ↦ (Ginv y).det) x) 0 :=
    hasDerivAt_coordLine (diffAt_matrix_det hG) m
  have hprod_deriv (σ : Equiv.Perm (Fin d)) :
      HasDerivAt (fun t : ℝ ↦ ∏ i : Fin d, M (x + t • EuclideanSpace.single m 1) (σ i) i)
        (∑ i : Fin d, (∏ j ∈ Finset.univ.erase i, M x (σ j) j) *
          coordDeriv m (fun y ↦ M y (σ i) i) x) 0 := by
    simpa only [zero_smul, add_zero] using
      hasDerivAt_prod Finset.univ fun i _ ↦ hasDerivAt_coordLine (hM_df (σ i) i) m
  have hline_M :
      HasDerivAt (fun t : ℝ ↦ (M (x + t • EuclideanSpace.single m 1)).det)
        (∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∑ i : Fin d, (∏ j ∈ Finset.univ.erase i, M x (σ j) j) *
            coordDeriv m (fun y ↦ M y (σ i) i) x) 0 := by
    have hrew : (fun t : ℝ ↦ (M (x + t • EuclideanSpace.single m 1)).det) =
        fun t : ℝ ↦ ∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ i : Fin d, M (x + t • EuclideanSpace.single m 1) (σ i) i := by
      ext t; simp [Matrix.det_apply, hunit]
    rw [hrew]
    exact HasDerivAt.fun_sum fun σ _ ↦ (hprod_deriv σ).const_mul _
  have hline_rhs :
      HasDerivAt (fun t : ℝ ↦ (Ginv (x + t • EuclideanSpace.single m 1)).det)
        ((Ginv x).det * ∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∑ i : Fin d, (∏ j ∈ Finset.univ.erase i, M x (σ j) j) *
            coordDeriv m (fun y ↦ M y (σ i) i) x) 0 := by
    have hrew : (fun t : ℝ ↦ (Ginv (x + t • EuclideanSpace.single m 1)).det) =
        fun t : ℝ ↦ (Ginv x).det * (M (x + t • EuclideanSpace.single m 1)).det :=
      funext fun t ↦ hdet_eq _
    rw [hrew]
    exact hline_M.const_mul _
  rw [hline_lhs.unique hline_rhs]
  congr 1
  have hterm_zero (σ : Equiv.Perm (Fin d)) (hσ : σ ≠ 1) :
      ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∑ i : Fin d, (∏ j ∈ Finset.univ.erase i, M x (σ j) j) *
          coordDeriv m (fun y ↦ M y (σ i) i) x = 0 := by
    have hne : ∃ a : Fin d, σ a ≠ a := by
      by_contra hall; push Not at hall; exact hσ (Equiv.ext hall)
    rcases hne with ⟨a, ha⟩
    have hzero_i (i : Fin d) : (∏ j ∈ Finset.univ.erase i, M x (σ j) j) = 0 := by
      by_cases hia : a = i
      · subst hia
        refine Finset.prod_eq_zero (i := σ a) ?_ ?_
        · exact Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩
        · have hne2 : σ (σ a) ≠ σ a := fun h ↦ ha (σ.injective h)
          rw [hM0, Matrix.one_apply_ne hne2]
      · refine Finset.prod_eq_zero (i := a) ?_ ?_
        · exact Finset.mem_erase.mpr ⟨hia, Finset.mem_univ _⟩
        · rw [hM0, Matrix.one_apply_ne ha]
    simp [hzero_i]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin d)) (fun σ _ hσ ↦ hterm_zero σ hσ)
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [map_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one, id_eq]
  have hone (i : Fin d) : (∏ j ∈ Finset.univ.erase i, M x j j) = 1 :=
    Finset.prod_eq_one fun j _ ↦ by rw [hM0, Matrix.one_apply_eq]
  simp_rw [hone, one_mul, hM_deriv]

/-- General determinant-derivative formula for `∑_k S^{kj}_k` (without positivity assumption). -/
theorem sum_contravariantSymConn_trace_eq_half_det_deriv
    {Ginv : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hGx : (Ginv x).IsSymm) (hdet : IsUnit (Ginv x).det)
    (hG : ∀ a b, DifferentiableAt ℝ (fun y ↦ Ginv y a b) x) (j : Fin d) :
    ∑ k : Fin d, contravariantSymConn Ginv Pi x k j k =
      (2⁻¹ : ℝ) * ((Ginv x).det)⁻¹ * ∑ m : Fin d,
        (Ginv x + Pi x) j m * coordDeriv m (fun y ↦ (Ginv y).det) x := by
  have hdet_deriv (m : Fin d) :
      ((Ginv x).det)⁻¹ * coordDeriv m (fun y ↦ (Ginv y).det) x =
        ∑ k : Fin d, ∑ l : Fin d, (Ginv x)⁻¹ k l * coordDeriv m (fun y ↦ Ginv y l k) x := by
    rw [coordDeriv_det_eq hG hdet m, ← mul_assoc, inv_mul_cancel₀ hdet.ne_zero, one_mul]
  have hchr :
      (∑ k : Fin d, contravariantChristoffel Ginv x k j k) =
        (2⁻¹ : ℝ) * ∑ m : Fin d, Ginv x j m *
          ∑ k : Fin d, ∑ l : Fin d, (Ginv x)⁻¹ k l * coordDeriv m (fun y ↦ Ginv y l k) x := by
    simp only [contravariantChristoffel_def, ← Finset.mul_sum]
    congr 1
    have hexpand :
        (∑ k : Fin d, ∑ l : Fin d, (Ginv x)⁻¹ k l * ∑ m : Fin d,
            (Ginv x k m * coordDeriv m (fun y ↦ Ginv y j l) x +
              Ginv x j m * coordDeriv m (fun y ↦ Ginv y l k) x -
              Ginv x l m * coordDeriv m (fun y ↦ Ginv y j k) x)) =
          (∑ k : Fin d, ∑ l : Fin d, ∑ m : Fin d,
              (Ginv x)⁻¹ k l * (Ginv x k m * coordDeriv m (fun y ↦ Ginv y j l) x)) +
            (∑ k : Fin d, ∑ l : Fin d, ∑ m : Fin d,
              (Ginv x)⁻¹ k l * (Ginv x j m * coordDeriv m (fun y ↦ Ginv y l k) x)) -
            (∑ k : Fin d, ∑ l : Fin d, ∑ m : Fin d,
              (Ginv x)⁻¹ k l * (Ginv x l m * coordDeriv m (fun y ↦ Ginv y j k) x)) := by
      simp only [Finset.mul_sum, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hexpand]
    have h1 :
        (∑ k : Fin d, ∑ l : Fin d, ∑ m : Fin d,
            (Ginv x)⁻¹ k l * (Ginv x k m * coordDeriv m (fun y ↦ Ginv y j l) x)) =
          ∑ l : Fin d, coordDeriv l (fun y ↦ Ginv y j l) x := by
      rw [Finset.sum_comm]
      have hmid :
          (∑ l : Fin d, ∑ k : Fin d, ∑ m : Fin d,
              (Ginv x)⁻¹ k l * (Ginv x k m * coordDeriv m (fun y ↦ Ginv y j l) x)) =
            ∑ l : Fin d, ∑ m : Fin d,
              (∑ k : Fin d, (Ginv x)⁻¹ l k * Ginv x k m) *
                coordDeriv m (fun y ↦ Ginv y j l) x := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [inv_symm_apply hGx l k]; ring
      rw [hmid]
      simp only [sum_inv_mul_eq_ite hdet, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
    have h3 :
        (∑ k : Fin d, ∑ l : Fin d, ∑ m : Fin d,
            (Ginv x)⁻¹ k l * (Ginv x l m * coordDeriv m (fun y ↦ Ginv y j k) x)) =
          ∑ k : Fin d, coordDeriv k (fun y ↦ Ginv y j k) x := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_comm]
      have hmid :
          (∑ m : Fin d, ∑ l : Fin d,
              (Ginv x)⁻¹ k l * (Ginv x l m * coordDeriv m (fun y ↦ Ginv y j k) x)) =
            ∑ m : Fin d, (∑ l : Fin d, (Ginv x)⁻¹ k l * Ginv x l m) *
              coordDeriv m (fun y ↦ Ginv y j k) x := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hmid]
      simp only [sum_inv_mul_eq_ite hdet, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
    have h2 :
        (∑ k : Fin d, ∑ l : Fin d, ∑ m : Fin d,
            (Ginv x)⁻¹ k l * (Ginv x j m * coordDeriv m (fun y ↦ Ginv y l k) x)) =
          ∑ m : Fin d, Ginv x j m *
            ∑ k : Fin d, ∑ l : Fin d, (Ginv x)⁻¹ k l * coordDeriv m (fun y ↦ Ginv y l k) x := by
      have hswap :
          (∑ k : Fin d, ∑ l : Fin d, ∑ m : Fin d,
              (Ginv x)⁻¹ k l * (Ginv x j m * coordDeriv m (fun y ↦ Ginv y l k) x)) =
            ∑ k : Fin d, ∑ m : Fin d, ∑ l : Fin d,
              (Ginv x)⁻¹ k l * (Ginv x j m * coordDeriv m (fun y ↦ Ginv y l k) x) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [hswap, Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1, h3, add_sub_cancel_left, h2]
  have hbiv :
      (∑ k : Fin d, bivectorMetricShift Ginv Pi x k j k) =
        (2⁻¹ : ℝ) * ∑ m : Fin d, Pi x j m *
          ∑ k : Fin d, ∑ l : Fin d, (Ginv x)⁻¹ k l * coordDeriv m (fun y ↦ Ginv y l k) x := by
    rw [sum_bivectorMetricShift_trace Pi hGx j]
    congr 1
    calc
      (∑ l : Fin d, ∑ m : Fin d,
          (Ginv x)⁻¹ l m * ∑ p : Fin d, Pi x j p * coordDeriv p (fun y ↦ Ginv y l m) x)
          = ∑ p : Fin d, Pi x j p *
              ∑ l : Fin d, ∑ m : Fin d, (Ginv x)⁻¹ l m * coordDeriv p (fun y ↦ Ginv y l m) x := by
            simp_rw [Finset.mul_sum]
            have hs1 :
                (∑ l : Fin d, ∑ m : Fin d, ∑ p : Fin d,
                    (Ginv x)⁻¹ l m * (Pi x j p * coordDeriv p (fun y ↦ Ginv y l m) x)) =
                  ∑ l : Fin d, ∑ p : Fin d, ∑ m : Fin d,
                    (Ginv x)⁻¹ l m * (Pi x j p * coordDeriv p (fun y ↦ Ginv y l m) x) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            rw [hs1, Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ m : Fin d, Pi x j m *
            ∑ k : Fin d, ∑ l : Fin d, (Ginv x)⁻¹ k l * coordDeriv m (fun y ↦ Ginv y l k) x := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          congr 1
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
            rw [inv_symm_apply hGx l k]
  simp_rw [contravariantSymConn_def, Finset.sum_add_distrib, hchr, hbiv, ← hdet_deriv]
  simp_rw [Matrix.add_apply, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  refine congrArg₂ (· + ·) ?_ ?_ <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma coordDeriv_log_det_eq {Ginv : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hG : ∀ a b, DifferentiableAt ℝ (fun y ↦ Ginv y a b) x)
    (hdet_ne : (Ginv x).det ≠ 0) (m : Fin d) :
    coordDeriv m (fun y ↦ Real.log (Ginv y).det) x =
      ((Ginv x).det)⁻¹ * coordDeriv m (fun y ↦ (Ginv y).det) x := by
  have hdf := diffAt_matrix_det hG
  have hlog := (hdf.hasFDerivAt.log hdet_ne).fderiv
  rw [coordDeriv_def, hlog, smul_apply, smul_eq_mul, ← coordDeriv_def]

/-- **Line 682 trace identity**:
`∑_k (Γ_G^{kj}_k + 𝒴^{kj}_k) = 1/2 ∑_l (G⁻¹ + Π)^{jl} ∂_l (ln det G⁻¹)`. -/
theorem sum_contravariantSymConn_trace_eq_half_log_det
    {Ginv : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hGx : (Ginv x).IsSymm) (hdet_ne : (Ginv x).det ≠ 0)
    (hG : ∀ a b, DifferentiableAt ℝ (fun y ↦ Ginv y a b) x) (j : Fin d) :
    ∑ k : Fin d, contravariantSymConn Ginv Pi x k j k =
      (2⁻¹ : ℝ) * ∑ m : Fin d,
        (Ginv x + Pi x) j m * coordDeriv m (fun y ↦ Real.log (Ginv y).det) x := by
  rw [sum_contravariantSymConn_trace_eq_half_det_deriv Pi hGx hdet_ne.isUnit hG j, mul_assoc,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [coordDeriv_log_det_eq hG hdet_ne m]
  ring

/-- **Line 682 antisymmetry defect of `Ric_G`**:
`Ric_G^{jk} - Ric_G^{kj} = -1/2 ∑_n [ρ^j, ρ^k]^n ∂_n (ln det G⁻¹)` where `ρ^j = (G⁻¹ + Π)^{j •}`. -/
theorem contravariantSymRicciCoord_sub_swap
    {Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hG : ∀ y, (Ginv y).IsSymm) (hdet_ne : (Ginv x).det ≠ 0)
    (hG_cd : ∀ a b, ContDiffAt ℝ 2 (fun y ↦ Ginv y a b) x)
    (hPi_cd : ∀ a b, ContDiffAt ℝ 1 (fun y ↦ Pi y a b) x) (j k : Fin d) :
    contravariantSymRicciCoord Ginv Pi x j k - contravariantSymRicciCoord Ginv Pi x k j =
      -(2⁻¹ : ℝ) * ∑ n : Fin d,
        coordLieBracket (fun y m ↦ (Ginv y + Pi y) j m)
          (fun y m ↦ (Ginv y + Pi y) k m) x n *
          coordDeriv n (fun y ↦ Real.log (Ginv y).det) x := by
  have hG1 : ∀ a b, ContDiffAt ℝ 1 (fun y ↦ Ginv y a b) x :=
    fun a b ↦ (hG_cd a b).of_le (by norm_num)
  have hdet_cd : ContDiffAt ℝ 2 (fun y ↦ (Ginv y).det) x := contDiffAt_matrix_det hG_cd
  have hlog_cd : ContDiffAt ℝ 2 (fun y ↦ Real.log (Ginv y).det) x := hdet_cd.log hdet_ne
  have hdet_ev : ∀ᶠ y in 𝓝 x, (Ginv y).det ≠ 0 :=
    (hdet_cd.continuousAt).eventually_ne hdet_ne
  have hG1_ev : ∀ᶠ y in 𝓝 x, ∀ a b : Fin d, DifferentiableAt ℝ (fun z ↦ Ginv z a b) y :=
    Filter.eventually_all.mpr fun a ↦ Filter.eventually_all.mpr fun b ↦
      ((hG1 a b).eventually (by simp)).mono fun _ h ↦ h.differentiableAt one_ne_zero
  have htr_ev (a : Fin d) :
      (fun y ↦ ∑ l : Fin d, contravariantSymConn Ginv Pi y l a l) =ᶠ[𝓝 x]
        fun y ↦ (2⁻¹ : ℝ) * ∑ n : Fin d,
          (Ginv y + Pi y) a n * coordDeriv n (fun z ↦ Real.log (Ginv z).det) y := by
    filter_upwards [hdet_ev, hG1_ev] with y hy hyG
    exact sum_contravariantSymConn_trace_eq_half_log_det Pi (hG y) hy hyG a
  have hA_df (a n : Fin d) : DifferentiableAt ℝ (fun y ↦ (Ginv y + Pi y) a n) x := by
    have heq : (fun y ↦ (Ginv y + Pi y) a n) = fun y ↦ Ginv y a n + Pi y a n := rfl
    rw [heq]
    exact ((hG1 a n).differentiableAt one_ne_zero).add ((hPi_cd a n).differentiableAt one_ne_zero)
  have hdlog_df (n : Fin d) :
      DifferentiableAt ℝ (coordDeriv n (fun z ↦ Real.log (Ginv z).det)) x :=
    diffAt_coordDeriv_of_c2 hlog_cd n
  have hd_tr (a m : Fin d) :
      coordDeriv m (fun y ↦ ∑ l : Fin d, contravariantSymConn Ginv Pi y l a l) x =
        (2⁻¹ : ℝ) * ∑ n : Fin d,
          (coordDeriv m (fun y ↦ (Ginv y + Pi y) a n) x *
              coordDeriv n (fun z ↦ Real.log (Ginv z).det) x +
            (Ginv x + Pi x) a n *
              coordDeriv m (coordDeriv n (fun z ↦ Real.log (Ginv z).det)) x) := by
    rw [coordDeriv_def, (htr_ev a).fderiv_eq, ← coordDeriv_def]
    have hd_sum : DifferentiableAt ℝ
        (fun y ↦ ∑ n : Fin d, (Ginv y + Pi y) a n *
          coordDeriv n (fun z ↦ Real.log (Ginv z).det) y) x :=
      diff_sum Finset.univ fun n _ ↦ (hA_df a n).mul (hdlog_df n)
    have hsmul := coordDeriv_const_smul m (2⁻¹ : ℝ) hd_sum
    simp only [smul_eq_mul] at hsmul
    have hcs := coordDeriv_sum Finset.univ
      (f := fun n y ↦ (Ginv y + Pi y) a n * coordDeriv n (fun z ↦ Real.log (Ginv z).det) y) m
      fun n _ ↦ (hA_df a n).mul (hdlog_df n)
    rw [hsmul, hcs]
    congr 1
    exact Finset.sum_congr rfl fun n _ ↦ coordDeriv_mul m (hA_df a n) (hdlog_df n)
  have hInv_df (a b : Fin d) : DifferentiableAt ℝ (fun y ↦ (Ginv y)⁻¹ a b) x :=
    diffAt_Ginv_inv hG1 hdet_ne.isUnit a b
  have hS_df (a b c : Fin d) :
      DifferentiableAt ℝ (fun y ↦ contravariantSymConn Ginv Pi y a b c) x := by
    have hGdf (p q : Fin d) := (hG1 p q).differentiableAt one_ne_zero
    have hPdf (p q : Fin d) := (hPi_cd p q).differentiableAt one_ne_zero
    simp only [contravariantSymConn_def, contravariantChristoffel_def, bivectorMetricShift_def]
    refine (differentiableAt_const _ |>.mul (diff_sum Finset.univ fun l _ ↦ (hInv_df c l).mul
      (diff_sum Finset.univ fun m _ ↦
        (((hGdf a m).mul (diffAt_coordDeriv_of_c2 (hG_cd b l) m)).add
          ((hGdf b m).mul (diffAt_coordDeriv_of_c2 (hG_cd l a) m))).sub
          ((hGdf l m).mul (diffAt_coordDeriv_of_c2 (hG_cd b a) m))))).add
      (differentiableAt_const _ |>.mul (diff_sum Finset.univ fun l _ ↦ (hInv_df c l).mul
        (diff_sum Finset.univ fun m _ ↦
          (((hPdf a m).mul (diffAt_coordDeriv_of_c2 (hG_cd b l) m)).add
            ((hPdf b m).mul (diffAt_coordDeriv_of_c2 (hG_cd l a) m))).sub
            ((hPdf l m).mul (diffAt_coordDeriv_of_c2 (hG_cd b a) m)))))
  have hd_S_tr (a m : Fin d) :
      (∑ l : Fin d, coordDeriv m (fun y ↦ contravariantSymConn Ginv Pi y l a l) x) =
        coordDeriv m (fun y ↦ ∑ l : Fin d, contravariantSymConn Ginv Pi y l a l) x :=
    (coordDeriv_sum Finset.univ m fun l _ ↦ hS_df l a l).symm
  have h1_symm :
      (∑ l : Fin d, ∑ m : Fin d,
          (Ginv x + Pi x) l m * coordDeriv m (fun y ↦ contravariantSymConn Ginv Pi y k j l) x) =
        ∑ l : Fin d, ∑ m : Fin d,
          (Ginv x + Pi x) l m * coordDeriv m (fun y ↦ contravariantSymConn Ginv Pi y j k l) x := by
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    have hfn : (fun y ↦ contravariantSymConn Ginv Pi y k j l) =
        fun y ↦ contravariantSymConn Ginv Pi y j k l :=
      funext fun y ↦ contravariantSymConn_symm Pi hG y k j l
    rw [hfn]
  have h3_symm :
      (∑ l : Fin d, ∑ m : Fin d,
          contravariantSymConn Ginv Pi x l m l * contravariantSymConn Ginv Pi x k j m) =
        ∑ l : Fin d, ∑ m : Fin d,
          contravariantSymConn Ginv Pi x l m l * contravariantSymConn Ginv Pi x j k m :=
    Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ by
      rw [contravariantSymConn_symm Pi hG x k j m]
  have h4_symm :
      (∑ l : Fin d, ∑ m : Fin d,
          contravariantSymConn Ginv Pi x k m l * contravariantSymConn Ginv Pi x l j m) =
        ∑ l : Fin d, ∑ m : Fin d,
          contravariantSymConn Ginv Pi x j m l * contravariantSymConn Ginv Pi x l k m := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [contravariantSymConn_symm Pi hG x m k l, contravariantSymConn_symm Pi hG x j l m]
    ring
  have hsplit (a b : Fin d) :
      contravariantSymRicciCoord Ginv Pi x a b =
        (∑ l : Fin d, ∑ m : Fin d,
            (Ginv x + Pi x) l m *
              coordDeriv m (fun y ↦ contravariantSymConn Ginv Pi y a b l) x) -
          (∑ m : Fin d, (Ginv x + Pi x) a m *
              (∑ l : Fin d, coordDeriv m (fun y ↦ contravariantSymConn Ginv Pi y l b l) x)) +
          (∑ l : Fin d, ∑ m : Fin d,
              contravariantSymConn Ginv Pi x l m l * contravariantSymConn Ginv Pi x a b m) -
          (∑ l : Fin d, ∑ m : Fin d,
              contravariantSymConn Ginv Pi x a m l * contravariantSymConn Ginv Pi x l b m) := by
    rw [contravariantSymRicciCoord_def]
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hterm2 :
        (∑ l : Fin d, ∑ m : Fin d,
            (Ginv x + Pi x) a m * coordDeriv m (fun y ↦ contravariantSymConn Ginv Pi y l b l) x) =
          ∑ m : Fin d, (Ginv x + Pi x) a m *
            ∑ l : Fin d, coordDeriv m (fun y ↦ contravariantSymConn Ginv Pi y l b l) x := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hterm2]
    ring
  rw [hsplit j k, hsplit k j, h1_symm, h3_symm, h4_symm]
  simp_rw [hd_S_tr, hd_tr]
  have hmix_comm :
      (∑ m : Fin d, (Ginv x + Pi x) j m *
          ((2⁻¹ : ℝ) * ∑ n : Fin d, (Ginv x + Pi x) k n *
            coordDeriv m (coordDeriv n (fun z ↦ Real.log (Ginv z).det)) x)) =
        ∑ m : Fin d, (Ginv x + Pi x) k m *
          ((2⁻¹ : ℝ) * ∑ n : Fin d, (Ginv x + Pi x) j n *
            coordDeriv m (coordDeriv n (fun z ↦ Real.log (Ginv z).det)) x) := by
    have hL :
        (∑ m : Fin d, (Ginv x + Pi x) j m *
            ((2⁻¹ : ℝ) * ∑ n : Fin d, (Ginv x + Pi x) k n *
              coordDeriv m (coordDeriv n (fun z ↦ Real.log (Ginv z).det)) x)) =
          (2⁻¹ : ℝ) * ∑ m : Fin d, ∑ n : Fin d,
            (Ginv x + Pi x) j m * (Ginv x + Pi x) k n *
              coordDeriv m (coordDeriv n (fun z ↦ Real.log (Ginv z).det)) x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hR :
        (∑ m : Fin d, (Ginv x + Pi x) k m *
            ((2⁻¹ : ℝ) * ∑ n : Fin d, (Ginv x + Pi x) j n *
              coordDeriv m (coordDeriv n (fun z ↦ Real.log (Ginv z).det)) x)) =
          (2⁻¹ : ℝ) * ∑ m : Fin d, ∑ n : Fin d,
            (Ginv x + Pi x) k m * (Ginv x + Pi x) j n *
              coordDeriv m (coordDeriv n (fun z ↦ Real.log (Ginv z).det)) x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hL, hR]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    rw [coordDeriv_comm hlog_cd n m]
    ring
  have hexp (a b : Fin d) :
      (∑ m : Fin d, (Ginv x + Pi x) a m *
          ((2⁻¹ : ℝ) * ∑ n : Fin d,
            (coordDeriv m (fun y ↦ (Ginv y + Pi y) b n) x *
                coordDeriv n (fun z ↦ Real.log (Ginv z).det) x +
              (Ginv x + Pi x) b n *
                coordDeriv m (coordDeriv n (fun z ↦ Real.log (Ginv z).det)) x))) =
        (2⁻¹ : ℝ) * ∑ m : Fin d, ∑ n : Fin d,
            (Ginv x + Pi x) a m * coordDeriv m (fun y ↦ (Ginv y + Pi y) b n) x *
              coordDeriv n (fun z ↦ Real.log (Ginv z).det) x +
          ∑ m : Fin d, (Ginv x + Pi x) a m *
            ((2⁻¹ : ℝ) * ∑ n : Fin d, (Ginv x + Pi x) b n *
              coordDeriv m (coordDeriv n (fun z ↦ Real.log (Ginv z).det)) x) := by
    have hstep (m : Fin d) :
        (Ginv x + Pi x) a m *
            ((2⁻¹ : ℝ) * ∑ n : Fin d,
              (coordDeriv m (fun y ↦ (Ginv y + Pi y) b n) x *
                  coordDeriv n (fun z ↦ Real.log (Ginv z).det) x +
                (Ginv x + Pi x) b n *
                  coordDeriv m (coordDeriv n (fun z ↦ Real.log (Ginv z).det)) x)) =
          (2⁻¹ : ℝ) * (∑ n : Fin d,
              (Ginv x + Pi x) a m * coordDeriv m (fun y ↦ (Ginv y + Pi y) b n) x *
                coordDeriv n (fun z ↦ Real.log (Ginv z).det) x) +
            (Ginv x + Pi x) a m * ((2⁻¹ : ℝ) * ∑ n : Fin d, (Ginv x + Pi x) b n *
                coordDeriv m (coordDeriv n (fun z ↦ Real.log (Ginv z).det)) x) := by
      rw [Finset.sum_add_distrib, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp j k, hexp k j, hmix_comm]
  have hlie :
      (∑ n : Fin d, coordLieBracket (fun y m ↦ (Ginv y + Pi y) j m)
          (fun y m ↦ (Ginv y + Pi y) k m) x n *
          coordDeriv n (fun y ↦ Real.log (Ginv y).det) x) =
        (∑ m : Fin d, ∑ n : Fin d,
            (Ginv x + Pi x) j m * coordDeriv m (fun y ↦ (Ginv y + Pi y) k n) x *
              coordDeriv n (fun z ↦ Real.log (Ginv z).det) x) -
          ∑ m : Fin d, ∑ n : Fin d,
            (Ginv x + Pi x) k m * coordDeriv m (fun y ↦ (Ginv y + Pi y) j n) x *
              coordDeriv n (fun z ↦ Real.log (Ginv z).det) x := by
    simp_rw [coordLieBracket_def, Finset.sum_mul, sub_mul, Finset.sum_sub_distrib]
    exact congrArg₂ (· - ·) Finset.sum_comm Finset.sum_comm
  rw [hlie]
  ring

/-- Symmetry `Ric_G^{kj} = Ric_G^{jk}` whenever the anchor coordinate commutator `[ρ^j, ρ^k]`
vanishes. -/
theorem contravariantSymRicciCoord_symm_of_anchor_bracket_zero
    {Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hG : ∀ y, (Ginv y).IsSymm) (hdet_ne : (Ginv x).det ≠ 0)
    (hG_cd : ∀ a b, ContDiffAt ℝ 2 (fun y ↦ Ginv y a b) x)
    (hPi_cd : ∀ a b, ContDiffAt ℝ 1 (fun y ↦ Pi y a b) x) {j k : Fin d}
    (hbr : ∀ n : Fin d, coordLieBracket (fun y m ↦ (Ginv y + Pi y) j m)
      (fun y m ↦ (Ginv y + Pi y) k m) x n = 0) :
    contravariantSymRicciCoord Ginv Pi x k j = contravariantSymRicciCoord Ginv Pi x j k := by
  have h := contravariantSymRicciCoord_sub_swap hG hdet_ne hG_cd hPi_cd j k
  simp_rw [hbr, zero_mul, Finset.sum_const_zero, mul_zero] at h
  linarith

/-- Symmetry `Ric_G^{kj} = Ric_G^{jk}` whenever `∂_n (ln det G⁻¹) = 0` at `x` (allowing arbitrary
non-commuting anchors and non-vanishing fluxes `Q, R, T`). -/
theorem contravariantSymRicciCoord_symm_of_logDet_deriv_zero
    {Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hG : ∀ y, (Ginv y).IsSymm) (hdet_ne : (Ginv x).det ≠ 0)
    (hG_cd : ∀ a b, ContDiffAt ℝ 2 (fun y ↦ Ginv y a b) x)
    (hPi_cd : ∀ a b, ContDiffAt ℝ 1 (fun y ↦ Pi y a b) x)
    (hlog : ∀ n : Fin d, coordDeriv n (fun y ↦ Real.log (Ginv y).det) x = 0) (j k : Fin d) :
    contravariantSymRicciCoord Ginv Pi x k j = contravariantSymRicciCoord Ginv Pi x j k := by
  have h := contravariantSymRicciCoord_sub_swap hG hdet_ne hG_cd hPi_cd j k
  simp_rw [hlog, mul_zero, Finset.sum_const_zero, mul_zero] at h
  linarith

/-- Symmetry `Ric_G^{kj} = Ric_G^{jk}` on any unimodular (constant-determinant) metric background
`∀ y, (Ginv y).det = c` with `c ≠ 0`. -/
theorem contravariantSymRicciCoord_symm_of_det_const
    {Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {c : ℝ} (hc : c ≠ 0) (hdet : ∀ y, (Ginv y).det = c)
    (hG : ∀ y, (Ginv y).IsSymm)
    (hG_cd : ∀ a b, ContDiffAt ℝ 2 (fun y ↦ Ginv y a b) x)
    (hPi_cd : ∀ a b, ContDiffAt ℝ 1 (fun y ↦ Pi y a b) x) (j k : Fin d) :
    contravariantSymRicciCoord Ginv Pi x k j = contravariantSymRicciCoord Ginv Pi x j k := by
  refine contravariantSymRicciCoord_symm_of_logDet_deriv_zero hG (by rw [hdet x]; exact hc)
    hG_cd hPi_cd (fun n ↦ ?_) j k
  simp_rw [hdet]
  exact coordDeriv_const n (Real.log c) x

/-- **Repaired Line 691 half-density identity**:
`(G⁻¹ + Π)^{jl} ∂_l (√det G⁻¹ w) = √det G⁻¹ ((∑_k S^{kj}_k) w + (G⁻¹ + Π)^{jl} ∂_l w)`. -/
theorem anchor_coordDeriv_sqrtDet_mul
    {Ginv : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (w : EuclideanSpace ℝ (Fin d) → ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hGx : (Ginv x).IsSymm) (hpos : 0 < (Ginv x).det)
    (hG : ∀ a b, DifferentiableAt ℝ (fun y ↦ Ginv y a b) x) (hw : DifferentiableAt ℝ w x)
    (j : Fin d) :
    (∑ l : Fin d, (Ginv x + Pi x) j l *
        coordDeriv l (fun y ↦ Real.sqrt (Ginv y).det * w y) x) =
      Real.sqrt (Ginv x).det *
        ((∑ k : Fin d, contravariantSymConn Ginv Pi x k j k) * w x +
          ∑ l : Fin d, (Ginv x + Pi x) j l * coordDeriv l w x) := by
  have hdet_df : DifferentiableAt ℝ (fun y ↦ (Ginv y).det) x := diffAt_matrix_det hG
  have hsqrt_df : DifferentiableAt ℝ (fun y ↦ Real.sqrt (Ginv y).det) x :=
    hdet_df.sqrt hpos.ne'
  have hsqrt_sq : Real.sqrt (Ginv x).det * Real.sqrt (Ginv x).det = (Ginv x).det :=
    Real.mul_self_sqrt hpos.le
  have hsqrt_ne : Real.sqrt (Ginv x).det ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  have hdsqrt (l : Fin d) :
      coordDeriv l (fun y ↦ Real.sqrt (Ginv y).det) x =
        (2⁻¹ : ℝ) * Real.sqrt (Ginv x).det * ((Ginv x).det)⁻¹ *
          coordDeriv l (fun y ↦ (Ginv y).det) x := by
    have hs := congrArg (· (EuclideanSpace.single l 1)) (fderiv_sqrt hdet_df hpos.ne')
    rw [coordDeriv_def, hs, smul_apply, smul_eq_mul, ← coordDeriv_def]
    have hinv_eq : (1 / (2 * Real.sqrt (Ginv x).det)) =
        (2⁻¹ : ℝ) * Real.sqrt (Ginv x).det * ((Ginv x).det)⁻¹ := by
      field_simp [hsqrt_ne, hpos.ne']
      linarith [hsqrt_sq]
    rw [hinv_eq]
  have hterm (l : Fin d) :
      coordDeriv l (fun y ↦ Real.sqrt (Ginv y).det * w y) x =
        (2⁻¹ : ℝ) * Real.sqrt (Ginv x).det * ((Ginv x).det)⁻¹ *
            coordDeriv l (fun y ↦ (Ginv y).det) x * w x +
          Real.sqrt (Ginv x).det * coordDeriv l w x := by
    rw [coordDeriv_mul l hsqrt_df hw, hdsqrt l]
  simp_rw [hterm, mul_add, Finset.sum_add_distrib]
  rw [sum_contravariantSymConn_trace_eq_half_det_deriv Pi hGx hpos.ne'.isUnit hG j]
  congr 1
  · rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Repaired Line 691 divergence identity**:
`√det G⁻¹ D̃_G^i U_i = ∑_l ∂_l (∑_j (G⁻¹ + Π)^{jl} √det G⁻¹ U_j)`
`- ∑_j √det G⁻¹ U_j ∑_l ∂_l (G⁻¹ + Π)^{jl}`. -/
theorem sqrtDet_mul_contravariantDivSym1_eq
    {Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (U : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hGx : (Ginv x).IsSymm) (hpos : 0 < (Ginv x).det)
    (hG : ∀ a b, DifferentiableAt ℝ (fun y ↦ Ginv y a b) x)
    (hPi : ∀ a b, DifferentiableAt ℝ (fun y ↦ Pi y a b) x)
    (hU : ∀ j, DifferentiableAt ℝ (fun y ↦ U y j) x) :
    Real.sqrt (Ginv x).det * contravariantDivSym1 Ginv Pi U x =
      (∑ l : Fin d, coordDeriv l
          (fun y ↦ ∑ j : Fin d, (Ginv y + Pi y) j l * Real.sqrt (Ginv y).det * U y j) x) -
        ∑ j : Fin d, Real.sqrt (Ginv x).det * U x j *
          ∑ l : Fin d, coordDeriv l (fun y ↦ (Ginv y + Pi y) j l) x := by
  have hsqrt_df : DifferentiableAt ℝ (fun y ↦ Real.sqrt (Ginv y).det) x :=
    (diffAt_matrix_det hG).sqrt hpos.ne'
  have hA_df (j l : Fin d) : DifferentiableAt ℝ (fun y ↦ (Ginv y + Pi y) j l) x := by
    have heq : (fun y ↦ (Ginv y + Pi y) j l) = fun y ↦ Ginv y j l + Pi y j l := rfl
    rw [heq]; exact (hG j l).add (hPi j l)
  have hterm_df (j l : Fin d) :
      DifferentiableAt ℝ (fun y ↦ (Ginv y + Pi y) j l * (Real.sqrt (Ginv y).det * U y j)) x :=
    (hA_df j l).mul (hsqrt_df.mul (hU j))
  have hd_total (l : Fin d) :
      coordDeriv l
          (fun y ↦ ∑ j : Fin d, (Ginv y + Pi y) j l * Real.sqrt (Ginv y).det * U y j) x =
        ∑ j : Fin d, (coordDeriv l (fun y ↦ (Ginv y + Pi y) j l) x *
            (Real.sqrt (Ginv x).det * U x j) +
          (Ginv x + Pi x) j l * coordDeriv l (fun y ↦ Real.sqrt (Ginv y).det * U y j) x) := by
    have heq : (fun y ↦ ∑ j : Fin d, (Ginv y + Pi y) j l * Real.sqrt (Ginv y).det * U y j) =
        fun y ↦ ∑ j : Fin d, (Ginv y + Pi y) j l * (Real.sqrt (Ginv y).det * U y j) := by
      ext y; exact Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
    rw [heq, coordDeriv_sum Finset.univ l fun j _ ↦ hterm_df j l]
    exact Finset.sum_congr rfl fun j _ ↦
      coordDeriv_mul l (hA_df j l) (hsqrt_df.mul (hU j))
  have hsum_half :
      (∑ j : Fin d, ∑ l : Fin d,
          (Ginv x + Pi x) j l * coordDeriv l (fun y ↦ Real.sqrt (Ginv y).det * U y j) x) =
        Real.sqrt (Ginv x).det * contravariantDivSym1 Ginv Pi U x := by
    have heach (j : Fin d) :=
      anchor_coordDeriv_sqrtDet_mul Pi (fun y ↦ U y j) hGx hpos hG (hU j) j
    simp_rw [heach, ← Finset.mul_sum]
    congr 1
    rw [contravariantDivSym1]
    simp_rw [Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    have htr : (∑ j : Fin d, (∑ k : Fin d, contravariantSymConn Ginv Pi x k j k) * U x j) =
        ∑ i : Fin d, ∑ a : Fin d, contravariantSymConn Ginv Pi x i a i * U x a := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
    exact htr
  simp_rw [hd_total, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun l j ↦ _ * (Real.sqrt (Ginv x).det * U x j)),
    Finset.sum_comm (f := fun l j ↦ (Ginv x + Pi x) j l * _), hsum_half]
  have hrem :
      (∑ j : Fin d, ∑ l : Fin d,
          coordDeriv l (fun y ↦ (Ginv y + Pi y) j l) x * (Real.sqrt (Ginv x).det * U x j)) =
        ∑ j : Fin d, Real.sqrt (Ginv x).det * U x j *
          ∑ l : Fin d, coordDeriv l (fun y ↦ (Ginv y + Pi y) j l) x := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hrem]; ring

/-- Pure coordinate-divergence form of Line 691 under the divergence-free anchor hypothesis
`∑_l ∂_l (G⁻¹ + Π)^{jl} = 0`. -/
theorem sqrtDet_mul_contravariantDivSym1_eq_of_div_zero
    {Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (U : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hGx : (Ginv x).IsSymm) (hpos : 0 < (Ginv x).det)
    (hG : ∀ a b, DifferentiableAt ℝ (fun y ↦ Ginv y a b) x)
    (hPi : ∀ a b, DifferentiableAt ℝ (fun y ↦ Pi y a b) x)
    (hU : ∀ j, DifferentiableAt ℝ (fun y ↦ U y j) x)
    (hdiv : ∀ j : Fin d, ∑ l : Fin d, coordDeriv l (fun y ↦ (Ginv y + Pi y) j l) x = 0) :
    Real.sqrt (Ginv x).det * contravariantDivSym1 Ginv Pi U x =
      ∑ l : Fin d, coordDeriv l
        (fun y ↦ ∑ j : Fin d, (Ginv y + Pi y) j l * Real.sqrt (Ginv y).det * U y j) x := by
  rw [sqrtDet_mul_contravariantDivSym1_eq U hGx hpos hG hPi hU]
  simp_rw [hdiv, mul_zero, Finset.sum_const_zero, sub_zero]

/-- Metric compatibility `D̃_G^i G^{ab} = 0` of `contravariantSymConn` with `Ginv`. -/
theorem contravariantSymCovDeriv20_inv_eq_zero
    {Ginv : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hG : ∀ y, (Ginv y).IsSymm) (hdet : IsUnit (Ginv x).det)
    (i a b : Fin d) :
    contravariantSymCovDeriv20 Ginv Pi Ginv x i a b = 0 := by
  rw [contravariantSymCovDeriv20, contravariantSymConn_metric_compat Pi hG hdet i a b]
  have h1 :
      (∑ p : Fin d, (contravariantSymConn Ginv Pi x i a p * Ginv x p b +
          contravariantSymConn Ginv Pi x i b p * Ginv x a p)) =
        ∑ c : Fin d, (contravariantSymConn Ginv Pi x i a c * Ginv x c b +
          contravariantSymConn Ginv Pi x i b c * Ginv x a c) := rfl
  rw [h1, sub_self]

/-- Metric compatibility `D̃_G^i G_{jk} = 0` of `contravariantSymConn` with `G = (G⁻¹)⁻¹`. -/
theorem contravariantSymCovDeriv02_inv_eq_zero
    {Ginv : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hG : ∀ y, (Ginv y).IsSymm)
    (hG_cd : ∀ a b, ContDiffAt ℝ 1 (fun y ↦ Ginv y a b) x) (hdet : IsUnit (Ginv x).det)
    (i j k : Fin d) :
    contravariantSymCovDeriv02 Ginv Pi (fun y ↦ (Ginv y)⁻¹) x i j k = 0 := by
  have hd_inv (p : Fin d) :
      coordDeriv p (fun y ↦ (Ginv y)⁻¹ j k) x =
        -∑ a : Fin d, ∑ b : Fin d,
          (Ginv x)⁻¹ j a * coordDeriv p (fun y ↦ Ginv y a b) x * (Ginv x)⁻¹ b k := by
    have hcm := congrFun (congrFun (coordDeriv_matrix_inv hG_cd hdet p) j) k
    simp only [Matrix.of_apply, Matrix.neg_apply, Matrix.mul_apply, Finset.sum_mul] at hcm
    rw [hcm, Finset.sum_comm]
  rw [contravariantSymCovDeriv02]
  have hterm :
      (∑ m : Fin d, (Ginv x + Pi x) i m * coordDeriv m (fun y ↦ (Ginv y)⁻¹ j k) x) =
        -∑ a : Fin d, ∑ b : Fin d, (Ginv x)⁻¹ j a * (Ginv x)⁻¹ b k *
          ∑ m : Fin d, (Ginv x + Pi x) i m * coordDeriv m (fun y ↦ Ginv y a b) x := by
    simp_rw [hd_inv, mul_neg, Finset.sum_neg_distrib]
    congr 1
    have hswap :
        (∑ m : Fin d, (Ginv x + Pi x) i m *
            ∑ a : Fin d, ∑ b : Fin d,
              (Ginv x)⁻¹ j a * coordDeriv m (fun y ↦ Ginv y a b) x * (Ginv x)⁻¹ b k) =
          ∑ m : Fin d, ∑ a : Fin d, ∑ b : Fin d,
            (Ginv x + Pi x) i m *
              ((Ginv x)⁻¹ j a * coordDeriv m (fun y ↦ Ginv y a b) x * (Ginv x)⁻¹ b k) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.mul_sum _ _ _
    rw [hswap, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hterm]
  simp_rw [contravariantSymConn_metric_compat Pi hG hdet i]
  have h1 :
      (∑ a : Fin d, ∑ b : Fin d, (Ginv x)⁻¹ j a * (Ginv x)⁻¹ b k *
          ∑ c : Fin d, (contravariantSymConn Ginv Pi x i a c * Ginv x c b +
            contravariantSymConn Ginv Pi x i b c * Ginv x a c)) =
        ∑ a : Fin d, (contravariantSymConn Ginv Pi x i a j * (Ginv x)⁻¹ a k +
          contravariantSymConn Ginv Pi x i a k * (Ginv x)⁻¹ j a) := by
    have hsplit :
        (∑ a : Fin d, ∑ b : Fin d, (Ginv x)⁻¹ j a * (Ginv x)⁻¹ b k *
            ∑ c : Fin d, (contravariantSymConn Ginv Pi x i a c * Ginv x c b +
              contravariantSymConn Ginv Pi x i b c * Ginv x a c)) =
          (∑ a : Fin d, ∑ c : Fin d, (Ginv x)⁻¹ j a * contravariantSymConn Ginv Pi x i a c *
              ∑ b : Fin d, Ginv x c b * (Ginv x)⁻¹ b k) +
            ∑ b : Fin d, ∑ c : Fin d, (Ginv x)⁻¹ b k * contravariantSymConn Ginv Pi x i b c *
              ∑ a : Fin d, (Ginv x)⁻¹ j a * Ginv x a c := by
      simp_rw [Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hinner :
            (∑ b : Fin d, (Ginv x)⁻¹ j a * (Ginv x)⁻¹ b k *
                ∑ c : Fin d, contravariantSymConn Ginv Pi x i a c * Ginv x c b) =
              ∑ b : Fin d, ∑ c : Fin d,
                (Ginv x)⁻¹ j a * (Ginv x)⁻¹ b k *
                  (contravariantSymConn Ginv Pi x i a c * Ginv x c b) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
        rw [hinner, Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hinner :
            (∑ a : Fin d, (Ginv x)⁻¹ j a * (Ginv x)⁻¹ b k *
                ∑ c : Fin d, contravariantSymConn Ginv Pi x i b c * Ginv x a c) =
              ∑ a : Fin d, ∑ c : Fin d,
                (Ginv x)⁻¹ j a * (Ginv x)⁻¹ b k *
                  (contravariantSymConn Ginv Pi x i b c * Ginv x a c) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
        rw [hinner, Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit]
    have hA :
        (∑ a : Fin d, ∑ c : Fin d, (Ginv x)⁻¹ j a * contravariantSymConn Ginv Pi x i a c *
            ∑ b : Fin d, Ginv x c b * (Ginv x)⁻¹ b k) =
          ∑ a : Fin d, contravariantSymConn Ginv Pi x i a k * (Ginv x)⁻¹ j a := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [sum_mul_inv_eq_ite hdet, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      ring
    have hB :
        (∑ b : Fin d, ∑ c : Fin d, (Ginv x)⁻¹ b k * contravariantSymConn Ginv Pi x i b c *
            ∑ a : Fin d, (Ginv x)⁻¹ j a * Ginv x a c) =
          ∑ a : Fin d, contravariantSymConn Ginv Pi x i a j * (Ginv x)⁻¹ a k := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [sum_inv_mul_eq_ite hdet, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
      ring
    rw [hA, hB, Finset.sum_add_distrib, add_comm]
  rw [h1]
  ring

end HalfDensityAndSymCurvature

end Papers.arxiv_2106_09601

