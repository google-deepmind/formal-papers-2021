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

public import Papers.arxiv_2106_09601.OpenFluxAction
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Open-String Action Integral, Metric Lowering, and Boundary Divergence (§5.1)

This module completes Section 5.1 of `arXiv:2106.09601v1` (E. Boffo and P. Schupp) under
standard Lean axioms by establishing:

1. **Line 695 `D̃_G`-lowering and skew-contracted `Π` identities**:
   `contravariantSymCovDeriv02_lowered_pi`, `sum_skew_mul_contravariantSymCovDeriv20_pi_eq`, and
   `sum_skew_mul_anchor_deriv_pi_eq`.
2. **Open-string contraction and action Lagrangians (Eqs. (5.4)–(5.5))**:
   `openActionRicciContraction`, `contravariantSymRicciScalar`, `contravariantTorsionSq`,
   `rFluxSq`, `openFluxLagrangianUnified`, `openFluxLagrangianExpanded`, and the exact algebraic
   identity `openFluxLagrangianUnified_eq_expanded`.
3. **Pointwise contraction and boundary-divergence identities**:
   `sum_inv_mul_contravariantRicciCoord_eq`, `openFluxBoundaryCovector`, `openFluxBoundaryVec`,
   `neg_sum_lowered_pi_mul_div_add_divSym1_eq`,
   `sqrtDet_mul_openActionRicciContraction_add_div_eq_general`, and
   `sqrtDet_mul_openActionRicciContraction_add_div_eq`.
4. **Global Euclidean Bochner integral (Eq. (5.5))**:
   `integral_coordDeriv_eq_zero`, `integral_openActionRicciContraction_eq_unified`, and
   `integral_openActionRicciContraction_eq_expanded`.

## Source correspondence

- `gradedPA_non-geom-fluxes2.tex` (`arXiv:2106.09601v1`):
  Section 5.1 (lines 684–701).

## Formalization Notes

See Errata 2, 3, and 4 (`qTorsionPart` sign repair, symmetry of `Ric_G` e.g. for unimodular
`G⁻¹`, `∑_l ∂_l (G⁻¹ + Π)^{jl} = 0` anchor-divergence vanishing, and total-skewness contraction at
line 695).
-/

public section

noncomputable section

namespace Papers.arxiv_2106_09601

open Matrix MeasureTheory
open scoped Matrix

/-! ### 0. Internal linear and differential helpers -/

section Helpers

variable {d : ℕ}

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

private lemma sum_inv_mul_left_fn {A : Matrix (Fin d) (Fin d) ℝ} (hdet : IsUnit A.det)
    (j : Fin d) (f : Fin d → ℝ) :
    (∑ l : Fin d, A⁻¹ j l * ∑ m : Fin d, A l m * f m) = f j := by
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  simp_rw [← mul_assoc, ← Finset.sum_mul, sum_inv_mul_eq_ite hdet]; simp

private lemma sum_mul_inv_left_fn {A : Matrix (Fin d) (Fin d) ℝ} (hdet : IsUnit A.det)
    (k : Fin d) (f : Fin d → ℝ) :
    (∑ p : Fin d, A k p * ∑ l : Fin d, A⁻¹ p l * f l) = f k := by
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  simp_rw [← mul_assoc, ← Finset.sum_mul, sum_mul_inv_eq_ite hdet]; simp

private lemma sum_skew_mul_symm_eq_zero {ι : Type*} [Fintype ι] {W S : ι → ι → ℝ}
    (hW : ∀ a b, W b a = -W a b) (hS : ∀ a b, S b a = S a b) :
    ∑ a : ι, ∑ b : ι, W a b * S a b = 0 := by
  have hneg : (∑ a : ι, ∑ b : ι, W a b * S a b) = -∑ a : ι, ∑ b : ι, W a b * S a b := by
    conv_lhs => rw [Finset.sum_comm]
    simp_rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by
      rw [hW a b, hS a b, neg_mul]; ring
  linarith

private lemma sum3_rot {ι : Type*} [Fintype ι] (f : ι → ι → ι → ℝ) :
    (∑ a : ι, ∑ b : ι, ∑ c : ι, f a b c) = ∑ b : ι, ∑ c : ι, ∑ a : ι, f a b c := by
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma sum_comm_1_3 {ι : Type*} [Fintype ι] (f : ι → ι → ι → ι → ℝ) :
    (∑ x : ι, ∑ a : ι, ∑ b : ι, ∑ c : ι, f x a b c) =
      ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ x : ι, f x a b c := by
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma sum_comm_1_2 {ι : Type*} [Fintype ι] (f : ι → ι → ι → ℝ) :
    (∑ x : ι, ∑ a : ι, ∑ b : ι, f x a b) = ∑ a : ι, ∑ b : ι, ∑ x : ι, f x a b := by
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma sum_comm_2_1 {ι : Type*} [Fintype ι] (f : ι → ι → ι → ℝ) :
    (∑ a : ι, ∑ b : ι, ∑ x : ι, f a b x) = ∑ x : ι, ∑ a : ι, ∑ b : ι, f a b x :=
  (sum_comm_1_2 (fun x a b ↦ f a b x)).symm

private lemma sum_comm_2_2 {ι : Type*} [Fintype ι] (f : ι → ι → ι → ι → ℝ) :
    (∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι, f a b c d) =
      ∑ c : ι, ∑ d : ι, ∑ a : ι, ∑ b : ι, f a b c d := by
  rw [Finset.sum_congr rfl fun _ _ ↦ sum_comm_1_2 _, sum_comm_1_2]

private lemma sum_comm_2_3 {ι : Type*} [Fintype ι] (f : ι → ι → ι → ι → ι → ℝ) :
    (∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι, ∑ e : ι, f a b c d e) =
      ∑ d : ι, ∑ e : ι, ∑ a : ι, ∑ b : ι, ∑ c : ι, f a b c d e := by
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ sum_comm_1_2 _,
    Finset.sum_congr rfl fun _ _ ↦ sum_comm_1_2 _, sum_comm_1_2]

private lemma sum3_3_comm {ι : Type*} [Fintype ι] (f : ι → ι → ι → ι → ι → ι → ℝ) :
    (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ a : ι, ∑ b : ι, ∑ c : ι, f i j k a b c) =
      ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ i : ι, ∑ j : ι, ∑ k : ι, f i j k a b c := by
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ sum_comm_1_3 _,
    Finset.sum_congr rfl fun _ _ ↦ sum_comm_1_3 _, sum_comm_1_3]

private lemma transpose_inv_mul_pi_mul_inv {Ginv Pi : Matrix (Fin d) (Fin d) ℝ}
    (hG : Ginv.IsSymm) (hPi : Piᵀ = -Pi) :
    (Ginv⁻¹ * Pi * Ginv⁻¹)ᵀ = -(Ginv⁻¹ * Pi * Ginv⁻¹) := by
  have htr : (Ginv⁻¹)ᵀ = Ginv⁻¹ := by rw [transpose_nonsing_inv, hG.eq]
  simp only [transpose_mul, htr, hPi, neg_mul, mul_neg, mul_assoc]

private lemma inv_mul_pi_mul_inv_skew {Ginv Pi : Matrix (Fin d) (Fin d) ℝ}
    (hG : Ginv.IsSymm) (hPi : Piᵀ = -Pi) (j k : Fin d) :
    (Ginv⁻¹ * Pi * Ginv⁻¹) k j = -(Ginv⁻¹ * Pi * Ginv⁻¹) j k := by
  simpa [Matrix.transpose_apply, Matrix.neg_apply] using
    congr_fun (congr_fun (transpose_inv_mul_pi_mul_inv hG hPi) j) k

private lemma qFluxCoord_skew {Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hPi : ∀ y, (Pi y)ᵀ = -Pi y) (x : EuclideanSpace ℝ (Fin d)) (i j k : Fin d) :
    qFluxCoord Pi x j i k = -qFluxCoord Pi x i j k := by
  have hfn : (fun y ↦ Pi y j i) = fun y ↦ -Pi y i j := funext fun y ↦ by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun (hPi y) i) j
  rw [qFluxCoord_def, qFluxCoord_def, hfn, coordDeriv_neg]

private lemma rFluxCoord_skew_01 {Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hPi : ∀ y, (Pi y)ᵀ = -Pi y) (x : EuclideanSpace ℝ (Fin d)) (i j k : Fin d) :
    rFluxCoord Pi x j i k = -rFluxCoord Pi x i j k := by
  have hfn (a b : Fin d) : (fun y ↦ Pi y b a) = fun y ↦ -Pi y a b := funext fun y ↦ by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun (hPi y) a) b
  rw [rFluxCoord_def, rFluxCoord_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [hfn i k, hfn j k, hfn i j, coordDeriv_neg, coordDeriv_neg, coordDeriv_neg]; ring

private lemma rFluxCoord_cyc {Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (x : EuclideanSpace ℝ (Fin d)) (i j k : Fin d) :
    rFluxCoord Pi x j k i = rFluxCoord Pi x i j k := by
  rw [rFluxCoord_def, rFluxCoord_def]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma diffAt_Ginv_inv {Ginv : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hG : ∀ a b, ContDiffAt ℝ 1 (fun y ↦ Ginv y a b) x)
    (hdet : IsUnit (Ginv x).det) (a b : Fin d) :
    DifferentiableAt ℝ (fun y ↦ (Ginv y)⁻¹ a b) x :=
  (contDiffAt_matrix_inv hG hdet a b).differentiableAt one_ne_zero

private lemma diffAt_coordDeriv_c2 {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ 2 f x) (m : Fin d) :
    DifferentiableAt ℝ (coordDeriv m f) x :=
  (contDiffAt_coordDeriv (n := 1) hf m).differentiableAt one_ne_zero

private lemma diffAt_rFluxLowered
    {Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hG : ∀ a b, ContDiffAt ℝ 1 (fun y ↦ Ginv y a b) x)
    (hPi : ∀ a b, ContDiffAt ℝ 2 (fun y ↦ Pi y a b) x) (hdet : IsUnit (Ginv x).det)
    (j k i : Fin d) :
    DifferentiableAt ℝ (fun y ↦ rFluxLowered Ginv Pi y j k i) x := by
  have hPi_df (a b : Fin d) : DifferentiableAt ℝ (fun y ↦ Pi y a b) x :=
    ((hPi a b).of_le (by norm_num)).differentiableAt one_ne_zero
  have hR_df (a b c : Fin d) : DifferentiableAt ℝ (fun y ↦ rFluxCoord Pi y a b c) x := by
    simp only [rFluxCoord_def]
    exact diff_sum Finset.univ fun l _ ↦
      (((hPi_df a l).mul (diffAt_coordDeriv_c2 (hPi b c) l)).add
        ((hPi_df b l).mul (diffAt_coordDeriv_c2 (hPi c a) l))).add
        ((hPi_df c l).mul (diffAt_coordDeriv_c2 (hPi a b) l))
  simp only [rFluxLowered_def]
  exact diff_sum Finset.univ fun p _ ↦ (diffAt_Ginv_inv hG hdet i p).mul (hR_df j k p)

private lemma diffAt_qTorsionPart
    {Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hG : ∀ a b, ContDiffAt ℝ 1 (fun y ↦ Ginv y a b) x)
    (hPi : ∀ a b, ContDiffAt ℝ 2 (fun y ↦ Pi y a b) x) (hdet : IsUnit (Ginv x).det)
    (j k i : Fin d) :
    DifferentiableAt ℝ (fun y ↦ qTorsionPart Ginv Pi y j k i) x := by
  have hG_df (a b : Fin d) : DifferentiableAt ℝ (fun y ↦ Ginv y a b) x :=
    (hG a b).differentiableAt one_ne_zero
  have hQ_df (a b c : Fin d) : DifferentiableAt ℝ (fun y ↦ qFluxCoord Pi y a b c) x := by
    simpa only [qFluxCoord_def] using diffAt_coordDeriv_c2 (hPi a b) c
  simp only [qTorsionPart_def]
  exact (differentiableAt_const _ |>.mul (hQ_df j k i)).add
    (differentiableAt_const _ |>.mul (diff_sum Finset.univ fun l _ ↦
      (diffAt_Ginv_inv hG hdet i l).mul (diff_sum Finset.univ fun m _ ↦
        ((hG_df j m).mul (hQ_df k l m)).sub ((hG_df k m).mul (hQ_df j l m)))))

end Helpers

/-! ### 1. Line 695 `D̃_G`-lowering and skew-contracted `Π` identities -/

section LoweringAndSkewContraction

variable {d : ℕ}

/-- Lowering indices along `G = (G⁻¹)⁻¹` commutes with `D̃_G` on `Π`:
`D̃_G^l (G Π G)_{jk} = ∑_{n,r} G_{jn} G_{rk} D̃_G^l Π^{nr}` (follows from `D̃_G^l G_{ab} = 0`). -/
theorem contravariantSymCovDeriv02_lowered_pi
    {Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hG : ∀ y, (Ginv y).IsSymm)
    (hG_cd : ∀ a b, ContDiffAt ℝ 1 (fun y ↦ Ginv y a b) x) (hdet : IsUnit (Ginv x).det)
    (hPi_df : ∀ a b, DifferentiableAt ℝ (fun y ↦ Pi y a b) x) (l j k : Fin d) :
    contravariantSymCovDeriv02 Ginv Pi (fun y ↦ (Ginv y)⁻¹ * Pi y * (Ginv y)⁻¹) x l j k =
      ∑ n : Fin d, ∑ r : Fin d,
        (Ginv x)⁻¹ j n * (Ginv x)⁻¹ r k * contravariantSymCovDeriv20 Ginv Pi Pi x l n r := by
  have hInv_df (a b : Fin d) : DifferentiableAt ℝ (fun y ↦ (Ginv y)⁻¹ a b) x :=
    diffAt_Ginv_inv hG_cd hdet a b
  let M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
    fun y ↦ (Ginv y)⁻¹ * Pi y * (Ginv y)⁻¹
  have hM_eq (y : EuclideanSpace ℝ (Fin d)) (a b : Fin d) :
      M y a b = ∑ n : Fin d, ∑ r : Fin d, (Ginv y)⁻¹ a n * Pi y n r * (Ginv y)⁻¹ r b := by
    simp only [M, Matrix.mul_apply, Finset.sum_mul]; exact Finset.sum_comm
  have hfd_r (a b n : Fin d) : ∀ r ∈ Finset.univ,
      DifferentiableAt ℝ (fun y ↦ (Ginv y)⁻¹ a n * Pi y n r * (Ginv y)⁻¹ r b) x :=
    fun r _ ↦ ((hInv_df a n).mul (hPi_df n r)).mul (hInv_df r b)
  have hd_M (m : Fin d) :
      coordDeriv m (fun y ↦ M y j k) x =
        ∑ n : Fin d, ∑ r : Fin d,
          (coordDeriv m (fun y ↦ (Ginv y)⁻¹ j n) x * Pi x n r * (Ginv x)⁻¹ r k +
            (Ginv x)⁻¹ j n * coordDeriv m (fun y ↦ Pi y n r) x * (Ginv x)⁻¹ r k +
            (Ginv x)⁻¹ j n * Pi x n r * coordDeriv m (fun y ↦ (Ginv y)⁻¹ r k) x) := by
    rw [show (fun y ↦ M y j k) = fun y ↦
        ∑ n : Fin d, ∑ r : Fin d, (Ginv y)⁻¹ j n * Pi y n r * (Ginv y)⁻¹ r k from
      funext fun y ↦ hM_eq y j k,
      coordDeriv_sum Finset.univ m fun n _ ↦ diff_sum Finset.univ (hfd_r j k n)]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [coordDeriv_sum Finset.univ m (hfd_r j k n)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hmul1 : DifferentiableAt ℝ (fun y ↦ (Ginv y)⁻¹ j n * Pi y n r) x :=
      (hInv_df j n).mul (hPi_df n r)
    rw [coordDeriv_mul m hmul1 (hInv_df r k), coordDeriv_mul m (hInv_df j n) (hPi_df n r)]; ring
  have hG0 (a b : Fin d) :
      ∑ m : Fin d, (Ginv x + Pi x) l m * coordDeriv m (fun y ↦ (Ginv y)⁻¹ a b) x =
        -∑ c : Fin d, (contravariantSymConn Ginv Pi x l c a * (Ginv x)⁻¹ c b +
          contravariantSymConn Ginv Pi x l c b * (Ginv x)⁻¹ a c) := by
    have hzero := contravariantSymCovDeriv02_inv_eq_zero Pi hG hG_cd hdet l a b
    rw [contravariantSymCovDeriv02_def] at hzero; linarith
  have h1 :
      (∑ m : Fin d, (Ginv x + Pi x) l m * ∑ n : Fin d, ∑ r : Fin d,
          coordDeriv m (fun y ↦ (Ginv y)⁻¹ j n) x * Pi x n r * (Ginv x)⁻¹ r k) +
        ∑ a : Fin d, contravariantSymConn Ginv Pi x l a j * M x a k =
        -∑ n : Fin d, ∑ r : Fin d, (Ginv x)⁻¹ j n * (Ginv x)⁻¹ r k *
          ∑ c : Fin d, contravariantSymConn Ginv Pi x l n c * Pi x c r := by
    have hL :
        (∑ m : Fin d, (Ginv x + Pi x) l m * ∑ n : Fin d, ∑ r : Fin d,
            coordDeriv m (fun y ↦ (Ginv y)⁻¹ j n) x * Pi x n r * (Ginv x)⁻¹ r k) +
          ∑ a : Fin d, contravariantSymConn Ginv Pi x l a j * M x a k =
          ∑ n : Fin d, ∑ r : Fin d,
            ((∑ m : Fin d, (Ginv x + Pi x) l m * coordDeriv m (fun y ↦ (Ginv y)⁻¹ j n) x) +
              ∑ a : Fin d, contravariantSymConn Ginv Pi x l a j * (Ginv x)⁻¹ a n) *
              Pi x n r * (Ginv x)⁻¹ r k := by
      simp_rw [hM_eq x _ k, Finset.mul_sum]
      conv_lhs => arg 1; rw [sum_comm_1_2]
      conv_lhs => arg 2; rw [sum_comm_1_2]
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      simp_rw [add_mul, Finset.sum_mul]; congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hL]
    simp_rw [show ∀ n,
        (∑ m : Fin d, (Ginv x + Pi x) l m * coordDeriv m (fun y ↦ (Ginv y)⁻¹ j n) x) +
        ∑ a : Fin d, contravariantSymConn Ginv Pi x l a j * (Ginv x)⁻¹ a n =
        -∑ c : Fin d, contravariantSymConn Ginv Pi x l c n * (Ginv x)⁻¹ j c from
      fun n ↦ by rw [hG0 j n, Finset.sum_add_distrib]; ring, neg_mul, Finset.sum_neg_distrib]
    refine congrArg Neg.neg ?_; simp_rw [Finset.sum_mul, Finset.mul_sum]
    conv_lhs => arg 2; ext _; rw [Finset.sum_comm]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 :
      (∑ m : Fin d, (Ginv x + Pi x) l m * ∑ n : Fin d, ∑ r : Fin d,
          (Ginv x)⁻¹ j n * Pi x n r * coordDeriv m (fun y ↦ (Ginv y)⁻¹ r k) x) +
        ∑ a : Fin d, contravariantSymConn Ginv Pi x l a k * M x j a =
        -∑ n : Fin d, ∑ r : Fin d, (Ginv x)⁻¹ j n * (Ginv x)⁻¹ r k *
          ∑ c : Fin d, contravariantSymConn Ginv Pi x l r c * Pi x n c := by
    have hL :
        (∑ m : Fin d, (Ginv x + Pi x) l m * ∑ n : Fin d, ∑ r : Fin d,
            (Ginv x)⁻¹ j n * Pi x n r * coordDeriv m (fun y ↦ (Ginv y)⁻¹ r k) x) +
          ∑ a : Fin d, contravariantSymConn Ginv Pi x l a k * M x j a =
          ∑ n : Fin d, ∑ r : Fin d, (Ginv x)⁻¹ j n * Pi x n r *
            ((∑ m : Fin d, (Ginv x + Pi x) l m * coordDeriv m (fun y ↦ (Ginv y)⁻¹ r k) x) +
              ∑ a : Fin d, contravariantSymConn Ginv Pi x l a k * (Ginv x)⁻¹ r a) := by
      simp_rw [hM_eq x j _, Finset.mul_sum]
      conv_lhs => arg 1; rw [sum_comm_1_2]
      conv_lhs => arg 2; rw [sum_comm_1_2]
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      simp_rw [mul_add, Finset.mul_sum]; congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hL]
    simp_rw [show ∀ r,
        (∑ m : Fin d, (Ginv x + Pi x) l m * coordDeriv m (fun y ↦ (Ginv y)⁻¹ r k) x) +
        ∑ a : Fin d, contravariantSymConn Ginv Pi x l a k * (Ginv x)⁻¹ r a =
        -∑ c : Fin d, contravariantSymConn Ginv Pi x l c r * (Ginv x)⁻¹ c k from
      fun r ↦ by rw [hG0 r k, Finset.sum_add_distrib]; ring, mul_neg, Finset.sum_neg_distrib]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun _ _ ↦ ?_)
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have h3 :
      (∑ m : Fin d, (Ginv x + Pi x) l m * ∑ n : Fin d, ∑ r : Fin d,
          (Ginv x)⁻¹ j n * coordDeriv m (fun y ↦ Pi y n r) x * (Ginv x)⁻¹ r k) =
        ∑ n : Fin d, ∑ r : Fin d, (Ginv x)⁻¹ j n * (Ginv x)⁻¹ r k *
          ∑ m : Fin d, (Ginv x + Pi x) l m * coordDeriv m (fun y ↦ Pi y n r) x := by
    simp_rw [Finset.mul_sum]; rw [sum_comm_1_2]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  change contravariantSymCovDeriv02 Ginv Pi M x l j k = _
  rw [contravariantSymCovDeriv02_def]
  simp_rw [hd_M, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib,
    contravariantSymCovDeriv20_def, mul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    mul_add, Finset.sum_add_distrib]
  linarith [h1, h2, h3]

/-- For any `(0, 1)`- and `(0, 2)`-skew 3-tensor `W`, the connection terms in `D̃_G^l Π^{nr}`
cancel against the symmetry of `S^{ln}_c = S^{nl}_c`. -/
theorem sum_skew_mul_contravariantSymCovDeriv20_pi_eq
    {Ginv : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (W : Fin d → Fin d → Fin d → ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hG : ∀ y, (Ginv y).IsSymm)
    (hW01 : ∀ l n r, W n l r = -W l n r)
    (hW02 : ∀ l n r, W r n l = -W l n r) :
    ∑ l : Fin d, ∑ n : Fin d, ∑ r : Fin d,
        W l n r * contravariantSymCovDeriv20 Ginv Pi Pi x l n r =
      ∑ l : Fin d, ∑ n : Fin d, ∑ r : Fin d,
        W l n r * ∑ m : Fin d, (Ginv x + Pi x) l m * coordDeriv m (fun y ↦ Pi y n r) x := by
  have hcancel1 :
      (∑ l : Fin d, ∑ n : Fin d, ∑ r : Fin d, ∑ c : Fin d,
          W l n r * (contravariantSymConn Ginv Pi x l n c * Pi x c r)) = 0 := by
    rw [sum_comm_2_2]
    refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
    simp_rw [show ∀ l n, W l n r * (contravariantSymConn Ginv Pi x l n c * Pi x c r) =
      (W l n r * contravariantSymConn Ginv Pi x l n c) * Pi x c r from fun _ _ ↦ by ring,
      ← Finset.sum_mul, sum_skew_mul_symm_eq_zero (fun l n ↦ hW01 l n r)
        (fun l n ↦ contravariantSymConn_symm Pi hG x n l c), zero_mul]
  have hcancel2 :
      (∑ l : Fin d, ∑ n : Fin d, ∑ r : Fin d, ∑ c : Fin d,
          W l n r * (contravariantSymConn Ginv Pi x l r c * Pi x n c)) = 0 := by
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, sum_comm_2_2]
    refine Finset.sum_eq_zero fun n _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
    simp_rw [show ∀ l r, W l n r * (contravariantSymConn Ginv Pi x l r c * Pi x n c) =
      (W l n r * contravariantSymConn Ginv Pi x l r c) * Pi x n c from fun _ _ ↦ by ring,
      ← Finset.sum_mul, sum_skew_mul_symm_eq_zero (fun l r ↦ hW02 l n r)
        (fun l r ↦ contravariantSymConn_symm Pi hG x r l c), zero_mul]
  simp_rw [contravariantSymCovDeriv20_def, mul_sub, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [hcancel1, hcancel2, add_zero, sub_zero]

/-- Cyclic averaging of the anchor-derivative contraction for any cyclically invariant 3-tensor
`W`: `∑ W^{lnr} (G⁻¹ + Π)^{lm} ∂_m Π^{nr} = ∑ W^{lnr} (1/3 R^{lnr} + G^{lm} Q^{nr}_m)`. -/
theorem sum_skew_mul_anchor_deriv_pi_eq
    (Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (W : Fin d → Fin d → Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hW_cyc : ∀ l n r, W n r l = W l n r) :
    ∑ l : Fin d, ∑ n : Fin d, ∑ r : Fin d,
        W l n r * ∑ m : Fin d, (Ginv x + Pi x) l m * coordDeriv m (fun y ↦ Pi y n r) x =
      ∑ l : Fin d, ∑ n : Fin d, ∑ r : Fin d,
        W l n r * ((3⁻¹ : ℝ) * rFluxCoord Pi x l n r +
          ∑ m : Fin d, Ginv x l m * qFluxCoord Pi x n r m) := by
  have h1 :
      (∑ l : Fin d, ∑ n : Fin d, ∑ r : Fin d,
          W l n r * ∑ m : Fin d, Pi x l m * coordDeriv m (fun y ↦ Pi y n r) x) =
        ∑ l : Fin d, ∑ n : Fin d, ∑ r : Fin d,
          W l n r * ∑ m : Fin d, Pi x n m * coordDeriv m (fun y ↦ Pi y r l) x := by
    rw [← sum3_rot]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun l _ ↦
      Finset.sum_congr rfl fun n _ ↦ by rw [← hW_cyc r l n]
  have h2 :
      (∑ l : Fin d, ∑ n : Fin d, ∑ r : Fin d,
          W l n r * ∑ m : Fin d, Pi x l m * coordDeriv m (fun y ↦ Pi y n r) x) =
        ∑ l : Fin d, ∑ n : Fin d, ∑ r : Fin d,
          W l n r * ∑ m : Fin d, Pi x r m * coordDeriv m (fun y ↦ Pi y l n) x := by
    rw [sum3_rot]
    exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun r _ ↦
      Finset.sum_congr rfl fun l _ ↦ by rw [hW_cyc l n r]
  have hR_sum :
      (∑ l : Fin d, ∑ n : Fin d, ∑ r : Fin d, W l n r * rFluxCoord Pi x l n r) =
        3 * ∑ l : Fin d, ∑ n : Fin d, ∑ r : Fin d,
          W l n r * ∑ m : Fin d, Pi x l m * coordDeriv m (fun y ↦ Pi y n r) x := by
    simp_rw [rFluxCoord_def, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
    rw [← h1, ← h2]; ring
  simp only [qFluxCoord_def]
  simp_rw [Matrix.add_apply, add_mul, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
  have h3 :
      (∑ l : Fin d, ∑ n : Fin d, ∑ r : Fin d,
          W l n r * ((3⁻¹ : ℝ) * rFluxCoord Pi x l n r)) =
        (3⁻¹ : ℝ) * ∑ l : Fin d, ∑ n : Fin d, ∑ r : Fin d, W l n r * rFluxCoord Pi x l n r := by
    simp_rw [show ∀ a c : ℝ, a * ((3⁻¹ : ℝ) * c) = (3⁻¹ : ℝ) * (a * c) from fun _ _ ↦ by ring,
      ← Finset.mul_sum]
  rw [h3, hR_sum]; ring

end LoweringAndSkewContraction

/-! ### 2. Open-string Ricci contraction and action Lagrangians (Eqs. (5.4)–(5.5)) -/

section ActionDefinitionsAndAlgebra

variable {d : ℕ}

/-- Entrywise expansion `((Ginv x)⁻¹ * (Ginv x - Pi x) * (Ginv x)⁻¹)_{jk} =
(Ginv x)⁻¹_{jk} - ((Ginv x)⁻¹ * Pi x * (Ginv x)⁻¹)_{jk}` when `Ginv x` is invertible. -/
theorem inv_mul_sub_mul_inv_apply {A B : Matrix (Fin d) (Fin d) ℝ} (hA : IsUnit A.det)
    (j k : Fin d) :
    (A⁻¹ * (A - B) * A⁻¹) j k = A⁻¹ j k - (A⁻¹ * B * A⁻¹) j k := by
  have heq : A⁻¹ * (A - B) * A⁻¹ = A⁻¹ - A⁻¹ * B * A⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, nonsing_inv_mul A hA, Matrix.one_mul]
  rw [heq, Matrix.sub_apply]

/-- Contraction `(G_{jk} - (G Π G)_{jk}) Ric_{T*M}^{jk}` from Eq. (5.4),
omitting the half-density factor `√det G⁻¹`. -/
def openActionRicciContraction
    (Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin d, ∑ k : Fin d,
    ((Ginv x)⁻¹ j k - ((Ginv x)⁻¹ * Pi x * (Ginv x)⁻¹) j k) *
      contravariantRicciCoord Ginv Pi x j k

/-- Definitional unfolding of `openActionRicciContraction`. -/
theorem openActionRicciContraction_def
    (Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    openActionRicciContraction Ginv Pi x =
      ∑ j : Fin d, ∑ k : Fin d,
        ((Ginv x)⁻¹ j k - ((Ginv x)⁻¹ * Pi x * (Ginv x)⁻¹) j k) *
          contravariantRicciCoord Ginv Pi x j k := by rfl

/-- Matrix-sandwich form `∑_{j,k} (G (G⁻¹ - Π) G)_{jk} Ric_{T*M}^{jk}` of
`openActionRicciContraction` when `IsUnit (Ginv x).det`. -/
theorem openActionRicciContraction_eq_sandwich
    (Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hdet : IsUnit (Ginv x).det) :
    openActionRicciContraction Ginv Pi x =
      ∑ j : Fin d, ∑ k : Fin d,
        ((Ginv x)⁻¹ * (Ginv x - Pi x) * (Ginv x)⁻¹) j k *
          contravariantRicciCoord Ginv Pi x j k := by
  rw [openActionRicciContraction_def]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inv_mul_sub_mul_inv_apply hdet j k]

/-- Open-string symmetric Ricci scalar `R_G = G_{jk} Ric_G^{jk}` (Eq. (5.5)). -/
def contravariantSymRicciScalar
    (Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin d, ∑ k : Fin d, (Ginv x)⁻¹ j k * contravariantSymRicciCoord Ginv Pi x j k

/-- Definitional unfolding of `contravariantSymRicciScalar`. -/
theorem contravariantSymRicciScalar_def
    (Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    contravariantSymRicciScalar Ginv Pi x =
      ∑ j : Fin d, ∑ k : Fin d, (Ginv x)⁻¹ j k * contravariantSymRicciCoord Ginv Pi x j k := by
  rfl

/-- Squared contravariant torsion `T² = G_{ia} G_{jb} G_{kc} T^{ijk} T^{abc}`. -/
def contravariantTorsionSq
    (Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
    (Ginv x)⁻¹ i a * (Ginv x)⁻¹ j b * (Ginv x)⁻¹ k c *
      contravariantTorsionCoord Ginv Pi x i j k *
      contravariantTorsionCoord Ginv Pi x a b c

/-- Definitional unfolding of `contravariantTorsionSq`. -/
theorem contravariantTorsionSq_def
    (Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    contravariantTorsionSq Ginv Pi x =
      ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
        (Ginv x)⁻¹ i a * (Ginv x)⁻¹ j b * (Ginv x)⁻¹ k c *
          contravariantTorsionCoord Ginv Pi x i j k *
          contravariantTorsionCoord Ginv Pi x a b c := by rfl

/-- Squared `R`-flux `R² = G_{ia} G_{jb} G_{kc} R^{ijk} R^{abc}`. -/
def rFluxSq
    (Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
    (Ginv x)⁻¹ i a * (Ginv x)⁻¹ j b * (Ginv x)⁻¹ k c *
      rFluxCoord Pi x i j k * rFluxCoord Pi x a b c

/-- Definitional unfolding of `rFluxSq`. -/
theorem rFluxSq_def
    (Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    rFluxSq Ginv Pi x =
      ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
        (Ginv x)⁻¹ i a * (Ginv x)⁻¹ j b * (Ginv x)⁻¹ k c *
          rFluxCoord Pi x i j k * rFluxCoord Pi x a b c := by rfl

/-- Unified open-string gravitational Lagrangian `R_G - 1/48 T²` (Eq. (5.5)). -/
def openFluxLagrangianUnified
    (Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  contravariantSymRicciScalar Ginv Pi x - (48⁻¹ : ℝ) * contravariantTorsionSq Ginv Pi x

/-- Definitional unfolding of `openFluxLagrangianUnified`. -/
theorem openFluxLagrangianUnified_def
    (Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    openFluxLagrangianUnified Ginv Pi x =
      contravariantSymRicciScalar Ginv Pi x - (48⁻¹ : ℝ) * contravariantTorsionSq Ginv Pi x := by
  rfl

/-- Expanded `(Q, R)`-flux open-string Lagrangian (repaired Eq. (5.5)). -/
def openFluxLagrangianExpanded
    (Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  contravariantSymRicciScalar Ginv Pi x - (12⁻¹ : ℝ) * rFluxSq Ginv Pi x -
    (4⁻¹ : ℝ) * (∑ j : Fin d, ∑ n : Fin d, ∑ m : Fin d, ∑ p : Fin d, ∑ l : Fin d,
      ∑ k : Fin d, qFluxCoord Pi x j n m *
        (Ginv x p m * qFluxCoord Pi x l k p + 2 * qFluxCoord Pi x m l p * Ginv x p k) *
        (Ginv x)⁻¹ j l * (Ginv x)⁻¹ n k) -
    (2⁻¹ : ℝ) * (∑ j : Fin d, ∑ n : Fin d, ∑ s : Fin d, ∑ l : Fin d, ∑ k : Fin d,
      qFluxCoord Pi x j n s * rFluxCoord Pi x s l k * (Ginv x)⁻¹ j l * (Ginv x)⁻¹ n k)

/-- Definitional unfolding of `openFluxLagrangianExpanded`. -/
theorem openFluxLagrangianExpanded_def
    (Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    openFluxLagrangianExpanded Ginv Pi x =
      contravariantSymRicciScalar Ginv Pi x - (12⁻¹ : ℝ) * rFluxSq Ginv Pi x -
        (4⁻¹ : ℝ) * (∑ j : Fin d, ∑ n : Fin d, ∑ m : Fin d, ∑ p : Fin d, ∑ l : Fin d,
          ∑ k : Fin d, qFluxCoord Pi x j n m *
            (Ginv x p m * qFluxCoord Pi x l k p + 2 * qFluxCoord Pi x m l p * Ginv x p k) *
            (Ginv x)⁻¹ j l * (Ginv x)⁻¹ n k) -
        (2⁻¹ : ℝ) * (∑ j : Fin d, ∑ n : Fin d, ∑ s : Fin d, ∑ l : Fin d, ∑ k : Fin d,
          qFluxCoord Pi x j n s * rFluxCoord Pi x s l k * (Ginv x)⁻¹ j l * (Ginv x)⁻¹ n k) := by
  rfl

private lemma qTorsionRaised_eq_half_cyclic
    {Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hPi : ∀ y, (Pi y)ᵀ = -Pi y)
    (hdet : IsUnit (Ginv x).det) (i j k : Fin d) :
    qTorsionRaised Ginv Pi x i j k =
      (2⁻¹ : ℝ) * ∑ m : Fin d,
        (Ginv x i m * qFluxCoord Pi x j k m +
          Ginv x j m * qFluxCoord Pi x k i m +
          Ginv x k m * qFluxCoord Pi x i j m) := by
  have h1 :
      (∑ p : Fin d, Ginv x k p * ((2⁻¹ : ℝ) * qFluxCoord Pi x i j p)) =
        (2⁻¹ : ℝ) * ∑ m : Fin d, Ginv x k m * qFluxCoord Pi x i j m := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 :
      (∑ p : Fin d, Ginv x k p * ((2⁻¹ : ℝ) * ∑ l : Fin d, (Ginv x)⁻¹ p l *
          ∑ m : Fin d, (Ginv x i m * qFluxCoord Pi x j l m -
            Ginv x j m * qFluxCoord Pi x i l m))) =
        (2⁻¹ : ℝ) * ∑ m : Fin d,
          (Ginv x i m * qFluxCoord Pi x j k m - Ginv x j m * qFluxCoord Pi x i k m) := by
    simp_rw [show ∀ a b : ℝ, a * ((2⁻¹ : ℝ) * b) = (2⁻¹ : ℝ) * (a * b) from fun _ _ ↦ by ring,
      ← Finset.mul_sum, sum_mul_inv_left_fn hdet k]
  rw [qTorsionRaised_def]; simp_rw [qTorsionPart_def, mul_add]
  rw [Finset.sum_add_distrib, h1, h2, ← mul_add, ← Finset.sum_add_distrib]
  refine congrArg ((2⁻¹ : ℝ) * ·) (Finset.sum_congr rfl fun m _ ↦ ?_)
  rw [qFluxCoord_skew hPi x k i m]; ring

private lemma metric_pair_comm
    {Ginv : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hGx : (Ginv x).IsSymm) (A B : Fin d → Fin d → Fin d → ℝ) :
    (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
        (Ginv x)⁻¹ i a * (Ginv x)⁻¹ j b * (Ginv x)⁻¹ k c * A i j k * B a b c) =
      ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
        (Ginv x)⁻¹ i a * (Ginv x)⁻¹ j b * (Ginv x)⁻¹ k c * B i j k * A a b c := by
  rw [sum3_3_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inv_symm_apply hGx i a, inv_symm_apply hGx j b, inv_symm_apply hGx k c]; ring

private lemma torsionSq_expand
    {Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hGx : (Ginv x).IsSymm) :
    contravariantTorsionSq Ginv Pi x =
      4 * rFluxSq Ginv Pi x +
        16 * (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
          (Ginv x)⁻¹ i a * (Ginv x)⁻¹ j b * (Ginv x)⁻¹ k c *
            rFluxCoord Pi x i j k * qTorsionRaised Ginv Pi x a b c) +
        16 * (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
          (Ginv x)⁻¹ i a * (Ginv x)⁻¹ j b * (Ginv x)⁻¹ k c *
            qTorsionRaised Ginv Pi x i j k * qTorsionRaised Ginv Pi x a b c) := by
  have h24 (K a b u v : ℝ) : K * (2 * a + 4 * b) * (2 * u + 4 * v) =
      4 * (K * a * u) + 8 * (K * a * v) + 8 * (K * b * u) + 16 * (K * b * v) := by ring
  rw [contravariantTorsionSq_def, rFluxSq_def]
  simp_rw [contravariantTorsionCoord_eq_two_rFlux_add_four_qTorsionRaised, h24,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [metric_pair_comm hGx (qTorsionRaised Ginv Pi x) (rFluxCoord Pi x)]; ring

private lemma sum_cyc_contract_qTorsionRaised
    {Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hPi : ∀ y, (Pi y)ᵀ = -Pi y)
    (hdet : IsUnit (Ginv x).det) (A : Fin d → Fin d → Fin d → ℝ)
    (hA_cyc : ∀ i j k, A j k i = A i j k) :
    (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
        (Ginv x)⁻¹ i a * (Ginv x)⁻¹ j b * (Ginv x)⁻¹ k c *
          A i j k * qTorsionRaised Ginv Pi x a b c) =
      (3 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ b : Fin d, ∑ c : Fin d,
        (Ginv x)⁻¹ j b * (Ginv x)⁻¹ k c * A i j k * qFluxCoord Pi x b c i := by
  have h1 :
      (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
          (Ginv x)⁻¹ i a * (Ginv x)⁻¹ j b * (Ginv x)⁻¹ k c *
            A i j k * ∑ m : Fin d, Ginv x a m * qFluxCoord Pi x b c m) =
        ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ b : Fin d, ∑ c : Fin d,
          (Ginv x)⁻¹ j b * (Ginv x)⁻¹ k c * A i j k * qFluxCoord Pi x b c i := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sum_comm_1_2]; refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    simp_rw [show ∀ (a : Fin d) (s : ℝ),
        (Ginv x)⁻¹ i a * (Ginv x)⁻¹ j b * (Ginv x)⁻¹ k c * A i j k * s =
      (Ginv x)⁻¹ j b * (Ginv x)⁻¹ k c * A i j k * ((Ginv x)⁻¹ i a * s) from fun _ _ ↦ by ring,
      ← Finset.mul_sum, sum_inv_mul_left_fn hdet i]
  have hshift (B : Fin d → Fin d → Fin d → ℝ) :
      (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
          (Ginv x)⁻¹ i a * (Ginv x)⁻¹ j b * (Ginv x)⁻¹ k c * A i j k * B b c a) =
        ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
          (Ginv x)⁻¹ i a * (Ginv x)⁻¹ j b * (Ginv x)⁻¹ k c * A i j k * B a b c := by
    rw [sum3_rot]; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum3_rot]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by rw [hA_cyc i j k]; ring
  have h2 := (hshift (fun a b c ↦ ∑ m : Fin d, Ginv x a m * qFluxCoord Pi x b c m)).trans h1
  have h3 := (hshift (fun b c a ↦ ∑ m : Fin d, Ginv x a m * qFluxCoord Pi x b c m)).symm.trans h1
  have hhalf (u a b c : ℝ) : u * ((2⁻¹ : ℝ) * (a + b + c)) =
      (2⁻¹ : ℝ) * (u * a) + (2⁻¹ : ℝ) * (u * b) + (2⁻¹ : ℝ) * (u * c) := by ring
  simp_rw [qTorsionRaised_eq_half_cyclic hPi hdet, Finset.sum_add_distrib, hhalf,
    Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2, h3]; ring

private lemma sum_rFlux_qTorsionRaised_eq
    {Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hGx : (Ginv x).IsSymm) (hPi : ∀ y, (Pi y)ᵀ = -Pi y)
    (hdet : IsUnit (Ginv x).det) :
    (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
        (Ginv x)⁻¹ i a * (Ginv x)⁻¹ j b * (Ginv x)⁻¹ k c *
          rFluxCoord Pi x i j k * qTorsionRaised Ginv Pi x a b c) =
      (3 / 2 : ℝ) * ∑ j : Fin d, ∑ n : Fin d, ∑ s : Fin d, ∑ l : Fin d, ∑ k : Fin d,
        qFluxCoord Pi x j n s * rFluxCoord Pi x s l k * (Ginv x)⁻¹ j l * (Ginv x)⁻¹ n k := by
  rw [sum_cyc_contract_qTorsionRaised hPi hdet (rFluxCoord Pi x) (rFluxCoord_cyc x)]
  congr 1; rw [sum_comm_2_3]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inv_symm_apply hGx b j, inv_symm_apply hGx c k]; ring

private lemma sum_qTorsionRaised_sq_eq
    {Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hGx : (Ginv x).IsSymm) (hPi : ∀ y, (Pi y)ᵀ = -Pi y)
    (hdet : IsUnit (Ginv x).det) :
    (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
        (Ginv x)⁻¹ i a * (Ginv x)⁻¹ j b * (Ginv x)⁻¹ k c *
          qTorsionRaised Ginv Pi x i j k * qTorsionRaised Ginv Pi x a b c) =
      (3 / 4 : ℝ) * ∑ j : Fin d, ∑ n : Fin d, ∑ m : Fin d, ∑ p : Fin d, ∑ l : Fin d,
        ∑ k : Fin d, qFluxCoord Pi x j n m *
          (Ginv x p m * qFluxCoord Pi x l k p + 2 * qFluxCoord Pi x m l p * Ginv x p k) *
          (Ginv x)⁻¹ j l * (Ginv x)⁻¹ n k := by
  rw [sum_cyc_contract_qTorsionRaised hPi hdet (qTorsionRaised Ginv Pi x)
    (fun i j k ↦ qTorsionRaised_cyclic hPi hdet i j k)]
  have hinv_con (c : Fin d) (f : Fin d → ℝ) :
      (∑ m : Fin d, ∑ a : Fin d, (Ginv x)⁻¹ c a * Ginv x a m * f m) = f c := by
    simp_rw [← Finset.sum_mul, sum_inv_mul_eq_ite hdet]; simp
  have hexp :
      (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ b : Fin d, ∑ c : Fin d,
          (Ginv x)⁻¹ j b * (Ginv x)⁻¹ k c * qTorsionRaised Ginv Pi x i j k *
            qFluxCoord Pi x b c i) =
        (2⁻¹ : ℝ) * (
          (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ m : Fin d,
            (Ginv x)⁻¹ j b * (Ginv x)⁻¹ k c * Ginv x i m * qFluxCoord Pi x j k m *
              qFluxCoord Pi x b c i) +
          (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ m : Fin d,
            (Ginv x)⁻¹ j b * (Ginv x)⁻¹ k c * Ginv x j m * qFluxCoord Pi x k i m *
              qFluxCoord Pi x b c i) +
          (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ m : Fin d,
            (Ginv x)⁻¹ j b * (Ginv x)⁻¹ k c * Ginv x k m * qFluxCoord Pi x i j m *
              qFluxCoord Pi x b c i)) := by
    have hpt (u1 u2 c2 : ℝ) (g1 g2 g3 q1 q2 q3 : Fin d → ℝ) :
        u1 * u2 * ((2⁻¹ : ℝ) * ∑ m : Fin d, (g1 m * q1 m + g2 m * q2 m + g3 m * q3 m)) * c2 =
          (2⁻¹ : ℝ) * (∑ m : Fin d, u1 * u2 * g1 m * q1 m * c2) +
            (2⁻¹ : ℝ) * (∑ m : Fin d, u1 * u2 * g2 m * q2 m * c2) +
            (2⁻¹ : ℝ) * (∑ m : Fin d, u1 * u2 * g3 m * q3 m * c2) := by
      simp_rw [Finset.sum_add_distrib, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
      congr 1 <;> [congr 1; skip] <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [qTorsionRaised_eq_half_cyclic hPi hdet, hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hT1 :
      (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ m : Fin d,
          (Ginv x)⁻¹ j b * (Ginv x)⁻¹ k c * Ginv x i m * qFluxCoord Pi x j k m *
            qFluxCoord Pi x b c i) =
        ∑ j : Fin d, ∑ n : Fin d, ∑ m : Fin d, ∑ p : Fin d, ∑ l : Fin d, ∑ k : Fin d,
          qFluxCoord Pi x j n m * (Ginv x p m * qFluxCoord Pi x l k p) *
            (Ginv x)⁻¹ j l * (Ginv x)⁻¹ n k := by
    rw [sum_comm_2_3 (fun i j k b c ↦ ∑ m : Fin d, (Ginv x)⁻¹ j b * (Ginv x)⁻¹ k c *
      Ginv x i m * qFluxCoord Pi x j k m * qFluxCoord Pi x b c i)]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦
      Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← sum_comm_1_2]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ by
        rw [inv_symm_apply hGx b j, inv_symm_apply hGx c k, hGx.apply m i]; ring
  have hT_rhs :
      (∑ j : Fin d, ∑ n : Fin d, ∑ m : Fin d, ∑ p : Fin d, ∑ l : Fin d, ∑ k : Fin d,
          qFluxCoord Pi x j n m * (qFluxCoord Pi x m l p * Ginv x p k) *
            (Ginv x)⁻¹ j l * (Ginv x)⁻¹ n k) =
        ∑ j : Fin d, ∑ n : Fin d, ∑ m : Fin d, ∑ l : Fin d,
          qFluxCoord Pi x j n m * qFluxCoord Pi x m l n * (Ginv x)⁻¹ j l := by
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun n _ ↦
      Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp_rw [show ∀ p k, qFluxCoord Pi x j n m * (qFluxCoord Pi x m l p * Ginv x p k) *
      (Ginv x)⁻¹ j l * (Ginv x)⁻¹ n k = (Ginv x)⁻¹ n k * Ginv x k p *
        (qFluxCoord Pi x j n m * qFluxCoord Pi x m l p * (Ginv x)⁻¹ j l) from
      fun p k ↦ by rw [hGx.apply p k]; ring]
    exact hinv_con n _
  have hT2 :
      (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ m : Fin d,
          (Ginv x)⁻¹ j b * (Ginv x)⁻¹ k c * Ginv x j m * qFluxCoord Pi x k i m *
            qFluxCoord Pi x b c i) =
        ∑ j : Fin d, ∑ n : Fin d, ∑ m : Fin d, ∑ l : Fin d,
          qFluxCoord Pi x j n m * qFluxCoord Pi x m l n * (Ginv x)⁻¹ j l := by
    trans ∑ i : Fin d, ∑ k : Fin d, ∑ b : Fin d, ∑ c : Fin d,
        (Ginv x)⁻¹ k c * qFluxCoord Pi x k i b * qFluxCoord Pi x b c i
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sum_comm_1_3 (fun j k b c ↦ ∑ m : Fin d, (Ginv x)⁻¹ j b * (Ginv x)⁻¹ k c *
        Ginv x j m * qFluxCoord Pi x k i m * qFluxCoord Pi x b c i)]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun b _ ↦
        Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.sum_comm]
      simp_rw [show ∀ m j, (Ginv x)⁻¹ j b * (Ginv x)⁻¹ k c * Ginv x j m * qFluxCoord Pi x k i m *
        qFluxCoord Pi x b c i = (Ginv x)⁻¹ b j * Ginv x j m *
          ((Ginv x)⁻¹ k c * qFluxCoord Pi x k i m * qFluxCoord Pi x b c i) from
        fun m j ↦ by rw [inv_symm_apply hGx b j]; ring]
      exact hinv_con b _
    · conv_lhs => arg 2; ext _; rw [sum_comm_1_2]
      rw [sum_comm_1_2, Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun b _ ↦
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by
          rw [qFluxCoord_skew hPi x c b i, qFluxCoord_skew hPi x i k b, inv_symm_apply hGx c k]
          ring
  have hT3 :
      (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ m : Fin d,
          (Ginv x)⁻¹ j b * (Ginv x)⁻¹ k c * Ginv x k m * qFluxCoord Pi x i j m *
            qFluxCoord Pi x b c i) =
        ∑ j : Fin d, ∑ n : Fin d, ∑ m : Fin d, ∑ l : Fin d,
          qFluxCoord Pi x j n m * qFluxCoord Pi x m l n * (Ginv x)⁻¹ j l := by
    trans ∑ i : Fin d, ∑ j : Fin d, ∑ b : Fin d, ∑ c : Fin d,
        (Ginv x)⁻¹ j b * qFluxCoord Pi x i j c * qFluxCoord Pi x b c i
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sum_comm_1_2]; refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.sum_comm]
      simp_rw [show ∀ m k, (Ginv x)⁻¹ j b * (Ginv x)⁻¹ k c * Ginv x k m * qFluxCoord Pi x i j m *
        qFluxCoord Pi x b c i = (Ginv x)⁻¹ c k * Ginv x k m *
          ((Ginv x)⁻¹ j b * qFluxCoord Pi x i j m * qFluxCoord Pi x b c i) from
        fun m k ↦ by rw [inv_symm_apply hGx c k]; ring]
      exact hinv_con c _
    · conv_lhs => arg 2; ext _; rw [sum_comm_1_2]
      rw [sum_comm_1_2]
      exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [inv_symm_apply hGx b j]; ring
  have hsplit_pt (j n m p l k : Fin d) :
      qFluxCoord Pi x j n m *
          (Ginv x p m * qFluxCoord Pi x l k p + 2 * qFluxCoord Pi x m l p * Ginv x p k) *
          (Ginv x)⁻¹ j l * (Ginv x)⁻¹ n k =
        qFluxCoord Pi x j n m * (Ginv x p m * qFluxCoord Pi x l k p) *
            (Ginv x)⁻¹ j l * (Ginv x)⁻¹ n k +
          2 * (qFluxCoord Pi x j n m * (qFluxCoord Pi x m l p * Ginv x p k) *
            (Ginv x)⁻¹ j l * (Ginv x)⁻¹ n k) := by ring
  simp_rw [hexp, hT1, hT2, hT3, hsplit_pt, Finset.sum_add_distrib, ← Finset.mul_sum, hT_rhs]; ring

/-- Exact algebraic equivalence between the unified Lagrangian `R_G - 1/48 T²` and the expanded
`(Q, R)`-flux Lagrangian (repaired Eq. (5.5)). -/
theorem openFluxLagrangianUnified_eq_expanded
    {Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hGx : (Ginv x).IsSymm) (hPi : ∀ y, (Pi y)ᵀ = -Pi y)
    (hdet : IsUnit (Ginv x).det) :
    openFluxLagrangianUnified Ginv Pi x = openFluxLagrangianExpanded Ginv Pi x := by
  rw [openFluxLagrangianUnified_def, openFluxLagrangianExpanded_def, torsionSq_expand hGx,
    sum_rFlux_qTorsionRaised_eq hGx hPi hdet, sum_qTorsionRaised_sq_eq hGx hPi hdet]
  ring

end ActionDefinitionsAndAlgebra

/-! ### 3. Pointwise Ricci contraction and covariant boundary-divergence identities -/

section PointwiseContractionAndBoundaryDiv

variable {d : ℕ}

private lemma qTorsionPart_eq_raised
    {Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hdet : IsUnit (Ginv x).det) (a b c : Fin d) :
    qTorsionPart Ginv Pi x a b c =
      ∑ p : Fin d, (Ginv x)⁻¹ c p * qTorsionRaised Ginv Pi x a b p := by
  simp only [qTorsionRaised_def, sum_inv_mul_left_fn hdet c]

private lemma sum_inv_mul_lowered_pair
    {Ginv : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hGx : (Ginv x).IsSymm)
    (A_lo B_lo A B : Fin d → Fin d → Fin d → ℝ)
    (hA : ∀ a b c, A_lo a b c = ∑ p : Fin d, (Ginv x)⁻¹ c p * A a b p)
    (hB : ∀ a b c, B_lo a b c = ∑ q : Fin d, (Ginv x)⁻¹ c q * B a b q)
    (hB_cyc : ∀ a b c, B b c a = B a b c) :
    (∑ j : Fin d, ∑ k : Fin d, (Ginv x)⁻¹ j k *
        ∑ i : Fin d, ∑ m : Fin d, A_lo j m i * B_lo i k m) =
      ∑ j : Fin d, ∑ m : Fin d, ∑ p : Fin d, ∑ k : Fin d, ∑ q : Fin d, ∑ i : Fin d,
        (Ginv x)⁻¹ j k * (Ginv x)⁻¹ m q * (Ginv x)⁻¹ p i * A j m p * B k q i := by
  simp_rw [hA, hB, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_congr rfl fun _ _ ↦ sum_comm_1_3 _,
    sum_comm_1_2 (fun k m p ↦ ∑ q : Fin d, ∑ i : Fin d,
      (Ginv x)⁻¹ j k * (((Ginv x)⁻¹ i p * A j m p) * ((Ginv x)⁻¹ m q * B i k q)))]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun p _ ↦
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun q _ ↦
    Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inv_symm_apply hGx i p, hB_cyc i k q]; ring

private lemma sum_lowered_contract_symm
    {Ginv : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (A_lo A : Fin d → Fin d → Fin d → ℝ)
    (hA : ∀ a b c, A_lo a b c = ∑ p : Fin d, (Ginv x)⁻¹ c p * A a b p)
    (hA_skew : ∀ a b c, A b a c = -A a b c) (j k : Fin d) :
    (∑ l : Fin d, ∑ m : Fin d, A_lo k m l * A_lo l j m) =
      ∑ l : Fin d, ∑ m : Fin d, A_lo j m l * A_lo l k m := by
  have hexp (a b : Fin d) :
      (∑ l : Fin d, ∑ m : Fin d, A_lo a m l * A_lo l b m) =
        ∑ l : Fin d, ∑ m : Fin d, ∑ p : Fin d, ∑ q : Fin d,
          (Ginv x)⁻¹ l p * (Ginv x)⁻¹ m q * A a m p * A l b q := by
    simp_rw [hA, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp k j, hexp j k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  rw [hA_skew m k p, hA_skew j l q]; ring

/-- Contraction `∑_{j,k} G_{jk} Ric_{T*M}^{jk} = R_G - 1/16 T²`. -/
theorem sum_inv_mul_contravariantRicciCoord_eq
    {Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hG : ∀ y, (Ginv y).IsSymm) (hPi : ∀ y, (Pi y)ᵀ = -Pi y)
    (hdet : IsUnit (Ginv x).det)
    (hG_cd : ∀ a b, ContDiffAt ℝ 2 (fun y ↦ Ginv y a b) x)
    (hPi_cd : ∀ a b, ContDiffAt ℝ 2 (fun y ↦ Pi y a b) x) :
    ∑ j : Fin d, ∑ k : Fin d, (Ginv x)⁻¹ j k * contravariantRicciCoord Ginv Pi x j k =
      contravariantSymRicciScalar Ginv Pi x - (16⁻¹ : ℝ) * contravariantTorsionSq Ginv Pi x := by
  have hRR := sum_inv_mul_lowered_pair (hG x) (rFluxLowered Ginv Pi x) (rFluxLowered Ginv Pi x)
    (rFluxCoord Pi x) (rFluxCoord Pi x) (rFluxLowered_def Ginv Pi x) (rFluxLowered_def Ginv Pi x)
    (rFluxCoord_cyc x)
  have hRX := sum_inv_mul_lowered_pair (hG x) (rFluxLowered Ginv Pi x) (qTorsionPart Ginv Pi x)
    (rFluxCoord Pi x) (qTorsionRaised Ginv Pi x) (rFluxLowered_def Ginv Pi x)
    (qTorsionPart_eq_raised hdet) (fun a b c ↦ qTorsionRaised_cyclic hPi hdet a b c)
  have hXX := sum_inv_mul_lowered_pair (hG x) (qTorsionPart Ginv Pi x) (qTorsionPart Ginv Pi x)
    (qTorsionRaised Ginv Pi x) (qTorsionRaised Ginv Pi x) (qTorsionPart_eq_raised hdet)
    (qTorsionPart_eq_raised hdet) (fun a b c ↦ qTorsionRaised_cyclic hPi hdet a b c)
  have hRX_swap :
      (∑ j : Fin d, ∑ k : Fin d, (Ginv x)⁻¹ j k *
          ((∑ i : Fin d, ∑ m : Fin d,
              rFluxLowered Ginv Pi x j m i * qTorsionPart Ginv Pi x i k m) +
            ∑ i : Fin d, ∑ m : Fin d,
              rFluxLowered Ginv Pi x k m i * qTorsionPart Ginv Pi x i j m)) =
        2 * ∑ j : Fin d, ∑ k : Fin d, (Ginv x)⁻¹ j k *
          ∑ i : Fin d, ∑ m : Fin d,
            rFluxLowered Ginv Pi x j m i * qTorsionPart Ginv Pi x i k m := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [show (∑ j : Fin d, ∑ k : Fin d, (Ginv x)⁻¹ j k * ∑ i : Fin d, ∑ m : Fin d,
        rFluxLowered Ginv Pi x k m i * qTorsionPart Ginv Pi x i j m) =
      ∑ j : Fin d, ∑ k : Fin d, (Ginv x)⁻¹ j k * ∑ i : Fin d, ∑ m : Fin d,
        rFluxLowered Ginv Pi x j m i * qTorsionPart Ginv Pi x i k m from by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [inv_symm_apply (hG x) k j]]
    ring
  have hdiv_zero (T : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → ℝ)
      (hT : ∀ y j k i, T y k j i = -T y j k i) :
      (∑ j : Fin d, ∑ k : Fin d, (Ginv x)⁻¹ j k * contravariantDivSym21 Ginv Pi T x j k) = 0 := by
    rw [show (∑ j : Fin d, ∑ k : Fin d, (Ginv x)⁻¹ j k * contravariantDivSym21 Ginv Pi T x j k) =
        ∑ j : Fin d, ∑ k : Fin d, contravariantDivSym21 Ginv Pi T x j k * (Ginv x)⁻¹ j k from
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
    exact sum_skew_mul_symm_eq_zero (fun j k ↦ contravariantDivSym21_skew Ginv Pi T hT x j k)
      (fun j k ↦ inv_symm_apply (hG x) k j)
  have hpt (j k : Fin d) :
      (Ginv x)⁻¹ j k * contravariantRicciCoord Ginv Pi x j k =
        (Ginv x)⁻¹ j k * contravariantSymRicciCoord Ginv Pi x j k -
          (4⁻¹ : ℝ) * ((Ginv x)⁻¹ j k * ∑ l : Fin d, ∑ m : Fin d,
            rFluxLowered Ginv Pi x j m l * rFluxLowered Ginv Pi x l k m) -
          (2⁻¹ : ℝ) * ((Ginv x)⁻¹ j k * ∑ i : Fin d, ∑ m : Fin d,
            (rFluxLowered Ginv Pi x j m i * qTorsionPart Ginv Pi x i k m +
              rFluxLowered Ginv Pi x k m i * qTorsionPart Ginv Pi x i j m)) -
          (Ginv x)⁻¹ j k * ∑ i : Fin d, ∑ m : Fin d,
            qTorsionPart Ginv Pi x j m i * qTorsionPart Ginv Pi x i k m +
          (2⁻¹ : ℝ) *
            ((Ginv x)⁻¹ j k * contravariantDivSym21 Ginv Pi (rFluxLowered Ginv Pi) x j k) +
          (Ginv x)⁻¹ j k * contravariantDivSym21 Ginv Pi (qTorsionPart Ginv Pi) x j k := by
    rw [contravariantRicciCoord_eq_decomp hG hPi hdet hG_cd hPi_cd]; ring
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [← contravariantSymRicciScalar_def, hRR, ← rFluxSq_def, hRX_swap, hRX, hXX,
    hdiv_zero (rFluxLowered Ginv Pi) (rFluxLowered_skew Ginv hPi),
    hdiv_zero (qTorsionPart Ginv Pi) (fun y j k i ↦ qTorsionPart_skew Ginv hPi y k j i),
    torsionSq_expand (hG x)]
  ring

/-- Covector `U_i = ∑_{j,k} (G Π G)_{jk} (1/2 R^{jk}_i + 𝒳^{jk}_i)` in the boundary divergence
term of Section 5.1. -/
def openFluxBoundaryCovector
    (Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) : ℝ :=
  ∑ j : Fin d, ∑ k : Fin d,
    ((Ginv x)⁻¹ * Pi x * (Ginv x)⁻¹) j k *
      ((2⁻¹ : ℝ) * rFluxLowered Ginv Pi x j k i + qTorsionPart Ginv Pi x j k i)

/-- Definitional unfolding of `openFluxBoundaryCovector`. -/
theorem openFluxBoundaryCovector_def
    (Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    openFluxBoundaryCovector Ginv Pi x i =
      ∑ j : Fin d, ∑ k : Fin d,
        ((Ginv x)⁻¹ * Pi x * (Ginv x)⁻¹) j k *
          ((2⁻¹ : ℝ) * rFluxLowered Ginv Pi x j k i + qTorsionPart Ginv Pi x j k i) := by rfl

/-- Boundary vector field `V^l = ∑_j (G⁻¹ + Π)^{jl} √(det G⁻¹) U_j` whose Euclidean divergence
integrates to zero for compactly supported configurations. -/
def openFluxBoundaryVec
    (Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (l : Fin d) : ℝ :=
  ∑ j : Fin d, (Ginv x + Pi x) j l * Real.sqrt (Ginv x).det *
    openFluxBoundaryCovector Ginv Pi x j

/-- Definitional unfolding of `openFluxBoundaryVec`. -/
theorem openFluxBoundaryVec_def
    (Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (l : Fin d) :
    openFluxBoundaryVec Ginv Pi x l =
      ∑ j : Fin d, (Ginv x + Pi x) j l * Real.sqrt (Ginv x).det *
        openFluxBoundaryCovector Ginv Pi x j := by rfl

private lemma diffAt_loweredPi
    {Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hG : ∀ a b, ContDiffAt ℝ 1 (fun y ↦ Ginv y a b) x)
    (hPi : ∀ a b, DifferentiableAt ℝ (fun y ↦ Pi y a b) x) (hdet : IsUnit (Ginv x).det)
    (j k : Fin d) :
    DifferentiableAt ℝ (fun y ↦ ((Ginv y)⁻¹ * Pi y * (Ginv y)⁻¹) j k) x := by
  rw [show (fun y ↦ ((Ginv y)⁻¹ * Pi y * (Ginv y)⁻¹) j k) = fun y ↦
      ∑ n : Fin d, ∑ r : Fin d, (Ginv y)⁻¹ j n * Pi y n r * (Ginv y)⁻¹ r k from by
    ext y; simp only [Matrix.mul_apply, Finset.sum_mul]; exact Finset.sum_comm]
  exact diff_sum Finset.univ fun n _ ↦ diff_sum Finset.univ fun r _ ↦
    ((diffAt_Ginv_inv hG hdet j n).mul (hPi n r)).mul (diffAt_Ginv_inv hG hdet r k)

private lemma diffAt_openFluxBoundaryCovector
    {Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hG : ∀ a b, ContDiffAt ℝ 1 (fun y ↦ Ginv y a b) x)
    (hPi : ∀ a b, ContDiffAt ℝ 2 (fun y ↦ Pi y a b) x) (hdet : IsUnit (Ginv x).det)
    (i : Fin d) :
    DifferentiableAt ℝ (fun y ↦ openFluxBoundaryCovector Ginv Pi y i) x := by
  have hPi1 (a b : Fin d) : DifferentiableAt ℝ (fun y ↦ Pi y a b) x :=
    ((hPi a b).of_le (by norm_num)).differentiableAt one_ne_zero
  simp only [openFluxBoundaryCovector_def]
  exact diff_sum Finset.univ fun j _ ↦ diff_sum Finset.univ fun k _ ↦
    (diffAt_loweredPi hG hPi1 hdet j k).mul
      (((diffAt_rFluxLowered hG hPi hdet j k i).const_mul _).add
        (diffAt_qTorsionPart hG hPi hdet j k i))

private lemma leibniz_loweredPi_div
    {Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hdet : IsUnit (Ginv x).det)
    (hG_cd : ∀ a b, ContDiffAt ℝ 1 (fun y ↦ Ginv y a b) x)
    (hPi_cd : ∀ a b, ContDiffAt ℝ 2 (fun y ↦ Pi y a b) x) :
    -(∑ j : Fin d, ∑ k : Fin d,
        ((Ginv x)⁻¹ * Pi x * (Ginv x)⁻¹) j k *
          ((2⁻¹ : ℝ) * contravariantDivSym21 Ginv Pi (rFluxLowered Ginv Pi) x j k +
            contravariantDivSym21 Ginv Pi (qTorsionPart Ginv Pi) x j k)) +
      contravariantDivSym1 Ginv Pi (openFluxBoundaryCovector Ginv Pi) x =
      ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
        contravariantSymCovDeriv02 Ginv Pi (fun y ↦ (Ginv y)⁻¹ * Pi y * (Ginv y)⁻¹) x i j k *
          ((2⁻¹ : ℝ) * rFluxLowered Ginv Pi x j k i + qTorsionPart Ginv Pi x j k i) := by
  have hPi_df (a b : Fin d) : DifferentiableAt ℝ (fun y ↦ Pi y a b) x :=
    ((hPi_cd a b).of_le (by norm_num)).differentiableAt one_ne_zero
  let M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
    fun y ↦ (Ginv y)⁻¹ * Pi y * (Ginv y)⁻¹
  let D : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → ℝ :=
    fun y j k i ↦ (2⁻¹ : ℝ) * rFluxLowered Ginv Pi y j k i + qTorsionPart Ginv Pi y j k i
  have hM_df (j k : Fin d) : DifferentiableAt ℝ (fun y ↦ M y j k) x :=
    diffAt_loweredPi hG_cd hPi_df hdet j k
  have hRl_df (j k i : Fin d) : DifferentiableAt ℝ (fun y ↦ rFluxLowered Ginv Pi y j k i) x :=
    diffAt_rFluxLowered hG_cd hPi_cd hdet j k i
  have hX_df (j k i : Fin d) : DifferentiableAt ℝ (fun y ↦ qTorsionPart Ginv Pi y j k i) x :=
    diffAt_qTorsionPart hG_cd hPi_cd hdet j k i
  have hD_df (j k i : Fin d) : DifferentiableAt ℝ (fun y ↦ D y j k i) x :=
    ((hRl_df j k i).const_mul _).add (hX_df j k i)
  have hd_U (i m : Fin d) :
      coordDeriv m (fun y ↦ openFluxBoundaryCovector Ginv Pi y i) x =
        ∑ j : Fin d, ∑ k : Fin d,
          (coordDeriv m (fun y ↦ M y j k) x * D x j k i +
            M x j k * coordDeriv m (fun y ↦ D y j k i) x) := by
    have hf1 (j k : Fin d) : DifferentiableAt ℝ (fun y ↦ M y j k * D y j k i) x :=
      (hM_df j k).mul (hD_df j k i)
    rw [show (fun y ↦ openFluxBoundaryCovector Ginv Pi y i) =
        fun y ↦ ∑ j : Fin d, ∑ k : Fin d, M y j k * D y j k i from rfl,
      coordDeriv_sum Finset.univ m fun j _ ↦ diff_sum Finset.univ fun k _ ↦ hf1 j k]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coordDeriv_sum Finset.univ m fun k _ ↦ hf1 j k]
    exact Finset.sum_congr rfl fun k _ ↦ coordDeriv_mul m (hM_df j k) (hD_df j k i)
  have hd_D (j k i m : Fin d) :
      coordDeriv m (fun y ↦ D y j k i) x =
        (2⁻¹ : ℝ) * coordDeriv m (fun y ↦ rFluxLowered Ginv Pi y j k i) x +
          coordDeriv m (fun y ↦ qTorsionPart Ginv Pi y j k i) x := by
    have h2R : DifferentiableAt ℝ (fun y ↦ (2⁻¹ : ℝ) * rFluxLowered Ginv Pi y j k i) x :=
      (hRl_df j k i).const_mul _
    rw [show (fun y ↦ D y j k i) =
        fun y ↦ (2⁻¹ : ℝ) * rFluxLowered Ginv Pi y j k i + qTorsionPart Ginv Pi y j k i from rfl,
      coordDeriv_add m h2R (hX_df j k i)]
    have hsm := coordDeriv_const_smul m (2⁻¹ : ℝ) (hRl_df j k i)
    simp only [smul_eq_mul] at hsm; rw [hsm]
  have hdiv1_eq :
      contravariantDivSym1 Ginv Pi (openFluxBoundaryCovector Ginv Pi) x =
        (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
            (∑ m : Fin d, (Ginv x + Pi x) i m * coordDeriv m (fun y ↦ M y j k) x) * D x j k i) +
          (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
            M x j k * ∑ m : Fin d, (Ginv x + Pi x) i m * coordDeriv m (fun y ↦ D y j k i) x) +
          ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
            M x j k * ∑ a : Fin d, contravariantSymConn Ginv Pi x i a i * D x j k a := by
    rw [contravariantDivSym1_def]
    have hm_split (i : Fin d) :
        (∑ m : Fin d, (Ginv x + Pi x) i m *
            coordDeriv m (fun y ↦ openFluxBoundaryCovector Ginv Pi y i) x) =
          (∑ j : Fin d, ∑ k : Fin d,
              (∑ m : Fin d, (Ginv x + Pi x) i m * coordDeriv m (fun y ↦ M y j k) x) * D x j k i) +
            ∑ j : Fin d, ∑ k : Fin d, M x j k *
              ∑ m : Fin d, (Ginv x + Pi x) i m * coordDeriv m (fun y ↦ D y j k i) x := by
      simp_rw [hd_U, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
      conv_lhs => arg 1; rw [sum_comm_1_2]
      conv_lhs => arg 2; rw [sum_comm_1_2]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
      · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have ha_split (i : Fin d) :
        (∑ a : Fin d, contravariantSymConn Ginv Pi x i a i * openFluxBoundaryCovector Ginv Pi x a) =
          ∑ j : Fin d, ∑ k : Fin d, M x j k *
            ∑ a : Fin d, contravariantSymConn Ginv Pi x i a i * D x j k a := by
      simp_rw [openFluxBoundaryCovector_def, Finset.mul_sum]
      rw [sum_comm_1_2 (fun a j k ↦ contravariantSymConn Ginv Pi x i a i * (M x j k * D x j k a))]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hm_split, ha_split, Finset.sum_add_distrib]
  have hdiv21_eq :
      (∑ j : Fin d, ∑ k : Fin d, M x j k *
          ((2⁻¹ : ℝ) * contravariantDivSym21 Ginv Pi (rFluxLowered Ginv Pi) x j k +
            contravariantDivSym21 Ginv Pi (qTorsionPart Ginv Pi) x j k)) =
        (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
            M x j k * ∑ m : Fin d, (Ginv x + Pi x) i m * coordDeriv m (fun y ↦ D y j k i) x) +
          (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
            M x j k * ∑ a : Fin d, contravariantSymConn Ginv Pi x i a i * D x j k a) -
          (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
            (∑ a : Fin d, contravariantSymConn Ginv Pi x i a j * M x a k) * D x j k i) -
          ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
            (∑ a : Fin d, contravariantSymConn Ginv Pi x i a k * M x j a) * D x j k i := by
    have hpt (j k : Fin d) :
        M x j k * ((2⁻¹ : ℝ) * contravariantDivSym21 Ginv Pi (rFluxLowered Ginv Pi) x j k +
            contravariantDivSym21 Ginv Pi (qTorsionPart Ginv Pi) x j k) =
          ∑ i : Fin d,
            (M x j k * ∑ m : Fin d, (Ginv x + Pi x) i m * coordDeriv m (fun y ↦ D y j k i) x +
              M x j k * ∑ a : Fin d, contravariantSymConn Ginv Pi x i a i * D x j k a -
              M x j k * ∑ a : Fin d, contravariantSymConn Ginv Pi x i j a * D x a k i -
              M x j k * ∑ a : Fin d, contravariantSymConn Ginv Pi x i k a * D x j a i) := by
      rw [contravariantDivSym21_def, contravariantDivSym21_def, Finset.mul_sum,
        ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcd : (2⁻¹ : ℝ) * ∑ m : Fin d, (Ginv x + Pi x) i m *
            coordDeriv m (fun y ↦ rFluxLowered Ginv Pi y j k i) x +
          ∑ m : Fin d, (Ginv x + Pi x) i m * coordDeriv m (fun y ↦ qTorsionPart Ginv Pi y j k i) x =
          ∑ m : Fin d, (Ginv x + Pi x) i m * coordDeriv m (fun y ↦ D y j k i) x := by
        simp_rw [hd_D, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have ha (c : Fin d → ℝ) (p : Fin d → Fin d × Fin d × Fin d) :
          (2⁻¹ : ℝ) * ∑ a, c a * rFluxLowered Ginv Pi x (p a).1 (p a).2.1 (p a).2.2 +
            ∑ a, c a * qTorsionPart Ginv Pi x (p a).1 (p a).2.1 (p a).2.2 =
            ∑ a, c a * D x (p a).1 (p a).2.1 (p a).2.2 := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [D]; ring
      rw [show ∀ r1 r2 r3 r4 q1 q2 q3 q4 : ℝ,
          M x j k * ((2⁻¹ : ℝ) * (r1 + r2 - r3 - r4) + (q1 + q2 - q3 - q4)) =
            M x j k * (2⁻¹ * r1 + q1) + M x j k * (2⁻¹ * r2 + q2) -
              M x j k * (2⁻¹ * r3 + q3) - M x j k * (2⁻¹ * r4 + q4) from
        fun _ _ _ _ _ _ _ _ ↦ by ring, hcd,
        ha _ fun a ↦ (j, k, a), ha _ fun a ↦ (a, k, i), ha _ fun a ↦ (j, a, i)]
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [sum_comm_2_1 (fun j k i ↦ M x j k *
        ∑ m : Fin d, (Ginv x + Pi x) i m * coordDeriv m (fun y ↦ D y j k i) x),
      sum_comm_2_1 (fun j k i ↦ M x j k *
        ∑ a : Fin d, contravariantSymConn Ginv Pi x i a i * D x j k a)]
    have hs1 : (∑ j : Fin d, ∑ k : Fin d, ∑ i : Fin d,
          M x j k * ∑ a : Fin d, contravariantSymConn Ginv Pi x i j a * D x a k i) =
        ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
          (∑ a : Fin d, contravariantSymConn Ginv Pi x i a j * M x a k) * D x j k i := by
      rw [sum_comm_2_1]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [sum_comm_1_2, Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
    have hs2 : (∑ j : Fin d, ∑ k : Fin d, ∑ i : Fin d,
          M x j k * ∑ a : Fin d, contravariantSymConn Ginv Pi x i k a * D x j a i) =
        ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
          (∑ a : Fin d, contravariantSymConn Ginv Pi x i a k * M x j a) * D x j k i := by
      rw [sum_comm_2_1]; refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
      simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hs1, hs2]
  have hcov_sum : (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
        contravariantSymCovDeriv02 Ginv Pi M x i j k * D x j k i) =
      (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
          (∑ m : Fin d, (Ginv x + Pi x) i m * coordDeriv m (fun y ↦ M y j k) x) * D x j k i) +
        (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
          (∑ a : Fin d, contravariantSymConn Ginv Pi x i a j * M x a k) * D x j k i) +
        ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
          (∑ a : Fin d, contravariantSymConn Ginv Pi x i a k * M x j a) * D x j k i := by
    simp_rw [contravariantSymCovDeriv02_def, Finset.sum_add_distrib, add_mul,
      Finset.sum_add_distrib, add_assoc]
  change -(∑ j : Fin d, ∑ k : Fin d, M x j k * _) + _ =
    ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, contravariantSymCovDeriv02 Ginv Pi M x i j k * D x j k i
  linarith [hdiv1_eq, hdiv21_eq, hcov_sum]

private lemma sum_cyc_qFlux_contract
    {Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hPi : ∀ y, (Pi y)ᵀ = -Pi y) (hdet : IsUnit (Ginv x).det)
    (W : Fin d → Fin d → Fin d → ℝ) (hW_cyc : ∀ i n r, W n r i = W i n r) :
    (∑ i : Fin d, ∑ n : Fin d, ∑ r : Fin d,
        W i n r * ∑ m : Fin d, Ginv x i m * qFluxCoord Pi x n r m) =
      (2 / 3 : ℝ) * ∑ i : Fin d, ∑ n : Fin d, ∑ r : Fin d,
        W i n r * qTorsionRaised Ginv Pi x i n r := by
  have h1 : (∑ i : Fin d, ∑ n : Fin d, ∑ r : Fin d,
        W i n r * ∑ m : Fin d, Ginv x i m * qFluxCoord Pi x n r m) =
      ∑ i : Fin d, ∑ n : Fin d, ∑ r : Fin d,
        W i n r * ∑ m : Fin d, Ginv x n m * qFluxCoord Pi x r i m := by
    rw [← sum3_rot]; exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun n _ ↦ by rw [← hW_cyc r i n]
  have h2 : (∑ i : Fin d, ∑ n : Fin d, ∑ r : Fin d,
        W i n r * ∑ m : Fin d, Ginv x i m * qFluxCoord Pi x n r m) =
      ∑ i : Fin d, ∑ n : Fin d, ∑ r : Fin d,
        W i n r * ∑ m : Fin d, Ginv x r m * qFluxCoord Pi x i n m := by
    rw [sum3_rot]; exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun r _ ↦
      Finset.sum_congr rfl fun i _ ↦ by rw [← hW_cyc i n r]
  have hpt (i n r : Fin d) : 2 * (W i n r * qTorsionRaised Ginv Pi x i n r) =
      (W i n r * ∑ m : Fin d, Ginv x i m * qFluxCoord Pi x n r m) +
        (W i n r * ∑ m : Fin d, Ginv x n m * qFluxCoord Pi x r i m) +
        W i n r * ∑ m : Fin d, Ginv x r m * qFluxCoord Pi x i n m := by
    rw [qTorsionRaised_eq_half_cyclic hPi hdet, Finset.sum_add_distrib, Finset.sum_add_distrib]
    ring
  have hsum : 2 * (∑ i : Fin d, ∑ n : Fin d, ∑ r : Fin d,
        W i n r * qTorsionRaised Ginv Pi x i n r) =
      3 * ∑ i : Fin d, ∑ n : Fin d, ∑ r : Fin d,
        W i n r * ∑ m : Fin d, Ginv x i m * qFluxCoord Pi x n r m := by
    rw [show 2 * ∑ i : Fin d, ∑ n : Fin d, ∑ r : Fin d, W i n r * qTorsionRaised Ginv Pi x i n r =
      ∑ i : Fin d, ∑ n : Fin d, ∑ r : Fin d, 2 * (W i n r * qTorsionRaised Ginv Pi x i n r) by
      simp_rw [Finset.mul_sum]]
    simp_rw [hpt, Finset.sum_add_distrib, ← h1, ← h2]; ring
  linarith

/-- **Line 695 divergence/lowering identity**:
`-∑_{j,k} (G Π G)_{jk} (1/2 D̃_G R^{jk} + D̃_G 𝒳^{jk}) + D̃_G^i U_i = 1/24 T²`. -/
theorem neg_sum_lowered_pi_mul_div_add_divSym1_eq
    {Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hG : ∀ y, (Ginv y).IsSymm) (hPi : ∀ y, (Pi y)ᵀ = -Pi y)
    (hdet : IsUnit (Ginv x).det)
    (hG_cd : ∀ a b, ContDiffAt ℝ 1 (fun y ↦ Ginv y a b) x)
    (hPi_cd : ∀ a b, ContDiffAt ℝ 2 (fun y ↦ Pi y a b) x) :
    -(∑ j : Fin d, ∑ k : Fin d,
        ((Ginv x)⁻¹ * Pi x * (Ginv x)⁻¹) j k *
          ((2⁻¹ : ℝ) * contravariantDivSym21 Ginv Pi (rFluxLowered Ginv Pi) x j k +
            contravariantDivSym21 Ginv Pi (qTorsionPart Ginv Pi) x j k)) +
      contravariantDivSym1 Ginv Pi (openFluxBoundaryCovector Ginv Pi) x =
      (24⁻¹ : ℝ) * contravariantTorsionSq Ginv Pi x := by
  have hPi_df (a b : Fin d) : DifferentiableAt ℝ (fun y ↦ Pi y a b) x :=
    ((hPi_cd a b).of_le (by norm_num)).differentiableAt one_ne_zero
  let D : Fin d → Fin d → Fin d → ℝ :=
    fun j k i ↦ (2⁻¹ : ℝ) * rFluxLowered Ginv Pi x j k i + qTorsionPart Ginv Pi x j k i
  let W : Fin d → Fin d → Fin d → ℝ := fun i n r ↦
    (4⁻¹ : ℝ) * ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
      (Ginv x)⁻¹ i a * (Ginv x)⁻¹ n b * (Ginv x)⁻¹ r c * contravariantTorsionCoord Ginv Pi x a b c
  have hW_eq (i n r : Fin d) :
      (∑ j : Fin d, ∑ k : Fin d, (Ginv x)⁻¹ j n * (Ginv x)⁻¹ r k * D j k i) = W i n r := by
    have hD_T (j k : Fin d) : D j k i = ∑ a : Fin d,
        (4⁻¹ : ℝ) * ((Ginv x)⁻¹ i a * contravariantTorsionCoord Ginv Pi x a j k) := by
      simp only [D, rFluxLowered_def, qTorsionPart_eq_raised hdet, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← contravariantTorsionCoord_cyclic hPi hdet a j k,
        contravariantTorsionCoord_eq_two_rFlux_add_four_qTorsionRaised]; ring
    simp_rw [hD_T, Finset.mul_sum, show ∀ j k a : Fin d,
      ((Ginv x)⁻¹ j n * (Ginv x)⁻¹ r k) * ((4⁻¹ : ℝ) * ((Ginv x)⁻¹ i a *
        contravariantTorsionCoord Ginv Pi x a j k)) =
      (4⁻¹ : ℝ) * ((Ginv x)⁻¹ i a * (Ginv x)⁻¹ n j * (Ginv x)⁻¹ r k *
        contravariantTorsionCoord Ginv Pi x a j k) from
      fun j k a ↦ by rw [inv_symm_apply (hG x) j n]; ring, ← Finset.mul_sum]
    exact congrArg ((4⁻¹ : ℝ) * ·) (sum_comm_2_1 _)
  have hW_step : (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
        contravariantSymCovDeriv02 Ginv Pi (fun y ↦ (Ginv y)⁻¹ * Pi y * (Ginv y)⁻¹) x i j k *
          D j k i) =
      ∑ i : Fin d, ∑ n : Fin d, ∑ r : Fin d,
        W i n r * contravariantSymCovDeriv20 Ginv Pi Pi x i n r := by
    simp_rw [contravariantSymCovDeriv02_lowered_pi hG hG_cd hdet hPi_df]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; simp_rw [Finset.sum_mul]; rw [sum_comm_2_2]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← hW_eq i n r]; simp_rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hW01 (i n r : Fin d) : W n i r = -W i n r := by
    dsimp only [W]; rw [← mul_neg]; congr 1; rw [Finset.sum_comm]
    simp_rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl
      fun c _ ↦ by rw [contravariantTorsionCoord_swap_first_two Ginv hPi x b a c]; ring
  have hW02 (i n r : Fin d) : W r n i = -W i n r := by
    dsimp only [W]; rw [← mul_neg]; congr 1; rw [sum_comm_1_2, Finset.sum_comm]
    simp_rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl
      fun a _ ↦ by rw [contravariantTorsionCoord_swap_first_last hPi hdet c b a]; ring
  have hW_cyc (i n r : Fin d) : W n r i = W i n r := by
    dsimp only [W]; congr 1; rw [← sum3_rot]
    exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl
      fun b _ ↦ by rw [contravariantTorsionCoord_cyclic hPi hdet c a b]; ring
  have hfinal : (∑ i : Fin d, ∑ n : Fin d, ∑ r : Fin d, W i n r *
        ((3⁻¹ : ℝ) * rFluxCoord Pi x i n r + ∑ m : Fin d, Ginv x i m * qFluxCoord Pi x n r m)) =
      (24⁻¹ : ℝ) * contravariantTorsionSq Ginv Pi x := by
    have hWT : (6⁻¹ : ℝ) * (∑ i : Fin d, ∑ n : Fin d, ∑ r : Fin d,
          W i n r * contravariantTorsionCoord Ginv Pi x i n r) =
        (24⁻¹ : ℝ) * contravariantTorsionSq Ginv Pi x := by
      have hpt' (i n r : Fin d) : W i n r * contravariantTorsionCoord Ginv Pi x i n r =
          (4⁻¹ : ℝ) * ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
            (Ginv x)⁻¹ i a * (Ginv x)⁻¹ n b * (Ginv x)⁻¹ r c *
              contravariantTorsionCoord Ginv Pi x i n r *
              contravariantTorsionCoord Ginv Pi x a b c := by
        dsimp only [W]; rw [mul_assoc]; congr 1; simp_rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [contravariantTorsionSq_def]; simp_rw [hpt', ← Finset.mul_sum]
      rw [← mul_assoc, show (6⁻¹ : ℝ) * 4⁻¹ = 24⁻¹ by norm_num]
    simp_rw [mul_add, Finset.sum_add_distrib, show ∀ a c : ℝ,
      a * ((3⁻¹ : ℝ) * c) = (3⁻¹ : ℝ) * (a * c) from fun _ _ ↦ by ring,
      ← Finset.mul_sum, sum_cyc_qFlux_contract hPi hdet W hW_cyc]
    rw [← show (6⁻¹ : ℝ) * ∑ i, ∑ n, ∑ r, W i n r * contravariantTorsionCoord Ginv Pi x i n r =
      (3⁻¹ : ℝ) * ∑ i, ∑ n, ∑ r, W i n r * rFluxCoord Pi x i n r +
        (2 / 3 : ℝ) * ∑ i, ∑ n, ∑ r, W i n r * qTorsionRaised Ginv Pi x i n r by
      simp_rw [Finset.mul_sum, contravariantTorsionCoord_eq_two_rFlux_add_four_qTorsionRaised,
        show ∀ w r q : ℝ, (6⁻¹ : ℝ) * (w * (2 * r + 4 * q)) =
          (3⁻¹ : ℝ) * (w * r) + (2 / 3 : ℝ) * (w * q) from fun _ _ _ ↦ by ring,
        Finset.sum_add_distrib], hWT]
  rw [leibniz_loweredPi_div hdet hG_cd hPi_cd, hW_step,
    sum_skew_mul_contravariantSymCovDeriv20_pi_eq Pi W hG hW01 hW02,
    sum_skew_mul_anchor_deriv_pi_eq Ginv Pi W x hW_cyc, hfinal]

/-- General pointwise open-string action identity retaining the explicit antisymmetric `Ric_G`
term and the anchor-divergence remainder. -/
theorem sqrtDet_mul_openActionRicciContraction_add_div_eq_general
    {Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hG : ∀ y, (Ginv y).IsSymm) (hPi : ∀ y, (Pi y)ᵀ = -Pi y)
    (hpos : 0 < (Ginv x).det)
    (hG_cd : ∀ a b, ContDiffAt ℝ 2 (fun y ↦ Ginv y a b) x)
    (hPi_cd : ∀ a b, ContDiffAt ℝ 2 (fun y ↦ Pi y a b) x) :
    Real.sqrt (Ginv x).det * openActionRicciContraction Ginv Pi x +
        ∑ l : Fin d, coordDeriv l (fun y ↦ openFluxBoundaryVec Ginv Pi y l) x =
      Real.sqrt (Ginv x).det * openFluxLagrangianUnified Ginv Pi x -
        Real.sqrt (Ginv x).det * ∑ j : Fin d, ∑ k : Fin d,
          ((Ginv x)⁻¹ * Pi x * (Ginv x)⁻¹) j k * contravariantSymRicciCoord Ginv Pi x j k +
        ∑ j : Fin d, Real.sqrt (Ginv x).det * openFluxBoundaryCovector Ginv Pi x j *
          ∑ l : Fin d, coordDeriv l (fun y ↦ (Ginv y + Pi y) j l) x := by
  have hG1 : ∀ a b, ContDiffAt ℝ 1 (fun y ↦ Ginv y a b) x :=
    fun a b ↦ (hG_cd a b).of_le (by norm_num)
  have hdiv_sqrt := sqrtDet_mul_contravariantDivSym1_eq (openFluxBoundaryCovector Ginv Pi)
    (hG x) hpos (fun a b ↦ (hG1 a b).differentiableAt one_ne_zero)
    (fun a b ↦ ((hPi_cd a b).of_le (by norm_num)).differentiableAt one_ne_zero)
    (diffAt_openFluxBoundaryCovector hG1 hPi_cd hpos.ne'.isUnit)
  have hRR_zero := sum_skew_mul_symm_eq_zero (fun j k ↦ inv_mul_pi_mul_inv_skew (hG x) (hPi x) j k)
    (sum_lowered_contract_symm (rFluxLowered Ginv Pi x) (rFluxCoord Pi x)
      (rFluxLowered_def Ginv Pi x) (rFluxCoord_skew_01 hPi x))
  have hXX_zero := sum_skew_mul_symm_eq_zero (fun j k ↦ inv_mul_pi_mul_inv_skew (hG x) (hPi x) j k)
    (sum_lowered_contract_symm (qTorsionPart Ginv Pi x) (qTorsionRaised Ginv Pi x)
      (qTorsionPart_eq_raised hpos.ne'.isUnit) (qTorsionRaised_skew_01 Ginv hPi x))
  have hRX_zero : (∑ j : Fin d, ∑ k : Fin d, ((Ginv x)⁻¹ * Pi x * (Ginv x)⁻¹) j k *
        ((∑ i : Fin d, ∑ m : Fin d, rFluxLowered Ginv Pi x j m i * qTorsionPart Ginv Pi x i k m) +
          ∑ i : Fin d, ∑ m : Fin d,
            rFluxLowered Ginv Pi x k m i * qTorsionPart Ginv Pi x i j m)) = 0 :=
    sum_skew_mul_symm_eq_zero (fun j k ↦ inv_mul_pi_mul_inv_skew (hG x) (hPi x) j k)
      fun j k ↦ add_comm _ _
  have hpi_Ric : (∑ j : Fin d, ∑ k : Fin d,
        ((Ginv x)⁻¹ * Pi x * (Ginv x)⁻¹) j k * contravariantRicciCoord Ginv Pi x j k) =
      (∑ j : Fin d, ∑ k : Fin d,
          ((Ginv x)⁻¹ * Pi x * (Ginv x)⁻¹) j k * contravariantSymRicciCoord Ginv Pi x j k) +
        ∑ j : Fin d, ∑ k : Fin d, ((Ginv x)⁻¹ * Pi x * (Ginv x)⁻¹) j k *
          ((2⁻¹ : ℝ) * contravariantDivSym21 Ginv Pi (rFluxLowered Ginv Pi) x j k +
            contravariantDivSym21 Ginv Pi (qTorsionPart Ginv Pi) x j k) := by
    simp_rw [contravariantRicciCoord_eq_decomp hG hPi hpos.ne'.isUnit hG_cd hPi_cd,
      show ∀ m s r1 r2 q x1 x2 : ℝ, m * (s - 4⁻¹ * r1 - 2⁻¹ * r2 - q + 2⁻¹ * x1 + x2) =
        m * s - 4⁻¹ * (m * r1) - 2⁻¹ * (m * r2) - m * q + m * (2⁻¹ * x1 + x2) from
        fun _ _ _ _ _ _ _ ↦ by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hRR_zero, hRX_zero, hXX_zero]; ring
  have hpt : openActionRicciContraction Ginv Pi x +
        contravariantDivSym1 Ginv Pi (openFluxBoundaryCovector Ginv Pi) x =
      openFluxLagrangianUnified Ginv Pi x -
        ∑ j : Fin d, ∑ k : Fin d,
          ((Ginv x)⁻¹ * Pi x * (Ginv x)⁻¹) j k * contravariantSymRicciCoord Ginv Pi x j k := by
    have hG_part := sum_inv_mul_contravariantRicciCoord_eq hG hPi hpos.ne'.isUnit hG_cd hPi_cd
    have hdiv_part := neg_sum_lowered_pi_mul_div_add_divSym1_eq hG hPi hpos.ne'.isUnit hG1 hPi_cd
    rw [show openActionRicciContraction Ginv Pi x =
        (∑ j, ∑ k, (Ginv x)⁻¹ j k * contravariantRicciCoord Ginv Pi x j k) -
          ∑ j, ∑ k, ((Ginv x)⁻¹ * Pi x * (Ginv x)⁻¹) j k * contravariantRicciCoord Ginv Pi x j k by
      simp_rw [openActionRicciContraction_def, sub_mul, Finset.sum_sub_distrib],
      hG_part, hpi_Ric, openFluxLagrangianUnified_def]
    linarith [hdiv_part]
  have hm := congrArg (Real.sqrt (Ginv x).det * ·) hpt
  simp_rw [openFluxBoundaryVec_def]; linarith [hdiv_sqrt, hm]

/-- Pointwise open-string action identity under symmetry of the contravariant metric Ricci tensor
`Ric_G^{jk} = Ric_G^{kj}` (e.g. for unimodular `G⁻¹`, without forcing `T = 0`) and divergence-free
anchor `∑_l ∂_l (G⁻¹ + Π)^{jl} = 0`:
`√det G⁻¹ (G_{jk} - (G Π G)_{jk}) Ric_{T*M}^{jk} + ∑_l ∂_l V^l = √det G⁻¹ (R_G - 1/48 T²)`. -/
theorem sqrtDet_mul_openActionRicciContraction_add_div_eq
    {Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hG : ∀ y, (Ginv y).IsSymm) (hPi : ∀ y, (Pi y)ᵀ = -Pi y)
    (hpos : 0 < (Ginv x).det)
    (hG_cd : ∀ a b, ContDiffAt ℝ 2 (fun y ↦ Ginv y a b) x)
    (hPi_cd : ∀ a b, ContDiffAt ℝ 2 (fun y ↦ Pi y a b) x)
    (hRicSymm : ∀ j k : Fin d,
      contravariantSymRicciCoord Ginv Pi x j k = contravariantSymRicciCoord Ginv Pi x k j)
    (hdiv : ∀ j : Fin d, ∑ l : Fin d, coordDeriv l (fun y ↦ (Ginv y + Pi y) j l) x = 0) :
    Real.sqrt (Ginv x).det * openActionRicciContraction Ginv Pi x +
        ∑ l : Fin d, coordDeriv l (fun y ↦ openFluxBoundaryVec Ginv Pi y l) x =
      Real.sqrt (Ginv x).det * openFluxLagrangianUnified Ginv Pi x := by
  have hric_zero :
      (∑ j : Fin d, ∑ k : Fin d,
          ((Ginv x)⁻¹ * Pi x * (Ginv x)⁻¹) j k * contravariantSymRicciCoord Ginv Pi x j k) = 0 :=
    sum_skew_mul_symm_eq_zero (fun j k ↦ inv_mul_pi_mul_inv_skew (hG x) (hPi x) j k)
      (fun j k ↦ (hRicSymm j k).symm)
  rw [sqrtDet_mul_openActionRicciContraction_add_div_eq_general hG hPi hpos hG_cd hPi_cd, hric_zero]
  simp_rw [hdiv, mul_zero, Finset.sum_const_zero, add_zero, sub_zero]

end PointwiseContractionAndBoundaryDiv

/-! ### 4. Global Euclidean Bochner action integral (Eq. (5.5)) -/

section GlobalActionIntegral

variable {d : ℕ}

/-- The Euclidean Bochner integral of a coordinate derivative of a compactly supported `C¹`
function vanishes. -/
theorem integral_coordDeriv_eq_zero (l : Fin d) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_cd : ContDiff ℝ 1 F) (hF_supp : HasCompactSupport F) :
    ∫ x : EuclideanSpace ℝ (Fin d), coordDeriv l F x = 0 := by
  simpa only [coordDeriv_def] using
    TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) hF_cd hF_supp
      (EuclideanSpace.single l 1)

/-- **Equation (5.5)** (unified form): for smooth `(G⁻¹, Π)` with
positive-definite `G⁻¹`, skew `Π`, symmetric `Ric_G^{jk} = Ric_G^{kj}` (e.g. for unimodular `G⁻¹`,
allowing arbitrary non-vanishing fluxes `Q, R, T`), divergence-free anchor
`∑_l ∂_l (G⁻¹ + Π)^{jl} = 0`, and compactly supported `C¹` boundary vector field `V^l`, the
open-string Ricci contraction integral equals the unified `R_G - 1/48 T²` action integral. -/
theorem integral_openActionRicciContraction_eq_unified
    {Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hG : ∀ y, (Ginv y).PosDef) (hPi : ∀ y, (Pi y)ᵀ = -Pi y)
    (hG_cd : ∀ a b, ContDiff ℝ 2 (fun y ↦ Ginv y a b))
    (hPi_cd : ∀ a b, ContDiff ℝ 2 (fun y ↦ Pi y a b))
    (hRicSymm : ∀ x j k,
      contravariantSymRicciCoord Ginv Pi x j k = contravariantSymRicciCoord Ginv Pi x k j)
    (hdiv : ∀ x j, ∑ l : Fin d, coordDeriv l (fun y ↦ (Ginv y + Pi y) j l) x = 0)
    (hV_cd : ∀ l, ContDiff ℝ 1 (fun y ↦ openFluxBoundaryVec Ginv Pi y l))
    (hV_supp : ∀ l, HasCompactSupport (fun y ↦ openFluxBoundaryVec Ginv Pi y l))
    (hInt : Integrable (fun x ↦ Real.sqrt (Ginv x).det * openActionRicciContraction Ginv Pi x)) :
    (∫ x : EuclideanSpace ℝ (Fin d),
        Real.sqrt (Ginv x).det * openActionRicciContraction Ginv Pi x) =
      ∫ x : EuclideanSpace ℝ (Fin d),
        Real.sqrt (Ginv x).det * openFluxLagrangianUnified Ginv Pi x := by
  have hG_symm : ∀ y, (Ginv y).IsSymm := fun y ↦ by
    simpa [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using (hG y).isHermitian.eq
  have hdiv_int (l : Fin d) : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      coordDeriv l (fun y ↦ openFluxBoundaryVec Ginv Pi y l) x) := by
    simpa only [coordDeriv_def] using TauCeti.integrable_fderiv_apply_of_hasCompactSupport
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (hV_cd l) (hV_supp l)
      (EuclideanSpace.single l 1)
  have hdiv_zero : (∫ x : EuclideanSpace ℝ (Fin d),
      ∑ l : Fin d, coordDeriv l (fun y ↦ openFluxBoundaryVec Ginv Pi y l) x) = 0 := by
    rw [integral_finsetSum Finset.univ fun l _ ↦ hdiv_int l]
    exact Finset.sum_eq_zero fun l _ ↦ integral_coordDeriv_eq_zero l (hV_cd l) (hV_supp l)
  have hadd := (integral_add hInt (integrable_finsetSum Finset.univ fun l _ ↦ hdiv_int l)).symm
  rw [hdiv_zero, add_zero] at hadd
  exact hadd.trans (integral_congr_ae (Filter.Eventually.of_forall fun x ↦
    sqrtDet_mul_openActionRicciContraction_add_div_eq hG_symm hPi (hG x).det_pos
      (fun a b ↦ (hG_cd a b).contDiffAt) (fun a b ↦ (hPi_cd a b).contDiffAt) (hRicSymm x)
      (hdiv x)))

/-- **Equation (5.5)** (expanded `(Q, R)`-flux form): under the hypotheses of
`integral_openActionRicciContraction_eq_unified`, the contracted Ricci action integral equals the
expanded `(Q, R)`-flux gravitational action integral. -/
theorem integral_openActionRicciContraction_eq_expanded
    {Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hG : ∀ y, (Ginv y).PosDef) (hPi : ∀ y, (Pi y)ᵀ = -Pi y)
    (hG_cd : ∀ a b, ContDiff ℝ 2 (fun y ↦ Ginv y a b))
    (hPi_cd : ∀ a b, ContDiff ℝ 2 (fun y ↦ Pi y a b))
    (hRicSymm : ∀ x j k,
      contravariantSymRicciCoord Ginv Pi x j k = contravariantSymRicciCoord Ginv Pi x k j)
    (hdiv : ∀ x j, ∑ l : Fin d, coordDeriv l (fun y ↦ (Ginv y + Pi y) j l) x = 0)
    (hV_cd : ∀ l, ContDiff ℝ 1 (fun y ↦ openFluxBoundaryVec Ginv Pi y l))
    (hV_supp : ∀ l, HasCompactSupport (fun y ↦ openFluxBoundaryVec Ginv Pi y l))
    (hInt : Integrable (fun x ↦ Real.sqrt (Ginv x).det * openActionRicciContraction Ginv Pi x)) :
    (∫ x : EuclideanSpace ℝ (Fin d),
        Real.sqrt (Ginv x).det * openActionRicciContraction Ginv Pi x) =
      ∫ x : EuclideanSpace ℝ (Fin d),
        Real.sqrt (Ginv x).det * openFluxLagrangianExpanded Ginv Pi x := by
  have hG_symm : ∀ y, (Ginv y).IsSymm := fun y ↦ by
    simpa [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using (hG y).isHermitian.eq
  rw [integral_openActionRicciContraction_eq_unified hG hPi hG_cd hPi_cd hRicSymm hdiv hV_cd
    hV_supp hInt]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    dsimp only
    rw [openFluxLagrangianUnified_eq_expanded (hG_symm x) hPi (hG x).det_pos.ne'.isUnit])

end GlobalActionIntegral

end Papers.arxiv_2106_09601
