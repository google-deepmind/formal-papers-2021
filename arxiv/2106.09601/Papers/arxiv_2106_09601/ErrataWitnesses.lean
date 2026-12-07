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

public import Papers.arxiv_2106_09601.GeneralizedLie
public import Papers.arxiv_2106_09601.OpenFluxAction
public import Papers.arxiv_2106_09601.SubbundleConnections

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.VectorField.Derivation

/-!
# Errata Counterexamples and Joint `ℝ⁴` Non-Vacuity Witness

This module provides `sorry`-free counterexamples on `EuclideanSpace ℝ (Fin 4)` for all five
verified errata in `arXiv:2106.09601v1` (E. Boffo and P. Schupp), together with a joint
`ℝ⁴` intended-domain non-vacuity witness, proved under standard Lean axioms.

## Source correspondence

- `gradedPA_non-geom-fluxes2.tex` (`arXiv:2106.09601v1`):
  lines 409, 487, 622, 626, 630, 639–650, 682, 691, 695, 699–700, 734.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_09601

open Bundle Manifold Matrix TauCeti VectorField
open scoped ContDiff Manifold Matrix Topology

/-! ### 1. Private `ℝ⁴` smooth section, derivative, and matrix helpers -/

private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev I4 := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))

private def coordFunc4 (f : E4 → ℝ) (hf : ContDiff ℝ ∞ f) : C^∞⟮I4, E4; ℝ⟯ :=
  ⟨f, hf.contMDiff⟩
private def eVec4 (i : Fin 4) (y : E4) : TangentSpace I4 y :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (EuclideanSpace.single (𝕜 := ℝ) i (1 : ℝ))
private lemma fromTangentSpace_eVec4 (i : Fin 4) (y : E4) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) y (eVec4 i y) =
      EuclideanSpace.single (𝕜 := ℝ) i (1 : ℝ) :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).apply_symm_apply _
private lemma contDiff_coord4 (i : Fin 4) : ContDiff ℝ ∞ (fun y : E4 ↦ y i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
private lemma diffAt_coord4 (i : Fin 4) (x : E4) : DifferentiableAt ℝ (fun y : E4 ↦ y i) x :=
  (contDiff_coord4 i).differentiable (by simp) x
private lemma contDiff_coordDeriv4 {f : E4 → ℝ} (hf : ContDiff ℝ ∞ f) (m : Fin 4) :
    ContDiff ℝ ∞ (coordDeriv m f) := by
  rw [show coordDeriv m f = fun x ↦ fderiv ℝ f x (EuclideanSpace.single (𝕜 := ℝ) m (1 : ℝ))
    from funext fun x ↦ coordDeriv_def m f x]
  exact (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
private lemma coordDeriv_sq_coord4 (m i : Fin 4) (x : E4) :
    coordDeriv m (fun y : E4 ↦ (y i) ^ 2) x = if m = i then 2 * x i else 0 := by
  rw [show (fun y : E4 ↦ (y i) ^ 2) = fun y : E4 ↦ y i * y i from funext fun y ↦ sq (y i),
    coordDeriv_mul m (diffAt_coord4 i x) (diffAt_coord4 i x), coordDeriv_coord]
  split_ifs <;> ring
private lemma coordDeriv_linear_zero4 (m i : Fin 4) (c : ℝ) (x : E4) :
    coordDeriv m (fun y : E4 ↦ c + y i) x = if m = i then 1 else 0 := by
  rw [coordDeriv_add m (differentiableAt_const c) (diffAt_coord4 i x), coordDeriv_const,
    zero_add, coordDeriv_coord]

private lemma coordDeriv_matrix_mul4 {ι : Type*} [Fintype ι] {A B : E4 → Matrix ι ι ℝ} {x : E4}
    (hA : ∀ a b, DifferentiableAt ℝ (fun y ↦ A y a b) x)
    (hB : ∀ a b, DifferentiableAt ℝ (fun y ↦ B y a b) x) (m : Fin 4) :
    Matrix.of (fun a b ↦ coordDeriv m (fun y ↦ (A y * B y) a b) x) =
      Matrix.of (fun a b ↦ coordDeriv m (fun y ↦ A y a b) x) * B x +
        A x * Matrix.of (fun a b ↦ coordDeriv m (fun y ↦ B y a b) x) := by
  classical
  ext a b
  rw [Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
    show (fun y ↦ (A y * B y) a b) = fun y ↦ ∑ k : ι, A y a k * B y k b from
      funext fun _ ↦ Matrix.mul_apply,
    coordDeriv_sum Finset.univ m (f := fun k y ↦ A y a k * B y k b)
      fun k _ ↦ (hA a k).fun_mul (hB k b)]
  simp_rw [fun k ↦ coordDeriv_mul m (hA a k) (hB k b), Finset.sum_add_distrib, Matrix.of_apply]

private def coordVecField4 (f : Fin 4 → E4 → ℝ) (hf : ∀ i, ContDiff ℝ ∞ (f i)) :
    Cₛ^∞⟮I4; E4, (TangentSpace I4 : E4 → Type _)⟯ where
  toFun y := ∑ i : Fin 4, f i y • EuclideanSpace.single (𝕜 := ℝ) i (1 : ℝ)
  contMDiff_toFun := (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2
    (ContDiff.sum fun i _ ↦ (hf i).smul contDiff_const)

private lemma coordVecField4_proj (f : Fin 4 → E4 → ℝ) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (y : E4) (j : Fin 4) :
    EuclideanSpace.proj (𝕜 := ℝ) j
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) y (coordVecField4 f hf y)) = f j y := by
  rw [NormedSpace.fromTangentSpace_apply]
  change (∑ i : Fin 4, f i y • EuclideanSpace.single (𝕜 := ℝ) i (1 : ℝ)) j = f j y
  fin_cases j <;> simp [Fin.sum_univ_four]

private def coordOneForm4 (eta : Fin 4 → E4 → ℝ) (heta : ∀ i, ContDiff ℝ ∞ (eta i)) :
    SmoothForm I4 E4 ℝ 1 :=
  ∑ i : Fin 4, coordFunc4 (eta i) (heta i) • coordBasisOneForm i

private lemma coordOneForm4_apply_vec (eta : Fin 4 → E4 → ℝ) (heta : ∀ i, ContDiff ℝ ∞ (eta i))
    (y : E4) (v : TangentSpace I4 y) :
    (coordOneForm4 eta heta).1 y ![v] =
      ∑ i : Fin 4, eta i y * (NormedSpace.fromTangentSpace (𝕜 := ℝ) y v) i := by
  rw [show (coordOneForm4 eta heta).1 y ![v] =
      ∑ i : Fin 4, (coordFunc4 (eta i) (heta i) • coordBasisOneForm i).1 y ![v] by
    rw [← SmoothForm.degreeOneEquiv_apply_apply_vec, coordOneForm4, map_sum,
      Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [ContMDiffSection.coe_add, _root_.Pi.add_apply, add_apply,
      SmoothForm.degreeOneEquiv_apply_apply_vec]]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← SmoothForm.degreeOneEquiv_apply_apply_vec, SmoothForm.degreeOneEquiv_smul_contMDiffMap,
    ContMDiffSection.smul_apply, smul_apply, smul_eq_mul,
    SmoothForm.degreeOneEquiv_apply_apply_vec, coordBasisOneForm_apply, Matrix.cons_val_zero]; rfl

private lemma coordOneForm4_apply_single (eta : Fin 4 → E4 → ℝ) (heta : ∀ i, ContDiff ℝ ∞ (eta i))
    (y : E4) (j : Fin 4) : (coordOneForm4 eta heta).1 y ![eVec4 j y] = eta j y := by
  rw [coordOneForm4_apply_vec, fromTangentSpace_eVec4]; fin_cases j <;> simp [PiLp.single_apply]

private def secToCoord4 (U : GeneralizedTangentSection I4 E4) (y : E4) : Fin 4 ⊕ Fin 4 → ℝ
  | Sum.inl i => EuclideanSpace.proj (𝕜 := ℝ) i (NormedSpace.fromTangentSpace (𝕜 := ℝ) y (U.1 y))
  | Sum.inr i => U.2.1 y ![eVec4 i y]

private lemma contDiff_secToCoord4 (U : GeneralizedTangentSection I4 E4) (α : Fin 4 ⊕ Fin 4) :
    ContDiff ℝ ∞ (fun y ↦ secToCoord4 U y α) := by
  rcases α with i | i
  · rw [show (fun y : E4 ↦ secToCoord4 U y (Sum.inl i)) =
        fun y ↦ EuclideanSpace.proj (𝕜 := ℝ) i (U.1 y : E4) from
      funext fun y ↦ by simp [secToCoord4, NormedSpace.fromTangentSpace_apply]]
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
      ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).1 U.1.contMDiff)
  · let cField : Cₛ^∞⟮I4; E4, (TangentSpace I4 : E4 → Type _)⟯ :=
      ⟨fun _ ↦ EuclideanSpace.single (𝕜 := ℝ) i (1 : ℝ),
        (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const⟩
    rw [show (fun y ↦ secToCoord4 U y (Sum.inr i)) =
        ⇑(SmoothForm.evalVectorField U.2 cField) from
      funext fun y ↦ by
        rw [SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec]
        have hc : cField y = eVec4 i y := by
          apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).injective
          rw [fromTangentSpace_eVec4, NormedSpace.fromTangentSpace_apply]; rfl
        simp only [secToCoord4, hc]]
    exact contMDiff_iff_contDiff.mp (SmoothForm.evalVectorField U.2 cField).contMDiff

private def coordToSec4 (u : E4 → Fin 4 ⊕ Fin 4 → ℝ)
    (hu : ∀ α, ContDiff ℝ ∞ (fun y ↦ u y α)) : GeneralizedTangentSection I4 E4 :=
  (coordVecField4 (fun i y ↦ u y (Sum.inl i)) fun i ↦ hu (Sum.inl i),
    coordOneForm4 (fun i y ↦ u y (Sum.inr i)) fun i ↦ hu (Sum.inr i))

private lemma secToCoord4_coordToSec4 (u : E4 → Fin 4 ⊕ Fin 4 → ℝ)
    (hu : ∀ α, ContDiff ℝ ∞ (fun y ↦ u y α)) (y : E4) (α : Fin 4 ⊕ Fin 4) :
    secToCoord4 (coordToSec4 u hu) y α = u y α := by
  rcases α with i | i
  · exact coordVecField4_proj _ (fun j ↦ hu (Sum.inl j)) y i
  · exact coordOneForm4_apply_single _ (fun j ↦ hu (Sum.inr j)) y i

private lemma secToCoord4_injective : Function.Injective secToCoord4 := by
  intro U V h; ext1
  · ext y; apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).injective
    rw [NormedSpace.fromTangentSpace_apply, NormedSpace.fromTangentSpace_apply]; ext i
    simpa [secToCoord4, NormedSpace.fromTangentSpace_apply, EuclideanSpace.proj] using
      congrFun (congrFun h y) (Sum.inl i)
  · ext y v
    have hv0 : v 0 =
        ∑ j : Fin 4, (NormedSpace.fromTangentSpace (𝕜 := ℝ) y (v 0)) j • eVec4 j y := by
      apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).injective
      rw [map_sum]; simp_rw [map_smul, fromTangentSpace_eVec4]; ext k
      change (NormedSpace.fromTangentSpace (𝕜 := ℝ) y (v 0)) k =
        (∑ j : Fin 4, (NormedSpace.fromTangentSpace (𝕜 := ℝ) y (v 0)) j •
          EuclideanSpace.single (𝕜 := ℝ) j (1 : ℝ)) k
      fin_cases k <;> simp [Fin.sum_univ_four]
    rw [show v = ![v 0] from funext fun r ↦ by fin_cases r; rfl,
      ← SmoothForm.degreeOneEquiv_apply_apply_vec, ← SmoothForm.degreeOneEquiv_apply_apply_vec,
      hv0, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, map_smul, SmoothForm.degreeOneEquiv_apply_apply_vec,
      SmoothForm.degreeOneEquiv_apply_apply_vec]
    have hj := congrFun (congrFun h y) (Sum.inr j); simp only [secToCoord4] at hj; rw [hj]

private lemma secToCoord4_zero_fst (σ : SmoothForm I4 E4 ℝ 1) (y : E4) (k : Fin 4) :
    secToCoord4 ((0 : Cₛ^∞⟮I4; E4, (TangentSpace I4 : E4 → Type _)⟯), σ) y (Sum.inl k) = 0 := by
  simp only [secToCoord4]
  change EuclideanSpace.proj (𝕜 := ℝ) k
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) y (0 : TangentSpace I4 y)) = 0
  rw [map_zero]; rfl
private lemma secToCoord4_zero (y : E4) (α : Fin 4 ⊕ Fin 4) :
    secToCoord4 (0 : GeneralizedTangentSection I4 E4) y α = 0 := by
  rcases α with k | k
  · exact secToCoord4_zero_fst 0 y k
  · simp [secToCoord4]
private lemma secToCoord4_smul (f : C^∞⟮I4, E4; ℝ⟯) (U : GeneralizedTangentSection I4 E4)
    (y : E4) (α : Fin 4 ⊕ Fin 4) : secToCoord4 (f • U) y α = f y * secToCoord4 U y α := by
  rcases α with i | i
  · simp only [secToCoord4, Prod.smul_fst, ContMDiffSection.smul_apply, map_smul, smul_eq_mul]
  · simp only [secToCoord4, Prod.smul_snd]
    rw [← SmoothForm.degreeOneEquiv_apply_apply_vec, SmoothForm.degreeOneEquiv_smul_contMDiffMap,
      ContMDiffSection.smul_apply, smul_apply, smul_eq_mul,
      SmoothForm.degreeOneEquiv_apply_apply_vec]
private lemma secToCoord4_add (U V : GeneralizedTangentSection I4 E4) (y : E4)
    (α : Fin 4 ⊕ Fin 4) : secToCoord4 (U + V) y α = secToCoord4 U y α + secToCoord4 V y α := by
  rcases α with i | i
  · simp only [secToCoord4, Prod.fst_add, ContMDiffSection.coe_add, _root_.Pi.add_apply, map_add]
  · rfl
private lemma secToCoord4_smul_real (c : ℝ) (U : GeneralizedTangentSection I4 E4) (y : E4)
    (α : Fin 4 ⊕ Fin 4) : secToCoord4 (c • U) y α = c * secToCoord4 U y α := by
  rcases α with i | i
  · simp only [secToCoord4, Prod.smul_fst, ContMDiffSection.coe_smul, _root_.Pi.smul_apply,
      map_smul, smul_eq_mul]
  · change (c • U.2).1 y ![eVec4 i y] = c * U.2.1 y ![eVec4 i y]; simp [smul_eq_mul]
private lemma secToCoord4_neg (U : GeneralizedTangentSection I4 E4) (y : E4)
    (α : Fin 4 ⊕ Fin 4) : secToCoord4 (-U) y α = -secToCoord4 U y α := by
  rcases α with i | i
  · simp only [secToCoord4, Prod.fst_neg, ContMDiffSection.coe_neg, _root_.Pi.neg_apply, map_neg]
  · rfl

private def coordAnchorVec4 (Ginv Pi : E4 → Matrix (Fin 4) (Fin 4) ℝ)
    (u : E4 → Fin 4 ⊕ Fin 4 → ℝ) (y : E4) (m : Fin 4) : ℝ :=
  u y (Sum.inl m) + cotangentAnchorVec Ginv Pi y (fun k ↦ u y (Sum.inr k)) m
private lemma coordAnchorVec4_add (Ginv Pi : E4 → Matrix (Fin 4) (Fin 4) ℝ)
    (U V : GeneralizedTangentSection I4 E4) (y : E4) (m : Fin 4) :
    coordAnchorVec4 Ginv Pi (secToCoord4 (U + V)) y m =
      coordAnchorVec4 Ginv Pi (secToCoord4 U) y m +
        coordAnchorVec4 Ginv Pi (secToCoord4 V) y m := by
  simp [coordAnchorVec4, cotangentAnchorVec_apply, secToCoord4_add, _root_.add_mul,
    Finset.sum_add_distrib]; ring
private lemma coordAnchorVec4_smul (Ginv Pi : E4 → Matrix (Fin 4) (Fin 4) ℝ)
    (f : C^∞⟮I4, E4; ℝ⟯) (U : GeneralizedTangentSection I4 E4) (y : E4) (m : Fin 4) :
    coordAnchorVec4 Ginv Pi (secToCoord4 (f • U)) y m =
      f y * coordAnchorVec4 Ginv Pi (secToCoord4 U) y m := by
  simp only [coordAnchorVec4, cotangentAnchorVec_apply, secToCoord4_smul]
  simp_rw [mul_assoc, ← Finset.mul_sum]; ring
private lemma coordAnchorVec4_smul_real (Ginv Pi : E4 → Matrix (Fin 4) (Fin 4) ℝ) (c : ℝ)
    (U : GeneralizedTangentSection I4 E4) (y : E4) (m : Fin 4) :
    coordAnchorVec4 Ginv Pi (secToCoord4 (c • U)) y m =
      c * coordAnchorVec4 Ginv Pi (secToCoord4 U) y m := by
  simp only [coordAnchorVec4, cotangentAnchorVec_apply, secToCoord4_smul_real]
  simp_rw [mul_assoc, ← Finset.mul_sum]; ring
private lemma contDiff_coordAnchorVec4 (Ginv Pi : E4 → Matrix (Fin 4) (Fin 4) ℝ)
    (hG : ∀ a b, ContDiff ℝ ∞ (fun y ↦ Ginv y a b))
    (hPi : ∀ a b, ContDiff ℝ ∞ (fun y ↦ Pi y a b))
    (U : GeneralizedTangentSection I4 E4) (m : Fin 4) :
    ContDiff ℝ ∞ (fun y ↦ coordAnchorVec4 Ginv Pi (secToCoord4 U) y m) := by
  rw [show (fun y ↦ coordAnchorVec4 Ginv Pi (secToCoord4 U) y m) = fun y ↦
      secToCoord4 U y (Sum.inl m) + ∑ k : Fin 4, secToCoord4 U y (Sum.inr k) * (Ginv y + Pi y) k m
    from funext fun y ↦ by simp [coordAnchorVec4, cotangentAnchorVec_apply]]
  exact (contDiff_secToCoord4 U (Sum.inl m)).add <| ContDiff.sum fun k _ ↦
    (contDiff_secToCoord4 U (Sum.inr k)).mul
      (by simpa [Matrix.add_apply] using (hG k m).add (hPi k m))

private def deformedAnchor4 (Ginv Pi : E4 → Matrix (Fin 4) (Fin 4) ℝ)
    (hG : ∀ a b, ContDiff ℝ ∞ (fun y ↦ Ginv y a b))
    (hPi : ∀ a b, ContDiff ℝ ∞ (fun y ↦ Pi y a b)) :
    GeneralizedTangentSection I4 E4 →ₗ[C^∞⟮I4, E4; ℝ⟯]
      Cₛ^∞⟮I4; E4, (TangentSpace I4 : E4 → Type _)⟯ where
  toFun U := coordVecField4 (fun m y ↦ coordAnchorVec4 Ginv Pi (secToCoord4 U) y m)
    (contDiff_coordAnchorVec4 Ginv Pi hG hPi U)
  map_add' U V := by
    ext y; apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).injective
    simp only [ContMDiffSection.coe_add, _root_.Pi.add_apply, map_add,
      NormedSpace.fromTangentSpace_apply]
    change (∑ m : Fin 4, coordAnchorVec4 Ginv Pi (secToCoord4 (U + V)) y m •
        EuclideanSpace.single (𝕜 := ℝ) m (1 : ℝ)) =
      (∑ m : Fin 4, coordAnchorVec4 Ginv Pi (secToCoord4 U) y m •
        EuclideanSpace.single (𝕜 := ℝ) m (1 : ℝ)) +
      ∑ m : Fin 4, coordAnchorVec4 Ginv Pi (secToCoord4 V) y m •
        EuclideanSpace.single (𝕜 := ℝ) m (1 : ℝ)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [← add_smul, coordAnchorVec4_add]
  map_smul' f U := by
    ext y; apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).injective
    simp only [RingHom.id_apply, ContMDiffSection.smul_apply, map_smul,
      NormedSpace.fromTangentSpace_apply]
    change (∑ m : Fin 4, coordAnchorVec4 Ginv Pi (secToCoord4 (f • U)) y m •
        EuclideanSpace.single (𝕜 := ℝ) m (1 : ℝ)) =
      f y • ∑ m : Fin 4, coordAnchorVec4 Ginv Pi (secToCoord4 U) y m •
        EuclideanSpace.single (𝕜 := ℝ) m (1 : ℝ)
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [smul_smul, coordAnchorVec4_smul]

private lemma deformedAnchor4_surjective (Ginv Pi : E4 → Matrix (Fin 4) (Fin 4) ℝ)
    (hG : ∀ a b, ContDiff ℝ ∞ (fun y ↦ Ginv y a b))
    (hPi : ∀ a b, ContDiff ℝ ∞ (fun y ↦ Pi y a b)) :
    Function.Surjective (deformedAnchor4 Ginv Pi hG hPi) := fun Z ↦ by
  refine ⟨(Z, 0), ?_⟩; ext y; apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).injective
  rw [NormedSpace.fromTangentSpace_apply, NormedSpace.fromTangentSpace_apply]
  let zVec : E4 := NormedSpace.fromTangentSpace (𝕜 := ℝ) y (Z y)
  have hm (m : Fin 4) : coordAnchorVec4 Ginv Pi
      (secToCoord4 (Z, (0 : SmoothForm I4 E4 ℝ 1))) y m = zVec m := by
    simp [coordAnchorVec4, cotangentAnchorVec_apply, secToCoord4, zVec]
  change (∑ m : Fin 4, coordAnchorVec4 Ginv Pi (secToCoord4 (Z, (0 : SmoothForm I4 E4 ℝ 1)))
    y m • EuclideanSpace.single (𝕜 := ℝ) m (1 : ℝ)) = zVec
  simp_rw [hm]; ext j
  change (∑ m : Fin 4, zVec m • EuclideanSpace.single (𝕜 := ℝ) m (1 : ℝ)) j = zVec j
  fin_cases j <;> simp [Fin.sum_univ_four]

private lemma deformedAnchor4_proj (Ginv Pi : E4 → Matrix (Fin 4) (Fin 4) ℝ)
    (hG : ∀ a b, ContDiff ℝ ∞ (fun y ↦ Ginv y a b))
    (hPi : ∀ a b, ContDiff ℝ ∞ (fun y ↦ Pi y a b))
    (U : GeneralizedTangentSection I4 E4) (y : E4) (m : Fin 4) :
    EuclideanSpace.proj (𝕜 := ℝ) m
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) y (deformedAnchor4 Ginv Pi hG hPi U y)) =
      coordAnchorVec4 Ginv Pi (secToCoord4 U) y m :=
  coordVecField4_proj _ (contDiff_coordAnchorVec4 Ginv Pi hG hPi U) y m

private lemma anchorDeriv_deformedAnchor4 (Ginv Pi : E4 → Matrix (Fin 4) (Fin 4) ℝ)
    (hG : ∀ a b, ContDiff ℝ ∞ (fun y ↦ Ginv y a b))
    (hPi : ∀ a b, ContDiff ℝ ∞ (fun y ↦ Pi y a b))
    (U : GeneralizedTangentSection I4 E4) (f : C^∞⟮I4, E4; ℝ⟯) (y : E4) :
    anchorDeriv (deformedAnchor4 Ginv Pi hG hPi) U f y =
      ∑ m : Fin 4, coordAnchorVec4 Ginv Pi (secToCoord4 U) y m * coordDeriv m f y := by
  rw [anchorDeriv_apply_point, mvfderiv_eq_fderiv_apply]
  have hvec : NormedSpace.fromTangentSpace (𝕜 := ℝ) y (deformedAnchor4 Ginv Pi hG hPi U y) =
      ∑ m : Fin 4, coordAnchorVec4 Ginv Pi (secToCoord4 U) y m •
        EuclideanSpace.single (𝕜 := ℝ) m (1 : ℝ) := by
    rw [NormedSpace.fromTangentSpace_apply]; rfl
  rw [show fderiv ℝ f y (deformedAnchor4 Ginv Pi hG hPi U y) = fderiv ℝ f y
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) y (deformedAnchor4 Ginv Pi hG hPi U y)) by
    rw [NormedSpace.fromTangentSpace_apply], hvec, map_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [map_smul, smul_eq_mul, coordDeriv_def]

private def holonomicBracketFun4 (Ginv Pi : E4 → Matrix (Fin 4) (Fin 4) ℝ)
    (hG : ∀ a b, ContDiff ℝ ∞ (fun y ↦ Ginv y a b))
    (hPi : ∀ a b, ContDiff ℝ ∞ (fun y ↦ Pi y a b))
    (U V : GeneralizedTangentSection I4 E4) : GeneralizedTangentSection I4 E4 :=
  coordToSec4 (coordGenLieBracket (coordAnchorVec4 Ginv Pi) (secToCoord4 U) (secToCoord4 V))
    fun α ↦ by
      rw [show (fun y ↦ coordGenLieBracket (coordAnchorVec4 Ginv Pi)
          (secToCoord4 U) (secToCoord4 V) y α) = fun y ↦
          ∑ m : Fin 4, (coordAnchorVec4 Ginv Pi (secToCoord4 U) y m *
            coordDeriv m (fun z ↦ secToCoord4 V z α) y -
            coordAnchorVec4 Ginv Pi (secToCoord4 V) y m *
            coordDeriv m (fun z ↦ secToCoord4 U z α) y) from
        funext fun y ↦ coordGenLieBracket_def _ _ _ y α]
      exact ContDiff.sum fun m _ ↦
        ((contDiff_coordAnchorVec4 Ginv Pi hG hPi U m).mul
          (contDiff_coordDeriv4 (contDiff_secToCoord4 V α) m)).sub
          ((contDiff_coordAnchorVec4 Ginv Pi hG hPi V m).mul
          (contDiff_coordDeriv4 (contDiff_secToCoord4 U α) m))

private lemma holonomicBracketFun4_apply (Ginv Pi : E4 → Matrix (Fin 4) (Fin 4) ℝ)
    (hG : ∀ a b, ContDiff ℝ ∞ (fun y ↦ Ginv y a b))
    (hPi : ∀ a b, ContDiff ℝ ∞ (fun y ↦ Pi y a b))
    (U V : GeneralizedTangentSection I4 E4) (y : E4) (α : Fin 4 ⊕ Fin 4) :
    secToCoord4 (holonomicBracketFun4 Ginv Pi hG hPi U V) y α =
      coordGenLieBracket (coordAnchorVec4 Ginv Pi) (secToCoord4 U) (secToCoord4 V) y α :=
  secToCoord4_coordToSec4 _ _ y α

private lemma coordDeriv_secToCoord4_add (U₁ U₂ : GeneralizedTangentSection I4 E4) (y : E4)
    (α : Fin 4 ⊕ Fin 4) (m : Fin 4) :
    coordDeriv m (fun z ↦ secToCoord4 U₁ z α + secToCoord4 U₂ z α) y =
      coordDeriv m (fun z ↦ secToCoord4 U₁ z α) y +
        coordDeriv m (fun z ↦ secToCoord4 U₂ z α) y :=
  coordDeriv_add m ((contDiff_secToCoord4 U₁ α).differentiable (by simp) y)
    ((contDiff_secToCoord4 U₂ α).differentiable (by simp) y)

private lemma coordDeriv_secToCoord4_smul_real (c : ℝ) (U : GeneralizedTangentSection I4 E4)
    (y : E4) (α : Fin 4 ⊕ Fin 4) (m : Fin 4) :
    coordDeriv m (fun z ↦ c * secToCoord4 U z α) y =
      c * coordDeriv m (fun z ↦ secToCoord4 U z α) y := by
  simpa [smul_eq_mul] using
    coordDeriv_const_smul m c ((contDiff_secToCoord4 U α).differentiable (by simp) y)

private def holonomicGenLie4 (Ginv Pi : E4 → Matrix (Fin 4) (Fin 4) ℝ)
    (hG : ∀ a b, ContDiff ℝ ∞ (fun y ↦ Ginv y a b))
    (hPi : ∀ a b, ContDiff ℝ ∞ (fun y ↦ Pi y a b)) :
    GeneralizedLieBracket (deformedAnchor4 Ginv Pi hG hPi) where
  bracket :=
    { toFun U :=
        { toFun V := holonomicBracketFun4 Ginv Pi hG hPi U V
          map_add' V₁ V₂ := by
            apply secToCoord4_injective; funext y α
            rw [secToCoord4_add, holonomicBracketFun4_apply, holonomicBracketFun4_apply,
              holonomicBracketFun4_apply]
            simp only [coordGenLieBracket_def, secToCoord4_add, coordDeriv_secToCoord4_add,
              coordAnchorVec4_add, mul_add, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
          map_smul' c V := by
            apply secToCoord4_injective; funext y α
            rw [RingHom.id_apply, secToCoord4_smul_real, holonomicBracketFun4_apply,
              holonomicBracketFun4_apply]
            simp only [coordGenLieBracket_def, secToCoord4_smul_real,
              coordDeriv_secToCoord4_smul_real, coordAnchorVec4_smul_real, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring }
      map_add' U₁ U₂ := by
        apply LinearMap.ext; intro V; apply secToCoord4_injective; funext y α
        change secToCoord4 (holonomicBracketFun4 Ginv Pi hG hPi (U₁ + U₂) V) y α =
          secToCoord4 (holonomicBracketFun4 Ginv Pi hG hPi U₁ V +
            holonomicBracketFun4 Ginv Pi hG hPi U₂ V) y α
        rw [secToCoord4_add, holonomicBracketFun4_apply, holonomicBracketFun4_apply,
          holonomicBracketFun4_apply]
        simp only [coordGenLieBracket_def, secToCoord4_add, coordDeriv_secToCoord4_add,
          coordAnchorVec4_add, add_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      map_smul' c U := by
        apply LinearMap.ext; intro V; apply secToCoord4_injective; funext y α
        change secToCoord4 (holonomicBracketFun4 Ginv Pi hG hPi (c • U) V) y α =
          secToCoord4 (c • holonomicBracketFun4 Ginv Pi hG hPi U V) y α
        rw [secToCoord4_smul_real, holonomicBracketFun4_apply, holonomicBracketFun4_apply]
        simp only [coordGenLieBracket_def, secToCoord4_smul_real,
          coordDeriv_secToCoord4_smul_real, coordAnchorVec4_smul_real, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  skew U W := by
    apply secToCoord4_injective; funext y α
    change secToCoord4 (holonomicBracketFun4 Ginv Pi hG hPi U W) y α =
      secToCoord4 (-holonomicBracketFun4 Ginv Pi hG hPi W U) y α
    rw [secToCoord4_neg, holonomicBracketFun4_apply, holonomicBracketFun4_apply]
    exact coordGenLieBracket_skew _ _ _ y α
  leibniz_right U W f := by
    apply secToCoord4_injective; funext y α
    have hsm : secToCoord4 (f • W) = fun z β ↦ f z * secToCoord4 W z β :=
      funext fun z ↦ funext fun β ↦ secToCoord4_smul f W z β
    have hleib := coordGenLieBracket_smul_right (coordAnchorVec4 Ginv Pi) (secToCoord4 U)
      (secToCoord4 W) f y α ((contMDiff_iff_contDiff.mp f.contMDiff).differentiable (by simp) y)
      ((contDiff_secToCoord4 W α).differentiable (by simp) y) fun m ↦ by
        simp only [coordAnchorVec4, cotangentAnchorVec_apply, mul_assoc]
        rw [← Finset.mul_sum]; ring
    change secToCoord4 (holonomicBracketFun4 Ginv Pi hG hPi U (f • W)) y α =
      secToCoord4 (anchorDeriv (deformedAnchor4 Ginv Pi hG hPi) U f • W +
        f • holonomicBracketFun4 Ginv Pi hG hPi U W) y α
    rw [holonomicBracketFun4_apply, secToCoord4_add, secToCoord4_smul, secToCoord4_smul,
      holonomicBracketFun4_apply, anchorDeriv_deformedAnchor4, hsm]; exact hleib

private def holonomicCovDerivFun4 (Ginv Pi : E4 → Matrix (Fin 4) (Fin 4) ℝ)
    (hG : ∀ a b, ContDiff ℝ ∞ (fun y ↦ Ginv y a b))
    (hPi : ∀ a b, ContDiff ℝ ∞ (fun y ↦ Pi y a b))
    (W U : GeneralizedTangentSection I4 E4) : GeneralizedTangentSection I4 E4 :=
  coordToSec4 (fun y α ↦ ∑ m : Fin 4, coordAnchorVec4 Ginv Pi (secToCoord4 W) y m *
      coordDeriv m (fun z ↦ secToCoord4 U z α) y) fun α ↦ ContDiff.sum fun m _ ↦
    (contDiff_coordAnchorVec4 Ginv Pi hG hPi W m).mul
      (contDiff_coordDeriv4 (contDiff_secToCoord4 U α) m)

private lemma holonomicCovDerivFun4_apply (Ginv Pi : E4 → Matrix (Fin 4) (Fin 4) ℝ)
    (hG : ∀ a b, ContDiff ℝ ∞ (fun y ↦ Ginv y a b))
    (hPi : ∀ a b, ContDiff ℝ ∞ (fun y ↦ Pi y a b))
    (W U : GeneralizedTangentSection I4 E4) (y : E4) (α : Fin 4 ⊕ Fin 4) :
    secToCoord4 (holonomicCovDerivFun4 Ginv Pi hG hPi W U) y α =
      ∑ m : Fin 4, coordAnchorVec4 Ginv Pi (secToCoord4 W) y m *
        coordDeriv m (fun z ↦ secToCoord4 U z α) y :=
  secToCoord4_coordToSec4 _ _ y α

private def holonomicAnchoredConn4 (Ginv Pi : E4 → Matrix (Fin 4) (Fin 4) ℝ)
    (hG : ∀ a b, ContDiff ℝ ∞ (fun y ↦ Ginv y a b))
    (hPi : ∀ a b, ContDiff ℝ ∞ (fun y ↦ Pi y a b)) :
    AnchoredConnection (deformedAnchor4 Ginv Pi hG hPi) where
  covDeriv :=
    { toFun W :=
        { toFun U := holonomicCovDerivFun4 Ginv Pi hG hPi W U
          map_add' U₁ U₂ := by
            apply secToCoord4_injective; funext y α
            rw [secToCoord4_add, holonomicCovDerivFun4_apply, holonomicCovDerivFun4_apply,
              holonomicCovDerivFun4_apply]
            simp only [secToCoord4_add, coordDeriv_secToCoord4_add, mul_add,
              Finset.sum_add_distrib]
          map_smul' c U := by
            apply secToCoord4_injective; funext y α
            rw [RingHom.id_apply, secToCoord4_smul_real, holonomicCovDerivFun4_apply,
              holonomicCovDerivFun4_apply]
            simp only [secToCoord4_smul_real, coordDeriv_secToCoord4_smul_real, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring }
      map_add' W₁ W₂ := by
        apply LinearMap.ext; intro U; apply secToCoord4_injective; funext y α
        change secToCoord4 (holonomicCovDerivFun4 Ginv Pi hG hPi (W₁ + W₂) U) y α =
          secToCoord4 (holonomicCovDerivFun4 Ginv Pi hG hPi W₁ U +
            holonomicCovDerivFun4 Ginv Pi hG hPi W₂ U) y α
        rw [secToCoord4_add, holonomicCovDerivFun4_apply, holonomicCovDerivFun4_apply,
          holonomicCovDerivFun4_apply]
        simp only [coordAnchorVec4_add, add_mul, Finset.sum_add_distrib]
      map_smul' f W := by
        apply LinearMap.ext; intro U; apply secToCoord4_injective; funext y α
        change secToCoord4 (holonomicCovDerivFun4 Ginv Pi hG hPi (f • W) U) y α =
          secToCoord4 (f • holonomicCovDerivFun4 Ginv Pi hG hPi W U) y α
        rw [secToCoord4_smul, holonomicCovDerivFun4_apply, holonomicCovDerivFun4_apply]
        simp only [coordAnchorVec4_smul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  leibniz W U f := by
    apply secToCoord4_injective; funext y α
    have hd (m) : coordDeriv m (fun z ↦ f z * secToCoord4 U z α) y =
        coordDeriv m f y * secToCoord4 U y α + f y * coordDeriv m (fun z ↦ secToCoord4 U z α) y :=
      coordDeriv_mul m ((contMDiff_iff_contDiff.mp f.contMDiff).differentiable (by simp) y)
        ((contDiff_secToCoord4 U α).differentiable (by simp) y)
    change secToCoord4 (holonomicCovDerivFun4 Ginv Pi hG hPi W (f • U)) y α =
      secToCoord4 (anchorDeriv (deformedAnchor4 Ginv Pi hG hPi) W f • U +
        f • holonomicCovDerivFun4 Ginv Pi hG hPi W U) y α
    rw [holonomicCovDerivFun4_apply, secToCoord4_add, secToCoord4_smul, secToCoord4_smul,
      holonomicCovDerivFun4_apply, anchorDeriv_deformedAnchor4]
    simp only [secToCoord4_smul, hd, mul_add, Finset.sum_add_distrib, Finset.sum_mul,
      Finset.mul_sum]
    refine congrArg₂ (· + ·) ?_ ?_ <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring

private def blockRot4 (a b c d : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![a, b, 0, 0], ![-b, a, 0, 0], ![0, 0, c, d], ![0, 0, -d, c]]
private lemma blockRot4_one : (1 : Matrix (Fin 4) (Fin 4) ℝ) = blockRot4 1 0 1 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blockRot4]
private lemma blockRot4_add (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ) :
    blockRot4 a₁ b₁ c₁ d₁ + blockRot4 a₂ b₂ c₂ d₂ =
      blockRot4 (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) (d₁ + d₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blockRot4] <;> ring
private lemma blockRot4_sub (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ) :
    blockRot4 a₁ b₁ c₁ d₁ - blockRot4 a₂ b₂ c₂ d₂ =
      blockRot4 (a₁ - a₂) (b₁ - b₂) (c₁ - c₂) (d₁ - d₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blockRot4] <;> ring
private lemma blockRot4_neg (a b c d : ℝ) :
    -blockRot4 a b c d = blockRot4 (-a) (-b) (-c) (-d) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blockRot4]
private lemma blockRot4_smul (r a b c d : ℝ) :
    r • blockRot4 a b c d = blockRot4 (r * a) (r * b) (r * c) (r * d) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blockRot4]
private lemma blockRot4_mul (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ) :
    blockRot4 a₁ b₁ c₁ d₁ * blockRot4 a₂ b₂ c₂ d₂ = blockRot4 (a₁ * a₂ - b₁ * b₂)
      (a₁ * b₂ + b₁ * a₂) (c₁ * c₂ - d₁ * d₂) (c₁ * d₂ + d₁ * c₂) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [blockRot4, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
private def blockSkew4 (a b : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := blockRot4 0 a 0 b
private lemma blockSkew4_skew (a b : ℝ) : (blockSkew4 a b)ᵀ = -blockSkew4 a b := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blockSkew4, blockRot4]
private lemma blockSkew4_isUnit_det {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsUnit (blockSkew4 a b).det := by
  let invM : Matrix (Fin 4) (Fin 4) ℝ := blockRot4 0 (-a⁻¹) 0 (-b⁻¹)
  have hmul : blockSkew4 a b * invM = 1 := by
    rw [blockSkew4, blockRot4_mul, blockRot4_one]; congr 1 <;> simp [ha, hb]
  exact isUnit_iff_exists_inv.mpr ⟨invM.det, by rw [← Matrix.det_mul, hmul, Matrix.det_one]⟩
private lemma blockSkew4_contDiff {f g : E4 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i j : Fin 4) : ContDiff ℝ ∞ (fun y ↦ blockSkew4 (f y) (g y) i j) := by
  fin_cases i <;> fin_cases j <;> dsimp [blockSkew4, blockRot4] <;>
    first | exact contDiff_const | exact hf | exact hf.neg | exact hg | exact hg.neg
private lemma coordDeriv_blockSkew4 {f g : E4 → ℝ} {x : E4} (i j m : Fin 4) :
    coordDeriv m (fun y ↦ blockSkew4 (f y) (g y) i j) x =
      blockSkew4 (coordDeriv m f x) (coordDeriv m g x) i j := by
  fin_cases i <;> fin_cases j <;> simp [blockSkew4, blockRot4, coordDeriv_neg, coordDeriv_const]

/-! ### 2. Erratum 1: Missing Leibniz term in the six-term deformed Dorfman pairing -/

private def flatMap4Const (M : Matrix (Fin 4) (Fin 4) ℝ) :
    Cₛ^∞⟮I4; E4, (TangentSpace I4 : E4 → Type _)⟯ →ₗ[C^∞⟮I4, E4; ℝ⟯] SmoothForm I4 E4 ℝ 1 where
  toFun X := coordOneForm4
    (fun i y ↦ ∑ j : Fin 4, M i j *
      EuclideanSpace.proj (𝕜 := ℝ) j (NormedSpace.fromTangentSpace (𝕜 := ℝ) y (X y)))
    fun i ↦ ContDiff.sum fun j _ ↦ contDiff_const.mul <| by
      rw [show (fun y : E4 ↦ EuclideanSpace.proj (𝕜 := ℝ) j
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) y (X y))) =
          fun y ↦ EuclideanSpace.proj (𝕜 := ℝ) j (X y : E4) from
        funext fun y ↦ by simp [NormedSpace.fromTangentSpace_apply]]
      exact (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp
        ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).1 X.contMDiff)
  map_add' X Y := by
    ext y v; rw [show v = ![v 0] from funext fun r ↦ by fin_cases r; rfl]
    change (coordOneForm4 _ _).1 y ![v 0] =
      (coordOneForm4 _ _).1 y ![v 0] + (coordOneForm4 _ _).1 y ![v 0]
    simp only [coordOneForm4_apply_vec, ContMDiffSection.coe_add, _root_.Pi.add_apply, map_add,
      mul_add, Finset.sum_add_distrib, add_mul]
  map_smul' f X := by
    ext y v; rw [show v = ![v 0] from funext fun r ↦ by fin_cases r; rfl, RingHom.id_apply]
    conv_rhs =>
      rw [← SmoothForm.degreeOneEquiv_apply_apply_vec,
        SmoothForm.degreeOneEquiv_smul_contMDiffMap, ContMDiffSection.smul_apply, smul_apply,
        smul_eq_mul, SmoothForm.degreeOneEquiv_apply_apply_vec]
    rw [coordOneForm4_apply_vec, coordOneForm4_apply_vec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [ContMDiffSection.smul_apply, map_smul, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Counterexample on `EuclideanSpace ℝ (Fin 4)` demonstrating that the printed sixth term
`∑ i, ρ(V)^i * (ρ(W) · (σ - (g - B) X)_i)` differs strictly from the true sixth term
`ρ(W) · ⟨σ - (g - B) X, ρ(V)⟩` when `ρ(V)` is non-constant along `ρ(W)`, with invertible `B`. -/
theorem erratum_eq3_3_counterexample :
    ∃ (g B : EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℝ)
      (β : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 4)); EuclideanSpace ℝ (Fin 4),
          (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) :
            EuclideanSpace ℝ (Fin 4) → Type _)⟯ →ₗ[C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 4)),
          EuclideanSpace ℝ (Fin 4); ℝ⟯]
        SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)) ℝ 1)
      (ρ : GeneralizedTangentSection 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
          (EuclideanSpace ℝ (Fin 4)) →ₗ[C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 4)),
          EuclideanSpace ℝ (Fin 4); ℝ⟯]
        Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 4)); EuclideanSpace ℝ (Fin 4),
          (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) :
            EuclideanSpace ℝ (Fin 4) → Type _)⟯)
      (U V W : GeneralizedTangentSection 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (EuclideanSpace ℝ (Fin 4))),
      (∀ y, (g y).PosDef ∧ (B y)ᵀ = -B y ∧ IsUnit (B y).det) ∧
      (∀ X y (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y),
        (β X).1 y ![v] =
          ∑ i : Fin 4, ∑ j : Fin 4, (g y - B y) i j *
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) y (X y)) j *
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) y v) i) ∧
      (∀ S y (m : Fin 4),
        EuclideanSpace.proj (𝕜 := ℝ) m
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) y (ρ S y)) =
          EuclideanSpace.proj (𝕜 := ℝ) m
              (NormedSpace.fromTangentSpace (𝕜 := ℝ) y (S.1 y)) +
            ∑ k : Fin 4, (g y + B y)⁻¹ k m *
              S.2.1 y ![((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm
                (EuclideanSpace.single (𝕜 := ℝ) k (1 : ℝ)))]) ∧
      (let σtilde : SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
          (EuclideanSpace ℝ (Fin 4)) ℝ 1 := U.2 - β U.1
       let eVec (i : Fin 4) (y : EuclideanSpace ℝ (Fin 4)) :
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y :=
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm
          (EuclideanSpace.single (𝕜 := ℝ) i (1 : ℝ))
       let ρV_coord (y : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) : ℝ :=
        EuclideanSpace.proj (𝕜 := ℝ) i
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) y (ρ V y))
       let ρW_coord (y : EuclideanSpace ℝ (Fin 4)) (m : Fin 4) : ℝ :=
        EuclideanSpace.proj (𝕜 := ℝ) m
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) y (ρ W y))
       let σtilde_coord (y : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) : ℝ :=
        σtilde.1 y ![eVec i y]
       let trueSixth : ℝ :=
        vectorFieldDerivation (ρ W) (SmoothForm.evalVectorField σtilde (ρ V)) 0
       let printedSixth : ℝ :=
        ∑ i : Fin 4, ρV_coord 0 i *
          ∑ m : Fin 4, ρW_coord 0 m * coordDeriv m (fun y ↦ σtilde_coord y i) 0
       trueSixth = 1 ∧ printedSixth = 0 ∧ trueSixth ≠ printedSixth) := by
  let Ginv1 : Matrix (Fin 4) (Fin 4) ℝ := blockRot4 (2⁻¹) 0 (2⁻¹) 0
  let Pi1 : Matrix (Fin 4) (Fin 4) ℝ := blockSkew4 (-(2⁻¹)) (-(2⁻¹))
  let β := flatMap4Const (1 - blockSkew4 1 1)
  let ρ := deformedAnchor4 (fun _ ↦ Ginv1) (fun _ ↦ Pi1)
    (fun _ _ ↦ contDiff_const) (fun _ _ ↦ contDiff_const)
  let hV_cd : ∀ i : Fin 4, ContDiff ℝ ∞ (fun y : E4 ↦ if i = 0 then y 1 else 0) := fun i ↦ by
    by_cases hi : i = 0 <;> simp [hi, contDiff_coord4 1, contDiff_const]
  let U : GeneralizedTangentSection I4 E4 := (0, coordBasisOneForm 0)
  let V : GeneralizedTangentSection I4 E4 :=
    (coordVecField4 (fun i y ↦ if i = 0 then y 1 else 0) hV_cd, 0)
  let W : GeneralizedTangentSection I4 E4 :=
    (coordVecField4 (fun i _ ↦ if i = 1 then (1 : ℝ) else 0) (fun _ ↦ contDiff_const), 0)
  refine ⟨fun _ ↦ 1, fun _ ↦ blockSkew4 1 1, β, ρ, U, V, W,
    fun _ ↦ ⟨Matrix.PosDef.one, blockSkew4_skew 1 1,
      blockSkew4_isUnit_det one_ne_zero one_ne_zero⟩, ?_, ?_, ?_⟩
  · intro X y v; change (flatMap4Const (1 - blockSkew4 1 1) X).1 y ![v] = _
    rw [flatMap4Const, LinearMap.coe_mk, AddHom.coe_mk, coordOneForm4_apply_vec]
    simp_rw [Finset.sum_mul]; rfl
  · have hinv1 : (1 + blockSkew4 1 1)⁻¹ = Ginv1 + Pi1 := by
      apply Matrix.inv_eq_right_inv; dsimp only [Ginv1, Pi1]
      rw [blockRot4_one, blockSkew4, blockSkew4, blockRot4_add, blockRot4_add, blockRot4_mul]
      congr 1 <;> norm_num
    intro S y m; rw [deformedAnchor4_proj, hinv1]
    simp only [coordAnchorVec4, cotangentAnchorVec_apply, secToCoord4]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun k _ ↦ mul_comm _ _)
  · dsimp only
    have hσtilde : U.2 - β U.1 = coordBasisOneForm 0 := by
      change coordBasisOneForm 0 - β 0 = coordBasisOneForm 0; rw [map_zero, sub_zero]
    have hV0 (y : E4) : secToCoord4 V y (Sum.inl 0) = y 1 :=
      coordVecField4_proj (fun i y ↦ if i = 0 then y 1 else 0) hV_cd y 0
    have heval : SmoothForm.evalVectorField (U.2 - β U.1) (ρ V) =
        coordFunc4 (fun y ↦ y 1) (contDiff_coord4 1) := by
      ext y; rw [hσtilde, SmoothForm.evalVectorField_apply,
        SmoothForm.degreeOneEquiv_apply_apply_vec, coordBasisOneForm_apply, Matrix.cons_val_zero,
        deformedAnchor4_proj]
      have hV0' : ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y) (V.1 y)).ofLp 0 = y 1 := by
        simpa [secToCoord4, NormedSpace.fromTangentSpace_apply] using hV0 y
      simp [coordAnchorVec4, cotangentAnchorVec_apply, secToCoord4, V, coordFunc4, hV0']
    have htrue : vectorFieldDerivation (ρ W)
        (SmoothForm.evalVectorField (U.2 - β U.1) (ρ V)) 0 = 1 := by
      rw [heval, ← anchorDeriv_apply ρ W _, anchorDeriv_deformedAnchor4]
      have hWm (m : Fin 4) : secToCoord4 W 0 (Sum.inl m) = if m = 1 then 1 else 0 :=
        coordVecField4_proj (fun i _ ↦ if i = 1 then (1 : ℝ) else 0) (fun _ ↦ contDiff_const) 0 m
      have hW_anchor (m : Fin 4) : coordAnchorVec4 (fun _ ↦ Ginv1) (fun _ ↦ Pi1)
          (secToCoord4 W) 0 m = if m = 1 then 1 else 0 := by
        have hWm' : ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : E4)) (W.1 0)).ofLp m =
            if m = 1 then 1 else 0 := by
          simpa [secToCoord4, NormedSpace.fromTangentSpace_apply] using hWm m
        simp [coordAnchorVec4, cotangentAnchorVec_apply, secToCoord4, W, hWm']
      have hderiv (m : Fin 4) :
          coordDeriv m (⇑(coordFunc4 (fun y ↦ y 1) (contDiff_coord4 1))) 0 =
            if m = 1 then 1 else 0 := coordDeriv_coord m 1 0
      simp [hW_anchor, hderiv]
    have hprinted :
        (∑ i : Fin 4, EuclideanSpace.proj (𝕜 := ℝ) i (NormedSpace.fromTangentSpace (𝕜 := ℝ) 0
            (ρ V 0)) *
          ∑ m : Fin 4, EuclideanSpace.proj (𝕜 := ℝ) m (NormedSpace.fromTangentSpace (𝕜 := ℝ) 0
            (ρ W 0)) *
            coordDeriv m (fun y ↦ (U.2 - β U.1).1 y
              ![(NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm
                (EuclideanSpace.single (𝕜 := ℝ) i (1 : ℝ))]) 0) = 0 := by
      have hc (i m : Fin 4) :
          coordDeriv m (fun y : E4 ↦ (U.2 - β U.1).1 y ![eVec4 i y]) 0 = 0 := by
        have hconst : (fun y : E4 ↦ (U.2 - β U.1).1 y ![eVec4 i y]) =
            fun _ ↦ if (0 : Fin 4) = i then (1 : ℝ) else 0 := funext fun y ↦ by
          rw [hσtilde, coordBasisOneForm_apply, Matrix.cons_val_zero, fromTangentSpace_eVec4]
          change (EuclideanSpace.single (𝕜 := ℝ) i (1 : ℝ)) 0 = _; simp [PiLp.single_apply]
        rw [hconst, coordDeriv_const]
      simp_rw [show ∀ i m : Fin 4, coordDeriv m (fun y : E4 ↦ (U.2 - β U.1).1 y
          ![(NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm
            (EuclideanSpace.single (𝕜 := ℝ) i (1 : ℝ))]) 0 = 0 from hc]; simp
    exact ⟨htrue, hprinted, by linarith⟩

/-! ### 3. Erratum 2: Non-vanishing `d_ρ²`, non-tensorial `Riem`, and asymmetric `Ric_G` -/

private def ginv2 (y : E4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1 + (y 0 + 1) ^ 2, 1, 1, 1]
private def pi2 (y : E4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, 0, 0, 1], ![0, 0, 1 + (y 0 + 1) ^ 2, 0],
    ![0, -(1 + (y 0 + 1) ^ 2), 0, 0], ![-1, 0, 0, 0]]
private lemma ginv2_posDef (y : E4) : (ginv2 y).PosDef := by
  rw [ginv2, Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> dsimp <;> positivity
private lemma ginv2_isSymm (y : E4) : (ginv2 y).IsSymm := Matrix.isSymm_diagonal _
private lemma ginv2_det (y : E4) : (ginv2 y).det = 1 + (y 0 + 1) ^ 2 := by
  rw [ginv2, Matrix.det_diagonal, Fin.prod_univ_four]; simp
private lemma pi2_skew (y : E4) : (pi2 y)ᵀ = -pi2 y := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pi2]
private lemma pi2_isUnit_det (y : E4) : IsUnit (pi2 y).det := by
  let a : ℝ := 1 + (y 0 + 1) ^ 2
  let invM : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![0, 0, 0, -1], ![0, 0, -a⁻¹, 0], ![0, a⁻¹, 0, 0], ![1, 0, 0, 0]]
  have ha : a ≠ 0 := by positivity
  have hmul : pi2 y * invM = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pi2, invM, Matrix.mul_apply, Fin.sum_univ_four, a] <;> field_simp; ring
  exact isUnit_iff_exists_inv.mpr ⟨invM.det, by rw [← Matrix.det_mul, hmul, Matrix.det_one]⟩
private lemma contDiff_one_add_sq0 : ContDiff ℝ ∞ (fun y : E4 ↦ 1 + (y 0 + 1) ^ 2) :=
  contDiff_const.add (((contDiff_coord4 0).add contDiff_const).pow 2)
private lemma ginv2_contDiff (a b : Fin 4) : ContDiff ℝ ∞ (fun y ↦ ginv2 y a b) := by
  fin_cases a <;> fin_cases b <;> dsimp [ginv2] <;>
    first | exact contDiff_const | exact contDiff_one_add_sq0
private lemma pi2_contDiff (a b : Fin 4) : ContDiff ℝ ∞ (fun y ↦ pi2 y a b) := by
  fin_cases a <;> fin_cases b <;> dsimp [pi2] <;>
    first | exact contDiff_const | exact contDiff_one_add_sq0 | exact contDiff_one_add_sq0.neg

private lemma coordDeriv_one_add_sq0_zero (m : Fin 4) :
    coordDeriv m (fun y : E4 ↦ 1 + (y 0 + 1) ^ 2) 0 = if m = 0 then 2 else 0 := by
  have h1 : coordDeriv m (fun y : E4 ↦ 2 * y 0) 0 = if m = 0 then 2 else 0 := by
    simpa [smul_eq_mul, coordDeriv_coord] using coordDeriv_const_smul m (2 : ℝ) (diffAt_coord4 0 0)
  have h01 : coordDeriv m (fun y : E4 ↦ (2 : ℝ) + 2 * y 0) 0 = if m = 0 then 2 else 0 := by
    rw [coordDeriv_add m (f := fun _ ↦ (2 : ℝ)) (g := fun y ↦ 2 * y 0)
      (differentiableAt_const _) ((differentiableAt_const _).mul (diffAt_coord4 0 0)),
      coordDeriv_const, zero_add, h1]
  rw [show (fun y : E4 ↦ 1 + (y 0 + 1) ^ 2) = fun y ↦ (2 : ℝ) + 2 * y 0 + y 0 * y 0 from
      funext fun y ↦ by ring,
    coordDeriv_add m (f := fun y ↦ (2 : ℝ) + 2 * y 0) (g := fun y ↦ y 0 * y 0)
      ((differentiableAt_const _).add ((differentiableAt_const _).mul (diffAt_coord4 0 0)))
      ((diffAt_coord4 0 0).fun_mul (diffAt_coord4 0 0)),
    h01, coordDeriv_mul m (diffAt_coord4 0 0) (diffAt_coord4 0 0)]; simp

private lemma secToCoord4_zero_coordBasis (i : Fin 4) (y : E4) (α : Fin 4 ⊕ Fin 4) :
    secToCoord4 ((0 : Cₛ^∞⟮I4; E4, (TangentSpace I4 : E4 → Type _)⟯), coordBasisOneForm i) y α =
      if α = Sum.inr i then 1 else 0 := by
  rcases α with k | k
  · simpa using secToCoord4_zero_fst (coordBasisOneForm i) y k
  · simp only [secToCoord4, coordBasisOneForm_apply, Matrix.cons_val_zero, fromTangentSpace_eVec4]
    change (EuclideanSpace.single (𝕜 := ℝ) k (1 : ℝ)) i = _; simp [PiLp.single_apply, eq_comm]

private lemma dRho_witness2_val :
    let ρ := deformedAnchor4 ginv2 pi2 ginv2_contDiff pi2_contDiff
    let genLie := holonomicGenLie4 ginv2 pi2 ginv2_contDiff pi2_contDiff
    let f := coordFunc4 (fun y ↦ y 2) (contDiff_coord4 2)
    let U : GeneralizedTangentSection I4 E4 := (0, coordBasisOneForm 0)
    let V : GeneralizedTangentSection I4 E4 := (0, coordBasisOneForm 1)
    genLie.bracket U V = 0 ∧ dRho1 ρ genLie (dRho0 ρ f) U V 0 = 4 := by
  intro ρ genLie f U V
  have hbr : genLie.bracket U V = 0 := by
    apply secToCoord4_injective; funext y α
    change secToCoord4 (holonomicBracketFun4 ginv2 pi2 ginv2_contDiff pi2_contDiff U V) y α = _
    rw [secToCoord4_zero y α, holonomicBracketFun4_apply, coordGenLieBracket_def]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [show (fun z ↦ secToCoord4 U z α) = fun _ ↦ if α = Sum.inr 0 then 1 else 0 from
        funext fun z ↦ secToCoord4_zero_coordBasis 0 z α,
      show (fun z ↦ secToCoord4 V z α) = fun _ ↦ if α = Sum.inr 1 then 1 else 0 from
        funext fun z ↦ secToCoord4_zero_coordBasis 1 z α,
      coordDeriv_const, coordDeriv_const, mul_zero, mul_zero, sub_self]
  have hUf : anchorDeriv ρ U f = 0 := by
    ext y; rw [anchorDeriv_deformedAnchor4]
    have hd (m : Fin 4) : coordDeriv m (⇑f) y = if m = 2 then 1 else 0 := coordDeriv_coord m 2 y
    simp [hd, coordAnchorVec4, cotangentAnchorVec_apply, U, secToCoord4_zero_coordBasis,
      ginv2, pi2]
  have hVf : ⇑(anchorDeriv ρ V f) = fun y ↦ 1 + (y 0 + 1) ^ 2 := funext fun y ↦ by
    rw [anchorDeriv_deformedAnchor4]
    have hd (m : Fin 4) : coordDeriv m (⇑f) y = if m = 2 then 1 else 0 := coordDeriv_coord m 2 y
    simp [hd, coordAnchorVec4, cotangentAnchorVec_apply, V, secToCoord4_zero_coordBasis,
      ginv2, pi2]
  have hUV : anchorDeriv ρ U (anchorDeriv ρ V f) 0 = 4 := by
    rw [anchorDeriv_deformedAnchor4, hVf]
    simp only [coordDeriv_one_add_sq0_zero, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    have hU0 : coordAnchorVec4 ginv2 pi2 (secToCoord4 U) 0 0 = 2 := by
      simp only [coordAnchorVec4, cotangentAnchorVec_apply, U, secToCoord4_zero_coordBasis,
        Matrix.add_apply, ginv2, pi2, Fin.sum_univ_four]; norm_num
    rw [hU0]; norm_num
  refine ⟨hbr, ?_⟩; rw [dRho1_dRho0_apply]
  change anchorDeriv ρ U (anchorDeriv ρ V f) 0 - anchorDeriv ρ V (anchorDeriv ρ U f) 0 -
      anchorDeriv ρ (genLie.bracket U V) f 0 = 4
  have hdz : (0 : Derivation ℝ C^∞⟮I4, E4; ℝ⟯ C^∞⟮I4, E4; ℝ⟯) f = 0 := zero_apply f
  rw [hUV, hUf, hbr, map_zero (anchorDeriv ρ V), map_zero (anchorDeriv ρ), hdz]
  simp [ContMDiffMap.coe_zero]

/-- Counterexample on `EuclideanSpace ℝ (Fin 4)` demonstrating that when a `GeneralizedLieBracket`
with surjective anchor fails `ρ(⟦U, V⟧) = [ρ(U), ρ(V)]`, the anchor cochain operator `d_ρ` does
not square to zero on smooth functions. -/
theorem erratum_def4_2_dRho_sq_nonzero :
    ∃ (Ginv Pi : EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℝ)
      (ρ : GeneralizedTangentSection 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
          (EuclideanSpace ℝ (Fin 4)) →ₗ[C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 4)),
          EuclideanSpace ℝ (Fin 4); ℝ⟯]
        Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 4)); EuclideanSpace ℝ (Fin 4),
          (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) :
            EuclideanSpace ℝ (Fin 4) → Type _)⟯)
      (genLie : GeneralizedLieBracket ρ)
      (f : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 4)), EuclideanSpace ℝ (Fin 4); ℝ⟯)
      (U V : GeneralizedTangentSection 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (EuclideanSpace ℝ (Fin 4))),
      (∀ y, (Ginv y).PosDef ∧ (Pi y)ᵀ = -Pi y ∧ IsUnit (Pi y).det) ∧
      Function.Surjective ρ ∧
      (∀ S y (m : Fin 4),
        EuclideanSpace.proj (𝕜 := ℝ) m
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) y (ρ S y)) =
          EuclideanSpace.proj (𝕜 := ℝ) m
              (NormedSpace.fromTangentSpace (𝕜 := ℝ) y (S.1 y)) +
            ∑ k : Fin 4, (Ginv y + Pi y) k m *
              S.2.1 y ![((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm
                (EuclideanSpace.single (𝕜 := ℝ) k (1 : ℝ)))]) ∧
      genLie.bracket U V = 0 ∧
      dRho1 ρ genLie (dRho0 ρ f) U V 0 = 4 ∧
      dRho1 ρ genLie (dRho0 ρ f) U V ≠ 0 := by
  let ρ := deformedAnchor4 ginv2 pi2 ginv2_contDiff pi2_contDiff
  let genLie := holonomicGenLie4 ginv2 pi2 ginv2_contDiff pi2_contDiff
  let f := coordFunc4 (fun y ↦ y 2) (contDiff_coord4 2)
  let U : GeneralizedTangentSection I4 E4 := (0, coordBasisOneForm 0)
  let V : GeneralizedTangentSection I4 E4 := (0, coordBasisOneForm 1)
  refine ⟨ginv2, pi2, ρ, genLie, f, U, V,
    fun y ↦ ⟨ginv2_posDef y, pi2_skew y, pi2_isUnit_det y⟩,
    deformedAnchor4_surjective ginv2 pi2 ginv2_contDiff pi2_contDiff, fun S y m ↦ by
      rw [deformedAnchor4_proj]; simp only [coordAnchorVec4, cotangentAnchorVec_apply, secToCoord4]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun k _ ↦ mul_comm _ _),
    dRho_witness2_val.1, dRho_witness2_val.2, fun h ↦ by
      have h0 := congrArg (· (0 : E4)) h; rw [dRho_witness2_val.2] at h0; norm_num at h0⟩

/-- Counterexample on `EuclideanSpace ℝ (Fin 4)` demonstrating that when
`ρ(⟦U, V⟧) ≠ [ρ(U), ρ(V)]`, `generalizedRiemann conn genLie U V W` fails `C^∞`-linearity in its
third argument `W`. -/
theorem erratum_eq4_27_riem_not_linear_in_third_arg :
    ∃ (Ginv Pi : EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℝ)
      (ρ : GeneralizedTangentSection 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
          (EuclideanSpace ℝ (Fin 4)) →ₗ[C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 4)),
          EuclideanSpace ℝ (Fin 4); ℝ⟯]
        Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 4)); EuclideanSpace ℝ (Fin 4),
          (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) :
            EuclideanSpace ℝ (Fin 4) → Type _)⟯)
      (genLie : GeneralizedLieBracket ρ) (conn : AnchoredConnection ρ)
      (f : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 4)), EuclideanSpace ℝ (Fin 4); ℝ⟯)
      (U V W : GeneralizedTangentSection 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (EuclideanSpace ℝ (Fin 4))),
      (∀ y, (Ginv y).PosDef ∧ (Pi y)ᵀ = -Pi y ∧ IsUnit (Pi y).det) ∧
      Function.Surjective ρ ∧
      generalizedRiemann conn genLie U V (f • W) ≠
        f • generalizedRiemann conn genLie U V W := by
  let ρ := deformedAnchor4 ginv2 pi2 ginv2_contDiff pi2_contDiff
  let genLie := holonomicGenLie4 ginv2 pi2 ginv2_contDiff pi2_contDiff
  let conn := holonomicAnchoredConn4 ginv2 pi2 ginv2_contDiff pi2_contDiff
  let f := coordFunc4 (fun y ↦ y 2) (contDiff_coord4 2)
  let U : GeneralizedTangentSection I4 E4 := (0, coordBasisOneForm 0)
  let V : GeneralizedTangentSection I4 E4 := (0, coordBasisOneForm 1)
  let W : GeneralizedTangentSection I4 E4 :=
    (coordVecField4 (fun i _ ↦ if i = 0 then 1 else 0) fun _ ↦ contDiff_const, 0)
  refine ⟨ginv2, pi2, ρ, genLie, conn, f, U, V, W,
    fun y ↦ ⟨ginv2_posDef y, pi2_skew y, pi2_isUnit_det y⟩,
    deformedAnchor4_surjective ginv2 pi2 ginv2_contDiff pi2_contDiff, fun h ↦ ?_⟩
  have hsub := generalizedRiemann_smul_right_sub conn genLie f U V W; rw [h, sub_self] at hsub
  have hval := congrArg (fun S ↦ secToCoord4 S 0 (Sum.inl 0)) hsub
  rw [secToCoord4_zero 0 (Sum.inl 0), secToCoord4_smul] at hval
  have hW0 : secToCoord4 W 0 (Sum.inl 0) = 1 :=
    coordVecField4_proj (fun i _ ↦ if i = 0 then (1 : ℝ) else 0) (fun _ ↦ contDiff_const) 0 0
  have hd : (anchorDeriv ρ U (anchorDeriv ρ V f) - anchorDeriv ρ V (anchorDeriv ρ U f) -
      anchorDeriv ρ (genLie.bracket U V) f) 0 = 4 := by
    simpa [dRho1_dRho0_apply] using dRho_witness2_val.2
  change _ = (anchorDeriv ρ U (anchorDeriv ρ V f) - anchorDeriv ρ V (anchorDeriv ρ U f) -
    anchorDeriv ρ (genLie.bracket U V) f) 0 * secToCoord4 W 0 (Sum.inl 0) at hval
  rw [hd, hW0] at hval; norm_num at hval

/-- Counterexample on `EuclideanSpace ℝ (Fin 4)` demonstrating that the symmetric contravariant
Ricci tensor `contravariantSymRicciCoord` need not be symmetric when the anchor rows fail
`[ρ^j, ρ^k](ln det G⁻¹) = 0`. -/
theorem erratum_line682_ricG_not_symmetric :
    ∃ (Ginv Pi : EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℝ),
      (∀ a b, ContDiff ℝ ∞ (fun y ↦ Ginv y a b)) ∧
      (∀ a b, ContDiff ℝ ∞ (fun y ↦ Pi y a b)) ∧
      (∀ y, (Ginv y).PosDef ∧ (Pi y)ᵀ = -Pi y ∧ IsUnit (Pi y).det) ∧
      contravariantSymRicciCoord Ginv Pi 0 0 3 - contravariantSymRicciCoord Ginv Pi 0 3 0 = -1 ∧
      contravariantSymRicciCoord Ginv Pi 0 0 3 ≠ contravariantSymRicciCoord Ginv Pi 0 3 0 := by
  have hdet0 : (ginv2 0).det = 2 := by rw [ginv2_det]; simp; norm_num
  have hdiff := contravariantSymRicciCoord_sub_swap ginv2_isSymm (x := 0)
    (by rw [hdet0]; norm_num) (fun a b ↦ (ginv2_contDiff a b).contDiffAt.of_le (by simp))
    (fun a b ↦ (pi2_contDiff a b).contDiffAt.of_le (by simp)) 0 3
  have hdlog (n : Fin 4) : coordDeriv n (fun y ↦ Real.log (ginv2 y).det) 0 =
      if n = 0 then 1 else 0 := by
    have hdf := HasFDerivAt.log
      (DifferentiableAt.hasFDerivAt (contDiff_one_add_sq0.differentiable (by simp) 0)) (by simp)
    rw [show (fun y ↦ Real.log (ginv2 y).det) = fun y ↦ Real.log (1 + (y 0 + 1) ^ 2) from
        funext fun y ↦ by rw [ginv2_det],
      coordDeriv_def, hdf.fderiv, smul_apply, smul_eq_mul, ← coordDeriv_def,
      coordDeriv_one_add_sq0_zero]; split_ifs <;> simp; norm_num
  have hbr : coordLieBracket (fun y m ↦ (ginv2 y + pi2 y) 0 m)
      (fun y m ↦ (ginv2 y + pi2 y) 3 m) 0 0 = 2 := by
    rw [coordLieBracket_def, Fin.sum_univ_four]
    have hd3 (m : Fin 4) : coordDeriv m (fun y ↦ ginv2 y 3 0 + pi2 y 3 0) 0 = 0 := by
      rw [show (fun y ↦ ginv2 y 3 0 + pi2 y 3 0) = fun _ ↦ -1 from
        funext fun y ↦ by simp [ginv2, pi2], coordDeriv_const]
    have hd0 (m : Fin 4) : coordDeriv m (fun y ↦ ginv2 y 0 0 + pi2 y 0 0) 0 =
        if m = 0 then 2 else 0 := by
      rw [show (fun y ↦ ginv2 y 0 0 + pi2 y 0 0) = fun y ↦ 1 + (y 0 + 1) ^ 2 from
        funext fun y ↦ by simp [ginv2, pi2], coordDeriv_one_add_sq0_zero]
    have hv30 : ginv2 0 3 0 + pi2 0 3 0 = -1 := by simp [ginv2, pi2]
    have hv00 : ginv2 0 0 0 + pi2 0 0 0 = 2 := by simp [ginv2, pi2]; norm_num
    simp only [Matrix.add_apply, hd3, hd0, hv30, hv00]; norm_num
  have hval : contravariantSymRicciCoord ginv2 pi2 0 0 3 -
      contravariantSymRicciCoord ginv2 pi2 0 3 0 = -1 := by
    rw [hdiff]; simp only [hdlog, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, hbr]; norm_num
  exact ⟨ginv2, pi2, ginv2_contDiff, pi2_contDiff,
    fun y ↦ ⟨ginv2_posDef y, pi2_skew y, pi2_isUnit_det y⟩, hval, fun h ↦ by linarith⟩

/-! ### 4. Erratum 3: Printed sign error in `qTorsionPartPrinted` and Eq. (5.5) -/

private def ginv3 (_ : E4) : Matrix (Fin 4) (Fin 4) ℝ := 1

private def pi3 (y : E4) : Matrix (Fin 4) (Fin 4) ℝ := blockSkew4 (1 + y 0 + y 2) (1 + y 1)
private lemma pi3_skew (y : E4) : (pi3 y)ᵀ = -pi3 y := blockSkew4_skew _ _
private lemma pi3_0_isUnit_det : IsUnit (pi3 0).det := by
  simpa [pi3] using blockSkew4_isUnit_det (a := 1) (b := 1) one_ne_zero one_ne_zero
private lemma pi3_contDiff (a b : Fin 4) : ContDiff ℝ ∞ (fun y ↦ pi3 y a b) :=
  blockSkew4_contDiff ((contDiff_const.add (contDiff_coord4 0)).add (contDiff_coord4 2))
    (contDiff_const.add (contDiff_coord4 1)) a b
private lemma qFlux_pi3_zero (a b c : Fin 4) :
    qFluxCoord pi3 0 a b c =
      blockSkew4 (if c = 0 ∨ c = 2 then 1 else 0) (if c = 1 then 1 else 0) a b := by
  have hd1 : coordDeriv c (fun y : E4 ↦ 1 + y 0 + y 2) 0 = if c = 0 ∨ c = 2 then 1 else 0 := by
    rw [coordDeriv_add c (f := fun y : E4 ↦ (1 : ℝ) + y 0) (g := fun y : E4 ↦ y 2)
      ((differentiableAt_const _).add (diffAt_coord4 0 0)) (diffAt_coord4 2 0),
      coordDeriv_linear_zero4 c 0 1 0, coordDeriv_coord]
    fin_cases c <;> simp
  have hpi3 : pi3 = fun y ↦ blockSkew4 (1 + y 0 + y 2) (1 + y 1) := rfl
  rw [qFluxCoord_def, hpi3, coordDeriv_blockSkew4, hd1, coordDeriv_linear_zero4 c 1 1 0]
private lemma rFlux_pi3_zero (i j k : Fin 4) :
    rFluxCoord pi3 0 i j k =
      if (i, j, k) = (0, 1, 3) ∨ (i, j, k) = (1, 3, 0) ∨ (i, j, k) = (3, 0, 1) ∨
          (i, j, k) = (0, 3, 2) ∨ (i, j, k) = (3, 2, 0) ∨ (i, j, k) = (2, 0, 3) then -1
      else if (i, j, k) = (1, 0, 3) ∨ (i, j, k) = (0, 3, 1) ∨ (i, j, k) = (3, 1, 0) ∨
          (i, j, k) = (0, 2, 3) ∨ (i, j, k) = (2, 3, 0) ∨ (i, j, k) = (3, 0, 2) then 1
      else 0 := by
  rw [rFluxCoord_def, Fin.sum_univ_four]; simp only [← qFluxCoord_def, qFlux_pi3_zero]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [pi3, blockSkew4, blockRot4]
private lemma qTorsionPart_ginv3_pi3_zero (k i j : Fin 4) :
    qTorsionPart ginv3 pi3 0 k i j =
      (2⁻¹ : ℝ) * (qFluxCoord pi3 0 k i j + qFluxCoord pi3 0 i j k - qFluxCoord pi3 0 k j i) := by
  rw [qTorsionPart_def]; simp only [ginv3, inv_one, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
private lemma qTorsionPartPrinted_ginv3_pi3_zero (k i j : Fin 4) :
    qTorsionPartPrinted ginv3 pi3 0 k i j =
      (2⁻¹ : ℝ) * (-qFluxCoord pi3 0 k i j + qFluxCoord pi3 0 i j k - qFluxCoord pi3 0 k j i) := by
  rw [qTorsionPartPrinted_def]; simp only [ginv3, inv_one, Matrix.one_apply, ite_mul, one_mul,
    zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring

/-- Counterexample on `EuclideanSpace ℝ (Fin 4)` demonstrating that the printed `Q`-torsion
expression `qTorsionPartPrinted` has non-vanishing trace `-∑ k, Q^{ki}_k ≠ 0`, whereas the
repaired `qTorsionPart` is trace-free. -/
theorem erratum_eq4_25_printed_trace_nonzero :
    ∃ (Ginv Pi : EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℝ),
      (∀ a b, ContDiff ℝ ∞ (fun y ↦ Ginv y a b)) ∧
      (∀ a b, ContDiff ℝ ∞ (fun y ↦ Pi y a b)) ∧
      (∀ y, (Ginv y).PosDef ∧ (Pi y)ᵀ = -Pi y) ∧
      IsUnit (Pi 0).det ∧
      (∑ k : Fin 4, qTorsionPart Ginv Pi 0 k 1 k = 0) ∧
      (∑ k : Fin 4, qTorsionPartPrinted Ginv Pi 0 k 1 k = -1) ∧
      (∑ k : Fin 4, qTorsionPartPrinted Ginv Pi 0 k 1 k ≠ 0) := by
  have htr : ∑ k : Fin 4, qTorsionPartPrinted ginv3 pi3 0 k 1 k = -1 := by
    rw [sum_qTorsionPartPrinted_trace Matrix.isSymm_one (by simp [ginv3]) pi3_skew 1,
      Fin.sum_univ_four]
    simp only [qFlux_pi3_zero, blockSkew4, blockRot4]; norm_num
  exact ⟨ginv3, pi3, fun _ _ ↦ contDiff_const, pi3_contDiff,
    fun y ↦ ⟨Matrix.PosDef.one, pi3_skew y⟩, pi3_0_isUnit_det,
    sum_qTorsionPart_trace_eq_zero Matrix.isSymm_one (by simp [ginv3]) pi3_skew 1,
    htr, by rw [htr]; norm_num⟩

/-- Counterexample on `EuclideanSpace ℝ (Fin 4)` demonstrating that the connection decomposition
fails when `qTorsionPartPrinted` is substituted for `qTorsionPart`. -/
theorem erratum_eq4_26_printed_conn_fails :
    ∃ (Ginv Pi : EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℝ),
      (∀ a b, ContDiff ℝ ∞ (fun y ↦ Ginv y a b)) ∧
      (∀ a b, ContDiff ℝ ∞ (fun y ↦ Pi y a b)) ∧
      (∀ y, (Ginv y).PosDef ∧ (Pi y)ᵀ = -Pi y) ∧
      IsUnit (Pi 0).det ∧
      contravariantConnSymbol Ginv Pi 0 0 1 0 = 0 ∧
      contravariantSymConn Ginv Pi 0 0 1 0 + (2⁻¹ : ℝ) * rFluxLowered Ginv Pi 0 0 1 0 +
        qTorsionPartPrinted Ginv Pi 0 0 1 0 = -1 ∧
      contravariantConnSymbol Ginv Pi 0 0 1 0 ≠
        contravariantSymConn Ginv Pi 0 0 1 0 + (2⁻¹ : ℝ) * rFluxLowered Ginv Pi 0 0 1 0 +
          qTorsionPartPrinted Ginv Pi 0 0 1 0 := by
  have hS : contravariantSymConn ginv3 pi3 0 0 1 0 = 0 := by
    simp [contravariantSymConn_def, contravariantChristoffel_def, bivectorMetricShift_def, ginv3]
  have h1 : contravariantConnSymbol ginv3 pi3 0 0 1 0 = 0 := by
    have hdet : IsUnit (ginv3 0).det := by simp [ginv3]
    have hdecomp := contravariantConnSymbol_eq_flux_decomp pi3_skew (x := 0) hdet
      (fun _ _ ↦ differentiableAt_const _) (fun a b ↦ (pi3_contDiff a b).differentiable (by simp) 0)
      0 1 0
    rw [hdecomp, ← contravariantSymConn_def, hS, zero_add]
    simp only [ginv3, inv_one, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, rFlux_pi3_zero, qTorsionPart_ginv3_pi3_zero, qFlux_pi3_zero,
      blockSkew4, blockRot4]; norm_num
  have h2 : contravariantSymConn ginv3 pi3 0 0 1 0 + (2⁻¹ : ℝ) * rFluxLowered ginv3 pi3 0 0 1 0 +
      qTorsionPartPrinted ginv3 pi3 0 0 1 0 = -1 := by
    rw [hS, zero_add, rFluxLowered_def]
    simp only [ginv3, inv_one, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, rFlux_pi3_zero, qTorsionPartPrinted_ginv3_pi3_zero,
      qFlux_pi3_zero, blockSkew4, blockRot4]; norm_num
  exact ⟨ginv3, pi3, fun _ _ ↦ contDiff_const, pi3_contDiff,
    fun y ↦ ⟨Matrix.PosDef.one, pi3_skew y⟩, pi3_0_isUnit_det, h1, h2, by rw [h1, h2]; norm_num⟩

/-- Counterexample on `EuclideanSpace ℝ (Fin 4)` demonstrating that substituting
`qTorsionPartPrinted` into `2 * R^{ijk} + 4 * G^{kp} 𝒳^{ij}_p` violates total skew-symmetry in
the last two indices. -/
theorem erratum_eq4_25_printed_torsion_not_totally_skew :
    ∃ (Ginv Pi : EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℝ),
      (∀ a b, ContDiff ℝ ∞ (fun y ↦ Ginv y a b)) ∧
      (∀ a b, ContDiff ℝ ∞ (fun y ↦ Pi y a b)) ∧
      (∀ y, (Ginv y).PosDef ∧ (Pi y)ᵀ = -Pi y) ∧
      IsUnit (Pi 0).det ∧
      (let T_printed (i j k : Fin 4) : ℝ :=
        2 * rFluxCoord Pi 0 i j k +
          4 * ∑ p : Fin 4, Ginv 0 k p * qTorsionPartPrinted Ginv Pi 0 i j p
       T_printed 0 1 2 = -2 ∧ T_printed 0 2 1 = -2 ∧ T_printed 0 2 1 ≠ -T_printed 0 1 2) := by
  refine ⟨ginv3, pi3, fun _ _ ↦ contDiff_const, pi3_contDiff,
    fun y ↦ ⟨Matrix.PosDef.one, pi3_skew y⟩, pi3_0_isUnit_det, ?_⟩
  dsimp only
  have h12 : 2 * rFluxCoord pi3 0 0 1 2 +
      4 * ∑ p : Fin 4, ginv3 0 2 p * qTorsionPartPrinted ginv3 pi3 0 0 1 p = -2 := by
    simp only [ginv3, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, rFlux_pi3_zero, qTorsionPartPrinted_ginv3_pi3_zero,
      qFlux_pi3_zero, blockSkew4, blockRot4]; norm_num
  have h21 : 2 * rFluxCoord pi3 0 0 2 1 +
      4 * ∑ p : Fin 4, ginv3 0 1 p * qTorsionPartPrinted ginv3 pi3 0 0 2 p = -2 := by
    simp only [ginv3, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, rFlux_pi3_zero, qTorsionPartPrinted_ginv3_pi3_zero,
      qFlux_pi3_zero, blockSkew4, blockRot4]; norm_num
  exact ⟨h12, h21, by linarith⟩

/-- Counterexample on `EuclideanSpace ℝ (Fin 4)` demonstrating that the printed expanded flux
density differs strictly from the unified open-string flux density `-(48⁻¹ : ℝ) * T²`. -/
theorem erratum_eq5_5_printed_action_differs :
    ∃ (Ginv Pi : EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℝ),
      (∀ a b, ContDiff ℝ ∞ (fun y ↦ Ginv y a b)) ∧
      (∀ a b, ContDiff ℝ ∞ (fun y ↦ Pi y a b)) ∧
      (∀ y, (Ginv y).PosDef ∧ (Pi y)ᵀ = -Pi y) ∧
      IsUnit (Pi 0).det ∧
      (let G := (Ginv 0)⁻¹
       let R2 : ℝ := ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
         G i a * G j b * G k c * rFluxCoord Pi 0 i j k * rFluxCoord Pi 0 a b c
       let Qterm : ℝ := ∑ j : Fin 4, ∑ n : Fin 4, ∑ m : Fin 4, ∑ p : Fin 4, ∑ l : Fin 4,
         ∑ k : Fin 4, qFluxCoord Pi 0 j n m *
           (Ginv 0 p m * qFluxCoord Pi 0 l k p - 2 * qFluxCoord Pi 0 m l p * Ginv 0 p k) *
           G j l * G n k
       let QRterm : ℝ := ∑ j : Fin 4, ∑ n : Fin 4, ∑ s : Fin 4, ∑ l : Fin 4, ∑ k : Fin 4,
         ((6⁻¹ : ℝ) * qFluxCoord Pi 0 j n s +
           (2 / 3 : ℝ) * ∑ r : Fin 4, ∑ p : Fin 4, G r s * Ginv 0 j p * qFluxCoord Pi 0 n r p) *
           rFluxCoord Pi 0 s l k * G j l * G n k
       let printedFlux : ℝ := -(12⁻¹ : ℝ) * R2 + (3 / 4 : ℝ) * Qterm - QRterm
       let T2 : ℝ := ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
         G i a * G j b * G k c * contravariantTorsionCoord Ginv Pi 0 i j k *
           contravariantTorsionCoord Ginv Pi 0 a b c
       let unifiedFlux : ℝ := -(48⁻¹ : ℝ) * T2
       printedFlux = 5 ∧ unifiedFlux = -2 ∧ printedFlux ≠ unifiedFlux) := by
  refine ⟨ginv3, pi3, fun _ _ ↦ contDiff_const, pi3_contDiff,
    fun y ↦ ⟨Matrix.PosDef.one, pi3_skew y⟩, pi3_0_isUnit_det, ?_⟩
  dsimp only
  have hG : (ginv3 0)⁻¹ = (1 : Matrix (Fin 4) (Fin 4) ℝ) := inv_one
  have hginv : ginv3 0 = (1 : Matrix (Fin 4) (Fin 4) ℝ) := rfl
  have hR_i (i : Fin 4) : (∑ j : Fin 4, ∑ k : Fin 4, rFluxCoord pi3 0 i j k *
      rFluxCoord pi3 0 i j k) = if i = 0 ∨ i = 3 then 4 else 2 := by
    fin_cases i <;> simp only [Fin.sum_univ_four, rFlux_pi3_zero] <;> norm_num
  have hdiag (f : Fin 4 → Fin 4 → Fin 4 → ℝ) (i j k : Fin 4) :
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, (1 : Matrix (Fin 4) (Fin 4) ℝ) i a *
        (1 : Matrix (Fin 4) (Fin 4) ℝ) j b * (1 : Matrix (Fin 4) (Fin 4) ℝ) k c *
        f i j k * f a b c) = f i j k * f i j k := by
    rw [Finset.sum_eq_single i (fun a _ ha ↦ by simp [ha.symm]) (by simp),
      Finset.sum_eq_single j (fun b _ hb ↦ by simp [hb.symm]) (by simp),
      Finset.sum_eq_single k (fun c _ hc ↦ by simp [hc.symm]) (by simp)]
    simp
  have hR2 : (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
      (ginv3 0)⁻¹ i a * (ginv3 0)⁻¹ j b * (ginv3 0)⁻¹ k c *
        rFluxCoord pi3 0 i j k * rFluxCoord pi3 0 a b c) = 12 := by
    rw [hG]; simp_rw [hdiag (rFluxCoord pi3 0), hR_i]; rw [Fin.sum_univ_four]; norm_num
  have hQ_inner (j n m : Fin 4) :
      (∑ p : Fin 4, ∑ l : Fin 4, ∑ k : Fin 4, qFluxCoord pi3 0 j n m *
        ((1 : Matrix (Fin 4) (Fin 4) ℝ) p m * qFluxCoord pi3 0 l k p -
          2 * qFluxCoord pi3 0 m l p * (1 : Matrix (Fin 4) (Fin 4) ℝ) p k) *
        (1 : Matrix (Fin 4) (Fin 4) ℝ) j l * (1 : Matrix (Fin 4) (Fin 4) ℝ) n k) =
      qFluxCoord pi3 0 j n m * (qFluxCoord pi3 0 j n m - 2 * qFluxCoord pi3 0 m j n) := by
    simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, mul_sub, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq']
  have hQ_j (j : Fin 4) : (∑ n : Fin 4, ∑ m : Fin 4, qFluxCoord pi3 0 j n m *
      (qFluxCoord pi3 0 j n m - 2 * qFluxCoord pi3 0 m j n)) =
      if j = 0 then 2 else if j = 1 then 4 else 1 := by
    fin_cases j <;>
      simp only [Fin.sum_univ_four, qFlux_pi3_zero, blockSkew4, blockRot4] <;> norm_num
  have hQterm : (∑ j : Fin 4, ∑ n : Fin 4, ∑ m : Fin 4, ∑ p : Fin 4, ∑ l : Fin 4, ∑ k : Fin 4,
      qFluxCoord pi3 0 j n m *
        (ginv3 0 p m * qFluxCoord pi3 0 l k p - 2 * qFluxCoord pi3 0 m l p * ginv3 0 p k) *
        (ginv3 0)⁻¹ j l * (ginv3 0)⁻¹ n k) = 8 := by
    rw [hG, hginv]; simp_rw [hQ_inner, hQ_j]; rw [Fin.sum_univ_four]; norm_num
  have hQR_j (j : Fin 4) : (∑ n : Fin 4, ∑ s : Fin 4,
      ((6⁻¹ : ℝ) * qFluxCoord pi3 0 j n s + (2 / 3 : ℝ) * qFluxCoord pi3 0 n s j) *
        rFluxCoord pi3 0 s j n) = 0 := by
    fin_cases j <;>
      simp only [Fin.sum_univ_four, qFlux_pi3_zero, blockSkew4, blockRot4, rFlux_pi3_zero] <;>
      norm_num
  have hQRterm : (∑ j : Fin 4, ∑ n : Fin 4, ∑ s : Fin 4, ∑ l : Fin 4, ∑ k : Fin 4,
      ((6⁻¹ : ℝ) * qFluxCoord pi3 0 j n s + (2 / 3 : ℝ) * ∑ r : Fin 4, ∑ p : Fin 4,
          (ginv3 0)⁻¹ r s * ginv3 0 j p * qFluxCoord pi3 0 n r p) *
        rFluxCoord pi3 0 s l k * (ginv3 0)⁻¹ j l * (ginv3 0)⁻¹ n k) = 0 := by
    rw [hG, hginv]; simp only [Matrix.one_apply, mul_ite, ite_mul, one_mul, zero_mul, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hQR_j]; simp
  have hT (a b c : Fin 4) : contravariantTorsionCoord ginv3 pi3 0 a b c =
      2 * rFluxCoord pi3 0 a b c + 4 * qTorsionPart ginv3 pi3 0 a b c := by
    simp [contravariantTorsionCoord_def, ginv3, Matrix.one_apply]
  have hT_i (i : Fin 4) : (∑ j : Fin 4, ∑ k : Fin 4,
      contravariantTorsionCoord ginv3 pi3 0 i j k *
        contravariantTorsionCoord ginv3 pi3 0 i j k) = 24 := by
    fin_cases i <;> simp only [Fin.sum_univ_four, hT, rFlux_pi3_zero,
      qTorsionPart_ginv3_pi3_zero, qFlux_pi3_zero, blockSkew4, blockRot4] <;> norm_num
  have hT2 : (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
      (ginv3 0)⁻¹ i a * (ginv3 0)⁻¹ j b * (ginv3 0)⁻¹ k c *
        contravariantTorsionCoord ginv3 pi3 0 i j k *
        contravariantTorsionCoord ginv3 pi3 0 a b c) = 96 := by
    rw [hG]; simp_rw [hdiag (contravariantTorsionCoord ginv3 pi3 0), hT_i]
    rw [Fin.sum_univ_four]; norm_num
  rw [hR2, hQterm, hQRterm, hT2]; refine ⟨by norm_num, by norm_num, by norm_num⟩

/-! ### 5. Erratum 4: Half-density `∂_l w`, anchor divergence, and uncontracted `D̃_G Π` -/

/-- Counterexample on `EuclideanSpace ℝ (Fin 4)` demonstrating that the half-density transport
identity requires the `+ √(det G⁻¹) (G⁻¹ + Π)^{jl} ∂_l w` term when `w` is non-constant, with
globally invertible skew `Π`. -/
theorem erratum_line691_nonconstant_w_counterexample :
    ∃ (Ginv Pi : EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℝ)
      (w : EuclideanSpace ℝ (Fin 4) → ℝ),
      ContDiff ℝ ∞ w ∧
      (∀ y, (Ginv y).PosDef ∧ (Pi y)ᵀ = -Pi y ∧ IsUnit (Pi y).det) ∧
      (∑ l : Fin 4, (Ginv 0 + Pi 0) 0 l *
        coordDeriv l (fun y ↦ Real.sqrt (Ginv y).det * w y) 0) = 1 ∧
      Real.sqrt (Ginv 0).det * (∑ k : Fin 4, contravariantSymConn Ginv Pi 0 k 0 k) * w 0 = 0 ∧
      (∑ l : Fin 4, (Ginv 0 + Pi 0) 0 l *
        coordDeriv l (fun y ↦ Real.sqrt (Ginv y).det * w y) 0) ≠
        Real.sqrt (Ginv 0).det * (∑ k : Fin 4, contravariantSymConn Ginv Pi 0 k 0 k) * w 0 := by
  refine ⟨fun _ ↦ 1, fun _ ↦ blockSkew4 1 1, fun y ↦ y 0, contDiff_coord4 0,
    fun _ ↦ ⟨Matrix.PosDef.one, blockSkew4_skew 1 1, blockSkew4_isUnit_det one_ne_zero one_ne_zero⟩,
    by simp [coordDeriv_coord, blockSkew4, blockRot4], by simp,
    by simp [coordDeriv_coord, blockSkew4, blockRot4]⟩

private def pi4Div (y : E4) : Matrix (Fin 4) (Fin 4) ℝ := blockSkew4 (1 + y 1) 1
private lemma pi4Div_skew (y : E4) : (pi4Div y)ᵀ = -pi4Div y := blockSkew4_skew _ _
private lemma pi4Div_0_isUnit_det : IsUnit (pi4Div 0).det := by
  simpa [pi4Div] using blockSkew4_isUnit_det (a := 1) (b := 1) one_ne_zero one_ne_zero
private lemma pi4Div_contDiff (a b : Fin 4) : ContDiff ℝ ∞ (fun y ↦ pi4Div y a b) :=
  blockSkew4_contDiff (contDiff_const.add (contDiff_coord4 1)) contDiff_const a b

/-- Counterexample on `EuclideanSpace ℝ (Fin 4)` demonstrating that the covariant divergence
identity `√(det G⁻¹) D̃_G^i U_i = ∑ l, ∂_l (...)` fails when `∑ l, ∂_l (G⁻¹ + Π)^{jl} ≠ 0`. -/
theorem erratum_line691_anchor_divergence_counterexample :
    ∃ (Ginv Pi : EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℝ)
      (U : EuclideanSpace ℝ (Fin 4) → Fin 4 → ℝ),
      (∀ a b, ContDiff ℝ ∞ (fun y ↦ Ginv y a b)) ∧
      (∀ a b, ContDiff ℝ ∞ (fun y ↦ Pi y a b)) ∧
      (∀ j, ContDiff ℝ ∞ (fun y ↦ U y j)) ∧
      (∀ y, (Ginv y).PosDef ∧ (Pi y)ᵀ = -Pi y) ∧
      IsUnit (Pi 0).det ∧
      Real.sqrt (Ginv 0).det * contravariantDivSym1 Ginv Pi U 0 = 0 ∧
      (∑ l : Fin 4, coordDeriv l
        (fun y ↦ ∑ j : Fin 4, (Ginv y + Pi y) j l * Real.sqrt (Ginv y).det * U y j) 0) = 1 ∧
      Real.sqrt (Ginv 0).det * contravariantDivSym1 Ginv Pi U 0 ≠
        ∑ l : Fin 4, coordDeriv l
          (fun y ↦ ∑ j : Fin 4, (Ginv y + Pi y) j l * Real.sqrt (Ginv y).det * U y j) 0 := by
  let U : E4 → Fin 4 → ℝ := fun _ ↦ ![1, 0, 0, 0]
  have hrew (l : Fin 4) :
      (fun y : E4 ↦ ∑ j : Fin 4, (ginv3 y + pi4Div y) j l * Real.sqrt (ginv3 y).det * U y j) =
        fun y ↦ if l = 0 then 1 else if l = 1 then 1 + y 1 else 0 := funext fun y ↦ by
    fin_cases l <;> simp [ginv3, pi4Div, blockSkew4, blockRot4, U, Fin.sum_univ_four]
  have hrhs : (∑ l : Fin 4, coordDeriv l (fun y ↦ ∑ j : Fin 4,
      (ginv3 y + pi4Div y) j l * Real.sqrt (ginv3 y).det * U y j) 0) = 1 := by
    simp_rw [hrew]; rw [Fin.sum_univ_four]; simp [coordDeriv_linear_zero4, coordDeriv_const]
  have hdiv_extra : (∑ j : Fin 4, Real.sqrt (ginv3 0).det * U 0 j *
      ∑ l : Fin 4, coordDeriv l (fun y ↦ (ginv3 y + pi4Div y) j l) 0) = 1 := by
    rw [Fin.sum_univ_four]
    simp [ginv3, pi4Div, blockSkew4, blockRot4, U, Fin.sum_univ_four,
      coordDeriv_linear_zero4, coordDeriv_const]
  have hlhs : Real.sqrt (ginv3 0).det * contravariantDivSym1 ginv3 pi4Div U 0 = 0 := by
    rw [sqrtDet_mul_contravariantDivSym1_eq (Ginv := ginv3) (Pi := pi4Div) U Matrix.isSymm_one
      (by simp [ginv3]) (fun _ _ ↦ differentiableAt_const _)
      (fun a b ↦ (pi4Div_contDiff a b).differentiable (by simp) 0)
      (fun _ ↦ differentiableAt_const _), hrhs, hdiv_extra, sub_self]
  exact ⟨ginv3, pi4Div, U, fun _ _ ↦ contDiff_const, pi4Div_contDiff, fun _ ↦ contDiff_const,
    fun y ↦ ⟨Matrix.PosDef.one, pi4Div_skew y⟩, pi4Div_0_isUnit_det, hlhs, hrhs,
    by rw [hlhs, hrhs]; norm_num⟩

private def pi4Uncontracted (y : E4) : Matrix (Fin 4) (Fin 4) ℝ :=
  blockSkew4 (1 + y 2) (1 + y 0)
private lemma pi4Uncontracted_skew (y : E4) : (pi4Uncontracted y)ᵀ = -pi4Uncontracted y :=
  blockSkew4_skew _ _
private lemma pi4Uncontracted_0_isUnit_det : IsUnit (pi4Uncontracted 0).det := by
  simpa [pi4Uncontracted] using blockSkew4_isUnit_det (a := 1) (b := 1) one_ne_zero one_ne_zero
private lemma pi4Uncontracted_contDiff (a b : Fin 4) :
    ContDiff ℝ ∞ (fun y ↦ pi4Uncontracted y a b) :=
  blockSkew4_contDiff (contDiff_const.add (contDiff_coord4 2))
    (contDiff_const.add (contDiff_coord4 0)) a b
private lemma qFlux_pi4Uncontracted_zero (a b c : Fin 4) :
    qFluxCoord pi4Uncontracted 0 a b c =
      blockSkew4 (if c = 2 then 1 else 0) (if c = 0 then 1 else 0) a b := by
  have hpi4 : pi4Uncontracted = fun y ↦ blockSkew4 (1 + y 2) (1 + y 0) := rfl
  rw [qFluxCoord_def, hpi4, coordDeriv_blockSkew4, coordDeriv_linear_zero4,
    coordDeriv_linear_zero4]

/-- Counterexample on `EuclideanSpace ℝ (Fin 4)` demonstrating that the uncontracted identity
`D̃_G^l Π^{nr} = 1/3 R^{lnr} + ∑ m, G^{lm} Q^{nr}_m` fails prior to total antisymmetrization of
the triple `(l, n, r)`. -/
theorem erratum_line695_uncontracted_counterexample :
    ∃ (Ginv Pi : EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℝ),
      (∀ a b, ContDiff ℝ ∞ (fun y ↦ Ginv y a b)) ∧
      (∀ a b, ContDiff ℝ ∞ (fun y ↦ Pi y a b)) ∧
      (∀ y, (Ginv y).PosDef ∧ (Pi y)ᵀ = -Pi y) ∧
      IsUnit (Pi 0).det ∧
      contravariantSymCovDeriv20 Ginv Pi Pi 0 0 1 3 = 0 ∧
      (3⁻¹ : ℝ) * rFluxCoord Pi 0 0 1 3 + ∑ m : Fin 4, Ginv 0 0 m * qFluxCoord Pi 0 1 3 m =
        -(3⁻¹ : ℝ) ∧
      contravariantSymCovDeriv20 Ginv Pi Pi 0 0 1 3 ≠
        (3⁻¹ : ℝ) * rFluxCoord Pi 0 0 1 3 + ∑ m : Fin 4, Ginv 0 0 m * qFluxCoord Pi 0 1 3 m := by
  have hlhs : contravariantSymCovDeriv20 ginv3 pi4Uncontracted pi4Uncontracted 0 0 1 3 = 0 := by
    have hd (m : Fin 4) : coordDeriv m (fun y ↦ pi4Uncontracted y 1 3) 0 = 0 := by
      rw [show (fun y : E4 ↦ pi4Uncontracted y 1 3) = fun _ ↦ 0 from
        funext fun _ ↦ by simp [pi4Uncontracted, blockSkew4, blockRot4], coordDeriv_const]
    rw [contravariantSymCovDeriv20_def]; simp [contravariantSymConn_def,
      contravariantChristoffel_def, bivectorMetricShift_def, ginv3, hd]
  have hrhs : (3⁻¹ : ℝ) * rFluxCoord pi4Uncontracted 0 0 1 3 +
      ∑ m : Fin 4, ginv3 0 0 m * qFluxCoord pi4Uncontracted 0 1 3 m = -(3⁻¹ : ℝ) := by
    have hR : rFluxCoord pi4Uncontracted 0 0 1 3 = -1 := by
      rw [rFluxCoord_def, Fin.sum_univ_four]
      simp only [← qFluxCoord_def, qFlux_pi4Uncontracted_zero]
      simp [pi4Uncontracted, blockSkew4, blockRot4]
    rw [hR]; simp only [ginv3, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, qFlux_pi4Uncontracted_zero, blockSkew4, blockRot4]; norm_num
  exact ⟨ginv3, pi4Uncontracted, fun _ _ ↦ contDiff_const, pi4Uncontracted_contDiff,
    fun y ↦ ⟨Matrix.PosDef.one, pi4Uncontracted_skew y⟩, pi4Uncontracted_0_isUnit_det,
    hlhs, hrhs, by rw [hlhs, hrhs]; norm_num⟩

/-! ### 6. Erratum 5: Non-invariance of separate `R` and `𝒳` under fixed-anchor `δΠ` -/

private def pi0Const : Matrix (Fin 4) (Fin 4) ℝ := blockSkew4 1 1
private def zeta5 (y : E4) (m : Fin 4) : ℝ := if m = 0 then (y 2) ^ 2 else 0
private def deltaPi5 (y : E4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun j k ↦ (2⁻¹ : ℝ) * ∑ l : Fin 4, ∑ m : Fin 4,
    ((1 + pi0Const) j l * (1 : Matrix (Fin 4) (Fin 4) ℝ) k m -
      (1 + pi0Const) k l * (1 : Matrix (Fin 4) (Fin 4) ℝ) j m) *
      coordDeriv l (fun z ↦ zeta5 z m) y

private lemma deltaPi5_eq (y : E4) (j k : Fin 4) :
    deltaPi5 y j k =
      if (j = 2 ∧ k = 0) ∨ (j = 0 ∧ k = 3) then y 2
      else if (j = 0 ∧ k = 2) ∨ (j = 3 ∧ k = 0) then -y 2 else 0 := by
  have hd (l m : Fin 4) : coordDeriv l (fun z ↦ zeta5 z m) y =
      if m = 0 ∧ l = 2 then 2 * y 2 else 0 := by
    by_cases hm : m = 0
    · subst hm; rw [show (fun z : E4 ↦ zeta5 z 0) = fun z ↦ (z 2) ^ 2 from
        funext fun z ↦ by simp [zeta5], coordDeriv_sq_coord4]; split_ifs <;> simp_all
    · rw [show (fun z : E4 ↦ zeta5 z m) = fun _ ↦ 0 from
        funext fun z ↦ by simp [zeta5, hm], coordDeriv_const]; simp [hm]
  rw [deltaPi5, Matrix.of_apply]; simp_rw [hd]
  fin_cases j <;> fin_cases k <;>
    simp [pi0Const, blockSkew4, blockRot4, Fin.sum_univ_four, Matrix.one_apply]

private lemma deltaPi5_skew (y : E4) : (deltaPi5 y)ᵀ = -deltaPi5 y := by
  ext i j; rw [Matrix.transpose_apply, Matrix.neg_apply, deltaPi5_eq, deltaPi5_eq]
  fin_cases i <;> fin_cases j <;> simp

/-- Counterexample on `EuclideanSpace ℝ (Fin 4)` demonstrating that under the fixed-anchor gauge
transformation `δΠ` on a constant invertible background `(Ginv₀, Π₀)`, the individual linearized
shifts of `R` and `𝒳` are both strictly nonzero while their combination `2 * δR + 4 * δ𝒳`
cancels to zero. -/
theorem erratum_sec5_2_separate_flux_noninvariance :
    ∃ (Ginv₀ Pi₀ : Matrix (Fin 4) (Fin 4) ℝ)
      (ς : EuclideanSpace ℝ (Fin 4) → Fin 4 → ℝ)
      (δPi : EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℝ),
      Ginv₀.PosDef ∧ Pi₀ᵀ = -Pi₀ ∧ IsUnit Pi₀.det ∧
      (∀ m, ContDiff ℝ ∞ (fun y ↦ ς y m)) ∧
      (∀ y j k, δPi y j k = (2⁻¹ : ℝ) * ∑ l : Fin 4, ∑ m : Fin 4,
        ((Ginv₀ + Pi₀) j l * Ginv₀ k m - (Ginv₀ + Pi₀) k l * Ginv₀ j m) *
          coordDeriv l (fun z ↦ ς z m) y) ∧
      (∀ y, (δPi y)ᵀ = -δPi y) ∧
      (let rShift : ℝ := ∑ l : Fin 4,
        (Pi₀ 0 l * coordDeriv l (fun y ↦ δPi y 2 3) 0 +
          Pi₀ 2 l * coordDeriv l (fun y ↦ δPi y 3 0) 0 +
          Pi₀ 3 l * coordDeriv l (fun y ↦ δPi y 0 2) 0)
       let xShift : ℝ :=
         ∑ p : Fin 4, Ginv₀ 3 p * qTorsionPart (fun _ ↦ Ginv₀) δPi 0 0 2 p
       rShift = 1 ∧ rShift ≠ 0 ∧ xShift = -(2⁻¹ : ℝ) ∧ xShift ≠ 0 ∧
         2 * rShift + 4 * xShift = 0) := by
  refine ⟨1, pi0Const, zeta5, deltaPi5, Matrix.PosDef.one, blockSkew4_skew 1 1,
    blockSkew4_isUnit_det one_ne_zero one_ne_zero, ?_, fun _ _ _ ↦ rfl, deltaPi5_skew, ?_⟩
  · intro m; by_cases hm : m = 0
    · simp only [zeta5, hm, ↓reduceIte]; exact (contDiff_coord4 2).pow 2
    · simp only [zeta5, hm, ↓reduceIte]; exact contDiff_const
  · dsimp only
    have hd_delta (l a b : Fin 4) : coordDeriv l (fun y ↦ deltaPi5 y a b) 0 =
        if l = 2 ∧ ((a = 2 ∧ b = 0) ∨ (a = 0 ∧ b = 3)) then 1
        else if l = 2 ∧ ((a = 0 ∧ b = 2) ∨ (a = 3 ∧ b = 0)) then -1 else 0 := by
      rw [show (fun y ↦ deltaPi5 y a b) = fun y ↦
          if (a = 2 ∧ b = 0) ∨ (a = 0 ∧ b = 3) then y 2
          else if (a = 0 ∧ b = 2) ∨ (a = 3 ∧ b = 0) then -y 2
          else 0 from funext fun y ↦ deltaPi5_eq y a b]
      fin_cases a <;> fin_cases b <;> fin_cases l <;> simp [coordDeriv_neg, coordDeriv_coord]
    have hr : (∑ l : Fin 4, (pi0Const 0 l * coordDeriv l (fun y ↦ deltaPi5 y 2 3) 0 +
        pi0Const 2 l * coordDeriv l (fun y ↦ deltaPi5 y 3 0) 0 +
        pi0Const 3 l * coordDeriv l (fun y ↦ deltaPi5 y 0 2) 0)) = 1 := by
      rw [Fin.sum_univ_four]; simp [pi0Const, blockSkew4, blockRot4, hd_delta]
    have hx : (∑ p : Fin 4, (1 : Matrix (Fin 4) (Fin 4) ℝ) 3 p *
        qTorsionPart (fun _ ↦ 1) deltaPi5 0 0 2 p) = -(2⁻¹ : ℝ) := by
      simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, qTorsionPart_def, inv_one, qFluxCoord_def, hd_delta, Fin.sum_univ_four]
      norm_num
    rw [hr, hx]; refine ⟨rfl, by norm_num, rfl, by norm_num, by norm_num⟩

/-! ### 7. Joint `ℝ⁴` intended-domain non-vacuity witness -/

private def bField6 (y : E4) : Matrix (Fin 4) (Fin 4) ℝ := blockSkew4 (2 + y 2) (2 + y 0)
private lemma bField6_skew (y : E4) : (bField6 y)ᵀ = -bField6 y := blockSkew4_skew _ _
private lemma bField6_contDiff (a b : Fin 4) : ContDiff ℝ ∞ (fun y ↦ bField6 y a b) :=
  blockSkew4_contDiff (contDiff_const.add (contDiff_coord4 2))
    (contDiff_const.add (contDiff_coord4 0)) a b
private lemma bField6_0_isUnit_det : IsUnit (bField6 0).det := by
  simpa [bField6] using blockSkew4_isUnit_det (a := 2) (b := 2) two_ne_zero two_ne_zero

private lemma one_add_bField6_0_inv :
    (1 + bField6 0)⁻¹ = blockRot4 (5⁻¹ : ℝ) (-(2 / 5)) (5⁻¹ : ℝ) (-(2 / 5)) := by
  apply Matrix.inv_eq_right_inv
  have h1 : 1 + bField6 0 = blockRot4 1 2 1 2 := by
    have hb : bField6 0 = blockRot4 0 2 0 2 := by simp [bField6, blockSkew4]
    rw [blockRot4_one, hb, blockRot4_add]; norm_num
  rw [h1, blockRot4_mul, blockRot4_one]; congr 1 <;> norm_num

private lemma one_sub_bField6_0_inv :
    (1 - bField6 0)⁻¹ = blockRot4 (5⁻¹ : ℝ) (2 / 5) (5⁻¹ : ℝ) (2 / 5) := by
  apply Matrix.inv_eq_right_inv
  have h1 : 1 - bField6 0 = blockRot4 1 (-2) 1 (-2) := by
    have hb : bField6 0 = blockRot4 0 2 0 2 := by simp [bField6, blockSkew4]
    rw [blockRot4_one, hb, blockRot4_sub]; norm_num
  rw [h1, blockRot4_mul, blockRot4_one]; congr 1 <;> norm_num

private lemma deriv_openBivector6_0_eq (m : Fin 4) :
    Matrix.of (fun r s ↦ coordDeriv m (fun y ↦ openBivector 1 (bField6 y) r s) 0) =
      (3 / 25 : ℝ) • blockSkew4 (if m = 2 then 1 else 0) (if m = 0 then 1 else 0) := by
  let Ap : E4 → Matrix (Fin 4) (Fin 4) ℝ := fun y ↦ 1 + bField6 y
  let Am : E4 → Matrix (Fin 4) (Fin 4) ℝ := fun y ↦ 1 - bField6 y
  have hAp_cd (r s : Fin 4) : ContDiffAt ℝ 1 (fun y ↦ Ap y r s) 0 :=
    (contDiff_const.add (bField6_contDiff r s)).contDiffAt.of_le (by simp)
  have hAm_cd (r s : Fin 4) : ContDiffAt ℝ 1 (fun y ↦ Am y r s) 0 :=
    (contDiff_const.sub (bField6_contDiff r s)).contDiffAt.of_le (by simp)
  have hAp_det : IsUnit (Ap 0).det :=
    isUnit_det_add_of_posDef_skew Matrix.PosDef.one (bField6_skew 0)
  have hAm_det : IsUnit (Am 0).det :=
    isUnit_det_sub_of_posDef_skew Matrix.PosDef.one (bField6_skew 0)
  have hAp_inv_df (r s : Fin 4) : DifferentiableAt ℝ (fun y ↦ (Ap y)⁻¹ r s) 0 :=
    (contDiffAt_matrix_inv hAp_cd hAp_det r s).differentiableAt one_ne_zero
  have hAm_inv_df (r s : Fin 4) : DifferentiableAt ℝ (fun y ↦ (Am y)⁻¹ r s) 0 :=
    (contDiffAt_matrix_inv hAm_cd hAm_det r s).differentiableAt one_ne_zero
  have hB_df (r s : Fin 4) : DifferentiableAt ℝ (fun y ↦ bField6 y r s) 0 :=
    (bField6_contDiff r s).differentiable (by simp) 0
  have hApB_df (r s : Fin 4) : DifferentiableAt ℝ (fun y ↦ ((Ap y)⁻¹ * bField6 y) r s) 0 := by
    rw [show (fun y ↦ ((Ap y)⁻¹ * bField6 y) r s) =
        fun y ↦ ∑ p : Fin 4, (Ap y)⁻¹ r p * bField6 y p s from funext fun _ ↦ Matrix.mul_apply]
    exact diff_sum Finset.univ fun p _ ↦ (hAp_inv_df r p).mul (hB_df p s)
  let D_B : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (fun r s ↦ coordDeriv m (fun y ↦ bField6 y r s) 0)
  have hD_B : D_B = blockRot4 0 (if m = 2 then 1 else 0) 0 (if m = 0 then 1 else 0) := by
    ext r s; have hb6 : bField6 = fun y ↦ blockSkew4 (2 + y 2) (2 + y 0) := rfl
    dsimp only [D_B]
    rw [Matrix.of_apply, hb6, coordDeriv_blockSkew4, coordDeriv_linear_zero4,
      coordDeriv_linear_zero4, blockSkew4]
  have hd_Ap : Matrix.of (fun r s ↦ coordDeriv m (fun y ↦ Ap y r s) 0) = D_B := by
    ext r s; dsimp only [D_B]; rw [Matrix.of_apply, Matrix.of_apply]
    change coordDeriv m (fun y ↦ (1 : Matrix (Fin 4) (Fin 4) ℝ) r s + bField6 y r s) 0 = _
    rw [coordDeriv_add m (differentiableAt_const _) (hB_df r s), coordDeriv_const, zero_add]
  have hd_Am : Matrix.of (fun r s ↦ coordDeriv m (fun y ↦ Am y r s) 0) = -D_B := by
    ext r s; dsimp only [D_B]; rw [Matrix.neg_apply, Matrix.of_apply, Matrix.of_apply]
    change coordDeriv m (fun y ↦ (1 : Matrix (Fin 4) (Fin 4) ℝ) r s - bField6 y r s) 0 = _
    rw [coordDeriv_sub m (differentiableAt_const _) (hB_df r s), coordDeriv_const, zero_sub]
  have hPi_mat : Matrix.of (fun r s ↦ coordDeriv m (fun y ↦ openBivector 1 (bField6 y) r s) 0) =
      -((-(Ap 0)⁻¹ * D_B * (Ap 0)⁻¹ * bField6 0 + (Ap 0)⁻¹ * D_B) * (Am 0)⁻¹ +
        (Ap 0)⁻¹ * bField6 0 * (-((Am 0)⁻¹ * (-D_B) * (Am 0)⁻¹))) := by
    have hneg_rew : (fun y r s ↦ openBivector 1 (bField6 y) r s) =
        fun y r s ↦ -(((Ap y)⁻¹ * bField6 y * (Am y)⁻¹) r s) :=
      funext fun y ↦ funext fun r ↦ funext fun s ↦ by simp [openBivector_def, Ap, Am]
    have hof_neg : Matrix.of (fun r s ↦ coordDeriv m (fun y ↦ openBivector 1 (bField6 y) r s) 0) =
        -Matrix.of (fun r s ↦ coordDeriv m (fun y ↦ ((Ap y)⁻¹ * bField6 y * (Am y)⁻¹) r s) 0) := by
      ext r s; rw [Matrix.neg_apply, Matrix.of_apply, Matrix.of_apply, ← coordDeriv_neg]
      congr 1; funext y; exact congrFun (congrFun (congrFun hneg_rew y) r) s
    have hDB_eq : Matrix.of (fun a b ↦ coordDeriv m (fun y ↦ bField6 y a b) 0) = D_B := rfl
    rw [hof_neg, coordDeriv_matrix_mul4 hApB_df hAm_inv_df m,
      coordDeriv_matrix_mul4 hAp_inv_df hB_df m, coordDeriv_matrix_inv hAp_cd hAp_det m,
      coordDeriv_matrix_inv hAm_cd hAm_det m, hd_Ap, hd_Am, hDB_eq]; simp
  have hb0 : bField6 0 = blockRot4 0 2 0 2 := by simp [bField6, blockSkew4]
  rw [hPi_mat]; dsimp only [Ap, Am]
  rw [hD_B, one_add_bField6_0_inv, one_sub_bField6_0_inv, hb0, blockSkew4]
  simp only [blockRot4_neg, blockRot4_add, blockRot4_mul, blockRot4_smul]; congr 1 <;> ring

private lemma qFlux_openBivector6_zero (a b m : Fin 4) :
    qFluxCoord (fun y ↦ openBivector 1 (bField6 y)) 0 a b m =
      ((3 / 25 : ℝ) • blockSkew4 (if m = 2 then 1 else 0) (if m = 0 then 1 else 0)) a b := by
  simpa [qFluxCoord_def] using congrFun (congrFun (deriv_openBivector6_0_eq m) a) b

/-- Joint `ℝ⁴` non-vacuity witness on `EuclideanSpace ℝ (Fin 4)` exhibiting a smooth
positive-definite closed-string metric `g`, smooth skew-symmetric invertible `B`-field,
positive-definite open-string metric `G⁻¹`, skew-symmetric invertible open-string bivector `Π`, and
simultaneously nonzero `H`, `Q`, `R`, `𝒳`, and `T` flux components at the origin. -/
theorem joint_R4_intended_domain_nonvacuity :
    ∃ (g B : EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℝ),
      (∀ a b, ContDiff ℝ ∞ (fun y ↦ g y a b)) ∧
      (∀ a b, ContDiff ℝ ∞ (fun y ↦ B y a b)) ∧
      (∀ y, (g y).PosDef ∧ (B y)ᵀ = -B y ∧ IsUnit (g y + B y).det ∧ IsUnit (g y - B y).det) ∧
      IsUnit (B 0).det ∧
      (let Ginv := fun y ↦ openMetricInv (g y) (B y)
       let Pi := fun y ↦ openBivector (g y) (B y)
       (Ginv 0).PosDef ∧ (Pi 0)ᵀ = -Pi 0 ∧ IsUnit (Pi 0).det ∧
       (g 0 + B 0)⁻¹ = Ginv 0 + Pi 0 ∧
       hFluxCoord B 0 0 1 2 = 1 ∧ hFluxCoord B 0 0 1 2 ≠ 0 ∧
       qFluxCoord Pi 0 0 1 2 = (3 / 25 : ℝ) ∧ qFluxCoord Pi 0 0 1 2 ≠ 0 ∧
       rFluxCoord Pi 0 0 1 3 = (6 / 125 : ℝ) ∧ rFluxCoord Pi 0 0 1 3 ≠ 0 ∧
       qTorsionPart Ginv Pi 0 0 1 2 = (3 / 50 : ℝ) ∧ qTorsionPart Ginv Pi 0 0 1 2 ≠ 0 ∧
       contravariantTorsionCoord Ginv Pi 0 0 1 2 = (6 / 125 : ℝ) ∧
       contravariantTorsionCoord Ginv Pi 0 0 1 2 ≠ 0) := by
  refine ⟨fun _ ↦ 1, bField6, fun _ _ ↦ contDiff_const, bField6_contDiff, fun y ↦
    ⟨Matrix.PosDef.one, bField6_skew y,
      isUnit_det_add_of_posDef_skew Matrix.PosDef.one (bField6_skew y),
      isUnit_det_sub_of_posDef_skew Matrix.PosDef.one (bField6_skew y)⟩,
    bField6_0_isUnit_det, ?_⟩
  dsimp only
  let Ginv0 := openMetricInv (1 : Matrix (Fin 4) (Fin 4) ℝ) (bField6 0)
  let Pi0 := openBivector (1 : Matrix (Fin 4) (Fin 4) ℝ) (bField6 0)
  have hGinv0 : Ginv0 = (5⁻¹ : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    dsimp only [Ginv0]; rw [openMetricInv_def, one_add_bField6_0_inv, one_sub_bField6_0_inv,
      blockRot4_one, blockRot4_mul, blockRot4_mul, blockRot4_smul]; congr 1 <;> norm_num
  have hGinv_inv : Ginv0⁻¹ = (5 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [hGinv0, blockRot4_one, blockRot4_smul, blockRot4_smul, blockRot4_mul]; congr 1 <;> norm_num
  have hPi0 : Pi0 = -(2 / 5 : ℝ) • blockSkew4 1 1 := by
    have hb0 : bField6 0 = blockRot4 0 2 0 2 := by simp [bField6, blockSkew4]
    dsimp only [Pi0]; rw [openBivector_def, one_add_bField6_0_inv, one_sub_bField6_0_inv, hb0,
      blockSkew4, blockRot4_smul, blockRot4_neg, blockRot4_mul, blockRot4_mul]
    congr 1 <;> norm_num
  have hPi0_det : IsUnit Pi0.det := by
    let invM : Matrix (Fin 4) (Fin 4) ℝ := blockRot4 0 (5 / 2) 0 (5 / 2)
    have hmul : Pi0 * invM = 1 := by
      dsimp only [invM]
      rw [hPi0, blockSkew4, blockRot4_smul, blockRot4_mul, blockRot4_one]; congr 1 <;> norm_num
    exact isUnit_iff_exists_inv.mpr ⟨invM.det, by rw [← Matrix.det_mul, hmul, Matrix.det_one]⟩
  have hH : hFluxCoord bField6 0 0 1 2 = 1 := by
    rw [hFluxCoord_def]
    simp [bField6, blockSkew4, blockRot4, coordDeriv_linear_zero4, coordDeriv_const]
  have hQ : qFluxCoord (fun y ↦ openBivector 1 (bField6 y)) 0 0 1 2 = (3 / 25 : ℝ) := by
    simp [qFlux_openBivector6_zero, blockSkew4, blockRot4]
  have hR_val (c : Fin 4) : rFluxCoord (fun y ↦ openBivector 1 (bField6 y)) 0 0 1 c =
      if c = 3 then (6 / 125 : ℝ) else 0 := by
    rw [rFluxCoord_def, Fin.sum_univ_four]
    simp only [← qFluxCoord_def, qFlux_openBivector6_zero, blockSkew4, blockRot4]
    rw [show openBivector 1 (bField6 0) = Pi0 from rfl, hPi0]
    (fin_cases c <;> simp [blockSkew4, blockRot4]); norm_num
  have hR : rFluxCoord (fun y ↦ openBivector 1 (bField6 y)) 0 0 1 3 = (6 / 125 : ℝ) := by
    simp [hR_val]
  have hX01p (p : Fin 4) : qTorsionPart (fun y ↦ openMetricInv 1 (bField6 y))
      (fun y ↦ openBivector 1 (bField6 y)) 0 0 1 p = if p = 2 then (3 / 50 : ℝ) else 0 := by
    rw [qTorsionPart_def, show openMetricInv 1 (bField6 0) = Ginv0 from rfl, hGinv_inv, hGinv0]
    (fin_cases p <;> simp [qFlux_openBivector6_zero, blockSkew4, blockRot4, Fin.sum_univ_four])
    norm_num
  have hX : qTorsionPart (fun y ↦ openMetricInv 1 (bField6 y))
      (fun y ↦ openBivector 1 (bField6 y)) 0 0 1 2 = (3 / 50 : ℝ) := by simp [hX01p]
  have hT : contravariantTorsionCoord (fun y ↦ openMetricInv 1 (bField6 y))
      (fun y ↦ openBivector 1 (bField6 y)) 0 0 1 2 = (6 / 125 : ℝ) := by
    rw [contravariantTorsionCoord_def, hR_val,
      show openMetricInv 1 (bField6 0) = Ginv0 from rfl, hGinv0]
    simp only [hX01p, Fin.sum_univ_four]; norm_num
  refine ⟨posDef_openMetricInv Matrix.PosDef.one (bField6_skew 0),
    transpose_openBivector Matrix.isSymm_one (bField6_skew 0), hPi0_det,
    add_inv_eq_openMetricInv_add_openBivector Matrix.isSymm_one (bField6_skew 0)
      (isUnit_det_add_of_posDef_skew Matrix.PosDef.one (bField6_skew 0)),
    hH, by norm_num [hH], hQ, by norm_num [hQ], hR, by norm_num [hR],
    hX, by norm_num [hX], hT, by norm_num [hT]⟩

end Papers.arxiv_2106_09601
