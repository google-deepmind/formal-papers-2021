module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: K. R. Parthasarathy,
"A pedagogical note on the computation of relative entropy of two n-mode gaussian states",
arXiv:2102.06708 (v2), https://arxiv.org/abs/2102.06708. Original paper copyright (c) 2021
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Papers.arxiv_2102_06708.PhaseSpace

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Canonical Commutation Relations and Unitary Weyl Operators

This module formalizes the canonical commutation relations (Eq. 2.9–2.10) and unitary Weyl
displacement operators $W(\mathbf{u}) = e^{a^\dagger(\mathbf{u}) - a(\mathbf{u})}$ on
`BosonFockSpace n` ($L^2(\mathbb{R}^n)$) from Section 2 of K. R. Parthasarathy,
*"A pedagogical note on the computation of relative entropy of two $n$-mode gaussian states"*,
`arXiv:2102.06708v2`.

## Main declarations

* `Papers.«arxiv-2102.06708».posOp_comm`,
  `Papers.«arxiv-2102.06708».momOp_comm`,
  `Papers.«arxiv-2102.06708».posOp_momOp_comm`,
  `Papers.«arxiv-2102.06708».posMode_comm`,
  `Papers.«arxiv-2102.06708».momMode_comm`,
  `Papers.«arxiv-2102.06708».posMode_momMode_comm`,
  `Papers.«arxiv-2102.06708».annihilateOp_createOp_comm`,
  `Papers.«arxiv-2102.06708».posFieldOp_eq_posOp_add_momOp`,
  `Papers.«arxiv-2102.06708».momFieldOp_eq_momOp_sub_posOp`,
  `Papers.«arxiv-2102.06708».createOp_sub_annihilateOp_eq`,
  `Papers.«arxiv-2102.06708».createOp_sub_annihilateOp_eq_momFieldOp`:
  Schrödinger canonical commutation relations and quadrature field identities (Eq. 2.6–2.10).
* `Papers.«arxiv-2102.06708».weylOp_zero`,
  `Papers.«arxiv-2102.06708».weylOp_comp`,
  `Papers.«arxiv-2102.06708».weylUnitary`,
  `Papers.«arxiv-2102.06708».coeFn_weylUnitary`,
  `Papers.«arxiv-2102.06708».weylUnitary_zero`,
  `Papers.«arxiv-2102.06708».weylUnitary_symm`,
  `Papers.«arxiv-2102.06708».adjoint_weylUnitary`,
  `Papers.«arxiv-2102.06708».weylUnitary_comp`,
  `Papers.«arxiv-2102.06708».continuous_weylUnitary`:
  unitary Weyl displacement operators on `BosonFockSpace n`, the integrated Weyl CCR (Eq. 2.14),
  and strong continuity of $\mathbf{u} \mapsto W(\mathbf{u})$.

## Source correspondence

* Section 2, Eq. (2.1), (2.6)–(2.10), (2.14): all declarations above.

## Formalization notes

None.
-/

public section

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2102_06708

variable {n : ℕ}

/-! ### 1. Position, momentum, and ladder canonical commutation relations -/

/-- Position operators $q(\mathbf{x})$ and $q(\mathbf{x}')$ commute on all wavefunctions. -/
theorem posOp_comm (x x' : Fin n → ℝ) (ψ : (Fin n → ℝ) → ℂ) (ξ : Fin n → ℝ) :
    posOp x (posOp x' ψ) ξ - posOp x' (posOp x ψ) ξ = 0 := by
  simp only [posOp_def]
  ring

/-- The canonical commutation relation $[q(\mathbf{x}), p(\mathbf{y})]\psi =
i(\mathbf{x}^T \mathbf{y})\psi$ of Eq. (2.9) on differentiable wavefunctions. -/
theorem posOp_momOp_comm (x y : Fin n → ℝ) {ψ : (Fin n → ℝ) → ℂ} {ξ : Fin n → ℝ}
    (hψ : DifferentiableAt ℝ ψ ξ) :
    posOp x (momOp y ψ) ξ - momOp y (posOp x ψ) ξ =
      Complex.I * ((dotProduct x y : ℝ) : ℂ) * ψ ξ := by
  let L : (Fin n → ℝ) →L[ℝ] ℂ :=
    ∑ j : Fin n, (x j : ℂ) • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj j))
  have hL_apply (η : Fin n → ℝ) : L η = ∑ j : Fin n, (x j : ℂ) * (η j : ℂ) := by
    simp [L, Complex.real_smul]
  have hLk (k : Fin n) : L (Pi.single k 1) = (x k : ℂ) := by
    rw [hL_apply, Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      simp [Pi.single_eq_of_ne hjk]
    · intro hk
      exact (hk (Finset.mem_univ k)).elim
  have hmul : HasFDerivAt (posOp x ψ) ((L ξ) • fderiv ℝ ψ ξ + (ψ ξ) • L) ξ := by
    have h1 : HasFDerivAt L L ξ := L.hasFDerivAt
    have h2 : HasFDerivAt ψ (fderiv ℝ ψ ξ) ξ := hψ.hasFDerivAt
    have h12 := h1.mul h2
    have hfun : (⇑L * ψ) = posOp x ψ := by
      ext η
      simp [posOp_def, hL_apply]
    rw [hfun] at h12
    exact h12
  have hfderiv (k : Fin n) :
      fderiv ℝ (posOp x ψ) ξ (Pi.single k 1) =
        L ξ * fderiv ℝ ψ ξ (Pi.single k 1) + ψ ξ * (x k : ℂ) := by
    rw [hmul.fderiv]
    simp [hLk]
  have hpos :
      posOp x (momOp y ψ) ξ =
        -Complex.I * ∑ k : Fin n, L ξ * ((y k : ℂ) * fderiv ℝ ψ ξ (Pi.single k 1)) := by
    calc
      posOp x (momOp y ψ) ξ
        = L ξ * (-Complex.I * ∑ k : Fin n, (y k : ℂ) * fderiv ℝ ψ ξ (Pi.single k 1)) := by
          rw [posOp_def, momOp_def, ← hL_apply]
      _ = -Complex.I * (L ξ * ∑ k : Fin n, (y k : ℂ) * fderiv ℝ ψ ξ (Pi.single k 1)) := by ring
      _ = -Complex.I * ∑ k : Fin n, L ξ * ((y k : ℂ) * fderiv ℝ ψ ξ (Pi.single k 1)) := by
          rw [Finset.mul_sum]
  have hmom :
      momOp y (posOp x ψ) ξ =
        -Complex.I *
          ∑ k : Fin n,
            ((y k : ℂ) * (L ξ * fderiv ℝ ψ ξ (Pi.single k 1) + ψ ξ * (x k : ℂ))) := by
    simp only [momOp_def, hfderiv]
  rw [hpos, hmom]
  have hsub :
      -Complex.I * ∑ k : Fin n, L ξ * ((y k : ℂ) * fderiv ℝ ψ ξ (Pi.single k 1)) -
          -Complex.I *
            ∑ k : Fin n,
              ((y k : ℂ) * (L ξ * fderiv ℝ ψ ξ (Pi.single k 1) + ψ ξ * (x k : ℂ))) =
        Complex.I * ∑ k : Fin n, ((x k : ℂ) * (y k : ℂ)) * ψ ξ := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hsum :
        (∑ k : Fin n,
          (L ξ * ((y k : ℂ) * fderiv ℝ ψ ξ (Pi.single k 1)) -
            (y k : ℂ) * (L ξ * fderiv ℝ ψ ξ (Pi.single k 1) + ψ ξ * (x k : ℂ)))) =
          -(∑ k : Fin n, ((x k : ℂ) * (y k : ℂ)) * ψ ξ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hsum]
    ring
  rw [hsub, ← Finset.sum_mul, dotProduct, Complex.ofReal_sum]
  simp [Complex.ofReal_mul, mul_assoc]

/-- Single-mode canonical commutation relation $[q_j, q_k] = 0$ (Eq. 2.10). -/
theorem posMode_comm (j k : Fin n) (ψ : (Fin n → ℝ) → ℂ) (ξ : Fin n → ℝ) :
    posMode n j (posMode n k ψ) ξ - posMode n k (posMode n j ψ) ξ = 0 := by
  simp only [posMode_def]
  exact posOp_comm _ _ ψ ξ

/-- Single-mode canonical commutation relation $[q_j, p_k] = i \delta_{jk}$ (Eq. 2.10). -/
theorem posMode_momMode_comm (j k : Fin n) {ψ : (Fin n → ℝ) → ℂ} {ξ : Fin n → ℝ}
    (hψ : DifferentiableAt ℝ ψ ξ) :
    posMode n j (momMode n k ψ) ξ - momMode n k (posMode n j ψ) ξ =
      (if j = k then Complex.I else 0) * ψ ξ := by
  rw [posMode_def, momMode_def, posOp_momOp_comm _ _ hψ]
  have hdot : dotProduct (Pi.single j (1 : ℝ)) (Pi.single k (1 : ℝ)) = if j = k then 1 else 0 := by
    simp [Pi.single_apply, eq_comm]
  rw [hdot]
  split_ifs <;> simp

/-- Momentum operators $p(\mathbf{y})$ and $p(\mathbf{y}')$ commute on $C^2$ wavefunctions
(Eq. 2.10). -/
theorem momOp_comm (y y' : Fin n → ℝ) {ψ : (Fin n → ℝ) → ℂ} {ξ : Fin n → ℝ}
    (hψ : ContDiffAt ℝ 2 ψ ξ) :
    momOp y (momOp y' ψ) ξ - momOp y' (momOp y ψ) ξ = 0 := by
  have hsymm : IsSymmSndFDerivAt ℝ ψ ξ :=
    hψ.isSymmSndFDerivAt (by simp)
  have hψ' : DifferentiableAt ℝ (fderiv ℝ ψ) ξ := by
    have hf : ContDiffAt ℝ 1 (fderiv ℝ ψ) ξ :=
      hψ.fderiv_right (m := 1) (by norm_num)
    exact hf.differentiableAt (by simp)
  have hderiv_coord (k : Fin n) :
      HasFDerivAt (fun η : Fin n → ℝ ↦ fderiv ℝ ψ η (Pi.single k 1))
        ((ContinuousLinearMap.apply ℝ ℂ (Pi.single k 1)).comp (fderiv ℝ (fderiv ℝ ψ) ξ)) ξ := by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.apply ℝ ℂ (Pi.single k 1)).hasFDerivAt.comp ξ hψ'.hasFDerivAt
  have hmom_deriv (v : Fin n → ℝ) (j : Fin n) :
      fderiv ℝ (momOp v ψ) ξ (Pi.single j 1) =
        -Complex.I * ∑ k : Fin n,
          (v k : ℂ) * fderiv ℝ (fderiv ℝ ψ) ξ (Pi.single j 1) (Pi.single k 1) := by
    let gk : Fin n → (Fin n → ℝ) → ℂ := fun k η ↦
      (v k : ℂ) * fderiv ℝ ψ η (Pi.single k 1)
    let gk' : Fin n → (Fin n → ℝ) →L[ℝ] ℂ := fun k ↦
      (v k : ℂ) • ((ContinuousLinearMap.apply ℝ ℂ (Pi.single k 1)).comp
        (fderiv ℝ (fderiv ℝ ψ) ξ))
    have hgk (k : Fin n) : HasFDerivAt (gk k) (gk' k) ξ :=
      (hderiv_coord k).const_mul (v k : ℂ)
    have hsum : HasFDerivAt (momOp v ψ) ((-Complex.I) • ∑ k : Fin n, gk' k) ξ := by
      have hs0 : HasFDerivAt (∑ k : Fin n, gk k) (∑ k : Fin n, gk' k) ξ :=
        HasFDerivAt.sum fun k _ ↦ hgk k
      have hs := hs0.const_mul (-Complex.I)
      have hfun : (fun η ↦ -Complex.I * (∑ k : Fin n, gk k) η) = momOp v ψ := by
        ext η
        simp [momOp_def, gk, Finset.sum_apply]
      rwa [hfun] at hs
    rw [hsum.fderiv]
    simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul, gk',
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  have hsnd (j k : Fin n) :
      fderiv ℝ (fderiv ℝ ψ) ξ (Pi.single j 1) (Pi.single k 1) =
        fderiv ℝ (fderiv ℝ ψ) ξ (Pi.single k 1) (Pi.single j 1) :=
    hsymm.eq (Pi.single j 1) (Pi.single k 1)
  have heval (a b : Fin n → ℝ) :
      momOp a (momOp b ψ) ξ =
        ∑ j : Fin n, ∑ k : Fin n,
          -(a j : ℂ) * (b k : ℂ) *
            fderiv ℝ (fderiv ℝ ψ) ξ (Pi.single j 1) (Pi.single k 1) := by
    rw [momOp_def]
    simp_rw [hmom_deriv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hII : (-Complex.I) * (-Complex.I) = (-1 : ℂ) := by
      calc
        (-Complex.I) * (-Complex.I) = Complex.I ^ 2 := by ring
        _ = -1 := Complex.I_sq
    calc
      -Complex.I * ((a j : ℂ) * (-Complex.I * ((b k : ℂ) *
          fderiv ℝ (fderiv ℝ ψ) ξ (Pi.single j 1) (Pi.single k 1))))
        = ((-Complex.I) * (-Complex.I)) * ((a j : ℂ) * (b k : ℂ) *
            fderiv ℝ (fderiv ℝ ψ) ξ (Pi.single j 1) (Pi.single k 1)) := by ring
      _ = -(a j : ℂ) * (b k : ℂ) *
            fderiv ℝ (fderiv ℝ ψ) ξ (Pi.single j 1) (Pi.single k 1) := by
          rw [hII]
          ring
  rw [heval y y', heval y' y,
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun k j ↦ -(y' k : ℂ) * (y j : ℂ) *
        fderiv ℝ (fderiv ℝ ψ) ξ (Pi.single k 1) (Pi.single j 1)),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [hsnd j k]
  ring

/-- Single-mode canonical commutation relation $[p_j, p_k] = 0$ on $C^2$ wavefunctions
(Eq. 2.10). -/
theorem momMode_comm (j k : Fin n) {ψ : (Fin n → ℝ) → ℂ} {ξ : Fin n → ℝ}
    (hψ : ContDiffAt ℝ 2 ψ ξ) :
    momMode n j (momMode n k ψ) ξ - momMode n k (momMode n j ψ) ξ = 0 := by
  simp only [momMode_def]
  exact momOp_comm _ _ hψ

/-- Ladder canonical commutation relation $[a(\mathbf{u}), a^\dagger(\mathbf{v})]\psi =
\langle \mathbf{u} \vert \mathbf{v} \rangle \psi$ on $C^2$ wavefunctions. -/
theorem annihilateOp_createOp_comm (u v : Fin n → ℂ) {ψ : (Fin n → ℝ) → ℂ} {ξ : Fin n → ℝ}
    (hψ : ContDiffAt ℝ 2 ψ ξ) :
    annihilateOp u (createOp v ψ) ξ - createOp v (annihilateOp u ψ) ξ =
      diracInner u v * ψ ξ := by
  have hsymm : IsSymmSndFDerivAt ℝ ψ ξ :=
    hψ.isSymmSndFDerivAt (by simp)
  have hψ1 : DifferentiableAt ℝ ψ ξ := hψ.differentiableAt (by simp)
  have hψ' : DifferentiableAt ℝ (fderiv ℝ ψ) ξ := by
    have hf : ContDiffAt ℝ 1 (fderiv ℝ ψ) ξ :=
      hψ.fderiv_right (m := 1) (by norm_num)
    exact hf.differentiableAt (by simp)
  have hderiv_coord (k : Fin n) :
      HasFDerivAt (fun η : Fin n → ℝ ↦ fderiv ℝ ψ η (Pi.single k 1))
        ((ContinuousLinearMap.apply ℝ ℂ (Pi.single k 1)).comp (fderiv ℝ (fderiv ℝ ψ) ξ)) ξ := by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.apply ℝ ℂ (Pi.single k 1)).hasFDerivAt.comp ξ hψ'.hasFDerivAt
  have hderiv_mul_coord (k : Fin n) :
      HasFDerivAt (fun η : Fin n → ℝ ↦ (η k : ℂ) * ψ η)
        ((ξ k : ℂ) • fderiv ℝ ψ ξ +
          (ψ ξ) • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj k))) ξ := by
    have hproj : HasFDerivAt (fun η : Fin n → ℝ ↦ η k) (ContinuousLinearMap.proj k) ξ :=
      (ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ).hasFDerivAt
    have hk : HasFDerivAt (fun η : Fin n → ℝ ↦ (η k : ℂ))
        (Complex.ofRealCLM.comp (ContinuousLinearMap.proj k)) ξ := by
      simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp ξ hproj
    convert hk.mul hψ1.hasFDerivAt using 1
  have hcreate_deriv (j : Fin n) :
      fderiv ℝ (createOp v ψ) ξ (Pi.single j 1) =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ∑ k : Fin n, v k *
          ((ξ k : ℂ) * fderiv ℝ ψ ξ (Pi.single j 1) +
            (if k = j then ψ ξ else 0) -
            fderiv ℝ (fderiv ℝ ψ) ξ (Pi.single j 1) (Pi.single k 1)) := by
    let fk : Fin n → (Fin n → ℝ) → ℂ := fun k η ↦
      v k * ((η k : ℂ) * ψ η - fderiv ℝ ψ η (Pi.single k 1))
    let fk' : Fin n → (Fin n → ℝ) →L[ℝ] ℂ := fun k ↦
      v k • (((ξ k : ℂ) • fderiv ℝ ψ ξ +
        (ψ ξ) • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj k))) -
        ((ContinuousLinearMap.apply ℝ ℂ (Pi.single k 1)).comp (fderiv ℝ (fderiv ℝ ψ) ξ)))
    have hfk (k : Fin n) : HasFDerivAt (fk k) (fk' k) ξ :=
      ((hderiv_mul_coord k).sub (hderiv_coord k)).const_mul (v k)
    have hsum : HasFDerivAt (createOp v ψ)
        (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • ∑ k : Fin n, fk' k) ξ := by
      have hs0 : HasFDerivAt (∑ k : Fin n, fk k) (∑ k : Fin n, fk' k) ξ :=
        HasFDerivAt.sum fun k _ ↦ hfk k
      have hs := hs0.const_mul (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)
      have hfun : (fun η ↦ ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (∑ k : Fin n, fk k) η) =
          createOp v ψ := by
        ext η
        simp [createOp_def, fk, Finset.sum_apply]
      rwa [hfun] at hs
    rw [hsum.fderiv]
    simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul, fk', sub_apply,
      add_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.apply_apply]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hkj : k = j
    · subst hkj
      simp
    · simp [hkj]
  have hann_deriv (k : Fin n) :
      fderiv ℝ (annihilateOp u ψ) ξ (Pi.single k 1) =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ∑ j : Fin n, star (u j) *
          ((ξ j : ℂ) * fderiv ℝ ψ ξ (Pi.single k 1) +
            (if j = k then ψ ξ else 0) +
            fderiv ℝ (fderiv ℝ ψ) ξ (Pi.single k 1) (Pi.single j 1)) := by
    let gj : Fin n → (Fin n → ℝ) → ℂ := fun j η ↦
      star (u j) * ((η j : ℂ) * ψ η + fderiv ℝ ψ η (Pi.single j 1))
    let gj' : Fin n → (Fin n → ℝ) →L[ℝ] ℂ := fun j ↦
      star (u j) • (((ξ j : ℂ) • fderiv ℝ ψ ξ +
        (ψ ξ) • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj j))) +
        ((ContinuousLinearMap.apply ℝ ℂ (Pi.single j 1)).comp (fderiv ℝ (fderiv ℝ ψ) ξ)))
    have hgj (j : Fin n) : HasFDerivAt (gj j) (gj' j) ξ :=
      ((hderiv_mul_coord j).add (hderiv_coord j)).const_mul (star (u j))
    have hsum : HasFDerivAt (annihilateOp u ψ)
        (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • ∑ j : Fin n, gj' j) ξ := by
      have hs0 : HasFDerivAt (∑ j : Fin n, gj j) (∑ j : Fin n, gj' j) ξ :=
        HasFDerivAt.sum fun j _ ↦ hgj j
      have hs := hs0.const_mul (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)
      have hfun : (fun η ↦ ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (∑ j : Fin n, gj j) η) =
          annihilateOp u ψ := by
        ext η
        simp [annihilateOp_def, gj, Finset.sum_apply]
      rwa [hfun] at hs
    rw [hsum.fderiv]
    simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul, gj', add_apply,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.apply_apply]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjk : j = k
    · subst hjk
      simp
    · simp [hjk]
  have hsnd (j k : Fin n) :
      fderiv ℝ (fderiv ℝ ψ) ξ (Pi.single j 1) (Pi.single k 1) =
        fderiv ℝ (fderiv ℝ ψ) ξ (Pi.single k 1) (Pi.single j 1) :=
    hsymm.eq (Pi.single j 1) (Pi.single k 1)
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hswap :
      (∑ j : Fin n, ∑ k : Fin n,
        (2 : ℂ)⁻¹ * (star (u j) * (v k * ((ξ j : ℂ) * ((ξ k : ℂ) * ψ ξ) -
          (ξ j : ℂ) * fderiv ℝ ψ ξ (Pi.single k 1)) +
          v k * ((ξ k : ℂ) * fderiv ℝ ψ ξ (Pi.single j 1) + (if k = j then ψ ξ else 0) -
            fderiv ℝ (fderiv ℝ ψ) ξ (Pi.single k 1) (Pi.single j 1))))) -
      (∑ k : Fin n, ∑ j : Fin n,
        (2 : ℂ)⁻¹ * (v k * (star (u j) * ((ξ k : ℂ) * ((ξ j : ℂ) * ψ ξ) +
          (ξ k : ℂ) * fderiv ℝ ψ ξ (Pi.single j 1)) -
          star (u j) * ((ξ j : ℂ) * fderiv ℝ ψ ξ (Pi.single k 1) + (if j = k then ψ ξ else 0) +
            fderiv ℝ (fderiv ℝ ψ) ξ (Pi.single k 1) (Pi.single j 1))))) =
      ∑ j : Fin n, ∑ k : Fin n,
        if j = k then star (u j) * v k * ψ ξ else 0 := by
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun k j ↦ _),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte]
      ring
    · have hkj : k ≠ j := Ne.symm hjk
      simp only [hjk, hkj, ↓reduceIte]
      ring
  have hdiag :
      (∑ j : Fin n, ∑ k : Fin n, if j = k then star (u j) * v k * ψ ξ else 0) =
        diracInner u v * ψ ξ := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, diracInner_def, Finset.sum_mul]
  rw [annihilateOp_def, createOp_def]
  simp only [createOp_def, annihilateOp_def, hcreate_deriv, hann_deriv]
  have hlhs :
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          ∑ j : Fin n, star (u j) *
            ((ξ j : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
                ∑ k : Fin n, v k * ((ξ k : ℂ) * ψ ξ - fderiv ℝ ψ ξ (Pi.single k 1))) +
              ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
                ∑ k : Fin n, v k * ((ξ k : ℂ) * fderiv ℝ ψ ξ (Pi.single j 1) +
                  (if k = j then ψ ξ else 0) -
                  fderiv ℝ (fderiv ℝ ψ) ξ (Pi.single j 1) (Pi.single k 1))) =
        ∑ j : Fin n, ∑ k : Fin n,
          (2 : ℂ)⁻¹ * (star (u j) * (v k * ((ξ j : ℂ) * ((ξ k : ℂ) * ψ ξ) -
            (ξ j : ℂ) * fderiv ℝ ψ ξ (Pi.single k 1)) +
            v k * ((ξ k : ℂ) * fderiv ℝ ψ ξ (Pi.single j 1) + (if k = j then ψ ξ else 0) -
              fderiv ℝ (fderiv ℝ ψ) ξ (Pi.single k 1) (Pi.single j 1)))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hc :
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (star (u j) * ((ξ j : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          ∑ k : Fin n, v k * ((ξ k : ℂ) * ψ ξ - fderiv ℝ ψ ξ (Pi.single k 1))) +
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ∑ k : Fin n, v k *
            ((ξ k : ℂ) * fderiv ℝ ψ ξ (Pi.single j 1) + (if k = j then ψ ξ else 0) -
              fderiv ℝ (fderiv ℝ ψ) ξ (Pi.single j 1) (Pi.single k 1)))) =
          (2 : ℂ)⁻¹ * ∑ k : Fin n, (star (u j) * (v k * ((ξ j : ℂ) * ((ξ k : ℂ) * ψ ξ) -
            (ξ j : ℂ) * fderiv ℝ ψ ξ (Pi.single k 1)) +
            v k * ((ξ k : ℂ) * fderiv ℝ ψ ξ (Pi.single j 1) + (if k = j then ψ ξ else 0) -
              fderiv ℝ (fderiv ℝ ψ) ξ (Pi.single k 1) (Pi.single j 1)))) := by
      simp_rw [hsnd j _, Finset.mul_sum]
      calc
        _ = ∑ k : Fin n, ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
              (star (u j) * (v k * ((ξ j : ℂ) * ((ξ k : ℂ) * ψ ξ) -
                (ξ j : ℂ) * fderiv ℝ ψ ξ (Pi.single k 1)) +
                v k * ((ξ k : ℂ) * fderiv ℝ ψ ξ (Pi.single j 1) + (if k = j then ψ ξ else 0) -
                  fderiv ℝ (fderiv ℝ ψ) ξ (Pi.single k 1) (Pi.single j 1)))) := by
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            ring
        _ = ∑ k : Fin n, (2 : ℂ)⁻¹ * (star (u j) * (v k * ((ξ j : ℂ) * ((ξ k : ℂ) * ψ ξ) -
              (ξ j : ℂ) * fderiv ℝ ψ ξ (Pi.single k 1)) +
              v k * ((ξ k : ℂ) * fderiv ℝ ψ ξ (Pi.single j 1) + (if k = j then ψ ξ else 0) -
                fderiv ℝ (fderiv ℝ ψ) ξ (Pi.single k 1) (Pi.single j 1)))) := by
            simp_rw [hsq]
    rw [hc, Finset.mul_sum]
  have hrhs :
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          ∑ k : Fin n, v k *
            ((ξ k : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
                ∑ j : Fin n, star (u j) * ((ξ j : ℂ) * ψ ξ + fderiv ℝ ψ ξ (Pi.single j 1))) -
              ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
                ∑ j : Fin n, star (u j) * ((ξ j : ℂ) * fderiv ℝ ψ ξ (Pi.single k 1) +
                  (if j = k then ψ ξ else 0) +
                  fderiv ℝ (fderiv ℝ ψ) ξ (Pi.single k 1) (Pi.single j 1))) =
        ∑ k : Fin n, ∑ j : Fin n,
          (2 : ℂ)⁻¹ * (v k * (star (u j) * ((ξ k : ℂ) * ((ξ j : ℂ) * ψ ξ) +
            (ξ k : ℂ) * fderiv ℝ ψ ξ (Pi.single j 1)) -
            star (u j) * ((ξ j : ℂ) * fderiv ℝ ψ ξ (Pi.single k 1) + (if j = k then ψ ξ else 0) +
              fderiv ℝ (fderiv ℝ ψ) ξ (Pi.single k 1) (Pi.single j 1)))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hc :
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (v k * ((ξ k : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          ∑ j : Fin n, star (u j) * ((ξ j : ℂ) * ψ ξ + fderiv ℝ ψ ξ (Pi.single j 1))) -
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ∑ j : Fin n, star (u j) *
            ((ξ j : ℂ) * fderiv ℝ ψ ξ (Pi.single k 1) + (if j = k then ψ ξ else 0) +
              fderiv ℝ (fderiv ℝ ψ) ξ (Pi.single k 1) (Pi.single j 1)))) =
          (2 : ℂ)⁻¹ * ∑ j : Fin n, (v k * (star (u j) * ((ξ k : ℂ) * ((ξ j : ℂ) * ψ ξ) +
            (ξ k : ℂ) * fderiv ℝ ψ ξ (Pi.single j 1)) -
            star (u j) * ((ξ j : ℂ) * fderiv ℝ ψ ξ (Pi.single k 1) + (if j = k then ψ ξ else 0) +
              fderiv ℝ (fderiv ℝ ψ) ξ (Pi.single k 1) (Pi.single j 1)))) := by
      simp_rw [Finset.mul_sum]
      calc
        _ = ∑ j : Fin n, ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
              (v k * (star (u j) * ((ξ k : ℂ) * ((ξ j : ℂ) * ψ ξ) +
                (ξ k : ℂ) * fderiv ℝ ψ ξ (Pi.single j 1)) -
                star (u j) * ((ξ j : ℂ) * fderiv ℝ ψ ξ (Pi.single k 1) +
                  (if j = k then ψ ξ else 0) +
                  fderiv ℝ (fderiv ℝ ψ) ξ (Pi.single k 1) (Pi.single j 1)))) := by
            simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
        _ = ∑ j : Fin n, (2 : ℂ)⁻¹ * (v k * (star (u j) * ((ξ k : ℂ) * ((ξ j : ℂ) * ψ ξ) +
              (ξ k : ℂ) * fderiv ℝ ψ ξ (Pi.single j 1)) -
              star (u j) * ((ξ j : ℂ) * fderiv ℝ ψ ξ (Pi.single k 1) +
                (if j = k then ψ ξ else 0) +
                fderiv ℝ (fderiv ℝ ψ) ξ (Pi.single k 1) (Pi.single j 1)))) := by
            simp_rw [hsq]
    rw [hc, Finset.mul_sum]
  rw [hlhs, hrhs, hswap, hdiag]

/-- Algebraic identity relating $a^\dagger(\mathbf{u}) - a(\mathbf{u})$ to the Weyl generator
$i\sqrt{2}\mathbf{y}^T\xi - \sqrt{2}\mathbf{x}^T\nabla$. -/
theorem createOp_sub_annihilateOp_eq (u : Fin n → ℂ) (ψ : (Fin n → ℝ) → ℂ) (ξ : Fin n → ℝ) :
    createOp u ψ ξ - annihilateOp u ψ ξ =
      (Complex.I * ((Real.sqrt 2 * ∑ k : Fin n, (u k).im * ξ k : ℝ) : ℂ)) * ψ ξ -
        ((Real.sqrt 2 : ℝ) : ℂ) *
          ∑ k : Fin n, ((u k).re : ℂ) * fderiv ℝ ψ ξ (Pi.single k 1) := by
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * 2 = ((Real.sqrt 2 : ℝ) : ℂ) := by
    have h2 : (2 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    rw [h2, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr two_pos).ne'), one_mul]
  rw [createOp_def, annihilateOp_def, ← mul_sub, ← Finset.sum_sub_distrib]
  have hterm (k : Fin n) :
      u k * ((ξ k : ℂ) * ψ ξ - fderiv ℝ ψ ξ (Pi.single k 1)) -
        star (u k) * ((ξ k : ℂ) * ψ ξ + fderiv ℝ ψ ξ (Pi.single k 1)) =
      2 * (Complex.I * ((u k).im : ℂ) * (ξ k : ℂ) * ψ ξ -
        ((u k).re : ℂ) * fderiv ℝ ψ ξ (Pi.single k 1)) := by
    have hsub : u k - star (u k) = 2 * Complex.I * ((u k).im : ℂ) := by
      apply Complex.ext <;> simp ; ring
    have hadd : u k + star (u k) = 2 * ((u k).re : ℂ) := by
      apply Complex.ext <;> simp ; ring
    calc
      u k * ((ξ k : ℂ) * ψ ξ - fderiv ℝ ψ ξ (Pi.single k 1)) -
          star (u k) * ((ξ k : ℂ) * ψ ξ + fderiv ℝ ψ ξ (Pi.single k 1))
        = (u k - star (u k)) * ((ξ k : ℂ) * ψ ξ) -
            (u k + star (u k)) * fderiv ℝ ψ ξ (Pi.single k 1) := by ring
      _ = 2 * (Complex.I * ((u k).im : ℂ) * (ξ k : ℂ) * ψ ξ -
            ((u k).re : ℂ) * fderiv ℝ ψ ξ (Pi.single k 1)) := by
          rw [hsub, hadd]
          ring
  simp_rw [hterm, ← Finset.mul_sum, ← mul_assoc, hsq, Finset.sum_sub_distrib, mul_sub]
  congr 1
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul]
  congr 1
  ext x
  ring

/-- **Equation (2.6) real/imaginary expansion**: for $\mathbf{u} = \mathbf{x} + i\mathbf{y}$,
$q(\mathbf{u}) = q(\mathbf{x}) + p(\mathbf{y})$ on differentiable wavefunctions. -/
theorem posFieldOp_eq_posOp_add_momOp (u : Fin n → ℂ) (ψ : (Fin n → ℝ) → ℂ)
    (ξ : Fin n → ℝ) :
    posFieldOp u ψ ξ =
      posOp (fun k ↦ (u k).re) ψ ξ + momOp (fun k ↦ (u k).im) ψ ξ := by
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hterm (k : Fin n) :
      star (u k) * ((ξ k : ℂ) * ψ ξ + fderiv ℝ ψ ξ (Pi.single k 1)) +
        u k * ((ξ k : ℂ) * ψ ξ - fderiv ℝ ψ ξ (Pi.single k 1)) =
      2 * (((u k).re : ℂ) * ((ξ k : ℂ) * ψ ξ) +
        (-Complex.I) * (((u k).im : ℂ) * fderiv ℝ ψ ξ (Pi.single k 1))) := by
    have hadd : star (u k) + u k = 2 * ((u k).re : ℂ) := by
      apply Complex.ext <;> simp ; ring
    have hsub : star (u k) - u k = 2 * (-Complex.I * ((u k).im : ℂ)) := by
      apply Complex.ext <;> simp ; ring
    calc
      star (u k) * ((ξ k : ℂ) * ψ ξ + fderiv ℝ ψ ξ (Pi.single k 1)) +
          u k * ((ξ k : ℂ) * ψ ξ - fderiv ℝ ψ ξ (Pi.single k 1))
        = (star (u k) + u k) * ((ξ k : ℂ) * ψ ξ) +
            (star (u k) - u k) * fderiv ℝ ψ ξ (Pi.single k 1) := by ring
      _ = 2 * (((u k).re : ℂ) * ((ξ k : ℂ) * ψ ξ) +
            (-Complex.I) * (((u k).im : ℂ) * fderiv ℝ ψ ξ (Pi.single k 1))) := by
          rw [hadd, hsub]
          ring
  rw [posFieldOp_def, annihilateOp_def, createOp_def, ← mul_add, ← Finset.sum_add_distrib]
  simp_rw [hterm]
  rw [← Finset.mul_sum, ← mul_assoc, ← mul_assoc, hsq,
    show (2 : ℂ)⁻¹ * 2 = 1 by norm_num, one_mul, Finset.sum_add_distrib]
  simp only [posOp_def, momOp_def]
  congr 1
  · simp_rw [← mul_assoc]; rw [← Finset.sum_mul]
  · rw [← Finset.mul_sum, neg_mul]

@[simp]
theorem posFieldOp_ofReal (x : Fin n → ℝ) (ψ : (Fin n → ℝ) → ℂ) (ξ : Fin n → ℝ) :
    posFieldOp (fun k ↦ (x k : ℂ)) ψ ξ = posOp x ψ ξ := by
  rw [posFieldOp_eq_posOp_add_momOp]
  simp [momOp_def]

/-- **Equation (2.7) real/imaginary expansion**: for $\mathbf{u} = \mathbf{x} + i\mathbf{y}$,
$p(\mathbf{u}) = p(\mathbf{x}) - q(\mathbf{y})$ on differentiable wavefunctions. -/
theorem momFieldOp_eq_momOp_sub_posOp (u : Fin n → ℂ) (ψ : (Fin n → ℝ) → ℂ)
    (ξ : Fin n → ℝ) :
    momFieldOp u ψ ξ =
      momOp (fun k ↦ (u k).re) ψ ξ - posOp (fun k ↦ (u k).im) ψ ξ := by
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hterm (k : Fin n) :
      star (u k) * ((ξ k : ℂ) * ψ ξ + fderiv ℝ ψ ξ (Pi.single k 1)) -
        u k * ((ξ k : ℂ) * ψ ξ - fderiv ℝ ψ ξ (Pi.single k 1)) =
      2 * Complex.I * (-Complex.I * (((u k).re : ℂ) * fderiv ℝ ψ ξ (Pi.single k 1)) -
        ((u k).im : ℂ) * ((ξ k : ℂ) * ψ ξ)) := by
    have hadd : star (u k) + u k = 2 * ((u k).re : ℂ) := by
      apply Complex.ext <;> simp ; ring
    have hsub : star (u k) - u k = -2 * Complex.I * ((u k).im : ℂ) := by
      apply Complex.ext <;> simp ; ring
    calc
      star (u k) * ((ξ k : ℂ) * ψ ξ + fderiv ℝ ψ ξ (Pi.single k 1)) -
          u k * ((ξ k : ℂ) * ψ ξ - fderiv ℝ ψ ξ (Pi.single k 1))
        = (star (u k) - u k) * ((ξ k : ℂ) * ψ ξ) +
            (star (u k) + u k) * fderiv ℝ ψ ξ (Pi.single k 1) := by ring
      _ = 2 * Complex.I * (-Complex.I * (((u k).re : ℂ) * fderiv ℝ ψ ξ (Pi.single k 1)) -
            ((u k).im : ℂ) * ((ξ k : ℂ) * ψ ξ)) := by
          rw [hadd, hsub]
          have hI : Complex.I ^ 2 = -1 := Complex.I_sq
          linear_combination 2 * (((u k).re : ℂ) * fderiv ℝ ψ ξ (Pi.single k 1)) * hI
  have hcoeff :
      (Complex.I * ((Real.sqrt 2 : ℝ) : ℂ))⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
        (2 * Complex.I) = 1 := by
    rw [mul_inv, mul_assoc Complex.I⁻¹, hsq]
    field_simp [Complex.I_ne_zero]
  rw [momFieldOp_def, annihilateOp_def, createOp_def, ← mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [hterm]
  rw [← Finset.mul_sum, ← mul_assoc, ← mul_assoc ((Complex.I * _)⁻¹ * _), hcoeff, one_mul,
    Finset.sum_sub_distrib]
  simp only [momOp_def, posOp_def]
  congr 1
  · rw [← Finset.mul_sum, neg_mul]
  · simp_rw [← mul_assoc]; rw [← Finset.sum_mul]

@[simp]
theorem momFieldOp_ofReal (y : Fin n → ℝ) (ψ : (Fin n → ℝ) → ℂ) (ξ : Fin n → ℝ) :
    momFieldOp (fun k ↦ (y k : ℂ)) ψ ξ = momOp y ψ ξ := by
  rw [momFieldOp_eq_momOp_sub_posOp]
  simp [posOp_def]

/-- **Equation (2.7)–(2.8)**: generator relation
$a^\dagger(\mathbf{u}) - a(\mathbf{u}) = -i\sqrt{2}\,p(\mathbf{u})$ for any $\mathbf{u} \in
\mathbb{C}^n$. -/
theorem createOp_sub_annihilateOp_eq_momFieldOp (u : Fin n → ℂ) (ψ : (Fin n → ℝ) → ℂ)
    (ξ : Fin n → ℝ) :
    createOp u ψ ξ - annihilateOp u ψ ξ =
      -Complex.I * ((Real.sqrt 2 : ℝ) : ℂ) * momFieldOp u ψ ξ := by
  have hne : Complex.I * ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr two_pos).ne')
  rw [momFieldOp_def, neg_mul, neg_mul, ← mul_assoc (Complex.I * _),
    mul_inv_cancel₀ hne, one_mul, neg_sub]

/-! ### 2. Integrated Weyl CCR and unitary Weyl operators on `BosonFockSpace n` -/

@[simp]
theorem weylOp_zero (ψ : (Fin n → ℝ) → ℂ) : weylOp (0 : Fin n → ℂ) ψ = ψ := by
  ext ξ
  simp [weylOp_def]

/-- The Weyl canonical commutation relation in integrated form:
$W(\mathbf{u}_1) W(\mathbf{u}_2) = e^{-i\,\omega(\mathbf{u}_1, \mathbf{u}_2)}
W(\mathbf{u}_1 + \mathbf{u}_2)$ (Eq. 2.14). -/
theorem weylOp_comp (u₁ u₂ : Fin n → ℂ) (ψ : (Fin n → ℝ) → ℂ) (ξ : Fin n → ℝ) :
    weylOp u₁ (weylOp u₂ ψ) ξ =
      Complex.exp (-Complex.I * (symplecticForm u₁ u₂ : ℂ)) * weylOp (u₁ + u₂) ψ ξ := by
  have hshift :
      (fun k ↦ ξ k - Real.sqrt 2 * (u₁ k).re - Real.sqrt 2 * (u₂ k).re) =
        fun k ↦ ξ k - Real.sqrt 2 * (u₁ k + u₂ k).re := by
    ext k
    simp only [Complex.add_re]
    ring
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hphase :
      (Real.sqrt 2 * ∑ k : Fin n, (u₁ k).im * ξ k - ∑ k : Fin n, (u₁ k).re * (u₁ k).im) +
          (Real.sqrt 2 * ∑ k : Fin n, (u₂ k).im * (ξ k - Real.sqrt 2 * (u₁ k).re) -
            ∑ k : Fin n, (u₂ k).re * (u₂ k).im) =
        -symplecticForm u₁ u₂ +
          (Real.sqrt 2 * ∑ k : Fin n, ((u₁ k).im + (u₂ k).im) * ξ k -
            ∑ k : Fin n, ((u₁ k).re + (u₂ k).re) * ((u₁ k).im + (u₂ k).im)) := by
    rw [symplecticForm_eq_sum]
    have hmul :
        Real.sqrt 2 * ∑ k : Fin n, (u₂ k).im * (ξ k - Real.sqrt 2 * (u₁ k).re) =
          Real.sqrt 2 * ∑ k : Fin n, (u₂ k).im * ξ k -
            2 * ∑ k : Fin n, (u₁ k).re * (u₂ k).im := by
      calc
        Real.sqrt 2 * ∑ k : Fin n, (u₂ k).im * (ξ k - Real.sqrt 2 * (u₁ k).re)
          = Real.sqrt 2 * ∑ k : Fin n, (u₂ k).im * ξ k -
              (Real.sqrt 2 * Real.sqrt 2) * ∑ k : Fin n, (u₁ k).re * (u₂ k).im := by
            simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            ring
        _ = Real.sqrt 2 * ∑ k : Fin n, (u₂ k).im * ξ k -
              2 * ∑ k : Fin n, (u₁ k).re * (u₂ k).im := by rw [hsq]
    rw [hmul]
    simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  simp only [weylOp_def, Pi.add_apply, hshift, ← mul_assoc, ← Complex.exp_add, Complex.add_re,
    Complex.add_im]
  congr 2
  have hcast := congrArg (fun r : ℝ ↦ Complex.I * (r : ℂ)) hphase
  simpa [mul_add, neg_mul] using hcast

theorem weylOp_smul_comp_smul (t s : ℝ) (u : Fin n → ℂ) (ψ : (Fin n → ℝ) → ℂ) :
    weylOp (t • u) (weylOp (s • u) ψ) = weylOp ((t + s) • u) ψ := by
  ext ξ
  rw [weylOp_comp, symplecticForm_smul_left, symplecticForm_smul_right, symplecticForm_self,
    mul_zero, mul_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, add_smul]

@[simp]
theorem weylOp_neg_comp (u : Fin n → ℂ) (ψ : (Fin n → ℝ) → ℂ) :
    weylOp (-u) (weylOp u ψ) = ψ := by
  simpa using weylOp_smul_comp_smul (-1 : ℝ) (1 : ℝ) u ψ

@[simp]
theorem weylOp_comp_neg (u : Fin n → ℂ) (ψ : (Fin n → ℝ) → ℂ) :
    weylOp u (weylOp (-u) ψ) = ψ := by
  simpa using weylOp_smul_comp_smul (1 : ℝ) (-1 : ℝ) u ψ

private theorem measurePreserving_weylShift (u : Fin n → ℂ) :
    MeasurePreserving (fun ξ : Fin n → ℝ ↦ fun k ↦ ξ k - Real.sqrt 2 * (u k).re)
      (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ))
      (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)) :=
  MeasureTheory.measurePreserving_pi (fun _ : Fin n ↦ (volume : Measure ℝ))
    (fun _ : Fin n ↦ (volume : Measure ℝ))
    (f := fun k x ↦ x - Real.sqrt 2 * (u k).re)
    fun k ↦ MeasureTheory.measurePreserving_sub_right volume (Real.sqrt 2 * (u k).re)

private theorem aesm_weylOp (u : Fin n → ℂ) (ψ : BosonFockSpace n) :
    AEStronglyMeasurable (weylOp u ψ)
      (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)) := by
  let T : (Fin n → ℝ) → (Fin n → ℝ) := fun ξ k ↦ ξ k - Real.sqrt 2 * (u k).re
  let φ : (Fin n → ℝ) → ℂ := fun ξ ↦
    Complex.exp (Complex.I * ((Real.sqrt 2 * ∑ k : Fin n, (u k).im * ξ k -
      ∑ k : Fin n, (u k).re * (u k).im : ℝ) : ℂ))
  have hT := measurePreserving_weylShift u
  have hcont : Continuous φ := by fun_prop
  rw [show weylOp u ψ = fun ξ ↦ φ ξ * ψ (T ξ) from funext fun ξ ↦ weylOp_def u ψ ξ]
  exact hcont.aestronglyMeasurable.mul
    ((Lp.aestronglyMeasurable ψ).comp_quasiMeasurePreserving hT.quasiMeasurePreserving)

private theorem eLpNorm_weylOp (u : Fin n → ℂ) (ψ : BosonFockSpace n) :
    eLpNorm (weylOp u ψ) 2 (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)) =
      eLpNorm ψ 2 (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)) := by
  let T : (Fin n → ℝ) → (Fin n → ℝ) := fun ξ k ↦ ξ k - Real.sqrt 2 * (u k).re
  let φ : (Fin n → ℝ) → ℂ := fun ξ ↦
    Complex.exp (Complex.I * ((Real.sqrt 2 * ∑ k : Fin n, (u k).im * ξ k -
      ∑ k : Fin n, (u k).re * (u k).im : ℝ) : ℂ))
  have hT := measurePreserving_weylShift u
  have hnorm (ξ : Fin n → ℝ) : ‖weylOp u ψ ξ‖ = ‖ψ (T ξ)‖ := by
    have hφ1 : ‖φ ξ‖ = 1 := by
      simpa [φ, mul_comm] using
        Complex.norm_exp_ofReal_mul_I (Real.sqrt 2 * ∑ k : Fin n, (u k).im * ξ k -
          ∑ k : Fin n, (u k).re * (u k).im)
    rw [weylOp_def, norm_mul, hφ1, one_mul]
  rw [eLpNorm_congr_norm_ae (aesm_weylOp u ψ)
      ((Lp.aestronglyMeasurable ψ).comp_quasiMeasurePreserving hT.quasiMeasurePreserving)
      (Filter.Eventually.of_forall hnorm),
    ← eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable ψ) hT]

private theorem memLp_weylOp (u : Fin n → ℂ) (ψ : BosonFockSpace n) :
    MemLp (weylOp u ψ) 2 (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)) := by
  rw [memLp_iff, eLpNorm_weylOp u ψ]
  exact (Lp.memLp ψ).eLpNorm_lt_top

private def weylLinearIsometry (u : Fin n → ℂ) :
    BosonFockSpace n →ₗᵢ[ℂ] BosonFockSpace n where
  toFun ψ := (memLp_weylOp u ψ).toLp (weylOp u ψ)
  map_add' ψ₁ ψ₂ := by
    rw [Lp.ext_iff]
    have hT := (measurePreserving_weylShift u).quasiMeasurePreserving.tendsto_ae.eventually
      (Lp.coeFn_add ψ₁ ψ₂)
    filter_upwards [(memLp_weylOp u (ψ₁ + ψ₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_weylOp u ψ₁).toLp (weylOp u ψ₁))
        ((memLp_weylOp u ψ₂).toLp (weylOp u ψ₂)),
      (memLp_weylOp u ψ₁).coeFn_toLp, (memLp_weylOp u ψ₂).coeFn_toLp, hT]
      with ξ h12 hadd h1 h2 hψ
    rw [h12, hadd, Pi.add_apply, h1, h2]
    simp only [weylOp_def] at hψ ⊢
    rw [hψ, Pi.add_apply, mul_add]
  map_smul' c ψ := by
    rw [Lp.ext_iff]
    have hT := (measurePreserving_weylShift u).quasiMeasurePreserving.tendsto_ae.eventually
      (Lp.coeFn_smul c ψ)
    filter_upwards [(memLp_weylOp u (c • ψ)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_weylOp u ψ).toLp (weylOp u ψ)),
      (memLp_weylOp u ψ).coeFn_toLp, hT] with ξ hcs hsmul h1 hψ
    rw [hcs, RingHom.id_apply, hsmul, Pi.smul_apply, h1, smul_eq_mul]
    simp only [weylOp_def] at hψ ⊢
    rw [hψ, Pi.smul_apply, smul_eq_mul]
    ring
  norm_map' ψ := by
    change ‖(memLp_weylOp u ψ).toLp (weylOp u ψ)‖ = ‖ψ‖
    rw [Lp.norm_toLp, eLpNorm_weylOp, ← Lp.norm_def]

/-- The unitary Weyl displacement operator $W(\mathbf{u}) = e^{a^\dagger(\mathbf{u}) -
a(\mathbf{u})}$ acting on `BosonFockSpace n` ($L^2(\mathbb{R}^n)$) (Section 2, Eq. 2.1, 2.8,
2.14). -/
def weylUnitary (u : Fin n → ℂ) : BosonFockSpace n ≃ₗᵢ[ℂ] BosonFockSpace n :=
  LinearIsometryEquiv.ofLinearIsometry (weylLinearIsometry u)
    (weylLinearIsometry (-u)).toLinearMap
    (by
      ext ψ
      have hT := (measurePreserving_weylShift u).quasiMeasurePreserving.tendsto_ae.eventually
        (memLp_weylOp (-u) ψ).coeFn_toLp
      filter_upwards [(memLp_weylOp u (weylLinearIsometry (-u) ψ)).coeFn_toLp, hT] with ξ h1 h2
      change ⇑(weylLinearIsometry u (weylLinearIsometry (-u) ψ)) ξ = ⇑ψ ξ
      rw [show weylLinearIsometry u (weylLinearIsometry (-u) ψ) =
        (memLp_weylOp u (weylLinearIsometry (-u) ψ)).toLp
          (weylOp u (weylLinearIsometry (-u) ψ)) from rfl, h1]
      simp only [weylLinearIsometry, LinearIsometry.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk] at h2 ⊢
      rw [weylOp_def, h2, ← weylOp_def]
      exact congrFun (weylOp_comp_neg u ψ) ξ)
    (by
      ext ψ
      have hT := (measurePreserving_weylShift (-u)).quasiMeasurePreserving.tendsto_ae.eventually
        (memLp_weylOp u ψ).coeFn_toLp
      filter_upwards [(memLp_weylOp (-u) (weylLinearIsometry u ψ)).coeFn_toLp, hT] with ξ h1 h2
      change ⇑(weylLinearIsometry (-u) (weylLinearIsometry u ψ)) ξ = ⇑ψ ξ
      rw [show weylLinearIsometry (-u) (weylLinearIsometry u ψ) =
        (memLp_weylOp (-u) (weylLinearIsometry u ψ)).toLp
          (weylOp (-u) (weylLinearIsometry u ψ)) from rfl, h1]
      simp only [weylLinearIsometry, LinearIsometry.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk] at h2 ⊢
      rw [weylOp_def, h2, ← weylOp_def]
      exact congrFun (weylOp_neg_comp u ψ) ξ)

theorem coeFn_weylUnitary (u : Fin n → ℂ) (ψ : BosonFockSpace n) :
    ⇑(weylUnitary u ψ) =ᵐ[Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)] weylOp u ψ :=
  (memLp_weylOp u ψ).coeFn_toLp

@[simp]
theorem weylUnitary_zero (ψ : BosonFockSpace n) : weylUnitary 0 ψ = ψ := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_weylUnitary 0 ψ] with ξ hξ
  rw [hξ, weylOp_zero]

@[simp]
theorem weylUnitary_symm (u : Fin n → ℂ) : (weylUnitary u).symm = weylUnitary (-u) := by
  ext ψ
  rfl

theorem adjoint_weylUnitary (u : Fin n → ℂ) :
    ContinuousLinearMap.adjoint (weylUnitary u).toLinearIsometry.toContinuousLinearMap =
      (weylUnitary (-u)).toLinearIsometry.toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun ψ ↦ ext_inner_right ℂ fun φ ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  change ⟪ψ, (weylUnitary u) φ⟫_ℂ = ⟪(weylUnitary (-u)) ψ, φ⟫_ℂ
  calc
    ⟪ψ, (weylUnitary u) φ⟫_ℂ
      = ⟪(weylUnitary u) ((weylUnitary (-u)) ψ), (weylUnitary u) φ⟫_ℂ := by
          rw [← weylUnitary_symm u, LinearIsometryEquiv.apply_symm_apply]
    _ = ⟪(weylUnitary (-u)) ψ, φ⟫_ℂ :=
          (weylUnitary u).inner_map_map _ _

theorem weylUnitary_comp (u₁ u₂ : Fin n → ℂ) (ψ : BosonFockSpace n) :
    weylUnitary u₁ (weylUnitary u₂ ψ) =
      Complex.exp (-Complex.I * (symplecticForm u₁ u₂ : ℂ)) • weylUnitary (u₁ + u₂) ψ := by
  rw [Lp.ext_iff]
  have hT := (measurePreserving_weylShift u₁).quasiMeasurePreserving.tendsto_ae.eventually
    (coeFn_weylUnitary u₂ ψ)
  filter_upwards [coeFn_weylUnitary u₁ (weylUnitary u₂ ψ),
    Lp.coeFn_smul (Complex.exp (-Complex.I * (symplecticForm u₁ u₂ : ℂ)))
      (weylUnitary (u₁ + u₂) ψ),
    coeFn_weylUnitary (u₁ + u₂) ψ, hT] with ξ h12 hsmul hadd h2
  rw [h12, hsmul, Pi.smul_apply, hadd, smul_eq_mul]
  calc
    weylOp u₁ (weylUnitary u₂ ψ) ξ = weylOp u₁ (weylOp u₂ ψ) ξ := by
      rw [weylOp_def, h2, ← weylOp_def]
    _ = Complex.exp (-Complex.I * (symplecticForm u₁ u₂ : ℂ)) * weylOp (u₁ + u₂) ψ ξ :=
      weylOp_comp u₁ u₂ ψ ξ

/-- Strong continuity of the Weyl displacement operators $\mathbf{u} \mapsto W(\mathbf{u})\psi$
on `BosonFockSpace n` (Section 2, Eq. 2.14, line 148). -/
theorem continuous_weylUnitary (ψ : BosonFockSpace n) :
    Continuous (fun u : Fin n → ℂ ↦ weylUnitary u ψ) := by
  let μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)
  have hzero : Tendsto (fun h : Fin n → ℂ ↦ weylUnitary h ψ) (𝓝 0) (𝓝 ψ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hshift :
        Tendsto (fun h : Fin n → ℂ ↦
          eLpNorm (fun ξ ↦ ψ (fun k ↦ ξ k - Real.sqrt 2 * (h k).re) - ψ ξ) 2 μ)
          (𝓝 0) (𝓝 0) := by
      have hsub : Tendsto (fun h : Fin n → ℂ ↦ fun k : Fin n ↦ -Real.sqrt 2 * (h k).re)
          (𝓝 0) (𝓝 0) := by
        rw [tendsto_pi_nhds]
        intro k
        have hk : Continuous (fun h : Fin n → ℂ ↦ -Real.sqrt 2 * (h k).re) := by fun_prop
        simpa using hk.tendsto 0
      have hadd := (MeasureTheory.MemLp.tendsto_eLpNorm_comp_add_sub (Lp.memLp ψ)
        (by norm_num) (by norm_num)).comp hsub
      refine hadd.congr fun h ↦ ?_
      change eLpNorm (fun x ↦ ψ (x + fun k ↦ -Real.sqrt 2 * (h k).re) - ψ x) 2 μ =
        eLpNorm (fun ξ ↦ ψ (fun k ↦ ξ k - Real.sqrt 2 * (h k).re) - ψ ξ) 2 μ
      congr 1
      ext ξ
      congr 1
      exact congrArg (⇑ψ) (funext fun k ↦ by simp [sub_eq_add_neg, neg_mul])
    have hphase :
        Tendsto (fun h : Fin n → ℂ ↦
          ∫ ξ : Fin n → ℝ,
            ‖(Complex.exp (Complex.I * ((Real.sqrt 2 * ∑ k : Fin n, (h k).im * ξ k -
              ∑ k : Fin n, (h k).re * (h k).im : ℝ) : ℂ)) - 1) * ψ ξ‖ ^ 2 ∂μ)
          (𝓝 0) (𝓝 0) := by
      have hint : Integrable (fun ξ : Fin n → ℝ ↦ 4 * ‖ψ ξ‖ ^ 2) μ :=
        (Lp.memLp ψ).norm.integrable_sq.const_mul 4
      let F : (Fin n → ℂ) → (Fin n → ℝ) → ℝ := fun h ξ ↦
        ‖(Complex.exp (Complex.I * ((Real.sqrt 2 * ∑ k : Fin n, (h k).im * ξ k -
          ∑ k : Fin n, (h k).re * (h k).im : ℝ) : ℂ)) - 1) * ψ ξ‖ ^ 2
      have hdom := tendsto_integral_filter_of_dominated_convergence (μ := μ)
        (l := 𝓝 (0 : Fin n → ℂ)) (F := F)
        (f := fun _ ↦ (0 : ℝ)) (bound := fun ξ : Fin n → ℝ ↦ 4 * ‖ψ ξ‖ ^ 2)
        ?_ ?_ hint ?_
      · simpa [F] using hdom
      · refine Filter.Eventually.of_forall fun h ↦ ?_
        have hcont : Continuous (fun ξ : Fin n → ℝ ↦
            Complex.exp (Complex.I * ((Real.sqrt 2 * ∑ k : Fin n, (h k).im * ξ k -
              ∑ k : Fin n, (h k).re * (h k).im : ℝ) : ℂ)) - 1) := by fun_prop
        exact (hcont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable ψ)).norm.pow 2
      · refine Filter.Eventually.of_forall fun h ↦ ?_
        filter_upwards with ξ
        dsimp only [F]
        rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul]
        have h1 : ‖Complex.exp (Complex.I * ((Real.sqrt 2 * ∑ k : Fin n, (h k).im * ξ k -
            ∑ k : Fin n, (h k).re * (h k).im : ℝ) : ℂ)) - 1‖ ≤ 2 := by
          calc ‖Complex.exp _ - 1‖
            ≤ ‖Complex.exp (Complex.I * ((Real.sqrt 2 * ∑ k : Fin n, (h k).im * ξ k -
                ∑ k : Fin n, (h k).re * (h k).im : ℝ) : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
            _ = 1 + 1 := by
                rw [mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, norm_one]
            _ = 2 := by norm_num
        calc (‖Complex.exp _ - 1‖ * ‖ψ ξ‖) ^ 2
          ≤ (2 * ‖ψ ξ‖) ^ 2 := by gcongr
          _ = 4 * ‖ψ ξ‖ ^ 2 := by ring
      · filter_upwards with ξ
        have hc : Continuous (fun h : Fin n → ℂ ↦ F h ξ) := by
          dsimp only [F]
          fun_prop
        simpa [F] using hc.tendsto 0
    have hsplit : Tendsto (fun h : Fin n → ℂ ↦
        (eLpNorm (fun ξ ↦ ψ (fun k ↦ ξ k - Real.sqrt 2 * (h k).re) - ψ ξ) 2 μ).toReal +
          Real.sqrt (∫ ξ : Fin n → ℝ,
            ‖(Complex.exp (Complex.I * ((Real.sqrt 2 * ∑ k : Fin n, (h k).im * ξ k -
              ∑ k : Fin n, (h k).re * (h k).im : ℝ) : ℂ)) - 1) * ψ ξ‖ ^ 2 ∂μ))
        (𝓝 0) (𝓝 0) := by
      have h1 : Tendsto (fun h : Fin n → ℂ ↦
          (eLpNorm (fun ξ ↦ ψ (fun k ↦ ξ k - Real.sqrt 2 * (h k).re) - ψ ξ) 2 μ).toReal)
          (𝓝 0) (𝓝 0) := by
        simpa [Function.comp_def] using
          (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hshift
      have h2 := (Real.continuous_sqrt.tendsto 0).comp hphase
      simpa using h1.add h2
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun h ↦ ?_) hsplit
    let φ : (Fin n → ℝ) → ℂ := fun ξ ↦
      Complex.exp (Complex.I * ((Real.sqrt 2 * ∑ k : Fin n, (h k).im * ξ k -
        ∑ k : Fin n, (h k).re * (h k).im : ℝ) : ℂ))
    have hφ1 (ξ : Fin n → ℝ) : ‖φ ξ‖ = 1 := by
      simpa [φ, mul_comm] using
        Complex.norm_exp_ofReal_mul_I (Real.sqrt 2 * ∑ k : Fin n, (h k).im * ξ k -
          ∑ k : Fin n, (h k).re * (h k).im)
    have hmem1 : MemLp (fun ξ ↦ φ ξ * ψ (fun k ↦ ξ k - Real.sqrt 2 * (h k).re) - φ ξ * ψ ξ)
        2 μ := by
      have hm1 : MemLp (fun ξ ↦ φ ξ * ψ (fun k ↦ ξ k - Real.sqrt 2 * (h k).re)) 2 μ := by
        have hm := memLp_weylOp h ψ
        rwa [show weylOp h ψ = fun ξ ↦ φ ξ * ψ (fun k ↦ ξ k - Real.sqrt 2 * (h k).re)
          from funext fun ξ ↦ weylOp_def h ψ ξ] at hm
      have hm2 : MemLp (fun ξ ↦ φ ξ * ψ ξ) 2 μ := by
        have hφm : AEStronglyMeasurable φ μ :=
          (by fun_prop : Continuous φ).aestronglyMeasurable
        exact (Lp.memLp ψ).of_le_mul (c := 1) (hφm.mul (Lp.aestronglyMeasurable ψ))
          (Filter.Eventually.of_forall fun ξ ↦ by rw [norm_mul, hφ1, one_mul])
      exact hm1.sub hm2
    have hmem2 : MemLp (fun ξ ↦ (φ ξ - 1) * ψ ξ) 2 μ := by
      have hcont : Continuous (fun ξ ↦ φ ξ - 1) := by fun_prop
      exact (Lp.memLp ψ).of_le_mul (c := 2)
        (hcont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable ψ))
        (Filter.Eventually.of_forall fun ξ ↦ by
          rw [norm_mul]
          have h2 : ‖φ ξ - 1‖ ≤ 2 := by
            calc ‖φ ξ - 1‖ ≤ ‖φ ξ‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
              _ = 2 := by rw [hφ1, norm_one]; norm_num
          exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
    let v₁ : BosonFockSpace n :=
      hmem1.toLp (fun ξ ↦ φ ξ * ψ (fun k ↦ ξ k - Real.sqrt 2 * (h k).re) - φ ξ * ψ ξ)
    let v₂ : BosonFockSpace n := hmem2.toLp (fun ξ ↦ (φ ξ - 1) * ψ ξ)
    have hv : weylUnitary h ψ - ψ = v₁ + v₂ := by
      rw [Lp.ext_iff]
      filter_upwards [Lp.coeFn_sub (weylUnitary h ψ) ψ, coeFn_weylUnitary h ψ,
        Lp.coeFn_add v₁ v₂, hmem1.coeFn_toLp, hmem2.coeFn_toLp] with ξ hsub hco hadd hv1 hv2
      rw [hsub, Pi.sub_apply, hco, weylOp_def, hadd, Pi.add_apply, hv1, hv2]
      change φ ξ * ψ (fun k ↦ ξ k - Real.sqrt 2 * (h k).re) - ψ ξ = _
      ring
    have hv1_norm :
        ‖v₁‖ = (eLpNorm (fun ξ ↦ ψ (fun k ↦ ξ k - Real.sqrt 2 * (h k).re) - ψ ξ) 2 μ).toReal := by
      rw [Lp.norm_toLp]
      congr 1
      have hdiff_aesm : AEStronglyMeasurable
          (fun ξ ↦ ψ (fun k ↦ ξ k - Real.sqrt 2 * (h k).re) - ψ ξ) μ :=
        ((Lp.aestronglyMeasurable ψ).comp_quasiMeasurePreserving
          (measurePreserving_weylShift h).quasiMeasurePreserving).sub (Lp.aestronglyMeasurable ψ)
      refine eLpNorm_congr_norm_ae hmem1.aestronglyMeasurable hdiff_aesm
        (Filter.Eventually.of_forall fun ξ ↦ ?_)
      have hmul : φ ξ * ψ (fun k ↦ ξ k - Real.sqrt 2 * (h k).re) - φ ξ * ψ ξ =
          φ ξ * (ψ (fun k ↦ ξ k - Real.sqrt 2 * (h k).re) - ψ ξ) := by ring
      rw [hmul, norm_mul, hφ1, one_mul]
    have hv2_norm :
        ‖v₂‖ = Real.sqrt (∫ ξ : Fin n → ℝ, ‖(φ ξ - 1) * ψ ξ‖ ^ 2 ∂μ) := by
      have hsq : ‖v₂‖ ^ 2 = ∫ ξ : Fin n → ℝ, ‖(φ ξ - 1) * ψ ξ‖ ^ 2 ∂μ := by
        have hre : ‖v₂‖ ^ 2 = RCLike.re (⟪v₂, v₂⟫_ℂ) := (inner_self_eq_norm_sq v₂).symm
        rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner v₂ v₂)]
        refine integral_congr_ae ?_
        filter_upwards [hmem2.coeFn_toLp] with ξ hξ
        rw [hξ, inner_self_eq_norm_sq]
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    calc ‖weylUnitary h ψ - ψ‖ = ‖v₁ + v₂‖ := by rw [hv]
      _ ≤ ‖v₁‖ + ‖v₂‖ := norm_add_le _ _
      _ = _ := by rw [hv1_norm, hv2_norm]
  rw [continuous_iff_continuousAt]
  intro u₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hcomp (u : Fin n → ℂ) :
      weylUnitary u ψ - weylUnitary u₀ ψ =
        weylUnitary u₀ (Complex.exp (Complex.I * (symplecticForm u₀ (u - u₀) : ℂ)) •
          weylUnitary (u - u₀) ψ - ψ) := by
    have hsum : u₀ + (u - u₀) = u := by abel
    rw [map_sub, map_smul, weylUnitary_comp, hsum, smul_smul, ← Complex.exp_add]
    have hadd : Complex.I * (symplecticForm u₀ (u - u₀) : ℂ) +
        -Complex.I * (symplecticForm u₀ (u - u₀) : ℂ) = 0 := by ring
    rw [hadd, Complex.exp_zero, one_smul]
  have hnorm_eq (u : Fin n → ℂ) :
      ‖weylUnitary u ψ - weylUnitary u₀ ψ‖ =
        ‖Complex.exp (Complex.I * (symplecticForm u₀ (u - u₀) : ℂ)) •
          weylUnitary (u - u₀) ψ - ψ‖ := by
    rw [hcomp, (weylUnitary u₀).norm_map]
  simp_rw [hnorm_eq]
  have hsub_zero : Tendsto (fun u : Fin n → ℂ ↦ u - u₀) (𝓝 u₀) (𝓝 0) := by
    have hc : Continuous (fun u : Fin n → ℂ ↦ u - u₀) := by fun_prop
    simpa using hc.tendsto u₀
  have h1 : Tendsto (fun u : Fin n → ℂ ↦
      Complex.exp (Complex.I * (symplecticForm u₀ (u - u₀) : ℂ))) (𝓝 u₀) (𝓝 1) := by
    have hsymp : Continuous (fun h : Fin n → ℂ ↦ symplecticForm u₀ h) := by
      simp_rw [symplecticForm_eq_sum]
      fun_prop
    have hcexp : Continuous (fun h : Fin n → ℂ ↦
        Complex.exp (Complex.I * (symplecticForm u₀ h : ℂ))) := by fun_prop
    simpa [Function.comp_def, symplecticForm_eq_sum] using (hcexp.tendsto 0).comp hsub_zero
  have h2 : Tendsto (fun u : Fin n → ℂ ↦
      Complex.exp (Complex.I * (symplecticForm u₀ (u - u₀) : ℂ)) •
        weylUnitary (u - u₀) ψ - ψ) (𝓝 u₀) (𝓝 ((1 : ℂ) • ψ - ψ)) :=
    (h1.smul (hzero.comp hsub_zero)).sub tendsto_const_nhds
  have h3 := h2.norm
  simpa using h3

end Papers.arxiv_2102_06708
