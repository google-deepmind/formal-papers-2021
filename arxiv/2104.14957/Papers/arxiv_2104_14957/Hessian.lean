module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lena Sembach, Jan Pablo Burgard, Volker H.
   Schulz, "A Riemannian Newton Trust-Region Method for Fitting Gaussian Mixture Models",
   arXiv:2104.14957 (v2), https://arxiv.org/abs/2104.14957, DOI:
   https://doi.org/10.1007/s11222-021-10071-1. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_14957.MetricAndGradient

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Explicit Riemannian Hessian Formulas and Self-Adjointness for GMM Fitting

Establishes Theorem 4 of Sembach, Burgard, and Schulz (2021): the
closed-form Riemannian Hessian operators `riemHessReformulated`, `riemHessPen`, and
`riemHessPenalized` preserve the tangent bundle $T_\theta \mathcal{M}$, coincide with the
Levi-Civita covariant derivative of the corresponding Riemannian gradients on
$\mathcal{M} = (\mathbb{P}^{d+1})^K \times \mathbb{R}^{K-1}$, and are symmetric with respect to
the Riemannian inner product `riemInner`.

## Main declarations

- **Tangent-space invariance**: `isTangentVec_riemHessReformulated`, `isTangentVec_riemHessPen`,
  `isTangentVec_riemHessPenalized`.
- **Levi-Civita Hessian formulas (Theorem 4)**: `riemHessReformulated_eq_leviCivita`,
  `riemHessPen_eq_leviCivita`, `riemHessPenalized_eq_leviCivita`.
- **Symmetry of the Riemannian Hessian**: `riemInner_riemHessReformulated_symm`,
  `riemInner_riemHessPen_symm`, `riemInner_riemHessPenalized_symm`.

## Source correspondence

- `Chapters/RiemSetting_GMM.tex`:
  - Theorem 4 (`\label{Lemma:Hess}`, eqs. (18)–(20), lines 324–421):
    `riemHessReformulated_eq_leviCivita`, `riemHessPen_eq_leviCivita`,
    `riemHessPenalized_eq_leviCivita`, `riemInner_riemHessPenalized_symm`.

## Formalization Notes

- In `RiemSetting_GMM.tex` (`\label{Lemma:Hess}`, eqs. (19)–(20), lines 350–351), the displayed
  penalty Hessian formulas carry positive signs (`+\beta/4` and `+K\zeta`) rather than negative
  signs; `riemHessPen_eq_leviCivita` establishes the corrected negative-sign formulas and
  `Papers/arxiv_2104_14957/Errata.lean` provides a counterexample to the literal displayed signs.
-/

@[expose] public section

noncomputable section

open Matrix Finset
open scoped Matrix.Norms.Operator

namespace Papers.arxiv_2104_14957

/-! ### Local Matrix Symmetry and Responsibility Derivatives -/

section HessianHelpers

private lemma isSymm_of_posDef {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    S.IsSymm := by
  simpa [IsSymm, IsHermitian, conjTranspose_eq_transpose_of_trivial] using hS.1

private lemma isSymm_inv_of_posDef {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    S⁻¹.IsSymm := by
  rw [IsSymm, transpose_nonsing_inv, (isSymm_of_posDef hS).eq]

private lemma differentiableAt_responsibility {d K m : ℕ} (hK : 1 ≤ K)
    (x : Fin m → EuclideanSpace ℝ (Fin d))
    {S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : IsReformulatedParam S)
    (η : Fin (K - 1) → ℝ) (i : Fin m) (l : Fin K) :
    DifferentiableAt ℝ
      (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
        responsibility x p.1 p.2 i l) (S, η) := by
  have : NeZero K := ⟨by omega⟩
  have hden : DifferentiableAt ℝ
      (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
        ∑ j : Fin K, compDensity x p.1 p.2 i j) (S, η) :=
    DifferentiableAt.fun_sum fun j _ ↦ differentiableAt_compDensity hK x hS η i j
  have hpos : (∑ j : Fin K, compDensity x S η i j) ≠ 0 :=
    (Finset.sum_pos (fun j _ ↦ compDensity_pos x hS η i j) Finset.univ_nonempty).ne'
  exact DifferentiableAt.mul (differentiableAt_compDensity hK x hS η i l)
    (((hasDerivAt_inv hpos).comp_hasFDerivAt (S, η) hden.hasFDerivAt).differentiableAt)

private lemma fderiv_responsibility_apply {d K m : ℕ} (hK : 1 ≤ K)
    (x : Fin m → EuclideanSpace ℝ (Fin d))
    {S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : IsReformulatedParam S)
    (η : Fin (K - 1) → ℝ) (i : Fin m) (l : Fin K)
    (ξS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (ξη : Fin (K - 1) → ℝ) :
    fderiv ℝ
      (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
        responsibility x p.1 p.2 i l) (S, η) (ξS, ξη) =
      (1 / 2 : ℝ) * responsibility x S η i l *
        (hessCoeffA (augObs (x i)) S ξS ξη l -
          ∑ j : Fin K, responsibility x S η i j * hessCoeffA (augObs (x i)) S ξS ξη j) := by
  have : NeZero K := ⟨by omega⟩
  have hnum : HasFDerivAt
      (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
        compDensity x p.1 p.2 i l)
      (fderiv ℝ (fun p ↦ compDensity x p.1 p.2 i l) (S, η)) (S, η) :=
    (differentiableAt_compDensity hK x hS η i l).hasFDerivAt
  have hden : HasFDerivAt
      (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
        ∑ j : Fin K, compDensity x p.1 p.2 i j)
      (∑ j ∈ (Finset.univ : Finset (Fin K)),
        fderiv ℝ (fun p ↦ compDensity x p.1 p.2 i j) (S, η)) (S, η) :=
    HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
      (differentiableAt_compDensity hK x hS η i j).hasFDerivAt
  have hden_pos : 0 < ∑ j : Fin K, compDensity x S η i j :=
    Finset.sum_pos (fun j _ ↦ compDensity_pos x hS η i j) Finset.univ_nonempty
  have hdiv := HasFDerivAt.mul hnum
    ((hasDerivAt_inv hden_pos.ne').comp_hasFDerivAt (S, η) hden)
  have hresp :
      (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
        responsibility x p.1 p.2 i l) =
      fun p ↦ compDensity x p.1 p.2 i l * (∑ j : Fin K, compDensity x p.1 p.2 i j)⁻¹ :=
    funext fun p ↦ div_eq_mul_inv _ _
  rw [hresp]; erw [DFunLike.congr_fun hdiv.fderiv (ξS, ξη)]
  set D := ∑ j : Fin K, compDensity x S η i j
  set c := ∑ k : Fin K, softmaxWeight η k * fullEta ξη k
  simp only [add_apply, smul_apply, Function.comp_apply, smul_eq_mul]
  refine Eq.trans (congrArg₂ (fun a b ↦ compDensity x S η i l * a + b)
    (x' := -(D ^ 2)⁻¹ *
      ∑ j : Fin K, fderiv ℝ (fun p ↦ compDensity x p.1 p.2 i j) (S, η) (ξS, ξη))
    ?_ rfl) ?_
  · change -(D ^ 2)⁻¹ *
      ((∑ j : Fin K, fderiv ℝ (fun p ↦ compDensity x p.1 p.2 i j) (S, η)).toLinearMap)
        (ξS, ξη) =
      -(D ^ 2)⁻¹ * ∑ j : Fin K, fderiv ℝ (fun p ↦ compDensity x p.1 p.2 i j) (S, η) (ξS, ξη)
    rw [ContinuousLinearMap.toLinearMap_sum, LinearMap.sum_apply]
    rfl
  change compDensity x S η i l * (-(D ^ 2)⁻¹ * ∑ j : Fin K,
      fderiv ℝ (fun p ↦ compDensity x p.1 p.2 i j) (S, η) (ξS, ξη)) +
    D⁻¹ * fderiv ℝ (fun p ↦ compDensity x p.1 p.2 i l) (S, η) (ξS, ξη) =
    (1 / 2 : ℝ) * (compDensity x S η i l / D) *
      (hessCoeffA (augObs (x i)) S ξS ξη l -
        ∑ j : Fin K, (compDensity x S η i j / D) * hessCoeffA (augObs (x i)) S ξS ξη j)
  simp only [fderiv_compDensity_apply hK x hS]
  have hsum_split :
      (∑ j : Fin K, compDensity x S η i j *
        ((1 / 2 : ℝ) * hessCoeffA (augObs (x i)) S ξS ξη j - c)) =
      D * ((1 / 2 : ℝ) * ∑ j : Fin K, (compDensity x S η i j / D) *
        hessCoeffA (augObs (x i)) S ξS ξη j - c) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hD : D ≠ 0 := hden_pos.ne'
    calc compDensity x S η i j * ((1 / 2 : ℝ) * hessCoeffA (augObs (x i)) S ξS ξη j)
        = (1 / 2 : ℝ) * ((D * (compDensity x S η i j / D)) *
            hessCoeffA (augObs (x i)) S ξS ξη j) := by rw [mul_div_cancel₀ _ hD]; ring
      _ = D * ((1 / 2 : ℝ) * ((compDensity x S η i j / D) *
            hessCoeffA (augObs (x i)) S ξS ξη j)) := by ring
  rw [hsum_split]; field_simp [hden_pos.ne']; ring

end HessianHelpers

/-! ### Theorem 4: Riemannian Hessian Formulas and Symmetry -/

section RiemannianHessian

private lemma isSymm_hessTermC {d : ℕ} (y : Fin (d + 1) → ℝ)
    {S ξ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : S.PosDef) (hξ : ξ.IsSymm) :
    (hessTermC y S ξ).IsSymm := by
  rw [IsSymm]; have hSinv : S⁻¹ᵀ = S⁻¹ := (isSymm_inv_of_posDef hS).eq
  simp only [hessTermC_def, transpose_add, transpose_mul, transpose_vecMulVec, hSinv, hξ.eq,
    mul_assoc, add_comm]

/-- The Riemannian Hessian action $\mathrm{Hess}(\hat{\mathcal{L}}(\theta))[\xi_\theta]$
maps tangent vectors to tangent vectors in $T_\theta \mathcal{M}$. -/
theorem isTangentVec_riemHessReformulated {d K m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d))
    {S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : IsReformulatedParam S)
    (η : Fin (K - 1) → ℝ) {ξS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hξS : IsTangentVec ξS) (ξη : Fin (K - 1) → ℝ) :
    IsTangentVec (riemHessReformulated x S η ξS ξη).1 := fun l ↦ by
  rw [IsSymm]; simp only [riemHessReformulated_def, transpose_smul, transpose_sum, transpose_sub,
    (isSymm_hessTermC (augObs _) (hS l) (hξS l)).eq, transpose_vecMulVec,
    (isSymm_of_posDef (hS l)).eq]

/-- The Riemannian Hessian action $\mathrm{Hess}(\mathrm{Pen}(\theta))[\xi_\theta]$
maps tangent vectors to tangent vectors in $T_\theta \mathcal{M}$. -/
theorem isTangentVec_riemHessPen {d K : ℕ} (β ζ : ℝ)
    {Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hΨ : Ψ.IsSymm)
    {S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : IsReformulatedParam S)
    (η : Fin (K - 1) → ℝ) {ξS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hξS : IsTangentVec ξS) (ξη : Fin (K - 1) → ℝ) :
    IsTangentVec (riemHessPen β ζ Ψ S η ξS ξη).1 := fun l ↦ by
  rw [IsSymm]; have hSinv : (S l)⁻¹ᵀ = (S l)⁻¹ := (isSymm_inv_of_posDef (hS l)).eq
  simp only [riemHessPen_def, transpose_smul, transpose_add, transpose_mul,
    hΨ.eq, hSinv, (hξS l).eq, mul_assoc, add_comm]

/-- The total Riemannian Hessian action
$\mathrm{Hess}(\hat{\mathcal{L}}_{\mathrm{pen}}(\theta))[\xi_\theta]$ maps tangent vectors
to tangent vectors in $T_\theta \mathcal{M}$. -/
theorem isTangentVec_riemHessPenalized {d K m : ℕ} (β ζ : ℝ)
    {Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hΨ : Ψ.IsSymm)
    (x : Fin m → EuclideanSpace ℝ (Fin d))
    {S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : IsReformulatedParam S)
    (η : Fin (K - 1) → ℝ) {ξS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hξS : IsTangentVec ξS) (ξη : Fin (K - 1) → ℝ) :
    IsTangentVec (riemHessPenalized β ζ Ψ x S η ξS ξη).1 := fun l ↦ by
  rw [IsSymm]; simp only [riemHessPenalized_def, transpose_add,
    (isTangentVec_riemHessReformulated x hS η hξS ξη l).eq,
    (isTangentVec_riemHessPen β ζ hΨ hS η hξS ξη l).eq]

private lemma hasFDerivAt_riemGradReformulated_fst {d K m : ℕ} (hK : 1 ≤ K)
    (x : Fin m → EuclideanSpace ℝ (Fin d))
    {S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : IsReformulatedParam S)
    (η : Fin (K - 1) → ℝ) (l : Fin K) :
    HasFDerivAt
      (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
        (riemGradReformulated x p.1 p.2).1 l)
      ((1 / 2 : ℝ) • ∑ i ∈ (Finset.univ : Finset (Fin m)),
        (responsibility x S η i l •
            (-((ContinuousLinearMap.proj (R := ℝ) l).comp
              (ContinuousLinearMap.fst ℝ (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
                (Fin (K - 1) → ℝ)))) +
          (fderiv ℝ (fun p ↦ responsibility x p.1 p.2 i l) (S, η)).smulRight
            (Matrix.vecMulVec (augObs (x i)) (augObs (x i)) - S l))) (S, η) := by
  refine (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ ?_).const_smul (1 / 2 : ℝ)
  have hresp : HasFDerivAt
      (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
        responsibility x p.1 p.2 i l) _ (S, η) :=
    (differentiableAt_responsibility hK x hS η i l).hasFDerivAt
  have hproj := (ContinuousLinearMap.proj (R := ℝ) l).hasFDerivAt.comp (S, η)
    (hasFDerivAt_fst (𝕜 := ℝ) (E := Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
      (F := Fin (K - 1) → ℝ))
  exact hresp.smul (hproj.neg.const_add (Matrix.vecMulVec (augObs (x i)) (augObs (x i))))

private lemma hasFDerivAt_riemGradReformulated_snd {d K m : ℕ} (hK : 1 ≤ K)
    (x : Fin m → EuclideanSpace ℝ (Fin d))
    {S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : IsReformulatedParam S)
    (η : Fin (K - 1) → ℝ) (r : Fin (K - 1)) :
    HasFDerivAt
      (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
        (riemGradReformulated x p.1 p.2).2 r)
      (∑ i ∈ (Finset.univ : Finset (Fin m)),
        (fderiv ℝ (fun p ↦ responsibility x p.1 p.2 i ⟨r.1, Nat.lt_of_lt_pred r.2⟩) (S, η) -
          (softmaxWeight η ⟨r.1, Nat.lt_of_lt_pred r.2⟩ •
              (∑ j ∈ (Finset.univ : Finset (Fin K)),
                fderiv ℝ (fun p ↦ responsibility x p.1 p.2 i j) (S, η)) +
            (∑ j : Fin K, responsibility x S η i j) •
              ((fderiv ℝ (fun η' ↦ softmaxWeight η' ⟨r.1, Nat.lt_of_lt_pred r.2⟩) η).comp
                (ContinuousLinearMap.snd ℝ (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
                  (Fin (K - 1) → ℝ)))))) (S, η) := by
  let idx : Fin K := ⟨r.1, Nat.lt_of_lt_pred r.2⟩
  refine HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin m))) fun i _ ↦ ?_
  have h1 : HasFDerivAt
      (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
        responsibility x p.1 p.2 i idx) _ (S, η) :=
    (differentiableAt_responsibility hK x hS η i idx).hasFDerivAt
  have h2 := (differentiableAt_softmaxWeight hK η idx).hasFDerivAt.comp (S, η)
    (hasFDerivAt_snd (𝕜 := ℝ) (E := Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
      (F := Fin (K - 1) → ℝ))
  have h3 : HasFDerivAt
      (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
        ∑ j : Fin K, responsibility x p.1 p.2 i j) _ (S, η) :=
    HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
      (differentiableAt_responsibility hK x hS η i j).hasFDerivAt
  exact h1.sub (h2.mul h3)

private lemma hasFDerivAt_riemGradPen_fst {d K : ℕ} (ρ β ζ : ℝ)
    (Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (η : Fin (K - 1) → ℝ) (l : Fin K) :
    HasFDerivAt
      (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
        (riemGradPen ρ β ζ Ψ p.1 p.2).1 l)
      ((-(1 / 2 : ℝ)) •
        (ρ • ((ContinuousLinearMap.proj (R := ℝ) l).comp
          (ContinuousLinearMap.fst ℝ (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
            (Fin (K - 1) → ℝ))))) (S, η) :=
  ((((ContinuousLinearMap.proj (R := ℝ) l).hasFDerivAt.comp (S, η)
    (hasFDerivAt_fst (𝕜 := ℝ) (E := Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
      (F := Fin (K - 1) → ℝ))).const_smul ρ).sub_const (β • Ψ)).const_smul (-(1 / 2 : ℝ))

private lemma hasFDerivAt_riemGradPen_snd {d K : ℕ} (hK : 1 ≤ K) (ρ β ζ : ℝ)
    (Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (η : Fin (K - 1) → ℝ) (r : Fin (K - 1)) :
    HasFDerivAt
      (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
        (riemGradPen ρ β ζ Ψ p.1 p.2).2 r)
      (ζ • (-((K : ℝ) •
        ((fderiv ℝ (fun η' ↦ softmaxWeight η' ⟨r.1, Nat.lt_of_lt_pred r.2⟩) η).comp
          (ContinuousLinearMap.snd ℝ (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
            (Fin (K - 1) → ℝ)))))) (S, η) := by
  let idx : Fin K := ⟨r.1, Nat.lt_of_lt_pred r.2⟩
  have hsoft := (differentiableAt_softmaxWeight hK η idx).hasFDerivAt.comp (S, η)
    (hasFDerivAt_snd (𝕜 := ℝ) (E := Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
      (F := Fin (K - 1) → ℝ))
  exact ((hsoft.const_mul (K : ℝ)).neg.const_add (1 : ℝ)).const_mul ζ

/-- **Theorem 4 (`\label{Lemma:Hess}`, unpenalized part)**: `riemHessReformulated` equals the
Levi-Civita covariant derivative of the Riemannian gradient `riemGradReformulated` on
$\mathcal{M} = (\mathbb{P}^{d+1})^K \times \mathbb{R}^{K-1}$. -/
theorem riemHessReformulated_eq_leviCivita {d K m : ℕ} (hK : 1 ≤ K)
    (x : Fin m → EuclideanSpace ℝ (Fin d))
    {S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : IsReformulatedParam S)
    (η : Fin (K - 1) → ℝ)
    (ξS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (ξη : Fin (K - 1) → ℝ) :
    (∀ l : Fin K,
      (riemHessReformulated x S η ξS ξη).1 l =
        fderiv ℝ
            (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
              (riemGradReformulated x p.1 p.2).1 l) (S, η) (ξS, ξη) -
          (1 / 2 : ℝ) • (ξS l * (S l)⁻¹ * (riemGradReformulated x S η).1 l +
            (riemGradReformulated x S η).1 l * (S l)⁻¹ * ξS l)) ∧
    (∀ r : Fin (K - 1),
      (riemHessReformulated x S η ξS ξη).2 r =
        fderiv ℝ
          (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
            (riemGradReformulated x p.1 p.2).2 r) (S, η) (ξS, ξη)) := by
  have : NeZero K := ⟨by omega⟩
  refine ⟨fun l ↦ ?_, fun r ↦ ?_⟩
  · erw [DFunLike.congr_fun (hasFDerivAt_riemGradReformulated_fst hK x hS η l).fderiv (ξS, ξη)]
    simp only [smul_apply, sum_apply, add_apply, neg_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.smulRight_apply,
      fderiv_responsibility_apply hK x hS η, smul_neg, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, riemGradReformulated_def, riemHessReformulated_def, hessTermC_def]
    have hinv_l : (S l)⁻¹ * S l = 1 :=
      nonsing_inv_mul (S l) (isUnit_iff_ne_zero.mpr (hS l).det_pos.ne')
    have hinv_r : S l * (S l)⁻¹ = 1 :=
      mul_nonsing_inv (S l) (isUnit_iff_ne_zero.mpr (hS l).det_pos.ne')
    have hterm_i : ∀ i : Fin m,
        (1 / 2 : ℝ) • (-(responsibility x S η i l • ξS l) +
          ((1 / 2 : ℝ) * responsibility x S η i l *
            (hessCoeffA (augObs (x i)) S ξS ξη l -
              ∑ j : Fin K, responsibility x S η i j * hessCoeffA (augObs (x i)) S ξS ξη j)) •
            (Matrix.vecMulVec (augObs (x i)) (augObs (x i)) - S l)) -
        (1 / 2 : ℝ) •
          ((1 / 2 : ℝ) • (ξS l * (S l)⁻¹ * responsibility x S η i l •
              (Matrix.vecMulVec (augObs (x i)) (augObs (x i)) - S l)) +
            (1 / 2 : ℝ) • (responsibility x S η i l •
              (Matrix.vecMulVec (augObs (x i)) (augObs (x i)) - S l) * (S l)⁻¹ * ξS l)) =
        -(1 / 4 : ℝ) • (responsibility x S η i l •
          (Matrix.vecMulVec (augObs (x i)) (augObs (x i)) * (S l)⁻¹ * ξS l +
            ξS l * (S l)⁻¹ * Matrix.vecMulVec (augObs (x i)) (augObs (x i)) -
            (hessCoeffA (augObs (x i)) S ξS ξη l -
              ∑ j : Fin K, responsibility x S η i j * hessCoeffA (augObs (x i)) S ξS ξη j) •
              (Matrix.vecMulVec (augObs (x i)) (augObs (x i)) - S l))) := by
      intro i; simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_add]
      have hsub :
          ξS l * (S l)⁻¹ * (Matrix.vecMulVec (augObs (x i)) (augObs (x i)) - S l) +
            (Matrix.vecMulVec (augObs (x i)) (augObs (x i)) - S l) * (S l)⁻¹ * ξS l =
          ξS l * (S l)⁻¹ * Matrix.vecMulVec (augObs (x i)) (augObs (x i)) +
            Matrix.vecMulVec (augObs (x i)) (augObs (x i)) * (S l)⁻¹ * ξS l - (2 : ℝ) • ξS l := by
        simp only [mul_sub, sub_mul, mul_assoc, hinv_l, hinv_r, mul_one, one_mul]; module
      rw [hsub]; module
    simp only [Finset.smul_sum, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (hterm_i i).symm
  · erw [DFunLike.congr_fun (hasFDerivAt_riemGradReformulated_snd hK x hS η r).fderiv (ξS, ξη)]
    have hsum_resp : ∀ i : Fin m,
        (∑ j : Fin K, (1 / 2 : ℝ) * responsibility x S η i j *
          (hessCoeffA (augObs (x i)) S ξS ξη j -
            ∑ k : Fin K, responsibility x S η i k * hessCoeffA (augObs (x i)) S ξS ξη k)) = 0 := by
      intro i
      have h1 : ∀ j : Fin K,
          (1 / 2 : ℝ) * responsibility x S η i j *
            (hessCoeffA (augObs (x i)) S ξS ξη j -
              ∑ k : Fin K, responsibility x S η i k * hessCoeffA (augObs (x i)) S ξS ξη k) =
          (1 / 2 : ℝ) * (responsibility x S η i j * hessCoeffA (augObs (x i)) S ξS ξη j) -
            (1 / 2 : ℝ) * (∑ k : Fin K,
              responsibility x S η i k * hessCoeffA (augObs (x i)) S ξS ξη k) *
              responsibility x S η i j := fun j ↦ by ring
      simp only [h1, Finset.sum_sub_distrib, ← Finset.mul_sum,
        sum_responsibility_eq_one x hS η i, mul_one, sub_self]
    have hfull_r : fullEta ξη ⟨r.1, Nat.lt_of_lt_pred r.2⟩ = ξη r := by
      simp [fullEta_def, r.2]
    simp only [sum_apply, sub_apply, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', smul_eq_mul,
      fderiv_responsibility_apply hK x hS η, hsum_resp, mul_zero, zero_add,
      sum_responsibility_eq_one x hS η]
    rw [fderiv_softmaxWeight_apply hK η ξη, sum_fin_K_mul_fullEta hK (softmaxWeight η) ξη, hfull_r]
    simp only [riemHessReformulated_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Theorem 4 (`\label{Lemma:Hess}`, penalty part)**: `riemHessPen` equals the Levi-Civita
covariant derivative of `riemGradPen` on $\mathcal{M}$ (with corrected negative signs). -/
theorem riemHessPen_eq_leviCivita {d K : ℕ} (hK : 1 ≤ K) (ρ β ζ : ℝ)
    (Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    {S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : IsReformulatedParam S)
    (η : Fin (K - 1) → ℝ) (ξS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (ξη : Fin (K - 1) → ℝ) :
    (∀ l : Fin K,
      (riemHessPen β ζ Ψ S η ξS ξη).1 l =
        fderiv ℝ
            (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
              (riemGradPen ρ β ζ Ψ p.1 p.2).1 l) (S, η) (ξS, ξη) -
          (1 / 2 : ℝ) • (ξS l * (S l)⁻¹ * (riemGradPen ρ β ζ Ψ S η).1 l +
            (riemGradPen ρ β ζ Ψ S η).1 l * (S l)⁻¹ * ξS l)) ∧
    (∀ r : Fin (K - 1),
      (riemHessPen β ζ Ψ S η ξS ξη).2 r =
        fderiv ℝ
          (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
            (riemGradPen ρ β ζ Ψ p.1 p.2).2 r) (S, η) (ξS, ξη)) := by
  refine ⟨fun l ↦ ?_, fun r ↦ ?_⟩
  · erw [DFunLike.congr_fun (hasFDerivAt_riemGradPen_fst ρ β ζ Ψ S η l).fderiv (ξS, ξη)]
    have hinv_l : (S l)⁻¹ * S l = 1 :=
      nonsing_inv_mul (S l) (isUnit_iff_ne_zero.mpr (hS l).det_pos.ne')
    have hinv_r : S l * (S l)⁻¹ = 1 :=
      mul_nonsing_inv (S l) (isUnit_iff_ne_zero.mpr (hS l).det_pos.ne')
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst', riemGradPen_def,
      riemHessPen_def, mul_sub, sub_mul, neg_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      mul_assoc, hinv_l, hinv_r, mul_one, one_mul]
    module
  · erw [DFunLike.congr_fun (hasFDerivAt_riemGradPen_snd hK ρ β ζ Ψ S η r).fderiv (ξS, ξη)]
    have hfull_r : fullEta ξη ⟨r.1, Nat.lt_of_lt_pred r.2⟩ = ξη r := by
      simp [fullEta_def, r.2]
    simp only [smul_apply, neg_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', smul_eq_mul]
    rw [fderiv_softmaxWeight_apply hK η ξη, sum_fin_K_mul_fullEta hK (softmaxWeight η) ξη, hfull_r]
    simp only [riemHessPen_def]; ring

/-- **Theorem 4 (`\label{Lemma:Hess}`, penalized objective)**: `riemHessPenalized` equals the
Levi-Civita covariant derivative of `riemGradPenalized` on $\mathcal{M}$. -/
theorem riemHessPenalized_eq_leviCivita {d K m : ℕ} (hK : 1 ≤ K) (ρ β ζ : ℝ)
    (Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin d))
    {S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : IsReformulatedParam S)
    (η : Fin (K - 1) → ℝ)
    (ξS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (ξη : Fin (K - 1) → ℝ) :
    (∀ l : Fin K,
      (riemHessPenalized β ζ Ψ x S η ξS ξη).1 l =
        fderiv ℝ
            (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
              (riemGradPenalized ρ β ζ Ψ x p.1 p.2).1 l) (S, η) (ξS, ξη) -
          (1 / 2 : ℝ) • (ξS l * (S l)⁻¹ * (riemGradPenalized ρ β ζ Ψ x S η).1 l +
            (riemGradPenalized ρ β ζ Ψ x S η).1 l * (S l)⁻¹ * ξS l)) ∧
    (∀ r : Fin (K - 1),
      (riemHessPenalized β ζ Ψ x S η ξS ξη).2 r =
        fderiv ℝ
          (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
            (riemGradPenalized ρ β ζ Ψ x p.1 p.2).2 r) (S, η) (ξS, ξη)) := by
  obtain ⟨hL1, hL2⟩ := riemHessReformulated_eq_leviCivita hK x hS η ξS ξη
  obtain ⟨hP1, hP2⟩ := riemHessPen_eq_leviCivita hK ρ β ζ Ψ hS η ξS ξη
  refine ⟨fun l ↦ ?_, fun r ↦ ?_⟩
  · have hd1 := (hasFDerivAt_riemGradReformulated_fst hK x hS η l).differentiableAt
    have hd2 := (hasFDerivAt_riemGradPen_fst ρ β ζ Ψ S η l).differentiableAt
    have heq : (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
          (riemGradPenalized ρ β ζ Ψ x p.1 p.2).1 l) =
        fun p ↦ (riemGradReformulated x p.1 p.2).1 l +
          (riemGradPen ρ β ζ Ψ p.1 p.2).1 l := rfl
    have hadd := fderiv_add hd1 hd2
    change fderiv ℝ (fun p ↦ (riemGradReformulated x p.1 p.2).1 l +
      (riemGradPen ρ β ζ Ψ p.1 p.2).1 l) (S, η) = _ at hadd
    rw [heq, hadd]
    change (riemHessPenalized β ζ Ψ x S η ξS ξη).1 l =
      (fderiv ℝ (fun p ↦ (riemGradReformulated x p.1 p.2).1 l) (S, η) (ξS, ξη) +
        fderiv ℝ (fun p ↦ (riemGradPen ρ β ζ Ψ p.1 p.2).1 l) (S, η) (ξS, ξη)) -
      (1 / 2 : ℝ) • (ξS l * (S l)⁻¹ * (riemGradPenalized ρ β ζ Ψ x S η).1 l +
        (riemGradPenalized ρ β ζ Ψ x S η).1 l * (S l)⁻¹ * ξS l)
    simp only [riemHessPenalized_def, riemGradPenalized_def, hL1 l, hP1 l, mul_add, add_mul]; module
  · have hd1 := (hasFDerivAt_riemGradReformulated_snd hK x hS η r).differentiableAt
    have hd2 := (hasFDerivAt_riemGradPen_snd hK ρ β ζ Ψ S η r).differentiableAt
    have heq : (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
          (riemGradPenalized ρ β ζ Ψ x p.1 p.2).2 r) =
        fun p ↦ (riemGradReformulated x p.1 p.2).2 r +
          (riemGradPen ρ β ζ Ψ p.1 p.2).2 r := rfl
    have hadd := fderiv_add hd1 hd2
    change fderiv ℝ (fun p ↦ (riemGradReformulated x p.1 p.2).2 r +
      (riemGradPen ρ β ζ Ψ p.1 p.2).2 r) (S, η) = _ at hadd
    rw [heq, hadd]
    change (riemHessPenalized β ζ Ψ x S η ξS ξη).2 r =
      fderiv ℝ (fun p ↦ (riemGradReformulated x p.1 p.2).2 r) (S, η) (ξS, ξη) +
        fderiv ℝ (fun p ↦ (riemGradPen ρ β ζ Ψ p.1 p.2).2 r) (S, η) (ξS, ξη)
    simp only [riemHessPenalized_def, hL2 r, hP2 r]

private lemma spdInner_anticomm_symm {n : ℕ} (S M ξ χ : Matrix (Fin n) (Fin n) ℝ) :
    spdInner S (M * S⁻¹ * ξ + ξ * S⁻¹ * M) χ = spdInner S ξ (M * S⁻¹ * χ + χ * S⁻¹ * M) := by
  have hc1 : (S⁻¹ * M * S⁻¹ * ξ * S⁻¹ * χ).trace = (S⁻¹ * ξ * S⁻¹ * χ * S⁻¹ * M).trace := by
    calc (S⁻¹ * M * S⁻¹ * ξ * S⁻¹ * χ).trace
        = ((S⁻¹ * M) * (S⁻¹ * ξ * S⁻¹ * χ)).trace := by simp only [mul_assoc]
      _ = ((S⁻¹ * ξ * S⁻¹ * χ) * (S⁻¹ * M)).trace := trace_mul_comm _ _
      _ = (S⁻¹ * ξ * S⁻¹ * χ * S⁻¹ * M).trace := by simp only [mul_assoc]
  simp only [spdInner_def, mul_add, add_mul, trace_add, ← mul_assoc] at hc1 ⊢
  rw [hc1, add_comm]

private lemma sum_softmax_cov_symm {K : ℕ} (η ξη χη : Fin (K - 1) → ℝ) :
    (∑ r : Fin (K - 1), softmaxWeight η ⟨r.1, Nat.lt_of_lt_pred r.2⟩ *
      (ξη r - ∑ j : Fin (K - 1), softmaxWeight η ⟨j.1, Nat.lt_of_lt_pred j.2⟩ * ξη j) * χη r) =
    ∑ r : Fin (K - 1), ξη r * (softmaxWeight η ⟨r.1, Nat.lt_of_lt_pred r.2⟩ *
      (χη r - ∑ j : Fin (K - 1), softmaxWeight η ⟨j.1, Nat.lt_of_lt_pred j.2⟩ * χη j)) := by
  let w (r : Fin (K - 1)) : ℝ := softmaxWeight η ⟨r.1, Nat.lt_of_lt_pred r.2⟩
  change (∑ r, w r * (ξη r - ∑ j, w j * ξη j) * χη r) = ∑ r, ξη r * (w r * (χη r - ∑ j, w j * χη j))
  have h1 : ∀ r : Fin (K - 1), w r * (ξη r - ∑ j, w j * ξη j) * χη r =
      w r * ξη r * χη r - (∑ j, w j * ξη j) * (w r * χη r) := fun r ↦ by ring
  have h2 : ∀ r : Fin (K - 1), ξη r * (w r * (χη r - ∑ j, w j * χη j)) =
      w r * ξη r * χη r - (w r * ξη r) * (∑ j, w j * χη j) := fun r ↦ by ring
  simp only [h1, h2, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]

/-- Symmetry of the unpenalized Riemannian Hessian $\mathrm{Hess}(\hat{\mathcal{L}}(\theta))$
with respect to `riemInner`. -/
theorem riemInner_riemHessReformulated_symm {d K m : ℕ} (hK : 1 ≤ K)
    (x : Fin m → EuclideanSpace ℝ (Fin d))
    {S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : IsReformulatedParam S)
    (η : Fin (K - 1) → ℝ)
    (ξS χS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (ξη χη : Fin (K - 1) → ℝ) :
    riemInner S (riemHessReformulated x S η ξS ξη).1 χS (riemHessReformulated x S η ξS ξη).2 χη =
      riemInner S ξS (riemHessReformulated x S η χS χη).1 ξη
        (riemHessReformulated x S η χS χη).2 := by
  have : NeZero K := ⟨by omega⟩
  have hobs : ∀ i : Fin m,
      (∑ l : Fin K, -(1 / 4 : ℝ) * (responsibility x S η i l *
        (spdInner (S l) (hessTermC (augObs (x i)) (S l) (ξS l)) (χS l) -
          (hessCoeffA (augObs (x i)) S ξS ξη l -
            ∑ j : Fin K, responsibility x S η i j * hessCoeffA (augObs (x i)) S ξS ξη j) *
          spdInner (S l) (Matrix.vecMulVec (augObs (x i)) (augObs (x i)) - S l) (χS l)))) +
      (1 / 2 : ℝ) * ∑ r : Fin (K - 1),
        responsibility x S η i ⟨r.1, Nat.lt_of_lt_pred r.2⟩ *
          (hessCoeffA (augObs (x i)) S ξS ξη ⟨r.1, Nat.lt_of_lt_pred r.2⟩ -
            ∑ j : Fin K, responsibility x S η i j * hessCoeffA (augObs (x i)) S ξS ξη j) * χη r =
      (∑ l : Fin K, -(1 / 4 : ℝ) * (responsibility x S η i l *
        (spdInner (S l) (ξS l) (hessTermC (augObs (x i)) (S l) (χS l)) -
          (hessCoeffA (augObs (x i)) S χS χη l -
            ∑ j : Fin K, responsibility x S η i j * hessCoeffA (augObs (x i)) S χS χη j) *
          spdInner (S l) (ξS l) (Matrix.vecMulVec (augObs (x i)) (augObs (x i)) - S l)))) +
      (1 / 2 : ℝ) * ∑ r : Fin (K - 1), ξη r *
        (responsibility x S η i ⟨r.1, Nat.lt_of_lt_pred r.2⟩ *
          (hessCoeffA (augObs (x i)) S χS χη ⟨r.1, Nat.lt_of_lt_pred r.2⟩ -
            ∑ j : Fin K, responsibility x S η i j * hessCoeffA (augObs (x i)) S χS χη j)) := by
    intro i
    set mbar := ∑ j : Fin K, responsibility x S η i j * hessCoeffA (augObs (x i)) S ξS ξη j
    set cbar := ∑ j : Fin K, responsibility x S η i j * hessCoeffA (augObs (x i)) S χS χη j
    have ha_R : ∀ l : Fin K,
        spdInner (S l) (Matrix.vecMulVec (augObs (x i)) (augObs (x i)) - S l) (χS l) =
          hessCoeffA (augObs (x i)) S χS χη l - 2 * fullEta χη l := fun l ↦ by
      rw [trace_inv_mul_vecMulVec_sub_self (augObs (x i)) (hS l) (χS l), hessCoeffA_def]; ring
    have ha_L : ∀ l : Fin K,
        spdInner (S l) (ξS l) (Matrix.vecMulVec (augObs (x i)) (augObs (x i)) - S l) =
          hessCoeffA (augObs (x i)) S ξS ξη l - 2 * fullEta ξη l := fun l ↦ by
      have hcomm : spdInner (S l) (ξS l) (Matrix.vecMulVec (augObs (x i)) (augObs (x i)) - S l) =
          spdInner (S l) (Matrix.vecMulVec (augObs (x i)) (augObs (x i)) - S l) (ξS l) := by
        simp only [spdInner_def]
        calc ((S l)⁻¹ * ξS l * (S l)⁻¹ *
              (Matrix.vecMulVec (augObs (x i)) (augObs (x i)) - S l)).trace
            = (((S l)⁻¹ * ξS l) *
                ((S l)⁻¹ * (Matrix.vecMulVec (augObs (x i)) (augObs (x i)) - S l))).trace := by
              simp only [mul_assoc]
          _ = (((S l)⁻¹ * (Matrix.vecMulVec (augObs (x i)) (augObs (x i)) - S l)) *
                ((S l)⁻¹ * ξS l)).trace := trace_mul_comm _ _
          _ = ((S l)⁻¹ * (Matrix.vecMulVec (augObs (x i)) (augObs (x i)) - S l) *
                (S l)⁻¹ * ξS l).trace := by simp only [mul_assoc]
      rw [hcomm, trace_inv_mul_vecMulVec_sub_self (augObs (x i)) (hS l) (ξS l), hessCoeffA_def]
      ring
    have hK_R := (sum_fin_K_mul_fullEta hK (fun l ↦ responsibility x S η i l *
      (hessCoeffA (augObs (x i)) S ξS ξη l - mbar)) χη).symm
    have hK_L := (sum_fin_K_mul_fullEta hK (fun l ↦ responsibility x S η i l *
      (hessCoeffA (augObs (x i)) S χS χη l - cbar)) ξη).symm
    have hzero : ∀ a : Fin K → ℝ,
        ∑ l : Fin K, responsibility x S η i l *
          (a l - ∑ j : Fin K, responsibility x S η i j * a j) = 0 := fun a ↦ by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        sum_responsibility_eq_one x hS η i, one_mul, sub_self]
    have hquad_eq :
        (∑ l : Fin K, responsibility x S η i l *
          (hessCoeffA (augObs (x i)) S ξS ξη l - mbar) * hessCoeffA (augObs (x i)) S χS χη l) =
        ∑ l : Fin K, responsibility x S η i l *
          (hessCoeffA (augObs (x i)) S χS χη l - cbar) * hessCoeffA (augObs (x i)) S ξS ξη l := by
      apply sub_eq_zero.mp; rw [← Finset.sum_sub_distrib]
      have h1 : ∀ l : Fin K,
          responsibility x S η i l * (hessCoeffA (augObs (x i)) S ξS ξη l - mbar) *
            hessCoeffA (augObs (x i)) S χS χη l -
          responsibility x S η i l * (hessCoeffA (augObs (x i)) S χS χη l - cbar) *
            hessCoeffA (augObs (x i)) S ξS ξη l =
          (responsibility x S η i l * (hessCoeffA (augObs (x i)) S ξS ξη l - mbar)) * cbar -
            (responsibility x S η i l * (hessCoeffA (augObs (x i)) S χS χη l - cbar)) * mbar :=
        fun l ↦ by ring
      simp only [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, mbar, cbar, hzero,
        zero_mul, sub_self]
    have hK_L' :
        (∑ r : Fin (K - 1), ξη r * (responsibility x S η i ⟨r.1, Nat.lt_of_lt_pred r.2⟩ *
          (hessCoeffA (augObs (x i)) S χS χη ⟨r.1, Nat.lt_of_lt_pred r.2⟩ - cbar))) =
        ∑ l : Fin K, responsibility x S η i l *
          (hessCoeffA (augObs (x i)) S χS χη l - cbar) * fullEta ξη l := by
      rw [← hK_L]; congr 1; funext r; ring
    simp only [ha_R, ha_L, hK_R, hK_L']
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    conv_rhs => rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply sub_eq_zero.mp; rw [← Finset.sum_sub_distrib]
    have hdiff : ∀ l : Fin K,
        (-(1 / 4 : ℝ) * (responsibility x S η i l *
          (spdInner (S l) (hessTermC (augObs (x i)) (S l) (ξS l)) (χS l) -
            (hessCoeffA (augObs (x i)) S ξS ξη l - mbar) *
            (hessCoeffA (augObs (x i)) S χS χη l - 2 * fullEta χη l))) +
          1 / 2 * (responsibility x S η i l *
            (hessCoeffA (augObs (x i)) S ξS ξη l - mbar) * fullEta χη l)) -
        (-(1 / 4 : ℝ) * (responsibility x S η i l *
          (spdInner (S l) (ξS l) (hessTermC (augObs (x i)) (S l) (χS l)) -
            (hessCoeffA (augObs (x i)) S χS χη l - cbar) *
            (hessCoeffA (augObs (x i)) S ξS ξη l - 2 * fullEta ξη l))) +
          1 / 2 * (responsibility x S η i l *
            (hessCoeffA (augObs (x i)) S χS χη l - cbar) * fullEta ξη l)) =
        (1 / 4 : ℝ) * (responsibility x S η i l *
            (hessCoeffA (augObs (x i)) S ξS ξη l - mbar) * hessCoeffA (augObs (x i)) S χS χη l -
          responsibility x S η i l *
            (hessCoeffA (augObs (x i)) S χS χη l - cbar) * hessCoeffA (augObs (x i)) S ξS ξη l) :=
      fun l ↦ by
        simp only [hessTermC_def]
        rw [spdInner_anticomm_symm
          (S l) (Matrix.vecMulVec (augObs (x i)) (augObs (x i))) (ξS l) (χS l)]
        ring
    rw [Finset.sum_congr rfl fun l _ ↦ hdiff l]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hquad_eq, sub_self, mul_zero]
  have hη_L : ∀ (f : Fin m → Fin (K - 1) → ℝ) (a b w : Fin (K - 1) → ℝ),
      (∑ r : Fin (K - 1), ((1 / 2 : ℝ) * ∑ i : Fin m, (f i r - 2 * a r * b r)) * w r) =
      ((1 / 2 : ℝ) * ∑ i : Fin m, ∑ r : Fin (K - 1), f i r * w r) -
        (m : ℝ) * ∑ r : Fin (K - 1), a r * b r * w r := by
    intro f a b w
    simp only [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by first
      | exact Finset.sum_congr rfl fun _ _ ↦ by ring
      | ring
  have hη_R : ∀ (f : Fin m → Fin (K - 1) → ℝ) (a b w : Fin (K - 1) → ℝ),
      (∑ r : Fin (K - 1), w r * ((1 / 2 : ℝ) * ∑ i : Fin m, (f i r - 2 * a r * b r))) =
      ((1 / 2 : ℝ) * ∑ i : Fin m, ∑ r : Fin (K - 1), w r * f i r) -
        (m : ℝ) * ∑ r : Fin (K - 1), w r * (a r * b r) := by
    intro f a b w
    simp only [Finset.mul_sum]; rw [Finset.sum_comm]
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by first
      | exact Finset.sum_congr rfl fun _ _ ↦ by ring
      | ring
  simp only [riemInner_def, riemHessReformulated_def]
  rw [hη_L (fun i r ↦ responsibility x S η i ⟨r.1, Nat.lt_of_lt_pred r.2⟩ *
      (hessCoeffA (augObs (x i)) S ξS ξη ⟨r.1, Nat.lt_of_lt_pred r.2⟩ -
        ∑ j : Fin K, responsibility x S η i j * hessCoeffA (augObs (x i)) S ξS ξη j)),
    hη_R (fun i r ↦ responsibility x S η i ⟨r.1, Nat.lt_of_lt_pred r.2⟩ *
      (hessCoeffA (augObs (x i)) S χS χη ⟨r.1, Nat.lt_of_lt_pred r.2⟩ -
        ∑ j : Fin K, responsibility x S η i j * hessCoeffA (augObs (x i)) S χS χη j)),
    ← add_sub_assoc, ← add_sub_assoc]
  congr 1
  · simp only [spdInner_def] at hobs
    simp only [spdInner_def, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Finset.mul_sum,
      Finset.sum_mul, trace_sum, trace_smul, trace_sub, mul_sub, sub_mul, smul_eq_mul]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    conv_rhs => rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := hobs i
    simp only [mul_sub, sub_mul, trace_sub, Finset.mul_sum, Finset.sum_mul] at hi
    convert hi using 2
  · congr 1; exact sum_softmax_cov_symm η ξη χη

/-- Symmetry of the penalty Riemannian Hessian $\mathrm{Hess}(\mathrm{Pen}(\theta))$
with respect to `riemInner`. -/
theorem riemInner_riemHessPen_symm {d K : ℕ} (β ζ : ℝ) (Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (η : Fin (K - 1) → ℝ)
    (ξS χS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (ξη χη : Fin (K - 1) → ℝ) :
    riemInner S (riemHessPen β ζ Ψ S η ξS ξη).1 χS (riemHessPen β ζ Ψ S η ξS ξη).2 χη =
      riemInner S ξS (riemHessPen β ζ Ψ S η χS χη).1 ξη (riemHessPen β ζ Ψ S η χS χη).2 := by
  simp only [riemInner_def, riemHessPen_def]; congr 1
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [spdInner_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, trace_smul,
      smul_eq_mul]
    congr 1; exact spdInner_anticomm_symm (S l) Ψ (ξS l) (χS l)
  · set w : Fin (K - 1) → ℝ := fun r ↦ softmaxWeight η ⟨r.1, Nat.lt_of_lt_pred r.2⟩
    have hL : (∑ r : Fin (K - 1), -(K : ℝ) * ζ * w r * (ξη r - ∑ j, w j * ξη j) * χη r) =
        -(K : ℝ) * ζ * ∑ r : Fin (K - 1), w r * (ξη r - ∑ j, w j * ξη j) * χη r := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by ring
    have hR : (∑ r : Fin (K - 1), ξη r * (-(K : ℝ) * ζ * w r * (χη r - ∑ j, w j * χη j))) =
        -(K : ℝ) * ζ * ∑ r : Fin (K - 1), ξη r * (w r * (χη r - ∑ j, w j * χη j)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hL, hR, sum_softmax_cov_symm η ξη χη]

/-- Symmetry of the total penalized Riemannian Hessian
$\mathrm{Hess}(\hat{\mathcal{L}}_{\mathrm{pen}}(\theta))$ with respect to `riemInner`. -/
theorem riemInner_riemHessPenalized_symm {d K m : ℕ} (hK : 1 ≤ K) (β ζ : ℝ)
    (Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (x : Fin m → EuclideanSpace ℝ (Fin d))
    {S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : IsReformulatedParam S)
    (η : Fin (K - 1) → ℝ) (ξS χS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (ξη χη : Fin (K - 1) → ℝ) :
    riemInner S (riemHessPenalized β ζ Ψ x S η ξS ξη).1 χS
        (riemHessPenalized β ζ Ψ x S η ξS ξη).2 χη =
      riemInner S ξS (riemHessPenalized β ζ Ψ x S η χS χη).1 ξη
        (riemHessPenalized β ζ Ψ x S η χS χη).2 := by
  have h1 := riemInner_riemHessReformulated_symm hK x hS η ξS χS ξη χη
  have h2 := riemInner_riemHessPen_symm β ζ Ψ S η ξS χS ξη χη
  simp only [riemInner_def, riemHessPenalized_def, spdInner_def, mul_add, add_mul, trace_add,
    Finset.sum_add_distrib] at h1 h2 ⊢; linarith

end RiemannianHessian

end Papers.arxiv_2104_14957
