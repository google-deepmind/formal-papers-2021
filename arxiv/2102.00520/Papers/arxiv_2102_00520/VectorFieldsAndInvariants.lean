module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edileno de Almeida Santos, Sergio
   Rodrigues, "Positive characteristic Darboux-Jouanolou integrability of differential forms",
   arXiv:2102.00520v1, https://arxiv.org/abs/2102.00520v1, DOI:
   https://doi.org/10.1016/j.jpaa.2022.107195. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_00520.DarbouxMethod

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.RingTheory.Multiplicity
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Polynomial Vector Fields, Rotational Forms, and Infinite Invariant Hypersurfaces

Formalizes Section 5 (`main.tex:680-745`, `arXiv:2102.00520v1`) on vector fields, rotational forms,
and pencils with infinitely many non-$\partial$-constant factors inside
`namespace Papers.arxiv_2102_00520`:

## Main declarations

* `rotationalForm_wedge_D_poly`, `D_wedge_rotationalForm_poly`,
  `toRatForm_rotationalForm_wedge_D_rat`, `rotationalForm_mem_polyFormsOfDegree`:
  rotational identities $\omega_X \wedge df = (-1)^{n-1} X(f) dz_0 \wedge \dots \wedge dz_{n-1}$,
  $df \wedge \omega_X = X(f) dz_0 \wedge \dots \wedge dz_{n-1}$, and degree bounds.
* `rotationalForm_wedge_D_sign_erratum`: sign discrepancy in `main.tex:689` when `(-1)^(n-1) ≠ 1`.
* `isVectorFieldInvariantPoly_iff_form`, `isVectorFieldRationalFirstIntegral_iff_form`:
  equivalence of invariant polynomials and rational first integrals between `X` and `ω_X`.
* `lemma_infinite_factor_witness`, `lemma_infinite_factor_H_zero_erratum`:
  existence of non-$\partial$-constant factors coprime to `H ≠ 0` (Lemma 5.5, `main.tex:704-720`)
  with `H = 0` counterexample.
* `lemma_infiniteFactors_charP`, `lemma_infiniteFactors_charZero`,
  `remark_pencil_coprime`, `remark_pencil_not_coprime_charP`: Lemma 5.6 and Remark 5.7
  (`main.tex:723-745`).

## Formalization notes

* `main.tex:689`: prints `ω_X ∧ df = X(f) dz₁ ∧ ... ∧ dzₙ`, omitting the sign `(-1)^(n-1)`.
* `main.tex:704-706` (Lemma 5.5): requires `H ≠ 0` so that `G = 1 + H^p P^(p-1) Q` satisfies
  `dG ≠ 0`.
-/

public section

namespace Papers.arxiv_2102_00520

open MvPolynomial
open KaehlerDifferential (D deRhamDiff)

section VectorFieldForms

private lemma finsupp_sum_apply {ι α M : Type*} [AddCommMonoid M] (s : Finset ι)
    (f : ι → α →₀ M) (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => rw [Finset.sum_insert hx, Finsupp.add_apply, ih, Finset.sum_insert hx]

private lemma rat_alg_ne_zero {K : Type*} [Field K] {n : ℕ} {F : MvPolynomial (Fin n) K}
    (hF : F ≠ 0) :
    algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) F ≠ 0 :=
  fun h ↦ hF (IsFractionRing.injective (MvPolynomial (Fin n) K)
    (FractionRing (MvPolynomial (Fin n) K)) (by simpa using h))

private lemma ι_mul_ιMulti_eq_zero_of_mem {A M : Type*} [CommRing A] [AddCommGroup M]
    [Module A M] {m : ℕ} (u : Fin m → M) (k : Fin m) :
    ExteriorAlgebra.ι A (u k) * ExteriorAlgebra.ιMulti A m u = 0 := by
  induction m with
  | zero => exact k.elim0
  | succ m ih =>
    have hswap : ∀ x y : M, ExteriorAlgebra.ι A x * ExteriorAlgebra.ι A y =
        -(ExteriorAlgebra.ι A y * ExteriorAlgebra.ι A x) :=
      fun x y ↦ eq_neg_of_add_eq_zero_right (ExteriorAlgebra.ι_add_mul_swap (R := A) y x)
    induction k using Fin.cases with
    | zero =>
      rw [ExteriorAlgebra.ιMulti_succ_apply, ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]
    | succ k' =>
      rw [ExteriorAlgebra.ιMulti_succ_apply, ← mul_assoc, hswap (u k'.succ) (u 0), neg_mul,
        mul_assoc]
      change -(ExteriorAlgebra.ι A (u 0) *
        (ExteriorAlgebra.ι A (Matrix.vecTail u k') *
          ExteriorAlgebra.ιMulti A m (Matrix.vecTail u))) = 0
      rw [ih (Matrix.vecTail u) k', mul_zero, neg_zero]

private lemma ι_mul_ιMulti_succAbove {A M : Type*} [CommRing A] [AddCommGroup M]
    [Module A M] : ∀ {m : ℕ} (v : Fin (m + 1) → M) (i : Fin (m + 1)),
    ExteriorAlgebra.ι A (v i) * ExteriorAlgebra.ιMulti A m (v ∘ i.succAbove) =
      (-1 : A) ^ (i : ℕ) • ExteriorAlgebra.ιMulti A (m + 1) v
  | 0, v, i => by
    obtain rfl := Fin.eq_zero i
    rw [ExteriorAlgebra.ιMulti_zero_apply, mul_one, Fin.val_zero, pow_zero, one_smul,
      ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one]
  | m + 1, v, i => by
    have hswap : ∀ x y : M, ExteriorAlgebra.ι A x * ExteriorAlgebra.ι A y =
        -(ExteriorAlgebra.ι A y * ExteriorAlgebra.ι A x) :=
      fun x y ↦ eq_neg_of_add_eq_zero_right (ExteriorAlgebra.ι_add_mul_swap (R := A) y x)
    induction i using Fin.cases with
    | zero =>
      have htail0 : v ∘ (0 : Fin (m + 1 + 1)).succAbove = Matrix.vecTail v := by
        ext k; rfl
      rw [Fin.val_zero, pow_zero, one_smul, htail0,
        ExteriorAlgebra.ιMulti_succ_apply (R := A) (n := m + 1) v]
    | succ j =>
      have h0 : (v ∘ (Fin.succ j).succAbove) 0 = v 0 := by
        simp [Fin.succAbove_succ_of_le j 0 (Fin.zero_le j)]
      have htail : Matrix.vecTail (v ∘ (Fin.succ j).succAbove) = (v ∘ Fin.succ) ∘ j.succAbove := by
        ext k
        simp [Matrix.vecTail, Fin.succ_succAbove_succ]
      rw [ExteriorAlgebra.ιMulti_succ_apply, h0, htail, ← mul_assoc, hswap (v j.succ) (v 0),
        neg_mul, mul_assoc]
      change -(ExteriorAlgebra.ι A (v 0) *
        (ExteriorAlgebra.ι A ((v ∘ Fin.succ) j) *
          ExteriorAlgebra.ιMulti A m ((v ∘ Fin.succ) ∘ j.succAbove))) = _
      rw [ι_mul_ιMulti_succAbove (v ∘ Fin.succ) j, mul_smul_comm, ← neg_smul,
        ← neg_one_mul ((-1 : A) ^ (j : ℕ)), ← pow_succ']
      rw [ExteriorAlgebra.ιMulti_succ_apply (n := m + 1) v]
      rfl

private lemma D_wedge_rotationalForm_basis {K : Type*} [Field K] {m : ℕ}
    (P : Fin (m + 1) → MvPolynomial (Fin (m + 1)) K) (j : Fin (m + 1)) :
    ExteriorAlgebra.ι (MvPolynomial (Fin (m + 1)) K) (polyKaehlerBasis K (m + 1) j) *
        (rotationalForm K (m + 1) P :
          ExteriorAlgebra (MvPolynomial (Fin (m + 1)) K) Ω[MvPolynomial (Fin (m + 1)) K⁄K]) =
      P j • (exteriorPower.ιMulti (MvPolynomial (Fin (m + 1)) K) (m + 1)
          (polyKaehlerBasis K (m + 1)) :
        ExteriorAlgebra (MvPolynomial (Fin (m + 1)) K) Ω[MvPolynomial (Fin (m + 1)) K⁄K]) := by
  let R := MvPolynomial (Fin (m + 1)) K
  rw [rotationalForm_succ, Submodule.coe_sum, Finset.mul_sum]
  rw [Finset.sum_eq_single j]
  · rw [Submodule.coe_smul, mul_smul_comm, exteriorPower.ιMulti_apply_coe]
    change _ • (ExteriorAlgebra.ι R (polyKaehlerBasis K (m + 1) j) *
      ExteriorAlgebra.ιMulti R m (polyKaehlerBasis K (m + 1) ∘ j.succAbove)) = _
    rw [ι_mul_ιMulti_succAbove, smul_smul]
    have hsq : ((-1 : R) ^ (j : ℕ) * P j) * (-1 : R) ^ (j : ℕ) = P j := by
      calc ((-1 : R) ^ (j : ℕ) * P j) * (-1 : R) ^ (j : ℕ)
          = ((-1 : R) ^ (j : ℕ) * (-1 : R) ^ (j : ℕ)) * P j := by ring
        _ = ((-1 : R) ^ 2) ^ (j : ℕ) * P j := by rw [← pow_add, ← two_mul, pow_mul]
        _ = P j := by rw [neg_one_sq, one_pow, one_mul]
    rw [hsq, exteriorPower.ιMulti_apply_coe]
  · intro i _ hij
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij.symm
    rw [Submodule.coe_smul, mul_smul_comm, exteriorPower.ιMulti_apply_coe, ← hk]
    change _ • (ExteriorAlgebra.ι R ((polyKaehlerBasis K (m + 1) ∘ i.succAbove) k) *
      ExteriorAlgebra.ιMulti R m (polyKaehlerBasis K (m + 1) ∘ i.succAbove)) = 0
    rw [ι_mul_ιMulti_eq_zero_of_mem, smul_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma rotationalForm_wedge_basis {K : Type*} [Field K] {m : ℕ}
    (P : Fin (m + 1) → MvPolynomial (Fin (m + 1)) K) (j : Fin (m + 1)) :
    (rotationalForm K (m + 1) P :
        ExteriorAlgebra (MvPolynomial (Fin (m + 1)) K) Ω[MvPolynomial (Fin (m + 1)) K⁄K]) *
      ExteriorAlgebra.ι (MvPolynomial (Fin (m + 1)) K) (polyKaehlerBasis K (m + 1) j) =
      ((-1 : MvPolynomial (Fin (m + 1)) K) ^ m * P j) •
        (exteriorPower.ιMulti (MvPolynomial (Fin (m + 1)) K) (m + 1)
          (polyKaehlerBasis K (m + 1)) :
        ExteriorAlgebra (MvPolynomial (Fin (m + 1)) K) Ω[MvPolynomial (Fin (m + 1)) K⁄K]) := by
  let R := MvPolynomial (Fin (m + 1)) K
  have hmem : (rotationalForm K (m + 1) P : ExteriorAlgebra R Ω[R⁄K]) ∈ ⋀[R]^m Ω[R⁄K] :=
    (rotationalForm K (m + 1) P).2
  have hcomm := ExteriorAlgebra.ι_mul_eq_neg_one_pow_smul_mul hmem (polyKaehlerBasis K (m + 1) j)
  have h1 := congrArg ((-1 : R) ^ m • ·) hcomm
  rw [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul,
    D_wedge_rotationalForm_basis, smul_smul] at h1
  exact h1.symm

/-- For a polynomial vector field `P` on `K^(m + 1)`, `df ∧ ω_X = X(f) dz₀ ∧ … ∧ dzₘ`
(`main.tex:689`, reversed order). -/
theorem D_wedge_rotationalForm_poly (K : Type*) [Field K] {m : ℕ}
    (P : Fin (m + 1) → MvPolynomial (Fin (m + 1)) K) (F : MvPolynomial (Fin (m + 1)) K) :
    ExteriorAlgebra.ι (MvPolynomial (Fin (m + 1)) K)
        (D K (MvPolynomial (Fin (m + 1)) K) F) *
        (rotationalForm K (m + 1) P :
          ExteriorAlgebra (MvPolynomial (Fin (m + 1)) K) Ω[MvPolynomial (Fin (m + 1)) K⁄K]) =
      polyVectorFieldDeriv K (m + 1) P F •
        (exteriorPower.ιMulti (MvPolynomial (Fin (m + 1)) K) (m + 1)
          (polyKaehlerBasis K (m + 1)) :
        ExteriorAlgebra (MvPolynomial (Fin (m + 1)) K) Ω[MvPolynomial (Fin (m + 1)) K⁄K]) := by
  let R := MvPolynomial (Fin (m + 1)) K
  have hD : D K R F =
      ∑ j : Fin (m + 1), MvPolynomial.pderiv j F • polyKaehlerBasis K (m + 1) j := by
    have hrep := ((polyKaehlerBasis K (m + 1)).sum_repr (D K R F)).symm
    refine hrep.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [polyKaehlerBasis_def, KaehlerDifferential.mvPolynomialBasis_repr_apply]
  rw [hD, map_sum, Finset.sum_mul, polyVectorFieldDeriv_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [LinearMap.map_smul, smul_mul_assoc, D_wedge_rotationalForm_basis, smul_smul, mul_comm]

/-- For a polynomial vector field `P` on `K^(m + 1)`,
`ω_X ∧ dF = ((-1) ^ m * X(F)) dz₀ ∧ … ∧ dzₘ` (correcting the missing `(-1)^(n-1)` sign at
`main.tex:689`). -/
theorem rotationalForm_wedge_D_poly (K : Type*) [Field K] {m : ℕ}
    (P : Fin (m + 1) → MvPolynomial (Fin (m + 1)) K) (F : MvPolynomial (Fin (m + 1)) K) :
    (rotationalForm K (m + 1) P :
        ExteriorAlgebra (MvPolynomial (Fin (m + 1)) K) Ω[MvPolynomial (Fin (m + 1)) K⁄K]) *
      ExteriorAlgebra.ι (MvPolynomial (Fin (m + 1)) K)
        (D K (MvPolynomial (Fin (m + 1)) K) F) =
      ((-1 : MvPolynomial (Fin (m + 1)) K) ^ m * polyVectorFieldDeriv K (m + 1) P F) •
        (exteriorPower.ιMulti (MvPolynomial (Fin (m + 1)) K) (m + 1)
          (polyKaehlerBasis K (m + 1)) :
        ExteriorAlgebra (MvPolynomial (Fin (m + 1)) K) Ω[MvPolynomial (Fin (m + 1)) K⁄K]) := by
  let R := MvPolynomial (Fin (m + 1)) K
  have hmem : (rotationalForm K (m + 1) P : ExteriorAlgebra R Ω[R⁄K]) ∈ ⋀[R]^m Ω[R⁄K] :=
    (rotationalForm K (m + 1) P).2
  have hcomm := ExteriorAlgebra.ι_mul_eq_neg_one_pow_smul_mul hmem (D K R F)
  have h1 := congrArg ((-1 : R) ^ m • ·) hcomm
  rw [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul,
    D_wedge_rotationalForm_poly, smul_smul] at h1
  exact h1.symm

private lemma exteriorPower_polyKaehlerBasis_univ (K : Type*) [Field K] (m : ℕ) :
    ((polyKaehlerBasis K (m + 1)).exteriorPower (m + 1)
        ⟨Finset.univ, Finset.card_univ.trans (Fintype.card_fin (m + 1))⟩ :
      ↥(⋀[MvPolynomial (Fin (m + 1)) K]^(m + 1) Ω[MvPolynomial (Fin (m + 1)) K⁄K])) =
      exteriorPower.ιMulti (MvPolynomial (Fin (m + 1)) K) (m + 1)
        (polyKaehlerBasis K (m + 1)) := by
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  have hemb : Finset.orderEmbOfFin (Finset.univ : Finset (Fin (m + 1)))
      (Finset.card_univ.trans (Fintype.card_fin (m + 1))) = RelEmbedding.refl (· ≤ ·) :=
    (Finset.orderEmbOfFin_unique' (Finset.card_univ.trans (Fintype.card_fin (m + 1)))
      (f := RelEmbedding.refl (· ≤ ·)) fun _ ↦ Finset.mem_univ _).symm
  congr 1; ext j
  change polyKaehlerBasis K (m + 1) ((Finset.orderEmbOfFin Finset.univ _ : Fin (m + 1) ↪o _) j) = _
  rw [hemb]; rfl

/-- Discrepancy witness for `main.tex:689`: over `ℚ` with `n = 2`, `P = ![0, 1]`, and `F = X 1`,
`ω_X ∧ dF = -(dz₀ ∧ dz₁) ≠ X(F) (dz₀ ∧ dz₁)`. -/
theorem rotationalForm_wedge_D_sign_erratum :
    let P : Fin 2 → MvPolynomial (Fin 2) ℚ := ![0, 1]
    let F : MvPolynomial (Fin 2) ℚ := X 1
    polyVectorFieldDeriv ℚ 2 P F = 1 ∧
      (rotationalForm ℚ 2 P :
          ExteriorAlgebra (MvPolynomial (Fin 2) ℚ) Ω[MvPolynomial (Fin 2) ℚ⁄ℚ]) *
        ExteriorAlgebra.ι (MvPolynomial (Fin 2) ℚ) (D ℚ (MvPolynomial (Fin 2) ℚ) F) =
        -(exteriorPower.ιMulti (MvPolynomial (Fin 2) ℚ) 2 (polyKaehlerBasis ℚ 2) :
          ExteriorAlgebra (MvPolynomial (Fin 2) ℚ) Ω[MvPolynomial (Fin 2) ℚ⁄ℚ]) ∧
      (rotationalForm ℚ 2 P :
          ExteriorAlgebra (MvPolynomial (Fin 2) ℚ) Ω[MvPolynomial (Fin 2) ℚ⁄ℚ]) *
        ExteriorAlgebra.ι (MvPolynomial (Fin 2) ℚ) (D ℚ (MvPolynomial (Fin 2) ℚ) F) ≠
        polyVectorFieldDeriv ℚ 2 P F •
          (exteriorPower.ιMulti (MvPolynomial (Fin 2) ℚ) 2 (polyKaehlerBasis ℚ 2) :
          ExteriorAlgebra (MvPolynomial (Fin 2) ℚ) Ω[MvPolynomial (Fin 2) ℚ⁄ℚ]) := by
  intro P F
  have hPF : polyVectorFieldDeriv ℚ 2 P F = 1 := by
    rw [polyVectorFieldDeriv_apply, Fin.sum_univ_two]
    simp [P, F]
  have hwedge : (rotationalForm ℚ 2 P :
        ExteriorAlgebra (MvPolynomial (Fin 2) ℚ) Ω[MvPolynomial (Fin 2) ℚ⁄ℚ]) *
      ExteriorAlgebra.ι (MvPolynomial (Fin 2) ℚ) (D ℚ (MvPolynomial (Fin 2) ℚ) F) =
      -(exteriorPower.ιMulti (MvPolynomial (Fin 2) ℚ) 2 (polyKaehlerBasis ℚ 2) :
        ExteriorAlgebra (MvPolynomial (Fin 2) ℚ) Ω[MvPolynomial (Fin 2) ℚ⁄ℚ]) := by
    rw [rotationalForm_wedge_D_poly ℚ (m := 1), hPF, pow_one, mul_one, neg_one_smul]
  refine ⟨hPF, hwedge, fun heq ↦ ?_⟩
  rw [hwedge, hPF, one_smul] at heq
  let s₀ : Set.powersetCard (Fin 2) 2 := ⟨Finset.univ, Finset.card_univ.trans (Fintype.card_fin 2)⟩
  let b := (polyKaehlerBasis ℚ 2).exteriorPower 2
  have hcoe : (b s₀ : ExteriorAlgebra (MvPolynomial (Fin 2) ℚ) Ω[MvPolynomial (Fin 2) ℚ⁄ℚ]) =
      (exteriorPower.ιMulti (MvPolynomial (Fin 2) ℚ) 2 (polyKaehlerBasis ℚ 2) :
        ExteriorAlgebra (MvPolynomial (Fin 2) ℚ) Ω[MvPolynomial (Fin 2) ℚ⁄ℚ]) :=
    congrArg Subtype.val (exteriorPower_polyKaehlerBasis_univ ℚ 1)
  have htwo : (2 : MvPolynomial (Fin 2) ℚ) • b s₀ = 0 := by
    apply Subtype.ext
    rw [Submodule.coe_smul, ZeroMemClass.coe_zero, two_smul, hcoe]
    nth_rw 1 [← heq]
    rw [neg_add_cancel]
  have hrepr := congrArg (fun ξ ↦ b.repr ξ s₀) htwo
  rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
    smul_eq_mul, mul_one, map_zero, Finsupp.zero_apply] at hrepr
  have hev := congrArg (MvPolynomial.eval (0 : Fin 2 → ℚ)) hrepr
  rw [map_ofNat, map_zero] at hev
  norm_num at hev

private lemma exterior_sum_mul_eq_smul_sum {S M : Type*} [CommRing S] [AddCommMonoid M]
    [Module S M] {ι : Type*} (s : Finset ι) (a : S) (b c : ι → S) (v : M) :
    (∑ j ∈ s, (b j * (a * c j)) • v) = (a * ∑ j ∈ s, b j * c j) • v := by
  rw [Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_left_comm]

/-- Rational rotational identity for `f ∈ K(z)`:
`ω_X ∧ df = ((-1) ^ m * X(f)) dz₀ ∧ … ∧ dzₘ`. -/
theorem toRatForm_rotationalForm_wedge_D_rat (K : Type*) [Field K] {m : ℕ}
    (P : Fin (m + 1) → MvPolynomial (Fin (m + 1)) K)
    (f : FractionRing (MvPolynomial (Fin (m + 1)) K)) :
    (toRatForm K (m + 1) m (rotationalForm K (m + 1) P) :
        ExteriorAlgebra (FractionRing (MvPolynomial (Fin (m + 1)) K))
          Ω[FractionRing (MvPolynomial (Fin (m + 1)) K)⁄K]) *
      ExteriorAlgebra.ι (FractionRing (MvPolynomial (Fin (m + 1)) K))
        (D K (FractionRing (MvPolynomial (Fin (m + 1)) K)) f) =
      ((-1 : FractionRing (MvPolynomial (Fin (m + 1)) K)) ^ m *
          ratVectorFieldDeriv K (m + 1) P f) •
        (exteriorPower.ιMulti (FractionRing (MvPolynomial (Fin (m + 1)) K)) (m + 1)
          (ratKaehlerBasis K (m + 1)) :
        ExteriorAlgebra (FractionRing (MvPolynomial (Fin (m + 1)) K))
          Ω[FractionRing (MvPolynomial (Fin (m + 1)) K)⁄K]) := by
  let R := MvPolynomial (Fin (m + 1)) K
  let S := FractionRing R
  let φ := IsScalarTower.toAlgHom K R S
  have hmap_vol : KaehlerDifferential.mapExterior φ
      (exteriorPower.ιMulti R (m + 1) (polyKaehlerBasis K (m + 1)) : ExteriorAlgebra R Ω[R⁄K]) =
      (exteriorPower.ιMulti S (m + 1) (ratKaehlerBasis K (m + 1)) : ExteriorAlgebra S Ω[S⁄K]) := by
    rw [exteriorPower.ιMulti_apply_coe, exteriorPower.ιMulti_apply_coe]
    have aux : ∀ {k : ℕ} (u : Fin k → Fin (m + 1)),
        KaehlerDifferential.mapExterior φ
          (ExteriorAlgebra.ιMulti R k (fun j ↦ polyKaehlerBasis K (m + 1) (u j))) =
        ExteriorAlgebra.ιMulti S k (fun j ↦ ratKaehlerBasis K (m + 1) (u j)) := by
      intro k u; induction k with
      | zero => simp [ExteriorAlgebra.ιMulti_zero_apply]
      | succ k ih =>
        rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_succ_apply, map_mul,
          KaehlerDifferential.mapExterior_ι, mapSemilinear_polyKaehlerBasis]
        congr 1; exact ih (Matrix.vecTail u)
    exact aux id
  have hbasis : ∀ j : Fin (m + 1),
      (toRatForm K (m + 1) m (rotationalForm K (m + 1) P) : ExteriorAlgebra S Ω[S⁄K]) *
        ExteriorAlgebra.ι S (ratKaehlerBasis K (m + 1) j) =
      ((-1 : S) ^ m * algebraMap R S (P j)) •
        (exteriorPower.ιMulti S (m + 1) (ratKaehlerBasis K (m + 1)) :
          ExteriorAlgebra S Ω[S⁄K]) := fun j ↦ by
    have hm := congrArg (KaehlerDifferential.mapExterior φ) (rotationalForm_wedge_basis P j)
    rw [map_mul, KaehlerDifferential.mapExterior_ι, mapSemilinear_polyKaehlerBasis,
      KaehlerDifferential.mapExterior_smul, map_mul, map_pow, map_neg, map_one, hmap_vol,
      ← coe_toRatForm_apply] at hm
    exact hm
  let b : Fin (m + 1) → S := fun j ↦ (ratKaehlerBasis K (m + 1)).repr (D K S f) j
  let c : Fin (m + 1) → S := fun j ↦ algebraMap R S (P j)
  let vol : ExteriorAlgebra S Ω[S⁄K] :=
    exteriorPower.ιMulti S (m + 1) (ratKaehlerBasis K (m + 1))
  have hDf : D K S f = ∑ j : Fin (m + 1), b j • ratKaehlerBasis K (m + 1) j :=
    ((ratKaehlerBasis K (m + 1)).sum_repr (D K S f)).symm
  have hXf : ratVectorFieldDeriv K (m + 1) P f = ∑ j : Fin (m + 1), b j * c j := by
    rw [ratVectorFieldDeriv_eq_constr_D]; conv_lhs => rw [hDf]
    simp only [map_sum, map_smul, Module.Basis.constr_basis, smul_eq_mul]; rfl
  have hlhs : (toRatForm K (m + 1) m (rotationalForm K (m + 1) P) : ExteriorAlgebra S Ω[S⁄K]) *
        ExteriorAlgebra.ι S (D K S f) =
      ∑ j : Fin (m + 1), (b j * ((-1 : S) ^ m * c j)) • vol := by
    conv_lhs => rw [hDf]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [LinearMap.map_smul, mul_smul_comm, hbasis j]
    exact smul_smul _ _ _
  have hmid := exterior_sum_mul_eq_smul_sum Finset.univ ((-1 : S) ^ m) b c vol
  change (toRatForm K (m + 1) m (rotationalForm K (m + 1) P) : ExteriorAlgebra S Ω[S⁄K]) *
      ExteriorAlgebra.ι S (D K S f) =
    ((-1 : S) ^ m * ratVectorFieldDeriv K (m + 1) P f) • vol
  rw [hlhs, hXf]
  exact hmid

/-- Degree bound for `rotationalForm`: if `∀ j, (P j).totalDegree ≤ d`, then
`rotationalForm K n P ∈ polyFormsOfDegree K n (n - 1) d`. -/
theorem rotationalForm_mem_polyFormsOfDegree (K : Type*) [Field K] {n d : ℕ}
    {P : Fin n → MvPolynomial (Fin n) K} (hP : ∀ j, (P j).totalDegree ≤ d) :
    rotationalForm K n P ∈ polyFormsOfDegree K n (n - 1) d := by
  cases n with
  | zero => rw [rotationalForm_zero]; exact (polyFormsOfDegree K 0 0 d).zero_mem
  | succ m =>
    rw [rotationalForm_succ]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [mem_polyFormsOfDegree_iff]; intro s
    let b := polyKaehlerBasis K (m + 1)
    let s' : Set.powersetCard (Fin (m + 1)) m := s
    change (b.exteriorPower m).repr
        (((-1 : MvPolynomial (Fin (m + 1)) K) ^ (i : ℕ) * P i) •
          exteriorPower.ιMulti (MvPolynomial (Fin (m + 1)) K) m
            (fun j : Fin m ↦ b (i.succAbove j))) s' ∈
      MvPolynomial.restrictTotalDegree (Fin (m + 1)) K d
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, exteriorPower.basis_repr_apply,
      exteriorPower.ιMultiDual_apply_ιMulti]
    let M0 : Matrix (Fin m) (Fin m) K := Matrix.of fun a j ↦
      if (Set.powersetCard.ofFinEmbEquiv.symm s' j : Fin (m + 1)) = i.succAbove a then 1 else 0
    have hmat : Matrix.of (fun a j ↦ b.coord (Set.powersetCard.ofFinEmbEquiv.symm s' j)
        (b (i.succAbove a))) = MvPolynomial.C.mapMatrix M0 := by
      refine Matrix.ext fun a j ↦ ?_
      simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
        Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, apply_ite,
        map_one, map_zero, M0]
      by_cases h : (Set.powersetCard.ofFinEmbEquiv.symm s' j : Fin (m + 1)) = i.succAbove a
      · simp [h]
      · simp [h, Ne.symm h]
    rw [hmat, ← RingHom.map_det, MvPolynomial.mem_restrictTotalDegree]
    have hneg : ((-1 : MvPolynomial (Fin (m + 1)) K) ^ (i : ℕ)) =
        MvPolynomial.C ((-1 : K) ^ (i : ℕ)) := by simp [map_pow]
    have hm1 := MvPolynomial.totalDegree_mul
      ((-1 : MvPolynomial (Fin (m + 1)) K) ^ (i : ℕ) * P i) (MvPolynomial.C M0.det)
    have hm2 := MvPolynomial.totalDegree_mul
      (MvPolynomial.C ((-1 : K) ^ (i : ℕ))) (P i)
    rw [MvPolynomial.totalDegree_C, add_zero] at hm1
    rw [MvPolynomial.totalDegree_C, zero_add, ← hneg] at hm2
    exact le_trans hm1 (le_trans hm2 (hP i))

/-- Invariance of a polynomial `F` by a polynomial vector field `P` on `K^n` is equivalent to
invariance of `F` by the rotational `(n - 1)`-form `rotationalForm K n P` (`main.tex:691`). -/
theorem isVectorFieldInvariantPoly_iff_form (K : Type*) [Field K] {n : ℕ}
    (P : Fin n → MvPolynomial (Fin n) K) (F : MvPolynomial (Fin n) K) :
    IsVectorFieldInvariantPoly K n P F ↔
      IsInvariantPoly K n (rotationalForm K n P) F := by
  cases n with
  | zero =>
    have hD0 : D K (MvPolynomial (Fin 0) K) F = 0 :=
      (D_poly_eq_zero_iff_forall_pderiv K 0 F).mpr fun j ↦ j.elim0
    rw [isVectorFieldInvariantPoly_iff, isInvariantPoly_iff]
    simp [hD0]
  | succ m =>
    let R := MvPolynomial (Fin (m + 1)) K
    rw [isVectorFieldInvariantPoly_iff, isInvariantPoly_iff]
    constructor
    · rintro ⟨hD, ⟨Q, hQ⟩⟩
      refine ⟨hD, ((-1 : R) ^ m * Q) • exteriorPower.ιMulti R (m + 1)
        (polyKaehlerBasis K (m + 1)), ?_⟩
      change (rotationalForm K (m + 1) P : ExteriorAlgebra R Ω[R⁄K]) *
          ExteriorAlgebra.ι R (D K R F) =
        F • ((((-1 : R) ^ m * Q) • exteriorPower.ιMulti R (m + 1)
          (polyKaehlerBasis K (m + 1)) : ↥(⋀[R]^(m + 1) Ω[R⁄K])) : ExteriorAlgebra R Ω[R⁄K])
      rw [rotationalForm_wedge_D_poly, hQ, Submodule.coe_smul, smul_smul]
      congr 1; ring
    · rintro ⟨hD, ⟨Θ, hΘ⟩⟩
      refine ⟨hD, ?_⟩
      let s₀ : Set.powersetCard (Fin (m + 1)) (m + 1) :=
        ⟨Finset.univ, Finset.card_univ.trans (Fintype.card_fin (m + 1))⟩
      let b := (polyKaehlerBasis K (m + 1)).exteriorPower (m + 1)
      have hsub : ((-1 : R) ^ m * polyVectorFieldDeriv K (m + 1) P F) •
          exteriorPower.ιMulti R (m + 1) (polyKaehlerBasis K (m + 1)) = F • Θ := by
        apply Subtype.ext
        rw [Submodule.coe_smul, Submodule.coe_smul, ← rotationalForm_wedge_D_poly, hΘ]
      rw [← exteriorPower_polyKaehlerBasis_univ K m] at hsub
      have hrepr := congrArg (fun ξ ↦ b.repr ξ s₀) hsub
      rw [map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply,
        show b s₀ = ((polyKaehlerBasis K (m + 1)).exteriorPower (m + 1) s₀) from rfl,
        Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, smul_eq_mul, mul_one] at hrepr
      refine ⟨(-1 : R) ^ m * b.repr Θ s₀, ?_⟩
      have hm := congrArg ((-1 : R) ^ m * ·) hrepr
      have hsq : (-1 : R) ^ m * (-1 : R) ^ m = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      rw [← mul_assoc, hsq, one_mul] at hm
      rw [hm]; ring

/-- A rational function `f ∈ K(z)` is a rational first integral of a polynomial vector field `P` on
`K^n` iff it is a rational first integral of `rotationalForm K n P` (`main.tex:691`). -/
theorem isVectorFieldRationalFirstIntegral_iff_form (K : Type*) [Field K] {n : ℕ}
    (P : Fin n → MvPolynomial (Fin n) K) (f : FractionRing (MvPolynomial (Fin n) K)) :
    IsVectorFieldRationalFirstIntegral K n P f ↔
      IsRationalFirstIntegral K n (toRatForm K n (n - 1) (rotationalForm K n P)) f := by
  cases n with
  | zero =>
    have hD0 : D K (FractionRing (MvPolynomial (Fin 0) K)) f = 0 := by
      apply (ratKaehlerBasis K 0).repr.injective; ext j; exact j.elim0
    rw [isVectorFieldRationalFirstIntegral_iff, isRationalFirstIntegral_iff]
    simp [hD0]
  | succ m =>
    let S := FractionRing (MvPolynomial (Fin (m + 1)) K)
    rw [isVectorFieldRationalFirstIntegral_iff, isRationalFirstIntegral_iff]
    refine and_congr_right fun _ ↦ ?_
    change ratVectorFieldDeriv K (m + 1) P f = 0 ↔
      (toRatForm K (m + 1) m (rotationalForm K (m + 1) P) : ExteriorAlgebra S Ω[S⁄K]) *
        ExteriorAlgebra.ι S (D K S f) = 0
    rw [toRatForm_rotationalForm_wedge_D_rat]
    have hvol : (exteriorPower.ιMulti S (m + 1) (ratKaehlerBasis K (m + 1)) :
        ExteriorAlgebra S Ω[S⁄K]) ≠ 0 := fun h0 ↦
      (exteriorPower.ιMulti_ne_zero_iff (K := S) (ratKaehlerBasis K (m + 1))).mpr
        (ratKaehlerBasis K (m + 1)).linearIndependent (Subtype.ext h0)
    constructor
    · intro hXf; rw [hXf, mul_zero, zero_smul]
    · intro hsm
      have h0 := (smul_eq_zero.mp hsm).resolve_right hvol
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero m (neg_ne_zero.mpr one_ne_zero))

end VectorFieldForms

section InfiniteFactorsAndInvariants

private lemma isUnit_mvPoly_iff {K : Type*} [Field K] {n : ℕ} (u : MvPolynomial (Fin n) K) :
    IsUnit u ↔ ∃ c : K, c ≠ 0 ∧ u = MvPolynomial.C c := by
  constructor
  · intro hu
    obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
    have hdeg := congrArg MvPolynomial.totalDegree hv
    rw [MvPolynomial.totalDegree_mul_of_isDomain hu.ne_zero (fun h0 ↦ by simp [h0] at hv),
      MvPolynomial.totalDegree_one] at hdeg
    have huC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (by omega : u.totalDegree = 0)
    exact ⟨u.coeff 0, fun hc ↦ hu.ne_zero (by rw [huC, hc, map_zero]), huC⟩
  · rintro ⟨c, hc0, rfl⟩
    exact isUnit_iff_exists_inv.mpr ⟨MvPolynomial.C c⁻¹, by rw [← map_mul, mul_inv_cancel₀ hc0,
      map_one]⟩

private lemma one_le_totalDegree_of_irreducible {K : Type*} [Field K] {n : ℕ}
    {π : MvPolynomial (Fin n) K} (hπ : Irreducible π) : 1 ≤ π.totalDegree := by
  by_contra hlt
  have hπC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (by omega : π.totalDegree = 0)
  exact hπ.not_isUnit ((isUnit_mvPoly_iff _).mpr
    ⟨π.coeff 0, fun h0 ↦ hπ.ne_zero (by rw [hπC, h0, map_zero]), hπC⟩)

private lemma D_poly_ne_zero_of_D_rat {K : Type*} [Field K] {n : ℕ} (G : MvPolynomial (Fin n) K)
    (hD : D K (FractionRing (MvPolynomial (Fin n) K))
      (algebraMap (MvPolynomial (Fin n) K) _ G) ≠ 0) :
    D K (MvPolynomial (Fin n) K) G ≠ 0 := by
  intro h0
  let φ := IsScalarTower.toAlgHom K (MvPolynomial (Fin n) K)
    (FractionRing (MvPolynomial (Fin n) K))
  apply hD
  change D K (FractionRing (MvPolynomial (Fin n) K)) (φ G) = 0
  rw [← KaehlerDifferential.mapSemilinear_D φ G, h0, map_zero]

private lemma not_dvd_multiplicity_prod_left {K : Type*} [Field K] {n : ℕ}
    {π A B : MvPolynomial (Fin n) K} (hπ : Irreducible π) (hA0 : A ≠ 0) (hB0 : B ≠ 0)
    (hnd : ¬ π ∣ A) :
    multiplicity π (A * B) = multiplicity π B := by
  have hfin : FiniteMultiplicity π (A * B) :=
    FiniteMultiplicity.of_not_isUnit hπ.not_isUnit (mul_ne_zero hA0 hB0)
  have hm0 : multiplicity π A = 0 := by
    by_contra hne
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
    have hpow := pow_multiplicity_dvd π A
    rw [hk] at hpow
    exact hnd (dvd_trans (dvd_pow_self π (Nat.succ_ne_zero k)) hpow)
  rw [multiplicity_mul (UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ) hfin, hm0, zero_add]

private lemma exists_irred_D_ne_zero_not_dvd_multiplicity (K : Type*) [Field K] {n p : ℕ}
    [CharP K p] :
    ∀ (d : ℕ) (A : MvPolynomial (Fin n) K), A.totalDegree ≤ d → A ≠ 0 →
      D K (MvPolynomial (Fin n) K) A ≠ 0 →
      ∃ π : MvPolynomial (Fin n) K,
        Irreducible π ∧ π ∣ A ∧ D K (MvPolynomial (Fin n) K) π ≠ 0 ∧ ¬ p ∣ multiplicity π A := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro A hd hA0 hDA
    let R := MvPolynomial (Fin n) K
    have hnu : ¬ IsUnit A := fun hu ↦ by
      obtain ⟨c, _, rfl⟩ := (isUnit_mvPoly_iff A).mp hu
      exact hDA (by rw [MvPolynomial.C_eq_algebraMap, Derivation.map_algebraMap])
    obtain ⟨π, hπ, hπA⟩ := WfDvdMonoid.exists_irreducible_factor hnu hA0
    have hfin : FiniteMultiplicity π A := FiniteMultiplicity.of_not_isUnit hπ.not_isUnit hA0
    let k := multiplicity π A
    have hk1 : 1 ≤ k := hfin.pow_dvd_iff_le_multiplicity.mp (by simpa using hπA)
    obtain ⟨B, hB⟩ := pow_multiplicity_dvd π A
    have hB0 : B ≠ 0 := fun h0 ↦ hA0 (by rw [hB, h0, mul_zero])
    have hπB : ¬ π ∣ B := fun ⟨Q, hQ⟩ ↦ by
      have hpow : π ^ (k + 1) ∣ A := ⟨Q, by rw [hB, hQ, pow_succ']; ring⟩
      have hle := hfin.pow_dvd_iff_le_multiplicity.mp hpow
      omega
    by_cases hgood : D K R π ≠ 0 ∧ ¬ p ∣ k
    · exact ⟨π, hπ, hπA, hgood.1, hgood.2⟩
    · have hDπk : D K R (π ^ k) = 0 := by
        rw [D_poly_eq_zero_iff_forall_pderiv]; intro j
        rw [Derivation.leibniz_pow]
        rcases Classical.em (D K R π = 0) with hDπ0 | hDπ_ne
        · rw [(D_poly_eq_zero_iff_forall_pderiv K n π).mp hDπ0 j, smul_zero, nsmul_zero]
        · have hpk : p ∣ k := by tauto
          obtain ⟨t, hk⟩ := hpk
          rw [hk, ← Nat.cast_smul_eq_nsmul R, Nat.cast_mul, CharP.cast_eq_zero, zero_mul,
            zero_smul]
      have hDB : D K R B ≠ 0 := fun hDB0 ↦ hDA <| by
        rw [hB, Derivation.leibniz, hDπk, hDB0, smul_zero, smul_zero, add_zero]
      have hBdeg : B.totalDegree < d := by
        have hpow_split : π ^ k = π * π ^ (k - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ']
        have hmul_deg := congrArg MvPolynomial.totalDegree hB
        rw [MvPolynomial.totalDegree_mul_of_isDomain (pow_ne_zero k hπ.ne_zero) hB0, hpow_split,
          MvPolynomial.totalDegree_mul_of_isDomain hπ.ne_zero (pow_ne_zero (k - 1) hπ.ne_zero)]
          at hmul_deg
        have hπdeg := one_le_totalDegree_of_irreducible hπ
        omega
      obtain ⟨q, hq, hqB, hDq, hqm⟩ := ih B.totalDegree hBdeg B le_rfl hB0 hDB
      have hnqπ : ¬ q ∣ π := fun hqπ ↦
        hπB (dvd_trans (hq.associated_of_dvd hπ hqπ).symm.dvd hqB)
      have hnqπk : ¬ q ∣ π ^ k := fun hdiv ↦
        hnqπ ((UniqueFactorizationMonoid.irreducible_iff_prime.mp hq).dvd_of_dvd_pow hdiv)
      have hmult : multiplicity q A = multiplicity q B := by
        rw [hB]; exact not_dvd_multiplicity_prod_left hq (pow_ne_zero k hπ.ne_zero) hB0 hnqπk
      exact ⟨q, hq, dvd_trans hqB ⟨π ^ k, by rw [hB]; ring⟩, hDq, by rwa [hmult]⟩

/-- Refutation of Lemma 5.5 (`main.tex:704-706`) when `H = 0`: over `ZMod 2`, `P = X 0`, `Q = 1`,
`H = 0` satisfy `d(P/Q) ≠ 0`, yet `P + (H * P)^2 * Q = X 0` admits no non-`∂`-constant factor
coprime to `H = 0`. -/
theorem lemma_infinite_factor_H_zero_erratum :
    let P : MvPolynomial (Fin 1) (ZMod 2) := X 0
    let Q : MvPolynomial (Fin 1) (ZMod 2) := 1
    let H : MvPolynomial (Fin 1) (ZMod 2) := 0
    D (ZMod 2) (FractionRing (MvPolynomial (Fin 1) (ZMod 2)))
        (algebraMap _ _ P / algebraMap _ _ Q) ≠ 0 ∧
      P + (H * P) ^ 2 * Q = X 0 ∧
      ¬ ∃ G : MvPolynomial (Fin 1) (ZMod 2),
        G ∣ P + (H * P) ^ 2 * Q ∧ D (ZMod 2) (MvPolynomial (Fin 1) (ZMod 2)) G ≠ 0 ∧
          IsCoprime H G := by
  intro P Q H
  refine ⟨?_, by simp [P, Q, H], ?_⟩
  · intro h0
    have h1 := congrArg (fun ξ ↦ (ratKaehlerBasis (ZMod 2) 1).repr ξ 0) h0
    simp only [P, Q, map_one, div_one, ratKaehlerBasis_repr_D_algebraMap,
      MvPolynomial.pderiv_X_self, map_zero, Finsupp.zero_apply] at h1
    exact one_ne_zero h1
  · rintro ⟨G, -, hDG, hcop⟩
    rw [show H = 0 from rfl, isCoprime_zero_left] at hcop
    obtain ⟨c, _, rfl⟩ := (isUnit_mvPoly_iff G).mp hcop
    exact hDG (by rw [MvPolynomial.C_eq_algebraMap, Derivation.map_algebraMap])

/-- Repaired infinite-factor witness (Lemma 5.5, `main.tex:704-720`, requiring `H ≠ 0`): for
`f = P / Q` with `df ≠ 0` and `H ≠ 0`, `G = 1 + H ^ p * P ^ (p - 1) * Q` divides
`P + (H * P) ^ p * Q = P * G`, is coprime to both `H` and `P`, satisfies `dG ≠ 0`, and admits an
irreducible factor `π ∣ G` with `dπ ≠ 0`, `¬ p ∣ multiplicity π G`, `¬ π ∣ H`, and `¬ π ∣ P`. -/
theorem lemma_infinite_factor_witness (K : Type*) [Field K] {n p : ℕ} [Fact p.Prime] [CharP K p]
    {P Q H : MvPolynomial (Fin n) K} (hH : H ≠ 0)
    (hdf : D K (FractionRing (MvPolynomial (Fin n) K))
      (algebraMap (MvPolynomial (Fin n) K) _ P / algebraMap (MvPolynomial (Fin n) K) _ Q) ≠ 0) :
    let G : MvPolynomial (Fin n) K := 1 + H ^ p * P ^ (p - 1) * Q
    P + (H * P) ^ p * Q = P * G ∧ IsCoprime H G ∧ IsCoprime P G ∧
      D K (MvPolynomial (Fin n) K) G ≠ 0 ∧
      ∃ π : MvPolynomial (Fin n) K,
        Irreducible π ∧ π ∣ G ∧ D K (MvPolynomial (Fin n) K) π ≠ 0 ∧
          ¬ p ∣ multiplicity π G ∧ ¬ π ∣ H ∧ ¬ π ∣ P := by
  intro G
  let R := MvPolynomial (Fin n) K
  let S := FractionRing R
  have hp_pos : 1 ≤ p := Nat.Prime.one_lt Fact.out |>.le
  have hp_two : 2 ≤ p := Nat.Prime.two_le Fact.out
  have hP0 : P ≠ 0 := fun h0 ↦ hdf (by simp [h0])
  have hPQ : P + (H * P) ^ p * Q = P * G := by
    have hpow : P ^ p = P * P ^ (p - 1) := by
      nth_rw 1 [← Nat.sub_add_cancel hp_pos]; rw [pow_succ']
    dsimp [G]; rw [mul_pow, hpow]; ring
  have hcop_HG : IsCoprime H G := by
    refine ⟨-(H ^ (p - 1) * P ^ (p - 1) * Q), 1, ?_⟩
    have hpow : H ^ p = H * H ^ (p - 1) := by
      nth_rw 1 [← Nat.sub_add_cancel hp_pos]; rw [pow_succ']
    dsimp [G]; rw [hpow]; ring
  have hcop_PG : IsCoprime P G := by
    refine ⟨-(H ^ p * P ^ (p - 2) * Q), 1, ?_⟩
    have hpow : P ^ (p - 1) = P * P ^ (p - 2) := by
      rw [show p - 1 = (p - 2) + 1 by omega, pow_succ']
    dsimp [G]; rw [hpow]; ring
  let alg : R →+* S := algebraMap R S
  have hf_ne : alg P / alg Q ≠ 0 := fun h0 ↦ hdf (by rw [h0, map_zero])
  have halgP : alg P ≠ 0 := rat_alg_ne_zero hP0
  have halgHP : (alg (H * P)) ^ p ≠ 0 := pow_ne_zero p (rat_alg_ne_zero (mul_ne_zero hH hP0))
  have hG_S : alg G = 1 + (alg (H * P)) ^ p * (alg P / alg Q)⁻¹ := by
    have hpow : alg P ^ p = alg P * alg P ^ (p - 1) := by
      nth_rw 1 [← Nat.sub_add_cancel hp_pos]; rw [pow_succ']
    dsimp [G]; simp only [map_add, map_one, map_mul, map_pow, mul_pow, inv_div]
    rw [hpow]; field_simp [halgP]
  have hD_finv : D K S (alg P / alg Q)⁻¹ ≠ 0 := fun h0 ↦ hdf <| by
    have hinv := congrArg (D K S) (inv_mul_cancel₀ hf_ne)
    rw [Derivation.leibniz, h0, smul_zero, add_zero, Derivation.map_one_eq_zero] at hinv
    have hinv' := congrArg ((alg P / alg Q) • ·) hinv
    rwa [smul_smul, mul_inv_cancel₀ hf_ne, one_smul, smul_zero] at hinv'
  have hD_const : D K S ((alg (H * P)) ^ p) = 0 := by
    rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul S p, CharP.cast_eq_zero, zero_smul]
  have hDG_S : D K S (alg G) ≠ 0 := fun h0 ↦ hD_finv <| by
    rw [hG_S, map_add, Derivation.map_one_eq_zero, zero_add, Derivation.leibniz, hD_const,
      smul_zero, add_zero] at h0
    have hsm := congrArg (((alg (H * P)) ^ p)⁻¹ • ·) h0
    rwa [smul_smul, inv_mul_cancel₀ halgHP, one_smul, smul_zero] at hsm
  have hDG : D K R G ≠ 0 := D_poly_ne_zero_of_D_rat G hDG_S
  have hG0 : G ≠ 0 := fun h0 ↦ hDG (by rw [h0, map_zero])
  obtain ⟨π, hπ, hπG, hDπ, hmult⟩ :=
    exists_irred_D_ne_zero_not_dvd_multiplicity K G.totalDegree G le_rfl hG0 hDG
  have hnH : ¬ π ∣ H := fun hπH ↦ hπ.not_isUnit (hcop_HG.isUnit_of_dvd' hπH hπG)
  have hnP : ¬ π ∣ P := fun hπP ↦ hπ.not_isUnit (hcop_PG.isUnit_of_dvd' hπP hπG)
  exact ⟨hPQ, hcop_HG, hcop_PG, hDG, π, hπ, hπG, hDπ, hmult, hnH, hnP⟩

/-- Positive-characteristic infinite-factors lemma (Lemma 5.6, `main.tex:723-729`): given
`f = P / Q ∈ K(z)` with `df ≠ 0`, there is an infinite sequence `(F_k, λ_k)` of pairwise distinct
non-`∂`-constant irreducible polynomials `F_k` and polynomial differential constants `λ_k ∈ K[z^p]`
such that `F_k ∣ P + λ_k Q` and `¬ p ∣ multiplicity (F_k) (P + λ_k Q)`. -/
theorem lemma_infiniteFactors_charP (K : Type*) [Field K] {n p : ℕ} [Fact p.Prime] [CharP K p]
    {P Q : MvPolynomial (Fin n) K}
    (hdf : D K (FractionRing (MvPolynomial (Fin n) K))
      (algebraMap (MvPolynomial (Fin n) K) _ P / algebraMap (MvPolynomial (Fin n) K) _ Q) ≠ 0) :
    ∃ (F : ℕ → MvPolynomial (Fin n) K) (lam : ℕ → MvPolynomial (Fin n) K),
      (∀ k, lam k ∈ polyDiffConstants K n p) ∧
      (∀ k, Irreducible (F k)) ∧
      (∀ k, D K (MvPolynomial (Fin n) K) (F k) ≠ 0) ∧
      (∀ k, F k ∣ P + lam k * Q) ∧
      (∀ k, ¬ p ∣ multiplicity (F k) (P + lam k * Q)) ∧
      Pairwise (fun i j ↦ DistinctIrreds K n (F i) (F j)) := by
  classical
  let R := MvPolynomial (Fin n) K
  let Inv (l : List (R × R)) : Prop :=
    (∀ e ∈ l, e.2 ∈ polyDiffConstants K n p ∧ Irreducible e.1 ∧ D K R e.1 ≠ 0 ∧
      e.1 ∣ P + e.2 * Q ∧ ¬ p ∣ multiplicity e.1 (P + e.2 * Q)) ∧
    l.Pairwise (fun a b ↦ DistinctIrreds K n a.1 b.1)
  have hstep : ∀ l : List (R × R), Inv l →
      ∃ next : R × R, Inv (l ++ [next]) := by
    rintro l ⟨hl_mem, hl_pw⟩
    let H : R := (l.map Prod.fst).prod
    have hH0 : H ≠ 0 := List.prod_ne_zero (by
      simp only [List.mem_map]
      rintro ⟨e, he, h0⟩
      exact (hl_mem e he).2.1.ne_zero h0)
    obtain ⟨hPQ, _, _, _, π, hπ, hπG, hDπ, hmult, hnH, hnP⟩ :=
      lemma_infinite_factor_witness K hH0 hdf
    have hP0 : P ≠ 0 := fun h0 ↦ hdf (by simp [h0])
    have hG0 : 1 + H ^ p * P ^ (p - 1) * Q ≠ 0 := fun h0 ↦ hmult <| by
      rw [h0]; simp [dvd_zero]
    have hmult' : ¬ p ∣ multiplicity π (P + (H * P) ^ p * Q) := by
      rwa [hPQ, not_dvd_multiplicity_prod_left hπ hP0 hG0 hnP]
    have hlam : (H * P) ^ p ∈ polyDiffConstants K n p := by
      rw [← D_poly_eq_zero_iff K n p, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul R p,
        show (p : R) = algebraMap K R (p : K) from (map_natCast (algebraMap K R) p).symm,
        CharP.cast_eq_zero K p, map_zero, zero_smul]
    refine ⟨(π, (H * P) ^ p), ?_, ?_⟩
    · intro e he
      rcases List.mem_append.mp he with he_l | he_next
      · exact hl_mem e he_l
      · obtain rfl := List.mem_singleton.mp he_next
        exact ⟨hlam, hπ, hDπ, hPQ ▸ dvd_mul_of_dvd_right hπG P, hmult'⟩
    · rw [List.pairwise_append]
      refine ⟨hl_pw, List.pairwise_singleton _ _, fun a ha b hb ↦ ?_⟩
      obtain rfl := List.mem_singleton.mp hb
      rw [distinctIrreds_iff]
      intro hassoc
      have hπa : π ∣ a.1 := hassoc.symm.dvd
      have haH : a.1 ∣ H := List.dvd_prod (List.mem_map_of_mem ha)
      exact hnH (dvd_trans hπa haH)
  let seq : (k : ℕ) → { l : List (R × R) // l.length = k ∧ Inv l } :=
    @Nat.rec (fun k ↦ { l : List (R × R) // l.length = k ∧ Inv l })
      ⟨[], rfl, by simp [Inv]⟩ fun _ s ↦
      ⟨s.1 ++ [Classical.choose (hstep s.1 s.2.2)], by simp [s.2.1],
        Classical.choose_spec (hstep s.1 s.2.2)⟩
  have hget : ∀ {i k : ℕ} (hik : i + 1 ≤ k) (hk : i < (seq k).1.length)
      (hi : i < (seq (i + 1)).1.length), (seq k).1[i] = (seq (i + 1)).1[i] := by
    intro i k hik hk hi
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.lt_or_eq_of_le hik with hlt | heq
      · have hlt' : i + 1 ≤ k := Nat.lt_succ_iff.mp hlt
        have hk' : i < (seq k).1.length := (seq k).2.1.symm ▸ by omega
        calc (seq (k + 1)).1[i]
            = (seq k).1[i] := List.getElem_append_left hk'
          _ = (seq (i + 1)).1[i] := ih hlt' hk'
      · obtain rfl : i = k := Nat.succ_inj.mp heq
        rfl
  let F : ℕ → R := fun k ↦ ((seq (k + 1)).1[k]'(by rw [(seq (k + 1)).2.1]; omega)).1
  let lam : ℕ → R := fun k ↦ ((seq (k + 1)).1[k]'(by rw [(seq (k + 1)).2.1]; omega)).2
  have hspec : ∀ k, (F k, lam k) ∈ (seq (k + 1)).1 :=
    fun k ↦ List.getElem_mem (by rw [(seq (k + 1)).2.1]; omega)
  refine ⟨F, lam, fun k ↦ ((seq (k + 1)).2.2.1 _ (hspec k)).1,
    fun k ↦ ((seq (k + 1)).2.2.1 _ (hspec k)).2.1,
    fun k ↦ ((seq (k + 1)).2.2.1 _ (hspec k)).2.2.1,
    fun k ↦ ((seq (k + 1)).2.2.1 _ (hspec k)).2.2.2.1,
    fun k ↦ ((seq (k + 1)).2.2.1 _ (hspec k)).2.2.2.2, ?_⟩
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · have hi' : i < (seq (j + 1)).1.length := (seq (j + 1)).2.1.symm ▸ by omega
    have hj' : j < (seq (j + 1)).1.length := (seq (j + 1)).2.1.symm ▸ Nat.lt_succ_self j
    have hi0 : i < (seq (i + 1)).1.length := (seq (i + 1)).2.1.symm ▸ Nat.lt_succ_self i
    have hpw := List.pairwise_iff_getElem.mp (seq (j + 1)).2.2.2 i j hi' hj' hlt
    rwa [hget (by omega) hi' hi0] at hpw
  · have hj' : j < (seq (i + 1)).1.length := (seq (i + 1)).2.1.symm ▸ by omega
    have hi' : i < (seq (i + 1)).1.length := (seq (i + 1)).2.1.symm ▸ Nat.lt_succ_self i
    have hj0 : j < (seq (j + 1)).1.length := (seq (j + 1)).2.1.symm ▸ Nat.lt_succ_self j
    have hpw := List.pairwise_iff_getElem.mp (seq (i + 1)).2.2.2 j i hj' hi' hlt
    rw [hget (by omega) hj' hj0] at hpw
    rw [distinctIrreds_iff] at hpw ⊢
    exact fun h ↦ hpw h.symm

/-- Factors a pair `(P, Q)` of polynomials in `K[z]` with `Q ≠ 0` as `(G * P₀, G * Q₀)` where
`G ≠ 0`, `Q₀ ≠ 0`, and `P₀, Q₀` share no irreducible common factor. -/
theorem exists_coprime_pair_mvPoly {K : Type*} [Field K] {n : ℕ} :
    ∀ (d : ℕ) (P Q : MvPolynomial (Fin n) K), Q.totalDegree ≤ d → Q ≠ 0 →
      ∃ G P₀ Q₀ : MvPolynomial (Fin n) K,
        G ≠ 0 ∧ Q₀ ≠ 0 ∧ P = G * P₀ ∧ Q = G * Q₀ ∧
          ∀ π : MvPolynomial (Fin n) K, Irreducible π → ¬ (π ∣ P₀ ∧ π ∣ Q₀) := by
  classical
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro P Q hQd hQ0
    by_cases hcop : ∀ π : MvPolynomial (Fin n) K, Irreducible π → ¬ (π ∣ P ∧ π ∣ Q)
    · exact ⟨1, P, Q, one_ne_zero, hQ0, (one_mul P).symm, (one_mul Q).symm, hcop⟩
    · push Not at hcop
      obtain ⟨π, hπ, ⟨P', rfl⟩, ⟨Q', rfl⟩⟩ := hcop
      have hQ'0 : Q' ≠ 0 := fun h0 ↦ hQ0 (by simp [h0])
      have hdeg_lt : Q'.totalDegree < d := by
        have hmul := MvPolynomial.totalDegree_mul_of_isDomain hπ.ne_zero hQ'0
        have hπd := one_le_totalDegree_of_irreducible hπ
        omega
      obtain ⟨G, P₀, Q₀, hG0, hQ₀, rfl, rfl, hcop₀⟩ :=
        ih Q'.totalDegree hdeg_lt P' Q' le_rfl hQ'0
      exact ⟨π * G, P₀, Q₀, mul_ne_zero hπ.ne_zero hG0, hQ₀, by ring, by ring, hcop₀⟩

private lemma D_poly_ne_zero_of_irreducible_charZero {K : Type*} [Field K] [CharZero K]
    {n : ℕ} {π : MvPolynomial (Fin n) K} (hπ : Irreducible π) :
    D K (MvPolynomial (Fin n) K) π ≠ 0 := by
  intro h0
  obtain ⟨c, rfl⟩ := (D_poly_eq_zero_iff_charZero K n π).mp h0
  rcases eq_or_ne c 0 with rfl | hc0
  · exact hπ.ne_zero (by simp)
  · exact hπ.not_isUnit ((isUnit_mvPoly_iff _).mpr ⟨c, hc0, rfl⟩)

/-- Characteristic-`0` infinite-factors lemma (Lemma 5.6, `main.tex:723-736`): given
`f = P / Q ∈ K(z)` with `df ≠ 0`, there is an infinite sequence `(F_k, c_k)` of pairwise distinct
non-`∂`-constant irreducible polynomials `F_k` and constants `c_k ∈ K` with
`F_k ∣ P + C (c_k) * Q` and `P + C (c_k) * Q ≠ 0`. -/
theorem lemma_infiniteFactors_charZero (K : Type*) [Field K] [CharZero K] {n : ℕ}
    {P Q : MvPolynomial (Fin n) K} (hQ : Q ≠ 0)
    (hdf : D K (FractionRing (MvPolynomial (Fin n) K))
      (algebraMap (MvPolynomial (Fin n) K) _ P / algebraMap (MvPolynomial (Fin n) K) _ Q) ≠ 0) :
    ∃ (F : ℕ → MvPolynomial (Fin n) K) (c : ℕ → K),
      (∀ k, Irreducible (F k)) ∧
      (∀ k, D K (MvPolynomial (Fin n) K) (F k) ≠ 0) ∧
      (∀ k, F k ∣ P + MvPolynomial.C (c k) * Q) ∧
      (∀ k, P + MvPolynomial.C (c k) * Q ≠ 0) ∧
      Pairwise (fun i j ↦ DistinctIrreds K n (F i) (F j)) := by
  classical
  let R := MvPolynomial (Fin n) K
  let S := FractionRing R
  obtain ⟨G, P₀, Q₀, hG0, hQ₀, rfl, rfl, hcop⟩ :=
    exists_coprime_pair_mvPoly Q.totalDegree P Q le_rfl hQ
  have hG_S : algebraMap R S G ≠ 0 := rat_alg_ne_zero hG0
  have hQ₀_S : algebraMap R S Q₀ ≠ 0 := rat_alg_ne_zero hQ₀
  have hdf₀ : D K S (algebraMap R S P₀ / algebraMap R S Q₀) ≠ 0 := by
    intro h0; apply hdf
    rw [map_mul, map_mul, mul_div_mul_left _ _ hG_S]
    exact h0
  let bad₀ : Set K := { c : K | P₀ + MvPolynomial.C c * Q₀ = 0 ∨
    IsUnit (P₀ + MvPolynomial.C c * Q₀) }
  have hbad₀_sub : bad₀.Subsingleton := by
    intro c₁ hc₁ c₂ hc₂
    have hC : ∀ c ∈ bad₀, ∃ a : K, P₀ + MvPolynomial.C c * Q₀ = MvPolynomial.C a := by
      rintro c (h0 | hu)
      · exact ⟨0, by simpa using h0⟩
      · obtain ⟨a, _, ha⟩ := (isUnit_mvPoly_iff _).mp hu
        exact ⟨a, ha⟩
    obtain ⟨a₁, ha₁⟩ := hC c₁ hc₁
    obtain ⟨a₂, ha₂⟩ := hC c₂ hc₂
    by_contra hne
    have hdiff : MvPolynomial.C (c₁ - c₂) * Q₀ = MvPolynomial.C (a₁ - a₂) := by
      have h := congrArg₂ (· - ·) ha₁ ha₂
      rw [map_sub, map_sub]
      linear_combination h
    have hc0 : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hne
    have hQ₀_C : Q₀ = MvPolynomial.C ((c₁ - c₂)⁻¹ * (a₁ - a₂)) := by
      have h := congrArg (MvPolynomial.C (c₁ - c₂)⁻¹ * ·) hdiff
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc0, map_one, one_mul, ← map_mul] at h
      exact h
    have hP₀_C : P₀ = MvPolynomial.C (a₁ - c₁ * ((c₁ - c₂)⁻¹ * (a₁ - a₂))) := by
      have h := ha₁; rw [hQ₀_C, ← map_mul] at h
      rw [map_sub, map_mul]
      exact eq_sub_of_add_eq (by simpa [mul_assoc] using h)
    have hc_const : D K S (algebraMap (MvPolynomial (Fin n) K) S P₀ /
        algebraMap (MvPolynomial (Fin n) K) S Q₀) = 0 := by
      simp only [hP₀_C, hQ₀_C, MvPolynomial.C_eq_algebraMap,
        ← IsScalarTower.algebraMap_apply K (MvPolynomial (Fin n) K) S,
        ← map_div₀, Derivation.map_algebraMap]
    exact absurd hc_const hdf₀
  let Inv (l : List (R × K)) : Prop :=
    (∀ e ∈ l, Irreducible e.1 ∧ D K R e.1 ≠ 0 ∧
      e.1 ∣ G * P₀ + MvPolynomial.C e.2 * (G * Q₀) ∧
      G * P₀ + MvPolynomial.C e.2 * (G * Q₀) ≠ 0) ∧
    l.Pairwise (fun a b ↦ DistinctIrreds K n a.1 b.1)
  have hstep : ∀ l : List (R × K), Inv l → ∃ next : R × K, Inv (l ++ [next]) := by
    rintro l ⟨hl_mem, hl_pw⟩
    let badE (e : R × K) : Set K := { c : K | e.1 ∣ P₀ + MvPolynomial.C c * Q₀ }
    have hbad_fin : (bad₀ ∪ ⋃ e ∈ l.toFinset, badE e).Finite := by
      refine hbad₀_sub.finite.union (l.toFinset.finite_toSet.biUnion fun e he ↦ ?_)
      refine Set.Subsingleton.finite fun c₁ hc₁ c₂ hc₂ ↦ by
        by_contra hne
        have he_irr := (hl_mem e (List.mem_toFinset.mp he)).1
        have hdiff : e.1 ∣ MvPolynomial.C (c₁ - c₂) * Q₀ := by
          have hsub := dvd_sub hc₁ hc₂
          rwa [show P₀ + MvPolynomial.C c₁ * Q₀ - (P₀ + MvPolynomial.C c₂ * Q₀) =
            MvPolynomial.C (c₁ - c₂) * Q₀ by rw [map_sub]; ring] at hsub
        have heQ : e.1 ∣ Q₀ := by
          obtain ⟨q, hq⟩ := hdiff
          refine ⟨MvPolynomial.C (c₁ - c₂)⁻¹ * q, ?_⟩
          have h' := congrArg (MvPolynomial.C (c₁ - c₂)⁻¹ * ·) hq
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), map_one,
            one_mul] at h'
          rw [h']; ring
        have heP : e.1 ∣ P₀ := by
          have := dvd_sub hc₁ (dvd_mul_of_dvd_right heQ (MvPolynomial.C c₁))
          simpa using this
        exact hcop e.1 he_irr ⟨heP, heQ⟩
    have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
    obtain ⟨c, _, hc_not⟩ := (Set.infinite_univ.sdiff hbad_fin).nonempty
    have hnot0 : P₀ + MvPolynomial.C c * Q₀ ≠ 0 :=
      fun h0 ↦ hc_not (Or.inl (Or.inl h0))
    have hnotu : ¬ IsUnit (P₀ + MvPolynomial.C c * Q₀) :=
      fun hu ↦ hc_not (Or.inl (Or.inr hu))
    obtain ⟨π, hπ, hπd⟩ := WfDvdMonoid.exists_irreducible_factor hnotu hnot0
    refine ⟨(π, c), ?_, ?_⟩
    · intro e he
      rcases List.mem_append.mp he with he_l | he_next
      · exact hl_mem e he_l
      · obtain rfl := List.mem_singleton.mp he_next
        refine ⟨hπ, D_poly_ne_zero_of_irreducible_charZero hπ, dvd_trans hπd ⟨G, by ring⟩, ?_⟩
        rw [show G * P₀ + MvPolynomial.C c * (G * Q₀) = G * (P₀ + MvPolynomial.C c * Q₀) by ring]
        exact mul_ne_zero hG0 hnot0
    · rw [List.pairwise_append]
      refine ⟨hl_pw, List.pairwise_singleton _ _, fun a ha b hb ↦ ?_⟩
      obtain rfl := List.mem_singleton.mp hb
      rw [distinctIrreds_iff]
      intro hassoc
      exact hc_not (Or.inr (Set.mem_iUnion₂.mpr
        ⟨a, List.mem_toFinset.mpr ha, dvd_trans hassoc.dvd hπd⟩))
  let seq : (k : ℕ) → { l : List (R × K) // l.length = k ∧ Inv l } :=
    @Nat.rec (fun k ↦ { l : List (R × K) // l.length = k ∧ Inv l })
      ⟨[], rfl, by simp [Inv]⟩ fun _ s ↦
      ⟨s.1 ++ [Classical.choose (hstep s.1 s.2.2)], by simp [s.2.1],
        Classical.choose_spec (hstep s.1 s.2.2)⟩
  have hget : ∀ {i k : ℕ} (hik : i + 1 ≤ k) (hk : i < (seq k).1.length)
      (hi : i < (seq (i + 1)).1.length), (seq k).1[i] = (seq (i + 1)).1[i] := by
    intro i k hik hk hi
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.lt_or_eq_of_le hik with hlt | heq
      · have hlt' : i + 1 ≤ k := Nat.lt_succ_iff.mp hlt
        have hk' : i < (seq k).1.length := (seq k).2.1.symm ▸ by omega
        calc (seq (k + 1)).1[i]
            = (seq k).1[i] := List.getElem_append_left hk'
          _ = (seq (i + 1)).1[i] := ih hlt' hk'
      · obtain rfl : i = k := Nat.succ_inj.mp heq
        rfl
  let F : ℕ → R := fun k ↦ ((seq (k + 1)).1[k]'(by rw [(seq (k + 1)).2.1]; omega)).1
  let c : ℕ → K := fun k ↦ ((seq (k + 1)).1[k]'(by rw [(seq (k + 1)).2.1]; omega)).2
  have hspec : ∀ k, (F k, c k) ∈ (seq (k + 1)).1 :=
    fun k ↦ List.getElem_mem (by rw [(seq (k + 1)).2.1]; omega)
  refine ⟨F, c, fun k ↦ ((seq (k + 1)).2.2.1 _ (hspec k)).1,
    fun k ↦ ((seq (k + 1)).2.2.1 _ (hspec k)).2.1,
    fun k ↦ ((seq (k + 1)).2.2.1 _ (hspec k)).2.2.1,
    fun k ↦ ((seq (k + 1)).2.2.1 _ (hspec k)).2.2.2, ?_⟩
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · have hi' : i < (seq (j + 1)).1.length := (seq (j + 1)).2.1.symm ▸ by omega
    have hj' : j < (seq (j + 1)).1.length := (seq (j + 1)).2.1.symm ▸ Nat.lt_succ_self j
    have hi0 : i < (seq (i + 1)).1.length := (seq (i + 1)).2.1.symm ▸ Nat.lt_succ_self i
    have hpw := List.pairwise_iff_getElem.mp (seq (j + 1)).2.2.2 i j hi' hj' hlt
    rwa [hget (by omega) hi' hi0] at hpw
  · have hj' : j < (seq (i + 1)).1.length := (seq (i + 1)).2.1.symm ▸ by omega
    have hi' : i < (seq (i + 1)).1.length := (seq (i + 1)).2.1.symm ▸ Nat.lt_succ_self i
    have hj0 : j < (seq (j + 1)).1.length := (seq (j + 1)).2.1.symm ▸ Nat.lt_succ_self j
    have hpw := List.pairwise_iff_getElem.mp (seq (i + 1)).2.2.2 j i hj' hi' hlt
    rw [hget (by omega) hj' hj0] at hpw
    rw [distinctIrreds_iff] at hpw ⊢
    exact fun h ↦ hpw h.symm

/-- Constant-parameter pencil coprimality remark (Remark 5.7, `main.tex:731-735`): for any field
`K`, if `P, Q ∈ K[z]` are coprime and `λ₁ ≠ λ₂ ∈ K`, then `P + C λ₁ * Q` and `P + C λ₂ * Q` are
coprime. -/
theorem remark_pencil_coprime {K : Type*} [Field K] {n : ℕ}
    {P Q : MvPolynomial (Fin n) K} (hcop : IsRelPrime P Q) {c₁ c₂ : K} (hc : c₁ ≠ c₂) :
    IsRelPrime (P + MvPolynomial.C c₁ * Q) (P + MvPolynomial.C c₂ * Q) := by
  intro d hd₁ hd₂
  have hQ : d ∣ Q := by
    have hdiff := dvd_sub hd₁ hd₂
    rw [show P + MvPolynomial.C c₁ * Q - (P + MvPolynomial.C c₂ * Q) =
      MvPolynomial.C (c₁ - c₂) * Q by rw [map_sub]; ring] at hdiff
    obtain ⟨r, hr⟩ := hdiff
    refine ⟨MvPolynomial.C (c₁ - c₂)⁻¹ * r, ?_⟩
    have h := congrArg (MvPolynomial.C (c₁ - c₂)⁻¹ * ·) hr
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hc), map_one, one_mul] at h
    rw [h]; ring
  have hP : d ∣ P := by
    have h := dvd_sub hd₁ (dvd_mul_of_dvd_right hQ (MvPolynomial.C c₁))
    simpa using h
  exact hcop hP hQ

private lemma irreducible_X_add_C_poly {A : Type*} [CommRing A] [IsDomain A] (a : A) :
    Irreducible (Polynomial.X + Polynomial.C a) := by
  have hmon : (Polynomial.X + Polynomial.C a).Monic := Polynomial.monic_X_add_C a
  have hdeg : (Polynomial.X + Polynomial.C a).natDegree = 1 := Polynomial.natDegree_X_add_C a
  refine ⟨fun hu ↦ ?_, fun f g hfg ↦ ?_⟩
  · have h := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  · have hf0 : f ≠ 0 := left_ne_zero_of_mul (hfg ▸ hmon.ne_zero)
    have hg0 : g ≠ 0 := right_ne_zero_of_mul (hfg ▸ hmon.ne_zero)
    have hd : f.natDegree + g.natDegree = 1 := by
      rw [← Polynomial.natDegree_mul hf0 hg0, ← hfg, hdeg]
    have hl : f.leadingCoeff * g.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← hfg, hmon.leadingCoeff]
    rcases show f.natDegree = 0 ∨ g.natDegree = 0 by omega with hf | hg
    · refine Or.inl (Polynomial.isUnit_iff.mpr ⟨f.leadingCoeff,
        isUnit_iff_exists_inv.mpr ⟨g.leadingCoeff, hl⟩, ?_⟩)
      rw [Polynomial.leadingCoeff, hf]
      exact (Polynomial.eq_C_of_natDegree_eq_zero hf).symm
    · refine Or.inr (Polynomial.isUnit_iff.mpr ⟨g.leadingCoeff,
        isUnit_iff_exists_inv.mpr ⟨f.leadingCoeff, by rw [mul_comm]; exact hl⟩, ?_⟩)
      rw [Polynomial.leadingCoeff, hg]
      exact (Polynomial.eq_C_of_natDegree_eq_zero hg).symm

/-- Positive-characteristic failure of pencil coprimality (Remark 5.7, `main.tex:736-745`): in
characteristic `2`, `P = z₀ + z₁³` and `Q = z₁` are coprime irreducibles, while for `λ₁ = z₁²`
and `λ₂ = (z₀ + z₁)²` in `K[z^2]`, `P + λ₁ Q = z₀` and `P + λ₂ Q = z₀ (1 + z₀ z₁)` share the
irreducible factor `z₀`. -/
theorem remark_pencil_not_coprime_charP (K : Type*) [Field K] [CharP K 2] :
    let P : MvPolynomial (Fin 2) K := X 0 + X 1 ^ 3
    let Q : MvPolynomial (Fin 2) K := X 1
    let lam₁ : MvPolynomial (Fin 2) K := X 1 ^ 2
    let lam₂ : MvPolynomial (Fin 2) K := (X 0 + X 1) ^ 2
    Irreducible P ∧ Irreducible Q ∧ IsRelPrime P Q ∧
      lam₁ ∈ polyDiffConstants K 2 2 ∧ lam₂ ∈ polyDiffConstants K 2 2 ∧ lam₁ ≠ lam₂ ∧
      P + lam₁ * Q = X 0 ∧ P + lam₂ * Q = X 0 * (1 + X 0 * X 1) ∧
      ¬ IsRelPrime (P + lam₁ * Q) (P + lam₂ * Q) := by
  intro P Q lam₁ lam₂
  let R := MvPolynomial (Fin 2) K
  have h2R : (2 : R) = 0 := by
    rw [← Nat.cast_two, ← map_natCast (MvPolynomial.C : K →+* R) 2, CharP.cast_eq_zero K 2,
      map_zero]
  have hX_irr : ∀ i : Fin 2, Irreducible (X i : R) := fun i ↦ by
    refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
    · obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
      simpa using congrArg (MvPolynomial.eval fun _ : Fin 2 ↦ (0 : K)) hv
    · have ha0 : a ≠ 0 := fun h0 ↦ X_ne_zero i (by rw [hab, h0, zero_mul])
      have hb0 : b ≠ 0 := fun h0 ↦ X_ne_zero i (by rw [hab, h0, mul_zero])
      have hdeg := congrArg MvPolynomial.totalDegree hab
      rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_mul_of_isDomain ha0 hb0] at hdeg
      rcases show a.totalDegree = 0 ∨ b.totalDegree = 0 by omega with ha | hb
      · have haC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp ha
        exact Or.inl ((isUnit_mvPoly_iff _).mpr
          ⟨a.coeff 0, fun hc ↦ ha0 (by rw [haC, hc, map_zero]), haC⟩)
      · have hbC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hb
        exact Or.inr ((isUnit_mvPoly_iff _).mpr
          ⟨b.coeff 0, fun hc ↦ hb0 (by rw [hbC, hc, map_zero]), hbC⟩)
  have hP_irr : Irreducible P := by
    let e := (MvPolynomial.finSuccEquiv K 1).toMulEquiv
    rw [← MulEquiv.irreducible_iff e]
    have heP : e P = Polynomial.X + Polynomial.C (X 0 ^ 3 : MvPolynomial (Fin 1) K) := by
      change MvPolynomial.finSuccEquiv K 1 (X 0 + X 1 ^ 3) = _
      rw [map_add, map_pow, MvPolynomial.finSuccEquiv_X_zero,
        show (1 : Fin 2) = Fin.succ 0 from rfl, MvPolynomial.finSuccEquiv_X_succ, ← map_pow]
    rw [heP]; exact irreducible_X_add_C_poly _
  have hQ_irr : Irreducible Q := hX_irr 1
  have hcop : IsRelPrime P Q := by
    rintro d hdP ⟨q, hq⟩
    rcases hQ_irr.isUnit_or_isUnit hq with hd | ⟨u, rfl⟩
    · exact hd
    · exfalso
      have hQP : Q ∣ P := dvd_trans ⟨(u⁻¹ : Rˣ), by rw [hq, mul_assoc, Units.mul_inv, mul_one]⟩ hdP
      obtain ⟨r, hr⟩ := hQP
      have hev := congrArg (MvPolynomial.eval ![1, 0]) hr
      simp [P, Q] at hev
  have hlam1 : lam₁ ∈ polyDiffConstants K 2 2 := by
    rw [mem_polyDiffConstants_iff]; exact ⟨X 1, by simp [lam₁, MvPolynomial.expand_X]⟩
  have hlam2 : lam₂ ∈ polyDiffConstants K 2 2 := by
    have : Fact (Nat.Prime 2) := ⟨by decide⟩
    rw [← D_poly_eq_zero_iff K 2 2, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul R 2,
      Nat.cast_ofNat, h2R, zero_smul]
  have hne : lam₁ ≠ lam₂ := fun h ↦ by
    have hev := congrArg (MvPolynomial.eval ![1, 0]) h
    simp [lam₁, lam₂] at hev
  have h1 : P + lam₁ * Q = X 0 := by
    calc P + lam₁ * Q = X 0 + 2 * X 1 ^ 3 := by dsimp [P, Q, lam₁]; ring
      _ = X 0 := by rw [h2R, zero_mul, add_zero]
  have h2 : P + lam₂ * Q = X 0 * (1 + X 0 * X 1) := by
    calc P + lam₂ * Q
        = X 0 * (1 + X 0 * X 1) + 2 * (X 1 ^ 3 + X 0 * X 1 ^ 2) := by
          dsimp [P, Q, lam₂]; ring
      _ = X 0 * (1 + X 0 * X 1) := by rw [h2R, zero_mul, add_zero]
  refine ⟨hP_irr, hQ_irr, hcop, hlam1, hlam2, hne, h1, h2, fun hrel ↦ ?_⟩
  rw [h1, h2] at hrel
  exact (hX_irr 0).not_isUnit (hrel dvd_rfl (dvd_mul_right _ _))

end InfiniteFactorsAndInvariants

end Papers.arxiv_2102_00520
