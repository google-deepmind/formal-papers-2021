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

public import Papers.arxiv_2102_00520.RefutationForms

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Formal Refutations of Positive-Characteristic Claims in `arXiv:2102.00520v1`

Standard-Lean-axiom refutations (and standing-hypothesis non-vacuity) over `ZMod 2` inside
`namespace Papers.arxiv_2102_00520`:

* `Papers.arxiv_2102_00520.standing_hypotheses_nonempty`
* `Papers.arxiv_2102_00520.proposition_log_disproof` (Proposition 4.2, `main.tex:496-502`)
* `Papers.arxiv_2102_00520.proposition_factor1_disproof` (Proposition 6.2, `main.tex:795-811`)
* `Papers.arxiv_2102_00520.theorem_main_disproof` (Theorem 5.3 / Theorem A,
  `main.tex:158-161, 639-678`)
* `Papers.arxiv_2102_00520.corollary_field_disproof` (Corollary 5.4, `main.tex:693-699`)
* `Papers.arxiv_2102_00520.corollary_log_disproof` (Corollary 4.3, `main.tex:515-528`)
* `Papers.arxiv_2102_00520.theorem_main4_disproof` (Theorem 6.4, `main.tex:844-862`)
* `Papers.arxiv_2102_00520.theorem_main2_disproof` (Theorem 6.6 / Theorem B,
  `main.tex:181-183, 903-940`)
-/

public section

namespace Papers.arxiv_2102_00520

open MvPolynomial PaperLib.Field
open scoped Polynomial

section VectorField2D

local notation "S2" => FractionRing (MvPolynomial (Fin 2) (ZMod 2))

private lemma rotationalForm_zmod2_two (P : Fin 2 → MvPolynomial (Fin 2) (ZMod 2)) :
    rotationalForm (ZMod 2) 2 P = polyForm1 2 ![P 1, P 0] := by
  rw [rotationalForm_succ, Fin.sum_univ_two, polyForm1_def, Fin.sum_univ_two]
  have hneg : (-1 : MvPolynomial (Fin 2) (ZMod 2)) = 1 :=
    neg_eq_self_of_two_eq_zero (two_eq_zero_mvPoly 2) 1
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, hneg,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [add_comm]
  congr 1 <;> (apply Subtype.ext; rw [Submodule.coe_smul, Submodule.coe_smul,
    ← ExteriorAlgebra.basis_eq_coe_basis, exteriorAlgebra_basis_single,
    exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_succ_apply,
    ExteriorAlgebra.ιMulti_zero_apply, mul_one]; simp)

private lemma p2_deriv_alg {R : Type*} [CommRing R] (a10 a01 a11 x0 x1 k16 k2 : R)
    (hk16 : k16 = x0 ^ 16) (hk2 : k2 = x1 ^ 2) :
    a10 * (x0 ^ 16 + x0) + a01 * x1 ^ 2 + a11 * (x1 * (x0 ^ 16 + x0) + x0 * x1 ^ 2) =
      (a10 * k16 + a01 * k2) * 1 + (a10 + a11 * k2) * x0 + (a11 * k16) * x1 +
        a11 * (x0 * x1) := by
  subst hk16 hk2; ring

private lemma basis_repr_four {ι R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (b : Module.Basis ι R M) {i₀ i₁ i₂ i₃ : ι}
    (h₀₁ : i₀ ≠ i₁) (h₀₂ : i₀ ≠ i₂) (h₀₃ : i₀ ≠ i₃)
    (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃)
    {c₀ c₁ c₂ c₃ : R}
    (h : c₀ • b i₀ + c₁ • b i₁ + c₂ • b i₂ + c₃ • b i₃ = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
  classical
  have ext_i : ∀ i, b.repr (c₀ • b i₀ + c₁ • b i₁ + c₂ • b i₂ + c₃ • b i₃) i = 0 := fun i ↦ by
    rw [h, map_zero, Finsupp.zero_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [h₀₁.symm, h₀₂.symm, h₀₃.symm] using ext_i i₀
  · simpa [h₀₁, h₁₂.symm, h₁₃.symm] using ext_i i₁
  · simpa [h₀₂, h₁₂, h₂₃.symm] using ext_i i₂
  · simpa [h₀₃, h₁₃, h₂₃] using ext_i i₃

private lemma ratPBasis_repr_D_zero {K : Type*} [Field K] {n p : ℕ} [Fact p.Prime] [CharP K p]
    (f : FractionRing (MvPolynomial (Fin n) K)) (m : PMonomialIndex p n) :
    KaehlerDifferential.D K (FractionRing (MvPolynomial (Fin n) K))
      (((ratPBasis K n p).repr f m : ratDiffConstants K n p) :
        FractionRing (MvPolynomial (Fin n) K)) = 0 :=
  D_rat_eq_zero_of_mem_ratDiffConstants K n p ((ratPBasis K n p).repr f m).2

private lemma ratPBasis_repr_zero_of_mem {K : Type*} [Field K] {n p : ℕ} [Fact p.Prime]
    [CharP K p] (y : FractionRing (MvPolynomial (Fin n) K)) (hy : y ∈ ratDiffConstants K n p) :
    (((ratPBasis K n p).repr y 0 : ratDiffConstants K n p) :
      FractionRing (MvPolynomial (Fin n) K)) = y := by
  have hy_eq : y = (⟨y, hy⟩ : ratDiffConstants K n p) • (ratPBasis K n p) 0 := by
    have hp0 : pMonomialPoly (R := K) (0 : PMonomialIndex p n) = 1 := by simp [pMonomialPoly_def]
    rw [ratPBasis_apply, hp0, map_one]
    exact (mul_one y).symm
  conv_lhs => rw [hy_eq, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
    Finsupp.single_eq_same, smul_eq_mul, mul_one]

private lemma ratDiffConstants_smul {K : Type*} [Field K] {n p : ℕ} [Fact p.Prime]
    (c : ratDiffConstants K n p) (y : FractionRing (MvPolynomial (Fin n) K)) :
    c • y = (c : FractionRing (MvPolynomial (Fin n) K)) * y :=
  rfl

private lemma P2_deriv_expand (P : Fin 2 → MvPolynomial (Fin 2) (ZMod 2))
    (hP0 : P 0 = X 0 ^ 16 + X 0) (hP1 : P 1 = X 1 ^ 2)
    (c00 c10 c01 c11 : S2)
    (hc00 : KaehlerDifferential.D (ZMod 2) S2 c00 = 0)
    (hc10 : KaehlerDifferential.D (ZMod 2) S2 c10 = 0)
    (hc01 : KaehlerDifferential.D (ZMod 2) S2 c01 = 0)
    (hc11 : KaehlerDifferential.D (ZMod 2) S2 c11 = 0) (f : S2)
    (hf : f = c00 * 1 + c10 * algebraMap (MvPolynomial (Fin 2) (ZMod 2)) S2 (X 0) +
      c01 * algebraMap (MvPolynomial (Fin 2) (ZMod 2)) S2 (X 1) +
      c11 * (algebraMap (MvPolynomial (Fin 2) (ZMod 2)) S2 (X 0) *
        algebraMap (MvPolynomial (Fin 2) (ZMod 2)) S2 (X 1))) :
    ratVectorFieldDeriv (ZMod 2) 2 P f =
      c10 * (algebraMap (MvPolynomial (Fin 2) (ZMod 2)) S2 (X 0) ^ 16 +
        algebraMap (MvPolynomial (Fin 2) (ZMod 2)) S2 (X 0)) +
      c01 * algebraMap (MvPolynomial (Fin 2) (ZMod 2)) S2 (X 1) ^ 2 +
      c11 *
        (algebraMap (MvPolynomial (Fin 2) (ZMod 2)) S2 (X 1) *
            (algebraMap (MvPolynomial (Fin 2) (ZMod 2)) S2 (X 0) ^ 16 +
              algebraMap (MvPolynomial (Fin 2) (ZMod 2)) S2 (X 0)) +
          algebraMap (MvPolynomial (Fin 2) (ZMod 2)) S2 (X 0) *
            algebraMap (MvPolynomial (Fin 2) (ZMod 2)) S2 (X 1) ^ 2) := by
  let D_P := ratVectorFieldDeriv (ZMod 2) 2 P
  let alg : MvPolynomial (Fin 2) (ZMod 2) →+* S2 :=
    algebraMap (MvPolynomial (Fin 2) (ZMod 2)) S2
  have hXc : ∀ c : S2, KaehlerDifferential.D (ZMod 2) S2 c = 0 → D_P c = 0 := fun c hc ↦ by
    change ratVectorFieldDeriv (ZMod 2) 2 P c = 0
    rw [ratVectorFieldDeriv_eq_constr_D, hc, map_zero]
  have hcmul : ∀ (c : S2), KaehlerDifferential.D (ZMod 2) S2 c = 0 → ∀ g : S2,
      D_P (c * g) = c * D_P g := fun c hc g ↦ by
    rw [D_P.leibniz, hXc c hc, smul_zero, add_zero, smul_eq_mul]
  have hX0 : D_P (alg (X 0)) = alg (X 0) ^ 16 + alg (X 0) := by
    change ratVectorFieldDeriv (ZMod 2) 2 P (alg (X 0)) = _
    dsimp [alg]; rw [ratVectorFieldDeriv_algebraMap_X, hP0, map_add, map_pow]
  have hX1 : D_P (alg (X 1)) = alg (X 1) ^ 2 := by
    change ratVectorFieldDeriv (ZMod 2) 2 P (alg (X 1)) = _
    dsimp [alg]; rw [ratVectorFieldDeriv_algebraMap_X, hP1, map_pow]
  have h00 : D_P (c00 * 1) = 0 := by rw [mul_one, hXc c00 hc00]
  have h10 : D_P (c10 * alg (X 0)) = c10 * (alg (X 0) ^ 16 + alg (X 0)) := by
    rw [hcmul c10 hc10, hX0]
  have h01 : D_P (c01 * alg (X 1)) = c01 * alg (X 1) ^ 2 := by rw [hcmul c01 hc01, hX1]
  have h11 : D_P (c11 * (alg (X 0) * alg (X 1))) =
      c11 * (alg (X 1) * (alg (X 0) ^ 16 + alg (X 0)) + alg (X 0) * alg (X 1) ^ 2) := by
    rw [hcmul c11 hc11, D_P.leibniz, hX0, hX1, smul_eq_mul, smul_eq_mul, add_comm]
  change D_P f = _
  rw [hf, D_P.map_add, D_P.map_add, D_P.map_add, h00, h10, h01, h11, zero_add]

private lemma P2_no_first_integral :
    let P : Fin 2 → MvPolynomial (Fin 2) (ZMod 2) := ![X 0 ^ 16 + X 0, X 1 ^ 2]
    ¬ ∃ f : S2, IsVectorFieldRationalFirstIntegral (ZMod 2) 2 P f := by
  intro P ⟨f, hf⟩
  obtain ⟨hdf0, hXf⟩ := (isVectorFieldRationalFirstIntegral_iff (ZMod 2) 2).mp hf
  let alg : MvPolynomial (Fin 2) (ZMod 2) →+* S2 :=
    algebraMap (MvPolynomial (Fin 2) (ZMod 2)) S2
  let b := ratPBasis (ZMod 2) 2 2
  let m00 : PMonomialIndex 2 2 := ![0, 0]
  let m10 : PMonomialIndex 2 2 := ![1, 0]
  let m01 : PMonomialIndex 2 2 := ![0, 1]
  let m11 : PMonomialIndex 2 2 := ![1, 1]
  have hb00 : b m00 = 1 := by
    rw [ratPBasis_apply, pMonomialPoly_def, Fin.prod_univ_two]; simp [m00]
  have hb10 : b m10 = alg (X 0) := by
    rw [ratPBasis_apply, pMonomialPoly_def, Fin.prod_univ_two]; simp [m10, alg]
  have hb01 : b m01 = alg (X 1) := by
    rw [ratPBasis_apply, pMonomialPoly_def, Fin.prod_univ_two]; simp [m01, alg]
  have hb11 : b m11 = alg (X 0) * alg (X 1) := by
    rw [ratPBasis_apply, pMonomialPoly_def, Fin.prod_univ_two]; simp [m11, alg]
  let c00 : S2 := b.repr f m00
  let c10 : S2 := b.repr f m10
  let c01 : S2 := b.repr f m01
  let c11 : S2 := b.repr f m11
  have hf_sum : f = c00 * 1 + c10 * alg (X 0) + c01 * alg (X 1) +
      c11 * (alg (X 0) * alg (X 1)) := by
    let e : Fin 2 × Fin 2 ≃ PMonomialIndex 2 2 :=
      { toFun := fun p ↦ ![p.1, p.2], invFun := fun m ↦ (m 0, m 1),
        left_inv := fun _ ↦ rfl, right_inv := fun m ↦ by ext i; fin_cases i <;> rfl }
    have hrep := (b.sum_repr f).symm
    have h4 : ∀ g : PMonomialIndex 2 2 → S2, (∑ m : PMonomialIndex 2 2, g m) =
        g m00 + g m10 + g m01 + g m11 := fun g ↦ by
      rw [← Fintype.sum_equiv e (fun p ↦ g (e p)) g (fun _ ↦ rfl), Fintype.sum_prod_type,
        Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      change g m00 + g m01 + (g m10 + g m11) = g m00 + g m10 + g m01 + g m11
      abel_nf
    rw [h4] at hrep
    rw [ratDiffConstants_smul, ratDiffConstants_smul, ratDiffConstants_smul,
      ratDiffConstants_smul, hb00, hb10, hb01, hb11] at hrep
    exact hrep
  have hlhs := P2_deriv_expand P rfl rfl c00 c10 c01 c11
    (ratPBasis_repr_D_zero f m00) (ratPBasis_repr_D_zero f m10)
    (ratPBasis_repr_D_zero f m01) (ratPBasis_repr_D_zero f m11) f hf_sum
  have hzero : c10 * (alg (X 0) ^ 16 + alg (X 0)) + c01 * alg (X 1) ^ 2 +
      c11 * (alg (X 1) * (alg (X 0) ^ 16 + alg (X 0)) + alg (X 0) * alg (X 1) ^ 2) = 0 :=
    hlhs.symm.trans hXf
  have hk16_mem : alg (X 0) ^ 16 ∈ ratDiffConstants (ZMod 2) 2 2 :=
    (mem_ratDiffConstants_iff (ZMod 2) 2 2).mpr ⟨alg (X (0 : Fin 2) ^ 8), by
      dsimp [alg]; rw [ratExpandHom_algebraMap, map_pow, expand_X, map_pow, map_pow, ← pow_mul]⟩
  have hk2_mem : alg (X 1) ^ 2 ∈ ratDiffConstants (ZMod 2) 2 2 :=
    (mem_ratDiffConstants_iff (ZMod 2) 2 2).mpr ⟨alg (X (1 : Fin 2)), by
      dsimp [alg]; rw [ratExpandHom_algebraMap, expand_X, map_pow]⟩
  let k16 := b.repr (alg (X 0) ^ 16) m00
  let k2 := b.repr (alg (X 1) ^ 2) m00
  have hm00_zero : m00 = 0 := by ext i; fin_cases i <;> rfl
  have hk16 : (k16 : S2) = alg (X 0) ^ 16 := by
    dsimp [k16]; rw [hm00_zero]
    exact ratPBasis_repr_zero_of_mem (alg (X 0) ^ 16) hk16_mem
  have hk2 : (k2 : S2) = alg (X 1) ^ 2 := by
    dsimp [k2]; rw [hm00_zero]
    exact ratPBasis_repr_zero_of_mem (alg (X 1) ^ 2) hk2_mem
  let d00 : ratDiffConstants (ZMod 2) 2 2 := b.repr f m10 * k16 + b.repr f m01 * k2
  let d10 : ratDiffConstants (ZMod 2) 2 2 := b.repr f m10 + b.repr f m11 * k2
  let d01 : ratDiffConstants (ZMod 2) 2 2 := b.repr f m11 * k16
  let d11 : ratDiffConstants (ZMod 2) 2 2 := b.repr f m11
  have hd00_val : (d00 : S2) = c10 * alg (X 0) ^ 16 + c01 * alg (X 1) ^ 2 := by
    change ((b.repr f m10 * k16 + b.repr f m01 * k2 : ratDiffConstants (ZMod 2) 2 2) : S2) = _
    rw [Subfield.coe_add, Subfield.coe_mul, Subfield.coe_mul, hk16, hk2]
  have hd10_val : (d10 : S2) = c10 + c11 * alg (X 1) ^ 2 := by
    change ((b.repr f m10 + b.repr f m11 * k2 : ratDiffConstants (ZMod 2) 2 2) : S2) = _
    rw [Subfield.coe_add, Subfield.coe_mul, hk2]
  have hd01_val : (d01 : S2) = c11 * alg (X 0) ^ 16 := by
    change ((b.repr f m11 * k16 : ratDiffConstants (ZMod 2) 2 2) : S2) = _
    rw [Subfield.coe_mul, hk16]
  have hd11_val : (d11 : S2) = c11 := rfl
  have hderiv_f : (d00 : S2) * b m00 + (d10 : S2) * b m10 + (d01 : S2) * b m01 +
      (d11 : S2) * b m11 = 0 := by
    rw [hd00_val, hd10_val, hd01_val, hd11_val, hb00, hb10, hb01, hb11, ← hzero]
    ring
  have hderiv_smul : d00 • b m00 + d10 • b m10 + d01 • b m01 + d11 • b m11 = 0 := by
    rw [ratDiffConstants_smul, ratDiffConstants_smul, ratDiffConstants_smul,
      ratDiffConstants_smul]
    exact hderiv_f
  have h01' : m00 ≠ m10 := fun h ↦ by simpa [m00, m10] using congrFun h 0
  have h02' : m00 ≠ m01 := fun h ↦ by simpa [m00, m01] using congrFun h 1
  have h03' : m00 ≠ m11 := fun h ↦ by simpa [m00, m11] using congrFun h 0
  have h12' : m10 ≠ m01 := fun h ↦ by simpa [m10, m01] using congrFun h 0
  have h13' : m10 ≠ m11 := fun h ↦ by simpa [m10, m11] using congrFun h 1
  have h23' : m01 ≠ m11 := fun h ↦ by simpa [m01, m11] using congrFun h 0
  obtain ⟨hc00_rel, hc10_rel, _, hc11⟩ :=
    basis_repr_four b h01' h02' h03' h12' h13' h23' hderiv_smul
  have hc10 : b.repr f m10 = 0 := by
    change d10 = 0 at hc10_rel
    dsimp [d10] at hc10_rel
    rw [show b.repr f m11 = 0 from hc11, zero_mul, add_zero] at hc10_rel
    exact hc10_rel
  have hc01 : b.repr f m01 = 0 := by
    change d00 = 0 at hc00_rel
    dsimp [d00] at hc00_rel
    rw [hc10, zero_mul, zero_add] at hc00_rel
    refine (mul_eq_zero.mp hc00_rel).resolve_right fun h0 ↦ ?_
    have hk20 : (k2 : S2) = 0 := congrArg Subtype.val h0
    rw [hk2] at hk20
    exact pow_ne_zero 2 (rat_algebraMap_ne_zero (X_ne_zero (R := ZMod 2) (1 : Fin 2))) hk20
  have hc10_s : c10 = 0 := congrArg Subtype.val hc10
  have hc01_s : c01 = 0 := congrArg Subtype.val hc01
  have hc11_s : c11 = 0 := congrArg Subtype.val hc11
  rw [hf_sum, hc11_s, hc10_s, hc01_s, zero_mul, zero_mul, zero_mul, add_zero, add_zero,
    add_zero, mul_one] at hdf0
  exact hdf0 (ratPBasis_repr_D_zero f m00)

end VectorField2D

/-- Formal refutation of Proposition 4.2 (`main.tex:496-502`) over `ZMod 2`
(`n = 3`, `r = 1`, `d = 5`, `m = 3`). -/
theorem proposition_log_disproof :
    ∃ (p n r d m : ℕ) (_ : Fact p.Prime) (_ : CharP (ZMod 2) p)
      (ω : ↥(⋀[MvPolynomial (Fin n) (ZMod 2)]^r Ω[MvPolynomial (Fin n) (ZMod 2)⁄ZMod 2]))
      (F : Fin m → MvPolynomial (Fin n) (ZMod 2))
      (lam : Fin m → FractionRing (MvPolynomial (Fin n) (ZMod 2))),
      1 ≤ r ∧ r < n ∧ 1 ≤ d ∧ 1 ≤ m ∧ ω ≠ 0 ∧
        ω ∈ polyFormsOfDegree (ZMod 2) n r d ∧
        Pairwise (fun i j ↦ DistinctIrreds (ZMod 2) n (F i) (F j)) ∧
        (∀ i, Irreducible (F i)) ∧
        (∀ i, IsInvariantPoly (ZMod 2) n ω (F i)) ∧
        (∀ i, lam i ∈ ratDiffConstants (ZMod 2) n p) ∧
        (∀ i, lam i ≠ 0) ∧
        (∑ i : Fin m, lam i •
          (toRatForm (ZMod 2) n (r + 1) (cofactor (ZMod 2) n ω (F i)) :
            ExteriorAlgebra (FractionRing (MvPolynomial (Fin n) (ZMod 2)))
              Ω[FractionRing (MvPolynomial (Fin n) (ZMod 2))⁄ZMod 2])) = 0 ∧
        ¬ ∃ η : Ω[FractionRing (MvPolynomial (Fin n) (ZMod 2))⁄ZMod 2],
          IsLogarithmicOneForm (ZMod 2) n p η ∧ η ≠ 0 ∧
            (toRatForm (ZMod 2) n r ω :
              ExteriorAlgebra (FractionRing (MvPolynomial (Fin n) (ZMod 2)))
                Ω[FractionRing (MvPolynomial (Fin n) (ZMod 2))⁄ZMod 2]) *
              ExteriorAlgebra.ι _ η = 0 := by
  let R := MvPolynomial (Fin 3) (ZMod 2)
  let S := FractionRing R
  let B : R := X 0 ^ 4 + X 0
  let ω := form3 B
  let F : Fin 3 → R := ![X 0, X 0 + 1, X 0 ^ 2 + X 0 + 1]
  let lam : Fin 3 → S := ![algebraMap R S (X 0 ^ 4), algebraMap R S (X 0 ^ 4 + 1),
    algebraMap R S (X 0 ^ 4 + X 0 ^ 2 + 1)]
  obtain ⟨hIrr, hDist, hlam, hdvd, hdlog⟩ := rat_sum_lam_dlog_B4 3
  obtain ⟨_, _, _, hd_x, hd_x1, hd_x2⟩ := zmod2_low_irreds
  have hB0 : B ≠ 0 := fun h0 ↦ one_ne_zero (α := ZMod 2) (by
    have hp := congrArg (fun q : R ↦
      MvPolynomial.eval (fun _ : Fin 3 ↦ (0 : ZMod 2)) (MvPolynomial.pderiv (0 : Fin 3) q)) h0
    simp [B] at hp)
  have hBp1 : MvPolynomial.pderiv 1 B = 0 := by
    simp only [B, map_add, Derivation.leibniz_pow, MvPolynomial.pderiv_X_of_ne
      (by decide : (0 : Fin 3) ≠ 1), smul_zero, add_zero]
  have hBp2 : MvPolynomial.pderiv 2 B = 0 := by
    simp only [B, map_add, Derivation.leibniz_pow, MvPolynomial.pderiv_X_of_ne
      (by decide : (0 : Fin 3) ≠ 2), smul_zero, add_zero]
  have hBdeg : B.totalDegree ≤ 4 := le_trans (MvPolynomial.totalDegree_add _ _)
    (max_le (by rw [MvPolynomial.totalDegree_X_pow]) (by rw [MvPolynomial.totalDegree_X]; decide))
  have hω_mem : ω ∈ polyFormsOfDegree (ZMod 2) 3 1 5 := by
    have hmem := form3_mem_polyFormsOfDegree B
    rw [mem_polyFormsOfDegree_iff] at hmem ⊢; intro s
    have hs := hmem s
    rw [MvPolynomial.mem_restrictTotalDegree] at hs ⊢
    exact le_trans hs (by omega)
  let P : Fin 3 → (ZMod 2)[X] :=
    ![Polynomial.X, Polynomial.X + 1, Polynomial.X ^ 2 + Polynomial.X + 1]
  have hFP : ∀ i : Fin 3, F i = (P i).toMvPolynomial 0 := fun i ↦ by
    fin_cases i <;> simp [F, P]
  have hP_deriv : ∀ i : Fin 3, Polynomial.derivative (P i) ≠ 0 := fun i ↦ by
    fin_cases i <;> [exact hd_x; exact hd_x1; exact hd_x2]
  have hInv : ∀ i, IsInvariantPoly (ZMod 2) 3 ω (F i) := fun i ↦ by
    dsimp only [ω]; rw [form3_def, hFP i]
    refine polyForm1_isInvariantPoly_x0 ![X 2, B, B * X 1] (hP_deriv i) fun j hj ↦ ?_
    fin_cases j
    · exact absurd rfl hj
    · simpa [← hFP i] using hdvd i
    · exact dvd_mul_of_dvd_left (by simpa [← hFP i] using hdvd i) _
  have hrel : (∑ i : Fin 3, lam i •
      (toRatForm (ZMod 2) 3 2 (cofactor (ZMod 2) 3 ω (F i)) : ExteriorAlgebra S Ω[S⁄ZMod 2])) =
      0 := by
    have hterm : ∀ i : Fin 3, lam i •
        (toRatForm (ZMod 2) 3 2 (cofactor (ZMod 2) 3 ω (F i)) : ExteriorAlgebra S Ω[S⁄ZMod 2]) =
        (toRatForm (ZMod 2) 3 1 ω : ExteriorAlgebra S Ω[S⁄ZMod 2]) *
          ExteriorAlgebra.ι _ (lam i • polyDlog (ZMod 2) 3 (F i)) := fun i ↦ by
      rw [LinearMap.map_smul, mul_smul_comm, toRatForm_cofactor_eq (ZMod 2) 3 (hInv i)]
    simp_rw [hterm, ← Finset.mul_sum, ← map_sum]
    dsimp only [F, lam]; rw [hdlog, map_zero, mul_zero]
  refine ⟨2, 3, 1, 5, 3, ⟨by decide⟩, inferInstance, ω, F, lam,
    by decide, by decide, by decide, by decide, form3_ne_zero B, hω_mem, hDist, hIrr, hInv,
    fun i ↦ (hlam i).1, fun i ↦ (hlam i).2, hrel, ?_⟩
  rintro ⟨η, hη, hne0, hw⟩
  exact hne0
    (form3_closed_wedge_eq_zero B hB0 hBp1 hBp2 (deRhamDiff_ι_of_isLogarithmicOneForm hη) hw)

/-- Non-vacuity witness showing that all standing and cofactor hypotheses over a positive prime
characteristic field hold simultaneously (`ZMod 2`, `n = 3`, `r = 1`, `d = 5`, `m = 3`). -/
theorem standing_hypotheses_nonempty :
    ∃ (p n r d m : ℕ) (_ : Fact p.Prime) (_ : CharP (ZMod 2) p)
      (ω : ↥(⋀[MvPolynomial (Fin n) (ZMod 2)]^r Ω[MvPolynomial (Fin n) (ZMod 2)⁄ZMod 2]))
      (F : Fin m → MvPolynomial (Fin n) (ZMod 2))
      (lam : Fin m → FractionRing (MvPolynomial (Fin n) (ZMod 2))),
      1 ≤ r ∧ r < n ∧ 1 ≤ d ∧ 1 ≤ m ∧ ω ≠ 0 ∧
        ω ∈ polyFormsOfDegree (ZMod 2) n r d ∧
        Pairwise (fun i j ↦ DistinctIrreds (ZMod 2) n (F i) (F j)) ∧
        (∀ i, Irreducible (F i)) ∧
        (∀ i, IsInvariantPoly (ZMod 2) n ω (F i)) ∧
        (∀ i, lam i ∈ ratDiffConstants (ZMod 2) n p) ∧
        (∀ i, lam i ≠ 0) ∧
        (∑ i : Fin m, lam i •
          (toRatForm (ZMod 2) n (r + 1) (cofactor (ZMod 2) n ω (F i)) :
            ExteriorAlgebra (FractionRing (MvPolynomial (Fin n) (ZMod 2)))
              Ω[FractionRing (MvPolynomial (Fin n) (ZMod 2))⁄ZMod 2])) = 0 := by
  obtain ⟨p, n, r, d, m, hp, hc, ω, F, lam, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    _⟩ := proposition_log_disproof
  exact ⟨p, n, r, d, m, hp, hc, ω, F, lam, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

private lemma D_add_pow4_eq_D_of_two_eq_zero {K S : Type*} [Field K] [CommRing S] [Algebra K S]
    (h2 : (2 : S) = 0) (x : S) :
    KaehlerDifferential.D K S (x ^ 4 + x) = KaehlerDifferential.D K S x := by
  have h4 : (4 : S) = 0 := by rw [show (4 : S) = 2 * 2 by ring, h2, zero_mul]
  rw [Derivation.map_add, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul S 4, Nat.cast_ofNat,
    h4, zero_smul, zero_add]

private lemma D_sq_eq_zero_of_two_eq_zero {K S : Type*} [Field K] [CommRing S] [Algebra K S]
    (h2 : (2 : S) = 0) (x : S) :
    KaehlerDifferential.D K S (x ^ 2) = 0 := by
  rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul S 2, Nat.cast_ofNat, h2, zero_smul]

private lemma rat_D_X0_pow4_add_X0 :
    KaehlerDifferential.D (ZMod 2) (FractionRing (MvPolynomial (Fin 4) (ZMod 2)))
      (algebraMap (MvPolynomial (Fin 4) (ZMod 2))
        (FractionRing (MvPolynomial (Fin 4) (ZMod 2))) (X 0 ^ 4 + X 0)) =
      ratKaehlerBasis (ZMod 2) 4 0 := by
  rw [map_add, map_pow, D_add_pow4_eq_D_of_two_eq_zero (two_eq_zero_rat 4), ratKaehlerBasis_apply]

private noncomputable def factor1_omega :
    ↥(⋀[MvPolynomial (Fin 4) (ZMod 2)]^2 Ω[MvPolynomial (Fin 4) (ZMod 2)⁄ZMod 2]) :=
  let B : MvPolynomial (Fin 4) (ZMod 2) := X 0 ^ 4 + X 0
  let e01 : Set.powersetCard (Fin 4) 2 := ⟨{0, 1}, Set.powersetCard.mem_iff.mpr (by decide)⟩
  let e23 : Set.powersetCard (Fin 4) 2 := ⟨{2, 3}, Set.powersetCard.mem_iff.mpr (by decide)⟩
  B • (polyKaehlerBasis (ZMod 2) 4).exteriorPower 2 e01 +
    B ^ 2 • (polyKaehlerBasis (ZMod 2) 4).exteriorPower 2 e23

private lemma factor1_ω_mem :
    factor1_omega ∈ polyFormsOfDegree (ZMod 2) 4 2 8 := by
  let R := MvPolynomial (Fin 4) (ZMod 2)
  let B : R := X 0 ^ 4 + X 0
  let e01 : Set.powersetCard (Fin 4) 2 := ⟨{0, 1}, Set.powersetCard.mem_iff.mpr (by decide)⟩
  let e23 : Set.powersetCard (Fin 4) 2 := ⟨{2, 3}, Set.powersetCard.mem_iff.mpr (by decide)⟩
  have hBdeg : B.totalDegree ≤ 4 := le_trans (MvPolynomial.totalDegree_add _ _)
    (max_le (by rw [MvPolynomial.totalDegree_X_pow]) (by rw [MvPolynomial.totalDegree_X]; decide))
  have hB2deg : (B ^ 2).totalDegree ≤ 8 :=
    le_trans (MvPolynomial.totalDegree_pow _ _) (by omega)
  have hadd_deg : (B + B ^ 2).totalDegree ≤ 8 :=
    le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by omega) hB2deg)
  have he23_01 : e23 ≠ e01 := by decide
  rw [mem_polyFormsOfDegree_iff]
  intro s
  change ((polyKaehlerBasis (ZMod 2) 4).exteriorPower 2).repr
      (B • (polyKaehlerBasis (ZMod 2) 4).exteriorPower 2 e01 +
        B ^ 2 • (polyKaehlerBasis (ZMod 2) 4).exteriorPower 2 e23) s ∈
    MvPolynomial.restrictTotalDegree (Fin 4) (ZMod 2) 8
  rw [map_add, map_smul, map_smul, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
    Module.Basis.repr_self, Module.Basis.repr_self, Finsupp.single_apply, Finsupp.single_apply,
    smul_eq_mul, smul_eq_mul, MvPolynomial.mem_restrictTotalDegree]
  by_cases h1 : e01 = s
  · subst h1
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h he23_01), mul_one, mul_zero, add_zero]
    exact le_trans hBdeg (by decide : 4 ≤ 8)
  · by_cases h2 : e23 = s
    · subst h2
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_zero, mul_one, zero_add]
      exact hB2deg
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h2), mul_zero, mul_zero, add_zero,
        MvPolynomial.totalDegree_zero]
      exact Nat.zero_le 8

private lemma factor1_coe_omega :
    let R := MvPolynomial (Fin 4) (ZMod 2)
    let B : R := X 0 ^ 4 + X 0
    (factor1_omega : ExteriorAlgebra R Ω[R⁄ZMod 2]) =
      B • (ExteriorAlgebra.ι R (polyKaehlerBasis (ZMod 2) 4 0) *
            ExteriorAlgebra.ι R (polyKaehlerBasis (ZMod 2) 4 1)) +
      B ^ 2 • (ExteriorAlgebra.ι R (polyKaehlerBasis (ZMod 2) 4 2) *
            ExteriorAlgebra.ι R (polyKaehlerBasis (ZMod 2) 4 3)) := by
  intro R B
  have h2R : (2 : R) = 0 := two_eq_zero_mvPoly 4
  let e01 : Set.powersetCard (Fin 4) 2 := ⟨{0, 1}, Set.powersetCard.mem_iff.mpr (by decide)⟩
  let e23 : Set.powersetCard (Fin 4) 2 := ⟨{2, 3}, Set.powersetCard.mem_iff.mpr (by decide)⟩
  let dxp : Fin 4 → ExteriorAlgebra R Ω[R⁄ZMod 2] :=
    fun j ↦ ExteriorAlgebra.ι R (polyKaehlerBasis (ZMod 2) 4 j)
  have he01p : ((polyKaehlerBasis (ZMod 2) 4).exteriorPower 2 e01 :
      ExteriorAlgebra R Ω[R⁄ZMod 2]) = dxp 0 * dxp 1 := by
    rw [← ExteriorAlgebra.basis_eq_coe_basis]
    exact (exteriorAlgebra_basis_pair h2R (polyKaehlerBasis (ZMod 2) 4)
      (by decide : (0 : Fin 4) ≠ 1)).symm
  have he23p : ((polyKaehlerBasis (ZMod 2) 4).exteriorPower 2 e23 :
      ExteriorAlgebra R Ω[R⁄ZMod 2]) = dxp 2 * dxp 3 := by
    rw [← ExteriorAlgebra.basis_eq_coe_basis]
    exact (exteriorAlgebra_basis_pair h2R (polyKaehlerBasis (ZMod 2) 4)
      (by decide : (2 : Fin 4) ≠ 3)).symm
  change ((B • (polyKaehlerBasis (ZMod 2) 4).exteriorPower 2 e01 +
      B ^ 2 • (polyKaehlerBasis (ZMod 2) 4).exteriorPower 2 e23 : ↥(⋀[R]^2 Ω[R⁄ZMod 2])) :
      ExteriorAlgebra R Ω[R⁄ZMod 2]) = _
  rw [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul, he01p, he23p]

private lemma factor1_inv
    (i : Fin 3)
    (F : Fin 3 → MvPolynomial (Fin 4) (ZMod 2))
    (hF : F = ![X 0, X 0 + 1, X 0 ^ 2 + X 0 + 1])
    (hdvd : F i ∣ (X (0 : Fin 4) ^ 4 + X 0 : MvPolynomial (Fin 4) (ZMod 2)))
    (hIrr : Irreducible (F i)) :
    IsInvariantPoly (ZMod 2) 4 factor1_omega (F i) := by
  let R := MvPolynomial (Fin 4) (ZMod 2)
  let B : R := X 0 ^ 4 + X 0
  subst hF
  obtain ⟨_, _, _, hd_x, hd_x1, hd_x2⟩ := zmod2_low_irreds
  have h2R : (2 : R) = 0 := two_eq_zero_mvPoly 4
  let dxp : Fin 4 → ExteriorAlgebra R Ω[R⁄ZMod 2] :=
    fun j ↦ ExteriorAlgebra.ι R (polyKaehlerBasis (ZMod 2) 4 j)
  have hωp : (factor1_omega : ExteriorAlgebra R Ω[R⁄ZMod 2]) =
      B • (dxp 0 * dxp 1) + B ^ 2 • (dxp 2 * dxp 3) := factor1_coe_omega
  let P3 : Fin 3 → (ZMod 2)[X] :=
    ![Polynomial.X, Polynomial.X + 1, Polynomial.X ^ 2 + Polynomial.X + 1]
  have hFP : (![X 0, X 0 + 1, X 0 ^ 2 + X 0 + 1] : Fin 3 → R) i =
      (P3 i).toMvPolynomial 0 := by fin_cases i <;> simp [P3]
  have hP3_d : Polynomial.derivative (P3 i) ≠ 0 := by
    fin_cases i <;> [exact hd_x; exact hd_x1; exact hd_x2]
  obtain ⟨hDF0, hD⟩ := D_toMvPolynomial_zero (n := 4) (P3 i) hP3_d
  have hp0 : MvPolynomial.pderiv 0
      ((![X 0, X 0 + 1, X 0 ^ 2 + X 0 + 1] : Fin 3 → R) i) = 1 := by
    fin_cases i <;> simp [h2R]
  rw [← hFP] at hDF0 hD
  rw [hp0, one_smul] at hDF0
  obtain ⟨Q, hQ⟩ := hdvd
  refine (isInvariantPoly_iff (ZMod 2) 4).mpr ⟨hD, (B * Q) • ⟨dxp 2 * dxp 3 * dxp 0,
    SetLike.mul_mem_graded (SetLike.mul_mem_graded
      (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _)
      (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _))
      (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _)⟩, ?_⟩
  rw [hωp, hDF0, add_mul, smul_mul_assoc, smul_mul_assoc]
  have h010 : dxp 0 * dxp 1 * dxp 0 = 0 := by
    rw [mul_assoc, ι_mul_comm_of_two_eq_zero h2R (polyKaehlerBasis (ZMod 2) 4 1),
      ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]
  rw [h010, smul_zero, zero_add]
  simp only [Submodule.coe_smul, smul_smul, mul_assoc]
  congr 2
  calc
    B ^ 2 = B * (X 0 ^ 4 + X 0) := sq B
    _ = B * ((![X 0, X 0 + 1, X 0 ^ 2 + X 0 + 1] : Fin 3 → R) i * Q) := by rw [hQ]
    _ = (![X 0, X 0 + 1, X 0 ^ 2 + X 0 + 1] : Fin 3 → R) i * (B * Q) := by ring

private lemma mapExterior_ι_polyKaehlerBasis (K : Type*) [Field K] (n : ℕ) (i : Fin n) :
    KaehlerDifferential.mapExterior
        (IsScalarTower.toAlgHom K (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)))
        (ExteriorAlgebra.ι (MvPolynomial (Fin n) K) (polyKaehlerBasis K n i)) =
      ExteriorAlgebra.ι (FractionRing (MvPolynomial (Fin n) K)) (ratKaehlerBasis K n i) := by
  rw [KaehlerDifferential.mapExterior_ι, mapSemilinear_polyKaehlerBasis]

private lemma factor1_rat_eq
    (B : MvPolynomial (Fin 4) (ZMod 2))
    (ω : ↥(⋀[MvPolynomial (Fin 4) (ZMod 2)]^2 Ω[MvPolynomial (Fin 4) (ZMod 2)⁄ZMod 2]))
    (hωp : (ω : ExteriorAlgebra (MvPolynomial (Fin 4) (ZMod 2))
        Ω[MvPolynomial (Fin 4) (ZMod 2)⁄ZMod 2]) =
      B • (ExteriorAlgebra.ι (MvPolynomial (Fin 4) (ZMod 2)) (polyKaehlerBasis (ZMod 2) 4 0) *
            ExteriorAlgebra.ι (MvPolynomial (Fin 4) (ZMod 2)) (polyKaehlerBasis (ZMod 2) 4 1)) +
      B ^ 2 • (ExteriorAlgebra.ι (MvPolynomial (Fin 4) (ZMod 2)) (polyKaehlerBasis (ZMod 2) 4 2) *
            ExteriorAlgebra.ι (MvPolynomial (Fin 4) (ZMod 2)) (polyKaehlerBasis (ZMod 2) 4 3))) :
    (toRatForm (ZMod 2) 4 2 ω :
        ExteriorAlgebra (FractionRing (MvPolynomial (Fin 4) (ZMod 2)))
          Ω[FractionRing (MvPolynomial (Fin 4) (ZMod 2))⁄ZMod 2]) =
      algebraMap (MvPolynomial (Fin 4) (ZMod 2))
          (FractionRing (MvPolynomial (Fin 4) (ZMod 2))) B •
        (ExteriorAlgebra.ι (FractionRing (MvPolynomial (Fin 4) (ZMod 2)))
            (ratKaehlerBasis (ZMod 2) 4 0) *
          ExteriorAlgebra.ι (FractionRing (MvPolynomial (Fin 4) (ZMod 2)))
            (ratKaehlerBasis (ZMod 2) 4 1)) +
      algebraMap (MvPolynomial (Fin 4) (ZMod 2))
          (FractionRing (MvPolynomial (Fin 4) (ZMod 2))) (B ^ 2) •
        (ExteriorAlgebra.ι (FractionRing (MvPolynomial (Fin 4) (ZMod 2)))
            (ratKaehlerBasis (ZMod 2) 4 2) *
          ExteriorAlgebra.ι (FractionRing (MvPolynomial (Fin 4) (ZMod 2)))
            (ratKaehlerBasis (ZMod 2) 4 3)) := by
  let S := FractionRing (MvPolynomial (Fin 4) (ZMod 2))
  have h1 := coe_toRatForm_apply (ZMod 2) 4 ω
  rw [hωp] at h1
  rw [h1, map_add, KaehlerDifferential.mapExterior_smul, KaehlerDifferential.mapExterior_smul,
    IsScalarTower.toAlgHom_apply, IsScalarTower.toAlgHom_apply, map_mul, map_mul,
    mapExterior_ι_polyKaehlerBasis (ZMod 2) 4 0,
    mapExterior_ι_polyKaehlerBasis (ZMod 2) 4 1,
    mapExterior_ι_polyKaehlerBasis (ZMod 2) 4 2,
    mapExterior_ι_polyKaehlerBasis (ZMod 2) 4 3]

private lemma factor1_poly_setup :
    ∃ (B : MvPolynomial (Fin 4) (ZMod 2))
      (ω : ↥(⋀[MvPolynomial (Fin 4) (ZMod 2)]^2 Ω[MvPolynomial (Fin 4) (ZMod 2)⁄ZMod 2]))
      (F : Fin 3 → MvPolynomial (Fin 4) (ZMod 2))
      (lam : Fin 3 → FractionRing (MvPolynomial (Fin 4) (ZMod 2))),
      B ≠ 0 ∧ ω ≠ 0 ∧ ω ∈ polyFormsOfDegree (ZMod 2) 4 2 8 ∧
      Pairwise (fun i j ↦ DistinctIrreds (ZMod 2) 4 (F i) (F j)) ∧
      (∀ i, Irreducible (F i)) ∧
      (∀ i, IsInvariantPoly (ZMod 2) 4 ω (F i)) ∧
      (∀ i, lam i ∈ ratDiffConstants (ZMod 2) 4 2) ∧
      (∀ i, lam i ≠ 0) ∧
      (∑ i : Fin 3, lam i • polyDlog (ZMod 2) 4 (F i)) = 0 ∧
      KaehlerDifferential.D (ZMod 2) (FractionRing (MvPolynomial (Fin 4) (ZMod 2)))
        (algebraMap (MvPolynomial (Fin 4) (ZMod 2))
          (FractionRing (MvPolynomial (Fin 4) (ZMod 2))) B) = ratKaehlerBasis (ZMod 2) 4 0 ∧
      (toRatForm (ZMod 2) 4 2 ω :
          ExteriorAlgebra (FractionRing (MvPolynomial (Fin 4) (ZMod 2)))
            Ω[FractionRing (MvPolynomial (Fin 4) (ZMod 2))⁄ZMod 2]) =
        algebraMap (MvPolynomial (Fin 4) (ZMod 2))
            (FractionRing (MvPolynomial (Fin 4) (ZMod 2))) B •
          (ExteriorAlgebra.ι (FractionRing (MvPolynomial (Fin 4) (ZMod 2)))
              (ratKaehlerBasis (ZMod 2) 4 0) *
            ExteriorAlgebra.ι (FractionRing (MvPolynomial (Fin 4) (ZMod 2)))
              (ratKaehlerBasis (ZMod 2) 4 1)) +
        algebraMap (MvPolynomial (Fin 4) (ZMod 2))
            (FractionRing (MvPolynomial (Fin 4) (ZMod 2))) (B ^ 2) •
          (ExteriorAlgebra.ι (FractionRing (MvPolynomial (Fin 4) (ZMod 2)))
              (ratKaehlerBasis (ZMod 2) 4 2) *
            ExteriorAlgebra.ι (FractionRing (MvPolynomial (Fin 4) (ZMod 2)))
              (ratKaehlerBasis (ZMod 2) 4 3)) := by
  let R := MvPolynomial (Fin 4) (ZMod 2)
  let S := FractionRing R
  let B : R := X 0 ^ 4 + X 0
  let e01 : Set.powersetCard (Fin 4) 2 := ⟨{0, 1}, Set.powersetCard.mem_iff.mpr (by decide)⟩
  let F : Fin 3 → R := ![X 0, X 0 + 1, X 0 ^ 2 + X 0 + 1]
  let lam : Fin 3 → S := ![algebraMap R S (X 0 ^ 4),
    algebraMap R S (X 0 ^ 4 + 1), algebraMap R S (X 0 ^ 4 + X 0 ^ 2 + 1)]
  obtain ⟨hIrr, hDist, hlam, hdvd, hdlog⟩ := rat_sum_lam_dlog_B4 4
  have hB0 : B ≠ 0 := fun h0 ↦ one_ne_zero (α := ZMod 2) (by
    have hp := congrArg (fun q : R ↦
      MvPolynomial.eval (fun _ : Fin 4 ↦ (0 : ZMod 2)) (MvPolynomial.pderiv (0 : Fin 4) q)) h0
    simp [B] at hp)
  have hω_ne : factor1_omega ≠ 0 := fun h0 ↦ hB0 (by
    let dxp : Fin 4 → ExteriorAlgebra R Ω[R⁄ZMod 2] :=
      fun j ↦ ExteriorAlgebra.ι R (polyKaehlerBasis (ZMod 2) 4 j)
    have hcoe : (factor1_omega : ExteriorAlgebra R Ω[R⁄ZMod 2]) = 0 := by
      rw [h0, ZeroMemClass.coe_zero]
    have heq : B • (dxp 0 * dxp 1) + B ^ 2 • (dxp 2 * dxp 3) = 0 :=
      factor1_coe_omega.symm.trans hcoe
    have h2R : (2 : R) = 0 := two_eq_zero_mvPoly 4
    have hp01 : dxp 0 * dxp 1 = (polyKaehlerBasis (ZMod 2) 4).ExteriorAlgebra {0, 1} :=
      exteriorAlgebra_basis_pair h2R (polyKaehlerBasis (ZMod 2) 4) (by decide : (0 : Fin 4) ≠ 1)
    have hp23 : dxp 2 * dxp 3 = (polyKaehlerBasis (ZMod 2) 4).ExteriorAlgebra {2, 3} :=
      exteriorAlgebra_basis_pair h2R (polyKaehlerBasis (ZMod 2) 4) (by decide : (2 : Fin 4) ≠ 3)
    rw [hp01, hp23] at heq
    have hr := congrArg (fun x ↦ (polyKaehlerBasis (ZMod 2) 4).ExteriorAlgebra.repr x {0, 1}) heq
    have hne : ({2, 3} : Finset (Fin 4)) ≠ {0, 1} := by decide
    simpa [hne] using hr)
  have hDB : KaehlerDifferential.D (ZMod 2) S (algebraMap R S B) =
      ratKaehlerBasis (ZMod 2) 4 0 :=
    rat_D_X0_pow4_add_X0
  exact ⟨B, factor1_omega, F, lam, hB0, hω_ne, factor1_ω_mem, hDist, hIrr,
    fun i ↦ factor1_inv i F rfl (hdvd i) (hIrr i),
    fun i ↦ (hlam i).1, fun i ↦ (hlam i).2, hdlog, hDB,
    factor1_rat_eq B factor1_omega factor1_coe_omega⟩

private lemma factor1_deRham_eq_zero
    (B : MvPolynomial (Fin 4) (ZMod 2))
    (ω : ↥(⋀[MvPolynomial (Fin 4) (ZMod 2)]^2 Ω[MvPolynomial (Fin 4) (ZMod 2)⁄ZMod 2]))
    (hDB : KaehlerDifferential.D (ZMod 2) (FractionRing (MvPolynomial (Fin 4) (ZMod 2)))
      (algebraMap (MvPolynomial (Fin 4) (ZMod 2))
        (FractionRing (MvPolynomial (Fin 4) (ZMod 2))) B) = ratKaehlerBasis (ZMod 2) 4 0)
    (hωS : (toRatForm (ZMod 2) 4 2 ω :
        ExteriorAlgebra (FractionRing (MvPolynomial (Fin 4) (ZMod 2)))
          Ω[FractionRing (MvPolynomial (Fin 4) (ZMod 2))⁄ZMod 2]) =
      algebraMap (MvPolynomial (Fin 4) (ZMod 2))
          (FractionRing (MvPolynomial (Fin 4) (ZMod 2))) B •
        (ExteriorAlgebra.ι (FractionRing (MvPolynomial (Fin 4) (ZMod 2)))
            (ratKaehlerBasis (ZMod 2) 4 0) *
          ExteriorAlgebra.ι (FractionRing (MvPolynomial (Fin 4) (ZMod 2)))
            (ratKaehlerBasis (ZMod 2) 4 1)) +
      algebraMap (MvPolynomial (Fin 4) (ZMod 2))
          (FractionRing (MvPolynomial (Fin 4) (ZMod 2))) (B ^ 2) •
        (ExteriorAlgebra.ι (FractionRing (MvPolynomial (Fin 4) (ZMod 2)))
            (ratKaehlerBasis (ZMod 2) 4 2) *
          ExteriorAlgebra.ι (FractionRing (MvPolynomial (Fin 4) (ZMod 2)))
            (ratKaehlerBasis (ZMod 2) 4 3))) :
    KaehlerDifferential.deRhamDiff (ZMod 2) (FractionRing (MvPolynomial (Fin 4) (ZMod 2)))
      (toRatForm (ZMod 2) 4 2 ω :
        ExteriorAlgebra (FractionRing (MvPolynomial (Fin 4) (ZMod 2)))
          Ω[FractionRing (MvPolynomial (Fin 4) (ZMod 2))⁄ZMod 2]) = 0 := by
  let R := MvPolynomial (Fin 4) (ZMod 2)
  let S := FractionRing R
  have h2S : (2 : S) = 0 := two_eq_zero_rat 4
  let dx : Fin 4 → ExteriorAlgebra S Ω[S⁄ZMod 2] :=
    fun i ↦ ExteriorAlgebra.ι S (ratKaehlerBasis (ZMod 2) 4 i)
  have hdz : ∀ i j, KaehlerDifferential.deRhamDiff (ZMod 2) S (dx i * dx j) = 0 := fun i j ↦ by
    rw [KaehlerDifferential.deRhamDiff_mul, KaehlerDifferential.deRhamDiff_ι,
      KaehlerDifferential.deRhamDiff_ι, ratKaehlerBasis_apply, ratKaehlerBasis_apply,
      KaehlerDifferential.extDeriv_D, KaehlerDifferential.extDeriv_D, zero_mul, mul_zero,
      add_zero]
  have hDB2 : KaehlerDifferential.D (ZMod 2) S (algebraMap R S (B ^ 2)) = 0 := by
    have hsq : algebraMap R S (B ^ 2) = (algebraMap R S B) ^ 2 := map_pow (algebraMap R S) B 2
    rw [hsq]
    exact D_sq_eq_zero_of_two_eq_zero h2S (algebraMap R S B)
  have ht1 : KaehlerDifferential.deRhamDiff (ZMod 2) S
      (algebraMap R S B • (dx 0 * dx 1)) = 0 := by
    rw [KaehlerDifferential.deRhamDiff_smul, hdz 0 1, smul_zero, add_zero, hDB]
    change dx 0 * (dx 0 * dx 1) = 0
    rw [← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]
  have ht2 : KaehlerDifferential.deRhamDiff (ZMod 2) S
      (algebraMap R S (B ^ 2) • (dx 2 * dx 3)) = 0 := by
    rw [KaehlerDifferential.deRhamDiff_smul, hdz 2 3, smul_zero, add_zero, hDB2, map_zero,
      zero_mul]
  rw [hωS, (KaehlerDifferential.deRhamDiff (ZMod 2) S).map_add, ht1, ht2, add_zero]

private lemma factor1_sum_eq_zero
    (ω : ↥(⋀[MvPolynomial (Fin 4) (ZMod 2)]^2 Ω[MvPolynomial (Fin 4) (ZMod 2)⁄ZMod 2]))
    (F : Fin 3 → MvPolynomial (Fin 4) (ZMod 2))
    (lam : Fin 3 → FractionRing (MvPolynomial (Fin 4) (ZMod 2)))
    (hInv : ∀ i, IsInvariantPoly (ZMod 2) 4 ω (F i))
    (hdlog : (∑ i : Fin 3, lam i • polyDlog (ZMod 2) 4 (F i)) = 0) :
    (∑ i : Fin 3, lam i •
      (toRatForm (ZMod 2) 4 3 (cofactor (ZMod 2) 4 ω (F i)) :
        ExteriorAlgebra (FractionRing (MvPolynomial (Fin 4) (ZMod 2)))
          Ω[FractionRing (MvPolynomial (Fin 4) (ZMod 2))⁄ZMod 2])) = 0 := by
  let S := FractionRing (MvPolynomial (Fin 4) (ZMod 2))
  have hterm : ∀ i : Fin 3, lam i •
      (toRatForm (ZMod 2) 4 3 (cofactor (ZMod 2) 4 ω (F i)) : ExteriorAlgebra S Ω[S⁄ZMod 2]) =
      (toRatForm (ZMod 2) 4 2 ω : ExteriorAlgebra S Ω[S⁄ZMod 2]) *
        ExteriorAlgebra.ι S (lam i • polyDlog (ZMod 2) 4 (F i)) := fun i ↦ by
    rw [LinearMap.map_smul, mul_smul_comm]
    exact congrArg (lam i • ·) (toRatForm_cofactor_eq (ZMod 2) 4 (hInv i)).symm
  have hsum_term : (∑ i : Fin 3, lam i •
      (toRatForm (ZMod 2) 4 3 (cofactor (ZMod 2) 4 ω (F i)) : ExteriorAlgebra S Ω[S⁄ZMod 2])) =
      (toRatForm (ZMod 2) 4 2 ω : ExteriorAlgebra S Ω[S⁄ZMod 2]) *
        ExteriorAlgebra.ι S (∑ i : Fin 3, lam i • polyDlog (ZMod 2) 4 (F i)) := by
    rw [map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hterm i
  have hzero_ι : ExteriorAlgebra.ι S (∑ i : Fin 3, lam i • polyDlog (ZMod 2) 4 (F i)) = 0 := by
    rw [hdlog, map_zero]
  rw [hsum_term, hzero_ι, mul_zero]

/-- Formal refutation of Proposition 6.2 (`main.tex:795-811`) over `ZMod 2`
(`n = 4`, `r = 2`, `d = 8`, `m = 3`). -/
theorem proposition_factor1_disproof :
    ∃ (p n r d m : ℕ) (_ : Fact p.Prime) (_ : CharP (ZMod 2) p)
      (ω : ↥(⋀[MvPolynomial (Fin n) (ZMod 2)]^r Ω[MvPolynomial (Fin n) (ZMod 2)⁄ZMod 2]))
      (F : Fin m → MvPolynomial (Fin n) (ZMod 2))
      (lam : Fin m → FractionRing (MvPolynomial (Fin n) (ZMod 2))),
      1 ≤ r ∧ r < n ∧ 1 ≤ d ∧ 1 ≤ m ∧ ω ≠ 0 ∧
        ω ∈ polyFormsOfDegree (ZMod 2) n r d ∧
        Pairwise (fun i j ↦ DistinctIrreds (ZMod 2) n (F i) (F j)) ∧
        (∀ i, Irreducible (F i)) ∧
        (∀ i, IsInvariantPoly (ZMod 2) n ω (F i)) ∧
        (∀ i, lam i ∈ ratDiffConstants (ZMod 2) n p) ∧
        (∀ i, lam i ≠ 0) ∧
        (∑ i : Fin m, lam i •
          (toRatForm (ZMod 2) n (r + 1) (cofactor (ZMod 2) n ω (F i)) :
            ExteriorAlgebra (FractionRing (MvPolynomial (Fin n) (ZMod 2)))
              Ω[FractionRing (MvPolynomial (Fin n) (ZMod 2))⁄ZMod 2])) =
          KaehlerDifferential.deRhamDiff (ZMod 2)
            (FractionRing (MvPolynomial (Fin n) (ZMod 2)))
            (toRatForm (ZMod 2) n r ω :
              ExteriorAlgebra (FractionRing (MvPolynomial (Fin n) (ZMod 2)))
                Ω[FractionRing (MvPolynomial (Fin n) (ZMod 2))⁄ZMod 2]) ∧
        ¬ ∃ η : Ω[FractionRing (MvPolynomial (Fin n) (ZMod 2))⁄ZMod 2],
          IsLogarithmicOneForm (ZMod 2) n p η ∧ η ≠ 0 ∧
            (toRatForm (ZMod 2) n r ω :
              ExteriorAlgebra (FractionRing (MvPolynomial (Fin n) (ZMod 2)))
                Ω[FractionRing (MvPolynomial (Fin n) (ZMod 2))⁄ZMod 2]) *
              ExteriorAlgebra.ι _ η =
              KaehlerDifferential.deRhamDiff (ZMod 2)
                (FractionRing (MvPolynomial (Fin n) (ZMod 2)))
                (toRatForm (ZMod 2) n r ω :
                  ExteriorAlgebra (FractionRing (MvPolynomial (Fin n) (ZMod 2)))
                    Ω[FractionRing (MvPolynomial (Fin n) (ZMod 2))⁄ZMod 2]) := by
  obtain ⟨B, ω, F, lam, hB0, hω_ne, hω_mem, hDist, hIrr, hInv, hlam1, hlam2, hdlog, hDB, hωS⟩ :=
    factor1_poly_setup
  have hdω := factor1_deRham_eq_zero B ω hDB hωS
  have hrel : (∑ i : Fin 3, lam i •
      (toRatForm (ZMod 2) 4 3 (cofactor (ZMod 2) 4 ω (F i)) :
        ExteriorAlgebra (FractionRing (MvPolynomial (Fin 4) (ZMod 2)))
          Ω[FractionRing (MvPolynomial (Fin 4) (ZMod 2))⁄ZMod 2])) =
      KaehlerDifferential.deRhamDiff (ZMod 2)
        (FractionRing (MvPolynomial (Fin 4) (ZMod 2)))
        (toRatForm (ZMod 2) 4 2 ω :
          ExteriorAlgebra (FractionRing (MvPolynomial (Fin 4) (ZMod 2)))
            Ω[FractionRing (MvPolynomial (Fin 4) (ZMod 2))⁄ZMod 2]) :=
    (factor1_sum_eq_zero ω F lam hInv hdlog).trans hdω.symm
  refine ⟨2, 4, 2, 8, 3, ⟨by decide⟩, inferInstance, ω, F, lam,
    by decide, by decide, by decide, by decide, hω_ne, hω_mem, hDist, hIrr, hInv,
    hlam1, hlam2, hrel, ?_⟩
  rintro ⟨η, _, hne0, hw⟩
  rw [hdω] at hw
  let S := FractionRing (MvPolynomial (Fin 4) (ZMod 2))
  let dx : Fin 4 → ExteriorAlgebra S Ω[S⁄ZMod 2] :=
    fun i ↦ ExteriorAlgebra.ι S (ratKaehlerBasis (ZMod 2) 4 i)
  let c : Fin 4 → S := fun j ↦ (ratKaehlerBasis (ZMod 2) 4).repr η j
  have hη_sum : η = ∑ j : Fin 4, c j • ratKaehlerBasis (ZMod 2) 4 j :=
    ((ratKaehlerBasis (ZMod 2) 4).sum_repr η).symm
  have hιη : ExteriorAlgebra.ι S η = c 0 • dx 0 + c 1 • dx 1 + c 2 • dx 2 + c 3 • dx 3 := by
    rw [hη_sum, map_sum, Fin.sum_univ_four]
    simp only [dx, map_smul]
  rw [hωS, hιη] at hw
  have hc0 := ext4_symplectic_nondeg (two_eq_zero_rat 4) (ratKaehlerBasis (ZMod 2) 4)
    (rat_algebraMap_ne_zero hB0) (rat_algebraMap_ne_zero (pow_ne_zero 2 hB0)) c hw
  rw [hη_sum, Fin.sum_univ_four, hc0 0, hc0 1, hc0 2, hc0 3] at hne0
  simp only [zero_smul, add_zero] at hne0
  exact hne0 rfl

private lemma masks6_setup :
    ∃ F6 : Fin 6 → MvPolynomial (Fin 2) (ZMod 2),
      (∀ i, F6 i ∣ X (0 : Fin 2) ^ 16 + X 0) ∧
      Pairwise (fun i j ↦ DistinctIrreds (ZMod 2) 2 (F6 i) (F6 j)) ∧
      (∀ i, Irreducible (F6 i)) ∧
      (∀ i, MvPolynomial.pderiv 1 (F6 i) = 0 ∧
        KaehlerDifferential.D (ZMod 2) (MvPolynomial (Fin 2) (ZMod 2)) (F6 i) =
          MvPolynomial.pderiv 0 (F6 i) • polyKaehlerBasis (ZMod 2) 2 0 ∧
        KaehlerDifferential.D (ZMod 2) (MvPolynomial (Fin 2) (ZMod 2)) (F6 i) ≠ 0) := by
  obtain ⟨P, hP_inj, hP_irr, hP_deriv, hP_prod⟩ := exists_six_irred_dvd_X16_add_X_zmod2
  let F6 : Fin 6 → MvPolynomial (Fin 2) (ZMod 2) := fun i ↦ (P i).toMvPolynomial 0
  have hdvd : ∀ i, F6 i ∣ X (0 : Fin 2) ^ 16 + X 0 := fun i ↦ by
    obtain ⟨q, hq⟩ := hP_prod ▸ Finset.dvd_prod_of_mem P (Finset.mem_univ i)
    have hm := congrArg (Polynomial.toMvPolynomial (R := ZMod 2) (0 : Fin 2)) hq
    simp only [map_add, map_pow, map_mul, Polynomial.toMvPolynomial_X] at hm
    exact ⟨q.toMvPolynomial 0, hm⟩
  have hDist : Pairwise (fun i j ↦ DistinctIrreds (ZMod 2) 2 (F6 i) (F6 j)) := fun i j hij ↦
    distinctIrreds_zmod2_iff.mpr fun heq ↦ hij (hP_inj (toMvPolynomial_injective 0 heq))
  refine ⟨F6, hdvd, hDist, fun i ↦ irreducible_toMvPolynomial 0 (hP_irr i), fun i ↦ ?_⟩
  obtain ⟨hD_eq, hD_ne⟩ := D_toMvPolynomial_zero (n := 2) (P i) (hP_deriv i)
  exact ⟨pderiv_toMvPolynomial_ne (by decide : (1 : Fin 2) ≠ 0) (P i), hD_eq, hD_ne⟩

/-- Formal refutation of Theorem 5.3 / Theorem A (`main.tex:158-161, 639-678`) over `ZMod 2`
(`n = 2`, `r = 1`, `d = 16`). -/
theorem theorem_main_disproof :
    ∃ (p n r d : ℕ) (_ : Fact p.Prime) (_ : CharP (ZMod 2) p)
      (ω : ↥(⋀[MvPolynomial (Fin n) (ZMod 2)]^r Ω[MvPolynomial (Fin n) (ZMod 2)⁄ZMod 2]))
      (F : Fin (dimN (ZMod 2) n (d - 1) (r + 1) p + r + 1) →
        MvPolynomial (Fin n) (ZMod 2)),
      1 ≤ r ∧ r < n ∧ 1 ≤ d ∧ ω ≠ 0 ∧
        ω ∈ polyFormsOfDegree (ZMod 2) n r d ∧
        Pairwise (fun i j ↦ DistinctIrreds (ZMod 2) n (F i) (F j)) ∧
        (∀ i, Irreducible (F i)) ∧
        (∀ i, IsInvariantPoly (ZMod 2) n ω (F i)) ∧
        ¬ ∃ f : FractionRing (MvPolynomial (Fin n) (ZMod 2)),
          IsRationalFirstIntegral (ZMod 2) n (toRatForm (ZMod 2) n r ω) f := by
  let P : Fin 2 → MvPolynomial (Fin 2) (ZMod 2) := ![X 0 ^ 16 + X 0, X 1 ^ 2]
  let ω := rotationalForm (ZMod 2) 2 P
  have hω_eq : ω = polyForm1 2 ![X 1 ^ 2, X 0 ^ 16 + X 0] := rotationalForm_zmod2_two P
  have hle : dimN (ZMod 2) 2 (16 - 1) (1 + 1) 2 + 1 + 1 ≤ 6 := by
    have hd := dimN_le_min (ZMod 2) 2 2 (16 - 1) (1 + 1)
    rw [show (2 : ℕ).choose (1 + 1) * 2 ^ 2 = 4 by decide] at hd
    omega
  obtain ⟨F6, hdvd, hDist, hIrr, hD6⟩ := masks6_setup
  let emb : Fin (dimN (ZMod 2) 2 (16 - 1) (1 + 1) 2 + 1 + 1) → Fin 6 := Fin.castLE hle
  refine ⟨2, 2, 1, 16, ⟨by decide⟩, inferInstance, ω, F6 ∘ emb, by decide, by decide, by decide,
    ?_, ?_, hDist.comp_of_injective (Fin.castLE_injective hle), fun i ↦ hIrr _, fun i ↦ ?_, ?_⟩
  · rw [hω_eq]; exact polyForm1_ne_zero 0 (pow_ne_zero 2 (X_ne_zero (R := ZMod 2) (1 : Fin 2)))
  · rw [hω_eq]; refine polyForm1_mem_polyFormsOfDegree fun i ↦ ?_; fin_cases i
    · simp [MvPolynomial.totalDegree_X_pow]
    · exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le
        (by rw [MvPolynomial.totalDegree_X_pow]) (by rw [MvPolynomial.totalDegree_X]; decide))
  · obtain ⟨_, hDF, hD⟩ := hD6 (emb i)
    obtain ⟨q, hq⟩ := hdvd (emb i)
    let R := MvPolynomial (Fin 2) (ZMod 2)
    let ω0 : ↥(⋀[R]^2 Ω[R⁄ZMod 2]) :=
      ⟨ExteriorAlgebra.ι R (polyKaehlerBasis (ZMod 2) 2 1) *
        ExteriorAlgebra.ι R (polyKaehlerBasis (ZMod 2) 2 0),
        SetLike.mul_mem_graded (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _)
          (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _)⟩
    refine (isInvariantPoly_iff (ZMod 2) 2).mpr
      ⟨hD, (q * MvPolynomial.pderiv 0 (F6 (emb i))) • ω0, ?_⟩
    dsimp only [Function.comp_apply]
    rw [hω_eq, coe_polyForm1, hDF, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_zero, map_smul, add_mul, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
      mul_smul_comm, ExteriorAlgebra.ι_sq_zero, smul_zero, smul_zero, zero_add,
      Submodule.coe_smul, smul_smul, smul_smul, hq]
    dsimp only [ω0]
    congr 1; ring
  · rintro ⟨f, hf⟩
    obtain ⟨hdf, hw⟩ := (isRationalFirstIntegral_iff (ZMod 2) 2).mp hf
    apply P2_no_first_integral
    refine ⟨f, (isVectorFieldRationalFirstIntegral_iff (ZMod 2) 2).mpr ⟨hdf, ?_⟩⟩
    let S := FractionRing (MvPolynomial (Fin 2) (ZMod 2))
    let b2 := ratKaehlerBasis (ZMod 2) 2
    let bs := b2.ExteriorAlgebra
    let c0 : S := b2.repr (KaehlerDifferential.D (ZMod 2) S f) 0
    let c1 : S := b2.repr (KaehlerDifferential.D (ZMod 2) S f) 1
    have hDf : KaehlerDifferential.D (ZMod 2) S f = c0 • b2 0 + c1 • b2 1 := by
      have hrep := (b2.sum_repr (KaehlerDifferential.D (ZMod 2) S f)).symm
      rw [Fin.sum_univ_two] at hrep; exact hrep
    have hωS : (toRatForm (ZMod 2) 2 1 ω : ExteriorAlgebra S Ω[S⁄ZMod 2]) =
        algebraMap _ S (P 1) • ExteriorAlgebra.ι S (b2 0) +
        algebraMap _ S (P 0) • ExteriorAlgebra.ι S (b2 1) := by
      rw [hω_eq, toRatForm_polyForm1, Fin.sum_univ_two]; rfl
    rw [hωS, hDf, map_add, map_smul, map_smul, ext2_mul_one_one (two_eq_zero_rat 2) b2] at hw
    have hrel := (smul_eq_zero.mp hw).resolve_right (bs.ne_zero {0, 1})
    rw [ratVectorFieldDeriv_eq_constr_D, hDf, map_add, map_smul, map_smul,
      Module.Basis.constr_basis, Module.Basis.constr_basis, smul_eq_mul, smul_eq_mul, add_comm,
      mul_comm c1, mul_comm c0]
    exact hrel

/-- Formal refutation of Corollary 5.4 (`main.tex:693-699`) over `ZMod 2` (`n = 2`, `d = 16`). -/
theorem corollary_field_disproof :
    ∃ (p n d : ℕ) (_ : Fact p.Prime) (_ : CharP (ZMod 2) p)
      (P : Fin n → MvPolynomial (Fin n) (ZMod 2))
      (F : Fin (dimN (ZMod 2) n (d - 1) n p + n) → MvPolynomial (Fin n) (ZMod 2)),
      1 ≤ n ∧ 1 ≤ d ∧ P ≠ 0 ∧ (∀ j, (P j).totalDegree ≤ d) ∧
        Pairwise (fun i j ↦ DistinctIrreds (ZMod 2) n (F i) (F j)) ∧
        (∀ i, Irreducible (F i)) ∧
        (∀ i, IsVectorFieldInvariantPoly (ZMod 2) n P (F i)) ∧
        ¬ ∃ f : FractionRing (MvPolynomial (Fin n) (ZMod 2)),
          IsVectorFieldRationalFirstIntegral (ZMod 2) n P f := by
  let P : Fin 2 → MvPolynomial (Fin 2) (ZMod 2) := ![X 0 ^ 16 + X 0, X 1 ^ 2]
  have hle : dimN (ZMod 2) 2 (16 - 1) 2 2 + 2 ≤ 6 := by
    have hd := dimN_le_min (ZMod 2) 2 2 (16 - 1) 2
    rw [show (2 : ℕ).choose 2 * 2 ^ 2 = 4 by decide] at hd
    omega
  obtain ⟨F6, hdvd, hDist, hIrr, hD6⟩ := masks6_setup
  let emb : Fin (dimN (ZMod 2) 2 (16 - 1) 2 2 + 2) → Fin 6 := Fin.castLE hle
  refine ⟨2, 2, 16, ⟨by decide⟩, inferInstance, P, F6 ∘ emb, by decide, by decide, ?_, ?_,
    hDist.comp_of_injective (Fin.castLE_injective hle), fun i ↦ hIrr _, fun i ↦ ?_,
    P2_no_first_integral⟩
  · intro h0
    exact pow_ne_zero 2 (X_ne_zero (R := ZMod 2) (1 : Fin 2)) (by simpa [P] using congrFun h0 1)
  · intro j; fin_cases j
    · exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le
        (by rw [MvPolynomial.totalDegree_X_pow]) (by rw [MvPolynomial.totalDegree_X]; decide))
    · simp [P, MvPolynomial.totalDegree_X_pow]
  · obtain ⟨hp1, _, hD⟩ := hD6 (emb i)
    refine (isVectorFieldInvariantPoly_iff (ZMod 2) 2).mpr ⟨hD, ?_⟩
    dsimp only [Function.comp_apply]
    rw [polyVectorFieldDeriv_apply, Fin.sum_univ_two, hp1, mul_zero, add_zero]
    exact dvd_mul_of_dvd_left (hdvd (emb i)) _

private lemma form3_25_setup :
    ∃ (d25 : ℕ) (B25 : MvPolynomial (Fin 3) (ZMod 2))
      (F25 : Fin 25 → MvPolynomial (Fin 3) (ZMod 2)),
      B25 ≠ 0 ∧ MvPolynomial.pderiv 1 B25 = 0 ∧ MvPolynomial.pderiv 2 B25 = 0 ∧
        1 ≤ d25 ∧ form3 B25 ≠ 0 ∧ form3 B25 ∈ polyFormsOfDegree (ZMod 2) 3 1 d25 ∧
        dimN (ZMod 2) 3 (d25 - 1) (1 + 1) 2 ≤ 24 ∧
        Pairwise (fun i j ↦ DistinctIrreds (ZMod 2) 3 (F25 i) (F25 j)) ∧
        (∀ i, Irreducible (F25 i)) ∧
        (∀ i, IsInvariantPoly (ZMod 2) 3 (form3 B25) (F25 i)) := by
  obtain ⟨P25, hP_inj, hP_irr, hP_deriv⟩ := exists_twentyfive_irred_zmod2
  let F25 : Fin 25 → MvPolynomial (Fin 3) (ZMod 2) := fun i ↦ (P25 i).toMvPolynomial 0
  let B25 : MvPolynomial (Fin 3) (ZMod 2) := ∏ i : Fin 25, F25 i
  let d25 : ℕ := max 1 B25.totalDegree + 1
  let Pprod : (ZMod 2)[X] := ∏ i : Fin 25, P25 i
  have hB_eq : B25 = Pprod.toMvPolynomial 0 := by simp [B25, F25, Pprod]
  have hF0 : ∀ i, F25 i ≠ 0 := fun i ↦
    (irreducible_toMvPolynomial (K := ZMod 2) (n := 3) 0 (hP_irr i)).ne_zero
  have hB0 : B25 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hF0 i
  have hBp1 : MvPolynomial.pderiv 1 B25 = 0 := by
    rw [hB_eq]; exact pderiv_toMvPolynomial_ne (by decide : (1 : Fin 3) ≠ 0) Pprod
  have hBp2 : MvPolynomial.pderiv 2 B25 = 0 := by
    rw [hB_eq]; exact pderiv_toMvPolynomial_ne (by decide : (2 : Fin 3) ≠ 0) Pprod
  have hdim : dimN (ZMod 2) 3 (d25 - 1) (1 + 1) 2 ≤ 24 := by
    have hd := dimN_le_min (ZMod 2) 3 2 (d25 - 1) (1 + 1)
    rw [show (3 : ℕ).choose (1 + 1) * 2 ^ 3 = 24 by decide] at hd
    omega
  refine ⟨d25, B25, F25, hB0, hBp1, hBp2, by dsimp [d25]; omega, form3_ne_zero B25,
    form3_mem_polyFormsOfDegree B25, hdim,
    fun i j hij ↦ distinctIrreds_zmod2_iff.mpr fun heq ↦
      hij (hP_inj (toMvPolynomial_injective 0 heq)),
    fun i ↦ irreducible_toMvPolynomial 0 (hP_irr i), fun i ↦ ?_⟩
  rw [form3_def]
  refine polyForm1_isInvariantPoly_x0 ![X 2, B25, B25 * X 1] (hP_deriv i) fun j hj ↦ ?_
  fin_cases j
  · exact absurd rfl hj
  · exact Finset.dvd_prod_of_mem F25 (Finset.mem_univ i)
  · exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem F25 (Finset.mem_univ i)) _

/-- Formal refutation of Corollary 4.3 (`main.tex:515-528`) over `ZMod 2` (`n = 3`, `r = 1`). -/
theorem corollary_log_disproof :
    ∃ (p n r d : ℕ) (_ : Fact p.Prime) (_ : CharP (ZMod 2) p)
      (ω : ↥(⋀[MvPolynomial (Fin n) (ZMod 2)]^r Ω[MvPolynomial (Fin n) (ZMod 2)⁄ZMod 2]))
      (F : Fin (dimN (ZMod 2) n (d - 1) (r + 1) p + 1) →
        MvPolynomial (Fin n) (ZMod 2)),
      1 ≤ r ∧ r < n ∧ 1 ≤ d ∧ ω ≠ 0 ∧
        ω ∈ polyFormsOfDegree (ZMod 2) n r d ∧
        Pairwise (fun i j ↦ DistinctIrreds (ZMod 2) n (F i) (F j)) ∧
        (∀ i, Irreducible (F i)) ∧
        (∀ i, IsInvariantPoly (ZMod 2) n ω (F i)) ∧
        ¬ ∃ η : Ω[FractionRing (MvPolynomial (Fin n) (ZMod 2))⁄ZMod 2],
          IsLogarithmicOneForm (ZMod 2) n p η ∧ η ≠ 0 ∧
            (toRatForm (ZMod 2) n r ω :
              ExteriorAlgebra (FractionRing (MvPolynomial (Fin n) (ZMod 2)))
                Ω[FractionRing (MvPolynomial (Fin n) (ZMod 2))⁄ZMod 2]) *
              ExteriorAlgebra.ι _ η = 0 := by
  obtain ⟨d25, B25, F25, hB0, hBp1, hBp2, hd1, hω0, hωm, hdim, hDist, hIrr, hInv⟩ :=
    form3_25_setup
  have hle : dimN (ZMod 2) 3 (d25 - 1) (1 + 1) 2 + 1 ≤ 25 := by omega
  refine ⟨2, 3, 1, d25, ⟨by decide⟩, inferInstance, form3 B25, F25 ∘ Fin.castLE hle,
    by decide, by decide, hd1, hω0, hωm, hDist.comp_of_injective (Fin.castLE_injective hle),
    fun i ↦ hIrr _, fun i ↦ hInv _, ?_⟩
  rintro ⟨η, hη, hne0, hw⟩
  exact hne0
    (form3_closed_wedge_eq_zero B25 hB0 hBp1 hBp2 (deRhamDiff_ι_of_isLogarithmicOneForm hη) hw)

/-- Formal refutation of both sentences of Theorem 6.4 (`main.tex:844-862`) over `ZMod 2`
(`n = 3`, `r = 1`). -/
theorem theorem_main4_disproof :
    ∃ (p n r d : ℕ) (_ : Fact p.Prime) (_ : CharP (ZMod 2) p)
      (ω : ↥(⋀[MvPolynomial (Fin n) (ZMod 2)]^r Ω[MvPolynomial (Fin n) (ZMod 2)⁄ZMod 2]))
      (F : Fin (dimN (ZMod 2) n (d - 1) (r + 1) p) → MvPolynomial (Fin n) (ZMod 2)),
      1 ≤ r ∧ r < n ∧ 1 ≤ d ∧ ω ≠ 0 ∧
        ω ∈ polyFormsOfDegree (ZMod 2) n r d ∧
        Pairwise (fun i j ↦ DistinctIrreds (ZMod 2) n (F i) (F j)) ∧
        (∀ i, Irreducible (F i)) ∧
        (∀ i, IsInvariantPoly (ZMod 2) n ω (F i)) ∧
        (¬ ∃ η : Ω[FractionRing (MvPolynomial (Fin n) (ZMod 2))⁄ZMod 2],
          IsLogarithmicOneForm (ZMod 2) n p η ∧ η ≠ 0 ∧
            ((toRatForm (ZMod 2) n r ω :
                ExteriorAlgebra (FractionRing (MvPolynomial (Fin n) (ZMod 2)))
                  Ω[FractionRing (MvPolynomial (Fin n) (ZMod 2))⁄ZMod 2]) *
                ExteriorAlgebra.ι _ η = 0 ∨
              (toRatForm (ZMod 2) n r ω : ExteriorAlgebra _ _) * ExteriorAlgebra.ι _ η =
                KaehlerDifferential.deRhamDiff (ZMod 2)
                  (FractionRing (MvPolynomial (Fin n) (ZMod 2)))
                  (toRatForm (ZMod 2) n r ω : ExteriorAlgebra _ _))) ∧
        (¬ ∃ f : FractionRing (MvPolynomial (Fin n) (ZMod 2)),
          IsRationalFirstIntegral (ZMod 2) n (toRatForm (ZMod 2) n r ω) f) ∧
        (¬ ∃ f : FractionRing (MvPolynomial (Fin n) (ZMod 2)),
          IsIntegratingFactor (ZMod 2) n (toRatForm (ZMod 2) n r ω) f) := by
  obtain ⟨d25, B25, F25, hB0, hBp1, hBp2, hd1, hω0, hωm, hdim, hDist, hIrr, hInv⟩ :=
    form3_25_setup
  have hle : dimN (ZMod 2) 3 (d25 - 1) (1 + 1) 2 ≤ 25 := by omega
  refine ⟨2, 3, 1, d25, ⟨by decide⟩, inferInstance, form3 B25, F25 ∘ Fin.castLE hle,
    by decide, by decide, hd1, hω0, hωm, hDist.comp_of_injective (Fin.castLE_injective hle),
    fun i ↦ hIrr _, fun i ↦ hInv _, ?_, ?_, form3_no_integratingFactor B25 hB0 hBp1 hBp2⟩
  · rintro ⟨η, hη, hne0, hw | hd⟩
    · exact hne0 (form3_closed_wedge_eq_zero B25 hB0 hBp1 hBp2
        (deRhamDiff_ι_of_isLogarithmicOneForm hη) hw)
    · exact form3_no_deRham_eq B25 hB0 hBp1 hBp2 ⟨η, hd⟩
  · rintro ⟨f, hf⟩
    obtain ⟨hdf0, hw⟩ := (isRationalFirstIntegral_iff (ZMod 2) 3).mp hf
    exact hdf0
      (form3_closed_wedge_eq_zero B25 hB0 hBp1 hBp2 (KaehlerDifferential.deRhamDiff_ι_D _) hw)

/-- Formal refutation of Theorem 6.6 / Theorem B (`main.tex:181-183, 903-940`) over `ZMod 2`
(`n = 3`, `r = 1`). -/
theorem theorem_main2_disproof :
    ∃ (p n r d : ℕ) (_ : Fact p.Prime) (_ : CharP (ZMod 2) p)
      (ω : ↥(⋀[MvPolynomial (Fin n) (ZMod 2)]^r Ω[MvPolynomial (Fin n) (ZMod 2)⁄ZMod 2]))
      (F : Fin (dimN (ZMod 2) n (d - 1) (r + 1) p + r) →
        MvPolynomial (Fin n) (ZMod 2)),
      1 ≤ r ∧ r < n ∧ 1 ≤ d ∧ ω ≠ 0 ∧
        ω ∈ polyFormsOfDegree (ZMod 2) n r d ∧
        Pairwise (fun i j ↦ DistinctIrreds (ZMod 2) n (F i) (F j)) ∧
        (∀ i, Irreducible (F i)) ∧
        (∀ i, IsInvariantPoly (ZMod 2) n ω (F i)) ∧
        ¬ ((∃ f : FractionRing (MvPolynomial (Fin n) (ZMod 2)),
            IsRationalFirstIntegral (ZMod 2) n (toRatForm (ZMod 2) n r ω) f) ∨
          (∃ f : FractionRing (MvPolynomial (Fin n) (ZMod 2)),
            IsIntegratingFactor (ZMod 2) n (toRatForm (ZMod 2) n r ω) f)) := by
  obtain ⟨d25, B25, F25, hB0, hBp1, hBp2, hd1, hω0, hωm, hdim, hDist, hIrr, hInv⟩ :=
    form3_25_setup
  have hle : dimN (ZMod 2) 3 (d25 - 1) (1 + 1) 2 + 1 ≤ 25 := by omega
  refine ⟨2, 3, 1, d25, ⟨by decide⟩, inferInstance, form3 B25, F25 ∘ Fin.castLE hle,
    by decide, by decide, hd1, hω0, hωm, hDist.comp_of_injective (Fin.castLE_injective hle),
    fun i ↦ hIrr _, fun i ↦ hInv _, ?_⟩
  rintro (⟨f, hf⟩ | hf)
  · obtain ⟨hdf0, hw⟩ := (isRationalFirstIntegral_iff (ZMod 2) 3).mp hf
    exact hdf0
      (form3_closed_wedge_eq_zero B25 hB0 hBp1 hBp2 (KaehlerDifferential.deRhamDiff_ι_D _) hw)
  · exact form3_no_integratingFactor B25 hB0 hBp1 hBp2 hf

end Papers.arxiv_2102_00520
