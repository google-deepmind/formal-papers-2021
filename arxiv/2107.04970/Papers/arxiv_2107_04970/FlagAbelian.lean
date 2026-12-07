module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. L. Agore, G. Militaru, "Unified products
   for Jordan algebras. Applications", arXiv:2107.04970v4, https://arxiv.org/abs/2107.04970, DOI:
   https://doi.org/10.1016/j.jpaa.2022.107268. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2107_04970.FlagClassification

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Flag Data and Classification of Codimension-One Extensions of Abelian Jordan Algebras

Formalization of the abelian specialization from Section 2 (``, Example
`A = k^n`, `a * b = 0`) of A. L. Agore and G. Militaru, *Unified products for Jordan algebras.
Applications* (`arXiv:2107.04970v4`), proved under standard Lean axioms, together with formal
disproofs and sharp repairs of the source discrepancies:

1. **Abelian flag data and classification**: characterization `isFlagDatum_iff_of_mul_eq_zero` on
   canonical abelian algebras `CommJordan.Abelian V` (and any `A` with `∀ a b, a * b = 0`),
   repaired classifying quotient `FlagAbelianDatum` / `FlagAbelianClass`, and bijection
   `flagClassEquivFlagAbelianClass`.
2. **Matrix specialization on `CommJordan.Abelian (Fin n → k)`**: isomorphism
   `abelianFinEndAlgEquiv`, `FlagAbelianMatrixDatum`, classifying bijection
   `flagClassAbelianFinEquiv`, and the `(n + 1)`-dimensional extension classification
   `exists_codim_one_abelianFin_iff_exists_flagAlgebra`.
3. **Errata disproofs and non-associative witness**: counterexamples `paperF2_counterexample` and
   `paperF1_counterexample` on `CommJordan.Abelian (Fin 1 → ℚ)`, the universal vanishing theorem
   `not_isFlagDatum_of_lam_ne_zero`, and a strictly non-associative `3`-dimensional witness
   `abelianMatrixWitness`.

## Main declarations

- `preFlagDatum_lam_eq_zero_of_isFlagDatum`, `isFlagDatum_iff_of_mul_eq_zero`,
  `FlagAbelianDatum`, `FlagAbelianDatum.Equiv`, `FlagAbelianClass`,
  `FlagAbelianDatum.flagDatumEquiv`, `flagClassEquivFlagAbelianClass`
- `abelianFinEndAlgEquiv`, `FlagAbelianMatrixDatum`, `FlagAbelianMatrixDatum.Equiv`,
  `FlagAbelianMatrixClass`, `flagClassAbelianFinEquiv`,
  `exists_codim_one_abelianFin_iff_exists_flagAlgebra`,
  `exists_finrank_succ_abelianFin_flagAlgebra`
- `not_isFlagDatum_of_lam_ne_zero`, `paperF2_counterexample`, `paperF1_counterexample`,
  `abelianMatrixWitness`, `abelianMatrixWitness_not_associative`

## Source correspondence

- `main.tex` (Section 2, ``, Example
  `A := k^n` after ``):
  - `FlagAbelianDatum`, `FlagAbelianMatrixDatum`, `flagClassAbelianFinEquiv`,
    `exists_codim_one_abelianFin_iff_exists_flagAlgebra`

## Formalization Notes

- In Section 2 (``, Example `A := k^n` after ``,
  `arXiv:2107.04970v4`), the paper claims `𝒥_{k^n}(k, k^n) ≅ (ℱ_1(k^n)/≡_1) ⊔ (ℱ_1(k^n)/≡_2)`,
  omitting condition `(E8)` (the missing relations) and defining `ℱ_1(k^n)` without
  `2 D^3 - 3 α_0 D^2 + α_0^2 D = 0` and `ℱ_2(k^n)` with `λ ≠ 0` (also miswriting `ℱ_1` for `ℱ_2`
  in the second summand). Over any reduced ring with `2` invertible (in particular any field of
  characteristic `≠ 2`), `(E8)` forces `λ = 0` (`preFlagDatum_lam_eq_zero_of_isFlagDatum`,
  `not_isFlagDatum_of_lam_ne_zero`, `paperF2_counterexample`) and forces the cubic identity
  `2 D^3 - 3 α_0 D^2 + α_0^2 D = 0` (`isFlagDatum_iff_of_mul_eq_zero`, `paperF1_counterexample`),
  so the second summand is empty and the sharp classification is
  `FlagClass k (Abelian (Fin n → k)) ≃ FlagAbelianMatrixClass k n` (`flagClassAbelianFinEquiv`).
-/

@[expose] public section


open scoped NonUnitalAlgEquiv
namespace Papers.arxiv_2107_04970

open CommJordan Matrix

/-! ### 1. Characterization of flag data for abelian Jordan algebras -/

section AbelianFlagData

private lemma unifiedProd_mul_of_mul_eq_zero {k A : Type*} [CommRing k]
    [NonUnitalNonAssocCommRing A] [Module k A] (hmul : ∀ a b : A, a * b = 0)
    (P : PreFlagDatum k A) (a b : A) (c d : k) :
    (⟨a, c⟩ : UnifiedProd P.toExtendingDatum) * ⟨b, d⟩ =
      ⟨c • P.D b + d • P.D a + (c * d) • P.a0,
        c * P.lam b + d * P.lam a + c * d * P.alpha0⟩ := by
  rw [P.unifiedProd_mul_mk, hmul a b, zero_add]

private lemma unifiedProd_jordan_snd_of_mul_eq_zero {k A : Type*} [CommRing k]
    [NonUnitalNonAssocCommRing A] [Module k A] (hmul : ∀ a b : A, a * b = 0)
    (P : PreFlagDatum k A) (a : A) (c : k) :
    let u : UnifiedProd P.toExtendingDatum := ⟨a, c⟩
    let v : UnifiedProd P.toExtendingDatum := ⟨a, 0⟩
    let ℓ := P.lam a
    (u * u * v * u).snd - (u * u * (v * u)).snd =
      2 * c * ℓ ^ 3 + c ^ 2 * (P.alpha0 * ℓ ^ 2 - 2 * ℓ * P.lam (P.D a)) -
        c ^ 3 * (ℓ * P.lam P.a0) := by
  intro u v ℓ
  let s := 2 * c * ℓ + c * c * P.alpha0
  have hu2 : u * u = ⟨(2 * c) • P.D a + (c * c) • P.a0, s⟩ := by
    rw [unifiedProd_mul_of_mul_eq_zero hmul]
    refine UnifiedProd.ext ?_ ?_
    · rw [two_mul, add_smul]
    · change c * ℓ + c * ℓ + c * c * P.alpha0 = s; simp only [s]; ring
  have hu2v : u * u * v = ⟨s • P.D a, s * ℓ⟩ := by
    rw [hu2, unifiedProd_mul_of_mul_eq_zero hmul]
    refine UnifiedProd.ext ?_ ?_
    · simp only [zero_smul, add_zero, mul_zero]
    · change s * ℓ + 0 * _ + _ = s * ℓ; ring
  have hvu : v * u = ⟨c • P.D a, c * ℓ⟩ := by
    rw [unifiedProd_mul_of_mul_eq_zero hmul]
    refine UnifiedProd.ext ?_ ?_
    · simp only [zero_smul, zero_add, add_zero, zero_mul]
    · change 0 * ℓ + c * ℓ + 0 * c * P.alpha0 = c * ℓ; ring
  have hlhs : (u * u * v * u).snd =
      s * ℓ ^ 2 + c * s * P.lam (P.D a) + c * s * ℓ * P.alpha0 := by
    rw [hu2v, unifiedProd_mul_of_mul_eq_zero hmul]
    simp only [map_smul, smul_eq_mul]; ring
  have hrhs : (u * u * (v * u)).snd =
      c * s * P.lam (P.D a) + 2 * c ^ 2 * ℓ * P.lam (P.D a) + c ^ 3 * ℓ * P.lam P.a0 +
        c * s * ℓ * P.alpha0 := by
    rw [hu2, hvu, unifiedProd_mul_of_mul_eq_zero hmul]
    simp only [map_add, map_smul, smul_eq_mul]; ring
  rw [hlhs, hrhs]; simp only [s]; ring

/-- Over any reduced commutative ring `k` with `Invertible (2 : k)`, every flag datum
`P : PreFlagDatum k A` on an algebra with zero multiplication satisfies `P.lam = 0`. -/
theorem preFlagDatum_lam_eq_zero_of_isFlagDatum {k A : Type*} [CommRing k] [IsReduced k]
    [Invertible (2 : k)] [NonUnitalNonAssocCommRing A] [Module k A]
    [SMulCommClass k A A] [IsScalarTower k A A]
    (hmul : ∀ a b : A, a * b = 0) {P : PreFlagDatum k A} (hP : IsFlagDatum P) :
    P.lam = 0 := by
  have : IsCommJordan A := isCommJordan_of_jordan_eq fun a b ↦ by simp [hmul]
  have hE := (isJordanExtendingStruct_iff_E1_to_E8 P.toExtendingDatum).mp hP
  have h5 := ((preFlagDatum_satisfiesE1_to_E7_iff P).mp
    ⟨hE.1, hE.2.1, hE.2.2.1, hE.2.2.2.1, hE.2.2.2.2.1, hE.2.2.2.2.2.1, hE.2.2.2.2.2.2.1⟩).2.2.2.1
  ext a
  have hlam0 : P.lam a * P.lam P.a0 = 0 := by
    rw [mul_comm, ← h5 a, hmul, map_zero]
  have heq : ∀ c : k, (2 * c * (P.lam a) ^ 3 +
      c ^ 2 * (P.alpha0 * (P.lam a) ^ 2 - 2 * P.lam a * P.lam (P.D a)) -
      c ^ 3 * (P.lam a * P.lam P.a0)) = 0 := fun c ↦ by
    rw [← unifiedProd_jordan_snd_of_mul_eq_zero hmul P a c,
      congrArg UnifiedProd.snd (hP.2 ⟨a, c⟩ ⟨a, 0⟩), sub_self]
  have h1 := heq 1
  have hm1 := heq (-1)
  rw [hlam0] at h1 hm1
  have h4 : (4 : k) * (P.lam a) ^ 3 = 0 := by linear_combination (h1 - hm1)
  have hpow3 : (P.lam a) ^ 3 = 0 := by
    have := congrArg (⅟(2 : k) * ⅟(2 : k) * ·) h4
    simpa [show (4 : k) = 2 * 2 by ring, mul_assoc] using this
  exact IsReduced.eq_zero (P.lam a) ⟨3, hpow3⟩

private lemma abelian_jordan_diff {k A : Type*} [CommRing k] [NonUnitalNonAssocCommRing A]
    [Module k A] (hmul : ∀ a b : A, a * b = 0) (P : PreFlagDatum k A) (hlam : P.lam = 0)
    (a b : A) (c d : k) :
    let u : UnifiedProd P.toExtendingDatum := ⟨a, c⟩
    let v : UnifiedProd P.toExtendingDatum := ⟨b, d⟩
    (u * u * v * u).fst - (u * u * (v * u)).fst =
      (c ^ 3 * d) • (P.D (P.D P.a0) - P.alpha0 • P.D P.a0) +
        (c ^ 2 * d) • ((2 : k) • P.D (P.D (P.D a)) - (3 * P.alpha0) • P.D (P.D a) +
          (P.alpha0 ^ 2) • P.D a) ∧
      (u * u * v * u).snd = (u * u * (v * u)).snd := by
  intro u v
  have hlam_app : ∀ x : A, P.lam x = 0 := fun x ↦ by rw [hlam]; rfl
  have hm : ∀ (x y : A) (s t : k),
      (⟨x, s⟩ : UnifiedProd P.toExtendingDatum) * ⟨y, t⟩ =
        ⟨s • P.D y + t • P.D x + (s * t) • P.a0, s * t * P.alpha0⟩ := fun x y s t ↦ by
    rw [unifiedProd_mul_of_mul_eq_zero hmul, hlam_app, hlam_app]
    simp only [mul_zero, add_zero, zero_add]
  have hu2 : u * u = ⟨(2 * c) • P.D a + (c ^ 2) • P.a0, c ^ 2 * P.alpha0⟩ := by
    rw [hm]; refine UnifiedProd.ext ?_ (by ring)
    rw [two_mul, add_smul, sq]
  have hvu : v * u = ⟨d • P.D a + c • P.D b + (d * c) • P.a0, d * c * P.alpha0⟩ := hm b a d c
  have hu2v : u * u * v =
      ⟨(c ^ 2 * P.alpha0) • P.D b + (2 * c * d) • P.D (P.D a) + (c ^ 2 * d) • P.D P.a0 +
        (c ^ 2 * d * P.alpha0) • P.a0, c ^ 2 * P.alpha0 * d * P.alpha0⟩ := by
    rw [hu2, hm]; refine UnifiedProd.ext ?_ (by ring)
    simp only [map_add, map_smul, smul_add, smul_smul]
    rw [congrArg (· • P.D (P.D a)) (by ring : d * (2 * c) = 2 * c * d),
      congrArg (· • P.D P.a0) (mul_comm d (c ^ 2)),
      congrArg (· • P.a0) (mul_right_comm (c ^ 2) P.alpha0 d)]
    abel
  have hlhs : (u * u * v * u).fst =
      (c ^ 2 * d * P.alpha0 ^ 2) • P.D a + (c ^ 3 * P.alpha0) • P.D (P.D b) +
        (2 * c ^ 2 * d) • P.D (P.D (P.D a)) + (c ^ 3 * d) • P.D (P.D P.a0) +
        (c ^ 3 * d * P.alpha0) • P.D P.a0 + (c ^ 3 * d * P.alpha0 ^ 2) • P.a0 := by
    rw [hu2v, hm]
    simp only [map_add, map_smul, smul_add, smul_smul]
    rw [congrArg (· • P.D a) (by ring : c ^ 2 * P.alpha0 * d * P.alpha0 = c ^ 2 * d * P.alpha0 ^ 2),
      congrArg (· • P.D (P.D b)) (by ring : c * (c ^ 2 * P.alpha0) = c ^ 3 * P.alpha0),
      congrArg (· • P.D (P.D (P.D a))) (by ring : c * (2 * c * d) = 2 * c ^ 2 * d),
      congrArg (· • P.D (P.D P.a0)) (by ring : c * (c ^ 2 * d) = c ^ 3 * d),
      congrArg (· • P.D P.a0) (by ring : c * (c ^ 2 * d * P.alpha0) = c ^ 3 * d * P.alpha0),
      congrArg (· • P.a0)
        (by ring : c ^ 2 * P.alpha0 * d * P.alpha0 * c = c ^ 3 * d * P.alpha0 ^ 2)]
    abel
  have hrhs : (u * u * (v * u)).fst =
      (3 * c ^ 2 * d * P.alpha0) • P.D (P.D a) + (c ^ 3 * P.alpha0) • P.D (P.D b) +
        (2 * c ^ 3 * d * P.alpha0) • P.D P.a0 + (c ^ 3 * d * P.alpha0 ^ 2) • P.a0 := by
    rw [hu2, hvu, hm]
    simp only [map_add, map_smul, smul_add, smul_smul]
    have e3 : (c ^ 2 * P.alpha0 * d) • P.D (P.D a) + (d * c * P.alpha0 * (2 * c)) • P.D (P.D a) =
        (3 * c ^ 2 * d * P.alpha0) • P.D (P.D a) := by
      rw [← add_smul]; congr 1; ring
    have e2 : (c ^ 2 * P.alpha0 * (d * c)) • P.D P.a0 + (d * c * P.alpha0 * c ^ 2) • P.D P.a0 =
        (2 * c ^ 3 * d * P.alpha0) • P.D P.a0 := by
      rw [← add_smul]; congr 1; ring
    calc _ = (c ^ 2 * P.alpha0 * d) • P.D (P.D a) + (d * c * P.alpha0 * (2 * c)) • P.D (P.D a) +
          (c ^ 2 * P.alpha0 * c) • P.D (P.D b) +
          ((c ^ 2 * P.alpha0 * (d * c)) • P.D P.a0 + (d * c * P.alpha0 * c ^ 2) • P.D P.a0) +
          (c ^ 2 * P.alpha0 * (d * c * P.alpha0)) • P.a0 := by abel
      _ = _ := by
        rw [e3, e2, congrArg (· • P.D (P.D b)) (by ring : c ^ 2 * P.alpha0 * c = c ^ 3 * P.alpha0),
          congrArg (· • P.a0)
            (by ring : c ^ 2 * P.alpha0 * (d * c * P.alpha0) = c ^ 3 * d * P.alpha0 ^ 2)]
  refine ⟨?_, ?_⟩
  · rw [hlhs, hrhs]
    simp only [smul_add, smul_sub, smul_smul]
    rw [congrArg (· • P.D (P.D (P.D a))) (by ring : c ^ 2 * d * (2 : k) = 2 * c ^ 2 * d),
      congrArg (· • P.D (P.D a)) (by ring : c ^ 2 * d * (3 * P.alpha0) = 3 * c ^ 2 * d * P.alpha0),
      show (2 * c ^ 3 * d * P.alpha0) • P.D P.a0 =
        (c ^ 3 * d * P.alpha0) • P.D P.a0 + (c ^ 3 * d * P.alpha0) • P.D P.a0 by
        rw [← add_smul]; congr 1; ring]
    abel
  · rw [hu2v, hu2, hvu, hm, hm]; dsimp; ring

/-- Sufficient condition for a pre-flag datum on an abelian algebra (`a * b = 0`) over any
commutative ring `k` to be a flag datum: `λ = 0`, `D^2(a_0) = α_0 D(a_0)`, and
`2 D^3 - 3 α_0 D^2 + α_0^2 D = 0`. -/
theorem isFlagDatum_of_mul_eq_zero {k A : Type*} [CommRing k]
    [NonUnitalNonAssocCommRing A] [Module k A]
    (hmul : ∀ a b : A, a * b = 0) {P : PreFlagDatum k A} (hlam : P.lam = 0)
    (ha0 : P.D (P.D P.a0) = P.alpha0 • P.D P.a0)
    (hcubic : (2 : k) • P.D ^ 3 - (3 * P.alpha0) • P.D ^ 2 + (P.alpha0 ^ 2) • P.D = 0) :
    IsFlagDatum P := by
  refine ⟨fun u v ↦ UnifiedProd.ext ?_ ?_,
    fun u v ↦ UnifiedProd.ext ?_ (abelian_jordan_diff hmul P hlam _ _ _ _).2⟩
  · simp only [UnifiedProd.mul_fst, PreFlagDatum.toExtendingDatum_leftAct,
      PreFlagDatum.toExtendingDatum_cocycle, hmul u.fst v.fst, hmul v.fst u.fst, zero_add,
      mul_comm u.snd v.snd]
    abel
  · simp only [UnifiedProd.mul_snd, PreFlagDatum.toExtendingDatum_rightAct,
      PreFlagDatum.toExtendingDatum_mulV, hlam, LinearMap.zero_apply, mul_zero, zero_add]
    ring
  · apply sub_eq_zero.mp
    rw [(abelian_jordan_diff hmul P hlam u.fst v.fst u.snd v.snd).1, sub_eq_zero.mpr ha0,
      smul_zero, zero_add]
    have hpt := LinearMap.congr_fun hcubic u.fst
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.zero_apply,
      LinearMap.smul_apply] at hpt
    have h3 : (P.D ^ 3) u.fst = P.D (P.D (P.D u.fst)) := by
      simp [pow_succ, pow_zero, mul_apply_eq_comp]
    have h2 : (P.D ^ 2) u.fst = P.D (P.D u.fst) := by
      simp [pow_succ, pow_zero, mul_apply_eq_comp]
    rw [h3, h2] at hpt
    rw [hpt, smul_zero]

/-- Exact characterization of flag data on an abelian algebra `A` (`∀ a b : A, a * b = 0`) over
a reduced commutative ring `k` with `Invertible (2 : k)`: `λ = 0`, `D^2(a_0) = α_0 D(a_0)`, and
`2 D^3 - 3 α_0 D^2 + α_0^2 D = 0`. -/
theorem isFlagDatum_iff_of_mul_eq_zero {k A : Type*} [CommRing k] [IsReduced k]
    [Invertible (2 : k)] [NonUnitalNonAssocCommRing A] [Module k A]
    [SMulCommClass k A A] [IsScalarTower k A A]
    (hmul : ∀ a b : A, a * b = 0) (P : PreFlagDatum k A) :
    IsFlagDatum P ↔
      P.lam = 0 ∧ P.D (P.D P.a0) = P.alpha0 • P.D P.a0 ∧
        (2 : k) • P.D ^ 3 - (3 * P.alpha0) • P.D ^ 2 + (P.alpha0 ^ 2) • P.D = 0 := by
  have : IsCommJordan A := isCommJordan_of_jordan_eq fun a b ↦ by simp [hmul]
  constructor
  · intro hP
    have hlam := preFlagDatum_lam_eq_zero_of_isFlagDatum hmul hP
    have hE := (isJordanExtendingStruct_iff_E1_to_E8 P.toExtendingDatum).mp hP
    have h6 := ((preFlagDatum_satisfiesE1_to_E7_iff P).mp
      ⟨hE.1, hE.2.1, hE.2.2.1, hE.2.2.2.1, hE.2.2.2.2.1, hE.2.2.2.2.2.1, hE.2.2.2.2.2.2.1⟩).2.2.1
    rw [hlam, LinearMap.zero_apply, zero_smul, add_zero, hmul, zero_add] at h6
    refine ⟨hlam, h6, LinearMap.ext fun a ↦ ?_⟩
    have hj := congrArg UnifiedProd.fst (hP.2 ⟨a, 1⟩ ⟨0, 1⟩)
    have hdiff := (abelian_jordan_diff hmul P hlam a 0 1 1).1
    rw [sub_eq_zero.mpr hj, one_pow, mul_one, one_smul, h6, sub_self, zero_add] at hdiff
    simpa [mul_apply_eq_comp, pow_succ, pow_zero, one_apply_eq_self] using hdiff.symm
  · rintro ⟨hlam, ha0, hcubic⟩
    exact isFlagDatum_of_mul_eq_zero hmul hlam ha0 hcubic

/-- Repaired flag datum `(D, a_0, α_0)` for an abelian Jordan algebra `A` (`ℱ_1^\#(A)`), imposing
both `D^2(a_0) = α_0 D(a_0)` and the `(E8)` cubic constraint `2 D^3 - 3 α_0 D^2 + α_0^2 D = 0`. -/
@[ext]
structure FlagAbelianDatum (k A : Type*) [CommRing k] [AddCommGroup A] [Module k A] where
  /-- Linear endomorphism `D ∈ End_k(A)`. -/
  D : Module.End k A
  /-- Cocycle element `a_0 ∈ A`. -/
  a0 : A
  /-- Scalar multiplication parameter `α_0 ∈ k`. -/
  alpha0 : k
  /-- Condition `(E6)` in the abelian case: `D(D a_0) = α_0 • D a_0`. -/
  d_sq_a0 : D (D a0) = alpha0 • D a0
  /-- Condition `(E8)` in the abelian case: `2 D^3 - 3 α_0 D^2 + α_0^2 D = 0`. -/
  cubic_D : (2 : k) • D ^ 3 - (3 * alpha0) • D ^ 2 + (alpha0 ^ 2) • D = 0

namespace FlagAbelianDatum

section Basic

variable {k A : Type*} [CommRing k] [AddCommGroup A] [Module k A]

theorem ext_fields {P Q : FlagAbelianDatum k A} (hD : P.D = Q.D) (ha0 : P.a0 = Q.a0)
    (halpha : P.alpha0 = Q.alpha0) : P = Q := by
  cases P; cases Q; cases hD; cases ha0; cases halpha; rfl

/-- Zero abelian flag datum `(0, 0, 0)`. -/
def zero : FlagAbelianDatum k A where
  D := 0; a0 := 0; alpha0 := 0
  d_sq_a0 := by simp
  cubic_D := by simp

instance instInhabited : Inhabited (FlagAbelianDatum k A) := ⟨zero⟩

/-- Equivalence relation `≡_1` on `FlagAbelianDatum k A`. -/
def Equiv (P P' : FlagAbelianDatum k A) : Prop :=
  ∃ (r : A) (u : kˣ),
    P.D = (u : k) • P'.D ∧ P.alpha0 = (u : k) * P'.alpha0 ∧
      P.a0 = ((u : k) ^ 2) • P'.a0 + (2 * (u : k)) • P'.D r - ((u : k) * P'.alpha0) • r

theorem equiv_def (P P' : FlagAbelianDatum k A) :
    Equiv P P' = ∃ (r : A) (u : kˣ),
      P.D = (u : k) • P'.D ∧ P.alpha0 = (u : k) * P'.alpha0 ∧
        P.a0 = ((u : k) ^ 2) • P'.a0 + (2 * (u : k)) • P'.D r - ((u : k) * P'.alpha0) • r := rfl

@[simp, grind =]
theorem equiv_iff (P P' : FlagAbelianDatum k A) :
    Equiv P P' ↔ ∃ (r : A) (u : kˣ),
      P.D = (u : k) • P'.D ∧ P.alpha0 = (u : k) * P'.alpha0 ∧
        P.a0 = ((u : k) ^ 2) • P'.a0 + (2 * (u : k)) • P'.D r - ((u : k) * P'.alpha0) • r :=
  Iff.rfl

end Basic

section ToFlagDatum

variable {k A : Type*} [CommRing k] [NonUnitalNonAssocCommRing A] [Module k A]

/-- Convert `P : FlagAbelianDatum k A` into a `FlagDatum k A` when `A` has zero
multiplication. -/
def toFlagDatum (hmul : ∀ a b : A, a * b = 0) (P : FlagAbelianDatum k A) : FlagDatum k A where
  D := P.D; lam := 0; a0 := P.a0; alpha0 := P.alpha0
  isFlag := isFlagDatum_of_mul_eq_zero hmul rfl P.d_sq_a0 P.cubic_D

@[simp, grind =] theorem toFlagDatum_D (hmul : ∀ a b : A, a * b = 0) (P : FlagAbelianDatum k A) :
    (P.toFlagDatum hmul).D = P.D := rfl
@[simp, grind =] theorem toFlagDatum_lam (hmul : ∀ a b : A, a * b = 0)
    (P : FlagAbelianDatum k A) : (P.toFlagDatum hmul).lam = 0 := rfl
@[simp, grind =] theorem toFlagDatum_a0 (hmul : ∀ a b : A, a * b = 0)
    (P : FlagAbelianDatum k A) : (P.toFlagDatum hmul).a0 = P.a0 := rfl
@[simp, grind =] theorem toFlagDatum_alpha0 (hmul : ∀ a b : A, a * b = 0)
    (P : FlagAbelianDatum k A) : (P.toFlagDatum hmul).alpha0 = P.alpha0 := rfl

/-- Explicit bijection `FlagDatum k A ≃ FlagAbelianDatum k A` when `A` has zero
multiplication and `k` is reduced with `Invertible (2 : k)`. -/
def flagDatumEquiv [SMulCommClass k A A] [IsScalarTower k A A] [IsReduced k] [Invertible (2 : k)]
    (hmul : ∀ a b : A, a * b = 0) :
    FlagDatum k A ≃ FlagAbelianDatum k A where
  toFun P :=
    have h := (isFlagDatum_iff_of_mul_eq_zero hmul P.toPreFlagDatum).mp P.isFlag
    { D := P.D, a0 := P.a0, alpha0 := P.alpha0, d_sq_a0 := h.2.1, cubic_D := h.2.2 }
  invFun P := P.toFlagDatum hmul
  left_inv P := by
    have hlam := ((isFlagDatum_iff_of_mul_eq_zero hmul P.toPreFlagDatum).mp P.isFlag).1
    exact FlagDatum.ext_toPreFlagDatum (PreFlagDatum.ext rfl hlam.symm rfl rfl)
  right_inv _ := ext_fields rfl rfl rfl

theorem equiv_iff_flagDatum_equiv (hmul : ∀ a b : A, a * b = 0)
    (P P' : FlagAbelianDatum k A) :
    P.Equiv P' ↔ (P.toFlagDatum hmul).Equiv (P'.toFlagDatum hmul) := by
  rw [equiv_iff, FlagDatum.equiv_def]
  simp only [toFlagDatum_lam, toFlagDatum_D, toFlagDatum_a0, toFlagDatum_alpha0,
    LinearMap.zero_apply, zero_smul, sub_zero, mul_zero, add_zero, hmul, true_and]
  constructor
  · rintro ⟨r, u, hD, halpha, ha0⟩
    exact ⟨r, u, fun a ↦ by rw [hD]; rfl, halpha, ha0⟩
  · rintro ⟨r, u, hD, halpha, ha0⟩
    exact ⟨r, u, LinearMap.ext hD, halpha, ha0⟩

end ToFlagDatum

section EquivalenceSection

variable {k A : Type*} [CommRing k] [AddCommGroup A] [Module k A]

/-- `FlagAbelianDatum.Equiv` is an equivalence relation over any commutative ring `k`
(obtained via transport from `FlagDatum.Equiv` on `CommJordan.Abelian A`). -/
theorem equivalence_equiv : Equivalence (Equiv (k := k) (A := A)) := by
  let hmul : ∀ x y : CommJordan.Abelian A, x * y = 0 := CommJordan.Abelian.mul_eq_zero
  let e := CommJordan.Abelian.toLinearEquiv k A
  let lift (P : FlagAbelianDatum k A) : FlagAbelianDatum k (CommJordan.Abelian A) :=
    { D := e.symm.toLinearMap.comp (P.D.comp e.toLinearMap)
      a0 := e.symm P.a0
      alpha0 := P.alpha0
      d_sq_a0 := by
        change e.symm (P.D (e (e.symm (P.D (e (e.symm P.a0)))))) =
          P.alpha0 • e.symm (P.D (e (e.symm P.a0)))
        simp only [LinearEquiv.apply_symm_apply, ← map_smul, P.d_sq_a0]
      cubic_D := by
        have hpow : ∀ n : ℕ,
            (e.symm.toLinearMap.comp (P.D.comp e.toLinearMap)) ^ n =
              e.symm.toLinearMap.comp ((P.D ^ n).comp e.toLinearMap) := fun n ↦ by
          induction n with
          | zero =>
            ext y
            simp [one_apply_eq_self]
          | succ n ih =>
            ext y
            simp only [pow_succ, mul_apply_eq_comp, ih, LinearMap.comp_apply,
              LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
        have hcomp :
            (2 : k) • (e.symm.toLinearMap.comp (P.D.comp e.toLinearMap)) ^ 3 -
                (3 * P.alpha0) • (e.symm.toLinearMap.comp (P.D.comp e.toLinearMap)) ^ 2 +
                (P.alpha0 ^ 2) • (e.symm.toLinearMap.comp (P.D.comp e.toLinearMap)) =
              e.symm.toLinearMap.comp
                (((2 : k) • P.D ^ 3 - (3 * P.alpha0) • P.D ^ 2 +
                  (P.alpha0 ^ 2) • P.D).comp e.toLinearMap) := by
          ext y
          simp [hpow 3, hpow 2]
        rw [hcomp, P.cubic_D, LinearMap.zero_comp, LinearMap.comp_zero] }
  have hrel : ∀ P P' : FlagAbelianDatum k A, P.Equiv P' ↔ (lift P).Equiv (lift P') := by
    intro P P'
    constructor
    · rintro ⟨r, u, hD, halpha, ha0⟩
      refine ⟨e.symm r, u, LinearMap.ext fun x ↦ ?_, halpha, ?_⟩
      · change e.symm (P.D (e x)) = (u : k) • e.symm (P'.D (e x))
        rw [hD, LinearMap.smul_apply, map_smul]
      · change e.symm P.a0 = ((u : k) ^ 2) • e.symm P'.a0 +
          (2 * (u : k)) • e.symm (P'.D (e (e.symm r))) - ((u : k) * P'.alpha0) • e.symm r
        rw [LinearEquiv.apply_symm_apply, ha0, map_sub, map_add, map_smul, map_smul, map_smul]
    · rintro ⟨r, u, hD, halpha, ha0⟩
      refine ⟨e r, u, LinearMap.ext fun a ↦ ?_, halpha, ?_⟩
      · have hx := LinearMap.congr_fun hD (e.symm a)
        change e.symm (P.D (e (e.symm a))) = (u : k) • e.symm (P'.D (e (e.symm a))) at hx
        simpa only [LinearEquiv.apply_symm_apply, ← map_smul, LinearMap.smul_apply] using
          congrArg e hx
      · change e.symm P.a0 = ((u : k) ^ 2) • e.symm P'.a0 +
          (2 * (u : k)) • e.symm (P'.D (e r)) - ((u : k) * P'.alpha0) • r at ha0
        have h0 := congrArg e ha0
        simpa only [map_sub, map_add, map_smul, LinearEquiv.apply_symm_apply] using h0
  refine ⟨fun P ↦ (hrel P P).mpr ((equiv_iff_flagDatum_equiv hmul _ _).mpr
      (FlagDatum.equivalence_equiv.refl _)),
    fun {P₁ P₂} h ↦ (hrel P₂ P₁).mpr ((equiv_iff_flagDatum_equiv hmul _ _).mpr
      (FlagDatum.equivalence_equiv.symm ((equiv_iff_flagDatum_equiv hmul _ _).mp
        ((hrel P₁ P₂).mp h)))),
    fun {P₁ P₂ P₃} h₁₂ h₂₃ ↦ (hrel P₁ P₃).mpr ((equiv_iff_flagDatum_equiv hmul _ _).mpr
      (FlagDatum.equivalence_equiv.trans
        ((equiv_iff_flagDatum_equiv hmul _ _).mp ((hrel P₁ P₂).mp h₁₂))
        ((equiv_iff_flagDatum_equiv hmul _ _).mp ((hrel P₂ P₃).mp h₂₃))))⟩

variable (k A) in
/-- Setoid on `FlagAbelianDatum k A` induced by `FlagAbelianDatum.Equiv`. -/
def setoid : Setoid (FlagAbelianDatum k A) := ⟨Equiv, equivalence_equiv⟩

end EquivalenceSection

end FlagAbelianDatum

/-- Repaired quotient `ℱ_1^\#(A) / ≡_1` for an abelian Jordan algebra `A`. -/
def FlagAbelianClass (k A : Type*) [CommRing k] [AddCommGroup A] [Module k A] : Type _ :=
  Quotient (FlagAbelianDatum.setoid k A)

/-- For any commutative Jordan algebra `A` with zero multiplication over a reduced ring `k` with
`2` invertible, `FlagClass k A` is in bijection with `FlagAbelianClass k A`. -/
def flagClassEquivFlagAbelianClass {k A : Type*} [CommRing k] [IsReduced k] [Invertible (2 : k)]
    [NonUnitalNonAssocCommRing A] [Module k A] [SMulCommClass k A A] [IsScalarTower k A A]
    (hmul : ∀ a b : A, a * b = 0) : FlagClass k A ≃ FlagAbelianClass k A := by
  let e := FlagAbelianDatum.flagDatumEquiv (k := k) hmul
  have heqv : ∀ P P' : FlagAbelianDatum k A,
      (P.toFlagDatum hmul).Equiv (P'.toFlagDatum hmul) ↔ P.Equiv P' := fun P P' ↦
    (FlagAbelianDatum.equiv_iff_flagDatum_equiv hmul P P').symm
  exact
    { toFun := Quotient.lift (fun P ↦ Quotient.mk (FlagAbelianDatum.setoid k A) (e P))
        fun P₁ P₂ (h : P₁.Equiv P₂) ↦ Quotient.sound <| (heqv (e P₁) (e P₂)).mp <| by
          change (e.symm (e P₁)).Equiv (e.symm (e P₂))
          rwa [e.symm_apply_apply, e.symm_apply_apply]
      invFun := Quotient.lift (fun P ↦ Quotient.mk (FlagDatum.setoid k A) (P.toFlagDatum hmul))
        fun P₁ P₂ h ↦ Quotient.sound ((heqv P₁ P₂).mpr h)
      left_inv := fun q ↦ Quotient.inductionOn q fun P ↦
        congrArg (Quotient.mk (FlagDatum.setoid k A)) (e.symm_apply_apply P)
      right_inv := fun q ↦ Quotient.inductionOn q fun P ↦
        congrArg (Quotient.mk (FlagAbelianDatum.setoid k A)) (e.apply_symm_apply P) }

end AbelianFlagData

/-! ### 2. Matrix specialization on `CommJordan.Abelian (Fin n → k)` -/

section AbelianMatrixClassification

/-- Canonical `k`-algebra isomorphism between `n × n` matrices and `Module.End k` on
`CommJordan.Abelian (Fin n → k)`. -/
def abelianFinEndAlgEquiv (k : Type*) [CommRing k] (n : ℕ) :
    Matrix (Fin n) (Fin n) k ≃ₐ[k] Module.End k (CommJordan.Abelian (Fin n → k)) :=
  let e := CommJordan.Abelian.toLinearEquiv k (Fin n → k)
  { toFun := fun M ↦ e.symm.toLinearMap.comp ((Matrix.toLinAlgEquiv' M).comp e.toLinearMap)
    invFun := fun D ↦
      LinearMap.toMatrixAlgEquiv' (e.toLinearMap.comp (D.comp e.symm.toLinearMap))
    left_inv := fun M ↦ by
      have hc : (e.toLinearMap.comp ((e.symm.toLinearMap.comp
          ((Matrix.toLinAlgEquiv' M).comp e.toLinearMap)).comp e.symm.toLinearMap)) =
          Matrix.toLinAlgEquiv' M := by
        ext v i
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
      dsimp only
      rw [hc, LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv']
    right_inv := fun D ↦ by
      ext v
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        Matrix.toLinAlgEquiv'_toMatrixAlgEquiv', LinearEquiv.symm_apply_apply]
    map_mul' := fun M N ↦ LinearMap.ext fun v ↦ by
      simp only [mul_apply_eq_comp, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.apply_symm_apply, Matrix.toLinAlgEquiv'_apply, Matrix.mulVec_mulVec]
    map_add' := fun M N ↦ LinearMap.ext fun v ↦ by
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        map_add, Matrix.toLinAlgEquiv'_apply]
    commutes' := fun r ↦ LinearMap.ext fun v ↦ by
      simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one, LinearMap.smul_apply,
        one_apply_eq_self, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.symm_apply_apply] }

@[simp, grind =] theorem abelianFinEndAlgEquiv_apply {k : Type*} [CommRing k] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) k) (a : CommJordan.Abelian (Fin n → k)) :
    abelianFinEndAlgEquiv k n M a = (CommJordan.Abelian.toLinearEquiv k (Fin n → k)).symm
      (M *ᵥ a.val) := rfl

@[simp, grind =] theorem abelianFinEndAlgEquiv_symm_mulVec {k : Type*} [CommRing k] {n : ℕ}
    (D : Module.End k (CommJordan.Abelian (Fin n → k))) (a : CommJordan.Abelian (Fin n → k)) :
    ((abelianFinEndAlgEquiv k n).symm D) *ᵥ a.val = (D a).val := by
  have h := LinearMap.congr_fun ((abelianFinEndAlgEquiv k n).apply_symm_apply D) a
  exact congrArg CommJordan.Abelian.val h

/-- Repaired matrix flag datum `(D, a_0, α_0) ∈ M_n(k) × k^n × k` on
`CommJordan.Abelian (Fin n → k)`. -/
@[ext]
structure FlagAbelianMatrixDatum (k : Type*) [CommRing k] (n : ℕ) where
  /-- Matrix `D ∈ M_n(k)`. -/
  D : Matrix (Fin n) (Fin n) k
  /-- Vector `a_0 ∈ k^n`. -/
  a0 : Fin n → k
  /-- Scalar `α_0 ∈ k`. -/
  alpha0 : k
  /-- Matrix compatibility `D^2 a_0 = α_0 D a_0`. -/
  d_sq_a0 : D *ᵥ (D *ᵥ a0) = alpha0 • (D *ᵥ a0)
  /-- Matrix cubic identity `2 D^3 - 3 α_0 D^2 + α_0^2 D = 0`. -/
  cubic_D : (2 : k) • D ^ 3 - (3 * alpha0) • D ^ 2 + (alpha0 ^ 2) • D = 0

namespace FlagAbelianMatrixDatum

section Basic

variable {k : Type*} [CommRing k] {n : ℕ}

theorem ext_fields {P Q : FlagAbelianMatrixDatum k n} (hD : P.D = Q.D) (ha0 : P.a0 = Q.a0)
    (halpha : P.alpha0 = Q.alpha0) : P = Q := by
  cases P; cases Q; cases hD; cases ha0; cases halpha; rfl

/-- Zero matrix flag datum `(0, 0, 0)`. -/
def zero : FlagAbelianMatrixDatum k n where
  D := 0; a0 := 0; alpha0 := 0
  d_sq_a0 := by simp
  cubic_D := by simp

instance instInhabited : Inhabited (FlagAbelianMatrixDatum k n) := ⟨zero⟩

/-- Equivalence relation `≡_1` on `FlagAbelianMatrixDatum k n`. -/
def Equiv (P P' : FlagAbelianMatrixDatum k n) : Prop :=
  ∃ (r : Fin n → k) (u : kˣ),
    P.D = (u : k) • P'.D ∧ P.alpha0 = (u : k) * P'.alpha0 ∧
      P.a0 = ((u : k) ^ 2) • P'.a0 + (2 * (u : k)) • (P'.D *ᵥ r) - ((u : k) * P'.alpha0) • r

theorem equiv_def (P P' : FlagAbelianMatrixDatum k n) :
    Equiv P P' = ∃ (r : Fin n → k) (u : kˣ),
      P.D = (u : k) • P'.D ∧ P.alpha0 = (u : k) * P'.alpha0 ∧
        P.a0 = ((u : k) ^ 2) • P'.a0 + (2 * (u : k)) • (P'.D *ᵥ r) -
          ((u : k) * P'.alpha0) • r := rfl

/-- Transport `P : FlagAbelianMatrixDatum k n` to `FlagAbelianDatum k (Abelian (Fin n → k))`. -/
def toFlagAbelianDatum (P : FlagAbelianMatrixDatum k n) :
    FlagAbelianDatum k (CommJordan.Abelian (Fin n → k)) where
  D := abelianFinEndAlgEquiv k n P.D
  a0 := (CommJordan.Abelian.toLinearEquiv k (Fin n → k)).symm P.a0
  alpha0 := P.alpha0
  d_sq_a0 := CommJordan.Abelian.ext <| by simpa using P.d_sq_a0
  cubic_D := by
    have h0 : (2 : k) • P.D ^ 3 - (3 * P.alpha0) • P.D ^ 2 + (P.alpha0 ^ 2) • P.D = 0 := P.cubic_D
    have h1 := congrArg (abelianFinEndAlgEquiv k n) h0
    simpa [map_add, map_sub, map_smul, map_pow] using h1

/-- Transport `P : FlagAbelianMatrixDatum k n` directly to `FlagDatum k (Abelian (Fin n → k))`. -/
def toFlagDatum (P : FlagAbelianMatrixDatum k n) :
    FlagDatum k (CommJordan.Abelian (Fin n → k)) :=
  P.toFlagAbelianDatum.toFlagDatum CommJordan.Abelian.mul_eq_zero

/-- Explicit bijection `FlagAbelianMatrixDatum k n ≃ FlagAbelianDatum k (Abelian (Fin n → k))`. -/
def equivFlagAbelianDatum :
    FlagAbelianMatrixDatum k n ≃ FlagAbelianDatum k (CommJordan.Abelian (Fin n → k)) where
  toFun := toFlagAbelianDatum
  invFun Q :=
    { D := (abelianFinEndAlgEquiv k n).symm Q.D
      a0 := Q.a0.val
      alpha0 := Q.alpha0
      d_sq_a0 := by
        simpa [abelianFinEndAlgEquiv_symm_mulVec] using congrArg CommJordan.Abelian.val Q.d_sq_a0
      cubic_D := by
        have h1 := congrArg (abelianFinEndAlgEquiv k n).symm Q.cubic_D
        simpa [map_add, map_sub, map_smul, map_pow] using h1 }
  left_inv P := ext_fields ((abelianFinEndAlgEquiv k n).symm_apply_apply P.D) rfl rfl
  right_inv Q := FlagAbelianDatum.ext_fields
    ((abelianFinEndAlgEquiv k n).apply_symm_apply Q.D) (CommJordan.Abelian.ext rfl) rfl

theorem equiv_iff_toFlagAbelianDatum (P P' : FlagAbelianMatrixDatum k n) :
    P.Equiv P' ↔ P.toFlagAbelianDatum.Equiv P'.toFlagAbelianDatum := by
  let e := CommJordan.Abelian.toLinearEquiv k (Fin n → k)
  constructor
  · rintro ⟨r, u, hD, halpha, ha0⟩
    refine ⟨e.symm r, u, ?_, halpha, ?_⟩
    · change abelianFinEndAlgEquiv k n P.D = (u : k) • abelianFinEndAlgEquiv k n P'.D
      rw [hD, map_smul]
    · exact CommJordan.Abelian.ext <| by
        simpa [e, toFlagAbelianDatum, abelianFinEndAlgEquiv_apply] using ha0
  · rintro ⟨r, u, hD, halpha, ha0⟩
    refine ⟨e r, u, ?_, halpha, ?_⟩
    · have h := congrArg (abelianFinEndAlgEquiv k n).symm hD
      simpa [map_smul, toFlagAbelianDatum] using h
    · have hval := congrArg CommJordan.Abelian.val ha0
      simpa [e, toFlagAbelianDatum, abelianFinEndAlgEquiv_apply] using hval

theorem equivalence_equiv :
    Equivalence (Equiv (k := k) (n := n)) :=
  ⟨fun P ↦ (equiv_iff_toFlagAbelianDatum P P).mpr
      (FlagAbelianDatum.equivalence_equiv.refl _),
   fun {P₁ P₂} h ↦ (equiv_iff_toFlagAbelianDatum P₂ P₁).mpr
      (FlagAbelianDatum.equivalence_equiv.symm ((equiv_iff_toFlagAbelianDatum P₁ P₂).mp h)),
   fun {P₁ P₂ P₃} h₁₂ h₂₃ ↦ (equiv_iff_toFlagAbelianDatum P₁ P₃).mpr
      (FlagAbelianDatum.equivalence_equiv.trans
        ((equiv_iff_toFlagAbelianDatum P₁ P₂).mp h₁₂)
        ((equiv_iff_toFlagAbelianDatum P₂ P₃).mp h₂₃))⟩

variable (k n) in
/-- Setoid on `FlagAbelianMatrixDatum k n` under `FlagAbelianMatrixDatum.Equiv`. -/
def setoid : Setoid (FlagAbelianMatrixDatum k n) :=
  ⟨Equiv, equivalence_equiv⟩

end Basic

end FlagAbelianMatrixDatum

/-- Repaired matrix quotient `ℱ_1^\#(k^n) / ≡_1` for `CommJordan.Abelian (Fin n → k)`. -/
def FlagAbelianMatrixClass (k : Type*) [CommRing k] (n : ℕ) : Type _ :=
  Quotient (FlagAbelianMatrixDatum.setoid k n)

/-- Canonical bijection classifying all flag data on `CommJordan.Abelian (Fin n → k)` via
`FlagAbelianMatrixClass k n`. -/
def flagClassAbelianFinEquiv (k : Type*) [CommRing k] [IsReduced k] [Invertible (2 : k)]
    (n : ℕ) : FlagClass k (CommJordan.Abelian (Fin n → k)) ≃ FlagAbelianMatrixClass k n := by
  let e1 := flagClassEquivFlagAbelianClass (k := k) (A := CommJordan.Abelian (Fin n → k))
    CommJordan.Abelian.mul_eq_zero
  let eqv := (FlagAbelianMatrixDatum.equivFlagAbelianDatum (k := k) (n := n)).symm
  let e2 : FlagAbelianClass k (CommJordan.Abelian (Fin n → k)) ≃ FlagAbelianMatrixClass k n :=
    { toFun := Quotient.lift
        (fun Q ↦ Quotient.mk (FlagAbelianMatrixDatum.setoid k n) (eqv Q))
        fun Q₁ Q₂ (h : Q₁.Equiv Q₂) ↦ Quotient.sound <|
          (FlagAbelianMatrixDatum.equiv_iff_toFlagAbelianDatum _ _).mpr <| by
            change (eqv.symm (eqv Q₁)).Equiv (eqv.symm (eqv Q₂))
            rwa [eqv.symm_apply_apply, eqv.symm_apply_apply]
      invFun := Quotient.lift
        (fun P ↦ Quotient.mk (FlagAbelianDatum.setoid k _) P.toFlagAbelianDatum)
        fun P₁ P₂ h ↦
          Quotient.sound ((FlagAbelianMatrixDatum.equiv_iff_toFlagAbelianDatum P₁ P₂).mp h)
      left_inv := fun q ↦ Quotient.inductionOn q fun Q ↦
        congrArg (Quotient.mk (FlagAbelianDatum.setoid k _)) (eqv.symm_apply_apply Q)
      right_inv := fun q ↦ Quotient.inductionOn q fun P ↦
        congrArg (Quotient.mk (FlagAbelianMatrixDatum.setoid k n)) (eqv.apply_symm_apply P) }
  exact e1.trans e2

/-- Every commutative Jordan `k`-algebra `E` containing `CommJordan.Abelian (Fin n → k)` as a
subalgebra of codimension `1` is isomorphic to `FlagAlgebra P.toFlagDatum` for some
`P : FlagAbelianMatrixDatum k n`, and conversely. -/
theorem exists_codim_one_abelianFin_iff_exists_flagAlgebra {k E : Type*} [Field k]
    [Invertible (2 : k)] [NonUnitalNonAssocCommRing E] [Module k E]
    [SMulCommClass k E E] [IsScalarTower k E E] [IsCommJordan E] (n : ℕ) :
    (∃ ι : CommJordan.Abelian (Fin n → k) →ₙₐ[k] E,
        Function.Injective ι ∧
          Module.finrank k (E ⧸ LinearMap.range (ι : CommJordan.Abelian (Fin n → k) →ₗ[k] E)) = 1) ↔
      ∃ P : FlagAbelianMatrixDatum k n, Nonempty (E ≃ₙₐ[k] FlagAlgebra P.toFlagDatum) := by
  rw [exists_codim_one_hom_iff_exists_flagAlgebra_equiv]
  let e := FlagAbelianDatum.flagDatumEquiv (k := k) (A := CommJordan.Abelian (Fin n → k))
    CommJordan.Abelian.mul_eq_zero
  let eqv := FlagAbelianMatrixDatum.equivFlagAbelianDatum (k := k) (n := n)
  refine ⟨fun ⟨P, hP⟩ ↦ ⟨eqv.symm (e P), ?_⟩, fun ⟨M, hM⟩ ↦ ⟨M.toFlagDatum, hM⟩⟩
  have hP_eq : P = (eqv.symm (e P)).toFlagDatum := by
    change P = e.symm (eqv (eqv.symm (e P)))
    rw [eqv.apply_symm_apply, e.symm_apply_apply]
  exact hP_eq ▸ hP

/-- Any `(n + 1)`-dimensional commutative Jordan `k`-algebra `E` containing an `n`-dimensional
abelian Jordan subalgebra (via injective `ι : CommJordan.Abelian (Fin n → k) →ₙₐ[k] E`) is
isomorphic to `FlagAlgebra P.toFlagDatum` for some `P : FlagAbelianMatrixDatum k n`. -/
theorem exists_finrank_succ_abelianFin_flagAlgebra {k E : Type*} [Field k] [Invertible (2 : k)]
    [NonUnitalNonAssocCommRing E] [Module k E] [SMulCommClass k E E] [IsScalarTower k E E]
    [IsCommJordan E] {n : ℕ} (hdim : Module.finrank k E = n + 1)
    (ι : CommJordan.Abelian (Fin n → k) →ₙₐ[k] E) (hι : Function.Injective ι) :
    ∃ P : FlagAbelianMatrixDatum k n, Nonempty (E ≃ₙₐ[k] FlagAlgebra P.toFlagDatum) := by
  have hfin : Module.Finite k E := Module.finite_of_finrank_pos (hdim ▸ Nat.succ_pos n)
  have hrange :
      Module.finrank k (LinearMap.range (ι : CommJordan.Abelian (Fin n → k) →ₗ[k] E)) = n := by
    rw [(LinearEquiv.ofInjective (ι : CommJordan.Abelian (Fin n → k) →ₗ[k] E) hι).symm.finrank_eq,
      (CommJordan.Abelian.toLinearEquiv k (Fin n → k)).finrank_eq, Module.finrank_fin_fun]
  have hcodim :
      Module.finrank k (E ⧸ LinearMap.range (ι : CommJordan.Abelian (Fin n → k) →ₗ[k] E)) = 1 := by
    have hrn :=
      Submodule.finrank_quotient_add_finrank
        (LinearMap.range (ι : CommJordan.Abelian (Fin n → k) →ₗ[k] E))
    omega
  exact (exists_codim_one_abelianFin_iff_exists_flagAlgebra (k := k) (E := E) n).mp
    ⟨ι, hι, hcodim⟩

end AbelianMatrixClassification

/-! ### 3. Erratum 1 disproofs and non-associative witness -/

section ErrataAndWitness

/-- Over any reduced ring `k` with `2` invertible, no pre-flag datum on `CommJordan.Abelian V` with
`P.lam ≠ 0` is a flag datum (refuting `ℱ_2(k^n)` in `arXiv:2107.04970v4`). -/
theorem not_isFlagDatum_of_lam_ne_zero {k V : Type*} [CommRing k] [IsReduced k]
    [Invertible (2 : k)] [AddCommGroup V] [Module k V]
    (P : PreFlagDatum k (CommJordan.Abelian V)) (hlam : P.lam ≠ 0) : ¬ IsFlagDatum P :=
  fun h ↦ hlam (preFlagDatum_lam_eq_zero_of_isFlagDatum CommJordan.Abelian.mul_eq_zero h)

/-- Concrete counterexample refuting the paper's `ℱ_2(k^n)` condition on
`CommJordan.Abelian (Fin 1 → ℚ)`: `D = 0`, `λ(x) = x 0`, `a_0 = 0`, `α_0 = 0` satisfies
`D(a_0) = 0`, `λ(a_0) = 0`, and `λ ≠ 0`, yet `UnifiedProd` violates the Jordan identity. -/
theorem paperF2_counterexample :
    ∃ P : PreFlagDatum ℚ (CommJordan.Abelian (Fin 1 → ℚ)),
      P.D P.a0 = 0 ∧ P.lam P.a0 = 0 ∧ P.lam ≠ 0 ∧ ¬ IsFlagDatum P := by
  let lam : Module.Dual ℚ (CommJordan.Abelian (Fin 1 → ℚ)) :=
    { toFun := fun a ↦ a.val 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let P : PreFlagDatum ℚ (CommJordan.Abelian (Fin 1 → ℚ)) :=
    { D := 0, lam := lam, a0 := 0, alpha0 := 0 }
  have hlam : P.lam ≠ 0 := by
    intro h
    have hv := LinearMap.congr_fun h ((CommJordan.Abelian.toLinearEquiv ℚ _).symm ![1])
    norm_num [P, lam] at hv
  refine ⟨P, rfl, rfl, hlam, fun hP ↦ ?_⟩
  let a1 : CommJordan.Abelian (Fin 1 → ℚ) := (CommJordan.Abelian.toLinearEquiv ℚ _).symm ![1]
  have hj := congrArg UnifiedProd.snd (hP.2 ⟨a1, 1⟩ ⟨a1, 0⟩)
  norm_num [P, a1, lam,
    unifiedProd_mul_of_mul_eq_zero (fun x y : CommJordan.Abelian (Fin 1 → ℚ) ↦
      CommJordan.Abelian.mul_eq_zero x y)] at hj

/-- Concrete counterexample refuting the paper's unaugmented `ℱ_1(k^n)` condition on
`CommJordan.Abelian (Fin 1 → ℚ)`: `D = id`, `λ = 0`, `a_0 = 0`, `α_0 = 0` satisfies
`D^2(a_0) = α_0 D(a_0)`, yet `UnifiedProd` violates the Jordan identity because
`2 D^3 - 3 α_0 D^2 + α_0^2 D = 2 id ≠ 0`. -/
theorem paperF1_counterexample :
    ∃ P : PreFlagDatum ℚ (CommJordan.Abelian (Fin 1 → ℚ)),
      P.D (P.D P.a0) = P.alpha0 • P.D P.a0 ∧ ¬ IsFlagDatum P := by
  let P : PreFlagDatum ℚ (CommJordan.Abelian (Fin 1 → ℚ)) :=
    { D := LinearMap.id, lam := 0, a0 := 0, alpha0 := 0 }
  refine ⟨P, by simp [P], fun hP ↦ ?_⟩
  let a1 : CommJordan.Abelian (Fin 1 → ℚ) := (CommJordan.Abelian.toLinearEquiv ℚ _).symm ![1]
  have hj := congrArg (fun u : UnifiedProd P.toExtendingDatum ↦ u.fst.val 0) (hP.2 ⟨a1, 1⟩ ⟨0, 1⟩)
  norm_num [P, a1,
    unifiedProd_mul_of_mul_eq_zero (fun x y : CommJordan.Abelian (Fin 1 → ℚ) ↦
      CommJordan.Abelian.mul_eq_zero x y)] at hj

/-- Non-trivial matrix flag datum on `CommJordan.Abelian (Fin 2 → ℚ)` with `D ≠ 0`, `a_0 ≠ 0`,
and `α_0 = 1`. -/
def abelianMatrixWitness : FlagAbelianMatrixDatum ℚ 2 where
  D := Matrix.of ![![1, 0], ![0, (1 / 2 : ℚ)]]
  a0 := ![1, 0]
  alpha0 := 1
  d_sq_a0 := by ext i; fin_cases i <;> norm_num [Matrix.mulVec, dotProduct]
  cubic_D := by
    rw [pow_three, sq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.zero_apply, Fin.sum_univ_two, smul_eq_mul, Matrix.of_apply] <;>
      norm_num

/-- `FlagAlgebra abelianMatrixWitness.toFlagDatum` is a `3`-dimensional strictly non-associative
flag Jordan algebra over `ℚ`. -/
theorem abelianMatrixWitness_not_associative :
    Module.finrank ℚ (FlagAlgebra abelianMatrixWitness.toFlagDatum) = 3 ∧
      ∃ x y z : FlagAlgebra abelianMatrixWitness.toFlagDatum, x * y * z ≠ x * (y * z) := by
  have hdim : Module.finrank ℚ (FlagAlgebra abelianMatrixWitness.toFlagDatum) = 3 := by
    have : Module.Finite ℚ (CommJordan.Abelian (Fin 2 → ℚ)) :=
      Module.Finite.equiv (CommJordan.Abelian.toLinearEquiv ℚ (Fin 2 → ℚ)).symm
    let eLin : FlagAlgebra abelianMatrixWitness.toFlagDatum ≃ₗ[ℚ]
        CommJordan.Abelian (Fin 2 → ℚ) × ℚ :=
      { toFun := fun u ↦ (u.fst, u.snd), invFun := fun p ↦ JordanUnifiedProd.mk' p.1 p.2,
        left_inv := fun _ ↦ JordanUnifiedProd.ext_fst_snd rfl rfl, right_inv := fun _ ↦ rfl,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    rw [eLin.finrank_eq, Module.finrank_prod,
      (CommJordan.Abelian.toLinearEquiv ℚ (Fin 2 → ℚ)).finrank_eq,
      Module.finrank_fin_fun, Module.finrank_self]
  let e2 : CommJordan.Abelian (Fin 2 → ℚ) :=
    (CommJordan.Abelian.toLinearEquiv ℚ (Fin 2 → ℚ)).symm ![0, 1]
  refine ⟨hdim, JordanUnifiedProd.mk' 0 1, JordanUnifiedProd.mk' 0 1,
    JordanUnifiedProd.mk' e2 0, fun hEq ↦ ?_⟩
  have hval := congrArg (fun u ↦ u.fst.val 1) hEq
  rw [JordanUnifiedProd.mul_fst, JordanUnifiedProd.mul_fst, JordanUnifiedProd.mul_snd,
    JordanUnifiedProd.mul_fst, JordanUnifiedProd.mul_snd, JordanUnifiedProd.mul_fst] at hval
  simp only [JordanUnifiedProd.mk'_fst, JordanUnifiedProd.mk'_snd,
    FlagDatum.toJordanExtendingStruct_toDatum, FlagAbelianMatrixDatum.toFlagDatum,
    FlagAbelianDatum.toFlagDatum_D, FlagAbelianDatum.toFlagDatum_lam,
    FlagAbelianDatum.toFlagDatum_a0, FlagAbelianDatum.toFlagDatum_alpha0,
    PreFlagDatum.toExtendingDatum_leftAct, PreFlagDatum.toExtendingDatum_rightAct,
    PreFlagDatum.toExtendingDatum_cocycle, PreFlagDatum.toExtendingDatum_mulV,
    FlagAbelianMatrixDatum.toFlagAbelianDatum, abelianFinEndAlgEquiv_apply,
    CommJordan.Abelian.mul_eq_zero, CommJordan.Abelian.zero_val, CommJordan.Abelian.add_val,
    CommJordan.Abelian.smul_val, CommJordan.Abelian.toLinearEquiv_symm_apply,
    abelianMatrixWitness, e2] at hval
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hval

end ErrataAndWitness

end Papers.arxiv_2107_04970
