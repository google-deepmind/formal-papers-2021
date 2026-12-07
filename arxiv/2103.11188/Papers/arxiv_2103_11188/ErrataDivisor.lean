module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabella Panaccione, "Attaining Sudan's
   decoding radius with no genus penalty for algebraic geometry codes", arXiv:2103.11188 (v2),
   https://arxiv.org/abs/2103.11188. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_11188.Ehrhard

import Mathlib.Tactic.FinCases
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Uniqueness

/-!
# Printed Section 4 Spaces and Six-Point Counterexamples (Erratum 1 and Erratum 2b)

This module defines the literal printed Section 4 locator and power-kernel spaces of Isabella
Panaccione, *"Attaining Sudan's decoding radius with no genus penalty for algebraic geometry
codes"* (`arXiv:2103.11188v2`), and constructs concrete `RatFunc (ZMod 7)` (`Fin 6 → ZMod 7`)
counterexamples satisfying all standing hypotheses (`1 ≤ t`, `t + 2g ≤ deg F < n`,
`g - 1 ≤ deg G ≤ n`, `G ≤ G'`, `(W + D - G').dim = 0`, `IsReceivedWord`, and `0 ≤ deg G`):

1. **Erratum 1 (`\label{lem:dimZ>2}`, `ms.tex:829–832`)**: `ms.tex` prints
   `dim Z_i = deg(D - F - G) + g - 1` (omitting `i`). On `RatFunc (ZMod 7)` (`n = 6`, `g = 0`,
   `G = F = 1 • P_∞`, `G' = 5 • P_∞`, `t = 1`, `i = 2`), `dim Z_2 = 2 ≠ 3`, confirming
   `dim Z_2 = deg(D - F - 2 • G) + g - 1`.
2. **Erratum 2b (`\label{def:Si}` vs `\label{LFDeInSi}`, non-effective `G_ne`)**: `ms.tex:845`
   prints `δ_{y^2}(f)` instead of `δ_{y^i}(f)`. On a non-effective rational Goppa code
   (`n = 6`, `G_ne = 2 • P_∞ - P_6`, `G'_ne = 7 • P_∞ - P_6`, `F = 1 • P_∞`, `t = 1`, `i = 3`),
   `L(F - D_e) ≤ S_3(F)` holds for `δ_{y^3}`, whereas `X ∈ L(F - D_e)` fails membership in
   `printedLocatorStepSpace`.

## Main declarations

- `Papers.arxiv_2103_11188.printedLocatorStepSpace`,
  `Papers.arxiv_2103_11188.printedPowerErrorLocatingKernel`: literal printed Section 4 spaces.
- `Papers.arxiv_2103_11188.errataPoints`, `Papers.arxiv_2103_11188.errataPlace`,
  `Papers.arxiv_2103_11188.errataDivisorG`, `Papers.arxiv_2103_11188.errataDivisorF`,
  `Papers.arxiv_2103_11188.errataDivisorG'`, `Papers.arxiv_2103_11188.errataComplZ2`:
  six-point `RatFunc (ZMod 7)` ambient setup.
- `Papers.arxiv_2103_11188.erratum1_dimZ_counterexample`: Erratum 1 witness (`ms.tex:829–832`).
- `Papers.arxiv_2103_11188.erratum2_noneffective_counterexample`: Erratum 2b witness
  (`ms.tex:844–846, 861`).

## Source correspondence

- `ms.tex` (`arXiv:2103.11188v2`):
  - Section 4.1 (`ms.tex:829–832`): `erratum1_dimZ_counterexample`.
  - Section 4.2 (`ms.tex:844–851, 861`):
    `printedLocatorStepSpace`, `printedPowerErrorLocatingKernel`,
    `erratum2_noneffective_counterexample`.
-/

public section

namespace Papers.arxiv_2103_11188

open scoped BigOperators
open Polynomial TauCeti TauCeti.AlgebraicGeometry TauCeti.Divisor

/-! ### Part 1: Printed Section 4 Definitions -/

/-- Section 4 candidate step space `\label{def:Si}` (`ms.tex:845`) as printed (`fy ^ 2`). -/
noncomputable def printedLocatorStepSpace {k F ι : Type*} [Field k] [Field F] [Algebra k F]
    [Fintype ι] (P : ι → Place k F) (G G' : Divisor k F) (fy : F) (i : ℕ)
    (F₀ : Divisor k F) : Submodule k F :=
  riemannRochSpace F₀ ⊓
    (riemannRochSpace (F₀ + i • G) ⊔ riemannRochSpace (F₀ + i • G' - goppaEvalDivisor P)).comap
      (LinearMap.mulRight k (fy ^ 2))

/-- Unapplied definitional equality for `printedLocatorStepSpace`. -/
theorem printedLocatorStepSpace_def {k F ι : Type*} [Field k] [Field F] [Algebra k F] [Fintype ι]
    (P : ι → Place k F) (G G' : Divisor k F) (fy : F) (i : ℕ) (F₀ : Divisor k F) :
    printedLocatorStepSpace P G G' fy i F₀ =
      riemannRochSpace F₀ ⊓
        (riemannRochSpace (F₀ + i • G) ⊔
          riemannRochSpace (F₀ + i • G' - goppaEvalDivisor P)).comap
          (LinearMap.mulRight k (fy ^ 2)) := (rfl)

@[simp]
theorem mem_printedLocatorStepSpace_iff {k F ι : Type*} [Field k] [Field F] [Algebra k F]
    [Fintype ι] {P : ι → Place k F} {G G' : Divisor k F} {fy : F} {i : ℕ} {F₀ : Divisor k F}
    {f : F} :
    f ∈ printedLocatorStepSpace P G G' fy i F₀ ↔
      f ∈ riemannRochSpace F₀ ∧
        f * fy ^ 2 ∈
          riemannRochSpace (F₀ + i • G) ⊔ riemannRochSpace (F₀ + i • G' - goppaEvalDivisor P) :=
  (Iff.rfl)

/-- Section 4 kernel `\label{def:Kyi}` (`ms.tex:850`) as printed
(`a * y` rather than `a * y ^ i`). -/
def printedPowerErrorLocatingKernel {R ι : Type*} [CommSemiring R] [Fintype ι]
    (A B C : Submodule R (ι → R)) (i : ℕ) (y : ι → R) : Submodule R (ι → R) :=
  A.errorLocatingKernel (B.euclideanDual * C ^ (i - 1)).euclideanDual y

/-- Unapplied definitional equality for `printedPowerErrorLocatingKernel`. -/
theorem printedPowerErrorLocatingKernel_def {R ι : Type*} [CommSemiring R] [Fintype ι]
    (A B C : Submodule R (ι → R)) (i : ℕ) (y : ι → R) :
    printedPowerErrorLocatingKernel A B C i y =
      A.errorLocatingKernel (B.euclideanDual * C ^ (i - 1)).euclideanDual y := (rfl)

@[simp]
theorem mem_printedPowerErrorLocatingKernel_iff {R ι : Type*} [CommSemiring R] [Fintype ι]
    {A B C : Submodule R (ι → R)} {i : ℕ} {y a : ι → R} :
    a ∈ printedPowerErrorLocatingKernel A B C i y ↔
      a ∈ A ∧ ∀ b ∈ (B.euclideanDual * C ^ (i - 1)).euclideanDual, (a * y) ⬝ᵥ b = 0 :=
  Submodule.mem_errorLocatingKernel_iff

/-! ### Part 2: Local `RatFunc (ZMod 7)` Helpers -/

section RatFuncDivisorHelpers

local instance instFactPrimeSevenDiv : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

attribute [local instance 2000] RatFunc.instAlgebraOfPolynomial

private lemma algPoly_mem_rr {n : ℕ} {D : Divisor (ZMod 7) (RatFunc (ZMod 7))}
    (hD : D = (n : ℤ) • WeilDivisor.ofPoint (Place.infty (ZMod 7))) (q : (ZMod 7)[X])
    (hq : q.natDegree ≤ n) :
    algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) q ∈ riemannRochSpace D :=
  hD ▸ mem_riemannRochSpace_zsmul_ofPoint_infty_iff.mpr ⟨q, degree_le_of_natDegree_le hq, rfl⟩

private lemma mem_rr_sub_ofPoint {A : Divisor (ZMod 7) (RatFunc (ZMod 7))}
    {P₀ : Place (ZMod 7) (RatFunc (ZMod 7))} {f : RatFunc (ZMod 7)}
    (hf : f ∈ riemannRochSpace A)
    (hP₀ : P₀.valuation f ≤ WithZero.exp ((A - WeilDivisor.ofPoint P₀).coeff P₀)) :
    f ∈ riemannRochSpace (A - WeilDivisor.ofPoint P₀) := by
  rw [mem_riemannRochSpace_iff]; intro Q
  rcases eq_or_ne Q P₀ with rfl | hne
  · exact hP₀
  · rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_of_ne hne, sub_zero]
    exact mem_riemannRochSpace_iff.mp hf Q

private lemma goppaEval_eq_eval {ι : Type*} (pts : ι → ZMod 7)
    {P : ι → Place (ZMod 7) (RatFunc (ZMod 7))} (hP : ∀ j, (P j).degree = 1)
    (hPeq : ∀ j, P j = Place.adicOfIrreducible (irreducible_X_sub_C (pts j)))
    {M : Divisor (ZMod 7) (RatFunc (ZMod 7))} (hM : ∀ j, M.coeff (P j) = 0)
    {f : RatFunc (ZMod 7)} (hf : f ∈ riemannRochSpace M) (p : (ZMod 7)[X])
    (hfp : f = algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) p) (j : ι) :
    goppaEvalLinearMap hP hM ⟨f, hf⟩ j = p.eval (pts j) := by
  rw [goppaEvalLinearMap_apply]
  have heq : ∀ (Q : Place (ZMod 7) (RatFunc (ZMod 7))) (hQ : Q.degree = 1),
      Q = Place.adicOfIrreducible (irreducible_X_sub_C (pts j)) →
      ∀ (hp' : algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) p ∈ Q.integers),
        Q.evalAtRational hQ ⟨algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) p, hp'⟩ =
          p.eval (pts j) := by
    rintro Q hQ rfl hp'
    exact Place.evalAtRational_algebraMap_polynomial_adicOfIrreducible_X_sub_C (pts j) p
  have hinj : (⟨f, mem_integers_of_mem_riemannRochSpace (hM j) hf⟩ : (P j).integers) =
      ⟨algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) p,
        hfp ▸ mem_integers_of_mem_riemannRochSpace (hM j) hf⟩ := Subtype.ext hfp
  rw [hinj]; exact heq _ _ (hPeq j) _

private lemma goppaEval_congr_val {ι : Type*} {P : ι → Place (ZMod 7) (RatFunc (ZMod 7))}
    (hP : ∀ j, (P j).degree = 1) {M₁ M₂ : Divisor (ZMod 7) (RatFunc (ZMod 7))}
    (hM₁ : ∀ j, M₁.coeff (P j) = 0) (hM₂ : ∀ j, M₂.coeff (P j) = 0)
    (f₁ : riemannRochSpace M₁) (f₂ : riemannRochSpace M₂) (h : f₁.1 = f₂.1) :
    goppaEvalLinearMap hP hM₁ f₁ = goppaEvalLinearMap hP hM₂ f₂ := by
  ext j; rw [goppaEvalLinearMap_apply, goppaEvalLinearMap_apply]
  exact congrArg ((P j).evalAtRational (hP j)) (Subtype.ext h)

private lemma valuation_X_sub_C_eq_one {P : Place (ZMod 7) (RatFunc (ZMod 7))}
    (hPinf : P ≠ Place.infty (ZMod 7)) (a : ZMod 7)
    (hPa : P ≠ Place.adicOfIrreducible (irreducible_X_sub_C a)) :
    P.valuation (RatFunc.X - RatFunc.C a) = 1 := by
  rw [P.valuation_eq_exp_neg_ord (RatFunc.X_sub_C_ne_zero a),
    Place.ord_X_sub_C_eq_zero_of_ne a hPa hPinf, neg_zero, WithZero.exp_zero]

private lemma infty_zsmul_add_nsmul (a b : ℤ) (m : ℕ) :
    (b • WeilDivisor.ofPoint (Place.infty (ZMod 7))) +
        m • (a • WeilDivisor.ofPoint (Place.infty (ZMod 7))) =
      (b + (m : ℤ) * a) • WeilDivisor.ofPoint (Place.infty (ZMod 7)) := by
  rw [← natCast_zsmul, smul_smul, ← add_zsmul, mul_comm]

end RatFuncDivisorHelpers

/-! ### Part 3: Six-Point Setup (`Fin 6 → ZMod 7`) for Erratum 1 and Erratum 2b -/

section ConcreteSetup6

local instance instFactPrimeSeven6 : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

attribute [local instance 2000] RatFunc.instAlgebraOfPolynomial

/-- Six distinct evaluation coordinates `0, 1, 2, 3, 4, 5` in `ZMod 7`. -/
def errataPoints (j : Fin 6) : ZMod 7 := (j.1 : ZMod 7)

/-- Definitional equality for `errataPoints`. -/
theorem errataPoints_apply (j : Fin 6) : errataPoints j = (j.1 : ZMod 7) := (rfl)

theorem errataPoints_injective : Function.Injective errataPoints := by
  intro i j hij
  rw [errataPoints_apply, errataPoints_apply] at hij
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)

/-- Six distinct finite rational places `P_j = P_{X - j}` on `RatFunc (ZMod 7)`. -/
noncomputable def errataPlace (j : Fin 6) : Place (ZMod 7) (RatFunc (ZMod 7)) :=
  ratFuncReedSolomonPlace errataPoints j

/-- Definitional equality for `errataPlace`. -/
theorem errataPlace_def (j : Fin 6) :
    errataPlace j = ratFuncReedSolomonPlace errataPoints j := (rfl)

theorem errataPlace_injective : Function.Injective errataPlace := by
  intro i j hij
  rw [errataPlace_def, errataPlace_def] at hij
  exact ratFuncReedSolomonPlace_injective errataPoints_injective hij

@[simp] theorem degree_errataPlace (j : Fin 6) : (errataPlace j).degree = 1 := by
  rw [errataPlace_def]
  exact degree_ratFuncReedSolomonPlace errataPoints j

/-- Code divisor `G = 1 • P_∞` on `RatFunc (ZMod 7)`. -/
noncomputable def errataDivisorG : Divisor (ZMod 7) (RatFunc (ZMod 7)) :=
  (1 : ℤ) • WeilDivisor.ofPoint (Place.infty (ZMod 7))

/-- Definitional equality for `errataDivisorG`. -/
theorem errataDivisorG_def :
    errataDivisorG = (1 : ℤ) • WeilDivisor.ofPoint (Place.infty (ZMod 7)) := (rfl)

/-- Locator divisor `F₀ = 1 • P_∞` on `RatFunc (ZMod 7)`. -/
noncomputable def errataDivisorF : Divisor (ZMod 7) (RatFunc (ZMod 7)) :=
  (1 : ℤ) • WeilDivisor.ofPoint (Place.infty (ZMod 7))

/-- Definitional equality for `errataDivisorF`. -/
theorem errataDivisorF_def :
    errataDivisorF = (1 : ℤ) • WeilDivisor.ofPoint (Place.infty (ZMod 7)) := (rfl)

/-- Ambient divisor `G' = 5 • P_∞` on `RatFunc (ZMod 7)`. -/
noncomputable def errataDivisorG' : Divisor (ZMod 7) (RatFunc (ZMod 7)) :=
  (5 : ℤ) • WeilDivisor.ofPoint (Place.infty (ZMod 7))

/-- Definitional equality for `errataDivisorG'`. -/
theorem errataDivisorG'_def :
    errataDivisorG' = (5 : ℤ) • WeilDivisor.ofPoint (Place.infty (ZMod 7)) := (rfl)

@[simp] theorem coeff_errataDivisorG (j : Fin 6) : errataDivisorG.coeff (errataPlace j) = 0 := by
  rw [errataDivisorG_def, errataPlace_def]
  exact coeff_zsmul_ofPoint_infty_ratFuncReedSolomonPlace errataPoints 1 j

@[simp] theorem coeff_errataDivisorF (j : Fin 6) : errataDivisorF.coeff (errataPlace j) = 0 := by
  rw [errataDivisorF_def, errataPlace_def]
  exact coeff_zsmul_ofPoint_infty_ratFuncReedSolomonPlace errataPoints 1 j

@[simp] theorem coeff_errataDivisorG' (j : Fin 6) : errataDivisorG'.coeff (errataPlace j) = 0 := by
  rw [errataDivisorG'_def, errataPlace_def]
  exact coeff_zsmul_ofPoint_infty_ratFuncReedSolomonPlace errataPoints 5 j

@[simp] theorem degree_errataDivisorG : errataDivisorG.degree = 1 := by
  rw [errataDivisorG_def, degree_zsmul, degree_ofPoint, Place.degree_infty]; norm_num

@[simp] theorem degree_errataDivisorF : errataDivisorF.degree = 1 := by
  rw [errataDivisorF_def, degree_zsmul, degree_ofPoint, Place.degree_infty]; norm_num

@[simp] theorem degree_errataDivisorG' : errataDivisorG'.degree = 5 := by
  rw [errataDivisorG'_def, degree_zsmul, degree_ofPoint, Place.degree_infty]; norm_num

private lemma errataPlace_eq_adic (j : Fin 6) :
    errataPlace j = Place.adicOfIrreducible (irreducible_X_sub_C (errataPoints j)) := by
  rw [errataPlace_def, ratFuncReedSolomonPlace_def]

private lemma errataDivisorG_le_G' : errataDivisorG ≤ errataDivisorG' := by
  rw [errataDivisorG_def, errataDivisorG'_def]
  exact zsmul_le_zsmul_left (WeilDivisor.ofPoint_nonneg _) (by norm_num)

private lemma errataDivisorF_add_two_G :
    errataDivisorF + 2 • errataDivisorG =
      ((3 : ℕ) : ℤ) • WeilDivisor.ofPoint (Place.infty (ZMod 7)) := by
  rw [errataDivisorF_def, errataDivisorG_def, infty_zsmul_add_nsmul]
  norm_num

private lemma errataDivisorF_add_two_G' :
    errataDivisorF + 2 • errataDivisorG' =
      ((11 : ℕ) : ℤ) • WeilDivisor.ofPoint (Place.infty (ZMod 7)) := by
  rw [errataDivisorF_def, errataDivisorG'_def, infty_zsmul_add_nsmul]
  norm_num

private lemma coeff_errataDivisorF_add_two_G' (j : Fin 6) :
    (errataDivisorF + 2 • errataDivisorG').coeff (errataPlace j) = 0 := by
  rw [WeilDivisor.coeff_add, coeff_errataDivisorF, WeilDivisor.coeff_nsmul,
    coeff_errataDivisorG', mul_zero, add_zero]

private lemma errata6_one_mem_G :
    (1 : RatFunc (ZMod 7)) ∈ riemannRochSpace errataDivisorG := by
  simpa [map_one] using algPoly_mem_rr (n := 1) (by rw [errataDivisorG_def]; rfl) 1 (by simp)

/-- Explicit direct-sum complement `Z_2 = span {X^4, X^5}` in
`L(F + 2G') = L(F + 2G) ⊕ L(F + 2G' - D) ⊕ Z_2`. -/
noncomputable def errataComplZ2 : Submodule (ZMod 7) (RatFunc (ZMod 7)) :=
  Submodule.span (ZMod 7) {RatFunc.X ^ 4, RatFunc.X ^ 5}

private lemma errataComplZ2_mem_elim {z : RatFunc (ZMod 7)} (hz : z ∈ errataComplZ2) :
    ∃ c₄ c₅ : ZMod 7,
      z = algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) (C c₄ * X ^ 4 + C c₅ * X ^ 5) := by
  rw [errataComplZ2, Submodule.mem_span_pair] at hz; obtain ⟨c₄, c₅, rfl⟩ := hz
  refine ⟨c₄, c₅, ?_⟩
  simp only [Algebra.smul_def, RatFunc.algebraMap_eq_C, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
    map_add, map_mul, map_pow]

private lemma errataComplZ2_le_five :
    errataComplZ2 ≤
      riemannRochSpace (((5 : ℕ) : ℤ) • WeilDivisor.ofPoint (Place.infty (ZMod 7))) := by
  intro z hz; obtain ⟨c₄, c₅, rfl⟩ := errataComplZ2_mem_elim hz
  exact algPoly_mem_rr (n := 5) rfl _ (by compute_degree!)

theorem finrank_errataComplZ2 : Module.finrank (ZMod 7) errataComplZ2 = 2 := by
  let v : Fin 2 → RatFunc (ZMod 7) := ![RatFunc.X ^ 4, RatFunc.X ^ 5]
  have hli : LinearIndependent (ZMod 7) v := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hpoly : algebraMap (ZMod 7)[X] (RatFunc (ZMod 7))
        (C (c 0) * X ^ 4 + C (c 1) * X ^ 5) = 0 := by
      simpa [v, Fin.sum_univ_two, Algebra.smul_def, RatFunc.algebraMap_eq_C,
        RatFunc.algebraMap_C, RatFunc.algebraMap_X] using hc
    have hp0 : C (c 0) * X ^ 4 + C (c 1) * X ^ 5 = 0 :=
      (IsFractionRing.injective (ZMod 7)[X] (RatFunc (ZMod 7))) (by simpa using hpoly)
    intro i; fin_cases i
    · simpa using congrArg (fun p : (ZMod 7)[X] ↦ p.coeff 4) hp0
    · simpa using congrArg (fun p : (ZMod 7)[X] ↦ p.coeff 5) hp0
  have hsp : Submodule.span (ZMod 7) (Set.range v) = errataComplZ2 := by
    rw [errataComplZ2]; congr 1; ext x
    simp only [Set.mem_range, Fin.exists_fin_two, v, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]
  rw [← hsp, finrank_span_eq_card hli, Fintype.card_fin]

theorem errataComplZ2_isAmbientSplitting :
    IsAmbientSplitting errataPlace errataDivisorF errataDivisorG errataDivisorG' 2
      errataComplZ2 := by
  have hdeg3 : (errataDivisorF + 2 • errataDivisorG).degree < Fintype.card (Fin 6) := by
    rw [errataDivisorF_add_two_G, degree_zsmul, degree_ofPoint, Place.degree_infty,
      Fintype.card_fin]
    norm_num
  have hdisj1 := disjoint_riemannRochSpace_of_degree_lt (IsFunctionField.ratFunc (ZMod 7))
    errataPlace_injective degree_errataPlace coeff_errataDivisorG coeff_errataDivisorG'
    errataDivisorG_le_G' hdeg3
  have hdisj2 : Disjoint (riemannRochSpace (errataDivisorF + 2 • errataDivisorG) ⊔
      riemannRochSpace (errataDivisorF + 2 • errataDivisorG' - goppaEvalDivisor errataPlace))
      errataComplZ2 := by
    rw [Submodule.disjoint_def]; intro z hzS hzZ
    obtain ⟨g, hg, h, hh, hgh⟩ := Submodule.mem_sup.mp hzS
    have hle35 : riemannRochSpace (errataDivisorF + 2 • errataDivisorG) ≤
        riemannRochSpace (((5 : ℕ) : ℤ) • WeilDivisor.ofPoint (Place.infty (ZMod 7))) := by
      rw [errataDivisorF_add_two_G]
      exact riemannRochSpace_mono (zsmul_le_zsmul_left (WeilDivisor.ofPoint_nonneg _) (by norm_num))
    have hh5 : h ∈ riemannRochSpace (((5 : ℕ) : ℤ) • WeilDivisor.ofPoint (Place.infty (ZMod 7))) :=
      (eq_sub_of_add_eq' hgh) ▸ sub_mem (errataComplZ2_le_five hzZ) (hle35 hg)
    obtain ⟨q, hqdeg, hqh⟩ := mem_riemannRochSpace_zsmul_ofPoint_infty_iff.mp hh5
    have hh11 := riemannRochSpace_mono (sub_le_self _ (goppaEvalDivisor_nonneg errataPlace)) hh
    have hev0 := (goppaEvalLinearMap_eq_zero_iff errataPlace_injective degree_errataPlace
      coeff_errataDivisorF_add_two_G' ⟨h, hh11⟩).mpr hh
    have hq_roots : ∀ j : Fin 6, q.eval (errataPoints j) = 0 := fun j ↦ by
      have hj := congrFun hev0 j
      rw [goppaEval_eq_eval errataPoints degree_errataPlace errataPlace_eq_adic
        coeff_errataDivisorF_add_two_G' hh11 q hqh.symm j, Pi.zero_apply] at hj
      exact hj
    have hq0 : q = 0 := by
      by_contra hqne
      have hsub : (Finset.univ : Finset (Fin 6)).image errataPoints ⊆ q.roots.toFinset := by
        rintro x hx; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
        exact Multiset.mem_toFinset.mpr ((mem_roots hqne).mpr (hq_roots j))
      have hc1 : ((Finset.univ : Finset (Fin 6)).image errataPoints).card = 6 := by
        rw [Finset.card_image_of_injective _ errataPoints_injective, Finset.card_fin]
      have hc2 := (Multiset.toFinset_card_le q.roots).trans
        ((Polynomial.card_roots' q).trans (natDegree_le_of_degree_le hqdeg))
      have := Finset.card_le_card hsub; omega
    have hzg : z = g := by rw [← hgh, ← hqh, hq0, map_zero, add_zero]
    have hg3 : g ∈
        riemannRochSpace (((3 : ℕ) : ℤ) • WeilDivisor.ofPoint (Place.infty (ZMod 7))) := by
      rwa [← errataDivisorF_add_two_G]
    obtain ⟨q₃, hq₃deg, hq₃⟩ := mem_riemannRochSpace_zsmul_ofPoint_infty_iff.mp hg3
    obtain ⟨c₄, c₅, hzc⟩ := errataComplZ2_mem_elim hzZ
    have hpoly : C c₄ * X ^ 4 + C c₅ * X ^ 5 = q₃ :=
      (IsFractionRing.injective (ZMod 7)[X] (RatFunc (ZMod 7))) (by rw [← hzc, hzg, ← hq₃])
    have hc4 : c₄ = 0 := by
      have hlt4 : q₃.degree < 4 :=
        lt_of_le_of_lt hq₃deg (by decide : ((3 : ℕ) : WithBot ℕ) < 4)
      simpa [coeff_eq_zero_of_degree_lt hlt4] using congrArg (fun p : (ZMod 7)[X] ↦ p.coeff 4) hpoly
    have hc5 : c₅ = 0 := by
      have hlt5 : q₃.degree < 5 :=
        lt_of_le_of_lt hq₃deg (by decide : ((3 : ℕ) : WithBot ℕ) < 5)
      simpa [coeff_eq_zero_of_degree_lt hlt5] using congrArg (fun p : (ZMod 7)[X] ↦ p.coeff 5) hpoly
    simp [hzc, hc4, hc5]
  rw [isAmbientSplitting_def]; refine ⟨hdisj1, hdisj2, ?_⟩
  have hle_S : riemannRochSpace (errataDivisorF + 2 • errataDivisorG) ⊔
      riemannRochSpace (errataDivisorF + 2 • errataDivisorG' - goppaEvalDivisor errataPlace) ≤
      riemannRochSpace (errataDivisorF + 2 • errataDivisorG') :=
    sup_le (riemannRochSpace_mono (add_le_add_right
      (nsmul_le_nsmul_right errataDivisorG_le_G' 2) _))
      (riemannRochSpace_mono (sub_le_self _ (goppaEvalDivisor_nonneg _)))
  have hle_Z : errataComplZ2 ≤ riemannRochSpace (errataDivisorF + 2 • errataDivisorG') := by
    rw [errataDivisorF_add_two_G']
    exact errataComplZ2_le_five.trans (riemannRochSpace_mono
      (zsmul_le_zsmul_left (WeilDivisor.ofPoint_nonneg _) (by norm_num)))
  have hF := IsFunctionField.ratFunc (ZMod 7)
  have := finiteDimensional_riemannRochSpace hF (errataDivisorF + 2 • errataDivisorG')
  have := finiteDimensional_riemannRochSpace hF (errataDivisorF + 2 • errataDivisorG)
  have := finiteDimensional_riemannRochSpace hF
    (errataDivisorF + 2 • errataDivisorG' - goppaEvalDivisor errataPlace)
  have : FiniteDimensional (ZMod 7)
      ↥(riemannRochSpace (errataDivisorF + 2 • errataDivisorG) ⊔
        riemannRochSpace (errataDivisorF + 2 • errataDivisorG' - goppaEvalDivisor errataPlace)) :=
    Module.Finite.of_injective (Submodule.inclusion hle_S) (Submodule.inclusion_injective _)
  have : FiniteDimensional (ZMod 7) errataComplZ2 :=
    Module.Finite.of_injective (Submodule.inclusion hle_Z) (Submodule.inclusion_injective _)
  have hdim3 :
      Module.finrank (ZMod 7) (riemannRochSpace (errataDivisorF + 2 • errataDivisorG)) = 4 := by
    rw [errataDivisorF_add_two_G, ← Divisor.dim_def, Divisor.dim_natCast_zsmul_ofPoint_infty]
  have hdim5 : Module.finrank (ZMod 7)
      (riemannRochSpace (errataDivisorF + 2 • errataDivisorG' - goppaEvalDivisor errataPlace)) =
      6 := by
    rw [← Divisor.dim_def, Divisor.dim_ratFunc, map_sub, errataDivisorF_add_two_G',
      degree_zsmul, degree_ofPoint, Place.degree_infty,
      degree_goppaEvalDivisor degree_errataPlace, Fintype.card_fin]
    norm_num
  have hdim11 : Module.finrank (ZMod 7) (riemannRochSpace (errataDivisorF + 2 • errataDivisorG')) =
      12 := by
    rw [errataDivisorF_add_two_G', ← Divisor.dim_def, Divisor.dim_natCast_zsmul_ofPoint_infty]
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq
    (riemannRochSpace (errataDivisorF + 2 • errataDivisorG))
    (riemannRochSpace (errataDivisorF + 2 • errataDivisorG' - goppaEvalDivisor errataPlace))
  rw [hdisj1.eq_bot, finrank_bot, add_zero, hdim3, hdim5] at h1
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq
    (riemannRochSpace (errataDivisorF + 2 • errataDivisorG) ⊔
      riemannRochSpace (errataDivisorF + 2 • errataDivisorG' - goppaEvalDivisor errataPlace))
    errataComplZ2
  rw [hdisj2.eq_bot, finrank_bot, add_zero, h1, finrank_errataComplZ2] at h2
  exact Submodule.eq_of_le_of_finrank_eq (sup_le hle_S hle_Z) (by rw [h2, hdim11])

/-- **Erratum 1 (`\label{lem:dimZ>2}`, `ms.tex:829–832`)**: on `RatFunc (ZMod 7)` (`n = 6`, `g = 0`,
`G = F = 1 • P_∞`, `G' = 5 • P_∞`, `t = 1`, `i = 2`, `Z_2 = errataComplZ2`), all standing
assumptions hold (`t + 2g ≤ deg F < n`, `g - 1 ≤ deg G ≤ n`, `0 ≤ deg G`), yet
`dim Z_2 = 2 ≠ 3 = deg(D - F - G) + g - 1`, confirming `deg(D - F - 2 • G) + g - 1`. -/
theorem erratum1_dimZ_counterexample :
    ∃ (W : Divisor (ZMod 7) (RatFunc (ZMod 7))) (y c e : Fin 6 → ZMod 7),
      W.IsRiemannRochDivisor (genus (ZMod 7) (RatFunc (ZMod 7))) ∧
      errataDivisorG ≤ errataDivisorG' ∧
      (W + goppaEvalDivisor errataPlace - errataDivisorG').dim = 0 ∧
      IsReceivedWord (goppaEvalCode degree_errataPlace coeff_errataDivisorG) y c e 1 ∧
      (1 : ℤ) + 2 * (genus (ZMod 7) (RatFunc (ZMod 7)) : ℤ) ≤ errataDivisorF.degree ∧
      errataDivisorF.degree < Fintype.card (Fin 6) ∧
      (genus (ZMod 7) (RatFunc (ZMod 7)) : ℤ) - 1 ≤ errataDivisorG.degree ∧
      errataDivisorG.degree ≤ Fintype.card (Fin 6) ∧
      0 ≤ errataDivisorG.degree ∧
      (errataDivisorF + 2 • errataDivisorG).degree < Fintype.card (Fin 6) ∧
      IsAmbientSplitting errataPlace errataDivisorF errataDivisorG errataDivisorG' 2
        errataComplZ2 ∧
      (Module.finrank (ZMod 7) errataComplZ2 : ℤ) ≠
        (goppaEvalDivisor errataPlace - errataDivisorF - errataDivisorG).degree +
          (genus (ZMod 7) (RatFunc (ZMod 7)) : ℤ) - 1 ∧
      (Module.finrank (ZMod 7) errataComplZ2 : ℤ) =
        (goppaEvalDivisor errataPlace - errataDivisorF - 2 • errataDivisorG).degree +
          (genus (ZMod 7) (RatFunc (ZMod 7)) : ℤ) - 1 := by
  let W : Divisor (ZMod 7) (RatFunc (ZMod 7)) :=
    (-2 : ℤ) • WeilDivisor.ofPoint (Place.infty (ZMod 7))
  have hW : W.IsRiemannRochDivisor 0 :=
    Divisor.isRiemannRochDivisor_neg_two_zsmul_ofPoint_infty (ZMod 7)
  have hdim0 : (W + goppaEvalDivisor errataPlace - errataDivisorG').dim = 0 := by
    apply Divisor.dim_eq_zero_of_degree_neg (IsFunctionField.ratFunc (ZMod 7))
    have hdegW : W.degree = -2 := by
      simpa using hW.degree_eq (IsFunctionField.ratFunc (ZMod 7)) isIntegrallyClosedIn_ratFunc
    rw [map_sub, map_add, hdegW, degree_goppaEvalDivisor degree_errataPlace, Fintype.card_fin,
      degree_errataDivisorG']; omega
  let c : Fin 6 → ZMod 7 := fun _ ↦ 1
  let e : Fin 6 → ZMod 7 := ![1, 0, 0, 0, 0, 0]
  let y : Fin 6 → ZMod 7 := c + e
  have hc_eval : goppaEvalLinearMap degree_errataPlace coeff_errataDivisorG
      ⟨1, errata6_one_mem_G⟩ = c := by
    ext j
    rw [goppaEval_eq_eval errataPoints degree_errataPlace errataPlace_eq_adic
      coeff_errataDivisorG errata6_one_mem_G 1 (map_one _).symm j, eval_one]
  have hrec : IsReceivedWord (goppaEvalCode degree_errataPlace coeff_errataDivisorG) y c e 1 :=
    isReceivedWord_iff.mpr ⟨mem_goppaEvalCode_iff.mpr ⟨⟨1, errata6_one_mem_G⟩, hc_eval⟩,
      by decide, rfl⟩
  have hdeg2G : (errataDivisorF + 2 • errataDivisorG).degree < Fintype.card (Fin 6) := by
    rw [errataDivisorF_add_two_G, degree_zsmul, degree_ofPoint, Place.degree_infty,
      Fintype.card_fin]
    norm_num
  refine ⟨W, y, c, e, by simpa [genus_ratFunc] using hW, errataDivisorG_le_G', hdim0, hrec,
    by rw [genus_ratFunc, degree_errataDivisorF]; norm_num,
    by rw [degree_errataDivisorF, Fintype.card_fin]; norm_num,
    by rw [genus_ratFunc, degree_errataDivisorG]; norm_num,
    by rw [degree_errataDivisorG, Fintype.card_fin]; norm_num,
    by rw [degree_errataDivisorG]; norm_num, hdeg2G, errataComplZ2_isAmbientSplitting, ?_, ?_⟩
  · rw [finrank_errataComplZ2, map_sub, map_sub, degree_goppaEvalDivisor degree_errataPlace,
      Fintype.card_fin, genus_ratFunc, degree_errataDivisorF, degree_errataDivisorG]; norm_num
  · rw [finrank_errataComplZ2, map_sub, map_sub, map_nsmul,
      degree_goppaEvalDivisor degree_errataPlace, Fintype.card_fin, genus_ratFunc,
      degree_errataDivisorF, degree_errataDivisorG]; norm_num

/-- **Erratum 2b (`\label{def:Si}` vs `\label{LFDeInSi}`, non-effective divisor `G_ne`)**:
with `G_ne = 2 • P_∞ - P_6`, `G'_ne = 7 • P_∞ - P_6`, `F = 1 • P_∞`, and `t = 1` error at `P_0`,
all standing hypotheses hold (`1 ≤ t`, `t + 2g ≤ deg F < n`, `g - 1 ≤ deg G_ne ≤ n`,
`G_ne ≤ G'_ne`, `deg G_ne = 1 ≥ 0`, `(W + D - G'_ne).dim = 0`, `deg(F + 3 • G_ne) = 4 < 6`,
`fy ∈ L(G'_ne)`, `ev_P(fy) = y`), and
`L(F - D_e) ≤ S_3(F)` holds for `δ_{y^3}`, yet `X ∈ L(F - D_e)` fails `printedLocatorStepSpace`.
-/
theorem erratum2_noneffective_counterexample :
    let Q6 := Place.adicOfIrreducible (irreducible_X_sub_C (6 : ZMod 7))
    let Gne : Divisor (ZMod 7) (RatFunc (ZMod 7)) :=
      (2 : ℤ) • WeilDivisor.ofPoint (Place.infty (ZMod 7)) - WeilDivisor.ofPoint Q6
    let G'ne : Divisor (ZMod 7) (RatFunc (ZMod 7)) :=
      (7 : ℤ) • WeilDivisor.ofPoint (Place.infty (ZMod 7)) - WeilDivisor.ofPoint Q6
    ∃ (hGne : ∀ j, Gne.coeff (errataPlace j) = 0)
      (hG'ne : ∀ j, G'ne.coeff (errataPlace j) = 0)
      (fy : RatFunc (ZMod 7)) (hfy_mem : fy ∈ riemannRochSpace G'ne)
      (c e y : Fin 6 → ZMod 7),
      Gne ≤ G'ne ∧
      0 ≤ Gne.degree ∧
      (genus (ZMod 7) (RatFunc (ZMod 7)) : ℤ) - 1 ≤ Gne.degree ∧
      Gne.degree ≤ Fintype.card (Fin 6) ∧
      (1 : ℤ) + 2 * (genus (ZMod 7) (RatFunc (ZMod 7)) : ℤ) ≤ errataDivisorF.degree ∧
      errataDivisorF.degree < Fintype.card (Fin 6) ∧
      (errataDivisorF + 3 • Gne).degree < Fintype.card (Fin 6) ∧
      (∀ W : Divisor (ZMod 7) (RatFunc (ZMod 7)),
        W.IsRiemannRochDivisor 0 → (W + goppaEvalDivisor errataPlace - G'ne).dim = 0) ∧
      IsReceivedWord (goppaEvalCode degree_errataPlace hGne) y c e 1 ∧
      goppaEvalLinearMap degree_errataPlace hG'ne ⟨fy, hfy_mem⟩ = y ∧
      riemannRochSpace (errataDivisorF - errorDivisor errataPlace e) ≤
        locatorStepSpace errataPlace Gne G'ne fy 3 errataDivisorF ∧
      ¬ riemannRochSpace (errataDivisorF - errorDivisor errataPlace e) ≤
        printedLocatorStepSpace errataPlace Gne G'ne fy 3 errataDivisorF := by
  let Q6 := Place.adicOfIrreducible (irreducible_X_sub_C (6 : ZMod 7))
  let Gne : Divisor (ZMod 7) (RatFunc (ZMod 7)) :=
    (2 : ℤ) • WeilDivisor.ofPoint (Place.infty (ZMod 7)) - WeilDivisor.ofPoint Q6
  let G'ne : Divisor (ZMod 7) (RatFunc (ZMod 7)) :=
    (7 : ℤ) • WeilDivisor.ofPoint (Place.infty (ZMod 7)) - WeilDivisor.ofPoint Q6
  have hPQ6 : ∀ j : Fin 6, errataPlace j ≠ Q6 := fun j h ↦ by
    rw [errataPlace_def, ratFuncReedSolomonPlace_def] at h
    have heq := Place.adicOfIrreducible_X_sub_C_injective h
    rw [errataPoints_apply] at heq
    fin_cases j <;> exact absurd heq (by decide)
  have hGne : ∀ j, Gne.coeff (errataPlace j) = 0 := fun j ↦ by
    dsimp only [Gne]; rw [WeilDivisor.coeff_sub, errataPlace_def,
      coeff_zsmul_ofPoint_infty_ratFuncReedSolomonPlace errataPoints 2 j,
      ← errataPlace_def, WeilDivisor.coeff_ofPoint_of_ne (hPQ6 j), sub_zero]
  have hG'ne : ∀ j, G'ne.coeff (errataPlace j) = 0 := fun j ↦ by
    dsimp only [G'ne]; rw [WeilDivisor.coeff_sub, errataPlace_def,
      coeff_zsmul_ofPoint_infty_ratFuncReedSolomonPlace errataPoints 7 j,
      ← errataPlace_def, WeilDivisor.coeff_ofPoint_of_ne (hPQ6 j), sub_zero]
  have hGG' : Gne ≤ G'ne := sub_le_sub_right
    (zsmul_le_zsmul_left (WeilDivisor.ofPoint_nonneg _) (by norm_num)) _
  have hdegG : Gne.degree = 1 := by
    dsimp only [Gne]; rw [map_sub, degree_zsmul, degree_ofPoint, Place.degree_infty,
      degree_ofPoint, Place.degree_adicOfIrreducible_X_sub_C]; norm_num
  have hdeg3G : (errataDivisorF + 3 • Gne).degree < Fintype.card (Fin 6) := by
    rw [map_add, map_nsmul, degree_errataDivisorF, hdegG, Fintype.card_fin]; norm_num
  have hW0 : ∀ W : Divisor (ZMod 7) (RatFunc (ZMod 7)),
      W.IsRiemannRochDivisor 0 → (W + goppaEvalDivisor errataPlace - G'ne).dim = 0 := by
    intro W hW
    have hdegW : W.degree = -2 := by
      simpa using hW.degree_eq (IsFunctionField.ratFunc (ZMod 7)) isIntegrallyClosedIn_ratFunc
    have hdegG' : G'ne.degree = 6 := by
      dsimp only [G'ne]; rw [map_sub, degree_zsmul, degree_ofPoint, Place.degree_infty,
        degree_ofPoint, Place.degree_adicOfIrreducible_X_sub_C]; norm_num
    exact Divisor.dim_eq_zero_of_degree_neg (IsFunctionField.ratFunc (ZMod 7)) (by
      rw [map_sub, map_add, hdegW, degree_goppaEvalDivisor degree_errataPlace, Fintype.card_fin,
        hdegG']; omega)
  let restPoly : (ZMod 7)[X] := (X - C 1) * (X - C 2) * (X - C 3) * (X - C 4) * (X - C 5)
  let fePoly : (ZMod 7)[X] := (X - C 6) * restPoly
  let fc : RatFunc (ZMod 7) := RatFunc.X - RatFunc.C 6
  let fe : RatFunc (ZMod 7) := algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) fePoly
  let fy : RatFunc (ZMod 7) := fc + fe
  have hfc_poly : fc = algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) (X - C 6) := by
    simp [fc, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  have hQ6_fc : Q6.valuation fc = WithZero.exp (-1 : ℤ) := by
    rw [Q6.valuation_eq_exp_neg_ord (RatFunc.X_sub_C_ne_zero (6 : ZMod 7)),
      Place.ord_adicOfIrreducible_X_sub_C_self]
  have hQ6_ne_inf : Q6 ≠ Place.infty (ZMod 7) := Place.adicOfIrreducible_ne_infty _
  have hfc_G : fc ∈ riemannRochSpace Gne := mem_rr_sub_ofPoint
    (hfc_poly ▸ algPoly_mem_rr (n := 2) rfl (X - C 6) (by compute_degree!)) (by
      rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul,
        WeilDivisor.coeff_ofPoint_of_ne hQ6_ne_inf, WeilDivisor.coeff_ofPoint_self,
        mul_zero, zero_sub, hQ6_fc])
  have hfe_7 := algPoly_mem_rr (n := 7) rfl fePoly
    (by dsimp only [fePoly, restPoly]; compute_degree!)
  have hrest_5 := algPoly_mem_rr (n := 5) rfl restPoly
    (by dsimp only [restPoly]; compute_degree!)
  have hfe_G' : fe ∈ riemannRochSpace G'ne := mem_rr_sub_ofPoint hfe_7 (by
    rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul,
      WeilDivisor.coeff_ofPoint_of_ne hQ6_ne_inf, WeilDivisor.coeff_ofPoint_self,
      mul_zero, zero_sub, show fe = fc * algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) restPoly by
        dsimp only [fe, fePoly]; rw [map_mul, ← hfc_poly], Valuation.map_mul, hQ6_fc]
    have hq6_rest := mem_riemannRochSpace_iff.mp hrest_5 Q6
    rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hQ6_ne_inf, mul_zero,
      WithZero.exp_zero] at hq6_rest
    exact mul_le_of_le_one_right zero_le hq6_rest)
  have hfy_G' : fy ∈ riemannRochSpace G'ne := add_mem (riemannRochSpace_mono hGG' hfc_G) hfe_G'
  let c := goppaEvalLinearMap degree_errataPlace hGne ⟨fc, hfc_G⟩
  let e := goppaEvalLinearMap degree_errataPlace hG'ne ⟨fe, hfe_G'⟩
  let y := goppaEvalLinearMap degree_errataPlace hG'ne ⟨fy, hfy_G'⟩
  have he_val : e = ![6, 0, 0, 0, 0, 0] := by
    ext j; dsimp only [e]
    rw [goppaEval_eq_eval errataPoints degree_errataPlace errataPlace_eq_adic hG'ne hfe_G'
      fePoly rfl j]
    fin_cases j <;>
      (simp only [fePoly, restPoly, errataPoints_apply, eval_mul, eval_sub, eval_X, eval_C]; decide)
  have hy_eq : y = c + e := by
    change goppaEvalLinearMap degree_errataPlace hG'ne ⟨fc + fe, hfy_G'⟩ = c + e
    rw [show (⟨fc + fe, hfy_G'⟩ : riemannRochSpace G'ne) =
      ⟨fc, riemannRochSpace_mono hGG' hfc_G⟩ + ⟨fe, hfe_G'⟩ from rfl, map_add,
      goppaEval_congr_val degree_errataPlace hG'ne hGne
        ⟨fc, riemannRochSpace_mono hGG' hfc_G⟩ ⟨fc, hfc_G⟩ rfl]
  have hrec : IsReceivedWord (goppaEvalCode degree_errataPlace hGne) y c e 1 :=
    isReceivedWord_iff.mpr
      ⟨mem_goppaEvalCode_iff.mpr ⟨⟨fc, hfc_G⟩, rfl⟩, by rw [he_val]; decide, hy_eq⟩
  have htrue_le : riemannRochSpace (errataDivisorF - errorDivisor errataPlace e) ≤
      locatorStepSpace errataPlace Gne G'ne fy 3 errataDivisorF :=
    riemannRochSpace_sub_errorDivisor_le_locatorStepSpace errataPlace_injective
      degree_errataPlace errataDivisorF hG'ne hGG' (fc := ⟨fc, hfc_G⟩) (fe := ⟨fe, hfe_G'⟩)
      rfl rfl 3
  have he_errDiv : errorDivisor errataPlace e = WeilDivisor.ofPoint (errataPlace 0) := by
    rw [errorDivisor_def, he_val]
    have hfilt : (Finset.univ.filter fun i : Fin 6 ↦ (![6, 0, 0, 0, 0, 0] : Fin 6 → ZMod 7) i ≠ 0) =
        {0} := by ext i; fin_cases i <;> decide
    rw [hfilt, Finset.sum_singleton]
  have hX_mem : (RatFunc.X : RatFunc (ZMod 7)) ∈
      riemannRochSpace (errataDivisorF - errorDivisor errataPlace e) := by
    rw [he_errDiv]
    refine mem_rr_sub_ofPoint (by
      simpa [RatFunc.algebraMap_X] using
        algPoly_mem_rr (n := 1) (by rw [errataDivisorF_def]; rfl) X (by simp)) ?_
    have hP0 : errataPlace 0 = Place.adicOfIrreducible (irreducible_X_sub_C (0 : ZMod 7)) := by
      rw [errataPlace_eq_adic, errataPoints_apply]
    rw [WeilDivisor.coeff_sub, coeff_errataDivisorF, WeilDivisor.coeff_ofPoint_self, zero_sub,
      (errataPlace 0).valuation_eq_exp_neg_ord RatFunc.X_ne_zero, hP0,
      show (RatFunc.X : RatFunc (ZMod 7)) = RatFunc.X - RatFunc.C (0 : ZMod 7) by simp,
      Place.ord_adicOfIrreducible_X_sub_C_self]
  have hX_not_printed : (RatFunc.X : RatFunc (ZMod 7)) ∉
      printedLocatorStepSpace errataPlace Gne G'ne fy 3 errataDivisorF := by
    intro hmem
    have hval := mem_riemannRochSpace_iff.mp (riemannRochSpace_sup_le_sup (errataDivisorF + 3 • Gne)
      (errataDivisorF + 3 • G'ne - goppaEvalDivisor errataPlace)
      (mem_printedLocatorStepSpace_iff.mp hmem).2) Q6
    have hc1 : (errataDivisorF + 3 • Gne).coeff Q6 = -3 := by
      dsimp only [Gne]; rw [WeilDivisor.coeff_add, errataDivisorF_def, WeilDivisor.coeff_zsmul,
        WeilDivisor.coeff_ofPoint_of_ne hQ6_ne_inf, mul_zero, zero_add, WeilDivisor.coeff_nsmul,
        WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hQ6_ne_inf,
        WeilDivisor.coeff_ofPoint_self]; norm_num
    have hc2 : (errataDivisorF + 3 • G'ne - goppaEvalDivisor errataPlace).coeff Q6 = -3 := by
      dsimp only [G'ne]; rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_add, errataDivisorF_def,
        WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hQ6_ne_inf, mul_zero, zero_add,
        WeilDivisor.coeff_nsmul, WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul,
        WeilDivisor.coeff_ofPoint_of_ne hQ6_ne_inf, WeilDivisor.coeff_ofPoint_self,
        coeff_goppaEvalDivisor_of_forall_ne fun j ↦ (hPQ6 j).symm]; norm_num
    have hcoeff_top : ((errataDivisorF + 3 • Gne) ⊔
        (errataDivisorF + 3 • G'ne - goppaEvalDivisor errataPlace)).coeff Q6 = -3 := by
      change max ((errataDivisorF + 3 • Gne).coeff Q6)
        ((errataDivisorF + 3 • G'ne - goppaEvalDivisor errataPlace).coeff Q6) = -3
      rw [hc1, hc2, max_self]
    have h1rest_mem : algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) (1 + restPoly) ∈ Q6.integers :=
      Q6.algebraMap_polynomial_mem_integers (Place.X_mem_integers_adicOfIrreducible _)
        RatFunc.algebraMap_X.symm (1 + restPoly)
    have h1rest_eval : Q6.evalAtRational (Place.degree_adicOfIrreducible_X_sub_C 6)
        ⟨algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) (1 + restPoly), h1rest_mem⟩ ≠ 0 := by
      rw [Place.evalAtRational_algebraMap_polynomial_adicOfIrreducible_X_sub_C]
      simp only [restPoly, eval_add, eval_one, eval_mul, eval_sub, eval_X, eval_C]; decide
    have h1rest_val :
        Q6.valuation (algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) (1 + restPoly)) = 1 :=
      le_antisymm (Q6.mem_integers_iff.mp h1rest_mem) (not_lt.mp (by
        rwa [← Q6.evalAtRational_eq_zero_iff_valuation_lt_one
          (Place.degree_adicOfIrreducible_X_sub_C 6) ⟨_, h1rest_mem⟩]))
    have hX_val : Q6.valuation (RatFunc.X : RatFunc (ZMod 7)) = 1 := by
      have hne0 : Q6 ≠ Place.adicOfIrreducible (irreducible_X_sub_C (0 : ZMod 7)) :=
        fun h ↦ absurd (Place.adicOfIrreducible_X_sub_C_injective h) (by decide)
      simpa using valuation_X_sub_C_eq_one hQ6_ne_inf 0 hne0
    have hfy_fac : fy = fc * algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) (1 + restPoly) := by
      dsimp only [fy, fe, fePoly]; rw [map_add, map_mul, map_one, ← hfc_poly]; ring
    rw [hcoeff_top, Valuation.map_mul, Valuation.map_pow, hX_val, one_mul, hfy_fac,
      Valuation.map_mul, hQ6_fc, h1rest_val, mul_one, ← WithZero.exp_nsmul, nsmul_eq_mul,
      WithZero.exp_le_exp] at hval
    omega
  exact ⟨hGne, hG'ne, fy, hfy_G', c, e, y, hGG', by rw [hdegG]; omega,
    by rw [genus_ratFunc, hdegG]; norm_num, by rw [hdegG, Fintype.card_fin]; norm_num,
    by rw [genus_ratFunc, degree_errataDivisorF]; norm_num,
    by rw [degree_errataDivisorF, Fintype.card_fin]; norm_num,
    hdeg3G, hW0, hrec, rfl, htrue_le, fun hle ↦ hX_not_printed (hle hX_mem)⟩

end ConcreteSetup6

end Papers.arxiv_2103_11188
