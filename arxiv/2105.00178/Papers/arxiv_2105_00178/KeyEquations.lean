module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sven Puchinger, Johan Rosenkilde, Grigory
   Solomatov, "Improved Power Decoding of Algebraic Geometry Codes", arXiv:2105.00178 (v2),
   https://arxiv.org/abs/2105.00178. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.FunctionField.GoppaCode

import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree
import TauCeti.FieldTheory.FunctionField.Place.ConstantField

/-!
# Pointed Algebraic-Geometry Codes, Interpolators, Error Locators, and Key Equations

This module formalizes Sections 2 and 3 of Puchinger, Rosenkilde, and Solomatov,
*Improved Power Decoding of Algebraic Geometry Codes* (`arXiv:2105.00178v2`), under standard Lean
axioms:

- **Pointed AG evaluation codes (`PointedGoppaCode`)**: a function field `F / k`, `n` distinct
  rational evaluation places `P_1, …, P_n`, a distinguished rational place `P_∞` disjoint from
  `{P_1, …, P_n}`, and a divisor `G` whose support is disjoint from `D = ∑ i, P_i`, together
  with the functional evaluation code `C_L(D, G)`, designed minimum distance `n - deg G`, and
  decoding problem predicate `IsDecodingSolution`.
- **Received-word interpolators (`IsInterpolator`)**: existence of an interpolator `R` of
  degree `ρ ≤ n - γ + 2g - 1` whenever `r ≠ 0 ∨ 1 ≤ g`, and existence of a nonnegative-degree
  interpolator `0 ≤ ρ ≤ max 0 (n - γ + 2g)` for every received word `r : Fin n → k`.
- **Error locators (`IsErrorLocator`)**: existence of a multiplicity-`s` error locator `Λ` of
  degree `λ' ≤ λ_s` whenever `λ_s ≥ s |E| + g`, and nonexistence below `s |E|`.
- **Key equations (`key_equations`)**: the divisors `V_t`, `Q_t`, `W_j`, membership bounds for
  `Λ f^t` and `Λ (f - R)^j R^(t - j)`, and the Gao-style key equations for power decoding with
  multiplicity.

## Main declarations

- `Papers.arxiv_2105_00178.PointedGoppaCode`,
  `Papers.arxiv_2105_00178.PointedGoppaCode.evalDivisor`,
  `Papers.arxiv_2105_00178.PointedGoppaCode.evalAt`,
  `Papers.arxiv_2105_00178.PointedGoppaCode.evalWord`,
  `Papers.arxiv_2105_00178.PointedGoppaCode.evalLinearMap`,
  `Papers.arxiv_2105_00178.PointedGoppaCode.evalCode`,
  `Papers.arxiv_2105_00178.PointedGoppaCode.finrank_evalCode`,
  `Papers.arxiv_2105_00178.PointedGoppaCode.finrank_evalCode_of_degree_lt`,
  `Papers.arxiv_2105_00178.PointedGoppaCode.designedMinDist`,
  `Papers.arxiv_2105_00178.PointedGoppaCode.IsDecodingSolution`:
  pointed AG evaluation codes and the decoding problem.
- `Papers.arxiv_2105_00178.PointedGoppaCode.IsInterpolator`,
  `Papers.arxiv_2105_00178.PointedGoppaCode.gamma_add_rho_nonneg_of_isInterpolator`,
  `Papers.arxiv_2105_00178.PointedGoppaCode.exists_isInterpolator`,
  `Papers.arxiv_2105_00178.PointedGoppaCode.exists_isInterpolator_nonneg`:
  received-word interpolators and existence bounds.
- `Papers.arxiv_2105_00178.errorPositions`,
  `Papers.arxiv_2105_00178.PointedGoppaCode.errorDivisor`,
  `Papers.arxiv_2105_00178.PointedGoppaCode.IsErrorLocator`,
  `Papers.arxiv_2105_00178.PointedGoppaCode.exists_isErrorLocator`,
  `Papers.arxiv_2105_00178.PointedGoppaCode.not_isErrorLocator_of_lt`:
  error locators of multiplicity `s` and degree bounds.
- `Papers.arxiv_2105_00178.PointedGoppaCode.vDivisor`,
  `Papers.arxiv_2105_00178.PointedGoppaCode.qDivisor`,
  `Papers.arxiv_2105_00178.PointedGoppaCode.wDivisor`,
  `Papers.arxiv_2105_00178.PointedGoppaCode.sub_interpolator_mem_riemannRochSpace`,
  `Papers.arxiv_2105_00178.PointedGoppaCode.mul_pow_mem_vDivisor`,
  `Papers.arxiv_2105_00178.PointedGoppaCode.mul_sub_pow_mul_pow_mem`,
  `Papers.arxiv_2105_00178.PointedGoppaCode.key_equations`:
  auxiliary divisors, section memberships, and the key equations.

## Source correspondence

- `power-decoding-ag.tex` (`arXiv:2105.00178v2`):
  - Section 2 (`Problem 2.1`, `power-decoding-ag.tex:77-106`): `PointedGoppaCode`, `evalDivisor`,
    `evalLinearMap`, `evalCode`, `finrank_evalCode`, `finrank_evalCode_of_degree_lt`,
    `designedMinDist`, `sub_gamma_le_hammingMinDist`, `IsDecodingSolution`.
  - Section 3 (`Definition 3.1`, `Lemma 3.2`, `power-decoding-ag.tex:117-156`): `IsInterpolator`,
    `exists_isInterpolator`, `exists_isInterpolator_nonneg`, `errorPositions`, `errorDivisor`,
    `IsErrorLocator` (`Definition 3.3`, `power-decoding-ag.tex:158-166`), `exists_isErrorLocator`
    (`Lemma 3.4`, `power-decoding-ag.tex:168-171`), `not_isErrorLocator_of_lt` (`Lemma 3.4`,
    `power-decoding-ag.tex:168-171`), `vDivisor`, `qDivisor`, `wDivisor`, `mul_pow_mem_vDivisor`
    (`Lemma 3.5`, `power-decoding-ag.tex:194-211`), `mul_sub_pow_mul_pow_mem` (`Lemma 3.5`,
    `power-decoding-ag.tex:194-211`), `key_equations` (`Theorem 3.6`, `Eq. (1)`,
    `power-decoding-ag.tex:247-261`).

## Formalization Notes

- Section 2 (`power-decoding-ag.tex:96`) states `k = ℓ(G)` without `γ < n`; `finrank_evalCode` gives
  the unconditional formula `ℓ(G) - ℓ(G - D)` and `finrank_evalCode_of_degree_lt` gives `ℓ(G)`
  under `γ < n`.
- Section 3 interpolator existence (`Lemma 3.2`, `power-decoding-ag.tex:128-130`,
  `exists_isInterpolator`) requires `r ≠ 0 ∨ 1 ≤ g` when `g = 0` and `r = 0`, and `Lemma 3.5` /
  `Theorem 3.6` (`power-decoding-ag.tex:194-261`, `sub_interpolator_mem_riemannRochSpace`,
  `mul_sub_pow_mul_pow_mem`, `key_equations`) require `0 ≤ ρ` (see `README.md#formalization-notes`).
-/

public section

open scoped WithZero
open TauCeti.AlgebraicGeometry

namespace Papers.arxiv_2105_00178

/-! ### Private divisor and valuation helpers -/

private lemma zsmul_nonneg_of_nonneg {k F : Type*} [Field k] [Field F] [Algebra k F]
    {a : ℤ} (ha : 0 ≤ a) {D : TauCeti.Divisor k F} (hD : 0 ≤ D) : 0 ≤ a • D :=
  WeilDivisor.le_iff.mpr fun P ↦ by
    rw [WeilDivisor.coeff_zero, WeilDivisor.coeff_zsmul]
    exact mul_nonneg ha (WeilDivisor.coeff_le_coeff hD P)

private lemma zsmul_le_zsmul_of_nonneg_right {k F : Type*} [Field k] [Field F] [Algebra k F]
    {a b : ℤ} (hab : a ≤ b) {D : TauCeti.Divisor k F} (hD : 0 ≤ D) : a • D ≤ b • D :=
  WeilDivisor.le_iff.mpr fun P ↦ by
    rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_zsmul]
    exact mul_le_mul_of_nonneg_right hab (WeilDivisor.coeff_le_coeff hD P)

private lemma valuation_le_exp_neg_one_of_lt_one {k F : Type*} [Field k] [Field F] [Algebra k F]
    {Q : TauCeti.Place k F} {x : F} (hlt : Q.valuation x < 1) :
    Q.valuation x ≤ WithZero.exp (-1 : ℤ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hpos := (Q.valuation_lt_one_iff_ord_pos hx).mp hlt
    rw [Q.valuation_eq_exp_neg_ord hx, WithZero.exp_le_exp]
    omega

private lemma mem_riemannRochSpace_exact_pole_at {k F : Type*} [Field k] [Field F] [Algebra k F]
    {A : TauCeti.Divisor k F} {P : TauCeti.Place k F} {x : F} (hx0 : x ≠ 0)
    (hx : x ∈ TauCeti.riemannRochSpace A) :
    let m : ℤ := -A.coeff P - P.ord x
    x ∈ TauCeti.riemannRochSpace (A + m • WeilDivisor.ofPoint P) ∧
      x ∉ TauCeti.riemannRochSpace (A + (m - 1) • WeilDivisor.ofPoint P) := by
  intro m
  refine ⟨(TauCeti.mem_riemannRochSpace_iff_neg_le_ord hx0).mpr fun Q ↦ ?_, fun hmem ↦ ?_⟩
  · rcases eq_or_ne Q P with rfl | hQP
    · simp [m]
    · rw [WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul,
        WeilDivisor.coeff_ofPoint_of_ne hQP, mul_zero, add_zero]
      exact (TauCeti.mem_riemannRochSpace_iff_neg_le_ord hx0).mp hx Q
  · have hP := (TauCeti.mem_riemannRochSpace_iff_neg_le_ord hx0).mp hmem P
    simp only [WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul,
      WeilDivisor.coeff_ofPoint_self, mul_one, m] at hP
    omega

/-! ### Section 2: Pointed AG evaluation codes and the decoding problem -/

/-- A **pointed algebraic-geometry evaluation code** over `F / k`: `n` distinct rational places
`P_0, …, P_{n-1}`, a distinguished rational place `P_∞` disjoint from `{P_0, …, P_{n-1}}`,
and a divisor `G` whose support is disjoint from `D = ∑ i, P_i`. -/
@[ext]
structure PointedGoppaCode (k F : Type*) [Field k] [Field F] [Algebra k F] (n : ℕ) where
  /-- `F / k` is an algebraic function field in one variable. -/
  isFunctionField : TauCeti.IsFunctionField k F
  /-- Family of `n` rational evaluation places. -/
  places : Fin n → TauCeti.Place k F
  /-- The evaluation places are pairwise distinct. -/
  places_injective : Function.Injective places
  /-- Each evaluation place has degree `1`. -/
  places_degree_eq_one : ∀ i, (places i).degree = 1
  /-- Distinguished rational place `P_∞` used to bound pole orders. -/
  inftyPlace : TauCeti.Place k F
  /-- The distinguished place `P_∞` has degree `1`. -/
  inftyPlace_degree_eq_one : inftyPlace.degree = 1
  /-- The evaluation places are distinct from `P_∞`. -/
  places_ne_inftyPlace : ∀ i, places i ≠ inftyPlace
  /-- Divisor `G` defining the message space `L(G)`. -/
  divisorG : TauCeti.Divisor k F
  /-- The supports of `G` and `D = ∑ i, P_i` are disjoint. -/
  disjoint_support : Disjoint divisorG.support (TauCeti.Divisor.goppaEvalDivisor places).support

namespace PointedGoppaCode

section Basics

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {n : ℕ}

/-- The evaluation divisor `D = ∑ i : Fin n, P_i`. -/
noncomputable def evalDivisor (C : PointedGoppaCode k F n) : TauCeti.Divisor k F :=
  TauCeti.Divisor.goppaEvalDivisor C.places

/-- Definitional formula for `PointedGoppaCode.evalDivisor`. -/
theorem evalDivisor_def (C : PointedGoppaCode k F n) :
    C.evalDivisor = TauCeti.Divisor.goppaEvalDivisor C.places := by rfl

/-- The evaluation divisor `D` is effective (`0 ≤ D`). -/
@[simp]
theorem evalDivisor_nonneg (C : PointedGoppaCode k F n) : 0 ≤ C.evalDivisor :=
  TauCeti.Divisor.goppaEvalDivisor_nonneg C.places

/-- The coefficient of `C.evalDivisor` at `C.places i` is `1`. -/
@[simp]
theorem coeff_evalDivisor_apply (C : PointedGoppaCode k F n) (i : Fin n) :
    C.evalDivisor.coeff (C.places i) = 1 :=
  TauCeti.Divisor.coeff_goppaEvalDivisor_apply C.places_injective i

/-- The coefficient of `C.evalDivisor` at `C.inftyPlace` is `0`. -/
@[simp]
theorem coeff_evalDivisor_inftyPlace (C : PointedGoppaCode k F n) :
    C.evalDivisor.coeff C.inftyPlace = 0 :=
  TauCeti.Divisor.coeff_goppaEvalDivisor_of_forall_ne fun i ↦ (C.places_ne_inftyPlace i).symm

/-- Outside `{C.places i | i : Fin n}`, `C.evalDivisor` has coefficient `0`. -/
theorem coeff_evalDivisor_of_forall_ne (C : PointedGoppaCode k F n) {Q : TauCeti.Place k F}
    (hQ : ∀ i, Q ≠ C.places i) : C.evalDivisor.coeff Q = 0 := by
  rw [C.evalDivisor_def]
  exact TauCeti.Divisor.coeff_goppaEvalDivisor_of_forall_ne hQ

/-- The degree of `C.evalDivisor` is `n`. -/
@[simp]
theorem degree_evalDivisor (C : PointedGoppaCode k F n) :
    TauCeti.Divisor.degree C.evalDivisor = n := by
  rw [evalDivisor_def, TauCeti.Divisor.degree_goppaEvalDivisor C.places_degree_eq_one,
    Fintype.card_fin]

/-- Since `F / k` admits a rational place `P_∞`, `k` is algebraically closed in `F`. -/
theorem isIntegrallyClosedIn (C : PointedGoppaCode k F n) : IsIntegrallyClosedIn k F :=
  C.inftyPlace.isIntegrallyClosedIn_of_degree_eq_one C.inftyPlace_degree_eq_one

/-- Since `G` and `D` have disjoint supports, `G` has coefficient `0` at each `P_i`. -/
@[simp]
theorem coeff_divisorG_eq_zero (C : PointedGoppaCode k F n) (i : Fin n) :
    C.divisorG.coeff (C.places i) = 0 := by
  have hiD : C.places i ∈ (TauCeti.Divisor.goppaEvalDivisor C.places).support :=
    TauCeti.Divisor.mem_support_goppaEvalDivisor.mpr ⟨i, rfl⟩
  have hiG : C.places i ∉ C.divisorG.support :=
    Finset.disjoint_right.mp C.disjoint_support hiD
  rw [WeilDivisor.coeff]
  simpa [WeilDivisor.mem_support_iff] using hiG

/-- The genus `g` of the function field `F / k`. -/
noncomputable def genus (_C : PointedGoppaCode k F n) : ℕ := TauCeti.genus k F

/-- Definitional formula for `PointedGoppaCode.genus`. -/
theorem genus_def (C : PointedGoppaCode k F n) : C.genus = TauCeti.genus k F := by rfl

/-- The degree `γ = deg G` of the divisor `G`. -/
noncomputable def gamma (C : PointedGoppaCode k F n) : ℤ := TauCeti.Divisor.degree C.divisorG

/-- Definitional formula for `PointedGoppaCode.gamma`. -/
theorem gamma_def (C : PointedGoppaCode k F n) :
    C.gamma = TauCeti.Divisor.degree C.divisorG := by rfl

/-- Evaluate a section `h ∈ L(A)` at the rational place `P_i` whenever `A(P_i) = 0`. -/
noncomputable def evalAt (C : PointedGoppaCode k F n) {A : TauCeti.Divisor k F} {i : Fin n}
    (hA : A.coeff (C.places i) = 0) {h : F} (hh : h ∈ TauCeti.riemannRochSpace A) : k :=
  (C.places i).evalAtRational (C.places_degree_eq_one i)
    ⟨h, TauCeti.Divisor.mem_integers_of_mem_riemannRochSpace hA hh⟩

/-- Definitional formula for `PointedGoppaCode.evalAt`. -/
theorem evalAt_def (C : PointedGoppaCode k F n) {A : TauCeti.Divisor k F} {i : Fin n}
    (hA : A.coeff (C.places i) = 0) {h : F} (hh : h ∈ TauCeti.riemannRochSpace A) :
    C.evalAt hA hh = (C.places i).evalAtRational (C.places_degree_eq_one i)
      ⟨h, TauCeti.Divisor.mem_integers_of_mem_riemannRochSpace hA hh⟩ := by rfl

/-- Totalized coordinatewise evaluation map `F → (Fin n → k)` at `P_0, …, P_{n-1}`, returning
`0` outside `𝒪_{P_i}` and agreeing with `evalAt` on any `L(A)` with `A(P_i) = 0`. -/
noncomputable def evalWord (C : PointedGoppaCode k F n) (f : F) : Fin n → k :=
  fun i ↦ by
    classical
    exact if hf : f ∈ (C.places i).integers then
      (C.places i).evalAtRational (C.places_degree_eq_one i) ⟨f, hf⟩ else 0

/-- Evaluating `f ∈ 𝒪_{P_i}` via `C.evalWord` computes `evalAtRational`. -/
@[simp]
theorem evalWord_apply_of_mem_integers (C : PointedGoppaCode k F n) {f : F} {i : Fin n}
    (hf : f ∈ (C.places i).integers) :
    C.evalWord f i = (C.places i).evalAtRational (C.places_degree_eq_one i) ⟨f, hf⟩ := by
  classical
  change (if h : f ∈ (C.places i).integers then
    (C.places i).evalAtRational (C.places_degree_eq_one i) ⟨f, h⟩ else 0) = _
  split_ifs
  rfl

/-- On any `h ∈ L(A)` with `A(P_i) = 0`, `C.evalWord h i` agrees with `C.evalAt hA hh`. -/
theorem evalWord_apply_of_mem_riemannRochSpace (C : PointedGoppaCode k F n)
    {A : TauCeti.Divisor k F} {i : Fin n} (hA : A.coeff (C.places i) = 0)
    {h : F} (hh : h ∈ TauCeti.riemannRochSpace A) :
    C.evalWord h i = C.evalAt hA hh := by
  have hint : h ∈ (C.places i).integers :=
    TauCeti.Divisor.mem_integers_of_mem_riemannRochSpace hA hh
  rw [C.evalWord_apply_of_mem_integers hint, C.evalAt_def]

/-- `C.evalWord` is additive on sections regular at `P_i`. -/
theorem evalWord_add_apply (C : PointedGoppaCode k F n) {f g : F} {i : Fin n}
    (hf : f ∈ (C.places i).integers) (hg : g ∈ (C.places i).integers) :
    C.evalWord (f + g) i = C.evalWord f i + C.evalWord g i := by
  have hfg : f + g ∈ (C.places i).integers := add_mem hf hg
  have hsub : (⟨f + g, hfg⟩ : (C.places i).integers) = ⟨f, hf⟩ + ⟨g, hg⟩ := rfl
  rw [C.evalWord_apply_of_mem_integers hfg, C.evalWord_apply_of_mem_integers hf,
    C.evalWord_apply_of_mem_integers hg, hsub, map_add]

/-- `C.evalWord` preserves subtraction on sections regular at `P_i`. -/
theorem evalWord_sub_apply (C : PointedGoppaCode k F n) {f g : F} {i : Fin n}
    (hf : f ∈ (C.places i).integers) (hg : g ∈ (C.places i).integers) :
    C.evalWord (f - g) i = C.evalWord f i - C.evalWord g i := by
  have hfg : f - g ∈ (C.places i).integers := sub_mem hf hg
  have hsub : (⟨f - g, hfg⟩ : (C.places i).integers) = ⟨f, hf⟩ - ⟨g, hg⟩ := rfl
  rw [C.evalWord_apply_of_mem_integers hfg, C.evalWord_apply_of_mem_integers hf,
    C.evalWord_apply_of_mem_integers hg, hsub, map_sub]

/-- `C.evalWord` scales linearly on sections regular at `P_i`. -/
theorem evalWord_smul_apply (C : PointedGoppaCode k F n) (c : k) {f : F} {i : Fin n}
    (hf : f ∈ (C.places i).integers) :
    C.evalWord (c • f) i = c * C.evalWord f i := by
  have hcf : c • f ∈ (C.places i).integers := by
    rw [Algebra.smul_def]
    exact mul_mem ((C.places i).algebraMap_mem_integers c) hf
  have hsub : (⟨c • f, hcf⟩ : (C.places i).integers) = c • ⟨f, hf⟩ :=
    Subtype.ext (by simp [Algebra.smul_def])
  rw [C.evalWord_apply_of_mem_integers hcf, C.evalWord_apply_of_mem_integers hf, hsub,
    AlgHom.map_smul_of_tower, smul_eq_mul]

/-- Evaluating `0 : F` yields the zero word. -/
@[simp]
theorem evalWord_zero (C : PointedGoppaCode k F n) : C.evalWord 0 = 0 := by
  ext i
  rw [C.evalWord_apply_of_mem_integers (C.places i).integers.zero_mem, Pi.zero_apply]
  exact map_zero _

/-- The `k`-linear Goppa evaluation map `L(G) →ₗ[k] (Fin n → k)`. -/
noncomputable def evalLinearMap (C : PointedGoppaCode k F n) :
    TauCeti.riemannRochSpace C.divisorG →ₗ[k] (Fin n → k) :=
  TauCeti.Divisor.goppaEvalLinearMap C.places_degree_eq_one C.coeff_divisorG_eq_zero

/-- Definitional formula for `PointedGoppaCode.evalLinearMap`. -/
theorem evalLinearMap_def (C : PointedGoppaCode k F n) :
    C.evalLinearMap =
      TauCeti.Divisor.goppaEvalLinearMap C.places_degree_eq_one C.coeff_divisorG_eq_zero := by rfl

/-- `C.evalLinearMap f` agrees with `C.evalWord f.1`. -/
@[simp, grind =]
theorem evalLinearMap_apply (C : PointedGoppaCode k F n)
    (f : TauCeti.riemannRochSpace C.divisorG) :
    C.evalLinearMap f = C.evalWord f.1 := by
  ext i
  rw [evalLinearMap_def, TauCeti.Divisor.goppaEvalLinearMap_apply,
    C.evalWord_apply_of_mem_riemannRochSpace (C.coeff_divisorG_eq_zero i) f.2, C.evalAt_def]

/-- The pointed AG evaluation code `C_L(D, G) : TauCeti.LinearCode k (Fin n)`. -/
noncomputable def evalCode (C : PointedGoppaCode k F n) : TauCeti.LinearCode k (Fin n) :=
  TauCeti.Divisor.goppaEvalCode C.places_degree_eq_one C.coeff_divisorG_eq_zero

/-- Definitional formula for `PointedGoppaCode.evalCode`. -/
theorem evalCode_def (C : PointedGoppaCode k F n) :
    C.evalCode =
      TauCeti.Divisor.goppaEvalCode C.places_degree_eq_one C.coeff_divisorG_eq_zero := by rfl

/-- Membership in `C.evalCode` is existence of `f ∈ L(G)` with `C.evalWord f = c`. -/
@[simp, grind =]
theorem mem_evalCode_iff (C : PointedGoppaCode k F n) {c : Fin n → k} :
    c ∈ C.evalCode ↔ ∃ f ∈ TauCeti.riemannRochSpace C.divisorG, C.evalWord f = c := by
  rw [evalCode_def, TauCeti.Divisor.mem_goppaEvalCode_iff]
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨f.1, f.2, (C.evalLinearMap_apply f).symm⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨⟨f, hf⟩, C.evalLinearMap_apply ⟨f, hf⟩⟩

/-- The designed minimum distance `d* = n - deg G` of `C`. -/
noncomputable def designedMinDist (C : PointedGoppaCode k F n) : ℤ := (n : ℤ) - C.gamma

/-- Definitional formula for `PointedGoppaCode.designedMinDist`. -/
theorem designedMinDist_def (C : PointedGoppaCode k F n) :
    C.designedMinDist = (n : ℤ) - C.gamma := by rfl

/-- Exact dimension formula `dim_k C_L(D, G) = ℓ(G) - ℓ(G - D)`. -/
theorem finrank_evalCode (C : PointedGoppaCode k F n) :
    Module.finrank k C.evalCode = C.divisorG.dim - (C.divisorG - C.evalDivisor).dim := by
  rw [evalCode_def, evalDivisor_def]
  exact TauCeti.Divisor.finrank_goppaEvalCode C.isFunctionField C.places_injective
    C.places_degree_eq_one C.coeff_divisorG_eq_zero

/-- When `deg G < n`, the code dimension equals `ℓ(G)`. -/
theorem finrank_evalCode_of_degree_lt (C : PointedGoppaCode k F n) (hdeg : C.gamma < n) :
    Module.finrank k C.evalCode = C.divisorG.dim := by
  rw [evalCode_def]
  exact TauCeti.Divisor.finrank_goppaEvalCode_of_degree_lt C.isFunctionField C.places_injective
    C.places_degree_eq_one C.coeff_divisorG_eq_zero (by simpa [gamma_def] using hdeg)

/-- When `C.evalCode ≠ ⊥`, the minimum Hamming distance is at least `n - deg G`. -/
theorem sub_gamma_le_hammingMinDist (C : PointedGoppaCode k F n) [DecidableEq k]
    (hne : C.evalCode ≠ ⊥) :
    C.designedMinDist ≤ (Set.hammingMinDist (C.evalCode : Set (Fin n → k)) : ℤ) := by
  simpa [designedMinDist_def, gamma_def, evalCode_def] using
    TauCeti.Divisor.sub_degree_le_hammingMinDist_goppaEvalCode C.isFunctionField
      C.places_injective C.places_degree_eq_one C.coeff_divisorG_eq_zero
      (by simpa [evalCode_def] using hne)

/-- `(f, e)` is a decoding solution for received word `r` when `f ∈ L(G)` and
`r = C.evalWord f + e`. -/
def IsDecodingSolution (C : PointedGoppaCode k F n) (r : Fin n → k) (f : F)
    (e : Fin n → k) : Prop :=
  f ∈ TauCeti.riemannRochSpace C.divisorG ∧ r = C.evalWord f + e

/-- Definitional characterization of `PointedGoppaCode.IsDecodingSolution`. -/
theorem isDecodingSolution_def (C : PointedGoppaCode k F n) (r : Fin n → k) (f : F)
    (e : Fin n → k) :
    C.IsDecodingSolution r f e ↔
      f ∈ TauCeti.riemannRochSpace C.divisorG ∧ r = C.evalWord f + e :=
  by rfl

end Basics

/-! ### Section 3: Received-word interpolators -/

section Interpolator

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {n : ℕ}
variable (C : PointedGoppaCode k F n)

/-- `R : F` is an `r`-interpolator of degree `ρ : ℤ` if `R ∈ L(G + ρ P_∞) \ L(G + (ρ - 1) P_∞)`
and `R(P_i) = r_i` for every `i : Fin n`. -/
def IsInterpolator (r : Fin n → k) (ρ : ℤ) (R : F) : Prop :=
  R ∈ TauCeti.riemannRochSpace (C.divisorG + ρ • WeilDivisor.ofPoint C.inftyPlace) ∧
    R ∉ TauCeti.riemannRochSpace (C.divisorG + (ρ - 1) • WeilDivisor.ofPoint C.inftyPlace) ∧
    ∀ i : Fin n, C.evalWord R i = r i

/-- Definitional characterization of `PointedGoppaCode.IsInterpolator`. -/
theorem isInterpolator_def (r : Fin n → k) (ρ : ℤ) (R : F) :
    C.IsInterpolator r ρ R ↔
      R ∈ TauCeti.riemannRochSpace (C.divisorG + ρ • WeilDivisor.ofPoint C.inftyPlace) ∧
        R ∉ TauCeti.riemannRochSpace
          (C.divisorG + (ρ - 1) • WeilDivisor.ofPoint C.inftyPlace) ∧
        ∀ i : Fin n, C.evalWord R i = r i :=
  (Iff.rfl)

/-- Every `r`-interpolator is nonzero. -/
theorem isInterpolator_ne_zero {r : Fin n → k} {ρ : ℤ} {R : F}
    (hR : C.IsInterpolator r ρ R) : R ≠ 0 := by
  rintro rfl
  exact hR.2.1 (Submodule.zero_mem _)

/-- Every `r`-interpolator of degree `ρ` forces `0 ≤ γ + ρ` (since `L(G + ρ P_∞)` contains the
nonzero function `R`). -/
theorem gamma_add_rho_nonneg_of_isInterpolator {r : Fin n → k} {ρ : ℤ} {R : F}
    (hR : C.IsInterpolator r ρ R) : 0 ≤ C.gamma + ρ := by
  by_contra hneg
  push Not at hneg
  have hdeg : TauCeti.Divisor.degree (C.divisorG + ρ • WeilDivisor.ofPoint C.inftyPlace) < 0 := by
    rw [TauCeti.Divisor.degree_add, TauCeti.Divisor.degree_zsmul, TauCeti.Divisor.degree_ofPoint,
      C.inftyPlace_degree_eq_one, Nat.cast_one, mul_one, ← C.gamma_def]
    exact hneg
  have hdim0 := TauCeti.Divisor.dim_eq_zero_of_degree_neg C.isFunctionField hdeg
  have hbot :=
    (TauCeti.Divisor.dim_eq_zero_iff_riemannRochSpace_eq_bot C.isFunctionField _).mp hdim0
  have hmem := hR.1
  rw [hbot, Submodule.mem_bot] at hmem
  exact C.isInterpolator_ne_zero hR hmem

/-- The degree `ρ` of an `r`-interpolator `R` is uniquely determined by `R`. -/
theorem isInterpolator_unique_degree {r₁ r₂ : Fin n → k} {ρ₁ ρ₂ : ℤ} {R : F}
    (h₁ : C.IsInterpolator r₁ ρ₁ R) (h₂ : C.IsInterpolator r₂ ρ₂ R) : ρ₁ = ρ₂ := by
  have hR0 : R ≠ 0 := C.isInterpolator_ne_zero h₁
  have hle₁ : -(C.divisorG.coeff C.inftyPlace + ρ₁) ≤ C.inftyPlace.ord R := by
    simpa using (TauCeti.mem_riemannRochSpace_iff_neg_le_ord hR0).mp h₁.1 C.inftyPlace
  have hle₂ : -(C.divisorG.coeff C.inftyPlace + ρ₂) ≤ C.inftyPlace.ord R := by
    simpa using (TauCeti.mem_riemannRochSpace_iff_neg_le_ord hR0).mp h₂.1 C.inftyPlace
  have hnot₁ : ¬-(C.divisorG.coeff C.inftyPlace + (ρ₁ - 1)) ≤ C.inftyPlace.ord R := by
    intro hP
    apply h₁.2.1
    rw [TauCeti.mem_riemannRochSpace_iff_neg_le_ord hR0]
    intro Q
    rcases eq_or_ne Q C.inftyPlace with rfl | hQ
    · simpa using hP
    · have hQ' := (TauCeti.mem_riemannRochSpace_iff_neg_le_ord hR0).mp h₁.1 Q
      simpa [WeilDivisor.coeff_ofPoint_of_ne hQ] using hQ'
  have hnot₂ : ¬-(C.divisorG.coeff C.inftyPlace + (ρ₂ - 1)) ≤ C.inftyPlace.ord R := by
    intro hP
    apply h₂.2.1
    rw [TauCeti.mem_riemannRochSpace_iff_neg_le_ord hR0]
    intro Q
    rcases eq_or_ne Q C.inftyPlace with rfl | hQ
    · simpa using hP
    · have hQ' := (TauCeti.mem_riemannRochSpace_iff_neg_le_ord hR0).mp h₂.1 Q
      simpa [WeilDivisor.coeff_ofPoint_of_ne hQ] using hQ'
  omega

private lemma coeff_divisorG_add_zsmul_inftyPlace (ρ : ℤ) (i : Fin n) :
    (C.divisorG + ρ • WeilDivisor.ofPoint C.inftyPlace).coeff (C.places i) = 0 := by
  rw [WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul, C.coeff_divisorG_eq_zero i,
    WeilDivisor.coeff_ofPoint_of_ne (C.places_ne_inftyPlace i), mul_zero, add_zero]

private lemma eval_surjective_of_two_mul_genus_sub_one_le (ρ : ℤ)
    (hρ : (n : ℤ) - C.gamma + 2 * (C.genus : ℤ) - 1 ≤ ρ) :
    ∀ r : Fin n → k,
      ∃ R ∈ TauCeti.riemannRochSpace (C.divisorG + ρ • WeilDivisor.ofPoint C.inftyPlace),
        ∀ i : Fin n, C.evalWord R i = r i := by
  intro r
  set A : TauCeti.Divisor k F := C.divisorG + ρ • WeilDivisor.ofPoint C.inftyPlace
  have hAcoeff : ∀ i : Fin n, A.coeff (C.places i) = 0 :=
    C.coeff_divisorG_add_zsmul_inftyPlace ρ
  let φ : TauCeti.riemannRochSpace A →ₗ[k] (Fin n → k) :=
    TauCeti.Divisor.goppaEvalLinearMap C.places_degree_eq_one hAcoeff
  have hdegA : 2 * (TauCeti.genus k F : ℤ) - 1 ≤ TauCeti.Divisor.degree A := by
    rw [TauCeti.Divisor.degree_add, TauCeti.Divisor.degree_zsmul,
      TauCeti.Divisor.degree_ofPoint, C.inftyPlace_degree_eq_one, Nat.cast_one, mul_one,
      ← C.gamma_def, ← C.genus_def]
    omega
  have hdegAD : 2 * (TauCeti.genus k F : ℤ) - 1 ≤ TauCeti.Divisor.degree (A - C.evalDivisor) := by
    rw [TauCeti.Divisor.degree_sub, C.degree_evalDivisor, TauCeti.Divisor.degree_add,
      TauCeti.Divisor.degree_zsmul, TauCeti.Divisor.degree_ofPoint, C.inftyPlace_degree_eq_one,
      Nat.cast_one, mul_one, ← C.gamma_def, ← C.genus_def]
    omega
  have hdimA :=
    TauCeti.Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
      C.isFunctionField C.isIntegrallyClosedIn hdegA
  have hdimAD :=
    TauCeti.Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
      C.isFunctionField C.isIntegrallyClosedIn hdegAD
  have hrange_fin : (Module.finrank k (LinearMap.range φ) : ℤ) = n := by
    rw [← TauCeti.Divisor.goppaEvalCode_def C.places_degree_eq_one hAcoeff,
      TauCeti.Divisor.intCast_finrank_goppaEvalCode C.isFunctionField C.places_injective
        C.places_degree_eq_one hAcoeff,
      ← C.evalDivisor_def, hdimA, hdimAD, TauCeti.Divisor.degree_sub, C.degree_evalDivisor]
    ring
  have htop : LinearMap.range φ = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    exact_mod_cast hrange_fin
  obtain ⟨R, hR⟩ := LinearMap.range_eq_top.mp htop r
  refine ⟨R.1, R.2, fun i ↦ ?_⟩
  rw [C.evalWord_apply_of_mem_riemannRochSpace (hAcoeff i) R.2, C.evalAt_def,
    ← TauCeti.Divisor.goppaEvalLinearMap_apply C.places_degree_eq_one hAcoeff R]
  exact congr_fun hR i

/-- Existence of an `r`-interpolator of degree at most `n - γ + 2g - 1` whenever `r ≠ 0` or
`1 ≤ g`. -/
theorem exists_isInterpolator {r : Fin n → k} (hr : r ≠ 0 ∨ 1 ≤ C.genus) :
    ∃ (ρ : ℤ) (R : F),
      ρ ≤ (n : ℤ) - C.gamma + 2 * (C.genus : ℤ) - 1 ∧ C.IsInterpolator r ρ R := by
  set ρ₁ : ℤ := (n : ℤ) - C.gamma + 2 * (C.genus : ℤ) - 1
  set A₁ : TauCeti.Divisor k F := C.divisorG + ρ₁ • WeilDivisor.ofPoint C.inftyPlace
  obtain ⟨R₀, hR₀A, hR₀ev⟩ := C.eval_surjective_of_two_mul_genus_sub_one_le ρ₁ le_rfl r
  have hnonzero : ∃ R ∈ TauCeti.riemannRochSpace A₁,
      R ≠ 0 ∧ ∀ i : Fin n, C.evalWord R i = r i := by
    by_cases hR₀0 : R₀ = 0
    · subst hR₀0
      have hr0 : r = 0 := funext fun i ↦ by
        rw [← hR₀ev i, C.evalWord_zero, Pi.zero_apply]
      have hg1 : 1 ≤ C.genus := hr.resolve_left (by simp [hr0])
      set B₁ : TauCeti.Divisor k F := A₁ - C.evalDivisor
      have hdegB₁ : 2 * (TauCeti.genus k F : ℤ) - 1 ≤ TauCeti.Divisor.degree B₁ := by
        rw [TauCeti.Divisor.degree_sub, C.degree_evalDivisor, TauCeti.Divisor.degree_add,
          TauCeti.Divisor.degree_zsmul, TauCeti.Divisor.degree_ofPoint, C.inftyPlace_degree_eq_one,
          Nat.cast_one, mul_one, ← C.gamma_def, ← C.genus_def]
        omega
      have hdimB₁ :=
        TauCeti.Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
          C.isFunctionField C.isIntegrallyClosedIn hdegB₁
      have hdegB₁_eq : TauCeti.Divisor.degree B₁ = 2 * (TauCeti.genus k F : ℤ) - 1 := by
        rw [TauCeti.Divisor.degree_sub, C.degree_evalDivisor, TauCeti.Divisor.degree_add,
          TauCeti.Divisor.degree_zsmul, TauCeti.Divisor.degree_ofPoint, C.inftyPlace_degree_eq_one,
          Nat.cast_one, mul_one, ← C.gamma_def, ← C.genus_def]
        ring
      have hdim_pos : 1 ≤ B₁.dim := by
        rw [← C.genus_def] at hdimB₁ hdegB₁_eq
        omega
      have hne_bot : TauCeti.riemannRochSpace B₁ ≠ ⊥ :=
        (TauCeti.Divisor.one_le_dim_iff_riemannRochSpace_ne_bot C.isFunctionField B₁).mp hdim_pos
      obtain ⟨K, hKB₁, hK0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
      have hKA₁ : K ∈ TauCeti.riemannRochSpace A₁ :=
        TauCeti.riemannRochSpace_mono (sub_le_self A₁ C.evalDivisor_nonneg) hKB₁
      refine ⟨K, hKA₁, hK0, fun i ↦ ?_⟩
      rw [hr0, Pi.zero_apply, C.evalWord_apply_of_mem_riemannRochSpace
        (C.coeff_divisorG_add_zsmul_inftyPlace ρ₁ i) hKA₁, C.evalAt_def]
      have hev0 := (TauCeti.Divisor.goppaEvalLinearMap_eq_zero_iff C.places_injective
        C.places_degree_eq_one (C.coeff_divisorG_add_zsmul_inftyPlace ρ₁) ⟨K, hKA₁⟩).mpr hKB₁
      simpa using congr_fun hev0 i
    · exact ⟨R₀, hR₀A, hR₀0, hR₀ev⟩
  obtain ⟨R, hRA, hR0, hRev⟩ := hnonzero
  obtain ⟨hRmem, hRnot⟩ := mem_riemannRochSpace_exact_pole_at (P := C.inftyPlace) hR0 hRA
  set ρ : ℤ := -A₁.coeff C.inftyPlace - C.inftyPlace.ord R
  have hdiv1 : A₁ + ρ • WeilDivisor.ofPoint C.inftyPlace =
      C.divisorG + (ρ₁ + ρ) • WeilDivisor.ofPoint C.inftyPlace := by
    simp only [A₁, add_smul, add_assoc]
  have hdiv2 : A₁ + (ρ - 1) • WeilDivisor.ofPoint C.inftyPlace =
      C.divisorG + (ρ₁ + ρ - 1) • WeilDivisor.ofPoint C.inftyPlace := by
    simp only [A₁, add_smul, sub_smul, add_assoc, add_sub_assoc]
  have hle : ρ₁ + ρ ≤ ρ₁ := by
    have hord := (TauCeti.mem_riemannRochSpace_iff_neg_le_ord hR0).mp hRA C.inftyPlace
    omega
  refine ⟨ρ₁ + ρ, R, hle, ?_, ?_, hRev⟩
  · rwa [← hdiv1]
  · rwa [← hdiv2]

/-- Existence of a nonnegative-degree `r`-interpolator with
`0 ≤ ρ ≤ max 0 (n - γ + 2g)` for every received word `r : Fin n → k`. -/
theorem exists_isInterpolator_nonneg (r : Fin n → k) :
    ∃ (ρ : ℤ) (R : F),
      0 ≤ ρ ∧ ρ ≤ max 0 ((n : ℤ) - C.gamma + 2 * (C.genus : ℤ)) ∧ C.IsInterpolator r ρ R := by
  set M : ℤ := max 0 ((n : ℤ) - C.gamma + 2 * (C.genus : ℤ))
  have hM0 : 0 ≤ M := le_max_left 0 _
  have hM_bound : (n : ℤ) - C.gamma + 2 * (C.genus : ℤ) ≤ M := le_max_right 0 _
  set A₁ : TauCeti.Divisor k F := C.divisorG + M • WeilDivisor.ofPoint C.inftyPlace
  set B₁ : TauCeti.Divisor k F := A₁ - C.evalDivisor
  set B₀ : TauCeti.Divisor k F := C.divisorG + (M - 1) • WeilDivisor.ofPoint C.inftyPlace -
    C.evalDivisor
  obtain ⟨R₀, hR₀A, hR₀ev⟩ := C.eval_surjective_of_two_mul_genus_sub_one_le M (by omega) r
  have hdegB₀ : 2 * (TauCeti.genus k F : ℤ) - 1 ≤ TauCeti.Divisor.degree B₀ := by
    rw [TauCeti.Divisor.degree_sub, C.degree_evalDivisor, TauCeti.Divisor.degree_add,
      TauCeti.Divisor.degree_zsmul, TauCeti.Divisor.degree_ofPoint, C.inftyPlace_degree_eq_one,
      Nat.cast_one, mul_one, ← C.gamma_def, ← C.genus_def]
    omega
  have hB₀B₁ : B₀ ≤ B₁ := by
    refine sub_le_sub_right (add_le_add_right ?_ _) _
    exact zsmul_le_zsmul_of_nonneg_right (by omega) (WeilDivisor.ofPoint_nonneg C.inftyPlace)
  have hdegB₁ : 2 * (TauCeti.genus k F : ℤ) - 1 ≤ TauCeti.Divisor.degree B₁ :=
    hdegB₀.trans (TauCeti.Divisor.degree_le_of_le hB₀B₁)
  have hdimB₀ :=
    TauCeti.Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
      C.isFunctionField C.isIntegrallyClosedIn hdegB₀
  have hdimB₁ :=
    TauCeti.Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
      C.isFunctionField C.isIntegrallyClosedIn hdegB₁
  have hdeg_lt : TauCeti.Divisor.degree B₀ < TauCeti.Divisor.degree B₁ := by
    rw [TauCeti.Divisor.degree_sub, TauCeti.Divisor.degree_sub, TauCeti.Divisor.degree_add,
      TauCeti.Divisor.degree_add, TauCeti.Divisor.degree_zsmul, TauCeti.Divisor.degree_zsmul,
      TauCeti.Divisor.degree_ofPoint, C.inftyPlace_degree_eq_one]
    omega
  have hdim_lt : B₀.dim < B₁.dim := by omega
  have hfin_lt : Module.finrank k (TauCeti.riemannRochSpace B₀) <
      Module.finrank k (TauCeti.riemannRochSpace B₁) := by
    simpa only [← TauCeti.Divisor.dim_def] using hdim_lt
  have hlt : TauCeti.riemannRochSpace B₀ < TauCeti.riemannRochSpace B₁ :=
    Submodule.lt_of_le_of_finrank_lt_finrank (TauCeti.riemannRochSpace_mono hB₀B₁) hfin_lt
  obtain ⟨K, hKB₁, hKB₀⟩ := IsConcreteLE.exists_of_lt hlt
  have hB₀eq : B₀ = B₁ - WeilDivisor.ofPoint C.inftyPlace := by
    simp only [B₀, B₁, A₁, sub_smul, one_smul]
    abel
  have hKord : C.inftyPlace.ord K = -B₁.coeff C.inftyPlace :=
    TauCeti.Divisor.ord_eq_neg_coeff_of_not_mem_sub_ofPoint hKB₁ (hB₀eq ▸ hKB₀)
  have hKB₁coeff : B₁.coeff C.inftyPlace = C.divisorG.coeff C.inftyPlace + M := by
    simp [B₁, A₁]
  have hKA₁ : K ∈ TauCeti.riemannRochSpace A₁ :=
    TauCeti.riemannRochSpace_mono (sub_le_self A₁ C.evalDivisor_nonneg) hKB₁
  have hKev : ∀ i : Fin n, C.evalWord K i = 0 := fun i ↦ by
    rw [C.evalWord_apply_of_mem_riemannRochSpace (C.coeff_divisorG_add_zsmul_inftyPlace M i) hKA₁,
      C.evalAt_def]
    have hev0 := (TauCeti.Divisor.goppaEvalLinearMap_eq_zero_iff C.places_injective
      C.places_degree_eq_one (C.coeff_divisorG_add_zsmul_inftyPlace M) ⟨K, hKA₁⟩).mpr hKB₁
    simpa using congr_fun hev0 i
  have hK0 : K ≠ 0 := fun hK ↦ hKB₀ (hK ▸ Submodule.zero_mem _)
  have hKnot : K ∉ TauCeti.riemannRochSpace
      (C.divisorG + (M - 1) • WeilDivisor.ofPoint C.inftyPlace) := by
    intro hmem
    have hP := (TauCeti.mem_riemannRochSpace_iff_neg_le_ord hK0).mp hmem C.inftyPlace
    simp only [WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul,
      WeilDivisor.coeff_ofPoint_self, mul_one] at hP
    omega
  by_cases hR₀0 : R₀ = 0
  · refine ⟨M, K, hM0, le_rfl, hKA₁, hKnot, fun i ↦ ?_⟩
    rw [hKev i, ← hR₀ev i, hR₀0, evalWord_zero, Pi.zero_apply]
  · set ρ₀ : ℤ := -C.divisorG.coeff C.inftyPlace - C.inftyPlace.ord R₀
    obtain ⟨hR₀mem, hR₀not⟩ :=
      mem_riemannRochSpace_exact_pole_at (P := C.inftyPlace) hR₀0 hR₀A
    have hdiv1 : A₁ + (-A₁.coeff C.inftyPlace - C.inftyPlace.ord R₀) •
        WeilDivisor.ofPoint C.inftyPlace =
        C.divisorG + ρ₀ • WeilDivisor.ofPoint C.inftyPlace := by
      ext Q
      simp [A₁, ρ₀]
      ring
    have hdiv2 : A₁ + ((-A₁.coeff C.inftyPlace - C.inftyPlace.ord R₀) - 1) •
        WeilDivisor.ofPoint C.inftyPlace =
        C.divisorG + (ρ₀ - 1) • WeilDivisor.ofPoint C.inftyPlace := by
      ext Q
      simp [A₁, ρ₀]
      ring
    rw [hdiv1] at hR₀mem
    rw [hdiv2] at hR₀not
    by_cases hρ₀0 : 0 ≤ ρ₀
    · have hρ₀M : ρ₀ ≤ M := by
        have hP := (TauCeti.mem_riemannRochSpace_iff_neg_le_ord hR₀0).mp hR₀A C.inftyPlace
        simp only [WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul,
          WeilDivisor.coeff_ofPoint_self, mul_one] at hP
        omega
      exact ⟨ρ₀, R₀, hρ₀0, hρ₀M, hR₀mem, hR₀not, hR₀ev⟩
    · have hR₀_prev : R₀ ∈ TauCeti.riemannRochSpace
          (C.divisorG + (M - 1) • WeilDivisor.ofPoint C.inftyPlace) := by
        refine TauCeti.riemannRochSpace_mono (add_le_add_right ?_ _) hR₀mem
        exact zsmul_le_zsmul_of_nonneg_right (by omega) (WeilDivisor.ofPoint_nonneg C.inftyPlace)
      refine ⟨M, R₀ + K, hM0, le_rfl, (TauCeti.riemannRochSpace A₁).add_mem hR₀A hKA₁,
        fun hsum ↦ ?_, fun i ↦ ?_⟩
      · have hKmem : K ∈ TauCeti.riemannRochSpace
            (C.divisorG + (M - 1) • WeilDivisor.ofPoint C.inftyPlace) := by
          simpa using (TauCeti.riemannRochSpace
            (C.divisorG + (M - 1) • WeilDivisor.ofPoint C.inftyPlace)).sub_mem hsum hR₀_prev
        exact hKnot hKmem
      · have hR₀int : R₀ ∈ (C.places i).integers :=
          TauCeti.Divisor.mem_integers_of_mem_riemannRochSpace
            (C.coeff_divisorG_add_zsmul_inftyPlace M i) hR₀A
        have hKint : K ∈ (C.places i).integers :=
          TauCeti.Divisor.mem_integers_of_mem_riemannRochSpace
            (C.coeff_divisorG_add_zsmul_inftyPlace M i) hKA₁
        rw [C.evalWord_add_apply hR₀int hKint, hR₀ev i, hKev i, add_zero]

end Interpolator

end PointedGoppaCode

/-! ### Section 3: Error locators -/

section ErrorLocator

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {n : ℕ}

/-- The finite set of error positions `{i : Fin n | e i ≠ 0}` of an error vector `e`. -/
noncomputable def errorPositions (e : Fin n → k) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i ↦ e i ≠ 0

/-- Membership characterization for `errorPositions`. -/
@[simp, grind =]
theorem mem_errorPositions_iff (e : Fin n → k) (i : Fin n) :
    i ∈ errorPositions e ↔ e i ≠ 0 := by
  classical
  simp [errorPositions]

namespace PointedGoppaCode

variable (C : PointedGoppaCode k F n)

/-- The error divisor `E = ∑ i ∈ errorPositions e, P_i` associated to `e : Fin n → k`. -/
noncomputable def errorDivisor (e : Fin n → k) : TauCeti.Divisor k F :=
  ∑ i ∈ errorPositions e, WeilDivisor.ofPoint (C.places i)

/-- Definitional formula for `PointedGoppaCode.errorDivisor`. -/
theorem errorDivisor_def (e : Fin n → k) :
    C.errorDivisor e = ∑ i ∈ errorPositions e, WeilDivisor.ofPoint (C.places i) := (rfl)

/-- Every error divisor is effective (`0 ≤ E`). -/
@[simp]
theorem errorDivisor_nonneg (e : Fin n → k) :
    0 ≤ C.errorDivisor e :=
  Finset.sum_nonneg fun i _ ↦ WeilDivisor.ofPoint_nonneg (C.places i)

/-- Every error divisor is bounded above by the evaluation divisor (`E ≤ D`). -/
theorem errorDivisor_le_evalDivisor (e : Fin n → k) :
    C.errorDivisor e ≤ C.evalDivisor := by
  rw [errorDivisor_def, evalDivisor_def, TauCeti.Divisor.goppaEvalDivisor_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun i _ _ ↦ WeilDivisor.ofPoint_nonneg (C.places i)

/-- The coefficient of `C.errorDivisor e` at an error position `i ∈ errorPositions e` is `1`. -/
@[simp]
theorem coeff_errorDivisor_of_mem (e : Fin n → k) {i : Fin n} (hi : i ∈ errorPositions e) :
    (C.errorDivisor e).coeff (C.places i) = 1 := by
  rw [errorDivisor_def, WeilDivisor.coeff, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · exact WeilDivisor.coeff_ofPoint_self (C.places i)
  · exact fun j _ hji ↦ WeilDivisor.coeff_ofPoint_of_ne (C.places_injective.ne hji.symm)
  · exact fun h ↦ absurd hi h

/-- The coefficient of `C.errorDivisor e` at a non-error position `i ∉ errorPositions e` is `0`. -/
@[simp]
theorem coeff_errorDivisor_of_notMem (e : Fin n → k) {i : Fin n} (hi : i ∉ errorPositions e) :
    (C.errorDivisor e).coeff (C.places i) = 0 := by
  rw [errorDivisor_def, WeilDivisor.coeff, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun j hj ↦
    WeilDivisor.coeff_ofPoint_of_ne (C.places_injective.ne fun hij ↦ hi (hij ▸ hj))

/-- Outside `{C.places i | i : Fin n}`, `C.errorDivisor e` has coefficient `0`. -/
theorem coeff_errorDivisor_of_forall_ne (e : Fin n → k)
    {Q : TauCeti.Place k F} (hQ : ∀ i, Q ≠ C.places i) :
    (C.errorDivisor e).coeff Q = 0 := by
  rw [errorDivisor_def, WeilDivisor.coeff, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun i _ ↦ WeilDivisor.coeff_ofPoint_of_ne (hQ i)

/-- The coefficient of `C.errorDivisor e` at `C.inftyPlace` is `0`. -/
@[simp]
theorem coeff_errorDivisor_inftyPlace (e : Fin n → k) :
    (C.errorDivisor e).coeff C.inftyPlace = 0 :=
  C.coeff_errorDivisor_of_forall_ne e fun i ↦ (C.places_ne_inftyPlace i).symm

/-- The degree of `C.errorDivisor e` equals the number of error positions. -/
@[simp]
theorem degree_errorDivisor (e : Fin n → k) :
    TauCeti.Divisor.degree (C.errorDivisor e) = (errorPositions e).card := by
  rw [errorDivisor_def, map_sum]
  simp [C.places_degree_eq_one]

/-- `Λ : F` is an error locator for `e` of multiplicity `s` and degree `lam` if
`Λ ∈ L(lam P_∞ - s E) \ L((lam - 1) P_∞ - s E)`. -/
def IsErrorLocator (e : Fin n → k) (s : ℕ) (lam : ℤ) (Λ : F) : Prop :=
  Λ ∈ TauCeti.riemannRochSpace
      (lam • WeilDivisor.ofPoint C.inftyPlace - (s : ℤ) • C.errorDivisor e) ∧
    Λ ∉ TauCeti.riemannRochSpace
      ((lam - 1) • WeilDivisor.ofPoint C.inftyPlace - (s : ℤ) • C.errorDivisor e)

/-- Definitional characterization of `PointedGoppaCode.IsErrorLocator`. -/
theorem isErrorLocator_def (e : Fin n → k) (s : ℕ) (lam : ℤ) (Λ : F) :
    C.IsErrorLocator e s lam Λ ↔
      Λ ∈ TauCeti.riemannRochSpace
          (lam • WeilDivisor.ofPoint C.inftyPlace - (s : ℤ) • C.errorDivisor e) ∧
        Λ ∉ TauCeti.riemannRochSpace
          ((lam - 1) • WeilDivisor.ofPoint C.inftyPlace - (s : ℤ) • C.errorDivisor e) :=
  (Iff.rfl)

/-- Every error locator is nonzero. -/
theorem isErrorLocator_ne_zero {e : Fin n → k} {s : ℕ} {lam : ℤ} {Λ : F}
    (hΛ : C.IsErrorLocator e s lam Λ) : Λ ≠ 0 := by
  rintro rfl
  exact hΛ.2 (Submodule.zero_mem _)

/-- No error locator of multiplicity `s` exists with degree strictly below `s |E|`. -/
theorem not_isErrorLocator_of_lt (e : Fin n → k) {s : ℕ} {lam : ℤ} (Λ : F)
    (hlt : lam < (s : ℤ) * (errorPositions e).card) :
    ¬ C.IsErrorLocator e s lam Λ := by
  intro hΛ
  have hΛ0 := C.isErrorLocator_ne_zero hΛ
  rw [C.isErrorLocator_def] at hΛ
  have hdeg : TauCeti.Divisor.degree
      (lam • WeilDivisor.ofPoint C.inftyPlace - (s : ℤ) • C.errorDivisor e) < 0 := by
    rw [TauCeti.Divisor.degree_sub, TauCeti.Divisor.degree_zsmul, TauCeti.Divisor.degree_zsmul,
      TauCeti.Divisor.degree_ofPoint, C.inftyPlace_degree_eq_one, Nat.cast_one, mul_one,
      C.degree_errorDivisor]
    omega
  have hbot := TauCeti.riemannRochSpace_eq_bot_of_degree_neg C.isFunctionField hdeg
  have hmem := hΛ.1
  rw [hbot, Submodule.mem_bot] at hmem
  exact hΛ0 hmem

/-- For any `lam ≥ s |E| + g`, there exists an error locator `Λ` of multiplicity `s` and degree
`lam'` satisfying `s |E| ≤ lam' ≤ lam`. -/
theorem exists_isErrorLocator (e : Fin n → k) {s : ℕ} {lam : ℤ}
    (hlam : (s : ℤ) * (errorPositions e).card + C.genus ≤ lam) :
    ∃ (lam' : ℤ) (Λ : F),
      (s : ℤ) * (errorPositions e).card ≤ lam' ∧ lam' ≤ lam ∧ C.IsErrorLocator e s lam' Λ := by
  set D₀ : TauCeti.Divisor k F :=
    lam • WeilDivisor.ofPoint C.inftyPlace - (s : ℤ) • C.errorDivisor e
  have hdeg : (TauCeti.genus k F : ℤ) ≤ TauCeti.Divisor.degree D₀ := by
    rw [TauCeti.Divisor.degree_sub, TauCeti.Divisor.degree_zsmul, TauCeti.Divisor.degree_zsmul,
      TauCeti.Divisor.degree_ofPoint, C.inftyPlace_degree_eq_one, Nat.cast_one, mul_one,
      C.degree_errorDivisor, ← C.genus_def]
    omega
  have hriemann := TauCeti.Divisor.degree_add_one_sub_genus_le_dim C.isFunctionField D₀
  have hdim_pos : 1 ≤ D₀.dim := by omega
  have hne_bot : TauCeti.riemannRochSpace D₀ ≠ ⊥ :=
    (TauCeti.Divisor.one_le_dim_iff_riemannRochSpace_ne_bot C.isFunctionField D₀).mp hdim_pos
  obtain ⟨Λ, hΛD₀, hΛ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  obtain ⟨hmem, hnot⟩ :=
    mem_riemannRochSpace_exact_pole_at (P := C.inftyPlace) hΛ0 hΛD₀
  set lam' : ℤ := -C.inftyPlace.ord Λ
  have hD₀coeff : D₀.coeff C.inftyPlace = lam := by
    simp [D₀, C.coeff_errorDivisor_inftyPlace]
  have hdiv1 :
      D₀ + (-D₀.coeff C.inftyPlace - C.inftyPlace.ord Λ) • WeilDivisor.ofPoint C.inftyPlace =
        lam' • WeilDivisor.ofPoint C.inftyPlace - (s : ℤ) • C.errorDivisor e := by
    ext Q
    simp [D₀, lam']
    ring
  have hdiv2 :
      D₀ + ((-D₀.coeff C.inftyPlace - C.inftyPlace.ord Λ) - 1) •
          WeilDivisor.ofPoint C.inftyPlace =
        (lam' - 1) • WeilDivisor.ofPoint C.inftyPlace - (s : ℤ) • C.errorDivisor e := by
    ext Q
    simp [D₀, lam']
    ring
  have hloc : C.IsErrorLocator e s lam' Λ := by
    rw [C.isErrorLocator_def, ← hdiv1, ← hdiv2]
    exact ⟨hmem, hnot⟩
  have hle : lam' ≤ lam := by
    have hord := (TauCeti.mem_riemannRochSpace_iff_neg_le_ord hΛ0).mp hΛD₀ C.inftyPlace
    rw [hD₀coeff] at hord
    omega
  have hge : (s : ℤ) * (errorPositions e).card ≤ lam' := by
    by_contra hlt
    push Not at hlt
    exact C.not_isErrorLocator_of_lt e Λ hlt hloc
  exact ⟨lam', Λ, hge, hle, hloc⟩

end PointedGoppaCode

end ErrorLocator

/-! ### Section 3: Auxiliary divisors and the key equations -/

section KeyEquations

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {n : ℕ}
variable (C : PointedGoppaCode k F n)

namespace PointedGoppaCode

/-- The divisor `V_t = lam P_∞ + t G`. -/
noncomputable def vDivisor (lam : ℤ) (t : ℕ) : TauCeti.Divisor k F :=
  lam • WeilDivisor.ofPoint C.inftyPlace + (t : ℤ) • C.divisorG

/-- Definitional formula for `PointedGoppaCode.vDivisor`. -/
theorem vDivisor_def (lam : ℤ) (t : ℕ) :
    C.vDivisor lam t = lam • WeilDivisor.ofPoint C.inftyPlace + (t : ℤ) • C.divisorG := (rfl)

/-- The divisor `Q_t = lam P_∞ + t (G + ρ P_∞)`. -/
noncomputable def qDivisor (lam ρ : ℤ) (t : ℕ) : TauCeti.Divisor k F :=
  lam • WeilDivisor.ofPoint C.inftyPlace +
    (t : ℤ) • (C.divisorG + ρ • WeilDivisor.ofPoint C.inftyPlace)

/-- Definitional formula for `PointedGoppaCode.qDivisor`. -/
theorem qDivisor_def (lam ρ : ℤ) (t : ℕ) :
    C.qDivisor lam ρ t = lam • WeilDivisor.ofPoint C.inftyPlace +
      (t : ℤ) • (C.divisorG + ρ • WeilDivisor.ofPoint C.inftyPlace) := (rfl)

/-- The divisor `W_j = lam P_∞ + j (G + ρ P_∞ - D)`. -/
noncomputable def wDivisor (lam ρ : ℤ) (j : ℕ) : TauCeti.Divisor k F :=
  lam • WeilDivisor.ofPoint C.inftyPlace +
    (j : ℤ) • (C.divisorG + ρ • WeilDivisor.ofPoint C.inftyPlace - C.evalDivisor)

/-- Definitional formula for `PointedGoppaCode.wDivisor`. -/
theorem wDivisor_def (lam ρ : ℤ) (j : ℕ) :
    C.wDivisor lam ρ j = lam • WeilDivisor.ofPoint C.inftyPlace +
      (j : ℤ) • (C.divisorG + ρ • WeilDivisor.ofPoint C.inftyPlace - C.evalDivisor) := (rfl)

/-- For `0 ≤ ρ`, `f ∈ L(G)`, and `R` an `(evalWord f + e)`-interpolator of degree `ρ`,
the difference `f - R` lies in `L(G + ρ P_∞ - D + E)`. -/
theorem sub_interpolator_mem_riemannRochSpace {ρ : ℤ} (hρ : 0 ≤ ρ)
    {f : F} (hf : f ∈ TauCeti.riemannRochSpace C.divisorG)
    {e : Fin n → k} {R : F}
    (hR : C.IsInterpolator (C.evalWord f + e) ρ R) :
    f - R ∈ TauCeti.riemannRochSpace
      (C.divisorG + ρ • WeilDivisor.ofPoint C.inftyPlace - C.evalDivisor + C.errorDivisor e) := by
  set H : TauCeti.Divisor k F := C.divisorG + ρ • WeilDivisor.ofPoint C.inftyPlace
  have hGH : C.divisorG ≤ H :=
    le_add_of_nonneg_right (zsmul_nonneg_of_nonneg hρ (WeilDivisor.ofPoint_nonneg C.inftyPlace))
  have hfH : f ∈ TauCeti.riemannRochSpace H := TauCeti.riemannRochSpace_mono hGH hf
  have hsubH : f - R ∈ TauCeti.riemannRochSpace H :=
    (TauCeti.riemannRochSpace H).sub_mem hfH hR.1
  rw [TauCeti.mem_riemannRochSpace_iff]
  intro Q
  by_cases hQ : ∃ i : Fin n, C.places i = Q
  · obtain ⟨i, rfl⟩ := hQ
    have hHcoeff : H.coeff (C.places i) = 0 := C.coeff_divisorG_add_zsmul_inftyPlace ρ i
    by_cases hi : i ∈ errorPositions e
    · have hcoeff : (H - C.evalDivisor + C.errorDivisor e).coeff (C.places i) = 0 := by
        rw [WeilDivisor.coeff_add, WeilDivisor.coeff_sub, hHcoeff, C.coeff_evalDivisor_apply i,
          C.coeff_errorDivisor_of_mem e hi]
        ring
      rw [hcoeff, WithZero.exp_zero, ← TauCeti.Place.mem_integers_iff]
      exact TauCeti.Divisor.mem_integers_of_mem_riemannRochSpace hHcoeff hsubH
    · have hei : e i = 0 := by
        simpa [mem_errorPositions_iff] using hi
      have hcoeff : (H - C.evalDivisor + C.errorDivisor e).coeff (C.places i) = -1 := by
        rw [WeilDivisor.coeff_add, WeilDivisor.coeff_sub, hHcoeff, C.coeff_evalDivisor_apply i,
          C.coeff_errorDivisor_of_notMem e hi]
        ring
      rw [hcoeff]
      have hfint : f ∈ (C.places i).integers :=
        TauCeti.Divisor.mem_integers_of_mem_riemannRochSpace (C.coeff_divisorG_eq_zero i) hf
      have hRint : R ∈ (C.places i).integers :=
        TauCeti.Divisor.mem_integers_of_mem_riemannRochSpace hHcoeff hR.1
      have hsubint : f - R ∈ (C.places i).integers := sub_mem hfint hRint
      have hev : (C.places i).evalAtRational (C.places_degree_eq_one i) ⟨f - R, hsubint⟩ = 0 := by
        rw [← C.evalWord_apply_of_mem_integers hsubint, C.evalWord_sub_apply hfint hRint,
          hR.2.2 i, Pi.add_apply, hei, add_zero, sub_self]
      have hlt : (C.places i).valuation (f - R) < 1 :=
        ((C.places i).evalAtRational_eq_zero_iff_valuation_lt_one
          (C.places_degree_eq_one i) ⟨f - R, hsubint⟩).mp hev
      exact valuation_le_exp_neg_one_of_lt_one hlt
  · push Not at hQ
    have hcoeff : (H - C.evalDivisor + C.errorDivisor e).coeff Q = H.coeff Q := by
      rw [WeilDivisor.coeff_add, WeilDivisor.coeff_sub,
        C.coeff_evalDivisor_of_forall_ne fun i ↦ (hQ i).symm,
        C.coeff_errorDivisor_of_forall_ne e fun i ↦ (hQ i).symm]
      ring
    rw [hcoeff]
    exact TauCeti.mem_riemannRochSpace_iff.mp hsubH Q

/-- For `Λ` an error locator and `f ∈ L(G)`, `Λ * f ^ t ∈ L(V_t)`. -/
theorem mul_pow_mem_vDivisor {e : Fin n → k} {s : ℕ} {lam : ℤ} {Λ : F}
    (hΛ : C.IsErrorLocator e s lam Λ) {f : F}
    (hf : f ∈ TauCeti.riemannRochSpace C.divisorG) (t : ℕ) :
    Λ * f ^ t ∈ TauCeti.riemannRochSpace (C.vDivisor lam t) := by
  classical
  rw [C.isErrorLocator_def] at hΛ
  have hle : lam • WeilDivisor.ofPoint C.inftyPlace - (s : ℤ) • C.errorDivisor e ≤
      lam • WeilDivisor.ofPoint C.inftyPlace :=
    sub_le_self _ (zsmul_nonneg_of_nonneg (Int.natCast_nonneg s) (C.errorDivisor_nonneg e))
  have hΛinf : Λ ∈ TauCeti.riemannRochSpace (lam • WeilDivisor.ofPoint C.inftyPlace) :=
    TauCeti.riemannRochSpace_mono hle hΛ.1
  have hft : f ^ t ∈ TauCeti.riemannRochSpace ((t : ℤ) • C.divisorG) :=
    TauCeti.pow_mem_riemannRochSpace_zsmul hf t
  rw [C.vDivisor_def]
  exact TauCeti.mul_mem_riemannRochSpace_add hΛinf hft

/-- Section membership bounds for `Λ * (f - R) ^ j * R ^ (t - j)` for `j < s` and `s ≤ j`. -/
theorem mul_sub_pow_mul_pow_mem {e : Fin n → k} {s : ℕ} {lam ρ : ℤ} {Λ f R : F}
    (hρ : 0 ≤ ρ) (hf : f ∈ TauCeti.riemannRochSpace C.divisorG)
    (hR : C.IsInterpolator (C.evalWord f + e) ρ R)
    (hΛ : C.IsErrorLocator e s lam Λ) {j t : ℕ} (hjt : j ≤ t) :
    (j < s → Λ * (f - R) ^ j * R ^ (t - j) ∈ TauCeti.riemannRochSpace
      (C.wDivisor lam ρ j +
        ((t - j : ℕ) : ℤ) • (C.divisorG + ρ • WeilDivisor.ofPoint C.inftyPlace))) ∧
    (s ≤ j → Λ * (f - R) ^ j * R ^ (t - j) ∈ TauCeti.riemannRochSpace
      (C.qDivisor lam ρ t - (s : ℤ) • C.evalDivisor)) := by
  classical
  rw [C.isErrorLocator_def] at hΛ
  set H : TauCeti.Divisor k F := C.divisorG + ρ • WeilDivisor.ofPoint C.inftyPlace
  have hsub : f - R ∈ TauCeti.riemannRochSpace (H - C.evalDivisor + C.errorDivisor e) :=
    C.sub_interpolator_mem_riemannRochSpace hρ hf hR
  have hpow1 : (f - R) ^ j ∈
      TauCeti.riemannRochSpace ((j : ℤ) • (H - C.evalDivisor + C.errorDivisor e)) :=
    TauCeti.pow_mem_riemannRochSpace_zsmul hsub j
  have hpow2 : R ^ (t - j) ∈ TauCeti.riemannRochSpace (((t - j : ℕ) : ℤ) • H) :=
    TauCeti.pow_mem_riemannRochSpace_zsmul hR.1 (t - j)
  have hprod : Λ * (f - R) ^ j * R ^ (t - j) ∈ TauCeti.riemannRochSpace
      ((lam • WeilDivisor.ofPoint C.inftyPlace - (s : ℤ) • C.errorDivisor e) +
        (j : ℤ) • (H - C.evalDivisor + C.errorDivisor e) + ((t - j : ℕ) : ℤ) • H) :=
    TauCeti.mul_mem_riemannRochSpace_add
      (TauCeti.mul_mem_riemannRochSpace_add hΛ.1 hpow1) hpow2
  refine ⟨fun hjs ↦ ?_, fun hsj ↦ ?_⟩
  · have hdiv_eq :
        (lam • WeilDivisor.ofPoint C.inftyPlace - (s : ℤ) • C.errorDivisor e) +
          (j : ℤ) • (H - C.evalDivisor + C.errorDivisor e) + ((t - j : ℕ) : ℤ) • H =
        (C.wDivisor lam ρ j + ((t - j : ℕ) : ℤ) • H) -
          ((s : ℤ) - (j : ℤ)) • C.errorDivisor e := by
      simp only [wDivisor_def, H, smul_add, smul_sub, sub_smul]
      abel
    have hle :
        (C.wDivisor lam ρ j + ((t - j : ℕ) : ℤ) • H) -
          ((s : ℤ) - (j : ℤ)) • C.errorDivisor e ≤
        C.wDivisor lam ρ j + ((t - j : ℕ) : ℤ) • H :=
      sub_le_self _ (zsmul_nonneg_of_nonneg (by omega) (C.errorDivisor_nonneg e))
    exact TauCeti.riemannRochSpace_mono hle (hdiv_eq ▸ hprod)
  · have htj : (j : ℤ) + ((t - j : ℕ) : ℤ) = (t : ℤ) := by omega
    have hdiv_eq :
        (lam • WeilDivisor.ofPoint C.inftyPlace - (s : ℤ) • C.errorDivisor e) +
          (j : ℤ) • (H - C.evalDivisor + C.errorDivisor e) + ((t - j : ℕ) : ℤ) • H =
        (C.qDivisor lam ρ t - (s : ℤ) • C.evalDivisor) -
          ((j : ℤ) - (s : ℤ)) • (C.evalDivisor - C.errorDivisor e) := by
      simp only [qDivisor_def, H, smul_add, smul_sub, sub_smul]
      ext Q
      simp only [WeilDivisor.coeff_add, WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul]
      rw [← htj]
      ring
    have hDE : 0 ≤ C.evalDivisor - C.errorDivisor e :=
      sub_nonneg.mpr (C.errorDivisor_le_evalDivisor e)
    have hle :
        (C.qDivisor lam ρ t - (s : ℤ) • C.evalDivisor) -
          ((j : ℤ) - (s : ℤ)) • (C.evalDivisor - C.errorDivisor e) ≤
        C.qDivisor lam ρ t - (s : ℤ) • C.evalDivisor :=
      sub_le_self _ (zsmul_nonneg_of_nonneg (by omega) hDE)
    exact TauCeti.riemannRochSpace_mono hle (hdiv_eq ▸ hprod)

/-- **The Key Equations**: for `0 ≤ ρ` and `1 ≤ t`, the truncated binomial expansion
`Λ * f ^ t - ∑ j ∈ Finset.range (min t (s - 1) + 1), (t.choose j : k) • ...`
vanishes when `t ≤ s - 1`, and belongs to `L(Q_t - s D)` when `s ≤ t`. -/
theorem key_equations {e : Fin n → k} {s t : ℕ} {lam ρ : ℤ} {Λ f R : F}
    (hρ : 0 ≤ ρ) (ht : 1 ≤ t) (hf : f ∈ TauCeti.riemannRochSpace C.divisorG)
    (hR : C.IsInterpolator (C.evalWord f + e) ρ R)
    (hΛ : C.IsErrorLocator e s lam Λ) :
    (t ≤ s - 1 →
      Λ * f ^ t - ∑ j ∈ Finset.range (min t (s - 1) + 1),
        (Nat.choose t j : k) • (Λ * (f - R) ^ j * R ^ (t - j)) = 0) ∧
    (s ≤ t →
      Λ * f ^ t - ∑ j ∈ Finset.range (min t (s - 1) + 1),
        (Nat.choose t j : k) • (Λ * (f - R) ^ j * R ^ (t - j)) ∈
        TauCeti.riemannRochSpace (C.qDivisor lam ρ t - (s : ℤ) • C.evalDivisor)) := by
  let term : ℕ → F := fun j ↦ (Nat.choose t j : k) • (Λ * (f - R) ^ j * R ^ (t - j))
  have hbinom : Λ * f ^ t = ∑ j ∈ Finset.range (t + 1), term j := by
    have h1 : f ^ t = ((f - R) + R) ^ t := by ring
    rw [h1, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [term, Algebra.smul_def, map_natCast]
    ring
  set m : ℕ := min t (s - 1) + 1
  have hm_le : m ≤ t + 1 := Nat.succ_le_succ (Nat.min_le_left t (s - 1))
  have hsplit : Λ * f ^ t - ∑ j ∈ Finset.range m, term j =
      ∑ j ∈ Finset.Ico m (t + 1), term j := by
    rw [hbinom, ← Finset.sum_range_add_sum_Ico term hm_le, add_sub_cancel_left]
  refine ⟨fun hts ↦ ?_, fun hst ↦ ?_⟩
  · have hs1 : 1 ≤ s := by omega
    have hlt : t < s := Nat.lt_of_le_pred hs1 hts
    have hm_eq : m = t + 1 := by
      dsimp only [m]
      rw [← Nat.pred_eq_sub_one, Nat.min_eq_left (Nat.le_pred_of_lt hlt)]
    rw [hsplit, hm_eq, Finset.Ico_self, Finset.sum_empty]
  · rw [hsplit]
    refine Submodule.sum_mem _ fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    have hjt : j ≤ t := Nat.lt_succ_iff.mp hj.2
    have hsj : s ≤ j := by omega
    exact (TauCeti.riemannRochSpace _).smul_mem (Nat.choose t j : k)
      ((C.mul_sub_pow_mul_pow_mem hρ hf hR hΛ hjt).2 hsj)

/-- Combined membership form of the key equations: for `0 ≤ ρ` and `1 ≤ t`, the key-equation
residual always lies in `L(Q_t - s D)`. -/
theorem key_equations_mem {e : Fin n → k} {s t : ℕ} {lam ρ : ℤ} {Λ f R : F}
    (hρ : 0 ≤ ρ) (ht : 1 ≤ t) (hf : f ∈ TauCeti.riemannRochSpace C.divisorG)
    (hR : C.IsInterpolator (C.evalWord f + e) ρ R)
    (hΛ : C.IsErrorLocator e s lam Λ) :
    Λ * f ^ t - ∑ j ∈ Finset.range (min t (s - 1) + 1),
      (Nat.choose t j : k) • (Λ * (f - R) ^ j * R ^ (t - j)) ∈
      TauCeti.riemannRochSpace (C.qDivisor lam ρ t - (s : ℤ) • C.evalDivisor) := by
  by_cases hst : s ≤ t
  · exact (C.key_equations hρ ht hf hR hΛ).2 hst
  · have hts : t ≤ s - 1 := by omega
    rw [(C.key_equations hρ ht hf hR hΛ).1 hts]
    exact Submodule.zero_mem _

/-- Key equations stated directly for a decoding solution `C.IsDecodingSolution r f e` and an
`r`-interpolator `R` of degree `ρ ≥ 0`. -/
theorem key_equations_of_isDecodingSolution {r e : Fin n → k} {s t : ℕ} {lam ρ : ℤ}
    {Λ f R : F} (hρ : 0 ≤ ρ) (ht : 1 ≤ t) (hsol : C.IsDecodingSolution r f e)
    (hR : C.IsInterpolator r ρ R) (hΛ : C.IsErrorLocator e s lam Λ) :
    (t ≤ s - 1 →
      Λ * f ^ t - ∑ j ∈ Finset.range (min t (s - 1) + 1),
        (Nat.choose t j : k) • (Λ * (f - R) ^ j * R ^ (t - j)) = 0) ∧
    (s ≤ t →
      Λ * f ^ t - ∑ j ∈ Finset.range (min t (s - 1) + 1),
        (Nat.choose t j : k) • (Λ * (f - R) ^ j * R ^ (t - j)) ∈
        TauCeti.riemannRochSpace (C.qDivisor lam ρ t - (s : ℤ) • C.evalDivisor)) :=
  C.key_equations hρ ht hsol.1 (hsol.2 ▸ hR) hΛ

end PointedGoppaCode

end KeyEquations

/-! ### Non-vacuity witness on `RatFunc ℚ` -/

section ConcreteWitness

attribute [local instance 2000] RatFunc.instAlgebraOfPolynomial

private noncomputable def ratReedSolomonPointedCodeFin4 :
    PointedGoppaCode ℚ (RatFunc ℚ) 4 where
  isFunctionField := TauCeti.IsFunctionField.ratFunc ℚ
  places := TauCeti.Divisor.ratFuncReedSolomonPlace TauCeti.Divisor.ratReedSolomonPointsFin4
  places_injective :=
    TauCeti.Divisor.ratFuncReedSolomonPlace_injective
      TauCeti.Divisor.ratReedSolomonPointsFin4_injective
  places_degree_eq_one :=
    TauCeti.Divisor.degree_ratFuncReedSolomonPlace TauCeti.Divisor.ratReedSolomonPointsFin4
  inftyPlace := TauCeti.Place.infty ℚ
  inftyPlace_degree_eq_one := TauCeti.Place.degree_infty ℚ
  places_ne_inftyPlace _ := by
    rw [TauCeti.Divisor.ratFuncReedSolomonPlace_def]
    exact TauCeti.Place.adicOfIrreducible_ne_infty _
  divisorG := (1 : ℤ) • WeilDivisor.ofPoint (TauCeti.Place.infty ℚ)
  disjoint_support := by
    rw [Finset.disjoint_right]
    intro Q hQ hQG
    obtain ⟨i, rfl⟩ := TauCeti.Divisor.mem_support_goppaEvalDivisor.mp hQ
    rw [WeilDivisor.mem_support_iff] at hQG
    exact hQG (TauCeti.Divisor.coeff_zsmul_ofPoint_infty_ratFuncReedSolomonPlace
      TauCeti.Divisor.ratReedSolomonPointsFin4 1 i)

private theorem ratReedSolomonPointedCodeFin4_designedMinDist :
    ratReedSolomonPointedCodeFin4.designedMinDist = 3 := by
  rw [PointedGoppaCode.designedMinDist_def, PointedGoppaCode.gamma_def]
  change (4 : ℤ) -
    TauCeti.Divisor.degree ((1 : ℤ) • WeilDivisor.ofPoint (TauCeti.Place.infty ℚ)) = 3
  simp

end ConcreteWitness

end Papers.arxiv_2105_00178
