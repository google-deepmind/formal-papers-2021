module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stéphane Fischler, "Linear independence of
   odd zeta values using Siegel's lemma", arXiv:2109.10136 (v3), https://arxiv.org/abs/2109.10136,
   DOI: https://doi.org/10.1112/jlms.70535. Original paper copyright (c) 2026 Stéphane Fischler,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.RatFunc.Degree
public import Papers.arxiv_2109_10136.LogLaurent

import Mathlib.Algebra.Polynomial.PartialFractions
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Local Laurent Expansions, Intertwining Derivations, and Residue Sum Theorem

This module constructs the local formal Laurent expansion homomorphisms
`laurentAtFinite σ : RatFunc ℂ →+* LaurentSeries ℂ` (at each finite point `σ ∈ ℂ`) and
`laurentAtInfty : RatFunc ℂ →+* LaurentSeries ℂ` (at `∞` in the local coordinate `t = 1/z`),
proves valuation lower bounds at regular points, simple poles, and `∞`, defines the rational
function derivation `ratFuncDeriv : Derivation ℂ (RatFunc ℂ) (RatFunc ℂ)` intertwining with
`laurentDeriv` and `inftyDeriv`, and establishes the algebraic Residue Sum Theorem over `ℙ¹(ℂ)`
under standard Lean axioms via partial fractions.

## Main declarations

* `Papers.arxiv_2109_10136.laurentAtFinite`, `Papers.arxiv_2109_10136.laurentAtInfty`:
  local Laurent expansion ring homomorphisms at finite points `σ ∈ ℂ` and at `∞`.
* `Papers.arxiv_2109_10136.zero_le_orderTop_laurentAtFinite_of_eval_ne_zero`,
  `Papers.arxiv_2109_10136.neg_one_le_orderTop_laurentAtFinite_of_simple_pole`,
  `Papers.arxiv_2109_10136.one_le_orderTop_laurentAtInfty_of_intDegree`:
  local Laurent valuation bounds from denominator non-vanishing, simple poles, and `intDegree`.
* `Papers.arxiv_2109_10136.ratFuncDeriv`,
  `Papers.arxiv_2109_10136.laurentAtFinite_ratFuncDeriv`,
  `Papers.arxiv_2109_10136.laurentAtInfty_ratFuncDeriv`:
  formal `d/dz` derivation on `RatFunc ℂ` and its local intertwining laws.
* `Papers.arxiv_2109_10136.ratFuncResFinite`, `Papers.arxiv_2109_10136.ratFuncResInfty`,
  `Papers.arxiv_2109_10136.sum_ratFuncRes_eq_zero`,
  `Papers.arxiv_2109_10136.inftyDeriv_div_mem_laurent`:
  residues of rational functions on `ℙ¹(ℂ)`, the global Residue Sum Theorem, and logarithmic
  derivative residue extraction at `∞`.

## Source correspondence

* `siegel_arxiv_v3.tex` (`arXiv:2109.10136v3`, Section 2.3, Theorem 3, lines 569–596):
  local Laurent embeddings of rational coefficients and global Wronskian residue balance across
  finite points and `∞`.

## Formalization notes

None.
-/

public section

open scoped Polynomial LaurentSeries PowerSeries

namespace Papers.arxiv_2109_10136

/-! ### Local Laurent expansions at finite points and at `∞` -/

private theorem laurentAtFinitePoly_eq (σ : ℂ) (p : ℂ[X]) :
    Polynomial.eval₂RingHom HahnSeries.C
        (HahnSeries.C σ + HahnSeries.single (1 : ℤ) (1 : ℂ)) p =
      HahnSeries.ofPowerSeries ℤ ℂ (p.taylor σ : PowerSeries ℂ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.coe_add] at hp hq ⊢; rw [hp, hq]
  | monomial n c =>
    simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, Polynomial.taylor_monomial,
      Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_add,
      Polynomial.coe_X, map_mul, map_pow, map_add, HahnSeries.ofPowerSeries_C,
      HahnSeries.ofPowerSeries_X, add_comm]

/-- Shifted evaluation of `ℂ[X]` at `σ + t` inside `LaurentSeries ℂ` is injective. -/
theorem laurentAtFinitePoly_injective (σ : ℂ) :
    Function.Injective (Polynomial.eval₂RingHom HahnSeries.C
      (HahnSeries.C σ + HahnSeries.single (1 : ℤ) (1 : ℂ))) := fun p q hpq ↦ by
  rw [laurentAtFinitePoly_eq, laurentAtFinitePoly_eq] at hpq
  exact (Polynomial.taylor_injective σ)
    (Polynomial.coe_injective ℂ (HahnSeries.ofPowerSeries_injective hpq))

/-- Local Laurent series expansion homomorphism `RatFunc ℂ →+* LaurentSeries ℂ` at `σ : ℂ`. -/
noncomputable def laurentAtFinite (σ : ℂ) : RatFunc ℂ →+* LaurentSeries ℂ :=
  RatFunc.liftRingHom
    (Polynomial.eval₂RingHom HahnSeries.C (HahnSeries.C σ + HahnSeries.single (1 : ℤ) (1 : ℂ)))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (laurentAtFinitePoly_injective σ))

/-- Definitional formula for `laurentAtFinite σ`. -/
theorem laurentAtFinite_def (σ : ℂ) :
    laurentAtFinite σ =
      RatFunc.liftRingHom
        (Polynomial.eval₂RingHom HahnSeries.C
          (HahnSeries.C σ + HahnSeries.single (1 : ℤ) (1 : ℂ)))
        (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
          (laurentAtFinitePoly_injective σ)) := by rfl

/-- `laurentAtFinite σ` sends constants `RatFunc.C c` to `HahnSeries.C c`. -/
@[simp] theorem laurentAtFinite_C (σ c : ℂ) :
    laurentAtFinite σ (RatFunc.C c) = HahnSeries.C c := by
  rw [laurentAtFinite, ← RatFunc.algebraMap_C, RatFunc.liftRingHom_algebraMap]; simp

/-- `laurentAtFinite σ` sends `RatFunc.X` to `HahnSeries.C σ + HahnSeries.single 1 1`. -/
@[simp] theorem laurentAtFinite_X (σ : ℂ) :
    laurentAtFinite σ RatFunc.X = HahnSeries.C σ + HahnSeries.single (1 : ℤ) (1 : ℂ) := by
  rw [laurentAtFinite, ← RatFunc.algebraMap_X, RatFunc.liftRingHom_algebraMap]; simp

/-- `laurentAtFinite σ` sends `RatFunc.X - RatFunc.C σ` to the uniformizer `t`. -/
theorem laurentAtFinite_X_sub_C (σ : ℂ) :
    laurentAtFinite σ (RatFunc.X - RatFunc.C σ) = HahnSeries.single (1 : ℤ) (1 : ℂ) := by
  rw [map_sub, laurentAtFinite_X, laurentAtFinite_C]; ring

/-- `laurentAtFinite σ` on a polynomial `p : ℂ[X]` is its shifted Taylor power series. -/
@[simp] theorem laurentAtFinite_algebraMap (σ : ℂ) (p : ℂ[X]) :
    laurentAtFinite σ (algebraMap ℂ[X] (RatFunc ℂ) p) =
      HahnSeries.ofPowerSeries ℤ ℂ (p.taylor σ : PowerSeries ℂ) := by
  rw [laurentAtFinite, RatFunc.liftRingHom_algebraMap, laurentAtFinitePoly_eq]

/-- `laurentAtFinite σ` of any polynomial has nonnegative Laurent order. -/
theorem zero_le_orderTop_laurentAtFinite_algebraMap (σ : ℂ) (p : ℂ[X]) :
    (0 : WithTop ℤ) ≤ (laurentAtFinite σ (algebraMap ℂ[X] (RatFunc ℂ) p)).orderTop := by
  rw [laurentAtFinite_algebraMap, PowerSeries.orderTop_coe]
  cases (p.taylor σ : PowerSeries ℂ).order with | top => simp | coe n => simp

/-- If `q.denom.eval σ ≠ 0`, then `laurentAtFinite σ q` has nonnegative Laurent order. -/
theorem zero_le_orderTop_laurentAtFinite_of_eval_ne_zero {q : RatFunc ℂ} {σ : ℂ}
    (hσ : q.denom.eval σ ≠ 0) : (0 : WithTop ℤ) ≤ (laurentAtFinite σ q).orderTop := by
  rw [← RatFunc.num_div_denom q, map_div₀, laurentAtFinite_algebraMap,
    laurentAtFinite_algebraMap]
  let u : PowerSeries ℂ := (q.denom.taylor σ : PowerSeries ℂ)
  have hu : IsUnit u := PowerSeries.isUnit_iff_constantCoeff.mpr (by
    simpa [u, Polynomial.coeff_coe] using hσ)
  obtain ⟨v, hv⟩ := hu
  have hinv : (HahnSeries.ofPowerSeries ℤ ℂ u)⁻¹ =
      HahnSeries.ofPowerSeries ℤ ℂ ((v⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) := by
    rw [← hv]; refine inv_eq_of_mul_eq_one_right ?_; rw [← map_mul, Units.mul_inv, map_one]
  rw [div_eq_mul_inv, hinv, ← map_mul, PowerSeries.orderTop_coe]
  cases ((q.num.taylor σ : PowerSeries ℂ) *
      ((v⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ)).order with
  | top => simp
  | coe n => simp

/-- If `(X - C σ) * q` is regular at `σ`, then `laurentAtFinite σ q` has order at least `-1`. -/
theorem neg_one_le_orderTop_laurentAtFinite_of_simple_pole {q : RatFunc ℂ} {σ : ℂ}
    (hσ : ((RatFunc.X - RatFunc.C σ) * q).denom.eval σ ≠ 0) :
    ((-1 : ℤ) : WithTop ℤ) ≤ (laurentAtFinite σ q).orderTop := by
  have hreg := zero_le_orderTop_laurentAtFinite_of_eval_ne_zero hσ
  have hfac : laurentAtFinite σ ((RatFunc.X - RatFunc.C σ) * q) =
      HahnSeries.single (1 : ℤ) (1 : ℂ) * laurentAtFinite σ q := by
    rw [map_mul, laurentAtFinite_X_sub_C]
  rw [hfac, HahnSeries.orderTop_mul, HahnSeries.orderTop_single one_ne_zero] at hreg
  cases ho : (laurentAtFinite σ q).orderTop with
  | top => simp
  | coe n =>
    rw [ho, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_le_coe] at hreg
    exact WithTop.coe_le_coe.mpr (by omega)

private theorem single_neg_one_pow (k : ℕ) :
    (HahnSeries.single (-1 : ℤ) (1 : ℂ)) ^ k = HahnSeries.single (-(k : ℤ)) (1 : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, HahnSeries.single_mul_single, mul_one,
      show -(k : ℤ) + -1 = -((k + 1 : ℕ) : ℤ) by push_cast; ring]

private theorem laurentAtInftyPoly_eq (p : ℂ[X]) :
    Polynomial.eval₂RingHom HahnSeries.C (HahnSeries.single (-1 : ℤ) (1 : ℂ)) p =
      ∑ k ∈ Finset.range (p.natDegree + 1), HahnSeries.single (-(k : ℤ)) (p.coeff k) := by
  conv_lhs => rw [Polynomial.as_sum_range p]
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, single_neg_one_pow,
      HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]

private theorem laurentAtInftyPoly_coeff_neg (p : ℂ[X]) (d : ℕ) :
    (Polynomial.eval₂RingHom HahnSeries.C (HahnSeries.single (-1 : ℤ) (1 : ℂ)) p).coeff
        (-(d : ℤ)) = p.coeff d := by
  rw [laurentAtInftyPoly_eq, HahnSeries.coeff_sum]
  have hsum :
      (∑ k ∈ Finset.range (p.natDegree + 1),
        (HahnSeries.single (-(k : ℤ)) (p.coeff k)).coeff (-(d : ℤ))) =
      ∑ k ∈ Finset.range (p.natDegree + 1), if k = d then p.coeff k else 0 :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [HahnSeries.coeff_single]; simp [show -(d : ℤ) = -(k : ℤ) ↔ k = d by omega]
  rw [hsum, Finset.sum_ite_eq']
  split_ifs with hd
  · rfl
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa [Finset.mem_range] using hd)]

/-- Evaluation of `ℂ[X]` at `t⁻¹` inside `LaurentSeries ℂ` is injective. -/
theorem laurentAtInftyPoly_injective :
    Function.Injective (Polynomial.eval₂RingHom HahnSeries.C
      (HahnSeries.single (-1 : ℤ) (1 : ℂ))) := by
  rw [injective_iff_map_eq_zero]; intro p hp; ext d
  rw [← laurentAtInftyPoly_coeff_neg p d, hp, HahnSeries.coeff_zero, Polynomial.coeff_zero]

/-- Local Laurent series expansion homomorphism `RatFunc ℂ →+* LaurentSeries ℂ` at `∞`. -/
noncomputable def laurentAtInfty : RatFunc ℂ →+* LaurentSeries ℂ :=
  RatFunc.liftRingHom
    (Polynomial.eval₂RingHom HahnSeries.C (HahnSeries.single (-1 : ℤ) (1 : ℂ)))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ laurentAtInftyPoly_injective)

/-- Definitional formula for `laurentAtInfty`. -/
theorem laurentAtInfty_def :
    laurentAtInfty =
      RatFunc.liftRingHom
        (Polynomial.eval₂RingHom HahnSeries.C (HahnSeries.single (-1 : ℤ) (1 : ℂ)))
        (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
          laurentAtInftyPoly_injective) := by rfl

/-- `laurentAtInfty` sends constants `RatFunc.C c` to `HahnSeries.C c`. -/
@[simp] theorem laurentAtInfty_C (c : ℂ) : laurentAtInfty (RatFunc.C c) = HahnSeries.C c := by
  rw [laurentAtInfty, ← RatFunc.algebraMap_C, RatFunc.liftRingHom_algebraMap]; simp

/-- `laurentAtInfty` sends `RatFunc.X` to `HahnSeries.single (-1) 1`. -/
@[simp] theorem laurentAtInfty_X :
    laurentAtInfty RatFunc.X = HahnSeries.single (-1 : ℤ) (1 : ℂ) := by
  rw [laurentAtInfty, ← RatFunc.algebraMap_X, RatFunc.liftRingHom_algebraMap]; simp

/-- Explicit expansion of a polynomial `p : ℂ[X]` under `laurentAtInfty` in `t = 1/z`. -/
theorem laurentAtInfty_algebraMap (p : ℂ[X]) :
    laurentAtInfty (algebraMap ℂ[X] (RatFunc ℂ) p) =
      ∑ k ∈ Finset.range (p.natDegree + 1), HahnSeries.single (-(k : ℤ)) (p.coeff k) := by
  rw [laurentAtInfty, RatFunc.liftRingHom_algebraMap, laurentAtInftyPoly_eq]

/-- At `∞`, a polynomial `p : ℂ[X]` has Laurent order at least `-p.natDegree`. -/
theorem neg_natDegree_le_orderTop_laurentAtInfty_algebraMap (p : ℂ[X]) :
    (-(p.natDegree : ℤ) : WithTop ℤ) ≤
      (laurentAtInfty (algebraMap ℂ[X] (RatFunc ℂ) p)).orderTop := by
  rw [laurentAtInfty, RatFunc.liftRingHom_algebraMap, HahnSeries.le_orderTop_iff_forall]
  intro j hj
  have hj_neg : j < -(p.natDegree : ℤ) := by exact_mod_cast hj
  rw [show j = -((-j).toNat : ℤ) by rw [Int.toNat_of_nonneg (by omega), neg_neg],
    laurentAtInftyPoly_coeff_neg]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- At `∞`, any nonzero polynomial `p : ℂ[X]` has Laurent order equal to `-p.natDegree`. -/
theorem orderTop_laurentAtInfty_algebraMap {p : ℂ[X]} (hp : p ≠ 0) :
    (laurentAtInfty (algebraMap ℂ[X] (RatFunc ℂ) p)).orderTop =
      (-(p.natDegree : ℤ) : WithTop ℤ) :=
  le_antisymm
    (HahnSeries.orderTop_le_of_coeff_ne_zero <| by
      rw [laurentAtInfty, RatFunc.liftRingHom_algebraMap, laurentAtInftyPoly_coeff_neg]
      exact Polynomial.leadingCoeff_ne_zero.mpr hp)
    (neg_natDegree_le_orderTop_laurentAtInfty_algebraMap p)

/-- If `q.intDegree ≤ -1`, then `laurentAtInfty q` has Laurent order at least `1`. -/
theorem one_le_orderTop_laurentAtInfty_of_intDegree {q : RatFunc ℂ}
    (hq : q.intDegree ≤ -1) : (1 : WithTop ℤ) ≤ (laurentAtInfty q).orderTop := by
  by_cases h0 : q = 0
  · simp [h0]
  have hnum0 : q.num ≠ 0 := RatFunc.num_ne_zero h0
  have hden0 : q.denom ≠ 0 := RatFunc.denom_ne_zero q
  have hdeg_eq : (q.num.natDegree : ℤ) - (q.denom.natDegree : ℤ) = q.intDegree := by
    conv_rhs => rw [← RatFunc.num_div_denom q]
    rw [RatFunc.intDegree_div ((map_ne_zero_iff _ (RatFunc.algebraMap_injective ℂ)).mpr hnum0)
        ((map_ne_zero_iff _ (RatFunc.algebraMap_injective ℂ)).mpr hden0),
      RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
  have hdeg : (q.num.natDegree : ℤ) - (q.denom.natDegree : ℤ) ≤ -1 := hdeg_eq.trans_le hq
  have hnum_ord := neg_natDegree_le_orderTop_laurentAtInfty_algebraMap q.num
  have hden_ord := orderTop_laurentAtInfty_algebraMap hden0
  have hq_mul : q * algebraMap ℂ[X] (RatFunc ℂ) q.denom =
      algebraMap ℂ[X] (RatFunc ℂ) q.num := by
    conv_lhs => arg 1; rw [← RatFunc.num_div_denom q]
    exact div_mul_cancel₀ _ ((map_ne_zero_iff _ (RatFunc.algebraMap_injective ℂ)).mpr hden0)
  have hord := congrArg (fun x ↦ (laurentAtInfty x).orderTop) hq_mul
  rw [map_mul, HahnSeries.orderTop_mul, hden_ord] at hord
  cases ho : (laurentAtInfty q).orderTop with
  | top => simp
  | coe n =>
    rw [ho] at hord; rw [← hord] at hnum_ord; norm_cast at hnum_ord
    exact WithTop.coe_le_coe.mpr (by omega)

/-! ### Rational function derivation and local intertwining -/

/-- Formal derivative `d/dz` on `RatFunc ℂ` extending `Polynomial.derivative'`. -/
noncomputable def ratFuncDeriv : Derivation ℂ (RatFunc ℂ) (RatFunc ℂ) :=
  ((Algebra.linearMap ℂ[X] (RatFunc ℂ)).compDer
    (Polynomial.derivative' : Derivation ℂ ℂ[X] ℂ[X])).extendOfIsLocalization
      (nonZeroDivisors ℂ[X])

/-- Definitional formula for `ratFuncDeriv`. -/
theorem ratFuncDeriv_def :
    ratFuncDeriv =
      ((Algebra.linearMap ℂ[X] (RatFunc ℂ)).compDer
        (Polynomial.derivative' : Derivation ℂ ℂ[X] ℂ[X])).extendOfIsLocalization
          (nonZeroDivisors ℂ[X]) := by rfl

/-- `ratFuncDeriv` agrees with `Polynomial.derivative` on polynomials. -/
@[simp] theorem ratFuncDeriv_algebraMap (p : ℂ[X]) :
    ratFuncDeriv (algebraMap ℂ[X] (RatFunc ℂ) p) =
      algebraMap ℂ[X] (RatFunc ℂ) p.derivative := by
  simp [ratFuncDeriv]

/-- `ratFuncDeriv` vanishes on constant rational functions `RatFunc.C c`. -/
@[simp] theorem ratFuncDeriv_C (c : ℂ) : ratFuncDeriv (RatFunc.C c) = 0 := by
  rw [← RatFunc.algebraMap_C, ratFuncDeriv_algebraMap, Polynomial.derivative_C, map_zero]

/-- `ratFuncDeriv` sends `RatFunc.X` to `1`. -/
@[simp] theorem ratFuncDeriv_X : ratFuncDeriv (RatFunc.X : RatFunc ℂ) = 1 := by
  rw [← RatFunc.algebraMap_X, ratFuncDeriv_algebraMap, Polynomial.derivative_X, map_one]

private theorem ratFuncDeriv_div (p q : ℂ[X]) (hq : q ≠ 0) :
    ratFuncDeriv (algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q) =
      (ratFuncDeriv (algebraMap ℂ[X] (RatFunc ℂ) p) * algebraMap ℂ[X] (RatFunc ℂ) q -
        algebraMap ℂ[X] (RatFunc ℂ) p * ratFuncDeriv (algebraMap ℂ[X] (RatFunc ℂ) q)) /
      (algebraMap ℂ[X] (RatFunc ℂ) q) ^ 2 := by
  have hq' : algebraMap ℂ[X] (RatFunc ℂ) q ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℂ)).mpr hq
  rw [ratFuncDeriv.leibniz_div, smul_eq_mul, smul_eq_mul]; field_simp [hq']; ring

/-- `laurentAtFinite σ` intertwines `ratFuncDeriv` with `laurentDeriv`. -/
theorem laurentAtFinite_ratFuncDeriv (σ : ℂ) (r : RatFunc ℂ) :
    laurentAtFinite σ (ratFuncDeriv r) = laurentDeriv (laurentAtFinite σ r) := by
  have hpoly (p : ℂ[X]) :
      laurentAtFinite σ (ratFuncDeriv (algebraMap ℂ[X] (RatFunc ℂ) p)) =
        laurentDeriv (laurentAtFinite σ (algebraMap ℂ[X] (RatFunc ℂ) p)) := by
    rw [ratFuncDeriv_algebraMap, laurentAtFinite_algebraMap, laurentAtFinite_algebraMap,
      laurentDeriv_def, TauCeti.laurentSeriesDerivation_apply, ← PowerSeries.coe_derivative,
      PowerSeries.derivative_coe]
    congr 2
    rw [Polynomial.taylor_apply, Polynomial.taylor_apply, Polynomial.derivative_comp,
      Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_C, add_zero,
      one_mul]
  refine RatFunc.induction_on' r fun p q hq ↦ ?_
  rw [RatFunc.mk_eq_div, ratFuncDeriv_div p q hq, map_div₀, map_sub, map_mul, map_mul, map_pow,
    hpoly p, hpoly q, map_div₀, laurentDeriv_div]

/-- `laurentAtInfty` intertwines `ratFuncDeriv` with `-(single 2 1) * laurentDeriv`. -/
theorem laurentAtInfty_ratFuncDeriv (r : RatFunc ℂ) :
    laurentAtInfty (ratFuncDeriv r) =
      -(HahnSeries.single (2 : ℤ) (1 : ℂ)) * laurentDeriv (laurentAtInfty r) := by
  have hX : laurentAtInfty (ratFuncDeriv RatFunc.X) =
      -(HahnSeries.single (2 : ℤ) (1 : ℂ)) * laurentDeriv (laurentAtInfty RatFunc.X) := by
    rw [ratFuncDeriv_X, map_one, laurentAtInfty_X]
    ext m
    rw [neg_mul, HahnSeries.coeff_neg, HahnSeries.coeff_single_mul, one_mul, laurentDeriv_coeff,
      HahnSeries.coeff_single, HahnSeries.coeff_one]
    simp only [show m - 2 + 1 = -1 ↔ m = 0 by omega]
    split_ifs with hm
    · subst hm; norm_num
    · simp
  have hpoly (p : ℂ[X]) :
      laurentAtInfty (ratFuncDeriv (algebraMap ℂ[X] (RatFunc ℂ) p)) =
        -(HahnSeries.single (2 : ℤ) (1 : ℂ)) *
          laurentDeriv (laurentAtInfty (algebraMap ℂ[X] (RatFunc ℂ) p)) := by
    induction p using Polynomial.induction_on with
    | C c =>
      rw [ratFuncDeriv_algebraMap, Polynomial.derivative_C, map_zero, map_zero,
        RatFunc.algebraMap_C, laurentAtInfty_C, (laurentDeriv_eq_zero_iff _).mpr ⟨c, rfl⟩,
        mul_zero]
    | add p₁ p₂ h₁ h₂ => simp only [map_add, h₁, h₂, mul_add]
    | monomial n c h =>
      rw [pow_succ, ← mul_assoc]
      set q₀ : ℂ[X] := Polynomial.C c * Polynomial.X ^ n
      have hmul : algebraMap ℂ[X] (RatFunc ℂ) (q₀ * Polynomial.X) =
          algebraMap ℂ[X] (RatFunc ℂ) q₀ * RatFunc.X := by rw [map_mul, RatFunc.algebraMap_X]
      rw [hmul, ratFuncDeriv.leibniz, smul_eq_mul, smul_eq_mul, map_add,
        map_mul laurentAtInfty, map_mul laurentAtInfty, h, hX, map_mul laurentAtInfty,
        laurentDeriv.leibniz, smul_eq_mul, smul_eq_mul]; ring
  refine RatFunc.induction_on' r fun p q hq ↦ ?_
  rw [RatFunc.mk_eq_div, ratFuncDeriv_div p q hq, map_div₀, map_sub, map_mul, map_mul, map_pow,
    hpoly p, hpoly q, map_div₀, laurentDeriv_div]; ring

/-! ### Residues of rational functions and the Residue Sum Theorem -/

/-- Residue of `r : RatFunc ℂ` at a finite point `σ : ℂ`. -/
noncomputable def ratFuncResFinite (r : RatFunc ℂ) (σ : ℂ) : ℂ :=
  (laurentAtFinite σ r).coeff (-1)

/-- Definitional formula for `ratFuncResFinite r σ`. -/
theorem ratFuncResFinite_def (r : RatFunc ℂ) (σ : ℂ) :
    ratFuncResFinite r σ = (laurentAtFinite σ r).coeff (-1) := by rfl

/-- Residue of `r : RatFunc ℂ` at `∞`, defined as `-coeff 1 (laurentAtInfty r)`. -/
noncomputable def ratFuncResInfty (r : RatFunc ℂ) : ℂ :=
  -((laurentAtInfty r).coeff 1)

/-- Definitional formula for `ratFuncResInfty r`. -/
theorem ratFuncResInfty_def (r : RatFunc ℂ) :
    ratFuncResInfty r = -((laurentAtInfty r).coeff 1) := by rfl

private theorem ratFuncResFinite_div_X_sub_C_pow (c a σ : ℂ) (k : ℕ) :
    ratFuncResFinite (RatFunc.C c / (RatFunc.X - RatFunc.C a) ^ (k + 1)) σ =
      if a = σ ∧ k = 0 then c else 0 := by
  simp only [ratFuncResFinite, map_div₀, map_pow, map_sub, laurentAtFinite_C, laurentAtFinite_X]
  by_cases hσ : a = σ
  · subst hσ
    rw [show HahnSeries.C a + HahnSeries.single (1 : ℤ) (1 : ℂ) - HahnSeries.C a =
          HahnSeries.single (1 : ℤ) (1 : ℂ) by ring,
      HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one, div_eq_mul_inv,
      HahnSeries.inv_single, inv_one, HahnSeries.C_apply, HahnSeries.single_mul_single,
      zero_add, mul_one, HahnSeries.coeff_single]
    rcases k with _ | k
    · simp
    · simp only [Nat.succ_ne_zero, and_false, ↓reduceIte]; exact ite_eq_right (by omega)
  · let u : PowerSeries ℂ := PowerSeries.C (σ - a) + PowerSeries.X
    have hu : IsUnit u :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [u, sub_ne_zero.mpr (Ne.symm hσ)])
    obtain ⟨v, hv⟩ := hu
    have hu_eq : HahnSeries.C σ + HahnSeries.single (1 : ℤ) (1 : ℂ) - HahnSeries.C a =
        HahnSeries.ofPowerSeries ℤ ℂ u := by
      simp only [u, map_add, HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X, map_sub]
      ring
    have hv_pow : (HahnSeries.ofPowerSeries ℤ ℂ (u ^ (k + 1)))⁻¹ =
        HahnSeries.ofPowerSeries ℤ ℂ ((v⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) ^ (k + 1) := by
      rw [← hv, ← map_pow, ← Units.val_pow_eq_pow_val]
      refine inv_eq_of_mul_eq_one_right ?_
      rw [← map_mul, Units.val_pow_eq_pow_val, ← mul_pow, Units.mul_inv, one_pow, map_one]
    rw [hu_eq, ← map_pow, div_eq_mul_inv, hv_pow, ← map_pow, ← HahnSeries.ofPowerSeries_C,
      ← map_mul, PowerSeries.coeff_coe]; simp [hσ]

private theorem ratFuncResInfty_div_X_sub_C_pow (c a : ℂ) (k : ℕ) :
    ratFuncResInfty (RatFunc.C c / (RatFunc.X - RatFunc.C a) ^ (k + 1)) =
      if k = 0 then -c else 0 := by
  simp only [ratFuncResInfty, map_div₀, map_pow, map_sub, laurentAtInfty_C, laurentAtInfty_X]
  let u : PowerSeries ℂ := 1 - PowerSeries.C a * PowerSeries.X
  have hu : IsUnit u := PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [u])
  obtain ⟨v, hv⟩ := hu
  have hu_eq : HahnSeries.single (-1 : ℤ) (1 : ℂ) - HahnSeries.C a =
      HahnSeries.single (-1 : ℤ) (1 : ℂ) * HahnSeries.ofPowerSeries ℤ ℂ u := by
    simp only [u, map_sub, map_one, map_mul, HahnSeries.ofPowerSeries_C,
      HahnSeries.ofPowerSeries_X, mul_sub, mul_one]
    rw [mul_comm (HahnSeries.C a), ← mul_assoc, HahnSeries.single_mul_single, neg_add_cancel,
      mul_one, HahnSeries.C_apply, HahnSeries.single_zero_one, one_mul]
  have hv_pow : (HahnSeries.ofPowerSeries ℤ ℂ (u ^ (k + 1)))⁻¹ =
      HahnSeries.ofPowerSeries ℤ ℂ (((v⁻¹ : (PowerSeries ℂ)ˣ) ^ (k + 1) : (PowerSeries ℂ)ˣ) :
        PowerSeries ℂ) := by
    rw [← hv]; refine inv_eq_of_mul_eq_one_right ?_
    rw [← map_mul, Units.val_pow_eq_pow_val, ← mul_pow, Units.mul_inv, one_pow, map_one]
  rw [hu_eq, mul_pow, HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_neg_one, ← map_pow,
    div_eq_mul_inv, mul_inv, HahnSeries.inv_single, inv_one, neg_neg, hv_pow, ← mul_assoc,
    mul_comm (HahnSeries.C c), mul_assoc, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_single_mul,
    one_mul, HahnSeries.coeff_smul, smul_eq_mul]
  rcases k with _ | k
  · simp only [↓reduceIte, zero_add, Nat.cast_one, pow_one, sub_self]
    have hc0 : PowerSeries.constantCoeff ((v⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) = 1 := by
      have hmul : PowerSeries.constantCoeff u *
          PowerSeries.constantCoeff ((v⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) = 1 := by
        rw [← map_mul, ← hv, Units.mul_inv, map_one]
      simpa [u] using hmul
    rw [PowerSeries.coeff_coe]; simp [PowerSeries.coeff_zero_eq_constantCoeff, hc0]
  · rw [PowerSeries.coeff_coe, ite_eq_left (by omega : (1 : ℤ) - ((k + 1 + 1 : ℕ) : ℤ) < 0),
      mul_zero, neg_zero]; simp

/-- **Residue Sum Theorem for `RatFunc ℂ`**: for any `r : RatFunc ℂ`, there exists a finite set
`S₀` outside which `ratFuncResFinite r σ = 0`, and for every `S ⊇ S₀`,
`(∑ σ ∈ S, ratFuncResFinite r σ) + ratFuncResInfty r = 0`. -/
theorem sum_ratFuncRes_eq_zero (r : RatFunc ℂ) :
    ∃ S₀ : Finset ℂ, (∀ σ ∉ S₀, ratFuncResFinite r σ = 0) ∧
      ∀ S : Finset ℂ, S₀ ⊆ S → (∑ σ ∈ S, ratFuncResFinite r σ) + ratFuncResInfty r = 0 := by
  classical
  let S₀ : Finset ℂ := r.denom.roots.toFinset
  let g : ℂ → ℂ[X] := fun a ↦ Polynomial.X - Polynomial.C a
  let n : ℂ → ℕ := fun a ↦ r.denom.roots.count a
  have hden : r.denom = ∏ a ∈ S₀, g a ^ n a := by
    rw [(IsAlgClosed.splits r.denom).eq_prod_roots_of_monic (RatFunc.monic_denom r)]
    exact Finset.prod_multiset_map_count r.denom.roots g
  have hcop : Set.Pairwise (S₀ : Set ℂ) fun a b ↦ IsCoprime (g a) (g b) := fun a _ b _ hab ↦
    ⟨-Polynomial.C (a - b)⁻¹, Polynomial.C (a - b)⁻¹, by
      calc -Polynomial.C (a - b)⁻¹ * (Polynomial.X - Polynomial.C a) +
            Polynomial.C (a - b)⁻¹ * (Polynomial.X - Polynomial.C b)
          = Polynomial.C ((a - b)⁻¹ * (a - b)) := by simp only [map_mul, map_sub]; ring
        _ = 1 := by rw [inv_mul_cancel₀ (sub_ne_zero.mpr hab), map_one]⟩
  let gi : ℂ → RatFunc ℂ := fun a ↦ (algebraMap ℂ[X] (RatFunc ℂ) (g a))⁻¹
  have hgi : ∀ a ∈ S₀, gi a * algebraMap ℂ[X] (RatFunc ℂ) (g a) = 1 := fun a _ ↦
    inv_mul_cancel₀ ((map_ne_zero_iff _ (RatFunc.algebraMap_injective ℂ)).mpr
      (Polynomial.X_sub_C_ne_zero a))
  obtain ⟨q, rem, hdeg, hr_eq⟩ :=
    Polynomial.mul_prod_pow_inverse_eq_quo_add_sum_rem_mul_pow_inverse
      (K := RatFunc ℂ) r.num (fun a _ ↦ Polynomial.monic_X_sub_C a) hcop n hgi
  have hr_lhs : r = algebraMap ℂ[X] (RatFunc ℂ) r.num * ∏ a ∈ S₀, gi a ^ n a := by
    conv_lhs => rw [← RatFunc.num_div_denom r, hden, map_prod]
    simp only [map_pow, div_eq_mul_inv, gi, Finset.prod_inv_distrib, inv_pow]
  rw [← hr_lhs] at hr_eq
  have hterm : ∀ a ∈ S₀, ∀ j : Fin (n a),
      algebraMap ℂ[X] (RatFunc ℂ) (rem a j) * gi a ^ (j.1 + 1) =
        RatFunc.C ((rem a j).coeff 0) / (RatFunc.X - RatFunc.C a) ^ (j.1 + 1) := by
    intro a ha j
    have hlt := hdeg a ha j; rw [Polynomial.degree_X_sub_C a] at hlt
    have hrem : rem a j = Polynomial.C ((rem a j).coeff 0) :=
      Polynomial.eq_C_of_degree_le_zero <| by
        cases hd : (rem a j).degree with
        | bot => exact bot_le
        | coe d => rw [hd] at hlt; simp [Nat.lt_one_iff.mp (WithBot.coe_lt_coe.mp hlt)]
    conv_lhs => rw [hrem]
    rw [RatFunc.algebraMap_C, div_eq_mul_inv]; congr 1
    change (algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X - Polynomial.C a))⁻¹ ^ (j.1 + 1) = _
    rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, inv_pow]
  have hres_fin (σ : ℂ) : ratFuncResFinite r σ =
      ∑ a ∈ S₀, ∑ j : Fin (n a), if a = σ ∧ j.1 = 0 then (rem a j).coeff 0 else 0 := by
    have hq0 : (laurentAtFinite σ (algebraMap ℂ[X] (RatFunc ℂ) q)).coeff (-1) = 0 :=
      HahnSeries.coeff_eq_zero_of_lt_orderTop
        (lt_of_lt_of_le (by decide : ((-1 : ℤ) : WithTop ℤ) < 0)
          (zero_le_orderTop_laurentAtFinite_algebraMap σ q))
    simp only [ratFuncResFinite, hr_eq, map_add, map_sum, HahnSeries.coeff_add,
      HahnSeries.coeff_sum, hq0, zero_add]
    exact Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun j _ ↦ by
      simpa [ratFuncResFinite] using
        congrArg (fun x ↦ ratFuncResFinite x σ) (hterm a ha j) |>.trans
          (ratFuncResFinite_div_X_sub_C_pow _ a σ j.1)
  have hres_inf : ratFuncResInfty r =
      ∑ a ∈ S₀, ∑ j : Fin (n a), if j.1 = 0 then -((rem a j).coeff 0) else 0 := by
    have hq0 : (laurentAtInfty (algebraMap ℂ[X] (RatFunc ℂ) q)).coeff 1 = 0 := by
      rw [laurentAtInfty_algebraMap, HahnSeries.coeff_sum]
      exact Finset.sum_eq_zero fun k _ ↦ HahnSeries.coeff_single_of_ne (by omega)
    simp only [ratFuncResInfty, hr_eq, map_add, map_sum, HahnSeries.coeff_add,
      HahnSeries.coeff_sum, hq0, zero_add, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun j _ ↦ by
      simpa [ratFuncResInfty] using
        (congrArg ratFuncResInfty (hterm a ha j)).trans (ratFuncResInfty_div_X_sub_C_pow _ a j.1)
  refine ⟨S₀, fun σ hσ ↦ ?_, fun S hS ↦ ?_⟩
  · rw [hres_fin σ]
    exact Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun j _ ↦ by
      simp [show a ≠ σ from fun heq ↦ hσ (heq ▸ ha)]
  · simp_rw [hres_fin]; rw [Finset.sum_comm]
    have hinner : ∀ a ∈ S₀,
        (∑ σ ∈ S, ∑ j : Fin (n a), if a = σ ∧ j.1 = 0 then (rem a j).coeff 0 else 0) =
          ∑ j : Fin (n a), if j.1 = 0 then (rem a j).coeff 0 else 0 := fun a ha ↦ by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j.1 = 0 <;> simp [hj, hS ha]
    rw [Finset.sum_congr rfl hinner, hres_inf, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j _ ↦ by by_cases hj : j.1 = 0 <;> simp [hj]

/-- Residue extraction at `∞`: if `W ≠ 0` and
`inftyDeriv W = Polynomial.C (laurentAtInfty r) * W`, then `W = Polynomial.C w` with `w ≠ 0` and
`ratFuncResInfty r = (w.order : ℂ)`. -/
theorem inftyDeriv_div_mem_laurent {W : LogLaurent} (hW : W ≠ 0) {r : RatFunc ℂ}
    (h : inftyDeriv W = Polynomial.C (laurentAtInfty r) * W) :
    ∃ w : LaurentSeries ℂ, w ≠ 0 ∧ W = Polynomial.C w ∧ ratFuncResInfty r = (w.order : ℂ) := by
  rw [inftyDeriv_apply] at h
  have hlog : logDeriv W =
      Polynomial.C (HahnSeries.single (-2 : ℤ) (-1 : ℂ) * laurentAtInfty r) * W := by
    have hmul := congrArg (Polynomial.C (HahnSeries.single (-2 : ℤ) (-1 : ℂ)) * ·) h
    have hid : Polynomial.C (HahnSeries.single (-2 : ℤ) (-1 : ℂ)) *
        (-(Polynomial.C (HahnSeries.single (2 : ℤ) (1 : ℂ))) * logDeriv W) = logDeriv W := by
      rw [neg_mul, mul_neg, ← mul_assoc, ← map_mul, HahnSeries.single_mul_single]; simp
    rw [hid, ← mul_assoc, ← map_mul] at hmul; exact hmul
  obtain ⟨w, hw0, hW_eq, hres⟩ := logDeriv_div_mem_laurent hW hlog
  refine ⟨w, hw0, hW_eq, ?_⟩
  rw [← hres, HahnSeries.coeff_single_mul, ratFuncResInfty_def]; simp

end Papers.arxiv_2109_10136
