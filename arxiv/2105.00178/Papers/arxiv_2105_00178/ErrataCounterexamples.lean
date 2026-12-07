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

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.RatFunc.Basic
public import Papers.arxiv_2105_00178.Applications

import PaperLib.FieldTheory.FunctionField.GoppaCode
import Mathlib.FieldTheory.RatFunc.Degree
import Papers.arxiv_2105_00178.Hermitian
import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree
import TauCeti.FieldTheory.FunctionField.Place.ConstantField
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.RiemannRoch.RatFunc

/-!
# Compiling Counterexamples for Source Discrepancies

Constructs non-degenerate `PointedGoppaCode` and function-field coordinate counterexamples over
finite fields and rational function fields witnessing every source discrepancy documented in
`README.md#formalization-notes`, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2105_00178.erratum0_finrank_evalCode_requires_gamma_lt_n`: `γ = n = 2` witness
  with `finrank evalCode = 2 ≠ 3 = ℓ(G)`.
- `Papers.arxiv_2105_00178.erratum1_zero_received_word_genus_zero`,
  `Papers.arxiv_2105_00178.erratum1_witness_genus_zero_code`: nonexistence of an interpolator of
  degree `ρ ≤ n - γ + 2g - 1` for `r = 0` in genus `0`.
- `Papers.arxiv_2105_00178.erratum2_negative_rho_counterexample`: non-degenerate `[4, 2, 3]`
  Reed–Solomon witness over `𝔽_5` refuting the key equations and linear system at `ρ = -1` and
  refuting `0 ≤ ρ ≤ n - γ + 2g - 1` for `r = (1, 1, 1, 1) ≠ 0`.
- `Papers.arxiv_2105_00178.erratum3a_missing_gamma_in_div_sims`,
  `Papers.arxiv_2105_00178.erratum3b_canonical_divisor_qDivisor_and_systemRows`: nonzero-code
  and canonical-divisor witnesses for the Riemann–Roch dimension bounds.
- `Papers.arxiv_2105_00178.erratum4_lin_sys_fail_counterexample`: `[10, 5, 6]` Reed–Solomon
  witness over `𝔽_{11}` with nonzero received word `r` and `r`-interpolator `R = X^10` of degree
  `ρ = 6`, where `λ_1 = 0` exceeds the printed threshold yet `dim ker U = 1 < 2`.
- `Papers.arxiv_2105_00178.erratum5a_unbounded_failure_region`,
  `Papers.arxiv_2105_00178.erratum5b_decodingRadius_corollary_sign_and_strict_lt`: unboundedness
  of the failure region, `H_4` `decodingRadius = 29 ≠ 30`, and strict `decodingRadius < tauMaxBound`
  when `γ + ρ < n`.
- `Papers.arxiv_2105_00178.erratum6_asymptotics_zero_gamma_and_table1_row3`,
  `Papers.arxiv_2105_00178.erratum6b_asymptotics_gamma_eq_n_and_non_integer_johnson`: witnesses
  for `γ = 0`, `γ = n`, and non-integer Johnson radius `64 - 8√15` on `H_4`.
- `Papers.arxiv_2105_00178.erratum7_suzuki_rational_places`: Suzuki `S_1` (`q = 2`) over `𝔽_2`
  vs `𝔽_{16}` and `S_8` (`q = 8 > 2`) over `𝔽_{8^4}` (`> 65` rational places).

## Source correspondence

- `power-decoding-ag.tex` (`arXiv:2105.00178v2`, Sections 2–6):
  counterexamples justifying every repaired hypothesis and formula in `Papers/arxiv_2105_00178/`.

## Formalization Notes

- Full prose catalog and cross-references in `README.md#formalization-notes`.
-/

public section

open Filter Asymptotics Polynomial TauCeti.AlgebraicGeometry
open scoped Matrix

namespace Papers.arxiv_2105_00178

section RatFuncHelpers

local instance instFactPrimeFiveErr : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance instFactPrimeElevenErr : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance instFactPrimeTwentyThreeErr : Fact (Nat.Prime 23) := ⟨by decide⟩

private noncomputable def ratFuncRSCode (k : Type*) [Field k] {n : ℕ}
    (α : Fin n → k) (hα : Function.Injective α) (a : ℤ) :
    PointedGoppaCode k (RatFunc k) n where
  isFunctionField := TauCeti.IsFunctionField.ratFunc k
  places := fun i ↦ TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C (α i))
  places_injective := fun _ _ hij ↦ hα (TauCeti.Place.adicOfIrreducible_X_sub_C_injective hij)
  places_degree_eq_one := fun i ↦ TauCeti.Place.degree_adicOfIrreducible_X_sub_C (α i)
  inftyPlace := TauCeti.Place.infty k
  inftyPlace_degree_eq_one := TauCeti.Place.degree_infty k
  places_ne_inftyPlace := fun i ↦
    TauCeti.Place.adicOfIrreducible_ne_infty (irreducible_X_sub_C (α i))
  divisorG := a • WeilDivisor.ofPoint (TauCeti.Place.infty k)
  disjoint_support := by
    rw [Finset.disjoint_left]
    intro P hPG hPD
    rw [Finsupp.mem_support_iff] at hPG hPD
    have hPPinf : P = TauCeti.Place.infty k := by
      by_contra hne
      change (a • WeilDivisor.ofPoint (TauCeti.Place.infty k)).coeff P ≠ 0 at hPG
      rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hne, mul_zero] at hPG
      exact hPG rfl
    subst hPPinf
    exact hPD (TauCeti.Divisor.coeff_goppaEvalDivisor_of_forall_ne fun i ↦
      (TauCeti.Place.adicOfIrreducible_ne_infty (irreducible_X_sub_C (α i))).symm)

private lemma ratFuncRSCode_genus (k : Type*) [Field k] {n : ℕ}
    (α : Fin n → k) (hα : Function.Injective α) (a : ℤ) :
    (ratFuncRSCode k α hα a).genus = 0 := by
  rw [PointedGoppaCode.genus_def]
  exact TauCeti.genus_ratFunc k

private lemma ratFuncRSCode_gamma (k : Type*) [Field k] {n : ℕ}
    (α : Fin n → k) (hα : Function.Injective α) (a : ℤ) :
    (ratFuncRSCode k α hα a).gamma = a := by
  rw [PointedGoppaCode.gamma_def]
  dsimp only [ratFuncRSCode]
  rw [TauCeti.Divisor.degree_zsmul, TauCeti.Divisor.degree_ofPoint,
    TauCeti.Place.degree_infty, Nat.cast_one, mul_one]

private lemma ratFunc_algebraMap_poly_mem_riemannRochSpace_infty {k : Type*} [Field k]
    (p : k[X]) {m : ℤ} (hdeg : (p.natDegree : ℤ) ≤ m) :
    algebraMap k[X] (RatFunc k) p ∈
      TauCeti.riemannRochSpace (m • WeilDivisor.ofPoint (TauCeti.Place.infty k)) := by
  by_cases hp : p = 0
  · subst hp
    simp
  have hne : algebraMap k[X] (RatFunc k) p ≠ 0 := by
    intro h0
    exact hp (RatFunc.algebraMap_injective k (by simpa using h0))
  refine (TauCeti.mem_riemannRochSpace_zsmul_ofPoint_iff hne).mpr ⟨?_, ?_⟩
  · rw [TauCeti.Place.ord_infty, RatFunc.intDegree_polynomial]
    omega
  · intro Q hQ
    rcases TauCeti.Place.eq_infty_or_exists_eq_ofPrime Q with rfl | ⟨𝔭, rfl⟩
    · exact absurd rfl hQ
    · exact (TauCeti.Place.mem_integers_iff_ord_nonneg _).mp
        (TauCeti.Place.algebraMap_mem_integers_ofPrime k (RatFunc k) 𝔭 p)

private lemma ratFunc_dim_zsmul_infty {k : Type*} [Field k] (m : ℤ) :
    (TauCeti.Divisor.dim (m • WeilDivisor.ofPoint (TauCeti.Place.infty k)) : ℤ) =
      if m < 0 then 0 else m + 1 := by
  have hF := TauCeti.IsFunctionField.ratFunc k
  have hic := (TauCeti.Place.infty k).isIntegrallyClosedIn_of_degree_eq_one
    (TauCeti.Place.degree_infty k)
  have hg := TauCeti.genus_ratFunc k
  have hdeg : TauCeti.Divisor.degree (m • WeilDivisor.ofPoint (TauCeti.Place.infty k)) = m := by
    rw [TauCeti.Divisor.degree_zsmul, TauCeti.Divisor.degree_ofPoint,
      TauCeti.Place.degree_infty, Nat.cast_one, mul_one]
  split_ifs with hm
  · have h0 := TauCeti.Divisor.dim_eq_zero_of_degree_neg hF (by rw [hdeg]; exact hm)
    rw [h0]; rfl
  · have hrr := TauCeti.Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
      hF hic (by rw [hdeg, hg]; omega)
    rw [hdeg, hg] at hrr
    omega

private lemma ratFuncRSCode_evalWord_poly {k : Type*} [Field k] {n : ℕ}
    (α : Fin n → k) (hα : Function.Injective α) (a : ℤ) (p : k[X]) (i : Fin n) :
    (ratFuncRSCode k α hα a).evalWord (algebraMap k[X] (RatFunc k) p) i = p.eval (α i) := by
  let C := ratFuncRSCode k α hα a
  have hmem : algebraMap k[X] (RatFunc k) p ∈ (C.places i).integers := by
    change algebraMap k[X] (RatFunc k) p ∈
      (TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C (α i))).integers
    rw [TauCeti.Place.adicOfIrreducible_def]
    exact TauCeti.Place.algebraMap_mem_integers_ofPrime k (RatFunc k) _ p
  rw [C.evalWord_apply_of_mem_integers hmem]
  exact TauCeti.Place.evalAtRational_algebraMap_polynomial_adicOfIrreducible_X_sub_C (α i) p

private lemma zmod_cast_fin_injective {p n : ℕ} [Fact (Nat.Prime p)] (hn : n ≤ p) :
    Function.Injective (fun i : Fin n ↦ (i.1 : ZMod p)) := by
  intro i j hij
  have hi : i.1 < p := lt_of_lt_of_le i.2 hn
  have hj : j.1 < p := lt_of_lt_of_le j.2 hn
  have hval := congrArg ZMod.val hij
  rw [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at hval
  exact Fin.ext hval

/-- When `γ ≥ n`, `dim_k C_L(D, G)` can be strictly less than `ℓ(G)`: on a genus-0 rational
evaluation code over `𝔽_5` of length `n = 2` with `G = 2 P_∞` (`γ = 2`),
`finrank (ZMod 5) C.evalCode = 2 ≠ 3 = ℓ(G)`. -/
theorem erratum0_finrank_evalCode_requires_gamma_lt_n :
    ∃ (_ : Fact (Nat.Prime 5)),
    ∃ C : PointedGoppaCode (ZMod 5) (RatFunc (ZMod 5)) 2,
      C.genus = 0 ∧ C.gamma = 2 ∧
      Module.finrank (ZMod 5) C.evalCode = 2 ∧ C.divisorG.dim = 3 ∧
      Module.finrank (ZMod 5) C.evalCode ≠ C.divisorG.dim := by
  let C := ratFuncRSCode (ZMod 5) (fun i : Fin 2 ↦ (i.1 : ZMod 5))
    (zmod_cast_fin_injective (by decide)) 2
  have hg : C.genus = 0 := ratFuncRSCode_genus (ZMod 5) _ _ 2
  have hγ : C.gamma = 2 := ratFuncRSCode_gamma (ZMod 5) _ _ 2
  have hdimG : C.divisorG.dim = 3 := by
    have h := ratFunc_dim_zsmul_infty (k := ZMod 5) 2
    dsimp only [C, ratFuncRSCode]
    omega
  have hdimSub : (C.divisorG - C.evalDivisor).dim = 1 := by
    have hF := C.isFunctionField
    have hic := C.isIntegrallyClosedIn
    have hdeg : TauCeti.Divisor.degree (C.divisorG - C.evalDivisor) = 0 := by
      rw [TauCeti.Divisor.degree_sub, ← C.gamma_def, C.degree_evalDivisor, hγ]
      norm_num
    have hrr := TauCeti.Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
      hF hic (by rw [hdeg, ← C.genus_def, hg]; omega)
    rw [hdeg, ← C.genus_def, hg] at hrr
    omega
  have hfin : Module.finrank (ZMod 5) C.evalCode = 2 := by
    rw [C.finrank_evalCode, hdimG, hdimSub]
  exact ⟨⟨by decide⟩, C, hg, hγ, hfin, hdimG, by omega⟩

/-- Whenever `C.genus = 0`, the zero received word `r = 0` admits no `r`-interpolator of degree
`ρ ≤ n - γ + 2g - 1 = n - γ - 1`. -/
theorem erratum1_zero_received_word_genus_zero {k F : Type*} [Field k] [Field F] [Algebra k F]
    {n : ℕ} (C : PointedGoppaCode k F n) (hg : C.genus = 0) {ρ : ℤ}
    (hρ : ρ ≤ (n : ℤ) - C.gamma + 2 * (C.genus : ℤ) - 1) (R : F) :
    ¬ C.IsInterpolator 0 ρ R := by
  intro hR
  have hR0 : R ≠ 0 := C.isInterpolator_ne_zero hR
  rcases (C.isInterpolator_def 0 ρ R).mp hR with ⟨hmem, _, heval⟩
  have hcoeff_all : ∀ i : Fin n,
      (C.divisorG + ρ • WeilDivisor.ofPoint C.inftyPlace).coeff (C.places i) = 0 := fun i ↦ by
    rw [WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul, C.coeff_divisorG_eq_zero i,
      WeilDivisor.coeff_ofPoint_of_ne (C.places_ne_inftyPlace i), mul_zero, add_zero]
  have hmem_sub : R ∈ TauCeti.riemannRochSpace
      (C.divisorG + ρ • WeilDivisor.ofPoint C.inftyPlace - C.evalDivisor) := by
    refine (TauCeti.mem_riemannRochSpace_iff_neg_le_ord hR0).mpr fun Q ↦ ?_
    have hQ := (TauCeti.mem_riemannRochSpace_iff_neg_le_ord hR0).mp hmem Q
    rw [WeilDivisor.coeff_sub]
    by_cases hQP : ∃ i : Fin n, Q = C.places i
    · obtain ⟨i, rfl⟩ := hQP
      have hevi := heval i
      have hmem_i : R ∈ (C.places i).integers :=
        TauCeti.Divisor.mem_integers_of_mem_riemannRochSpace (hcoeff_all i) hmem
      rw [Pi.zero_apply, C.evalWord_apply_of_mem_integers hmem_i] at hevi
      have hlt1 : (C.places i).valuation R < 1 :=
        (TauCeti.Place.evalAtRational_eq_zero_iff_valuation_lt_one
          (C.places_degree_eq_one i) ⟨R, hmem_i⟩).mp hevi
      have hord_pos : 0 < (C.places i).ord R :=
        ((C.places i).valuation_lt_one_iff_ord_pos hR0).mp hlt1
      have hD_coeff : C.evalDivisor.coeff (C.places i) = 1 := C.coeff_evalDivisor_apply i
      have hci := hcoeff_all i
      omega
    · push Not at hQP
      have hD_coeff : C.evalDivisor.coeff Q = 0 := C.coeff_evalDivisor_of_forall_ne hQP
      omega
  have hdeg_nonneg : 0 ≤ TauCeti.Divisor.degree
      (C.divisorG + ρ • WeilDivisor.ofPoint C.inftyPlace - C.evalDivisor) := by
    by_contra hneg
    push Not at hneg
    have hdim0 := TauCeti.Divisor.dim_eq_zero_of_degree_neg C.isFunctionField hneg
    have hbot :=
      (TauCeti.Divisor.dim_eq_zero_iff_riemannRochSpace_eq_bot C.isFunctionField _).mp hdim0
    rw [hbot, Submodule.mem_bot] at hmem_sub
    exact hR0 hmem_sub
  rw [TauCeti.Divisor.degree_sub, TauCeti.Divisor.degree_add, TauCeti.Divisor.degree_zsmul,
    TauCeti.Divisor.degree_ofPoint, C.inftyPlace_degree_eq_one, C.degree_evalDivisor,
    ← C.gamma_def] at hdeg_nonneg
  omega

/-- Concrete non-degenerate genus-0 witness (`n = 2, γ = 1` over `𝔽_5`) where the zero received
word `r = 0` admits no interpolator of degree `ρ ≤ n - γ + 2g - 1 = 0`. -/
theorem erratum1_witness_genus_zero_code :
    ∃ (_ : Fact (Nat.Prime 5)),
    ∃ C : PointedGoppaCode (ZMod 5) (RatFunc (ZMod 5)) 2,
      C.genus = 0 ∧ C.gamma = 1 ∧
      ∀ ρ : ℤ, ρ ≤ (2 : ℤ) - C.gamma + 2 * (C.genus : ℤ) - 1 →
        ∀ R : RatFunc (ZMod 5), ¬ C.IsInterpolator 0 ρ R := by
  let C := ratFuncRSCode (ZMod 5) (fun i : Fin 2 ↦ (i.1 : ZMod 5))
    (zmod_cast_fin_injective (by decide)) 1
  exact ⟨⟨by decide⟩, C, ratFuncRSCode_genus (ZMod 5) _ _ 1, ratFuncRSCode_gamma (ZMod 5) _ _ 1,
    fun _ hρ R ↦ erratum1_zero_received_word_genus_zero C
      (ratFuncRSCode_genus (ZMod 5) _ _ 1) hρ R⟩

/-- Non-degenerate counterexample showing why `0 ≤ ρ` is required for the key equations and linear
system, and why `exists_isInterpolator_nonneg` relaxes `n - γ + 2g - 1` to `max 0 (n - γ + 2g)`:
on the `[4, 2, 3]` Reed–Solomon code over `𝔽_5` (`n = 4, G = P_∞, γ = 1, g = 0`) with message
`f = X`, error `e = (1, 0, -1, -2)`, received word `r = (1, 1, 1, 1) ≠ 0`, interpolator `R = 1` of
degree `ρ = -1`, `s = t = 1`, `λ_1 = 3`, and error locator `Λ = X(X - 2)(X - 3)`:
all hypotheses (`IsDecodingSolution`, `IsInterpolator`, `IsErrorLocator`) hold while
(1) `f - R ∉ L(G + ρ P_∞ - D + E)`, (2) `Λ * f - Λ * R ∉ L(Q_1 - D)`, (3) `1 ∉ L(Q_1 - V_1)`, and
(4) `r` admits no interpolator with `0 ≤ ρ ≤ n - γ + 2g - 1 = 2`. -/
theorem erratum2_negative_rho_counterexample :
    ∃ (_ : Fact (Nat.Prime 5)),
    ∃ (C : PointedGoppaCode (ZMod 5) (RatFunc (ZMod 5)) 4)
      (f : RatFunc (ZMod 5)) (e r : Fin 4 → ZMod 5) (R Λ : RatFunc (ZMod 5)),
      C.genus = 0 ∧ C.gamma = 1 ∧ r ≠ 0 ∧
      C.IsDecodingSolution r f e ∧
      C.IsInterpolator r (-1 : ℤ) R ∧
      C.IsErrorLocator e 1 3 Λ ∧
      (f - R ∉ TauCeti.riemannRochSpace
        (C.divisorG + (-1 : ℤ) • WeilDivisor.ofPoint C.inftyPlace -
          C.evalDivisor + C.errorDivisor e)) ∧
      (Λ * f - Λ * R ∉ TauCeti.riemannRochSpace (C.qDivisor 3 (-1) 1 - C.evalDivisor)) ∧
      ((1 : RatFunc (ZMod 5)) ∉ TauCeti.riemannRochSpace (C.qDivisor 3 (-1) 1 - C.vDivisor 3 1)) ∧
      (∀ ρ : ℤ, 0 ≤ ρ → ρ ≤ (4 : ℤ) - C.gamma + 2 * (C.genus : ℤ) - 1 →
        ∀ R' : RatFunc (ZMod 5), ¬ C.IsInterpolator r ρ R') := by
  let K := ZMod 5
  let α : Fin 4 → K := fun i ↦ (i.1 : K)
  have hα : Function.Injective α := zmod_cast_fin_injective (by decide)
  let C := ratFuncRSCode K α hα 1
  have hg : C.genus = 0 := ratFuncRSCode_genus K α hα 1
  have hγ : C.gamma = 1 := ratFuncRSCode_gamma K α hα 1
  let f : RatFunc K := algebraMap K[X] (RatFunc K) Polynomial.X
  let e : Fin 4 → K := fun i ↦ (1 : K) - (i.1 : K)
  let r : Fin 4 → K := fun _ ↦ (1 : K)
  let R : RatFunc K := (1 : RatFunc K)
  let pΛ : K[X] := Polynomial.X * (Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C 3)
  let Λ : RatFunc K := algebraMap K[X] (RatFunc K) pΛ
  have hr0 : r ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
  have hfG : f ∈ TauCeti.riemannRochSpace C.divisorG :=
    ratFunc_algebraMap_poly_mem_riemannRochSpace_infty Polynomial.X (by simp)
  have hsol : C.IsDecodingSolution r f e := by
    rw [C.isDecodingSolution_def]
    refine ⟨hfG, funext fun i ↦ ?_⟩
    rw [Pi.add_apply, ratFuncRSCode_evalWord_poly]
    simp [r, e, α]
  have hR_one : R = algebraMap K[X] (RatFunc K) 1 := (map_one _).symm
  have hG_m1 : C.divisorG + (-1 : ℤ) • WeilDivisor.ofPoint C.inftyPlace =
      (0 : ℤ) • WeilDivisor.ofPoint (TauCeti.Place.infty K) := by
    dsimp only [C, ratFuncRSCode]
    rw [← add_zsmul]
    norm_num
  have hG_m2 : C.divisorG + ((-1 : ℤ) - 1) • WeilDivisor.ofPoint C.inftyPlace =
      (-1 : ℤ) • WeilDivisor.ofPoint (TauCeti.Place.infty K) := by
    dsimp only [C, ratFuncRSCode]
    rw [← add_zsmul]
    norm_num
  have hinterp : C.IsInterpolator r (-1 : ℤ) R := by
    rw [C.isInterpolator_def]
    refine ⟨?_, ?_, fun i ↦ ?_⟩
    · rw [hG_m1, hR_one]
      exact ratFunc_algebraMap_poly_mem_riemannRochSpace_infty 1 (by simp)
    · rw [hG_m2]
      intro hmem
      have hord :=
        ((TauCeti.mem_riemannRochSpace_zsmul_ofPoint_iff (one_ne_zero : R ≠ 0)).mp hmem).1
      rw [TauCeti.Place.ord_one] at hord
      omega
    · rw [hR_one, ratFuncRSCode_evalWord_poly]
      simp [r]
  have hΛ_eq : Λ = RatFunc.X * (RatFunc.X - RatFunc.C 2) * (RatFunc.X - RatFunc.C 3) := by
    dsimp only [Λ, pΛ]
    rw [map_mul, map_mul, map_sub, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
      RatFunc.algebraMap_C]
  have hX0 : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have hX_sub_ne : ∀ c : K, (RatFunc.X - RatFunc.C c : RatFunc K) ≠ 0 := fun c h0 ↦ by
    have h1 : algebraMap K[X] (RatFunc K) (Polynomial.X - Polynomial.C c) =
        algebraMap K[X] (RatFunc K) 0 := by
      rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, map_zero]
      exact h0
    have h2 := congrArg (fun p : K[X] ↦ p.coeff 1) (RatFunc.algebraMap_injective K h1)
    simp at h2
  have hX2_0 : (RatFunc.X - RatFunc.C (2 : K) : RatFunc K) ≠ 0 := hX_sub_ne 2
  have hX3_0 : (RatFunc.X - RatFunc.C (3 : K) : RatFunc K) ≠ 0 := hX_sub_ne 3
  have hΛ0 : Λ ≠ 0 := by
    rw [hΛ_eq]
    exact mul_ne_zero (mul_ne_zero hX0 hX2_0) hX3_0
  have hord_inf_Λ : (TauCeti.Place.infty K).ord Λ = -3 := by
    have hdeg_pΛ : pΛ.natDegree = 3 := by
      dsimp only [pΛ]
      compute_degree!
    rw [TauCeti.Place.ord_infty, RatFunc.intDegree_polynomial, hdeg_pΛ]
    norm_num
  have hE0_inf : (C.errorDivisor e).coeff (TauCeti.Place.infty K) = 0 :=
    C.coeff_errorDivisor_of_forall_ne e fun i ↦ (C.places_ne_inftyPlace i).symm
  have hΛ_loc : C.IsErrorLocator e 1 3 Λ := by
    rw [C.isErrorLocator_def]
    refine ⟨?_, ?_⟩
    · refine (TauCeti.mem_riemannRochSpace_iff_neg_le_ord hΛ0).mpr fun Q ↦ ?_
      rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_zsmul]
      rcases eq_or_ne Q (TauCeti.Place.infty K) with rfl | hQinf
      · change -((3 : ℤ) * (WeilDivisor.ofPoint (TauCeti.Place.infty K)).coeff
            (TauCeti.Place.infty K) - (1 : ℕ) * (C.errorDivisor e).coeff (TauCeti.Place.infty K)) ≤
          (TauCeti.Place.infty K).ord Λ
        rw [WeilDivisor.coeff_ofPoint_self, hE0_inf, hord_inf_Λ]
        norm_num
      · have hinf0 : (WeilDivisor.ofPoint C.inftyPlace).coeff Q = 0 :=
          WeilDivisor.coeff_ofPoint_of_ne hQinf
        rw [hinf0, mul_zero, zero_sub, neg_neg]
        by_cases hQP : ∃ i ∈ errorPositions e, Q = C.places i
        · obtain ⟨i, hi, rfl⟩ := hQP
          rw [C.coeff_errorDivisor_of_mem e hi, Nat.cast_one, mul_one]
          have hi_ne1 : i ≠ ⟨1, by decide⟩ := by
            intro heq
            subst heq
            have hmem := (mem_errorPositions_iff e _).mp hi
            have h0 : e ⟨1, by decide⟩ = 0 := by decide
            exact hmem h0
          have hord_factor : ∀ a : K, 0 ≤ (C.places i).ord (RatFunc.X - RatFunc.C a) := fun a ↦ by
            have hmem : RatFunc.X - RatFunc.C a ∈ (C.places i).integers := by
              have hsub : (RatFunc.X - RatFunc.C a : RatFunc K) =
                  algebraMap K[X] (RatFunc K) (Polynomial.X - Polynomial.C a) := by
                rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
              rw [hsub]
              change algebraMap K[X] (RatFunc K) _ ∈
                (TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C (α i))).integers
              rw [TauCeti.Place.adicOfIrreducible_def]
              exact TauCeti.Place.algebraMap_mem_integers_ofPrime K (RatFunc K) _ _
            exact ((C.places i).mem_integers_iff_ord_nonneg).mp hmem
          rw [hΛ_eq, (C.places i).ord_mul (mul_ne_zero hX0 hX2_0) hX3_0,
            (C.places i).ord_mul hX0 hX2_0]
          have hX_sub0 : (RatFunc.X : RatFunc K) = RatFunc.X - RatFunc.C 0 := by simp
          have hgoal : ∀ c : K, C.places i =
              TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C c) →
              (TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C c)).ord RatFunc.X +
                (TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C c)).ord
                  (RatFunc.X - RatFunc.C 2) +
                (TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C c)).ord
                  (RatFunc.X - RatFunc.C 3) ≥ 1 →
              1 ≤ (C.places i).ord RatFunc.X + (C.places i).ord (RatFunc.X - RatFunc.C 2) +
                (C.places i).ord (RatFunc.X - RatFunc.C 3) := by
            intro c hce hge
            rw [hce]
            omega
          fin_cases i
          · refine hgoal 0 rfl ?_
            have h0 : (TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C (0 : K))).ord
                RatFunc.X = 1 := by
              rw [hX_sub0]
              exact TauCeti.Place.ord_adicOfIrreducible_X_sub_C_self (0 : K)
            have h2 := hord_factor 2
            have h3 := hord_factor 3
            change 0 ≤ (TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C (0 : K))).ord
              (RatFunc.X - RatFunc.C 2) at h2
            change 0 ≤ (TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C (0 : K))).ord
              (RatFunc.X - RatFunc.C 3) at h3
            omega
          · exact absurd rfl hi_ne1
          · refine hgoal 2 rfl ?_
            have h0 : 0 ≤ (TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C (2 : K))).ord
                RatFunc.X := by
              have h0' := hord_factor 0
              rw [← hX_sub0] at h0'
              exact h0'
            have h2 : (TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C (2 : K))).ord
                (RatFunc.X - RatFunc.C 2) = 1 :=
              TauCeti.Place.ord_adicOfIrreducible_X_sub_C_self (2 : K)
            have h3 : 0 ≤ (TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C (2 : K))).ord
                (RatFunc.X - RatFunc.C 3) := hord_factor 3
            omega
          · refine hgoal 3 rfl ?_
            have h0 : 0 ≤ (TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C (3 : K))).ord
                RatFunc.X := by
              have h0' := hord_factor 0
              rw [← hX_sub0] at h0'
              exact h0'
            have h2 : 0 ≤ (TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C (3 : K))).ord
                (RatFunc.X - RatFunc.C 2) := hord_factor 2
            have h3 : (TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C (3 : K))).ord
                (RatFunc.X - RatFunc.C 3) = 1 :=
              TauCeti.Place.ord_adicOfIrreducible_X_sub_C_self (3 : K)
            omega
        · have hE0 : (C.errorDivisor e).coeff Q = 0 := by
            by_cases hQp : ∃ i : Fin 4, Q = C.places i
            · obtain ⟨i, rfl⟩ := hQp
              exact C.coeff_errorDivisor_of_notMem e fun hi ↦ hQP ⟨i, hi, rfl⟩
            · push Not at hQp
              exact C.coeff_errorDivisor_of_forall_ne e hQp
          rw [hE0, mul_zero]
          rcases TauCeti.Place.eq_infty_or_exists_eq_ofPrime Q with rfl | ⟨𝔭, rfl⟩
          · exact absurd rfl hQinf
          · exact (TauCeti.Place.mem_integers_iff_ord_nonneg _).mp
              (TauCeti.Place.algebraMap_mem_integers_ofPrime K (RatFunc K) 𝔭 pΛ)
    · intro hmem
      have hord := (TauCeti.mem_riemannRochSpace_iff_neg_le_ord hΛ0).mp hmem (TauCeti.Place.infty K)
      rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_zsmul] at hord
      change -(((3 : ℤ) - 1) * (WeilDivisor.ofPoint (TauCeti.Place.infty K)).coeff
          (TauCeti.Place.infty K) - (1 : ℕ) * (C.errorDivisor e).coeff (TauCeti.Place.infty K)) ≤
        (TauCeti.Place.infty K).ord Λ at hord
      rw [WeilDivisor.coeff_ofPoint_self, hE0_inf, hord_inf_Λ] at hord
      omega
  have hfR_eq : f - R = RatFunc.X - RatFunc.C 1 := by
    dsimp only [f, R]
    rw [RatFunc.algebraMap_X, map_one]
  have hfR0 : f - R ≠ 0 := hfR_eq ▸ hX_sub_ne 1
  have h1_fail : f - R ∉ TauCeti.riemannRochSpace
      (C.divisorG + (-1 : ℤ) • WeilDivisor.ofPoint C.inftyPlace -
        C.evalDivisor + C.errorDivisor e) := by
    intro hmem
    have hord := (TauCeti.mem_riemannRochSpace_iff_neg_le_ord hfR0).mp hmem (TauCeti.Place.infty K)
    have hD0 : C.evalDivisor.coeff (TauCeti.Place.infty K) = 0 :=
      C.coeff_evalDivisor_of_forall_ne fun i ↦ (C.places_ne_inftyPlace i).symm
    have hord_fR : (TauCeti.Place.infty K).ord (f - R) = -1 := by
      have hsub : f - R = algebraMap K[X] (RatFunc K) (Polynomial.X - Polynomial.C 1) := by
        dsimp only [f, R]
        rw [map_sub, map_one, map_one]
      rw [hsub, TauCeti.Place.ord_infty, RatFunc.intDegree_polynomial, natDegree_X_sub_C]
      norm_num
    rw [WeilDivisor.coeff_add, WeilDivisor.coeff_sub, hG_m1, WeilDivisor.coeff_zsmul, hD0, hE0_inf,
      hord_fR] at hord
    omega
  have h2_fail : Λ * f - Λ * R ∉
      TauCeti.riemannRochSpace (C.qDivisor 3 (-1) 1 - C.evalDivisor) := by
    intro hmem
    have hne : Λ * f - Λ * R ≠ 0 := by
      rw [← mul_sub]
      exact mul_ne_zero hΛ0 hfR0
    have hord := (TauCeti.mem_riemannRochSpace_iff_neg_le_ord hne).mp hmem (TauCeti.Place.infty K)
    have hD0 : C.evalDivisor.coeff (TauCeti.Place.infty K) = 0 :=
      C.coeff_evalDivisor_of_forall_ne fun i ↦ (C.places_ne_inftyPlace i).symm
    have hord_prod : (TauCeti.Place.infty K).ord (Λ * f - Λ * R) = -4 := by
      have hpoly : Λ * f - Λ * R =
          algebraMap K[X] (RatFunc K) (pΛ * (Polynomial.X - Polynomial.C 1)) := by
        dsimp only [Λ, f, R]
        rw [Polynomial.C_1, map_mul (algebraMap K[X] (RatFunc K)) pΛ (Polynomial.X - 1),
          map_sub (algebraMap K[X] (RatFunc K)) Polynomial.X 1, map_one]
        ring
      have hdeg4 : (pΛ * (Polynomial.X - Polynomial.C 1)).natDegree = 4 := by
        dsimp only [pΛ]
        compute_degree!
      rw [hpoly, TauCeti.Place.ord_infty, RatFunc.intDegree_polynomial, hdeg4]
      norm_num
    rw [WeilDivisor.coeff_sub, C.qDivisor_def, WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul,
      WeilDivisor.coeff_zsmul, hG_m1, WeilDivisor.coeff_zsmul, hD0, hord_prod] at hord
    have hinf_self : (WeilDivisor.ofPoint C.inftyPlace).coeff (TauCeti.Place.infty K) = 1 :=
      WeilDivisor.coeff_ofPoint_self (TauCeti.Place.infty K)
    rw [hinf_self] at hord
    omega
  have h3_fail :
      (1 : RatFunc K) ∉ TauCeti.riemannRochSpace (C.qDivisor 3 (-1) 1 - C.vDivisor 3 1) := by
    intro hmem
    have hord := (TauCeti.mem_riemannRochSpace_iff_neg_le_ord one_ne_zero).mp hmem
      (TauCeti.Place.infty K)
    rw [TauCeti.Place.ord_one, WeilDivisor.coeff_sub, C.qDivisor_def, C.vDivisor_def] at hord
    change -(
        (3 * (WeilDivisor.ofPoint C.inftyPlace).coeff (TauCeti.Place.infty K) +
          (1 : ℤ) * (C.divisorG + (-1 : ℤ) • WeilDivisor.ofPoint C.inftyPlace).coeff
            (TauCeti.Place.infty K)) -
        (3 * (WeilDivisor.ofPoint C.inftyPlace).coeff (TauCeti.Place.infty K) +
          (1 : ℤ) * C.divisorG.coeff (TauCeti.Place.infty K))) ≤ 0 at hord
    rw [WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul] at hord
    have hinf_self : (WeilDivisor.ofPoint C.inftyPlace).coeff (TauCeti.Place.infty K) = 1 :=
      WeilDivisor.coeff_ofPoint_self (TauCeti.Place.infty K)
    rw [hinf_self] at hord
    omega
  have h4_fail : ∀ ρ : ℤ, 0 ≤ ρ → ρ ≤ (4 : ℤ) - C.gamma + 2 * (C.genus : ℤ) - 1 →
      ∀ R' : RatFunc K, ¬ C.IsInterpolator r ρ R' := by
    intro ρ hρ0 hρle R' hR'
    rcases (C.isInterpolator_def r ρ R').mp hR' with ⟨hmem', hnotmem', heval'⟩
    have h1_in : (1 : RatFunc K) ∈ TauCeti.riemannRochSpace
        (C.divisorG + (ρ - 1) • WeilDivisor.ofPoint C.inftyPlace) := by
      have hdiv : C.divisorG + (ρ - 1) • WeilDivisor.ofPoint C.inftyPlace =
          ρ • WeilDivisor.ofPoint (TauCeti.Place.infty K) := by
        dsimp only [C, ratFuncRSCode]
        rw [← add_zsmul]
        congr 1; omega
      rw [hdiv, ← map_one (algebraMap K[X] (RatFunc K))]
      exact ratFunc_algebraMap_poly_mem_riemannRochSpace_infty 1 (by simp [hρ0])
    have hne : R' - 1 ≠ 0 := by
      intro h0
      exact hnotmem' (sub_eq_zero.mp h0 ▸ h1_in)
    have h1_in_big : (1 : RatFunc K) ∈ TauCeti.riemannRochSpace
        (C.divisorG + ρ • WeilDivisor.ofPoint C.inftyPlace) := by
      have hdiv : C.divisorG + ρ • WeilDivisor.ofPoint C.inftyPlace =
          (1 + ρ) • WeilDivisor.ofPoint (TauCeti.Place.infty K) := by
        dsimp only [C, ratFuncRSCode]
        rw [← add_zsmul]
      rw [hdiv, ← map_one (algebraMap K[X] (RatFunc K))]
      exact ratFunc_algebraMap_poly_mem_riemannRochSpace_infty 1
        (by rw [natDegree_one, Nat.cast_zero]; omega)
    have hsub_in : R' - 1 ∈ TauCeti.riemannRochSpace
        (C.divisorG + ρ • WeilDivisor.ofPoint C.inftyPlace) := sub_mem hmem' h1_in_big
    have hcoeff_all : ∀ i : Fin 4,
        (C.divisorG + ρ • WeilDivisor.ofPoint C.inftyPlace).coeff (C.places i) = 0 := fun i ↦ by
      rw [WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul, C.coeff_divisorG_eq_zero i,
        WeilDivisor.coeff_ofPoint_of_ne (C.places_ne_inftyPlace i), mul_zero, add_zero]
    have hsub_D : R' - 1 ∈ TauCeti.riemannRochSpace
        (C.divisorG + ρ • WeilDivisor.ofPoint C.inftyPlace - C.evalDivisor) := by
      refine (TauCeti.mem_riemannRochSpace_iff_neg_le_ord hne).mpr fun Q ↦ ?_
      have hQ := (TauCeti.mem_riemannRochSpace_iff_neg_le_ord hne).mp hsub_in Q
      rw [WeilDivisor.coeff_sub]
      by_cases hQP : ∃ i : Fin 4, Q = C.places i
      · obtain ⟨i, rfl⟩ := hQP
        have hmem_R' : R' ∈ (C.places i).integers :=
          TauCeti.Divisor.mem_integers_of_mem_riemannRochSpace (hcoeff_all i) hmem'
        have hmem_1 : (1 : RatFunc K) ∈ (C.places i).integers := (C.places i).integers.one_mem
        have hmem_sub : R' - 1 ∈ (C.places i).integers := sub_mem hmem_R' hmem_1
        have hevR' : (C.places i).evalAtRational (C.places_degree_eq_one i) ⟨R', hmem_R'⟩ = 1 := by
          have h := heval' i
          rw [C.evalWord_apply_of_mem_integers hmem_R'] at h
          exact h
        have hev1 : (C.places i).evalAtRational (C.places_degree_eq_one i) ⟨1, hmem_1⟩ = 1 :=
          map_one _
        have hev_zero :
            (C.places i).evalAtRational (C.places_degree_eq_one i) ⟨R' - 1, hmem_sub⟩ = 0 := by
          have hsub_eq : (⟨R' - 1, hmem_sub⟩ : (C.places i).integers) =
              ⟨R', hmem_R'⟩ - ⟨1, hmem_1⟩ := Subtype.ext rfl
          rw [hsub_eq, map_sub, hevR', hev1, sub_self]
        have hlt1 : (C.places i).valuation (R' - 1) < 1 :=
          (TauCeti.Place.evalAtRational_eq_zero_iff_valuation_lt_one
            (C.places_degree_eq_one i) ⟨R' - 1, hmem_sub⟩).mp hev_zero
        have hord_pos : 0 < (C.places i).ord (R' - 1) :=
          ((C.places i).valuation_lt_one_iff_ord_pos hne).mp hlt1
        rw [C.coeff_evalDivisor_apply i, hcoeff_all i]
        omega
      · push Not at hQP
        rw [C.coeff_evalDivisor_of_forall_ne hQP]
        omega
    have hdeg_neg : TauCeti.Divisor.degree
        (C.divisorG + ρ • WeilDivisor.ofPoint C.inftyPlace - C.evalDivisor) < 0 := by
      rw [TauCeti.Divisor.degree_sub, TauCeti.Divisor.degree_add, TauCeti.Divisor.degree_zsmul,
        TauCeti.Divisor.degree_ofPoint, C.inftyPlace_degree_eq_one, C.degree_evalDivisor,
        ← C.gamma_def, hγ]
      omega
    have hdim0 := TauCeti.Divisor.dim_eq_zero_of_degree_neg C.isFunctionField hdeg_neg
    have hbot :=
      (TauCeti.Divisor.dim_eq_zero_iff_riemannRochSpace_eq_bot C.isFunctionField _).mp hdim0
    rw [hbot, Submodule.mem_bot] at hsub_D
    exact hne hsub_D
  exact ⟨⟨by decide⟩, C, f, e, r, R, Λ, hg, hγ, hr0, hsol, hinterp, hΛ_loc, h1_fail, h2_fail,
    h3_fail, h4_fail⟩

/-- On a nonzero `[2, 1, 2]` genus-0 code over `𝔽_5` (`C.evalCode ≠ ⊥`, `C.gamma = 0`, `λ_s = 0`,
`t = 1`), `ℓ(V_1) = 1 < 0 + 1 - 0 + 1 = 2`, refuting the printed `ℓ(V_t) ≥ λ_s + t - g + 1` that
omits `γ`. -/
theorem erratum3a_missing_gamma_in_div_sims :
    ∃ (_ : Fact (Nat.Prime 5)),
    ∃ C : PointedGoppaCode (ZMod 5) (RatFunc (ZMod 5)) 2,
      C.genus = 0 ∧ C.gamma = 0 ∧ C.evalCode ≠ ⊥ ∧
      ((C.vDivisor 0 1).dim : ℤ) < 0 + (1 : ℤ) - (C.genus : ℤ) + 1 := by
  let C := ratFuncRSCode (ZMod 5) (fun i : Fin 2 ↦ (i.1 : ZMod 5))
    (zmod_cast_fin_injective (by decide)) 0
  have hg : C.genus = 0 := ratFuncRSCode_genus (ZMod 5) _ _ 0
  have hγ : C.gamma = 0 := ratFuncRSCode_gamma (ZMod 5) _ _ 0
  have hdim0 : TauCeti.Divisor.dim ((0 : ℤ) • WeilDivisor.ofPoint (TauCeti.Place.infty (ZMod 5))) =
      1 := by
    have h := ratFunc_dim_zsmul_infty (k := ZMod 5) 0
    omega
  have hne : C.evalCode ≠ ⊥ := by
    intro hbot
    have hfr := C.finrank_evalCode_of_degree_lt (by omega : C.gamma < (2 : ℤ))
    rw [hbot, finrank_bot] at hfr
    have hdimG : C.divisorG.dim = 1 := hdim0
    omega
  have hv : C.vDivisor 0 1 = (0 : ℤ) • WeilDivisor.ofPoint (TauCeti.Place.infty (ZMod 5)) := by
    rw [C.vDivisor_def]
    dsimp only [C, ratFuncRSCode]
    simp
  refine ⟨⟨by decide⟩, C, hg, hγ, hne, ?_⟩
  rw [hv]
  change (TauCeti.Divisor.dim ((0 : ℤ) • WeilDivisor.ofPoint (TauCeti.Place.infty (ZMod 5))) : ℤ) <
    0 + 1 - (C.genus : ℤ) + 1
  rw [hdim0, hg]
  norm_num

/-- On a nonzero 1-point Hermitian `H_4` code (`g = 6`, `G = 10 P_∞`, `γ = 10 = 2g - 2`, `n = 4`,
`C.evalCode ≠ ⊥`), at `λ_s = 0, ρ = 0, s = ℓ = 2`, both `ℓ(Q_1) ≥ 6 ≠ 5 = λ_s + (γ + ρ) - g + 1`
and `systemRows ≥ 14 > 13` exceed the printed upper bound that assumes only `γ ≥ 2g - 2`. -/
theorem erratum3b_canonical_divisor_qDivisor_and_systemRows :
    ∃ (F : Type) (_ : Field F) (_ : Algebra (GaloisField 2 4) F)
      (C : PointedGoppaCode (GaloisField 2 4) F 4),
      (∃ x y : F, TauCeti.IsHermitianCoordinates (GaloisField 2 4) 4 x y) ∧
      C.genus = 6 ∧ C.gamma = 2 * (C.genus : ℤ) - 2 ∧ C.evalCode ≠ ⊥ ∧
      ((C.qDivisor 0 0 1).dim : ℤ) ≠ 0 + (1 : ℤ) * (C.gamma + 0) - (C.genus : ℤ) + 1 ∧
      ((2 - 1 : ℤ) * (0 - (C.genus : ℤ) + 1) +
        (((2 : ℤ) * (2 - 1)) / 2) * (C.gamma + 0) +
        ((2 - 2 + 1 : ℤ) * (2 : ℤ) * (4 : ℤ)) < (C.systemRows 2 2 0 0 : ℤ)) := by
  classical
  let _ : Fintype (GaloisField 2 4) := Fintype.ofFinite _
  obtain ⟨F, _, _, hF, x, y, hH⟩ :=
    exists_hermitianFunctionField (GaloisField 2 4) (q := 4) (by decide)
  have hcardK : Fintype.card (GaloisField 2 4) = 4 ^ 2 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 4 (by decide)]
    norm_num
  have hg2 := hermitian_genus_eq (p := 2) (r := 2) (q := 4) rfl (by decide) hH
  have hg : TauCeti.genus (GaloisField 2 4) F = 6 := by omega
  have hplaces := hermitian_natCard_degree_one_places
    (p := 2) (r := 2) (q := 4) rfl (by decide) hcardK hH
  obtain ⟨Pinf, hPinf_deg, hdim10⟩ := hermitian_H4_exists_place_six_le_dim_ten hcardK hH
  have hfin : Finite {P : TauCeti.Place (GaloisField 2 4) F // P.degree = 1} :=
    Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype {P : TauCeti.Place (GaloisField 2 4) F // P.degree = 1} := Fintype.ofFinite _
  let PinfSub : {P : TauCeti.Place (GaloisField 2 4) F // P.degree = 1} := ⟨Pinf, hPinf_deg⟩
  have hrest_card : Fintype.card {Q : {P : TauCeti.Place (GaloisField 2 4) F // P.degree = 1} //
      Q ≠ PinfSub} = 64 := by
    have hpred : (fun Q : {P : TauCeti.Place (GaloisField 2 4) F // P.degree = 1} ↦ Q ≠ PinfSub) =
        (fun Q ↦ Q ∉ ({PinfSub} : Finset _)) := by
      ext Q; simp
    simp_rw [hpred]
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_singleton,
      ← Nat.card_eq_fintype_card, hplaces]
    norm_num
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin 4) (β := {Q : {P : TauCeti.Place (GaloisField 2 4) F // P.degree = 1} //
      Q ≠ PinfSub}) (by rw [Fintype.card_fin, hrest_card]; decide)
  let places : Fin 4 → TauCeti.Place (GaloisField 2 4) F := fun i ↦ (emb i).1.1
  have hplaces_inj : Function.Injective places := fun i j hij ↦
    emb.injective (Subtype.ext (Subtype.ext hij))
  have hplaces_deg : ∀ i : Fin 4, (places i).degree = 1 := fun i ↦ (emb i).1.2
  have hplaces_ne : ∀ i : Fin 4, places i ≠ Pinf := fun i heq ↦
    (emb i).2 (Subtype.ext heq)
  let G : TauCeti.Divisor (GaloisField 2 4) F := (10 : ℤ) • WeilDivisor.ofPoint Pinf
  have hdisj : Disjoint G.support (TauCeti.Divisor.goppaEvalDivisor places).support := by
    rw [Finset.disjoint_left]
    intro P hPG hPD
    rw [Finsupp.mem_support_iff] at hPG hPD
    have hPPinf : P = Pinf := by
      by_contra hne
      change G.coeff P ≠ 0 at hPG
      rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hne, mul_zero] at hPG
      exact hPG rfl
    subst hPPinf
    exact hPD (TauCeti.Divisor.coeff_goppaEvalDivisor_of_forall_ne fun i ↦ (hplaces_ne i).symm)
  let C : PointedGoppaCode (GaloisField 2 4) F 4 :=
    { isFunctionField := hF
      places := places
      places_injective := hplaces_inj
      places_degree_eq_one := hplaces_deg
      inftyPlace := Pinf
      inftyPlace_degree_eq_one := hPinf_deg
      places_ne_inftyPlace := hplaces_ne
      divisorG := G
      disjoint_support := hdisj }
  have hCg : C.genus = 6 := by rw [C.genus_def, hg]
  have hCγ : C.gamma = 10 := by
    rw [C.gamma_def]
    dsimp only [C, G]
    rw [TauCeti.Divisor.degree_zsmul, TauCeti.Divisor.degree_ofPoint, hPinf_deg]
    norm_num
  have hne : C.evalCode ≠ ⊥ := by
    intro hbot
    have h1G : (1 : F) ∈ TauCeti.riemannRochSpace C.divisorG := by
      refine (TauCeti.mem_riemannRochSpace_zsmul_ofPoint_iff one_ne_zero).mpr
        ⟨by rw [Pinf.ord_one]; omega, fun Q _ ↦ by rw [Q.ord_one]⟩
    have hmem : C.evalWord 1 ∈ C.evalCode := (C.mem_evalCode_iff).mpr ⟨1, h1G, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    have h0 := congrFun hmem ⟨0, by decide⟩
    rw [Pi.zero_apply, C.evalWord_apply_of_mem_integers (C.places _).integers.one_mem] at h0
    have h1 : ((C.places ⟨0, by decide⟩).evalAtRational (C.places_degree_eq_one _)
        ⟨1, (C.places _).integers.one_mem⟩) = 1 := map_one _
    exact one_ne_zero (h1.symm.trans h0)
  have hQ1 : C.qDivisor 0 0 1 = (10 : ℤ) • WeilDivisor.ofPoint Pinf := by
    rw [C.qDivisor_def]
    dsimp only [C, G]
    simp
  have hdimQ1 : 6 ≤ (C.qDivisor 0 0 1).dim := by
    rw [hQ1]; exact hdim10
  have hdimQ2 : (C.qDivisor 0 0 2).dim = 15 := by
    have h := C.dim_qDivisor_eq 0 0 2 (by rw [hCg, hCγ]; omega)
    rw [hCg, hCγ] at h
    omega
  have hdimQ2sub : (C.qDivisor 0 0 2 - (2 : ℤ) • C.evalDivisor).dim = 7 := by
    have hdegQ2 : TauCeti.Divisor.degree (C.qDivisor 0 0 2) = 20 := by
      simp [C.qDivisor_def, TauCeti.Divisor.degree_zsmul, ← C.gamma_def, hCγ]
    have hdeg : TauCeti.Divisor.degree (C.qDivisor 0 0 2 - (2 : ℤ) • C.evalDivisor) = 12 := by
      rw [TauCeti.Divisor.degree_sub, hdegQ2, TauCeti.Divisor.degree_zsmul, C.degree_evalDivisor]
      norm_num
    have hrr := TauCeti.Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
      C.isFunctionField C.isIntegrallyClosedIn (by rw [hdeg, hg]; omega)
    rw [hdeg, hg] at hrr
    omega
  have hrows_ge : 14 ≤ C.systemRows 2 2 0 0 := by
    rw [C.systemRows_def, Fin.sum_univ_two, PointedGoppaCode.leftKernelRows_def,
      PointedGoppaCode.leftKernelRows_def]
    simp only [Fin.val_zero, Fin.val_one, Nat.reduceAdd, Nat.lt_irrefl, ↓reduceIte,
      Nat.one_lt_ofNat, Nat.cast_ofNat]
    omega
  refine ⟨F, inferInstance, inferInstance, C, ⟨x, y, hH⟩, hCg, by omega, hne, ?_, ?_⟩
  · rw [hCg, hCγ]; omega
  · rw [hCg, hCγ]; omega

/-- Concrete `PointedGoppaCode` counterexample refuting the printed `Lemma 5.4` threshold
(`power-decoding-ag.tex:528-534`) `s(2ℓ - s + 1)/(2(ℓ + 1)) n - (ℓ/s) γ + ℓ/(ℓ + 1) + g`:
on the `[10, 5, 6]` Reed–Solomon code over
`𝔽_{11}` (`n = 10, γ = 4, g = 0`) evaluated at `α_i = i + 1 ∈ 𝔽_{11}ˣ`, with `s = 1, ℓ = 2, ρ = 6`,
`λ_1 = 0`, received word `r = (1, …, 1) ≠ 0`, and `r`-interpolator `R = X^10` of degree `ρ = 6`:
`λ_1 = 0` strictly exceeds the printed threshold `-2/3`, yet `systemCols = 15 ≤ 21 = systemRows + 1`
and `Module.finrank (ZMod 11) (LinearMap.ker (C.systemMatrix 1 2 0 6 R ...).mulVecLin) = 1 < 2`. -/
theorem erratum4_lin_sys_fail_counterexample :
    ∃ (_ : Fact (Nat.Prime 11)),
    ∃ (C : PointedGoppaCode (ZMod 11) (RatFunc (ZMod 11)) 10)
      (r : Fin 10 → ZMod 11) (R : RatFunc (ZMod 11))
      (hρ : (0 : ℤ) ≤ 6)
      (hR : R ∈ TauCeti.riemannRochSpace (C.divisorG + (6 : ℤ) • WeilDivisor.ofPoint C.inftyPlace)),
      C.genus = 0 ∧ C.gamma = 4 ∧ r ≠ 0 ∧ C.IsInterpolator r 6 R ∧
      ((1 : ℝ) * (2 * 2 - 1 + 1) / (2 * (2 + 1)) * 10 - (2 / 1) * (C.gamma : ℝ) +
        2 / (2 + 1) + (C.genus : ℝ) < (0 : ℝ)) ∧
      C.systemCols 1 2 0 6 ≤ C.systemRows 1 2 0 6 + 1 ∧
      Module.finrank (ZMod 11) (LinearMap.ker (C.systemMatrix 1 2 0 6 R hρ hR).mulVecLin) = 1 := by
  let K := ZMod 11
  let α : Fin 10 → K := fun i ↦ ((i.1 + 1 : ℕ) : K)
  have hα : Function.Injective α := by
    intro i j hij
    have hi : i.1 + 1 < 11 := by omega
    have hj : j.1 + 1 < 11 := by omega
    have hval := congrArg ZMod.val hij
    rw [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at hval
    exact Fin.ext (by omega)
  let C := ratFuncRSCode K α hα 4
  have hg : C.genus = 0 := ratFuncRSCode_genus K α hα 4
  have hγ : C.gamma = 4 := ratFuncRSCode_gamma K α hα 4
  have hρ : (0 : ℤ) ≤ 6 := by decide
  let r : Fin 10 → K := fun _ ↦ 1
  have hr_ne : r ≠ 0 := by
    intro h0
    have := congr_fun h0 ⟨0, by decide⟩
    exact one_ne_zero this
  let pR : K[X] := Polynomial.X ^ 10
  let R : RatFunc K := algebraMap K[X] (RatFunc K) pR
  have hdiv10 : C.divisorG + (6 : ℤ) • WeilDivisor.ofPoint C.inftyPlace =
      (10 : ℤ) • WeilDivisor.ofPoint (TauCeti.Place.infty K) := by
    dsimp only [C, ratFuncRSCode]
    rw [← add_zsmul]
    norm_num
  have hdiv9 : C.divisorG + ((6 : ℤ) - 1) • WeilDivisor.ofPoint C.inftyPlace =
      (9 : ℤ) • WeilDivisor.ofPoint (TauCeti.Place.infty K) := by
    dsimp only [C, ratFuncRSCode]
    rw [← add_zsmul]
    norm_num
  have hR : R ∈
      TauCeti.riemannRochSpace (C.divisorG + (6 : ℤ) • WeilDivisor.ofPoint C.inftyPlace) := by
    rw [hdiv10]
    exact ratFunc_algebraMap_poly_mem_riemannRochSpace_infty pR (by simp [pR])
  have hR_not : R ∉
      TauCeti.riemannRochSpace (C.divisorG + ((6 : ℤ) - 1) • WeilDivisor.ofPoint C.inftyPlace) := by
    rw [hdiv9]
    intro hmem
    have hR0 : R ≠ 0 := by
      intro h0
      have hp0 : pR = 0 := RatFunc.algebraMap_injective K (by simpa [R] using h0)
      have hdeg := congrArg Polynomial.natDegree hp0
      simp [pR] at hdeg
    have hord := ((TauCeti.mem_riemannRochSpace_zsmul_ofPoint_iff hR0).mp hmem).1
    rw [TauCeti.Place.ord_infty, RatFunc.intDegree_polynomial] at hord
    simp [pR] at hord
  have hα_pow10 : ∀ i : Fin 10, α i ^ 10 = 1 := by
    intro i
    fin_cases i <;> decide
  have hR_interp : C.IsInterpolator r 6 R := by
    refine (C.isInterpolator_def r 6 R).mpr ⟨hR, hR_not, fun i ↦ ?_⟩
    rw [ratFuncRSCode_evalWord_poly]
    simp only [pR, eval_pow, eval_X, r]
    exact hα_pow10 i
  have hcols_le : C.systemCols 1 2 0 6 ≤ C.systemRows 1 2 0 6 + 1 := by
    have hV1 : (C.vDivisor 0 1).dim = 5 := by
      have h := ratFunc_dim_zsmul_infty (k := K) 4
      have heq : C.vDivisor 0 1 = (4 : ℤ) • WeilDivisor.ofPoint (TauCeti.Place.infty K) := by
        rw [C.vDivisor_def]; dsimp only [C, ratFuncRSCode]; simp
      rw [heq]; omega
    have hV2 : (C.vDivisor 0 2).dim = 9 := by
      have h := ratFunc_dim_zsmul_infty (k := K) 8
      have heq : C.vDivisor 0 2 = (8 : ℤ) • WeilDivisor.ofPoint (TauCeti.Place.infty K) := by
        rw [C.vDivisor_def]; dsimp only [C, ratFuncRSCode]
        rw [zero_smul, zero_add, smul_smul]; norm_num
      rw [heq]; omega
    have hW0 : (C.wDivisor 0 6 0).dim = 1 := by
      have h := ratFunc_dim_zsmul_infty (k := K) 0
      have heq : C.wDivisor 0 6 0 = (0 : ℤ) • WeilDivisor.ofPoint (TauCeti.Place.infty K) := by
        rw [C.wDivisor_def]; dsimp only [C, ratFuncRSCode]; simp
      rw [heq]; omega
    have hQ1 : (C.qDivisor 0 6 1).dim = 11 := by
      have h := C.dim_qDivisor_eq 0 6 1 (by rw [hg, hγ]; omega)
      rw [hg, hγ] at h; omega
    have hQ2 : (C.qDivisor 0 6 2).dim = 21 := by
      have h := C.dim_qDivisor_eq 0 6 2 (by rw [hg, hγ]; omega)
      rw [hg, hγ] at h; omega
    have hQ1sub : (C.qDivisor 0 6 1 - (1 : ℤ) • C.evalDivisor).dim = 1 := by
      have hGdeg : TauCeti.Divisor.degree C.divisorG = 4 := by rw [← C.gamma_def, hγ]
      have hdegQ1 : TauCeti.Divisor.degree (C.qDivisor 0 6 1) = 10 := by
        rw [C.qDivisor_def, TauCeti.Divisor.degree_add, TauCeti.Divisor.degree_zsmul,
          TauCeti.Divisor.degree_zsmul, TauCeti.Divisor.degree_add, TauCeti.Divisor.degree_zsmul,
          TauCeti.Divisor.degree_ofPoint, C.inftyPlace_degree_eq_one, hGdeg]
        norm_num
      have hdeg : TauCeti.Divisor.degree (C.qDivisor 0 6 1 - (1 : ℤ) • C.evalDivisor) = 0 := by
        rw [TauCeti.Divisor.degree_sub, hdegQ1, TauCeti.Divisor.degree_zsmul,
          C.degree_evalDivisor]; norm_num
      have hrr := TauCeti.Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
        C.isFunctionField C.isIntegrallyClosedIn (by rw [hdeg, ← C.genus_def, hg]; omega)
      rw [hdeg, ← C.genus_def, hg] at hrr; omega
    have hQ2sub : (C.qDivisor 0 6 2 - (1 : ℤ) • C.evalDivisor).dim = 11 := by
      have hGdeg : TauCeti.Divisor.degree C.divisorG = 4 := by rw [← C.gamma_def, hγ]
      have hdegQ2 : TauCeti.Divisor.degree (C.qDivisor 0 6 2) = 20 := by
        rw [C.qDivisor_def, TauCeti.Divisor.degree_add, TauCeti.Divisor.degree_zsmul,
          TauCeti.Divisor.degree_zsmul, TauCeti.Divisor.degree_add, TauCeti.Divisor.degree_zsmul,
          TauCeti.Divisor.degree_ofPoint, C.inftyPlace_degree_eq_one, hGdeg]
        norm_num
      have hdeg : TauCeti.Divisor.degree (C.qDivisor 0 6 2 - (1 : ℤ) • C.evalDivisor) = 10 := by
        rw [TauCeti.Divisor.degree_sub, hdegQ2, TauCeti.Divisor.degree_zsmul,
          C.degree_evalDivisor]; norm_num
      have hrr := TauCeti.Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
        C.isFunctionField C.isIntegrallyClosedIn (by rw [hdeg, ← C.genus_def, hg]; omega)
      rw [hdeg, ← C.genus_def, hg] at hrr; omega
    rw [C.systemCols_def, C.systemRows_def, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_two,
      PointedGoppaCode.leftKernelRows_def, PointedGoppaCode.leftKernelRows_def]
    simp only [Fin.val_zero, Fin.val_one, Nat.reduceAdd, Nat.lt_irrefl, ↓reduceIte,
      Nat.not_lt_of_ge (by decide : 1 ≤ 2), Nat.cast_one]
    omega
  have hker_eq1 :
      Module.finrank K (LinearMap.ker (C.systemMatrix 1 2 0 6 R hρ hR).mulVecLin) = 1 := by
    rw [← C.finrank_linearizedKeyEqSpace_eq_finrank_ker 1 2 0 6 R hρ hR]
    let π : C.LinearizedKeyEqSpace 1 2 0 6 R →ₗ[K]
        TauCeti.riemannRochSpace (C.wDivisor 0 6 0) :=
      { toFun := fun v ↦ v.1.2 ⟨0, by decide⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hπ_inj : Function.Injective π := by
      rw [injective_iff_map_eq_zero]
      intro v hv0
      have hψ0 : (v.1.2 ⟨0, by decide⟩ : RatFunc K) = 0 := congrArg Subtype.val hv0
      have hψ0' : (v.1.2 0 : RatFunc K) = 0 := hψ0
      have hφ_zero : ∀ t : Fin 2, (v.1.1 t : RatFunc K) = 0 := fun t ↦ by
        have hres := ((C.mem_linearizedKeyEqSpace_iff 1 2 0 6 R v.1).mp v.2 t).2 (by omega)
        have hres_eq : C.keyEqResidual 1 2 0 6 R t v.1.1 v.1.2 = (v.1.1 t : RatFunc K) := by
          rw [C.keyEqResidual_def, Fin.sum_univ_one]
          simp [hψ0']
        rw [hres_eq] at hres
        have hmemV : (v.1.1 t : RatFunc K) ∈ TauCeti.riemannRochSpace (C.vDivisor 0 (t.1 + 1)) :=
          (v.1.1 t).2
        by_contra hne0
        have hmem_sub : (v.1.1 t : RatFunc K) ∈
            TauCeti.riemannRochSpace (C.vDivisor 0 (t.1 + 1) - C.evalDivisor) := by
          refine (TauCeti.mem_riemannRochSpace_iff_neg_le_ord hne0).mpr fun Q ↦ ?_
          have hQV := (TauCeti.mem_riemannRochSpace_iff_neg_le_ord hne0).mp hmemV Q
          have hQQ := (TauCeti.mem_riemannRochSpace_iff_neg_le_ord hne0).mp hres Q
          rw [WeilDivisor.coeff_sub]
          by_cases hQP : ∃ i : Fin 10, Q = C.places i
          · obtain ⟨i, rfl⟩ := hQP
            have hVi : (C.vDivisor 0 (t.1 + 1)).coeff (C.places i) = 0 := by
              rw [C.vDivisor_def, WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul,
                WeilDivisor.coeff_zsmul, C.coeff_divisorG_eq_zero i,
                WeilDivisor.coeff_ofPoint_of_ne (C.places_ne_inftyPlace i)]
              ring
            have hQi : (C.qDivisor 0 6 (t.1 + 1)).coeff (C.places i) = 0 := by
              rw [C.qDivisor_def, WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul,
                WeilDivisor.coeff_zsmul, WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul,
                C.coeff_divisorG_eq_zero i,
                WeilDivisor.coeff_ofPoint_of_ne (C.places_ne_inftyPlace i)]
              ring
            rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul, hQi, Nat.cast_one, one_mul] at hQQ
            rw [hVi]
            exact hQQ
          · push Not at hQP
            rw [C.coeff_evalDivisor_of_forall_ne hQP, sub_zero]
            exact hQV
        have hdegV : TauCeti.Divisor.degree (C.vDivisor 0 (t.1 + 1)) =
            ((t.1 + 1 : ℕ) : ℤ) * C.gamma := by
          rw [C.vDivisor_def, TauCeti.Divisor.degree_add, TauCeti.Divisor.degree_zsmul,
            TauCeti.Divisor.degree_zsmul, TauCeti.Divisor.degree_ofPoint,
            C.inftyPlace_degree_eq_one, ← C.gamma_def]
          ring
        have hdeg_neg : TauCeti.Divisor.degree (C.vDivisor 0 (t.1 + 1) - C.evalDivisor) < 0 := by
          rw [TauCeti.Divisor.degree_sub, hdegV, C.degree_evalDivisor, hγ]
          have : t.1 < 2 := t.2
          omega
        have hdim0 := TauCeti.Divisor.dim_eq_zero_of_degree_neg C.isFunctionField hdeg_neg
        have hbot :=
          (TauCeti.Divisor.dim_eq_zero_iff_riemannRochSpace_eq_bot C.isFunctionField _).mp hdim0
        rw [hbot, Submodule.mem_bot] at hmem_sub
        exact hne0 hmem_sub
      apply Subtype.ext
      apply Prod.ext
      · funext t; exact Subtype.ext (hφ_zero t)
      · funext j; fin_cases j; exact hv0
    have hfinW0 : FiniteDimensional K (TauCeti.riemannRochSpace (C.wDivisor 0 6 0)) :=
      TauCeti.finiteDimensional_riemannRochSpace C.isFunctionField _
    have hfinSp : Module.Finite K (C.LinearizedKeyEqSpace 1 2 0 6 R) :=
      Module.Finite.of_injective π hπ_inj
    have hle1 : Module.finrank K (C.LinearizedKeyEqSpace 1 2 0 6 R) ≤ 1 := by
      have h1 := LinearMap.finrank_le_finrank_of_injective hπ_inj
      have hdimW0 : Module.finrank K (TauCeti.riemannRochSpace (C.wDivisor 0 6 0)) = 1 := by
        rw [← TauCeti.Divisor.dim_def]
        have h := ratFunc_dim_zsmul_infty (k := K) 0
        have heq : C.wDivisor 0 6 0 = (0 : ℤ) • WeilDivisor.ofPoint (TauCeti.Place.infty K) := by
          rw [C.wDivisor_def]; dsimp only [C, ratFuncRSCode]; simp
        rw [heq]; omega
      omega
    have h1_V : ∀ t : Fin 2, (1 : RatFunc K) ∈ TauCeti.riemannRochSpace (C.vDivisor 0 (t.1 + 1)) :=
      fun t ↦ by
        have heq : C.vDivisor 0 (t.1 + 1) =
            ((4 * (t.1 + 1) : ℕ) : ℤ) • WeilDivisor.ofPoint (TauCeti.Place.infty K) := by
          rw [C.vDivisor_def]
          dsimp only [C, ratFuncRSCode]
          rw [zero_smul, zero_add, smul_smul]
          congr 1; push_cast; ring
        rw [heq, ← map_one (algebraMap K[X] (RatFunc K))]
        exact ratFunc_algebraMap_poly_mem_riemannRochSpace_infty 1
          (by rw [natDegree_one, Nat.cast_zero]; exact Int.natCast_nonneg _)
    have h1_W : ∀ j : Fin 1, (1 : RatFunc K) ∈ TauCeti.riemannRochSpace (C.wDivisor 0 6 j.1) := by
      intro j
      have hj0 : j.1 = 0 := by omega
      rw [hj0]
      have heq : C.wDivisor 0 6 0 = (0 : ℤ) • WeilDivisor.ofPoint (TauCeti.Place.infty K) := by
        rw [C.wDivisor_def]; dsimp only [C, ratFuncRSCode]; simp
      rw [heq, ← map_one (algebraMap K[X] (RatFunc K))]
      exact ratFunc_algebraMap_poly_mem_riemannRochSpace_infty 1 (by simp)
    let u0 : (∀ t : Fin 2, TauCeti.riemannRochSpace (C.vDivisor 0 (t.1 + 1))) ×
        (∀ j : Fin 1, TauCeti.riemannRochSpace (C.wDivisor 0 6 j.1)) :=
      (fun t ↦ ⟨1, h1_V t⟩, fun j ↦ ⟨1, h1_W j⟩)
    have hu0_mem : u0 ∈ C.LinearizedKeyEqSpace 1 2 0 6 R := by
      rw [C.mem_linearizedKeyEqSpace_iff]
      intro t
      refine ⟨fun hlt ↦ by omega, fun _ ↦ ?_⟩
      have hres_eq : C.keyEqResidual 1 2 0 6 R t u0.1 u0.2 =
          algebraMap K[X] (RatFunc K) (1 - Polynomial.X ^ (10 * (t.1 + 1))) := by
        rw [C.keyEqResidual_def, Fin.sum_univ_one]
        simp only [u0, Fin.val_zero, Nat.zero_le, ↓reduceIte, Nat.choose_zero_right, Nat.cast_one,
          one_smul, one_mul, Nat.sub_zero, R, pR, map_sub, map_one, map_pow, ← pow_mul]
      rw [hres_eq]
      set qpoly : K[X] := 1 - Polynomial.X ^ (10 * (t.1 + 1))
      have hQeq : C.qDivisor 0 6 (t.1 + 1) =
          ((10 * (t.1 + 1) : ℕ) : ℤ) • WeilDivisor.ofPoint (TauCeti.Place.infty K) := by
        rw [C.qDivisor_def, zero_smul, zero_add, hdiv10, smul_smul]
        congr 1; push_cast; ring
      have hmemQ : algebraMap K[X] (RatFunc K) qpoly ∈
          TauCeti.riemannRochSpace (C.qDivisor 0 6 (t.1 + 1)) := by
        rw [hQeq]
        refine ratFunc_algebraMap_poly_mem_riemannRochSpace_infty qpoly ?_
        have hle : qpoly.natDegree ≤ 10 * (t.1 + 1) := by
          refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
          simp [Polynomial.natDegree_one]
        exact_mod_cast hle
      have hQcoeff : ∀ i : Fin 10, (C.qDivisor 0 6 (t.1 + 1)).coeff (C.places i) = 0 := fun i ↦ by
        have hne : C.places i ≠ TauCeti.Place.infty K := C.places_ne_inftyPlace i
        rw [hQeq, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hne, mul_zero]
      have hev0 : TauCeti.Divisor.goppaEvalLinearMap C.places_degree_eq_one hQcoeff
          ⟨algebraMap K[X] (RatFunc K) qpoly, hmemQ⟩ = 0 := by
        ext i
        rw [TauCeti.Divisor.goppaEvalLinearMap_apply, ← C.evalAt_def (hQcoeff i) hmemQ,
          ← C.evalWord_apply_of_mem_riemannRochSpace (hQcoeff i) hmemQ,
          ratFuncRSCode_evalWord_poly, Pi.zero_apply]
        simp only [qpoly, eval_sub, eval_one, eval_pow, eval_X, pow_mul, hα_pow10 i, one_pow,
          sub_self]
      have hmem_sub := (TauCeti.Divisor.goppaEvalLinearMap_eq_zero_iff C.places_injective
        C.places_degree_eq_one hQcoeff ⟨algebraMap K[X] (RatFunc K) qpoly, hmemQ⟩).mp hev0
      simpa [PointedGoppaCode.evalDivisor_def] using hmem_sub
    have hu0_ne : (⟨u0, hu0_mem⟩ : C.LinearizedKeyEqSpace 1 2 0 6 R) ≠ 0 := by
      intro h0
      have := congrArg
        (fun v : C.LinearizedKeyEqSpace 1 2 0 6 R ↦ (v.1.2 ⟨0, by decide⟩ : RatFunc K)) h0
      exact one_ne_zero this
    have hpos : 0 < Module.finrank K (C.LinearizedKeyEqSpace 1 2 0 6 R) := by
      by_contra h0
      push Not at h0
      have hfin0 : Module.finrank K (C.LinearizedKeyEqSpace 1 2 0 6 R) = 0 := by omega
      have : Subsingleton (C.LinearizedKeyEqSpace 1 2 0 6 R) :=
        Module.finrank_zero_iff.mp hfin0
      exact hu0_ne (Subsingleton.elim _ _)
    omega
  refine ⟨⟨by decide⟩, C, r, R, hρ, hR, hg, hγ, hr_ne, hR_interp, ?_, hcols_le, hker_eq1⟩
  rw [hg, hγ]
  norm_num

/-- The literal failure-region set `{τ : ℤ | systemRows + 1 < systemCols}` is unbounded above for
every code with `1 ≤ s` and `1 ≤ l` (justifying the uniqueness region `systemCols ≤ systemRows + 1`
in `decodingRadiusSet`). -/
theorem erratum5a_unbounded_failure_region {k F : Type*} [Field k] [Field F] [Algebra k F]
    {n : ℕ} (C : PointedGoppaCode k F n) {s l : ℕ} (hs : 1 ≤ s) (hl : 1 ≤ l) (ρ : ℤ) :
    ¬ BddAbove {tau : ℤ |
      C.systemRows s l ((s : ℤ) * tau + (C.genus : ℤ)) ρ + 1 <
        C.systemCols s l ((s : ℤ) * tau + (C.genus : ℤ)) ρ} := by
  intro ⟨M, hM⟩
  obtain ⟨B, hB⟩ := C.bddAbove_decodingRadiusSet hs hl ρ
  set tau : ℤ := max M B + 1
  have hnotmem : tau ∉ C.decodingRadiusSet s l ρ := fun hmem ↦ by
    have hle := hB hmem
    omega
  rw [C.mem_decodingRadiusSet_iff] at hnotmem
  have hgt : C.systemRows s l ((s : ℤ) * tau + (C.genus : ℤ)) ρ + 1 <
      C.systemCols s l ((s : ℤ) * tau + (C.genus : ℤ)) ρ := by omega
  have hleM := hM hgt
  omega

/-- Concrete `PointedGoppaCode` counterexamples for the Corollary defining `τ_max(ℓ, s)`:
(1) on Hermitian `H_4` (`n = 64, γ = 15, g = 6, s = 2, ℓ = 4`), `C₁.decodingRadius 2 4 49 = 29 ≠ 30`
(refuting the printed `+ ℓ/(s(ℓ+1))` term); and
(2) on a genus-0 Reed–Solomon code over `𝔽_{23}` (`n = 21, γ = 10, g = 0, s = 1, ℓ = 2, ρ = 0`),
`C.decodingRadius 1 2 0 < 3 = C.tauMaxBound 1 2` (showing strict inequality when `γ + ρ < n`). -/
theorem erratum5b_decodingRadius_corollary_sign_and_strict_lt :
    ∃ (_ : Fact (Nat.Prime 23)),
    (∃ (F : Type) (_ : Field F) (_ : Algebra (GaloisField 2 4) F)
      (C₁ : PointedGoppaCode (GaloisField 2 4) F 64),
      (∃ x y : F, TauCeti.IsHermitianCoordinates (GaloisField 2 4) 4 x y) ∧
      C₁.gamma = 15 ∧
      C₁.decodingRadius 2 4 49 = 29 ∧
      (⌊((2 * (4 : ℝ) - 2 + 1) / (2 * (4 + 1))) * 64 - (4 / (2 * 2)) * 15 +
          4 / (2 * (4 + 1))⌋ = (30 : ℤ))) ∧
    (∃ C : PointedGoppaCode (ZMod 23) (RatFunc (ZMod 23)) 21,
      C.genus = 0 ∧ C.gamma = 10 ∧
      C.tauMaxBound 1 2 = 3 ∧
      C.decodingRadius 1 2 0 < C.tauMaxBound 1 2) := by
  refine ⟨⟨by decide⟩, ?_, ?_⟩
  · obtain ⟨F, _, _, _, hcoord, _, _, ⟨C₁, _, hγ₁, _, _, _, hrad₁⟩, _⟩ := hermitian_H4_table1
    exact ⟨F, inferInstance, inferInstance, C₁, hcoord, hγ₁,
      hrad₁ 49 (by omega), by norm_num⟩
  · let K := ZMod 23
    let α : Fin 21 → K := fun i ↦ (i.1 : K)
    have hα : Function.Injective α := zmod_cast_fin_injective (by decide)
    let C := ratFuncRSCode K α hα 10
    have hg : C.genus = 0 := ratFuncRSCode_genus K α hα 10
    have hγ : C.gamma = 10 := ratFuncRSCode_gamma K α hα 10
    have hτ : C.tauMaxBound 1 2 = 3 := by
      rw [PointedGoppaCode.tauMaxBound_def, PointedGoppaCode.tauMaxReal_def, hγ]
      norm_num
    have hlt : C.decodingRadius 1 2 0 < 3 := by
      have hle := C.decodingRadius_le_tauMaxBound (s := 1) (l := 2) (by decide) (by decide)
        (ρ := 0) le_rfl
      rw [hτ] at hle
      refine lt_of_le_of_ne hle fun hEq ↦ ?_
      have hmem := C.decodingRadius_mem (s := 1) (l := 2) (by decide) (by decide) 0
      rw [C.mem_decodingRadiusSet_iff, hEq, hg] at hmem
      simp only [Nat.cast_one, one_mul, Nat.cast_zero, add_zero] at hmem
      have hV1 : (C.vDivisor 3 1).dim = 14 := by
        have h := ratFunc_dim_zsmul_infty (k := K) 13
        have heq : C.vDivisor 3 1 = (13 : ℤ) • WeilDivisor.ofPoint (TauCeti.Place.infty K) := by
          rw [C.vDivisor_def]; dsimp only [C, ratFuncRSCode]
          rw [smul_smul, ← add_zsmul]; norm_num
        rw [heq]; omega
      have hV2 : (C.vDivisor 3 2).dim = 24 := by
        have h := ratFunc_dim_zsmul_infty (k := K) 23
        have heq : C.vDivisor 3 2 = (23 : ℤ) • WeilDivisor.ofPoint (TauCeti.Place.infty K) := by
          rw [C.vDivisor_def]; dsimp only [C, ratFuncRSCode]
          rw [smul_smul, ← add_zsmul]; norm_num
        rw [heq]; omega
      have hW0 : (C.wDivisor 3 0 0).dim = 4 := by
        have h := ratFunc_dim_zsmul_infty (k := K) 3
        have heq : C.wDivisor 3 0 0 = (3 : ℤ) • WeilDivisor.ofPoint (TauCeti.Place.infty K) := by
          rw [C.wDivisor_def]; dsimp only [C, ratFuncRSCode]; simp
        rw [heq]; omega
      have hQ1 : (C.qDivisor 3 0 1).dim = 14 := by
        have h := C.dim_qDivisor_eq 3 0 1 (by rw [hg, hγ]; omega)
        rw [hg, hγ] at h; omega
      have hQ2 : (C.qDivisor 3 0 2).dim = 24 := by
        have h := C.dim_qDivisor_eq 3 0 2 (by rw [hg, hγ]; omega)
        rw [hg, hγ] at h; omega
      have hQ1sub : (C.qDivisor 3 0 1 - (1 : ℤ) • C.evalDivisor).dim = 0 := by
        have hdegQ1 : TauCeti.Divisor.degree (C.qDivisor 3 0 1) = 13 := by
          rw [C.qDivisor_def, TauCeti.Divisor.degree_add, TauCeti.Divisor.degree_zsmul,
            TauCeti.Divisor.degree_zsmul, TauCeti.Divisor.degree_add, TauCeti.Divisor.degree_zsmul,
            TauCeti.Divisor.degree_ofPoint, C.inftyPlace_degree_eq_one]
          have hGdeg : TauCeti.Divisor.degree C.divisorG = 10 := by rw [← C.gamma_def, hγ]
          rw [hGdeg]; norm_num
        have hdeg : TauCeti.Divisor.degree (C.qDivisor 3 0 1 - (1 : ℤ) • C.evalDivisor) < 0 := by
          rw [TauCeti.Divisor.degree_sub, hdegQ1, TauCeti.Divisor.degree_zsmul,
            C.degree_evalDivisor]; norm_num
        exact TauCeti.Divisor.dim_eq_zero_of_degree_neg C.isFunctionField hdeg
      have hQ2sub : (C.qDivisor 3 0 2 - (1 : ℤ) • C.evalDivisor).dim = 3 := by
        have hdegQ2 : TauCeti.Divisor.degree (C.qDivisor 3 0 2) = 23 := by
          rw [C.qDivisor_def, TauCeti.Divisor.degree_add, TauCeti.Divisor.degree_zsmul,
            TauCeti.Divisor.degree_zsmul, TauCeti.Divisor.degree_add, TauCeti.Divisor.degree_zsmul,
            TauCeti.Divisor.degree_ofPoint, C.inftyPlace_degree_eq_one]
          have hGdeg : TauCeti.Divisor.degree C.divisorG = 10 := by rw [← C.gamma_def, hγ]
          rw [hGdeg]; norm_num
        have hdeg : TauCeti.Divisor.degree (C.qDivisor 3 0 2 - (1 : ℤ) • C.evalDivisor) = 2 := by
          rw [TauCeti.Divisor.degree_sub, hdegQ2, TauCeti.Divisor.degree_zsmul,
            C.degree_evalDivisor]; norm_num
        have hrr :=
          TauCeti.Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
            C.isFunctionField C.isIntegrallyClosedIn (by rw [hdeg, ← C.genus_def, hg]; omega)
        rw [hdeg, ← C.genus_def, hg] at hrr; omega
      rw [C.systemCols_def, C.systemRows_def, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_two,
        PointedGoppaCode.leftKernelRows_def, PointedGoppaCode.leftKernelRows_def] at hmem
      simp only [Fin.val_zero, Fin.val_one, Nat.reduceAdd, Nat.lt_irrefl, ↓reduceIte,
        Nat.not_lt_of_ge (by decide : 1 ≤ 2), Nat.cast_one] at hmem
      omega
    exact ⟨C, hg, hγ, hτ, by omega⟩

/-- When `γ = 0` and `0 < n`, `s_i = ⌊√(0/n) i⌋ + 1 = 1` gives `τ_max_real(1, i) ≤ n - 1`, staying
at distance at least `1` from `n(1 - √(0/n)) = n` for every `i`. -/
theorem erratum6_asymptotics_zero_gamma_and_table1_row3 {k F : Type*} [Field k] [Field F]
    [Algebra k F] {n : ℕ} (C : PointedGoppaCode k F n) (hγ : C.gamma = 0) (hn : 0 < n) (i : ℕ) :
    let s := Nat.floor (Real.sqrt ((C.gamma : ℝ) / (n : ℝ)) * (i : ℝ)) + 1
    (1 : ℝ) ≤ (n : ℝ) * (1 - Real.sqrt ((C.gamma : ℝ) / (n : ℝ))) - C.tauMaxReal s i := by
  intro s
  have hs1 : s = 1 := by
    dsimp only [s]
    rw [hγ]
    simp
  rw [hs1, PointedGoppaCode.tauMaxReal_def, hγ]
  simp only [Int.cast_zero, zero_div, Real.sqrt_zero, sub_zero, mul_one, Nat.cast_one]
  have hi1_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have hi1_ne : (i : ℝ) + 1 ≠ 0 := ne_of_gt hi1_pos
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hid : (n : ℝ) - ((2 * (i : ℝ) - 1 + 1) / (2 * ((i : ℝ) + 1)) * (n : ℝ) -
      (i : ℝ) / (2 * 1) * 0 - (i : ℝ) / (1 * ((i : ℝ) + 1))) =
      ((n : ℝ) + (i : ℝ)) / ((i : ℝ) + 1) := by
    field_simp [hi1_ne]
    ring
  simp only [mul_one] at hid
  rw [hid, le_div_iff₀ hi1_pos]
  linarith

/-- Concrete non-degenerate witnesses for the asymptotic decoding-radius theorem:
(1) genus-0 code over `𝔽_5` with `γ = 0, n = 2` witnessing the `≥ 1` gap;
(2) genus-0 code over `𝔽_5` with `γ = n = 2` where `s_i = i + 1 > i` and `C.tauMaxBound s_i i = -1`
for all `i ≥ 1` while `n(1 - √(γ/n)) = 0`; and
(3) Hermitian `H_4` code (`n = 64, γ = 15`) where `n(1 - √(γ/n)) = 64 - 8√15 ∉ ℤ`, so
`n(1 - √(γ/n)) - (C.tauMaxBound s_i i : ℝ)` is not `O(1/i)` outside the floor. -/
theorem erratum6b_asymptotics_gamma_eq_n_and_non_integer_johnson :
    ∃ (_ : Fact (Nat.Prime 5)),
    (∃ C : PointedGoppaCode (ZMod 5) (RatFunc (ZMod 5)) 2,
      C.genus = 0 ∧ C.gamma = 0 ∧
      ∀ i : ℕ, (1 : ℝ) ≤ (2 : ℝ) * (1 - Real.sqrt ((C.gamma : ℝ) / (2 : ℝ))) -
        C.tauMaxReal (Nat.floor (Real.sqrt ((C.gamma : ℝ) / (2 : ℝ)) * (i : ℝ)) + 1) i) ∧
    (∃ C : PointedGoppaCode (ZMod 5) (RatFunc (ZMod 5)) 2,
      C.genus = 0 ∧ C.gamma = 2 ∧
      ∀ i : ℕ, 1 ≤ i →
        i < Nat.floor (Real.sqrt ((C.gamma : ℝ) / (2 : ℝ)) * (i : ℝ)) + 1 ∧
        C.tauMaxBound (Nat.floor (Real.sqrt ((C.gamma : ℝ) / (2 : ℝ)) * (i : ℝ)) + 1) i = -1) ∧
    (∃ (F : Type) (_ : Field F) (_ : Algebra (GaloisField 2 4) F)
      (C : PointedGoppaCode (GaloisField 2 4) F 64),
      (∃ x y : F, TauCeti.IsHermitianCoordinates (GaloisField 2 4) 4 x y) ∧
      C.gamma = 15 ∧
      ¬ ((fun i : ℕ ↦
        (64 : ℝ) * (1 - Real.sqrt ((C.gamma : ℝ) / (64 : ℝ))) -
          (C.tauMaxBound (Nat.floor (Real.sqrt ((C.gamma : ℝ) / (64 : ℝ)) * (i : ℝ)) + 1) i : ℝ))
        =O[atTop] (fun i : ℕ ↦ (1 : ℝ) / (i : ℝ)))) := by
  refine ⟨⟨by decide⟩, ?_, ?_, ?_⟩
  · let C := ratFuncRSCode (ZMod 5) (fun i : Fin 2 ↦ (i.1 : ZMod 5))
      (zmod_cast_fin_injective (by decide)) 0
    exact ⟨C, ratFuncRSCode_genus (ZMod 5) _ _ 0, ratFuncRSCode_gamma (ZMod 5) _ _ 0,
      fun i ↦ erratum6_asymptotics_zero_gamma_and_table1_row3 C
        (ratFuncRSCode_gamma (ZMod 5) _ _ 0) (by decide) i⟩
  · let C := ratFuncRSCode (ZMod 5) (fun i : Fin 2 ↦ (i.1 : ZMod 5))
      (zmod_cast_fin_injective (by decide)) 2
    have hg : C.genus = 0 := ratFuncRSCode_genus (ZMod 5) _ _ 2
    have hγ : C.gamma = 2 := ratFuncRSCode_gamma (ZMod 5) _ _ 2
    refine ⟨C, hg, hγ, fun i hi ↦ ?_⟩
    have hs : Nat.floor (Real.sqrt ((C.gamma : ℝ) / (2 : ℝ)) * (i : ℝ)) + 1 = i + 1 := by
      rw [hγ]
      simp
    refine ⟨by omega, ?_⟩
    rw [hs, PointedGoppaCode.tauMaxBound_def, PointedGoppaCode.tauMaxReal_def, hγ]
    rw [Int.floor_eq_iff]
    have hi1_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have hi1_ne : (i : ℝ) + 1 ≠ 0 := ne_of_gt hi1_pos
    have hid : ((2 * (i : ℝ) - ((i + 1 : ℕ) : ℝ) + 1) / (2 * ((i : ℝ) + 1)) * ((2 : ℕ) : ℝ) -
        (i : ℝ) / (2 * ((i + 1 : ℕ) : ℝ)) * ((2 : ℤ) : ℝ) -
        (i : ℝ) / (((i + 1 : ℕ) : ℝ) * ((i : ℝ) + 1))) =
        -(i : ℝ) / (((i : ℝ) + 1) ^ 2) := by
      push_cast
      field_simp [hi1_ne]
      ring
    simp only [Int.cast_neg, Int.cast_one, neg_add_cancel]
    rw [hid]
    have hsq_pos : (0 : ℝ) < ((i : ℝ) + 1) ^ 2 := by positivity
    have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (by omega : 0 < i)
    constructor
    · rw [le_div_iff₀ hsq_pos]
      nlinarith
    · exact div_neg_of_neg_of_pos (by linarith) hsq_pos
  · obtain ⟨F, _, _, _, hcoord, _, _, ⟨C, _, hγ, _, _, _, _⟩, _⟩ := hermitian_H4_table1
    refine ⟨F, inferInstance, inferInstance, C, hcoord, hγ, ?_⟩
    intro hO
    set L : ℝ := (64 : ℝ) * (1 - Real.sqrt ((15 : ℝ) / 64))
    have hL_not_int : ∀ m : ℤ, L ≠ (m : ℝ) := by
      intro m hLm
      have hsqrt15_eq : Real.sqrt 15 = (64 - (m : ℝ)) / 8 := by
        have h1 : Real.sqrt ((15 : ℝ) / 64) = Real.sqrt 15 / 8 := by
          rw [Real.sqrt_div (by norm_num), show Real.sqrt 64 = 8 by
            rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        dsimp only [L] at hLm
        rw [h1] at hLm
        linarith
      have hsq : (64 - m) ^ 2 = 960 := by
        have hsqR : ((64 - (m : ℝ)) / 8) ^ 2 = 15 := by
          rw [← hsqrt15_eq, Real.sq_sqrt (by norm_num)]
        have hsqR' : (64 - (m : ℝ)) ^ 2 = 960 := by linarith
        exact_mod_cast hsqR'
      rcases le_or_gt (64 - m) 0 with hle0 | hgt0
      · rcases le_or_gt (64 - m) (-31) with h1 | h2
        · nlinarith
        · nlinarith
      · rcases le_or_gt (64 - m) 30 with h1 | h2
        · nlinarith
        · nlinarith
    have hL_lo : (⌊L⌋ : ℝ) < L :=
      lt_of_le_of_ne (Int.floor_le L) (Ne.symm (hL_not_int ⌊L⌋))
    have hL_hi : L < (⌊L⌋ : ℝ) + 1 := Int.lt_floor_add_one L
    set δ : ℝ := min (L - (⌊L⌋ : ℝ)) ((⌊L⌋ : ℝ) + 1 - L)
    have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hL_lo) (sub_pos.mpr hL_hi)
    have hdist : ∀ m : ℤ, δ ≤ |L - (m : ℝ)| := fun m ↦ by
      rcases le_or_gt m ⌊L⌋ with hle | hgt
      · have hm_le : (m : ℝ) ≤ (⌊L⌋ : ℝ) := by exact_mod_cast hle
        have hnonneg : 0 ≤ L - (m : ℝ) := by linarith
        rw [abs_of_nonneg hnonneg]
        exact le_trans (min_le_left _ _) (by linarith)
      · have hm_ge : (⌊L⌋ : ℝ) + 1 ≤ (m : ℝ) := by
          have : ⌊L⌋ + 1 ≤ m := by omega
          exact_mod_cast this
        have hneg : L - (m : ℝ) ≤ 0 := by linarith
        rw [abs_of_nonpos hneg]
        exact le_trans (min_le_right _ _) (by linarith)
    obtain ⟨c, hc⟩ := hO.bound
    obtain ⟨N, hN⟩ := exists_nat_gt (c / δ)
    have hev : ∀ᶠ i : ℕ in atTop,
        ‖(64 : ℝ) * (1 - Real.sqrt ((C.gamma : ℝ) / (64 : ℝ))) -
          (C.tauMaxBound (Nat.floor (Real.sqrt ((C.gamma : ℝ) / (64 : ℝ)) * (i : ℝ)) + 1) i : ℝ)‖ ≤
        c * ‖(1 : ℝ) / (i : ℝ)‖ ∧ max N 1 ≤ i :=
      hc.and (eventually_ge_atTop (max N 1))
    obtain ⟨i, hci, hi⟩ := hev.exists
    have hi1 : 1 ≤ i := le_trans (le_max_right _ _) hi
    have hiN : N ≤ i := le_trans (le_max_left _ _) hi
    have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (by omega : 0 < i)
    rw [hγ, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hci
    have hci' : δ ≤ c / (i : ℝ) := by
      have hdm := hdist (C.tauMaxBound (Nat.floor (Real.sqrt ((15 : ℝ) / 64) * (i : ℝ)) + 1) i)
      have hL_eq : (64 : ℝ) * (1 - Real.sqrt (((15 : ℤ) : ℝ) / 64)) = L := by
        dsimp only [L]; norm_num
      rw [hL_eq] at hci
      have : c * (1 / (i : ℝ)) = c / (i : ℝ) := by ring
      linarith
    have h1 : c / δ < (i : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hiN)
    have h2 : c < δ * (i : ℝ) := by
      have := (div_lt_iff₀ hδ_pos).mp h1
      linarith
    have h3 : δ * (i : ℝ) ≤ c := (le_div_iff₀ hi_pos).mp hci'
    linarith

/-- Suzuki rational-place comparison:
(1) `S_1` (`q₀ = 1, q = 2`) over `𝔽_2` (`GaloisField 2 1`) has `q ^ 2 + 1 = 5` rational places;
(2) `S_1` over `𝔽_{16}` (`GaloisField 2 4`) has `25` rational places; and
(3) `S_8` (`q₀ = 2, q = 8 > 2`) over `𝔽_{8^4}` (`GaloisField 2 12`) has strictly more than
`8 ^ 2 + 1 = 65` rational places, refuting the claim of `q ^ 2 + 1` rational places over `𝔽_{q^4}`
for `q = 2 q₀ ^ 2 > 2`. -/
theorem erratum7_suzuki_rational_places :
    (∃ (F₁ : Type) (_ : Field F₁) (_ : Algebra (GaloisField 2 1) F₁),
      TauCeti.IsFunctionField (GaloisField 2 1) F₁ ∧
      (∃ x y : F₁, IsSuzukiCoordinates (GaloisField 2 1) 1 x y) ∧
      Nat.card {P : TauCeti.Place (GaloisField 2 1) F₁ // P.degree = 1} = 5) ∧
    (∃ (F₂ : Type) (_ : Field F₂) (_ : Algebra (GaloisField 2 4) F₂),
      TauCeti.IsFunctionField (GaloisField 2 4) F₂ ∧
      (∃ x y : F₂, IsSuzukiCoordinates (GaloisField 2 4) 1 x y) ∧
      Nat.card {P : TauCeti.Place (GaloisField 2 4) F₂ // P.degree = 1} = 25) ∧
    (∃ (F₃ : Type) (_ : Field F₃) (_ : Algebra (GaloisField 2 12) F₃),
      TauCeti.IsFunctionField (GaloisField 2 12) F₃ ∧
      (∃ x y : F₃, IsSuzukiCoordinates (GaloisField 2 12) 2 x y) ∧
      65 < Nat.card {P : TauCeti.Place (GaloisField 2 12) F₃ // P.degree = 1}) := by
  refine ⟨?_, ?_, ?_⟩
  · let _ : Fintype (GaloisField 2 1) := Fintype.ofFinite _
    obtain ⟨F₁, _, _, hF₁, x₁, y₁, hS₁⟩ :=
      exists_suzukiFunctionField (GaloisField 2 1) (r := 0) (q₀ := 1) rfl
    have hcard₁ : Fintype.card (GaloisField 2 1) = 2 := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card 2 1 (by decide)]
      norm_num
    exact ⟨F₁, inferInstance, inferInstance, hF₁, ⟨x₁, y₁, hS₁⟩,
      suzuki_natCard_degree_one_places (r := 0) (q₀ := 1) (q := 2) rfl rfl hcard₁ hS₁⟩
  · let _ : Fintype (GaloisField 2 4) := Fintype.ofFinite _
    obtain ⟨F₂, _, _, hF₂, x₂, y₂, hS₂⟩ :=
      exists_suzukiFunctionField (GaloisField 2 4) (r := 0) (q₀ := 1) rfl
    have hcard₂ : Fintype.card (GaloisField 2 4) = 16 := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card 2 4 (by decide)]
      norm_num
    exact ⟨F₂, inferInstance, inferInstance, hF₂, ⟨x₂, y₂, hS₂⟩,
      suzuki_q_eq_two_over_gf16_natCard_degree_one_places hcard₂ hS₂⟩
  · let _ : Fintype (GaloisField 2 12) := Fintype.ofFinite _
    obtain ⟨F₃, _, _, hF₃, x₃, y₃, hS₃⟩ :=
      exists_suzukiFunctionField (GaloisField 2 12) (r := 1) (q₀ := 2) rfl
    have hcard₃ : Fintype.card (GaloisField 2 12) = 4096 := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card 2 12 (by decide)]
      norm_num
    exact ⟨F₃, inferInstance, inferInstance, hF₃, ⟨x₃, y₃, hS₃⟩,
      suzuki_q_eq_eight_over_gf4096_natCard_degree_one_places_gt hcard₃ hS₃⟩

end RatFuncHelpers

end Papers.arxiv_2105_00178
