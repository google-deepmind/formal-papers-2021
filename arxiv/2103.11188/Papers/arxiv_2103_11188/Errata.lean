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

public import Papers.arxiv_2103_11188.ErrataDivisor

import Mathlib.Tactic.FinCases
import Papers.arxiv_2103_11188.ResidueDuality
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Uniqueness

/-!
# Seven-Point Counterexamples for Section 4, Remark 3.10, and Section 5.1 Statement Typos

This module constructs concrete `RatFunc (ZMod 7)` (`Fin 7 → ZMod 7`) and integer parameter
counterexamples attesting the remaining statement repairs in Isabella Panaccione, *"Attaining
Sudan's decoding radius with no genus penalty for algebraic geometry codes"* (`arXiv:2103.11188v2`),
continuing `Papers.arxiv_2103_11188.ErrataDivisor`:

1. **Erratum 2a (`\label{def:Si}`, `ms.tex:844–846`)**: `ms.tex` prints `δ_{y^2}(f)` instead of
   `δ_{y^i}(f)`. On `RatFunc (ZMod 7)` (`n = 7`, `G = 1 • P_∞`, `F₂ = 2 • P_∞`, `G' = 6 • P_∞`,
   `t = 2`, `i = 3`), `ev_P(S_3(F₂)) = K_y^{(3)}` holds while
   `S_3^{printed}(F₂) ≠ S_3(F₂)` and `ev_P(S_3^{printed}(F₂)) ≠ K_y^{(3)}`.
2. **Erratum 3 (`\label{def:Kyi}`, `ms.tex:849–851`)**: `ms.tex` prints `⟨a * y, b⟩ = 0` instead
   of `⟨a * y^i, b⟩ = 0`. On the same 7-point code at `i = 2`, `ev_P(S_2(F₂)) = K_y^{(2)}` holds
   for `powerErrorLocatingKernel` and fails for `printedPowerErrorLocatingKernel`.
3. **Remark 3.10 (`ms.tex:681, 691`)**: `ms.tex` prints `L(F - 2G)` and `L(F - P - 2G' - D + D_e)`
   with wrong signs on `2G` and `2G'`. On the 7-point code (`F₃ = 3 • P_∞`, `P₀ = P_X`,
   `Λ = X^2 (X - 1)`, `g = Λ`, `h = Λ * f_e`), `Λ ∈ S_1(F₃ - P₀) ⊓ S_2(F₃)` violates the
   printed `\eqref{appart}` while satisfying the repaired `\eqref{appart}`, and
   `g * f_e ∈ L(F₃ - P₀ + 2G' - D + D_e) \ {0}` while `L(F₃ - P₀ - 2G' - D + D_e) = ⊥`.
4. **Erratum 4 (`ms.tex:936`)**: Section 5.1 claims `(ii') → (iii')` whenever `2g > ℓ` and
   `deg G ≥ 0`, which fails at `ℓ = 2`, `g = 2`, `deg G = 1`, `n = 16`, `t = 9`.

## Main declarations

- `Papers.arxiv_2103_11188.errata7Points`, `Papers.arxiv_2103_11188.errata7Place`,
  `Papers.arxiv_2103_11188.errata7DivisorG`, `Papers.arxiv_2103_11188.errata7DivisorF₂`,
  `Papers.arxiv_2103_11188.errata7DivisorF₃`, `Papers.arxiv_2103_11188.errata7DivisorG'`,
  `Papers.arxiv_2103_11188.errata7WordC`, `Papers.arxiv_2103_11188.errata7WordE`,
  `Papers.arxiv_2103_11188.errata7WordY`, `Papers.arxiv_2103_11188.errata7Fe`,
  `Papers.arxiv_2103_11188.errata7Fy`, `Papers.arxiv_2103_11188.errata7Fy_mem`,
  `Papers.arxiv_2103_11188.errata7ParityVec`: seven-point `RatFunc (ZMod 7)` decoding instance.
- `Papers.arxiv_2103_11188.erratum2_effective_counterexample`: Erratum 2a witness.
- `Papers.arxiv_2103_11188.erratum3_powerKernel_counterexample`: Erratum 3 witness.
- `Papers.arxiv_2103_11188.remark3_10_sign_typos_counterexample`: Remark 3.10 witness.
- `Papers.arxiv_2103_11188.erratum4_param_implication_counterexample`: Erratum 4 witness.

## Source correspondence

- `ms.tex` (`arXiv:2103.11188v2`):
  - Section 3.2 (`ms.tex:681, 691`, Remark 3.10): `remark3_10_sign_typos_counterexample`.
  - Section 4.2 (`ms.tex:844–851`):
    `erratum2_effective_counterexample`, `erratum3_powerKernel_counterexample`.
  - Section 5.1 (`ms.tex:936`): `erratum4_param_implication_counterexample`.
-/

public section

namespace Papers.arxiv_2103_11188

open scoped BigOperators
open Polynomial TauCeti TauCeti.AlgebraicGeometry TauCeti.Divisor

/-! ### Part 1: Local `RatFunc (ZMod 7)` Helpers -/

section RatFuncHelpers

local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

attribute [local instance 2000] RatFunc.instAlgebraOfPolynomial

private lemma errata_goppaEvalCode_congr {k F ι : Type*} [Field k] [Field F] [Algebra k F]
    {P : ι → Place k F} (hP : ∀ i, (P i).degree = 1) {D₁ D₂ : Divisor k F} (h : D₁ = D₂)
    (h₁ : ∀ i, D₁.coeff (P i) = 0) (h₂ : ∀ i, D₂.coeff (P i) = 0) :
    goppaEvalCode hP h₁ = goppaEvalCode hP h₂ := by subst h; rfl

private lemma coeff_add_nsmul_infty {ι : Type*} (pts : ι → ZMod 7)
    {M : Divisor (ZMod 7) (RatFunc (ZMod 7))} {n : ℕ}
    (hM : M = (n : ℤ) • WeilDivisor.ofPoint (Place.infty (ZMod 7))) (j : ι) :
    M.coeff (ratFuncReedSolomonPlace pts j) = 0 :=
  hM ▸ coeff_zsmul_ofPoint_infty_ratFuncReedSolomonPlace pts n j

private lemma algPoly_mem_rr {n : ℕ} {D : Divisor (ZMod 7) (RatFunc (ZMod 7))}
    (hD : D = (n : ℤ) • WeilDivisor.ofPoint (Place.infty (ZMod 7))) (q : (ZMod 7)[X])
    (hq : q.natDegree ≤ n) :
    algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) q ∈ riemannRochSpace D :=
  hD ▸ mem_riemannRochSpace_zsmul_ofPoint_infty_iff.mpr ⟨q, degree_le_of_natDegree_le hq, rfl⟩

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

private lemma valuation_X_sub_C_eq_one {P : Place (ZMod 7) (RatFunc (ZMod 7))}
    (hPinf : P ≠ Place.infty (ZMod 7)) (a : ZMod 7)
    (hPa : P ≠ Place.adicOfIrreducible (irreducible_X_sub_C a)) :
    P.valuation (RatFunc.X - RatFunc.C a) = 1 := by
  rw [P.valuation_eq_exp_neg_ord (RatFunc.X_sub_C_ne_zero a),
    Place.ord_X_sub_C_eq_zero_of_ne a hPa hPinf, neg_zero, WithZero.exp_zero]

private lemma mem_dual_ratFuncRS_of_monomials {ι : Type*} [Fintype ι] (pts : ι → ZMod 7)
    {m : ℕ} {v : ι → ZMod 7}
    (hv : ∀ k : Fin (m + 1), (fun j : ι ↦ pts j ^ k.1) ⬝ᵥ v = 0) :
    v ∈ (ratFuncReedSolomonCode pts m).euclideanDual := by
  rw [Submodule.mem_euclideanDual]; intro c hc
  obtain ⟨p, hpdeg, rfl⟩ := (mem_ratFuncReedSolomonCode_iff pts m).mp hc
  have hnat : p.natDegree < m + 1 := by
    by_cases hp0 : p = 0; · simp [hp0]
    exact Nat.lt_succ_of_le (natDegree_le_of_degree_le hpdeg)
  rw [as_sum_range_C_mul_X_pow' p hnat]
  have heval : (fun j ↦ (∑ k ∈ Finset.range (m + 1), C (p.coeff k) * X ^ k).eval (pts j)) =
      ∑ k ∈ Finset.range (m + 1), p.coeff k • (fun j ↦ pts j ^ k) := by
    ext j; simp [eval_finsetSum, smul_eq_mul]
  rw [heval, sum_dotProduct]; refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [smul_dotProduct, hv ⟨k, Finset.mem_range.mp hk⟩, smul_zero]

private lemma infty_zsmul_add_nsmul (a b : ℤ) (m : ℕ) :
    (b • WeilDivisor.ofPoint (Place.infty (ZMod 7))) +
        m • (a • WeilDivisor.ofPoint (Place.infty (ZMod 7))) =
      (b + (m : ℤ) * a) • WeilDivisor.ofPoint (Place.infty (ZMod 7)) := by
  rw [← natCast_zsmul, smul_smul, ← add_zsmul, mul_comm]

private lemma infty_divisor_add_nsmul (a b m : ℕ) :
    ((b : ℤ) • WeilDivisor.ofPoint (Place.infty (ZMod 7))) +
        m • ((a : ℤ) • WeilDivisor.ofPoint (Place.infty (ZMod 7))) =
      ((b + m * a : ℕ) : ℤ) • WeilDivisor.ofPoint (Place.infty (ZMod 7)) := by
  rw [← natCast_zsmul, smul_smul, ← add_zsmul, Nat.cast_add, Nat.cast_mul, mul_comm]

private lemma infty_dual_realization {ι : Type*} [Fintype ι] (pts : ι → ZMod 7)
    (hpts : Function.Injective pts) (a b : ℕ) :
    let P := ratFuncReedSolomonPlace pts
    let G : Divisor (ZMod 7) (RatFunc (ZMod 7)) := (a : ℤ) • WeilDivisor.ofPoint (Place.infty _)
    let F₀ : Divisor (ZMod 7) (RatFunc (ZMod 7)) := (b : ℤ) • WeilDivisor.ofPoint (Place.infty _)
    ∃ (W : Divisor (ZMod 7) (RatFunc (ZMod 7)))
      (hWDGF : ∀ j, (W + goppaEvalDivisor P - G - F₀).coeff (P j) = 0),
      W.IsRiemannRochDivisor 0 ∧
      (∀ j, W.coeff (P j) = -1) ∧
      Submodule.euclideanDual (goppaEvalCode (degree_ratFuncReedSolomonPlace pts) hWDGF) =
        goppaEvalCode (degree_ratFuncReedSolomonPlace pts)
          (coeff_zsmul_ofPoint_infty_ratFuncReedSolomonPlace pts ((a + b : ℕ) : ℤ)) := by
  intro P G F₀
  have h_eq : ((a + b : ℕ) : ℤ) • WeilDivisor.ofPoint (Place.infty (ZMod 7)) = G + F₀ := by
    dsimp only [G, F₀]; rw [← add_zsmul, Nat.cast_add]
  have h_coeff := coeff_zsmul_ofPoint_infty_ratFuncReedSolomonPlace pts ((a + b : ℕ) : ℤ)
  obtain ⟨W, hW_coeff_add, hWrr, hWcoeff, hdual, hdiff⟩ :=
    goppaDual_realization (IsFunctionField.ratFunc (ZMod 7)) isIntegrallyClosedIn_ratFunc
      (ratFuncReedSolomonPlace_injective hpts) (degree_ratFuncReedSolomonPlace pts) h_coeff
  have hsub_eq :
      W + goppaEvalDivisor P - ((a + b : ℕ) : ℤ) • WeilDivisor.ofPoint (Place.infty (ZMod 7)) =
        W + goppaEvalDivisor P - G - F₀ := by rw [h_eq]; abel
  have hWDGF : ∀ j, (W + goppaEvalDivisor P - G - F₀).coeff (P j) = 0 := fun j ↦ by
    rw [← hsub_eq]; exact hW_coeff_add j
  refine ⟨W, hWDGF, by rwa [genus_ratFunc] at hWrr, hWcoeff, ?_⟩
  rw [← errata_goppaEvalCode_congr (degree_ratFuncReedSolomonPlace pts) hsub_eq hW_coeff_add hWDGF,
    ← hdiff, ← hdual, Submodule.euclideanDual_euclideanDual]

private lemma infty_starProduct_eq {ι : Type*} [Fintype ι] (pts : ι → ZMod 7)
    (a b m : ℕ) (ha : 1 ≤ a) (hm : 1 ≤ m)
    {W : Divisor (ZMod 7) (RatFunc (ZMod 7))}
    (hWDGF : ∀ j, (W + goppaEvalDivisor (ratFuncReedSolomonPlace pts) -
      (a : ℤ) • WeilDivisor.ofPoint (Place.infty (ZMod 7)) -
      (b : ℤ) • WeilDivisor.ofPoint (Place.infty (ZMod 7))).coeff
        (ratFuncReedSolomonPlace pts j) = 0)
    (hBdual : Submodule.euclideanDual
        (goppaEvalCode (degree_ratFuncReedSolomonPlace pts) hWDGF) =
      goppaEvalCode (degree_ratFuncReedSolomonPlace pts)
        (coeff_zsmul_ofPoint_infty_ratFuncReedSolomonPlace pts ((a + b : ℕ) : ℤ)))
    (hFmG : ∀ j, ((b : ℤ) • WeilDivisor.ofPoint (Place.infty (ZMod 7)) +
      m • ((a : ℤ) • WeilDivisor.ofPoint (Place.infty (ZMod 7)))).coeff
        (ratFuncReedSolomonPlace pts j) = 0) :
    Submodule.euclideanDual (goppaEvalCode (degree_ratFuncReedSolomonPlace pts) hWDGF) *
        goppaEvalCode (degree_ratFuncReedSolomonPlace pts)
          (coeff_zsmul_ofPoint_infty_ratFuncReedSolomonPlace pts (a : ℤ)) ^ (m - 1) =
      goppaEvalCode (degree_ratFuncReedSolomonPlace pts) hFmG ∧
    goppaEvalCode (degree_ratFuncReedSolomonPlace pts) hFmG =
      ratFuncReedSolomonCode pts (b + m * a) := by
  let P := ratFuncReedSolomonPlace pts
  let hP := degree_ratFuncReedSolomonPlace pts
  let G : Divisor (ZMod 7) (RatFunc (ZMod 7)) := (a : ℤ) • WeilDivisor.ofPoint (Place.infty _)
  let F₀ : Divisor (ZMod 7) (RatFunc (ZMod 7)) := (b : ℤ) • WeilDivisor.ofPoint (Place.infty _)
  have hG := coeff_zsmul_ofPoint_infty_ratFuncReedSolomonPlace pts (a : ℤ)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hF := IsFunctionField.ratFunc (ZMod 7)
  have hex := isIntegrallyClosedIn_ratFunc (k := ZMod 7)
  have hmul : ∀ t : ℕ,
      (hFt : ∀ j, (F₀ + (t + 1) • G).coeff (P j) = 0) →
      Submodule.euclideanDual (goppaEvalCode hP hWDGF) * goppaEvalCode hP hG ^ t =
        goppaEvalCode hP hFt := by
    intro t; induction t with
    | zero =>
      intro hFt; rw [pow_zero, mul_one, hBdual]
      exact errata_goppaEvalCode_congr hP
        (by rw [infty_divisor_add_nsmul a b 1]; congr 1; omega) _ hFt
    | succ t ih =>
      intro hFt
      have hFt₀ := coeff_add_nsmul_infty pts (infty_divisor_add_nsmul a b (t + 1))
      have hGdeg : 2 * (genus (ZMod 7) (RatFunc (ZMod 7)) : ℤ) ≤ G.degree := by
        rw [genus_ratFunc]; simp [G]
      have hBdeg : 2 * (genus (ZMod 7) (RatFunc (ZMod 7)) : ℤ) + 1 ≤
          (F₀ + (t + 1) • G).degree := by
        rw [genus_ratFunc, infty_divisor_add_nsmul, degree_zsmul, degree_ofPoint,
          Place.degree_infty]
        have : 1 ≤ b + (t + 1) * a := Nat.le_trans ha (by nlinarith)
        omega
      have hsum : G + (F₀ + (t + 1) • G) = F₀ + (t + 1 + 1) • G := by
        calc G + (F₀ + (t + 1) • G) = F₀ + (G + (t + 1) • G) := add_left_comm _ _ _
          _ = F₀ + (t + 1 + 1) • G := by rw [← succ_nsmul']
      have hsum_c : ∀ j, (G + (F₀ + (t + 1) • G)).coeff (P j) = 0 := fun j ↦ by
        rw [hsum]; exact hFt j
      rw [pow_succ, ← mul_assoc, ih hFt₀, mul_comm,
        goppaEvalCode_mul_eq_of_perfectField hF hex hP hGdeg hBdeg hG hFt₀ hsum_c]
      exact errata_goppaEvalCode_congr hP hsum hsum_c hFt
  have h2 : goppaEvalCode hP hFmG = ratFuncReedSolomonCode pts (b + (n + 1) * a) := by
    rw [ratFuncReedSolomonCode_def]
    exact errata_goppaEvalCode_congr hP (infty_divisor_add_nsmul a b (n + 1)) hFmG _
  exact ⟨by simpa using hmul n hFmG, h2⟩

private lemma infty_map_locatorStepSpace_eq_powerErrorLocatingKernel {ι : Type*} [Fintype ι]
    (pts : ι → ZMod 7) (hpts : Function.Injective pts) (a b d' m : ℕ)
    (ha : 1 ≤ a) (had' : a ≤ d') (hm : 1 ≤ m)
    {fy : RatFunc (ZMod 7)}
    (hfy : fy ∈ riemannRochSpace ((d' : ℤ) • WeilDivisor.ofPoint (Place.infty (ZMod 7))))
    {y : ι → ZMod 7}
    (hfy_eval : goppaEvalLinearMap (degree_ratFuncReedSolomonPlace pts)
      (coeff_zsmul_ofPoint_infty_ratFuncReedSolomonPlace pts (d' : ℤ)) ⟨fy, hfy⟩ = y)
    {W : Divisor (ZMod 7) (RatFunc (ZMod 7))}
    (hWDGF : ∀ j, (W + goppaEvalDivisor (ratFuncReedSolomonPlace pts) -
      (a : ℤ) • WeilDivisor.ofPoint (Place.infty (ZMod 7)) -
      (b : ℤ) • WeilDivisor.ofPoint (Place.infty (ZMod 7))).coeff
        (ratFuncReedSolomonPlace pts j) = 0)
    (hBdual : Submodule.euclideanDual
        (goppaEvalCode (degree_ratFuncReedSolomonPlace pts) hWDGF) =
      goppaEvalCode (degree_ratFuncReedSolomonPlace pts)
        (coeff_zsmul_ofPoint_infty_ratFuncReedSolomonPlace pts ((a + b : ℕ) : ℤ))) :
    let P := ratFuncReedSolomonPlace pts
    let hP := degree_ratFuncReedSolomonPlace pts
    let G : Divisor (ZMod 7) (RatFunc (ZMod 7)) := (a : ℤ) • WeilDivisor.ofPoint (Place.infty _)
    let F₀ : Divisor (ZMod 7) (RatFunc (ZMod 7)) := (b : ℤ) • WeilDivisor.ofPoint (Place.infty _)
    let G' : Divisor (ZMod 7) (RatFunc (ZMod 7)) := (d' : ℤ) • WeilDivisor.ofPoint (Place.infty _)
    let A := goppaEvalCode hP (coeff_zsmul_ofPoint_infty_ratFuncReedSolomonPlace pts (b : ℤ))
    let B := goppaEvalCode hP hWDGF
    let C := goppaEvalCode hP (coeff_zsmul_ofPoint_infty_ratFuncReedSolomonPlace pts (a : ℤ))
    (Submodule.submoduleOf (locatorStepSpace P G G' fy m F₀) (riemannRochSpace F₀)).map
        (goppaEvalLinearMap hP (coeff_zsmul_ofPoint_infty_ratFuncReedSolomonPlace pts (b : ℤ))) =
      A.powerErrorLocatingKernel B C m y := by
  intro P hP G F₀ G' A B C
  have hPinj := ratFuncReedSolomonPlace_injective hpts
  have hF₀ := coeff_zsmul_ofPoint_infty_ratFuncReedSolomonPlace pts (b : ℤ)
  have hG := coeff_zsmul_ofPoint_infty_ratFuncReedSolomonPlace pts (a : ℤ)
  have hG' := coeff_zsmul_ofPoint_infty_ratFuncReedSolomonPlace pts (d' : ℤ)
  have hGG' : G ≤ G' :=
    zsmul_le_zsmul_left (WeilDivisor.ofPoint_nonneg _) (by exact_mod_cast had')
  have hFmG := coeff_add_nsmul_infty pts (infty_divisor_add_nsmul a b m)
  obtain ⟨hstar, _⟩ := infty_starProduct_eq pts a b m ha hm hWDGF hBdual hFmG
  have hstar' : B.euclideanDual * C ^ (m - 1) =
      goppaEvalCode hP (coeff_add_nsmul_eq_zero hF₀ hG m) :=
    hstar.trans (errata_goppaEvalCode_congr hP rfl hFmG (coeff_add_nsmul_eq_zero hF₀ hG m))
  exact locatorStepSpace_map_eq_powerErrorLocatingKernel_of_starProduct_eq hPinj hP hF₀ hG hG'
    hGG' hfy_eval hstar'

end RatFuncHelpers

/-! ### Part 2: Seven-Point Setup (`Fin 7 → ZMod 7`) for Errata 2a, 3, 4, and Remark 3.10 -/

section ConcreteSetup7

local instance instFactPrimeSeven7 : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

attribute [local instance 2000] RatFunc.instAlgebraOfPolynomial

/-- All seven rational coordinates `0, 1, 2, 3, 4, 5, 6` in `ZMod 7`. -/
def errata7Points (j : Fin 7) : ZMod 7 := (j.1 : ZMod 7)

/-- Definitional equality for `errata7Points`. -/
theorem errata7Points_apply (j : Fin 7) : errata7Points j = (j.1 : ZMod 7) := (rfl)

theorem errata7Points_injective : Function.Injective errata7Points := by
  intro i j hij
  rw [errata7Points_apply, errata7Points_apply] at hij
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)

/-- Seven distinct finite rational places `P_j = P_{X - j}` on `RatFunc (ZMod 7)`. -/
noncomputable def errata7Place (j : Fin 7) : Place (ZMod 7) (RatFunc (ZMod 7)) :=
  ratFuncReedSolomonPlace errata7Points j

/-- Definitional equality for `errata7Place`. -/
theorem errata7Place_def (j : Fin 7) :
    errata7Place j = ratFuncReedSolomonPlace errata7Points j := (rfl)

theorem errata7Place_injective : Function.Injective errata7Place := by
  intro i j hij
  rw [errata7Place_def, errata7Place_def] at hij
  exact ratFuncReedSolomonPlace_injective errata7Points_injective hij

@[simp] theorem degree_errata7Place (j : Fin 7) : (errata7Place j).degree = 1 := by
  rw [errata7Place_def]
  exact degree_ratFuncReedSolomonPlace errata7Points j

/-- Code divisor `G = 1 • P_∞` on `RatFunc (ZMod 7)`. -/
noncomputable def errata7DivisorG : Divisor (ZMod 7) (RatFunc (ZMod 7)) :=
  (1 : ℤ) • WeilDivisor.ofPoint (Place.infty (ZMod 7))

/-- Definitional equality for `errata7DivisorG`. -/
theorem errata7DivisorG_def :
    errata7DivisorG = (1 : ℤ) • WeilDivisor.ofPoint (Place.infty (ZMod 7)) := (rfl)

/-- Locator divisor `F₂ = 2 • P_∞` on `RatFunc (ZMod 7)`. -/
noncomputable def errata7DivisorF₂ : Divisor (ZMod 7) (RatFunc (ZMod 7)) :=
  (2 : ℤ) • WeilDivisor.ofPoint (Place.infty (ZMod 7))

/-- Definitional equality for `errata7DivisorF₂`. -/
theorem errata7DivisorF₂_def :
    errata7DivisorF₂ = (2 : ℤ) • WeilDivisor.ofPoint (Place.infty (ZMod 7)) := (rfl)

/-- Locator divisor `F₃ = 3 • P_∞` on `RatFunc (ZMod 7)`. -/
noncomputable def errata7DivisorF₃ : Divisor (ZMod 7) (RatFunc (ZMod 7)) :=
  (3 : ℤ) • WeilDivisor.ofPoint (Place.infty (ZMod 7))

/-- Definitional equality for `errata7DivisorF₃`. -/
theorem errata7DivisorF₃_def :
    errata7DivisorF₃ = (3 : ℤ) • WeilDivisor.ofPoint (Place.infty (ZMod 7)) := (rfl)

/-- Ambient divisor `G' = 6 • P_∞` on `RatFunc (ZMod 7)`. -/
noncomputable def errata7DivisorG' : Divisor (ZMod 7) (RatFunc (ZMod 7)) :=
  (6 : ℤ) • WeilDivisor.ofPoint (Place.infty (ZMod 7))

/-- Definitional equality for `errata7DivisorG'`. -/
theorem errata7DivisorG'_def :
    errata7DivisorG' = (6 : ℤ) • WeilDivisor.ofPoint (Place.infty (ZMod 7)) := (rfl)

@[simp] theorem coeff_errata7DivisorG (j : Fin 7) : errata7DivisorG.coeff (errata7Place j) = 0 := by
  rw [errata7DivisorG_def, errata7Place_def]
  exact coeff_zsmul_ofPoint_infty_ratFuncReedSolomonPlace errata7Points 1 j

@[simp] theorem coeff_errata7DivisorF₂ (j : Fin 7) :
    errata7DivisorF₂.coeff (errata7Place j) = 0 := by
  rw [errata7DivisorF₂_def, errata7Place_def]
  exact coeff_zsmul_ofPoint_infty_ratFuncReedSolomonPlace errata7Points 2 j

@[simp] theorem coeff_errata7DivisorF₃ (j : Fin 7) :
    errata7DivisorF₃.coeff (errata7Place j) = 0 := by
  rw [errata7DivisorF₃_def, errata7Place_def]
  exact coeff_zsmul_ofPoint_infty_ratFuncReedSolomonPlace errata7Points 3 j

@[simp] theorem coeff_errata7DivisorG' (j : Fin 7) :
    errata7DivisorG'.coeff (errata7Place j) = 0 := by
  rw [errata7DivisorG'_def, errata7Place_def]
  exact coeff_zsmul_ofPoint_infty_ratFuncReedSolomonPlace errata7Points 6 j

@[simp] theorem degree_errata7DivisorG : errata7DivisorG.degree = 1 := by
  rw [errata7DivisorG_def, degree_zsmul, degree_ofPoint, Place.degree_infty]; norm_num

@[simp] theorem degree_errata7DivisorF₂ : errata7DivisorF₂.degree = 2 := by
  rw [errata7DivisorF₂_def, degree_zsmul, degree_ofPoint, Place.degree_infty]; norm_num

@[simp] theorem degree_errata7DivisorF₃ : errata7DivisorF₃.degree = 3 := by
  rw [errata7DivisorF₃_def, degree_zsmul, degree_ofPoint, Place.degree_infty]; norm_num

@[simp] theorem degree_errata7DivisorG' : errata7DivisorG'.degree = 6 := by
  rw [errata7DivisorG'_def, degree_zsmul, degree_ofPoint, Place.degree_infty]; norm_num

private lemma errata7Place_eq_rs : errata7Place = ratFuncReedSolomonPlace errata7Points :=
  funext errata7Place_def

private lemma errata7Place_eq_adic (j : Fin 7) :
    errata7Place j = Place.adicOfIrreducible (irreducible_X_sub_C (errata7Points j)) := by
  rw [errata7Place_def, ratFuncReedSolomonPlace_def]

private lemma errata7DivisorG_le_G' : errata7DivisorG ≤ errata7DivisorG' := by
  rw [errata7DivisorG_def, errata7DivisorG'_def]
  exact zsmul_le_zsmul_left (WeilDivisor.ofPoint_nonneg _) (by norm_num)

private lemma errata7DivisorF₂_add_G (m : ℕ) :
    errata7DivisorF₂ + m • errata7DivisorG =
      ((2 + m : ℕ) : ℤ) • WeilDivisor.ofPoint (Place.infty (ZMod 7)) := by
  rw [errata7DivisorF₂_def, errata7DivisorG_def, infty_zsmul_add_nsmul]
  congr 1; omega

private lemma errata7DivisorF₂_add_G' (m : ℕ) :
    errata7DivisorF₂ + m • errata7DivisorG' =
      ((2 + m * 6 : ℕ) : ℤ) • WeilDivisor.ofPoint (Place.infty (ZMod 7)) := by
  rw [errata7DivisorF₂_def, errata7DivisorG'_def, infty_zsmul_add_nsmul]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]

private lemma errata7DivisorF₃_add_two_G :
    errata7DivisorF₃ + 2 • errata7DivisorG =
      ((5 : ℕ) : ℤ) • WeilDivisor.ofPoint (Place.infty (ZMod 7)) := by
  rw [errata7DivisorF₃_def, errata7DivisorG_def, infty_zsmul_add_nsmul]
  norm_num

private lemma errata7DivisorF₃_add_two_G' :
    errata7DivisorF₃ + 2 • errata7DivisorG' =
      ((15 : ℕ) : ℤ) • WeilDivisor.ofPoint (Place.infty (ZMod 7)) := by
  rw [errata7DivisorF₃_def, errata7DivisorG'_def, infty_zsmul_add_nsmul]
  norm_num

/-- Explicit 7-point codeword `c = 1`. -/
def errata7WordC : Fin 7 → ZMod 7 := fun _ ↦ 1

/-- Explicit 7-point error vector `e = (5, 5, 0, 0, 0, 0, 0)` of Hamming weight `2`. -/
def errata7WordE : Fin 7 → ZMod 7 := ![5, 5, 0, 0, 0, 0, 0]

/-- Explicit 7-point received word `y = c + e = (6, 6, 1, 1, 1, 1, 1)` (`y^2 = 1`). -/
def errata7WordY : Fin 7 → ZMod 7 := errata7WordC + errata7WordE

private lemma errata7WordC_apply (j : Fin 7) : errata7WordC j = 1 := rfl
private lemma errata7WordE_def : errata7WordE = ![5, 5, 0, 0, 0, 0, 0] := rfl
private lemma errata7WordY_def : errata7WordY = errata7WordC + errata7WordE := rfl

private noncomputable def errata7PolyFe : (ZMod 7)[X] :=
  (C 4 * X + C 5) * (X - C 2) * (X - C 3) * (X - C 4) * (X - C 5) * (X - C 6)

private noncomputable def errata7PolyFy : (ZMod 7)[X] := 1 + errata7PolyFe

/-- Interpolating error rational function `fe ∈ L(6 • P_∞)`. -/
noncomputable def errata7Fe : RatFunc (ZMod 7) :=
  algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) errata7PolyFe

/-- Interpolating received-word rational function `fy = 1 + fe ∈ L(6 • P_∞)`. -/
noncomputable def errata7Fy : RatFunc (ZMod 7) :=
  algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) errata7PolyFy

private lemma errata7Fe_def :
    errata7Fe = algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) errata7PolyFe := rfl

private lemma errata7Fy_def :
    errata7Fy = algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) errata7PolyFy := rfl

private lemma errata7PolyFe_natDeg : errata7PolyFe.natDegree ≤ 6 := by
  dsimp only [errata7PolyFe]; compute_degree!

private lemma errata7PolyFy_natDeg : errata7PolyFy.natDegree ≤ 6 :=
  (natDegree_add_le _ _).trans (max_le (by simp) errata7PolyFe_natDeg)

private lemma errata7Fe_mem : errata7Fe ∈ riemannRochSpace errata7DivisorG' :=
  errata7Fe_def ▸ algPoly_mem_rr (n := 6) (by rw [errata7DivisorG'_def]; rfl)
    errata7PolyFe errata7PolyFe_natDeg

/-- The interpolating received function `errata7Fy` belongs to `L(errata7DivisorG')`. -/
theorem errata7Fy_mem : errata7Fy ∈ riemannRochSpace errata7DivisorG' :=
  errata7Fy_def ▸ algPoly_mem_rr (n := 6) (by rw [errata7DivisorG'_def]; rfl)
    errata7PolyFy errata7PolyFy_natDeg

private lemma errata7PolyFe_eval (j : Fin 7) :
    errata7PolyFe.eval (errata7Points j) = errata7WordE j := by
  rw [errata7Points_apply, errata7WordE_def]
  fin_cases j <;>
    (simp only [errata7PolyFe, eval_mul, eval_add, eval_sub, eval_C, eval_X]; decide)

private lemma errata7PolyFy_eval (j : Fin 7) :
    errata7PolyFy.eval (errata7Points j) = errata7WordY j := by
  simp only [errata7PolyFy, eval_add, eval_one, errata7PolyFe_eval, errata7WordY_def,
    errata7WordC_apply, Pi.add_apply]

private lemma goppaEval_errata7Fe :
    goppaEvalLinearMap degree_errata7Place coeff_errata7DivisorG' ⟨errata7Fe, errata7Fe_mem⟩ =
      errata7WordE := by
  ext j
  exact (goppaEval_eq_eval errata7Points degree_errata7Place errata7Place_eq_adic
    coeff_errata7DivisorG' errata7Fe_mem errata7PolyFe errata7Fe_def j).trans
      (errata7PolyFe_eval j)

private lemma goppaEval_errata7Fy :
    goppaEvalLinearMap degree_errata7Place coeff_errata7DivisorG' ⟨errata7Fy, errata7Fy_mem⟩ =
      errata7WordY := by
  ext j
  exact (goppaEval_eq_eval errata7Points degree_errata7Place errata7Place_eq_adic
    coeff_errata7DivisorG' errata7Fy_mem errata7PolyFy errata7Fy_def j).trans
      (errata7PolyFy_eval j)

private lemma one_mem_F₂ : (1 : RatFunc (ZMod 7)) ∈ riemannRochSpace errata7DivisorF₂ := by
  simpa [map_one] using algPoly_mem_rr (n := 2) (by rw [errata7DivisorF₂_def]; rfl) 1 (by simp)

private lemma one_mem_G7 : (1 : RatFunc (ZMod 7)) ∈ riemannRochSpace errata7DivisorG := by
  simpa [map_one] using algPoly_mem_rr (n := 1) (by rw [errata7DivisorG_def]; rfl) 1 (by simp)

private lemma goppaEval_one_F₂ :
    goppaEvalLinearMap degree_errata7Place coeff_errata7DivisorF₂ ⟨1, one_mem_F₂⟩ =
      errata7WordC := by
  ext j
  rw [goppaEval_eq_eval errata7Points degree_errata7Place errata7Place_eq_adic
    coeff_errata7DivisorF₂ one_mem_F₂ 1 (map_one _).symm j, eval_one, errata7WordC_apply]

private lemma goppaEval_one_G7 :
    goppaEvalLinearMap degree_errata7Place coeff_errata7DivisorG ⟨1, one_mem_G7⟩ =
      errata7WordC := by
  ext j
  rw [goppaEval_eq_eval errata7Points degree_errata7Place errata7Place_eq_adic
    coeff_errata7DivisorG one_mem_G7 1 (map_one _).symm j, eval_one, errata7WordC_apply]

private lemma errata7WordC_mem :
    errata7WordC ∈ goppaEvalCode degree_errata7Place coeff_errata7DivisorG :=
  mem_goppaEvalCode_iff.mpr ⟨⟨1, one_mem_G7⟩, goppaEval_one_G7⟩

private lemma isReceivedWord_errata7 :
    IsReceivedWord (goppaEvalCode degree_errata7Place coeff_errata7DivisorG)
      errata7WordY errata7WordC errata7WordE 2 :=
  isReceivedWord_iff.mpr ⟨errata7WordC_mem, by rw [errata7WordE_def]; decide, errata7WordY_def⟩

/-- All-ones vector `(1, 1, 1, 1, 1, 1, 1) ∈ (RS_5)^⊥ ⊆ (RS_4)^⊥` over `ZMod 7`. -/
def errata7ParityVec : Fin 7 → ZMod 7 := fun _ ↦ 1

private lemma errata7ParityVec_def : errata7ParityVec = fun _ ↦ 1 := rfl

private lemma errata7ParityVec_mem_dual5 :
    errata7ParityVec ∈ (ratFuncReedSolomonCode errata7Points 5).euclideanDual :=
  mem_dual_ratFuncRS_of_monomials errata7Points fun k ↦ by
    fin_cases k <;> (simp only [errata7Points_apply, errata7ParityVec_def]; decide)

private lemma errata7ParityVec_mem_dual4 :
    errata7ParityVec ∈ (ratFuncReedSolomonCode errata7Points 4).euclideanDual :=
  mem_dual_ratFuncRS_of_monomials errata7Points fun k ↦ by
    fin_cases k <;> (simp only [errata7Points_apply, errata7ParityVec_def]; decide)

private lemma errata7_one_mul_fy_sq_mem_sup {m : ℕ} (hm : 2 ≤ m) :
    (1 : RatFunc (ZMod 7)) * errata7Fy ^ 2 ∈
      riemannRochSpace (errata7DivisorF₂ + m • errata7DivisorG) ⊔
        riemannRochSpace (errata7DivisorF₂ + m • errata7DivisorG' -
          goppaEvalDivisor errata7Place) := by
  have hm_c : ∀ j, (errata7DivisorF₂ + m • errata7DivisorG').coeff (errata7Place j) = 0 :=
    fun j ↦ by
      rw [WeilDivisor.coeff_add, coeff_errata7DivisorF₂, WeilDivisor.coeff_nsmul,
        coeff_errata7DivisorG', mul_zero, add_zero]
  have h1_G : (1 : RatFunc (ZMod 7)) ∈
      riemannRochSpace (errata7DivisorF₂ + m • errata7DivisorG) := by
    simpa [map_one] using algPoly_mem_rr (errata7DivisorF₂_add_G m) 1 (by simp)
  have hdiff_deg : (errata7PolyFy ^ 2 - 1).natDegree ≤ 2 + m * 6 := by
    have hfy2 : (errata7PolyFy ^ 2).natDegree ≤ 12 :=
      natDegree_pow_le.trans (by have := errata7PolyFy_natDeg; omega)
    exact ((natDegree_sub_le _ _).trans (max_le hfy2 (by simp))).trans (by omega)
  have hdiff_mem : errata7Fy ^ 2 - 1 ∈
      riemannRochSpace (errata7DivisorF₂ + m • errata7DivisorG') := by
    rw [errata7Fy_def, ← map_one (algebraMap (ZMod 7)[X] (RatFunc (ZMod 7))), ← map_pow, ← map_sub]
    exact algPoly_mem_rr (errata7DivisorF₂_add_G' m) (errata7PolyFy ^ 2 - 1) hdiff_deg
  have hdiff_eval :
      goppaEvalLinearMap degree_errata7Place hm_c ⟨errata7Fy ^ 2 - 1, hdiff_mem⟩ = 0 := by
    ext j
    have heq := goppaEval_eq_eval errata7Points degree_errata7Place errata7Place_eq_adic hm_c
      hdiff_mem (errata7PolyFy ^ 2 - 1)
      (by simp [errata7Fy_def]) j
    rw [heq, Pi.zero_apply, eval_sub, eval_pow, eval_one, errata7PolyFy_eval,
      errata7WordY_def, errata7WordE_def, Pi.add_apply, errata7WordC_apply]
    fin_cases j <;> decide
  have hdiff_ker :=
    (goppaEvalLinearMap_eq_zero_iff errata7Place_injective degree_errata7Place hm_c _).mp
      hdiff_eval
  rw [show (1 : RatFunc (ZMod 7)) * errata7Fy ^ 2 = 1 + (errata7Fy ^ 2 - 1) by ring]
  exact Submodule.add_mem_sup h1_G hdiff_ker

private lemma errata7_dim_W_G'_eq_zero {W : Divisor (ZMod 7) (RatFunc (ZMod 7))}
    (hW : W.IsRiemannRochDivisor 0) :
    (W + goppaEvalDivisor errata7Place - errata7DivisorG').dim = 0 := by
  apply Divisor.dim_eq_zero_of_degree_neg (IsFunctionField.ratFunc (ZMod 7))
  have hdegW : W.degree = -2 := by
    simpa using hW.degree_eq (IsFunctionField.ratFunc (ZMod 7)) isIntegrallyClosedIn_ratFunc
  rw [map_sub, map_add, hdegW, degree_goppaEvalDivisor degree_errata7Place, Fintype.card_fin,
    degree_errata7DivisorG']
  omega

private lemma errata7_power_duality (m : ℕ) (hm : 1 ≤ m)
    (hFmG : ∀ j, (errata7DivisorF₂ + m • errata7DivisorG).coeff (errata7Place j) = 0) :
    ∃ (W : Divisor (ZMod 7) (RatFunc (ZMod 7)))
      (hWDGF : ∀ j, (W + goppaEvalDivisor errata7Place - errata7DivisorG -
        errata7DivisorF₂).coeff (errata7Place j) = 0),
      let A := goppaEvalCode degree_errata7Place coeff_errata7DivisorF₂
      let B := goppaEvalCode degree_errata7Place hWDGF
      let C := goppaEvalCode degree_errata7Place coeff_errata7DivisorG
      W.IsRiemannRochDivisor 0 ∧
      (Submodule.submoduleOf
          (locatorStepSpace errata7Place errata7DivisorG errata7DivisorG' errata7Fy m
            errata7DivisorF₂) (riemannRochSpace errata7DivisorF₂)).map
          (goppaEvalLinearMap degree_errata7Place coeff_errata7DivisorF₂) =
        A.powerErrorLocatingKernel B C m errata7WordY ∧
      B.euclideanDual * C ^ (m - 1) = ratFuncReedSolomonCode errata7Points (2 + m * 1) := by
  obtain ⟨W, hWDGF_rs, hWrr, _, hBdual⟩ :=
    infty_dual_realization errata7Points errata7Points_injective 1 2
  have hP_eq : errata7Place = ratFuncReedSolomonPlace errata7Points := errata7Place_eq_rs
  have hG_eq : errata7DivisorG = ((1 : ℕ) : ℤ) • WeilDivisor.ofPoint (Place.infty (ZMod 7)) := by
    rw [errata7DivisorG_def, Nat.cast_one]
  have hF_eq :
      errata7DivisorF₂ = ((2 : ℕ) : ℤ) • WeilDivisor.ofPoint (Place.infty (ZMod 7)) := by
    rw [errata7DivisorF₂_def]; norm_num
  have hG'_eq :
      errata7DivisorG' = ((6 : ℕ) : ℤ) • WeilDivisor.ofPoint (Place.infty (ZMod 7)) := by
    rw [errata7DivisorG'_def]; norm_num
  have hWDGF : ∀ j, (W + goppaEvalDivisor errata7Place - errata7DivisorG -
      errata7DivisorF₂).coeff (errata7Place j) = 0 := by
    simpa only [hP_eq, hG_eq, hF_eq] using hWDGF_rs
  have hfy_rs : errata7Fy ∈
      riemannRochSpace (((6 : ℕ) : ℤ) • WeilDivisor.ofPoint (Place.infty (ZMod 7))) := by
    simpa only [hG'_eq] using errata7Fy_mem
  have hfy_eval_rs :
      goppaEvalLinearMap (degree_ratFuncReedSolomonPlace errata7Points)
        (coeff_zsmul_ofPoint_infty_ratFuncReedSolomonPlace errata7Points ((6 : ℕ) : ℤ))
        ⟨errata7Fy, hfy_rs⟩ = errata7WordY := by
    ext j
    exact (goppaEval_eq_eval errata7Points (degree_ratFuncReedSolomonPlace errata7Points)
      (fun _ ↦ ratFuncReedSolomonPlace_def _ _)
      (coeff_zsmul_ofPoint_infty_ratFuncReedSolomonPlace errata7Points ((6 : ℕ) : ℤ))
      hfy_rs errata7PolyFy errata7Fy_def j).trans (errata7PolyFy_eval j)
  have hFmG_rs : ∀ j, (((2 : ℕ) : ℤ) • WeilDivisor.ofPoint (Place.infty (ZMod 7)) +
      m • (((1 : ℕ) : ℤ) • WeilDivisor.ofPoint (Place.infty (ZMod 7)))).coeff
        (ratFuncReedSolomonPlace errata7Points j) = 0 := by
    simpa only [hP_eq, hG_eq, hF_eq] using hFmG
  have hmap_rs := infty_map_locatorStepSpace_eq_powerErrorLocatingKernel errata7Points
    errata7Points_injective 1 2 6 m (by decide) (by decide) hm hfy_rs hfy_eval_rs
    hWDGF_rs hBdual
  obtain ⟨hstar_rs, hRS_rs⟩ := infty_starProduct_eq errata7Points 1 2 m (by decide) hm
    hWDGF_rs hBdual hFmG_rs
  have hbridge : ∀ (P' : Fin 7 → Place (ZMod 7) (RatFunc (ZMod 7)))
      (hP' : ∀ j, (P' j).degree = 1)
      (Gd Fd G'd : Divisor (ZMod 7) (RatFunc (ZMod 7)))
      (hFc : ∀ j, Fd.coeff (P' j) = 0)
      (hGc : ∀ j, Gd.coeff (P' j) = 0)
      (hWDGF' : ∀ j, (W + goppaEvalDivisor P' - Gd - Fd).coeff (P' j) = 0),
      P' = ratFuncReedSolomonPlace errata7Points →
      Gd = ((1 : ℕ) : ℤ) • WeilDivisor.ofPoint (Place.infty (ZMod 7)) →
      Fd = ((2 : ℕ) : ℤ) • WeilDivisor.ofPoint (Place.infty (ZMod 7)) →
      G'd = ((6 : ℕ) : ℤ) • WeilDivisor.ofPoint (Place.infty (ZMod 7)) →
      (Submodule.submoduleOf
          (locatorStepSpace P' Gd G'd errata7Fy m Fd) (riemannRochSpace Fd)).map
          (goppaEvalLinearMap hP' hFc) =
        (goppaEvalCode hP' hFc).powerErrorLocatingKernel
          (goppaEvalCode hP' hWDGF') (goppaEvalCode hP' hGc) m errata7WordY ∧
      (goppaEvalCode hP' hWDGF').euclideanDual * (goppaEvalCode hP' hGc) ^ (m - 1) =
        ratFuncReedSolomonCode errata7Points (2 + m * 1) := by
    rintro _ _ _ _ _ _ _ _ rfl rfl rfl rfl
    exact ⟨hmap_rs, hstar_rs.trans hRS_rs⟩
  obtain ⟨hmap, hprod⟩ := hbridge errata7Place degree_errata7Place errata7DivisorG
    errata7DivisorF₂ errata7DivisorG' coeff_errata7DivisorF₂ coeff_errata7DivisorG hWDGF
    hP_eq hG_eq hF_eq hG'_eq
  exact ⟨W, hWDGF, hWrr, hmap, hprod⟩

/-- **Erratum 2a (`\label{def:Si}`, effective code on `Fin 7 → ZMod 7`, `ms.tex:844–846`)**:
`ms.tex` prints `δ_{y^2}(f)` instead of `δ_{y^i}(f)`. At `i = 3` (`G = 1 • P_∞`,
`F₂ = 2 • P_∞`, `G' = 6 • P_∞`, `t = 2`), all standing hypotheses hold and
`ev_P(S_3(F₂)) = K_y^{(3)}`, whereas `1 ∈ S_3^{printed}(F₂)`, `1 ∉ S_3(F₂)`,
`S_3^{printed}(F₂) ≠ S_3(F₂)`, and `ev_P(S_3^{printed}(F₂)) ≠ K_y^{(3)}`. -/
theorem erratum2_effective_counterexample :
    ∃ (W : Divisor (ZMod 7) (RatFunc (ZMod 7)))
      (hWDGF : ∀ j, (W + goppaEvalDivisor errata7Place - errata7DivisorG -
        errata7DivisorF₂).coeff (errata7Place j) = 0),
      let A := goppaEvalCode degree_errata7Place coeff_errata7DivisorF₂
      let B := goppaEvalCode degree_errata7Place hWDGF
      let C := goppaEvalCode degree_errata7Place coeff_errata7DivisorG
      W.IsRiemannRochDivisor (genus (ZMod 7) (RatFunc (ZMod 7))) ∧
      errata7DivisorG ≤ errata7DivisorG' ∧
      (W + goppaEvalDivisor errata7Place - errata7DivisorG').dim = 0 ∧
      IsReceivedWord C errata7WordY errata7WordC errata7WordE 2 ∧
      goppaEvalLinearMap degree_errata7Place coeff_errata7DivisorG'
        ⟨errata7Fy, errata7Fy_mem⟩ = errata7WordY ∧
      (2 : ℤ) + 2 * (genus (ZMod 7) (RatFunc (ZMod 7)) : ℤ) ≤ errata7DivisorF₂.degree ∧
      errata7DivisorF₂.degree < Fintype.card (Fin 7) ∧
      (genus (ZMod 7) (RatFunc (ZMod 7)) : ℤ) - 1 ≤ errata7DivisorG.degree ∧
      errata7DivisorG.degree ≤ Fintype.card (Fin 7) ∧
      0 ≤ errata7DivisorG.degree ∧
      (errata7DivisorF₂ + 3 • errata7DivisorG).degree < Fintype.card (Fin 7) ∧
      (1 : RatFunc (ZMod 7)) ∈
        printedLocatorStepSpace errata7Place errata7DivisorG errata7DivisorG' errata7Fy 3
          errata7DivisorF₂ ∧
      (1 : RatFunc (ZMod 7)) ∉
        locatorStepSpace errata7Place errata7DivisorG errata7DivisorG' errata7Fy 3
          errata7DivisorF₂ ∧
      printedLocatorStepSpace errata7Place errata7DivisorG errata7DivisorG' errata7Fy 3
          errata7DivisorF₂ ≠
        locatorStepSpace errata7Place errata7DivisorG errata7DivisorG' errata7Fy 3
          errata7DivisorF₂ ∧
      (Submodule.submoduleOf
          (locatorStepSpace errata7Place errata7DivisorG errata7DivisorG' errata7Fy 3
            errata7DivisorF₂) (riemannRochSpace errata7DivisorF₂)).map
          (goppaEvalLinearMap degree_errata7Place coeff_errata7DivisorF₂) =
        A.powerErrorLocatingKernel B C 3 errata7WordY ∧
      (Submodule.submoduleOf
          (printedLocatorStepSpace errata7Place errata7DivisorG errata7DivisorG' errata7Fy 3
            errata7DivisorF₂) (riemannRochSpace errata7DivisorF₂)).map
          (goppaEvalLinearMap degree_errata7Place coeff_errata7DivisorF₂) ≠
        A.powerErrorLocatingKernel B C 3 errata7WordY := by
  have hFmG : ∀ j, (errata7DivisorF₂ + 3 • errata7DivisorG).coeff (errata7Place j) = 0 :=
    fun j ↦ by
      rw [WeilDivisor.coeff_add, coeff_errata7DivisorF₂, WeilDivisor.coeff_nsmul,
        coeff_errata7DivisorG, mul_zero, add_zero]
  obtain ⟨W, hWDGF, hWrr, hmap, hprod⟩ := errata7_power_duality 3 (by decide) hFmG
  refine ⟨W, hWDGF, ?_⟩
  intro A B C
  have hc_not_ker : errata7WordC ∉ A.powerErrorLocatingKernel B C 3 errata7WordY := by
    intro hmem
    have hmul := (Submodule.mem_powerErrorLocatingKernel_iff_mul_pow_mem.mp hmem).2
    rw [hprod] at hmul
    have hdot := Submodule.mem_euclideanDual.mp errata7ParityVec_mem_dual5 _ hmul
    have hne : (errata7WordC * errata7WordY ^ 3) ⬝ᵥ errata7ParityVec ≠ 0 := by
      rw [errata7ParityVec_def, errata7WordY_def, errata7WordE_def,
        show errata7WordC = fun _ ↦ 1 from funext errata7WordC_apply]
      decide
    exact hne hdot
  have h1_printed : (1 : RatFunc (ZMod 7)) ∈
      printedLocatorStepSpace errata7Place errata7DivisorG errata7DivisorG' errata7Fy 3
        errata7DivisorF₂ :=
    mem_printedLocatorStepSpace_iff.mpr
      ⟨one_mem_F₂, errata7_one_mul_fy_sq_mem_sup (by decide)⟩
  have h1_not_true : (1 : RatFunc (ZMod 7)) ∉
      locatorStepSpace errata7Place errata7DivisorG errata7DivisorG' errata7Fy 3
        errata7DivisorF₂ := by
    intro hmem
    have hmap_mem : errata7WordC ∈
        (Submodule.submoduleOf
            (locatorStepSpace errata7Place errata7DivisorG errata7DivisorG' errata7Fy 3
              errata7DivisorF₂) (riemannRochSpace errata7DivisorF₂)).map
            (goppaEvalLinearMap degree_errata7Place coeff_errata7DivisorF₂) :=
      ⟨⟨1, one_mem_F₂⟩, hmem, goppaEval_one_F₂⟩
    rw [hmap] at hmap_mem
    exact hc_not_ker hmap_mem
  have hdeg3 : (errata7DivisorF₂ + 3 • errata7DivisorG).degree < Fintype.card (Fin 7) := by
    rw [errata7DivisorF₂_add_G 3, degree_zsmul, degree_ofPoint, Place.degree_infty,
      Fintype.card_fin]
    norm_num
  refine ⟨by simpa [genus_ratFunc] using hWrr, errata7DivisorG_le_G', errata7_dim_W_G'_eq_zero hWrr,
    isReceivedWord_errata7, goppaEval_errata7Fy,
    by rw [genus_ratFunc, degree_errata7DivisorF₂]; norm_num,
    by rw [degree_errata7DivisorF₂, Fintype.card_fin]; norm_num,
    by rw [genus_ratFunc, degree_errata7DivisorG]; norm_num,
    by rw [degree_errata7DivisorG, Fintype.card_fin]; norm_num,
    by rw [degree_errata7DivisorG]; norm_num, hdeg3, h1_printed, h1_not_true, ?_, hmap, ?_⟩
  · intro heq; exact h1_not_true (heq ▸ h1_printed)
  · intro heq
    have hmap_mem : errata7WordC ∈
        (Submodule.submoduleOf
            (printedLocatorStepSpace errata7Place errata7DivisorG errata7DivisorG' errata7Fy 3
              errata7DivisorF₂) (riemannRochSpace errata7DivisorF₂)).map
            (goppaEvalLinearMap degree_errata7Place coeff_errata7DivisorF₂) :=
      ⟨⟨1, one_mem_F₂⟩, h1_printed, goppaEval_one_F₂⟩
    rw [heq] at hmap_mem
    exact hc_not_ker hmap_mem

/-- **Erratum 3 (`\label{def:Kyi}`, `ms.tex:849–851`)**: `ms.tex` prints `⟨a * y, b⟩ = 0`
instead of `⟨a * y^i, b⟩ = 0`. On `RatFunc (ZMod 7)` (`n = 7`, `G = 1 • P_∞`, `F₂ = 2 • P_∞`,
`G' = 6 • P_∞`, `i = 2`, `t = 2`), `ev_P(S_2(F₂)) = K_y^{(2)}` holds for `powerErrorLocatingKernel`,
whereas `errata7WordC ∈ K_y^{(2)}` and `errata7WordC ∉ printedPowerErrorLocatingKernel`, so
`ev_P(S_2(F₂)) ≠ K_y^{(2), printed}`. -/
theorem erratum3_powerKernel_counterexample :
    ∃ (W : Divisor (ZMod 7) (RatFunc (ZMod 7)))
      (hWDGF : ∀ j, (W + goppaEvalDivisor errata7Place - errata7DivisorG -
        errata7DivisorF₂).coeff (errata7Place j) = 0),
      let A := goppaEvalCode degree_errata7Place coeff_errata7DivisorF₂
      let B := goppaEvalCode degree_errata7Place hWDGF
      let C := goppaEvalCode degree_errata7Place coeff_errata7DivisorG
      W.IsRiemannRochDivisor (genus (ZMod 7) (RatFunc (ZMod 7))) ∧
      errata7DivisorG ≤ errata7DivisorG' ∧
      (W + goppaEvalDivisor errata7Place - errata7DivisorG').dim = 0 ∧
      IsReceivedWord C errata7WordY errata7WordC errata7WordE 2 ∧
      goppaEvalLinearMap degree_errata7Place coeff_errata7DivisorG'
        ⟨errata7Fy, errata7Fy_mem⟩ = errata7WordY ∧
      (2 : ℤ) + 2 * (genus (ZMod 7) (RatFunc (ZMod 7)) : ℤ) ≤ errata7DivisorF₂.degree ∧
      errata7DivisorF₂.degree < Fintype.card (Fin 7) ∧
      (genus (ZMod 7) (RatFunc (ZMod 7)) : ℤ) - 1 ≤ errata7DivisorG.degree ∧
      errata7DivisorG.degree ≤ Fintype.card (Fin 7) ∧
      0 ≤ errata7DivisorG.degree ∧
      (errata7DivisorF₂ + 2 • errata7DivisorG).degree < Fintype.card (Fin 7) ∧
      (Submodule.submoduleOf
          (locatorStepSpace errata7Place errata7DivisorG errata7DivisorG' errata7Fy 2
            errata7DivisorF₂) (riemannRochSpace errata7DivisorF₂)).map
          (goppaEvalLinearMap degree_errata7Place coeff_errata7DivisorF₂) =
        A.powerErrorLocatingKernel B C 2 errata7WordY ∧
      errata7WordC ∈ A.powerErrorLocatingKernel B C 2 errata7WordY ∧
      errata7WordC ∉ printedPowerErrorLocatingKernel A B C 2 errata7WordY ∧
      (Submodule.submoduleOf
          (locatorStepSpace errata7Place errata7DivisorG errata7DivisorG' errata7Fy 2
            errata7DivisorF₂) (riemannRochSpace errata7DivisorF₂)).map
          (goppaEvalLinearMap degree_errata7Place coeff_errata7DivisorF₂) ≠
        printedPowerErrorLocatingKernel A B C 2 errata7WordY := by
  have hFmG : ∀ j, (errata7DivisorF₂ + 2 • errata7DivisorG).coeff (errata7Place j) = 0 :=
    fun j ↦ by
      rw [WeilDivisor.coeff_add, coeff_errata7DivisorF₂, WeilDivisor.coeff_nsmul,
        coeff_errata7DivisorG, mul_zero, add_zero]
  obtain ⟨W, hWDGF, hWrr, hmap, hprod⟩ := errata7_power_duality 2 (by decide) hFmG
  refine ⟨W, hWDGF, ?_⟩
  intro A B C
  have hc_A : errata7WordC ∈ A := mem_goppaEvalCode_iff.mpr ⟨⟨1, one_mem_F₂⟩, goppaEval_one_F₂⟩
  have hcy2_eq : errata7WordC * errata7WordY ^ 2 = errata7WordC := by
    ext j
    rw [Pi.mul_apply, Pi.pow_apply, errata7WordY_def, errata7WordE_def, errata7WordC_apply]
    fin_cases j <;> decide
  have hc_RS4 : errata7WordC ∈ ratFuncReedSolomonCode errata7Points 4 :=
    (mem_ratFuncReedSolomonCode_iff errata7Points 4).mpr
      ⟨1, by simp, by ext j; rw [eval_one, errata7WordC_apply]⟩
  have hc_ker : errata7WordC ∈ A.powerErrorLocatingKernel B C 2 errata7WordY := by
    rw [Submodule.mem_powerErrorLocatingKernel_iff_mul_pow_mem, hprod, hcy2_eq]
    exact ⟨hc_A, hc_RS4⟩
  have hc_not_printed : errata7WordC ∉ printedPowerErrorLocatingKernel A B C 2 errata7WordY := by
    intro hmem
    have hfor := (mem_printedPowerErrorLocatingKernel_iff.mp hmem).2
    dsimp only [B, C] at hfor
    rw [hprod] at hfor
    have hdot := hfor errata7ParityVec errata7ParityVec_mem_dual4
    have hne : (errata7WordC * errata7WordY) ⬝ᵥ errata7ParityVec ≠ 0 := by
      rw [errata7ParityVec_def, errata7WordY_def, errata7WordE_def,
        show errata7WordC = fun _ ↦ 1 from funext errata7WordC_apply]
      decide
    exact hne hdot
  have hdeg2 : (errata7DivisorF₂ + 2 • errata7DivisorG).degree < Fintype.card (Fin 7) := by
    rw [errata7DivisorF₂_add_G 2, degree_zsmul, degree_ofPoint, Place.degree_infty,
      Fintype.card_fin]
    norm_num
  refine ⟨by simpa [genus_ratFunc] using hWrr, errata7DivisorG_le_G', errata7_dim_W_G'_eq_zero hWrr,
    isReceivedWord_errata7, goppaEval_errata7Fy,
    by rw [genus_ratFunc, degree_errata7DivisorF₂]; norm_num,
    by rw [degree_errata7DivisorF₂, Fintype.card_fin]; norm_num,
    by rw [genus_ratFunc, degree_errata7DivisorG]; norm_num,
    by rw [degree_errata7DivisorG, Fintype.card_fin]; norm_num,
    by rw [degree_errata7DivisorG]; norm_num, hdeg2, hmap, hc_ker, hc_not_printed, ?_⟩
  intro heq
  rw [hmap] at heq
  exact hc_not_printed (heq ▸ hc_ker)

/-- **Remark 3.10 sign typos (`ms.tex:681, 691`)**: on `RatFunc (ZMod 7)` (`n = 7`,
`G = 1 • P_∞`, `F₃ = 3 • P_∞`, `G' = 6 • P_∞`, `t = 2`, `P₀ = errata7Place 0 ∈ supp(D_e)`,
`Λ = X^2 (X - 1)`, `g = Λ`, `h = Λ * errata7Fe`), all standing hypotheses hold and
`Λ ∈ S₁(F₃ - P₀) ⊓ S₂(F₃)`, `Λ * fy^2 ∈ L(F₃ + 2G) ⊔ L(F₃ + 2G' - D)`, and
`g * fe ∈ L(F₃ - P₀ + 2G' - D + D_e) \ {0}`, whereas the printed `-2G` and `-2G'` variants
`Λ * fy^2 ∈ L(F₃ - 2G) ⊔ L(F₃ + 2G' - D)` and `L(F₃ - P₀ - 2G' - D + D_e)` both fail. -/
theorem remark3_10_sign_typos_counterexample :
    let P₀ := errata7Place 0
    let Λ : RatFunc (ZMod 7) := RatFunc.X ^ 2 * (RatFunc.X - 1)
    let g : RatFunc (ZMod 7) := Λ
    let h : RatFunc (ZMod 7) := Λ * errata7Fe
    Λ ≠ 0 ∧
    errata7DivisorG ≤ errata7DivisorG' ∧
    (∀ W : Divisor (ZMod 7) (RatFunc (ZMod 7)),
      W.IsRiemannRochDivisor 0 → (W + goppaEvalDivisor errata7Place - errata7DivisorG').dim = 0) ∧
    IsReceivedWord (goppaEvalCode degree_errata7Place coeff_errata7DivisorG)
      errata7WordY errata7WordC errata7WordE 2 ∧
    goppaEvalLinearMap degree_errata7Place coeff_errata7DivisorG'
      ⟨errata7Fy, errata7Fy_mem⟩ = errata7WordY ∧
    (2 : ℤ) + 2 * (genus (ZMod 7) (RatFunc (ZMod 7)) : ℤ) ≤ errata7DivisorF₃.degree ∧
    errata7DivisorF₃.degree < Fintype.card (Fin 7) ∧
    (genus (ZMod 7) (RatFunc (ZMod 7)) : ℤ) - 1 ≤ errata7DivisorG.degree ∧
    errata7DivisorG.degree ≤ Fintype.card (Fin 7) ∧
    0 ≤ errata7DivisorG.degree ∧
    (errata7DivisorF₃ + 2 • errata7DivisorG).degree < Fintype.card (Fin 7) ∧
    Λ ∈ locatorStepSpace errata7Place errata7DivisorG errata7DivisorG' errata7Fy 1
        (errata7DivisorF₃ - WeilDivisor.ofPoint P₀) ⊓
      locatorStepSpace errata7Place errata7DivisorG errata7DivisorG' errata7Fy 2
        errata7DivisorF₃ ∧
    g ∈ riemannRochSpace (errata7DivisorF₃ - WeilDivisor.ofPoint P₀ + errata7DivisorG) ∧
    h ∈ riemannRochSpace
      (errata7DivisorF₃ - WeilDivisor.ofPoint P₀ + errata7DivisorG' -
        goppaEvalDivisor errata7Place) ∧
    Λ * errata7Fy = g + h ∧
    Λ * errata7Fy ^ 2 ∈
      riemannRochSpace (errata7DivisorF₃ + 2 • errata7DivisorG) ⊔
        riemannRochSpace (errata7DivisorF₃ + 2 • errata7DivisorG' -
          goppaEvalDivisor errata7Place) ∧
    Λ * errata7Fy ^ 2 ∉
      riemannRochSpace (errata7DivisorF₃ - 2 • errata7DivisorG) ⊔
        riemannRochSpace (errata7DivisorF₃ + 2 • errata7DivisorG' -
          goppaEvalDivisor errata7Place) ∧
    g * errata7Fe ≠ 0 ∧
    g * errata7Fe ∈ riemannRochSpace
      (errata7DivisorF₃ - WeilDivisor.ofPoint P₀ + 2 • errata7DivisorG' -
        goppaEvalDivisor errata7Place + errorDivisor errata7Place errata7WordE) ∧
    riemannRochSpace
      (errata7DivisorF₃ - WeilDivisor.ofPoint P₀ - 2 • errata7DivisorG' -
        goppaEvalDivisor errata7Place + errorDivisor errata7Place errata7WordE) = ⊥ ∧
    g * errata7Fe ∉ riemannRochSpace
      (errata7DivisorF₃ - WeilDivisor.ofPoint P₀ - 2 • errata7DivisorG' -
        goppaEvalDivisor errata7Place + errorDivisor errata7Place errata7WordE) := by
  intro P₀ Λ g h
  have hXsub1_ne : (RatFunc.X - 1 : RatFunc (ZMod 7)) ≠ 0 := by
    simpa using RatFunc.X_sub_C_ne_zero (1 : ZMod 7)
  have hΛ_ne : Λ ≠ 0 := mul_ne_zero (pow_ne_zero 2 RatFunc.X_ne_zero) hXsub1_ne
  let ΛPoly : (ZMod 7)[X] := X ^ 2 * (X - 1)
  have hΛ_alg : Λ = algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) ΛPoly := by
    simp [Λ, ΛPoly, RatFunc.algebraMap_X]
  have hΛ_F₃ : Λ ∈ riemannRochSpace errata7DivisorF₃ :=
    hΛ_alg ▸ algPoly_mem_rr (n := 3) (by rw [errata7DivisorF₃_def]; rfl) ΛPoly
      (by dsimp [ΛPoly]; compute_degree!)
  have hΛ_mem : Λ ∈ riemannRochSpace
      (errata7DivisorF₃ - WeilDivisor.ofPoint P₀ - errorDivisor errata7Place errata7WordE) := by
    rw [mem_riemannRochSpace_iff]; intro Q
    have hP0_eq : P₀ = Place.adicOfIrreducible (irreducible_X_sub_C (0 : ZMod 7)) := by
      dsimp only [P₀]; rw [errata7Place_eq_adic, errata7Points_apply]
    have hP1_eq : errata7Place 1 = Place.adicOfIrreducible (irreducible_X_sub_C (1 : ZMod 7)) := by
      rw [errata7Place_eq_adic, errata7Points_apply]
    by_cases hQ0 : Q = P₀
    · subst hQ0
      have hne_inf : P₀ ≠ Place.infty (ZMod 7) := by
        rw [hP0_eq]; exact Place.adicOfIrreducible_ne_infty _
      have hne1 : P₀ ≠ Place.adicOfIrreducible (irreducible_X_sub_C (1 : ZMod 7)) := by
        rw [hP0_eq]
        exact fun heq ↦ absurd (Place.adicOfIrreducible_X_sub_C_injective heq) (by decide)
      have hX_val : P₀.valuation (RatFunc.X : RatFunc (ZMod 7)) = WithZero.exp (-1 : ℤ) := by
        rw [P₀.valuation_eq_exp_neg_ord RatFunc.X_ne_zero, hP0_eq,
          show (RatFunc.X : RatFunc (ZMod 7)) = RatFunc.X - RatFunc.C (0 : ZMod 7) by simp,
          Place.ord_adicOfIrreducible_X_sub_C_self]
      have hX1_val : P₀.valuation (RatFunc.X - 1 : RatFunc (ZMod 7)) = 1 := by
        simpa using valuation_X_sub_C_eq_one hne_inf 1 hne1
      have hcoeff : (errata7DivisorF₃ - WeilDivisor.ofPoint P₀ -
          errorDivisor errata7Place errata7WordE).coeff P₀ = -2 := by
        rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_sub, coeff_errata7DivisorF₃ 0,
          WeilDivisor.coeff_ofPoint_self, coeff_errorDivisor_apply errata7Place_injective]
        have he0 : errata7WordE 0 ≠ 0 := by rw [errata7WordE_def]; decide
        simp [he0]
      rw [hcoeff]
      dsimp only [Λ]
      rw [Valuation.map_mul, Valuation.map_pow, hX_val, hX1_val, mul_one, ← WithZero.exp_nsmul,
        nsmul_eq_mul]
      norm_num
    · by_cases hQ1 : Q = errata7Place 1
      · subst hQ1
        have hne_inf : errata7Place 1 ≠ Place.infty (ZMod 7) := by
          rw [hP1_eq]; exact Place.adicOfIrreducible_ne_infty _
        have hne0 :
            errata7Place 1 ≠ Place.adicOfIrreducible (irreducible_X_sub_C (0 : ZMod 7)) := by
          rw [hP1_eq]
          exact fun heq ↦ absurd (Place.adicOfIrreducible_X_sub_C_injective heq) (by decide)
        have hX_val : (errata7Place 1).valuation (RatFunc.X : RatFunc (ZMod 7)) = 1 := by
          simpa using valuation_X_sub_C_eq_one hne_inf 0 hne0
        have hX1_val : (errata7Place 1).valuation (RatFunc.X - 1 : RatFunc (ZMod 7)) =
            WithZero.exp (-1 : ℤ) := by
          rw [(errata7Place 1).valuation_eq_exp_neg_ord hXsub1_ne, hP1_eq]
          simpa using Place.ord_adicOfIrreducible_X_sub_C_self (1 : ZMod 7)
        have hcoeff : (errata7DivisorF₃ - WeilDivisor.ofPoint P₀ -
            errorDivisor errata7Place errata7WordE).coeff (errata7Place 1) = -1 := by
          rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_sub, coeff_errata7DivisorF₃ 1,
            WeilDivisor.coeff_ofPoint_of_ne hQ0,
            coeff_errorDivisor_apply errata7Place_injective]
          have he1 : errata7WordE 1 ≠ 0 := by rw [errata7WordE_def]; decide
          simp [he1]
        rw [hcoeff]
        dsimp only [Λ]
        rw [Valuation.map_mul, Valuation.map_pow, hX_val, one_pow, one_mul, hX1_val]
      · have hDe0 : (errorDivisor errata7Place errata7WordE).coeff Q = 0 := by
          by_cases hexQ : ∃ i : Fin 7, errata7Place i = Q
          · obtain ⟨i, rfl⟩ := hexQ
            rw [coeff_errorDivisor_apply errata7Place_injective]
            have hi0 : i ≠ 0 := fun hi ↦ hQ0 (by simp [P₀, hi])
            have hi1 : i ≠ 1 := fun hi ↦ hQ1 (by simp [hi])
            have hei : errata7WordE i = 0 := by
              rw [errata7WordE_def]
              fin_cases i
              · exact absurd rfl hi0
              · exact absurd rfl hi1
              · decide
              · decide
              · decide
              · decide
              · decide
            simp [hei]
          · push Not at hexQ
            exact coeff_errorDivisor_of_forall_ne errata7WordE fun i ↦ (hexQ i).symm
        rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_sub,
          WeilDivisor.coeff_ofPoint_of_ne hQ0, hDe0, sub_zero, sub_zero]
        exact mem_riemannRochSpace_iff.mp hΛ_F₃ Q
  have hfy_split : errata7Fy = (1 : RatFunc (ZMod 7)) + errata7Fe := by
    rw [errata7Fy_def, errata7Fe_def, errata7PolyFy, map_add, map_one]
  have hS1 : Λ ∈ locatorStepSpace errata7Place errata7DivisorG errata7DivisorG' errata7Fy 1
      (errata7DivisorF₃ - WeilDivisor.ofPoint P₀) :=
    riemannRochSpace_sub_errorDivisor_le_locatorStepSpace errata7Place_injective
      degree_errata7Place (errata7DivisorF₃ - WeilDivisor.ofPoint P₀) coeff_errata7DivisorG'
      errata7DivisorG_le_G' (fc := ⟨1, one_mem_G7⟩) (fe := ⟨errata7Fe, errata7Fe_mem⟩)
      goppaEval_errata7Fe hfy_split 1 hΛ_mem
  have hΛ_F₃_e : Λ ∈ riemannRochSpace (errata7DivisorF₃ - errorDivisor errata7Place errata7WordE) :=
    riemannRochSpace_mono
      (sub_le_sub_right (sub_le_self _ (WeilDivisor.ofPoint_nonneg P₀)) _) hΛ_mem
  have hS2 : Λ ∈ locatorStepSpace errata7Place errata7DivisorG errata7DivisorG' errata7Fy 2
      errata7DivisorF₃ :=
    riemannRochSpace_sub_errorDivisor_le_locatorStepSpace errata7Place_injective
      degree_errata7Place errata7DivisorF₃ coeff_errata7DivisorG' errata7DivisorG_le_G'
      (fc := ⟨1, one_mem_G7⟩) (fe := ⟨errata7Fe, errata7Fe_mem⟩) goppaEval_errata7Fe
      hfy_split 2 hΛ_F₃_e
  have hΛ_F₃_P₀ : Λ ∈ riemannRochSpace (errata7DivisorF₃ - WeilDivisor.ofPoint P₀) :=
    riemannRochSpace_mono (sub_le_self _ (errorDivisor_nonneg _ _)) hΛ_mem
  have hg_mem : g ∈
      riemannRochSpace (errata7DivisorF₃ - WeilDivisor.ofPoint P₀ + errata7DivisorG) :=
    riemannRochSpace_mono (le_add_of_nonneg_right (by
      rw [errata7DivisorG_def, one_zsmul]; exact WeilDivisor.ofPoint_nonneg _)) hΛ_F₃_P₀
  have hfe_div : errata7Fe ∈
      riemannRochSpace (errata7DivisorG' - goppaEvalDivisor errata7Place +
        errorDivisor errata7Place errata7WordE) :=
    mem_riemannRochSpace_sub_add_errorDivisor errata7Place_injective degree_errata7Place
      coeff_errata7DivisorG' goppaEval_errata7Fe
  have hh_mem : h ∈ riemannRochSpace
      (errata7DivisorF₃ - WeilDivisor.ofPoint P₀ + errata7DivisorG' -
        goppaEvalDivisor errata7Place) := by
    have hdiv : (errata7DivisorF₃ - WeilDivisor.ofPoint P₀ -
          errorDivisor errata7Place errata7WordE) +
          (errata7DivisorG' - goppaEvalDivisor errata7Place +
            errorDivisor errata7Place errata7WordE) =
        errata7DivisorF₃ - WeilDivisor.ofPoint P₀ + errata7DivisorG' -
          goppaEvalDivisor errata7Place := by abel
    exact hdiv ▸ mul_mem_riemannRochSpace_add hΛ_mem hfe_div
  have hsplit : Λ * errata7Fy = g + h := by
    dsimp only [g, h]; rw [hfy_split, mul_add, mul_one]
  have hnot_printed_appart : Λ * errata7Fy ^ 2 ∉
      riemannRochSpace (errata7DivisorF₃ - 2 • errata7DivisorG) ⊔
        riemannRochSpace (errata7DivisorF₃ + 2 • errata7DivisorG' -
          goppaEvalDivisor errata7Place) := by
    intro hmem
    obtain ⟨q, hq, r, hr, hqr⟩ := Submodule.mem_sup.mp hmem
    have hF3_2G : errata7DivisorF₃ - 2 • errata7DivisorG =
        ((1 : ℕ) : ℤ) • WeilDivisor.ofPoint (Place.infty (ZMod 7)) := by
      rw [errata7DivisorF₃_def, errata7DivisorG_def, Nat.cast_one, two_nsmul, one_zsmul,
        show (3 : ℤ) = 1 + 1 + 1 from rfl, add_zsmul, add_zsmul, one_zsmul]
      abel
    obtain ⟨qPoly, hqdeg, rfl⟩ := mem_riemannRochSpace_zsmul_ofPoint_infty_iff.mp (hF3_2G ▸ hq)
    have h15_c : ∀ j, (errata7DivisorF₃ + 2 • errata7DivisorG').coeff (errata7Place j) = 0 :=
      fun j ↦ by
        rw [WeilDivisor.coeff_add, coeff_errata7DivisorF₃, WeilDivisor.coeff_nsmul,
          coeff_errata7DivisorG', mul_zero, add_zero]
    have h15_lhs : Λ * errata7Fy ^ 2 ∈
        riemannRochSpace (errata7DivisorF₃ + 2 • errata7DivisorG') := by
      rw [hΛ_alg, errata7Fy_def, ← map_pow, ← map_mul]
      have hdeg15 : (ΛPoly * errata7PolyFy ^ 2).natDegree ≤ 15 := by
        have h1 : ΛPoly.natDegree ≤ 3 := by dsimp [ΛPoly]; compute_degree!
        have h2 : (errata7PolyFy ^ 2).natDegree ≤ 12 :=
          natDegree_pow_le.trans (by have := errata7PolyFy_natDeg; omega)
        exact (natDegree_mul_le).trans (by omega)
      exact algPoly_mem_rr errata7DivisorF₃_add_two_G' _ hdeg15
    have hq_15 : algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) qPoly ∈
        riemannRochSpace (errata7DivisorF₃ + 2 • errata7DivisorG') :=
      algPoly_mem_rr errata7DivisorF₃_add_two_G' qPoly
        ((natDegree_le_of_degree_le hqdeg).trans (by norm_num))
    have hr_diff : r = Λ * errata7Fy ^ 2 - algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) qPoly :=
      eq_sub_of_add_eq' hqr
    have hr_15 : r ∈ riemannRochSpace (errata7DivisorF₃ + 2 • errata7DivisorG') :=
      hr_diff ▸ sub_mem h15_lhs hq_15
    have hev0 := (goppaEvalLinearMap_eq_zero_iff errata7Place_injective degree_errata7Place h15_c
      ⟨r, hr_15⟩).mpr hr
    have hroots : ∀ j : Fin 7, (ΛPoly - qPoly).eval (errata7Points j) = 0 := fun j ↦ by
      have hj := congrFun hev0 j
      rw [goppaEval_eq_eval errata7Points degree_errata7Place errata7Place_eq_adic h15_c hr_15
        (ΛPoly * errata7PolyFy ^ 2 - qPoly)
        (by rw [hr_diff, hΛ_alg, errata7Fy_def]; simp only [map_sub, map_mul, map_pow]) j,
        Pi.zero_apply] at hj
      have hy2 : errata7PolyFy.eval (errata7Points j) ^ 2 = 1 := by
        rw [errata7PolyFy_eval, errata7WordY_def, errata7WordE_def, Pi.add_apply,
          errata7WordC_apply]
        fin_cases j <;> decide
      simpa [eval_sub, eval_mul, eval_pow, hy2] using hj
    have hnz : ΛPoly - qPoly ≠ 0 := by
      intro h0
      have hc3 := congrArg (fun p : (ZMod 7)[X] ↦ p.coeff 3) h0
      have hq3 : qPoly.coeff 3 = 0 :=
        coeff_eq_zero_of_degree_lt (lt_of_le_of_lt hqdeg (by decide : ((1 : ℕ) : WithBot ℕ) < 3))
      have hΛ3 : ΛPoly.coeff 3 = 1 := by dsimp [ΛPoly]; compute_degree!
      simp [hq3, hΛ3] at hc3
    have hsub_roots :
        (Finset.univ : Finset (Fin 7)).image errata7Points ⊆ (ΛPoly - qPoly).roots.toFinset := by
      rintro x hx; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      exact Multiset.mem_toFinset.mpr ((mem_roots hnz).mpr (hroots j))
    have hc1 : ((Finset.univ : Finset (Fin 7)).image errata7Points).card = 7 := by
      rw [Finset.card_image_of_injective _ errata7Points_injective, Finset.card_fin]
    have hdeg_le : (ΛPoly - qPoly).natDegree ≤ 3 :=
      (natDegree_sub_le _ _).trans (max_le (by dsimp [ΛPoly]; compute_degree!)
        ((natDegree_le_of_degree_le hqdeg).trans (by norm_num)))
    have hc2 := (Multiset.toFinset_card_le (ΛPoly - qPoly).roots).trans
      ((Polynomial.card_roots' (ΛPoly - qPoly)).trans hdeg_le)
    have := Finset.card_le_card hsub_roots; omega
  have hfe_ne : errata7Fe ≠ 0 := by
    intro h0
    have hev : goppaEvalLinearMap degree_errata7Place coeff_errata7DivisorG'
        ⟨errata7Fe, errata7Fe_mem⟩ = 0 := by
      have h0' : (⟨errata7Fe, errata7Fe_mem⟩ : riemannRochSpace errata7DivisorG') = 0 :=
        Subtype.ext h0
      rw [h0', map_zero]
    rw [goppaEval_errata7Fe] at hev
    have : errata7WordE 0 = 0 := congrFun hev 0
    exact (by rw [errata7WordE_def]; decide : errata7WordE 0 ≠ 0) this
  have hbot : riemannRochSpace
      (errata7DivisorF₃ - WeilDivisor.ofPoint P₀ - 2 • errata7DivisorG' -
        goppaEvalDivisor errata7Place + errorDivisor errata7Place errata7WordE) = ⊥ := by
    rw [← Divisor.dim_eq_zero_iff_riemannRochSpace_eq_bot (IsFunctionField.ratFunc (ZMod 7))]
    apply Divisor.dim_eq_zero_of_degree_neg (IsFunctionField.ratFunc (ZMod 7))
    have hdeg_e : (errorDivisor errata7Place errata7WordE).degree = 2 := by
      rw [degree_errorDivisor degree_errata7Place]
      exact_mod_cast (by rw [errata7WordE_def]; decide : hammingNorm errata7WordE = 2)
    rw [map_add, map_sub, map_sub, map_sub, map_nsmul,
      degree_errata7DivisorF₃, degree_ofPoint, degree_errata7Place 0,
      degree_errata7DivisorG', degree_goppaEvalDivisor degree_errata7Place, Fintype.card_fin,
      hdeg_e]
    norm_num
  have hdegF3G2 : (errata7DivisorF₃ + 2 • errata7DivisorG).degree < Fintype.card (Fin 7) := by
    rw [errata7DivisorF₃_add_two_G, degree_zsmul, degree_ofPoint, Place.degree_infty,
      Fintype.card_fin]
    norm_num
  have hg_fe_mem : g * errata7Fe ∈ riemannRochSpace
      (errata7DivisorF₃ - WeilDivisor.ofPoint P₀ + 2 • errata7DivisorG' -
        goppaEvalDivisor errata7Place + errorDivisor errata7Place errata7WordE) := by
    have hg_G' := riemannRochSpace_mono (add_le_add_right errata7DivisorG_le_G' _) hg_mem
    have hdiv : (errata7DivisorF₃ - WeilDivisor.ofPoint P₀ + errata7DivisorG') +
          (errata7DivisorG' - goppaEvalDivisor errata7Place +
            errorDivisor errata7Place errata7WordE) =
        errata7DivisorF₃ - WeilDivisor.ofPoint P₀ + 2 • errata7DivisorG' -
          goppaEvalDivisor errata7Place + errorDivisor errata7Place errata7WordE := by
      rw [two_nsmul]; abel
    exact hdiv ▸ mul_mem_riemannRochSpace_add hg_G' hfe_div
  have hg_fe_ne : g * errata7Fe ≠ 0 := mul_ne_zero hΛ_ne hfe_ne
  refine ⟨hΛ_ne, errata7DivisorG_le_G', fun _ hW ↦ errata7_dim_W_G'_eq_zero hW,
    isReceivedWord_errata7, goppaEval_errata7Fy,
    by rw [genus_ratFunc, degree_errata7DivisorF₃]; norm_num,
    by rw [degree_errata7DivisorF₃, Fintype.card_fin]; norm_num,
    by rw [genus_ratFunc, degree_errata7DivisorG]; norm_num,
    by rw [degree_errata7DivisorG, Fintype.card_fin]; norm_num,
    by rw [degree_errata7DivisorG]; norm_num, hdegF3G2, ⟨hS1, hS2⟩, hg_mem, hh_mem, hsplit,
    (mem_locatorStepSpace_iff.mp hS2).2, hnot_printed_appart, hg_fe_ne, hg_fe_mem, hbot, ?_⟩
  rw [hbot, Submodule.mem_bot]
  exact hg_fe_ne

/-- **Erratum 4 (`ms.tex:936`)**: Section 5.1 claims `(ii') → (iii')` whenever `2g > ℓ` and
`deg G ≥ 0`; at `ℓ = 2`, `g = 2`, `deg G = 1`, `n = 16`, `t = 9` (with `2 ≤ ℓ`, `g - 1 ≤ deg G`,
and `0 ≤ deg G`), `(i)`, `(ii)`, `(ii')`, `(iv)`, and `(iv')` all hold while `(iii)` and `(iii')`
both fail. -/
theorem erratum4_param_implication_counterexample :
    ∃ (ℓ : ℕ) (n g dG t : ℤ),
      2 ≤ ℓ ∧ 0 ≤ g ∧ g - 1 ≤ dG ∧ 0 ≤ dG ∧ (ℓ : ℤ) < 2 * g ∧
      2 * ((ℓ : ℤ) + 1) * t =
        2 * (ℓ : ℤ) * n - (ℓ : ℤ) * ((ℓ : ℤ) + 1) * dG - 2 * (ℓ : ℤ) ∧
      (t + 2 * g) + (ℓ : ℤ) * dG < n ∧
      2 * n - (ℓ : ℤ) * ((ℓ : ℤ) + 1) * dG - 4 * g * ((ℓ : ℤ) + 1) ≥ 0 ∧
      2 * n - (ℓ : ℤ) * ((ℓ : ℤ) + 1) * dG - 2 > 0 ∧
      2 * n - (ℓ : ℤ) * ((ℓ : ℤ) + 1) * dG - 2 * ((ℓ : ℤ) ^ 2 + (ℓ : ℤ) + 1) ≥ 0 ∧
      ¬ (t + 2 * g ≤ (n - dG) - g - 1) ∧
      ¬ (2 * n + ((ℓ : ℤ) - 2) * ((ℓ : ℤ) + 1) * dG - 6 * g * (ℓ : ℤ) - 6 * g - 2 ≥ 0) := by
  refine ⟨2, 16, 2, 1, 9, by decide, by decide, by decide, by decide, by decide, ?_⟩
  norm_num

end ConcreteSetup7

end Papers.arxiv_2103_11188
