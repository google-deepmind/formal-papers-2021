module
/-
Source paper attribution (adapted work):
  Title: "A unified explicit form for difference formulas for fractional and
    classical derivatives"
  Authors: W. A. Gunarathna, H. M. Nasir, W. B. Daundasekera
  Source: arXiv:2105.12997 (v1), https://arxiv.org/abs/2105.12997
  Copyright © 2021 W. A. Gunarathna, H. M. Nasir, W. B. Daundasekera.
  Source license: Creative Commons Attribution 4.0 International (CC BY 4.0),
    https://creativecommons.org/licenses/by/4.0/
    (legal code: https://creativecommons.org/licenses/by/4.0/legalcode; provided
    without warranties — see Section 5 disclaimer of warranties).
  Adaptation notice: This Lean 4 module is an AI-generated formalization adapted
    and modified from the source preprint above; this adaptation does not imply
    endorsement by the original authors.
-/

public import Papers.arxiv_2105_12997.FractionalApprox
public import Papers.arxiv_2105_12997.MillerSeries
public import Papers.arxiv_2105_12997.SymbolConvergence
public import Papers.arxiv_2105_12997.VandermondeEsp

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Unified Explicit Difference Formulas: Main Theorems and Fractional BVP Analysis

Formalizes the main theorems (Section 3) and fractional boundary value problem analysis
(Section 6.2) of `arXiv:2105.12997v1`:
1. Theorem 1 (Eq. (17)): two-way equivalence between order-$p$ approximation of left and right
   Riemann–Liouville fractional derivatives $D_{x\mp}^\alpha f(x)$ by a unified polynomial
   generator $W(z) = (\sum_{j=0}^{p+d-1} \beta_j z^j)^{\alpha/d}$ with shift $r$ and the
   Vandermonde linear system $\sum_{j=0}^{p+d-1} (\lambda - j)^k \beta_j = d!\,\delta_{d,k}$
   ($0 \le k < p + d$, $\lambda = rd / \alpha$).
2. Theorem 2 (Eqs. (23)–(25)): explicit numerator/denominator formula $\beta_j = N_j / D_j$, weight
   summability, and full asymptotic error expansion with explicit error coefficients
   $R_m = \frac{\alpha}{m!\,d} \sum_{j=0}^{p+d-1} (\lambda - j)^m \beta_j$ for
   $p + d \le m < 2p + d$.
3. Section 6.2 (Example 2, Eq. (34); Table 8): exact solution $y(x) = x^{3+\alpha}$ of the
   fractional BVP $D_{0+}^\alpha y(x) = \frac{\Gamma(4+\alpha)}{6} x^3$, exact convergence threshold
   $\alpha > 4r / 3$ for the $W_{2,2}(z)$ generator ($d = 2, p = 2$), root-inside-disk instability
   witness for $r < \alpha < 4r / 3$ (including $\alpha = 1.33$ at $r = 1$), and the discrete
   fractional BVP system $BY = F$.

## Main declarations

* `taylorMoment_eq_ite_iff_vandermonde_system`, `unified_generator_order_iff_vandermonde_system`:
  Theorem 1 (Eq. (17)).
* `unified_generator_asymptotic_error_expansion`: Theorem 2 (Eqs. (23)–(25)).
* `example2ExactSol`, `example2ExactSol_fractional_deriv`, `erratum_example2_gamma_arg`,
  `unifiedPoly_two_two_factor`, `w22_convergence_threshold`, `w22_isUnitDiskRootStable`,
  `w22_millerWeight_summable_and_order_two`, `w22_aux_root_inside_unit_disk_of_lt_four_thirds`,
  `w22_alpha_133_root_inside_unit_disk`, `fracBvpMatrix`, `fracBvpInteriorMatrix`,
  `fracBvpMatrix_eq_zero_of_lt`, `fracBvpMatrix_mulVec_eq`.

## Source correspondence

* `arXiv:2105.12997v1`, Section 3 (Theorem 1, Eq. (17); Theorem 2, Eqs. (23)–(25)) and
  Section 6.2 (Example 2, Eq. (34); Table 8).

## Formalization notes

* Regularity $C^{m + \lfloor\alpha\rfloor + 3} \cap W^{m + \lfloor\alpha\rfloor + 3, 1}$ in
  Theorems 1–2 (`p + \lfloor\alpha\rfloor + 2` at order `p`): matches `FractionalApprox.lean`,
  ensuring $L^1$ integrability of $|\xi|^{\alpha+m+1}\hat{f}(\xi)$ (witnessed by
  `erratum_prop1_regularity_l1_exponent` in `FiniteDifferences.lean`).
* Theorem 1 (`unified_generator_order_iff_vandermonde_system`) assumes $P(0) > 0$ and
  nonvanishing on the open unit disk $\{z \in \mathbb{C} : \|z\| < 1\}$ (no pre-factorization;
  `erratum_thm1_even_power_negation` in `FiniteDifferences.lean` witnesses even-power sign
  ambiguity without a positivity guard), and Theorem 2 assumes positivity at $0$ and open-disk
  nonvanishing of `unifiedAuxPoly d p (r * d / α)` (while Section 6.2 proves closed-disk
  `IsUnitDiskRootStable` for $W_{2,2}$ when $\alpha > 4r / 3$).
* `erratum_example2_gamma_arg`: in Example 2, Eq. (34), the right-hand side is printed as
  $\frac{\Gamma(4+x)}{6} x^3$ instead of $\frac{\Gamma(4+\alpha)}{6} x^3$.
-/

public section

open Asymptotics Complex Filter MeasureTheory NumericalAnalysis Polynomial Set
open scoped Matrix Polynomial Topology

namespace Papers.arxiv_2105_12997

/-! ### 1. Theorems 1 and 2 (Section 3) -/

section MainTheorems


/-- Algebraic equivalence between the normalized exponential Taylor moments $b_k = \delta_{d, k}$
($0 \le k < p + d$), the Vandermonde linear system (Eq. (17)), and the explicit
quotient solution $\beta = \text{unifiedBeta } d\;p\;\lambda$. -/
theorem taylorMoment_eq_ite_iff_vandermonde_system {d p : ℕ} (hp : 1 ≤ p) (lam : ℝ)
    (β : Fin (p + d) → ℝ) :
    ((∀ k < p + d, taylorMoment lam β k = if k = d then 1 else 0) ↔
      (∀ k : Fin (p + d), ∑ j : Fin (p + d), (lam - (j : ℝ)) ^ (k : ℕ) * β j =
        if (k : ℕ) = d then (d.factorial : ℝ) else 0)) ∧
    ((∀ k : Fin (p + d), ∑ j : Fin (p + d), (lam - (j : ℝ)) ^ (k : ℕ) * β j =
        if (k : ℕ) = d then (d.factorial : ℝ) else 0) ↔
      β = unifiedBeta d p lam) := by
  refine ⟨?_, ?_⟩
  · constructor
    · intro hm k
      have hk := hm k k.isLt
      rw [taylorMoment_def,
        inv_mul_eq_iff_eq_mul₀ (Nat.cast_ne_zero.mpr k.val.factorial_ne_zero)] at hk
      rw [hk]; split_ifs with hkd
      · rw [hkd]; ring
      · simp
    · intro hv k hk
      have hv_k := hv ⟨k, hk⟩
      rw [taylorMoment_def, hv_k]
      split_ifs with hkd
      · dsimp at hkd; rw [hkd]; exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr d.factorial_ne_zero)
      · simp
  · rw [funext_iff]
    exact forall_sum_shiftedNodes_pow_mul_eq_iff hp lam β

/-- **Theorem 1 (Eq. (17))**: for a base differential order $d \ge 1$,
approximation order $p \ge 1$, fractional order $\alpha > 0$, and shift $r \in \mathbb{R}$,
when $P(z) = \sum_{j=0}^{p+d-1} \beta_j z^j$ satisfies $P(0) > 0$ and has no roots in the open
unit disk $\{z \in \mathbb{C} : \|z\| < 1\}$, the J. C. P. Miller weights $w_k$ of
$W(z) = P(z)^{\alpha / d}$ are summable and approximate both left and right Riemann–Liouville
fractional derivatives $D_{x\mp}^\alpha f(x)$ with order $p$ if and only if $\beta$ satisfies the
Vandermonde linear system
$\sum_{j=0}^{p+d-1} (\lambda - j)^k \beta_j = d!\,\delta_{d, k}$ ($0 \le k < p + d$,
$\lambda = rd / \alpha$), equivalently $\beta = \text{unifiedBeta } d\;p\;\lambda$. -/
theorem unified_generator_order_iff_vandermonde_system {d p : ℕ} (hd : 1 ≤ d) (hp : 1 ≤ p)
    {α : ℝ} (hα : 0 < α) (r : ℝ) (β : Fin (p + d) → ℝ)
    (hP0 : 0 < (∑ j : Fin (p + d), Polynomial.C (β j) * Polynomial.X ^ (j : ℕ)).eval 0)
    (hP_disk : ∀ z : ℂ, ‖z‖ < 1 →
      ((∑ j : Fin (p + d), Polynomial.C (β j) * Polynomial.X ^ (j : ℕ)).map
        (algebraMap ℝ ℂ)).eval z ≠ 0) :
    let P := ∑ j : Fin (p + d), Polynomial.C (β j) * Polynomial.X ^ (j : ℕ)
    let w := millerWeight (fun j ↦ P.coeff j) (p + d) (α / d) ((P.eval 0) ^ (α / d))
    Summable w ∧
      ((∀ (f : ℝ → ℝ), ContDiff ℝ ((p - 1) + (⌊α⌋₊ + 1) + 2) f →
          (∀ k ≤ (p - 1) + (⌊α⌋₊ + 1) + 2, Integrable (iteratedDeriv k f) volume) →
          ∀ x : ℝ, ApproximatesLeftOrderAt α r p w f x) ↔
        (∀ k : Fin (p + d), ∑ j : Fin (p + d), (r * d / α - (j : ℝ)) ^ (k : ℕ) * β j =
          if (k : ℕ) = d then (d.factorial : ℝ) else 0)) ∧
      ((∀ (f : ℝ → ℝ), ContDiff ℝ ((p - 1) + (⌊α⌋₊ + 1) + 2) f →
          (∀ k ≤ (p - 1) + (⌊α⌋₊ + 1) + 2, Integrable (iteratedDeriv k f) volume) →
          ∀ x : ℝ, ApproximatesRightOrderAt α r p w f x) ↔
        (∀ k : Fin (p + d), ∑ j : Fin (p + d), (r * d / α - (j : ℝ)) ^ (k : ℕ) * β j =
          if (k : ℕ) = d then (d.factorial : ℝ) else 0)) := by
  intro P w
  have hP_deg : P.natDegree + 1 ≤ p + d := by
    have hdeg : P.degree < (p + d : ℕ) := by
      refine (degree_sum_le _ _).trans_lt
        ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun j _ ↦ ?_)
      calc (Polynomial.C (β j) * Polynomial.X ^ (j : ℕ)).degree
          ≤ 0 + (j : ℕ) • (Polynomial.X : ℝ[X]).degree :=
            (degree_mul_le _ _).trans (add_le_add degree_C_le (degree_pow_le _ _))
        _ ≤ ((j : ℕ) : WithBot ℕ) := by simp
        _ < ((p + d : ℕ) : WithBot ℕ) := WithBot.coe_lt_coe.mpr j.isLt
    rcases eq_or_ne P 0 with hP0' | hP0'
    · simp [hP0']; omega
    · rw [degree_eq_natDegree hP0'] at hdeg; exact Nat.succ_le_of_lt (WithBot.coe_lt_coe.mp hdeg)
  have hP_open : ∀ z : ℂ, ‖z‖ < 1 → (P.map (algebraMap ℝ ℂ)).eval z ≠ 0 := hP_disk
  have hw : Summable w :=
    (summable_abs_millerWeight_of_open_disk (by positivity) hP0 hP_open hP_deg).of_abs
  have hP_eval (y : ℝ) : (∑ j : Fin (p + d), β j * y ^ (j : ℕ)) = P.eval y := by
    dsimp [P]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  have hfwd_of_left :
      (∀ (f : ℝ → ℝ), ContDiff ℝ ((p - 1) + (⌊α⌋₊ + 1) + 2) f →
        (∀ k ≤ (p - 1) + (⌊α⌋₊ + 1) + 2, Integrable (iteratedDeriv k f) volume) →
        ∀ x : ℝ, ApproximatesLeftOrderAt α r p w f x) →
      ∀ k : Fin (p + d), ∑ j : Fin (p + d), (r * d / α - (j : ℝ)) ^ (k : ℕ) * β j =
        if (k : ℕ) = d then (d.factorial : ℝ) else 0 := by
    intro hall
    have hord := hall cutoffExp (contDiff_cutoffExp.of_le (WithTop.coe_le_coe.mpr le_top))
      (fun k _ ↦ integrable_iteratedDeriv_cutoffExp k) 0
    have hsym := gtgNormalizedSymbol_isBigO_of_approximatesLeftOrderAt hα hw hord
    have hpos_ev : ∀ᶠ z : ℝ in 𝓝[>] 0,
        0 < ∑ j : Fin (p + d), β j * (Real.exp (-z)) ^ (j : ℕ) := by
      filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
      rw [hP_eval]
      have hmem : Real.exp (-z) ∈ Set.Ico (0 : ℝ) 1 :=
        ⟨(Real.exp_pos _).le, Real.exp_lt_one_iff.mpr (by linarith)⟩
      exact eval_pos_of_mem_Ico_of_map_eval_ne_zero hP0 hP_open hmem
    have hO_poly : (fun z : ℝ ↦ z ^ (-α) *
        (∑ j : Fin (p + d), β j * (Real.exp (-z)) ^ (j : ℕ)) ^ (α / d) * Real.exp (r * z) - 1)
        =O[𝓝[>] 0] (fun z : ℝ ↦ z ^ p) := by
      refine hsym.congr' ?_ EventuallyEq.rfl
      filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
      have hmem : Real.exp (-z) ∈ Set.Ico (0 : ℝ) 1 :=
        ⟨(Real.exp_pos _).le, Real.exp_lt_one_iff.mpr (by linarith)⟩
      have hts := tsum_millerWeight_mul_pow_eq_eval_rpow_of_mem_Ico
        (γ := α / d) (by positivity) hP0 hP_open hP_deg hmem
      rw [gtgNormalizedSymbol_def, gtgSeries_def]
      dsimp only [w]
      rw [hts, hP_eval]
    have hmom := taylorMoment_eq_ite_of_eventually_pos_of_isBigO hα hd hp r β hpos_ev hO_poly
    exact (taylorMoment_eq_ite_iff_vandermonde_system hp (r * d / α) β).1.mp hmom
  have hbwd_both :
      (∀ k : Fin (p + d), ∑ j : Fin (p + d), (r * d / α - (j : ℝ)) ^ (k : ℕ) * β j =
        if (k : ℕ) = d then (d.factorial : ℝ) else 0) →
      (∀ (f : ℝ → ℝ), ContDiff ℝ ((p - 1) + (⌊α⌋₊ + 1) + 2) f →
          (∀ k ≤ (p - 1) + (⌊α⌋₊ + 1) + 2, Integrable (iteratedDeriv k f) volume) →
          ∀ x : ℝ, ApproximatesLeftOrderAt α r p w f x) ∧
      (∀ (f : ℝ → ℝ), ContDiff ℝ ((p - 1) + (⌊α⌋₊ + 1) + 2) f →
          (∀ k ≤ (p - 1) + (⌊α⌋₊ + 1) + 2, Integrable (iteratedDeriv k f) volume) →
          ∀ x : ℝ, ApproximatesRightOrderAt α r p w f x) := by
    intro hv
    have hβ_eq : β = unifiedBeta d p (r * d / α) :=
      (taylorMoment_eq_ite_iff_vandermonde_system hp (r * d / α) β).2.mp hv
    have hP_eq : P = unifiedPoly d p (r * d / α) := by
      dsimp [P]; rw [hβ_eq, unifiedPoly_def]
    have hPR : P = (1 - Polynomial.X) ^ d * unifiedAuxPoly d p (r * d / α) :=
      hP_eq.trans (unifiedPoly_eq_one_sub_X_pow_mul_unifiedAuxPoly hp (r * d / α))
    have hR0 : 0 < (unifiedAuxPoly d p (r * d / α)).eval 0 := by
      have h0 := congr_arg (Polynomial.eval 0) hPR
      simp only [eval_mul, eval_pow, eval_sub, eval_one, eval_X, sub_zero, one_pow, one_mul] at h0
      linarith [hP0]
    have hR_open : ∀ z : ℂ, ‖z‖ < 1 →
        ((unifiedAuxPoly d p (r * d / α)).map (algebraMap ℝ ℂ)).eval z ≠ 0 := by
      intro z hz hRz
      have hne := hP_disk z hz
      have hzPR := congr_arg (fun Q : ℝ[X] ↦ (Q.map (algebraMap ℝ ℂ)).eval z) hPR
      simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one,
        Polynomial.map_X, eval_mul, eval_pow, eval_sub, eval_one, eval_X] at hzPR
      rw [hzPR, hRz, mul_zero] at hne; exact hne rfl
    obtain ⟨_, a, ha0, hal, _, hbnd⟩ :=
      exists_symbol_bound_of_open_disk hd hp hα r hR0 hR_open
    obtain ⟨C, hC⟩ := hbnd (p - 1)
    have hsym_p : ∀ ξ : ℝ,
        ‖(∑' k : ℕ, (w k : ℂ) * Complex.exp (-I * (ξ : ℂ) * (((k : ℝ) - r : ℝ) : ℂ))) -
            (I * (ξ : ℂ)) ^ (α : ℂ)‖ ≤ C * |ξ| ^ (α + (p : ℝ)) := by
      intro ξ
      have h1 := hC ξ
      have hsum_p : (∑ l ∈ Finset.range ((p - 1) + 1),
          (a l : ℂ) * (I * (ξ : ℂ)) ^ ((α + (l : ℝ) : ℝ) : ℂ)) = (I * (ξ : ℂ)) ^ (α : ℂ) := by
        obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hp
        simp only [Nat.add_sub_cancel_left]
        rw [Finset.sum_range_succ',
          Finset.sum_eq_zero fun l hl ↦ by
            have hl_lt := Finset.mem_range.mp hl
            simp [hal (l + 1) (by omega) (by omega)], zero_add, ha0]
        simp
      have hexp_p : α + ((p - 1 : ℕ) : ℝ) + 1 = α + (p : ℝ) := by
        rw [Nat.cast_sub hp]; ring
      have hw_eq : (w : ℕ → ℝ) = millerWeight
          (fun j ↦ (unifiedPoly d p (r * d / α)).coeff j) (p + d) (α / d)
          (((unifiedPoly d p (r * d / α)).eval 0) ^ (α / d)) := by
        dsimp [w]; rw [hP_eq]
      rw [hsum_p, hexp_p, ← hw_eq] at h1; exact h1
    exact ⟨fun f hf_cd hf_int x ↦
        approximatesLeftOrderAt_of_symbol_bound hα hp hw hsym_p hf_cd hf_int x,
      fun f hf_cd hf_int x ↦
        approximatesRightOrderAt_of_symbol_bound hα hp hw hsym_p hf_cd hf_int x⟩
  refine ⟨hw, ⟨hfwd_of_left, fun hv ↦ (hbwd_both hv).1⟩, ⟨fun hall ↦ ?_, fun hv ↦ (hbwd_both hv).2⟩⟩
  refine hfwd_of_left fun f hf_cd hf_int x ↦ ?_
  have hg_cd : ContDiff ℝ ((p - 1) + (⌊α⌋₊ + 1) + 2) (fun y ↦ f (-y)) := hf_cd.comp contDiff_neg
  have hg_int : ∀ k ≤ (p - 1) + (⌊α⌋₊ + 1) + 2,
      Integrable (iteratedDeriv k fun y ↦ f (-y)) volume := fun k hk ↦ by
    have heq : iteratedDeriv k (fun y ↦ f (-y)) =
        fun y ↦ (-1 : ℝ) ^ k * iteratedDeriv k f (-y) :=
      funext fun y ↦ by rw [iteratedDeriv_comp_neg, smul_eq_mul]
    rw [heq]; exact ((hf_int k hk).comp_neg).const_mul _
  have hright := hall (fun y ↦ f (-y)) hg_cd hg_int (-x)
  rw [approximatesRightOrderAt_iff_left_comp_neg] at hright
  simpa using hright

/-- **Theorem 2 (Eqs. (23)–(25))**: for any $d \ge 1$, $p \ge 1$, $\alpha > 0$, $r \in
\mathbb{R}$ such that `R = unifiedAuxPoly d p (r * d / α)` satisfies $R(0) > 0$ and has no roots
in the open unit disk $\{z \in \mathbb{C} : \|z\| < 1\}$, the unique order-$p$
unified stencil weights $\beta = \text{unifiedBeta } d\;p\;\lambda$ ($\lambda = rd / \alpha$) are
given explicitly by $\beta_j = N_j / D_j$, the corresponding J. C. P. Miller weights $w_k$ are
summable, and for every $m$ with $p \le m + 1$ and every
$f \in C^{m + \lfloor\alpha\rfloor + 3}(\mathbb{R}) \cap W^{m + \lfloor\alpha\rfloor + 3, 1}$,
both left and right Grünwald-type approximations admit the full asymptotic expansion
$$\Delta_{\pm h, p, r}^\alpha f(x) = {}^{RL}D_{x\mp}^\alpha f(x) +
  \sum_{l=p}^m h^l a_l \, {}^{RL}D_{x\mp}^{\alpha+l} f(x) + O(h^{m+1}) \quad (h \to 0^+),$$
with explicit error coefficients $a_l = R_{l+d} = \frac{\alpha}{(l+d)!\,d} \sum_{j=0}^{p+d-1}
(\lambda - j)^{l+d} \beta_j$ for all $p \le l < 2p$ (i.e. $p + d \le l + d < 2p + d$). -/
theorem unified_generator_asymptotic_error_expansion {d p m : ℕ} (hd : 1 ≤ d) (hp : 1 ≤ p)
    (hpm : p ≤ m + 1) {α : ℝ} (hα : 0 < α) (r : ℝ)
    (hR0 : 0 < (unifiedAuxPoly d p (r * d / α)).eval 0)
    (hR_disk : ∀ z : ℂ, ‖z‖ < 1 →
      ((unifiedAuxPoly d p (r * d / α)).map (algebraMap ℝ ℂ)).eval z ≠ 0) :
    let lam := r * d / α
    let β := unifiedBeta d p lam
    let P := unifiedPoly d p lam
    let w := millerWeight (fun j ↦ P.coeff j) (p + d) (α / d) ((P.eval 0) ^ (α / d))
    (∀ j : Fin (p + d), β j = unifiedNumerator d p lam j / unifiedDenominator d p j) ∧
    Summable w ∧
    ∃ a : ℕ → ℝ,
      a 0 = 1 ∧
      (∀ l, 1 ≤ l → l < p → a l = 0) ∧
      (∀ l, p ≤ l → l < 2 * p → a l = unifiedErrorCoeff α d p lam (l + d)) ∧
      ∀ (f : ℝ → ℝ), ContDiff ℝ (m + (⌊α⌋₊ + 1) + 2) f →
        (∀ k ≤ m + (⌊α⌋₊ + 1) + 2, Integrable (iteratedDeriv k f) volume) →
        ∀ x : ℝ,
          ((fun h : ℝ ↦ gtaDiffLeft α h r w f x - leftRLDeriv α f x -
              ∑ l ∈ Finset.Icc p m, h ^ l * a l * leftRLDeriv (α + (l : ℝ)) f x) =O[𝓝[>] 0]
              (fun h : ℝ ↦ h ^ (m + 1))) ∧
          ((fun h : ℝ ↦ gtaDiffRight α h r w f x - rightRLDeriv α f x -
              ∑ l ∈ Finset.Icc p m, h ^ l * a l * rightRLDeriv (α + (l : ℝ)) f x) =O[𝓝[>] 0]
              (fun h : ℝ ↦ h ^ (m + 1))) := by
  intro lam β P w
  obtain ⟨hw, a, ha0, hal, hap, hbnd⟩ :=
    exists_symbol_bound_of_open_disk hd hp hα r hR0 hR_disk
  obtain ⟨C, hC⟩ := hbnd m
  refine ⟨fun _ ↦ unifiedBeta_def d p lam _, hw, a, ha0, hal, hap, fun f hf_cd hf_int x ↦ ?_⟩
  exact ⟨gtaDiffLeft_asymptotic_expansion hα hp hpm hw ha0 hal hC hf_cd hf_int x,
    gtaDiffRight_asymptotic_expansion hα hp hpm hw ha0 hal hC hf_cd hf_int x⟩

end MainTheorems

/-! ### 3. Section 6.2 Fractional Boundary Value Problem and $W_{2,2}(z)$ Analysis -/

section FractionalBvp

/-- Exact zero-extended solution $y(x) = x^{3+\alpha}\mathbf{1}_{[0,\infty)}(x)$ of Example 2
(Eq. (34)). -/
@[expose] noncomputable def example2ExactSol (α x : ℝ) : ℝ :=
  if 0 ≤ x then x ^ (3 + α) else 0

lemma example2ExactSol_def (α x : ℝ) :
    example2ExactSol α x = if 0 ≤ x then x ^ (3 + α) else 0 := rfl

@[simp] lemma example2ExactSol_zero {α : ℝ} (hα : 0 < α) :
    example2ExactSol α 0 = 0 := by
  simp [example2ExactSol, Real.zero_rpow (by linarith : 3 + α ≠ 0)]

@[simp] lemma example2ExactSol_one (α : ℝ) :
    example2ExactSol α 1 = 1 := by
  simp [example2ExactSol]

/-- Exact fractional derivative evaluation for Example 2 (Eq. (34)): for
$1 < \alpha < 2$ and $x > 0$,
${}^{RL}D_{0+}^\alpha(t^{3+\alpha})(x) = \frac{\Gamma(4+\alpha)}{6} x^3$. -/
theorem example2ExactSol_fractional_deriv {α x : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hx : 0 < x) :
    leftRLDeriv α (example2ExactSol α) x = Real.Gamma (4 + α) / 6 * x ^ 3 := by
  have hfl : ⌊α⌋₊ = 1 :=
    (Nat.floor_eq_iff (by linarith)).mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  let c : ℝ := Real.Gamma (4 + α) * Real.Gamma (2 - α) / Real.Gamma 6
  have hint_formula : ∀ y : ℝ, 0 < y →
      (∫ η in Set.Iio y, (y - η) ^ (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α - 1) * example2ExactSol α η) =
        c * y ^ 5 := by
    intro y hy
    have hexp : (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α - 1) = 1 - α := by rw [hfl]; push_cast; ring
    have hbeta := Complex.betaIntegral_scaled ((4 + α : ℝ) : ℂ) ((2 - α : ℝ) : ℂ) hy
    rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simp; linarith) (by simp; linarith)] at hbeta
    have hcast_lhs : (∫ η in (0 : ℝ)..y,
          (η : ℂ) ^ (((4 + α : ℝ) : ℂ) - 1) * ((y : ℂ) - (η : ℂ)) ^ (((2 - α : ℝ) : ℂ) - 1)) =
        (((∫ η in (0 : ℝ)..y, η ^ (3 + α) * (y - η) ^ (1 - α) : ℝ) : ℂ)) := by
      rw [← intervalIntegral.integral_ofReal]
      simp_rw [intervalIntegral.integral_of_le hy.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun η hη ↦ ?_
      have h1 : (((4 + α : ℝ) : ℂ) - 1) = ((3 + α : ℝ) : ℂ) := by push_cast; ring
      have h2 : (((2 - α : ℝ) : ℂ) - 1) = ((1 - α : ℝ) : ℂ) := by push_cast; ring
      rw [h1, h2, ← Complex.ofReal_cpow hη.1.le, ← Complex.ofReal_sub,
        ← Complex.ofReal_cpow (sub_nonneg.mpr hη.2), Complex.ofReal_mul]
    have hcast_rhs : ((y : ℂ) ^ (((4 + α : ℝ) : ℂ) + ((2 - α : ℝ) : ℂ) - 1) *
          (Complex.Gamma ((4 + α : ℝ) : ℂ) * Complex.Gamma ((2 - α : ℝ) : ℂ) /
            Complex.Gamma (((4 + α : ℝ) : ℂ) + ((2 - α : ℝ) : ℂ)))) =
        (((c * y ^ 5 : ℝ) : ℂ)) := by
      have h5 : (((4 + α : ℝ) : ℂ) + ((2 - α : ℝ) : ℂ) - 1) = ((5 : ℕ) : ℂ) := by
        push_cast; ring
      have h6 : (((4 + α : ℝ) : ℂ) + ((2 - α : ℝ) : ℂ)) = ((6 : ℝ) : ℂ) := by
        push_cast; ring
      rw [h5, h6, Complex.cpow_natCast, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
        Complex.Gamma_ofReal]
      dsimp [c]; push_cast; ring
    have hreal_int : (∫ η in (0 : ℝ)..y, η ^ (3 + α) * (y - η) ^ (1 - α)) = c * y ^ 5 := by
      have hceq := hcast_lhs.symm.trans (hbeta.trans hcast_rhs)
      exact_mod_cast hceq
    have hconv : IntervalIntegrable
        (fun t : ℝ ↦ (t : ℂ) ^ (((4 + α : ℝ) : ℂ) - 1) *
          (1 - (t : ℂ)) ^ (((2 - α : ℝ) : ℂ) - 1)) volume 0 1 :=
      Complex.betaIntegral_convergent (by simp; linarith) (by simp; linarith)
    have hconv_real :
        IntegrableOn (fun η : ℝ ↦ η ^ (3 + α) * (y - η) ^ (1 - α)) (Set.Ioc 0 y) := by
      have hsc : IntervalIntegrable
          (fun η : ℝ ↦ (η / y : ℂ) ^ (((4 + α : ℝ) : ℂ) - 1) *
            (1 - (η / y : ℂ)) ^ (((2 - α : ℝ) : ℂ) - 1)) volume 0 y := by
        simpa [div_eq_mul_inv, zero_div, inv_inv, one_div] using hconv.comp_mul_right (c := y⁻¹)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hy.le] at hsc
      have hscale : IntegrableOn
          (fun η : ℝ ↦ y ^ (4 : ℝ) *
            ‖(η / y : ℂ) ^ (((4 + α : ℝ) : ℂ) - 1) *
              (1 - (η / y : ℂ)) ^ (((2 - α : ℝ) : ℂ) - 1)‖) (Set.Ioc 0 y) :=
        hsc.norm.const_mul (y ^ (4 : ℝ))
      refine hscale.congr_fun (fun η hη ↦ ?_) measurableSet_Ioc
      have h1 : (((4 + α : ℝ) : ℂ) - 1) = ((3 + α : ℝ) : ℂ) := by push_cast; ring
      have h2 : (((2 - α : ℝ) : ℂ) - 1) = ((1 - α : ℝ) : ℂ) := by push_cast; ring
      have hdiv_nn : 0 ≤ η / y := div_nonneg hη.1.le hy.le
      have hsub_nn : 0 ≤ 1 - η / y := sub_nonneg.mpr ((div_le_one hy).mpr hη.2)
      dsimp only
      rw [h1, h2, ← Complex.ofReal_div, ← Complex.ofReal_cpow hdiv_nn,
        ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_cpow hsub_nn,
        ← Complex.ofReal_mul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hdiv_nn _)
          (Real.rpow_nonneg hsub_nn _)),
        Real.div_rpow hη.1.le hy.le,
        show 1 - η / y = (y - η) / y by rw [one_sub_div hy.ne'],
        Real.div_rpow (sub_nonneg.mpr hη.2) hy.le]
      have hy4 : y ^ (4 : ℝ) = y ^ (3 + α) * y ^ (1 - α) := by
        rw [← Real.rpow_add hy]; congr 1; ring
      have hy_ne : y ^ (3 + α) * y ^ (1 - α) ≠ 0 :=
        mul_ne_zero (Real.rpow_pos_of_pos hy _).ne' (Real.rpow_pos_of_pos hy _).ne'
      rw [hy4]; field_simp [hy_ne]
    have hiic_eq : Set.Iic y = Set.Iic (0 : ℝ) ∪ Set.Ioc (0 : ℝ) y :=
      (Set.Iic_union_Ioc_eq_Iic hy.le).symm
    have hint_ioc : IntegrableOn
        (fun η : ℝ ↦ (y - η) ^ (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α - 1) * example2ExactSol α η)
        (Set.Ioc 0 y) := by
      refine hconv_real.congr_fun (fun η hη ↦ ?_) measurableSet_Ioc
      rw [hexp, example2ExactSol_def,
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hη.1.le)), mul_comm]
    have hint_iic0 : IntegrableOn
        (fun η : ℝ ↦ (y - η) ^ (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α - 1) * example2ExactSol α η)
        (Set.Iic 0) := by
      rw [Set.Iio_union_right.symm]
      refine IntegrableOn.union ?_ ?_
      · refine integrableOn_zero.congr_fun (fun η hη ↦ ?_) measurableSet_Iio
        simp [example2ExactSol_def, not_le.mpr hη]
      · refine integrableOn_zero.congr_fun (fun η hη ↦ ?_) (measurableSet_singleton (0 : ℝ))
        rw [Set.mem_singleton_iff.mp hη]
        simp [example2ExactSol_def, Real.zero_rpow (by linarith : 3 + α ≠ 0)]
    rw [← MeasureTheory.integral_Iic_eq_integral_Iio, hiic_eq, setIntegral_union
      (Set.disjoint_left.mpr fun η h1 h2 ↦ not_lt.mpr (Set.mem_Iic.mp h1) (Set.mem_Ioc.mp h2).1)
      measurableSet_Ioc hint_iic0 hint_ioc]
    have h0_part : (∫ η in Set.Iic (0 : ℝ),
        (y - η) ^ (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α - 1) * example2ExactSol α η) = 0 := by
      rw [MeasureTheory.integral_Iic_eq_integral_Iio]
      exact setIntegral_eq_zero_of_forall_eq_zero fun η hη ↦ by
        simp [example2ExactSol_def, not_le.mpr hη]
    rw [h0_part, zero_add, ← intervalIntegral.integral_of_le hy.le]
    have hcongr_int : (∫ η in (0 : ℝ)..y,
          (y - η) ^ (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α - 1) * example2ExactSol α η) =
        ∫ η in (0 : ℝ)..y, η ^ (3 + α) * (y - η) ^ (1 - α) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with η hη
      rw [Set.uIoc_of_le hy.le] at hη
      rw [hexp, example2ExactSol_def,
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hη.1.le)), mul_comm]
    rw [hcongr_int, hreal_int]
  rw [leftRLDeriv_def]
  have hev : (fun y ↦ ∫ η in Set.Iio y,
        (y - η) ^ (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α - 1) * example2ExactSol α η) =ᶠ[𝓝 x]
      fun y ↦ c * y ^ 5 := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact hint_formula y hy
  rw [hev.iteratedDeriv_eq, hfl]
  have hd2 : iteratedDeriv 2 (fun y : ℝ ↦ c * y ^ 5) x = 20 * c * x ^ 3 := by
    have h1 : iteratedDeriv 2 (fun y : ℝ ↦ c * y ^ 5) = fun y : ℝ ↦ 20 * c * y ^ 3 := by
      ext y
      simp only [iteratedDeriv_succ, iteratedDeriv_zero]
      have hd_a : deriv (fun u : ℝ ↦ c * u ^ 5) = fun u : ℝ ↦ 5 * c * u ^ 4 := by
        ext u
        rw [deriv_const_mul _ (by fun_prop)]
        have hp5 : deriv (fun v : ℝ ↦ v ^ 5) u = 5 * u ^ 4 := by
          simp
        rw [hp5]; ring
      rw [hd_a, deriv_const_mul _ (by fun_prop)]
      have hp4 : deriv (fun v : ℝ ↦ v ^ 4) y = 4 * y ^ 3 := by
        simp
      rw [hp4]; ring
    rw [h1]
  rw [hd2]
  have hexp_g : (((1 + 1 : ℕ) : ℝ) - α) = 2 - α := by push_cast; ring
  have hg6 : Real.Gamma 6 = 120 := by
    rw [show (6 : ℝ) = ((5 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  have hg2a : Real.Gamma (2 - α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [hexp_g]; dsimp [c]; rw [hg6]
  field_simp [hg2a]; ring

/-- Erratum witness for Example 2, Eq. (34): at $x = 1/2$ and $\alpha = 3/2$, the
printed right-hand side $\frac{\Gamma(4 + x)}{6} x^3 = \frac{\Gamma(9/2)}{48}$ differs from the
true Riemann–Liouville fractional derivative
$\frac{\Gamma(4 + \alpha)}{6} x^3 = \frac{\Gamma(11/2)}{48}$. -/
theorem erratum_example2_gamma_arg :
    let x : ℝ := 1 / 2
    let α : ℝ := 3 / 2
    (Real.Gamma (4 + x) / 6) * x ^ 3 ≠ leftRLDeriv α (example2ExactSol α) x ∧
    leftRLDeriv α (example2ExactSol α) x = Real.Gamma (11 / 2) / 48 := by
  intro x α
  have hrl := example2ExactSol_fractional_deriv (α := α) (x := x) (by norm_num) (by norm_num)
    (by norm_num)
  have hrl_val : leftRLDeriv α (example2ExactSol α) x = Real.Gamma (11 / 2) / 48 := by
    rw [hrl]; dsimp [x, α]
    rw [show (4 : ℝ) + 3 / 2 = 11 / 2 by norm_num]; ring
  refine ⟨?_, hrl_val⟩
  rw [hrl_val]; dsimp [x]
  rw [show (4 : ℝ) + 1 / 2 = 9 / 2 by norm_num,
    show (11 / 2 : ℝ) = (9 / 2) + 1 by norm_num,
    Real.Gamma_add_one (by norm_num : (9 / 2 : ℝ) ≠ 0)]
  have hg_pos : 0 < Real.Gamma (9 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  intro heq; linarith

/-- Exact factorization of the $d = 2, p = 2$ base polynomial $P_{2,2}(z) = (1 - z)^2
((2 - \lambda) + (-1 + \lambda) z)$ (Section 6.2). -/
theorem unifiedPoly_two_two_factor {K : Type*} [Field K] [CharZero K] (lam : K) :
    unifiedPoly 2 2 lam =
      (1 - Polynomial.X) ^ 2 * (Polynomial.C (2 - lam) + Polynomial.C (-1 + lam) * Polynomial.X) ∧
    unifiedAuxPoly 2 2 lam =
      Polynomial.C (2 - lam) + Polynomial.C (-1 + lam) * Polynomial.X := by
  have hβ : unifiedBeta 2 2 lam = ![2 - lam, -5 + 3 * lam, 4 - 3 * lam, -1 + lam] := by
    symm; ext j; revert j
    rw [← forall_sum_shiftedNodes_pow_mul_eq_iff (d := 2) (p := 2) (by decide) lam]
    intro k; rw [Fin.sum_univ_four]; fin_cases k <;> norm_num [Nat.factorial] <;> ring
  have hP : unifiedPoly 2 2 lam =
      (1 - Polynomial.X) ^ 2 *
        (Polynomial.C (2 - lam) + Polynomial.C (-1 + lam) * Polynomial.X) := by
    rw [unifiedPoly_def, hβ, Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, mul_one, Nat.one_mod,
      pow_one, Nat.mod_succ, map_add, map_sub, map_mul, map_neg, map_ofNat, map_one]
    ring
  have hR : unifiedAuxPoly 2 2 lam =
      Polynomial.C (2 - lam) + Polynomial.C (-1 + lam) * Polynomial.X := by
    have hfac :=
      unifiedPoly_eq_one_sub_X_pow_mul_unifiedAuxPoly (K := K) (d := 2) (p := 2) (by decide) lam
    rw [hP] at hfac
    exact mul_left_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr (fun h1 ↦ by
      have h0 := congr_arg (Polynomial.eval 0) h1; simp at h0))) hfac.symm
  exact ⟨hP, hR⟩

/-- Exact convergence threshold for the $W_{2,2}(z)$ generator series (Section 6.2): for $r > 0$
and $\alpha > 0$ with $\lambda = 2r / \alpha$, the conditions
$\beta_0 = 2 - \lambda > 0$ and $|\beta_3 / \beta_0| = |(-1 + \lambda) / (2 - \lambda)| < 1$ hold
if and only if $\alpha > 4r / 3$. -/
theorem w22_convergence_threshold {r α : ℝ} (hr : 0 < r) (hα : 0 < α) :
    let lam := 2 * r / α
    (|(-1 + lam) / (2 - lam)| < 1 ∧ 0 < 2 - lam) ↔ 4 * r / 3 < α := by
  intro lam
  constructor
  · rintro ⟨habs, hpos⟩
    rw [abs_div, abs_of_pos hpos, div_lt_one hpos, abs_lt] at habs
    have hlam : 2 * lam < 3 := by linarith [habs.2]
    have h4r : 4 * r / α < 3 := by
      have : 4 * r / α = 2 * lam := by dsimp [lam]; ring
      linarith
    rw [div_lt_iff₀ hα] at h4r; linarith
  · intro hα_gt
    have hlam : lam < 3 / 2 := by
      dsimp [lam]; rw [div_lt_iff₀ hα]; linarith
    have hlam_pos : 0 < lam := by dsimp [lam]; positivity
    have hpos : 0 < 2 - lam := by linarith
    refine ⟨?_, hpos⟩
    rw [abs_div, abs_of_pos hpos, div_lt_one hpos, abs_lt]
    exact ⟨by linarith, by linarith⟩

/-- For $r > 0$ and $\alpha > 4r / 3$, the auxiliary linear polynomial
`unifiedAuxPoly 2 2 (2 * r / α)` is root-stable on the closed unit disk. -/
theorem w22_isUnitDiskRootStable {r α : ℝ} (hr : 0 < r) (hα : 4 * r / 3 < α) :
    IsUnitDiskRootStable (unifiedAuxPoly 2 2 (2 * r / α)) := by
  have hα_pos : 0 < α := by linarith [show 0 < 4 * r / 3 by positivity]
  obtain ⟨habs, hpos⟩ := (w22_convergence_threshold hr hα_pos).mpr hα
  rw [isUnitDiskRootStable_def, (unifiedPoly_two_two_factor (2 * r / α)).2]
  refine ⟨by simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, mul_zero, add_zero]; exact hpos,
    fun z hz hroot ↦ ?_⟩
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
    eval_add, eval_mul, eval_C, eval_X] at hroot
  have h_eq : ((2 - 2 * r / α : ℝ) : ℂ) = -(((-1 + 2 * r / α : ℝ) : ℂ) * z) :=
    eq_neg_of_add_eq_zero_left hroot
  have hnorm := congr_arg norm h_eq
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, norm_neg, norm_mul,
    Complex.norm_real, Real.norm_eq_abs] at hnorm
  have hle : 1 ≤ |(-1 + 2 * r / α) / (2 - 2 * r / α)| := by
    rw [abs_div, abs_of_pos hpos, one_le_div hpos, hnorm]
    exact mul_le_of_le_one_right (abs_nonneg _) hz
  linarith

/-- For $r > 0$ and $\alpha > 4r / 3$, the $W_{2,2}(z)$ J. C. P. Miller weights are summable
and approximate left and right Riemann–Liouville derivatives of order $\alpha$ to second order. -/
theorem w22_millerWeight_summable_and_order_two {r α : ℝ} (hr : 0 < r) (hα : 4 * r / 3 < α) :
    let P := unifiedPoly 2 2 (2 * r / α)
    let w := millerWeight (fun j ↦ P.coeff j) 4 (α / 2) ((P.eval 0) ^ (α / 2))
    Summable w ∧
    (∀ (f : ℝ → ℝ), ContDiff ℝ (1 + (⌊α⌋₊ + 1) + 2) f →
      (∀ k ≤ 1 + (⌊α⌋₊ + 1) + 2, Integrable (iteratedDeriv k f) volume) →
      ∀ x : ℝ, ApproximatesLeftOrderAt α r 2 w f x) ∧
    (∀ (f : ℝ → ℝ), ContDiff ℝ (1 + (⌊α⌋₊ + 1) + 2) f →
      (∀ k ≤ 1 + (⌊α⌋₊ + 1) + 2, Integrable (iteratedDeriv k f) volume) →
      ∀ x : ℝ, ApproximatesRightOrderAt α r 2 w f x) := by
  intro P w
  have hα_pos : 0 < α := by linarith [show 0 < 4 * r / 3 by positivity]
  obtain ⟨hR0, hR_disk⟩ := (isUnitDiskRootStable_def _).mp (w22_isUnitDiskRootStable hr hα)
  have hlam_eq : r * (2 : ℕ) / α = 2 * r / α := by push_cast; ring
  have hthm := unified_generator_asymptotic_error_expansion (d := 2) (p := 2) (m := 1)
    (by decide) (by decide) (by decide) hα_pos r
    (by rw [hlam_eq]; exact hR0) (fun z hz ↦ by rw [hlam_eq]; exact hR_disk z hz.le)
  have hw_eq : w = millerWeight (fun j ↦ (unifiedPoly 2 2 (r * (2 : ℕ) / α)).coeff j)
      (2 + 2) (α / (2 : ℕ))
      (((unifiedPoly 2 2 (r * (2 : ℕ) / α)).eval 0) ^ (α / (2 : ℕ))) := by
    dsimp [w, P]
    rw [show (2 : ℝ) * r / α = r * (2 : ℕ) / α by push_cast; ring]
    norm_num
  obtain ⟨_, hw_sum, a, ha0, _, _, hexp⟩ := hthm
  rw [← hw_eq] at hw_sum hexp
  refine ⟨hw_sum, fun f hf_cd hf_int x ↦ ?_, fun f hf_cd hf_int x ↦ ?_⟩
  · have h1 := (hexp f hf_cd hf_int x).1
    simp only [Finset.Icc_eq_empty (by decide : ¬ (2 : ℕ) ≤ 1), Finset.sum_empty, sub_zero] at h1
    rw [approximatesLeftOrderAt_def]
    simpa [Nat.reduceAdd] using h1
  · have h1 := (hexp f hf_cd hf_int x).2
    simp only [Finset.Icc_eq_empty (by decide : ¬ (2 : ℕ) ≤ 1), Finset.sum_empty, sub_zero] at h1
    rw [approximatesRightOrderAt_def]
    simpa [Nat.reduceAdd] using h1

/-- Instability below the threshold (Table 8, Section 6.2): when
$r < \alpha < 4r / 3$ (hence $r > 0$), the auxiliary polynomial `unifiedAuxPoly 2 2 (2 * r / α)`
has a real root $z_0 = -(2 - \lambda)/(-1 + \lambda)$ strictly inside the open unit disk
($\|z_0\| < 1$). -/
theorem w22_aux_root_inside_unit_disk_of_lt_four_thirds {r α : ℝ} (hα_lo : r < α)
    (hα_hi : α < 4 * r / 3) :
    ∃ z₀ : ℂ, ‖z₀‖ < 1 ∧
      ((unifiedAuxPoly 2 2 (2 * r / α)).map (algebraMap ℝ ℂ)).eval z₀ = 0 ∧
      ¬ IsUnitDiskRootStable (unifiedAuxPoly 2 2 (2 * r / α)) := by
  have hα_pos : 0 < α := by linarith
  let lam := 2 * r / α
  have hlam_lo : 3 / 2 < lam := by dsimp [lam]; rw [lt_div_iff₀ hα_pos]; linarith
  have hlam_hi : lam < 2 := by dsimp [lam]; rw [div_lt_iff₀ hα_pos]; linarith
  have hnum_pos : 0 < 2 - lam := by linarith
  have hden_pos : 0 < -1 + lam := by linarith
  let z₀ : ℂ := ((-((2 - lam) / (-1 + lam)) : ℝ) : ℂ)
  have hz₀_norm : ‖z₀‖ < 1 := by
    dsimp [z₀]; rw [Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_pos (div_pos hnum_pos hden_pos), div_lt_one hden_pos]
    linarith
  have heval0 : ((unifiedAuxPoly 2 2 lam).map (algebraMap ℝ ℂ)).eval z₀ = 0 := by
    rw [(unifiedPoly_two_two_factor lam).2]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      eval_add, eval_mul, eval_C, eval_X, z₀]
    push_cast
    have hden_ne : (-1 + (lam : ℂ)) ≠ 0 := by exact_mod_cast hden_pos.ne'
    field_simp [hden_ne]; dsimp [lam]; ring
  refine ⟨z₀, hz₀_norm, heval0, fun hstab ↦ ?_⟩
  rw [isUnitDiskRootStable_def] at hstab
  exact hstab.2 z₀ hz₀_norm.le heval0

/-- Concrete Table 8 regime check: at $r = 1$, $\alpha = 1.33 = 133/100$
lies below $4/3$ so `unifiedAuxPoly 2 2 (2 * 1 / (133 / 100))` has a root inside the open unit
disk, whereas $\alpha = 1.34 = 134/100$ and $\alpha = 1.6 = 16/10$ lie above $4/3$ and satisfy
`IsUnitDiskRootStable`. -/
theorem w22_alpha_133_root_inside_unit_disk :
    ¬ IsUnitDiskRootStable (unifiedAuxPoly 2 2 (2 * (1 : ℝ) / (133 / 100))) ∧
    IsUnitDiskRootStable (unifiedAuxPoly 2 2 (2 * (1 : ℝ) / (134 / 100))) ∧
    IsUnitDiskRootStable (unifiedAuxPoly 2 2 (2 * (1 : ℝ) / (16 / 10))) := by
  obtain ⟨_, _, _, h133⟩ := w22_aux_root_inside_unit_disk_of_lt_four_thirds (r := 1)
    (α := 133 / 100) (by norm_num) (by norm_num)
  exact ⟨h133,
    w22_isUnitDiskRootStable (r := 1) (α := 134 / 100) (by norm_num) (by norm_num),
    w22_isUnitDiskRootStable (r := 1) (α := 16 / 10) (by norm_num) (by norm_num)⟩

/-- Full $(N + 1) \times (N + 1)$ shifted Grünwald-type discretization matrix $B_{i, j} =
h^{-\alpha} w_{i + 1 - j}$ ($j \le i + 1$, else $0$) for the fractional BVP system $BY = F$
(`r = 1`, Example 2, Section 6.2). -/
@[expose] noncomputable def fracBvpMatrix (w : ℕ → ℝ) (α h : ℝ) (N : ℕ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  fun i j ↦ if (j : ℕ) ≤ (i : ℕ) + 1 then h ^ (-α) * w ((i : ℕ) + 1 - (j : ℕ)) else 0

lemma fracBvpMatrix_def (w : ℕ → ℝ) (α h : ℝ) (N : ℕ) (i j : Fin (N + 1)) :
    fracBvpMatrix w α h N i j =
      if (j : ℕ) ≤ (i : ℕ) + 1 then h ^ (-α) * w ((i : ℕ) + 1 - (j : ℕ)) else 0 := rfl

/-- Interior $(N - 1) \times (N - 1)$ system matrix obtained after imposing homogeneous/Dirichlet
boundary values $Y_0, Y_N$ (Example 2, Section 6.2). -/
@[expose] noncomputable def fracBvpInteriorMatrix (w : ℕ → ℝ) (α h : ℝ) (N : ℕ) :
    Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  fun i j ↦ fracBvpMatrix w α h N ⟨(i : ℕ) + 1, by omega⟩ ⟨(j : ℕ) + 1, by omega⟩

lemma fracBvpInteriorMatrix_def (w : ℕ → ℝ) (α h : ℝ) (N : ℕ) (i j : Fin (N - 1)) :
    fracBvpInteriorMatrix w α h N i j =
      fracBvpMatrix w α h N ⟨(i : ℕ) + 1, by omega⟩ ⟨(j : ℕ) + 1, by omega⟩ := rfl

/-- Upper-Hessenberg zero structure: `fracBvpMatrix w α h N i j = 0` whenever `i + 1 < j`. -/
theorem fracBvpMatrix_eq_zero_of_lt (w : ℕ → ℝ) (α h : ℝ) (N : ℕ) {i j : Fin (N + 1)}
    (hij : (i : ℕ) + 1 < (j : ℕ)) :
    fracBvpMatrix w α h N i j = 0 := by
  simp [fracBvpMatrix, not_le.mpr hij]

/-- Exact action of `fracBvpMatrix` on nodal grid values $Y_j = y(j h)$ for any function $y$
vanishing on $(-\infty, 0)$, matching the shifted Grünwald-type operator `gtaDiffLeft α h 1 w y`
at interior grid points $x_i = i h$ for grid spacing $h > 0$. -/
theorem fracBvpMatrix_mulVec_eq {w : ℕ → ℝ} {α h : ℝ} (hh : 0 < h) {N : ℕ}
    {y : ℝ → ℝ} (hy_neg : ∀ t : ℝ, t < 0 → y t = 0)
    (i : Fin (N + 1)) (hi : (i : ℕ) < N) :
    (fracBvpMatrix w α h N *ᵥ fun j : Fin (N + 1) ↦ y ((j : ℕ) * h)) i =
      gtaDiffLeft α h 1 w y ((i : ℕ) * h) := by
  rw [Matrix.mulVec, dotProduct, gtaDiffLeft_def]
  have htsum : (∑' k : ℕ, w k * y ((i : ℕ) * h - ((k : ℝ) - 1) * h)) =
      ∑ k ∈ Finset.range ((i : ℕ) + 2), w k * y ((i : ℕ) * h - ((k : ℝ) - 1) * h) := by
    refine tsum_eq_sum fun k hk ↦ ?_
    have hk_ge : (i : ℕ) + 2 ≤ k := not_lt.mp (Finset.mem_range.not.mp hk)
    have harg_neg : (i : ℕ) * h - ((k : ℝ) - 1) * h < 0 := by
      have hk_cast : ((i : ℕ) : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast hk_ge
      nlinarith
    simp [hy_neg _ harg_neg]
  rw [htsum]
  simp_rw [fracBvpMatrix_def, ite_mul, zero_mul, mul_assoc]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.mul_sum]
  congr 1
  refine Finset.sum_bij (fun j _ ↦ (i : ℕ) + 1 - (j : ℕ))
    (fun j hj ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega))
    (fun j₁ hj₁ j₂ hj₂ heq ↦ by
      have h1 := (Finset.mem_filter.mp hj₁).2
      have h2 := (Finset.mem_filter.mp hj₂).2
      ext; omega)
    (fun k hk ↦ by
      have hk_lt := Finset.mem_range.mp hk
      refine ⟨⟨(i : ℕ) + 1 - k, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩)
    (fun j hj ↦ by
      have hj_le := (Finset.mem_filter.mp hj).2
      have harg : (((i : ℕ) + 1 - (j : ℕ) : ℕ) : ℝ) = ((i : ℕ) : ℝ) + 1 - (j : ℕ) := by
        rw [Nat.cast_sub hj_le]; push_cast; ring
      rw [harg]; congr 2; ring)

end FractionalBvp

end Papers.arxiv_2105_12997
