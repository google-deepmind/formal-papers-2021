module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Giang T. Nguyen, Oscar Peralta, "Wong--Zakai approximations with convergence rate for stochastic
differential equations with regime switching", arXiv:2101.03250, https://arxiv.org/abs/2101.03250.
Original paper copyright (c) 2021 Giang T. Nguyen and Oscar Peralta, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Analysis.SpecialFunctions.LambertW

/-!
# Lambert $W$ Rate-Function Inversion and Asymptotic Estimates

This module formalizes Appendix Section 7.2 and the Lambert $W$ rate-inversion asymptotics from
Section 4.2 of Giang T. Nguyen and Oscar Peralta, *Wong--Zakai approximations with convergence
rate for stochastic differential equations with regime switching* (`arXiv:2101.03250`).

For any real parameter $\gamma \in \mathbb{R}$ and rate exponent $q > 0$ (generalizing the
assumption $\gamma > 0$ in the appendix), the rate function
$$f_{\gamma, q}(x) = \exp\!\left(\frac{x (\log x - \gamma)}{q}\right)$$
is strictly increasing and bijective from $[e^\gamma, \infty)$ onto $[1, \infty)$, with explicit
inverse
$$f_{\gamma, q}^{-1}(y) = e^\gamma \exp\!\big(W_0(q e^{-\gamma} \log y)\big)$$
expressed in terms of the principal branch `Real.lambertW` ($W_0$) of the Lambert $W$ function.
We also establish the asymptotic behavior of the cutoff schedule
$A_\lambda = f_{\gamma, q}^{-1}(\lambda)$ as $\lambda \to \infty$, together with both real-valued
and integer-ceiling tail and growth bounds needed in the strong convergence rate proof for
regime-switching Wong--Zakai approximations.

## Main declarations

* `lambertRateFun`, `lambertRateFun_def`, `lambertRateFun_apply`: the rate function
  $f_{\gamma, q}(x) = \exp(x (\log x - \gamma) / q)$.
* `lambertRateInv`, `lambertRateInv_def`, `lambertRateInv_apply`: the inverse rate function
  $f_{\gamma, q}^{-1}(y) = e^\gamma \exp(W_0(q e^{-\gamma} \log y))$.
* `lambertRateFun_exp`, `lambertRateInv_one`, `strictMonoOn_lambertRateFun`,
  `tendsto_lambertRateFun_atTop`, `mapsTo_lambertRateFun`, `mapsTo_lambertRateInv`,
  `exp_le_lambertRateInv`, `lambertRateInv_pos`, `strictMonoOn_lambertRateInv`: boundary values,
  strict monotonicity, unbounded growth, and domain/codomain mapping properties.
* `lambertRateFun_lambertRateInv`, `lambertRateInv_lambertRateFun`, `bijOn_lambertRateFun`,
  `lambertRateEquiv`, `lambertRateEquiv_apply`, `lambertRateEquiv_symm_apply`: left/right inverse
  identities and bundled bijection $[e^\gamma, \infty) \simeq [1, \infty)$.
* `lambertRateInv_eq_div_lambertW`, `tendsto_lambertRateInv_atTop`,
  `tendsto_lambertRateInv_div_log_zero`, `isEquivalent_lambertRateInv`: quotient representation,
  divergence to $+\infty$, sublogarithmic growth $A_\lambda / \log \lambda \to 0$, and asymptotic
  equivalence $A_\lambda \sim q \log \lambda / \log(q e^{-\gamma} \log \lambda)$.
* `tendsto_rpow_lambertRateInv_mul_rpow_neg_zero`,
  `tendsto_pow_ceil_lambertRateInv_mul_rpow_neg_zero`,
  `eventually_rpow_lambertRateInv_mul_rpow_neg_le_one`,
  `eventually_pow_ceil_lambertRateInv_mul_rpow_neg_le_one`,
  `exp_neg_lambertRateInv_eq_rpow_neg`, `exp_neg_ceil_lambertRateInv_le_rpow_neg`:
  geometric-factor damping limits $K_3^{A_\lambda} \lambda^{-\varepsilon} \to 0$ and
  $K_3^{\lceil A_\lambda \rceil} \lambda^{-\varepsilon} \to 0$, eventual unit bounds, and
  exact/ceiling super-polynomial tail identities
  $\exp(-A_\lambda (\log A_\lambda - \gamma)) = \lambda^{-q}$.

## Source correspondence

* `On_Wong_Zakai_approximations_for_MMSDE.tex` (`arXiv:2101.03250`):
  - Section 7.2, Lemma 7.2 (Eqs. (7.9) and (7.10)): `lambertRateFun`, `lambertRateInv`,
    `strictMonoOn_lambertRateFun`,
    `tendsto_lambertRateFun_atTop`, `mapsTo_lambertRateFun`, `mapsTo_lambertRateInv`,
    `lambertRateFun_lambertRateInv`, `lambertRateInv_lambertRateFun`, `bijOn_lambertRateFun`,
    `lambertRateEquiv`.
  - Section 4.2, proof of Theorem 4.6 (Eqs. (4.13), (4.15), (4.16)):
    `lambertRateInv_eq_div_lambertW`,
    `tendsto_lambertRateInv_atTop`, `tendsto_lambertRateInv_div_log_zero`,
    `isEquivalent_lambertRateInv`, `tendsto_rpow_lambertRateInv_mul_rpow_neg_zero`,
    `tendsto_pow_ceil_lambertRateInv_mul_rpow_neg_zero`,
    `eventually_rpow_lambertRateInv_mul_rpow_neg_le_one`,
    `eventually_pow_ceil_lambertRateInv_mul_rpow_neg_le_one`,
    `exp_neg_lambertRateInv_eq_rpow_neg`, `exp_neg_ceil_lambertRateInv_le_rpow_neg`.

## Formalization notes

None.
-/

public section

open Asymptotics Filter Set
open scoped Asymptotics Topology

namespace Papers.arxiv_2101_03250

/-! ### Rate function and Lambert $W$ inverse -/

/-- The exponential-logarithmic rate function
$f_{\gamma, q}(x) = \exp(x (\log x - \gamma) / q)$ for $\gamma, q, x \in \mathbb{R}$. -/
noncomputable def lambertRateFun (γ q x : ℝ) : ℝ :=
  Real.exp (x * (Real.log x - γ) / q)

/-- Function-level definitional unfolding of `lambertRateFun`. -/
theorem lambertRateFun_def (γ q : ℝ) :
    lambertRateFun γ q = fun x ↦ Real.exp (x * (Real.log x - γ) / q) := by
  rfl

@[simp, grind =]
theorem lambertRateFun_apply (γ q x : ℝ) :
    lambertRateFun γ q x = Real.exp (x * (Real.log x - γ) / q) := by
  rfl

/-- The Lambert $W$ inverse rate function
$f_{\gamma, q}^{-1}(y) = e^\gamma \exp(W_0(q e^{-\gamma} \log y))$ for
$\gamma, q, y \in \mathbb{R}$. -/
noncomputable def lambertRateInv (γ q y : ℝ) : ℝ :=
  Real.exp γ * Real.exp (Real.lambertW (q * Real.exp (-γ) * Real.log y))

/-- Function-level definitional unfolding of `lambertRateInv`. -/
theorem lambertRateInv_def (γ q : ℝ) :
    lambertRateInv γ q =
      fun y ↦ Real.exp γ * Real.exp (Real.lambertW (q * Real.exp (-γ) * Real.log y)) := by
  rfl

@[simp, grind =]
theorem lambertRateInv_apply (γ q y : ℝ) :
    lambertRateInv γ q y =
      Real.exp γ * Real.exp (Real.lambertW (q * Real.exp (-γ) * Real.log y)) := by
  rfl

/-- At the left endpoint $x = e^\gamma$, the rate function takes the value $1$. -/
theorem lambertRateFun_exp (γ q : ℝ) : lambertRateFun γ q (Real.exp γ) = 1 := by
  simp [Real.log_exp]

/-- At the left endpoint $y = 1$, the inverse rate function takes the value $e^\gamma$. -/
theorem lambertRateInv_one (γ q : ℝ) : lambertRateInv γ q 1 = Real.exp γ := by
  simp

private lemma strictMonoOn_mul_log_sub (γ : ℝ) :
    StrictMonoOn (fun x : ℝ ↦ x * (Real.log x - γ)) (Set.Ici (Real.exp γ)) := by
  intro x hx y hy hxy
  have hx_pos : 0 < x := (Real.exp_pos γ).trans_le hx
  have hy_pos : 0 < y := hx_pos.trans hxy
  have hlogx_ge : γ ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos γ) hx
  have hsub_nonneg : 0 ≤ Real.log x - γ := sub_nonneg.mpr hlogx_ge
  have hsub_lt : Real.log x - γ < Real.log y - γ :=
    sub_lt_sub_right (Real.log_lt_log hx_pos hxy) γ
  calc x * (Real.log x - γ)
      ≤ y * (Real.log x - γ) := mul_le_mul_of_nonneg_right hxy.le hsub_nonneg
    _ < y * (Real.log y - γ) := mul_lt_mul_of_pos_left hsub_lt hy_pos

/-- For every $\gamma \in \mathbb{R}$ and $q > 0$, `lambertRateFun γ q` is strictly increasing on
$[e^\gamma, \infty)$. -/
theorem strictMonoOn_lambertRateFun {γ q : ℝ} (hq : 0 < q) :
    StrictMonoOn (lambertRateFun γ q) (Set.Ici (Real.exp γ)) := by
  intro x hx y hy hxy
  rw [lambertRateFun_apply, lambertRateFun_apply]
  exact Real.exp_lt_exp.mpr
    (div_lt_div_of_pos_right (strictMonoOn_mul_log_sub γ hx hy hxy) hq)

/-- For every $\gamma \in \mathbb{R}$ and $q > 0$, $f_{\gamma, q}(x) \to +\infty$ as
$x \to +\infty$. -/
theorem tendsto_lambertRateFun_atTop {γ q : ℝ} (hq : 0 < q) :
    Filter.Tendsto (lambertRateFun γ q) Filter.atTop Filter.atTop := by
  have hsub : Filter.Tendsto (fun x : ℝ ↦ Real.log x - γ) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.atTop_add tendsto_const_nhds
  have hmul : Filter.Tendsto (fun x : ℝ ↦ x * (Real.log x - γ)) Filter.atTop Filter.atTop :=
    tendsto_id.atTop_mul_atTop₀ hsub
  have hdiv : Filter.Tendsto (fun x : ℝ ↦ x * (Real.log x - γ) / q) Filter.atTop Filter.atTop :=
    hmul.atTop_div_const hq
  rw [lambertRateFun_def]
  exact Real.tendsto_exp_atTop.comp hdiv

/-- For every $\gamma \in \mathbb{R}$ and $q > 0$, `lambertRateFun γ q` maps $[e^\gamma, \infty)$
into $[1, \infty)$. -/
theorem mapsTo_lambertRateFun {γ q : ℝ} (hq : 0 < q) :
    Set.MapsTo (lambertRateFun γ q) (Set.Ici (Real.exp γ)) (Set.Ici 1) := by
  intro x hx
  rw [Set.mem_Ici, ← lambertRateFun_exp γ q]
  exact (strictMonoOn_lambertRateFun hq).monotoneOn Set.self_mem_Ici hx hx

/-- For every $\gamma \in \mathbb{R}$ and $q > 0$, `lambertRateInv γ q` maps $[1, \infty)$ into
$[e^\gamma, \infty)$. -/
theorem mapsTo_lambertRateInv {γ q : ℝ} (hq : 0 < q) :
    Set.MapsTo (lambertRateInv γ q) (Set.Ici 1) (Set.Ici (Real.exp γ)) := by
  intro y hy
  have hlog : 0 ≤ Real.log y := Real.log_nonneg hy
  have hz : 0 ≤ q * Real.exp (-γ) * Real.log y := by positivity
  have hW : 0 ≤ Real.lambertW (q * Real.exp (-γ) * Real.log y) := Real.lambertW_nonneg hz
  rw [Set.mem_Ici, lambertRateInv_apply]
  exact le_mul_of_one_le_right (Real.exp_pos γ).le (Real.one_le_exp hW)

/-- Pointwise lower bound $e^\gamma \le f_{\gamma, q}^{-1}(y)$ for $q > 0$ and $y \ge 1$. -/
theorem exp_le_lambertRateInv {γ q y : ℝ} (hq : 0 < q) (hy : 1 ≤ y) :
    Real.exp γ ≤ lambertRateInv γ q y :=
  mapsTo_lambertRateInv hq hy

/-- Positivity $0 < f_{\gamma, q}^{-1}(y)$ for $q > 0$ and $y \ge 1$. -/
theorem lambertRateInv_pos {γ q y : ℝ} (hq : 0 < q) (hy : 1 ≤ y) :
    0 < lambertRateInv γ q y :=
  (Real.exp_pos γ).trans_le (exp_le_lambertRateInv hq hy)

/-- For every $\gamma \in \mathbb{R}$ and $q > 0$, `lambertRateInv γ q` is strictly increasing on
$[1, \infty)$. -/
theorem strictMonoOn_lambertRateInv {γ q : ℝ} (hq : 0 < q) :
    StrictMonoOn (lambertRateInv γ q) (Set.Ici 1) := by
  intro y₁ hy₁ y₂ hy₂ hy
  have hy₁_pos : 0 < y₁ := zero_lt_one.trans_le hy₁
  have hc_pos : 0 < q * Real.exp (-γ) := mul_pos hq (Real.exp_pos (-γ))
  have hz₁ : 0 ≤ q * Real.exp (-γ) * Real.log y₁ :=
    mul_nonneg hc_pos.le (Real.log_nonneg hy₁)
  have hz_lt : q * Real.exp (-γ) * Real.log y₁ < q * Real.exp (-γ) * Real.log y₂ :=
    mul_lt_mul_of_pos_left (Real.log_lt_log hy₁_pos hy) hc_pos
  have hneg : -Real.exp (-1) < 0 := neg_lt_zero.mpr (Real.exp_pos (-1))
  have hW_lt :
      Real.lambertW (q * Real.exp (-γ) * Real.log y₁) <
        Real.lambertW (q * Real.exp (-γ) * Real.log y₂) :=
    Real.lambertW_strictMonoOn (hneg.le.trans hz₁) (hneg.le.trans (hz₁.trans hz_lt.le)) hz_lt
  rw [lambertRateInv_apply, lambertRateInv_apply]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hW_lt) (Real.exp_pos γ)

/-- Right-inverse identity: for $q > 0$ and $y \ge 1$,
$f_{\gamma, q}(f_{\gamma, q}^{-1}(y)) = y$. -/
theorem lambertRateFun_lambertRateInv {γ q y : ℝ} (hq : 0 < q) (hy : 1 ≤ y) :
    lambertRateFun γ q (lambertRateInv γ q y) = y := by
  have hy_pos : 0 < y := zero_lt_one.trans_le hy
  set z : ℝ := q * Real.exp (-γ) * Real.log y
  set w : ℝ := Real.lambertW z
  have hz_nonneg : 0 ≤ z := by
    have hlog : 0 ≤ Real.log y := Real.log_nonneg hy
    positivity
  have hz_ge : -Real.exp (-1) ≤ z := (neg_lt_zero.mpr (Real.exp_pos (-1))).le.trans hz_nonneg
  have hw_exp : w * Real.exp w = z := Real.lambertW_mul_exp hz_ge
  have hinv_eq : lambertRateInv γ q y = Real.exp (γ + w) := by
    rw [lambertRateInv_apply, ← Real.exp_add]
  have hnum :
      lambertRateInv γ q y * (Real.log (lambertRateInv γ q y) - γ) = q * Real.log y := by
    rw [hinv_eq, Real.log_exp, add_sub_cancel_left, Real.exp_add]
    calc Real.exp γ * Real.exp w * w
        = Real.exp γ * (w * Real.exp w) := by ring
      _ = Real.exp γ * (q * Real.exp (-γ) * Real.log y) := by rw [hw_exp]
      _ = (Real.exp γ * Real.exp (-γ)) * (q * Real.log y) := by ring
      _ = q * Real.log y := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  rw [lambertRateFun_apply, hnum, mul_div_cancel_left₀ _ hq.ne', Real.exp_log hy_pos]

/-- Left-inverse identity: for $q > 0$ and $x \ge e^\gamma$,
$f_{\gamma, q}^{-1}(f_{\gamma, q}(x)) = x$. -/
theorem lambertRateInv_lambertRateFun {γ q x : ℝ} (hq : 0 < q) (hx : Real.exp γ ≤ x) :
    lambertRateInv γ q (lambertRateFun γ q x) = x := by
  have hx_pos : 0 < x := (Real.exp_pos γ).trans_le hx
  set w : ℝ := Real.log x - γ
  have hw_nonneg : 0 ≤ w := by
    have hlog : γ ≤ Real.log x := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos γ) hx
    exact sub_nonneg.mpr hlog
  have hw_ge : -1 ≤ w := by linarith
  have hexp_w : Real.exp w = x * Real.exp (-γ) := by
    rw [show w = Real.log x + (-γ) by ring, Real.exp_add, Real.exp_log hx_pos]
  have harg :
      q * Real.exp (-γ) * Real.log (lambertRateFun γ q x) = w * Real.exp w := by
    rw [lambertRateFun_apply, Real.log_exp, hexp_w]
    field_simp [hq.ne']
    rfl
  rw [lambertRateInv_apply, harg, Real.lambertW_mul_exp_self hw_ge, hexp_w]
  calc Real.exp γ * (x * Real.exp (-γ))
      = x * (Real.exp γ * Real.exp (-γ)) := by ring
    _ = x := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- For every $\gamma \in \mathbb{R}$ and $q > 0$, `lambertRateFun γ q` is a bijection from
$[e^\gamma, \infty)$ onto $[1, \infty)$. -/
theorem bijOn_lambertRateFun {γ q : ℝ} (hq : 0 < q) :
    Set.BijOn (lambertRateFun γ q) (Set.Ici (Real.exp γ)) (Set.Ici 1) :=
  ⟨mapsTo_lambertRateFun hq, (strictMonoOn_lambertRateFun hq).injOn,
    fun y hy ↦ ⟨lambertRateInv γ q y, mapsTo_lambertRateInv hq hy,
      lambertRateFun_lambertRateInv hq hy⟩⟩

/-- Bundled bijection between $[e^\gamma, \infty)$ and $[1, \infty)$ induced by
`lambertRateFun γ q` and its explicit inverse `lambertRateInv γ q` for $q > 0$. -/
noncomputable def lambertRateEquiv {γ q : ℝ} (hq : 0 < q) :
    Set.Ici (Real.exp γ) ≃ Set.Ici (1 : ℝ) where
  toFun x := ⟨lambertRateFun γ q x.1, mapsTo_lambertRateFun hq x.2⟩
  invFun y := ⟨lambertRateInv γ q y.1, mapsTo_lambertRateInv hq y.2⟩
  left_inv x := Subtype.ext (lambertRateInv_lambertRateFun hq x.2)
  right_inv y := Subtype.ext (lambertRateFun_lambertRateInv hq y.2)

@[simp, grind =]
theorem lambertRateEquiv_apply {γ q : ℝ} (hq : 0 < q) (x : Set.Ici (Real.exp γ)) :
    (lambertRateEquiv hq x : ℝ) = lambertRateFun γ q x := by
  rfl

@[simp, grind =]
theorem lambertRateEquiv_symm_apply {γ q : ℝ} (hq : 0 < q) (y : Set.Ici (1 : ℝ)) :
    ((lambertRateEquiv (γ := γ) hq).symm y : ℝ) = lambertRateInv γ q y := by
  rfl

/-! ### Asymptotic estimates for $A_\lambda = f_{\gamma, q}^{-1}(\lambda)$ -/

/-- Quotient representation of the inverse rate function: for $q > 0$ and $\lambda > 1$,
$f_{\gamma, q}^{-1}(\lambda) = \frac{q \log \lambda}{W_0(q e^{-\gamma} \log \lambda)}$. -/
theorem lambertRateInv_eq_div_lambertW {γ q lam : ℝ} (hq : 0 < q) (hlam : 1 < lam) :
    lambertRateInv γ q lam =
      q * Real.log lam / Real.lambertW (q * Real.exp (-γ) * Real.log lam) := by
  have hlog_pos : 0 < Real.log lam := Real.log_pos hlam
  set z : ℝ := q * Real.exp (-γ) * Real.log lam
  have hz_pos : 0 < z := by positivity
  have hz_ge : -Real.exp (-1) ≤ z := (neg_lt_zero.mpr (Real.exp_pos (-1))).le.trans hz_pos.le
  have hW_pos : 0 < Real.lambertW z := Real.lambertW_pos hz_pos
  rw [lambertRateInv_apply, Real.exp_lambertW hz_ge hW_pos.ne']
  calc Real.exp γ * (z / Real.lambertW z)
      = (Real.exp γ * z) / Real.lambertW z := (mul_div_assoc _ _ _).symm
    _ = ((Real.exp γ * Real.exp (-γ)) * (q * Real.log lam)) / Real.lambertW z := by
        congr 1; dsimp [z]; ring
    _ = q * Real.log lam / Real.lambertW z := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

private lemma tendsto_scaled_log_atTop {γ q : ℝ} (hq : 0 < q) :
    Filter.Tendsto (fun lam : ℝ ↦ q * Real.exp (-γ) * Real.log lam) Filter.atTop Filter.atTop :=
  Filter.Tendsto.const_mul_atTop (mul_pos hq (Real.exp_pos (-γ))) Real.tendsto_log_atTop

/-- For every $\gamma \in \mathbb{R}$ and $q > 0$, $f_{\gamma, q}^{-1}(\lambda) \to +\infty$ as
$\lambda \to +\infty$. -/
theorem tendsto_lambertRateInv_atTop {γ q : ℝ} (hq : 0 < q) :
    Filter.Tendsto (lambertRateInv γ q) Filter.atTop Filter.atTop := by
  have hW : Filter.Tendsto
      (fun lam : ℝ ↦ Real.lambertW (q * Real.exp (-γ) * Real.log lam))
      Filter.atTop Filter.atTop :=
    Real.tendsto_lambertW_atTop.comp (tendsto_scaled_log_atTop hq)
  rw [lambertRateInv_def]
  exact Filter.Tendsto.const_mul_atTop (Real.exp_pos γ) (Real.tendsto_exp_atTop.comp hW)

/-- Sublogarithmic growth of the inverse rate function: for $\gamma \in \mathbb{R}$ and $q > 0$,
$f_{\gamma, q}^{-1}(\lambda) / \log \lambda \to 0$ as $\lambda \to +\infty$. -/
theorem tendsto_lambertRateInv_div_log_zero {γ q : ℝ} (hq : 0 < q) :
    Filter.Tendsto (fun lam : ℝ ↦ lambertRateInv γ q lam / Real.log lam)
      Filter.atTop (𝓝 0) := by
  have hW : Filter.Tendsto
      (fun lam : ℝ ↦ Real.lambertW (q * Real.exp (-γ) * Real.log lam))
      Filter.atTop Filter.atTop :=
    Real.tendsto_lambertW_atTop.comp (tendsto_scaled_log_atTop hq)
  have hdiv : Filter.Tendsto
      (fun lam : ℝ ↦ q / Real.lambertW (q * Real.exp (-γ) * Real.log lam))
      Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hW
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with lam hlam
  have hlog_ne : Real.log lam ≠ 0 := (Real.log_pos hlam).ne'
  rw [lambertRateInv_eq_div_lambertW hq hlam, div_right_comm,
    mul_div_cancel_right₀ q hlog_ne]

/-- Asymptotic equivalence of the inverse rate function as $\lambda \to +\infty$: for
$\gamma \in \mathbb{R}$ and $q > 0$,
$f_{\gamma, q}^{-1}(\lambda) \sim \frac{q \log \lambda}{\log(q e^{-\gamma} \log \lambda)}$. -/
theorem isEquivalent_lambertRateInv {γ q : ℝ} (hq : 0 < q) :
    (lambertRateInv γ q) ~[Filter.atTop]
      (fun lam : ℝ ↦ q * Real.log lam / Real.log (q * Real.exp (-γ) * Real.log lam)) := by
  set z : ℝ → ℝ := fun lam ↦ q * Real.exp (-γ) * Real.log lam
  have hz : Filter.Tendsto z Filter.atTop Filter.atTop := tendsto_scaled_log_atTop hq
  have hW_div : Filter.Tendsto (fun lam : ℝ ↦ Real.lambertW (z lam) / Real.log (z lam))
      Filter.atTop (𝓝 1) :=
    Real.tendsto_lambertW_div_log_atTop.comp hz
  have hinv : Filter.Tendsto (fun lam : ℝ ↦ (Real.lambertW (z lam) / Real.log (z lam))⁻¹)
      Filter.atTop (𝓝 1) := by
    simpa using hW_div.inv₀ one_ne_zero
  refine Asymptotics.isEquivalent_of_tendsto_one (hinv.congr' ?_)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hz.eventually_gt_atTop 1] with lam hlam hz_gt
  have hlog_pos : 0 < Real.log lam := Real.log_pos hlam
  have hlogz_pos : 0 < Real.log (z lam) := Real.log_pos hz_gt
  have hW_pos : 0 < Real.lambertW (z lam) := Real.lambertW_pos (zero_lt_one.trans hz_gt)
  have hdiv : lambertRateInv γ q lam = q * Real.log lam / Real.lambertW (z lam) :=
    lambertRateInv_eq_div_lambertW hq hlam
  change (Real.lambertW (z lam) / Real.log (z lam))⁻¹ =
    lambertRateInv γ q lam / (q * Real.log lam / Real.log (z lam))
  rw [hdiv]
  field_simp [hq.ne', hlog_pos.ne', hlogz_pos.ne', hW_pos.ne']

private lemma tendsto_rpow_mul_rpow_neg_zero_of_div_log {g : ℝ → ℝ} {K₃ ε : ℝ}
    (hK₃ : 0 < K₃) (hε : 0 < ε)
    (hg : Filter.Tendsto (fun lam : ℝ ↦ g lam / Real.log lam) Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun lam : ℝ ↦ K₃ ^ g lam * lam ^ (-ε)) Filter.atTop (𝓝 0) := by
  have hcoef : Filter.Tendsto
      (fun lam : ℝ ↦ Real.log K₃ * (g lam / Real.log lam) - ε) Filter.atTop (𝓝 (-ε)) := by
    simpa using (tendsto_const_nhds.mul hg).sub (tendsto_const_nhds (x := ε))
  have hbot : Filter.Tendsto
      (fun lam : ℝ ↦ (Real.log K₃ * (g lam / Real.log lam) - ε) * Real.log lam)
      Filter.atTop Filter.atBot :=
    hcoef.neg_mul_atTop (neg_lt_zero.mpr hε) Real.tendsto_log_atTop
  refine (Real.tendsto_exp_atBot.comp hbot).congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with lam hlam
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam
  have hlog_ne : Real.log lam ≠ 0 := (Real.log_pos hlam).ne'
  change Real.exp ((Real.log K₃ * (g lam / Real.log lam) - ε) * Real.log lam) =
    K₃ ^ g lam * lam ^ (-ε)
  rw [Real.rpow_def_of_pos hK₃, Real.rpow_def_of_pos hlam_pos, ← Real.exp_add]
  congr 1
  field_simp [hlog_ne]
  ring

/-- For any $\gamma \in \mathbb{R}$, $q > 0$, $K_3 > 0$, and $\varepsilon > 0$,
$K_3^{f_{\gamma, q}^{-1}(\lambda)} \lambda^{-\varepsilon} \to 0$ as $\lambda \to +\infty$. -/
theorem tendsto_rpow_lambertRateInv_mul_rpow_neg_zero {γ q K₃ ε : ℝ}
    (hq : 0 < q) (hK₃ : 0 < K₃) (hε : 0 < ε) :
    Filter.Tendsto (fun lam : ℝ ↦ K₃ ^ (lambertRateInv γ q lam) * lam ^ (-ε))
      Filter.atTop (𝓝 0) :=
  tendsto_rpow_mul_rpow_neg_zero_of_div_log hK₃ hε (tendsto_lambertRateInv_div_log_zero hq)

/-- Integer-ceiling counterpart of `tendsto_rpow_lambertRateInv_mul_rpow_neg_zero`: for any
$\gamma \in \mathbb{R}$, $q > 0$, $K_3 > 0$, and $\varepsilon > 0$,
$K_3^{\lceil f_{\gamma, q}^{-1}(\lambda) \rceil} \lambda^{-\varepsilon} \to 0$ as
$\lambda \to +\infty$. -/
theorem tendsto_pow_ceil_lambertRateInv_mul_rpow_neg_zero {γ q K₃ ε : ℝ}
    (hq : 0 < q) (hK₃ : 0 < K₃) (hε : 0 < ε) :
    Filter.Tendsto (fun lam : ℝ ↦ K₃ ^ ⌈lambertRateInv γ q lam⌉₊ * lam ^ (-ε))
      Filter.atTop (𝓝 0) := by
  have hceil_div : Filter.Tendsto
      (fun lam : ℝ ↦ (⌈lambertRateInv γ q lam⌉₊ : ℝ) / Real.log lam) Filter.atTop (𝓝 0) := by
    have hlow := tendsto_lambertRateInv_div_log_zero (γ := γ) hq
    have hinv_log : Filter.Tendsto (fun lam : ℝ ↦ 1 / Real.log lam) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have hhigh : Filter.Tendsto
        (fun lam : ℝ ↦ lambertRateInv γ q lam / Real.log lam + 1 / Real.log lam)
        Filter.atTop (𝓝 0) := by
      simpa using hlow.add hinv_log
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with lam hlam
      exact div_le_div_of_nonneg_right (Nat.le_ceil _) (Real.log_pos hlam).le
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with lam hlam
      have ha_nonneg : 0 ≤ lambertRateInv γ q lam := (lambertRateInv_pos hq hlam.le).le
      rw [← add_div]
      exact div_le_div_of_nonneg_right (Nat.ceil_lt_add_one ha_nonneg).le (Real.log_pos hlam).le
  refine (tendsto_rpow_mul_rpow_neg_zero_of_div_log hK₃ hε hceil_div).congr fun lam ↦ ?_
  rw [Real.rpow_natCast]

/-- Eventually for large $\lambda$, $K_3^{f_{\gamma, q}^{-1}(\lambda)} \lambda^{-\varepsilon} \le 1$
whenever $q > 0$, $K_3 > 0$, and $\varepsilon > 0$. -/
theorem eventually_rpow_lambertRateInv_mul_rpow_neg_le_one {γ q K₃ ε : ℝ}
    (hq : 0 < q) (hK₃ : 0 < K₃) (hε : 0 < ε) :
    ∀ᶠ lam : ℝ in Filter.atTop, K₃ ^ (lambertRateInv γ q lam) * lam ^ (-ε) ≤ 1 :=
  (tendsto_rpow_lambertRateInv_mul_rpow_neg_zero hq hK₃ hε).eventually (Iic_mem_nhds zero_lt_one)

/-- Eventually for large $\lambda$,
$K_3^{\lceil f_{\gamma, q}^{-1}(\lambda) \rceil} \lambda^{-\varepsilon} \le 1$ whenever $q > 0$,
$K_3 > 0$, and $\varepsilon > 0$. -/
theorem eventually_pow_ceil_lambertRateInv_mul_rpow_neg_le_one {γ q K₃ ε : ℝ}
    (hq : 0 < q) (hK₃ : 0 < K₃) (hε : 0 < ε) :
    ∀ᶠ lam : ℝ in Filter.atTop, K₃ ^ ⌈lambertRateInv γ q lam⌉₊ * lam ^ (-ε) ≤ 1 :=
  (tendsto_pow_ceil_lambertRateInv_mul_rpow_neg_zero hq hK₃ hε).eventually
    (Iic_mem_nhds zero_lt_one)

/-- Exact tail-exponent identity: for $\gamma \in \mathbb{R}$, $q > 0$, and $\lambda \ge 1$,
$\exp(-A_\lambda (\log A_\lambda - \gamma)) = \lambda^{-q}$ where
$A_\lambda = f_{\gamma, q}^{-1}(\lambda)$. -/
theorem exp_neg_lambertRateInv_eq_rpow_neg {γ q lam : ℝ} (hq : 0 < q) (hlam : 1 ≤ lam) :
    Real.exp (-(lambertRateInv γ q lam * (Real.log (lambertRateInv γ q lam) - γ))) =
      lam ^ (-q) := by
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam
  set a : ℝ := lambertRateInv γ q lam
  have hfun : lambertRateFun γ q a = lam := lambertRateFun_lambertRateInv hq hlam
  have hlog : a * (Real.log a - γ) / q = Real.log lam := by
    rw [← hfun, lambertRateFun_apply, Real.log_exp]
  have hmul : a * (Real.log a - γ) = Real.log lam * q := (div_eq_iff hq.ne').mp hlog
  rw [Real.rpow_def_of_pos hlam_pos, hmul, mul_neg]

/-- Integer-ceiling tail-exponent bound: for $\gamma \in \mathbb{R}$, $q > 0$, and $\lambda \ge 1$,
$\exp(-\lceil A_\lambda \rceil (\log \lceil A_\lambda \rceil - \gamma)) \le \lambda^{-q}$ where
$A_\lambda = f_{\gamma, q}^{-1}(\lambda)$. -/
theorem exp_neg_ceil_lambertRateInv_le_rpow_neg {γ q lam : ℝ} (hq : 0 < q) (hlam : 1 ≤ lam) :
    Real.exp (-((⌈lambertRateInv γ q lam⌉₊ : ℝ) *
      (Real.log (⌈lambertRateInv γ q lam⌉₊ : ℝ) - γ))) ≤ lam ^ (-q) := by
  set a : ℝ := lambertRateInv γ q lam
  have ha : Real.exp γ ≤ a := mapsTo_lambertRateInv hq hlam
  have hle : a ≤ (⌈a⌉₊ : ℝ) := Nat.le_ceil a
  have hmono : a * (Real.log a - γ) ≤ (⌈a⌉₊ : ℝ) * (Real.log (⌈a⌉₊ : ℝ) - γ) :=
    (strictMonoOn_mul_log_sub γ).monotoneOn ha (ha.trans hle) hle
  calc Real.exp (-((⌈a⌉₊ : ℝ) * (Real.log (⌈a⌉₊ : ℝ) - γ)))
      ≤ Real.exp (-(a * (Real.log a - γ))) := Real.exp_le_exp.mpr (neg_le_neg hmono)
    _ = lam ^ (-q) := exp_neg_lambertRateInv_eq_rpow_neg hq hlam

end Papers.arxiv_2101_03250
