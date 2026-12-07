module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarth Chavan,
   "An elementary proof of Ramanujan's identity for odd zeta values", arXiv:2104.13223v4
   (2021-04-26), https://arxiv.org/abs/2104.13223. Original paper copyright (c) 2021 Sarth Chavan,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2104_13223.Preliminaries

/-!
# Bose–Einstein Mittag-Leffler Expansion and Quasisymmetric Zeta Recursion

This module formalizes the first part of Section 4 (Eq. ``, unnumbered Dirichlet
summation, and Eqs. ``–``, lines 311–335) of Sarth Chavan, *An elementary
proof of Ramanujan's identity for odd zeta values* (`arXiv:2104.13223v4`, `2021-04-26`,
`main.tex`), establishing:
1. the Mittag-Leffler partial-fraction expansion
   $$\frac{1}{e^{2\alpha k} - 1} = -\frac{1}{2} + \frac{1}{2\alpha k} +
     \sum_{m=1}^\infty \frac{\alpha k}{\pi^2 m^2 + \alpha^2 k^2}$$
   for $\alpha > 0$, $k \in \mathbb{N}_+$, and its weighted Dirichlet-series summation over $k$;
2. the quasisymmetric zeta function $\zeta_x(n) = \sum_{k=1}^\infty x_k^{-n}$ over any normed
   field $\mathbb{K}$ and its basic API;
3. the partial-fraction recursion for $\sum_{k=1}^\infty \sum_{m=1}^\infty \frac{1}{x_k^n(x_k +
   z_m)}$ on arbitrary non-vanishing sequences in a normed field under iterated convergence
   hypotheses, together with unconditional summability specializations for positive real sequences.

## Main declarations

* `Papers.arxiv_2104_13223.hasSum_one_div_exp_two_mul_sub_one_series`,
  `Papers.arxiv_2104_13223.one_div_exp_two_mul_sub_one_eq_tsum`,
  `Papers.arxiv_2104_13223.boseEinstein_zeta_eq_zeta_add_double_tsum`: Mittag-Leffler expansion
  of $(e^{2\alpha k} - 1)^{-1}$ and its weighted Dirichlet-series summation.
* `Papers.arxiv_2104_13223.quasisymmetricZeta`,
  `Papers.arxiv_2104_13223.quasisymmetricZeta_def`,
  `Papers.arxiv_2104_13223.hasSum_quasisymmetricZeta`,
  `Papers.arxiv_2104_13223.quasisymmetricZeta_ofReal`: quasisymmetric zeta function
  $\zeta_x(n) = \sum_{k=1}^\infty x_k^{-n}$ and its basic API.
* `Papers.arxiv_2104_13223.double_tsum_inv_pow_mul_add_step`,
  `Papers.arxiv_2104_13223.double_tsum_inv_pow_mul_add_quasisymmetricZeta`,
  `Papers.arxiv_2104_13223.summable_inv_pow_of_pos_of_summable_inv`,
  `Papers.arxiv_2104_13223.summable_double_inv_pow_mul_add_of_pos`,
  `Papers.arxiv_2104_13223.double_tsum_inv_pow_mul_add_step_of_pos`,
  `Papers.arxiv_2104_13223.double_tsum_inv_pow_mul_add_quasisymmetricZeta_of_pos`: single-step and
  $n$-step partial-fraction recursions for general non-vanishing sequences and positive real
  sequences.

## Source correspondence

* `main.tex`, Section 4, Eq. `` and unnumbered Dirichlet
  summation (lines 311–316):
  `Papers.arxiv_2104_13223.hasSum_one_div_exp_two_mul_sub_one_series`,
  `Papers.arxiv_2104_13223.one_div_exp_two_mul_sub_one_eq_tsum`,
  `Papers.arxiv_2104_13223.boseEinstein_zeta_eq_zeta_add_double_tsum`.
* `main.tex`, Section 4, Eqs. ``, ``, and
  `` (lines 317–335):
  `Papers.arxiv_2104_13223.quasisymmetricZeta`,
  `Papers.arxiv_2104_13223.quasisymmetricZeta_def`,
  `Papers.arxiv_2104_13223.hasSum_quasisymmetricZeta`,
  `Papers.arxiv_2104_13223.quasisymmetricZeta_ofReal`,
  `Papers.arxiv_2104_13223.double_tsum_inv_pow_mul_add_step`,
  `Papers.arxiv_2104_13223.double_tsum_inv_pow_mul_add_quasisymmetricZeta`,
  `Papers.arxiv_2104_13223.summable_inv_pow_of_pos_of_summable_inv`,
  `Papers.arxiv_2104_13223.summable_double_inv_pow_mul_add_of_pos`,
  `Papers.arxiv_2104_13223.double_tsum_inv_pow_mul_add_step_of_pos`,
  `Papers.arxiv_2104_13223.double_tsum_inv_pow_mul_add_quasisymmetricZeta_of_pos`.

## Formalization Notes

* None in this module; line 311 invokes Proposition `` (Eq. ``) at
  $x = \alpha k / \pi \in \mathbb{R}_{> 0}$, which avoids the imaginary-axis poles noted in
  `Papers.arxiv_2104_13223.Preliminaries`.
-/

public section

namespace Papers.arxiv_2104_13223

open scoped Nat Topology

/-! ### 1. Bose–Einstein Mittag-Leffler Expansion -/

/-- For every $\alpha > 0$ and positive integer $k \in \mathbb{N}_+$, the partial-fraction series
$\sum_{m=1}^\infty \frac{\alpha k}{\pi^2 m^2 + \alpha^2 k^2}$ converges to
$\frac{1}{e^{2\alpha k} - 1} + \frac{1}{2} - \frac{1}{2\alpha k}$. -/
theorem hasSum_one_div_exp_two_mul_sub_one_series {α : ℝ} (hα : 0 < α) (k : ℕ+) :
    HasSum (fun m : ℕ+ ↦ α * (k : ℝ) / (Real.pi ^ 2 * (m : ℝ) ^ 2 + α ^ 2 * (k : ℝ) ^ 2))
      (1 / (Real.exp (2 * α * (k : ℝ)) - 1) + 1 / 2 - 1 / (2 * α * (k : ℝ))) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hak : α * (k : ℝ) ≠ 0 := by positivity
  have hx : α * (k : ℝ) / Real.pi ≠ 0 := div_ne_zero hak hpi
  have hml := (hasSum_coth_pi_mul_mittagLeffler_real hx).mul_left (1 / 2 : ℝ)
  have hmul : Real.pi * (α * (k : ℝ) / Real.pi) = α * (k : ℝ) := mul_div_cancel₀ _ hpi
  have hcoth := one_div_exp_two_mul_sub_one_eq_half_coth_sub_half hak
  have hrhs : (1 / 2 : ℝ) *
      (Real.coth (Real.pi * (α * (k : ℝ) / Real.pi)) -
        1 / (Real.pi * (α * (k : ℝ) / Real.pi))) =
      1 / (Real.exp (2 * α * (k : ℝ)) - 1) + 1 / 2 - 1 / (2 * α * (k : ℝ)) := by
    rw [hmul, show 2 * α * (k : ℝ) = 2 * (α * (k : ℝ)) by ring, hcoth]
    field_simp [hak]
    ring
  rw [hrhs] at hml
  refine hml.congr_fun fun m ↦ ?_
  have hden1 : (α * (k : ℝ) / Real.pi) ^ 2 + (m : ℝ) ^ 2 ≠ 0 := by positivity
  have hden2 : Real.pi ^ 2 * (m : ℝ) ^ 2 + α ^ 2 * (k : ℝ) ^ 2 ≠ 0 := by positivity
  field_simp [hpi, hden1, hden2]
  ring

/-- Mittag-Leffler series expansion of the Bose–Einstein factor for $\alpha > 0$ and
$k \in \mathbb{N}_+$:
$\frac{1}{e^{2\alpha k} - 1} = -\frac{1}{2} + \frac{1}{2\alpha k} +
\sum_{m=1}^\infty \frac{\alpha k}{\pi^2 m^2 + \alpha^2 k^2}$. -/
theorem one_div_exp_two_mul_sub_one_eq_tsum {α : ℝ} (hα : 0 < α) (k : ℕ+) :
    1 / (Real.exp (2 * α * (k : ℝ)) - 1) =
      -1 / 2 + 1 / (2 * α * (k : ℝ)) +
        ∑' m : ℕ+, α * (k : ℝ) / (Real.pi ^ 2 * (m : ℝ) ^ 2 + α ^ 2 * (k : ℝ) ^ 2) := by
  have h := (hasSum_one_div_exp_two_mul_sub_one_series hα k).tsum_eq
  linarith

/-- Weighted Dirichlet summation of the Bose–Einstein Mittag-Leffler expansion for $\alpha > 0$
and integer $n \ge 1$:
$\alpha^{-n}\left(\sum_{k=1}^\infty \frac{k^{-(2n+1)}}{e^{2\alpha k} - 1} +
\frac{1}{2}\Re\,\zeta(2n + 1)\right) = \frac{\Re\,\zeta(2n + 2)}{2\alpha^{n+1}} +
\sum_{k=1}^\infty \sum_{m=1}^\infty
\frac{\alpha^{n+1}}{(\alpha^2 k^2)^n (\pi^2 m^2 + \alpha^2 k^2)}$. -/
theorem boseEinstein_zeta_eq_zeta_add_double_tsum {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) :
    α ^ (-(n : ℤ)) *
        ((∑' k : ℕ+, (k : ℝ) ^ (-(2 * (n : ℤ) + 1)) / (Real.exp (2 * α * (k : ℝ)) - 1)) +
          1 / 2 * (riemannZeta (2 * n + 1)).re) =
      (riemannZeta (2 * n + 2)).re / (2 * α ^ (n + 1)) +
        ∑' k : ℕ+, ∑' m : ℕ+,
          α ^ (n + 1) /
            ((α ^ 2 * (k : ℝ) ^ 2) ^ n * (Real.pi ^ 2 * (m : ℝ) ^ 2 + α ^ 2 * (k : ℝ) ^ 2)) := by
  have hs_be : Summable (fun k : ℕ+ ↦
      (k : ℝ) ^ (-(2 * (n : ℤ) + 1)) / (Real.exp (2 * α * (k : ℝ)) - 1)) :=
    summable_pnat_zpow_div_exp_sub_one hα (-(2 * (n : ℤ) + 1))
  have hs_odd : Summable (fun k : ℕ+ ↦ (1 : ℝ) / (k : ℝ) ^ (2 * n + 1)) :=
    summable_one_div_pnat_pow (by omega)
  have hs_even : Summable (fun k : ℕ+ ↦ (1 : ℝ) / (k : ℝ) ^ (2 * n + 2)) :=
    summable_one_div_pnat_pow (by omega)
  let f : ℕ+ → ℝ := fun k ↦
    ∑' m : ℕ+,
      α ^ (n + 1) /
        ((α ^ 2 * (k : ℝ) ^ 2) ^ n * (Real.pi ^ 2 * (m : ℝ) ^ 2 + α ^ 2 * (k : ℝ) ^ 2))
  have hterm : ∀ k : ℕ+,
      α ^ (-(n : ℤ)) *
          ((k : ℝ) ^ (-(2 * (n : ℤ) + 1)) / (Real.exp (2 * α * (k : ℝ)) - 1) +
            1 / 2 * ((1 : ℝ) / (k : ℝ) ^ (2 * n + 1))) -
        1 / (2 * α ^ (n + 1)) * ((1 : ℝ) / (k : ℝ) ^ (2 * n + 2)) = f k := by
    intro k
    have hk_pos : 0 < (k : ℝ) := by positivity
    have hkz : (k : ℝ) ^ (-(2 * (n : ℤ) + 1)) = 1 / (k : ℝ) ^ (2 * n + 1) := by
      rw [show (-(2 * (n : ℤ) + 1)) = -(((2 * n + 1 : ℕ) : ℤ)) by push_cast; ring,
        zpow_neg, zpow_natCast, one_div]
    have haz : α ^ (-(n : ℤ)) = 1 / α ^ n := by
      rw [zpow_neg, zpow_natCast, one_div]
    have hdiv : (k : ℝ) ^ (-(2 * (n : ℤ) + 1)) / (Real.exp (2 * α * (k : ℝ)) - 1) =
        (1 / (k : ℝ) ^ (2 * n + 1)) * (1 / (Real.exp (2 * α * (k : ℝ)) - 1)) := by
      rw [hkz, div_eq_mul_one_div]
    rw [hdiv, one_div_exp_two_mul_sub_one_eq_tsum hα k, haz]
    have hlhs : 1 / α ^ n *
          (1 / (k : ℝ) ^ (2 * n + 1) *
              (-1 / 2 + 1 / (2 * α * (k : ℝ)) +
                ∑' m : ℕ+, α * (k : ℝ) / (Real.pi ^ 2 * (m : ℝ) ^ 2 + α ^ 2 * (k : ℝ) ^ 2)) +
            1 / 2 * (1 / (k : ℝ) ^ (2 * n + 1))) -
        1 / (2 * α ^ (n + 1)) * (1 / (k : ℝ) ^ (2 * n + 2)) =
        (1 / (α ^ n * (k : ℝ) ^ (2 * n + 1))) *
          ∑' m : ℕ+, α * (k : ℝ) / (Real.pi ^ 2 * (m : ℝ) ^ 2 + α ^ 2 * (k : ℝ) ^ 2) := by
      have hkpow : (k : ℝ) ^ (2 * n + 2) = (k : ℝ) ^ (2 * n + 1) * (k : ℝ) := pow_succ _ _
      have hapow : α ^ (n + 1) = α ^ n * α := pow_succ _ _
      rw [hkpow, hapow]
      field_simp [hα.ne', hk_pos.ne']
      ring
    rw [hlhs, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    have hden : Real.pi ^ 2 * (m : ℝ) ^ 2 + α ^ 2 * (k : ℝ) ^ 2 ≠ 0 := by positivity
    have hsq : (α ^ 2 * (k : ℝ) ^ 2) ^ n = α ^ (2 * n) * (k : ℝ) ^ (2 * n) := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
    have ha2n : α ^ (2 * n) = α ^ n * α ^ n := by rw [← pow_add, two_mul]
    rw [hsq, ha2n, pow_succ α n, pow_succ (k : ℝ) (2 * n)]
    field_simp [hα.ne', hk_pos.ne', hden]
  have hs_lhs : Summable (fun k : ℕ+ ↦
      α ^ (-(n : ℤ)) *
        ((k : ℝ) ^ (-(2 * (n : ℤ) + 1)) / (Real.exp (2 * α * (k : ℝ)) - 1) +
          1 / 2 * ((1 : ℝ) / (k : ℝ) ^ (2 * n + 1)))) :=
    (hs_be.add (hs_odd.mul_left (1 / 2))).mul_left (α ^ (-(n : ℤ)))
  have hs_sub : Summable (fun k : ℕ+ ↦
      1 / (2 * α ^ (n + 1)) * ((1 : ℝ) / (k : ℝ) ^ (2 * n + 2))) :=
    hs_even.mul_left (1 / (2 * α ^ (n + 1)))
  have htsum := (hs_lhs.tsum_sub hs_sub).symm
  rw [tsum_congr hterm] at htsum
  rw [tsum_mul_left, hs_be.tsum_add (hs_odd.mul_left (1 / 2)), tsum_mul_left, tsum_mul_left,
    tsum_one_div_pnat_pow_eq_riemannZeta_re (by omega),
    tsum_one_div_pnat_pow_eq_riemannZeta_re (by omega)] at htsum
  dsimp only [f] at htsum
  push_cast at htsum
  linear_combination htsum

/-! ### 2. Quasisymmetric Zeta Function & Partial-Fraction Recursion -/

/-- The quasisymmetric zeta function $\zeta_x(n) = \sum_{k=1}^\infty \frac{1}{x_k^n}$ associated
to a sequence $x : \mathbb{N}_+ \to \mathbb{K}$ in a normed field $\mathbb{K}$ and an exponent
$n \in \mathbb{N}$. -/
noncomputable def quasisymmetricZeta {𝕜 : Type*} [NormedField 𝕜]
    (x : ℕ+ → 𝕜) (n : ℕ) : 𝕜 :=
  ∑' k : ℕ+, 1 / x k ^ n

/-- Definitional unfolding of `Papers.arxiv_2104_13223.quasisymmetricZeta`. -/
theorem quasisymmetricZeta_def {𝕜 : Type*} [NormedField 𝕜]
    (x : ℕ+ → 𝕜) (n : ℕ) :
    quasisymmetricZeta x n = ∑' k : ℕ+, 1 / x k ^ n := by
  rfl

/-- When $\sum_{k=1}^\infty \frac{1}{x_k^n}$ is summable in a normed field $\mathbb{K}$, it
converges to `quasisymmetricZeta x n`. -/
theorem hasSum_quasisymmetricZeta {𝕜 : Type*} [NormedField 𝕜]
    {x : ℕ+ → 𝕜} {n : ℕ} (hs : Summable (fun k : ℕ+ ↦ 1 / x k ^ n)) :
    HasSum (fun k : ℕ+ ↦ 1 / x k ^ n) (quasisymmetricZeta x n) := by
  rw [quasisymmetricZeta_def]
  exact hs.hasSum

/-- Compatibility of `quasisymmetricZeta` with coercion from $\mathbb{R}$ to $\mathbb{C}$. -/
@[simp, grind =]
theorem quasisymmetricZeta_ofReal (x : ℕ+ → ℝ) (n : ℕ) :
    (↑(quasisymmetricZeta x n) : ℂ) = quasisymmetricZeta (fun k : ℕ+ ↦ (x k : ℂ)) n := by
  rw [quasisymmetricZeta_def, quasisymmetricZeta_def, Complex.ofReal_tsum]
  refine tsum_congr fun k ↦ ?_
  push_cast
  rfl

private lemma double_tsum_inv_pow_mul_add_iterated_step {𝕜 : Type*} [NormedField 𝕜]
    {a b : ℕ} (ha : 1 ≤ a) {x z : ℕ+ → 𝕜}
    (hx : ∀ k, x k ≠ 0) (hz : ∀ m, z m ≠ 0) (hxz : ∀ k m, x k + z m ≠ 0)
    (hsx : Summable (fun k : ℕ+ ↦ 1 / x k ^ a))
    (hsz : Summable (fun m : ℕ+ ↦ 1 / z m ^ (b + 1)))
    (hsm : ∀ k : ℕ+, Summable (fun m : ℕ+ ↦ 1 / (x k ^ a * z m ^ b * (x k + z m))))
    (hsk : Summable (fun k : ℕ+ ↦ ∑' m : ℕ+, 1 / (x k ^ a * z m ^ b * (x k + z m)))) :
    (∀ k : ℕ+, Summable (fun m : ℕ+ ↦ 1 / (x k ^ (a - 1) * z m ^ (b + 1) * (x k + z m)))) ∧
      Summable (fun k : ℕ+ ↦ ∑' m : ℕ+, 1 / (x k ^ (a - 1) * z m ^ (b + 1) * (x k + z m))) ∧
      (∑' k : ℕ+, ∑' m : ℕ+, 1 / (x k ^ a * z m ^ b * (x k + z m))) =
        (∑' k : ℕ+, 1 / x k ^ a) * (∑' m : ℕ+, 1 / z m ^ (b + 1)) -
          ∑' k : ℕ+, ∑' m : ℕ+, 1 / (x k ^ (a - 1) * z m ^ (b + 1) * (x k + z m)) := by
  have hm_hasSum : ∀ k : ℕ+,
      HasSum (fun m : ℕ+ ↦ 1 / (x k ^ (a - 1) * z m ^ (b + 1) * (x k + z m)))
        ((1 / x k ^ a) * (∑' m : ℕ+, 1 / z m ^ (b + 1)) -
          ∑' m : ℕ+, 1 / (x k ^ a * z m ^ b * (x k + z m))) := by
    intro k
    refine ((hsz.hasSum.mul_left (1 / x k ^ a)).sub (hsm k).hasSum).congr_fun fun m ↦ ?_
    have hpowx : x k ^ a = x k ^ (a - 1) * x k := by rw [← pow_succ, Nat.sub_add_cancel ha]
    have hpowz : z m ^ (b + 1) = z m ^ b * z m := pow_succ (z m) b
    have hxk : x k ≠ 0 := hx k
    have hzm : z m ≠ 0 := hz m
    have hxzm : x k + z m ≠ 0 := hxz k m
    have hxpow : x k ^ (a - 1) ≠ 0 := pow_ne_zero _ hxk
    have hzpow : z m ^ b ≠ 0 := pow_ne_zero _ hzm
    rw [hpowx, hpowz]
    field_simp [hxk, hzm, hxzm, hxpow, hzpow]
    ring
  have hk_hasSum :
      HasSum (fun k : ℕ+ ↦ ∑' m : ℕ+, 1 / (x k ^ (a - 1) * z m ^ (b + 1) * (x k + z m)))
        ((∑' k : ℕ+, 1 / x k ^ a) * (∑' m : ℕ+, 1 / z m ^ (b + 1)) -
          ∑' k : ℕ+, ∑' m : ℕ+, 1 / (x k ^ a * z m ^ b * (x k + z m))) :=
    ((hsx.hasSum.mul_right (∑' m : ℕ+, 1 / z m ^ (b + 1))).sub hsk.hasSum).congr_fun
      fun k ↦ (hm_hasSum k).tsum_eq
  refine ⟨fun k ↦ (hm_hasSum k).summable, hk_hasSum.summable, ?_⟩
  have htsum : (∑' k : ℕ+, ∑' m : ℕ+, 1 / (x k ^ (a - 1) * z m ^ (b + 1) * (x k + z m))) =
      (∑' k : ℕ+, 1 / x k ^ a) * (∑' m : ℕ+, 1 / z m ^ (b + 1)) -
        ∑' k : ℕ+, ∑' m : ℕ+, 1 / (x k ^ a * z m ^ b * (x k + z m)) :=
    hk_hasSum.tsum_eq
  rw [htsum]
  abel

/-- Single-step partial-fraction decomposition for an iteratedly convergent double series over two
non-vanishing sequences $x, z : \mathbb{N}_+ \to \mathbb{K}$ in a normed field $\mathbb{K}$ with
$x_k + z_m \ne 0$ and $n \ge 1$:
$\sum_{k=1}^\infty \sum_{m=1}^\infty \frac{1}{x_k^n (x_k + z_m)} =
\left(\sum_{k=1}^\infty \frac{1}{x_k^n}\right)\left(\sum_{m=1}^\infty \frac{1}{z_m}\right) -
\sum_{k=1}^\infty \sum_{m=1}^\infty \frac{1}{x_k^{n-1} z_m (x_k + z_m)}$. -/
theorem double_tsum_inv_pow_mul_add_step {𝕜 : Type*} [NormedField 𝕜]
    {n : ℕ} (hn : 1 ≤ n) {x z : ℕ+ → 𝕜}
    (hx : ∀ k, x k ≠ 0) (hz : ∀ m, z m ≠ 0) (hxz : ∀ k m, x k + z m ≠ 0)
    (hsx : Summable (fun k : ℕ+ ↦ 1 / x k ^ n))
    (hsz : Summable (fun m : ℕ+ ↦ 1 / z m))
    (hsm : ∀ k : ℕ+, Summable (fun m : ℕ+ ↦ 1 / (x k ^ n * (x k + z m))))
    (hsk : Summable (fun k : ℕ+ ↦ ∑' m : ℕ+, 1 / (x k ^ n * (x k + z m)))) :
    (∑' k : ℕ+, ∑' m : ℕ+, 1 / (x k ^ n * (x k + z m))) =
      (∑' k : ℕ+, 1 / x k ^ n) * (∑' m : ℕ+, 1 / z m) -
        ∑' k : ℕ+, ∑' m : ℕ+, 1 / (x k ^ (n - 1) * z m * (x k + z m)) := by
  have hsz1 : Summable (fun m : ℕ+ ↦ 1 / z m ^ (0 + 1)) := by simpa using hsz
  have hsm0 : ∀ k : ℕ+, Summable (fun m : ℕ+ ↦ 1 / (x k ^ n * z m ^ 0 * (x k + z m))) :=
    fun k ↦ by simpa using hsm k
  have hsk0 : Summable (fun k : ℕ+ ↦ ∑' m : ℕ+, 1 / (x k ^ n * z m ^ 0 * (x k + z m))) := by
    simpa using hsk
  have hstep := (double_tsum_inv_pow_mul_add_iterated_step hn hx hz hxz hsx hsz1 hsm0 hsk0).2.2
  simpa using hstep

/-- Full partial-fraction recursion in terms of `quasisymmetricZeta` for two non-vanishing
sequences $x, z : \mathbb{N}_+ \to \mathbb{K}$ in a normed field $\mathbb{K}$ with
$x_k + z_m \ne 0$ and $n \ge 1$, assuming summability of the single-variable power series up to
order $n$ and iterated summability of the left-hand double series:
$\sum_{k=1}^\infty \sum_{m=1}^\infty \frac{1}{x_k^n (x_k + z_m)} =
\sum_{p=0}^{n-1} (-1)^p \zeta_x(n - p) \zeta_z(p + 1) +
(-1)^n \sum_{k=1}^\infty \sum_{m=1}^\infty \frac{1}{z_m^n (x_k + z_m)}$. -/
theorem double_tsum_inv_pow_mul_add_quasisymmetricZeta {𝕜 : Type*} [NormedField 𝕜]
    {n : ℕ} (hn : 1 ≤ n) {x z : ℕ+ → 𝕜}
    (hx : ∀ k, x k ≠ 0) (hz : ∀ m, z m ≠ 0) (hxz : ∀ k m, x k + z m ≠ 0)
    (hsx : ∀ p ∈ Finset.Icc 1 n, Summable (fun k : ℕ+ ↦ 1 / x k ^ p))
    (hsz : ∀ q ∈ Finset.Icc 1 n, Summable (fun m : ℕ+ ↦ 1 / z m ^ q))
    (hsm : ∀ k : ℕ+, Summable (fun m : ℕ+ ↦ 1 / (x k ^ n * (x k + z m))))
    (hsk : Summable (fun k : ℕ+ ↦ ∑' m : ℕ+, 1 / (x k ^ n * (x k + z m)))) :
    (∑' k : ℕ+, ∑' m : ℕ+, 1 / (x k ^ n * (x k + z m))) =
      (∑ p ∈ Finset.range n,
        (-1 : 𝕜) ^ p * quasisymmetricZeta x (n - p) * quasisymmetricZeta z (p + 1)) +
        (-1 : 𝕜) ^ n * ∑' k : ℕ+, ∑' m : ℕ+, 1 / (z m ^ n * (x k + z m)) := by
  have hind : ∀ r : ℕ, r + 1 ≤ n →
      (∀ k : ℕ+,
        Summable (fun m : ℕ+ ↦ 1 / (x k ^ (n - (r + 1)) * z m ^ (r + 1) * (x k + z m)))) ∧
      Summable (fun k : ℕ+ ↦
        ∑' m : ℕ+, 1 / (x k ^ (n - (r + 1)) * z m ^ (r + 1) * (x k + z m))) ∧
      (∑' k : ℕ+, ∑' m : ℕ+, 1 / (x k ^ n * (x k + z m))) =
        (∑ p ∈ Finset.range (r + 1),
          (-1 : 𝕜) ^ p * quasisymmetricZeta x (n - p) * quasisymmetricZeta z (p + 1)) +
          (-1 : 𝕜) ^ (r + 1) *
            ∑' k : ℕ+, ∑' m : ℕ+,
              1 / (x k ^ (n - (r + 1)) * z m ^ (r + 1) * (x k + z m)) := by
    intro r
    induction r with
    | zero =>
      intro hr0
      have ha : 1 ≤ n := by omega
      have hsxn := hsx n (Finset.mem_Icc.mpr ⟨ha, le_rfl⟩)
      have hsz1 : Summable (fun m : ℕ+ ↦ 1 / z m ^ (0 + 1)) :=
        hsz 1 (Finset.mem_Icc.mpr ⟨le_rfl, ha⟩)
      have hsm0 : ∀ k : ℕ+, Summable (fun m : ℕ+ ↦ 1 / (x k ^ n * z m ^ 0 * (x k + z m))) :=
        fun k ↦ by simpa using hsm k
      have hsk0 : Summable (fun k : ℕ+ ↦ ∑' m : ℕ+, 1 / (x k ^ n * z m ^ 0 * (x k + z m))) := by
        simpa using hsk
      obtain ⟨hsm1, hsk1, heq1⟩ :=
        double_tsum_inv_pow_mul_add_iterated_step ha hx hz hxz hsxn hsz1 hsm0 hsk0
      refine ⟨hsm1, hsk1, ?_⟩
      rw [zero_add, ← quasisymmetricZeta_def, ← quasisymmetricZeta_def] at heq1
      have heq1' : (∑' k : ℕ+, ∑' m : ℕ+, 1 / (x k ^ n * (x k + z m))) =
          quasisymmetricZeta x n * quasisymmetricZeta z 1 -
            ∑' k : ℕ+, ∑' m : ℕ+, 1 / (x k ^ (n - 1) * z m * (x k + z m)) := by
        simpa only [pow_zero, mul_one, pow_one] using heq1
      simp only [zero_add, Finset.sum_range_one, pow_zero, one_mul, Nat.sub_zero, pow_one,
        neg_one_mul]
      rw [heq1']
      abel
    | succ r ih =>
      intro hr
      obtain ⟨hsm_r, hsk_r, heq_r⟩ := ih (by omega)
      have ha : 1 ≤ n - (r + 1) := by omega
      have hsx_r := hsx (n - (r + 1)) (Finset.mem_Icc.mpr ⟨ha, by omega⟩)
      have hsz_r := hsz (r + 1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      obtain ⟨hsm_next, hsk_next, heq_next⟩ :=
        double_tsum_inv_pow_mul_add_iterated_step ha hx hz hxz hsx_r hsz_r hsm_r hsk_r
      have hsub : n - (r + 1) - 1 = n - (r + 1 + 1) := by omega
      rw [hsub] at hsm_next hsk_next heq_next
      rw [← quasisymmetricZeta_def, ← quasisymmetricZeta_def] at heq_next
      refine ⟨hsm_next, hsk_next, ?_⟩
      rw [heq_r, heq_next, Finset.sum_range_succ _ (r + 1), pow_succ (-1 : 𝕜) (r + 1), mul_sub,
        ← mul_assoc ((-1 : 𝕜) ^ (r + 1)), mul_neg_one, neg_mul, sub_eq_add_neg]
      exact (add_assoc _ _ _).symm
  have hn_eq : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hfinal := (hind (n - 1) hn_eq.le).2.2
  rw [hn_eq, Nat.sub_self] at hfinal
  simpa only [pow_zero, one_mul] using hfinal

/-- For a positive sequence $x : \mathbb{N}_+ \to \mathbb{R}$ with $\sum_{k=1}^\infty \frac{1}{x_k}$
summable, $\sum_{k=1}^\infty \frac{1}{x_k^p}$ is summable for every integer $p \ge 1$. -/
theorem summable_inv_pow_of_pos_of_summable_inv {x : ℕ+ → ℝ} (hx : ∀ k, 0 < x k)
    (hs : Summable (fun k : ℕ+ ↦ 1 / x k)) {p : ℕ} (hp : 1 ≤ p) :
    Summable (fun k : ℕ+ ↦ 1 / x k ^ p) := by
  let S : ℝ := ∑' j : ℕ+, 1 / x j
  have hS_nonneg : 0 ≤ S := tsum_nonneg fun j ↦ by have := hx j; positivity
  refine Summable.of_nonneg_of_le (fun k ↦ by have := hx k; positivity) (fun k ↦ ?_)
    (hs.mul_left (S ^ (p - 1)))
  have hle : 1 / x k ≤ S := le_hasSum hs.hasSum k fun j _ ↦ by have := hx j; positivity
  have hxk_nonneg : 0 ≤ 1 / x k := by have := hx k; positivity
  calc 1 / x k ^ p
    _ = (1 / x k) ^ p := (one_div_pow (x k) p).symm
    _ = (1 / x k) ^ (p - 1) * (1 / x k) := by rw [← pow_succ, Nat.sub_add_cancel hp]
    _ ≤ S ^ (p - 1) * (1 / x k) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hxk_nonneg hle (p - 1)) hxk_nonneg

/-- For positive sequences $x, z : \mathbb{N}_+ \to \mathbb{R}$ with $\sum_{k=1}^\infty x_k^{-1}$
and $\sum_{m=1}^\infty z_m^{-1}$ summable, the double series
$\sum_{(k,m)} \frac{1}{x_k^a z_m^b (x_k + z_m)}$ is unconditionally summable whenever
$a + b \ge 1$. -/
theorem summable_double_inv_pow_mul_add_of_pos {x z : ℕ+ → ℝ} (hx : ∀ k, 0 < x k)
    (hz : ∀ m, 0 < z m) (hsx : Summable (fun k : ℕ+ ↦ 1 / x k))
    (hsz : Summable (fun m : ℕ+ ↦ 1 / z m)) {a b : ℕ} (hab : 1 ≤ a + b) :
    Summable (fun km : ℕ+ × ℕ+ ↦ 1 / (x km.1 ^ a * z km.2 ^ b * (x km.1 + z km.2))) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have hb : 1 ≤ b := by omega
    have hprod : Summable (fun km : ℕ+ × ℕ+ ↦ (1 / x km.1) * (1 / z km.2 ^ b)) :=
      hsx.mul_of_nonneg (summable_inv_pow_of_pos_of_summable_inv hz hsz hb)
        (fun k ↦ by have := hx k; positivity) (fun m ↦ by have := hz m; positivity)
    refine Summable.of_nonneg_of_le
      (fun km ↦ by have := hx km.1; have := hz km.2; positivity) (fun km ↦ ?_) hprod
    have hxk := hx km.1
    have hzm := hz km.2
    rw [pow_zero, one_mul, one_div_mul_one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    calc x km.1 * z km.2 ^ b
      _ = z km.2 ^ b * x km.1 := mul_comm _ _
      _ ≤ z km.2 ^ b * (x km.1 + z km.2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · have hprod : Summable (fun km : ℕ+ × ℕ+ ↦ (1 / x km.1 ^ a) * (1 / z km.2 ^ (b + 1))) :=
      (summable_inv_pow_of_pos_of_summable_inv hx hsx ha).mul_of_nonneg
        (summable_inv_pow_of_pos_of_summable_inv hz hsz (by omega))
        (fun k ↦ by have := hx k; positivity) (fun m ↦ by have := hz m; positivity)
    refine Summable.of_nonneg_of_le
      (fun km ↦ by have := hx km.1; have := hz km.2; positivity) (fun km ↦ ?_) hprod
    have hxk := hx km.1
    have hzm := hz km.2
    rw [one_div_mul_one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    calc x km.1 ^ a * z km.2 ^ (b + 1)
      _ = x km.1 ^ a * z km.2 ^ b * z km.2 := by rw [pow_succ, mul_assoc]
      _ ≤ x km.1 ^ a * z km.2 ^ b * (x km.1 + z km.2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Positive-sequence specialization of `double_tsum_inv_pow_mul_add_step` with automatic
convergence of all higher powers and double sums from summability of $x_k^{-1}$ and $z_m^{-1}$. -/
theorem double_tsum_inv_pow_mul_add_step_of_pos {n : ℕ} (hn : 1 ≤ n) {x z : ℕ+ → ℝ}
    (hx : ∀ k, 0 < x k) (hz : ∀ m, 0 < z m)
    (hsx : Summable (fun k : ℕ+ ↦ 1 / x k)) (hsz : Summable (fun m : ℕ+ ↦ 1 / z m)) :
    (∑' k : ℕ+, ∑' m : ℕ+, 1 / (x k ^ n * (x k + z m))) =
      (∑' k : ℕ+, 1 / x k ^ n) * (∑' m : ℕ+, 1 / z m) -
        ∑' k : ℕ+, ∑' m : ℕ+, 1 / (x k ^ (n - 1) * z m * (x k + z m)) := by
  have hs0 : Summable (fun km : ℕ+ × ℕ+ ↦ 1 / (x km.1 ^ n * (x km.1 + z km.2))) := by
    simpa using summable_double_inv_pow_mul_add_of_pos hx hz hsx hsz (a := n) (b := 0) (by omega)
  exact double_tsum_inv_pow_mul_add_step hn (fun k ↦ (hx k).ne') (fun m ↦ (hz m).ne')
    (fun k m ↦ (add_pos (hx k) (hz m)).ne')
    (summable_inv_pow_of_pos_of_summable_inv hx hsx hn) hsz
    (fun k ↦ hs0.prod_factor k) hs0.prod

/-- Positive-sequence specialization of `double_tsum_inv_pow_mul_add_quasisymmetricZeta` requiring
only $\sum_k x_k^{-1} < \infty$, $\sum_m z_m^{-1} < \infty$, and $n \ge 1$. -/
theorem double_tsum_inv_pow_mul_add_quasisymmetricZeta_of_pos {n : ℕ} (hn : 1 ≤ n)
    {x z : ℕ+ → ℝ} (hx : ∀ k, 0 < x k) (hz : ∀ m, 0 < z m)
    (hsx : Summable (fun k : ℕ+ ↦ 1 / x k)) (hsz : Summable (fun m : ℕ+ ↦ 1 / z m)) :
    (∑' k : ℕ+, ∑' m : ℕ+, 1 / (x k ^ n * (x k + z m))) =
      (∑ p ∈ Finset.range n,
        (-1 : ℝ) ^ p * quasisymmetricZeta x (n - p) * quasisymmetricZeta z (p + 1)) +
        (-1 : ℝ) ^ n * ∑' k : ℕ+, ∑' m : ℕ+, 1 / (z m ^ n * (x k + z m)) := by
  have hs0 : Summable (fun km : ℕ+ × ℕ+ ↦ 1 / (x km.1 ^ n * (x km.1 + z km.2))) := by
    simpa using summable_double_inv_pow_mul_add_of_pos hx hz hsx hsz (a := n) (b := 0) (by omega)
  exact double_tsum_inv_pow_mul_add_quasisymmetricZeta hn
    (fun k ↦ (hx k).ne') (fun m ↦ (hz m).ne') (fun k m ↦ (add_pos (hx k) (hz m)).ne')
    (fun p hp ↦ summable_inv_pow_of_pos_of_summable_inv hx hsx (Finset.mem_Icc.mp hp).1)
    (fun q hq ↦ summable_inv_pow_of_pos_of_summable_inv hz hsz (Finset.mem_Icc.mp hq).1)
    (fun k ↦ hs0.prod_factor k) hs0.prod

end Papers.arxiv_2104_13223
