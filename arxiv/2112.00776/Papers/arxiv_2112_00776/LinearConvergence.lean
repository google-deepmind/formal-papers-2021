module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamed Sadeghi, Sebastian Banert, Pontus
   Giselsson, "Forward--Backward Splitting with Deviations for Monotone Inclusions",
   arXiv:2112.00776 (v2), https://arxiv.org/abs/2112.00776. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_00776.WeakConvergence

import Mathlib.Topology.MetricSpace.Bounded

/-!
# $M$-Metric Subregularity and Linear Convergence

This module formalizes Section 4.1 (Definition 1, Lemma 3, and Theorem 2) of
*Forward--Backward Splitting with Deviations for Monotone Inclusions* (`arXiv:2112.00776v2`)
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2112_00776.IsMetricSubregular` and
  `Papers.arxiv_2112_00776.IsGlobalMetricSubregular`: Definition 1 (`def:metric_subreg`),
  $M$-metric subregularity at $(\bar{x}, \bar{y}) \in \mathrm{gra}(T)$ and its global
  neighborhood variant ($\mathcal{U} = H$).
- `Papers.arxiv_2112_00776.metricNorm_linComb_sq_le`: Lemma 3 (`lem:x-p-u-v-ell-estimation`),
  estimating $\|\mathfrak{a}_n(p_n - x_n) + \mathfrak{b}_n u_n + \mathfrak{c}_n v_n\|_M^2$
  in terms of $\ell_n^2$ and $\ell_{n-1}^2$.
- `Papers.arxiv_2112_00776.metricInfDist_sq_lyapunov_of_one_le` and
  `Papers.arxiv_2112_00776.half_metricInfDist_sq_le_proj_add`: distance Lyapunov inequality
  (`eq:Lyapunov3`) and $M$-metric projection inequality onto $\mathrm{zer}(A + C)$.
- `Papers.arxiv_2112_00776.lin_conv_of_isGlobalMetricSubregular`,
  `Papers.arxiv_2112_00776.lin_conv_of_finiteDimensional`, and
  `Papers.arxiv_2112_00776.thm_linear_convergence`: Theorem 2 (`thm:lin_conv`), establishing
  linear contraction of $\mathrm{dist}_M^2(x_n, \mathrm{zer}(A + C)) + (1 - \delta)\ell_{n-1}^2$
  and $R$-linear strong convergence $x_n \to x^\star \in \mathrm{zer}(A + C)$ in both the
  global subregularity and finite-dimensional settings.
- `Papers.arxiv_2112_00776.exists_nontrivial_fbDevSeq_linear_convergence`: non-degenerate
  Hilbert-space witness with $M \neq \mathrm{Id}$, nonzero initial point, and nonzero deviations.

## Source correspondence

- `ms.tex` (`arXiv:2112.00776v2`), Section 4.1 (lines 661–824):
  `def:metric_subreg`, `thm:lin_conv`, `eq:Lyapunov3`, `eq:xn-delta-estimation`,
  `lem:x-p-u-v-ell-estimation`, `eq:linear-delta`, `eq:xn-ell-estimation`, and `eq:linear-Cauchy`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_00776

open Filter Topology Set
open scoped InnerProductSpace

section MetricSubregularity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Definition 1 (`def:metric_subreg`): a set-valued operator $T : H \to \mathcal{P}(H)$ is
$M$-metrically subregular at $\bar{x}$ for $\bar{y}$ if $(\bar{x}, \bar{y}) \in \mathrm{gra}(T)$
and there exist $\kappa \ge 0$ and neighborhoods $\mathcal{U}$ of $\bar{x}$ and $\mathcal{V}$ of
$\bar{y}$ such that $\mathrm{dist}_M(x, T^{-1}(\bar{y})) \le \kappa \| \bar{y} - w \|_{M^{-1}}$
for all $x \in \mathcal{U}$ and $w \in T(x) \cap \mathcal{V}$. -/
def IsMetricSubregular (M : H →L[ℝ] H) (T : H → Set H) (xBar yBar : H) : Prop :=
  (xBar, yBar) ∈ MonotoneOperator.graph T ∧
    ∃ (κ : ℝ) (U V : Set H), 0 ≤ κ ∧ U ∈ 𝓝 xBar ∧ V ∈ 𝓝 yBar ∧
      ∀ x ∈ U, ∀ w ∈ T x ∩ V,
        MonotoneOperator.metricInfDist M x (MonotoneOperator.opInv T yBar) ≤
          κ * MonotoneOperator.metricNorm (metricInv M) (yBar - w)

/-- Definitional unfolding of `IsMetricSubregular`. -/
theorem isMetricSubregular_def (M : H →L[ℝ] H) (T : H → Set H) (xBar yBar : H) :
    IsMetricSubregular M T xBar yBar =
      ((xBar, yBar) ∈ MonotoneOperator.graph T ∧
        ∃ (κ : ℝ) (U V : Set H), 0 ≤ κ ∧ U ∈ 𝓝 xBar ∧ V ∈ 𝓝 yBar ∧
          ∀ x ∈ U, ∀ w ∈ T x ∩ V,
            MonotoneOperator.metricInfDist M x (MonotoneOperator.opInv T yBar) ≤
              κ * MonotoneOperator.metricNorm (metricInv M) (yBar - w)) := by
  rfl

/-- Logical characterization of `IsMetricSubregular`. -/
@[simp]
theorem isMetricSubregular_iff {M : H →L[ℝ] H} {T : H → Set H} {xBar yBar : H} :
    IsMetricSubregular M T xBar yBar ↔
      (xBar, yBar) ∈ MonotoneOperator.graph T ∧
        ∃ (κ : ℝ) (U V : Set H), 0 ≤ κ ∧ U ∈ 𝓝 xBar ∧ V ∈ 𝓝 yBar ∧
          ∀ x ∈ U, ∀ w ∈ T x ∩ V,
            MonotoneOperator.metricInfDist M x (MonotoneOperator.opInv T yBar) ≤
              κ * MonotoneOperator.metricNorm (metricInv M) (yBar - w) :=
  Iff.rfl

/-- Global $M$-metric subregularity (`thm:lin_conv`, infinite-dimensional hypothesis): the
neighborhood $\mathcal{U}$ in Definition 1 can be taken to be the whole space $H$. -/
def IsGlobalMetricSubregular (M : H →L[ℝ] H) (T : H → Set H) (xBar yBar : H) : Prop :=
  (xBar, yBar) ∈ MonotoneOperator.graph T ∧
    ∃ (κ : ℝ) (V : Set H), 0 ≤ κ ∧ V ∈ 𝓝 yBar ∧
      ∀ x : H, ∀ w ∈ T x ∩ V,
        MonotoneOperator.metricInfDist M x (MonotoneOperator.opInv T yBar) ≤
          κ * MonotoneOperator.metricNorm (metricInv M) (yBar - w)

/-- Definitional unfolding of `IsGlobalMetricSubregular`. -/
theorem isGlobalMetricSubregular_def (M : H →L[ℝ] H) (T : H → Set H) (xBar yBar : H) :
    IsGlobalMetricSubregular M T xBar yBar =
      ((xBar, yBar) ∈ MonotoneOperator.graph T ∧
        ∃ (κ : ℝ) (V : Set H), 0 ≤ κ ∧ V ∈ 𝓝 yBar ∧
          ∀ x : H, ∀ w ∈ T x ∩ V,
            MonotoneOperator.metricInfDist M x (MonotoneOperator.opInv T yBar) ≤
              κ * MonotoneOperator.metricNorm (metricInv M) (yBar - w)) := by
  rfl

/-- Logical characterization of `IsGlobalMetricSubregular`. -/
@[simp]
theorem isGlobalMetricSubregular_iff {M : H →L[ℝ] H} {T : H → Set H} {xBar yBar : H} :
    IsGlobalMetricSubregular M T xBar yBar ↔
      (xBar, yBar) ∈ MonotoneOperator.graph T ∧
        ∃ (κ : ℝ) (V : Set H), 0 ≤ κ ∧ V ∈ 𝓝 yBar ∧
          ∀ x : H, ∀ w ∈ T x ∩ V,
            MonotoneOperator.metricInfDist M x (MonotoneOperator.opInv T yBar) ≤
              κ * MonotoneOperator.metricNorm (metricInv M) (yBar - w) :=
  Iff.rfl

/-- Global $M$-metric subregularity implies $M$-metric subregularity with $\mathcal{U} = H$. -/
theorem IsGlobalMetricSubregular.isMetricSubregular {M : H →L[ℝ] H} {T : H → Set H}
    {xBar yBar : H} (h : IsGlobalMetricSubregular M T xBar yBar) :
    IsMetricSubregular M T xBar yBar := by
  obtain ⟨hgra, κ, V, hκ, hV, hsub⟩ := h
  exact ⟨hgra, κ, univ, V, hκ, Filter.univ_mem, hV, fun x _ w hw ↦ hsub x w hw⟩

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- At $\bar{y} = 0$, the relational inverse $T^{-1}(0)$ coincides with $\mathrm{zer}(T)$. -/
theorem opInv_zero_eq_zeroSet (T : H → Set H) :
    MonotoneOperator.opInv T 0 = MonotoneOperator.zeroSet T :=
  rfl

end MetricSubregularity

section LemmaThree

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Uniform bound on $|\lambda_n \gamma_n \beta / (2 - \lambda_n \gamma_n \beta)|$ under
`IsParameterSeq`. -/
private theorem abs_uDevCoeff_le {β ε : ℝ} {ζ lam γ : ℕ → ℝ} (hβ : 0 < β)
    (hp : IsParameterSeq β ε ζ lam γ) (n : ℕ) :
    |lam n * γ n * β / (2 - lam n * γ n * β)| ≤ 16 / (ε ^ 2 * β) := by
  have hε_pos := hp.ε_pos
  have hgb_pos : 0 < γ n * β := mul_pos (hp.γ_pos n) hβ
  have hgb_le : γ n * β ≤ 4 := by linarith [hp.γ_mul_β_le hβ n]
  have hlam_pos : 0 < lam n := hp.lam_pos n
  have hlam_lt : lam n < 2 := hp.lam_lt_two hβ n
  have hd2_pos : 0 < 2 - lam n * γ n * β := hp.denom_two_pos hβ n
  have hd2_ge : ε ^ 2 * β / 2 ≤ 2 - lam n * γ n * β := hp.denom_two_ge hβ n
  have hnum_pos : 0 < lam n * γ n * β := by nlinarith
  have hnum_le : lam n * γ n * β ≤ 8 := by nlinarith
  rw [abs_of_nonneg (div_nonneg hnum_pos.le hd2_pos.le),
    div_le_div_iff₀ hd2_pos (by positivity)]
  nlinarith

/-- Uniform bound on $|2(1 - \lambda_n) / (4 - 2\lambda_n - \gamma_n \beta)|$ under
`IsParameterSeq`. -/
private theorem abs_vDevCoeff_le {β ε : ℝ} {ζ lam γ : ℕ → ℝ} (hβ : 0 < β)
    (hp : IsParameterSeq β ε ζ lam γ) (n : ℕ) :
    |2 * (1 - lam n) / (4 - 2 * lam n - γ n * β)| ≤ 2 / ε := by
  have hε_pos := hp.ε_pos
  have hd1_pos : 0 < 4 - 2 * lam n - γ n * β := hp.denom_one_pos n
  have hd1_ge : ε ≤ 4 - 2 * lam n - γ n * β := hp.denom_one_ge n
  have hlam_pos : 0 < lam n := hp.lam_pos n
  have hlam_lt : lam n < 2 := hp.lam_lt_two hβ n
  have hnum : |2 * (1 - lam n)| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith
  rw [abs_div, abs_of_pos hd1_pos, div_le_div_iff₀ hd1_pos hε_pos]
  nlinarith

/-- Lemma 3 (`lem:x-p-u-v-ell-estimation`): for bounded real sequences
$(\mathfrak{a}_n), (\mathfrak{b}_n), (\mathfrak{c}_n)$, there exist $c_1, c_2 > 0$ such that
$\|\mathfrak{a}_n(p_n - x_n) + \mathfrak{b}_n u_n + \mathfrak{c}_n v_n\|_M^2
\le c_1 \ell_n^2 + c_2 \ell_{n-1}^2$ for all $n \ge 1$. -/
theorem metricNorm_linComb_sq_le {M : H →L[ℝ] H} {lMin lMax β ε : ℝ}
    (hM : MonotoneOperator.IsMetricOperator M lMin lMax) (hβ : 0 < β)
    {A : H → Set H} {C : H → H} {ζ lam γ : ℕ → ℝ}
    (hp : IsParameterSeq β ε ζ lam γ)
    {x y z p u v : ℕ → H} (halg : IsFBDevSeq M A C β ζ lam γ x y z p u v)
    {a b c : ℕ → ℝ}
    (ha : ∃ Ba : ℝ, ∀ n : ℕ, |a n| ≤ Ba)
    (hb : ∃ Bb : ℝ, ∀ n : ℕ, |b n| ≤ Bb)
    (hc : ∃ Bc : ℝ, ∀ n : ℕ, |c n| ≤ Bc) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ {n : ℕ}, 1 ≤ n →
      MonotoneOperator.metricNorm M (a n • (p n - x n) + b n • u n + c n • v n) ^ 2 ≤
        c₁ * ellSq M β (lam n) (γ n) (x n) (p n) (u n) (v n) +
        c₂ *
          ellSq M β (lam (n - 1)) (γ (n - 1)) (x (n - 1)) (p (n - 1)) (u (n - 1)) (v (n - 1)) := by
  obtain ⟨Ba, hBa⟩ := ha
  obtain ⟨Bb, hBb⟩ := hb
  obtain ⟨Bc, hBc⟩ := hc
  have hε_pos := hp.ε_pos
  have hBa_nn : 0 ≤ Ba := (abs_nonneg (a 0)).trans (hBa 0)
  have hBb_nn : 0 ≤ Bb := (abs_nonneg (b 0)).trans (hBb 0)
  have hBc_nn : 0 ≤ Bc := (abs_nonneg (c 0)).trans (hBc 0)
  let α₁ : ℕ → ℝ := fun n ↦ lam n * γ n * β / (2 - lam n * γ n * β)
  let α₂ : ℕ → ℝ := fun n ↦ 2 * (1 - lam n) / (4 - 2 * lam n - γ n * β)
  let w : ℕ → H := fun n ↦ p n - x n + α₁ n • u n - α₂ n • v n
  obtain ⟨Bu, hBu_nn, hBu_eq⟩ :
      ∃ Bu : ℝ, 0 ≤ Bu ∧ Bu = Bb + Ba * (16 / (ε ^ 2 * β)) :=
    ⟨Bb + Ba * (16 / (ε ^ 2 * β)), by positivity, rfl⟩
  obtain ⟨Bv, hBv_nn, hBv_eq⟩ :
      ∃ Bv : ℝ, 0 ≤ Bv ∧ Bv = Bc + Ba * (2 / ε) :=
    ⟨Bc + Ba * (2 / ε), by positivity, rfl⟩
  obtain ⟨D, hD_nn, hD1, hD2⟩ :
      ∃ D : ℝ, 0 ≤ D ∧
        4 * Bu ^ 2 / (ε ^ 2 * β / 2) ≤ D ∧
        4 * Bv ^ 2 / (ε ^ 3 * β / 8) ≤ D :=
    ⟨max (4 * Bu ^ 2 / (ε ^ 2 * β / 2)) (4 * Bv ^ 2 / (ε ^ 3 * β / 8)),
      le_max_of_le_left (by positivity), le_max_left _ _, le_max_right _ _⟩
  refine ⟨4 * Ba ^ 2 / ε ^ 2 + 1, D + 1, by positivity, by positivity, ?_⟩
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel]
  have hdecomp :
      a (m + 1) • (p (m + 1) - x (m + 1)) + b (m + 1) • u (m + 1) + c (m + 1) • v (m + 1) =
        a (m + 1) • w (m + 1) +
          ((b (m + 1) - a (m + 1) * α₁ (m + 1)) • u (m + 1) +
            (c (m + 1) + a (m + 1) * α₂ (m + 1)) • v (m + 1)) := by
    simp only [w, smul_add, smul_sub, sub_smul, add_smul, smul_smul]
    abel
  have hy1 := young_metricNorm_add_sq hM zero_lt_one (a (m + 1) • w (m + 1))
    ((b (m + 1) - a (m + 1) * α₁ (m + 1)) • u (m + 1) +
      (c (m + 1) + a (m + 1) * α₂ (m + 1)) • v (m + 1))
  have hy2 := young_metricNorm_add_sq hM zero_lt_one
    ((b (m + 1) - a (m + 1) * α₁ (m + 1)) • u (m + 1))
    ((c (m + 1) + a (m + 1) * α₂ (m + 1)) • v (m + 1))
  norm_num at hy1 hy2
  simp only [MonotoneOperator.metricNorm_smul, mul_pow, sq_abs, ← mul_assoc] at hy1 hy2
  have hquad :
      MonotoneOperator.metricNorm M
        (a (m + 1) • (p (m + 1) - x (m + 1)) + b (m + 1) • u (m + 1) + c (m + 1) • v (m + 1)) ^ 2 ≤
      2 * (a (m + 1)) ^ 2 * MonotoneOperator.metricNorm M (w (m + 1)) ^ 2 +
      4 * (b (m + 1) - a (m + 1) * α₁ (m + 1)) ^ 2 * MonotoneOperator.metricNorm M (u (m + 1)) ^ 2 +
      4 * (c (m + 1) + a (m + 1) * α₂ (m + 1)) ^ 2 *
        MonotoneOperator.metricNorm M (v (m + 1)) ^ 2 := by
    rw [hdecomp]
    linarith
  have ha_sq : a (m + 1) ^ 2 ≤ Ba ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hBa (m + 1)) 2
  have hbu_abs : |b (m + 1) - a (m + 1) * α₁ (m + 1)| ≤ Bu := by
    rw [hBu_eq]
    calc
      |b (m + 1) - a (m + 1) * α₁ (m + 1)| ≤ |b (m + 1)| + |a (m + 1) * α₁ (m + 1)| :=
        abs_sub _ _
      _ = |b (m + 1)| + |a (m + 1)| * |α₁ (m + 1)| := by rw [abs_mul]
      _ ≤ Bb + Ba * (16 / (ε ^ 2 * β)) :=
        add_le_add (hBb (m + 1))
          (mul_le_mul (hBa (m + 1)) (abs_uDevCoeff_le hβ hp (m + 1))
            (abs_nonneg _) hBa_nn)
  have hbv_abs : |c (m + 1) + a (m + 1) * α₂ (m + 1)| ≤ Bv := by
    rw [hBv_eq]
    calc
      |c (m + 1) + a (m + 1) * α₂ (m + 1)| ≤ |c (m + 1)| + |a (m + 1) * α₂ (m + 1)| :=
        abs_add_le _ _
      _ = |c (m + 1)| + |a (m + 1)| * |α₂ (m + 1)| := by rw [abs_mul]
      _ ≤ Bc + Ba * (2 / ε) :=
        add_le_add (hBc (m + 1))
          (mul_le_mul (hBa (m + 1)) (abs_vDevCoeff_le hβ hp (m + 1))
            (abs_nonneg _) hBa_nn)
  have hbu_sq : (b (m + 1) - a (m + 1) * α₁ (m + 1)) ^ 2 ≤ Bu ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hbu_abs 2
  have hbv_sq : (c (m + 1) + a (m + 1) * α₂ (m + 1)) ^ 2 ≤ Bv ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hbv_abs 2
  have hw_le :
      MonotoneOperator.metricNorm M (w (m + 1)) ^ 2 ≤
        (2 / ε ^ 2) *
          ellSq M β (lam (m + 1)) (γ (m + 1)) (x (m + 1)) (p (m + 1)) (u (m + 1)) (v (m + 1)) := by
    rw [ellSq_def]
    have hcoeff := hp.ellCoeff_ge (m + 1)
    have h1 : (ε ^ 2 / 2) * MonotoneOperator.metricNorm M (w (m + 1)) ^ 2 ≤
        (lam (m + 1) * (4 - 2 * lam (m + 1) - γ (m + 1) * β) / 2) *
          MonotoneOperator.metricNorm M (w (m + 1)) ^ 2 :=
      mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 / ε ^ 2)
    have hcancel : (2 / ε ^ 2) * (ε ^ 2 / 2) = 1 := by field_simp [hε_pos.ne']
    rwa [← mul_assoc, hcancel, one_mul] at hmul
  have he_succ_nn :=
    ellSq_nonneg (M := M) hp (m + 1) (x (m + 1)) (p (m + 1)) (u (m + 1)) (v (m + 1))
  have he_nn := ellSq_nonneg (M := M) hp m (x m) (p m) (u m) (v m)
  have hterm1 :
      2 * (a (m + 1)) ^ 2 * MonotoneOperator.metricNorm M (w (m + 1)) ^ 2 ≤
        (4 * Ba ^ 2 / ε ^ 2 + 1) *
          ellSq M β (lam (m + 1)) (γ (m + 1)) (x (m + 1)) (p (m + 1)) (u (m + 1)) (v (m + 1)) := by
    have h1 : 2 * (a (m + 1)) ^ 2 * MonotoneOperator.metricNorm M (w (m + 1)) ^ 2 ≤
        2 * Ba ^ 2 * ((2 / ε ^ 2) *
          ellSq M β (lam (m + 1)) (γ (m + 1)) (x (m + 1)) (p (m + 1)) (u (m + 1)) (v (m + 1))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left ha_sq zero_le_two) hw_le (sq_nonneg _) (by positivity)
    have h2 : 2 * Ba ^ 2 * (2 / ε ^ 2) = 4 * Ba ^ 2 / ε ^ 2 := by ring
    nlinarith
  have hcu_pos : 0 < ε ^ 2 * β / 2 := by positivity
  have hcv_pos : 0 < ε ^ 3 * β / 8 := by positivity
  have hu_bound :
      4 * Bu ^ 2 * MonotoneOperator.metricNorm M (u (m + 1)) ^ 2 ≤
        D * ((lam (m + 1) * γ (m + 1) * β / (2 - lam (m + 1) * γ (m + 1) * β)) *
          MonotoneOperator.metricNorm M (u (m + 1)) ^ 2) := by
    have h1 : 4 * Bu ^ 2 ≤ D * (ε ^ 2 * β / 2) := (div_le_iff₀ hcu_pos).mp hD1
    have h2 : D * (ε ^ 2 * β / 2) ≤
        D * (lam (m + 1) * γ (m + 1) * β / (2 - lam (m + 1) * γ (m + 1) * β)) :=
      mul_le_mul_of_nonneg_left (hp.uCoeff_ge hβ (m + 1)) hD_nn
    exact (mul_le_mul_of_nonneg_right (h1.trans h2) (sq_nonneg _)).trans_eq (mul_assoc _ _ _)
  have hv_bound :
      4 * Bv ^ 2 * MonotoneOperator.metricNorm M (v (m + 1)) ^ 2 ≤
        D * ((lam (m + 1) * (2 - lam (m + 1) * γ (m + 1) * β) /
          (4 - 2 * lam (m + 1) - γ (m + 1) * β)) *
          MonotoneOperator.metricNorm M (v (m + 1)) ^ 2) := by
    have h1 : 4 * Bv ^ 2 ≤ D * (ε ^ 3 * β / 8) := (div_le_iff₀ hcv_pos).mp hD2
    have h2 : D * (ε ^ 3 * β / 8) ≤
        D * (lam (m + 1) * (2 - lam (m + 1) * γ (m + 1) * β) /
          (4 - 2 * lam (m + 1) - γ (m + 1) * β)) :=
      mul_le_mul_of_nonneg_left (hp.vCoeff_ge hβ (m + 1)) hD_nn
    exact (mul_le_mul_of_nonneg_right (h1.trans h2) (sq_nonneg _)).trans_eq (mul_assoc _ _ _)
  have hdev := halg.dev_bound m
  have hζ_le_one : ζ m ≤ 1 := by linarith [hp.ζ_le m]
  have hterm23 :
      4 * (b (m + 1) - a (m + 1) * α₁ (m + 1)) ^ 2 * MonotoneOperator.metricNorm M (u (m + 1)) ^ 2 +
      4 * (c (m + 1) + a (m + 1) * α₂ (m + 1)) ^ 2 * MonotoneOperator.metricNorm M (v (m + 1)) ^ 2 ≤
        (D + 1) * ellSq M β (lam m) (γ m) (x m) (p m) (u m) (v m) := by
    have hbu_mul :
        4 * (b (m + 1) - a (m + 1) * α₁ (m + 1)) ^ 2 *
            MonotoneOperator.metricNorm M (u (m + 1)) ^ 2 ≤
          4 * Bu ^ 2 * MonotoneOperator.metricNorm M (u (m + 1)) ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbu_sq (by norm_num)) (sq_nonneg _)
    have hbv_mul :
        4 * (c (m + 1) + a (m + 1) * α₂ (m + 1)) ^ 2 *
            MonotoneOperator.metricNorm M (v (m + 1)) ^ 2 ≤
          4 * Bv ^ 2 * MonotoneOperator.metricNorm M (v (m + 1)) ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbv_sq (by norm_num)) (sq_nonneg _)
    have hsum_dev := mul_le_mul_of_nonneg_left hdev hD_nn
    rw [mul_add] at hsum_dev
    have hζ_mul : D * (ζ m * ellSq M β (lam m) (γ m) (x m) (p m) (u m) (v m)) ≤
        (D + 1) * ellSq M β (lam m) (γ m) (x m) (p m) (u m) (v m) := by
      have h1 : ζ m * ellSq M β (lam m) (γ m) (x m) (p m) (u m) (v m) ≤
          1 * ellSq M β (lam m) (γ m) (x m) (p m) (u m) (v m) :=
        mul_le_mul_of_nonneg_right hζ_le_one he_nn
      calc
        D * (ζ m * ellSq M β (lam m) (γ m) (x m) (p m) (u m) (v m)) ≤
            D * (1 * ellSq M β (lam m) (γ m) (x m) (p m) (u m) (v m)) :=
          mul_le_mul_of_nonneg_left h1 hD_nn
        _ = D * ellSq M β (lam m) (γ m) (x m) (p m) (u m) (v m) := by rw [one_mul]
        _ ≤ (D + 1) * ellSq M β (lam m) (γ m) (x m) (p m) (u m) (v m) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) he_nn
    exact (add_le_add hbu_mul hbv_mul).trans
      ((add_le_add hu_bound hv_bound).trans (hsum_dev.trans hζ_mul))
  exact hquad.trans (by
    rw [add_assoc]
    exact add_le_add hterm1 hterm23)

end LemmaThree

section DistanceAndProjectionHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Distance Lyapunov inequality (`eq:Lyapunov3`): for all $n \ge 1$,
$\mathrm{dist}_M^2(x_{n+1}, \mathrm{zer}(A+C)) + \ell_n^2
\le \mathrm{dist}_M^2(x_n, \mathrm{zer}(A+C)) + \zeta_{n-1} \ell_{n-1}^2$. -/
theorem metricInfDist_sq_lyapunov_of_one_le {M : H →L[ℝ] H} {lMin lMax β ε : ℝ}
    (hM : MonotoneOperator.IsMetricOperator M lMin lMax) (hβ : 0 < β)
    {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    {C : H → H} (hC : IsMetricCocoercive M (1 / β) C)
    (hzer :
      (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C))).Nonempty)
    {ζ lam γ : ℕ → ℝ} (hp : IsParameterSeq β ε ζ lam γ)
    {x y z p u v : ℕ → H} (halg : IsFBDevSeq M A C β ζ lam γ x y z p u v)
    {n : ℕ} (hn : 1 ≤ n) :
    MonotoneOperator.metricInfDist M (x (n + 1))
        (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C))) ^ 2 +
      ellSq M β (lam n) (γ n) (x n) (p n) (u n) (v n) ≤
    MonotoneOperator.metricInfDist M (x n)
        (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C))) ^ 2 +
      ζ (n - 1) *
        ellSq M β (lam (n - 1)) (γ (n - 1)) (x (n - 1)) (p (n - 1)) (u (n - 1)) (v (n - 1)) := by
  set S := MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C))
  have hAC :
      MonotoneOperator.IsMaximalMonotone (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C)) :=
    hC.isMaximalMonotone_opAdd hM hβ hA
  set xnStar := MonotoneOperator.metricProj M S (x n)
  have hxn_mem : xnStar ∈ S :=
    MonotoneOperator.metricProj_mem hM hzer hAC.isClosed_zeroSet hAC.convex_zeroSet (x n)
  have hxn_eq :
      MonotoneOperator.metricNorm M (x n - xnStar) = MonotoneOperator.metricInfDist M (x n) S :=
    MonotoneOperator.metricNorm_sub_metricProj_eq_metricInfDist hM hzer hAC.isClosed_zeroSet
      hAC.convex_zeroSet (x n)
  have hxnext_le :
      MonotoneOperator.metricInfDist M (x (n + 1)) S ^ 2 ≤
        MonotoneOperator.metricNorm M (x (n + 1) - xnStar) ^ 2 :=
    pow_le_pow_left₀ (MonotoneOperator.metricInfDist_nonneg M _ _)
      (MonotoneOperator.metricInfDist_le_metricNorm M hxn_mem) 2
  have hlyap := lyapunov_ineq_main_of_one_le hM hβ hA hC hp halg hxn_mem hn
  rw [hxn_eq] at hlyap
  linarith

/-- Projection inequality (`ms.tex` lines 720–730): for any nonempty closed convex set
$S \subseteq H$ and any $x, p \in H$,
$\frac{1}{2}\mathrm{dist}_M^2(x, S) \le \mathrm{dist}_M^2(p, S) + 2\|p - x\|_M^2$. -/
theorem half_metricInfDist_sq_le_proj_add {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : MonotoneOperator.IsMetricOperator M lMin lMax)
    {S : Set H} (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    (x p : H) :
    (1 / 2 : ℝ) * MonotoneOperator.metricInfDist M x S ^ 2 ≤
      MonotoneOperator.metricInfDist M p S ^ 2 + 2 * MonotoneOperator.metricNorm M (p - x) ^ 2 := by
  obtain ⟨hx_mem, hx_vi⟩ := MonotoneOperator.metricProj_spec hM hS_ne hS_closed hS_conv x
  obtain ⟨hp_mem, _⟩ := MonotoneOperator.metricProj_spec hM hS_ne hS_closed hS_conv p
  set xStar := MonotoneOperator.metricProj M S x
  set pStar := MonotoneOperator.metricProj M S p
  have hx_eq : MonotoneOperator.metricNorm M (x - xStar) = MonotoneOperator.metricInfDist M x S :=
    MonotoneOperator.metricNorm_sub_metricProj_eq_metricInfDist hM hS_ne hS_closed hS_conv x
  have hp_eq : MonotoneOperator.metricNorm M (p - pStar) = MonotoneOperator.metricInfDist M p S :=
    MonotoneOperator.metricNorm_sub_metricProj_eq_metricInfDist hM hS_ne hS_closed hS_conv p
  have hvi : 0 ≤ ⟪xStar - x, M (pStar - xStar)⟫_ℝ := by
    have h1 := hx_vi pStar hp_mem
    have h2 : ⟪M (x - xStar), pStar - xStar⟫_ℝ = -⟪xStar - x, M (pStar - xStar)⟫_ℝ := by
      rw [hM.inner_symm, show x - xStar = -(xStar - x) by abel, inner_neg_left]
    linarith
  have hpol := MonotoneOperator.metricNorm_sub_sq hM (p - pStar) (x - xStar)
  have hdecomp : ⟪p - pStar, M (x - xStar)⟫_ℝ =
      ⟪xStar - x, M (pStar - xStar)⟫_ℝ - ⟪xStar - x, M (p - x)⟫_ℝ +
        MonotoneOperator.metricNorm M (x - xStar) ^ 2 := by
    have h1 : ⟪-(pStar - xStar), M (x - xStar)⟫_ℝ = ⟪xStar - x, M (pStar - xStar)⟫_ℝ := by
      rw [inner_neg_left, show x - xStar = -(xStar - x) by abel, map_neg, inner_neg_right,
        neg_neg, hM.inner_comm]
    have h2 : ⟪p - x, M (x - xStar)⟫_ℝ = -⟪xStar - x, M (p - x)⟫_ℝ := by
      rw [show x - xStar = -(xStar - x) by abel, map_neg, inner_neg_right, hM.inner_comm]
    have h3 : ⟪x - xStar, M (x - xStar)⟫_ℝ = MonotoneOperator.metricNorm M (x - xStar) ^ 2 :=
      (MonotoneOperator.metricNorm_sq hM (x - xStar)).symm
    have hvec : p - pStar = -(pStar - xStar) + (p - x) + (x - xStar) := by abel
    rw [hvec, inner_add_left, inner_add_left, h1, h2, h3]
    ring
  have hnorm_rev :
      MonotoneOperator.metricNorm M (xStar - x) = MonotoneOperator.metricNorm M (x - xStar) := by
    rw [show xStar - x = -(x - xStar) by abel, MonotoneOperator.metricNorm_neg]
  have hyoung := young_inner_metric hM (by norm_num : (0 : ℝ) < 1 / 2) (xStar - x) (M (p - x))
  rw [metricNorm_metricInv_apply hM, hnorm_rev] at hyoung
  have hyoung' : ⟪xStar - x, M (p - x)⟫_ℝ ≤
      (1 / 4 : ℝ) * MonotoneOperator.metricNorm M (x - xStar) ^ 2 +
        MonotoneOperator.metricNorm M (p - x) ^ 2 := by
    linarith
  have hsq_nn : 0 ≤ MonotoneOperator.metricNorm M ((p - pStar) - (x - xStar)) ^ 2 := sq_nonneg _
  rw [← hx_eq, ← hp_eq]
  linarith

/-- Combining the subregularity inequality at $p_n$ with Lemma 1 (`eq:Delta-estimation`),
the projection inequality, and Lemma 3 yields $\frac{1}{2}\mathrm{dist}_M^2(x_n, S)
\le c_1 \ell_n^2 + c_2 \ell_{n-1}^2$ for all $n \ge 1$ with $p_n \in \mathcal{U}$ and
$\Delta_n \in \mathcal{V}$. -/
private theorem exists_half_metricInfDist_sq_le_of_mem_nhds {M : H →L[ℝ] H} {lMin lMax β ε : ℝ}
    (hM : MonotoneOperator.IsMetricOperator M lMin lMax) (hβ : 0 < β)
    {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    {C : H → H} (hC : IsMetricCocoercive M (1 / β) C)
    (hzer :
      (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C))).Nonempty)
    {ζ lam γ : ℕ → ℝ} (hp : IsParameterSeq β ε ζ lam γ)
    {x y z p u v : ℕ → H} (halg : IsFBDevSeq M A C β ζ lam γ x y z p u v)
    {κ : ℝ} (hκ : 0 ≤ κ) {U V : Set H}
    (hsub : ∀ w₀ ∈ U, ∀ w ∈ MonotoneOperator.opAdd A (MonotoneOperator.ofFun C) w₀ ∩ V,
      MonotoneOperator.metricInfDist M w₀
        (MonotoneOperator.opInv (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C)) 0) ≤
        κ * MonotoneOperator.metricNorm (metricInv M) (0 - w)) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ {n : ℕ}, 1 ≤ n →
      p n ∈ U → residualDelta M C (γ n) (y n) (z n) (p n) ∈ V →
      (1 / 2 : ℝ) * MonotoneOperator.metricInfDist M (x n)
          (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C))) ^ 2 ≤
        c₁ * ellSq M β (lam n) (γ n) (x n) (p n) (u n) (v n) +
        c₂ *
          ellSq M β (lam (n - 1)) (γ (n - 1)) (x (n - 1)) (p (n - 1)) (u (n - 1)) (v (n - 1)) := by
  have hε_pos := hp.ε_pos
  have hc1_bdd : ∀ n, |-(2 - β * γ n)| ≤ 2 := fun n ↦ by
    have hgb_pos : 0 < γ n * β := mul_pos (hp.γ_pos n) hβ
    have hgb_le : γ n * β ≤ 4 := by linarith [hp.γ_mul_β_le hβ n]
    rw [abs_neg, abs_le]
    constructor <;> linarith
  have hc2_bdd : ∀ n,
      |-(lam n * γ n * β * (2 - γ n * β) / (2 - lam n * γ n * β))| ≤ 32 / (ε ^ 2 * β) := fun n ↦ by
    have hgb_pos : 0 < γ n * β := mul_pos (hp.γ_pos n) hβ
    have hgb_le : γ n * β ≤ 4 := by linarith [hp.γ_mul_β_le hβ n]
    have h1 : |2 - γ n * β| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith
    have h2 : |lam n * γ n * β / (2 - lam n * γ n * β)| ≤ 16 / (ε ^ 2 * β) :=
      abs_uDevCoeff_le hβ hp n
    have hrew : -(lam n * γ n * β * (2 - γ n * β) / (2 - lam n * γ n * β)) =
        -((lam n * γ n * β / (2 - lam n * γ n * β)) * (2 - γ n * β)) := by ring
    rw [hrew, abs_neg, abs_mul]
    exact (mul_le_mul h2 h1 (abs_nonneg _) (by positivity)).trans_eq (by ring)
  obtain ⟨a₁, a₂, ha₁_pos, ha₂_pos, hq1⟩ :=
    metricNorm_linComb_sq_le hM hβ hp halg
      (a := fun n ↦ -(2 - β * γ n))
      (b := fun n ↦ -(lam n * γ n * β * (2 - γ n * β) / (2 - lam n * γ n * β)))
      (c := fun _ ↦ (2 : ℝ))
      ⟨2, hc1_bdd⟩ ⟨32 / (ε ^ 2 * β), hc2_bdd⟩ ⟨2, fun _ ↦ by norm_num⟩
  obtain ⟨b₁, b₂, hb₁_pos, hb₂_pos, hq2⟩ :=
    metricNorm_linComb_sq_le hM hβ hp halg
      (a := fun _ ↦ (-1 : ℝ)) (b := fun _ ↦ (1 : ℝ)) (c := fun _ ↦ (0 : ℝ))
      ⟨1, fun _ ↦ by norm_num⟩ ⟨1, fun _ ↦ by norm_num⟩ ⟨0, fun _ ↦ by norm_num⟩
  obtain ⟨d₁, d₂, hd₁_pos, hd₂_pos, hpx⟩ :=
    metricNorm_linComb_sq_le hM hβ hp halg
      (a := fun _ ↦ (1 : ℝ)) (b := fun _ ↦ (0 : ℝ)) (c := fun _ ↦ (0 : ℝ))
      ⟨1, fun _ ↦ by norm_num⟩ ⟨0, fun _ ↦ by norm_num⟩ ⟨0, fun _ ↦ by norm_num⟩
  let K₁ : ℝ := 2 * (κ / (2 * ε)) ^ 2
  let K₂ : ℝ := 2 * (β * κ / 2) ^ 2
  have hK₁_nn : 0 ≤ K₁ := by positivity
  have hK₂_nn : 0 ≤ K₂ := by positivity
  refine ⟨K₁ * a₁ + K₂ * b₁ + 2 * d₁ + 1, K₁ * a₂ + K₂ * b₂ + 2 * d₂ + 1,
    by positivity, by positivity, ?_⟩
  intro n hn hpU hΔV
  set S := MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C))
  have hAC :
      MonotoneOperator.IsMaximalMonotone (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C)) :=
    hC.isMaximalMonotone_opAdd hM hβ hA
  have hΔ_mem : residualDelta M C (γ n) (y n) (z n) (p n) ∈
      MonotoneOperator.opAdd A (MonotoneOperator.ofFun C) (p n) :=
    residualDelta_mem_opAdd hM hA halg n (hp.γ_pos n)
  have hdist_p :
      MonotoneOperator.metricInfDist M (p n) S ≤
        κ *
          MonotoneOperator.metricNorm (metricInv M)
            (residualDelta M C (γ n) (y n) (z n) (p n)) := by
    have h0 := hsub (p n) hpU _ ⟨hΔ_mem, hΔV⟩
    simpa only [opInv_zero_eq_zeroSet, zero_sub, MonotoneOperator.metricNorm_neg] using h0
  have hΔ_le := metricNorm_metricInv_residualDelta_le_expanded hM hβ hC hp halg n
  have hγ_inv : 1 / (2 * γ n) ≤ 1 / (2 * ε) :=
    one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 2 * ε) (by linarith [hp.γ_ge n])
  let v₁ : H :=
    (-(2 - β * γ n)) • (p n - x n) +
      (-(lam n * γ n * β * (2 - γ n * β) / (2 - lam n * γ n * β))) • u n + (2 : ℝ) • v n
  let v₂ : H := (-1 : ℝ) • (p n - x n) + (1 : ℝ) • u n + (0 : ℝ) • v n
  let v₃ : H := (1 : ℝ) • (p n - x n) + (0 : ℝ) • u n + (0 : ℝ) • v n
  have hv₁_eq :
      (2 - β * γ n) • (x n - p n) -
        (lam n * γ n * β * (2 - γ n * β) / (2 - lam n * γ n * β)) • u n + (2 : ℝ) • v n = v₁ := by
    dsimp only [v₁]
    rw [neg_smul, neg_smul, ← smul_neg, show -(p n - x n) = x n - p n by abel, sub_eq_add_neg]
  have hv₂_eq : x n - p n + u n = v₂ := by
    dsimp only [v₂]
    rw [neg_smul, one_smul, one_smul, zero_smul, add_zero, show -(p n - x n) = x n - p n by abel]
  have hv₃_eq : p n - x n = v₃ := by
    dsimp only [v₃]
    rw [one_smul, zero_smul, zero_smul, add_zero, add_zero]
  rw [hv₁_eq, hv₂_eq] at hΔ_le
  have hdist_p_lin :
      MonotoneOperator.metricInfDist M (p n) S ≤
        (κ / (2 * ε)) * MonotoneOperator.metricNorm M v₁ +
          (β * κ / 2) * MonotoneOperator.metricNorm M v₂ := by
    calc
      MonotoneOperator.metricInfDist M (p n) S ≤
          κ * ((1 / (2 * γ n)) * MonotoneOperator.metricNorm M v₁ +
            (β / 2) * MonotoneOperator.metricNorm M v₂) :=
        hdist_p.trans (mul_le_mul_of_nonneg_left hΔ_le hκ)
      _ ≤ κ * ((1 / (2 * ε)) * MonotoneOperator.metricNorm M v₁ +
            (β / 2) * MonotoneOperator.metricNorm M v₂) :=
        mul_le_mul_of_nonneg_left
          (add_le_add
            (mul_le_mul_of_nonneg_right hγ_inv (MonotoneOperator.metricNorm_nonneg M _)) le_rfl)
          hκ
      _ = (κ / (2 * ε)) * MonotoneOperator.metricNorm M v₁ +
            (β * κ / 2) * MonotoneOperator.metricNorm M v₂ := by ring
  have hdist_p_sq :
      MonotoneOperator.metricInfDist M (p n) S ^ 2 ≤
        K₁ * MonotoneOperator.metricNorm M v₁ ^ 2 +
          K₂ * MonotoneOperator.metricNorm M v₂ ^ 2 := by
    have hsq1 : MonotoneOperator.metricInfDist M (p n) S ^ 2 ≤
        ((κ / (2 * ε)) * MonotoneOperator.metricNorm M v₁ +
          (β * κ / 2) * MonotoneOperator.metricNorm M v₂) ^ 2 :=
      pow_le_pow_left₀ (MonotoneOperator.metricInfDist_nonneg M _ _) hdist_p_lin 2
    have hsq2 :
        ((κ / (2 * ε)) * MonotoneOperator.metricNorm M v₁ +
          (β * κ / 2) * MonotoneOperator.metricNorm M v₂) ^ 2 ≤
        K₁ * MonotoneOperator.metricNorm M v₁ ^ 2 +
          K₂ * MonotoneOperator.metricNorm M v₂ ^ 2 := by
      dsimp only [K₁, K₂]
      nlinarith [sq_nonneg ((κ / (2 * ε)) * MonotoneOperator.metricNorm M v₁ -
        (β * κ / 2) * MonotoneOperator.metricNorm M v₂)]
    exact hsq1.trans hsq2
  have hproj := half_metricInfDist_sq_le_proj_add hM hzer hAC.isClosed_zeroSet hAC.convex_zeroSet
    (x n) (p n)
  rw [hv₃_eq] at hproj
  have h1 := hq1 hn
  have h2 := hq2 hn
  have h3 := hpx hn
  have he_succ_nn := ellSq_nonneg (M := M) hp n (x n) (p n) (u n) (v n)
  have he_prev_nn :=
    ellSq_nonneg (M := M) hp (n - 1) (x (n - 1)) (p (n - 1)) (u (n - 1)) (v (n - 1))
  have hm1 := mul_le_mul_of_nonneg_left h1 hK₁_nn
  have hm2 := mul_le_mul_of_nonneg_left h2 hK₂_nn
  dsimp only [S] at hproj hdist_p_sq
  nlinarith

end DistanceAndProjectionHelpers

section ContractionAndConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Strict decrease on every transient step $n \ge 1$ whenever $0 < \delta < \epsilon$:
if $d_n + (1 - \delta)\ell_{n-1}^2 = 0$ then $d_{n+1} + (1 - \delta)\ell_n^2 = 0$, and if
$d_n + (1 - \delta)\ell_{n-1}^2 > 0$ then
$d_{n+1} + (1 - \delta)\ell_n^2 < d_n + (1 - \delta)\ell_{n-1}^2$. -/
private theorem transient_step_strict_lt {M : H →L[ℝ] H} {lMin lMax β ε δ : ℝ}
    (hM : MonotoneOperator.IsMetricOperator M lMin lMax) (hβ : 0 < β)
    {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    {C : H → H} (hC : IsMetricCocoercive M (1 / β) C)
    (hzer :
      (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C))).Nonempty)
    {ζ lam γ : ℕ → ℝ} (hp : IsParameterSeq β ε ζ lam γ)
    {x y z p u v : ℕ → H} (halg : IsFBDevSeq M A C β ζ lam γ x y z p u v)
    (hδ_pos : 0 < δ) (hδ_lt_ε : δ < ε) {n : ℕ} (hn : 1 ≤ n) :
    let S := MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C))
    let lhs := MonotoneOperator.metricInfDist M (x (n + 1)) S ^ 2 +
      (1 - δ) * ellSq M β (lam n) (γ n) (x n) (p n) (u n) (v n)
    let rhs := MonotoneOperator.metricInfDist M (x n) S ^ 2 +
      (1 - δ) *
        ellSq M β (lam (n - 1)) (γ (n - 1)) (x (n - 1)) (p (n - 1)) (u (n - 1)) (v (n - 1))
    (rhs = 0 → lhs = 0) ∧ (0 < rhs → lhs < rhs) := by
  intro S lhs rhs
  have hε_lt_one := hp.ε_lt_one
  have hδ_lt_one : δ < 1 := hδ_lt_ε.trans hε_lt_one
  have hlyap := metricInfDist_sq_lyapunov_of_one_le hM hβ hA hC hzer hp halg hn
  have he_curr_nn := ellSq_nonneg (M := M) hp n (x n) (p n) (u n) (v n)
  have he_prev_nn :=
    ellSq_nonneg (M := M) hp (n - 1) (x (n - 1)) (p (n - 1)) (u (n - 1)) (v (n - 1))
  have hd_curr_nn : 0 ≤ MonotoneOperator.metricInfDist M (x n) S ^ 2 := sq_nonneg _
  have hd_next_nn : 0 ≤ MonotoneOperator.metricInfDist M (x (n + 1)) S ^ 2 := sq_nonneg _
  have hlhs_nn : 0 ≤ lhs := add_nonneg hd_next_nn (mul_nonneg (by linarith) he_curr_nn)
  have hζ_le : ζ (n - 1) ≤ 1 - ε := hp.ζ_le (n - 1)
  have hlyap' :
      MonotoneOperator.metricInfDist M (x (n + 1)) S ^ 2 +
        ellSq M β (lam n) (γ n) (x n) (p n) (u n) (v n) ≤
      MonotoneOperator.metricInfDist M (x n) S ^ 2 +
        (1 - ε) *
          ellSq M β (lam (n - 1)) (γ (n - 1)) (x (n - 1)) (p (n - 1)) (u (n - 1)) (v (n - 1)) := by
    have hmul : ζ (n - 1) *
        ellSq M β (lam (n - 1)) (γ (n - 1)) (x (n - 1)) (p (n - 1)) (u (n - 1)) (v (n - 1)) ≤
        (1 - ε) *
          ellSq M β (lam (n - 1)) (γ (n - 1)) (x (n - 1)) (p (n - 1)) (u (n - 1)) (v (n - 1)) :=
      mul_le_mul_of_nonneg_right hζ_le he_prev_nn
    dsimp only [S] at *
    linarith
  refine ⟨fun hrhs0 ↦ ?_, fun hrhs_pos ↦ ?_⟩
  · have hd0 : MonotoneOperator.metricInfDist M (x n) S ^ 2 = 0 := by
      dsimp only [rhs] at hrhs0
      nlinarith
    have he0 :
        ellSq M β (lam (n - 1)) (γ (n - 1)) (x (n - 1)) (p (n - 1)) (u (n - 1)) (v (n - 1)) =
          0 := by
      dsimp only [rhs] at hrhs0
      nlinarith
    have hlhs_le : lhs ≤ 0 := by
      dsimp only [lhs]
      nlinarith
    exact le_antisymm hlhs_le hlhs_nn
  · by_cases he_prev_pos :
        0 < ellSq M β (lam (n - 1)) (γ (n - 1)) (x (n - 1)) (p (n - 1)) (u (n - 1)) (v (n - 1))
    · dsimp only [lhs, rhs]
      nlinarith
    · have he_prev_zero :
          ellSq M β (lam (n - 1)) (γ (n - 1)) (x (n - 1)) (p (n - 1)) (u (n - 1)) (v (n - 1)) = 0 :=
        le_antisymm (not_lt.mp he_prev_pos) he_prev_nn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      simp only [Nat.add_sub_cancel] at he_prev_zero rhs
      have hd_pos : 0 < MonotoneOperator.metricInfDist M (x (m + 1)) S ^ 2 := by
        dsimp only [rhs] at hrhs_pos
        simp only [Nat.add_sub_cancel] at hrhs_pos
        rwa [he_prev_zero, mul_zero, add_zero] at hrhs_pos
      have hdev := halg.dev_bound m
      rw [he_prev_zero, mul_zero] at hdev
      have hcu_pos : 0 < lam (m + 1) * γ (m + 1) * β / (2 - lam (m + 1) * γ (m + 1) * β) :=
        lt_of_lt_of_le (by have := hp.ε_pos; positivity) (hp.uCoeff_ge hβ (m + 1))
      have hcv_pos : 0 < lam (m + 1) * (2 - lam (m + 1) * γ (m + 1) * β) /
          (4 - 2 * lam (m + 1) - γ (m + 1) * β) :=
        lt_of_lt_of_le (by have := hp.ε_pos; positivity) (hp.vCoeff_ge hβ (m + 1))
      have hterm_u_nn :
          0 ≤ (lam (m + 1) * γ (m + 1) * β / (2 - lam (m + 1) * γ (m + 1) * β)) *
            MonotoneOperator.metricNorm M (u (m + 1)) ^ 2 :=
        mul_nonneg hcu_pos.le (sq_nonneg _)
      have hterm_v_nn :
          0 ≤ (lam (m + 1) * (2 - lam (m + 1) * γ (m + 1) * β) /
            (4 - 2 * lam (m + 1) - γ (m + 1) * β)) *
            MonotoneOperator.metricNorm M (v (m + 1)) ^ 2 :=
        mul_nonneg hcv_pos.le (sq_nonneg _)
      have hu_norm_zero : MonotoneOperator.metricNorm M (u (m + 1)) = 0 := by
        have hmul0 :
            (lam (m + 1) * γ (m + 1) * β / (2 - lam (m + 1) * γ (m + 1) * β)) *
              MonotoneOperator.metricNorm M (u (m + 1)) ^ 2 = 0 := by linarith
        exact sq_eq_zero_iff.mp
          ((eq_zero_or_eq_zero_of_mul_eq_zero hmul0).resolve_left hcu_pos.ne')
      have hv_norm_zero : MonotoneOperator.metricNorm M (v (m + 1)) = 0 := by
        have hmul0 :
            (lam (m + 1) * (2 - lam (m + 1) * γ (m + 1) * β) /
              (4 - 2 * lam (m + 1) - γ (m + 1) * β)) *
              MonotoneOperator.metricNorm M (v (m + 1)) ^ 2 = 0 := by linarith
        exact sq_eq_zero_iff.mp
          ((eq_zero_or_eq_zero_of_mul_eq_zero hmul0).resolve_left hcv_pos.ne')
      have hu_zero : u (m + 1) = 0 := (MonotoneOperator.metricNorm_eq_zero_iff hM).mp hu_norm_zero
      have hv_zero : v (m + 1) = 0 := (MonotoneOperator.metricNorm_eq_zero_iff hM).mp hv_norm_zero
      have hp_ne_x : p (m + 1) ≠ x (m + 1) := by
        intro hp_eq
        have hy_eq : y (m + 1) = x (m + 1) := by rw [halg.y_eq, hu_zero, add_zero]
        have hz_eq : z (m + 1) = x (m + 1) := by
          rw [halg.z_eq, hu_zero, hv_zero, smul_zero, add_zero, add_zero]
        have hΔ0 : residualDelta M C (γ (m + 1)) (y (m + 1)) (z (m + 1)) (p (m + 1)) = 0 := by
          rw [residualDelta_def, hy_eq, hz_eq, hp_eq, sub_self, smul_zero, sub_self, sub_zero]
        have hmemS : x (m + 1) ∈ S := by
          have hm := residualDelta_mem_opAdd hM hA halg (m + 1) (hp.γ_pos (m + 1))
          rwa [hΔ0, hp_eq, ← MonotoneOperator.mem_zeroSet_iff] at hm
        have hd0 : MonotoneOperator.metricInfDist M (x (m + 1)) S = 0 :=
          MonotoneOperator.metricInfDist_of_mem M hmemS
        rw [hd0, zero_pow two_ne_zero] at hd_pos
        exact lt_irrefl 0 hd_pos
      have he_curr_pos :
          0 < ellSq M β (lam (m + 1)) (γ (m + 1))
            (x (m + 1)) (p (m + 1)) (u (m + 1)) (v (m + 1)) := by
        rw [ellSq_def, hu_zero, hv_zero, smul_zero, smul_zero, add_zero, sub_zero]
        have hcoeff_pos : 0 < lam (m + 1) * (4 - 2 * lam (m + 1) - γ (m + 1) * β) / 2 :=
          lt_of_lt_of_le (by have := hp.ε_pos; positivity) (hp.ellCoeff_ge (m + 1))
        have hnorm_pos : 0 < MonotoneOperator.metricNorm M (p (m + 1) - x (m + 1)) := by
          refine lt_of_le_of_ne (MonotoneOperator.metricNorm_nonneg M _) (Ne.symm ?_)
          intro h0
          exact hp_ne_x (sub_eq_zero.mp ((MonotoneOperator.metricNorm_eq_zero_iff hM).mp h0))
        exact mul_pos hcoeff_pos (sq_pos_of_pos hnorm_pos)
      dsimp only [lhs, rhs]
      nlinarith

/-- Core contraction theorem from an eventual subregularity bound (`n ≥ n₀`): establishes Part (i)
with $1/2 \le q < 1$ and $0 < \delta < 1$. -/
private theorem linear_contraction_part_i_of_tail {M : H →L[ℝ] H} {lMin lMax β ε : ℝ}
    (hM : MonotoneOperator.IsMetricOperator M lMin lMax) (hβ : 0 < β)
    {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    {C : H → H} (hC : IsMetricCocoercive M (1 / β) C)
    (hzer :
      (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C))).Nonempty)
    {ζ lam γ : ℕ → ℝ} (hp : IsParameterSeq β ε ζ lam γ)
    {x y z p u v : ℕ → H} (halg : IsFBDevSeq M A C β ζ lam γ x y z p u v)
    {n₀ : ℕ} (hn₀ : 1 ≤ n₀) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (htail : ∀ {n : ℕ}, n₀ ≤ n →
      (1 / 2 : ℝ) * MonotoneOperator.metricInfDist M (x n)
          (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C))) ^ 2 ≤
        c₁ * ellSq M β (lam n) (γ n) (x n) (p n) (u n) (v n) +
        c₂ * ellSq M β (lam (n - 1)) (γ (n - 1)) (x (n - 1)) (p (n - 1)) (u (n - 1)) (v (n - 1))) :
    ∃ (q δ : ℝ), 1 / 2 ≤ q ∧ q < 1 ∧ 0 < δ ∧ δ < 1 ∧ ∀ {n : ℕ}, 1 ≤ n →
      MonotoneOperator.metricInfDist M (x (n + 1))
          (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C))) ^ 2 +
        (1 - δ) * ellSq M β (lam n) (γ n) (x n) (p n) (u n) (v n) ≤
      q * (MonotoneOperator.metricInfDist M (x n)
          (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C))) ^ 2 +
        (1 - δ) *
          ellSq M β (lam (n - 1)) (γ (n - 1)) (x (n - 1)) (p (n - 1)) (u (n - 1)) (v (n - 1))) := by
  have hε_pos := hp.ε_pos
  have hε_lt_one := hp.ε_lt_one
  let δ' : ℝ := min (ε / (1 + 2 * c₁ + 2 * c₂)) (min (1 / (2 * c₁)) (ε / (2 * c₁)))
  have hδ'_pos : 0 < δ' := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hδ'_le1 : δ' ≤ ε / (1 + 2 * c₁ + 2 * c₂) := min_le_left _ _
  have hδ'_le2 : δ' ≤ 1 / (2 * c₁) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ'_le3 : δ' ≤ ε / (2 * c₁) := (min_le_right _ _).trans (min_le_right _ _)
  let δ : ℝ := δ' * c₁
  have hδ_pos : 0 < δ := mul_pos hδ'_pos hc₁
  have hδ_le_half : δ ≤ 1 / 2 := by
    dsimp only [δ]
    calc
      δ' * c₁ ≤ (1 / (2 * c₁)) * c₁ := mul_le_mul_of_nonneg_right hδ'_le2 hc₁.le
      _ = 1 / 2 := by field_simp [hc₁.ne']
  have hδ_lt_one : δ < 1 := lt_of_le_of_lt hδ_le_half (by norm_num)
  have hδ_lt_ε : δ < ε := by
    dsimp only [δ]
    calc
      δ' * c₁ ≤ (ε / (2 * c₁)) * c₁ := mul_le_mul_of_nonneg_right hδ'_le3 hc₁.le
      _ = ε / 2 := by field_simp [hc₁.ne']
      _ < ε := by linarith
  have hδ'_lt_two : δ' < 2 := by
    calc
      δ' ≤ ε / (1 + 2 * c₁ + 2 * c₂) := hδ'_le1
      _ ≤ ε / 1 := div_le_div_of_nonneg_left hε_pos.le zero_lt_one (by linarith)
      _ = ε := div_one ε
      _ < 2 := by linarith
  let q₀ : ℝ := 1 - δ' / 2
  have hq₀_pos : 0 < q₀ := by dsimp only [q₀]; linarith
  have hq₀_lt_one : q₀ < 1 := by dsimp only [q₀]; linarith
  have hquad_coeff : 1 - ε + δ' * c₂ ≤ q₀ * (1 - δ) := by
    have hlin : (1 / 2 + c₁ + c₂) * δ' ≤ ε / 2 := by
      have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 1 + 2 * c₁ + 2 * c₂)).mp hδ'_le1
      linarith
    have hsq_pos : 0 ≤ (c₁ / 2) * δ' ^ 2 := by positivity
    dsimp only [q₀, δ]
    nlinarith
  set S := MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C))
  let lhs : ℕ → ℝ := fun n ↦
    MonotoneOperator.metricInfDist M (x (n + 1)) S ^ 2 +
      (1 - δ) * ellSq M β (lam n) (γ n) (x n) (p n) (u n) (v n)
  let rhs : ℕ → ℝ := fun n ↦
    MonotoneOperator.metricInfDist M (x n) S ^ 2 +
      (1 - δ) *
        ellSq M β (lam (n - 1)) (γ (n - 1)) (x (n - 1)) (p (n - 1)) (u (n - 1)) (v (n - 1))
  have hrhs_nn : ∀ n : ℕ, 0 ≤ rhs n := fun n ↦
    add_nonneg (sq_nonneg _)
      (mul_nonneg (by linarith)
        (ellSq_nonneg hp (n - 1) (x (n - 1)) (p (n - 1)) (u (n - 1)) (v (n - 1))))
  have htail_contr : ∀ {n : ℕ}, n₀ ≤ n → lhs n ≤ q₀ * rhs n := by
    intro n hn
    have hn1 : 1 ≤ n := hn₀.trans hn
    have hlyap := metricInfDist_sq_lyapunov_of_one_le hM hβ hA hC hzer hp halg hn1
    have hsub := htail hn
    have he_prev_nn :=
      ellSq_nonneg (M := M) hp (n - 1) (x (n - 1)) (p (n - 1)) (u (n - 1)) (v (n - 1))
    have hζ_le : ζ (n - 1) ≤ 1 - ε := hp.ζ_le (n - 1)
    have hmul_sub := mul_le_mul_of_nonneg_left hsub hδ'_pos.le
    have hmul_q := mul_le_mul_of_nonneg_right hquad_coeff he_prev_nn
    dsimp only [lhs, rhs, S, q₀, δ] at *
    nlinarith
  let r : ℕ → ℝ := fun n ↦ if rhs n = 0 then 0 else lhs n / rhs n
  have hr_lt_one : ∀ {n : ℕ}, 1 ≤ n → r n < 1 := by
    intro n hn
    have htrans := transient_step_strict_lt hM hβ hA hC hzer hp halg hδ_pos hδ_lt_ε hn
    dsimp only [r]
    by_cases hr0 : rhs n = 0
    · simp [hr0]
    · simp only [hr0, ↓reduceIte]
      have hrpos : 0 < rhs n := lt_of_le_of_ne (hrhs_nn n) (Ne.symm hr0)
      exact (div_lt_one hrpos).mpr (htrans.2 hrpos)
  let s := insert 0 (Finset.Ico 1 n₀)
  have hs_ne : s.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  let r' : ℕ → ℝ := fun n ↦ if n = 0 then 0 else r n
  let q_trans : ℝ := s.sup' hs_ne r'
  have hq_trans_lt_one : q_trans < 1 := by
    rw [Finset.sup'_lt_iff hs_ne]
    intro n hn
    rcases Finset.mem_insert.mp hn with rfl | hn_ico
    · simp [r']
    · have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn_ico).1
      have hn0 : n ≠ 0 := by omega
      simp only [r', hn0, ↓reduceIte]
      exact hr_lt_one hn1
  let q : ℝ := max (1 / 2) (max q₀ q_trans)
  have hq_ge_half : 1 / 2 ≤ q := le_max_left _ _
  have hq_lt_one : q < 1 := max_lt (by norm_num) (max_lt hq₀_lt_one hq_trans_lt_one)
  refine ⟨q, δ, hq_ge_half, hq_lt_one, hδ_pos, hδ_lt_one, ?_⟩
  intro n hn
  by_cases hn_ge : n₀ ≤ n
  · exact (htail_contr hn_ge).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (hrhs_nn n))
  · have hn_mem : n ∈ s :=
      Finset.mem_insert_of_mem (Finset.mem_Ico.mpr ⟨hn, Nat.lt_of_not_ge hn_ge⟩)
    have hn0 : n ≠ 0 := by omega
    have hr_le_q : r n ≤ q := by
      have h1 : r' n ≤ q_trans := Finset.le_sup' r' hn_mem
      simp only [r', hn0, ↓reduceIte] at h1
      exact h1.trans ((le_max_right _ _).trans (le_max_right _ _))
    have htrans := transient_step_strict_lt hM hβ hA hC hzer hp halg hδ_pos hδ_lt_ε hn
    by_cases hr0 : rhs n = 0
    · change lhs n ≤ q * rhs n
      rw [hr0, mul_zero]
      exact (htrans.1 hr0).le
    · have hrpos : 0 < rhs n := lt_of_le_of_ne (hrhs_nn n) (Ne.symm hr0)
      have hdiv : lhs n / rhs n ≤ q := by
        simpa only [r, hr0, ↓reduceIte] using hr_le_q
      exact (div_le_iff₀ hrpos).mp hdiv

/-- Deduction of Part (ii) of Theorem 2 (`itm:thm-linear-ii`) from Part (i): geometric decay of
$\ell_n^2$, geometric step-size bound $\|x_{n+1} - x_n\|$, strong convergence $x_n \to x^\star \in
\mathrm{zer}(A + C)$, and $\|x_n - x^\star\|^2 \le c q^n$ for all $n \ge 1$. -/
private theorem linear_conv_part_ii_of_part_i {M : H →L[ℝ] H} {lMin lMax β ε q δ : ℝ}
    (hM : MonotoneOperator.IsMetricOperator M lMin lMax) (hβ : 0 < β)
    {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    {C : H → H} (hC : IsMetricCocoercive M (1 / β) C)
    (hzer :
      (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C))).Nonempty)
    {ζ lam γ : ℕ → ℝ} (hp : IsParameterSeq β ε ζ lam γ)
    {x y z p u v : ℕ → H} (halg : IsFBDevSeq M A C β ζ lam γ x y z p u v)
    (hq_pos : 0 < q) (hq_lt_one : q < 1) (_hδ_pos : 0 < δ) (hδ_lt_one : δ < 1)
    (hcontr : ∀ {n : ℕ}, 1 ≤ n →
      MonotoneOperator.metricInfDist M (x (n + 1))
          (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C))) ^ 2 +
        (1 - δ) * ellSq M β (lam n) (γ n) (x n) (p n) (u n) (v n) ≤
      q * (MonotoneOperator.metricInfDist M (x n)
          (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C))) ^ 2 +
        (1 - δ) *
          ellSq M β (lam (n - 1)) (γ (n - 1)) (x (n - 1)) (p (n - 1)) (u (n - 1)) (v (n - 1)))) :
    ∃ xStar ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C)),
      ∃ c : ℝ, 0 < c ∧
        (∀ {n : ℕ}, 1 ≤ n → ‖x n - xStar‖ ^ 2 ≤ c * q ^ n) ∧
        Tendsto x atTop (𝓝 xStar) := by
  have hε_pos := hp.ε_pos
  set S := MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C))
  let V : ℕ → ℝ := fun n ↦
    MonotoneOperator.metricInfDist M (x n) S ^ 2 +
      (1 - δ) *
        ellSq M β (lam (n - 1)) (γ (n - 1)) (x (n - 1)) (p (n - 1)) (u (n - 1)) (v (n - 1))
  have hV_geom : ∀ k : ℕ, V (k + 1) ≤ q ^ k * V 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep : V (k + 2) ≤ q * V (k + 1) := by
        have hc := hcontr (Nat.le_add_left 1 k)
        simp only [Nat.add_sub_cancel] at hc
        exact hc
      calc
        V (k + 2) ≤ q * V (k + 1) := hstep
        _ ≤ q * (q ^ k * V 1) := mul_le_mul_of_nonneg_left ih hq_pos.le
        _ = q ^ (k + 1) * V 1 := by ring
  have hV1_nn : 0 ≤ V 1 :=
    add_nonneg (sq_nonneg _)
      (mul_nonneg (by linarith) (ellSq_nonneg hp 0 (x 0) (p 0) (u 0) (v 0)))
  have hell_geom : ∀ k : ℕ,
      ellSq M β (lam k) (γ k) (x k) (p k) (u k) (v k) ≤ (V 1 / (1 - δ)) * q ^ k := by
    intro k
    have h1 : (1 - δ) * ellSq M β (lam k) (γ k) (x k) (p k) (u k) (v k) ≤ V (k + 1) := by
      dsimp only [V]
      simp only [Nat.add_sub_cancel]
      linarith [sq_nonneg (MonotoneOperator.metricInfDist M (x (k + 1)) S)]
    have h2 : (1 - δ) * ellSq M β (lam k) (γ k) (x k) (p k) (u k) (v k) ≤ q ^ k * V 1 :=
      h1.trans (hV_geom k)
    rw [div_mul_eq_mul_div, le_div_iff₀' (by linarith : (0 : ℝ) < 1 - δ)]
    linarith [mul_comm (q ^ k) (V 1)]
  have hc_u_bdd : ∀ n,
      |-(lam n * (1 - lam n) * γ n * β / (2 - lam n * γ n * β))| ≤ 16 / (ε ^ 2 * β) := by
    intro n
    have hlam_pos : 0 < lam n := hp.lam_pos n
    have hlam_lt : lam n < 2 := hp.lam_lt_two hβ n
    have h1 : |1 - lam n| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    have h2 : |lam n * γ n * β / (2 - lam n * γ n * β)| ≤ 16 / (ε ^ 2 * β) :=
      abs_uDevCoeff_le hβ hp n
    have hrew : -(lam n * (1 - lam n) * γ n * β / (2 - lam n * γ n * β)) =
        -((lam n * γ n * β / (2 - lam n * γ n * β)) * (1 - lam n)) := by ring
    rw [hrew, abs_neg, abs_mul]
    nlinarith [abs_nonneg (lam n * γ n * β / (2 - lam n * γ n * β)), abs_nonneg (1 - lam n)]
  obtain ⟨c₁', c₂', hc₁'_pos, hc₂'_pos, hx_step⟩ :=
    metricNorm_linComb_sq_le hM hβ hp halg
      (a := lam)
      (b := fun n ↦ -(lam n * (1 - lam n) * γ n * β / (2 - lam n * γ n * β)))
      (c := fun n ↦ -lam n)
      ⟨2, fun n ↦ by
        rw [abs_of_pos (hp.lam_pos n)]; exact (hp.lam_lt_two hβ n).le⟩
      ⟨16 / (ε ^ 2 * β), hc_u_bdd⟩
      ⟨2, fun n ↦ by
        rw [abs_neg, abs_of_pos (hp.lam_pos n)]; exact (hp.lam_lt_two hβ n).le⟩
  let r : ℝ := Real.sqrt q
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg q
  have hr_lt_one : r < 1 := by simpa using Real.sqrt_lt_sqrt hq_pos.le hq_lt_one
  have hr_sq : r ^ 2 = q := Real.sq_sqrt hq_pos.le
  let K : ℝ := Real.sqrt ((c₁' + c₂') * V 1 / (1 - δ))
  have hK_nn : 0 ≤ K := Real.sqrt_nonneg _
  have hK_sq : K ^ 2 = (c₁' + c₂') * V 1 / (1 - δ) :=
    Real.sq_sqrt (div_nonneg (mul_nonneg (by linarith) hV1_nn) (by linarith))
  have hstep_metric : ∀ m : ℕ,
      MonotoneOperator.metricNorm M (x (m + 2) - x (m + 1)) ≤ K * r ^ m := by
    intro m
    have hvec : x (m + 2) - x (m + 1) =
        lam (m + 1) • (p (m + 1) - x (m + 1)) +
          (-(lam (m + 1) * (1 - lam (m + 1)) * γ (m + 1) * β /
            (2 - lam (m + 1) * γ (m + 1) * β))) • u (m + 1) +
          (-lam (m + 1)) • v (m + 1) := by
      rw [halg.x_succ_eq (m + 1), halg.z_eq (m + 1)]
      have hrew : (lam (m + 1) * (1 - lam (m + 1)) * γ (m + 1) * β /
            (2 - lam (m + 1) * γ (m + 1) * β)) • u (m + 1) =
          lam (m + 1) • (((1 - lam (m + 1)) * γ (m + 1) * β /
            (2 - lam (m + 1) * γ (m + 1) * β)) • u (m + 1)) := by
        rw [smul_smul]
        congr 1
        ring
      simp only [smul_sub, smul_add, add_sub_cancel_left]
      rw [← hrew, neg_smul, neg_smul (lam (m + 1))]
      abel
    have h1 := hx_step (Nat.le_add_left 1 m)
    simp only [Nat.add_sub_cancel] at h1
    rw [← hvec] at h1
    have he_succ := hell_geom (m + 1)
    have he_curr := hell_geom m
    have hq_mono : q ^ (m + 1) ≤ q ^ m := by
      rw [pow_succ']
      nlinarith [pow_nonneg hq_pos.le m]
    have hsq_bound :
        MonotoneOperator.metricNorm M (x (m + 2) - x (m + 1)) ^ 2 ≤ (K * r ^ m) ^ 2 := by
      calc
        MonotoneOperator.metricNorm M (x (m + 2) - x (m + 1)) ^ 2 ≤
            c₁' *
                ellSq M β (lam (m + 1)) (γ (m + 1))
                  (x (m + 1)) (p (m + 1)) (u (m + 1)) (v (m + 1)) +
              c₂' * ellSq M β (lam m) (γ m) (x m) (p m) (u m) (v m) := h1
        _ ≤ c₁' * ((V 1 / (1 - δ)) * q ^ (m + 1)) + c₂' * ((V 1 / (1 - δ)) * q ^ m) :=
            add_le_add (mul_le_mul_of_nonneg_left he_succ hc₁'_pos.le)
              (mul_le_mul_of_nonneg_left he_curr hc₂'_pos.le)
        _ ≤ c₁' * ((V 1 / (1 - δ)) * q ^ m) + c₂' * ((V 1 / (1 - δ)) * q ^ m) := by
            have hV_div : 0 ≤ V 1 / (1 - δ) := div_nonneg hV1_nn (by linarith : (0 : ℝ) ≤ 1 - δ)
            have hmul : (V 1 / (1 - δ)) * q ^ (m + 1) ≤ (V 1 / (1 - δ)) * q ^ m :=
              mul_le_mul_of_nonneg_left hq_mono hV_div
            linarith [mul_le_mul_of_nonneg_left hmul hc₁'_pos.le]
        _ = ((c₁' + c₂') * V 1 / (1 - δ)) * q ^ m := by ring
        _ = K ^ 2 * (r ^ 2) ^ m := by rw [hK_sq, hr_sq]
        _ = (K * r ^ m) ^ 2 := by ring
    nlinarith [MonotoneOperator.metricNorm_nonneg M (x (m + 2) - x (m + 1)),
      mul_nonneg hK_nn (pow_nonneg hr_nn m)]
  let C₀ : ℝ := K / Real.sqrt lMin
  have hsqrt_pos : 0 < Real.sqrt lMin := Real.sqrt_pos.mpr hM.pos_lower
  have hC₀_nn : 0 ≤ C₀ := div_nonneg hK_nn hsqrt_pos.le
  have hstep_norm : ∀ m : ℕ, ‖x (m + 2) - x (m + 1)‖ ≤ C₀ * r ^ m := by
    intro m
    have h1 := (MonotoneOperator.sqrt_lower_mul_norm_le_metricNorm hM (x (m + 2) - x (m + 1))).trans
      (hstep_metric m)
    dsimp only [C₀]
    rw [div_mul_eq_mul_div, le_div_iff₀' hsqrt_pos]
    exact h1
  have hdiff_bound : ∀ {n₀ m₀ : ℕ}, n₀ ≤ m₀ →
      ‖x (m₀ + 1) - x (n₀ + 1)‖ ≤ (C₀ / (1 - r)) * r ^ n₀ := by
    intro n₀ m₀ hnm
    have htri : ‖x (m₀ + 1) - x (n₀ + 1)‖ ≤ ∑ k ∈ Finset.Ico n₀ m₀, ‖x (k + 2) - x (k + 1)‖ := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
      induction d with
      | zero => simp
      | succ d ih =>
        have ih' := ih (Nat.le_add_right n₀ d)
        rw [← add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right n₀ d)]
        have h1 : ‖x (n₀ + d + 2) - x (n₀ + 1)‖ ≤
            ‖x (n₀ + d + 1) - x (n₀ + 1)‖ + ‖x (n₀ + d + 2) - x (n₀ + d + 1)‖ := by
          simpa [sub_add_sub_cancel] using
            norm_add_le (x (n₀ + d + 1) - x (n₀ + 1)) (x (n₀ + d + 2) - x (n₀ + d + 1))
        linarith
    have hsum : ∑ k ∈ Finset.Ico n₀ m₀, ‖x (k + 2) - x (k + 1)‖ ≤
        C₀ * ∑ k ∈ Finset.Ico n₀ m₀, r ^ k := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ ↦ hstep_norm k
    have hgeom : ∑ k ∈ Finset.Ico n₀ m₀, r ^ k ≤ r ^ n₀ / (1 - r) := by
      rw [geom_sum_Ico' hr_lt_one.ne hnm]
      exact div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg hr_nn m₀)) (by linarith)
    calc
      ‖x (m₀ + 1) - x (n₀ + 1)‖ ≤ C₀ * (r ^ n₀ / (1 - r)) :=
        htri.trans (hsum.trans (mul_le_mul_of_nonneg_left hgeom hC₀_nn))
      _ = (C₀ / (1 - r)) * r ^ n₀ := by ring
  have hcauchy : CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    intro η hη
    have hlim_geom : Tendsto (fun n₀ : ℕ ↦ (C₀ / (1 - r)) * r ^ n₀) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt_one).const_mul _
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim_geom η hη
    refine ⟨N + 1, fun i hi j hj ↦ ?_⟩
    obtain ⟨n₀, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 1 N) hi)
    obtain ⟨m₀, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 1 N) hj)
    have hN_bound : (C₀ / (1 - r)) * r ^ N < η := by
      have h0 := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (div_nonneg hC₀_nn (by linarith))
        (pow_nonneg hr_nn N))] at h0
      exact h0
    have hN_le_n₀ : N ≤ n₀ := Nat.succ_le_succ_iff.mp hi
    have hN_le_m₀ : N ≤ m₀ := Nat.succ_le_succ_iff.mp hj
    rcases le_total n₀ m₀ with hle | hle
    · rw [dist_comm, dist_eq_norm]
      have h1 := hdiff_bound hle
      have hpow : r ^ n₀ ≤ r ^ N := pow_le_pow_of_le_one hr_nn hr_lt_one.le hN_le_n₀
      have h2 : (C₀ / (1 - r)) * r ^ n₀ ≤ (C₀ / (1 - r)) * r ^ N :=
        mul_le_mul_of_nonneg_left hpow (div_nonneg hC₀_nn (by linarith))
      linarith
    · rw [dist_eq_norm]
      have h1 := hdiff_bound hle
      have hpow : r ^ m₀ ≤ r ^ N := pow_le_pow_of_le_one hr_nn hr_lt_one.le hN_le_m₀
      have h2 : (C₀ / (1 - r)) * r ^ m₀ ≤ (C₀ / (1 - r)) * r ^ N :=
        mul_le_mul_of_nonneg_left hpow (div_nonneg hC₀_nn (by linarith))
      linarith
  obtain ⟨xStar, hxStar_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  obtain ⟨xStar', hxStar'_mem, hxStar'_weak⟩ :=
    tendsto_toWeakSpace_zeroSet hM hβ hA hC hzer hp halg
  have hxStar_weak : Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro f
    exact (f.continuous.tendsto xStar).comp hxStar_lim
  have hxStar_eq : xStar = xStar' :=
    (toWeakSpace ℝ H).injective (tendsto_nhds_unique hxStar_weak hxStar'_weak)
  have hxStar_mem : xStar ∈ S := hxStar_eq ▸ hxStar'_mem
  let c : ℝ := (C₀ / (1 - r)) ^ 2 / q + 1
  refine ⟨xStar, hxStar_mem, c, by positivity, ?_, hxStar_lim⟩
  intro n hn
  obtain ⟨n₀, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hlim_sub :
      Tendsto (fun m₀ : ℕ ↦ ‖x (m₀ + 1) - x (n₀ + 1)‖) atTop (𝓝 ‖xStar - x (n₀ + 1)‖) :=
    ((hxStar_lim.comp (tendsto_add_atTop_nat 1)).sub_const (x (n₀ + 1))).norm
  have hbound_lim : ‖xStar - x (n₀ + 1)‖ ≤ (C₀ / (1 - r)) * r ^ n₀ :=
    le_of_tendsto hlim_sub
      (eventually_atTop.mpr ⟨n₀, fun m₀ hm₀ ↦ hdiff_bound hm₀⟩)
  rw [norm_sub_rev] at hbound_lim
  have hsq : ‖x (n₀ + 1) - xStar‖ ^ 2 ≤ ((C₀ / (1 - r)) * r ^ n₀) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hbound_lim 2
  have hrew : ((C₀ / (1 - r)) * r ^ n₀) ^ 2 = ((C₀ / (1 - r)) ^ 2 / q) * q ^ (n₀ + 1) := by
    calc
      ((C₀ / (1 - r)) * r ^ n₀) ^ 2 = (C₀ / (1 - r)) ^ 2 * (r ^ 2) ^ n₀ := by ring
      _ = (C₀ / (1 - r)) ^ 2 * q ^ n₀ := by rw [hr_sq]
      _ = ((C₀ / (1 - r)) ^ 2 / q) * q ^ (n₀ + 1) := by
          rw [pow_succ']
          field_simp [hq_pos.ne']
          ring
  dsimp only [c]
  nlinarith [pow_nonneg hq_pos.le (n₀ + 1)]

end ContractionAndConvergence

section MainLinearConvergenceTheorems

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Theorem 2 (`thm:lin_conv`, global $M$-metric subregularity case): if $A + C$ is globally
$M$-metrically subregular ($\mathcal{U} = H$) at every point of $\mathrm{zer}(A + C)$ for $0$,
then Algorithm 1 converges $R$-linearly in the strong topology of $H$. -/
theorem lin_conv_of_isGlobalMetricSubregular {M : H →L[ℝ] H} {lMin lMax β ε : ℝ}
    (hM : MonotoneOperator.IsMetricOperator M lMin lMax) (hβ : 0 < β)
    {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    {C : H → H} (hC : IsMetricCocoercive M (1 / β) C)
    (hzer :
      (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C))).Nonempty)
    {ζ lam γ : ℕ → ℝ} (hp : IsParameterSeq β ε ζ lam γ)
    {x y z p u v : ℕ → H} (halg : IsFBDevSeq M A C β ζ lam γ x y z p u v)
    (hglob :
      ∀ xStar ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C)),
        IsGlobalMetricSubregular M (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C)) xStar 0) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
      (∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ {n : ℕ}, 1 ≤ n →
        MonotoneOperator.metricInfDist M (x (n + 1))
            (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C))) ^ 2 +
          (1 - δ) * ellSq M β (lam n) (γ n) (x n) (p n) (u n) (v n) ≤
        q * (MonotoneOperator.metricInfDist M (x n)
            (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C))) ^ 2 +
          (1 - δ) *
            ellSq M β (lam (n - 1)) (γ (n - 1)) (x (n - 1)) (p (n - 1)) (u (n - 1)) (v (n - 1)))) ∧
      (∃ xStar ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C)),
        ∃ c : ℝ, 0 < c ∧
          (∀ {n : ℕ}, 1 ≤ n → ‖x n - xStar‖ ^ 2 ≤ c * q ^ n) ∧
          Tendsto x atTop (𝓝 xStar)) := by
  obtain ⟨xBar, hxBar⟩ := hzer
  obtain ⟨-, κ, V, hκ, hV, hsub⟩ := hglob xBar hxBar
  have hΔ_lim := tendsto_residualDelta_zero hM hβ hA hC ⟨xBar, hxBar⟩ hp halg
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hΔ_lim.eventually hV)
  obtain ⟨c₁, c₂, hc₁, hc₂, hest⟩ :=
    exists_half_metricInfDist_sq_le_of_mem_nhds hM hβ hA hC ⟨xBar, hxBar⟩ hp halg hκ
      (U := univ) (V := V) fun w₀ _ w hw ↦ hsub w₀ w hw
  obtain ⟨q, δ, hq_ge, hq_lt, hδ_pos, hδ_lt, hcontr⟩ :=
    linear_contraction_part_i_of_tail hM hβ hA hC ⟨xBar, hxBar⟩ hp halg (Nat.le_max_left 1 N)
      hc₁ hc₂ fun {n} hn ↦ hest ((Nat.le_max_left 1 N).trans hn) trivial
        (hN n ((Nat.le_max_right 1 N).trans hn))
  have hq_pos : 0 < q := lt_of_lt_of_le (by norm_num) hq_ge
  exact ⟨q, hq_pos.le, hq_lt, ⟨δ, hδ_pos, hδ_lt, hcontr⟩,
    linear_conv_part_ii_of_part_i hM hβ hA hC ⟨xBar, hxBar⟩ hp halg hq_pos hq_lt hδ_pos hδ_lt
      hcontr⟩

/-- Theorem 2 (`thm:lin_conv`, finite-dimensional case): when $H$ is finite-dimensional and
$A + C$ is $M$-metrically subregular at every point of $\mathrm{zer}(A + C)$ for $0$, Algorithm 1
converges linearly. -/
theorem lin_conv_of_finiteDimensional [FiniteDimensional ℝ H] {M : H →L[ℝ] H} {lMin lMax β ε : ℝ}
    (hM : MonotoneOperator.IsMetricOperator M lMin lMax) (hβ : 0 < β)
    {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    {C : H → H} (hC : IsMetricCocoercive M (1 / β) C)
    (hzer :
      (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C))).Nonempty)
    {ζ lam γ : ℕ → ℝ} (hp : IsParameterSeq β ε ζ lam γ)
    {x y z p u v : ℕ → H} (halg : IsFBDevSeq M A C β ζ lam γ x y z p u v)
    (hsubreg :
      ∀ xStar ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C)),
        IsMetricSubregular M (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C)) xStar 0) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
      (∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ {n : ℕ}, 1 ≤ n →
        MonotoneOperator.metricInfDist M (x (n + 1))
            (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C))) ^ 2 +
          (1 - δ) * ellSq M β (lam n) (γ n) (x n) (p n) (u n) (v n) ≤
        q * (MonotoneOperator.metricInfDist M (x n)
            (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C))) ^ 2 +
          (1 - δ) *
            ellSq M β (lam (n - 1)) (γ (n - 1)) (x (n - 1)) (p (n - 1)) (u (n - 1)) (v (n - 1)))) ∧
      (∃ xStar ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C)),
        ∃ c : ℝ, 0 < c ∧
          (∀ {n : ℕ}, 1 ≤ n → ‖x n - xStar‖ ^ 2 ≤ c * q ^ n) ∧
          Tendsto x atTop (𝓝 xStar)) := by
  obtain ⟨xStar, hxStar, hxStar_weak⟩ := tendsto_toWeakSpace_zeroSet hM hβ hA hC hzer hp halg
  have hxStar_lim : Tendsto x atTop (𝓝 xStar) :=
    MonotoneOperator.tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hxStar_weak
  have hpx_lim := tendsto_p_sub_x_zero hM hβ hA hC hzer hp halg
  have hp_lim : Tendsto p atTop (𝓝 xStar) := by
    simpa only [sub_add_cancel, zero_add] using hpx_lim.add hxStar_lim
  have hΔ_lim := tendsto_residualDelta_zero hM hβ hA hC hzer hp halg
  obtain ⟨-, κ, U, V, hκ, hU, hV, hsub⟩ := hsubreg xStar hxStar
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hp_lim.eventually hU)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hΔ_lim.eventually hV)
  obtain ⟨c₁, c₂, hc₁, hc₂, hest⟩ :=
    exists_half_metricInfDist_sq_le_of_mem_nhds hM hβ hA hC hzer hp halg hκ hsub
  let n₀ : ℕ := max 1 (max N₁ N₂)
  obtain ⟨q, δ, hq_ge, hq_lt, hδ_pos, hδ_lt, hcontr⟩ :=
    linear_contraction_part_i_of_tail hM hβ hA hC hzer hp halg (Nat.le_max_left 1 (max N₁ N₂))
      hc₁ hc₂ fun {n} hn ↦ hest ((Nat.le_max_left 1 (max N₁ N₂)).trans hn)
        (hN₁ n ((Nat.le_max_left N₁ N₂).trans ((Nat.le_max_right 1 (max N₁ N₂)).trans hn)))
        (hN₂ n ((Nat.le_max_right N₁ N₂).trans ((Nat.le_max_right 1 (max N₁ N₂)).trans hn)))
  have hq_pos : 0 < q := lt_of_lt_of_le (by norm_num) hq_ge
  exact ⟨q, hq_pos.le, hq_lt, ⟨δ, hδ_pos, hδ_lt, hcontr⟩,
    linear_conv_part_ii_of_part_i hM hβ hA hC hzer hp halg hq_pos hq_lt hδ_pos hδ_lt hcontr⟩

/-- Theorem 2 (`thm:lin_conv`, full statement): under `assum:monotone_inclusion` and
`assum:parameters`, if $A + C$ is $M$-metrically subregular at all
$x^\star \in \mathrm{zer}(A + C)$ for $0$ and either $H$ is finite-dimensional or the
neighborhood $\mathcal{U}$ is the whole space $H$ at every $x^\star \in \mathrm{zer}(A + C)$,
then there exists $0 \le q < 1$ such that:
(i) $\mathrm{dist}_M^2(x_{n+1}, \mathrm{zer}(A + C)) + (1 - \delta)\ell_n^2 \le
q(\mathrm{dist}_M^2(x_n, \mathrm{zer}(A + C)) + (1 - \delta)\ell_{n-1}^2)$ for all $n \ge 1$ for
some $0 < \delta < 1$;
(ii) there exist $x^\star \in \mathrm{zer}(A + C)$ and $c > 0$ such that
$\|x_n - x^\star\|^2 \le c q^n$ for all $n \ge 1$, and $x_n \to x^\star$ strongly. -/
theorem thm_linear_convergence {M : H →L[ℝ] H} {lMin lMax β ε : ℝ}
    (hM : MonotoneOperator.IsMetricOperator M lMin lMax) (hβ : 0 < β)
    {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    {C : H → H} (hC : IsMetricCocoercive M (1 / β) C)
    (hzer :
      (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C))).Nonempty)
    {ζ lam γ : ℕ → ℝ} (hp : IsParameterSeq β ε ζ lam γ)
    {x y z p u v : ℕ → H} (halg : IsFBDevSeq M A C β ζ lam γ x y z p u v)
    (hsubreg :
      ∀ xStar ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C)),
        IsMetricSubregular M (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C)) xStar 0)
    (hcase : FiniteDimensional ℝ H ∨
      ∀ xStar ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C)),
        IsGlobalMetricSubregular M (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C)) xStar 0) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
      (∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ {n : ℕ}, 1 ≤ n →
        MonotoneOperator.metricInfDist M (x (n + 1))
            (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C))) ^ 2 +
          (1 - δ) * ellSq M β (lam n) (γ n) (x n) (p n) (u n) (v n) ≤
        q * (MonotoneOperator.metricInfDist M (x n)
            (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C))) ^ 2 +
          (1 - δ) *
            ellSq M β (lam (n - 1)) (γ (n - 1)) (x (n - 1)) (p (n - 1)) (u (n - 1)) (v (n - 1)))) ∧
      (∃ xStar ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C)),
        ∃ c : ℝ, 0 < c ∧
          (∀ {n : ℕ}, 1 ≤ n → ‖x n - xStar‖ ^ 2 ≤ c * q ^ n) ∧
          Tendsto x atTop (𝓝 xStar)) := by
  rcases hcase with hfd | hglob
  · exact @lin_conv_of_finiteDimensional H _ _ _ hfd M lMin lMax β ε hM hβ A hA C hC hzer
      ζ lam γ hp x y z p u v halg hsubreg
  · exact lin_conv_of_isGlobalMetricSubregular hM hβ hA hC hzer hp halg hglob

end MainLinearConvergenceTheorems

section NontrivialLinearWitness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Non-degenerate intended-domain witness for Theorem 2 in any nontrivial real Hilbert space
(including infinite-dimensional spaces): with $M = 2\,\mathrm{Id} \neq \mathrm{Id}$,
$A = \mathrm{ofFun}\,\mathrm{id}$, $C = \mathrm{id}$, $\beta = 1$, a nonzero initial point
$x_0 \neq 0$, and nonzero deviations $u_1 \neq 0$, $v_1 \neq 0$ obeying the online safeguarding
bound, $A + C$ is globally $M$-metrically subregular at $0 \in \mathrm{zer}(A + C)$ and Theorem 2
yields explicit linear convergence $x_n \to 0$ in norm. -/
theorem exists_nontrivial_fbDevSeq_linear_convergence [Nontrivial H] :
    ∃ (M : H →L[ℝ] H) (lMin lMax β ε : ℝ) (A : H → Set H) (C : H → H)
      (ζ lam γ : ℕ → ℝ) (x y z p u v : ℕ → H) (q δ c : ℝ),
      M ≠ ContinuousLinearMap.id ℝ H ∧
      x 0 ≠ 0 ∧ u 1 ≠ 0 ∧ v 1 ≠ 0 ∧
      MonotoneOperator.IsMetricOperator M lMin lMax ∧
      0 < β ∧
      MonotoneOperator.IsMaximalMonotone A ∧
      IsMetricCocoercive M (1 / β) C ∧
      (0 : H) ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C)) ∧
      IsGlobalMetricSubregular M (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C)) 0 0 ∧
      IsMetricSubregular M (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C)) 0 0 ∧
      IsParameterSeq β ε ζ lam γ ∧
      IsFBDevSeq M A C β ζ lam γ x y z p u v ∧
      0 ≤ q ∧ q < 1 ∧ 0 < δ ∧ δ < 1 ∧ 0 < c ∧
      (∀ {n : ℕ}, 1 ≤ n →
        MonotoneOperator.metricInfDist M (x (n + 1))
            (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C))) ^ 2 +
          (1 - δ) * ellSq M β (lam n) (γ n) (x n) (p n) (u n) (v n) ≤
        q * (MonotoneOperator.metricInfDist M (x n)
            (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C))) ^ 2 +
          (1 - δ) *
            ellSq M β (lam (n - 1)) (γ (n - 1)) (x (n - 1)) (p (n - 1)) (u (n - 1)) (v (n - 1)))) ∧
      (∀ {n : ℕ}, 1 ≤ n → ‖x n‖ ^ 2 ≤ c * q ^ n) ∧
      Tendsto x atTop (𝓝 (0 : H)) := by
  obtain ⟨e₀, he₀⟩ := exists_ne (0 : H)
  let M : H →L[ℝ] H := (2 : ℝ) • ContinuousLinearMap.id ℝ H
  let A : H → Set H := MonotoneOperator.ofFun (id : H → H)
  let C : H → H := id
  let ζ : ℕ → ℝ := fun _ ↦ 1 - (1 / 2 : ℝ)
  let lam : ℕ → ℝ := fun _ ↦ 1
  let γ : ℕ → ℝ := fun _ ↦ 1 / (1 : ℝ)
  have hM : MonotoneOperator.IsMetricOperator M 2 2 := by
    refine ⟨fun a b ↦ ?_, by norm_num, fun a ↦ ?_, fun a ↦ ?_⟩
    · change ⟪(2 : ℝ) • a, b⟫_ℝ = ⟪a, (2 : ℝ) • b⟫_ℝ
      rw [real_inner_smul_left, real_inner_smul_right]
    · change 2 * ‖a‖ ^ 2 ≤ ⟪a, (2 : ℝ) • a⟫_ℝ
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    · change ⟪a, (2 : ℝ) • a⟫_ℝ ≤ 2 * ‖a‖ ^ 2
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hM_ne : M ≠ ContinuousLinearMap.id ℝ H := by
    intro h
    have h1 : (2 : ℝ) • e₀ = (1 : ℝ) • e₀ := by
      simpa [M] using congrArg (fun T ↦ T e₀) h
    have hsub : ((2 : ℝ) - 1) • e₀ = 0 := by rw [sub_smul, h1, sub_self]
    norm_num at hsub
    exact he₀ hsub
  have hA : MonotoneOperator.IsMaximalMonotone A := MonotoneOperator.isMaximalMonotone_ofFun_id
  have hMinv_apply : ∀ w : H, metricInv M w = (1 / 2 : ℝ) • w := fun w ↦ by
    have h1 := metricInv_apply_self hM ((1 / 2 : ℝ) • w)
    have h2 : M ((1 / 2 : ℝ) • w) = w := by
      change (2 : ℝ) • ((1 / 2 : ℝ) • w) = w
      rw [smul_smul]; norm_num
    rwa [h2] at h1
  have hC : IsMetricCocoercive M (1 / (1 : ℝ)) C := by
    rw [isMetricCocoercive_iff]
    intro a b
    dsimp only [C, id_eq]
    rw [MonotoneOperator.metricNorm_sq (isMetricOperator_metricInv hM), hMinv_apply,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖a - b‖]
  have hzer_mem :
      (0 : H) ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C)) := by
    rw [MonotoneOperator.mem_zeroSet_iff, MonotoneOperator.mem_opAdd_iff]
    exact ⟨0, MonotoneOperator.mem_ofFun_iff.mpr rfl, 0,
      MonotoneOperator.mem_ofFun_iff.mpr rfl, add_zero 0⟩
  have hzer_eq : ∀ w : H,
      w ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C)) →
        w = 0 := by
    intro w hw
    rw [MonotoneOperator.mem_zeroSet_iff, MonotoneOperator.mem_opAdd_iff] at hw
    obtain ⟨a, ha, b, hb, hab⟩ := hw
    rw [MonotoneOperator.mem_ofFun_iff] at ha hb
    have h2w : (2 : ℝ) • w = 0 := by rw [two_smul]; simpa [A, C, ha, hb] using hab
    exact (smul_eq_zero.mp h2w).resolve_left (by norm_num)
  have hglob_zero :
      IsGlobalMetricSubregular M (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C)) 0 0 := by
    refine ⟨MonotoneOperator.mem_graph_iff.mpr (MonotoneOperator.mem_zeroSet_iff.mp hzer_mem),
      1, univ, zero_le_one, Filter.univ_mem, fun w u_w ⟨hu_w, _⟩ ↦ ?_⟩
    rw [MonotoneOperator.mem_opAdd_iff] at hu_w
    obtain ⟨a, ha, b, hb, hab⟩ := hu_w
    rw [MonotoneOperator.mem_ofFun_iff] at ha hb
    have hu_eq : u_w = M w := by
      have h2w : u_w = (2 : ℝ) • w := by
        rw [two_smul]
        simpa [A, C, ha, hb] using hab.symm
      exact h2w
    have hinv_eq :
        MonotoneOperator.opInv (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C)) 0 = {0} := by
      ext z
      simp only [MonotoneOperator.mem_opInv_iff, ← MonotoneOperator.mem_zeroSet_iff,
        mem_singleton_iff]
      exact ⟨hzer_eq z, fun hz ↦ hz ▸ hzer_mem⟩
    rw [hinv_eq, zero_sub, MonotoneOperator.metricNorm_neg, hu_eq,
      metricNorm_metricInv_apply hM, one_mul]
    exact (MonotoneOperator.metricInfDist_le_metricNorm M (mem_singleton (0 : H))).trans_eq
      (by simp)
  have hp : IsParameterSeq (1 : ℝ) (1 / 2 : ℝ) ζ lam γ :=
    isParameterSeq_simplified_instance zero_lt_one (by norm_num) (by norm_num) (by norm_num)
  let u : ℕ → H := fun n ↦ if n = 1 then (1 / 6 : ℝ) • e₀ else 0
  let v : ℕ → H := fun n ↦ if n = 1 then (1 / 6 : ℝ) • e₀ else 0
  let x : ℕ → H := Nat.rec e₀ fun n xn ↦
    xn + lam n • (precondFBStep M A C (γ n) (xn + u n) (xn + v n) - (xn + v n))
  let y : ℕ → H := fun n ↦ x n + u n
  let z : ℕ → H := fun n ↦ x n + v n
  let p : ℕ → H := fun n ↦ precondFBStep M A C (γ n) (y n) (z n)
  have hnormM_sq : ∀ w : H, MonotoneOperator.metricNorm M w ^ 2 = 2 * ‖w‖ ^ 2 := fun w ↦ by
    rw [MonotoneOperator.metricNorm_sq hM]
    change ⟪w, (2 : ℝ) • w⟫_ℝ = 2 * ‖w‖ ^ 2
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hx0 : x 0 = e₀ := rfl
  have hu0 : u 0 = 0 := by simp [u]
  have hv0 : v 0 = 0 := by simp [v]
  have hp0 : p 0 = (1 / 3 : ℝ) • e₀ := by
    have hγ0 : γ 0 = 1 := by simp [γ]
    have hy0 : y 0 = e₀ := by simp [y, hx0, hu0]
    have hz0 : z 0 = e₀ := by simp [z, hx0, hv0]
    change precondFBStep M A C (γ 0) (y 0) (z 0) = (1 / 3 : ℝ) • e₀
    rw [hγ0, hy0, hz0]
    symm
    rw [eq_precondFBStep_iff hM hA C zero_lt_one, MonotoneOperator.mem_ofFun_iff]
    change (1 / (1 : ℝ)) • ((2 : ℝ) • e₀ - (2 : ℝ) • ((1 / 3 : ℝ) • e₀)) - e₀ = (1 / 3 : ℝ) • e₀
    rw [div_one, one_smul, smul_smul,
      show (2 : ℝ) • e₀ - ((2 : ℝ) * (1 / 3 : ℝ)) • e₀ - e₀ =
        ((2 : ℝ) - 2 * (1 / 3 : ℝ) - 1) • e₀ by
        rw [sub_smul, sub_smul, one_smul]]
    norm_num
  have halg : IsFBDevSeq M A C 1 ζ lam γ x y z p u v := by
    refine ⟨hu0, hv0, fun _ ↦ rfl, fun n ↦ by dsimp only [z, lam, γ]; simp, fun _ ↦ rfl,
      fun _ ↦ rfl, fun n ↦ ?_⟩
    cases n with
    | zero =>
      rw [ellSq_def]
      have hu1 : u 1 = (1 / 6 : ℝ) • e₀ := by simp [u]
      have hv1 : v 1 = (1 / 6 : ℝ) • e₀ := by simp [v]
      have hpx0 : (1 / 3 : ℝ) • e₀ - e₀ = (-2 / 3 : ℝ) • e₀ := by
        rw [show (1 / 3 : ℝ) • e₀ - e₀ = (1 / 3 - 1 : ℝ) • e₀ by rw [sub_smul, one_smul]]
        norm_num
      simp only [lam, γ, ζ, hu1, hv1, hu0, hv0, hp0, hx0, hnormM_sq, div_one, one_mul, sub_self,
        mul_zero, zero_div, smul_zero, sub_zero, add_zero]
      rw [hpx0]
      simp only [norm_smul, Real.norm_eq_abs]
      norm_num
      nlinarith [sq_nonneg ‖e₀‖]
    | succ k =>
      have hu_zero : u (k + 2) = 0 := by simp [u]
      have hv_zero : v (k + 2) = 0 := by simp [v]
      rw [hu_zero, hv_zero, MonotoneOperator.metricNorm_zero, zero_pow two_ne_zero,
        mul_zero, mul_zero, add_zero]
      exact mul_nonneg (hp.ζ_nonneg (k + 1)) (ellSq_nonneg hp (k + 1) _ _ _ _)
  obtain ⟨q, hq_nn, hq_lt, ⟨δ, hδ_pos, hδ_lt, hcontr⟩, xStar, hxStar_mem, c, hc_pos, hrate, hlim⟩ :=
    lin_conv_of_isGlobalMetricSubregular hM zero_lt_one hA hC ⟨0, hzer_mem⟩ hp halg
      fun w hw ↦ hzer_eq w hw ▸ hglob_zero
  have hxStar_zero : xStar = 0 := hzer_eq xStar hxStar_mem
  subst hxStar_zero
  refine ⟨M, 2, 2, 1, 1 / 2, A, C, ζ, lam, γ, x, y, z, p, u, v, q, δ, c,
    hM_ne, he₀, by simp [u, he₀], by simp [v, he₀], hM, zero_lt_one, hA, hC,
    hzer_mem, hglob_zero, hglob_zero.isMetricSubregular, hp, halg,
    hq_nn, hq_lt, hδ_pos, hδ_lt, hc_pos, hcontr, fun hn ↦ by simpa using hrate hn, hlim⟩

end NontrivialLinearWitness

end Papers.arxiv_2112_00776
