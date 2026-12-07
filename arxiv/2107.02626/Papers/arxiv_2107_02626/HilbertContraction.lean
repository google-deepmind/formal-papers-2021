module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, Cunhua Pan,
   Ahmet Elbir, Van Nguyen, Pandelis Kourtessis, Symeon Chatzinotas, "Asymptotic Analysis of
   Max-Min Weighted SINR for IRS-Assisted MISO Systems with Hardware Impairments",
   arXiv:2107.02626 (v1), https://arxiv.org/abs/2107.02626. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Hilbert Projective Metric Contraction for Sub-Homogeneous Fixed-Point Maps

This module establishes the calculus exponent bound `one_add_subhomog_le_rpow` and the general
Hilbert projective contraction fixed-point and geometric convergence theorem
`hilbert_contraction_fixed_point` for monotone, budget-bounded, strictly sub-homogeneous maps
normalized to a weighted sum-power hyperplane $\boldsymbol{\beta}^{\mathsf{T}}\mathbf{p} = B$
(following Krause 2001 / Yates 1995), supporting the fully coupled Proposition 2 power-allocation
proof in `PowerOptimization.lean`.
-/

public section

namespace Papers.arxiv_2107_02626

open BigOperators

section HilbertContraction

private lemma exp_sub_one_le_mul_of_le {D₀ x : ℝ} (hx0 : 0 ≤ x) (hxD : x ≤ D₀) :
    Real.exp x - 1 ≤ Real.exp D₀ * x := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp
  · obtain ⟨c, hc, hderiv⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hx_pos
      (Real.continuous_exp.continuousOn) (fun y _ ↦ Real.hasDerivAt_exp y)
    have hexp_eq : Real.exp x - 1 = Real.exp c * x := by
      have hsub : Real.exp x - Real.exp 0 = Real.exp c * (x - 0) := by
        rw [hderiv, div_mul_cancel₀ _ (sub_ne_zero.mpr hx_pos.ne')]
      simpa using hsub
    rw [hexp_eq]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hc.2.le.trans hxD)) hx0

/-- Calculus inequality underlying the Hilbert contraction exponent: for any
$\theta \in (0, 1)$ and upper bound $B_0 \ge 1$, setting
$\rho = 1 - \frac{\theta}{2(1 + \log B_0)} \in (0, 1)$ ensures
$1 + (1 - \theta)(b - 1) \le b^\rho$ for all $b \in [1, B_0]$. -/
theorem one_add_subhomog_le_rpow {θ B₀ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hB₀ : 1 ≤ B₀) :
    let ρ : ℝ := 1 - θ / (2 * (1 + Real.log B₀))
    ρ ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ b ∈ Set.Icc (1 : ℝ) B₀, 1 + (1 - θ) * (b - 1) ≤ b ^ ρ := by
  intro ρ
  have hlog_nn : 0 ≤ Real.log B₀ := Real.log_nonneg hB₀
  have hden_ge2 : 2 ≤ 2 * (1 + Real.log B₀) := by linarith
  have hden_pos : 0 < 2 * (1 + Real.log B₀) := by linarith
  have hfrac_pos : 0 < θ / (2 * (1 + Real.log B₀)) := div_pos hθ.1 hden_pos
  have hfrac_le : θ / (2 * (1 + Real.log B₀)) ≤ θ / 2 :=
    div_le_div_of_nonneg_left hθ.1.le two_pos hden_ge2
  have hρ_mem : ρ ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨by dsimp only [ρ]; linarith [hθ.2], by dsimp only [ρ]; linarith⟩
  refine ⟨hρ_mem, fun b hb ↦ ?_⟩
  let g : ℝ → ℝ := fun t ↦ Real.exp (ρ * t) - 1 - (1 - θ) * (Real.exp t - 1)
  have hg_cont : ContinuousOn g (Set.Icc 0 (Real.log B₀)) := by
    dsimp only [g]
    fun_prop
  have hg_deriv : ∀ t ∈ Set.Icc 0 (Real.log B₀),
      HasDerivAt g (ρ * Real.exp (ρ * t) - (1 - θ) * Real.exp t) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ ρ * s) ρ t := by
      simpa using (hasDerivAt_id t).const_mul ρ
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (ρ * s) - 1) (ρ * Real.exp (ρ * t)) t := by
      simpa [mul_comm] using ((Real.hasDerivAt_exp (ρ * t)).comp t h1).sub_const 1
    have h3 : HasDerivAt (fun s : ℝ ↦ (1 - θ) * (Real.exp s - 1))
        ((1 - θ) * Real.exp t) t := by
      simpa using ((Real.hasDerivAt_exp t).sub_const 1).const_mul (1 - θ)
    exact h2.sub h3
  have hg_deriv_nn : ∀ t ∈ interior (Set.Icc 0 (Real.log B₀)), 0 ≤ deriv g t := by
    intro t ht
    have ht_icc : t ∈ Set.Icc 0 (Real.log B₀) := interior_subset ht
    rw [(hg_deriv t ht_icc).deriv]
    have h1mρ : 1 - ρ = θ / (2 * (1 + Real.log B₀)) := by dsimp only [ρ]; ring
    have harg_le : (1 - ρ) * t ≤ θ / 2 := by
      have h1 : (1 - ρ) * t ≤ (1 - ρ) * Real.log B₀ :=
        mul_le_mul_of_nonneg_left ht_icc.2 (by linarith [hρ_mem.2])
      have h2 : (1 - ρ) * Real.log B₀ ≤ θ / 2 := by
        rw [h1mρ, div_mul_eq_mul_div, div_le_div_iff₀ hden_pos two_pos]
        have : θ * Real.log B₀ ≤ θ * (1 + Real.log B₀) :=
          mul_le_mul_of_nonneg_left (by linarith) hθ.1.le
        linarith
      exact h1.trans h2
    have hsub_neg_exp : 1 - (1 - ρ) * t ≤ (Real.exp ((1 - ρ) * t))⁻¹ := by
      rw [← Real.exp_neg]
      linarith [Real.add_one_le_exp (-((1 - ρ) * t))]
    have hhalf_pos : 0 < 1 - θ / 2 := by linarith [hθ.2]
    have hexp_le_inv : Real.exp ((1 - ρ) * t) ≤ (1 - θ / 2)⁻¹ := by
      rw [← inv_inv (Real.exp ((1 - ρ) * t))]
      exact inv_anti₀ hhalf_pos (by linarith)
    have hquad : 1 - θ ≤ (1 - θ / 2) * (1 - θ / 2) := by nlinarith
    have hmul_le : (1 - θ) * Real.exp ((1 - ρ) * t) ≤ 1 - θ / 2 := by
      calc
        (1 - θ) * Real.exp ((1 - ρ) * t) ≤ (1 - θ) * (1 - θ / 2)⁻¹ :=
          mul_le_mul_of_nonneg_left hexp_le_inv (by linarith [hθ.2])
        _ ≤ ((1 - θ / 2) * (1 - θ / 2)) * (1 - θ / 2)⁻¹ :=
          mul_le_mul_of_nonneg_right hquad (inv_nonneg.mpr hhalf_pos.le)
        _ = 1 - θ / 2 := by field_simp
    have hρ_ge : 1 - θ / 2 ≤ ρ := by dsimp only [ρ]; linarith
    have hfact : ρ * Real.exp (ρ * t) - (1 - θ) * Real.exp t =
        Real.exp (ρ * t) * (ρ - (1 - θ) * Real.exp ((1 - ρ) * t)) := by
      have hexp_split : Real.exp t = Real.exp (ρ * t) * Real.exp ((1 - ρ) * t) := by
        rw [← Real.exp_add, show ρ * t + (1 - ρ) * t = t by ring]
      rw [hexp_split]
      ring
    rw [hfact]
    exact mul_nonneg (Real.exp_pos _).le (by linarith)
  have hg_mono : MonotoneOn g (Set.Icc 0 (Real.log B₀)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.log B₀)) hg_cont
      (fun t ht ↦ (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      hg_deriv_nn
  have hb_pos : 0 < b := by linarith [hb.1]
  have hx_mem : Real.log b ∈ Set.Icc 0 (Real.log B₀) :=
    ⟨Real.log_nonneg hb.1, Real.log_le_log hb_pos hb.2⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 (Real.log B₀) := ⟨le_rfl, hlog_nn⟩
  have hg0 : g 0 = 0 := by simp [g]
  have hg_nn : 0 ≤ g (Real.log b) := hg0 ▸ hg_mono h0_mem hx_mem hx_mem.1
  dsimp only [g] at hg_nn
  rw [mul_comm ρ (Real.log b), ← Real.rpow_def_of_pos hb_pos, Real.exp_log hb_pos] at hg_nn
  linarith

private noncomputable def hilbertMaxRatio {k : Type*} [Fintype k] [Nonempty k] (p q : k → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j ↦ p j / q j

private noncomputable def hilbertMinRatio {k : Type*} [Fintype k] [Nonempty k] (p q : k → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun j ↦ p j / q j

private noncomputable def hilbertOsc {k : Type*} [Fintype k] [Nonempty k] (p q : k → ℝ) : ℝ :=
  Real.log (hilbertMaxRatio p q / hilbertMinRatio p q)

private lemma hilbertMinRatio_le_div {k : Type*} [Fintype k] [Nonempty k]
    (p q : k → ℝ) (j : k) :
    hilbertMinRatio p q ≤ p j / q j :=
  Finset.inf'_le _ (Finset.mem_univ j)

private lemma div_le_hilbertMaxRatio {k : Type*} [Fintype k] [Nonempty k]
    (p q : k → ℝ) (j : k) :
    p j / q j ≤ hilbertMaxRatio p q :=
  Finset.le_sup' (fun i ↦ p i / q i) (Finset.mem_univ j)

private lemma hilbertMinRatio_pos {k : Type*} [Fintype k] [Nonempty k]
    {p q : k → ℝ} (hp : ∀ j, 0 < p j) (hq : ∀ j, 0 < q j) :
    0 < hilbertMinRatio p q :=
  (Finset.lt_inf'_iff _).mpr fun j _ ↦ div_pos (hp j) (hq j)

private lemma hilbertMinRatio_le_maxRatio {k : Type*} [Fintype k] [Nonempty k] (p q : k → ℝ) :
    hilbertMinRatio p q ≤ hilbertMaxRatio p q := by
  obtain ⟨j₀⟩ := ‹Nonempty k›
  exact (hilbertMinRatio_le_div p q j₀).trans (div_le_hilbertMaxRatio p q j₀)

private lemma hilbertOsc_nonneg {k : Type*} [Fintype k] [Nonempty k]
    {p q : k → ℝ} (hp : ∀ j, 0 < p j) (hq : ∀ j, 0 < q j) :
    0 ≤ hilbertOsc p q := by
  apply Real.log_nonneg
  rw [one_le_div (hilbertMinRatio_pos hp hq)]
  exact hilbertMinRatio_le_maxRatio p q

private lemma hilbertMaxRatio_symm {k : Type*} [Fintype k] [Nonempty k]
    {p q : k → ℝ} (hp : ∀ j, 0 < p j) (hq : ∀ j, 0 < q j) :
    hilbertMaxRatio q p = (hilbertMinRatio p q)⁻¹ := by
  have hm := hilbertMinRatio_pos hp hq
  have hMqp_pos : 0 < hilbertMaxRatio q p := by
    obtain ⟨j₀⟩ := ‹Nonempty k›
    exact (div_pos (hq j₀) (hp j₀)).trans_le (div_le_hilbertMaxRatio q p j₀)
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun j _ ↦ ?_
    rw [show q j / p j = (p j / q j)⁻¹ by field_simp]
    exact inv_anti₀ hm (hilbertMinRatio_le_div p q j)
  · refine inv_le_of_inv_le₀ hMqp_pos ?_
    dsimp only [hilbertMinRatio]
    rw [Finset.le_inf'_iff]
    intro j _
    rw [show p j / q j = (q j / p j)⁻¹ by field_simp]
    exact inv_anti₀ (div_pos (hq j) (hp j)) (div_le_hilbertMaxRatio q p j)

private lemma hilbertMinRatio_symm {k : Type*} [Fintype k] [Nonempty k]
    {p q : k → ℝ} (hp : ∀ j, 0 < p j) (hq : ∀ j, 0 < q j) :
    hilbertMinRatio q p = (hilbertMaxRatio p q)⁻¹ := by
  have h := hilbertMaxRatio_symm hq hp
  rw [h, inv_inv]

private lemma hilbertOsc_symm {k : Type*} [Fintype k] [Nonempty k]
    {p q : k → ℝ} (hp : ∀ j, 0 < p j) (hq : ∀ j, 0 < q j) :
    hilbertOsc p q = hilbertOsc q p := by
  dsimp only [hilbertOsc]
  rw [hilbertMaxRatio_symm hp hq, hilbertMinRatio_symm hp hq, inv_div_inv]

private lemma hilbertOsc_triangle {k : Type*} [Fintype k] [Nonempty k]
    {p q r : k → ℝ} (hp : ∀ j, 0 < p j) (hq : ∀ j, 0 < q j) (hr : ∀ j, 0 < r j) :
    hilbertOsc p r ≤ hilbertOsc p q + hilbertOsc q r := by
  have hmpq := hilbertMinRatio_pos hp hq
  have hmqr := hilbertMinRatio_pos hq hr
  have hmpr := hilbertMinRatio_pos hp hr
  have hMpq_pos : 0 < hilbertMaxRatio p q := hmpq.trans_le (hilbertMinRatio_le_maxRatio p q)
  have hMqr_pos : 0 < hilbertMaxRatio q r := hmqr.trans_le (hilbertMinRatio_le_maxRatio q r)
  have hmax_le : hilbertMaxRatio p r ≤ hilbertMaxRatio p q * hilbertMaxRatio q r := by
    refine Finset.sup'_le _ _ fun j _ ↦ ?_
    rw [show p j / r j = (p j / q j) * (q j / r j) by field_simp [(hq j).ne']]
    exact mul_le_mul (div_le_hilbertMaxRatio p q j) (div_le_hilbertMaxRatio q r j)
      (div_pos (hq j) (hr j)).le hMpq_pos.le
  have hmin_ge : hilbertMinRatio p q * hilbertMinRatio q r ≤ hilbertMinRatio p r := by
    dsimp only [hilbertMinRatio]
    rw [Finset.le_inf'_iff]
    intro j _
    rw [show p j / r j = (p j / q j) * (q j / r j) by field_simp [(hq j).ne']]
    exact mul_le_mul (hilbertMinRatio_le_div p q j) (hilbertMinRatio_le_div q r j)
      hmqr.le (div_pos (hp j) (hq j)).le
  have hdiv_le : hilbertMaxRatio p r / hilbertMinRatio p r ≤
      (hilbertMaxRatio p q / hilbertMinRatio p q) *
        (hilbertMaxRatio q r / hilbertMinRatio q r) := by
    rw [div_mul_div_comm]
    exact div_le_div₀ (mul_nonneg hMpq_pos.le hMqr_pos.le) hmax_le (mul_pos hmpq hmqr) hmin_ge
  dsimp only [hilbertOsc]
  rw [← Real.log_mul (div_pos hMpq_pos hmpq).ne' (div_pos hMqr_pos hmqr).ne']
  exact Real.log_le_log (div_pos (hmpr.trans_le (hilbertMinRatio_le_maxRatio p r)) hmpr) hdiv_le

private lemma hilbertRatio_bounds_of_budget_eq {k : Type*} [Fintype k] [Nonempty k]
    {β p q : k → ℝ} (hβ : ∀ j, 0 < β j) (hq : ∀ j, 0 < q j)
    (hsum : ∑ i : k, β i * p i = ∑ i : k, β i * q i) :
    hilbertMinRatio p q ≤ 1 ∧ 1 ≤ hilbertMaxRatio p q := by
  constructor
  · by_contra hgt
    push Not at hgt
    have hplt : ∀ j, q j < p j := fun j ↦ by
      have := hgt.trans_le (hilbertMinRatio_le_div p q j)
      exact (one_lt_div (hq j)).mp this
    have hsum_lt : ∑ i : k, β i * q i < ∑ i : k, β i * p i :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦
        mul_lt_mul_of_pos_left (hplt i) (hβ i)
    linarith
  · by_contra hlt
    push Not at hlt
    have hplt : ∀ j, p j < q j := fun j ↦ by
      have := (div_le_hilbertMaxRatio p q j).trans_lt hlt
      exact (div_lt_one (hq j)).mp this
    have hsum_lt : ∑ i : k, β i * p i < ∑ i : k, β i * q i :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦
        mul_lt_mul_of_pos_left (hplt i) (hβ i)
    linarith

private lemma abs_sub_le_of_hilbertOsc {k : Type*} [Fintype k] [Nonempty k]
    {β p q : k → ℝ} {B_bud : ℝ} (hβ : ∀ j, 0 < β j)
    (hp : ∀ j, 0 < p j) (hq : ∀ j, 0 < q j)
    (hsum_p : ∑ i : k, β i * p i = B_bud) (hsum_q : ∑ i : k, β i * q i = B_bud) (j : k) :
    |p j - q j| ≤ (B_bud / β j) * (Real.exp (hilbertOsc p q) - 1) := by
  have hr := hilbertRatio_bounds_of_budget_eq hβ hq (hsum_p.trans hsum_q.symm)
  have hmpq := hilbertMinRatio_pos hp hq
  have hMpq_pos : 0 < hilbertMaxRatio p q := hmpq.trans_le (hilbertMinRatio_le_maxRatio p q)
  have hexp_pq : hilbertMaxRatio p q / hilbertMinRatio p q = Real.exp (hilbertOsc p q) :=
    (Real.exp_log (div_pos hMpq_pos hmpq)).symm
  have hmax_le_exp : hilbertMaxRatio p q ≤ Real.exp (hilbertOsc p q) := by
    rw [← hexp_pq]
    exact le_div_self hMpq_pos.le hmpq hr.1
  have hr_symm := hilbertRatio_bounds_of_budget_eq hβ hp (hsum_q.trans hsum_p.symm)
  have hmqp := hilbertMinRatio_pos hq hp
  have hMqp_pos : 0 < hilbertMaxRatio q p := hmqp.trans_le (hilbertMinRatio_le_maxRatio q p)
  have hmax_qp_le_exp : hilbertMaxRatio q p ≤ Real.exp (hilbertOsc p q) := by
    rw [hilbertOsc_symm hp hq]
    have hexp_qp : hilbertMaxRatio q p / hilbertMinRatio q p = Real.exp (hilbertOsc q p) :=
      (Real.exp_log (div_pos hMqp_pos hmqp)).symm
    rw [← hexp_qp]
    exact le_div_self hMqp_pos.le hmqp hr_symm.1
  have hp_le_B : p j ≤ B_bud / β j := by
    rw [le_div_iff₀ (hβ j), mul_comm]
    rw [← hsum_p]
    exact Finset.single_le_sum (fun i _ ↦ mul_nonneg (hβ i).le (hp i).le) (Finset.mem_univ j)
  have hq_le_B : q j ≤ B_bud / β j := by
    rw [le_div_iff₀ (hβ j), mul_comm]
    rw [← hsum_q]
    exact Finset.single_le_sum (fun i _ ↦ mul_nonneg (hβ i).le (hq i).le) (Finset.mem_univ j)
  have hsub1 : p j - q j ≤ (B_bud / β j) * (Real.exp (hilbertOsc p q) - 1) := by
    have hpj : p j ≤ Real.exp (hilbertOsc p q) * q j := by
      have hdiv := (div_le_hilbertMaxRatio p q j).trans hmax_le_exp
      exact (div_le_iff₀ (hq j)).mp hdiv
    have hnn : 0 ≤ Real.exp (hilbertOsc p q) - 1 := sub_nonneg.mpr
      (Real.one_le_exp (hilbertOsc_nonneg hp hq))
    calc
      p j - q j ≤ (Real.exp (hilbertOsc p q) - 1) * q j := by linarith
      _ ≤ (Real.exp (hilbertOsc p q) - 1) * (B_bud / β j) :=
        mul_le_mul_of_nonneg_left hq_le_B hnn
      _ = (B_bud / β j) * (Real.exp (hilbertOsc p q) - 1) := mul_comm _ _
  have hsub2 : q j - p j ≤ (B_bud / β j) * (Real.exp (hilbertOsc p q) - 1) := by
    have hqj : q j ≤ Real.exp (hilbertOsc p q) * p j := by
      have hdiv := (div_le_hilbertMaxRatio q p j).trans hmax_qp_le_exp
      exact (div_le_iff₀ (hp j)).mp hdiv
    have hnn : 0 ≤ Real.exp (hilbertOsc p q) - 1 := sub_nonneg.mpr
      (Real.one_le_exp (hilbertOsc_nonneg hp hq))
    calc
      q j - p j ≤ (Real.exp (hilbertOsc p q) - 1) * p j := by linarith
      _ ≤ (Real.exp (hilbertOsc p q) - 1) * (B_bud / β j) :=
        mul_le_mul_of_nonneg_left hp_le_B hnn
      _ = (B_bud / β j) * (Real.exp (hilbertOsc p q) - 1) := mul_comm _ _
  exact abs_le.mpr ⟨by linarith, hsub1⟩

private lemma sum_pow_Ico_le {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) {m n : ℕ} (hmn : m ≤ n) :
    ∑ t ∈ Finset.Ico m n, ρ ^ t ≤ ρ ^ m / (1 - ρ) := by
  have h1mρ : 0 < 1 - ρ := by linarith [hρ.2]
  rw [le_div_iff₀ h1mρ]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have htel : (∑ t ∈ Finset.Ico m (m + d), ρ ^ t) * (1 - ρ) = ρ ^ m - ρ ^ (m + d) := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right m d), add_mul,
        ih (Nat.le_add_right m d), show m + d + 1 = (m + d) + 1 from rfl, pow_succ]
      ring
  rw [htel]
  linarith [pow_nonneg hρ.1.le (m + d)]

/-- General Hilbert projective contraction fixed-point and geometric convergence theorem for a
monotone, budget-bounded, strictly sub-homogeneous operator $F : \mathbb{R}^K \to \mathbb{R}^K$
under budget normalization $T(\mathbf{p}) = \frac{B}{\boldsymbol{\beta}^{\mathsf{T}}F(\mathbf{p})}
F(\mathbf{p})$. -/
theorem hilbert_contraction_fixed_point {k : Type*} [Fintype k] [Nonempty k]
    {F : (k → ℝ) → (k → ℝ)} {β Fmin Fmax : k → ℝ} {B_bud : ℝ}
    (hβ : ∀ j, 0 < β j) (hB_pos : 0 < B_bud) (hFmin_pos : ∀ j, 0 < Fmin j)
    (hF_pos_all : ∀ p : k → ℝ, (∀ j, 0 < p j) → ∀ j, 0 < F p j)
    (hF_bounds : ∀ p : k → ℝ, (∀ j, 0 < p j) → ∑ i : k, β i * p i ≤ B_bud →
      ∀ j, Fmin j ≤ F p j ∧ F p j ≤ Fmax j)
    (hF_mono : ∀ p q : k → ℝ, (∀ j, 0 < p j) → (∀ j, 0 < q j) →
      (∀ j, p j ≤ q j) → ∀ j, F p j ≤ F q j)
    (hF_subhom :
      let Smin : ℝ := ∑ i : k, β i * Fmin i
      let Smax : ℝ := ∑ i : k, β i * Fmax i
      let B₀ : ℝ := (Smax / Smin) *
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ Fmax j / Fmin j
      ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
        ∀ p : k → ℝ, (∀ j, 0 < p j) → ∑ i : k, β i * p i ≤ B_bud →
          ∀ c : ℝ, 1 < c → c ≤ B₀ →
            ∀ j, F (c • p) j ≤ (1 + (1 - θ) * (c - 1)) * F p j) :
    let T : (k → ℝ) → (k → ℝ) := fun p ↦ (B_bud / ∑ i : k, β i * F p i) • F p
    ∃ pstar : k → ℝ, (∀ j, 0 < pstar j) ∧ (∑ i : k, β i * pstar i = B_bud) ∧
      T pstar = pstar ∧
      (∀ p : ℕ → k → ℝ, (∀ j, 0 < p 0 j) → (∀ t, p (t + 1) = T (p t)) →
        ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∃ C > 0, ∃ C' > 0,
          ∀ t ≥ 1, (∀ j, |p t j - pstar j| ≤ C * ρ ^ t) ∧
            |B_bud / ∑ i : k, β i * F (p t) i -
              B_bud / ∑ i : k, β i * F pstar i| ≤ C' * ρ ^ t) := by
  intro T
  let Smin : ℝ := ∑ i : k, β i * Fmin i
  let Smax : ℝ := ∑ i : k, β i * Fmax i
  have hSmin_pos : 0 < Smin :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hβ i) (hFmin_pos i)) Finset.univ_nonempty
  have hFmin_le_max : ∀ j, Fmin j ≤ Fmax j := by
    let p_feas : k → ℝ := fun j ↦ B_bud / ((Fintype.card k : ℝ) * β j)
    have hcard_pos : (0 : ℝ) < Fintype.card k := Nat.cast_pos.mpr Fintype.card_pos
    have hp_feas_pos : ∀ j, 0 < p_feas j := fun j ↦
      div_pos hB_pos (mul_pos hcard_pos (hβ j))
    have hp_feas_sum : ∑ i : k, β i * p_feas i = B_bud := by
      have hterm : ∀ i : k, β i * p_feas i = B_bud / (Fintype.card k : ℝ) := fun i ↦ by
        dsimp only [p_feas]
        have hβi : β i ≠ 0 := (hβ i).ne'
        field_simp
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp
    intro j
    have hb := hF_bounds p_feas hp_feas_pos hp_feas_sum.le j
    exact hb.1.trans hb.2
  have hSmin_le_max : Smin ≤ Smax :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hFmin_le_max i) (hβ i).le
  have hSmax_pos : 0 < Smax := hSmin_pos.trans_le hSmin_le_max
  let B₀ : ℝ := (Smax / Smin) *
    Finset.univ.sup' Finset.univ_nonempty fun j ↦ Fmax j / Fmin j
  have hsup_ge1 : 1 ≤ Finset.univ.sup' Finset.univ_nonempty fun j ↦ Fmax j / Fmin j := by
    obtain ⟨j₀⟩ := ‹Nonempty k›
    exact ((one_le_div (hFmin_pos j₀)).mpr (hFmin_le_max j₀)).trans
      (Finset.le_sup' (fun j ↦ Fmax j / Fmin j) (Finset.mem_univ j₀))
  have hB₀_ge1 : 1 ≤ B₀ := by
    have h1 : 1 ≤ Smax / Smin := (one_le_div hSmin_pos).mpr hSmin_le_max
    nlinarith
  obtain ⟨θ, hθ, hF_sub⟩ := hF_subhom
  let ρ : ℝ := 1 - θ / (2 * (1 + Real.log B₀))
  obtain ⟨hρ, hrpow_le⟩ := one_add_subhomog_le_rpow hθ hB₀_ge1
  let inBox : (k → ℝ) → Prop := fun p ↦
    (∀ j, 0 < p j) ∧ (∑ i : k, β i * p i = B_bud) ∧
      ∀ j, (B_bud / Smax) * Fmin j ≤ p j ∧ p j ≤ (B_bud / Smin) * Fmax j
  have hT_pos : ∀ p, (∀ j, 0 < p j) → ∀ j, 0 < T p j := fun p hp j ↦ by
    have hFp := hF_pos_all p hp
    have hsum_pos : 0 < ∑ i : k, β i * F p i :=
      Finset.sum_pos (fun i _ ↦ mul_pos (hβ i) (hFp i)) Finset.univ_nonempty
    exact mul_pos (div_pos hB_pos hsum_pos) (hFp j)
  have hT_sum : ∀ p, (∀ j, 0 < p j) → ∑ i : k, β i * T p i = B_bud := fun p hp ↦ by
    have hFp := hF_pos_all p hp
    have hsum_pos : 0 < ∑ i : k, β i * F p i :=
      Finset.sum_pos (fun i _ ↦ mul_pos (hβ i) (hFp i)) Finset.univ_nonempty
    have heq : ∑ i : k, β i * T p i =
        (B_bud / ∑ l : k, β l * F p l) * ∑ i : k, β i * F p i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [T, Pi.smul_apply, smul_eq_mul]
      ring
    rw [heq, div_mul_cancel₀ _ hsum_pos.ne']
  have hT_box : ∀ p, (∀ j, 0 < p j) → ∑ i : k, β i * p i ≤ B_bud → inBox (T p) := by
    intro p hp hbud
    refine ⟨hT_pos p hp, hT_sum p hp, fun j ↦ ?_⟩
    have hFb := fun i ↦ hF_bounds p hp hbud i
    have hsum_ge : Smin ≤ ∑ i : k, β i * F p i :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hFb i).1 (hβ i).le
    have hsum_le : ∑ i : k, β i * F p i ≤ Smax :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hFb i).2 (hβ i).le
    have hsum_pos : 0 < ∑ i : k, β i * F p i := hSmin_pos.trans_le hsum_ge
    refine ⟨?_, ?_⟩
    · exact mul_le_mul (div_le_div_of_nonneg_left hB_pos.le hsum_pos hsum_le)
        (hFb j).1 (hFmin_pos j).le (div_pos hB_pos hsum_pos).le
    · exact mul_le_mul (div_le_div_of_nonneg_left hB_pos.le hSmin_pos hsum_ge)
        (hFb j).2 ((hFmin_pos j).trans_le (hFb j).1).le (div_pos hB_pos hSmin_pos).le
  have hbox_ratio_le : ∀ {p q : k → ℝ}, inBox p → inBox q →
      hilbertMaxRatio p q ≤ B₀ ∧ (hilbertMinRatio p q)⁻¹ ≤ B₀ := by
    intro p q hp hq
    have hdiv_le : ∀ x y : k → ℝ, inBox x → inBox y → hilbertMaxRatio x y ≤ B₀ := by
      intro x y hx hy
      refine Finset.sup'_le _ _ fun j _ ↦ ?_
      have hxj : x j ≤ (B_bud / Smin) * Fmax j := (hx.2.2 j).2
      have hyj : (B_bud / Smax) * Fmin j ≤ y j := (hy.2.2 j).1
      have hden_pos : 0 < (B_bud / Smax) * Fmin j :=
        mul_pos (div_pos hB_pos hSmax_pos) (hFmin_pos j)
      have hle_j : x j / y j ≤ ((B_bud / Smin) * Fmax j) / ((B_bud / Smax) * Fmin j) :=
        div_le_div₀ (mul_nonneg (div_pos hB_pos hSmin_pos).le
          ((hFmin_pos j).trans_le (hFmin_le_max j)).le) hxj hden_pos hyj
      have hsimp : ((B_bud / Smin) * Fmax j) / ((B_bud / Smax) * Fmin j) =
          (Smax / Smin) * (Fmax j / Fmin j) := by
        have hB' : B_bud ≠ 0 := hB_pos.ne'
        have hSmin' : Smin ≠ 0 := hSmin_pos.ne'
        have hSmax' : Smax ≠ 0 := hSmax_pos.ne'
        have hFj' : Fmin j ≠ 0 := (hFmin_pos j).ne'
        field_simp
      rw [hsimp] at hle_j
      exact hle_j.trans (mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun i ↦ Fmax i / Fmin i) (Finset.mem_univ j))
        (div_pos hSmax_pos hSmin_pos).le)
    refine ⟨hdiv_le p q hp hq, ?_⟩
    rw [← hilbertMaxRatio_symm hp.1 hq.1]
    exact hdiv_le q p hq hp
  have hF_rpow_bounds : ∀ {p q : k → ℝ}, inBox p → inBox q →
      ∀ j, (hilbertMinRatio p q) ^ ρ * F q j ≤ F p j ∧
        F p j ≤ (hilbertMaxRatio p q) ^ ρ * F q j := by
    intro p q hp hq
    have hrat := hilbertRatio_bounds_of_budget_eq hβ hq.1 (hp.2.1.trans hq.2.1.symm)
    have hB_pq := hbox_ratio_le hp hq
    have hmq_pos : 0 < hilbertMinRatio p q := hilbertMinRatio_pos hp.1 hq.1
    intro j
    constructor
    · let a : ℝ := hilbertMinRatio p q
      have ha_pos : 0 < a := hmq_pos
      have ha_le1 : a ≤ 1 := hrat.1
      rcases eq_or_lt_of_le ha_le1 with ha1 | ha_lt1
      · change a ^ ρ * F q j ≤ F p j
        rw [ha1, Real.one_rpow, one_mul]
        exact hF_mono q p hq.1 hp.1 (fun i ↦ by
          have h1 := hilbertMinRatio_le_div p q i
          rw [show hilbertMinRatio p q = a from rfl, ha1, one_le_div (hq.1 i)] at h1
          exact h1) j
      · have hc_gt1 : 1 < a⁻¹ := (one_lt_inv₀ ha_pos).mpr ha_lt1
        have hc_le : a⁻¹ ≤ B₀ := hB_pq.2
        let q' : k → ℝ := a • q
        have hq'_pos : ∀ i, 0 < q' i := fun i ↦ mul_pos ha_pos (hq.1 i)
        have hq'_bud : ∑ i : k, β i * q' i ≤ B_bud := by
          have : ∑ i : k, β i * q' i = a * ∑ i : k, β i * q i := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by
              dsimp only [q', Pi.smul_apply, smul_eq_mul]; ring
          rw [this, hq.2.1]
          exact mul_le_of_le_one_left hB_pos.le ha_le1
        have hsub := hF_sub q' hq'_pos hq'_bud a⁻¹ hc_gt1 hc_le j
        rw [show a⁻¹ • q' = q by ext i; simp [q', ha_pos.ne']] at hsub
        have hrpow := hrpow_le a⁻¹ ⟨hc_gt1.le, hc_le⟩
        have hFq_le : F q j ≤ (a⁻¹) ^ ρ * F q' j :=
          hsub.trans (mul_le_mul_of_nonneg_right hrpow (hF_pos_all q' hq'_pos j).le)
        rw [Real.inv_rpow ha_pos.le] at hFq_le
        have haρ_pos : 0 < a ^ ρ := Real.rpow_pos_of_pos ha_pos ρ
        have haρ_mul : a ^ ρ * F q j ≤ F q' j := by
          have h := mul_le_mul_of_nonneg_left hFq_le haρ_pos.le
          rwa [← mul_assoc, mul_inv_cancel₀ haρ_pos.ne', one_mul] at h
        have hq'_le_p : ∀ i, q' i ≤ p i := fun i ↦ by
          have h1 := hilbertMinRatio_le_div p q i
          exact (le_div_iff₀ (hq.1 i)).mp h1 |>.trans_eq (by ring)
        exact haρ_mul.trans (hF_mono q' p hq'_pos hp.1 hq'_le_p j)
    · let b : ℝ := hilbertMaxRatio p q
      have hb_ge1 : 1 ≤ b := hrat.2
      rcases eq_or_lt_of_le hb_ge1 with hb1 | hb_gt1
      · change F p j ≤ b ^ ρ * F q j
        rw [← hb1, Real.one_rpow, one_mul]
        exact hF_mono p q hp.1 hq.1 (fun i ↦ by
          have h1 := div_le_hilbertMaxRatio p q i
          rw [show hilbertMaxRatio p q = b from rfl, ← hb1, div_le_one (hq.1 i)] at h1
          exact h1) j
      · have hb_le : b ≤ B₀ := hB_pq.1
        have hq_bud : ∑ i : k, β i * q i ≤ B_bud := hq.2.1.le
        have hsub := hF_sub q hq.1 hq_bud b hb_gt1 hb_le j
        have hrpow := hrpow_le b ⟨hb_gt1.le, hb_le⟩
        have hp_le_bq : ∀ i, p i ≤ (b • q) i := fun i ↦ by
          have h1 := div_le_hilbertMaxRatio p q i
          exact (div_le_iff₀ (hq.1 i)).mp h1
        have hb_pos : 0 < b := by linarith
        have hbp_pos : ∀ i, 0 < (b • q) i := fun i ↦ mul_pos hb_pos (hq.1 i)
        exact (hF_mono p (b • q) hp.1 hbp_pos hp_le_bq j).trans
          (hsub.trans (mul_le_mul_of_nonneg_right hrpow (hF_pos_all q hq.1 j).le))
  have hT_contraction : ∀ {p q : k → ℝ}, inBox p → inBox q →
      hilbertOsc (T p) (T q) ≤ ρ * hilbertOsc p q := by
    intro p q hp hq
    let s_p : ℝ := B_bud / ∑ i : k, β i * F p i
    let s_q : ℝ := B_bud / ∑ i : k, β i * F q i
    have hs_p_pos : 0 < s_p := div_pos hB_pos
      (Finset.sum_pos (fun i _ ↦ mul_pos (hβ i) (hF_pos_all p hp.1 i)) Finset.univ_nonempty)
    have hs_q_pos : 0 < s_q := div_pos hB_pos
      (Finset.sum_pos (fun i _ ↦ mul_pos (hβ i) (hF_pos_all q hq.1 i)) Finset.univ_nonempty)
    have ha_pos : 0 < hilbertMinRatio p q := hilbertMinRatio_pos hp.1 hq.1
    have hb_pos : 0 < hilbertMaxRatio p q := ha_pos.trans_le (hilbertMinRatio_le_maxRatio p q)
    have hFr := hF_rpow_bounds hp hq
    have hTp_pos : ∀ j, 0 < T p j := hT_pos p hp.1
    have hTq_pos : ∀ j, 0 < T q j := hT_pos q hq.1
    have hmax_le : hilbertMaxRatio (T p) (T q) ≤
        (s_p / s_q) * (hilbertMaxRatio p q) ^ ρ := by
      refine Finset.sup'_le _ _ fun j _ ↦ ?_
      change (s_p * F p j) / (s_q * F q j) ≤ (s_p / s_q) * (hilbertMaxRatio p q) ^ ρ
      rw [show (s_p * F p j) / (s_q * F q j) = (s_p / s_q) * (F p j / F q j) by ring]
      refine mul_le_mul_of_nonneg_left ?_ (div_pos hs_p_pos hs_q_pos).le
      exact (div_le_iff₀ (hF_pos_all q hq.1 j)).mpr (hFr j).2
    have hmin_ge : (s_p / s_q) * (hilbertMinRatio p q) ^ ρ ≤
        hilbertMinRatio (T p) (T q) := by
      dsimp only [hilbertMinRatio]
      rw [Finset.le_inf'_iff]
      intro j _
      change (s_p / s_q) * (hilbertMinRatio p q) ^ ρ ≤ (s_p * F p j) / (s_q * F q j)
      rw [show (s_p * F p j) / (s_q * F q j) = (s_p / s_q) * (F p j / F q j) by ring]
      refine mul_le_mul_of_nonneg_left ?_ (div_pos hs_p_pos hs_q_pos).le
      exact (le_div_iff₀ (hF_pos_all q hq.1 j)).mpr (hFr j).1
    have hmT_pos : 0 < hilbertMinRatio (T p) (T q) := hilbertMinRatio_pos hTp_pos hTq_pos
    have hMT_pos : 0 < hilbertMaxRatio (T p) (T q) :=
      hmT_pos.trans_le (hilbertMinRatio_le_maxRatio (T p) (T q))
    have haρ_pos : 0 < (hilbertMinRatio p q) ^ ρ := Real.rpow_pos_of_pos ha_pos ρ
    have hbρ_pos : 0 < (hilbertMaxRatio p q) ^ ρ := Real.rpow_pos_of_pos hb_pos ρ
    have hden_pos : 0 < (s_p / s_q) * (hilbertMinRatio p q) ^ ρ :=
      mul_pos (div_pos hs_p_pos hs_q_pos) haρ_pos
    have hdiv_le : hilbertMaxRatio (T p) (T q) / hilbertMinRatio (T p) (T q) ≤
        (hilbertMaxRatio p q / hilbertMinRatio p q) ^ ρ := by
      calc
        hilbertMaxRatio (T p) (T q) / hilbertMinRatio (T p) (T q) ≤
            ((s_p / s_q) * (hilbertMaxRatio p q) ^ ρ) /
              ((s_p / s_q) * (hilbertMinRatio p q) ^ ρ) :=
          div_le_div₀ (mul_nonneg (div_pos hs_p_pos hs_q_pos).le hbρ_pos.le)
            hmax_le hden_pos hmin_ge
        _ = (hilbertMaxRatio p q) ^ ρ / (hilbertMinRatio p q) ^ ρ := by
          have hs' : s_p / s_q ≠ 0 := (div_pos hs_p_pos hs_q_pos).ne'
          field_simp
        _ = (hilbertMaxRatio p q / hilbertMinRatio p q) ^ ρ :=
          (Real.div_rpow hb_pos.le ha_pos.le ρ).symm
    have hosc_eq : ρ * hilbertOsc p q =
        Real.log ((hilbertMaxRatio p q / hilbertMinRatio p q) ^ ρ) := by
      dsimp only [hilbertOsc]
      rw [Real.log_rpow (div_pos hb_pos ha_pos)]
    dsimp only [hilbertOsc] at hosc_eq ⊢
    rw [hosc_eq]
    exact Real.log_le_log (div_pos hMT_pos hmT_pos) hdiv_le
  -- Construct pstar via a seed inside the invariant box.
  let p_seed0 : k → ℝ := fun j ↦ B_bud / ((Fintype.card k : ℝ) * β j)
  have hp_seed0_pos : ∀ j, 0 < p_seed0 j := fun j ↦
    div_pos hB_pos (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (hβ j))
  have hp_seed0_sum : ∑ i : k, β i * p_seed0 i = B_bud := by
    have hterm : ∀ i : k, β i * p_seed0 i = B_bud / (Fintype.card k : ℝ) := fun i ↦ by
      dsimp only [p_seed0]
      have hβi : β i ≠ 0 := (hβ i).ne'
      field_simp
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  let q_seed : ℕ → k → ℝ := Nat.rec (T p_seed0) (fun _ v ↦ T v)
  have hq_seed_box : ∀ t : ℕ, inBox (q_seed t) := by
    intro t
    induction t with
    | zero => exact hT_box p_seed0 hp_seed0_pos hp_seed0_sum.le
    | succ t ih => exact hT_box (q_seed t) ih.1 ih.2.1.le
  have hq_seed_osc_step : ∀ t : ℕ,
      hilbertOsc (q_seed t) (q_seed (t + 1)) ≤ ρ ^ t * hilbertOsc (q_seed 0) (q_seed 1) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      calc
        hilbertOsc (q_seed (t + 1)) (q_seed (t + 2))
          = hilbertOsc (T (q_seed t)) (T (q_seed (t + 1))) := rfl
        _ ≤ ρ * hilbertOsc (q_seed t) (q_seed (t + 1)) :=
          hT_contraction (hq_seed_box t) (hq_seed_box (t + 1))
        _ ≤ ρ * (ρ ^ t * hilbertOsc (q_seed 0) (q_seed 1)) :=
          mul_le_mul_of_nonneg_left ih hρ.1.le
        _ = ρ ^ (t + 1) * hilbertOsc (q_seed 0) (q_seed 1) := by rw [pow_succ']; ring
  let D_seed : ℝ := hilbertOsc (q_seed 0) (q_seed 1)
  let M_seed : ℝ := D_seed / (1 - ρ)
  have hD_seed_nn : 0 ≤ D_seed := hilbertOsc_nonneg (hq_seed_box 0).1 (hq_seed_box 1).1
  have h1mρ : 0 < 1 - ρ := by linarith [hρ.2]
  have hM_seed_nn : 0 ≤ M_seed := div_nonneg hD_seed_nn h1mρ.le
  have hq_seed_osc_mn : ∀ {m n : ℕ}, m ≤ n → hilbertOsc (q_seed m) (q_seed n) ≤ M_seed * ρ ^ m := by
    intro m n hmn
    have htri : ∀ d : ℕ, hilbertOsc (q_seed m) (q_seed (m + d)) ≤
        ∑ t ∈ Finset.Ico m (m + d), hilbertOsc (q_seed t) (q_seed (t + 1)) := by
      intro d
      induction d with
      | zero =>
        simp only [add_zero, Finset.Ico_self, Finset.sum_empty]
        dsimp only [hilbertOsc]
        have hpos := (hq_seed_box m).1
        have hmin_eq : hilbertMinRatio (q_seed m) (q_seed m) = 1 := by
          apply le_antisymm
          · exact hilbertMinRatio_le_div _ _ (Classical.arbitrary k) |>.trans_eq
              (div_self (hpos _).ne')
          · dsimp only [hilbertMinRatio]
            rw [Finset.le_inf'_iff]
            intro j _
            exact (div_self (hpos j).ne').ge
        have hmax_eq : hilbertMaxRatio (q_seed m) (q_seed m) = 1 := by
          apply le_antisymm
          · exact Finset.sup'_le _ _ fun j _ ↦ (div_self (hpos j).ne').le
          · exact (div_self (hpos (Classical.arbitrary k)).ne').symm.le.trans
              (div_le_hilbertMaxRatio _ _ _)
        rw [hmax_eq, hmin_eq, div_one, Real.log_one]
      | succ d ih =>
        rw [← add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right m d)]
        exact (hilbertOsc_triangle (hq_seed_box m).1 (hq_seed_box (m + d)).1
          (hq_seed_box (m + d + 1)).1).trans (add_le_add ih le_rfl)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    calc
      hilbertOsc (q_seed m) (q_seed (m + d)) ≤
          ∑ t ∈ Finset.Ico m (m + d), hilbertOsc (q_seed t) (q_seed (t + 1)) := htri d
      _ ≤ ∑ t ∈ Finset.Ico m (m + d), ρ ^ t * D_seed :=
        Finset.sum_le_sum fun t _ ↦ hq_seed_osc_step t
      _ = (∑ t ∈ Finset.Ico m (m + d), ρ ^ t) * D_seed := (Finset.sum_mul _ _ _).symm
      _ ≤ (ρ ^ m / (1 - ρ)) * D_seed :=
        mul_le_mul_of_nonneg_right (sum_pow_Ico_le hρ (Nat.le_add_right m d)) hD_seed_nn
      _ = M_seed * ρ ^ m := by dsimp only [M_seed]; ring
  have hq_seed_cauchy : ∀ j : k, CauchySeq (fun t ↦ q_seed t j) := by
    intro j
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let K_c : ℝ := (B_bud / β j) * Real.exp M_seed * M_seed + 1
    have hK_pos : 0 < K_c := add_pos_of_nonneg_of_pos
      (mul_nonneg (mul_nonneg (div_pos hB_pos (hβ j)).le (Real.exp_pos _).le) hM_seed_nn)
      zero_lt_one
    have hgeom : Filter.Tendsto (fun N : ℕ ↦ ρ ^ N) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1.le hρ.2
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hgeom) (ε / K_c) (div_pos hε hK_pos)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [Real.dist_eq]
    have hmn_bound : ∀ {a b : ℕ}, a ≤ b → N ≤ a → |q_seed a j - q_seed b j| < ε := by
      intro a b hab hNa
      have hosc_le : hilbertOsc (q_seed a) (q_seed b) ≤ M_seed * ρ ^ a := hq_seed_osc_mn hab
      have hosc_le_M : hilbertOsc (q_seed a) (q_seed b) ≤ M_seed := by
        calc
          hilbertOsc (q_seed a) (q_seed b) ≤ M_seed * ρ ^ a := hosc_le
          _ ≤ M_seed * 1 := mul_le_mul_of_nonneg_left
            (pow_le_one₀ hρ.1.le hρ.2.le) hM_seed_nn
          _ = M_seed := mul_one _
      have hdiff1 := abs_sub_le_of_hilbertOsc hβ (hq_seed_box a).1 (hq_seed_box b).1
        (hq_seed_box a).2.1 (hq_seed_box b).2.1 j
      have hexp1 := exp_sub_one_le_mul_of_le
        (hilbertOsc_nonneg (hq_seed_box a).1 (hq_seed_box b).1) hosc_le_M
      have hρa_lt : ρ ^ a < ε / K_c := by
        have h := hN a hNa
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hρ.1.le a)] at h
      calc
        |q_seed a j - q_seed b j| ≤
            (B_bud / β j) * (Real.exp (hilbertOsc (q_seed a) (q_seed b)) - 1) := hdiff1
        _ ≤ (B_bud / β j) * (Real.exp M_seed * hilbertOsc (q_seed a) (q_seed b)) :=
          mul_le_mul_of_nonneg_left hexp1 (div_pos hB_pos (hβ j)).le
        _ ≤ (B_bud / β j) * (Real.exp M_seed * (M_seed * ρ ^ a)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hosc_le (Real.exp_pos _).le)
            (div_pos hB_pos (hβ j)).le
        _ = ((B_bud / β j) * Real.exp M_seed * M_seed) * ρ ^ a := by ring
        _ < K_c * (ε / K_c) := by
          have h1 : ((B_bud / β j) * Real.exp M_seed * M_seed) * ρ ^ a ≤ K_c * ρ ^ a :=
            mul_le_mul_of_nonneg_right (by dsimp only [K_c]; linarith) (pow_nonneg hρ.1.le a)
          exact h1.trans_lt (mul_lt_mul_of_pos_left hρa_lt hK_pos)
        _ = ε := mul_div_cancel₀ ε hK_pos.ne'
    rcases le_total m n with hmn | hnm
    · exact hmn_bound hmn hm
    · rw [abs_sub_comm]; exact hmn_bound hnm hn
  choose pstar hpstar_lim using fun j ↦ cauchySeq_tendsto_of_complete (hq_seed_cauchy j)
  have hpstar_box : inBox pstar := by
    refine ⟨fun j ↦ ?_, ?_, fun j ↦ ?_⟩
    · exact lt_of_lt_of_le (mul_pos (div_pos hB_pos hSmax_pos) (hFmin_pos j))
        (ge_of_tendsto (hpstar_lim j)
          (Filter.Eventually.of_forall fun t ↦ ((hq_seed_box t).2.2 j).1))
    · have hsum_tend : Filter.Tendsto (fun t ↦ ∑ i : k, β i * q_seed t i) Filter.atTop
          (nhds (∑ i : k, β i * pstar i)) :=
        tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_const_nhds.mul (hpstar_lim i)
      have hconst : Filter.Tendsto (fun _ : ℕ ↦ B_bud) Filter.atTop (nhds B_bud) :=
        tendsto_const_nhds
      exact tendsto_nhds_unique (hsum_tend.congr fun t ↦ (hq_seed_box t).2.1) hconst
    · refine ⟨?_, ?_⟩
      · exact ge_of_tendsto (hpstar_lim j)
          (Filter.Eventually.of_forall fun t ↦ ((hq_seed_box t).2.2 j).1)
      · exact le_of_tendsto (hpstar_lim j)
          (Filter.Eventually.of_forall fun t ↦ ((hq_seed_box t).2.2 j).2)
  have hq_seed_pstar_osc : ∀ m : ℕ, hilbertOsc (q_seed m) pstar ≤ M_seed * ρ ^ m := by
    intro m
    have hdiv_bound : ∀ j l : k,
        q_seed m j / pstar j ≤ Real.exp (M_seed * ρ ^ m) * (q_seed m l / pstar l) := by
      intro j l
      have hstep : ∀ n ≥ m,
          q_seed m j / q_seed n j ≤ Real.exp (M_seed * ρ ^ m) * (q_seed m l / q_seed n l) := by
        intro n hn
        have hosc := hq_seed_osc_mn hn
        have h1 : q_seed m j / q_seed n j ≤ hilbertMaxRatio (q_seed m) (q_seed n) :=
          div_le_hilbertMaxRatio _ _ j
        have h2 : hilbertMinRatio (q_seed m) (q_seed n) ≤ q_seed m l / q_seed n l :=
          hilbertMinRatio_le_div _ _ l
        have hmn_pos := hilbertMinRatio_pos (hq_seed_box m).1 (hq_seed_box n).1
        have hMn_pos : 0 < hilbertMaxRatio (q_seed m) (q_seed n) :=
          hmn_pos.trans_le (hilbertMinRatio_le_maxRatio _ _)
        have hexp_eq : hilbertMaxRatio (q_seed m) (q_seed n) /
            hilbertMinRatio (q_seed m) (q_seed n) =
            Real.exp (hilbertOsc (q_seed m) (q_seed n)) :=
          (Real.exp_log (div_pos hMn_pos hmn_pos)).symm
        calc
          q_seed m j / q_seed n j ≤ hilbertMaxRatio (q_seed m) (q_seed n) := h1
          _ = (hilbertMaxRatio (q_seed m) (q_seed n) / hilbertMinRatio (q_seed m) (q_seed n)) *
                hilbertMinRatio (q_seed m) (q_seed n) := by field_simp
          _ = Real.exp (hilbertOsc (q_seed m) (q_seed n)) *
                hilbertMinRatio (q_seed m) (q_seed n) := by rw [hexp_eq]
          _ ≤ Real.exp (M_seed * ρ ^ m) * (q_seed m l / q_seed n l) :=
            mul_le_mul (Real.exp_le_exp.mpr hosc) h2 hmn_pos.le (Real.exp_pos _).le
      have ht_lhs : Filter.Tendsto (fun n ↦ q_seed m j / q_seed n j) Filter.atTop
          (nhds (q_seed m j / pstar j)) :=
        tendsto_const_nhds.div (hpstar_lim j) (hpstar_box.1 j).ne'
      have ht_rhs : Filter.Tendsto
          (fun n ↦ Real.exp (M_seed * ρ ^ m) * (q_seed m l / q_seed n l)) Filter.atTop
          (nhds (Real.exp (M_seed * ρ ^ m) * (q_seed m l / pstar l))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.div (hpstar_lim l) (hpstar_box.1 l).ne')
      exact le_of_tendsto_of_tendsto ht_lhs ht_rhs (Filter.eventually_atTop.mpr ⟨m, hstep⟩)
    have hmax_le : hilbertMaxRatio (q_seed m) pstar ≤
        Real.exp (M_seed * ρ ^ m) * hilbertMinRatio (q_seed m) pstar := by
      refine Finset.sup'_le _ _ fun j _ ↦ ?_
      rw [← div_le_iff₀' (Real.exp_pos _)]
      dsimp only [hilbertMinRatio]
      rw [Finset.le_inf'_iff]
      intro l _
      rw [div_le_iff₀' (Real.exp_pos _)]
      exact hdiv_bound j l
    have hm_pos := hilbertMinRatio_pos (hq_seed_box m).1 hpstar_box.1
    have hM_pos : 0 < hilbertMaxRatio (q_seed m) pstar :=
      hm_pos.trans_le (hilbertMinRatio_le_maxRatio _ _)
    dsimp only [hilbertOsc]
    calc
      Real.log (hilbertMaxRatio (q_seed m) pstar / hilbertMinRatio (q_seed m) pstar) ≤
          Real.log (Real.exp (M_seed * ρ ^ m)) :=
        Real.log_le_log (div_pos hM_pos hm_pos) ((div_le_iff₀ hm_pos).mpr hmax_le)
      _ = M_seed * ρ ^ m := Real.log_exp _
  have hpstar_fp_box : inBox (T pstar) := hT_box pstar hpstar_box.1 hpstar_box.2.1.le
  have hpstar_fp : T pstar = pstar := by
    have hosc_bound : ∀ m : ℕ, hilbertOsc pstar (T pstar) ≤ 2 * M_seed * ρ ^ m := fun m ↦ by
      have htri := hilbertOsc_triangle hpstar_box.1 (hq_seed_box (m + 1)).1 hpstar_fp_box.1
      have h1 : hilbertOsc pstar (q_seed (m + 1)) ≤ M_seed * ρ ^ (m + 1) := by
        rw [hilbertOsc_symm hpstar_box.1 (hq_seed_box (m + 1)).1]
        exact hq_seed_pstar_osc (m + 1)
      have h2 : hilbertOsc (q_seed (m + 1)) (T pstar) ≤ ρ * (M_seed * ρ ^ m) := by
        change hilbertOsc (T (q_seed m)) (T pstar) ≤ _
        exact (hT_contraction (hq_seed_box m) hpstar_box).trans
          (mul_le_mul_of_nonneg_left (hq_seed_pstar_osc m) hρ.1.le)
      have hρ_pow : ρ ^ (m + 1) ≤ ρ ^ m := by
        rw [pow_succ]
        exact mul_le_of_le_one_right (pow_nonneg hρ.1.le m) hρ.2.le
      have h1' : M_seed * ρ ^ (m + 1) ≤ M_seed * ρ ^ m :=
        mul_le_mul_of_nonneg_left hρ_pow hM_seed_nn
      calc
        hilbertOsc pstar (T pstar) ≤
            hilbertOsc pstar (q_seed (m + 1)) + hilbertOsc (q_seed (m + 1)) (T pstar) := htri
        _ ≤ M_seed * ρ ^ m + ρ * (M_seed * ρ ^ m) := add_le_add (h1.trans h1') h2
        _ ≤ M_seed * ρ ^ m + 1 * (M_seed * ρ ^ m) := by
          gcongr
          · exact mul_nonneg hM_seed_nn (pow_nonneg hρ.1.le m)
          · exact hρ.2.le
        _ = 2 * M_seed * ρ ^ m := by ring
    have htend0 : Filter.Tendsto (fun m : ℕ ↦ 2 * M_seed * ρ ^ m) Filter.atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1.le hρ.2)
    have hosc_le0 : hilbertOsc pstar (T pstar) ≤ 0 :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds htend0 hosc_bound
    have hosc_eq0 : hilbertOsc pstar (T pstar) = 0 :=
      le_antisymm hosc_le0 (hilbertOsc_nonneg hpstar_box.1 hpstar_fp_box.1)
    ext j
    have hdiff := abs_sub_le_of_hilbertOsc hβ hpstar_box.1 hpstar_fp_box.1
      hpstar_box.2.1 hpstar_fp_box.2.1 j
    rw [hosc_eq0, Real.exp_zero, sub_self, mul_zero] at hdiff
    exact (sub_eq_zero.mp (abs_nonpos_iff.mp hdiff)).symm
  -- Prove quantitative geometric convergence from arbitrary strictly positive initial p 0.
  refine ⟨pstar, hpstar_box.1, hpstar_box.2.1, hpstar_fp, fun p hp0 hiter ↦ ?_⟩
  have hp_pos : ∀ t ≥ 1, ∀ j : k, 0 < p t j := by
    intro t ht
    induction t with
    | zero => omega
    | succ t ih =>
      rw [hiter t]
      by_cases ht0 : t = 0
      · subst ht0; exact hT_pos (p 0) hp0
      · exact hT_pos (p t) (ih (by omega))
  have hp_sum : ∀ t ≥ 1, ∑ i : k, β i * p t i = B_bud := by
    intro t ht
    induction t with
    | zero => omega
    | succ t _ =>
      rw [hiter t]
      by_cases ht0 : t = 0
      · subst ht0; exact hT_sum (p 0) hp0
      · exact hT_sum (p t) (hp_pos t (by omega))
  have hp_box : ∀ t ≥ 2, inBox (p t) := by
    intro t ht
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
    clear ht
    rw [add_comm 2 m]
    induction m with
    | zero =>
      rw [zero_add, show (2 : ℕ) = 1 + 1 from rfl, hiter 1]
      exact hT_box (p 1) (hp_pos 1 le_rfl) (hp_sum 1 le_rfl).le
    | succ m ih =>
      rw [Nat.add_right_comm, hiter (m + 2)]
      exact hT_box (p (m + 2)) ih.1 ih.2.1.le
  let D₂ : ℝ := hilbertOsc (p 2) pstar
  have hD₂_nn : 0 ≤ D₂ := hilbertOsc_nonneg (hp_box 2 le_rfl).1 hpstar_box.1
  have hp_osc_ge2 : ∀ m : ℕ, hilbertOsc (p (m + 2)) pstar ≤ ρ ^ m * D₂ := by
    intro m
    induction m with
    | zero => simp [D₂]
    | succ m ih =>
      calc
        hilbertOsc (p (m + 1 + 2)) pstar = hilbertOsc (T (p (m + 2))) (T pstar) := by
          rw [show m + 1 + 2 = m + 2 + 1 by omega, hiter (m + 2), hpstar_fp]
        _ ≤ ρ * hilbertOsc (p (m + 2)) pstar :=
          hT_contraction (hp_box (m + 2) (by omega)) hpstar_box
        _ ≤ ρ * (ρ ^ m * D₂) := mul_le_mul_of_nonneg_left ih hρ.1.le
        _ = ρ ^ (m + 1) * D₂ := by rw [pow_succ']; ring
  let β_min : ℝ := Finset.univ.inf' Finset.univ_nonempty β
  have hβ_min_pos : 0 < β_min := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hβ j
  let C_tail : ℝ := (B_bud / β_min) * Real.exp D₂ * (D₂ / ρ ^ 2)
  let C'_tail : ℝ := (B_bud / Smin) * Real.exp D₂ * (D₂ / ρ)
  let c1_p : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j ↦ |p 1 j - pstar j|
  let c1_τ : ℝ := |B_bud / ∑ i : k, β i * F (p 1) i - B_bud / ∑ i : k, β i * F pstar i|
  let C : ℝ := max C_tail (c1_p / ρ) + 1
  let C' : ℝ := max C'_tail (c1_τ / ρ) + 1
  have hC_tail_nn : 0 ≤ C_tail := mul_nonneg
    (mul_nonneg (div_pos hB_pos hβ_min_pos).le (Real.exp_pos _).le)
    (div_nonneg hD₂_nn (sq_nonneg _))
  have hC'_tail_nn : 0 ≤ C'_tail := mul_nonneg
    (mul_nonneg (div_pos hB_pos hSmin_pos).le (Real.exp_pos _).le)
    (div_nonneg hD₂_nn hρ.1.le)
  have hC_pos : 0 < C := by
    linarith [le_max_left C_tail (c1_p / ρ)]
  have hC'_pos : 0 < C' := by
    linarith [le_max_left C'_tail (c1_τ / ρ)]
  refine ⟨ρ, hρ, C, hC_pos, C', hC'_pos, fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht with rfl | ht2
  · constructor
    · intro j
      have hj : |p 1 j - pstar j| ≤ c1_p :=
        Finset.le_sup' (fun i ↦ |p 1 i - pstar i|) (Finset.mem_univ j)
      calc
        |p 1 j - pstar j| ≤ c1_p := hj
        _ = (c1_p / ρ) * ρ ^ 1 := by rw [pow_one, div_mul_cancel₀ _ hρ.1.ne']
        _ ≤ C * ρ ^ 1 := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hρ.1.le 1)
          linarith [le_max_right C_tail (c1_p / ρ)]
    · calc
        |B_bud / ∑ i : k, β i * F (p 1) i - B_bud / ∑ i : k, β i * F pstar i| = c1_τ := rfl
        _ = (c1_τ / ρ) * ρ ^ 1 := by rw [pow_one, div_mul_cancel₀ _ hρ.1.ne']
        _ ≤ C' * ρ ^ 1 := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hρ.1.le 1)
          linarith [le_max_right C'_tail (c1_τ / ρ)]
  · obtain ⟨m, hm_eq⟩ := Nat.exists_eq_add_of_le ht2
    have hm_t : t = m + 2 := by omega
    subst hm_t
    have hbox_t : inBox (p (m + 2)) := hp_box (m + 2) (by omega)
    have hosc_t : hilbertOsc (p (m + 2)) pstar ≤ ρ ^ m * D₂ := hp_osc_ge2 m
    have hosc_le_D₂ : hilbertOsc (p (m + 2)) pstar ≤ D₂ := by
      calc
        hilbertOsc (p (m + 2)) pstar ≤ ρ ^ m * D₂ := hosc_t
        _ ≤ 1 * D₂ := mul_le_mul_of_nonneg_right (pow_le_one₀ hρ.1.le hρ.2.le) hD₂_nn
        _ = D₂ := one_mul _
    have hρ_m_eq : ρ ^ m = ρ ^ (m + 2) / ρ ^ 2 := by
      rw [pow_add]
      have hρ2 : ρ ^ 2 ≠ 0 := pow_ne_zero 2 hρ.1.ne'
      rw [mul_div_cancel_right₀ _ hρ2]
    constructor
    · intro j
      have hdiff := abs_sub_le_of_hilbertOsc hβ hbox_t.1 hpstar_box.1 hbox_t.2.1
        hpstar_box.2.1 j
      have hexp := exp_sub_one_le_mul_of_le (hilbertOsc_nonneg hbox_t.1 hpstar_box.1) hosc_le_D₂
      have hβ_le : B_bud / β j ≤ B_bud / β_min :=
        div_le_div_of_nonneg_left hB_pos.le hβ_min_pos (Finset.inf'_le β (Finset.mem_univ j))
      calc
        |p (m + 2) j - pstar j| ≤
            (B_bud / β j) * (Real.exp (hilbertOsc (p (m + 2)) pstar) - 1) := hdiff
        _ ≤ (B_bud / β_min) * (Real.exp D₂ * hilbertOsc (p (m + 2)) pstar) :=
          mul_le_mul hβ_le hexp (sub_nonneg.mpr (Real.one_le_exp
            (hilbertOsc_nonneg hbox_t.1 hpstar_box.1))) (div_pos hB_pos hβ_min_pos).le
        _ ≤ (B_bud / β_min) * (Real.exp D₂ * (ρ ^ m * D₂)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hosc_t (Real.exp_pos _).le)
            (div_pos hB_pos hβ_min_pos).le
        _ = C_tail * ρ ^ (m + 2) := by
          dsimp only [C_tail]
          rw [hρ_m_eq]
          ring
        _ ≤ C * ρ ^ (m + 2) :=
          mul_le_mul_of_nonneg_right (by linarith [le_max_left C_tail (c1_p / ρ)])
            (pow_nonneg hρ.1.le (m + 2))
    · let s_t : ℝ := ∑ i : k, β i * F (p (m + 2)) i
      let s_star : ℝ := ∑ i : k, β i * F pstar i
      have hs_t_ge : Smin ≤ s_t :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (hF_bounds (p (m + 2)) hbox_t.1 hbox_t.2.1.le i).1 (hβ i).le
      have hs_star_ge : Smin ≤ s_star :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (hF_bounds pstar hpstar_box.1 hpstar_box.2.1.le i).1 (hβ i).le
      have hs_t_pos : 0 < s_t := hSmin_pos.trans_le hs_t_ge
      have hs_star_pos : 0 < s_star := hSmin_pos.trans_le hs_star_ge
      have hrat := hilbertRatio_bounds_of_budget_eq hβ hpstar_box.1
        (hbox_t.2.1.trans hpstar_box.2.1.symm)
      have ha_pos : 0 < hilbertMinRatio (p (m + 2)) pstar :=
        hilbertMinRatio_pos hbox_t.1 hpstar_box.1
      have hb_pos : 0 < hilbertMaxRatio (p (m + 2)) pstar :=
        ha_pos.trans_le (hilbertMinRatio_le_maxRatio _ _)
      have hexp_osc : hilbertMaxRatio (p (m + 2)) pstar / hilbertMinRatio (p (m + 2)) pstar =
          Real.exp (hilbertOsc (p (m + 2)) pstar) :=
        (Real.exp_log (div_pos hb_pos ha_pos)).symm
      have hb_le_exp : hilbertMaxRatio (p (m + 2)) pstar ≤
          Real.exp (hilbertOsc (p (m + 2)) pstar) := by
        rw [← hexp_osc]; exact le_div_self hb_pos.le ha_pos hrat.1
      have ha_ge_exp : Real.exp (-hilbertOsc (p (m + 2)) pstar) ≤
          hilbertMinRatio (p (m + 2)) pstar := by
        rw [Real.exp_neg, ← hexp_osc, inv_div]
        exact div_le_self ha_pos.le hrat.2
      have hFr := hF_rpow_bounds hbox_t hpstar_box
      have hbρ_le : (hilbertMaxRatio (p (m + 2)) pstar) ^ ρ ≤
          Real.exp (ρ * hilbertOsc (p (m + 2)) pstar) := by
        calc
          (hilbertMaxRatio (p (m + 2)) pstar) ^ ρ ≤
              (Real.exp (hilbertOsc (p (m + 2)) pstar)) ^ ρ :=
            Real.rpow_le_rpow hb_pos.le hb_le_exp hρ.1.le
          _ = Real.exp (hilbertOsc (p (m + 2)) pstar * ρ) :=
            (Real.exp_mul _ ρ).symm
          _ = Real.exp (ρ * hilbertOsc (p (m + 2)) pstar) := by rw [mul_comm]
      have haρ_ge : Real.exp (-(ρ * hilbertOsc (p (m + 2)) pstar)) ≤
          (hilbertMinRatio (p (m + 2)) pstar) ^ ρ := by
        calc
          Real.exp (-(ρ * hilbertOsc (p (m + 2)) pstar)) =
              Real.exp (-hilbertOsc (p (m + 2)) pstar * ρ) := by rw [mul_comm, neg_mul]
          _ = (Real.exp (-hilbertOsc (p (m + 2)) pstar)) ^ ρ := Real.exp_mul _ ρ
          _ ≤ (hilbertMinRatio (p (m + 2)) pstar) ^ ρ :=
            Real.rpow_le_rpow (Real.exp_pos _).le ha_ge_exp hρ.1.le
      have hs_upper : s_t ≤ Real.exp (ρ * hilbertOsc (p (m + 2)) pstar) * s_star := by
        calc
          s_t ≤ ∑ i : k, β i * ((hilbertMaxRatio (p (m + 2)) pstar) ^ ρ * F pstar i) :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hFr i).2 (hβ i).le
          _ = (hilbertMaxRatio (p (m + 2)) pstar) ^ ρ * s_star := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
          _ ≤ Real.exp (ρ * hilbertOsc (p (m + 2)) pstar) * s_star :=
            mul_le_mul_of_nonneg_right hbρ_le hs_star_pos.le
      have hs_lower : Real.exp (-(ρ * hilbertOsc (p (m + 2)) pstar)) * s_star ≤ s_t := by
        calc
          Real.exp (-(ρ * hilbertOsc (p (m + 2)) pstar)) * s_star ≤
              (hilbertMinRatio (p (m + 2)) pstar) ^ ρ * s_star :=
            mul_le_mul_of_nonneg_right haρ_ge hs_star_pos.le
          _ = ∑ i : k, β i * ((hilbertMinRatio (p (m + 2)) pstar) ^ ρ * F pstar i) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
          _ ≤ s_t := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hFr i).1 (hβ i).le
      let x : ℝ := ρ * hilbertOsc (p (m + 2)) pstar
      have hx_nn : 0 ≤ x := mul_nonneg hρ.1.le (hilbertOsc_nonneg hbox_t.1 hpstar_box.1)
      have hx_le : x ≤ D₂ := by
        have h1 : ρ * hilbertOsc (p (m + 2)) pstar ≤ 1 * hilbertOsc (p (m + 2)) pstar :=
          mul_le_mul_of_nonneg_right hρ.2.le (hilbertOsc_nonneg hbox_t.1 hpstar_box.1)
        linarith
      have h1m_exp : 1 - Real.exp (-x) ≤ Real.exp x - 1 := by
        have h2 : 1 - Real.exp (-x) = Real.exp (-x) * (Real.exp x - 1) := by
          rw [mul_sub, mul_one, Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos x).ne']
        rw [h2]
        exact mul_le_of_le_one_left (sub_nonneg.mpr (Real.one_le_exp hx_nn))
          (Real.exp_le_one_iff.mpr (by linarith))
      have hs_abs : |s_t - s_star| ≤ s_star * (Real.exp x - 1) := by
        rw [abs_le]
        constructor
        · calc
            -(s_star * (Real.exp x - 1)) ≤ -(s_star * (1 - Real.exp (-x))) :=
              neg_le_neg (mul_le_mul_of_nonneg_left h1m_exp hs_star_pos.le)
            _ = Real.exp (-x) * s_star - s_star := by ring
            _ ≤ s_t - s_star := sub_le_sub_right hs_lower s_star
        · calc
            s_t - s_star ≤ Real.exp x * s_star - s_star := sub_le_sub_right hs_upper s_star
            _ = s_star * (Real.exp x - 1) := by ring
      have hexp_x := exp_sub_one_le_mul_of_le hx_nn hx_le
      have hdiv_eq : B_bud / s_t - B_bud / s_star = B_bud * (s_star - s_t) / (s_t * s_star) := by
        field_simp [hs_t_pos.ne', hs_star_pos.ne']
      rw [hdiv_eq, abs_div, abs_mul, abs_of_pos hB_pos, abs_of_pos (mul_pos hs_t_pos hs_star_pos),
        abs_sub_comm s_star s_t]
      calc
        B_bud * |s_t - s_star| / (s_t * s_star) ≤
            B_bud * (s_star * (Real.exp D₂ * x)) / (Smin * s_star) := by
          refine div_le_div₀ (by positivity) ?_ (mul_pos hSmin_pos hs_star_pos)
            (mul_le_mul_of_nonneg_right hs_t_ge hs_star_pos.le)
          exact mul_le_mul_of_nonneg_left (hs_abs.trans (mul_le_mul_of_nonneg_left hexp_x
            hs_star_pos.le)) hB_pos.le
        _ = (B_bud / Smin) * Real.exp D₂ * x := by
          have hs' : s_star ≠ 0 := hs_star_pos.ne'
          have hSm' : Smin ≠ 0 := hSmin_pos.ne'
          field_simp
        _ ≤ (B_bud / Smin) * Real.exp D₂ * (ρ * (ρ ^ m * D₂)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hosc_t hρ.1.le) ?_
          exact mul_nonneg (div_pos hB_pos hSmin_pos).le (Real.exp_pos _).le
        _ = C'_tail * ρ ^ (m + 2) := by
          dsimp only [C'_tail]
          rw [hρ_m_eq]
          field_simp [hρ.1.ne']
        _ ≤ C' * ρ ^ (m + 2) :=
          mul_le_mul_of_nonneg_right (by linarith [le_max_left C'_tail (c1_τ / ρ)])
            (pow_nonneg hρ.1.le (m + 2))

end HilbertContraction

end Papers.arxiv_2107_02626
