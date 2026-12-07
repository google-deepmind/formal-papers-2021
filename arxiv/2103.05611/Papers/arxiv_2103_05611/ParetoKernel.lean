module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amine Allouah, Achraf Bahamou, and Omar Besbes, "Optimal Pricing with a Single Point",
arXiv:2103.05611 (v2), https://arxiv.org/abs/2103.05611. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Generalized Pareto Kernel $\Gamma_\alpha$, Inverse $\Gamma_\alpha^{-1}$, and $\overline{H}_\alpha$

This module formalizes the generalized Pareto survival family $\Gamma_\alpha$, its inverse
$\Gamma_\alpha^{-1}$, and the two-point Pareto survival interpolant
$\overline{H}_\alpha(v \mid (w, q_w), (w', q_{w'}))$ from Section 3 (`eq:H_bar`) of Amine Allouah,
Achraf Bahamou, and Omar Besbes, *Optimal Pricing with a Single Point* (`arXiv:2103.05611v2`).

## Main definitions

* `Papers.arxiv_2103_05611.gammaAlpha`: generalized Pareto survival kernel $\Gamma_\alpha(v)$ for
  $\alpha \in [0, 1]$ and $v \ge 0$, equal to $(1 + (1 - \alpha)v)^{-1/(1 - \alpha)}$ for
  $\alpha < 1$ and $e^{-v}$ for $\alpha = 1$.
* `Papers.arxiv_2103_05611.gammaAlphaInv`: inverse kernel $\Gamma_\alpha^{-1}(q)$ on $(0, 1]$,
  equal to $(q^{-(1 - \alpha)} - 1)/(1 - \alpha)$ for $\alpha < 1$ and $-\log q$ for $\alpha = 1$.
* `Papers.arxiv_2103_05611.condSurvivalH`: two-point Pareto survival interpolant
  $\overline{H}_\alpha(v \mid (w, q_w), (w', q_{w'}))$.

## Main results

* `Papers.arxiv_2103_05611.gammaAlpha_gammaAlphaInv`,
  `Papers.arxiv_2103_05611.gammaAlphaInv_gammaAlpha`: two-sided inverse identities between
  $\Gamma_\alpha$ and $\Gamma_\alpha^{-1}$.
* `Papers.arxiv_2103_05611.gammaAlphaInv_mul`,
  `Papers.arxiv_2103_05611.gammaAlpha_div_gammaAlpha`: multiplicative composition and ratio laws
  used in the two-piece Pareto characterization.
* `Papers.arxiv_2103_05611.hasDerivAt_condSurvivalH`: exact derivative of
  $v \mapsto \overline{H}_\alpha(v \mid \cdot)$.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Set

namespace Papers.arxiv_2103_05611

/-! ### Generalized Pareto survival kernel $\Gamma_\alpha$ -/

/-- Generalized Pareto survival kernel $\Gamma_\alpha(v)$ for $\alpha \in [0, 1]$ and $v \ge 0$,
equal to $(1 + (1 - \alpha)v)^{-1/(1 - \alpha)}$ for $\alpha < 1$ and $e^{-v}$ for $\alpha = 1$. -/
@[expose]
def gammaAlpha (α v : ℝ) : ℝ :=
  if α < 1 then (1 + (1 - α) * v) ^ (-(1 / (1 - α))) else Real.exp (-v)

theorem gammaAlpha_def (α v : ℝ) :
    gammaAlpha α v =
      if α < 1 then (1 + (1 - α) * v) ^ (-(1 / (1 - α))) else Real.exp (-v) :=
  rfl

@[simp]
theorem gammaAlpha_zero (α : ℝ) : gammaAlpha α 0 = 1 := by
  rw [gammaAlpha_def]
  split_ifs <;> simp

theorem gammaAlpha_of_lt_one {α : ℝ} (hα : α < 1) (v : ℝ) :
    gammaAlpha α v = (1 + (1 - α) * v) ^ (-(1 / (1 - α))) := by
  rw [gammaAlpha_def, ite_eq_left_iff]
  exact fun h ↦ absurd hα h

@[simp]
theorem gammaAlpha_one (v : ℝ) : gammaAlpha 1 v = Real.exp (-v) := by
  rw [gammaAlpha_def, ite_eq_right_iff]
  exact fun h ↦ absurd h (lt_irrefl 1)

@[simp]
theorem gammaAlpha_zero_alpha {v : ℝ} (hv : -1 < v) :
    gammaAlpha 0 v = (1 + v)⁻¹ := by
  rw [gammaAlpha_of_lt_one zero_lt_one]
  have hpos : 0 < 1 + v := by linarith
  simp [Real.rpow_neg_one]

theorem gammaAlpha_pos {α v : ℝ} (hα1 : α ≤ 1) (hv : 0 ≤ v) :
    0 < gammaAlpha α v := by
  rw [gammaAlpha_def]
  split_ifs with h
  · have h1 : 0 < 1 + (1 - α) * v := by
      have : 0 ≤ (1 - α) * v := mul_nonneg (sub_nonneg.2 hα1) hv
      linarith
    exact Real.rpow_pos_of_pos h1 _
  · exact Real.exp_pos _

theorem gammaAlpha_le_one {α v : ℝ} (hα1 : α ≤ 1) (hv : 0 ≤ v) :
    gammaAlpha α v ≤ 1 := by
  rw [gammaAlpha_def]
  split_ifs with h
  · have h1 : 1 ≤ 1 + (1 - α) * v := by
      have : 0 ≤ (1 - α) * v := mul_nonneg (sub_nonneg.2 hα1) hv
      linarith
    have hexp : -(1 / (1 - α)) ≤ 0 := by
      rw [neg_nonpos]
      exact one_div_nonneg.2 (sub_nonneg.2 hα1)
    exact Real.rpow_le_one_of_one_le_of_nonpos h1 hexp
  · exact Real.exp_le_one_iff.2 (neg_nonpos.2 hv)

theorem gammaAlpha_strictAntiOn {α : ℝ} (hα1 : α ≤ 1) :
    StrictAntiOn (gammaAlpha α) (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [gammaAlpha_def, gammaAlpha_def]
  split_ifs with h
  · have h1x : 0 < 1 + (1 - α) * x := by
      have : 0 ≤ (1 - α) * x := mul_nonneg (sub_nonneg.2 hα1) hx
      linarith
    have hlt : 1 + (1 - α) * x < 1 + (1 - α) * y := by
      linarith [mul_lt_mul_of_pos_left hxy (sub_pos.2 h)]
    have hexp : -(1 / (1 - α)) < 0 := neg_neg_of_pos (one_div_pos.2 (sub_pos.2 h))
    exact Real.rpow_lt_rpow_of_neg h1x hlt hexp
  · exact Real.exp_lt_exp.2 (neg_lt_neg hxy)

theorem gammaAlpha_antitoneOn {α : ℝ} (hα1 : α ≤ 1) :
    AntitoneOn (gammaAlpha α) (Set.Ici 0) :=
  (gammaAlpha_strictAntiOn hα1).antitoneOn

theorem hasDerivAt_gammaAlpha {α v : ℝ} (hα1 : α ≤ 1) (hv : 0 ≤ v) :
    HasDerivAt (gammaAlpha α) (-(gammaAlpha α v) ^ (2 - α)) v := by
  by_cases h : α < 1
  · rw [gammaAlpha_of_lt_one h]
    have hfun : gammaAlpha α = fun t ↦ (1 + (1 - α) * t) ^ (-(1 / (1 - α))) := by
      ext t; exact gammaAlpha_of_lt_one h t
    rw [hfun]
    have h1α : 0 < 1 - α := sub_pos.2 h
    have hbase : 0 < 1 + (1 - α) * v := by
      have : 0 ≤ (1 - α) * v := mul_nonneg h1α.le hv
      linarith
    have hlin : HasDerivAt (fun t ↦ 1 + (1 - α) * t) (1 - α) v := by
      simpa using ((hasDerivAt_id v).const_mul (1 - α)).const_add 1
    have hrpow := hlin.rpow_const (p := -(1 / (1 - α))) (Or.inl hbase.ne')
    have hval : (1 - α) * (-(1 / (1 - α))) * (1 + (1 - α) * v) ^ (-(1 / (1 - α)) - 1) =
        -((1 + (1 - α) * v) ^ (-(1 / (1 - α)))) ^ (2 - α) := by
      have hcoeff : (1 - α) * (-(1 / (1 - α))) = -1 := by field_simp
      have hexp : -(1 / (1 - α)) - 1 = (-(1 / (1 - α))) * (2 - α) := by field_simp; ring
      rw [hcoeff, hexp, Real.rpow_mul hbase.le]
      ring
    rwa [hval] at hrpow
  · have hαeq : α = 1 := le_antisymm hα1 (not_lt.1 h)
    subst hαeq
    rw [gammaAlpha_one]
    have hfun : gammaAlpha 1 = fun t ↦ Real.exp (-t) := by
      ext t; exact gammaAlpha_one t
    rw [hfun]
    have hexp : HasDerivAt (fun t ↦ Real.exp (-t)) (-Real.exp (-v)) v := by
      simpa using (hasDerivAt_id v).neg.exp
    convert hexp using 1
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]

/-! ### Inverse kernel $\Gamma_\alpha^{-1}$ -/

/-- Inverse $\Gamma_\alpha^{-1}(q)$ of the generalized Pareto survival kernel on $(0, 1]$, equal
to $(q^{-(1 - \alpha)} - 1) / (1 - \alpha)$ for $\alpha < 1$ and $-\log q$ for $\alpha = 1$. -/
@[expose]
def gammaAlphaInv (α q : ℝ) : ℝ :=
  if α < 1 then (q ^ (-(1 - α)) - 1) / (1 - α) else -Real.log q

theorem gammaAlphaInv_def (α q : ℝ) :
    gammaAlphaInv α q =
      if α < 1 then (q ^ (-(1 - α)) - 1) / (1 - α) else -Real.log q :=
  rfl

@[simp]
theorem gammaAlphaInv_one (α : ℝ) : gammaAlphaInv α 1 = 0 := by
  rw [gammaAlphaInv_def]
  split_ifs <;> simp

theorem gammaAlphaInv_of_lt_one {α : ℝ} (hα : α < 1) (q : ℝ) :
    gammaAlphaInv α q = (q ^ (-(1 - α)) - 1) / (1 - α) := by
  rw [gammaAlphaInv_def, ite_eq_left_iff]
  exact fun h ↦ absurd hα h

@[simp]
theorem gammaAlphaInv_one_eq (q : ℝ) : gammaAlphaInv 1 q = -Real.log q := by
  rw [gammaAlphaInv_def, ite_eq_right_iff]
  exact fun h ↦ absurd h (lt_irrefl 1)

@[simp]
theorem gammaAlphaInv_zero_alpha (q : ℝ) : gammaAlphaInv 0 q = q⁻¹ - 1 := by
  rw [gammaAlphaInv_of_lt_one zero_lt_one]
  simp [Real.rpow_neg_one]

theorem gammaAlphaInv_nonneg {α q : ℝ} (hα1 : α ≤ 1) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    0 ≤ gammaAlphaInv α q := by
  rw [gammaAlphaInv_def]
  split_ifs with h
  · have hpow : 1 ≤ q ^ (-(1 - α)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hq0 hq1 (neg_nonpos.2 (sub_nonneg.2 hα1))
    exact div_nonneg (sub_nonneg.2 hpow) (sub_nonneg.2 hα1)
  · exact neg_nonneg.2 (Real.log_nonpos hq0.le hq1)

theorem gammaAlphaInv_pos {α q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    0 < gammaAlphaInv α q := by
  rw [gammaAlphaInv_def]
  split_ifs with h
  · have hpow : 1 < q ^ (-(1 - α)) :=
      Real.one_lt_rpow_of_pos_of_lt_one_of_neg hq0 hq1 (neg_neg_of_pos (sub_pos.2 h))
    exact div_pos (sub_pos.2 hpow) (sub_pos.2 h)
  · exact neg_pos.2 (Real.log_neg hq0 hq1)

@[simp]
theorem gammaAlpha_gammaAlphaInv {α q : ℝ} (hq : 0 < q) :
    gammaAlpha α (gammaAlphaInv α q) = q := by
  rw [gammaAlpha_def, gammaAlphaInv_def]
  split_ifs with h
  · have h1α : 1 - α ≠ 0 := (sub_pos.2 h).ne'
    have hlin : 1 + (1 - α) * ((q ^ (-(1 - α)) - 1) / (1 - α)) = q ^ (-(1 - α)) := by
      field_simp
      ring
    rw [hlin, ← Real.rpow_mul hq.le]
    have hexp : -(1 - α) * -(1 / (1 - α)) = 1 := by field_simp
    rw [hexp, Real.rpow_one]
  · simp [Real.exp_log hq]

@[simp]
theorem gammaAlphaInv_gammaAlpha {α v : ℝ} (hα1 : α ≤ 1) (hv : 0 ≤ v) :
    gammaAlphaInv α (gammaAlpha α v) = v := by
  rw [gammaAlphaInv_def, gammaAlpha_def]
  split_ifs with h
  · have h1α : 1 - α ≠ 0 := (sub_pos.2 h).ne'
    have hbase : 0 ≤ 1 + (1 - α) * v := by
      have : 0 ≤ (1 - α) * v := mul_nonneg (sub_nonneg.2 hα1) hv
      linarith
    rw [← Real.rpow_mul hbase]
    have hexp : -(1 / (1 - α)) * -(1 - α) = 1 := by field_simp
    rw [hexp, Real.rpow_one]
    field_simp
    ring
  · simp

theorem gammaAlphaInv_strictAntiOn (α : ℝ) :
    StrictAntiOn (gammaAlphaInv α) (Set.Ioi 0) := by
  intro x hx y hy hxy
  rw [gammaAlphaInv_def, gammaAlphaInv_def]
  split_ifs with h
  · have h1α : 0 < 1 - α := sub_pos.2 h
    have hrpow : y ^ (-(1 - α)) < x ^ (-(1 - α)) :=
      Real.rpow_lt_rpow_of_neg hx hxy (neg_neg_of_pos h1α)
    exact div_lt_div_of_pos_right (sub_lt_sub_right hrpow 1) h1α
  · exact neg_lt_neg (Real.log_lt_log hx hxy)

theorem gammaAlphaInv_mul {α u v : ℝ} (hα1 : α ≤ 1) (hu : 0 < u) (hv : 0 < v) :
    gammaAlphaInv α (u * v) =
      gammaAlphaInv α u + gammaAlphaInv α v +
        (1 - α) * gammaAlphaInv α u * gammaAlphaInv α v := by
  by_cases h : α < 1
  · rw [gammaAlphaInv_of_lt_one h, gammaAlphaInv_of_lt_one h, gammaAlphaInv_of_lt_one h]
    have h1α : 1 - α ≠ 0 := (sub_pos.2 h).ne'
    rw [Real.mul_rpow hu.le hv.le]
    field_simp
    ring
  · have hαeq : α = 1 := le_antisymm hα1 (not_lt.1 h)
    subst hαeq
    simp only [gammaAlphaInv_one_eq, Real.log_mul hu.ne' hv.ne']
    ring

theorem gammaAlpha_div_gammaAlpha {α u v : ℝ} (hα1 : α ≤ 1) (huv : v ≤ u) (hv : 0 ≤ v) :
    gammaAlpha α u / gammaAlpha α v =
      gammaAlpha α ((u - v) / (1 + (1 - α) * v)) := by
  by_cases h : α < 1
  · rw [gammaAlpha_of_lt_one h, gammaAlpha_of_lt_one h, gammaAlpha_of_lt_one h]
    have h1α : 0 < 1 - α := sub_pos.2 h
    have hbv : 0 < 1 + (1 - α) * v := by positivity
    have hbu : 0 < 1 + (1 - α) * u := by
      have : (1 - α) * v ≤ (1 - α) * u := mul_le_mul_of_nonneg_left huv h1α.le
      linarith
    have hratio : 1 + (1 - α) * ((u - v) / (1 + (1 - α) * v)) =
        (1 + (1 - α) * u) / (1 + (1 - α) * v) := by
      field_simp
      ring
    rw [hratio, Real.div_rpow hbu.le hbv.le]
  · have hαeq : α = 1 := le_antisymm hα1 (not_lt.1 h)
    subst hαeq
    simp only [gammaAlpha_one]
    rw [← Real.exp_sub]
    congr 1
    ring

/-! ### Two-point Pareto survival interpolant $\overline{H}_\alpha$ -/

/-- Two-point generalized Pareto survival interpolant
$\overline{H}_\alpha(v \mid (w, q_w), (w', q_{w'}))$ for $0 \le w < w'$ and
$0 < q_{w'} \le q_w \le 1$, extended by $q_w$ for $v \le w$ and $0$ when $v > w$ and
$q_{w'} \le 0$. -/
@[expose]
def condSurvivalH (α v w qw w' qw' : ℝ) : ℝ :=
  if v ≤ w then qw
  else if qw' ≤ 0 then 0
  else qw * gammaAlpha α (gammaAlphaInv α (qw' / qw) * ((v - w) / (w' - w)))

theorem condSurvivalH_def (α v w qw w' qw' : ℝ) :
    condSurvivalH α v w qw w' qw' =
      if v ≤ w then qw
      else if qw' ≤ 0 then 0
      else qw * gammaAlpha α (gammaAlphaInv α (qw' / qw) * ((v - w) / (w' - w))) :=
  rfl

@[simp]
theorem condSurvivalH_le {α v w qw w' qw' : ℝ} (hv : v ≤ w) :
    condSurvivalH α v w qw w' qw' = qw := by
  rw [condSurvivalH_def, ite_eq_left_iff]
  exact fun h ↦ absurd hv h

theorem condSurvivalH_self (α w qw w' qw' : ℝ) :
    condSurvivalH α w w qw w' qw' = qw :=
  condSurvivalH_le le_rfl

theorem condSurvivalH_of_gt {α v w qw w' qw' : ℝ} (hv : w < v) (hqw' : 0 < qw') :
    condSurvivalH α v w qw w' qw' =
      qw * gammaAlpha α (gammaAlphaInv α (qw' / qw) * ((v - w) / (w' - w))) := by
  rw [condSurvivalH_def]
  split_ifs with h1 h2
  · exact absurd hv (not_lt.2 h1)
  · exact absurd hqw' (not_lt.2 h2)
  · rfl

@[simp]
theorem condSurvivalH_right {α w qw w' qw' : ℝ} (hww' : w < w') (hqw : 0 < qw) (hqw' : 0 < qw') :
    condSurvivalH α w' w qw w' qw' = qw' := by
  rw [condSurvivalH_of_gt hww' hqw', div_self (sub_pos.2 hww').ne', mul_one,
    gammaAlpha_gammaAlphaInv (div_pos hqw' hqw), mul_div_cancel₀ _ hqw.ne']

theorem condSurvivalH_nonneg {α v w qw w' qw' : ℝ} (hα1 : α ≤ 1)
    (hww' : w < w') (hqw : 0 < qw) (hqw' : qw' ≤ qw) :
    0 ≤ condSurvivalH α v w qw w' qw' := by
  rw [condSurvivalH_def]
  split_ifs with hv hq0
  · exact hqw.le
  · exact le_rfl
  · have hqpos : 0 < qw' := lt_of_not_ge hq0
    have harg : 0 ≤ gammaAlphaInv α (qw' / qw) * ((v - w) / (w' - w)) :=
      mul_nonneg (gammaAlphaInv_nonneg hα1 (div_pos hqpos hqw) ((div_le_one hqw).2 hqw'))
        (div_nonneg (sub_nonneg.2 (le_of_not_ge hv)) (sub_pos.2 hww').le)
    exact mul_nonneg hqw.le (gammaAlpha_pos hα1 harg).le

theorem condSurvivalH_le_left {α v w qw w' qw' : ℝ} (hα1 : α ≤ 1)
    (hww' : w < w') (hqw : 0 < qw) (hqw' : qw' ≤ qw) :
    condSurvivalH α v w qw w' qw' ≤ qw := by
  rw [condSurvivalH_def]
  split_ifs with hv hq0
  · exact le_rfl
  · exact hqw.le
  · have hqpos : 0 < qw' := lt_of_not_ge hq0
    have harg : 0 ≤ gammaAlphaInv α (qw' / qw) * ((v - w) / (w' - w)) :=
      mul_nonneg (gammaAlphaInv_nonneg hα1 (div_pos hqpos hqw) ((div_le_one hqw).2 hqw'))
        (div_nonneg (sub_nonneg.2 (le_of_not_ge hv)) (sub_pos.2 hww').le)
    calc
      qw * gammaAlpha α (gammaAlphaInv α (qw' / qw) * ((v - w) / (w' - w))) ≤ qw * 1 :=
        mul_le_mul_of_nonneg_left (gammaAlpha_le_one hα1 harg) hqw.le
      _ = qw := mul_one qw

theorem condSurvivalH_pos {α v w qw w' qw' : ℝ} (hα1 : α ≤ 1)
    (hww' : w < w') (hqw : 0 < qw) (hqw' : 0 < qw') (hle : qw' ≤ qw) :
    0 < condSurvivalH α v w qw w' qw' := by
  by_cases hv : v ≤ w
  · simp [hv, hqw]
  · rw [condSurvivalH_of_gt (lt_of_not_ge hv) hqw']
    have harg : 0 ≤ gammaAlphaInv α (qw' / qw) * ((v - w) / (w' - w)) :=
      mul_nonneg (gammaAlphaInv_nonneg hα1 (div_pos hqw' hqw) ((div_le_one hqw).2 hle))
        (div_nonneg (sub_nonneg.2 (le_of_not_ge hv)) (sub_pos.2 hww').le)
    exact mul_pos hqw (gammaAlpha_pos hα1 harg)

theorem condSurvivalH_antitoneOn {α w qw w' qw' : ℝ} (hα1 : α ≤ 1)
    (hww' : w < w') (hqw : 0 < qw) (hqw' : qw' ≤ qw) :
    AntitoneOn (fun v ↦ condSurvivalH α v w qw w' qw') (Set.Ici w) := by
  intro x hx y hy hxy
  dsimp only
  by_cases hxq0 : qw' ≤ 0
  · by_cases hxw : x ≤ w
    · obtain rfl : x = w := le_antisymm hxw hx
      rw [condSurvivalH_self]
      exact condSurvivalH_le_left hα1 hww' hqw hqw'
    · have hyw : ¬y ≤ w := fun hyw ↦ hxw (hxy.trans hyw)
      rw [condSurvivalH_def, ite_eq_right_iff.2 (fun h ↦ absurd h hyw),
        ite_eq_left_iff.2 (fun h ↦ absurd hxq0 h)]
      exact condSurvivalH_nonneg hα1 hww' hqw hqw'
  · have hqpos : 0 < qw' := lt_of_not_ge hxq0
    have heq (z : ℝ) (hz : w ≤ z) :
        condSurvivalH α z w qw w' qw' =
          qw * gammaAlpha α (gammaAlphaInv α (qw' / qw) * ((z - w) / (w' - w))) := by
      rcases eq_or_lt_of_le hz with rfl | hlt
      · simp
      · exact condSurvivalH_of_gt hlt hqpos
    rw [heq x hx, heq y hy]
    refine mul_le_mul_of_nonneg_left (gammaAlpha_antitoneOn hα1 ?_ ?_ ?_) hqw.le
    · exact mul_nonneg (gammaAlphaInv_nonneg hα1 (div_pos hqpos hqw) ((div_le_one hqw).2 hqw'))
        (div_nonneg (sub_nonneg.2 hx) (sub_pos.2 hww').le)
    · exact mul_nonneg (gammaAlphaInv_nonneg hα1 (div_pos hqpos hqw) ((div_le_one hqw).2 hqw'))
        (div_nonneg (sub_nonneg.2 hy) (sub_pos.2 hww').le)
    · exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (sub_le_sub_right hxy w) (sub_pos.2 hww').le)
        (gammaAlphaInv_nonneg hα1 (div_pos hqpos hqw) ((div_le_one hqw).2 hqw'))

theorem continuousOn_condSurvivalH {α w qw w' qw' : ℝ} (hα1 : α ≤ 1)
    (hww' : w < w') (hqw : 0 < qw) (hqw' : 0 < qw') (hle : qw' ≤ qw) :
    ContinuousOn (fun v ↦ condSurvivalH α v w qw w' qw') (Set.Ici w) := by
  have heq : Set.EqOn (fun v ↦ condSurvivalH α v w qw w' qw')
      (fun v ↦ qw * gammaAlpha α (gammaAlphaInv α (qw' / qw) * ((v - w) / (w' - w))))
      (Set.Ici w) := by
    intro v hv
    rcases eq_or_lt_of_le hv with rfl | hlt
    · simp
    · exact condSurvivalH_of_gt hlt hqw'
  refine ContinuousOn.congr ?_ heq
  by_cases h : α < 1
  · have hfun :
        (fun v ↦ qw * gammaAlpha α (gammaAlphaInv α (qw' / qw) * ((v - w) / (w' - w)))) =
        fun v ↦ qw * (1 + (1 - α) * (gammaAlphaInv α (qw' / qw) * ((v - w) / (w' - w)))) ^
          (-(1 / (1 - α))) := by
      ext v; rw [gammaAlpha_of_lt_one h]
    rw [hfun]
    refine ContinuousOn.const_mul ?_ qw
    refine ContinuousOn.rpow_const (by fun_prop) (fun v hv ↦ Or.inl ?_)
    have h1 : 0 ≤ gammaAlphaInv α (qw' / qw) * ((v - w) / (w' - w)) :=
      mul_nonneg (gammaAlphaInv_nonneg hα1 (div_pos hqw' hqw) ((div_le_one hqw).2 hle))
        (div_nonneg (sub_nonneg.2 hv) (sub_pos.2 hww').le)
    have h2 : 0 ≤ (1 - α) * (gammaAlphaInv α (qw' / qw) * ((v - w) / (w' - w))) :=
      mul_nonneg (sub_nonneg.2 hα1) h1
    linarith
  · have hαeq : α = 1 := le_antisymm hα1 (not_lt.1 h)
    subst hαeq
    simp only [gammaAlpha_one]
    fun_prop

theorem hasDerivAt_condSurvivalH {α v w qw w' qw' : ℝ} (hα1 : α ≤ 1)
    (hww' : w < w') (hqw : 0 < qw) (hqw' : 0 < qw') (hle : qw' ≤ qw) (hv : w < v) :
    HasDerivAt (fun t ↦ condSurvivalH α t w qw w' qw')
      (-(qw * (gammaAlphaInv α (qw' / qw) / (w' - w)) *
        (gammaAlpha α (gammaAlphaInv α (qw' / qw) * ((v - w) / (w' - w)))) ^ (2 - α))) v := by
  have hev : (fun t ↦ condSurvivalH α t w qw w' qw') =ᶠ[nhds v]
      (fun t ↦ qw * gammaAlpha α (gammaAlphaInv α (qw' / qw) * ((t - w) / (w' - w)))) := by
    refine eventually_nhds_iff.2 ⟨Set.Ioi w, fun t ht ↦ condSurvivalH_of_gt ht hqw', isOpen_Ioi, hv⟩
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have harg : 0 ≤ gammaAlphaInv α (qw' / qw) * ((v - w) / (w' - w)) :=
    mul_nonneg (gammaAlphaInv_nonneg hα1 (div_pos hqw' hqw) ((div_le_one hqw).2 hle))
      (div_nonneg (sub_pos.2 hv).le (sub_pos.2 hww').le)
  have hlin : HasDerivAt (fun t ↦ gammaAlphaInv α (qw' / qw) * ((t - w) / (w' - w)))
      (gammaAlphaInv α (qw' / qw) / (w' - w)) v := by
    have h1 : HasDerivAt (fun t ↦ (t - w) / (w' - w)) (1 / (w' - w)) v :=
      ((hasDerivAt_id v).sub_const w).div_const (w' - w)
    have h3 := h1.const_mul (gammaAlphaInv α (qw' / qw))
    have h4 : gammaAlphaInv α (qw' / qw) * (1 / (w' - w)) =
        gammaAlphaInv α (qw' / qw) / (w' - w) := by ring
    rwa [h4] at h3
  have hcomp := ((hasDerivAt_gammaAlpha hα1 harg).comp v hlin).const_mul qw
  have hval : qw * (-(gammaAlpha α (gammaAlphaInv α (qw' / qw) * ((v - w) / (w' - w)))) ^ (2 - α) *
      (gammaAlphaInv α (qw' / qw) / (w' - w))) =
      -(qw * (gammaAlphaInv α (qw' / qw) / (w' - w)) *
        (gammaAlpha α (gammaAlphaInv α (qw' / qw) * ((v - w) / (w' - w)))) ^ (2 - α)) := by
    ring
  rwa [hval] at hcomp

theorem condSurvivalH_rescale {α c v w qw w' qw' : ℝ} (hc : 0 < c) :
    condSurvivalH α (c * v) (c * w) qw (c * w') qw' =
      condSurvivalH α v w qw w' qw' := by
  rw [condSurvivalH_def, condSurvivalH_def]
  have hle : c * v ≤ c * w ↔ v ≤ w := mul_le_mul_iff_right₀ hc
  have hdiv : (c * v - c * w) / (c * w' - c * w) = (v - w) / (w' - w) := by
    have : c * v - c * w = c * (v - w) := by ring
    have this2 : c * w' - c * w = c * (w' - w) := by ring
    rw [this, this2, mul_div_mul_left _ _ hc.ne']
  simp only [hle, hdiv]

theorem gammaAlphaInv_antitoneOn (α : ℝ) :
    AntitoneOn (gammaAlphaInv α) (Set.Ioi 0) :=
  (gammaAlphaInv_strictAntiOn α).antitoneOn

theorem gammaAlpha_lt_iff {α : ℝ} (hα1 : α ≤ 1) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    gammaAlpha α u < gammaAlpha α v ↔ v < u :=
  (gammaAlpha_strictAntiOn hα1).lt_iff_gt hu hv

theorem gammaAlpha_le_iff {α : ℝ} (hα1 : α ≤ 1) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    gammaAlpha α u ≤ gammaAlpha α v ↔ v ≤ u :=
  (gammaAlpha_strictAntiOn hα1).le_iff_ge hu hv

theorem gammaAlphaInv_le_iff (α : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    gammaAlphaInv α x ≤ gammaAlphaInv α y ↔ y ≤ x :=
  (gammaAlphaInv_strictAntiOn α).le_iff_ge hx hy

theorem gammaAlphaInv_lt_iff (α : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    gammaAlphaInv α x < gammaAlphaInv α y ↔ y < x :=
  (gammaAlphaInv_strictAntiOn α).lt_iff_gt hx hy

theorem gammaAlpha_gammaAlphaInv_le_iff {α u q : ℝ} (hα1 : α ≤ 1) (hu : 0 ≤ u) (hq : 0 < q) :
    gammaAlpha α u ≤ q ↔ gammaAlphaInv α q ≤ u := by
  by_cases hq1 : q ≤ 1
  · conv_lhs => rw [← gammaAlpha_gammaAlphaInv (α := α) hq]
    exact gammaAlpha_le_iff hα1 hu (gammaAlphaInv_nonneg hα1 hq hq1)
  · have hqgt : 1 < q := lt_of_not_ge hq1
    have h1 : gammaAlpha α u ≤ q := (gammaAlpha_le_one hα1 hu).trans hqgt.le
    have h2 : gammaAlphaInv α q ≤ u := by
      have hlt : gammaAlphaInv α q < gammaAlphaInv α 1 :=
        (gammaAlphaInv_lt_iff α hq zero_lt_one).2 hqgt
      rw [gammaAlphaInv_one] at hlt
      exact hlt.le.trans hu
    exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩

theorem le_gammaAlpha_gammaAlphaInv_iff {α u q : ℝ} (hα1 : α ≤ 1) (hu : 0 ≤ u) (hq : 0 < q) :
    q ≤ gammaAlpha α u ↔ u ≤ gammaAlphaInv α q := by
  by_cases hq1 : q ≤ 1
  · conv_lhs => rw [← gammaAlpha_gammaAlphaInv (α := α) hq]
    exact gammaAlpha_le_iff hα1 (gammaAlphaInv_nonneg hα1 hq hq1) hu
  · have hqgt : 1 < q := lt_of_not_ge hq1
    have h1 : ¬q ≤ gammaAlpha α u := not_le.2 ((gammaAlpha_le_one hα1 hu).trans_lt hqgt)
    have h2 : ¬u ≤ gammaAlphaInv α q := by
      have hlt : gammaAlphaInv α q < gammaAlphaInv α 1 :=
        (gammaAlphaInv_lt_iff α hq zero_lt_one).2 hqgt
      rw [gammaAlphaInv_one] at hlt
      exact not_le.2 (hlt.trans_le hu)
    exact iff_of_false h1 h2

theorem hasDerivAt_gammaAlphaInv {α q : ℝ} (hα1 : α ≤ 1) (hq : 0 < q) :
    HasDerivAt (gammaAlphaInv α) (-(q ^ (α - 2))) q := by
  by_cases h : α < 1
  · have hfun : gammaAlphaInv α = fun t ↦ (t ^ (-(1 - α)) - 1) / (1 - α) := by
      ext t; exact gammaAlphaInv_of_lt_one h t
    rw [hfun]
    have h1α : 1 - α ≠ 0 := (sub_pos.2 h).ne'
    have hid : HasDerivAt (fun t : ℝ ↦ t) 1 q := hasDerivAt_id q
    have hpow := hid.rpow_const (p := -(1 - α)) (Or.inl hq.ne')
    have hder := (hpow.sub_const 1).div_const (1 - α)
    refine hder.congr_deriv ?_
    have hexp : -(1 - α) - 1 = α - 2 := by ring
    rw [one_mul, hexp]
    field_simp [h1α]
  · have hα_eq : α = 1 := le_antisymm hα1 (not_lt.1 h)
    subst hα_eq
    have hfun : gammaAlphaInv 1 = fun t ↦ -Real.log t := by
      ext t; exact gammaAlphaInv_one_eq t
    rw [hfun]
    refine (Real.hasDerivAt_log hq.ne').neg.congr_deriv ?_
    rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]

theorem condSurvivalH_mono_qw' {α v w qw w' q₁ q₂ : ℝ} (hα1 : α ≤ 1) (hww' : w < w')
    (hqw : 0 < qw) (hq1 : 0 < q₁) (hq12 : q₁ ≤ q₂) (hq2 : q₂ ≤ qw) (hv : w ≤ v) :
    condSurvivalH α v w qw w' q₁ ≤ condSurvivalH α v w qw w' q₂ := by
  rcases eq_or_lt_of_le hv with rfl | hlt
  · simp
  · rw [condSurvivalH_of_gt hlt hq1, condSurvivalH_of_gt hlt (hq1.trans_le hq12)]
    refine mul_le_mul_of_nonneg_left ?_ hqw.le
    have hinv2 : 0 ≤ gammaAlphaInv α (q₂ / qw) :=
      gammaAlphaInv_nonneg hα1 (div_pos (hq1.trans_le hq12) hqw) ((div_le_one hqw).2 hq2)
    have hinv1 : 0 ≤ gammaAlphaInv α (q₁ / qw) :=
      gammaAlphaInv_nonneg hα1 (div_pos hq1 hqw) ((div_le_one hqw).2 (hq12.trans hq2))
    have hratio : 0 ≤ (v - w) / (w' - w) := div_nonneg (sub_pos.2 hlt).le (sub_pos.2 hww').le
    refine gammaAlpha_antitoneOn hα1 (mul_nonneg hinv2 hratio) (mul_nonneg hinv1 hratio) ?_
    refine mul_le_mul_of_nonneg_right ?_ hratio
    exact (gammaAlphaInv_le_iff α (div_pos (hq1.trans_le hq12) hqw) (div_pos hq1 hqw)).2
      (div_le_div_of_nonneg_right hq12 hqw.le)

theorem condSurvivalH_mono_left {α v w₁ w₂ w' q : ℝ} (hα1 : α ≤ 1) (hw12 : w₁ ≤ w₂)
    (hw2' : w₂ < w') (hq0 : 0 < q) (hq1 : q ≤ 1) (hv : w₂ ≤ v) (hv' : v ≤ w') :
    condSurvivalH α v w₁ 1 w' q ≤ condSurvivalH α v w₂ 1 w' q := by
  rcases eq_or_lt_of_le hv with rfl | hvgt
  · rw [condSurvivalH_self]
    exact condSurvivalH_le_left hα1 (hw12.trans_lt hw2') zero_lt_one hq1
  · have hv1 : w₁ < v := hw12.trans_lt hvgt
    rw [condSurvivalH_of_gt hv1 hq0, condSurvivalH_of_gt hvgt hq0, one_mul, one_mul, div_one]
    have hinv : 0 ≤ gammaAlphaInv α q := gammaAlphaInv_nonneg hα1 hq0 hq1
    have hf1 : 0 ≤ (v - w₁) / (w' - w₁) :=
      div_nonneg (sub_pos.2 hv1).le (sub_pos.2 (hw12.trans_lt hw2')).le
    have hf2 : 0 ≤ (v - w₂) / (w' - w₂) :=
      div_nonneg (sub_pos.2 hvgt).le (sub_pos.2 hw2').le
    refine gammaAlpha_antitoneOn hα1 (mul_nonneg hinv hf2) (mul_nonneg hinv hf1) ?_
    refine mul_le_mul_of_nonneg_left ?_ hinv
    rw [div_le_div_iff₀ (sub_pos.2 hw2') (sub_pos.2 (hw12.trans_lt hw2'))]
    nlinarith

/-! ### Unimodality of $v \mapsto v \Gamma_\alpha(\beta(v - w))$ -/

theorem hasDerivAt_mul_gammaAlpha_sub {α β w v : ℝ} (hα1 : α ≤ 1) (hβ : 0 < β)
    (hv : α < 1 → w - 1 / ((1 - α) * β) < v) :
    HasDerivAt (fun t : ℝ ↦ t * gammaAlpha α (β * (t - w)))
      ((1 - (1 - α) * β * w - α * β * v) *
        (if α < 1 then (1 + (1 - α) * (β * (v - w))) ^ (-(1 / (1 - α)) - 1)
         else Real.exp (-(β * (v - w))))) v := by
  by_cases h : α < 1
  · have h1α : 0 < 1 - α := sub_pos.2 h
    have hv_lo : w - 1 / ((1 - α) * β) < v := hv h
    have hbase : 0 < 1 + (1 - α) * (β * (v - w)) := by
      have h1 : (1 - α) * β * (w - 1 / ((1 - α) * β)) < (1 - α) * β * v :=
        mul_lt_mul_of_pos_left hv_lo (mul_pos h1α hβ)
      have h2 : (1 - α) * β * (w - 1 / ((1 - α) * β)) = (1 - α) * β * w - 1 := by
        field_simp [h1α.ne', hβ.ne']
      linarith
    have hfun : (fun t : ℝ ↦ t * gammaAlpha α (β * (t - w))) =ᶠ[nhds v]
        (fun t : ℝ ↦ t * (1 + (1 - α) * (β * (t - w))) ^ (-(1 / (1 - α)))) := by
      filter_upwards with t
      rw [gammaAlpha_of_lt_one h]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hfun
    have hid : HasDerivAt (fun t : ℝ ↦ t) 1 v := hasDerivAt_id v
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 + (1 - α) * (β * (t - w))) ((1 - α) * β) v := by
      simpa using ((hid.sub_const w).const_mul β).const_mul (1 - α) |>.const_add 1
    have hpow := hlin.rpow_const (p := -(1 / (1 - α))) (Or.inl hbase.ne')
    refine (hid.mul hpow).congr_deriv (Eq.symm ?_)
    simp only [h, ↓reduceIte]
    have hcoeff : (1 - α) * β * -(1 / (1 - α)) = -β := by field_simp [h1α.ne']
    have hexp : (1 + (1 - α) * (β * (v - w))) ^ (-(1 / (1 - α))) =
        (1 + (1 - α) * (β * (v - w))) *
          (1 + (1 - α) * (β * (v - w))) ^ (-(1 / (1 - α)) - 1) := by
      have hid' : -(1 / (1 - α)) = 1 + (-(1 / (1 - α)) - 1) := by ring
      conv_lhs => rw [hid']
      rw [Real.rpow_add hbase, Real.rpow_one]
    rw [one_mul]
    calc (1 - (1 - α) * β * w - α * β * v) *
          (1 + (1 - α) * (β * (v - w))) ^ (-(1 / (1 - α)) - 1)
        = ((1 + (1 - α) * (β * (v - w))) - β * v) *
            (1 + (1 - α) * (β * (v - w))) ^ (-(1 / (1 - α)) - 1) := by ring
      _ = (1 + (1 - α) * (β * (v - w))) *
            (1 + (1 - α) * (β * (v - w))) ^ (-(1 / (1 - α)) - 1) +
          v * ((1 + (1 - α) * (β * (v - w))) ^ (-(1 / (1 - α)) - 1) * -β) := by ring
      _ = (1 + (1 - α) * (β * (v - w))) ^ (-(1 / (1 - α))) +
          v * ((1 + (1 - α) * (β * (v - w))) ^ (-(1 / (1 - α)) - 1) * -β) := by rw [← hexp]
      _ = (1 + (1 - α) * (β * (v - w))) ^ (-(1 / (1 - α))) +
          v * ((1 - α) * β * -(1 / (1 - α)) *
            (1 + (1 - α) * (β * (v - w))) ^ (-(1 / (1 - α)) - 1)) := by
        rw [hcoeff]; ring
  · have hα_eq : α = 1 := le_antisymm hα1 (not_lt.1 h)
    subst hα_eq
    have hfun : (fun t : ℝ ↦ t * gammaAlpha 1 (β * (t - w))) =
        fun t ↦ t * Real.exp (-(β * (t - w))) := by
      ext t; rw [gammaAlpha_one]
    rw [hfun]
    have hid : HasDerivAt (fun t : ℝ ↦ t) 1 v := hasDerivAt_id v
    have hlin : HasDerivAt (fun t : ℝ ↦ -(β * (t - w))) (-β) v := by
      have h1 : HasDerivAt (fun t : ℝ ↦ β * (t - w)) β v := by
        simpa using (hid.sub_const w).const_mul β
      exact h1.neg
    have hexp := hlin.exp
    refine (hid.mul hexp).congr_deriv ?_
    simp only [lt_irrefl, ↓reduceIte]
    ring

private lemma deriv_factor_pos {α β w t : ℝ} (hβ : 0 < β)
    (ht : α < 1 → w - 1 / ((1 - α) * β) < t) :
    0 < (if α < 1 then (1 + (1 - α) * (β * (t - w))) ^ (-(1 / (1 - α)) - 1)
         else Real.exp (-(β * (t - w)))) := by
  split_ifs with h
  · have h1α : 0 < 1 - α := sub_pos.2 h
    have hbase : 0 < 1 + (1 - α) * (β * (t - w)) := by
      have h1 : (1 - α) * β * (w - 1 / ((1 - α) * β)) < (1 - α) * β * t :=
        mul_lt_mul_of_pos_left (ht h) (mul_pos h1α hβ)
      have h2 : (1 - α) * β * (w - 1 / ((1 - α) * β)) = (1 - α) * β * w - 1 := by
        field_simp [h1α.ne', hβ.ne']
      linarith
    exact Real.rpow_pos_of_pos hbase _
  · exact Real.exp_pos _

theorem monotoneOn_mul_gammaAlpha_sub {α β w v₀ r : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ : 0 < β)
    (hv₀ : α < 1 → w - 1 / ((1 - α) * β) < v₀)
    (hr : α * β * r ≤ 1 - (1 - α) * β * w) :
    MonotoneOn (fun t : ℝ ↦ t * gammaAlpha α (β * (t - w))) (Set.Icc v₀ r) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc v₀ r) ?_ ?_ ?_
  · intro t ht
    have htd : α < 1 → w - 1 / ((1 - α) * β) < t := fun h ↦ lt_of_lt_of_le (hv₀ h) ht.1
    exact (hasDerivAt_mul_gammaAlpha_sub hα1 hβ htd).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have htd : α < 1 → w - 1 / ((1 - α) * β) < t := fun h ↦ (hv₀ h).trans ht.1
    exact (hasDerivAt_mul_gammaAlpha_sub hα1 hβ htd).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have htd : α < 1 → w - 1 / ((1 - α) * β) < t := fun h ↦ (hv₀ h).trans ht.1
    rw [(hasDerivAt_mul_gammaAlpha_sub hα1 hβ htd).deriv]
    refine mul_nonneg ?_ (deriv_factor_pos hβ htd).le
    have hmul : α * β * t ≤ α * β * r :=
      mul_le_mul_of_nonneg_left ht.2.le (mul_nonneg hα0 hβ.le)
    linarith

theorem antitoneOn_mul_gammaAlpha_sub {α β w v₀ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ : 0 < β)
    (hv₀ : α < 1 → w - 1 / ((1 - α) * β) < v₀)
    (hr : 1 - (1 - α) * β * w ≤ α * β * v₀) :
    AntitoneOn (fun t : ℝ ↦ t * gammaAlpha α (β * (t - w))) (Set.Ici v₀) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici v₀) ?_ ?_ ?_
  · intro t ht
    have htd : α < 1 → w - 1 / ((1 - α) * β) < t := fun h ↦ lt_of_lt_of_le (hv₀ h) ht
    exact (hasDerivAt_mul_gammaAlpha_sub hα1 hβ htd).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    have htd : α < 1 → w - 1 / ((1 - α) * β) < t := fun h ↦ (hv₀ h).trans ht
    exact (hasDerivAt_mul_gammaAlpha_sub hα1 hβ htd).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    have htd : α < 1 → w - 1 / ((1 - α) * β) < t := fun h ↦ (hv₀ h).trans ht
    rw [(hasDerivAt_mul_gammaAlpha_sub hα1 hβ htd).deriv]
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (deriv_factor_pos hβ htd).le
    have hmul : α * β * v₀ ≤ α * β * t :=
      mul_le_mul_of_nonneg_left ht.le (mul_nonneg hα0 hβ.le)
    linarith

/-- Unimodality and maximum of $t \mapsto t \Gamma_\alpha(\beta(t - w))$ on $[v_0, \infty)$ for
$\alpha \in (0, 1]$ (`lemma:reserve_price_gamma_lambda`). -/
theorem mul_gammaAlpha_sub_le_max {α β w v₀ v : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ : 0 < β)
    (hv₀ : α < 1 → w - 1 / ((1 - α) * β) < v₀) (hv : v₀ ≤ v) :
    let r := max ((1 - (1 - α) * β * w) / (β * α)) v₀
    v * gammaAlpha α (β * (v - w)) ≤ r * gammaAlpha α (β * (r - w)) := by
  intro r
  set r₀ : ℝ := (1 - (1 - α) * β * w) / (β * α)
  have hr₀_eq : α * β * r₀ = 1 - (1 - α) * β * w := by
    dsimp [r₀]; field_simp [hα0.ne', hβ.ne']
  rcases le_or_gt r₀ v₀ with hle | hlt
  · have hr_eq : r = v₀ := max_eq_right hle
    rw [hr_eq]
    have hv₀_cond : 1 - (1 - α) * β * w ≤ α * β * v₀ := by
      have : α * β * r₀ ≤ α * β * v₀ :=
        mul_le_mul_of_nonneg_left hle (mul_pos hα0 hβ).le
      linarith
    exact (antitoneOn_mul_gammaAlpha_sub hα0.le hα1 hβ hv₀ hv₀_cond) le_rfl hv hv
  · have hr_eq : r = r₀ := max_eq_left hlt.le
    rw [hr_eq]
    have hr₀_dom : α < 1 → w - 1 / ((1 - α) * β) < r₀ := fun h ↦ (hv₀ h).trans hlt
    rcases le_total v r₀ with hvr | hrv
    · exact (monotoneOn_mul_gammaAlpha_sub hα0.le hα1 hβ hv₀ hr₀_eq.le)
        ⟨hv, hvr⟩ ⟨hlt.le, le_rfl⟩ hvr
    · exact (antitoneOn_mul_gammaAlpha_sub hα0.le hα1 hβ hr₀_dom hr₀_eq.ge)
        le_rfl hrv hrv

/-- Global maximum of $t \mapsto t \Gamma_\alpha(\beta(t - w))$ when
$1 - (1 - \alpha)\beta w > 0$. -/
theorem mul_gammaAlpha_sub_le_max_of_pos {α β w v : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ : 0 < β) (hv : α < 1 → w - 1 / ((1 - α) * β) < v)
    (hpos : 0 < 1 - (1 - α) * β * w) :
    let r₀ := (1 - (1 - α) * β * w) / (β * α)
    v * gammaAlpha α (β * (v - w)) ≤ r₀ * gammaAlpha α (β * (r₀ - w)) := by
  intro r₀
  have hr₀_dom : α < 1 → w - 1 / ((1 - α) * β) < r₀ := by
    intro h
    have h1α : 0 < 1 - α := sub_pos.2 h
    have hdiff : r₀ - (w - 1 / ((1 - α) * β)) =
        (1 - (1 - α) * β * w) / (α * (1 - α) * β) := by
      dsimp [r₀]; field_simp [hα0.ne', h1α.ne', hβ.ne']; ring
    rw [← sub_pos, hdiff]; positivity
  by_cases hv_lt : v < r₀
  · have := mul_gammaAlpha_sub_le_max hα0 hα1 hβ hv (le_refl v)
    rwa [max_eq_left hv_lt.le] at this
  · have := mul_gammaAlpha_sub_le_max hα0 hα1 hβ hr₀_dom (not_lt.1 hv_lt)
    rwa [max_eq_left le_rfl] at this

theorem monotoneOn_mul_gammaAlpha_zero_sub {β w : ℝ} (hβ : 0 < β) (hw : β * w ≤ 1) :
    MonotoneOn (fun t : ℝ ↦ t * gammaAlpha 0 (β * (t - w))) {t : ℝ | w - 1 / β < t} := by
  intro x hx y hy hxy
  dsimp only at hx hy ⊢
  have hle : (1 - (1 - 0) * β * w) ≥ 0 := by linarith
  have hmono := monotoneOn_mul_gammaAlpha_sub (α := 0) le_rfl zero_le_one hβ
    (fun _ ↦ by simpa using hx) (by linarith) (r := y)
  exact hmono ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy

theorem antitoneOn_mul_gammaAlpha_zero_sub {β w : ℝ} (hβ : 0 < β) (hw : 1 ≤ β * w) :
    AntitoneOn (fun t : ℝ ↦ t * gammaAlpha 0 (β * (t - w))) {t : ℝ | w - 1 / β < t} := by
  intro x hx y hy hxy
  dsimp only at hx hy ⊢
  have hanti := antitoneOn_mul_gammaAlpha_sub (α := 0) le_rfl zero_le_one hβ
    (fun _ ↦ by simpa using hx) (by linarith)
  exact hanti le_rfl hxy hxy

end Papers.arxiv_2103_05611
