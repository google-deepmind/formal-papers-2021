module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R B Paris, "The asymptotic expansion of a
   Mathieu-exponential series", arXiv:2111.09623 (v2), https://arxiv.org/abs/2111.09623. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09623.AsymptoticExpansions
public import Papers.arxiv_2111_09623.BranchPointIntegrals
public import Papers.arxiv_2111_09623.ContourDecompositions
public import Papers.arxiv_2111_09623.ContourDecompositionsPlus
public import Papers.arxiv_2111_09623.HigherMuRecurrence

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Analytic Continuation of `` and `` to Higher Real Orders $\mu > 0$

This module formalizes in Lean with standard axioms the analytic continuation argument of
`main.tex` Section 4 (lines 469–475), extending the branch-point contributions $H_\mu^\pm$ and
the sectorial contour decompositions `` and `` from $0 < \mu < 1$ to all
non-integer real orders $\mu > 0$:

1. `branchContMinus` and `branchContPlus`: recursive continuation of $H_\mu^\pm(a; \lambda)$ via
   $-(2\mu a)^{-1} \partial_a$, together with `analyticOnNhd_branchContMinus` and
   `analyticOnNhd_branchContPlus` on $\Sigma_{\pi / 2}$.
2. `mathieuExpSeriesMinus_eq_cont` and `mathieuExpSeriesPlus_eq_cont`: exact sectorial
   decompositions across $\Sigma_{\pi / 2}$ for all non-integer $\mu > 0$ and $\lambda > 0$.
3. `hasAllOrdersPoincareExpansion_branchContMinus`,
   `hasAllOrdersPoincareExpansion_branchContMinus_ray`,
   `hasAllOrdersPoincareExpansion_branchContPlus`, and
   `hasAllOrdersPoincareExpansion_branchContPlus_ray`: Stokes-subsector Poincaré expansions
   `` and `` for all non-integer $\mu > 0$.

## Source correspondence

* `main.tex` (`arXiv:2111.09623v2`), Section 4 (lines 469–475).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set MeasureTheory Asymptotics
open scoped Nat Topology Real

namespace Papers.arxiv_2111_09623

/-! ### 1. Recursive Continuation and Holomorphy on $\Sigma_{\pi / 2}$ -/

/-- Analytic continuation of the alternating branch-point contribution $H_\mu^-(a; \lambda)$ to
all real $\mu > 0$ ($\mu \notin \mathbb{N}_{\ge 1}$) via the parameter-shift differentiation
recurrence (`main.tex` Section 4, lines 469–475). -/
def branchContMinus (μ : ℝ) (a : ℂ) (lam : ℝ) : ℂ :=
  if μ < 1 then branchIntegralMinus μ a lam
  else -(1 / (2 * ((μ - 1 : ℝ) : ℂ) * a)) *
    deriv (fun z : ℂ ↦ branchContMinus (μ - 1) z lam) a
termination_by ⌊max μ 0⌋₊
decreasing_by
  rename_i hlt
  have h1 : 1 ≤ μ := not_lt.mp hlt
  rw [max_eq_left (by linarith : 0 ≤ μ - 1), max_eq_left (by linarith : 0 ≤ μ),
    Nat.floor_sub_one]
  exact Nat.sub_lt (Nat.floor_pos.mpr h1) Nat.zero_lt_one

/-- Analytic continuation of the non-alternating branch-point contribution $H_\mu^+(a; \lambda)$
to all real $\mu > 0$ ($\mu \notin \mathbb{N}_{\ge 1}$) via the parameter-shift differentiation
recurrence (`main.tex` Section 4, lines 469–475). -/
def branchContPlus (μ : ℝ) (a : ℂ) (lam : ℝ) : ℂ :=
  if μ < 1 then branchIntegralPlus μ a lam
  else -(1 / (2 * ((μ - 1 : ℝ) : ℂ) * a)) *
    deriv (fun z : ℂ ↦ branchContPlus (μ - 1) z lam) a
termination_by ⌊max μ 0⌋₊
decreasing_by
  rename_i hlt
  have h1 : 1 ≤ μ := not_lt.mp hlt
  rw [max_eq_left (by linarith : 0 ≤ μ - 1), max_eq_left (by linarith : 0 ≤ μ),
    Nat.floor_sub_one]
  exact Nat.sub_lt (Nat.floor_pos.mpr h1) Nat.zero_lt_one

/-- Agreement of `branchContMinus` with `branchIntegralMinus` for $\mu < 1$. -/
theorem branchContMinus_of_lt_one {μ : ℝ} (hμ : μ < 1) (a : ℂ) (lam : ℝ) :
    branchContMinus μ a lam = branchIntegralMinus μ a lam := by
  unfold branchContMinus
  simp only [hμ, ↓reduceIte]

/-- Agreement of `branchContPlus` with `branchIntegralPlus` for $\mu < 1$. -/
theorem branchContPlus_of_lt_one {μ : ℝ} (hμ : μ < 1) (a : ℂ) (lam : ℝ) :
    branchContPlus μ a lam = branchIntegralPlus μ a lam := by
  unfold branchContPlus
  simp only [hμ, ↓reduceIte]

/-- Parameter-shift recurrence for `branchContMinus` at $\mu \ge 0$. -/
theorem branchContMinus_add_one {μ : ℝ} (hμ0 : 0 ≤ μ) (a : ℂ) (lam : ℝ) :
    branchContMinus (μ + 1) a lam =
      -(1 / (2 * (μ : ℂ) * a)) * deriv (fun z : ℂ ↦ branchContMinus μ z lam) a := by
  conv_lhs => unfold branchContMinus
  have hnot : ¬ (μ + 1 < 1) := by linarith
  simp only [hnot, ↓reduceIte, add_sub_cancel_right]

/-- Parameter-shift recurrence for `branchContPlus` at $\mu \ge 0$. -/
theorem branchContPlus_add_one {μ : ℝ} (hμ0 : 0 ≤ μ) (a : ℂ) (lam : ℝ) :
    branchContPlus (μ + 1) a lam =
      -(1 / (2 * (μ : ℂ) * a)) * deriv (fun z : ℂ ↦ branchContPlus μ z lam) a := by
  conv_lhs => unfold branchContPlus
  have hnot : ¬ (μ + 1 < 1) := by linarith
  simp only [hnot, ↓reduceIte, add_sub_cancel_right]

private lemma analyticOnNhd_cont_aux (F : ℝ → ℂ → ℂ)
    (hbase : ∀ {μ : ℝ}, μ < 1 → AnalyticOnNhd ℂ (fun a ↦ F μ a) (Complex.openSector (Real.pi / 2)))
    (hstep : ∀ {μ : ℝ}, 0 ≤ μ → ∀ a : ℂ,
      F (μ + 1) a = -(1 / (2 * (μ : ℂ) * a)) * deriv (fun z : ℂ ↦ F μ z) a) :
    ∀ (n : ℕ) {μ : ℝ}, ⌊max μ 0⌋₊ = n → (μ < 1 ∨ ∀ k : ℕ, μ ≠ (k : ℝ) + 1) →
      AnalyticOnNhd ℂ (fun a ↦ F μ a) (Complex.openSector (Real.pi / 2)) := by
  intro n
  induction n with
  | zero =>
    intro μ hn _
    have hlt : max μ 0 < 1 := Nat.floor_eq_zero.mp hn
    exact hbase (lt_of_le_of_lt (le_max_left _ _) hlt)
  | succ m ih =>
    intro μ hn hμ_cond
    have hge1 : 1 ≤ μ := by
      by_contra hlt
      push Not at hlt
      have : ⌊max μ 0⌋₊ = 0 := Nat.floor_eq_zero.mpr (max_lt hlt zero_lt_one)
      omega
    have hμ_ni : ∀ k : ℕ, μ ≠ (k : ℝ) + 1 :=
      hμ_cond.resolve_left (not_lt.mpr hge1)
    have hμ0_pos : 0 < μ - 1 := lt_of_le_of_ne (by linarith) fun h0 ↦
      hμ_ni 0 (by simp; linarith)
    have hfl0 : ⌊max (μ - 1) 0⌋₊ = m := by
      rw [max_eq_left hμ0_pos.le]
      have hmax : max μ 0 = μ := max_eq_left (by linarith)
      rw [hmax] at hn
      rw [Nat.floor_sub_one, hn, Nat.add_sub_cancel]
    have hcond0 : (μ - 1) < 1 ∨ ∀ k : ℕ, (μ - 1) ≠ (k : ℝ) + 1 := by
      right
      intro k hk
      exact hμ_ni (k + 1) (by push_cast; linarith)
    have hana0 := ih hfl0 hcond0
    have hana_deriv : AnalyticOnNhd ℂ (fun a : ℂ ↦ deriv (fun z ↦ F (μ - 1) z) a)
        (Complex.openSector (Real.pi / 2)) := hana0.deriv
    have hana_pref : AnalyticOnNhd ℂ (fun a : ℂ ↦ -(1 / (2 * ((μ - 1 : ℝ) : ℂ) * a)))
        (Complex.openSector (Real.pi / 2)) := by
      intro a ha
      have ha0 : a ≠ 0 := (Complex.mem_openSector_iff.mp ha).1
      have hμ0_ne : ((μ - 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ0_pos.ne'
      exact (analyticAt_const.div (analyticAt_const.mul analyticAt_id)
        (mul_ne_zero (mul_ne_zero two_ne_zero hμ0_ne) ha0)).neg
    have hfun : (fun a : ℂ ↦ F μ a) =
        fun a : ℂ ↦ -(1 / (2 * ((μ - 1 : ℝ) : ℂ) * a)) * deriv (fun z ↦ F (μ - 1) z) a := by
      ext a
      have h1 := hstep hμ0_pos.le a
      rwa [sub_add_cancel] at h1
    rw [hfun]
    exact hana_pref.mul hana_deriv

/-- Complex holomorphy of `branchContMinus μ · lam` on $\Sigma_{\pi / 2}$ whenever $\mu < 1$ or
$\mu \notin \mathbb{N}_{\ge 1}$. -/
theorem analyticOnNhd_branchContMinus {μ : ℝ} (hμ : μ < 1 ∨ ∀ k : ℕ, μ ≠ (k : ℝ) + 1)
    (lam : ℝ) :
    AnalyticOnNhd ℂ (fun a : ℂ ↦ branchContMinus μ a lam) (Complex.openSector (Real.pi / 2)) :=
  analyticOnNhd_cont_aux (fun μ₀ a ↦ branchContMinus μ₀ a lam)
    (fun {μ₀} hlt ↦ by
      simp_rw [branchContMinus_of_lt_one hlt]
      exact analyticOnNhd_branchIntegralMinus hlt lam)
    (fun {μ₀} h0 a ↦ branchContMinus_add_one h0 a lam)
    ⌊max μ 0⌋₊ rfl hμ

/-- Complex holomorphy of `branchContPlus μ · lam` on $\Sigma_{\pi / 2}$ whenever $\mu < 1$ or
$\mu \notin \mathbb{N}_{\ge 1}$. -/
theorem analyticOnNhd_branchContPlus {μ : ℝ} (hμ : μ < 1 ∨ ∀ k : ℕ, μ ≠ (k : ℝ) + 1)
    (lam : ℝ) :
    AnalyticOnNhd ℂ (fun a : ℂ ↦ branchContPlus μ a lam) (Complex.openSector (Real.pi / 2)) :=
  analyticOnNhd_cont_aux (fun μ₀ a ↦ branchContPlus μ₀ a lam)
    (fun {μ₀} hlt ↦ by
      simp_rw [branchContPlus_of_lt_one hlt]
      exact analyticOnNhd_branchIntegralPlus hlt lam)
    (fun {μ₀} h0 a ↦ branchContPlus_add_one h0 a lam)
    ⌊max μ 0⌋₊ rfl hμ

/-! ### 2. Continuation of `` and `` to Higher Non-Integer $\mu > 0$ -/

private lemma analyticOnNhd_half_div_cpow (μ : ℝ) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ 1 / (2 * z ^ ((2 * μ : ℝ) : ℂ)))
      (Complex.openSector (Real.pi / 2)) := by
  intro z hz
  have hz_sp : z ∈ Complex.slitPlane :=
    Complex.openSector_subset_slitPlane (by linarith [Real.pi_pos]) hz
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz_sp
  have hpow_ne : z ^ ((2 * μ : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h ↦ hz0 h.1
  exact analyticAt_const.div (analyticAt_const.mul (analyticAt_id.cpow analyticAt_const hz_sp))
    (mul_ne_zero two_ne_zero hpow_ne)

private lemma mathieuExpSeriesMinus_eq_cont_aux {lam : ℝ} (hlam : 0 < lam) :
    ∀ (n : ℕ) {μ : ℝ}, ⌊μ⌋₊ = n → 0 < μ → (∀ k : ℕ, μ ≠ (k : ℝ) + 1) →
      ∀ {a : ℂ}, a ∈ Complex.openSector (Real.pi / 2) →
        mathieuExpSeriesMinus μ a lam =
          1 / (2 * a ^ ((2 * μ : ℝ) : ℂ)) + branchContMinus μ a lam +
            besselSumMinusHol μ a lam := by
  intro n
  induction n with
  | zero =>
    intro μ hn hμ0 _ a ha
    have hμ1 : μ < 1 := Nat.floor_eq_zero.mp hn
    rw [branchContMinus_of_lt_one hμ1, mathieuExpSeriesMinus_eq hμ0 hμ1 hlam ha]
  | succ m ih =>
    intro μ hn hμ0 hμ_ni a ha
    have h1 : 1 ≤ μ := not_lt.mp fun hlt ↦ by
      have h0 : ⌊μ⌋₊ = 0 := Nat.floor_eq_zero.mpr hlt
      omega
    let μ₀ : ℝ := μ - 1
    have hμ₀_pos : 0 < μ₀ := lt_of_le_of_ne (by linarith) fun h ↦
      hμ_ni 0 (by dsimp [μ₀] at h; simp; linarith)
    have hμ₀_fl : ⌊μ₀⌋₊ = m := by dsimp [μ₀]; rw [Nat.floor_sub_one, hn, Nat.add_sub_cancel]
    have hμ₀_ni : ∀ k : ℕ, μ₀ ≠ (k : ℝ) + 1 := fun k hk ↦
      hμ_ni (k + 1) (by dsimp [μ₀] at hk; push_cast; linarith)
    have hμ_eq : μ = μ₀ + 1 := by dsimp [μ₀]; ring
    have hev : (fun z : ℂ ↦ mathieuExpSeriesMinus μ₀ z lam) =ᶠ[𝓝 a]
        fun z : ℂ ↦ 1 / (2 * z ^ ((2 * μ₀ : ℝ) : ℂ)) + branchContMinus μ₀ z lam +
          besselSumMinusHol μ₀ z lam := by
      filter_upwards [(Complex.isOpen_openSector (Real.pi / 2)).mem_nhds ha] with z hz
      exact ih hμ₀_fl hμ₀_pos hμ₀_ni hz
    have hd1 : DifferentiableAt ℂ (fun z : ℂ ↦ 1 / (2 * z ^ ((2 * μ₀ : ℝ) : ℂ))) a :=
      (analyticOnNhd_half_div_cpow μ₀ a ha).differentiableAt
    have hd2 : DifferentiableAt ℂ (fun z : ℂ ↦ branchContMinus μ₀ z lam) a :=
      (analyticOnNhd_branchContMinus (Or.inr hμ₀_ni) lam a ha).differentiableAt
    have hd3 : DifferentiableAt ℂ (fun z : ℂ ↦ besselSumMinusHol μ₀ z lam) a :=
      (analyticOnNhd_besselSumMinusHol μ₀ lam a ha).differentiableAt
    have hsumd : HasDerivAt
        (fun z : ℂ ↦ 1 / (2 * z ^ ((2 * μ₀ : ℝ) : ℂ)) + branchContMinus μ₀ z lam +
          besselSumMinusHol μ₀ z lam)
        (deriv (fun z : ℂ ↦ 1 / (2 * z ^ ((2 * μ₀ : ℝ) : ℂ))) a +
          deriv (fun z : ℂ ↦ branchContMinus μ₀ z lam) a +
          deriv (fun z : ℂ ↦ besselSumMinusHol μ₀ z lam) a) a :=
      (hd1.hasDerivAt.add hd2.hasDerivAt).add hd3.hasDerivAt
    have hderiv_eq : deriv (fun z : ℂ ↦ mathieuExpSeriesMinus μ₀ z lam) a =
        deriv (fun z : ℂ ↦ 1 / (2 * z ^ ((2 * μ₀ : ℝ) : ℂ))) a +
          deriv (fun z : ℂ ↦ branchContMinus μ₀ z lam) a +
          deriv (fun z : ℂ ↦ besselSumMinusHol μ₀ z lam) a := by
      rw [hev.deriv_eq, hsumd.deriv]
    rw [hμ_eq, mathieuExpSeriesMinus_add_one_eq_neg_deriv hlam hμ₀_pos.ne' ha, hderiv_eq,
      mul_add, mul_add, ← half_div_cpow_add_one_eq_neg_deriv hμ₀_pos.ne' ha,
      ← branchContMinus_add_one hμ₀_pos.le a lam,
      ← besselSumMinusHol_add_one_eq_neg_deriv hμ₀_pos.ne' ha lam]

/-- Sectorial contour decomposition (`` extended via Section 4 lines 469–475) for
$S_\mu^-(a; \lambda)$ across $\Sigma_{\pi / 2}$ for all non-integer $\mu > 0$ and $\lambda > 0$.
-/
theorem mathieuExpSeriesMinus_eq_cont {μ lam : ℝ} (hμ0 : 0 < μ)
    (hμ_ni : ∀ k : ℕ, μ ≠ (k : ℝ) + 1) (hlam : 0 < lam) {a : ℂ}
    (ha : a ∈ Complex.openSector (Real.pi / 2)) :
    mathieuExpSeriesMinus μ a lam =
      1 / (2 * a ^ ((2 * μ : ℝ) : ℂ)) + branchContMinus μ a lam + besselSumMinusHol μ a lam :=
  mathieuExpSeriesMinus_eq_cont_aux hlam ⌊μ⌋₊ rfl hμ0 hμ_ni ha

private lemma mathieuExpSeriesPlus_eq_cont_aux {lam : ℝ} (hlam : 0 < lam) :
    ∀ (n : ℕ) {μ : ℝ}, ⌊μ⌋₊ = n → 0 < μ → (∀ k : ℕ, μ ≠ (k : ℝ) + 1) →
      ∀ {a : ℂ}, a ∈ Complex.openSector (Real.pi / 2) →
        mathieuExpSeriesPlus μ a lam =
          1 / (2 * a ^ ((2 * μ : ℝ) : ℂ)) + laplaceMathieuIntegral μ a lam +
            branchContPlus μ a lam + besselSumPlusHol μ a lam := by
  intro n
  induction n with
  | zero =>
    intro μ hn hμ0 _ a ha
    have hμ1 : μ < 1 := Nat.floor_eq_zero.mp hn
    rw [branchContPlus_of_lt_one hμ1, mathieuExpSeriesPlus_eq hμ0 hμ1 hlam ha]
  | succ m ih =>
    intro μ hn hμ0 hμ_ni a ha
    have h1 : 1 ≤ μ := not_lt.mp fun hlt ↦ by
      have h0 : ⌊μ⌋₊ = 0 := Nat.floor_eq_zero.mpr hlt
      omega
    let μ₀ : ℝ := μ - 1
    have hμ₀_pos : 0 < μ₀ := lt_of_le_of_ne (by linarith) fun h ↦
      hμ_ni 0 (by dsimp [μ₀] at h; simp; linarith)
    have hμ₀_fl : ⌊μ₀⌋₊ = m := by dsimp [μ₀]; rw [Nat.floor_sub_one, hn, Nat.add_sub_cancel]
    have hμ₀_ni : ∀ k : ℕ, μ₀ ≠ (k : ℝ) + 1 := fun k hk ↦
      hμ_ni (k + 1) (by dsimp [μ₀] at hk; push_cast; linarith)
    have hμ_eq : μ = μ₀ + 1 := by dsimp [μ₀]; ring
    have hev : (fun z : ℂ ↦ mathieuExpSeriesPlus μ₀ z lam) =ᶠ[𝓝 a]
        fun z : ℂ ↦ 1 / (2 * z ^ ((2 * μ₀ : ℝ) : ℂ)) + laplaceMathieuIntegral μ₀ z lam +
          branchContPlus μ₀ z lam + besselSumPlusHol μ₀ z lam := by
      filter_upwards [(Complex.isOpen_openSector (Real.pi / 2)).mem_nhds ha] with z hz
      exact ih hμ₀_fl hμ₀_pos hμ₀_ni hz
    have hd1 : DifferentiableAt ℂ (fun z : ℂ ↦ 1 / (2 * z ^ ((2 * μ₀ : ℝ) : ℂ))) a :=
      (analyticOnNhd_half_div_cpow μ₀ a ha).differentiableAt
    have hd2 : DifferentiableAt ℂ (fun z : ℂ ↦ laplaceMathieuIntegral μ₀ z lam) a :=
      (analyticOnNhd_laplaceMathieuIntegral μ₀ hlam a ha).differentiableAt
    have hd3 : DifferentiableAt ℂ (fun z : ℂ ↦ branchContPlus μ₀ z lam) a :=
      (analyticOnNhd_branchContPlus (Or.inr hμ₀_ni) lam a ha).differentiableAt
    have hd4 : DifferentiableAt ℂ (fun z : ℂ ↦ besselSumPlusHol μ₀ z lam) a :=
      (analyticOnNhd_besselSumPlusHol μ₀ lam a ha).differentiableAt
    have hsumd : HasDerivAt
        (fun z : ℂ ↦ 1 / (2 * z ^ ((2 * μ₀ : ℝ) : ℂ)) + laplaceMathieuIntegral μ₀ z lam +
          branchContPlus μ₀ z lam + besselSumPlusHol μ₀ z lam)
        (deriv (fun z : ℂ ↦ 1 / (2 * z ^ ((2 * μ₀ : ℝ) : ℂ))) a +
          deriv (fun z : ℂ ↦ laplaceMathieuIntegral μ₀ z lam) a +
          deriv (fun z : ℂ ↦ branchContPlus μ₀ z lam) a +
          deriv (fun z : ℂ ↦ besselSumPlusHol μ₀ z lam) a) a :=
      ((hd1.hasDerivAt.add hd2.hasDerivAt).add hd3.hasDerivAt).add hd4.hasDerivAt
    have hderiv_eq : deriv (fun z : ℂ ↦ mathieuExpSeriesPlus μ₀ z lam) a =
        deriv (fun z : ℂ ↦ 1 / (2 * z ^ ((2 * μ₀ : ℝ) : ℂ))) a +
          deriv (fun z : ℂ ↦ laplaceMathieuIntegral μ₀ z lam) a +
          deriv (fun z : ℂ ↦ branchContPlus μ₀ z lam) a +
          deriv (fun z : ℂ ↦ besselSumPlusHol μ₀ z lam) a := by
      rw [hev.deriv_eq, hsumd.deriv]
    rw [hμ_eq, mathieuExpSeriesPlus_add_one_eq_neg_deriv hlam hμ₀_pos.ne' ha, hderiv_eq,
      mul_add, mul_add, mul_add, ← half_div_cpow_add_one_eq_neg_deriv hμ₀_pos.ne' ha,
      ← laplaceMathieuIntegral_add_one_eq_neg_deriv hμ₀_pos.ne' hlam ha,
      ← branchContPlus_add_one hμ₀_pos.le a lam,
      ← besselSumPlusHol_add_one_eq_neg_deriv hμ₀_pos.ne' ha lam]

/-- Sectorial contour decomposition (`` extended via Section 4 lines 469–475) for
$S_\mu^+(a; \lambda)$ across $\Sigma_{\pi / 2}$ for all non-integer $\mu > 0$ and $\lambda > 0$.
-/
theorem mathieuExpSeriesPlus_eq_cont {μ lam : ℝ} (hμ0 : 0 < μ)
    (hμ_ni : ∀ k : ℕ, μ ≠ (k : ℝ) + 1) (hlam : 0 < lam) {a : ℂ}
    (ha : a ∈ Complex.openSector (Real.pi / 2)) :
    mathieuExpSeriesPlus μ a lam =
      1 / (2 * a ^ ((2 * μ : ℝ) : ℂ)) + laplaceMathieuIntegral μ a lam +
        branchContPlus μ a lam + besselSumPlusHol μ a lam :=
  mathieuExpSeriesPlus_eq_cont_aux hlam ⌊μ⌋₊ rfl hμ0 hμ_ni ha

/-! ### 3. Stokes-Subsector Poincaré Expansions for `branchCont*` -/

private lemma hasPoincareExpansion_zero_of_exp_bound {l : Filter ℂ} {μ : ℝ} {f : ℂ → ℂ}
    (h1 : ∀ᶠ a : ℂ in l, 1 ≤ ‖a‖)
    (hbd : ∃ (C c : ℝ), 0 < c ∧ ∀ᶠ a : ℂ in l, ‖f a‖ ≤ C * Real.exp (-c * ‖a‖)) (N : ℕ) :
    HasPoincareExpansion l
      (fun (k : ℕ) (a : ℂ) ↦ a ^ (-(2 * μ + 2 * (k : ℝ) : ℝ) : ℂ)) f (fun _ ↦ 0) N := by
  obtain ⟨C, c, hc, hev⟩ := hbd
  have hpow_lim := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * μ + 2 * (N : ℝ)) c hc
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hpow_lim.eventually (eventually_le_nhds zero_lt_one))
  let R₁ : ℝ := max 1 R
  have hM : ∃ M : ℝ, 0 ≤ M ∧
      ∀ r : ℝ, 1 ≤ r → r ^ (2 * μ + 2 * (N : ℝ)) * Real.exp (-c * r) ≤ M := by
    refine ⟨max 1 (R₁ ^ max 0 (2 * μ + 2 * (N : ℝ))), by positivity, fun r hr ↦ ?_⟩
    rcases le_or_gt R r with hRr | hrR
    · exact (hR r hRr).trans (le_max_left _ _)
    · have hp : r ^ (2 * μ + 2 * (N : ℝ)) ≤ R₁ ^ max 0 (2 * μ + 2 * (N : ℝ)) :=
        (Real.rpow_le_rpow_of_exponent_le hr (le_max_right _ _)).trans
          (Real.rpow_le_rpow (by linarith) (hrR.le.trans (le_max_right 1 R)) (le_max_left _ _))
      have he : Real.exp (-c * r) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      calc r ^ (2 * μ + 2 * (N : ℝ)) * Real.exp (-c * r)
          ≤ R₁ ^ max 0 (2 * μ + 2 * (N : ℝ)) * 1 := by gcongr
        _ ≤ max 1 (R₁ ^ max 0 (2 * μ + 2 * (N : ℝ))) := by
            rw [mul_one]; exact le_max_right _ _
  obtain ⟨M, _, hM_bd⟩ := hM
  rw [Asymptotics.hasPoincareExpansion_iff, Asymptotics.isBigO_iff]
  refine ⟨max C 0 * M, ?_⟩
  filter_upwards [h1, hev] with a ha1 ha_exp
  have hnorm_pos : 0 < ‖a‖ := by linarith
  have ha_pow_norm :
      ‖a ^ (-(2 * μ + 2 * (N : ℝ) : ℝ) : ℂ)‖ = ‖a‖ ^ (-(2 * μ + 2 * (N : ℝ))) := by
    rw [← Complex.ofReal_neg, Complex.norm_cpow_real]
  simp only [smul_zero, Finset.sum_const_zero, sub_zero]
  rw [ha_pow_norm]
  have hinv : Real.exp (-c * ‖a‖) ≤ M * ‖a‖ ^ (-(2 * μ + 2 * (N : ℝ))) := by
    rw [Real.rpow_neg hnorm_pos.le, ← div_eq_mul_inv]
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hnorm_pos _)]
    rw [mul_comm (Real.exp _)]
    exact hM_bd ‖a‖ ha1
  calc ‖f a‖ ≤ C * Real.exp (-c * ‖a‖) := ha_exp
    _ ≤ max C 0 * Real.exp (-c * ‖a‖) := by gcongr; exact le_max_left _ _
    _ ≤ max C 0 * (M * ‖a‖ ^ (-(2 * μ + 2 * (N : ℝ)))) := by gcongr
    _ = max C 0 * M * ‖a‖ ^ (-(2 * μ + 2 * (N : ℝ))) := by ring

private lemma hasAllOrdersPoincareExpansion_half_div_cpow (μ : ℝ) (S : Set ℂ) :
    HasAllOrdersPoincareExpansion (Filter.comap norm atTop ⊓ 𝓟 S)
      (fun (k : ℕ) (a : ℂ) ↦ a ^ (-(2 * μ + 2 * (k : ℝ) : ℝ) : ℂ))
      (fun a : ℂ ↦ 1 / (2 * a ^ ((2 * μ : ℝ) : ℂ)))
      (fun k : ℕ ↦ if k = 0 then (1 / 2 : ℂ) else 0) := by
  let l := Filter.comap norm atTop ⊓ 𝓟 S
  have hpos : ∀ {N : ℕ}, 1 ≤ N →
      HasPoincareExpansion l
        (fun (k : ℕ) (a : ℂ) ↦ a ^ (-(2 * μ + 2 * (k : ℝ) : ℝ) : ℂ))
        (fun a : ℂ ↦ 1 / (2 * a ^ ((2 * μ : ℝ) : ℂ)))
        (fun k : ℕ ↦ if k = 0 then (1 / 2 : ℂ) else 0) N := by
    intro N hN
    rw [Asymptotics.hasPoincareExpansion_iff, Asymptotics.isBigO_iff]
    refine ⟨0, ?_⟩
    filter_upwards [mem_inf_of_left (mem_comap.mpr ⟨Set.Ici 1, mem_atTop 1, fun _ h ↦ h⟩)] with
      a ha1
    have ha0 : a ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one ha1)
    have hsum : ∑ k ∈ Finset.range N, a ^ (-(2 * μ + 2 * (k : ℝ) : ℝ) : ℂ) •
        (if k = 0 then (1 / 2 : ℂ) else 0) = 1 / (2 * a ^ ((2 * μ : ℝ) : ℂ)) := by
      rw [Finset.sum_eq_single 0]
      · simp only [↓reduceIte, Nat.cast_zero, mul_zero, add_zero, smul_eq_mul, one_div]
        rw [Complex.cpow_neg, mul_inv]
        ring
      · intro k _ hk0; simp [hk0]
      · intro h0; exact absurd (Finset.mem_range.mpr hN) h0
    rw [hsum, sub_self, norm_zero, zero_mul]
  intro N
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact (hpos le_rfl).mono (isAsymptoticScale_cpow_neg_two_mul_add μ S) (Nat.zero_le 1)
  · exact hpos hN

/-- Stokes-subsector all-orders Poincaré asymptotic expansion (``) of the continued
branch-point contribution `branchContMinus μ a lam` for all non-integer $\mu > 0$, $\lambda > 0$,
and $0 < \delta < \arctan(\pi / \lambda)$:
$$H_{\mu,\mathrm{cont}}^-(a; \lambda) \sim \sum_{k=0}^\infty \frac{(\mu)_k B_k(\lambda)}{k!}\,
a^{-(2\mu + 2k)}.$$
-/
theorem hasAllOrdersPoincareExpansion_branchContMinus {μ lam δ : ℝ}
    (hμ0 : 0 < μ) (hμ_ni : ∀ k : ℕ, μ ≠ (k : ℝ) + 1)
    (hlam : 0 < lam) (hδ0 : 0 < δ) (hδ : δ < Real.arctan (Real.pi / lam)) :
    HasAllOrdersPoincareExpansion
      (Filter.comap norm atTop ⊓ 𝓟 (Complex.closedSector (Real.arctan (Real.pi / lam) - δ)))
      (fun (k : ℕ) (a : ℂ) ↦ a ^ (-(2 * μ + 2 * (k : ℝ) : ℝ) : ℂ))
      (fun a : ℂ ↦ branchContMinus μ a lam)
      (fun k : ℕ ↦ (branchMinusAsympCoeff μ lam k : ℂ)) := by
  let S := Complex.closedSector (Real.arctan (Real.pi / lam) - δ)
  let l := Filter.comap norm atTop ⊓ 𝓟 S
  let δ' : ℝ := Real.pi / 2 - Real.arctan (Real.pi / lam) + δ
  have hδ'_pos : 0 < δ' := by
    have := Real.arctan_lt_pi_div_two (Real.pi / lam); dsimp [δ']; linarith
  have hδ'_lt : δ' < Real.pi / 2 := by dsimp [δ']; linarith
  have hS_eq : S = Complex.closedSector (Real.pi / 2 - δ') := by
    dsimp [S, δ']; congr 1; ring
  have h1 : ∀ᶠ a : ℂ in l, 1 ≤ ‖a‖ :=
    mem_inf_of_left (mem_comap.mpr ⟨Set.Ici 1, mem_atTop 1, fun _ h ↦ h⟩)
  have hS_mem : ∀ᶠ a : ℂ in l, a ∈ S := mem_inf_of_right (mem_principal_self S)
  have hopen : ∀ᶠ a : ℂ in l, a ∈ Complex.openSector (Real.pi / 2) := by
    filter_upwards [h1, hS_mem] with a ha1 haS
    have ha0 : a ≠ 0 := norm_pos_iff.mp (by linarith)
    rcases Complex.mem_closedSector_iff.mp haS with rfl | harg
    · exact absurd rfl ha0
    · exact Complex.mem_openSector_iff.mpr
        ⟨ha0, harg.trans_lt (by linarith [Real.arctan_lt_pi_div_two (Real.pi / lam)])⟩
  have hexp_S := hasAllOrdersPoincareExpansion_mathieuExpSeriesMinus μ hlam hδ'_pos hδ'_lt
  rw [← hS_eq] at hexp_S
  have hexp_half := hasAllOrdersPoincareExpansion_half_div_cpow μ S
  obtain ⟨C, c, R₀, hC, hc, _, hbes⟩ := exists_norm_besselSumMinusHol_le_exp μ hlam hδ0 hδ
  have hbes_bd : ∃ (C c : ℝ), 0 < c ∧
      ∀ᶠ a : ℂ in l, ‖besselSumMinusHol μ a lam‖ ≤ C * Real.exp (-c * ‖a‖) := by
    refine ⟨C, c, hc, ?_⟩
    filter_upwards [mem_inf_of_left (mem_comap.mpr ⟨Set.Ici R₀, mem_atTop R₀, fun _ h ↦ h⟩),
      hS_mem] with a haR haS
    exact hbes a haS haR
  intro N
  have hsub := ((hexp_S N).sub (hexp_half N)).sub
    (hasPoincareExpansion_zero_of_exp_bound h1 hbes_bd N)
  refine (hsub.congr_left ?_).congr_coeff fun k _ ↦ ?_
  · filter_upwards [hopen] with a ha
    dsimp only [Pi.sub_apply]
    rw [mathieuExpSeriesMinus_eq_cont hμ0 hμ_ni hlam ha]
    ring
  · by_cases hk : k = 0
    · subst hk; simp [mathieuExpSeriesMinusAsympCoeff_zero_right]
    · simp [hk, mathieuExpSeriesMinusAsympCoeff_def]

/-- Ray Poincaré asymptotic expansion of $H_{\mu,\mathrm{cont}}^-(r w; \lambda)$ as $r \to +\infty$
along any nonzero ray $w$ strictly inside $|\arg w| < \arctan(\pi / \lambda)$ for all non-integer
$\mu > 0$. -/
theorem hasAllOrdersPoincareExpansion_branchContMinus_ray {μ lam : ℝ} {w : ℂ}
    (hμ0 : 0 < μ) (hμ_ni : ∀ k : ℕ, μ ≠ (k : ℝ) + 1)
    (hlam : 0 < lam) (hw0 : w ≠ 0) (hw : |w.arg| < Real.arctan (Real.pi / lam)) :
    HasAllOrdersPoincareExpansion atTop
      (fun (k : ℕ) (r : ℝ) ↦ ((r : ℂ) * w) ^ (-(2 * μ + 2 * (k : ℝ) : ℝ) : ℂ))
      (fun r : ℝ ↦ branchContMinus μ ((r : ℂ) * w) lam)
      (fun k : ℕ ↦ (branchMinusAsympCoeff μ lam k : ℂ)) := by
  let δ : ℝ := (Real.arctan (Real.pi / lam) - |w.arg|) / 2
  have hδ0 : 0 < δ := by dsimp [δ]; linarith
  have hδ : δ < Real.arctan (Real.pi / lam) := by
    have := abs_nonneg w.arg; dsimp [δ]; linarith
  have hw_sec : w ∈ Complex.closedSector (Real.arctan (Real.pi / lam) - δ) :=
    Complex.mem_closedSector_iff.mpr (Or.inr (by dsimp [δ]; linarith))
  have htend : Tendsto (fun r : ℝ ↦ (r : ℂ) * w) atTop
      (Filter.comap norm atTop ⊓
        𝓟 (Complex.closedSector (Real.arctan (Real.pi / lam) - δ))) := by
    refine tendsto_inf.mpr ⟨tendsto_comap_iff.mpr ?_, tendsto_principal.mpr ?_⟩
    · have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      refine (tendsto_id.atTop_mul_const hnorm_pos).congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      dsimp only [Function.comp_apply, id_eq]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr]
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      rcases eq_or_lt_of_le hr with rfl | hr_pos
      · simp
      · rw [Complex.mem_closedSector_iff] at hw_sec ⊢
        rcases hw_sec with rfl | harg
        · exact absurd rfl hw0
        · right; rwa [Complex.arg_real_mul _ hr_pos]
  intro N
  rw [Asymptotics.hasPoincareExpansion_iff]
  exact ((Asymptotics.hasPoincareExpansion_iff.mp
    (hasAllOrdersPoincareExpansion_branchContMinus hμ0 hμ_ni hlam hδ0 hδ N)).comp_tendsto htend)

/-- Stokes-subsector all-orders Poincaré asymptotic expansion (``) of the continued
branch-point contribution `branchContPlus μ a lam` for all non-integer $\mu > 0$, $\lambda > 0$,
and $0 < \delta < \arctan(2\pi / \lambda)$:
$$H_{\mu,\mathrm{cont}}^+(a; \lambda) \sim \sum_{k=0}^\infty
\frac{(-1)^k (\mu)_k \hat{B}_k(\lambda)}{k!}\,a^{-(2\mu + 2k)}.$$
-/
theorem hasAllOrdersPoincareExpansion_branchContPlus {μ lam δ : ℝ}
    (hμ0 : 0 < μ) (hμ_ni : ∀ k : ℕ, μ ≠ (k : ℝ) + 1)
    (hlam : 0 < lam) (hδ0 : 0 < δ) (hδ : δ < Real.arctan (2 * Real.pi / lam)) :
    HasAllOrdersPoincareExpansion
      (Filter.comap norm atTop ⊓ 𝓟 (Complex.closedSector (Real.arctan (2 * Real.pi / lam) - δ)))
      (fun (k : ℕ) (a : ℂ) ↦ a ^ (-(2 * μ + 2 * (k : ℝ) : ℝ) : ℂ))
      (fun a : ℂ ↦ branchContPlus μ a lam)
      (fun k : ℕ ↦ (branchPlusAsympCoeff μ lam k : ℂ)) := by
  let S := Complex.closedSector (Real.arctan (2 * Real.pi / lam) - δ)
  let l := Filter.comap norm atTop ⊓ 𝓟 S
  let δ' : ℝ := Real.pi / 2 - Real.arctan (2 * Real.pi / lam) + δ
  have hδ'_pos : 0 < δ' := by
    have := Real.arctan_lt_pi_div_two (2 * Real.pi / lam); dsimp [δ']; linarith
  have hδ'_lt : δ' < Real.pi / 2 := by dsimp [δ']; linarith
  have hS_eq : S = Complex.closedSector (Real.pi / 2 - δ') := by
    dsimp [S, δ']; congr 1; ring
  have h1 : ∀ᶠ a : ℂ in l, 1 ≤ ‖a‖ :=
    mem_inf_of_left (mem_comap.mpr ⟨Set.Ici 1, mem_atTop 1, fun _ h ↦ h⟩)
  have hS_mem : ∀ᶠ a : ℂ in l, a ∈ S := mem_inf_of_right (mem_principal_self S)
  have hopen : ∀ᶠ a : ℂ in l, a ∈ Complex.openSector (Real.pi / 2) := by
    filter_upwards [h1, hS_mem] with a ha1 haS
    have ha0 : a ≠ 0 := norm_pos_iff.mp (by linarith)
    rcases Complex.mem_closedSector_iff.mp haS with rfl | harg
    · exact absurd rfl ha0
    · exact Complex.mem_openSector_iff.mpr
        ⟨ha0, harg.trans_lt (by linarith [Real.arctan_lt_pi_div_two (2 * Real.pi / lam)])⟩
  have hexp_S :=
    hasAllOrdersPoincareExpansion_mathieuExpSeriesPlus_sub_laplace μ hlam hδ'_pos hδ'_lt
  rw [← hS_eq] at hexp_S
  have hexp_half := hasAllOrdersPoincareExpansion_half_div_cpow μ S
  obtain ⟨C, c, R₀, hC, hc, _, hbes⟩ := exists_norm_besselSumPlusHol_le_exp μ hlam hδ0 hδ
  have hbes_bd : ∃ (C c : ℝ), 0 < c ∧
      ∀ᶠ a : ℂ in l, ‖besselSumPlusHol μ a lam‖ ≤ C * Real.exp (-c * ‖a‖) := by
    refine ⟨C, c, hc, ?_⟩
    filter_upwards [mem_inf_of_left (mem_comap.mpr ⟨Set.Ici R₀, mem_atTop R₀, fun _ h ↦ h⟩),
      hS_mem] with a haR haS
    exact hbes a haS haR
  intro N
  have hsub := ((hexp_S N).sub (hexp_half N)).sub
    (hasPoincareExpansion_zero_of_exp_bound h1 hbes_bd N)
  refine (hsub.congr_left ?_).congr_coeff fun k _ ↦ ?_
  · filter_upwards [hopen] with a ha
    dsimp only [Pi.sub_apply]
    rw [mathieuExpSeriesPlus_eq_cont hμ0 hμ_ni hlam ha]
    ring
  · by_cases hk : k = 0
    · subst hk; simp [mathieuExpSeriesPlusAsympCoeff_zero_right]
    · simp [hk, mathieuExpSeriesPlusAsympCoeff_def]

/-- Ray Poincaré asymptotic expansion of $H_{\mu,\mathrm{cont}}^+(r w; \lambda)$ as $r \to +\infty$
along any nonzero ray $w$ strictly inside $|\arg w| < \arctan(2\pi / \lambda)$ for all non-integer
$\mu > 0$. -/
theorem hasAllOrdersPoincareExpansion_branchContPlus_ray {μ lam : ℝ} {w : ℂ}
    (hμ0 : 0 < μ) (hμ_ni : ∀ k : ℕ, μ ≠ (k : ℝ) + 1)
    (hlam : 0 < lam) (hw0 : w ≠ 0) (hw : |w.arg| < Real.arctan (2 * Real.pi / lam)) :
    HasAllOrdersPoincareExpansion atTop
      (fun (k : ℕ) (r : ℝ) ↦ ((r : ℂ) * w) ^ (-(2 * μ + 2 * (k : ℝ) : ℝ) : ℂ))
      (fun r : ℝ ↦ branchContPlus μ ((r : ℂ) * w) lam)
      (fun k : ℕ ↦ (branchPlusAsympCoeff μ lam k : ℂ)) := by
  let δ : ℝ := (Real.arctan (2 * Real.pi / lam) - |w.arg|) / 2
  have hδ0 : 0 < δ := by dsimp [δ]; linarith
  have hδ : δ < Real.arctan (2 * Real.pi / lam) := by
    have := abs_nonneg w.arg; dsimp [δ]; linarith
  have hw_sec : w ∈ Complex.closedSector (Real.arctan (2 * Real.pi / lam) - δ) :=
    Complex.mem_closedSector_iff.mpr (Or.inr (by dsimp [δ]; linarith))
  have htend : Tendsto (fun r : ℝ ↦ (r : ℂ) * w) atTop
      (Filter.comap norm atTop ⊓
        𝓟 (Complex.closedSector (Real.arctan (2 * Real.pi / lam) - δ))) := by
    refine tendsto_inf.mpr ⟨tendsto_comap_iff.mpr ?_, tendsto_principal.mpr ?_⟩
    · have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      refine (tendsto_id.atTop_mul_const hnorm_pos).congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      dsimp only [Function.comp_apply, id_eq]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr]
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      rcases eq_or_lt_of_le hr with rfl | hr_pos
      · simp
      · rw [Complex.mem_closedSector_iff] at hw_sec ⊢
        rcases hw_sec with rfl | harg
        · exact absurd rfl hw0
        · right; rwa [Complex.arg_real_mul _ hr_pos]
  intro N
  rw [Asymptotics.hasPoincareExpansion_iff]
  exact ((Asymptotics.hasPoincareExpansion_iff.mp
    (hasAllOrdersPoincareExpansion_branchContPlus hμ0 hμ_ni hlam hδ0 hδ N)).comp_tendsto htend)

end Papers.arxiv_2111_09623

end
