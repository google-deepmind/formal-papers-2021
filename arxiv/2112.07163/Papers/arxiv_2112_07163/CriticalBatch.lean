module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hideaki Iiduka, "Minimization of Stochastic
   First-order Oracle Complexity of Adaptive Methods for Nonconvex Optimization",
   arXiv:2112.07163 (v2), https://arxiv.org/abs/2112.07163. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2112_07163.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Papers.arxiv_2112_07163.MainBounds

/-!
# Critical Batch Sizes and SFO Complexity Minimization

Formalization of Section 1.3 and Section 3 (, , ) of `arXiv:2112.07163v2`, together with
exact derivatives, convexity, asymptotic bounds, global minimizers `b_*` and `b^*` of the
lower and upper SFO complexity bounds `K_(b) b` and `K̄(b) b`, and the fitting conditions
relating them.

## Main declarations

* `constA`, `constB`, `constC`, `constD`, `constE`, `constF`, `constG`: optimizer-dependent
  constants from Theorems 3.1 and 3.3.
* `kLower`, `kLowerAsymp`, `bStarLower`, `kUpper`, `kUpperAsymp`, `bStarUpper`: rational
  step-count bounds, asymptotic limits, and critical batch sizes.
* `theorem_one_upper`, `theorem_one_upper_of_init`, `theorem_one_step_iff`,
  `theorem_one_sufficient`, `theorem_one_asymp`, `theorem_one_antitoneOn`,
  `theorem_one_strictAntiOn`, `theorem_one_convexOn`, `theorem_one_strictConvexOn`,
  `theorem_one_deriv`, `theorem_one_second_deriv`: Theorem 3.1.
* `theorem_one_one_bStar_mem`, `theorem_one_one_convexOn`, `theorem_one_one_strictConvexOn`,
  `theorem_one_one_deriv`, `theorem_one_one_deriv_sign`, `theorem_one_one_second_deriv`,
  `theorem_one_one_min`: Theorem 3.2.
* `theorem_two_lower`, `theorem_two_step_iff`, `theorem_two_sufficient`, `theorem_two_asymp`,
  `theorem_two_antitoneOn`, `theorem_two_strictAntiOn`, `theorem_two_convexOn`,
  `theorem_two_strictConvexOn`, `theorem_two_deriv`, `theorem_two_second_deriv`:
  Theorem 3.3.
* `theorem_two_one_bStar_mem`, `theorem_two_one_convexOn`, `theorem_two_one_strictConvexOn`,
  `theorem_two_one_deriv`, `theorem_two_one_deriv_sign`, `theorem_two_one_second_deriv`,
  `theorem_two_one_min`: Theorem 3.4.
* `bStarLower_eq_bStarUpper_iff`, `sfoMin_lower_eq_upper_iff`, `fitting_alpha_expansion`:
  Section 1.3 and Section 3.3 fitting conditions.

## Source correspondence

* Section 1.3 & Section 3.3 (`iiduka2021.tex`, lines 130--175, 730--739):
  `bStarLower_eq_bStarUpper_iff`, `sfoMin_lower_eq_upper_iff`, `fitting_alpha_expansion`.
* Section 3.1 & Appendix A.2 (`iiduka2021.tex`, lines 405--436, 1391--1430): Theorem 3.1.
* Section 3.1 & Appendix A.3 (`iiduka2021.tex`, lines 440--455, 1431--1460): Theorem 3.2.
* Section 3.2 & Appendix A.4 (`iiduka2021.tex`, lines 510--541, 1461--1491): Theorem 3.3.
* Section 3.2 & Appendix A.5 (`iiduka2021.tex`, lines 545--561, 1492--1517): Theorem 3.4.

## Formalization Notes

Statements `theorem_one_step_iff` and `theorem_two_step_iff` formalize the sharp sufficiency
equivalences proved in Appendix A.2 (`lines 1408--1416`) and Appendix A.4 (`lines 1473--1480`),
and strict inequalities / minimizer positivity carry explicit `0 < σSq` (`0 < B`) and `0 < F`
hypotheses; see `README.md#formalization-notes` and `ErrataCounterexamples.lean`.
-/

public section

namespace Papers.arxiv_2112_07163

open MeasureTheory

section ConstantsAndRationalFunctions

/-- Constant `A(α, β, θ, d, H) := d · Dist(θ) · H / (2 α β̃)` from Theorem 3.1. -/
noncomputable def constA (α β distTheta d Hmax : ℝ) : ℝ :=
  d * distTheta * Hmax / (2 * α * betaTilde β)

/-- Unfolding lemma for `constA`. -/
theorem constA_def (α β distTheta d Hmax : ℝ) :
    constA α β distTheta d Hmax = d * distTheta * Hmax / (2 * α * betaTilde β) := by
  unfold constA; rfl

/-- Constant `B(α, β, γ, σ², h_0^*) := σ² α / (2 β̃ γ̃² h_0^*)` from Theorem 3.1. -/
noncomputable def constB (α β γ σSq h0Star : ℝ) : ℝ :=
  σSq * α / (2 * betaTilde β * (gammaTilde γ) ^ 2 * h0Star)

/-- Unfolding lemma for `constB`. -/
theorem constB_def (α β γ σSq h0Star : ℝ) :
    constB α β γ σSq h0Star = σSq * α / (2 * betaTilde β * (gammaTilde γ) ^ 2 * h0Star) := by
  unfold constB; rfl

/-- Constant `C(α, β, γ, P², h_0^*) := P² α / (2 β̃ γ̃² h_0^*)` from Theorem 3.1. -/
noncomputable def constC (α β γ P h0Star : ℝ) : ℝ :=
  P ^ 2 * α / (2 * betaTilde β * (gammaTilde γ) ^ 2 * h0Star)

/-- Unfolding lemma for `constC`. -/
theorem constC_def (α β γ P h0Star : ℝ) :
    constC α β γ P h0Star = P ^ 2 * α / (2 * betaTilde β * (gammaTilde γ) ^ 2 * h0Star) := by
  unfold constC; rfl

/-- Constant `D(β, θ, d, σ², P²) := √(d · Dist(θ) · (σ² + P²)) · β / β̃` from Theorem 3.1. -/
noncomputable def constD (β distTheta d σSq P : ℝ) : ℝ :=
  Real.sqrt (d * distTheta * (σSq + P ^ 2)) * β / betaTilde β

/-- Unfolding lemma for `constD`. -/
theorem constD_def (β distTheta d σSq P : ℝ) :
    constD β distTheta d σSq P =
      Real.sqrt (d * distTheta * (σSq + P ^ 2)) * β / betaTilde β := by
  unfold constD; rfl

/-- Constant `E(α, β, θ^*) := X(θ^*) / (2 α β̃)` from Theorem 3.3. -/
noncomputable def constE (α β X : ℝ) : ℝ :=
  X / (2 * α * betaTilde β)

/-- Unfolding lemma for `constE`. -/
theorem constE_def (α β X : ℝ) :
    constE α β X = X / (2 * α * betaTilde β) := by
  unfold constE; rfl

/-- Constant `F(α, β, γ, σ², c₁, c₂) := σ² (c₁ α γ̃ - 2 c₂ β) / (2 β̃)` from Theorem 3.3. -/
noncomputable def constF (α β γ σSq c1 c2 : ℝ) : ℝ :=
  σSq * (c1 * α * gammaTilde γ - 2 * c2 * β) / (2 * betaTilde β)

/-- Unfolding lemma for `constF`. -/
theorem constF_def (α β γ σSq c1 c2 : ℝ) :
    constF α β γ σSq c1 c2 = σSq * (c1 * α * gammaTilde γ - 2 * c2 * β) / (2 * betaTilde β) := by
  unfold constF; rfl

/-- Constant `G(β, c₂, P²) := c₂ β P² / β̃` from Theorem 3.3. -/
noncomputable def constG (β c2 P : ℝ) : ℝ :=
  c2 * β * P ^ 2 / betaTilde β

/-- Unfolding lemma for `constG`. -/
theorem constG_def (β c2 P : ℝ) :
    constG β c2 P = c2 * β * P ^ 2 / betaTilde β := by
  unfold constG; rfl

theorem constA_pos {α β distTheta d Hmax : ℝ} (hα : 0 < α) (hβ : β < 1)
    (hdist : 0 < distTheta) (hd : 0 < d) (hH : 0 < Hmax) :
    0 < constA α β distTheta d Hmax := by
  rw [constA_def]
  exact div_pos (mul_pos (mul_pos hd hdist) hH)
    (mul_pos (mul_pos zero_lt_two hα) (betaTilde_pos hβ))

theorem constB_nonneg {α β γ σSq h0Star : ℝ} (hα : 0 < α) (hβ : β < 1) (hγ : γ < 1)
    (hσ : 0 ≤ σSq) (hh0 : 0 < h0Star) :
    0 ≤ constB α β γ σSq h0Star := by
  rw [constB_def]
  have hden : 0 < 2 * betaTilde β * (gammaTilde γ) ^ 2 * h0Star :=
    mul_pos (mul_pos (mul_pos zero_lt_two (betaTilde_pos hβ)) (sq_pos_of_pos (gammaTilde_pos hγ)))
      hh0
  exact div_nonneg (mul_nonneg hσ (le_of_lt hα)) (le_of_lt hden)

theorem constB_pos {α β γ σSq h0Star : ℝ} (hα : 0 < α) (hβ : β < 1) (hγ : γ < 1)
    (hσ : 0 < σSq) (hh0 : 0 < h0Star) :
    0 < constB α β γ σSq h0Star := by
  rw [constB_def]
  have hden : 0 < 2 * betaTilde β * (gammaTilde γ) ^ 2 * h0Star :=
    mul_pos (mul_pos (mul_pos zero_lt_two (betaTilde_pos hβ)) (sq_pos_of_pos (gammaTilde_pos hγ)))
      hh0
  exact div_pos (mul_pos hσ hα) hden

theorem constC_pos {α β γ P h0Star : ℝ} (hα : 0 < α) (hβ : β < 1) (hγ : γ < 1)
    (hP : 0 < P) (hh0 : 0 < h0Star) :
    0 < constC α β γ P h0Star := by
  rw [constC_def]
  have hden : 0 < 2 * betaTilde β * (gammaTilde γ) ^ 2 * h0Star :=
    mul_pos (mul_pos (mul_pos zero_lt_two (betaTilde_pos hβ)) (sq_pos_of_pos (gammaTilde_pos hγ)))
      hh0
  exact div_pos (mul_pos (sq_pos_of_pos hP) hα) hden

theorem constD_nonneg {β distTheta d σSq P : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    0 ≤ constD β distTheta d σSq P := by
  rw [constD_def]
  exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hβ₀) (le_of_lt (betaTilde_pos hβ₁))

theorem constE_pos {α β X : ℝ} (hα : 0 < α) (hβ : β < 1) (hX : 0 < X) :
    0 < constE α β X := by
  rw [constE_def]
  exact div_pos hX (mul_pos (mul_pos zero_lt_two hα) (betaTilde_pos hβ))

theorem constG_nonneg {β c2 P : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hc2 : 0 ≤ c2) :
    0 ≤ constG β c2 P := by
  rw [constG_def]
  exact div_nonneg (mul_nonneg (mul_nonneg hc2 hβ₀) (sq_nonneg P)) (le_of_lt (betaTilde_pos hβ₁))

/-- Rational step-count lower bound `K_ε(b) := A b / ((ε² - (C + D)) b - B)`. -/
noncomputable def kLower (A B C D eps b : ℝ) : ℝ :=
  A * b / ((eps ^ 2 - (C + D)) * b - B)

/-- Unfolding lemma for `kLower`. -/
theorem kLower_def (A B C D eps b : ℝ) :
    kLower A B C D eps b = A * b / ((eps ^ 2 - (C + D)) * b - B) := by
  unfold kLower; rfl

/-- Asymptotic step-count limit `K_ε^⋆ := A / (ε² - (C + D))`. -/
noncomputable def kLowerAsymp (A C D eps : ℝ) : ℝ :=
  A / (eps ^ 2 - (C + D))

/-- Unfolding lemma for `kLowerAsymp`. -/
theorem kLowerAsymp_def (A C D eps : ℝ) :
    kLowerAsymp A C D eps = A / (eps ^ 2 - (C + D)) := by
  unfold kLowerAsymp; rfl

/-- Critical batch size `b_* := 2 B / (ε² - (C + D))` minimizing `K_ε(b) b`. -/
noncomputable def bStarLower (B C D eps : ℝ) : ℝ :=
  2 * B / (eps ^ 2 - (C + D))

/-- Unfolding lemma for `bStarLower`. -/
theorem bStarLower_def (B C D eps : ℝ) :
    bStarLower B C D eps = 2 * B / (eps ^ 2 - (C + D)) := by
  unfold bStarLower; rfl

/-- Rational step-count upper bound `K̄_{ε,δ}(b) := E b / ((δ ε² + G) b - F)`. -/
noncomputable def kUpper (E F G eps delta b : ℝ) : ℝ :=
  E * b / ((delta * eps ^ 2 + G) * b - F)

/-- Unfolding lemma for `kUpper`. -/
theorem kUpper_def (E F G eps delta b : ℝ) :
    kUpper E F G eps delta b = E * b / ((delta * eps ^ 2 + G) * b - F) := by
  unfold kUpper; rfl

/-- Asymptotic step-count limit `K̄_{ε,δ}^⋆ := E / (δ ε² + G)`. -/
noncomputable def kUpperAsymp (E G eps delta : ℝ) : ℝ :=
  E / (delta * eps ^ 2 + G)

/-- Unfolding lemma for `kUpperAsymp`. -/
theorem kUpperAsymp_def (E G eps delta : ℝ) :
    kUpperAsymp E G eps delta = E / (delta * eps ^ 2 + G) := by
  unfold kUpperAsymp; rfl

/-- Critical batch size `b^* := 2 F / (δ ε² + G)` minimizing `K̄_{ε,δ}(b) b`. -/
noncomputable def bStarUpper (F G eps delta : ℝ) : ℝ :=
  2 * F / (delta * eps ^ 2 + G)

/-- Unfolding lemma for `bStarUpper`. -/
theorem bStarUpper_def (F G eps delta : ℝ) :
    bStarUpper F G eps delta = 2 * F / (delta * eps ^ 2 + G) := by
  unfold bStarUpper; rfl

end ConstantsAndRationalFunctions

section RationalCalculusHelpers

private noncomputable def ratFun (c p q b : ℝ) : ℝ :=
  c * b / (p * b - q)

private noncomputable def ratSfo (c p q b : ℝ) : ℝ :=
  ratFun c p q b * b

private lemma ratDen_pos {p q b : ℝ} (hp : 0 < p) (hb : q / p < b) : 0 < p * b - q :=
  sub_pos.mpr ((div_lt_iff₀' hp).mp hb)

private lemma ratFun_asymp_le {c p q b : ℝ} (hc : 0 ≤ c) (hp : 0 < p) (hq : 0 ≤ q)
    (hb : q / p < b) :
    c / p ≤ ratFun c p q b := by
  rw [ratFun, div_le_div_iff₀ hp (ratDen_pos hp hb)]
  have h1 : 0 ≤ c * q := mul_nonneg hc hq
  nlinarith

private lemma ratFun_asymp_lt {c p q b : ℝ} (hc : 0 < c) (hp : 0 < p) (hq : 0 < q)
    (hb : q / p < b) :
    c / p < ratFun c p q b := by
  rw [ratFun, div_lt_div_iff₀ hp (ratDen_pos hp hb)]
  have h1 : 0 < c * q := mul_pos hc hq
  nlinarith

private lemma ratFun_sub_eq {c p q b₁ b₂ : ℝ} (hd₁ : p * b₁ - q ≠ 0) (hd₂ : p * b₂ - q ≠ 0) :
    ratFun c p q b₁ - ratFun c p q b₂ =
      c * q * (b₂ - b₁) / ((p * b₁ - q) * (p * b₂ - q)) := by
  unfold ratFun
  rw [div_sub_div _ _ hd₁ hd₂, div_eq_div_iff (mul_ne_zero hd₁ hd₂) (mul_ne_zero hd₁ hd₂)]
  ring

private lemma ratFun_antitoneOn {c p q : ℝ} (hc : 0 ≤ c) (hp : 0 < p) (hq : 0 ≤ q) :
    AntitoneOn (ratFun c p q) (Set.Ioi (q / p)) := by
  intro b₁ hb₁ b₂ hb₂ hle
  have hd₁ : 0 < p * b₁ - q := ratDen_pos hp hb₁
  have hd₂ : 0 < p * b₂ - q := ratDen_pos hp hb₂
  rw [← sub_nonneg, ratFun_sub_eq (ne_of_gt hd₁) (ne_of_gt hd₂)]
  exact div_nonneg (mul_nonneg (mul_nonneg hc hq) (sub_nonneg.mpr hle))
    (le_of_lt (mul_pos hd₁ hd₂))

private lemma ratFun_strictAntiOn {c p q : ℝ} (hc : 0 < c) (hp : 0 < p) (hq : 0 < q) :
    StrictAntiOn (ratFun c p q) (Set.Ioi (q / p)) := by
  intro b₁ hb₁ b₂ hb₂ hlt
  have hd₁ : 0 < p * b₁ - q := ratDen_pos hp hb₁
  have hd₂ : 0 < p * b₂ - q := ratDen_pos hp hb₂
  rw [← sub_pos, ratFun_sub_eq (ne_of_gt hd₁) (ne_of_gt hd₂)]
  exact div_pos (mul_pos (mul_pos hc hq) (sub_pos.mpr hlt)) (mul_pos hd₁ hd₂)

private lemma ratFun_convex_diff {c p q b₁ b₂ a₁ a₂ : ℝ} (hsum : a₁ + a₂ = 1)
    (hd₁ : p * b₁ - q ≠ 0) (hd₂ : p * b₂ - q ≠ 0) (hd : p * (a₁ * b₁ + a₂ * b₂) - q ≠ 0) :
    a₁ * ratFun c p q b₁ + a₂ * ratFun c p q b₂ - ratFun c p q (a₁ * b₁ + a₂ * b₂) =
      c * p * q * a₁ * a₂ * (b₁ - b₂) ^ 2 /
        ((p * b₁ - q) * (p * b₂ - q) * (p * (a₁ * b₁ + a₂ * b₂) - q)) := by
  unfold ratFun
  have ha1 : a₁ = 1 - a₂ := by linarith
  subst ha1
  rw [mul_div_assoc', mul_div_assoc', div_add_div _ _ hd₁ hd₂,
    div_sub_div _ _ (mul_ne_zero hd₁ hd₂) hd,
    div_eq_div_iff (mul_ne_zero (mul_ne_zero hd₁ hd₂) hd) (mul_ne_zero (mul_ne_zero hd₁ hd₂) hd)]
  ring

private lemma ratFun_convexOn {c p q : ℝ} (hc : 0 ≤ c) (hp : 0 < p) (hq : 0 ≤ q) :
    ConvexOn ℝ (Set.Ioi (q / p)) (ratFun c p q) := by
  refine ⟨convex_Ioi (q / p), fun b₁ hb₁ b₂ hb₂ a₁ a₂ ha₁ ha₂ hsum ↦ ?_⟩
  have hm : a₁ • b₁ + a₂ • b₂ ∈ Set.Ioi (q / p) :=
    (convex_Ioi (q / p)) hb₁ hb₂ ha₁ ha₂ hsum
  simp only [smul_eq_mul] at hm ⊢
  have hd₁ := ratDen_pos hp hb₁
  have hd₂ := ratDen_pos hp hb₂
  have hd := ratDen_pos hp hm
  rw [← sub_nonneg, ratFun_convex_diff hsum (ne_of_gt hd₁) (ne_of_gt hd₂) (ne_of_gt hd)]
  exact div_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hc (le_of_lt hp)) hq) ha₁) ha₂)
      (sq_nonneg _))
    (le_of_lt (mul_pos (mul_pos hd₁ hd₂) hd))

private lemma ratFun_strictConvexOn {c p q : ℝ} (hc : 0 < c) (hp : 0 < p) (hq : 0 < q) :
    StrictConvexOn ℝ (Set.Ioi (q / p)) (ratFun c p q) := by
  refine ⟨convex_Ioi (q / p), fun b₁ hb₁ b₂ hb₂ hne a₁ a₂ ha₁ ha₂ hsum ↦ ?_⟩
  have hm : a₁ • b₁ + a₂ • b₂ ∈ Set.Ioi (q / p) :=
    (convex_Ioi (q / p)) hb₁ hb₂ (le_of_lt ha₁) (le_of_lt ha₂) hsum
  simp only [smul_eq_mul] at hm ⊢
  have hd₁ := ratDen_pos hp hb₁
  have hd₂ := ratDen_pos hp hb₂
  have hd := ratDen_pos hp hm
  rw [← sub_pos, ratFun_convex_diff hsum (ne_of_gt hd₁) (ne_of_gt hd₂) (ne_of_gt hd)]
  exact div_pos
    (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos hc hp) hq) ha₁) ha₂)
      (sq_pos_iff.mpr (sub_ne_zero.mpr hne)))
    (mul_pos (mul_pos hd₁ hd₂) hd)

private lemma ratSfo_convex_diff {c p q b₁ b₂ a₁ a₂ : ℝ} (hsum : a₁ + a₂ = 1)
    (hd₁ : p * b₁ - q ≠ 0) (hd₂ : p * b₂ - q ≠ 0) (hd : p * (a₁ * b₁ + a₂ * b₂) - q ≠ 0) :
    a₁ * ratSfo c p q b₁ + a₂ * ratSfo c p q b₂ - ratSfo c p q (a₁ * b₁ + a₂ * b₂) =
      c * q ^ 2 * a₁ * a₂ * (b₁ - b₂) ^ 2 /
        ((p * b₁ - q) * (p * b₂ - q) * (p * (a₁ * b₁ + a₂ * b₂) - q)) := by
  have ha1 : a₁ = 1 - a₂ := by linarith
  subst ha1
  have hs1 : ratSfo c p q b₁ = c * b₁ ^ 2 / (p * b₁ - q) := by unfold ratSfo ratFun; ring
  have hs2 : ratSfo c p q b₂ = c * b₂ ^ 2 / (p * b₂ - q) := by unfold ratSfo ratFun; ring
  have hs3 : ratSfo c p q ((1 - a₂) * b₁ + a₂ * b₂) =
      c * ((1 - a₂) * b₁ + a₂ * b₂) ^ 2 / (p * ((1 - a₂) * b₁ + a₂ * b₂) - q) := by
    unfold ratSfo ratFun; ring
  rw [hs1, hs2, hs3, mul_div_assoc', mul_div_assoc', div_add_div _ _ hd₁ hd₂,
    div_sub_div _ _ (mul_ne_zero hd₁ hd₂) hd,
    div_eq_div_iff (mul_ne_zero (mul_ne_zero hd₁ hd₂) hd) (mul_ne_zero (mul_ne_zero hd₁ hd₂) hd)]
  ring

private lemma ratSfo_convexOn {c p q : ℝ} (hc : 0 ≤ c) (hp : 0 < p) :
    ConvexOn ℝ (Set.Ioi (q / p)) (ratSfo c p q) := by
  refine ⟨convex_Ioi (q / p), fun b₁ hb₁ b₂ hb₂ a₁ a₂ ha₁ ha₂ hsum ↦ ?_⟩
  have hm : a₁ • b₁ + a₂ • b₂ ∈ Set.Ioi (q / p) :=
    (convex_Ioi (q / p)) hb₁ hb₂ ha₁ ha₂ hsum
  simp only [smul_eq_mul] at hm ⊢
  have hd₁ := ratDen_pos hp hb₁
  have hd₂ := ratDen_pos hp hb₂
  have hd := ratDen_pos hp hm
  rw [← sub_nonneg, ratSfo_convex_diff hsum (ne_of_gt hd₁) (ne_of_gt hd₂) (ne_of_gt hd)]
  exact div_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hc (sq_nonneg q)) ha₁) ha₂) (sq_nonneg _))
    (le_of_lt (mul_pos (mul_pos hd₁ hd₂) hd))

private lemma ratSfo_strictConvexOn {c p q : ℝ} (hc : 0 < c) (hp : 0 < p) (hq : 0 < q) :
    StrictConvexOn ℝ (Set.Ioi (q / p)) (ratSfo c p q) := by
  refine ⟨convex_Ioi (q / p), fun b₁ hb₁ b₂ hb₂ hne a₁ a₂ ha₁ ha₂ hsum ↦ ?_⟩
  have hm : a₁ • b₁ + a₂ • b₂ ∈ Set.Ioi (q / p) :=
    (convex_Ioi (q / p)) hb₁ hb₂ (le_of_lt ha₁) (le_of_lt ha₂) hsum
  simp only [smul_eq_mul] at hm ⊢
  have hd₁ := ratDen_pos hp hb₁
  have hd₂ := ratDen_pos hp hb₂
  have hd := ratDen_pos hp hm
  rw [← sub_pos, ratSfo_convex_diff hsum (ne_of_gt hd₁) (ne_of_gt hd₂) (ne_of_gt hd)]
  exact div_pos
    (mul_pos (mul_pos (mul_pos (mul_pos hc (sq_pos_of_pos hq)) ha₁) ha₂)
      (sq_pos_iff.mpr (sub_ne_zero.mpr hne)))
    (mul_pos (mul_pos hd₁ hd₂) hd)

private lemma ratFun_hasDerivAt {c p q b : ℝ} (hd : p * b - q ≠ 0) :
    HasDerivAt (ratFun c p q) (-(c * q) / (p * b - q) ^ 2) b := by
  have hnum : HasDerivAt (fun x ↦ c * x) c b := by
    simpa using (hasDerivAt_id b).const_mul c
  have hden : HasDerivAt (fun x ↦ p * x - q) p b := by
    simpa using ((hasDerivAt_id b).const_mul p).sub_const q
  have hdiv := hnum.div hden hd
  have hid : (c * (p * b - q) - c * b * p) / (p * b - q) ^ 2 = -(c * q) / (p * b - q) ^ 2 := by
    ring
  rw [hid] at hdiv
  exact hdiv

private lemma ratFun_hasSecondDerivAt {c p q b : ℝ} (hd : p * b - q ≠ 0) :
    HasDerivAt (fun x ↦ -(c * q) / (p * x - q) ^ 2) (2 * c * p * q / (p * b - q) ^ 3) b := by
  have hden : HasDerivAt (fun x ↦ p * x - q) p b := by
    simpa using ((hasDerivAt_id b).const_mul p).sub_const q
  have hsq : HasDerivAt (fun x ↦ (p * x - q) ^ 2) (2 * (p * b - q) ^ 1 * p) b :=
    hden.pow 2
  have hinv := hsq.inv (pow_ne_zero 2 hd)
  have hcm := hinv.const_mul (-(c * q))
  change HasDerivAt (fun x ↦ -(c * q) * ((p * x - q) ^ 2)⁻¹) _ b at hcm
  simp only [← div_eq_mul_inv] at hcm
  have hid : -(c * q) * (-(2 * (p * b - q) ^ 1 * p) / ((p * b - q) ^ 2) ^ 2) =
      2 * c * p * q / (p * b - q) ^ 3 := by
    rw [mul_div_assoc', div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero 2 hd)) (pow_ne_zero 3 hd)]
    ring
  rw [hid] at hcm
  exact hcm

private lemma ratSfo_eq_div (c p q b : ℝ) :
    ratSfo c p q b = c * b ^ 2 / (p * b - q) := by
  unfold ratSfo ratFun
  ring

private lemma ratSfo_hasDerivAt {c p q b : ℝ} (hd : p * b - q ≠ 0) :
    HasDerivAt (ratSfo c p q) (c * b * (p * b - 2 * q) / (p * b - q) ^ 2) b := by
  have hrew : ratSfo c p q = fun x ↦ c * x ^ 2 / (p * x - q) := by
    funext x; exact ratSfo_eq_div c p q x
  have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * b ^ 1) b := hasDerivAt_pow 2 b
  have hnum : HasDerivAt (fun x ↦ c * x ^ 2) (c * (2 * b ^ 1)) b := hsq.const_mul c
  have hden : HasDerivAt (fun x ↦ p * x - q) p b := by
    simpa using ((hasDerivAt_id b).const_mul p).sub_const q
  have hdiv := hnum.div hden hd
  change HasDerivAt (fun x ↦ c * x ^ 2 / (p * x - q)) _ b at hdiv
  have hid : (c * (2 * b ^ 1) * (p * b - q) - c * b ^ 2 * p) / (p * b - q) ^ 2 =
      c * b * (p * b - 2 * q) / (p * b - q) ^ 2 := by
    ring
  rw [← hrew, hid] at hdiv
  exact hdiv

private lemma ratSfo_hasSecondDerivAt {c p q b : ℝ} (hd : p * b - q ≠ 0) :
    HasDerivAt (fun x ↦ c * x * (p * x - 2 * q) / (p * x - q) ^ 2)
      (2 * c * q ^ 2 / (p * b - q) ^ 3) b := by
  have hnum_poly : (fun x ↦ c * x * (p * x - 2 * q)) = fun x ↦ c * p * x ^ 2 - 2 * c * q * x := by
    funext x; ring
  have hnum1 : HasDerivAt (fun x ↦ c * p * x ^ 2) (c * p * (2 * b ^ 1)) b :=
    (hasDerivAt_pow 2 b).const_mul (c * p)
  have hnum2 : HasDerivAt (fun x ↦ 2 * c * q * x) (2 * c * q) b := by
    simpa using (hasDerivAt_id b).const_mul (2 * c * q)
  have hnum : HasDerivAt (fun x ↦ c * x * (p * x - 2 * q)) (c * p * (2 * b ^ 1) - 2 * c * q) b := by
    rw [hnum_poly]; simpa [Pi.sub_def] using hnum1.sub hnum2
  have hden : HasDerivAt (fun x ↦ p * x - q) p b := by
    simpa using ((hasDerivAt_id b).const_mul p).sub_const q
  have hden2 : HasDerivAt (fun x ↦ (p * x - q) ^ 2) (2 * (p * b - q) ^ 1 * p) b := hden.pow 2
  have hdiv := hnum.div hden2 (pow_ne_zero 2 hd)
  change HasDerivAt (fun x ↦ c * x * (p * x - 2 * q) / (p * x - q) ^ 2) _ b at hdiv
  have hid :
      ((c * p * (2 * b ^ 1) - 2 * c * q) * (p * b - q) ^ 2 -
          c * b * (p * b - 2 * q) * (2 * (p * b - q) ^ 1 * p)) / ((p * b - q) ^ 2) ^ 2 =
        2 * c * q ^ 2 / (p * b - q) ^ 3 := by
    rw [div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero 2 hd)) (pow_ne_zero 3 hd)]
    ring
  rw [hid] at hdiv
  exact hdiv

private lemma ratSfo_min_val {c p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) :
    ratSfo c p q (2 * q / p) = 4 * c * q / p ^ 2 := by
  rw [ratSfo_eq_div, div_pow, mul_div_assoc']
  have hden : p * (2 * q / p) - q = q := by rw [mul_div_cancel₀ _ hp]; ring
  rw [hden, div_div, div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hp) hq) (pow_ne_zero 2 hp)]
  ring

private lemma ratSfo_sub_min {c p q b : ℝ} (hp : p ≠ 0) (hd : p * b - q ≠ 0) :
    ratSfo c p q b - 4 * c * q / p ^ 2 = c * (p * b - 2 * q) ^ 2 / (p ^ 2 * (p * b - q)) := by
  rw [ratSfo_eq_div, div_sub_div _ _ hd (pow_ne_zero 2 hp),
    div_eq_div_iff (mul_ne_zero hd (pow_ne_zero 2 hp)) (mul_ne_zero (pow_ne_zero 2 hp) hd)]
  ring

end RationalCalculusHelpers

section TheoremOne

variable {d b : ℕ} [NeZero d] {Ω Ξ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] (opt : DeepLearningOptimizer d b Ω Ξ)
  {ℱ : ℕ → MeasurableSpace Ω} {σSq P : ℝ} {H : Fin d → ℝ}
  {dist : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Theorem 3.1, part 1: expected-gap bound `V(K, θ) ≤ A/K + B/b + C + D`
given a uniform positive lower bound `h_0^* ≤ h_{0,i}`. -/
theorem theorem_one_upper (hS1 : opt.SatisfiesS1) (hS2 : opt.SatisfiesS2 μ ℱ σSq)
    (hA1 : opt.SatisfiesA1) (hA2 : opt.SatisfiesA2 μ H) (hL1 : opt.SatisfiesL1 μ P)
    (hL2 : opt.SatisfiesL2 dist) {h0Star : ℝ} (hh0_pos : 0 < h0Star)
    (hh0 : ∀ ω i, h0Star ≤ opt.hDiag 0 ω i) {K : ℕ} (hK : 1 ≤ K)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ opt.S) :
    opt.expectedGap μ K θ ≤
      constA opt.α opt.β (dist θ) d (hMax H) / (K : ℝ) +
        constB opt.α opt.β opt.γ σSq h0Star / (b : ℝ) +
        constC opt.α opt.β opt.γ P h0Star +
        constD opt.β (dist θ) d σSq P := by
  have hmain := opt.theorem_main hS1 hS2 hA1 hA2 hL1 hL2 hh0_pos hh0 hK hθ
  have hdist_pos : 0 < dist θ := ((opt.satisfiesL2_iff dist).mp hL2 θ hθ).1
  have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hb_ge1 : (1 : ℝ) ≤ (b : ℝ) := by
    exact_mod_cast opt.hb
  have hsb : σSq / (b : ℝ) + P ^ 2 ≤ σSq + P ^ 2 := by
    have h1 : σSq / (b : ℝ) ≤ σSq := div_le_self hS2.hσ hb_ge1
    linarith
  have hsqrt :
      Real.sqrt ((d : ℝ) * dist θ) * Real.sqrt (σSq / (b : ℝ) + P ^ 2) ≤
        Real.sqrt ((d : ℝ) * dist θ * (σSq + P ^ 2)) := by
    rw [← Real.sqrt_mul (mul_nonneg hd_nonneg (le_of_lt hdist_pos))]
    exact Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left hsb (mul_nonneg hd_nonneg (le_of_lt hdist_pos)))
  have hβ_coef : 0 ≤ opt.β / betaTilde opt.β :=
    div_nonneg opt.hβ₀ (le_of_lt (betaTilde_pos opt.hβ₁))
  have hD_le :
      (opt.β * Real.sqrt ((d : ℝ) * dist θ) / betaTilde opt.β) *
          Real.sqrt (σSq / (b : ℝ) + P ^ 2) ≤
        constD opt.β (dist θ) d σSq P := by
    rw [constD_def]
    have hlhs :
        (opt.β * Real.sqrt ((d : ℝ) * dist θ) / betaTilde opt.β) *
            Real.sqrt (σSq / (b : ℝ) + P ^ 2) =
          (opt.β / betaTilde opt.β) *
            (Real.sqrt ((d : ℝ) * dist θ) * Real.sqrt (σSq / (b : ℝ) + P ^ 2)) := by ring
    have hrhs :
        Real.sqrt ((d : ℝ) * dist θ * (σSq + P ^ 2)) * opt.β / betaTilde opt.β =
          (opt.β / betaTilde opt.β) * Real.sqrt ((d : ℝ) * dist θ * (σSq + P ^ 2)) := by ring
    rw [hlhs, hrhs]
    exact mul_le_mul_of_nonneg_left hsqrt hβ_coef
  have hA_eq :
      (d : ℝ) * dist θ * hMax H / (2 * opt.α * betaTilde opt.β * (K : ℝ)) =
        constA opt.α opt.β (dist θ) d (hMax H) / (K : ℝ) := by
    rw [constA_def]; ring
  have hBC_eq :
      (opt.α / (2 * betaTilde opt.β * (gammaTilde opt.γ) ^ 2 * h0Star)) *
          (σSq / (b : ℝ) + P ^ 2) =
        constB opt.α opt.β opt.γ σSq h0Star / (b : ℝ) +
          constC opt.α opt.β opt.γ P h0Star := by
    rw [constB_def, constC_def]; ring
  linarith

/-- Theorem 3.1, part 1 specialized to deterministic initial diagonal
`hDiag 0 ω = h0` with `h_0^* = h0Min h0`. -/
theorem theorem_one_upper_of_init (hS1 : opt.SatisfiesS1) (hS2 : opt.SatisfiesS2 μ ℱ σSq)
    (hA1 : opt.SatisfiesA1) (hA2 : opt.SatisfiesA2 μ H) (hL1 : opt.SatisfiesL1 μ P)
    (hL2 : opt.SatisfiesL2 dist) (h0 : Fin d → ℝ) (hh0_pos : ∀ i, 0 < h0 i)
    (hh0_eq : ∀ ω, opt.hDiag 0 ω = h0) {K : ℕ} (hK : 1 ≤ K)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ opt.S) :
    opt.expectedGap μ K θ ≤
      constA opt.α opt.β (dist θ) d (hMax H) / (K : ℝ) +
        constB opt.α opt.β opt.γ σSq (h0Min h0) / (b : ℝ) +
        constC opt.α opt.β opt.γ P (h0Min h0) +
        constD opt.β (dist θ) d σSq P :=
  theorem_one_upper opt hS1 hS2 hA1 hA2 hL1 hL2 (h0Min_pos hh0_pos)
    (fun ω i ↦ by rw [hh0_eq ω]; exact h0Min_le h0 i) hK hθ

end TheoremOne

section TheoremOneAnalytic

/-- Theorem 3.1, part 2 (sharp sufficiency equivalence proved in Appendix A.2,
`iiduka2021.tex` lines 1408--1416): for `b > B / (ε² - (C + D))` and `K ≥ 1`, the upper bound
`A/K + B/b + C + D ≤ ε²` holds if and only if `K_ε(b) ≤ K`. -/
theorem theorem_one_step_iff {A B C D eps bReal : ℝ} {K : ℕ}
    (hK : 1 ≤ K) (heps : C + D < eps ^ 2)
    (hb : B / (eps ^ 2 - (C + D)) < bReal) (hb_pos : 0 < bReal) :
    A / (K : ℝ) + B / bReal + C + D ≤ eps ^ 2 ↔ kLower A B C D eps bReal ≤ (K : ℝ) := by
  have hp : 0 < eps ^ 2 - (C + D) := sub_pos.mpr heps
  have hd : 0 < (eps ^ 2 - (C + D)) * bReal - B := ratDen_pos hp hb
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  rw [kLower_def, div_le_iff₀ hd]
  have h1 :
      A / (K : ℝ) + B / bReal + C + D ≤ eps ^ 2 ↔
        A * bReal ≤ (K : ℝ) * ((eps ^ 2 - (C + D)) * bReal - B) := by
    have heq1 :
        A / (K : ℝ) + B / bReal + C + D - eps ^ 2 =
          (A * bReal - (K : ℝ) * ((eps ^ 2 - (C + D)) * bReal - B)) / ((K : ℝ) * bReal) := by
      field_simp [ne_of_gt hK_pos, ne_of_gt hb_pos]
      ring
    have hden_pos : 0 < (K : ℝ) * bReal := mul_pos hK_pos hb_pos
    constructor
    · intro h
      have hnonpos :
          (A * bReal - (K : ℝ) * ((eps ^ 2 - (C + D)) * bReal - B)) /
            ((K : ℝ) * bReal) ≤ 0 := by linarith
      rw [div_le_iff₀ hden_pos, zero_mul] at hnonpos
      linarith
    · intro h
      have hnum : A * bReal - (K : ℝ) * ((eps ^ 2 - (C + D)) * bReal - B) ≤ 0 := by linarith
      have hnonpos :
          (A * bReal - (K : ℝ) * ((eps ^ 2 - (C + D)) * bReal - B)) /
            ((K : ℝ) * bReal) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hnum (le_of_lt hden_pos)
      linarith
  exact h1

/-- Theorem 3.1, sufficiency: whenever `K_ε(b) ≤ K` and
`b > B / (ε² - (C + D))`, Algorithm 1 achieves `V(K, θ) ≤ ε²`. -/
theorem theorem_one_sufficient {d b : ℕ} [NeZero d] {Ω Ξ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (opt : DeepLearningOptimizer d b Ω Ξ)
    {ℱ : ℕ → MeasurableSpace Ω} {σSq P : ℝ} {H : Fin d → ℝ}
    {dist : EuclideanSpace ℝ (Fin d) → ℝ}
    (hS1 : opt.SatisfiesS1) (hS2 : opt.SatisfiesS2 μ ℱ σSq) (hA1 : opt.SatisfiesA1)
    (hA2 : opt.SatisfiesA2 μ H) (hL1 : opt.SatisfiesL1 μ P) (hL2 : opt.SatisfiesL2 dist)
    {h0Star : ℝ} (hh0_pos : 0 < h0Star) (hh0 : ∀ ω i, h0Star ≤ opt.hDiag 0 ω i)
    {K : ℕ} (hK : 1 ≤ K) {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ opt.S) {eps : ℝ}
    (heps :
      constC opt.α opt.β opt.γ P h0Star + constD opt.β (dist θ) d σSq P < eps ^ 2)
    (hb :
      constB opt.α opt.β opt.γ σSq h0Star /
          (eps ^ 2 - (constC opt.α opt.β opt.γ P h0Star + constD opt.β (dist θ) d σSq P)) <
        (b : ℝ))
    (hstep :
      kLower (constA opt.α opt.β (dist θ) d (hMax H)) (constB opt.α opt.β opt.γ σSq h0Star)
          (constC opt.α opt.β opt.γ P h0Star) (constD opt.β (dist θ) d σSq P) eps (b : ℝ) ≤
        (K : ℝ)) :
    opt.expectedGap μ K θ ≤ eps ^ 2 := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr opt.hb
  have hup := theorem_one_upper opt hS1 hS2 hA1 hA2 hL1 hL2 hh0_pos hh0 hK hθ
  have hiff := (theorem_one_step_iff hK heps hb hb_pos).mpr hstep
  exact le_trans hup hiff

/-- Theorem 3.1, asymptotic lower bound `K_ε^⋆ < K_ε(b)` for `B > 0`. -/
theorem theorem_one_asymp {A B C D eps x : ℝ} (hA : 0 < A) (hB : 0 < B)
    (heps : C + D < eps ^ 2) (hx : B / (eps ^ 2 - (C + D)) < x) :
    kLowerAsymp A C D eps < kLower A B C D eps x := by
  rw [kLowerAsymp_def, kLower_def]
  exact ratFun_asymp_lt hA (sub_pos.mpr heps) hB hx

/-- Theorem 3.1, non-strict asymptotic bound `K_ε^⋆ ≤ K_ε(b)` for `B ≥ 0`. -/
theorem theorem_one_asymp_le {A B C D eps x : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (heps : C + D < eps ^ 2) (hx : B / (eps ^ 2 - (C + D)) < x) :
    kLowerAsymp A C D eps ≤ kLower A B C D eps x := by
  rw [kLowerAsymp_def, kLower_def]
  exact ratFun_asymp_le hA (sub_pos.mpr heps) hB hx

/-- Theorem 3.1: `K_ε` is antitone on `(B / (ε² - (C + D)), ∞)` for
`A ≥ 0, B ≥ 0`. -/
theorem theorem_one_antitoneOn {A B C D eps : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (heps : C + D < eps ^ 2) :
    AntitoneOn (kLower A B C D eps) (Set.Ioi (B / (eps ^ 2 - (C + D)))) := by
  have heq : kLower A B C D eps = ratFun A (eps ^ 2 - (C + D)) B := by
    funext x; exact kLower_def A B C D eps x
  rw [heq]
  exact ratFun_antitoneOn hA (sub_pos.mpr heps) hB

/-- Theorem 3.1: `K_ε` is strictly decreasing on `(B / (ε² - (C + D)), ∞)` for
`A > 0, B > 0`. -/
theorem theorem_one_strictAntiOn {A B C D eps : ℝ} (hA : 0 < A) (hB : 0 < B)
    (heps : C + D < eps ^ 2) :
    StrictAntiOn (kLower A B C D eps) (Set.Ioi (B / (eps ^ 2 - (C + D)))) := by
  have heq : kLower A B C D eps = ratFun A (eps ^ 2 - (C + D)) B := by
    funext x; exact kLower_def A B C D eps x
  rw [heq]
  exact ratFun_strictAntiOn hA (sub_pos.mpr heps) hB

/-- Theorem 3.1: `K_ε` is convex on `(B / (ε² - (C + D)), ∞)` for
`A ≥ 0, B ≥ 0`. -/
theorem theorem_one_convexOn {A B C D eps : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (heps : C + D < eps ^ 2) :
    ConvexOn ℝ (Set.Ioi (B / (eps ^ 2 - (C + D)))) (kLower A B C D eps) := by
  have heq : kLower A B C D eps = ratFun A (eps ^ 2 - (C + D)) B := by
    funext x; exact kLower_def A B C D eps x
  rw [heq]
  exact ratFun_convexOn hA (sub_pos.mpr heps) hB

/-- Theorem 3.1: `K_ε` is strictly convex on `(B / (ε² - (C + D)), ∞)` for
`A > 0, B > 0`. -/
theorem theorem_one_strictConvexOn {A B C D eps : ℝ} (hA : 0 < A) (hB : 0 < B)
    (heps : C + D < eps ^ 2) :
    StrictConvexOn ℝ (Set.Ioi (B / (eps ^ 2 - (C + D)))) (kLower A B C D eps) := by
  have heq : kLower A B C D eps = ratFun A (eps ^ 2 - (C + D)) B := by
    funext x; exact kLower_def A B C D eps x
  rw [heq]
  exact ratFun_strictConvexOn hA (sub_pos.mpr heps) hB

/-- Appendix A.2 (`iiduka2021.tex` line 1421): first derivative `dK_ε / db`. -/
theorem theorem_one_deriv {A B C D eps x : ℝ} (heps : C + D < eps ^ 2)
    (hx : B / (eps ^ 2 - (C + D)) < x) :
    HasDerivAt (kLower A B C D eps)
      (-(A * B) / ((eps ^ 2 - (C + D)) * x - B) ^ 2) x := by
  have heq : kLower A B C D eps = ratFun A (eps ^ 2 - (C + D)) B := by
    funext y; exact kLower_def A B C D eps y
  rw [heq]
  exact ratFun_hasDerivAt (ne_of_gt (ratDen_pos (sub_pos.mpr heps) hx))

/-- Appendix A.2 (`iiduka2021.tex` line 1424): second derivative `d²K_ε / db²`. -/
theorem theorem_one_second_deriv {A B C D eps x : ℝ} (heps : C + D < eps ^ 2)
    (hx : B / (eps ^ 2 - (C + D)) < x) :
    HasDerivAt (fun y ↦ -(A * B) / ((eps ^ 2 - (C + D)) * y - B) ^ 2)
      (2 * A * (eps ^ 2 - (C + D)) * B / ((eps ^ 2 - (C + D)) * x - B) ^ 3) x :=
  ratFun_hasSecondDerivAt (ne_of_gt (ratDen_pos (sub_pos.mpr heps) hx))

/-- Theorem 3.2: `b_*` lies in the admissible domain `(B / (ε² - (C + D)), ∞)`
when `B > 0` and `C + D < ε²`. -/
theorem theorem_one_one_bStar_mem {B C D eps : ℝ} (hB : 0 < B) (heps : C + D < eps ^ 2) :
    bStarLower B C D eps ∈ Set.Ioi (B / (eps ^ 2 - (C + D))) := by
  rw [Set.mem_Ioi, bStarLower_def]
  have hp : 0 < eps ^ 2 - (C + D) := sub_pos.mpr heps
  exact div_lt_div_of_pos_right (by linarith) hp

/-- Theorem 3.2: `b ↦ K_ε(b) b` is convex on `(B / (ε² - (C + D)), ∞)`. -/
theorem theorem_one_one_convexOn {A B C D eps : ℝ} (hA : 0 ≤ A) (heps : C + D < eps ^ 2) :
    ConvexOn ℝ (Set.Ioi (B / (eps ^ 2 - (C + D)))) (fun x ↦ kLower A B C D eps x * x) := by
  have heq : (fun x ↦ kLower A B C D eps x * x) = ratSfo A (eps ^ 2 - (C + D)) B := by
    funext x; simp only [ratSfo, ratFun, kLower_def]
  rw [heq]
  exact ratSfo_convexOn hA (sub_pos.mpr heps)

/-- Theorem 3.2: `b ↦ K_ε(b) b` is strictly convex on `(B / (ε² - (C + D)), ∞)`
when `A > 0, B > 0`. -/
theorem theorem_one_one_strictConvexOn {A B C D eps : ℝ} (hA : 0 < A) (hB : 0 < B)
    (heps : C + D < eps ^ 2) :
    StrictConvexOn ℝ (Set.Ioi (B / (eps ^ 2 - (C + D))))
      (fun x ↦ kLower A B C D eps x * x) := by
  have heq : (fun x ↦ kLower A B C D eps x * x) = ratSfo A (eps ^ 2 - (C + D)) B := by
    funext x; simp only [ratSfo, ratFun, kLower_def]
  rw [heq]
  exact ratSfo_strictConvexOn hA (sub_pos.mpr heps) hB

/-- Appendix A.3 (`iiduka2021.tex` line 1441): first derivative `d(K_ε(b) b) / db`. -/
theorem theorem_one_one_deriv {A B C D eps x : ℝ} (heps : C + D < eps ^ 2)
    (hx : B / (eps ^ 2 - (C + D)) < x) :
    HasDerivAt (fun y ↦ kLower A B C D eps y * y)
      (A * x * ((eps ^ 2 - (C + D)) * x - 2 * B) / ((eps ^ 2 - (C + D)) * x - B) ^ 2) x := by
  have heq : (fun y ↦ kLower A B C D eps y * y) = ratSfo A (eps ^ 2 - (C + D)) B := by
    funext y; simp only [ratSfo, ratFun, kLower_def]
  rw [heq]
  exact ratSfo_hasDerivAt (ne_of_gt (ratDen_pos (sub_pos.mpr heps) hx))

/-- Appendix A.3 (`iiduka2021.tex` line 1451): sign characterization of `d(K_ε(b) b) / db` around
the critical batch size `b_*`. -/
theorem theorem_one_one_deriv_sign {A B C D eps x : ℝ} (hA : 0 < A) (hB : 0 < B)
    (heps : C + D < eps ^ 2) (hx : B / (eps ^ 2 - (C + D)) < x) :
    (x < bStarLower B C D eps →
        deriv (fun y ↦ kLower A B C D eps y * y) x < 0) ∧
      (x = bStarLower B C D eps →
        deriv (fun y ↦ kLower A B C D eps y * y) x = 0) ∧
      (bStarLower B C D eps < x →
        0 < deriv (fun y ↦ kLower A B C D eps y * y) x) := by
  have hd := (theorem_one_one_deriv (A := A) heps hx).deriv
  have hp : 0 < eps ^ 2 - (C + D) := sub_pos.mpr heps
  have hx_pos : 0 < x := lt_of_le_of_lt (div_nonneg (le_of_lt hB) (le_of_lt hp)) hx
  have hden2 : 0 < ((eps ^ 2 - (C + D)) * x - B) ^ 2 := sq_pos_of_pos (ratDen_pos hp hx)
  rw [hd, bStarLower_def]
  refine ⟨fun hlt ↦ ?_, fun heq ↦ ?_, fun hgt ↦ ?_⟩
  · have hmul : (eps ^ 2 - (C + D)) * x < 2 * B := (lt_div_iff₀' hp).mp hlt
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hA hx_pos) (sub_neg.mpr hmul))
      hden2
  · have hmul : (eps ^ 2 - (C + D)) * x = 2 * B := by
      rw [heq]; field_simp [ne_of_gt hp]
    rw [hmul, sub_self, mul_zero, zero_div]
  · have hmul : 2 * B < (eps ^ 2 - (C + D)) * x := (div_lt_iff₀' hp).mp hgt
    exact div_pos (mul_pos (mul_pos hA hx_pos) (sub_pos.mpr hmul)) hden2

/-- Appendix A.3 (`iiduka2021.tex` line 1445): second derivative `d²(K_ε(b) b) / db²`. -/
theorem theorem_one_one_second_deriv {A B C D eps x : ℝ} (heps : C + D < eps ^ 2)
    (hx : B / (eps ^ 2 - (C + D)) < x) :
    HasDerivAt
      (fun y ↦ A * y * ((eps ^ 2 - (C + D)) * y - 2 * B) / ((eps ^ 2 - (C + D)) * y - B) ^ 2)
      (2 * A * B ^ 2 / ((eps ^ 2 - (C + D)) * x - B) ^ 3) x :=
  ratSfo_hasSecondDerivAt (ne_of_gt (ratDen_pos (sub_pos.mpr heps) hx))

/-- Theorem 3.2: `b_*` globally minimizes `K_ε(b) b` on
`(B / (ε² - (C + D)), ∞)` with minimum value `4 A B / (ε² - (C + D))²`. -/
theorem theorem_one_one_min {A B C D eps x : ℝ} (hA : 0 ≤ A) (hB : 0 < B)
    (heps : C + D < eps ^ 2) (hx : B / (eps ^ 2 - (C + D)) < x) :
    4 * A * B / (eps ^ 2 - (C + D)) ^ 2 =
        kLower A B C D eps (bStarLower B C D eps) * bStarLower B C D eps ∧
      kLower A B C D eps (bStarLower B C D eps) * bStarLower B C D eps ≤
        kLower A B C D eps x * x := by
  have hp : 0 < eps ^ 2 - (C + D) := sub_pos.mpr heps
  have heq_val :
      kLower A B C D eps (bStarLower B C D eps) * bStarLower B C D eps =
        4 * A * B / (eps ^ 2 - (C + D)) ^ 2 := by
    change ratSfo A (eps ^ 2 - (C + D)) B (2 * B / (eps ^ 2 - (C + D))) = _
    exact ratSfo_min_val (ne_of_gt hp) (ne_of_gt hB)
  have hdiff :
      kLower A B C D eps x * x - 4 * A * B / (eps ^ 2 - (C + D)) ^ 2 =
        A * ((eps ^ 2 - (C + D)) * x - 2 * B) ^ 2 /
          ((eps ^ 2 - (C + D)) ^ 2 * ((eps ^ 2 - (C + D)) * x - B)) := by
    change ratSfo A (eps ^ 2 - (C + D)) B x - 4 * A * B / (eps ^ 2 - (C + D)) ^ 2 = _
    exact ratSfo_sub_min (ne_of_gt hp) (ne_of_gt (ratDen_pos hp hx))
  have hnonneg :
      0 ≤ kLower A B C D eps x * x - 4 * A * B / (eps ^ 2 - (C + D)) ^ 2 := by
    rw [hdiff]
    exact div_nonneg (mul_nonneg hA (sq_nonneg _))
      (le_of_lt (mul_pos (sq_pos_of_pos hp) (ratDen_pos hp hx)))
  exact ⟨heq_val.symm, by linarith⟩

end TheoremOneAnalytic

section TheoremTwo

variable {d b : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] (opt : DeepLearningOptimizer d b Ω Ξ)
  {ℱ : ℕ → MeasurableSpace Ω} {σSq P c1 c2 X : ℝ} {θStar : EuclideanSpace ℝ (Fin d)}

/-- Theorem 3.3, part 1: expected-gap lower bound `V(K, θ^*) ≥ E/K + F/b - G`. -/
theorem theorem_two_lower (hS1 : opt.SatisfiesS1) (hS2 : opt.SatisfiesS2 μ ℱ σSq)
    (hA1 : opt.SatisfiesA1) (hU1 : opt.SatisfiesU1 μ σSq c1)
    (hU2 : opt.SatisfiesU2 μ σSq P c2 θStar) (hU3 : opt.SatisfiesU3 μ θStar X)
    {K : ℕ} (hK : 1 ≤ K) :
    constE opt.α opt.β X / (K : ℝ) +
        constF opt.α opt.β opt.γ σSq c1 c2 / (b : ℝ) -
        constG opt.β c2 P ≤
      opt.expectedGap μ K θStar := by
  have hmain2 := opt.theorem_main2 hS1 hS2 hA1 hU1 hU2 hU3 hK
  have hE_eq :
      X / (2 * opt.α * betaTilde opt.β * (K : ℝ)) = constE opt.α opt.β X / (K : ℝ) := by
    rw [constE_def]; ring
  have hF_eq :
      σSq * (c1 * opt.α * gammaTilde opt.γ - 2 * c2 * opt.β) / (2 * betaTilde opt.β * (b : ℝ)) =
        constF opt.α opt.β opt.γ σSq c1 c2 / (b : ℝ) := by
    rw [constF_def]; ring
  have hG_eq : c2 * opt.β * P ^ 2 / betaTilde opt.β = constG opt.β c2 P := by
    rw [constG_def]
  linarith

end TheoremTwo

section TheoremTwoAnalytic

/-- Theorem 3.3, part 2 (sharp sufficiency equivalence proved in Appendix A.4,
`iiduka2021.tex` lines 1473--1480): for `b > F / (δ ε² + G)` and `K ≥ 1`, the lower bound
`δ ε² ≤ E/K + F/b - G` holds if and only if `K ≤ K̄_{ε,δ}(b)`. -/
theorem theorem_two_step_iff {E F G eps delta bReal : ℝ} {K : ℕ}
    (hK : 1 ≤ K) (hden_pos : 0 < delta * eps ^ 2 + G)
    (hb : F / (delta * eps ^ 2 + G) < bReal) (hb_pos : 0 < bReal) :
    delta * eps ^ 2 ≤ E / (K : ℝ) + F / bReal - G ↔ (K : ℝ) ≤ kUpper E F G eps delta bReal := by
  have hd : 0 < (delta * eps ^ 2 + G) * bReal - F := ratDen_pos hden_pos hb
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  rw [kUpper_def, le_div_iff₀ hd]
  have heq :
      E / (K : ℝ) + F / bReal - G - delta * eps ^ 2 =
        (E * bReal - ((delta * eps ^ 2 + G) * bReal - F) * (K : ℝ)) / ((K : ℝ) * bReal) := by
    field_simp [ne_of_gt hK_pos, ne_of_gt hb_pos]
    ring
  have hden_pos' : 0 < (K : ℝ) * bReal := mul_pos hK_pos hb_pos
  constructor
  · intro h
    have hnonneg :
        0 ≤ (E * bReal - ((delta * eps ^ 2 + G) * bReal - F) * (K : ℝ)) /
          ((K : ℝ) * bReal) := by linarith
    rw [le_div_iff₀ hden_pos', zero_mul] at hnonneg
    linarith
  · intro h
    have hnum : 0 ≤ E * bReal - ((delta * eps ^ 2 + G) * bReal - F) * (K : ℝ) := by linarith
    have hnonneg :
        0 ≤ (E * bReal - ((delta * eps ^ 2 + G) * bReal - F) * (K : ℝ)) /
          ((K : ℝ) * bReal) :=
      div_nonneg hnum (le_of_lt hden_pos')
    linarith

/-- Theorem 3.3, sufficiency: whenever `K ≤ K̄_{ε,δ}(b)` and
`b > F / (δ ε² + G)`, Algorithm 1 satisfies `δ ε² ≤ V(K, θ^*)`. -/
theorem theorem_two_sufficient {d b : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (opt : DeepLearningOptimizer d b Ω Ξ)
    {ℱ : ℕ → MeasurableSpace Ω} {σSq P c1 c2 X : ℝ} {θStar : EuclideanSpace ℝ (Fin d)}
    (hS1 : opt.SatisfiesS1) (hS2 : opt.SatisfiesS2 μ ℱ σSq) (hA1 : opt.SatisfiesA1)
    (hU1 : opt.SatisfiesU1 μ σSq c1) (hU2 : opt.SatisfiesU2 μ σSq P c2 θStar)
    (hU3 : opt.SatisfiesU3 μ θStar X) {K : ℕ} (hK : 1 ≤ K) {eps delta : ℝ}
    (hden : 0 < delta * eps ^ 2 + constG opt.β c2 P)
    (hb : constF opt.α opt.β opt.γ σSq c1 c2 / (delta * eps ^ 2 + constG opt.β c2 P) < (b : ℝ))
    (hstep :
      (K : ℝ) ≤
        kUpper (constE opt.α opt.β X) (constF opt.α opt.β opt.γ σSq c1 c2)
          (constG opt.β c2 P) eps delta (b : ℝ)) :
    delta * eps ^ 2 ≤ opt.expectedGap μ K θStar := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr opt.hb
  have hlo := theorem_two_lower opt hS1 hS2 hA1 hU1 hU2 hU3 hK
  have hiff := (theorem_two_step_iff hK hden hb hb_pos).mpr hstep
  exact le_trans hiff hlo

/-- Theorem 3.3, asymptotic lower bound `K̄_{ε,δ}^⋆ < K̄_{ε,δ}(b)` for `F > 0`. -/
theorem theorem_two_asymp {E F G eps delta x : ℝ} (hE : 0 < E) (hF : 0 < F)
    (hden : 0 < delta * eps ^ 2 + G) (hx : F / (delta * eps ^ 2 + G) < x) :
    kUpperAsymp E G eps delta < kUpper E F G eps delta x := by
  rw [kUpperAsymp_def, kUpper_def]
  exact ratFun_asymp_lt hE hden hF hx

/-- Theorem 3.3, non-strict asymptotic bound `K̄_{ε,δ}^⋆ ≤ K̄_{ε,δ}(b)` for
`F ≥ 0`. -/
theorem theorem_two_asymp_le {E F G eps delta x : ℝ} (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hden : 0 < delta * eps ^ 2 + G) (hx : F / (delta * eps ^ 2 + G) < x) :
    kUpperAsymp E G eps delta ≤ kUpper E F G eps delta x := by
  rw [kUpperAsymp_def, kUpper_def]
  exact ratFun_asymp_le hE hden hF hx

/-- Theorem 3.3: `K̄_{ε,δ}` is antitone on `(F / (δ ε² + G), ∞)` for
`E ≥ 0, F ≥ 0`. -/
theorem theorem_two_antitoneOn {E F G eps delta : ℝ} (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hden : 0 < delta * eps ^ 2 + G) :
    AntitoneOn (kUpper E F G eps delta) (Set.Ioi (F / (delta * eps ^ 2 + G))) := by
  have heq : kUpper E F G eps delta = ratFun E (delta * eps ^ 2 + G) F := by
    funext x; exact kUpper_def E F G eps delta x
  rw [heq]
  exact ratFun_antitoneOn hE hden hF

/-- Theorem 3.3: `K̄_{ε,δ}` is strictly decreasing on `(F / (δ ε² + G), ∞)` for
`E > 0, F > 0`. -/
theorem theorem_two_strictAntiOn {E F G eps delta : ℝ} (hE : 0 < E) (hF : 0 < F)
    (hden : 0 < delta * eps ^ 2 + G) :
    StrictAntiOn (kUpper E F G eps delta) (Set.Ioi (F / (delta * eps ^ 2 + G))) := by
  have heq : kUpper E F G eps delta = ratFun E (delta * eps ^ 2 + G) F := by
    funext x; exact kUpper_def E F G eps delta x
  rw [heq]
  exact ratFun_strictAntiOn hE hden hF

/-- Theorem 3.3: `K̄_{ε,δ}` is convex on `(F / (δ ε² + G), ∞)` for
`E ≥ 0, F ≥ 0`. -/
theorem theorem_two_convexOn {E F G eps delta : ℝ} (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hden : 0 < delta * eps ^ 2 + G) :
    ConvexOn ℝ (Set.Ioi (F / (delta * eps ^ 2 + G))) (kUpper E F G eps delta) := by
  have heq : kUpper E F G eps delta = ratFun E (delta * eps ^ 2 + G) F := by
    funext x; exact kUpper_def E F G eps delta x
  rw [heq]
  exact ratFun_convexOn hE hden hF

/-- Theorem 3.3: `K̄_{ε,δ}` is strictly convex on `(F / (δ ε² + G), ∞)` for
`E > 0, F > 0`. -/
theorem theorem_two_strictConvexOn {E F G eps delta : ℝ} (hE : 0 < E) (hF : 0 < F)
    (hden : 0 < delta * eps ^ 2 + G) :
    StrictConvexOn ℝ (Set.Ioi (F / (delta * eps ^ 2 + G))) (kUpper E F G eps delta) := by
  have heq : kUpper E F G eps delta = ratFun E (delta * eps ^ 2 + G) F := by
    funext x; exact kUpper_def E F G eps delta x
  rw [heq]
  exact ratFun_strictConvexOn hE hden hF

/-- Appendix A.4 (`iiduka2021.tex` line 1484): first derivative `dK̄_{ε,δ} / db`. -/
theorem theorem_two_deriv {E F G eps delta x : ℝ} (hden : 0 < delta * eps ^ 2 + G)
    (hx : F / (delta * eps ^ 2 + G) < x) :
    HasDerivAt (kUpper E F G eps delta)
      (-(E * F) / ((delta * eps ^ 2 + G) * x - F) ^ 2) x := by
  have heq : kUpper E F G eps delta = ratFun E (delta * eps ^ 2 + G) F := by
    funext y; exact kUpper_def E F G eps delta y
  rw [heq]
  exact ratFun_hasDerivAt (ne_of_gt (ratDen_pos hden hx))

/-- Appendix A.4 (`iiduka2021.tex` line 1486): second derivative `d²K̄_{ε,δ} / db²`. -/
theorem theorem_two_second_deriv {E F G eps delta x : ℝ} (hden : 0 < delta * eps ^ 2 + G)
    (hx : F / (delta * eps ^ 2 + G) < x) :
    HasDerivAt (fun y ↦ -(E * F) / ((delta * eps ^ 2 + G) * y - F) ^ 2)
      (2 * E * (delta * eps ^ 2 + G) * F / ((delta * eps ^ 2 + G) * x - F) ^ 3) x :=
  ratFun_hasSecondDerivAt (ne_of_gt (ratDen_pos hden hx))

/-- Theorem 3.4: `b^*` lies in the admissible domain `(F / (δ ε² + G), ∞)`
when `F > 0` and `δ ε² + G > 0`. -/
theorem theorem_two_one_bStar_mem {F G eps delta : ℝ} (hF : 0 < F)
    (hden : 0 < delta * eps ^ 2 + G) :
    bStarUpper F G eps delta ∈ Set.Ioi (F / (delta * eps ^ 2 + G)) := by
  rw [Set.mem_Ioi, bStarUpper_def]
  exact div_lt_div_of_pos_right (by linarith) hden

/-- Theorem 3.4: `b ↦ K̄_{ε,δ}(b) b` is convex on `(F / (δ ε² + G), ∞)`. -/
theorem theorem_two_one_convexOn {E F G eps delta : ℝ} (hE : 0 ≤ E)
    (hden : 0 < delta * eps ^ 2 + G) :
    ConvexOn ℝ (Set.Ioi (F / (delta * eps ^ 2 + G))) (fun x ↦ kUpper E F G eps delta x * x) := by
  have heq : (fun x ↦ kUpper E F G eps delta x * x) = ratSfo E (delta * eps ^ 2 + G) F := by
    funext x; simp only [ratSfo, ratFun, kUpper_def]
  rw [heq]
  exact ratSfo_convexOn hE hden

/-- Theorem 3.4: `b ↦ K̄_{ε,δ}(b) b` is strictly convex on
`(F / (δ ε² + G), ∞)` when `E > 0, F > 0`. -/
theorem theorem_two_one_strictConvexOn {E F G eps delta : ℝ} (hE : 0 < E) (hF : 0 < F)
    (hden : 0 < delta * eps ^ 2 + G) :
    StrictConvexOn ℝ (Set.Ioi (F / (delta * eps ^ 2 + G)))
      (fun x ↦ kUpper E F G eps delta x * x) := by
  have heq : (fun x ↦ kUpper E F G eps delta x * x) = ratSfo E (delta * eps ^ 2 + G) F := by
    funext x; simp only [ratSfo, ratFun, kUpper_def]
  rw [heq]
  exact ratSfo_strictConvexOn hE hden hF

/-- Appendix A.5 (`iiduka2021.tex` line 1500): first derivative `d(K̄_{ε,δ}(b) b) / db`. -/
theorem theorem_two_one_deriv {E F G eps delta x : ℝ} (hden : 0 < delta * eps ^ 2 + G)
    (hx : F / (delta * eps ^ 2 + G) < x) :
    HasDerivAt (fun y ↦ kUpper E F G eps delta y * y)
      (E * x * ((delta * eps ^ 2 + G) * x - 2 * F) / ((delta * eps ^ 2 + G) * x - F) ^ 2) x := by
  have heq : (fun y ↦ kUpper E F G eps delta y * y) = ratSfo E (delta * eps ^ 2 + G) F := by
    funext y; simp only [ratSfo, ratFun, kUpper_def]
  rw [heq]
  exact ratSfo_hasDerivAt (ne_of_gt (ratDen_pos hden hx))

/-- Appendix A.5 (`iiduka2021.tex` line 1509): sign characterization of `d(K̄_{ε,δ}(b) b) / db`
around the critical batch size `b^*`. -/
theorem theorem_two_one_deriv_sign {E F G eps delta x : ℝ} (hE : 0 < E) (hF : 0 < F)
    (hden : 0 < delta * eps ^ 2 + G) (hx : F / (delta * eps ^ 2 + G) < x) :
    (x < bStarUpper F G eps delta →
        deriv (fun y ↦ kUpper E F G eps delta y * y) x < 0) ∧
      (x = bStarUpper F G eps delta →
        deriv (fun y ↦ kUpper E F G eps delta y * y) x = 0) ∧
      (bStarUpper F G eps delta < x →
        0 < deriv (fun y ↦ kUpper E F G eps delta y * y) x) := by
  have hd := (theorem_two_one_deriv (E := E) hden hx).deriv
  have hx_pos : 0 < x := lt_of_le_of_lt (div_nonneg (le_of_lt hF) (le_of_lt hden)) hx
  have hden2 : 0 < ((delta * eps ^ 2 + G) * x - F) ^ 2 := sq_pos_of_pos (ratDen_pos hden hx)
  rw [hd, bStarUpper_def]
  refine ⟨fun hlt ↦ ?_, fun heq ↦ ?_, fun hgt ↦ ?_⟩
  · have hmul : (delta * eps ^ 2 + G) * x < 2 * F := (lt_div_iff₀' hden).mp hlt
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hE hx_pos) (sub_neg.mpr hmul))
      hden2
  · have hmul : (delta * eps ^ 2 + G) * x = 2 * F := by
      rw [heq]; field_simp [ne_of_gt hden]
    rw [hmul, sub_self, mul_zero, zero_div]
  · have hmul : 2 * F < (delta * eps ^ 2 + G) * x := (div_lt_iff₀' hden).mp hgt
    exact div_pos (mul_pos (mul_pos hE hx_pos) (sub_pos.mpr hmul)) hden2

/-- Appendix A.5 (`iiduka2021.tex` line 1503): second derivative `d²(K̄_{ε,δ}(b) b) / db²`. -/
theorem theorem_two_one_second_deriv {E F G eps delta x : ℝ} (hden : 0 < delta * eps ^ 2 + G)
    (hx : F / (delta * eps ^ 2 + G) < x) :
    HasDerivAt
      (fun y ↦ E * y * ((delta * eps ^ 2 + G) * y - 2 * F) / ((delta * eps ^ 2 + G) * y - F) ^ 2)
      (2 * E * F ^ 2 / ((delta * eps ^ 2 + G) * x - F) ^ 3) x :=
  ratSfo_hasSecondDerivAt (ne_of_gt (ratDen_pos hden hx))

/-- Theorem 3.4: `b^*` globally minimizes `K̄_{ε,δ}(b) b` on
`(F / (δ ε² + G), ∞)` with minimum value `4 E F / (δ ε² + G)²`. -/
theorem theorem_two_one_min {E F G eps delta x : ℝ} (hE : 0 ≤ E) (hF : 0 < F)
    (hden : 0 < delta * eps ^ 2 + G) (hx : F / (delta * eps ^ 2 + G) < x) :
    4 * E * F / (delta * eps ^ 2 + G) ^ 2 =
        kUpper E F G eps delta (bStarUpper F G eps delta) * bStarUpper F G eps delta ∧
      kUpper E F G eps delta (bStarUpper F G eps delta) * bStarUpper F G eps delta ≤
        kUpper E F G eps delta x * x := by
  have heq_val :
      kUpper E F G eps delta (bStarUpper F G eps delta) * bStarUpper F G eps delta =
        4 * E * F / (delta * eps ^ 2 + G) ^ 2 := by
    change ratSfo E (delta * eps ^ 2 + G) F (2 * F / (delta * eps ^ 2 + G)) = _
    exact ratSfo_min_val (ne_of_gt hden) (ne_of_gt hF)
  have hdiff :
      kUpper E F G eps delta x * x - 4 * E * F / (delta * eps ^ 2 + G) ^ 2 =
        E * ((delta * eps ^ 2 + G) * x - 2 * F) ^ 2 /
          ((delta * eps ^ 2 + G) ^ 2 * ((delta * eps ^ 2 + G) * x - F)) := by
    change ratSfo E (delta * eps ^ 2 + G) F x - 4 * E * F / (delta * eps ^ 2 + G) ^ 2 = _
    exact ratSfo_sub_min (ne_of_gt hden) (ne_of_gt (ratDen_pos hden hx))
  have hnonneg :
      0 ≤ kUpper E F G eps delta x * x - 4 * E * F / (delta * eps ^ 2 + G) ^ 2 := by
    rw [hdiff]
    exact div_nonneg (mul_nonneg hE (sq_nonneg _))
      (le_of_lt (mul_pos (sq_pos_of_pos hden) (ratDen_pos hden hx)))
  exact ⟨heq_val.symm, by linarith⟩

end TheoremTwoAnalytic

section FittingConditions

/-- Section 1.3 / Section 3.3 fitting condition (first equation):
`b_* = b^*` holds if and only if `(C + D) F + B G = (F - δ B) ε²`. -/
theorem bStarLower_eq_bStarUpper_iff {B C D F G eps delta : ℝ}
    (hl : eps ^ 2 - (C + D) ≠ 0) (hu : delta * eps ^ 2 + G ≠ 0) :
    bStarLower B C D eps = bStarUpper F G eps delta ↔
      (C + D) * F + B * G = (F - delta * B) * eps ^ 2 := by
  rw [bStarLower_def, bStarUpper_def, div_eq_div_iff hl hu]
  constructor
  · intro h; linarith
  · intro h; linarith

/-- Section 1.3 / Section 3.3 fitting condition (second equation):
the minimum lower and upper SFO complexities agree (`K_ε(b_*) b_* = K̄_{ε,δ}(b^*) b^*`) if and
only if `(C + D) √(EF) + G √(AB) = (√(EF) - δ √(AB)) ε²`. -/
theorem sfoMin_lower_eq_upper_iff {A B C D E F G eps delta : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hl : C + D < eps ^ 2) (hu : 0 < delta * eps ^ 2 + G) :
    4 * A * B / (eps ^ 2 - (C + D)) ^ 2 = 4 * E * F / (delta * eps ^ 2 + G) ^ 2 ↔
      (C + D) * Real.sqrt (E * F) + G * Real.sqrt (A * B) =
        (Real.sqrt (E * F) - delta * Real.sqrt (A * B)) * eps ^ 2 := by
  have hl_pos : 0 < eps ^ 2 - (C + D) := sub_pos.mpr hl
  have hAB : 0 ≤ A * B := mul_nonneg hA hB
  have hEF : 0 ≤ E * F := mul_nonneg hE hF
  have h1 :
      4 * A * B / (eps ^ 2 - (C + D)) ^ 2 = 4 * E * F / (delta * eps ^ 2 + G) ^ 2 ↔
        (Real.sqrt (A * B) / (eps ^ 2 - (C + D))) ^ 2 =
          (Real.sqrt (E * F) / (delta * eps ^ 2 + G)) ^ 2 := by
    rw [div_pow, div_pow, Real.sq_sqrt hAB, Real.sq_sqrt hEF]
    have h4L :
        4 * A * B / (eps ^ 2 - (C + D)) ^ 2 = 4 * (A * B / (eps ^ 2 - (C + D)) ^ 2) := by ring
    have h4R :
        4 * E * F / (delta * eps ^ 2 + G) ^ 2 = 4 * (E * F / (delta * eps ^ 2 + G) ^ 2) := by ring
    rw [h4L, h4R]
    constructor <;> intro h <;> linarith
  have h2 :
      (Real.sqrt (A * B) / (eps ^ 2 - (C + D))) ^ 2 =
          (Real.sqrt (E * F) / (delta * eps ^ 2 + G)) ^ 2 ↔
        Real.sqrt (A * B) / (eps ^ 2 - (C + D)) =
          Real.sqrt (E * F) / (delta * eps ^ 2 + G) := by
    have hL : 0 ≤ Real.sqrt (A * B) / (eps ^ 2 - (C + D)) :=
      div_nonneg (Real.sqrt_nonneg _) (le_of_lt hl_pos)
    have hR : 0 ≤ Real.sqrt (E * F) / (delta * eps ^ 2 + G) :=
      div_nonneg (Real.sqrt_nonneg _) (le_of_lt hu)
    constructor
    · intro h
      nlinarith
    · intro h
      rw [h]
  rw [h1, h2, div_eq_div_iff (ne_of_gt hl_pos) (ne_of_gt hu)]
  constructor <;> intro h <;> linarith

/-- Exact `α`-dependence decomposition of `(C + D) F`, `B G`, and `C + D` appearing in
 (`iiduka2021.tex` lines 166--174 and 731--739). -/
theorem fitting_alpha_expansion (α β γ σSq P h0Star distTheta d c1 c2 : ℝ) :
    let m1 : ℝ := P ^ 2 / (2 * betaTilde β * (gammaTilde γ) ^ 2 * h0Star)
    let m2 : ℝ := Real.sqrt (d * distTheta * (σSq + P ^ 2)) * β / betaTilde β
    let m3 : ℝ := σSq * c1 * gammaTilde γ / (2 * betaTilde β)
    let m4 : ℝ := σSq * c2 * β / betaTilde β
    let m5 : ℝ := σSq * c2 * β * P ^ 2 / (2 * (betaTilde β) ^ 2 * (gammaTilde γ) ^ 2 * h0Star)
    constC α β γ P h0Star + constD β distTheta d σSq P = m1 * α + m2 ∧
      (constC α β γ P h0Star + constD β distTheta d σSq P) * constF α β γ σSq c1 c2 =
        (m1 * α + m2) * (m3 * α - m4) ∧
      constB α β γ σSq h0Star * constG β c2 P = m5 * α := by
  simp only [constC_def, constD_def, constF_def, constB_def, constG_def]
  refine ⟨?_, ?_, ?_⟩ <;> ring

end FittingConditions

end Papers.arxiv_2112_07163
