module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanna Okrasińska-Płociniczak, Łukasz
   Płociniczak, "Second order scheme for self-similar solutions of a time-fractional porous
   medium equation on the half-line", arXiv:2106.05138v2, https://arxiv.org/abs/2106.05138, DOI:
   https://doi.org/10.1016/j.amc.2022.127033. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_05138.FractionalPME
public import PaperLib.Geometry.Euclidean.BallIntersection

/-!
# Volterra Kernel Representation, Continuity, and Two-Sided Bounds

Formalizes the Volterra integral kernel reduction from Section 2 and Section 4.3 of
Okrasińska-Płociniczak and Płociniczak (`arXiv:2106.05138v2`), together with joint continuity on
$[0, 1]^2$, exact representation via unregularized incomplete beta functions, and two-sided
power-kernel bounds (including the Dirichlet specialization).

## Main declarations

* `Papers.arxiv_2106_05138.volterraFKernel`,
  `Papers.arxiv_2106_05138.volterraFKernel_def`,
  `Papers.arxiv_2106_05138.volterraFKernel_nonneg`,
  `Papers.arxiv_2106_05138.volterraFKernel_ge`,
  `Papers.arxiv_2106_05138.volterraFKernel_le_mul_one_sub`:
  linear inner Volterra kernel $F(z, s) = (m + 1)(B(1 - s) + (A + B)(z - s))$ and its bounds.
* `Papers.arxiv_2106_05138.pmeLowerLimit`,
  `Papers.arxiv_2106_05138.fractionalPmeKernel`,
  `Papers.arxiv_2106_05138.continuousOn_fractionalPmeKernel`:
  clamped lower integration limit, Volterra kernel $K(z, u)$, nonnegativity, vanishing for
  $z \le u$, and joint continuity on $[0, 1] \times [0, 1]$.
* `Papers.arxiv_2106_05138.integral_volterraFKernel_mul_gAlphaOp_eq`:
  Fubini–Tonelli Volterra reduction of $\int_0^z F(z, s) G_\alpha y(s)\,\mathrm{d}s$ to
  $\int_0^z K(z, u) y(u)\,\mathrm{d}u$.
* `Papers.arxiv_2106_05138.fractionalPmeKernel_eq_incompleteBeta`:
  exact incomplete-beta expression for $K(z, u)$ in terms of `Real.incompleteBeta`.
* `Papers.arxiv_2106_05138.pmeKernelUpperUnif`,
  `Papers.arxiv_2106_05138.fractionalPmeKernel_le_unif`,
  `Papers.arxiv_2106_05138.pmeKernelUpperPaper`,
  `Papers.arxiv_2106_05138.fractionalPmeKernel_le_paper`,
  `Papers.arxiv_2106_05138.pmeKernelLowerPaper`,
  `Papers.arxiv_2106_05138.fractionalPmeKernel_ge_paper`,
  `Papers.arxiv_2106_05138.exists_pos_lower_fractionalPmeKernel_tail`,
  `Papers.arxiv_2106_05138.pmeKernelLowerPaper_dirichlet`,
  `Papers.arxiv_2106_05138.pmeKernelUpperPaper_dirichlet`,
  `Papers.arxiv_2106_05138.not_dirichletLiteralKMinus_le_fractionalPmeKernel`:
  uniform and localized two-sided $(z - u)^{1 - \alpha}$ bounds, strict tail positivity,
  Dirichlet evaluations, and counterexample to the literal $K_-$ formula in the source.

## Source correspondence

* `arXiv:2106.05138v2` (`main3.tex`, Section 2 and Section 4.3):
  - `\label{eqn:VolterraEquationF}`: `volterraFKernel`.
  - `\label{eqn:VolterraRobin}`: `fractionalPmeKernel`, `fractionalPmeKernel_eq_of_lt`,
    `integral_volterraFKernel_mul_gAlphaOp_eq`, `continuousOn_fractionalPmeKernel`.
  - `\label{eqn:K+}`–`\label{eqn:KernelBounds}`: `pmeKernelUpperPaper`,
    `fractionalPmeKernel_le_paper`, `pmeKernelLowerPaper`, `fractionalPmeKernel_ge_paper`.
  - Section 2 (`K_\pm` for Dirichlet): `pmeKernelLowerPaper_dirichlet`,
    `pmeKernelUpperPaper_dirichlet`, `not_dirichletLiteralKMinus_le_fractionalPmeKernel`.
  - Section 4.3 (incomplete beta kernel form): `fractionalPmeKernel_eq_incompleteBeta`
    (using `Real.incompleteBeta`).

## Formalization notes

* Section 2 (Dirichlet $K_-$ formula): the source writes
  $K_- = \frac{m + 1}{\Gamma(2 - \alpha)} \frac{\alpha}{2} (1 - X)^{\alpha - 1}$ alongside
  $K_+ = \frac{m + 1}{\Gamma(2 - \alpha)} \bigl(\frac{\alpha}{2}(1 - X)\bigr)^{\alpha - 1}$.
  Tracking the $(1 - X)$ factor from $F(z, s) \ge (m + 1) B (1 - X)$ and the factor
  $\bigl(\frac{1 - z}{1 - u}\bigr)^{a/b + 1} \ge (1 - X)^{a/b + 1}$ gives the exponent
  $a/b + 2 = 2$ rather than $\alpha - 1$, i.e.
  $K_- = \frac{m + 1}{\Gamma(2 - \alpha)} \frac{\alpha}{2} (1 - X)^2$
  (`pmeKernelLowerPaper_dirichlet`). Since $(1 - X)^{\alpha - 1} \to +\infty$ as $X \to 1^-$ while
  $K$ is bounded on $[0, 1]^2$, the literal $(1 - X)^{\alpha - 1}$ bound fails for $X$ near $1$
  (`not_dirichletLiteralKMinus_le_fractionalPmeKernel`).
-/

@[expose] public section

namespace Papers.arxiv_2106_05138

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

/-! ### Inner Volterra Kernel `F` and Lower Integration Limit -/

/-- Linear inner Volterra kernel $F(z, s) = (m + 1)(B(1 - s) + (A + B)(z - s))$. -/
def volterraFKernel (m A B z s : ℝ) : ℝ :=
  (m + 1) * (B * (1 - s) + (A + B) * (z - s))

/-- Definitional unfolding of `volterraFKernel`. -/
lemma volterraFKernel_def (m A B z s : ℝ) :
    volterraFKernel m A B z s = (m + 1) * (B * (1 - s) + (A + B) * (z - s)) :=
  rfl

/-- Nonnegativity of `volterraFKernel m A B z s` for $m > 0$, $A, B \ge 0$, and
$s \le z \le 1$. -/
theorem volterraFKernel_nonneg {m A B z s : ℝ}
    (hm : 0 < m) (hA : 0 ≤ A) (hB : 0 ≤ B) (hsz : s ≤ z) (hz1 : z ≤ 1) :
    0 ≤ volterraFKernel m A B z s := by
  rw [volterraFKernel_def]
  have h1s : 0 ≤ 1 - s := by linarith
  have hzs : 0 ≤ z - s := sub_nonneg.mpr hsz
  have hAB : 0 ≤ A + B := add_nonneg hA hB
  positivity

/-- Lower bound $(m + 1) B (1 - X) \le F(z, s)$ for $m > 0$, $A, B \ge 0$, and $s \le z \le X$. -/
theorem volterraFKernel_ge {m A B z s X : ℝ}
    (hm : 0 < m) (hA : 0 ≤ A) (hB : 0 ≤ B) (hsz : s ≤ z) (hzX : z ≤ X) :
    (m + 1) * B * (1 - X) ≤ volterraFKernel m A B z s := by
  rw [volterraFKernel_def]
  have hm1 : 0 ≤ m + 1 := by linarith
  have hAB_zs : 0 ≤ (A + B) * (z - s) := mul_nonneg (add_nonneg hA hB) (sub_nonneg.mpr hsz)
  have hB_le : B * (1 - X) ≤ B * (1 - s) := mul_le_mul_of_nonneg_left (by linarith) hB
  calc (m + 1) * B * (1 - X) = (m + 1) * (B * (1 - X)) := by ring
    _ ≤ (m + 1) * (B * (1 - s) + (A + B) * (z - s)) :=
        mul_le_mul_of_nonneg_left (by linarith) hm1

/-- Upper bound $F(z, s) \le (m + 1)(A + 2B)(1 - s)$ for $m > 0$, $A, B \ge 0$, and $z \le 1$. -/
theorem volterraFKernel_le_mul_one_sub {m A B z s : ℝ}
    (hm : 0 < m) (hA : 0 ≤ A) (hB : 0 ≤ B) (hz1 : z ≤ 1) :
    volterraFKernel m A B z s ≤ (m + 1) * (A + 2 * B) * (1 - s) := by
  rw [volterraFKernel_def]
  have hm1 : 0 ≤ m + 1 := by linarith
  have hterm : (A + B) * (z - s) ≤ (A + B) * (1 - s) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right hz1 s) (add_nonneg hA hB)
  calc (m + 1) * (B * (1 - s) + (A + B) * (z - s))
      ≤ (m + 1) * (B * (1 - s) + (A + B) * (1 - s)) :=
        mul_le_mul_of_nonneg_left (add_le_add_right hterm _) hm1
    _ = (m + 1) * (A + 2 * B) * (1 - s) := by ring

/-- Clamped lower integration limit $\bigl((1 - z) / (1 - u)\bigr)^{1/b}$ appearing in the
Volterra kernel $K(z, u)$, equal to $1$ for $u \ge 1$ or $z \le u$. -/
noncomputable def pmeLowerLimit (b z u : ℝ) : ℝ :=
  if u < 1 then (min 1 (max 0 ((1 - z) / (1 - u)))) ^ (1 / b) else 1

/-- Definitional unfolding of `pmeLowerLimit`. -/
lemma pmeLowerLimit_def (b z u : ℝ) :
    pmeLowerLimit b z u =
      if u < 1 then (min 1 (max 0 ((1 - z) / (1 - u)))) ^ (1 / b) else 1 :=
  rfl

/-- For $b > 0$, `pmeLowerLimit b z u` always lies in $[0, 1]$. -/
theorem pmeLowerLimit_mem_Icc {b : ℝ} (hb : 0 < b) (z u : ℝ) :
    pmeLowerLimit b z u ∈ Icc (0 : ℝ) 1 := by
  rw [pmeLowerLimit_def]
  split_ifs with hu
  · have hc0 : 0 ≤ min 1 (max 0 ((1 - z) / (1 - u))) := le_min zero_le_one (le_max_left _ _)
    exact ⟨Real.rpow_nonneg hc0 _,
      Real.rpow_le_one hc0 (min_le_left _ _) (one_div_pos.mpr hb).le⟩
  · exact ⟨zero_le_one, le_rfl⟩

/-- Exact formula `pmeLowerLimit b z u = ((1 - z) / (1 - u)) ^ (1 / b)` when $u \le z < 1$. -/
@[simp, grind =] theorem pmeLowerLimit_eq_rpow {b z u : ℝ} (huz : u ≤ z) (hz1 : z < 1) :
    pmeLowerLimit b z u = ((1 - z) / (1 - u)) ^ (1 / b) := by
  have hu1 : u < 1 := huz.trans_lt hz1
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have hr0 : 0 ≤ (1 - z) / (1 - u) := div_nonneg (sub_nonneg.mpr hz1.le) h1u.le
  have hr1 : (1 - z) / (1 - u) ≤ 1 := (div_le_one h1u).mpr (by linarith)
  simp only [pmeLowerLimit_def, hu1, ↓reduceIte, max_eq_right hr0, min_eq_right hr1]

private lemma pmeLowerLimit_eq_rpow_of_lt {b z u : ℝ} (huz : u < z) (hz1 : z ≤ 1) :
    pmeLowerLimit b z u = ((1 - z) / (1 - u)) ^ (1 / b) := by
  have hu1 : u < 1 := huz.trans_le hz1
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have hr0 : 0 ≤ (1 - z) / (1 - u) := div_nonneg (sub_nonneg.mpr hz1) h1u.le
  have hr1 : (1 - z) / (1 - u) ≤ 1 := (div_le_one h1u).mpr (by linarith)
  simp only [pmeLowerLimit_def, hu1, ↓reduceIte, max_eq_right hr0, min_eq_right hr1]

/-- For $z \le u$, `pmeLowerLimit b z u = 1`. -/
@[simp, grind =] theorem pmeLowerLimit_eq_one_of_le {b z u : ℝ} (hzu : z ≤ u) :
    pmeLowerLimit b z u = 1 := by
  rw [pmeLowerLimit_def]
  split_ifs with hu
  · have h1u : 0 < 1 - u := sub_pos.mpr hu
    have hr1 : 1 ≤ (1 - z) / (1 - u) := (one_le_div h1u).mpr (by linarith)
    rw [max_eq_right (zero_le_one.trans hr1), min_eq_left hr1, Real.one_rpow]
  · rfl

/-! ### Volterra Kernel `fractionalPmeKernel` and Joint Continuity -/

/-- Volterra integral kernel $K(z, u)$:
$K(z, u) = \frac{1}{\Gamma(1 - \alpha)} \int_{((1-z)/(1-u))^{1/b}}^1
F(z, 1 - s^b(1 - u)) (1 - s)^{-\alpha} s^{a + b}\,\mathrm{d}s$ for $u < z \le 1$, and $0$ for
$z \le u$. -/
noncomputable def fractionalPmeKernel (α a b m A B z u : ℝ) : ℝ :=
  (Real.Gamma (1 - α))⁻¹ *
    ∫ s in (pmeLowerLimit b z u)..1,
      volterraFKernel m A B z (1 - s ^ b * (1 - u)) * (1 - s) ^ (-α) * s ^ (a + b)

/-- Definitional unfolding of `fractionalPmeKernel`. -/
lemma fractionalPmeKernel_def (α a b m A B z u : ℝ) :
    fractionalPmeKernel α a b m A B z u = (Real.Gamma (1 - α))⁻¹ *
      ∫ s in (pmeLowerLimit b z u)..1,
        volterraFKernel m A B z (1 - s ^ b * (1 - u)) * (1 - s) ^ (-α) * s ^ (a + b) :=
  rfl

/-- Exact Volterra kernel integral formula for $u < z \le 1$. -/
theorem fractionalPmeKernel_eq_of_lt {α a b m A B z u : ℝ} (huz : u < z) (hz1 : z ≤ 1) :
    fractionalPmeKernel α a b m A B z u = (Real.Gamma (1 - α))⁻¹ *
      ∫ s in (((1 - z) / (1 - u)) ^ (1 / b))..1,
        volterraFKernel m A B z (1 - s ^ b * (1 - u)) * (1 - s) ^ (-α) * s ^ (a + b) := by
  rw [fractionalPmeKernel_def, pmeLowerLimit_eq_rpow_of_lt huz hz1]

/-- Vanishing of `fractionalPmeKernel` on the upper triangle $z \le u$. -/
@[simp, grind =] theorem fractionalPmeKernel_eq_zero_of_le {α a b m A B z u : ℝ} (hzu : z ≤ u) :
    fractionalPmeKernel α a b m A B z u = 0 := by
  rw [fractionalPmeKernel_def, pmeLowerLimit_eq_one_of_le hzu,
    intervalIntegral.integral_same, mul_zero]

private lemma div_le_rpow_of_lower_le {b z u s : ℝ}
    (hb : 0 < b) (hu1 : u < 1) (hz1 : z ≤ 1)
    (hs : ((1 - z) / (1 - u)) ^ (1 / b) ≤ s) :
    (1 - z) / (1 - u) ≤ s ^ b := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have hr0 : 0 ≤ (1 - z) / (1 - u) := div_nonneg (sub_nonneg.mpr hz1) h1u.le
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hr0 _) hs hb.le
  rwa [← Real.rpow_mul hr0, one_div_mul_cancel hb.ne', Real.rpow_one] at hpow

/-- Nonnegativity of `fractionalPmeKernel` for $\alpha < 1$, $b > 0$, $m > 0$, and $A, B \ge 0$. -/
theorem fractionalPmeKernel_nonneg {α a b m A B z u : ℝ}
    (hα : α < 1) (hb : 0 < b) (hm : 0 < m) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ fractionalPmeKernel α a b m A B z u := by
  rcases le_or_gt z u with hzu | huz
  · rw [fractionalPmeKernel_eq_zero_of_le hzu]
  · rcases le_or_gt 1 u with hu1 | hu1
    · simp only [fractionalPmeKernel_def, pmeLowerLimit_def, not_lt.mpr hu1, ↓reduceIte,
        intervalIntegral.integral_same, mul_zero, le_rfl]
    · have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hα)
      have hw_mem := pmeLowerLimit_mem_Icc hb z u
      rw [fractionalPmeKernel_def]
      refine mul_nonneg (inv_nonneg.mpr hG.le)
        (intervalIntegral.integral_nonneg hw_mem.2 fun s hs ↦ ?_)
      have hs0 : 0 ≤ s := hw_mem.1.trans hs.1
      have h1u : 0 < 1 - u := sub_pos.mpr hu1
      have hsb_ge : (1 - z) / (1 - u) ≤ s ^ b := by
        have hw_eq : pmeLowerLimit b z u = (min 1 (max 0 ((1 - z) / (1 - u)))) ^ (1 / b) := by
          simp only [pmeLowerLimit_def, hu1, ↓reduceIte]
        have hc0 : 0 ≤ min 1 (max 0 ((1 - z) / (1 - u))) := le_min zero_le_one (le_max_left _ _)
        have hpow := Real.rpow_le_rpow hw_mem.1 hs.1 hb.le
        rw [hw_eq, ← Real.rpow_mul hc0, one_div_mul_cancel hb.ne', Real.rpow_one] at hpow
        rcases le_or_gt ((1 - z) / (1 - u)) 0 with hneg | hpos
        · exact hneg.trans (Real.rpow_nonneg hs0 b)
        · rwa [max_eq_right hpos.le, min_eq_right ((div_lt_one h1u).mpr (by linarith)).le] at hpow
      have h_inner : 0 ≤ volterraFKernel m A B z (1 - s ^ b * (1 - u)) := by
        rw [volterraFKernel_def, sub_sub_cancel]
        have h1 : 1 - z ≤ s ^ b * (1 - u) := (div_le_iff₀ h1u).mp hsb_ge
        have hm1 : 0 ≤ m + 1 := by linarith
        have hAB : 0 ≤ A + B := add_nonneg hA hB
        have hsb_nn : 0 ≤ s ^ b := Real.rpow_nonneg hs0 b
        exact mul_nonneg hm1 (add_nonneg (by positivity) (mul_nonneg hAB (by linarith)))
      exact mul_nonneg (mul_nonneg h_inner (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _))
        (Real.rpow_nonneg hs0 _)

private lemma continuousAt_integral_Ioo_interval_nhds {P : Type*} [TopologicalSpace P]
    [FirstCountableTopology P] {p₀ : P} {lo : P → ℝ} {K : P → ℝ → ℝ} {g : ℝ → ℝ}
    (hlo_cont : ContinuousAt lo p₀)
    (hlo_mem : ∀ᶠ p in 𝓝 p₀, lo p ∈ Icc (0 : ℝ) 1)
    (hg : IntegrableOn g (Ioo (0 : ℝ) 1))
    (hK_meas : ∀ᶠ p in 𝓝 p₀, AEStronglyMeasurable (K p) (volume.restrict (Ioo (0 : ℝ) 1)))
    (hK_bound : ∀ᶠ p in 𝓝 p₀, ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) 1)), ‖K p s‖ ≤ g s)
    (hK_cont : ∀ s ∈ Ioo (0 : ℝ) 1, ContinuousAt (fun p ↦ K p s) p₀) :
    ContinuousAt (fun p ↦ ∫ s in (lo p)..1, K p s) p₀ := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 1)
  let F : P → ℝ → ℝ := fun p s ↦ (Ioo (lo p) 1).indicator (K p) s
  have hcont : ContinuousAt (fun p ↦ ∫ s, F p s ∂μ) p₀ := by
    refine continuousAt_of_dominated ?_ ?_ hg ?_
    · filter_upwards [hK_meas] with p hp; exact hp.indicator measurableSet_Ioo
    · filter_upwards [hK_bound] with p hp
      filter_upwards [hp] with s hs
      exact (norm_indicator_le_norm_self (K p) s).trans hs
    · have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ lo p₀ := by rw [ae_iff]; simp
      filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hne] with s hs hns
      by_cases hmem : s ∈ Ioo (lo p₀) 1
      · refine (hK_cont s hs).congr ?_
        filter_upwards [hlo_cont.eventually (gt_mem_nhds hmem.1)] with p hp
        exact (indicator_of_mem (⟨hp, hs.2⟩ : s ∈ Ioo (lo p) 1) (K p)).symm
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        have hs_lt : s < lo p₀ :=
          (lt_or_gt_of_ne hns).elim id fun h ↦ absurd ⟨h, hs.2⟩ hmem
        filter_upwards [hlo_cont.eventually (lt_mem_nhds hs_lt)] with p hp
        exact (indicator_of_notMem (fun (h : s ∈ Ioo (lo p) 1) ↦ lt_asymm hp h.1) (K p)).symm
  refine hcont.congr ?_
  filter_upwards [hlo_mem] with p hp
  dsimp only [F, μ]
  rw [integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hp.1),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hp.2]

private lemma integrableOn_beta_weighted {C α q w : ℝ} (hα : α < 1) (hq : -1 < q) (hw : 0 ≤ w) :
    IntegrableOn (fun s : ℝ ↦ C * (1 - s) ^ (-α) * s ^ q) (Ioo w 1) := by
  have hbeta : IntegrableOn (fun s : ℝ ↦ s ^ ((q + 1) - 1) * (1 - s) ^ ((1 - α) - 1))
      (Ioo 0 1) :=
    TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨by linarith, sub_pos.mpr hα⟩
  have hmul : IntegrableOn
      (fun s : ℝ ↦ C * (s ^ ((q + 1) - 1) * (1 - s) ^ ((1 - α) - 1))) (Ioo w 1) :=
    (hbeta.mono_set (Ioo_subset_Ioo_left hw)).const_mul C
  refine hmul.congr_fun (fun s _ ↦ ?_) measurableSet_Ioo
  rw [show q + 1 - 1 = q by ring, show (1 : ℝ) - α - 1 = -α by ring]; ring

private lemma integrableOn_fractionalPmeKernel_integrand {α a b m A B z u : ℝ}
    (hα : α < 1) (ha : 0 ≤ a) (hb : 0 < b) (hm : 0 < m) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (huz : u < z) (hz1 : z ≤ 1) :
    IntegrableOn
      (fun s ↦ volterraFKernel m A B z (1 - s ^ b * (1 - u)) * (1 - s) ^ (-α) * s ^ (a + b))
      (Ioo (((1 - z) / (1 - u)) ^ (1 / b)) 1) := by
  have hu1 : u < 1 := huz.trans_le hz1
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  let w : ℝ := ((1 - z) / (1 - u)) ^ (1 / b)
  have hw0 : 0 ≤ w := Real.rpow_nonneg (div_nonneg (sub_nonneg.mpr hz1) h1u.le) _
  let C : ℝ := (m + 1) * (A + 2 * B) * (1 - u)
  have hdom : IntegrableOn (fun s : ℝ ↦ C * (1 - s) ^ (-α) * s ^ (a + b)) (Ioo w 1) :=
    integrableOn_beta_weighted hα (by linarith) hw0
  have hmeas : AEStronglyMeasurable
      (fun s ↦ volterraFKernel m A B z (1 - s ^ b * (1 - u)) * (1 - s) ^ (-α) * s ^ (a + b))
      (volume.restrict (Ioo w 1)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    have hs_pos : ∀ s ∈ Ioo w 1, s ≠ 0 := fun s hs ↦ (hw0.trans_lt hs.1).ne'
    have hsb : ContinuousOn (fun s : ℝ ↦ s ^ b) (Ioo w 1) :=
      continuousOn_id.rpow_const fun s hs ↦ Or.inl (hs_pos s hs)
    have hF : ContinuousOn (fun s ↦ volterraFKernel m A B z (1 - s ^ b * (1 - u))) (Ioo w 1) := by
      simp_rw [volterraFKernel_def]; fun_prop
    exact (hF.mul ((continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦
      Or.inl (sub_ne_zero.mpr hs.2.ne'))).mul
      (continuousOn_id.rpow_const fun s hs ↦ Or.inl (hs_pos s hs))
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hs0 : 0 < s := hw0.trans_lt hs.1
  have htz : 1 - s ^ b * (1 - u) ≤ z := by
    linarith [(div_le_iff₀ h1u).mp (div_le_rpow_of_lower_le hb hu1 hz1 hs.1.le)]
  have hF_nn := volterraFKernel_nonneg hm hA hB htz hz1
  have hF_le : volterraFKernel m A B z (1 - s ^ b * (1 - u)) ≤ C := by
    have h1 := volterraFKernel_le_mul_one_sub (s := 1 - s ^ b * (1 - u)) hm hA hB hz1
    rw [sub_sub_cancel] at h1
    have hsb_le : s ^ b ≤ 1 := Real.rpow_le_one hs0.le hs.2.le hb.le
    calc volterraFKernel m A B z (1 - s ^ b * (1 - u))
        ≤ (m + 1) * (A + 2 * B) * (s ^ b * (1 - u)) := h1
      _ ≤ (m + 1) * (A + 2 * B) * (1 * (1 - u)) := by gcongr
      _ = C := by dsimp only [C]; ring
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hF_nn
    (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)) (Real.rpow_nonneg hs0.le _))]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hF_le (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _))
    (Real.rpow_nonneg hs0.le _)

private lemma intervalIntegrable_one_sub_rpow {α w : ℝ} (hα : α < 1) :
    IntervalIntegrable (fun s : ℝ ↦ (1 - s) ^ (-α)) volume w 1 := by
  have h0 : IntervalIntegrable (fun t : ℝ ↦ t ^ (-α)) volume 0 (1 - w) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  simpa [sub_self] using (h0.comp_sub_left 1).symm

private lemma integral_one_sub_rpow_eq {α w : ℝ} (hα : α < 1) :
    ∫ s in w..1, (1 - s) ^ (-α) = (1 - w) ^ (1 - α) / (1 - α) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hcomp := intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t ^ (-α)) 1 (a := w) (b := 1)
  rw [hcomp, sub_self, integral_rpow (Or.inl (by linarith)), show (-α + 1 : ℝ) = 1 - α by ring,
    Real.zero_rpow h1α.ne', sub_zero]

private lemma fractionalPmeKernel_le_mul_one_sub_rpow {α a b m A B z u : ℝ}
    (hα : α < 1) (ha : 0 ≤ a) (hb : 0 < b) (hm : 0 < m) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (huz : u < z) (hz1 : z ≤ 1) :
    fractionalPmeKernel α a b m A B z u ≤
      ((m + 1) * (A + 2 * B) / Real.Gamma (2 - α)) * (1 - u) *
        (1 - ((1 - z) / (1 - u)) ^ (1 / b)) ^ (1 - α) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hG1 : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
  have hu1 : u < 1 := huz.trans_le hz1
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  let w : ℝ := ((1 - z) / (1 - u)) ^ (1 / b)
  have hw0 : 0 ≤ w := Real.rpow_nonneg (div_nonneg (sub_nonneg.mpr hz1) h1u.le) _
  have hw1 : w ≤ 1 := Real.rpow_le_one (div_nonneg (sub_nonneg.mpr hz1) h1u.le)
    ((div_le_one h1u).mpr (by linarith)) (one_div_pos.mpr hb).le
  have hint_lhs := integrableOn_fractionalPmeKernel_integrand hα ha hb hm hA hB huz hz1
  have hint_rhs : IntegrableOn (fun s : ℝ ↦ ((m + 1) * (A + 2 * B) * (1 - u)) * (1 - s) ^ (-α))
      (Ioo w 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hw1).mp
      ((intervalIntegrable_one_sub_rpow hα).const_mul _)
  have hmono : (∫ s in w..1,
        volterraFKernel m A B z (1 - s ^ b * (1 - u)) * (1 - s) ^ (-α) * s ^ (a + b)) ≤
      ∫ s in w..1, ((m + 1) * (A + 2 * B) * (1 - u)) * (1 - s) ^ (-α) := by
    rw [intervalIntegral.integral_of_le hw1, intervalIntegral.integral_of_le hw1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioo fun s hs ↦ ?_
    have hs0 : 0 < s := hw0.trans_lt hs.1
    have h1s : 0 < 1 - s := sub_pos.mpr hs.2
    have htz : 1 - s ^ b * (1 - u) ≤ z :=
      by linarith [(div_le_iff₀ h1u).mp (div_le_rpow_of_lower_le hb hu1 hz1 hs.1.le)]
    have hF_nn := volterraFKernel_nonneg hm hA hB htz hz1
    have hF_le : volterraFKernel m A B z (1 - s ^ b * (1 - u)) ≤
        (m + 1) * (A + 2 * B) * (1 - u) := by
      have h1 := volterraFKernel_le_mul_one_sub (s := 1 - s ^ b * (1 - u)) hm hA hB hz1
      rw [sub_sub_cancel] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left h1u.le (Real.rpow_le_one hs0.le hs.2.le hb.le)) (by positivity))
    have hsab : s ^ (a + b) ≤ 1 := Real.rpow_le_one hs0.le hs.2.le (by linarith)
    calc volterraFKernel m A B z (1 - s ^ b * (1 - u)) * (1 - s) ^ (-α) * s ^ (a + b)
        ≤ ((m + 1) * (A + 2 * B) * (1 - u)) * (1 - s) ^ (-α) * 1 := by gcongr
      _ = ((m + 1) * (A + 2 * B) * (1 - u)) * (1 - s) ^ (-α) := mul_one _
  have hGamma2 : Real.Gamma (2 - α) = (1 - α) * Real.Gamma (1 - α) := by
    rw [show (2 : ℝ) - α = (1 - α) + 1 by ring, Real.Gamma_add_one h1α.ne']
  rw [fractionalPmeKernel_eq_of_lt huz hz1]
  calc (Real.Gamma (1 - α))⁻¹ * ∫ s in w..1,
        volterraFKernel m A B z (1 - s ^ b * (1 - u)) * (1 - s) ^ (-α) * s ^ (a + b)
      ≤ (Real.Gamma (1 - α))⁻¹ *
          ∫ s in w..1, ((m + 1) * (A + 2 * B) * (1 - u)) * (1 - s) ^ (-α) :=
        mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hG1.le)
    _ = ((m + 1) * (A + 2 * B) / Real.Gamma (2 - α)) * (1 - u) * (1 - w) ^ (1 - α) := by
        rw [intervalIntegral.integral_const_mul, integral_one_sub_rpow_eq hα, hGamma2]
        field_simp [hG1.ne', h1α.ne']

/-- Joint continuity of `fractionalPmeKernel` on $[0, 1] \times [0, 1]$ for $\alpha < 1$,
$a \ge 0$, $b > 0$, $m > 0$, and $A, B \ge 0$. -/
theorem continuousOn_fractionalPmeKernel {α a b m A B : ℝ}
    (hα : α < 1) (ha : 0 ≤ a) (hb : 0 < b) (hm : 0 < m) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ContinuousOn (Function.uncurry (fractionalPmeKernel α a b m A B)) (Icc 0 1 ×ˢ Icc 0 1) := by
  intro p₀ hp₀
  rcases p₀ with ⟨z₀, u₀⟩
  rcases lt_or_ge u₀ 1 with hu₀1 | hu₀1
  · let M₀ : ℝ := |m + 1| * (|B| * (|u₀| + 2) + |A + B| * (|z₀| + |u₀| + 4))
    let g : ℝ → ℝ := fun s ↦ M₀ * (1 - s) ^ (-α) * s ^ (a + b)
    have hg : IntegrableOn g (Ioo (0 : ℝ) 1) := integrableOn_beta_weighted hα (by linarith) le_rfl
    let K : ℝ × ℝ → ℝ → ℝ := fun p s ↦
      volterraFKernel m A B p.1 (1 - s ^ b * (1 - p.2)) * (1 - s) ^ (-α) * s ^ (a + b)
    let lo : ℝ × ℝ → ℝ := fun p ↦ pmeLowerLimit b p.1 p.2
    have hlo_cont : ContinuousAt lo (z₀, u₀) := by
      have hev : lo =ᶠ[𝓝 (z₀, u₀)]
          fun p : ℝ × ℝ ↦ (min 1 (max 0 ((1 - p.1) / (1 - p.2)))) ^ (1 / b) := by
        filter_upwards [(isOpen_Iio.preimage continuous_snd).mem_nhds hu₀1] with p hp
        have hp' : p.2 < 1 := hp
        simp only [lo, pmeLowerLimit_def, hp', ↓reduceIte]
      refine ContinuousAt.congr ?_ hev.symm
      have hquot : ContinuousAt (fun p : ℝ × ℝ ↦ (1 - p.1) / (1 - p.2)) (z₀, u₀) :=
        (continuousAt_const.sub continuousAt_fst).div
          (continuousAt_const.sub continuousAt_snd) (sub_ne_zero.mpr hu₀1.ne')
      exact (Real.continuous_rpow_const (one_div_pos.mpr hb).le).continuousAt.comp
        (continuousAt_const.min (continuousAt_const.max hquot))
    have hlo_mem : ∀ᶠ p in 𝓝 (z₀, u₀), lo p ∈ Icc (0 : ℝ) 1 :=
      Eventually.of_forall fun p ↦ pmeLowerLimit_mem_Icc hb p.1 p.2
    have hK_meas : ∀ᶠ p in 𝓝 (z₀, u₀),
        AEStronglyMeasurable (K p) (volume.restrict (Ioo (0 : ℝ) 1)) := by
      refine Eventually.of_forall fun p ↦ ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      have hF : ContinuousOn (fun s ↦ volterraFKernel m A B p.1 (1 - s ^ b * (1 - p.2)))
          (Ioo 0 1) := by
        simp_rw [volterraFKernel_def]; fun_prop
      exact (hF.mul ((continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦
        Or.inl (sub_ne_zero.mpr hs.2.ne'))).mul
        (continuousOn_id.rpow_const fun s hs ↦ Or.inl hs.1.ne')
    have hK_bound : ∀ᶠ p in 𝓝 (z₀, u₀),
        ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) 1)), ‖K p s‖ ≤ g s := by
      let U : Set (ℝ × ℝ) := Ioo (z₀ - 1) (z₀ + 1) ×ˢ Ioo (u₀ - 1) (u₀ + 1)
      have hU : U ∈ 𝓝 (z₀, u₀) :=
        (isOpen_Ioo.prod isOpen_Ioo).mem_nhds
          ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      filter_upwards [hU] with p hp
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hsb_nn : 0 ≤ s ^ b := Real.rpow_nonneg hs.1.le b
      have hsb_le : s ^ b ≤ 1 := Real.rpow_le_one hs.1.le hs.2.le hb.le
      have hp1 : |p.1| ≤ |z₀| + 1 := abs_le.mpr
        ⟨by linarith [neg_abs_le z₀, hp.1.1], by linarith [le_abs_self z₀, hp.1.2]⟩
      have hp2 : |p.2| ≤ |u₀| + 1 := abs_le.mpr
        ⟨by linarith [neg_abs_le u₀, hp.2.1], by linarith [le_abs_self u₀, hp.2.2]⟩
      have h1u_abs : |1 - p.2| ≤ |u₀| + 2 :=
        (abs_sub (1 : ℝ) p.2).trans (by norm_num; linarith)
      have hsb1u : |s ^ b * (1 - p.2)| ≤ |u₀| + 2 := by
        rw [abs_mul, abs_of_nonneg hsb_nn]
        calc s ^ b * |1 - p.2| ≤ 1 * (|u₀| + 2) := by gcongr
          _ = |u₀| + 2 := one_mul _
      have hF_abs : |volterraFKernel m A B p.1 (1 - s ^ b * (1 - p.2))| ≤ M₀ := by
        rw [volterraFKernel_def, abs_mul, sub_sub_cancel]
        have h1 : |B * (s ^ b * (1 - p.2))| ≤ |B| * (|u₀| + 2) := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left hsb1u (abs_nonneg B)
        have h2 : |(A + B) * (p.1 - (1 - s ^ b * (1 - p.2)))| ≤
            |A + B| * (|z₀| + |u₀| + 4) := by
          rw [abs_mul]
          have hsub1 : |1 - s ^ b * (1 - p.2)| ≤ |u₀| + 3 :=
            (abs_sub (1 : ℝ) _).trans (by simp only [abs_one]; linarith [hsb1u])
          have hsub : |p.1 - (1 - s ^ b * (1 - p.2))| ≤ |z₀| + |u₀| + 4 :=
            (abs_sub _ _).trans (by linarith [hp1, hsub1])
          exact mul_le_mul_of_nonneg_left hsub (abs_nonneg _)
        exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h1 h2)) (abs_nonneg _)
      rw [Real.norm_eq_abs]
      dsimp only [K, g]
      have h1s_nn : 0 ≤ (1 - s) ^ (-α) := Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _
      have hs_nn : 0 ≤ s ^ (a + b) := Real.rpow_nonneg hs.1.le _
      rw [abs_mul, abs_mul, abs_of_nonneg h1s_nn, abs_of_nonneg hs_nn]
      gcongr
    have hK_cont : ∀ s ∈ Ioo (0 : ℝ) 1, ContinuousAt (fun p ↦ K p s) (z₀, u₀) := fun s _ ↦ by
      dsimp only [K]; simp_rw [volterraFKernel_def]; fun_prop
    exact (continuousAt_const.mul
      (continuousAt_integral_Ioo_interval_nhds hlo_cont hlo_mem hg hK_meas hK_bound
        hK_cont)).continuousWithinAt
  · have hu₀_eq : u₀ = 1 := le_antisymm hp₀.2.2 hu₀1
    subst hu₀_eq
    rcases lt_or_ge z₀ 1 with hz₀1 | hz₀1
    · have hev : Function.uncurry (fractionalPmeKernel α a b m A B) =ᶠ[𝓝 (z₀, 1)] 0 := by
        filter_upwards [(isOpen_lt continuous_fst continuous_snd).mem_nhds hz₀1] with p hp
        exact fractionalPmeKernel_eq_zero_of_le hp.le
      exact (continuousAt_const.congr hev.symm).continuousWithinAt
    · have hz₀_eq : z₀ = 1 := le_antisymm hp₀.1.2 hz₀1
      subst hz₀_eq
      rw [ContinuousWithinAt, Function.uncurry_apply_pair,
        fractionalPmeKernel_eq_zero_of_le le_rfl]
      let C : ℝ := (m + 1) * (A + 2 * B) / Real.Gamma (2 - α)
      have hG2 : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
      have h1 : Tendsto (fun p : ℝ × ℝ ↦ C * (1 - p.2))
          (𝓝[Icc 0 1 ×ˢ Icc 0 1] (1, 1)) (𝓝 0) := by
        have hlim : Tendsto (fun p : ℝ × ℝ ↦ C * (1 - p.2)) (𝓝 (1, 1)) (𝓝 (C * (1 - 1))) :=
          continuousAt_const.mul (continuousAt_const.sub continuousAt_snd)
        simpa using hlim.mono_left nhdsWithin_le_nhds
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
      · filter_upwards with p; exact fractionalPmeKernel_nonneg hα hb hm hA hB
      · filter_upwards [self_mem_nhdsWithin] with p hp
        dsimp only [Function.uncurry]
        rcases le_or_gt p.1 p.2 with hzu | huz
        · rw [fractionalPmeKernel_eq_zero_of_le hzu]
          have h1u : 0 ≤ 1 - p.2 := sub_nonneg.mpr hp.2.2
          positivity
        · have h1u : 0 < 1 - p.2 := sub_pos.mpr (huz.trans_le hp.1.2)
          have hw_mem := pmeLowerLimit_mem_Icc hb p.1 p.2
          rw [pmeLowerLimit_eq_rpow_of_lt huz hp.1.2] at hw_mem
          have hpow : (1 - ((1 - p.1) / (1 - p.2)) ^ (1 / b)) ^ (1 - α) ≤ 1 :=
            Real.rpow_le_one (sub_nonneg.mpr hw_mem.2) (sub_le_self 1 hw_mem.1) (by linarith)
          exact (fractionalPmeKernel_le_mul_one_sub_rpow hα ha hb hm hA hB huz hp.1.2).trans
            (by simpa [C] using mul_le_of_le_one_right (by positivity) hpow)

/-! ### Fubini Volterra Reduction (`\label{eqn:VolterraEquationF}` to
`\label{eqn:VolterraRobin}`) -/

private lemma exists_continuous_bound_Icc01 (y : ℝ → ℝ) (hy : ContinuousOn y (Icc 0 1)) :
    ∃ yext : ℝ → ℝ, Continuous yext ∧ EqOn yext y (Icc 0 1) ∧
      ∃ M ≥ 0, ∀ t, ‖yext t‖ ≤ M := by
  let clamp : ℝ → ℝ := fun t ↦ max 0 (min 1 t)
  have hmem : ∀ t, clamp t ∈ Icc (0 : ℝ) 1 := fun t ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hc : Continuous fun t ↦ y (clamp t) :=
    hy.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hmem
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hy
  refine ⟨fun t ↦ y (clamp t), hc, fun t ht ↦ ?_, M,
    (norm_nonneg (y 0)).trans (hM 0 ⟨le_rfl, zero_le_one⟩), fun t ↦ hM _ (hmem t)⟩
  simp [clamp, min_eq_right ht.2, max_eq_right ht.1]

private lemma integral_cov_pmeKernel {α a b z u : ℝ} {f : ℝ → ℝ}
    (hα : α < 1) (ha : 0 ≤ a) (hb : 0 < b) (huz : u < z) (hz1 : z ≤ 1)
    (hf : ContinuousOn f (Icc u z)) :
    IntegrableOn (fun s ↦ f s * (b * Real.Gamma (1 - α))⁻¹ * (1 - s) ^ ((a + 1) / b) *
      (1 - ((1 - s) / (1 - u)) ^ (1 / b)) ^ (-α) / (1 - u) ^ (1 + (a + 1) / b)) (Ioo u z) ∧
    ∫ s in Ioo u z, f s * (b * Real.Gamma (1 - α))⁻¹ * (1 - s) ^ ((a + 1) / b) *
      (1 - ((1 - s) / (1 - u)) ^ (1 / b)) ^ (-α) / (1 - u) ^ (1 + (a + 1) / b) =
      (Real.Gamma (1 - α))⁻¹ * ∫ v in (((1 - z) / (1 - u)) ^ (1 / b))..1,
        f (1 - v ^ b * (1 - u)) * (1 - v) ^ (-α) * v ^ (a + b) := by
  have hu1 : u < 1 := huz.trans_le hz1
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have h1z : 0 ≤ 1 - z := sub_nonneg.mpr hz1
  let w : ℝ := ((1 - z) / (1 - u)) ^ (1 / b)
  have hw0 : 0 ≤ w := Real.rpow_nonneg (div_nonneg h1z h1u.le) _
  have hw1 : w < 1 := by
    rcases eq_or_lt_of_le h1z with h0 | hpos
    · dsimp only [w]
      rw [← h0, zero_div, Real.zero_rpow (one_div_pos.mpr hb).ne']
      exact zero_lt_one
    · exact Real.rpow_lt_one (div_nonneg h1z h1u.le) ((div_lt_one h1u).mpr (by linarith))
        (one_div_pos.mpr hb)
  let ψ : ℝ → ℝ := fun s ↦ ((1 - s) / (1 - u)) ^ (1 / b)
  let ψ' : ℝ → ℝ := fun s ↦ -((b * (1 - u))⁻¹ * ((1 - s) / (1 - u)) ^ (1 / b - 1))
  have hψ_deriv : ∀ s ∈ Ioo u z, HasDerivWithinAt ψ (ψ' s) (Ioo u z) s := fun s hs ↦ by
    have h1s : 0 < 1 - s := sub_pos.mpr (hs.2.trans_le hz1)
    have hd_aff := (((hasDerivAt_const s 1).sub (hasDerivAt_id s)).div_const (1 - u)).congr_deriv
      (show (0 - 1 : ℝ) / (1 - u) = -(1 - u)⁻¹ by ring)
    have hd_pow := (Real.hasDerivAt_rpow_const (p := 1 / b)
      (Or.inl (div_pos h1s h1u).ne')).comp s hd_aff
    refine (hd_pow.congr_deriv ?_).hasDerivWithinAt
    dsimp only [ψ']; field_simp [hb.ne', h1u.ne']
  have hψ_inj : InjOn ψ (Ioo u z) := fun s₁ hs₁ s₂ hs₂ heq ↦ by
    have hratio := Real.rpow_left_injOn (one_div_pos.mpr hb).ne'
      (div_nonneg (sub_nonneg.mpr (hs₁.2.le.trans hz1)) h1u.le)
      (div_nonneg (sub_nonneg.mpr (hs₂.2.le.trans hz1)) h1u.le) heq
    linarith [mul_right_cancel₀ (inv_ne_zero h1u.ne') hratio]
  have hψ_img : ψ '' Ioo u z = Ioo w 1 := by
    ext v
    constructor
    · rintro ⟨s, hs, rfl⟩
      have h1s : 0 < 1 - s := sub_pos.mpr (hs.2.trans_le hz1)
      exact ⟨Real.rpow_lt_rpow (div_nonneg h1z h1u.le)
          (div_lt_div_of_pos_right (by linarith [hs.2]) h1u) (one_div_pos.mpr hb),
        Real.rpow_lt_one (div_nonneg h1s.le h1u.le) ((div_lt_one h1u).mpr (by linarith [hs.1]))
          (one_div_pos.mpr hb)⟩
    · intro hv
      have hv0 : 0 < v := hw0.trans_lt hv.1
      have hvb_gt : (1 - z) / (1 - u) < v ^ b := by
        have h1 := Real.rpow_lt_rpow hw0 hv.1 hb
        dsimp only [w] at h1
        rwa [← Real.rpow_mul (div_nonneg h1z h1u.le), one_div_mul_cancel hb.ne',
          Real.rpow_one] at h1
      have hvb_lt : v ^ b < 1 := Real.rpow_lt_one hv0.le hv.2 hb
      refine ⟨1 - v ^ b * (1 - u), ⟨by linarith [mul_lt_of_lt_one_left h1u hvb_lt],
        by linarith [(div_lt_iff₀ h1u).mp hvb_gt]⟩, ?_⟩
      dsimp only [ψ]
      rw [sub_sub_cancel, mul_div_cancel_right₀ _ h1u.ne', ← Real.rpow_mul hv0.le,
        mul_one_div_cancel hb.ne', Real.rpow_one]
  let G : ℝ → ℝ := fun v ↦
    (Real.Gamma (1 - α))⁻¹ * (f (1 - v ^ b * (1 - u)) * (1 - v) ^ (-α) * v ^ (a + b))
  have hG_int : IntegrableOn G (Ioo w 1) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
    let M : ℝ := |(Real.Gamma (1 - α))⁻¹| * C
    have hdom : IntegrableOn (fun v : ℝ ↦ M * (1 - v) ^ (-α) * v ^ (a + b)) (Ioo w 1) :=
      integrableOn_beta_weighted hα (by linarith) hw0
    have hmaps : MapsTo (fun v : ℝ ↦ 1 - v ^ b * (1 - u)) (Ioo w 1) (Icc u z) := fun v hv ↦ by
      have hv0 : 0 < v := hw0.trans_lt hv.1
      have hvb_gt : (1 - z) / (1 - u) ≤ v ^ b := div_le_rpow_of_lower_le hb hu1 hz1 hv.1.le
      have hvb_lt : v ^ b ≤ 1 := Real.rpow_le_one hv0.le hv.2.le hb.le
      exact ⟨by nlinarith [mul_le_of_le_one_left h1u.le hvb_lt],
        by linarith [(div_le_iff₀ h1u).mp hvb_gt]⟩
    have hmeas : AEStronglyMeasurable G (volume.restrict (Ioo w 1)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      have hvb : ContinuousOn (fun v : ℝ ↦ v ^ b) (Ioo w 1) :=
        continuousOn_id.rpow_const fun v hv ↦ Or.inl (hw0.trans_lt hv.1).ne'
      have hf_comp := hf.comp (continuousOn_const.sub (hvb.mul continuousOn_const)) hmaps
      exact continuousOn_const.mul ((hf_comp.mul
        ((continuousOn_const.sub continuousOn_id).rpow_const fun v hv ↦
          Or.inl (sub_ne_zero.mpr hv.2.ne'))).mul
        (continuousOn_id.rpow_const fun v hv ↦ Or.inl (hw0.trans_lt hv.1).ne'))
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    have hv0 : 0 < v := hw0.trans_lt hv.1
    have h1v : 0 < 1 - v := sub_pos.mpr hv.2
    have hf_bd : |f (1 - v ^ b * (1 - u))| ≤ C := hC _ (hmaps hv)
    dsimp only [G, M]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos h1v (-α)), abs_of_pos (Real.rpow_pos_of_pos hv0 (a + b))]
    calc |(Real.Gamma (1 - α))⁻¹| * (|f (1 - v ^ b * (1 - u))| * (1 - v) ^ (-α) * v ^ (a + b))
        ≤ |(Real.Gamma (1 - α))⁻¹| * (C * (1 - v) ^ (-α) * v ^ (a + b)) := by gcongr
      _ = |(Real.Gamma (1 - α))⁻¹| * C * (1 - v) ^ (-α) * v ^ (a + b) := by ring
  have hfactor : ∀ s ∈ Ioo u z,
      |ψ' s| • G (ψ s) =
        f s * (b * Real.Gamma (1 - α))⁻¹ * (1 - s) ^ ((a + 1) / b) *
          (1 - ((1 - s) / (1 - u)) ^ (1 / b)) ^ (-α) / (1 - u) ^ (1 + (a + 1) / b) := by
    intro s hs
    have h1s : 0 < 1 - s := sub_pos.mpr (hs.2.trans_le hz1)
    have hr_pos : 0 < (1 - s) / (1 - u) := div_pos h1s h1u
    have hv_pos : 0 < ψ s := Real.rpow_pos_of_pos hr_pos _
    have hderiv_pos : 0 < (b * (1 - u))⁻¹ * ((1 - s) / (1 - u)) ^ (1 / b - 1) := by positivity
    have hψb : (ψ s) ^ b = (1 - s) / (1 - u) := by
      dsimp only [ψ]; rw [← Real.rpow_mul hr_pos.le, one_div_mul_cancel hb.ne', Real.rpow_one]
    have harg : 1 - (ψ s) ^ b * (1 - u) = s := by rw [hψb, div_mul_cancel₀ _ h1u.ne']; ring
    have hpow_ratio : ((1 - s) / (1 - u)) ^ (1 / b - 1) = (ψ s) ^ (1 - b) := by
      dsimp only [ψ]; rw [← Real.rpow_mul hr_pos.le]; congr 1; field_simp [hb.ne']
    have hpow_v : (ψ s) ^ (1 - b) * (ψ s) ^ (a + b) = (ψ s) ^ (a + 1) := by
      rw [← Real.rpow_add hv_pos]; congr 1; ring
    have hpow_va : (ψ s) ^ (a + 1) = (1 - s) ^ ((a + 1) / b) / (1 - u) ^ ((a + 1) / b) := by
      dsimp only [ψ]
      rw [← Real.rpow_mul hr_pos.le, Real.div_rpow h1s.le h1u.le]
      congr 1 <;> [congr 1; congr 1] <;> ring
    have h1u_pow : (1 - u) * (1 - u) ^ ((a + 1) / b) = (1 - u) ^ (1 + (a + 1) / b) := by
      calc (1 - u) * (1 - u) ^ ((a + 1) / b)
          = (1 - u) ^ (1 : ℝ) * (1 - u) ^ ((a + 1) / b) := by rw [Real.rpow_one]
        _ = (1 - u) ^ (1 + (a + 1) / b) := (Real.rpow_add h1u 1 ((a + 1) / b)).symm
    dsimp only [G, ψ']
    rw [smul_eq_mul, abs_neg, abs_of_pos hderiv_pos, harg, hpow_ratio]
    calc (b * (1 - u))⁻¹ * (ψ s) ^ (1 - b) *
          ((Real.Gamma (1 - α))⁻¹ * (f s * (1 - ψ s) ^ (-α) * (ψ s) ^ (a + b)))
        = f s * (b * Real.Gamma (1 - α))⁻¹ * ((1 - u)⁻¹ * ((ψ s) ^ (1 - b) * (ψ s) ^ (a + b))) *
            (1 - ψ s) ^ (-α) := by field_simp [hb.ne', h1u.ne']
      _ = f s * (b * Real.Gamma (1 - α))⁻¹ * (1 - s) ^ ((a + 1) / b) *
            (1 - ψ s) ^ (-α) / (1 - u) ^ (1 + (a + 1) / b) := by
          rw [hpow_v, hpow_va, ← h1u_pow]; field_simp [hb.ne', h1u.ne']
  have hint_pull : IntegrableOn (fun s ↦ |ψ' s| • G (ψ s)) (Ioo u z) := by
    rw [← hψ_img] at hG_int
    exact (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hψ_deriv
      hψ_inj G).mp hG_int
  refine ⟨hint_pull.congr_fun (fun s hs ↦ hfactor s hs) measurableSet_Ioo, ?_⟩
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hψ_deriv hψ_inj G
  rw [hψ_img] at hcov
  have heq : ∫ s in Ioo u z, f s * (b * Real.Gamma (1 - α))⁻¹ * (1 - s) ^ ((a + 1) / b) *
        (1 - ((1 - s) / (1 - u)) ^ (1 / b)) ^ (-α) / (1 - u) ^ (1 + (a + 1) / b) =
      ∫ v in Ioo w 1, G v := by
    rw [hcov]
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ (hfactor s hs).symm
  rw [heq, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hw1.le]
  exact intervalIntegral.integral_const_mul _ _

private lemma kernelSliceMaj_integrable_and_le {α a b z u : ℝ}
    (hα : α < 1) (ha : 0 ≤ a) (hb : 0 < b) (huz : u < z) (hz1 : z ≤ 1) :
    let H : ℝ → ℝ := fun s ↦
      (b * Real.Gamma (1 - α))⁻¹ * (1 - s) ^ ((a + 1) / b) *
        (1 - ((1 - s) / (1 - u)) ^ (1 / b)) ^ (-α) / (1 - u) ^ (1 + (a + 1) / b)
    IntegrableOn H (Ioo u z) ∧ ∫ s in Ioo u z, H s ≤ (Real.Gamma (2 - α))⁻¹ := by
  intro H
  obtain ⟨hint_u, heq_u⟩ :=
    integral_cov_pmeKernel (f := fun _ ↦ (1 : ℝ)) hα ha hb huz hz1 continuousOn_const
  refine ⟨hint_u.congr_fun (fun s _ ↦ by dsimp only [H]; ring) measurableSet_Ioo, ?_⟩
  simp only [one_mul] at heq_u
  have heq_u' := (setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by dsimp only [H]).trans heq_u
  rw [heq_u']
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hG1 : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
  have h1u : 0 < 1 - u := sub_pos.mpr (huz.trans_le hz1)
  let w : ℝ := ((1 - z) / (1 - u)) ^ (1 / b)
  have hw0 : 0 ≤ w := Real.rpow_nonneg (div_nonneg (sub_nonneg.mpr hz1) h1u.le) _
  have hw1 : w ≤ 1 := Real.rpow_le_one (div_nonneg (sub_nonneg.mpr hz1) h1u.le)
    ((div_le_one h1u).mpr (by linarith)) (one_div_pos.mpr hb).le
  have hmono : ∫ v in w..1, (1 - v) ^ (-α) * v ^ (a + b) ≤ ∫ v in w..1, (1 - v) ^ (-α) := by
    rw [intervalIntegral.integral_of_le hw1, intervalIntegral.integral_of_le hw1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_mono_on
      ((integrableOn_beta_weighted (C := 1) (q := a + b) hα (by linarith) hw0).congr_fun
        (fun v _ ↦ by ring) measurableSet_Ioo)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hw1).mp
        (intervalIntegrable_one_sub_rpow hα))
      measurableSet_Ioo fun v hv ↦ ?_
    exact mul_le_of_le_one_right (Real.rpow_nonneg (sub_nonneg.mpr hv.2.le) _)
      (Real.rpow_le_one (hw0.trans_lt hv.1).le hv.2.le (by linarith))
  have hpow_le : (1 - w) ^ (1 - α) ≤ 1 :=
    Real.rpow_le_one (sub_nonneg.mpr hw1) (sub_le_self 1 hw0) h1α.le
  have hGamma2 : Real.Gamma (2 - α) = (1 - α) * Real.Gamma (1 - α) := by
    rw [show (2 : ℝ) - α = (1 - α) + 1 by ring, Real.Gamma_add_one h1α.ne']
  calc (Real.Gamma (1 - α))⁻¹ * ∫ v in w..1, (1 - v) ^ (-α) * v ^ (a + b)
      ≤ (Real.Gamma (1 - α))⁻¹ * ((1 - w) ^ (1 - α) / (1 - α)) := by
        gcongr; exact hmono.trans_eq (integral_one_sub_rpow_eq hα)
    _ ≤ (Real.Gamma (1 - α))⁻¹ * (1 / (1 - α)) := by gcongr
    _ = (Real.Gamma (2 - α))⁻¹ := by rw [hGamma2]; field_simp [hG1.ne', h1α.ne']

/-- Fubini–Tonelli reduction of the Volterra integral equation: for $\alpha < 1$, $a \ge 0$,
$b > 0$, $y$ continuous on $[0, 1]$, and $z \in [0, 1]$,
$\int_0^z F(z, s) G_\alpha y(s)\,\mathrm{d}s = \int_0^z K(z, u) y(u)\,\mathrm{d}u$. -/
theorem integral_volterraFKernel_mul_gAlphaOp_eq {α a b m A B z : ℝ} {y : ℝ → ℝ}
    (hα : α < 1) (ha : 0 ≤ a) (hb : 0 < b)
    (hy : ContinuousOn y (Icc 0 1)) (hz : z ∈ Icc (0 : ℝ) 1) :
    ∫ s in (0 : ℝ)..z, volterraFKernel m A B z s * gAlphaOp α a b y s =
      ∫ u in (0 : ℝ)..z, fractionalPmeKernel α a b m A B z u * y u := by
  rcases eq_or_lt_of_le hz.1 with rfl | hz_pos
  · simp
  · obtain ⟨yext, hyext_cont, hyext_eq, M, hM_nn, hyext_le⟩ :=
      exists_continuous_bound_Icc01 y hy
    let μ : Measure ℝ := volume.restrict (Ioo 0 z)
    let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
    have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
    let F0 : ℝ × ℝ → ℝ := fun p ↦
      volterraFKernel m A B z p.1 * (b * Real.Gamma (1 - α))⁻¹ *
        (1 - p.1) ^ ((a + 1) / b) *
        (1 - ((1 - p.1) / (1 - p.2)) ^ (1 / b)) ^ (-α) *
        (yext p.2 / (1 - p.2) ^ (1 + (a + 1) / b))
    let K : ℝ × ℝ → ℝ := S.indicator F0
    have hK_meas : AEStronglyMeasurable K (μ.prod μ) := by
      refine AEStronglyMeasurable.indicator ?_ hS
      have hmF : Measurable fun p : ℝ × ℝ ↦ volterraFKernel m A B z p.1 := by
        simp_rw [volterraFKernel_def]; fun_prop
      have hm1 : Measurable fun p : ℝ × ℝ ↦ (1 - p.1) ^ ((a + 1) / b) :=
        (measurable_const.sub measurable_fst).pow_const _
      have hm2 : Measurable fun p : ℝ × ℝ ↦ (1 - ((1 - p.1) / (1 - p.2)) ^ (1 / b)) ^ (-α) :=
        (measurable_const.sub (((measurable_const.sub measurable_fst).div
          (measurable_const.sub measurable_snd)).pow_const _)).pow_const _
      have hm3 : Measurable fun p : ℝ × ℝ ↦ yext p.2 / (1 - p.2) ^ (1 + (a + 1) / b) :=
        (hyext_cont.measurable.comp measurable_snd).div
          ((measurable_const.sub measurable_snd).pow_const _)
      exact ((((hmF.mul measurable_const).mul hm1).mul hm2).mul hm3).aestronglyMeasurable
    let C : ℝ := |m + 1| * (|B| + |A + B|)
    have hC_nn : 0 ≤ C := by positivity
    have hF_bd : ∀ s ∈ Ioo 0 z, |volterraFKernel m A B z s| ≤ C := fun s hs ↦ by
      rw [volterraFKernel_def, abs_mul]
      have h1 : |B * (1 - s)| ≤ |B| := by
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hs.2.le.trans hz.2))]
        exact mul_le_of_le_one_right (abs_nonneg B) (by linarith [hs.1])
      have h2 : |(A + B) * (z - s)| ≤ |A + B| := by
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2.le)]
        exact mul_le_of_le_one_right (abs_nonneg (A + B)) (by linarith [hs.1, hz.2])
      exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h1 h2)) (abs_nonneg _)
    let H : ℝ → ℝ → ℝ := fun u s ↦
      (b * Real.Gamma (1 - α))⁻¹ * (1 - s) ^ ((a + 1) / b) *
        (1 - ((1 - s) / (1 - u)) ^ (1 / b)) ^ (-α) / (1 - u) ^ (1 + (a + 1) / b)
    have hG2 : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
    have hK_int : Integrable K (μ.prod μ) := by
      refine ⟨hK_meas, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm _ hK_meas.aemeasurable.eNorm]
      have h_slice : ∀ u ∈ Ioo 0 z,
          ∫⁻ s, ‖K (s, u)‖ₑ ∂μ ≤ ENNReal.ofReal (C * M * (Real.Gamma (2 - α))⁻¹) := by
        intro u hu
        obtain ⟨hHu_int, hHu_le⟩ := kernelSliceMaj_integrable_and_le hα ha hb hu.2 hz.2
        have hH_nn : ∀ s ∈ Ioo u z, 0 ≤ H u s := fun s hs ↦ by
          have h1s : 0 < 1 - s := sub_pos.mpr (hs.2.trans_le hz.2)
          have h1u : 0 < 1 - u := sub_pos.mpr (hu.2.trans_le hz.2)
          have hG1 : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hα)
          have hpow_lt : ((1 - s) / (1 - u)) ^ (1 / b) < 1 :=
            Real.rpow_lt_one (div_nonneg h1s.le h1u.le)
              ((div_lt_one h1u).mpr (by linarith [hs.1])) (one_div_pos.mpr hb)
          dsimp only [H]; positivity
        have hle_ae : ∀ᵐ s ∂μ, ‖K (s, u)‖ₑ ≤
            ENNReal.ofReal ((Ioo u z).indicator (fun s ↦ (C * M) * H u s) s) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          by_cases hus : u < s
          · have hmem_uz : s ∈ Ioo u z := ⟨hus, hs.2⟩
            rw [indicator_of_mem hmem_uz, show K (s, u) = F0 (s, u) from indicator_of_mem hus F0,
              Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff
                (mul_nonneg (mul_nonneg hC_nn hM_nn) (hH_nn s hmem_uz)),
              show F0 (s, u) = volterraFKernel m A B z s * yext u * H u s by
                dsimp only [F0, H]; ring,
              abs_mul, abs_mul, abs_of_nonneg (hH_nn s hmem_uz)]
            have hy_bd : |yext u| ≤ M := by simpa [Real.norm_eq_abs] using hyext_le u
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul (hF_bd s hs) hy_bd (abs_nonneg _) hC_nn) (hH_nn s hmem_uz)
          · rw [indicator_of_notMem (fun (h : s ∈ Ioo u z) ↦ hus h.1),
              show K (s, u) = 0 from indicator_of_notMem hus F0]
            simp
        have hCMH_int : Integrable ((Ioo u z).indicator (fun s ↦ (C * M) * H u s)) μ := by
          rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
            Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hu.1.le)]
          exact hHu_int.const_mul (C * M)
        have hCMH_nn : 0 ≤ᵐ[μ] (Ioo u z).indicator (fun s ↦ (C * M) * H u s) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s _
          by_cases hmem : s ∈ Ioo u z
          · rw [indicator_of_mem hmem]; exact mul_nonneg (mul_nonneg hC_nn hM_nn) (hH_nn s hmem)
          · rw [indicator_of_notMem hmem]; exact le_rfl
        calc ∫⁻ s, ‖K (s, u)‖ₑ ∂μ
            ≤ ∫⁻ s, ENNReal.ofReal ((Ioo u z).indicator (fun s ↦ (C * M) * H u s) s) ∂μ :=
              lintegral_mono_ae hle_ae
          _ = ENNReal.ofReal (∫ s, (Ioo u z).indicator (fun s ↦ (C * M) * H u s) s ∂μ) :=
              (ofReal_integral_eq_lintegral_ofReal hCMH_int hCMH_nn).symm
          _ = ENNReal.ofReal ((C * M) * ∫ s in Ioo u z, H u s) := by
              rw [integral_indicator measurableSet_Ioo]
              dsimp only [μ]
              rw [Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hu.1.le),
                integral_const_mul]
          _ ≤ ENNReal.ofReal (C * M * (Real.Gamma (2 - α))⁻¹) := by gcongr
      have h_outer : ∫⁻ u, ∫⁻ s, ‖K (s, u)‖ₑ ∂μ ∂μ ≤
          ENNReal.ofReal (C * M * (Real.Gamma (2 - α))⁻¹) * μ univ := by
        calc ∫⁻ u, ∫⁻ s, ‖K (s, u)‖ₑ ∂μ ∂μ
            ≤ ∫⁻ (_ : ℝ), ENNReal.ofReal (C * M * (Real.Gamma (2 - α))⁻¹) ∂μ := by
              refine lintegral_mono_ae ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
              exact h_slice u hu
          _ = ENNReal.ofReal (C * M * (Real.Gamma (2 - α))⁻¹) * μ univ := lintegral_const _
      have hμ_top : μ univ < ⊤ := by
        dsimp only [μ]
        rw [Measure.restrict_apply_univ, Real.volume_Ioo]
        exact ENNReal.ofReal_lt_top
      exact h_outer.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμ_top)
    have hlhs : ∫ s in (0 : ℝ)..z, volterraFKernel m A B z s * gAlphaOp α a b y s =
        ∫ s, ∫ u, K (s, u) ∂μ ∂μ := by
      rw [intervalIntegral.integral_of_le hz_pos.le, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hs1 : s < 1 := hs.2.trans_le hz.2
      rw [gAlphaOp_eq_shifted hb hs.1.le hs1, intervalIntegral.integral_of_le hs.1.le,
        integral_Ioc_eq_integral_Ioo]
      have hpull : volterraFKernel m A B z s * ((b * Real.Gamma (1 - α))⁻¹ *
            (1 - s) ^ ((a + 1) / b) * ∫ u in Ioo 0 s,
              (1 - ((1 - s) / (1 - u)) ^ (1 / b)) ^ (-α) *
                (y u / (1 - u) ^ (1 + (a + 1) / b))) =
          ∫ u in Ioo 0 s, F0 (s, u) := by
        rw [← mul_assoc, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
        dsimp only [F0]; rw [hyext_eq ⟨hu.1.le, hu.2.le.trans hs1.le⟩]; ring
      rw [hpull]
      dsimp only [μ]
      rw [← Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hs.2.le),
        ← integral_indicator measurableSet_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      by_cases hus : u < s
      · rw [indicator_of_mem (⟨hu.1, hus⟩ : u ∈ Ioo 0 s)]
        exact (indicator_of_mem hus F0).symm
      · rw [indicator_of_notMem (fun (h : u ∈ Ioo 0 s) ↦ hus h.2)]
        exact (indicator_of_notMem hus F0).symm
    have hrhs : ∫ u, ∫ s, K (s, u) ∂μ ∂μ =
        ∫ u in (0 : ℝ)..z, fractionalPmeKernel α a b m A B z u * y u := by
      rw [intervalIntegral.integral_of_le hz_pos.le, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      have hu_mem : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2.le.trans hz.2⟩
      have hslice_eq : ∫ s in Ioo 0 z, K (s, u) =
          ∫ s in Ioo u z, (volterraFKernel m A B z s * (b * Real.Gamma (1 - α))⁻¹ *
            (1 - s) ^ ((a + 1) / b) * (1 - ((1 - s) / (1 - u)) ^ (1 / b)) ^ (-α) /
              (1 - u) ^ (1 + (a + 1) / b)) * y u := by
        conv_rhs =>
          rw [← Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hu.1.le),
            ← integral_indicator measurableSet_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        by_cases hus : u < s
        · rw [indicator_of_mem (⟨hus, hs.2⟩ : s ∈ Ioo u z)]; dsimp only [K]
          rw [indicator_of_mem hus]; dsimp only [F0]; rw [hyext_eq hu_mem]; ring
        · rw [indicator_of_notMem (fun (h : s ∈ Ioo u z) ↦ hus h.1)]; dsimp only [K]
          rw [indicator_of_notMem hus F0]
      have hF_cont : ContinuousOn (volterraFKernel m A B z) (Icc u z) := by
        change ContinuousOn (fun s ↦ volterraFKernel m A B z s) (Icc u z)
        simp_rw [volterraFKernel_def]; fun_prop
      obtain ⟨_, hcov⟩ := integral_cov_pmeKernel hα ha hb hu.2 hz.2 hF_cont
      rw [hslice_eq, integral_mul_const, hcov, ← fractionalPmeKernel_eq_of_lt hu.2 hz.2]
    rw [hlhs, ← integral_prod _ hK_int, integral_prod_symm _ hK_int, hrhs]

/-! ### Incomplete Beta Representation (Section 4.3) -/

private lemma intervalIntegrable_one_sub_rpow_mul_rpow {α q w : ℝ}
    (hα : α < 1) (hq : -1 < q) (hw : w ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun s : ℝ ↦ (1 - s) ^ (-α) * s ^ q) volume w 1 := by
  have h1w : 1 - w ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hw.2, sub_le_self 1 hw.1⟩
  have h0 := (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (a := 1 - α) (b := q + 1)
    (sub_pos.mpr hα) (by linarith) ⟨le_rfl, zero_le_one⟩ h1w).comp_sub_left 1
  rw [sub_sub_cancel, sub_zero] at h0
  refine h0.symm.congr fun s _ ↦ ?_
  simp [show (1 - α) - 1 = -α by ring]

private lemma integral_one_sub_rpow_mul_rpow_eq_incompleteBeta {α q w : ℝ}
    (hα : α < 1) (hq : -1 < q) (hw : w ∈ Icc (0 : ℝ) 1) :
    ∫ s in w..1, (1 - s) ^ (-α) * s ^ q = Real.incompleteBeta (1 - α) (q + 1) (1 - w) := by
  have h1w : 1 - w ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hw.2, sub_le_self 1 hw.1⟩
  rw [Real.incompleteBeta_eq_intervalIntegral (sub_pos.mpr hα) (by linarith) h1w]
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun t : ℝ ↦ t ^ ((1 - α) - 1) * (1 - t) ^ ((q + 1) - 1)) 1 (a := w) (b := 1)
  rw [sub_self] at hcomp
  rw [← hcomp]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp [show (1 - α) - 1 = -α by ring]

/-- Exact incomplete-beta representation of `fractionalPmeKernel`: for $\alpha < 1$,
$a \ge 0$, $b > 0$, and $u < z \le 1$ with $w = \bigl((1 - z)/(1 - u)\bigr)^{1/b}$,
$K(z, u) = \frac{m + 1}{\Gamma(1 - \alpha)}\bigl[B(1 - u)\beta(1 - \alpha, a + 2b + 1, 1 - w) +
(A + B)\bigl((1 - u)\beta(1 - \alpha, a + 2b + 1, 1 - w) -
(1 - z)\beta(1 - \alpha, a + b + 1, 1 - w)\bigr)\bigr]$. -/
theorem fractionalPmeKernel_eq_incompleteBeta {α a b m A B z u : ℝ}
    (hα : α < 1) (ha : 0 ≤ a) (hb : 0 < b) (huz : u < z) (hz1 : z ≤ 1) :
    let w : ℝ := ((1 - z) / (1 - u)) ^ (1 / b)
    fractionalPmeKernel α a b m A B z u =
      (m + 1) / Real.Gamma (1 - α) *
        (B * (1 - u) * Real.incompleteBeta (1 - α) (a + 2 * b + 1) (1 - w) +
          (A + B) *
            ((1 - u) * Real.incompleteBeta (1 - α) (a + 2 * b + 1) (1 - w) -
              (1 - z) * Real.incompleteBeta (1 - α) (a + b + 1) (1 - w))) := by
  intro w
  have h1u : 0 < 1 - u := sub_pos.mpr (huz.trans_le hz1)
  have hw0 : 0 ≤ w := Real.rpow_nonneg (div_nonneg (sub_nonneg.mpr hz1) h1u.le) _
  have hw1 : w ≤ 1 := Real.rpow_le_one (div_nonneg (sub_nonneg.mpr hz1) h1u.le)
    ((div_le_one h1u).mpr (by linarith)) (one_div_pos.mpr hb).le
  have hI1 := intervalIntegrable_one_sub_rpow_mul_rpow hα (by linarith : -1 < a + b) ⟨hw0, hw1⟩
  have hI2 := intervalIntegrable_one_sub_rpow_mul_rpow hα (by linarith : -1 < a + 2 * b) ⟨hw0, hw1⟩
  have hcongr : ∫ s in w..1,
        volterraFKernel m A B z (1 - s ^ b * (1 - u)) * (1 - s) ^ (-α) * s ^ (a + b) =
      ∫ s in w..1, (m + 1) *
        ((B * (1 - u) + (A + B) * (1 - u)) * ((1 - s) ^ (-α) * s ^ (a + 2 * b)) -
          (A + B) * (1 - z) * ((1 - s) ^ (-α) * s ^ (a + b))) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hw1] at hs
    have hsb_mul : s ^ b * s ^ (a + b) = s ^ (a + 2 * b) := by
      rcases eq_or_lt_of_le (hw0.trans hs.1) with rfl | hs_pos
      · simp [Real.zero_rpow hb.ne', Real.zero_rpow (by linarith : a + b ≠ 0),
          Real.zero_rpow (by linarith : a + 2 * b ≠ 0)]
      · rw [← Real.rpow_add hs_pos]; congr 1; ring
    rw [volterraFKernel_def, sub_sub_cancel]
    calc (m + 1) * (B * (s ^ b * (1 - u)) + (A + B) * (z - (1 - s ^ b * (1 - u)))) *
          (1 - s) ^ (-α) * s ^ (a + b)
        = (m + 1) * ((B * (1 - u) + (A + B) * (1 - u)) * ((1 - s) ^ (-α) * (s ^ b * s ^ (a + b))) -
            (A + B) * (1 - z) * ((1 - s) ^ (-α) * s ^ (a + b))) := by ring
      _ = (m + 1) * ((B * (1 - u) + (A + B) * (1 - u)) * ((1 - s) ^ (-α) * s ^ (a + 2 * b)) -
            (A + B) * (1 - z) * ((1 - s) ^ (-α) * s ^ (a + b))) := by rw [hsb_mul]
  rw [fractionalPmeKernel_eq_of_lt huz hz1, hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hI2.const_mul _) (hI1.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_one_sub_rpow_mul_rpow_eq_incompleteBeta hα (by linarith : -1 < a + b)
      ⟨hw0, hw1⟩,
    integral_one_sub_rpow_mul_rpow_eq_incompleteBeta hα (by linarith : -1 < a + 2 * b)
      ⟨hw0, hw1⟩]
  ring

/-! ### Two-Sided Kernel Bounds and Dirichlet Specialization -/

/-- Global uniform upper-bound constant $K_+^{\mathrm{unif}} =
\frac{(m + 1)(A + 2B)\max(1, b^{-1})^{1 - \alpha}}{\Gamma(2 - \alpha)}$ on $[0, 1]^2$. -/
noncomputable def pmeKernelUpperUnif (α b m A B : ℝ) : ℝ :=
  (m + 1) * (A + 2 * B) * (max 1 b⁻¹) ^ (1 - α) / Real.Gamma (2 - α)

/-- Definitional unfolding of `pmeKernelUpperUnif`. -/
lemma pmeKernelUpperUnif_def (α b m A B : ℝ) :
    pmeKernelUpperUnif α b m A B =
      (m + 1) * (A + 2 * B) * (max 1 b⁻¹) ^ (1 - α) / Real.Gamma (2 - α) :=
  rfl

/-- Strict positivity of `pmeKernelUpperUnif` when $\alpha < 1$, $m > 0$, and $A + 2B > 0$. -/
theorem pmeKernelUpperUnif_pos {α b m A B : ℝ}
    (hα : α < 1) (hm : 0 < m) (hAB : 0 < A + 2 * B) :
    0 < pmeKernelUpperUnif α b m A B := by
  have hG2 : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hmax : 0 < max (1 : ℝ) b⁻¹ := lt_of_lt_of_le zero_lt_one (le_max_left 1 b⁻¹)
  rw [pmeKernelUpperUnif_def]; positivity

private lemma one_sub_rpow_le_of_mem_Icc {t r : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hr : 0 < r) :
    1 - t ^ r ≤ max 1 r * (1 - t) := by
  rcases le_or_gt r 1 with hr1 | hr1
  · have htr : t ≤ t ^ r := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' ht0 ht1 hr.le hr1
    exact (sub_le_sub_left htr 1).trans
      (le_mul_of_one_le_left (sub_nonneg.mpr ht1) (le_max_left 1 r))
  · rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · rw [Real.zero_rpow hr.ne']; linarith [le_max_right (1 : ℝ) r]
    · let f : ℝ → ℝ := fun s ↦ s ^ r - (1 - r * (1 - s))
      have hf_anti : AntitoneOn f (Icc t 1) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc t 1) (by
          refine (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hr.le).sub ?_
          fun_prop) ?_ ?_
        · intro s hs; rw [interior_Icc] at hs
          exact ((Real.hasDerivAt_rpow_const (p := r) (Or.inl (ht_pos.trans hs.1).ne')).sub
            ((hasDerivAt_const s 1).sub (((hasDerivAt_const s 1).sub
              (hasDerivAt_id s)).const_mul r))).differentiableAt.differentiableWithinAt
        · intro s hs; rw [interior_Icc] at hs
          have hs0 : 0 < s := ht_pos.trans hs.1
          have h1 := Real.hasDerivAt_rpow_const (p := r) (Or.inl hs0.ne')
          have h2 : HasDerivAt (fun s : ℝ ↦ 1 - r * (1 - s)) r s :=
            ((hasDerivAt_const s 1).sub (((hasDerivAt_const s 1).sub
              (hasDerivAt_id s)).const_mul r)).congr_deriv (by ring)
          have hd : HasDerivAt f (r * s ^ (r - 1) - r) s := h1.sub h2
          rw [hd.deriv]
          have hsr : s ^ (r - 1) ≤ 1 := Real.rpow_le_one hs0.le hs.2.le (by linarith)
          nlinarith
      have hft := hf_anti ⟨le_rfl, ht1⟩ ⟨ht1, le_rfl⟩ ht1
      dsimp only [f] at hft; simp only [Real.one_rpow, sub_self, mul_zero, sub_zero] at hft
      exact (by linarith : 1 - t ^ r ≤ r * (1 - t)).trans
        (mul_le_mul_of_nonneg_right (le_max_right 1 r) (sub_nonneg.mpr ht1))

/-- Uniform global upper bound $K(z, u) \le K_+^{\mathrm{unif}} (z - u)^{1 - \alpha}$ for
$0 \le \alpha < 1$, $a \ge 0$, $b > 0$, $m > 0$, $A, B \ge 0$, and $0 \le u \le z \le 1$. -/
theorem fractionalPmeKernel_le_unif {α a b m A B z u : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a) (hb : 0 < b)
    (hm : 0 < m) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu0 : 0 ≤ u) (huz : u ≤ z) (hz1 : z ≤ 1) :
    fractionalPmeKernel α a b m A B z u ≤
      pmeKernelUpperUnif α b m A B * (z - u) ^ (1 - α) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hG2 : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  rcases eq_or_lt_of_le huz with rfl | huz'
  · rw [fractionalPmeKernel_eq_zero_of_le le_rfl, sub_self, Real.zero_rpow h1α.ne', mul_zero]
  · have h1u : 0 < 1 - u := sub_pos.mpr (huz'.trans_le hz1)
    have hr0 : 0 ≤ (1 - z) / (1 - u) := div_nonneg (sub_nonneg.mpr hz1) h1u.le
    have hr1 : (1 - z) / (1 - u) ≤ 1 := (div_le_one h1u).mpr (by linarith)
    have h1w : 1 - ((1 - z) / (1 - u)) ^ (1 / b) ≤ max 1 b⁻¹ * ((z - u) / (1 - u)) := by
      have h := one_sub_rpow_le_of_mem_Icc hr0 hr1 (one_div_pos.mpr hb)
      rw [show 1 - (1 - z) / (1 - u) = (z - u) / (1 - u) by field_simp [h1u.ne']; ring] at h
      simpa only [one_div] using h
    have hw_nn : 0 ≤ 1 - ((1 - z) / (1 - u)) ^ (1 / b) :=
      sub_nonneg.mpr (Real.rpow_le_one hr0 hr1 (one_div_pos.mpr hb).le)
    have hpow_le : (1 - ((1 - z) / (1 - u)) ^ (1 / b)) ^ (1 - α) ≤
        (max 1 b⁻¹) ^ (1 - α) * ((z - u) ^ (1 - α) / (1 - u) ^ (1 - α)) := by
      have hmax0 : 0 ≤ max (1 : ℝ) b⁻¹ := zero_le_one.trans (le_max_left 1 b⁻¹)
      have h := Real.rpow_le_rpow hw_nn h1w h1α.le
      rwa [Real.mul_rpow hmax0 (div_nonneg (sub_nonneg.mpr huz'.le) h1u.le),
        Real.div_rpow (sub_nonneg.mpr huz'.le) h1u.le] at h
    have h1u_alpha : (1 - u) * ((z - u) ^ (1 - α) / (1 - u) ^ (1 - α)) ≤ (z - u) ^ (1 - α) := by
      have hpow_eq : (1 - u) / (1 - u) ^ (1 - α) = (1 - u) ^ α := by
        rw [div_eq_mul_inv, ← Real.rpow_neg h1u.le]
        calc (1 - u) * (1 - u) ^ (-(1 - α))
            = (1 - u) ^ (1 : ℝ) * (1 - u) ^ (-(1 - α)) := by rw [Real.rpow_one]
          _ = (1 - u) ^ α := by rw [← Real.rpow_add h1u]; congr 1; ring
      have h1u_le_one : (1 - u) ^ α ≤ 1 := Real.rpow_le_one h1u.le (by linarith) hα0
      calc (1 - u) * ((z - u) ^ (1 - α) / (1 - u) ^ (1 - α))
          = ((1 - u) / (1 - u) ^ (1 - α)) * (z - u) ^ (1 - α) := by ring
        _ = (1 - u) ^ α * (z - u) ^ (1 - α) := by rw [hpow_eq]
        _ ≤ 1 * (z - u) ^ (1 - α) :=
            mul_le_mul_of_nonneg_right h1u_le_one (Real.rpow_nonneg (sub_nonneg.mpr huz'.le) _)
        _ = (z - u) ^ (1 - α) := one_mul _
    calc fractionalPmeKernel α a b m A B z u
        ≤ ((m + 1) * (A + 2 * B) / Real.Gamma (2 - α)) * (1 - u) *
            (1 - ((1 - z) / (1 - u)) ^ (1 / b)) ^ (1 - α) :=
          fractionalPmeKernel_le_mul_one_sub_rpow hα1 ha hb hm hA hB huz' hz1
      _ ≤ ((m + 1) * (A + 2 * B) / Real.Gamma (2 - α)) * (1 - u) *
            ((max 1 b⁻¹) ^ (1 - α) * ((z - u) ^ (1 - α) / (1 - u) ^ (1 - α))) := by gcongr
      _ = ((m + 1) * (A + 2 * B) * (max 1 b⁻¹) ^ (1 - α) / Real.Gamma (2 - α)) *
            ((1 - u) * ((z - u) ^ (1 - α) / (1 - u) ^ (1 - α))) := by ring
      _ ≤ pmeKernelUpperUnif α b m A B * (z - u) ^ (1 - α) := by
          rw [pmeKernelUpperUnif_def]; gcongr

/-- Localized upper-bound constant on $[0, X]$:
$K_+ = \frac{m + 1}{\Gamma(2 - \alpha)} (A + 2B) \left(\frac{1}{b(1 - X)}\right)^{1 - \alpha}$. -/
noncomputable def pmeKernelUpperPaper (α b m A B X : ℝ) : ℝ :=
  (m + 1) / Real.Gamma (2 - α) * (A + 2 * B) * ((1 / b) / (1 - X)) ^ (1 - α)

/-- Definitional unfolding of `pmeKernelUpperPaper`. -/
lemma pmeKernelUpperPaper_def (α b m A B X : ℝ) :
    pmeKernelUpperPaper α b m A B X =
      (m + 1) / Real.Gamma (2 - α) * (A + 2 * B) * ((1 / b) / (1 - X)) ^ (1 - α) :=
  rfl

/-- Localized upper kernel bound on $[0, X]$: for $\alpha < 1$, $a \ge 0$, $0 < b \le 1$,
$m > 0$, $A, B \ge 0$, and $0 \le u \le z \le X < 1$,
$K(z, u) \le K_+ (z - u)^{1 - \alpha}$. -/
theorem fractionalPmeKernel_le_paper {α a b m A B X z u : ℝ}
    (hα : α < 1) (ha : 0 ≤ a) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hm : 0 < m) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hX1 : X < 1) (hu0 : 0 ≤ u) (huz : u ≤ z) (hzX : z ≤ X) :
    fractionalPmeKernel α a b m A B z u ≤
      pmeKernelUpperPaper α b m A B X * (z - u) ^ (1 - α) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hG2 : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have h1X : 0 < 1 - X := sub_pos.mpr hX1
  rcases eq_or_lt_of_le huz with rfl | huz'
  · rw [fractionalPmeKernel_eq_zero_of_le le_rfl, sub_self, Real.zero_rpow h1α.ne', mul_zero]
  · have hz1 : z ≤ 1 := hzX.trans hX1.le
    have h1u : 0 < 1 - u := sub_pos.mpr (huz'.trans_le hz1)
    have h1u_le : 1 - u ≤ 1 := by linarith
    have hr0 : 0 ≤ (1 - z) / (1 - u) := div_nonneg (sub_nonneg.mpr hz1) h1u.le
    have hr1 : (1 - z) / (1 - u) ≤ 1 := (div_le_one h1u).mpr (by linarith)
    have h1b_ge : 1 ≤ b⁻¹ := by simpa [one_div] using (one_le_div hb0).mpr hb1
    have h1w : 1 - ((1 - z) / (1 - u)) ^ (1 / b) ≤ (1 / b) / (1 - X) * (z - u) := by
      have h := one_sub_rpow_le_of_mem_Icc hr0 hr1 (one_div_pos.mpr hb0)
      rw [one_div, max_eq_right h1b_ge,
        show 1 - (1 - z) / (1 - u) = (z - u) / (1 - u) by field_simp [h1u.ne']; ring] at h
      have hdiv : (z - u) / (1 - u) ≤ (z - u) / (1 - X) :=
        div_le_div_of_nonneg_left (sub_nonneg.mpr huz'.le) h1X (by linarith)
      calc 1 - ((1 - z) / (1 - u)) ^ (1 / b) ≤ b⁻¹ * ((z - u) / (1 - u)) := by
            simpa only [one_div] using h
        _ ≤ b⁻¹ * ((z - u) / (1 - X)) := mul_le_mul_of_nonneg_left hdiv (inv_nonneg.mpr hb0.le)
        _ = (1 / b) / (1 - X) * (z - u) := by rw [one_div]; ring
    have hw_nn : 0 ≤ 1 - ((1 - z) / (1 - u)) ^ (1 / b) :=
      sub_nonneg.mpr (Real.rpow_le_one hr0 hr1 (one_div_pos.mpr hb0).le)
    have hpow_le : (1 - ((1 - z) / (1 - u)) ^ (1 / b)) ^ (1 - α) ≤
        ((1 / b) / (1 - X)) ^ (1 - α) * (z - u) ^ (1 - α) := by
      have h := Real.rpow_le_rpow hw_nn h1w h1α.le
      rwa [Real.mul_rpow (div_nonneg (one_div_nonneg.mpr hb0.le) h1X.le)
        (sub_nonneg.mpr huz'.le)] at h
    calc fractionalPmeKernel α a b m A B z u
        ≤ ((m + 1) * (A + 2 * B) / Real.Gamma (2 - α)) * (1 - u) *
            (1 - ((1 - z) / (1 - u)) ^ (1 / b)) ^ (1 - α) :=
          fractionalPmeKernel_le_mul_one_sub_rpow hα ha hb0 hm hA hB huz' hz1
      _ ≤ ((m + 1) * (A + 2 * B) / Real.Gamma (2 - α)) * 1 *
            (((1 / b) / (1 - X)) ^ (1 - α) * (z - u) ^ (1 - α)) := by gcongr
      _ = pmeKernelUpperPaper α b m A B X * (z - u) ^ (1 - α) := by
          rw [pmeKernelUpperPaper_def]; ring

/-- Localized lower-bound constant on $[0, X]$:
$K_- = \frac{m + 1}{\Gamma(2 - \alpha)} B (1 - X)^{a/b + 2}$. -/
noncomputable def pmeKernelLowerPaper (α a b m B X : ℝ) : ℝ :=
  (m + 1) / Real.Gamma (2 - α) * B * (1 - X) ^ (a / b + 2)

/-- Definitional unfolding of `pmeKernelLowerPaper`. -/
lemma pmeKernelLowerPaper_def (α a b m B X : ℝ) :
    pmeKernelLowerPaper α a b m B X =
      (m + 1) / Real.Gamma (2 - α) * B * (1 - X) ^ (a / b + 2) :=
  rfl

/-- Strict positivity of `pmeKernelLowerPaper` when $\alpha < 1$, $m > 0$, $B > 0$, and $X < 1$. -/
theorem pmeKernelLowerPaper_pos {α a b m B X : ℝ}
    (hα : α < 1) (hm : 0 < m) (hB : 0 < B) (hX1 : X < 1) :
    0 < pmeKernelLowerPaper α a b m B X := by
  have hG2 : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have h1X : 0 < 1 - X := sub_pos.mpr hX1
  rw [pmeKernelLowerPaper_def]; positivity

/-- Localized lower kernel bound on $[0, X]$: for $\alpha < 1$, $a \ge 0$,
$0 < b \le 1$, $m > 0$, $A, B \ge 0$, and $0 \le u \le z \le X < 1$,
$K_- (z - u)^{1 - \alpha} \le K(z, u)$. -/
theorem fractionalPmeKernel_ge_paper {α a b m A B X z u : ℝ}
    (hα : α < 1) (ha : 0 ≤ a) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hm : 0 < m) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hX1 : X < 1) (hu0 : 0 ≤ u) (huz : u ≤ z) (hzX : z ≤ X) :
    pmeKernelLowerPaper α a b m B X * (z - u) ^ (1 - α) ≤
      fractionalPmeKernel α a b m A B z u := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hG1 : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
  have hG2 : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have h1X : 0 < 1 - X := sub_pos.mpr hX1
  rcases eq_or_lt_of_le huz with rfl | huz'
  · rw [fractionalPmeKernel_eq_zero_of_le le_rfl, sub_self, Real.zero_rpow h1α.ne', mul_zero]
  · have hz1 : z ≤ 1 := hzX.trans hX1.le
    have h1u : 0 < 1 - u := sub_pos.mpr (huz'.trans_le hz1)
    have h1z : 0 < 1 - z := sub_pos.mpr (hzX.trans_lt hX1)
    let w : ℝ := ((1 - z) / (1 - u)) ^ (1 / b)
    have hr0 : 0 < (1 - z) / (1 - u) := div_pos h1z h1u
    have hr1 : (1 - z) / (1 - u) ≤ 1 := (div_le_one h1u).mpr (by linarith)
    have hw0 : 0 ≤ w := Real.rpow_nonneg hr0.le _
    have hw1 : w ≤ 1 := Real.rpow_le_one hr0.le hr1 (one_div_pos.mpr hb0).le
    have hint_rhs := integrableOn_fractionalPmeKernel_integrand hα ha hb0 hm hA hB huz' hz1
    have hint_lhs : IntegrableOn
        (fun s : ℝ ↦ ((m + 1) * B * (1 - X) * w ^ (a + b)) * (1 - s) ^ (-α)) (Ioo w 1) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hw1).mp
        ((intervalIntegrable_one_sub_rpow hα).const_mul _)
    have hmono : (∫ s in w..1, ((m + 1) * B * (1 - X) * w ^ (a + b)) * (1 - s) ^ (-α)) ≤
        ∫ s in w..1,
          volterraFKernel m A B z (1 - s ^ b * (1 - u)) * (1 - s) ^ (-α) * s ^ (a + b) := by
      rw [intervalIntegral.integral_of_le hw1, intervalIntegral.integral_of_le hw1,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioo fun s hs ↦ ?_
      have htz : 1 - s ^ b * (1 - u) ≤ z := by
        have hdiv := div_le_rpow_of_lower_le hb0 (huz'.trans_le hz1) hz1 hs.1.le
        linarith [(div_le_iff₀ h1u).mp hdiv]
      have hF_nn := volterraFKernel_nonneg hm hA hB htz hz1
      have hF_ge := volterraFKernel_ge hm hA hB htz hzX
      have h1s_nn : 0 ≤ (1 - s) ^ (-α) := Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _
      have hsab : w ^ (a + b) ≤ s ^ (a + b) := Real.rpow_le_rpow hw0 hs.1.le (by linarith)
      calc ((m + 1) * B * (1 - X) * w ^ (a + b)) * (1 - s) ^ (-α)
          = ((m + 1) * B * (1 - X)) * (1 - s) ^ (-α) * w ^ (a + b) := by ring
        _ ≤ volterraFKernel m A B z (1 - s ^ b * (1 - u)) * (1 - s) ^ (-α) * s ^ (a + b) := by
            gcongr
    have hw_ab : w ^ (a + b) = ((1 - z) / (1 - u)) ^ (a / b + 1) := by
      dsimp only [w]; rw [← Real.rpow_mul hr0.le]; congr 1; field_simp [hb0.ne']
    have h1w_ge : (z - u) / (1 - u) ≤ 1 - w := by
      have hpow_le : w ≤ (1 - z) / (1 - u) := by
        simpa [w, Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge' hr0.le hr1 one_pos.le ((one_le_div hb0).mpr hb1)
      have hsub : 1 - (1 - z) / (1 - u) = (z - u) / (1 - u) := by
        field_simp [h1u.ne']; ring
      linarith
    have h1w_pow : ((z - u) / (1 - u)) ^ (1 - α) ≤ (1 - w) ^ (1 - α) :=
      Real.rpow_le_rpow (div_nonneg (sub_nonneg.mpr huz'.le) h1u.le) h1w_ge h1α.le
    have h_ratio_pow : (1 - X) ^ (a / b + 2) ≤
        (1 - X) * ((1 - z) / (1 - u)) ^ (a / b + 1) / (1 - u) ^ (1 - α) := by
      have hnum : (1 - X) ^ (a / b + 2) ≤ (1 - X) * (1 - z) ^ (a / b + 1) := by
        rw [show a / b + 2 = 1 + (a / b + 1) by ring, Real.rpow_add h1X, Real.rpow_one]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow h1X.le (by linarith) (by positivity)) h1X.le
      have hden : (1 - u) ^ (a / b + 2 - α) ≤ 1 :=
        Real.rpow_le_one h1u.le (by linarith)
          (by linarith [div_nonneg ha hb0.le] : 0 ≤ a / b + 2 - α)
      have hden_eq : (1 - u) ^ (a / b + 1) * (1 - u) ^ (1 - α) = (1 - u) ^ (a / b + 2 - α) := by
        rw [← Real.rpow_add h1u]; congr 1; ring
      rw [Real.div_rpow h1z.le h1u.le, mul_div_assoc', div_div, hden_eq]
      calc (1 - X) ^ (a / b + 2) ≤ (1 - X) * (1 - z) ^ (a / b + 1) / 1 := by simpa using hnum
        _ ≤ (1 - X) * (1 - z) ^ (a / b + 1) / (1 - u) ^ (a / b + 2 - α) :=
            div_le_div_of_nonneg_left
              (mul_nonneg h1X.le (Real.rpow_nonneg h1z.le _)) (Real.rpow_pos_of_pos h1u _) hden
    have hGamma2 : Real.Gamma (2 - α) = (1 - α) * Real.Gamma (1 - α) := by
      rw [show (2 : ℝ) - α = (1 - α) + 1 by ring, Real.Gamma_add_one h1α.ne']
    rw [fractionalPmeKernel_eq_of_lt huz' hz1, pmeKernelLowerPaper_def]
    calc (m + 1) / Real.Gamma (2 - α) * B * (1 - X) ^ (a / b + 2) * (z - u) ^ (1 - α)
        ≤ (m + 1) / Real.Gamma (2 - α) * B *
            ((1 - X) * ((1 - z) / (1 - u)) ^ (a / b + 1) / (1 - u) ^ (1 - α)) *
            (z - u) ^ (1 - α) := by gcongr
      _ = (Real.Gamma (1 - α))⁻¹ * (((m + 1) * B * (1 - X) * w ^ (a + b)) *
            (((z - u) / (1 - u)) ^ (1 - α) / (1 - α))) := by
          rw [hw_ab, Real.div_rpow (sub_nonneg.mpr huz'.le) h1u.le (1 - α), hGamma2]
          field_simp [hG1.ne', h1α.ne']
      _ ≤ (Real.Gamma (1 - α))⁻¹ *
            (((m + 1) * B * (1 - X) * w ^ (a + b)) * ((1 - w) ^ (1 - α) / (1 - α))) := by
          gcongr
      _ ≤ (Real.Gamma (1 - α))⁻¹ * ∫ s in w..1,
            volterraFKernel m A B z (1 - s ^ b * (1 - u)) * (1 - s) ^ (-α) * s ^ (a + b) := by
          rw [← integral_one_sub_rpow_eq hα, ← intervalIntegral.integral_const_mul]
          exact mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hG1.le)

/-- Uniform strict positive lower bound on `fractionalPmeKernel` over the tail rectangle
$[1/2, 1] \times [0, 1/4]$ for $\alpha < 1$, $a \ge 0$, $b > 0$, $m > 0$, $A \ge 0$, and $B > 0$. -/
theorem exists_pos_lower_fractionalPmeKernel_tail {α a b m A B : ℝ}
    (hα : α < 1) (ha : 0 ≤ a) (hb : 0 < b) (hm : 0 < m) (hA : 0 ≤ A) (hB : 0 < B) :
    ∃ c > 0, ∀ z ∈ Icc (1 / 2 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) (1 / 4),
      c ≤ fractionalPmeKernel α a b m A B z u := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hG1 : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
  let s₀ : ℝ := (2 / 3 : ℝ) ^ (1 / b)
  have hs₀0 : 0 < s₀ := Real.rpow_pos_of_pos (by norm_num) _
  have hs₀1 : s₀ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (one_div_pos.mpr hb)
  let c : ℝ := (Real.Gamma (1 - α))⁻¹ * ((m + 1) * B / 2 * s₀ ^ (a + b)) *
    ((1 - s₀) ^ (1 - α) / (1 - α))
  refine ⟨c, by positivity, fun z hz u hu ↦ ?_⟩
  have huz : u < z := lt_of_le_of_lt hu.2 (lt_of_lt_of_le (by norm_num) hz.1)
  have h1u : 0 < 1 - u := sub_pos.mpr (huz.trans_le hz.2)
  let w : ℝ := ((1 - z) / (1 - u)) ^ (1 / b)
  have hw0 : 0 ≤ w := Real.rpow_nonneg (div_nonneg (sub_nonneg.mpr hz.2) h1u.le) _
  have hr_le : (1 - z) / (1 - u) ≤ 2 / 3 :=
    (div_le_div₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by linarith [hz.1])
      (by norm_num : (0 : ℝ) < 3 / 4) (by linarith [hu.2])).trans_eq (by norm_num)
  have hw_le : w ≤ s₀ := Real.rpow_le_rpow (div_nonneg (sub_nonneg.mpr hz.2) h1u.le)
    hr_le (one_div_pos.mpr hb).le
  have hint_all := integrableOn_fractionalPmeKernel_integrand hα ha hb hm hA hB.le huz hz.2
  have h_sub_mono : (∫ s in s₀..1, ((m + 1) * B / 2 * s₀ ^ (a + b)) * (1 - s) ^ (-α)) ≤
      ∫ s in s₀..1,
        volterraFKernel m A B z (1 - s ^ b * (1 - u)) * (1 - s) ^ (-α) * s ^ (a + b) := by
    rw [intervalIntegral.integral_of_le hs₀1.le, intervalIntegral.integral_of_le hs₀1.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_mono_on
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hs₀1.le).mp
        ((intervalIntegrable_one_sub_rpow hα).const_mul _))
      (hint_all.mono_set (Ioo_subset_Ioo_left hw_le)) measurableSet_Ioo fun s hs ↦ ?_
    have hsb_gt : 2 / 3 < s ^ b := by
      have h1 := Real.rpow_lt_rpow hs₀0.le hs.1 hb
      dsimp only [s₀] at h1
      rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel hb.ne', Real.rpow_one] at h1
    have htz : 1 - s ^ b * (1 - u) ≤ z := by linarith [(div_le_iff₀ h1u).mp (hr_le.trans hsb_gt.le)]
    have hF_nn := volterraFKernel_nonneg hm hA hB.le htz hz.2
    have h1s_nn : 0 ≤ (1 - s) ^ (-α) := Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _
    have hF_ge : (m + 1) * B / 2 ≤ volterraFKernel m A B z (1 - s ^ b * (1 - u)) := by
      rw [volterraFKernel_def, sub_sub_cancel]
      have hprod : 1 / 2 ≤ s ^ b * (1 - u) := by nlinarith [hu.2]
      have hAB_nn : 0 ≤ (A + B) * (z - (1 - s ^ b * (1 - u))) :=
        mul_nonneg (add_nonneg hA hB.le) (sub_nonneg.mpr htz)
      have hm1 : 0 ≤ m + 1 := by linarith
      calc (m + 1) * B / 2 = (m + 1) * (B * (1 / 2)) := by ring
        _ ≤ (m + 1) * (B * (s ^ b * (1 - u)) + (A + B) * (z - (1 - s ^ b * (1 - u)))) :=
            mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_left hprod hB.le]) hm1
    have hs_pow : s₀ ^ (a + b) ≤ s ^ (a + b) := Real.rpow_le_rpow hs₀0.le hs.1.le (by linarith)
    calc ((m + 1) * B / 2 * s₀ ^ (a + b)) * (1 - s) ^ (-α)
        = ((m + 1) * B / 2) * (1 - s) ^ (-α) * s₀ ^ (a + b) := by ring
      _ ≤ volterraFKernel m A B z (1 - s ^ b * (1 - u)) * (1 - s) ^ (-α) * s ^ (a + b) := by
          gcongr
  have hint_all_ii := (intervalIntegrable_iff_integrableOn_Ioo_of_le
    (hw_le.trans hs₀1.le)).mpr hint_all
  have hs₀_mem : s₀ ∈ uIcc w 1 := by
    rw [uIcc_of_le (hw_le.trans hs₀1.le)]; exact ⟨hw_le, hs₀1.le⟩
  have hleft_nn : 0 ≤ ∫ s in w..s₀,
      volterraFKernel m A B z (1 - s ^ b * (1 - u)) * (1 - s) ^ (-α) * s ^ (a + b) := by
    refine intervalIntegral.integral_nonneg hw_le fun s hs ↦ ?_
    have htz : 1 - s ^ b * (1 - u) ≤ z :=
      by linarith [(div_le_iff₀ h1u).mp (div_le_rpow_of_lower_le hb (huz.trans_le hz.2) hz.2 hs.1)]
    exact mul_nonneg (mul_nonneg (volterraFKernel_nonneg hm hA hB.le htz hz.2)
      (Real.rpow_nonneg (sub_nonneg.mpr (hs.2.trans hs₀1.le)) _))
      (Real.rpow_nonneg (hw0.trans hs.1) _)
  rw [fractionalPmeKernel_eq_of_lt huz hz.2,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hint_all_ii.mono_set (uIcc_subset_uIcc left_mem_uIcc hs₀_mem))
      (hint_all_ii.mono_set (uIcc_subset_uIcc hs₀_mem right_mem_uIcc))]
  calc c = (Real.Gamma (1 - α))⁻¹ *
          ∫ s in s₀..1, ((m + 1) * B / 2 * s₀ ^ (a + b)) * (1 - s) ^ (-α) := by
        rw [intervalIntegral.integral_const_mul, integral_one_sub_rpow_eq hα]; dsimp only [c]; ring
    _ ≤ (Real.Gamma (1 - α))⁻¹ *
          ∫ s in s₀..1,
            volterraFKernel m A B z (1 - s ^ b * (1 - u)) * (1 - s) ^ (-α) * s ^ (a + b) :=
        mul_le_mul_of_nonneg_left h_sub_mono (inv_nonneg.mpr hG1.le)
    _ ≤ (Real.Gamma (1 - α))⁻¹ *
          ((∫ s in w..s₀,
              volterraFKernel m A B z (1 - s ^ b * (1 - u)) * (1 - s) ^ (-α) * s ^ (a + b)) +
            ∫ s in s₀..1,
              volterraFKernel m A B z (1 - s ^ b * (1 - u)) * (1 - s) ^ (-α) * s ^ (a + b)) := by
        gcongr; linarith

/-- Exact evaluation of `pmeKernelLowerPaper` on `dirichletExponents α m`, giving the factor
$(1 - X)^2$. -/
theorem pmeKernelLowerPaper_dirichlet (α m X : ℝ) :
    pmeKernelLowerPaper α (dirichletExponents α m).a (dirichletExponents α m).b
        m (dirichletExponents α m).B X =
      (m + 1) / Real.Gamma (2 - α) * (α / 2) * (1 - X) ^ 2 := by
  rw [pmeKernelLowerPaper_def, dirichletExponents_a, dirichletExponents_B, zero_div, zero_add,
    Real.rpow_two]

/-- Exact evaluation of `pmeKernelUpperPaper` on `dirichletExponents α m` for $\alpha > 0$ and
$X < 1$. -/
theorem pmeKernelUpperPaper_dirichlet {α m X : ℝ} (hα0 : 0 < α) (hX1 : X < 1) :
    pmeKernelUpperPaper α (dirichletExponents α m).b m
        (dirichletExponents α m).A (dirichletExponents α m).B X =
      (m + 1) / Real.Gamma (2 - α) * ((α / 2) * (1 - X)) ^ (α - 1) := by
  have h1X : 0 < 1 - X := sub_pos.mpr hX1
  rw [pmeKernelUpperPaper_def, dirichletExponents_b, dirichletExponents_A, dirichletExponents_B,
    show 1 - α + 2 * (α / 2) = 1 by ring, mul_one,
    show 1 / (α / 2) / (1 - X) = ((α / 2) * (1 - X))⁻¹ by field_simp [hα0.ne', h1X.ne'],
    Real.inv_rpow (mul_nonneg (by linarith) h1X.le),
    ← Real.rpow_neg (mul_nonneg (by linarith) h1X.le), neg_sub]

/-- Counterexample refuting the Dirichlet lower-bound formula
$\frac{m + 1}{\Gamma(2 - \alpha)} \frac{\alpha}{2} (1 - X)^{\alpha - 1}$ for
every $0 < \alpha < 1$ and $m > 0$: as $X \to 1^-$, $(1 - X)^{\alpha - 1} \to +\infty$ while the
kernel remains bounded by `pmeKernelUpperUnif`. -/
theorem not_dirichletLiteralKMinus_le_fractionalPmeKernel {α m : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hm : 0 < m) :
    ¬ ∀ X ∈ Ioo (0 : ℝ) 1, ∀ z u, 0 ≤ u → u ≤ z → z ≤ X →
        ((m + 1) / Real.Gamma (2 - α) * (α / 2) * (1 - X) ^ (α - 1)) * (z - u) ^ (1 - α) ≤
          fractionalPmeKernel α (dirichletExponents α m).a (dirichletExponents α m).b
            m (dirichletExponents α m).A (dirichletExponents α m).B z u := by
  intro h
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hG2 : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  let K₀ : ℝ := pmeKernelUpperUnif α (dirichletExponents α m).b m
    (dirichletExponents α m).A (dirichletExponents α m).B
  let C₀ : ℝ := (m + 1) / Real.Gamma (2 - α) * (α / 2)
  have hC₀ : 0 < C₀ := by positivity
  have hK₀ : 0 < K₀ := by
    refine pmeKernelUpperUnif_pos hα1 hm ?_
    rw [dirichletExponents_A, dirichletExponents_B]; linarith
  let δ : ℝ := min (1 / 2) ((C₀ / (2 * K₀)) ^ (1 / (1 - α)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_pow : δ ^ (1 - α) ≤ C₀ / (2 * K₀) := by
    have hpow := Real.rpow_le_rpow hδ_pos.le
      (min_le_right (1 / 2) ((C₀ / (2 * K₀)) ^ (1 / (1 - α)))) h1α.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel h1α.ne', Real.rpow_one] at hpow
  let X : ℝ := 1 - δ
  have hX_mem : X ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hX_pos : 0 < X := hX_mem.1
  have hbd := h X hX_mem X 0 le_rfl hX_pos.le le_rfl
  have h_unif : fractionalPmeKernel α (dirichletExponents α m).a (dirichletExponents α m).b
      m (dirichletExponents α m).A (dirichletExponents α m).B X 0 ≤ K₀ * (X - 0) ^ (1 - α) := by
    have hD := dirichletExponents_bounds (m := m) hα0 hα1
    refine fractionalPmeKernel_le_unif hα0.le hα1 le_rfl ?_ hm hD.1 hD.2.1.le le_rfl
      hX_pos.le hX_mem.2.le
    rw [dirichletExponents_b]; positivity
  have hpow_neg : C₀ * (1 - X) ^ (α - 1) ≥ 2 * K₀ := by
    rw [show 1 - X = δ by dsimp only [X]; ring, show α - 1 = -(1 - α) by ring,
      Real.rpow_neg hδ_pos.le]
    have hinv : 2 * K₀ / C₀ ≤ (δ ^ (1 - α))⁻¹ := by
      simpa [one_div] using one_div_le_one_div_of_le (Real.rpow_pos_of_pos hδ_pos _) hδ_pow
    calc 2 * K₀ = C₀ * (2 * K₀ / C₀) := by field_simp [hC₀.ne']
      _ ≤ C₀ * (δ ^ (1 - α))⁻¹ := mul_le_mul_of_nonneg_left hinv hC₀.le
  have hX_rpow : 0 < (X - 0) ^ (1 - α) := Real.rpow_pos_of_pos (by linarith) _
  have hstrict : K₀ * (X - 0) ^ (1 - α) < (C₀ * (1 - X) ^ (α - 1)) * (X - 0) ^ (1 - α) :=
    mul_lt_mul_of_pos_right (by linarith) hX_rpow
  exact absurd (hbd.trans h_unif) (not_le_of_gt hstrict)

end Papers.arxiv_2106_05138
