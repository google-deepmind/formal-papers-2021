module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Michał Białończyk, Fernando Javier Gómez-Ruiz, Adolfo del Campo,
"Uhlmann Fidelity and Fidelity Susceptibility for Integrable Spin Chains at Finite
Temperature: Exact Results", arXiv:2105.05055 (v2), https://arxiv.org/abs/2105.05055,
New J. Phys. 23, 093033 (2021), https://doi.org/10.1088/1367-2630/ac23f0.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_05055.GroundOverlap
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.FieldTheory.KummerExtension
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Ising Ground-State Fidelity Susceptibilities, Rational Closed Forms, and Critical Limits

This module formalizes the positive- and negative-parity ground-state fidelity susceptibilities
$\chi_0^+(g)$ and $\chi_0^-(g)$ of the transverse-field quantum Ising chain ($\gamma = 1$,
even chain length $N = 2m$), their identification with the general `fieldFidelitySusceptibility`
operator and second-order Taylor expansions of `isingPosGroundOverlap` and `isingNegGroundOverlap`,
their exact rational closed-form identities away from $g \in \{0, \pm 1\}$ via logarithmic
derivatives of $X^{2m} \pm 1$, and their removable-singularity critical limits
$\chi_0^+(1) = N(N - 1)/32$ and $\chi_0^-(1) = (N^2 - 3N + 2)/96$ from Section 1
(``, ``) and Section 5.1 (``,
``) of Białończyk, Gómez-Ruiz, and del Campo, *Uhlmann Fidelity and Fidelity
Susceptibility for Integrable Spin Chains at Finite Temperature: Exact Results*,
New J. Phys. 23, 093033 (2021) (`arXiv:2105.05055v2`).

## Main declarations

* `Papers.arxiv_2105_05055.isingPosGroundSusceptibility`,
  `Papers.arxiv_2105_05055.isingNegGroundSusceptibility`: mode-sum ground-state fidelity
  susceptibilities $\chi_0^+(g)$ and $\chi_0^-(g)$ for chain size $N = 2m$, with nonnegativity,
  continuity, and field-evenness (`isingPosGroundSusceptibility_neg`,
  `isingNegGroundSusceptibility_neg`).
* `Papers.arxiv_2105_05055.neg_iteratedDeriv_two_isingPosGroundOverlap`,
  `Papers.arxiv_2105_05055.neg_iteratedDeriv_two_isingNegGroundOverlap`,
  `Papers.arxiv_2105_05055.fieldFidelitySusceptibility_isingPosGroundOverlap`,
  `Papers.arxiv_2105_05055.fieldFidelitySusceptibility_isingNegGroundOverlap`,
  `Papers.arxiv_2105_05055.contDiff_two_isingPosGroundOverlap`,
  `Papers.arxiv_2105_05055.contDiff_two_isingNegGroundOverlap`: second-derivative and
  `fieldFidelitySusceptibility` identities, vanishing first derivatives at $\delta = 0$, and
  $C^2$ smoothness of $F_0^\pm(g \mid g + \delta)$.
* `Papers.arxiv_2105_05055.isingPosGroundOverlap_taylor_isLittleO`,
  `Papers.arxiv_2105_05055.isingNegGroundOverlap_taylor_isLittleO`: second-order Taylor
  expansions $F_0^\pm(g \mid g + \delta) = 1 - \frac{1}{2}\chi_0^\pm(g)\delta^2 + o(\delta^2)$.
* `Papers.arxiv_2105_05055.isingPosGroundSusceptibilityClosedForm`,
  `Papers.arxiv_2105_05055.isingNegGroundSusceptibilityClosedForm`,
  `Papers.arxiv_2105_05055.isingPosGroundSusceptibility_eq_closedForm`,
  `Papers.arxiv_2105_05055.isingNegGroundSusceptibility_eq_closedForm`: rational closed forms for
  $g \ne 0, \pm 1$.
* `Papers.arxiv_2105_05055.tendsto_isingPosGroundSusceptibilityClosedForm_one`,
  `Papers.arxiv_2105_05055.tendsto_isingNegGroundSusceptibilityClosedForm_one`,
  `Papers.arxiv_2105_05055.isingPosGroundSusceptibility_one`,
  `Papers.arxiv_2105_05055.isingNegGroundSusceptibility_one`: critical limits as $g \to 1$ and
  exact critical values $\chi_0^+(1) = \frac{1}{32}(2m)(2m - 1)$ and
  $\chi_0^-(1) = \frac{1}{96}((2m)^2 - 3(2m) + 2)$.

## Source correspondence

* Section 1 (``, ``) and Section 5.1
  (``): `isingPosGroundSusceptibility`,
  `isingNegGroundSusceptibility`, `neg_iteratedDeriv_two_cos_half_sub_bogoliubov`,
  `neg_iteratedDeriv_two_isingPosGroundOverlap`, `neg_iteratedDeriv_two_isingNegGroundOverlap`,
  `fieldFidelitySusceptibility_isingPosGroundOverlap`,
  `fieldFidelitySusceptibility_isingNegGroundOverlap`,
  `isingPosGroundOverlap_taylor_isLittleO`, `isingNegGroundOverlap_taylor_isLittleO`.
* Section 5.1 (Damski closed forms and ``):
  `isingPosGroundSusceptibilityClosedForm`, `isingNegGroundSusceptibilityClosedForm`,
  `isingPosGroundSusceptibility_eq_closedForm`, `isingNegGroundSusceptibility_eq_closedForm`,
  `tendsto_isingPosGroundSusceptibilityClosedForm_one`,
  `tendsto_isingNegGroundSusceptibilityClosedForm_one`,
  `isingPosGroundSusceptibility_one`, `isingNegGroundSusceptibility_one`.

## Formalization Notes

None in this module.
-/

public section
noncomputable section

open Filter Set
open scoped Asymptotics Topology

namespace Papers.arxiv_2105_05055

/-! ### 1. Ground-State Fidelity Susceptibilities and Second-Order Taylor Expansions -/

section SusceptibilitySeries

private lemma sin_pos_of_mem_Ioo {k : ℝ} (hk : k ∈ Set.Ioo 0 Real.pi) : 0 < Real.sin k :=
  Real.sin_pos_of_pos_of_lt_pi hk.1 hk.2

private lemma denom_pos_of_sin_ne_zero {k : ℝ} (hsin : Real.sin k ≠ 0) (g : ℝ) :
    0 < (g - Real.cos k) ^ 2 + Real.sin k ^ 2 := by positivity

/-- Positive-parity Ising ground-state fidelity susceptibility $\chi_0^+(g)$ for even chain length
$N = 2m$. -/
def isingPosGroundSusceptibility (m : ℕ) (g : ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∑ j : Fin m, Real.sin (posMomentum m j) ^ 2 /
    ((g - Real.cos (posMomentum m j)) ^ 2 + Real.sin (posMomentum m j) ^ 2) ^ 2

/-- Definitional expansion of `isingPosGroundSusceptibility`. -/
theorem isingPosGroundSusceptibility_def (m : ℕ) (g : ℝ) : isingPosGroundSusceptibility m g =
    (1 / 4 : ℝ) * ∑ j : Fin m, Real.sin (posMomentum m j) ^ 2 /
      ((g - Real.cos (posMomentum m j)) ^ 2 +
        Real.sin (posMomentum m j) ^ 2) ^ 2 := by rfl

/-- Negative-parity Ising ground-state fidelity susceptibility $\chi_0^-(g)$ for even chain length
$N = 2m$. -/
def isingNegGroundSusceptibility (m : ℕ) (g : ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∑ j : Fin (m - 1), Real.sin (negMomentum m j) ^ 2 /
    ((g - Real.cos (negMomentum m j)) ^ 2 + Real.sin (negMomentum m j) ^ 2) ^ 2

/-- Definitional expansion of `isingNegGroundSusceptibility`. -/
theorem isingNegGroundSusceptibility_def (m : ℕ) (g : ℝ) : isingNegGroundSusceptibility m g =
    (1 / 4 : ℝ) * ∑ j : Fin (m - 1), Real.sin (negMomentum m j) ^ 2 /
      ((g - Real.cos (negMomentum m j)) ^ 2 +
        Real.sin (negMomentum m j) ^ 2) ^ 2 := by rfl

/-- Nonnegativity of `isingPosGroundSusceptibility`. -/
theorem isingPosGroundSusceptibility_nonneg (m : ℕ) (g : ℝ) :
    0 ≤ isingPosGroundSusceptibility m g :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)

/-- Nonnegativity of `isingNegGroundSusceptibility`. -/
theorem isingNegGroundSusceptibility_nonneg (m : ℕ) (g : ℝ) :
    0 ≤ isingNegGroundSusceptibility m g :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)

/-- Continuity of `isingPosGroundSusceptibility m` everywhere on `ℝ`. -/
theorem continuous_isingPosGroundSusceptibility (m : ℕ) :
    Continuous (isingPosGroundSusceptibility m) := by
  rw [show isingPosGroundSusceptibility m = fun g ↦ (1 / 4 : ℝ) * ∑ j : Fin m,
      Real.sin (posMomentum m j) ^ 2 /
        ((g - Real.cos (posMomentum m j)) ^ 2 + Real.sin (posMomentum m j) ^ 2) ^ 2
      from funext (isingPosGroundSusceptibility_def m)]
  refine continuous_const.mul (continuous_finsetSum _ fun j _ ↦
    Continuous.div continuous_const (by fun_prop) fun g ↦ pow_ne_zero 2
      (denom_pos_of_sin_ne_zero (sin_pos_of_mem_Ioo (posMomentum_mem_Ioo m j)).ne' g).ne')

/-- Continuity of `isingNegGroundSusceptibility m` everywhere on `ℝ`. -/
theorem continuous_isingNegGroundSusceptibility (m : ℕ) :
    Continuous (isingNegGroundSusceptibility m) := by
  rw [show isingNegGroundSusceptibility m = fun g ↦ (1 / 4 : ℝ) * ∑ j : Fin (m - 1),
      Real.sin (negMomentum m j) ^ 2 /
        ((g - Real.cos (negMomentum m j)) ^ 2 + Real.sin (negMomentum m j) ^ 2) ^ 2
      from funext (isingNegGroundSusceptibility_def m)]
  refine continuous_const.mul (continuous_finsetSum _ fun j _ ↦
    Continuous.div continuous_const (by fun_prop) fun g ↦ pow_ne_zero 2
      (denom_pos_of_sin_ne_zero (sin_pos_of_mem_Ioo (negMomentum_mem_Ioo m j)).ne' g).ne')

private theorem bogoliubov_cos_half_mode_derivs {k : ℝ} (hk : k ∈ Set.Ioo 0 Real.pi) (g : ℝ) :
    let F : ℝ → ℝ := fun δ ↦
      Real.cos ((isingBogoliubovAngle k g - isingBogoliubovAngle k (g + δ)) / 2)
    let ϑ' : ℝ → ℝ := fun t ↦ -Real.sin k / ((t - Real.cos k) ^ 2 + Real.sin k ^ 2)
    let F' : ℝ → ℝ := fun δ ↦
      (1 / 2 : ℝ) * Real.sin ((isingBogoliubovAngle k g - isingBogoliubovAngle k (g + δ)) / 2) *
        ϑ' (g + δ)
    F 0 = 1 ∧ F' 0 = 0 ∧ (∀ δ, HasDerivAt F (F' δ) δ) ∧ HasDerivAt F'
      (-(1 / 4 : ℝ) * (Real.sin k ^ 2 / ((g - Real.cos k) ^ 2 + Real.sin k ^ 2) ^ 2)) 0 := by
  intro F ϑ' F'
  have hd_ne : (g - Real.cos k) ^ 2 + Real.sin k ^ 2 ≠ 0 :=
    (denom_pos_of_sin_ne_zero (sin_pos_of_mem_Ioo hk).ne' g).ne'
  have hϑ_d : ∀ δ, HasDerivAt (fun t ↦ isingBogoliubovAngle k (g + t)) (ϑ' (g + δ)) δ :=
    fun δ ↦ by
      simpa [Function.comp_def] using
        (hasDerivAt_isingBogoliubovAngle hk (g + δ)).comp δ ((hasDerivAt_id δ).const_add g)
  have hh_d :
      ∀ δ, HasDerivAt (fun t ↦ (isingBogoliubovAngle k g - isingBogoliubovAngle k (g + t)) / 2)
        (-(1 / 2 : ℝ) * ϑ' (g + δ)) δ := fun δ ↦ by
    convert ((hasDerivAt_const δ (isingBogoliubovAngle k g)).sub (hϑ_d δ)).div_const (2 : ℝ)
      using 1
    ring
  have hF_d : ∀ δ, HasDerivAt F (F' δ) δ := fun δ ↦ by
    convert (hh_d δ).cos using 1; dsimp [F']; ring
  have hϑ'_diff : DifferentiableAt ℝ ϑ' g := by
    change DifferentiableAt ℝ (fun t ↦ -Real.sin k / ((t - Real.cos k) ^ 2 + Real.sin k ^ 2)) g
    fun_prop (disch := exact hd_ne)
  have hϑ'_s : HasDerivAt (fun t ↦ ϑ' (g + t)) (deriv ϑ' g) 0 := by
    rw [← add_zero g] at hϑ'_diff
    simpa [Function.comp_def] using hϑ'_diff.hasDerivAt.comp 0 ((hasDerivAt_id 0).const_add g)
  refine ⟨by simp [F], by simp [F'], hF_d, ?_⟩
  convert (((hh_d 0).sin).const_mul (1 / 2 : ℝ)).mul hϑ'_s using 1
  simp only [add_zero, sub_self, zero_div, Real.cos_zero, Real.sin_zero, mul_zero, zero_mul]
  dsimp [ϑ']; field_simp [hd_ne]; ring

private theorem finset_prod_iteratedDeriv_two_at_zero {ι : Type*}
    (F F' : ι → ℝ → ℝ) (F''0 : ι → ℝ) (h0 : ∀ i, F i 0 = 1) (h'0 : ∀ i, F' i 0 = 0)
    (hd : ∀ i δ, HasDerivAt (F i) (F' i δ) δ) (hd2 : ∀ i, HasDerivAt (F' i) (F''0 i) 0)
    (s : Finset ι) :
    ∃ g : ℝ → ℝ, (∏ i ∈ s, F i 0) = 1 ∧ g 0 = 0 ∧
      (∀ δ, HasDerivAt (fun t ↦ ∏ i ∈ s, F i t) (g δ) δ) ∧
      HasDerivAt g (∑ i ∈ s, F''0 i) 0 := by
  classical
  induction s using Finset.induction with
  | empty =>
    refine ⟨fun _ ↦ 0, by simp, rfl, fun δ ↦ ?_, hasDerivAt_const 0 0⟩
    simpa using hasDerivAt_const δ (1 : ℝ)
  | @insert a s ha ih =>
    obtain ⟨gs, hgs0, hgs'0, hgs_d, hgs_d2⟩ := ih
    refine ⟨fun δ ↦ F' a δ * (∏ i ∈ s, F i δ) + F a δ * gs δ, ?_, ?_, ?_, ?_⟩
    · rw [Finset.prod_insert ha, h0 a, hgs0, mul_one]
    · simp [h0 a, h'0 a, hgs0, hgs'0]
    · intro δ; simp_rw [Finset.prod_insert ha]; exact (hd a δ).mul (hgs_d δ)
    · rw [Finset.sum_insert ha]
      convert ((hd2 a).mul (hgs_d 0)).add ((hd a 0).mul hgs_d2) using 1
      rw [h0 a, h'0 a, hgs0, hgs'0]; ring

/-- Single-mode second-derivative susceptibility identity:
$-\left.\frac{d^2}{d\delta^2} \cos\left(\frac{\vartheta_k(g) - \vartheta_k(g+\delta)}{2}\right)
\right|_{\delta=0} = \frac{1}{4}\left(\frac{d\vartheta_k(g)}{dg}\right)^2$. -/
theorem neg_iteratedDeriv_two_cos_half_sub_bogoliubov {k : ℝ} (hk : k ∈ Set.Ioo 0 Real.pi)
    (g : ℝ) : -iteratedDeriv 2
      (fun δ ↦ Real.cos ((isingBogoliubovAngle k g - isingBogoliubovAngle k (g + δ)) / 2)) 0 =
      (1 / 4 : ℝ) * (deriv (isingBogoliubovAngle k) g) ^ 2 := by
  obtain ⟨_, _, hF_d, hF'_d⟩ := bogoliubov_cos_half_mode_derivs hk g
  have hd1 :
      deriv (fun δ ↦ Real.cos ((isingBogoliubovAngle k g - isingBogoliubovAngle k (g + δ)) / 2)) =
        fun δ ↦ (1 / 2 : ℝ) *
          Real.sin ((isingBogoliubovAngle k g - isingBogoliubovAngle k (g + δ)) / 2) *
          (-Real.sin k / ((g + δ - Real.cos k) ^ 2 + Real.sin k ^ 2)) :=
    funext fun δ ↦ (hF_d δ).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, hF'_d.deriv, deriv_isingBogoliubovAngle_sq hk g]
  ring

/-- Single-mode second-derivative susceptibility formula in closed trigonometric form:
$-\left.\frac{d^2}{d\delta^2} \cos\left(\frac{\vartheta_k(g) - \vartheta_k(g+\delta)}{2}\right)
\right|_{\delta=0} = \frac{1}{4} \frac{\sin^2 k}{((g - \cos k)^2 + \sin^2 k)^2}$. -/
theorem neg_iteratedDeriv_two_cos_half_sub_bogoliubov_eq {k : ℝ} (hk : k ∈ Set.Ioo 0 Real.pi)
    (g : ℝ) : -iteratedDeriv 2
      (fun δ ↦ Real.cos ((isingBogoliubovAngle k g - isingBogoliubovAngle k (g + δ)) / 2)) 0 =
      (1 / 4 : ℝ) * (Real.sin k ^ 2 / ((g - Real.cos k) ^ 2 + Real.sin k ^ 2) ^ 2) := by
  rw [neg_iteratedDeriv_two_cos_half_sub_bogoliubov hk g, deriv_isingBogoliubovAngle_sq hk g]

private theorem prod_cos_half_sub_derivs {ι : Type*} [Fintype ι] (k : ι → ℝ)
    (hk : ∀ i, k i ∈ Set.Ioo 0 Real.pi) (g : ℝ) :
    let Φ : ℝ → ℝ := fun δ ↦ ∏ i : ι,
      Real.cos ((isingBogoliubovAngle (k i) g - isingBogoliubovAngle (k i) (g + δ)) / 2)
    Φ 0 = 1 ∧ iteratedDeriv 1 Φ 0 = 0 ∧
      -iteratedDeriv 2 Φ 0 = (1 / 4 : ℝ) * ∑ i : ι,
        Real.sin (k i) ^ 2 / ((g - Real.cos (k i)) ^ 2 + Real.sin (k i) ^ 2) ^ 2 := by
  let F : ι → ℝ → ℝ := fun i δ ↦
    Real.cos ((isingBogoliubovAngle (k i) g - isingBogoliubovAngle (k i) (g + δ)) / 2)
  let F' : ι → ℝ → ℝ := fun i δ ↦ (1 / 2 : ℝ) *
    Real.sin ((isingBogoliubovAngle (k i) g - isingBogoliubovAngle (k i) (g + δ)) / 2) *
    (-Real.sin (k i) / ((g + δ - Real.cos (k i)) ^ 2 + Real.sin (k i) ^ 2))
  let F''0 : ι → ℝ := fun i ↦
    -(1 / 4 : ℝ) * (Real.sin (k i) ^ 2 / ((g - Real.cos (k i)) ^ 2 + Real.sin (k i) ^ 2) ^ 2)
  have hm : ∀ i, F i 0 = 1 ∧ F' i 0 = 0 ∧ (∀ δ, HasDerivAt (F i) (F' i δ) δ) ∧
      HasDerivAt (F' i) (F''0 i) 0 := fun i ↦ bogoliubov_cos_half_mode_derivs (hk i) g
  obtain ⟨P', hP0, hP'0, hP'_d, hP'_d2⟩ := finset_prod_iteratedDeriv_two_at_zero F F' F''0
    (fun i ↦ (hm i).1) (fun i ↦ (hm i).2.1) (fun i δ ↦ (hm i).2.2.1 δ)
    (fun i ↦ (hm i).2.2.2) Finset.univ
  have hd1 : deriv (fun t ↦ ∏ i : ι, F i t) = P' := funext fun δ ↦ (hP'_d δ).deriv
  refine ⟨hP0, by rw [iteratedDeriv_one]; exact (hP'_d 0).deriv.trans hP'0, ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  change -deriv (deriv (fun t ↦ ∏ i : ι, F i t)) 0 = _
  rw [hd1, hP'_d2.deriv]
  simp only [F''0, ← Finset.mul_sum, neg_mul, Finset.sum_neg_distrib, neg_neg]

/-- First derivative of `δ ↦ isingPosGroundOverlap m g (g + δ)` at `δ = 0` vanishes. -/
@[simp]
theorem deriv_isingPosGroundOverlap_zero (m : ℕ) (g : ℝ) :
    deriv (fun δ ↦ isingPosGroundOverlap m g (g + δ)) 0 = 0 := by
  simp_rw [isingPosGroundOverlap_def]
  have h1 := (prod_cos_half_sub_derivs (posMomentum m) (posMomentum_mem_Ioo m) g).2.1
  rwa [iteratedDeriv_one] at h1

/-- First derivative of `δ ↦ isingNegGroundOverlap m g (g + δ)` at `δ = 0` vanishes. -/
@[simp]
theorem deriv_isingNegGroundOverlap_zero (m : ℕ) (g : ℝ) :
    deriv (fun δ ↦ isingNegGroundOverlap m g (g + δ)) 0 = 0 := by
  simp_rw [isingNegGroundOverlap_def]
  have h1 := (prod_cos_half_sub_derivs (negMomentum m) (negMomentum_mem_Ioo m) g).2.1
  rwa [iteratedDeriv_one] at h1

/-- Positive-parity ground-state fidelity susceptibility equals $-\left.\frac{d^2}{d\delta^2}
F_0^+(g \mid g + \delta)\right|_{\delta=0}$. -/
theorem neg_iteratedDeriv_two_isingPosGroundOverlap (m : ℕ) (g : ℝ) :
    -iteratedDeriv 2 (fun δ ↦ isingPosGroundOverlap m g (g + δ)) 0 =
      isingPosGroundSusceptibility m g := by
  simp_rw [isingPosGroundOverlap_def, isingPosGroundSusceptibility_def]
  exact (prod_cos_half_sub_derivs (posMomentum m) (posMomentum_mem_Ioo m) g).2.2

/-- Negative-parity ground-state fidelity susceptibility equals $-\left.\frac{d^2}{d\delta^2}
F_0^-(g \mid g + \delta)\right|_{\delta=0}$. -/
theorem neg_iteratedDeriv_two_isingNegGroundOverlap (m : ℕ) (g : ℝ) :
    -iteratedDeriv 2 (fun δ ↦ isingNegGroundOverlap m g (g + δ)) 0 =
      isingNegGroundSusceptibility m g := by
  simp_rw [isingNegGroundOverlap_def, isingNegGroundSusceptibility_def]
  exact (prod_cos_half_sub_derivs (negMomentum m) (negMomentum_mem_Ioo m) g).2.2

/-- Identification of `isingPosGroundSusceptibility` with `fieldFidelitySusceptibility` applied to
`isingPosGroundOverlap`. -/
@[simp]
theorem fieldFidelitySusceptibility_isingPosGroundOverlap (m : ℕ) (β g : ℝ) :
    fieldFidelitySusceptibility (fun _ g₁ _ g₂ ↦ isingPosGroundOverlap m g₁ g₂) β g =
      isingPosGroundSusceptibility m g := by
  rw [fieldFidelitySusceptibility_def, ← neg_iteratedDeriv_two_isingPosGroundOverlap m g,
    iteratedDeriv_succ, iteratedDeriv_one]

/-- Identification of `isingNegGroundSusceptibility` with `fieldFidelitySusceptibility` applied to
`isingNegGroundOverlap`. -/
@[simp]
theorem fieldFidelitySusceptibility_isingNegGroundOverlap (m : ℕ) (β g : ℝ) :
    fieldFidelitySusceptibility (fun _ g₁ _ g₂ ↦ isingNegGroundOverlap m g₁ g₂) β g =
      isingNegGroundSusceptibility m g := by
  rw [fieldFidelitySusceptibility_def, ← neg_iteratedDeriv_two_isingNegGroundOverlap m g,
    iteratedDeriv_succ, iteratedDeriv_one]

/-- Field-reversal symmetry $\chi_0^+(-g) = \chi_0^+(g)$. -/
theorem isingPosGroundSusceptibility_neg (m : ℕ) (g : ℝ) :
    isingPosGroundSusceptibility m (-g) = isingPosGroundSusceptibility m g := by
  rw [← fieldFidelitySusceptibility_isingPosGroundOverlap m 0 (-g),
    ← fieldFidelitySusceptibility_isingPosGroundOverlap m 0 g]
  exact fieldFidelitySusceptibility_neg _ 0 g (isingPosGroundOverlap_neg m)

/-- Field-reversal symmetry $\chi_0^-(-g) = \chi_0^-(g)$. -/
theorem isingNegGroundSusceptibility_neg (m : ℕ) (g : ℝ) :
    isingNegGroundSusceptibility m (-g) = isingNegGroundSusceptibility m g := by
  rw [← fieldFidelitySusceptibility_isingNegGroundOverlap m 0 (-g),
    ← fieldFidelitySusceptibility_isingNegGroundOverlap m 0 g]
  exact fieldFidelitySusceptibility_neg _ 0 g (isingNegGroundOverlap_neg m)

private theorem prod_cos_half_sub_contDiff {ι : Type*} [Fintype ι] (k : ι → ℝ)
    (hk : ∀ i, k i ∈ Set.Ioo 0 Real.pi) (g : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun δ ↦ ∏ i : ι,
      Real.cos ((isingBogoliubovAngle (k i) g - isingBogoliubovAngle (k i) (g + δ)) / 2)) := by
  refine contDiff_prod fun i _ ↦ ?_
  have ha : ContDiff ℝ n (fun δ ↦ isingBogoliubovAngle (k i) (g + δ)) :=
    (contDiff_isingBogoliubovAngle (hk i)).comp (contDiff_const.add contDiff_id)
  exact ((contDiff_const.sub ha).div_const 2).cos

/-- Smoothness (`ContDiff ℝ n`) of `δ ↦ isingPosGroundOverlap m g (g + δ)` for all `n`. -/
theorem contDiff_isingPosGroundOverlap {n : WithTop ℕ∞} (m : ℕ) (g : ℝ) :
    ContDiff ℝ n (fun δ ↦ isingPosGroundOverlap m g (g + δ)) := by
  simp_rw [isingPosGroundOverlap_def]
  exact prod_cos_half_sub_contDiff (posMomentum m) (posMomentum_mem_Ioo m) g

/-- Smoothness (`ContDiff ℝ n`) of `δ ↦ isingNegGroundOverlap m g (g + δ)` for all `n`. -/
theorem contDiff_isingNegGroundOverlap {n : WithTop ℕ∞} (m : ℕ) (g : ℝ) :
    ContDiff ℝ n (fun δ ↦ isingNegGroundOverlap m g (g + δ)) := by
  simp_rw [isingNegGroundOverlap_def]
  exact prod_cos_half_sub_contDiff (negMomentum m) (negMomentum_mem_Ioo m) g

/-- $C^2$ smoothness of `δ ↦ isingPosGroundOverlap m g (g + δ)`. -/
theorem contDiff_two_isingPosGroundOverlap (m : ℕ) (g : ℝ) :
    ContDiff ℝ 2 (fun δ ↦ isingPosGroundOverlap m g (g + δ)) :=
  contDiff_isingPosGroundOverlap m g

/-- $C^2$ smoothness of `δ ↦ isingNegGroundOverlap m g (g + δ)`. -/
theorem contDiff_two_isingNegGroundOverlap (m : ℕ) (g : ℝ) :
    ContDiff ℝ 2 (fun δ ↦ isingNegGroundOverlap m g (g + δ)) :=
  contDiff_isingNegGroundOverlap m g

private theorem prod_cos_half_sub_taylor_isLittleO {ι : Type*} [Fintype ι] (k : ι → ℝ)
    (hk : ∀ i, k i ∈ Set.Ioo 0 Real.pi) (g : ℝ) :
    (fun δ ↦ (∏ i : ι,
        Real.cos ((isingBogoliubovAngle (k i) g - isingBogoliubovAngle (k i) (g + δ)) / 2)) -
        (1 - (1 / 2 : ℝ) * ((1 / 4 : ℝ) * ∑ i : ι,
          Real.sin (k i) ^ 2 / ((g - Real.cos (k i)) ^ 2 + Real.sin (k i) ^ 2) ^ 2) * δ ^ 2))
      =o[𝓝 (0 : ℝ)] (fun δ ↦ δ ^ 2) := by
  obtain ⟨h0, h1, h2⟩ := prod_cos_half_sub_derivs k hk g
  refine (taylor_isLittleO_univ (prod_cos_half_sub_contDiff k hk g (n := 2))
    (x₀ := (0 : ℝ))).congr (fun δ ↦ ?_) (fun _ ↦ by simp)
  rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [iteratedDerivWithin_univ, iteratedDeriv_zero, sub_zero, pow_zero, mul_one,
    Nat.factorial_zero, Nat.cast_one, inv_one, pow_one, Nat.factorial_one, smul_eq_mul,
    Nat.factorial_two, Nat.cast_ofNat]
  dsimp only at h0 h1 h2
  rw [h0, h1, show iteratedDeriv 2 (fun δ ↦ ∏ i : ι,
    Real.cos ((isingBogoliubovAngle (k i) g - isingBogoliubovAngle (k i) (g + δ)) / 2)) 0 =
    -((1 / 4 : ℝ) * ∑ i : ι, Real.sin (k i) ^ 2 /
      ((g - Real.cos (k i)) ^ 2 + Real.sin (k i) ^ 2) ^ 2) by linarith]
  ring

/-- Second-order Taylor expansion of the positive-parity ground-state overlap fidelity:
$F_0^+(g \mid g + \delta) = 1 - \frac{1}{2} \chi_0^+(g)\delta^2 + o(\delta^2)$. -/
theorem isingPosGroundOverlap_taylor_isLittleO (m : ℕ) (g : ℝ) :
    (fun δ ↦ isingPosGroundOverlap m g (g + δ) -
        (1 - (1 / 2 : ℝ) * isingPosGroundSusceptibility m g * δ ^ 2)) =o[𝓝 (0 : ℝ)]
      (fun δ ↦ δ ^ 2) := by
  simp_rw [isingPosGroundOverlap_def, isingPosGroundSusceptibility_def]
  exact prod_cos_half_sub_taylor_isLittleO (posMomentum m) (posMomentum_mem_Ioo m) g

/-- Second-order Taylor expansion of the negative-parity ground-state overlap fidelity:
$F_0^-(g \mid g + \delta) = 1 - \frac{1}{2} \chi_0^-(g)\delta^2 + o(\delta^2)$. -/
theorem isingNegGroundOverlap_taylor_isLittleO (m : ℕ) (g : ℝ) :
    (fun δ ↦ isingNegGroundOverlap m g (g + δ) -
        (1 - (1 / 2 : ℝ) * isingNegGroundSusceptibility m g * δ ^ 2)) =o[𝓝 (0 : ℝ)]
      (fun δ ↦ δ ^ 2) := by
  simp_rw [isingNegGroundOverlap_def, isingNegGroundSusceptibility_def]
  exact prod_cos_half_sub_taylor_isLittleO (negMomentum m) (negMomentum_mem_Ioo m) g

end SusceptibilitySeries

/-! ### 2. Rational Closed Forms and Critical-Point Susceptibilities at $g = 1$ -/

section ClosedForms

/-- Rational closed-form expression for the positive-parity ground-state fidelity susceptibility
$\chi_0^+(g)$ at chain length $N = 2m$. -/
def isingPosGroundSusceptibilityClosedForm (N : ℕ) (g : ℝ) : ℝ :=
  ((N : ℝ) ^ 2 / (16 * g ^ 2)) * (g ^ N / (g ^ N + 1) ^ 2) +
    ((N : ℝ) / (16 * g ^ 2)) * ((g ^ N - g ^ 2) / ((g ^ N + 1) * (g ^ 2 - 1)))

/-- Definitional expansion of `isingPosGroundSusceptibilityClosedForm`. -/
theorem isingPosGroundSusceptibilityClosedForm_def (N : ℕ) (g : ℝ) :
    isingPosGroundSusceptibilityClosedForm N g =
      ((N : ℝ) ^ 2 / (16 * g ^ 2)) * (g ^ N / (g ^ N + 1) ^ 2) +
        ((N : ℝ) / (16 * g ^ 2)) * ((g ^ N - g ^ 2) / ((g ^ N + 1) * (g ^ 2 - 1))) := by rfl

/-- Rational closed-form expression for the negative-parity ground-state fidelity susceptibility
$\chi_0^-(g)$ at chain length $N = 2m$. -/
def isingNegGroundSusceptibilityClosedForm (N : ℕ) (g : ℝ) : ℝ :=
  -((N : ℝ) ^ 2 / (16 * g ^ 2)) * (g ^ N / (g ^ N - 1) ^ 2) +
    ((N : ℝ) / (16 * g ^ 2)) * ((g ^ N + g ^ 2) / ((g ^ N - 1) * (g ^ 2 - 1)))

/-- Definitional expansion of `isingNegGroundSusceptibilityClosedForm`. -/
theorem isingNegGroundSusceptibilityClosedForm_def (N : ℕ) (g : ℝ) :
    isingNegGroundSusceptibilityClosedForm N g =
      -((N : ℝ) ^ 2 / (16 * g ^ 2)) * (g ^ N / (g ^ N - 1) ^ 2) +
        ((N : ℝ) / (16 * g ^ 2)) * ((g ^ N + g ^ 2) / ((g ^ N - 1) * (g ^ 2 - 1))) := by rfl

private theorem finset_prod_linear_logDeriv {ι : Type*} (s : Finset ι) (r : ι → ℂ) {z : ℂ}
    (hz : ∀ i ∈ s, z ≠ r i) :
    let P : Polynomial ℂ := ∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))
    P.eval z ≠ 0 ∧ P.derivative.eval z / P.eval z = ∑ i ∈ s, 1 / (z - r i) ∧
      (P.derivative.eval z ^ 2 - P.derivative.derivative.eval z * P.eval z) / P.eval z ^ 2 =
        ∑ i ∈ s, 1 / (z - r i) ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨hPs_ne, hPs_d1, hPs_d2⟩ := ih (fun i hi ↦ hz i (Finset.mem_insert_of_mem hi))
    set Ps : Polynomial ℂ := ∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))
    set P : Polynomial ℂ := ∏ i ∈ insert a s, (Polynomial.X - Polynomial.C (r i))
    have hP_eq : P = (Polynomial.X - Polynomial.C (r a)) * Ps := Finset.prod_insert ha
    have hza : z - r a ≠ 0 := sub_ne_zero.mpr (hz a (Finset.mem_insert_self a s))
    have hPe : P.eval z = (z - r a) * Ps.eval z := by simp [hP_eq]
    have hd1 : P.derivative = Ps + (Polynomial.X - Polynomial.C (r a)) * Ps.derivative := by
      rw [hP_eq, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, one_mul]
    have hd2 : P.derivative.derivative =
        2 * Ps.derivative + (Polynomial.X - Polynomial.C (r a)) * Ps.derivative.derivative := by
      rw [hd1, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_sub,
        Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul]; ring
    refine ⟨by rw [hPe]; exact mul_ne_zero hza hPs_ne, ?_, ?_⟩
    · rw [Finset.sum_insert ha, ← hPs_d1, hPe, hd1]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
      field_simp [hza, hPs_ne]
    · rw [Finset.sum_insert ha, ← hPs_d2, hPe, hd2, hd1]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat]
      field_simp [hza, hPs_ne]; ring

private theorem pos_poly_factorization {m : ℕ} (hm : 1 ≤ m) :
    (Polynomial.X ^ (2 * m) + 1 : Polynomial ℂ) = ∏ j : Fin m,
      ((Polynomial.X - Polynomial.C (Complex.exp (Complex.I * (posMomentum m j : ℂ)))) *
        (Polynomial.X -
          Polynomial.C (Complex.exp (-Complex.I * (posMomentum m j : ℂ))))) := by
  have hm2 : 0 < 2 * m := by omega
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (2 * m : ℕ))
  let α : ℂ := Complex.exp (Real.pi * Complex.I / (2 * m : ℕ))
  have hm_ne : ((2 * m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm2.ne'
  have hm_c : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hα : α ^ (2 * m) = (-1 : ℂ) := by
    dsimp [α]; rw [← Complex.exp_nat_mul]
    rw [show ((2 * m : ℕ) : ℂ) * (Real.pi * Complex.I / (2 * m : ℕ)) = Real.pi * Complex.I by
      field_simp [hm_ne], Complex.exp_pi_mul_I]
  have hprod := X_pow_sub_C_eq_prod (Complex.isPrimitiveRoot_exp (2 * m) hm2.ne') hm2 hα
  rw [map_neg, map_one, sub_neg_eq_add] at hprod; rw [hprod]
  have hsplit : Finset.range (2 * m) = Finset.range m ∪ Finset.Ico m (2 * m) := by
    ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range m) (Finset.Ico m (2 * m)) :=
    Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
  have hIco : (∏ i ∈ Finset.Ico m (2 * m), (Polynomial.X - Polynomial.C (ζ ^ i * α))) =
      ∏ j ∈ Finset.range m, (Polynomial.X - Polynomial.C (ζ ^ (2 * m - 1 - j) * α)) :=
    Finset.prod_bij (fun i _ ↦ 2 * m - 1 - i)
      (fun i hi ↦ Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hi; omega))
      (fun i₁ hi₁ i₂ hi₂ heq ↦ by rw [Finset.mem_Ico] at hi₁ hi₂; omega)
      (fun j hj ↦ ⟨2 * m - 1 - j, Finset.mem_Ico.mpr
        ⟨by rw [Finset.mem_range] at hj; omega, by rw [Finset.mem_range] at hj; omega⟩,
        by rw [Finset.mem_range] at hj; omega⟩)
      (fun i hi ↦ by
        rw [Finset.mem_Ico] at hi; rw [show 2 * m - 1 - (2 * m - 1 - i) = i by omega])
  rw [hsplit, Finset.prod_union hdisj, hIco, ← Finset.prod_mul_distrib,
    ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hr1 : ζ ^ (j : ℕ) * α = Complex.exp (Complex.I * (posMomentum m j : ℂ)) := by
    dsimp [ζ, α]; rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1
    rw [posMomentum_def]; push_cast; field_simp [hm_ne]
  have hr2 :
      ζ ^ (2 * m - 1 - (j : ℕ)) * α = Complex.exp (-Complex.I * (posMomentum m j : ℂ)) := by
    dsimp [ζ, α]; rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    have hcast : ((2 * m - 1 - (j : ℕ) : ℕ) : ℂ) = 2 * (m : ℂ) - 1 - (j : ℂ) := by
      have hj_lt : (j : ℕ) ≤ 2 * m - 1 := by have := j.isLt; omega
      rw [Nat.cast_sub hj_lt, Nat.cast_sub (by omega : 1 ≤ 2 * m)]; push_cast; ring
    rw [show ((2 * m - 1 - (j : ℕ) : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (2 * m : ℕ)) +
          Real.pi * Complex.I / (2 * m : ℕ) =
        2 * Real.pi * Complex.I + (-Complex.I * (posMomentum m j : ℂ)) by
      rw [hcast, posMomentum_def]; push_cast; field_simp [hm_ne, hm_c]; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
  rw [hr1, hr2]

private theorem neg_poly_factorization {m : ℕ} (hm : 1 ≤ m) :
    (Polynomial.X ^ (2 * m) - 1 : Polynomial ℂ) = (Polynomial.X - 1) * (Polynomial.X + 1) *
      ∏ j : Fin (m - 1),
        ((Polynomial.X - Polynomial.C (Complex.exp (Complex.I * (negMomentum m j : ℂ)))) *
          (Polynomial.X -
            Polynomial.C (Complex.exp (-Complex.I * (negMomentum m j : ℂ))))) := by
  have hm2 : 0 < 2 * m := by omega
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (2 * m : ℕ))
  have hm_ne : ((2 * m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm2.ne'
  have hm_c : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hprod := X_pow_sub_C_eq_prod (Complex.isPrimitiveRoot_exp (2 * m) hm2.ne') hm2 (one_pow _)
  simp only [map_one, mul_one] at hprod; rw [hprod]
  have h0m : (∏ i ∈ Finset.range (2 * m), (Polynomial.X - Polynomial.C (ζ ^ i))) =
      (Polynomial.X - Polynomial.C (ζ ^ 0)) * (Polynomial.X - Polynomial.C (ζ ^ m)) *
        ((∏ i ∈ Finset.range (m - 1), (Polynomial.X - Polynomial.C (ζ ^ (i + 1)))) *
          (∏ i ∈ Finset.range (m - 1), (Polynomial.X - Polynomial.C (ζ ^ (2 * m - 1 - i))))) := by
    have hr1 : (∏ i ∈ Finset.range (2 * m), (Polynomial.X - Polynomial.C (ζ ^ i))) =
        (∏ i ∈ Finset.range (m + 1), (Polynomial.X - Polynomial.C (ζ ^ i))) *
          ∏ i ∈ Finset.range (m - 1), (Polynomial.X - Polynomial.C (ζ ^ (m + 1 + i))) := by
      conv_lhs => rw [show 2 * m = (m + 1) + (m - 1) by omega, Finset.prod_range_add]
    rw [hr1, Finset.prod_range_succ]
    have hr2 : (∏ i ∈ Finset.range m, (Polynomial.X - Polynomial.C (ζ ^ i))) =
        (Polynomial.X - Polynomial.C (ζ ^ 0)) *
          ∏ i ∈ Finset.range (m - 1), (Polynomial.X - Polynomial.C (ζ ^ (i + 1))) := by
      conv_lhs => rw [show m = 1 + (m - 1) by omega, Finset.prod_range_add, Finset.prod_range_one]
      exact congrArg (_ * ·) (Finset.prod_congr rfl fun i _ ↦ by rw [add_comm 1 i])
    have hr3 : (∏ i ∈ Finset.range (m - 1), (Polynomial.X - Polynomial.C (ζ ^ (m + 1 + i)))) =
        ∏ i ∈ Finset.range (m - 1), (Polynomial.X - Polynomial.C (ζ ^ (2 * m - 1 - i))) :=
      Finset.prod_bij (fun i _ ↦ m - 2 - i)
        (fun i hi ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at hi; omega))
        (fun i₁ hi₁ i₂ hi₂ heq ↦ by rw [Finset.mem_range] at hi₁ hi₂; omega)
        (fun j hj ↦ ⟨m - 2 - j, Finset.mem_range.mpr (by rw [Finset.mem_range] at hj; omega),
          by rw [Finset.mem_range] at hj; omega⟩)
        (fun i hi ↦ by rw [Finset.mem_range] at hi; congr 3; omega)
    rw [hr2, hr3]; ring
  have hzm : ζ ^ m = -1 := by
    dsimp [ζ]; rw [← Complex.exp_nat_mul]
    rw [show (m : ℂ) * (2 * Real.pi * Complex.I / (2 * m : ℕ)) = Real.pi * Complex.I by
      push_cast; field_simp [hm_ne], Complex.exp_pi_mul_I]
  rw [h0m, pow_zero, hzm, map_one, map_neg, map_one, sub_neg_eq_add, mul_assoc, mul_assoc]
  congr 2; rw [← Finset.prod_mul_distrib, ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hr1 : ζ ^ ((j : ℕ) + 1) = Complex.exp (Complex.I * (negMomentum m j : ℂ)) := by
    dsimp [ζ]; rw [← Complex.exp_nat_mul]; congr 1
    rw [negMomentum_def]; push_cast; field_simp [hm_ne]
  have hr2 :
      ζ ^ (2 * m - 1 - (j : ℕ)) = Complex.exp (-Complex.I * (negMomentum m j : ℂ)) := by
    dsimp [ζ]; rw [← Complex.exp_nat_mul]
    have hj_lt : (j : ℕ) < m - 1 := j.isLt
    have hcast : ((2 * m - 1 - (j : ℕ) : ℕ) : ℂ) = 2 * (m : ℂ) - 1 - (j : ℂ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega : 1 ≤ 2 * m)]; push_cast; ring
    rw [show ((2 * m - 1 - (j : ℕ) : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (2 * m : ℕ)) =
        2 * Real.pi * Complex.I + (-Complex.I * (negMomentum m j : ℂ)) by
      rw [hcast, negMomentum_def]; push_cast; field_simp [hm_ne, hm_c]; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
  rw [hr1, hr2]

private theorem mode_pair_logDeriv_identities {θ : ℝ} (hsin : Real.sin θ ≠ 0) (g : ℝ) :
    let a : ℂ := Complex.exp (Complex.I * (θ : ℂ))
    let b : ℂ := Complex.exp (-Complex.I * (θ : ℂ))
    let D : ℝ := (g - Real.cos θ) ^ 2 + Real.sin θ ^ 2
    (g : ℂ) ≠ a ∧ (g : ℂ) ≠ b ∧
      1 / ((g : ℂ) - a) + 1 / ((g : ℂ) - b) = (((2 * g - 2 * Real.cos θ : ℝ) : ℂ) / (D : ℂ)) ∧
      1 / ((g : ℂ) - a) ^ 2 + 1 / ((g : ℂ) - b) ^ 2 =
        (((2 / D - 4 * Real.sin θ ^ 2 / D ^ 2 : ℝ) : ℂ)) := by
  intro a b D
  have hD_c : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (denom_pos_of_sin_ne_zero hsin g).ne'
  have ha_val : a = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    dsimp [a]; rw [mul_comm, Complex.exp_ofReal_mul_I]
  have hb_val : b = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    have harg : -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    dsimp [b]; rw [harg, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]; push_cast; ring
  have hga : (g : ℂ) ≠ a := fun h ↦ hsin (by
    have him := congrArg Complex.im h; rw [ha_val] at him
    simp only [Complex.ofReal_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
      Complex.I_im, mul_one, mul_zero, add_zero, zero_add] at him
    exact him.symm)
  have hgb : (g : ℂ) ≠ b := fun h ↦ hsin (by
    have him := congrArg Complex.im h; rw [hb_val] at him
    simp only [Complex.ofReal_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
      Complex.I_im, mul_one, mul_zero, add_zero, zero_sub] at him
    linarith)
  have hab_add : a + b = (2 * Real.cos θ : ℂ) := by rw [ha_val, hb_val]; push_cast; ring
  have hab_mul : a * b = 1 := by dsimp [a, b]; rw [← Complex.exp_add]; simp
  have hsc : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  have hD_eq : (D : ℂ) = ((g : ℂ) - (Real.cos θ : ℂ)) ^ 2 + (Real.sin θ : ℂ) ^ 2 := by
    simp only [D, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_sub]
  have hprod_D : ((g : ℂ) - a) * ((g : ℂ) - b) = (D : ℂ) := by
    rw [show ((g : ℂ) - a) * ((g : ℂ) - b) = (g : ℂ) ^ 2 - (a + b) * (g : ℂ) + a * b by ring,
      hab_add, hab_mul, hD_eq]; linear_combination -hsc
  have hga_s : (g : ℂ) - a ≠ 0 := sub_ne_zero.mpr hga
  have hgb_s : (g : ℂ) - b ≠ 0 := sub_ne_zero.mpr hgb
  refine ⟨hga, hgb, ?_, ?_⟩
  · rw [div_add_div _ _ hga_s hgb_s, one_mul, mul_one, hprod_D,
      show (g : ℂ) - b + ((g : ℂ) - a) = 2 * (g : ℂ) - (a + b) by ring, hab_add]
    push_cast; ring
  · rw [div_add_div _ _ (pow_ne_zero 2 hga_s) (pow_ne_zero 2 hgb_s), one_mul, mul_one,
      ← mul_pow, hprod_D,
      show ((g : ℂ) - b) ^ 2 + ((g : ℂ) - a) ^ 2 = ((2 * D - 4 * Real.sin θ ^ 2 : ℝ) : ℂ) by
        rw [show ((g : ℂ) - b) ^ 2 + ((g : ℂ) - a) ^ 2 =
            2 * (g : ℂ) ^ 2 - 2 * (a + b) * (g : ℂ) + (a + b) ^ 2 - 2 * (a * b) by ring,
          hab_add, hab_mul]
        simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
        rw [hD_eq]; linear_combination 2 * hsc]
    push_cast; field_simp [hD_c]

private theorem two_mul_pow_sub_one_ne_zero {m : ℕ} (hm : 1 ≤ m) {g : ℝ}
    (hg1 : g ≠ 1) (hgn1 : g ≠ -1) : g ^ (2 * m) - 1 ≠ 0 := by
  have hg2_ne : g ^ 2 ≠ 1 := fun h ↦ by
    rcases sq_eq_one_iff.mp h with rfl | rfl <;> contradiction
  rw [pow_mul]; rcases lt_or_gt_of_ne hg2_ne with hlt | hgt
  · have hle : (g ^ 2) ^ m ≤ (g ^ 2) ^ 1 := pow_le_pow_of_le_one (sq_nonneg g) hlt.le hm
    linarith [show (g ^ 2) ^ 1 < 1 by simpa using hlt]
  · exact sub_ne_zero.mpr (one_lt_pow₀ hgt (by omega : m ≠ 0)).ne'

private theorem X_pow_add_const_logDeriv (N : ℕ) (hN : 2 ≤ N) (c : ℂ) {z : ℂ}
    (hz : z ^ N + c ≠ 0) :
    let P : Polynomial ℂ := Polynomial.X ^ N + Polynomial.C c
    P.derivative.eval z / P.eval z = (N : ℂ) * z ^ (N - 1) / (z ^ N + c) ∧
      (P.derivative.eval z ^ 2 - P.derivative.derivative.eval z * P.eval z) / P.eval z ^ 2 =
        ((N : ℂ) * z ^ (N - 2) * (z ^ N - c * ((N : ℂ) - 1))) / (z ^ N + c) ^ 2 := by
  intro P
  have hd1 : P.derivative = (N : Polynomial ℂ) * Polynomial.X ^ (N - 1) := by
    dsimp [P]; simp [Polynomial.derivative_X_pow]
  have hd2 : P.derivative.derivative =
      (N : Polynomial ℂ) * ((N - 1 : ℕ) : Polynomial ℂ) * Polynomial.X ^ (N - 2) := by
    rw [hd1, Polynomial.derivative_mul, Polynomial.derivative_natCast, zero_mul, zero_add,
      Polynomial.derivative_X_pow, show N - 1 - 1 = N - 2 by omega, map_natCast]; ring
  have hPe : P.eval z = z ^ N + c := by simp [P]
  have hsq : (z ^ (N - 1)) ^ 2 = z ^ (N - 2) * z ^ N := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  refine ⟨by rw [hd1, hPe]; simp, ?_⟩
  rw [hd2, hd1, hPe]
  simp only [Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_X_pow,
    show ((N - 1 : ℕ) : ℂ) = (N : ℂ) - 1 by rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]]
  field_simp [hz]; rw [hsq]; ring

private theorem sum_sin_sq_div_denom_sq_of_logDeriv {ι : Type*} [Fintype ι] (k : ι → ℝ)
    (hk : ∀ j, Real.sin (k j) ≠ 0) {g : ℝ} (hg1 : g ≠ 1) (hgn1 : g ≠ -1) (L1 L2 : ℂ)
    (hL1 : (∑ j : ι, (1 / ((g : ℂ) - Complex.exp (Complex.I * (k j : ℂ))) +
        1 / ((g : ℂ) - Complex.exp (-Complex.I * (k j : ℂ))))) = L1)
    (hL2 : (∑ j : ι, (1 / ((g : ℂ) - Complex.exp (Complex.I * (k j : ℂ))) ^ 2 +
        1 / ((g : ℂ) - Complex.exp (-Complex.I * (k j : ℂ))) ^ 2)) = L2) :
    (∑ j : ι, ((Real.sin (k j) : ℂ) ^ 2 /
        (((g - Real.cos (k j)) ^ 2 + Real.sin (k j) ^ 2 : ℝ) : ℂ) ^ 2)) =
      (1 / 4 : ℂ) *
        (2 * (((g : ℂ) * L1 - (Fintype.card ι : ℂ)) / ((g : ℂ) ^ 2 - 1)) - L2) := by
  let D : ι → ℝ := fun j ↦ (g - Real.cos (k j)) ^ 2 + Real.sin (k j) ^ 2
  have hpair (j : ι) := mode_pair_logDeriv_identities (hk j) g
  have hg2_sub : (g : ℂ) ^ 2 - 1 ≠ 0 := by
    rw [show (g : ℂ) ^ 2 - 1 = ((g ^ 2 - 1 : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.ofReal_ne_zero.mpr fun h ↦ by
      rcases sq_eq_one_iff.mp (sub_eq_zero.mp h) with rfl | rfl <;> contradiction
  have hsum1 :
      (∑ j : ι, (1 / (D j : ℂ))) =
        ((g : ℂ) * L1 - (Fintype.card ι : ℂ)) / ((g : ℂ) ^ 2 - 1) := by
    have hL1' : (∑ j : ι, (((2 * g - 2 * Real.cos (k j) : ℝ) : ℂ) / (D j : ℂ))) = L1 := by
      rw [← hL1]; exact Finset.sum_congr rfl fun j _ ↦ ((hpair j).2.2.1).symm
    have hmul := congrArg (fun w : ℂ ↦ (g : ℂ) * w) hL1'.symm
    have hrhs : (g : ℂ) * ∑ j : ι, (((2 * g - 2 * Real.cos (k j) : ℝ) : ℂ) / (D j : ℂ)) =
        (Fintype.card ι : ℂ) + ((g : ℂ) ^ 2 - 1) * ∑ j : ι, (1 / (D j : ℂ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      calc ∑ j : ι, (g : ℂ) * (((2 * g - 2 * Real.cos (k j) : ℝ) : ℂ) / (D j : ℂ))
          = ∑ j : ι, (1 + ((g : ℂ) ^ 2 - 1) * (1 / (D j : ℂ))) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hDj : (D j : ℂ) ≠ 0 :=
              Complex.ofReal_ne_zero.mpr (denom_pos_of_sin_ne_zero (hk j) g).ne'
            have hnum : (((2 * g - 2 * Real.cos (k j) : ℝ) : ℂ)) =
                2 * (g : ℂ) - 2 * (Real.cos (k j) : ℂ) := by
              simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
            have hD_eq : (D j : ℂ) = ((g : ℂ) - (Real.cos (k j) : ℂ)) ^ 2 +
                (Real.sin (k j) : ℂ) ^ 2 := by
              simp only [D, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_sub]
            have hsc : (Real.cos (k j) : ℂ) ^ 2 + (Real.sin (k j) : ℂ) ^ 2 = 1 := by
              exact_mod_cast Real.cos_sq_add_sin_sq (k j)
            rw [hnum]; field_simp [hDj]; rw [hD_eq]; linear_combination -hsc
        _ = (Fintype.card ι : ℂ) + ∑ j : ι, ((g : ℂ) ^ 2 - 1) * (1 / (D j : ℂ)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [hrhs] at hmul; field_simp [hg2_sub]; linear_combination -hmul
  have hsum2 : 2 * (∑ j : ι, (1 / (D j : ℂ))) -
      4 * (∑ j : ι, (Real.sin (k j) : ℂ) ^ 2 / (D j : ℂ) ^ 2) = L2 := by
    rw [← hL2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h2 := ((hpair j).2.2.2).symm
    simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_ofNat] at h2
    rw [← h2]; ring
  rw [hsum1] at hsum2; linear_combination -(1 / 4 : ℂ) * hsum2

/-- Exact rational closed-form identity for $\chi_0^+(g)$ at chain length $N = 2m$ ($m \ge 1$) and
$g \ne 0, \pm 1$. -/
theorem isingPosGroundSusceptibility_eq_closedForm {m : ℕ} (hm : 1 ≤ m) {g : ℝ}
    (hg0 : g ≠ 0) (hg1 : g ≠ 1) (hgn1 : g ≠ -1) :
    isingPosGroundSusceptibility m g = isingPosGroundSusceptibilityClosedForm (2 * m) g := by
  let N := 2 * m; have hN2 : 2 ≤ N := by dsimp [N]; omega
  let z : ℂ := (g : ℂ); have hz0 : z ≠ 0 := Complex.ofReal_ne_zero.mpr hg0
  have hz2_sub : z ^ 2 - 1 ≠ 0 := by
    rw [show z ^ 2 - 1 = ((g ^ 2 - 1 : ℝ) : ℂ) by dsimp [z]; push_cast; rfl]
    exact Complex.ofReal_ne_zero.mpr fun h ↦ by
      rcases sq_eq_one_iff.mp (sub_eq_zero.mp h) with rfl | rfl <;> contradiction
  have hzN_add : z ^ N + 1 ≠ 0 := by
    have : 0 ≤ g ^ N := by dsimp [N]; rw [pow_mul']; exact sq_nonneg (g ^ m)
    rw [show z ^ N + 1 = ((g ^ N + 1 : ℝ) : ℂ) by dsimp [z]; push_cast; rfl]
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  let r : Fin m ⊕ Fin m → ℂ := Sum.elim
    (fun j ↦ Complex.exp (Complex.I * (posMomentum m j : ℂ)))
    (fun j ↦ Complex.exp (-Complex.I * (posMomentum m j : ℂ)))
  have hpair (j : Fin m) :=
    mode_pair_logDeriv_identities (sin_pos_of_mem_Ioo (posMomentum_mem_Ioo m j)).ne' g
  have hzr : ∀ i ∈ (Finset.univ : Finset (Fin m ⊕ Fin m)), z ≠ r i := by
    rintro (j | j) _ <;> [exact (hpair j).1; exact (hpair j).2.1]
  obtain ⟨_, hd1, hd2⟩ := finset_prod_linear_logDeriv Finset.univ r hzr
  have hP_eq :
      (∏ i ∈ (Finset.univ : Finset (Fin m ⊕ Fin m)), (Polynomial.X - Polynomial.C (r i))) =
        Polynomial.X ^ N + Polynomial.C (1 : ℂ) := by
    rw [Fintype.prod_sum_type, ← Finset.prod_mul_distrib, map_one]
    exact (pos_poly_factorization hm).symm
  rw [hP_eq] at hd1 hd2
  obtain ⟨hl1, hl2⟩ := X_pow_add_const_logDeriv N hN2 (1 : ℂ) hzN_add
  have hL1 : (∑ j : Fin m, (1 / (z - Complex.exp (Complex.I * (posMomentum m j : ℂ))) +
        1 / (z - Complex.exp (-Complex.I * (posMomentum m j : ℂ))))) =
      (N : ℂ) * z ^ (N - 1) / (z ^ N + 1) := by
    have hs : (∑ i : Fin m ⊕ Fin m, 1 / (z - r i)) =
        ∑ j : Fin m, (1 / (z - r (Sum.inl j)) + 1 / (z - r (Sum.inr j))) := by
      rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    dsimp only [r, Sum.elim_inl, Sum.elim_inr] at hs; rw [← hs, ← hd1, hl1]
  have hL2 : (∑ j : Fin m, (1 / (z - Complex.exp (Complex.I * (posMomentum m j : ℂ))) ^ 2 +
        1 / (z - Complex.exp (-Complex.I * (posMomentum m j : ℂ))) ^ 2)) =
      ((N : ℂ) * z ^ (N - 2) * (z ^ N - 1 * ((N : ℂ) - 1))) / (z ^ N + 1) ^ 2 := by
    have hs : (∑ i : Fin m ⊕ Fin m, 1 / (z - r i) ^ 2) =
        ∑ j : Fin m, (1 / (z - r (Sum.inl j)) ^ 2 + 1 / (z - r (Sum.inr j)) ^ 2) := by
      rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    dsimp only [r, Sum.elim_inl, Sum.elim_inr] at hs; rw [← hs, ← hd2, hl2]
  have hsum := sum_sin_sq_div_denom_sq_of_logDeriv (posMomentum m)
    (fun j ↦ (sin_pos_of_mem_Ioo (posMomentum_mem_Ioo m j)).ne') hg1 hgn1 _ _ hL1 hL2
  have hz_pow1 : z ^ (N - 1) * z = z ^ N := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ N)]
  have hpow_repl : z ^ (N - 2) = z ^ N / z ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hz0), ← pow_add, Nat.sub_add_cancel hN2]
  refine Complex.ofReal_injective ?_
  rw [isingPosGroundSusceptibility_def, isingPosGroundSusceptibilityClosedForm_def]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_pow,
    Complex.ofReal_ofNat]
  rw [hsum, Fintype.card_fin, show (m : ℂ) = (N : ℂ) / 2 by dsimp [N]; push_cast; ring,
    show z * ((N : ℂ) * z ^ (N - 1) / (z ^ N + 1)) = (N : ℂ) * z ^ N / (z ^ N + 1) by
      rw [mul_div_assoc', mul_left_comm, mul_comm z (z ^ (N - 1)), hz_pow1]]
  dsimp only [z, N] at hz0 hz2_sub hzN_add hpow_repl ⊢
  rw [hpow_repl]; push_cast; field_simp [pow_ne_zero 2 hz0, hzN_add, hz2_sub]; ring

/-- Exact rational closed-form identity for $\chi_0^-(g)$ at chain length $N = 2m$ ($m \ge 1$) and
$g \ne 0, \pm 1$. -/
theorem isingNegGroundSusceptibility_eq_closedForm {m : ℕ} (hm : 1 ≤ m) {g : ℝ}
    (hg0 : g ≠ 0) (hg1 : g ≠ 1) (hgn1 : g ≠ -1) :
    isingNegGroundSusceptibility m g = isingNegGroundSusceptibilityClosedForm (2 * m) g := by
  let N := 2 * m; have hN2 : 2 ≤ N := by dsimp [N]; omega
  let z : ℂ := (g : ℂ); have hz0 : z ≠ 0 := Complex.ofReal_ne_zero.mpr hg0
  have hz_sub1 : z - 1 ≠ 0 := by
    rw [show z - 1 = ((g - 1 : ℝ) : ℂ) by dsimp [z]; push_cast; rfl]
    exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hg1)
  have hz_add1 : z + 1 ≠ 0 := by
    rw [show z + 1 = ((g + 1 : ℝ) : ℂ) by dsimp [z]; push_cast; rfl]
    exact Complex.ofReal_ne_zero.mpr (fun h0 ↦ hgn1 (eq_neg_of_add_eq_zero_left h0))
  have hz2_sub : z ^ 2 - 1 ≠ 0 := by
    rw [show z ^ 2 - 1 = (z - 1) * (z + 1) by ring]; exact mul_ne_zero hz_sub1 hz_add1
  have hzN_sub : z ^ N - 1 ≠ 0 := by
    rw [show z ^ N - 1 = ((g ^ N - 1 : ℝ) : ℂ) by dsimp [z]; push_cast; rfl]
    exact Complex.ofReal_ne_zero.mpr (two_mul_pow_sub_one_ne_zero hm hg1 hgn1)
  let r : Bool ⊕ (Fin (m - 1) ⊕ Fin (m - 1)) → ℂ := Sum.elim
    (fun b ↦ if b then (1 : ℂ) else (-1 : ℂ))
    (Sum.elim (fun j ↦ Complex.exp (Complex.I * (negMomentum m j : ℂ)))
      (fun j ↦ Complex.exp (-Complex.I * (negMomentum m j : ℂ))))
  have hpair (j : Fin (m - 1)) :=
    mode_pair_logDeriv_identities (sin_pos_of_mem_Ioo (negMomentum_mem_Ioo m j)).ne' g
  have hzr : ∀ i ∈ (Finset.univ : Finset (Bool ⊕ (Fin (m - 1) ⊕ Fin (m - 1)))), z ≠ r i := by
    rintro (b | (j | j)) _
    · cases b <;> intro h
      · exact hgn1 (by simpa [r, z] using congrArg Complex.re h)
      · exact hg1 (by simpa [r, z] using congrArg Complex.re h)
    · exact (hpair j).1
    · exact (hpair j).2.1
  obtain ⟨_, hd1, hd2⟩ := finset_prod_linear_logDeriv Finset.univ r hzr
  have hP_eq : (∏ i ∈ (Finset.univ : Finset (Bool ⊕ (Fin (m - 1) ⊕ Fin (m - 1)))),
        (Polynomial.X - Polynomial.C (r i))) = Polynomial.X ^ N + Polynomial.C (-1 : ℂ) := by
    rw [Fintype.prod_sum_type, Fintype.prod_bool, Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
    simp only [r, Sum.elim_inl, Sum.elim_inr, ↓reduceIte, Bool.false_eq_true, map_one, map_neg,
      sub_neg_eq_add]
    dsimp [N]; rw [← neg_poly_factorization hm]; simp only [sub_eq_add_neg]
  rw [hP_eq] at hd1 hd2
  obtain ⟨hl1, hl2⟩ :=
    X_pow_add_const_logDeriv N hN2 (-1 : ℂ) (by simpa [sub_eq_add_neg] using hzN_sub)
  simp only [Polynomial.eval_add, Polynomial.eval_X_pow, Polynomial.eval_C, ← sub_eq_add_neg]
    at hd1 hd2 hl1 hl2
  have hL1 : (∑ j : Fin (m - 1), (1 / (z - Complex.exp (Complex.I * (negMomentum m j : ℂ))) +
        1 / (z - Complex.exp (-Complex.I * (negMomentum m j : ℂ))))) =
      (N : ℂ) * z ^ (N - 1) / (z ^ N - 1) - (1 / (z - 1) + 1 / (z + 1)) := by
    have hs : (∑ i : Bool ⊕ (Fin (m - 1) ⊕ Fin (m - 1)), 1 / (z - r i)) =
        (1 / (z - 1) + 1 / (z + 1)) + ∑ j : Fin (m - 1),
          (1 / (z - Complex.exp (Complex.I * (negMomentum m j : ℂ))) +
            1 / (z - Complex.exp (-Complex.I * (negMomentum m j : ℂ)))) := by
      rw [Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      simp [r, add_comm]
    rw [← hd1, hl1] at hs; linear_combination -hs
  have hL2 :
      (∑ j : Fin (m - 1), (1 / (z - Complex.exp (Complex.I * (negMomentum m j : ℂ))) ^ 2 +
          1 / (z - Complex.exp (-Complex.I * (negMomentum m j : ℂ))) ^ 2)) =
        ((N : ℂ) * z ^ (N - 2) * (z ^ N - (-1) * ((N : ℂ) - 1))) / (z ^ N - 1) ^ 2 -
          (1 / (z - 1) ^ 2 + 1 / (z + 1) ^ 2) := by
    have hs : (∑ i : Bool ⊕ (Fin (m - 1) ⊕ Fin (m - 1)), 1 / (z - r i) ^ 2) =
        (1 / (z - 1) ^ 2 + 1 / (z + 1) ^ 2) + ∑ j : Fin (m - 1),
          (1 / (z - Complex.exp (Complex.I * (negMomentum m j : ℂ))) ^ 2 +
            1 / (z - Complex.exp (-Complex.I * (negMomentum m j : ℂ))) ^ 2) := by
      rw [Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      simp [r, add_comm]
    rw [← hd2, hl2] at hs; linear_combination -hs
  have hsum := sum_sin_sq_div_denom_sq_of_logDeriv (negMomentum m)
    (fun j ↦ (sin_pos_of_mem_Ioo (negMomentum_mem_Ioo m j)).ne') hg1 hgn1 _ _ hL1 hL2
  have hz_pow1 : z ^ (N - 1) * z = z ^ N := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ N)]
  have hpow_repl : z ^ (N - 2) = z ^ N / z ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hz0), ← pow_add, Nat.sub_add_cancel hN2]
  refine Complex.ofReal_injective ?_
  rw [isingNegGroundSusceptibility_def, isingNegGroundSusceptibilityClosedForm_def]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_pow,
    Complex.ofReal_ofNat]
  rw [hsum, Fintype.card_fin,
    show ((m - 1 : ℕ) : ℂ) = (N : ℂ) / 2 - 1 by
      rw [Nat.cast_sub hm, Nat.cast_one]; dsimp [N]; push_cast; ring,
    show z * ((N : ℂ) * z ^ (N - 1) / (z ^ N - 1) - (1 / (z - 1) + 1 / (z + 1))) =
      (N : ℂ) * z ^ N / (z ^ N - 1) - z * (1 / (z - 1) + 1 / (z + 1)) by
      rw [mul_sub, mul_div_assoc', mul_left_comm, mul_comm z (z ^ (N - 1)), hz_pow1]]
  dsimp only [z, N] at hz0 hz_sub1 hz_add1 hz2_sub hzN_sub hpow_repl ⊢
  rw [hpow_repl]; push_cast
  field_simp [pow_ne_zero 2 hz0, hzN_sub, hz_sub1, hz_add1, hz2_sub]; ring

/-- Limit of `isingPosGroundSusceptibilityClosedForm (2 * m) g` as $g \to 1$ ($g \ne 1$) equals
$\frac{1}{32} (2m)(2m - 1)$. -/
theorem tendsto_isingPosGroundSusceptibilityClosedForm_one {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun g ↦ isingPosGroundSusceptibilityClosedForm (2 * m) g) (𝓝[≠] (1 : ℝ))
      (𝓝 ((1 / 32 : ℝ) * (2 * (m : ℝ)) * (2 * (m : ℝ) - 1))) := by
  let N := 2 * m
  let h : ℝ → ℝ := fun g ↦ ((N : ℝ) ^ 2 / (16 * g ^ 2)) * (g ^ N / (g ^ N + 1) ^ 2) +
    ((N : ℝ) / (16 * g ^ 2)) * ((g ^ 2 * ∑ k ∈ Finset.range (m - 1), (g ^ 2) ^ k) / (g ^ N + 1))
  have heq : ∀ᶠ g in 𝓝[≠] (1 : ℝ), isingPosGroundSusceptibilityClosedForm N g = h g := by
    have hmem : (Set.Ioo (0 : ℝ) 2) ∈ 𝓝[≠] (1 : ℝ) :=
      nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨zero_lt_one, one_lt_two⟩)
    filter_upwards [self_mem_nhdsWithin, hmem] with g hg1 hg_Ioo
    have hg2_sub : g ^ 2 - 1 ≠ 0 := by
      rw [show g ^ 2 - 1 = (g - 1) * (g + 1) by ring]
      exact mul_ne_zero (sub_ne_zero.mpr hg1) (by linarith [hg_Ioo.1])
    have hgN_add : g ^ N + 1 ≠ 0 := by
      have : 0 ≤ g ^ N := by dsimp [N]; rw [pow_mul']; exact sq_nonneg (g ^ m)
      linarith
    have hgeom :
        g ^ N - g ^ 2 = g ^ 2 * (g ^ 2 - 1) * ∑ k ∈ Finset.range (m - 1), (g ^ 2) ^ k := by
      have hsub : g ^ N - g ^ 2 = g ^ 2 * ((g ^ 2) ^ (m - 1) - 1) := by
        rw [show N = 2 + 2 * (m - 1) by dsimp [N]; omega, pow_add, pow_mul]; ring
      rw [hsub, ← geom_sum_mul (g ^ 2) (m - 1)]; ring
    rw [isingPosGroundSusceptibilityClosedForm_def, hgeom]; dsimp [h]; congr 1
    field_simp [hg2_sub, hgN_add]
  have hcont : ContinuousAt h 1 := by fun_prop (disch := norm_num)
  have hlim : h 1 = (1 / 32 : ℝ) * (2 * (m : ℝ)) * (2 * (m : ℝ) - 1) := by
    dsimp [h, N]
    simp only [one_pow, mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hm, Nat.cast_one]
    ring
  rw [← hlim]; exact hcont.continuousWithinAt.tendsto.congr' (EventuallyEq.symm heq)

private theorem sum_range_cast_eq (N : ℕ) :
    (∑ k ∈ Finset.range N, (k : ℝ)) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private theorem geom_sum_taylor_two (N : ℕ) (g : ℝ) :
    (∑ k ∈ Finset.range N, g ^ k) = (N : ℝ) + (N : ℝ) * ((N : ℝ) - 1) / 2 * (g - 1) +
      (g - 1) ^ 2 *
        ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range k, ∑ l ∈ Finset.range j, g ^ l := by
  have step (k : ℕ) : (∑ j ∈ Finset.range k, g ^ j) =
      (k : ℝ) + (g - 1) * ∑ j ∈ Finset.range k, ∑ l ∈ Finset.range j, g ^ l := by
    rw [show (∑ j ∈ Finset.range k, g ^ j) =
        ∑ j ∈ Finset.range k, (1 + (g - 1) * ∑ l ∈ Finset.range j, g ^ l) from
      Finset.sum_congr rfl fun j _ ↦ by linarith [geom_sum_mul g j]]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      Finset.mul_sum]
  rw [show (∑ k ∈ Finset.range N, g ^ k) =
      ∑ k ∈ Finset.range N, (1 + (g - 1) * ∑ j ∈ Finset.range k, g ^ j) from
    Finset.sum_congr rfl fun k _ ↦ by linarith [geom_sum_mul g k]]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    Finset.mul_sum, show (∑ k ∈ Finset.range N, (g - 1) * ∑ j ∈ Finset.range k, g ^ j) =
      ∑ k ∈ Finset.range N,
        (g - 1) * ((k : ℝ) + (g - 1) * ∑ j ∈ Finset.range k, ∑ l ∈ Finset.range j, g ^ l) from
    Finset.sum_congr rfl fun k _ ↦ congrArg ((g - 1) * ·) (step k)]
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, sum_range_cast_eq]; ring

private theorem sum_cube_one_eq (N : ℕ) :
    (∑ k ∈ Finset.range N, ∑ j ∈ Finset.range k, ∑ _l ∈ Finset.range j, (1 : ℝ)) =
      (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) / 6 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, sum_range_cast_eq]
    push_cast; ring

/-- Limit of `isingNegGroundSusceptibilityClosedForm (2 * m) g` as $g \to 1$ ($g \ne 1$) equals
$\frac{1}{96} ((2m)^2 - 3(2m) + 2)$. -/
theorem tendsto_isingNegGroundSusceptibilityClosedForm_one {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun g ↦ isingNegGroundSusceptibilityClosedForm (2 * m) g) (𝓝[≠] (1 : ℝ))
      (𝓝 ((1 / 96 : ℝ) * ((2 * (m : ℝ)) ^ 2 - 3 * (2 * (m : ℝ)) + 2))) := by
  let N := 2 * m; let S : ℝ → ℝ := fun g ↦ ∑ k ∈ Finset.range N, g ^ k
  let U : ℝ → ℝ := fun g ↦
    ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range k, ∑ l ∈ Finset.range j, g ^ l
  let R : ℝ → ℝ := fun g ↦
    let B := (N : ℝ) * ((N : ℝ) - 1) / 2 + (g - 1) * U g
    2 * U g + B * (2 + (g - 1) * B) + S g * (1 - (N : ℝ))
  let H : ℝ → ℝ := fun g ↦ ((N : ℝ) * R g) / (16 * g ^ 2 * S g ^ 2 * (g + 1))
  have heq : ∀ᶠ g in 𝓝[≠] (1 : ℝ), isingNegGroundSusceptibilityClosedForm N g = H g := by
    have hmem : (Set.Ioo (0 : ℝ) 2) ∈ 𝓝[≠] (1 : ℝ) :=
      nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨zero_lt_one, one_lt_two⟩)
    filter_upwards [self_mem_nhdsWithin, hmem] with g hg1 hg_Ioo
    have hg0 : g ≠ 0 := hg_Ioo.1.ne'; have hg_sub1 : g - 1 ≠ 0 := sub_ne_zero.mpr hg1
    have hg_add1 : g + 1 ≠ 0 := by linarith [hg_Ioo.1]
    have hg2_sub : g ^ 2 - 1 ≠ 0 := by
      rw [show g ^ 2 - 1 = (g - 1) * (g + 1) by ring]; exact mul_ne_zero hg_sub1 hg_add1
    have hgN_sub : g ^ N - 1 ≠ 0 := two_mul_pow_sub_one_ne_zero hm hg1 (by linarith [hg_Ioo.1])
    have hgeomN : g ^ N - 1 = (g - 1) * S g := by dsimp [S]; rw [← geom_sum_mul g N]; ring
    have hS_ne : S g ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hgeomN; exact hgN_sub hgeomN
    have hS_tay : S g = (N : ℝ) + (g - 1) * ((N : ℝ) * ((N : ℝ) - 1) / 2 + (g - 1) * U g) := by
      dsimp [S, U]; linarith [geom_sum_taylor_two N g]
    have hnum_eq : -(N : ℝ) * g ^ N * (g ^ 2 - 1) + (g ^ N + g ^ 2) * (g ^ N - 1) =
        (g - 1) ^ 3 * R g := by
      have hgN_val : g ^ N = 1 + (g - 1) * S g := by linarith [hgeomN]
      have hg2_val : g ^ 2 = (1 + (g - 1)) ^ 2 := by ring
      dsimp [R]; rw [hgN_val, hg2_val, hS_tay]; ring
    rw [isingNegGroundSusceptibilityClosedForm_def]; dsimp [H]
    rw [show -((N : ℝ) ^ 2 / (16 * g ^ 2)) * (g ^ N / (g ^ N - 1) ^ 2) +
          ((N : ℝ) / (16 * g ^ 2)) * ((g ^ N + g ^ 2) / ((g ^ N - 1) * (g ^ 2 - 1))) =
        ((N : ℝ) * (-(N : ℝ) * g ^ N * (g ^ 2 - 1) + (g ^ N + g ^ 2) * (g ^ N - 1))) /
          (16 * g ^ 2 * (g ^ N - 1) ^ 2 * (g ^ 2 - 1)) by field_simp [hg0, hgN_sub, hg2_sub],
      hnum_eq, hgeomN, show g ^ 2 - 1 = (g - 1) * (g + 1) by ring]
    field_simp [hg0, hg_sub1, hS_ne, hg_add1]
  have hden_one : (16 * (1 : ℝ) ^ 2 * S 1 ^ 2 * ((1 : ℝ) + 1)) ≠ 0 := by
    have hS1 : S 1 = (N : ℝ) := by simp [S]
    have hN_pos : (0 : ℝ) < (N : ℝ) := by dsimp [N]; positivity
    rw [hS1]; positivity
  have hcont : ContinuousAt H 1 := by fun_prop (disch := exact hden_one)
  have hlim : H 1 = (1 / 96 : ℝ) * ((2 * (m : ℝ)) ^ 2 - 3 * (2 * (m : ℝ)) + 2) := by
    have hS1 : S 1 = (N : ℝ) := by simp [S]
    have hU1 : U 1 = (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) / 6 := by
      simpa [U] using sum_cube_one_eq N
    dsimp [H, R]; rw [sub_self, zero_mul, add_zero, hS1, hU1]
    have hN_ne : (N : ℝ) ≠ 0 := by dsimp [N]; positivity
    dsimp [N] at hN_ne ⊢; push_cast at hN_ne ⊢; field_simp [hN_ne]; ring
  rw [← hlim]; exact hcont.continuousWithinAt.tendsto.congr' (EventuallyEq.symm heq)

private theorem tendsto_ising_one_aux {f g : ℝ → ℝ} {L : ℝ} (hf : Continuous f)
    (ht : Tendsto g (𝓝[≠] (1 : ℝ)) (𝓝 L))
    (heq : ∀ x ∈ Set.Ioo (0 : ℝ) 2, x ≠ 1 → f x = g x) : f 1 = L := by
  have hmem : (Set.Ioo (0 : ℝ) 2) ∈ 𝓝[≠] (1 : ℝ) :=
    nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨zero_lt_one, one_lt_two⟩)
  exact tendsto_nhds_unique hf.continuousAt.continuousWithinAt.tendsto
    (ht.congr' (EventuallyEq.symm (by
      filter_upwards [self_mem_nhdsWithin, hmem] with x hx1 hx; exact heq x hx hx1)))

/-- Exact critical-point value $\chi_0^+(1) = \frac{1}{32} (2m)(2m - 1)$ for chain length $N = 2m$
($m \ge 1$). -/
theorem isingPosGroundSusceptibility_one {m : ℕ} (hm : 1 ≤ m) :
    isingPosGroundSusceptibility m 1 = (1 / 32 : ℝ) * (2 * (m : ℝ)) * (2 * (m : ℝ) - 1) :=
  tendsto_ising_one_aux (continuous_isingPosGroundSusceptibility m)
    (tendsto_isingPosGroundSusceptibilityClosedForm_one hm) fun g hg hg1 ↦
      isingPosGroundSusceptibility_eq_closedForm hm hg.1.ne' hg1 (by linarith [hg.1])

/-- Exact critical-point value $\chi_0^-(1) = \frac{1}{96} ((2m)^2 - 3(2m) + 2)$ for chain length
$N = 2m$ ($m \ge 1$). -/
theorem isingNegGroundSusceptibility_one {m : ℕ} (hm : 1 ≤ m) :
    isingNegGroundSusceptibility m 1 =
      (1 / 96 : ℝ) * ((2 * (m : ℝ)) ^ 2 - 3 * (2 * (m : ℝ)) + 2) :=
  tendsto_ising_one_aux (continuous_isingNegGroundSusceptibility m)
    (tendsto_isingNegGroundSusceptibilityClosedForm_one hm) fun g hg hg1 ↦
      isingNegGroundSusceptibility_eq_closedForm hm hg.1.ne' hg1 (by linarith [hg.1])

end ClosedForms

end Papers.arxiv_2105_05055
