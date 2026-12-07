module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manh Tuan Hoang, "A novel second-order
   nonstandard finite difference method for solving one-dimensional autonomous dynamical
   systems", arXiv:2105.15196, https://arxiv.org/abs/2105.15196, DOI:
   https://doi.org/10.1016/j.cnsns.2022.106654. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_15196.Preliminaries

import Mathlib.Analysis.Calculus.TangentCone.Pi
import Mathlib.Analysis.Calculus.Taylor

/-!
# Planar Extension of the Second-Order NSFD Method for Systems of Ordinary Differential Equations

This module formalizes the multi-dimensional truncation/positivity foundations and the planar
population-dynamics nonstandard finite difference (NSFD) method in Subsection 4.5
("An extension of the NSFD method for systems of ODEs", lines 681–736 of
`TuanHM_ver2.tex`, `arXiv:2105.15196v3`) of Manh Tuan Hoang,
*A novel second-order nonstandard finite difference method for solving one-dimensional autonomous
dynamical systems*.

## Main declarations

* **Multi-dimensional truncation order and orthant positivity**:
  `Papers.«arxiv-2105.15196».IsSystemOrderAccurateOn`,
  `Papers.«arxiv-2105.15196».IsSystemOrderAccurateOn.of_le`,
  `Papers.«arxiv-2105.15196».IsSystemOrderAccurateOn.mono`,
  `Papers.«arxiv-2105.15196».systemContDiffOn_three_of_isLocalForwardODESol`,
  `Papers.«arxiv-2105.15196».systemTaylor_two_isBigO_of_isLocalForwardODESol`,
  `Papers.«arxiv-2105.15196».planarQuadrant`,
  `Papers.«arxiv-2105.15196».convex_planarQuadrant`,
  `Papers.«arxiv-2105.15196».uniqueDiffOn_planarQuadrant`,
  `Papers.«arxiv-2105.15196».IsPlanarPositivityPreserving`,
  `Papers.«arxiv-2105.15196».isPlanarPositivityPreserving_iff_mapsTo`,
  `Papers.«arxiv-2105.15196».nonnegOrthant`,
  `Papers.«arxiv-2105.15196».convex_nonnegOrthant`,
  `Papers.«arxiv-2105.15196».uniqueDiffOn_nonnegOrthant`,
  `Papers.«arxiv-2105.15196».IsSystemPositivityPreserving`,
  `Papers.«arxiv-2105.15196».isSystemPositivityPreserving_iff_mapsTo`.
* **Planar population-dynamics NSFD method**:
  `Papers.«arxiv-2105.15196».planarPopRHS`,
  `Papers.«arxiv-2105.15196».contDiffOn_planarPopRHS`,
  `Papers.«arxiv-2105.15196».planarNSFDStep`,
  `Papers.«arxiv-2105.15196».planarNSFDStep_eq_iff_sub_div_eq`,
  `Papers.«arxiv-2105.15196».planarNSFDStep_eq_add_div`,
  `Papers.«arxiv-2105.15196».isPlanarPositivityPreserving_planarNSFDStep`,
  `Papers.«arxiv-2105.15196».isSystemOrderAccurateOn_two_planarNSFDStep`,
  `Papers.«arxiv-2105.15196».planarNSFDStep_order_two_eq_at`,
  `Papers.«arxiv-2105.15196».planarExpSecondOrderDenom`,
  `Papers.«arxiv-2105.15196».planarPopulation_secondOrder_positive_witness`,
  `Papers.«arxiv-2105.15196».planarLinearDecoupled_theorem3_counterexample`,
  `Papers.«arxiv-2105.15196».planarLotkaVolterra_nullcline_obstruction`.
* **Planar discrete local asymptotic stability, thresholds, and non-D-stable counterexample**:
  `Papers.«arxiv-2105.15196».discretePlanarIsLAS_of_hasFDerivAt_jury`,
  `Papers.«arxiv-2105.15196».discretePlanarIsLAS_planarNSFDStep_threshold`,
  `Papers.«arxiv-2105.15196».planarNonDStable_threshold_counterexample`,
  `Papers.«arxiv-2105.15196».planarCompetitiveLV_threshold_witness` (targeting canonical
  `Dynamics.IsDiscreteLocallyAsymptoticallyStable`).

## Source correspondence

* `TuanHM_ver2.tex`, Subsection 4.5 (lines 681–736):
  - Planar population-dynamics system `\eqref{eq:29}`:
    `Papers.«arxiv-2105.15196».planarPopRHS`,
    `Papers.«arxiv-2105.15196».contDiffOn_planarPopRHS`.
  - Nonstandard scheme `\eqref{eq:30}`–`\eqref{eq:31}` under weights `\eqref{eq:32new}`:
    `Papers.«arxiv-2105.15196».planarNSFDStep`,
    `Papers.«arxiv-2105.15196».planarNSFDStep_eq_iff_sub_div_eq`,
    `Papers.«arxiv-2105.15196».planarNSFDStep_eq_add_div`,
    `Papers.«arxiv-2105.15196».isPlanarPositivityPreserving_planarNSFDStep`.
  - Repaired Theorem 3 (`\label{maintheorem5}`, `\eqref{eq:32}`):
    `Papers.«arxiv-2105.15196».isSystemOrderAccurateOn_two_planarNSFDStep`,
    `Papers.«arxiv-2105.15196».planarNSFDStep_order_two_eq_at`,
    `Papers.«arxiv-2105.15196».planarPopulation_secondOrder_positive_witness`,
    `Papers.«arxiv-2105.15196».planarLinearDecoupled_theorem3_counterexample`,
    `Papers.«arxiv-2105.15196».planarLotkaVolterra_nullcline_obstruction`.
  - Planar local asymptotic stability threshold `\eqref{eq:33}` (lines 731–735), targeting
    canonical `Dynamics.IsDiscreteLocallyAsymptoticallyStable`:
    `Papers.«arxiv-2105.15196».discretePlanarIsLAS_of_hasFDerivAt_jury`,
    `Papers.«arxiv-2105.15196».discretePlanarIsLAS_planarNSFDStep_threshold`,
    `Papers.«arxiv-2105.15196».planarNonDStable_threshold_counterexample`,
    `Papers.«arxiv-2105.15196».planarCompetitiveLV_threshold_witness`.

## Source discrepancies

* In `arXiv:2105.15196v3` (`TuanHM_ver2.tex`, lines 721–730), `\label{maintheorem5}`
  (`\eqref{eq:32}`) omits the outer factors $f(x, y)$ and $g(x, y)$ multiplying
  $\partial^2 \varphi_1/\partial h^2(x, y, 0) - 2\beta_1 f_-(x, y)$ and
  $\partial^2 \varphi_2/\partial h^2(x, y, 0) - 2\beta_2 g_-(x, y)$ in the second-order Taylor
  expansion of `\eqref{eq:31}`. Formalized by
  `Papers.«arxiv-2105.15196».isSystemOrderAccurateOn_two_planarNSFDStep`,
  `Papers.«arxiv-2105.15196».planarLinearDecoupled_theorem3_counterexample`, and
  `Papers.«arxiv-2105.15196».planarLotkaVolterra_nullcline_obstruction`.
* In `arXiv:2105.15196v3` (`TuanHM_ver2.tex`, lines 731–735), `\eqref{eq:33}` states independent
  componentwise bounds $0 < \varphi_1 < h_1^*$, $0 < \varphi_2 < h_2^*$ without constraining their
  ratio; when the Hurwitz Jacobian $DF(z^*)$ is not D-stable, arbitrary small $\varphi_1, \varphi_2$
  can still destabilize $z^*$, as proved in
  `Papers.«arxiv-2105.15196».planarNonDStable_threshold_counterexample`. For matched effective step
  scales, local asymptotic stability holds under
  $\psi < \min(-\mathrm{tr}(DF(z^*))/\det(DF(z^*)), -2/\mathrm{tr}(DF(z^*)))$
  (`Papers.«arxiv-2105.15196».discretePlanarIsLAS_planarNSFDStep_threshold` and
  `Papers.«arxiv-2105.15196».planarCompetitiveLV_threshold_witness`).
-/

@[expose] public section

namespace Papers.arxiv_2105_15196

open Filter Function Matrix Metric Set Topology
open scoped ContDiff NNReal

/-! ### 1. Multi-Dimensional Truncation Order, `C³` Bootstrap, and Orthant Positivity -/

section TruncationAndPositivity

/-- A one-step method `step : ℝ → E → E` for `z' = F z` is **accurate of order `p` on `S`** if
along every local forward solution `z` on `[0, T]` (`T > 0`) staying in `S`, the local truncation
error `z (t + h) - step h (z t)` is `O(h ^ (p + 1))` as `h → 0⁺` at every `t ∈ [0, T)`. -/
def IsSystemOrderAccurateOn (p : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (step : ℝ → E → E) (S : Set E) : Prop :=
  ∀ T > 0, ∀ z : ℝ → E, ODE.IsLocalForwardODESol F S (z 0) T z →
    ∀ t ∈ Ico 0 T,
      Asymptotics.IsBigO (𝓝[>] (0 : ℝ)) (fun h ↦ z (t + h) - step h (z t)) (fun h ↦ h ^ (p + 1))

theorem isSystemOrderAccurateOn_def (p : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (step : ℝ → E → E) (S : Set E) :
    IsSystemOrderAccurateOn p F step S =
      (∀ T > 0, ∀ z : ℝ → E, ODE.IsLocalForwardODESol F S (z 0) T z → ∀ t ∈ Ico 0 T,
        Asymptotics.IsBigO (𝓝[>] (0 : ℝ))
          (fun h ↦ z (t + h) - step h (z t)) (fun h ↦ h ^ (p + 1))) := rfl

@[grind =] theorem isSystemOrderAccurateOn_iff {p : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E → E} {step : ℝ → E → E} {S : Set E} :
    IsSystemOrderAccurateOn p F step S ↔
      ∀ T > 0, ∀ z : ℝ → E, ODE.IsLocalForwardODESol F S (z 0) T z → ∀ t ∈ Ico 0 T,
        Asymptotics.IsBigO (𝓝[>] (0 : ℝ))
          (fun h ↦ z (t + h) - step h (z t)) (fun h ↦ h ^ (p + 1)) := Iff.rfl

/-- Higher-order accuracy on `S` implies lower-order accuracy on `S` whenever `p ≤ q`. -/
theorem IsSystemOrderAccurateOn.of_le {p q : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E → E} {step : ℝ → E → E} {S : Set E}
    (hpq : p ≤ q) (hq : IsSystemOrderAccurateOn q F step S) :
    IsSystemOrderAccurateOn p F step S := fun T hT z hz t ht ↦ by
  refine (hq T hT z hz t ht).trans (Asymptotics.IsBigO.of_bound 1 ?_)
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with h hh
  rw [one_mul, Real.norm_of_nonneg (pow_nonneg hh.1.le _),
    Real.norm_of_nonneg (pow_nonneg hh.1.le _)]
  exact pow_le_pow_of_le_one hh.1.le hh.2 (Nat.add_le_add_right hpq 1)

/-- Order-`p` accuracy restricts to any subset `S₁ ⊆ S₂`. -/
theorem IsSystemOrderAccurateOn.mono {p : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E → E} {step : ℝ → E → E} {S₁ S₂ : Set E}
    (hsub : S₁ ⊆ S₂) (hacc : IsSystemOrderAccurateOn p F step S₂) :
    IsSystemOrderAccurateOn p F step S₁ :=
  fun T hT z hz t ht ↦ hacc T hT z (hz.mono_domain hsub) t ht

/-- **`C³` regularity bootstrap**: if `F : E → E` is `C²` on `S`, every local forward solution
`z` of `z' = F z` on `[0, T]` (`T > 0`) staying in `S` is `C³` on `[0, T]`. -/
theorem systemContDiffOn_three_of_isLocalForwardODESol {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E → E} {S : Set E} {T : ℝ} {z : ℝ → E}
    (hT : 0 < T) (hF : ContDiffOn ℝ 2 F S) (hz : ODE.IsLocalForwardODESol F S (z 0) T z) :
    ContDiffOn ℝ 3 z (Icc 0 T) := by
  have hu : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc hT
  have hdiff : DifferentiableOn ℝ z (Icc 0 T) :=
    fun s hs ↦ (hz.hasDerivWithinAt hs).differentiableWithinAt
  have hderiv_eq : EqOn (derivWithin z (Icc 0 T)) (F ∘ z) (Icc 0 T) :=
    fun s hs ↦ (hz.hasDerivWithinAt hs).derivWithin (hu s hs)
  have hmaps : MapsTo z (Icc 0 T) S := fun _ hs ↦ hz.mem_domain hs
  have hz1 : ContDiffOn ℝ 1 z (Icc 0 T) := (contDiffOn_one_iff_derivWithin hu).mpr
    ⟨hdiff, (hF.continuousOn.comp hz.continuousOn hmaps).congr hderiv_eq⟩
  have hz2 : ContDiffOn ℝ 2 z (Icc 0 T) := (contDiffOn_succ_iff_derivWithin (n := 1) hu).mpr
    ⟨hdiff, by simp, ((hF.of_le one_le_two).comp hz1 hmaps).congr hderiv_eq⟩
  exact (contDiffOn_succ_iff_derivWithin (n := 2) hu).mpr
    ⟨hdiff, by simp, (hF.comp hz2 hmaps).congr hderiv_eq⟩

/-- **Second-order autonomous ODE Taylor expansion**: if `F : E → E` is `C²` on `S` and `z` is a
local forward solution of `z' = F z` on `[0, T]` (`T > 0`) staying in `S`, then at every
`t ∈ [0, T)`,
`z (t + h) - (z t + h • F (z t) + (h ^ 2 / 2) • fderivWithin ℝ F S (z t) (F (z t))) = O(h ^ 3)`. -/
theorem systemTaylor_two_isBigO_of_isLocalForwardODESol {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E → E} {S : Set E} {T : ℝ} {z : ℝ → E}
    (hT : 0 < T) (hF : ContDiffOn ℝ 2 F S) (hz : ODE.IsLocalForwardODESol F S (z 0) T z)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    Asymptotics.IsBigO (𝓝[>] (0 : ℝ))
      (fun h ↦ z (t + h) -
        (z t + h • F (z t) + (h ^ 2 / 2) • fderivWithin ℝ F S (z t) (F (z t))))
      (fun h ↦ h ^ 3) := by
  let J : Set ℝ := Icc t T
  have hsub : J ⊆ Icc 0 T := Icc_subset_Icc_left ht.1
  have huJ : UniqueDiffOn ℝ J := uniqueDiffOn_Icc ht.2
  have htJ : t ∈ J := ⟨le_rfl, ht.2.le⟩
  have hzJ : ContDiffOn ℝ 3 z J :=
    (systemContDiffOn_three_of_isLocalForwardODESol hT hF hz).mono hsub
  have hd1_eq : EqOn (derivWithin z J) (F ∘ z) J :=
    fun s hs ↦ ((hz.hasDerivWithinAt (hsub hs)).mono hsub).derivWithin (huJ s hs)
  have hd1 : iteratedDerivWithin 1 z J t = F (z t) := by
    rw [iteratedDerivWithin_one, hd1_eq htJ]; rfl
  have hd2 : iteratedDerivWithin 2 z J t = fderivWithin ℝ F S (z t) (F (z t)) := by
    have hF_diff : HasFDerivWithinAt F (fderivWithin ℝ F S (z t)) S (z t) :=
      (hF.differentiableOn (by norm_num) (z t) (hz.mem_domain (hsub htJ))).hasFDerivWithinAt
    have hcomp : HasDerivWithinAt (F ∘ z) (fderivWithin ℝ F S (z t) (F (z t))) J t :=
      hF_diff.comp_hasDerivWithinAt t ((hz.hasDerivWithinAt (hsub htJ)).mono hsub)
        (fun _ hs ↦ hz.mem_domain (hsub hs))
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
    exact (hcomp.congr (fun _ hs ↦ hd1_eq hs) (hd1_eq htJ)).derivWithin (huJ t htJ)
  obtain ⟨C, hC⟩ := exists_taylor_mean_remainder_bound (n := 2) hzJ
  rw [Asymptotics.isBigO_iff]; refine ⟨max C 0, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT (sub_pos.mpr ht.2)] with h hh
  have hrem := hC (t + h) ⟨by linarith [hh.1], by linarith [hh.2]⟩
  have htaylor : taylorWithinEval z 2 J t (t + h) =
      z t + h • F (z t) + (h ^ 2 / 2) • fderivWithin ℝ F S (z t) (F (z t)) := by
    simp only [taylorWithinEval_succ, taylor_within_zero_eval, Nat.factorial_zero,
      Nat.factorial_one, Nat.cast_one, add_sub_cancel_left, hd1, hd2]
    norm_num [div_eq_inv_mul]
  rw [htaylor, add_sub_cancel_left] at hrem
  rw [Real.norm_of_nonneg (pow_nonneg hh.1.le 3)]
  exact hrem.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg hh.1.le 3))

/-- The closed nonnegative quadrant `[0, ∞) × [0, ∞)` in `ℝ × ℝ`. -/
def planarQuadrant : Set (ℝ × ℝ) := Ici 0 ×ˢ Ici 0
theorem planarQuadrant_def : planarQuadrant = Ici 0 ×ˢ Ici 0 := rfl
@[simp, grind =] theorem mem_planarQuadrant_iff {z : ℝ × ℝ} :
    z ∈ planarQuadrant ↔ 0 ≤ z.1 ∧ 0 ≤ z.2 := Iff.rfl
/-- Convexity of `planarQuadrant`. -/
theorem convex_planarQuadrant : Convex ℝ planarQuadrant := (convex_Ici 0).prod (convex_Ici 0)
/-- Unique differentiability of `planarQuadrant`. -/
theorem uniqueDiffOn_planarQuadrant : UniqueDiffOn ℝ planarQuadrant :=
  (uniqueDiffOn_Ici 0).prod (uniqueDiffOn_Ici 0)

/-- A planar scheme `step : ℝ → (ℝ × ℝ) → (ℝ × ℝ)` is **positivity-preserving** if all forward
iterates from `planarQuadrant` remain in `planarQuadrant` for every `h > 0`. -/
def IsPlanarPositivityPreserving (step : ℝ → (ℝ × ℝ) → (ℝ × ℝ)) : Prop :=
  ∀ h > 0, ∀ z₀ ∈ planarQuadrant, ∀ n : ℕ, (step h)^[n] z₀ ∈ planarQuadrant
theorem isPlanarPositivityPreserving_def (step : ℝ → (ℝ × ℝ) → (ℝ × ℝ)) :
    IsPlanarPositivityPreserving step =
      (∀ h > 0, ∀ z₀ ∈ planarQuadrant, ∀ n : ℕ, (step h)^[n] z₀ ∈ planarQuadrant) := rfl
@[grind =] theorem isPlanarPositivityPreserving_iff {step : ℝ → (ℝ × ℝ) → (ℝ × ℝ)} :
    IsPlanarPositivityPreserving step ↔
      ∀ h > 0, ∀ z₀ ∈ planarQuadrant, ∀ n : ℕ, (step h)^[n] z₀ ∈ planarQuadrant := Iff.rfl
/-- A planar scheme is positivity-preserving if and only if each step maps `planarQuadrant` into
itself for every `h > 0`. -/
theorem isPlanarPositivityPreserving_iff_mapsTo {step : ℝ → (ℝ × ℝ) → (ℝ × ℝ)} :
    IsPlanarPositivityPreserving step ↔
      ∀ h > 0, MapsTo (step h) planarQuadrant planarQuadrant := by
  refine ⟨fun hpos h hh z hz ↦ by simpa using hpos h hh z hz 1, fun hmaps h hh z₀ hz₀ n ↦ ?_⟩
  induction n with
  | zero => simpa using hz₀
  | succ _ ih => rw [iterate_succ_apply']; exact hmaps h hh ih

/-- The closed nonnegative orthant `{y : Fin d → ℝ | ∀ i, 0 ≤ y i}` in `ℝ^d`. -/
def nonnegOrthant (d : ℕ) : Set (Fin d → ℝ) := {y | ∀ i, 0 ≤ y i}
theorem nonnegOrthant_def (d : ℕ) : nonnegOrthant d = {y | ∀ i, 0 ≤ y i} := rfl
@[simp, grind =] theorem mem_nonnegOrthant_iff {d : ℕ} {y : Fin d → ℝ} :
    y ∈ nonnegOrthant d ↔ ∀ i, 0 ≤ y i := Iff.rfl
/-- Convexity of `nonnegOrthant d`. -/
theorem convex_nonnegOrthant (d : ℕ) : Convex ℝ (nonnegOrthant d) := by
  have heq : nonnegOrthant d = univ.pi fun _ : Fin d ↦ Ici (0 : ℝ) := by
    ext y; simp only [mem_nonnegOrthant_iff, mem_univ_pi, mem_Ici]
  rw [heq]; exact convex_pi fun _ _ ↦ convex_Ici 0
/-- Unique differentiability of `nonnegOrthant d`. -/
theorem uniqueDiffOn_nonnegOrthant (d : ℕ) : UniqueDiffOn ℝ (nonnegOrthant d) := by
  have heq : nonnegOrthant d = univ.pi fun _ : Fin d ↦ Ici (0 : ℝ) := by
    ext y; simp only [mem_nonnegOrthant_iff, mem_univ_pi, mem_Ici]
  rw [heq]; exact UniqueDiffOn.univ_pi fun _ ↦ uniqueDiffOn_Ici 0

/-- A `d`-dimensional scheme `step : ℝ → (Fin d → ℝ) → (Fin d → ℝ)` is **positivity-preserving**
if all forward iterates from `nonnegOrthant d` remain in `nonnegOrthant d` for every `h > 0`. -/
def IsSystemPositivityPreserving {d : ℕ} (step : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) : Prop :=
  ∀ h > 0, ∀ y₀ ∈ nonnegOrthant d, ∀ n : ℕ, (step h)^[n] y₀ ∈ nonnegOrthant d
theorem isSystemPositivityPreserving_def {d : ℕ} (step : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) :
    IsSystemPositivityPreserving step =
      (∀ h > 0, ∀ y₀ ∈ nonnegOrthant d, ∀ n : ℕ, (step h)^[n] y₀ ∈ nonnegOrthant d) := rfl
@[grind =] theorem isSystemPositivityPreserving_iff {d : ℕ} {step : ℝ → (Fin d → ℝ) → (Fin d → ℝ)} :
    IsSystemPositivityPreserving step ↔
      ∀ h > 0, ∀ y₀ ∈ nonnegOrthant d, ∀ n : ℕ, (step h)^[n] y₀ ∈ nonnegOrthant d := Iff.rfl
/-- A `d`-dimensional scheme is positivity-preserving if and only if each step maps
`nonnegOrthant d` into itself for every `h > 0`. -/
theorem isSystemPositivityPreserving_iff_mapsTo {d : ℕ} {step : ℝ → (Fin d → ℝ) → (Fin d → ℝ)} :
    IsSystemPositivityPreserving step ↔
      ∀ h > 0, MapsTo (step h) (nonnegOrthant d) (nonnegOrthant d) := by
  refine ⟨fun hpos h hh y hy ↦ by simpa using hpos h hh y hy 1, fun hmaps h hh y₀ hy₀ n ↦ ?_⟩
  induction n with
  | zero => simpa using hy₀
  | succ _ ih => rw [iterate_succ_apply']; exact hmaps h hh ih

end TruncationAndPositivity

/-! ### 2. Planar Population-Dynamics NSFD Method and Second-Order Accuracy Criterion -/

section PlanarPopulationNSFD

/-- Right-hand side `(x (fPos(x, y) - fNeg(x, y)), y (gPos(x, y) - gNeg(x, y)))` of the planar
population-dynamics ODE system. -/
def planarPopRHS (fPos fNeg gPos gNeg : (ℝ × ℝ) → ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 * (fPos z - fNeg z), z.2 * (gPos z - gNeg z))
theorem planarPopRHS_def (fPos fNeg gPos gNeg : (ℝ × ℝ) → ℝ) (z : ℝ × ℝ) :
    planarPopRHS fPos fNeg gPos gNeg z = (z.1 * (fPos z - fNeg z), z.2 * (gPos z - gNeg z)) := rfl
@[simp, grind =] theorem planarPopRHS_apply (fPos fNeg gPos gNeg : (ℝ × ℝ) → ℝ) (z : ℝ × ℝ) :
    planarPopRHS fPos fNeg gPos gNeg z = (z.1 * (fPos z - fNeg z), z.2 * (gPos z - gNeg z)) := rfl
/-- `C^k` smoothness of `planarPopRHS` on `S` from `C^k` smoothness of `fPos, fNeg, gPos, gNeg`. -/
theorem contDiffOn_planarPopRHS {k : ℕ∞ω} {fPos fNeg gPos gNeg : (ℝ × ℝ) → ℝ} {S : Set (ℝ × ℝ)}
    (hfPos : ContDiffOn ℝ k fPos S) (hfNeg : ContDiffOn ℝ k fNeg S)
    (hgPos : ContDiffOn ℝ k gPos S) (hgNeg : ContDiffOn ℝ k gNeg S) :
    ContDiffOn ℝ k (planarPopRHS fPos fNeg gPos gNeg) S :=
  (contDiffOn_fst.mul (hfPos.sub hfNeg)).prodMk (contDiffOn_snd.mul (hgPos.sub hgNeg))

/-- Explicit one-step map of the planar population-dynamics NSFD scheme with denominator functions
`φ₁, φ₂` and nonlocal weights `(α₁, β₁)` and `(α₂, β₂)`. -/
noncomputable def planarNSFDStep (fPos fNeg gPos gNeg : (ℝ × ℝ) → ℝ)
    (φ₁ φ₂ : (ℝ × ℝ) → ℝ → ℝ) (α₁ β₁ α₂ β₂ h : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  ((z.1 + φ₁ z h * z.1 * fPos z - φ₁ z h * α₁ * z.1 * fNeg z) / (1 + φ₁ z h * β₁ * fNeg z),
   (z.2 + φ₂ z h * z.2 * gPos z - φ₂ z h * α₂ * z.2 * gNeg z) / (1 + φ₂ z h * β₂ * gNeg z))
theorem planarNSFDStep_def (fPos fNeg gPos gNeg : (ℝ × ℝ) → ℝ)
    (φ₁ φ₂ : (ℝ × ℝ) → ℝ → ℝ) (α₁ β₁ α₂ β₂ h : ℝ) (z : ℝ × ℝ) :
    planarNSFDStep fPos fNeg gPos gNeg φ₁ φ₂ α₁ β₁ α₂ β₂ h z =
      ((z.1 + φ₁ z h * z.1 * fPos z - φ₁ z h * α₁ * z.1 * fNeg z) / (1 + φ₁ z h * β₁ * fNeg z),
       (z.2 + φ₂ z h * z.2 * gPos z - φ₂ z h * α₂ * z.2 * gNeg z) /
         (1 + φ₂ z h * β₂ * gNeg z)) := rfl
@[simp, grind =] theorem planarNSFDStep_apply (fPos fNeg gPos gNeg : (ℝ × ℝ) → ℝ)
    (φ₁ φ₂ : (ℝ × ℝ) → ℝ → ℝ) (α₁ β₁ α₂ β₂ h : ℝ) (z : ℝ × ℝ) :
    planarNSFDStep fPos fNeg gPos gNeg φ₁ φ₂ α₁ β₁ α₂ β₂ h z =
      ((z.1 + φ₁ z h * z.1 * fPos z - φ₁ z h * α₁ * z.1 * fNeg z) / (1 + φ₁ z h * β₁ * fNeg z),
       (z.2 + φ₂ z h * z.2 * gPos z - φ₂ z h * α₂ * z.2 * gNeg z) /
         (1 + φ₂ z h * β₂ * gNeg z)) := rfl

/-- Equivalence between `planarNSFDStep` and the implicit nonlocal difference equations when
`φ₁ z h ≠ 0`, `φ₂ z h ≠ 0`, and both denominators are nonzero. -/
theorem planarNSFDStep_eq_iff_sub_div_eq {fPos fNeg gPos gNeg : (ℝ × ℝ) → ℝ}
    {φ₁ φ₂ : (ℝ × ℝ) → ℝ → ℝ} {α₁ β₁ α₂ β₂ h : ℝ} {z zNext : ℝ × ℝ}
    (hφ₁ : φ₁ z h ≠ 0) (hφ₂ : φ₂ z h ≠ 0)
    (hden₁ : 1 + φ₁ z h * β₁ * fNeg z ≠ 0) (hden₂ : 1 + φ₂ z h * β₂ * gNeg z ≠ 0) :
    zNext = planarNSFDStep fPos fNeg gPos gNeg φ₁ φ₂ α₁ β₁ α₂ β₂ h z ↔
      (zNext.1 - z.1) / φ₁ z h =
          z.1 * fPos z - α₁ * z.1 * fNeg z - β₁ * zNext.1 * fNeg z ∧
        (zNext.2 - z.2) / φ₂ z h =
          z.2 * gPos z - α₂ * z.2 * gNeg z - β₂ * zNext.2 * gNeg z := by
  rw [Prod.ext_iff, planarNSFDStep_apply]
  simp only [div_eq_iff hφ₁, div_eq_iff hφ₂, eq_div_iff hden₁, eq_div_iff hden₂]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linear_combination h1, by linear_combination h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linear_combination h1, by linear_combination h2⟩⟩

/-- Residual form of `planarNSFDStep` when `α₁ + β₁ = 1`, `α₂ + β₂ = 1`, and both denominators
are nonzero. -/
theorem planarNSFDStep_eq_add_div {fPos fNeg gPos gNeg : (ℝ × ℝ) → ℝ}
    {φ₁ φ₂ : (ℝ × ℝ) → ℝ → ℝ} {α₁ β₁ α₂ β₂ h : ℝ} {z : ℝ × ℝ}
    (hsum₁ : α₁ + β₁ = 1) (hsum₂ : α₂ + β₂ = 1)
    (hden₁ : 1 + φ₁ z h * β₁ * fNeg z ≠ 0) (hden₂ : 1 + φ₂ z h * β₂ * gNeg z ≠ 0) :
    planarNSFDStep fPos fNeg gPos gNeg φ₁ φ₂ α₁ β₁ α₂ β₂ h z =
      (z.1 + φ₁ z h * (planarPopRHS fPos fNeg gPos gNeg z).1 / (1 + φ₁ z h * β₁ * fNeg z),
       z.2 + φ₂ z h * (planarPopRHS fPos fNeg gPos gNeg z).2 / (1 + φ₂ z h * β₂ * gNeg z)) := by
  simp only [planarNSFDStep_apply, planarPopRHS_apply]
  ext
  · rw [show (z.1 + φ₁ z h * z.1 * fPos z - φ₁ z h * α₁ * z.1 * fNeg z) /
        (1 + φ₁ z h * β₁ * fNeg z) =
        (z.1 * (1 + φ₁ z h * β₁ * fNeg z) + φ₁ z h * (z.1 * (fPos z - fNeg z))) /
          (1 + φ₁ z h * β₁ * fNeg z) by
      congr 1; linear_combination -(φ₁ z h * z.1 * fNeg z) * hsum₁,
      add_div, mul_div_cancel_right₀ _ hden₁]
  · rw [show (z.2 + φ₂ z h * z.2 * gPos z - φ₂ z h * α₂ * z.2 * gNeg z) /
        (1 + φ₂ z h * β₂ * gNeg z) =
        (z.2 * (1 + φ₂ z h * β₂ * gNeg z) + φ₂ z h * (z.2 * (gPos z - gNeg z))) /
          (1 + φ₂ z h * β₂ * gNeg z) by
      congr 1; linear_combination -(φ₂ z h * z.2 * gNeg z) * hsum₂,
      add_div, mul_div_cancel_right₀ _ hden₂]

/-- **Unconditional positivity of `planarNSFDStep`**: under `α₁ ≤ 0`, `0 ≤ β₁`, `α₂ ≤ 0`, `0 ≤ β₂`,
`fPos, fNeg, gPos, gNeg ≥ 0` on `planarQuadrant`, and `φ₁, φ₂ ≥ 0` on `planarQuadrant × (0, ∞)`,
`planarNSFDStep` preserves `planarQuadrant` for all `h > 0`. -/
theorem isPlanarPositivityPreserving_planarNSFDStep {fPos fNeg gPos gNeg : (ℝ × ℝ) → ℝ}
    {φ₁ φ₂ : (ℝ × ℝ) → ℝ → ℝ} {α₁ β₁ α₂ β₂ : ℝ}
    (hα₁ : α₁ ≤ 0) (hβ₁ : 0 ≤ β₁) (hα₂ : α₂ ≤ 0) (hβ₂ : 0 ≤ β₂)
    (hfPos : ∀ z ∈ planarQuadrant, 0 ≤ fPos z) (hfNeg : ∀ z ∈ planarQuadrant, 0 ≤ fNeg z)
    (hgPos : ∀ z ∈ planarQuadrant, 0 ≤ gPos z) (hgNeg : ∀ z ∈ planarQuadrant, 0 ≤ gNeg z)
    (hφ₁ : ∀ z ∈ planarQuadrant, ∀ h > 0, 0 ≤ φ₁ z h)
    (hφ₂ : ∀ z ∈ planarQuadrant, ∀ h > 0, 0 ≤ φ₂ z h) :
    IsPlanarPositivityPreserving (planarNSFDStep fPos fNeg gPos gNeg φ₁ φ₂ α₁ β₁ α₂ β₂) := by
  rw [isPlanarPositivityPreserving_iff_mapsTo]
  intro h hh z hz
  have hfp := hfPos z hz; have hfn := hfNeg z hz; have hgp := hgPos z hz; have hgn := hgNeg z hz
  have hp1 := hφ₁ z hz h hh; have hp2 := hφ₂ z hz h hh; have hx : 0 ≤ z.1 := hz.1
  have hy : 0 ≤ z.2 := hz.2
  rw [mem_planarQuadrant_iff, planarNSFDStep_apply]
  refine ⟨div_nonneg ?_ (by positivity), div_nonneg ?_ (by positivity)⟩
  · have h1 : 0 ≤ φ₁ z h * z.1 * fPos z := by positivity
    have h2 : φ₁ z h * α₁ * z.1 * fNeg z ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hp1 hα₁) hx) hfn
    linarith
  · have h1 : 0 ≤ φ₂ z h * z.2 * gPos z := by positivity
    have h2 : φ₂ z h * α₂ * z.2 * gNeg z ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hp2 hα₂) hy) hgn
    linarith

private lemma tendsto_nhdsGT_zero_of_contDiffOn {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ 1 ψ (Ici 0))
    (hψ0 : ψ 0 = 0) : Tendsto ψ (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  (by simpa [hψ0] using (hψ.continuousOn 0 le_rfl).tendsto :
    Tendsto ψ (𝓝[Ici (0 : ℝ)] 0) (𝓝 0)).mono_left (nhdsWithin_mono (0 : ℝ) Ioi_subset_Ici_self)

private lemma eventually_one_add_mul_ne_zero {ψ : ℝ → ℝ} (b : ℝ)
    (hψ : ContDiffOn ℝ 1 ψ (Ici 0)) (hψ0 : ψ 0 = 0) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), 1 + b * ψ h ≠ 0 := by
  have hc : Tendsto (fun h ↦ 1 + b * ψ h) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa using tendsto_const_nhds.add ((tendsto_nhdsGT_zero_of_contDiffOn hψ hψ0).const_mul b)
  filter_upwards [hc.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with h hh
  linarith

private lemma ratio_denom_taylor_isBigO {ψ : ℝ → ℝ} (b : ℝ)
    (hψ : ContDiffOn ℝ 3 ψ (Ici 0)) (hψ0 : ψ 0 = 0)
    (hψ1 : derivWithin ψ (Ici 0) 0 = 1) :
    Asymptotics.IsBigO (𝓝[>] (0 : ℝ))
      (fun h ↦ ψ h / (1 + b * ψ h) -
        (h + (iteratedDerivWithin 2 ψ (Ici 0) 0 - 2 * b) / 2 * h ^ 2))
      (fun h ↦ h ^ 3) := by
  let d₂ : ℝ := iteratedDerivWithin 2 ψ (Ici 0) 0
  have hd1_eq : EqOn (derivWithin ψ (Icc 0 1)) (derivWithin ψ (Ici 0)) (Icc 0 1) := fun s hs ↦
    ((hψ.differentiableOn (by norm_num) s hs.1).hasDerivWithinAt.mono
      Icc_subset_Ici_self).derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)
  have hd1_icc : iteratedDerivWithin 1 ψ (Icc 0 1) 0 = 1 := by
    rw [iteratedDerivWithin_one, hd1_eq ⟨le_rfl, zero_le_one⟩, hψ1]
  have hd2_icc : iteratedDerivWithin 2 ψ (Icc 0 1) 0 = d₂ := by
    have hd_diff : DifferentiableWithinAt ℝ (derivWithin ψ (Ici 0)) (Ici 0) 0 :=
      (((hψ.of_le (by norm_num)).derivWithin (uniqueDiffOn_Ici 0)
        (m := 1) le_rfl).differentiableOn one_ne_zero) 0 le_rfl
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one,
      derivWithin_congr hd1_eq (hd1_eq ⟨le_rfl, zero_le_one⟩),
      (hd_diff.hasDerivWithinAt.mono Icc_subset_Ici_self).derivWithin
        (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩)]
    dsimp [d₂]; rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
  obtain ⟨C, hC⟩ := exists_taylor_mean_remainder_bound (n := 2)
    (hψ.mono Icc_subset_Ici_self)
  have hr : Asymptotics.IsBigO (𝓝[>] (0 : ℝ)) (fun h ↦ ψ h - (h + d₂ / 2 * h ^ 2))
      (fun h ↦ h ^ 3) := by
    rw [Asymptotics.isBigO_iff]; refine ⟨max C 0, ?_⟩
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with h hh
    have hrem := hC h ⟨hh.1.le, hh.2⟩
    have htaylor : taylorWithinEval ψ 2 (Icc 0 1) 0 h = h + d₂ / 2 * h ^ 2 := by
      simp only [taylorWithinEval_succ, taylor_within_zero_eval, hψ0, hd1_icc, hd2_icc,
        Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, sub_zero, smul_eq_mul]; ring
    rw [htaylor, sub_zero] at hrem; rw [Real.norm_of_nonneg (pow_nonneg hh.1.le 3)]
    exact hrem.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg hh.1.le 3))
  have hcont0 : Tendsto (fun h ↦ 1 + b * ψ h) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_nhdsGT_zero_of_contDiffOn (hψ.of_le (by norm_num)) hψ0).const_mul b)
  let q₁ : ℝ → ℝ := fun h ↦ 1 - b * (h + (d₂ - 2 * b) / 2 * h ^ 2)
  let q₂ : ℝ → ℝ := fun h ↦ b * (d₂ - b + d₂ * (d₂ - 2 * b) / 4 * h)
  have hq₁ : Asymptotics.IsBigO (𝓝[>] (0 : ℝ)) (fun h ↦ q₁ h / (1 + b * ψ h))
      (fun _ ↦ (1 : ℝ)) :=
    ((((by fun_prop : Continuous q₁).tendsto 0).mono_left nhdsWithin_le_nhds).div hcont0
      one_ne_zero).isBigO_one ℝ
  have hq₂ : Asymptotics.IsBigO (𝓝[>] (0 : ℝ)) (fun h ↦ q₂ h / (1 + b * ψ h))
      (fun _ ↦ (1 : ℝ)) :=
    ((((by fun_prop : Continuous q₂).tendsto 0).mono_left nhdsWithin_le_nhds).div hcont0
      one_ne_zero).isBigO_one ℝ
  refine ((hq₁.mul hr).sub (hq₂.mul (Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ 3) _))).congr' ?_
    (Eventually.of_forall fun h ↦ one_mul (h ^ 3))
  filter_upwards [eventually_one_add_mul_ne_zero b (hψ.of_le (by norm_num)) hψ0] with h hden
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div (q₂ h), ← sub_div, div_sub' hden]
  congr 1; dsimp [q₁, q₂, d₂]; ring

private lemma planarNSFDStep_taylor_isBigO {fPos fNeg gPos gNeg : (ℝ × ℝ) → ℝ}
    {φ₁ φ₂ : (ℝ × ℝ) → ℝ → ℝ} {α₁ β₁ α₂ β₂ : ℝ} {z₀ : ℝ × ℝ}
    (hsum₁ : α₁ + β₁ = 1) (hsum₂ : α₂ + β₂ = 1)
    (hφ₁ : ContDiffOn ℝ 3 (φ₁ z₀) (Ici 0)) (hφ₁0 : φ₁ z₀ 0 = 0)
    (hφ₁1 : derivWithin (φ₁ z₀) (Ici 0) 0 = 1)
    (hφ₂ : ContDiffOn ℝ 3 (φ₂ z₀) (Ici 0)) (hφ₂0 : φ₂ z₀ 0 = 0)
    (hφ₂1 : derivWithin (φ₂ z₀) (Ici 0) 0 = 1) :
    let F := planarPopRHS fPos fNeg gPos gNeg
    Asymptotics.IsBigO (𝓝[>] (0 : ℝ))
      (fun h ↦ planarNSFDStep fPos fNeg gPos gNeg φ₁ φ₂ α₁ β₁ α₂ β₂ h z₀ -
        (z₀ + h • F z₀ + (h ^ 2 / 2) •
          ((F z₀).1 * (iteratedDerivWithin 2 (φ₁ z₀) (Ici 0) 0 - 2 * β₁ * fNeg z₀),
           (F z₀).2 * (iteratedDerivWithin 2 (φ₂ z₀) (Ici 0) 0 - 2 * β₂ * gNeg z₀))))
      (fun h ↦ h ^ 3) := by
  intro F
  have hden₁ := eventually_one_add_mul_ne_zero (β₁ * fNeg z₀) (hφ₁.of_le (by norm_num)) hφ₁0
  have hden₂ := eventually_one_add_mul_ne_zero (β₂ * gNeg z₀) (hφ₂.of_le (by norm_num)) hφ₂0
  have h1 := (ratio_denom_taylor_isBigO (β₁ * fNeg z₀) hφ₁ hφ₁0 hφ₁1).const_mul_left (F z₀).1
  have h2 := (ratio_denom_taylor_isBigO (β₂ * gNeg z₀) hφ₂ hφ₂0 hφ₂1).const_mul_left (F z₀).2
  refine (h1.prod_left h2).congr' ?_ EventuallyEq.rfl
  filter_upwards [hden₁, hden₂] with h hd1 hd2
  have hd1' : 1 + φ₁ z₀ h * β₁ * fNeg z₀ ≠ 0 := by
    rwa [show φ₁ z₀ h * β₁ * fNeg z₀ = β₁ * fNeg z₀ * φ₁ z₀ h by ring]
  have hd2' : 1 + φ₂ z₀ h * β₂ * gNeg z₀ ≠ 0 := by
    rwa [show φ₂ z₀ h * β₂ * gNeg z₀ = β₂ * gNeg z₀ * φ₂ z₀ h by ring]
  rw [planarNSFDStep_eq_add_div hsum₁ hsum₂ hd1' hd2']; ext <;> dsimp [F] <;> ring

/-- **Planar NSFD second-order accuracy criterion (sufficiency)**: on any `S ⊆ planarQuadrant`,
`planarNSFDStep` is second-order accurate on `S` if `fPos, fNeg, gPos, gNeg` are `C²` on
`planarQuadrant`, `α₁ + β₁ = 1`, `α₂ + β₂ = 1`, each `h ↦ φᵢ z h` is `C³` on `[0, ∞)` with
`φᵢ z 0 = 0`, `derivWithin (φᵢ z) (Ici 0) 0 = 1`, and at every `z ∈ S`,
`(F z).1 * (∂²φ₁/∂h²(z, 0) - 2 β₁ fNeg z) = (DF(z)(F z)).1` and
`(F z).2 * (∂²φ₂/∂h²(z, 0) - 2 β₂ gNeg z) = (DF(z)(F z)).2`. -/
theorem isSystemOrderAccurateOn_two_planarNSFDStep {fPos fNeg gPos gNeg : (ℝ × ℝ) → ℝ}
    {φ₁ φ₂ : (ℝ × ℝ) → ℝ → ℝ} {α₁ β₁ α₂ β₂ : ℝ} {S : Set (ℝ × ℝ)}
    (hS : S ⊆ planarQuadrant)
    (hfPos : ContDiffOn ℝ 2 fPos planarQuadrant) (hfNeg : ContDiffOn ℝ 2 fNeg planarQuadrant)
    (hgPos : ContDiffOn ℝ 2 gPos planarQuadrant) (hgNeg : ContDiffOn ℝ 2 gNeg planarQuadrant)
    (hsum₁ : α₁ + β₁ = 1) (hsum₂ : α₂ + β₂ = 1)
    (hφ₁ : ∀ z ∈ S, ContDiffOn ℝ 3 (φ₁ z) (Ici 0)) (hφ₁0 : ∀ z ∈ S, φ₁ z 0 = 0)
    (hφ₁1 : ∀ z ∈ S, derivWithin (φ₁ z) (Ici 0) 0 = 1)
    (hφ₂ : ∀ z ∈ S, ContDiffOn ℝ 3 (φ₂ z) (Ici 0)) (hφ₂0 : ∀ z ∈ S, φ₂ z 0 = 0)
    (hφ₂1 : ∀ z ∈ S, derivWithin (φ₂ z) (Ici 0) 0 = 1)
    (hord : ∀ z ∈ S,
      let F := planarPopRHS fPos fNeg gPos gNeg
      (F z).1 * (iteratedDerivWithin 2 (φ₁ z) (Ici 0) 0 - 2 * β₁ * fNeg z) =
        (fderivWithin ℝ F planarQuadrant z (F z)).1 ∧
      (F z).2 * (iteratedDerivWithin 2 (φ₂ z) (Ici 0) 0 - 2 * β₂ * gNeg z) =
        (fderivWithin ℝ F planarQuadrant z (F z)).2) :
    IsSystemOrderAccurateOn 2 (planarPopRHS fPos fNeg gPos gNeg)
      (planarNSFDStep fPos fNeg gPos gNeg φ₁ φ₂ α₁ β₁ α₂ β₂) S := fun T hT z hz t ht ↦ by
  have htay := systemTaylor_two_isBigO_of_isLocalForwardODESol hT
    (contDiffOn_planarPopRHS hfPos hfNeg hgPos hgNeg) (hz.mono_domain hS) ht
  have hzt : z t ∈ S := hz.mem_domain (Ico_subset_Icc_self ht)
  have hstep := planarNSFDStep_taylor_isBigO (fPos := fPos) (fNeg := fNeg) (gPos := gPos)
    (gNeg := gNeg) hsum₁ hsum₂ (hφ₁ (z t) hzt) (hφ₁0 (z t) hzt) (hφ₁1 (z t) hzt)
    (hφ₂ (z t) hzt) (hφ₂0 (z t) hzt) (hφ₂1 (z t) hzt)
  obtain ⟨he1, he2⟩ := hord (z t) hzt
  have hvec : ((planarPopRHS fPos fNeg gPos gNeg (z t)).1 *
        (iteratedDerivWithin 2 (φ₁ (z t)) (Ici 0) 0 - 2 * β₁ * fNeg (z t)),
      (planarPopRHS fPos fNeg gPos gNeg (z t)).2 *
        (iteratedDerivWithin 2 (φ₂ (z t)) (Ici 0) 0 - 2 * β₂ * gNeg (z t))) =
      fderivWithin ℝ (planarPopRHS fPos fNeg gPos gNeg) planarQuadrant (z t)
        (planarPopRHS fPos fNeg gPos gNeg (z t)) := Prod.ext he1 he2
  have hstep' : Asymptotics.IsBigO (𝓝[>] (0 : ℝ))
      (fun h ↦ planarNSFDStep fPos fNeg gPos gNeg φ₁ φ₂ α₁ β₁ α₂ β₂ h (z t) -
        (z t + h • planarPopRHS fPos fNeg gPos gNeg (z t) +
          (h ^ 2 / 2) • fderivWithin ℝ (planarPopRHS fPos fNeg gPos gNeg)
            planarQuadrant (z t) (planarPopRHS fPos fNeg gPos gNeg (z t))))
      (fun h ↦ h ^ 3) := by simpa only [hvec] using hstep
  refine (htay.sub hstep').congr' (Eventually.of_forall fun h ↦ ?_) EventuallyEq.rfl; abel_nf

/-- **Sharp necessity of the planar NSFD second-order condition**: at any `z₀` admitting a local
forward ODE solution on `[0, δ]` (`δ > 0`) staying in `S ⊆ planarQuadrant`, second-order accuracy
of `planarNSFDStep` on `S` forces both outer-factor-weighted second-order identities at `z₀`. -/
theorem planarNSFDStep_order_two_eq_at {fPos fNeg gPos gNeg : (ℝ × ℝ) → ℝ}
    {φ₁ φ₂ : (ℝ × ℝ) → ℝ → ℝ} {α₁ β₁ α₂ β₂ : ℝ} {S : Set (ℝ × ℝ)} {z₀ : ℝ × ℝ} {δ : ℝ}
    (hS : S ⊆ planarQuadrant)
    (hfPos : ContDiffOn ℝ 2 fPos planarQuadrant) (hfNeg : ContDiffOn ℝ 2 fNeg planarQuadrant)
    (hgPos : ContDiffOn ℝ 2 gPos planarQuadrant) (hgNeg : ContDiffOn ℝ 2 gNeg planarQuadrant)
    (hsum₁ : α₁ + β₁ = 1) (hsum₂ : α₂ + β₂ = 1)
    (hφ₁ : ContDiffOn ℝ 3 (φ₁ z₀) (Ici 0)) (hφ₁0 : φ₁ z₀ 0 = 0)
    (hφ₁1 : derivWithin (φ₁ z₀) (Ici 0) 0 = 1)
    (hφ₂ : ContDiffOn ℝ 3 (φ₂ z₀) (Ici 0)) (hφ₂0 : φ₂ z₀ 0 = 0)
    (hφ₂1 : derivWithin (φ₂ z₀) (Ici 0) 0 = 1)
    (hδ : 0 < δ) {z : ℝ → ℝ × ℝ}
    (hz : ODE.IsLocalForwardODESol (planarPopRHS fPos fNeg gPos gNeg) S z₀ δ z)
    (hacc : IsSystemOrderAccurateOn 2 (planarPopRHS fPos fNeg gPos gNeg)
      (planarNSFDStep fPos fNeg gPos gNeg φ₁ φ₂ α₁ β₁ α₂ β₂) S) :
    let F := planarPopRHS fPos fNeg gPos gNeg
    (F z₀).1 * (iteratedDerivWithin 2 (φ₁ z₀) (Ici 0) 0 - 2 * β₁ * fNeg z₀) =
      (fderivWithin ℝ F planarQuadrant z₀ (F z₀)).1 ∧
    (F z₀).2 * (iteratedDerivWithin 2 (φ₂ z₀) (Ici 0) 0 - 2 * β₂ * gNeg z₀) =
      (fderivWithin ℝ F planarQuadrant z₀ (F z₀)).2 := by
  intro F
  have hz_orig : ODE.IsLocalForwardODESol F S (z 0) δ z := by rwa [hz.apply_zero]
  have htay := systemTaylor_two_isBigO_of_isLocalForwardODESol hδ
    (contDiffOn_planarPopRHS hfPos hfNeg hgPos hgNeg) (hz_orig.mono_domain hS) ⟨le_rfl, hδ⟩
  have hacc0 := hacc δ hδ z hz_orig 0 ⟨le_rfl, hδ⟩
  rw [hz.apply_zero] at htay hacc0
  have hstep := planarNSFDStep_taylor_isBigO (fPos := fPos) (fNeg := fNeg) (gPos := gPos)
    (gNeg := gNeg) hsum₁ hsum₂ hφ₁ hφ₁0 hφ₁1 hφ₂ hφ₂0 hφ₂1
  let D : ℝ × ℝ := fderivWithin ℝ F planarQuadrant z₀ (F z₀) -
    ((F z₀).1 * (iteratedDerivWithin 2 (φ₁ z₀) (Ici 0) 0 - 2 * β₁ * fNeg z₀),
     (F z₀).2 * (iteratedDerivWithin 2 (φ₂ z₀) (Ici 0) 0 - 2 * β₂ * gNeg z₀))
  have hD_bigO : Asymptotics.IsBigO (𝓝[>] (0 : ℝ)) (fun h ↦ (h ^ 2 / 2) • D) (fun h ↦ h ^ 3) := by
    refine ((hacc0.sub htay).add hstep).congr' (Eventually.of_forall fun h ↦ ?_) EventuallyEq.rfl
    simp only [D, smul_sub]; abel
  have hlim : Tendsto (fun h : ℝ ↦ (2 * h⁻¹ ^ 2) • ((h ^ 2 / 2) • D)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (((Asymptotics.isBigO_refl (fun h : ℝ ↦ 2 * h⁻¹ ^ 2) _).smul hD_bigO).congr' EventuallyEq.rfl
      (by filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
          change 2 * h⁻¹ ^ 2 * h ^ 3 = 2 * h; field_simp)).trans_tendsto
      (by simpa using
        (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto (0 : ℝ))).const_mul 2)
  have hD_zero : D = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr' (by
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    rw [smul_smul, show 2 * h⁻¹ ^ 2 * (h ^ 2 / 2) = 1 by field_simp, one_smul])) hlim
  have hEq := (sub_eq_zero.mp hD_zero).symm
  exact ⟨congrArg Prod.fst hEq, congrArg Prod.snd hEq⟩

/-- Positive smooth second-order exponential denominator `(1 - exp(-r * h)) / r` (and `h` when
`r = 0`) matching `φ(0) = 0`, `φ'(0) = 1`, and `φ''(0) = -r`. -/
noncomputable def planarExpSecondOrderDenom (r h : ℝ) : ℝ :=
  if r = 0 then h else (1 - Real.exp (-r * h)) / r
theorem planarExpSecondOrderDenom_def (r h : ℝ) :
    planarExpSecondOrderDenom r h = if r = 0 then h else (1 - Real.exp (-r * h)) / r := rfl
@[simp, grind =] theorem planarExpSecondOrderDenom_zero_rate (h : ℝ) :
    planarExpSecondOrderDenom 0 h = h := ite_eq_left rfl
/-- Closed form of `planarExpSecondOrderDenom` for nonzero rate `r ≠ 0`. -/
theorem planarExpSecondOrderDenom_of_ne {r : ℝ} (hr : r ≠ 0) (h : ℝ) :
    planarExpSecondOrderDenom r h = (1 - Real.exp (-r * h)) / r := ite_eq_right hr
/-- Strict positivity of `planarExpSecondOrderDenom r h` for `h > 0`. -/
theorem planarExpSecondOrderDenom_pos {r h : ℝ} (hh : 0 < h) :
    0 < planarExpSecondOrderDenom r h := by
  by_cases hr : r = 0
  · simpa [planarExpSecondOrderDenom_def, hr] using hh
  · rw [planarExpSecondOrderDenom_of_ne hr]
    rcases lt_or_gt_of_ne hr with hr_neg | hr_pos
    · have hexp : 1 < Real.exp (-r * h) := Real.one_lt_exp_iff.mpr (by nlinarith)
      exact div_pos_of_neg_of_neg (by linarith) hr_neg
    · exact div_pos (by linarith [Real.exp_lt_one_iff.mpr (by nlinarith : -r * h < 0)]) hr_pos
/-- `C³` smoothness of `planarExpSecondOrderDenom r`. -/
theorem contDiff_planarExpSecondOrderDenom (r : ℝ) :
    ContDiff ℝ 3 (planarExpSecondOrderDenom r) := by
  by_cases hr : r = 0
  · rw [show planarExpSecondOrderDenom r = id from funext fun h ↦ by
      simp [planarExpSecondOrderDenom_def, hr]]; exact contDiff_id
  · rw [show planarExpSecondOrderDenom r = fun h ↦ (1 - Real.exp (-r * h)) / r from
      funext (planarExpSecondOrderDenom_of_ne hr)]
    exact (contDiff_const.sub ((contDiff_const.mul contDiff_id).exp)).div_const r
/-- Vanishing of `planarExpSecondOrderDenom r` at `h = 0`. -/
theorem planarExpSecondOrderDenom_apply_zero (r : ℝ) : planarExpSecondOrderDenom r 0 = 0 := by
  by_cases hr : r = 0 <;> simp [planarExpSecondOrderDenom_def, hr]

private lemma derivWithin_planarExpSecondOrderDenom (r : ℝ) :
    EqOn (derivWithin (planarExpSecondOrderDenom r) (Ici 0))
      (fun h ↦ Real.exp (-r * h)) (Ici 0) := by
  intro h hh
  by_cases hr : r = 0
  · rw [show planarExpSecondOrderDenom r = id from funext fun s ↦ by
      simp [planarExpSecondOrderDenom_def, hr], hr]
    simpa using (hasDerivAt_id h).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 h hh)
  · rw [show planarExpSecondOrderDenom r = fun s ↦ (1 - Real.exp (-r * s)) / r from
      funext (planarExpSecondOrderDenom_of_ne hr)]
    have hlin : HasDerivAt (fun s : ℝ ↦ -r * s) (-r) h := by
      simpa using (hasDerivAt_id h).const_mul (-r)
    exact ((((hasDerivAt_const h (1 : ℝ)).sub hlin.exp).div_const r).congr_deriv
      (by field_simp [hr]; ring)).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 h hh)
/-- Unit first right-derivative of `planarExpSecondOrderDenom r` at `h = 0`. -/
theorem derivWithin_planarExpSecondOrderDenom_zero (r : ℝ) :
    derivWithin (planarExpSecondOrderDenom r) (Ici 0) 0 = 1 := by
  simpa using derivWithin_planarExpSecondOrderDenom r le_rfl
/-- Second right-derivative `-r` of `planarExpSecondOrderDenom r` at `h = 0`. -/
theorem iteratedDerivWithin_two_planarExpSecondOrderDenom_zero (r : ℝ) :
    iteratedDerivWithin 2 (planarExpSecondOrderDenom r) (Ici 0) 0 = -r := by
  rw [iteratedDerivWithin_succ, iteratedDerivWithin_one,
    derivWithin_congr (derivWithin_planarExpSecondOrderDenom r)
      (derivWithin_planarExpSecondOrderDenom r le_rfl)]
  have hd2 : HasDerivAt (fun h : ℝ ↦ Real.exp (-r * h)) (-r) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-r)).exp
  exact hd2.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)

/-- **Nontrivial positive second-order planar NSFD witness**: for `x' = x(2 - 1)`, `y' = y(3 - 1)`
(`α₁ = α₂ = 0`, `β₁ = β₂ = 1`), `φ₁(z, h) = planarExpSecondOrderDenom (-3) h` and
`φ₂(z, h) = planarExpSecondOrderDenom (-4) h` yield a strictly positive, unconditionally
positivity-preserving, second-order accurate planar NSFD scheme on `planarQuadrant`. -/
theorem planarPopulation_secondOrder_positive_witness :
    let fPos : (ℝ × ℝ) → ℝ := fun _ ↦ 2; let fNeg : (ℝ × ℝ) → ℝ := fun _ ↦ 1
    let gPos : (ℝ × ℝ) → ℝ := fun _ ↦ 3; let gNeg : (ℝ × ℝ) → ℝ := fun _ ↦ 1
    let φ₁ : (ℝ × ℝ) → ℝ → ℝ := fun _ h ↦ planarExpSecondOrderDenom (-3) h
    let φ₂ : (ℝ × ℝ) → ℝ → ℝ := fun _ h ↦ planarExpSecondOrderDenom (-4) h
    (∀ z ∈ planarQuadrant, ∀ h > 0, 0 < φ₁ z h ∧ 0 < φ₂ z h) ∧
    IsPlanarPositivityPreserving (planarNSFDStep fPos fNeg gPos gNeg φ₁ φ₂ 0 1 0 1) ∧
    IsSystemOrderAccurateOn 2 (planarPopRHS fPos fNeg gPos gNeg)
      (planarNSFDStep fPos fNeg gPos gNeg φ₁ φ₂ 0 1 0 1) planarQuadrant := by
  intro fPos fNeg gPos gNeg φ₁ φ₂
  refine ⟨fun _ _ _ hh ↦ ⟨planarExpSecondOrderDenom_pos hh, planarExpSecondOrderDenom_pos hh⟩,
    isPlanarPositivityPreserving_planarNSFDStep le_rfl zero_le_one le_rfl zero_le_one
      (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
      (fun _ _ ↦ by norm_num) (fun _ _ _ hh ↦ (planarExpSecondOrderDenom_pos hh).le)
      (fun _ _ _ hh ↦ (planarExpSecondOrderDenom_pos hh).le), ?_⟩
  refine isSystemOrderAccurateOn_two_planarNSFDStep Subset.rfl contDiffOn_const contDiffOn_const
    contDiffOn_const contDiffOn_const (by norm_num) (by norm_num)
    (fun _ _ ↦ (contDiff_planarExpSecondOrderDenom (-3)).contDiffOn)
    (fun _ _ ↦ planarExpSecondOrderDenom_apply_zero (-3))
    (fun _ _ ↦ derivWithin_planarExpSecondOrderDenom_zero (-3))
    (fun _ _ ↦ (contDiff_planarExpSecondOrderDenom (-4)).contDiffOn)
    (fun _ _ ↦ planarExpSecondOrderDenom_apply_zero (-4))
    (fun _ _ ↦ derivWithin_planarExpSecondOrderDenom_zero (-4)) (fun z hz ↦ ?_)
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hF_deriv : HasFDerivAt (planarPopRHS fPos fNeg gPos gNeg) L z :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.congr_of_eventuallyEq
      (Eventually.of_forall fun p : ℝ × ℝ ↦ by change p.1 * (2 - 1 : ℝ) = p.1; ring)).prodMk
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_smul (2 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun p : ℝ × ℝ ↦ by change p.2 * (3 - 1 : ℝ) = (2 : ℝ) * p.2; ring))
  dsimp only
  rw [hF_deriv.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_planarQuadrant z hz),
    iteratedDerivWithin_two_planarExpSecondOrderDenom_zero,
    iteratedDerivWithin_two_planarExpSecondOrderDenom_zero]
  simp only [planarPopRHS_apply, fPos, fNeg, gPos, gNeg, L, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_apply, smul_eq_mul]
  constructor <;> ring

/-- **Unfactored planar second-derivative condition fails second-order accuracy**: for the linear
decoupled planar system `x' = x(2 - 1) = x`, `y' = y(2 - 1) = y` (`α₁ = α₂ = 0`, `β₁ = β₂ = 1`),
the positive smooth denominators `φ₁(z, h) = planarExpSecondOrderDenom (2 - z.1) h` and
`φ₂(z, h) = planarExpSecondOrderDenom (2 - z.2) h` satisfy `φᵢ(z, 0) = 0`, `∂φᵢ/∂h(z, 0) = 1`,
`∂²φ₁/∂h²(z, 0) = (DF(z)(F z)).1 - 2 fNeg(z)`, and
`∂²φ₂/∂h²(z, 0) = (DF(z)(F z)).2 - 2 gNeg(z)` globally on `planarQuadrant`, yet `planarNSFDStep`
is not second-order accurate on `planarQuadrant` (tested along `t ↦ (2 * exp t, 2 * exp t)`). -/
theorem planarLinearDecoupled_theorem3_counterexample :
    let fPos : (ℝ × ℝ) → ℝ := fun _ ↦ 2; let fNeg : (ℝ × ℝ) → ℝ := fun _ ↦ 1
    let gPos : (ℝ × ℝ) → ℝ := fun _ ↦ 2; let gNeg : (ℝ × ℝ) → ℝ := fun _ ↦ 1
    let F := planarPopRHS fPos fNeg gPos gNeg
    let φ₁ : (ℝ × ℝ) → ℝ → ℝ := fun z h ↦ planarExpSecondOrderDenom (2 - z.1) h
    let φ₂ : (ℝ × ℝ) → ℝ → ℝ := fun z h ↦ planarExpSecondOrderDenom (2 - z.2) h
    (∀ z ∈ planarQuadrant, ∀ h > 0, 0 < φ₁ z h ∧ 0 < φ₂ z h) ∧
    (∀ z ∈ planarQuadrant, φ₁ z 0 = 0 ∧ derivWithin (φ₁ z) (Ici 0) 0 = 1 ∧
      iteratedDerivWithin 2 (φ₁ z) (Ici 0) 0 =
        (fderivWithin ℝ F planarQuadrant z (F z)).1 - 2 * (1 : ℝ) * fNeg z) ∧
    (∀ z ∈ planarQuadrant, φ₂ z 0 = 0 ∧ derivWithin (φ₂ z) (Ici 0) 0 = 1 ∧
      iteratedDerivWithin 2 (φ₂ z) (Ici 0) 0 =
        (fderivWithin ℝ F planarQuadrant z (F z)).2 - 2 * (1 : ℝ) * gNeg z) ∧
    ¬ IsSystemOrderAccurateOn 2 F
      (planarNSFDStep fPos fNeg gPos gNeg φ₁ φ₂ 0 1 0 1) planarQuadrant := by
  intro fPos fNeg gPos gNeg F φ₁ φ₂
  have hF_eq : ∀ z : ℝ × ℝ, F z = z := fun z ↦ by
    ext <;> simp only [F, planarPopRHS_apply, fPos, fNeg, gPos, gNeg] <;> ring
  have hfd_eq : ∀ z ∈ planarQuadrant,
      fderivWithin ℝ F planarQuadrant z = ContinuousLinearMap.id ℝ (ℝ × ℝ) := fun z hz ↦ by
    rw [show F = id from funext hF_eq]
    exact (hasFDerivAt_id z).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_planarQuadrant z hz)
  refine ⟨fun _ _ _ hh ↦ ⟨planarExpSecondOrderDenom_pos hh, planarExpSecondOrderDenom_pos hh⟩,
    fun z hz ↦ ⟨planarExpSecondOrderDenom_apply_zero _,
      derivWithin_planarExpSecondOrderDenom_zero _, by
        rw [iteratedDerivWithin_two_planarExpSecondOrderDenom_zero, hfd_eq z hz]
        simp [hF_eq, fNeg]⟩,
    fun z hz ↦ ⟨planarExpSecondOrderDenom_apply_zero _,
      derivWithin_planarExpSecondOrderDenom_zero _, by
        rw [iteratedDerivWithin_two_planarExpSecondOrderDenom_zero, hfd_eq z hz]
        simp [hF_eq, gNeg]⟩,
    fun hacc ↦ ?_⟩
  have htraj : ODE.IsLocalForwardODESol F planarQuadrant (2, 2) 1
      (fun t ↦ (2 * Real.exp t, 2 * Real.exp t)) :=
    ⟨zero_le_one, by simp,
      fun t _ ↦ mem_planarQuadrant_iff.mpr ⟨by positivity, by positivity⟩, fun t _ ↦ by
      have hd : HasDerivWithinAt (fun s : ℝ ↦ 2 * Real.exp s) (2 * Real.exp t) (Icc 0 1) t := by
        simpa using ((Real.hasDerivAt_exp t).const_mul 2).hasDerivWithinAt
      rw [hF_eq]; exact hd.prodMk hd⟩
  have h1 := (planarNSFDStep_order_two_eq_at Subset.rfl contDiffOn_const contDiffOn_const
    contDiffOn_const contDiffOn_const (by norm_num) (by norm_num)
    ((contDiff_planarExpSecondOrderDenom _).contDiffOn) (planarExpSecondOrderDenom_apply_zero _)
    (derivWithin_planarExpSecondOrderDenom_zero _)
    ((contDiff_planarExpSecondOrderDenom _).contDiffOn) (planarExpSecondOrderDenom_apply_zero _)
    (derivWithin_planarExpSecondOrderDenom_zero _) zero_lt_one htraj hacc).1
  change (F (2, 2)).1 * (iteratedDerivWithin 2 (φ₁ (2, 2)) (Ici 0) 0 - 2 * 1 * fNeg (2, 2)) =
    (fderivWithin ℝ F planarQuadrant (2, 2) (F (2, 2))).1 at h1
  rw [iteratedDerivWithin_two_planarExpSecondOrderDenom_zero,
    hfd_eq (2, 2) ⟨by norm_num, by norm_num⟩, ContinuousLinearMap.id_apply, hF_eq] at h1
  norm_num [fNeg] at h1

/-- **Coupled Lotka–Volterra nullcline obstruction to second-order accuracy**: for
`x' = x(1 - y)`, `y' = y(x - 1)` at `z₀ = (2, 1) ∈ planarQuadrant`, a local forward ODE solution
in `planarQuadrant` exists starting at `(2, 1)`, yet for **any** `φ₁, φ₂` and weights with
`α₁ + β₁ = 1`, `planarNSFDStep` is not second-order accurate on `planarQuadrant` because
`(planarNSFDStep ... h (2, 1)).1 ∈ {0, 2}` whereas `x''(0) = -2 ≠ 0`. -/
theorem planarLotkaVolterra_nullcline_obstruction :
    let fPos : (ℝ × ℝ) → ℝ := fun _ ↦ 1; let fNeg : (ℝ × ℝ) → ℝ := fun z ↦ z.2
    let gPos : (ℝ × ℝ) → ℝ := fun z ↦ z.1; let gNeg : (ℝ × ℝ) → ℝ := fun _ ↦ 1
    let F := planarPopRHS fPos fNeg gPos gNeg
    (∃ δ > (0 : ℝ), ∃ z : ℝ → ℝ × ℝ, ODE.IsLocalForwardODESol F planarQuadrant (2, 1) δ z) ∧
    ∀ (φ₁ φ₂ : (ℝ × ℝ) → ℝ → ℝ) (α₁ β₁ α₂ β₂ : ℝ), α₁ + β₁ = 1 →
      ¬ IsSystemOrderAccurateOn 2 F
        (planarNSFDStep fPos fNeg gPos gNeg φ₁ φ₂ α₁ β₁ α₂ β₂) planarQuadrant := by
  intro fPos fNeg gPos gNeg F
  have hF_smooth : ContDiff ℝ 2 F :=
    (contDiff_fst.mul (contDiff_const.sub contDiff_snd)).prodMk
      (contDiff_snd.mul (contDiff_fst.sub contDiff_const))
  have hF_lip : LocallyLipschitzOn (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) F := fun z _ ↦
    let ⟨K, U, hU, hK⟩ := (hF_smooth.of_le one_le_two).contDiffAt (x := z) |>.exists_lipschitzOnWith
    ⟨K, U, mem_nhdsWithin_of_mem_nhds hU, hK⟩
  obtain ⟨δ, hδ, z, hz_open⟩ := ODE.exists_localForwardODESol (isOpen_Ioi.prod isOpen_Ioi) hF_lip
    (⟨by norm_num, by norm_num⟩ : ((2, 1) : ℝ × ℝ) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))
  have hz_quad : ODE.IsLocalForwardODESol F planarQuadrant (2, 1) δ z :=
    hz_open.mono_domain (prod_mono Ioi_subset_Ici_self Ioi_subset_Ici_self)
  refine ⟨⟨δ, hδ, z, hz_quad⟩, fun φ₁ φ₂ α₁ β₁ α₂ β₂ hsum₁ hacc ↦ ?_⟩
  have hF_z₀ : F (2, 1) = (0, 1) := by ext <;> norm_num [F, fPos, fNeg, gPos, gNeg]
  have hF_fderiv : HasFDerivAt F (((-2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)) (2, 1) :=
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.mul
      ((hasFDerivAt_const (1 : ℝ) (2, 1)).sub
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)).congr_fderiv (by ext <;> simp)).prodMk
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.mul
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.sub
          (hasFDerivAt_const (1 : ℝ) (2, 1)))).congr_fderiv (by ext <;> simp; ring))
  have hz_orig : ODE.IsLocalForwardODESol F planarQuadrant (z 0) δ z := by rwa [hz_quad.apply_zero]
  have htay := systemTaylor_two_isBigO_of_isLocalForwardODESol hδ hF_smooth.contDiffOn
    hz_orig ⟨le_rfl, hδ⟩
  have hacc0 := hacc δ hδ z hz_orig 0 ⟨le_rfl, hδ⟩
  rw [hz_quad.apply_zero] at htay hacc0
  have hfd_val : (fderivWithin ℝ F planarQuadrant (2, 1) (0, 1)).1 = -2 := by
    rw [← hF_z₀, hF_fderiv.hasFDerivWithinAt.fderivWithin
      (uniqueDiffOn_planarQuadrant _ ⟨by norm_num, by norm_num⟩), hF_z₀]; simp
  have hstep1 : ∀ h : ℝ,
      (planarNSFDStep fPos fNeg gPos gNeg φ₁ φ₂ α₁ β₁ α₂ β₂ h (2, 1)).1 = 2 ∨
      (planarNSFDStep fPos fNeg gPos gNeg φ₁ φ₂ α₁ β₁ α₂ β₂ h (2, 1)).1 = 0 := fun h ↦ by
    simp only [planarNSFDStep_apply, fPos, fNeg, mul_one]
    by_cases hd : 1 + φ₁ (2, 1) h * β₁ = 0
    · right; simp [hd]
    · left; rw [div_eq_iff hd]; linear_combination -2 * φ₁ (2, 1) h * hsum₁
  have htay1 : Asymptotics.IsBigO (𝓝[>] (0 : ℝ))
      (fun h ↦ (z h).1 - (2 - h ^ 2)) (fun h ↦ h ^ 3) := by
    refine (((ContinuousLinearMap.fst ℝ ℝ ℝ).isBigO_comp _ _).trans htay).congr'
      (Eventually.of_forall fun h ↦ ?_) EventuallyEq.rfl
    simp only [ContinuousLinearMap.coe_fst', zero_add, hF_z₀]
    change (z h).1 - (2 + h * 0 + (h ^ 2 / 2) * (fderivWithin ℝ F planarQuadrant (2, 1) (0, 1)).1) =
      (z h).1 - (2 - h ^ 2)
    rw [hfd_val]; ring
  have hdiff : Asymptotics.IsBigO (𝓝[>] (0 : ℝ))
      (fun h ↦ (2 - h ^ 2) - (planarNSFDStep fPos fNeg gPos gNeg φ₁ φ₂ α₁ β₁ α₂ β₂ h (2, 1)).1)
      (fun h ↦ h ^ 3) :=
    ((((ContinuousLinearMap.fst ℝ ℝ ℝ).isBigO_comp _ _).trans hacc0).sub htay1).congr'
      (Eventually.of_forall fun h ↦ by
        simp only [ContinuousLinearMap.coe_fst', Prod.fst_sub, zero_add]; ring)
      EventuallyEq.rfl
  have hlim : Tendsto
      (fun h ↦ h⁻¹ ^ 2 * ((2 - h ^ 2) -
        (planarNSFDStep fPos fNeg gPos gNeg φ₁ φ₂ α₁ β₁ α₂ β₂ h (2, 1)).1))
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (((Asymptotics.isBigO_refl (fun h : ℝ ↦ h⁻¹ ^ 2) _).mul hdiff).congr' EventuallyEq.rfl
      (by filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
          change h⁻¹ ^ 2 * h ^ 3 = h; field_simp)).trans_tendsto
      (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto (0 : ℝ)))
  obtain ⟨h, hh_ioo, hh_lt⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT zero_lt_one)).and
    (hlim.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2)))).exists
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hh_ioo.1) 2)] at hh_lt
  have hh_abs : |(2 - h ^ 2) -
      (planarNSFDStep fPos fNeg gPos gNeg φ₁ φ₂ α₁ β₁ α₂ β₂ h (2, 1)).1| < h ^ 2 / 2 := by
    have hmul := mul_lt_mul_of_pos_left hh_lt (sq_pos_of_pos hh_ioo.1)
    rwa [← mul_assoc, inv_pow, mul_inv_cancel₀ (sq_pos_of_pos hh_ioo.1).ne', one_mul,
      mul_one_div] at hmul
  rcases hstep1 h with hs2 | hs0
  · rw [hs2, show (2 - h ^ 2) - 2 = -(h ^ 2) by ring, abs_neg,
      abs_of_pos (sq_pos_of_pos hh_ioo.1)] at hh_abs
    linarith [sq_pos_of_pos hh_ioo.1]
  · rw [hs0, sub_zero] at hh_abs
    nlinarith [le_abs_self (2 - h ^ 2), hh_ioo.1, hh_ioo.2]

end PlanarPopulationNSFD

/-! ### 3. Discrete Planar Local Asymptotic Stability, Jury Criterion, and Step-Scale Thresholds -/

section PlanarDiscreteStability

private lemma planar_jury_quad_lyapunov (M : Matrix (Fin 2) (Fin 2) ℝ)
    (htr : |M.trace| < 1 + M.det) (hdet : M.det < 1) :
    ∃ (c₁ c₂ q : ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ),
      0 < c₁ ∧ 0 < c₂ ∧ q ∈ Ioo (0 : ℝ) 1 ∧ Pᵀ = P ∧
      (∀ v : Fin 2 → ℝ, c₁ * (v 0 ^ 2 + v 1 ^ 2) ≤ v ⬝ᵥ (P *ᵥ v)) ∧
      (∀ v : Fin 2 → ℝ, v ⬝ᵥ (P *ᵥ v) ≤ c₂ * (v 0 ^ 2 + v 1 ^ 2)) ∧
      (∀ v : Fin 2 → ℝ, (M *ᵥ v) ⬝ᵥ (P *ᵥ (M *ᵥ v)) ≤ q * (v ⬝ᵥ (P *ᵥ v))) := by
  let a := M 0 0; let b := M 0 1; let c := M 1 0; let d := M 1 1
  let τ := a + d; let Δ := a * d - b * c
  have hτ : |τ| < 1 + Δ := by simpa [τ, Δ, Matrix.trace_fin_two, Matrix.det_fin_two] using htr
  have hΔ : Δ < 1 := by simpa [Δ, Matrix.det_fin_two] using hdet
  have hτ_bds := abs_lt.mp hτ
  have h1mΔ : 0 < 1 - Δ := by linarith
  have h1pΔ : 0 < 1 + Δ := by linarith
  have hgap : 0 < (1 + Δ) ^ 2 - τ ^ 2 := by nlinarith
  have h1mΔ2 : 0 < 1 - Δ ^ 2 := by nlinarith
  let x : ℝ := (1 + Δ) + (Δ - 1) * τ ^ 2; let y : ℝ := -τ * Δ; let z : ℝ := 1 + Δ
  let P : Matrix (Fin 2) (Fin 2) ℝ := x • 1 + y • (M + Mᵀ) + z • (Mᵀ * M)
  let D : ℝ := (1 - Δ) * ((1 + Δ) ^ 2 - τ ^ 2); have hD_pos : 0 < D := mul_pos h1mΔ hgap
  have hP_symm : Pᵀ = P := by
    simp [P, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul, add_comm]
  have hP_stein : P - Mᵀ * P * M = D • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, D, x, y, z, τ, Δ, a, b, c, d, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hP_trace :
      P.trace = (1 - Δ) * ((1 + Δ) ^ 2 - τ ^ 2 + (1 - Δ ^ 2)) + (1 + Δ) * (b - c) ^ 2 := by
    simp [P, x, y, z, τ, Δ, a, b, c, d, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hP_det : P.det = ((1 - Δ) ^ 2 + (b - c) ^ 2) * ((1 + Δ) ^ 2 - τ ^ 2) := by
    simp [P, x, y, z, τ, Δ, a, b, c, d, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have htrP_pos : 0 < P.trace := by
    rw [hP_trace]
    linarith [mul_pos h1mΔ (add_pos hgap h1mΔ2), mul_nonneg h1pΔ.le (sq_nonneg (b - c))]
  have hdetP_pos : 0 < P.det := by
    rw [hP_det]; exact mul_pos (add_pos_of_pos_of_nonneg (sq_pos_of_pos h1mΔ) (sq_nonneg _)) hgap
  have h01 : P 1 0 = P 0 1 := congrFun (congrFun hP_symm 0) 1
  have h_upper : ∀ v : Fin 2 → ℝ, v ⬝ᵥ (P *ᵥ v) ≤ P.trace * (v 0 ^ 2 + v 1 ^ 2) := fun v ↦ by
    have hcomp : P.trace * (P.trace * (v 0 ^ 2 + v 1 ^ 2) - v ⬝ᵥ (P *ᵥ v)) =
        (P 1 1 * v 0 - P 0 1 * v 1) ^ 2 + (P 0 0 * v 1 - P 0 1 * v 0) ^ 2 +
          P.det * (v 0 ^ 2 + v 1 ^ 2) := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two,
        h01]; ring
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (by rw [hcomp]; positivity) htrP_pos)
  have h_lower : ∀ v : Fin 2 → ℝ, (P.det / P.trace) * (v 0 ^ 2 + v 1 ^ 2) ≤ v ⬝ᵥ (P *ᵥ v) :=
    fun v ↦ by
      have hcay : P.trace * (v ⬝ᵥ (P *ᵥ v)) - P.det * (v 0 ^ 2 + v 1 ^ 2) =
          (P 0 0 * v 0 + P 0 1 * v 1) ^ 2 + (P 1 0 * v 0 + P 1 1 * v 1) ^ 2 := by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two,
          h01]; ring
      rw [div_mul_eq_mul_div, div_le_iff₀ htrP_pos]
      linarith [sq_nonneg (P 0 0 * v 0 + P 0 1 * v 1), sq_nonneg (P 1 0 * v 0 + P 1 1 * v 1)]
  have h_step_eq : ∀ v : Fin 2 → ℝ,
      v ⬝ᵥ (P *ᵥ v) - (M *ᵥ v) ⬝ᵥ (P *ᵥ (M *ᵥ v)) = D * (v 0 ^ 2 + v 1 ^ 2) := fun v ↦ by
    rw [show (M *ᵥ v) ⬝ᵥ (P *ᵥ (M *ᵥ v)) = v ⬝ᵥ ((Mᵀ * P * M) *ᵥ v) by
        rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
          dotProduct_mulVec v Mᵀ (P *ᵥ (M *ᵥ v)), vecMul_transpose],
      show v ⬝ᵥ (P *ᵥ v) - v ⬝ᵥ ((Mᵀ * P * M) *ᵥ v) = v ⬝ᵥ ((P - Mᵀ * P * M) *ᵥ v) by
        rw [Matrix.sub_mulVec, dotProduct_sub], hP_stein, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    simp only [dotProduct, Fin.sum_univ_two]; ring
  have hD_lt_tr : D < P.trace := by
    rw [hP_trace]; dsimp [D]; linarith [mul_pos h1mΔ h1mΔ2, mul_nonneg h1pΔ.le (sq_nonneg (b - c))]
  refine ⟨P.det / P.trace, P.trace, 1 - D / P.trace, P, div_pos hdetP_pos htrP_pos, htrP_pos,
    ⟨sub_pos.mpr ((div_lt_one htrP_pos).mpr hD_lt_tr), sub_lt_self 1 (div_pos hD_pos htrP_pos)⟩,
    hP_symm, h_lower, h_upper, fun v ↦ ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (h_upper v) (div_nonneg hD_pos.le htrP_pos.le)
  rw [← mul_assoc, div_mul_cancel₀ _ htrP_pos.ne'] at h1; linarith [h_step_eq v]

/-- **Nonlinear planar discrete Lyapunov stability theorem (Jury / Schur–Cohn)**: if `zStar` is
a fixed point of `G : (ℝ × ℝ) → (ℝ × ℝ)` with Fréchet derivative `ODE.prodMatrixCLM M` at `zStar`
whose `2 × 2` Jacobian matrix `M` satisfies `|M.trace| < 1 + M.det` and `M.det < 1`, then
`Dynamics.IsDiscreteLocallyAsymptoticallyStable G zStar`. -/
theorem discretePlanarIsLAS_of_hasFDerivAt_jury {G : (ℝ × ℝ) → (ℝ × ℝ)}
    {M : Matrix (Fin 2) (Fin 2) ℝ} {zStar : ℝ × ℝ}
    (hfix : IsFixedPt G zStar) (hG' : HasFDerivAt G (ODE.prodMatrixCLM M) zStar)
    (htr : |M.trace| < 1 + M.det) (hdet : M.det < 1) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable G zStar := by
  obtain ⟨c₁, c₂, q, P, hc₁, hc₂, hq, hPsymm, hlow, hup, hdec⟩ :=
    planar_jury_quad_lyapunov M htr hdet
  let γ : ℝ := (1 + q) / 2; have hγ_pos : 0 < γ := by dsimp [γ]; linarith [hq.1]
  have hγ_lt : γ < 1 := by dsimp [γ]; linarith [hq.2]
  let t : ℝ := (1 - q) / 4; have ht : 0 < t := by dsimp [t]; linarith [hq.2]
  let K : ℝ := (1 + t⁻¹) * (2 * c₂); have hK_pos : 0 < K := by positivity
  let η : ℝ := min 1 (t * c₁ / K)
  have hη : 0 < η := lt_min zero_lt_one (div_pos (mul_pos ht hc₁) hK_pos)
  obtain ⟨ρ, hρ, hρ_ball⟩ := Metric.eventually_nhds_iff.mp
    ((Asymptotics.isLittleO_iff.mp hG'.isLittleO) hη)
  let toVec : (ℝ × ℝ) → Fin 2 → ℝ := fun p i ↦ if i = 0 then p.1 else p.2
  have hnorm_vec : ∀ p : ℝ × ℝ, ‖p‖ ^ 2 ≤ toVec p 0 ^ 2 + toVec p 1 ^ 2 ∧
      toVec p 0 ^ 2 + toVec p 1 ^ 2 ≤ 2 * ‖p‖ ^ 2 := fun p ↦ by
    change (max |p.1| |p.2|) ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ 2 * (max |p.1| |p.2|) ^ 2
    refine ⟨by rcases max_cases |p.1| |p.2| with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm, sq_abs] <;>
        nlinarith [sq_nonneg p.1, sq_nonneg p.2],
      by nlinarith [sq_abs p.1, sq_abs p.2, abs_nonneg p.1, abs_nonneg p.2,
          le_max_left |p.1| |p.2|, le_max_right |p.1| |p.2|]⟩
  have hM_vec : ∀ p : ℝ × ℝ, toVec (ODE.prodMatrixCLM M p) = M *ᵥ toVec p := fun p ↦ by
    ext i; fin_cases i <;> simp [toVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h01 : P 0 1 = P 1 0 := congrFun (congrFun hPsymm 1) 0
  have hP_nn : ∀ v : Fin 2 → ℝ, 0 ≤ v ⬝ᵥ (P *ᵥ v) := fun v ↦
    (mul_nonneg hc₁.le (by positivity)).trans (hlow v)
  let V : (ℝ × ℝ) → ℝ := fun z ↦ toVec (z - zStar) ⬝ᵥ (P *ᵥ toVec (z - zStar))
  have hV_low : ∀ z : ℝ × ℝ, c₁ * ‖z - zStar‖ ^ 2 ≤ V z := fun z ↦
    (mul_le_mul_of_nonneg_left (hnorm_vec (z - zStar)).1 hc₁.le).trans (hlow _)
  have hV_up : ∀ z : ℝ × ℝ, V z ≤ 2 * c₂ * ‖z - zStar‖ ^ 2 := fun z ↦
    (hup _).trans ((mul_le_mul_of_nonneg_left (hnorm_vec (z - zStar)).2 hc₂.le).trans_eq (by ring))
  have hV_step : ∀ z : ℝ × ℝ, ‖z - zStar‖ < ρ → V (G z) ≤ γ * V z := fun z hz ↦ by
    let p : ℝ × ℝ := z - zStar; let e : ℝ × ℝ := G z - zStar - ODE.prodMatrixCLM M p
    have he_norm : ‖e‖ ≤ η * ‖p‖ := by
      simpa only [hfix.eq, p, e] using hρ_ball (y := z) (by rwa [dist_eq_norm])
    have hV_Gz : V (G z) = (M *ᵥ toVec p) ⬝ᵥ (P *ᵥ (M *ᵥ toVec p)) +
        2 * (toVec e ⬝ᵥ (P *ᵥ (M *ᵥ toVec p))) + toVec e ⬝ᵥ (P *ᵥ toVec e) := by
      dsimp [V]
      rw [show G z - zStar = ODE.prodMatrixCLM M p + e by dsimp [e]; abel,
        show toVec (ODE.prodMatrixCLM M p + e) = toVec (ODE.prodMatrixCLM M p) + toVec e
          from funext fun i ↦ by fin_cases i <;> rfl, hM_vec, Matrix.mulVec_add, dotProduct_add,
        add_dotProduct, add_dotProduct, show (M *ᵥ toVec p) ⬝ᵥ (P *ᵥ toVec e) =
          toVec e ⬝ᵥ (P *ᵥ (M *ᵥ toVec p)) by
          simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, h01]; ring]
      ring
    have h_amgm : 2 * (toVec e ⬝ᵥ (P *ᵥ (M *ᵥ toVec p))) ≤
        t * ((M *ᵥ toVec p) ⬝ᵥ (P *ᵥ (M *ᵥ toVec p))) + t⁻¹ * (toVec e ⬝ᵥ (P *ᵥ toVec e)) := by
      have hq0 := mul_nonneg (inv_pos.mpr ht).le (hP_nn (t • (M *ᵥ toVec p) - toVec e))
      rw [show (t • (M *ᵥ toVec p) - toVec e) ⬝ᵥ (P *ᵥ (t • (M *ᵥ toVec p) - toVec e)) =
          t ^ 2 * ((M *ᵥ toVec p) ⬝ᵥ (P *ᵥ (M *ᵥ toVec p))) -
            2 * t * (toVec e ⬝ᵥ (P *ᵥ (M *ᵥ toVec p))) + toVec e ⬝ᵥ (P *ᵥ toVec e) by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, h01]; ring] at hq0
      have hq1 : t⁻¹ * (t ^ 2 * ((M *ᵥ toVec p) ⬝ᵥ (P *ᵥ (M *ᵥ toVec p))) -
            2 * t * (toVec e ⬝ᵥ (P *ᵥ (M *ᵥ toVec p))) + toVec e ⬝ᵥ (P *ᵥ toVec e)) =
          t * ((M *ᵥ toVec p) ⬝ᵥ (P *ᵥ (M *ᵥ toVec p))) -
            2 * (toVec e ⬝ᵥ (P *ᵥ (M *ᵥ toVec p))) + t⁻¹ * (toVec e ⬝ᵥ (P *ᵥ toVec e)) := by
        field_simp [ht.ne']
      linarith
    have hVe_p : (1 + t⁻¹) * (toVec e ⬝ᵥ (P *ᵥ toVec e)) ≤ t * V z := by
      have hη1 : η ≤ 1 := min_le_left _ _
      have he2 : ‖e‖ ^ 2 ≤ η * ‖p‖ ^ 2 := (by
        simpa [mul_pow] using sq_le_sq'
          (by linarith [norm_nonneg e, mul_nonneg hη.le (norm_nonneg p)]) he_norm :
        ‖e‖ ^ 2 ≤ η ^ 2 * ‖p‖ ^ 2).trans (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _))
      have hVe : (1 + t⁻¹) * (toVec e ⬝ᵥ (P *ᵥ toVec e)) ≤ K * η * ‖p‖ ^ 2 := by
        have h1 : toVec e ⬝ᵥ (P *ᵥ toVec e) ≤ 2 * c₂ * (η * ‖p‖ ^ 2) :=
          (hup _).trans (by nlinarith [(hnorm_vec e).2])
        exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by dsimp [K]; ring)
      have hKη : K * η ≤ t * c₁ := by
        have h1 := mul_le_mul_of_nonneg_left (min_le_right 1 (t * c₁ / K)) hK_pos.le
        rwa [mul_div_cancel₀ _ hK_pos.ne'] at h1
      exact hVe.trans ((mul_le_mul_of_nonneg_right hKη (sq_nonneg _)).trans
        (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left (hV_low z) ht.le))
    have ht_dec : t * ((M *ᵥ toVec p) ⬝ᵥ (P *ᵥ (M *ᵥ toVec p))) ≤ t * V z :=
      mul_le_mul_of_nonneg_left ((hdec (toVec p)).trans
        (mul_le_of_le_one_left (hP_nn _) hq.2.le)) ht.le
    rw [hV_Gz]; dsimp [γ, t] at ht_dec hVe_p h_amgm ⊢; linarith [hdec (toVec p)]
  have hball_step : ∀ {r : ℝ}, 0 < r → r ≤ ρ → ∀ {z₀ : ℝ × ℝ},
      ‖z₀ - zStar‖ < Real.sqrt (c₁ / (2 * c₂)) * r →
      ∀ n : ℕ, V (G^[n] z₀) ≤ γ ^ n * V z₀ ∧ ‖G^[n] z₀ - zStar‖ < r := by
    intro r hr hrρ z₀ hz₀ n
    have hV0_lt : V z₀ < c₁ * r ^ 2 := by
      have hrad : 0 < Real.sqrt (c₁ / (2 * c₂)) * r :=
        mul_pos (Real.sqrt_pos.mpr (div_pos hc₁ (by positivity))) hr
      have hsq := sq_lt_sq' (by linarith [norm_nonneg (z₀ - zStar)]) hz₀
      rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
      exact (hV_up z₀).trans_lt ((mul_lt_mul_of_pos_left hsq (by positivity : 0 < 2 * c₂)).trans_eq
        (by field_simp [hc₂.ne']))
    induction n with
    | zero =>
      exact ⟨by simp, by simpa using lt_of_pow_lt_pow_left₀ 2 hr.le (by nlinarith [hV_low z₀])⟩
    | succ k ih =>
      have hV_next : V (G^[k + 1] z₀) ≤ γ ^ (k + 1) * V z₀ := by
        rw [iterate_succ_apply', pow_succ', mul_assoc]
        exact (hV_step _ (ih.2.trans_le hrρ)).trans (mul_le_mul_of_nonneg_left ih.1 hγ_pos.le)
      have hV_lt : V (G^[k + 1] z₀) < c₁ * r ^ 2 := hV_next.trans_lt
        ((mul_le_of_le_one_left (hP_nn _) (pow_le_one₀ hγ_pos.le hγ_lt.le)).trans_lt hV0_lt)
      exact ⟨hV_next, lt_of_pow_lt_pow_left₀ 2 hr.le (by nlinarith [hV_low (G^[k + 1] z₀)])⟩
  refine Dynamics.isDiscreteLocallyAsymptoticallyStable_iff_norm.mpr ⟨fun ε hε ↦
      ⟨Real.sqrt (c₁ / (2 * c₂)) * min ε ρ,
        mul_pos (Real.sqrt_pos.mpr (by positivity)) (lt_min hε hρ), fun z₀ hz₀ n ↦
          (hball_step (lt_min hε hρ) (min_le_right _ _) hz₀ n).2.trans_le (min_le_left _ _)⟩,
    Real.sqrt (c₁ / (2 * c₂)) * ρ, mul_pos (Real.sqrt_pos.mpr (by positivity)) hρ,
      fun z₀ hz₀ ↦ ?_⟩
  have hlim_sq : Tendsto (fun n : ℕ ↦ ‖G^[n] z₀ - zStar‖ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hγ_pos.le hγ_lt).mul_const (V z₀ / c₁))
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun n ↦ by
        have h1 := (hball_step hρ le_rfl hz₀ n).1
        rw [mul_div_assoc', le_div_iff₀ hc₁]; linarith [hV_low (G^[n] z₀)])
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hlim_sq

private lemma hasFDerivAt_planarNSFDStep_of_eq_zero {fPos fNeg gPos gNeg : (ℝ × ℝ) → ℝ}
    {φ₁ φ₂ : (ℝ × ℝ) → ℝ → ℝ} {α₁ β₁ α₂ β₂ h : ℝ} {zStar : ℝ × ℝ}
    {A : Matrix (Fin 2) (Fin 2) ℝ} {ψ₁ ψ₂ : ℝ}
    (hsum₁ : α₁ + β₁ = 1) (hsum₂ : α₂ + β₂ = 1)
    (heq : planarPopRHS fPos fNeg gPos gNeg zStar = 0)
    (hF' : HasFDerivAt (planarPopRHS fPos fNeg gPos gNeg) (ODE.prodMatrixCLM A) zStar)
    (hfNeg_diff : DifferentiableAt ℝ fNeg zStar) (hgNeg_diff : DifferentiableAt ℝ gNeg zStar)
    (hφ₁_diff : DifferentiableAt ℝ (fun z ↦ φ₁ z h) zStar)
    (hφ₂_diff : DifferentiableAt ℝ (fun z ↦ φ₂ z h) zStar)
    (hden₁ : 0 < 1 + φ₁ zStar h * β₁ * fNeg zStar)
    (hden₂ : 0 < 1 + φ₂ zStar h * β₂ * gNeg zStar)
    (hψ₁ : φ₁ zStar h / (1 + φ₁ zStar h * β₁ * fNeg zStar) = ψ₁)
    (hψ₂ : φ₂ zStar h / (1 + φ₂ zStar h * β₂ * gNeg zStar) = ψ₂) :
    IsFixedPt (planarNSFDStep fPos fNeg gPos gNeg φ₁ φ₂ α₁ β₁ α₂ β₂ h) zStar ∧
    HasFDerivAt (planarNSFDStep fPos fNeg gPos gNeg φ₁ φ₂ α₁ β₁ α₂ β₂ h)
      (ODE.prodMatrixCLM
        (Matrix.of ![![1 + ψ₁ * A 0 0, ψ₁ * A 0 1], ![ψ₂ * A 1 0, 1 + ψ₂ * A 1 1]])) zStar := by
  let F := planarPopRHS fPos fNeg gPos gNeg
  have hcoord : ∀ {φf negf fc : (ℝ × ℝ) → ℝ} {L : (ℝ × ℝ) →L[ℝ] ℝ} {β ψ : ℝ},
      DifferentiableAt ℝ φf zStar → DifferentiableAt ℝ negf zStar →
      0 < 1 + φf zStar * β * negf zStar → φf zStar / (1 + φf zStar * β * negf zStar) = ψ →
      fc zStar = 0 → HasFDerivAt fc L zStar →
      (∀ᶠ z in 𝓝 zStar, 1 + φf z * β * negf z ≠ 0) ∧
        HasFDerivAt (fun z ↦ φf z / (1 + φf z * β * negf z) * fc z) (ψ • L) zStar :=
    fun {φf negf fc L β ψ} hφd hnd hd0 hψ0 hfc0 hfc' ↦ by
      have hdd : DifferentiableAt ℝ (fun z ↦ 1 + φf z * β * negf z) zStar :=
        (differentiableAt_const 1).add ((hφd.mul_const β).mul hnd)
      have hwd : DifferentiableAt ℝ (fun z ↦ φf z / (1 + φf z * β * negf z)) zStar :=
        (hφd.fun_mul (hdd.fun_inv hd0.ne')).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ div_eq_mul_inv _ _)
      refine ⟨(hdd.continuousAt.eventually (Ioi_mem_nhds hd0)).mono fun _ hz ↦ hz.ne',
        (hwd.hasFDerivAt.mul hfc').congr_fderiv
          (ContinuousLinearMap.ext fun p ↦ by simp [hψ0, hfc0])⟩
  obtain ⟨hev1, hprod1⟩ := hcoord hφ₁_diff hfNeg_diff hden₁ hψ₁ (congrArg Prod.fst heq)
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp zStar hF')
  obtain ⟨hev2, hprod2⟩ := hcoord hφ₂_diff hgNeg_diff hden₂ hψ₂ (congrArg Prod.snd heq)
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp zStar hF')
  have hev : planarNSFDStep fPos fNeg gPos gNeg φ₁ φ₂ α₁ β₁ α₂ β₂ h =ᶠ[𝓝 zStar]
      fun z ↦ (z.1 + φ₁ z h / (1 + φ₁ z h * β₁ * fNeg z) * (F z).1,
        z.2 + φ₂ z h / (1 + φ₂ z h * β₂ * gNeg z) * (F z).2) := by
    filter_upwards [hev1, hev2] with z hz1 hz2
    rw [planarNSFDStep_eq_add_div hsum₁ hsum₂ hz1 hz2]; ext <;> dsimp [F] <;> ring
  refine ⟨by
      change planarNSFDStep fPos fNeg gPos gNeg φ₁ φ₂ α₁ β₁ α₂ β₂ h zStar = zStar
      rw [planarNSFDStep_eq_add_div hsum₁ hsum₂ hden₁.ne' hden₂.ne',
        congrArg Prod.fst heq, congrArg Prod.snd heq]; simp,
    ((((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.add hprod1).prodMk
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.add hprod2)).congr_fderiv
        ?_).congr_of_eventuallyEq hev⟩
  apply ContinuousLinearMap.ext; intro p; ext <;> simp [ODE.prodMatrixCLM_apply] <;> ring

/-- **Planar NSFD local asymptotic stability threshold**: let `F = planarPopRHS fPos fNeg gPos gNeg`
have a Hurwitz-stable equilibrium `zStar` (`F zStar = 0`, Fréchet derivative `ODE.prodMatrixCLM A`
at `zStar` with `A.trace < 0` and `0 < A.det`). Under `α₁ + β₁ = 1`, `α₂ + β₂ = 1`,
differentiability of `fNeg, gNeg, φ₁ · h, φ₂ · h` at `zStar`, positive denominators at `zStar`,
and matched effective step scale
`ψ = φ₁ zStar h / (1 + φ₁ zStar h * β₁ * fNeg zStar)`
`= φ₂ zStar h / (1 + φ₂ zStar h * β₂ * gNeg zStar)`
satisfying `0 < ψ < min (-A.trace / A.det) (-2 / A.trace)`, `zStar` is discrete locally
asymptotically stable for `planarNSFDStep fPos fNeg gPos gNeg φ₁ φ₂ α₁ β₁ α₂ β₂ h`. -/
theorem discretePlanarIsLAS_planarNSFDStep_threshold {fPos fNeg gPos gNeg : (ℝ × ℝ) → ℝ}
    {φ₁ φ₂ : (ℝ × ℝ) → ℝ → ℝ} {α₁ β₁ α₂ β₂ h : ℝ} {zStar : ℝ × ℝ}
    {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hsum₁ : α₁ + β₁ = 1) (hsum₂ : α₂ + β₂ = 1)
    (heq : planarPopRHS fPos fNeg gPos gNeg zStar = 0)
    (hF' : HasFDerivAt (planarPopRHS fPos fNeg gPos gNeg) (ODE.prodMatrixCLM A) zStar)
    (htr : A.trace < 0) (hdet : 0 < A.det)
    (hfNeg_diff : DifferentiableAt ℝ fNeg zStar) (hgNeg_diff : DifferentiableAt ℝ gNeg zStar)
    (hφ₁_diff : DifferentiableAt ℝ (fun z ↦ φ₁ z h) zStar)
    (hφ₂_diff : DifferentiableAt ℝ (fun z ↦ φ₂ z h) zStar)
    (hden₁ : 0 < 1 + φ₁ zStar h * β₁ * fNeg zStar)
    (hden₂ : 0 < 1 + φ₂ zStar h * β₂ * gNeg zStar)
    {ψ : ℝ}
    (hψ₁ : φ₁ zStar h / (1 + φ₁ zStar h * β₁ * fNeg zStar) = ψ)
    (hψ₂ : φ₂ zStar h / (1 + φ₂ zStar h * β₂ * gNeg zStar) = ψ)
    (hψ_pos : 0 < ψ) (hψ_lt : ψ < min (-A.trace / A.det) (-2 / A.trace)) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable
      (planarNSFDStep fPos fNeg gPos gNeg φ₁ φ₂ α₁ β₁ α₂ β₂ h) zStar := by
  obtain ⟨hfix, hG_raw⟩ := hasFDerivAt_planarNSFDStep_of_eq_zero hsum₁ hsum₂ heq hF'
    hfNeg_diff hgNeg_diff hφ₁_diff hφ₂_diff hden₁ hden₂ hψ₁ hψ₂
  have hmat : Matrix.of ![![1 + ψ * A 0 0, ψ * A 0 1], ![ψ * A 1 0, 1 + ψ * A 1 1]] = 1 + ψ • A :=
    by ext i j; fin_cases i <;> fin_cases j <;> simp
  have hG_fderiv : HasFDerivAt (planarNSFDStep fPos fNeg gPos gNeg φ₁ φ₂ α₁ β₁ α₂ β₂ h)
      (ODE.prodMatrixCLM (1 + ψ • A)) zStar := hmat ▸ hG_raw
  have hM_tr : (1 + ψ • A).trace = 2 + ψ * A.trace := by simp [Matrix.trace_fin_two]
  have hM_det : (1 + ψ • A).det = 1 + ψ * A.trace + ψ ^ 2 * A.det := by
    simp [Matrix.det_fin_two, Matrix.trace_fin_two]; ring
  have hψ_mul : ψ * A.det < -A.trace := (lt_div_iff₀ hdet).mp (hψ_lt.trans_le (min_le_left _ _))
  have hψ_tr : ψ * (-A.trace) < 2 := by
    have hlt2 : ψ < 2 / (-A.trace) := by
      have := hψ_lt.trans_le (min_le_right _ _)
      rwa [show -2 / A.trace = 2 / (-A.trace) by rw [div_neg, neg_div]] at this
    exact (lt_div_iff₀ (neg_pos.mpr htr)).mp hlt2
  have hdet_lt : (1 + ψ • A).det < 1 := by rw [hM_det]; nlinarith
  have htr_lt : |(1 + ψ • A).trace| < 1 + (1 + ψ • A).det := by
    rw [hM_tr, hM_det, abs_lt]
    have hq_pos : 0 < ψ ^ 2 * A.det := mul_pos (sq_pos_of_pos hψ_pos) hdet
    exact ⟨by linarith, by linarith⟩
  exact discretePlanarIsLAS_of_hasFDerivAt_jury hfix hG_fderiv htr_lt hdet_lt

private lemma hasFDerivAt_planarPopRHS_affine {fPos fNeg gPos gNeg : (ℝ × ℝ) → ℝ}
    {c₁ a₁₁ a₁₂ c₂ a₂₁ a₂₂ : ℝ}
    (hf : ∀ z : ℝ × ℝ, fPos z - fNeg z = c₁ + a₁₁ * z.1 + a₁₂ * z.2)
    (hg : ∀ z : ℝ × ℝ, gPos z - gNeg z = c₂ + a₂₁ * z.1 + a₂₂ * z.2)
    (hf0 : c₁ + a₁₁ + a₁₂ = 0) (hg0 : c₂ + a₂₁ + a₂₂ = 0) :
    HasFDerivAt (planarPopRHS fPos fNeg gPos gNeg)
      (ODE.prodMatrixCLM (Matrix.of ![![a₁₁, a₁₂], ![a₂₁, a₂₂]])) (1, 1) := by
  have hlin : ∀ c a₁ a₂ : ℝ, HasFDerivAt (fun z : ℝ × ℝ ↦ c + a₁ * z.1 + a₂ * z.2)
      (a₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + a₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) (1, 1) :=
    fun c a₁ a₂ ↦ (((hasFDerivAt_const c (1, 1)).add
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_mul a₁)).add
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_mul a₂)).congr_fderiv
      (ContinuousLinearMap.ext fun p ↦ by simp)
  have hd1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.mul
    ((hlin c₁ a₁₁ a₁₂).congr_of_eventuallyEq (Eventually.of_forall hf))
  have hd2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.mul
    ((hlin c₂ a₂₁ a₂₂).congr_of_eventuallyEq (Eventually.of_forall hg))
  exact (hd1.prodMk hd2).congr_fderiv (ContinuousLinearMap.ext fun p ↦ by
    ext <;> simp [hf (1, 1), hg (1, 1), hf0, hg0, ODE.prodMatrixCLM_apply])

private lemma not_discretePlanarIsLAS_of_hasFDerivAt_nonDStable {G : (ℝ × ℝ) → (ℝ × ℝ)}
    {ψ₁ : ℝ} (hψ₁ : 0 < ψ₁) (hfix : IsFixedPt G (1, 1))
    (hG' : HasFDerivAt G
      (ODE.prodMatrixCLM (Matrix.of ![![1 + 5 * ψ₁, -6 * ψ₁], ![2 * ψ₁, 1 - 2 * ψ₁]])) (1, 1)) :
    ¬ Dynamics.IsDiscreteLocallyAsymptoticallyStable G (1, 1) := by
  let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 + 5 * ψ₁, -6 * ψ₁], ![2 * ψ₁, 1 - 2 * ψ₁]]
  let T : (ℝ × ℝ) → (ℝ × ℝ) := fun p ↦ (2 * p.1 - 3 * p.2, -p.1 + 2 * p.2)
  have hT_add : ∀ p q : ℝ × ℝ, T (p + q) = T p + T q := fun p q ↦ by ext <;> dsimp [T] <;> ring
  have hT_upper : ∀ p : ℝ × ℝ, ‖T p‖ ≤ 5 * ‖p‖ := fun p ↦ by
    have hp1 := abs_le.mp (show |p.1| ≤ ‖p‖ from le_max_left _ _)
    have hp2 := abs_le.mp (show |p.2| ≤ ‖p‖ from le_max_right _ _)
    exact max_le (abs_le.mpr ⟨by dsimp [T]; linarith, by dsimp [T]; linarith⟩)
      (abs_le.mpr ⟨by dsimp [T]; linarith, by dsimp [T]; linarith⟩)
  have hT_lower : ∀ p : ℝ × ℝ, ‖p‖ ≤ 5 * ‖T p‖ := fun p ↦ by
    have hu := abs_le.mp (show |2 * p.1 - 3 * p.2| ≤ ‖T p‖ from le_max_left _ _)
    have hv := abs_le.mp (show |-p.1 + 2 * p.2| ≤ ‖T p‖ from le_max_right _ _)
    have hnn : 0 ≤ ‖T p‖ := norm_nonneg _
    exact max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hTJ : ∀ p : ℝ × ℝ, (1 + ψ₁) * ‖T p‖ ≤ ‖T (ODE.prodMatrixCLM J p)‖ := fun p ↦ by
    have heq : T (ODE.prodMatrixCLM J p) = ((1 + 2 * ψ₁) * (T p).1, (1 + ψ₁) * (T p).2) := by
      ext <;> simp [T, J, ODE.prodMatrixCLM_apply] <;> ring
    rw [heq]
    change (1 + ψ₁) * max |(T p).1| |(T p).2| ≤
      max |(1 + 2 * ψ₁) * (T p).1| |(1 + ψ₁) * (T p).2|
    rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < 1 + 2 * ψ₁),
      abs_of_pos (by linarith : 0 < 1 + ψ₁)]
    rcases le_total |(T p).1| |(T p).2| with hle | hge
    · rw [max_eq_right hle]; exact le_max_right _ _
    · rw [max_eq_left hge]
      exact (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)).trans (le_max_left _ _)
  obtain ⟨ρ, hρ, hρ_ball⟩ := Metric.eventually_nhds_iff.mp
    ((Asymptotics.isLittleO_iff.mp hG'.isLittleO) (by positivity : 0 < ψ₁ / 50))
  have hstep : ∀ z : ℝ × ℝ, ‖z - (1, 1)‖ < ρ →
      (1 + ψ₁ / 2) * ‖T (z - (1, 1))‖ ≤ ‖T (G z - (1, 1))‖ := fun z hz ↦ by
    let p : ℝ × ℝ := z - (1, 1); let e : ℝ × ℝ := G z - (1, 1) - ODE.prodMatrixCLM J p
    have he : ‖e‖ ≤ ψ₁ / 50 * ‖p‖ := by
      simpa only [hfix.eq, p, e] using hρ_ball (y := z) (by rwa [dist_eq_norm])
    have hTe : ‖T e‖ ≤ ψ₁ / 2 * ‖T p‖ := calc
      ‖T e‖ ≤ 5 * (ψ₁ / 50 * ‖p‖) :=
        (hT_upper e).trans (mul_le_mul_of_nonneg_left he (by norm_num))
      _ ≤ 5 * (ψ₁ / 50 * (5 * ‖T p‖)) := by gcongr; exact hT_lower p
      _ = ψ₁ / 2 * ‖T p‖ := by ring
    have heq : T (ODE.prodMatrixCLM J p) = T (G z - (1, 1)) - T e := by
      rw [show G z - (1, 1) = ODE.prodMatrixCLM J p + e by dsimp [e]; abel, hT_add,
        add_sub_cancel_right]
    linarith [hTJ p, heq ▸ norm_sub_le (T (G z - (1, 1))) (T e)]
  intro hlas
  obtain ⟨δ, hδ, hstab⟩ :=
    (Dynamics.isDiscreteLocallyAsymptoticallyStable_iff_norm.mp hlas).1 (ρ / 2) (half_pos hρ)
  let s : ℝ := min (δ / 2) (ρ / 4); have hs_pos : 0 < s := lt_min (half_pos hδ) (by positivity)
  let z₀ : ℝ × ℝ := (1 + s, 1 + s)
  have hz₀_dist : ‖z₀ - (1, 1)‖ < δ := by
    rw [show z₀ - (1, 1) = (s, s) by ext <;> simp [z₀]]
    change max |s| |s| < δ; rw [max_self, abs_of_pos hs_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hiter_lt : ∀ n : ℕ, ‖G^[n] z₀ - (1, 1)‖ < ρ := fun n ↦
    (hstab z₀ hz₀_dist n).trans (half_lt_self hρ)
  have hTz₀ : ‖T (z₀ - (1, 1))‖ = s := by
    rw [show T (z₀ - (1, 1)) = (-s, s) by ext <;> simp [T, z₀] <;> ring]
    change max |-s| |s| = s; rw [abs_neg, max_self, abs_of_pos hs_pos]
  have hiter_grow : ∀ n : ℕ, (1 + (n : ℝ) * (ψ₁ / 2)) * s ≤ ‖T (G^[n] z₀ - (1, 1))‖ := fun n ↦ by
    induction n with
    | zero => simp [hTz₀]
    | succ k ih =>
      rw [iterate_succ_apply']
      have h1 := hstep (G^[k] z₀) (hiter_lt k)
      have h2 := mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ 1 + ψ₁ / 2)
      push_cast; have hnn : 0 ≤ (k : ℝ) * (ψ₁ / 2) ^ 2 * s := by positivity
      linarith [show (1 + ψ₁ / 2) * ((1 + (k : ℝ) * (ψ₁ / 2)) * s) -
          (1 + ((k : ℝ) + 1) * (ψ₁ / 2)) * s = (k : ℝ) * (ψ₁ / 2) ^ 2 * s by ring]
  obtain ⟨N, hN⟩ := exists_nat_gt ((5 * ρ / s) / (ψ₁ / 2))
  have hN_mul : 5 * ρ < (N : ℝ) * (ψ₁ / 2) * s :=
    (div_lt_iff₀ hs_pos).mp ((div_lt_iff₀ (by positivity)).mp hN)
  linarith [hiter_grow N,
    (hT_upper (G^[N] z₀ - (1, 1))).trans (mul_le_mul_of_nonneg_left (hiter_lt N).le (by norm_num))]

private lemma rationalNonstandardDenom_props {d hStar : ℝ} (hd : 0 < d) (hd_lt : d < hStar) :
    let φ : (ℝ × ℝ) → ℝ → ℝ := fun _ h ↦ d * h / (d + h)
    (∀ z, ContDiffOn ℝ ⊤ (φ z) (Ici 0)) ∧
    (∀ z, φ z 0 = 0) ∧
    (∀ z, derivWithin (φ z) (Ici 0) 0 = 1) ∧
    (∀ z, (fun h ↦ φ z h - h) =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ 2) ∧
    (∀ z, ∀ h > 0, 0 < φ z h ∧ φ z h < hStar) := by
  intro φ
  have hden_pos : ∀ h ∈ Ici (0 : ℝ), 0 < d + h := fun h (hh : 0 ≤ h) ↦ by linarith
  refine ⟨fun _ ↦ (contDiffOn_const.mul contDiffOn_id).div
      (contDiffOn_const.add contDiffOn_id) fun h hh ↦ (hden_pos h hh).ne',
    fun _ ↦ by simp [φ], fun _ ↦ ?_, fun _ ↦ ?_, fun _ h hh ↦ ?_⟩
  · have hnum : HasDerivAt (fun h : ℝ ↦ d * h) d 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_mul d
    have hden : HasDerivAt (fun h : ℝ ↦ d + h) 1 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_add d
    have hq := (hnum.fun_div hden (by simp [hd.ne'])).congr_deriv
      (show (d * (d + 0) - d * 0 * 1) / (d + 0) ^ 2 = 1 by field_simp [hd.ne']; ring)
    exact hq.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)
  · rw [Asymptotics.isBigO_iff]
    refine ⟨1 / d, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have hdh : 0 < d + h := by linarith
    have hsub : d * h / (d + h) - h = -(h ^ 2 / (d + h)) := by field_simp [hdh.ne']; ring
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hsub, abs_neg,
      abs_of_pos (div_pos (sq_pos_of_pos hh) hdh), abs_of_pos (sq_pos_of_pos hh)]
    calc h ^ 2 / (d + h) ≤ h ^ 2 / d :=
          div_le_div_of_nonneg_left (sq_nonneg h) hd (by linarith)
      _ = 1 / d * h ^ 2 := by ring
  · have hdh : 0 < d + h := by linarith
    refine ⟨div_pos (mul_pos hd hh) hdh, ?_⟩
    have hlt_d : d * h / (d + h) < d := (div_lt_iff₀ hdh).mpr (by nlinarith)
    exact hlt_d.trans hd_lt

/-- **Non-D-stable counterexample to independent componentwise denominator thresholds**: for the
smooth positive planar population system `x' = x((2 + 5x) - (1 + 6y))`,
`y' = y((1 + 6x) - (1 + 6y))` with weights `α₁ = α₂ = 0`, `β₁ = β₂ = 1`, the interior equilibrium
`(1, 1) ∈ (0, ∞) × (0, ∞)` has Hurwitz Jacobian `A = [[5, -6], [6, -6]]` (`trace = -1 < 0`,
`det = 6 > 0`) and is locally asymptotically stable for the continuous ODE, yet for **every** pair
of candidate thresholds `h₁Star > 0` and `h₂Star > 0` there exist smooth nonstandard denominators
`φ₁, φ₂` satisfying `\eqref{eq:4}` (`ContDiffOn ℝ ⊤`, `φᵢ(z, 0) = 0`, `∂_h φᵢ(z, 0) = 1`,
`φᵢ(z, h) = h + O(h^2)`) and `\eqref{eq:33}` (`0 < φ₁(z, h) < h₁Star`, `0 < φ₂(z, h) < h₂Star`
for all `h > 0`) together with a positive step size `h₀ > 0` for which the positivity-preserving
planar NSFD step map fails discrete local asymptotic stability at `(1, 1)`. -/
theorem planarNonDStable_threshold_counterexample :
    let fPos : (ℝ × ℝ) → ℝ := fun z ↦ 2 + 5 * z.1
    let fNeg : (ℝ × ℝ) → ℝ := fun z ↦ 1 + 6 * z.2
    let gPos : (ℝ × ℝ) → ℝ := fun z ↦ 1 + 6 * z.1
    let gNeg : (ℝ × ℝ) → ℝ := fun z ↦ 1 + 6 * z.2
    let F := planarPopRHS fPos fNeg gPos gNeg
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![5, -6], ![6, -6]]
    (ContDiff ℝ ⊤ fPos ∧ ContDiff ℝ ⊤ fNeg ∧ ContDiff ℝ ⊤ gPos ∧ ContDiff ℝ ⊤ gNeg) ∧
    (∀ z ∈ planarQuadrant, 0 < fPos z ∧ 0 < fNeg z ∧ 0 < gPos z ∧ 0 < gNeg z) ∧
    ((1, 1) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) ∧ F (1, 1) = 0 ∧
      HasFDerivAt F (ODE.prodMatrixCLM A) (1, 1) ∧ A.trace = -1 ∧ A.det = 6 ∧
      ODE.IsLocallyAsymptoticallyStable F (1, 1)) ∧
    (∀ h₁Star > 0, ∀ h₂Star > 0, ∃ φ₁ φ₂ : (ℝ × ℝ) → ℝ → ℝ, ∃ h₀ > 0,
      ((∀ z, ContDiffOn ℝ ⊤ (φ₁ z) (Ici 0)) ∧ (∀ z, φ₁ z 0 = 0) ∧
        (∀ z, derivWithin (φ₁ z) (Ici 0) 0 = 1) ∧
        (∀ z, (fun h ↦ φ₁ z h - h) =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ 2) ∧
        (∀ z, ∀ h > 0, 0 < φ₁ z h ∧ φ₁ z h < h₁Star)) ∧
      ((∀ z, ContDiffOn ℝ ⊤ (φ₂ z) (Ici 0)) ∧ (∀ z, φ₂ z 0 = 0) ∧
        (∀ z, derivWithin (φ₂ z) (Ici 0) 0 = 1) ∧
        (∀ z, (fun h ↦ φ₂ z h - h) =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ 2) ∧
        (∀ z, ∀ h > 0, 0 < φ₂ z h ∧ φ₂ z h < h₂Star)) ∧
      IsPlanarPositivityPreserving (planarNSFDStep fPos fNeg gPos gNeg φ₁ φ₂ 0 1 0 1) ∧
      ¬ Dynamics.IsDiscreteLocallyAsymptoticallyStable
        (planarNSFDStep fPos fNeg gPos gNeg φ₁ φ₂ 0 1 0 1 h₀) (1, 1)) := by
  intro fPos fNeg gPos gNeg F A
  have hfNeg_cd : ContDiff ℝ ⊤ fNeg := contDiff_const.add (contDiff_const.mul contDiff_snd)
  have hgNeg_cd : ContDiff ℝ ⊤ gNeg := contDiff_const.add (contDiff_const.mul contDiff_snd)
  have hF_zero : F (1, 1) = 0 := by ext <;> norm_num [F, fPos, fNeg, gPos, gNeg]
  have hF_deriv : HasFDerivAt F (ODE.prodMatrixCLM A) (1, 1) :=
    hasFDerivAt_planarPopRHS_affine (c₁ := 1) (a₁₁ := 5) (a₁₂ := -6) (c₂ := 0) (a₂₁ := 6)
      (a₂₂ := -6) (fun z ↦ by dsimp [fPos, fNeg]; ring) (fun z ↦ by dsimp [gPos, gNeg]; ring)
      (by norm_num) (by norm_num)
  have htr : A.trace = -1 := by norm_num [A, Matrix.trace_fin_two]
  have hdet : A.det = 6 := by norm_num [A, Matrix.det_fin_two]
  have hpos_fg : ∀ z ∈ planarQuadrant, 0 < fPos z ∧ 0 < fNeg z ∧ 0 < gPos z ∧ 0 < gNeg z :=
    fun z hz ↦ by
      obtain ⟨hx, hy⟩ := mem_planarQuadrant_iff.mp hz
      exact ⟨by dsimp [fPos]; linarith, by dsimp [fNeg]; linarith,
        by dsimp [gPos]; linarith, by dsimp [gNeg]; linarith⟩
  refine ⟨⟨contDiff_const.add (contDiff_const.mul contDiff_fst), hfNeg_cd,
      contDiff_const.add (contDiff_const.mul contDiff_fst), hgNeg_cd⟩,
    hpos_fg, ⟨⟨zero_lt_one, zero_lt_one⟩, hF_zero, hF_deriv, htr, hdet,
      ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz hF_zero hF_deriv
        (by linarith) (by linarith)⟩,
    fun h₁Star hh₁ h₂Star hh₂ ↦ ?_⟩
  let ψ₁ : ℝ := min (1 / 14) (min (h₁Star / 8) (h₂Star / 8))
  have hψ₁_pos : 0 < ψ₁ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hψ₁_le : ψ₁ ≤ 1 / 14 := min_le_left _ _
  have hψ₁_h1 : ψ₁ ≤ h₁Star / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hψ₁_h2 : ψ₁ ≤ h₂Star / 8 := (min_le_right _ _).trans (min_le_right _ _)
  let c₁ : ℝ := ψ₁ / (1 - 7 * ψ₁); let c₂ : ℝ := (ψ₁ / 3) / (1 - 7 * (ψ₁ / 3))
  have hc₁_pos : 0 < c₁ := div_pos hψ₁_pos (by linarith)
  have hc₂_pos : 0 < c₂ := div_pos (by positivity) (by linarith)
  have hc₁_le : c₁ ≤ 2 * ψ₁ := (div_le_div_of_nonneg_left hψ₁_pos.le (by norm_num)
    (by linarith : 1 / 2 ≤ 1 - 7 * ψ₁)).trans_eq (by ring)
  have hc₂_le : c₂ ≤ 2 * (ψ₁ / 3) := (div_le_div_of_nonneg_left (by positivity) (by norm_num)
    (by linarith : 1 / 2 ≤ 1 - 7 * (ψ₁ / 3))).trans_eq (by ring)
  have hψ₁_le_c₁ : ψ₁ ≤ c₁ := (le_div_iff₀ (by linarith)).mpr (by nlinarith)
  have hc₂_lt_c₁ : c₂ < c₁ := by linarith
  let h₀ : ℝ := 2 * c₁
  have hh₀_pos : 0 < h₀ := by positivity
  let d₁ : ℝ := 2 * c₁
  let d₂ : ℝ := c₂ * h₀ / (h₀ - c₂)
  have hd₁_pos : 0 < d₁ := by positivity
  have hd₁_lt : d₁ < h₁Star := by linarith
  have hsub_pos : 0 < h₀ - c₂ := by dsimp [h₀]; linarith
  have hd₂_pos : 0 < d₂ := div_pos (mul_pos hc₂_pos hh₀_pos) hsub_pos
  have hd₂_lt : d₂ < h₂Star := by
    have hd₂_le : d₂ < 2 * c₂ := (div_lt_iff₀ hsub_pos).mpr (by dsimp [h₀]; nlinarith)
    linarith
  let φ₁ : (ℝ × ℝ) → ℝ → ℝ := fun _ h ↦ d₁ * h / (d₁ + h)
  let φ₂ : (ℝ × ℝ) → ℝ → ℝ := fun _ h ↦ d₂ * h / (d₂ + h)
  have hφ₁_props := rationalNonstandardDenom_props hd₁_pos hd₁_lt
  have hφ₂_props := rationalNonstandardDenom_props hd₂_pos hd₂_lt
  have hφ₁_eval : φ₁ (1, 1) h₀ = c₁ := by
    dsimp [φ₁, d₁, h₀]; field_simp [hc₁_pos.ne']; ring
  have hφ₂_eval : φ₂ (1, 1) h₀ = c₂ := by
    dsimp [φ₂, d₂]
    have hden_eq : c₂ * h₀ / (h₀ - c₂) + h₀ = h₀ ^ 2 / (h₀ - c₂) := by
      field_simp [hsub_pos.ne']; ring
    rw [hden_eq]; field_simp [hsub_pos.ne', hh₀_pos.ne']
  refine ⟨φ₁, φ₂, h₀, hh₀_pos, hφ₁_props, hφ₂_props,
    isPlanarPositivityPreserving_planarNSFDStep le_rfl zero_le_one le_rfl zero_le_one
      (fun z hz ↦ (hpos_fg z hz).1.le) (fun z hz ↦ (hpos_fg z hz).2.1.le)
      (fun z hz ↦ (hpos_fg z hz).2.2.1.le) (fun z hz ↦ (hpos_fg z hz).2.2.2.le)
      (fun z _ h hh ↦ (hφ₁_props.2.2.2.2 z h hh).1.le)
      (fun z _ h hh ↦ (hφ₂_props.2.2.2.2 z h hh).1.le), ?_⟩
  have hden₁ : 0 < 1 + φ₁ (1, 1) h₀ * 1 * fNeg (1, 1) := by rw [hφ₁_eval]; dsimp [fNeg]; positivity
  have hden₂ : 0 < 1 + φ₂ (1, 1) h₀ * 1 * gNeg (1, 1) := by rw [hφ₂_eval]; dsimp [gNeg]; positivity
  have hscale₁ : φ₁ (1, 1) h₀ / (1 + φ₁ (1, 1) h₀ * 1 * fNeg (1, 1)) = ψ₁ := by
    rw [div_eq_iff hden₁.ne', hφ₁_eval]; dsimp [fNeg]
    linear_combination div_mul_cancel₀ ψ₁ (show 1 - 7 * ψ₁ ≠ 0 by linarith)
  have hscale₂ : φ₂ (1, 1) h₀ / (1 + φ₂ (1, 1) h₀ * 1 * gNeg (1, 1)) = ψ₁ / 3 := by
    rw [div_eq_iff hden₂.ne', hφ₂_eval]; dsimp [gNeg]
    linear_combination div_mul_cancel₀ (ψ₁ / 3) (show 1 - 7 * (ψ₁ / 3) ≠ 0 by linarith)
  obtain ⟨hfix, hG_raw⟩ := hasFDerivAt_planarNSFDStep_of_eq_zero
    (φ₁ := φ₁) (φ₂ := φ₂) (α₁ := 0) (β₁ := 1) (α₂ := 0) (β₂ := 1) (h := h₀)
    (by norm_num) (by norm_num) hF_zero hF_deriv
    (hfNeg_cd.differentiable (by simp)).differentiableAt
    (hgNeg_cd.differentiable (by simp)).differentiableAt
    (differentiableAt_const (d₁ * h₀ / (d₁ + h₀)))
    (differentiableAt_const (d₂ * h₀ / (d₂ + h₀))) hden₁ hden₂ hscale₁ hscale₂
  have hmat : Matrix.of ![![1 + ψ₁ * A 0 0, ψ₁ * A 0 1],
      ![(ψ₁ / 3) * A 1 0, 1 + (ψ₁ / 3) * A 1 1]] =
      Matrix.of ![![1 + 5 * ψ₁, -6 * ψ₁], ![2 * ψ₁, 1 - 2 * ψ₁]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A] <;> ring
  exact not_discretePlanarIsLAS_of_hasFDerivAt_nonDStable hψ₁_pos hfix (hmat ▸ hG_raw)

/-- **Coupled competitive Lotka–Volterra witness for the planar NSFD stability threshold**: for
the genuinely coupled planar system `x' = x(3 - (2x + y))`, `y' = y(3 - (x + 2y))` with weights
`α₁ = α₂ = 0`, `β₁ = β₂ = 1`, the coexistence equilibrium `(1, 1)` is locally asymptotically
stable (`A = [[-2, -1], [-1, -2]]`, `trace = -4 < 0`, `det = 3 > 0`, threshold
`min (4 / 3) (1 / 2) = 1 / 2`), and for **every** matched denominator `φ` that is nonnegative on
`planarQuadrant × (0, ∞)` and positive and differentiable at `(1, 1)` for `h > 0`, the effective
step scale satisfies `φ (1, 1) h / (1 + 3 * φ (1, 1) h) < 1 / 3 < 1 / 2` unconditionally, yielding
both orthant positivity and discrete local asymptotic stability at `(1, 1)` for all `h > 0`. -/
theorem planarCompetitiveLV_threshold_witness {φ : (ℝ × ℝ) → ℝ → ℝ}
    (hφ_nonneg : ∀ z ∈ planarQuadrant, ∀ h > 0, 0 ≤ φ z h)
    (hφ_pos : ∀ h > 0, 0 < φ (1, 1) h)
    (hφ_diff : ∀ h > 0, DifferentiableAt ℝ (fun z ↦ φ z h) (1, 1)) :
    let fPos : (ℝ × ℝ) → ℝ := fun _ ↦ 3
    let fNeg : (ℝ × ℝ) → ℝ := fun z ↦ 2 * z.1 + z.2
    let gPos : (ℝ × ℝ) → ℝ := fun _ ↦ 3
    let gNeg : (ℝ × ℝ) → ℝ := fun z ↦ z.1 + 2 * z.2
    ODE.IsLocallyAsymptoticallyStable (planarPopRHS fPos fNeg gPos gNeg) (1, 1) ∧
    IsPlanarPositivityPreserving (planarNSFDStep fPos fNeg gPos gNeg φ φ 0 1 0 1) ∧
    ∀ h > 0, Dynamics.IsDiscreteLocallyAsymptoticallyStable
      (planarNSFDStep fPos fNeg gPos gNeg φ φ 0 1 0 1 h) (1, 1) := by
  intro fPos fNeg gPos gNeg
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-2, -1], ![-1, -2]]
  have hF_zero : planarPopRHS fPos fNeg gPos gNeg (1, 1) = 0 := by
    ext <;> norm_num [fPos, fNeg, gPos, gNeg]
  have hfNeg_cd : ContDiff ℝ ⊤ fNeg := (contDiff_const.mul contDiff_fst).add contDiff_snd
  have hgNeg_cd : ContDiff ℝ ⊤ gNeg := contDiff_fst.add (contDiff_const.mul contDiff_snd)
  have hF_deriv : HasFDerivAt (planarPopRHS fPos fNeg gPos gNeg) (ODE.prodMatrixCLM A) (1, 1) :=
    hasFDerivAt_planarPopRHS_affine (c₁ := 3) (a₁₁ := -2) (a₁₂ := -1) (c₂ := 3) (a₂₁ := -1)
      (a₂₂ := -2) (fun z ↦ by dsimp [fPos, fNeg]; ring) (fun z ↦ by dsimp [gPos, gNeg]; ring)
      (by norm_num) (by norm_num)
  have htr : A.trace = -4 := by norm_num [A, Matrix.trace_fin_two]
  have hdet : A.det = 3 := by norm_num [A, Matrix.det_fin_two]
  refine ⟨ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz hF_zero hF_deriv
      (by linarith) (by linarith),
    isPlanarPositivityPreserving_planarNSFDStep le_rfl zero_le_one le_rfl zero_le_one
      (fun _ _ ↦ by norm_num)
      (fun z hz ↦ by obtain ⟨hx, hy⟩ := mem_planarQuadrant_iff.mp hz; dsimp [fNeg]; linarith)
      (fun _ _ ↦ by norm_num)
      (fun z hz ↦ by obtain ⟨hx, hy⟩ := mem_planarQuadrant_iff.mp hz; dsimp [gNeg]; linarith)
      hφ_nonneg hφ_nonneg,
    fun h hh ↦ ?_⟩
  have hc : 0 < φ (1, 1) h := hφ_pos h hh
  have hden : 0 < 1 + φ (1, 1) h * 1 * 3 := by positivity
  have hψ_lt : φ (1, 1) h / (1 + φ (1, 1) h * 1 * 3) < min (-A.trace / A.det) (-2 / A.trace) := by
    rw [show min (-A.trace / A.det) (-2 / A.trace) = 1 / 2 by rw [htr, hdet]; norm_num,
      div_lt_iff₀ hden]; linarith
  exact discretePlanarIsLAS_planarNSFDStep_threshold (by norm_num) (by norm_num) hF_zero hF_deriv
    (by linarith) (by linarith)
    (hfNeg_cd.differentiable (by simp)).differentiableAt
    (hgNeg_cd.differentiable (by simp)).differentiableAt
    (hφ_diff h hh) (hφ_diff h hh)
    (by dsimp [fNeg]; linarith) (by dsimp [gNeg]; linarith)
    (by dsimp [fNeg]; ring) (by dsimp [gNeg]; ring) (div_pos hc hden) hψ_lt

end PlanarDiscreteStability

end Papers.arxiv_2105_15196
