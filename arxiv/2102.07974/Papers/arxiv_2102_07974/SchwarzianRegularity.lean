module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Bielawski, Thiparat Chotibut,
   Fryderyk Falniowski, Grzegorz Kosiorowski, Michał Misiurewicz, Georgios Piliouras,
   "Follow-the-Regularized-Leader Routes to Chaos in Routing Games", arXiv:2102.07974 (v2),
   https://arxiv.org/abs/2102.07974. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Interval.Schwarzian
public import Papers.arxiv_2102_07974.EntropiesAndRegularity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Schwarzian Derivative and Regularity of Log-Barrier Dynamics

This module formalizes Appendix B of *Follow-the-Regularized-Leader Routes to Chaos in Routing
Games* (Bielawski, Chotibut, Falniowski, Kosiorowski, Misiurewicz, and Piliouras,
arXiv:2102.07974v2), under standard Lean axioms: the Schwarzian derivative identity for FoReL maps,
strict positivity of $S\Psi$ and negativity of $S(\Psi + a(\cdot - b))$ and $Sf_{a,b}$ for the
log-barrier regularizer when $a > 8$ (and in particular for $a > -\Psi'(b) \ge 8$), Singer's
critical-point basin obstruction, and non-injectivity of $f_{a,b}$ in the intermediate range
$8 < a < -\Psi'(b)$.

## Main declarations

* `Papers.«arxiv-2102.07974».IsSSCRegularizer.schwarzian_forelMap_relation`:
  $(f'_{a,b})^2 (S\Psi \circ f_{a,b}) + Sf_{a,b} = S(\Psi + a(\cdot - b))$ on $(0, 1)$.
* `Papers.«arxiv-2102.07974».schwarzian_psiOf_logBarrierReg`,
  `Papers.«arxiv-2102.07974».schwarzian_psiOf_logBarrierReg_pos`,
  `Papers.«arxiv-2102.07974».schwarzian_psiOf_logBarrierReg_add_linear`: closed-form Schwarzian
  derivatives $S\Psi(x) = \frac{6}{(x^2 + (1 - x)^2)^2} > 0$ and $S(\Psi(x) + a(x - b))$ for the
  log-barrier regularizer.
* `Papers.«arxiv-2102.07974».schwarzian_forelMap_logBarrierReg_neg_of_eight_lt`,
  `Papers.«arxiv-2102.07974».hasNegSchwarzianOn_forelMap_logBarrierReg`,
  `Papers.«arxiv-2102.07974».schwarzian_forelMap_logBarrierReg_neg_of_neg_deriv_lt`: negative
  Schwarzian `Dynamics.HasNegSchwarzianOn` on $(0, 1)$ for $a > 8$ and pointwise $Sf_{a,b}(x) < 0$
  for non-critical $x \in (0, 1)$ when $a > -\Psi'(b) \ge 8$.
* `Papers.«arxiv-2102.07974».exists_critical_pt_of_periodic_attracting_logBarrierReg`: Singer's
  critical-point basin obstruction for attracting or neutral periodic orbits of the log-barrier
  FoReL map.
* `Papers.«arxiv-2102.07974».not_injective_forelMap_logBarrierReg_ten_tenth`: concrete disproof of
  the Appendix B claim that $f_{a,b}$ is a homeomorphism whenever $a \le -\Psi'(b)$ ($a = 10$,
  $b = 1/10$, where $8 < 10 < -\Psi'(1/10) = 9000/81$, exhibiting both an interior critical point
  and distinct $x, y \in (0, 1)$ with $f_{10, 1/10}(x) = f_{10, 1/10}(y)$).

## Source correspondence

* Appendix B (`\label{s:regularity}`), equations `\label{Sdf}`, `\label{Sdfab}`,
  `\label{SdLog_barrier2}`, and Singer's theorem application:
  `IsSSCRegularizer.schwarzian_forelMap_relation`, `schwarzian_psiOf_logBarrierReg`,
  `schwarzian_psiOf_logBarrierReg_pos`, `schwarzian_psiOf_logBarrierReg_add_linear`,
  `one_eighth_le_pow_four_add_one_sub_pow_four`, `hasNegSchwarzianOn_forelMap_logBarrierReg`,
  `deriv_psiOf_logBarrierReg_half`, `deriv_psiOf_logBarrierReg_le_neg_eight`,
  `schwarzian_forelMap_logBarrierReg_neg_of_neg_deriv_lt`,
  `exists_critical_pt_of_periodic_attracting_logBarrierReg`.

## Formalization notes

See `README.md#formalization-notes` regarding the homeomorphism threshold in Appendix B:
monotonicity/homeomorphism of $f_{a,b}$ for `logBarrierReg` holds if and only if $a \le 8 =
-\Psi'(1/2)$, whereas for $b \ne 1/2$ and $8 < a \le -\Psi'(b)$ the map $f_{a,b}$ already folds and
fails to be injective (`not_injective_forelMap_logBarrierReg_ten_tenth`).
-/

@[expose] public section

namespace Papers.arxiv_2102_07974

open Filter Topology

private theorem eventually_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᶠ y in nhds x, y ∈ Set.Ioo (0 : ℝ) 1 :=
  isOpen_Ioo.mem_nhds hx

private theorem iteratedDeriv_two_eq (f : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv 2 f x = deriv (deriv f) x := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]

private theorem iteratedDeriv_three_eq (f : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv 3 f x = deriv (iteratedDeriv 2 f) x := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ]

/-! ### Schwarzian Derivative Identity for Smooth SSC Regularizers -/

namespace IsSSCRegularizer

variable {R : ℝ × ℝ → ℝ}

/-- If $\Psi = -r'$ is $\mathcal{C}^3$ on $(0, 1)$ for an $\mathbf{SSC}$ regularizer $R$, then its
inverse $\Psi^{-1} : \mathbb{R} \to (0, 1)$ is $\mathcal{C}^3$ on $\mathbb{R}$. -/
theorem contDiff_three_psiInv (hR : IsSSCRegularizer R)
    (hpsi : ContDiffOn ℝ 3 (psiOf R) (Set.Ioo 0 1)) :
    ContDiff ℝ 3 (psiInv R) := by
  have hdiff : Differentiable ℝ (psiInv R) := fun y => (hR.hasDerivAt_psiInv y).differentiableAt
  have hdpsi : ∀ y : ℝ, ContDiffAt ℝ 2 (deriv (psiOf R)) (psiInv R y) := fun y =>
    (hpsi.contDiffAt (isOpen_Ioo.mem_nhds (hR.psiInv_mem_Ioo y))).derivWithin
      (m := 2) (by norm_num)
  have hstep : ∀ {m : ℕ}, (m : WithTop ℕ∞) ≤ 2 →
      ContDiff ℝ (m : ℕ) (psiInv R) → ContDiff ℝ ((m + 1 : ℕ)) (psiInv R) := by
    intro m hm hcm
    rw [Nat.cast_add_one, contDiff_succ_iff_deriv]
    refine ⟨hdiff, by simp, contDiff_iff_contDiffAt.mpr fun y => ?_⟩
    rw [show deriv (psiInv R) = fun z : ℝ => (deriv (psiOf R) (psiInv R z))⁻¹ from
      funext hR.deriv_psiInv]
    exact (((hdpsi y).of_le hm).comp y hcm.contDiffAt).inv
      (ne_of_lt (hR.deriv_psiOf_neg (hR.psiInv_mem_Ioo y)))
  exact hstep (by norm_num) (hstep (by norm_num)
    (hstep (by norm_num) (contDiff_zero.mpr hR.continuous_psiInv)))

/-- If $\Psi = -r'$ is $\mathcal{C}^3$ on $(0, 1)$, then the FoReL dynamical map `forelMap R a b`
is $\mathcal{C}^3$ at every $x \in (0, 1)$. -/
theorem contDiffAt_three_forelMap (hR : IsSSCRegularizer R)
    (hpsi : ContDiffOn ℝ 3 (psiOf R) (Set.Ioo 0 1)) (a b : ℝ)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ 3 (forelMap R a b) x := by
  have hc_inner : ContDiffAt ℝ 3 (fun z : ℝ => psiOf R z + a * (z - b)) x :=
    (hpsi.contDiffAt (isOpen_Ioo.mem_nhds hx)).add
      (contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const))
  have hc_comp : ContDiffAt ℝ 3 (fun z : ℝ => psiInv R (psiOf R z + a * (z - b))) x :=
    (hR.contDiff_three_psiInv hpsi).contDiffAt.comp x hc_inner
  have heq : (fun z : ℝ => psiInv R (psiOf R z + a * (z - b))) =ᶠ[nhds x] forelMap R a b := by
    filter_upwards [eventually_mem_Ioo hx] with z hz using (forelMap_of_mem_Ioo R a b hz).symm
  exact hc_comp.congr_of_eventuallyEq heq.symm

/-- FoReL Schwarzian derivative relation on $(0, 1)$ in terms of `Dynamics.schwarzian`:
$(f_{a,b}'(x))^2 (S\Psi)(f_{a,b}(x)) + Sf_{a,b}(x) = S(\Psi(x) + a(x - b))$, valid for all
$x \in (0, 1)$ (reducing at critical points $f'_{a,b}(x) = 0$ to $0 = 0$). -/
theorem schwarzian_forelMap_relation (hR : IsSSCRegularizer R)
    (hpsi : ContDiffOn ℝ 3 (psiOf R) (Set.Ioo 0 1)) (a b : ℝ)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (deriv (forelMap R a b) x) ^ 2 * Dynamics.schwarzian (psiOf R) (forelMap R a b x) +
        Dynamics.schwarzian (forelMap R a b) x =
      Dynamics.schwarzian (fun z : ℝ => psiOf R z + a * (z - b)) x := by
  have hfx : forelMap R a b x ∈ Set.Ioo (0 : ℝ) 1 := hR.forelMap_mem_Ioo a b hx
  have hh : ContDiffAt ℝ 3 (psiOf R) (forelMap R a b x) :=
    hpsi.contDiffAt (isOpen_Ioo.mem_nhds hfx)
  have hf : ContDiffAt ℝ 3 (forelMap R a b) x := hR.contDiffAt_three_forelMap hpsi a b hx
  have hdh : deriv (psiOf R) (forelMap R a b x) ≠ 0 := ne_of_lt (hR.deriv_psiOf_neg hfx)
  have heq : (psiOf R ∘ forelMap R a b) =ᶠ[nhds x] (fun z : ℝ => psiOf R z + a * (z - b)) := by
    filter_upwards [eventually_mem_Ioo hx] with z hz using hR.psiOf_forelMap a b hz
  have hcomp := Dynamics.schwarzian_comp hf hh hdh
  rw [Dynamics.schwarzian_congr_nhds heq] at hcomp
  linarith

end IsSSCRegularizer

/-! ### Schwarzian Derivative of the Log-Barrier FoReL Map -/

/-- The log-barrier link map $\Psi$ is $\mathcal{C}^3$ on $(0, 1)$. -/
theorem contDiffOn_three_psiOf_logBarrierReg :
    ContDiffOn ℝ 3 (psiOf logBarrierReg) (Set.Ioo 0 1) := by
  have h1 : ContDiffOn ℝ 3 (fun x : ℝ => 1 / x) (Set.Ioo 0 1) :=
    contDiffOn_const.div contDiffOn_id fun _ hx => hx.1.ne'
  have h2 : ContDiffOn ℝ 3 (fun x : ℝ => 1 / (1 - x)) (Set.Ioo 0 1) :=
    contDiffOn_const.div (contDiffOn_const.sub contDiffOn_id) fun _ hx => (sub_pos.mpr hx.2).ne'
  exact (h1.sub h2).congr fun _ hx => psiOf_logBarrierReg hx

/-- Schwarzian derivative of the log-barrier link map $\Psi(x) = \frac{1}{x} - \frac{1}{1 - x}$ on
$(0, 1)$: $S\Psi(x) = \frac{6}{(x^2 + (1 - x)^2)^2}$. -/
theorem schwarzian_psiOf_logBarrierReg {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Dynamics.schwarzian (psiOf logBarrierReg) x = 6 / (x ^ 2 + (1 - x) ^ 2) ^ 2 := by
  have hx0 : x ≠ 0 := hx.1.ne'
  have h1x0 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hsum : x ^ 2 + (1 - x) ^ 2 ≠ 0 := by
    have : 0 < x := hx.1
    positivity
  have hd1 : deriv (psiOf logBarrierReg) x =
      -(x ^ 2 + (1 - x) ^ 2) / (x ^ 2 * (1 - x) ^ 2) := by
    rw [deriv_psiOf_logBarrierReg hx]; field_simp [hx0, h1x0]; ring
  have hd2 : iteratedDeriv 2 (psiOf logBarrierReg) x =
      2 * ((1 - x) ^ 3 - x ^ 3) / (x ^ 3 * (1 - x) ^ 3) := by
    rw [iteratedDeriv_two_psiOf_logBarrierReg hx]; field_simp [hx0, h1x0]
  have hd3 : iteratedDeriv 3 (psiOf logBarrierReg) x =
      -6 * (x ^ 4 + (1 - x) ^ 4) / (x ^ 4 * (1 - x) ^ 4) := by
    rw [iteratedDeriv_three_psiOf_logBarrierReg hx]; field_simp [hx0, h1x0]; ring
  rw [Dynamics.schwarzian_def, hd1, hd2, hd3]
  field_simp [hx0, h1x0, hsum]
  ring

/-- Strict positivity of the Schwarzian derivative $S\Psi(x) > 0$ on $(0, 1)$ for the log-barrier
regularizer. -/
theorem schwarzian_psiOf_logBarrierReg_pos {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    0 < Dynamics.schwarzian (psiOf logBarrierReg) x := by
  rw [schwarzian_psiOf_logBarrierReg hx]
  have : 0 < x := hx.1
  positivity

/-- Explicit formula for $S(\Psi(x) + a(x - b))$ for the log-barrier regularizer on $(0, 1)$:
$S(\Psi(x) + a(x - b)) = \frac{6(1 - a(x^4 + (1 - x)^4))}{(x^2 + (1 - x)^2 - a x^2 (1 - x)^2)^2}$
whenever $\Psi'(x) + a \ne 0$. -/
theorem schwarzian_psiOf_logBarrierReg_add_linear (a b : ℝ)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hda : deriv (psiOf logBarrierReg) x + a ≠ 0) :
    Dynamics.schwarzian (fun z : ℝ => psiOf logBarrierReg z + a * (z - b)) x =
      6 * (1 - a * (x ^ 4 + (1 - x) ^ 4)) /
        (x ^ 2 + (1 - x) ^ 2 - a * x ^ 2 * (1 - x) ^ 2) ^ 2 := by
  have hx0 : x ≠ 0 := hx.1.ne'
  have h1x0 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hd1 : ∀ {z : ℝ}, z ∈ Set.Ioo (0 : ℝ) 1 →
      deriv (fun w : ℝ => psiOf logBarrierReg w + a * (w - b)) z =
        deriv (psiOf logBarrierReg) z + a := by
    intro z hz
    have h_psi : HasDerivAt (psiOf logBarrierReg) (deriv (psiOf logBarrierReg) z) z :=
      ((contDiffOn_three_psiOf_logBarrierReg.contDiffAt
        (isOpen_Ioo.mem_nhds hz)).differentiableAt (by norm_num)).hasDerivAt
    have h_lin : HasDerivAt (fun w : ℝ => a * (w - b)) a z := by
      simpa using ((hasDerivAt_id z).sub_const b).const_mul a
    exact (h_psi.add h_lin).deriv
  have hd2 : ∀ {z : ℝ}, z ∈ Set.Ioo (0 : ℝ) 1 →
      iteratedDeriv 2 (fun w : ℝ => psiOf logBarrierReg w + a * (w - b)) z =
        iteratedDeriv 2 (psiOf logBarrierReg) z := by
    intro z hz
    rw [iteratedDeriv_two_eq, iteratedDeriv_two_eq]
    have heq : (fun w : ℝ => deriv (psiOf logBarrierReg) w + a) =ᶠ[nhds z]
        deriv (fun w : ℝ => psiOf logBarrierReg w + a * (w - b)) := by
      filter_upwards [eventually_mem_Ioo hz] with w hw using (hd1 hw).symm
    rw [← heq.deriv_eq, deriv_add_const]
  have hd3 : iteratedDeriv 3 (fun w : ℝ => psiOf logBarrierReg w + a * (w - b)) x =
      iteratedDeriv 3 (psiOf logBarrierReg) x := by
    rw [iteratedDeriv_three_eq, iteratedDeriv_three_eq]
    have heq : iteratedDeriv 2 (psiOf logBarrierReg) =ᶠ[nhds x]
        iteratedDeriv 2 (fun w : ℝ => psiOf logBarrierReg w + a * (w - b)) := by
      filter_upwards [eventually_mem_Ioo hx] with w hw using (hd2 hw).symm
    exact heq.symm.deriv_eq
  have hden : x ^ 2 + (1 - x) ^ 2 - a * x ^ 2 * (1 - x) ^ 2 ≠ 0 := by
    intro hzero; apply hda
    rw [deriv_psiOf_logBarrierReg hx]; field_simp [hx0, h1x0]; linarith
  have hd1_frac : deriv (psiOf logBarrierReg) x + a =
      -(x ^ 2 + (1 - x) ^ 2 - a * x ^ 2 * (1 - x) ^ 2) / (x ^ 2 * (1 - x) ^ 2) := by
    rw [deriv_psiOf_logBarrierReg hx]; field_simp [hx0, h1x0]; ring
  have hd2_frac : iteratedDeriv 2 (psiOf logBarrierReg) x =
      2 * ((1 - x) ^ 3 - x ^ 3) / (x ^ 3 * (1 - x) ^ 3) := by
    rw [iteratedDeriv_two_psiOf_logBarrierReg hx]; field_simp [hx0, h1x0]
  have hd3_frac : iteratedDeriv 3 (psiOf logBarrierReg) x =
      -6 * (x ^ 4 + (1 - x) ^ 4) / (x ^ 4 * (1 - x) ^ 4) := by
    rw [iteratedDeriv_three_psiOf_logBarrierReg hx]; field_simp [hx0, h1x0]; ring
  rw [Dynamics.schwarzian_def, hd1 hx, hd2 hx, hd3, hd1_frac, hd2_frac, hd3_frac]
  field_simp [hx0, h1x0, hden]
  ring

/-- Quartic lower bound $x^4 + (1 - x)^4 \ge \frac{1}{8}$ for all $x \in \mathbb{R}$. -/
theorem one_eighth_le_pow_four_add_one_sub_pow_four (x : ℝ) :
    (1 / 8 : ℝ) ≤ x ^ 4 + (1 - x) ^ 4 := by
  have h : x ^ 4 + (1 - x) ^ 4 - 1 / 8 =
      2 * (x - 1 / 2) ^ 4 + 3 * (x - 1 / 2) ^ 2 := by ring
  have hnn : 0 ≤ 2 * (x - 1 / 2) ^ 4 + 3 * (x - 1 / 2) ^ 2 := by positivity
  linarith

/-- For $a > 8$ and $x \in (0, 1)$ with $\Psi'(x) + a \neq 0$, the log-barrier regularizer satisfies
$S(\Psi(x) + a(x - b)) < 0$. -/
theorem schwarzian_psiOf_logBarrierReg_add_linear_neg {a : ℝ} (ha : 8 < a) (b : ℝ)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hda : deriv (psiOf logBarrierReg) x + a ≠ 0) :
    Dynamics.schwarzian (fun z : ℝ => psiOf logBarrierReg z + a * (z - b)) x < 0 := by
  rw [schwarzian_psiOf_logBarrierReg_add_linear a b hx hda]
  have hx0 : x ≠ 0 := hx.1.ne'
  have h1x0 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hden_ne : x ^ 2 + (1 - x) ^ 2 - a * x ^ 2 * (1 - x) ^ 2 ≠ 0 := by
    intro hzero; apply hda
    rw [deriv_psiOf_logBarrierReg hx]; field_simp [hx0, h1x0]; linarith
  have hden_pos : 0 < (x ^ 2 + (1 - x) ^ 2 - a * x ^ 2 * (1 - x) ^ 2) ^ 2 :=
    sq_pos_of_ne_zero hden_ne
  have hq := one_eighth_le_pow_four_add_one_sub_pow_four x
  have hnum_neg : 6 * (1 - a * (x ^ 4 + (1 - x) ^ 4)) < 0 := by nlinarith
  exact div_neg_of_neg_of_pos hnum_neg hden_pos

/-- For $a > 8$ and any non-critical point $x \in (0, 1)$ of the log-barrier FoReL map $f_{a,b}$,
the Schwarzian derivative is strictly negative: $Sf_{a,b}(x) < 0$. -/
theorem schwarzian_forelMap_logBarrierReg_neg_of_eight_lt {a : ℝ} (ha : 8 < a) (b : ℝ)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hdf : deriv (forelMap logBarrierReg a b) x ≠ 0) :
    Dynamics.schwarzian (forelMap logBarrierReg a b) x < 0 := by
  have hR := isSSCRegularizer_logBarrierReg
  have hda : deriv (psiOf logBarrierReg) x + a ≠ 0 := by
    intro h0; apply hdf
    rw [hR.deriv_forelMap a b hx, h0, zero_div]
  have hrel := hR.schwarzian_forelMap_relation
    contDiffOn_three_psiOf_logBarrierReg a b hx
  have hfx := hR.forelMap_mem_Ioo a b hx
  have hterm1 : 0 < (deriv (forelMap logBarrierReg a b) x) ^ 2 *
      Dynamics.schwarzian (psiOf logBarrierReg) (forelMap logBarrierReg a b x) :=
    mul_pos (sq_pos_of_ne_zero hdf) (schwarzian_psiOf_logBarrierReg_pos hfx)
  have hrhs := schwarzian_psiOf_logBarrierReg_add_linear_neg ha b hx hda
  linarith

/-- For every $a > 8$ and $b \in \mathbb{R}$, the log-barrier FoReL map $f_{a,b}$ satisfies
`Dynamics.HasNegSchwarzianOn (forelMap logBarrierReg a b) (Set.Ioo 0 1)`. -/
theorem hasNegSchwarzianOn_forelMap_logBarrierReg {a : ℝ} (ha : 8 < a) (b : ℝ) :
    Dynamics.HasNegSchwarzianOn (forelMap logBarrierReg a b) (Set.Ioo 0 1) := by
  refine ⟨fun _ hx => isSSCRegularizer_logBarrierReg.contDiffAt_three_forelMap
    contDiffOn_three_psiOf_logBarrierReg a b hx,
    fun _ hx hdf => schwarzian_forelMap_logBarrierReg_neg_of_eight_lt ha b hx hdf⟩

/-- At the midpoint $b = 1/2$, the log-barrier link map satisfies $\Psi'(1/2) = -8$. -/
theorem deriv_psiOf_logBarrierReg_half :
    deriv (psiOf logBarrierReg) (1 / 2) = -8 := by
  rw [deriv_psiOf_logBarrierReg ⟨by norm_num, by norm_num⟩]; norm_num

/-- On $(0, 1)$, the derivative of the log-barrier link map is bounded above by $-8$:
$\Psi'(b) \le -8$, attaining its maximum $-8$ at $b = 1/2$. -/
theorem deriv_psiOf_logBarrierReg_le_neg_eight {b : ℝ} (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (psiOf logBarrierReg) b ≤ -8 := by
  rw [deriv_psiOf_logBarrierReg hb]
  have hb0 : 0 < b := hb.1
  have h1b0 : 0 < 1 - b := sub_pos.mpr hb.2
  have hid : -8 - (-1 / b ^ 2 - 1 / (1 - b) ^ 2) =
      2 * (b - 1 / 2) ^ 2 * (2 + 4 * b * (1 - b)) / (b ^ 2 * (1 - b) ^ 2) := by
    field_simp [hb0.ne', h1b0.ne']; ring
  have hnn : 0 ≤ 2 * (b - 1 / 2) ^ 2 * (2 + 4 * b * (1 - b)) / (b ^ 2 * (1 - b) ^ 2) := by
    positivity
  linarith

/-- For every $b \in (0, 1)$, $a > -\Psi'(b) \ge 8$, and non-critical point $x \in (0, 1)$, the
log-barrier FoReL map has negative Schwarzian derivative: $Sf_{a,b}(x) < 0$. -/
theorem schwarzian_forelMap_logBarrierReg_neg_of_neg_deriv_lt {a b : ℝ}
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) (ha : -deriv (psiOf logBarrierReg) b < a)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hdf : deriv (forelMap logBarrierReg a b) x ≠ 0) :
    Dynamics.schwarzian (forelMap logBarrierReg a b) x < 0 := by
  have h8 : 8 ≤ -deriv (psiOf logBarrierReg) b := by
    linarith [deriv_psiOf_logBarrierReg_le_neg_eight hb]
  exact schwarzian_forelMap_logBarrierReg_neg_of_eight_lt (lt_of_le_of_lt h8 ha) b hx hdf

/-- **Singer critical-point basin obstruction for the log-barrier FoReL map**: for $b \in (0, 1)$
and $a > -\Psi'(b) \ge 8$, on any absorbing interval $[\delta, 1 - \delta] \subset (0, 1)$,
$f_{a,b}$ has negative Schwarzian on $[\delta, 1 - \delta]$ and every attracting or neutral
periodic orbit trapped between two $f_{a,b}^n$-fixed or swapped endpoints $u < p < v$ in
$[\delta, 1 - \delta]$ has a critical point of $f_{a,b}$ along the orbit of some $c \in [u, v]$.
-/
theorem exists_critical_pt_of_periodic_attracting_logBarrierReg {a b δ p u v : ℝ} {n : ℕ}
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) (ha : -deriv (psiOf logBarrierReg) b < a)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hmaps : Set.MapsTo (forelMap logBarrierReg a b) (Set.Icc δ (1 - δ)) (Set.Icc δ (1 - δ)))
    (hn : 1 ≤ n)
    (hp_fix : (forelMap logBarrierReg a b)^[n] p = p)
    (hp_mult : |deriv ((forelMap logBarrierReg a b)^[n]) p| ≤ 1)
    (hu_mem : u ∈ Set.Icc δ (1 - δ)) (hv_mem : v ∈ Set.Icc δ (1 - δ))
    (hup : u < p) (hpv : p < v)
    (huv : ((forelMap logBarrierReg a b)^[n] u = u ∧
      (forelMap logBarrierReg a b)^[n] v = v) ∨
      ((forelMap logBarrierReg a b)^[n] u = v ∧
      (forelMap logBarrierReg a b)^[n] v = u)) :
    ∃ c ∈ Set.Icc u v,
      deriv ((forelMap logBarrierReg a b)^[n]) c = 0 ∧
      ∃ k < n, deriv (forelMap logBarrierReg a b) ((forelMap logBarrierReg a b)^[k] c) = 0 := by
  have h8 : 8 ≤ -deriv (psiOf logBarrierReg) b := by
    linarith [deriv_psiOf_logBarrierReg_le_neg_eight hb]
  have hsub : Set.Icc δ (1 - δ) ⊆ Set.Ioo (0 : ℝ) 1 := fun z hz =>
    ⟨lt_of_lt_of_le hδ.1 hz.1, lt_of_le_of_lt hz.2 (by linarith [hδ.1])⟩
  have hnegS : Dynamics.HasNegSchwarzianOn (forelMap logBarrierReg a b) (Set.Icc δ (1 - δ)) :=
    (hasNegSchwarzianOn_forelMap_logBarrierReg (lt_of_le_of_lt h8 ha) b).mono hsub
  exact hnegS.exists_critical_pt_of_periodic_attracting hn hmaps hp_fix hp_mult hu_mem hv_mem
    hup hpv huv

/-- **Counterexample to the Appendix B homeomorphism threshold**: at $b = 1/10$ and $a = 10$, we
have $8 < a < -\Psi'(b) = \frac{9000}{81}$, yet the log-barrier FoReL map $f_{10, 1/10}$ has both
an interior critical point $c \in (0, 1)$ and distinct interior points $x \ne y$ in $(0, 1)$ with
$f_{10, 1/10}(x) = f_{10, 1/10}(y)$, so $f_{10, 1/10}$ is not injective (and hence not a
homeomorphism). -/
theorem not_injective_forelMap_logBarrierReg_ten_tenth :
    (8 : ℝ) < 10 ∧
    (10 : ℝ) < -deriv (psiOf logBarrierReg) (1 / 10) ∧
    (∃ c ∈ Set.Ioo (0 : ℝ) 1, deriv (forelMap logBarrierReg 10 (1 / 10)) c = 0) ∧
    (∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ y ∈ Set.Ioo (0 : ℝ) 1,
      x ≠ y ∧ forelMap logBarrierReg 10 (1 / 10) x = forelMap logBarrierReg 10 (1 / 10) y) ∧
    ¬ Function.Injective (forelMap logBarrierReg 10 (1 / 10)) := by
  have hR := isSSCRegularizer_logBarrierReg
  have hb : (1 / 10 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have ha_lt : (10 : ℝ) < -deriv (psiOf logBarrierReg) (1 / 10) := by
    rw [deriv_psiOf_logBarrierReg hb]; norm_num
  have hcrit : ∃ c ∈ Set.Ioo (0 : ℝ) 1, deriv (forelMap logBarrierReg 10 (1 / 10)) c = 0 := by
    have hcont : ContinuousOn (fun x : ℝ => deriv (psiOf logBarrierReg) x + 10)
        (Set.Icc (1 / 10) (1 / 2)) := by
      have hc : ContinuousOn (fun x : ℝ => (-1 / x ^ 2 - 1 / (1 - x) ^ 2) + 10)
          (Set.Icc (1 / 10) (1 / 2)) := by
        refine ContinuousOn.add (ContinuousOn.sub ?_ ?_) continuousOn_const
        · exact continuousOn_const.div (continuousOn_id.pow 2) fun x hx =>
            pow_ne_zero 2 (by linarith [hx.1])
        · exact continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 2) fun x hx =>
            pow_ne_zero 2 (by linarith [hx.2])
      refine hc.congr fun x hx => ?_
      rw [deriv_psiOf_logBarrierReg ⟨by linarith [hx.1], by linarith [hx.2]⟩]
    have h_left : deriv (psiOf logBarrierReg) (1 / 10) + 10 ≤ 0 := by linarith
    have h_right : 0 ≤ deriv (psiOf logBarrierReg) (1 / 2) + 10 := by
      rw [deriv_psiOf_logBarrierReg_half]; norm_num
    obtain ⟨c, hc_mem, hc0⟩ := intermediate_value_Icc
      (by norm_num : (1 / 10 : ℝ) ≤ 1 / 2) hcont ⟨h_left, h_right⟩
    have hc_Ioo : c ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hc_mem.1], by linarith [hc_mem.2]⟩
    dsimp only at hc0
    refine ⟨c, hc_Ioo, ?_⟩
    rw [hR.deriv_forelMap 10 (1 / 10) hc_Ioo, hc0, zero_div]
  have hpair : ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ y ∈ Set.Ioo (0 : ℝ) 1,
      x ≠ y ∧ forelMap logBarrierReg 10 (1 / 10) x = forelMap logBarrierReg 10 (1 / 10) y := by
    let g : ℝ → ℝ := fun z => psiOf logBarrierReg z + 10 * (z - 1 / 10)
    have hg_half : g (1 / 2) = 4 := by
      dsimp only [g]
      rw [psiOf_logBarrierReg ⟨by norm_num, by norm_num⟩]; norm_num
    have hg_35 : g (3 / 5) = 25 / 6 := by
      dsimp only [g]
      rw [psiOf_logBarrierReg ⟨by norm_num, by norm_num⟩]; norm_num
    have hg_910 : g (9 / 10) = -8 / 9 := by
      dsimp only [g]
      rw [psiOf_logBarrierReg ⟨by norm_num, by norm_num⟩]; norm_num
    have hcont : ContinuousOn g (Set.Icc (3 / 5) (9 / 10)) :=
      (hR.continuousOn_psiOf.mono fun z hz =>
        ⟨by linarith [hz.1], by linarith [hz.2]⟩).add
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
    have h4_mem : (4 : ℝ) ∈ Set.Icc (g (9 / 10)) (g (3 / 5)) := by
      rw [hg_910, hg_35]; constructor <;> norm_num
    obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Icc'
      (by norm_num : (3 / 5 : ℝ) ≤ 9 / 10) hcont h4_mem
    have hx_Ioo : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hy_Ioo : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hy_mem.1], by linarith [hy_mem.2]⟩
    refine ⟨1 / 2, hx_Ioo, y, hy_Ioo, by linarith [hy_mem.1], ?_⟩
    rw [forelMap_of_mem_Ioo _ _ _ hx_Ioo, forelMap_of_mem_Ioo _ _ _ hy_Ioo]
    change psiInv logBarrierReg (g (1 / 2)) = psiInv logBarrierReg (g y)
    rw [hg_half, hy_eq]
  refine ⟨by norm_num, ha_lt, hcrit, hpair, ?_⟩
  intro hinj
  obtain ⟨x, _, y, _, hne, hfeq⟩ := hpair
  exact hne (hinj hfeq)

end Papers.arxiv_2102_07974
