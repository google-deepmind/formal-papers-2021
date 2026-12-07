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

public import Papers.arxiv_2102_07974.CesaroAndStability
public import Papers.arxiv_2102_07974.IntervalAnalysis
public import Papers.arxiv_2102_07974.ModelAndDynamics

/-!
# Large-Demand Route to Chaos in Asymmetric Games and Symmetric Period-Two Dynamics

This module formalizes Section 7 of *Follow-the-Regularized-Leader Routes to Chaos in Routing
Games* (Bielawski, Chotibut, Falniowski, Kosiorowski, Misiurewicz, and Piliouras,
arXiv:2102.07974v2), under standard Lean axioms:

1. **Asymmetric games for sufficiently large demand $a$ ($b \in (0, 1) \setminus \{1/2\}$)**:
   three-step iterate inequality characterization $f_{a,b}^3(x) < x \iff x + f_{a,b}(x) +
   f_{a,b}^2(x) > 3b$, boundary convergence $\lim_{a \to \infty} f_{a,b}(x_0) = 1$ for
   $x_0 \in (0, b)$, existence of a demand threshold $a_b > 0$ above which $f_{a,b}^3(x_0) < x_0 <
   f_{a,b}(x_0)$ for $b \in (0, 1/2)$, reflection transfer via $\varphi(x) = 1 - x$ to all
   $b \in (0, 1) \setminus \{1/2\}$, existence of points of minimal period $3$, realization of
   periodic orbits of all periods $n \ge 1$, positive topological entropy
   $h_{\mathrm{top}}(f_{a,b}) \ge \frac{\log 2}{3} > 0$, and Li–Yorke chaos on $(0, 1)$ and
   $[0, 1]$.
2. **Symmetric games $b = 1/2$**: the symmetric FoReL map $f_a = f_{a, 1/2}$ (`symmForelMap`), the
   reflected auxiliary map $g_a = \varphi \circ f_a = f_a \circ \varphi$ (`symmAuxMap`), the square
   identity $g_a^2 = f_a^2$, the characterization of period-$2$ points of $f_a$ in $(0, 1)$ via
   fixed points of $g_a$ and the transcendental equation $2\Psi(x) = -a(x - 1/2)$, global
   Block–Coppel convergence of all $g_a$-trajectories in $(0, 1)$, global convergence of all
   $f_a$-trajectories to $1/2$ for small $a > 0$, existence of symmetric period-$2$ orbits
   $\{\sigma_a, 1 - \sigma_a\}$ for $a > -2\Psi'(1/2)$, characterization of trajectories converging
   to the repelling fixed point $1/2$ as those hitting $1/2$ in finitely many steps (a countable
   set whenever point fibers of $f_a$ are countable), convergence of all other trajectories to
   symmetric period-$2$ orbits $\{\sigma, 1 - \sigma\}$, and uniqueness of the attracting
   period-$2$ orbit $\{\sigma_a, 1 - \sigma_a\}$ for large $a$ when $\Psi$ is convex on
   $(0, \delta)$.

## Main declarations

* `Papers.arxiv_2102_07974.IsSSCRegularizer.iterate_three_forelMap_lt_iff`:
  $(f_{a,b})^3(x) < x \iff 3b < x + f_{a,b}(x) + (f_{a,b})^2(x)$ for $a > 0$ and $x \in (0, 1)$.
* `Papers.arxiv_2102_07974.IsSSCRegularizer.tendsto_forelMap_atTop_of_lt`:
  $\lim_{a \to \infty} f_{a,b}(x_0) = 1$ for $x_0 \in (0, b)$.
* `Papers.arxiv_2102_07974.IsSSCRegularizer.exists_threshold_iterate_three_lt_of_lt_half`:
  for $b \in (0, 1/2)$, existence of $a_b > 0$ and $x_0 \in (0, b)$ such that
  $f_{a,b}^3(x_0) < x_0 < f_{a,b}(x_0)$ for all $a > a_b$.
* `Papers.arxiv_2102_07974.IsSSCRegularizer.exists_threshold_minimalPeriod_three`,
  `Papers.arxiv_2102_07974.IsSSCRegularizer.exists_threshold_chaos`:
  for $b \in (0, 1) \setminus \{1/2\}$, existence of $a_b > 0$ such that for all $a > a_b$,
  $f_{a,b}$ has a point of minimal period $3$, periodic points of every minimal period $n \ge 1$ in
  $(0, 1)$, topological entropy $\ge (\log 2)/3 > 0$, and Li–Yorke chaos on $(0, 1)$ and $[0, 1]$.
* `Papers.arxiv_2102_07974.symmForelMap`, `Papers.arxiv_2102_07974.symmAuxMap`,
  `Papers.arxiv_2102_07974.IsSSCRegularizer.flipMap_comp_symmForelMap`,
  `Papers.arxiv_2102_07974.IsSSCRegularizer.symmAuxMap_iterate_two`,
  `Papers.arxiv_2102_07974.IsSSCRegularizer.symmForelMap_sq_eq_self_iff`,
  `Papers.arxiv_2102_07974.IsSSCRegularizer.symmAuxMap_eq_self_iff`,
  `Papers.arxiv_2102_07974.IsSSCRegularizer.exists_tendsto_symmAuxMap`:
  symmetric FoReL map $f_a$, reflected auxiliary map $g_a$, and Block–Coppel convergence of
  $g_a$-trajectories.
* `Papers.arxiv_2102_07974.IsSSCRegularizer.minimalPeriod_dvd_two_of_symmForelMap`,
  `Papers.arxiv_2102_07974.IsSSCRegularizer.not_isLiYorkePair_symmForelMap`,
  `Papers.arxiv_2102_07974.IsSSCRegularizer.not_isLiYorkeChaoticOn_symmForelMap`:
  impossibility of minimal period $> 2$ or Li–Yorke chaos in the symmetric case $b = 1/2$ for
  every $R \in \mathbf{SSC}$ and $a > 0$.
* `Papers.arxiv_2102_07974.IsSSCRegularizer.exists_small_a_tendsto_symmForelMap_half`,
  `Papers.arxiv_2102_07974.IsSSCRegularizer.exists_symm_period_two_of_neg_two_mul_deriv_lt`,
  `Papers.arxiv_2102_07974.IsSSCRegularizer.tendsto_symmForelMap_half_iff_exists_iterate_eq`,
  `IsSSCRegularizer.exists_symm_period_two_limit_of_forall_iterate_ne_half`,
  `Papers.arxiv_2102_07974.IsSSCRegularizer.countable_eventually_half_of_countable_fibers`,
  `IsSSCRegularizer.countable_eventually_half_of_iteratedDeriv_three_psiOf_neg`,
  `Papers.arxiv_2102_07974.IsSSCRegularizer.exists_threshold_unique_symm_period_two_of_convexOn`:
  complete dynamical bifurcation analysis of the symmetric game $b = 1/2$.

## Source correspondence

* Section 1 (line 167), Section 6.2 Corollary (line 731), and Section 7.2:
  `IsSSCRegularizer.minimalPeriod_dvd_two_of_symmForelMap`,
  `IsSSCRegularizer.not_isLiYorkePair_symmForelMap`,
  `IsSSCRegularizer.not_isLiYorkeChaoticOn_symmForelMap`.
* Section 7.1 (`\label{s:behavior}`, `\label{ssec:chaos}`), Theorem 7.1 (`\label{period3}`), and
  Corollary 7.2 (`\label{chaos}`):
  `IsSSCRegularizer.iterate_three_forelMap_lt_iff`,
  `IsSSCRegularizer.tendsto_forelMap_atTop_of_lt`,
  `IsSSCRegularizer.exists_threshold_iterate_three_lt_of_lt_half`,
  `IsSSCRegularizer.exists_threshold_minimalPeriod_three`,
  `IsSSCRegularizer.exists_threshold_chaos`.
* Section 7.2, Theorem 7.3 (`\label{trajf}`) and equation (15) (`\label{Psga}`):
  `symmForelMap`, `symmAuxMap`,
  `IsSSCRegularizer.flipMap_comp_symmForelMap`,
  `IsSSCRegularizer.symmAuxMap_iterate_two`,
  `IsSSCRegularizer.symmForelMap_sq_eq_self_iff`,
  `IsSSCRegularizer.symmAuxMap_eq_self_iff`,
  `IsSSCRegularizer.exists_tendsto_symmAuxMap`,
  `IsSSCRegularizer.exists_small_a_tendsto_symmForelMap_half`,
  `IsSSCRegularizer.exists_symm_period_two_of_neg_two_mul_deriv_lt`,
  `IsSSCRegularizer.tendsto_symmForelMap_half_iff_exists_iterate_eq`,
  `IsSSCRegularizer.exists_symm_period_two_limit_of_forall_iterate_ne_half`,
  `IsSSCRegularizer.countable_eventually_half_of_countable_fibers`,
  `IsSSCRegularizer.countable_eventually_half_of_iteratedDeriv_three_psiOf_neg`,
  `IsSSCRegularizer.exists_threshold_unique_symm_period_two_of_convexOn`.

## Formalization notes

See `README.md#formalization-notes` and `Papers.arxiv_2102_07974.Counterexamples` regarding
Theorem 7.3(2): (i) $\mathcal{C}^2$ regularity of $R \in \mathbf{SSC}$ alone allows uncountably
many points to hit $1/2$ (`errata_theorem_7_3_uncountable_preimage_half`), while countable fibers
hold automatically whenever $\Psi''' < 0$ on $(0, 1)$
(`countable_eventually_half_of_iteratedDeriv_three_psiOf_neg`) or $\Psi$ has isolated critical
points; and (ii) even with finite point fibers, $f_a$ can possess repelling symmetric period-$2$
orbits $\{\sigma, 1 - \sigma\}$ (`errata_theorem_7_3_repelling_period_two`), so non-preimage
trajectories converge to symmetric period-$2$ orbits without every such limit orbit necessarily
being attracting.
-/

@[expose] public section

namespace Papers.arxiv_2102_07974

open Set Function Filter Topology

private theorem one_sub_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    1 - x ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨by linarith [hx.2], by linarith [hx.1]⟩

private theorem half_mem_Ioo : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨by norm_num, by norm_num⟩

/-! ### Section 7.1: Asymmetric Games for Sufficiently Large Demand $a$ -/

namespace IsSSCRegularizer

variable {R : ℝ × ℝ → ℝ}

/-- For $a > 0$ and $x \in (0, 1)$, the third iterate of the FoReL map satisfies
$f_{a,b}^3(x) < x$ if and only if $3b < x + f_{a,b}(x) + f_{a,b}^2(x)$. -/
theorem iterate_three_forelMap_lt_iff (hR : IsSSCRegularizer R) {a b x : ℝ} (ha : 0 < a)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (forelMap R a b)^[3] x < x ↔
      3 * b < x + forelMap R a b x + (forelMap R a b)^[2] x := by
  have hx3 : (forelMap R a b)^[3] x ∈ Set.Ioo (0 : ℝ) 1 :=
    hR.iterate_forelMap_mem_Ioo a b hx 3
  rw [← hR.strictAntiOn_psiOf.lt_iff_gt hx hx3, hR.psiOf_iterate_forelMap a b hx 3]
  have hsum : ∑ k ∈ Finset.range 3, ((forelMap R a b)^[k] x - b) =
      x + forelMap R a b x + (forelMap R a b)^[2] x - 3 * b := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      Function.iterate_zero_apply, Function.iterate_one]
    ring
  rw [hsum]
  constructor
  · intro h
    have h1 : 0 < a * (x + forelMap R a b x + (forelMap R a b)^[2] x - 3 * b) := by linarith
    have h2 : 0 < x + forelMap R a b x + (forelMap R a b)^[2] x - 3 * b :=
      pos_of_mul_pos_right h1 ha.le
    linarith
  · intro h
    have h1 : 0 < a * (x + forelMap R a b x + (forelMap R a b)^[2] x - 3 * b) :=
      mul_pos ha (sub_pos.mpr h)
    linarith

/-- For any $b \in (0, 1)$ and $x_0 \in (0, b)$, $\lim_{a \to \infty} f_{a,b}(x_0) = 1$. -/
theorem tendsto_forelMap_atTop_of_lt (hR : IsSSCRegularizer R) {b x₀ : ℝ}
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) (hx₀ : x₀ ∈ Set.Ioo (0 : ℝ) b) :
    Filter.Tendsto (fun a : ℝ ↦ forelMap R a b x₀) Filter.atTop (nhds 1) := by
  have hx₀_Ioo : x₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx₀.1, hx₀.2.trans hb.2⟩
  have h_eq : (fun a : ℝ ↦ forelMap R a b x₀) =
      fun a : ℝ ↦ psiInv R (psiOf R x₀ + a * (x₀ - b)) := by
    ext a
    exact forelMap_of_mem_Ioo R a b hx₀_Ioo
  rw [h_eq]
  have h_pos : 0 < b - x₀ := sub_pos.mpr hx₀.2
  have h_mul_top : Filter.Tendsto (fun a : ℝ ↦ (b - x₀) * a) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop h_pos Filter.tendsto_id
  have h_mul : Filter.Tendsto (fun a : ℝ ↦ a * (x₀ - b)) Filter.atTop Filter.atBot := by
    refine (Filter.tendsto_neg_atTop_atBot.comp h_mul_top).congr fun a ↦ ?_
    dsimp; ring
  have h_add : Filter.Tendsto (fun a : ℝ ↦ psiOf R x₀ + a * (x₀ - b))
      Filter.atTop Filter.atBot :=
    Filter.tendsto_atBot_add_const_left _ (psiOf R x₀) h_mul
  exact hR.tendsto_psiInv_atBot.comp h_add

/-- For $b \in (0, 1/2)$, there exist a threshold $a_b > 0$ and a point $x_0 \in (0, b)$ such that
for all $a > a_b$, $f_{a,b}^3(x_0) < x_0 < f_{a,b}(x_0)$. -/
theorem exists_threshold_iterate_three_lt_of_lt_half (hR : IsSSCRegularizer R) {b : ℝ}
    (hb : b ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∃ a_b > 0, ∃ x₀ ∈ Set.Ioo (0 : ℝ) b, ∀ a > a_b,
      (forelMap R a b)^[3] x₀ < x₀ ∧ x₀ < forelMap R a b x₀ := by
  have hb_Ioo : b ∈ Set.Ioo (0 : ℝ) 1 := ⟨hb.1, by linarith [hb.2]⟩
  let x₀ : ℝ := (max 0 (3 * b - 1) + b) / 2
  have hmax_lt_b : max 0 (3 * b - 1) < b := max_lt hb.1 (by linarith [hb.2])
  have hx₀_pos : 0 < x₀ := by
    have : 0 ≤ max 0 (3 * b - 1) := le_max_left 0 (3 * b - 1)
    dsimp [x₀]; linarith [hb.1]
  have hx₀_lt_b : x₀ < b := by dsimp [x₀]; linarith
  have hx₀_gt : 3 * b - 1 < x₀ := by
    have : 3 * b - 1 ≤ max 0 (3 * b - 1) := le_max_right 0 (3 * b - 1)
    dsimp [x₀]; linarith
  have hx₀_mem : x₀ ∈ Set.Ioo (0 : ℝ) b := ⟨hx₀_pos, hx₀_lt_b⟩
  have hx₀_Ioo : x₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx₀_pos, hx₀_lt_b.trans hb_Ioo.2⟩
  have h_lim := hR.tendsto_forelMap_atTop_of_lt hb_Ioo hx₀_mem
  have h_ev : ∀ᶠ a : ℝ in Filter.atTop, 3 * b - x₀ < forelMap R a b x₀ :=
    h_lim.eventually (Ioi_mem_nhds (by linarith))
  rw [Filter.eventually_atTop] at h_ev
  obtain ⟨A, hA⟩ := h_ev
  refine ⟨max 1 A, lt_of_lt_of_le zero_lt_one (le_max_left 1 A), x₀, hx₀_mem, fun a ha ↦ ?_⟩
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ((le_max_left 1 A).trans ha.le)
  have ha_ge_A : A ≤ a := (le_max_right 1 A).trans ha.le
  have hfx₀_gt : 3 * b - x₀ < forelMap R a b x₀ := hA a ha_ge_A
  have hffx₀_pos : 0 < (forelMap R a b)^[2] x₀ :=
    (hR.iterate_forelMap_mem_Ioo a b hx₀_Ioo 2).1
  refine ⟨(hR.iterate_three_forelMap_lt_iff ha_pos hx₀_Ioo).mpr (by linarith),
    (hR.lt_forelMap_iff ha_pos hx₀_Ioo).mpr hx₀_lt_b⟩

/-- Conjugacy of all iterates of `forelMap` under the reflection $\varphi(x) = 1 - x$:
$\varphi(f_{a,b}^n(x)) = f_{a, 1-b}^n(\varphi(x))$. -/
theorem flipMap_iterate_forelMap (hR : IsSSCRegularizer R) (a b : ℝ) (n : ℕ) (x : ℝ) :
    flipMap ((forelMap R a b)^[n] x) = (forelMap R a (1 - b))^[n] (flipMap x) := by
  have hsc : Function.Semiconj flipMap (forelMap R a b) (forelMap R a (1 - b)) :=
    congr_fun (hR.flipMap_comp_forelMap a b)
  exact (hsc.iterate_right n).eq x

/-- The reflection $\varphi(x) = 1 - x$ preserves minimal periods between $f_{a,b}$ and
$f_{a, 1-b}$. -/
theorem minimalPeriod_forelMap_flipMap (hR : IsSSCRegularizer R) (a b x : ℝ) :
    Function.minimalPeriod (forelMap R a b) (flipMap x) =
      Function.minimalPeriod (forelMap R a (1 - b)) x := by
  refine Function.minimalPeriod_eq_minimalPeriod_iff.mpr fun n ↦ ?_
  simp only [Function.IsPeriodicPt, Function.IsFixedPt]
  have hiter := hR.flipMap_iterate_forelMap a (1 - b) n x
  rw [sub_sub_cancel] at hiter
  rw [← hiter]
  exact ⟨fun h ↦ by simpa using congr_arg flipMap h, fun h ↦ congr_arg flipMap h⟩

/-- For every asymmetric equilibrium split $b \in (0, 1) \setminus \{1/2\}$, there exists a
threshold $a_b > 0$ such that for all $a > a_b$, the FoReL map $f_{a,b}$ has a periodic point in
$(0, 1)$ of minimal period $3$. -/
theorem exists_threshold_minimalPeriod_three (hR : IsSSCRegularizer R) {b : ℝ}
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) (hne : b ≠ 1 / 2) :
    ∃ a_b > 0, ∀ a > a_b, ∃ x ∈ Set.Ioo (0 : ℝ) 1,
      Function.minimalPeriod (forelMap R a b) x = 3 := by
  have h_lt_half : ∀ {b' : ℝ}, b' ∈ Set.Ioo (0 : ℝ) (1 / 2) →
      ∃ a_b > 0, ∀ a > a_b, ∃ x ∈ Set.Ioo (0 : ℝ) 1,
        Function.minimalPeriod (forelMap R a b') x = 3 := by
    intro b' hb'
    obtain ⟨a_b, ha_b, x₀, hx₀, hthresh⟩ := hR.exists_threshold_iterate_three_lt_of_lt_half hb'
    refine ⟨a_b, ha_b, fun a ha ↦ ?_⟩
    obtain ⟨h3, h1⟩ := hthresh a ha
    have hx₀_Ioo : x₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx₀.1, by linarith [hx₀.2, hb'.2]⟩
    have hfx₀_Ioo : forelMap R a b' x₀ ∈ Set.Ioo (0 : ℝ) 1 :=
      hR.forelMap_mem_Ioo a b' hx₀_Ioo
    have hffx₀_Ioo : (forelMap R a b')^[2] x₀ ∈ Set.Ioo (0 : ℝ) 1 :=
      hR.iterate_forelMap_mem_Ioo a b' hx₀_Ioo 2
    let u : ℝ := min x₀ (min (forelMap R a b' x₀) ((forelMap R a b')^[2] x₀))
    let v : ℝ := max x₀ (max (forelMap R a b' x₀) ((forelMap R a b')^[2] x₀))
    have hu_pos : 0 < u := lt_min hx₀_Ioo.1 (lt_min hfx₀_Ioo.1 hffx₀_Ioo.1)
    have hv_lt : v < 1 := max_lt hx₀_Ioo.2 (max_lt hfx₀_Ioo.2 hffx₀_Ioo.2)
    have hsub : Set.Icc u v ⊆ Set.Ioo (0 : ℝ) 1 := fun z hz ↦
      ⟨lt_of_lt_of_le hu_pos hz.1, lt_of_le_of_lt hz.2 hv_lt⟩
    have hx₀_uv : x₀ ∈ Set.Icc u v := ⟨min_le_left _ _, le_max_left _ _⟩
    have hfx₀_uv : forelMap R a b' x₀ ∈ Set.Icc u v :=
      ⟨(min_le_right _ _).trans (min_le_left _ _), (le_max_left _ _).trans (le_max_right _ _)⟩
    have hffx₀_uv : (forelMap R a b')^[2] x₀ ∈ Set.Icc u v :=
      ⟨(min_le_right _ _).trans (min_le_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
    obtain ⟨x, hx_uv, hmp⟩ :=
      exists_minimalPeriod_of_iterate_three_lt (hR.continuous_forelMap a b').continuousOn
        hx₀_uv hfx₀_uv hffx₀_uv h3 h1 (n := 3) (by omega)
    exact ⟨x, hsub hx_uv, hmp⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact h_lt_half ⟨hb.1, hlt⟩
  · have h1b : 1 - b ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by linarith [hb.2], by linarith⟩
    obtain ⟨a_b, ha_b, hperiod⟩ := h_lt_half h1b
    refine ⟨a_b, ha_b, fun a ha ↦ ?_⟩
    obtain ⟨y, hy_Ioo, hmp⟩ := hperiod a ha
    refine ⟨flipMap y, one_sub_mem_Ioo hy_Ioo, ?_⟩
    rw [hR.minimalPeriod_forelMap_flipMap a b y, hmp]

/-- For every asymmetric equilibrium split $b \in (0, 1) \setminus \{1/2\}$, there exists a
threshold $a_b > 0$ such that for all $a > a_b$:
1. $f_{a,b}$ has periodic orbits in $(0, 1)$ of every minimal period $n \ge 1$;
2. the topological entropy of $f_{a,b}$ on $[0, 1]$ satisfies
   $h_{\mathrm{top}}(f_{a,b}; [0, 1]) \ge \frac{\log 2}{3} > 0$;
3. $f_{a,b}$ is Li–Yorke chaotic on $(0, 1)$ and on $[0, 1]$. -/
theorem exists_threshold_chaos (hR : IsSSCRegularizer R) {b : ℝ}
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) (hne : b ≠ 1 / 2) :
    ∃ a_b > 0, ∀ a > a_b,
      (∀ n : ℕ, 1 ≤ n → ∃ x ∈ Set.Ioo (0 : ℝ) 1,
        Function.minimalPeriod (forelMap R a b) x = n) ∧
      (((Real.log 2 / 3 : ℝ) : EReal) ≤
        Dynamics.coverEntropy (forelMap R a b) (Set.Icc 0 1)) ∧
      (0 : EReal) < Dynamics.coverEntropy (forelMap R a b) (Set.Icc 0 1) ∧
      Dynamics.IsLiYorkeChaoticOn (forelMap R a b) (Set.Ioo 0 1) ∧
      Dynamics.IsLiYorkeChaoticOn (forelMap R a b) (Set.Icc 0 1) := by
  obtain ⟨a_b, ha_b, hmp3⟩ := hR.exists_threshold_minimalPeriod_three hb hne
  refine ⟨a_b, ha_b, fun a ha ↦ ?_⟩
  obtain ⟨p, hp_Ioo, hp_mp⟩ := hmp3 a ha
  have hfp_Ioo : forelMap R a b p ∈ Set.Ioo (0 : ℝ) 1 := hR.forelMap_mem_Ioo a b hp_Ioo
  have hffp_Ioo : (forelMap R a b)^[2] p ∈ Set.Ioo (0 : ℝ) 1 :=
    hR.iterate_forelMap_mem_Ioo a b hp_Ioo 2
  let u : ℝ := min p (min (forelMap R a b p) ((forelMap R a b)^[2] p))
  let w : ℝ := max p (max (forelMap R a b p) ((forelMap R a b)^[2] p))
  have hu_pos : 0 < u := lt_min hp_Ioo.1 (lt_min hfp_Ioo.1 hffp_Ioo.1)
  have hw_lt : w < 1 := max_lt hp_Ioo.2 (max_lt hfp_Ioo.2 hffp_Ioo.2)
  have hsub_Ioo : Set.Icc u w ⊆ Set.Ioo (0 : ℝ) 1 := fun z hz ↦
    ⟨lt_of_lt_of_le hu_pos hz.1, lt_of_le_of_lt hz.2 hw_lt⟩
  have hsub_Icc : Set.Icc u w ⊆ Set.Icc (0 : ℝ) 1 :=
    hsub_Ioo.trans Set.Ioo_subset_Icc_self
  have hp_uw : p ∈ Set.Icc u w := ⟨min_le_left _ _, le_max_left _ _⟩
  have hfp_uw : forelMap R a b p ∈ Set.Icc u w :=
    ⟨(min_le_right _ _).trans (min_le_left _ _), (le_max_left _ _).trans (le_max_right _ _)⟩
  have hffp_uw : (forelMap R a b)^[2] p ∈ Set.Icc u w :=
    ⟨(min_le_right _ _).trans (min_le_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  have hall : ∀ n : ℕ, 1 ≤ n → ∃ x ∈ Set.Ioo (0 : ℝ) 1,
      Function.minimalPeriod (forelMap R a b) x = n := by
    intro n hn
    obtain ⟨x, hx_uw, hx_mp⟩ :=
      PaperLib.Dynamics.exists_minimalPeriod_of_minimalPeriod_eq_three hp_uw hfp_uw hffp_uw
        (hR.continuous_forelMap a b).continuousOn hp_mp hn
    exact ⟨x, hsub_Ioo hx_uw, hx_mp⟩
  obtain ⟨u_h, v_h, hh, hsub_h⟩ :=
    Dynamics.exists_horseshoe_iterate_three_of_minimalPeriod_three
      (hR.continuous_forelMap a b) hp_uw hp_mp ⟨hfp_uw, hffp_uw⟩
  have hent := hh.le_coverEntropy_of_iterate (m := 3) (by omega) (hsub_h.trans hsub_Icc)
  simp only [Fintype.card_fin, Nat.cast_ofNat] at hent
  have hpos_real : (0 : ℝ) < Real.log 2 / 3 :=
    div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hpos_ereal : (0 : EReal) < ((Real.log 2 / 3 : ℝ) : EReal) := by exact_mod_cast hpos_real
  have hly_Ioo : Dynamics.IsLiYorkeChaoticOn (forelMap R a b) (Set.Ioo 0 1) :=
    hh.isLiYorkeChaoticOn_fin_two_of_iterate (m := 3) (by omega) (hsub_h.trans hsub_Ioo)
  have hly_Icc : Dynamics.IsLiYorkeChaoticOn (forelMap R a b) (Set.Icc 0 1) :=
    hh.isLiYorkeChaoticOn_fin_two_of_iterate (m := 3) (by omega) (hsub_h.trans hsub_Icc)
  exact ⟨hall, hent, hpos_ereal.trans_le hent, hly_Ioo, hly_Icc⟩

end IsSSCRegularizer

/-! ### Section 7.2: Symmetric Games $b = 1/2$ -/

/-- The symmetric FoReL dynamical map $f_a = f_{a, 1/2} : \mathbb{R} \to \mathbb{R}$ corresponding
to equal strategy cost coefficients $\alpha = \beta = 1/2$. -/
noncomputable def symmForelMap (R : ℝ × ℝ → ℝ) (a x : ℝ) : ℝ :=
  forelMap R a (1 / 2) x

theorem symmForelMap_def (R : ℝ × ℝ → ℝ) (a x : ℝ) :
    symmForelMap R a x = forelMap R a (1 / 2) x :=
  rfl

@[simp, grind =]
theorem symmForelMap_apply (R : ℝ × ℝ → ℝ) (a x : ℝ) :
    symmForelMap R a x = forelMap R a (1 / 2) x :=
  rfl

/-- The reflected symmetric FoReL auxiliary map $g_a(x) = \varphi(f_a(x)) = 1 - f_a(x)$. -/
noncomputable def symmAuxMap (R : ℝ × ℝ → ℝ) (a x : ℝ) : ℝ :=
  flipMap (symmForelMap R a x)

theorem symmAuxMap_def (R : ℝ × ℝ → ℝ) (a x : ℝ) :
    symmAuxMap R a x = flipMap (symmForelMap R a x) :=
  rfl

@[simp, grind =]
theorem symmAuxMap_apply (R : ℝ × ℝ → ℝ) (a x : ℝ) :
    symmAuxMap R a x = 1 - forelMap R a (1 / 2) x :=
  rfl

/-- Boundary evaluation $f_a(0) = 0$. -/
theorem symmForelMap_zero (R : ℝ × ℝ → ℝ) (a : ℝ) :
    symmForelMap R a 0 = 0 := by
  simp

/-- Boundary evaluation $f_a(1) = 1$. -/
theorem symmForelMap_one (R : ℝ × ℝ → ℝ) (a : ℝ) :
    symmForelMap R a 1 = 1 := by
  simp

/-- Boundary evaluation $g_a(0) = 1$. -/
theorem symmAuxMap_zero (R : ℝ × ℝ → ℝ) (a : ℝ) :
    symmAuxMap R a 0 = 1 := by
  simp

/-- Boundary evaluation $g_a(1) = 0$. -/
theorem symmAuxMap_one (R : ℝ × ℝ → ℝ) (a : ℝ) :
    symmAuxMap R a 1 = 0 := by
  simp

namespace IsSSCRegularizer

variable {R : ℝ × ℝ → ℝ}

/-- The midpoint $1/2$ is a fixed point of $f_a$. -/
theorem symmForelMap_half (hR : IsSSCRegularizer R) (a : ℝ) :
    symmForelMap R a (1 / 2) = 1 / 2 :=
  hR.forelMap_self a half_mem_Ioo

/-- The midpoint $1/2$ is a fixed point of $g_a$. -/
theorem symmAuxMap_half (hR : IsSSCRegularizer R) (a : ℝ) :
    symmAuxMap R a (1 / 2) = 1 / 2 := by
  rw [symmAuxMap_apply, hR.forelMap_self a half_mem_Ioo]
  ring

/-- `symmAuxMap R a` is continuous on $\mathbb{R}$. -/
theorem continuous_symmAuxMap (hR : IsSSCRegularizer R) (a : ℝ) :
    Continuous (symmAuxMap R a) :=
  continuous_const.sub (hR.continuous_forelMap a (1 / 2))

/-- `symmAuxMap R a` maps $(0, 1)$ into $(0, 1)$. -/
theorem symmAuxMap_mem_Ioo (hR : IsSSCRegularizer R) (a : ℝ) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    symmAuxMap R a x ∈ Set.Ioo (0 : ℝ) 1 :=
  one_sub_mem_Ioo (hR.forelMap_mem_Ioo a (1 / 2) hx)

/-- The symmetric FoReL map $f_a$ commutes with the reflection $\varphi(x) = 1 - x$:
$\varphi \circ f_a = f_a \circ \varphi$. -/
theorem flipMap_comp_symmForelMap (hR : IsSSCRegularizer R) (a : ℝ) :
    flipMap ∘ symmForelMap R a = symmForelMap R a ∘ flipMap := by
  change flipMap ∘ forelMap R a (1 / 2) = forelMap R a (1 / 2) ∘ flipMap
  have h := hR.flipMap_comp_forelMap a (1 / 2)
  rwa [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring] at h

/-- Pointwise commutation $f_a(1 - x) = 1 - f_a(x)$. -/
theorem symmForelMap_one_sub (hR : IsSSCRegularizer R) (a x : ℝ) :
    symmForelMap R a (1 - x) = 1 - symmForelMap R a x :=
  (congr_fun (hR.flipMap_comp_symmForelMap a) x).symm

/-- The second iterates of $g_a$ and $f_a$ coincide: $g_a^2 = f_a^2$. -/
theorem symmAuxMap_iterate_two (hR : IsSSCRegularizer R) (a : ℝ) :
    (symmAuxMap R a)^[2] = (symmForelMap R a)^[2] := by
  ext x
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
  change 1 - symmForelMap R a (1 - symmForelMap R a x) = symmForelMap R a (symmForelMap R a x)
  rw [hR.symmForelMap_one_sub, sub_sub_cancel]

/-- Even iterates of $g_a$ and $f_a$ coincide: $g_a^{2n}(x) = f_a^{2n}(x)$. -/
theorem symmAuxMap_iterate_two_mul (hR : IsSSCRegularizer R) (a : ℝ) (n : ℕ) (x : ℝ) :
    (symmAuxMap R a)^[2 * n] x = (symmForelMap R a)^[2 * n] x := by
  rw [Function.iterate_mul, Function.iterate_mul, hR.symmAuxMap_iterate_two]

/-- Odd iterates of $g_a$ and $f_a$ are related by reflection:
$g_a^{2n+1}(x) = 1 - f_a^{2n+1}(x)$. -/
theorem symmAuxMap_iterate_two_mul_add_one (hR : IsSSCRegularizer R) (a : ℝ) (n : ℕ) (x : ℝ) :
    (symmAuxMap R a)^[2 * n + 1] x = 1 - (symmForelMap R a)^[2 * n + 1] x := by
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
    hR.symmAuxMap_iterate_two_mul]
  rfl

private theorem symmAuxMap_iterate_eq_or_one_sub (hR : IsSSCRegularizer R) (a : ℝ) (n : ℕ)
    (x : ℝ) :
    (symmAuxMap R a)^[n] x = (symmForelMap R a)^[n] x ∨
      (symmAuxMap R a)^[n] x = 1 - (symmForelMap R a)^[n] x := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · exact Or.inl (hR.symmAuxMap_iterate_two_mul a k x)
  · exact Or.inr (hR.symmAuxMap_iterate_two_mul_add_one a k x)

private theorem abs_symmAuxMap_iterate_sub_half (hR : IsSSCRegularizer R) (a : ℝ) (n : ℕ)
    (x : ℝ) :
    |(symmAuxMap R a)^[n] x - 1 / 2| = |(symmForelMap R a)^[n] x - 1 / 2| := by
  rcases hR.symmAuxMap_iterate_eq_or_one_sub a n x with h | h
  · rw [h]
  · rw [h, show 1 - (symmForelMap R a)^[n] x - 1 / 2 = -((symmForelMap R a)^[n] x - 1 / 2) by ring,
      abs_neg]

private theorem symmAuxMap_iterate_eq_half_iff (hR : IsSSCRegularizer R) (a : ℝ) (n : ℕ)
    (x : ℝ) :
    (symmAuxMap R a)^[n] x = 1 / 2 ↔ (symmForelMap R a)^[n] x = 1 / 2 := by
  rw [← sub_eq_zero, ← abs_eq_zero, hR.abs_symmAuxMap_iterate_sub_half, abs_eq_zero, sub_eq_zero]

private theorem tendsto_symmAuxMap_half_iff (hR : IsSSCRegularizer R) (a x : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ (symmAuxMap R a)^[n] x) Filter.atTop (nhds (1 / 2)) ↔
      Filter.Tendsto (fun n : ℕ ↦ (symmForelMap R a)^[n] x) Filter.atTop (nhds (1 / 2)) := by
  simp only [Metric.tendsto_atTop, Real.dist_eq, hR.abs_symmAuxMap_iterate_sub_half]

/-- For $a > 0$ and $x \in (0, 1)$, $x$ is a fixed point of $f_a^2$ if and only if $x$ is a fixed
point of $g_a$. -/
theorem symmForelMap_sq_eq_self_iff (hR : IsSSCRegularizer R) {a x : ℝ} (ha : 0 < a)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (symmForelMap R a)^[2] x = x ↔ symmAuxMap R a x = x := by
  have hx2 : (forelMap R a (1 / 2))^[2] x ∈ Set.Ioo (0 : ℝ) 1 :=
    hR.iterate_forelMap_mem_Ioo a (1 / 2) hx 2
  change (forelMap R a (1 / 2))^[2] x = x ↔ 1 - forelMap R a (1 / 2) x = x
  rw [← hR.strictAntiOn_psiOf.injOn.eq_iff hx2 hx, hR.psiOf_iterate_forelMap a (1 / 2) hx 2]
  have hsum : ∑ k ∈ Finset.range 2, ((forelMap R a (1 / 2))^[k] x - 1 / 2) =
      x + forelMap R a (1 / 2) x - 1 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      Function.iterate_zero_apply, Function.iterate_one]
    ring
  rw [hsum]
  constructor
  · intro h
    have h1 : a * (x + forelMap R a (1 / 2) x - 1) = 0 := by linarith
    have h2 : x + forelMap R a (1 / 2) x - 1 = 0 := (mul_eq_zero.mp h1).resolve_left ha.ne'
    linarith
  · intro h
    have h1 : x + forelMap R a (1 / 2) x - 1 = 0 := by linarith
    rw [h1, mul_zero, add_zero]

/-- For $x \in (0, 1)$, $x$ is a fixed point of $g_a$ if and only if
$2\Psi(x) = -a(x - 1/2)$. -/
theorem symmAuxMap_eq_self_iff (hR : IsSSCRegularizer R) {a x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    symmAuxMap R a x = x ↔ 2 * psiOf R x = -a * (x - 1 / 2) := by
  have hfx : forelMap R a (1 / 2) x ∈ Set.Ioo (0 : ℝ) 1 := hR.forelMap_mem_Ioo a (1 / 2) hx
  have h1x : 1 - x ∈ Set.Ioo (0 : ℝ) 1 := one_sub_mem_Ioo hx
  have h1 : symmAuxMap R a x = x ↔ forelMap R a (1 / 2) x = 1 - x := by
    rw [symmAuxMap_apply]
    constructor <;> intro h <;> linarith
  rw [h1, ← hR.strictAntiOn_psiOf.injOn.eq_iff hfx h1x,
    hR.psiOf_forelMap a (1 / 2) hx, hR.psiOf_one_sub hx]
  constructor <;> intro h <;> linarith

/-- Global Block–Coppel convergence for the symmetric auxiliary map $g_a$: for every $a > 0$ and
every initial point $x \in (0, 1)$, the trajectory $n \mapsto g_a^n(x)$ converges to a fixed point
$c \in (0, 1)$ of $g_a$ (satisfying $f_a(c) = 1 - c$ and $2\Psi(c) = -a(c - 1/2)$), so
$f_a^{2n}(x) \to c$ and $f_a^{2n+1}(x) \to 1 - c$. -/
theorem exists_tendsto_symmAuxMap (hR : IsSSCRegularizer R) {a x : ℝ} (ha : 0 < a)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1,
      symmAuxMap R a c = c ∧
      symmForelMap R a c = 1 - c ∧
      2 * psiOf R c = -a * (c - 1 / 2) ∧
      Filter.Tendsto (fun n : ℕ ↦ (symmAuxMap R a)^[n] x) Filter.atTop (nhds c) ∧
      Filter.Tendsto (fun n : ℕ ↦ (symmForelMap R a)^[2 * n] x) Filter.atTop (nhds c) ∧
      Filter.Tendsto (fun n : ℕ ↦ (symmForelMap R a)^[2 * n + 1] x)
        Filter.atTop (nhds (1 - c)) := by
  obtain ⟨δ, hδ, hmaps_f, habs⟩ := hR.exists_absorbing_invariant_Icc ha half_mem_Ioo
  have hδ_le : δ ≤ 1 - δ := by linarith [hδ.2]
  have hIcc_sub : Set.Icc δ (1 - δ) ⊆ Set.Ioo (0 : ℝ) 1 := fun z hz ↦
    ⟨lt_of_lt_of_le hδ.1 hz.1, lt_of_le_of_lt hz.2 (by linarith [hδ.1])⟩
  have hflip_Icc : ∀ {z : ℝ}, z ∈ Set.Icc δ (1 - δ) → 1 - z ∈ Set.Icc δ (1 - δ) :=
    fun hz ↦ ⟨by linarith [hz.2], by linarith [hz.1]⟩
  have hmaps_g : Set.MapsTo (symmAuxMap R a) (Set.Icc δ (1 - δ)) (Set.Icc δ (1 - δ)) :=
    fun z hz ↦ hflip_Icc (hmaps_f hz)
  have hfix2_g : Function.fixedPoints ((symmAuxMap R a)^[2]) ∩ Set.Icc δ (1 - δ) =
      Function.fixedPoints (symmAuxMap R a) ∩ Set.Icc δ (1 - δ) := by
    ext z
    simp only [Set.mem_inter_iff, Function.mem_fixedPoints, Function.IsFixedPt]
    refine ⟨fun ⟨hz2, hz_mem⟩ ↦ ⟨?_, hz_mem⟩, fun ⟨hz1, hz_mem⟩ ↦ ⟨?_, hz_mem⟩⟩
    · rw [hR.symmAuxMap_iterate_two] at hz2
      exact (hR.symmForelMap_sq_eq_self_iff ha (hIcc_sub hz_mem)).mp hz2
    · exact (Function.IsFixedPt.iterate hz1 2).eq
  obtain ⟨N, hN⟩ := habs x hx
  have hy_mem : (symmAuxMap R a)^[N] x ∈ Set.Icc δ (1 - δ) := by
    rcases hR.symmAuxMap_iterate_eq_or_one_sub a N x with h | h
    · rw [h]; exact hN N le_rfl
    · rw [h]; exact hflip_Icc (hN N le_rfl)
  obtain ⟨c, ⟨hc_fix, hc_Icc⟩, hc_tend_shift⟩ :=
    tendsto_fixedPt_of_fixedPoints_sq_eq hδ_le (hR.continuous_symmAuxMap a).continuousOn
      hmaps_g hfix2_g hy_mem
  have hc_Ioo : c ∈ Set.Ioo (0 : ℝ) 1 := hIcc_sub hc_Icc
  have hc_tend : Filter.Tendsto (fun n : ℕ ↦ (symmAuxMap R a)^[n] x) Filter.atTop (nhds c) := by
    have heq : (fun k : ℕ ↦ (symmAuxMap R a)^[k] ((symmAuxMap R a)^[N] x)) =
        fun k : ℕ ↦ (symmAuxMap R a)^[k + N] x :=
      funext fun k ↦ (Function.iterate_add_apply (symmAuxMap R a) k N x).symm
    rw [heq] at hc_tend_shift
    exact (tendsto_add_atTop_iff_nat N).mp hc_tend_shift
  have hc_forel : symmForelMap R a c = 1 - c := by
    have h : 1 - symmForelMap R a c = c := hc_fix
    linarith
  have hc_psi : 2 * psiOf R c = -a * (c - 1 / 2) :=
    (hR.symmAuxMap_eq_self_iff hc_Ioo).mp hc_fix
  have h2n_atTop : Filter.Tendsto (fun n : ℕ ↦ 2 * n) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.mul_le_mul_left 2 h)
      fun m ↦ ⟨m, by omega⟩
  have h2n1_atTop : Filter.Tendsto (fun n : ℕ ↦ 2 * n + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega)
      fun m ↦ ⟨m, by omega⟩
  have heven : Filter.Tendsto (fun n : ℕ ↦ (symmForelMap R a)^[2 * n] x)
      Filter.atTop (nhds c) := by
    have heq : (fun n : ℕ ↦ (symmForelMap R a)^[2 * n] x) =
        fun n : ℕ ↦ (symmAuxMap R a)^[2 * n] x :=
      funext fun n ↦ (hR.symmAuxMap_iterate_two_mul a n x).symm
    rw [heq]
    exact hc_tend.comp h2n_atTop
  have hodd : Filter.Tendsto (fun n : ℕ ↦ (symmForelMap R a)^[2 * n + 1] x)
      Filter.atTop (nhds (1 - c)) := by
    have heq : (fun n : ℕ ↦ (symmForelMap R a)^[2 * n + 1] x) =
        fun n : ℕ ↦ 1 - (symmAuxMap R a)^[2 * n + 1] x := by
      ext n
      rw [hR.symmAuxMap_iterate_two_mul_add_one, sub_sub_cancel]
    rw [heq]
    exact tendsto_const_nhds.sub (hc_tend.comp h2n1_atTop)
  exact ⟨c, hc_Ioo, hc_fix, hc_forel, hc_psi, hc_tend, heven, hodd⟩

/-- For sufficiently small $a > 0$, the fixed point $1/2$ is locally attracting
($|f_a'(1/2)| < 1$) and every trajectory of $f_a$ starting in $(0, 1)$ converges to $1/2$. -/
theorem exists_small_a_tendsto_symmForelMap_half (hR : IsSSCRegularizer R) :
    ∃ a₀ > 0, ∀ a ∈ Set.Ioo 0 a₀,
      |deriv (symmForelMap R a) (1 / 2)| < 1 ∧
      ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        Filter.Tendsto (fun n : ℕ ↦ (symmForelMap R a)^[n] x) Filter.atTop (nhds (1 / 2)) := by
  let d : ℝ := deriv (psiOf R) (1 / 2)
  have hd_neg : d < 0 := hR.deriv_psiOf_neg half_mem_Ioo
  have hderiv : HasDerivAt (psiOf R) d (1 / 2) :=
    (hR.differentiableAt_psiOf half_mem_Ioo).hasDerivAt
  have hlim : Filter.Tendsto (slope (psiOf R) (1 / 2))
      (nhdsWithin (1 / 2) {1 / 2}ᶜ) (nhds d) :=
    hasDerivAt_iff_tendsto_slope.mp hderiv
  have hev : ∀ᶠ z : ℝ in nhdsWithin (1 / 2) {1 / 2}ᶜ,
      (psiOf R z - psiOf R (1 / 2)) / (z - 1 / 2) < d / 2 := by
    filter_upwards [hlim.eventually (Iio_mem_nhds (show d < d / 2 by linarith))] with z hz
    rwa [slope_def_field] at hz
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨η₁, hη₁, hball⟩ := hev
  let η : ℝ := min η₁ (1 / 4)
  have hη_pos : 0 < η := lt_min hη₁ (by norm_num)
  have hη_le_quarter : η ≤ 1 / 4 := min_le_right η₁ (1 / 4)
  have h_half_sub_η : 1 / 2 - η ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by linarith, by linarith⟩
  have hpsi_η_pos : 0 < psiOf R (1 / 2 - η) := by
    rw [← hR.psiOf_half]
    exact hR.strictAntiOn_psiOf h_half_sub_η half_mem_Ioo (by linarith)
  let a₀ : ℝ := min (-d) (4 * psiOf R (1 / 2 - η))
  have ha₀_pos : 0 < a₀ := lt_min (by linarith) (by positivity)
  refine ⟨a₀, ha₀_pos, fun a ha ↦ ?_⟩
  have ha_lt_neg_d : a < -d := lt_of_lt_of_le ha.2 (min_le_left _ _)
  have ha_lt_4psi : a < 4 * psiOf R (1 / 2 - η) := lt_of_lt_of_le ha.2 (min_le_right _ _)
  have h_attract : |deriv (symmForelMap R a) (1 / 2)| < 1 :=
    (hR.abs_deriv_forelMap_self_lt_one_iff half_mem_Ioo).mpr ⟨ha.1, by linarith⟩
  refine ⟨h_attract, fun x hx ↦ ?_⟩
  obtain ⟨c, hc_Ioo, _, _, hc_psi, hc_tend, _, _⟩ := hR.exists_tendsto_symmAuxMap ha.1 hx
  have h_no_left : ∀ z ∈ Set.Ioo (0 : ℝ) (1 / 2), 2 * psiOf R z ≠ -a * (z - 1 / 2) := by
    intro z hz
    have h_pos_sub : 0 < 1 / 2 - z := sub_pos.mpr hz.2
    rcases lt_or_ge (1 / 2 - η) z with hnear | hfar
    · have hdist : dist z (1 / 2) < η₁ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [min_le_left η₁ (1 / 4)], by linarith [hz.2, min_le_left η₁ (1 / 4)]⟩
      have hslope := hball hdist hz.2.ne
      rw [hR.psiOf_half, sub_zero] at hslope
      have hmul := mul_lt_mul_of_pos_right hslope h_pos_sub
      have hcancel : psiOf R z / (z - 1 / 2) * (1 / 2 - z) = -psiOf R z := by
        rw [← neg_sub (1 / 2) z, div_neg, neg_mul, div_mul_cancel₀ _ h_pos_sub.ne']
      rw [hcancel] at hmul
      nlinarith
    · have hpsi_ge : psiOf R (1 / 2 - η) ≤ psiOf R z :=
        hR.strictAntiOn_psiOf.antitoneOn (⟨hz.1, by linarith⟩) h_half_sub_η hfar
      have h_lt_half : 1 / 2 - z < 1 / 2 := by linarith [hz.1]
      nlinarith
  have hc_eq_half : c = 1 / 2 := by
    rcases lt_trichotomy c (1 / 2) with hlt | rfl | hgt
    · exact (h_no_left c ⟨hc_Ioo.1, hlt⟩ hc_psi).elim
    · rfl
    · have h1c : 1 - c ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by linarith [hc_Ioo.2], by linarith⟩
      have h1c_psi : 2 * psiOf R (1 - c) = -a * ((1 - c) - 1 / 2) := by
        rw [hR.psiOf_one_sub hc_Ioo]
        linarith
      exact (h_no_left (1 - c) h1c h1c_psi).elim
  rw [hc_eq_half] at hc_tend
  exact (hR.tendsto_symmAuxMap_half_iff a x).mp hc_tend

/-- Whenever $a > -2\Psi'(1/2)$, there exists $\sigma_a \in (0, 1/2)$ such that
$2\Psi(\sigma_a) = -a(\sigma_a - 1/2)$, $f_a(\sigma_a) = 1 - \sigma_a$,
$f_a(1 - \sigma_a) = \sigma_a$, and $\sigma_a$ has minimal period $2$ under $f_a$. -/
theorem exists_symm_period_two_of_neg_two_mul_deriv_lt (hR : IsSSCRegularizer R) {a : ℝ}
    (ha : -2 * deriv (psiOf R) (1 / 2) < a) :
    ∃ σ_a ∈ Set.Ioo (0 : ℝ) (1 / 2),
      2 * psiOf R σ_a = -a * (σ_a - 1 / 2) ∧
      symmForelMap R a σ_a = 1 - σ_a ∧
      symmForelMap R a (1 - σ_a) = σ_a ∧
      Function.minimalPeriod (symmForelMap R a) σ_a = 2 := by
  let h : ℝ → ℝ := fun x ↦ 2 * psiOf R x + a * (x - 1 / 2)
  have hh_half : h (1 / 2) = 0 := by
    dsimp only [h]; rw [hR.psiOf_half]; ring
  have hh_deriv : HasDerivAt (fun x : ℝ ↦ h x + x)
      (2 * deriv (psiOf R) (1 / 2) + a + 1) (1 / 2) := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 2 * psiOf R x) (2 * deriv (psiOf R) (1 / 2)) (1 / 2) :=
      ((hR.differentiableAt_psiOf half_mem_Ioo).hasDerivAt).const_mul 2
    have h2 : HasDerivAt (fun x : ℝ ↦ a * (x - 1 / 2)) (a * 1) (1 / 2) :=
      ((hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2)).const_mul a
    rw [mul_one] at h2
    exact (h1.add h2).add (hasDerivAt_id (1 / 2 : ℝ))
  obtain ⟨η, hη, hleft, _⟩ :=
    exists_repelling_nhds_of_one_lt_deriv (by rw [hh_half, zero_add]) hh_deriv (by linarith)
  let z₂ : ℝ := 1 / 2 - min (η / 2) (1 / 4)
  have hz₂_mem : z₂ ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
    have hpos : 0 < min (η / 2) (1 / 4) := lt_min (half_pos hη) (by norm_num)
    have hle : min (η / 2) (1 / 4) ≤ 1 / 4 := min_le_right _ _
    dsimp only [z₂]; exact ⟨by linarith, by linarith⟩
  have hz₂_neg : h z₂ < 0 := by
    have hlt := hleft z₂ ⟨by dsimp only [z₂]; linarith [min_le_left (η / 2) (1 / 4)], hz₂_mem.2⟩
    linarith
  have hd_neg : deriv (psiOf R) (1 / 2) < 0 := hR.deriv_psiOf_neg half_mem_Ioo
  have ha_pos : 0 < a := by linarith
  have h_top : ∀ᶠ x : ℝ in nhdsWithin 0 (Set.Ioi 0),
      x ∈ Set.Ioo (0 : ℝ) z₂ ∧ a < psiOf R x := by
    have hIoo : Set.Ioo (0 : ℝ) z₂ ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Filter.inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds hz₂_mem.1))
    exact Filter.Eventually.and hIoo (hR.tendsto_psiOf_zero.eventually_gt_atTop a)
  obtain ⟨z₁, hz₁_mem, hz₁_psi⟩ := h_top.exists
  have hz₁_pos : 0 < h z₁ := by
    have h1 : -a < a * (z₁ - 1 / 2) := by
      have : -1 < z₁ - 1 / 2 := by linarith [hz₁_mem.1]
      nlinarith
    dsimp only [h]; linarith
  have hz₁₂ : z₁ ≤ z₂ := hz₁_mem.2.le
  have hIcc_sub : Set.Icc z₁ z₂ ⊆ Set.Ioo (0 : ℝ) 1 := fun z hz ↦
    ⟨lt_of_lt_of_le hz₁_mem.1 hz.1, lt_of_le_of_lt hz.2 (by linarith [hz₂_mem.2])⟩
  have hh_cont : ContinuousOn h (Set.Icc z₁ z₂) :=
    ((continuousOn_const.mul (hR.continuousOn_psiOf.mono hIcc_sub)).add
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
  obtain ⟨σ_a, hσ_Icc, hσ_zero⟩ :=
    intermediate_value_Icc' hz₁₂ hh_cont ⟨hz₂_neg.le, hz₁_pos.le⟩
  have hσ_mem : σ_a ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    ⟨lt_of_lt_of_le hz₁_mem.1 hσ_Icc.1, lt_of_le_of_lt hσ_Icc.2 hz₂_mem.2⟩
  have hσ_Ioo : σ_a ∈ Set.Ioo (0 : ℝ) 1 := ⟨hσ_mem.1, by linarith [hσ_mem.2]⟩
  have hσ_psi : 2 * psiOf R σ_a = -a * (σ_a - 1 / 2) := by
    dsimp only [h] at hσ_zero; linarith
  have hσ_aux : symmAuxMap R a σ_a = σ_a :=
    (hR.symmAuxMap_eq_self_iff hσ_Ioo).mpr hσ_psi
  have hσ_forel : symmForelMap R a σ_a = 1 - σ_a := by
    have h1 : 1 - symmForelMap R a σ_a = σ_a := hσ_aux
    linarith
  have h1σ_forel : symmForelMap R a (1 - σ_a) = σ_a := by
    rw [hR.symmForelMap_one_sub, hσ_forel, sub_sub_cancel]
  have hσ_mp : Function.minimalPeriod (symmForelMap R a) σ_a = 2 := by
    have hper2 : Function.IsPeriodicPt (symmForelMap R a) 2 σ_a := by
      change symmForelMap R a (symmForelMap R a σ_a) = σ_a
      rw [hσ_forel, h1σ_forel]
    have hne1 : symmForelMap R a σ_a ≠ σ_a := by
      rw [hσ_forel]; linarith [hσ_mem.2]
    have hle : Function.minimalPeriod (symmForelMap R a) σ_a ≤ 2 :=
      hper2.minimalPeriod_le (by omega)
    have hpos : 0 < Function.minimalPeriod (symmForelMap R a) σ_a :=
      hper2.minimalPeriod_pos (by omega)
    have hne_mp1 : Function.minimalPeriod (symmForelMap R a) σ_a ≠ 1 :=
      fun h1 ↦ hne1 (Function.minimalPeriod_eq_one_iff_isFixedPt.mp h1)
    omega
  exact ⟨σ_a, hσ_mem, hσ_psi, hσ_forel, h1σ_forel, hσ_mp⟩

/-- For $a > -2\Psi'(1/2)$ and $x \in (0, 1)$, the trajectory $n \mapsto f_a^n(x)$ converges to the
repelling fixed point $1/2$ if and only if it hits $1/2$ in finitely many steps
($\exists N,\; f_a^N(x) = 1/2$). -/
theorem tendsto_symmForelMap_half_iff_exists_iterate_eq (hR : IsSSCRegularizer R) {a x : ℝ}
    (ha : -2 * deriv (psiOf R) (1 / 2) < a) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Filter.Tendsto (fun n : ℕ ↦ (symmForelMap R a)^[n] x) Filter.atTop (nhds (1 / 2)) ↔
      ∃ N : ℕ, (symmForelMap R a)^[N] x = 1 / 2 := by
  have hd_neg : deriv (psiOf R) (1 / 2) < 0 := hR.deriv_psiOf_neg half_mem_Ioo
  have ha_pos : 0 < a := by linarith
  obtain ⟨δ, hδ, hmaps_f, habs⟩ := hR.exists_absorbing_invariant_Icc ha_pos half_mem_Ioo
  have hδ_le : δ ≤ 1 - δ := by linarith [hδ.2]
  have hIcc_sub : Set.Icc δ (1 - δ) ⊆ Set.Ioo (0 : ℝ) 1 := fun z hz ↦
    ⟨lt_of_lt_of_le hδ.1 hz.1, lt_of_le_of_lt hz.2 (by linarith [hδ.1])⟩
  have hflip_Icc : ∀ {z : ℝ}, z ∈ Set.Icc δ (1 - δ) → 1 - z ∈ Set.Icc δ (1 - δ) :=
    fun hz ↦ ⟨by linarith [hz.2], by linarith [hz.1]⟩
  have hmaps_g : Set.MapsTo (symmAuxMap R a) (Set.Icc δ (1 - δ)) (Set.Icc δ (1 - δ)) :=
    fun z hz ↦ hflip_Icc (hmaps_f hz)
  have hfix2_g : Function.fixedPoints ((symmAuxMap R a)^[2]) ∩ Set.Icc δ (1 - δ) =
      Function.fixedPoints (symmAuxMap R a) ∩ Set.Icc δ (1 - δ) := by
    ext z
    simp only [Set.mem_inter_iff, Function.mem_fixedPoints, Function.IsFixedPt]
    refine ⟨fun ⟨hz2, hz_mem⟩ ↦ ⟨?_, hz_mem⟩, fun ⟨hz1, hz_mem⟩ ↦ ⟨?_, hz_mem⟩⟩
    · rw [hR.symmAuxMap_iterate_two] at hz2
      exact (hR.symmForelMap_sq_eq_self_iff ha_pos (hIcc_sub hz_mem)).mp hz2
    · exact (Function.IsFixedPt.iterate hz1 2).eq
  have hderiv_g : HasDerivAt (symmAuxMap R a)
      (-((deriv (psiOf R) (1 / 2) + a) / deriv (psiOf R) (1 / 2))) (1 / 2) := by
    have hf := hR.hasDerivAt_forelMap a (1 / 2) half_mem_Ioo
    rw [hR.forelMap_self a half_mem_Ioo] at hf
    exact hf.const_sub 1
  have hd_gt_one : 1 < -((deriv (psiOf R) (1 / 2) + a) / deriv (psiOf R) (1 / 2)) := by
    have hEq : -((deriv (psiOf R) (1 / 2) + a) / deriv (psiOf R) (1 / 2)) =
        (deriv (psiOf R) (1 / 2) + a) / (-deriv (psiOf R) (1 / 2)) := by
      rw [div_neg]
    rw [hEq, one_lt_div (neg_pos.mpr hd_neg)]
    linarith
  obtain ⟨N₀, hN₀⟩ := habs x hx
  have hy_mem : (symmAuxMap R a)^[N₀] x ∈ Set.Icc δ (1 - δ) := by
    rcases hR.symmAuxMap_iterate_eq_or_one_sub a N₀ x with h | h
    · rw [h]; exact hN₀ N₀ le_rfl
    · rw [h]; exact hflip_Icc (hN₀ N₀ le_rfl)
  have hrep := tendsto_repelling_fixedPt_iff_of_one_lt_deriv hδ_le
    (hR.continuous_symmAuxMap a).continuousOn hmaps_g hfix2_g
    (hR.symmAuxMap_half a) hderiv_g hd_gt_one hy_mem
  rw [← hR.tendsto_symmAuxMap_half_iff]
  have hshift : Filter.Tendsto (fun k : ℕ ↦ (symmAuxMap R a)^[k] ((symmAuxMap R a)^[N₀] x))
      Filter.atTop (nhds (1 / 2)) ↔
      Filter.Tendsto (fun n : ℕ ↦ (symmAuxMap R a)^[n] x) Filter.atTop (nhds (1 / 2)) := by
    have heq : (fun k : ℕ ↦ (symmAuxMap R a)^[k] ((symmAuxMap R a)^[N₀] x)) =
        fun k : ℕ ↦ (symmAuxMap R a)^[k + N₀] x :=
      funext fun k ↦ (Function.iterate_add_apply (symmAuxMap R a) k N₀ x).symm
    rw [heq]
    exact tendsto_add_atTop_iff_nat (f := fun n : ℕ ↦ (symmAuxMap R a)^[n] x) N₀
  rw [← hshift, hrep]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k + N₀, ?_⟩
    rw [← hR.symmAuxMap_iterate_eq_half_iff, Function.iterate_add_apply]
    exact hk
  · rintro ⟨N, hN⟩
    rw [← hR.symmAuxMap_iterate_eq_half_iff] at hN
    have hfix_half : Function.IsFixedPt (symmAuxMap R a) (1 / 2) := hR.symmAuxMap_half a
    refine ⟨N, ?_⟩
    rw [← Function.iterate_add_apply (symmAuxMap R a) N N₀ x, add_comm,
      Function.iterate_add_apply, hN, hfix_half.iterate N₀]

/-- For $a > -2\Psi'(1/2)$ and any initial point $x \in (0, 1)$ whose trajectory never hits $1/2$
($\forall N,\; f_a^N(x) \neq 1/2$), there exists a symmetric period-$2$ point
$\sigma \in (0, 1/2)$ of $f_a$ ($f_a(\sigma) = 1 - \sigma$, $f_a(1 - \sigma) = \sigma$,
$2\Psi(\sigma) = -a(\sigma - 1/2)$) such that the even and odd subsequences $f_a^{2n}(x)$ and
$f_a^{2n+1}(x)$ converge to $\sigma$ and $1 - \sigma$ (in one of the two orders). -/
theorem exists_symm_period_two_limit_of_forall_iterate_ne_half (hR : IsSSCRegularizer R)
    {a x : ℝ} (ha : -2 * deriv (psiOf R) (1 / 2) < a) (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hne : ∀ N : ℕ, (symmForelMap R a)^[N] x ≠ 1 / 2) :
    ∃ σ ∈ Set.Ioo (0 : ℝ) (1 / 2),
      2 * psiOf R σ = -a * (σ - 1 / 2) ∧
      symmForelMap R a σ = 1 - σ ∧
      symmForelMap R a (1 - σ) = σ ∧
      Function.minimalPeriod (symmForelMap R a) σ = 2 ∧
      ((Filter.Tendsto (fun n : ℕ ↦ (symmForelMap R a)^[2 * n] x) Filter.atTop (nhds σ) ∧
        Filter.Tendsto (fun n : ℕ ↦ (symmForelMap R a)^[2 * n + 1] x)
          Filter.atTop (nhds (1 - σ))) ∨
       (Filter.Tendsto (fun n : ℕ ↦ (symmForelMap R a)^[2 * n] x)
          Filter.atTop (nhds (1 - σ)) ∧
        Filter.Tendsto (fun n : ℕ ↦ (symmForelMap R a)^[2 * n + 1] x) Filter.atTop (nhds σ))) := by
  have hd_neg : deriv (psiOf R) (1 / 2) < 0 := hR.deriv_psiOf_neg half_mem_Ioo
  have ha_pos : 0 < a := by linarith
  obtain ⟨c, hc_Ioo, _, hc_forel, hc_psi, hc_tend, heven, hodd⟩ :=
    hR.exists_tendsto_symmAuxMap ha_pos hx
  have hc_ne_half : c ≠ 1 / 2 := by
    intro h_eq
    rw [h_eq, hR.tendsto_symmAuxMap_half_iff,
      hR.tendsto_symmForelMap_half_iff_exists_iterate_eq ha hx] at hc_tend
    obtain ⟨N, hN⟩ := hc_tend
    exact hne N hN
  have h_mp2 : ∀ {σ : ℝ}, σ ∈ Set.Ioo (0 : ℝ) (1 / 2) → symmForelMap R a σ = 1 - σ →
      symmForelMap R a (1 - σ) = σ ∧ Function.minimalPeriod (symmForelMap R a) σ = 2 := by
    intro σ hσ hσ_f
    have h1σ_f : symmForelMap R a (1 - σ) = σ := by
      rw [hR.symmForelMap_one_sub, hσ_f, sub_sub_cancel]
    have hper2 : Function.IsPeriodicPt (symmForelMap R a) 2 σ := by
      change symmForelMap R a (symmForelMap R a σ) = σ
      rw [hσ_f, h1σ_f]
    have hne1 : symmForelMap R a σ ≠ σ := by rw [hσ_f]; linarith [hσ.2]
    have hle : Function.minimalPeriod (symmForelMap R a) σ ≤ 2 :=
      hper2.minimalPeriod_le (by omega)
    have hpos : 0 < Function.minimalPeriod (symmForelMap R a) σ :=
      hper2.minimalPeriod_pos (by omega)
    have hne_mp1 : Function.minimalPeriod (symmForelMap R a) σ ≠ 1 :=
      fun h1 ↦ hne1 (Function.minimalPeriod_eq_one_iff_isFixedPt.mp h1)
    exact ⟨h1σ_f, by omega⟩
  rcases lt_or_gt_of_ne hc_ne_half with hlt | hgt
  · have hc_half : c ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨hc_Ioo.1, hlt⟩
    obtain ⟨h1c_f, hmp⟩ := h_mp2 hc_half hc_forel
    exact ⟨c, hc_half, hc_psi, hc_forel, h1c_f, hmp, Or.inl ⟨heven, hodd⟩⟩
  · have h1c_half : 1 - c ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by linarith [hc_Ioo.2], by linarith⟩
    have h1c_psi : 2 * psiOf R (1 - c) = -a * ((1 - c) - 1 / 2) := by
      rw [hR.psiOf_one_sub hc_Ioo]; linarith
    have h1c_f : symmForelMap R a (1 - c) = 1 - (1 - c) := by
      rw [hR.symmForelMap_one_sub, hc_forel]
    obtain ⟨hc_f', hmp⟩ := h_mp2 h1c_half h1c_f
    refine ⟨1 - c, h1c_half, h1c_psi, h1c_f, hc_f', hmp, Or.inr ⟨?_, hodd⟩⟩
    rwa [sub_sub_cancel]

/-- If every point fiber $f_a^{-1}(\{y\}) \cap (0, 1)$ is countable (which holds whenever $\Psi$ is
real-analytic or piecewise strictly monotone with countably many critical points), then the set of
initial points $x \in (0, 1)$ whose trajectories eventually fall into $1/2$ is countable. -/
theorem countable_eventually_half_of_countable_fibers (hR : IsSSCRegularizer R) {a : ℝ}
    (hfib : ∀ y : ℝ, ((symmForelMap R a) ⁻¹' {y} ∩ Set.Ioo (0 : ℝ) 1).Countable) :
    {x ∈ Set.Ioo (0 : ℝ) 1 | ∃ N : ℕ, (symmForelMap R a)^[N] x = 1 / 2}.Countable := by
  have h_iter : ∀ N : ℕ, ∀ y : ℝ,
      (((symmForelMap R a)^[N]) ⁻¹' {y} ∩ Set.Ioo (0 : ℝ) 1).Countable := by
    intro N
    induction N with
    | zero =>
      intro y
      exact (Set.countable_singleton y).mono Set.inter_subset_left
    | succ N ih =>
      intro y
      have hsub : ((symmForelMap R a)^[N + 1]) ⁻¹' {y} ∩ Set.Ioo (0 : ℝ) 1 ⊆
          ⋃ z ∈ ((symmForelMap R a)^[N]) ⁻¹' {y} ∩ Set.Ioo (0 : ℝ) 1,
            ((symmForelMap R a) ⁻¹' {z} ∩ Set.Ioo (0 : ℝ) 1) := by
        rintro x ⟨hx_iter, hx_Ioo⟩
        rw [Set.mem_iUnion₂]
        refine ⟨symmForelMap R a x, ⟨?_, hR.forelMap_mem_Ioo a (1 / 2) hx_Ioo⟩, rfl, hx_Ioo⟩
        simpa only [Set.mem_preimage, Set.mem_singleton_iff, Function.iterate_succ_apply]
          using hx_iter
      exact ((ih y).biUnion fun z _ ↦ hfib z).mono hsub
  have heq : {x ∈ Set.Ioo (0 : ℝ) 1 | ∃ N : ℕ, (symmForelMap R a)^[N] x = 1 / 2} =
      ⋃ N : ℕ, (((symmForelMap R a)^[N]) ⁻¹' {1 / 2} ∩ Set.Ioo (0 : ℝ) 1) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨hx, N, hN⟩ ↦ ⟨N, hN, hx⟩, fun ⟨N, hN, hx⟩ ↦ ⟨hx, N, hN⟩⟩
  rw [heq]
  exact Set.countable_iUnion fun N ↦ h_iter N (1 / 2)

/-- Every point $x \in \mathbb{R}$ that is periodic under `symmForelMap R a` ($b = 1/2$, $a > 0$)
is fixed by $f_a^2$ and hence has minimal period $1$ or $2$ (`minimalPeriod ... ∣ 2`). -/
theorem minimalPeriod_dvd_two_of_symmForelMap (hR : IsSSCRegularizer R) {a x : ℝ} (ha : 0 < a)
    (hper : 0 < Function.minimalPeriod (symmForelMap R a) x) :
    Function.minimalPeriod (symmForelMap R a) x ∣ 2 := by
  by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
  · let m := Function.minimalPeriod (symmForelMap R a) x
    obtain ⟨c, _, _, _, _, _, heven, hodd⟩ := hR.exists_tendsto_symmAuxMap ha hx
    have hm_per : Function.IsPeriodicPt (symmForelMap R a) m x :=
      Function.isPeriodicPt_minimalPeriod (symmForelMap R a) x
    have h2m_per : Function.IsPeriodicPt (symmForelMap R a) (2 * m) x := hm_per.const_mul 2
    have hmono : Filter.Tendsto (fun k : ℕ ↦ m * k) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.mul_le_mul_left m h)
        fun K ↦ ⟨K, by nlinarith [Nat.succ_le_of_lt hper]⟩
    have hconst_x : ∀ k : ℕ, (symmForelMap R a)^[2 * (m * k)] x = x := fun k ↦ by
      rw [show 2 * (m * k) = k * (2 * m) by ring]; exact (h2m_per.const_mul k).eq
    have hsub_even : Filter.Tendsto (fun _ : ℕ ↦ x) Filter.atTop (nhds c) :=
      (heven.comp hmono).congr hconst_x
    have hxc : x = c := tendsto_nhds_unique tendsto_const_nhds hsub_even
    have hsub_fx : Filter.Tendsto (fun _ : ℕ ↦ symmForelMap R a x) Filter.atTop (nhds (1 - c)) :=
      (hodd.comp hmono).congr fun k ↦ by
        dsimp only [Function.comp_apply]
        rw [Function.iterate_succ_apply', hconst_x k]
    have hfx : symmForelMap R a x = 1 - c := tendsto_nhds_unique tendsto_const_nhds hsub_fx
    have hp2 : Function.IsPeriodicPt (symmForelMap R a) 2 x := by
      change symmForelMap R a (symmForelMap R a x) = x
      rw [hfx, ← hxc, hR.symmForelMap_one_sub, hfx, ← hxc, sub_sub_cancel]
    exact hp2.minimalPeriod_dvd
  · rcases eq_or_ne x 0 with rfl | hx0
    · have h0 : Function.IsPeriodicPt (symmForelMap R a) 2 0 :=
        Function.IsFixedPt.iterate (symmForelMap_zero R a) 2
      exact h0.minimalPeriod_dvd
    · rcases eq_or_ne x 1 with rfl | hx1
      · have h1 : Function.IsPeriodicPt (symmForelMap R a) 2 1 :=
          Function.IsFixedPt.iterate (symmForelMap_one R a) 2
        exact h1.minimalPeriod_dvd
      · exfalso
        have hm_per := Function.isPeriodicPt_minimalPeriod (symmForelMap R a) x
        have hstep : (symmForelMap R a)^[Function.minimalPeriod (symmForelMap R a) x] x =
            if x < 0 then 0 else 1 := by
          rcases Nat.exists_eq_succ_of_ne_zero hper.ne' with ⟨k, hk⟩
          rw [hk, Function.iterate_succ_apply]
          rcases lt_or_gt_of_ne hx0 with hlt0 | hgt0
          · simp only [hlt0, ↓reduceIte, symmForelMap_apply, forelMap_of_le_zero _ _ _ hlt0.le]
            exact (Function.IsFixedPt.iterate (symmForelMap_zero R a) k).eq
          · have hgt1 : 1 < x := lt_of_le_of_ne (by by_contra h; exact hx ⟨hgt0, not_le.mp h⟩)
              hx1.symm
            simp only [not_lt.mpr hgt0.le, ↓reduceIte, symmForelMap_apply,
              forelMap_of_one_le _ _ _ hgt1.le]
            exact (Function.IsFixedPt.iterate (symmForelMap_one R a) k).eq
        rw [hm_per.eq] at hstep
        split_ifs at hstep with hlt0
        · exact hx0 hstep
        · exact hx1 hstep

/-- For every $R \in \mathbf{SSC}$, $a > 0$, and $x, y \in \mathbb{R}$, every pair of orbits under
`symmForelMap R a` converges along even and odd subsequences to limits at equal or fixed distances,
so $(x, y)$ is never a metric Li–Yorke pair. -/
theorem not_isLiYorkePair_symmForelMap (hR : IsSSCRegularizer R) {a : ℝ} (ha : 0 < a)
    (x y : ℝ) :
    ¬ Dynamics.IsMetricLiYorkePair (symmForelMap R a) x y := by
  have horb : ∀ z : ℝ, ∃ cE cO : ℝ,
      ((cE ∈ Set.Ioo (0 : ℝ) 1 ∧ cO = 1 - cE) ∨ (cE = 0 ∧ cO = 0) ∨ (cE = 1 ∧ cO = 1)) ∧
      Filter.Tendsto (fun n : ℕ ↦ (symmForelMap R a)^[2 * n] z) Filter.atTop (nhds cE) ∧
      Filter.Tendsto (fun n : ℕ ↦ (symmForelMap R a)^[2 * n + 1] z) Filter.atTop (nhds cO) := by
    intro z
    by_cases hz : z ∈ Set.Ioo (0 : ℝ) 1
    · obtain ⟨c, hc_Ioo, _, _, _, _, heven, hodd⟩ := hR.exists_tendsto_symmAuxMap ha hz
      exact ⟨c, 1 - c, Or.inl ⟨hc_Ioo, rfl⟩, heven, hodd⟩
    · rcases le_or_gt z 0 with hz0 | hz0
      · have h0 : symmForelMap R a z = 0 := forelMap_of_le_zero _ _ _ hz0
        have hfix0 : Function.IsFixedPt (symmForelMap R a) 0 := symmForelMap_zero R a
        refine ⟨0, 0, Or.inr (Or.inl ⟨rfl, rfl⟩), ?_, ?_⟩
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [Filter.eventually_ne_atTop 0] with n hn
          rcases Nat.exists_eq_succ_of_ne_zero hn with ⟨k, rfl⟩
          rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Function.iterate_succ_apply,
            h0, hfix0.iterate]
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards with n
          rw [Function.iterate_succ_apply, h0, hfix0.iterate]
      · have hz1 : 1 ≤ z := by by_contra hlt; exact hz ⟨hz0, not_le.mp hlt⟩
        have h1 : symmForelMap R a z = 1 := forelMap_of_one_le _ _ _ hz1
        have hfix1 : Function.IsFixedPt (symmForelMap R a) 1 := symmForelMap_one R a
        refine ⟨1, 1, Or.inr (Or.inr ⟨rfl, rfl⟩), ?_, ?_⟩
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [Filter.eventually_ne_atTop 0] with n hn
          rcases Nat.exists_eq_succ_of_ne_zero hn with ⟨k, rfl⟩
          rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Function.iterate_succ_apply,
            h1, hfix1.iterate]
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards with n
          rw [Function.iterate_succ_apply, h1, hfix1.iterate]
  obtain ⟨cxE, cxO, hpx, hxE, hxO⟩ := horb x
  obtain ⟨cyE, cyO, hpy, hyE, hyO⟩ := horb y
  intro hLY
  rw [isMetricLiYorkePair_real_iff] at hLY
  obtain ⟨hclose, ε₀, hε₀_pos, hfar⟩ := hLY
  have hdE := (hxE.sub hyE).abs
  have hdO := (hxO.sub hyO).abs
  have hmin_zero : min |cxE - cyE| |cxO - cyO| = 0 := by
    by_contra hne
    have hpos : 0 < min |cxE - cyE| |cxO - cyO| :=
      lt_of_le_of_ne (le_min (abs_nonneg _) (abs_nonneg _)) (Ne.symm hne)
    let δ := min |cxE - cyE| |cxO - cyO| / 2
    have hE_ev := hdE.eventually (Ioi_mem_nhds (show δ < |cxE - cyE| by
      dsimp [δ]; linarith [min_le_left |cxE - cyE| |cxO - cyO|]))
    have hO_ev := hdO.eventually (Ioi_mem_nhds (show δ < |cxO - cyO| by
      dsimp [δ]; linarith [min_le_right |cxE - cyE| |cxO - cyO|]))
    rw [Filter.eventually_atTop] at hE_ev hO_ev
    obtain ⟨NE, hNE⟩ := hE_ev; obtain ⟨NO, hNO⟩ := hO_ev
    obtain ⟨k, hk_ge, hk_lt⟩ := hclose δ (half_pos hpos) (2 * max NE NO + 2)
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · exact (hNE m (by omega)).not_gt hk_lt
    · exact (hNO m (by omega)).not_gt hk_lt
  have h_both_zero : |cxE - cyE| = 0 ∧ |cxO - cyO| = 0 := by
    rcases min_cases |cxE - cyE| |cxO - cyO| with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · have hE0 : cxE = cyE := sub_eq_zero.mp (abs_eq_zero.mp (hmin.symm.trans hmin_zero))
      refine ⟨by rw [hE0, sub_self, abs_zero], ?_⟩
      rcases hpx with ⟨hx_Ioo, hx_odd⟩ | ⟨hx0E, hx0O⟩ | ⟨hx1E, hx1O⟩ <;>
        rcases hpy with ⟨hy_Ioo, hy_odd⟩ | ⟨hy0E, hy0O⟩ | ⟨hy1E, hy1O⟩
      · rw [hx_odd, hy_odd, hE0, sub_self, abs_zero]
      · linarith [hx_Ioo.1]
      · linarith [hx_Ioo.2]
      · linarith [hy_Ioo.1]
      · rw [hx0O, hy0O, sub_self, abs_zero]
      · linarith
      · linarith [hy_Ioo.2]
      · linarith
      · rw [hx1O, hy1O, sub_self, abs_zero]
    · have hO0 : cxO = cyO := sub_eq_zero.mp (abs_eq_zero.mp (hmin.symm.trans hmin_zero))
      refine ⟨?_, by rw [hO0, sub_self, abs_zero]⟩
      rcases hpx with ⟨hx_Ioo, hx_odd⟩ | ⟨hx0E, hx0O⟩ | ⟨hx1E, hx1O⟩ <;>
        rcases hpy with ⟨hy_Ioo, hy_odd⟩ | ⟨hy0E, hy0O⟩ | ⟨hy1E, hy1O⟩
      · have hE0 : cxE = cyE := by linarith
        rw [hE0, sub_self, abs_zero]
      · linarith [hx_Ioo.2]
      · linarith [hx_Ioo.1]
      · linarith [hy_Ioo.2]
      · rw [hx0E, hy0E, sub_self, abs_zero]
      · linarith
      · linarith [hy_Ioo.1]
      · linarith
      · rw [hx1E, hy1E, sub_self, abs_zero]
  rw [h_both_zero.1] at hdE; rw [h_both_zero.2] at hdO
  have hE_lt := hdE.eventually (Iio_mem_nhds hε₀_pos)
  have hO_lt := hdO.eventually (Iio_mem_nhds hε₀_pos)
  rw [Filter.eventually_atTop] at hE_lt hO_lt
  obtain ⟨NE, hNE⟩ := hE_lt; obtain ⟨NO, hNO⟩ := hO_lt
  obtain ⟨k, hk_ge, hk_ge_ε⟩ := hfar (2 * max NE NO + 2)
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · exact (hNE m (by omega)).not_ge hk_ge_ε
  · exact (hNO m (by omega)).not_ge hk_ge_ε

/-- Symmetric FoReL maps `symmForelMap R a` ($b = 1/2$, $a > 0$) are **never** Li–Yorke chaotic on
any subset $F \subseteq \mathbb{R}$ (in particular on $(0, 1)$ or $[0, 1]$). -/
theorem not_isLiYorkeChaoticOn_symmForelMap (hR : IsSSCRegularizer R) {a : ℝ} (ha : 0 < a)
    (F : Set ℝ) :
    ¬ Dynamics.IsLiYorkeChaoticOn (symmForelMap R a) F := by
  rintro ⟨S, _, hunc, hscr⟩
  have hsub : S.Subsingleton := fun x hx y hy ↦ by
    by_contra hne
    exact hR.not_isLiYorkePair_symmForelMap ha x y (hscr hx hy hne)
  exact hunc hsub.countable

/-- Whenever $\Psi'''(z) < 0$ for all $z \in (0, 1)$ (which holds for Shannon, log-barrier, and
Havrda–Charvát–Tsallis $q \in (0, 1)$ regularizers), every interior point fiber
$f_a^{-1}(\{y\}) \cap (0, 1)$ contains at most $3$ points, so the set of initial points in $(0, 1)$
whose trajectories eventually hit $1/2$ is countable without any auxiliary fiber hypothesis. -/
theorem countable_eventually_half_of_iteratedDeriv_three_psiOf_neg (hR : IsSSCRegularizer R)
    (hneg3 : ∀ z ∈ Set.Ioo (0 : ℝ) 1, iteratedDeriv 3 (psiOf R) z < 0) (a : ℝ) :
    {x ∈ Set.Ioo (0 : ℝ) 1 | ∃ N : ℕ, (symmForelMap R a)^[N] x = 1 / 2}.Countable := by
  refine hR.countable_eventually_half_of_countable_fibers fun y ↦ ?_
  by_cases hy : y ∈ Set.Ioo (0 : ℝ) 1
  · let h : ℝ → ℝ := fun z ↦ psiOf R z + a * (z - 1 / 2)
    let g₁ := deriv (psiOf R)
    let g₂ := deriv g₁
    have hdiff2 := hR.differentiableAt_psiOf_and_deriv_of_iteratedDeriv_three_neg hneg3
    have hg₁_cont : ContinuousOn g₁ (Set.Ioo 0 1) := fun z hz ↦
      (hdiff2 z hz).2.continuousAt.continuousWithinAt
    have hg₂_deriv_neg : ∀ z ∈ Set.Ioo (0 : ℝ) 1, deriv g₂ z < 0 := fun z hz ↦ by
      simpa only [g₂, g₁, iteratedDeriv_succ, iteratedDeriv_zero] using hneg3 z hz
    have hg₂_anti : StrictAntiOn g₂ (Set.Ioo 0 1) :=
      strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
        (fun z hz ↦ (differentiableAt_of_deriv_ne_zero
          (hg₂_deriv_neg z hz).ne).continuousAt.continuousWithinAt)
        (fun z hz ↦ hg₂_deriv_neg z (interior_subset hz))
    have hh_deriv : ∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt h (g₁ z + a) z := fun z hz ↦ by
      have h1 : HasDerivAt (psiOf R) (g₁ z) z := (hdiff2 z hz).1.hasDerivAt
      have h2 : HasDerivAt (fun w : ℝ ↦ a * (w - 1 / 2)) (a * 1) z :=
        ((hasDerivAt_id z).sub_const (1 / 2)).const_mul a
      rw [mul_one] at h2
      exact h1.add h2
    have h_no_four : ∀ {x₁ x₂ x₃ x₄ : ℝ},
        x₁ ∈ (symmForelMap R a) ⁻¹' {y} ∩ Set.Ioo (0 : ℝ) 1 →
        x₂ ∈ (symmForelMap R a) ⁻¹' {y} ∩ Set.Ioo (0 : ℝ) 1 →
        x₃ ∈ (symmForelMap R a) ⁻¹' {y} ∩ Set.Ioo (0 : ℝ) 1 →
        x₄ ∈ (symmForelMap R a) ⁻¹' {y} ∩ Set.Ioo (0 : ℝ) 1 →
        x₁ < x₂ → x₂ < x₃ → x₃ < x₄ → False := by
      intro x₁ x₂ x₃ x₄ hx₁ hx₂ hx₃ hx₄ h12 h23 h34
      have hval : ∀ {z : ℝ}, z ∈ (symmForelMap R a) ⁻¹' {y} ∩ Set.Ioo (0 : ℝ) 1 →
          h z = psiOf R y := by
        rintro z ⟨hz_pre, hz_Ioo⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff, symmForelMap_apply] at hz_pre
        have hpsi := hR.psiOf_forelMap a (1 / 2) hz_Ioo
        rw [hz_pre] at hpsi; exact hpsi.symm
      have hh_cont : ContinuousOn h (Set.Ioo 0 1) :=
        hR.continuousOn_psiOf.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
      have hrolle_h : ∀ {u v : ℝ}, 0 < u → u < v → v < 1 → h u = h v →
          ∃ c ∈ Set.Ioo u v, g₁ c + a = 0 := by
        intro u v hu huv hv huv_eq
        obtain ⟨c, hc, hc_deriv⟩ := exists_deriv_eq_zero huv
          (hh_cont.mono fun w hw ↦ ⟨lt_of_lt_of_le hu hw.1, lt_of_le_of_lt hw.2 hv⟩) huv_eq
        rw [(hh_deriv c ⟨hu.trans hc.1, hc.2.trans hv⟩).deriv] at hc_deriv
        exact ⟨c, hc, hc_deriv⟩
      obtain ⟨c₁, hc₁, hc₁0⟩ := hrolle_h hx₁.2.1 h12 hx₂.2.2 ((hval hx₁).trans (hval hx₂).symm)
      obtain ⟨c₂, hc₂, hc₂0⟩ := hrolle_h hx₂.2.1 h23 hx₃.2.2 ((hval hx₂).trans (hval hx₃).symm)
      obtain ⟨c₃, hc₃, hc₃0⟩ := hrolle_h hx₃.2.1 h34 hx₄.2.2 ((hval hx₃).trans (hval hx₄).symm)
      have hc12 : c₁ < c₂ := hc₁.2.trans hc₂.1
      have hc23 : c₂ < c₃ := hc₂.2.trans hc₃.1
      have hrolle_g₁ : ∀ {u v : ℝ}, 0 < u → u < v → v < 1 → g₁ u = g₁ v →
          ∃ d ∈ Set.Ioo u v, g₂ d = 0 := by
        intro u v hu huv hv huv_eq
        exact exists_deriv_eq_zero huv
          (hg₁_cont.mono fun w hw ↦ ⟨lt_of_lt_of_le hu hw.1, lt_of_le_of_lt hw.2 hv⟩) huv_eq
      obtain ⟨d₁, hd₁, hd₁0⟩ := hrolle_g₁ (hx₁.2.1.trans hc₁.1) hc12 (hc₂.2.trans hx₃.2.2)
        (by linarith)
      obtain ⟨d₂, hd₂, hd₂0⟩ := hrolle_g₁ (hx₂.2.1.trans hc₂.1) hc23 (hc₃.2.trans hx₄.2.2)
        (by linarith)
      have hd12 : d₁ < d₂ := hd₁.2.trans hd₂.1
      exact hd12.ne (hg₂_anti.injOn
        ⟨(hx₁.2.1.trans hc₁.1).trans hd₁.1, hd₁.2.trans (hc₂.2.trans hx₃.2.2)⟩
        ⟨(hx₂.2.1.trans hc₂.1).trans hd₂.1, hd₂.2.trans (hc₃.2.trans hx₄.2.2)⟩
        (hd₁0.trans hd₂0.symm))
    by_contra h_uncount
    have h_inf : ((symmForelMap R a) ⁻¹' {y} ∩ Set.Ioo (0 : ℝ) 1).Infinite :=
      fun hfin ↦ h_uncount hfin.countable
    obtain ⟨s, hs_sub, hs_card⟩ := h_inf.exists_subset_card_eq 4
    let l := s.sort (· ≤ ·)
    have hl_len : l.length = 4 := (Finset.length_sort (· ≤ ·)).trans hs_card
    have hl_le : l.Pairwise (· ≤ ·) := s.pairwise_sort (· ≤ ·)
    have hl_nodup : l.Nodup := s.sort_nodup (· ≤ ·)
    have hl_mem : ∀ z ∈ l, z ∈ (symmForelMap R a) ⁻¹' {y} ∩ Set.Ioo (0 : ℝ) 1 :=
      fun z hz ↦ hs_sub ((s.mem_sort (· ≤ ·)).mp hz)
    rcases l with _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | ⟨x₄, _ | _⟩⟩⟩⟩ <;>
      try (simp at hl_len; done)
    simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp, IsEmpty.forall_iff,
      List.not_mem_nil, and_true, List.Pairwise.nil] at hl_le
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
      and_true, List.nodup_nil] at hl_nodup
    exact h_no_four (hl_mem x₁ (by simp)) (hl_mem x₂ (by simp))
      (hl_mem x₃ (by simp)) (hl_mem x₄ (by simp))
      (lt_of_le_of_ne hl_le.1.1 hl_nodup.1.1)
      (lt_of_le_of_ne hl_le.2.1.1 hl_nodup.2.1.1)
      (lt_of_le_of_ne hl_le.2.2.1.1 hl_nodup.2.2)
  · have hemp : (symmForelMap R a) ⁻¹' {y} ∩ Set.Ioo (0 : ℝ) 1 = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨rfl, hx_Ioo⟩
      exact hy (hR.forelMap_mem_Ioo a (1 / 2) hx_Ioo)
    rw [hemp]; exact Set.countable_empty

/-- **Theorem 7.3(3)**: if $\Psi$ is convex on $(0, \delta)$ for some $\delta > 0$, then there
exists a threshold $a_b \ge -2\Psi'(1/2)$ such that for all $a > a_b$, there is a unique
$\sigma_a \in (0, 1/2)$ satisfying $f_a(\sigma_a) = 1 - \sigma_a$ (equivalently
$2\Psi(\sigma_a) = -a(\sigma_a - 1/2)$), the period-$2$ orbit $\{\sigma_a, 1 - \sigma_a\}$ is
unconditionally locally attracting on open neighborhoods $U \ni \sigma_a$ and
$(1 - U) \ni 1 - \sigma_a$ inside $(0, 1)$, and every trajectory starting in $(0, 1)$ that does not
hit $1/2$ in finitely many steps converges to $\{\sigma_a, 1 - \sigma_a\}$. -/
theorem exists_threshold_unique_symm_period_two_of_convexOn (hR : IsSSCRegularizer R) {δ : ℝ}
    (hδ : 0 < δ) (hconv : ConvexOn ℝ (Set.Ioo 0 δ) (psiOf R)) :
    ∃ a_b ≥ -2 * deriv (psiOf R) (1 / 2), ∀ a > a_b,
      ∃ σ_a ∈ Set.Ioo (0 : ℝ) (1 / 2),
        2 * psiOf R σ_a = -a * (σ_a - 1 / 2) ∧
        symmForelMap R a σ_a = 1 - σ_a ∧
        symmForelMap R a (1 - σ_a) = σ_a ∧
        Function.minimalPeriod (symmForelMap R a) σ_a = 2 ∧
        (∀ τ ∈ Set.Ioo (0 : ℝ) (1 / 2), symmForelMap R a τ = 1 - τ → τ = σ_a) ∧
        (∃ U : Set ℝ, IsOpen U ∧ σ_a ∈ U ∧ U ⊆ Set.Ioo (0 : ℝ) (1 / 2) ∧
          (∀ x ∈ U,
            Filter.Tendsto (fun n : ℕ ↦ (symmForelMap R a)^[2 * n] x) Filter.atTop (nhds σ_a) ∧
            Filter.Tendsto (fun n : ℕ ↦ (symmForelMap R a)^[2 * n + 1] x)
              Filter.atTop (nhds (1 - σ_a))) ∧
          (∀ x, 1 - x ∈ U →
            Filter.Tendsto (fun n : ℕ ↦ (symmForelMap R a)^[2 * n] x)
              Filter.atTop (nhds (1 - σ_a)) ∧
            Filter.Tendsto (fun n : ℕ ↦ (symmForelMap R a)^[2 * n + 1] x)
              Filter.atTop (nhds σ_a))) ∧
        ∀ x ∈ Set.Ioo (0 : ℝ) 1, (∀ N : ℕ, (symmForelMap R a)^[N] x ≠ 1 / 2) →
          (Filter.Tendsto (fun n : ℕ ↦ (symmForelMap R a)^[2 * n] x)
             Filter.atTop (nhds σ_a) ∧
           Filter.Tendsto (fun n : ℕ ↦ (symmForelMap R a)^[2 * n + 1] x)
             Filter.atTop (nhds (1 - σ_a))) ∨
          (Filter.Tendsto (fun n : ℕ ↦ (symmForelMap R a)^[2 * n] x)
             Filter.atTop (nhds (1 - σ_a)) ∧
           Filter.Tendsto (fun n : ℕ ↦ (symmForelMap R a)^[2 * n + 1] x)
             Filter.atTop (nhds σ_a)) := by
  let δ' : ℝ := min δ (1 / 4)
  have hδ'_mem : δ' ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    ⟨lt_min hδ (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
  have hconv' : ConvexOn ℝ (Set.Ioo 0 δ') (psiOf R) :=
    hconv.subset (Set.Ioo_subset_Ioo le_rfl (min_le_left _ _)) (convex_Ioo 0 δ')
  let d : ℝ := deriv (psiOf R) (1 / 2)
  have hd_neg : d < 0 := hR.deriv_psiOf_neg half_mem_Ioo
  have hderiv : HasDerivAt (psiOf R) d (1 / 2) :=
    (hR.differentiableAt_psiOf half_mem_Ioo).hasDerivAt
  have hev : ∀ᶠ z : ℝ in nhdsWithin (1 / 2) {1 / 2}ᶜ,
      2 * d < (psiOf R z - psiOf R (1 / 2)) / (z - 1 / 2) := by
    filter_upwards [(hasDerivAt_iff_tendsto_slope.mp hderiv).eventually
      (Ioi_mem_nhds (show 2 * d < d by linarith))] with z hz
    rwa [slope_def_field] at hz
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨η₁, hη₁, hball⟩ := hev
  let η : ℝ := min η₁ (1 / 4)
  have hη_pos : 0 < η := lt_min hη₁ (by norm_num)
  let w : ℝ := δ' / 2
  have hw_Ioo_δ : w ∈ Set.Ioo (0 : ℝ) δ' := ⟨half_pos hδ'_mem.1, half_lt_self hδ'_mem.1⟩
  have hw_Ioo : w ∈ Set.Ioo (0 : ℝ) 1 := ⟨hw_Ioo_δ.1, by linarith [hw_Ioo_δ.2, hδ'_mem.2]⟩
  let a_b : ℝ := max (-4 * d) (2 * psiOf R w / η)
  have ha_b_ge : -2 * deriv (psiOf R) (1 / 2) ≤ a_b :=
    (show -2 * d ≤ -4 * d by linarith).trans (le_max_left _ _)
  refine ⟨a_b, ha_b_ge, fun a ha ↦ ?_⟩
  have ha_gt_2d : -2 * deriv (psiOf R) (1 / 2) < a := lt_of_le_of_lt ha_b_ge ha
  have ha_pos : 0 < a := by linarith
  have h_gt_on_w : ∀ z ∈ Set.Ioo (0 : ℝ) (1 / 2), w ≤ z →
      2 * psiOf R z < a * (1 / 2 - z) := by
    intro z hz hwz
    have hpos_sub : 0 < 1 / 2 - z := sub_pos.mpr hz.2
    rcases lt_or_ge (1 / 2 - η) z with hnear | hfar
    · have hdist : dist z (1 / 2) < η₁ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [min_le_left η₁ (1 / 4)],
          by linarith [hz.2, min_le_left η₁ (1 / 4)]⟩
      have hslope := hball hdist hz.2.ne
      rw [hR.psiOf_half, sub_zero] at hslope
      have hmul := mul_lt_mul_of_pos_right hslope hpos_sub
      have hcancel : psiOf R z / (z - 1 / 2) * (1 / 2 - z) = -psiOf R z := by
        rw [← neg_sub (1 / 2) z, div_neg, neg_mul, div_mul_cancel₀ _ hpos_sub.ne']
      rw [hcancel] at hmul
      have ha_gt_4d : -4 * d < a := lt_of_le_of_lt (le_max_left _ _) ha
      nlinarith
    · have hpsi_le : psiOf R z ≤ psiOf R w :=
        hR.strictAntiOn_psiOf.antitoneOn hw_Ioo ⟨hz.1, by linarith [hz.2]⟩ hwz
      have hη_le : η ≤ 1 / 2 - z := by linarith
      have h1 : 2 * psiOf R w < a * η :=
        (div_lt_iff₀ hη_pos).mp (lt_of_le_of_lt (le_max_right _ _) ha)
      nlinarith
  obtain ⟨σ_a, hσ_mem, hσ_psi, hσ_forel, h1σ_forel, hσ_mp⟩ :=
    hR.exists_symm_period_two_of_neg_two_mul_deriv_lt ha_gt_2d
  have h_root_lt_w : ∀ τ ∈ Set.Ioo (0 : ℝ) (1 / 2),
      2 * psiOf R τ = -a * (τ - 1 / 2) → τ < w := by
    intro τ hτ hτ_psi; by_contra! hge; linarith [h_gt_on_w τ hτ hge]
  have h_unique_psi : ∀ u ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ v ∈ Set.Ioo (0 : ℝ) (1 / 2),
      2 * psiOf R u = -a * (u - 1 / 2) → 2 * psiOf R v = -a * (v - 1 / 2) → u = v := by
    have h_lt_false : ∀ {u v : ℝ}, u ∈ Set.Ioo (0 : ℝ) (1 / 2) →
        v ∈ Set.Ioo (0 : ℝ) (1 / 2) →
        2 * psiOf R u = -a * (u - 1 / 2) → 2 * psiOf R v = -a * (v - 1 / 2) →
        u < v → False := by
      intro u v hu hv hu_psi hv_psi huv
      have hv_lt_w : v < w := h_root_lt_w v hv hv_psi
      have hu_lt_w : u < w := huv.trans hv_lt_w
      have hu_δ : u ∈ Set.Ioo (0 : ℝ) δ' := ⟨hu.1, hu_lt_w.trans hw_Ioo_δ.2⟩
      have hw_lt : 2 * psiOf R w < a * (1 / 2 - w) :=
        h_gt_on_w w ⟨hw_Ioo_δ.1, hw_Ioo_δ.2.trans hδ'_mem.2⟩ le_rfl
      let s : ℝ := (w - v) / (w - u)
      let t : ℝ := (v - u) / (w - u)
      have hwu_pos : 0 < w - u := sub_pos.mpr hu_lt_w
      have hs_pos : 0 < s := div_pos (sub_pos.mpr hv_lt_w) hwu_pos
      have ht_pos : 0 < t := div_pos (sub_pos.mpr huv) hwu_pos
      have hst : s + t = 1 := by
        dsimp [s, t]; rw [← add_div, sub_add_sub_cancel, div_self hwu_pos.ne']
      have hcomb : s * u + t * w = v := by
        dsimp [s, t]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hwu_pos.ne']; ring
      have hconv_ineq := hconv'.2 hu_δ hw_Ioo_δ hs_pos.le ht_pos.le hst
      simp only [smul_eq_mul] at hconv_ineq
      rw [hcomb] at hconv_ineq
      have h_lin : s * (-a * (u - 1 / 2)) + t * (a * (1 / 2 - w)) = -a * (v - 1 / 2) := by
        calc s * (-a * (u - 1 / 2)) + t * (a * (1 / 2 - w))
            = -a * ((s * u + t * w) - (s + t) * (1 / 2)) := by ring
          _ = -a * (v - 1 / 2) := by rw [hcomb, hst, one_mul]
      nlinarith
    intro u hu v hv hu_psi hv_psi
    rcases lt_trichotomy u v with hlt | rfl | hgt
    · exact (h_lt_false hu hv hu_psi hv_psi hlt).elim
    · rfl
    · exact (h_lt_false hv hu hv_psi hu_psi hgt).elim
  have h_unique : ∀ τ ∈ Set.Ioo (0 : ℝ) (1 / 2), symmForelMap R a τ = 1 - τ → τ = σ_a := by
    intro τ hτ hτ_forel
    have hτ_aux : symmAuxMap R a τ = τ := by
      change 1 - symmForelMap R a τ = τ; linarith
    exact h_unique_psi τ hτ σ_a hσ_mem
      ((hR.symmAuxMap_eq_self_iff ⟨hτ.1, by linarith [hτ.2]⟩).mp hτ_aux) hσ_psi
  have hg_lt_on_right : ∀ z ∈ Set.Ioo σ_a (1 / 2), symmAuxMap R a z < z := by
    intro z hz
    by_contra! hge
    rcases eq_or_lt_of_le hge with heq | hlt
    · have hz_forel : symmForelMap R a z = 1 - z := by
        have : 1 - symmForelMap R a z = z := heq.symm; linarith
      exact hz.1.ne' (h_unique z ⟨hσ_mem.1.trans hz.1, hz.2⟩ hz_forel)
    · have hderiv_g : HasDerivAt (symmAuxMap R a)
          (-((deriv (psiOf R) (1 / 2) + a) / deriv (psiOf R) (1 / 2))) (1 / 2) := by
        have hf := hR.hasDerivAt_forelMap a (1 / 2) half_mem_Ioo
        rw [hR.forelMap_self a half_mem_Ioo] at hf; exact hf.const_sub 1
      have hd_gt_one : 1 < -((deriv (psiOf R) (1 / 2) + a) / deriv (psiOf R) (1 / 2)) := by
        rw [show -((deriv (psiOf R) (1 / 2) + a) / deriv (psiOf R) (1 / 2)) =
          (deriv (psiOf R) (1 / 2) + a) / (-deriv (psiOf R) (1 / 2)) by rw [div_neg],
          one_lt_div (neg_pos.mpr hd_neg)]; linarith
      obtain ⟨ηg, hηg, hleft_g, _⟩ :=
        exists_repelling_nhds_of_one_lt_deriv (hR.symmAuxMap_half a) hderiv_g hd_gt_one
      let u := max ((z + 1 / 2) / 2) (1 / 2 - ηg / 2)
      have hu_gt_z : z < u := lt_of_lt_of_le (by linarith [hz.2]) (le_max_left _ _)
      have hu_lt_half : u < 1 / 2 := max_lt (by linarith [hz.2]) (by linarith)
      have hgu_lt_u : symmAuxMap R a u < u := hleft_g u
        ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _), hu_lt_half⟩
      have hcont_diff : ContinuousOn (fun t : ℝ ↦ symmAuxMap R a t - t) (Set.Icc z u) :=
        ((hR.continuous_symmAuxMap a).sub continuous_id).continuousOn
      obtain ⟨τ, hτ_Icc, hτ0⟩ := intermediate_value_Icc' hu_gt_z.le hcont_diff
        (show (0 : ℝ) ∈ Set.Icc (symmAuxMap R a u - u) (symmAuxMap R a z - z) from
          ⟨by linarith, by linarith⟩)
      dsimp only at hτ0
      have hτ_forel : symmForelMap R a τ = 1 - τ := by
        have h1 : symmAuxMap R a τ = τ := by linarith
        change 1 - symmForelMap R a τ = τ at h1; linarith
      have hτ_eq := h_unique τ ⟨hσ_mem.1.trans (lt_of_lt_of_le hz.1 hτ_Icc.1),
        lt_of_le_of_lt hτ_Icc.2 hu_lt_half⟩ hτ_forel
      linarith [hz.1, hτ_Icc.1]
  have hσ_aux : symmAuxMap R a σ_a = σ_a := by
    change 1 - symmForelMap R a σ_a = σ_a; linarith
  obtain ⟨δ₀, hδ₀, hmaps_f0, habs0⟩ := hR.exists_absorbing_invariant_Icc ha_pos half_mem_Ioo
  have hδ₀_le : δ₀ ≤ 1 - δ₀ := by linarith [hδ₀.2]
  have hIcc0_sub : Set.Icc δ₀ (1 - δ₀) ⊆ Set.Ioo (0 : ℝ) 1 := fun z hz ↦
    ⟨lt_of_lt_of_le hδ₀.1 hz.1, lt_of_le_of_lt hz.2 (by linarith [hδ₀.1])⟩
  have hflip_Icc0 : ∀ {z : ℝ}, z ∈ Set.Icc δ₀ (1 - δ₀) → 1 - z ∈ Set.Icc δ₀ (1 - δ₀) :=
    fun hz ↦ ⟨by linarith [hz.2], by linarith [hz.1]⟩
  have hmaps_g0 : Set.MapsTo (symmAuxMap R a) (Set.Icc δ₀ (1 - δ₀)) (Set.Icc δ₀ (1 - δ₀)) :=
    fun z hz ↦ hflip_Icc0 (hmaps_f0 hz)
  have hfix2_g0 : Function.fixedPoints ((symmAuxMap R a)^[2]) ∩ Set.Icc δ₀ (1 - δ₀) =
      Function.fixedPoints (symmAuxMap R a) ∩ Set.Icc δ₀ (1 - δ₀) := by
    ext z
    simp only [Set.mem_inter_iff, Function.mem_fixedPoints, Function.IsFixedPt]
    refine ⟨fun ⟨hz2, hz_mem⟩ ↦ ⟨?_, hz_mem⟩, fun ⟨hz1, hz_mem⟩ ↦ ⟨?_, hz_mem⟩⟩
    · rw [hR.symmAuxMap_iterate_two] at hz2
      exact (hR.symmForelMap_sq_eq_self_iff ha_pos (hIcc0_sub hz_mem)).mp hz2
    · exact (Function.IsFixedPt.iterate hz1 2).eq
  have h_right_lim : ∀ y ∈ Set.Ioo σ_a (1 / 2),
      Filter.Tendsto (fun n : ℕ ↦ (symmAuxMap R a)^[n] y) Filter.atTop (nhds σ_a) := by
    intro y hy
    have hσ_in_Icc0 : σ_a ∈ Set.Icc δ₀ (1 - δ₀) := by
      obtain ⟨N, hN⟩ := habs0 σ_a ⟨hσ_mem.1, by linarith [hσ_mem.2]⟩
      have hper2 : Function.IsPeriodicPt (forelMap R a (1 / 2)) 2 σ_a := by
        change symmForelMap R a (symmForelMap R a σ_a) = σ_a; rw [hσ_forel, h1σ_forel]
      have h2N := hN (N * 2) (by omega)
      rwa [(hper2.const_mul N).eq] at h2N
    have hy_in_Icc0 : y ∈ Set.Icc δ₀ (1 - δ₀) :=
      ⟨hσ_in_Icc0.1.trans hy.1.le, by linarith [hy.2, hδ₀.2]⟩
    have h_iter_lt : ∀ d : ℕ, 1 ≤ d → (symmAuxMap R a)^[d] y < y := fun d hd ↦
      coppel_iterate_lt_of_apply_lt hδ₀_le (hR.continuous_symmAuxMap a).continuousOn
        hmaps_g0 hfix2_g0 hd hy_in_Icc0 (hg_lt_on_right y hy)
    obtain ⟨c, hc_Ioo, _, hc_forel, _, hc_tend, _, _⟩ :=
      hR.exists_tendsto_symmAuxMap ha_pos ⟨hσ_mem.1.trans hy.1, by linarith [hy.2]⟩
    have hc_le_y : c ≤ y := le_of_tendsto hc_tend
      (Filter.eventually_atTop.mpr ⟨1, fun d hd ↦ (h_iter_lt d hd).le⟩)
    rwa [h_unique c ⟨hc_Ioo.1, lt_of_le_of_lt hc_le_y hy.2⟩ hc_forel] at hc_tend
  have hg_gt_on_left : ∀ z ∈ Set.Ioo (0 : ℝ) σ_a, z < symmAuxMap R a z := by
    intro z hz
    by_contra! hle
    rcases eq_or_lt_of_le hle with heq | hgt
    · have hz_forel : symmForelMap R a z = 1 - z := by
        have : 1 - symmForelMap R a z = z := heq; linarith
      exact hz.2.ne (h_unique z ⟨hz.1, hz.2.trans hσ_mem.2⟩ hz_forel)
    · obtain ⟨z₁, hz₁_mem, hz₁_psi⟩ :=
        (Filter.Eventually.and (show Set.Ioo (0 : ℝ) z ∈ nhdsWithin 0 (Set.Ioi 0) from
          Filter.inter_mem self_mem_nhdsWithin
            (mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds hz.1)))
          (hR.tendsto_psiOf_zero.eventually_gt_atTop a)).exists
      have hz₁_Ioo : z₁ ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨hz₁_mem.1, (hz₁_mem.2.trans hz.2).trans (by linarith [hσ_mem.2])⟩
      have hgz₁_gt : z₁ < symmAuxMap R a z₁ := by
        by_contra! hle₁
        have hforel_ge : 1 - z₁ ≤ symmForelMap R a z₁ := by
          change 1 - symmForelMap R a z₁ ≤ z₁ at hle₁; linarith
        have hpsi_le := hR.strictAntiOn_psiOf.antitoneOn
          (one_sub_mem_Ioo hz₁_Ioo) (hR.forelMap_mem_Ioo a (1 / 2) hz₁_Ioo) hforel_ge
        rw [hR.psiOf_forelMap a (1 / 2) hz₁_Ioo, hR.psiOf_one_sub hz₁_Ioo] at hpsi_le
        have : -a < a * (z₁ - 1 / 2) := by nlinarith [hz₁_mem.1]
        linarith
      have hcont_diff : ContinuousOn (fun t : ℝ ↦ symmAuxMap R a t - t) (Set.Icc z₁ z) :=
        ((hR.continuous_symmAuxMap a).sub continuous_id).continuousOn
      obtain ⟨τ, hτ_Icc, hτ0⟩ := intermediate_value_Icc' hz₁_mem.2.le hcont_diff
        (show (0 : ℝ) ∈ Set.Icc (symmAuxMap R a z - z) (symmAuxMap R a z₁ - z₁) from
          ⟨by linarith, by linarith⟩)
      dsimp only at hτ0
      have hτ_forel : symmForelMap R a τ = 1 - τ := by
        have h1 : symmAuxMap R a τ = τ := by linarith
        change 1 - symmForelMap R a τ = τ at h1; linarith
      have hτ_eq := h_unique τ ⟨lt_of_lt_of_le hz₁_mem.1 hτ_Icc.1,
        lt_of_le_of_lt hτ_Icc.2 (hz.2.trans hσ_mem.2)⟩ hτ_forel
      linarith [hz.2, hτ_Icc.2]
  obtain ⟨ηU₀, hηU₀_pos, hηU₀_ball⟩ := Metric.eventually_nhds_iff.mp
    ((hR.continuous_symmAuxMap a).continuousAt.eventually
      (Iio_mem_nhds (by rw [hσ_aux]; exact hσ_mem.2)))
  let ηU : ℝ := min ηU₀ (min (σ_a / 2) ((1 / 2 - σ_a) / 2))
  have hηU_pos : 0 < ηU := lt_min hηU₀_pos
    (lt_min (half_pos hσ_mem.1) (half_pos (sub_pos.mpr hσ_mem.2)))
  have hU_g_lt : ∀ z ∈ Set.Icc (σ_a - ηU / 2) (σ_a + ηU / 2), symmAuxMap R a z < 1 / 2 := by
    intro z hz; refine hηU₀_ball ?_; rw [Real.dist_eq, abs_lt]
    have h0 : ηU ≤ ηU₀ := min_le_left _ _
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  let U' : Set ℝ := Set.Ioo (σ_a - ηU / 2) (σ_a + ηU / 2)
  have hU'_sub : U' ⊆ Set.Ioo (0 : ℝ) (1 / 2) := fun z hz ↦ by
    have h1 : ηU ≤ σ_a / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : ηU ≤ (1 / 2 - σ_a) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hU'_tend_aux : ∀ x ∈ U',
      Filter.Tendsto (fun n : ℕ ↦ (symmAuxMap R a)^[n] x) Filter.atTop (nhds σ_a) := by
    intro x hx
    rcases lt_trichotomy x σ_a with hlt | rfl | hgt
    · by_cases hex : ∃ k : ℕ, σ_a < (symmAuxMap R a)^[k] x
      · classical
        let k₀ := Nat.find hex
        have hk₀_gt : σ_a < (symmAuxMap R a)^[k₀] x := Nat.find_spec hex
        have hk₀_pos : 1 ≤ k₀ := by
          by_contra h0
          rw [show k₀ = 0 by omega, Function.iterate_zero_apply] at hk₀_gt; linarith
        have hprev_le : (symmAuxMap R a)^[k₀ - 1] x ≤ σ_a :=
          not_lt.mp (Nat.find_min hex (show k₀ - 1 < k₀ by omega))
        have hprev_ge : x ≤ (symmAuxMap R a)^[k₀ - 1] x := by
          suffices ∀ j ≤ k₀ - 1, x ≤ (symmAuxMap R a)^[j] x from this (k₀ - 1) le_rfl
          intro j; induction j with
          | zero => intro _; simp
          | succ j ih =>
            intro hj
            have hj_le_σ : (symmAuxMap R a)^[j] x ≤ σ_a :=
              not_lt.mp (Nat.find_min hex (by omega))
            have hj_ge_x : x ≤ (symmAuxMap R a)^[j] x := ih (by omega)
            rcases eq_or_lt_of_le hj_le_σ with heq | hlt_j
            · rw [Function.iterate_succ_apply', heq, hσ_aux]; exact hlt.le
            · rw [Function.iterate_succ_apply']
              exact hj_ge_x.trans
                (hg_gt_on_left _ ⟨lt_of_lt_of_le (hU'_sub hx).1 hj_ge_x, hlt_j⟩).le
        have hk₀_lt_half : (symmAuxMap R a)^[k₀] x < 1 / 2 := by
          rw [← Nat.sub_add_cancel hk₀_pos, Function.iterate_succ_apply']
          exact hU_g_lt _ ⟨by linarith [hx.1], by linarith⟩
        have hlim_shift := h_right_lim ((symmAuxMap R a)^[k₀] x) ⟨hk₀_gt, hk₀_lt_half⟩
        have heq_shift : (fun n : ℕ ↦ (symmAuxMap R a)^[n] ((symmAuxMap R a)^[k₀] x)) =
            fun n : ℕ ↦ (symmAuxMap R a)^[n + k₀] x :=
          funext fun n ↦ (Function.iterate_add_apply (symmAuxMap R a) n k₀ x).symm
        rw [heq_shift] at hlim_shift
        exact (tendsto_add_atTop_iff_nat k₀).mp hlim_shift
      · push Not at hex
        obtain ⟨c, hc_Ioo, _, hc_forel, _, hc_tend, _, _⟩ :=
          hR.exists_tendsto_symmAuxMap ha_pos ⟨(hU'_sub hx).1, by linarith [(hU'_sub hx).2]⟩
        have hc_le_σ : c ≤ σ_a := le_of_tendsto hc_tend (Filter.Eventually.of_forall hex)
        rwa [h_unique c ⟨hc_Ioo.1, lt_of_le_of_lt hc_le_σ hσ_mem.2⟩ hc_forel] at hc_tend
    · exact tendsto_const_nhds.congr' (by
        filter_upwards with n; exact (Function.IsFixedPt.iterate hσ_aux n).symm)
    · exact h_right_lim x ⟨hgt, (hU'_sub hx).2⟩
  have h2n_atTop : Filter.Tendsto (fun n : ℕ ↦ 2 * n) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.mul_le_mul_left 2 h)
      fun m ↦ ⟨m, by omega⟩
  have h2n1_atTop : Filter.Tendsto (fun n : ℕ ↦ 2 * n + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega) fun m ↦ ⟨m, by omega⟩
  have hU'_even_odd : ∀ x ∈ U',
      Filter.Tendsto (fun n : ℕ ↦ (symmForelMap R a)^[2 * n] x) Filter.atTop (nhds σ_a) ∧
      Filter.Tendsto (fun n : ℕ ↦ (symmForelMap R a)^[2 * n + 1] x)
        Filter.atTop (nhds (1 - σ_a)) := by
    intro x hx; have ht := hU'_tend_aux x hx
    refine ⟨(ht.comp h2n_atTop).congr fun n ↦ hR.symmAuxMap_iterate_two_mul a n x,
      (tendsto_const_nhds.sub (ht.comp h2n1_atTop)).congr fun n ↦ ?_⟩
    dsimp only [Function.comp_apply]
    rw [hR.symmAuxMap_iterate_two_mul_add_one, sub_sub_cancel]
  have h1U'_even_odd : ∀ x, 1 - x ∈ U' →
      Filter.Tendsto (fun n : ℕ ↦ (symmForelMap R a)^[2 * n] x) Filter.atTop (nhds (1 - σ_a)) ∧
      Filter.Tendsto (fun n : ℕ ↦ (symmForelMap R a)^[2 * n + 1] x)
        Filter.atTop (nhds σ_a) := by
    intro x hx1; obtain ⟨hE1, hO1⟩ := hU'_even_odd (1 - x) hx1
    have hconj : ∀ m : ℕ, (symmForelMap R a)^[m] x = 1 - (symmForelMap R a)^[m] (1 - x) := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
          hR.symmForelMap_one_sub]
    refine ⟨(tendsto_const_nhds.sub hE1).congr fun n ↦ (hconj (2 * n)).symm, ?_⟩
    have hsub : (1 : ℝ) - (1 - σ_a) = σ_a := by ring
    rw [← hsub]
    exact (tendsto_const_nhds.sub hO1).congr fun n ↦ (hconj (2 * n + 1)).symm
  refine ⟨σ_a, hσ_mem, hσ_psi, hσ_forel, h1σ_forel, hσ_mp, h_unique,
    ⟨U', isOpen_Ioo, ⟨by linarith, by linarith⟩, hU'_sub, hU'_even_odd, h1U'_even_odd⟩,
    fun x hx hne ↦ ?_⟩
  obtain ⟨σ, hσ, _, hσ_f, _, _, hlim_x⟩ :=
    hR.exists_symm_period_two_limit_of_forall_iterate_ne_half ha_gt_2d hx hne
  obtain rfl : σ = σ_a := h_unique σ hσ hσ_f
  exact hlim_x

end IsSSCRegularizer

end Papers.arxiv_2102_07974
