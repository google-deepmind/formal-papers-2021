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

public import PaperLib.Dynamics.Interval.Horseshoe.Basic
public import PaperLib.Dynamics.Interval.Horseshoe.LiYorke
public import PaperLib.Dynamics.Interval.Horseshoe.SymbolicEntropy
public import PaperLib.Dynamics.Interval.Sharkovskii.Coppel
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv

/-!
# Interval Dynamics Infrastructure for FoReL Routing Games

Interval dynamics definitions and theorems underlying the analysis of Follow-the-Regularized-Leader
(FoReL) discrete-time dynamics in two-strategy linear congestion games (`arXiv:2102.07974v2`):

1. **Cesàro time averages and Cesàro attraction**: `cesaroAverage`, `IsCesaroAttracting`, and
   periodic-orbit center-of-mass identities.
2. **Li–Yorke chaos characterizations on $\mathbb{R}$**: real-interval characterizations of
   `Dynamics.IsMetricLiYorkePair` and `Dynamics.IsLiYorkeChaoticOn`.
3. **Strict midpoint derivative inequality for negative third derivative**: for any twice
   differentiable map $g : \mathbb{R} \to \mathbb{R}$ on a convex set $I$ with $g''' < 0$ on $I$,
   the difference quotient satisfies $(g(x) - g(y)) / (x - y) < g'((x + y) / 2)$ for all distinct
   $x, y \in I$ (`lt_deriv_midpoint_of_iteratedDeriv_three_neg`).
4. **Block–Coppel convergence theorem for interval maps without period-two points**: no-overshoot
   lemmas (`coppel_no_overshoot_up`, `coppel_no_overshoot_down`), iterate direction monotonicity
   (`coppel_lt_iterate_of_lt_apply`, `coppel_iterate_lt_of_apply_lt`), convergence of every
   trajectory to a fixed point (`tendsto_fixedPt_of_fixedPoints_sq_eq`), and eventual stationarity
   of trajectories converging to a repelling fixed point
   (`tendsto_repelling_fixedPt_iff_exists_iterate_eq`,
   `tendsto_repelling_fixedPt_iff_of_one_lt_deriv`).
5. **Li–Misiurewicz–Pianigiani–Yorke period-three forcing and period-six chaos**: turbulent triple
   extraction from $g^{[3]}(x_0) < x_0 < g(x_0)$ (`exists_turbulent_triple_of_iterate_three_lt`),
   realization of all minimal periods $n \ge 1$ (`exists_minimalPeriod_of_iterate_three_lt`),
   positive topological entropy and Li–Yorke chaos (`chaos_of_iterate_three_lt`), and period-$6$
   chaos together with all even minimal periods $2m$ when $g = f^{[2]}$
   (`chaos_and_even_periods_of_sq_iterate_three_lt`).

## Main declarations

- `Papers.arxiv_2102_07974.cesaroAverage`, `Papers.arxiv_2102_07974.cesaroAverage_def`,
  `Papers.arxiv_2102_07974.IsCesaroAttracting`,
  `Papers.arxiv_2102_07974.isCesaroAttracting_def`,
  `Papers.arxiv_2102_07974.isCesaroAttracting_iff`,
  `Papers.arxiv_2102_07974.cesaroAverage_eq_of_isPeriodicPt`,
  `Papers.arxiv_2102_07974.midpoint_eq_of_isPeriodicPt_two`
- `Papers.arxiv_2102_07974.isMetricLiYorkePair_real_iff`,
  `Papers.arxiv_2102_07974.isLiYorkeChaoticOn_real_iff`
- `Papers.arxiv_2102_07974.lt_deriv_midpoint_of_iteratedDeriv_three_neg`,
  `Papers.arxiv_2102_07974.lt_deriv_midpoint_of_iteratedDeriv_three_neg_Ioo`
- `Papers.arxiv_2102_07974.coppel_no_overshoot_up`,
  `Papers.arxiv_2102_07974.coppel_no_overshoot_down`,
  `Papers.arxiv_2102_07974.coppel_lt_iterate_of_lt_apply`,
  `Papers.arxiv_2102_07974.coppel_iterate_lt_of_apply_lt`,
  `Papers.arxiv_2102_07974.tendsto_fixedPt_of_fixedPoints_sq_eq`,
  `Papers.arxiv_2102_07974.tendsto_repelling_fixedPt_iff_exists_iterate_eq`,
  `Papers.arxiv_2102_07974.tendsto_repelling_fixedPt_iff_of_one_lt_deriv`
- `Papers.arxiv_2102_07974.exists_turbulent_triple_of_iterate_three_lt`,
  `Papers.arxiv_2102_07974.exists_minimalPeriod_and_orbit_mem_of_iterate_three_lt`,
  `Papers.arxiv_2102_07974.exists_minimalPeriod_of_iterate_three_lt`,
  `Papers.arxiv_2102_07974.chaos_of_iterate_three_lt`,
  `Papers.arxiv_2102_07974.exists_even_minimalPeriod_of_sq_iterate_three_lt`,
  `Papers.arxiv_2102_07974.chaos_and_even_periods_of_sq_iterate_three_lt`

## Source correspondence

- Section 4, Definition 4.1 & Corollary 4.3: `cesaroAverage`, `IsCesaroAttracting`,
  `cesaroAverage_eq_of_isPeriodicPt`, `midpoint_eq_of_isPeriodicPt_two`.
- Section 5, Definition 5.1: `isMetricLiYorkePair_real_iff`, `isLiYorkeChaoticOn_real_iff`.
- Section 6.1, Lemma 6.1 (`\label{conj}`) & Block–Coppel convergence step in Theorem 6.2:
  `lt_deriv_midpoint_of_iteratedDeriv_three_neg`, `tendsto_fixedPt_of_fixedPoints_sq_eq`.
- Section 6.2, Proposition 6.4 & Corollary 6.5 (LMPY period-three forcing for $f^{[2]}$):
  `exists_even_minimalPeriod_of_sq_iterate_three_lt`,
  `chaos_and_even_periods_of_sq_iterate_three_lt`.
- Section 7, Theorem 7.1, Corollary 7.2 & Theorem 7.3:
  `exists_minimalPeriod_of_iterate_three_lt`, `chaos_of_iterate_three_lt`,
  `tendsto_repelling_fixedPt_iff_of_one_lt_deriv`.
-/

@[expose] public section

namespace Papers.arxiv_2102_07974

open Set Function Filter Topology

/-! ### Section 4: Cesàro time averages and Cesàro attraction -/

section CesaroAttraction

/-- The $n$-step Cesàro time average $\frac{1}{n} \sum_{k=0}^{n-1} f^{[k]}(x)$ of an orbit of
$f : \mathbb{R} \to \mathbb{R}$ starting at $x \in \mathbb{R}$. -/
noncomputable def cesaroAverage (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (∑ k ∈ Finset.range n, f^[k] x) / (n : ℝ)

/-- Definitional expansion of `cesaroAverage`. -/
theorem cesaroAverage_def (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    cesaroAverage f n x = (∑ k ∈ Finset.range n, f^[k] x) / (n : ℝ) := rfl

/-- At $n = 0$, the totalized Cesàro average vanishes. -/
@[simp, grind =]
theorem cesaroAverage_zero (f : ℝ → ℝ) (x : ℝ) : cesaroAverage f 0 x = 0 := by
  simp [cesaroAverage_def]

/-- At $n = 1$, the Cesàro average equals the initial point $x$. -/
@[simp, grind =]
theorem cesaroAverage_one (f : ℝ → ℝ) (x : ℝ) : cesaroAverage f 1 x = x := by
  simp [cesaroAverage_def]

/-- Deviation of `cesaroAverage f n x` from a target equilibrium $b$ for $n \ne 0$. -/
theorem cesaroAverage_sub_const (f : ℝ → ℝ) {n : ℕ} (hn : n ≠ 0) (x b : ℝ) :
    cesaroAverage f n x - b = (∑ k ∈ Finset.range n, (f^[k] x - b)) / (n : ℝ) := by
  have hn_real : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [cesaroAverage_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, sub_div, mul_div_cancel_left₀ b hn_real]

/-- A point $p \in \mathbb{R}$ is Cesàro attracting for an interval map $f : \mathbb{R} \to
\mathbb{R}$ if there exists a neighborhood $U \in \mathcal{N}(p)$ such that for every $x \in U$,
the Cesàro averages $\frac{1}{n} \sum_{k=0}^{n-1} f^{[k]}(x)$ converge to $p$ as $n \to \infty$. -/
def IsCesaroAttracting (f : ℝ → ℝ) (p : ℝ) : Prop :=
  ∃ U ∈ nhds p, ∀ x ∈ U,
    Filter.Tendsto (fun n : ℕ ↦ cesaroAverage f n x) Filter.atTop (nhds p)

/-- Definitional expansion of `IsCesaroAttracting`. -/
theorem isCesaroAttracting_def (f : ℝ → ℝ) (p : ℝ) :
    IsCesaroAttracting f p =
      (∃ U ∈ nhds p, ∀ x ∈ U,
        Filter.Tendsto (fun n : ℕ ↦ cesaroAverage f n x) Filter.atTop (nhds p)) := rfl

/-- Characterization of `IsCesaroAttracting`. -/
@[simp, grind =]
theorem isCesaroAttracting_iff {f : ℝ → ℝ} {p : ℝ} :
    IsCesaroAttracting f p ↔
      ∃ U ∈ nhds p, ∀ x ∈ U,
        Filter.Tendsto (fun n : ℕ ↦ cesaroAverage f n x) Filter.atTop (nhds p) := Iff.rfl

/-- If the Cesàro averages converge to $p \in (u, v)$ for every initial condition in $(u, v)$,
then $p$ is Cesàro attracting for $f$. -/
theorem isCesaroAttracting_of_Ioo {f : ℝ → ℝ} {u v p : ℝ} (hp : p ∈ Ioo u v)
    (h : ∀ x ∈ Ioo u v, Filter.Tendsto (fun n : ℕ ↦ cesaroAverage f n x) Filter.atTop (nhds p)) :
    IsCesaroAttracting f p :=
  ⟨Ioo u v, Ioo_mem_nhds hp.1 hp.2, h⟩

private lemma sum_range_mul_periodic {f : ℝ → ℝ} {m : ℕ} {x₀ : ℝ}
    (hper : IsPeriodicPt f m x₀) (q : ℕ) :
    ∑ k ∈ Finset.range (q * m), f^[k] x₀ =
      (q : ℝ) * ∑ k ∈ Finset.range m, f^[k] x₀ := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Nat.cast_add, Nat.cast_one, add_one_mul]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [add_comm (q * m) k, mul_comm q m, Function.iterate_add_apply, (hper.mul_const q).eq]

/-- If $x_0$ is an $m$-periodic point of $f$ ($m \ge 1$) and the Cesàro averages of $x_0$ converge
to $b$, then the center of mass $\frac{1}{m} \sum_{k=0}^{m-1} f^{[k]}(x_0)$ of the periodic orbit
equals $b$. -/
theorem cesaroAverage_eq_of_isPeriodicPt {f : ℝ → ℝ} {m : ℕ} {x₀ b : ℝ}
    (hm : 1 ≤ m) (hper : IsPeriodicPt f m x₀)
    (htend : Filter.Tendsto (fun n : ℕ ↦ cesaroAverage f n x₀) Filter.atTop (nhds b)) :
    cesaroAverage f m x₀ = b := by
  have hm0 : m ≠ 0 := Nat.one_le_iff_ne_zero.mp hm
  have hmul_atTop : Filter.Tendsto (fun q : ℕ ↦ q * m) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.mul_le_mul_right m h)
      fun N ↦ ⟨N, Nat.le_mul_of_pos_right N hm⟩
  have hsubseq : Filter.Tendsto (fun q : ℕ ↦ cesaroAverage f (q * m) x₀) Filter.atTop (nhds b) :=
    htend.comp hmul_atTop
  have hev : (fun q : ℕ ↦ cesaroAverage f (q * m) x₀) =ᶠ[Filter.atTop]
      fun _ : ℕ ↦ cesaroAverage f m x₀ := by
    filter_upwards [Filter.eventually_ne_atTop 0] with q hq
    have hq_real : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
    rw [cesaroAverage_def, cesaroAverage_def, sum_range_mul_periodic hper q, Nat.cast_mul,
      mul_div_mul_left _ _ hq_real]
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) hsubseq

/-- For a $2$-periodic point $x_0$ of $f$ whose Cesàro averages converge to $b$, the midpoint
$\frac{x_0 + f(x_0)}{2}$ equals $b$. -/
theorem midpoint_eq_of_isPeriodicPt_two {f : ℝ → ℝ} {x₀ b : ℝ}
    (hper : IsPeriodicPt f 2 x₀)
    (htend : Filter.Tendsto (fun n : ℕ ↦ cesaroAverage f n x₀) Filter.atTop (nhds b)) :
    (x₀ + f x₀) / 2 = b := by
  have h := cesaroAverage_eq_of_isPeriodicPt (m := 2) (by omega) hper htend
  simpa [cesaroAverage_def, Finset.sum_range_succ] using h

end CesaroAttraction

/-! ### Section 5: Li–Yorke chaos and Misiurewicz–Szlenk theorem -/

section LiYorkeAndMisiurewiczSzlenk

/-- Real-distance characterization of a metric Li–Yorke pair (`Dynamics.IsMetricLiYorkePair`). -/
theorem isMetricLiYorkePair_real_iff {f : ℝ → ℝ} {x y : ℝ} :
    Dynamics.IsMetricLiYorkePair f x y ↔
      (∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N, |f^[n] x - f^[n] y| < ε) ∧
        ∃ δ > 0, ∀ N : ℕ, ∃ n ≥ N, δ ≤ |f^[n] x - f^[n] y| := by
  simp only [Dynamics.isMetricLiYorkePair_iff, Real.dist_eq]

/-- Unfolded characterization of Li–Yorke chaos (`Dynamics.IsLiYorkeChaoticOn`) on a subset
$F \subseteq \mathbb{R}$. -/
theorem isLiYorkeChaoticOn_real_iff {f : ℝ → ℝ} {F : Set ℝ} :
    Dynamics.IsLiYorkeChaoticOn f F ↔
      ∃ S ⊆ F, ¬ S.Countable ∧ S.Pairwise (Dynamics.IsMetricLiYorkePair f) := by
  simp only [Dynamics.isLiYorkeChaoticOn_iff, Dynamics.isScrambledSet_iff]

end LiYorkeAndMisiurewiczSzlenk

/-! ### Section 6.1: Strict midpoint derivative inequality for $g''' < 0$ -/

section MidpointDerivativeInequality

private lemma lt_deriv_midpoint_of_lt {g : ℝ → ℝ} {I : Set ℝ}
    (hconv : Convex ℝ I) (h2 : ∀ z ∈ I, DifferentiableAt ℝ g z ∧ DifferentiableAt ℝ (deriv g) z)
    (hneg : ∀ z ∈ I, iteratedDeriv 3 g z < 0)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hxy : x < y) :
    (g y - g x) / (y - x) < deriv g ((x + y) / 2) := by
  have hg_diff : ∀ z ∈ I, DifferentiableAt ℝ g z := fun z hz ↦ (h2 z hz).1
  have hdg_diff : ∀ z ∈ I, DifferentiableAt ℝ (deriv g) z := fun z hz ↦ (h2 z hz).2
  have hddg_diff : ∀ z ∈ I, DifferentiableAt ℝ (deriv (deriv g)) z := fun z hz ↦ by
    refine differentiableAt_of_deriv_ne_zero ?_
    have h := hneg z hz
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using h.ne
  have hddg_anti : StrictAntiOn (deriv (deriv g)) I :=
    strictAntiOn_of_deriv_neg hconv
      (fun z hz ↦ (hddg_diff z hz).continuousAt.continuousWithinAt)
      (fun z hz ↦ by
        have h := hneg z (interior_subset hz)
        simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using h)
  let m : ℝ := (x + y) / 2
  let h : ℝ := (y - x) / 2
  have hh_pos : 0 < h := by dsimp [h]; linarith
  have hsub_I : Icc x y ⊆ I := hconv.ordConnected.out hx hy
  have hm_minus : ∀ t ∈ Icc 0 h, m - t ∈ I := fun t ht ↦
    hsub_I ⟨by dsimp [m, h] at ht ⊢; linarith [ht.2], by dsimp [m, h] at ht ⊢; linarith [ht.1]⟩
  have hm_plus : ∀ t ∈ Icc 0 h, m + t ∈ I := fun t ht ↦
    hsub_I ⟨by dsimp [m, h] at ht ⊢; linarith [ht.1], by dsimp [m, h] at ht ⊢; linarith [ht.2]⟩
  let φ : ℝ → ℝ := fun t ↦ g (m + t) - g (m - t) - (2 * deriv g m) * t
  let ψ : ℝ → ℝ := fun t ↦ deriv g (m + t) + deriv g (m - t) - 2 * deriv g m
  have hφ_deriv : ∀ t ∈ Icc 0 h, HasDerivAt φ (ψ t) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ m + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add m
    have h2' : HasDerivAt (fun s : ℝ ↦ m - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub m
    have hg1 : HasDerivAt (fun s : ℝ ↦ g (m + s)) (deriv g (m + t) * 1) t :=
      HasDerivAt.comp t (hg_diff (m + t) (hm_plus t ht)).hasDerivAt h1
    have hg2 : HasDerivAt (fun s : ℝ ↦ g (m - s)) (deriv g (m - t) * (-1)) t :=
      HasDerivAt.comp t (hg_diff (m - t) (hm_minus t ht)).hasDerivAt h2'
    have hlin : HasDerivAt (fun s : ℝ ↦ (2 * deriv g m) * s) (2 * deriv g m) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * deriv g m)
    convert (hg1.sub hg2).sub hlin using 1
    dsimp [ψ]; ring
  have hψ_deriv : ∀ t ∈ Icc 0 h,
      HasDerivAt ψ (deriv (deriv g) (m + t) - deriv (deriv g) (m - t)) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ m + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add m
    have h2' : HasDerivAt (fun s : ℝ ↦ m - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub m
    have hdg1 : HasDerivAt (fun s : ℝ ↦ deriv g (m + s)) (deriv (deriv g) (m + t) * 1) t :=
      HasDerivAt.comp t (hdg_diff (m + t) (hm_plus t ht)).hasDerivAt h1
    have hdg2 : HasDerivAt (fun s : ℝ ↦ deriv g (m - s)) (deriv (deriv g) (m - t) * (-1)) t :=
      HasDerivAt.comp t (hdg_diff (m - t) (hm_minus t ht)).hasDerivAt h2'
    convert (hdg1.add hdg2).sub_const (2 * deriv g m) using 1
    ring
  have hψ_anti : StrictAntiOn ψ (Icc 0 h) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 h)
      (fun t ht ↦ (hψ_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        have ht_cc : t ∈ Icc 0 h := ⟨ht.1.le, ht.2.le⟩
        rw [(hψ_deriv t ht_cc).deriv, sub_lt_zero]
        exact hddg_anti (hm_minus t ht_cc) (hm_plus t ht_cc) (by linarith [ht.1]))
  have hφ_anti : StrictAntiOn φ (Icc 0 h) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 h)
      (fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        have ht_cc : t ∈ Icc 0 h := ⟨ht.1.le, ht.2.le⟩
        rw [(hφ_deriv t ht_cc).deriv]
        have hψ0 : ψ 0 = 0 := by dsimp [ψ]; rw [add_zero, sub_zero]; ring
        exact hψ0 ▸ hψ_anti ⟨le_rfl, hh_pos.le⟩ ht_cc ht.1)
  have hφ_lt : φ h < φ 0 := hφ_anti ⟨le_rfl, hh_pos.le⟩ ⟨hh_pos.le, le_rfl⟩ hh_pos
  have hφ0 : φ 0 = 0 := by dsimp [φ]; rw [add_zero, sub_zero]; ring
  have hmh_plus : m + h = y := by dsimp [m, h]; ring
  have hmh_minus : m - h = x := by dsimp [m, h]; ring
  have hφh : φ h = g y - g x - (y - x) * deriv g m := by
    dsimp [φ]; rw [hmh_plus, hmh_minus]; dsimp [h]; ring
  rw [hφ0, hφh, sub_lt_zero] at hφ_lt
  exact (div_lt_iff₀ (sub_pos.mpr hxy)).mpr (by linarith)

/-- **Strict midpoint derivative inequality for $g''' < 0$**: if $I \subseteq \mathbb{R}$ is
convex and $g : \mathbb{R} \to \mathbb{R}$ is twice differentiable on $I$ with
$g'''(z) < 0$ for all $z \in I$, then for all distinct $x, y \in I$,
$\frac{g(x) - g(y)}{x - y} < g'\left(\frac{x + y}{2}\right)$. -/
theorem lt_deriv_midpoint_of_iteratedDeriv_three_neg {g : ℝ → ℝ} {I : Set ℝ}
    (hconv : Convex ℝ I) (h2 : ∀ z ∈ I, DifferentiableAt ℝ g z ∧ DifferentiableAt ℝ (deriv g) z)
    (hneg : ∀ z ∈ I, iteratedDeriv 3 g z < 0)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hxy : x ≠ y) :
    (g x - g y) / (x - y) < deriv g ((x + y) / 2) := by
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · have hquot : (g x - g y) / (x - y) = (g y - g x) / (y - x) := by
      rw [← neg_sub y x, ← neg_sub (g y) (g x), neg_div_neg_eq]
    rw [hquot]
    exact lt_deriv_midpoint_of_lt hconv h2 hneg hx hy hlt
  · have hmid : (x + y) / 2 = (y + x) / 2 := by ring
    rw [hmid]
    exact lt_deriv_midpoint_of_lt hconv h2 hneg hy hx hgt

/-- Open-interval specialization of `lt_deriv_midpoint_of_iteratedDeriv_three_neg` on
$(u, v) \subseteq \mathbb{R}$. -/
theorem lt_deriv_midpoint_of_iteratedDeriv_three_neg_Ioo {g : ℝ → ℝ} {u v : ℝ}
    (h2 : ∀ z ∈ Ioo u v, DifferentiableAt ℝ g z ∧ DifferentiableAt ℝ (deriv g) z)
    (hneg : ∀ z ∈ Ioo u v, iteratedDeriv 3 g z < 0)
    {x y : ℝ} (hx : x ∈ Ioo u v) (hy : y ∈ Ioo u v) (hxy : x ≠ y) :
    (g x - g y) / (x - y) < deriv g ((x + y) / 2) :=
  lt_deriv_midpoint_of_iteratedDeriv_three_neg (convex_Ioo u v) h2 hneg hx hy hxy

end MidpointDerivativeInequality

/-! ### Section 6.1 & Section 7: Block–Coppel convergence theorem -/

section BlockCoppelConvergence

/-- **Upward no-overshoot lemma for Coppel maps**: if $f$ continuously maps $[u, v]$ ($u \le v$)
into itself with $\mathrm{Fix}(f^{[2]}) \cap [u, v] = \mathrm{Fix}(f) \cap [u, v]$, and
$x, y \in [u, v]$ satisfy $x < y \le f(x)$, then $x < f(y)$. -/
theorem coppel_no_overshoot_up {f : ℝ → ℝ} {u v x y : ℝ}
    (huv : u ≤ v) (hf : ContinuousOn f (Icc u v)) (hmaps : MapsTo f (Icc u v) (Icc u v))
    (hfix2 : fixedPoints (f^[2]) ∩ Icc u v = fixedPoints f ∩ Icc u v)
    (hx : x ∈ Icc u v) (hy : y ∈ Icc u v) (hxy : x < y) (hyfx : y ≤ f x) :
    x < f y := by
  have hstep := (PaperLib.Dynamics.fixedPoints_sq_inter_Icc_eq_iff_step huv hf hmaps).mp hfix2
  by_contra! hfy
  obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc' hxy.le
    (hf.mono (Icc_subset_Icc hx.1 hy.2)) ⟨hfy.trans hxy.le, hyfx⟩
  have hz_uv : z ∈ Icc u v := ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩
  have hzy : z < f z := by
    rw [hfz]
    exact hz.2.lt_of_ne fun heq ↦ by
      have hfy_eq : f y = y := heq ▸ hfz
      linarith
  have hz_ffz : z < f (f z) := (hstep z hz_uv).1 hzy
  rw [hfz] at hz_ffz
  exact hz_ffz.not_ge (hfy.trans hz.1)

/-- **Downward no-overshoot lemma for Coppel maps**: if $f$ continuously maps $[u, v]$ ($u \le v$)
into itself with $\mathrm{Fix}(f^{[2]}) \cap [u, v] = \mathrm{Fix}(f) \cap [u, v]$, and
$x, y \in [u, v]$ satisfy $f(x) \le y < x$, then $f(y) < x$. -/
theorem coppel_no_overshoot_down {f : ℝ → ℝ} {u v x y : ℝ}
    (huv : u ≤ v) (hf : ContinuousOn f (Icc u v)) (hmaps : MapsTo f (Icc u v) (Icc u v))
    (hfix2 : fixedPoints (f^[2]) ∩ Icc u v = fixedPoints f ∩ Icc u v)
    (hx : x ∈ Icc u v) (hy : y ∈ Icc u v) (hfxy : f x ≤ y) (hyx : y < x) :
    f y < x := by
  have hstep := (PaperLib.Dynamics.fixedPoints_sq_inter_Icc_eq_iff_step huv hf hmaps).mp hfix2
  by_contra! hfy
  obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc' hyx.le
    (hf.mono (Icc_subset_Icc hy.1 hx.2)) ⟨hfxy, hyx.le.trans hfy⟩
  have hz_uv : z ∈ Icc u v := ⟨hy.1.trans hz.1, hz.2.trans hx.2⟩
  have hfz_lt : f z < z := by
    rw [hfz]
    exact hz.1.lt_of_ne fun heq ↦ by
      have hfy_eq : f y = y := heq.symm ▸ hfz
      linarith
  have hffz_lt : f (f z) < z := (hstep z hz_uv).2 hfz_lt
  rw [hfz] at hffz_lt
  exact hffz_lt.not_ge (hz.2.trans hfy)

private lemma coppel_lt_iterate_and_iterate_lt {f : ℝ → ℝ} {u v : ℝ}
    (huv : u ≤ v) (hf : ContinuousOn f (Icc u v)) (hmaps : MapsTo f (Icc u v) (Icc u v))
    (hfix2 : fixedPoints (f^[2]) ∩ Icc u v = fixedPoints f ∩ Icc u v) :
    ∀ d : ℕ, 1 ≤ d → ∀ x ∈ Icc u v, (x < f x → x < f^[d] x) ∧ (f x < x → f^[d] x < x) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
  intro hd x hx
  rcases eq_or_lt_of_le hd with rfl | hd2
  · simp
  · have hd1_pos : 1 ≤ d - 1 := by omega
    have hd1_lt : d - 1 < d := by omega
    let y : ℝ := f^[d - 1] x
    have hy_uv : y ∈ Icc u v := (hmaps.iterate (d - 1)) hx
    have hfy_eq : f y = f^[d] x := by
      dsimp [y]
      rw [← Function.iterate_succ_apply' f (d - 1) x, Nat.succ_eq_add_one, Nat.sub_add_cancel hd]
    have hy_x1 : y = f^[d - 2] (f x) := by
      dsimp [y]
      have hsub : d - 1 = (d - 2) + 1 := by omega
      rw [hsub, Function.iterate_succ_apply]
    refine ⟨fun hxfx ↦ ?_, fun hfxx ↦ ?_⟩
    · have hxy : x < y := (ih (d - 1) hd1_lt hd1_pos x hx).1 hxfx
      rcases le_or_gt y (f x) with hyfx | hfx_lt_y
      · rw [← hfy_eq]
        exact coppel_no_overshoot_up huv hf hmaps hfix2 hx hy_uv hxy hyfx
      · have hd2_pos : 1 ≤ d - 2 := by
          by_contra! h0
          have hd2_zero : d - 2 = 0 := by omega
          rw [hd2_zero, Function.iterate_zero_apply] at hy_x1
          exact hfx_lt_y.ne hy_x1.symm
        have hfx_lt_ffx : f x < f (f x) := by
          rcases lt_trichotomy (f x) (f (f x)) with hlt | heq | hgt
          · exact hlt
          · have hfix_fx : IsFixedPt f (f x) := heq.symm
            rw [hfix_fx.iterate (d - 2)] at hy_x1
            exact (hfx_lt_y.ne hy_x1.symm).elim
          · have hlt_ih := (ih (d - 2) (by omega) hd2_pos (f x) (hmaps hx)).2 hgt
            rw [← hy_x1] at hlt_ih
            exact (hfx_lt_y.not_gt hlt_ih).elim
        have hfx_lt_fd : f x < f^[d - 1] (f x) :=
          (ih (d - 1) hd1_lt hd1_pos (f x) (hmaps hx)).1 hfx_lt_ffx
        rw [← Function.iterate_succ_apply f (d - 1) x, Nat.succ_eq_add_one,
          Nat.sub_add_cancel hd] at hfx_lt_fd
        exact hxfx.trans hfx_lt_fd
    · have hyx : y < x := (ih (d - 1) hd1_lt hd1_pos x hx).2 hfxx
      rcases le_or_gt (f x) y with hfxy | hy_lt_fx
      · rw [← hfy_eq]
        exact coppel_no_overshoot_down huv hf hmaps hfix2 hx hy_uv hfxy hyx
      · have hd2_pos : 1 ≤ d - 2 := by
          by_contra! h0
          have hd2_zero : d - 2 = 0 := by omega
          rw [hd2_zero, Function.iterate_zero_apply] at hy_x1
          exact hy_lt_fx.ne hy_x1
        have hffx_lt_fx : f (f x) < f x := by
          rcases lt_trichotomy (f (f x)) (f x) with hlt | heq | hgt
          · exact hlt
          · have hfix_fx : IsFixedPt f (f x) := heq
            rw [hfix_fx.iterate (d - 2)] at hy_x1
            exact (hy_lt_fx.ne hy_x1).elim
          · have hgt_ih := (ih (d - 2) (by omega) hd2_pos (f x) (hmaps hx)).1 hgt
            rw [← hy_x1] at hgt_ih
            exact (hy_lt_fx.not_gt hgt_ih).elim
        have hfd_lt_fx : f^[d - 1] (f x) < f x :=
          (ih (d - 1) hd1_lt hd1_pos (f x) (hmaps hx)).2 hffx_lt_fx
        rw [← Function.iterate_succ_apply f (d - 1) x, Nat.succ_eq_add_one,
          Nat.sub_add_cancel hd] at hfd_lt_fx
        exact hfd_lt_fx.trans hfxx

/-- If $f$ has no points of minimal period $2$ in $[u, v]$ and $x \in [u, v]$ satisfies $x < f(x)$,
then $x < f^{[d]}(x)$ for every $d \ge 1$. -/
theorem coppel_lt_iterate_of_lt_apply {f : ℝ → ℝ} {u v x : ℝ} {d : ℕ}
    (huv : u ≤ v) (hf : ContinuousOn f (Icc u v)) (hmaps : MapsTo f (Icc u v) (Icc u v))
    (hfix2 : fixedPoints (f^[2]) ∩ Icc u v = fixedPoints f ∩ Icc u v)
    (hd : 1 ≤ d) (hx : x ∈ Icc u v) (hxfx : x < f x) :
    x < f^[d] x :=
  (coppel_lt_iterate_and_iterate_lt huv hf hmaps hfix2 d hd x hx).1 hxfx

/-- If $f$ has no points of minimal period $2$ in $[u, v]$ and $x \in [u, v]$ satisfies $f(x) < x$,
then $f^{[d]}(x) < x$ for every $d \ge 1$. -/
theorem coppel_iterate_lt_of_apply_lt {f : ℝ → ℝ} {u v x : ℝ} {d : ℕ}
    (huv : u ≤ v) (hf : ContinuousOn f (Icc u v)) (hmaps : MapsTo f (Icc u v) (Icc u v))
    (hfix2 : fixedPoints (f^[2]) ∩ Icc u v = fixedPoints f ∩ Icc u v)
    (hd : 1 ≤ d) (hx : x ∈ Icc u v) (hfxx : f x < x) :
    f^[d] x < x :=
  (coppel_lt_iterate_and_iterate_lt huv hf hmaps hfix2 d hd x hx).2 hfxx

private lemma tendsto_fixedPt_of_tail_mono_or_anti {f : ℝ → ℝ} {u v x : ℝ}
    (hf : ContinuousOn f (Icc u v)) (hmaps : MapsTo f (Icc u v) (Icc u v))
    (hx : x ∈ Icc u v) {N : ℕ}
    (hdir : (∀ n ≥ N, f^[n] x ≤ f^[n + 1] x) ∨ (∀ n ≥ N, f^[n + 1] x ≤ f^[n] x)) :
    ∃ c ∈ fixedPoints f ∩ Icc u v,
      Filter.Tendsto (fun n : ℕ ↦ f^[n] x) Filter.atTop (nhds c) := by
  let seq : ℕ → ℝ := fun n ↦ f^[n] x
  have hmem : ∀ n : ℕ, seq n ∈ Icc u v := fun n ↦ (hmaps.iterate n) hx
  have hex_lim : ∃ c : ℝ, Filter.Tendsto seq Filter.atTop (nhds c) := by
    rcases hdir with hup | hdown
    · have hmono : Monotone (fun k : ℕ ↦ seq (k + N)) :=
        monotone_nat_of_le_succ fun k ↦ by
          simpa only [Nat.succ_add] using hup (k + N) (Nat.le_add_left N k)
      have hbdd : BddAbove (range fun k : ℕ ↦ seq (k + N)) :=
        ⟨v, by rintro _ ⟨k, rfl⟩; exact (hmem (k + N)).2⟩
      exact ⟨⨆ k : ℕ, seq (k + N),
        (tendsto_add_atTop_iff_nat N).mp (tendsto_atTop_ciSup hmono hbdd)⟩
    · have hanti : Antitone (fun k : ℕ ↦ seq (k + N)) :=
        antitone_nat_of_succ_le fun k ↦ by
          simpa only [Nat.succ_add] using hdown (k + N) (Nat.le_add_left N k)
      have hbdd : BddBelow (range fun k : ℕ ↦ seq (k + N)) :=
        ⟨u, by rintro _ ⟨k, rfl⟩; exact (hmem (k + N)).1⟩
      exact ⟨⨅ k : ℕ, seq (k + N),
        (tendsto_add_atTop_iff_nat N).mp (tendsto_atTop_ciInf hanti hbdd)⟩
  obtain ⟨c, hc_tend⟩ := hex_lim
  have hc_mem : c ∈ Icc u v :=
    isClosed_Icc.mem_of_tendsto hc_tend (Filter.Eventually.of_forall hmem)
  have hfc_tend : Filter.Tendsto (fun n : ℕ ↦ seq (n + 1)) Filter.atTop (nhds (f c)) := by
    have hcont : Filter.Tendsto f (nhdsWithin c (Icc u v)) (nhds (f c)) :=
      hf.continuousWithinAt hc_mem
    have hseq_succ : (fun n : ℕ ↦ seq (n + 1)) = f ∘ seq :=
      funext fun n ↦ Function.iterate_succ_apply' f n x
    rw [hseq_succ]
    exact hcont.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq hc_tend
      (Filter.Eventually.of_forall hmem))
  have hc_shift : Filter.Tendsto (fun n : ℕ ↦ seq (n + 1)) Filter.atTop (nhds c) :=
    (tendsto_add_atTop_iff_nat 1).mpr hc_tend
  exact ⟨c, ⟨tendsto_nhds_unique hfc_tend hc_shift, hc_mem⟩, hc_tend⟩

private lemma exists_transition_of_partition {U D : Set ℕ}
    (hpart : ∀ n : ℕ, n ∈ U ∨ n ∈ D) (hdisj : ∀ n : ℕ, ¬ (n ∈ U ∧ n ∈ D))
    {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂) (hn₁ : n₁ ∈ U) (hn₂ : n₂ ∈ D) :
    ∃ n ≥ n₁, n ∈ U ∧ n + 1 ∈ D := by
  induction n₂ with
  | zero =>
    obtain rfl : n₁ = 0 := Nat.le_zero.mp hle
    exact (hdisj 0 ⟨hn₁, hn₂⟩).elim
  | succ m ih =>
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact (hdisj (m + 1) ⟨hn₁, hn₂⟩).elim
    · rcases hpart m with hmU | hmD
      · exact ⟨m, Nat.le_of_lt_succ hlt, hmU, hn₂⟩
      · exact ih (Nat.le_of_lt_succ hlt) hmD

/-- **Block–Coppel convergence theorem** (Block–Coppel, 1992, Chapter VI, Proposition 1): if
$f : \mathbb{R} \to \mathbb{R}$ is continuous on $[u, v]$ ($u \le v$), maps $[u, v]$ into itself,
and has no points of minimal period $2$ in $[u, v]$
($\mathrm{Fix}(f^{[2]}) \cap [u, v] = \mathrm{Fix}(f) \cap [u, v]$), then the trajectory
$n \mapsto f^{[n]}(x)$ of every initial point $x \in [u, v]$ converges to a fixed point of $f$ in
$[u, v]$. -/
theorem tendsto_fixedPt_of_fixedPoints_sq_eq {f : ℝ → ℝ} {u v x : ℝ}
    (huv : u ≤ v) (hf : ContinuousOn f (Icc u v)) (hmaps : MapsTo f (Icc u v) (Icc u v))
    (hfix2 : fixedPoints (f^[2]) ∩ Icc u v = fixedPoints f ∩ Icc u v)
    (hx : x ∈ Icc u v) :
    ∃ c ∈ fixedPoints f ∩ Icc u v,
      Filter.Tendsto (fun n : ℕ ↦ f^[n] x) Filter.atTop (nhds c) := by
  let seq : ℕ → ℝ := fun n ↦ f^[n] x
  have hseq_succ : ∀ n : ℕ, seq (n + 1) = f (seq n) :=
    fun n ↦ Function.iterate_succ_apply' f n x
  have hmem : ∀ n : ℕ, seq n ∈ Icc u v := fun n ↦ (hmaps.iterate n) hx
  by_cases hex_eq : ∃ N : ℕ, seq (N + 1) = seq N
  · obtain ⟨N, hN⟩ := hex_eq
    refine tendsto_fixedPt_of_tail_mono_or_anti hf hmaps hx (N := N) (Or.inl fun n hn ↦ ?_)
    have hfixN : IsFixedPt f (seq N) := (hseq_succ N).symm.trans hN
    have hconst : ∀ k : ℕ, seq (N + k) = seq N := fun k ↦ by
      dsimp [seq]; rw [add_comm N k, Function.iterate_add_apply, hfixN.iterate k]
    change seq n ≤ seq (n + 1)
    rw [show n = N + (n - N) by omega, show N + (n - N) + 1 = N + (n - N + 1) by omega,
      hconst (n - N), hconst (n - N + 1)]
  · push Not at hex_eq
    let U : Set ℕ := {n : ℕ | seq n < seq (n + 1)}
    let D : Set ℕ := {n : ℕ | seq (n + 1) < seq n}
    have hpart : ∀ n : ℕ, n ∈ U ∨ n ∈ D := fun n ↦ lt_or_gt_of_ne (hex_eq n).symm
    have hdisj : ∀ n : ℕ, ¬ (n ∈ U ∧ n ∈ D) := fun n ⟨h1, h2⟩ ↦ by
      dsimp [U, D] at h1 h2; linarith
    have hU_lt : ∀ n ∈ U, ∀ m > n, seq n < seq m := fun n hn m hmn ↦ by
      have hm_eq : seq m = f^[m - n] (seq n) := by
        dsimp [seq]; rw [← Function.iterate_add_apply, Nat.sub_add_cancel hmn.le]
      have hlt : seq n < f (seq n) := (hseq_succ n) ▸ hn
      rw [hm_eq]
      exact coppel_lt_iterate_of_lt_apply huv hf hmaps hfix2 (by omega) (hmem n) hlt
    have hD_gt : ∀ n ∈ D, ∀ m > n, seq m < seq n := fun n hn m hmn ↦ by
      have hm_eq : seq m = f^[m - n] (seq n) := by
        dsimp [seq]; rw [← Function.iterate_add_apply, Nat.sub_add_cancel hmn.le]
      have hgt : f (seq n) < seq n := (hseq_succ n) ▸ hn
      rw [hm_eq]
      exact coppel_iterate_lt_of_apply_lt huv hf hmaps hfix2 (by omega) (hmem n) hgt
    have hUD_lt : ∀ n ∈ U, ∀ m ∈ D, seq n < seq m := fun n hn m hm ↦ by
      rcases lt_trichotomy n m with hlt | rfl | hgt
      · exact hU_lt n hn m hlt
      · exact (hdisj n ⟨hn, hm⟩).elim
      · exact hD_gt m hm n hgt
    by_cases hU_cof : ∀ N : ℕ, ∃ n ≥ N, n ∈ U
    · by_cases hD_cof : ∀ N : ℕ, ∃ n ≥ N, n ∈ D
      · obtain ⟨nU₀, _, hnU₀⟩ := hU_cof 0
        obtain ⟨nD₀, _, hnD₀⟩ := hD_cof 0
        have hU_ne : (seq '' U).Nonempty := ⟨seq nU₀, nU₀, hnU₀, rfl⟩
        have hD_ne : (seq '' D).Nonempty := ⟨seq nD₀, nD₀, hnD₀, rfl⟩
        have hU_bdd : BddAbove (seq '' U) :=
          ⟨v, by rintro _ ⟨n, _, rfl⟩; exact (hmem n).2⟩
        have hD_bdd : BddBelow (seq '' D) :=
          ⟨u, by rintro _ ⟨n, _, rfl⟩; exact (hmem n).1⟩
        let L : ℝ := sSup (seq '' U)
        let M : ℝ := sInf (seq '' D)
        have hL_le : ∀ n ∈ U, seq n ≤ L := fun n hn ↦ le_csSup hU_bdd ⟨n, hn, rfl⟩
        have hM_le : ∀ m ∈ D, M ≤ seq m := fun m hm ↦ csInf_le hD_bdd ⟨m, hm, rfl⟩
        have hLM : L ≤ M := by
          refine csSup_le hU_ne ?_
          rintro _ ⟨n, hn, rfl⟩
          refine le_csInf hD_ne ?_
          rintro _ ⟨m, hm, rfl⟩
          exact (hUD_lt n hn m hm).le
        have hL_mem : L ∈ Icc u v :=
          ⟨(hmem nU₀).1.trans (hL_le nU₀ hnU₀), hLM.trans ((hM_le nD₀ hnD₀).trans (hmem nD₀).2)⟩
        have hM_mem : M ∈ Icc u v := ⟨hL_mem.1.trans hLM,
          (hM_le nD₀ hnD₀).trans (hmem nD₀).2⟩
        have hU_approx : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, n ∈ U → L - ε < seq n := fun ε hε ↦ by
          obtain ⟨_, ⟨n₀, hn₀, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hU_ne (sub_lt_self L hε)
          refine ⟨n₀, fun n hn hnU ↦ hlt.trans_le ?_⟩
          rcases eq_or_lt_of_le hn with rfl | hgt
          · exact le_rfl
          · exact (hU_lt n₀ hn₀ n hgt).le
        have hD_approx : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, m ∈ D → seq m < M + ε := fun ε hε ↦ by
          obtain ⟨_, ⟨m₀, hm₀, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hD_ne (lt_add_of_pos_right M hε)
          refine ⟨m₀, fun m hm hmD ↦ ?_⟩
          rcases eq_or_lt_of_le hm with rfl | hgt
          · exact hlt
          · exact (hD_gt m₀ hm₀ m hgt).trans hlt
        have htrans_UD : ∀ N : ℕ, ∃ n ≥ N, n ∈ U ∧ n + 1 ∈ D := fun N ↦ by
          obtain ⟨n₁, hn₁N, hn₁U⟩ := hU_cof N
          obtain ⟨n₂, hn₂n₁, hn₂D⟩ := hD_cof n₁
          obtain ⟨n, hnn₁, hnU, hn1D⟩ :=
            exists_transition_of_partition hpart hdisj hn₂n₁ hn₁U hn₂D
          exact ⟨n, hn₁N.trans hnn₁, hnU, hn1D⟩
        have htrans_DU : ∀ N : ℕ, ∃ n ≥ N, n ∈ D ∧ n + 1 ∈ U := fun N ↦ by
          obtain ⟨n₁, hn₁N, hn₁D⟩ := hD_cof N
          obtain ⟨n₂, hn₂n₁, hn₂U⟩ := hU_cof n₁
          obtain ⟨n, hnn₁, hnD, hn1U⟩ :=
            exists_transition_of_partition (fun k ↦ (hpart k).symm)
              (fun k ⟨h1, h2⟩ ↦ hdisj k ⟨h2, h1⟩) hn₂n₁ hn₁D hn₂U
          exact ⟨n, hn₁N.trans hnn₁, hnD, hn1U⟩
        have hfL_eq_M : f L = M := by
          by_contra hne
          have hε : 0 < |f L - M| := abs_pos.mpr (sub_ne_zero.mpr hne)
          obtain ⟨δ, hδ, hcontL⟩ :=
            Metric.continuousWithinAt_iff.mp (hf L hL_mem) (|f L - M| / 2) (half_pos hε)
          obtain ⟨N₁, hN₁⟩ := hU_approx δ hδ
          obtain ⟨N₂, hN₂⟩ := hD_approx (|f L - M| / 2) (half_pos hε)
          obtain ⟨n, hnN, hnU, hn1D⟩ := htrans_UD (max N₁ N₂)
          have hdist_L : dist (seq n) L < δ := by
            rw [Real.dist_eq, abs_lt]
            exact ⟨by linarith [hN₁ n ((le_max_left N₁ N₂).trans hnN) hnU],
              by linarith [hL_le n hnU]⟩
          have hdist_fL : dist (seq (n + 1)) (f L) < |f L - M| / 2 :=
            (hseq_succ n).symm ▸ hcontL (hmem n) hdist_L
          have hdist_M : dist (seq (n + 1)) M < |f L - M| / 2 := by
            rw [Real.dist_eq, abs_lt]
            have hN₂_le : N₂ ≤ n + 1 := ((le_max_right N₁ N₂).trans hnN).trans (Nat.le_succ n)
            exact ⟨by linarith [hM_le (n + 1) hn1D],
              by linarith [hN₂ (n + 1) hN₂_le hn1D]⟩
          rw [Real.dist_eq] at hdist_fL hdist_M
          linarith [abs_sub_le (f L) (seq (n + 1)) M, abs_sub_comm (seq (n + 1)) (f L)]
        have hfM_eq_L : f M = L := by
          by_contra hne
          have hε : 0 < |f M - L| := abs_pos.mpr (sub_ne_zero.mpr hne)
          obtain ⟨δ, hδ, hcontM⟩ :=
            Metric.continuousWithinAt_iff.mp (hf M hM_mem) (|f M - L| / 2) (half_pos hε)
          obtain ⟨N₁, hN₁⟩ := hD_approx δ hδ
          obtain ⟨N₂, hN₂⟩ := hU_approx (|f M - L| / 2) (half_pos hε)
          obtain ⟨n, hnN, hnD, hn1U⟩ := htrans_DU (max N₁ N₂)
          have hdist_M : dist (seq n) M < δ := by
            rw [Real.dist_eq, abs_lt]
            exact ⟨by linarith [hM_le n hnD],
              by linarith [hN₁ n ((le_max_left N₁ N₂).trans hnN) hnD]⟩
          have hdist_fM : dist (seq (n + 1)) (f M) < |f M - L| / 2 :=
            (hseq_succ n).symm ▸ hcontM (hmem n) hdist_M
          have hdist_L : dist (seq (n + 1)) L < |f M - L| / 2 := by
            rw [Real.dist_eq, abs_lt]
            have hN₂_le : N₂ ≤ n + 1 := ((le_max_right N₁ N₂).trans hnN).trans (Nat.le_succ n)
            exact ⟨by linarith [hN₂ (n + 1) hN₂_le hn1U], by linarith [hL_le (n + 1) hn1U]⟩
          rw [Real.dist_eq] at hdist_fM hdist_L
          linarith [abs_sub_le (f M) (seq (n + 1)) L, abs_sub_comm (seq (n + 1)) (f M)]
        have hL_fix2 : L ∈ fixedPoints (f^[2]) ∩ Icc u v := by
          refine ⟨?_, hL_mem⟩
          change f (f L) = L
          rw [hfL_eq_M, hfM_eq_L]
        rw [hfix2] at hL_fix2
        have hM_eq_L : M = L := hfL_eq_M.symm.trans hL_fix2.1
        refine ⟨L, hL_fix2, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
        obtain ⟨N₁, hN₁⟩ := hU_approx ε hε
        obtain ⟨N₂, hN₂⟩ := hD_approx ε hε
        refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
        rw [Real.dist_eq, abs_lt]
        rcases hpart n with hnU | hnD
        · exact ⟨by linarith [hN₁ n ((le_max_left N₁ N₂).trans hn) hnU],
            by linarith [hL_le n hnU]⟩
        · exact ⟨by linarith [hM_le n hnD, hM_eq_L],
            by linarith [hN₂ n ((le_max_right N₁ N₂).trans hn) hnD, hM_eq_L]⟩
      · push Not at hD_cof
        obtain ⟨N, hN⟩ := hD_cof
        refine tendsto_fixedPt_of_tail_mono_or_anti hf hmaps hx (N := N) (Or.inl fun n hn ↦ ?_)
        rcases hpart n with hnU | hnD
        · exact hnU.le
        · exact (hN n hn hnD).elim
    · push Not at hU_cof
      obtain ⟨N, hN⟩ := hU_cof
      refine tendsto_fixedPt_of_tail_mono_or_anti hf hmaps hx (N := N) (Or.inr fun n hn ↦ ?_)
      rcases hpart n with hnU | hnD
      · exact (hN n hn hnU).elim
      · exact hnD.le

/-- **Repelling fixed-point trajectory characterization for Coppel maps**: if $f$ satisfies the
hypotheses of `tendsto_fixedPt_of_fixedPoints_sq_eq` on $[u, v]$ and $p$ is a fixed point of $f$
that is locally repelling on a neighborhood $(p - \eta, p + \eta)$ ($f(z) < z$ on
$(p - \eta, p) \cap [u, v]$ and $z < f(z)$ on $(p, p + \eta) \cap [u, v]$), then a trajectory
$n \mapsto f^{[n]}(x)$ starting in $[u, v]$ converges to $p$ if and only if it hits $p$ in finitely
many steps ($\exists N,\; f^{[N]}(x) = p$). -/
theorem tendsto_repelling_fixedPt_iff_exists_iterate_eq {f : ℝ → ℝ} {u v p η : ℝ}
    (huv : u ≤ v) (hf : ContinuousOn f (Icc u v)) (hmaps : MapsTo f (Icc u v) (Icc u v))
    (hfix2 : fixedPoints (f^[2]) ∩ Icc u v = fixedPoints f ∩ Icc u v)
    (hfp : f p = p) (hη : 0 < η)
    (hleft : ∀ z ∈ Icc u v, p - η < z → z < p → f z < z)
    (hright : ∀ z ∈ Icc u v, p < z → z < p + η → z < f z)
    {x : ℝ} (hx : x ∈ Icc u v) :
    Filter.Tendsto (fun n : ℕ ↦ f^[n] x) Filter.atTop (nhds p) ↔
      ∃ N : ℕ, f^[N] x = p := by
  refine ⟨fun htend ↦ ?_, fun ⟨N, hN⟩ ↦ ?_⟩
  · by_contra! hne
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend η hη
    let z : ℝ := f^[N] x
    have hz_uv : z ∈ Icc u v := (hmaps.iterate N) hx
    have hz_ball : |z - p| < η := by simpa only [Real.dist_eq, z] using hN N le_rfl
    rw [abs_lt] at hz_ball
    have hshift : Filter.Tendsto (fun d : ℕ ↦ f^[d] z) Filter.atTop (nhds p) := by
      have heq : (fun d : ℕ ↦ f^[d] z) = fun d : ℕ ↦ f^[d + N] x :=
        funext fun d ↦ (Function.iterate_add_apply f d N x).symm
      rw [heq]
      exact (tendsto_add_atTop_iff_nat N).mpr htend
    rcases lt_or_gt_of_ne (hne N) with hlt | hgt
    · have hfz : f z < z := hleft z hz_uv (by linarith [hz_ball.1]) hlt
      have hev : ∀ᶠ d : ℕ in Filter.atTop, f^[d] z ≤ z := by
        filter_upwards [Filter.eventually_ge_atTop 1] with d hd
        exact (coppel_iterate_lt_of_apply_lt huv hf hmaps hfix2 hd hz_uv hfz).le
      exact hlt.not_ge (le_of_tendsto hshift hev)
    · have hfz : z < f z := hright z hz_uv hgt (by linarith [hz_ball.2])
      have hev : ∀ᶠ d : ℕ in Filter.atTop, z ≤ f^[d] z := by
        filter_upwards [Filter.eventually_ge_atTop 1] with d hd
        exact (coppel_lt_iterate_of_lt_apply huv hf hmaps hfix2 hd hz_uv hfz).le
      exact hgt.not_ge (ge_of_tendsto hshift hev)
  · have hfix_p : IsFixedPt f p := hfp
    have hev : (fun n : ℕ ↦ f^[n] x) =ᶠ[Filter.atTop] fun _ : ℕ ↦ p := by
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      rw [show n = (n - N) + N by omega, Function.iterate_add_apply, hN,
        hfix_p.iterate (n - N)]
    exact tendsto_const_nhds.congr' hev.symm

/-- If $f : \mathbb{R} \to \mathbb{R}$ fixes $p$ and has derivative $d > 1$ at $p$, then $p$ is
locally repelling: there exists $\eta > 0$ such that $f(z) < z$ on $(p - \eta, p)$ and $z < f(z)$
on $(p, p + \eta)$. -/
theorem exists_repelling_nhds_of_one_lt_deriv {f : ℝ → ℝ} {p d : ℝ}
    (hfp : f p = p) (hderiv : HasDerivAt f d p) (hd : 1 < d) :
    ∃ η > 0, (∀ z ∈ Ioo (p - η) p, f z < z) ∧ (∀ z ∈ Ioo p (p + η), z < f z) := by
  have hsub : HasDerivAt (fun z : ℝ ↦ f z - z) (d - 1) p :=
    hderiv.sub (hasDerivAt_id p)
  have hpos : 0 < (d - 1) / 2 := by linarith
  have hlim : Filter.Tendsto (slope (fun z : ℝ ↦ f z - z) p)
      (nhdsWithin p {p}ᶜ) (nhds (d - 1)) :=
    hasDerivAt_iff_tendsto_slope.mp hsub
  have hev : ∀ᶠ z : ℝ in nhdsWithin p {p}ᶜ, (d - 1) / 2 < (f z - z) / (z - p) := by
    have hmem : Ioi ((d - 1) / 2) ∈ nhds (d - 1) := Ioi_mem_nhds (by linarith)
    filter_upwards [hlim.eventually hmem] with z hz
    rw [slope_def_field] at hz
    simpa [hfp] using hz
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨η, hη, hball⟩ := hev
  refine ⟨η, hη, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have hdist : dist z p < η := by
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hq := hball hdist hz.2.ne
    have hneg : z - p < 0 := sub_neg.mpr hz.2
    have hmul : ((d - 1) / 2) * (z - p) > (f z - z) / (z - p) * (z - p) :=
      mul_lt_mul_of_neg_right hq hneg
    rw [div_mul_cancel₀ _ hneg.ne] at hmul
    have hprod_neg : ((d - 1) / 2) * (z - p) < 0 := mul_neg_of_pos_of_neg hpos hneg
    linarith
  · have hdist : dist z p < η := by
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hq := hball hdist hz.1.ne'
    have hpos_zp : 0 < z - p := sub_pos.mpr hz.1
    have hmul : ((d - 1) / 2) * (z - p) < f z - z := (lt_div_iff₀ hpos_zp).mp hq
    have hprod_pos : 0 < ((d - 1) / 2) * (z - p) := mul_pos hpos hpos_zp
    linarith

/-- Derivative specialization of `tendsto_repelling_fixedPt_iff_exists_iterate_eq`: if $f$
satisfies the hypotheses of `tendsto_fixedPt_of_fixedPoints_sq_eq` on $[u, v]$ and $p$ is a fixed
point with $f'(p) = d > 1$, then $f^{[n]}(x) \to p$ ($x \in [u, v]$) if and only if
$\exists N,\; f^{[N]}(x) = p$. -/
theorem tendsto_repelling_fixedPt_iff_of_one_lt_deriv {f : ℝ → ℝ} {u v p d : ℝ}
    (huv : u ≤ v) (hf : ContinuousOn f (Icc u v)) (hmaps : MapsTo f (Icc u v) (Icc u v))
    (hfix2 : fixedPoints (f^[2]) ∩ Icc u v = fixedPoints f ∩ Icc u v)
    (hfp : f p = p) (hderiv : HasDerivAt f d p) (hd : 1 < d)
    {x : ℝ} (hx : x ∈ Icc u v) :
    Filter.Tendsto (fun n : ℕ ↦ f^[n] x) Filter.atTop (nhds p) ↔
      ∃ N : ℕ, f^[N] x = p := by
  obtain ⟨η, hη, hleft, hright⟩ := exists_repelling_nhds_of_one_lt_deriv hfp hderiv hd
  exact tendsto_repelling_fixedPt_iff_exists_iterate_eq huv hf hmaps hfix2 hfp hη
    (fun z _ hz1 hz2 ↦ hleft z ⟨hz1, hz2⟩) (fun z _ hz1 hz2 ↦ hright z ⟨hz1, hz2⟩) hx

end BlockCoppelConvergence

/-! ### Sections 6.2 & 7: LMPY period-three forcing and period-six chaos -/

section LMPYPeriodThreeForcing

/-- **Turbulent triple extraction from $g^{[3]}(x_0) < x_0 < g(x_0)$**
(Li–Misiurewicz–Pianigiani–Yorke, 1982): if
$x_0, g(x_0), g^{[2]}(x_0) \in [u, v]$ and $g^{[3]}(x_0) < x_0 < g(x_0)$, then the three points
$\{x_0, g(x_0), g^{[2]}(x_0)\}$ sort into a strict turbulent triple $u \le a < b < c \le v$ for
$g$. -/
theorem exists_turbulent_triple_of_iterate_three_lt {g : ℝ → ℝ} {u v x₀ : ℝ}
    (hx₀ : x₀ ∈ Icc u v) (hgx₀ : g x₀ ∈ Icc u v) (hggx₀ : (g^[2]) x₀ ∈ Icc u v)
    (h3 : (g^[3]) x₀ < x₀) (h1 : x₀ < g x₀) :
    ∃ a b c : ℝ, u ≤ a ∧ a < b ∧ b < c ∧ c ≤ v ∧
      ((g a ≤ b ∧ c ≤ g b ∧ g c ≤ a) ∨ (b ≤ g c ∧ g b ≤ a ∧ c ≤ g a)) := by
  let y₀ : ℝ := x₀
  let y₁ : ℝ := g x₀
  let y₂ : ℝ := (g^[2]) x₀
  have hy1 : g y₀ = y₁ := rfl
  have hy2 : g y₁ = y₂ := rfl
  have hy3 : g y₂ < y₀ := h3
  have hne02 : y₀ ≠ y₂ := fun heq ↦ by
    linarith [h1, hy3, show g y₀ = g y₂ from congr_arg g heq]
  have hne12 : y₁ ≠ y₂ := fun heq ↦ by
    linarith [h1, hy3, show g y₁ = g y₂ from congr_arg g heq]
  rcases lt_or_gt_of_ne hne12 with h12 | h21
  · exact ⟨y₀, y₁, y₂, hx₀.1, h1, h12, hggx₀.2, Or.inl ⟨hy1.le, hy2.ge, hy3.le⟩⟩
  · rcases lt_or_gt_of_ne hne02 with h02 | h20
    · exact ⟨y₀, y₂, y₁, hx₀.1, h02, h21, hgx₀.2, Or.inr ⟨hy2.ge, hy3.le, hy1.ge⟩⟩
    · exact ⟨y₂, y₀, y₁, hggx₀.1, h20, h1, hgx₀.2, Or.inl ⟨hy3.le, hy1.ge, hy2.le⟩⟩

private lemma exists_minimalPeriod_and_orbit_mem_of_turbulent_left {g : ℝ → ℝ} {a b c : ℝ}
    (hab : a < b) (hbc : b < c) (hg : ContinuousOn g (Icc a c))
    (hga : g a ≤ b) (hgb : c ≤ g b) (hgc : g c ≤ a) {n : ℕ} (hn : 1 ≤ n) :
    ∃ x ∈ Icc a c, minimalPeriod g x = n ∧ ∀ k : ℕ, g^[k] x ∈ Icc a c := by
  have hac := (hab.trans hbc).le
  have hg_ab := hg.mono (Icc_subset_Icc_right hbc.le)
  have hg_bc := hg.mono (Icc_subset_Icc_left hab.le)
  have hcov_01 := Dynamics.intervalCovers_of_le_of_le hab.le hbc.le hg_ab hga hgb
  have hcov_1ac := Dynamics.intervalCovers_of_ge_of_ge hbc.le hac hg_bc hgc hgb
  have hcov_10 := hcov_1ac.mono_right le_rfl hbc.le hab.le
  have hcov_11 := hcov_1ac.mono_right hab.le le_rfl hbc.le
  rcases eq_or_lt_of_le hn with rfl | hn2
  · obtain ⟨x, hx, hgx⟩ := hcov_11.exists_isFixedPt_mem_Icc hg_bc
    have hx_ac : x ∈ Icc a c := Icc_subset_Icc_left hab.le hx
    exact ⟨x, hx_ac, minimalPeriod_eq_one_iff_isFixedPt.mpr hgx,
      fun k ↦ (hgx.iterate k).eq.symm ▸ hx_ac⟩
  · let A : ℕ → ℝ := fun k ↦ if k = 0 ∨ k = n then a else b
    let B : ℕ → ℝ := fun k ↦ if k = 0 ∨ k = n then b else c
    have hcont_A : ∀ k < n, ContinuousOn g (Icc (A k) (B k)) := fun k _ ↦ by
      dsimp only [A, B]; split_ifs
      · exact hg_ab
      · exact hg_bc
    have hcov_A : ∀ k < n, Dynamics.IntervalCovers g (A k) (B k) (A (k + 1)) (B (k + 1)) :=
      fun k _ ↦ by
        dsimp only [A, B]
        rcases eq_or_ne k 0 with rfl | hk0
        · simp only [true_or, ↓reduceIte, show ¬ (1 = 0 ∨ 1 = n) by omega]; exact hcov_01
        · rcases eq_or_ne (k + 1) n with hkn | hkn
          · simp only [show ¬ (k = 0 ∨ k = n) by omega, ↓reduceIte, hkn, or_true]; exact hcov_10
          · simp only [show ¬ (k = 0 ∨ k = n) by omega, show ¬ (k + 1 = 0 ∨ k + 1 = n) by omega,
              ↓reduceIte]
            exact hcov_11
    obtain ⟨x, hx0, hper, hitin⟩ :=
      Dynamics.exists_periodic_orbit_of_cycle_intervalCovers hn hcont_A hcov_A
        (by simp [A]) (by simp [B])
    have hx_ab : x ∈ Icc a b := by simpa [A, B] using hx0
    have horb_ac : ∀ k : ℕ, g^[k] x ∈ Icc a c := fun k ↦ by
      have hmod : g^[k] x = g^[k % n] x := by
        conv_lhs => rw [← Nat.mod_add_div k n]
        rw [Function.iterate_add_apply, (hper.mul_const (k / n)).eq]
      rw [hmod]
      have hmem := hitin (k % n) (Nat.mod_lt k (by omega))
      dsimp only [A, B] at hmem
      split_ifs at hmem
      · exact Icc_subset_Icc_right hbc.le hmem
      · exact Icc_subset_Icc_left hab.le hmem
    refine ⟨x, Icc_subset_Icc_right hbc.le hx_ab,
      Nat.le_antisymm (hper.minimalPeriod_le (by omega)) ?_, horb_ac⟩
    by_contra! hlt
    have hd_pos : 0 < minimalPeriod g x := hper.minimalPeriod_pos (by omega)
    have hmem_bc : ∀ m, 0 < m → m < n → g^[m] x ∈ Icc b c := fun m _ hmn ↦ by
      simpa only [A, B, show m ≠ 0 by omega, show m ≠ n by omega, or_self, ↓reduceIte]
        using hitin m hmn
    have hxd_mem := hmem_bc (minimalPeriod g x) hd_pos hlt
    rw [iterate_minimalPeriod] at hxd_mem
    have hxb : x = b := le_antisymm hx_ab.2 hxd_mem.1
    have hgx_mem : g b ∈ Icc b c := by simpa only [hxb, iterate_one] using hmem_bc 1 (by omega) hn2
    have hgbc_eq : g b = c := le_antisymm hgx_mem.2 hgb
    have hn3 : 2 < n := by
      by_contra! hn_le2
      have hd1 : minimalPeriod g b = 1 := by rw [← hxb]; omega
      exact hbc.ne ((minimalPeriod_eq_one_iff_isFixedPt.mp hd1).symm.trans hgbc_eq)
    have hg2_mem : g c ∈ Icc b c := by
      simpa only [hxb, show (g^[2]) b = g c from congr_arg g hgbc_eq] using hmem_bc 2 (by omega) hn3
    exact hab.not_ge (hg2_mem.1.trans hgc)

private lemma exists_minimalPeriod_and_orbit_mem_of_turbulent_right {g : ℝ → ℝ} {a b c : ℝ}
    (hab : a < b) (hbc : b < c) (hg : ContinuousOn g (Icc a c))
    (hgc : b ≤ g c) (hgb : g b ≤ a) (hga : c ≤ g a) {n : ℕ} (hn : 1 ≤ n) :
    ∃ x ∈ Icc a c, minimalPeriod g x = n ∧ ∀ k : ℕ, g^[k] x ∈ Icc a c := by
  let h : ℝ → ℝ := fun z ↦ -g (-z)
  have hh_cont : ContinuousOn h (Icc (-c) (-a)) := by
    have hneg_maps : MapsTo Neg.neg (Icc (-c) (-a)) (Icc a c) :=
      fun z hz ↦ ⟨by linarith [hz.2], by linarith [hz.1]⟩
    exact continuous_neg.comp_continuousOn (hg.comp continuous_neg.continuousOn hneg_maps)
  have hh_iter : ∀ k : ℕ, ∀ z : ℝ, h^[k] z = -g^[k] (-z) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      intro z; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; simp [h]
  obtain ⟨y, hy, hmp, horb⟩ :=
    exists_minimalPeriod_and_orbit_mem_of_turbulent_left (a := -c) (b := -b) (c := -a)
      (neg_lt_neg hbc) (neg_lt_neg hab) hh_cont
      (by dsimp [h]; rw [neg_neg]; linarith)
      (by dsimp [h]; rw [neg_neg]; linarith)
      (by dsimp [h]; rw [neg_neg]; linarith) hn
  refine ⟨-y, ⟨by linarith [hy.2], by linarith [hy.1]⟩, ?_, fun k ↦ ?_⟩
  · rw [← hmp]
    refine minimalPeriod_eq_minimalPeriod_iff.mpr fun k ↦ ?_
    simp only [IsPeriodicPt, IsFixedPt, hh_iter k y]
    exact ⟨fun hk ↦ by linarith, fun hk ↦ by linarith⟩
  · have hk := horb k
    rw [hh_iter k y] at hk
    exact ⟨by linarith [hk.2], by linarith [hk.1]⟩

/-- **LMPY period-three forcing lemma with orbit confinement** (Li–Misiurewicz–Pianigiani–Yorke,
1982): if $g : \mathbb{R} \to \mathbb{R}$ is continuous on $[u, v]$,
$x_0, g(x_0), g^{[2]}(x_0) \in [u, v]$, and $g^{[3]}(x_0) < x_0 < g(x_0)$, then for every $n \ge 1$
there exists $x \in [u, v]$ of minimal period $n$ under $g$ whose entire $g$-orbit
$\{g^{[k]}(x)\}_{k \in \mathbb{N}}$ lies in $[u, v]$. -/
theorem exists_minimalPeriod_and_orbit_mem_of_iterate_three_lt {g : ℝ → ℝ} {u v x₀ : ℝ}
    (hg : ContinuousOn g (Icc u v))
    (hx₀ : x₀ ∈ Icc u v) (hgx₀ : g x₀ ∈ Icc u v) (hggx₀ : (g^[2]) x₀ ∈ Icc u v)
    (h3 : (g^[3]) x₀ < x₀) (h1 : x₀ < g x₀) {n : ℕ} (hn : 1 ≤ n) :
    ∃ x ∈ Icc u v, minimalPeriod g x = n ∧ ∀ k : ℕ, g^[k] x ∈ Icc u v := by
  obtain ⟨a, b, c, hua, hab, hbc, hcv, hturb⟩ :=
    exists_turbulent_triple_of_iterate_three_lt hx₀ hgx₀ hggx₀ h3 h1
  have hsub : Icc a c ⊆ Icc u v := Icc_subset_Icc hua hcv
  rcases hturb with ⟨hga, hgb, hgc⟩ | ⟨hgc, hgb, hga⟩
  · obtain ⟨x, hx, hmp, horb⟩ :=
      exists_minimalPeriod_and_orbit_mem_of_turbulent_left hab hbc (hg.mono hsub) hga hgb hgc hn
    exact ⟨x, hsub hx, hmp, fun k ↦ hsub (horb k)⟩
  · obtain ⟨x, hx, hmp, horb⟩ :=
      exists_minimalPeriod_and_orbit_mem_of_turbulent_right hab hbc (hg.mono hsub) hgc hgb hga hn
    exact ⟨x, hsub hx, hmp, fun k ↦ hsub (horb k)⟩

/-- **LMPY period-three forcing lemma** (Li–Misiurewicz–Pianigiani–Yorke, 1982): if
$g : \mathbb{R} \to \mathbb{R}$ is continuous on $[u, v]$, $x_0, g(x_0), g^{[2]}(x_0) \in [u, v]$,
and $g^{[3]}(x_0) < x_0 < g(x_0)$, then for every $n \ge 1$ there exists $x \in [u, v]$ with
$\mathrm{minimalPeriod}(g, x) = n$. -/
theorem exists_minimalPeriod_of_iterate_three_lt {g : ℝ → ℝ} {u v x₀ : ℝ}
    (hg : ContinuousOn g (Icc u v))
    (hx₀ : x₀ ∈ Icc u v) (hgx₀ : g x₀ ∈ Icc u v) (hggx₀ : (g^[2]) x₀ ∈ Icc u v)
    (h3 : (g^[3]) x₀ < x₀) (h1 : x₀ < g x₀) {n : ℕ} (hn : 1 ≤ n) :
    ∃ x ∈ Icc u v, minimalPeriod g x = n := by
  obtain ⟨x, hx, hmp, _⟩ :=
    exists_minimalPeriod_and_orbit_mem_of_iterate_three_lt hg hx₀ hgx₀ hggx₀ h3 h1 hn
  exact ⟨x, hx, hmp⟩

/-- **Chaos from $f^{[3]}(x_0) < x_0 < f(x_0)$**: if $f : \mathbb{R} \to \mathbb{R}$ continuously
maps $[u, v]$ into itself and $x_0 \in [u, v]$ satisfies $f^{[3]}(x_0) < x_0 < f(x_0)$, then:
1. $f$ realizes every minimal period $n \ge 1$ in $[u, v]$;
2. $h_{\mathrm{top}}(f; [u, v]) \ge \frac{\log 2}{3} > 0$;
3. $f$ is Li–Yorke chaotic on $[u, v]$. -/
theorem chaos_of_iterate_three_lt {f : ℝ → ℝ} {u v x₀ : ℝ}
    (hf : ContinuousOn f (Icc u v)) (hmaps : MapsTo f (Icc u v) (Icc u v))
    (hx₀ : x₀ ∈ Icc u v) (h3 : (f^[3]) x₀ < x₀) (h1 : x₀ < f x₀) :
    (∀ n : ℕ, 1 ≤ n → ∃ x ∈ Icc u v, minimalPeriod f x = n) ∧
      (((Real.log 2 / 3 : ℝ) : EReal) ≤ Dynamics.coverEntropy f (Icc u v)) ∧
      (0 : EReal) < Dynamics.coverEntropy f (Icc u v) ∧
      Dynamics.IsLiYorkeChaoticOn f (Icc u v) := by
  have hall : ∀ n : ℕ, 1 ≤ n → ∃ x ∈ Icc u v, minimalPeriod f x = n := fun n hn ↦
    exists_minimalPeriod_of_iterate_three_lt hf hx₀ (hmaps hx₀) ((hmaps.iterate 2) hx₀) h3 h1 hn
  obtain ⟨p, hp_mem, hp_mp⟩ := hall 3 (by omega)
  obtain ⟨hent, hpos, hly⟩ :=
    Dynamics.le_coverEntropy_and_isLiYorkeChaoticOn_of_minimalPeriod_three_of_mapsTo
      hf hmaps hp_mem hp_mp
  have hpos_ereal : (0 : EReal) < ((Real.log 2 / 3 : ℝ) : EReal) := by exact_mod_cast hpos
  exact ⟨hall, hent, hpos_ereal.trans_le hent, hly⟩

/-- **Realization of all even minimal periods $2m$ from $(f^{[2]})^{[3]}(x_0) < x_0 < f^{[2]}(x_0)$
on a displaced subinterval**: if $f^{[2]}$ is continuous on $[u, v]$,
$x_0, f^{[2]}(x_0), f^{[4]}(x_0) \in [u, v]$, $(f^{[2]})^{[3]}(x_0) < x_0 < f^{[2]}(x_0)$, and
$f(z) \notin [u, v]$ for all $z \in [u, v]$, then for every $m \ge 1$ there exists $x \in [u, v]$
with $\mathrm{minimalPeriod}(f, x) = 2m$ and $\mathrm{minimalPeriod}(f^{[2]}, x) = m$. -/
theorem exists_even_minimalPeriod_of_sq_iterate_three_lt {f : ℝ → ℝ} {u v x₀ : ℝ}
    (hf2 : ContinuousOn (f^[2]) (Icc u v))
    (hx₀ : x₀ ∈ Icc u v) (hf2x₀ : (f^[2]) x₀ ∈ Icc u v) (hf4x₀ : ((f^[2])^[2]) x₀ ∈ Icc u v)
    (h3 : ((f^[2])^[3]) x₀ < x₀) (h1 : x₀ < (f^[2]) x₀)
    (hdisj : ∀ z ∈ Icc u v, f z ∉ Icc u v) {m : ℕ} (hm : 1 ≤ m) :
    ∃ x ∈ Icc u v, minimalPeriod f x = 2 * m ∧ minimalPeriod (f^[2]) x = m := by
  obtain ⟨x, hx, hmp2, horb2⟩ :=
    exists_minimalPeriod_and_orbit_mem_of_iterate_three_lt hf2 hx₀ hf2x₀ hf4x₀ h3 h1 hm
  have hper_f2 : IsPeriodicPt (f^[2]) m x := hmp2 ▸ isPeriodicPt_minimalPeriod (f^[2]) x
  have hper_f : IsPeriodicPt f (2 * m) x := by
    change f^[2 * m] x = x
    rw [Function.iterate_mul]
    exact hper_f2.eq
  let d : ℕ := minimalPeriod f x
  have hd_pos : 0 < d := hper_f.minimalPeriod_pos (by omega)
  have hd_even : d % 2 = 0 := by
    by_contra hodd
    have hmod1 : d % 2 = 1 := by omega
    have hfd : f^[d] x = x := (isPeriodicPt_minimalPeriod f x).eq
    have hd_decomp : d = 2 * (d / 2) + 1 := by
      have h := Nat.div_add_mod d 2; omega
    have hfd_odd : f^[d] x = f ((f^[2])^[d / 2] x) := by
      conv_lhs => rw [hd_decomp, add_comm]
      rw [Function.iterate_add_apply, Function.iterate_one, Function.iterate_mul]
    rw [hfd] at hfd_odd
    exact hdisj ((f^[2])^[d / 2] x) (horb2 (d / 2)) (hfd_odd ▸ hx)
  have hdiv := minimalPeriod_iterate_eq_div_gcd (f := f) (x := x) (n := 2) (by omega)
  have hgcd : Nat.gcd d 2 = 2 := Nat.gcd_eq_right (Nat.dvd_of_mod_eq_zero hd_even)
  change minimalPeriod (f^[2]) x = d / Nat.gcd d 2 at hdiv
  rw [hmp2, hgcd] at hdiv
  have hd_eq : d = 2 * m := by omega
  exact ⟨x, hx, hd_eq, hmp2⟩

/-- **Period-six chaos and all even minimal periods from
$(f^{[2]})^{[3]}(x_0) < x_0 < f^{[2]}(x_0)$**: if $f : \mathbb{R} \to \mathbb{R}$ continuously
maps $[u, v]$ into itself and $x_0 \in [u, v]$ satisfies
$(f^{[2]})^{[3]}(x_0) < x_0 < f^{[2]}(x_0)$, then:
1. $f^{[2]}$ realizes every minimal period $m \ge 1$ in $[u, v]$ (in particular period $3$);
2. $f$ has a periodic point in $[u, v]$ of minimal period $6$;
3. $h_{\mathrm{top}}(f; [u, v]) \ge \frac{\log 2}{6} > 0$;
4. $f$ is Li–Yorke chaotic on $[u, v]$. -/
theorem chaos_and_even_periods_of_sq_iterate_three_lt {f : ℝ → ℝ} {u v x₀ : ℝ}
    (hf : ContinuousOn f (Icc u v)) (hmaps : MapsTo f (Icc u v) (Icc u v))
    (hx₀ : x₀ ∈ Icc u v) (h3 : ((f^[2])^[3]) x₀ < x₀) (h1 : x₀ < (f^[2]) x₀) :
    (∀ m : ℕ, 1 ≤ m → ∃ x ∈ Icc u v, minimalPeriod (f^[2]) x = m) ∧
      (∃ x ∈ Icc u v, minimalPeriod f x = 6) ∧
      (((Real.log 2 / 6 : ℝ) : EReal) ≤ Dynamics.coverEntropy f (Icc u v)) ∧
      (0 : EReal) < Dynamics.coverEntropy f (Icc u v) ∧
      Dynamics.IsLiYorkeChaoticOn f (Icc u v) := by
  have hf2 : ContinuousOn (f^[2]) (Icc u v) := hf.comp hf hmaps
  have hmaps2 : MapsTo (f^[2]) (Icc u v) (Icc u v) := hmaps.iterate 2
  have hall2 : ∀ m : ℕ, 1 ≤ m → ∃ x ∈ Icc u v, minimalPeriod (f^[2]) x = m := fun m hm ↦
    exists_minimalPeriod_of_iterate_three_lt hf2 hx₀ (hmaps2 hx₀) ((hmaps2.iterate 2) hx₀) h3 h1 hm
  obtain ⟨p, hp_mem, hp_mp3⟩ := hall2 3 (by omega)
  have hex_6 : ∃ x ∈ Icc u v, minimalPeriod f x = 6 := by
    have hper_f6 : IsPeriodicPt f 6 p := by
      change f^[2 * 3] p = p
      rw [Function.iterate_mul]
      exact (hp_mp3 ▸ isPeriodicPt_minimalPeriod (f^[2]) p).eq
    have hd_pos : 0 < minimalPeriod f p := hper_f6.minimalPeriod_pos (by omega)
    have hdiv := minimalPeriod_iterate_eq_div_gcd (f := f) (x := p) (n := 2) (by omega)
    rw [hp_mp3] at hdiv
    have hgcd_le : Nat.gcd (minimalPeriod f p) 2 ≤ 2 :=
      Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)
    have hgcd_pos : 0 < Nat.gcd (minimalPeriod f p) 2 := Nat.gcd_pos_of_pos_left 2 hd_pos
    rcases eq_or_ne (Nat.gcd (minimalPeriod f p) 2) 1 with hgcd1 | hgcd2
    · rw [hgcd1, Nat.div_one] at hdiv
      exact PaperLib.Dynamics.exists_minimalPeriod_of_minimalPeriod_eq_three
        hp_mem (hmaps hp_mem) ((hmaps.iterate 2) hp_mem) hf hdiv.symm (by omega)
    · have hgcd_eq2 : Nat.gcd (minimalPeriod f p) 2 = 2 := by omega
      have hd_dvd : 2 ∣ minimalPeriod f p := hgcd_eq2 ▸ Nat.gcd_dvd_left _ _
      obtain ⟨k, hk⟩ := hd_dvd
      rw [hgcd_eq2, hk, Nat.mul_div_cancel_left _ (by omega)] at hdiv
      exact ⟨p, hp_mem, by omega⟩
  obtain ⟨a, b, hh, hsub⟩ :=
    Dynamics.exists_horseshoe_iterate_three_of_minimalPeriod_three_of_mapsTo
      hf2 hmaps2 hp_mem hp_mp3
  have hh6 : Dynamics.IsIntervalHorseshoe (f^[6]) a b := by
    have heq6 : (f^[2])^[3] = f^[6] := (Function.iterate_mul f 2 3).symm
    rwa [heq6] at hh
  have hent := hh6.le_coverEntropy_of_iterate (m := 6) (by omega) hsub
  simp only [Fintype.card_fin, Nat.cast_ofNat] at hent
  have hpos_real : (0 : ℝ) < Real.log 2 / 6 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hpos_ereal : (0 : EReal) < ((Real.log 2 / 6 : ℝ) : EReal) := by exact_mod_cast hpos_real
  have hly : Dynamics.IsLiYorkeChaoticOn f (Icc u v) :=
    hh6.isLiYorkeChaoticOn_fin_two_of_iterate (m := 6) (by omega) hsub
  exact ⟨hall2, hex_6, hent, hpos_ereal.trans_le hent, hly⟩

end LMPYPeriodThreeForcing

end Papers.arxiv_2102_07974
