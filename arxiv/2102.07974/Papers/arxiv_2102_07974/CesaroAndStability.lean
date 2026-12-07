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

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2102_07974.EntropiesAndRegularity
public import Papers.arxiv_2102_07974.IntervalAnalysis
public import Papers.arxiv_2102_07974.ModelAndDynamics

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Cesàro Attraction and Global Stability of Nash Equilibria

This module formalizes Section 4 and Section 6.1 of *Follow-the-Regularized-Leader Routes to Chaos
in Routing Games* (Bielawski, Chotibut, Falniowski, Kosiorowski, Misiurewicz, and Piliouras,
arXiv:2102.07974v2), under standard Lean axioms: the Cesàro time-average convergence of
Follow-the-Regularized-Leader (FoReL) trajectories to the unique Nash equilibrium, the
periodic-orbit and invariant-measure center-of-mass corollaries, and the global asymptotic stability
characterization under negative third derivative $\Psi''' < 0$.

## Main declarations

* `Papers.arxiv_2102_07974.IsSSCRegularizer.tendsto_cesaroAverage_forelMap`,
  `Papers.arxiv_2102_07974.IsSSCRegularizer.isCesaroAttracting_forelMap`: Cesàro convergence
  $\lim_{n \to \infty} \frac{1}{n} \sum_{k=0}^{n-1} f_{a,b}^k(x_0) = b$ for all $x_0 \in (0, 1)$
  and Cesàro attraction of the Nash equilibrium $b$.
* `Papers.arxiv_2102_07974.IsSSCRegularizer.cesaroAverage_eq_of_isPeriodicPt_forelMap`,
  `Papers.arxiv_2102_07974.IsSSCRegularizer.midpoint_eq_of_isPeriodicPt_two_forelMap`:
  periodic-orbit center-of-mass identities for $f_{a,b}$.
* `Papers.arxiv_2102_07974.IsSSCRegularizer.integral_id_eq_of_measurePreserving_forelMap`,
  `Papers.arxiv_2102_07974.IsSSCRegularizer.setIntegral_Icc_id_eq_of_measurePreserving_forelMap`:
  expected value $\int_{[0, 1]} x\, d\mu = b$ for any $f_{a,b}$-invariant probability measure $\mu$
  on $[0, 1]$ with $\mu(\{0, 1\}) = 0$.
* `IsSSCRegularizer.differentiableAt_psiOf_and_deriv_of_iteratedDeriv_three_neg`:
  twice-differentiability of $\Psi$ on $(0, 1)$ derived automatically from $R \in \mathbf{SSC}$ and
  $\Psi''' < 0$ on $(0, 1)$.
* `IsSSCRegularizer.not_isPeriodicPt_two_of_iteratedDeriv_three_psiOf_neg`,
  `IsSSCRegularizer.tendsto_iterate_forelMap_of_le_neg_two_mul_deriv`,
  `IsSSCRegularizer.tendsto_iterate_forelMap_of_iteratedDeriv_three_psiOf_neg`,
  `IsSSCRegularizer.tendsto_iterate_forelMap_of_abs_deriv_lt_one`,
  `IsSSCRegularizer.exists_minimalPeriod_two_of_neg_two_mul_deriv_lt`,
  `IsSSCRegularizer.tendsto_all_Ioo_iff_mem_Ioc`,
  `IsSSCRegularizer.hyperbolic_and_global_attracting_fixedPt_iff`,
  `Papers.arxiv_2102_07974.shannonReg_boundary_global_attraction`:
  global trajectory convergence to $b$ under $\Psi''' < 0$, the exact global-attraction parameter
  range $a \in (0, -2\Psi'(b)]$, the hyperbolic-plus-global attraction criterion
  $a \in (0, -2\Psi'(b))$, and the period-doubling boundary witness at $a = -2\Psi'(b)$ for
  `shannonReg`.

## Source correspondence

* Section 4 (`\label{ssec:Cesaro}`), Theorem 4.2 (`\label{thm:cesaro}`), equation (8)
  (`\label{eq:Cesaro}`), Corollary 4.3, Corollary 4.4 (`\label{cmmeas}`):
  `IsSSCRegularizer.tendsto_cesaroAverage_forelMap`,
  `IsSSCRegularizer.isCesaroAttracting_forelMap`,
  `IsSSCRegularizer.cesaroAverage_eq_of_isPeriodicPt_forelMap`,
  `IsSSCRegularizer.midpoint_eq_of_isPeriodicPt_two_forelMap`,
  `IsSSCRegularizer.integral_id_eq_of_measurePreserving_forelMap`,
  `IsSSCRegularizer.setIntegral_Icc_id_eq_of_measurePreserving_forelMap`.
* Section 6.1 (`\label{ssec:Nash}`), Theorem 6.2 (`\label{trajconv}`), equations (13)–(14)
  (`\label{diffquo}`, `\label{cont1}`), Corollary 6.3 (`\label{cor:attracting}`):
  `IsSSCRegularizer.not_isPeriodicPt_two_of_iteratedDeriv_three_psiOf_neg`,
  `IsSSCRegularizer.tendsto_iterate_forelMap_of_le_neg_two_mul_deriv`,
  `IsSSCRegularizer.tendsto_iterate_forelMap_of_iteratedDeriv_three_psiOf_neg`,
  `IsSSCRegularizer.tendsto_iterate_forelMap_of_abs_deriv_lt_one`,
  `IsSSCRegularizer.exists_minimalPeriod_two_of_neg_two_mul_deriv_lt`,
  `IsSSCRegularizer.tendsto_all_Ioo_iff_mem_Ioc`,
  `IsSSCRegularizer.hyperbolic_and_global_attracting_fixedPt_iff`,
  `shannonReg_boundary_global_attraction`.

## Formalization notes

See `README.md#formalization-notes` regarding the right-endpoint inclusion $a = -2\Psi'(b)$ in
Corollary 6.3 (`\label{cor:attracting}`): at $a = -2\Psi'(b)$ (where $f'_{a,b}(b) = -1$),
$\Psi''' < 0$ still precludes period-$2$ orbits in $(0, 1)$, so $b$ continues to attract all points
of $(0, 1)$ (`IsSSCRegularizer.tendsto_all_Ioo_iff_mem_Ioc`, witnessed on `shannonReg` at
$b = 1/2, a = 8$ by `shannonReg_boundary_global_attraction`), whereas $(0, -2\Psi'(b))$
characterizes hyperbolic linear stability $|f'_{a,b}(b)| < 1$ combined with global attraction
(`IsSSCRegularizer.hyperbolic_and_global_attracting_fixedPt_iff`).
-/

@[expose] public section

namespace Papers.arxiv_2102_07974

open Set Function Filter Topology MeasureTheory

/-! ### Section 4: Cesàro Attraction of the Nash Equilibrium -/

namespace IsSSCRegularizer

variable {R : ℝ × ℝ → ℝ}

/-- For any steep symmetric convex regularizer $R \in \mathbf{SSC}$, parameters $a > 0$ and
$b \in (0, 1)$, and initial condition $x_0 \in (0, 1)$, the Cesàro time averages
$\frac{1}{n} \sum_{k=0}^{n-1} f_{a,b}^k(x_0)$ converge to the Nash equilibrium $b$ as
$n \to \infty$. -/
theorem tendsto_cesaroAverage_forelMap (hR : IsSSCRegularizer R) {a b x₀ : ℝ}
    (ha : 0 < a) (hb : b ∈ Set.Ioo (0 : ℝ) 1) (hx₀ : x₀ ∈ Set.Ioo (0 : ℝ) 1) :
    Filter.Tendsto (fun n : ℕ ↦ cesaroAverage (forelMap R a b) n x₀) Filter.atTop (nhds b) := by
  obtain ⟨δ, hδ, _, habs⟩ := hR.exists_absorbing_invariant_Icc ha hb
  obtain ⟨N, hN⟩ := habs x₀ hx₀
  have hδ_Ioo : δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hδ.1, by linarith [hδ.2]⟩
  have h1δ_Ioo : 1 - δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hδ.2], by linarith [hδ.1]⟩
  let C : ℝ := max |psiOf R δ - psiOf R x₀| |psiOf R (1 - δ) - psiOf R x₀|
  have hbound : ∀ n ≥ max N 1,
      |cesaroAverage (forelMap R a b) n x₀ - b| ≤ (C / a) / (n : ℝ) := by
    intro n hn
    have hnN : N ≤ n := (le_max_left N 1).trans hn
    have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
    have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have han_pos : 0 < a * (n : ℝ) := mul_pos ha hn_pos
    have hxn_Icc : (forelMap R a b)^[n] x₀ ∈ Set.Icc δ (1 - δ) := hN n hnN
    have hxn_Ioo : (forelMap R a b)^[n] x₀ ∈ Set.Ioo (0 : ℝ) 1 :=
      hR.iterate_forelMap_mem_Ioo a b hx₀ n
    have hpsi_le : psiOf R ((forelMap R a b)^[n] x₀) ≤ psiOf R δ :=
      hR.strictAntiOn_psiOf.antitoneOn hδ_Ioo hxn_Ioo hxn_Icc.1
    have hpsi_ge : psiOf R (1 - δ) ≤ psiOf R ((forelMap R a b)^[n] x₀) :=
      hR.strictAntiOn_psiOf.antitoneOn hxn_Ioo h1δ_Ioo hxn_Icc.2
    have hiter := hR.psiOf_iterate_forelMap a b hx₀ n
    have hces := cesaroAverage_sub_const (forelMap R a b) hn0 x₀ b
    have hprod :
        a * (n : ℝ) * (cesaroAverage (forelMap R a b) n x₀ - b) =
          psiOf R ((forelMap R a b)^[n] x₀) - psiOf R x₀ := by
      rw [hces, hiter]
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      field_simp [hn_ne]
      ring
    have habs_prod : |a * (n : ℝ) * (cesaroAverage (forelMap R a b) n x₀ - b)| ≤ C := by
      rw [hprod, abs_le]
      have h1 : -(psiOf R (1 - δ) - psiOf R x₀) ≤ |psiOf R (1 - δ) - psiOf R x₀| :=
        neg_le_abs _
      have h2 : |psiOf R (1 - δ) - psiOf R x₀| ≤ C := le_max_right _ _
      have h3 : psiOf R δ - psiOf R x₀ ≤ |psiOf R δ - psiOf R x₀| := le_abs_self _
      have h4 : |psiOf R δ - psiOf R x₀| ≤ C := le_max_left _ _
      exact ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos han_pos] at habs_prod
    have hdiv := (le_div_iff₀' han_pos).mpr habs_prod
    rwa [div_div]
  have hlim0 : Filter.Tendsto (fun n : ℕ ↦ (C / a) / (n : ℝ)) Filter.atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := C / a)).mul
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hlim_sub :
      Filter.Tendsto (fun n : ℕ ↦ cesaroAverage (forelMap R a b) n x₀ - b)
        Filter.atTop (nhds 0) :=
    squeeze_zero_norm'
      (Filter.eventually_atTop.mpr
        ⟨max N 1, fun n hn ↦ by simpa [Real.norm_eq_abs] using hbound n hn⟩)
      hlim0
  simpa using hlim_sub.add (tendsto_const_nhds (x := b))

/-- For any $R \in \mathbf{SSC}$, $a > 0$, and $b \in (0, 1)$, the Nash equilibrium $b$ is
Cesàro attracting for $f_{a,b}$. -/
theorem isCesaroAttracting_forelMap (hR : IsSSCRegularizer R) {a b : ℝ}
    (ha : 0 < a) (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
    IsCesaroAttracting (forelMap R a b) b :=
  isCesaroAttracting_of_Ioo hb fun _ hx ↦ hR.tendsto_cesaroAverage_forelMap ha hb hx

/-- The center of mass $\frac{1}{m} \sum_{k=0}^{m-1} f_{a,b}^k(x_0)$ of any $m$-periodic orbit
($m \ge 1$) of $f_{a,b}$ in $(0, 1)$ is equal to the Nash equilibrium $b$. -/
theorem cesaroAverage_eq_of_isPeriodicPt_forelMap (hR : IsSSCRegularizer R) {a b x₀ : ℝ} {m : ℕ}
    (ha : 0 < a) (hb : b ∈ Set.Ioo (0 : ℝ) 1) (hm : 1 ≤ m)
    (hx₀ : x₀ ∈ Set.Ioo (0 : ℝ) 1) (hper : Function.IsPeriodicPt (forelMap R a b) m x₀) :
    cesaroAverage (forelMap R a b) m x₀ = b :=
  cesaroAverage_eq_of_isPeriodicPt hm hper (hR.tendsto_cesaroAverage_forelMap ha hb hx₀)

/-- The midpoint $\frac{x_0 + f_{a,b}(x_0)}{2}$ of any period-$2$ point $x_0 \in (0, 1)$ of
$f_{a,b}$ is equal to the Nash equilibrium $b$. -/
theorem midpoint_eq_of_isPeriodicPt_two_forelMap (hR : IsSSCRegularizer R) {a b x₀ : ℝ}
    (ha : 0 < a) (hb : b ∈ Set.Ioo (0 : ℝ) 1)
    (hx₀ : x₀ ∈ Set.Ioo (0 : ℝ) 1) (hper : Function.IsPeriodicPt (forelMap R a b) 2 x₀) :
    (x₀ + forelMap R a b x₀) / 2 = b :=
  midpoint_eq_of_isPeriodicPt_two hper (hR.tendsto_cesaroAverage_forelMap ha hb hx₀)

/-- For every probability measure $\mu$ on $\mathbb{R}$ supported on $[0, 1]$ with
$\mu(\{0, 1\}) = 0$ that is invariant under $f_{a,b}$, the expected value $\int x\, d\mu$ equals
the Nash equilibrium $b$. -/
theorem integral_id_eq_of_measurePreserving_forelMap (hR : IsSSCRegularizer R) {a b : ℝ}
    (ha : 0 < a) (hb : b ∈ Set.Ioo (0 : ℝ) 1)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving (forelMap R a b) μ μ)
    (hsupp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (h01 : μ ({0, 1} : Set ℝ) = 0) :
    ∫ x, x ∂μ = b := by
  have hIoo_compl : (Set.Ioo (0 : ℝ) 1)ᶜ ⊆ (Set.Icc (0 : ℝ) 1)ᶜ ∪ ({0, 1} : Set ℝ) := by
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_Ioo, Set.mem_union, Set.mem_Icc, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx ⊢
    by_cases hx0 : x < 0
    · left; intro h; linarith [h.1]
    · by_cases hx0_eq : x = 0
      · right; left; exact hx0_eq
      · have hx_pos : 0 < x := lt_of_le_of_ne (not_lt.mp hx0) (Ne.symm hx0_eq)
        have hx_ge1 : 1 ≤ x := not_lt.mp fun h1 ↦ hx ⟨hx_pos, h1⟩
        rcases eq_or_lt_of_le hx_ge1 with rfl | hx_gt1
        · right; right; rfl
        · left; intro h; linarith [h.2]
  have hIoo_null : μ (Set.Ioo (0 : ℝ) 1)ᶜ = 0 :=
    measure_mono_null hIoo_compl (measure_union_null hsupp h01)
  have hae_Ioo : ∀ᵐ x ∂μ, x ∈ Set.Ioo (0 : ℝ) 1 := ae_iff.mpr hIoo_null
  have hint_iter : ∀ k : ℕ, Integrable (fun x : ℝ ↦ (forelMap R a b)^[k] x) μ := by
    intro k
    have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ (forelMap R a b)^[k] x) μ :=
      ((hR.continuous_forelMap a b).iterate k).aestronglyMeasurable
    refine Integrable.of_bound hmeas 1 ?_
    filter_upwards [hae_Ioo] with x hx
    have hxk := hR.iterate_forelMap_mem_Ioo a b hx k
    rw [Real.norm_eq_abs, abs_of_pos hxk.1]
    exact hxk.2.le
  have hint_eq_id : ∀ k : ℕ, ∫ x, (forelMap R a b)^[k] x ∂μ = ∫ x, x ∂μ := by
    intro k
    have hmap : Measure.map ((forelMap R a b)^[k]) μ = μ := (hmp.iterate k).map_eq
    have haemeas : AEMeasurable ((forelMap R a b)^[k]) μ :=
      ((hR.continuous_forelMap a b).iterate k).aemeasurable
    have hcomp :=
      integral_map haemeas
        (continuous_id.aestronglyMeasurable (μ := Measure.map ((forelMap R a b)^[k]) μ))
    simpa [hmap] using hcomp.symm
  have hsum_int : ∀ m : ℕ,
      Continuous (fun x : ℝ ↦ ∑ k ∈ Finset.range m, (forelMap R a b)^[k] x) ∧
      Integrable (fun x : ℝ ↦ ∑ k ∈ Finset.range m, (forelMap R a b)^[k] x) μ ∧
      (∫ x, (∑ k ∈ Finset.range m, (forelMap R a b)^[k] x) ∂μ = (m : ℝ) * ∫ x, x ∂μ) := by
    intro m
    induction m with
    | zero =>
      simp [continuous_const]
    | succ m ih =>
      simp only [Finset.sum_range_succ]
      refine ⟨ih.1.add ((hR.continuous_forelMap a b).iterate m), ih.2.1.add (hint_iter m), ?_⟩
      rw [integral_add ih.2.1 (hint_iter m), ih.2.2, hint_eq_id m, Nat.cast_add, Nat.cast_one]
      ring
  have hint_cesaro : ∀ n : ℕ,
      ∫ x, cesaroAverage (forelMap R a b) (n + 1) x ∂μ = ∫ x, x ∂μ := by
    intro n
    simp only [cesaroAverage_def]
    rw [integral_div, (hsum_int (n + 1)).2.2]
    have hn_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    exact mul_div_cancel_left₀ (∫ x, x ∂μ) hn_ne
  have hmeas_cesaro : ∀ n : ℕ,
      AEStronglyMeasurable (fun x : ℝ ↦ cesaroAverage (forelMap R a b) (n + 1) x) μ := by
    intro n
    have hcont : Continuous (fun x : ℝ ↦ cesaroAverage (forelMap R a b) (n + 1) x) := by
      simp only [cesaroAverage_def]
      exact ((hsum_int (n + 1)).1).div_const _
    exact hcont.aestronglyMeasurable
  have hbound_cesaro : ∀ n : ℕ, ∀ᵐ x ∂μ,
      ‖cesaroAverage (forelMap R a b) (n + 1) x‖ ≤ (1 : ℝ) := by
    intro n
    filter_upwards [hae_Ioo] with x hx
    simp only [cesaroAverage_def, Real.norm_eq_abs]
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range (n + 1), (forelMap R a b)^[k] x :=
      Finset.sum_nonneg fun k _ ↦ (hR.iterate_forelMap_mem_Ioo a b hx k).1.le
    have hsum_le : ∑ k ∈ Finset.range (n + 1), (forelMap R a b)^[k] x ≤ ((n + 1 : ℕ) : ℝ) := by
      calc
        ∑ k ∈ Finset.range (n + 1), (forelMap R a b)^[k] x
          ≤ ∑ _k ∈ Finset.range (n + 1), (1 : ℝ) :=
            Finset.sum_le_sum fun k _ ↦ (hR.iterate_forelMap_mem_Ioo a b hx k).2.le
        _ = ((n + 1 : ℕ) : ℝ) := by simp
    rw [abs_of_nonneg (div_nonneg hsum_nonneg hn_pos.le)]
    exact (div_le_one hn_pos).mpr hsum_le
  have hlim_ae : ∀ᵐ x ∂μ,
      Filter.Tendsto (fun n : ℕ ↦ cesaroAverage (forelMap R a b) (n + 1) x)
        Filter.atTop (nhds b) := by
    filter_upwards [hae_Ioo] with x hx
    exact (tendsto_add_atTop_iff_nat 1).mpr (hR.tendsto_cesaroAverage_forelMap ha hb hx)
  have htend_int :
      Filter.Tendsto (fun n : ℕ ↦ ∫ x, cesaroAverage (forelMap R a b) (n + 1) x ∂μ)
        Filter.atTop (nhds (∫ _x, b ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      hmeas_cesaro (integrable_const (1 : ℝ)) hbound_cesaro hlim_ae
  have hint_b : (∫ _x, b ∂μ) = b := by
    simp [integral_const, Measure.real]
  rw [hint_b] at htend_int
  have hconst_seq :
      (fun n : ℕ ↦ ∫ x, cesaroAverage (forelMap R a b) (n + 1) x ∂μ) =
        fun _ : ℕ ↦ ∫ x, x ∂μ :=
    funext hint_cesaro
  rw [hconst_seq] at htend_int
  exact tendsto_nhds_unique tendsto_const_nhds htend_int

/-- Set-integral form of `integral_id_eq_of_measurePreserving_forelMap` over $[0, 1]$: for every
$f_{a,b}$-invariant probability measure $\mu$ supported on $[0, 1]$ with $\mu(\{0, 1\}) = 0$,
$\int_{[0, 1]} x\, d\mu = b$. -/
theorem setIntegral_Icc_id_eq_of_measurePreserving_forelMap (hR : IsSSCRegularizer R) {a b : ℝ}
    (ha : 0 < a) (hb : b ∈ Set.Ioo (0 : ℝ) 1)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving (forelMap R a b) μ μ)
    (hsupp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (h01 : μ ({0, 1} : Set ℝ) = 0) :
    ∫ x in Set.Icc (0 : ℝ) 1, x ∂μ = b := by
  have hrestrict : μ.restrict (Set.Icc (0 : ℝ) 1) = μ :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hsupp)
  rw [hrestrict]
  exact hR.integral_id_eq_of_measurePreserving_forelMap ha hb μ hmp hsupp h01

/-! ### Section 6.1: Asymptotic Stability of Nash Equilibria -/

/-- Under $R \in \mathbf{SSC}$ and $\Psi'''(z) < 0$ for all $z \in (0, 1)$, both $\Psi$ and
$\Psi'$ are automatically differentiable at every $z \in (0, 1)$ (without needing an extra
$\mathcal{C}^3$ continuity hypothesis on $\Psi'''$). -/
theorem differentiableAt_psiOf_and_deriv_of_iteratedDeriv_three_neg (hR : IsSSCRegularizer R)
    (hneg3 : ∀ z ∈ Set.Ioo (0 : ℝ) 1, iteratedDeriv 3 (psiOf R) z < 0) :
    ∀ z ∈ Set.Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ (psiOf R) z ∧ DifferentiableAt ℝ (deriv (psiOf R)) z := by
  let g₁ := deriv (psiOf R)
  let g₂ := deriv g₁
  have hg₁_cont : ContinuousOn g₁ (Set.Ioo 0 1) := by
    have hcont2 : ContinuousOn (iteratedDerivWithin 2 (auxReg R) (Set.Ioo 0 1)) (Set.Ioo 0 1) :=
      hR.contDiffOn_auxReg.continuousOn_iteratedDerivWithin le_rfl isOpen_Ioo.uniqueDiffOn
    refine (hcont2.neg).congr fun x hx ↦ ?_
    simp only [g₁, Pi.neg_apply, IsSSCRegularizer.deriv_psiOf,
      iteratedDerivWithin_of_isOpen isOpen_Ioo hx]
  have hg₂_deriv_neg : ∀ z ∈ Set.Ioo (0 : ℝ) 1, deriv g₂ z < 0 := fun z hz ↦ by
    have h := hneg3 z hz
    simpa only [g₂, g₁, iteratedDeriv_succ, iteratedDeriv_zero] using h
  have hg₂_diff : ∀ z ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ g₂ z := fun z hz ↦
    differentiableAt_of_deriv_ne_zero (hg₂_deriv_neg z hz).ne
  have hg₂_anti : StrictAntiOn g₂ (Set.Ioo 0 1) :=
    strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
      (fun z hz ↦ (hg₂_diff z hz).continuousAt.continuousWithinAt)
      (fun z hz ↦ hg₂_deriv_neg z (interior_subset hz))
  intro z hz
  refine ⟨hR.differentiableAt_psiOf hz, ?_⟩
  by_cases hne : g₂ z ≠ 0
  · exact differentiableAt_of_deriv_ne_zero hne
  · push Not at hne
    have hhas : HasDerivAt g₁ 0 z := by
      rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      have hg₂_cont_z : ContinuousAt g₂ z := (hg₂_diff z hz).continuousAt
      rw [Metric.continuousAt_iff] at hg₂_cont_z
      obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hg₂_cont_z ε hε
      let δ := min δ₀ (min (z / 2) ((1 - z) / 2))
      have hδ_pos : 0 < δ :=
        lt_min hδ₀_pos (lt_min (half_pos hz.1) (half_pos (sub_pos.mpr hz.2)))
      refine ⟨δ, hδ_pos, fun y hy_ne hy_dist ↦ ?_⟩
      have hδ_le0 : δ ≤ δ₀ := min_le_left _ _
      have hδ_lez : δ ≤ z / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have hδ_le1z : δ ≤ (1 - z) / 2 := (min_le_right _ _).trans (min_le_right _ _)
      rw [Real.dist_eq] at hy_dist
      have hy_Ioo : y ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨by linarith [(abs_lt.mp hy_dist).1], by linarith [(abs_lt.mp hy_dist).2]⟩
      have hy_ne' : y ≠ z := hy_ne
      rw [slope_def_field, Real.dist_eq, sub_zero]
      rcases lt_or_gt_of_ne hy_ne' with hlt | hgt
      · have hsub_Icc : Set.Icc y z ⊆ Set.Ioo (0 : ℝ) 1 :=
          fun w hw ↦ ⟨lt_of_lt_of_le hy_Ioo.1 hw.1, lt_of_le_of_lt hw.2 hz.2⟩
        have hdiff_Ioo : DifferentiableOn ℝ g₁ (Set.Ioo y z) := fun w hw ↦ by
          have hw_Ioo : w ∈ Set.Ioo (0 : ℝ) 1 := hsub_Icc ⟨hw.1.le, hw.2.le⟩
          have hw_pos : 0 < g₂ w := by
            rw [← hne]; exact hg₂_anti hw_Ioo hz hw.2
          exact (differentiableAt_of_deriv_ne_zero hw_pos.ne').differentiableWithinAt
        obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope g₁ hlt
          (hg₁_cont.mono hsub_Icc) hdiff_Ioo
        have hquot_eq : (g₁ y - g₁ z) / (y - z) = (g₁ z - g₁ y) / (z - y) := by
          have h1 : y - z ≠ 0 := sub_ne_zero.mpr hlt.ne
          have h2 : z - y ≠ 0 := sub_ne_zero.mpr hlt.ne'
          field_simp [h1, h2]; ring
        rw [hquot_eq, ← hc_eq]
        have hc_dist : dist c z < δ₀ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hc_mem.2)]
          have : z - y < δ := by linarith [(abs_lt.mp hy_dist).1]
          linarith [hc_mem.1]
        have hres := hδ₀ hc_dist
        rwa [Real.dist_eq, hne, sub_zero] at hres
      · have hsub_Icc : Set.Icc z y ⊆ Set.Ioo (0 : ℝ) 1 :=
          fun w hw ↦ ⟨lt_of_lt_of_le hz.1 hw.1, lt_of_le_of_lt hw.2 hy_Ioo.2⟩
        have hdiff_Ioo : DifferentiableOn ℝ g₁ (Set.Ioo z y) := fun w hw ↦ by
          have hw_Ioo : w ∈ Set.Ioo (0 : ℝ) 1 := hsub_Icc ⟨hw.1.le, hw.2.le⟩
          have hw_neg : g₂ w < 0 := by
            rw [← hne]; exact hg₂_anti hz hw_Ioo hw.1
          exact (differentiableAt_of_deriv_ne_zero hw_neg.ne).differentiableWithinAt
        obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope g₁ hgt
          (hg₁_cont.mono hsub_Icc) hdiff_Ioo
        rw [← hc_eq]
        have hc_dist : dist c z < δ₀ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc_mem.1)]
          have : y - z < δ := by linarith [(abs_lt.mp hy_dist).2]
          linarith [hc_mem.2]
        have hres := hδ₀ hc_dist
        rwa [Real.dist_eq, hne, sub_zero] at hres
    exact hhas.differentiableAt

/-- If $R \in \mathbf{SSC}$, $\Psi''' < 0$ on $(0, 1)$, and $0 < a \le -2\Psi'(b)$, then
$f_{a,b}$ has no periodic points of minimal period $2$ in $(0, 1)$: for any $x_0 \in (0, 1)$,
$f_{a,b}^2(x_0) = x_0 \iff x_0 = b$. -/
theorem not_isPeriodicPt_two_of_iteratedDeriv_three_psiOf_neg (hR : IsSSCRegularizer R)
    {a b x₀ : ℝ} (ha : 0 < a) (hb : b ∈ Set.Ioo (0 : ℝ) 1)
    (hneg3 : ∀ z ∈ Set.Ioo (0 : ℝ) 1, iteratedDeriv 3 (psiOf R) z < 0)
    (ha_le : a ≤ -2 * deriv (psiOf R) b) (hx₀ : x₀ ∈ Set.Ioo (0 : ℝ) 1) :
    (forelMap R a b)^[2] x₀ = x₀ ↔ x₀ = b := by
  have h2 := hR.differentiableAt_psiOf_and_deriv_of_iteratedDeriv_three_neg hneg3
  refine ⟨fun hper ↦ ?_, fun h ↦ ?_⟩
  · by_contra hne
    let x₁ : ℝ := forelMap R a b x₀
    have hx₁ : x₁ ∈ Set.Ioo (0 : ℝ) 1 := hR.forelMap_mem_Ioo a b hx₀
    have hx₁_ne : x₁ ≠ x₀ := fun heq ↦ hne ((hR.forelMap_eq_self_iff ha hx₀).mp heq)
    have hmid : (x₀ + x₁) / 2 = b :=
      hR.midpoint_eq_of_isPeriodicPt_two_forelMap ha hb hx₀ hper
    have hpsi : psiOf R x₁ = psiOf R x₀ + a * (x₀ - b) :=
      hR.psiOf_forelMap a b hx₀
    have hxb : x₀ - b = -(x₁ - x₀) / 2 := by linarith
    have hdiff : psiOf R x₁ - psiOf R x₀ = (-a / 2) * (x₁ - x₀) := by
      rw [hpsi, hxb]; ring
    have hquot : (psiOf R x₁ - psiOf R x₀) / (x₁ - x₀) = -a / 2 := by
      rw [hdiff, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hx₁_ne)]
    have hlt := lt_deriv_midpoint_of_iteratedDeriv_three_neg_Ioo h2 hneg3 hx₁ hx₀ hx₁_ne
    have hmid' : (x₁ + x₀) / 2 = b := by linarith
    rw [hquot, hmid'] at hlt
    linarith
  · subst h
    change forelMap R a x₀ (forelMap R a x₀ x₀) = x₀
    rw [hR.forelMap_self a hx₀, hR.forelMap_self a hx₀]

/-- Global trajectory convergence to the Nash equilibrium under $\Psi''' < 0$ for
$a \in (0, -2\Psi'(b)]$: if $R \in \mathbf{SSC}$, $\Psi''' < 0$ on $(0, 1)$, and
$a \in (0, -2\Psi'(b)]$, then for every initial condition $x_0 \in (0, 1)$,
$f_{a,b}^n(x_0) \to b$ as $n \to \infty$. -/
theorem tendsto_iterate_forelMap_of_le_neg_two_mul_deriv (hR : IsSSCRegularizer R)
    {a b x₀ : ℝ} (hb : b ∈ Set.Ioo (0 : ℝ) 1)
    (hneg3 : ∀ z ∈ Set.Ioo (0 : ℝ) 1, iteratedDeriv 3 (psiOf R) z < 0)
    (ha : a ∈ Set.Ioc 0 (-2 * deriv (psiOf R) b)) (hx₀ : x₀ ∈ Set.Ioo (0 : ℝ) 1) :
    Filter.Tendsto (fun n : ℕ ↦ (forelMap R a b)^[n] x₀) Filter.atTop (nhds b) := by
  obtain ⟨δ, hδ, hmaps, habs⟩ := hR.exists_absorbing_invariant_Icc ha.1 hb
  obtain ⟨N, hN⟩ := habs x₀ hx₀
  have hδ_le : δ ≤ 1 - δ := by linarith [hδ.2]
  have hIcc_sub : Set.Icc δ (1 - δ) ⊆ Set.Ioo (0 : ℝ) 1 :=
    fun z hz ↦ ⟨lt_of_lt_of_le hδ.1 hz.1, lt_of_le_of_lt hz.2 (by linarith [hδ.1])⟩
  have hfix2 :
      Function.fixedPoints ((forelMap R a b)^[2]) ∩ Set.Icc δ (1 - δ) =
        Function.fixedPoints (forelMap R a b) ∩ Set.Icc δ (1 - δ) := by
    ext z
    simp only [Set.mem_inter_iff, Function.mem_fixedPoints, Function.IsFixedPt]
    refine ⟨fun ⟨hz2, hz⟩ ↦ ⟨?_, hz⟩, fun ⟨hz1, hz⟩ ↦ ⟨?_, hz⟩⟩
    · have hzb := (hR.not_isPeriodicPt_two_of_iteratedDeriv_three_psiOf_neg
        ha.1 hb hneg3 ha.2 (hIcc_sub hz)).mp hz2
      exact (hR.forelMap_eq_self_iff ha.1 (hIcc_sub hz)).mpr hzb
    · change forelMap R a b (forelMap R a b z) = z
      rw [hz1, hz1]
  let y : ℝ := (forelMap R a b)^[N] x₀
  have hy : y ∈ Set.Icc δ (1 - δ) := hN N le_rfl
  obtain ⟨c, ⟨hc_fix, hc_mem⟩, hc_tend⟩ :=
    tendsto_fixedPt_of_fixedPoints_sq_eq hδ_le
      (hR.continuous_forelMap a b).continuousOn hmaps hfix2 hy
  have hcb : c = b := (hR.forelMap_eq_self_iff ha.1 (hIcc_sub hc_mem)).mp hc_fix
  rw [hcb] at hc_tend
  have heq : (fun n : ℕ ↦ (forelMap R a b)^[n] y) = fun n : ℕ ↦ (forelMap R a b)^[n + N] x₀ :=
    funext fun n ↦ (Function.iterate_add_apply (forelMap R a b) n N x₀).symm
  rw [heq] at hc_tend
  exact (tendsto_add_atTop_iff_nat N).mp hc_tend

/-- Global trajectory convergence to an attracting Nash equilibrium under $\Psi''' < 0$ for
$a \in (0, -2\Psi'(b))$ (Theorem 6.2). -/
theorem tendsto_iterate_forelMap_of_iteratedDeriv_three_psiOf_neg (hR : IsSSCRegularizer R)
    {a b x₀ : ℝ} (hb : b ∈ Set.Ioo (0 : ℝ) 1)
    (hneg3 : ∀ z ∈ Set.Ioo (0 : ℝ) 1, iteratedDeriv 3 (psiOf R) z < 0)
    (ha : a ∈ Set.Ioo 0 (-2 * deriv (psiOf R) b)) (hx₀ : x₀ ∈ Set.Ioo (0 : ℝ) 1) :
    Filter.Tendsto (fun n : ℕ ↦ (forelMap R a b)^[n] x₀) Filter.atTop (nhds b) :=
  hR.tendsto_iterate_forelMap_of_le_neg_two_mul_deriv hb hneg3 (Set.Ioo_subset_Ioc_self ha) hx₀

/-- Global trajectory convergence to a linearly attracting Nash equilibrium ($|f_{a,b}'(b)| < 1$)
under $\Psi''' < 0$ (Theorem 6.2). -/
theorem tendsto_iterate_forelMap_of_abs_deriv_lt_one (hR : IsSSCRegularizer R)
    {a b x₀ : ℝ} (hb : b ∈ Set.Ioo (0 : ℝ) 1)
    (hneg3 : ∀ z ∈ Set.Ioo (0 : ℝ) 1, iteratedDeriv 3 (psiOf R) z < 0)
    (hderiv : |deriv (forelMap R a b) b| < 1) (hx₀ : x₀ ∈ Set.Ioo (0 : ℝ) 1) :
    Filter.Tendsto (fun n : ℕ ↦ (forelMap R a b)^[n] x₀) Filter.atTop (nhds b) :=
  hR.tendsto_iterate_forelMap_of_iteratedDeriv_three_psiOf_neg hb hneg3
    ((hR.abs_deriv_forelMap_self_lt_one_iff hb).mp hderiv) hx₀

/-- For any $R \in \mathbf{SSC}$, $b \in (0, 1)$, and $a > -2\Psi'(b)$, there exists an interior
point $x_0 \in (0, b)$ of minimal period $2$ under $f_{a,b}$, and its trajectory does not converge
to $b$. -/
theorem exists_minimalPeriod_two_of_neg_two_mul_deriv_lt (hR : IsSSCRegularizer R)
    {a b : ℝ} (hb : b ∈ Set.Ioo (0 : ℝ) 1) (ha : -2 * deriv (psiOf R) b < a) :
    ∃ x₀ ∈ Set.Ioo (0 : ℝ) b,
      Function.minimalPeriod (forelMap R a b) x₀ = 2 ∧
      ¬ Filter.Tendsto (fun n : ℕ ↦ (forelMap R a b)^[n] x₀) Filter.atTop (nhds b) := by
  have hpsi_neg : deriv (psiOf R) b < 0 := hR.deriv_psiOf_neg hb
  have ha_pos : 0 < a := by linarith
  let f : ℝ → ℝ := forelMap R a b
  let d : ℝ := (deriv (psiOf R) b + a) / deriv (psiOf R) b
  have hfb : f b = b := hR.forelMap_self a hb
  have hdf : HasDerivAt f d b := by
    simpa [f, d, hfb] using hR.hasDerivAt_forelMap a b hb
  have hd_lt : d < -1 := by
    dsimp [d]
    have hnum : -deriv (psiOf R) b < deriv (psiOf R) b + a := by linarith
    have hdiv := (div_lt_div_right_of_neg hpsi_neg).mpr hnum
    rwa [neg_div_self hpsi_neg.ne] at hdiv
  have hd2_gt : 1 < d * d := by nlinarith
  have hdf2 : HasDerivAt (f^[2]) (d * d) b := by
    have hcomp : HasDerivAt (fun x : ℝ ↦ f (f x)) (d * d) b := by
      have h1 : HasDerivAt f d (f b) := hfb.symm ▸ hdf
      exact h1.comp b hdf
    exact hcomp
  have hf2b : (f^[2]) b = b := by
    change f (f b) = b
    rw [hfb, hfb]
  obtain ⟨η, hη, hleft, _⟩ := exists_repelling_nhds_of_one_lt_deriv hf2b hdf2 hd2_gt
  let z₁ : ℝ := max (b / 2) (b - η / 2)
  have hz₁_pos : 0 < z₁ := lt_of_lt_of_le (half_pos hb.1) (le_max_left _ _)
  have hz₁_lt_b : z₁ < b := max_lt (half_lt_self hb.1) (by linarith)
  have hz₁_gt : b - η < z₁ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hf2_z₁ : (f^[2]) z₁ < z₁ := hleft z₁ ⟨hz₁_gt, hz₁_lt_b⟩
  have hf_cont0 : ContinuousAt f 0 := (hR.continuous_forelMap a b).continuousAt
  have hf0 : f 0 = 0 := forelMap_zero R a b
  have hev0 : ∀ᶠ x : ℝ in nhds (0 : ℝ), f x < b :=
    hf_cont0.eventually (isOpen_Iio.mem_nhds (hf0.symm ▸ hb.1))
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.eventually_nhds_iff.mp hev0
  let z₀ : ℝ := min (z₁ / 2) (r / 2)
  have hz₀_pos : 0 < z₀ := lt_min (half_pos hz₁_pos) (half_pos hr_pos)
  have hz₀_lt_z₁ : z₀ < z₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hz₁_pos)
  have hz₀_lt_b : z₀ < b := hz₀_lt_z₁.trans hz₁_lt_b
  have hz₀_Ioo : z₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hz₀_pos, hz₀_lt_b.trans hb.2⟩
  have hfz₀_lt_b : f z₀ < b := by
    refine hr_ball ?_
    rw [Real.dist_eq, sub_zero, abs_of_pos hz₀_pos]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr_pos)
  have hz₀_lt_fz₀ : z₀ < f z₀ := (hR.lt_forelMap_iff ha_pos hz₀_Ioo).mpr hz₀_lt_b
  have hfz₀_Ioo : f z₀ ∈ Set.Ioo (0 : ℝ) 1 := hR.forelMap_mem_Ioo a b hz₀_Ioo
  have hfz₀_lt_f2z₀ : f z₀ < (f^[2]) z₀ :=
    (hR.lt_forelMap_iff ha_pos hfz₀_Ioo).mpr hfz₀_lt_b
  have hz₀_lt_f2z₀ : z₀ < (f^[2]) z₀ := hz₀_lt_fz₀.trans hfz₀_lt_f2z₀
  have hcont_diff : ContinuousOn (fun x : ℝ ↦ (f^[2]) x - x) (Set.Icc z₀ z₁) :=
    (((hR.continuous_forelMap a b).iterate 2).sub continuous_id).continuousOn
  have h0_mem : (0 : ℝ) ∈ Set.Icc ((f^[2]) z₁ - z₁) ((f^[2]) z₀ - z₀) :=
    ⟨by linarith, by linarith⟩
  obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ :=
    intermediate_value_Icc' hz₀_lt_z₁.le hcont_diff h0_mem
  have hx₀_Ioo_b : x₀ ∈ Set.Ioo (0 : ℝ) b :=
    ⟨lt_of_lt_of_le hz₀_pos hx₀_mem.1, lt_of_le_of_lt hx₀_mem.2 hz₁_lt_b⟩
  have hx₀_Ioo : x₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx₀_Ioo_b.1, hx₀_Ioo_b.2.trans hb.2⟩
  have hper2 : Function.IsPeriodicPt f 2 x₀ := sub_eq_zero.mp hx₀_eq
  have hnot_fix : ¬ Function.IsFixedPt f x₀ := by
    intro hfix
    have hxb : x₀ = b := (hR.forelMap_eq_self_iff ha_pos hx₀_Ioo).mp hfix
    exact hx₀_Ioo_b.2.ne hxb
  have hmp2 : Function.minimalPeriod f x₀ = 2 := by
    have hle : Function.minimalPeriod f x₀ ≤ 2 := hper2.minimalPeriod_le (by omega)
    have hpos : 0 < Function.minimalPeriod f x₀ := hper2.minimalPeriod_pos (by omega)
    have hne1 : Function.minimalPeriod f x₀ ≠ 1 :=
      mt Function.minimalPeriod_eq_one_iff_isFixedPt.mp hnot_fix
    omega
  refine ⟨x₀, hx₀_Ioo_b, hmp2, fun htend ↦ ?_⟩
  have hmul : Filter.Tendsto (fun k : ℕ ↦ 2 * k) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.mul_le_mul_left 2 h)
      fun N ↦ ⟨N, by omega⟩
  have hsubseq : Filter.Tendsto (fun k : ℕ ↦ f^[2 * k] x₀) Filter.atTop (nhds b) :=
    htend.comp hmul
  have hconst : (fun k : ℕ ↦ f^[2 * k] x₀) = fun _ : ℕ ↦ x₀ :=
    funext fun k ↦ (hper2.mul_const k).eq
  rw [hconst] at hsubseq
  exact hx₀_Ioo_b.2.ne (tendsto_nhds_unique tendsto_const_nhds hsubseq)

/-- **Sharp global-attraction characterization (repaired Corollary 6.3)**: for $R \in \mathbf{SSC}$
with $\Psi''' < 0$ on $(0, 1)$, $b \in (0, 1)$, and arbitrary $a \in \mathbb{R}$, all trajectories
starting in $(0, 1)$ converge to the Nash equilibrium $b$ if and only if $a \in (0, -2\Psi'(b)]$. -/
theorem tendsto_all_Ioo_iff_mem_Ioc (hR : IsSSCRegularizer R)
    {a b : ℝ} (hb : b ∈ Set.Ioo (0 : ℝ) 1)
    (hneg3 : ∀ z ∈ Set.Ioo (0 : ℝ) 1, iteratedDeriv 3 (psiOf R) z < 0) :
    (∀ x ∈ Set.Ioo (0 : ℝ) 1,
      Filter.Tendsto (fun n : ℕ ↦ (forelMap R a b)^[n] x) Filter.atTop (nhds b)) ↔
    a ∈ Set.Ioc 0 (-2 * deriv (psiOf R) b) := by
  refine ⟨fun hall ↦ ?_, fun ha_mem x hx ↦
    hR.tendsto_iterate_forelMap_of_le_neg_two_mul_deriv hb hneg3 ha_mem hx⟩
  have ha_pos : 0 < a := by
    by_contra! ha_nonpos
    let x₀ : ℝ := b / 2
    have hx₀_Ioo : x₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨half_pos hb.1, (half_lt_self hb.1).trans hb.2⟩
    have hx₀_lt_b : x₀ < b := half_lt_self hb.1
    have hstep_le : ∀ z ∈ Set.Ioo (0 : ℝ) b, forelMap R a b z ≤ z := by
      intro z hz
      have hz_Ioo : z ∈ Set.Ioo (0 : ℝ) 1 := ⟨hz.1, hz.2.trans hb.2⟩
      rw [forelMap_of_mem_Ioo R a b hz_Ioo]
      have harg_ge : psiOf R z ≤ psiOf R z + a * (z - b) := by
        have hzb : z - b < 0 := sub_neg.mpr hz.2
        have : 0 ≤ a * (z - b) := mul_nonneg_of_nonpos_of_nonpos ha_nonpos hzb.le
        linarith
      calc
        psiInv R (psiOf R z + a * (z - b)) ≤ psiInv R (psiOf R z) :=
          hR.strictAnti_psiInv.antitone harg_ge
        _ = z := hR.psiInv_psiOf hz_Ioo
    have hiter_le : ∀ n : ℕ, (forelMap R a b)^[n] x₀ ∈ Set.Ioo (0 : ℝ) 1 ∧
        (forelMap R a b)^[n] x₀ ≤ x₀ := by
      intro n
      induction n with
      | zero => exact ⟨hx₀_Ioo, le_rfl⟩
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        have hzn_b : (forelMap R a b)^[n] x₀ ∈ Set.Ioo (0 : ℝ) b :=
          ⟨ih.1.1, ih.2.trans_lt hx₀_lt_b⟩
        exact ⟨hR.forelMap_mem_Ioo a b ih.1, (hstep_le _ hzn_b).trans ih.2⟩
    have hlim_le : b ≤ x₀ :=
      le_of_tendsto (hall x₀ hx₀_Ioo) (Filter.Eventually.of_forall fun n ↦ (hiter_le n).2)
    linarith
  refine ⟨ha_pos, ?_⟩
  by_contra! hgt
  obtain ⟨x₀, hx₀, _, hnot⟩ := hR.exists_minimalPeriod_two_of_neg_two_mul_deriv_lt hb hgt
  exact hnot (hall x₀ ⟨hx₀.1, hx₀.2.trans hb.2⟩)

/-- **Hyperbolic linear stability plus global attraction**: for $R \in \mathbf{SSC}$ with
$\Psi''' < 0$ on $(0, 1)$, the Nash equilibrium $b \in (0, 1)$ is hyperbolically attracting
($|f_{a,b}'(b)| < 1$) and globally attracts all points of $(0, 1)$ if and only if
$a \in (0, -2\Psi'(b))$. -/
theorem hyperbolic_and_global_attracting_fixedPt_iff (hR : IsSSCRegularizer R)
    {a b : ℝ} (hb : b ∈ Set.Ioo (0 : ℝ) 1)
    (hneg3 : ∀ z ∈ Set.Ioo (0 : ℝ) 1, iteratedDeriv 3 (psiOf R) z < 0) :
    (|deriv (forelMap R a b) b| < 1 ∧
      ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        Filter.Tendsto (fun n : ℕ ↦ (forelMap R a b)^[n] x) Filter.atTop (nhds b)) ↔
    a ∈ Set.Ioo 0 (-2 * deriv (psiOf R) b) := by
  refine ⟨fun ⟨hderiv, _⟩ ↦ (hR.abs_deriv_forelMap_self_lt_one_iff hb).mp hderiv, fun ha ↦
    ⟨(hR.abs_deriv_forelMap_self_lt_one_iff hb).mpr ha, fun x hx ↦
      hR.tendsto_iterate_forelMap_of_iteratedDeriv_three_psiOf_neg hb hneg3 ha hx⟩⟩

end IsSSCRegularizer

/-- **Boundary witness for Corollary 6.3 (`shannonReg`, $b = 1/2$, $a = 8 = -2\Psi'(1/2)$)**:
for the negative Shannon entropy regularizer at $b = 1/2$ and $a = 8 = -2\Psi'(1/2)$, we have
$a \notin (0, -2\Psi'(1/2))$ and $|f'_{8, 1/2}(1/2)| = 1$, yet every trajectory starting in
$(0, 1)$ still converges to $b = 1/2$. -/
theorem shannonReg_boundary_global_attraction :
    IsSSCRegularizer shannonReg ∧
    (∀ z ∈ Set.Ioo (0 : ℝ) 1, iteratedDeriv 3 (psiOf shannonReg) z < 0) ∧
    (8 : ℝ) = -2 * deriv (psiOf shannonReg) (1 / 2) ∧
    (8 : ℝ) ∉ Set.Ioo 0 (-2 * deriv (psiOf shannonReg) (1 / 2)) ∧
    |deriv (forelMap shannonReg 8 (1 / 2)) (1 / 2)| = 1 ∧
    ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      Filter.Tendsto (fun n : ℕ ↦ (forelMap shannonReg 8 (1 / 2))^[n] x)
        Filter.atTop (nhds (1 / 2)) := by
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hderiv_psi : deriv (psiOf shannonReg) (1 / 2) = -4 := by
    rw [deriv_psiOf_shannonReg hhalf]; norm_num
  have ha_eq : (8 : ℝ) = -2 * deriv (psiOf shannonReg) (1 / 2) := by
    rw [hderiv_psi]; norm_num
  have hnot_mem : (8 : ℝ) ∉ Set.Ioo 0 (-2 * deriv (psiOf shannonReg) (1 / 2)) := by
    rw [← ha_eq]; simp
  have habs_one : |deriv (forelMap shannonReg 8 (1 / 2)) (1 / 2)| = 1 := by
    rw [isSSCRegularizer_shannonReg.deriv_forelMap_self 8 hhalf, hderiv_psi]; norm_num
  refine ⟨isSSCRegularizer_shannonReg, fun _ hz ↦ iteratedDeriv_three_psiOf_shannonReg_neg hz,
    ha_eq, hnot_mem, habs_one, fun x hx ↦ ?_⟩
  exact isSSCRegularizer_shannonReg.tendsto_iterate_forelMap_of_le_neg_two_mul_deriv hhalf
    (fun _ hz ↦ iteratedDeriv_three_psiOf_shannonReg_neg hz)
    ⟨by norm_num, ha_eq.le⟩ hx

end Papers.arxiv_2102_07974
