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

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Papers.arxiv_2102_07974.EntropiesAndRegularity
public import Papers.arxiv_2102_07974.LargeDemandAndSymmetric

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Concrete Counterexamples and Repaired-Hypotheses Witnesses

This module proves the concrete instantiations and counterexamples complementing the
general theorems in `Papers/arxiv_2102_07974/` (`arXiv:2102.07974v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2102_07974.countable_eventually_half_shannonReg`,
  `Papers.arxiv_2102_07974.countable_eventually_half_logBarrierReg`,
  `Papers.arxiv_2102_07974.countable_eventually_half_hctReg`: unconditional countability of the
  preimage set $\{x \in (0, 1) \mid \exists N,\, f_a^N(x) = 1/2\}$ for Shannon, log-barrier, and
  HCT ($q \in (0, 1)$) regularizers without any auxiliary fiber assumption.
* `Papers.arxiv_2102_07974.uncountableFiberReg`,
  `Papers.arxiv_2102_07974.errata_theorem_7_3_uncountable_preimage_half`: concrete
  $\mathcal{C}^2$ regularizer in $\mathbf{SSC}$ with an uncountable preimage of $1/2$ for
  $a = 4 > -2\Psi'(1/2) = 3$ (Theorem 7.3(2)).
* `Papers.arxiv_2102_07974.repellingPeriodTwoReg`,
  `Papers.arxiv_2102_07974.errata_theorem_7_3_repelling_period_two`: polynomial perturbation of
  `logBarrierReg` in $\mathbf{SSC}$ whose every interior point fiber is finite (at most $9$ points),
  yet for $a = 161/10 > -2\Psi'(1/2) = 16$ possesses a repelling symmetric period-$2$ orbit
  $\{\sigma, 1 - \sigma\}$ whose points never hit $1/2$ and do not converge to any attracting
  periodic orbit (Theorem 7.3(2)).

## Source correspondence

* Section 7.2, Theorem 7.3(2) (`\label{trajf}`):
  `countable_eventually_half_shannonReg`, `countable_eventually_half_logBarrierReg`,
  `countable_eventually_half_hctReg`, `errata_theorem_7_3_uncountable_preimage_half`,
  `errata_theorem_7_3_repelling_period_two`.

## Formalization notes

See `README.md#formalization-notes` §4 (Theorem 7.3(2)).
-/

@[expose] public section

namespace Papers.arxiv_2102_07974

open Set Function Filter Topology

/-! ### Unconditional Countability of Eventually-$1/2$ Preimages for Table 1 Regularizers -/

/-- For the negative Shannon entropy regularizer,
$\{x \in (0, 1) \mid \exists N,\, f_a^N(x) = 1/2\}$ is countable for every $a \in \mathbb{R}$. -/
theorem countable_eventually_half_shannonReg (a : ℝ) :
    {x ∈ Set.Ioo (0 : ℝ) 1 |
      ∃ N : ℕ, (symmForelMap shannonReg a)^[N] x = 1 / 2}.Countable :=
  isSSCRegularizer_shannonReg.countable_eventually_half_of_iteratedDeriv_three_psiOf_neg
    (fun _ hz ↦ iteratedDeriv_three_psiOf_shannonReg_neg hz) a

/-- For the log-barrier regularizer, $\{x \in (0, 1) \mid \exists N,\, f_a^N(x) = 1/2\}$ is
countable for every $a \in \mathbb{R}$. -/
theorem countable_eventually_half_logBarrierReg (a : ℝ) :
    {x ∈ Set.Ioo (0 : ℝ) 1 | ∃ N : ℕ, (symmForelMap logBarrierReg a)^[N] x = 1 / 2}.Countable :=
  isSSCRegularizer_logBarrierReg.countable_eventually_half_of_iteratedDeriv_three_psiOf_neg
    (fun _ hz ↦ iteratedDeriv_three_psiOf_logBarrierReg_neg hz) a

/-- For the Havrda–Charvát–Tsallis regularizer with $q \in (0, 1)$,
$\{x \in (0, 1) \mid \exists N,\, f_a^N(x) = 1/2\}$ is countable for every $a \in \mathbb{R}$. -/
theorem countable_eventually_half_hctReg {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (a : ℝ) :
    {x ∈ Set.Ioo (0 : ℝ) 1 |
      ∃ N : ℕ, (symmForelMap (hctReg q) a)^[N] x = 1 / 2}.Countable :=
  (isSSCRegularizer_hctReg
    (Set.Ioo_subset_Ioc_self hq)).countable_eventually_half_of_iteratedDeriv_three_psiOf_neg
    (fun _ hz ↦ iteratedDeriv_three_psiOf_hctReg_neg hq hz) a

/-! ### Counterexample 1 to Theorem 7.3(2): Uncountable Preimage of $1/2$ -/

private noncomputable def GCE (t : ℝ) : ℝ :=
  if t < 1 / 8 then 2 * t ^ 2 + (20 / 3) * (1 / 8 - t) ^ 3 - 40 * (1 / 8 - t) ^ 4 - 5 / 1536
  else if t ≤ 1 / 4 then 2 * t ^ 2 - 5 / 1536
  else 2 * t ^ 2 - 5 / 1536 + (t - 1 / 4) ^ 3 / (1 / 2 - t)

private noncomputable def gCE (t : ℝ) : ℝ :=
  if t < 1 / 8 then 4 * t - 20 * (1 / 8 - t) ^ 2 + 160 * (1 / 8 - t) ^ 3
  else if t ≤ 1 / 4 then 4 * t
  else 4 * t + (3 * (t - 1 / 4) ^ 2 * (1 / 2 - t) + (t - 1 / 4) ^ 3) / (1 / 2 - t) ^ 2

private noncomputable def gCE' (t : ℝ) : ℝ :=
  if t < 1 / 8 then 4 + 40 * (1 / 8 - t) - 480 * (1 / 8 - t) ^ 2
  else if t ≤ 1 / 4 then 4
  else 4 + (6 * (t - 1 / 4) * (1 / 2 - t) ^ 2 + 6 * (t - 1 / 4) ^ 2 * (1 / 2 - t) +
    2 * (t - 1 / 4) ^ 3) / (1 / 2 - t) ^ 3

private noncomputable def psiCE (x : ℝ) : ℝ :=
  if x ≤ 1 / 2 then gCE (1 / 2 - x) else -gCE (x - 1 / 2)

private noncomputable def psiCE' (x : ℝ) : ℝ :=
  if x ≤ 1 / 2 then -gCE' (1 / 2 - x) else -gCE' (x - 1 / 2)

private noncomputable def rCE (x : ℝ) : ℝ :=
  if x ≤ 1 / 2 then GCE (1 / 2 - x) else GCE (x - 1 / 2)

private lemma GCE_zero : GCE 0 = 0 := by simp only [GCE]; norm_num
private lemma gCE_zero : gCE 0 = 0 := by simp only [gCE]; norm_num
private lemma gCE'_zero : gCE' 0 = 3 / 2 := by simp only [gCE']; norm_num

private lemma gCE'_pos {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) (1 / 2)) : 0 < gCE' t := by
  dsimp only [gCE']
  split_ifs with h1 h2
  · set s := 1 / 8 - t
    have hs0 : 0 ≤ s := by dsimp [s]; linarith
    have hs1 : 0 ≤ 1 - 8 * s := by dsimp [s]; linarith [ht.1]
    have hid : 4 + 40 * s - 480 * s ^ 2 =
        4 * (1 - 8 * s) + 12 * s + 60 * s * (1 - 8 * s) := by ring
    rw [hid]
    rcases eq_or_lt_of_le hs0 with h0 | hpos
    · rw [← h0]; norm_num
    · nlinarith
  · norm_num
  · have hgt : 1 / 4 < t := not_le.mp h2
    have hsub : 0 < 1 / 2 - t := by linarith [ht.2]
    have hnum : 0 < 6 * (t - 1 / 4) * (1 / 2 - t) ^ 2 + 6 * (t - 1 / 4) ^ 2 * (1 / 2 - t) +
        2 * (t - 1 / 4) ^ 3 := by positivity
    have hdiv : 0 < (6 * (t - 1 / 4) * (1 / 2 - t) ^ 2 + 6 * (t - 1 / 4) ^ 2 * (1 / 2 - t) +
        2 * (t - 1 / 4) ^ 3) / (1 / 2 - t) ^ 3 := div_pos hnum (pow_pos hsub 3)
    linarith

private lemma hasDerivWithinAt_gCE_zero : HasDerivWithinAt gCE (gCE' 0) (Set.Ici 0) 0 := by
  rw [gCE'_zero, hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine ⟨min (1 / 16) (ε / 100), lt_min (by norm_num) (by positivity),
    fun u hu_mem hu_dist => ?_⟩
  rw [Real.dist_eq] at hu_dist
  rw [slope_def_field, Real.dist_eq, gCE_zero, sub_zero, sub_zero]
  have hu_pos : 0 < u := lt_of_le_of_ne hu_mem.1 (Ne.symm hu_mem.2)
  have hu_lt : u < 1 / 8 := by
    have := (abs_lt.mp hu_dist).2; linarith [min_le_left (1 / 16 : ℝ) (ε / 100)]
  have hu_abs : |u - 0| < ε / 100 := lt_of_lt_of_le hu_dist (min_le_right _ _)
  simp only [gCE, hu_lt, ↓reduceIte]
  have hquot : (4 * u - 20 * (1 / 8 - u) ^ 2 + 160 * (1 / 8 - u) ^ 3) / u - 3 / 2 =
      40 * u - 160 * u ^ 2 := by
    field_simp [hu_pos.ne']; ring
  rw [hquot]
  have hbd : |40 * u - 160 * u ^ 2| ≤ 100 * |u - 0| := by
    rw [sub_zero, abs_of_pos hu_pos]
    calc
      |40 * u - 160 * u ^ 2| ≤ |40 * u| + |160 * u ^ 2| := abs_sub _ _
      _ = 40 * u + 160 * u ^ 2 := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 40),
            abs_of_pos hu_pos, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 160),
            abs_of_nonneg (sq_nonneg _)]
      _ ≤ 100 * u := by nlinarith
  linarith

private lemma hasDerivAt_gCE {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    HasDerivAt gCE (gCE' t) t := by
  rcases lt_trichotomy t (1 / 8) with h1 | rfl | h1
  · have h1' : t ∈ Set.Iio (1 / 8 : ℝ) := h1
    have heq : (fun u => 4 * u - 20 * (1 / 8 - u) ^ 2 + 160 * (1 / 8 - u) ^ 3) =ᶠ[nhds t]
        gCE := by
      filter_upwards [isOpen_Iio.mem_nhds h1'] with u hu
      have hu' : u < 1 / 8 := hu
      simp only [gCE, hu', ↓reduceIte]
    simp only [gCE', h1, ↓reduceIte]
    have hd1 : HasDerivAt (fun u : ℝ => 1 / 8 - u) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 / 8 : ℝ)
    have hd := (((hasDerivAt_id t).const_mul 4).sub ((hd1.pow 2).const_mul 20)).add
      ((hd1.pow 3).const_mul 160)
    refine (hd.congr_deriv ?_).congr_of_eventuallyEq heq.symm
    simp only [Nat.cast_ofNat]; ring
  · have hg'18 : gCE' (1 / 8) = 4 := by simp only [gCE']; norm_num
    rw [hg'18, hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    refine ⟨min (1 / 16) (ε / 100), lt_min (by norm_num) (by positivity),
      fun u hu_compl hu_dist => ?_⟩
    rw [Real.dist_eq] at hu_dist
    rw [slope_def_field, Real.dist_eq]
    have hu_lt : u < 1 / 4 := by
      have := (abs_lt.mp hu_dist).2; linarith [min_le_left (1 / 16 : ℝ) (ε / 100)]
    have hu_abs : |u - 1 / 8| < ε / 100 := lt_of_lt_of_le hu_dist (min_le_right _ _)
    have hg18 : gCE (1 / 8) = 1 / 2 := by simp only [gCE]; norm_num
    rw [hg18]
    rcases lt_or_ge u (1 / 8) with hlt | hge
    · simp only [gCE, hlt, ↓reduceIte]
      have hne : u - 1 / 8 ≠ 0 := sub_ne_zero.mpr hlt.ne
      have hquot :
          (4 * u - 20 * (1 / 8 - u) ^ 2 + 160 * (1 / 8 - u) ^ 3 - 1 / 2) /
            (u - 1 / 8) - 4 =
          20 * (1 / 8 - u) - 160 * (1 / 8 - u) ^ 2 := by
        rw [sub_eq_iff_eq_add, div_eq_iff hne]; ring
      rw [hquot]
      have hs_pos : 0 < 1 / 8 - u := sub_pos.mpr hlt
      have hs_le : 1 / 8 - u ≤ 1 / 16 := by
        have := (abs_lt.mp hu_dist).1; linarith [min_le_left (1 / 16 : ℝ) (ε / 100)]
      have hbd : |20 * (1 / 8 - u) - 160 * (1 / 8 - u) ^ 2| ≤ 100 * |u - 1 / 8| := by
        rw [abs_of_neg (sub_neg.mpr hlt)]
        calc
          |20 * (1 / 8 - u) - 160 * (1 / 8 - u) ^ 2| ≤
              |20 * (1 / 8 - u)| + |160 * (1 / 8 - u) ^ 2| := abs_sub _ _
          _ = 20 * (1 / 8 - u) + 160 * (1 / 8 - u) ^ 2 := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 20),
                abs_of_pos hs_pos, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 160),
                abs_of_nonneg (sq_nonneg _)]
          _ ≤ 100 * (1 / 8 - u) := by nlinarith
          _ = 100 * -(u - 1 / 8) := by ring
      linarith
    · simp only [gCE, not_lt.mpr hge, hu_lt.le, ↓reduceIte]
      have hne : u - 1 / 8 ≠ 0 := sub_ne_zero.mpr hu_compl
      have hquot : (4 * u - 1 / 2) / (u - 1 / 8) - 4 = 0 := by
        rw [sub_eq_iff_eq_add, div_eq_iff hne]; ring
      rw [hquot, abs_zero]; exact hε
  · rcases lt_trichotomy t (1 / 4) with h2 | rfl | h2
    · have heq : (fun u => 4 * u) =ᶠ[nhds t] gCE := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨h1, h2⟩] with u
          (hu : u ∈ Set.Ioo (1 / 8) (1 / 4))
        simp only [gCE, not_lt.mpr hu.1.le, hu.2.le, ↓reduceIte]
      simp only [gCE', not_lt.mpr h1.le, h2.le, ↓reduceIte]
      have hd : HasDerivAt (fun u : ℝ => 4 * u) 4 t := by
        simpa using (hasDerivAt_id t).const_mul 4
      exact hd.congr_of_eventuallyEq heq.symm
    · have hg'14 : gCE' (1 / 4) = 4 := by simp only [gCE']; norm_num
      rw [hg'14, hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      refine ⟨min (1 / 8) (ε / 64), lt_min (by norm_num) (by positivity),
        fun u hu_compl hu_dist => ?_⟩
      rw [Real.dist_eq] at hu_dist
      rw [slope_def_field, Real.dist_eq]
      have hu_gt : 1 / 8 < u := by
        have := (abs_lt.mp hu_dist).1; linarith [min_le_left (1 / 8 : ℝ) (ε / 64)]
      have hu_lt : u < 3 / 8 := by
        have := (abs_lt.mp hu_dist).2; linarith [min_le_left (1 / 8 : ℝ) (ε / 64)]
      have hu_abs : |u - 1 / 4| < ε / 64 := lt_of_lt_of_le hu_dist (min_le_right _ _)
      have hg14 : gCE (1 / 4) = 1 := by simp only [gCE]; norm_num
      rw [hg14]
      rcases le_or_gt u (1 / 4) with hle | hgt
      · simp only [gCE, not_lt.mpr hu_gt.le, hle, ↓reduceIte]
        have hne : u - 1 / 4 ≠ 0 := sub_ne_zero.mpr hu_compl
        have hquot : (4 * u - 1) / (u - 1 / 4) - 4 = 0 := by
          rw [sub_eq_iff_eq_add, div_eq_iff hne]; ring
        rw [hquot, abs_zero]; exact hε
      · simp only [gCE, not_lt.mpr hu_gt.le, not_le.mpr hgt, ↓reduceIte]
        have hne : u - 1 / 4 ≠ 0 := sub_ne_zero.mpr hgt.ne'
        have hsub : 0 < 1 / 2 - u := by linarith
        have hsub_ge : 1 / 8 < 1 / 2 - u := by linarith
        have hsub_sq : 1 / 64 < (1 / 2 - u) ^ 2 := by nlinarith
        have hquot : (4 * u + (3 * (u - 1 / 4) ^ 2 * (1 / 2 - u) + (u - 1 / 4) ^ 3) /
            (1 / 2 - u) ^ 2 - 1) / (u - 1 / 4) - 4 =
            (3 * (u - 1 / 4) * (1 / 2 - u) + (u - 1 / 4) ^ 2) / (1 / 2 - u) ^ 2 := by
          rw [sub_eq_iff_eq_add, div_eq_iff hne]; field_simp [hsub.ne']; ring
        rw [hquot, abs_div, abs_of_pos (sq_pos_of_pos hsub),
          abs_of_pos (by positivity)]
        have hle64 : (3 * (u - 1 / 4) * (1 / 2 - u) + (u - 1 / 4) ^ 2) / (1 / 2 - u) ^ 2 ≤
            64 * (u - 1 / 4) := by
          rw [div_le_iff₀ (sq_pos_of_pos hsub)]; nlinarith [sub_pos.mpr hgt]
        have hlt_eps : 64 * |u - 1 / 4| < ε := by
          rw [abs_of_pos (sub_pos.mpr hgt)] at hu_abs ⊢; linarith
        calc
          (3 * (u - 1 / 4) * (1 / 2 - u) + (u - 1 / 4) ^ 2) / (1 / 2 - u) ^ 2 ≤
              64 * (u - 1 / 4) := hle64
          _ = 64 * |u - 1 / 4| := by rw [abs_of_pos (sub_pos.mpr hgt)]
          _ < ε := hlt_eps
    · have h2' : t ∈ Set.Ioi (1 / 4 : ℝ) := h2
      have heq : (fun u => 4 * u + (3 * (u - 1 / 4) ^ 2 * (1 / 2 - u) + (u - 1 / 4) ^ 3) /
          (1 / 2 - u) ^ 2) =ᶠ[nhds t] gCE := by
        filter_upwards [isOpen_Ioi.mem_nhds h2'] with u hu
        have hu' : 1 / 4 < u := hu
        simp only [gCE, show ¬ (u < 1 / 8) by linarith, not_le.mpr hu', ↓reduceIte]
      simp only [gCE', show ¬ (t < 1 / 8) by linarith, not_le.mpr h2, ↓reduceIte]
      have hsub_ne : 1 / 2 - t ≠ 0 := by linarith [ht.2]
      have ha : HasDerivAt (fun u : ℝ => u - 1 / 4) 1 t := by
        simpa using (hasDerivAt_id t).sub_const (1 / 4 : ℝ)
      have hb : HasDerivAt (fun u : ℝ => 1 / 2 - u) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 / 2 : ℝ)
      have hd_num : HasDerivAt
          (fun u : ℝ => 3 * (u - 1 / 4) ^ 2 * (1 / 2 - u) + (u - 1 / 4) ^ 3)
          (3 * (2 * (t - 1 / 4) ^ 1 * 1) * (1 / 2 - t) + 3 * (t - 1 / 4) ^ 2 * (-1) +
            3 * (t - 1 / 4) ^ 2 * 1) t :=
        (((ha.pow 2).const_mul 3).mul hb).add (ha.pow 3)
      have hd_den : HasDerivAt (fun u : ℝ => (1 / 2 - u) ^ 2) (2 * (1 / 2 - t) ^ 1 * (-1)) t :=
        hb.pow 2
      have hd := ((hasDerivAt_id t).const_mul 4).add (hd_num.div hd_den (pow_ne_zero 2 hsub_ne))
      refine (hd.congr_deriv ?_).congr_of_eventuallyEq heq.symm
      field_simp [hsub_ne]; ring

private lemma hasDerivAt_psiCE {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt psiCE (psiCE' x) x := by
  rcases lt_trichotomy x (1 / 2) with hlt | rfl | hgt
  · have hlt' : x ∈ Set.Iio (1 / 2 : ℝ) := hlt
    have heq : (fun y => gCE (1 / 2 - y)) =ᶠ[nhds x] psiCE := by
      filter_upwards [isOpen_Iio.mem_nhds hlt'] with y hy
      have hy' : y < 1 / 2 := hy
      simp only [psiCE, hy'.le, ↓reduceIte]
    simp only [psiCE', hlt.le, ↓reduceIte]
    have hd1 : HasDerivAt (fun y : ℝ => 1 / 2 - y) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 / 2 : ℝ)
    have hd := (hasDerivAt_gCE ⟨by linarith, by linarith [hx.1]⟩).comp x hd1
    have hd' : HasDerivAt (fun y : ℝ => gCE (1 / 2 - y)) (-gCE' (1 / 2 - x)) x := by
      convert hd using 1 <;> [rfl; ring]
    exact hd'.congr_of_eventuallyEq heq.symm
  · simp only [psiCE', le_rfl, ↓reduceIte, sub_self]
    rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      (hasDerivWithinAt_iff_tendsto_slope.mp hasDerivWithinAt_gCE_zero) ε hε
    refine ⟨δ, hδ_pos, fun y hy_compl hy_dist => ?_⟩
    rw [Real.dist_eq] at hy_dist
    rw [slope_def_field, Real.dist_eq]
    have hpsi_half : psiCE (1 / 2) = 0 := by
      simp only [psiCE, le_rfl, ↓reduceIte, sub_self, gCE_zero]
    rw [hpsi_half, sub_zero]
    have hne : y - 1 / 2 ≠ 0 := sub_ne_zero.mpr hy_compl
    rcases le_or_gt y (1 / 2) with hy_le | hy_gt
    · simp only [psiCE, hy_le, ↓reduceIte]
      have hmem : 1 / 2 - y ∈ Set.Ici (0 : ℝ) \ {(0 : ℝ)} :=
        ⟨sub_nonneg.mpr hy_le, fun h => hne (by
          have h0 : 1 / 2 - y = 0 := Set.mem_singleton_iff.mp h
          linear_combination -h0)⟩
      have hdist' : dist (1 / 2 - y) 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_sub_comm]; exact hy_dist
      have hres := hδ hmem hdist'
      simp only [slope_def_field, Real.dist_eq, gCE_zero, sub_zero] at hres
      have hquot : gCE (1 / 2 - y) / (y - 1 / 2) + gCE' 0 =
          -(gCE (1 / 2 - y) / (1 / 2 - y) - gCE' 0) := by
        rw [show y - 1 / 2 = -(1 / 2 - y) by ring, div_neg]; ring
      rw [sub_neg_eq_add, hquot, abs_neg]; exact hres
    · simp only [psiCE, not_le.mpr hy_gt, ↓reduceIte]
      have hmem : y - 1 / 2 ∈ Set.Ici (0 : ℝ) \ {(0 : ℝ)} :=
        ⟨(sub_pos.mpr hy_gt).le, fun h => hne (Set.mem_singleton_iff.mp h)⟩
      have hdist' : dist (y - 1 / 2) 0 < δ := by
        rw [Real.dist_eq, sub_zero]; exact hy_dist
      have hres := hδ hmem hdist'
      simp only [slope_def_field, Real.dist_eq, gCE_zero, sub_zero] at hres
      have hquot : -gCE (y - 1 / 2) / (y - 1 / 2) - -gCE' 0 =
          -(gCE (y - 1 / 2) / (y - 1 / 2) - gCE' 0) := by ring
      rw [hquot, abs_neg]; exact hres
  · have hgt' : x ∈ Set.Ioi (1 / 2 : ℝ) := hgt
    have heq : (fun y => -gCE (y - 1 / 2)) =ᶠ[nhds x] psiCE := by
      filter_upwards [isOpen_Ioi.mem_nhds hgt'] with y hy
      have hy' : 1 / 2 < y := hy
      simp only [psiCE, not_le.mpr hy', ↓reduceIte]
    simp only [psiCE', not_le.mpr hgt, ↓reduceIte]
    have hd1 : HasDerivAt (fun y : ℝ => y - 1 / 2) 1 x := by
      simpa using (hasDerivAt_id x).sub_const (1 / 2 : ℝ)
    have hd := ((hasDerivAt_gCE ⟨by linarith, by linarith [hx.2]⟩).comp x hd1).neg
    have hd' : HasDerivAt (fun y : ℝ => -gCE (y - 1 / 2)) (-gCE' (x - 1 / 2)) x := by
      convert hd using 1 <;> [rfl; ring]
    exact hd'.congr_of_eventuallyEq heq.symm

private lemma hasDerivWithinAt_GCE_zero : HasDerivWithinAt GCE (gCE 0) (Set.Ici 0) 0 := by
  rw [gCE_zero, hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine ⟨min (1 / 16) (ε / 100), lt_min (by norm_num) (by positivity),
    fun u hu_mem hu_dist => ?_⟩
  rw [Real.dist_eq] at hu_dist
  simp only [slope_def_field, Real.dist_eq, GCE_zero, sub_zero]
  have hu_pos : 0 < u := lt_of_le_of_ne hu_mem.1 (Ne.symm hu_mem.2)
  have hu_lt : u < 1 / 8 := by
    have := (abs_lt.mp hu_dist).2; linarith [min_le_left (1 / 16 : ℝ) (ε / 100)]
  have hu_abs : |u - 0| < ε / 100 := lt_of_lt_of_le hu_dist (min_le_right _ _)
  simp only [GCE, hu_lt, ↓reduceIte]
  have hquot :
      (2 * u ^ 2 + 20 / 3 * (1 / 8 - u) ^ 3 - 40 * (1 / 8 - u) ^ 4 - 5 / 1536) / u =
      (3 / 4) * u + (40 / 3) * u ^ 2 - 40 * u ^ 3 := by
    field_simp [hu_pos.ne']; ring
  rw [hquot]
  have hbd : |(3 / 4) * u + (40 / 3) * u ^ 2 - 40 * u ^ 3| ≤ 100 * |u - 0| := by
    rw [sub_zero, abs_of_pos hu_pos]
    calc
      |(3 / 4) * u + (40 / 3) * u ^ 2 - 40 * u ^ 3| ≤
          |(3 / 4) * u + (40 / 3) * u ^ 2| + |40 * u ^ 3| := abs_sub _ _
      _ ≤ |(3 / 4) * u| + |(40 / 3) * u ^ 2| + |40 * u ^ 3| := by
          linarith [abs_add_le ((3 / 4) * u) ((40 / 3) * u ^ 2)]
      _ = (3 / 4) * u + (40 / 3) * u ^ 2 + 40 * u ^ 3 := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4), abs_of_pos hu_pos,
            abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 40 / 3), abs_of_nonneg (sq_nonneg _),
            abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 40), abs_of_pos (pow_pos hu_pos 3)]
      _ ≤ 100 * u := by nlinarith [sq_nonneg u]
  linarith

private lemma hasDerivAt_GCE {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    HasDerivAt GCE (gCE t) t := by
  rcases lt_trichotomy t (1 / 8) with h1 | rfl | h1
  · have h1' : t ∈ Set.Iio (1 / 8 : ℝ) := h1
    have heq : (fun u => 2 * u ^ 2 + (20 / 3) * (1 / 8 - u) ^ 3 - 40 * (1 / 8 - u) ^ 4 -
        5 / 1536) =ᶠ[nhds t] GCE := by
      filter_upwards [isOpen_Iio.mem_nhds h1'] with u hu
      have hu' : u < 1 / 8 := hu
      simp only [GCE, hu', ↓reduceIte]
    simp only [gCE, h1, ↓reduceIte]
    have hd1 : HasDerivAt (fun u : ℝ => 1 / 8 - u) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 / 8 : ℝ)
    have hd := ((((hasDerivAt_pow 2 t).const_mul 2).add ((hd1.pow 3).const_mul (20 / 3))).sub
      ((hd1.pow 4).const_mul 40)).sub_const (5 / 1536)
    refine (hd.congr_deriv ?_).congr_of_eventuallyEq heq.symm
    simp only [Nat.cast_ofNat]; ring
  · have hg18 : gCE (1 / 8) = 1 / 2 := by simp only [gCE]; norm_num
    rw [hg18, hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    refine ⟨min (1 / 16) (ε / 100), lt_min (by norm_num) (by positivity),
      fun u hu_compl hu_dist => ?_⟩
    rw [Real.dist_eq] at hu_dist
    rw [slope_def_field, Real.dist_eq]
    have hu_lt : u < 1 / 4 := by
      have := (abs_lt.mp hu_dist).2; linarith [min_le_left (1 / 16 : ℝ) (ε / 100)]
    have hu_abs : |u - 1 / 8| < ε / 100 := lt_of_lt_of_le hu_dist (min_le_right _ _)
    have hG18 : GCE (1 / 8) = 43 / 1536 := by simp only [GCE]; norm_num
    rw [hG18]
    rcases lt_or_ge u (1 / 8) with hlt | hge
    · simp only [GCE, hlt, ↓reduceIte]
      have hne : u - 1 / 8 ≠ 0 := sub_ne_zero.mpr hlt.ne
      have hquot :
          (2 * u ^ 2 + 20 / 3 * (1 / 8 - u) ^ 3 - 40 * (1 / 8 - u) ^ 4 - 5 / 1536 - 43 / 1536) /
            (u - 1 / 8) - 1 / 2 =
          2 * (u - 1 / 8) - (20 / 3) * (1 / 8 - u) ^ 2 + 40 * (1 / 8 - u) ^ 3 := by
        rw [sub_eq_iff_eq_add, div_eq_iff hne]; ring
      rw [hquot]
      have hs_pos : 0 < 1 / 8 - u := sub_pos.mpr hlt
      have hs_le : 1 / 8 - u ≤ 1 / 16 := by
        have := (abs_lt.mp hu_dist).1; linarith [min_le_left (1 / 16 : ℝ) (ε / 100)]
      have hbd : |2 * (u - 1 / 8) - 20 / 3 * (1 / 8 - u) ^ 2 + 40 * (1 / 8 - u) ^ 3| ≤
          100 * |u - 1 / 8| := by
        rw [abs_of_neg (sub_neg.mpr hlt)]
        calc
          |2 * (u - 1 / 8) - 20 / 3 * (1 / 8 - u) ^ 2 + 40 * (1 / 8 - u) ^ 3| ≤
              |2 * (u - 1 / 8) - 20 / 3 * (1 / 8 - u) ^ 2| +
                |40 * (1 / 8 - u) ^ 3| := abs_add_le _ _
          _ ≤ |2 * (u - 1 / 8)| + |20 / 3 * (1 / 8 - u) ^ 2| + |40 * (1 / 8 - u) ^ 3| := by
              linarith [abs_sub (2 * (u - 1 / 8)) (20 / 3 * (1 / 8 - u) ^ 2)]
          _ = 2 * (1 / 8 - u) + 20 / 3 * (1 / 8 - u) ^ 2 + 40 * (1 / 8 - u) ^ 3 := by
              rw [show 2 * (u - 1 / 8) = -(2 * (1 / 8 - u)) by ring, abs_neg, abs_mul,
                abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hs_pos,
                abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 20 / 3),
                abs_of_nonneg (sq_nonneg _),
                abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 40), abs_of_pos (pow_pos hs_pos 3)]
          _ ≤ 100 * (1 / 8 - u) := by nlinarith [sq_nonneg (1 / 8 - u)]
          _ = 100 * -(u - 1 / 8) := by ring
      linarith
    · simp only [GCE, not_lt.mpr hge, hu_lt.le, ↓reduceIte]
      have hne : u - 1 / 8 ≠ 0 := sub_ne_zero.mpr hu_compl
      have hquot :
          (2 * u ^ 2 - 5 / 1536 - 43 / 1536) / (u - 1 / 8) - 1 / 2 = 2 * (u - 1 / 8) := by
        rw [sub_eq_iff_eq_add, div_eq_iff hne]; ring
      rw [hquot, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
  · rcases lt_trichotomy t (1 / 4) with h2 | rfl | h2
    · have heq : (fun u => 2 * u ^ 2 - 5 / 1536) =ᶠ[nhds t] GCE := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨h1, h2⟩] with u
          (hu : u ∈ Set.Ioo (1 / 8) (1 / 4))
        simp only [GCE, not_lt.mpr hu.1.le, hu.2.le, ↓reduceIte]
      simp only [gCE, not_lt.mpr h1.le, h2.le, ↓reduceIte]
      refine (((hasDerivAt_pow 2 t).const_mul 2).sub_const
        (5 / 1536) |>.congr_deriv ?_).congr_of_eventuallyEq heq.symm
      simp only [Nat.cast_ofNat]; ring
    · have hg14 : gCE (1 / 4) = 1 := by simp only [gCE]; norm_num
      rw [hg14, hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      refine ⟨min (1 / 8) (ε / 16), lt_min (by norm_num) (by positivity),
        fun u hu_compl hu_dist => ?_⟩
      rw [Real.dist_eq] at hu_dist
      rw [slope_def_field, Real.dist_eq]
      have hu_gt : 1 / 8 < u := by
        have := (abs_lt.mp hu_dist).1; linarith [min_le_left (1 / 8 : ℝ) (ε / 16)]
      have hu_lt : u < 3 / 8 := by
        have := (abs_lt.mp hu_dist).2; linarith [min_le_left (1 / 8 : ℝ) (ε / 16)]
      have hu_abs : |u - 1 / 4| < ε / 16 := lt_of_lt_of_le hu_dist (min_le_right _ _)
      have hG14 : GCE (1 / 4) = 187 / 1536 := by simp only [GCE]; norm_num
      rw [hG14]
      rcases le_or_gt u (1 / 4) with hle | hgt
      · simp only [GCE, not_lt.mpr hu_gt.le, hle, ↓reduceIte]
        have hne : u - 1 / 4 ≠ 0 := sub_ne_zero.mpr hu_compl
        have hquot : (2 * u ^ 2 - 5 / 1536 - 187 / 1536) / (u - 1 / 4) - 1 = 2 * (u - 1 / 4) := by
          rw [sub_eq_iff_eq_add, div_eq_iff hne]; ring
        rw [hquot, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      · simp only [GCE, not_lt.mpr hu_gt.le, not_le.mpr hgt, ↓reduceIte]
        have hne : u - 1 / 4 ≠ 0 := sub_ne_zero.mpr hgt.ne'
        have hsub : 0 < 1 / 2 - u := by linarith
        have hquot :
            (2 * u ^ 2 - 5 / 1536 + (u - 1 / 4) ^ 3 / (1 / 2 - u) - 187 / 1536) / (u - 1 / 4) - 1 =
            2 * (u - 1 / 4) + (u - 1 / 4) ^ 2 / (1 / 2 - u) := by
          rw [sub_eq_iff_eq_add, div_eq_iff hne]; field_simp [hsub.ne']; ring
        rw [hquot, abs_of_pos (by positivity)]
        have hle16 : 2 * (u - 1 / 4) + (u - 1 / 4) ^ 2 / (1 / 2 - u) ≤ 16 * (u - 1 / 4) := by
          have : (u - 1 / 4) ^ 2 / (1 / 2 - u) ≤ 8 * (u - 1 / 4) := by
            rw [div_le_iff₀ hsub]; nlinarith
          linarith
        have hlt_eps : 16 * |u - 1 / 4| < ε := by
          rw [abs_of_pos (sub_pos.mpr hgt)] at hu_abs ⊢; linarith
        calc
          2 * (u - 1 / 4) + (u - 1 / 4) ^ 2 / (1 / 2 - u) ≤ 16 * (u - 1 / 4) := hle16
          _ = 16 * |u - 1 / 4| := by rw [abs_of_pos (sub_pos.mpr hgt)]
          _ < ε := hlt_eps
    · have h2' : t ∈ Set.Ioi (1 / 4 : ℝ) := h2
      have heq : (fun u => 2 * u ^ 2 - 5 / 1536 + (u - 1 / 4) ^ 3 / (1 / 2 - u)) =ᶠ[nhds t]
          GCE := by
        rw [Filter.EventuallyEq]
        filter_upwards [isOpen_Ioi.mem_nhds h2'] with u hu
        have hu' : 1 / 4 < u := hu
        simp only [GCE, show ¬ (u < 1 / 8) by linarith, not_le.mpr hu', ↓reduceIte]
      simp only [gCE, show ¬ (t < 1 / 8) by linarith, not_le.mpr h2, ↓reduceIte]
      have hsub_ne : 1 / 2 - t ≠ 0 := by linarith [ht.2]
      have ha : HasDerivAt (fun u : ℝ => u - 1 / 4) 1 t := by
        simpa using (hasDerivAt_id t).sub_const (1 / 4 : ℝ)
      have hb : HasDerivAt (fun u : ℝ => 1 / 2 - u) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 / 2 : ℝ)
      have hd := (((hasDerivAt_pow 2 t).const_mul 2).sub_const (5 / 1536)).add
        ((ha.pow 3).div hb hsub_ne)
      refine (hd.congr_deriv ?_).congr_of_eventuallyEq heq.symm
      simp only [Nat.cast_ofNat, Pi.pow_apply]
      field_simp [hsub_ne]; ring

private lemma hasDerivAt_rCE {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt rCE (-psiCE x) x := by
  rcases lt_trichotomy x (1 / 2) with hlt | rfl | hgt
  · have hlt' : x ∈ Set.Iio (1 / 2 : ℝ) := hlt
    have heq : (fun y => GCE (1 / 2 - y)) =ᶠ[nhds x] rCE := by
      rw [Filter.EventuallyEq]
      filter_upwards [isOpen_Iio.mem_nhds hlt'] with y hy
      have hy' : y < 1 / 2 := hy
      simp only [rCE, hy'.le, ↓reduceIte]
    simp only [psiCE, hlt.le, ↓reduceIte]
    have hd1 : HasDerivAt (fun y : ℝ => 1 / 2 - y) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 / 2 : ℝ)
    have hd := (hasDerivAt_GCE ⟨by linarith, by linarith [hx.1]⟩).comp x hd1
    have hd' : HasDerivAt (fun y : ℝ => GCE (1 / 2 - y)) (-gCE (1 / 2 - x)) x := by
      convert hd using 1 <;> [rfl; ring]
    exact hd'.congr_of_eventuallyEq heq.symm
  · have hpsi_half : -psiCE (1 / 2) = 0 := by
      simp only [psiCE, le_rfl, ↓reduceIte, sub_self, gCE_zero, neg_zero]
    rw [hpsi_half, hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      (hasDerivWithinAt_iff_tendsto_slope.mp hasDerivWithinAt_GCE_zero) ε hε
    refine ⟨δ, hδ_pos, fun y hy_compl hy_dist => ?_⟩
    rw [Real.dist_eq] at hy_dist
    rw [slope_def_field, Real.dist_eq, sub_zero]
    have hr_half : rCE (1 / 2) = 0 := by
      simp only [rCE, le_rfl, ↓reduceIte, sub_self, GCE_zero]
    rw [hr_half, sub_zero]
    have hy_ne : y ≠ 1 / 2 := hy_compl
    have hne : y - 1 / 2 ≠ 0 := sub_ne_zero.mpr hy_ne
    rcases le_or_gt y (1 / 2) with hy_le | hy_gt
    · simp only [rCE, hy_le, ↓reduceIte]
      have hne' : 1 / 2 - y ≠ 0 := sub_ne_zero.mpr hy_ne.symm
      have hmem : 1 / 2 - y ∈ Set.Ici (0 : ℝ) \ {(0 : ℝ)} :=
        ⟨sub_nonneg.mpr hy_le, fun h => hne' (Set.mem_singleton_iff.mp h)⟩
      have hdist' : dist (1 / 2 - y) 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_sub_comm]; exact hy_dist
      have hres := hδ hmem hdist'
      simp only [slope_def_field, Real.dist_eq, GCE_zero, gCE_zero, sub_zero] at hres
      have hquot : |GCE (1 / 2 - y) / (y - 1 / 2)| = |GCE (1 / 2 - y) / (1 / 2 - y)| := by
        rw [abs_div, abs_div, abs_sub_comm]
      rw [hquot]; exact hres
    · simp only [rCE, not_le.mpr hy_gt, ↓reduceIte]
      have hmem : y - 1 / 2 ∈ Set.Ici (0 : ℝ) \ {(0 : ℝ)} :=
        ⟨(sub_pos.mpr hy_gt).le, fun h => hne (Set.mem_singleton_iff.mp h)⟩
      have hdist' : dist (y - 1 / 2) 0 < δ := by
        rw [Real.dist_eq, sub_zero]; exact hy_dist
      have hres := hδ hmem hdist'
      simp only [slope_def_field, Real.dist_eq, GCE_zero, gCE_zero, sub_zero] at hres
      exact hres
  · have hgt' : x ∈ Set.Ioi (1 / 2 : ℝ) := hgt
    have heq : (fun y => GCE (y - 1 / 2)) =ᶠ[nhds x] rCE := by
      rw [Filter.EventuallyEq]
      filter_upwards [isOpen_Ioi.mem_nhds hgt'] with y hy
      have hy' : 1 / 2 < y := hy
      simp only [rCE, not_le.mpr hy', ↓reduceIte]
    simp only [psiCE, not_le.mpr hgt, ↓reduceIte, neg_neg]
    have hd1 : HasDerivAt (fun y : ℝ => y - 1 / 2) 1 x := by
      simpa using (hasDerivAt_id x).sub_const (1 / 2 : ℝ)
    have hd := (hasDerivAt_GCE ⟨by linarith, by linarith [hx.2]⟩).comp x hd1
    have hd' : HasDerivAt (fun y : ℝ => GCE (y - 1 / 2)) (gCE (x - 1 / 2)) x := by
      convert hd using 1 <;> [rfl; ring]
    exact hd'.congr_of_eventuallyEq heq.symm

private lemma rCE_one_sub {x : ℝ} : rCE (1 - x) = rCE x := by
  rcases lt_trichotomy x (1 / 2) with hlt | rfl | hgt
  · simp only [rCE, show ¬ (1 - x ≤ 1 / 2) by linarith, hlt.le, ↓reduceIte]; ring_nf
  · norm_num
  · simp only [rCE, show 1 - x ≤ 1 / 2 by linarith, not_le.mpr hgt, ↓reduceIte]; ring_nf

private lemma continuousOn_gCE' : ContinuousOn gCE' (Set.Ico 0 (1 / 2)) := by
  intro t ht
  rcases lt_trichotomy t (1 / 8) with h1 | rfl | h1
  · have h1' : t ∈ Set.Iio (1 / 8 : ℝ) := h1
    have heq : (fun u => 4 + 40 * (1 / 8 - u) - 480 * (1 / 8 - u) ^ 2) =ᶠ[nhds t] gCE' := by
      filter_upwards [isOpen_Iio.mem_nhds h1'] with u hu
      have hu' : u < 1 / 8 := hu
      simp only [gCE', hu', ↓reduceIte]
    have hc : ContinuousAt (fun u : ℝ => 4 + 40 * (1 / 8 - u) - 480 * (1 / 8 - u) ^ 2) t := by
      fun_prop
    exact (hc.congr heq).continuousWithinAt
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨min (1 / 16) (ε / 100), lt_min (by norm_num) (by positivity),
      fun u _ hu_dist => ?_⟩
    rw [Real.dist_eq] at hu_dist ⊢
    have hg'18 : gCE' (1 / 8) = 4 := by simp only [gCE']; norm_num
    rw [hg'18]
    have hu_lt : u < 1 / 4 := by
      have := (abs_lt.mp hu_dist).2; linarith [min_le_left (1 / 16 : ℝ) (ε / 100)]
    have hu_abs : |u - 1 / 8| < ε / 100 := lt_of_lt_of_le hu_dist (min_le_right _ _)
    rcases lt_or_ge u (1 / 8) with hlt | hge
    · simp only [gCE', hlt, ↓reduceIte]
      have hs_pos : 0 < 1 / 8 - u := sub_pos.mpr hlt
      have hs_le : 1 / 8 - u ≤ 1 / 16 := by
        have := (abs_lt.mp hu_dist).1; linarith [min_le_left (1 / 16 : ℝ) (ε / 100)]
      have hbd : |4 + 40 * (1 / 8 - u) - 480 * (1 / 8 - u) ^ 2 - 4| ≤ 100 * |u - 1 / 8| := by
        rw [abs_of_neg (sub_neg.mpr hlt)]
        calc
          |4 + 40 * (1 / 8 - u) - 480 * (1 / 8 - u) ^ 2 - 4| =
              |40 * (1 / 8 - u) - 480 * (1 / 8 - u) ^ 2| := by ring_nf
          _ ≤ |40 * (1 / 8 - u)| + |480 * (1 / 8 - u) ^ 2| := abs_sub _ _
          _ = 40 * (1 / 8 - u) + 480 * (1 / 8 - u) ^ 2 := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 40), abs_of_pos hs_pos,
                abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 480),
                abs_of_nonneg (sq_nonneg _)]
          _ ≤ 100 * (1 / 8 - u) := by nlinarith
          _ = 100 * -(u - 1 / 8) := by ring
      linarith
    · simp only [gCE', not_lt.mpr hge, hu_lt.le, ↓reduceIte, sub_self, abs_zero]; exact hε
  · rcases lt_trichotomy t (1 / 4) with h2 | rfl | h2
    · have heq : (fun _ : ℝ => (4 : ℝ)) =ᶠ[nhds t] gCE' := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨h1, h2⟩] with u
          (hu : u ∈ Set.Ioo (1 / 8) (1 / 4))
        simp only [gCE', not_lt.mpr hu.1.le, hu.2.le, ↓reduceIte]
      exact (continuousAt_const.congr heq).continuousWithinAt
    · rw [Metric.continuousWithinAt_iff]
      intro ε hε
      refine ⟨min (1 / 8) (ε / 1024), lt_min (by norm_num) (by positivity),
        fun u _ hu_dist => ?_⟩
      rw [Real.dist_eq] at hu_dist ⊢
      have hg'14 : gCE' (1 / 4) = 4 := by simp only [gCE']; norm_num
      rw [hg'14]
      have hu_gt : 1 / 8 < u := by
        have := (abs_lt.mp hu_dist).1; linarith [min_le_left (1 / 8 : ℝ) (ε / 1024)]
      have hu_lt : u < 3 / 8 := by
        have := (abs_lt.mp hu_dist).2; linarith [min_le_left (1 / 8 : ℝ) (ε / 1024)]
      have hu_abs : |u - 1 / 4| < ε / 1024 := lt_of_lt_of_le hu_dist (min_le_right _ _)
      rcases le_or_gt u (1 / 4) with hle | hgt
      · simp only [gCE', not_lt.mpr hu_gt.le, hle, ↓reduceIte, sub_self, abs_zero]; exact hε
      · simp only [gCE', not_lt.mpr hu_gt.le, not_le.mpr hgt, ↓reduceIte, add_sub_cancel_left]
        have hsub : 0 < 1 / 2 - u := by linarith
        have hsub_ge : 1 / 8 < 1 / 2 - u := by linarith
        have hsub_cube : 1 / 512 < (1 / 2 - u) ^ 3 := by nlinarith [sq_nonneg (1 / 2 - u)]
        have hnum_le : 6 * (u - 1 / 4) * (1 / 2 - u) ^ 2 + 6 * (u - 1 / 4) ^ 2 * (1 / 2 - u) +
            2 * (u - 1 / 4) ^ 3 ≤ 2 * (u - 1 / 4) := by
          nlinarith [sub_pos.mpr hgt, sq_nonneg (1 / 2 - u), sq_nonneg (u - 1 / 4)]
        rw [abs_div, abs_of_pos (pow_pos hsub 3), abs_of_pos (by positivity)]
        have hle1024 : (6 * (u - 1 / 4) * (1 / 2 - u) ^ 2 + 6 * (u - 1 / 4) ^ 2 * (1 / 2 - u) +
            2 * (u - 1 / 4) ^ 3) / (1 / 2 - u) ^ 3 ≤ 1024 * (u - 1 / 4) := by
          rw [div_le_iff₀ (pow_pos hsub 3)]; nlinarith [sub_pos.mpr hgt]
        have hlt_eps : 1024 * |u - 1 / 4| < ε := by
          rw [abs_of_pos (sub_pos.mpr hgt)] at hu_abs ⊢; linarith
        calc
          (6 * (u - 1 / 4) * (1 / 2 - u) ^ 2 + 6 * (u - 1 / 4) ^ 2 * (1 / 2 - u) +
              2 * (u - 1 / 4) ^ 3) / (1 / 2 - u) ^ 3 ≤ 1024 * (u - 1 / 4) := hle1024
          _ = 1024 * |u - 1 / 4| := by rw [abs_of_pos (sub_pos.mpr hgt)]
          _ < ε := hlt_eps
    · have h2' : t ∈ Set.Ioi (1 / 4 : ℝ) := h2
      have heq : (fun u => 4 + (6 * (u - 1 / 4) * (1 / 2 - u) ^ 2 +
          6 * (u - 1 / 4) ^ 2 * (1 / 2 - u) + 2 * (u - 1 / 4) ^ 3) /
            (1 / 2 - u) ^ 3) =ᶠ[nhds t] gCE' := by
        filter_upwards [isOpen_Ioi.mem_nhds h2'] with u hu
        have hu' : 1 / 4 < u := hu
        simp only [gCE', show ¬ (u < 1 / 8) by linarith, not_le.mpr hu', ↓reduceIte]
      have hsub_pos : 0 < 1 / 2 - t := by linarith [ht.2]
      have hnum_cont : Continuous (fun u : ℝ => 6 * (u - 1 / 4) * (1 / 2 - u) ^ 2 +
          6 * (u - 1 / 4) ^ 2 * (1 / 2 - u) + 2 * (u - 1 / 4) ^ 3) := by fun_prop
      have hden_cont : Continuous (fun u : ℝ => (1 / 2 - u) ^ 3) := by fun_prop
      have hc : ContinuousAt (fun u : ℝ => 4 + (6 * (u - 1 / 4) * (1 / 2 - u) ^ 2 +
          6 * (u - 1 / 4) ^ 2 * (1 / 2 - u) + 2 * (u - 1 / 4) ^ 3) /
            (1 / 2 - u) ^ 3) t :=
        continuousAt_const.add
          (hnum_cont.continuousAt.div hden_cont.continuousAt (pow_ne_zero 3 hsub_pos.ne'))
      exact (hc.congr heq).continuousWithinAt

private lemma continuousOn_psiCE' : ContinuousOn psiCE' (Set.Ioo 0 1) := by
  intro x hx
  rcases lt_trichotomy x (1 / 2) with hlt | rfl | hgt
  · have hlt' : x ∈ Set.Iio (1 / 2 : ℝ) := hlt
    have heq : (fun y => -gCE' (1 / 2 - y)) =ᶠ[nhds x] psiCE' := by
      filter_upwards [isOpen_Iio.mem_nhds hlt'] with y hy
      have hy' : y < 1 / 2 := hy
      simp only [psiCE', hy'.le, ↓reduceIte]
    have hmem : 1 / 2 - x ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith [hx.1]⟩
    have hc : ContinuousAt (fun y => -gCE' (1 / 2 - y)) x :=
      ((continuousOn_gCE'.continuousAt
        (Filter.mem_of_superset (Ioo_mem_nhds hmem.1 hmem.2) Set.Ioo_subset_Ico_self)).comp
        (continuousAt_const.sub continuousAt_id)).neg
    exact (hc.congr heq).continuousWithinAt
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp
      (continuousOn_gCE' 0 ⟨le_rfl, by norm_num⟩) ε hε
    refine ⟨min (1 / 4) δ, lt_min (by norm_num) hδ_pos, fun y _ hy_dist => ?_⟩
    rw [Real.dist_eq] at hy_dist ⊢
    simp only [psiCE', le_rfl, ↓reduceIte, sub_self]
    have hy_lo : 1 / 4 < y := by
      have := (abs_lt.mp hy_dist).1; linarith [min_le_left (1 / 4 : ℝ) δ]
    have hy_hi : y < 3 / 4 := by
      have := (abs_lt.mp hy_dist).2; linarith [min_le_left (1 / 4 : ℝ) δ]
    have hy_d : |y - 1 / 2| < δ := lt_of_lt_of_le hy_dist (min_le_right _ _)
    rcases le_or_gt y (1 / 2) with hy_le | hy_gt
    · simp only [hy_le, ↓reduceIte]
      have hres := hδ (x := 1 / 2 - y) ⟨by linarith, by linarith⟩
        (by rw [Real.dist_eq, sub_zero, abs_sub_comm]; exact hy_d)
      rw [Real.dist_eq] at hres
      rw [neg_sub_neg, abs_sub_comm]; exact hres
    · simp only [not_le.mpr hy_gt, ↓reduceIte]
      have hres := hδ (x := y - 1 / 2) ⟨by linarith, by linarith⟩
        (by rw [Real.dist_eq, sub_zero]; exact hy_d)
      rw [Real.dist_eq] at hres
      rw [neg_sub_neg, abs_sub_comm]; exact hres
  · have hgt' : x ∈ Set.Ioi (1 / 2 : ℝ) := hgt
    have heq : (fun y => -gCE' (y - 1 / 2)) =ᶠ[nhds x] psiCE' := by
      filter_upwards [isOpen_Ioi.mem_nhds hgt'] with y hy
      have hy' : 1 / 2 < y := hy
      simp only [psiCE', not_le.mpr hy', ↓reduceIte]
    have hmem : x - 1 / 2 ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith [hx.2]⟩
    have hcont_g : ContinuousAt gCE' (x - 1 / 2) :=
      continuousOn_gCE'.continuousAt
        (Filter.mem_of_superset (Ioo_mem_nhds hmem.1 hmem.2) Set.Ioo_subset_Ico_self)
    have hcont_sub : ContinuousAt (fun y : ℝ => y - 1 / 2) x := by fun_prop
    have hc : ContinuousAt (fun y => -gCE' (y - 1 / 2)) x :=
      (hcont_g.comp (f := fun y : ℝ => y - 1 / 2) hcont_sub).neg
    exact (hc.congr heq).continuousWithinAt

/-- Concrete $\mathcal{C}^2$ regularizer in $\mathbf{SSC}$ whose link map $\Psi$ is affine of
slope $-4$ on $[1/4, 3/8]$, producing an uncountable preimage of $1/2$ for $a = 4$. -/
noncomputable def uncountableFiberReg (p : ℝ × ℝ) : ℝ :=
  let t : ℝ := |p.1 - p.2| / 2
  if t < 1 / 8 then 2 * t ^ 2 + (20 / 3) * (1 / 8 - t) ^ 3 - 40 * (1 / 8 - t) ^ 4 - 5 / 1536
  else if t ≤ 1 / 4 then 2 * t ^ 2 - 5 / 1536
  else 2 * t ^ 2 - 5 / 1536 + (t - 1 / 4) ^ 3 / (1 / 2 - t)

private lemma auxReg_uncountableFiberReg : auxReg uncountableFiberReg = rCE := by
  ext x
  dsimp only [auxReg_apply, uncountableFiberReg, rCE, GCE]
  have hid : |x - (1 - x)| / 2 = |x - 1 / 2| := by
    rw [show x - (1 - x) = 2 * (x - 1 / 2) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
  rw [hid]
  rcases le_or_gt x (1 / 2) with hle | hgt
  · simp only [hle, ↓reduceIte, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
  · simp only [not_le.mpr hgt, ↓reduceIte, abs_of_pos (sub_pos.mpr hgt)]

/-- **Counterexample to unamended Theorem 7.3(2)**: `uncountableFiberReg` belongs to
$\mathbf{SSC}$ and satisfies $4 > -2\Psi'(1/2) = 3$, yet `symmForelMap uncountableFiberReg 4` maps
every point of $[1/4, 3/8]$ directly to $1/2$, so the set of trajectories reaching $1/2$ is
uncountable. -/
theorem errata_theorem_7_3_uncountable_preimage_half :
    IsSSCRegularizer uncountableFiberReg ∧
    (4 : ℝ) > -2 * deriv (psiOf uncountableFiberReg) (1 / 2) ∧
    (∀ x ∈ Set.Icc (1 / 4 : ℝ) (3 / 8), symmForelMap uncountableFiberReg 4 x = 1 / 2) ∧
    ¬ {x ∈ Set.Ioo (0 : ℝ) 1 |
        ∃ N : ℕ, (symmForelMap uncountableFiberReg 4)^[N] x = 1 / 2}.Countable := by
  have haux : auxReg uncountableFiberReg = rCE := auxReg_uncountableFiberReg
  have hr_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, deriv rCE x = -psiCE x := fun x hx =>
    (hasDerivAt_rCE hx).deriv
  have hpsi_C1 : ContDiffOn ℝ 1 psiCE (Set.Ioo 0 1) := by
    rw [contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn]
    refine ⟨fun x hx => (hasDerivAt_psiCE hx).differentiableAt.differentiableWithinAt, ?_⟩
    have heq : Set.EqOn (derivWithin psiCE (Set.Ioo 0 1)) psiCE' (Set.Ioo 0 1) := fun x hx => by
      rw [derivWithin_of_isOpen isOpen_Ioo hx, (hasDerivAt_psiCE hx).deriv]
    exact continuousOn_psiCE'.congr heq
  have hr_C2 : ContDiffOn ℝ 2 rCE (Set.Ioo 0 1) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl,
      contDiffOn_succ_iff_derivWithin isOpen_Ioo.uniqueDiffOn]
    refine ⟨fun x hx => (hasDerivAt_rCE hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have heq : Set.EqOn (derivWithin rCE (Set.Ioo 0 1)) (fun x => -psiCE x) (Set.Ioo 0 1) :=
      fun x hx => by rw [derivWithin_of_isOpen isOpen_Ioo hx, hr_deriv x hx]
    exact (contDiffOn_congr heq).mpr hpsi_C1.neg
  have hreg_eq : Set.EqOn uncountableFiberReg (rCE ∘ fun p : ℝ × ℝ => (1 + p.1 - p.2) / 2)
      (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    dsimp only [uncountableFiberReg, Function.comp_apply, rCE, GCE]
    have hdiff : |(x - y) / 2| = |x - y| / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hid : 1 / 2 - (1 + x - y) / 2 = -(x - y) / 2 := by ring
    have hid2 : (1 + x - y) / 2 - 1 / 2 = (x - y) / 2 := by ring
    rcases le_or_gt x y with hxy | hyx
    · simp only [show (1 + x - y) / 2 ≤ 1 / 2 by linarith, ↓reduceIte,
        abs_of_nonpos (sub_nonpos.mpr hxy), neg_div, hid]
    · simp only [show ¬ ((1 + x - y) / 2 ≤ 1 / 2) by linarith, ↓reduceIte,
        abs_of_pos (sub_pos.mpr hyx), hid2]
  have hreg_C2 : ContDiffOn ℝ 2 uncountableFiberReg (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) := by
    have haff : ContDiff ℝ 2 (fun p : ℝ × ℝ => (1 + p.1 - p.2) / 2) := by fun_prop
    refine (hr_C2.comp haff.contDiffOn ?_).congr hreg_eq
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  have hsymm : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      uncountableFiberReg (y, x) = uncountableFiberReg (x, y) := by
    intro x _ y _
    dsimp only [uncountableFiberReg]
    rw [abs_sub_comm]
  have hderiv2_r : ∀ x ∈ Set.Ioo (0 : ℝ) 1, iteratedDeriv 2 rCE x = -psiCE' x := by
    intro x hx
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    have heq : (fun y => -psiCE y) =ᶠ[nhds x] deriv rCE := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using (hr_deriv y hy).symm
    rw [← heq.deriv_eq]
    exact (hasDerivAt_psiCE hx).neg.deriv
  have hconv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < iteratedDeriv 2 (auxReg uncountableFiberReg) x := by
    intro x hx
    rw [haux, hderiv2_r x hx]
    dsimp only [psiCE']
    split_ifs
    · exact neg_pos.mpr (neg_lt_zero.mpr (gCE'_pos ⟨by linarith, by linarith [hx.1]⟩))
    · exact neg_pos.mpr (neg_lt_zero.mpr (gCE'_pos ⟨by linarith, by linarith [hx.2]⟩))
  have hsteep : Filter.Tendsto (deriv (auxReg uncountableFiberReg))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot := by
    rw [haux]
    have heq : (fun x : ℝ => -(4 * (1 / 2 - x) +
        (3 * ((1 / 2 - x) - 1 / 4) ^ 2 * (1 / 2 - (1 / 2 - x)) +
          ((1 / 2 - x) - 1 / 4) ^ 3) / (1 / 2 - (1 / 2 - x)) ^ 2)) =ᶠ[
            nhdsWithin 0 (Set.Ioi 0)] deriv rCE := by
      have hIoo : Set.Ioo (0 : ℝ) (1 / 4) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
        Filter.inter_mem self_mem_nhdsWithin
          (mem_nhdsWithin_of_mem_nhds ((isOpen_Iio (a := (1 / 4 : ℝ))).mem_nhds (by norm_num)))
      filter_upwards [hIoo] with x hx
      rw [hr_deriv x ⟨hx.1, by linarith [hx.2]⟩]
      simp only [psiCE, gCE, show x ≤ 1 / 2 by linarith [hx.2],
        show ¬ (1 / 2 - x < 1 / 8) by linarith [hx.2],
        show ¬ (1 / 2 - x ≤ 1 / 4) by linarith [hx.2], ↓reduceIte]
    have hlim : Filter.Tendsto
        (fun x : ℝ => -(4 * (1 / 2 - x) +
          (3 * ((1 / 2 - x) - 1 / 4) ^ 2 * (1 / 2 - (1 / 2 - x)) +
            ((1 / 2 - x) - 1 / 4) ^ 3) / (1 / 2 - (1 / 2 - x)) ^ 2))
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot := by
      refine Filter.tendsto_neg_atTop_atBot.comp ?_
      have h1 : Filter.Tendsto (fun x : ℝ => 4 * (1 / 2 - x))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := by
        have hc : Continuous (fun x : ℝ => 4 * (1 / 2 - x)) := by continuity
        convert hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds using 2; norm_num
      have h2a : Filter.Tendsto
          (fun x : ℝ => 3 * ((1 / 2 - x) - 1 / 4) ^ 2 * (1 / 2 - (1 / 2 - x)) +
            ((1 / 2 - x) - 1 / 4) ^ 3)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 64)) := by
        have hc : Continuous
            (fun x : ℝ => 3 * ((1 / 2 - x) - 1 / 4) ^ 2 * (1 / 2 - (1 / 2 - x)) +
              ((1 / 2 - x) - 1 / 4) ^ 3) := by continuity
        convert hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds using 2; norm_num
      have h2b : Filter.Tendsto (fun x : ℝ => (x ^ 2)⁻¹)
          (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
        have hsq : Filter.Tendsto (fun x : ℝ => x ^ 2)
            (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, by
            filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x); exact pow_pos hx 2⟩
          have hc : Continuous (fun x : ℝ => x ^ 2) := by continuity
          convert hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds using 2; norm_num
        exact tendsto_inv_nhdsGT_zero.comp hsq
      have h2 := h2a.pos_mul_atTop (by norm_num : (0 : ℝ) < 1 / 64) h2b
      exact h1.add_atTop (h2.congr fun x => by simp only [sub_sub_cancel]; ring)
    exact hlim.congr' heq
  have hSSC : IsSSCRegularizer uncountableFiberReg := ⟨hreg_C2, hsymm, hconv, hsteep⟩
  have hpsi_eq : ∀ x ∈ Set.Ioo (0 : ℝ) 1, psiOf uncountableFiberReg x = psiCE x := by
    intro x hx
    rw [psiOf_apply, haux, hr_deriv x hx, neg_neg]
  have hpsi_deriv_half : deriv (psiOf uncountableFiberReg) (1 / 2) = -3 / 2 := by
    have hhalf_oo : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have heq : psiCE =ᶠ[nhds (1 / 2 : ℝ)] psiOf uncountableFiberReg := by
      filter_upwards [isOpen_Ioo.mem_nhds hhalf_oo] with y hy using (hpsi_eq y hy).symm
    rw [← heq.deriv_eq, (hasDerivAt_psiCE hhalf_oo).deriv]
    simp only [psiCE', le_rfl, ↓reduceIte, sub_self, gCE'_zero]; norm_num
  have hmap_Icc : ∀ x ∈ Set.Icc (1 / 4 : ℝ) (3 / 8),
      symmForelMap uncountableFiberReg 4 x = 1 / 2 := by
    intro x hx
    have hx_oo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hhalf_oo : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hpsi_x : psiOf uncountableFiberReg x = 2 - 4 * x := by
      rw [hpsi_eq x hx_oo]
      simp only [psiCE, gCE, show x ≤ 1 / 2 by linarith [hx.2],
        show ¬ (1 / 2 - x < 1 / 8) by linarith [hx.2],
        show 1 / 2 - x ≤ 1 / 4 by linarith [hx.1], ↓reduceIte]
      ring
    have hpsi_half : psiOf uncountableFiberReg (1 / 2) = 0 := by
      rw [hpsi_eq (1 / 2) hhalf_oo]
      simp only [psiCE, le_rfl, ↓reduceIte, sub_self, gCE_zero]
    have harg : psiOf uncountableFiberReg x + 4 * (x - 1 / 2) =
        psiOf uncountableFiberReg (1 / 2) := by
      rw [hpsi_x, hpsi_half]; ring
    rw [symmForelMap_apply, forelMap_of_mem_Ioo _ _ _ hx_oo, harg, hSSC.psiInv_psiOf hhalf_oo]
  refine ⟨hSSC, by linarith, hmap_Icc, fun hcount => ?_⟩
  have hsub : Set.Icc (1 / 4 : ℝ) (3 / 8) ⊆
      {x ∈ Set.Ioo (0 : ℝ) 1 | ∃ N : ℕ, (symmForelMap uncountableFiberReg 4)^[N] x = 1 / 2} :=
    fun x hx => ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨1, hmap_Icc x hx⟩⟩
  have hzero : MeasureTheory.volume (Set.Icc (1 / 4 : ℝ) (3 / 8)) = 0 :=
    (hcount.mono hsub).measure_zero _
  rw [Real.volume_Icc] at hzero
  norm_num at hzero

/-! ### Counterexample 2 to Theorem 7.3(2): Repelling Period-2 Orbit Under Finite Fibers -/

/-- Smooth (polynomial-perturbed log-barrier) symmetric regularizer
$R(p) = -\log p_1 - \log p_2 - 400((p_1 - p_2)/2)^6 + 2600((p_1 - p_2)/2)^8$, which belongs to
$\mathbf{SSC}$ and has finite point fibers at every $a \in \mathbb{R}$, yet for
$a = 161/10 > -2\Psi'(1/2) = 16$ exhibits a repelling period-$2$ orbit $\{\sigma, 1 - \sigma\}$.
-/
noncomputable def repellingPeriodTwoReg (p : ℝ × ℝ) : ℝ :=
  logBarrierReg p - 400 * ((p.1 - p.2) / 2) ^ 6 + 2600 * ((p.1 - p.2) / 2) ^ 8

theorem auxReg_repellingPeriodTwoReg (x : ℝ) :
    auxReg repellingPeriodTwoReg x =
      -Real.log x - Real.log (1 - x) - 400 * (1 / 2 - x) ^ 6 + 2600 * (1 / 2 - x) ^ 8 := by
  simp only [auxReg_apply, repellingPeriodTwoReg, logBarrierReg_apply]
  have hid : (x - (1 - x)) / 2 = -(1 / 2 - x) := by ring
  rw [hid, show (-(1 / 2 - x)) ^ 6 = (1 / 2 - x) ^ 6 by ring,
    show (-(1 / 2 - x)) ^ 8 = (1 / 2 - x) ^ 8 by ring]

private theorem hasDerivAt_auxReg_repellingPeriodTwoReg {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (auxReg repellingPeriodTwoReg)
      (-1 / x + 1 / (1 - x) + 2400 * (1 / 2 - x) ^ 5 - 20800 * (1 / 2 - x) ^ 7) x := by
  have hx0 : x ≠ 0 := hx.1.ne'
  have h1x0 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hlog1 : HasDerivAt (fun y : ℝ => -Real.log y) (-1 / x) x := by
    have h : HasDerivAt (fun y : ℝ => -Real.log y) (-(x⁻¹)) x := (Real.hasDerivAt_log hx0).neg
    convert h using 1; ring
  have hlog2 : HasDerivAt (fun y : ℝ => Real.log (1 - y)) (-1 / (1 - x)) x := by
    have hsub : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    exact (hsub.log h1x0).congr_deriv (by ring)
  have ht : HasDerivAt (fun y : ℝ => 1 / 2 - y) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub (1 / 2 : ℝ)
  have hp6 : HasDerivAt (fun y : ℝ => 400 * (1 / 2 - y) ^ 6)
      (-2400 * (1 / 2 - x) ^ 5) x := by
    convert (ht.pow 6).const_mul (400 : ℝ) using 1; simp only [Nat.cast_ofNat]; ring
  have hp8 : HasDerivAt (fun y : ℝ => 2600 * (1 / 2 - y) ^ 8)
      (-20800 * (1 / 2 - x) ^ 7) x := by
    convert (ht.pow 8).const_mul (2600 : ℝ) using 1; simp only [Nat.cast_ofNat]; ring
  have hcomb : HasDerivAt
      (fun y : ℝ => -Real.log y - Real.log (1 - y) - 400 * (1 / 2 - y) ^ 6 +
        2600 * (1 / 2 - y) ^ 8)
      (-1 / x - -1 / (1 - x) - -2400 * (1 / 2 - x) ^ 5 + -20800 * (1 / 2 - x) ^ 7) x :=
    ((hlog1.sub hlog2).sub hp6).add hp8
  refine (hcomb.congr_deriv (by ring)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y => ?_)
  exact auxReg_repellingPeriodTwoReg y

theorem deriv_auxReg_repellingPeriodTwoReg {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (auxReg repellingPeriodTwoReg) x =
      -1 / x + 1 / (1 - x) + 2400 * (1 / 2 - x) ^ 5 - 20800 * (1 / 2 - x) ^ 7 :=
  (hasDerivAt_auxReg_repellingPeriodTwoReg hx).deriv

theorem psiOf_repellingPeriodTwoReg {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    psiOf repellingPeriodTwoReg x =
      1 / x - 1 / (1 - x) - 2400 * (1 / 2 - x) ^ 5 + 20800 * (1 / 2 - x) ^ 7 := by
  rw [psiOf_apply, deriv_auxReg_repellingPeriodTwoReg hx]; ring

theorem iteratedDeriv_two_auxReg_repellingPeriodTwoReg {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    iteratedDeriv 2 (auxReg repellingPeriodTwoReg) x =
      1 / x ^ 2 + 1 / (1 - x) ^ 2 - 12000 * (1 / 2 - x) ^ 4 + 145600 * (1 / 2 - x) ^ 6 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have hx0 : x ≠ 0 := hx.1.ne'
  have h1x0 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have h1 : HasDerivAt (fun y : ℝ => -1 / y) (1 / x ^ 2) x := by
    have hi : HasDerivAt (fun y : ℝ => y⁻¹) (-1 / x ^ 2) x := (hasDerivAt_id x).inv hx0
    refine (hi.neg.congr_deriv (by ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => by simp only [neg_div, one_div]; rfl)
  have h2 : HasDerivAt (fun y : ℝ => 1 / (1 - y)) (1 / (1 - x) ^ 2) x := by
    have hs : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    have hinv : HasDerivAt (fun y : ℝ => (1 - y)⁻¹) (-(-1) / (1 - x) ^ 2) x := hs.inv h1x0
    refine (hinv.congr_deriv (by ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => by simp only [one_div])
  have ht : HasDerivAt (fun y : ℝ => 1 / 2 - y) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub (1 / 2 : ℝ)
  have hp5 : HasDerivAt (fun y : ℝ => 2400 * (1 / 2 - y) ^ 5)
      (-12000 * (1 / 2 - x) ^ 4) x := by
    convert (ht.pow 5).const_mul (2400 : ℝ) using 1; simp only [Nat.cast_ofNat]; ring
  have hp7 : HasDerivAt (fun y : ℝ => 20800 * (1 / 2 - y) ^ 7)
      (-145600 * (1 / 2 - x) ^ 6) x := by
    convert (ht.pow 7).const_mul (20800 : ℝ) using 1; simp only [Nat.cast_ofNat]; ring
  have hcomb : HasDerivAt
      (fun y : ℝ => -1 / y + 1 / (1 - y) + 2400 * (1 / 2 - y) ^ 5 - 20800 * (1 / 2 - y) ^ 7)
      (1 / x ^ 2 + 1 / (1 - x) ^ 2 + -12000 * (1 / 2 - x) ^ 4 - -145600 * (1 / 2 - x) ^ 6) x :=
    ((h1.add h2).add hp5).sub hp7
  have hcomb' : HasDerivAt
      (fun y : ℝ => -1 / y + 1 / (1 - y) + 2400 * (1 / 2 - y) ^ 5 - 20800 * (1 / 2 - y) ^ 7)
      (1 / x ^ 2 + 1 / (1 - x) ^ 2 - 12000 * (1 / 2 - x) ^ 4 + 145600 * (1 / 2 - x) ^ 6) x :=
    hcomb.congr_deriv (by ring)
  have heq : deriv (auxReg repellingPeriodTwoReg) =ᶠ[nhds x]
      fun y : ℝ => -1 / y + 1 / (1 - y) + 2400 * (1 / 2 - y) ^ 5 -
        20800 * (1 / 2 - y) ^ 7 := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using
      deriv_auxReg_repellingPeriodTwoReg hy
  exact (hcomb'.congr_of_eventuallyEq heq).deriv

private theorem inv_sq_add_one_sub_inv_sq_ge {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    8 + 96 * (1 / 2 - x) ^ 2 ≤ 1 / x ^ 2 + 1 / (1 - x) ^ 2 := by
  let t : ℝ := 1 / 2 - x
  let s : ℝ := t ^ 2
  have hs_nn : 0 ≤ s := sq_nonneg t
  have hs_lt : s < 1 / 4 := by
    have hprod : x * (1 - x) = 1 / 4 - s := by dsimp [s, t]; ring
    have hpos : 0 < x * (1 - x) := mul_pos hx.1 (sub_pos.mpr hx.2)
    linarith
  have hden_pos : 0 < (x * (1 - x)) ^ 2 := sq_pos_of_pos (mul_pos hx.1 (sub_pos.mpr hx.2))
  have hdiff : 1 / x ^ 2 + 1 / (1 - x) ^ 2 - (8 + 96 * (1 / 2 - x) ^ 2) =
      8 * ((1 / 2 - x) ^ 2) ^ 2 * (5 - 12 * (1 / 2 - x) ^ 2) / (x * (1 - x)) ^ 2 := by
    have hx0 : x ≠ 0 := hx.1.ne'
    have h1x0 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
    field_simp [hx0, h1x0]
    ring
  have h5_12 : 0 ≤ 5 - 12 * (1 / 2 - x) ^ 2 := by
    change 0 ≤ 5 - 12 * s; linarith
  have hnn : 0 ≤ 8 * ((1 / 2 - x) ^ 2) ^ 2 * (5 - 12 * (1 / 2 - x) ^ 2) /
      (x * (1 - x)) ^ 2 := by positivity
  linarith

private theorem iteratedDeriv_two_auxReg_repellingPeriodTwoReg_pos {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    0 < iteratedDeriv 2 (auxReg repellingPeriodTwoReg) x := by
  rw [iteratedDeriv_two_auxReg_repellingPeriodTwoReg hx]
  have hlow := inv_sq_add_one_sub_inv_sq_ge hx
  set s : ℝ := (1 / 2 - x) ^ 2
  have hs_nn : 0 ≤ s := sq_nonneg _
  have h8 : 8 + 96 * s - 12000 * s ^ 2 + 145600 * s ^ 3 ≤
      1 / x ^ 2 + 1 / (1 - x) ^ 2 - 12000 * (1 / 2 - x) ^ 4 + 145600 * (1 / 2 - x) ^ 6 := by
    have hp4 : s ^ 2 = (1 / 2 - x) ^ 4 := by dsimp [s]; ring
    have hp6 : s ^ 3 = (1 / 2 - x) ^ 6 := by dsimp [s]; ring
    linarith
  have hpoly : 0 < 8 + 96 * s - 12000 * s ^ 2 + 145600 * s ^ 3 := by
    rcases le_or_gt s (1 / 10) with hs_le | hs_gt
    · have hid : 8 + 96 * s - 12000 * s ^ 2 + 145600 * s ^ 3 =
          (145600 * s + 2560) * (s - 1 / 20) ^ 2 + (8 / 5 - 12 * s) := by ring
      rw [hid]
      have hsq : 0 ≤ (145600 * s + 2560) * (s - 1 / 20) ^ 2 := by positivity
      linarith
    · have hcube : 0 ≤ 145600 * s ^ 3 - 12000 * s ^ 2 := by
        have hfac : 145600 * s ^ 3 - 12000 * s ^ 2 = s ^ 2 * (145600 * s - 12000) := by ring
        rw [hfac]
        exact mul_nonneg (sq_nonneg s) (by linarith)
      linarith
  linarith

/-- `repellingPeriodTwoReg` belongs to $\mathbf{SSC}$. -/
theorem isSSCRegularizer_repellingPeriodTwoReg :
    IsSSCRegularizer repellingPeriodTwoReg := by
  refine ⟨?_, ?_, fun _ hx => iteratedDeriv_two_auxReg_repellingPeriodTwoReg_pos hx, ?_⟩
  · have hlb : ContDiffOn ℝ 2 logBarrierReg (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) :=
      isSSCRegularizer_logBarrierReg.contDiffOn
    have hp : ContDiff ℝ 2 (fun p : ℝ × ℝ =>
        -400 * ((p.1 - p.2) / 2) ^ 6 + 2600 * ((p.1 - p.2) / 2) ^ 8) := by fun_prop
    refine (hlb.add hp.contDiffOn).congr fun p _ => ?_
    dsimp [repellingPeriodTwoReg]; ring
  · intro x _ y _
    dsimp only [repellingPeriodTwoReg]
    have hlb : logBarrierReg (y, x) = logBarrierReg (x, y) := by
      simp only [logBarrierReg_apply]; ring
    have hid : (y - x) / 2 = -((x - y) / 2) := by ring
    rw [hlb, hid, show (-((x - y) / 2)) ^ 6 = ((x - y) / 2) ^ 6 by ring,
      show (-((x - y) / 2)) ^ 8 = ((x - y) / 2) ^ 8 by ring]
  · have hlb_lim : Filter.Tendsto (deriv (auxReg logBarrierReg))
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot :=
      isSSCRegularizer_logBarrierReg.tendsto_deriv_auxReg_zero
    have hpoly_lim : Filter.Tendsto
        (fun x : ℝ => 2400 * (1 / 2 - x) ^ 5 - 20800 * (1 / 2 - x) ^ 7)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (2400 * (1 / 2 - 0) ^ 5 - 20800 * (1 / 2 - 0) ^ 7)) := by
      have hc : Continuous (fun x : ℝ =>
          2400 * (1 / 2 - x) ^ 5 - 20800 * (1 / 2 - x) ^ 7) := by continuity
      exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have heq : (fun x : ℝ => deriv (auxReg logBarrierReg) x +
        (2400 * (1 / 2 - x) ^ 5 - 20800 * (1 / 2 - x) ^ 7)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        deriv (auxReg repellingPeriodTwoReg) := by
      have hIoo : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
        Filter.inter_mem self_mem_nhdsWithin
          (mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds zero_lt_one))
      filter_upwards [hIoo] with x hx
      rw [deriv_auxReg_repellingPeriodTwoReg hx, deriv_auxReg_logBarrierReg hx]; ring
    exact (hlb_lim.atBot_add hpoly_lim).congr' heq

private lemma deriv_psiOf_repellingPeriodTwoReg {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (psiOf repellingPeriodTwoReg) x =
      -(1 / x ^ 2 + 1 / (1 - x) ^ 2 - 12000 * (1 / 2 - x) ^ 4 + 145600 * (1 / 2 - x) ^ 6) := by
  have h1 := IsSSCRegularizer.deriv_psiOf (R := repellingPeriodTwoReg) x
  rw [iteratedDeriv_two_auxReg_repellingPeriodTwoReg hx] at h1
  exact h1

private lemma neg_two_mul_deriv_psiOf_repellingPeriodTwoReg_half :
    -2 * deriv (psiOf repellingPeriodTwoReg) (1 / 2) = 16 := by
  rw [deriv_psiOf_repellingPeriodTwoReg ⟨by norm_num, by norm_num⟩]; norm_num

private lemma finite_fiber_symmForelMap_repellingPeriodTwoReg (a y : ℝ) :
    ((symmForelMap repellingPeriodTwoReg a) ⁻¹' {y} ∩ Set.Ioo (0 : ℝ) 1).Finite := by
  by_cases hy : y ∈ Set.Ioo (0 : ℝ) 1
  · let c : ℝ := psiOf repellingPeriodTwoReg y
    let tPoly : Polynomial ℝ := Polynomial.C (1 / 2 : ℝ) - Polynomial.X
    let P : Polynomial ℝ :=
      (1 - Polynomial.C 2 * Polynomial.X) +
      Polynomial.X * (1 - Polynomial.X) *
        (-Polynomial.C 2400 * tPoly ^ 5 + Polynomial.C 20800 * tPoly ^ 7 +
          Polynomial.C a * (Polynomial.X - Polynomial.C (1 / 2 : ℝ)) - Polynomial.C c)
    have hP0 : P.eval 0 = 1 := by
      dsimp [P, tPoly]
      simp
    have hP_ne : P ≠ 0 := by
      intro h0
      have : P.eval 0 = 0 := by rw [h0, Polynomial.eval_zero]
      linarith [hP0]
    have hsub : (symmForelMap repellingPeriodTwoReg a) ⁻¹' {y} ∩ Set.Ioo (0 : ℝ) 1 ⊆
        {x : ℝ | P.eval x = 0} := by
      rintro x ⟨hx_pre, hx_Ioo⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, symmForelMap_apply] at hx_pre
      have hpsi : psiOf repellingPeriodTwoReg x + a * (x - 1 / 2) = c := by
        have hp := isSSCRegularizer_repellingPeriodTwoReg.psiOf_forelMap a (1 / 2) hx_Ioo
        rw [hx_pre] at hp; exact hp.symm
      rw [psiOf_repellingPeriodTwoReg hx_Ioo] at hpsi
      have hmul := congrArg (fun z : ℝ => x * (1 - x) * z) hpsi
      have hx0 : x ≠ 0 := hx_Ioo.1.ne'
      have h1x0 : 1 - x ≠ 0 := (sub_pos.mpr hx_Ioo.2).ne'
      have hpoly_eq : 1 - 2 * x + x * (1 - x) * (-2400 * (1 / 2 - x) ^ 5 +
          20800 * (1 / 2 - x) ^ 7 + a * (x - 1 / 2) - c) = 0 := by
        have hid : x * (1 - x) * (1 / x - 1 / (1 - x) - 2400 * (1 / 2 - x) ^ 5 +
            20800 * (1 / 2 - x) ^ 7 + a * (x - 1 / 2)) - x * (1 - x) * c = 0 :=
          sub_eq_zero.mpr hmul
        have hfrac : x * (1 - x) * (1 / x - 1 / (1 - x)) = 1 - 2 * x := by
          field_simp [hx0, h1x0]; ring
        have hexp : (1 - 2 * x) + x * (1 - x) * (-2400 * (1 / 2 - x) ^ 5 +
            20800 * (1 / 2 - x) ^ 7 + a * (x - 1 / 2) - c) =
            (x * (1 - x) * (1 / x - 1 / (1 - x) - 2400 * (1 / 2 - x) ^ 5 +
              20800 * (1 / 2 - x) ^ 7 + a * (x - 1 / 2)) - x * (1 - x) * c) +
            ((1 - 2 * x) - x * (1 - x) * (1 / x - 1 / (1 - x))) := by ring
        rw [hexp, hid, hfrac, sub_self, zero_add]
      change P.eval x = 0
      dsimp only [P, tPoly]
      simpa [one_div] using hpoly_eq
    exact ((P.roots.toFinset).finite_toSet).subset fun x hx => by
      have hx0 := hsub hx
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne,
        Polynomial.IsRoot]
      exact hx0
  · have hemp : (symmForelMap repellingPeriodTwoReg a) ⁻¹' {y} ∩ Set.Ioo (0 : ℝ) 1 = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨rfl, hx_Ioo⟩
      exact hy (isSSCRegularizer_repellingPeriodTwoReg.forelMap_mem_Ioo a (1 / 2) hx_Ioo)
    rw [hemp]; exact Set.finite_empty

/-- **Second counterexample to Theorem 7.3(2) (omitted `"attracting"` failure)**:
`repellingPeriodTwoReg` belongs to $\mathbf{SSC}$ and every interior point fiber of
$f_a = \text{symmForelMap repellingPeriodTwoReg } (161 / 10)$ is finite (hence countable), with
$a = 161/10 > -2\Psi'(1/2) = 16$. Nevertheless, $f_a$ possesses a **repelling** symmetric
period-$2$ orbit $\{\sigma, 1 - \sigma\}$ in $(0, 1)$ with $|(f_a^2)'(\sigma)| > 1$; in particular,
$\sigma$'s trajectory never hits $1/2$ and does not converge to any attracting period-$2$ orbit
$\{\tau, 1 - \tau\}$ (any orbit $\{\tau, 1 - \tau\}$ satisfying $|(f_a^2)'(\tau)| \le 1$). -/
theorem errata_theorem_7_3_repelling_period_two :
    IsSSCRegularizer repellingPeriodTwoReg ∧
    (∀ y : ℝ, ((symmForelMap repellingPeriodTwoReg (161 / 10)) ⁻¹' {y} ∩
      Set.Ioo (0 : ℝ) 1).Finite) ∧
    (161 / 10 : ℝ) > -2 * deriv (psiOf repellingPeriodTwoReg) (1 / 2) ∧
    ∃ σ ∈ Set.Ioo (3 / 8 : ℝ) (19 / 50),
      symmForelMap repellingPeriodTwoReg (161 / 10) σ = 1 - σ ∧
      symmForelMap repellingPeriodTwoReg (161 / 10) (1 - σ) = σ ∧
      Function.minimalPeriod (symmForelMap repellingPeriodTwoReg (161 / 10)) σ = 2 ∧
      (∀ N : ℕ, (symmForelMap repellingPeriodTwoReg (161 / 10))^[N] σ ≠ 1 / 2) ∧
      1 < |deriv ((symmForelMap repellingPeriodTwoReg (161 / 10))^[2]) σ| := by
  have hR := isSSCRegularizer_repellingPeriodTwoReg
  let a : ℝ := 161 / 10
  have ha_gt : a > -2 * deriv (psiOf repellingPeriodTwoReg) (1 / 2) := by
    dsimp [a]; rw [neg_two_mul_deriv_psiOf_repellingPeriodTwoReg_half]; norm_num
  have hleft_Ioo : (3 / 8 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hright_Ioo : (19 / 50 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let Φ : ℝ → ℝ := fun x => 2 * psiOf repellingPeriodTwoReg x + a * (x - 1 / 2)
  have hΦ_cont : ContinuousOn Φ (Set.Icc (3 / 8) (19 / 50)) :=
    (continuousOn_const.mul (hR.continuousOn_psiOf.mono fun x hx =>
      ⟨by linarith [hx.1], by linarith [hx.2]⟩)).add
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  have hΦ_left : Φ (3 / 8) < 0 := by
    dsimp only [Φ, a]
    rw [psiOf_repellingPeriodTwoReg hleft_Ioo]; norm_num
  have hΦ_right : 0 < Φ (19 / 50) := by
    dsimp only [Φ, a]
    rw [psiOf_repellingPeriodTwoReg hright_Ioo]; norm_num
  obtain ⟨σ, hσ_Icc, hσ_eq⟩ := intermediate_value_Icc
    (by norm_num : (3 / 8 : ℝ) ≤ 19 / 50) hΦ_cont ⟨hΦ_left.le, hΦ_right.le⟩
  have hσ_ne_l : σ ≠ 3 / 8 := by
    intro h; rw [h] at hσ_eq; linarith [hΦ_left]
  have hσ_ne_r : σ ≠ 19 / 50 := by
    intro h; rw [h] at hσ_eq; linarith [hΦ_right]
  have hσ_Ioo_sub : σ ∈ Set.Ioo (3 / 8 : ℝ) (19 / 50) :=
    ⟨lt_of_le_of_ne hσ_Icc.1 hσ_ne_l.symm, lt_of_le_of_ne hσ_Icc.2 hσ_ne_r⟩
  have hσ_Ioo_half : σ ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    ⟨by linarith [hσ_Ioo_sub.1], by linarith [hσ_Ioo_sub.2]⟩
  have hσ_Ioo : σ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hσ_Ioo_half.1, by linarith [hσ_Ioo_half.2]⟩
  have hσ_psi : 2 * psiOf repellingPeriodTwoReg σ = -a * (σ - 1 / 2) := by
    dsimp only [Φ] at hσ_eq; linarith
  have hσ_aux : symmAuxMap repellingPeriodTwoReg a σ = σ :=
    (hR.symmAuxMap_eq_self_iff hσ_Ioo).mpr hσ_psi
  have hσ_forel : symmForelMap repellingPeriodTwoReg a σ = 1 - σ := by
    change 1 - symmForelMap repellingPeriodTwoReg a σ = σ at hσ_aux; linarith
  have h1σ_forel : symmForelMap repellingPeriodTwoReg a (1 - σ) = σ := by
    rw [hR.symmForelMap_one_sub, hσ_forel, sub_sub_cancel]
  have hσ_mp : Function.minimalPeriod (symmForelMap repellingPeriodTwoReg a) σ = 2 := by
    have hp2 : Function.IsPeriodicPt (symmForelMap repellingPeriodTwoReg a) 2 σ := by
      change symmForelMap repellingPeriodTwoReg a (symmForelMap repellingPeriodTwoReg a σ) = σ
      rw [hσ_forel, h1σ_forel]
    have hnot1 : ¬ Function.IsFixedPt (symmForelMap repellingPeriodTwoReg a) σ := by
      intro hfix
      have : symmForelMap repellingPeriodTwoReg a σ = σ := hfix
      linarith [hσ_Ioo_half.2]
    have hle : Function.minimalPeriod (symmForelMap repellingPeriodTwoReg a) σ ≤ 2 :=
      hp2.minimalPeriod_le (by omega)
    have hpos : 0 < Function.minimalPeriod (symmForelMap repellingPeriodTwoReg a) σ :=
      hp2.minimalPeriod_pos (by omega)
    have hne1 : Function.minimalPeriod (symmForelMap repellingPeriodTwoReg a) σ ≠ 1 :=
      mt Function.minimalPeriod_eq_one_iff_isFixedPt.mp hnot1
    omega
  have hσ_ne_half : ∀ N : ℕ, (symmForelMap repellingPeriodTwoReg a)^[N] σ ≠ 1 / 2 := by
    intro N hN
    have hp2 : Function.IsPeriodicPt (symmForelMap repellingPeriodTwoReg a) 2 σ := by
      change symmForelMap repellingPeriodTwoReg a (symmForelMap repellingPeriodTwoReg a σ) = σ
      rw [hσ_forel, h1σ_forel]
    rcases Nat.even_or_odd N with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [← two_mul, show 2 * k = k * 2 by ring, (hp2.const_mul k).eq] at hN
      linarith [hσ_Ioo_half.2]
    · rw [show 2 * k + 1 = Nat.succ (2 * k) by rfl, Function.iterate_succ_apply',
        show 2 * k = k * 2 by ring, (hp2.const_mul k).eq, hσ_forel] at hN
      linarith [hσ_Ioo_half.2]
  have hderiv_psi_bd : -2 * deriv (psiOf repellingPeriodTwoReg) σ < a := by
    rw [deriv_psiOf_repellingPeriodTwoReg hσ_Ioo]
    have h1 : 1 / σ ^ 2 ≤ 64 / 9 := by
      have hs_sq : (9 / 64 : ℝ) ≤ σ ^ 2 := by nlinarith [hσ_Ioo_sub.1]
      rw [div_le_iff₀ (sq_pos_of_pos hσ_Ioo.1)]
      linarith
    have h2 : 1 / (1 - σ) ^ 2 ≤ 2500 / 961 := by
      have h1s : (31 / 50 : ℝ) ≤ 1 - σ := by linarith [hσ_Ioo_sub.2]
      have h1s_sq : (961 / 2500 : ℝ) ≤ (1 - σ) ^ 2 := by nlinarith
      rw [div_le_iff₀ (sq_pos_of_pos (sub_pos.mpr hσ_Ioo.2))]
      linarith
    have hs_lo : (9 / 625 : ℝ) ≤ (1 / 2 - σ) ^ 2 := by
      have ht_lo : (3 / 25 : ℝ) ≤ 1 / 2 - σ := by linarith [hσ_Ioo_sub.2]
      nlinarith
    have hs_hi : (1 / 2 - σ) ^ 2 ≤ 1 / 64 := by
      have ht_hi : 1 / 2 - σ ≤ 1 / 8 := by linarith [hσ_Ioo_sub.1]
      have ht_nn : 0 ≤ 1 / 2 - σ := by linarith [hσ_Ioo_sub.2]
      nlinarith
    have h4_lo : (81 / 390625 : ℝ) ≤ (1 / 2 - σ) ^ 4 := by
      rw [show (1 / 2 - σ) ^ 4 = ((1 / 2 - σ) ^ 2) ^ 2 by ring]
      nlinarith
    have h6_hi : (1 / 2 - σ) ^ 6 ≤ 1 / 262144 := by
      rw [show (1 / 2 - σ) ^ 6 = ((1 / 2 - σ) ^ 2) ^ 3 by ring]
      have h2_sq : ((1 / 2 - σ) ^ 2) ^ 2 ≤ (1 / 64) ^ 2 := by nlinarith
      nlinarith
    dsimp only [a]
    linarith
  have hd_psi_neg : deriv (psiOf repellingPeriodTwoReg) σ < 0 := hR.deriv_psiOf_neg hσ_Ioo
  have h1σ_Ioo : 1 - σ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hσ_Ioo.2], by linarith [hσ_Ioo.1]⟩
  have hderiv_one_sub :
      deriv (psiOf repellingPeriodTwoReg) (1 - σ) = deriv (psiOf repellingPeriodTwoReg) σ := by
    rw [deriv_psiOf_repellingPeriodTwoReg h1σ_Ioo, deriv_psiOf_repellingPeriodTwoReg hσ_Ioo]
    ring
  have hf_σ : HasDerivAt (symmForelMap repellingPeriodTwoReg a)
      ((deriv (psiOf repellingPeriodTwoReg) σ + a) /
        deriv (psiOf repellingPeriodTwoReg) σ) σ := by
    have h := hR.hasDerivAt_forelMap a (1 / 2) hσ_Ioo
    change HasDerivAt (forelMap repellingPeriodTwoReg a (1 / 2))
      ((deriv (psiOf repellingPeriodTwoReg) σ + a) /
        deriv (psiOf repellingPeriodTwoReg) (forelMap repellingPeriodTwoReg a (1 / 2) σ)) σ at h
    rw [show forelMap repellingPeriodTwoReg a (1 / 2) σ = 1 - σ from hσ_forel,
      hderiv_one_sub] at h
    exact h
  have hf_1σ : HasDerivAt (symmForelMap repellingPeriodTwoReg a)
      ((deriv (psiOf repellingPeriodTwoReg) σ + a) /
        deriv (psiOf repellingPeriodTwoReg) σ) (1 - σ) := by
    have h := hR.hasDerivAt_forelMap a (1 / 2) h1σ_Ioo
    change HasDerivAt (forelMap repellingPeriodTwoReg a (1 / 2))
      ((deriv (psiOf repellingPeriodTwoReg) (1 - σ) + a) /
        deriv (psiOf repellingPeriodTwoReg)
          (forelMap repellingPeriodTwoReg a (1 / 2) (1 - σ))) (1 - σ) at h
    rw [show forelMap repellingPeriodTwoReg a (1 / 2) (1 - σ) = σ from h1σ_forel,
      hderiv_one_sub] at h
    exact h
  have hf2_deriv : HasDerivAt ((symmForelMap repellingPeriodTwoReg a)^[2])
      (((deriv (psiOf repellingPeriodTwoReg) σ + a) /
        deriv (psiOf repellingPeriodTwoReg) σ) ^ 2) σ := by
    change HasDerivAt (fun x : ℝ => symmForelMap repellingPeriodTwoReg a
        (symmForelMap repellingPeriodTwoReg a x))
      (((deriv (psiOf repellingPeriodTwoReg) σ + a) /
        deriv (psiOf repellingPeriodTwoReg) σ) ^ 2) σ
    have hcomp := (hσ_forel.symm ▸ hf_1σ).comp σ hf_σ
    rwa [← sq] at hcomp
  have hratio : ((deriv (psiOf repellingPeriodTwoReg) σ + a) /
      deriv (psiOf repellingPeriodTwoReg) σ) < -1 := by
    have hnum : -deriv (psiOf repellingPeriodTwoReg) σ <
        deriv (psiOf repellingPeriodTwoReg) σ + a := by linarith
    have hdiv := (div_lt_div_right_of_neg hd_psi_neg).mpr hnum
    rwa [neg_div_self hd_psi_neg.ne] at hdiv
  have hsq_gt : 1 < ((deriv (psiOf repellingPeriodTwoReg) σ + a) /
      deriv (psiOf repellingPeriodTwoReg) σ) ^ 2 := by nlinarith
  refine ⟨hR, finite_fiber_symmForelMap_repellingPeriodTwoReg a, ha_gt, σ, hσ_Ioo_sub,
    hσ_forel, h1σ_forel, hσ_mp, hσ_ne_half, ?_⟩
  rw [hf2_deriv.deriv, abs_of_pos (by positivity)]
  exact hsq_gt

end Papers.arxiv_2102_07974
