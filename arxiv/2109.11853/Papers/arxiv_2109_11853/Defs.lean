module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark de Berg, Morteza Monemizadeh, Yu
   Zhong, "$k$-Center Clustering with Outliers in the Sliding-Window Model", arXiv:2109.11853,
   https://arxiv.org/abs/2109.11853. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.KCenter.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Sliding-Window $k$-Center Clustering with Outliers

Formalizes the foundational definitions and basic metric/combinatorial lemmas for
de Berg, Monemizadeh, and Zhong, *"$k$-Center Clustering with Outliers in the
Sliding-Window Model"* (`arXiv:2109.11853`, Sections 1 and 2).

## Main definitions

* `Papers.arxiv_2109_11853.DoublingSpace`: metric spaces of doubling dimension at most `d`.
* `Papers.arxiv_2109_11853.TimedPoint`: stream elements carrying a spatial point and arrival time.
* `Papers.arxiv_2109_11853.activePoints`, `ValidStream`, `HasSpreadBounds`: sliding-window stream
  model and spread bounds `Δ_min`, `Δ_max`.
* `Papers.arxiv_2109_11853.CoversWithOutliers`, `IsValidKCenterSolution`, `optRadius`:
  the $k$-center problem with `z` outliers and optimal radius `opt_{k,z}(P)`.
* `Papers.arxiv_2109_11853.diamWithOutliers`: the diameter problem with `z` outliers `diam_z(P)`.

## Main results

* `DoublingSpace.card_le_of_separated_subset_closedBall`: doubling-dimension packing bound for
  well-spread centers inside a ball.
* `DoublingSpace.isCompact_closedBall`: closed balls in a complete doubling space are compact.
* `optRadius_eq_zero_or_ge_half_dmin`: sharp lower bound
  `opt_{k,z}(P) = 0 ∨ Δ_min / 2 ≤ opt_{k,z}(P)`.
* `exists_optimal_cover_of_proper`: attainment of the optimal $k$-center solution in proper spaces.
* `optRadius_le_diamWithOutliers`: `opt_{k,z}(P) ≤ diam_z(P)` for `k ≥ 1`.
* `optRadius_le_cslib_optRadius`: connection to `Cslib.Algorithms.Lean.KCenter.optRadius`.
-/

public section

namespace Papers.arxiv_2109_11853

open Set

/-! ### Doubling dimension and packing bounds -/

/-- A metric space `X` has doubling dimension at most `d` (`0 ≤ d`) if every closed ball of
radius `r ≥ 0` can be covered by at most `2 ^ d` closed balls of radius `r / 2`
(`main.tex:245-247`). -/
structure DoublingSpace (X : Type*) [PseudoMetricSpace X] (d : ℝ) : Prop where
  /-- The doubling dimension is nonnegative. -/
  dim_nonneg : 0 ≤ d
  /-- Every closed ball of radius `r ≥ 0` is covered by at most `2 ^ d` closed balls of
  radius `r / 2`. -/
  cover_half : ∀ (x : X) (r : ℝ), 0 ≤ r →
    ∃ S : Finset X, (S.card : ℝ) ≤ (2 : ℝ) ^ d ∧
      Metric.closedBall x r ⊆ ⋃ c ∈ S, Metric.closedBall c (r / 2)

/-- Iterating the doubling property `m` times covers `closedBall x r` by at most `(2 ^ m) ^ d`
closed balls of radius `r / 2 ^ m`. -/
theorem DoublingSpace.cover_div_two_pow {X : Type*} [PseudoMetricSpace X] {d : ℝ}
    (hd : DoublingSpace X d) (x : X) {r : ℝ} (hr : 0 ≤ r) (m : ℕ) :
    ∃ S : Finset X, (S.card : ℝ) ≤ ((2 : ℝ) ^ m) ^ d ∧
      Metric.closedBall x r ⊆ ⋃ c ∈ S, Metric.closedBall c (r / (2 : ℝ) ^ m) := by
  classical
  induction m with
  | zero =>
    refine ⟨{x}, by simp, ?_⟩
    simp
  | succ m ih =>
    obtain ⟨S₁, hS₁_card, hS₁_cov⟩ := ih
    have hrm : 0 ≤ r / (2 : ℝ) ^ m := by positivity
    have hstep : ∀ c : X, ∃ T : Finset X, (T.card : ℝ) ≤ (2 : ℝ) ^ d ∧
        Metric.closedBall c (r / (2 : ℝ) ^ m) ⊆
          ⋃ c' ∈ T, Metric.closedBall c' (r / (2 : ℝ) ^ m / 2) :=
      fun c ↦ hd.cover_half c (r / (2 : ℝ) ^ m) hrm
    choose T hT_card hT_cov using hstep
    refine ⟨S₁.biUnion T, ?_, ?_⟩
    · have hcard_nat : (S₁.biUnion T).card ≤ ∑ c ∈ S₁, (T c).card := Finset.card_biUnion_le
      calc ((S₁.biUnion T).card : ℝ)
          ≤ (∑ c ∈ S₁, (T c).card : ℕ) := by exact_mod_cast hcard_nat
        _ = ∑ c ∈ S₁, ((T c).card : ℝ) := by push_cast; rfl
        _ ≤ ∑ _c ∈ S₁, (2 : ℝ) ^ d := Finset.sum_le_sum fun c _ ↦ hT_card c
        _ = (S₁.card : ℝ) * (2 : ℝ) ^ d := by simp
        _ ≤ ((2 : ℝ) ^ m) ^ d * (2 : ℝ) ^ d := by
            gcongr
        _ = ((2 : ℝ) ^ m * 2) ^ d := by
            rw [← Real.mul_rpow (by positivity) (by positivity)]
        _ = ((2 : ℝ) ^ (m + 1)) ^ d := by ring_nf
    · intro y hy
      have hy₁ := hS₁_cov hy
      simp only [mem_iUnion, exists_prop] at hy₁
      obtain ⟨c, hcS₁, hyc⟩ := hy₁
      have hy₂ := hT_cov c hyc
      simp only [mem_iUnion, exists_prop] at hy₂ ⊢
      obtain ⟨c', hc'T, hyc'⟩ := hy₂
      refine ⟨c', Finset.mem_biUnion.2 ⟨c, hcS₁, hc'T⟩, ?_⟩
      simpa [div_div, pow_succ] using hyc'

/-- Any `δ`-separated finite subset of `closedBall x₀ R` in a space of doubling dimension `d`
has cardinality at most `(max 1 (4 * R / δ)) ^ d`. -/
theorem DoublingSpace.card_le_of_separated_subset_closedBall {X : Type*} [PseudoMetricSpace X]
    {d : ℝ} (hd : DoublingSpace X d) {x₀ : X} {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ)
    {T : Finset X} (hT_sub : ∀ x ∈ T, x ∈ Metric.closedBall x₀ R)
    (hT_sep : (T : Set X).Pairwise fun x y ↦ δ < dist x y) :
    (T.card : ℝ) ≤ (max 1 (4 * R / δ)) ^ d := by
  classical
  by_cases hsmall : 2 * R < δ
  · have hcard : T.card ≤ 1 := by
      refine Finset.card_le_one.2 fun a ha b hb ↦ ?_
      by_contra hab
      have hsep : δ < dist a b := hT_sep ha hb hab
      have ha' : dist a x₀ ≤ R := Metric.mem_closedBall.1 (hT_sub a ha)
      have hb' : dist b x₀ ≤ R := Metric.mem_closedBall.1 (hT_sub b hb)
      have htri : dist a b ≤ 2 * R := by
        calc dist a b ≤ dist a x₀ + dist x₀ b := dist_triangle a x₀ b
          _ = dist a x₀ + dist b x₀ := by rw [dist_comm x₀ b]
          _ ≤ R + R := add_le_add ha' hb'
          _ = 2 * R := by ring
      linarith
    have h1 : (1 : ℝ) ≤ (max 1 (4 * R / δ)) ^ d :=
      Real.one_le_rpow (le_max_left 1 _) hd.dim_nonneg
    exact le_trans (by exact_mod_cast hcard) h1
  · push Not at hsmall
    have hratio_ge_one : 1 ≤ 2 * R / δ := by
      rw [one_le_div hδ]
      exact hsmall
    have hlog_nonneg : 0 ≤ Real.logb 2 (2 * R / δ) :=
      Real.logb_nonneg (by norm_num) hratio_ge_one
    set m : ℕ := Nat.floor (Real.logb 2 (2 * R / δ)) + 1
    have hm_gt : Real.logb 2 (2 * R / δ) < (m : ℝ) := by
      simp only [m, Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one _
    have hm_le : (m : ℝ) ≤ Real.logb 2 (2 * R / δ) + 1 := by
      simp only [m, Nat.cast_add, Nat.cast_one]
      linarith [Nat.floor_le hlog_nonneg]
    have htwo_pow_gt : 2 * R / δ < (2 : ℝ) ^ m := by
      have h1 : (2 : ℝ) ^ Real.logb 2 (2 * R / δ) = 2 * R / δ :=
        Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
      rw [← h1, ← Real.rpow_natCast]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hm_gt
    have htwo_pow_le : (2 : ℝ) ^ m ≤ 4 * R / δ := by
      have h1 : (2 : ℝ) ^ (Real.logb 2 (2 * R / δ) + 1) = 4 * R / δ := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one,
          Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
        ring
      rw [← h1, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hm_le
    have hrad_lt : R / (2 : ℝ) ^ m < δ / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have hmul := (div_lt_iff₀ hδ).1 htwo_pow_gt
      linarith
    obtain ⟨S, hS_card, hS_cov⟩ := hd.cover_div_two_pow x₀ hR m
    have hex : ∀ x : X, x ∈ T → ∃ c ∈ S, x ∈ Metric.closedBall c (R / (2 : ℝ) ^ m) := by
      intro x hx
      have hmem := hS_cov (hT_sub x hx)
      simpa only [mem_iUnion, exists_prop] using hmem
    let f : X → X := fun x ↦ if hx : x ∈ T then (hex x hx).choose else x₀
    have hf_maps : ∀ x ∈ T, f x ∈ S := by
      intro x hx
      simp only [f, hx, ↓reduceDIte]
      exact (hex x hx).choose_spec.1
    have hf_inj : Set.InjOn f T := by
      intro a ha b hb hfab
      have ha' : a ∈ T := Finset.mem_coe.1 ha
      have hb' : b ∈ T := Finset.mem_coe.1 hb
      by_contra hab
      have hca : a ∈ Metric.closedBall (f a) (R / (2 : ℝ) ^ m) := by
        simp only [f, ha', ↓reduceDIte]
        exact (hex a ha').choose_spec.2
      have hcb : b ∈ Metric.closedBall (f b) (R / (2 : ℝ) ^ m) := by
        simp only [f, hb', ↓reduceDIte]
        exact (hex b hb').choose_spec.2
      rw [← hfab] at hcb
      have hda : dist a (f a) ≤ R / (2 : ℝ) ^ m := Metric.mem_closedBall.1 hca
      have hdb : dist b (f a) ≤ R / (2 : ℝ) ^ m := Metric.mem_closedBall.1 hcb
      have hdist : dist a b < δ := by
        calc dist a b ≤ dist a (f a) + dist (f a) b := dist_triangle a (f a) b
          _ = dist a (f a) + dist b (f a) := by rw [dist_comm (f a) b]
          _ ≤ R / (2 : ℝ) ^ m + R / (2 : ℝ) ^ m := add_le_add hda hdb
          _ < δ / 2 + δ / 2 := add_lt_add hrad_lt hrad_lt
          _ = δ := by ring
      exact absurd (hT_sep ha hb hab) (not_lt.2 hdist.le)
    have hcard_le : T.card ≤ S.card := Finset.card_le_card_of_injOn f hf_maps hf_inj
    calc (T.card : ℝ)
        ≤ (S.card : ℝ) := by exact_mod_cast hcard_le
      _ ≤ ((2 : ℝ) ^ m) ^ d := hS_card
      _ ≤ (4 * R / δ) ^ d := Real.rpow_le_rpow (by positivity) htwo_pow_le hd.dim_nonneg
      _ ≤ (max 1 (4 * R / δ)) ^ d :=
          Real.rpow_le_rpow (by positivity) (le_max_right 1 _) hd.dim_nonneg

/-- Simplified doubling packing bound when `δ ≤ 2 * R`. -/
theorem DoublingSpace.card_le_of_separated_subset_closedBall_of_le {X : Type*}
    [PseudoMetricSpace X] {d : ℝ} (hd : DoublingSpace X d) {x₀ : X} {R δ : ℝ}
    (hR : 0 ≤ R) (hδ : 0 < δ) (hδR : δ ≤ 2 * R) {T : Finset X}
    (hT_sub : ∀ x ∈ T, x ∈ Metric.closedBall x₀ R)
    (hT_sep : (T : Set X).Pairwise fun x y ↦ δ < dist x y) :
    (T.card : ℝ) ≤ (4 * R / δ) ^ d := by
  have h1 : 1 ≤ 4 * R / δ := by
    rw [one_le_div hδ]
    linarith
  have h := hd.card_le_of_separated_subset_closedBall hR hδ hT_sub hT_sep
  rwa [max_eq_right h1] at h

/-- The real line `ℝ` has doubling dimension `1`. -/
theorem doublingSpace_real : DoublingSpace ℝ 1 where
  dim_nonneg := by norm_num
  cover_half x r hr := by
    classical
    refine ⟨{x - r / 2, x + r / 2}, ?_, ?_⟩
    · have hcard : ({x - r / 2, x + r / 2} : Finset ℝ).card ≤ 2 := Finset.card_le_two
      simpa using (show (({x - r / 2, x + r / 2} : Finset ℝ).card : ℝ) ≤ 2 by
        exact_mod_cast hcard)
    · intro y hy
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hy
      simp only [mem_iUnion, Finset.mem_insert, Finset.mem_singleton, exists_prop,
        Metric.mem_closedBall, Real.dist_eq, abs_le]
      by_cases hxy : y ≤ x
      · exact ⟨x - r / 2, Or.inl rfl, by linarith, by linarith⟩
      · exact ⟨x + r / 2, Or.inr rfl, by linarith, by linarith⟩

/-- Every closed ball in a complete metric space of finite doubling dimension is compact. -/
theorem DoublingSpace.isCompact_closedBall {X : Type*} [MetricSpace X] [CompleteSpace X] {d : ℝ}
    (hd : DoublingSpace X d) (x : X) (r : ℝ) : IsCompact (Metric.closedBall x r) := by
  rw [isCompact_iff_totallyBounded_isComplete]
  refine ⟨?_, Metric.isClosed_closedBall.isComplete⟩
  rw [Metric.totallyBounded_iff]
  intro ε hε
  by_cases hr : r < 0
  · refine ⟨∅, Set.finite_empty, ?_⟩
    simp [Metric.closedBall_eq_empty.2 hr]
  · push Not at hr
    obtain ⟨m, hm⟩ : ∃ m : ℕ, r / (2 : ℝ) ^ m < ε := by
      obtain ⟨m, hm⟩ := exists_nat_gt (r / ε)
      refine ⟨m, ?_⟩
      have h2m : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self
      have hlt : r / ε < (2 : ℝ) ^ m := hm.trans h2m
      rw [div_lt_iff₀ (by positivity)]
      have := (div_lt_iff₀ hε).1 hlt
      linarith
    obtain ⟨S, -, hScov⟩ := hd.cover_div_two_pow x hr m
    refine ⟨(S : Set X), S.finite_toSet, ?_⟩
    intro y hy
    have hmem := hScov hy
    simp only [mem_iUnion, exists_prop] at hmem ⊢
    obtain ⟨c, hcS, hyc⟩ := hmem
    exact ⟨c, hcS, Metric.closedBall_subset_ball hm hyc⟩

/-- A complete metric space of finite doubling dimension is proper. -/
theorem DoublingSpace.properSpace {X : Type*} [MetricSpace X] [CompleteSpace X] {d : ℝ}
    (hd : DoublingSpace X d) : ProperSpace X where
  isCompact_closedBall := hd.isCompact_closedBall

/-! ### Timed points and sliding-window streams -/

/-- A point in a sliding-window data stream, pairing its spatial location with its arrival time.
Because arrival times are distinct, distinct stream arrivals are distinct `TimedPoint` values even
when the same spatial location occurs multiple times (`main.tex:429-438`). -/
@[ext]
structure TimedPoint (X : Type*) where
  /-- Spatial location in the metric space `X`. -/
  point : X
  /-- Arrival time `t_arr(p)` of the stream element. -/
  arrTime : ℝ

/-- Expiration time `t_exp(p) := t_arr(p) + W` for window length `W` (`main.tex:430-431`). -/
@[expose] def expTime {X : Type*} (W : ℝ) (p : TimedPoint X) : ℝ := p.arrTime + W

/-- The lifetime of any timed point equals the window duration `W`. -/
theorem expTime_sub_arrTime {X : Type*} (W : ℝ) (p : TimedPoint X) :
    expTime W p - p.arrTime = W :=
  add_sub_cancel_left p.arrTime W

/-- Strict monotonicity of expiration time in arrival time. -/
theorem expTime_lt_expTime_iff {X : Type*} {W : ℝ} {p q : TimedPoint X} :
    expTime W p < expTime W q ↔ p.arrTime < q.arrTime := by
  simp [expTime]

/-- Non-strict monotonicity of expiration time in arrival time. -/
theorem expTime_le_expTime_iff {X : Type*} {W : ℝ} {p q : TimedPoint X} :
    expTime W p ≤ expTime W q ↔ p.arrTime ≤ q.arrTime := by
  simp [expTime]

/-- The set `P(t) := { p ∈ stream | t_arr(p) ≤ t < t_exp(p) }` of points active in the sliding
window of length `W` at time `t` (`main.tex:438`). -/
noncomputable def activePoints {X : Type*} (stream : Finset (TimedPoint X)) (W t : ℝ) :
    Finset (TimedPoint X) := by
  classical
  exact stream.filter fun p ↦ p.arrTime ≤ t ∧ t < expTime W p

/-- Membership characterization for `activePoints`. -/
theorem mem_activePoints {X : Type*} {stream : Finset (TimedPoint X)} {W t : ℝ}
    {p : TimedPoint X} :
    p ∈ activePoints stream W t ↔ p ∈ stream ∧ p.arrTime ≤ t ∧ t < expTime W p := by
  classical
  simp [activePoints]

/-- Every active point belongs to the underlying stream. -/
theorem activePoints_subset {X : Type*} (stream : Finset (TimedPoint X)) (W t : ℝ) :
    activePoints stream W t ⊆ stream := fun _ hp ↦ (mem_activePoints.1 hp).1

/-- A valid sliding-window stream has positive window length `W` and pairwise distinct arrival
and departure times (`main.tex:432-433`). -/
structure ValidStream {X : Type*} (stream : Finset (TimedPoint X)) (W : ℝ) : Prop where
  /-- Window duration is strictly positive. -/
  window_pos : 0 < W
  /-- Distinct stream items have distinct arrival times. -/
  arrTime_inj : ∀ p ∈ stream, ∀ q ∈ stream, p.arrTime = q.arrTime → p = q
  /-- No arrival time coincides with any departure time. -/
  arrTime_ne_expTime : ∀ p ∈ stream, ∀ q ∈ stream, p.arrTime ≠ expTime W q

/-- Distinct elements of a valid stream have distinct expiration times. -/
theorem ValidStream.expTime_inj {X : Type*} {stream : Finset (TimedPoint X)} {W : ℝ}
    (h : ValidStream stream W) {p q : TimedPoint X} (hp : p ∈ stream) (hq : q ∈ stream)
    (heq : expTime W p = expTime W q) : p = q :=
  h.arrTime_inj p hp q hq (by unfold expTime at heq; linarith)

/-- Spread bounds `Δ_min` and `Δ_max` on pairwise distances of stream points
(`main.tex:291-293,436-437`). -/
structure HasSpreadBounds {X : Type*} [PseudoMetricSpace X] (stream : Finset (TimedPoint X))
    (dmin dmax : ℝ) : Prop where
  /-- Lower bound on distinct-point distances is positive. -/
  dmin_pos : 0 < dmin
  /-- Lower bound does not exceed the upper bound. -/
  dmin_le_dmax : dmin ≤ dmax
  /-- Distinct spatial locations in the stream are at distance at least `dmin`. -/
  dist_ge_dmin : ∀ p ∈ stream, ∀ q ∈ stream, p.point ≠ q.point → dmin ≤ dist p.point q.point
  /-- Any two stream points are at distance at most `dmax`. -/
  dist_le_dmax : ∀ p ∈ stream, ∀ q ∈ stream, dist p.point q.point ≤ dmax

/-- Spread ratio `σ := Δ_max / Δ_min` (`main.tex:291`). -/
@[expose] noncomputable def spread (dmin dmax : ℝ) : ℝ := dmax / dmin

/-- Spread is at least `1` whenever `0 < dmin ≤ dmax`. -/
theorem one_le_spread_of_le {dmin dmax : ℝ} (hdmin : 0 < dmin) (hle : dmin ≤ dmax) :
    1 ≤ spread dmin dmax := by
  rw [spread, one_le_div hdmin]
  exact hle

/-- Upper bound on `dmax` from an upper bound on `spread dmin dmax`. -/
theorem dmax_lt_of_spread_lt {dmin dmax c : ℝ} (hdmin : 0 < dmin) (h : spread dmin dmax < c) :
    dmax < c * dmin :=
  (div_lt_iff₀ hdmin).1 h

/-- Spread is at least `1` whenever `0 < dmin ≤ dmax`. -/
theorem HasSpreadBounds.one_le_spread {X : Type*} [PseudoMetricSpace X]
    {stream : Finset (TimedPoint X)} {dmin dmax : ℝ} (h : HasSpreadBounds stream dmin dmax) :
    1 ≤ spread dmin dmax :=
  one_le_spread_of_le h.dmin_pos h.dmin_le_dmax

/-! ### The $k$-center problem with `z` outliers -/

/-- A set of centers `C` covers `P` with closed balls of radius `r` and at most `z` outliers
(`main.tex:213-216`). -/
def CoversWithOutliers {X : Type*} [PseudoMetricSpace X] (P : Finset (TimedPoint X))
    (C : Finset X) (r : ℝ) (z : ℕ) : Prop :=
  ∃ O : Finset (TimedPoint X), O ⊆ P ∧ O.card ≤ z ∧
    ∀ p ∈ P, p ∉ O → ∃ c ∈ C, dist p.point c ≤ r

/-- Characterization of `CoversWithOutliers` via an explicit outlier subset. -/
theorem coversWithOutliers_iff {X : Type*} [PseudoMetricSpace X]
    {P : Finset (TimedPoint X)} {C : Finset X} {r : ℝ} {z : ℕ} :
    CoversWithOutliers P C r z ↔
      ∃ O : Finset (TimedPoint X), O ⊆ P ∧ O.card ≤ z ∧
        ∀ p ∈ P, p ∉ O → ∃ c ∈ C, dist p.point c ≤ r := Iff.rfl

/-- Characterization of `CoversWithOutliers` by counting uncovered points. -/
theorem coversWithOutliers_iff_card_uncovered_le {X : Type*} [PseudoMetricSpace X]
    {P : Finset (TimedPoint X)} {C : Finset X} {r : ℝ} {z : ℕ}
    [DecidablePred fun p : TimedPoint X ↦ ∀ c ∈ C, r < dist p.point c] :
    CoversWithOutliers P C r z ↔
      (P.filter fun p ↦ ∀ c ∈ C, r < dist p.point c).card ≤ z := by
  constructor
  · rintro ⟨O, -, hOz, hcov⟩
    have hsub : (P.filter fun p ↦ ∀ c ∈ C, r < dist p.point c) ⊆ O := by
      intro p hp
      rw [Finset.mem_filter] at hp
      by_contra hpO
      obtain ⟨c, hcC, hpc⟩ := hcov p hp.1 hpO
      exact absurd hpc (not_le.2 (hp.2 c hcC))
    exact (Finset.card_le_card hsub).trans hOz
  · intro hcard
    refine ⟨P.filter fun p ↦ ∀ c ∈ C, r < dist p.point c, Finset.filter_subset _ P, hcard, ?_⟩
    intro p hp hpO
    rw [Finset.mem_filter] at hpO
    have hnot : ¬ ∀ c ∈ C, r < dist p.point c := fun h ↦ hpO ⟨hp, h⟩
    push Not at hnot
    exact hnot

/-- Monotonicity of `CoversWithOutliers` in radius. -/
theorem CoversWithOutliers.mono_radius {X : Type*} [PseudoMetricSpace X]
    {P : Finset (TimedPoint X)} {C : Finset X} {r₁ r₂ : ℝ} {z : ℕ}
    (hr : r₁ ≤ r₂) (h : CoversWithOutliers P C r₁ z) : CoversWithOutliers P C r₂ z := by
  obtain ⟨O, hOP, hOz, hcov⟩ := h
  exact ⟨O, hOP, hOz, fun p hp hpO ↦
    let ⟨c, hc, hpc⟩ := hcov p hp hpO
    ⟨c, hc, hpc.trans hr⟩⟩

/-- Antitonicity of `CoversWithOutliers` in the point set. -/
theorem CoversWithOutliers.anti_points {X : Type*} [PseudoMetricSpace X]
    {P₁ P₂ : Finset (TimedPoint X)} {C : Finset X} {r : ℝ} {z : ℕ}
    (hsub : P₁ ⊆ P₂) (h : CoversWithOutliers P₂ C r z) : CoversWithOutliers P₁ C r z := by
  classical
  obtain ⟨O, -, hOz, hcov⟩ := h
  refine ⟨O ∩ P₁, Finset.inter_subset_right,
    (Finset.card_le_card Finset.inter_subset_left).trans hOz, ?_⟩
  intro p hp hpO
  have hpO' : p ∉ O := fun hO ↦ hpO (Finset.mem_inter.2 ⟨hO, hp⟩)
  exact hcov p (hsub hp) hpO'

/-- Monotonicity of `CoversWithOutliers` in the center set. -/
theorem CoversWithOutliers.mono_centers {X : Type*} [PseudoMetricSpace X]
    {P : Finset (TimedPoint X)} {C₁ C₂ : Finset X} {r : ℝ} {z : ℕ}
    (hsub : C₁ ⊆ C₂) (h : CoversWithOutliers P C₁ r z) : CoversWithOutliers P C₂ r z := by
  obtain ⟨O, hOP, hOz, hcov⟩ := h
  exact ⟨O, hOP, hOz, fun p hp hpO ↦
    let ⟨c, hc, hpc⟩ := hcov p hp hpO
    ⟨c, hsub hc, hpc⟩⟩

/-- Monotonicity of `CoversWithOutliers` in the outlier budget. -/
theorem CoversWithOutliers.mono_outliers {X : Type*} [PseudoMetricSpace X]
    {P : Finset (TimedPoint X)} {C : Finset X} {r : ℝ} {z₁ z₂ : ℕ}
    (hz : z₁ ≤ z₂) (h : CoversWithOutliers P C r z₁) : CoversWithOutliers P C r z₂ := by
  obtain ⟨O, hOP, hOz, hcov⟩ := h
  exact ⟨O, hOP, hOz.trans hz, hcov⟩

/-- At most `z` points are trivially covered with any center set and radius. -/
theorem coversWithOutliers_of_card_le {X : Type*} [PseudoMetricSpace X]
    {P : Finset (TimedPoint X)} {C : Finset X} {r : ℝ} {z : ℕ} (h : P.card ≤ z) :
    CoversWithOutliers P C r z :=
  ⟨P, Finset.Subset.rfl, h, fun _ hp hpP ↦ absurd hp hpP⟩

/-- A valid `(k, z)`-center solution consists of a nonnegative radius `r` and at most `k` centers
covering `P` except for at most `z` outliers. -/
structure IsValidKCenterSolution {X : Type*} [PseudoMetricSpace X] (k z : ℕ)
    (P : Finset (TimedPoint X)) (C : Finset X) (r : ℝ) : Prop where
  /-- Radius is nonnegative. -/
  radius_nonneg : 0 ≤ r
  /-- At most `k` centers are used. -/
  card_le : C.card ≤ k
  /-- The centers cover `P` with radius `r` and at most `z` outliers. -/
  covers : CoversWithOutliers P C r z

/-- Monotonicity of `IsValidKCenterSolution` in radius. -/
theorem IsValidKCenterSolution.mono_radius {X : Type*} [PseudoMetricSpace X] {k z : ℕ}
    {P : Finset (TimedPoint X)} {C : Finset X} {r₁ r₂ : ℝ}
    (hr : r₁ ≤ r₂) (h : IsValidKCenterSolution k z P C r₁) :
    IsValidKCenterSolution k z P C r₂ :=
  ⟨h.radius_nonneg.trans hr, h.card_le, h.covers.mono_radius hr⟩

/-- A feasible `(k, z)`-center solution exists whenever `k > 0` or `|P| ≤ z`. -/
theorem exists_validKCenterSolution {X : Type*} [PseudoMetricSpace X] {k z : ℕ}
    (P : Finset (TimedPoint X)) (hkz : 0 < k ∨ P.card ≤ z) :
    ∃ (C : Finset X) (r : ℝ), IsValidKCenterSolution k z P C r := by
  rcases hkz with hk | hcard
  · by_cases hP : P.Nonempty
    · obtain ⟨p₀, hp₀⟩ := hP
      let r : ℝ := P.sup' ⟨p₀, hp₀⟩ fun q : TimedPoint X ↦ dist q.point p₀.point
      refine ⟨{p₀.point}, r, ?_, ?_, ?_⟩
      · exact le_trans dist_nonneg
          (Finset.le_sup' (fun q : TimedPoint X ↦ dist q.point p₀.point) hp₀)
      · rw [Finset.card_singleton]
        exact hk
      · refine ⟨∅, Finset.empty_subset P, Nat.zero_le _, fun p hp _ ↦ ?_⟩
        refine ⟨p₀.point, Finset.mem_singleton_self _, ?_⟩
        exact Finset.le_sup' (fun q : TimedPoint X ↦ dist q.point p₀.point) hp
    · rw [Finset.not_nonempty_iff_eq_empty] at hP
      subst hP
      exact ⟨∅, 0, le_rfl, Nat.zero_le _, coversWithOutliers_of_card_le (Nat.zero_le _)⟩
  · exact ⟨∅, 0, le_rfl, Nat.zero_le _, coversWithOutliers_of_card_le hcard⟩

/-- The optimal $k$-center radius with `z` outliers, `opt_{k,z}(P)` (`main.tex:213-216`). -/
noncomputable def optRadius {X : Type*} [PseudoMetricSpace X] (k z : ℕ)
    (P : Finset (TimedPoint X)) : ℝ :=
  sInf {r : ℝ | ∃ C : Finset X, IsValidKCenterSolution k z P C r}

/-- The feasible-radius set for `optRadius` is bounded below by `0`. -/
theorem bddBelow_validRadii {X : Type*} [PseudoMetricSpace X] (k z : ℕ)
    (P : Finset (TimedPoint X)) :
    BddBelow {r : ℝ | ∃ C : Finset X, IsValidKCenterSolution k z P C r} :=
  ⟨0, fun _ ⟨_, hr, _, _⟩ ↦ hr⟩

/-- `optRadius k z P` is nonnegative. -/
theorem optRadius_nonneg {X : Type*} [PseudoMetricSpace X] (k z : ℕ)
    (P : Finset (TimedPoint X)) : 0 ≤ optRadius k z P := by
  by_cases hne : {r : ℝ | ∃ C : Finset X, IsValidKCenterSolution k z P C r}.Nonempty
  · exact le_csInf hne fun _ ⟨_, hr, _, _⟩ ↦ hr
  · rw [optRadius, Set.not_nonempty_iff_eq_empty.1 hne, Real.sInf_empty]

/-- Any valid solution bounds `optRadius` from above. -/
theorem optRadius_le {X : Type*} [PseudoMetricSpace X] {k z : ℕ}
    {P : Finset (TimedPoint X)} {C : Finset X} {r : ℝ}
    (h : IsValidKCenterSolution k z P C r) : optRadius k z P ≤ r :=
  csInf_le (bddBelow_validRadii k z P) ⟨C, h⟩

/-- Lower bound criterion for `optRadius`. -/
theorem le_optRadius {X : Type*} [PseudoMetricSpace X] {k z : ℕ}
    {P : Finset (TimedPoint X)} {R : ℝ} (hkz : 0 < k ∨ P.card ≤ z)
    (h : ∀ C r, IsValidKCenterSolution k z P C r → R ≤ r) : R ≤ optRadius k z P := by
  obtain ⟨C₀, r₀, h₀⟩ := exists_validKCenterSolution P hkz
  exact le_csInf ⟨r₀, C₀, h₀⟩ fun r ⟨C, hC⟩ ↦ h C r hC

/-- If `optRadius k z P < R` and a solution exists, some valid solution has radius `< R`. -/
theorem exists_validKCenterSolution_lt {X : Type*} [PseudoMetricSpace X] {k z : ℕ}
    {P : Finset (TimedPoint X)} {R : ℝ} (hkz : 0 < k ∨ P.card ≤ z)
    (h : optRadius k z P < R) :
    ∃ (C : Finset X) (r : ℝ), IsValidKCenterSolution k z P C r ∧ r < R := by
  obtain ⟨C₀, r₀, h₀⟩ := exists_validKCenterSolution P hkz
  obtain ⟨r, ⟨C, hC⟩, hr⟩ := (csInf_lt_iff (bddBelow_validRadii k z P) ⟨r₀, C₀, h₀⟩).1 h
  exact ⟨C, r, hC, hr⟩

/-- `optRadius` is monotone in the point set. -/
theorem optRadius_mono_points {X : Type*} [PseudoMetricSpace X] {k z : ℕ}
    {P₁ P₂ : Finset (TimedPoint X)} (hkz : 0 < k ∨ P₂.card ≤ z) (hsub : P₁ ⊆ P₂) :
    optRadius k z P₁ ≤ optRadius k z P₂ :=
  le_optRadius hkz fun _ _ ⟨hr, hC, hcov⟩ ↦ optRadius_le ⟨hr, hC, hcov.anti_points hsub⟩

/-- `optRadius` is antitone in the number of centers `k`. -/
theorem optRadius_anti_k {X : Type*} [PseudoMetricSpace X] {k₁ k₂ z : ℕ}
    {P : Finset (TimedPoint X)} (hkz : 0 < k₁ ∨ P.card ≤ z) (hk : k₁ ≤ k₂) :
    optRadius k₂ z P ≤ optRadius k₁ z P :=
  le_optRadius hkz fun _ _ ⟨hr, hC, hcov⟩ ↦ optRadius_le ⟨hr, hC.trans hk, hcov⟩

/-- `optRadius` is antitone in the outlier budget `z`. -/
theorem optRadius_anti_z {X : Type*} [PseudoMetricSpace X] {k z₁ z₂ : ℕ}
    {P : Finset (TimedPoint X)} (hkz : 0 < k ∨ P.card ≤ z₁) (hz : z₁ ≤ z₂) :
    optRadius k z₂ P ≤ optRadius k z₁ P :=
  le_optRadius hkz fun _ _ ⟨hr, hC, hcov⟩ ↦ optRadius_le ⟨hr, hC, hcov.mono_outliers hz⟩

/-- When `|P| ≤ z`, `optRadius k z P = 0`. -/
theorem optRadius_eq_zero_of_card_le {X : Type*} [PseudoMetricSpace X] {k z : ℕ}
    {P : Finset (TimedPoint X)} (h : P.card ≤ z) : optRadius k z P = 0 :=
  le_antisymm (optRadius_le (C := (∅ : Finset X))
    ⟨le_rfl, Nat.zero_le _, coversWithOutliers_of_card_le h⟩) (optRadius_nonneg k z P)

/-- Under spread bounds, `optRadius k z P ≤ Δ_max` for `k ≥ 1`. -/
theorem optRadius_le_dmax {X : Type*} [PseudoMetricSpace X] {k z : ℕ}
    {stream P : Finset (TimedPoint X)} {dmin dmax : ℝ} (hk : 0 < k)
    (hsp : HasSpreadBounds stream dmin dmax) (hsub : P ⊆ stream) :
    optRadius k z P ≤ dmax := by
  by_cases hP : P.Nonempty
  · obtain ⟨p₀, hp₀⟩ := hP
    refine optRadius_le (C := {p₀.point})
      ⟨le_trans hsp.dmin_pos.le hsp.dmin_le_dmax, ?_, ?_⟩
    · rw [Finset.card_singleton]
      exact hk
    · refine ⟨∅, Finset.empty_subset P, Nat.zero_le _, fun p hp _ ↦ ?_⟩
      exact ⟨p₀.point, Finset.mem_singleton_self _,
        hsp.dist_le_dmax p (hsub hp) p₀ (hsub hp₀)⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hP
    subst hP
    rw [optRadius_eq_zero_of_card_le (Nat.zero_le _)]
    exact le_trans hsp.dmin_pos.le hsp.dmin_le_dmax

/-- Sharp separation threshold for ambient-center $k$-center: under `HasSpreadBounds`, either
`optRadius k z P = 0` or `Δ_min / 2 ≤ optRadius k z P`. (Compare with `main.tex:779`, which
informally asserts `Δ_min ≤ opt_{k,z}(P)`; the factor of `1/2` is tight for two points at
distance `Δ_min` in `ℝ`.) -/
theorem optRadius_eq_zero_or_ge_half_dmin {X : Type*} [PseudoMetricSpace X] {k z : ℕ}
    {stream P : Finset (TimedPoint X)} {dmin dmax : ℝ} (hk : 0 < k)
    (hsp : HasSpreadBounds stream dmin dmax) (hsub : P ⊆ stream) :
    optRadius k z P = 0 ∨ dmin / 2 ≤ optRadius k z P := by
  classical
  by_cases hlt : optRadius k z P < dmin / 2
  · left
    obtain ⟨C, r, ⟨-, hCk, ⟨O, hOP, hOz, hcov⟩⟩, hrlt⟩ :=
      exists_validKCenterSolution_lt (Or.inl hk) hlt
    let coveredBy : X → Finset (TimedPoint X) := fun c ↦
      P.filter fun p ↦ p ∉ O ∧ dist p.point c ≤ r
    let activeC : Finset X := C.filter fun c ↦ (coveredBy c).Nonempty
    let pick : X → X := fun c ↦
      if h : (coveredBy c).Nonempty then h.choose.point else c
    let C' : Finset X := activeC.image pick
    have hC'_card : C'.card ≤ k :=
      Finset.card_image_le.trans ((Finset.card_filter_le C _).trans hCk)
    have hC'_cov : CoversWithOutliers P C' 0 z := by
      refine ⟨O, hOP, hOz, fun p hp hpO ↦ ?_⟩
      obtain ⟨c, hcC, hpc⟩ := hcov p hp hpO
      have hne : (coveredBy c).Nonempty := ⟨p, Finset.mem_filter.2 ⟨hp, hpO, hpc⟩⟩
      have hch_mem : hne.choose ∈ coveredBy c := hne.choose_spec
      have hch_P : hne.choose ∈ P := (Finset.mem_filter.1 hch_mem).1
      have hch_dist : dist hne.choose.point c ≤ r := (Finset.mem_filter.1 hch_mem).2.2
      have hdist_lt : dist p.point hne.choose.point < dmin := by
        calc dist p.point hne.choose.point
            ≤ dist p.point c + dist c hne.choose.point := dist_triangle _ _ _
          _ = dist p.point c + dist hne.choose.point c := by rw [dist_comm c]
          _ ≤ r + r := add_le_add hpc hch_dist
          _ < dmin / 2 + dmin / 2 := add_lt_add hrlt hrlt
          _ = dmin := by ring
      have heq : p.point = hne.choose.point := by
        by_contra hne_pt
        exact absurd (hsp.dist_ge_dmin p (hsub hp) hne.choose (hsub hch_P) hne_pt)
          (not_le.2 hdist_lt)
      refine ⟨pick c, Finset.mem_image.2 ⟨c, Finset.mem_filter.2 ⟨hcC, hne⟩, rfl⟩, ?_⟩
      simp only [pick, hne, ↓reduceDIte, heq, dist_self, le_refl]
    exact le_antisymm (optRadius_le ⟨le_rfl, hC'_card, hC'_cov⟩) (optRadius_nonneg k z P)
  · exact Or.inr (not_lt.1 hlt)

/-- Attainment of the optimal $k$-center solution in a proper metric space (in particular, in any
complete doubling space by `DoublingSpace.properSpace`). -/
theorem exists_optimal_cover_of_proper {X : Type*} [MetricSpace X] [ProperSpace X]
    {k z : ℕ} (P : Finset (TimedPoint X)) (hk : 0 < k) :
    ∃ C : Finset X, IsValidKCenterSolution k z P C (optRadius k z P) := by
  classical
  by_cases hcard : P.card ≤ z
  · exact ⟨∅, optRadius_nonneg k z P, Nat.zero_le _, coversWithOutliers_of_card_le hcard⟩
  · have hP : P.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨p₀, hp₀⟩ := hP
    let rad₀ : ℝ := optRadius k z P
    let D₀ : ℝ := P.sup' ⟨p₀, hp₀⟩ fun q : TimedPoint X ↦ dist q.point p₀.point
    have hD₀ : ∀ q ∈ P, dist q.point p₀.point ≤ D₀ :=
      fun q hq ↦ Finset.le_sup' (fun q : TimedPoint X ↦ dist q.point p₀.point) hq
    let M : ℝ := rad₀ + 1 + D₀
    have hM_nonneg : 0 ≤ M := by
      have h0 : 0 ≤ rad₀ := optRadius_nonneg k z P
      have h1 : 0 ≤ D₀ := le_trans dist_nonneg (hD₀ p₀ hp₀)
      linarith
    have happrox : ∀ n : ℕ, ∃ (C : Finset X) (r : ℝ),
        IsValidKCenterSolution k z P C r ∧ r < rad₀ + 1 / ((n : ℝ) + 1) := by
      intro n
      have hlt : rad₀ < rad₀ + 1 / ((n : ℝ) + 1) := by
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      exact exists_validKCenterSolution_lt (Or.inl hk) hlt
    choose Cseq rseq hsol hrlt using happrox
    have hO : ∀ n : ℕ, ∃ O : Finset (TimedPoint X), O ⊆ P ∧ O.card ≤ z ∧
        ∀ p ∈ P, p ∉ O → ∃ c ∈ Cseq n, dist p.point c ≤ rseq n :=
      fun n ↦ (hsol n).covers
    choose Oseq hOsub hOcard hOcov using hO
    let B : Set X := Metric.closedBall p₀.point M
    have hp₀B : p₀.point ∈ B := by simp [B, hM_nonneg]
    have htuple : ∀ n : ℕ, ∃ f : Fin k → B,
        ∀ p ∈ P, p ∉ Oseq n → ∃ j : Fin k, dist p.point (f j : X) ≤ rseq n := by
      intro n
      let C' : Finset X := (Cseq n).filter fun c ↦
        ∃ p ∈ P, p ∉ Oseq n ∧ dist p.point c ≤ rseq n
      have hC'_card : C'.card ≤ k := (Finset.card_filter_le _ _).trans (hsol n).card_le
      have hC'_sub : ∀ c ∈ C', c ∈ B := by
        intro c hc
        obtain ⟨p, hp, -, hpc⟩ := (Finset.mem_filter.1 hc).2
        have hr1 : rseq n ≤ rad₀ + 1 := by
          have hinv : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
          linarith [hrlt n]
        rw [Metric.mem_closedBall]
        calc dist c p₀.point ≤ dist c p.point + dist p.point p₀.point := dist_triangle _ _ _
          _ = dist p.point c + dist p.point p₀.point := by rw [dist_comm]
          _ ≤ rseq n + D₀ := add_le_add hpc (hD₀ p hp)
          _ ≤ M := by linarith
      let L : List X := C'.toList
      have hL_len : L.length ≤ k := by simpa [L] using hC'_card
      refine ⟨fun j ↦ if hj : j.1 < L.length then
          ⟨L[j.1], hC'_sub _ (Finset.mem_toList.1 (List.getElem_mem hj))⟩
        else ⟨p₀.point, hp₀B⟩, ?_⟩
      intro p hp hpO
      obtain ⟨c, hcC, hpc⟩ := hOcov n p hp hpO
      have hcC' : c ∈ C' := Finset.mem_filter.2 ⟨hcC, p, hp, hpO, hpc⟩
      have hcL : c ∈ L := Finset.mem_toList.2 hcC'
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hcL
      refine ⟨⟨idx, lt_of_lt_of_le hidx hL_len⟩, ?_⟩
      simpa [hidx, hget] using hpc
    choose fseq hf_cov using htuple
    have hO_mem : ∀ n : ℕ, Oseq n ∈ P.powerset := fun n ↦ Finset.mem_powerset.2 (hOsub n)
    obtain ⟨O, hO_inf⟩ :=
      Finite.exists_infinite_fiber fun n : ℕ ↦ (⟨Oseq n, hO_mem n⟩ : P.powerset)
    have hO_freq : ∀ N : ℕ, ∃ n ≥ N, Oseq n = O := by
      intro N
      by_contra hno
      push Not at hno
      have hsub_fin : {n : ℕ | Oseq n = O} ⊆ (Finset.range N : Set ℕ) := by
        intro n hn
        simp only [Finset.mem_coe, Finset.mem_range]
        by_contra hge
        exact hno n (not_lt.1 hge) hn
      have hfin : ({n : ℕ | Oseq n = O} : Set ℕ).Finite :=
        (Finset.finite_toSet _).subset hsub_fin
      have heq : (fun n : ℕ ↦ (⟨Oseq n, hO_mem n⟩ : P.powerset)) ⁻¹' {O} =
          {n : ℕ | Oseq n = O} := by
        ext n
        simp [Subtype.ext_iff]
      exact Set.infinite_coe_iff.1 hO_inf (heq ▸ hfin)
    let φ : ℕ → ℕ := Nat.rec (hO_freq 0).choose (fun _ prev ↦ (hO_freq (prev + 1)).choose)
    have hφ_eq : ∀ m, Oseq (φ m) = O := by
      intro m
      cases m with
      | zero => exact (hO_freq 0).choose_spec.2
      | succ m => exact (hO_freq (φ m + 1)).choose_spec.2
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun m ↦
      Nat.lt_of_succ_le (hO_freq (φ m + 1)).choose_spec.1
    have hcompB : CompactSpace B := isCompact_iff_compactSpace.1 (isCompact_closedBall p₀.point M)
    obtain ⟨f_lim, -, ψ, hψ_mono, hψ_lim⟩ :=
      isCompact_univ.tendsto_subseq (x := fun m ↦ fseq (φ m)) (fun _ ↦ Set.mem_univ _)
    let C_lim : Finset X := Finset.univ.image fun j : Fin k ↦ (f_lim j : X)
    have hC_lim_card : C_lim.card ≤ k := by
      calc C_lim.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
        _ = k := by simp
    refine ⟨C_lim, optRadius_nonneg k z P, hC_lim_card, O.1, ?_, ?_, ?_⟩
    · have h0 := hOsub (φ 0)
      rw [hφ_eq 0] at h0
      exact h0
    · rw [← hφ_eq 0]
      exact hOcard (φ 0)
    · intro p hp hpO
      have hpick : ∀ m : ℕ, ∃ j : Fin k, dist p.point (fseq (φ (ψ m)) j : X) ≤ rseq (φ (ψ m)) := by
        intro m
        have hpO' : p ∉ Oseq (φ (ψ m)) := by rw [hφ_eq (ψ m)]; exact hpO
        exact hf_cov (φ (ψ m)) p hp hpO'
      choose jseq hjseq using hpick
      obtain ⟨j₀, hj₀_inf⟩ := Finite.exists_infinite_fiber jseq
      have hj₀_freq : ∀ N : ℕ, ∃ m ≥ N, jseq m = j₀ := by
        intro N
        by_contra hno
        push Not at hno
        have hfin : (jseq ⁻¹' {j₀}).Finite :=
          (Finset.finite_toSet (Finset.range N)).subset fun m hm ↦ by
            simp only [Finset.mem_coe, Finset.mem_range]
            by_contra hge
            exact hno m (not_lt.1 hge) hm
        exact Set.infinite_coe_iff.1 hj₀_inf hfin
      refine ⟨(f_lim j₀ : X), Finset.mem_image.2 ⟨j₀, Finset.mem_univ _, rfl⟩, ?_⟩
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hlim_j : Filter.Tendsto (fun m ↦ (fseq (φ (ψ m)) j₀ : X)) Filter.atTop
          (nhds (f_lim j₀ : X)) :=
        continuous_subtype_val.continuousAt.tendsto.comp
          ((continuous_apply j₀).continuousAt.tendsto.comp hψ_lim)
      rw [Metric.tendsto_atTop] at hlim_j
      obtain ⟨N₁, hN₁⟩ := hlim_j (ε / 2) (by linarith)
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / ε)
      obtain ⟨m, hm, hjm⟩ := hj₀_freq (max N₁ N₂)
      have hm₁ : N₁ ≤ m := le_trans (le_max_left _ _) hm
      have hm₂ : N₂ ≤ m := le_trans (le_max_right _ _) hm
      have hd_close : dist (fseq (φ (ψ m)) j₀ : X) (f_lim j₀ : X) < ε / 2 := hN₁ m hm₁
      have hidx_ge : m ≤ φ (ψ m) := le_trans (hψ_mono.id_le m) (hφ_mono.id_le (ψ m))
      have hinv_lt : 1 / ((Nat.cast (φ (ψ m)) : ℝ) + 1) < ε / 2 := by
        rw [div_lt_iff₀ (by positivity)]
        have hm_real : (N₂ : ℝ) ≤ (Nat.cast (φ (ψ m)) : ℝ) := by
          exact_mod_cast le_trans hm₂ hidx_ge
        have h2e : 2 < ε * (N₂ : ℝ) := by
          have := (div_lt_iff₀ hε).1 hN₂
          linarith
        nlinarith
      have hpm : dist p.point (fseq (φ (ψ m)) j₀ : X) ≤ rseq (φ (ψ m)) := by
        rw [← hjm]
        exact hjseq m
      calc dist p.point (f_lim j₀ : X)
          ≤ dist p.point (fseq (φ (ψ m)) j₀ : X) +
              dist (fseq (φ (ψ m)) j₀ : X) (f_lim j₀ : X) := dist_triangle _ _ _
        _ ≤ rseq (φ (ψ m)) + ε / 2 := add_le_add hpm hd_close.le
        _ ≤ (rad₀ + 1 / ((Nat.cast (φ (ψ m)) : ℝ) + 1)) + ε / 2 := add_le_add (hrlt _).le le_rfl
        _ ≤ rad₀ + ε := by linarith

/-- Bridge to `Cslib.Algorithms.Lean.KCenter.optRadius`: for `z = 0`, the ambient optimal radius
of any finite stream snapshot `P` in a finite nonempty space `X` is at most the discrete-center
optimal radius `Cslib.Algorithms.Lean.KCenter.optRadius`. -/
theorem optRadius_le_cslib_optRadius {X : Type*} [PseudoMetricSpace X] [Fintype X] [Nonempty X]
    (P : Finset (TimedPoint X)) (k : ℕ) (hk : 0 < k) :
    (optRadius k 0 P : WithTop ℝ) ≤
      Cslib.Algorithms.Lean.KCenter.optRadius (fun x y : X ↦ dist x y) k := by
  obtain ⟨S, hSk, hSrad⟩ := Cslib.Algorithms.Lean.KCenter.exists_radius_eq_optRadius
    (fun x y : X ↦ dist x y) k
  rw [← hSrad]
  have hlt : Cslib.Algorithms.Lean.KCenter.radius (fun x y : X ↦ dist x y) S < ⊤ := by
    rw [hSrad]
    exact Cslib.Algorithms.Lean.KCenter.optRadius_lt_top hk
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hlt.ne
  rw [← hr, WithTop.coe_le_coe]
  have hcov : ∀ v : X, ∃ c ∈ S, dist v c ≤ r :=
    Cslib.Algorithms.Lean.KCenter.radius_le_coe_iff.1 hr.symm.le
  obtain ⟨v₀⟩ := ‹Nonempty X›
  obtain ⟨c₀, -, hv₀⟩ := hcov v₀
  have hr_nonneg : 0 ≤ r := le_trans dist_nonneg hv₀
  refine optRadius_le ⟨hr_nonneg, hSk, ∅, Finset.empty_subset _, le_rfl, ?_⟩
  intro p _ _
  exact hcov p.point

/-! ### The diameter problem with `z` outliers -/

/-- Diameter of the spatial locations of the surviving points `P \ Q` (defined without requiring
`DecidableEq`). -/
noncomputable def subsetDiffDiam {X : Type*} [PseudoMetricSpace X]
    (P Q : Finset (TimedPoint X)) : ℝ :=
  Metric.diam (TimedPoint.point '' {p : TimedPoint X | p ∈ P ∧ p ∉ Q})

/-- `subsetDiffDiam` is nonnegative. -/
theorem subsetDiffDiam_nonneg {X : Type*} [PseudoMetricSpace X]
    (P Q : Finset (TimedPoint X)) : 0 ≤ subsetDiffDiam P Q := Metric.diam_nonneg

/-- Distance between any two points of `P` outside `Q` is at most `subsetDiffDiam P Q`. -/
theorem dist_le_subsetDiffDiam {X : Type*} [PseudoMetricSpace X]
    {P Q : Finset (TimedPoint X)} {p q : TimedPoint X}
    (hp : p ∈ P) (hpQ : p ∉ Q) (hq : q ∈ P) (hqQ : q ∉ Q) :
    dist p.point q.point ≤ subsetDiffDiam P Q := by
  refine Metric.dist_le_diam_of_mem ?_ (mem_image_of_mem _ ⟨hp, hpQ⟩) (mem_image_of_mem _ ⟨hq, hqQ⟩)
  exact ((P.finite_toSet.subset (t := {p : TimedPoint X | p ∈ P ∧ p ∉ Q})
    fun _ h ↦ h.1).image TimedPoint.point).isBounded

/-- Upper bound criterion for `subsetDiffDiam`. -/
theorem subsetDiffDiam_le {X : Type*} [PseudoMetricSpace X]
    {P Q : Finset (TimedPoint X)} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ p ∈ P, p ∉ Q → ∀ q ∈ P, q ∉ Q → dist p.point q.point ≤ C) :
    subsetDiffDiam P Q ≤ C := by
  refine Metric.diam_le_of_forall_dist_le hC ?_
  rintro _ ⟨p, ⟨hp, hpQ⟩, rfl⟩ _ ⟨q, ⟨hq, hqQ⟩, rfl⟩
  exact h p hp hpQ q hq hqQ

/-- Monotonicity of `subsetDiffDiam` under shrinking the surviving set. -/
theorem subsetDiffDiam_mono {X : Type*} [PseudoMetricSpace X]
    {P₁ Q₁ P₂ Q₂ : Finset (TimedPoint X)}
    (hsub : ∀ p, p ∈ P₁ → p ∉ Q₁ → p ∈ P₂ ∧ p ∉ Q₂) :
    subsetDiffDiam P₁ Q₁ ≤ subsetDiffDiam P₂ Q₂ := by
  refine Metric.diam_mono (image_mono fun p hp ↦ hsub p hp.1 hp.2) ?_
  exact ((P₂.finite_toSet.subset (t := {p : TimedPoint X | p ∈ P₂ ∧ p ∉ Q₂})
    fun _ h ↦ h.1).image TimedPoint.point).isBounded

/-- The minimum diameter obtainable by deleting at most `z` outliers from `P`, denoted
`diam_z(P)` (`main.tex:806`). -/
noncomputable def diamWithOutliers {X : Type*} [PseudoMetricSpace X] (z : ℕ)
    (P : Finset (TimedPoint X)) : ℝ := by
  classical
  let candidates := (P.powerset.filter fun Q ↦ Q.card ≤ z).image fun Q ↦ subsetDiffDiam P Q
  have hne : candidates.Nonempty := by
    refine ⟨subsetDiffDiam P ∅, Finset.mem_image.2 ⟨∅, Finset.mem_filter.2 ?_, rfl⟩⟩
    exact ⟨Finset.mem_powerset.2 (Finset.empty_subset P), Nat.zero_le z⟩
  exact candidates.min' hne

/-- The minimum in `diamWithOutliers` is attained by some outlier set `Q ⊆ P` with `|Q| ≤ z`. -/
theorem exists_outlier_set_eq_diamWithOutliers {X : Type*} [PseudoMetricSpace X] (z : ℕ)
    (P : Finset (TimedPoint X)) :
    ∃ Q : Finset (TimedPoint X), Q ⊆ P ∧ Q.card ≤ z ∧
      subsetDiffDiam P Q = diamWithOutliers z P := by
  classical
  let candidates := (P.powerset.filter fun Q ↦ Q.card ≤ z).image fun Q ↦ subsetDiffDiam P Q
  have hne : candidates.Nonempty := by
    refine ⟨subsetDiffDiam P ∅, Finset.mem_image.2 ⟨∅, Finset.mem_filter.2 ?_, rfl⟩⟩
    exact ⟨Finset.mem_powerset.2 (Finset.empty_subset P), Nat.zero_le z⟩
  have hmem : candidates.min' hne ∈ candidates := Finset.min'_mem candidates hne
  obtain ⟨Q, hQ, hQeq⟩ := Finset.mem_image.1 hmem
  rw [Finset.mem_filter, Finset.mem_powerset] at hQ
  exact ⟨Q, hQ.1, hQ.2, hQeq⟩

/-- Any valid outlier subset `Q ⊆ P` (`|Q| ≤ z`) gives an upper bound on `diamWithOutliers`. -/
theorem diamWithOutliers_le {X : Type*} [PseudoMetricSpace X] {z : ℕ}
    {P Q : Finset (TimedPoint X)} (hsub : Q ⊆ P) (hcard : Q.card ≤ z) :
    diamWithOutliers z P ≤ subsetDiffDiam P Q := by
  classical
  refine Finset.min'_le _ _ ?_
  exact Finset.mem_image.2 ⟨Q, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hsub, hcard⟩, rfl⟩

/-- `diamWithOutliers` is nonnegative. -/
theorem diamWithOutliers_nonneg {X : Type*} [PseudoMetricSpace X] (z : ℕ)
    (P : Finset (TimedPoint X)) : 0 ≤ diamWithOutliers z P := by
  obtain ⟨Q, -, -, hQ⟩ := exists_outlier_set_eq_diamWithOutliers z P
  rw [← hQ]
  exact subsetDiffDiam_nonneg _ _

/-- `diamWithOutliers` is monotone in the point set. -/
theorem diamWithOutliers_mono {X : Type*} [PseudoMetricSpace X] {z : ℕ}
    {P₁ P₂ : Finset (TimedPoint X)} (hsub : P₁ ⊆ P₂) :
    diamWithOutliers z P₁ ≤ diamWithOutliers z P₂ := by
  classical
  obtain ⟨Q, -, hQz, hQeq⟩ := exists_outlier_set_eq_diamWithOutliers z P₂
  rw [← hQeq]
  have hQ₁_sub : Q ∩ P₁ ⊆ P₁ := Finset.inter_subset_right
  have hQ₁_card : (Q ∩ P₁).card ≤ z := (Finset.card_le_card Finset.inter_subset_left).trans hQz
  refine (diamWithOutliers_le hQ₁_sub hQ₁_card).trans (subsetDiffDiam_mono fun p hp hpQ ↦ ?_)
  exact ⟨hsub hp, fun hQ ↦ hpQ (Finset.mem_inter.2 ⟨hQ, hp⟩)⟩

/-- For any `k ≥ 1`, `opt_{k,z}(P) ≤ diam_z(P)` (`main.tex:836`). -/
theorem optRadius_le_diamWithOutliers {X : Type*} [PseudoMetricSpace X] {k z : ℕ}
    (hk : 0 < k) (P : Finset (TimedPoint X)) :
    optRadius k z P ≤ diamWithOutliers z P := by
  obtain ⟨Q, hQP, hQz, hQeq⟩ := exists_outlier_set_eq_diamWithOutliers z P
  rw [← hQeq]
  by_cases hne : ∃ p ∈ P, p ∉ Q
  · obtain ⟨p₀, hp₀, hp₀Q⟩ := hne
    refine optRadius_le (C := {p₀.point})
      ⟨subsetDiffDiam_nonneg _ _, by rw [Finset.card_singleton]; exact hk,
        Q, hQP, hQz, fun p hp hpQ ↦ ?_⟩
    exact ⟨p₀.point, Finset.mem_singleton_self _, dist_le_subsetDiffDiam hp hpQ hp₀ hp₀Q⟩
  · push Not at hne
    refine optRadius_le (C := (∅ : Finset X))
      ⟨subsetDiffDiam_nonneg _ _, Nat.zero_le _, Q, hQP, hQz, fun p hp hpQ ↦ ?_⟩
    exact absurd (hne p hp) hpQ

/-- Under spread bounds, either `diam_z(P) = 0` or `Δ_min ≤ diam_z(P)`. -/
theorem diamWithOutliers_eq_zero_or_ge_dmin {X : Type*} [PseudoMetricSpace X] {z : ℕ}
    {stream P : Finset (TimedPoint X)} {dmin dmax : ℝ}
    (hsp : HasSpreadBounds stream dmin dmax) (hsub : P ⊆ stream) :
    diamWithOutliers z P = 0 ∨ dmin ≤ diamWithOutliers z P := by
  obtain ⟨Q, -, -, hQeq⟩ := exists_outlier_set_eq_diamWithOutliers z P
  rw [← hQeq]
  by_cases hsame : ∀ p ∈ P, p ∉ Q → ∀ q ∈ P, q ∉ Q → p.point = q.point
  · left
    refine le_antisymm (subsetDiffDiam_le le_rfl fun p hp hpQ q hq hqQ ↦ ?_)
      (subsetDiffDiam_nonneg _ _)
    rw [hsame p hp hpQ q hq hqQ, dist_self]
  · right
    push Not at hsame
    obtain ⟨p, hp, hpQ, q, hq, hqQ, hne⟩ := hsame
    exact (hsp.dist_ge_dmin p (hsub hp) q (hsub hq) hne).trans
      (dist_le_subsetDiffDiam hp hpQ hq hqQ)

/-- Under spread bounds, `diam_z(P) ≤ Δ_max`. -/
theorem diamWithOutliers_le_dmax {X : Type*} [PseudoMetricSpace X] {z : ℕ}
    {stream P : Finset (TimedPoint X)} {dmin dmax : ℝ}
    (hsp : HasSpreadBounds stream dmin dmax) (hsub : P ⊆ stream) :
    diamWithOutliers z P ≤ dmax := by
  refine (diamWithOutliers_le (Finset.empty_subset P) (Nat.zero_le z)).trans ?_
  refine subsetDiffDiam_le (le_trans hsp.dmin_pos.le hsp.dmin_le_dmax) fun p hp _ q hq _ ↦ ?_
  exact hsp.dist_le_dmax p (hsub hp) q (hsub hq)

end Papers.arxiv_2109_11853
