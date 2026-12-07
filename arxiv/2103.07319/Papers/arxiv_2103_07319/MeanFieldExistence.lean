module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Desmond John Higham, Henry-Louis de
   Kergorlay, "Epidemics on Hypergraphs: Spectral Thresholds for Extinction", arXiv:2103.07319
   (v1), https://arxiv.org/abs/2103.07319, DOI: https://doi.org/10.1098/rspa.2021.0232. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_07319.MeanFieldStability
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.ODE.Gronwall
import TauCeti.Dynamics.Flow.OfLipschitz

/-!
# Existence and Uniqueness of Solutions to the Mean Field Hypergraph SIS ODE

Proves global forward existence and uniqueness on the unit hypercube `[0, 1]^V` for concave
infection functions (`Theorems 6.4` and `6.5`), as well as local existence, uniqueness, and
exponential convergence near the disease-free equilibrium for `C^1` infection functions near `0`
(`Theorems 6.1` and `6.2`), complementing `MeanFieldStability.lean` under standard Lean axioms.
-/

public section

open Filter Finset Metric Set
open scoped Matrix NNReal Topology

namespace Papers.arxiv_2103_07319

/-- File-local `Fintype` instance for the finite hyperedge set of a hypergraph on a finite
vertex type. -/
noncomputable local instance instFintypeHypergraphEdgeSetME {V : Type*} [Finite V]
    (H : Hypergraph V) : Fintype H.edgeSet := Fintype.ofFinite H.edgeSet

section ConcaveLipschitz

private def clampUnit (x : ℝ) : ℝ := max 0 (min 1 x)

private lemma clampUnit_mem_Icc (x : ℝ) : clampUnit x ∈ Icc (0 : ℝ) 1 := by
  refine ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma clampUnit_eq_self {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : clampUnit x = x := by
  rw [clampUnit, min_eq_right hx.2, max_eq_right hx.1]

private lemma abs_clampUnit_sub_le (x y : ℝ) : |clampUnit x - clampUnit y| ≤ |x - y| := by
  have h1 : |min 1 x - min 1 y| ≤ |x - y| := by
    rcases le_total x 1 with hx | hx <;> rcases le_total y 1 with hy | hy
    · rw [min_eq_right hx, min_eq_right hy]
    · rw [min_eq_right hx, min_eq_left hy, abs_sub_comm, abs_of_nonneg (by linarith),
        abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
    · rw [min_eq_left hx, min_eq_right hy, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]; linarith
    · rw [min_eq_left hx, min_eq_left hy, sub_self, abs_zero]; exact abs_nonneg _
  have h2 : |max 0 (min 1 x) - max 0 (min 1 y)| ≤ |min 1 x - min 1 y| := by
    rcases le_total 0 (min 1 x) with hx | hx <;> rcases le_total 0 (min 1 y) with hy | hy
    · rw [max_eq_right hx, max_eq_right hy]
    · rw [max_eq_right hx, max_eq_left hy, sub_zero, abs_of_nonneg hx,
        abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_left hx, max_eq_right hy, zero_sub, abs_neg, abs_of_nonneg hy,
        abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_left hx, max_eq_left hy, sub_self, abs_zero]; exact abs_nonneg _
  exact h2.trans h1

private lemma concave_monotoneOn_Ici {f : ℝ → ℝ} (hconc : ConcaveOn ℝ (Ici 0) f)
    (hf_nn : ∀ x ≥ 0, 0 ≤ f x) : MonotoneOn f (Ici 0) := by
  intro x hx y hy hxy
  by_contra hlt; push Not at hlt
  have hdiff : 0 < f x - f y := sub_pos.mpr hlt
  have hxy_pos : 0 < y - x := by
    rcases eq_or_lt_of_le hxy with rfl | hlt'
    · exfalso; linarith
    · exact sub_pos.mpr hlt'
  let N : ℝ := (f y + 1) / (f x - f y)
  have hfy_nn : 0 ≤ f y := hf_nn y hy
  have hN_pos : 0 < N := div_pos (by linarith) hdiff
  let z : ℝ := x + (1 + N) * (y - x)
  have hz_mem : z ∈ Ici (0 : ℝ) := by
    have : 0 ≤ x := hx
    have : 0 ≤ (1 + N) * (y - x) := mul_nonneg (by linarith) hxy_pos.le
    change 0 ≤ z; linarith
  have hsum : N / (1 + N) + 1 / (1 + N) = 1 := by
    rw [← add_div, add_comm N 1, div_self (by linarith)]
  have hcomb : (N / (1 + N)) • x + (1 / (1 + N)) • z = y := by
    simp only [smul_eq_mul, z]; field_simp [show 1 + N ≠ 0 by linarith]; ring
  have hcv := hconc.2 hx hz_mem (div_nonneg hN_pos.le (by linarith))
    (div_nonneg zero_le_one (by linarith)) hsum
  rw [hcomb, smul_eq_mul, smul_eq_mul] at hcv
  have hmul := mul_le_mul_of_nonneg_left hcv (show 0 ≤ 1 + N by linarith)
  have heval : (1 + N) * (N / (1 + N) * f x + 1 / (1 + N) * f z) = N * f x + f z := by
    field_simp [show 1 + N ≠ 0 by linarith]
  rw [heval] at hmul
  have hNdiff : N * (f x - f y) = f y + 1 := by
    dsimp only [N]; exact div_mul_cancel₀ _ hdiff.ne'
  have hfz : f z ≤ -1 := by linarith
  linarith [hf_nn z hz_mem]

private lemma concave_sub_le_deriv_zero {f : ℝ → ℝ} (hconc : ConcaveOn ℝ (Ici 0) f)
    (hf0 : f 0 = 0) (hf_diff : DifferentiableAt ℝ f 0) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    f y - f x ≤ deriv f 0 * (y - x) := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simpa [hf0] using concave_le_deriv_zero_mul hconc hf0 hf_diff hxy
  · have htend : Tendsto (fun t : ℝ ↦ slope f 0 t) (𝓝[>] 0) (𝓝 (deriv f 0)) :=
      (hasDerivAt_iff_tendsto_slope.mp hf_diff.hasDerivAt).mono_left
        (nhdsWithin_mono 0 fun _ hz ↦ ne_of_gt (mem_Ioi.mp hz))
    have hbound : (f y - f x) / (y - x) ≤ deriv f 0 := by
      refine ge_of_tendsto htend (eventually_nhdsWithin_iff.mpr ?_)
      filter_upwards [Iio_mem_nhds hx_pos] with t ht_lt ht_gt
      have ht0 : 0 < t := mem_Ioi.mp ht_gt
      have htx : t < x := mem_Iio.mp ht_lt
      have h1 : (f y - f x) / (y - x) ≤ (f x - f t) / (x - t) := by
        have hsum : (y - x) / (y - t) + (x - t) / (y - t) = 1 := by
          field_simp [show y - t ≠ 0 by linarith]; ring
        have hcomb : ((y - x) / (y - t)) • t + ((x - t) / (y - t)) • y = x := by
          simp only [smul_eq_mul]; field_simp [show y - t ≠ 0 by linarith]; ring
        have hcv := hconc.2 (le_of_lt ht0) (le_of_lt (hx_pos.trans hlt))
          (div_nonneg (sub_nonneg.mpr hlt.le) (by linarith))
          (div_nonneg (sub_nonneg.mpr htx.le) (by linarith)) hsum
        rw [hcomb, smul_eq_mul, smul_eq_mul] at hcv
        have hmul := mul_le_mul_of_nonneg_left hcv (show 0 ≤ y - t by linarith)
        have heq : (y - t) * ((y - x) / (y - t) * f t + (x - t) / (y - t) * f y) =
            (y - x) * f t + (x - t) * f y := by
          field_simp [show y - t ≠ 0 by linarith]
        rw [heq] at hmul
        rw [div_le_div_iff₀ (sub_pos.mpr hlt) (sub_pos.mpr htx)]
        nlinarith
      have h2 : (f x - f t) / (x - t) ≤ (f t - f 0) / t := by
        have hsum : (x - t) / x + t / x = 1 := by field_simp [hx_pos.ne']; ring
        have hcomb : ((x - t) / x) • (0 : ℝ) + (t / x) • x = t := by
          simp only [smul_eq_mul, mul_zero, zero_add]; field_simp [hx_pos.ne']
        have hcv := hconc.2 le_rfl (le_of_lt hx_pos)
          (div_nonneg (sub_nonneg.mpr htx.le) hx_pos.le)
          (div_nonneg ht0.le hx_pos.le) hsum
        rw [hcomb, smul_eq_mul, smul_eq_mul] at hcv
        have hmul := mul_le_mul_of_nonneg_left hcv hx_pos.le
        have heq : x * ((x - t) / x * f 0 + t / x * f x) = (x - t) * f 0 + t * f x := by
          field_simp [hx_pos.ne']
        rw [heq] at hmul
        rw [div_le_div_iff₀ (sub_pos.mpr htx) ht0]
        nlinarith
      simpa [slope_def_field, sub_zero] using h1.trans h2
    exact (div_le_iff₀ (sub_pos.mpr hlt)).mp hbound

private lemma concave_abs_sub_le {f : ℝ → ℝ} (hconc : ConcaveOn ℝ (Ici 0) f)
    (hf0 : f 0 = 0) (hf_nn : ∀ x ≥ 0, 0 ≤ f x) (hf_diff : DifferentiableAt ℝ f 0)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |f x - f y| ≤ deriv f 0 * |x - y| := by
  have hmono := concave_monotoneOn_Ici hconc hf_nn
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm (f x) (f y), abs_sub_comm x y,
      abs_of_nonneg (sub_nonneg.mpr (hmono hx hy hxy)), abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact concave_sub_le_deriv_zero hconc hf0 hf_diff hx hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr (hmono hy hx hyx)), abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact concave_sub_le_deriv_zero hconc hf0 hf_diff hy hyx

end ConcaveLipschitz

section HybercubeGlobalExistence

private lemma ode_exp_bound_ext {u u' : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn u (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt u (u' t) t ∧ u' t ≤ c * u t) :
    u b ≤ Real.exp (c * (b - a)) * u a := by
  let w : ℝ → ℝ := fun t ↦ Real.exp (-c * t) * u t
  have hw : ∀ t ∈ Ioo a b, HasDerivAt w (Real.exp (-c * t) * (u' t - c * u t)) t :=
    fun t ht ↦ by
      have hexp : HasDerivAt (fun s ↦ Real.exp (-c * s)) (Real.exp (-c * t) * (-c)) t := by
        simpa using ((hasDerivAt_id t).const_mul (-c)).exp
      convert hexp.mul (hderiv t ht).1 using 1; ring
  have hanti : AntitoneOn w (Icc a b) := antitoneOn_of_deriv_nonpos (convex_Icc a b)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hcont)
    (by rw [interior_Icc]; exact fun t ht ↦ (hw t ht).differentiableAt.differentiableWithinAt)
    (by rw [interior_Icc]; intro t ht; rw [(hw t ht).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (by linarith [(hderiv t ht).2]))
  have hmul := mul_le_mul_of_nonneg_left
    (hanti (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab) (Real.exp_nonneg (c * b))
  have hlhs : Real.exp (c * b) * w b = u b := by
    dsimp only [w]; rw [← mul_assoc, ← Real.exp_add]; simp
  have hrhs : Real.exp (c * b) * w a = Real.exp (c * (b - a)) * u a := by
    dsimp only [w]; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  linarith

private lemma hasDerivAt_min_zero_sq_ext (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (min y 0) ^ 2) (2 * min x 0) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
      convert (hasDerivAt_id' x).mul (hasDerivAt_id' x) using 1
      · ext y; exact sq y
      · ring
    rw [min_eq_left (le_of_lt hx)]
    refine hsq.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx] with y hy; rw [min_eq_left (le_of_lt hy)]
  · simp only [min_self, mul_zero]; rw [hasDerivAt_iff_tendsto_slope_zero]
    have habs0 : Tendsto (fun t : ℝ ↦ |t|) (𝓝 0) (𝓝 0) := by
      simpa using continuous_abs.tendsto (0 : ℝ)
    refine squeeze_zero_norm (fun t ↦ ?_) (habs0.mono_left nhdsWithin_le_nhds)
    by_cases ht : t = 0
    · simp [ht]
    · simp only [zero_add, min_self, sq, zero_mul, sub_zero, smul_eq_mul, Real.norm_eq_abs,
        abs_mul, abs_inv]
      have hle : |min t 0| ≤ |t| := by
        rcases le_total t 0 with h | h
        · rw [min_eq_left h]
        · rw [min_eq_right h, abs_zero]; exact abs_nonneg t
      calc |t|⁻¹ * (|min t 0| * |min t 0|) ≤ |t|⁻¹ * (|t| * |t|) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hle hle (abs_nonneg _) (abs_nonneg _))
              (inv_nonneg.mpr (abs_nonneg _))
        _ = |t| := by field_simp [abs_ne_zero.mpr ht]
  · rw [min_eq_right (le_of_lt hx), mul_zero]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy; rw [min_eq_right (le_of_lt hy)]; ring

private lemma hasDerivAt_max_zero_sq_ext (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (max y 0) ^ 2) (2 * max x 0) x := by
  have heq : (fun y : ℝ ↦ (max y 0) ^ 2) = (fun y : ℝ ↦ (min (-y) 0) ^ 2) := by
    ext y; rcases le_total y 0 with hy | hy
    · rw [max_eq_right hy, min_eq_right (neg_nonneg.mpr hy)]
    · rw [max_eq_left hy, min_eq_left (neg_nonpos.mpr hy), neg_sq]
  have hcomp : HasDerivAt (fun y : ℝ ↦ (min (-y) 0) ^ 2) (2 * min (-x) 0 * (-1)) x :=
    HasDerivAt.comp x (hasDerivAt_min_zero_sq_ext (-x)) (hasDerivAt_neg x)
  rw [heq]; convert hcomp using 1
  rcases le_total x 0 with hx | hx
  · rw [max_eq_right hx, min_eq_right (neg_nonneg.mpr hx)]; ring
  · rw [max_eq_left hx, min_eq_left (neg_nonpos.mpr hx)]; ring

private noncomputable def clampedPartitionedField {V κ : Type*} [Fintype V] [Fintype κ]
    (H : Hypergraph V) (cat : H.edgeSet → κ) (β δ : ℝ) (f : κ → ℝ → ℝ)
    (p : V → ℝ) (i : V) : ℝ :=
  β * (∑ k : κ, ∑ h : H.edgeSet, categoryIncidenceMatrix H cat k i h *
    f k (∑ j : V, clampUnit (p j) * categoryIncidenceMatrix H cat k j h)) *
    (1 - clampUnit (p i)) - δ * p i

private lemma clampedPartitionedField_eq_of_mem_Icc {V κ : Type*} [Fintype V] [Fintype κ]
    (H : Hypergraph V) (cat : H.edgeSet → κ) (β δ : ℝ) (f : κ → ℝ → ℝ)
    {p : V → ℝ} (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) :
    clampedPartitionedField H cat β δ f p = partitionedMeanFieldVectorField H cat β δ f p := by
  ext i
  have hc (j : V) : clampUnit (p j) = p j := clampUnit_eq_self (hp j)
  simp only [clampedPartitionedField, partitionedMeanFieldVectorField_apply, hc]

private lemma clampedPartitionedField_lipschitz {V κ : Type*} [Fintype V] [Fintype κ]
    (H : Hypergraph V) (cat : H.edgeSet → κ) {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    {f : κ → ℝ → ℝ} (hf0 : ∀ k, f k 0 = 0) (hf_nn : ∀ k, ∀ x ≥ 0, 0 ≤ f k x)
    (hconc : ∀ k, ConcaveOn ℝ (Ici 0) (f k)) (hf_diff : ∀ k, DifferentiableAt ℝ (f k) 0) :
    ∃ K : ℝ≥0, LipschitzWith K (clampedPartitionedField H cat β δ f) := by
  let D : ℝ := ∑ k : κ, deriv (f k) 0
  have hD_nn : 0 ≤ D := sum_nonneg fun k _ ↦ by
    have htend : Tendsto (fun t : ℝ ↦ slope (f k) 0 t) (𝓝[>] 0) (𝓝 (deriv (f k) 0)) :=
      (hasDerivAt_iff_tendsto_slope.mp (hf_diff k).hasDerivAt).mono_left
        (nhdsWithin_mono 0 fun _ hz ↦ ne_of_gt (mem_Ioi.mp hz))
    exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ by
      rw [slope_def_field, hf0 k, sub_zero, sub_zero]; exact div_nonneg (hf_nn k t ht.le) ht.le)
  let L₁ : ℝ := β * (Fintype.card H.edgeSet : ℝ) * (Fintype.card V : ℝ) * D
  let L₂ : ℝ := β * (Fintype.card H.edgeSet : ℝ) * (Fintype.card V : ℝ) * D
  let K : ℝ := L₁ + L₂ + δ
  have hK_nn : 0 ≤ K := by
    have hL1 : 0 ≤ L₁ := by dsimp only [L₁]; positivity
    have hL2 : 0 ≤ L₂ := by dsimp only [L₂]; positivity
    dsimp only [K]; linarith
  let Knn : ℝ≥0 := ⟨K, hK_nn⟩
  refine ⟨Knn, lipschitzWith_iff_dist_le_mul.mpr fun p q ↦ ?_⟩
  change dist (clampedPartitionedField H cat β δ f p)
    (clampedPartitionedField H cat β δ f q) ≤ K * dist p q
  rw [dist_pi_le_iff (mul_nonneg hK_nn dist_nonneg)]
  intro i
  have hcat_le1 : ∀ k a h, categoryIncidenceMatrix H cat k a h ≤ 1 := fun k a h ↦ by
    classical simp only [categoryIncidenceMatrix_apply]; split_ifs <;> norm_num
  have hload_nn : ∀ (x : V → ℝ) (k : κ) (h : H.edgeSet),
      0 ≤ ∑ j : V, clampUnit (x j) * categoryIncidenceMatrix H cat k j h := fun x k h ↦
    sum_nonneg fun j _ ↦
      mul_nonneg (clampUnit_mem_Icc (x j)).1 (categoryIncidenceMatrix_nonneg H cat k j h)
  have hload_le : ∀ (x : V → ℝ) (k : κ) (h : H.edgeSet),
      ∑ j : V, clampUnit (x j) * categoryIncidenceMatrix H cat k j h ≤ (Fintype.card V : ℝ) :=
    fun x k h ↦ (sum_le_sum fun j _ ↦ ((mul_le_mul_of_nonneg_left (hcat_le1 k j h)
      (clampUnit_mem_Icc (x j)).1).trans_eq (mul_one _)).trans
        (clampUnit_mem_Icc (x j)).2).trans_eq (by simp)
  have hload_diff : ∀ k h,
      |(∑ j : V, clampUnit (p j) * categoryIncidenceMatrix H cat k j h) -
        (∑ j : V, clampUnit (q j) * categoryIncidenceMatrix H cat k j h)| ≤
        (Fintype.card V : ℝ) * dist p q := fun k h ↦ by
    rw [← sum_sub_distrib]
    simp_rw [← sub_mul]
    calc |∑ j : V, (clampUnit (p j) - clampUnit (q j)) * categoryIncidenceMatrix H cat k j h|
        ≤ ∑ j : V, |(clampUnit (p j) - clampUnit (q j)) *
            categoryIncidenceMatrix H cat k j h| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : V, dist p q := sum_le_sum fun j _ ↦ by
          rw [abs_mul, abs_of_nonneg (categoryIncidenceMatrix_nonneg H cat k j h)]
          exact mul_le_of_le_one_right dist_nonneg (hcat_le1 k j h) |>.trans'
            (mul_le_mul_of_nonneg_right ((abs_clampUnit_sub_le (p j) (q j)).trans
              ((Real.dist_eq (p j) (q j)) ▸ dist_le_pi_dist p q j))
              (categoryIncidenceMatrix_nonneg H cat k j h))
      _ = (Fintype.card V : ℝ) * dist p q := by simp
  let rate (x : V → ℝ) : ℝ :=
    β * ∑ k : κ, ∑ h : H.edgeSet, categoryIncidenceMatrix H cat k i h *
      f k (∑ j : V, clampUnit (x j) * categoryIncidenceMatrix H cat k j h)
  have hrate_bound : ∀ x, |rate x| ≤ L₂ := fun x ↦ by
    dsimp only [rate, L₂]
    rw [abs_mul, abs_of_nonneg hβ]
    have hsum : |∑ k : κ, ∑ h : H.edgeSet, categoryIncidenceMatrix H cat k i h *
          f k (∑ j : V, clampUnit (x j) * categoryIncidenceMatrix H cat k j h)| ≤
        (Fintype.card H.edgeSet : ℝ) * (Fintype.card V : ℝ) * D := by
      calc _ ≤ ∑ k : κ, |∑ h : H.edgeSet, categoryIncidenceMatrix H cat k i h *
                f k (∑ j : V, clampUnit (x j) * categoryIncidenceMatrix H cat k j h)| :=
              abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : κ, ∑ h : H.edgeSet, |categoryIncidenceMatrix H cat k i h *
                f k (∑ j : V, clampUnit (x j) * categoryIncidenceMatrix H cat k j h)| :=
              sum_le_sum fun k _ ↦ abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : κ, ∑ _h : H.edgeSet, (Fintype.card V : ℝ) * deriv (f k) 0 :=
              sum_le_sum fun k _ ↦ sum_le_sum fun h _ ↦ by
                rw [abs_mul, abs_of_nonneg (categoryIncidenceMatrix_nonneg H cat k i h),
                  abs_of_nonneg (hf_nn k _ (hload_nn x k h))]
                have hfk_le : f k (∑ j : V, clampUnit (x j) * categoryIncidenceMatrix H cat k j h) ≤
                    deriv (f k) 0 * (Fintype.card V : ℝ) :=
                  (concave_le_deriv_zero_mul (hconc k) (hf0 k) (hf_diff k)
                    (hload_nn x k h)).trans (mul_le_mul_of_nonneg_left (hload_le x k h)
                    (by
                      have htend : Tendsto (fun t : ℝ ↦ slope (f k) 0 t)
                          (𝓝[>] 0) (𝓝 (deriv (f k) 0)) :=
                        (hasDerivAt_iff_tendsto_slope.mp (hf_diff k).hasDerivAt).mono_left
                          (nhdsWithin_mono 0 fun _ hz ↦ ne_of_gt (mem_Ioi.mp hz))
                      exact ge_of_tendsto htend
                        (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ by
                          rw [slope_def_field, hf0 k, sub_zero, sub_zero]
                          exact div_nonneg (hf_nn k t ht.le) ht.le)))
                calc categoryIncidenceMatrix H cat k i h *
                      f k (∑ j : V, clampUnit (x j) * categoryIncidenceMatrix H cat k j h)
                    ≤ 1 * (deriv (f k) 0 * (Fintype.card V : ℝ)) :=
                      mul_le_mul (hcat_le1 k i h) hfk_le (hf_nn k _ (hload_nn x k h)) zero_le_one
                  _ = (Fintype.card V : ℝ) * deriv (f k) 0 := by ring
        _ = (Fintype.card H.edgeSet : ℝ) * (Fintype.card V : ℝ) * D := by
              simp only [sum_const, card_univ, nsmul_eq_mul, D, mul_sum]
              exact sum_congr rfl fun k _ ↦ by ring
    calc β * |∑ k : κ, ∑ h : H.edgeSet, categoryIncidenceMatrix H cat k i h *
              f k (∑ j : V, clampUnit (x j) * categoryIncidenceMatrix H cat k j h)|
        ≤ β * ((Fintype.card H.edgeSet : ℝ) * (Fintype.card V : ℝ) * D) :=
          mul_le_mul_of_nonneg_left hsum hβ
      _ = β * (Fintype.card H.edgeSet : ℝ) * (Fintype.card V : ℝ) * D := by ring
  have hrate_diff : |rate p - rate q| ≤ L₁ * dist p q := by
    dsimp only [rate, L₁]
    rw [← mul_sub, abs_mul, abs_of_nonneg hβ]
    have hsum : |∑ k : κ, ∑ h : H.edgeSet, categoryIncidenceMatrix H cat k i h *
            f k (∑ j : V, clampUnit (p j) * categoryIncidenceMatrix H cat k j h) -
          ∑ k : κ, ∑ h : H.edgeSet, categoryIncidenceMatrix H cat k i h *
            f k (∑ j : V, clampUnit (q j) * categoryIncidenceMatrix H cat k j h)| ≤
        (Fintype.card H.edgeSet : ℝ) * (Fintype.card V : ℝ) * D * dist p q := by
      rw [← sum_sub_distrib]
      calc _ ≤ ∑ k : κ, |∑ h : H.edgeSet, (categoryIncidenceMatrix H cat k i h *
                f k (∑ j : V, clampUnit (p j) * categoryIncidenceMatrix H cat k j h) -
                categoryIncidenceMatrix H cat k i h *
                f k (∑ j : V, clampUnit (q j) * categoryIncidenceMatrix H cat k j h))| := by
              refine abs_sum_le_sum_abs _ _ |>.trans_eq (sum_congr rfl fun k _ ↦ ?_)
              rw [← sum_sub_distrib]
        _ ≤ ∑ k : κ, ∑ h : H.edgeSet, |categoryIncidenceMatrix H cat k i h *
                (f k (∑ j : V, clampUnit (p j) * categoryIncidenceMatrix H cat k j h) -
                f k (∑ j : V, clampUnit (q j) * categoryIncidenceMatrix H cat k j h))| :=
              sum_le_sum fun k _ ↦ abs_sum_le_sum_abs _ _ |>.trans_eq
                (sum_congr rfl fun h _ ↦ by rw [mul_sub])
        _ ≤ ∑ k : κ, ∑ _h : H.edgeSet,
                deriv (f k) 0 * ((Fintype.card V : ℝ) * dist p q) :=
              sum_le_sum fun k _ ↦ sum_le_sum fun h _ ↦ by
                rw [abs_mul, abs_of_nonneg (categoryIncidenceMatrix_nonneg H cat k i h)]
                have hfk := (concave_abs_sub_le (hconc k) (hf0 k) (hf_nn k) (hf_diff k)
                  (hload_nn p k h) (hload_nn q k h)).trans
                  (mul_le_mul_of_nonneg_left (hload_diff k h) (by
                    have htend : Tendsto (fun t : ℝ ↦ slope (f k) 0 t)
                        (𝓝[>] 0) (𝓝 (deriv (f k) 0)) :=
                      (hasDerivAt_iff_tendsto_slope.mp (hf_diff k).hasDerivAt).mono_left
                        (nhdsWithin_mono 0 fun _ hz ↦ ne_of_gt (mem_Ioi.mp hz))
                    exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦
                      by rw [slope_def_field, hf0 k, sub_zero, sub_zero]
                         exact div_nonneg (hf_nn k t ht.le) ht.le)))
                exact (mul_le_of_le_one_left (abs_nonneg _) (hcat_le1 k i h)).trans hfk
        _ = (Fintype.card H.edgeSet : ℝ) * (Fintype.card V : ℝ) * D * dist p q := by
              simp only [sum_const, card_univ, nsmul_eq_mul, D, mul_sum, sum_mul]
              exact sum_congr rfl fun k _ ↦ by ring
    calc β * _ ≤ β * ((Fintype.card H.edgeSet : ℝ) * (Fintype.card V : ℝ) * D * dist p q) :=
            mul_le_mul_of_nonneg_left hsum hβ
      _ = β * (Fintype.card H.edgeSet : ℝ) * (Fintype.card V : ℝ) * D * dist p q := by ring
  have h1c_le : |1 - clampUnit (p i)| ≤ 1 := by
    have hmem := clampUnit_mem_Icc (p i)
    rw [abs_of_nonneg (sub_nonneg.mpr hmem.2)]; linarith [hmem.1]
  have hprod : |rate p * (1 - clampUnit (p i)) - rate q * (1 - clampUnit (q i))| ≤
      (L₁ + L₂) * dist p q := by
    rw [show rate p * (1 - clampUnit (p i)) - rate q * (1 - clampUnit (q i)) =
        (rate p - rate q) * (1 - clampUnit (p i)) +
          rate q * ((1 - clampUnit (p i)) - (1 - clampUnit (q i))) by ring]
    calc _ ≤ |(rate p - rate q) * (1 - clampUnit (p i))| +
            |rate q * ((1 - clampUnit (p i)) - (1 - clampUnit (q i)))| := abs_add_le _ _
      _ = |rate p - rate q| * |1 - clampUnit (p i)| +
            |rate q| * |clampUnit (q i) - clampUnit (p i)| := by
          rw [abs_mul, abs_mul, show (1 - clampUnit (p i)) - (1 - clampUnit (q i)) =
            clampUnit (q i) - clampUnit (p i) by ring]
      _ ≤ (L₁ * dist p q) * 1 + L₂ * dist p q := add_le_add
          (mul_le_mul hrate_diff h1c_le (abs_nonneg _) (by dsimp only [L₁]; positivity))
          (mul_le_mul (hrate_bound q) ((abs_clampUnit_sub_le (q i) (p i)).trans
            ((Real.dist_eq (q i) (p i)) ▸ (dist_comm q p ▸ dist_le_pi_dist q p i)))
            (abs_nonneg _) (by dsimp only [L₂]; positivity))
      _ = (L₁ + L₂) * dist p q := by ring
  have hpi : |p i - q i| ≤ dist p q := Real.dist_eq (p i) (q i) ▸ dist_le_pi_dist p q i
  rw [Real.dist_eq]
  change |(rate p * (1 - clampUnit (p i)) - δ * p i) -
      (rate q * (1 - clampUnit (q i)) - δ * q i)| ≤ (L₁ + L₂ + δ) * dist p q
  rw [show (rate p * (1 - clampUnit (p i)) - δ * p i) -
      (rate q * (1 - clampUnit (q i)) - δ * q i) =
      (rate p * (1 - clampUnit (p i)) - rate q * (1 - clampUnit (q i))) +
        -(δ * (p i - q i)) by ring]
  calc _ ≤ |rate p * (1 - clampUnit (p i)) - rate q * (1 - clampUnit (q i))| +
          |-(δ * (p i - q i))| := abs_add_le _ _
    _ ≤ (L₁ + L₂) * dist p q + δ * dist p q := add_le_add hprod (by
        rw [abs_neg, abs_mul, abs_of_nonneg hδ]; exact mul_le_mul_of_nonneg_left hpi hδ)
    _ = (L₁ + L₂ + δ) * dist p q := by ring

private lemma clampedPartitionedField_hypercube_invariant {V κ : Type*} [Fintype V] [Fintype κ]
    (H : Hypergraph V) (cat : H.edgeSet → κ) {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ)
    {f : κ → ℝ → ℝ} (hf_nn : ∀ k, ∀ x ≥ 0, 0 ≤ f k x)
    {P : ℝ → (V → ℝ)}
    (hsol : ∀ t ≥ 0, HasDerivAt P (clampedPartitionedField H cat β δ f (P t)) t)
    (hP0 : ∀ i, P 0 i ∈ Icc (0 : ℝ) 1) :
    ∀ t ≥ 0, ∀ i, P t i ∈ Icc (0 : ℝ) 1 := by
  have hcoord : ∀ t ≥ 0, ∀ i : V,
      HasDerivAt (fun s ↦ P s i) (clampedPartitionedField H cat β δ f (P t) i) t :=
    fun t ht i ↦ (ContinuousLinearMap.proj (R := ℝ) (φ :=
      fun _ : V ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t
      (hsol t ht)
  let u : ℝ → ℝ := fun t ↦ ∑ i : V, (min (P t i) 0) ^ 2
  have hu_deriv : ∀ t ≥ 0, HasDerivAt u
      (∑ i : V, 2 * min (P t i) 0 * clampedPartitionedField H cat β δ f (P t) i) t :=
    fun t ht ↦ HasDerivAt.fun_sum fun i _ ↦
      HasDerivAt.comp (h₂ := fun y : ℝ ↦ (min y 0) ^ 2) t
        (hasDerivAt_min_zero_sq_ext (P t i)) (hcoord t ht i)
  have hu_nonpos : ∀ t ≥ 0,
      ∑ i : V, 2 * min (P t i) 0 * clampedPartitionedField H cat β δ f (P t) i ≤ 0 * u t :=
    fun t _ ↦ by
      rw [zero_mul]; refine sum_nonpos fun i _ ↦ ?_
      rcases le_or_gt 0 (P t i) with hi | hi
      · rw [min_eq_right hi]; simp
      · have hclamp : clampUnit (P t i) = 0 := by
          rw [clampUnit, min_eq_right (by linarith), max_eq_left hi.le]
        have hrate_nn : 0 ≤ ∑ k : κ, ∑ h : H.edgeSet, categoryIncidenceMatrix H cat k i h *
            f k (∑ j : V, clampUnit (P t j) * categoryIncidenceMatrix H cat k j h) :=
          sum_nonneg fun k _ ↦ sum_nonneg fun h _ ↦
            mul_nonneg (categoryIncidenceMatrix_nonneg H cat k i h)
              (hf_nn k _ (sum_nonneg fun j _ ↦
                mul_nonneg (clampUnit_mem_Icc (P t j)).1
                  (categoryIncidenceMatrix_nonneg H cat k j h)))
        have hf_pos : 0 ≤ clampedPartitionedField H cat β δ f (P t) i := by
          dsimp only [clampedPartitionedField]
          rw [hclamp, sub_zero, mul_one]
          nlinarith [mul_nonneg hβ.le hrate_nn]
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos zero_le_two (min_le_right _ _)) hf_pos
  have hu0 : u 0 = 0 := sum_eq_zero fun i _ ↦ by
    rw [min_eq_right (hP0 i).1]; norm_num
  have hnonneg : ∀ t ≥ 0, ∀ i, 0 ≤ P t i := fun t ht i ↦ by
    have hu_le : u t ≤ 0 := by
      have h := ode_exp_bound_ext ht
        (fun s hs ↦ (hu_deriv s hs.1).continuousAt.continuousWithinAt)
        fun s hs ↦ ⟨hu_deriv s hs.1.le, hu_nonpos s hs.1.le⟩
      rw [hu0, mul_zero] at h; exact h
    have hsq_le : (min (P t i) 0) ^ 2 ≤ 0 :=
      (single_le_sum (f := fun j : V ↦ (min (P t j) 0) ^ 2) (fun j _ ↦ sq_nonneg _)
        (mem_univ i)).trans hu_le
    have hmin0 : min (P t i) 0 = 0 := sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _))
    linarith [min_le_left (P t i) 0]
  let v : ℝ → ℝ := fun t ↦ ∑ i : V, (max (P t i - 1) 0) ^ 2
  have hv_deriv : ∀ t ≥ 0, HasDerivAt v
      (∑ i : V, 2 * max (P t i - 1) 0 * clampedPartitionedField H cat β δ f (P t) i) t :=
    fun t ht ↦ HasDerivAt.fun_sum fun i _ ↦
      HasDerivAt.comp (h₂ := fun y : ℝ ↦ (max y 0) ^ 2) t
        (hasDerivAt_max_zero_sq_ext (P t i - 1)) ((hcoord t ht i).sub_const 1)
  have hv_nonpos : ∀ t ≥ 0,
      ∑ i : V, 2 * max (P t i - 1) 0 * clampedPartitionedField H cat β δ f (P t) i ≤ 0 * v t :=
    fun t _ ↦ by
      rw [zero_mul]; refine sum_nonpos fun i _ ↦ ?_
      rcases le_or_gt (P t i) 1 with hi | hi
      · rw [max_eq_right (by linarith)]; simp
      · have hclamp : clampUnit (P t i) = 1 := by
          rw [clampUnit, min_eq_left hi.le, max_eq_right zero_le_one]
        have hf_nonpos : clampedPartitionedField H cat β δ f (P t) i ≤ 0 := by
          dsimp only [clampedPartitionedField]
          rw [hclamp, sub_self, mul_zero, zero_sub]
          nlinarith [hδ]
        exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg zero_le_two (le_max_right _ _)) hf_nonpos
  have hv0 : v 0 = 0 := sum_eq_zero fun i _ ↦ by
    rw [max_eq_right (by linarith [(hP0 i).2])]; norm_num
  have hle_one : ∀ t ≥ 0, ∀ i, P t i ≤ 1 := fun t ht i ↦ by
    have hv_le : v t ≤ 0 := by
      have h := ode_exp_bound_ext ht
        (fun s hs ↦ (hv_deriv s hs.1).continuousAt.continuousWithinAt)
        fun s hs ↦ ⟨hv_deriv s hs.1.le, hv_nonpos s hs.1.le⟩
      rw [hv0, mul_zero] at h; exact h
    have hsq_le : (max (P t i - 1) 0) ^ 2 ≤ 0 :=
      (single_le_sum (f := fun j : V ↦ (max (P t j - 1) 0) ^ 2) (fun j _ ↦ sq_nonneg _)
        (mem_univ i)).trans hv_le
    have hmax0 : max (P t i - 1) 0 = 0 := sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _))
    linarith [le_max_left (P t i - 1) 0]
  exact fun t ht i ↦ ⟨hnonneg t ht i, hle_one t ht i⟩

/-- Global forward existence and uniqueness on `[0, 1]^V` for the partitioned mean field
hypergraph SIS ODE (`Theorems 6.5` / `6.4` well-posedness). -/
theorem existsUnique_partitionedMeanFieldSolution_hypercube {V κ : Type*} [Fintype V] [Fintype κ]
    (H : Hypergraph V) (cat : H.edgeSet → κ) {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ)
    {f : κ → ℝ → ℝ} (hf0 : ∀ k, f k 0 = 0) (hf_nn : ∀ k, ∀ x ≥ 0, 0 ≤ f k x)
    (hconc : ∀ k, ConcaveOn ℝ (Ici 0) (f k)) (hf_diff : ∀ k, DifferentiableAt ℝ (f k) 0)
    {P₀ : V → ℝ} (hP₀ : ∀ i, P₀ i ∈ Icc (0 : ℝ) 1) :
    ∃ P : ℝ → (V → ℝ),
      P 0 = P₀ ∧
      IsMeanFieldSolution (partitionedMeanFieldVectorField H cat β δ f) P ∧
      (∀ t ≥ 0, ∀ i, P t i ∈ Icc (0 : ℝ) 1) ∧
      ∀ Q : ℝ → (V → ℝ), Q 0 = P₀ →
        IsMeanFieldSolution (partitionedMeanFieldVectorField H cat β δ f) Q →
        EqOn Q P (Ici 0) := by
  obtain ⟨K, hv_lip⟩ := clampedPartitionedField_lipschitz H cat hβ.le hδ.le hf0 hf_nn hconc hf_diff
  let P : ℝ → (V → ℝ) := fun t ↦
    TauCeti.flowOfLipschitz (clampedPartitionedField H cat β δ f) hv_lip t P₀
  have hP_zero : P 0 = P₀ := by simp [P]
  have hP_ext : ∀ t ≥ 0, HasDerivAt P (clampedPartitionedField H cat β δ f (P t)) t :=
    fun t _ ↦ TauCeti.hasDerivAt_flowOfLipschitz hv_lip P₀ t
  have hP_inv : ∀ t ≥ 0, ∀ i, P t i ∈ Icc (0 : ℝ) 1 :=
    clampedPartitionedField_hypercube_invariant H cat hβ hδ hf_nn hP_ext (fun i ↦ hP_zero ▸ hP₀ i)
  have hP_sol : IsMeanFieldSolution (partitionedMeanFieldVectorField H cat β δ f) P :=
    (IsMeanFieldSolution_def _ _).mpr fun t ht ↦ by
      rw [← clampedPartitionedField_eq_of_mem_Icc H cat β δ f (hP_inv t ht)]
      exact hP_ext t ht
  refine ⟨P, hP_zero, hP_sol, hP_inv, fun Q hQ0 hQ_sol t ht ↦ ?_⟩
  have hQ_inv : ∀ s ≥ 0, ∀ i, Q s i ∈ Icc (0 : ℝ) 1 :=
    partitionedMeanField_hypercube_invariant H cat hβ hδ hf0 hf_nn (fun k ↦ hf_diff k) hQ_sol
      (fun i ↦ hQ0 ▸ hP₀ i)
  have hQ_sol' := (IsMeanFieldSolution_def _ _).mp hQ_sol
  have hP_sol' := (IsMeanFieldSolution_def _ _).mp hP_sol
  have hQ_cont : ContinuousOn (fun s ↦ Q s - P s) (Ici 0) :=
    fun s hs ↦ ((hQ_sol' s hs).continuousAt.continuousWithinAt).sub
      ((hP_sol' s hs).continuousAt.continuousWithinAt)
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ t from ht) with rfl | ht_pos
  · exact hQ0.trans hP_zero.symm
  · have hgron := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := fun s ↦ Q s - P s) (δ := 0) (K := (K : ℝ)) (ε := 0) (a := 0) (b := t)
      (hQ_cont.mono Icc_subset_Ici_self)
      (fun s hs ↦ ((hQ_sol' s hs.1).sub (hP_sol' s hs.1)).hasDerivWithinAt)
      (by simp [hQ0, hP_zero])
      (fun s hs ↦ by
        have hQs := clampedPartitionedField_eq_of_mem_Icc H cat β δ f (hQ_inv s hs.1)
        have hPs := clampedPartitionedField_eq_of_mem_Icc H cat β δ f (hP_inv s hs.1)
        change ‖partitionedMeanFieldVectorField H cat β δ f (Q s) -
          partitionedMeanFieldVectorField H cat β δ f (P s)‖ ≤ K * ‖Q s - P s‖ + 0
        rw [← hQs, ← hPs, add_zero]
        exact hv_lip.norm_sub_le (Q s) (P s))
      t ⟨ht, le_rfl⟩
    simp only [gronwallBound, zero_mul, add_zero, zero_div, ite_self] at hgron
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hgron)

private lemma categoryIncidenceMatrix_unit_eq {V : Type*} (H : Hypergraph V) (i : V)
    (h : H.edgeSet) :
    categoryIncidenceMatrix H (fun _ : H.edgeSet ↦ ()) () i h = incidenceMatrix H i h := by
  classical
  simp only [categoryIncidenceMatrix_apply, incidenceMatrix_apply, true_and]

/-- Global forward existence and uniqueness on `[0, 1]^V` for the unpartitioned mean field
hypergraph SIS ODE (`Theorem 6.4` well-posedness). -/
theorem existsUnique_meanFieldSolution_hypercube {V : Type*} [Fintype V]
    (H : Hypergraph V) {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) {f : ℝ → ℝ}
    (hf0 : f 0 = 0) (hf_nn : ∀ x ≥ 0, 0 ≤ f x) (hconc : ConcaveOn ℝ (Ici 0) f)
    (hf_diff : DifferentiableAt ℝ f 0) {P₀ : V → ℝ} (hP₀ : ∀ i, P₀ i ∈ Icc (0 : ℝ) 1) :
    ∃ P : ℝ → (V → ℝ),
      P 0 = P₀ ∧
      IsMeanFieldSolution (meanFieldVectorField H β δ f) P ∧
      (∀ t ≥ 0, ∀ i, P t i ∈ Icc (0 : ℝ) 1) ∧
      ∀ Q : ℝ → (V → ℝ), Q 0 = P₀ →
        IsMeanFieldSolution (meanFieldVectorField H β δ f) Q →
        EqOn Q P (Ici 0) := by
  have heq : meanFieldVectorField H β δ f =
      partitionedMeanFieldVectorField H (fun _ : H.edgeSet ↦ ()) β δ (fun _ : Unit ↦ f) := by
    ext p i
    simp [meanFieldVectorField_apply, partitionedMeanFieldVectorField_apply,
      categoryIncidenceMatrix_unit_eq]
  rw [heq]
  exact existsUnique_partitionedMeanFieldSolution_hypercube H (fun _ : H.edgeSet ↦ ()) hβ hδ
    (fun _ ↦ hf0) (fun _ ↦ hf_nn) (fun _ ↦ hconc) (fun _ ↦ hf_diff) hP₀

end HybercubeGlobalExistence

section LocalEquilibriumExistence

private lemma contDiffAt_partitionedMeanFieldVectorField {V κ : Type*} [Fintype V] [Fintype κ]
    (H : Hypergraph V) (cat : H.edgeSet → κ) (β δ : ℝ) {f : κ → ℝ → ℝ}
    (hf : ∀ k, ContDiffAt ℝ 1 (f k) 0) :
    ContDiffAt ℝ 1 (partitionedMeanFieldVectorField H cat β δ f) 0 := by
  have hfun : partitionedMeanFieldVectorField H cat β δ f = fun p : V → ℝ ↦ fun i : V ↦
      β * (∑ k : κ, ∑ h : H.edgeSet, categoryIncidenceMatrix H cat k i h *
        f k (∑ j : V, p j * categoryIncidenceMatrix H cat k j h)) * (1 - p i) - δ * p i := by
    ext p i; exact partitionedMeanFieldVectorField_apply H cat β δ f p i
  rw [hfun, contDiffAt_pi]
  intro i
  have hload (k : κ) (h : H.edgeSet) :
      ContDiffAt ℝ 1 (fun p : V → ℝ ↦ ∑ j : V, p j * categoryIncidenceMatrix H cat k j h) 0 :=
    ContDiffAt.sum fun j _ ↦
      ((contDiff_apply ℝ (fun _ : V ↦ ℝ) j).contDiffAt).mul contDiffAt_const
  have hrate : ContDiffAt ℝ 1 (fun p : V → ℝ ↦
      β * ∑ k : κ, ∑ h : H.edgeSet, categoryIncidenceMatrix H cat k i h *
        f k (∑ j : V, p j * categoryIncidenceMatrix H cat k j h)) 0 := by
    refine contDiffAt_const.mul (ContDiffAt.sum fun k _ ↦ ContDiffAt.sum fun h _ ↦ ?_)
    have h0_load : (∑ j : V, (0 : V → ℝ) j * categoryIncidenceMatrix H cat k j h) = 0 := by simp
    have hfk : ContDiffAt ℝ 1 (f k) (∑ j : V, (0 : V →
      ℝ) j * categoryIncidenceMatrix H cat k j h) :=
      h0_load ▸ hf k
    exact contDiffAt_const.mul (hfk.comp 0 (hload k h))
  have h1p : ContDiffAt ℝ 1 (fun p : V → ℝ ↦ 1 - p i) 0 :=
    contDiffAt_const.sub (contDiff_apply ℝ (fun _ : V ↦ ℝ) i).contDiffAt
  exact (hrate.mul h1p).sub
    (contDiffAt_const.mul (contDiff_apply ℝ (fun _ : V ↦ ℝ) i).contDiffAt)

/-- Local forward existence, uniqueness, and exponential convergence near `0` for the partitioned
mean field hypergraph SIS ODE when each `f_k` is `C¹` near `0` (`Theorem 6.2` well-posedness). -/
theorem exists_local_partitionedMeanFieldSolution {V κ : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] [Fintype κ] (H : Hypergraph V) (cat : H.edgeSet → κ) {β δ : ℝ}
    (hβ : 0 < β) (hδ : 0 < δ) {f : κ → ℝ → ℝ} (hf0 : ∀ k, f k 0 = 0)
    (hf_c1 : ∀ k, ContDiffAt ℝ 1 (f k) 0)
    (hspec : largestEigenvalue (weightedCategoryMatrix_isHermitian H cat f) * (β / δ) < 1) :
    ∃ γ > 0, ∀ P₀ : V → ℝ, ‖WithLp.toLp 2 P₀‖ < γ →
      ∃ P : ℝ → (V → ℝ),
        P 0 = P₀ ∧
        IsMeanFieldSolution (partitionedMeanFieldVectorField H cat β δ f) P ∧
        (∀ t ≥ 0, ‖WithLp.toLp 2 (P t)‖ ≤
          ‖WithLp.toLp 2 P₀‖ *
            Real.exp (-((δ - β * largestEigenvalue
              (weightedCategoryMatrix_isHermitian H cat f)) / 2) * t)) ∧
        Tendsto (fun t ↦ ‖WithLp.toLp 2 (P t)‖) atTop (𝓝 0) := by
  let E := EuclideanSpace ℝ V
  let toE : (V → ℝ) ≃L[ℝ] E := (WithLp.linearEquiv 2 ℝ (V → ℝ)).symm.toContinuousLinearEquiv
  let ofE : E ≃L[ℝ] (V → ℝ) := (WithLp.linearEquiv 2 ℝ (V → ℝ)).toContinuousLinearEquiv
  let v : E → E := fun x ↦ toE (partitionedMeanFieldVectorField H cat β δ f (ofE x))
  have hv_c1 : ContDiffAt ℝ 1 v 0 :=
    (toE.contDiff.contDiffAt).comp 0
      ((contDiffAt_partitionedMeanFieldVectorField H cat β δ hf_c1).comp 0
        ofE.contDiff.contDiffAt)
  obtain ⟨U, hU_nhds, hU_c1⟩ := hv_c1.contDiffOn (m := 1) le_rfl (by simp)
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.mp hU_nhds
  let U₀ : Set E := ball 0 r₀
  have hU₀_open : IsOpen U₀ := isOpen_ball
  have h0U₀ : (0 : E) ∈ U₀ := mem_ball_self hr₀_pos
  have hv_on : ContDiffOn ℝ 1 v U₀ := hU_c1.mono hr₀_sub
  have hv0 : v 0 = 0 := by
    simp [v, ofE, toE, partitionedMeanFieldVectorField_zero H cat β δ hf0]
  let J₀ : Matrix V V ℝ := partitionedMeanFieldJacobian H cat β δ f 0
  have hJ₀_eq : J₀ = β • weightedCategoryMatrix H cat f - Matrix.diagonal (fun _ ↦ δ) :=
    partitionedMeanFieldJacobian_zero H cat β δ hf0
  have hβW := (weightedCategoryMatrix_isHermitian H cat f).smul (IsSelfAdjoint.all β)
  have hJ₀_herm : J₀.IsHermitian := by
    rw [hJ₀_eq]; exact isHermitian_sub_diagonal hβW _
  have hf_diff : ∀ k, DifferentiableAt ℝ (f k) 0 := fun k ↦ (hf_c1 k).differentiableAt (by simp)
  have hfderiv_g : HasFDerivAt (partitionedMeanFieldVectorField H cat β δ f)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' J₀)) 0 :=
    hasFDerivAt_partitionedMeanFieldVectorField H cat β δ fun k _ ↦ by simpa using hf_diff k
  let A : E →L[ℝ] E :=
    toE.toContinuousLinearMap.comp
      ((LinearMap.toContinuousLinearMap (Matrix.toLin' J₀)).comp ofE.toContinuousLinearMap)
  have hofE0 : ofE 0 = 0 := map_zero ofE
  have hvA : HasFDerivAt v A 0 := by
    have h1 : HasFDerivAt (fun x : E ↦ partitionedMeanFieldVectorField H cat β δ f (ofE x))
        ((LinearMap.toContinuousLinearMap (Matrix.toLin' J₀)).comp ofE.toContinuousLinearMap)
        0 := by
      rw [← hofE0] at hfderiv_g
      exact hfderiv_g.comp (0 : E) ofE.hasFDerivAt
    exact (toE.hasFDerivAt (x := partitionedMeanFieldVectorField H cat β δ f (ofE 0))).comp
      (0 : E) h1
  let c : ℝ := δ - β * largestEigenvalue (weightedCategoryMatrix_isHermitian H cat f)
  have hc_pos : 0 < c := by
    have hmul := mul_lt_mul_of_pos_right hspec hδ
    have h1 : largestEigenvalue (weightedCategoryMatrix_isHermitian H cat f) * (β / δ) * δ =
        β * largestEigenvalue (weightedCategoryMatrix_isHermitian H cat f) := by
      field_simp [hδ.ne']
    dsimp only [c]; linarith
  have heig : largestEigenvalue hJ₀_herm ≤ -c := by
    rw [largestEigenvalue_congr hJ₀_eq hJ₀_herm (isHermitian_sub_diagonal hβW _),
      largestEigenvalue_sub_scalar hβW δ,
      largestEigenvalue_smul_nonneg (weightedCategoryMatrix_isHermitian H cat f) hβ.le]
    dsimp only [c]; linarith
  have hofE (x : E) : ofE x = x.ofLp := rfl
  have htoE (y : V → ℝ) : toE y = WithLp.toLp 2 y := rfl
  have hneg : ∀ h : E, @inner ℝ _ _ (A h) h ≤ -c * ‖h‖ ^ 2 := fun h ↦ by
    have hinner : @inner ℝ _ _ (A h) h = h.ofLp ⬝ᵥ (J₀ *ᵥ h.ofLp) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [A, ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe,
        Function.comp_apply, LinearMap.coe_toContinuousLinearMap', star_trivial,
        hofE, htoE, WithLp.ofLp_toLp, Matrix.toLin'_apply]
    have hsq : h.ofLp ⬝ᵥ h.ofLp = ‖h‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
    rw [hinner, ← hsq]
    exact (dotProduct_mulVec_le_largestEigenvalue hJ₀_herm h.ofLp).trans
      (mul_le_mul_of_nonneg_right heig (by rw [hsq]; positivity))
  obtain ⟨γ, hγ_pos, hflow⟩ := ODE.existsUnique_globalForward_expConv_of_hasFDerivAt_negDef
    hU₀_open hv_on h0U₀ hv0 hvA (V := (⊤ : Submodule ℝ E))
    (by simp) (fun _ _ ↦ Submodule.mem_top) hc_pos
    (fun h _ ↦ hneg h)
  refine ⟨γ, hγ_pos, fun P₀ hP₀ ↦ ?_⟩
  obtain ⟨ξ, hξ0, hξ_sol, _⟩ :=
    hflow (WithLp.toLp 2 P₀) Submodule.mem_top (by simpa using hP₀)
  let P : ℝ → (V → ℝ) := fun t ↦ ofE (ξ t)
  refine ⟨P, by simp [P, hξ0, hofE], (IsMeanFieldSolution_def _ _).mpr fun t ht ↦ ?_,
    fun t ht ↦ ?_, ?_⟩
  · have hd := (ofE.hasFDerivAt (x := ξ t)).comp_hasDerivAt t (hξ_sol t ht).2.2.1
    have hcoord : ∀ i : V, HasFDerivAt (fun s ↦ P s i)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i).comp
          (ContinuousLinearMap.toSpanSingleton ℝ (ofE (v (ξ t))))) t := fun i ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i).hasFDerivAt.comp t
        hd.hasFDerivAt
    have hfderiv := (hasFDerivAt_pi.mpr hcoord).hasDerivAt
    have heval : (ContinuousLinearMap.pi fun i ↦
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i).comp
          (ContinuousLinearMap.toSpanSingleton ℝ (ofE (v (ξ t))))) 1 =
        partitionedMeanFieldVectorField H cat β δ f (P t) := by
      ext i
      simp [P, v, hofE, htoE]
    rwa [heval] at hfderiv
  · have hle := (hξ_sol t ht).2.2.2
    rw [sub_zero, sub_zero] at hle
    have hnorm : ‖WithLp.toLp 2 (P t)‖ = ‖ξ t‖ := by
      simp [P, hofE]
    rwa [hnorm]
  · have hbound : ∀ t ≥ 0, ‖WithLp.toLp 2 (P t)‖ ≤
        Real.exp (-(c / 2) * t) * ‖WithLp.toLp 2 P₀‖ := fun t ht ↦ by
      have hle := (hξ_sol t ht).2.2.2
      rw [sub_zero, sub_zero, mul_comm] at hle
      have hnorm : ‖WithLp.toLp 2 (P t)‖ = ‖ξ t‖ := by
        simp [P, hofE]
      rwa [hnorm]
    have hneg_half : -(c / 2) < 0 := by linarith
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_ge_atTop (0 : ℝ) |>.mono hbound)
      (by simpa using (Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg hneg_half tendsto_id)).mul_const _)

/-- Local forward existence, uniqueness, and exponential convergence near `0` for the
unpartitioned mean field hypergraph SIS ODE when `f` is `C¹` near `0` (`Theorem 6.1`
well-posedness). -/
theorem exists_local_meanFieldSolution {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (H : Hypergraph V) {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) {f : ℝ → ℝ}
    (hf0 : f 0 = 0) (hf_nn : ∀ x ≥ 0, 0 ≤ f x) (hf_c1 : ContDiffAt ℝ 1 f 0)
    (hspec : largestEigenvalue (cooccurrenceMatrix_isHermitian H) * (deriv f 0 * β / δ) < 1) :
    ∃ γ > 0, ∀ P₀ : V → ℝ, ‖WithLp.toLp 2 P₀‖ < γ →
      ∃ P : ℝ → (V → ℝ),
        P 0 = P₀ ∧
        IsMeanFieldSolution (meanFieldVectorField H β δ f) P ∧
        (∀ t ≥ 0, ‖WithLp.toLp 2 (P t)‖ ≤
          ‖WithLp.toLp 2 P₀‖ *
            Real.exp (-((δ - β * deriv f 0 *
              largestEigenvalue (cooccurrenceMatrix_isHermitian H)) / 2) * t)) ∧
        Tendsto (fun t ↦ ‖WithLp.toLp 2 (P t)‖) atTop (𝓝 0) := by
  have heq : meanFieldVectorField H β δ f =
      partitionedMeanFieldVectorField H (fun _ : H.edgeSet ↦ ()) β δ (fun _ : Unit ↦ f) := by
    ext p i
    simp [meanFieldVectorField_apply, partitionedMeanFieldVectorField_apply,
      categoryIncidenceMatrix_unit_eq]
  have hf_diff : DifferentiableAt ℝ f 0 := hf_c1.differentiableAt (by simp)
  have hderiv0 : 0 ≤ deriv f 0 := by
    have htend : Tendsto (fun t : ℝ ↦ slope f 0 t) (𝓝[>] 0) (𝓝 (deriv f 0)) :=
      (hasDerivAt_iff_tendsto_slope.mp hf_diff.hasDerivAt).mono_left
        (nhdsWithin_mono 0 fun _ hz ↦ ne_of_gt (mem_Ioi.mp hz))
    exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ by
      rw [slope_def_field, hf0, sub_zero, sub_zero]; exact div_nonneg (hf_nn t ht.le) ht.le)
  have hW_eq : weightedCategoryMatrix H (fun _ : H.edgeSet ↦ ()) (fun _ : Unit ↦ f) =
      deriv f 0 • cooccurrenceMatrix H := by
    ext i j
    simp [weightedCategoryMatrix_def, categoryCooccurrenceMatrix_apply, cooccurrenceMatrix_apply,
      categoryIncidenceMatrix_unit_eq]
  have heig_eq : largestEigenvalue
      (weightedCategoryMatrix_isHermitian H (fun _ : H.edgeSet ↦ ()) (fun _ : Unit ↦ f)) =
      deriv f 0 * largestEigenvalue (cooccurrenceMatrix_isHermitian H) := by
    rw [largestEigenvalue_congr hW_eq _
      ((cooccurrenceMatrix_isHermitian H).smul (IsSelfAdjoint.all (deriv f 0))),
      largestEigenvalue_smul_nonneg (cooccurrenceMatrix_isHermitian H) hderiv0]
  have hspec' : largestEigenvalue
      (weightedCategoryMatrix_isHermitian H (fun _ : H.edgeSet ↦ ()) (fun _ : Unit ↦ f)) *
      (β / δ) < 1 := by
    rw [heig_eq]
    linarith [show deriv f 0 * largestEigenvalue (cooccurrenceMatrix_isHermitian H) * (β / δ) =
      largestEigenvalue (cooccurrenceMatrix_isHermitian H) * (deriv f 0 * β / δ) by ring]
  have hres := exists_local_partitionedMeanFieldSolution H (fun _ : H.edgeSet ↦ ()) hβ hδ
    (fun _ ↦ hf0) (fun _ ↦ hf_c1) hspec'
  rw [← heq, heig_eq] at hres
  simpa only [show β * (deriv f 0 * largestEigenvalue (cooccurrenceMatrix_isHermitian H)) =
    β * deriv f 0 * largestEigenvalue (cooccurrenceMatrix_isHermitian H) by ring] using hres

end LocalEquilibriumExistence

end Papers.arxiv_2103_07319
