module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sophie Leuchtner, Carlos M. Nicolas, Andrew
   Suk, "A note on visible islands", arXiv:2109.00022 (v3), https://arxiv.org/abs/2109.00022.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_00022.Defs

import Mathlib.Analysis.Convex.Between
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Collinear-Triplet Blow-Up of Planar Point Sets

This module formalizes the collinear-triplet replacement construction from Section 2 of Sophie
Leuchtner, Carlos M. Nicolás, and Andrew Suk, *A note on visible islands* (`arXiv:2109.00022v3`),
proved under standard Lean axioms.

Given any finite planar point set `H` with no three collinear points, each point `p ∈ H` is
replaced by a collinear triple `{p - r • d, p, p + r • d}` along an explicit direction `d`
(`tripletDir H`) non-parallel to every secant of `H`, with step size `r > 0` (`tripletRadius H`)
small enough both to preserve general position on triples from distinct parents (avoiding four
collinear points) and to keep the entire triplet of any interior point
`p ∈ H ∩ interior (convexHull ℝ ↑S)` inside the convex hull of any choice of triplet
representatives for `S ⊆ H`.

## Main declarations

* `Papers.arxiv_2109_00022.tripletDir`, `Papers.arxiv_2109_00022.tripletRadius`: explicit
  non-secant direction vector and positive perturbation step size associated to `H`.
* `Papers.arxiv_2109_00022.tripletLeft`, `Papers.arxiv_2109_00022.tripletRight`,
  `Papers.arxiv_2109_00022.tripletOf`, `Papers.arxiv_2109_00022.tripletBlowup`: collinear
  triplet replacing each parent `p ∈ H` and the resulting blow-up set of cardinality `3 * H.card`.
* `Papers.arxiv_2109_00022.tripletBlowup_not_hasCollinearSubset_four`: if `H` has no `3`
  collinear points, then `tripletBlowup H` has no `4` collinear points.
* `Papers.arxiv_2109_00022.tripletBlowup_subset_convexHull_of_mem_interior`: if `S ⊆ H`,
  `p ∈ H` lies in `interior (convexHull ℝ ↑S)`, and `Ŝ` meets `tripletOf H s` for every `s ∈ S`,
  then `tripletOf H p ⊆ convexHull ℝ ↑Ŝ`.

## Source correspondence

* Section 2 (`main.tex`, lines 138–142):
  `tripletDir`, `tripletRadius`, `tripletLeft`, `tripletRight`, `tripletOf`, `tripletBlowup`,
  `tripletBlowup_card`, `tripletBlowup_not_hasCollinearSubset_four`,
  `tripletBlowup_subset_convexHull_of_mem_interior`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_00022

open EuclideanGeometry

private abbrev Point2 : Type := EuclideanSpace ℝ (Fin 2)

/-! ### Coordinate $L^\infty$ gauge and 2D cross-product helpers -/

private def coordNorm (u : Point2) : ℝ := max |xCoord u| |yCoord u|

private lemma coordNorm_nonneg (u : Point2) : 0 ≤ coordNorm u :=
  (abs_nonneg _).trans (le_max_left _ _)

private lemma abs_xCoord_le_coordNorm (u : Point2) : |xCoord u| ≤ coordNorm u := le_max_left _ _

private lemma abs_yCoord_le_coordNorm (u : Point2) : |yCoord u| ≤ coordNorm u := le_max_right _ _

private lemma coordNorm_zero : coordNorm 0 = 0 := by simp [coordNorm]

private lemma coordNorm_neg (u : Point2) : coordNorm (-u) = coordNorm u := by simp [coordNorm]

private lemma coordNorm_smul (c : ℝ) (u : Point2) : coordNorm (c • u) = |c| * coordNorm u := by
  simp [coordNorm, abs_mul, mul_max_of_nonneg _ _ (abs_nonneg c)]

private lemma coordNorm_add_le (u v : Point2) : coordNorm (u + v) ≤ coordNorm u + coordNorm v :=
  max_le ((abs_add_le (xCoord u) (xCoord v)).trans
      (add_le_add (abs_xCoord_le_coordNorm u) (abs_xCoord_le_coordNorm v)))
    ((abs_add_le (yCoord u) (yCoord v)).trans
      (add_le_add (abs_yCoord_le_coordNorm u) (abs_yCoord_le_coordNorm v)))

private lemma coordNorm_sub_le (u v : Point2) : coordNorm (u - v) ≤ coordNorm u + coordNorm v := by
  simpa [sub_eq_add_neg, coordNorm_neg] using coordNorm_add_le u (-v)

private def cross2 (u v : Point2) : ℝ := xCoord u * yCoord v - yCoord u * xCoord v

private lemma abs_cross2_le (u v : Point2) : |cross2 u v| ≤ 2 * coordNorm u * coordNorm v := by
  have h1 : |xCoord u * yCoord v| ≤ coordNorm u * coordNorm v := by
    rw [abs_mul]
    exact mul_le_mul (abs_xCoord_le_coordNorm u) (abs_yCoord_le_coordNorm v)
      (abs_nonneg _) (coordNorm_nonneg u)
  have h2 : |yCoord u * xCoord v| ≤ coordNorm u * coordNorm v := by
    rw [abs_mul]
    exact mul_le_mul (abs_yCoord_le_coordNorm u) (abs_xCoord_le_coordNorm v)
      (abs_nonneg _) (coordNorm_nonneg u)
  have hsub : |cross2 u v| ≤ |xCoord u * yCoord v| + |yCoord u * xCoord v| := abs_sub _ _
  linarith

private lemma cross2_add_sub (u v e₂ e₃ : Point2) :
    cross2 (u + e₂) (v + e₃) - cross2 u v = cross2 u e₃ + cross2 e₂ v + cross2 e₂ e₃ := by
  unfold cross2; simp only [xCoord_add, yCoord_add]; ring

private lemma cross2_sub_eq_zero_of_collinear {a b c : Point2}
    (hcol : Collinear ℝ ({a, b, c} : Set Point2)) : cross2 (b - a) (c - a) = 0 := by
  rw [collinear_iff_of_mem (p₀ := a) (by simp)] at hcol
  rcases hcol with ⟨v, hv⟩
  obtain ⟨tb, htb⟩ := hv b (by simp)
  obtain ⟨tc, htc⟩ := hv c (by simp)
  have hb : b - a = tb • v := by rw [htb, vadd_eq_add]; abel
  have hc : c - a = tc • v := by rw [htc, vadd_eq_add]; abel
  rw [hb, hc]; unfold cross2; simp only [xCoord_smul, yCoord_smul]; ring

private lemma collinear_of_cross2_sub_eq_zero {a b c : Point2} (hcr : cross2 (b - a) (c - a) = 0) :
    Collinear ℝ ({a, b, c} : Set Point2) := by
  unfold cross2 at hcr
  simp only [xCoord_sub, yCoord_sub] at hcr
  by_cases hab : b = a
  · subst hab
    have hset : ({b, b, c} : Set Point2) = {b, c} := by ext z; simp
    rw [hset]; exact collinear_pair ℝ b c
  · have hcoords : xCoord b - xCoord a ≠ 0 ∨ yCoord b - yCoord a ≠ 0 := by
      by_contra hall; push Not at hall
      exact hab (ext_xCoord_yCoord (sub_eq_zero.mp hall.1) (sub_eq_zero.mp hall.2))
    have hc_line : c ∈ line[ℝ, a, b] := by
      rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
      rcases hcoords with hx | hy
      · refine ⟨(xCoord c - xCoord a) / (xCoord b - xCoord a), ?_⟩
        rw [AffineMap.lineMap_apply_module']; apply ext_xCoord_yCoord
        · simp only [xCoord_add, xCoord_smul, xCoord_sub]; field_simp [hx]; ring
        · simp only [yCoord_add, yCoord_smul, yCoord_sub]; field_simp [hx]; linarith
      · refine ⟨(yCoord c - yCoord a) / (yCoord b - yCoord a), ?_⟩
        rw [AffineMap.lineMap_apply_module']; apply ext_xCoord_yCoord
        · simp only [xCoord_add, xCoord_smul, xCoord_sub]; field_simp [hy]; linarith
        · simp only [yCoord_add, yCoord_smul, yCoord_sub]; field_simp [hy]; ring
    refine (collinear_insert_of_mem_affineSpan_pair hc_line).subset fun z hz ↦ ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto

/-! ### Perturbed 3-point simplex lemma for convex-hull interiors -/

private lemma mem_convex_of_close_to_simplex {U : Set Point2} (hU : Convex ℝ U)
    {c z₀ z₁ z₂ y : Point2} {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : δ ≤ ρ / 100)
    (hz₀U : z₀ ∈ U) (hz₁U : z₁ ∈ U) (hz₂U : z₂ ∈ U)
    (hz₀ : coordNorm (z₀ - (c + mkPoint2 ρ 0)) ≤ δ)
    (hz₁ : coordNorm (z₁ - (c + mkPoint2 (-ρ) ρ)) ≤ δ)
    (hz₂ : coordNorm (z₂ - (c + mkPoint2 (-ρ) (-ρ))) ≤ δ)
    (hy : coordNorm (y - c) ≤ δ) : y ∈ U := by
  have hz₀x := abs_le.mp ((abs_xCoord_le_coordNorm _).trans hz₀)
  have hz₀y := abs_le.mp ((abs_yCoord_le_coordNorm _).trans hz₀)
  have hz₁x := abs_le.mp ((abs_xCoord_le_coordNorm _).trans hz₁)
  have hz₁y := abs_le.mp ((abs_yCoord_le_coordNorm _).trans hz₁)
  have hz₂x := abs_le.mp ((abs_xCoord_le_coordNorm _).trans hz₂)
  have hz₂y := abs_le.mp ((abs_yCoord_le_coordNorm _).trans hz₂)
  have hyx := abs_le.mp ((abs_xCoord_le_coordNorm _).trans hy)
  have hyy := abs_le.mp ((abs_yCoord_le_coordNorm _).trans hy)
  simp only [xCoord_sub, xCoord_add, xCoord_mkPoint2,
    yCoord_sub, yCoord_add, yCoord_mkPoint2] at hz₀x hz₀y hz₁x hz₁y hz₂x hz₂y hyx hyy
  let vx₀ := xCoord z₀ - xCoord z₂
  let vy₀ := yCoord z₀ - yCoord z₂
  let vx₁ := xCoord z₁ - xCoord z₂
  let vy₁ := yCoord z₁ - yCoord z₂
  let wx := xCoord y - xCoord z₂
  let wy := yCoord y - yCoord z₂
  have hvx₀_lo : (99 / 50 : ℝ) * ρ ≤ vx₀ := by dsimp [vx₀]; linarith
  have hvx₀_hi : vx₀ ≤ (101 / 50 : ℝ) * ρ := by dsimp [vx₀]; linarith
  have hvy₀_lo : (49 / 50 : ℝ) * ρ ≤ vy₀ := by dsimp [vy₀]; linarith
  have hvy₀_hi : vy₀ ≤ (51 / 50 : ℝ) * ρ := by dsimp [vy₀]; linarith
  have hvx₁_lo : -(1 / 50 : ℝ) * ρ ≤ vx₁ := by dsimp [vx₁]; linarith
  have hvx₁_hi : vx₁ ≤ (1 / 50 : ℝ) * ρ := by dsimp [vx₁]; linarith
  have hvy₁_lo : (99 / 50 : ℝ) * ρ ≤ vy₁ := by dsimp [vy₁]; linarith
  have hvy₁_hi : vy₁ ≤ (101 / 50 : ℝ) * ρ := by dsimp [vy₁]; linarith
  have hwx_lo : (49 / 50 : ℝ) * ρ ≤ wx := by dsimp [wx]; linarith
  have hwx_hi : wx ≤ (51 / 50 : ℝ) * ρ := by dsimp [wx]; linarith
  have hwy_lo : (49 / 50 : ℝ) * ρ ≤ wy := by dsimp [wy]; linarith
  have hwy_hi : wy ≤ (51 / 50 : ℝ) * ρ := by dsimp [wy]; linarith
  clear hz₀ hz₁ hz₂ hy hz₀x hz₀y hz₁x hz₁y hz₂x hz₂y hyx hyy hδ
  let D := vx₀ * vy₁ - vy₀ * vx₁
  let N₀ := wx * vy₁ - wy * vx₁
  let N₁ := vx₀ * wy - vy₀ * wx
  let N₂ := D - N₀ - N₁
  have hρ2 : 0 < ρ ^ 2 := sq_pos_of_pos hρ
  have hD_lo : (39 / 10 : ℝ) * ρ ^ 2 ≤ D := by dsimp [D]; nlinarith
  have hD_pos : 0 < D := by linarith
  have hN₀_pos : 0 < N₀ := by dsimp [N₀]; nlinarith
  have hN₀_hi : N₀ ≤ (21 / 10 : ℝ) * ρ ^ 2 := by dsimp [N₀]; nlinarith
  have hN₁_pos : 0 < N₁ := by dsimp [N₁]; nlinarith
  have hN₁_hi : N₁ ≤ (12 / 10 : ℝ) * ρ ^ 2 := by dsimp [N₁]; nlinarith
  have hN₂_pos : 0 < N₂ := by dsimp [N₂]; linarith
  let w : Fin 3 → ℝ := ![N₀ / D, N₁ / D, N₂ / D]
  let pts : Fin 3 → Point2 := ![z₀, z₁, z₂]
  have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := by
    intro i _; fin_cases i <;> exact div_nonneg (by linarith) hD_pos.le
  have hw1 : ∑ i : Fin 3, w i = 1 := by
    rw [Fin.sum_univ_three]
    simp only [w, N₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hD_pos.ne']; ring
  have hptsU : ∀ i ∈ (Finset.univ : Finset (Fin 3)), pts i ∈ U := by
    intro i _; fin_cases i <;> assumption
  have hmem : (∑ i : Fin 3, w i • pts i) ∈ U := hU.sum_mem hw0 hw1 hptsU
  suffices hsum_eq : ∑ i : Fin 3, w i • pts i = y from hsum_eq ▸ hmem
  rw [Fin.sum_univ_three]; apply ext_xCoord_yCoord
  · simp only [w, pts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      xCoord_add, xCoord_smul]
    field_simp [hD_pos.ne']; dsimp only [D, N₀, N₁, N₂, vx₀, vy₀, vx₁, vy₁, wx, wy]; ring
  · simp only [w, pts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      yCoord_add, yCoord_smul]
    field_simp [hD_pos.ne']; dsimp only [D, N₀, N₁, N₂, vx₀, vy₀, vx₁, vy₁, wx, wy]; ring

private lemma exists_simplex_in_convexHull_of_mem_interior {S : Finset Point2} {p : Point2}
    (hp : p ∈ interior (convexHull ℝ (S : Set Point2))) :
    ∃ ρ : ℝ, 0 < ρ ∧ p + mkPoint2 ρ 0 ∈ convexHull ℝ (S : Set Point2) ∧
      p + mkPoint2 (-ρ) ρ ∈ convexHull ℝ (S : Set Point2) ∧
      p + mkPoint2 (-ρ) (-ρ) ∈ convexHull ℝ (S : Set Point2) := by
  let g : ℝ × ℝ → Point2 := fun xy ↦ p + xy.1 • mkPoint2 1 0 + xy.2 • mkPoint2 0 1
  have hg_eq : ∀ a b : ℝ, g (a, b) = p + mkPoint2 a b := fun a b ↦ by
    apply ext_xCoord_yCoord <;> simp [g]
  have hg_cont : Continuous g :=
    (continuous_const.add (continuous_fst.smul continuous_const)).add
      (continuous_snd.smul continuous_const)
  have hU_open : IsOpen (g ⁻¹' interior (convexHull ℝ (S : Set Point2))) :=
    isOpen_interior.preimage hg_cont
  have h0_mem : (0, 0) ∈ g ⁻¹' interior (convexHull ℝ (S : Set Point2)) := by
    change g (0, 0) ∈ interior (convexHull ℝ (S : Set Point2)); simpa [hg_eq] using hp
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hU_open (0, 0) h0_mem
  have hball_of_abs : ∀ a b : ℝ, |a| < ε → |b| < ε → (a, b) ∈ Metric.ball (0, 0) ε := by
    intro a b ha hb
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
    exact max_lt ha hb
  have hhalf_abs : |ε / 2| < ε := by rw [abs_of_pos (half_pos hε_pos)]; linarith
  have hneg_abs : |-(ε / 2)| < ε := by rw [abs_neg]; exact hhalf_abs
  have hzero_abs : |(0 : ℝ)| < ε := by simpa using hε_pos
  refine ⟨ε / 2, half_pos hε_pos, ?_, ?_, ?_⟩
  · exact interior_subset (hg_eq _ _ ▸ hball (hball_of_abs _ _ hhalf_abs hzero_abs))
  · exact interior_subset (hg_eq _ _ ▸ hball (hball_of_abs _ _ hneg_abs hhalf_abs))
  · exact interior_subset (hg_eq _ _ ▸ hball (hball_of_abs _ _ hneg_abs hneg_abs))

private lemma coordNorm_sum_smul_le {ι : Type*} (S : Finset ι) (w : ι → ℝ) (v : ι → Point2)
    {δ : ℝ} (hw0 : ∀ i ∈ S, 0 ≤ w i) (hv : ∀ i ∈ S, coordNorm (v i) ≤ δ) :
    coordNorm (∑ i ∈ S, w i • v i) ≤ (∑ i ∈ S, w i) * δ := by
  classical
  induction S using Finset.induction with
  | empty => simp [coordNorm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_mul]
    have ha_nn : 0 ≤ w a := hw0 a (Finset.mem_insert_self a s)
    have h1 : coordNorm (w a • v a) ≤ w a * δ := by
      rw [coordNorm_smul, abs_of_nonneg ha_nn]
      exact mul_le_mul_of_nonneg_left (hv a (Finset.mem_insert_self a s)) ha_nn
    have h2 := ih (fun i hi ↦ hw0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hv i (Finset.mem_insert_of_mem hi))
    exact (coordNorm_add_le _ _).trans (add_le_add h1 h2)

private lemma exists_mem_convexHull_close_of_vertex_map {S Ŝ : Finset Point2}
    {f : Point2 → Point2} {δ : ℝ} (hf_mem : ∀ s ∈ S, f s ∈ Ŝ)
    (hf_dist : ∀ s ∈ S, coordNorm (f s - s) ≤ δ) {z : Point2}
    (hz : z ∈ convexHull ℝ (S : Set Point2)) :
    ∃ z' ∈ convexHull ℝ (Ŝ : Set Point2), coordNorm (z' - z) ≤ δ := by
  obtain ⟨w, hw0, hw1, hwsum⟩ := Finset.mem_convexHull'.mp hz
  refine ⟨∑ s ∈ S, w s • f s, ?_, ?_⟩
  · exact (convex_convexHull ℝ (Ŝ : Set Point2)).sum_mem hw0 hw1 fun s hs ↦
      subset_convexHull ℝ _ (Finset.mem_coe.mpr (hf_mem s hs))
  · have hdiff : (∑ s ∈ S, w s • f s) - z = ∑ s ∈ S, w s • (f s - s) := by
      rw [← hwsum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ (smul_sub (w s) (f s) s).symm
    rw [hdiff]; simpa [hw1] using coordNorm_sum_smul_le S w (fun s ↦ f s - s) hw0 hf_dist

/-! ### Non-secant direction, perturbation scale, and collinear-triplet blow-up -/

private noncomputable def secantSlope (pq : Point2 × Point2) : ℝ :=
  (yCoord pq.2 - yCoord pq.1) / (xCoord pq.2 - xCoord pq.1)

private noncomputable def tripletSlope (H : Finset Point2) : ℝ :=
  let slopes := H.offDiag.image secantSlope
  if h : slopes.Nonempty then slopes.max' h + 1 else 1

/-- Explicit direction vector $d = (1, \mu)$ associated to `H`, chosen so that no secant between
distinct points of `H` is parallel to `tripletDir H`. -/
noncomputable def tripletDir (H : Finset (EuclideanSpace ℝ (Fin 2))) :
    EuclideanSpace ℝ (Fin 2) :=
  mkPoint2 1 (tripletSlope H)

@[simp]
theorem xCoord_tripletDir (H : Finset (EuclideanSpace ℝ (Fin 2))) :
    xCoord (tripletDir H) = 1 := by
  rfl

/-- `tripletDir H` is nonzero for every finite planar point set `H`. -/
theorem tripletDir_ne_zero (H : Finset (EuclideanSpace ℝ (Fin 2))) :
    tripletDir H ≠ 0 := by
  intro h
  have hx : xCoord (tripletDir H) = xCoord 0 := congrArg xCoord h
  simp at hx

private lemma one_le_coordNorm_tripletDir (H : Finset (EuclideanSpace ℝ (Fin 2))) :
    1 ≤ coordNorm (tripletDir H) := by
  simpa using abs_xCoord_le_coordNorm (tripletDir H)

/-- For any two distinct points `p₁, p₂ ∈ H` and any scalar `c : ℝ`, the secant vector `p₂ - p₁`
is not equal to `c • tripletDir H`. -/
theorem sub_ne_smul_tripletDir {H : Finset (EuclideanSpace ℝ (Fin 2))}
    {p₁ p₂ : EuclideanSpace ℝ (Fin 2)} (hp₁ : p₁ ∈ H) (hp₂ : p₂ ∈ H) (hne : p₁ ≠ p₂)
    (c : ℝ) : p₂ - p₁ ≠ c • tripletDir H := by
  intro heq
  have hx : xCoord p₂ - xCoord p₁ = c := by simpa [tripletDir] using congrArg xCoord heq
  have hc_ne : c ≠ 0 := by
    rintro rfl; simp only [zero_smul] at heq; exact hne (sub_eq_zero.mp heq).symm
  have hy : yCoord p₂ - yCoord p₁ = c * tripletSlope H := by
    simpa [tripletDir] using congrArg yCoord heq
  have hslope_eq : secantSlope (p₁, p₂) = tripletSlope H := by
    unfold secantSlope; rw [hy, hx]; exact mul_div_cancel_left₀ (tripletSlope H) hc_ne
  have hmem : secantSlope (p₁, p₂) ∈ H.offDiag.image secantSlope :=
    Finset.mem_image_of_mem _ (Finset.mem_offDiag.mpr ⟨hp₁, hp₂, hne⟩)
  unfold tripletSlope at hslope_eq; dsimp only at hslope_eq
  split_ifs at hslope_eq with hnonempty
  · linarith [Finset.le_max' _ _ hmem]
  · exact hnonempty ⟨_, hmem⟩

private noncomputable def maxCoordSpan (H : Finset Point2) : ℝ :=
  let spans := (H ×ˢ H).image (fun pq ↦ coordNorm (pq.2 - pq.1))
  if h : spans.Nonempty then spans.max' h + 1 else 1

private lemma one_le_maxCoordSpan (H : Finset Point2) : 1 ≤ maxCoordSpan H := by
  unfold maxCoordSpan; dsimp only; split_ifs with h
  · rcases Finset.mem_image.mp (Finset.max'_mem _ h) with ⟨pq, _, heq⟩
    linarith [coordNorm_nonneg (pq.2 - pq.1)]
  · exact le_refl 1

private lemma coordNorm_sub_le_maxCoordSpan {H : Finset Point2} {p q : Point2}
    (hp : p ∈ H) (hq : q ∈ H) : coordNorm (q - p) ≤ maxCoordSpan H := by
  have hmem : coordNorm (q - p) ∈ (H ×ˢ H).image (fun pq ↦ coordNorm (pq.2 - pq.1)) :=
    Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩
  unfold maxCoordSpan; dsimp only; split_ifs with h
  · linarith [Finset.le_max' _ _ hmem]
  · exact False.elim (h ⟨_, hmem⟩)

private noncomputable def minArea (H : Finset Point2) : ℝ :=
  let noncol :=
    (@Finset.filter _ (fun t : Point2 × (Point2 × Point2) ↦
      cross2 (t.2.1 - t.1) (t.2.2 - t.1) ≠ 0) (Classical.decPred _) (H ×ˢ (H ×ˢ H))).image
      (fun t ↦ |cross2 (t.2.1 - t.1) (t.2.2 - t.1)|)
  if h : noncol.Nonempty then noncol.min' h else 1

private lemma minArea_pos (H : Finset Point2) : 0 < minArea H := by
  unfold minArea; dsimp only; split_ifs with h
  · rcases Finset.mem_image.mp (Finset.min'_mem _ h) with ⟨t, ht, heq⟩
    rw [← heq]; exact abs_pos.mpr (((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp ht).2)
  · norm_num

private lemma minArea_le_abs_cross2_of_not_collinear {H : Finset Point2} {p₁ p₂ p₃ : Point2}
    (hp₁ : p₁ ∈ H) (hp₂ : p₂ ∈ H) (hp₃ : p₃ ∈ H)
    (hnc : ¬ Collinear ℝ ({p₁, p₂, p₃} : Set Point2)) :
    minArea H ≤ |cross2 (p₂ - p₁) (p₃ - p₁)| := by
  have hcr_ne : cross2 (p₂ - p₁) (p₃ - p₁) ≠ 0 :=
    fun h0 ↦ hnc (collinear_of_cross2_sub_eq_zero h0)
  have hprod : (p₁, (p₂, p₃)) ∈ H ×ˢ (H ×ˢ H) :=
    Finset.mem_product.mpr ⟨hp₁, Finset.mem_product.mpr ⟨hp₂, hp₃⟩⟩
  have hfilt : (p₁, (p₂, p₃)) ∈ @Finset.filter _ (fun t : Point2 × (Point2 × Point2) ↦
      cross2 (t.2.1 - t.1) (t.2.2 - t.1) ≠ 0) (Classical.decPred _) (H ×ˢ (H ×ˢ H)) :=
    (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hprod, hcr_ne⟩
  have hmem := Finset.mem_image_of_mem
    (fun t : Point2 × (Point2 × Point2) ↦ |cross2 (t.2.1 - t.1) (t.2.2 - t.1)|) hfilt
  unfold minArea; dsimp only; split_ifs with h
  · exact Finset.min'_le _ _ hmem
  · exact False.elim (h ⟨_, hmem⟩)

private def HasSimplexInConvexHull (sp : Finset Point2 × Point2) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ sp.2 + mkPoint2 ρ 0 ∈ convexHull ℝ (sp.1 : Set Point2) ∧
    sp.2 + mkPoint2 (-ρ) ρ ∈ convexHull ℝ (sp.1 : Set Point2) ∧
    sp.2 + mkPoint2 (-ρ) (-ρ) ∈ convexHull ℝ (sp.1 : Set Point2)

private noncomputable def interiorSimplexRadius (sp : Finset Point2 × Point2) : ℝ :=
  @dite ℝ (HasSimplexInConvexHull sp) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ 1)

private lemma interiorSimplexRadius_pos (sp : Finset Point2 × Point2) :
    0 < interiorSimplexRadius sp := by
  unfold interiorSimplexRadius
  by_cases h : HasSimplexInConvexHull sp
  · rw [dite_eq_left h]; exact (Classical.choose_spec h).1
  · rw [dite_eq_right h]; norm_num

private lemma interiorSimplexRadius_spec {S : Finset Point2} {p : Point2}
    (hp : p ∈ interior (convexHull ℝ (S : Set Point2))) :
    let ρ := interiorSimplexRadius (S, p)
    0 < ρ ∧ p + mkPoint2 ρ 0 ∈ convexHull ℝ (S : Set Point2) ∧
      p + mkPoint2 (-ρ) ρ ∈ convexHull ℝ (S : Set Point2) ∧
      p + mkPoint2 (-ρ) (-ρ) ∈ convexHull ℝ (S : Set Point2) := by
  have hex : HasSimplexInConvexHull (S, p) := exists_simplex_in_convexHull_of_mem_interior hp
  dsimp only; unfold interiorSimplexRadius; rw [dite_eq_left hex]
  exact Classical.choose_spec hex

private noncomputable def minInteriorRadius (H : Finset Point2) : ℝ :=
  let radii := (H.powerset ×ˢ H).image interiorSimplexRadius
  if h : radii.Nonempty then radii.min' h else 1

private lemma minInteriorRadius_pos (H : Finset Point2) : 0 < minInteriorRadius H := by
  unfold minInteriorRadius; dsimp only; split_ifs with h
  · rcases Finset.mem_image.mp (Finset.min'_mem _ h) with ⟨sp, _, heq⟩
    rw [← heq]; exact interiorSimplexRadius_pos sp
  · norm_num

private lemma minInteriorRadius_le_of_subset {H S : Finset Point2} {p : Point2}
    (hSH : S ⊆ H) (hpH : p ∈ H) : minInteriorRadius H ≤ interiorSimplexRadius (S, p) := by
  have hprod : (S, p) ∈ H.powerset ×ˢ H :=
    Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hSH, hpH⟩
  have hmem := Finset.mem_image_of_mem interiorSimplexRadius hprod
  unfold minInteriorRadius; dsimp only; split_ifs with h
  · exact Finset.min'_le _ _ hmem
  · exact False.elim (h ⟨_, hmem⟩)

private noncomputable def tripletScale (H : Finset Point2) : ℝ :=
  min 1 (min (minArea H / (24 * maxCoordSpan H)) (minInteriorRadius H / 100))

private lemma tripletScale_pos (H : Finset Point2) : 0 < tripletScale H := by
  have harea : 0 < minArea H := minArea_pos H
  have hspan : 0 < maxCoordSpan H := lt_of_lt_of_le zero_lt_one (one_le_maxCoordSpan H)
  have hint : 0 < minInteriorRadius H := minInteriorRadius_pos H
  unfold tripletScale; positivity

private lemma tripletScale_le_one (H : Finset Point2) : tripletScale H ≤ 1 := min_le_left _ _

private lemma tripletScale_le_area_div (H : Finset Point2) :
    tripletScale H ≤ minArea H / (24 * maxCoordSpan H) :=
  (min_le_right _ _).trans (min_le_left _ _)

private lemma tripletScale_le_interior_div (H : Finset Point2) :
    tripletScale H ≤ minInteriorRadius H / 100 :=
  (min_le_right _ _).trans (min_le_right _ _)

/-- Positive perturbation step size $r > 0$ associated to `H` for constructing the collinear-triplet
blow-up $\{p - r d, p, p + r d\}$. -/
noncomputable def tripletRadius (H : Finset (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  tripletScale H / coordNorm (tripletDir H)

/-- `tripletRadius H` is strictly positive. -/
theorem tripletRadius_pos (H : Finset (EuclideanSpace ℝ (Fin 2))) :
    0 < tripletRadius H :=
  div_pos (tripletScale_pos H) (lt_of_lt_of_le zero_lt_one (one_le_coordNorm_tripletDir H))

private lemma tripletRadius_mul_coordNorm_tripletDir (H : Finset (EuclideanSpace ℝ (Fin 2))) :
    tripletRadius H * coordNorm (tripletDir H) = tripletScale H :=
  div_mul_cancel₀ (tripletScale H)
    (lt_of_lt_of_le zero_lt_one (one_le_coordNorm_tripletDir H)).ne'

/-- Left endpoint $q_p = p - r d$ of the collinear triplet replacing $p$ relative to `H`. -/
noncomputable def tripletLeft (H : Finset (EuclideanSpace ℝ (Fin 2)))
    (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  p - tripletRadius H • tripletDir H

theorem tripletLeft_def (H : Finset (EuclideanSpace ℝ (Fin 2)))
    (p : EuclideanSpace ℝ (Fin 2)) :
    tripletLeft H p = p - tripletRadius H • tripletDir H := by
  rfl

/-- Right endpoint $v_p = p + r d$ of the collinear triplet replacing $p$ relative to `H`. -/
noncomputable def tripletRight (H : Finset (EuclideanSpace ℝ (Fin 2)))
    (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  p + tripletRadius H • tripletDir H

theorem tripletRight_def (H : Finset (EuclideanSpace ℝ (Fin 2)))
    (p : EuclideanSpace ℝ (Fin 2)) :
    tripletRight H p = p + tripletRadius H • tripletDir H := by
  rfl

/-- Three-point collinear triplet $\{q_p, p, v_p\}$ with parent $p$ relative to `H`. -/
noncomputable def tripletOf (H : Finset (EuclideanSpace ℝ (Fin 2)))
    (p : EuclideanSpace ℝ (Fin 2)) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  {tripletLeft H p, p, tripletRight H p}

theorem tripletOf_def (H : Finset (EuclideanSpace ℝ (Fin 2)))
    (p : EuclideanSpace ℝ (Fin 2)) :
    tripletOf H p = {tripletLeft H p, p, tripletRight H p} := by
  rfl

/-- `tripletLeft H p` is distinct from `p`. -/
theorem tripletLeft_ne_self (H : Finset (EuclideanSpace ℝ (Fin 2)))
    (p : EuclideanSpace ℝ (Fin 2)) : tripletLeft H p ≠ p := by
  intro heq
  have hx := congrArg xCoord heq
  have hr : 0 < tripletRadius H := tripletRadius_pos H
  simp only [tripletLeft, xCoord_sub, xCoord_smul, xCoord_tripletDir, mul_one] at hx
  linarith

/-- `tripletLeft H p` is distinct from `tripletRight H p`. -/
theorem tripletLeft_ne_tripletRight (H : Finset (EuclideanSpace ℝ (Fin 2)))
    (p : EuclideanSpace ℝ (Fin 2)) : tripletLeft H p ≠ tripletRight H p := by
  intro heq
  have hx := congrArg xCoord heq
  have hr : 0 < tripletRadius H := tripletRadius_pos H
  simp only [tripletLeft, tripletRight, xCoord_sub, xCoord_add, xCoord_smul, xCoord_tripletDir,
    mul_one] at hx
  linarith

/-- `p` is distinct from `tripletRight H p`. -/
theorem self_ne_tripletRight (H : Finset (EuclideanSpace ℝ (Fin 2)))
    (p : EuclideanSpace ℝ (Fin 2)) : p ≠ tripletRight H p := by
  intro heq
  have hx := congrArg xCoord heq
  have hr : 0 < tripletRadius H := tripletRadius_pos H
  simp only [tripletRight, xCoord_add, xCoord_smul, xCoord_tripletDir, mul_one] at hx
  linarith

@[simp]
theorem card_tripletOf (H : Finset (EuclideanSpace ℝ (Fin 2)))
    (p : EuclideanSpace ℝ (Fin 2)) : (tripletOf H p).card = 3 := by
  simp [tripletOf, tripletLeft_ne_self, tripletLeft_ne_tripletRight, self_ne_tripletRight]

/-- The parent `p` lies strictly in the open segment joining `tripletLeft H p` and
`tripletRight H p`. -/
theorem mem_openSegment_tripletLeft_tripletRight (H : Finset (EuclideanSpace ℝ (Fin 2)))
    (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ openSegment ℝ (tripletLeft H p) (tripletRight H p) := by
  refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
  simp only [tripletLeft, tripletRight]; module

private lemma mem_tripletOf_exists_smul {H : Finset (EuclideanSpace ℝ (Fin 2))}
    {p x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ tripletOf H p) :
    ∃ c : ℝ, x = p + c • tripletDir H := by
  simp only [tripletOf, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨-tripletRadius H, by simp [tripletLeft, sub_eq_add_neg]⟩
  · exact ⟨0, by simp⟩
  · exact ⟨tripletRadius H, rfl⟩

private lemma coordNorm_sub_le_tripletScale_of_mem_tripletOf
    {H : Finset (EuclideanSpace ℝ (Fin 2))} {p x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ tripletOf H p) : coordNorm (x - p) ≤ tripletScale H := by
  have hpos : 0 ≤ tripletScale H := (tripletScale_pos H).le
  have hprod := tripletRadius_mul_coordNorm_tripletDir H
  simp only [tripletOf, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · rw [show tripletLeft H p - p = (-tripletRadius H) • tripletDir H by simp [tripletLeft],
      coordNorm_smul, abs_neg, abs_of_pos (tripletRadius_pos H), hprod]
  · simpa [coordNorm_zero] using hpos
  · rw [show tripletRight H p - p = tripletRadius H • tripletDir H by simp [tripletRight],
      coordNorm_smul, abs_of_pos (tripletRadius_pos H), hprod]

/-- Every triplet `tripletOf H p` is collinear over `ℝ`. -/
theorem collinear_tripletOf (H : Finset (EuclideanSpace ℝ (Fin 2)))
    (p : EuclideanSpace ℝ (Fin 2)) :
    Collinear ℝ (tripletOf H p : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hp_mem : p ∈ (tripletOf H p : Set (EuclideanSpace ℝ (Fin 2))) := by simp [tripletOf]
  rw [collinear_iff_of_mem hp_mem]
  refine ⟨tripletDir H, fun x hx ↦ ?_⟩
  obtain ⟨c, rfl⟩ := mem_tripletOf_exists_smul (Finset.mem_coe.mp hx)
  exact ⟨c, add_comm p (c • tripletDir H)⟩

/-- Triplets of distinct parents in `H` are disjoint. -/
theorem disjoint_tripletOf {H : Finset (EuclideanSpace ℝ (Fin 2))}
    {p₁ p₂ : EuclideanSpace ℝ (Fin 2)} (hp₁ : p₁ ∈ H) (hp₂ : p₂ ∈ H) (hne : p₁ ≠ p₂) :
    Disjoint (tripletOf H p₁) (tripletOf H p₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨c₁, heq₁⟩ := mem_tripletOf_exists_smul hx₁
  obtain ⟨c₂, heq₂⟩ := mem_tripletOf_exists_smul hx₂
  have heq₁₂ : p₂ + c₂ • tripletDir H = p₁ + c₁ • tripletDir H := heq₂.symm.trans heq₁
  have hsub : p₂ - p₁ = (c₁ - c₂) • tripletDir H := by
    calc
      p₂ - p₁ = (p₂ + c₂ • tripletDir H - c₂ • tripletDir H) - p₁ := by abel
      _ = (p₁ + c₁ • tripletDir H - c₂ • tripletDir H) - p₁ := by rw [heq₁₂]
      _ = (c₁ - c₂) • tripletDir H := by module
  exact sub_ne_smul_tripletDir hp₁ hp₂ hne (c₁ - c₂) hsub

/-- Collinear-triplet blow-up $\hat{H} = \bigcup_{p \in H} \mathrm{tripletOf}(H, p)$ obtained by
replacing every point of `H` with its collinear triplet. -/
noncomputable def tripletBlowup (H : Finset (EuclideanSpace ℝ (Fin 2))) :
    Finset (EuclideanSpace ℝ (Fin 2)) :=
  H.biUnion (tripletOf H)

theorem tripletBlowup_def (H : Finset (EuclideanSpace ℝ (Fin 2))) :
    tripletBlowup H = H.biUnion (tripletOf H) := by
  rfl

/-- Every member of `tripletOf H p` for `p ∈ H` belongs to `tripletBlowup H`. -/
theorem subset_tripletBlowup_of_mem {H : Finset (EuclideanSpace ℝ (Fin 2))}
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ H) :
    tripletOf H p ⊆ tripletBlowup H :=
  Finset.subset_biUnion_of_mem (tripletOf H) hp

@[simp]
theorem tripletBlowup_card (H : Finset (EuclideanSpace ℝ (Fin 2))) :
    (tripletBlowup H).card = 3 * H.card := by
  rw [tripletBlowup, Finset.card_biUnion]
  · simp [mul_comm]
  · exact fun _ hp₁ _ hp₂ hne ↦
      disjoint_tripletOf (Finset.mem_coe.mp hp₁) (Finset.mem_coe.mp hp₂) hne

/-! ### General-position preservation and convex-hull stability for `tripletBlowup` -/

private lemma not_collinear_of_two_in_triplet_one_in_other
    {H : Finset Point2} {p₁ p₂ a b z : Point2}
    (hp₁ : p₁ ∈ H) (hp₂ : p₂ ∈ H) (hp₁₂ : p₁ ≠ p₂)
    (ha : a ∈ tripletOf H p₁) (hb : b ∈ tripletOf H p₁) (hab : a ≠ b) (hz : z ∈ tripletOf H p₂) :
    ¬ Collinear ℝ ({a, b, z} : Set Point2) := by
  intro hcol
  have hz_line : z ∈ line[ℝ, a, b] :=
    hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hab
  obtain ⟨t, hzt⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz_line
  rw [AffineMap.lineMap_apply_module'] at hzt
  obtain ⟨ca, rfl⟩ := mem_tripletOf_exists_smul ha
  obtain ⟨cb, rfl⟩ := mem_tripletOf_exists_smul hb
  obtain ⟨cz, rfl⟩ := mem_tripletOf_exists_smul hz
  have hsub : p₂ - p₁ = (ca + t * (cb - ca) - cz) • tripletDir H := by
    have hzt' : t • (p₁ + cb • tripletDir H - (p₁ + ca • tripletDir H)) +
        (p₁ + ca • tripletDir H) = p₂ + cz • tripletDir H := hzt
    calc
      p₂ - p₁ = (t • (p₁ + cb • tripletDir H - (p₁ + ca • tripletDir H)) +
          (p₁ + ca • tripletDir H) - cz • tripletDir H) - p₁ := by rw [hzt']; abel
      _ = (ca + t * (cb - ca) - cz) • tripletDir H := by module
  exact sub_ne_smul_tripletDir hp₁ hp₂ hp₁₂ _ hsub

private lemma not_collinear_of_three_distinct_parents
    {H : Finset Point2} (hH : ¬ HasCollinearSubset 3 H)
    {p₁ p₂ p₃ x₁ x₂ x₃ : Point2} (hp₁ : p₁ ∈ H) (hp₂ : p₂ ∈ H) (hp₃ : p₃ ∈ H)
    (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃) (h₂₃ : p₂ ≠ p₃)
    (hx₁ : x₁ ∈ tripletOf H p₁) (hx₂ : x₂ ∈ tripletOf H p₂) (hx₃ : x₃ ∈ tripletOf H p₃) :
    ¬ Collinear ℝ ({x₁, x₂, x₃} : Set Point2) := by
  have hnc_parents : ¬ Collinear ℝ ({p₁, p₂, p₃} : Set Point2) := fun hcol_p ↦
    hH (hasCollinearSubset_iff.mpr
      ⟨{p₁, p₂, p₃}, by simp [Finset.insert_subset_iff, hp₁, hp₂, hp₃],
       by simp [h₁₂, h₁₃, h₂₃], by simpa using hcol_p⟩)
  set δ := tripletScale H
  set M := maxCoordSpan H
  have hM_ge_one : 1 ≤ M := one_le_maxCoordSpan H
  have hδ_area : δ ≤ minArea H / (24 * M) := tripletScale_le_area_div H
  have harea_le : minArea H ≤ |cross2 (p₂ - p₁) (p₃ - p₁)| :=
    minArea_le_abs_cross2_of_not_collinear hp₁ hp₂ hp₃ hnc_parents
  set u := p₂ - p₁
  set v := p₃ - p₁
  set e₂ := (x₂ - p₂) - (x₁ - p₁)
  set e₃ := (x₃ - p₃) - (x₁ - p₁)
  have hu_le : coordNorm u ≤ M := coordNorm_sub_le_maxCoordSpan hp₁ hp₂
  have hv_le : coordNorm v ≤ M := coordNorm_sub_le_maxCoordSpan hp₁ hp₃
  have he₂_le : coordNorm e₂ ≤ 2 * δ := by
    linarith [coordNorm_sub_le (x₂ - p₂) (x₁ - p₁),
      coordNorm_sub_le_tripletScale_of_mem_tripletOf hx₂,
      coordNorm_sub_le_tripletScale_of_mem_tripletOf hx₁]
  have he₃_le : coordNorm e₃ ≤ 2 * δ := by
    linarith [coordNorm_sub_le (x₃ - p₃) (x₁ - p₁),
      coordNorm_sub_le_tripletScale_of_mem_tripletOf hx₃,
      coordNorm_sub_le_tripletScale_of_mem_tripletOf hx₁]
  have hb1 : |cross2 u e₃| ≤ 4 * M * δ := by
    nlinarith [abs_cross2_le u e₃, coordNorm_nonneg u, coordNorm_nonneg e₃]
  have hb2 : |cross2 e₂ v| ≤ 4 * M * δ := by
    nlinarith [abs_cross2_le e₂ v, coordNorm_nonneg v, coordNorm_nonneg e₂]
  have hδ_le_one : δ ≤ 1 := tripletScale_le_one H
  have hb3 : |cross2 e₂ e₃| ≤ 8 * M * δ := by
    have h := abs_cross2_le e₂ e₃
    have h0e3 := coordNorm_nonneg e₃
    have he₂_2 : coordNorm e₂ ≤ 2 := by linarith
    have he₂e₃ : coordNorm e₂ * coordNorm e₃ ≤ 4 * δ := by
      have := mul_le_mul he₂_2 he₃_le h0e3 (by norm_num); linarith
    have h1 : 2 * coordNorm e₂ * coordNorm e₃ ≤ 8 * δ := by rw [mul_assoc]; linarith
    have hMδ : δ ≤ M * δ := by
      simpa using mul_le_mul_of_nonneg_right hM_ge_one (tripletScale_pos H).le
    linarith
  have hpert_eq : x₂ - x₁ = u + e₂ := by simp [u, e₂]; abel
  have hpert_eq' : x₃ - x₁ = v + e₃ := by simp [v, e₃]; abel
  have hdiff_le : |cross2 (x₂ - x₁) (x₃ - x₁) - cross2 u v| ≤ 16 * M * δ := by
    rw [hpert_eq, hpert_eq', cross2_add_sub]
    linarith [abs_add_le (cross2 u e₃ + cross2 e₂ v) (cross2 e₂ e₃),
      abs_add_le (cross2 u e₃) (cross2 e₂ v)]
  have h24 : δ * (24 * M) ≤ minArea H := (le_div_iff₀ (by linarith)).mp hδ_area
  have hMδ_pos : 0 < M * δ := mul_pos (by linarith) (tripletScale_pos H)
  have hstrict : |cross2 (x₂ - x₁) (x₃ - x₁) - cross2 u v| < |cross2 u v| := by linarith
  intro hcol_x
  rw [cross2_sub_eq_zero_of_collinear hcol_x, zero_sub, abs_neg] at hstrict
  exact lt_irrefl _ hstrict

/-- Decomposition of the cardinality of any subset `L ⊆ tripletBlowup H` across its active parents
in `H`. -/
theorem card_eq_sum_active_parents {H L : Finset (EuclideanSpace ℝ (Fin 2))}
    (hL : L ⊆ tripletBlowup H) :
    let P_L := @Finset.filter _ (fun p ↦ (L ∩ tripletOf H p).Nonempty) (Classical.decPred _) H
    L.card = ∑ p ∈ P_L, (L ∩ tripletOf H p).card := by
  intro P_L
  have heq : L = P_L.biUnion (fun p ↦ L ∩ tripletOf H p) := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_inter]
    constructor
    · intro hxL
      obtain ⟨p, hpH, hxp⟩ := Finset.mem_biUnion.mp (hL hxL)
      exact ⟨p, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
        ⟨hpH, ⟨x, Finset.mem_inter.mpr ⟨hxL, hxp⟩⟩⟩, hxL, hxp⟩
    · rintro ⟨_, _, hxL, _⟩; exact hxL
  conv_lhs => rw [heq]
  apply Finset.card_biUnion
  intro p₁ hp₁ p₂ hp₂ hne
  have hp₁H : p₁ ∈ H :=
    ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp (Finset.mem_coe.mp hp₁)).1
  have hp₂H : p₂ ∈ H :=
    ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp (Finset.mem_coe.mp hp₂)).1
  exact (disjoint_tripletOf hp₁H hp₂H hne).mono Finset.inter_subset_right Finset.inter_subset_right

/-- If `H` contains no `3` collinear points, then `tripletBlowup H` contains no `4` collinear
points. -/
theorem tripletBlowup_not_hasCollinearSubset_four {H : Finset (EuclideanSpace ℝ (Fin 2))}
    (hH : ¬ HasCollinearSubset 3 H) :
    ¬ HasCollinearSubset 4 (tripletBlowup H) := by
  rw [hasCollinearSubset_iff]
  rintro ⟨L, hL, hLcard, hcol⟩
  let P_L := @Finset.filter _ (fun p ↦ (L ∩ tripletOf H p).Nonempty) (Classical.decPred _) H
  have hsum : L.card = ∑ p ∈ P_L, (L ∩ tripletOf H p).card := card_eq_sum_active_parents hL
  have hP_sub : P_L ⊆ H := fun p hp ↦
    ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hp).1
  have hP_nonempty : ∀ p ∈ P_L, (L ∩ tripletOf H p).Nonempty := fun p hp ↦
    ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hp).2
  have hcases : P_L.card = 0 ∨ P_L.card = 1 ∨ P_L.card = 2 ∨ 3 ≤ P_L.card := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty] at hsum; omega
  · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp h1
    rw [hp_eq, Finset.sum_singleton] at hsum
    have hle : (L ∩ tripletOf H p).card ≤ (tripletOf H p).card :=
      Finset.card_le_card Finset.inter_subset_right
    rw [card_tripletOf] at hle; omega
  · obtain ⟨p₁, p₂, hp₁₂, hp_eq⟩ := Finset.card_eq_two.mp h2
    have hp₁P : p₁ ∈ P_L := hp_eq ▸ Finset.mem_insert_self p₁ {p₂}
    have hp₂P : p₂ ∈ P_L := hp_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p₂)
    rw [hp_eq, Finset.sum_pair hp₁₂] at hsum
    have hpair_absurd : ∀ q₁ ∈ P_L, ∀ q₂ ∈ P_L, q₁ ≠ q₂ →
        2 ≤ (L ∩ tripletOf H q₁).card → False := fun q₁ hq₁ q₂ hq₂ hq₁₂ hge ↦ by
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (L ∩ tripletOf H q₁).card)
      obtain ⟨z, hz⟩ := hP_nonempty q₂ hq₂
      rcases Finset.mem_inter.mp ha with ⟨haL, haT⟩
      rcases Finset.mem_inter.mp hb with ⟨hbL, hbT⟩
      rcases Finset.mem_inter.mp hz with ⟨hzL, hzT⟩
      refine not_collinear_of_two_in_triplet_one_in_other
        (hP_sub hq₁) (hP_sub hq₂) hq₁₂ haT hbT hab hzT (hcol.subset ?_)
      intro w hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl <;> simpa
    rcases (by omega : 2 ≤ (L ∩ tripletOf H p₁).card ∨ 2 ≤ (L ∩ tripletOf H p₂).card) with
      hge₁ | hge₂
    · exact hpair_absurd p₁ hp₁P p₂ hp₂P hp₁₂ hge₁
    · exact hpair_absurd p₂ hp₂P p₁ hp₁P hp₁₂.symm hge₂
  · obtain ⟨T, hTP, hTcard⟩ := Finset.exists_subset_card_eq h3
    obtain ⟨p₁, p₂, p₃, h₁₂, h₁₃, h₂₃, rfl⟩ := Finset.card_eq_three.mp hTcard
    have hp₁P : p₁ ∈ P_L := hTP (by simp)
    have hp₂P : p₂ ∈ P_L := hTP (by simp)
    have hp₃P : p₃ ∈ P_L := hTP (by simp)
    obtain ⟨x₁, hx₁⟩ := hP_nonempty p₁ hp₁P
    obtain ⟨x₂, hx₂⟩ := hP_nonempty p₂ hp₂P
    obtain ⟨x₃, hx₃⟩ := hP_nonempty p₃ hp₃P
    rcases Finset.mem_inter.mp hx₁ with ⟨hx₁L, hx₁T⟩
    rcases Finset.mem_inter.mp hx₂ with ⟨hx₂L, hx₂T⟩
    rcases Finset.mem_inter.mp hx₃ with ⟨hx₃L, hx₃T⟩
    refine not_collinear_of_three_distinct_parents hH
      (hP_sub hp₁P) (hP_sub hp₂P) (hP_sub hp₃P) h₁₂ h₁₃ h₂₃ hx₁T hx₂T hx₃T (hcol.subset ?_)
    intro w hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl <;> simpa

/-- Convex-hull stability for triplets of interior points: if `S ⊆ H`, `p ∈ H` lies in
`interior (convexHull ℝ ↑S)`, and `Ŝ` meets `tripletOf H s` for every `s ∈ S`, then
`tripletOf H p ⊆ convexHull ℝ ↑Ŝ`. -/
theorem tripletBlowup_subset_convexHull_of_mem_interior
    {H S Ŝ : Finset (EuclideanSpace ℝ (Fin 2))} {p : EuclideanSpace ℝ (Fin 2)}
    (hSH : S ⊆ H) (hpH : p ∈ H)
    (hp_int : p ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))))
    (hŜ : ∀ s ∈ S, (Ŝ ∩ tripletOf H s).Nonempty) :
    (tripletOf H p : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      convexHull ℝ (Ŝ : Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  set δ := tripletScale H
  set ρ := interiorSimplexRadius (S, p)
  obtain ⟨hρ_pos, hz₀_in, hz₁_in, hz₂_in⟩ := interiorSimplexRadius_spec hp_int
  have hδ_le_ρ : δ ≤ ρ / 100 := by
    linarith [tripletScale_le_interior_div H, minInteriorRadius_le_of_subset hSH hpH]
  let f : Point2 → Point2 := fun s ↦ if h : (Ŝ ∩ tripletOf H s).Nonempty then h.choose else s
  have hf_mem : ∀ s ∈ S, f s ∈ Ŝ := fun s hs ↦ by
    have hne := hŜ s hs
    simpa [f, dite_eq_left hne] using (Finset.mem_inter.mp hne.choose_spec).1
  have hf_dist : ∀ s ∈ S, coordNorm (f s - s) ≤ δ := fun s hs ↦ by
    have hne := hŜ s hs
    have hT : f s ∈ tripletOf H s := by
      simpa [f, dite_eq_left hne] using (Finset.mem_inter.mp hne.choose_spec).2
    exact coordNorm_sub_le_tripletScale_of_mem_tripletOf hT
  obtain ⟨z₀', hz₀'_mem, hz₀'_dist⟩ :=
    exists_mem_convexHull_close_of_vertex_map hf_mem hf_dist hz₀_in
  obtain ⟨z₁', hz₁'_mem, hz₁'_dist⟩ :=
    exists_mem_convexHull_close_of_vertex_map hf_mem hf_dist hz₁_in
  obtain ⟨z₂', hz₂'_mem, hz₂'_dist⟩ :=
    exists_mem_convexHull_close_of_vertex_map hf_mem hf_dist hz₂_in
  intro y hy
  exact mem_convex_of_close_to_simplex (convex_convexHull ℝ (Ŝ : Set Point2))
    hρ_pos hδ_le_ρ hz₀'_mem hz₁'_mem hz₂'_mem hz₀'_dist hz₁'_dist hz₂'_dist
    (coordNorm_sub_le_tripletScale_of_mem_tripletOf (Finset.mem_coe.mp hy))

end Papers.arxiv_2109_00022
