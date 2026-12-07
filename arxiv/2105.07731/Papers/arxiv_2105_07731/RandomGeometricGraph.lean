module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander P. Kartun-Giles, Kostas Koufos,
   Nicolas Privault, "Connectivity of 1d random geometric graphs", arXiv:2105.07731 (v2),
   https://arxiv.org/abs/2105.07731. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2105_07731.LatticePaths

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# One-Dimensional Random Geometric Graphs, Lenses, and Spatial-Permutation Laws

This module formalizes under standard Lean axioms the deterministic and probabilistic geometry of
one-dimensional hard random geometric graphs on $[0, 1]$ with boundary vertices at $0$ and $1$,
the non-overlapping lens intervals $L_1, \dots, L_{k-1}$ of common width $k r_0 - 1$ for
$1 / k < r_0 < 1 / (k - 1)$, the bijection between $k$-hop paths and increasing lens chains, the
right-to-left normalized lens coordinates, the spatial-permutation bijection onto lattice-path
hypervolumes on open simplex cells, and the exact distribution and probability generating function
of the $k$-hop path count under fixed per-lens sample counts (`arXiv:2105.07731v2`).

## Main declarations (`namespace Papers.arxiv_2105_07731`)
- `rggVertexSet`, `vZero`, `vOne`, `rgg1d`, `kHopPaths`, `kHopCount`,
  `kHopPaths_eq_empty_of_le`, `kHopCount_eq_zero_of_le`, `oneHopCount_eq`, `oneHopCount_at_one`.
- `lens`, `lens_width_pos`, `lens_eq_Ioo`, `lens_subset_Ioo_zero_one`, `volume_lens`,
  `volume_real_lens`, `lens_lt_of_lt`, `disjoint_lens_of_lt`, `disjoint_lens_of_ne`.
- `getVert_mem_inter_lens_of_length_eq`, `getVert_lt_of_lt_of_length_eq`, `isPath_of_length_eq`,
  `kHopPathsEquivLensChains`, `kHopCount_congr_lenses`, `twoHopPathsEquivLens`,
  `twoHopCount_eq_ncard_lens`, `finite_kHopPaths_of_finite_lenses`,
  `kHopCount_le_prod_ncard_lenses`.
- `normLensCoord`, `strictAnti_normLensCoord`, `mem_lens_iff_normLensCoord_mem_Ioo`,
  `abs_sub_lt_iff_normLensCoord_lt`, `LensIdx`, `lensSimplexCell`, `ofFn_fst_mem_boxLatticePaths`,
  `kHopCount_iUnion_range_eq_pathVolume`.
- `uniformLensMeasure`, `isProbabilityMeasure_uniformLensMeasure`, `smul_uniformLensMeasure`,
  `measurePreserving_normLensCoord`, `fixedLensSampleMeasure`,
  `isProbabilityMeasure_fixedLensSampleMeasure`, `measurableSet_lensSimplexCell`,
  `disjoint_lensSimplexCell`, `measure_iUnion_lensSimplexCell`, `measureReal_lensSimplexCell`,
  `card_filter_ofFn_eq_prod_factorial`, `ae_ncard_range_fixedLensSampleMeasure`,
  `prob_fixedLensSampleMeasure_kHopCount_eq`, `integral_fixedLensSampleMeasure_pow_kHopCount`.

## Source correspondence (`1d.tex`, `arXiv:2105.07731v2`)
- Section 3.1 (`1d.tex:224-239, 300-306, 527`): `rggVertexSet`, `vZero`, `vOne`, `rgg1d`,
  `kHopPaths`, `kHopCount`, `kHopPaths_eq_empty_of_le`, `kHopCount_eq_zero_of_le`,
  `oneHopCount_eq`, `oneHopCount_at_one`.
- Section 2.2, Eq. (2.5) (`1d.tex:226-228`) and Section 4.1.1, Eq. (4.2) (`1d.tex:527-546`):
  `lens`, `lens_eq_Ioo`, `lens_subset_Ioo_zero_one`, `volume_lens`, `volume_real_lens`,
  `lens_lt_of_lt`, `kHopPathsEquivLensChains`, `twoHopCount_eq_ncard_lens`.
- Section 4.1.3, Eq. (4.6) (`1d.tex:552-576`): `normLensCoord`, `lensSimplexCell`,
  `kHopCount_iUnion_range_eq_pathVolume`, `uniformLensMeasure`, `fixedLensSampleMeasure`,
  `prob_fixedLensSampleMeasure_kHopCount_eq`, `integral_fixedLensSampleMeasure_pow_kHopCount`.

## Formalization Notes
- In lines 231 and 553 of `1d.tex` (`arXiv:2105.07731v2`), the boundary one-hop count is written
  $\sigma_1 = \mathbf{1}_{\{r_0 \ge 1\}}$, whereas the graph edge set in lines 229 and 305 uses the
  strict inequality $|x - y| < r_0$. Under $|x - y| < r_0$, $|0 - 1| = 1 < r_0$ holds if and only
  if $1 < r_0$, giving $\sigma_1 = \mathbf{1}_{\{r_0 > 1\}}$ and $\sigma_1 = 0$ at $r_0 = 1$
  (`oneHopCount_eq`, `oneHopCount_at_one`).
-/

public section
namespace Papers.arxiv_2105_07731

open MeasureTheory Set Finset
open scoped ENNReal

/-! ### 1. One-Dimensional Hard Random Geometric Graph on `S ∪ {0, 1}` -/

/-- Vertex set $S \cup \{0, 1\} \subseteq \mathbb{R}$ adjoining boundary endpoints $0$ and $1$. -/
def rggVertexSet (S : Set ℝ) : Set ℝ := S ∪ {0, 1}
/-- Definitional unfolding of `rggVertexSet`. -/
theorem rggVertexSet_def (S : Set ℝ) : rggVertexSet S = S ∪ {0, 1} := by rfl
/-- Membership characterization for `rggVertexSet S`. -/
@[simp, grind =] theorem mem_rggVertexSet {S : Set ℝ} {x : ℝ} :
    x ∈ rggVertexSet S ↔ x ∈ S ∨ x = 0 ∨ x = 1 := by simp [rggVertexSet_def]; tauto

/-- Left boundary vertex $0 \in S \cup \{0, 1\}$. -/
def vZero (S : Set ℝ) : rggVertexSet S := ⟨0, mem_rggVertexSet.mpr (Or.inr (Or.inl rfl))⟩
/-- Definitional unfolding of `vZero`. -/
theorem vZero_def (S : Set ℝ) :
    vZero S = ⟨0, mem_rggVertexSet.mpr (Or.inr (Or.inl rfl))⟩ := by rfl
/-- Right boundary vertex $1 \in S \cup \{0, 1\}$. -/
def vOne (S : Set ℝ) : rggVertexSet S := ⟨1, mem_rggVertexSet.mpr (Or.inr (Or.inr rfl))⟩
/-- Definitional unfolding of `vOne`. -/
theorem vOne_def (S : Set ℝ) :
    vOne S = ⟨1, mem_rggVertexSet.mpr (Or.inr (Or.inr rfl))⟩ := by rfl
/-- Underlying real coordinate of `vZero S` is `0`. -/
@[simp, grind =] theorem coe_vZero (S : Set ℝ) : ((vZero S : rggVertexSet S) : ℝ) = 0 := by rfl
/-- Underlying real coordinate of `vOne S` is `1`. -/
@[simp, grind =] theorem coe_vOne (S : Set ℝ) : ((vOne S : rggVertexSet S) : ℝ) = 1 := by rfl
/-- Distinctness of the left and right boundary vertices `vZero S ≠ vOne S`. -/
@[simp] theorem vZero_ne_vOne (S : Set ℝ) : vZero S ≠ vOne S := fun h ↦
  zero_ne_one (congrArg Subtype.val h)
/-- Symmetry of `vZero_ne_vOne`. -/
theorem vOne_ne_vZero (S : Set ℝ) : vOne S ≠ vZero S := (vZero_ne_vOne S).symm

/-- The one-dimensional hard geometric graph on `rggVertexSet S` with strict connection threshold
`r₀`: distinct vertices `u, v` are adjacent iff `|(u : ℝ) - (v : ℝ)| < r₀`. -/
def rgg1d (S : Set ℝ) (r₀ : ℝ) : SimpleGraph (rggVertexSet S) where
  Adj u v := u ≠ v ∧ |(u : ℝ) - (v : ℝ)| < r₀
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [abs_sub_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
/-- Definitional unfolding of `rgg1d`. -/
theorem rgg1d_def (S : Set ℝ) (r₀ : ℝ) :
    rgg1d S r₀ =
      { Adj := fun u v ↦ u ≠ v ∧ |(u : ℝ) - (v : ℝ)| < r₀
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [abs_sub_comm]; exact h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl
/-- Adjacency characterization in `rgg1d S r₀`. -/
@[simp, grind =] theorem rgg1d_adj {S : Set ℝ} {r₀ : ℝ} {u v : rggVertexSet S} :
    (rgg1d S r₀).Adj u v ↔ u ≠ v ∧ |(u : ℝ) - (v : ℝ)| < r₀ := by rfl

/-- Set of simple $k$-hop paths between `vZero S` and `vOne S` in `rgg1d S r₀`. -/
def kHopPaths (S : Set ℝ) (r₀ : ℝ) (k : ℕ) :
    Set ((rgg1d S r₀).Walk (vZero S) (vOne S)) := {p | p.IsPath ∧ p.length = k}
/-- Definitional unfolding of `kHopPaths`. -/
theorem kHopPaths_def (S : Set ℝ) (r₀ : ℝ) (k : ℕ) :
    kHopPaths S r₀ k = {p | p.IsPath ∧ p.length = k} := by rfl
/-- Membership characterization for `kHopPaths S r₀ k`. -/
@[simp, grind =] theorem mem_kHopPaths {S : Set ℝ} {r₀ : ℝ} {k : ℕ}
    {p : (rgg1d S r₀).Walk (vZero S) (vOne S)} :
    p ∈ kHopPaths S r₀ k ↔ p.IsPath ∧ p.length = k := by rfl

/-- Number $\sigma_k$ of $k$-hop simple paths between `vZero S` and `vOne S` in `rgg1d S r₀`. -/
noncomputable def kHopCount (S : Set ℝ) (r₀ : ℝ) (k : ℕ) : ℕ := (kHopPaths S r₀ k).ncard
/-- Definitional unfolding of `kHopCount`. -/
theorem kHopCount_def (S : Set ℝ) (r₀ : ℝ) (k : ℕ) :
    kHopCount S r₀ k = (kHopPaths S r₀ k).ncard := by rfl

/-- Every walk of positive length in `rgg1d S r₀` has endpoint separation strictly less than
`p.length * r₀`. -/
theorem abs_sub_lt_length_mul_of_pos {S : Set ℝ} {r₀ : ℝ} {u v : rggVertexSet S}
    (p : (rgg1d S r₀).Walk u v) (hp : 1 ≤ p.length) :
    |(u : ℝ) - (v : ℝ)| < (p.length : ℝ) * r₀ := by
  induction p with
  | nil => simp at hp
  | @cons a b c hab q ih =>
    cases q with
    | nil => simpa using hab.2
    | cons hbc q' =>
      have hq : 1 ≤ (SimpleGraph.Walk.cons hbc q').length := by simp
      calc |(a : ℝ) - (c : ℝ)|
          ≤ |(a : ℝ) - (b : ℝ)| + |(b : ℝ) - (c : ℝ)| := abs_sub_le _ _ _
        _ < r₀ + ((SimpleGraph.Walk.cons hbc q').length : ℝ) * r₀ := add_lt_add hab.2 (ih hq)
        _ = (((SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbc q')).length : ℕ) : ℝ) * r₀ := by
            simp only [SimpleGraph.Walk.length_cons]; push_cast; ring

/-- When $1 \le k$ and $r_0 \le 1 / k$, no walk of length $k$ in `rgg1d S r₀` can join `vZero S`
to `vOne S`, so `kHopPaths S r₀ k = ∅`. -/
theorem kHopPaths_eq_empty_of_le (S : Set ℝ) {r₀ : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hr : r₀ ≤ 1 / (k : ℝ)) : kHopPaths S r₀ k = ∅ := by
  ext p; simp only [mem_kHopPaths, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ hlen
  have hlt := abs_sub_lt_length_mul_of_pos p (hlen ▸ hk)
  rw [coe_vZero, coe_vOne, hlen, show |(0 : ℝ) - 1| = 1 by norm_num] at hlt
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hle : (k : ℝ) * r₀ ≤ 1 :=
    (mul_le_mul_of_nonneg_left hr hk_pos.le).trans_eq (mul_one_div_cancel hk_pos.ne')
  linarith

/-- When $1 \le k$ and $r_0 \le 1 / k$, the $k$-hop path count `kHopCount S r₀ k` vanishes. -/
theorem kHopCount_eq_zero_of_le (S : Set ℝ) {r₀ : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hr : r₀ ≤ 1 / (k : ℝ)) : kHopCount S r₀ k = 0 := by
  rw [kHopCount_def, kHopPaths_eq_empty_of_le S hk hr, Set.ncard_empty]

private theorem walk_eq_cons_nil {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.length = 1) (hadj : G.Adj u v) :
    p = SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil := by
  cases p with
  | nil => simp at hp
  | cons _ q =>
    cases q with
    | nil => exact SimpleGraph.Walk.ext_support rfl
    | cons _ _ => simp at hp

/-- Exact one-hop path count formula: `kHopCount S r₀ 1 = if 1 < r₀ then 1 else 0`. -/
theorem oneHopCount_eq (S : Set ℝ) (r₀ : ℝ) :
    kHopCount S r₀ 1 = if 1 < r₀ then 1 else 0 := by
  by_cases hr : 1 < r₀
  · rw [ite_eq_left hr]
    have hadj : (rgg1d S r₀).Adj (vZero S) (vOne S) :=
      ⟨vZero_ne_vOne S, by rw [coe_vZero, coe_vOne]; norm_num; exact hr⟩
    let p₀ : (rgg1d S r₀).Walk (vZero S) (vOne S) :=
      SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil
    have hset : kHopPaths S r₀ 1 = {p₀} := by
      ext p; simp only [mem_kHopPaths, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, hlen⟩ ↦ walk_eq_cons_nil p hlen hadj,
        fun hp ↦ hp ▸ ⟨(SimpleGraph.Walk.isPath_def _).mpr (by simp [p₀, vZero_ne_vOne S]), rfl⟩⟩
    rw [kHopCount_def, hset, Set.ncard_singleton]
  · rw [ite_eq_right hr]; exact kHopCount_eq_zero_of_le S le_rfl (by simp; linarith)

/-- Boundary witness at $r_0 = 1$: under strict adjacency $|x - y| < r_0$, `kHopCount S 1 1 = 0`. -/
theorem oneHopCount_at_one (S : Set ℝ) : kHopCount S 1 1 = 0 := by simp [oneHopCount_eq]

/-! ### 2. Lenses $L_j$, Width $k r_0 - 1$, and the Non-Overlapping Regime -/

/-- The $j$-th lens $L_j := B(0, j r_0) \cap B(1, (k - j) r_0) \subseteq \mathbb{R}$. -/
def lens (k j : ℕ) (r₀ : ℝ) : Set ℝ :=
  Metric.ball (0 : ℝ) ((j : ℝ) * r₀) ∩ Metric.ball (1 : ℝ) (((k - j : ℕ) : ℝ) * r₀)
/-- Definitional unfolding of `lens`. -/
theorem lens_def (k j : ℕ) (r₀ : ℝ) : lens k j r₀ =
    Metric.ball (0 : ℝ) ((j : ℝ) * r₀) ∩ Metric.ball (1 : ℝ) (((k - j : ℕ) : ℝ) * r₀) := by rfl
/-- Every lens `lens k j r₀` is Borel measurable. -/
theorem measurableSet_lens (k j : ℕ) (r₀ : ℝ) : MeasurableSet (lens k j r₀) :=
  Metric.isOpen_ball.measurableSet.inter Metric.isOpen_ball.measurableSet

/-- Positivity of the common lens width $k r_0 - 1 > 0$ when $1 \le k$ and $1 / k < r_0$. -/
theorem lens_width_pos {k : ℕ} {r₀ : ℝ} (hk : 1 ≤ k) (hr_lo : 1 / (k : ℝ) < r₀) :
    0 < (k : ℝ) * r₀ - 1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have := (div_lt_iff₀ hk_pos).mp hr_lo
  linarith

private theorem r₀_pos_and_pred_mul_lt_one {k : ℕ} {r₀ : ℝ} (hk : 2 ≤ k)
    (hr_lo : 1 / (k : ℝ) < r₀) (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ)) :
    0 < r₀ ∧ ((k - 1 : ℕ) : ℝ) * r₀ < 1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1 : 1 ≤ k - 1 := by omega
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by positivity
  exact ⟨lt_trans (div_pos one_pos hk_pos) hr_lo, by linarith [(lt_div_iff₀ hk1_pos).mp hr_hi]⟩

private theorem lens_endpoint_bounds {k j : ℕ} {r₀ : ℝ} (hk : 2 ≤ k)
    (hr_lo : 1 / (k : ℝ) < r₀) (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ))
    (hj1 : 1 ≤ j) (hj2 : j ≤ k - 1) :
    (j : ℝ) * r₀ < 1 ∧ ((k - j : ℕ) : ℝ) * r₀ < 1 ∧
      0 < (j : ℝ) * r₀ ∧ 0 < ((k - j : ℕ) : ℝ) * r₀ := by
  obtain ⟨hr_pos, hpred⟩ := r₀_pos_and_pred_mul_lt_one hk hr_lo hr_hi
  have hj_le : (j : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hj2
  have hkj_le : ((k - j : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : k - j ≤ k - 1)
  have hkj1 : 1 ≤ k - j := by omega
  exact ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_right hj_le hr_pos.le) hpred,
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hkj_le hr_pos.le) hpred,
    mul_pos (by positivity) hr_pos, mul_pos (by positivity) hr_pos⟩

/-- In the non-overlapping regime $2 \le k$ and $1 / k < r_0 < 1 / (k - 1)$, for $1 \le j \le k - 1$
the lens `lens k j r₀` equals the open interval $((1 - (k - j) r_0), j r_0)$. -/
theorem lens_eq_Ioo {k j : ℕ} {r₀ : ℝ} (hk : 2 ≤ k)
    (hr_lo : 1 / (k : ℝ) < r₀) (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ))
    (hj1 : 1 ≤ j) (hj2 : j ≤ k - 1) :
    lens k j r₀ = Set.Ioo (1 - ((k - j : ℕ) : ℝ) * r₀) ((j : ℝ) * r₀) := by
  obtain ⟨h1, h2, h3, h4⟩ := lens_endpoint_bounds hk hr_lo hr_hi hj1 hj2
  ext x; simp only [lens_def, Set.mem_inter_iff, Real.ball_eq_Ioo, Set.mem_Ioo, zero_sub, zero_add]
  exact ⟨fun ⟨⟨_, hx_hi⟩, ⟨hx_lo, _⟩⟩ ↦ ⟨hx_lo, hx_hi⟩,
    fun ⟨hx_lo, hx_hi⟩ ↦ ⟨⟨by linarith, hx_hi⟩, ⟨hx_lo, by linarith⟩⟩⟩

/-- Every lens $L_j$ ($1 \le j \le k - 1$) in the non-overlapping regime is contained strictly
inside the open unit interval $(0, 1)$. -/
theorem lens_subset_Ioo_zero_one {k j : ℕ} {r₀ : ℝ} (hk : 2 ≤ k)
    (hr_lo : 1 / (k : ℝ) < r₀) (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ))
    (hj1 : 1 ≤ j) (hj2 : j ≤ k - 1) : lens k j r₀ ⊆ Set.Ioo (0 : ℝ) 1 := by
  rw [lens_eq_Ioo hk hr_lo hr_hi hj1 hj2]
  obtain ⟨h1, h2, _, _⟩ := lens_endpoint_bounds hk hr_lo hr_hi hj1 hj2
  exact fun _ ⟨hx_lo, hx_hi⟩ ↦ ⟨by linarith, by linarith⟩

/-- The left boundary endpoint $0$ never belongs to `lens k j r₀` for $1 \le j \le k - 1$ in the
non-overlapping regime. -/
theorem zero_notMem_lens {k j : ℕ} {r₀ : ℝ} (hk : 2 ≤ k)
    (hr_lo : 1 / (k : ℝ) < r₀) (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ))
    (hj1 : 1 ≤ j) (hj2 : j ≤ k - 1) : (0 : ℝ) ∉ lens k j r₀ := fun h0 ↦
  (lens_subset_Ioo_zero_one hk hr_lo hr_hi hj1 hj2 h0).1.ne rfl
/-- The right boundary endpoint $1$ never belongs to `lens k j r₀` for $1 \le j \le k - 1$ in the
non-overlapping regime. -/
theorem one_notMem_lens {k j : ℕ} {r₀ : ℝ} (hk : 2 ≤ k)
    (hr_lo : 1 / (k : ℝ) < r₀) (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ))
    (hj1 : 1 ≤ j) (hj2 : j ≤ k - 1) : (1 : ℝ) ∉ lens k j r₀ := fun h1 ↦
  (lens_subset_Ioo_zero_one hk hr_lo hr_hi hj1 hj2 h1).2.ne rfl

/-- Lebesgue measure of `lens k j r₀` in `ℝ≥0∞` equals `ENNReal.ofReal (k * r₀ - 1)`. -/
theorem volume_lens {k j : ℕ} {r₀ : ℝ} (hk : 2 ≤ k)
    (hr_lo : 1 / (k : ℝ) < r₀) (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ))
    (hj1 : 1 ≤ j) (hj2 : j ≤ k - 1) :
    volume (lens k j r₀) = ENNReal.ofReal ((k : ℝ) * r₀ - 1) := by
  rw [lens_eq_Ioo hk hr_lo hr_hi hj1 hj2, Real.volume_Ioo]
  have hjk : (j : ℝ) + ((k - j : ℕ) : ℝ) = (k : ℝ) := by
    exact_mod_cast Nat.add_sub_of_le (by omega : j ≤ k)
  congr 1; linarith [show (j : ℝ) * r₀ + ((k - j : ℕ) : ℝ) * r₀ = (k : ℝ) * r₀ by
    rw [← add_mul, hjk]]
/-- Real-valued Lebesgue measure of `lens k j r₀` equals $k r_0 - 1$. -/
theorem volume_real_lens {k j : ℕ} {r₀ : ℝ} (hk : 2 ≤ k)
    (hr_lo : 1 / (k : ℝ) < r₀) (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ))
    (hj1 : 1 ≤ j) (hj2 : j ≤ k - 1) : volume.real (lens k j r₀) = (k : ℝ) * r₀ - 1 := by
  rw [Measure.real, volume_lens hk hr_lo hr_hi hj1 hj2,
    ENNReal.toReal_ofReal (lens_width_pos (by omega) hr_lo).le]

/-- Strict left-to-right ordering $L_i < L_j$ of lenses in the non-overlapping regime
$1 / k < r_0 < 1 / (k - 1)$ for $1 \le i < j \le k - 1$. -/
theorem lens_lt_of_lt {k i j : ℕ} {r₀ : ℝ} (hk : 2 ≤ k)
    (hr_lo : 1 / (k : ℝ) < r₀) (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ))
    (hi1 : 1 ≤ i) (hij : i < j) (hj2 : j ≤ k - 1) :
    ∀ x ∈ lens k i r₀, ∀ y ∈ lens k j r₀, x < y := by
  rw [lens_eq_Ioo hk hr_lo hr_hi hi1 (by omega), lens_eq_Ioo hk hr_lo hr_hi (by omega) hj2]
  obtain ⟨hr_pos, hpred⟩ := r₀_pos_and_pred_mul_lt_one hk hr_lo hr_hi
  have hsum_le : (i : ℝ) + ((k - j : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : i + (k - j) ≤ k - 1)
  have hgap : ((i : ℝ) + ((k - j : ℕ) : ℝ)) * r₀ < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hsum_le hr_pos.le) hpred
  exact fun _ ⟨_, hx_hi⟩ _ ⟨hy_lo, _⟩ ↦ by linarith [add_mul (i : ℝ) ((k - j : ℕ) : ℝ) r₀]
/-- Disjointness of `lens k i r₀` and `lens k j r₀` for $1 \le i < j \le k - 1$. -/
theorem disjoint_lens_of_lt {k i j : ℕ} {r₀ : ℝ} (hk : 2 ≤ k)
    (hr_lo : 1 / (k : ℝ) < r₀) (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ))
    (hi1 : 1 ≤ i) (hij : i < j) (hj2 : j ≤ k - 1) : Disjoint (lens k i r₀) (lens k j r₀) :=
  Set.disjoint_left.mpr fun x hxi hxj ↦
    (lens_lt_of_lt hk hr_lo hr_hi hi1 hij hj2 x hxi x hxj).ne rfl
/-- Pairwise disjointness of distinct lenses $L_i$ and $L_j$ for $1 \le i, j \le k - 1$. -/
theorem disjoint_lens_of_ne {k i j : ℕ} {r₀ : ℝ} (hk : 2 ≤ k)
    (hr_lo : 1 / (k : ℝ) < r₀) (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ))
    (hi1 : 1 ≤ i) (hi2 : i ≤ k - 1) (hj1 : 1 ≤ j) (hj2 : j ≤ k - 1) (hne : i ≠ j) :
    Disjoint (lens k i r₀) (lens k j r₀) :=
  (lt_or_gt_of_ne hne).elim (fun hij ↦ disjoint_lens_of_lt hk hr_lo hr_hi hi1 hij hj2)
    fun hji ↦ (disjoint_lens_of_lt hk hr_lo hr_hi hj1 hji hi2).symm

/-! ### 3. Deterministic Walk-to-Lens-Chain Equivalence and the Two-Hop Identity -/

private theorem abs_getVert_sub_zero_lt {S : Set ℝ} {r₀ : ℝ}
    (p : (rgg1d S r₀).Walk (vZero S) (vOne S)) :
    ∀ {j : ℕ}, 1 ≤ j → j ≤ p.length → |(p.getVert j : ℝ) - 0| < (j : ℝ) * r₀
  | 0, hj1, _ => by omega
  | 1, _, hj2 => by
    have hadj := p.adj_getVert_succ (by omega : 0 < p.length)
    rw [SimpleGraph.Walk.getVert_zero, rgg1d_adj, coe_vZero, abs_sub_comm] at hadj
    simpa using hadj.2
  | j + 2, _, hj2 => by
    have ih := abs_getVert_sub_zero_lt p (by omega : 1 ≤ j + 1) (by omega)
    have hadj := p.adj_getVert_succ (by omega : j + 1 < p.length)
    rw [rgg1d_adj, abs_sub_comm] at hadj
    calc |(p.getVert (j + 2) : ℝ) - 0|
        ≤ |(p.getVert (j + 2) : ℝ) - (p.getVert (j + 1) : ℝ)| + |(p.getVert (j + 1) : ℝ) - 0| :=
          abs_sub_le _ _ _
      _ < r₀ + ((j + 1 : ℕ) : ℝ) * r₀ := add_lt_add hadj.2 ih
      _ = ((j + 2 : ℕ) : ℝ) * r₀ := by push_cast; ring
private theorem abs_one_sub_getVert_lt {S : Set ℝ} {r₀ : ℝ}
    (p : (rgg1d S r₀).Walk (vZero S) (vOne S)) :
    ∀ {m : ℕ}, 1 ≤ m → m ≤ p.length → |(p.getVert (p.length - m) : ℝ) - 1| < (m : ℝ) * r₀
  | 0, hm1, _ => by omega
  | 1, _, hm2 => by
    have hadj := p.adj_getVert_succ (by omega : p.length - 1 < p.length)
    rw [show p.length - 1 + 1 = p.length by omega, SimpleGraph.Walk.getVert_length,
      rgg1d_adj, coe_vOne] at hadj; simpa using hadj.2
  | m + 2, _, hm2 => by
    have ih := abs_one_sub_getVert_lt p (by omega : 1 ≤ m + 1) (by omega)
    have hadj := p.adj_getVert_succ (by omega : p.length - (m + 2) < p.length)
    rw [show p.length - (m + 2) + 1 = p.length - (m + 1) by omega, rgg1d_adj] at hadj
    calc |(p.getVert (p.length - (m + 2)) : ℝ) - 1|
        ≤ |(p.getVert (p.length - (m + 2)) : ℝ) - (p.getVert (p.length - (m + 1)) : ℝ)| +
            |(p.getVert (p.length - (m + 1)) : ℝ) - 1| := abs_sub_le _ _ _
      _ < r₀ + ((m + 1 : ℕ) : ℝ) * r₀ := add_lt_add hadj.2 ih
      _ = ((m + 2 : ℕ) : ℝ) * r₀ := by push_cast; ring

/-- In the non-overlapping regime, every internal vertex $j$ ($1 \le j \le k - 1$) of any walk of
length $k$ from `vZero S` to `vOne S` lies in `S ∩ lens k j r₀`. -/
theorem getVert_mem_inter_lens_of_length_eq {S : Set ℝ} {r₀ : ℝ} {k : ℕ}
    (hk : 2 ≤ k) (hr_lo : 1 / (k : ℝ) < r₀) (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ))
    {p : (rgg1d S r₀).Walk (vZero S) (vOne S)} (hp : p.length = k)
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ k - 1) : (p.getVert j : ℝ) ∈ S ∩ lens k j r₀ := by
  have hlens : (p.getVert j : ℝ) ∈ lens k j r₀ := by
    rw [lens_def, Set.mem_inter_iff, Metric.mem_ball, Metric.mem_ball, Real.dist_eq, Real.dist_eq]
    have h1 := abs_one_sub_getVert_lt p (m := k - j) (by omega) (by omega)
    rw [hp, show k - (k - j) = j by omega] at h1
    exact ⟨abs_getVert_sub_zero_lt p hj1 (by omega), h1⟩
  have hsub := lens_subset_Ioo_zero_one hk hr_lo hr_hi hj1 hj2 hlens
  rcases mem_rggVertexSet.mp (p.getVert j).2 with hS | h0 | h1
  · exact ⟨hS, hlens⟩
  · exact absurd h0 hsub.1.ne'
  · exact absurd h1 hsub.2.ne

/-- Along any walk `p` of length $k$ from `vZero S` to `vOne S` in the non-overlapping regime, the
vertex coordinates `(p.getVert i : ℝ)` are strictly increasing for $0 \le i < j \le k$. -/
theorem getVert_lt_of_lt_of_length_eq {S : Set ℝ} {r₀ : ℝ} {k : ℕ}
    (hk : 2 ≤ k) (hr_lo : 1 / (k : ℝ) < r₀) (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ))
    {p : (rgg1d S r₀).Walk (vZero S) (vOne S)} (hp : p.length = k)
    {i j : ℕ} (hij : i < j) (hj : j ≤ k) : (p.getVert i : ℝ) < (p.getVert j : ℝ) := by
  by_cases hi0 : i = 0
  · subst hi0; rw [SimpleGraph.Walk.getVert_zero, coe_vZero]
    by_cases hjk : j = k
    · subst hjk; rw [← hp, SimpleGraph.Walk.getVert_length, coe_vOne]; exact zero_lt_one
    · exact (lens_subset_Ioo_zero_one hk hr_lo hr_hi (by omega) (by omega)
        (getVert_mem_inter_lens_of_length_eq hk hr_lo hr_hi hp (by omega) (by omega)).2).1
  · by_cases hjk : j = k
    · subst hjk; rw [← hp, SimpleGraph.Walk.getVert_length, coe_vOne]
      exact (lens_subset_Ioo_zero_one hk hr_lo hr_hi (by omega) (by omega)
        (getVert_mem_inter_lens_of_length_eq hk hr_lo hr_hi hp (by omega) (by omega)).2).2
    · exact lens_lt_of_lt hk hr_lo hr_hi (by omega) hij (by omega) _
        (getVert_mem_inter_lens_of_length_eq hk hr_lo hr_hi hp (by omega) (by omega)).2 _
        (getVert_mem_inter_lens_of_length_eq hk hr_lo hr_hi hp (by omega) (by omega)).2

/-- Every walk of length $k$ from `vZero S` to `vOne S` in the non-overlapping regime is
automatically a simple path (`p.IsPath`). -/
theorem isPath_of_length_eq {S : Set ℝ} {r₀ : ℝ} {k : ℕ}
    (hk : 2 ≤ k) (hr_lo : 1 / (k : ℝ) < r₀) (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ))
    {p : (rgg1d S r₀).Walk (vZero S) (vOne S)} (hp : p.length = k) : p.IsPath := by
  rw [SimpleGraph.Walk.isPath_def, List.nodup_iff_injective_getElem]
  intro i j heq; dsimp only at heq
  have hi : i.1 < k + 1 := by simpa [hp] using i.2
  have hj : j.1 < k + 1 := by simpa [hp] using j.2
  rw [SimpleGraph.Walk.support_getElem_eq_getVert, SimpleGraph.Walk.support_getElem_eq_getVert]
    at heq
  have hval : (p.getVert i.1 : ℝ) = (p.getVert j.1 : ℝ) := congrArg Subtype.val heq
  rcases lt_trichotomy i.1 j.1 with hij | hij | hji
  · exact absurd hval (getVert_lt_of_lt_of_length_eq hk hr_lo hr_hi hp hij (by omega)).ne
  · exact Fin.ext hij
  · exact absurd hval.symm (getVert_lt_of_lt_of_length_eq hk hr_lo hr_hi hp hji (by omega)).ne

private def walkOfVertices {V : Type*} {G : SimpleGraph V} :
    ∀ {k : ℕ} (f : Fin (k + 1) → V), (∀ i : Fin k, G.Adj (f i.castSucc) (f i.succ)) →
      G.Walk (f 0) (f (Fin.last k))
  | 0, _, _ => SimpleGraph.Walk.nil
  | _ + 1, f, hadj =>
    SimpleGraph.Walk.cons (hadj 0) (walkOfVertices (Fin.tail f) fun i ↦ hadj i.succ)
private theorem length_walkOfVertices {V : Type*} {G : SimpleGraph V} :
    ∀ {k : ℕ} (f : Fin (k + 1) → V) (hadj : ∀ i : Fin k, G.Adj (f i.castSucc) (f i.succ)),
      (walkOfVertices f hadj).length = k
  | 0, _, _ => rfl
  | _ + 1, f, hadj => congrArg (· + 1) (length_walkOfVertices (Fin.tail f) fun i ↦ hadj i.succ)
private theorem getVert_walkOfVertices {V : Type*} {G : SimpleGraph V} :
    ∀ {k : ℕ} (f : Fin (k + 1) → V) (hadj : ∀ i : Fin k, G.Adj (f i.castSucc) (f i.succ))
      {t : ℕ} (ht : t ≤ k),
      (walkOfVertices f hadj).getVert t = f ⟨t, Nat.lt_succ_of_le ht⟩
  | 0, _, _, t, ht => by obtain rfl : t = 0 := by omega
                         rfl
  | _ + 1, _, _, 0, _ => rfl
  | _ + 1, f, hadj, _ + 1, ht =>
    getVert_walkOfVertices (Fin.tail f) (fun i ↦ hadj i.succ) (Nat.le_of_succ_le_succ ht)

/-- Explicit bijection between $k$-hop simple paths in `rgg1d S r₀` and lens chains
`x : Fin (k - 1) → ℝ` with `x j ∈ S ∩ lens k (j + 1) r₀` and adjacent steps `< r₀`. -/
def kHopPathsEquivLensChains (S : Set ℝ) {r₀ : ℝ} {k : ℕ}
    (hk : 2 ≤ k) (hr_lo : 1 / (k : ℝ) < r₀) (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ)) :
    kHopPaths S r₀ k ≃
      {x : Fin (k - 1) → ℝ //
        (∀ j : Fin (k - 1), x j ∈ S ∩ lens k (j.1 + 1) r₀) ∧
          ∀ (j : ℕ) (hj : j + 1 < k - 1), x ⟨j + 1, hj⟩ - x ⟨j, by omega⟩ < r₀} where
  toFun p :=
    ⟨fun j ↦ (p.1.getVert (j.1 + 1) : ℝ),
      ⟨fun j ↦ getVert_mem_inter_lens_of_length_eq hk hr_lo hr_hi p.2.2 (by omega) (by omega),
       fun j _ ↦ by
         have hadj := p.1.adj_getVert_succ (i := j + 1) (by rw [p.2.2]; omega)
         rw [rgg1d_adj, abs_sub_comm] at hadj
         exact lt_of_le_of_lt (le_abs_self _) hadj.2⟩⟩
  invFun x := by
    let f : Fin (k + 1) → rggVertexSet S := fun t ↦
      if ht0 : t.1 = 0 then vZero S
      else if htk : t.1 < k then
        ⟨x.1 ⟨t.1 - 1, by omega⟩,
          mem_rggVertexSet.mpr (Or.inl (Set.mem_of_mem_inter_left (x.2.1 _)))⟩
      else vOne S
    have hf0 : f 0 = vZero S := dite_eq_left (Fin.val_zero _)
    have hfk : f (Fin.last k) = vOne S := by
      have hk0 : (Fin.last k).1 ≠ 0 := by rw [Fin.val_last]; omega
      have hknlt : ¬ (Fin.last k).1 < k := by rw [Fin.val_last]; exact lt_irrefl k
      dsimp only [f]; rw [dite_eq_right hk0, dite_eq_right hknlt]
    have hf_mid : ∀ (t : Fin (k + 1)) (ht0 : t.1 ≠ 0) (htk : t.1 < k),
        (f t : ℝ) = x.1 ⟨t.1 - 1, by omega⟩ := fun t ht0 htk ↦ by
      dsimp only [f]; rw [dite_eq_right ht0, dite_eq_left htk]
    have hadj : ∀ i : Fin k, (rgg1d S r₀).Adj (f i.castSucc) (f i.succ) := fun i ↦ by
      rw [rgg1d_adj]
      by_cases hi0 : i.1 = 0
      · have hcast : (f i.castSucc : ℝ) = 0 := by
          dsimp only [f]; rw [dite_eq_left (by rw [Fin.val_castSucc]; exact hi0), coe_vZero]
        have hsucc : (f i.succ : ℝ) = x.1 ⟨0, by omega⟩ :=
          (hf_mid i.succ (by rw [Fin.val_succ]; omega) (by rw [Fin.val_succ]; omega)).trans
            (congrArg x.1 (Fin.ext (by simp [Fin.val_succ, hi0])))
        have hmem := (x.2.1 ⟨0, by omega⟩).2
        rw [lens_eq_Ioo hk hr_lo hr_hi le_rfl (by omega)] at hmem
        have hsub := lens_subset_Ioo_zero_one hk hr_lo hr_hi le_rfl (by omega)
          (x.2.1 ⟨0, by omega⟩).2
        refine ⟨fun heq ↦ by linarith [congrArg Subtype.val heq, hsub.1], ?_⟩
        rw [hcast, hsucc, zero_sub, abs_neg, abs_of_pos hsub.1]; simpa using hmem.2
      · by_cases hik : i.1 + 1 < k
        · have hcast : (f i.castSucc : ℝ) = x.1 ⟨i.1 - 1, by omega⟩ :=
            (hf_mid i.castSucc (by rw [Fin.val_castSucc]; exact hi0)
              (by rw [Fin.val_castSucc]; exact i.isLt)).trans
              (congrArg x.1 (Fin.ext (by simp [Fin.val_castSucc])))
          have hsucc : (f i.succ : ℝ) = x.1 ⟨i.1, by omega⟩ :=
            (hf_mid i.succ (by rw [Fin.val_succ]; omega) (by rw [Fin.val_succ]; exact hik)).trans
              (congrArg x.1 (Fin.ext (by simp [Fin.val_succ])))
          have hlt : x.1 ⟨i.1 - 1, by omega⟩ < x.1 ⟨i.1, by omega⟩ :=
            lens_lt_of_lt hk hr_lo hr_hi (by omega) (by omega : i.1 - 1 + 1 < i.1 + 1)
              (by omega) _ (x.2.1 ⟨i.1 - 1, by omega⟩).2 _ (x.2.1 ⟨i.1, by omega⟩).2
          have hstep := x.2.2 (i.1 - 1) (by omega)
          rw [show (⟨i.1 - 1 + 1, by omega⟩ : Fin (k - 1)) = ⟨i.1, by omega⟩ from
            Fin.ext (by dsimp; omega)] at hstep
          refine ⟨fun heq ↦ by linarith [congrArg Subtype.val heq], ?_⟩
          rw [hcast, hsucc, abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]; exact hstep
        · have hcast : (f i.castSucc : ℝ) = x.1 ⟨k - 2, by omega⟩ :=
            (hf_mid i.castSucc (by rw [Fin.val_castSucc]; exact hi0)
              (by rw [Fin.val_castSucc]; exact i.isLt)).trans
              (congrArg x.1 (Fin.ext (by dsimp [Fin.val_castSucc]; omega)))
          have hsucc : (f i.succ : ℝ) = 1 := by
            have hs0 : i.succ.1 ≠ 0 := by rw [Fin.val_succ]; omega
            have hsk : ¬ i.succ.1 < k := by rw [Fin.val_succ]; exact hik
            dsimp only [f]; rw [dite_eq_right hs0, dite_eq_right hsk, coe_vOne]
          have hmem := (x.2.1 ⟨k - 2, by omega⟩).2
          have hj_eq : (k - 2) + 1 = k - 1 := by omega
          rw [hj_eq, lens_eq_Ioo hk hr_lo hr_hi (by omega) le_rfl] at hmem
          have hsub := lens_subset_Ioo_zero_one hk hr_lo hr_hi (by omega) le_rfl
            (hj_eq ▸ (x.2.1 ⟨k - 2, by omega⟩).2)
          refine ⟨fun heq ↦ by linarith [congrArg Subtype.val heq, hsub.2], ?_⟩
          rw [hcast, hsucc, abs_sub_comm, abs_of_pos (sub_pos.mpr hsub.2)]
          have hkr : ((k - (k - 1) : ℕ) : ℝ) * r₀ = r₀ := by
            rw [show k - (k - 1) = 1 by omega]; simp
          linarith [hmem.1]
    let w := (walkOfVertices f hadj).copy hf0 hfk
    have hw_len : w.length = k := by rw [SimpleGraph.Walk.length_copy, length_walkOfVertices]
    exact ⟨w, isPath_of_length_eq hk hr_lo hr_hi hw_len, hw_len⟩
  left_inv p := by
    apply Subtype.ext; dsimp only; apply SimpleGraph.Walk.ext_getVert_le_length
    · rw [SimpleGraph.Walk.length_copy, length_walkOfVertices, p.2.2]
    · intro t ht
      rw [SimpleGraph.Walk.length_copy, length_walkOfVertices] at ht
      rw [SimpleGraph.Walk.getVert_copy, getVert_walkOfVertices _ _ ht]
      by_cases ht0 : t = 0
      · subst ht0; simp
      · by_cases htk : t < k
        · rw [dite_eq_right ht0, dite_eq_left htk]; apply Subtype.ext
          change (p.1.getVert (t - 1 + 1) : ℝ) = (p.1.getVert t : ℝ)
          rw [show t - 1 + 1 = t by omega]
        · rw [dite_eq_right ht0, dite_eq_right htk, show t = k by omega]
          exact (p.1.getVert_of_length_le p.2.2.le).symm
  right_inv x := by
    apply Subtype.ext; funext j; dsimp only
    rw [SimpleGraph.Walk.getVert_copy, getVert_walkOfVertices _ _ (by omega : j.1 + 1 ≤ k),
      dite_eq_right (by omega : j.1 + 1 ≠ 0), dite_eq_left (by omega : j.1 + 1 < k)]; rfl

/-- `kHopCount S r₀ k` depends on `S` only through the intersections `S ∩ lens k (j + 1) r₀` for
$0 \le j < k - 1$ in the non-overlapping regime. -/
theorem kHopCount_congr_lenses {S₁ S₂ : Set ℝ} {r₀ : ℝ} {k : ℕ}
    (hk : 2 ≤ k) (hr_lo : 1 / (k : ℝ) < r₀) (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ))
    (hlens : ∀ j : Fin (k - 1), S₁ ∩ lens k (j.1 + 1) r₀ = S₂ ∩ lens k (j.1 + 1) r₀) :
    kHopCount S₁ r₀ k = kHopCount S₂ r₀ k :=
  Set.ncard_congr' ((kHopPathsEquivLensChains S₁ hk hr_lo hr_hi).trans
    ((Equiv.subtypeEquivRight fun _ ↦ by simp_rw [hlens]).trans
      (kHopPathsEquivLensChains S₂ hk hr_lo hr_hi).symm))

/-- Canonical bijection between two-hop paths in `rgg1d S r₀` ($1 / 2 < r_0 < 1$) and points of the
single lens `S ∩ lens 2 1 r₀`. -/
def twoHopPathsEquivLens (S : Set ℝ) {r₀ : ℝ} (hr_lo : 1 / 2 < r₀) (hr_hi : r₀ < 1) :
    kHopPaths S r₀ 2 ≃ ↑(S ∩ lens 2 1 r₀) :=
  (kHopPathsEquivLensChains S (by decide : 2 ≤ 2) (by norm_num; exact hr_lo)
    (by norm_num; exact hr_hi)).trans
    { toFun := fun x ↦ ⟨x.1 0, x.2.1 0⟩
      invFun := fun y ↦ ⟨fun _ ↦ y.1, ⟨fun j ↦ by fin_cases j; exact y.2, fun _ hj ↦ by omega⟩⟩
      left_inv := fun x ↦ Subtype.ext (funext fun j ↦ by fin_cases j; rfl)
      right_inv := fun _ ↦ rfl }
/-- Exact two-hop path count identity: for $1 / 2 < r_0 < 1$, `kHopCount S r₀ 2` equals the number
of points of `S` in `lens 2 1 r₀`. -/
theorem twoHopCount_eq_ncard_lens (S : Set ℝ) {r₀ : ℝ}
    (hr_lo : 1 / 2 < r₀) (hr_hi : r₀ < 1) : kHopCount S r₀ 2 = (S ∩ lens 2 1 r₀).ncard :=
  Set.ncard_congr' (twoHopPathsEquivLens S hr_lo hr_hi)

/-- Finiteness of `kHopPaths S r₀ k` whenever each lens intersection `S ∩ lens k (j + 1) r₀` is
finite in the non-overlapping regime. -/
theorem finite_kHopPaths_of_finite_lenses {S : Set ℝ} {r₀ : ℝ} {k : ℕ}
    (hk : 2 ≤ k) (hr_lo : 1 / (k : ℝ) < r₀) (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ))
    (hfin : ∀ j : Fin (k - 1), (S ∩ lens k (j.1 + 1) r₀).Finite) :
    (kHopPaths S r₀ k).Finite := by
  let B : Set (Fin (k - 1) → ℝ) := {f | ∀ j : Fin (k - 1), f j ∈ S ∩ lens k (j.1 + 1) r₀}
  let T := {x : Fin (k - 1) → ℝ // (∀ j : Fin (k - 1), x j ∈ S ∩ lens k (j.1 + 1) r₀) ∧
    ∀ (j : ℕ) (hj : j + 1 < k - 1), x ⟨j + 1, hj⟩ - x ⟨j, by omega⟩ < r₀}
  have hsub : Subtype.val '' (Set.univ : Set T) ⊆ B := by rintro _ ⟨x, _, rfl⟩ j; exact x.2.1 j
  have _ : Finite T := Set.finite_univ_iff.mp <|
    ((Set.Finite.pi' hfin).subset hsub).of_finite_image Subtype.val_injective.injOn
  exact Set.finite_coe_iff.mp (Finite.of_equiv _ (kHopPathsEquivLensChains S hk hr_lo hr_hi).symm)

/-- Product upper bound `kHopCount S r₀ k ≤ ∏ j, (S ∩ lens k (j + 1) r₀).ncard` when all lens
intersections are finite in the non-overlapping regime. -/
theorem kHopCount_le_prod_ncard_lenses {S : Set ℝ} {r₀ : ℝ} {k : ℕ}
    (hk : 2 ≤ k) (hr_lo : 1 / (k : ℝ) < r₀) (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ))
    (hfin : ∀ j : Fin (k - 1), (S ∩ lens k (j.1 + 1) r₀).Finite) :
    kHopCount S r₀ k ≤ ∏ j : Fin (k - 1), (S ∩ lens k (j.1 + 1) r₀).ncard := by
  classical
  let B : Finset (Fin (k - 1) → ℝ) := Fintype.piFinset fun j ↦ (hfin j).toFinset
  let T : Set (Fin (k - 1) → ℝ) :=
    {x | (∀ j : Fin (k - 1), x j ∈ S ∩ lens k (j.1 + 1) r₀) ∧
      ∀ (j : ℕ) (hj : j + 1 < k - 1), x ⟨j + 1, hj⟩ - x ⟨j, by omega⟩ < r₀}
  have hT_sub : T ⊆ (B : Set (Fin (k - 1) → ℝ)) := fun x hx ↦ by
    simp only [Finset.mem_coe, B, Fintype.mem_piFinset, Set.Finite.mem_toFinset]; exact hx.1
  calc kHopCount S r₀ k = T.ncard := Set.ncard_congr' (kHopPathsEquivLensChains S hk hr_lo hr_hi)
    _ ≤ (B : Set (Fin (k - 1) → ℝ)).ncard := Set.ncard_le_ncard hT_sub B.finite_toSet
    _ = B.card := Set.ncard_coe_finset B
    _ = ∏ j : Fin (k - 1), (hfin j).toFinset.card := Fintype.card_piFinset _
    _ = ∏ j : Fin (k - 1), (S ∩ lens k (j.1 + 1) r₀).ncard :=
        Finset.prod_congr rfl fun j _ ↦ (Set.ncard_eq_toFinset_card _ (hfin j)).symm

/-! ### 4. Normalized Lens Coordinates, Spatial Permutations, and Fixed-Count Law -/

/-- Right-to-left normalized coordinate $(j r_0 - x) / (k r_0 - 1)$ mapping `lens k j r₀`
bijectively and orientation-reversingly onto $(0, 1)$. -/
noncomputable def normLensCoord (k j : ℕ) (r₀ x : ℝ) : ℝ :=
  ((j : ℝ) * r₀ - x) / ((k : ℝ) * r₀ - 1)
/-- Definitional unfolding of `normLensCoord`. -/
theorem normLensCoord_def (k j : ℕ) (r₀ x : ℝ) :
    normLensCoord k j r₀ x = ((j : ℝ) * r₀ - x) / ((k : ℝ) * r₀ - 1) := by rfl

/-- When $1 \le k$ and $1 / k < r_0$, `normLensCoord k j r₀` is strictly antitone on
$\mathbb{R}$. -/
theorem strictAnti_normLensCoord {k : ℕ} (j : ℕ) {r₀ : ℝ}
    (hk : 1 ≤ k) (hr_lo : 1 / (k : ℝ) < r₀) : StrictAnti (normLensCoord k j r₀) := fun _ _ hxy ↦
  div_lt_div_of_pos_right (by linarith) (lens_width_pos hk hr_lo)
/-- Injectivity of `normLensCoord k j r₀` when $1 \le k$ and $1 / k < r_0$. -/
theorem normLensCoord_injective {k : ℕ} (j : ℕ) {r₀ : ℝ}
    (hk : 1 ≤ k) (hr_lo : 1 / (k : ℝ) < r₀) : Function.Injective (normLensCoord k j r₀) :=
  (strictAnti_normLensCoord j hk hr_lo).injective
/-- Restriction injectivity (`Set.InjOn`) of `normLensCoord k j r₀` on any set in $\mathbb{R}$. -/
theorem injOn_normLensCoord {k : ℕ} (j : ℕ) {r₀ : ℝ}
    (hk : 1 ≤ k) (hr_lo : 1 / (k : ℝ) < r₀) (s : Set ℝ) : Set.InjOn (normLensCoord k j r₀) s :=
  (normLensCoord_injective j hk hr_lo).injOn

/-- In the non-overlapping regime, $x \in L_j$ ($1 \le j \le k - 1$) holds if and only if
`normLensCoord k j r₀ x ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem mem_lens_iff_normLensCoord_mem_Ioo {k j : ℕ} {r₀ x : ℝ} (hk : 2 ≤ k)
    (hr_lo : 1 / (k : ℝ) < r₀) (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ))
    (hj1 : 1 ≤ j) (hj2 : j ≤ k - 1) :
    x ∈ lens k j r₀ ↔ normLensCoord k j r₀ x ∈ Set.Ioo (0 : ℝ) 1 := by
  have hw := lens_width_pos (by omega : 1 ≤ k) hr_lo
  have hjk : ((k - j : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) := Nat.cast_sub (by omega : j ≤ k)
  rw [lens_eq_Ioo hk hr_lo hr_hi hj1 hj2, Set.mem_Ioo, Set.mem_Ioo, normLensCoord_def,
    div_pos_iff_of_pos_right hw, div_lt_one hw, hjk]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Key right-to-left step criterion: for $x \in L_j$ and $y \in L_{j+1}$ ($1 \le j$,
$j + 1 \le k - 1$) in the non-overlapping regime, $|y - x| < r_0$ holds if and only if
`normLensCoord k j r₀ x < normLensCoord k (j + 1) r₀ y`. -/
theorem abs_sub_lt_iff_normLensCoord_lt {k j : ℕ} {r₀ x y : ℝ} (hk : 2 ≤ k)
    (hr_lo : 1 / (k : ℝ) < r₀) (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ))
    (hj1 : 1 ≤ j) (hj2 : j + 1 ≤ k - 1)
    (hx : x ∈ lens k j r₀) (hy : y ∈ lens k (j + 1) r₀) :
    |y - x| < r₀ ↔ normLensCoord k j r₀ x < normLensCoord k (j + 1) r₀ y := by
  have hw := lens_width_pos (by omega : 1 ≤ k) hr_lo
  have hxy : x < y := lens_lt_of_lt hk hr_lo hr_hi hj1 (by omega) hj2 x hx y hy
  rw [abs_of_pos (sub_pos.mpr hxy), normLensCoord_def, normLensCoord_def,
    div_lt_div_iff_of_pos_right hw, Nat.cast_add, Nat.cast_one]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Index type $\Sigma_{j : \mathrm{Fin}\,d}\,\mathrm{Fin}(m_j)$ labeling all points across $d$
lenses with counts $m$. -/
abbrev LensIdx {d : ℕ} (m : Fin d → ℕ) : Type := Σ j : Fin d, Fin (m j)
/-- Total cardinality of `LensIdx m` equals $\sum_{j : \mathrm{Fin}\,d} m_j$. -/
theorem card_lensIdx {d : ℕ} (m : Fin d → ℕ) :
    Fintype.card (LensIdx m) = ∑ j, m j := by simp [LensIdx]

private theorem lensIdx_ext {d : ℕ} {m : Fin d → ℕ} {p q : LensIdx m}
    (h1 : p.1 = q.1) (h2 : p.2.1 = q.2.1) : p = q := by
  rcases p with ⟨j₁, i₁⟩; rcases q with ⟨j₂, i₂⟩
  dsimp at h1 h2; subst h1; exact congrArg (Sigma.mk j₁) (Fin.ext h2)

/-- Open simplex cell associated with a spatial permutation $\sigma : \mathrm{Fin}(\sum_j m_j)
\simeq \mathrm{LensIdx}\,m$: configurations `X` with `X j i ∈ lens k (j + 1) r₀` whose normalized
lens coordinates are strictly increasing along $\sigma$. -/
def lensSimplexCell (k : ℕ) (r₀ : ℝ) (m : Fin (k - 1) → ℕ)
    (σ : Fin (∑ j, m j) ≃ LensIdx m) : Set (∀ j : Fin (k - 1), Fin (m j) → ℝ) :=
  {X | (∀ j i, X j i ∈ lens k (j.1 + 1) r₀) ∧
    StrictMono (fun r : Fin (∑ j, m j) ↦
      normLensCoord k ((σ r).1.1 + 1) r₀ (X (σ r).1 (σ r).2))}
/-- Definitional unfolding of `lensSimplexCell`. -/
theorem lensSimplexCell_def (k : ℕ) (r₀ : ℝ) (m : Fin (k - 1) → ℕ)
    (σ : Fin (∑ j, m j) ≃ LensIdx m) :
    lensSimplexCell k r₀ m σ =
      {X | (∀ j i, X j i ∈ lens k (j.1 + 1) r₀) ∧
        StrictMono (fun r : Fin (∑ j, m j) ↦
          normLensCoord k ((σ r).1.1 + 1) r₀ (X (σ r).1 (σ r).2))} := by rfl
/-- Membership characterization for `lensSimplexCell k r₀ m σ`. -/
@[simp, grind =] theorem mem_lensSimplexCell {k : ℕ} {r₀ : ℝ} {m : Fin (k - 1) → ℕ}
    {σ : Fin (∑ j, m j) ≃ LensIdx m} {X : ∀ j : Fin (k - 1), Fin (m j) → ℝ} :
    X ∈ lensSimplexCell k r₀ m σ ↔
      (∀ j i, X j i ∈ lens k (j.1 + 1) r₀) ∧
        StrictMono (fun r : Fin (∑ j, m j) ↦
          normLensCoord k ((σ r).1.1 + 1) r₀ (X (σ r).1 (σ r).2)) := by rfl

private theorem count_ofFn_eq_card_filter {α : Type*} [DecidableEq α] :
    ∀ {n : ℕ} (g : Fin n → α) (a : α),
      (List.ofFn g).count a = (Finset.univ.filter fun r : Fin n ↦ g r = a).card
  | 0, _, _ => by simp
  | n + 1, g, a => by
    by_cases h0 : g 0 = a
    · rw [List.ofFn_succ, h0, List.count_cons_self, Fin.univ_succ,
        Finset.filter_cons, ite_eq_left h0, Finset.card_cons, Finset.filter_map, Finset.card_map,
        count_ofFn_eq_card_filter (fun i : Fin n ↦ g i.succ) a]; rfl
    · rw [List.ofFn_succ, List.count_cons_of_ne h0, Fin.univ_succ,
        Finset.filter_cons, ite_eq_right h0, Finset.filter_map, Finset.card_map,
        count_ofFn_eq_card_filter (fun i : Fin n ↦ g i.succ) a]; rfl

/-- Recording the lens index `(σ r).1` of a bijection `σ : Fin (∑ j, m j) ≃ LensIdx m` produces a
directed box lattice path in `boxLatticePaths m`. -/
theorem ofFn_fst_mem_boxLatticePaths {d : ℕ} (m : Fin d → ℕ)
    (σ : Fin (∑ j, m j) ≃ LensIdx m) :
    List.ofFn (fun r : Fin (∑ j, m j) ↦ (σ r).1) ∈ boxLatticePaths m := by
  rw [mem_boxLatticePaths]; intro j; rw [count_ofFn_eq_card_filter, ← Finset.card_fin (m j)]
  refine Finset.card_bij (fun r hr ↦ Fin.cast (congrArg m (Finset.mem_filter.mp hr).2) (σ r).2)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun r₁ hr₁ r₂ hr₂ heq ↦ σ.injective <| lensIdx_ext
      ((Finset.mem_filter.mp hr₁).2.trans (Finset.mem_filter.mp hr₂).2.symm)
      (congrArg Fin.val heq))
    fun i _ ↦ ⟨σ.symm ⟨j, i⟩, by simp [σ.apply_symm_apply],
      Fin.ext (congrArg (fun p : LensIdx m ↦ p.2.1) (σ.apply_symm_apply ⟨j, i⟩))⟩

private theorem count_take_lt_count_of_getElem_eq {α : Type*} [DecidableEq α]
    {w : List α} {r : ℕ} (hr : r < w.length) {a : α} (hwr : w[r]'hr = a) :
    (w.take r).count a < w.count a := by
  have hcnt := congrArg (List.count a)
    ((List.take_append_drop r w).symm.trans (by rw [List.drop_eq_getElem_cons hr]))
  rw [List.count_append, hwr, List.count_cons_self] at hcnt; omega
private theorem count_take_lt_of_lt_of_getElem_eq {α : Type*} [DecidableEq α]
    {w : List α} {r₁ r₂ : ℕ} (hlt : r₁ < r₂) (hr₂ : r₂ < w.length)
    {a : α} (hw₁ : w[r₁]'(lt_trans hlt hr₂) = a) :
    (w.take r₁).count a < (w.take r₂).count a := by
  have hr₁_take : r₁ < (w.take r₂).length := by rw [List.length_take_of_le hr₂.le]; exact hlt
  have h := count_take_lt_count_of_getElem_eq hr₁_take (by simp [hw₁] : (w.take r₂)[r₁] = a)
  rwa [List.take_take, Nat.min_eq_left hlt.le] at h
private theorem nthOccurrence_count_take_of_getElem_eq {α : Type*} [DecidableEq α]
    {w : List α} {r : ℕ} (hr : r < w.length) {a : α} (hwr : w[r]'hr = a) :
    nthOccurrence a w ((w.take r).count a) = r := by
  have ht : (w.take r).count a < w.count a := count_take_lt_count_of_getElem_eq hr hwr
  let r' := nthOccurrence a w ((w.take r).count a)
  have _ : (w.take r').count a = (w.take r).count a := count_take_nthOccurrence ht
  rcases lt_trichotomy r' r with h1 | heq | h2
  · have := count_take_lt_of_lt_of_getElem_eq h1 hr (getElem_nthOccurrence ht); omega
  · exact heq
  · have := count_take_lt_of_lt_of_getElem_eq h2 (nthOccurrence_lt_length ht) hwr; omega

private def baseEquiv {d : ℕ} {m : Fin d → ℕ} {w : List (Fin d)}
    (hw : w ∈ boxLatticePaths m) : Fin (∑ j, m j) ≃ LensIdx m where
  toFun r :=
    have hr : r.1 < w.length := (length_of_mem_boxLatticePaths hw).symm ▸ r.2
    ⟨w[r.1]'hr, ⟨(w.take r.1).count (w[r.1]'hr),
      (mem_boxLatticePaths.mp hw _) ▸ count_take_lt_count_of_getElem_eq hr rfl⟩⟩
  invFun p :=
    have hp : p.2.1 < w.count p.1 := (mem_boxLatticePaths.mp hw p.1).symm ▸ p.2.2
    ⟨nthOccurrence p.1 w p.2.1, (length_of_mem_boxLatticePaths hw) ▸ nthOccurrence_lt_length hp⟩
  left_inv r := Fin.ext (nthOccurrence_count_take_of_getElem_eq
    ((length_of_mem_boxLatticePaths hw).symm ▸ r.2) rfl)
  right_inv p := by
    have hp : p.2.1 < w.count p.1 := (mem_boxLatticePaths.mp hw p.1).symm ▸ p.2.2
    have h1 : w[nthOccurrence p.1 w p.2.1]'(nthOccurrence_lt_length hp) = p.1 :=
      getElem_nthOccurrence hp
    exact lensIdx_ext h1 (by dsimp only; rw [h1, count_take_nthOccurrence hp])

private theorem injective_coord_of_mem_lensSimplexCell {k : ℕ} {r₀ : ℝ} {m : Fin (k - 1) → ℕ}
    {σ : Fin (∑ j, m j) ≃ LensIdx m} {X : ∀ j : Fin (k - 1), Fin (m j) → ℝ}
    (hX : X ∈ lensSimplexCell k r₀ m σ) (j : Fin (k - 1)) :
    Function.Injective (X j) := fun i₁ i₂ heq ↦ by
  let r₁ := σ.symm ⟨j, i₁⟩; let r₂ := σ.symm ⟨j, i₂⟩
  have hY : normLensCoord k ((σ r₁).1.1 + 1) r₀ (X (σ r₁).1 (σ r₁).2) =
      normLensCoord k ((σ r₂).1.1 + 1) r₀ (X (σ r₂).1 (σ r₂).2) := by
    rw [σ.apply_symm_apply ⟨j, i₁⟩, σ.apply_symm_apply ⟨j, i₂⟩]
    exact congrArg (normLensCoord k (j.1 + 1) r₀) heq
  have hσ : (⟨j, i₁⟩ : LensIdx m) = ⟨j, i₂⟩ := by
    simpa [r₁, r₂] using congrArg σ (hX.2.injective hY)
  exact Fin.ext (congrArg (fun p : LensIdx m ↦ p.2.1) hσ)

/-- **Deterministic Spatial-Permutation Volume Theorem**: for every configuration
`X ∈ lensSimplexCell k r₀ m σ` in the non-overlapping regime, the $k$-hop path count on
$\bigcup_j \mathrm{range}(X_j)$ equals the discrete hypervolume `pathVolume m w` beneath the
lattice path `w = List.ofFn (fun r ↦ (σ r).1)`. -/
theorem kHopCount_iUnion_range_eq_pathVolume {k : ℕ} {r₀ : ℝ}
    (hk : 2 ≤ k) (hr_lo : 1 / (k : ℝ) < r₀) (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ))
    {m : Fin (k - 1) → ℕ} {σ : Fin (∑ j, m j) ≃ LensIdx m}
    {X : ∀ j : Fin (k - 1), Fin (m j) → ℝ} (hX : X ∈ lensSimplexCell k r₀ m σ) :
    kHopCount (⋃ j : Fin (k - 1), Set.range (X j)) r₀ k =
      pathVolume m (List.ofFn fun r ↦ (σ r).1) := by
  let S : Set ℝ := ⋃ j : Fin (k - 1), Set.range (X j)
  let w : List (Fin (k - 1)) := List.ofFn fun r ↦ (σ r).1
  have hw : w ∈ boxLatticePaths m := ofFn_fst_mem_boxLatticePaths m σ
  have hlen : w.length = ∑ j, m j := length_of_mem_boxLatticePaths hw
  have hcnt : ∀ j, w.count j = m j := mem_boxLatticePaths.mp hw
  have hS_inter : ∀ j : Fin (k - 1), S ∩ lens k (j.1 + 1) r₀ = Set.range (X j) := fun j ↦ by
    ext x; simp only [S, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_range]
    refine ⟨fun ⟨⟨j', i', hx⟩, hxl⟩ ↦ ?_, fun ⟨i, hx⟩ ↦ ⟨⟨j, i, hx⟩, hx ▸ hX.1 j i⟩⟩
    by_cases hjj : j' = j
    · subst hjj; exact ⟨i', hx⟩
    · exact absurd hxl <| Set.disjoint_left.mp
        (disjoint_lens_of_ne hk hr_lo hr_hi (by omega) (by omega) (by omega) (by omega)
          (fun h ↦ hjj (Fin.ext (Nat.add_right_cancel h)))) (hx ▸ hX.1 j' i')
  let pos (j : Fin (k - 1)) (t : Fin (m j)) : Fin (∑ j', m j') := (baseEquiv hw).symm ⟨j, t⟩
  have hpos_val : ∀ j t, (pos j t).1 = nthOccurrence j w t.1 := fun _ _ ↦ rfl
  have hσ_pos_fst : ∀ j t, (σ (pos j t)).1 = j := fun j t ↦ by
    have hofFn : w[(pos j t).1]'(hlen.symm ▸ (pos j t).2) = (σ (pos j t)).1 := by simp [w]
    exact hofFn.symm.trans (getElem_nthOccurrence ((hcnt j).symm ▸ t.2))
  let val (j : Fin (k - 1)) (t : Fin (m j)) : ℝ := X (σ (pos j t)).1 (σ (pos j t)).2
  have hval_mem : ∀ j t, val j t ∈ S ∩ lens k (j.1 + 1) r₀ := fun j t ↦ by
    rw [hS_inter j]; rcases hp : σ (pos j t) with ⟨j', i'⟩
    obtain rfl : j' = j := by simpa [hp] using hσ_pos_fst j t
    exact ⟨i', by dsimp only [val]; rw [hp]⟩
  let Y : Fin (∑ j', m j') → ℝ := fun r ↦ normLensCoord k ((σ r).1.1 + 1) r₀ (X (σ r).1 (σ r).2)
  have hval_norm : ∀ j t, normLensCoord k (j.1 + 1) r₀ (val j t) = Y (pos j t) := fun j t ↦ by
    simp only [val, Y, hσ_pos_fst j t]
  have hval_inj : ∀ j, Function.Injective (val j) := fun j t₁ t₂ heq ↦ by
    have hYeq : Y (pos j t₁) = Y (pos j t₂) := by rw [← hval_norm j t₁, ← hval_norm j t₂, heq]
    exact Fin.ext <| congrArg (fun p : LensIdx m ↦ p.2.1) <|
      (baseEquiv hw).symm.injective (hX.2.injective hYeq)
  have hval_surj : ∀ j, ∀ x ∈ S ∩ lens k (j.1 + 1) r₀, ∃ t : Fin (m j), val j t = x := by
    intro j x hx; rw [hS_inter j] at hx; obtain ⟨i, rfl⟩ := hx
    let r := σ.symm ⟨j, i⟩
    have hr_fst : (baseEquiv hw r).1 = j := by
      change w[r.1]'(hlen.symm ▸ r.2) = j
      have hofFn : w[r.1]'(hlen.symm ▸ r.2) = (σ r).1 := by simp [w]
      rw [hofFn, σ.apply_symm_apply]
    let t : Fin (m j) := Fin.cast (congrArg m hr_fst) (baseEquiv hw r).2
    have hbase : (⟨j, t⟩ : LensIdx m) = baseEquiv hw r := lensIdx_ext hr_fst.symm rfl
    have hpos_r : pos j t = r := by simp [pos, hbase]
    exact ⟨t, by dsimp only [val]; rw [hpos_r, σ.apply_symm_apply]⟩
  have hadj_iff : ∀ (j : ℕ) (hj : j + 1 < k - 1) (t₁ : Fin (m ⟨j, by omega⟩))
      (t₂ : Fin (m ⟨j + 1, hj⟩)), val ⟨j + 1, hj⟩ t₂ - val ⟨j, by omega⟩ t₁ < r₀ ↔
        nthOccurrence ⟨j, by omega⟩ w t₁.1 < nthOccurrence ⟨j + 1, hj⟩ w t₂.1 := fun j hj t₁ t₂ ↦ by
    have hx := (hval_mem ⟨j, by omega⟩ t₁).2; have hy := (hval_mem ⟨j + 1, hj⟩ t₂).2
    have hlt_xy := lens_lt_of_lt hk hr_lo hr_hi (by omega) (by omega : j + 1 < (j + 1) + 1)
      (by omega) _ hx _ hy
    have h1 := abs_sub_lt_iff_normLensCoord_lt (j := j + 1) hk hr_lo hr_hi (by omega) (by omega)
      hx hy
    rw [abs_of_pos (sub_pos.mpr hlt_xy)] at h1
    have hn1 : normLensCoord k (j + 1) r₀ (val ⟨j, by omega⟩ t₁) = Y (pos ⟨j, by omega⟩ t₁) :=
      hval_norm ⟨j, by omega⟩ t₁
    have hn2 : normLensCoord k ((j + 1) + 1) r₀ (val ⟨j + 1, hj⟩ t₂) = Y (pos ⟨j + 1, hj⟩ t₂) :=
      hval_norm ⟨j + 1, hj⟩ t₂
    rw [h1, hn1, hn2, hX.2.lt_iff_lt, Fin.lt_def, hpos_val, hpos_val]
  let invVal (j : Fin (k - 1)) (z : ℝ) (hz : z ∈ S ∩ lens k (j.1 + 1) r₀) : Fin (m j) :=
    Classical.choose (hval_surj j z hz)
  have hinvVal : ∀ j z hz, val j (invVal j z hz) = z := fun j z hz ↦
    Classical.choose_spec (hval_surj j z hz)
  let chainEquiv : {c : Fin (k - 1) → ℕ // c ∈ cellsUnderPath m w} ≃
      {x : Fin (k - 1) → ℝ // (∀ j : Fin (k - 1), x j ∈ S ∩ lens k (j.1 + 1) r₀) ∧
        ∀ (j : ℕ) (hj : j + 1 < k - 1), x ⟨j + 1, hj⟩ - x ⟨j, by omega⟩ < r₀} :=
    { toFun := fun c ↦ ⟨fun j ↦ val j ⟨c.1 j, (mem_cellsUnderPath.mp c.2).1 j⟩,
        ⟨fun j ↦ hval_mem j _, fun j hj ↦ (hadj_iff j hj _ _).mpr <|
          (mem_cellsUnderPath_iff_nthOccurrence hw |>.mp c.2).2
            ⟨j, by omega⟩ ⟨j + 1, hj⟩ (by simp [Fin.lt_def])⟩⟩
      invFun := fun x ↦ ⟨fun j ↦ (invVal j (x.1 j) (x.2.1 j)).1, by
        rw [mem_cellsUnderPath_iff_nthOccurrence hw]
        refine ⟨fun j ↦ (invVal j (x.1 j) (x.2.1 j)).2, ?_⟩
        let g : Fin (k - 1) → ℕ := fun u ↦ nthOccurrence u w (invVal u (x.1 u) (x.2.1 u)).1
        have hstep : ∀ (u : ℕ) (hu : u + 1 < k - 1), g ⟨u, by omega⟩ < g ⟨u + 1, hu⟩ :=
          fun u hu ↦ by
            dsimp only [g]
            rw [← hadj_iff u hu, hinvVal ⟨u, by omega⟩ (x.1 _) (x.2.1 _),
              hinvVal ⟨u + 1, hu⟩ (x.1 _) (x.2.1 _)]; exact x.2.2 u hu
        have htrans : ∀ (u d : ℕ) (hv : u + (d + 1) < k - 1),
            g ⟨u, by omega⟩ < g ⟨u + (d + 1), hv⟩ := fun u d ↦ by
          induction d with
          | zero => exact fun hv ↦ hstep u hv
          | succ d ih => exact fun hv ↦ lt_trans (ih (by omega)) (hstep (u + (d + 1)) (by omega))
        intro u v huv
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (Fin.lt_def.mp huv)
        have hv' : u.1 + (d + 1) < k - 1 := by have := v.isLt; omega
        have hgoal := htrans u.1 d hv'
        rwa [show (⟨u.1, by omega⟩ : Fin (k - 1)) = u from Fin.ext rfl,
          show (⟨u.1 + (d + 1), hv'⟩ : Fin (k - 1)) = v from Fin.ext (by dsimp; omega)] at hgoal⟩
      left_inv := fun c ↦ Subtype.ext <| funext fun j ↦
        congrArg Fin.val (hval_inj j (hinvVal j _ (hval_mem j _)))
      right_inv := fun x ↦ Subtype.ext <| funext fun j ↦ hinvVal j (x.1 j) (x.2.1 j) }
  rw [pathVolume_def, ← Set.ncard_coe_finset (cellsUnderPath m w)]
  exact Set.ncard_congr' ((kHopPathsEquivLensChains S hk hr_lo hr_hi).trans chainEquiv.symm)

/-! #### Uniform lens measure, product sample measure, and fixed-count laws -/

/-- Normalized uniform probability measure on `lens k j r₀` of width $k r_0 - 1$. -/
noncomputable def uniformLensMeasure (k j : ℕ) (r₀ : ℝ) : Measure ℝ :=
  (ENNReal.ofReal ((k : ℝ) * r₀ - 1))⁻¹ • (volume : Measure ℝ).restrict (lens k j r₀)
/-- Definitional unfolding of `uniformLensMeasure`. -/
theorem uniformLensMeasure_def (k j : ℕ) (r₀ : ℝ) : uniformLensMeasure k j r₀ =
    (ENNReal.ofReal ((k : ℝ) * r₀ - 1))⁻¹ • (volume : Measure ℝ).restrict (lens k j r₀) := by rfl

/-- In the non-overlapping regime, `uniformLensMeasure k j r₀` is a probability measure for every
$1 \le j \le k - 1$. -/
theorem isProbabilityMeasure_uniformLensMeasure {k j : ℕ} {r₀ : ℝ}
    (hk : 2 ≤ k) (hr_lo : 1 / (k : ℝ) < r₀) (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ))
    (hj1 : 1 ≤ j) (hj2 : j ≤ k - 1) : IsProbabilityMeasure (uniformLensMeasure k j r₀) :=
  isProbabilityMeasure_iff.mpr <| by
    rw [uniformLensMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      volume_lens hk hr_lo hr_hi hj1 hj2]
    exact ENNReal.inv_mul_cancel
      (ENNReal.ofReal_pos.mpr (lens_width_pos (by omega) hr_lo)).ne' ENNReal.ofReal_ne_top

/-- Rescaling `uniformLensMeasure k j r₀` by $k r_0 - 1$ recovers Lebesgue measure restricted to
`lens k j r₀`. -/
theorem smul_uniformLensMeasure {k : ℕ} (j : ℕ) {r₀ : ℝ}
    (hk : 1 ≤ k) (hr_lo : 1 / (k : ℝ) < r₀) :
    ENNReal.ofReal ((k : ℝ) * r₀ - 1) • uniformLensMeasure k j r₀ =
      (volume : Measure ℝ).restrict (lens k j r₀) := by
  rw [uniformLensMeasure_def, smul_smul,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (lens_width_pos hk hr_lo)).ne'
      ENNReal.ofReal_ne_top, one_smul]
/-- `uniformLensMeasure k j r₀` is absolutely continuous with respect to Lebesgue measure. -/
theorem uniformLensMeasure_absolutelyContinuous_volume (k j : ℕ) (r₀ : ℝ) :
    uniformLensMeasure k j r₀ ≪ (volume : Measure ℝ) := by
  rw [uniformLensMeasure_def]; exact (Measure.restrict_le_self.absolutelyContinuous).smul_left _

/-- `normLensCoord k j r₀` pushes `uniformLensMeasure k j r₀` forward to Lebesgue measure
restricted to the open unit interval $(0, 1)$. -/
theorem measurePreserving_normLensCoord {k j : ℕ} {r₀ : ℝ}
    (hk : 2 ≤ k) (hr_lo : 1 / (k : ℝ) < r₀) (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ))
    (hj1 : 1 ≤ j) (hj2 : j ≤ k - 1) :
    MeasurePreserving (normLensCoord k j r₀) (uniformLensMeasure k j r₀)
      ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)) := by
  have hw := lens_width_pos (by omega : 1 ≤ k) hr_lo
  have hmeas : Measurable (normLensCoord k j r₀) := by
    rw [show normLensCoord k j r₀ = fun x ↦ ((j : ℝ) * r₀ - x) / ((k : ℝ) * r₀ - 1) from rfl]
    fun_prop
  refine ⟨hmeas, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hmeas hs, uniformLensMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply (hmeas hs), Measure.restrict_apply hs]
  have hinter : normLensCoord k j r₀ ⁻¹' s ∩ lens k j r₀ =
      normLensCoord k j r₀ ⁻¹' (s ∩ Set.Ioo (0 : ℝ) 1) := by
    ext x; simp [mem_lens_iff_normLensCoord_mem_Ioo hk hr_lo hr_hi hj1 hj2]
  have hcomp : normLensCoord k j r₀ ⁻¹' (s ∩ Set.Ioo (0 : ℝ) 1) = (fun x : ℝ ↦ (j : ℝ) * r₀ - x) ⁻¹'
      ((· * ((k : ℝ) * r₀ - 1)⁻¹) ⁻¹' (s ∩ Set.Ioo (0 : ℝ) 1)) := by
    ext x; simp [normLensCoord_def, div_eq_mul_inv]
  have hm_pre : MeasurableSet ((· * ((k : ℝ) * r₀ - 1)⁻¹) ⁻¹' (s ∩ Set.Ioo (0 : ℝ) 1)) :=
    (hs.inter measurableSet_Ioo).preimage (by fun_prop)
  rw [hinter, hcomp,
    (Measure.measurePreserving_sub_left (volume : Measure ℝ) ((j : ℝ) * r₀)).measure_preimage
      hm_pre.nullMeasurableSet,
    Real.volume_preimage_mul_right (inv_ne_zero hw.ne'), inv_inv, abs_of_pos hw, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hw).ne' ENNReal.ofReal_ne_top, one_mul]

/-- Product law on $\prod_{j : \mathrm{Fin}(k-1)} (\mathrm{Fin}(m_j) \to \mathbb{R})$ sampling $m_j$
i.i.d. uniform points independently in each lens `lens k (j + 1) r₀`. -/
noncomputable def fixedLensSampleMeasure (k : ℕ) (r₀ : ℝ) (m : Fin (k - 1) → ℕ) :
    Measure (∀ j : Fin (k - 1), Fin (m j) → ℝ) :=
  Measure.pi fun j ↦ Measure.pi fun _ : Fin (m j) ↦ uniformLensMeasure k (j.1 + 1) r₀
/-- Definitional unfolding of `fixedLensSampleMeasure`. -/
theorem fixedLensSampleMeasure_def (k : ℕ) (r₀ : ℝ) (m : Fin (k - 1) → ℕ) :
    fixedLensSampleMeasure k r₀ m =
      Measure.pi fun j ↦ Measure.pi fun _ : Fin (m j) ↦ uniformLensMeasure k (j.1 + 1) r₀ := by rfl
/-- `fixedLensSampleMeasure k r₀ m` is a probability measure in the non-overlapping regime. -/
theorem isProbabilityMeasure_fixedLensSampleMeasure {k : ℕ} {r₀ : ℝ}
    (hk : 2 ≤ k) (hr_lo : 1 / (k : ℝ) < r₀) (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ))
    (m : Fin (k - 1) → ℕ) : IsProbabilityMeasure (fixedLensSampleMeasure k r₀ m) := by
  let _ : ∀ j : Fin (k - 1), IsProbabilityMeasure (uniformLensMeasure k (j.1 + 1) r₀) := fun j ↦
    isProbabilityMeasure_uniformLensMeasure hk hr_lo hr_hi (by omega) (by omega)
  rw [fixedLensSampleMeasure_def]; infer_instance

private noncomputable def unitOpenMeasure : Measure ℝ :=
  (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)
private instance isProbabilityMeasure_unitOpenMeasure : IsProbabilityMeasure unitOpenMeasure :=
  isProbabilityMeasure_iff.mpr <| by
    rw [unitOpenMeasure, Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num
private theorem measurableSet_strictMono (N : ℕ) :
    MeasurableSet {y : Fin N → ℝ | StrictMono y} := by
  rw [show {y : Fin N → ℝ | StrictMono y} =
      ⋂ r₁ : Fin N, ⋂ r₂ : {r : Fin N // r₁ < r}, {y : Fin N → ℝ | y r₁ < y r₂.1} by
        ext y; simp [StrictMono]]
  exact MeasurableSet.iInter fun r₁ ↦ MeasurableSet.iInter fun r₂ ↦
    measurableSet_lt (measurable_pi_apply r₁) (measurable_pi_apply r₂.1)
private def stdOpenSimplex (N : ℕ) : Set (Fin N → ℝ) :=
  {y | (∀ r : Fin N, y r ∈ Set.Ioo (0 : ℝ) 1) ∧ StrictMono y}
private theorem measurableSet_stdOpenSimplex (N : ℕ) : MeasurableSet (stdOpenSimplex N) := by
  have h1 : MeasurableSet {y : Fin N → ℝ | ∀ r : Fin N, y r ∈ Set.Ioo (0 : ℝ) 1} := by
    rw [show {y : Fin N → ℝ | ∀ r : Fin N, y r ∈ Set.Ioo (0 : ℝ) 1} =
        ⋂ r : Fin N, (fun y : Fin N → ℝ ↦ y r) ⁻¹' Set.Ioo (0 : ℝ) 1 by ext y; simp]
    exact MeasurableSet.iInter fun r ↦ measurableSet_Ioo.preimage (measurable_pi_apply r)
  exact h1.inter (measurableSet_strictMono N)
private noncomputable def flatNormMap (k : ℕ) (r₀ : ℝ) (m : Fin (k - 1) → ℕ)
    (σ : Fin (∑ j, m j) ≃ LensIdx m) (X : ∀ j : Fin (k - 1), Fin (m j) → ℝ) :
    Fin (∑ j, m j) → ℝ := fun r ↦ normLensCoord k ((σ r).1.1 + 1) r₀ (X (σ r).1 (σ r).2)
private theorem measurable_flatNormMap (k : ℕ) (r₀ : ℝ) (m : Fin (k - 1) → ℕ)
    (σ : Fin (∑ j, m j) ≃ LensIdx m) : Measurable (flatNormMap k r₀ m σ) :=
  measurable_pi_iff.mpr fun r ↦ by
    have h2 : Measurable (normLensCoord k ((σ r).1.1 + 1) r₀) := by
      rw [show normLensCoord k ((σ r).1.1 + 1) r₀ =
          fun x ↦ ((((σ r).1.1 + 1 : ℕ) : ℝ) * r₀ - x) / ((k : ℝ) * r₀ - 1) from rfl]; fun_prop
    exact h2.comp ((measurable_pi_apply (σ r).2).comp (measurable_pi_apply (σ r).1))
private theorem lensSimplexCell_eq_preimage_stdOpenSimplex {k : ℕ} {r₀ : ℝ}
    (hk : 2 ≤ k) (hr_lo : 1 / (k : ℝ) < r₀) (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ))
    (m : Fin (k - 1) → ℕ) (σ : Fin (∑ j, m j) ≃ LensIdx m) :
    lensSimplexCell k r₀ m σ = flatNormMap k r₀ m σ ⁻¹' stdOpenSimplex (∑ j, m j) := by
  ext X
  simp only [mem_lensSimplexCell, Set.mem_preimage, stdOpenSimplex, Set.mem_ofPred_eq, flatNormMap]
  refine and_congr_left fun _ ↦ ⟨fun h r ↦ (mem_lens_iff_normLensCoord_mem_Ioo hk hr_lo hr_hi
    (by omega) (by omega)).mp (h (σ r).1 (σ r).2), fun h j i ↦ ?_⟩
  have hr := h (σ.symm ⟨j, i⟩); rw [σ.apply_symm_apply ⟨j, i⟩] at hr
  exact (mem_lens_iff_normLensCoord_mem_Ioo hk hr_lo hr_hi (by omega) (by omega)).mpr hr
private theorem measurePreserving_flatNormMap {k : ℕ} {r₀ : ℝ}
    (hk : 2 ≤ k) (hr_lo : 1 / (k : ℝ) < r₀) (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ))
    (m : Fin (k - 1) → ℕ) (σ : Fin (∑ j, m j) ≃ LensIdx m) :
    MeasurePreserving (flatNormMap k r₀ m σ) (fixedLensSampleMeasure k r₀ m)
      (Measure.pi fun _ : Fin (∑ j, m j) ↦ unitOpenMeasure) := by
  let μLens : ∀ (j : Fin (k - 1)) (_ : Fin (m j)), Measure ℝ :=
    fun j _ ↦ uniformLensMeasure k (j.1 + 1) r₀
  have instSF : ∀ j i, SigmaFinite (μLens j i) := fun j i ↦ by
    have : IsProbabilityMeasure (μLens j i) :=
      isProbabilityMeasure_uniformLensMeasure hk hr_lo hr_hi (by omega) (by omega)
    infer_instance
  have : ∀ p : LensIdx m, SigmaFinite (μLens p.1 p.2) := fun p ↦ instSF p.1 p.2
  have h1 := (@TauCeti.measurePreserving_piCurry (Fin (k - 1)) (fun j ↦ Fin (m j)) _ _
    (fun _ _ ↦ ℝ) _ μLens instSF).symm _
  have h2 : MeasurePreserving
      (fun (Z : LensIdx m → ℝ) (p : LensIdx m) ↦ normLensCoord k (p.1.1 + 1) r₀ (Z p))
      (Measure.pi fun p : LensIdx m ↦ μLens p.1 p.2)
      (Measure.pi fun _ : LensIdx m ↦ unitOpenMeasure) :=
    measurePreserving_pi _ _ fun p ↦
      measurePreserving_normLensCoord hk hr_lo hr_hi (by omega) (by omega)
  have h3 := (measurePreserving_piCongrLeft (fun _ : LensIdx m ↦ unitOpenMeasure) σ).symm _
  have hcomp := (h3.comp h2).comp h1
  have hfun : ((MeasurableEquiv.piCongrLeft (fun _ : LensIdx m ↦ ℝ) σ).symm ∘
      (fun (Z : LensIdx m → ℝ) (p : LensIdx m) ↦ normLensCoord k (p.1.1 + 1) r₀ (Z p))) ∘
      (MeasurableEquiv.piCurry (fun (j : Fin (k - 1)) (_ : Fin (m j)) ↦ ℝ)).symm =
      flatNormMap k r₀ m σ :=
    funext fun X ↦ funext fun r ↦ Equiv.piCongrLeft_symm_apply (fun _ : LensIdx m ↦ ℝ) σ
      (fun p : LensIdx m ↦ normLensCoord k (p.1.1 + 1) r₀ (X p.1 p.2)) r
  rwa [hfun] at hcomp

/-- Every simplex cell `lensSimplexCell k r₀ m σ` is Borel measurable. -/
theorem measurableSet_lensSimplexCell (k : ℕ) (r₀ : ℝ) (m : Fin (k - 1) → ℕ)
    (σ : Fin (∑ j, m j) ≃ LensIdx m) : MeasurableSet (lensSimplexCell k r₀ m σ) := by
  have h1 : MeasurableSet {X : ∀ j : Fin (k - 1), Fin (m j) → ℝ |
      ∀ j i, X j i ∈ lens k (j.1 + 1) r₀} := by
    rw [show {X : ∀ j : Fin (k - 1), Fin (m j) → ℝ | ∀ j i, X j i ∈ lens k (j.1 + 1) r₀} =
        ⋂ j : Fin (k - 1), ⋂ i : Fin (m j),
          (fun X : ∀ j' : Fin (k - 1), Fin (m j') → ℝ ↦ X j i) ⁻¹' lens k (j.1 + 1) r₀
        by ext X; simp]
    exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun i ↦
      (measurableSet_lens k (j.1 + 1) r₀).preimage
        ((measurable_pi_apply i).comp (measurable_pi_apply j))
  exact h1.inter ((measurableSet_strictMono (∑ j, m j)).preimage (measurable_flatNormMap k r₀ m σ))

private theorem strictMono_perm_eq_refl {N : ℕ} (τ : Equiv.Perm (Fin N)) (hτ : StrictMono τ) :
    τ = Equiv.refl (Fin N) := by
  have hle : ∀ {π : Equiv.Perm (Fin N)}, StrictMono π → ∀ (n : ℕ) (hn : n < N),
      n ≤ (π ⟨n, hn⟩).1 := by
    intro π hπ n
    induction n with
    | zero => exact fun _ ↦ Nat.zero_le _
    | succ n ih => exact fun hn ↦ Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hn))
        (Fin.lt_def.mp (hπ (Fin.lt_def.mpr (Nat.lt_succ_self n)))))
  have hsymm : StrictMono τ.symm := fun a b hab ↦ by
    by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hlt
    · exact hab.ne (τ.symm.injective heq).symm
    · exact not_lt_of_gt hab (by simpa using hτ hlt)
  ext r
  exact le_antisymm (by simpa using hle hsymm (τ r).1 (τ r).2) (hle hτ r.1 r.2)

/-- Open simplex cells `lensSimplexCell k r₀ m σ₁` and `lensSimplexCell k r₀ m σ₂` are disjoint
whenever `σ₁ ≠ σ₂`. -/
theorem disjoint_lensSimplexCell {k : ℕ} {r₀ : ℝ} {m : Fin (k - 1) → ℕ}
    {σ₁ σ₂ : Fin (∑ j, m j) ≃ LensIdx m} (hne : σ₁ ≠ σ₂) :
    Disjoint (lensSimplexCell k r₀ m σ₁) (lensSimplexCell k r₀ m σ₂) := by
  refine Set.disjoint_left.mpr fun X h1 h2 ↦ hne ?_
  let τ : Equiv.Perm (Fin (∑ j, m j)) := σ₁.trans σ₂.symm
  have hτ : StrictMono τ := fun a b hab ↦ by
    have hlt : flatNormMap k r₀ m σ₁ X a < flatNormMap k r₀ m σ₁ X b := h1.2 hab
    have ha : flatNormMap k r₀ m σ₁ X a = flatNormMap k r₀ m σ₂ X (τ a) := by
      dsimp only [flatNormMap, τ, Equiv.trans_apply]; rw [σ₂.apply_symm_apply]
    have hb : flatNormMap k r₀ m σ₁ X b = flatNormMap k r₀ m σ₂ X (τ b) := by
      dsimp only [flatNormMap, τ, Equiv.trans_apply]; rw [σ₂.apply_symm_apply]
    rw [ha, hb] at hlt; exact h2.2.lt_iff_lt.mp hlt
  ext r : 1
  simpa [τ] using congrArg σ₂ (congrFun (congrArg DFunLike.coe (strictMono_perm_eq_refl τ hτ)) r)

private theorem ae_mem_iUnion_stdOpenSimplex (N : ℕ) :
    ∀ᵐ y ∂(Measure.pi fun _ : Fin N ↦ unitOpenMeasure),
      ∃ τ : Equiv.Perm (Fin N), (y ∘ τ) ∈ stdOpenSimplex N := by
  let μN := Measure.pi fun _ : Fin N ↦ unitOpenMeasure
  have hae_mem : ∀ᵐ y ∂μN, ∀ r : Fin N, y r ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [ae_all_iff]; intro r; rw [ae_iff]
    change μN ((fun y : Fin N → ℝ ↦ y r) ⁻¹' (Set.Ioo (0 : ℝ) 1)ᶜ) = 0
    rw [(measurePreserving_eval (fun _ : Fin N ↦ unitOpenMeasure) r).measure_preimage
      measurableSet_Ioo.compl.nullMeasurableSet, unitOpenMeasure,
      Measure.restrict_apply measurableSet_Ioo.compl, Set.compl_inter_self, measure_empty]
  have hae_ne : ∀ᵐ y ∂μN, ∀ r₁ r₂ : Fin N, r₁ ≠ r₂ → y r₁ ≠ y r₂ := by
    simp_rw [ae_all_iff]; intro r₁ r₂ hne
    have hmp := TauCeti.measurePreserving_eval_pair (fun _ : Fin N ↦ unitOpenMeasure) hne
    let diag : Set (ℝ × ℝ) := {q | q.1 = q.2}
    have hdiag_meas : MeasurableSet diag := measurableSet_eq_fun measurable_fst measurable_snd
    rw [ae_iff]; simp only [not_not]
    have hpre : {y : Fin N → ℝ | y r₁ = y r₂} = (fun y ↦ (y r₁, y r₂)) ⁻¹' diag := rfl
    rw [hpre, hmp.measure_preimage hdiag_meas.nullMeasurableSet, Measure.prod_apply hdiag_meas]
    have hzero : ∀ x : ℝ, unitOpenMeasure (Prod.mk x ⁻¹' diag) = 0 := fun x ↦ by
      rw [show Prod.mk x ⁻¹' diag = ({x} : Set ℝ) by ext z; simp [diag, eq_comm]]
      exact nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans_eq Real.volume_singleton)
    simp [hzero]
  exact (hae_mem.and hae_ne).mono fun y ⟨hmem, hne⟩ ↦
    let τ := Tuple.sort y
    have hinj : Function.Injective y := fun r₁ r₂ heq ↦ by by_contra h; exact hne r₁ r₂ h heq
    ⟨τ, fun r ↦ hmem (τ r),
      (Tuple.monotone_sort y).strictMono_of_injective (hinj.comp τ.injective)⟩

/-- Under `fixedLensSampleMeasure k r₀ m` in the non-overlapping regime, almost every configuration
lies in the union of the open simplex cells `⋃ σ, lensSimplexCell k r₀ m σ`. -/
theorem ae_mem_iUnion_lensSimplexCell {k : ℕ} {r₀ : ℝ}
    (hk : 2 ≤ k) (hr_lo : 1 / (k : ℝ) < r₀) (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ))
    (m : Fin (k - 1) → ℕ) :
    ∀ᵐ X ∂(fixedLensSampleMeasure k r₀ m),
      X ∈ ⋃ σ : Fin (∑ j, m j) ≃ LensIdx m, lensSimplexCell k r₀ m σ := by
  let e₀ : Fin (∑ j, m j) ≃ LensIdx m := (Fintype.equivFinOfCardEq (card_lensIdx m)).symm
  have hmp := measurePreserving_flatNormMap hk hr_lo hr_hi m e₀
  let good : Set (Fin (∑ j, m j) → ℝ) :=
    ⋃ τ : Equiv.Perm (Fin (∑ j, m j)), {y | (y ∘ τ) ∈ stdOpenSimplex (∑ j, m j)}
  have hgood_meas : MeasurableSet good := MeasurableSet.iUnion fun τ ↦
    (measurableSet_stdOpenSimplex _).preimage
      (measurable_pi_iff.mpr fun r ↦ measurable_pi_apply (τ r))
  have hgood_ae : ∀ᵐ y ∂(Measure.pi fun _ : Fin (∑ j, m j) ↦ unitOpenMeasure), y ∈ good := by
    simpa [good] using ae_mem_iUnion_stdOpenSimplex (∑ j, m j)
  have hpre_ae : ∀ᵐ X ∂(fixedLensSampleMeasure k r₀ m), flatNormMap k r₀ m e₀ X ∈ good := by
    rw [ae_iff] at hgood_ae ⊢
    change fixedLensSampleMeasure k r₀ m (flatNormMap k r₀ m e₀ ⁻¹' goodᶜ) = 0
    rwa [hmp.measure_preimage hgood_meas.compl.nullMeasurableSet]
  refine hpre_ae.mono fun X hX ↦ ?_
  simp only [good, Set.mem_iUnion, Set.mem_ofPred_eq] at hX
  obtain ⟨τ, hτ⟩ := hX
  exact Set.mem_iUnion.mpr ⟨τ.trans e₀,
    (lensSimplexCell_eq_preimage_stdOpenSimplex hk hr_lo hr_hi m (τ.trans e₀)).symm ▸ hτ⟩

/-- The union `⋃ σ, lensSimplexCell k r₀ m σ` has full probability `1` under
`fixedLensSampleMeasure k r₀ m`. -/
theorem measure_iUnion_lensSimplexCell {k : ℕ} {r₀ : ℝ}
    (hk : 2 ≤ k) (hr_lo : 1 / (k : ℝ) < r₀) (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ))
    (m : Fin (k - 1) → ℕ) :
    fixedLensSampleMeasure k r₀ m
        (⋃ σ : Fin (∑ j, m j) ≃ LensIdx m, lensSimplexCell k r₀ m σ) = 1 := by
  let _ := isProbabilityMeasure_fixedLensSampleMeasure hk hr_lo hr_hi m
  exact (prob_compl_eq_zero_iff (MeasurableSet.iUnion (measurableSet_lensSimplexCell k r₀ m))).mp
    (ae_iff.mp (ae_mem_iUnion_lensSimplexCell hk hr_lo hr_hi m))

/-- By coordinate exchangeability, every simplex cell `lensSimplexCell k r₀ m σ` has measure
$((( \sum_j m_j )! : \mathbb{R}_{\ge 0}^\infty))^{-1}$ under `fixedLensSampleMeasure k r₀ m`. -/
theorem measure_lensSimplexCell {k : ℕ} {r₀ : ℝ}
    (hk : 2 ≤ k) (hr_lo : 1 / (k : ℝ) < r₀) (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ))
    (m : Fin (k - 1) → ℕ) (σ : Fin (∑ j, m j) ≃ LensIdx m) :
    fixedLensSampleMeasure k r₀ m (lensSimplexCell k r₀ m σ) =
      (((∑ j, m j).factorial : ℝ≥0∞))⁻¹ := by
  let c := (Measure.pi fun _ : Fin (∑ j, m j) ↦ unitOpenMeasure) (stdOpenSimplex (∑ j, m j))
  have heq : ∀ σ' : Fin (∑ j, m j) ≃ LensIdx m,
      fixedLensSampleMeasure k r₀ m (lensSimplexCell k r₀ m σ') = c := fun σ' ↦ by
    rw [lensSimplexCell_eq_preimage_stdOpenSimplex hk hr_lo hr_hi m σ',
      (measurePreserving_flatNormMap hk hr_lo hr_hi m σ').measure_preimage
        (measurableSet_stdOpenSimplex _).nullMeasurableSet]
  have hunion := measure_iUnion_lensSimplexCell hk hr_lo hr_hi m
  rw [measure_iUnion (fun _ _ hne ↦ disjoint_lensSimplexCell hne)
    (measurableSet_lensSimplexCell k r₀ m), tsum_fintype,
    Finset.sum_congr rfl fun σ' _ ↦ heq σ', Finset.sum_const, Finset.card_univ,
    Fintype.card_equiv σ, Fintype.card_fin, nsmul_eq_mul] at hunion
  exact heq σ ▸ ENNReal.eq_inv_of_mul_eq_one_left (mul_comm c _ ▸ hunion)

/-- Real-valued probability of each open simplex cell `lensSimplexCell k r₀ m σ` equals
$1 / (\sum_j m_j)!$. -/
theorem measureReal_lensSimplexCell {k : ℕ} {r₀ : ℝ}
    (hk : 2 ≤ k) (hr_lo : 1 / (k : ℝ) < r₀) (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ))
    (m : Fin (k - 1) → ℕ) (σ : Fin (∑ j, m j) ≃ LensIdx m) :
    (fixedLensSampleMeasure k r₀ m).real (lensSimplexCell k r₀ m σ) =
      1 / ((∑ j, m j).factorial : ℝ) := by
  rw [Measure.real, measure_lensSimplexCell hk hr_lo hr_hi m σ, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, one_div]

/-- For every lattice path `w ∈ boxLatticePaths m`, exactly $\prod_j (m_j)!$ bijections
`σ : Fin (∑ j, m j) ≃ LensIdx m` satisfy `List.ofFn (fun r ↦ (σ r).1) = w`. -/
theorem card_filter_ofFn_eq_prod_factorial {d : ℕ} {m : Fin d → ℕ} {w : List (Fin d)}
    (hw : w ∈ boxLatticePaths m) :
    ((Finset.univ : Finset (Fin (∑ j, m j) ≃ LensIdx m)).filter
        fun σ ↦ List.ofFn (fun r ↦ (σ r).1) = w).card =
      ∏ j : Fin d, (m j).factorial := by
  let e₀ := baseEquiv hw
  have hlen : w.length = ∑ j, m j := length_of_mem_boxLatticePaths hw
  have he₀_word : ∀ r : Fin (∑ j, m j), (e₀ r).1 = w[r.1]'(hlen.symm ▸ r.2) := fun _ ↦ rfl
  have hiff : ∀ σ : Fin (∑ j, m j) ≃ LensIdx m,
      List.ofFn (fun r ↦ (σ r).1) = w ↔ ∀ r, (σ r).1 = (e₀ r).1 := fun σ ↦ by
    refine ⟨fun h r ↦ ?_, fun h ↦ List.ext_getElem (by simp [hlen]) fun n hn1 _ ↦ ?_⟩
    · have hget : (List.ofFn fun r : Fin (∑ j, m j) ↦ (σ r).1)[r.1]'(by simp) =
          w[r.1]'(hlen.symm ▸ r.2) := by simp [h]
      simpa [he₀_word] using hget
    · simp only [List.getElem_ofFn, h ⟨n, by simpa using hn1⟩, he₀_word]
  let fiberEquiv :
      {σ : Fin (∑ j, m j) ≃ LensIdx m // List.ofFn (fun r ↦ (σ r).1) = w} ≃
      (∀ j : Fin d, Equiv.Perm (Fin (m j))) :=
    { toFun := fun ⟨σ, hσ⟩ ↦
        let π : Equiv.Perm (LensIdx m) := e₀.symm.trans σ
        have hπ : ∀ p : LensIdx m, (π p).1 = p.1 := fun p ↦ by
          change (σ (e₀.symm p)).1 = p.1
          rw [(hiff σ).mp hσ (e₀.symm p), e₀.apply_symm_apply]
        have hπ_symm : ∀ p : LensIdx m, (π.symm p).1 = p.1 := fun p ↦ by
          have := hπ (π.symm p); rw [π.apply_symm_apply] at this; exact this.symm
        fun j ↦
          { toFun := fun i ↦ Fin.cast (congrArg m (hπ ⟨j, i⟩)) (π ⟨j, i⟩).2
            invFun := fun i ↦ Fin.cast (congrArg m (hπ_symm ⟨j, i⟩)) (π.symm ⟨j, i⟩).2
            left_inv := fun i ↦ by
              let k := Fin.cast (congrArg m (hπ ⟨j, i⟩)) (π ⟨j, i⟩).2
              have h1 : (⟨j, k⟩ : LensIdx m) = π ⟨j, i⟩ := lensIdx_ext (hπ ⟨j, i⟩).symm rfl
              exact Fin.ext (congrArg (fun p : LensIdx m ↦ p.2.1)
                ((congrArg π.symm h1).trans (π.symm_apply_apply ⟨j, i⟩)))
            right_inv := fun i ↦ by
              let k := Fin.cast (congrArg m (hπ_symm ⟨j, i⟩)) (π.symm ⟨j, i⟩).2
              have h1 : (⟨j, k⟩ : LensIdx m) = π.symm ⟨j, i⟩ :=
                lensIdx_ext (hπ_symm ⟨j, i⟩).symm rfl
              exact Fin.ext (congrArg (fun p : LensIdx m ↦ p.2.1)
                ((congrArg π h1).trans (π.apply_symm_apply ⟨j, i⟩))) }
      invFun := fun τ ↦ ⟨e₀.trans (Equiv.sigmaCongrRight τ), (hiff _).mpr fun _ ↦ rfl⟩
      left_inv := fun ⟨σ, hσ⟩ ↦ Subtype.ext <| Equiv.ext fun r ↦ by
        have hv : (σ (e₀.symm (e₀ r))).2.1 = (σ r).2.1 :=
          congrArg (fun p : LensIdx m ↦ p.2.1) (congrArg σ (e₀.symm_apply_apply r))
        exact lensIdx_ext ((hiff σ).mp hσ r).symm hv
      right_inv := fun τ ↦ funext fun j ↦ Equiv.ext fun i ↦
        Fin.ext (congrArg (fun p : LensIdx m ↦ p.2.1)
          (congrArg (Equiv.sigmaCongrRight τ) (e₀.apply_symm_apply ⟨j, i⟩))) }
  rw [← Fintype.card_coe,
    Fintype.card_congr ((Equiv.subtypeEquivRight fun _ ↦ by simp).trans fiberEquiv),
    Fintype.card_pi]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [Fintype.card_perm, Fintype.card_fin]

/-- Under `fixedLensSampleMeasure k r₀ m` in the non-overlapping regime, almost surely for every
lens $j$, `Set.range (X j)` has cardinality `m j` and lies inside `lens k (j + 1) r₀`. -/
theorem ae_ncard_range_fixedLensSampleMeasure {k : ℕ} {r₀ : ℝ}
    (hk : 2 ≤ k) (hr_lo : 1 / (k : ℝ) < r₀) (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ))
    (m : Fin (k - 1) → ℕ) :
    ∀ᵐ X ∂(fixedLensSampleMeasure k r₀ m),
      ∀ j : Fin (k - 1),
        (Set.range (X j)).ncard = m j ∧ Set.range (X j) ⊆ lens k (j.1 + 1) r₀ := by
  refine (ae_mem_iUnion_lensSimplexCell hk hr_lo hr_hi m).mono fun X hX j ↦ ?_
  obtain ⟨σ, hXσ⟩ := Set.mem_iUnion.mp hX
  exact ⟨by rw [Set.ncard_range_of_injective (injective_coord_of_mem_lensSimplexCell hXσ j),
    Nat.card_fin], by rintro _ ⟨i, rfl⟩; exact hXσ.1 j i⟩

private theorem prod_factorial_div_sum_factorial {d : ℕ} (m : Fin d → ℕ) :
    ((∏ j : Fin d, (m j).factorial : ℕ) : ℝ) / ((∑ j : Fin d, m j).factorial : ℝ) =
      1 / (Nat.multinomial Finset.univ m : ℝ) := by
  have hmult : ((∏ j : Fin d, (m j).factorial : ℕ) : ℝ) *
      (Nat.multinomial Finset.univ m : ℝ) = ((∑ j : Fin d, m j).factorial : ℝ) := by
    exact_mod_cast Nat.multinomial_spec Finset.univ m
  have hP_pos : (0 : ℝ) < ((∏ j : Fin d, (m j).factorial : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos fun j _ ↦ Nat.factorial_pos (m j)
  have hM_pos : (0 : ℝ) < (Nat.multinomial Finset.univ m : ℝ) := by
    exact_mod_cast Nat.multinomial_pos Finset.univ m
  rw [← hmult]; field_simp [hP_pos.ne', hM_pos.ne']

private theorem ae_comp_kHopCount_eq_sum_indicator {α : Type*} [AddCommMonoid α]
    {k : ℕ} {r₀ : ℝ} (hk : 2 ≤ k) (hr_lo : 1 / (k : ℝ) < r₀)
    (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ)) (m : Fin (k - 1) → ℕ) (g : ℕ → α) :
    (fun X : ∀ j : Fin (k - 1), Fin (m j) → ℝ ↦
        g (kHopCount (⋃ j, Set.range (X j)) r₀ k)) =ᵐ[fixedLensSampleMeasure k r₀ m]
      fun X ↦ ∑ σ : (Fin (∑ j, m j) ≃ LensIdx m),
        (lensSimplexCell k r₀ m σ).indicator
          (fun _ ↦ g (pathVolume m (List.ofFn fun r ↦ (σ r).1))) X := by
  refine (ae_mem_iUnion_lensSimplexCell hk hr_lo hr_hi m).mono fun X hX ↦ ?_
  dsimp only
  obtain ⟨σ₀, hX₀⟩ := Set.mem_iUnion.mp hX
  rw [Finset.sum_eq_single σ₀ (fun σ _ hne ↦ Set.indicator_of_notMem
      (fun hσ ↦ Set.disjoint_left.mp (disjoint_lensSimplexCell hne) hσ hX₀) _)
      (fun h ↦ absurd (Finset.mem_univ σ₀) h),
    Set.indicator_of_mem hX₀, kHopCount_iUnion_range_eq_pathVolume hk hr_lo hr_hi hX₀]

/-- **Fixed-Count Distribution of $\sigma_k$**: in the non-overlapping regime, under
`fixedLensSampleMeasure k r₀ m`, the probability of observing $n$ simple $k$-hop paths equals the
fraction of box lattice paths in `boxLatticePaths m` enclosing discrete hypervolume $n$. -/
theorem prob_fixedLensSampleMeasure_kHopCount_eq {k : ℕ} {r₀ : ℝ}
    (hk : 2 ≤ k) (hr_lo : 1 / (k : ℝ) < r₀) (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ))
    (m : Fin (k - 1) → ℕ) (n : ℕ) :
    (fixedLensSampleMeasure k r₀ m).real
        {X | kHopCount (⋃ j, Set.range (X j)) r₀ k = n} =
      (((boxLatticePaths m).filter fun w ↦ pathVolume m w = n).card : ℝ) /
        (Nat.multinomial Finset.univ m : ℝ) := by
  let μ := fixedLensSampleMeasure k r₀ m
  let _ := isProbabilityMeasure_fixedLensSampleMeasure hk hr_lo hr_hi m
  let Sn : Finset (Fin (∑ j, m j) ≃ LensIdx m) :=
    Finset.univ.filter fun σ ↦ pathVolume m (List.ofFn fun r ↦ (σ r).1) = n
  let A : Set (∀ j : Fin (k - 1), Fin (m j) → ℝ) :=
    {X | kHopCount (⋃ j, Set.range (X j)) r₀ k = n}
  let B : Set (∀ j : Fin (k - 1), Fin (m j) → ℝ) := ⋃ σ ∈ Sn, lensSimplexCell k r₀ m σ
  have hae : A =ᵐ[μ] B := (ae_mem_iUnion_lensSimplexCell hk hr_lo hr_hi m).mono fun X hX ↦ by
    obtain ⟨σ₀, hX₀⟩ := Set.mem_iUnion.mp hX
    have huniq : ∀ σ, X ∈ lensSimplexCell k r₀ m σ ↔ σ = σ₀ := fun σ ↦
      ⟨fun hσ ↦ by by_contra hne; exact Set.disjoint_left.mp (disjoint_lensSimplexCell hne) hσ hX₀,
        fun h ↦ h ▸ hX₀⟩
    have hiff : X ∈ A ↔ X ∈ B := by
      simp [A, B, Sn, huniq, kHopCount_iUnion_range_eq_pathVolume hk hr_lo hr_hi hX₀]
    exact hiff
  have hB_val : μ B = (Sn.card : ℝ≥0∞) * (((∑ j, m j).factorial : ℝ≥0∞))⁻¹ := by
    rw [measure_biUnion_finset (fun _ _ _ _ hne ↦ disjoint_lensSimplexCell hne)
      (fun σ _ ↦ measurableSet_lensSimplexCell k r₀ m σ),
      Finset.sum_congr rfl fun σ _ ↦ measure_lensSimplexCell hk hr_lo hr_hi m σ,
      Finset.sum_const, nsmul_eq_mul]
  have hSn_card : Sn.card =
      ((boxLatticePaths m).filter fun w ↦ pathVolume m w = n).card *
        ∏ j : Fin (k - 1), (m j).factorial := by
    rw [Finset.card_eq_sum_card_fiberwise (t := (boxLatticePaths m).filter fun w ↦
      pathVolume m w = n) fun σ hσ ↦ Finset.mem_filter.mpr
        ⟨ofFn_fst_mem_boxLatticePaths m σ, (Finset.mem_filter.mp hσ).2⟩]
    have hfib : ∀ w ∈ (boxLatticePaths m).filter (fun w ↦ pathVolume m w = n),
        (Sn.filter fun σ ↦ List.ofFn (fun r ↦ (σ r).1) = w).card =
          ∏ j : Fin (k - 1), (m j).factorial := fun w hw ↦ by
      obtain ⟨hw_mem, hw_vol⟩ := Finset.mem_filter.mp hw
      have heq_f : Sn.filter (fun σ ↦ List.ofFn (fun r ↦ (σ r).1) = w) =
          Finset.univ.filter (fun σ ↦ List.ofFn (fun r ↦ (σ r).1) = w) := by
        ext σ; simp only [Sn, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.symm ▸ hw_vol, h⟩⟩
      rw [heq_f, card_filter_ofFn_eq_prod_factorial hw_mem]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  rw [show μ.real A = μ.real B by rw [Measure.real, Measure.real, measure_congr hae],
    Measure.real, hB_val, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, hSn_card, Nat.cast_mul, mul_assoc, ← div_eq_mul_inv,
    prod_factorial_div_sum_factorial, mul_one_div]

/-- **Fixed-Count Probability Generating Function of $\sigma_k$**: in the non-overlapping regime,
for any $q \in \mathbb{R}$, the expectation of $q^{\sigma_k}$ under `fixedLensSampleMeasure k r₀ m`
equals $\binom{\sum m_j}{m_0, \dots, m_{k-2}}^{-1} \sum_{w \in \mathcal{P}(m)} q^{V(w)}$. -/
theorem integral_fixedLensSampleMeasure_pow_kHopCount {k : ℕ} {r₀ : ℝ}
    (hk : 2 ≤ k) (hr_lo : 1 / (k : ℝ) < r₀) (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ))
    (m : Fin (k - 1) → ℕ) (q : ℝ) :
    ∫ X, q ^ kHopCount (⋃ j, Set.range (X j)) r₀ k
        ∂(fixedLensSampleMeasure k r₀ m) =
      (1 / (Nat.multinomial Finset.univ m : ℝ)) *
        ∑ w ∈ boxLatticePaths m, q ^ pathVolume m w := by
  let μ := fixedLensSampleMeasure k r₀ m
  let _ := isProbabilityMeasure_fixedLensSampleMeasure hk hr_lo hr_hi m
  let term (σ : Fin (∑ j, m j) ≃ LensIdx m) (X : ∀ j : Fin (k - 1), Fin (m j) → ℝ) : ℝ :=
    (lensSimplexCell k r₀ m σ).indicator
      (fun _ ↦ q ^ pathVolume m (List.ofFn fun r ↦ (σ r).1)) X
  have hint : ∀ σ ∈ (Finset.univ : Finset (Fin (∑ j, m j) ≃ LensIdx m)),
      Integrable (term σ) μ := fun σ _ ↦
    (integrable_indicator_iff (measurableSet_lensSimplexCell k r₀ m σ)).mpr integrableOn_const
  rw [integral_congr_ae (ae_comp_kHopCount_eq_sum_indicator hk hr_lo hr_hi m (q ^ ·)),
    integral_finsetSum Finset.univ hint]
  have heval : ∀ σ : Fin (∑ j, m j) ≃ LensIdx m, ∫ X, term σ X ∂μ =
      (1 / ((∑ j, m j).factorial : ℝ)) * q ^ pathVolume m (List.ofFn fun r ↦ (σ r).1) := fun σ ↦ by
    rw [show term σ = (lensSimplexCell k r₀ m σ).indicator
        (fun _ ↦ q ^ pathVolume m (List.ofFn fun r ↦ (σ r).1)) from rfl,
      integral_indicator_const _ (measurableSet_lensSimplexCell k r₀ m σ), smul_eq_mul,
      measureReal_lensSimplexCell hk hr_lo hr_hi m σ]
  simp_rw [heval, ← Finset.mul_sum]
  rw [← Finset.sum_fiberwise_of_maps_to (t := boxLatticePaths m)
    fun σ _ ↦ ofFn_fst_mem_boxLatticePaths m σ]
  have hfib : ∀ w ∈ boxLatticePaths m,
      (∑ σ ∈ Finset.univ.filter (fun σ : Fin (∑ j, m j) ≃ LensIdx m ↦
          List.ofFn (fun r ↦ (σ r).1) = w),
        q ^ pathVolume m (List.ofFn fun r ↦ (σ r).1)) =
      ((∏ j : Fin (k - 1), (m j).factorial : ℕ) : ℝ) * q ^ pathVolume m w := fun w hw ↦ by
    rw [Finset.sum_congr rfl fun _ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2],
      Finset.sum_const, card_filter_ofFn_eq_prod_factorial hw, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hfib, ← Finset.mul_sum, ← mul_assoc, one_div_mul_eq_div,
    prod_factorial_div_sum_factorial]

/-- Almost-everywhere measurability of `X ↦ kHopCount (⋃ j, Set.range (X j)) r₀ k` under
`fixedLensSampleMeasure k r₀ m` in the non-overlapping regime. -/
theorem aemeasurable_kHopCount_fixedLensSampleMeasure {k : ℕ} {r₀ : ℝ}
    (hk : 2 ≤ k) (hr_lo : 1 / (k : ℝ) < r₀) (hr_hi : r₀ < 1 / ((k - 1 : ℕ) : ℝ))
    (m : Fin (k - 1) → ℕ) :
    AEMeasurable (fun X : ∀ j : Fin (k - 1), Fin (m j) → ℝ ↦
      kHopCount (⋃ j, Set.range (X j)) r₀ k) (fixedLensSampleMeasure k r₀ m) :=
  (Finset.measurable_sum Finset.univ fun σ _ ↦
    measurable_const.indicator (measurableSet_lensSimplexCell k r₀ m σ)).aemeasurable.congr
    (ae_comp_kHopCount_eq_sum_indicator hk hr_lo hr_hi m id).symm

end Papers.arxiv_2105_07731
