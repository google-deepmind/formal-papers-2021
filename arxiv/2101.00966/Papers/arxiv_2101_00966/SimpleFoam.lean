module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Klobusicky, "Markov models of
   coarsening in two-dimensional foams with edge rupture", arXiv:2101.00966 (v2),
   https://arxiv.org/abs/2101.00966, DOI: https://doi.org/10.1007/s00332-021-09696-3. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarOuterCycle
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarSurgery
public import PaperLib.Combinatorics.StructuralDecomposition.ThomassenPlanarMap
public import PaperLib.Computability.Complexity.PlanarVertexCover
public import PaperLib.Geometry.CirclePacking.Basic
public import PaperLib.Topology.SurfaceMappingClass.BrickGraph
public import PaperLib.Topology.SurfaceMappingClass.PlanarPolygonal

import PaperLib.Topology.JordanCurve.Enclosure
import PaperLib.Topology.Path.Arc
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Segment
import TauCeti.Analysis.Complex.PlaneSeparation.Inside

/-!
# Simple Foams in the Unit Square (`arXiv:2101.00966v2`, Section 2.1)

Formalizes Definition 1 (simple foams $\mathfrak{M}(S)$ in the unit square $S = [0,1]^2$) and the
geometric-to-combinatorial bridge underlying Section 2.1 of `arXiv:2101.00966v2`:

1. **Unit-square geometry**: `unitSquareBoundary`, its coordinate characterization, Jordan-curve
   property, and identification
   `TauCeti.filledHull unitSquareBoundary = TopologicalSpace.unitSquare`.
2. **Simple polygonal edge operations**: reversal `polyReverse`, endpoint concatenation
   `polyAppend`, signed shoelace sum `listShoelace` / `cycleShoelace`, and simplicity/trace
   preservation under degree-2 vertex smoothing.
3. **Simple foam embeddings (`IsSimpleFoamEmbedding`, `SimpleFoam`)**: finite connected trivalent
   simple graphs embedded in $S = [0,1]^2$ with $\partial S$ traced clockwise as the outer facial
   cycle of a `SimpleGraph.PlanarMap` and initial ray directions strictly ordered clockwise around
   every vertex via `PlanarPacking.ccwAngle`.
4. **Degree-2 interior smoothing (`interiorDegTwoReduce_outerCycle`)** and planar-drawing range
   transfer, complementing `ChenYuPlanar.degTwoReduce_outerCycle` for boundary vertices.

## Source correspondence

- `manuscript.tex:390-486` (Section 2.1, Definition 1): `unitSquareBoundary`, `initVec`,
  `cycleShoelace`, `IsSimpleFoamEmbedding`, `SimpleFoam`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2101_00966

open Bornology Complex Function Set SimpleGraph TauCeti
open scoped unitInterval

/-! ### 1. Unit Square Boundary and Enclosure -/

section UnitSquareGeometry

/-- The closed unit square `S = [0, 1]^2 ⊆ ℂ`, reusing `TopologicalSpace.unitSquare`. -/
abbrev unitSquare : Set ℂ := TopologicalSpace.unitSquare

/-- The open unit square `(0, 1)^2 ⊆ ℂ`, reusing `TopologicalSpace.openUnitSquare`. -/
abbrev openUnitSquare : Set ℂ := TopologicalSpace.openUnitSquare

/-- The boundary `∂S` of the unit square `S = [0, 1]^2`. -/
noncomputable def unitSquareBoundary : Set ℂ := frontier TopologicalSpace.unitSquare

/-- Explicit unfolding of `unitSquareBoundary`. -/
theorem unitSquareBoundary_def :
    unitSquareBoundary = frontier TopologicalSpace.unitSquare := by rfl

private lemma isClosed_unitSquare : IsClosed unitSquare := by
  have hre : IsClosed {z : ℂ | z.re ∈ Icc (0 : ℝ) 1} := isClosed_Icc.preimage Complex.continuous_re
  have him : IsClosed {z : ℂ | z.im ∈ Icc (0 : ℝ) 1} := isClosed_Icc.preimage Complex.continuous_im
  exact hre.inter him

private lemma isOpen_openUnitSquare : IsOpen openUnitSquare := by
  have hre : IsOpen {z : ℂ | z.re ∈ Ioo (0 : ℝ) 1} := isOpen_Ioo.preimage Complex.continuous_re
  have him : IsOpen {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} := isOpen_Ioo.preimage Complex.continuous_im
  exact hre.inter him

private lemma interior_unitSquare_eq : interior unitSquare = openUnitSquare := by
  apply Subset.antisymm
  · intro z hz
    rw [mem_interior] at hz
    rcases hz with ⟨U, hUs, hUo, hzU⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUo z hzU
    have hzre0 : 0 < z.re := by
      have hmem : z - (r / 2 : ℝ) ∈ unitSquare := hUs (hball (by
        simp [Metric.mem_ball, abs_of_pos hr]; linarith))
      have := hmem.1.1
      simp only [sub_re, ofReal_re] at this
      linarith
    have hzre1 : z.re < 1 := by
      have hmem : z + (r / 2 : ℝ) ∈ unitSquare := hUs (hball (by
        simp [Metric.mem_ball, abs_of_pos hr]; linarith))
      have := hmem.1.2
      simp only [add_re, ofReal_re] at this
      linarith
    have hzim0 : 0 < z.im := by
      have hmem : z - ((r / 2 : ℝ) : ℂ) * Complex.I ∈ unitSquare := hUs (hball (by
        simp [Metric.mem_ball, abs_of_pos hr]; linarith))
      have := hmem.2.1
      simp only [sub_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
        add_zero] at this
      linarith
    have hzim1 : z.im < 1 := by
      have hmem : z + ((r / 2 : ℝ) : ℂ) * Complex.I ∈ unitSquare := hUs (hball (by
        simp [Metric.mem_ball, abs_of_pos hr]; linarith))
      have := hmem.2.2
      simp only [add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
        add_zero] at this
      linarith
    exact ⟨⟨hzre0, hzre1⟩, ⟨hzim0, hzim1⟩⟩
  · refine interior_maximal (fun z hz ↦ ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩)
      isOpen_openUnitSquare

/-- Coordinate characterization of `unitSquareBoundary`. -/
@[simp]
theorem mem_unitSquareBoundary_iff {z : ℂ} :
    z ∈ unitSquareBoundary ↔
      z ∈ unitSquare ∧ (z.re = 0 ∨ z.re = 1 ∨ z.im = 0 ∨ z.im = 1) := by
  rw [unitSquareBoundary_def, frontier, isClosed_unitSquare.closure_eq, interior_unitSquare_eq]
  simp only [mem_sdiff, TopologicalSpace.mem_unitSquare_iff,
    TopologicalSpace.mem_openUnitSquare_iff, mem_Icc, mem_Ioo]
  constructor
  · rintro ⟨⟨⟨h0r, hr1⟩, ⟨h0i, hi1⟩⟩, hnot⟩
    refine ⟨⟨⟨h0r, hr1⟩, ⟨h0i, hi1⟩⟩, ?_⟩
    by_contra hnone
    push Not at hnone
    rcases hnone with ⟨hr0, hr1', hi0, hi1'⟩
    exact hnot ⟨⟨lt_of_le_of_ne h0r (Ne.symm hr0), lt_of_le_of_ne hr1 hr1'⟩,
      ⟨lt_of_le_of_ne h0i (Ne.symm hi0), lt_of_le_of_ne hi1 hi1'⟩⟩
  · rintro ⟨hz, hbd⟩
    refine ⟨hz, ?_⟩
    rintro ⟨⟨h0r, hr1⟩, ⟨h0i, hi1⟩⟩
    rcases hbd with h | h | h | h <;> linarith

private lemma openUnitSquare_subset_unitSquare : openUnitSquare ⊆ unitSquare := fun _ hz ↦
  ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩

private lemma closure_openUnitSquare_eq : closure openUnitSquare = unitSquare := by
  apply Subset.antisymm
  · exact isClosed_unitSquare.closure_subset_iff.mpr openUnitSquare_subset_unitSquare
  · intro z hz
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := min (1 / 4) (ε / 4)
    have hδ : 0 < δ := lt_min (by norm_num) (by linarith)
    let x : ℝ := if z.re ≤ 1 / 2 then z.re + δ else z.re - δ
    let y : ℝ := if z.im ≤ 1 / 2 then z.im + δ else z.im - δ
    let w : ℂ := x + y * Complex.I
    have hwre : w.re = x := by simp [w]
    have hwim : w.im = y := by simp [w]
    have hxIoo : x ∈ Ioo (0 : ℝ) 1 := by
      have hδ4 : δ ≤ 1 / 4 := min_le_left _ _
      rcases hz.1 with ⟨h0, h1⟩
      dsimp only [x]
      split_ifs with h <;> constructor <;> linarith
    have hyIoo : y ∈ Ioo (0 : ℝ) 1 := by
      have hδ4 : δ ≤ 1 / 4 := min_le_left _ _
      rcases hz.2 with ⟨h0, h1⟩
      dsimp only [y]
      split_ifs with h <;> constructor <;> linarith
    refine ⟨w, ⟨hwre ▸ hxIoo, hwim ▸ hyIoo⟩, ?_⟩
    have hxw : |z.re - x| = δ := by
      dsimp only [x]
      split_ifs <;> simp [abs_of_pos hδ]
    have hyw : |z.im - y| = δ := by
      dsimp only [y]
      split_ifs <;> simp [abs_of_pos hδ]
    have hnorm : ‖z - w‖ ≤ |z.re - x| + |z.im - y| := by
      have hre : (z - w).re = z.re - x := by simp [w]
      have him : (z - w).im = z.im - y := by simp [w]
      calc ‖z - w‖ ≤ |(z - w).re| + |(z - w).im| := Complex.norm_le_abs_re_add_abs_im _
        _ = |z.re - x| + |z.im - y| := by rw [hre, him]
    rw [dist_eq_norm]
    have hδε : δ ≤ ε / 4 := min_le_right _ _
    linarith

/-- `unitSquareBoundary` equals the frontier of `openUnitSquare`. -/
theorem frontier_openUnitSquare_eq : frontier openUnitSquare = unitSquareBoundary := by
  rw [unitSquareBoundary_def, frontier, frontier, closure_openUnitSquare_eq,
    isOpen_openUnitSquare.interior_eq, isClosed_unitSquare.closure_eq, interior_unitSquare_eq]

private def sqPts : Fin 4 → ℂ
  | 0 => 0
  | 1 => 1
  | 2 => 1 + Complex.I
  | 3 => Complex.I

private lemma sqPts_inj : Function.Injective sqPts := by
  intro a b h
  fin_cases a <;> fin_cases b <;> dsimp only at h
  all_goals
    first
    | rfl
    | (exfalso; have hre := congrArg Complex.re h; have him := congrArg Complex.im h
       simp [sqPts] at hre him)

private def sqCycleAdj (a b : Fin 4) : Prop :=
  b = a + 1 ∨ a = b + 1

private def sqCycleGraph : SimpleGraph (Fin 4) where
  Adj := sqCycleAdj
  symm := ⟨fun _ _ h ↦ Or.symm h⟩
  loopless := ⟨fun a h ↦ by fin_cases a <;> dsimp only at h <;> simp [sqCycleAdj] at h⟩

private noncomputable def sqPath : ∀ ⦃a b : Fin 4⦄, sqCycleGraph.Adj a b → Path (sqPts a) (sqPts b)
  | a, b, _ => TauCeti.complexSegmentPath (sqPts a) (sqPts b)

private lemma sqSeg_mem_unitSquareBoundary {z : ℂ} (i : Fin 4)
    (hz : z ∈ segment ℝ (sqPts i) (sqPts (i + 1))) : z ∈ unitSquareBoundary := by
  rw [segment_eq_image] at hz
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hz
  rw [mem_unitSquareBoundary_iff, TopologicalSpace.mem_unitSquare_iff]
  fin_cases i
  · refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, Or.inr (Or.inr (Or.inl ?_))⟩ <;>
      simp [sqPts, Complex.real_smul] <;> linarith
  · refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, Or.inr (Or.inl ?_)⟩ <;>
      simp [sqPts, Complex.real_smul] <;> linarith
  · refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, Or.inr (Or.inr (Or.inr ?_))⟩ <;>
      simp [sqPts, Complex.real_smul] <;> linarith
  · refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, Or.inl ?_⟩ <;>
      simp [sqPts, Complex.real_smul] <;> linarith

private lemma unitSquareBoundary_subset_sqUnion :
    unitSquareBoundary ⊆ ⋃ i : Fin 4, segment ℝ (sqPts i) (sqPts (i + 1)) := by
  intro z hz
  rw [mem_unitSquareBoundary_iff] at hz
  rcases hz with ⟨⟨⟨h0r, hr1⟩, ⟨h0i, hi1⟩⟩, hside⟩
  rw [mem_iUnion]
  rcases hside with hr0 | hr1' | hi0 | hi1'
  · refine ⟨3, ?_⟩
    rw [segment_eq_image]
    refine ⟨1 - z.im, ⟨by linarith, by linarith⟩, ?_⟩
    apply Complex.ext
    · simp [sqPts, Complex.real_smul, hr0]
    · simp [sqPts, Complex.real_smul]
  · refine ⟨1, ?_⟩
    rw [segment_eq_image]
    refine ⟨z.im, ⟨h0i, hi1⟩, ?_⟩
    apply Complex.ext
    · simp [sqPts, Complex.real_smul, hr1']
    · simp [sqPts, Complex.real_smul]
  · refine ⟨0, ?_⟩
    rw [segment_eq_image]
    refine ⟨z.re, ⟨h0r, hr1⟩, ?_⟩
    apply Complex.ext
    · simp [sqPts, Complex.real_smul]
    · simp [sqPts, Complex.real_smul, hi0]
  · refine ⟨2, ?_⟩
    rw [segment_eq_image]
    refine ⟨1 - z.re, ⟨by linarith, by linarith⟩, ?_⟩
    apply Complex.ext
    · simp [sqPts, Complex.real_smul]
    · simp [sqPts, Complex.real_smul, hi1']

private lemma mem_segment_sqPts_re_im {i : Fin 4} {z : ℂ}
    (hz : z ∈ segment ℝ (sqPts i) (sqPts (i + 1))) :
    match i with
    | 0 => z.im = 0 ∧ z.re ∈ Icc 0 1
    | 1 => z.re = 1 ∧ z.im ∈ Icc 0 1
    | 2 => z.im = 1 ∧ z.re ∈ Icc 0 1
    | 3 => z.re = 0 ∧ z.im ∈ Icc 0 1 := by
  rw [segment_eq_image] at hz
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hz
  fin_cases i
  · refine ⟨?_, ?_, ?_⟩ <;> simp [sqPts, Complex.real_smul] <;> linarith
  · refine ⟨?_, ?_, ?_⟩ <;> simp [sqPts, Complex.real_smul] <;> linarith
  · refine ⟨?_, ?_, ?_⟩ <;> simp [sqPts, Complex.real_smul] <;> linarith
  · refine ⟨?_, ?_, ?_⟩ <;> simp [sqPts, Complex.real_smul] <;> linarith

private lemma sqDrawing_isPlanarDrawing : sqCycleGraph.IsPlanarDrawing sqPts sqPath := by
  rw [SimpleGraph.isPlanarDrawing_iff]
  refine ⟨sqPts_inj, ?_, ?_, ?_, ?_⟩
  · intro u v huv
    exact TauCeti.injective_segmentPath fun h ↦ huv.ne (sqPts_inj h)
  · intro u v _
    dsimp only [sqPath]
    rw [TauCeti.range_segmentPath, TauCeti.range_segmentPath, segment_symm]
  · intro u v huv w hw
    rcases hw with ⟨t, ht, htw⟩
    have hzv : sqPts w ∈ segment ℝ (sqPts u) (sqPts v) := by
      rw [← TauCeti.range_segmentPath]
      exact ⟨t, htw⟩
    have hne : sqPts w ≠ sqPts u ∧ sqPts w ≠ sqPts v :=
      ⟨fun heq ↦ by
        have hinj := TauCeti.injective_segmentPath (fun h ↦ huv.ne (sqPts_inj h))
        have ht0 : t = 0 := hinj (htw.trans (heq.trans (TauCeti.complexSegmentPath (sqPts u)
          (sqPts v)).source.symm))
        exact (ne_of_gt ht.1) ht0,
       fun heq ↦ by
        have hinj := TauCeti.injective_segmentPath (fun h ↦ huv.ne (sqPts_inj h))
        have ht1 : t = 1 := hinj (htw.trans (heq.trans (TauCeti.complexSegmentPath (sqPts u)
          (sqPts v)).target.symm))
        exact (ne_of_lt ht.2) ht1⟩
    rcases huv with rfl | rfl
    · have h1 := mem_segment_sqPts_re_im hzv
      fin_cases u <;> fin_cases w <;> simp [sqPts] at h1 hne
    · rw [segment_symm] at hzv
      have h1 := mem_segment_sqPts_re_im hzv
      fin_cases v <;> fin_cases w <;> simp [sqPts] at h1 hne
  · intro u v u' v' huv huv' hne
    rw [Set.disjoint_left]
    rintro z ⟨t₁, ht₁, h1⟩ ⟨t₂, ht₂, h2⟩
    have helper : ∀ (a : Fin 4) (w : ℂ) (t : I), t ∈ Ioo (0 : I) 1 →
        TauCeti.complexSegmentPath (sqPts a) (sqPts (a + 1)) t = w →
        w ∈
          match a with
          | 0 => {q : ℂ | q.im = 0 ∧ 0 < q.re ∧ q.re < 1}
          | 1 => {q : ℂ | q.re = 1 ∧ 0 < q.im ∧ q.im < 1}
          | 2 => {q : ℂ | q.im = 1 ∧ 0 < q.re ∧ q.re < 1}
          | 3 => {q : ℂ | q.re = 0 ∧ 0 < q.im ∧ q.im < 1} := by
      intro a w t ht hw
      rw [← hw, TauCeti.complexSegmentPath_apply]
      have h0 : (0 : ℝ) < t := ht.1
      have h1 : (t : ℝ) < 1 := ht.2
      fin_cases a
      · exact ⟨by simp [sqPts, Complex.real_smul],
          by simpa [sqPts, Complex.real_smul] using h0,
          by simpa [sqPts, Complex.real_smul] using h1⟩
      · exact ⟨by simp [sqPts, Complex.real_smul],
          by simpa [sqPts, Complex.real_smul] using h0,
          by simpa [sqPts, Complex.real_smul] using h1⟩
      · exact ⟨by simp [sqPts, Complex.real_smul],
          by simpa [sqPts, Complex.real_smul] using sub_pos.mpr h1,
          by simpa [sqPts, Complex.real_smul] using sub_lt_self (1 : ℝ) h0⟩
      · exact ⟨by simp [sqPts, Complex.real_smul],
          by simpa [sqPts, Complex.real_smul] using sub_pos.mpr h1,
          by simpa [sqPts, Complex.real_smul] using sub_lt_self (1 : ℝ) h0⟩
    have hopen1 : ∀ (a b : Fin 4), sqCycleGraph.Adj a b →
        z = TauCeti.complexSegmentPath (sqPts a) (sqPts b) t₁ →
        (∃ i : Fin 4, s(a, b) = s(i, i + 1) ∧ z ∈
          match i with
          | 0 => {w : ℂ | w.im = 0 ∧ 0 < w.re ∧ w.re < 1}
          | 1 => {w : ℂ | w.re = 1 ∧ 0 < w.im ∧ w.im < 1}
          | 2 => {w : ℂ | w.im = 1 ∧ 0 < w.re ∧ w.re < 1}
          | 3 => {w : ℂ | w.re = 0 ∧ 0 < w.im ∧ w.im < 1}) := by
      intro a b hab hz
      rcases hab with rfl | rfl
      · exact ⟨a, rfl, helper a z t₁ ht₁ hz.symm⟩
      · refine ⟨b, Sym2.eq_swap, ?_⟩
        have hrev : TauCeti.complexSegmentPath (sqPts (b + 1)) (sqPts b) t₁ =
            TauCeti.complexSegmentPath (sqPts b) (sqPts (b + 1)) (σ t₁) := by
          apply Complex.ext <;> simp [TauCeti.complexSegmentPath_apply, Complex.real_smul] <;> ring
        have hσ : σ t₁ ∈ Ioo (0 : I) 1 := ⟨sub_pos.mpr ht₁.2, sub_lt_self _ ht₁.1⟩
        exact helper b z (σ t₁) hσ (hrev.symm.trans hz.symm)
    have hopen2 : ∀ (a b : Fin 4), sqCycleGraph.Adj a b →
        z = TauCeti.complexSegmentPath (sqPts a) (sqPts b) t₂ →
        (∃ i : Fin 4, s(a, b) = s(i, i + 1) ∧ z ∈
          match i with
          | 0 => {w : ℂ | w.im = 0 ∧ 0 < w.re ∧ w.re < 1}
          | 1 => {w : ℂ | w.re = 1 ∧ 0 < w.im ∧ w.im < 1}
          | 2 => {w : ℂ | w.im = 1 ∧ 0 < w.re ∧ w.re < 1}
          | 3 => {w : ℂ | w.re = 0 ∧ 0 < w.im ∧ w.im < 1}) := by
      intro a b hab hz
      rcases hab with rfl | rfl
      · exact ⟨a, rfl, helper a z t₂ ht₂ hz.symm⟩
      · refine ⟨b, Sym2.eq_swap, ?_⟩
        have hrev : TauCeti.complexSegmentPath (sqPts (b + 1)) (sqPts b) t₂ =
            TauCeti.complexSegmentPath (sqPts b) (sqPts (b + 1)) (σ t₂) := by
          apply Complex.ext <;> simp [TauCeti.complexSegmentPath_apply, Complex.real_smul] <;> ring
        have hσ : σ t₂ ∈ Ioo (0 : I) 1 := ⟨sub_pos.mpr ht₂.2, sub_lt_self _ ht₂.1⟩
        exact helper b z (σ t₂) hσ (hrev.symm.trans hz.symm)
    obtain ⟨i, hi_eq, hzi⟩ := hopen1 u v huv h1.symm
    obtain ⟨j, hj_eq, hzj⟩ := hopen2 u' v' huv' h2.symm
    have hij : i ≠ j := fun h ↦ hne (hi_eq.trans ((congrArg (fun k ↦ s(k, k + 1)) h).trans
      hj_eq.symm))
    fin_cases i <;> fin_cases j <;> simp at hij hzi hzj <;> linarith

/-- The boundary `unitSquareBoundary` of `[0, 1]^2` is a planar Jordan curve. -/
theorem isJordanCurve_unitSquareBoundary : IsJordanCurve unitSquareBoundary := by
  let C : List (Fin 4) := [0, 1, 2, 3]
  have hC : ChenYuPlanar.IsSimpleCycle sqCycleGraph C := by
    refine ⟨by decide, by decide, fun i hi ↦ ?_⟩
    rcases (by simp [C] at hi; omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      exact Or.inl (by decide +revert)
  have hcurve : ChenYuPlanar.cycleCurve sqPts sqPath C = unitSquareBoundary := by
    apply Subset.antisymm
    · intro z hz
      rw [ChenYuPlanar.mem_cycleCurve_iff] at hz
      rcases hz with ⟨u, v, huv, _, hz⟩
      change z ∈ range (TauCeti.complexSegmentPath (sqPts u) (sqPts v)) at hz
      rw [TauCeti.range_segmentPath] at hz
      rcases huv with rfl | rfl
      · exact sqSeg_mem_unitSquareBoundary u hz
      · rw [segment_symm] at hz
        exact sqSeg_mem_unitSquareBoundary v hz
    · intro z hz
      obtain ⟨i, hi⟩ := mem_iUnion.mp (unitSquareBoundary_subset_sqUnion hz)
      have hadj : sqCycleGraph.Adj i (i + 1) := Or.inl rfl
      have hmemC : s(i, i + 1) ∈ ChenYuPlanar.cycleEdgeSet C := by
        refine ⟨i.1, by simp [C, i.2], ?_⟩
        fin_cases i <;> decide
      exact ChenYuPlanar.mem_cycleCurve_iff.mpr
        ⟨i, i + 1, hadj, hmemC, (TauCeti.range_segmentPath (sqPts i) (sqPts (i + 1))).symm ▸ hi⟩
  rw [← hcurve]
  exact ChenYuPlanar.IsPlanarDrawing.isJordanCurve_cycleCurve sqDrawing_isPlanarDrawing hC

/-- `unitSquareBoundary` is compact. -/
theorem isCompact_unitSquareBoundary : IsCompact unitSquareBoundary :=
  isJordanCurve_unitSquareBoundary.isCompact

/-- The Jordan inside of `unitSquareBoundary` is `openUnitSquare = (0, 1)^2`. -/
theorem jordanInside_unitSquareBoundary_eq :
    TauCeti.jordanInside unitSquareBoundary = openUnitSquare := by
  have hbd : IsBounded openUnitSquare := by
    rw [Metric.isBounded_iff]
    refine ⟨4, fun x hx y hy ↦ ?_⟩
    have hnorm : ∀ w ∈ openUnitSquare, ‖w‖ ≤ 2 := fun w hw ↦ by
      have h1 : |w.re| ≤ 1 := abs_le.mpr ⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩
      have h2 : |w.im| ≤ 1 := abs_le.mpr ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩
      calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
        _ ≤ 2 := by linarith
    calc dist x y = ‖x - y‖ := dist_eq_norm x y
      _ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ ≤ 4 := by linarith [hnorm x hx, hnorm y hy]
  have hJ : IsJordanCurve (frontier openUnitSquare) := by
    rw [frontier_openUnitSquare_eq]
    exact isJordanCurve_unitSquareBoundary
  have heq := hJ.eq_filledHull_sdiff_of_isOpen_of_isBounded isOpen_openUnitSquare hbd
  rw [frontier_openUnitSquare_eq, ← TauCeti.jordanInside_def] at heq
  exact heq.symm

/-- The filled hull of `unitSquareBoundary` is the closed unit square `unitSquare = [0, 1]^2`. -/
theorem filledHull_unitSquareBoundary_eq :
    TauCeti.filledHull unitSquareBoundary = unitSquare := by
  have hopen : openUnitSquare = TauCeti.filledHull unitSquareBoundary \ unitSquareBoundary := by
    rw [← jordanInside_unitSquareBoundary_eq, TauCeti.jordanInside_def]
  have hunion : unitSquare = openUnitSquare ∪ unitSquareBoundary := by
    ext z
    simp only [mem_union, mem_unitSquareBoundary_iff, TopologicalSpace.mem_unitSquare_iff,
      TopologicalSpace.mem_openUnitSquare_iff, mem_Icc, mem_Ioo]
    constructor
    · intro ⟨⟨hr0, hr1⟩, ⟨hi0, hi1⟩⟩
      by_cases hbd : z.re = 0 ∨ z.re = 1 ∨ z.im = 0 ∨ z.im = 1
      · exact Or.inr ⟨⟨⟨hr0, hr1⟩, ⟨hi0, hi1⟩⟩, hbd⟩
      · push Not at hbd
        exact Or.inl ⟨⟨lt_of_le_of_ne hr0 (Ne.symm hbd.1), lt_of_le_of_ne hr1 hbd.2.1⟩,
          ⟨lt_of_le_of_ne hi0 (Ne.symm hbd.2.2.1), lt_of_le_of_ne hi1 hbd.2.2.2⟩⟩
    · rintro (⟨⟨hr0, hr1⟩, ⟨hi0, hi1⟩⟩ | ⟨hz, _⟩)
      · exact ⟨⟨hr0.le, hr1.le⟩, ⟨hi0.le, hi1.le⟩⟩
      · exact hz
  rw [hunion, hopen, Set.sdiff_union_self,
    union_eq_left.mpr TauCeti.subset_filledHull]

end UnitSquareGeometry

/-! ### 2. Polygonal Edge Operations and Shoelace Orientation -/

section PolygonalOperations

private lemma polyNumSeg_eq (P : PolygonalPath) : P.numSegments = P.pts.length - 1 := by rfl
private lemma polyStart_eq (P : PolygonalPath) :
    P.start = P.pts[0]'(by have := P.two_le_length; omega) := by rfl
private lemma polyFinish_eq (P : PolygonalPath) :
    P.finish = P.pts[P.pts.length - 1]'(by have := P.two_le_length; omega) := by rfl
private lemma polyNumSeg_polyReverse (P : PolygonalPath) :
    (⟨P.pts.reverse, by simpa using P.two_le_length⟩ : PolygonalPath).numSegments =
      P.numSegments := by
  rw [polyNumSeg_eq, polyNumSeg_eq, List.length_reverse]

/-- Reversal of a `TauCeti.PolygonalPath`. -/
def polyReverse (P : PolygonalPath) : PolygonalPath :=
  ⟨P.pts.reverse, by simpa using P.two_le_length⟩

/-- Explicit unfolding of `polyReverse`. -/
theorem polyReverse_def (P : PolygonalPath) :
    polyReverse P = ⟨P.pts.reverse, by simpa using P.two_le_length⟩ := by rfl

@[simp]
theorem polyReverse_pts (P : PolygonalPath) : (polyReverse P).pts = P.pts.reverse := by rfl

@[simp]
theorem start_polyReverse (P : PolygonalPath) : (polyReverse P).start = P.finish := by
  have _ := P.two_le_length
  change (polyReverse P).pts[0]'(by rw [polyReverse_pts]; simp; omega) =
    P.pts[P.pts.length - 1]'(by omega)
  simp only [polyReverse_pts, List.getElem_reverse]
  congr 1

@[simp]
theorem finish_polyReverse (P : PolygonalPath) : (polyReverse P).finish = P.start := by
  have _ := P.two_le_length
  change (polyReverse P).pts[(polyReverse P).pts.length - 1]'
      (by rw [polyReverse_pts]; simp; omega) = P.pts[0]'(by omega)
  simp only [polyReverse_pts, List.getElem_reverse, List.length_reverse]
  congr 1; simp

/-- Segment-wise reversal of `polyReverse`. -/
theorem seg_polyReverse (P : PolygonalPath) (i : Fin (polyReverse P).numSegments) :
    (polyReverse P).seg i =
      P.seg ⟨P.numSegments - 1 - i.1, by
        have _ := P.two_le_length
        have hi : i.1 < P.numSegments := by
          simpa only [polyReverse_def, polyNumSeg_polyReverse] using i.2
        omega⟩ := by
  have _ := P.two_le_length
  have hi : i.1 < P.numSegments := by
    simpa only [polyReverse_def, polyNumSeg_polyReverse] using i.2
  rw [PolygonalPath.seg_def, PolygonalPath.seg_def]
  simp only [polyReverse_pts, List.getElem_reverse]
  rw [segment_symm]
  have hn1 : P.pts.length - 1 - i.1 = P.numSegments - 1 - i.1 + 1 := by
    have := polyNumSeg_eq P; omega
  have hn2 : P.pts.length - 1 - (i.1 + 1) = P.numSegments - 1 - i.1 := by
    have := polyNumSeg_eq P; omega
  congr 2

@[simp]
theorem trace_polyReverse (P : PolygonalPath) : (polyReverse P).trace = P.trace := by
  ext z
  simp only [PolygonalPath.trace_def, mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    rw [seg_polyReverse] at hi
    exact ⟨_, hi⟩
  · rintro ⟨j, hj⟩
    have hnum : (polyReverse P).numSegments = P.numSegments := by
      rw [polyReverse_def, polyNumSeg_polyReverse]
    have hj' : P.numSegments - 1 - j.1 < (polyReverse P).numSegments := by
      rw [hnum]; have := j.2; have := P.numSegments_pos; omega
    refine ⟨⟨P.numSegments - 1 - j.1, hj'⟩, ?_⟩
    rw [seg_polyReverse]
    have heq : P.numSegments - 1 - (P.numSegments - 1 - j.1) = j.1 := by
      have := j.2; omega
    simpa only [Fin.eta, heq] using hj

/-- Reversal preserves simplicity of a `PolygonalPath`. -/
theorem isSimple_polyReverse {P : PolygonalPath} (hP : P.IsSimple) :
    (polyReverse P).IsSimple := by
  rw [PolygonalPath.isSimple_iff] at hP ⊢
  rcases hP with ⟨hne, hadj, hdisj⟩
  have _ := P.two_le_length
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have hi : i.1 < P.numSegments := by
      simpa only [polyReverse_def, polyNumSeg_polyReverse] using i.2
    simp only [polyReverse_pts, List.getElem_reverse]
    have hne' := hne ⟨P.numSegments - 1 - i.1, by omega⟩
    have hidx1 : P.pts.length - 1 - i.1 = P.numSegments - 1 - i.1 + 1 := by
      have := polyNumSeg_eq P; omega
    have hidx2 : P.pts.length - 1 - (i.1 + 1) = P.numSegments - 1 - i.1 := by
      have := polyNumSeg_eq P; omega
    exact ne_of_eq_of_ne (by congr 1)
      (ne_of_ne_of_eq hne'.symm (by congr 1; dsimp only; exact hidx2.symm))
  · intro i j hij
    have hi : i.1 < P.numSegments := by
      simpa only [polyReverse_def, polyNumSeg_polyReverse] using i.2
    have hj : j.1 < P.numSegments := by
      simpa only [polyReverse_def, polyNumSeg_polyReverse] using j.2
    rw [seg_polyReverse, seg_polyReverse, inter_comm]
    let i' : Fin P.numSegments := ⟨P.numSegments - 1 - j.1, by omega⟩
    let j' : Fin P.numSegments := ⟨P.numSegments - 1 - i.1, by omega⟩
    have hij' : i'.1 + 1 = j'.1 := by dsimp only [i', j']; omega
    refine (hadj i' j' hij').trans ?_
    simp only [polyReverse_pts, List.getElem_reverse]
    congr 2; dsimp only [j']; have := polyNumSeg_eq P; omega
  · intro i j hij
    have hi : i.1 < P.numSegments := by
      simpa only [polyReverse_def, polyNumSeg_polyReverse] using i.2
    have hj : j.1 < P.numSegments := by
      simpa only [polyReverse_def, polyNumSeg_polyReverse] using j.2
    rw [seg_polyReverse, seg_polyReverse]
    let i' : Fin P.numSegments := ⟨P.numSegments - 1 - j.1, by omega⟩
    let j' : Fin P.numSegments := ⟨P.numSegments - 1 - i.1, by omega⟩
    exact (hdisj i' j' (by dsimp only [i', j']; omega)).symm

/-- Endpoint concatenation of two `PolygonalPath`s joining `P.finish = Q.start`. -/
def polyAppend (P Q : PolygonalPath) : PolygonalPath :=
  ⟨P.pts ++ Q.pts.tail, by have := P.two_le_length; simp; omega⟩

/-- Explicit unfolding of `polyAppend`. -/
theorem polyAppend_def (P Q : PolygonalPath) :
    polyAppend P Q = ⟨P.pts ++ Q.pts.tail, by have := P.two_le_length; simp; omega⟩ := by rfl

@[simp]
theorem polyAppend_pts (P Q : PolygonalPath) :
    (polyAppend P Q).pts = P.pts ++ Q.pts.tail := by rfl

@[simp]
theorem start_polyAppend (P Q : PolygonalPath) : (polyAppend P Q).start = P.start := by
  have := P.two_le_length
  change (polyAppend P Q).pts[0]'(by rw [polyAppend_pts]; simp; omega) = P.pts[0]'(by omega)
  simp only [polyAppend_pts]
  exact List.getElem_append_left (by omega)

@[simp]
theorem finish_polyAppend (P Q : PolygonalPath) : (polyAppend P Q).finish = Q.finish := by
  have hQ := Q.two_le_length
  have hP := P.two_le_length
  change (polyAppend P Q).pts[(polyAppend P Q).pts.length - 1]'
      (by rw [polyAppend_pts]; simp; omega) = Q.pts[Q.pts.length - 1]'(by omega)
  simp only [polyAppend_pts]
  rw [List.getElem_append_right (by simp; omega)]
  rw [List.getElem_tail]
  congr 1; simp; omega

theorem getElem_one_polyAppend (P Q : PolygonalPath) :
    (polyAppend P Q).pts[1]'(by have := (polyAppend P Q).two_le_length; omega) =
      P.pts[1]'(by have := P.two_le_length; omega) := by
  have := P.two_le_length
  simp only [polyAppend_pts]
  exact List.getElem_append_left (by omega)

theorem polyReverse_polyAppend {P Q : PolygonalPath} (hjoin : P.finish = Q.start) :
    (polyReverse (polyAppend P Q)).pts = (polyAppend (polyReverse Q) (polyReverse P)).pts := by
  have hP := P.two_le_length
  have hQ := Q.two_le_length
  have hPne : P.pts ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hQne : Q.pts ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hP_eq : P.pts = P.pts.dropLast ++ [P.finish] := by
    rw [polyFinish_eq, ← List.getLast_eq_getElem hPne]
    exact (List.dropLast_append_getLast hPne).symm
  have hQ_eq : Q.pts = [Q.start] ++ Q.pts.tail := by
    cases h : Q.pts with
    | nil => exact (hQne h).elim
    | cons a t =>
      have ha : Q.start = a := by rw [polyStart_eq]; simp [h]
      simp [ha]
  simp only [polyReverse_pts, polyAppend_pts]
  calc (P.pts ++ Q.pts.tail).reverse
      = ((P.pts.dropLast ++ [P.finish]) ++ Q.pts.tail).reverse := by
          conv_lhs => rw [hP_eq]
    _ = Q.pts.tail.reverse ++ ([P.finish] ++ P.pts.dropLast.reverse) := by
          simp [List.append_assoc]
    _ = Q.pts.tail.reverse ++ (Q.start :: P.pts.dropLast.reverse) := by
          rw [hjoin]; simp
    _ = Q.pts.reverse ++ P.pts.dropLast.reverse := by
          conv_rhs => rw [hQ_eq]; simp
    _ = Q.pts.reverse ++ P.pts.reverse.tail := by
          have hrev_drop : P.pts.dropLast.reverse = P.pts.reverse.tail := by
            conv_rhs => rw [hP_eq]; simp
          rw [hrev_drop]

private lemma numSegments_polyAppend (P Q : PolygonalPath) :
    (polyAppend P Q).numSegments = P.numSegments + Q.numSegments := by
  have hP := P.two_le_length; have hQ := Q.two_le_length
  rw [polyNumSeg_eq (polyAppend P Q), polyNumSeg_eq P, polyNumSeg_eq Q, polyAppend_pts,
    List.length_append, List.length_tail]
  omega

private lemma seg_polyAppend_lt {P Q : PolygonalPath} (i : Fin (polyAppend P Q).numSegments)
    (hi : i.1 < P.numSegments) :
    (polyAppend P Q).seg i = P.seg ⟨i.1, hi⟩ := by
  rw [PolygonalPath.seg_def, PolygonalPath.seg_def]
  have _ := P.two_le_length
  have hPseg := polyNumSeg_eq P
  have hi1 : i.1 < P.pts.length := by omega
  have hi2 : i.1 + 1 < P.pts.length := by omega
  simp only [polyAppend_pts]
  rw [List.getElem_append_left hi1, List.getElem_append_left hi2]

private lemma seg_polyAppend_eq {P Q : PolygonalPath} (hjoin : P.finish = Q.start)
    (i : Fin (polyAppend P Q).numSegments) (hi : i.1 = P.numSegments) :
    (polyAppend P Q).seg i = Q.seg ⟨0, Q.numSegments_pos⟩ := by
  rw [PolygonalPath.seg_def, PolygonalPath.seg_def]
  have hP := P.two_le_length
  have hQ := Q.two_le_length
  have hPseg := polyNumSeg_eq P
  have hip : i.1 < P.pts.length := by omega
  have hip1 : P.pts.length ≤ i.1 + 1 := by omega
  simp only [polyAppend_pts]
  rw [List.getElem_append_left hip, List.getElem_append_right hip1, List.getElem_tail]
  have h1 : P.pts[i.1]'hip = Q.pts[0]'(by omega) := by
    change P.pts[i.1]'hip = Q.start
    rw [← hjoin]
    change P.pts[i.1]'hip = P.pts[P.pts.length - 1]'(by omega)
    congr 1
  have h2 : Q.pts[i.1 + 1 - P.pts.length + 1]'(by omega) = Q.pts[1]'(by omega) := by
    congr 1; omega
  congr 1

private lemma seg_polyAppend_gt {P Q : PolygonalPath} (i : Fin (polyAppend P Q).numSegments)
    (hi : P.numSegments < i.1) :
    (polyAppend P Q).seg i =
      Q.seg ⟨i.1 - P.numSegments, by
        have hi_lt : i.1 < P.numSegments + Q.numSegments := by
          simpa only [numSegments_polyAppend] using i.2
        omega⟩ := by
  rw [PolygonalPath.seg_def, PolygonalPath.seg_def]
  have hP := P.two_le_length
  have _ := Q.two_le_length
  have hPseg := polyNumSeg_eq P
  have hp1 : P.pts.length ≤ i.1 := by omega
  simp only [polyAppend_pts]
  rw [List.getElem_append_right hp1, List.getElem_append_right (by omega), List.getElem_tail,
    List.getElem_tail]
  congr 1
  · congr 1; omega
  · congr 1; omega

@[simp]
theorem trace_polyAppend {P Q : PolygonalPath} (hjoin : P.finish = Q.start) :
    (polyAppend P Q).trace = P.trace ∪ Q.trace := by
  ext z
  simp only [PolygonalPath.trace_def, mem_union, mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    rcases lt_trichotomy i.1 P.numSegments with hlt | heq | hgt
    · rw [seg_polyAppend_lt i hlt] at hi; exact Or.inl ⟨_, hi⟩
    · rw [seg_polyAppend_eq hjoin i heq] at hi; exact Or.inr ⟨_, hi⟩
    · rw [seg_polyAppend_gt i hgt] at hi; exact Or.inr ⟨_, hi⟩
  · rintro (⟨⟨j, hj⟩, hz⟩ | ⟨⟨j, hj⟩, hz⟩)
    · have hj' : j < (polyAppend P Q).numSegments := by
        rw [numSegments_polyAppend]; omega
      refine ⟨⟨j, hj'⟩, ?_⟩
      rwa [seg_polyAppend_lt ⟨j, hj'⟩ hj]
    · have hj' : P.numSegments + j < (polyAppend P Q).numSegments := by
        rw [numSegments_polyAppend]; omega
      refine ⟨⟨P.numSegments + j, hj'⟩, ?_⟩
      rcases eq_or_ne j 0 with rfl | hj0
      · simpa only [Nat.add_zero] using
          (seg_polyAppend_eq hjoin ⟨P.numSegments, hj'⟩ rfl).symm ▸ hz
      · have hgt : P.numSegments < P.numSegments + j := by omega
        have hsub : P.numSegments + j - P.numSegments = j := by omega
        rw [seg_polyAppend_gt ⟨P.numSegments + j, hj'⟩ hgt]
        simpa only [hsub] using hz

private lemma end_only_in_last_seg_of_isSimple {P : PolygonalPath} (hP : P.IsSimple)
    {i : Fin P.numSegments} (hi : i.1 + 1 < P.numSegments) :
    P.finish ∉ P.seg i := by
  rw [PolygonalPath.isSimple_iff] at hP
  intro hmem
  let last : Fin P.numSegments := ⟨P.numSegments - 1, Nat.sub_lt P.numSegments_pos zero_lt_one⟩
  have hlast_mem : P.finish ∈ P.seg last := by
    rw [PolygonalPath.seg_def]
    have := P.two_le_length
    have hPseg := polyNumSeg_eq P
    have heq : last.1 + 1 = P.pts.length - 1 := by dsimp only [last]; omega
    simpa only [heq] using right_mem_segment ℝ
      (P.pts[last.1]'(Nat.lt_of_succ_lt (P.lt_pts_length_succ last)))
      (P.pts[last.1 + 1]'(P.lt_pts_length_succ last))
  by_cases hadj_idx : i.1 + 1 = last.1
  · have hinter := hP.2.1 i last hadj_idx
    have hfin_eq : P.finish = P.pts[last.1]'(Nat.lt_of_succ_lt (P.lt_pts_length_succ last)) :=
      mem_singleton_iff.mp (hinter ▸ ⟨hmem, hlast_mem⟩)
    apply hP.1 last
    have hPseg := polyNumSeg_eq P
    have heq : last.1 + 1 = P.pts.length - 1 := by
      have := P.two_le_length; dsimp only [last]; omega
    refine hfin_eq.symm.trans ?_
    change P.pts[P.pts.length - 1]'(by have := P.two_le_length; omega) =
      P.pts[last.1 + 1]'(P.lt_pts_length_succ last)
    congr 1; exact heq.symm
  · dsimp only [last] at hadj_idx
    exact Set.disjoint_left.mp (hP.2.2 i last (by dsimp only [last]; omega)) hmem hlast_mem

private lemma start_only_in_zero_seg_of_isSimple {P : PolygonalPath} (hP : P.IsSimple)
    {j : Fin P.numSegments} (hj : 0 < j.1) :
    P.start ∉ P.seg j := by
  rw [PolygonalPath.isSimple_iff] at hP
  intro hmem
  have hzero_mem : P.start ∈ P.seg ⟨0, P.numSegments_pos⟩ := by
    rw [PolygonalPath.seg_def]; exact left_mem_segment ℝ _ _
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj) with h1 | hlt
  · have hinter := hP.2.1 ⟨0, P.numSegments_pos⟩ j (by simpa using h1)
    have hst_eq : P.start = P.pts[j.1]'(Nat.lt_of_succ_lt (P.lt_pts_length_succ j)) :=
      mem_singleton_iff.mp (hinter ▸ ⟨hzero_mem, hmem⟩)
    apply hP.1 ⟨0, P.numSegments_pos⟩
    rw [polyStart_eq] at hst_eq
    simpa [← h1] using hst_eq
  · exact Set.disjoint_left.mp (hP.2.2 ⟨0, P.numSegments_pos⟩ j hlt) hzero_mem hmem

/-- Concatenating two simple polygonal paths that meet solely at `P.finish = Q.start` produces a
simple polygonal path. -/
theorem isSimple_polyAppend {P Q : PolygonalPath} (hP : P.IsSimple) (hQ : Q.IsSimple)
    (hjoin : P.finish = Q.start) (hmeet : P.trace ∩ Q.trace = {P.finish}) :
    (polyAppend P Q).IsSimple := by
  rw [PolygonalPath.isSimple_iff] at hP hQ ⊢
  rcases hP with ⟨hneP, hadjP, hdisjP⟩
  rcases hQ with ⟨hneQ, hadjQ, hdisjQ⟩
  have hlenP := P.two_le_length
  have hlenQ := Q.two_le_length
  have hPseg := polyNumSeg_eq P
  have hQseg := polyNumSeg_eq Q
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have hi : i.1 < P.numSegments + Q.numSegments := by
      simpa only [numSegments_polyAppend] using i.2
    rcases lt_trichotomy i.1 P.numSegments with hlt | heq | hgt
    · have hp0 : i.1 < P.pts.length := by omega
      have hp1 : i.1 + 1 < P.pts.length := by omega
      simp only [polyAppend_pts]
      rw [List.getElem_append_left hp0, List.getElem_append_left hp1]
      exact hneP ⟨i.1, hlt⟩
    · have hp0 : i.1 < P.pts.length := by omega
      have hp1 : P.pts.length ≤ i.1 + 1 := by omega
      simp only [polyAppend_pts]
      rw [List.getElem_append_left hp0, List.getElem_append_right hp1, List.getElem_tail]
      have h1 : P.pts[i.1]'hp0 = Q.pts[0]'(by omega) := by
        change P.pts[i.1]'hp0 = Q.start; rw [← hjoin]
        change P.pts[i.1]'hp0 = P.pts[P.pts.length - 1]'(by omega)
        congr 1
      have h2 : Q.pts[i.1 + 1 - P.pts.length + 1]'(by omega) = Q.pts[1]'(by omega) := by
        congr 1; omega
      exact ne_of_eq_of_ne h1 (ne_of_ne_of_eq (hneQ ⟨0, Q.numSegments_pos⟩) h2.symm)
    · have hp0 : P.pts.length ≤ i.1 := by omega
      simp only [polyAppend_pts]
      rw [List.getElem_append_right hp0, List.getElem_append_right (by omega), List.getElem_tail,
        List.getElem_tail]
      have hne := hneQ ⟨i.1 - P.numSegments, by omega⟩
      exact ne_of_eq_of_ne (by congr 1; dsimp only; omega)
        (ne_of_ne_of_eq hne (by congr 1; dsimp only; omega))
  · intro i j hij
    have hi : i.1 < P.numSegments + Q.numSegments := by
      simpa only [numSegments_polyAppend] using i.2
    have hj : j.1 < P.numSegments + Q.numSegments := by
      simpa only [numSegments_polyAppend] using j.2
    rcases lt_trichotomy i.1 P.numSegments with hiP | hiP | hiP
    · by_cases hjP : j.1 < P.numSegments
      · rw [seg_polyAppend_lt i hiP, seg_polyAppend_lt j hjP]
        refine (hadjP ⟨i.1, hiP⟩ ⟨j.1, hjP⟩ hij).trans ?_
        congr 1; simp only [polyAppend_pts]
        exact (List.getElem_append_left (by omega)).symm
      · have hijP : i.1 = P.numSegments - 1 ∧ j.1 = P.numSegments := by omega
        rw [seg_polyAppend_lt i hiP, seg_polyAppend_eq hjoin j hijP.2]
        have hjoinPt : (polyAppend P Q).pts[j.1]'
            (Nat.lt_of_succ_lt ((polyAppend P Q).lt_pts_length_succ j)) = P.finish := by
          have hp0 : j.1 < P.pts.length := by omega
          simp only [polyAppend_pts]
          rw [List.getElem_append_left hp0]
          change P.pts[j.1]'hp0 = P.pts[P.pts.length - 1]'(by omega)
          congr 1; omega
        rw [hjoinPt]
        refine Subset.antisymm ?_ ?_
        · intro z ⟨hz1, hz2⟩
          exact hmeet ▸ ⟨(PolygonalPath.trace_def P).symm ▸ mem_iUnion.mpr ⟨_, hz1⟩,
            (PolygonalPath.trace_def Q).symm ▸ mem_iUnion.mpr ⟨_, hz2⟩⟩
        · intro z hz
          rw [mem_singleton_iff.mp hz]
          refine ⟨?_, ?_⟩
          · rw [PolygonalPath.seg_def]
            have heq : P.numSegments - 1 + 1 = P.pts.length - 1 := by omega
            simpa only [hijP.1, heq] using right_mem_segment ℝ
              (P.pts[P.numSegments - 1]'(by omega))
              (P.pts[P.pts.length - 1]'(by omega))
          · rw [PolygonalPath.seg_def, hjoin]; exact left_mem_segment ℝ _ _
    · have hj_gt : P.numSegments < j.1 := by omega
      rw [seg_polyAppend_eq hjoin i hiP, seg_polyAppend_gt j hj_gt]
      refine (hadjQ ⟨0, Q.numSegments_pos⟩ ⟨j.1 - P.numSegments, by omega⟩
        (by dsimp only; omega)).trans ?_
      congr 1; simp only [polyAppend_pts]
      rw [List.getElem_append_right (by omega), List.getElem_tail]
      congr 1; omega
    · have hj_gt : P.numSegments < j.1 := by omega
      rw [seg_polyAppend_gt i hiP, seg_polyAppend_gt j hj_gt]
      refine (hadjQ ⟨i.1 - P.numSegments, by omega⟩ ⟨j.1 - P.numSegments, by omega⟩
        (by dsimp only; omega)).trans ?_
      congr 1; simp only [polyAppend_pts]
      rw [List.getElem_append_right (by omega), List.getElem_tail]
      congr 1; omega
  · intro i j hij
    have hi : i.1 < P.numSegments + Q.numSegments := by
      simpa only [numSegments_polyAppend] using i.2
    have hj : j.1 < P.numSegments + Q.numSegments := by
      simpa only [numSegments_polyAppend] using j.2
    rcases lt_trichotomy i.1 P.numSegments with hiP | hiP | hiP
    · by_cases hjP : j.1 < P.numSegments
      · rw [seg_polyAppend_lt i hiP, seg_polyAppend_lt j hjP]
        exact hdisjP ⟨i.1, hiP⟩ ⟨j.1, hjP⟩ hij
      · rcases eq_or_lt_of_le (not_lt.mp hjP) with hj_eq | hjgt
        · rw [seg_polyAppend_lt i hiP, seg_polyAppend_eq hjoin j hj_eq.symm, Set.disjoint_left]
          intro z hzi hzj
          have hz_fin : z = P.finish := mem_singleton_iff.mp (hmeet ▸
            ⟨(PolygonalPath.trace_def P).symm ▸ mem_iUnion.mpr ⟨_, hzi⟩,
             (PolygonalPath.trace_def Q).symm ▸ mem_iUnion.mpr ⟨_, hzj⟩⟩)
          subst hz_fin
          exact end_only_in_last_seg_of_isSimple
            ((PolygonalPath.isSimple_iff P).mpr ⟨hneP, hadjP, hdisjP⟩) (by dsimp only; omega) hzi
        · rw [seg_polyAppend_lt i hiP, seg_polyAppend_gt j hjgt, Set.disjoint_left]
          intro z hzi hzj
          have hz_fin : z = P.finish := mem_singleton_iff.mp (hmeet ▸
            ⟨(PolygonalPath.trace_def P).symm ▸ mem_iUnion.mpr ⟨_, hzi⟩,
             (PolygonalPath.trace_def Q).symm ▸ mem_iUnion.mpr ⟨_, hzj⟩⟩)
          subst hz_fin
          rw [hjoin] at hzj
          exact start_only_in_zero_seg_of_isSimple
            ((PolygonalPath.isSimple_iff Q).mpr ⟨hneQ, hadjQ, hdisjQ⟩) (by dsimp only; omega) hzj
    · have hj_gt : P.numSegments < j.1 := by omega
      rw [seg_polyAppend_eq hjoin i hiP, seg_polyAppend_gt j hj_gt]
      exact hdisjQ ⟨0, Q.numSegments_pos⟩ ⟨j.1 - P.numSegments, by omega⟩ (by dsimp only; omega)
    · have hj_gt : P.numSegments < j.1 := by omega
      rw [seg_polyAppend_gt i hiP, seg_polyAppend_gt j hj_gt]
      exact hdisjQ ⟨i.1 - P.numSegments, by omega⟩ ⟨j.1 - P.numSegments, by omega⟩
        (by dsimp only; omega)

/-- Signed shoelace sum $\sum_j (x_j y_{j+1} - y_j x_{j+1})$ along a list of points in `ℂ`. -/
def listShoelace : List ℂ → ℝ
  | a :: b :: rest => TauCeti.cross2 a b + listShoelace (b :: rest)
  | _ => 0

@[simp]
theorem listShoelace_nil : listShoelace [] = 0 := by rfl

@[simp]
theorem listShoelace_singleton (a : ℂ) : listShoelace [a] = 0 := by rfl

@[simp]
theorem listShoelace_cons_cons (a b : ℂ) (rest : List ℂ) :
    listShoelace (a :: b :: rest) = TauCeti.cross2 a b + listShoelace (b :: rest) := by rfl

theorem listShoelace_reverse (l : List ℂ) :
    listShoelace l.reverse = -listShoelace l := by
  suffices ∀ n : ℕ, ∀ l : List ℂ, l.length = n → listShoelace l.reverse = -listShoelace l from
    this l.length l rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hlen
    match l with
    | [] => simp
    | [a] => simp
    | a :: b :: rest =>
      have hrev : (a :: b :: rest).reverse = (b :: rest).reverse ++ [a] := by simp
      have hrec : ∀ (m : List ℂ) (hm : m ≠ []) (x : ℂ),
          listShoelace (m ++ [x]) = listShoelace m + TauCeti.cross2 (m.getLast hm) x := by
        intro m hm x
        induction m with
        | nil => exact (hm rfl).elim
        | cons u t ih_m =>
          cases t with
          | nil => simp
          | cons v s =>
            have happ : v :: (s ++ [x]) = (v :: s) ++ [x] := rfl
            rw [List.cons_append, List.cons_append, listShoelace_cons_cons,
              happ, ih_m (List.cons_ne_nil _ _), listShoelace_cons_cons,
              List.getLast_cons (List.cons_ne_nil _ _)]
            ring
      rw [hrev, hrec _ (by simp) a]
      have hlt : (b :: rest).length < n := by simp at hlen ⊢; omega
      have ih1 := ih (b :: rest).length hlt (b :: rest) rfl
      have hlast : (b :: rest).reverse.getLast (by simp) = b := by simp
      rw [hlast, ih1, TauCeti.cross2_swap b a]
      simp only [listShoelace_cons_cons]
      ring

theorem listShoelace_polyAppend {P Q : PolygonalPath} (hjoin : P.finish = Q.start) :
    listShoelace (polyAppend P Q).pts = listShoelace P.pts + listShoelace Q.pts := by
  simp only [polyAppend_pts]
  have hQne : Q.pts ≠ [] := List.ne_nil_of_length_pos (by have := Q.two_le_length; omega)
  cases hq : Q.pts with
  | nil => exact (hQne hq).elim
  | cons q0 qtail =>
    have hq0 : Q.start = q0 := by rw [polyStart_eq]; simp [hq]
    have hfin : P.pts.getLast (List.ne_nil_of_length_pos (by have := P.two_le_length; omega)) =
        q0 := by
      rw [← hq0, ← hjoin]
      exact List.getLast_eq_getElem _
    simp only [List.tail_cons]
    clear hq hq0 hjoin hQne Q
    suffices ∀ (p : List ℂ) (hp : p ≠ []),
        listShoelace (p ++ qtail) =
          listShoelace p + listShoelace (p.getLast hp :: qtail) from
      (this P.pts (List.ne_nil_of_length_pos (by have := P.two_le_length; omega))).trans
        (by rw [hfin])
    intro p hp
    induction p with
    | nil => exact (hp rfl).elim
    | cons a t ih =>
      cases t with
      | nil => simp
      | cons b s =>
        have happ : b :: (s ++ qtail) = (b :: s) ++ qtail := rfl
        rw [List.cons_append, List.cons_append, listShoelace_cons_cons,
          happ, ih (List.cons_ne_nil _ _), listShoelace_cons_cons,
          List.getLast_cons (List.cons_ne_nil _ _)]
        ring

/-- Initial nonzero ray vector of dart `d` along its polygonal edge path. -/
def initVec {V : Type*} {G : SimpleGraph V}
    (poly : ∀ ⦃u v : V⦄, G.Adj u v → PolygonalPath) (d : G.Dart) : ℂ :=
  (poly d.adj).pts[1]'(by have := (poly d.adj).two_le_length; omega) -
    (poly d.adj).pts[0]'(by have := (poly d.adj).two_le_length; omega)

/-- Explicit unfolding of `initVec`. -/
theorem initVec_def {V : Type*} {G : SimpleGraph V}
    (poly : ∀ ⦃u v : V⦄, G.Adj u v → PolygonalPath) (d : G.Dart) :
    initVec poly d =
      (poly d.adj).pts[1]'(by have := (poly d.adj).two_le_length; omega) -
        (poly d.adj).pts[0]'(by have := (poly d.adj).two_le_length; omega) := by rfl

end PolygonalOperations

/-! ### 3. Simple Foams (`IsSimpleFoamEmbedding` and `SimpleFoam`) -/

section SimpleFoamDefs

/-- The dart of a simple cycle `C` at step `i : Fin C.length`. -/
def cycleDart {V : Type*} {G : SimpleGraph V} {C : List V}
    (hC : ChenYuPlanar.IsSimpleCycle G C) (i : Fin C.length) : G.Dart :=
  ⟨(C[i.1], C[(i.1 + 1) % C.length]'(Nat.mod_lt _ hC.length_pos)), hC.2.2 i.1 i.2⟩

/-- Explicit unfolding of `cycleDart`. -/
theorem cycleDart_def {V : Type*} {G : SimpleGraph V} {C : List V}
    (hC : ChenYuPlanar.IsSimpleCycle G C) (i : Fin C.length) :
    cycleDart hC i =
      ⟨(C[i.1], C[(i.1 + 1) % C.length]'(Nat.mod_lt _ hC.length_pos)), hC.2.2 i.1 i.2⟩ := by
  rfl

/-- Total signed shoelace sum around the polygonal boundary trace of a cycle `C`. -/
def cycleShoelace {V : Type*} {G : SimpleGraph V} {C : List V}
    (hC : ChenYuPlanar.IsSimpleCycle G C)
    (poly : ∀ ⦃u v : V⦄, G.Adj u v → PolygonalPath) : ℝ :=
  ∑ i : Fin C.length, listShoelace (poly (cycleDart hC i).adj).pts

/-- Explicit unfolding of `cycleShoelace`. -/
theorem cycleShoelace_def {V : Type*} {G : SimpleGraph V} {C : List V}
    (hC : ChenYuPlanar.IsSimpleCycle G C)
    (poly : ∀ ⦃u v : V⦄, G.Adj u v → PolygonalPath) :
    cycleShoelace hC poly =
      ∑ i : Fin C.length, listShoelace (poly (cycleDart hC i).adj).pts := by
  rfl

/-- Canonical continuous `_root_.Path (ν u) (ν v)` extracted from a polygonal path whose endpoints
match `ν u` and `ν v`. -/
noncomputable def polyEdgePath {V : Type*} {G : SimpleGraph V} {ν : V → ℂ}
    (poly : ∀ ⦃u v : V⦄, G.Adj u v → PolygonalPath)
    (hstart : ∀ ⦃u v : V⦄ (h : G.Adj u v), (poly h).start = ν u)
    (hfinish : ∀ ⦃u v : V⦄ (h : G.Adj u v), (poly h).finish = ν v)
    ⦃u v : V⦄ (h : G.Adj u v) : _root_.Path (ν u) (ν v) :=
  ((poly h).toPath).cast (hstart h).symm (hfinish h).symm

/-- Explicit unfolding of `polyEdgePath`. -/
theorem polyEdgePath_def {V : Type*} {G : SimpleGraph V} {ν : V → ℂ}
    (poly : ∀ ⦃u v : V⦄, G.Adj u v → PolygonalPath)
    (hstart : ∀ ⦃u v : V⦄ (h : G.Adj u v), (poly h).start = ν u)
    (hfinish : ∀ ⦃u v : V⦄ (h : G.Adj u v), (poly h).finish = ν v)
    ⦃u v : V⦄ (h : G.Adj u v) :
    polyEdgePath poly hstart hfinish h =
      ((poly h).toPath).cast (hstart h).symm (hfinish h).symm := by
  rfl

@[simp]
theorem range_polyEdgePath {V : Type*} {G : SimpleGraph V} {ν : V → ℂ}
    (poly : ∀ ⦃u v : V⦄, G.Adj u v → PolygonalPath)
    (hstart : ∀ ⦃u v : V⦄ (h : G.Adj u v), (poly h).start = ν u)
    (hfinish : ∀ ⦃u v : V⦄ (h : G.Adj u v), (poly h).finish = ν v)
    ⦃u v : V⦄ (h : G.Adj u v) :
    range (polyEdgePath poly hstart hfinish h) = (poly h).trace := by
  simpa only [polyEdgePath, Path.cast_coe] using (poly h).range_toPath

theorem injective_polyEdgePath {V : Type*} {G : SimpleGraph V} {ν : V → ℂ}
    (poly : ∀ ⦃u v : V⦄, G.Adj u v → PolygonalPath)
    (hstart : ∀ ⦃u v : V⦄ (h : G.Adj u v), (poly h).start = ν u)
    (hfinish : ∀ ⦃u v : V⦄ (h : G.Adj u v), (poly h).finish = ν v)
    (hsimple : ∀ ⦃u v : V⦄ (h : G.Adj u v), (poly h).IsSimple)
    ⦃u v : V⦄ (h : G.Adj u v) :
    Injective (polyEdgePath poly hstart hfinish h) := by
  simpa only [polyEdgePath, Path.cast_coe] using (hsimple h).injective_toPath

/-- Geometric realization of a combinatorial map `(G, M, outer)` as a simple foam inside the
unit square `S = [0, 1]^2` (`arXiv:2101.00966v2`, Definition 1). -/
structure IsSimpleFoamEmbedding {V : Type*} (G : SimpleGraph V) (M : PlanarMap G)
    (outer : List V) (ν : V → ℂ)
    (poly : ∀ ⦃u v : V⦄, G.Adj u v → PolygonalPath) : Prop where
  poly_start : ∀ ⦃u v : V⦄ (h : G.Adj u v), (poly h).start = ν u
  poly_finish : ∀ ⦃u v : V⦄ (h : G.Adj u v), (poly h).finish = ν v
  poly_simple : ∀ ⦃u v : V⦄ (h : G.Adj u v), (poly h).IsSimple
  poly_symm : ∀ ⦃u v : V⦄ (h : G.Adj u v), (poly h.symm).pts = (poly h).pts.reverse
  outerDrawing :
    ChenYuPlanar.IsOuterCycleDrawing G ν (polyEdgePath poly poly_start poly_finish) outer
  outerCurve_eq :
    ChenYuPlanar.cycleCurve ν (polyEdgePath poly poly_start poly_finish) outer = unitSquareBoundary
  rot_cw : ∀ ⦃d d' : G.Dart⦄, d'.fst = d.fst → d' ≠ d → d' ≠ M.rot d →
    PlanarPacking.ccwAngle (initVec poly d) (initVec poly d') <
      PlanarPacking.ccwAngle (initVec poly d) (initVec poly (M.rot d))
  outer_facePerm : ∀ i : Fin outer.length,
    M.facePerm (cycleDart outerDrawing.cycle i) =
      cycleDart outerDrawing.cycle
        ⟨(i.1 + 1) % outer.length, Nat.mod_lt _ outerDrawing.cycle.length_pos⟩
  outer_clockwise : cycleShoelace outerDrawing.cycle poly < 0

/-- The space $\mathfrak{M}(S)$ of **simple foams** in the unit square $S = [0, 1]^2$
(`arXiv:2101.00966v2`, Definition 1). -/
structure SimpleFoam where
  /-- Finite vertex label set. -/
  verts : Finset ℕ
  /-- Underlying simple connected cubic graph on `verts`. -/
  G : SimpleGraph verts
  connected : G.Connected
  cubic : G.IsCubic
  /-- Combinatorial rotation system (`PlanarMap G`). -/
  M : PlanarMap G
  /-- Cyclic outer boundary vertex list tracing `∂S` clockwise. -/
  outer : List verts
  /-- Planar embedding of the vertices in `S = [0, 1]^2`. -/
  ν : verts → ℂ
  /-- Simple polygonal arc assigned to each oriented edge. -/
  poly : ∀ ⦃u v : verts⦄, G.Adj u v → PolygonalPath
  valid : IsSimpleFoamEmbedding G M outer ν poly

/-- Every vertex of a `SimpleFoam` lies inside the closed unit square `S = [0, 1]^2`. -/
theorem SimpleFoam.vertex_mem_unitSquare (F : SimpleFoam) (x : F.verts) : F.ν x ∈ unitSquare := by
  rw [← filledHull_unitSquareBoundary_eq, ← F.valid.outerCurve_eq]
  exact F.valid.outerDrawing.vertex_mem_filledHull x

/-- Every edge trace of a `SimpleFoam` lies inside the closed unit square `S = [0, 1]^2`. -/
theorem SimpleFoam.edge_trace_subset_unitSquare (F : SimpleFoam) {u v : F.verts}
    (h : F.G.Adj u v) : (F.poly h).trace ⊆ unitSquare := by
  rw [← filledHull_unitSquareBoundary_eq, ← F.valid.outerCurve_eq,
    ← range_polyEdgePath F.poly F.valid.poly_start F.valid.poly_finish h]
  exact F.valid.outerDrawing.edge_subset_filledHull h

/-- The boundary `∂S` of the unit square is contained in the union of edges of a `SimpleFoam`. -/
theorem SimpleFoam.unitSquareBoundary_subset_drawing (F : SimpleFoam) :
    unitSquareBoundary ⊆ ⋃ (u : F.verts) (v : F.verts) (h : F.G.Adj u v), (F.poly h).trace := by
  intro z hz
  rw [← F.valid.outerCurve_eq, ChenYuPlanar.mem_cycleCurve_iff] at hz
  rcases hz with ⟨u, v, huv, _, hz⟩
  rw [range_polyEdgePath] at hz
  exact mem_iUnion.mpr ⟨u, mem_iUnion.mpr ⟨v, mem_iUnion.mpr ⟨huv, hz⟩⟩⟩

/-- In any simple foam embedding, the darts of the outer face cycle form a closed
`M.facePerm`-orbit. -/
theorem IsSimpleFoamEmbedding.sameFace_outerDart_iff {V : Type*} {G : SimpleGraph V}
    {M : PlanarMap G} {outer : List V} {ν : V → ℂ}
    {poly : ∀ ⦃u v : V⦄, G.Adj u v → PolygonalPath}
    (hF : IsSimpleFoamEmbedding G M outer ν poly) (d : G.Dart) :
    M.SameFace d (cycleDart hF.outerDrawing.cycle ⟨0, hF.outerDrawing.cycle.length_pos⟩) ↔
      ∃ i : Fin outer.length, d = cycleDart hF.outerDrawing.cycle i := by
  let hC := hF.outerDrawing.cycle
  have hlen : 0 < outer.length := hC.length_pos
  have hstep : ∀ (k : ℕ) (i : Fin outer.length),
      (M.facePerm ^ k) (cycleDart hC i) =
        cycleDart hC ⟨(i.1 + k) % outer.length, Nat.mod_lt _ hlen⟩ := by
    intro k
    induction k with
    | zero =>
      intro i
      simp only [pow_zero, Equiv.Perm.one_apply, Nat.add_zero, Nat.mod_eq_of_lt i.2, Fin.eta]
    | succ k ih =>
      intro i
      rw [pow_succ', Equiv.Perm.mul_apply, ih, hF.outer_facePerm]
      congr 1; apply Fin.ext; simp [Nat.add_assoc, Nat.mod_add_mod]
  have hpow_inv : ∀ (k : ℕ) (i : Fin outer.length),
      ∃ j : Fin outer.length, (M.facePerm⁻¹ ^ k) (cycleDart hC i) = cycleDart hC j := by
    intro k i
    let j : Fin outer.length := ⟨(i.1 + (outer.length - k % outer.length)) % outer.length,
      Nat.mod_lt _ hlen⟩
    refine ⟨j, ?_⟩
    apply (M.facePerm ^ k).injective
    have hcancel : (M.facePerm ^ k) ((M.facePerm⁻¹ ^ k) (cycleDart hC i)) = cycleDart hC i := by
      have hmul : (M.facePerm ^ k) * (M.facePerm⁻¹ ^ k) = (1 : Equiv.Perm G.Dart) := by
        rw [inv_pow, mul_inv_cancel]
      have hap := Equiv.Perm.congr_fun hmul (cycleDart hC i)
      simpa only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply] using hap
    rw [hcancel, hstep k j]
    congr 1; apply Fin.ext
    dsimp only [j]
    rw [Nat.mod_add_mod]
    have _ := Nat.mod_lt k hlen
    have hmod_add : (i.1 + (outer.length - k % outer.length) + k) % outer.length = i.1 := by
      calc (i.1 + (outer.length - k % outer.length) + k) % outer.length
          = (i.1 + (outer.length - k % outer.length) +
              (outer.length * (k / outer.length) + k % outer.length)) % outer.length := by
            rw [Nat.div_add_mod]
        _ = (i.1 + outer.length + outer.length * (k / outer.length)) % outer.length := by
            congr 1; omega
        _ = (i.1 + outer.length) % outer.length := by
            rw [Nat.add_mul_mod_self_left]
        _ = i.1 % outer.length := Nat.add_mod_right _ _
        _ = i.1 := Nat.mod_eq_of_lt i.2
    exact hmod_add.symm
  constructor
  · rintro ⟨z, hz⟩
    have hinv_eq : d = (M.facePerm ^ (-z)) (cycleDart hC ⟨0, hlen⟩) := by
      rw [← hz, zpow_neg, Equiv.Perm.inv_def]
      exact ((M.facePerm ^ z).symm_apply_apply d).symm
    rw [hinv_eq]
    cases (-z) with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast, zpow_natCast]
      exact ⟨_, hstep n ⟨0, hlen⟩⟩
    | negSucc n =>
      rw [zpow_negSucc]
      exact hpow_inv (n + 1) ⟨0, hlen⟩
  · rintro ⟨i, rfl⟩
    refine ⟨(outer.length - i.1 : ℕ), ?_⟩
    rw [zpow_natCast, hstep]
    congr 1; apply Fin.ext
    dsimp only
    have hi := i.2
    have heq : i.1 + (outer.length - i.1) = outer.length := by omega
    rw [heq, Nat.mod_self]

/-- Re-parametrizing edge arcs by injective paths with identical ranges preserves
`ChenYuPlanar.IsOuterCycleDrawing` and `cycleCurve`. -/
theorem isOuterCycleDrawing_of_range_eq {V : Type*} {G : SimpleGraph V} {ν : V → ℂ}
    {γ₁ γ₂ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {C : List V}
    (h : ChenYuPlanar.IsOuterCycleDrawing G ν γ₁ C)
    (hinj : ∀ ⦃u v : V⦄ (huv : G.Adj u v), Injective (γ₂ huv))
    (hrange : ∀ ⦃u v : V⦄ (huv : G.Adj u v), range (γ₂ huv) = range (γ₁ huv)) :
    ChenYuPlanar.IsOuterCycleDrawing G ν γ₂ C ∧
      ChenYuPlanar.cycleCurve ν γ₂ C = ChenYuPlanar.cycleCurve ν γ₁ C := by
  have hioo : ∀ ⦃u v : V⦄ (huv : G.Adj u v),
      γ₂ huv '' Ioo (0 : I) 1 = γ₁ huv '' Ioo (0 : I) 1 := fun u v huv ↦ by
    rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo (hinj huv),
      ← _root_.Path.range_sdiff_endpoints_eq_image_Ioo (h.drawing.injective_arc huv),
      hrange huv]
  have hcurve : ChenYuPlanar.cycleCurve ν γ₂ C = ChenYuPlanar.cycleCurve ν γ₁ C := by
    ext z
    simp only [ChenYuPlanar.mem_cycleCurve_iff]
    constructor <;> rintro ⟨u, v, huv, he, hz⟩
    · exact ⟨u, v, huv, he, hrange huv ▸ hz⟩
    · exact ⟨u, v, huv, he, (hrange huv).symm ▸ hz⟩
  refine ⟨⟨?_, h.cycle, fun x ↦ ?_, fun u v huv ↦ ?_⟩, hcurve⟩
  · rw [SimpleGraph.isPlanarDrawing_iff]
    refine ⟨h.drawing.injective_vertex, hinj, ?_, ?_, ?_⟩
    · intro u v huv
      rw [hrange huv.symm, hrange huv, h.drawing.range_symm huv]
    · intro u v huv w
      rw [hioo huv]
      exact h.drawing.vertex_notMem_image_Ioo huv w
    · intro u v u' v' huv huv' hne
      rw [hioo huv, hioo huv']
      exact h.drawing.disjoint_image_Ioo huv huv' hne
  · rw [hcurve]; exact h.vertex_mem_filledHull x
  · rw [hcurve, hrange huv]; exact h.edge_subset_filledHull huv

/-- Smoothing an interior vertex `v ∉ C` whose two neighbors `u, x` are non-adjacent preserves
`ChenYuPlanar.IsOuterCycleDrawing` on `{w : V | w ≠ v}` with the exact same outer cycle curve. -/
theorem interiorDegTwoReduce_outerCycle {V : Type*} {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C : List V}
    (h : ChenYuPlanar.IsOuterCycleDrawing G ν γ C) {v u x : V}
    (hvC : v ∉ C) (huv : G.Adj u v) (hvx : G.Adj v x) (hux_ne : u ≠ x) :
    ∃ (hu : u ≠ v) (hx : x ≠ v) (C' : List ({w : V | w ≠ v} : Set V))
      (γ' : ∀ ⦃a b : ({w : V | w ≠ v} : Set V)⦄,
        (ChenYuPlanar.addEdge (G.induce {w : V | w ≠ v}) ⟨u, hu⟩ ⟨x, hx⟩).Adj a b →
          _root_.Path (ν a.1) (ν b.1)),
      ChenYuPlanar.IsOuterCycleDrawing
        (ChenYuPlanar.addEdge (G.induce {w : V | w ≠ v}) ⟨u, hu⟩ ⟨x, hx⟩)
        (ν ∘ Subtype.val) γ' C' ∧
      C'.map Subtype.val = C ∧
      ChenYuPlanar.cycleCurve (ν ∘ Subtype.val) γ' C' = ChenYuPlanar.cycleCurve ν γ C := by
  classical
  have hC_len : 3 ≤ C.length := h.cycle.2.1
  have hu_ne : u ≠ v := huv.ne
  have hx_ne : x ≠ v := hvx.ne.symm
  let V' : Set V := {w : V | w ≠ v}
  let u' : V' := ⟨u, hu_ne⟩
  let x' : V' := ⟨x, hx_ne⟩
  let G' : SimpleGraph V' := ChenYuPlanar.addEdge (G.induce V') u' x'
  let α : _root_.Path (ν u) (ν x) := (γ huv).trans (γ hvx)
  have hα_inj : Injective α := h.drawing.injective_trans_of_ne huv hvx hux_ne
  have hα_ioo : α '' Ioo (0 : I) 1 =
      (γ huv '' Ioo (0 : I) 1) ∪ {ν v} ∪ (γ hvx '' Ioo (0 : I) 1) :=
    h.drawing.image_Ioo_trans_of_ne huv hvx hux_ne
  let γ' : ∀ ⦃a b : V'⦄, G'.Adj a b → _root_.Path (ν a.1) (ν b.1) := fun a b hab ↦
    if hG : G.Adj a.1 b.1 then γ hG
    else if ha : a = u' ∧ b = x' then
      ha.1.symm ▸ ha.2.symm ▸ α
    else
      have hba : a = x' ∧ b = u' := by
        rcases ChenYuPlanar.addEdge_adj.mp hab with h1 | ⟨heq, -⟩
        · exact (hG h1).elim
        · rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact (ha ⟨h1, h2⟩).elim
          · exact ⟨h1, h2⟩
      hba.1.symm ▸ hba.2.symm ▸ α.symm
  have hγ'_old : ∀ ⦃a b : V'⦄ (hab : G'.Adj a b) (hG : G.Adj a.1 b.1),
      γ' hab = γ hG := fun a b hab hG ↦ by simp only [γ', hG, ↓reduceDIte]
  have hγ'_new_range : ∀ ⦃a b : V'⦄ (hab : G'.Adj a b),
      ¬ G.Adj a.1 b.1 → range (γ' hab) = range α := fun a b hab hG ↦ by
    simp only [γ', hG, ↓reduceDIte]
    split_ifs with ha
    · rcases ha with ⟨rfl, rfl⟩; rfl
    · rcases ChenYuPlanar.addEdge_adj.mp hab with h1 | ⟨heq, -⟩
      · exact (hG h1).elim
      · rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact (ha ⟨h1, h2⟩).elim
        · subst h1; subst h2; exact _root_.Path.symm_range α
  have hγ'_new_ioo : ∀ ⦃a b : V'⦄ (hab : G'.Adj a b),
      ¬ G.Adj a.1 b.1 → γ' hab '' Ioo (0 : I) 1 = α '' Ioo (0 : I) 1 := fun a b hab hG ↦ by
    simp only [γ', hG, ↓reduceDIte]
    split_ifs with ha
    · rcases ha with ⟨rfl, rfl⟩; rfl
    · rcases ChenYuPlanar.addEdge_adj.mp hab with h1 | ⟨heq, -⟩
      · exact (hG h1).elim
      · rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact (ha ⟨h1, h2⟩).elim
        · subst h1; subst h2
          have h1 := _root_.Path.range_sdiff_endpoints_eq_image_Ioo
            ((_root_.Path.injective_symm_iff α).mpr hα_inj)
          have h2 := _root_.Path.range_sdiff_endpoints_eq_image_Ioo hα_inj
          rw [← h1, ← h2, _root_.Path.symm_range, pair_comm]
  have hdraw' : G'.IsPlanarDrawing (ν ∘ Subtype.val) γ' := by
    rw [SimpleGraph.isPlanarDrawing_iff]
    refine ⟨h.drawing.injective_vertex.comp Subtype.val_injective, ?_, ?_, ?_, ?_⟩
    · intro a b hab
      by_cases hG : G.Adj a.1 b.1
      · rw [hγ'_old hab hG]; exact h.drawing.injective_arc hG
      · simp only [γ', hG, ↓reduceDIte]
        split_ifs with ha
        · rcases ha with ⟨rfl, rfl⟩; exact hα_inj
        · rcases ChenYuPlanar.addEdge_adj.mp hab with h1 | ⟨heq, -⟩
          · exact (hG h1).elim
          · rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact (ha ⟨h1, h2⟩).elim
            · subst h1; subst h2; exact (_root_.Path.injective_symm_iff α).mpr hα_inj
    · intro a b hab
      by_cases hG : G.Adj a.1 b.1
      · rw [hγ'_old hab.symm hG.symm, hγ'_old hab hG]; exact h.drawing.range_symm hG
      · rw [hγ'_new_range hab.symm (fun hba ↦ hG hba.symm), hγ'_new_range hab hG]
    · intro a b hab w
      by_cases hG : G.Adj a.1 b.1
      · rw [hγ'_old hab hG]; exact h.drawing.vertex_notMem_image_Ioo hG w.1
      · rw [hγ'_new_ioo hab hG, hα_ioo]
        rintro ((h1 | h2) | h3)
        · exact h.drawing.vertex_notMem_image_Ioo huv w.1 h1
        · exact w.2 (h.drawing.injective_vertex (mem_singleton_iff.mp h2))
        · exact h.drawing.vertex_notMem_image_Ioo hvx w.1 h3
    · intro a b c d hab hcd hne
      by_cases hG1 : G.Adj a.1 b.1
      · rw [hγ'_old hab hG1]
        by_cases hG2 : G.Adj c.1 d.1
        · rw [hγ'_old hcd hG2]
          refine h.drawing.disjoint_image_Ioo hG1 hG2 fun heq ↦ hne ?_
          rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [Subtype.ext h1, Subtype.ext h2]
          · rw [Subtype.ext h1, Subtype.ext h2, Sym2.eq_swap]
        · rw [hγ'_new_ioo hcd hG2, hα_ioo]
          have hne1 : s(a.1, b.1) ≠ s(u, v) := fun heq ↦ by
            rcases Sym2.eq_iff.mp heq with ⟨-, h2⟩ | ⟨h1, -⟩
            · exact b.2 h2
            · exact a.2 h1
          have hne2 : s(a.1, b.1) ≠ s(v, x) := fun heq ↦ by
            rcases Sym2.eq_iff.mp heq with ⟨h1, -⟩ | ⟨-, h2⟩
            · exact a.2 h1
            · exact b.2 h2
          exact ((h.drawing.disjoint_image_Ioo hG1 huv hne1).union_right
            (disjoint_singleton_right.mpr (h.drawing.vertex_notMem_image_Ioo hG1 v))).union_right
            (h.drawing.disjoint_image_Ioo hG1 hvx hne2)
      · rw [hγ'_new_ioo hab hG1, hα_ioo]
        by_cases hG2 : G.Adj c.1 d.1
        · rw [hγ'_old hcd hG2]
          have hne1 : s(u, v) ≠ s(c.1, d.1) := fun heq ↦ by
            rcases Sym2.eq_iff.mp heq with ⟨-, h2⟩ | ⟨-, h2⟩
            · exact d.2 h2.symm
            · exact c.2 h2.symm
          have hne2 : s(v, x) ≠ s(c.1, d.1) := fun heq ↦ by
            rcases Sym2.eq_iff.mp heq with ⟨h1, -⟩ | ⟨h1, -⟩
            · exact c.2 h1.symm
            · exact d.2 h1.symm
          exact ((h.drawing.disjoint_image_Ioo huv hG2 hne1).union_left
            (disjoint_singleton_left.mpr (h.drawing.vertex_notMem_image_Ioo hG2 v))).union_left
            (h.drawing.disjoint_image_Ioo hvx hG2 hne2)
        · exfalso
          rcases ChenYuPlanar.addEdge_adj.mp hab with h1 | ⟨heq1, -⟩
          · exact hG1 h1
          · rcases ChenYuPlanar.addEdge_adj.mp hcd with h2 | ⟨heq2, -⟩
            · exact hG2 h2
            · exact hne (heq1.trans heq2.symm)
  let C' : List V' := C.attach.map fun ⟨w, hw⟩ ↦ ⟨w, fun hEq ↦ hvC (hEq ▸ hw)⟩
  have hC'_map : C'.map Subtype.val = C := by simp [C']
  have hC'_len : C'.length = C.length := by
    have := congrArg List.length hC'_map; simpa using this
  have hC'_get : ∀ (i : ℕ) (hi : i < C'.length), (C'[i]'hi).1 = C[i]'(hC'_len ▸ hi) :=
    fun i hi ↦ by
      have h1 := congrArg (fun L ↦ L[i]?) hC'_map
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi,
        List.getElem?_eq_getElem (hC'_len ▸ hi), Option.map_some, Option.some.injEq] at h1
      exact h1
  have hC'_cyc : ChenYuPlanar.IsSimpleCycle G' C' := by
    refine ⟨List.Nodup.of_map Subtype.val (hC'_map ▸ h.cycle.1), by omega, fun i hi ↦ ?_⟩
    apply ChenYuPlanar.le_addEdge
    change G.Adj (C'[i]'hi).1 (C'[(i + 1) % C'.length]'(Nat.mod_lt _ (by omega))).1
    rw [hC'_get i hi, hC'_get ((i + 1) % C'.length) (Nat.mod_lt _ (by omega))]
    simpa only [hC'_len] using h.cycle.2.2 i (hC'_len ▸ hi)
  have hcurve_eq : ChenYuPlanar.cycleCurve (ν ∘ Subtype.val) γ' C' =
      ChenYuPlanar.cycleCurve ν γ C := by
    ext z
    simp only [ChenYuPlanar.mem_cycleCurve_iff]
    constructor
    · rintro ⟨a, b, hab, he, hz⟩
      obtain ⟨i, hi, heq⟩ := he
      have hG : G.Adj a.1 b.1 := by
        have hC_adj : G.Adj (C'[i]'hi).1
            (C'[(i + 1) % C'.length]'(Nat.mod_lt _ (by omega))).1 := by
          rw [hC'_get i hi, hC'_get ((i + 1) % C'.length) (Nat.mod_lt _ (by omega))]
          simpa only [hC'_len] using h.cycle.2.2 i (hC'_len ▸ hi)
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hC_adj
        · exact hC_adj.symm
      rw [hγ'_old hab hG] at hz
      have heC : s(a.1, b.1) ∈ ChenYuPlanar.cycleEdgeSet C := by
        refine ⟨i, hC'_len ▸ hi, ?_⟩
        have heq1 := congrArg (Sym2.map Subtype.val) heq
        simp only [Sym2.map_mk] at heq1
        have hi' : (i + 1) % C'.length < C'.length := Nat.mod_lt _ (by omega)
        rw [hC'_get i hi, hC'_get ((i + 1) % C'.length) hi'] at heq1
        simpa only [hC'_len] using heq1
      exact ⟨a.1, b.1, hG, heC, hz⟩
    · rintro ⟨a, b, hab, ⟨i, hi, heq⟩, hz⟩
      have hmem := ChenYuPlanar.mem_of_mem_cycleEdgeSet ⟨i, hi, heq⟩
      have ha_ne : a ≠ v := fun hEq ↦ hvC (hEq ▸ hmem.1)
      have hb_ne : b ≠ v := fun hEq ↦ hvC (hEq ▸ hmem.2)
      let a' : V' := ⟨a, ha_ne⟩
      let b' : V' := ⟨b, hb_ne⟩
      have hab' : G'.Adj a' b' := ChenYuPlanar.le_addEdge _ _ _ hab
      refine ⟨a', b', hab', ⟨i, hC'_len ▸ hi, ?_⟩, ?_⟩
      · have hi' : (i + 1) % C'.length < C'.length := Nat.mod_lt _ (by omega)
        simp only [← hC'_len] at heq
        rw [← hC'_get i (hC'_len ▸ hi), ← hC'_get ((i + 1) % C'.length) hi'] at heq
        rw [Sym2.eq_iff] at heq ⊢
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
        · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
      · rwa [hγ'_old hab' hab]
  refine ⟨hu_ne, hx_ne, C', γ', ⟨hdraw', hC'_cyc, fun w ↦ ?_, fun a b hab ↦ ?_⟩,
    hC'_map, hcurve_eq⟩
  · rw [hcurve_eq]; exact h.vertex_mem_filledHull w.1
  · rw [hcurve_eq]
    by_cases hG : G.Adj a.1 b.1
    · rw [hγ'_old hab hG]; exact h.edge_subset_filledHull hG
    · rw [hγ'_new_range hab hG, _root_.Path.trans_range]
      exact union_subset (h.edge_subset_filledHull huv) (h.edge_subset_filledHull hvx)

end SimpleFoamDefs

end Papers.arxiv_2101_00966
