module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jayadev S. Athreya, David Aulicino, Harry
   Richman, "Counting Tripods on the Torus", arXiv:2111.01891v1,
   https://arxiv.org/abs/2111.01891, DOI: https://doi.org/10.1007/s40598-022-00216-z. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_01891.HexagonalCells
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Connected.Clopen

/-!
# Complement Regions of Transverse Torus Tripods

Formalizes the open convex hexagon cell decomposition of the complement of a transverse torus
tripod `⅄` on `FlatTorus Λ`, constructing the anchor bijection
`equivConnectedComponentsComplImage` to `{⅄.tripodPoint} ∪ selfIntersectionSet ⅄` and proving
`finite_connectedComponents_compl_image` and `card_connectedComponents_compl_image` (`n` regions).

## Source correspondence

Formalizes `\label{sec:triprop}` ("Counting intersections and regions", `\label{prop:regions}`,
lines 513–541) of `Tripods_on_the_Torus_v7.tex`
(`arXiv:2111.01891v1`).

## Source notes

None.
-/

public section

open scoped EuclideanGeometry RealInnerProductSpace Real ComplexConjugate Topology Pointwise
open EuclideanGeometry

namespace Papers.arxiv_2111_01891

namespace TorusTripod

section RegionCounting

private lemma cellMinPt_spec {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ] {⅄ : TorusTripod Λ}
    (htr : HasOnlyTransverseSelfIntersections ⅄) {m : LatticeCoset Λ ⅄ → ℤ × ℤ}
    (hne : (hexCell Λ ⅄ m).Nonempty) :
    let z := cellMinPt Λ ⅄ m
    pi2 Λ ⅄ z ∈ ({⅄.tripodPoint} : Set (FlatTorus Λ)) ∪ selfIntersectionSet ⅄ ∧
      ∃ δ > (0 : ℝ),
        ∀ ε ∈ Set.Ioo 0 δ, z + ε • torusAnchorDir htr (pi2 Λ ⅄ z) ∈ hexCell Λ ⅄ m := by
  obtain ⟨hs₁, hs₂, hs₀⟩ := tripodCenter2_bounds Λ ⅄
  let p := tripodCenter2 Λ ⅄; let s₀ := 1 - p.1 - p.2
  have hs0_pos : 0 < s₀ := by dsimp [s₀]; linarith
  obtain ⟨xw, hxw⟩ := hne
  have hxw_b := (mem_hexCell_iff_bounds Λ ⅄ m xw).mp hxw
  have ⟨xw0a, xw0b⟩ := hxw_b 0; have ⟨xw1a, xw1b⟩ := hxw_b 1; have ⟨xw2a, xw2b⟩ := hxw_b 2
  have hrel_xw := (hexF_rel p xw).1
  let A₀ := cellLower Λ ⅄ m 0; let B₀ := cellUpper Λ ⅄ m 0
  let A₁ := cellLower Λ ⅄ m 1; let B₁ := cellUpper Λ ⅄ m 1
  let A₂ := cellLower Λ ⅄ m 2; let B₂ := cellUpper Λ ⅄ m 2
  have hA₀_B₀ : A₀ < B₀ := lt_trans xw0a xw0b
  have hu1_lt_B1 : max A₁ ((p.2 * A₂ - s₀ * B₀) / p.1) < B₁ :=
    max_lt (lt_trans xw1a xw1b) ((div_lt_iff₀ hs₁).mpr (by nlinarith))
  have hu2_lt_B2 : max A₂ ((p.1 * A₁ + s₀ * A₀) / p.2) < B₂ :=
    max_lt (lt_trans xw2a xw2b) ((div_lt_iff₀ hs₂).mpr (by nlinarith))
  let z := cellMinPt Λ ⅄ m
  have hf_z : hexF p 0 z = (p.2 * max A₂ ((p.1 * A₁ + s₀ * A₀) / p.2) -
        p.1 * max A₁ ((p.2 * A₂ - s₀ * B₀) / p.1)) / (1 - p.1 - p.2) ∧
      hexF p 1 z = max A₁ ((p.2 * A₂ - s₀ * B₀) / p.1) ∧
      hexF p 2 z = max A₂ ((p.1 * A₁ + s₀ * A₀) / p.2) := by
    dsimp only [z]; rw [cellMinPt_def]
    exact hexF_fromHex12 hs₀
      (max A₁ ((p.2 * A₂ - s₀ * B₀) / p.1)) (max A₂ ((p.1 * A₁ + s₀ * A₀) / p.2))
  have hA₁_z : A₁ ≤ hexF p 1 z := hf_z.2.1 ▸ le_max_left _ _
  have hA₂_z : A₂ ≤ hexF p 2 z := hf_z.2.2 ▸ le_max_left _ _
  have hB₁_z : hexF p 1 z < B₁ := hf_z.2.1 ▸ hu1_lt_B1
  have hB₂_z : hexF p 2 z < B₂ := hf_z.2.2 ▸ hu2_lt_B2
  have hd := cellMinPt_spec_dir_pos hs₁ hs₂ hs₀
  have hray_of (dir : ℝ × ℝ)
      (hb : ∀ j : Fin 3,
        (cellLower Λ ⅄ m j < hexF p j z ∨
          (cellLower Λ ⅄ m j = hexF p j z ∧ 0 < hexF p j dir)) ∧
        (hexF p j z < cellUpper Λ ⅄ m j ∨
          (hexF p j z = cellUpper Λ ⅄ m j ∧ hexF p j dir < 0))) :
      ∃ δ > (0 : ℝ), ∀ ε ∈ Set.Ioo 0 δ, z + ε • dir ∈ hexCell Λ ⅄ m := by
    obtain ⟨δ, hδ, hbox⟩ := exists_Ioo_ray_mem_box hb
    exact ⟨δ, hδ, fun ε hε ↦ (mem_hexCell_iff_bounds Λ ⅄ m _).mpr (hbox ε hε)⟩
  by_cases hL : p.2 * A₂ - p.1 * A₁ ≤ s₀ * A₀
  · have hu1 : max A₁ ((p.2 * A₂ - s₀ * B₀) / p.1) = A₁ :=
      max_eq_left ((div_le_iff₀ hs₁).mpr (by nlinarith))
    have hu2 : max A₂ ((p.1 * A₁ + s₀ * A₀) / p.2) = (p.1 * A₁ + s₀ * A₀) / p.2 :=
      max_eq_right ((le_div_iff₀ hs₂).mpr (by linarith))
    have hf1 : hexF p 1 z = A₁ := hf_z.2.1.trans hu1
    have hf0 : hexF p 0 z = A₀ := (hf_z.1.trans (by rw [hu1, hu2])).trans
      (fromHex12_caseL_hf0 hs₂ hs₀ A₀ A₁)
    obtain ⟨r₁, ⟨hr₁_0, hr₁_1⟩, hpi₁⟩ := hleg1_of_min hf1 hA₂_z (hf0 ▸ hA₀_B₀)
    obtain ⟨r₀, hr₀_0, hr₀_1, hpi₀⟩ := hleg0_of_A0 hf0 hA₂_z hB₁_z
    have hr₀_lt1 : r₀ < 1 := lt_of_le_of_ne hr₀_1 fun hr1 ↦
      (pi2_legVec2_ne htr 1).1 hr₁_0 hr₁_1
        (hpi₁.symm.trans (hpi₀.trans (hr1 ▸ pi2_legVec2_one Λ ⅄ 0)))
    have hr₁_pos : 0 < r₁ := lt_of_le_of_ne hr₁_0 fun hr0 ↦
      (pi2_legVec2_ne htr 0).2 hr₀_0 hr₀_lt1 (hpi₀.symm.trans
        (hpi₁.trans (by rw [← hr0, zero_smul, add_zero, pi2_tripodCenter2])))
    obtain ⟨hmem, hdir⟩ := anchor_of_posCross_pi2 htr 0 ⟨hr₀_0, hr₀_lt1⟩ ⟨hr₁_pos, hr₁_1⟩ hpi₀ hpi₁
    refine ⟨Or.inr hmem, ?_⟩; rw [hdir]
    exact hray_of (1, 0) fun j ↦ by
      fin_cases j
      · exact ⟨Or.inr ⟨hf0.symm, hd.1.1⟩, Or.inl (hf0 ▸ hA₀_B₀)⟩
      · exact ⟨Or.inr ⟨hf1.symm, hd.1.2.1⟩, Or.inl hB₁_z⟩
      · exact ⟨hA₂_z.lt_or_eq.imp_right fun h ↦ ⟨h, hd.1.2.2⟩, Or.inl hB₂_z⟩
  · push Not at hL
    by_cases hR : s₀ * B₀ ≤ p.2 * A₂ - p.1 * A₁
    · have hu2 : max A₂ ((p.1 * A₁ + s₀ * A₀) / p.2) = A₂ :=
        max_eq_left ((div_le_iff₀ hs₂).mpr (by linarith))
      have hu1 : max A₁ ((p.2 * A₂ - s₀ * B₀) / p.1) = (p.2 * A₂ - s₀ * B₀) / p.1 :=
        max_eq_right ((le_div_iff₀ hs₁).mpr (by linarith))
      have hf2 : hexF p 2 z = A₂ := hf_z.2.2.trans hu2
      have hf0 : hexF p 0 z = B₀ := (hf_z.1.trans (by rw [hu1, hu2])).trans
        (fromHex12_caseR_hf0 hs₁ hs₀ B₀ A₂)
      obtain ⟨r₂, ⟨hr₂_0, hr₂_1⟩, hpi₂⟩ := hleg2_of_min hf2 hA₁_z (hf0 ▸ hA₀_B₀)
      obtain ⟨r₀, hr₀_0, hr₀_1, hpi₀⟩ := hleg0_of_B0 hf0 hA₁_z hB₂_z
      have hr₀_lt1 : r₀ < 1 := lt_of_le_of_ne hr₀_1 fun hr1 ↦
        (pi2_legVec2_ne htr 2).1 hr₂_0 hr₂_1
          (hpi₂.symm.trans (hpi₀.trans (hr1 ▸ pi2_legVec2_one Λ ⅄ 0)))
      have hr₂_pos : 0 < r₂ := lt_of_le_of_ne hr₂_0 fun hr0 ↦
        (pi2_legVec2_ne htr 0).2 hr₀_0 hr₀_lt1 (hpi₀.symm.trans
          (hpi₂.trans (by rw [← hr0, zero_smul, add_zero, pi2_tripodCenter2])))
      obtain ⟨hmem, hdir⟩ :=
        anchor_of_posCross_pi2 htr 2 ⟨hr₂_pos, hr₂_1⟩ ⟨hr₀_0, hr₀_lt1⟩ hpi₂ hpi₀
      refine ⟨Or.inr hmem, ?_⟩; rw [hdir]
      exact hray_of (0, 1) fun j ↦ by
        fin_cases j
        · exact ⟨Or.inl (hf0 ▸ hA₀_B₀), Or.inr ⟨hf0, hd.2.2.1⟩⟩
        · exact ⟨hA₁_z.lt_or_eq.imp_right fun h ↦ ⟨h, hd.2.2.2.1⟩, Or.inl hB₁_z⟩
        · exact ⟨Or.inr ⟨hf2.symm, hd.2.2.2.2⟩, Or.inl hB₂_z⟩
    · push Not at hR
      have hu1 : max A₁ ((p.2 * A₂ - s₀ * B₀) / p.1) = A₁ :=
        max_eq_left ((div_le_iff₀ hs₁).mpr (by linarith))
      have hu2 : max A₂ ((p.1 * A₁ + s₀ * A₀) / p.2) = A₂ :=
        max_eq_left ((div_le_iff₀ hs₂).mpr (by linarith))
      have hf1 : hexF p 1 z = A₁ := hf_z.2.1.trans hu1
      have hf2 : hexF p 2 z = A₂ := hf_z.2.2.trans hu2
      have hf0a : A₀ < hexF p 0 z := by
        rw [hf_z.1, hu1, hu2]; exact (lt_div_iff₀ hs0_pos).mpr (by linarith)
      have hf0b : hexF p 0 z < B₀ := by
        rw [hf_z.1, hu1, hu2]; exact (div_lt_iff₀ hs0_pos).mpr (by linarith)
      obtain ⟨r₁, ⟨hr₁_0, hr₁_1⟩, hpi₁⟩ := hleg1_of_min hf1 hA₂_z hf0b
      obtain ⟨r₂, ⟨hr₂_0, hr₂_1⟩, hpi₂⟩ := hleg2_of_min hf2 hA₁_z hf0a
      have hanch : pi2 Λ ⅄ z ∈ ({⅄.tripodPoint} : Set (FlatTorus Λ)) ∪ selfIntersectionSet ⅄ ∧
          torusAnchorDir htr (pi2 Λ ⅄ z) = p := by
        rcases eq_or_lt_of_le hr₁_0 with rfl | hr₁_pos
        · rw [zero_smul, add_zero, pi2_tripodCenter2] at hpi₁
          refine ⟨Or.inl hpi₁, ?_⟩
          exact torusAnchorDir_of_notMem htr
            (by rw [hpi₁]; exact (vertices_notMem_selfIntersectionSet htr).2)
        · have hr₂_pos : 0 < r₂ := lt_of_le_of_ne hr₂_0 fun hr0 ↦
            (pi2_legVec2_ne htr 1).2 hr₁_pos hr₁_1 (hpi₁.symm.trans
              (hpi₂.trans (by rw [← hr0, zero_smul, add_zero, pi2_tripodCenter2])))
          exact (anchor_of_posCross_pi2 htr 1 ⟨hr₁_pos, hr₁_1⟩ ⟨hr₂_pos, hr₂_1⟩ hpi₁ hpi₂).imp
            Or.inr id
      refine ⟨hanch.1, ?_⟩; rw [hanch.2]
      exact hray_of p fun j ↦ by
        fin_cases j
        · exact ⟨Or.inl hf0a, Or.inl hf0b⟩
        · exact ⟨Or.inr ⟨hf1.symm, hd.2.1.1⟩, Or.inl hB₁_z⟩
        · exact ⟨Or.inr ⟨hf2.symm, hd.2.1.2⟩, Or.inl hB₂_z⟩

private lemma le_of_forall_Ioo_lt {a b d δ : ℝ} (hδ : 0 < δ)
    (h : ∀ ε ∈ Set.Ioo 0 δ, a < b + ε * d) : a ≤ b := by
  by_contra hlt; push Not at hlt
  let ε := min (δ / 2) ((a - b) / (2 * (|d| + 1)))
  have hd1 : 0 < |d| + 1 := by positivity
  have hε0 : 0 < ε := lt_min (half_pos hδ) (div_pos (by linarith) (by positivity))
  have hε1 : ε < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hε2 : ε * (|d| + 1) ≤ (a - b) / 2 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hd1.le).trans_eq (by field_simp [hd1.ne'])
  have hle_abs : ε * d ≤ ε * (|d| + 1) := mul_le_mul_of_nonneg_left
    ((le_abs_self d).trans (by linarith)) hε0.le
  linarith [h ε ⟨hε0, hε1⟩]

private lemma cellMinPt_eq_of_ray_and_active {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ]
    {⅄ : TorusTripod Λ} {m : LatticeCoset Λ ⅄ → ℤ × ℤ} {z₀ dir : ℝ × ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hray : ∀ ε ∈ Set.Ioo 0 δ, z₀ + ε • dir ∈ hexCell Λ ⅄ m)
    (hact : (cellLower Λ ⅄ m 1 = hexF (tripodCenter2 Λ ⅄) 1 z₀ ∧
        cellLower Λ ⅄ m 2 = hexF (tripodCenter2 Λ ⅄) 2 z₀) ∨
      (cellLower Λ ⅄ m 0 = hexF (tripodCenter2 Λ ⅄) 0 z₀ ∧
        cellLower Λ ⅄ m 1 = hexF (tripodCenter2 Λ ⅄) 1 z₀) ∨
      (cellUpper Λ ⅄ m 0 = hexF (tripodCenter2 Λ ⅄) 0 z₀ ∧
        cellLower Λ ⅄ m 2 = hexF (tripodCenter2 Λ ⅄) 2 z₀)) :
    cellMinPt Λ ⅄ m = z₀ := by
  obtain ⟨hs₁, hs₂, hs₀⟩ := tripodCenter2_bounds Λ ⅄
  let p := tripodCenter2 Λ ⅄; let s₀ := 1 - p.1 - p.2
  have hL (j : Fin 3) : cellLower Λ ⅄ m j ≤ hexF p j z₀ := le_of_forall_Ioo_lt hδ fun ε hε ↦ by
    have := (((mem_hexCell_iff_bounds Λ ⅄ m _).mp (hray ε hε)) j).1
    rwa [map_add, map_smul, smul_eq_mul] at this
  have h0b : hexF p 0 z₀ ≤ cellUpper Λ ⅄ m 0 := by
    have := le_of_forall_Ioo_lt (a := -cellUpper Λ ⅄ m 0) (b := -hexF p 0 z₀)
      (d := -hexF p 0 dir) hδ fun ε hε ↦ by
        have hb := (((mem_hexCell_iff_bounds Λ ⅄ m _).mp (hray ε hε)) 0).2
        rw [map_add, map_smul, smul_eq_mul] at hb; linarith
    linarith
  have hrel := (hexF_rel p z₀).1
  have hu1_le : max (cellLower Λ ⅄ m 1)
      ((p.2 * cellLower Λ ⅄ m 2 - s₀ * cellUpper Λ ⅄ m 0) / p.1) ≤ hexF p 1 z₀ :=
    max_le (hL 1) ((div_le_iff₀ hs₁).mpr (by nlinarith [hL 2]))
  have hu2_le : max (cellLower Λ ⅄ m 2)
      ((p.1 * cellLower Λ ⅄ m 1 + s₀ * cellLower Λ ⅄ m 0) / p.2) ≤ hexF p 2 z₀ :=
    max_le (hL 2) ((div_le_iff₀ hs₂).mpr (by nlinarith [hL 0, hL 1]))
  have hu_eq : max (cellLower Λ ⅄ m 1)
        ((p.2 * cellLower Λ ⅄ m 2 - s₀ * cellUpper Λ ⅄ m 0) / p.1) = hexF p 1 z₀ ∧
      max (cellLower Λ ⅄ m 2)
        ((p.1 * cellLower Λ ⅄ m 1 + s₀ * cellLower Λ ⅄ m 0) / p.2) = hexF p 2 z₀ := by
    rcases hact with ⟨e1, e2⟩ | ⟨e0, e1⟩ | ⟨e0, e2⟩
    · exact ⟨le_antisymm hu1_le (e1 ▸ le_max_left _ _),
        le_antisymm hu2_le (e2 ▸ le_max_left _ _)⟩
    · exact ⟨le_antisymm hu1_le (e1 ▸ le_max_left _ _), le_antisymm hu2_le
        (((le_div_iff₀ hs₂).mpr (by rw [e0, e1]; linarith)).trans (le_max_right _ _))⟩
    · exact ⟨le_antisymm hu1_le
        (((le_div_iff₀ hs₁).mpr (by rw [e0, e2]; linarith)).trans (le_max_right _ _)),
        le_antisymm hu2_le (e2 ▸ le_max_left _ _)⟩
  rw [cellMinPt_def]; dsimp only
  rw [hu_eq.1, hu_eq.2, fromHex12_hexF hs₀]

private lemma exists_ray_shift_for_coset {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ]
    {⅄ : TorusTripod Λ} {z₀ dir : ℝ × ℝ} (c : LatticeCoset Λ ⅄)
    (hbdry : ∀ k₀ : ℤ × ℤ, ∀ i : Fin 3, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      (z₀ - cosetRep Λ ⅄ c) - intVec2 k₀ =
        tripodCenter2 Λ ⅄ + r • legVec2 (tripodCenter2 Λ ⅄) i →
      ∃ n : ℤ × ℤ, ∃ δ > (0 : ℝ), ∀ ε ∈ Set.Ioo 0 δ,
        (tripodCenter2 Λ ⅄ + r • legVec2 (tripodCenter2 Λ ⅄) i - intVec2 n) + ε • dir ∈
          hexRegion (tripodCenter2 Λ ⅄)) :
    ∃ k : ℤ × ℤ, ∃ δ > (0 : ℝ), ∀ ε ∈ Set.Ioo 0 δ,
      (z₀ + ε • dir) - (cosetRep Λ ⅄ c + intVec2 k) ∈ hexRegion (tripodCenter2 Λ ⅄) := by
  obtain ⟨hs₁, hs₂, hs₀⟩ := tripodCenter2_bounds Λ ⅄
  let p := tripodCenter2 Λ ⅄
  by_cases hhit : ∃ k₀ : ℤ × ℤ, (z₀ - cosetRep Λ ⅄ c) - intVec2 k₀ ∈ stdTripod2 p
  · obtain ⟨k₀, i, r, hr, heq⟩ := hhit
    obtain ⟨n, δ, hδ, hray⟩ := hbdry k₀ i r hr heq
    refine ⟨(k₀.1 + n.1, k₀.2 + n.2), δ, hδ, fun ε hε ↦ ?_⟩
    convert hray ε hε using 1
    have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
    ext <;> (dsimp at h1 h2 ⊢; simp only [intVec2_apply] at h1 h2 ⊢; push_cast; linarith)
  · push Not at hhit
    obtain ⟨k, hk, _⟩ := (hexRegion_tiling_iff hs₁ hs₂ hs₀ (z₀ - cosetRep Λ ⅄ c)).mp hhit
    obtain ⟨δ, hδ, hray⟩ := exists_Ioo_ray_mem_box
      (L := hexLower p) (U := hexUpper p) (z := z₀ - cosetRep Λ ⅄ c - intVec2 k) (dir := dir)
      fun j ↦ ⟨Or.inl (hk j).1, Or.inl (hk j).2⟩
    refine ⟨k, δ, hδ, fun ε hε j ↦ ?_⟩
    rw [show (z₀ + ε • dir) - (cosetRep Λ ⅄ c + intVec2 k) =
      z₀ - cosetRep Λ ⅄ c - intVec2 k + ε • dir by ext <;> dsimp <;> ring]
    exact hray ε hε j

private lemma build_hexCell_from_coset_rays {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ]
    {⅄ : TorusTripod Λ} {z₀ dir : ℝ × ℝ}
    (hc : ∀ c : LatticeCoset Λ ⅄, ∃ k : ℤ × ℤ, ∃ δ > (0 : ℝ), ∀ ε ∈ Set.Ioo 0 δ,
      (z₀ + ε • dir) - (cosetRep Λ ⅄ c + intVec2 k) ∈ hexRegion (tripodCenter2 Λ ⅄)) :
    ∃ m : LatticeCoset Λ ⅄ → ℤ × ℤ, ∃ δ > (0 : ℝ),
      ∀ ε ∈ Set.Ioo 0 δ, z₀ + ε • dir ∈ hexCell Λ ⅄ m := by
  let m : LatticeCoset Λ ⅄ → ℤ × ℤ := fun c ↦ (hc c).choose
  let δc : LatticeCoset Λ ⅄ → ℝ := fun c ↦ (hc c).choose_spec.choose
  let δ := (cosetFinset Λ ⅄).inf' (cosetFinset_nonempty Λ ⅄) δc
  have hδ : 0 < δ := (Finset.lt_inf'_iff (cosetFinset_nonempty Λ ⅄)).mpr fun c _ ↦
    (hc c).choose_spec.choose_spec.1
  exact ⟨m, δ, hδ, fun ε ⟨hε0, hε⟩ ↦ mem_hexCell_iff.mpr fun c ↦
    (hc c).choose_spec.choose_spec.2 ε
      ⟨hε0, lt_of_lt_of_le hε (Finset.inf'_le δc (mem_cosetFinset Λ ⅄ c))⟩⟩

private lemma m_val_of_local_ray {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ] {⅄ : TorusTripod Λ}
    {m : LatticeCoset Λ ⅄ → ℤ × ℤ} {z₀ dir : ℝ × ℝ} {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (hm : ∀ ε ∈ Set.Ioo 0 δ₁, z₀ + ε • dir ∈ hexCell Λ ⅄ m)
    {c : LatticeCoset Λ ⅄} {k : ℤ × ℤ}
    (hk : ∀ ε ∈ Set.Ioo 0 δ₂,
      (z₀ + ε • dir) - (cosetRep Λ ⅄ c + intVec2 k) ∈ hexRegion (tripodCenter2 Λ ⅄)) :
    m c = k := by
  obtain ⟨hs₁, hs₂, hs₀⟩ := tripodCenter2_bounds Λ ⅄
  let ε := min δ₁ δ₂ / 2
  have hε0 : 0 < ε := half_pos (lt_min hδ₁ hδ₂)
  have h1 := mem_hexCell_iff.mp
    (hm ε ⟨hε0, (half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_left _ _)⟩) c
  have h2 := hk ε ⟨hε0, (half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_right _ _)⟩
  exact hexRegion_disjoint_int hs₁ hs₂ hs₀ (q := z₀ + ε • dir - cosetRep Λ ⅄ c)
    (by convert h1 using 1; ext <;> dsimp <;> ring)
    (by convert h2 using 1; ext <;> dsimp <;> ring)

private def anchorDir2 (p : ℝ × ℝ) : Fin 3 → ℝ × ℝ | 0 => (1, 0) | 1 => p | 2 => (0, 1)
private def anchorShiftA : Fin 3 → ℤ × ℤ | 0 => (0, -1) | 1 => (0, 0) | 2 => (0, 0)
private def anchorShiftB : Fin 3 → ℤ × ℤ | 0 => (0, 0) | 1 => (0, 0) | 2 => (-1, 0)

private lemma leg_ray_perturbation {p : ℝ × ℝ} (hs₁ : 0 < p.1) (hs₂ : 0 < p.2)
    (hs₀ : p.1 + p.2 < 1) (k_dir : Fin 3) :
    (k_dir = 1 → ∃ δ > (0 : ℝ), ∀ ε ∈ Set.Ioo 0 δ, p + ε • anchorDir2 p k_dir ∈ hexRegion p) ∧
      (∀ r ∈ Set.Ioo (0 : ℝ) 1,
        (∃ δ > (0 : ℝ), ∀ ε ∈ Set.Ioo 0 δ,
          (p + r • legVec2 p k_dir - intVec2 (anchorShiftA k_dir)) + ε • anchorDir2 p k_dir ∈
            hexRegion p) ∧
        (∃ δ > (0 : ℝ), ∀ ε ∈ Set.Ioo 0 δ,
          (p + r • legVec2 p (nextFin3 k_dir) - intVec2 (anchorShiftB k_dir)) +
            ε • anchorDir2 p k_dir ∈ hexRegion p)) := by
  have hlin (i : Fin 3) (n : ℤ × ℤ) (r : ℝ) (j : Fin 3) :
      hexF p j (p + r • legVec2 p i - intVec2 n) =
        hexF p j p + r * hexF p j (legVec2 p i) - hexF p j (intVec2 n) := by
    rw [map_sub, map_add, map_smul, smul_eq_mul]
  refine ⟨fun hk1 ↦ ?_, fun r ⟨hr0, hr1⟩ ↦ ⟨?_, ?_⟩⟩
  · rw [hk1]; refine exists_Ioo_ray_mem_box fun j ↦ ?_
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · rw [hexF_zero_apply, hexF_zero_apply]; dsimp only [anchorDir2]
      rw [hexLower_zero, hexUpper_zero]; exact ⟨Or.inl (by nlinarith), Or.inl (by nlinarith)⟩
    · rw [hexF_one_apply, hexF_one_apply]; dsimp only [anchorDir2]
      rw [hexLower_one, hexUpper_one]
      exact ⟨Or.inr ⟨by ring, by nlinarith⟩, Or.inl (by nlinarith)⟩
    · rw [hexF_two_apply, hexF_two_apply]; dsimp only [anchorDir2]
      rw [hexLower_two, hexUpper_two]
      exact ⟨Or.inr ⟨by ring, by nlinarith⟩, Or.inl (by nlinarith)⟩
  · refine exists_Ioo_ray_mem_box fun j ↦ ?_
    rw [hlin k_dir (anchorShiftA k_dir) r j]
    rcases (show k_dir = 0 ∨ k_dir = 1 ∨ k_dir = 2 by omega) with rfl | rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · rw [hexF_zero_apply, hexF_zero_apply, hexF_zero_apply, hexF_zero_apply,
        hexLower_zero, hexUpper_zero, legVec2_apply, corner2_zero, intVec2_apply]
      dsimp only [anchorDir2, anchorShiftA]; simp only [Prod.fst_sub, Prod.snd_sub]; push_cast
      exact ⟨Or.inr ⟨by ring, by linarith⟩, Or.inl (by linarith)⟩
    · rw [hexF_one_apply, hexF_one_apply, hexF_one_apply, hexF_one_apply,
        hexLower_one, hexUpper_one, legVec2_apply, corner2_zero, intVec2_apply]
      dsimp only [anchorDir2, anchorShiftA]; simp only [Prod.fst_sub, Prod.snd_sub]; push_cast
      exact ⟨Or.inl (by nlinarith), Or.inl (by nlinarith)⟩
    · rw [hexF_two_apply, hexF_two_apply, hexF_two_apply, hexF_two_apply,
        hexLower_two, hexUpper_two, legVec2_apply, corner2_zero, intVec2_apply]
      dsimp only [anchorDir2, anchorShiftA]; simp only [Prod.fst_sub, Prod.snd_sub]; push_cast
      exact ⟨Or.inl (by nlinarith), Or.inl (by nlinarith)⟩
    · rw [hexF_zero_apply, hexF_zero_apply, hexF_zero_apply, hexF_zero_apply,
        hexLower_zero, hexUpper_zero, legVec2_apply, corner2_one, intVec2_apply]
      dsimp only [anchorDir2, anchorShiftA]; simp only [Prod.fst_sub, Prod.snd_sub]; push_cast
      exact ⟨Or.inl (by nlinarith), Or.inl (by nlinarith)⟩
    · rw [hexF_one_apply, hexF_one_apply, hexF_one_apply, hexF_one_apply,
        hexLower_one, hexUpper_one, legVec2_apply, corner2_one, intVec2_apply]
      dsimp only [anchorDir2, anchorShiftA]; simp only [Prod.fst_sub, Prod.snd_sub]; push_cast
      exact ⟨Or.inr ⟨by ring, by nlinarith⟩, Or.inl (by linarith)⟩
    · rw [hexF_two_apply, hexF_two_apply, hexF_two_apply, hexF_two_apply,
        hexLower_two, hexUpper_two, legVec2_apply, corner2_one, intVec2_apply]
      dsimp only [anchorDir2, anchorShiftA]; simp only [Prod.fst_sub, Prod.snd_sub]; push_cast
      exact ⟨Or.inl (by nlinarith), Or.inl (by nlinarith)⟩
    · rw [hexF_zero_apply, hexF_zero_apply, hexF_zero_apply, hexF_zero_apply,
        hexLower_zero, hexUpper_zero, legVec2_apply, corner2_two, intVec2_apply]
      dsimp only [anchorDir2, anchorShiftA]; simp only [Prod.fst_sub, Prod.snd_sub]; push_cast
      exact ⟨Or.inl (by nlinarith), Or.inl (by nlinarith)⟩
    · rw [hexF_one_apply, hexF_one_apply, hexF_one_apply, hexF_one_apply,
        hexLower_one, hexUpper_one, legVec2_apply, corner2_two, intVec2_apply]
      dsimp only [anchorDir2, anchorShiftA]; simp only [Prod.fst_sub, Prod.snd_sub]; push_cast
      exact ⟨Or.inl (by nlinarith), Or.inl (by nlinarith)⟩
    · rw [hexF_two_apply, hexF_two_apply, hexF_two_apply, hexF_two_apply,
        hexLower_two, hexUpper_two, legVec2_apply, corner2_two, intVec2_apply]
      dsimp only [anchorDir2, anchorShiftA]; simp only [Prod.fst_sub, Prod.snd_sub]; push_cast
      exact ⟨Or.inr ⟨by ring, by linarith⟩, Or.inl (by linarith)⟩
  · refine exists_Ioo_ray_mem_box fun j ↦ ?_
    rw [hlin (nextFin3 k_dir) (anchorShiftB k_dir) r j]
    rcases (show k_dir = 0 ∨ k_dir = 1 ∨ k_dir = 2 by omega) with rfl | rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · rw [hexF_zero_apply, hexF_zero_apply, hexF_zero_apply, hexF_zero_apply,
        hexLower_zero, hexUpper_zero, nextFin3_zero, legVec2_apply, corner2_one, intVec2_apply]
      dsimp only [anchorDir2, anchorShiftB]; simp only [Prod.fst_sub, Prod.snd_sub]; push_cast
      exact ⟨Or.inl (by nlinarith), Or.inl (by nlinarith)⟩
    · rw [hexF_one_apply, hexF_one_apply, hexF_one_apply, hexF_one_apply,
        hexLower_one, hexUpper_one, nextFin3_zero, legVec2_apply, corner2_one, intVec2_apply]
      dsimp only [anchorDir2, anchorShiftB]; simp only [Prod.fst_sub, Prod.snd_sub]; push_cast
      exact ⟨Or.inr ⟨by ring, by linarith⟩, Or.inl (by linarith)⟩
    · rw [hexF_two_apply, hexF_two_apply, hexF_two_apply, hexF_two_apply,
        hexLower_two, hexUpper_two, nextFin3_zero, legVec2_apply, corner2_one, intVec2_apply]
      dsimp only [anchorDir2, anchorShiftB]; simp only [Prod.fst_sub, Prod.snd_sub]; push_cast
      exact ⟨Or.inl (by nlinarith), Or.inl (by nlinarith)⟩
    · rw [hexF_zero_apply, hexF_zero_apply, hexF_zero_apply, hexF_zero_apply,
        hexLower_zero, hexUpper_zero, nextFin3_one, legVec2_apply, corner2_two, intVec2_apply]
      dsimp only [anchorDir2, anchorShiftB]; simp only [Prod.fst_sub, Prod.snd_sub]; push_cast
      exact ⟨Or.inl (by nlinarith), Or.inl (by nlinarith)⟩
    · rw [hexF_one_apply, hexF_one_apply, hexF_one_apply, hexF_one_apply,
        hexLower_one, hexUpper_one, nextFin3_one, legVec2_apply, corner2_two, intVec2_apply]
      dsimp only [anchorDir2, anchorShiftB]; simp only [Prod.fst_sub, Prod.snd_sub]; push_cast
      exact ⟨Or.inl (by nlinarith), Or.inl (by nlinarith)⟩
    · rw [hexF_two_apply, hexF_two_apply, hexF_two_apply, hexF_two_apply,
        hexLower_two, hexUpper_two, nextFin3_one, legVec2_apply, corner2_two, intVec2_apply]
      dsimp only [anchorDir2, anchorShiftB]; simp only [Prod.fst_sub, Prod.snd_sub]; push_cast
      exact ⟨Or.inr ⟨by ring, by nlinarith⟩, Or.inl (by linarith)⟩
    · rw [hexF_zero_apply, hexF_zero_apply, hexF_zero_apply, hexF_zero_apply,
        hexLower_zero, hexUpper_zero, nextFin3_two, legVec2_apply, corner2_zero, intVec2_apply]
      dsimp only [anchorDir2, anchorShiftB]; simp only [Prod.fst_sub, Prod.snd_sub]; push_cast
      exact ⟨Or.inl (by nlinarith), Or.inr ⟨by ring, by linarith⟩⟩
    · rw [hexF_one_apply, hexF_one_apply, hexF_one_apply, hexF_one_apply,
        hexLower_one, hexUpper_one, nextFin3_two, legVec2_apply, corner2_zero, intVec2_apply]
      dsimp only [anchorDir2, anchorShiftB]; simp only [Prod.fst_sub, Prod.snd_sub]; push_cast
      exact ⟨Or.inl (by nlinarith), Or.inl (by nlinarith)⟩
    · rw [hexF_two_apply, hexF_two_apply, hexF_two_apply, hexF_two_apply,
        hexLower_two, hexUpper_two, nextFin3_two, legVec2_apply, corner2_zero, intVec2_apply]
      dsimp only [anchorDir2, anchorShiftB]; simp only [Prod.fst_sub, Prod.snd_sub]; push_cast
      exact ⟨Or.inl (by nlinarith), Or.inl (by nlinarith)⟩

private lemma exists_hexCell_of_anchor {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ]
    {⅄ : TorusTripod Λ} (htr : HasOnlyTransverseSelfIntersections ⅄) {q : FlatTorus Λ}
    (hq : q ∈ ({⅄.tripodPoint} : Set (FlatTorus Λ)) ∪ selfIntersectionSet ⅄) :
    ∃ m : LatticeCoset Λ ⅄ → ℤ × ℤ,
      (hexCell Λ ⅄ m).Nonempty ∧ pi2 Λ ⅄ (cellMinPt Λ ⅄ m) = q := by
  obtain ⟨hs₁, hs₂, hs₀⟩ := tripodCenter2_bounds Λ ⅄
  let p := tripodCenter2 Λ ⅄
  have htc : (canonRep Λ ⅄).HasOnlyTransverseSelfIntersections := by
    rwa [← hasOnlyTransverseSelfIntersections_mk_iff, mk_canonRep]
  rw [ImmersedTripod.hasOnlyTransverseSelfIntersections_def] at htc
  have hpt_ne0 : ⅄.tripodPoint ≠ 0 := by
    nth_rw 1 [← mk_canonRep Λ ⅄]; rw [tripodPoint_mk]; exact htc.1
  rcases hq with rfl | hq_si
  · obtain ⟨δ_p, hδ_p, hray_p⟩ := (leg_ray_perturbation hs₁ hs₂ hs₀ 1).1 rfl
    have hray_p' : ∀ ε ∈ Set.Ioo 0 δ_p, p + ε • p ∈ hexRegion p := hray_p
    have hc (c : LatticeCoset Λ ⅄) := exists_ray_shift_for_coset (z₀ := p) (dir := p) c
      fun k₀ i r ⟨hr0, hr1⟩ heq ↦ by
        have hpi : pi2 Λ ⅄ (p + r • legVec2 p i) = ⅄.tripodPoint := by
          rw [← pi2_tripodCenter2 Λ ⅄]; apply (pi2_eq_iff.mpr ?_).symm
          rw [← heq, show p - (p - cosetRep Λ ⅄ c - intVec2 k₀) =
            cosetRep Λ ⅄ c + intVec2 k₀ by ext <;> dsimp <;> ring]
          exact cosetRep_add_intVec2_mem Λ ⅄ c k₀
        rcases eq_or_lt_of_le hr0 with rfl | hrpos
        · exact ⟨(0, 0), δ_p, hδ_p, fun ε hε ↦ by
            rw [show p + (0 : ℝ) • legVec2 p i - intVec2 (0, 0) = p by ext <;> simp]
            exact hray_p' ε hε⟩
        · rcases eq_or_lt_of_le hr1 with rfl | hrlt1
          · exact (hpt_ne0 (hpi.symm.trans (pi2_legVec2_one Λ ⅄ i))).elim
          · exact ((pi2_legVec2_ne htr i).2 hrpos hrlt1 hpi).elim
    obtain ⟨m, δ, hδ, hm_ray⟩ := build_hexCell_from_coset_rays hc
    have hm0 : m 0 = (0, 0) := m_val_of_local_ray hδ hδ_p hm_ray (c := 0) (k := (0, 0))
      fun ε hε ↦ by
        rw [cosetRep_zero, show p + ε • p - ((0, 0) + intVec2 (0, 0)) = p + ε • p by
          ext <;> simp]
        exact hray_p' ε hε
    have hg0 : cellG Λ ⅄ m 0 = (0, 0) := by simp [cosetRep_zero, hm0]
    have hL (j : Fin 3) : cellLower Λ ⅄ m j ≤ hexF p j p := le_of_forall_Ioo_lt hδ fun ε hε ↦ by
      have := (((mem_hexCell_iff_bounds Λ ⅄ m _).mp (hm_ray ε hε)) j).1
      rwa [map_add, map_smul, smul_eq_mul] at this
    have hA1 : cellLower Λ ⅄ m 1 = hexF p 1 p := le_antisymm (hL 1) (by
      have hle := le_cellLower Λ ⅄ m 1 0
      change hexF p 1 (cellG Λ ⅄ m 0) + hexLower p 1 ≤ cellLower Λ ⅄ m 1 at hle
      rw [hg0, hexF_one_apply] at hle; simp only [hexLower_one] at hle
      have hp1 : hexF p 1 p = p.2 := by rw [hexF_one_apply]; ring
      linarith)
    have hA2 : cellLower Λ ⅄ m 2 = hexF p 2 p := le_antisymm (hL 2) (by
      have hle := le_cellLower Λ ⅄ m 2 0
      change hexF p 2 (cellG Λ ⅄ m 0) + hexLower p 2 ≤ cellLower Λ ⅄ m 2 at hle
      rw [hg0, hexF_two_apply] at hle; simp only [hexLower_two] at hle
      have hp2 : hexF p 2 p = p.1 := by rw [hexF_two_apply]; ring
      linarith)
    have hmin := cellMinPt_eq_of_ray_and_active hδ hm_ray (Or.inl ⟨hA1, hA2⟩)
    exact ⟨m, ⟨p + (δ / 2) • p, hm_ray (δ / 2) ⟨half_pos hδ, half_lt_self hδ⟩⟩,
      by rw [hmin, pi2_tripodCenter2]⟩
  · let pc := (posCrossEquivSelfInter htr).symm ⟨q, hq_si⟩
    let a := pc.1.1; let b := pc.1.2; let k_dir := a.1
    have hb_idx : b.1 = nextFin3 k_dir := pc.2.1
    let z₀ := p + a.2.1 • legVec2 p k_dir; let dir : ℝ × ℝ := anchorDir2 p k_dir
    have hpi_z0 : pi2 Λ ⅄ z₀ = q := by
      have hpc_app :=
        congrArg Subtype.val ((posCrossEquivSelfInter htr).apply_symm_apply ⟨q, hq_si⟩)
      rw [posCrossEquivSelfInter_apply_val] at hpc_app
      exact (pi2_legVec2_open Λ ⅄ k_dir a.2.2).trans hpc_app
    have hpi_wb : pi2 Λ ⅄ (p + b.2.1 • legVec2 p (nextFin3 k_dir)) = q := by
      rw [← hb_idx, pi2_legVec2_open Λ ⅄ b.1 b.2.2, ← pc.2.2, ← pi2_legVec2_open Λ ⅄ k_dir a.2.2]
      exact hpi_z0
    let n_a : ℤ × ℤ := anchorShiftA k_dir; let n_b : ℤ × ℤ := anchorShiftB k_dir
    obtain ⟨⟨δ_a, hδ_a, hray_a⟩, _⟩ := (leg_ray_perturbation hs₁ hs₂ hs₀ k_dir).2 a.2.1 a.2.2
    obtain ⟨_, ⟨δ_b, hδ_b, hray_b⟩⟩ := (leg_ray_perturbation hs₁ hs₂ hs₀ k_dir).2 b.2.1 b.2.2
    have hray_a' : ∀ ε ∈ Set.Ioo 0 δ_a,
        (p + a.2.1 • legVec2 p k_dir - intVec2 n_a) + ε • dir ∈ hexRegion p := hray_a
    have hray_b' : ∀ ε ∈ Set.Ioo 0 δ_b,
        (p + b.2.1 • legVec2 p (nextFin3 k_dir) - intVec2 n_b) + ε • dir ∈ hexRegion p := hray_b
    have hc (c : LatticeCoset Λ ⅄) := exists_ray_shift_for_coset (z₀ := z₀) (dir := dir) c
      fun k₀ i r ⟨hr0, hr1⟩ heq ↦ by
        have hpi_r : pi2 Λ ⅄ (p + r • legVec2 p i) = q := by
          rw [← hpi_z0]; apply (pi2_eq_iff.mpr ?_).symm
          rw [← heq, show z₀ - (z₀ - cosetRep Λ ⅄ c - intVec2 k₀) =
            cosetRep Λ ⅄ c + intVec2 k₀ by ext <;> dsimp <;> ring]
          exact cosetRep_add_intVec2_mem Λ ⅄ c k₀
        have hr_pos : 0 < r := lt_of_le_of_ne hr0 fun hr_z ↦
          (vertices_notMem_selfIntersectionSet htr).2
            (by rw [← hr_z, zero_smul, add_zero, pi2_tripodCenter2] at hpi_r; exact hpi_r ▸ hq_si)
        have hr_lt1 : r < 1 := lt_of_le_of_ne hr1 fun hr_o ↦
          (vertices_notMem_selfIntersectionSet htr).1
            (by rw [hr_o, pi2_legVec2_one] at hpi_r; exact hpi_r ▸ hq_si)
        let d_pt : Fin 3 × Set.Ioo (0 : ℝ) 1 := (i, ⟨r, hr_pos, hr_lt1⟩)
        have hne_ab : (openLegParamEquiv Λ ⅄ a).1 ≠ (openLegParamEquiv Λ ⅄ b).1 := fun hEq ↦
          nextFin3_ne k_dir (hb_idx.symm.trans
            (congrArg Prod.fst ((openLegParamEquiv Λ ⅄).injective (Subtype.ext hEq))).symm)
        have hd_imm : (canonRep Λ ⅄).immersion (openLegParamEquiv Λ ⅄ d_pt).1 =
            (canonRep Λ ⅄).immersion (openLegParamEquiv Λ ⅄ a).1 := by
          rw [← pi2_legVec2_open Λ ⅄ i ⟨hr_pos, hr_lt1⟩, hpi_r, ← hpi_z0,
            pi2_legVec2_open Λ ⅄ k_dir a.2.2]
        have hd_or : d_pt = a ∨ d_pt = b :=
          ((htc.2.2 _ (openLegParamEquiv Λ ⅄ a).2 _ (openLegParamEquiv Λ ⅄ b).2 hne_ab pc.2.2).2
            _ (openLegParamEquiv Λ ⅄ d_pt).2 hd_imm).imp
            (fun h ↦ (openLegParamEquiv Λ ⅄).injective (Subtype.ext h))
            (fun h ↦ (openLegParamEquiv Λ ⅄).injective (Subtype.ext h))
        rcases hd_or with hda | hdb
        · have hi : i = k_dir := congrArg Prod.fst hda
          have hr_eq : r = a.2.1 := congrArg (fun x ↦ x.2.1) hda
          subst hi; subst hr_eq; exact ⟨n_a, δ_a, hδ_a, hray_a'⟩
        · have hi : i = nextFin3 k_dir := (congrArg Prod.fst hdb).trans hb_idx
          have hr_eq : r = b.2.1 := congrArg (fun x ↦ x.2.1) hdb
          subst hi; subst hr_eq; exact ⟨n_b, δ_b, hδ_b, hray_b'⟩
    obtain ⟨m, δ, hδ, hm_ray⟩ := build_hexCell_from_coset_rays hc
    have hm0 : m 0 = n_a := m_val_of_local_ray hδ hδ_a hm_ray (c := 0) (k := n_a)
      fun ε hε ↦ by
        rw [cosetRep_zero]; convert hray_a' ε hε using 1; ext <;> dsimp [z₀] <;> ring
    obtain ⟨c_b, k_b, hcb⟩ := (mem_latGamma_iff_cosetRep Λ ⅄
      (z₀ - (p + b.2.1 • legVec2 p (nextFin3 k_dir)))).mp
      (pi2_eq_iff.mp (hpi_z0.trans hpi_wb.symm))
    have hm_cb : m c_b = (k_b.1 + n_b.1, k_b.2 + n_b.2) :=
      m_val_of_local_ray hδ hδ_b hm_ray (c := c_b) (k := (k_b.1 + n_b.1, k_b.2 + n_b.2))
        fun ε hε ↦ by
          convert hray_b' ε hε using 1
          have h1 := congrArg Prod.fst hcb; have h2 := congrArg Prod.snd hcb
          ext <;> (dsimp at h1 h2 ⊢; simp only [intVec2_apply] at h1 h2 ⊢; push_cast; linarith)
    have hg0 : cellG Λ ⅄ m 0 = intVec2 n_a := by simp [cosetRep_zero, hm0]
    have hg_cb : z₀ - cellG Λ ⅄ m c_b = p + b.2.1 • legVec2 p (nextFin3 k_dir) - intVec2 n_b := by
      have h1 := congrArg Prod.fst hcb; have h2 := congrArg Prod.snd hcb
      ext <;> (
        dsimp at h1 h2 ⊢
        simp only [cellG_apply, intVec2_apply] at h1 h2 ⊢
        rw [hm_cb]
        dsimp
        push_cast
        linarith)
    have hL (j : Fin 3) : cellLower Λ ⅄ m j ≤ hexF p j z₀ := le_of_forall_Ioo_lt hδ fun ε hε ↦ by
      have := (((mem_hexCell_iff_bounds Λ ⅄ m _).mp (hm_ray ε hε)) j).1
      rwa [map_add, map_smul, smul_eq_mul] at this
    have hB0_ge : hexF p 0 z₀ ≤ cellUpper Λ ⅄ m 0 := by
      have := le_of_forall_Ioo_lt (a := -cellUpper Λ ⅄ m 0) (b := -hexF p 0 z₀)
        (d := -hexF p 0 dir) hδ fun ε hε ↦ by
          have hb := (((mem_hexCell_iff_bounds Λ ⅄ m _).mp (hm_ray ε hε)) 0).2
          rw [map_add, map_smul, smul_eq_mul] at hb; linarith
      linarith
    have hsup (c : LatticeCoset Λ ⅄) (j : Fin 3)
        (hj : hexF p j (cellG Λ ⅄ m c) + hexLower p j = hexF p j z₀) :
        cellLower Λ ⅄ m j = hexF p j z₀ :=
      le_antisymm (hL j) (hj ▸ le_cellLower Λ ⅄ m j c)
    have hinf0 (h0 : hexF p 0 (cellG Λ ⅄ m c_b) + hexUpper p 0 = hexF p 0 z₀) :
        cellUpper Λ ⅄ m 0 = hexF p 0 z₀ :=
      le_antisymm (h0 ▸ cellUpper_le Λ ⅄ m 0 c_b) hB0_ge
    have hz_sub_cb (j : Fin 3) :
        hexF p j (cellG Λ ⅄ m c_b) = hexF p j z₀ - hexF p j (z₀ - cellG Λ ⅄ m c_b) := by
      rw [map_sub]; ring
    have hact : (cellLower Λ ⅄ m 1 = hexF p 1 z₀ ∧ cellLower Λ ⅄ m 2 = hexF p 2 z₀) ∨
        (cellLower Λ ⅄ m 0 = hexF p 0 z₀ ∧ cellLower Λ ⅄ m 1 = hexF p 1 z₀) ∨
        (cellUpper Λ ⅄ m 0 = hexF p 0 z₀ ∧ cellLower Λ ⅄ m 2 = hexF p 2 z₀) := by
      rcases (show k_dir = 0 ∨ k_dir = 1 ∨ k_dir = 2 by omega) with hk | hk | hk
      · exact Or.inr (Or.inl ⟨hsup 0 0 (by
            rw [hg0]; dsimp [n_a, anchorShiftA, z₀]; rw [hk]
            simp [hexF_zero_apply]; ring),
          hsup c_b 1 (by
            rw [hz_sub_cb, hg_cb]; dsimp [n_b, anchorShiftB]; rw [hk]
            simp [hexF_one_apply]; ring)⟩)
      · exact Or.inl ⟨hsup 0 1 (by
            rw [hg0]; dsimp [n_a, anchorShiftA, z₀]; rw [hk]
            simp [hexF_one_apply]; ring),
          hsup c_b 2 (by
            rw [hz_sub_cb, hg_cb]; dsimp [n_b, anchorShiftB]; rw [hk]
            simp [hexF_two_apply]; ring)⟩
      · exact Or.inr (Or.inr ⟨hinf0 (by
            rw [hz_sub_cb, hg_cb]; dsimp [n_b, anchorShiftB]; rw [hk]
            simp [hexF_zero_apply]; ring),
          hsup 0 2 (by
            rw [hg0]; dsimp [n_a, anchorShiftA, z₀]; rw [hk]
            simp [hexF_two_apply]; ring)⟩)
    have hmin := cellMinPt_eq_of_ray_and_active hδ hm_ray hact
    exact ⟨m, ⟨z₀ + (δ / 2) • dir, hm_ray (δ / 2) ⟨half_pos hδ, half_lt_self hδ⟩⟩,
      by rw [hmin, hpi_z0]⟩

private lemma pi2_image_hexCell_eq_of_cellMinPt_eq {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ]
    {⅄ : TorusTripod Λ} (htr : HasOnlyTransverseSelfIntersections ⅄)
    {m₁ m₂ : LatticeCoset Λ ⅄ → ℤ × ℤ} (hne₁ : (hexCell Λ ⅄ m₁).Nonempty)
    (hne₂ : (hexCell Λ ⅄ m₂).Nonempty)
    (heq : pi2 Λ ⅄ (cellMinPt Λ ⅄ m₁) = pi2 Λ ⅄ (cellMinPt Λ ⅄ m₂)) :
    pi2 Λ ⅄ '' hexCell Λ ⅄ m₁ = pi2 Λ ⅄ '' hexCell Λ ⅄ m₂ := by
  have hγ : cellMinPt Λ ⅄ m₂ - cellMinPt Λ ⅄ m₁ ∈ latGamma Λ ⅄ := pi2_eq_iff.mp heq.symm
  let m₁' := shiftM hγ m₁
  obtain ⟨_, δ₁, hδ₁, hray₁⟩ := cellMinPt_spec htr hne₁
  obtain ⟨_, δ₂, hδ₂, hray₂⟩ := cellMinPt_spec htr hne₂
  let ε := min δ₁ δ₂ / 2
  have hε0 : 0 < ε := half_pos (lt_min hδ₁ hδ₂)
  have hmem₁' : cellMinPt Λ ⅄ m₂ + ε • torusAnchorDir htr (pi2 Λ ⅄ (cellMinPt Λ ⅄ m₂)) ∈
      hexCell Λ ⅄ m₁' := by
    rw [mem_hexCell_shiftM, ← heq,
      show cellMinPt Λ ⅄ m₂ + ε • torusAnchorDir htr (pi2 Λ ⅄ (cellMinPt Λ ⅄ m₁)) -
        (cellMinPt Λ ⅄ m₂ - cellMinPt Λ ⅄ m₁) =
        cellMinPt Λ ⅄ m₁ + ε • torusAnchorDir htr (pi2 Λ ⅄ (cellMinPt Λ ⅄ m₁)) by
        ext <;> dsimp <;> ring]
    exact hray₁ ε ⟨hε0, (half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_left _ _)⟩
  have hmem₂ : cellMinPt Λ ⅄ m₂ + ε • torusAnchorDir htr (pi2 Λ ⅄ (cellMinPt Λ ⅄ m₂)) ∈
      hexCell Λ ⅄ m₂ :=
    hray₂ ε ⟨hε0, (half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_right _ _)⟩
  have hm_eq : m₁' = m₂ := hexCell_eq_of_mem hmem₁' hmem₂
  rw [← hm_eq]; ext w; constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x + (cellMinPt Λ ⅄ m₂ - cellMinPt Λ ⅄ m₁),
      (mem_hexCell_shiftM hγ m₁ _).mpr (by rwa [add_sub_cancel_right]),
      pi2_eq_iff.mpr (by rwa [add_sub_cancel_left])⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y - (cellMinPt Λ ⅄ m₂ - cellMinPt Λ ⅄ m₁), (mem_hexCell_shiftM hγ m₁ y).mp hy,
      pi2_eq_iff.mpr ?_⟩
    rw [mem_latGamma_iff,
      show (y - (cellMinPt Λ ⅄ m₂ - cellMinPt Λ ⅄ m₁)) - y =
        -(cellMinPt Λ ⅄ m₂ - cellMinPt Λ ⅄ m₁) by ext <;> dsimp <;> ring, map_neg]
    exact Λ.neg_mem ((mem_latGamma_iff).mp hγ)

private lemma pi2_cellMinPt_eq_of_inter {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ]
    {⅄ : TorusTripod Λ} {m₁ m₂ : LatticeCoset Λ ⅄ → ℤ × ℤ} {x₁ x₂ : ℝ × ℝ}
    (hx₁ : x₁ ∈ hexCell Λ ⅄ m₁) (hx₂ : x₂ ∈ hexCell Λ ⅄ m₂)
    (hpi : pi2 Λ ⅄ x₁ = pi2 Λ ⅄ x₂) :
    pi2 Λ ⅄ (cellMinPt Λ ⅄ m₁) = pi2 Λ ⅄ (cellMinPt Λ ⅄ m₂) := by
  have hγ : x₂ - x₁ ∈ latGamma Λ ⅄ := pi2_eq_iff.mp hpi.symm
  have hx₂' : x₂ ∈ hexCell Λ ⅄ (shiftM hγ m₁) :=
    (mem_hexCell_shiftM hγ m₁ x₂).mpr (by convert hx₁ using 1; ext <;> dsimp <;> ring)
  have hm_eq : shiftM hγ m₁ = m₂ := hexCell_eq_of_mem hx₂' hx₂
  rw [← hm_eq, cellMinPt_shiftM]
  exact (pi2_eq_iff.mpr (by rwa [add_sub_cancel_left])).symm

/-- Bijection between connected components of `(⅄.image)ᶜ` on `FlatTorus Λ` and the anchor set
`{⅄.tripodPoint} ∪ selfIntersectionSet ⅄` under `HasOnlyTransverseSelfIntersections ⅄`. -/
noncomputable def equivConnectedComponentsComplImage {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ]
    {⅄ : TorusTripod Λ} (htr : HasOnlyTransverseSelfIntersections ⅄) :
    ConnectedComponents ((⅄.image)ᶜ : Set (FlatTorus Λ)) ≃
      ↑(({⅄.tripodPoint} : Set (FlatTorus Λ)) ∪ selfIntersectionSet ⅄) := by
  let α := ↑((⅄.image)ᶜ : Set (FlatTorus Λ))
  let ι := ↑(({⅄.tripodPoint} : Set (FlatTorus Λ)) ∪ selfIntersectionSet ⅄)
  let U : ι → Set α := fun q ↦
    {x : α | ∃ m : LatticeCoset Λ ⅄ → ℤ × ℤ,
      x.1 ∈ pi2 Λ ⅄ '' hexCell Λ ⅄ m ∧ pi2 Λ ⅄ (cellMinPt Λ ⅄ m) = q.1}
  have hU_single (q : ι) : ∃ m₀ : LatticeCoset Λ ⅄ → ℤ × ℤ,
      (hexCell Λ ⅄ m₀).Nonempty ∧ pi2 Λ ⅄ (cellMinPt Λ ⅄ m₀) = q.1 ∧
      U q = Subtype.val ⁻¹' (pi2 Λ ⅄ '' hexCell Λ ⅄ m₀) := by
    obtain ⟨m₀, hne₀, hmin₀⟩ := exists_hexCell_of_anchor htr q.2
    refine ⟨m₀, hne₀, hmin₀, ?_⟩
    ext x; constructor
    · rintro ⟨m, ⟨y, hy, hyx⟩, hmin⟩
      rw [← pi2_image_hexCell_eq_of_cellMinPt_eq htr ⟨y, hy⟩ hne₀ (hmin.trans hmin₀.symm)]
      exact ⟨y, hy, hyx⟩
    · intro hx; exact ⟨m₀, hx, hmin₀⟩
  have hopen (q : ι) : IsOpen (U q) := by
    obtain ⟨m₀, _, _, hEq⟩ := hU_single q
    rw [hEq]; exact ((isOpenMap_pi2 Λ ⅄) _ (isOpen_hexCell Λ ⅄ m₀)).preimage continuous_subtype_val
  have hdisj : Pairwise (Function.onFun Disjoint U) := by
    intro q₁ q₂ hne
    change Disjoint (U q₁) (U q₂)
    rw [Set.disjoint_left]
    rintro x ⟨m₁, ⟨y₁, hy₁, hy₁x⟩, hmin₁⟩ ⟨m₂, ⟨y₂, hy₂, hy₂x⟩, hmin₂⟩
    exact hne (Subtype.ext (hmin₁.symm.trans
      ((pi2_cellMinPt_eq_of_inter hy₁ hy₂ (hy₁x.trans hy₂x.symm)).trans hmin₂)))
  have hunion : ⋃ q : ι, U q = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨y, hy⟩ := surjective_pi2 Λ ⅄ x.1
    obtain ⟨m, hm, _⟩ := (notMem_image_iff_existsUnique_hexCell Λ ⅄ y).mp (hy.symm ▸ x.2)
    have hanch := (cellMinPt_spec htr ⟨y, hm⟩).1
    exact ⟨⟨pi2 Λ ⅄ (cellMinPt Λ ⅄ m), hanch⟩, m, ⟨y, hm, hy⟩, rfl⟩
  have hclopen (q : ι) : IsClopen (U q) := by
    refine ⟨?_, hopen q⟩
    rw [← isOpen_compl_iff]
    have hcompl : (U q)ᶜ = ⋃ q' ∈ {q' : ι | q' ≠ q}, U q' := by
      ext x; simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
      constructor
      · intro hnot
        have hx : x ∈ ⋃ q' : ι, U q' := hunion ▸ Set.mem_univ x
        obtain ⟨q', hq'⟩ := Set.mem_iUnion.mp hx
        exact ⟨q', fun heq ↦ hnot (heq ▸ hq'), hq'⟩
      · rintro ⟨q', hne, hq'⟩ hq
        exact Set.disjoint_left.mp (hdisj hne) hq' hq
    rw [hcompl]; exact isOpen_biUnion fun q' _ ↦ hopen q'
  have hconn (q : ι) : IsConnected (U q) := by
    obtain ⟨m₀, hne₀, _, hEq⟩ := hU_single q
    have hconn_cell : IsConnected (hexCell Λ ⅄ m₀) := (convex_hexCell Λ ⅄ m₀).isConnected hne₀
    let _ : ConnectedSpace (hexCell Λ ⅄ m₀) := isConnected_iff_connectedSpace.mp hconn_cell
    let f : hexCell Λ ⅄ m₀ → α := fun y ↦ ⟨pi2 Λ ⅄ y.1, hexCell_notMem_image y.2⟩
    have hf_cont : Continuous f :=
      Continuous.subtype_mk ((continuous_pi2 Λ ⅄).comp continuous_subtype_val) _
    have hrange : Set.range f = U q := by
      rw [hEq]; ext x; constructor
      · rintro ⟨y, rfl⟩; exact ⟨y.1, y.2, rfl⟩
      · rintro ⟨y, hy, hyx⟩; exact ⟨⟨y, hy⟩, Subtype.ext hyx⟩
    rw [← hrange]; exact isConnected_range hf_cont
  exact ConnectedComponents.equivOfIsClopenOfIsConnected hclopen hdisj hunion hconn

/-- Finiteness of the connected components of `(⅄.image)ᶜ` under
`HasOnlyTransverseSelfIntersections ⅄`. -/
theorem finite_connectedComponents_compl_image {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ]
    {⅄ : TorusTripod Λ} (htr : HasOnlyTransverseSelfIntersections ⅄) :
    Finite (ConnectedComponents ((⅄.image)ᶜ : Set (FlatTorus Λ))) := by
  have hfin : (({⅄.tripodPoint} : Set (FlatTorus Λ)) ∪ selfIntersectionSet ⅄).Finite :=
    (Set.finite_singleton ⅄.tripodPoint).union (finite_selfIntersectionSet htr)
  have _ : Finite ↑(({⅄.tripodPoint} : Set (FlatTorus Λ)) ∪ selfIntersectionSet ⅄) :=
    hfin.to_subtype
  exact Finite.of_equiv _ (equivConnectedComponentsComplImage htr).symm

/-- **Complement region count**: the complement `(⅄.image)ᶜ` of a tripod `⅄` with only transverse
self-intersections on `FlatTorus Λ` has `n = latticeIndex Λ ⅄` connected components. -/
theorem card_connectedComponents_compl_image {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ]
    {⅄ : TorusTripod Λ} (htr : HasOnlyTransverseSelfIntersections ⅄) :
    Nat.card (ConnectedComponents ((⅄.image)ᶜ : Set (FlatTorus Λ))) = latticeIndex Λ ⅄ := by
  rw [Nat.card_congr (equivConnectedComponentsComplImage htr), Nat.card_coe_set_eq,
    Set.ncard_union_eq (Set.disjoint_singleton_left.mpr (vertices_notMem_selfIntersectionSet htr).2)
      (Set.finite_singleton _) (finite_selfIntersectionSet htr),
    Set.ncard_singleton, ncard_selfIntersectionSet_eq htr]
  have hn := one_le_latticeIndex Λ ⅄
  omega

end RegionCounting

end TorusTripod

end Papers.arxiv_2111_01891
