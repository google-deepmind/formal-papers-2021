module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Shvartsman, "On the Core of a Low
   Dimensional Set-Valued Mapping", arXiv:2102.07609v2, https://arxiv.org/abs/2102.07609
   (published in Rev. Mat. Iberoam. 2022, https://doi.org/10.4171/rmi/1334). Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.LipschitzSelection.Defs
public import Mathlib.Analysis.Normed.Lp.PiLp

import Mathlib.Analysis.Convex.Radon
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Rectangular Hulls of Plane Convex Sets in `ℓ_∞^2` (`arXiv:2102.07609v2`, Section 5.2)

Formalization (under standard Lean axioms) of Section 5.2 (*Rectangular hulls of plane convex sets*,
`THE_CORE_VERSION_2_ARXIV_JAN_2022_.tex`, lines `5143–5280`) of Pavel Shvartsman, *On the Core of a
Low Dimensional Set-Valued Mapping*, `arXiv:2102.07609v2`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2102_07609`:

- **Axis-aligned rectangles and rectangular hulls**:
  `Papers.arxiv_2102_07609.IsAxisAlignedRect`,
  `Papers.arxiv_2102_07609.isAxisAlignedRect_def`,
  `Papers.arxiv_2102_07609.isAxisAlignedRect_iff`,
  `Papers.arxiv_2102_07609.IsAxisAlignedRect.nonempty`,
  `Papers.arxiv_2102_07609.IsAxisAlignedRect.isCompact`,
  `Papers.arxiv_2102_07609.IsAxisAlignedRect.isClosed`,
  `Papers.arxiv_2102_07609.IsAxisAlignedRect.convex`,
  `Papers.arxiv_2102_07609.rectHull`, `Papers.arxiv_2102_07609.rectHull_def`,
  `Papers.arxiv_2102_07609.subset_rectHull`, `Papers.arxiv_2102_07609.rectHull_mono`,
  `Papers.arxiv_2102_07609.rectHull_empty`, `Papers.arxiv_2102_07609.rectHull_univ`,
  `Papers.arxiv_2102_07609.IsAxisAlignedRect.rectHull_eq`,
  `Papers.arxiv_2102_07609.rectHull_eq_prod_Icc`,
  `Papers.arxiv_2102_07609.isAxisAlignedRect_rectHull`,
  `Papers.arxiv_2102_07609.isCompact_rectHull`,
  `Papers.arxiv_2102_07609.convex_rectHull`.
- **Coordinate projections, axis-strip representation, and ball commutation**:
  `Papers.arxiv_2102_07609.mem_rectHull_iff_exists_coord`,
  `Papers.arxiv_2102_07609.rectHull_eq_inter_axes`,
  `Papers.arxiv_2102_07609.rectHull_add_closedBall`,
  `Papers.arxiv_2102_07609.inter_isAxisAlignedRect_add_closedBall`,
  `Papers.arxiv_2102_07609.inter_add_closedBall_eq_inter_rectHull`,
  `Papers.arxiv_2102_07609.inter_closedThickening_eq_inter_rectHull`.

## Source correspondence

- Definition 5.3, Eq. (5.6): `Papers.arxiv_2102_07609.IsAxisAlignedRect`,
  `Papers.arxiv_2102_07609.rectHull`, `Papers.arxiv_2102_07609.rectHull_eq_prod_Icc`,
  `Papers.arxiv_2102_07609.mem_rectHull_iff_exists_coord`,
  `Papers.arxiv_2102_07609.rectHull_eq_inter_axes`.
- Lemma 5.4, Eq. (5.7):
  `Papers.arxiv_2102_07609.inter_add_closedBall_eq_inter_rectHull`,
  `Papers.arxiv_2102_07609.inter_closedThickening_eq_inter_rectHull`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2102_07609

public section

open Set Convex Metric
open scoped NNReal ENNReal Pointwise

/-! ### Rectangular hulls of plane convex sets (Definition 5.3, Eq. (5.6), Lemma 5.4) -/

section RectHull

private lemma finrank_piLp_top_fin_two :
    Module.finrank ℝ (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) = 2 := by
  rw [(WithLp.linearEquiv ⊤ ℝ (Fin 2 → ℝ)).finrank_eq, Module.finrank_fin_fun]

private lemma mem_closedBall_piLp_top_iff {a x : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)} {r : ℝ} (hr : 0 ≤ r) :
    x ∈ Metric.closedBall a r ↔ |x 0 - a 0| ≤ r ∧ |x 1 - a 1| ≤ r := by
  rw [Metric.mem_closedBall, dist_eq_norm, ← PiLp.norm_ofLp, pi_norm_le_iff_of_nonneg hr]
  simp only [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, Fin.forall_fin_two]

private lemma mem_closedBall_zero_piLp_top_iff {x : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)} {r : ℝ}
    (hr : 0 ≤ r) :
    x ∈ Metric.closedBall (0 : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) r ↔ |x 0| ≤ r ∧ |x 1| ≤ r := by
  simpa using mem_closedBall_piLp_top_iff (a := 0) (x := x) hr

private lemma mem_rect_add_closedBall_iff {A B : Set ℝ} {r : ℝ} (hr : 0 ≤ r)
    {x : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)} :
    x ∈ {y : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) | y 0 ∈ A ∧ y 1 ∈ B} +
        Metric.closedBall (0 : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) r ↔
      x 0 ∈ A + Metric.closedBall (0 : ℝ) r ∧ x 1 ∈ B + Metric.closedBall (0 : ℝ) r := by
  constructor
  · rintro ⟨y, ⟨hy0, hy1⟩, u, hu, rfl⟩
    obtain ⟨hu0, hu1⟩ := (mem_closedBall_zero_piLp_top_iff hr).mp hu
    exact ⟨Set.mem_add.mpr ⟨y 0, hy0, u 0, by simpa [Metric.mem_closedBall] using hu0, rfl⟩,
      Set.mem_add.mpr ⟨y 1, hy1, u 1, by simpa [Metric.mem_closedBall] using hu1, rfl⟩⟩
  · rintro ⟨hx0, hx1⟩
    obtain ⟨y0, hy0, u0, hu0, hxy0⟩ := Set.mem_add.mp hx0
    obtain ⟨y1, hy1, u1, hu1, hxy1⟩ := Set.mem_add.mp hx1
    let y : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp ⊤ ![y0, y1]
    let u : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp ⊤ ![u0, u1]
    refine Set.mem_add.mpr ⟨y, ⟨hy0, hy1⟩, u, (mem_closedBall_zero_piLp_top_iff hr).mpr
      ⟨by simpa [u, Metric.mem_closedBall] using hu0,
       by simpa [u, Metric.mem_closedBall] using hu1⟩, ?_⟩
    ext i; fin_cases i <;> [simpa [y, u] using hxy0; simpa [y, u] using hxy1]

private lemma inter_Icc_add_closedBall {a₁ b₁ a₂ b₂ τ : ℝ}
    (hne : (Set.Icc a₁ b₁ ∩ Set.Icc a₂ b₂).Nonempty) (hτ : 0 ≤ τ) :
    (Set.Icc a₁ b₁ ∩ Set.Icc a₂ b₂) + Metric.closedBall (0 : ℝ) τ =
      (Set.Icc a₁ b₁ + Metric.closedBall (0 : ℝ) τ) ∩
        (Set.Icc a₂ b₂ + Metric.closedBall (0 : ℝ) τ) := by
  refine Subset.antisymm
    (Set.subset_inter (Set.add_subset_add_right Set.inter_subset_left)
      (Set.add_subset_add_right Set.inter_subset_right)) ?_
  rintro x ⟨hx₁, hx₂⟩
  obtain ⟨y₁, ⟨ha₁, hb₁⟩, u₁, hu₁, rfl⟩ := Set.mem_add.mp hx₁
  obtain ⟨y₂, ⟨ha₂, hb₂⟩, u₂, hu₂, hxy⟩ := Set.mem_add.mp hx₂
  obtain ⟨p, ⟨hpa₁, hpb₁⟩, ⟨hpa₂, hpb₂⟩⟩ := hne
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hu₁ hu₂
  have hle : max a₁ a₂ ≤ min b₁ b₂ :=
    le_min (max_le (hpa₁.trans hpb₁) (hpa₂.trans hpb₁))
      (max_le (hpa₁.trans hpb₂) (hpa₂.trans hpb₂))
  let y : ℝ := max (max a₁ a₂) (y₁ + u₁ - τ)
  have hy_ge : max a₁ a₂ ≤ y := le_max_left _ _
  have hy_le : y ≤ min b₁ b₂ := max_le hle (le_min (by linarith) (by linarith))
  have hy_ball : y₁ + u₁ - y ∈ Metric.closedBall (0 : ℝ) τ := by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
    have h1 : y₁ + u₁ - τ ≤ y := le_max_right _ _
    have h2 : y ≤ y₁ + u₁ + τ :=
      max_le (max_le (by linarith) (by linarith)) (by linarith)
    exact ⟨by linarith, by linarith⟩
  refine Set.mem_add.mpr ⟨y, ⟨⟨(le_max_left a₁ a₂).trans hy_ge, hy_le.trans (min_le_left b₁ b₂)⟩,
    ⟨(le_max_right a₁ a₂).trans hy_ge, hy_le.trans (min_le_right b₁ b₂)⟩⟩,
    y₁ + u₁ - y, hy_ball, add_sub_cancel y (y₁ + u₁)⟩

/-- A nonempty bounded closed axis-aligned rectangle `[a₁, b₁] × [a₂, b₂]` in `ℓ_∞^2`
(Definition 5.3). -/
@[expose] def IsAxisAlignedRect (R : Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))) : Prop :=
  ∃ a₁ b₁ a₂ b₂ : ℝ, a₁ ≤ b₁ ∧ a₂ ≤ b₂ ∧
    R = {x | x 0 ∈ Set.Icc a₁ b₁ ∧ x 1 ∈ Set.Icc a₂ b₂}

/-- Definitional expansion of `Papers.arxiv_2102_07609.IsAxisAlignedRect`. -/
theorem isAxisAlignedRect_def (R : Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))) :
    IsAxisAlignedRect R = ∃ a₁ b₁ a₂ b₂ : ℝ, a₁ ≤ b₁ ∧ a₂ ≤ b₂ ∧
      R = {x | x 0 ∈ Set.Icc a₁ b₁ ∧ x 1 ∈ Set.Icc a₂ b₂} := rfl

@[simp, grind =]
theorem isAxisAlignedRect_iff {R : Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))} :
    IsAxisAlignedRect R ↔ ∃ a₁ b₁ a₂ b₂ : ℝ, a₁ ≤ b₁ ∧ a₂ ≤ b₂ ∧
      R = {x | x 0 ∈ Set.Icc a₁ b₁ ∧ x 1 ∈ Set.Icc a₂ b₂} := Iff.rfl

/-- Every axis-aligned rectangle is nonempty. -/
theorem IsAxisAlignedRect.nonempty {R : Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))}
    (hR : IsAxisAlignedRect R) : R.Nonempty := by
  obtain ⟨a₁, b₁, a₂, b₂, h1, h2, rfl⟩ := hR
  exact ⟨WithLp.toLp ⊤ ![a₁, a₂], ⟨le_rfl, h1⟩, ⟨le_rfl, h2⟩⟩

/-- Every axis-aligned rectangle is compact. -/
theorem IsAxisAlignedRect.isCompact {R : Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))}
    (hR : IsAxisAlignedRect R) : IsCompact R := by
  obtain ⟨a₁, b₁, a₂, b₂, _, _, rfl⟩ := hR
  let φ : ℝ × ℝ → PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) := fun p ↦ WithLp.toLp ⊤ ![p.1, p.2]
  have hcont : Continuous φ := (PiLp.continuous_toLp ⊤ (fun _ : Fin 2 ↦ ℝ)).comp
    (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd])
  have heq : {x : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) | x 0 ∈ Set.Icc a₁ b₁ ∧ x 1 ∈ Set.Icc a₂ b₂} =
      φ '' (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) := by
    ext x; exact ⟨fun ⟨h0, h1⟩ ↦ ⟨(x 0, x 1), ⟨h0, h1⟩, by ext i; fin_cases i <;> rfl⟩,
      fun ⟨⟨_, _⟩, h, hx⟩ ↦ hx ▸ h⟩
  exact heq ▸ (isCompact_Icc.prod isCompact_Icc).image hcont

/-- Every axis-aligned rectangle is closed. -/
theorem IsAxisAlignedRect.isClosed {R : Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))}
    (hR : IsAxisAlignedRect R) : IsClosed R := hR.isCompact.isClosed

/-- Every axis-aligned rectangle is convex over `ℝ`. -/
theorem IsAxisAlignedRect.convex {R : Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))}
    (hR : IsAxisAlignedRect R) : Convex ℝ R := by
  obtain ⟨a₁, b₁, a₂, b₂, _, _, rfl⟩ := hR
  exact fun _ hx _ hy _ _ hu hv huv ↦
    ⟨by simpa using convex_Icc a₁ b₁ hx.1 hy.1 hu hv huv,
     by simpa using convex_Icc a₂ b₂ hx.2 hy.2 hu hv huv⟩

/-- **Rectangular hull** `H[S]` of a subset `S ⊆ ℓ_∞^2` (Definition 5.3): the intersection of all
bounded closed axis-aligned rectangles containing `S`. -/
@[expose] def rectHull (S : Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))) : Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) :=
  ⋂₀ {R | IsAxisAlignedRect R ∧ S ⊆ R}

/-- Definitional expansion of `Papers.arxiv_2102_07609.rectHull`. -/
theorem rectHull_def (S : Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))) :
    rectHull S = ⋂₀ {R | IsAxisAlignedRect R ∧ S ⊆ R} := rfl

/-- Every set `S ⊆ ℓ_∞^2` is contained in its rectangular hull `rectHull S`. -/
theorem subset_rectHull (S : Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))) : S ⊆ rectHull S :=
  fun _ hx ↦ Set.mem_sInter.mpr fun _ hR ↦ hR.2 hx

/-- Monotonicity of `Papers.arxiv_2102_07609.rectHull`. -/
theorem rectHull_mono {S₁ S₂ : Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))} (h : S₁ ⊆ S₂) :
    rectHull S₁ ⊆ rectHull S₂ := Set.sInter_subset_sInter fun _ hR ↦ ⟨hR.1, h.trans hR.2⟩

/-- The rectangular hull of the empty set is empty. -/
theorem rectHull_empty : rectHull (∅ : Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  have h0 := Set.mem_sInter.mp hx
    {y : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) | y 0 ∈ Set.Icc (0 : ℝ) 0 ∧ y 1 ∈ Set.Icc (0 : ℝ) 0}
    ⟨⟨0, 0, 0, 0, le_rfl, le_rfl, rfl⟩, Set.empty_subset _⟩
  have h1 := Set.mem_sInter.mp hx
    {y : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) | y 0 ∈ Set.Icc (1 : ℝ) 1 ∧ y 1 ∈ Set.Icc (1 : ℝ) 1}
    ⟨⟨1, 1, 1, 1, le_rfl, le_rfl, rfl⟩, Set.empty_subset _⟩
  linarith [le_antisymm h0.1.2 h0.1.1, le_antisymm h1.1.2 h1.1.1]

/-- The rectangular hull of `Set.univ` is `Set.univ`. -/
theorem rectHull_univ : rectHull (Set.univ : Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))) = Set.univ :=
  Set.eq_univ_of_subset (subset_rectHull Set.univ) rfl

/-- Every axis-aligned rectangle equals its own rectangular hull. -/
theorem IsAxisAlignedRect.rectHull_eq {R : Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))}
    (hR : IsAxisAlignedRect R) : rectHull R = R :=
  Subset.antisymm (Set.sInter_subset_of_mem ⟨hR, Subset.rfl⟩) (subset_rectHull R)

/-- Coordinate-interval formula for `rectHull S` when `S` is nonempty and bounded:
`rectHull S = [inf proj₀ S, sup proj₀ S] × [inf proj₁ S, sup proj₁ S]`. -/
theorem rectHull_eq_prod_Icc {S : Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))}
    (hne : S.Nonempty) (hbdd : Bornology.IsBounded S) :
    rectHull S =
      {x | x 0 ∈ Set.Icc (sInf ((fun y ↦ y 0) '' S)) (sSup ((fun y ↦ y 0) '' S)) ∧
        x 1 ∈ Set.Icc (sInf ((fun y ↦ y 1) '' S)) (sSup ((fun y ↦ y 1) '' S))} := by
  obtain ⟨C, hC⟩ := hbdd.subset_closedBall (0 : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))
  have hne0 : ((fun y : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) ↦ y 0) '' S).Nonempty := hne.image _
  have hne1 : ((fun y : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) ↦ y 1) '' S).Nonempty := hne.image _
  obtain ⟨y₀, hy₀⟩ := hne
  have hC0 : 0 ≤ C := dist_nonneg.trans (Metric.mem_closedBall.mp (hC hy₀))
  have hcoord_bdd : ∀ i : Fin 2,
      BddBelow ((fun y : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) ↦ y i) '' S) ∧
      BddAbove ((fun y : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) ↦ y i) '' S) := fun i ↦
    ⟨⟨-C, by rintro _ ⟨y, hy, rfl⟩; have hbi := (mem_closedBall_zero_piLp_top_iff hC0).mp (hC hy)
             fin_cases i <;> [exact (abs_le.mp hbi.1).1; exact (abs_le.mp hbi.2).1]⟩,
     ⟨C, by rintro _ ⟨y, hy, rfl⟩; have hbi := (mem_closedBall_zero_piLp_top_iff hC0).mp (hC hy)
            fin_cases i <;> [exact (abs_le.mp hbi.1).2; exact (abs_le.mp hbi.2).2]⟩⟩
  let R₀ : Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) :=
    {x | x 0 ∈ Set.Icc (sInf ((fun y ↦ y 0) '' S)) (sSup ((fun y ↦ y 0) '' S)) ∧
      x 1 ∈ Set.Icc (sInf ((fun y ↦ y 1) '' S)) (sSup ((fun y ↦ y 1) '' S))}
  have hR₀ : IsAxisAlignedRect R₀ ∧ S ⊆ R₀ :=
    ⟨⟨_, _, _, _,
      (csInf_le (hcoord_bdd 0).1 ⟨y₀, hy₀, rfl⟩).trans (le_csSup (hcoord_bdd 0).2 ⟨y₀, hy₀, rfl⟩),
      (csInf_le (hcoord_bdd 1).1 ⟨y₀, hy₀, rfl⟩).trans (le_csSup (hcoord_bdd 1).2 ⟨y₀, hy₀, rfl⟩),
      rfl⟩, fun y hy ↦
    ⟨⟨csInf_le (hcoord_bdd 0).1 ⟨y, hy, rfl⟩, le_csSup (hcoord_bdd 0).2 ⟨y, hy, rfl⟩⟩,
     ⟨csInf_le (hcoord_bdd 1).1 ⟨y, hy, rfl⟩, le_csSup (hcoord_bdd 1).2 ⟨y, hy, rfl⟩⟩⟩⟩
  refine Subset.antisymm (Set.sInter_subset_of_mem hR₀) fun x hx ↦ Set.mem_sInter.mpr ?_
  rintro R ⟨⟨a₁, b₁, a₂, b₂, _, _, rfl⟩, hSR⟩
  exact ⟨⟨(le_csInf hne0 (by rintro _ ⟨y, hy, rfl⟩; exact (hSR hy).1.1)).trans hx.1.1,
      hx.1.2.trans (csSup_le hne0 (by rintro _ ⟨y, hy, rfl⟩; exact (hSR hy).1.2))⟩,
    ⟨(le_csInf hne1 (by rintro _ ⟨y, hy, rfl⟩; exact (hSR hy).2.1)).trans hx.2.1,
      hx.2.2.trans (csSup_le hne1 (by rintro _ ⟨y, hy, rfl⟩; exact (hSR hy).2.2))⟩⟩

/-- For nonempty bounded `S ⊆ ℓ_∞^2`, `rectHull S` is an axis-aligned rectangle. -/
theorem isAxisAlignedRect_rectHull {S : Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))}
    (hne : S.Nonempty) (hbdd : Bornology.IsBounded S) : IsAxisAlignedRect (rectHull S) := by
  have hsub := subset_rectHull S; rw [rectHull_eq_prod_Icc hne hbdd] at hsub ⊢
  obtain ⟨x, hx⟩ := hne
  exact ⟨_, _, _, _, (hsub hx).1.1.trans (hsub hx).1.2, (hsub hx).2.1.trans (hsub hx).2.2, rfl⟩

/-- For nonempty bounded `S ⊆ ℓ_∞^2`, `rectHull S` is compact. -/
theorem isCompact_rectHull {S : Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))}
    (hne : S.Nonempty) (hbdd : Bornology.IsBounded S) : IsCompact (rectHull S) :=
  (isAxisAlignedRect_rectHull hne hbdd).isCompact

/-- For nonempty bounded `S ⊆ ℓ_∞^2`, `rectHull S` is convex over `ℝ`. -/
theorem convex_rectHull {S : Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))}
    (hne : S.Nonempty) (hbdd : Bornology.IsBounded S) : Convex ℝ (rectHull S) :=
  (isAxisAlignedRect_rectHull hne hbdd).convex

private lemma coord_image_eq_Icc_of_isCompact_convex {S : Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))}
    (hne : S.Nonempty) (hcomp : IsCompact S) (hconv : Convex ℝ S) (i : Fin 2) :
    (fun y : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) ↦ y i) '' S =
      Set.Icc (sInf ((fun y ↦ y i) '' S)) (sSup ((fun y ↦ y i) '' S)) := by
  let L : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) →ₗ[ℝ] ℝ :=
    (LinearMap.proj i).comp (WithLp.linearEquiv ⊤ ℝ (Fin 2 → ℝ)).toLinearMap
  have hcomp' : IsCompact (L '' S) :=
    hcomp.image ((continuous_apply i).comp (PiLp.continuous_ofLp ⊤ _))
  exact Subset.antisymm
    (fun _ ht ↦ ⟨csInf_le hcomp'.bddBelow ht, le_csSup hcomp'.bddAbove ht⟩)
    (fun _ ht ↦ (hconv.linear_image L).ordConnected.out
      (hcomp'.sInf_mem (hne.image L)) (hcomp'.sSup_mem (hne.image L)) ht)

/-- Coordinate-projection characterization of `rectHull S` for nonempty compact convex `S`:
`x ∈ rectHull S ↔ (∃ y ∈ S, y 0 = x 0) ∧ (∃ z ∈ S, z 1 = x 1)`. -/
theorem mem_rectHull_iff_exists_coord {S : Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))}
    (hne : S.Nonempty) (hcomp : IsCompact S) (hconv : Convex ℝ S)
    {x : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)} :
    x ∈ rectHull S ↔ (∃ y ∈ S, y 0 = x 0) ∧ (∃ z ∈ S, z 1 = x 1) := by
  rw [rectHull_eq_prod_Icc hne hcomp.isBounded,
    ← coord_image_eq_Icc_of_isCompact_convex hne hcomp hconv 0,
    ← coord_image_eq_Icc_of_isCompact_convex hne hcomp hconv 1]
  rfl

/-- **Axis-strip intersection formula for the rectangular hull** (Eq. (5.6)): for every
nonempty compact convex `S ⊆ ℓ_∞^2`,
`rectHull S = (S + Ox₁) ∩ (S + Ox₂)`, where `Ox₁ = {v | v 1 = 0}` and `Ox₂ = {v | v 0 = 0}`. -/
theorem rectHull_eq_inter_axes {S : Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))}
    (hne : S.Nonempty) (hcomp : IsCompact S) (hconv : Convex ℝ S) :
    rectHull S =
      (S + {v : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) | v 1 = 0}) ∩
        (S + {v : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) | v 0 = 0}) := by
  ext x
  rw [mem_rectHull_iff_exists_coord hne hcomp hconv]
  constructor
  · rintro ⟨⟨y, hyS, hy0⟩, ⟨z, hzS, hz1⟩⟩
    exact ⟨Set.mem_add.mpr ⟨z, hzS, x - z, by change x 1 - z 1 = 0; linarith, add_sub_cancel z x⟩,
      Set.mem_add.mpr ⟨y, hyS, x - y, by change x 0 - y 0 = 0; linarith, add_sub_cancel y x⟩⟩
  · rintro ⟨hx1, hx0⟩
    obtain ⟨z, hzS, u, hu, hzu⟩ := Set.mem_add.mp hx1
    obtain ⟨y, hyS, v, hv, hyv⟩ := Set.mem_add.mp hx0
    have hv0 : v 0 = 0 := hv
    have hu1 : u 1 = 0 := hu
    have h0 : y 0 + v 0 = x 0 := congrArg (fun p : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) ↦ p 0) hyv
    have h1 : z 1 + u 1 = x 1 := congrArg (fun p : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) ↦ p 1) hzu
    exact ⟨⟨y, hyS, by linarith⟩, ⟨z, hzS, by linarith⟩⟩

/-- **Rectangular hull commutes with `ℓ_∞^2` closed balls**: for nonempty compact convex
`S ⊆ ℓ_∞^2` and `0 ≤ τ`, `rectHull (S + B(0, τ)) = rectHull S + B(0, τ)`. -/
theorem rectHull_add_closedBall {S : Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))}
    (hne : S.Nonempty) (hcomp : IsCompact S) (hconv : Convex ℝ S) {τ : ℝ} (hτ : 0 ≤ τ) :
    rectHull (S + Metric.closedBall (0 : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) τ) =
      rectHull S + Metric.closedBall (0 : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) τ := by
  have hR_eq : rectHull S = {x | x 0 ∈ (fun y ↦ y 0) '' S ∧ x 1 ∈ (fun y ↦ y 1) '' S} := by
    ext x; exact mem_rectHull_iff_exists_coord hne hcomp hconv
  ext x
  rw [mem_rectHull_iff_exists_coord (hne.add (Metric.nonempty_closedBall.mpr hτ))
    (hcomp.add (isCompact_closedBall 0 τ)) (hconv.add (convex_closedBall 0 τ)), hR_eq,
    mem_rect_add_closedBall_iff hτ]
  constructor
  · rintro ⟨⟨w, hw, hw0⟩, ⟨z, hz, hz1⟩⟩
    obtain ⟨y, hyS, u, hu, rfl⟩ := Set.mem_add.mp hw
    obtain ⟨y', hy'S, u', hu', rfl⟩ := Set.mem_add.mp hz
    exact ⟨Set.mem_add.mpr ⟨y 0, ⟨y, hyS, rfl⟩, u 0,
        by simpa [Metric.mem_closedBall] using ((mem_closedBall_zero_piLp_top_iff hτ).mp hu).1,
        hw0⟩,
      Set.mem_add.mpr ⟨y' 1, ⟨y', hy'S, rfl⟩, u' 1,
        by simpa [Metric.mem_closedBall] using ((mem_closedBall_zero_piLp_top_iff hτ).mp hu').2,
        hz1⟩⟩
  · rintro ⟨hx0, hx1⟩
    obtain ⟨_, ⟨y, hyS, rfl⟩, u0, hu0, hxy0⟩ := Set.mem_add.mp hx0
    obtain ⟨_, ⟨y', hy'S, rfl⟩, u1, hu1, hxy1⟩ := Set.mem_add.mp hx1
    let u : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp ⊤ ![u0, 0]
    let u' : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp ⊤ ![0, u1]
    exact ⟨⟨y + u, Set.mem_add.mpr ⟨y, hyS, u, (mem_closedBall_zero_piLp_top_iff hτ).mpr
        ⟨by simpa [u, Metric.mem_closedBall] using hu0, by simp [u, hτ]⟩, rfl⟩,
        by simpa [u] using hxy0⟩,
      ⟨y' + u', Set.mem_add.mpr ⟨y', hy'S, u', (mem_closedBall_zero_piLp_top_iff hτ).mpr
        ⟨by simp [u', hτ], by simpa [u', Metric.mem_closedBall] using hu1⟩, rfl⟩,
        by simpa [u'] using hxy1⟩⟩

/-- **Intersection-ball commutation for two axis-aligned rectangles** (coordinatewise application
of Lemma 5.2, part (b)): if `H₁, H₂` are axis-aligned rectangles with `(H₁ ∩ H₂).Nonempty` and
`0 ≤ τ`, then `(H₁ ∩ H₂) + B(0, τ) = (H₁ + B(0, τ)) ∩ (H₂ + B(0, τ))`. -/
theorem inter_isAxisAlignedRect_add_closedBall
    {H₁ H₂ : Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))}
    (hH₁ : IsAxisAlignedRect H₁) (hH₂ : IsAxisAlignedRect H₂)
    (hne : (H₁ ∩ H₂).Nonempty) {τ : ℝ} (hτ : 0 ≤ τ) :
    (H₁ ∩ H₂) + Metric.closedBall (0 : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) τ =
      (H₁ + Metric.closedBall (0 : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) τ) ∩
        (H₂ + Metric.closedBall (0 : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) τ) := by
  obtain ⟨a₁, b₁, c₁, d₁, _, _, rfl⟩ := hH₁; obtain ⟨a₂, b₂, c₂, d₂, _, _, rfl⟩ := hH₂
  obtain ⟨p, hp1, hp2⟩ := hne
  have hinter_eq :
      {x : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) | x 0 ∈ Set.Icc a₁ b₁ ∧ x 1 ∈ Set.Icc c₁ d₁} ∩
      {x : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) | x 0 ∈ Set.Icc a₂ b₂ ∧ x 1 ∈ Set.Icc c₂ d₂} =
      {x : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) |
        x 0 ∈ (Set.Icc a₁ b₁ ∩ Set.Icc a₂ b₂) ∧ x 1 ∈ (Set.Icc c₁ d₁ ∩ Set.Icc c₂ d₂)} := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
  rw [hinter_eq]; ext x
  rw [mem_rect_add_closedBall_iff hτ, Set.mem_inter_iff, mem_rect_add_closedBall_iff hτ,
    mem_rect_add_closedBall_iff hτ,
    inter_Icc_add_closedBall ⟨p 0, hp1.1, hp2.1⟩ hτ,
    inter_Icc_add_closedBall ⟨p 1, hp1.2, hp2.2⟩ hτ]
  simp only [Set.mem_inter_iff]; tauto

private lemma convex_coord_strip (i : Fin 2) (a : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) (τ : ℝ) :
    Convex ℝ {y : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) | |y i - a i| ≤ τ} := by
  intro x hx y hy u v hu hv huv
  change |(u • x + v • y) i - a i| ≤ τ
  have hlin : (u • x + v • y) i - a i = u * (x i - a i) + v * (y i - a i) := by
    change u * x i + v * y i - a i = u * (x i - a i) + v * (y i - a i)
    linear_combination huv * a i
  rw [hlin]
  calc |u * (x i - a i) + v * (y i - a i)|
      ≤ |u * (x i - a i)| + |v * (y i - a i)| := abs_add_le _ _
    _ = u * |x i - a i| + v * |y i - a i| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
    _ ≤ u * τ + v * τ :=
        add_le_add (mul_le_mul_of_nonneg_left hx hu) (mul_le_mul_of_nonneg_left hy hv)
    _ = τ := by linear_combination huv * τ

/-- **Two-set neighborhood-rectangular-hull identity in `ℓ_∞^2`** (Lemma 5.4, Eq. (5.7)):
for any convex sets `K₁, K₂ ⊆ ℓ_∞^2` whose intersection `K₁ ∩ K₂` is nonempty and compact, and any
`0 ≤ τ`,
`(K₁ ∩ K₂) + B(0, τ) = (K₁ + B(0, τ)) ∩ (K₂ + B(0, τ)) ∩ rectHull ((K₁ ∩ K₂) + B(0, τ))`. -/
theorem inter_add_closedBall_eq_inter_rectHull
    {K₁ K₂ : Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))}
    (hK₁ : Convex ℝ K₁) (hK₂ : Convex ℝ K₂) (hcomp : IsCompact (K₁ ∩ K₂))
    (hne : (K₁ ∩ K₂).Nonempty) {τ : ℝ} (hτ : 0 ≤ τ) :
    (K₁ ∩ K₂) + Metric.closedBall (0 : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) τ =
      (K₁ + Metric.closedBall (0 : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) τ) ∩
        (K₂ + Metric.closedBall (0 : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) τ) ∩
        rectHull ((K₁ ∩ K₂) + Metric.closedBall (0 : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) τ) := by
  let Q : Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) := Metric.closedBall 0 τ
  refine Subset.antisymm
    (Set.subset_inter (Set.subset_inter (Set.add_subset_add_right Set.inter_subset_left)
      (Set.add_subset_add_right Set.inter_subset_right)) (subset_rectHull _)) ?_
  rintro a ⟨⟨ha₁, ha₂⟩, haH⟩
  let S₀ : Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) := {y | |y 0 - a 0| ≤ τ}
  let S₁ : Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) := {y | |y 1 - a 1| ≤ τ}
  obtain ⟨⟨w₀, hw₀, hw₀_eq⟩, ⟨w₁, hw₁, hw₁_eq⟩⟩ := (mem_rectHull_iff_exists_coord
    (hne.add (Metric.nonempty_closedBall.mpr hτ)) (hcomp.add (isCompact_closedBall 0 τ))
    ((hK₁.inter hK₂).add (convex_closedBall 0 τ))).mp haH
  have hmem_ball : ∀ {K : Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))},
      a ∈ K + Q → ∃ y ∈ K, y ∈ S₀ ∧ y ∈ S₁ := fun hK ↦ by
    obtain ⟨y, hyK, u, hu, hya⟩ := Set.mem_add.mp hK
    obtain ⟨hu0, hu1⟩ := (mem_closedBall_zero_piLp_top_iff hτ).mp hu
    have hya0 : y 0 + u 0 = a 0 := congrArg (fun p : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) ↦ p 0) hya
    have hya1 : y 1 + u 1 = a 1 := congrArg (fun p : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) ↦ p 1) hya
    exact ⟨y, hyK, by change |y 0 - a 0| ≤ τ; rwa [show y 0 - a 0 = -u 0 by linarith, abs_neg],
      by change |y 1 - a 1| ≤ τ; rwa [show y 1 - a 1 = -u 1 by linarith, abs_neg]⟩
  let A : Fin 4 → Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) := ![K₁, K₂, S₀, S₁]
  have h4_ne : (⋂ i ∈ (Finset.univ : Finset (Fin 4)), A i).Nonempty := by
    refine Convex.helly_theorem'
      (fun i _ ↦ by
        fin_cases i <;> [exact hK₁; exact hK₂; exact convex_coord_strip 0 a τ;
          exact convex_coord_strip 1 a τ]) fun I _ hI_card ↦ ?_
    have hI_le : I.card ≤ 3 := by
      rw [finrank_piLp_top_fin_two] at hI_card
      exact hI_card
    have hex_omit : ∃ k : Fin 4, k ∉ I := by
      by_contra hall; push Not at hall
      rw [Finset.eq_univ_iff_forall.mpr hall] at hI_le; norm_num at hI_le
    obtain ⟨k, hk⟩ := hex_omit
    fin_cases k
    · obtain ⟨y, hy₂, h0, h1⟩ := hmem_ball ha₂
      exact ⟨y, Set.mem_biInter fun i hi ↦ by
        fin_cases i <;> [exact (hk hi).elim; exact hy₂; exact h0; exact h1]⟩
    · obtain ⟨y, hy₁, h0, h1⟩ := hmem_ball ha₁
      exact ⟨y, Set.mem_biInter fun i hi ↦ by
        fin_cases i <;> [exact hy₁; exact (hk hi).elim; exact h0; exact h1]⟩
    · obtain ⟨y, ⟨hy₁, hy₂⟩, u, hu, hyu⟩ := Set.mem_add.mp hw₁
      obtain ⟨-, hu1⟩ := (mem_closedBall_zero_piLp_top_iff hτ).mp hu
      have hy1 : y 1 + u 1 = w₁ 1 := congrArg (fun p : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) ↦ p 1) hyu
      have h1 : y ∈ S₁ := by
        change |y 1 - a 1| ≤ τ; rwa [show y 1 - a 1 = -u 1 by linarith, abs_neg]
      exact ⟨y, Set.mem_biInter fun i hi ↦ by
        fin_cases i <;> [exact hy₁; exact hy₂; exact (hk hi).elim; exact h1]⟩
    · obtain ⟨y, ⟨hy₁, hy₂⟩, u, hu, hyu⟩ := Set.mem_add.mp hw₀
      obtain ⟨hu0, -⟩ := (mem_closedBall_zero_piLp_top_iff hτ).mp hu
      have hy0 : y 0 + u 0 = w₀ 0 := congrArg (fun p : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) ↦ p 0) hyu
      have h0 : y ∈ S₀ := by
        change |y 0 - a 0| ≤ τ; rwa [show y 0 - a 0 = -u 0 by linarith, abs_neg]
      exact ⟨y, Set.mem_biInter fun i hi ↦ by
        fin_cases i <;> [exact hy₁; exact hy₂; exact h0; exact (hk hi).elim]⟩
  obtain ⟨y, hy⟩ := h4_ne
  refine Set.mem_add.mpr ⟨y,
    ⟨by simpa [A] using Set.mem_iInter₂.mp hy 0 (Finset.mem_univ 0),
     by simpa [A] using Set.mem_iInter₂.mp hy 1 (Finset.mem_univ 1)⟩,
    a - y, (mem_closedBall_zero_piLp_top_iff hτ).mpr
      ⟨by change |a 0 - y 0| ≤ τ; rw [abs_sub_comm]
          simpa [A, S₀] using Set.mem_iInter₂.mp hy 2 (Finset.mem_univ 2),
       by change |a 1 - y 1| ≤ τ; rw [abs_sub_comm]
          simpa [A, S₁] using Set.mem_iInter₂.mp hy 3 (Finset.mem_univ 3)⟩,
    add_sub_cancel y a⟩

/-- Extended-radius (`r : ℝ≥0∞`) version of
`Papers.arxiv_2102_07609.inter_add_closedBall_eq_inter_rectHull` (Lemma 5.4, Eq. (5.7)),
covering both finite radii and `r = ⊤`. -/
theorem inter_closedThickening_eq_inter_rectHull
    {K₁ K₂ : Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))}
    (hK₁ : Convex ℝ K₁) (hK₂ : Convex ℝ K₂) (hcomp : IsCompact (K₁ ∩ K₂))
    (hne : (K₁ ∩ K₂).Nonempty) (r : ℝ≥0∞) :
    Metric.closedThickening (K₁ ∩ K₂) r =
      Metric.closedThickening K₁ r ∩ Metric.closedThickening K₂ r ∩
        rectHull (Metric.closedThickening (K₁ ∩ K₂) r) := by
  rcases eq_or_ne r ⊤ with rfl | hr
  · rw [Metric.closedThickening_top_of_nonempty hne,
      Metric.closedThickening_top_of_nonempty (hne.mono Set.inter_subset_left),
      Metric.closedThickening_top_of_nonempty (hne.mono Set.inter_subset_right),
      rectHull_univ, Set.inter_univ, Set.inter_univ]
  · lift r to ℝ≥0 using hr; simp only [Metric.closedThickening_coe]
    exact inter_add_closedBall_eq_inter_rectHull hK₁ hK₂ hcomp hne (NNReal.coe_nonneg r)

end RectHull

end

end Papers.arxiv_2102_07609
