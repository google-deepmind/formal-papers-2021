module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Descombes, Boris Pioline, "On the
   existence of scaling multi-centered black holes", arXiv:2110.06652 (v3),
   https://arxiv.org/abs/2110.06652, DOI: https://doi.org/10.1007/s00023-022-01185-x. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Papers.arxiv_2110_06652.CutsAndRCharge
public import Papers.arxiv_2110_06652.DenefEquations

import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Generalized Triangle Inequalities, Saturating Cuts, and Coulomb Scaling Constraints

This module formalizes the geometric polygon and inverse-current cycle inequalities, the weak-cut
cardinality bounds for scaling and attractor solutions, the uniqueness and biconnected collinearity
theorem for cut-saturated scaling solutions, stability of the weak-cut bound under small
perturbations of the attractor point, the Hamiltonian R-charge Coulomb inequalities, and explicit
two- and three-center obstructions and witnesses from Sections 1 and 2.4 of Pierre Descombes and
Boris Pioline, *On the existence of scaling multi-centered black holes* (`arXiv:2110.06652v3`),
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2110_06652.arrowDist_le_sum_erase`,
  `Papers.arxiv_2110_06652.inv_attractorCurrent_le_sum_erase`,
  `Papers.arxiv_2110_06652.inv_attractorCurrent_lt_sum_erase`,
  `Papers.arxiv_2110_06652.cutSign`: polygon triangle and attractor inequalities
  (Eqs. (2.7), (2.8), (2.10)) and cut-sign weights (Section 2.4).
* `Papers.arxiv_2110_06652.two_mul_card_le_of_isScalingSolution`,
  `Papers.arxiv_2110_06652.weakCut_card_le_compl_of_isScalingSolution`,
  `Papers.arxiv_2110_06652.two_mul_card_le_of_isAttractorSolution`,
  `Papers.arxiv_2110_06652.weakCut_card_le_compl_of_isAttractorSolution`,
  `Papers.arxiv_2110_06652.weakCut_card_lt_compl_of_isAttractorSolution`: weak-cut bounds
  (`|I| ≤ |Q₁ - I|`, Proposition 2.3 part 1, Eqs. (2.14), (2.15)) and strict
  non-saturation for attractor solutions (Section 1, line 244).
* `Papers.arxiv_2110_06652.isCut_of_isScalingSolution_of_two_mul_card_eq`,
  `Papers.arxiv_2110_06652.eq_of_isScalingSolution_of_card_eq_compl`,
  `Papers.arxiv_2110_06652.collinear_of_isScalingSolution_of_card_eq_compl`,
  `Papers.arxiv_2110_06652.exists_pos_perturbed_attractor_two_mul_card_le`: saturating cuts,
  uniqueness, collinearity on biconnected quivers (Proposition 2.3 parts 2–3), and perturbed
  attractor stability (Section 2.4 remarks).
* `Papers.arxiv_2110_06652.nonneg_sum_signedArrowCount_of_hamiltonianOrdering`,
  `Papers.arxiv_2110_06652.nonneg_sum_dsz_of_hamiltonianOrdering`: Hamiltonian R-charge Coulomb
  inequalities (Proposition 2.4, line 1138).
* `Papers.arxiv_2110_06652.not_exists_isScalingSolution_of_card_eq_two`,
  `Papers.arxiv_2110_06652.not_exists_isAttractorSolution_of_card_eq_two`,
  `Papers.arxiv_2110_06652.Cyclic3`,
  `Papers.arxiv_2110_06652.cyclic3_triangle_ineq_of_isScalingSolution`,
  `Papers.arxiv_2110_06652.isScalingSolution_cyclic3EquilateralPos`,
  `Papers.arxiv_2110_06652.isScalingSolution_cyclic3CollinearPos`: two-center obstruction and
  three-center triangle inequalities with non-collinear and cut-saturated witnesses (Section 1).

## Source correspondence

* Section 1 (lines 198–205, 236–252, Eq. (1.5)), Section 2.4 (Eqs. (2.7),
  (2.8), (2.10), (2.13), (2.14), (2.15), Proposition 2.3, Proposition 2.4).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2110_06652

open Quiver
open scoped BigOperators

universe u v

/-! ### 1. Polygon Triangle Inequalities & Cut-Sign Inequalities
(Section 2.4, Eqs. (2.7), (2.8), (2.10), (2.13)) -/

private theorem path_displacement_sum {V : Type u} [Quiver.{v} V] (r : V → Space3) {x y : V}
    (p : Path x y) :
    (p.toTotalList.map fun b : Total V ↦ r b.right - r b.left).sum = r y - r x := by
  induction p with
  | nil => simp
  | cons q e ih =>
    rw [Path.toTotalList_cons, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, ih]
    abel

private theorem list_norm_sum_le (L : List Space3) : ‖L.sum‖ ≤ (L.map norm).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, List.map_cons]
    exact (norm_add_le x xs.sum).trans (add_le_add_right ih ‖x‖)

private theorem list_inv_norm_smul_eq_of_norm_sum_eq {L : List Space3}
    (hne : ∀ v ∈ L, v ≠ 0) (heq : ‖L.sum‖ = (L.map norm).sum) :
    ∀ v ∈ L, ‖v‖⁻¹ • v = ‖L.sum‖⁻¹ • L.sum := by
  induction L with
  | nil => intro _ hv; cases hv
  | cons hd tl ih =>
    simp only [List.sum_cons, List.map_cons] at heq ⊢
    have hhd : hd ≠ 0 := hne hd List.mem_cons_self
    have hhd_pos : 0 < ‖hd‖ := norm_pos_iff.mpr hhd
    have htl_le : ‖tl.sum‖ ≤ (tl.map norm).sum := list_norm_sum_le tl
    have hadd_le : ‖hd + tl.sum‖ ≤ ‖hd‖ + ‖tl.sum‖ := norm_add_le hd tl.sum
    have htl_eq : ‖tl.sum‖ = (tl.map norm).sum := by linarith
    have hadd_eq : ‖hd + tl.sum‖ = ‖hd‖ + ‖tl.sum‖ := by linarith
    have hsum_pos : 0 < ‖hd + tl.sum‖ := by linarith [norm_nonneg tl.sum]
    by_cases htl0 : tl.sum = 0
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv_tl
      · simp [htl0]
      · exfalso
        have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (hne v (List.mem_cons_of_mem hd hv_tl))
        have hv_le : ‖v‖ ≤ (tl.map norm).sum :=
          List.single_le_sum (fun _ hx ↦ by obtain ⟨_, -, rfl⟩ := List.mem_map.mp hx; positivity)
            ‖v‖ (List.mem_map_of_mem hv_tl)
        rw [← htl_eq, htl0, norm_zero] at hv_le
        linarith
    · have hray : SameRay ℝ hd tl.sum := sameRay_iff_norm_add.mpr hadd_eq
      have hunit : ‖hd‖⁻¹ • hd = ‖tl.sum‖⁻¹ • tl.sum :=
        (sameRay_iff_inv_norm_smul_eq_of_ne hhd htl0).mp hray
      have htl_pos : 0 < ‖tl.sum‖ := norm_pos_iff.mpr htl0
      have hsum_unit : ‖hd + tl.sum‖⁻¹ • (hd + tl.sum) = ‖hd‖⁻¹ • hd := by
        have hhd_u : hd + tl.sum = ‖hd + tl.sum‖ • (‖hd‖⁻¹ • hd) := by
          calc hd + tl.sum
              = ‖hd‖ • (‖hd‖⁻¹ • hd) + ‖tl.sum‖ • (‖hd‖⁻¹ • hd) := by
                rw [smul_inv_smul₀ hhd_pos.ne', hunit, smul_inv_smul₀ htl_pos.ne']
            _ = ‖hd + tl.sum‖ • (‖hd‖⁻¹ • hd) := by rw [← add_smul, hadd_eq]
        simpa only [inv_smul_smul₀ hsum_pos.ne'] using
          congrArg (fun z : Space3 ↦ ‖hd + tl.sum‖⁻¹ • z) hhd_u
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv_tl
      · exact hsum_unit.symm
      · rw [ih (fun w hw ↦ hne w (List.mem_cons_of_mem hd hw)) htl_eq v hv_tl, ← hunit, hsum_unit]

private theorem erase_eq_complPath_toFinset {V : Type u} [Quiver.{v} V] [DecidableEq V]
    [∀ x y : V, DecidableEq (x ⟶ y)] (w : SimpleCycle V) {a : Total V} (ha : a ∈ w.arrows)
    {q : Path a.right a.left} (hc : (a.hom.toPath.comp q).IsCycle)
    (hmem : ∀ e : Total V, e ∈ w.arrows ↔ e ∈ (a.hom.toPath.comp q).toTotalList) :
    q.toTotalList.Nodup ∧ w.arrows.erase a = q.toTotalList.toFinset := by
  have hnd := nodup_toTotalList_of_isCycle hc
  rw [Path.toTotalList_comp, Path.toTotalList_toPath, List.singleton_append, List.nodup_cons] at hnd
  refine ⟨hnd.2, Finset.ext fun b ↦ ?_⟩
  rw [Finset.mem_erase, List.mem_toFinset, hmem b, Path.toTotalList_comp, Path.toTotalList_toPath,
    List.singleton_append, List.mem_cons]
  exact ⟨fun ⟨hne, hb⟩ ↦ hb.resolve_left hne, fun hb ↦ ⟨fun h ↦ hnd.1 (h ▸ hb), Or.inr hb⟩⟩

section CycleInequalities

variable {V : Type u} [Quiver.{v} V]

/-- Along any simple oriented cycle, the Euclidean length of each arrow is bounded above by the sum
of the Euclidean lengths of the remaining arrows in the cycle. -/
theorem arrowDist_le_sum_erase [DecidableEq V] [∀ x y : V, DecidableEq (x ⟶ y)]
    (r : V → Space3) (w : SimpleCycle V) {a : Total V} (ha : a ∈ w.arrows) :
    arrowDist r a ≤ ∑ b ∈ w.arrows.erase a, arrowDist r b := by
  obtain ⟨q, ⟨hc, hmem⟩, -⟩ := w.existsUnique_complPath ha
  obtain ⟨hq_nd, herase⟩ := erase_eq_complPath_toFinset w ha hc hmem
  rw [herase, List.sum_toFinset _ hq_nd]
  have hdisp := path_displacement_sum r q
  have hle := list_norm_sum_le (q.toTotalList.map fun b : Total V ↦ r b.right - r b.left)
  rw [hdisp, List.map_map] at hle
  have hmap : (q.toTotalList.map (norm ∘ fun b : Total V ↦ r b.right - r b.left)) =
      q.toTotalList.map (arrowDist r) :=
    List.map_congr_left fun b _ ↦ by simp [arrowDist_apply, norm_sub_rev]
  rwa [hmap, ← arrowDist_apply] at hle

private theorem inv_one_add_inv_eq {x : ℝ} (hx : 0 < x) : (1 + 1 / x)⁻¹ = x / (1 + x) := by
  have : x ≠ 0 := hx.ne'
  field_simp
  ring

private theorem div_one_add_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    x / (1 + x) ≤ y / (1 + y) := by
  have hy : 0 ≤ y := hx.trans hxy
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private theorem sum_div_one_add_le {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ b ∈ s, 0 ≤ f b) :
    (∑ b ∈ s, f b) / (1 + ∑ b ∈ s, f b) ≤ ∑ b ∈ s, f b / (1 + f b) := by
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun b hb ↦ ?_
  have hfb : 0 ≤ f b := hf b hb
  have hle : f b ≤ ∑ c ∈ s, f c := Finset.single_le_sum hf hb
  exact div_le_div_of_nonneg_left hfb (by linarith) (by linarith)

private theorem sum_div_one_add_lt {α : Type*} {s : Finset α} (hs : 2 ≤ s.card)
    {f : α → ℝ} (hf : ∀ b ∈ s, 0 < f b) :
    (∑ b ∈ s, f b) / (1 + ∑ b ∈ s, f b) < ∑ b ∈ s, f b / (1 + f b) := by
  classical
  obtain ⟨b₁, hb₁, b₂, hb₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
  rw [Finset.sum_div]
  refine Finset.sum_lt_sum (fun b hb ↦ ?_) ⟨b₁, hb₁, ?_⟩
  · have hle : f b ≤ ∑ c ∈ s, f c := Finset.single_le_sum (fun c hc ↦ (hf c hc).le) hb
    exact div_le_div_of_nonneg_left (hf b hb).le (by linarith [hf b hb]) (by linarith)
  · have hsum_gt : f b₁ < ∑ c ∈ s, f c := by
      rw [← Finset.add_sum_erase _ _ hb₁]
      have hb₂_er : b₂ ∈ s.erase b₁ := Finset.mem_erase.mpr ⟨hne.symm, hb₂⟩
      have her_pos : 0 < ∑ c ∈ s.erase b₁, f c :=
        Finset.sum_pos' (fun c hc ↦ (hf c (Finset.mem_of_mem_erase hc)).le)
          ⟨b₂, hb₂_er, hf b₂ hb₂⟩
      linarith
    exact div_lt_div_of_pos_left (hf b₁ hb₁) (by linarith [hf b₁ hb₁]) (by linarith)

/-- Along any simple oriented cycle of an arrow-separated configuration, the inverse attractor
current on an arrow is at most the sum of the inverse attractor currents on the remaining cycle
arrows. -/
theorem inv_attractorCurrent_le_sum_erase [DecidableEq V] [∀ x y : V, DecidableEq (x ⟶ y)]
    {r : V → Space3} (hr : IsSeparatedOnArrows r) (w : SimpleCycle V) {a : Total V}
    (ha : a ∈ w.arrows) :
    (attractorCurrent r a)⁻¹ ≤ ∑ b ∈ w.arrows.erase a, (attractorCurrent r b)⁻¹ := by
  rw [attractorCurrent_apply, inv_one_add_inv_eq (hr.arrowDist_pos a)]
  have htri := arrowDist_le_sum_erase r w ha
  calc arrowDist r a / (1 + arrowDist r a)
      ≤ (∑ b ∈ w.arrows.erase a, arrowDist r b) / (1 + ∑ b ∈ w.arrows.erase a, arrowDist r b) :=
        div_one_add_mono (arrowDist_nonneg r a) htri
    _ ≤ ∑ b ∈ w.arrows.erase a, arrowDist r b / (1 + arrowDist r b) :=
        sum_div_one_add_le _ _ (fun b _ ↦ arrowDist_nonneg r b)
    _ = ∑ b ∈ w.arrows.erase a, (attractorCurrent r b)⁻¹ :=
        Finset.sum_congr rfl fun b _ ↦ by
          rw [attractorCurrent_apply, inv_one_add_inv_eq (hr.arrowDist_pos b)]

/-- Along any simple oriented cycle of length at least `3` in an arrow-separated configuration,
the inverse attractor current satisfies a strict polygon inequality. -/
theorem inv_attractorCurrent_lt_sum_erase [DecidableEq V] [∀ x y : V, DecidableEq (x ⟶ y)]
    {r : V → Space3} (hr : IsSeparatedOnArrows r) {w : SimpleCycle V} (hw : 3 ≤ w.arrows.card)
    {a : Total V} (ha : a ∈ w.arrows) :
    (attractorCurrent r a)⁻¹ < ∑ b ∈ w.arrows.erase a, (attractorCurrent r b)⁻¹ := by
  rw [attractorCurrent_apply, inv_one_add_inv_eq (hr.arrowDist_pos a)]
  have hcard : 2 ≤ (w.arrows.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
  calc arrowDist r a / (1 + arrowDist r a)
      ≤ (∑ b ∈ w.arrows.erase a, arrowDist r b) / (1 + ∑ b ∈ w.arrows.erase a, arrowDist r b) :=
        div_one_add_mono (arrowDist_nonneg r a) (arrowDist_le_sum_erase r w ha)
    _ < ∑ b ∈ w.arrows.erase a, arrowDist r b / (1 + arrowDist r b) :=
        sum_div_one_add_lt hcard (fun b _ ↦ hr.arrowDist_pos b)
    _ = ∑ b ∈ w.arrows.erase a, (attractorCurrent r b)⁻¹ :=
        Finset.sum_congr rfl fun b _ ↦ by
          rw [attractorCurrent_apply, inv_one_add_inv_eq (hr.arrowDist_pos b)]

/-- Sign weight $\epsilon_a^I \in \{-1, 1\}$ associated to a finite arrow set $I \subseteq Q_1$,
equal to $-1$ on arrows in $I$ and $+1$ outside $I$. -/
noncomputable def cutSign (I : Finset (Total V)) (a : Total V) : ℝ :=
  let _ := Classical.decEq V
  let _ := fun x y : V ↦ Classical.decEq (x ⟶ y)
  if a ∈ I then -1 else 1

/-- Pointwise evaluation of `cutSign`. -/
@[grind =]
theorem cutSign_apply [DecidableEq V] [∀ a b : V, DecidableEq (a ⟶ b)]
    (I : Finset (Total V)) (a : Total V) :
    cutSign I a = if a ∈ I then -1 else 1 := by
  dsimp only [cutSign]
  by_cases h : a ∈ I <;> simp [h]

/-- On a finite quiver, the sum of `cutSign I` over all bundled arrows equals
`|Q₁ \ I| - |I|`. -/
theorem sum_cutSign_univ [Fintype V] [∀ a b : V, Fintype (a ⟶ b)] [DecidableEq V]
    [∀ a b : V, DecidableEq (a ⟶ b)] (I : Finset (Total V)) :
    (∑ a : Total V, cutSign I a) = ((Finset.univ \ I).card : ℝ) - (I.card : ℝ) := by
  have huniv : (Finset.univ : Finset (Total V)) = (Finset.univ \ I) ∪ I :=
    (Finset.sdiff_union_of_subset (Finset.subset_univ I)).symm
  conv_lhs => rw [huniv]
  rw [Finset.sum_union Finset.sdiff_disjoint]
  have h₁ : (∑ a ∈ Finset.univ \ I, cutSign I a) = ((Finset.univ \ I).card : ℝ) := by
    trans (∑ _a ∈ Finset.univ \ I, (1 : ℝ))
    · exact Finset.sum_congr rfl fun a ha ↦ by simp [cutSign_apply, (Finset.mem_sdiff.mp ha).2]
    · simp
  have h₂ : (∑ a ∈ I, cutSign I a) = -(I.card : ℝ) := by
    trans (∑ _a ∈ I, (-1 : ℝ))
    · exact Finset.sum_congr rfl fun a ha ↦ by simp [cutSign_apply, ha]
    · simp
  linarith

/-- On a finite quiver, the sum of `cutSign I` over all bundled arrows equals
`|Q₁| - 2 |I|`. -/
theorem sum_cutSign_univ_eq_card_sub_two_mul [Fintype V] [∀ a b : V, Fintype (a ⟶ b)]
    (I : Finset (Total V)) :
    (∑ a : Total V, cutSign I a) = (Fintype.card (Total V) : ℝ) - 2 * (I.card : ℝ) := by
  classical
  rw [sum_cutSign_univ]
  have hcard : ((Finset.univ \ I).card : ℝ) + (I.card : ℝ) = (Fintype.card (Total V) : ℝ) := by
    exact_mod_cast (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)).trans
      Finset.card_univ
  linarith

/-- The absolute value of `cutSign I a` is `1` on every arrow. -/
@[simp]
theorem abs_cutSign (I : Finset (Total V)) (a : Total V) : |cutSign I a| = 1 := by
  classical
  rw [cutSign_apply]
  split_ifs <;> norm_num

/-- For any weak cut `I` and simple oriented cycle `w`, the `cutSign`-weighted sum of inverse
scaling currents along `w` is non-negative. -/
theorem sum_cutSign_div_scalingCurrent_nonneg (r : V → Space3) {I : Finset (Total V)}
    (hI : IsWeakCut I) (w : SimpleCycle V) :
    0 ≤ ∑ a ∈ w.arrows, cutSign I a / scalingCurrent r a := by
  classical
  have hconv : ∀ a : Total V, cutSign I a / scalingCurrent r a = cutSign I a * arrowDist r a :=
    fun a ↦ by rw [scalingCurrent_apply, one_div, div_inv_eq_mul]
  simp_rw [hconv]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ((isWeakCut_iff I).mp hI w) with h0 | h1
  · have hdisj : ∀ a ∈ w.arrows, a ∉ I := fun a haw haI ↦ by
      have := Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr ⟨haw, haI⟩⟩; omega
    refine Finset.sum_nonneg fun a ha ↦ ?_
    rw [cutSign_apply, ite_eq_right (hdisj a ha), one_mul]
    exact arrowDist_nonneg r a
  · obtain ⟨a₀, ha₀_eq⟩ := Finset.card_eq_one.mp h1
    have ha₀_mem : a₀ ∈ w.arrows ∧ a₀ ∈ I :=
      Finset.mem_inter.mp (ha₀_eq ▸ Finset.mem_singleton_self a₀)
    rw [← Finset.add_sum_erase _ _ ha₀_mem.1]
    have herase : (∑ b ∈ w.arrows.erase a₀, cutSign I b * arrowDist r b) =
        ∑ b ∈ w.arrows.erase a₀, arrowDist r b :=
      Finset.sum_congr rfl fun b hb ↦ by
        obtain ⟨hb_ne, hb_w⟩ := Finset.mem_erase.mp hb
        have hb_not : b ∉ I := fun hbI ↦
          hb_ne (Finset.mem_singleton.mp (ha₀_eq ▸ Finset.mem_inter.mpr ⟨hb_w, hbI⟩))
        simp [cutSign_apply, hb_not]
    rw [herase, cutSign_apply, ite_eq_left ha₀_mem.2]
    linarith [arrowDist_le_sum_erase r w ha₀_mem.1]

/-- When a simple oriented cycle `w` contains no arrow of `I` on an arrow-separated configuration,
the `cutSign`-weighted sum of inverse scaling currents along `w` is strictly positive. -/
theorem sum_cutSign_div_scalingCurrent_pos [DecidableEq V] [∀ x y : V, DecidableEq (x ⟶ y)]
    {r : V → Space3} (hr : IsSeparatedOnArrows r) {I : Finset (Total V)} (w : SimpleCycle V)
    (hdisj : w.arrows ∩ I = ∅) :
    0 < ∑ a ∈ w.arrows, cutSign I a / scalingCurrent r a := by
  refine Finset.sum_pos (fun a ha ↦ ?_) w.arrows_nonempty
  have haI : a ∉ I := fun h ↦ Finset.notMem_empty a (hdisj ▸ Finset.mem_inter.mpr ⟨ha, h⟩)
  rw [cutSign_apply, ite_eq_right haI, scalingCurrent_apply, one_div_one_div]
  exact hr.arrowDist_pos a

/-- For any weak cut `I` and simple oriented cycle `w` on an arrow-separated configuration, the
`cutSign`-weighted sum of inverse attractor currents along `w` is non-negative. -/
theorem sum_cutSign_div_attractorCurrent_nonneg {r : V → Space3} (hr : IsSeparatedOnArrows r)
    {I : Finset (Total V)} (hI : IsWeakCut I) (w : SimpleCycle V) :
    0 ≤ ∑ a ∈ w.arrows, cutSign I a / attractorCurrent r a := by
  classical
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ((isWeakCut_iff I).mp hI w) with h0 | h1
  · have hdisj : ∀ a ∈ w.arrows, a ∉ I := fun a haw haI ↦ by
      have := Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr ⟨haw, haI⟩⟩; omega
    refine Finset.sum_nonneg fun a ha ↦ ?_
    rw [cutSign_apply, ite_eq_right (hdisj a ha), attractorCurrent_apply]
    have := hr.invDistCurrent_pos a
    rw [invDistCurrent_apply] at this
    positivity
  · obtain ⟨a₀, ha₀_eq⟩ := Finset.card_eq_one.mp h1
    have ha₀_mem : a₀ ∈ w.arrows ∧ a₀ ∈ I :=
      Finset.mem_inter.mp (ha₀_eq ▸ Finset.mem_singleton_self a₀)
    rw [← Finset.add_sum_erase _ _ ha₀_mem.1]
    have herase : (∑ b ∈ w.arrows.erase a₀, cutSign I b / attractorCurrent r b) =
        ∑ b ∈ w.arrows.erase a₀, (attractorCurrent r b)⁻¹ :=
      Finset.sum_congr rfl fun b hb ↦ by
        obtain ⟨hb_ne, hb_w⟩ := Finset.mem_erase.mp hb
        have hb_not : b ∉ I := fun hbI ↦
          hb_ne (Finset.mem_singleton.mp (ha₀_eq ▸ Finset.mem_inter.mpr ⟨hb_w, hbI⟩))
        rw [cutSign_apply, ite_eq_right hb_not, one_div]
    rw [herase, cutSign_apply, ite_eq_left ha₀_mem.2, neg_div, one_div]
    linarith [inv_attractorCurrent_le_sum_erase hr w ha₀_mem.1]

/-- When a simple oriented cycle `w` contains no arrow of `I` on an arrow-separated configuration,
the `cutSign`-weighted sum of inverse attractor currents along `w` is strictly positive. -/
theorem sum_cutSign_div_attractorCurrent_pos_of_inter_eq_empty [DecidableEq V]
    [∀ x y : V, DecidableEq (x ⟶ y)] {r : V → Space3} (hr : IsSeparatedOnArrows r)
    {I : Finset (Total V)} (w : SimpleCycle V) (hdisj : w.arrows ∩ I = ∅) :
    0 < ∑ a ∈ w.arrows, cutSign I a / attractorCurrent r a := by
  refine Finset.sum_pos (fun a ha ↦ ?_) w.arrows_nonempty
  have haI : a ∉ I := fun h ↦ Finset.notMem_empty a (hdisj ▸ Finset.mem_inter.mpr ⟨ha, h⟩)
  rw [cutSign_apply, ite_eq_right haI, attractorCurrent_apply]
  have := hr.invDistCurrent_pos a
  rw [invDistCurrent_apply] at this
  positivity

/-- Along any simple oriented cycle of length at least `3` on an arrow-separated configuration,
every weak cut `I` has a strictly positive `cutSign`-weighted sum of inverse attractor currents. -/
theorem sum_cutSign_div_attractorCurrent_pos {r : V → Space3} (hr : IsSeparatedOnArrows r)
    {I : Finset (Total V)} (hI : IsWeakCut I) {w : SimpleCycle V} (hw : 3 ≤ w.arrows.card) :
    0 < ∑ a ∈ w.arrows, cutSign I a / attractorCurrent r a := by
  classical
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ((isWeakCut_iff I).mp hI w) with h0 | h1
  · exact sum_cutSign_div_attractorCurrent_pos_of_inter_eq_empty hr w (Finset.card_eq_zero.mp h0)
  · obtain ⟨a₀, ha₀_eq⟩ := Finset.card_eq_one.mp h1
    have ha₀_mem : a₀ ∈ w.arrows ∧ a₀ ∈ I :=
      Finset.mem_inter.mp (ha₀_eq ▸ Finset.mem_singleton_self a₀)
    rw [← Finset.add_sum_erase _ _ ha₀_mem.1]
    have herase : (∑ b ∈ w.arrows.erase a₀, cutSign I b / attractorCurrent r b) =
        ∑ b ∈ w.arrows.erase a₀, (attractorCurrent r b)⁻¹ :=
      Finset.sum_congr rfl fun b hb ↦ by
        obtain ⟨hb_ne, hb_w⟩ := Finset.mem_erase.mp hb
        have hb_not : b ∉ I := fun hbI ↦
          hb_ne (Finset.mem_singleton.mp (ha₀_eq ▸ Finset.mem_inter.mpr ⟨hb_w, hbI⟩))
        rw [cutSign_apply, ite_eq_right hb_not, one_div]
    rw [herase, cutSign_apply, ite_eq_left ha₀_mem.2, neg_div, one_div]
    linarith [inv_attractorCurrent_lt_sum_erase hr hw ha₀_mem.1]

end CycleInequalities

/-! ### 2. Weak-Cut Inequalities, Saturating Cuts, Collinearity, and Perturbed Stability
(Proposition 2.3, Eqs. (2.14)–(2.15)) -/

private theorem exists_total_of_nontrivial_connected {V : Type u} [Quiver.{v} V] [Nontrivial V]
    (hconn : IsWeaklyConnected V) : Nonempty (Total V) := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  rw [isWeaklyConnected_def] at hconn
  obtain ⟨w⟩ := hconn.preconnected u v
  cases w with
  | nil => exact (huv rfl).elim
  | @cons _ z _ hadj _ =>
    rcases (TauCeti.Quiver.underlyingGraph_adj.mp hadj).2 with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · exact ⟨⟨u, z, e⟩⟩
    · exact ⟨⟨z, u, e⟩⟩

section WeakCutAndSaturation

variable {V : Type u} [Quiver.{v} V] [Fintype V] [∀ a b : V, Fintype (a ⟶ b)]

private theorem sum_mul_sum_cycle_eq_sum_boundaryMap₂ (μ : SimpleCycle V → ℝ)
    (g : Total V → ℝ) :
    (∑ w : SimpleCycle V, μ w * ∑ a ∈ w.arrows, g a) =
      ∑ a : Total V, boundaryMap₂ V μ a * g a := by
  classical
  have hinner : ∀ w : SimpleCycle V,
      μ w * (∑ a ∈ w.arrows, g a) =
        ∑ a : Total V, if a ∈ w.arrows then μ w * g a else 0 := fun w ↦ by
    rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ w.arrows)]
    · exact Finset.sum_congr rfl fun a ha ↦ by simp [ha]
    · intro a _ ha; simp [ha]
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [boundaryMap₂_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun w _ ↦ by split_ifs <;> ring

private theorem sum_mul_sum_cutSign_div_eq {lam : Total V → ℝ}
    (hlam : ∀ a : Total V, lam a ≠ 0) {μ : SimpleCycle V → ℝ}
    (hμ : boundaryMap₂ V μ = lam) (I : Finset (Total V)) :
    (∑ w : SimpleCycle V, μ w * ∑ a ∈ w.arrows, cutSign I a / lam a) =
      (Fintype.card (Total V) : ℝ) - 2 * (I.card : ℝ) := by
  rw [sum_mul_sum_cycle_eq_sum_boundaryMap₂, hμ,
    Finset.sum_congr rfl fun a _ ↦ mul_div_cancel₀ (cutSign I a) (hlam a),
    sum_cutSign_univ_eq_card_sub_two_mul]

/-- If a finite quiver admits a scaling solution, every weak cut `I` satisfies
`2 * I.card ≤ Fintype.card (Total V)`. -/
theorem two_mul_card_le_of_isScalingSolution {r : V → Space3} (hr : IsScalingSolution r)
    {I : Finset (Total V)} (hI : IsWeakCut I) :
    2 * I.card ≤ Fintype.card (Total V) := by
  have hpos := hr.isPosConservedCurrent
  obtain ⟨μ, hμ_pos, hμ_eq⟩ := exists_pos_cycle_decomposition hpos
  have hnonneg : 0 ≤ ∑ w : SimpleCycle V,
      μ w * ∑ a ∈ w.arrows, cutSign I a / scalingCurrent r a :=
    Finset.sum_nonneg fun w _ ↦
      mul_nonneg (hμ_pos w).le (sum_cutSign_div_scalingCurrent_nonneg r hI w)
  rw [sum_mul_sum_cutSign_div_eq (fun a ↦ (hpos.2 a).ne') hμ_eq I] at hnonneg
  exact_mod_cast (by linarith : 2 * (I.card : ℝ) ≤ (Fintype.card (Total V) : ℝ))

/-- If a finite quiver admits a scaling solution, every weak cut `I` satisfies
`I.card ≤ (Finset.univ \ I).card`. -/
theorem weakCut_card_le_compl_of_isScalingSolution [DecidableEq V]
    [∀ a b : V, DecidableEq (a ⟶ b)] {r : V → Space3} (hr : IsScalingSolution r)
    {I : Finset (Total V)} (hI : IsWeakCut I) :
    I.card ≤ (Finset.univ \ I).card := by
  have hle := two_mul_card_le_of_isScalingSolution hr hI
  have hcard : (Finset.univ \ I).card + I.card = Fintype.card (Total V) :=
    (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)).trans Finset.card_univ
  omega

/-- If a finite quiver admits an attractor solution, every weak cut `I` satisfies
`2 * I.card ≤ Fintype.card (Total V)`. -/
theorem two_mul_card_le_of_isAttractorSolution {r : V → Space3} (hr : IsAttractorSolution r)
    {I : Finset (Total V)} (hI : IsWeakCut I) :
    2 * I.card ≤ Fintype.card (Total V) := by
  have hpos := hr.isPosConservedCurrent
  have hsep : IsSeparatedOnArrows r := ((isAttractorSolution_iff r).mp hr).isSeparatedOnArrows
  obtain ⟨μ, hμ_pos, hμ_eq⟩ := exists_pos_cycle_decomposition hpos
  have hnonneg : 0 ≤ ∑ w : SimpleCycle V,
      μ w * ∑ a ∈ w.arrows, cutSign I a / attractorCurrent r a :=
    Finset.sum_nonneg fun w _ ↦
      mul_nonneg (hμ_pos w).le (sum_cutSign_div_attractorCurrent_nonneg hsep hI w)
  rw [sum_mul_sum_cutSign_div_eq (fun a ↦ (hpos.2 a).ne') hμ_eq I] at hnonneg
  exact_mod_cast (by linarith : 2 * (I.card : ℝ) ≤ (Fintype.card (Total V) : ℝ))

/-- If a finite quiver admits an attractor solution, every weak cut `I` satisfies
`I.card ≤ (Finset.univ \ I).card`. -/
theorem weakCut_card_le_compl_of_isAttractorSolution [DecidableEq V]
    [∀ a b : V, DecidableEq (a ⟶ b)] {r : V → Space3} (hr : IsAttractorSolution r)
    {I : Finset (Total V)} (hI : IsWeakCut I) :
    I.card ≤ (Finset.univ \ I).card := by
  have hle := two_mul_card_le_of_isAttractorSolution hr hI
  have hcard : (Finset.univ \ I).card + I.card = Fintype.card (Total V) :=
    (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)).trans Finset.card_univ
  omega

/-- On a nontrivial weakly connected antisymmetric finite quiver admitting an attractor solution,
every weak cut satisfies the strict inequality `2 * I.card < Fintype.card (Total V)`. -/
theorem two_mul_card_lt_of_isAttractorSolution [Nontrivial V] (hconn : IsWeaklyConnected V)
    (hanti : IsAntisymmetricQuiver V) {r : V → Space3} (hr : IsAttractorSolution r)
    {I : Finset (Total V)} (hI : IsWeakCut I) :
    2 * I.card < Fintype.card (Total V) := by
  have hpos := hr.isPosConservedCurrent
  have hsep : IsSeparatedOnArrows r := ((isAttractorSolution_iff r).mp hr).isSeparatedOnArrows
  obtain ⟨a₀⟩ := exists_total_of_nontrivial_connected hconn
  obtain ⟨w₀, -⟩ := exists_simpleCycle_mem_of_isPosConservedCurrent hpos a₀
  obtain ⟨μ, hμ_pos, hμ_eq⟩ := exists_pos_cycle_decomposition hpos
  have hstrict : 0 < ∑ w : SimpleCycle V,
      μ w * ∑ a ∈ w.arrows, cutSign I a / attractorCurrent r a :=
    Finset.sum_pos (fun w _ ↦ mul_pos (hμ_pos w)
      (sum_cutSign_div_attractorCurrent_pos hsep hI (hanti.three_le_card_arrows w)))
      ⟨w₀, Finset.mem_univ w₀⟩
  rw [sum_mul_sum_cutSign_div_eq (fun a ↦ (hpos.2 a).ne') hμ_eq I] at hstrict
  exact_mod_cast (by linarith : 2 * (I.card : ℝ) < (Fintype.card (Total V) : ℝ))

/-- On a nontrivial weakly connected antisymmetric finite quiver admitting an attractor solution,
no weak cut can saturate the weak-cut inequality: `I.card < (Finset.univ \ I).card`. -/
theorem weakCut_card_lt_compl_of_isAttractorSolution [Nontrivial V] [DecidableEq V]
    [∀ a b : V, DecidableEq (a ⟶ b)] (hconn : IsWeaklyConnected V)
    (hanti : IsAntisymmetricQuiver V) {r : V → Space3} (hr : IsAttractorSolution r)
    {I : Finset (Total V)} (hI : IsWeakCut I) :
    I.card < (Finset.univ \ I).card := by
  have hlt := two_mul_card_lt_of_isAttractorSolution hconn hanti hr hI
  have hcard : (Finset.univ \ I).card + I.card = Fintype.card (Total V) :=
    (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)).trans Finset.card_univ
  omega

private theorem sum_cutSign_div_scalingCurrent_eq_zero_of_two_mul_card_eq {r : V → Space3}
    (hr : IsScalingSolution r) {I : Finset (Total V)} (hI : IsWeakCut I)
    (hsat : 2 * I.card = Fintype.card (Total V)) (w : SimpleCycle V) :
    (∑ a ∈ w.arrows, cutSign I a / scalingCurrent r a) = 0 := by
  have hpos := hr.isPosConservedCurrent
  obtain ⟨μ, hμ_pos, hμ_eq⟩ := exists_pos_cycle_decomposition hpos
  have hsum_zero : (∑ u : SimpleCycle V,
      μ u * ∑ a ∈ u.arrows, cutSign I a / scalingCurrent r a) = 0 := by
    rw [sum_mul_sum_cutSign_div_eq (fun a ↦ (hpos.2 a).ne') hμ_eq I]
    have hsatR : 2 * (I.card : ℝ) = (Fintype.card (Total V) : ℝ) := by exact_mod_cast hsat
    linarith
  have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
    mul_nonneg (hμ_pos u).le (sum_cutSign_div_scalingCurrent_nonneg r hI u)).mp hsum_zero
      w (Finset.mem_univ w)
  exact (mul_eq_zero.mp hterm_zero).resolve_left (hμ_pos w).ne'

private theorem arrowDist_eq_sum_erase_of_two_mul_card_eq [DecidableEq V]
    [∀ a b : V, DecidableEq (a ⟶ b)] {r : V → Space3} (hr : IsScalingSolution r)
    {I : Finset (Total V)} (hI : IsWeakCut I) (hsat : 2 * I.card = Fintype.card (Total V))
    (w : SimpleCycle V) {a : Total V} (haw : a ∈ w.arrows) (haI : a ∈ I) :
    arrowDist r a = ∑ b ∈ w.arrows.erase a, arrowDist r b := by
  have hzero := sum_cutSign_div_scalingCurrent_eq_zero_of_two_mul_card_eq hr hI hsat w
  have hconv : ∀ x : Total V, cutSign I x / scalingCurrent r x = cutSign I x * arrowDist r x :=
    fun x ↦ by rw [scalingCurrent_apply, one_div, div_inv_eq_mul]
  simp_rw [hconv] at hzero
  rw [← Finset.add_sum_erase _ _ haw] at hzero
  have herase : (∑ b ∈ w.arrows.erase a, cutSign I b * arrowDist r b) =
      ∑ b ∈ w.arrows.erase a, arrowDist r b :=
    Finset.sum_congr rfl fun b hb ↦ by
      obtain ⟨hb_ne, hb_w⟩ := Finset.mem_erase.mp hb
      have hb_not : b ∉ I := fun hbI ↦ hb_ne (hI w b hb_w hbI a haw haI)
      simp [cutSign_apply, hb_not]
  rw [herase, cutSign_apply, ite_eq_left haI] at hzero
  linarith

/-- If a weak cut `I` saturates `2 * I.card = Fintype.card (Total V)` on a quiver admitting a
scaling solution, then `I` is a cut (every simple oriented cycle meets `I` in a unique arrow). -/
theorem isCut_of_isScalingSolution_of_two_mul_card_eq {r : V → Space3}
    (hr : IsScalingSolution r) {I : Finset (Total V)} (hI : IsWeakCut I)
    (hsat : 2 * I.card = Fintype.card (Total V)) :
    IsCut I := by
  classical
  have hsep : IsSeparatedOnArrows r := ((isScalingSolution_iff r).mp hr).isSeparatedOnArrows
  refine (isCut_iff_isWeakCut_and_isStrongCut I).mpr ⟨hI, fun w ↦ ?_⟩
  by_contra hno
  have hdisj : w.arrows ∩ I = ∅ := Finset.ext fun a ↦ by
    simp only [Finset.mem_inter, Finset.notMem_empty, iff_false]
    exact fun ha ↦ hno ⟨a, ha⟩
  have hpos := sum_cutSign_div_scalingCurrent_pos hsep w hdisj
  linarith [sum_cutSign_div_scalingCurrent_eq_zero_of_two_mul_card_eq hr hI hsat w]

/-- If a weak cut `I` saturates `I.card = (Finset.univ \ I).card` on a quiver admitting a scaling
solution, then `I` is a cut. -/
theorem isCut_of_isScalingSolution_of_card_eq_compl [DecidableEq V]
    [∀ a b : V, DecidableEq (a ⟶ b)] {r : V → Space3} (hr : IsScalingSolution r)
    {I : Finset (Total V)} (hI : IsWeakCut I) (hsat : I.card = (Finset.univ \ I).card) :
    IsCut I := by
  have hcard : (Finset.univ \ I).card + I.card = Fintype.card (Total V) :=
    (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)).trans Finset.card_univ
  exact isCut_of_isScalingSolution_of_two_mul_card_eq hr hI (by omega)

/-- On an antisymmetric finite quiver admitting a scaling solution, at most one weak cut can
saturate the cardinality equality `I.card = (Finset.univ \ I).card`. -/
theorem eq_of_isScalingSolution_of_card_eq_compl [DecidableEq V]
    [∀ a b : V, DecidableEq (a ⟶ b)] (hanti : IsAntisymmetricQuiver V) {r : V → Space3}
    (hr : IsScalingSolution r) {I₁ I₂ : Finset (Total V)} (hI₁ : IsWeakCut I₁)
    (hI₂ : IsWeakCut I₂) (hsat₁ : I₁.card = (Finset.univ \ I₁).card)
    (hsat₂ : I₂.card = (Finset.univ \ I₂).card) :
    I₁ = I₂ := by
  have hsep : IsSeparatedOnArrows r := ((isScalingSolution_iff r).mp hr).isSeparatedOnArrows
  have hcard₁ : 2 * I₁.card = Fintype.card (Total V) := by
    have := (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I₁)).trans Finset.card_univ
    omega
  have hcard₂ : 2 * I₂.card = Fintype.card (Total V) := by
    have := (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I₂)).trans Finset.card_univ
    omega
  have hsub : ∀ {J K : Finset (Total V)}, IsWeakCut J → IsWeakCut K →
      2 * J.card = Fintype.card (Total V) → 2 * K.card = Fintype.card (Total V) → J ⊆ K := by
    intro J K hJ hK h2J h2K a haJ
    obtain ⟨w, haw⟩ := exists_simpleCycle_mem_of_isPosConservedCurrent hr.isPosConservedCurrent a
    obtain ⟨b, ⟨hbw, hbK⟩, -⟩ := (isCut_of_isScalingSolution_of_two_mul_card_eq hr hK h2K) w
    by_contra hanotK
    have hab : a ≠ b := fun h ↦ hanotK (h ▸ hbK)
    have heq_a := arrowDist_eq_sum_erase_of_two_mul_card_eq hr hJ h2J w haw haJ
    have heq_b := arrowDist_eq_sum_erase_of_two_mul_card_eq hr hK h2K w hbw hbK
    have hw3 : 3 ≤ w.arrows.card := hanti.three_le_card_arrows w
    have hcard_er : 1 ≤ ((w.arrows.erase a).erase b).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hbw⟩),
        Finset.card_erase_of_mem haw]
      omega
    obtain ⟨d, hd⟩ := Finset.card_pos.mp (by omega : 0 < ((w.arrows.erase a).erase b).card)
    have hba_lt : arrowDist r b < arrowDist r a := by
      rw [heq_a, ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, hbw⟩)]
      have hd_pos : 0 < ∑ c ∈ (w.arrows.erase a).erase b, arrowDist r c :=
        Finset.sum_pos' (fun c _ ↦ arrowDist_nonneg r c) ⟨d, hd, hsep.arrowDist_pos d⟩
      linarith
    have ha_le_sum_b : arrowDist r a ≤ ∑ c ∈ w.arrows.erase b, arrowDist r c :=
      Finset.single_le_sum (fun c _ ↦ arrowDist_nonneg r c) (Finset.mem_erase.mpr ⟨hab, haw⟩)
    linarith
  exact Finset.Subset.antisymm (hsub hI₁ hI₂ hcard₁ hcard₂) (hsub hI₂ hI₁ hcard₂ hcard₁)

/-- On a biconnected finite quiver, if a weak cut `I` saturates
`I.card = (Finset.univ \ I).card`, then every scaling solution has collinear center positions in
`Space3`. -/
theorem collinear_of_isScalingSolution_of_card_eq_compl [DecidableEq V]
    [∀ a b : V, DecidableEq (a ⟶ b)]
    (hbi : IsBiconnectedQuiver V) {r : V → Space3} (hr : IsScalingSolution r)
    {I : Finset (Total V)} (hI : IsWeakCut I)
    (hsat : I.card = (Finset.univ \ I).card) :
    Collinear ℝ (Set.range r) := by
  by_cases hnt : Nontrivial V
  · have hsep : IsSeparatedOnArrows r := ((isScalingSolution_iff r).mp hr).isSeparatedOnArrows
    have hloop : IsLoopless V := fun i ↦ ⟨fun e ↦ hsep ⟨i, i, e⟩ rfl⟩
    have hcard : 2 * I.card = Fintype.card (Total V) := by
      have := (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)).trans Finset.card_univ
      omega
    have hcut : IsCut I := isCut_of_isScalingSolution_of_two_mul_card_eq hr hI hcard
    have hconn : IsWeaklyConnected V := hbi.isWeaklyConnected
    have hsc : IsStronglyConnected V := isStronglyConnected_of_isScalingSolution hconn hr
    obtain ⟨e₀⟩ := exists_total_of_nontrivial_connected hconn
    let SameDir (e₁ e₂ : Total V) : Prop :=
      ∃ c : ℝ, c ≠ 0 ∧ r e₁.right - r e₁.left = c • (r e₂.right - r e₂.left)
    have hshare : ∀ {e₁ e₂ : Total V}, SharesSimpleCycle V e₁ e₂ → SameDir e₁ e₂ := by
      rintro e₁ e₂ ⟨w, he₁, he₂⟩
      obtain ⟨a, ⟨haw, haI⟩, -⟩ := hcut w
      obtain ⟨q, ⟨hc, hmem⟩, -⟩ := w.existsUnique_complPath haw
      obtain ⟨hq_nd, herase⟩ := erase_eq_complPath_toFinset w haw hc hmem
      have hsat_a := arrowDist_eq_sum_erase_of_two_mul_card_eq hr hI hcard w haw haI
      let L : List Space3 := q.toTotalList.map fun b : Total V ↦ r b.right - r b.left
      have hL_sum : L.sum = r a.left - r a.right := path_displacement_sum r q
      have hL_norm : ‖L.sum‖ = (L.map norm).sum := by
        rw [hL_sum, ← arrowDist_apply, hsat_a, herase, List.sum_toFinset _ hq_nd, List.map_map]
        exact congrArg List.sum (List.map_congr_left fun b _ ↦ by
          simp [arrowDist_apply, norm_sub_rev])
      have hL_ne : ∀ v ∈ L, v ≠ 0 := by
        intro v hv
        obtain ⟨b, -, rfl⟩ := List.mem_map.mp hv
        exact sub_ne_zero.mpr (hsep b).symm
      have hunit := list_inv_norm_smul_eq_of_norm_sum_eq hL_ne hL_norm
      have ha_pos : 0 < ‖r a.left - r a.right‖ := by
        rw [← arrowDist_apply]; exact hsep.arrowDist_pos a
      have hvec_of_mem : ∀ e ∈ w.arrows, SameDir e a := fun e hew ↦ by
        by_cases hea : e = a
        · subst hea; exact ⟨1, one_ne_zero, (one_smul _ _).symm⟩
        · have he_q : e ∈ q.toTotalList := by
            have := Finset.mem_erase.mpr ⟨hea, hew⟩
            rwa [herase, List.mem_toFinset] at this
          have hu := hunit (r e.right - r e.left) (List.mem_map_of_mem he_q)
          rw [hL_sum] at hu
          have he_pos : 0 < ‖r e.right - r e.left‖ := by
            rw [norm_sub_rev, ← arrowDist_apply]; exact hsep.arrowDist_pos e
          refine ⟨-(‖r e.right - r e.left‖ * ‖r a.left - r a.right‖⁻¹),
            neg_ne_zero.mpr (mul_ne_zero he_pos.ne' (inv_ne_zero ha_pos.ne')), ?_⟩
          have hmul := congrArg (fun z : Space3 ↦ ‖r e.right - r e.left‖ • z) hu
          simp only [smul_inv_smul₀ he_pos.ne', smul_smul] at hmul
          rw [neg_smul, ← smul_neg, neg_sub]
          exact hmul
      obtain ⟨c₁, hc₁, h₁⟩ := hvec_of_mem e₁ he₁
      obtain ⟨c₂, hc₂, h₂⟩ := hvec_of_mem e₂ he₂
      refine ⟨c₁ * c₂⁻¹, mul_ne_zero hc₁ (inv_ne_zero hc₂), ?_⟩
      rw [h₁, h₂, mul_smul, inv_smul_smul₀ hc₂]
    have heqv_dir : ∀ {e₁ e₂ : Total V}, CycleShareEquiv V e₁ e₂ → SameDir e₁ e₂ := by
      intro e₁ e₂ heqv
      induction heqv with
      | rel _ _ hxy => exact hshare hxy
      | refl _ => exact ⟨1, one_ne_zero, (one_smul _ _).symm⟩
      | symm _ _ _ ih =>
        obtain ⟨c, hc, h⟩ := ih
        exact ⟨c⁻¹, inv_ne_zero hc, by rw [h, inv_smul_smul₀ hc]⟩
      | trans _ _ _ _ _ ih₁ ih₂ =>
        obtain ⟨c₁, hc₁, h₁⟩ := ih₁
        obtain ⟨c₂, hc₂, h₂⟩ := ih₂
        exact ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, by rw [h₁, h₂, mul_smul]⟩
    let v₀ : Space3 := r e₀.right - r e₀.left
    have harrow_span : ∀ e : Total V, ∃ c : ℝ, r e.right - r e.left = c • v₀ := fun e ↦ by
      obtain ⟨c, -, hc⟩ := heqv_dir
        (cycleShareEquiv_of_isBiconnected_of_isStronglyConnected hloop hbi hsc e e₀)
      exact ⟨c, hc⟩
    have hwalk_span : ∀ {u x : V} (p : (TauCeti.Quiver.underlyingGraph V).Walk u x),
        ∃ t : ℝ, r x - r u = t • v₀ := by
      intro u x p
      induction p with
      | nil => exact ⟨0, by simp⟩
      | @cons a b _ hadj _ ih =>
        obtain ⟨t', ht'⟩ := ih
        have hab : ∃ s : ℝ, r b - r a = s • v₀ := by
          rcases (TauCeti.Quiver.underlyingGraph_adj.mp hadj).2 with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
          · exact harrow_span ⟨a, b, e⟩
          · obtain ⟨s, hs⟩ := harrow_span ⟨b, a, e⟩
            exact ⟨-s, by rw [neg_smul, ← hs]; abel⟩
        obtain ⟨s, hs⟩ := hab
        refine ⟨t' + s, ?_⟩
        rw [add_smul, ← ht', ← hs]
        abel
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨r e₀.left, v₀, ?_⟩
    rintro _ ⟨x, rfl⟩
    rw [isWeaklyConnected_def] at hconn
    obtain ⟨w⟩ := hconn.preconnected e₀.left x
    obtain ⟨t, ht⟩ := hwalk_span w
    exact ⟨t, by rw [vadd_eq_add, ← ht, sub_add_cancel]⟩
  · have : Subsingleton V := not_nontrivial_iff_subsingleton.mp hnt
    rcases isEmpty_or_nonempty V with hE | hne
    · rw [Set.range_eq_empty]
      exact collinear_empty ℝ Space3
    · obtain ⟨v₀⟩ := hne
      have hrng : Set.range r = {r v₀} := Set.ext fun y ↦
        ⟨fun ⟨x, hx⟩ ↦ Subsingleton.elim x v₀ ▸ hx.symm, fun hy ↦ ⟨v₀, hy.symm⟩⟩
      rw [hrng]
      exact collinear_singleton ℝ (r v₀)

/-- Quantitative stability of the weak-cut inequality around the attractor stability parameter:
if `|δ a| ≤ 1 / (2 * (|Q₁| + 1))` on every arrow and `a mapsto 1 + δ a + 1 / r_a` is conserved on
an arrow-separated configuration `r`, then `2 * I.card ≤ Fintype.card (Total V)` for every weak
cut `I`. -/
theorem two_mul_card_le_of_perturbed_attractor {δ : Total V → ℝ}
    (hδ : ∀ a : Total V, |δ a| ≤ 1 / (2 * ((Fintype.card (Total V) : ℝ) + 1)))
    {r : V → Space3} (hr : IsSeparatedOnArrows r)
    (hcons : IsConservedCurrent (fun a ↦ 1 + δ a + invDistCurrent r a))
    {I : Finset (Total V)} (hI : IsWeakCut I) :
    2 * I.card ≤ Fintype.card (Total V) := by
  let N : ℝ := Fintype.card (Total V)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  let ε : ℝ := 1 / (2 * (N + 1))
  have hε_le_half : ε ≤ 1 / 2 := by
    dsimp only [ε]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  let lam : Total V → ℝ := fun a ↦ 1 + δ a + invDistCurrent r a
  have hlam_pos : IsPosConservedCurrent lam :=
    (isPosConservedCurrent_iff lam).mpr ⟨hcons, fun a ↦ by
      have habs := (abs_le.mp (hδ a)).1
      have hinv := hr.invDistCurrent_pos a
      dsimp only [lam]
      linarith⟩
  obtain ⟨μ, hμ_pos, hμ_eq⟩ := exists_pos_cycle_decomposition hlam_pos
  have hnonneg : 0 ≤ ∑ w : SimpleCycle V,
      μ w * ∑ a ∈ w.arrows, cutSign I a / attractorCurrent r a :=
    Finset.sum_nonneg fun w _ ↦
      mul_nonneg (hμ_pos w).le (sum_cutSign_div_attractorCurrent_nonneg hr hI w)
  rw [sum_mul_sum_cycle_eq_sum_boundaryMap₂, hμ_eq] at hnonneg
  have hattr_gt_one : ∀ a : Total V, 1 < attractorCurrent r a := fun a ↦ by
    rw [attractorCurrent_apply]
    linarith [one_div_pos.mpr (hr.arrowDist_pos a)]
  have hrewrite : (∑ a : Total V, lam a * (cutSign I a / attractorCurrent r a)) =
      (∑ a : Total V, cutSign I a) +
        ∑ a : Total V, cutSign I a * δ a / attractorCurrent r a := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hattr_ne : attractorCurrent r a ≠ 0 := by linarith [hattr_gt_one a]
    have hlam_def : lam a = attractorCurrent r a + δ a := by
      simp only [lam, attractorCurrent_apply, invDistCurrent_apply]
      ring
    rw [hlam_def]
    field_simp
  rw [hrewrite, sum_cutSign_univ_eq_card_sub_two_mul] at hnonneg
  have herr_lt_one : (∑ a : Total V, cutSign I a * δ a / attractorCurrent r a) < 1 := by
    have hterm_le : ∀ a : Total V, cutSign I a * δ a / attractorCurrent r a ≤ ε := fun a ↦ by
      have hattr_pos : 0 < attractorCurrent r a := by linarith [hattr_gt_one a]
      calc cutSign I a * δ a / attractorCurrent r a
          ≤ |cutSign I a * δ a / attractorCurrent r a| := le_abs_self _
        _ = |δ a| / attractorCurrent r a := by
            rw [abs_div, abs_mul, abs_cutSign, one_mul, abs_of_pos hattr_pos]
        _ ≤ |δ a| / 1 :=
            div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one (hattr_gt_one a).le
        _ = |δ a| := div_one _
        _ ≤ ε := hδ a
    calc (∑ a : Total V, cutSign I a * δ a / attractorCurrent r a)
        ≤ ∑ _a : Total V, ε := Finset.sum_le_sum fun a _ ↦ hterm_le a
      _ = N * ε := by simp [N, Finset.sum_const]
      _ < 1 := by
          dsimp only [ε]
          rw [mul_one_div, div_lt_one (by positivity)]
          linarith
  have hlt : 2 * (I.card : ℝ) < (Fintype.card (Total V) : ℝ) + 1 := by linarith
  have hlt_nat : 2 * I.card < Fintype.card (Total V) + 1 := by exact_mod_cast hlt
  omega

/-- Uniform stability of the weak-cut inequality under small perturbations of the attractor
current: there exists `ε > 0` depending only on `Fintype.card (Total V)` such that any arrow-
separated configuration conserving `1 + δ + 1 / r` with `|δ| ≤ ε` satisfies `2 * |I| ≤ |Q₁|` on
every weak cut `I`. -/
theorem exists_pos_perturbed_attractor_two_mul_card_le :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (δ : Total V → ℝ), (∀ a : Total V, |δ a| ≤ ε) →
      ∀ (r : V → Space3), IsSeparatedOnArrows r →
        IsConservedCurrent (fun a ↦ 1 + δ a + invDistCurrent r a) →
        ∀ {I : Finset (Total V)}, IsWeakCut I →
          2 * I.card ≤ Fintype.card (Total V) :=
  ⟨1 / (2 * ((Fintype.card (Total V) : ℝ) + 1)), by positivity,
    fun _ hδ _ hr hcons _ hI ↦ two_mul_card_le_of_perturbed_attractor hδ hr hcons hI⟩

end WeakCutAndSaturation

/-! ### 3. Hamiltonian R-Charge Coulomb Inequalities, 2-Center Obstruction, and 3-Center Quivers
(Proposition 2.4, Section 1 lines 198–205) -/

section HamiltonianCoulomb

variable {V : Type u} [Quiver.{v} V] [Fintype V] [∀ a b : V, Fintype (a ⟶ b)]

/-- On any finite loopless quiver ordered by `idx : V ≃ Fin n`, the upper-triangular sum of signed
arrow counts equals `|Q₁| - 2 |backwardArrows idx|`. -/
theorem sum_signedArrowCount_eq_card_sub_two_mul_backwardArrows (hloop : IsLoopless V) {n : ℕ}
    (idx : V ≃ Fin n) :
    (∑ p : V × V with idx p.1 < idx p.2,
      ((Fintype.card (p.1 ⟶ p.2) : ℤ) - (Fintype.card (p.2 ⟶ p.1) : ℤ))) =
      (Fintype.card (Total V) : ℤ) - 2 * ((backwardArrows idx).card : ℤ) := by
  classical
  let totProdEquiv : Total V ≃ Σ p : V × V, p.1 ⟶ p.2 :=
    (totalEquivSigma V).trans
      ⟨fun s ↦ ⟨(s.1, s.2.1), s.2.2⟩, fun t ↦ ⟨t.1.1, t.1.2, t.2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
  have htot : Fintype.card (Total V) = ∑ p : V × V, Fintype.card (p.1 ⟶ p.2) := by
    rw [Fintype.card_congr totProdEquiv, Fintype.card_sigma]
  have hback : (backwardArrows idx).card =
      ∑ p : V × V with idx p.2 < idx p.1, Fintype.card (p.1 ⟶ p.2) := by
    have hbij : (backwardArrows idx : Set (Total V)).ncard =
        (Finset.univ.filter fun t : Σ p : V × V, p.1 ⟶ p.2 ↦ idx t.1.2 < idx t.1.1).card := by
      rw [Set.ncard_coe_finset]
      refine Finset.card_bij (fun a _ ↦ totProdEquiv a) (fun a ha ↦ ?_)
        (fun _ _ _ _ h ↦ totProdEquiv.injective h) (fun t ht ↦ ?_)
      · rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, (mem_backwardArrows idx a).mp ha⟩
      · refine ⟨totProdEquiv.symm t, ?_, totProdEquiv.apply_symm_apply t⟩
        rw [mem_backwardArrows]
        exact (Finset.mem_filter.mp ht).2
    rw [Set.ncard_coe_finset] at hbij
    rw [hbij]
    have hflt : (Finset.univ.filter fun t : Σ p : V × V, p.1 ⟶ p.2 ↦ idx t.1.2 < idx t.1.1) =
        (Finset.univ.filter fun p : V × V ↦ idx p.2 < idx p.1).sigma
          (fun p ↦ (Finset.univ : Finset (p.1 ⟶ p.2))) :=
      Finset.ext fun t ↦ by simp
    rw [hflt, Finset.card_sigma]
    simp
  have hswap : (∑ p : V × V with idx p.2 < idx p.1, Fintype.card (p.1 ⟶ p.2)) =
      ∑ p : V × V with idx p.1 < idx p.2, Fintype.card (p.2 ⟶ p.1) := by
    refine Finset.sum_bij (fun p _ ↦ p.swap) (fun p hp ↦ ?_)
      (fun _ _ _ _ h ↦ Prod.swap_injective h) (fun q hq ↦ ⟨q.swap, ?_, Prod.swap_swap q⟩)
      (fun _ _ ↦ rfl) <;>
    · rw [Finset.mem_filter] at *
      exact ⟨Finset.mem_univ _, by simpa using ‹_ ∧ _›.2⟩
  have hsplit : (∑ p : V × V, Fintype.card (p.1 ⟶ p.2)) =
      (∑ p : V × V with idx p.1 < idx p.2, Fintype.card (p.1 ⟶ p.2)) +
        ∑ p : V × V with idx p.2 < idx p.1, Fintype.card (p.1 ⟶ p.2) := by
    rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun p _ h₁ h₂ ↦ lt_asymm h₁ h₂)]
    refine (Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ ?_).symm
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
      not_lt] at hp
    have hp_eq : p.1 = p.2 := idx.injective (le_antisymm hp.2 hp.1)
    rcases p with ⟨u, v⟩
    dsimp only at hp_eq ⊢
    subst hp_eq
    have : IsEmpty (u ⟶ u) := hloop u
    exact Fintype.card_eq_zero
  rw [htot, hsplit, hback, hswap, Finset.sum_sub_distrib]
  simp only [Nat.cast_add, Nat.cast_sum]
  ring

/-- On a finite loopless quiver admitting an R-charge and a Hamiltonian cycle `w₀`, if either a
scaling solution or an attractor solution exists, then every cyclic parameterization `idx` of `w₀`
satisfies `0 ≤ ∑_{idx i < idx j} (|i ⟶ j| - |j ⟶ i|)`. -/
theorem nonneg_sum_signedArrowCount_of_hamiltonianOrdering (hloop : IsLoopless V)
    (hR : ∃ R : Total V → ℝ, IsRCharge R)
    (hsol : (∃ r : V → Space3, IsScalingSolution r) ∨
      (∃ r : V → Space3, IsAttractorSolution r))
    {w₀ : SimpleCycle V} {idx : V ≃ Fin (Fintype.card V)}
    (hord : IsHamiltonianOrdering w₀ idx) :
    0 ≤ ∑ p : V × V with idx p.1 < idx p.2,
      ((Fintype.card (p.1 ⟶ p.2) : ℤ) - (Fintype.card (p.2 ⟶ p.1) : ℤ)) := by
  have hcut : IsWeakCut (backwardArrows idx) :=
    (isCut_backwardArrows_of_exists_isRCharge ((isLoopless_iff V).mp hloop) hR hord).isWeakCut
  have h2le : 2 * (backwardArrows idx).card ≤ Fintype.card (Total V) :=
    hsol.elim (fun ⟨_, hr⟩ ↦ two_mul_card_le_of_isScalingSolution hr hcut)
      (fun ⟨_, hr⟩ ↦ two_mul_card_le_of_isAttractorSolution hr hcut)
  rw [sum_signedArrowCount_eq_card_sub_two_mul_backwardArrows hloop idx]
  omega

/-- On the Dirac–Schwinger–Zwanziger quiver of a skew-symmetric integer pairing `κ`, if an
R-charge, a Hamiltonian cycle `w₀`, and a scaling or attractor solution exist, then
`0 ≤ ∑_{idx i < idx j} κ i j` for every cyclic parameterization `idx` of `w₀`. -/
theorem nonneg_sum_dsz_of_hamiltonianOrdering {W : Type u} [Fintype W] {κ : W → W → ℤ}
    (hskew : ∀ x y : W, κ x y = -κ y x)
    (hR : ∃ R : Total (DSZCenter κ) → ℝ, IsRCharge R)
    (hsol : (∃ r : DSZCenter κ → Space3, IsScalingSolution r) ∨
      (∃ r : DSZCenter κ → Space3, IsAttractorSolution r))
    {w₀ : SimpleCycle (DSZCenter κ)}
    {idx : DSZCenter κ ≃ Fin (Fintype.card (DSZCenter κ))}
    (hord : IsHamiltonianOrdering w₀ idx) :
    0 ≤ ∑ p : W × W with idx ⟨p.1⟩ < idx ⟨p.2⟩, κ p.1 p.2 := by
  have hgen := nonneg_sum_signedArrowCount_of_hamiltonianOrdering
    (DSZCenter.isLoopless hskew) hR hsol hord
  let e : W × W ≃ DSZCenter κ × DSZCenter κ :=
    (DSZCenter.equiv κ).symm.prodCongr (DSZCenter.equiv κ).symm
  have hsum_eq : (∑ p : W × W with idx ⟨p.1⟩ < idx ⟨p.2⟩, κ p.1 p.2) =
      ∑ q : DSZCenter κ × DSZCenter κ with idx q.1 < idx q.2,
        ((Fintype.card (q.1 ⟶ q.2) : ℤ) - (Fintype.card (q.2 ⟶ q.1) : ℤ)) := by
    refine Finset.sum_bij (fun p _ ↦ e p) (fun p hp ↦ ?_)
      (fun _ _ _ _ h ↦ e.injective h) (fun q hq ↦ ⟨e.symm q, ?_, e.apply_symm_apply q⟩)
      (fun p _ ↦ (DSZCenter.card_hom_sub_card_hom hskew ⟨p.1⟩ ⟨p.2⟩).symm) <;>
    · rw [Finset.mem_filter] at *
      exact ⟨Finset.mem_univ _, by simpa [e] using ‹_ ∧ _›.2⟩
  rwa [hsum_eq]

/-- Two-center obstruction for scaling solutions: no antisymmetric weakly connected quiver on two
vertices admits a scaling solution. -/
theorem not_exists_isScalingSolution_of_card_eq_two (hconn : IsWeaklyConnected V)
    (hanti : IsAntisymmetricQuiver V) (hcard : Fintype.card V = 2) :
    ¬ ∃ r : V → Space3, IsScalingSolution r := by
  rintro ⟨r, hr⟩
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a₀⟩ := exists_total_of_nontrivial_connected hconn
  obtain ⟨w, -⟩ := exists_simpleCycle_mem_of_isPosConservedCurrent hr.isPosConservedCurrent a₀
  have h3 : 3 ≤ w.arrows.card := hanti.three_le_card_arrows w
  have hle : w.arrows.card ≤ Fintype.card V := by
    classical
    rw [← Finset.card_image_of_injOn w.left_injOn]
    exact (Finset.card_le_univ _).trans_eq Finset.card_univ
  omega

/-- Two-center obstruction for attractor solutions: no antisymmetric weakly connected quiver on two
vertices admits an attractor solution. -/
theorem not_exists_isAttractorSolution_of_card_eq_two (hconn : IsWeaklyConnected V)
    (hanti : IsAntisymmetricQuiver V) (hcard : Fintype.card V = 2) :
    ¬ ∃ r : V → Space3, IsAttractorSolution r := by
  rintro ⟨r, hr⟩
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a₀⟩ := exists_total_of_nontrivial_connected hconn
  obtain ⟨w, -⟩ := exists_simpleCycle_mem_of_isPosConservedCurrent hr.isPosConservedCurrent a₀
  have h3 : 3 ≤ w.arrows.card := hanti.three_le_card_arrows w
  have hle : w.arrows.card ≤ Fintype.card V := by
    classical
    rw [← Finset.card_image_of_injOn w.left_injOn]
    exact (Finset.card_le_univ _).trans_eq Finset.card_univ
  omega

end HamiltonianCoulomb

/-! ### 4. Three-Center Cyclic Quivers and Explicit Geometric Witnesses
(Section 1, lines 198–205) -/

section ThreeCenterQuiver

/-- Arrow multiplicity matrix on `Fin 3` for the three-center cyclic quiver `0 → 1 → 2 → 0` with
multiplicities `k₀₁`, `k₁₂`, and `k₂₀`. -/
def cyclic3Mult (k₀₁ k₁₂ k₂₀ : ℕ) : Fin 3 → Fin 3 → ℕ
  | 0, 1 => k₀₁
  | 1, 2 => k₁₂
  | 2, 0 => k₂₀
  | _, _ => 0

/-- Vertex type of the three-center cyclic quiver with arrow multiplicities `k₀₁` (`0 → 1`),
`k₁₂` (`1 → 2`), and `k₂₀` (`2 → 0`). -/
@[ext]
structure Cyclic3 (k₀₁ k₁₂ k₂₀ : ℕ) where
  /-- Underlying center index in `Fin 3`. -/
  val : Fin 3
  deriving DecidableEq

/-- Canonical equivalence between `Cyclic3 k₀₁ k₁₂ k₂₀` and `Fin 3`. -/
def cyclic3EquivFin (k₀₁ k₁₂ k₂₀ : ℕ) : Cyclic3 k₀₁ k₁₂ k₂₀ ≃ Fin 3 :=
  ⟨Cyclic3.val, Cyclic3.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Finiteness of `Cyclic3 k₀₁ k₁₂ k₂₀`. -/
scoped instance instFintypeCyclic3 (k₀₁ k₁₂ k₂₀ : ℕ) : Fintype (Cyclic3 k₀₁ k₁₂ k₂₀) :=
  Fintype.ofEquiv (Fin 3) (cyclic3EquivFin k₀₁ k₁₂ k₂₀).symm

/-- Nontriviality of `Cyclic3 k₀₁ k₁₂ k₂₀`. -/
scoped instance instNontrivialCyclic3 (k₀₁ k₁₂ k₂₀ : ℕ) : Nontrivial (Cyclic3 k₀₁ k₁₂ k₂₀) :=
  ⟨⟨0⟩, ⟨1⟩, fun h ↦ Fin.zero_ne_one (congrArg Cyclic3.val h)⟩

/-- Quiver structure on `Cyclic3 k₀₁ k₁₂ k₂₀` with `cyclic3Mult k₀₁ k₁₂ k₂₀ u.val v.val` arrows
from `u` to `v`. -/
scoped instance instQuiverCyclic3 (k₀₁ k₁₂ k₂₀ : ℕ) : Quiver.{0} (Cyclic3 k₀₁ k₁₂ k₂₀) where
  Hom u v := Fin (cyclic3Mult k₀₁ k₁₂ k₂₀ u.val v.val)

/-- Decidable equality on hom-types of `Cyclic3 k₀₁ k₁₂ k₂₀`. -/
scoped instance instDecidableEqCyclic3Hom (k₀₁ k₁₂ k₂₀ : ℕ) (u v : Cyclic3 k₀₁ k₁₂ k₂₀) :
    DecidableEq (u ⟶ v) :=
  inferInstanceAs (DecidableEq (Fin (cyclic3Mult k₀₁ k₁₂ k₂₀ u.val v.val)))

/-- Finiteness of hom-types of `Cyclic3 k₀₁ k₁₂ k₂₀`. -/
scoped instance instFintypeCyclic3Hom (k₀₁ k₁₂ k₂₀ : ℕ) (u v : Cyclic3 k₀₁ k₁₂ k₂₀) :
    Fintype (u ⟶ v) :=
  inferInstanceAs (Fintype (Fin (cyclic3Mult k₀₁ k₁₂ k₂₀ u.val v.val)))

private def cyclic3TotalEquiv (k₀₁ k₁₂ k₂₀ : ℕ) :
    Total (Cyclic3 k₀₁ k₁₂ k₂₀) ≃
      Σ u : Fin 3, Σ v : Fin 3, Fin (cyclic3Mult k₀₁ k₁₂ k₂₀ u v) where
  toFun a := ⟨a.left.val, a.right.val, a.hom⟩
  invFun s := ⟨⟨s.1⟩, ⟨s.2.1⟩, s.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem sum_total_cyclic3 {M : Type*} [AddCommMonoid M] {k₀₁ k₁₂ k₂₀ : ℕ}
    (g : Total (Cyclic3 k₀₁ k₁₂ k₂₀) → M) :
    (∑ a : Total (Cyclic3 k₀₁ k₁₂ k₂₀), g a) =
      (∑ f : Fin k₀₁, g ⟨⟨0⟩, ⟨1⟩, f⟩) +
      (∑ f : Fin k₁₂, g ⟨⟨1⟩, ⟨2⟩, f⟩) +
      (∑ f : Fin k₂₀, g ⟨⟨2⟩, ⟨0⟩, f⟩) := by
  rw [← Equiv.sum_comp (cyclic3TotalEquiv k₀₁ k₁₂ k₂₀).symm, ← Finset.univ_sigma_univ,
    Finset.sum_sigma, Fin.sum_univ_three]
  simp only [← Finset.univ_sigma_univ, Finset.sum_sigma, Fin.sum_univ_three]
  change ((∑ f : Fin 0, g ⟨⟨0⟩, ⟨0⟩, f⟩) + (∑ f : Fin k₀₁, g ⟨⟨0⟩, ⟨1⟩, f⟩) +
      (∑ f : Fin 0, g ⟨⟨0⟩, ⟨2⟩, f⟩)) +
    ((∑ f : Fin 0, g ⟨⟨1⟩, ⟨0⟩, f⟩) + (∑ f : Fin 0, g ⟨⟨1⟩, ⟨1⟩, f⟩) +
      (∑ f : Fin k₁₂, g ⟨⟨1⟩, ⟨2⟩, f⟩)) +
    ((∑ f : Fin k₂₀, g ⟨⟨2⟩, ⟨0⟩, f⟩) + (∑ f : Fin 0, g ⟨⟨2⟩, ⟨1⟩, f⟩) +
      (∑ f : Fin 0, g ⟨⟨2⟩, ⟨2⟩, f⟩)) = _
  simp only [Fin.sum_univ_zero, add_zero, zero_add]

/-- Total number of bundled arrows of `Cyclic3 k₀₁ k₁₂ k₂₀`. -/
@[simp]
theorem card_total_cyclic3 (k₀₁ k₁₂ k₂₀ : ℕ) :
    Fintype.card (Total (Cyclic3 k₀₁ k₁₂ k₂₀)) = k₀₁ + k₁₂ + k₂₀ := by
  rw [← Finset.card_univ, Finset.card_eq_sum_ones, sum_total_cyclic3]
  simp

/-- Every three-center cyclic quiver `Cyclic3 k₀₁ k₁₂ k₂₀` is antisymmetric. -/
theorem isAntisymmetricQuiver_cyclic3 (k₀₁ k₁₂ k₂₀ : ℕ) :
    IsAntisymmetricQuiver (Cyclic3 k₀₁ k₁₂ k₂₀) := by
  rintro ⟨⟨_ | _ | _ | u, hu⟩⟩ ⟨⟨_ | _ | _ | v, hv⟩⟩ ⟨h⟩ <;>
    refine ⟨fun g ↦ ?_⟩ <;>
    first | exact h.elim0 | exact g.elim0

/-- When all three cyclic multiplicities are positive, `Cyclic3 k₀₁ k₁₂ k₂₀` is biconnected. -/
theorem isBiconnectedQuiver_cyclic3 {k₀₁ k₁₂ k₂₀ : ℕ} (h₀₁ : 1 ≤ k₀₁) (h₁₂ : 1 ≤ k₁₂)
    (h₂₀ : 1 ≤ k₂₀) : IsBiconnectedQuiver (Cyclic3 k₀₁ k₁₂ k₂₀) := by
  have hadj : ∀ u v : Cyclic3 k₀₁ k₁₂ k₂₀, u ≠ v →
      (TauCeti.Quiver.underlyingGraph (Cyclic3 k₀₁ k₁₂ k₂₀)).Adj u v := by
    rintro ⟨u⟩ ⟨v⟩ huv
    rw [TauCeti.Quiver.underlyingGraph_adj]
    refine ⟨huv, ?_⟩
    fin_cases u <;> fin_cases v
    · exact (huv rfl).elim
    · exact Or.inl ⟨⟨0, h₀₁⟩⟩
    · exact Or.inr ⟨⟨0, h₂₀⟩⟩
    · exact Or.inr ⟨⟨0, h₀₁⟩⟩
    · exact (huv rfl).elim
    · exact Or.inl ⟨⟨0, h₁₂⟩⟩
    · exact Or.inl ⟨⟨0, h₂₀⟩⟩
    · exact Or.inr ⟨⟨0, h₁₂⟩⟩
    · exact (huv rfl).elim
  rw [isBiconnectedQuiver_iff_compl_isWeaklyConnected, isWeaklyConnected_def]
  refine ⟨⟨fun u v ↦ by
    by_cases h : u = v
    · exact h ▸ .rfl
    · exact (hadj u v h).reachable⟩, fun i ↦ ?_⟩
  obtain ⟨j, hji⟩ : ∃ j : Cyclic3 k₀₁ k₁₂ k₂₀, j ≠ i := exists_ne i
  have : Nonempty {x : Cyclic3 k₀₁ k₁₂ k₂₀ // x ≠ i} := ⟨⟨j, hji⟩⟩
  rw [isWeaklyConnected_def]
  refine ⟨fun x y ↦ ?_⟩
  by_cases hxy : x = y
  · exact hxy ▸ .rfl
  · have hval : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
    exact SimpleGraph.Adj.reachable (by
      rw [underlyingGraph_subtype_eq_induce, SimpleGraph.induce_adj]
      exact hadj x.1 y.1 hval)

/-- Outgoing-arrow subset `{a ∈ Q₁ | s(a) = i}` on `Cyclic3 k₀₁ k₁₂ k₂₀`. -/
def cyclic3OutCut (k₀₁ k₁₂ k₂₀ : ℕ) (i : Fin 3) : Finset (Total (Cyclic3 k₀₁ k₁₂ k₂₀)) :=
  Finset.univ.filter fun a ↦ a.left.val = i

/-- Every outgoing-arrow set `cyclic3OutCut k₀₁ k₁₂ k₂₀ i` is a weak cut. -/
theorem isWeakCut_cyclic3OutCut (k₀₁ k₁₂ k₂₀ : ℕ) (i : Fin 3) :
    IsWeakCut (cyclic3OutCut k₀₁ k₁₂ k₂₀ i) := by
  intro w a haw haI b hbw hbI
  simp only [cyclic3OutCut, Finset.mem_filter, Finset.mem_univ, true_and] at haI hbI
  exact w.left_injOn haw hbw (Cyclic3.ext (haI.trans hbI.symm))

private theorem card_cyclic3OutCut_zero (k₀₁ k₁₂ k₂₀ : ℕ) :
    (cyclic3OutCut k₀₁ k₁₂ k₂₀ 0).card = k₀₁ := by
  rw [cyclic3OutCut, Finset.card_filter, sum_total_cyclic3]
  simp

private theorem card_cyclic3OutCut_one (k₀₁ k₁₂ k₂₀ : ℕ) :
    (cyclic3OutCut k₀₁ k₁₂ k₂₀ 1).card = k₁₂ := by
  rw [cyclic3OutCut, Finset.card_filter, sum_total_cyclic3]
  simp

private theorem card_cyclic3OutCut_two (k₀₁ k₁₂ k₂₀ : ℕ) :
    (cyclic3OutCut k₀₁ k₁₂ k₂₀ 2).card = k₂₀ := by
  rw [cyclic3OutCut, Finset.card_filter, sum_total_cyclic3]
  simp

/-- Three-center triangle inequalities: if `Cyclic3 k₀₁ k₁₂ k₂₀` admits a scaling solution, then
`k₀₁ ≤ k₁₂ + k₂₀`, `k₁₂ ≤ k₂₀ + k₀₁`, and `k₂₀ ≤ k₀₁ + k₁₂`. -/
theorem cyclic3_triangle_ineq_of_isScalingSolution {k₀₁ k₁₂ k₂₀ : ℕ}
    {r : Cyclic3 k₀₁ k₁₂ k₂₀ → Space3} (hr : IsScalingSolution r) :
    k₀₁ ≤ k₁₂ + k₂₀ ∧ k₁₂ ≤ k₂₀ + k₀₁ ∧ k₂₀ ≤ k₀₁ + k₁₂ := by
  have h0 := two_mul_card_le_of_isScalingSolution hr (isWeakCut_cyclic3OutCut k₀₁ k₁₂ k₂₀ 0)
  have h1 := two_mul_card_le_of_isScalingSolution hr (isWeakCut_cyclic3OutCut k₀₁ k₁₂ k₂₀ 1)
  have h2 := two_mul_card_le_of_isScalingSolution hr (isWeakCut_cyclic3OutCut k₀₁ k₁₂ k₂₀ 2)
  rw [card_cyclic3OutCut_zero, card_total_cyclic3] at h0
  rw [card_cyclic3OutCut_one, card_total_cyclic3] at h1
  rw [card_cyclic3OutCut_two, card_total_cyclic3] at h2
  omega

/-- Three-center strict triangle inequalities for attractor solutions on `Cyclic3 k₀₁ k₁₂ k₂₀`
when all three multiplicities are positive. -/
theorem cyclic3_triangle_lt_of_isAttractorSolution {k₀₁ k₁₂ k₂₀ : ℕ} (h₀₁ : 1 ≤ k₀₁)
    (h₁₂ : 1 ≤ k₁₂) (h₂₀ : 1 ≤ k₂₀) {r : Cyclic3 k₀₁ k₁₂ k₂₀ → Space3}
    (hr : IsAttractorSolution r) :
    k₀₁ < k₁₂ + k₂₀ ∧ k₁₂ < k₂₀ + k₀₁ ∧ k₂₀ < k₀₁ + k₁₂ := by
  have hconn := (isBiconnectedQuiver_cyclic3 h₀₁ h₁₂ h₂₀).isWeaklyConnected
  have hanti := isAntisymmetricQuiver_cyclic3 k₀₁ k₁₂ k₂₀
  have h0 := two_mul_card_lt_of_isAttractorSolution hconn hanti hr
    (isWeakCut_cyclic3OutCut k₀₁ k₁₂ k₂₀ 0)
  have h1 := two_mul_card_lt_of_isAttractorSolution hconn hanti hr
    (isWeakCut_cyclic3OutCut k₀₁ k₁₂ k₂₀ 1)
  have h2 := two_mul_card_lt_of_isAttractorSolution hconn hanti hr
    (isWeakCut_cyclic3OutCut k₀₁ k₁₂ k₂₀ 2)
  rw [card_cyclic3OutCut_zero, card_total_cyclic3] at h0
  rw [card_cyclic3OutCut_one, card_total_cyclic3] at h1
  rw [card_cyclic3OutCut_two, card_total_cyclic3] at h2
  omega

/-- Equilateral three-center configuration on `Cyclic3 2 2 2` placing center `i` at the standard
orthonormal basis vector `e_i` of `Space3`. -/
noncomputable def cyclic3EquilateralPos (x : Cyclic3 2 2 2) : Space3 :=
  EuclideanSpace.single x.val (1 : ℝ)

private theorem norm_single_sub_single_eq (i j : Fin 3) (hij : i ≠ j) :
    ‖EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ)‖ = √2 := by
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)
  have hsq : ‖EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ)‖ ^ 2 = 2 := by
    rw [norm_sub_sq_real, horth.1 i, horth.1 j, horth.2 hij]
    norm_num
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans (by rw [hsq])

/-- `cyclic3EquilateralPos` is a scaling solution on the biconnected antisymmetric quiver
`Cyclic3 2 2 2`. -/
theorem isScalingSolution_cyclic3EquilateralPos :
    IsScalingSolution cyclic3EquilateralPos := by
  rw [isScalingSolution_iff, isDenefSolution_iff_sum]
  have hsep : IsSeparatedOnArrows cyclic3EquilateralPos := by
    refine Function.Injective.isSeparatedOnArrows (fun x y hxy ↦ Cyclic3.ext ?_)
      (isAntisymmetricQuiver_cyclic3 2 2 2).isLoopless
    by_contra hne
    have hd := norm_single_sub_single_eq x.val y.val hne
    change ‖cyclic3EquilateralPos x - cyclic3EquilateralPos y‖ = √2 at hd
    rw [hxy, sub_self, norm_zero] at hd
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  refine ⟨hsep, fun ⟨i⟩ ↦ ?_⟩
  rw [sum_total_cyclic3, sum_total_cyclic3]
  have hd01 : ‖cyclic3EquilateralPos ⟨0⟩ - cyclic3EquilateralPos ⟨1⟩‖ = √2 :=
    norm_single_sub_single_eq 0 1 (by decide)
  have hd12 : ‖cyclic3EquilateralPos ⟨1⟩ - cyclic3EquilateralPos ⟨2⟩‖ = √2 :=
    norm_single_sub_single_eq 1 2 (by decide)
  have hd20 : ‖cyclic3EquilateralPos ⟨2⟩ - cyclic3EquilateralPos ⟨0⟩‖ = √2 :=
    norm_single_sub_single_eq 2 0 (by decide)
  fin_cases i <;> simp [hd01, hd12, hd20]

/-- The equilateral scaling configuration `cyclic3EquilateralPos` on `Cyclic3 2 2 2` is not
collinear in `Space3`. -/
theorem not_collinear_cyclic3EquilateralPos :
    ¬ Collinear ℝ (Set.range cyclic3EquilateralPos) := by
  intro hcol
  have hmem0 : cyclic3EquilateralPos ⟨0⟩ ∈ Set.range cyclic3EquilateralPos := ⟨⟨0⟩, rfl⟩
  rw [collinear_iff_of_mem hmem0] at hcol
  obtain ⟨v, hv⟩ := hcol
  obtain ⟨t₁, ht₁⟩ := hv (cyclic3EquilateralPos ⟨1⟩) ⟨⟨1⟩, rfl⟩
  obtain ⟨t₂, ht₂⟩ := hv (cyclic3EquilateralPos ⟨2⟩) ⟨⟨2⟩, rfl⟩
  have hc11 : (cyclic3EquilateralPos ⟨1⟩).ofLp 1 = (t₁ • v +ᵥ cyclic3EquilateralPos ⟨0⟩).ofLp 1 :=
    congrArg (fun z : Space3 ↦ z.ofLp 1) ht₁
  have hc21 : (cyclic3EquilateralPos ⟨2⟩).ofLp 1 = (t₂ • v +ᵥ cyclic3EquilateralPos ⟨0⟩).ofLp 1 :=
    congrArg (fun z : Space3 ↦ z.ofLp 1) ht₂
  have hc22 : (cyclic3EquilateralPos ⟨2⟩).ofLp 2 = (t₂ • v +ᵥ cyclic3EquilateralPos ⟨0⟩).ofLp 2 :=
    congrArg (fun z : Space3 ↦ z.ofLp 2) ht₂
  simp only [cyclic3EquilateralPos, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
    PiLp.single_apply, smul_eq_mul, Fin.isValue, one_ne_zero, ↓reduceIte,
    show (2 : Fin 3) ≠ 0 by decide, add_zero] at hc11 hc21 hc22
  have hv1 : v.ofLp 1 ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hc11; norm_num at hc11
  have ht2_zero : t₂ = 0 := (mul_eq_zero.mp hc21.symm).resolve_right hv1
  rw [ht2_zero, zero_mul] at hc22
  norm_num at hc22

/-- Collinear three-center configuration on `Cyclic3 2 1 1` placing centers `0, 1, 2` at `0`,
`2 e₀`, and `e₀` along the first coordinate axis of `Space3`. -/
noncomputable def cyclic3CollinearPos (x : Cyclic3 2 1 1) : Space3 :=
  match x.val with
  | 0 => 0
  | 1 => (2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
  | 2 => EuclideanSpace.single 0 (1 : ℝ)

/-- `cyclic3CollinearPos` is a scaling solution on `Cyclic3 2 1 1`. -/
theorem isScalingSolution_cyclic3CollinearPos :
    IsScalingSolution cyclic3CollinearPos := by
  have he0_norm : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 0
  have hd01 : ‖cyclic3CollinearPos ⟨0⟩ - cyclic3CollinearPos ⟨1⟩‖ = 2 := by
    change ‖(0 : Space3) - (2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)‖ = 2
    rw [zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num), he0_norm, mul_one]
  have hd12 : ‖cyclic3CollinearPos ⟨1⟩ - cyclic3CollinearPos ⟨2⟩‖ = 1 := by
    change ‖(2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) - EuclideanSpace.single 0 (1 : ℝ)‖ = 1
    rw [show (2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) - EuclideanSpace.single 0 (1 : ℝ) =
      EuclideanSpace.single (0 : Fin 3) (1 : ℝ) by ext i; simp; split_ifs <;> norm_num, he0_norm]
  have hd20 : ‖cyclic3CollinearPos ⟨2⟩ - cyclic3CollinearPos ⟨0⟩‖ = 1 := by
    change ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ) - 0‖ = 1
    rw [sub_zero, he0_norm]
  rw [isScalingSolution_iff, isDenefSolution_iff_sum]
  refine ⟨fun a ↦ ?_, fun ⟨i⟩ ↦ ?_⟩
  · rcases a with ⟨⟨⟨_ | _ | _ | u, hu⟩⟩, ⟨⟨_ | _ | _ | v, hv⟩⟩, f⟩
    all_goals try omega
    all_goals try exact f.elim0
    all_goals
      intro heq
      have hnorm0 : ‖cyclic3CollinearPos ⟨⟨_, hu⟩⟩ - cyclic3CollinearPos ⟨⟨_, hv⟩⟩‖ = 0 := by
        rw [heq, sub_self, norm_zero]
    · exact absurd (hnorm0.symm.trans hd01) (by norm_num)
    · exact absurd (hnorm0.symm.trans hd12) (by norm_num)
    · exact absurd (hnorm0.symm.trans hd20) (by norm_num)
  · rw [sum_total_cyclic3, sum_total_cyclic3]
    fin_cases i <;> simp [hd01, hd12, hd20]

/-- On `Cyclic3 2 1 1`, the outgoing-arrow weak cut `cyclic3OutCut 2 1 1 0` saturates
`2 * I.card = 4 = Fintype.card (Total (Cyclic3 2 1 1))`. -/
theorem two_mul_card_cyclic3CollinearCut :
    2 * (cyclic3OutCut 2 1 1 0).card = 4 ∧
      Fintype.card (Total (Cyclic3 2 1 1)) = 4 := by
  rw [card_cyclic3OutCut_zero, card_total_cyclic3]
  exact ⟨rfl, rfl⟩

/-- The saturating weak cut `cyclic3OutCut 2 1 1 0` on `Cyclic3 2 1 1` is a cut, and
`cyclic3CollinearPos` has collinear center positions in `Space3`. -/
theorem collinear_cyclic3CollinearPos :
    IsCut (cyclic3OutCut 2 1 1 0) ∧ Collinear ℝ (Set.range cyclic3CollinearPos) := by
  have hsat : (cyclic3OutCut 2 1 1 0).card = (Finset.univ \ cyclic3OutCut 2 1 1 0).card := by
    have hcard := (Finset.card_sdiff_add_card_eq_card
      (Finset.subset_univ (cyclic3OutCut 2 1 1 0))).trans Finset.card_univ
    have h4 := two_mul_card_cyclic3CollinearCut
    omega
  exact ⟨isCut_of_isScalingSolution_of_card_eq_compl isScalingSolution_cyclic3CollinearPos
      (isWeakCut_cyclic3OutCut 2 1 1 0) hsat,
    collinear_of_isScalingSolution_of_card_eq_compl
      (isBiconnectedQuiver_cyclic3 (by decide) (by decide) (by decide))
      isScalingSolution_cyclic3CollinearPos (isWeakCut_cyclic3OutCut 2 1 1 0) hsat⟩

/-- Joint non-vacuity witness for Proposition 2.4 (`refscaling.tex`, line 1138,
`nonneg_sum_dsz_of_hamiltonianOrdering`): the 3-center cyclic skew-symmetric DSZ matrix `κ` on
`Fin 3` (`κ 0 1 = κ 1 2 = κ 2 0 = 1`) simultaneously satisfies skew-symmetry, admits an R-charge
and a scaling solution, and has a Hamiltonian cycle with cyclic ordering `idx`. -/
theorem nonvacuity_nonneg_sum_dsz_of_hamiltonianOrdering :
    ∃ (κ : Fin 3 → Fin 3 → ℤ)
      (w₀ : SimpleCycle (DSZCenter κ))
      (idx : DSZCenter κ ≃ Fin (Fintype.card (DSZCenter κ))),
      (∀ x y : Fin 3, κ x y = -κ y x) ∧
      (∃ R : Total (DSZCenter κ) → ℝ, IsRCharge R) ∧
      (∃ r : DSZCenter κ → Space3, IsScalingSolution r) ∧
      IsHamiltonianOrdering w₀ idx := by
  let κ : Fin 3 → Fin 3 → ℤ := fun i j ↦
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1
    else if (j = 0 ∧ i = 1) ∨ (j = 1 ∧ i = 2) ∨ (j = 2 ∧ i = 0) then -1 else 0
  have hskew : ∀ x y : Fin 3, κ x y = -κ y x := by decide
  let e0 : DSZCenter κ := ⟨0⟩
  let e1 : DSZCenter κ := ⟨1⟩
  let e2 : DSZCenter κ := ⟨2⟩
  have h01 : (0 : ℕ) < Int.toNat (κ e0.val e1.val) := by decide
  have h12 : (0 : ℕ) < Int.toNat (κ e1.val e2.val) := by decide
  have h20 : (0 : ℕ) < Int.toNat (κ e2.val e0.val) := by decide
  let a01 : e0 ⟶ e1 := (⟨0, h01⟩ : Fin (Int.toNat (κ e0.val e1.val)))
  let a12 : e1 ⟶ e2 := (⟨0, h12⟩ : Fin (Int.toNat (κ e1.val e2.val)))
  let a20 : e2 ⟶ e0 := (⟨0, h20⟩ : Fin (Int.toNat (κ e2.val e0.val)))
  let p : Path e0 e0 := (a01.toPath.comp a12.toPath).comp a20.toPath
  have hp_cyc : p.IsCycle := by
    refine ⟨by simp [p], ?_⟩
    rw [← map_left_toTotalList]
    have hlist : (p.toTotalList.map Total.left) = [e0, e1, e2] := by
      simp [p, Path.toTotalList_toPath]
    rw [hlist]
    decide
  let w₀ : SimpleCycle (DSZCenter κ) := SimpleCycle.ofPath p hp_cyc
  let idx : DSZCenter κ ≃ Fin (Fintype.card (DSZCenter κ)) :=
    (DSZCenter.equiv κ).trans (Fin.castOrderIso (by
      rw [Fintype.card_congr (DSZCenter.equiv κ), Fintype.card_fin])).toEquiv
  have hord : IsHamiltonianOrdering w₀ idx := by
    refine ⟨fun v ↦ ?_, fun a ha ↦ ?_⟩
    · rcases v with ⟨v⟩
      fin_cases v
      · exact ⟨⟨e0, e1, a01⟩, (SimpleCycle.mem_arrows_ofPath p hp_cyc _).mpr (by
          simp [p, Path.toTotalList_toPath]), rfl⟩
      · exact ⟨⟨e1, e2, a12⟩, (SimpleCycle.mem_arrows_ofPath p hp_cyc _).mpr (by
          simp [p, Path.toTotalList_toPath]), rfl⟩
      · exact ⟨⟨e2, e0, a20⟩, (SimpleCycle.mem_arrows_ofPath p hp_cyc _).mpr (by
          simp [p, Path.toTotalList_toPath]), rfl⟩
    · have hidx_val : ∀ v : Fin 3, (idx ⟨v⟩).val = v.val := fun _ ↦ rfl
      have hcard : Fintype.card (DSZCenter κ) = 3 :=
        (Fintype.card_congr (DSZCenter.equiv κ)).trans (Fintype.card_fin 3)
      have hmem : a ∈ p.toTotalList := (SimpleCycle.mem_arrows_ofPath p hp_cyc a).mp ha
      simp only [p, Path.toTotalList_comp, Path.toTotalList_toPath, List.mem_append,
        List.mem_singleton] at hmem
      rcases hmem with (rfl | rfl) | rfl
      · change (idx e1).val = ((idx e0).val + 1) % Fintype.card (DSZCenter κ)
        rw [hidx_val 1, hidx_val 0, hcard]; decide
      · change (idx e2).val = ((idx e1).val + 1) % Fintype.card (DSZCenter κ)
        rw [hidx_val 2, hidx_val 1, hcard]; decide
      · change (idx e0).val = ((idx e2).val + 1) % Fintype.card (DSZCenter κ)
        rw [hidx_val 0, hidx_val 2, hcard]; decide
  have huniv : (Finset.univ : Finset (Total (DSZCenter κ))) =
      {⟨e0, e1, a01⟩, ⟨e1, e2, a12⟩, ⟨e2, e0, a20⟩} := by
    ext ⟨⟨x⟩, ⟨y⟩, a⟩
    change Fin (Int.toNat (κ x y)) at a
    rcases a with ⟨k, hk⟩
    fin_cases x <;> fin_cases y
    all_goals simp [κ] at hk
    all_goals first
      | omega
      | (have hk0 : k = 0 := by omega
         subst hk0
         simp [e0, e1, e2, a01, a12, a20])
  have hne01 : (⟨e0, e1, a01⟩ : Total (DSZCenter κ)) ≠ ⟨e1, e2, a12⟩ := by
    intro h; have := congrArg Total.left h; simp [e0, e1] at this
  have hne02 : (⟨e0, e1, a01⟩ : Total (DSZCenter κ)) ≠ ⟨e2, e0, a20⟩ := by
    intro h; have := congrArg Total.left h; simp [e0, e2] at this
  have hne12 : (⟨e1, e2, a12⟩ : Total (DSZCenter κ)) ≠ ⟨e2, e0, a20⟩ := by
    intro h; have := congrArg Total.left h; simp [e1, e2] at this
  let R : Total (DSZCenter κ) → ℝ := fun _ ↦ 2 / 3
  have hR : IsRCharge R := fun w ↦ by
    rw [cycleCharge_def]
    have hcard3 : w.arrows.card = 3 := by
      have hcard_univ : (Finset.univ : Finset (Total (DSZCenter κ))).card = 3 := by
        rw [huniv, Finset.card_insert_of_notMem (by simp [hne01, hne02]),
          Finset.card_insert_of_notMem (by simp [hne12]), Finset.card_singleton]
      have hle : w.arrows.card ≤ 3 := (Finset.card_le_univ w.arrows).trans_eq hcard_univ
      have hge : 3 ≤ w.arrows.card := (DSZCenter.isAntisymmetricQuiver hskew).three_le_card_arrows w
      omega
    rw [Finset.sum_const, hcard3, nsmul_eq_mul]
    norm_num
  let r : DSZCenter κ → Space3 := fun x ↦ EuclideanSpace.single x.val (1 : ℝ)
  have hr : IsScalingSolution r := by
    rw [isScalingSolution_iff, isDenefSolution_iff_sum]
    have hsep : IsSeparatedOnArrows r := by
      refine Function.Injective.isSeparatedOnArrows (fun x y hxy ↦ DSZCenter.ext ?_)
        (DSZCenter.isLoopless hskew)
      by_contra hne
      have hd := norm_single_sub_single_eq x.val y.val hne
      change ‖r x - r y‖ = √2 at hd
      rw [hxy, sub_self, norm_zero] at hd
      linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
    refine ⟨hsep, fun ⟨i⟩ ↦ ?_⟩
    have hsum_fn (f : Total (DSZCenter κ) → ℝ) :
        (∑ a : Total (DSZCenter κ), f a) =
          f ⟨e0, e1, a01⟩ + f ⟨e1, e2, a12⟩ + f ⟨e2, e0, a20⟩ := by
      rw [huniv, Finset.sum_insert (by simp [hne01, hne02]),
        Finset.sum_insert (by simp [hne12]), Finset.sum_singleton]
      ring
    rw [hsum_fn, hsum_fn]
    have hd01 : ‖r e0 - r e1‖ = √2 := norm_single_sub_single_eq 0 1 (by decide)
    have hd12 : ‖r e1 - r e2‖ = √2 := norm_single_sub_single_eq 1 2 (by decide)
    have hd20 : ‖r e2 - r e0‖ = √2 := norm_single_sub_single_eq 2 0 (by decide)
    have he01 : e0 ≠ e1 := by decide
    have he12 : e1 ≠ e2 := by decide
    have he20 : e2 ≠ e0 := by decide
    fin_cases i
    · have h0 : (⟨⟨0, by decide⟩⟩ : DSZCenter κ) = e0 := rfl
      rw [h0]
      simp [he20, he01.symm, hd01, hd20]
    · have h1 : (⟨⟨1, by decide⟩⟩ : DSZCenter κ) = e1 := rfl
      rw [h1]
      simp [he01, he12.symm, hd01, hd12]
    · have h2 : (⟨⟨2, by decide⟩⟩ : DSZCenter κ) = e2 := rfl
      rw [h2]
      simp [he12, he20.symm, hd12, hd20]
  exact ⟨κ, w₀, idx, hskew, ⟨R, hR⟩, ⟨r, hr⟩, hord⟩

end ThreeCenterQuiver

end Papers.arxiv_2110_06652
