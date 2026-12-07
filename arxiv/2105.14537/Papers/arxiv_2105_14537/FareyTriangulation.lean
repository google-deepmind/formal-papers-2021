module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shai Haran,
"Meditations on the Farey Fractal", arXiv:2105.14537 (v2),
https://arxiv.org/abs/2105.14537. Original paper copyright (c) 2021 Shai Haran,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied.
See Papers/arxiv_2105_14537/README.md for full attribution. -/

public import Papers.arxiv_2105_14537.FareyTree

import Mathlib.Tactic

/-!
# First-Quadrant Farey Triangulation

Formalization of the first-quadrant triangulation ((2.8)) of Section 2 of Shai Haran,
*Meditations on the Farey Fractal* (`arXiv:2105.14537v2`).

## Main declarations

- `Papers.arxiv_2105_14537.disjoint_interior_baseTriangle_triangle`: interior disjointness between
  $\Delta_0$ and every $\Delta_v$ ($v \in \underline{\mathbb{Q}}^+$).
- `Papers.arxiv_2105_14537.pairwise_disjoint_interior_triangle`: pairwise interior disjointness of
  $\Delta_{v_1}$ and $\Delta_{v_2}$ for distinct $v_1 \ne v_2 \in \underline{\mathbb{Q}}^+$.
- `Papers.arxiv_2105_14537.firstQuadrant_sdiff_rays_eq_iUnion`: covering of the first quadrant
  minus open Farey rays $t \cdot v$ ($t > 1$, $v \in \mathcal{G}_0$) by $\Delta_0 \cup \bigcup_{v
  \in \underline{\mathbb{Q}}^+} \Delta_v$.

## Source correspondence

- Equation (2.8): `Papers.arxiv_2105_14537.firstQuadrant_sdiff_rays_eq_iUnion`,
  `Papers.arxiv_2105_14537.disjoint_interior_baseTriangle_triangle`,
  `Papers.arxiv_2105_14537.pairwise_disjoint_interior_triangle`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_14537

private def triEdgeLinearMap (u w : FareyVertex) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  LinearMap.prod
    ((u.x : ℝ) • LinearMap.fst ℝ ℝ ℝ + (w.x : ℝ) • LinearMap.snd ℝ ℝ ℝ)
    ((u.y : ℝ) • LinearMap.fst ℝ ℝ ℝ + (w.y : ℝ) • LinearMap.snd ℝ ℝ ℝ)

private lemma triEdgeLinearMap_apply (u w : FareyVertex) (t : ℝ × ℝ) :
    triEdgeLinearMap u w t = (t.1 * u.x + t.2 * w.x, t.1 * u.y + t.2 * w.y) := by
  simp [triEdgeLinearMap, mul_comm]

private lemma det_triEdgeLinearMap (u w : FareyVertex) :
    LinearMap.det (triEdgeLinearMap u w) = (u.det w : ℝ) := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, triEdgeLinearMap_apply, FareyVertex.det_def]; ring

private def triUnitUpperTriangle : Set (ℝ × ℝ) :=
  {t ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 | 1 ≤ t.1 + t.2}

private lemma fareyEdgeTriangle_eq_triImage (u w : FareyVertex) :
    fareyEdgeTriangle u w = triEdgeLinearMap u w '' triUnitUpperTriangle := by
  ext p; simp only [fareyEdgeTriangle_def, triUnitUpperTriangle, Set.mem_ofPred_eq, Set.mem_image,
    Prod.exists, Set.mem_prod, triEdgeLinearMap_apply]; tauto

/-! ### Part 4: First-Quadrant Triangulation and Commuting Involutions -/

private noncomputable def edgeContinuousLinearEquiv {u w : FareyVertex} (h : IsFareyEdge u w) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  ((triEdgeLinearMap u w).equivOfDetNeZero (by
    rw [det_triEdgeLinearMap, (isFareyEdge_def u w).mp h]; norm_num)).toContinuousLinearEquiv

private lemma edgeContinuousLinearEquiv_apply {u w : FareyVertex} (h : IsFareyEdge u w)
    (t : ℝ × ℝ) : edgeContinuousLinearEquiv h t = triEdgeLinearMap u w t := by
  simp [edgeContinuousLinearEquiv, LinearMap.equivOfDetNeZero]

private lemma not_mem_interior_of_coord_eq {S : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hdist : ∀ ε > 0, ∃ r : ℝ × ℝ, dist r p < ε ∧ r ∉ S) : p ∉ interior S := by
  intro hp
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp
    (Filter.mem_of_superset (isOpen_interior.mem_nhds hp) interior_subset)
  obtain ⟨r, hr, hn⟩ := hdist ε hε
  exact hn (hb hr)

private lemma interior_triUnitUpperTriangle :
    interior triUnitUpperTriangle =
      {t : ℝ × ℝ | 0 < t.1 ∧ t.1 < 1 ∧ 0 < t.2 ∧ t.2 < 1 ∧ 1 < t.1 + t.2} := by
  let U : Set (ℝ × ℝ) := {t | 0 < t.1 ∧ t.1 < 1 ∧ 0 < t.2 ∧ t.2 < 1 ∧ 1 < t.1 + t.2}
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_fst).inter <|
    (isOpen_lt continuous_fst continuous_const).inter <|
    (isOpen_lt continuous_const continuous_snd).inter <|
    (isOpen_lt continuous_snd continuous_const).inter
      (isOpen_lt continuous_const (continuous_fst.add continuous_snd))
  refine Set.Subset.antisymm (fun t ht ↦ ?_)
    (interior_maximal (fun t ht ↦
      ⟨⟨⟨ht.1.le, ht.2.1.le⟩, ⟨ht.2.2.1.le, ht.2.2.2.1.le⟩⟩, ht.2.2.2.2.le⟩) hU)
  have hm := interior_subset ht
  have hx : t.1 < 1 := by
    by_contra hge
    refine not_mem_interior_of_coord_eq (S := triUnitUpperTriangle) (fun ε hε ↦
      ⟨(t.1 + ε / 2, t.2), by simp [Prod.dist_eq, abs_of_pos hε]; linarith,
        fun h ↦ by linarith [h.1.1.2, le_antisymm hm.1.1.2 (not_lt.mp hge)]⟩) ht
  have hy : t.2 < 1 := by
    by_contra hge
    refine not_mem_interior_of_coord_eq (S := triUnitUpperTriangle) (fun ε hε ↦
      ⟨(t.1, t.2 + ε / 2), by simp [Prod.dist_eq, abs_of_pos hε]; linarith,
        fun h ↦ by linarith [h.1.2.2, le_antisymm hm.1.2.2 (not_lt.mp hge)]⟩) ht
  have hs : 1 < t.1 + t.2 := by
    by_contra hle
    refine not_mem_interior_of_coord_eq (S := triUnitUpperTriangle) (fun ε hε ↦
      ⟨(t.1 - ε / 2, t.2 - ε / 2), by simp [Prod.dist_eq, abs_of_pos hε]; linarith,
        fun h ↦ by linarith [h.2, le_antisymm (not_lt.mp hle) hm.2]⟩) ht
  exact ⟨by linarith, hx, by linarith, hy, hs⟩

private lemma interior_baseTriangle :
    interior baseTriangle =
      {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧ p.2 < 1 ∧ p.1 + p.2 < 1} := by
  let U : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧ p.2 < 1 ∧ p.1 + p.2 < 1}
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_fst).inter <|
    (isOpen_lt continuous_fst continuous_const).inter <|
    (isOpen_lt continuous_const continuous_snd).inter <|
    (isOpen_lt continuous_snd continuous_const).inter
      (isOpen_lt (continuous_fst.add continuous_snd) continuous_const)
  refine Set.Subset.antisymm (fun p hp ↦ ?_)
    (interior_maximal (fun p hp ↦
      ⟨⟨hp.1.le, hp.2.1.le⟩, ⟨hp.2.2.1.le, hp.2.2.2.1.le⟩, hp.2.2.2.2.le⟩) hU)
  have hm := interior_subset hp
  have hx : 0 < p.1 := by
    by_contra hle
    refine not_mem_interior_of_coord_eq (S := baseTriangle) (fun ε hε ↦
      ⟨(p.1 - ε / 2, p.2), by simp [Prod.dist_eq, abs_of_pos hε]; linarith,
        fun h ↦ by linarith [h.1.1, le_antisymm (not_lt.mp hle) hm.1.1]⟩) hp
  have hy : 0 < p.2 := by
    by_contra hle
    refine not_mem_interior_of_coord_eq (S := baseTriangle) (fun ε hε ↦
      ⟨(p.1, p.2 - ε / 2), by simp [Prod.dist_eq, abs_of_pos hε]; linarith,
        fun h ↦ by linarith [h.2.1.1, le_antisymm (not_lt.mp hle) hm.2.1.1]⟩) hp
  have hs : p.1 + p.2 < 1 := by
    by_contra hge
    refine not_mem_interior_of_coord_eq (S := baseTriangle) (fun ε hε ↦
      ⟨(p.1 + ε / 2, p.2 + ε / 2), by simp [Prod.dist_eq, abs_of_pos hε]; linarith,
        fun h ↦ by linarith [h.2.2, le_antisymm hm.2.2 (not_lt.mp hge)]⟩) hp
  exact ⟨hx, by linarith, hy, by linarith, hs⟩

private lemma mem_interior_fareyEdgeTriangle_iff {u w : FareyVertex} (h : IsFareyEdge u w)
    {p : ℝ × ℝ} :
    p ∈ interior (fareyEdgeTriangle u w) ↔
      ∃ t₁ t₂ : ℝ, 0 < t₁ ∧ t₁ < 1 ∧ 0 < t₂ ∧ t₂ < 1 ∧ 1 < t₁ + t₂ ∧
        p = (t₁ * u.x + t₂ * w.x, t₁ * u.y + t₂ * w.y) := by
  have himg : fareyEdgeTriangle u w =
      (edgeContinuousLinearEquiv h).toHomeomorph '' triUnitUpperTriangle := by
    rw [fareyEdgeTriangle_eq_triImage]; ext q; simp [edgeContinuousLinearEquiv_apply]
  have hint : interior (fareyEdgeTriangle u w) =
      edgeContinuousLinearEquiv h '' interior triUnitUpperTriangle := by
    rw [himg, ← Homeomorph.image_interior]; rfl
  rw [hint, Set.mem_image]
  simp only [interior_triUnitUpperTriangle, Set.mem_ofPred_eq, edgeContinuousLinearEquiv_apply,
    triEdgeLinearMap_apply, Prod.exists]
  constructor
  · rintro ⟨a, b, h1, h2⟩
    exact ⟨a, b, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2, h2.symm⟩
  · rintro ⟨a, b, h1, h2, h3, h4, h5, rfl⟩
    exact ⟨a, b, ⟨h1, h2, h3, h4, h5⟩, rfl⟩

/-- Disjointness of the interior of $\Delta_0$ and the interior of $\Delta_v$ for every
$v \in \underline{\mathbb{Q}}^+$. -/
theorem disjoint_interior_baseTriangle_triangle (v : PosRatPair) :
    Disjoint (interior baseTriangle) (interior v.triangle) := by
  rw [Set.disjoint_iff]; intro p ⟨hp0, hpv⟩
  rw [interior_baseTriangle] at hp0
  rw [PosRatPair.triangle_def, mem_interior_fareyEdgeTriangle_iff v.isFareyEdge_lower_upper] at hpv
  rcases hpv with ⟨t₁, t₂, ht₁0, -, ht₂0, -, hsum, rfl⟩
  have h1 : (1 : ℝ) ≤ (v.lowerVertex.x : ℝ) + v.lowerVertex.y := by
    exact_mod_cast v.lowerVertex.one_le_l1Norm
  have h2 : (1 : ℝ) ≤ (v.upperVertex.x : ℝ) + v.upperVertex.y := by
    exact_mod_cast v.upperVertex.one_le_l1Norm
  dsimp at hp0; nlinarith

private lemma interior_disjoint_of_edge_disjoint {u₁ w₁ u₂ w₂ : FareyVertex}
    (h₁ : IsFareyEdge u₁ w₁) (h₂ : IsFareyEdge u₂ w₂) (hdisj : w₁ ≤ u₂ ∨ w₂ ≤ u₁) :
    Disjoint (interior (fareyEdgeTriangle u₁ w₁)) (interior (fareyEdgeTriangle u₂ w₂)) := by
  rw [Set.disjoint_iff]; intro p ⟨hp₁, hp₂⟩
  rw [mem_interior_fareyEdgeTriangle_iff h₁] at hp₁
  rw [mem_interior_fareyEdgeTriangle_iff h₂] at hp₂
  rcases hp₁ with ⟨a₁, b₁, ha₁, -, hb₁, -, -, rfl⟩
  rcases hp₂ with ⟨a₂, b₂, ha₂, -, hb₂, -, -, heq⟩
  obtain ⟨hx, hy⟩ := Prod.mk.inj heq
  have aux : ∀ {u₁ w₁ u₂ w₂ : FareyVertex} {a₁ b₁ a₂ b₂ : ℝ}, IsFareyEdge u₁ w₁ →
      IsFareyEdge u₂ w₂ → w₁ ≤ u₂ → 0 < a₁ → 0 < b₁ → 0 < a₂ → 0 < b₂ →
      a₁ * u₁.x + b₁ * w₁.x = a₂ * u₂.x + b₂ * w₂.x →
      a₁ * u₁.y + b₁ * w₁.y = a₂ * u₂.y + b₂ * w₂.y → False := by
    intro u₁ w₁ u₂ w₂ a₁ b₁ a₂ b₂ h₁ h₂ h12 ha₁ hb₁ ha₂ hb₂ hx hy
    have h0 : (a₁ * u₁.x + b₁ * w₁.x) * (a₂ * u₂.y + b₂ * w₂.y) -
        (a₁ * u₁.y + b₁ * w₁.y) * (a₂ * u₂.x + b₂ * w₂.x) = 0 := by rw [hx, hy]; ring
    have d1 : (0 : ℝ) ≤ u₁.x * u₂.y - u₁.y * u₂.x := by
      have : (u₁.y : ℝ) * u₂.x ≤ u₁.x * u₂.y := by
        exact_mod_cast FareyVertex.le_iff.mp (h₁.lt.le.trans h12)
      linarith
    have d2 : (0 : ℝ) < u₁.x * w₂.y - u₁.y * w₂.x := by
      have hZ : (0 : ℤ) < (u₁.x : ℤ) * w₂.y - (u₁.y : ℤ) * w₂.x :=
        FareyVertex.lt_iff_det_pos.mp (h₁.lt.trans (h12.trans_lt h₂.lt))
      exact_mod_cast hZ
    have d3 : (0 : ℝ) ≤ w₁.x * u₂.y - w₁.y * u₂.x := by
      have : (w₁.y : ℝ) * u₂.x ≤ w₁.x * u₂.y := by exact_mod_cast FareyVertex.le_iff.mp h12
      linarith
    have d4 : (0 : ℝ) ≤ w₁.x * w₂.y - w₁.y * w₂.x := by
      have : (w₁.y : ℝ) * w₂.x ≤ w₁.x * w₂.y := by
        exact_mod_cast FareyVertex.le_iff.mp (h12.trans h₂.lt.le)
      linarith
    have t1 : 0 ≤ a₁ * a₂ * ((u₁.x : ℝ) * u₂.y - u₁.y * u₂.x) := by positivity
    have t2 : 0 < a₁ * b₂ * ((u₁.x : ℝ) * w₂.y - u₁.y * w₂.x) := by positivity
    have t3 : 0 ≤ b₁ * a₂ * ((w₁.x : ℝ) * u₂.y - w₁.y * u₂.x) := by positivity
    have t4 : 0 ≤ b₁ * b₂ * ((w₁.x : ℝ) * w₂.y - w₁.y * w₂.x) := by positivity
    linarith
  rcases hdisj with h12 | h21
  · exact aux h₁ h₂ h12 ha₁ hb₁ ha₂ hb₂ hx hy
  · exact aux h₂ h₁ h21 ha₂ hb₂ ha₁ hb₁ hx.symm hy.symm

private lemma interior_disjoint_of_sub_edge {u₁ w₁ u₂ w₂ : FareyVertex}
    (h₁ : IsFareyEdge u₁ w₁) (h₂ : IsFareyEdge u₂ w₂)
    (hsub : u₁ ≤ u₂ ∧ w₂ ≤ w₁ ∧ (u₁ < u₂ ∨ w₂ < w₁)) :
    Disjoint (interior (fareyEdgeTriangle u₁ w₁)) (interior (fareyEdgeTriangle u₂ w₂)) := by
  rw [Set.disjoint_iff]; intro p ⟨hp₁, hp₂⟩
  rw [mem_interior_fareyEdgeTriangle_iff h₁] at hp₁
  rw [mem_interior_fareyEdgeTriangle_iff h₂] at hp₂
  rcases hp₁ with ⟨a₁, b₁, ha₁0, ha₁1, hb₁0, hb₁1, -, rfl⟩
  rcases hp₂ with ⟨a₂, b₂, ha₂0, -, hb₂0, -, hsum2, heq⟩
  obtain ⟨hx, hy⟩ := Prod.mk.inj heq
  have hdet1 : (u₁.x : ℝ) * w₁.y - (u₁.y : ℝ) * w₁.x = 1 := by exact_mod_cast isFareyEdge_iff.mp h₁
  have hxu2 : (0 : ℝ) ≤ u₂.x * w₁.y - u₂.y * w₁.x := by
    have : (u₂.y : ℝ) * w₁.x ≤ u₂.x * w₁.y := by
      exact_mod_cast FareyVertex.le_iff.mp (h₂.lt.le.trans hsub.2.1)
    linarith
  have hyu2 : (0 : ℝ) ≤ u₁.x * u₂.y - u₁.y * u₂.x := by
    have : (u₁.y : ℝ) * u₂.x ≤ u₁.x * u₂.y := by exact_mod_cast FareyVertex.le_iff.mp hsub.1
    linarith
  have hxw2 : (0 : ℝ) ≤ w₂.x * w₁.y - w₂.y * w₁.x := by
    have : (w₂.y : ℝ) * w₁.x ≤ w₂.x * w₁.y := by exact_mod_cast FareyVertex.le_iff.mp hsub.2.1
    linarith
  have hyw2 : (0 : ℝ) ≤ u₁.x * w₂.y - u₁.y * w₂.x := by
    have : (u₁.y : ℝ) * w₂.x ≤ u₁.x * w₂.y := by
      exact_mod_cast FareyVertex.le_iff.mp (hsub.1.trans h₂.lt.le)
    linarith
  have ha1_eq : a₁ = a₂ * ((u₂.x : ℝ) * w₁.y - u₂.y * w₁.x) +
      b₂ * ((w₂.x : ℝ) * w₁.y - w₂.y * w₁.x) := by
    linear_combination (w₁.y : ℝ) * hx - (w₁.x : ℝ) * hy - a₁ * hdet1
  have hb1_eq : b₁ = a₂ * ((u₁.x : ℝ) * u₂.y - u₁.y * u₂.x) +
      b₂ * ((u₁.x : ℝ) * w₂.y - u₁.y * w₂.x) := by
    linear_combination (u₁.x : ℝ) * hy - (u₁.y : ℝ) * hx - b₁ * hdet1
  rcases hsub.2.2 with hlt | hlt
  · have hyu2_1 : (1 : ℝ) ≤ u₁.x * u₂.y - u₁.y * u₂.x := by
      have hZ : (1 : ℤ) ≤ (u₁.x : ℤ) * u₂.y - (u₁.y : ℤ) * u₂.x :=
        FareyVertex.lt_iff_det_pos.mp hlt
      exact_mod_cast hZ
    have hyw2_1 : (1 : ℝ) ≤ u₁.x * w₂.y - u₁.y * w₂.x := by
      have hZ : (1 : ℤ) ≤ (u₁.x : ℤ) * w₂.y - (u₁.y : ℤ) * w₂.x :=
        FareyVertex.lt_iff_det_pos.mp (hlt.trans h₂.lt)
      exact_mod_cast hZ
    nlinarith
  · have hxw2_1 : (1 : ℝ) ≤ w₂.x * w₁.y - w₂.y * w₁.x := by
      have hZ : (1 : ℤ) ≤ (w₂.x : ℤ) * w₁.y - (w₂.y : ℤ) * w₁.x :=
        FareyVertex.lt_iff_det_pos.mp hlt
      exact_mod_cast hZ
    have hxu2_1 : (1 : ℝ) ≤ u₂.x * w₁.y - u₂.y * w₁.x := by
      have hZ : (1 : ℤ) ≤ (u₂.x : ℤ) * w₁.y - (u₂.y : ℤ) * w₁.x :=
        FareyVertex.lt_iff_det_pos.mp (h₂.lt.trans hlt)
      exact_mod_cast hZ
    nlinarith

private lemma isFareyEdge_rel_dichotomy {u₁ w₁ u₂ w₂ : FareyVertex}
    (h₁ : IsFareyEdge u₁ w₁) (h₂ : IsFareyEdge u₂ w₂) :
    w₁ ≤ u₂ ∨ w₂ ≤ u₁ ∨ (u₁ ≤ u₂ ∧ w₂ ≤ w₁) ∨ (u₂ ≤ u₁ ∧ w₁ ≤ w₂) := by
  by_contra hnot; push Not at hnot; rcases hnot with ⟨hu₂w₁, hu₁w₂, hsub1, hsub2⟩
  have hcross : ∀ {a b c d : FareyVertex}, IsFareyEdge a b → IsFareyEdge c d →
      a < c → c < b → b < d → False := by
    intro a b c d hab hcd hac hcb hbd
    obtain ⟨m, n, hm, hn, hx, hy⟩ := hab.exists_pos_linear_combination_of_between hac hcb
    have hc : c.det d = 1 := isFareyEdge_iff.mp hcd
    have hd1 : 0 < a.det d := FareyVertex.lt_iff_det_pos.mp (hac.trans hcd.lt)
    have hd2 : 0 < b.det d := FareyVertex.lt_iff_det_pos.mp hbd
    have heq : c.det d = (m : ℤ) * a.det d + (n : ℤ) * b.det d := by
      simp only [FareyVertex.det_def, hx, hy]; push_cast; ring
    have hm1 : (1 : ℤ) ≤ m := by exact_mod_cast hm
    have hn1 : (1 : ℤ) ≤ n := by exact_mod_cast hn
    nlinarith
  rcases lt_or_ge u₁ u₂ with h12 | h21
  · exact hcross h₁ h₂ h12 hu₂w₁ (hsub1 h12.le)
  · rcases eq_or_lt_of_le h21 with rfl | h21'
    · rcases le_total w₁ w₂ with h1w | h2w
      · exact h1w.not_gt (hsub2 le_rfl)
      · exact h2w.not_gt (hsub1 le_rfl)
    · exact hcross h₂ h₁ h21' hu₁w₂ (hsub2 h21'.le)

/-- For distinct $v_1 \ne v_2 \in \underline{\mathbb{Q}}^+$, their triangle interiors are
disjoint. -/
theorem pairwise_disjoint_interior_triangle :
    Pairwise (fun v₁ v₂ : PosRatPair ↦ Disjoint (interior v₁.triangle) (interior v₂.triangle)) := by
  intro v₁ v₂ hne; have h₁ := v₁.isFareyEdge_lower_upper; have h₂ := v₂.isFareyEdge_lower_upper
  have hne_pair : ¬ (v₁.lowerVertex = v₂.lowerVertex ∧ v₁.upperVertex = v₂.upperVertex) := by
    rintro ⟨hl, hu⟩; apply hne
    rw [← v₁.mediant_isFareyEdge_lower_upper, ← v₂.mediant_isFareyEdge_lower_upper]
    ext <;> simp [hl, hu]
  rcases isFareyEdge_rel_dichotomy h₁ h₂ with h12 | h21 | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact interior_disjoint_of_edge_disjoint h₁ h₂ (Or.inl h12)
  · exact interior_disjoint_of_edge_disjoint h₁ h₂ (Or.inr h21)
  · rcases eq_or_lt_of_le h1 with hl | hl
    · rcases eq_or_lt_of_le h2 with hu | hu
      · exact (hne_pair ⟨hl, hu.symm⟩).elim
      · exact interior_disjoint_of_sub_edge h₁ h₂ ⟨h1, h2, Or.inr hu⟩
    · exact interior_disjoint_of_sub_edge h₁ h₂ ⟨h1, h2, Or.inl hl⟩
  · rcases eq_or_lt_of_le h1 with hl | hl
    · rcases eq_or_lt_of_le h2 with hu | hu
      · exact (hne_pair ⟨hl.symm, hu⟩).elim
      · exact (interior_disjoint_of_sub_edge h₂ h₁ ⟨h1, h2, Or.inr hu⟩).symm
    · exact (interior_disjoint_of_sub_edge h₂ h₁ ⟨h1, h2, Or.inl hl⟩).symm

private lemma gMinus_pow_mul_zero_infty (m : ℕ) (g : SL2Nat) :
    FareyVertex.zero.act (gMinus ^ m * g) = FareyVertex.zero.act g ∧
      ((FareyVertex.infty.act (gMinus ^ m * g)).x : ℝ) =
        m * (FareyVertex.zero.act g).x + (FareyVertex.infty.act g).x ∧
      ((FareyVertex.infty.act (gMinus ^ m * g)).y : ℝ) =
        m * (FareyVertex.zero.act g).y + (FareyVertex.infty.act g).y := by
  have hpow : ∀ n : ℕ, (gMinus ^ n).1.1 0 0 = 1 ∧ (gMinus ^ n).1.1 0 1 = 0 ∧
      (gMinus ^ n).1.1 1 0 = (n : ℤ) ∧ (gMinus ^ n).1.1 1 1 = 1 := fun n ↦ by
    induction n with
    | zero => simp [pow_zero]
    | succ n ih =>
      rw [pow_succ]; simp only [SL2Nat.coe_mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
        gMinus_00, gMinus_01, gMinus_10, gMinus_11, ih.1, ih.2.1, ih.2.2.1, ih.2.2.2]
      refine ⟨by ring, by ring, by push_cast; ring, by ring⟩
  have h00 := (hpow m).1; have h01 := (hpow m).2.1
  have h10 := (hpow m).2.2.1; have h11 := (hpow m).2.2.2
  refine ⟨?_, ?_, ?_⟩
  · ext <;> apply Int.ofNat_inj.mp
    · simp only [FareyVertex.act_x, FareyVertex.zero_x, FareyVertex.zero_y, Nat.cast_one,
        Nat.cast_zero, one_mul, zero_mul, add_zero, SL2Nat.coe_mul_apply, Matrix.mul_apply,
        Fin.sum_univ_two, h00, h01]
    · simp only [FareyVertex.act_y, FareyVertex.zero_x, FareyVertex.zero_y, Nat.cast_one,
        Nat.cast_zero, one_mul, zero_mul, add_zero, SL2Nat.coe_mul_apply, Matrix.mul_apply,
        Fin.sum_univ_two, h00, h01]
  · have hz : ((FareyVertex.infty.act (gMinus ^ m * g)).x : ℤ) =
        (m : ℤ) * (FareyVertex.zero.act g).x + (FareyVertex.infty.act g).x := by
      simp only [FareyVertex.act_x, FareyVertex.infty_x, FareyVertex.infty_y, FareyVertex.zero_x,
        FareyVertex.zero_y, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, zero_add,
        SL2Nat.coe_mul_apply, Matrix.mul_apply, Fin.sum_univ_two, h10, h11]; ring
    exact_mod_cast hz
  · have hz : ((FareyVertex.infty.act (gMinus ^ m * g)).y : ℤ) =
        (m : ℤ) * (FareyVertex.zero.act g).y + (FareyVertex.infty.act g).y := by
      simp only [FareyVertex.act_y, FareyVertex.infty_x, FareyVertex.infty_y, FareyVertex.zero_x,
        FareyVertex.zero_y, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, zero_add,
        SL2Nat.coe_mul_apply, Matrix.mul_apply, Fin.sum_univ_two, h10, h11]; ring
    exact_mod_cast hz

private lemma gPlus_pow_mul_zero_infty (m : ℕ) (g : SL2Nat) :
    FareyVertex.infty.act (gPlus ^ m * g) = FareyVertex.infty.act g ∧
      ((FareyVertex.zero.act (gPlus ^ m * g)).x : ℝ) =
        (FareyVertex.zero.act g).x + m * (FareyVertex.infty.act g).x ∧
      ((FareyVertex.zero.act (gPlus ^ m * g)).y : ℝ) =
        (FareyVertex.zero.act g).y + m * (FareyVertex.infty.act g).y := by
  have hpow : ∀ n : ℕ, (gPlus ^ n).1.1 0 0 = 1 ∧ (gPlus ^ n).1.1 0 1 = (n : ℤ) ∧
      (gPlus ^ n).1.1 1 0 = 0 ∧ (gPlus ^ n).1.1 1 1 = 1 := fun n ↦ by
    induction n with
    | zero => simp [pow_zero]
    | succ n ih =>
      rw [pow_succ]; simp only [SL2Nat.coe_mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
        gPlus_00, gPlus_01, gPlus_10, gPlus_11, ih.1, ih.2.1, ih.2.2.1, ih.2.2.2]
      refine ⟨by ring, by push_cast; ring, by ring, by ring⟩
  have h00 := (hpow m).1; have h01 := (hpow m).2.1
  have h10 := (hpow m).2.2.1; have h11 := (hpow m).2.2.2
  refine ⟨?_, ?_, ?_⟩
  · ext <;> apply Int.ofNat_inj.mp
    · simp only [FareyVertex.act_x, FareyVertex.infty_x, FareyVertex.infty_y, Nat.cast_zero,
        Nat.cast_one, zero_mul, one_mul, zero_add, SL2Nat.coe_mul_apply, Matrix.mul_apply,
        Fin.sum_univ_two, h10, h11]
    · simp only [FareyVertex.act_y, FareyVertex.infty_x, FareyVertex.infty_y, Nat.cast_zero,
        Nat.cast_one, zero_mul, one_mul, zero_add, SL2Nat.coe_mul_apply, Matrix.mul_apply,
        Fin.sum_univ_two, h10, h11]
  · have hz : ((FareyVertex.zero.act (gPlus ^ m * g)).x : ℤ) =
        (FareyVertex.zero.act g).x + (m : ℤ) * (FareyVertex.infty.act g).x := by
      simp only [FareyVertex.act_x, FareyVertex.infty_x, FareyVertex.infty_y, FareyVertex.zero_x,
        FareyVertex.zero_y, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, add_zero,
        SL2Nat.coe_mul_apply, Matrix.mul_apply, Fin.sum_univ_two, h00, h01]; ring
    exact_mod_cast hz
  · have hz : ((FareyVertex.zero.act (gPlus ^ m * g)).y : ℤ) =
        (FareyVertex.zero.act g).y + (m : ℤ) * (FareyVertex.infty.act g).y := by
      simp only [FareyVertex.act_y, FareyVertex.infty_x, FareyVertex.infty_y, FareyVertex.zero_x,
        FareyVertex.zero_y, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, add_zero,
        SL2Nat.coe_mul_apply, Matrix.mul_apply, Fin.sum_univ_two, h00, h01]; ring
    exact_mod_cast hz

private lemma triangle_cover_step {px py : ℝ}
    (hnoray : ¬ ∃ t > (1 : ℝ), ∃ v : FareyVertex, (px, py) = (t * v.x, t * v.y)) :
    ∀ n : ℕ, ∀ g : SL2Nat, ∀ t₁ t₂ : ℝ,
      0 ≤ t₁ → 0 ≤ t₂ → 1 < t₁ + t₂ → Nat.floor (t₁ + t₂) ≤ n →
      px = t₁ * (FareyVertex.zero.act g).x + t₂ * (FareyVertex.infty.act g).x →
      py = t₁ * (FareyVertex.zero.act g).y + t₂ * (FareyVertex.infty.act g).y →
      ∃ v : PosRatPair, (px, py) ∈ v.triangle := by
  intro n; induction n with
  | zero =>
    intro g t₁ t₂ _ _ hsum hfl; exfalso
    have := Nat.floor_eq_zero.mp (Nat.le_zero.mp hfl); linarith
  | succ n ih =>
    intro g t₁ t₂ ht₁ ht₂ hsum hfl hpx hpy
    by_cases hle12 : t₁ ≤ 1 ∧ t₂ ≤ 1
    · refine ⟨PosRatPair.one.act g, ?_⟩
      rw [PosRatPair.triangle_def, PosRatPair.lowerVertex_def, PosRatPair.upperVertex_def,
        PosRatPair.toSL2Nat_one_act]
      exact ⟨t₁, ⟨ht₁, hle12.1⟩, t₂, ⟨ht₂, hle12.2⟩, hsum.le, Prod.ext hpx hpy⟩
    · have hmax : 1 < t₁ ∨ 1 < t₂ := by by_contra h; push Not at h; exact hle12 h
      have ht₁_pos : 0 < t₁ := by
        rcases eq_or_lt_of_le ht₁ with rfl | hp
        · rcases hmax with h1 | h2
          · linarith
          · exact absurd ⟨t₂, h2, FareyVertex.infty.act g,
              Prod.ext (by simpa using hpx) (by simpa using hpy)⟩ hnoray
        · exact hp
      have ht₂_pos : 0 < t₂ := by
        rcases eq_or_lt_of_le ht₂ with rfl | hp
        · rcases hmax with h1 | h2
          · exact absurd ⟨t₁, h1, FareyVertex.zero.act g,
              Prod.ext (by simpa using hpx) (by simpa using hpy)⟩ hnoray
          · linarith
        · exact hp
      by_cases hb : t₂ ≤ 1
      · have ha : 1 < t₁ := by
          rcases hmax with h1 | h2
          · exact h1
          · exact absurd h2 (not_lt.mpr hb)
        let m : ℕ := Nat.ceil ((t₁ - 1) / t₂)
        have hm_lo : (t₁ - 1) / t₂ ≤ m := Nat.le_ceil _
        have hm_hi : (m : ℝ) - 1 < (t₁ - 1) / t₂ := by
          have := Nat.ceil_lt_add_one (div_nonneg (by linarith) ht₂_pos.le) (a := (t₁ - 1) / t₂)
          linarith
        have ht₁'_le1 : t₁ - m * t₂ ≤ 1 := by have := (div_le_iff₀ ht₂_pos).mp hm_lo; linarith
        have ht₁'_sum : 1 < (t₁ - m * t₂) + t₂ := by
          have := (lt_div_iff₀ ht₂_pos).mp hm_hi; linarith
        have hstep := gMinus_pow_mul_zero_infty m g
        refine ⟨PosRatPair.one.act (gMinus ^ m * g), ?_⟩
        rw [PosRatPair.triangle_def, PosRatPair.lowerVertex_def, PosRatPair.upperVertex_def,
          PosRatPair.toSL2Nat_one_act, hstep.1]
        exact ⟨t₁ - m * t₂, ⟨by linarith, ht₁'_le1⟩, t₂, ⟨ht₂_pos.le, hb⟩, ht₁'_sum.le,
          Prod.ext (by rw [hpx, hstep.2.1]; ring) (by rw [hpy, hstep.2.2]; ring)⟩
      · by_cases ha : t₁ ≤ 1
        · have hb' : 1 < t₂ := lt_of_not_ge hb
          let m : ℕ := Nat.ceil ((t₂ - 1) / t₁)
          have hm_lo : (t₂ - 1) / t₁ ≤ m := Nat.le_ceil _
          have hm_hi : (m : ℝ) - 1 < (t₂ - 1) / t₁ := by
            have := Nat.ceil_lt_add_one (div_nonneg (by linarith) ht₁_pos.le) (a := (t₂ - 1) / t₁)
            linarith
          have ht₂'_le1 : t₂ - m * t₁ ≤ 1 := by have := (div_le_iff₀ ht₁_pos).mp hm_lo; linarith
          have ht₂'_sum : 1 < t₁ + (t₂ - m * t₁) := by
            have := (lt_div_iff₀ ht₁_pos).mp hm_hi; linarith
          have hstep := gPlus_pow_mul_zero_infty m g
          refine ⟨PosRatPair.one.act (gPlus ^ m * g), ?_⟩
          rw [PosRatPair.triangle_def, PosRatPair.lowerVertex_def, PosRatPair.upperVertex_def,
            PosRatPair.toSL2Nat_one_act, hstep.1]
          exact ⟨t₁, ⟨ht₁_pos.le, ha⟩, t₂ - m * t₁, ⟨by linarith, ht₂'_le1⟩, ht₂'_sum.le,
            Prod.ext (by rw [hpx, hstep.2.1]; ring) (by rw [hpy, hstep.2.2]; ring)⟩
        · have ha' : 1 < t₁ := lt_of_not_ge ha; have hb' : 1 < t₂ := lt_of_not_ge hb
          rcases le_or_gt t₂ t₁ with h21 | h12
          · have hstep := gMinus_pow_mul_zero_infty 1 g; rw [pow_one] at hstep
            have hfl' : Nat.floor ((t₁ - t₂) + t₂) ≤ n := by
              have hle : Nat.floor ((t₁ - t₂) + t₂ + 1) ≤ Nat.floor (t₁ + t₂) :=
                Nat.floor_mono (by linarith)
              rw [Nat.floor_add_one (by linarith)] at hle; omega
            refine ih (gMinus * g) (t₁ - t₂) t₂ (by linarith) ht₂_pos.le (by linarith) hfl'
              (by rw [hpx, hstep.1, hstep.2.1]; simp; ring)
              (by rw [hpy, hstep.1, hstep.2.2]; simp; ring)
          · have hstep := gPlus_pow_mul_zero_infty 1 g; rw [pow_one] at hstep
            have hfl' : Nat.floor (t₁ + (t₂ - t₁)) ≤ n := by
              have hle : Nat.floor (t₁ + (t₂ - t₁) + 1) ≤ Nat.floor (t₁ + t₂) :=
                Nat.floor_mono (by linarith)
              rw [Nat.floor_add_one (by linarith)] at hle; omega
            refine ih (gPlus * g) t₁ (t₂ - t₁) ht₁_pos.le (by linarith) (by linarith) hfl'
              (by rw [hpx, hstep.1, hstep.2.1]; simp; ring)
              (by rw [hpy, hstep.1, hstep.2.2]; simp; ring)

/-- Covering of the first quadrant minus open rays $t \cdot v$ ($t > 1$, $v \in \mathcal{G}_0$)
by $\Delta_0 \cup \bigcup_{v \in \underline{\mathbb{Q}}^+} \Delta_v$. -/
theorem firstQuadrant_sdiff_rays_eq_iUnion :
    {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} \
        {q : ℝ × ℝ | ∃ t > (1 : ℝ), ∃ v : FareyVertex, q = (t * v.x, t * v.y)} =
      baseTriangle ∪ ⋃ v : PosRatPair, v.triangle := by
  ext ⟨px, py⟩
  constructor
  · rintro ⟨⟨hpx, hpy⟩, hnoray⟩
    by_cases hsum : px + py ≤ 1
    · left; exact ⟨⟨hpx, by linarith⟩, ⟨hpy, by linarith⟩, hsum⟩
    · right; rw [Set.mem_iUnion]
      exact triangle_cover_step hnoray (Nat.floor (px + py)) 1 px py hpx hpy
        (lt_of_not_ge hsum) le_rfl (by simp) (by simp)
  · rintro (hb | hv)
    · refine ⟨⟨hb.1.1, hb.2.1.1⟩, ?_⟩; rintro ⟨t, ht, v, heq⟩
      obtain ⟨hx, hy⟩ := Prod.mk.inj heq
      have hnorm : (1 : ℝ) ≤ (v.x : ℝ) + v.y := by exact_mod_cast v.one_le_l1Norm
      have : t * ((v.x : ℝ) + v.y) ≤ 1 := by linarith [hb.2.2]
      nlinarith
    · rw [Set.mem_iUnion] at hv; rcases hv with ⟨v, hv⟩
      rw [PosRatPair.triangle_def, fareyEdgeTriangle_def] at hv
      rcases hv with ⟨t₁, ⟨ht₁0, ht₁1⟩, t₂, ⟨ht₂0, ht₂1⟩, hsum, heq⟩
      obtain ⟨hx, hy⟩ := Prod.mk.inj heq
      refine ⟨⟨by rw [hx]; positivity, by rw [hy]; positivity⟩, ?_⟩
      rintro ⟨t, ht, z, hq⟩; obtain ⟨hzx, hzy⟩ := Prod.mk.inj hq
      have hdet : (v.lowerVertex.x : ℝ) * v.upperVertex.y -
          (v.lowerVertex.y : ℝ) * v.upperVertex.x = 1 := by
        exact_mod_cast isFareyEdge_iff.mp v.isFareyEdge_lower_upper
      have ht₁_eq : t₁ = t * ((z.x : ℝ) * v.upperVertex.y - (z.y : ℝ) * v.upperVertex.x) := by
        have h1 : t₁ * v.lowerVertex.x + t₂ * v.upperVertex.x = t * z.x := by rw [← hx, hzx]
        have h2 : t₁ * v.lowerVertex.y + t₂ * v.upperVertex.y = t * z.y := by rw [← hy, hzy]
        linear_combination v.upperVertex.y * h1 - v.upperVertex.x * h2 - t₁ * hdet
      have ht₂_eq : t₂ = t * ((v.lowerVertex.x : ℝ) * z.y - (v.lowerVertex.y : ℝ) * z.x) := by
        have h1 : t₁ * v.lowerVertex.x + t₂ * v.upperVertex.x = t * z.x := by rw [← hx, hzx]
        have h2 : t₁ * v.lowerVertex.y + t₂ * v.upperVertex.y = t * z.y := by rw [← hy, hzy]
        linear_combination v.lowerVertex.x * h2 - v.lowerVertex.y * h1 - t₂ * hdet
      let a : ℤ := (z.x : ℤ) * v.upperVertex.y - (z.y : ℤ) * v.upperVertex.x
      let b : ℤ := (v.lowerVertex.x : ℤ) * z.y - (v.lowerVertex.y : ℤ) * z.x
      have haR : (a : ℝ) = (z.x : ℝ) * v.upperVertex.y - (z.y : ℝ) * v.upperVertex.x := by simp [a]
      have hbR : (b : ℝ) = (v.lowerVertex.x : ℝ) * z.y - (v.lowerVertex.y : ℝ) * z.x := by simp [b]
      have ha0 : 0 ≤ a := by
        exact_mod_cast nonneg_of_mul_nonneg_right (by linarith [haR ▸ ht₁_eq] : 0 ≤ t * (a : ℝ))
          (by positivity)
      have hb0 : 0 ≤ b := by
        exact_mod_cast nonneg_of_mul_nonneg_right (by linarith [hbR ▸ ht₂_eq] : 0 ≤ t * (b : ℝ))
          (by positivity)
      have hab_pos : 0 < a + b := by
        by_contra h0
        have ha_z : a = 0 := by omega
        have hb_z : b = 0 := by omega
        rw [← haR, ha_z, Int.cast_zero, mul_zero] at ht₁_eq
        rw [← hbR, hb_z, Int.cast_zero, mul_zero] at ht₂_eq
        linarith
      rcases (show a = 0 ∨ 1 ≤ a by omega) with ha_z | ha_1
      · have hb_R1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
        rw [← hbR] at ht₂_eq; nlinarith
      · have ha_R1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_1
        rw [← haR] at ht₁_eq; nlinarith


end Papers.arxiv_2105_14537
