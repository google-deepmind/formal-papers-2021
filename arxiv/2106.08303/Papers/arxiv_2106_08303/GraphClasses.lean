module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesse Geneson, Eunjeong Yi, "The distance-k
   dimension of graphs", arXiv:2106.08303v2, https://arxiv.org/abs/2106.08303. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic
public import PaperLib.Combinatorics.SimpleGraph.DistanceKMetric
public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import Papers.arxiv_2106_08303.CycleBounds
public import Papers.arxiv_2106_08303.PathBounds

import Mathlib.Tactic.FinCases

/-!
# The Distance-$k$ Dimension of Specific Graph Classes

Formalization of the graph-class formulas in Section 5 of Jesse Geneson and
Eunjeong Yi, *"The distance-$k$ dimension of graphs"* (`arXiv:2106.08303v2`,
`main.tex`, lines 437--529; cycles and paths appear in
`CycleBounds.lean` and `PathBounds.lean`):

* **Theorem 5.1**: `dim_wheel`, `dim_wheelGraph`.
* **Theorem 5.2**: `dim_fan`.
* **Corollary 5.3**: `cor_wheel1`, `cor_wheelGraph`.
* **Corollary 5.4**: `cor_fan1`.
* **Theorem 5.5**: `adim_kpartite`.
* **Corollary 5.6**: `kdim_kpartite`.
* **Theorem 5.7**: `dim_petersen`, `dim_petersenGraph`.
* **Corollary 5.8 (`main.tex`, lines 526--528)**: `kdim_petersen`, `kdim_petersenGraph`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_08303

open SimpleGraph Finset

section DistanceFormulas

private lemma completeJoin_edist_le_two {V W : Type*} [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) (x y : V ⊕ W) :
    (G.completeJoin H).edist x y ≤ 2 := by
  obtain ⟨v₀⟩ := ‹Nonempty V›; obtain ⟨w₀⟩ := ‹Nonempty W›
  rcases x with u | u <;> rcases y with v | v
  · by_cases huv : u = v
    · subst huv; simp
    · calc (G.completeJoin H).edist (.inl u) (.inl v)
          ≤ ((Walk.cons (completeJoin_adj_inl_inr G H u w₀)
              (.cons (completeJoin_adj_inr_inl G H w₀ v) .nil)).length : ℕ∞) := edist_le _
        _ = 2 := by simp
  · exact (edist_le (Walk.cons (completeJoin_adj_inl_inr G H u v) .nil)).trans (by norm_num)
  · exact (edist_le (Walk.cons (completeJoin_adj_inr_inl G H u v) .nil)).trans (by norm_num)
  · by_cases huv : u = v
    · subst huv; simp
    · calc (G.completeJoin H).edist (.inr u) (.inr v)
          ≤ ((Walk.cons (completeJoin_adj_inr_inl G H u v₀)
              (.cons (completeJoin_adj_inl_inr G H v₀ v) .nil)).length : ℕ∞) := edist_le _
        _ = 2 := by simp

private lemma completeJoin_connected {V W : Type*} [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) : (G.completeJoin H).Connected :=
  ⟨fun x y ↦ edist_ne_top_iff_reachable.mp fun htop ↦ by
    have h := completeJoin_edist_le_two G H x y; rw [htop] at h; simp at h⟩

private lemma completeJoin_dist_eq {V W : Type*} [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) (x y : V ⊕ W) :
    (G.completeJoin H).dist x y =
      by classical exact if x = y then 0 else if (G.completeJoin H).Adj x y then 1 else 2 := by
  classical
  have hconn := completeJoin_connected G H
  split_ifs with hxy hadj
  · subst hxy; exact (G.completeJoin H).dist_self
  · exact dist_eq_one_iff_adj.mpr hadj
  · have h1 := hconn.one_lt_dist_of_ne_of_not_adj hxy hadj
    have h2 : (G.completeJoin H).dist x y ≤ 2 := by
      rw [← Nat.cast_le (α := ℕ∞), (hconn x y).coe_dist_eq_edist]
      exact_mod_cast completeJoin_edist_le_two G H x y
    omega

/-- Diameter stabilization for graph joins: for nonempty graphs `G` and `H` and any `1 ≤ k`,
`(G.completeJoin H).distKDim k = (G.completeJoin H).metricDim`. -/
theorem completeJoin_distKDim_eq_metricDim {V W : Type*} [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) {k : ℕ} (hk : 1 ≤ k) :
    (G.completeJoin H).distKDim k = (G.completeJoin H).metricDim := by
  apply (G.completeJoin H).distKDim_eq_metricDim_of_ediam_le
  rw [ediam_def]
  exact iSup_le fun p ↦ (completeJoin_edist_le_two G H p.1 p.2).trans
    (by exact_mod_cast show 2 ≤ k + 1 by omega)


/-! ### 2. Complete Multipartite Graphs, Petersen Graph, Wheels, and Fans -/

section DiameterTwoClasses

private lemma cmp_edist_le_two {m : ℕ} (hm : 2 ≤ m) (a : Fin m → ℕ) (ha : ∀ i, 1 ≤ a i)
    (x y : Σ i : Fin m, Fin (a i)) :
    (completeMultipartiteGraph (fun i : Fin m ↦ Fin (a i))).edist x y ≤ 2 := by
  let i₀ : Fin m := ⟨0, by omega⟩; let i₁ : Fin m := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  rcases x with ⟨i, u⟩; rcases y with ⟨j, v⟩
  by_cases hij : i = j
  · subst hij
    by_cases huv : u = v
    · subst huv; simp
    · let j' : Fin m := if i = i₀ then i₁ else i₀
      have hij' : i ≠ j' := by dsimp [j']; split_ifs <;> simp [*]
      let w : Σ r : Fin m, Fin (a r) := ⟨j', ⟨0, ha j'⟩⟩
      calc (completeMultipartiteGraph (fun r : Fin m ↦ Fin (a r))).edist ⟨i, u⟩ ⟨i, v⟩
          ≤ ((Walk.cons (v := w) (by simp [w, hij'])
              (.cons (by simp [w, hij'.symm]) .nil)).length : ℕ∞) := edist_le _
        _ = 2 := by simp
  · exact (edist_le (Walk.cons (by simp [hij]) .nil)).trans (by norm_num)

private lemma cmp_connected {m : ℕ} (hm : 2 ≤ m) (a : Fin m → ℕ) (ha : ∀ i, 1 ≤ a i) :
    (completeMultipartiteGraph (fun i : Fin m ↦ Fin (a i))).Connected := by
  let _ : Nonempty (Σ i : Fin m, Fin (a i)) := ⟨⟨⟨0, by omega⟩, ⟨0, ha ⟨0, by omega⟩⟩⟩⟩
  exact ⟨fun x y ↦ edist_ne_top_iff_reachable.mp fun htop ↦ by
    have h := cmp_edist_le_two hm a ha x y; rw [htop] at h; simp at h⟩

private lemma cmp_dist_eq {m : ℕ} (hm : 2 ≤ m) (a : Fin m → ℕ) (ha : ∀ i, 1 ≤ a i)
    (x y : Σ i : Fin m, Fin (a i)) :
    (completeMultipartiteGraph (fun i : Fin m ↦ Fin (a i))).dist x y =
      if x = y then 0 else if x.1 ≠ y.1 then 1 else 2 := by
  have hconn := cmp_connected hm a ha
  split_ifs with hxy hadj
  · subst hxy; exact (completeMultipartiteGraph (fun i : Fin m ↦ Fin (a i))).dist_self
  · exact dist_eq_one_iff_adj.mpr (by simp [hadj])
  · have h1 := hconn.one_lt_dist_of_ne_of_not_adj hxy (by simp [hadj])
    have h2 : (completeMultipartiteGraph (fun i : Fin m ↦ Fin (a i))).dist x y ≤ 2 := by
      rw [← Nat.cast_le (α := ℕ∞), (hconn x y).coe_dist_eq_edist]
      exact_mod_cast cmp_edist_le_two hm a ha x y
    omega

/-- **Theorem 5.5**: Metric dimension of a complete `m`-partite graph
with part sizes `a₁, …, a_m ≥ 1` (`m ≥ 2`), order `n = ∑ i, a i`, and `s` singleton parts. -/
theorem adim_kpartite {m : ℕ} (hm : 2 ≤ m) (a : Fin m → ℕ) (ha : ∀ i, 1 ≤ a i) :
    (completeMultipartiteGraph (fun i : Fin m ↦ Fin (a i))).metricDim =
      if (Finset.univ.filter fun i ↦ a i = 1).card = 0 then (∑ i, a i) - m
      else (∑ i, a i) - m + (Finset.univ.filter fun i ↦ a i = 1).card - 1 := by
  classical
  let G := completeMultipartiteGraph (fun i : Fin m ↦ Fin (a i))
  let I₁ : Finset (Fin m) := Finset.univ.filter fun i ↦ a i = 1
  let s := I₁.card; let n := ∑ i, a i
  have : Nonempty (Σ i : Fin m, Fin (a i)) := ⟨⟨⟨0, by omega⟩, ⟨0, ha ⟨0, by omega⟩⟩⟩⟩
  have hconn := cmp_connected hm a ha; have hdist := cmp_dist_eq hm a ha
  have hcardV : Fintype.card (Σ i : Fin m, Fin (a i)) = n := by simp [n, Fintype.card_sigma]
  let f : Fin m ↪ Σ i : Fin m, Fin (a i) :=
    ⟨fun i ↦ ⟨i, ⟨0, ha i⟩⟩, fun i j h ↦ congrArg Sigma.fst h⟩
  refine le_antisymm ?_ ?_
  · have hgen_of_drop : ∀ (Dset : Finset (Fin m)),
        (∀ i ∈ Dset, ∀ j ∈ Dset, i ≠ j → a i ≠ 1 ∨ a j ≠ 1) →
        G.IsMetricGenerator ((Finset.univ \ Dset.map f : Finset _) : Set _) := by
      intro Dset hD1
      rw [hconn.isMetricGenerator_iff_dist]
      intro x y hxy
      let S := Finset.univ \ Dset.map f
      by_cases hxS : x ∈ S
      · exact ⟨x, Finset.mem_coe.mpr hxS,
          by rw [G.dist_self]; have := hconn.pos_dist_of_ne hxy; omega⟩
      by_cases hyS : y ∈ S
      · exact ⟨y, Finset.mem_coe.mpr hyS,
          by rw [G.dist_self]; have := hconn.pos_dist_of_ne hxy.symm; omega⟩
      have hx_eq : x = f x.1 := by
        obtain ⟨i, _, hi⟩ := Finset.mem_map.mp (by simpa [S] using hxS)
        have hxi : i = x.1 := congrArg Sigma.fst hi; subst hxi; exact hi.symm
      have hy_eq : y = f y.1 := by
        obtain ⟨i, _, hi⟩ := Finset.mem_map.mp (by simpa [S] using hyS)
        have hyi : i = y.1 := congrArg Sigma.fst hi; subst hyi; exact hi.symm
      have hxD : x.1 ∈ Dset := by
        obtain ⟨i, hiD, hi⟩ := Finset.mem_map.mp (by simpa [S] using hxS)
        exact (congrArg Sigma.fst hi) ▸ hiD
      have hyD : y.1 ∈ Dset := by
        obtain ⟨i, hiD, hi⟩ := Finset.mem_map.mp (by simpa [S] using hyS)
        exact (congrArg Sigma.fst hi) ▸ hiD
      have hij : x.1 ≠ y.1 := fun h ↦ hxy (hx_eq.trans (congrArg f h |>.trans hy_eq.symm))
      have hex : ∃ z ∈ ({x, y} : Finset (Σ i : Fin m, Fin (a i))), a z.1 ≠ 1 := by
        rcases hD1 x.1 hxD y.1 hyD hij with h1 | h2
        · exact ⟨x, by simp, h1⟩
        · exact ⟨y, by simp, h2⟩
      obtain ⟨z, hzxy, hza⟩ := hex
      have haz2 : 2 ≤ a z.1 := by have := ha z.1; omega
      let v : Σ i : Fin m, Fin (a i) := ⟨z.1, ⟨1, by omega⟩⟩
      have hvS : v ∈ (S : Set _) := by
        simp only [S, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_map]
        rintro ⟨i, _, hi⟩
        have h2 := congrArg (fun w : Σ r : Fin m, Fin (a r) ↦ w.2.1) hi; simp [v, f] at h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzxy
      rcases hzxy with hzx | hzy
      · have hvx : v ≠ x := fun h ↦ by
          have := congrArg (fun w ↦ w.2.1) h; rw [hx_eq] at this; simp [v, f] at this
        have hvy : v ≠ y := fun h ↦ hij (by have := congrArg Sigma.fst h; simpa [v, hzx] using this)
        refine ⟨v, hvS, ?_⟩
        rw [hdist v x, hdist v y]; simp only [hvx, hvy, ↓reduceIte, v, hzx, ite_eq_left hij]
        norm_num
      · have hvy : v ≠ y := fun h ↦ by
          have := congrArg (fun w ↦ w.2.1) h; rw [hy_eq] at this; simp [v, f] at this
        have hvx : v ≠ x := fun h ↦
          hij (by have := congrArg Sigma.fst h; simpa [v, hzy] using this.symm)
        refine ⟨v, hvS, ?_⟩
        rw [hdist v x, hdist v y]; simp only [hvx, hvy, ↓reduceIte, v, hzy, ite_eq_left hij.symm]
        norm_num
    by_cases hs0 : s = 0
    · rw [ite_eq_left hs0]
      have hgen := hgen_of_drop Finset.univ fun i _ _ _ _ ↦ Or.inl fun h1 ↦ by
        rw [Finset.card_eq_zero] at hs0
        exact absurd (show i ∈ I₁ from Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩)
          (by rw [hs0]; simp)
      have hcard : (Finset.univ \ Finset.univ.map f).card = n - m := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcardV,
          Finset.card_map, Finset.card_univ, Fintype.card_fin]
      dsimp only [n] at hcard
      exact (metricDim_le_of_isMetricGenerator hgen).trans_eq hcard
    · rw [ite_eq_right hs0]
      obtain ⟨r₀, hr₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hs0)
      let Dset : Finset (Fin m) := insert r₀ (Finset.univ \ I₁)
      have hgen := hgen_of_drop Dset fun i hi j hj hij ↦ by
        simp only [Dset, I₁, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ,
          true_and, Finset.mem_filter] at hi hj
        rcases hi with rfl | hi
        · rcases hj with rfl | hj
          · exact (hij rfl).elim
          · exact Or.inr hj
        · exact Or.inl hi
      have hcard : (Finset.univ \ Dset.map f).card = n - m + s - 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcardV,
          Finset.card_map]
        have hDcard : Dset.card = m - s + 1 := by
          rw [Finset.card_insert_of_notMem (by simp [hr₀]),
            Finset.card_sdiff_of_subset (Finset.subset_univ I₁), Finset.card_univ, Fintype.card_fin]
        have hsm : s ≤ m := (Finset.card_le_univ I₁).trans_eq (Fintype.card_fin m)
        have hmn : m + (m - s) ≤ n := by
          have hsum : ∑ i ∈ Finset.univ \ I₁, 2 + ∑ i ∈ I₁, 1 ≤ ∑ i : Fin m, a i := by
            rw [← Finset.sum_sdiff (Finset.subset_univ I₁)]
            refine Nat.add_le_add (Finset.sum_le_sum fun i hi ↦ ?_)
              (Finset.sum_le_sum fun i _ ↦ ha i)
            have hne1 : a i ≠ 1 := by simpa [I₁] using hi
            have := ha i; omega
          simp only [Finset.sum_const, smul_eq_mul, mul_one,
            Finset.card_sdiff_of_subset (Finset.subset_univ I₁), Finset.card_univ,
            Fintype.card_fin] at hsum
          omega
        omega
      dsimp only [n, s, I₁] at hcard
      exact (metricDim_le_of_isMetricGenerator hgen).trans_eq hcard
  · obtain ⟨S, hScard, hS⟩ := G.exists_finset_card_eq_metricDim
    rw [← hScard]
    let D := Finset.univ \ S
    have hD_part : ∀ i : Fin m, (D.filter fun x ↦ x.1 = i).card ≤ 1 := fun i ↦
      Finset.card_le_one.mpr fun x hx y hy ↦ by_contra fun hxy ↦ by
        obtain ⟨hxD, hxi⟩ := Finset.mem_filter.mp hx
        obtain ⟨hyD, hyi⟩ := Finset.mem_filter.mp hy
        have htwin : G.IsTwin x y := (isTwin_iff_forall_adj_of_ne G x y).mpr
          ⟨hxy, fun z _ _ ↦ by simp [G, hxi, hyi]⟩
        rcases hS.inter_pair_nonempty_of_isTwin htwin with ⟨w, hwS, rfl | rfl⟩
        · exact (Finset.mem_sdiff.mp hxD).2 hwS
        · exact (Finset.mem_sdiff.mp hyD).2 hwS
    have hD_sing : (D.filter fun x ↦ x.1 ∈ I₁).card ≤ 1 :=
      Finset.card_le_one.mpr fun x hx y hy ↦ by_contra fun hxy ↦ by
        obtain ⟨hxD, hxi⟩ := Finset.mem_filter.mp hx
        obtain ⟨hyD, hyi⟩ := Finset.mem_filter.mp hy
        have hx1 : a x.1 = 1 := (Finset.mem_filter.mp hxi).2
        have hy1 : a y.1 = 1 := (Finset.mem_filter.mp hyi).2
        have htwin : G.IsTwin x y := (isTwin_iff_forall_adj_of_ne G x y).mpr
          ⟨hxy, fun z hzx hzy ↦ by
          have hzx1 : z.1 ≠ x.1 := fun h ↦ hzx <| by
            rcases z with ⟨zi, zu⟩; rcases x with ⟨xi, xu⟩; simp only at h; subst h
            have hzu : (zu : ℕ) < a zi := zu.isLt
            have hxu : (xu : ℕ) < a zi := xu.isLt
            change a zi = 1 at hx1
            have heq_val : (zu : ℕ) = (xu : ℕ) := by omega
            exact Sigma.ext rfl (heq_of_eq (Fin.ext heq_val))
          have hzy1 : z.1 ≠ y.1 := fun h ↦ hzy <| by
            rcases z with ⟨zi, zu⟩; rcases y with ⟨yi, yu⟩; simp only at h; subst h
            have hzu : (zu : ℕ) < a zi := zu.isLt
            have hyu : (yu : ℕ) < a zi := yu.isLt
            change a zi = 1 at hy1
            have heq_val : (zu : ℕ) = (yu : ℕ) := by omega
            exact Sigma.ext rfl (heq_of_eq (Fin.ext heq_val))
          simp [G, hzx1.symm, hzy1.symm]⟩
        rcases hS.inter_pair_nonempty_of_isTwin htwin with ⟨w, hwS, rfl | rfl⟩
        · exact (Finset.mem_sdiff.mp hxD).2 hwS
        · exact (Finset.mem_sdiff.mp hyD).2 hwS
    have htot : D.card + S.card = n := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
      rwa [Finset.card_univ, hcardV] at h
    by_cases hs0 : s = 0
    · rw [ite_eq_left hs0]
      have hD_le : D.card ≤ m := by
        have hbi : D = Finset.univ.biUnion fun i : Fin m ↦ D.filter fun x ↦ x.1 = i := by
          ext x; simp
        calc D.card = (Finset.univ.biUnion fun i : Fin m ↦ D.filter fun x ↦ x.1 = i).card :=
              congrArg Finset.card hbi
          _ ≤ ∑ i : Fin m, (D.filter fun x ↦ x.1 = i).card := Finset.card_biUnion_le
          _ ≤ ∑ _i : Fin m, 1 := Finset.sum_le_sum fun i _ ↦ hD_part i
          _ = m := by simp
      omega
    · rw [ite_eq_right hs0]
      have hD_le : D.card ≤ m - s + 1 := by
        have hsplit : D.card =
            (D.filter fun x ↦ x.1 ∈ I₁).card + (D.filter fun x ↦ x.1 ∉ I₁).card :=
          (Finset.card_filter_add_card_filter_not (fun x : Σ i : Fin m, Fin (a i) ↦ x.1 ∈ I₁)).symm
        have hbi : (D.filter fun x ↦ x.1 ∉ I₁) =
            (Finset.univ \ I₁).biUnion fun i : Fin m ↦ D.filter fun x ↦ x.1 = i := by
          ext x; simp [and_left_comm]
        have hnon : (D.filter fun x ↦ x.1 ∉ I₁).card ≤ m - s := by
          calc (D.filter fun x ↦ x.1 ∉ I₁).card
              = ((Finset.univ \ I₁).biUnion fun i : Fin m ↦ D.filter fun x ↦ x.1 = i).card :=
                congrArg Finset.card hbi
            _ ≤ ∑ i ∈ Finset.univ \ I₁, (D.filter fun x ↦ x.1 = i).card := Finset.card_biUnion_le
            _ ≤ ∑ _i ∈ Finset.univ \ I₁, 1 := Finset.sum_le_sum fun i _ ↦ hD_part i
            _ = m - s := by simp [s, Finset.card_sdiff_of_subset (Finset.subset_univ I₁)]
        have hsm : s ≤ m := (Finset.card_le_univ I₁).trans_eq (Fintype.card_fin m)
        omega
      have hm_le : m ≤ n := calc m = ∑ _i : Fin m, 1 := by simp
        _ ≤ ∑ i, a i := Finset.sum_le_sum fun i _ ↦ ha i
      have hsm : s ≤ m := (Finset.card_le_univ I₁).trans_eq (Fintype.card_fin m)
      have hnm : (n - m) + m = n := Nat.sub_add_cancel hm_le
      have hms : (m - s) + s = m := Nat.sub_add_cancel hsm
      have hfin : n - m + s - 1 ≤ S.card := by omega
      dsimp only [n, s, I₁] at hfin
      exact hfin

/-- **Corollary 5.6**: Distance-`k` dimension (`1 ≤ k`) of a complete
`m`-partite graph (`m ≥ 2`, `a_i ≥ 1`). -/
theorem kdim_kpartite {m k : ℕ} (hm : 2 ≤ m) (a : Fin m → ℕ) (ha : ∀ i, 1 ≤ a i)
    (hk : 1 ≤ k) :
    (completeMultipartiteGraph (fun i : Fin m ↦ Fin (a i))).distKDim k =
      if (Finset.univ.filter fun i ↦ a i = 1).card = 0 then (∑ i, a i) - m
      else (∑ i, a i) - m + (Finset.univ.filter fun i ↦ a i = 1).card - 1 := by
  let G := completeMultipartiteGraph (fun i : Fin m ↦ Fin (a i))
  have : Nonempty (Σ i : Fin m, Fin (a i)) := ⟨⟨⟨0, by omega⟩, ⟨0, ha ⟨0, by omega⟩⟩⟩⟩
  have hdiam : G.ediam ≤ 2 := by
    rw [ediam_def]; exact iSup_le fun p ↦ cmp_edist_le_two hm a ha p.1 p.2
  rw [G.distKDim_eq_metricDim_of_ediam_le (hdiam.trans (by exact_mod_cast show 2 ≤ k + 1 by omega)),
    adim_kpartite hm a ha]

private def petersenDist (s t : {s : Finset (Fin 5) // s.card = 2}) : ℕ :=
  if s = t then 0 else if Disjoint s.1 t.1 then 1 else 2

private lemma petersen_edist_le_two (s t : {s : Finset (Fin 5) // s.card = 2}) :
    (kneserGraph (Fin 5) 2).edist s t ≤ 2 := by
  by_cases hst : s = t
  · subst hst; simp
  · by_cases hdisj : Disjoint s.1 t.1
    · exact (edist_le (Walk.cons ((kneserGraph_adj 2 s t).mpr ⟨hst, hdisj⟩) .nil)).trans
        (by norm_num)
    · have hinter_pos : 1 ≤ (s.1 ∩ t.1).card :=
        Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hdisj)
      have hinter_lt : (s.1 ∩ t.1).card < 2 := by
        have hss : s.1 ∩ t.1 ⊂ s.1 := Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.inter_subset_left, fun heq ↦ hst <| Subtype.ext <|
            Finset.eq_of_subset_of_card_le (heq ▸ Finset.inter_subset_right) (by rw [s.2, t.2])⟩
        simpa [s.2] using Finset.card_lt_card hss
      have hunion_card : (s.1 ∪ t.1).card = 3 := by
        have := Finset.card_union_add_card_inter s.1 t.1; rw [s.2, t.2] at this; omega
      let w : {u : Finset (Fin 5) // u.card = 2} :=
        ⟨Finset.univ \ (s.1 ∪ t.1), by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin, hunion_card]⟩
      have hdisj_sw : Disjoint s.1 w.1 := Finset.disjoint_left.mpr fun x hxs hxw ↦
        (Finset.mem_sdiff.mp hxw).2 (Finset.mem_union_left _ hxs)
      have hdisj_wt : Disjoint w.1 t.1 := Finset.disjoint_left.mpr fun x hxw hxt ↦
        (Finset.mem_sdiff.mp hxw).2 (Finset.mem_union_right _ hxt)
      calc (kneserGraph (Fin 5) 2).edist s t
          ≤ ((Walk.cons ((kneserGraph_adj_iff_disjoint (by omega) s w).mpr hdisj_sw)
              (.cons ((kneserGraph_adj_iff_disjoint (by omega) w t).mpr hdisj_wt) .nil)).length :
              ℕ∞) := edist_le _
        _ = 2 := by simp

private lemma petersen_connected : (kneserGraph (Fin 5) 2).Connected := by
  let _ : Nonempty {s : Finset (Fin 5) // s.card = 2} := ⟨⟨{0, 1}, by decide⟩⟩
  exact ⟨fun x y ↦ edist_ne_top_iff_reachable.mp fun htop ↦ by
    have h := petersen_edist_le_two x y; rw [htop] at h; simp at h⟩

private lemma petersen_dist_eq (s t : {s : Finset (Fin 5) // s.card = 2}) :
    (kneserGraph (Fin 5) 2).dist s t = petersenDist s t := by
  have hconn := petersen_connected
  unfold petersenDist
  split_ifs with hst hdisj
  · subst hst; exact (kneserGraph (Fin 5) 2).dist_self
  · exact dist_eq_one_iff_adj.mpr ((kneserGraph_adj 2 s t).mpr ⟨hst, hdisj⟩)
  · have h1 := hconn.one_lt_dist_of_ne_of_not_adj hst
      (fun h ↦ hdisj ((kneserGraph_adj 2 s t).mp h).2)
    have h2 : (kneserGraph (Fin 5) 2).dist s t ≤ 2 := by
      rw [← Nat.cast_le (α := ℕ∞), (hconn s t).coe_dist_eq_edist]
      exact_mod_cast petersen_edist_le_two s t
    omega

/-- **Theorem 5.7**: The metric dimension of the Petersen graph
`kneserGraph (Fin 5) 2` equals `3`. -/
theorem dim_petersen : (kneserGraph (Fin 5) 2).metricDim = 3 := by
  let _ : Nonempty {s : Finset (Fin 5) // s.card = 2} := ⟨⟨{0, 1}, by decide⟩⟩
  have hconn := petersen_connected
  refine le_antisymm ?_ ?_
  · let s₁ : {s : Finset (Fin 5) // s.card = 2} := ⟨{0, 1}, by decide⟩
    let s₂ : {s : Finset (Fin 5) // s.card = 2} := ⟨{0, 2}, by decide⟩
    let s₃ : {s : Finset (Fin 5) // s.card = 2} := ⟨{0, 3}, by decide⟩
    let S : Finset {s : Finset (Fin 5) // s.card = 2} := {s₁, s₂, s₃}
    have hgen : (kneserGraph (Fin 5) 2).IsMetricGenerator (S : Set _) := by
      rw [hconn.isMetricGenerator_iff_dist]; simp only [petersen_dist_eq]; decide
    exact (metricDim_le_of_isMetricGenerator hgen).trans Finset.card_le_three
  · obtain ⟨S, hScard, hS⟩ := (kneserGraph (Fin 5) 2).exists_finset_card_eq_metricDim
    rw [← hScard]; by_contra hlt
    have hsub2 : ∃ a b, S ⊆ {a, b} := by
      rcases Finset.eq_empty_or_nonempty S with rfl | ⟨a, ha⟩
      · exact ⟨⟨{0, 1}, by decide⟩, ⟨{0, 1}, by decide⟩, Finset.empty_subset _⟩
      · have he : (S.erase a).card ≤ 1 := by rw [Finset.card_erase_of_mem ha]; omega
        obtain ⟨b, hb⟩ := Finset.card_le_one_iff_subset_singleton.mp he
        refine ⟨a, b, fun x hx ↦ ?_⟩
        by_cases hxa : x = a
        · simp [hxa]
        · simp [Finset.mem_singleton.mp (hb (Finset.mem_erase.mpr ⟨hxa, hx⟩))]
    obtain ⟨a, b, hab⟩ := hsub2
    rw [hconn.isMetricGenerator_iff_dist] at hS
    have hex : ∃ x y : {s : Finset (Fin 5) // s.card = 2},
        x ≠ y ∧ petersenDist a x = petersenDist a y ∧ petersenDist b x = petersenDist b y := by
      have hex_pair : ∀ u v : {s : Finset (Fin 5) // s.card = 2},
          ∃ x y : {s : Finset (Fin 5) // s.card = 2},
            x ≠ y ∧ x ≠ u ∧ y ≠ u ∧ ¬ Disjoint u.1 x.1 ∧ ¬ Disjoint u.1 y.1 ∧
            (Disjoint u.1 v.1 → Disjoint v.1 x.1 ∧ Disjoint v.1 y.1) ∧
            (¬ Disjoint u.1 v.1 → u ≠ v → Disjoint v.1 x.1 ∧ Disjoint v.1 y.1) := by
        intro u v
        by_cases hdisj : Disjoint u.1 v.1
        · have hunion : (u.1 ∪ v.1).card = 4 := by
            rw [Finset.card_union_of_disjoint hdisj, u.2, v.2]
          obtain ⟨z, hz⟩ := Finset.card_pos.mp (by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
              Fintype.card_fin, hunion]; omega : 0 < (Finset.univ \ (u.1 ∪ v.1)).card)
          have hzu : z ∉ u.1 := fun h ↦ (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_left _ h)
          obtain ⟨u₁, u₂, hu12, hu_eq⟩ := Finset.card_eq_two.mp u.2
          have hzu₁ : z ≠ u₁ := fun h ↦ hzu (hu_eq ▸ by simp [h])
          have hzu₂ : z ≠ u₂ := fun h ↦ hzu (hu_eq ▸ by simp [h])
          let x : {s : Finset (Fin 5) // s.card = 2} := ⟨{u₁, z}, Finset.card_pair hzu₁.symm⟩
          let y : {s : Finset (Fin 5) // s.card = 2} := ⟨{u₂, z}, Finset.card_pair hzu₂.symm⟩
          have hxy : x ≠ y := fun h ↦ hu12 <| by
            have hu1y : u₁ ∈ ({u₂, z} : Finset (Fin 5)) := by
              have hval := congrArg Subtype.val h; dsimp [x, y] at hval; rw [← hval]; simp
            rcases Finset.mem_insert.mp hu1y with rfl | h2
            · rfl
            · exact (hzu₁ (Finset.mem_singleton.mp h2).symm).elim
          have hxu : x ≠ u := fun h ↦ hzu <| by
            have hval := congrArg Subtype.val h; dsimp [x] at hval; rw [← hval]; simp
          have hyu : y ≠ u := fun h ↦ hzu <| by
            have hval := congrArg Subtype.val h; dsimp [y] at hval; rw [← hval]; simp
          refine ⟨x, y, hxy, hxu, hyu,
            Finset.not_disjoint_iff.mpr ⟨u₁, hu_eq ▸ by simp, by simp [x]⟩,
            Finset.not_disjoint_iff.mpr ⟨u₂, hu_eq ▸ by simp, by simp [y]⟩,
            fun _ ↦ ⟨Finset.disjoint_left.mpr fun w hwv hwx ↦ ?_,
              Finset.disjoint_left.mpr fun w hwv hwy ↦ ?_⟩, fun h _ ↦ (h hdisj).elim⟩
          · simp only [x, Finset.mem_insert, Finset.mem_singleton] at hwx
            rcases hwx with rfl | rfl
            · exact Finset.disjoint_left.mp hdisj (hu_eq ▸ by simp) hwv
            · exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_right _ hwv)
          · simp only [y, Finset.mem_insert, Finset.mem_singleton] at hwy
            rcases hwy with rfl | rfl
            · exact Finset.disjoint_left.mp hdisj (hu_eq ▸ by simp) hwv
            · exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_right _ hwv)
        · by_cases huv : u = v
          · subst huv
            obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp (by rw [u.2]; omega)
            obtain ⟨z₁, hz₁, z₂, hz₂, hz12⟩ := Finset.one_lt_card.mp (by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
                Fintype.card_fin, u.2]; omega : 1 < (Finset.univ \ u.1).card)
            have hz1u : z₁ ∉ u.1 := (Finset.mem_sdiff.mp hz₁).2
            have hz2u : z₂ ∉ u.1 := (Finset.mem_sdiff.mp hz₂).2
            have hu1z1 : u₁ ≠ z₁ := fun h ↦ hz1u (h ▸ hu₁)
            have hu1z2 : u₁ ≠ z₂ := fun h ↦ hz2u (h ▸ hu₁)
            let x : {s : Finset (Fin 5) // s.card = 2} := ⟨{u₁, z₁}, Finset.card_pair hu1z1⟩
            let y : {s : Finset (Fin 5) // s.card = 2} := ⟨{u₁, z₂}, Finset.card_pair hu1z2⟩
            have hxy : x ≠ y := fun h ↦ hz12 <| by
              have hz1y : z₁ ∈ ({u₁, z₂} : Finset (Fin 5)) := by
                have hval := congrArg Subtype.val h; dsimp [x, y] at hval; rw [← hval]; simp
              rcases Finset.mem_insert.mp hz1y with rfl | h2
              · exact (hu1z1 rfl).elim
              · exact Finset.mem_singleton.mp h2
            have hxu : x ≠ u := fun h ↦ hz1u <| by
              have hval := congrArg Subtype.val h; dsimp [x] at hval; rw [← hval]; simp
            have hyu : y ≠ u := fun h ↦ hz2u <| by
              have hval := congrArg Subtype.val h; dsimp [y] at hval; rw [← hval]; simp
            exact ⟨x, y, hxy, hxu, hyu,
              Finset.not_disjoint_iff.mpr ⟨u₁, hu₁, by simp [x]⟩,
              Finset.not_disjoint_iff.mpr ⟨u₁, hu₁, by simp [y]⟩,
              fun h ↦ (hdisj h).elim, fun _ hne ↦ (hne rfl).elim⟩
          · have hinter_pos : 1 ≤ (u.1 ∩ v.1).card :=
              Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hdisj)
            have hinter_lt : (u.1 ∩ v.1).card < 2 := by
              have hss : u.1 ∩ v.1 ⊂ u.1 := Finset.ssubset_iff_subset_ne.mpr
                ⟨Finset.inter_subset_left, fun heq ↦ huv <| Subtype.ext <|
                  Finset.eq_of_subset_of_card_le (heq ▸ Finset.inter_subset_right)
                    (by rw [u.2, v.2])⟩
              simpa [u.2] using Finset.card_lt_card hss
            have hunion : (u.1 ∪ v.1).card = 3 := by
              have := Finset.card_union_add_card_inter u.1 v.1; rw [u.2, v.2] at this; omega
            obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp (by
              rw [Finset.card_sdiff_of_subset Finset.inter_subset_left, u.2]; omega :
              0 < (u.1 \ (u.1 ∩ v.1)).card)
            obtain ⟨hu₁u, hu₁_not_inter⟩ := Finset.mem_sdiff.mp hu₁
            have hu₁v : u₁ ∉ v.1 := fun h ↦ hu₁_not_inter (Finset.mem_inter.mpr ⟨hu₁u, h⟩)
            obtain ⟨z₁, hz₁, z₂, hz₂, hz12⟩ := Finset.one_lt_card.mp (by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
                Fintype.card_fin, hunion]; omega : 1 < (Finset.univ \ (u.1 ∪ v.1)).card)
            have hz1u : z₁ ∉ u.1 := fun h ↦ (Finset.mem_sdiff.mp hz₁).2 (Finset.mem_union_left _ h)
            have hz2u : z₂ ∉ u.1 := fun h ↦ (Finset.mem_sdiff.mp hz₂).2 (Finset.mem_union_left _ h)
            have hu1z1 : u₁ ≠ z₁ := fun h ↦ hz1u (h ▸ hu₁u)
            have hu1z2 : u₁ ≠ z₂ := fun h ↦ hz2u (h ▸ hu₁u)
            let x : {s : Finset (Fin 5) // s.card = 2} := ⟨{u₁, z₁}, Finset.card_pair hu1z1⟩
            let y : {s : Finset (Fin 5) // s.card = 2} := ⟨{u₁, z₂}, Finset.card_pair hu1z2⟩
            have hxy : x ≠ y := fun h ↦ hz12 <| by
              have hz1y : z₁ ∈ ({u₁, z₂} : Finset (Fin 5)) := by
                have hval := congrArg Subtype.val h; dsimp [x, y] at hval; rw [← hval]; simp
              rcases Finset.mem_insert.mp hz1y with rfl | h2
              · exact (hu1z1 rfl).elim
              · exact Finset.mem_singleton.mp h2
            have hxu : x ≠ u := fun h ↦ hz1u <| by
              have hval := congrArg Subtype.val h; dsimp [x] at hval; rw [← hval]; simp
            have hyu : y ≠ u := fun h ↦ hz2u <| by
              have hval := congrArg Subtype.val h; dsimp [y] at hval; rw [← hval]; simp
            refine ⟨x, y, hxy, hxu, hyu,
              Finset.not_disjoint_iff.mpr ⟨u₁, hu₁u, by simp [x]⟩,
              Finset.not_disjoint_iff.mpr ⟨u₁, hu₁u, by simp [y]⟩,
              fun h ↦ (hdisj h).elim, fun _ _ ↦
              ⟨Finset.disjoint_left.mpr fun w hwv hwx ↦ ?_,
               Finset.disjoint_left.mpr fun w hwv hwy ↦ ?_⟩⟩
            · simp only [x, Finset.mem_insert, Finset.mem_singleton] at hwx
              rcases hwx with rfl | rfl
              · exact hu₁v hwv
              · exact (Finset.mem_sdiff.mp hz₁).2 (Finset.mem_union_right _ hwv)
            · simp only [y, Finset.mem_insert, Finset.mem_singleton] at hwy
              rcases hwy with rfl | rfl
              · exact hu₁v hwv
              · exact (Finset.mem_sdiff.mp hz₂).2 (Finset.mem_union_right _ hwv)
      obtain ⟨x, y, hxy, hxa, hya, hax, hay, hdisj_b, hndisj_b⟩ := hex_pair a b
      have hax_ne : a ≠ x := hxa.symm
      have hay_ne : a ≠ y := hya.symm
      have hpa : petersenDist a x = petersenDist a y := by
        simp [petersenDist, hax_ne, hay_ne, hax, hay]
      by_cases hab_eq : a = b
      · exact ⟨x, y, hxy, hpa, hab_eq ▸ hpa⟩
      · have hb_disj : Disjoint b.1 x.1 ∧ Disjoint b.1 y.1 := by
          by_cases hd : Disjoint a.1 b.1
          · exact hdisj_b hd
          · exact hndisj_b hd hab_eq
        obtain ⟨ub, hub⟩ := Finset.card_pos.mp (by rw [b.2]; omega)
        have hbx_ne : b ≠ x := fun h ↦ Finset.disjoint_left.mp hb_disj.1 hub (h ▸ hub)
        have hby_ne : b ≠ y := fun h ↦ Finset.disjoint_left.mp hb_disj.2 hub (h ▸ hub)
        exact ⟨x, y, hxy, hpa, by simp [petersenDist, hbx_ne, hby_ne, hb_disj.1, hb_disj.2]⟩
    obtain ⟨x, y, hxy, hux, hvx⟩ := hex
    obtain ⟨w, hwS, hdiff⟩ := hS hxy
    have hwab := hab (Finset.mem_coe.mp hwS)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwab
    rcases hwab with rfl | rfl <;> simp [petersen_dist_eq, hux, hvx] at hdiff

/-- **Corollary 5.8** (`main.tex`, lines 526--528): For any `1 ≤ k`, the distance-`k` dimension of
the Petersen graph `kneserGraph (Fin 5) 2` equals `3`. -/
theorem kdim_petersen {k : ℕ} (hk : 1 ≤ k) :
    (kneserGraph (Fin 5) 2).distKDim k = 3 := by
  let _ : Nonempty {s : Finset (Fin 5) // s.card = 2} := ⟨⟨{0, 1}, by decide⟩⟩
  have hdiam : (kneserGraph (Fin 5) 2).ediam ≤ 2 := by
    rw [(kneserGraph (Fin 5) 2).ediam_def]
    exact iSup_le fun p ↦ petersen_edist_le_two p.1 p.2
  rw [(kneserGraph (Fin 5) 2).distKDim_eq_metricDim_of_ediam_le
    (hdiam.trans (by exact_mod_cast show 2 ≤ k + 1 by omega)), dim_petersen]

/-- Explicit graph isomorphism between canonical `SimpleGraph.petersenGraph` (`Subcubic.lean`)
and `kneserGraph (Fin 5) 2`. -/
def petersenGraphIsoKneser : SimpleGraph.petersenGraph ≃g kneserGraph (Fin 5) 2 where
  toFun x := ⟨match x with | (i, false) => {i, i + 2} | (i, true) => {i + 3, i + 4}, by
    rcases x with ⟨i, b⟩; cases b <;> fin_cases i <;> decide⟩
  invFun s :=
    (((List.finRange 5).flatMap fun i ↦ [(i, false), (i, true)]).find? fun x ↦
      decide ((match x with | (i, false) => {i, i + 2} | (i, true) => {i + 3, i + 4}) = s.1)
    ).getD (0, false)
  left_inv x := by rcases x with ⟨i, b⟩; cases b <;> fin_cases i <;> decide
  right_inv s := by
    rcases s with ⟨s, hs⟩
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs
    apply Subtype.ext; revert a b hab; decide
  map_rel_iff' {x y} := by
    rw [kneserGraph_adj_iff_disjoint (by omega) _ _, Finset.disjoint_left, petersenGraph_adj]
    simp only [Equiv.coe_fn_mk]
    rcases x with ⟨i, b₁⟩; rcases y with ⟨j, b₂⟩
    cases b₁ <;> cases b₂ <;> fin_cases i <;> fin_cases j <;> decide

/-- **Theorem 5.7** on canonical `SimpleGraph.petersenGraph`. -/
theorem dim_petersenGraph : SimpleGraph.petersenGraph.metricDim = 3 :=
  petersenGraphIsoKneser.metricDim_eq.trans dim_petersen

/-- **Corollary 5.8** (`main.tex`, lines 526--528) on canonical `SimpleGraph.petersenGraph`. -/
theorem kdim_petersenGraph {k : ℕ} (hk : 1 ≤ k) :
    SimpleGraph.petersenGraph.distKDim k = 3 :=
  (petersenGraphIsoKneser.distKDim_eq k).trans (kdim_petersen hk)

end DiameterTwoClasses


private def joinUnitDist {n : ℕ} (adj : Fin n → Fin n → Prop) [DecidableRel adj]
    (x y : Fin n ⊕ Fin 1) : ℕ :=
  if x = y then 0 else match x, y with
  | .inl u, .inl v => if adj u v then 1 else 2
  | _, _ => 1

private lemma completeJoin_unit_dist_eq {n : ℕ} (hn : 1 ≤ n) {G : SimpleGraph (Fin n)}
    {adj : Fin n → Fin n → Prop} [DecidableRel adj]
    (hadj : ∀ u v, G.Adj u v ↔ adj u v) (x y : Fin n ⊕ Fin 1) :
    (G.completeJoin (⊤ : SimpleGraph (Fin 1))).dist x y = joinUnitDist adj x y := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [completeJoin_dist_eq]; unfold joinUnitDist
  by_cases hxy : x = y
  · simp [hxy]
  · simp only [hxy, ↓reduceIte]
    rcases x with u | ⟨_, _⟩ <;> rcases y with v | ⟨_, _⟩
    · simp only [completeJoin_adj_inl, hadj]
    · simp only [completeJoin_adj_inl_inr, ↓reduceIte]
    · simp only [completeJoin_adj_inr_inl, ↓reduceIte]
    · exact (hxy (by congr 1; ext; omega)).elim

private lemma completeJoin_unit_dist_inl {V : Type*} [Nonempty V] {G : SimpleGraph V}
    (hconn : G.Connected) (u v : V) :
    (G.completeJoin (⊤ : SimpleGraph (Fin 1))).dist (.inl u) (.inl v) = min (G.dist u v) 2 := by
  rw [completeJoin_dist_eq]
  split_ifs with huv hadj
  · injection huv with huv'; subst huv'; simp
  · rw [completeJoin_adj_inl] at hadj; rw [dist_eq_one_iff_adj.mpr hadj]; simp
  · rw [completeJoin_adj_inl] at hadj
    have h1 := hconn.one_lt_dist_of_ne_of_not_adj (fun h ↦ huv (congrArg Sum.inl h)) hadj; omega

private lemma completeJoin_unit_distKDim1_le_metricDim {V : Type*} [Finite V]
    [Nonempty V] {G : SimpleGraph V} (hconn : G.Connected) :
    G.distKDim 1 ≤ (G.completeJoin (⊤ : SimpleGraph (Fin 1))).metricDim := by
  classical
  let W := G.completeJoin (⊤ : SimpleGraph (Fin 1))
  have hWconn := completeJoin_connected G (⊤ : SimpleGraph (Fin 1))
  obtain ⟨S, hScard, hS⟩ := W.exists_finset_card_eq_metricDim
  rw [← hScard]
  let S₀ : Finset V := S.preimage Sum.inl Sum.inl_injective.injOn
  have hres : G.IsDistKResolvingSet 1 (S₀ : Set V) := by
    rw [hconn.isDistKResolvingSet_iff_dist]
    intro u v huv
    obtain ⟨w, hwS, hd⟩ := (hWconn.isMetricGenerator_iff_dist (S : Set _)).mp hS
      (show (Sum.inl u : V ⊕ Fin 1) ≠ .inl v by simp [huv])
    rcases w with m | ⟨_, _⟩
    · refine ⟨m, Finset.mem_coe.mpr (Finset.mem_preimage.mpr hwS), ?_⟩
      rwa [completeJoin_unit_dist_inl hconn, completeJoin_unit_dist_inl hconn] at hd
    · rw [dist_eq_one_iff_adj.mpr (completeJoin_adj_inr_inl G _ _ u),
        dist_eq_one_iff_adj.mpr (completeJoin_adj_inr_inl G _ _ v)] at hd
      exact (hd rfl).elim
  have hsub : S₀.image Sum.inl ⊆ S := fun z hz ↦ by
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_preimage.mp hm
  calc G.distKDim 1 ≤ S₀.card := distKDim_le_of_isDistKResolvingSet hres
    _ = (S₀.image Sum.inl).card := (Finset.card_image_of_injective S₀ Sum.inl_injective).symm
    _ ≤ S.card := Finset.card_le_card hsub

private lemma completeJoin_unit_metricDim_of_deg_le_two {V : Type*} [Fintype V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hdeg : ∀ u : V, (Finset.univ.filter fun m ↦ G.Adj m u).card ≤ 2)
    (hdim3 : 3 ≤ G.distKDim 1) :
    (G.completeJoin (⊤ : SimpleGraph (Fin 1))).metricDim = G.distKDim 1 := by
  classical
  let W := G.completeJoin (⊤ : SimpleGraph (Fin 1))
  have hWconn := completeJoin_connected G (⊤ : SimpleGraph (Fin 1))
  refine le_antisymm ?_ (completeJoin_unit_distKDim1_le_metricDim hconn)
  obtain ⟨S₀, hS₀_card, hS₀_res⟩ := G.exists_finset_card_eq_distKDim 1
  have hnonadj : ∀ u ∉ S₀, ∃ m ∈ S₀, ¬ G.Adj m u := fun u huS₀ ↦ by
    by_contra hall; push Not at hall
    have hsub : S₀ ⊆ Finset.univ.filter fun m ↦ G.Adj m u :=
      fun m hm ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall m hm⟩
    have := (Finset.card_le_card hsub).trans (hdeg u); omega
  have hgen : W.IsMetricGenerator ((S₀.image Sum.inl : Finset (V ⊕ Fin 1)) : Set _) := by
    rw [hWconn.isMetricGenerator_iff_dist]
    intro x y hxy
    rcases x with u | ⟨_, _⟩ <;> rcases y with v | ⟨_, _⟩
    · have huv : u ≠ v := fun h ↦ hxy (congrArg Sum.inl h)
      obtain ⟨m, hm, hd⟩ := (hconn.isDistKResolvingSet_iff_dist 1 (S₀ : Set V)).mp hS₀_res huv
      refine ⟨.inl m, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hm), ?_⟩
      rwa [completeJoin_unit_dist_inl hconn, completeJoin_unit_dist_inl hconn]
    · by_cases huS₀ : u ∈ S₀
      · refine ⟨.inl u, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ huS₀), ?_⟩
        rw [W.dist_self, dist_eq_one_iff_adj.mpr (completeJoin_adj_inl_inr G _ u _)]; omega
      · obtain ⟨m, hm, hnadj⟩ := hnonadj u huS₀
        refine ⟨.inl m, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hm), ?_⟩
        rw [completeJoin_unit_dist_inl hconn,
          dist_eq_one_iff_adj.mpr (completeJoin_adj_inl_inr G _ m _)]
        have h1 := hconn.one_lt_dist_of_ne_of_not_adj (fun h : m = u ↦ huS₀ (h ▸ hm)) hnadj
        omega
    · by_cases hvS₀ : v ∈ S₀
      · refine ⟨.inl v, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hvS₀), ?_⟩
        rw [dist_eq_one_iff_adj.mpr (completeJoin_adj_inl_inr G _ v _), W.dist_self]; omega
      · obtain ⟨m, hm, hnadj⟩ := hnonadj v hvS₀
        refine ⟨.inl m, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hm), ?_⟩
        rw [dist_eq_one_iff_adj.mpr (completeJoin_adj_inl_inr G _ m _),
          completeJoin_unit_dist_inl hconn]
        have h1 := hconn.one_lt_dist_of_ne_of_not_adj (fun h : m = v ↦ hvS₀ (h ▸ hm)) hnadj
        omega
    · exact (hxy (by congr 1; ext; omega)).elim
  exact (metricDim_le_of_isMetricGenerator hgen).trans
    ((Finset.card_image_of_injective S₀ Sum.inl_injective).trans hS₀_card).le

private def wheel6Pair (a b : Fin 6) : (Fin 6 ⊕ Fin 1) × (Fin 6 ⊕ Fin 1) :=
  let d := (b.val + 6 - a.val) % 6
  if d = 1 then (.inl ⟨(a.val + 3) % 6, Nat.mod_lt _ (by omega)⟩,
    .inl ⟨(a.val + 4) % 6, Nat.mod_lt _ (by omega)⟩)
  else if d = 2 then (.inl ⟨(a.val + 1) % 6, Nat.mod_lt _ (by omega)⟩, .inr 0)
  else if d = 3 then (.inl ⟨(a.val + 1) % 6, Nat.mod_lt _ (by omega)⟩,
    .inl ⟨(a.val + 5) % 6, Nat.mod_lt _ (by omega)⟩)
  else if d = 4 then (.inl ⟨(a.val + 5) % 6, Nat.mod_lt _ (by omega)⟩, .inr 0)
  else (.inl ⟨(a.val + 2) % 6, Nat.mod_lt _ (by omega)⟩,
    .inl ⟨(a.val + 3) % 6, Nat.mod_lt _ (by omega)⟩)

/-- **Theorem 5.1**: Metric dimension of the wheel graph
`(cycleGraph n).completeJoin (⊤ : SimpleGraph (Fin 1))` for `3 ≤ n`. -/
theorem dim_wheel {n : ℕ} (hn : 3 ≤ n) :
    ((cycleGraph n).completeJoin (⊤ : SimpleGraph (Fin 1))).metricDim =
      if n = 3 ∨ n = 6 then 3 else (2 * n + 2) / 5 := by
  classical
  let W := (cycleGraph n).completeJoin (⊤ : SimpleGraph (Fin 1))
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hconn := cycleGraph_connected (by omega : 1 ≤ n)
  have hWconn := completeJoin_connected (cycleGraph n) (⊤ : SimpleGraph (Fin 1))
  have hdeg : ∀ u : Fin n, (Finset.univ.filter fun m ↦ (cycleGraph n).Adj m u).card ≤ 2 := by
    intro u
    have hsub : (Finset.univ.filter fun m ↦ (cycleGraph n).Adj m u) ⊆
        {finAddNat u 1, finAddNat u (n - 1)} := by
      intro m hm; have hd1 := cycDist_eq_one_of_adj (Finset.mem_filter.mp hm).2
      have hne : m ≠ u := fun h ↦ by subst h; simp [cycDist_self] at hd1
      have hsym := cycFwd_add_symm hne; rw [cycDist_def] at hd1
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases h1 : cycFwd u m = 1
      · exact Or.inl (by rw [← finAddNat_cycFwd u m, h1])
      · exact Or.inr (by rw [← finAddNat_cycFwd u m]; congr 1; omega)
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  by_cases hn7 : 7 ≤ n
  · rw [ite_eq_right (by omega),
      completeJoin_unit_metricDim_of_deg_le_two hconn hdeg (by rw [adim_c (by omega)]; omega),
      adim_c (by omega)]
  · have hadj_c : ∀ u v : Fin n,
        (cycleGraph n).Adj u v ↔ (v.val + n - u.val) % n = 1 ∨ (u.val + n - v.val) % n = 1 := by
      intro u v; constructor
      · intro h; have hd1 := cycDist_eq_one_of_adj h
        rw [cycDist_def, cycFwd_def, cycFwd_def] at hd1; omega
      · intro h; have hne : u ≠ v := fun he ↦ by subst he; simp [Nat.mod_self] at h
        have hs := cycFwd_add_symm hne; rw [cycFwd_def, cycFwd_def] at hs
        have hd1 : (cycleGraph n).dist u v = 1 := by
          rw [cycleGraph_dist_eq hn, cycDist_def, cycFwd_def, cycFwd_def]; omega
        exact dist_eq_one_iff_adj.mp hd1
    interval_cases n
    · rw [ite_eq_left (Or.inl rfl)]
      refine le_antisymm ?_ ?_
      · let S : Finset (Fin 3 ⊕ Fin 1) := {.inl 0, .inl 1, .inl 2}
        have hgen : W.IsMetricGenerator (S : Set _) := by
          rw [hWconn.isMetricGenerator_iff_dist]
          simp only [completeJoin_unit_dist_eq (by omega) hadj_c]; decide
        exact (metricDim_le_of_isMetricGenerator hgen).trans Finset.card_le_three
      · obtain ⟨S, hScard, hS⟩ := W.exists_finset_card_eq_metricDim
        rw [← hScard]; by_contra hlt
        have hcard_sdiff : (Finset.univ \ S).card ≥ 2 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]; simp; omega
        obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hcard_sdiff
        obtain ⟨w, hwS, hd⟩ := (hWconn.isMetricGenerator_iff_dist (S : Set _)).mp hS hxy
        have hwx : w ≠ x := fun h ↦ (Finset.mem_sdiff.mp hx).2 (h ▸ hwS)
        have hwy : w ≠ y := fun h ↦ (Finset.mem_sdiff.mp hy).2 (h ▸ hwS)
        simp only [completeJoin_unit_dist_eq (by omega) hadj_c] at hd
        have hex3 : ∀ w x y : Fin 3 ⊕ Fin 1, x ≠ y → w ≠ x → w ≠ y →
            joinUnitDist (fun u v : Fin 3 ↦ (v.val + 3 - u.val) % 3 = 1 ∨
              (u.val + 3 - v.val) % 3 = 1) w x =
            joinUnitDist (fun u v : Fin 3 ↦ (v.val + 3 - u.val) % 3 = 1 ∨
              (u.val + 3 - v.val) % 3 = 1) w y := by decide
        exact hd (hex3 w x y hxy hwx hwy)
    · rw [ite_eq_right (by omega)]
      refine le_antisymm ?_ ?_
      · let S : Finset (Fin 4 ⊕ Fin 1) := {.inl 0, .inl 1}
        have hgen : W.IsMetricGenerator (S : Set _) := by
          rw [hWconn.isMetricGenerator_iff_dist]
          simp only [completeJoin_unit_dist_eq (by omega) hadj_c]; decide
        exact (metricDim_le_of_isMetricGenerator hgen).trans Finset.card_le_two
      · calc 2 = (cycleGraph 4).distKDim 1 := by rw [adim_c le_rfl]
          _ ≤ W.metricDim := completeJoin_unit_distKDim1_le_metricDim hconn
    · rw [ite_eq_right (by omega)]
      refine le_antisymm ?_ ?_
      · let S : Finset (Fin 5 ⊕ Fin 1) := {.inl 0, .inl 1}
        have hgen : W.IsMetricGenerator (S : Set _) := by
          rw [hWconn.isMetricGenerator_iff_dist]
          simp only [completeJoin_unit_dist_eq (by omega) hadj_c]; decide
        exact (metricDim_le_of_isMetricGenerator hgen).trans Finset.card_le_two
      · calc 2 = (cycleGraph 5).distKDim 1 := by rw [adim_c (by omega)]
          _ ≤ W.metricDim := completeJoin_unit_distKDim1_le_metricDim hconn
    · rw [ite_eq_left (Or.inr rfl)]
      refine le_antisymm ?_ ?_
      · let S : Finset (Fin 6 ⊕ Fin 1) := {.inl 0, .inl 2, .inr 0}
        have hgen : W.IsMetricGenerator (S : Set _) := by
          rw [hWconn.isMetricGenerator_iff_dist]
          simp only [completeJoin_unit_dist_eq (by omega) hadj_c]; decide
        exact (metricDim_le_of_isMetricGenerator hgen).trans Finset.card_le_three
      · obtain ⟨S, hScard, hS⟩ := W.exists_finset_card_eq_metricDim
        rw [← hScard]; by_contra hlt
        let S₀ : Finset (Fin 6) := S.preimage Sum.inl Sum.inl_injective.injOn
        have hres : (cycleGraph 6).IsDistKResolvingSet 1 (S₀ : Set (Fin 6)) := by
          rw [hconn.isDistKResolvingSet_iff_dist]; intro u v huv
          obtain ⟨w, hwS, hd⟩ := (hWconn.isMetricGenerator_iff_dist (S : Set _)).mp hS
            (show (Sum.inl u : Fin 6 ⊕ Fin 1) ≠ .inl v by simp [huv])
          rcases w with m | ⟨_, _⟩
          · refine ⟨m, Finset.mem_coe.mpr (Finset.mem_preimage.mpr hwS), ?_⟩
            rwa [completeJoin_unit_dist_inl hconn, completeJoin_unit_dist_inl hconn] at hd
          · rw [dist_eq_one_iff_adj.mpr (completeJoin_adj_inr_inl _ _ _ u),
              dist_eq_one_iff_adj.mpr (completeJoin_adj_inr_inl _ _ _ v)] at hd
            exact (hd rfl).elim
        have hsub_img : S₀.image (Sum.inl : Fin 6 → Fin 6 ⊕ Fin 1) ⊆ S := fun z hz ↦ by
          obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hz
          exact Finset.mem_preimage.mp hm
        have hS₀_card : S₀.card = 2 := by
          have h1 : 2 ≤ S₀.card := calc 2 = (cycleGraph 6).distKDim 1 := by rw [adim_c (by omega)]
            _ ≤ S₀.card := distKDim_le_of_isDistKResolvingSet hres
          have h2 : S₀.card ≤ S.card := by
            rw [← Finset.card_image_of_injective S₀
              (Sum.inl_injective : Function.Injective (Sum.inl : Fin 6 → Fin 6 ⊕ Fin 1))]
            exact Finset.card_le_card hsub_img
          omega
        have hsub_S : S ⊆ S₀.image (Sum.inl : Fin 6 → Fin 6 ⊕ Fin 1) := by
          refine (Finset.eq_of_subset_of_card_le hsub_img ?_).symm.subset
          rw [Finset.card_image_of_injective S₀
            (Sum.inl_injective : Function.Injective (Sum.inl : Fin 6 → Fin 6 ⊕ Fin 1))]; omega
        obtain ⟨u, v, huv, hS₀_eq⟩ := Finset.card_eq_two.mp hS₀_card
        have hS_eq : S = {.inl u, .inl v} := by
          refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_)
            (Finset.card_le_two.trans (by
              have : S₀.card ≤ S.card := by
                rw [← Finset.card_image_of_injective S₀
                  (Sum.inl_injective : Function.Injective (Sum.inl : Fin 6 → Fin 6 ⊕ Fin 1))]
                exact Finset.card_le_card hsub_img
              omega))
          obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp (hsub_S hz)
          rw [hS₀_eq] at hm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl <;> simp
        rw [hWconn.isMetricGenerator_iff_dist] at hS
        have hex : ∀ a b : Fin 6, a ≠ b →
            let p := wheel6Pair a b
            p.1 ≠ p.2 ∧
              joinUnitDist (fun p q : Fin 6 ↦ (q.val + 6 - p.val) % 6 = 1 ∨
                (p.val + 6 - q.val) % 6 = 1) (.inl a) p.1 =
              joinUnitDist (fun p q : Fin 6 ↦ (q.val + 6 - p.val) % 6 = 1 ∨
                (p.val + 6 - q.val) % 6 = 1) (.inl a) p.2 ∧
              joinUnitDist (fun p q : Fin 6 ↦ (q.val + 6 - p.val) % 6 = 1 ∨
                (p.val + 6 - q.val) % 6 = 1) (.inl b) p.1 =
              joinUnitDist (fun p q : Fin 6 ↦ (q.val + 6 - p.val) % 6 = 1 ∨
                (p.val + 6 - q.val) % 6 = 1) (.inl b) p.2 := by decide
        obtain ⟨hxy, hux, hvx⟩ := hex u v huv
        obtain ⟨w, hwS, hd⟩ := hS hxy
        rw [Finset.mem_coe, hS_eq] at hwS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
        simp only [completeJoin_unit_dist_eq (by omega) hadj_c] at hd
        rcases hwS with rfl | rfl
        · exact hd hux
        · exact hd hvx

private def fan6Pair : Fin 6 ⊕ Fin 1 → Fin 6 ⊕ Fin 1 → (Fin 6 ⊕ Fin 1) × (Fin 6 ⊕ Fin 1)
  | .inr _, .inl u | .inl u, .inr _ =>
      if u.val ≤ 2 then (.inl 4, .inl 5) else (.inl 0, .inl 1)
  | .inr _, .inr _ => (.inl 0, .inl 1)
  | .inl u, .inl v =>
      let lo := min u.val v.val; let hi := max u.val v.val
      if h : hi = lo + 2 then
        have := u.isLt; have := v.isLt
        (.inl ⟨lo + 1, by dsimp only [lo, hi] at *; omega⟩, .inr 0)
      else if lo = 0 then (if hi ≤ 1 then (.inl 3, .inl 4)
        else if hi = 3 then (.inl 2, .inl 4)
        else if hi = 4 then (.inl 3, .inl 5) else (.inl 2, .inl 3))
      else if lo = 1 then (if hi ≤ 2 then (.inl 4, .inl 5)
        else (.inl 0, .inl 2))
      else if lo = 2 ∧ hi = 5 then (.inl 1, .inl 3)
      else if lo = 2 then (.inl 0, .inl 5)
      else (.inl 0, .inl 1)

/-- **Theorem 5.2**: Metric dimension of the fan graph
`(pathGraph n).completeJoin (⊤ : SimpleGraph (Fin 1))` for `1 ≤ n`. -/
theorem dim_fan {n : ℕ} (hn : 1 ≤ n) :
    ((pathGraph n).completeJoin (⊤ : SimpleGraph (Fin 1))).metricDim =
      if n = 1 then 1 else if n = 2 ∨ n = 3 then 2 else if n = 6 then 3 else (2 * n + 2) / 5 := by
  let W := (pathGraph n).completeJoin (⊤ : SimpleGraph (Fin 1))
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hWconn := completeJoin_connected (pathGraph n) (⊤ : SimpleGraph (Fin 1))
  by_cases hn7 : 7 ≤ n
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    have hconn : (pathGraph n).Connected := by
      have heq : n - 1 + 1 = n := by omega
      rw [← heq]; exact connected_pathGraph_add_one _
    have hdeg : ∀ u : Fin n, (Finset.univ.filter fun m ↦ (pathGraph n).Adj m u).card ≤ 2 := by
      intro u
      have hsub : (Finset.univ.filter fun m ↦ (pathGraph n).Adj m u) ⊆
          {⟨u.val - 1, by omega⟩, ⟨min (u.val + 1) (n - 1), by omega⟩} := by
        intro m hm; have hadj := pathGraph_adj.mp (Finset.mem_filter.mp hm).2
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    rw [completeJoin_unit_metricDim_of_deg_le_two hconn hdeg (by rw [adim_p (by omega)]; omega),
      adim_p (by omega)]
  · have hadj_p : ∀ u v : Fin n,
        (pathGraph n).Adj u v ↔ u.val + 1 = v.val ∨ v.val + 1 = u.val := fun u v ↦ by
      rw [pathGraph_adj]
    have hnot_le1 : ∀ {m : ℕ} (hm1 : 1 ≤ m) {W' : SimpleGraph (Fin m ⊕ Fin 1)}, W'.Connected →
        (∀ w : Fin m ⊕ Fin 1, ∃ x y : Fin m ⊕ Fin 1, x ≠ y ∧
          joinUnitDist (fun u v : Fin m ↦ u.val + 1 = v.val ∨ v.val + 1 = u.val) w x =
          joinUnitDist (fun u v : Fin m ↦ u.val + 1 = v.val ∨ v.val + 1 = u.val) w y) →
        ∀ S : Finset (Fin m ⊕ Fin 1),
          (∀ u v, (pathGraph m).Adj u v ↔ u.val + 1 = v.val ∨ v.val + 1 = u.val) →
          W' = (pathGraph m).completeJoin (⊤ : SimpleGraph (Fin 1)) →
          W'.IsMetricGenerator (S : Set _) → 2 ≤ S.card := by
      intro m hm1 W' hWc hex S ha hW' hS; by_contra hlt
      obtain ⟨w, hw⟩ := Finset.card_le_one_iff_subset_singleton.mp (show S.card ≤ 1 by omega)
      obtain ⟨x, y, hxy, hwd⟩ := hex w
      obtain ⟨z, hzS, hd⟩ := (hWc.isMetricGenerator_iff_dist (S : Set _)).mp hS hxy
      have hzw := Finset.mem_singleton.mp (hw (Finset.mem_coe.mp hzS)); subst hzw
      subst hW'; simp only [completeJoin_unit_dist_eq hm1 ha] at hd; exact hd hwd
    interval_cases n
    · rw [ite_eq_left rfl]
      refine le_antisymm ?_ ?_
      · let S : Finset (Fin 1 ⊕ Fin 1) := {.inl 0}
        have hgen : W.IsMetricGenerator (S : Set _) := by
          rw [hWconn.isMetricGenerator_iff_dist]
          simp only [completeJoin_unit_dist_eq (by omega) hadj_p]; decide
        exact (metricDim_le_of_isMetricGenerator hgen).trans_eq (Finset.card_singleton _)
      · obtain ⟨S, hScard, hS⟩ := W.exists_finset_card_eq_metricDim
        rw [← hScard]; by_contra hlt
        have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
        obtain ⟨w, hwS, _⟩ := (hWconn.isMetricGenerator_iff_dist (S : Set _)).mp hS
          (show (Sum.inl 0 : Fin 1 ⊕ Fin 1) ≠ .inr 0 by simp)
        rw [hS0] at hwS; simp at hwS
    · rw [ite_eq_right (by omega), ite_eq_left (Or.inl rfl)]
      refine le_antisymm ?_ ?_
      · let S : Finset (Fin 2 ⊕ Fin 1) := {.inl 0, .inl 1}
        have hgen : W.IsMetricGenerator (S : Set _) := by
          rw [hWconn.isMetricGenerator_iff_dist]
          simp only [completeJoin_unit_dist_eq (by omega) hadj_p]; decide
        exact (metricDim_le_of_isMetricGenerator hgen).trans Finset.card_le_two
      · obtain ⟨S, hScard, hS⟩ := W.exists_finset_card_eq_metricDim
        rw [← hScard]; exact hnot_le1 (by omega) hWconn (by decide) S hadj_p rfl hS
    · rw [ite_eq_right (by omega), ite_eq_left (Or.inr rfl)]
      refine le_antisymm ?_ ?_
      · let S : Finset (Fin 3 ⊕ Fin 1) := {.inl 0, .inl 1}
        have hgen : W.IsMetricGenerator (S : Set _) := by
          rw [hWconn.isMetricGenerator_iff_dist]
          simp only [completeJoin_unit_dist_eq (by omega) hadj_p]; decide
        exact (metricDim_le_of_isMetricGenerator hgen).trans Finset.card_le_two
      · obtain ⟨S, hScard, hS⟩ := W.exists_finset_card_eq_metricDim
        rw [← hScard]; exact hnot_le1 (by omega) hWconn (by decide) S hadj_p rfl hS
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      refine le_antisymm ?_ ?_
      · let S : Finset (Fin 4 ⊕ Fin 1) := {.inl 0, .inl 1}
        have hgen : W.IsMetricGenerator (S : Set _) := by
          rw [hWconn.isMetricGenerator_iff_dist]
          simp only [completeJoin_unit_dist_eq (by omega) hadj_p]; decide
        exact (metricDim_le_of_isMetricGenerator hgen).trans Finset.card_le_two
      · obtain ⟨S, hScard, hS⟩ := W.exists_finset_card_eq_metricDim
        rw [← hScard]; exact hnot_le1 (by omega) hWconn (by decide) S hadj_p rfl hS
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      refine le_antisymm ?_ ?_
      · let S : Finset (Fin 5 ⊕ Fin 1) := {.inl 0, .inl 4}
        have hgen : W.IsMetricGenerator (S : Set _) := by
          rw [hWconn.isMetricGenerator_iff_dist]
          simp only [completeJoin_unit_dist_eq (by omega) hadj_p]; decide
        exact (metricDim_le_of_isMetricGenerator hgen).trans Finset.card_le_two
      · obtain ⟨S, hScard, hS⟩ := W.exists_finset_card_eq_metricDim
        rw [← hScard]; exact hnot_le1 (by omega) hWconn (by decide) S hadj_p rfl hS
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
      refine le_antisymm ?_ ?_
      · let S : Finset (Fin 6 ⊕ Fin 1) := {.inl 0, .inl 2, .inl 4}
        have hgen : W.IsMetricGenerator (S : Set _) := by
          rw [hWconn.isMetricGenerator_iff_dist]
          simp only [completeJoin_unit_dist_eq (by omega) hadj_p]; decide
        exact (metricDim_le_of_isMetricGenerator hgen).trans Finset.card_le_three
      · obtain ⟨S, hScard, hS⟩ := W.exists_finset_card_eq_metricDim
        rw [← hScard]; by_contra hlt
        have hsub2 : ∃ a b : Fin 6 ⊕ Fin 1, S ⊆ {a, b} := by
          rcases Finset.eq_empty_or_nonempty S with rfl | ⟨a, ha⟩
          · exact ⟨.inl 0, .inl 0, Finset.empty_subset _⟩
          · have he : (S.erase a).card ≤ 1 := by rw [Finset.card_erase_of_mem ha]; omega
            obtain ⟨b, hb⟩ := Finset.card_le_one_iff_subset_singleton.mp he
            refine ⟨a, b, fun x hx ↦ ?_⟩
            by_cases hxa : x = a
            · simp [hxa]
            · simp [Finset.mem_singleton.mp (hb (Finset.mem_erase.mpr ⟨hxa, hx⟩))]
        obtain ⟨a, b, hab⟩ := hsub2
        rw [hWconn.isMetricGenerator_iff_dist] at hS
        have hex : ∀ a b : Fin 6 ⊕ Fin 1,
            let p := fan6Pair a b
            p.1 ≠ p.2 ∧
              joinUnitDist (fun u v : Fin 6 ↦ u.val + 1 = v.val ∨ v.val + 1 = u.val) a p.1 =
              joinUnitDist (fun u v : Fin 6 ↦ u.val + 1 = v.val ∨ v.val + 1 = u.val) a p.2 ∧
              joinUnitDist (fun u v : Fin 6 ↦ u.val + 1 = v.val ∨ v.val + 1 = u.val) b p.1 =
              joinUnitDist (fun u v : Fin 6 ↦ u.val + 1 = v.val ∨ v.val + 1 = u.val) b p.2 := by
          decide
        obtain ⟨hxy, hax, hbx⟩ := hex a b
        obtain ⟨w, hwS, hd⟩ := hS hxy
        have hwab := hab (Finset.mem_coe.mp hwS)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwab
        simp only [completeJoin_unit_dist_eq (by omega) hadj_p] at hd
        rcases hwab with rfl | rfl
        · exact hd hax
        · exact hd hbx

/-- **Corollary 5.3**: Distance-`k` dimension (`1 ≤ k`) of the wheel
graph `(cycleGraph n).completeJoin (⊤ : SimpleGraph (Fin 1))` for `3 ≤ n`. -/
theorem cor_wheel1 {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) :
    ((cycleGraph n).completeJoin (⊤ : SimpleGraph (Fin 1))).distKDim k =
      if n = 3 ∨ n = 6 then 3 else (2 * n + 2) / 5 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [completeJoin_distKDim_eq_metricDim (cycleGraph n) (⊤ : SimpleGraph (Fin 1)) hk, dim_wheel hn]

/-- **Corollary 5.4**: Distance-`k` dimension (`1 ≤ k`) of the fan graph
`(pathGraph n).completeJoin (⊤ : SimpleGraph (Fin 1))` for `1 ≤ n`. -/
theorem cor_fan1 {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ((pathGraph n).completeJoin (⊤ : SimpleGraph (Fin 1))).distKDim k =
      if n = 1 then 1 else if n = 2 ∨ n = 3 then 2 else if n = 6 then 3 else (2 * n + 2) / 5 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [completeJoin_distKDim_eq_metricDim (pathGraph n) (⊤ : SimpleGraph (Fin 1)) hk, dim_fan hn]

/-- Explicit graph isomorphism between canonical `SimpleGraph.wheelGraph n`
(`VertexSpan.Metric`) and `(cycleGraph n).completeJoin (⊤ : SimpleGraph (Fin 1))`. -/
def wheelGraphIsoCompleteJoin (n : ℕ) :
    SimpleGraph.wheelGraph n ≃g (cycleGraph n).completeJoin (⊤ : SimpleGraph (Fin 1)) where
  toFun
    | none => .inr 0
    | some i => .inl i
  invFun
    | .inl i => some i
    | .inr _ => none
  left_inv
    | none => rfl
    | some _ => rfl
  right_inv
    | .inl _ => rfl
    | .inr j => by fin_cases j; rfl
  map_rel_iff' := by
    rintro (_ | i) (_ | j) <;> simp

/-- **Theorem 5.1** on canonical `SimpleGraph.wheelGraph n`. -/
theorem dim_wheelGraph {n : ℕ} (hn : 3 ≤ n) :
    (SimpleGraph.wheelGraph n).metricDim =
      if n = 3 ∨ n = 6 then 3 else (2 * n + 2) / 5 :=
  (wheelGraphIsoCompleteJoin n).metricDim_eq.trans (dim_wheel hn)

/-- **Corollary 5.3** on canonical `SimpleGraph.wheelGraph n`. -/
theorem cor_wheelGraph {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) :
    (SimpleGraph.wheelGraph n).distKDim k =
      if n = 3 ∨ n = 6 then 3 else (2 * n + 2) / 5 :=
  ((wheelGraphIsoCompleteJoin n).distKDim_eq k).trans (cor_wheel1 hn hk)

end DistanceFormulas

end Papers.arxiv_2106_08303
