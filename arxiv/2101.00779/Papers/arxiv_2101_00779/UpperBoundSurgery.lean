module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Matija Bucić and Amir Khamseh,
"The (t-1)-chromatic Ramsey number for paths", arXiv:2101.00779 (v2),
https://arxiv.org/abs/2101.00779. Original paper copyright (c) 2021 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2101_00779.UpperBoundReductions

import PaperLib.Combinatorics.Ramsey.PathRamsey
import Mathlib.Algebra.BigOperators.Fin

/-!
# Path/Cycle Surgery and Maximum-Degree Rotation Forcing

Graph-surgery helpers and the four core inductive forcing theorems (`claim_removal_aux`,
`claim_induction_aux`, `claim_cycle_aux`, `claim_max_degree_aux`) from Subsection 3.2 of
Matija Bucić and Amir Khamseh, *The $(t-1)$-chromatic Ramsey number for paths*
(`arXiv:2101.00779v2`).
-/

public section

namespace Papers.arxiv_2101_00779

open SimpleGraph

/-! ### 1. Induced Color-Merging and Path/Cycle Surgery Helpers -/

private lemma fin_zero_le {t : ℕ} (ht : 1 ≤ t) (i : Fin t) : (⟨0, ht⟩ : Fin t) ≤ i :=
  Fin.le_iff_val_le_val.mpr (Nat.zero_le i.val)

private lemma fin_le_last {t : ℕ} (ht : 1 ≤ t) (i : Fin t) :
    i ≤ ⟨t - 1, Nat.sub_lt ht Nat.zero_lt_one⟩ :=
  Fin.le_iff_val_le_val.mpr (by dsimp; omega)

private lemma adj_of_ne_of_not_compl_adj {V : Type*} {G : SimpleGraph V} {u v : V}
    (hne : u ≠ v) (hnot : ¬ Gᶜ.Adj u v) : G.Adj u v := by
  by_contra h; exact hnot ⟨hne, h⟩

private lemma labelGraph_le_compl_of_ne {V : Type*} {t : ℕ} (C : TopEdgeLabeling V (Fin t))
    {i j : Fin t} (hij : i ≠ j) : C.labelGraph j ≤ (C.labelGraph i)ᶜ := by
  intro u v hadj; obtain ⟨hne, hget⟩ := (TopEdgeLabeling.labelGraph_adj u v).mp hadj
  rw [compl_adj, TopEdgeLabeling.labelGraph_adj, not_exists]
  exact ⟨hne, fun _ hi ↦ hij (hi.symm.trans hget)⟩

/-- Pigeonhole color-avoiding containment on an induced vertex subset `S`: if `2 ≤ t` and
`pathChromaticRamsey f ≤ S.card`, then some color class complement `(C.labelGraph i)ᶜ` induced on
`S` contains `pathGraph (f i)`. -/
theorem exists_fin_isContained_induce_compl {V : Type*} {t : ℕ} (ht : 2 ≤ t)
    {f : Fin t → ℕ} (C : TopEdgeLabeling V (Fin t)) {S : Finset V}
    (hS : pathChromaticRamsey f ≤ S.card) :
    ∃ i : Fin t, pathGraph (f i) ⊑ ((C.labelGraph i)ᶜ).induce (S : Set V) := by
  have htop : (⊤ : SimpleGraph (Fin S.card)).IsAvoidColorRamsey (fun i ↦ pathGraph (f i)) :=
    (pathChromaticRamsey_le_iff (by simp; omega)).mp hS
  have htopS : (⊤ : SimpleGraph (S : Set V)).IsAvoidColorRamsey (fun i ↦ pathGraph (f i)) :=
    (Iso.completeGraph (Finset.equivFin S).symm).isContained.isAvoidColorRamsey htop
  obtain ⟨i, hi⟩ := isAvoidColorRamsey_top_iff.mp htopS
    (C.pullback (Function.Embedding.subtype (· ∈ (S : Set V))))
  refine ⟨i, hi.mono_right fun u v huv ↦ ?_⟩
  rw [compl_adj, TopEdgeLabeling.labelGraph_adj, not_exists] at huv
  change ((C.labelGraph i)ᶜ).Adj u.1 v.1
  rw [compl_adj, TopEdgeLabeling.labelGraph_adj, not_exists]
  exact ⟨Subtype.coe_ne_coe.mpr huv.1, fun _ hget ↦ huv.2 huv.1 hget⟩

/-- Restricted pigeonhole color-avoiding containment avoiding color `j`: if `3 ≤ t` and the
`(t - 1)`-color path Ramsey number of `f` restricted to `{i // i ≠ j}` is at most `S.card`, then
some `i ≠ j` satisfies `pathGraph (f i) ⊑ ((C.labelGraph i)ᶜ).induce (S : Set V)`. -/
theorem exists_subtype_ne_isContained_induce_compl {V : Type*} {t : ℕ} (ht : 3 ≤ t)
    {f : Fin t → ℕ} (C : TopEdgeLabeling V (Fin t)) {S : Finset V} (j : Fin t)
    (hS : pathChromaticRamsey
        (fun r : Fin (t - 1) ↦ f (finPredOrderIsoSubtypeNe (Nat.one_le_of_lt ht) j r).1) ≤
      S.card) :
    ∃ i : Fin t, i ≠ j ∧ pathGraph (f i) ⊑ ((C.labelGraph i)ᶜ).induce (S : Set V) := by
  rw [← pathChromaticRamsey_subtype_ne_eq (Nat.one_le_of_lt ht) j f] at hS
  have hcard_sub : 2 ≤ Nat.card {i : Fin t // i ≠ j} := by
    rw [Nat.card_congr (finPredOrderIsoSubtypeNe (Nat.one_le_of_lt ht) j).symm.toEquiv,
      Nat.card_fin]; omega
  have htop : (⊤ : SimpleGraph (Fin S.card)).IsAvoidColorRamsey
      (fun x : {i : Fin t // i ≠ j} ↦ pathGraph (f x.1)) :=
    (pathChromaticRamsey_le_iff hcard_sub).mp hS
  have htopS : (⊤ : SimpleGraph (S : Set V)).IsAvoidColorRamsey
      (fun x : {i : Fin t // i ≠ j} ↦ pathGraph (f x.1)) :=
    (Iso.completeGraph (Finset.equivFin S).symm).isContained.isAvoidColorRamsey htop
  let x₀ : {i : Fin t // i ≠ j} := finPredOrderIsoSubtypeNe (Nat.one_le_of_lt ht) j ⟨0, by omega⟩
  let π : Fin t → {i : Fin t // i ≠ j} := fun c ↦ if hc : c = j then x₀ else ⟨c, hc⟩
  obtain ⟨x, hx⟩ := isAvoidColorRamsey_top_iff.mp htopS
    ((C.pullback (Function.Embedding.subtype (· ∈ (S : Set V)))).compRight π)
  refine ⟨x.1, x.2, hx.mono_right fun u v huv ↦ ?_⟩
  rw [compl_adj, TopEdgeLabeling.labelGraph_adj, not_exists] at huv
  change ((C.labelGraph x.1)ᶜ).Adj u.1 v.1
  rw [compl_adj, TopEdgeLabeling.labelGraph_adj, not_exists]
  refine ⟨Subtype.coe_ne_coe.mpr huv.1, fun hne hget ↦ huv.2 huv.1 ?_⟩
  change π (C.get u.1 v.1 hne) = x; rw [hget]; simp [π, x.2]

private def reverseCopy {V : Type*} {H : SimpleGraph V} {k : ℕ}
    (p : Copy (pathGraph k) H) : Copy (pathGraph k) H where
  toHom := ⟨fun i ↦ p ⟨k - 1 - i.val, by omega⟩, fun {x y} hxy ↦ by
    rw [pathGraph_adj] at hxy; exact p.toHom.map_adj (by rw [pathGraph_adj]; simp only; omega)⟩
  injective' x y hxy := Fin.ext (by
    have hEq : k - 1 - x.val = k - 1 - y.val := congrArg Fin.val (p.injective hxy); omega)

@[simp]
private lemma reverseCopy_apply {V : Type*} {H : SimpleGraph V} {k : ℕ}
    (p : Copy (pathGraph k) H) (i : Fin k) : reverseCopy p i = p ⟨k - 1 - i.val, by omega⟩ := rfl

private def prependCopy {V : Type*} {H : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    (p : Copy (pathGraph k) H) {w : V} (hw : ∀ i : Fin k, p i ≠ w)
    (hadj : H.Adj w (p ⟨0, hk⟩)) : Copy (pathGraph (k + 1)) H where
  toHom := ⟨fun i ↦ if _ : i.val = 0 then w else p ⟨i.val - 1, by omega⟩, fun {x y} hxy ↦ by
    rw [pathGraph_adj] at hxy; rcases hxy with hxy | hyx
    · by_cases hx : x.val = 0
      · simp only [hx, ↓reduceDIte, show y.val =
        1 by omega, Nat.one_ne_zero, Nat.sub_self]; exact hadj
      · simp only [hx, show y.val ≠ 0 by omega, ↓reduceDIte]
        exact p.toHom.map_adj (by rw [pathGraph_adj]; simp only; omega)
    · by_cases hy : y.val = 0
      · simp only [hy, ↓reduceDIte, show x.val = 1 by omega, Nat.one_ne_zero, Nat.sub_self]
        exact hadj.symm
      · simp only [hy, show x.val ≠ 0 by omega, ↓reduceDIte]
        exact p.toHom.map_adj (by rw [pathGraph_adj]; simp only; omega)⟩
  injective' x y hxy := by
    dsimp at hxy
    by_cases hx : x.val = 0 <;> by_cases hy : y.val = 0 <;> simp only [hx, hy] at hxy
    · exact Fin.ext (hx.trans hy.symm)
    · exact absurd hxy.symm (hw _)
    · exact absurd hxy (hw _)
    · have hEq : x.val - 1 = y.val - 1 := congrArg Fin.val (p.injective hxy)
      exact Fin.ext (by omega)

@[simp]
private lemma prependCopy_apply {V : Type*} {H : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    (p : Copy (pathGraph k) H) {w : V} (hw : ∀ i : Fin k, p i ≠ w)
    (hadj : H.Adj w (p ⟨0, hk⟩)) (i : Fin (k + 1)) :
    prependCopy hk p hw hadj i = if _ : i.val = 0 then w else p ⟨i.val - 1, by omega⟩ := rfl

private lemma prependTwoCopy {V : Type*} {H : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    (p : Copy (pathGraph k) H) {u v : V} (huv : u ≠ v)
    (hu : ∀ i : Fin k, p i ≠ u) (hv : ∀ i : Fin k, p i ≠ v)
    (hadj_uv : H.Adj u v) (hadj_v0 : H.Adj v (p ⟨0, hk⟩)) : pathGraph (k + 2) ⊑ H := by
  let p₁ := prependCopy hk p hv hadj_v0
  have hu₁ : ∀ i : Fin (k + 1), p₁ i ≠ u := fun i ↦ by
    by_cases hi : i.val = 0 <;> [simp [p₁, hi, huv.symm]; simp [p₁, hi, hu _]]
  exact (prependCopy (by omega) p₁ hu₁ (by simpa [p₁] using hadj_uv)).isContained

private lemma appendEndsCopy {V : Type*} {H : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    (p : Copy (pathGraph k) H) {u v : V} (huv : u ≠ v)
    (hu : ∀ i : Fin k, p i ≠ u) (hv : ∀ i : Fin k, p i ≠ v)
    (hadj0 : H.Adj u (p ⟨0, hk⟩)) (hadjk : H.Adj (p ⟨k - 1, by omega⟩) v) :
    pathGraph (k + 2) ⊑ H := by
  let p₂ := reverseCopy (prependCopy hk p hu hadj0)
  have hv₂ : ∀ j : Fin (k + 1), p₂ j ≠ v := fun j ↦ by
    simp only [p₂, reverseCopy_apply, prependCopy_apply]; split_ifs <;> [exact huv; exact hv _]
  have hp₂0 : p₂ ⟨0, by omega⟩ = p ⟨k - 1, by omega⟩ := by
    simp only [p₂, reverseCopy_apply, prependCopy_apply, show k + 1 - 1 - 0 ≠ 0 by omega,
      ↓reduceDIte]; congr 1
  exact (prependCopy (by omega) p₂ hv₂ (hp₂0 ▸ hadjk.symm)).isContained

private lemma closeCycleCopy {V : Type*} {H : SimpleGraph V} {k : ℕ}
    (hk : 2 ≤ k) (p : Copy (pathGraph k) H) {x : V} (hx : ∀ i : Fin k, p i ≠ x)
    (h0 : H.Adj x (p ⟨0, by omega⟩)) (hk1 : H.Adj x (p ⟨k - 1, by omega⟩)) :
    cycleGraph (k + 1) ⊑ H := by
  let φ : Fin (k + 1) → V := fun i ↦ if hi : i.val < k then p ⟨i.val, hi⟩ else x
  have hφ_inj : Function.Injective φ := fun a b hab ↦ by
    by_cases ha : a.val < k <;> by_cases hb : b.val < k <;> simp only [φ, ha, hb,
      ↓reduceDIte] at hab
    · exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) (p.injective hab))
    · exact absurd hab (hx _)
    · exact absurd hab.symm (hx _)
    · exact Fin.ext (by omega)
  have hstep : ∀ {a b : Fin (k + 1)}, (b - a).val = 1 → H.Adj (φ a) (φ b) := fun {a b} hba ↦ by
    rcases Nat.lt_or_ge b.val a.val with hlt | hle
    · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hlt)] at hba
      simp only [φ, show ¬ a.val < k by omega, show b.val < k by omega, ↓reduceDIte]
      simpa only [show b.val = 0 by omega] using h0
    · rw [Fin.sub_val_of_le (Fin.le_def.mpr hle)] at hba
      by_cases hb : b.val < k
      · simp only [φ, show a.val < k by omega, hb, ↓reduceDIte]
        exact p.toHom.map_adj (by rw [pathGraph_adj]; simp only; omega)
      · have ha : a.val < k := by omega
        simp only [φ, ha, hb, ↓reduceDIte]
        have hEq : (⟨a.val, ha⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext (by simp only; omega)
        rw [hEq]
        exact hk1.symm
  refine ⟨⟨⟨φ, fun {a b} hab ↦ ?_⟩, hφ_inj⟩⟩
  rcases cycleGraph_adj'.mp hab with h1 | h2; exacts [(hstep h1).symm, hstep h2]

private def twistCopy {V : Type*} {H : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k)
    (p : Copy (pathGraph k) H) {r : ℕ} (hr1 : 1 ≤ r) (hrk : r < k)
    (hadj : H.Adj (p ⟨k - 1, by omega⟩) (p ⟨r - 1, by omega⟩)) : Copy (pathGraph k) H where
  toHom := ⟨fun i ↦ if _ : i.val < r then p ⟨i.val, i.isLt⟩ else p ⟨k - 1 + r - i.val, by omega⟩,
    fun {x y} hxy ↦ by
      have hstep : ∀ {u v : Fin k}, u.val + 1 = v.val →
          H.Adj (if _ : u.val < r then p ⟨u.val, u.isLt⟩ else p ⟨k - 1 + r - u.val, by omega⟩)
            (if _ : v.val < r then p ⟨v.val, v.isLt⟩
              else p ⟨k - 1 + r - v.val, by omega⟩) := fun {u v} huv ↦ by
        by_cases hv : v.val < r
        · simp only [show u.val < r by omega, hv, ↓reduceDIte]
          exact p.toHom.map_adj (by rw [pathGraph_adj]; simp only; omega)
        · by_cases hu : u.val < r
          · simp only [hu, hv, ↓reduceDIte]
            have hEq₁ : (⟨u.val, u.isLt⟩ : Fin k) = ⟨r - 1, by omega⟩ :=
              Fin.ext (by simp only; omega)
            have hEq₂ : (⟨k - 1 + r - v.val, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ :=
              Fin.ext (by simp only; omega)
            rw [hEq₁, hEq₂]
            exact hadj.symm
          · simp only [hu, hv, ↓reduceDIte]
            exact p.toHom.map_adj (by rw [pathGraph_adj]; simp only; omega)
      rcases pathGraph_adj.mp hxy with h1 | h2; exacts [hstep h1, (hstep h2).symm]⟩
  injective' x y hxy := by
    dsimp at hxy
    by_cases hx : x.val < r <;> by_cases hy : y.val < r <;> simp only [hx, hy, ↓reduceDIte] at hxy
    · exact Fin.ext (congrArg Fin.val (p.injective hxy))
    · have hv := congrArg Fin.val (p.injective hxy); change x.val = k - 1 + r - y.val at hv; omega
    · have hv := congrArg Fin.val (p.injective hxy); change k - 1 + r - x.val = y.val at hv; omega
    · have hv := congrArg Fin.val (p.injective hxy)
      change k - 1 + r - x.val = k - 1 + r - y.val at hv; exact Fin.ext (by omega)

@[simp]
private lemma twistCopy_apply {V : Type*} {H : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k)
    (p : Copy (pathGraph k) H) {r : ℕ} (hr1 : 1 ≤ r) (hrk : r < k)
    (hadj : H.Adj (p ⟨k - 1, by omega⟩) (p ⟨r - 1, by omega⟩)) (i : Fin k) :
    twistCopy hk p hr1 hrk hadj i =
      if _ : i.val < r then p ⟨i.val, i.isLt⟩ else p ⟨k - 1 + r - i.val, by omega⟩ := rfl

private lemma sPred_card_and_subset_labelGraph {V : Type*} [Fintype V] [DecidableEq V]
    {t : ℕ} (C : TopEdgeLabeling V (Fin t)) {j : Fin t} {k : ℕ} (hk : 2 ≤ k)
    (p : Copy (pathGraph k) ((C.labelGraph j)ᶜ)) (Idx : Finset (Fin k))
    (hne0 : ∀ r ∈ Idx, r.val ≠ 0)
    (hno_chord : ∀ r ∈ Idx,
      ¬ ((C.labelGraph j)ᶜ).Adj (p ⟨k - 1, by omega⟩) (p ⟨r.val - 1, by omega⟩)) :
    let Spred := Idx.image (fun r ↦ p ⟨r.val - 1, by omega⟩)
    Spred.card = Idx.card ∧ Spred ⊆ Finset.univ.image (fun r ↦ p r) ∧
      Spred ⊆ (C.labelGraph j).neighborFinset (p ⟨k - 1, by omega⟩) := by
  intro Spred
  have hinj : Set.InjOn (fun r : Fin k ↦ p ⟨r.val - 1, by omega⟩) Idx := fun a ha b hb hab ↦ by
    have ha0 := hne0 a ha; have hb0 := hne0 b hb
    have hEq : a.val - 1 = b.val - 1 := congrArg Fin.val (p.injective hab); exact Fin.ext (by omega)
  refine ⟨Finset.card_image_of_injOn hinj, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · rcases Finset.mem_image.mp hw with ⟨r, -, rfl⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · rw [mem_neighborFinset]; rcases Finset.mem_image.mp hw with ⟨r, hrIdx, rfl⟩
    have := hne0 r hrIdx
    exact adj_of_ne_of_not_compl_adj (fun hEq ↦ by
      have := congrArg Fin.val (p.injective hEq); change k - 1 = r.val - 1 at this; omega)
      (hno_chord r hrIdx)

private lemma pathGraph_isContained_of_le_nat {m n : ℕ} (hmn : m ≤ n) :
    pathGraph m ⊑ pathGraph n := by
  refine ⟨⟨⟨Fin.castLE hmn, fun {x y} hxy ↦ ?_⟩, Fin.castLE_injective hmn⟩⟩
  rw [pathGraph_adj] at hxy ⊢; simpa using hxy

private lemma max_degree_no_chord_contra {V : Type*} [Fintype V] [DecidableEq V]
    {t : ℕ} (C : TopEdgeLabeling V (Fin t)) {x : V} {i j : Fin t}
    (hmax : ∀ (y : V) (c : Fin t), (C.labelGraph c).degree y ≤ (C.labelGraph i).degree x)
    {k : ℕ} (hk : 2 ≤ k) (p : Copy (pathGraph k) ((C.labelGraph j)ᶜ))
    (hx_not : ∀ r : Fin k, p r ≠ x) (hxz_j : (C.labelGraph j).Adj x (p ⟨k - 1, by omega⟩))
    (Idx : Finset (Fin k)) (hIdx_ne0 : ∀ r ∈ Idx, r.val ≠ 0)
    (hchord : ∀ r ∈ Idx,
      ¬ ((C.labelGraph j)ᶜ).Adj (p ⟨k - 1, by omega⟩) (p ⟨r.val - 1, by omega⟩))
    (Out : Finset V) (hOut_notP : ∀ w ∈ Out, w ∉ Finset.univ.image (fun r ↦ p r))
    (hx_not_Out : x ∉ Out)
    (hOut_not_adj : ∀ w ∈ Out, ¬ ((C.labelGraph j)ᶜ).Adj (p ⟨k - 1, by omega⟩) w)
    (hdeg_bound : (C.labelGraph i).degree x ≤ Idx.card + Out.card) : False := by
  let Pset := Finset.univ.image (fun r ↦ p r); let z := p ⟨k - 1, by omega⟩
  obtain ⟨hSpred_card, hSpred_P, hSpred_nbr⟩ :=
    sPred_card_and_subset_labelGraph C hk p Idx hIdx_ne0 hchord
  let Spred := Idx.image (fun r : Fin k ↦ p ⟨r.val - 1, by omega⟩)
  have hx_not_Pset : x ∉ Pset := fun hxP ↦ by
    rcases Finset.mem_image.mp hxP with ⟨r, -, hr⟩; exact hx_not r hr
  have hx_not_SO : x ∉ Spred ∪ Out := by
    rw [Finset.mem_union, not_or]; exact ⟨fun h ↦ hx_not_Pset (hSpred_P h), hx_not_Out⟩
  have hz_mem_P : z ∈ Pset := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hsub : insert x (Spred ∪ Out) ⊆ (C.labelGraph j).neighborFinset z := fun w hw ↦ by
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact (mem_neighborFinset (C.labelGraph j) z w).mpr hxz_j.symm
    · rcases Finset.mem_union.mp hw' with hwS | hwO
      · exact hSpred_nbr hwS
      · exact (mem_neighborFinset (C.labelGraph j) z w).mpr
          (adj_of_ne_of_not_compl_adj (fun hEq ↦ hOut_notP w hwO (hEq ▸ hz_mem_P))
            (hOut_not_adj w hwO))
  have hdeg_z : (insert x (Spred ∪ Out)).card ≤ (C.labelGraph j).degree z :=
    (card_neighborFinset_eq_degree (C.labelGraph j) z).symm ▸ Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hx_not_SO,
    Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun w hwS hwO ↦
      hOut_notP w hwO (hSpred_P hwS)), hSpred_card] at hdeg_z
  have := hmax z j; omega

/-! ### 2. Core Cycle-Partition and Maximum-Degree Rotation Forcing Theorems -/

/-- Inductive path-length removal step: subtracting `2 * k` (`1 ≤ k`) on `i ≠ j` while
keeping `ℓ' j = ℓ j` bounds `pathChromaticRamsey ℓ'` by
`max (Finset.univ.sup ℓ') (pathRamseyBound ℓ - k)`. -/
theorem claim_removal_aux {t : ℕ} (ht : 3 ≤ t) {ℓ ℓ' : Fin t → ℕ}
    (h₂ : ∀ i, 2 ≤ ℓ i) (hmono : Monotone ℓ)
    (heq1 : ∀ ℓ'' : Fin t → ℕ, (∀ i, 2 ≤ ℓ'' i) → Monotone ℓ'' → ∑ i, ℓ'' i < ∑ i, ℓ i →
      pathChromaticRamsey ℓ'' ≤
        max (pathRamseyBound ℓ'') (ℓ'' ⟨t - 1, Nat.sub_lt (Nat.zero_lt_of_lt ht) Nat.zero_lt_one⟩))
    {k : ℕ} (hk : 1 ≤ k) {j : Fin t} (hj : ℓ' j = ℓ j)
    (hi : ∀ i ≠ j, ℓ' i = ℓ i - 2 * k ∧ 2 ≤ ℓ' i) :
    pathChromaticRamsey ℓ' ≤ max (Finset.univ.sup ℓ') (pathRamseyBound ℓ - k) := by
  let σ : Equiv.Perm (Fin t) := Tuple.sort ℓ'; let ℓ'' : Fin t → ℕ := ℓ' ∘ σ
  have h2'' : ∀ r, 2 ≤ ℓ'' r := fun r ↦ by
    by_cases h : σ r = j
    · dsimp [ℓ'']; rw [h, hj]; exact h₂ j
    · exact (hi (σ r) h).2
  have hsum_lt : ∑ r, ℓ'' r < ∑ r, ℓ r := by
    rw [show ∑ r, ℓ'' r = ∑ i, ℓ' i from Equiv.sum_comp σ ℓ']
    let i₀ : Fin t := if j.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hi₀ : i₀ ≠ j := fun h ↦ by
      by_cases hj0 : j.val = 0
      · simp [i₀, hj0, Fin.ext_iff] at h
      · simp [i₀, hj0, Fin.ext_iff] at h; omega
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · by_cases hij : i = j
      · rw [hij, hj]
      · rw [(hi i hij).1]; omega
    · have h2i₀ := (hi i₀ hi₀).2; rw [(hi i₀ hi₀).1] at h2i₀ ⊢; omega
  rw [(pathChromaticRamsey_comp_equiv σ ℓ').symm]
  refine (heq1 ℓ'' h2'' (Tuple.monotone_sort ℓ') hsum_lt).trans ?_
  exact max_le
    ((sorted_sub_two_mul_pathRamseyBound_le ht hmono hj hi (h₂ j)).trans (le_max_right _ _))
    ((Finset.le_sup (f := ℓ') (Finset.mem_univ (σ _))).trans (le_max_left _ _))

/-- Inductive coordinate-deletion step: when `pathRamseyBound ℓ = q + ℓ j - 1` and
`2 * q + 2 ≤ ℓ i` for `i ≠ j`, deleting `j` and subtracting `2 * q` bounds `pathChromaticRamsey`
by `max (ℓ_{t-1} - 2 * q) (ℓ j - 1)`. -/
theorem claim_induction_aux {t : ℕ} (ht : 3 ≤ t) {ℓ : Fin t → ℕ}
    (h₂ : ∀ i, 2 ≤ ℓ i) (hmono : Monotone ℓ)
    (heq1_pred : ∀ ℓ_rem : Fin (t - 1) → ℕ, (∀ r, 2 ≤ ℓ_rem r) → Monotone ℓ_rem →
      pathChromaticRamsey ℓ_rem ≤ max (pathRamseyBound ℓ_rem) (ℓ_rem ⟨t - 2, by omega⟩))
    {q : ℕ} {j : Fin t} (hq : ∀ i ≠ j, 2 * q + 2 ≤ ℓ i)
    (hs : pathRamseyBound ℓ = q + ℓ j - 1) :
    pathChromaticRamsey
        (fun r : Fin (t - 1) ↦ ℓ (finPredOrderIsoSubtypeNe (Nat.one_le_of_lt ht) j r).1 - 2 * q) ≤
      max (ℓ ⟨t - 1, Nat.sub_lt (Nat.zero_lt_of_lt ht) Nat.zero_lt_one⟩ - 2 * q) (ℓ j - 1) := by
  let ℓ_rem : Fin (t - 1) → ℕ :=
    fun r ↦ ℓ (finPredOrderIsoSubtypeNe (Nat.one_le_of_lt ht) j r).1 - 2 * q
  have h2_rem : ∀ r, 2 ≤ ℓ_rem r := fun r ↦ by
    have h := hq _ (finPredOrderIsoSubtypeNe (Nat.one_le_of_lt ht) j r).2; dsimp [ℓ_rem]; omega
  have hmono_rem : Monotone ℓ_rem := fun a b hab ↦
    Nat.sub_le_sub_right (hmono ((finPredOrderIsoSubtypeNe (Nat.one_le_of_lt ht) j).monotone hab)) _
  refine (heq1_pred ℓ_rem h2_rem hmono_rem).trans ?_
  exact max_le ((remove_sub_two_mul_pathRamseyBound_le ht h₂ hmono hq hs).trans (le_max_right _ _))
    ((Nat.sub_le_sub_right (hmono (fin_le_last (Nat.one_le_of_lt ht) _)) _).trans (le_max_left _ _))

/-- Cycle-partition forcing step: if `(C.labelGraph j)ᶜ` contains `cycleGraph (ℓ j - 1)` in a
`t`-edge-labeling `C` of `K_{pathRamseyBound ℓ}`, then `(C.labelGraph j')ᶜ` contains
`pathGraph (ℓ j')` for some `j'`. -/
theorem claim_cycle_aux {t : ℕ} (ht : 3 ≤ t) {ℓ : Fin t → ℕ}
    (h₄ : ∀ i, 4 ≤ ℓ i) (hmono : Monotone ℓ)
    (hs_ge : ℓ ⟨t - 1, Nat.sub_lt (Nat.zero_lt_of_lt ht) Nat.zero_lt_one⟩ ≤ pathRamseyBound ℓ)
    (heq1 : ∀ ℓ'' : Fin t → ℕ, (∀ i, 2 ≤ ℓ'' i) → Monotone ℓ'' → ∑ i, ℓ'' i < ∑ i, ℓ i →
      pathChromaticRamsey ℓ'' ≤
        max (pathRamseyBound ℓ'') (ℓ'' ⟨t - 1, Nat.sub_lt (Nat.zero_lt_of_lt ht) Nat.zero_lt_one⟩))
    (heq1_pred : ∀ ℓ_rem : Fin (t - 1) → ℕ, (∀ r, 2 ≤ ℓ_rem r) → Monotone ℓ_rem →
      pathChromaticRamsey ℓ_rem ≤ max (pathRamseyBound ℓ_rem) (ℓ_rem ⟨t - 2, by omega⟩))
    (C : TopEdgeLabeling (Fin (pathRamseyBound ℓ)) (Fin t)) {j : Fin t}
    (hcyc : cycleGraph (ℓ j - 1) ⊑ (C.labelGraph j)ᶜ) :
    ∃ j' : Fin t, pathGraph (ℓ j') ⊑ (C.labelGraph j')ᶜ := by
  classical
  let s := pathRamseyBound ℓ
  have h2 : ∀ i, 2 ≤ ℓ i := fun i ↦ (by omega : 2 ≤ 4).trans (h₄ i)
  have hj4 : 4 ≤ ℓ j := h₄ j; have := hmono (fin_le_last (Nat.one_le_of_lt ht) j)
  obtain ⟨v₀, c, hc, hc_len⟩ := (cycleGraph_isContained_iff (by omega)).mp hcyc
  let Cset : Finset (Fin s) := c.support.toFinset
  have hC_card : Cset.card = ℓ j - 1 := by
    have hC_eq : Cset = c.support.tail.toFinset := by
      dsimp [Cset]; conv_lhs => rw [← Walk.cons_tail_support c, List.toFinset_cons]
      exact Finset.insert_eq_of_mem (List.mem_toFinset.mpr (c.end_mem_tail_support hc.not_nil))
    have htail : c.support.tail.length = c.length := by simp
    rw [hC_eq, List.toFinset_card_of_nodup hc.support_nodup, htail, hc_len]
  let Q : Finset (Fin s) := Finset.univ \ Cset; have hdisj : Disjoint Cset Q :=
    Finset.disjoint_sdiff
  have hQ_card : Cset.card + Q.card = s := by
    have hsub : Cset ⊆ Finset.univ := Finset.subset_univ Cset
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin]
    have hle : Cset.card ≤ s := by simpa [s] using Finset.card_le_card hsub
    omega
  by_cases hedge : ∃ u ∈ Cset, ∃ w ∈ Q, ((C.labelGraph j)ᶜ).Adj w u
  · rcases hedge with ⟨u, huC, w, hwQ, hwu⟩
    have hp := hc.pathGraph_add_one_isContained_of_adj_notMem (List.mem_toFinset.mp huC)
      (fun hw ↦ (Finset.mem_sdiff.mp hwQ).2 (List.mem_toFinset.mpr hw)) hwu
    exact ⟨j, by rwa [hc_len, show ℓ j - 1 + 1 = ℓ j by omega] at hp⟩
  · push Not at hedge
    have hadj_j : ∀ u ∈ Cset, ∀ w ∈ Q, (C.labelGraph j).Adj u w := fun u huC w hwQ ↦
      (adj_of_ne_of_not_compl_adj (fun hEq : w = u ↦ Finset.disjoint_left.mp hdisj huC (hEq ▸ hwQ))
        (hedge u huC w hwQ)).symm
    let q := Q.card
    rcases lt_trichotomy (ℓ j - 1) q with hlt | heq | hgt
    · have hp_odd : pathGraph (2 * (ℓ j - 1) + 1) ⊑ C.labelGraph j :=
        pathGraph_two_mul_add_one_isContained_of_disjoint_adj hdisj.symm (by omega) (by omega)
          (fun w hwQ u huC ↦ (hadj_j u huC w hwQ).symm)
      let i₀ : Fin t := ⟨0, Nat.zero_lt_of_lt ht⟩; let i₁ : Fin t := ⟨1, by omega⟩
      have hi10 : i₁ ≠ i₀ := by simp [i₀, i₁, Fin.ext_iff]
      by_cases hj0 : j = i₀
      · subst hj0; by_cases hi1_small : ℓ i₁ ≤ 2 * (ℓ i₀ - 1) + 1
        · exact ⟨i₁, (pathGraph_isContained_of_le_nat hi1_small).trans
            (hp_odd.mono_right (labelGraph_le_compl_of_ne C hi10))⟩
        · let k₀ := ℓ i₀ - 1; let ℓ' : Fin t → ℕ := fun i ↦ if i = i₀ then ℓ i₀ else ℓ i - 2 * k₀
          have hi_ge : ∀ i ≠ i₀, 2 * k₀ + 2 ≤ ℓ i := fun i hi ↦ by
            have hi1_le : i₁ ≤ i := Fin.le_iff_val_le_val.mpr (by
              have : i.val ≠ 0 := fun h0 ↦ hi (Fin.ext h0); dsimp [i₁]; omega)
            have := hmono hi1_le; dsimp [k₀] at *; omega
          have hrem := claim_removal_aux ht h2 hmono heq1 (k := k₀) (j := i₀) (ℓ' := ℓ')
            (by dsimp [k₀]; omega) (by simp [ℓ'])
            (fun i hi ↦ ⟨by simp [ℓ', hi], by have := hi_ge i hi; simp [ℓ', hi]; omega⟩)
          have hsup_le : max (Finset.univ.sup ℓ') (pathRamseyBound ℓ - k₀) ≤ q := by
            refine max_le (Finset.sup_le fun i _ ↦ ?_) (by dsimp [k₀]; omega)
            by_cases hi : i = i₀
            · subst hi; simp only [ℓ', ↓reduceIte]; omega
            · simp only [ℓ', hi, ↓reduceIte]
              have := hmono (fin_le_last (Nat.one_le_of_lt ht) i); dsimp [k₀]; omega
          obtain ⟨i, hiQ⟩ := exists_fin_isContained_induce_compl (by omega) C (S := Q)
            (hrem.trans hsup_le)
          by_cases hi0 : i = i₀
          · subst hi0; rw [show ℓ' i₀ = ℓ i₀ by simp [ℓ']] at hiQ
            exact ⟨i₀, hiQ.trans (Copy.induce _ _).isContained⟩
          · rw [show ℓ' i = ℓ i - 2 * k₀ by simp [ℓ', hi0]] at hiQ
            have := hi_ge i hi0; have := hmono (fin_le_last (Nat.one_le_of_lt ht) i)
            have hext := pathGraph_add_two_mul_isContained_of_induce_disjoint_adj
              hdisj.symm (m := ℓ i - 2 * k₀) (k := k₀) (by omega)
              (by dsimp [k₀] at *; omega) (by dsimp [k₀]; omega) hiQ
              (fun w hwQ u huC ↦ labelGraph_le_compl_of_ne C hi0 (hadj_j u huC w hwQ).symm)
            rw [show ℓ i - 2 * k₀ + 2 * k₀ = ℓ i by omega] at hext; exact ⟨i, hext⟩
      · have h0_le : ℓ i₀ ≤ 2 * (ℓ j - 1) + 1 := by
          have := hmono (fin_zero_le (Nat.zero_lt_of_lt ht) j); change ℓ i₀ ≤ ℓ j at this; omega
        exact ⟨i₀, (pathGraph_isContained_of_le_nat h0_le).trans
          (hp_odd.mono_right (labelGraph_le_compl_of_ne C (Ne.symm hj0)))⟩
    · have hp_even : pathGraph (2 * q) ⊑ C.labelGraph j :=
        pathGraph_two_mul_isContained_of_disjoint_adj hdisj (by omega) le_rfl hadj_j
      let j' : Fin t := if j.val = 0 then ⟨1, by omega⟩ else ⟨0, Nat.zero_lt_of_lt ht⟩
      have hj'_ne : j' ≠ j := fun h ↦ by
        by_cases hj0 : j.val = 0
        · simp [j', hj0, Fin.ext_iff] at h
        · simp [j', hj0, Fin.ext_iff] at h; omega
      have hj'_le : ℓ j' ≤ 2 * q := by have := hmono (fin_le_last (Nat.one_le_of_lt ht) j'); omega
      exact ⟨j', (pathGraph_isContained_of_le_nat hj'_le).trans
        (hp_even.mono_right (labelGraph_le_compl_of_ne C hj'_ne))⟩
    · have hp_odd : pathGraph (2 * q + 1) ⊑ C.labelGraph j :=
        pathGraph_two_mul_add_one_isContained_of_disjoint_adj hdisj (by omega) le_rfl hadj_j
      by_cases hsmall : ∃ i : Fin t, i ≠ j ∧ ℓ i ≤ 2 * q + 1
      · rcases hsmall with ⟨i, hij, hle⟩
        exact ⟨i, (pathGraph_isContained_of_le_nat hle).trans
          (hp_odd.mono_right (labelGraph_le_compl_of_ne C hij))⟩
      · push Not at hsmall
        have hq_ge : ∀ i ≠ j, 2 * q + 2 ≤ ℓ i := fun i hij ↦ by have := hsmall i hij; omega
        have hind := claim_induction_aux ht h2 hmono heq1_pred hq_ge (by omega)
        obtain ⟨i, hij, hiC⟩ := exists_subtype_ne_isContained_induce_compl ht C
          (f := fun k ↦ ℓ k - 2 * q) (S := Cset) j (hind.trans (by rw [hC_card]; omega))
        have := hq_ge i hij; have := hmono (fin_le_last (Nat.one_le_of_lt ht) i)
        have hext := pathGraph_add_two_mul_isContained_of_induce_disjoint_adj
          hdisj (m := ℓ i - 2 * q) (k := q) (by omega) (by omega) le_rfl hiC
          (fun u huC w hwQ ↦ labelGraph_le_compl_of_ne C hij (hadj_j u huC w hwQ))
        rw [show ℓ i - 2 * q + 2 * q = ℓ i by omega] at hext; exact ⟨i, hext⟩

private lemma claim_max_degree_case1_aux {t : ℕ} (ht : 3 ≤ t) {ℓ : Fin t → ℕ}
    (h₄ : ∀ r, 4 ≤ ℓ r) (hmono : Monotone ℓ)
    (hs_ge : ℓ ⟨t - 1, Nat.sub_lt (Nat.zero_lt_of_lt ht) Nat.zero_lt_one⟩ ≤ pathRamseyBound ℓ)
    (heq1 : ∀ ℓ'' : Fin t → ℕ, (∀ r, 2 ≤ ℓ'' r) → Monotone ℓ'' → ∑ r, ℓ'' r < ∑ r, ℓ r →
      pathChromaticRamsey ℓ'' ≤
        max (pathRamseyBound ℓ'') (ℓ'' ⟨t - 1, Nat.sub_lt (Nat.zero_lt_of_lt ht) Nat.zero_lt_one⟩))
    (heq1_pred : ∀ ℓ_rem : Fin (t - 1) → ℕ, (∀ r, 2 ≤ ℓ_rem r) → Monotone ℓ_rem →
      pathChromaticRamsey ℓ_rem ≤ max (pathRamseyBound ℓ_rem) (ℓ_rem ⟨t - 2, by omega⟩))
    (C : TopEdgeLabeling (Fin (pathRamseyBound ℓ)) (Fin t))
    {x : Fin (pathRamseyBound ℓ)} {i j : Fin t}
    (hmax : ∀ (y : Fin (pathRamseyBound ℓ)) (c : Fin t),
      (C.labelGraph c).degree y ≤ (C.labelGraph i).degree x)
    (hne : j ≠ i) {k : ℕ} (hk_eq : ℓ j = k + 2)
    (p : Copy (pathGraph k) ((C.labelGraph j)ᶜ)) (hx_not : ∀ r : Fin k, p r ≠ x)
    (hxy : ((C.labelGraph j)ᶜ).Adj x (p ⟨0, by have := h₄ j; omega⟩))
    (hxz : (C.labelGraph j).Adj x (p ⟨k - 1, by have := h₄ j; omega⟩)) :
    ∃ j' : Fin t, pathGraph (ℓ j') ⊑ (C.labelGraph j')ᶜ := by
  classical
  have hk2 : 2 ≤ k := by have := h₄ j; omega
  have hGi_le : C.labelGraph i ≤ (C.labelGraph j)ᶜ := labelGraph_le_compl_of_ne C hne
  have hp_inj : Function.Injective (fun r ↦ p r) := p.injective
  let Pset : Finset (Fin (pathRamseyBound ℓ)) := Finset.univ.image (fun r ↦ p r)
  have hPset_card : Pset.card = k := by
    rw [Finset.card_image_of_injective _ hp_inj, Finset.card_univ, Fintype.card_fin]
  have hx_not_Pset : x ∉ Pset := fun hxP ↦ by
    rcases Finset.mem_image.mp hxP with ⟨r, -, hr⟩; exact hx_not r hr
  by_cases hout : ∃ u, u ∉ Pset ∧ (C.labelGraph i).Adj x u
  · rcases hout with ⟨u, hu_notP, hxu_i⟩
    exact ⟨j, hk_eq ▸ prependTwoCopy (by omega) p ((C.labelGraph i).ne_of_adj hxu_i).symm
      (fun r hEq ↦ hu_notP (hEq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      hx_not (hGi_le hxu_i).symm hxy⟩
  · push Not at hout
    let y := p ⟨0, by omega⟩; let z := p ⟨k - 1, by omega⟩
    let Idx : Finset (Fin k) :=
      Finset.univ.filter (fun r : Fin k ↦ r.val ≠ 0 ∧ (C.labelGraph i).Adj x (p r))
    have hIdx_img : Idx.image (fun r ↦ p r) = ((C.labelGraph i).neighborFinset x).erase y := by
      ext w; simp only [Idx, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, mem_neighborFinset]
      refine ⟨fun ⟨r, ⟨hr0, hxr⟩, h⟩ ↦
        ⟨fun hEq ↦ hr0 (congrArg Fin.val (p.injective (h.trans hEq))), h ▸ hxr⟩, ?_⟩
      rintro ⟨hwy, hxw⟩
      have hwP : w ∈ Pset := by by_contra hw; exact hout w hw hxw
      rcases Finset.mem_image.mp hwP with ⟨r, -, rfl⟩
      exact ⟨r, ⟨fun hr0 ↦ hwy (congrArg p (Fin.ext hr0)), hxw⟩, rfl⟩
    have hdeg_le_Idx : (C.labelGraph i).degree x ≤ Idx.card + 1 := by
      rw [← Finset.card_image_of_injective Idx hp_inj, hIdx_img, ← card_neighborFinset_eq_degree]
      by_cases hyN : y ∈ (C.labelGraph i).neighborFinset x
      · have := Finset.card_erase_add_one hyN; omega
      · rw [Finset.erase_eq_of_notMem hyN]; omega
    by_cases hchord : ∃ r ∈ Idx, ((C.labelGraph j)ᶜ).Adj z (p ⟨r.val - 1, by omega⟩)
    · rcases hchord with ⟨r, hrIdx, hzr⟩
      rcases (Finset.mem_filter.mp hrIdx).2 with ⟨hr0, hxr_i⟩
      let q := twistCopy hk2 p (r := r.val) (by omega) r.isLt hzr
      have hqk1 : q ⟨k - 1, by omega⟩ = p r := by
        simp only [q, twistCopy_apply, show ¬ k - 1 < r.val by omega, ↓reduceDIte]
        exact congrArg p (Fin.ext (by simp only; omega))
      have hcyc : cycleGraph (ℓ j - 1) ⊑ (C.labelGraph j)ᶜ := by
        have hc := closeCycleCopy hk2 q
          (fun m ↦ by simp only [q, twistCopy_apply]; split_ifs <;> exact hx_not _)
          (by simpa [q, y, show (0 : ℕ) < r.val by omega] using hxy) (hqk1 ▸ hGi_le hxr_i)
        rwa [show k + 1 = ℓ j - 1 by omega] at hc
      exact claim_cycle_aux ht h₄ hmono hs_ge heq1 heq1_pred C hcyc
    · push Not at hchord
      have := (hmono (fin_le_last (Nat.one_le_of_lt ht) j)).trans hs_ge
      have hlt_univ :
          (insert x Pset).card < (Finset.univ : Finset (Fin (pathRamseyBound ℓ))).card := by
        rw [Finset.card_insert_of_notMem hx_not_Pset, hPset_card, Finset.card_univ,
          Fintype.card_fin]
        omega
      obtain ⟨u, -, hu_not_ins⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
      have hux : u ≠ x := fun hEq ↦ hu_not_ins (hEq ▸ Finset.mem_insert_self x Pset)
      have hu_notP : u ∉ Pset := fun hP ↦ hu_not_ins (Finset.mem_insert_of_mem hP)
      by_cases hzu : ((C.labelGraph j)ᶜ).Adj z u
      · exact ⟨j, hk_eq ▸ appendEndsCopy (by omega) p hux.symm hx_not
          (fun r hEq ↦ hu_notP (hEq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))) hxy hzu⟩
      · exact False.elim (max_degree_no_chord_contra C hmax hk2 p hx_not hxz Idx
          (fun r hr ↦ (Finset.mem_filter.mp hr).2.1) hchord {u}
          (fun _ hw ↦ Finset.mem_singleton.mp hw ▸ hu_notP) (Finset.notMem_singleton.mpr hux.symm)
          (fun _ hw ↦ Finset.mem_singleton.mp hw ▸ hzu) (by simpa using hdeg_le_Idx))

/-- Maximum-degree path-rotation forcing step: if `(x, i)` achieves the maximum monochromatic
degree of `C` and `((C.labelGraph j)ᶜ).induce {x}ᶜ` contains `pathGraph (ℓ j - 2)` for `j ≠ i`,
then `(C.labelGraph j')ᶜ` contains `pathGraph (ℓ j')` for some `j'`. -/
theorem claim_max_degree_aux {t : ℕ} (ht : 3 ≤ t) {ℓ : Fin t → ℕ}
    (h₄ : ∀ r, 4 ≤ ℓ r) (hmono : Monotone ℓ)
    (hs_ge : ℓ ⟨t - 1, Nat.sub_lt (Nat.zero_lt_of_lt ht) Nat.zero_lt_one⟩ ≤ pathRamseyBound ℓ)
    (heq1 : ∀ ℓ'' : Fin t → ℕ, (∀ r, 2 ≤ ℓ'' r) → Monotone ℓ'' → ∑ r, ℓ'' r < ∑ r, ℓ r →
      pathChromaticRamsey ℓ'' ≤
        max (pathRamseyBound ℓ'') (ℓ'' ⟨t - 1, Nat.sub_lt (Nat.zero_lt_of_lt ht) Nat.zero_lt_one⟩))
    (heq1_pred : ∀ ℓ_rem : Fin (t - 1) → ℕ, (∀ r, 2 ≤ ℓ_rem r) → Monotone ℓ_rem →
      pathChromaticRamsey ℓ_rem ≤ max (pathRamseyBound ℓ_rem) (ℓ_rem ⟨t - 2, by omega⟩))
    (C : TopEdgeLabeling (Fin (pathRamseyBound ℓ)) (Fin t))
    {x : Fin (pathRamseyBound ℓ)} {i j : Fin t}
    (hmax : ∀ (y : Fin (pathRamseyBound ℓ)) (c : Fin t),
      (C.labelGraph c).degree y ≤ (C.labelGraph i).degree x)
    (hne : j ≠ i)
    (hp : pathGraph (ℓ j - 2) ⊑
      ((C.labelGraph j)ᶜ).induce ({x}ᶜ : Set (Fin (pathRamseyBound ℓ)))) :
    ∃ j' : Fin t, pathGraph (ℓ j') ⊑ (C.labelGraph j')ᶜ := by
  classical
  let k := ℓ j - 2; have hk2 : 2 ≤ k := by have := h₄ j; omega
  have hk_eq : ℓ j = k + 2 := by have := h₄ j; omega
  rcases hp with ⟨p₀⟩
  let p : Copy (pathGraph k) ((C.labelGraph j)ᶜ) :=
    (Copy.induce ((C.labelGraph j)ᶜ) ({x}ᶜ : Set (Fin (pathRamseyBound ℓ)))).comp p₀
  have hx_not : ∀ r : Fin k, p r ≠ x := fun r ↦ (p₀ r).2
  let y := p ⟨0, by omega⟩; let z := p ⟨k - 1, by omega⟩
  by_cases hxy : ((C.labelGraph j)ᶜ).Adj x y
  · by_cases hxz : ((C.labelGraph j)ᶜ).Adj x z
    · have hcyc : cycleGraph (ℓ j - 1) ⊑ (C.labelGraph j)ᶜ := by
        have hc := closeCycleCopy hk2 p hx_not hxy hxz; rwa [show k + 1 = ℓ j - 1 by omega] at hc
      exact claim_cycle_aux ht h₄ hmono hs_ge heq1 heq1_pred C hcyc
    · exact claim_max_degree_case1_aux ht h₄ hmono hs_ge heq1 heq1_pred C hmax hne hk_eq p
        hx_not hxy (adj_of_ne_of_not_compl_adj (hx_not _).symm hxz)
  · have hxy_j : (C.labelGraph j).Adj x y := adj_of_ne_of_not_compl_adj (hx_not _).symm hxy
    by_cases hxz : ((C.labelGraph j)ᶜ).Adj x z
    · let p' := reverseCopy p
      have hp'k : p' ⟨k - 1, by omega⟩ = y := by
        simp only [p', reverseCopy_apply, y]; exact congrArg p (Fin.ext (by simp only; omega))
      exact claim_max_degree_case1_aux ht h₄ hmono hs_ge heq1 heq1_pred C hmax hne hk_eq p'
        (fun r ↦ by simp [p', hx_not _]) (by simp [p', z, hxz]) (hp'k ▸ hxy_j)
    · have hxz_j : (C.labelGraph j).Adj x z := adj_of_ne_of_not_compl_adj (hx_not _).symm hxz
      have hGi_le : C.labelGraph i ≤ (C.labelGraph j)ᶜ := labelGraph_le_compl_of_ne C hne
      have hp_inj : Function.Injective (fun r ↦ p r) := p.injective
      let Pset : Finset (Fin (pathRamseyBound ℓ)) := Finset.univ.image (fun r ↦ p r)
      let Idx : Finset (Fin k) := Finset.univ.filter (fun r : Fin k ↦ (C.labelGraph i).Adj x (p r))
      have hIdx_ne0 : ∀ r ∈ Idx, r.val ≠ 0 := fun r hr h0 ↦ by
        have hadj := hGi_le (Finset.mem_filter.mp hr).2
        rw [show r = ⟨0, by omega⟩ from Fin.ext h0] at hadj; exact hxy hadj
      by_cases hchord : ∃ r ∈ Idx, ((C.labelGraph j)ᶜ).Adj z (p ⟨r.val - 1, by omega⟩)
      · rcases hchord with ⟨r, hrIdx, hzr⟩
        have hr0 := hIdx_ne0 r hrIdx
        have hxr : ((C.labelGraph j)ᶜ).Adj x (p r) := hGi_le (Finset.mem_filter.mp hrIdx).2
        let q' := reverseCopy (twistCopy hk2 p (r := r.val) (by omega) r.isLt hzr)
        have hq'0 : q' ⟨0, by omega⟩ = p r := by
          simp only [q', reverseCopy_apply, twistCopy_apply, show ¬ k - 1 - 0 < r.val by omega,
            ↓reduceDIte]; exact congrArg p (Fin.ext (by simp only; omega))
        have hq'last : q' ⟨k - 1, by omega⟩ = y := by
          simp only [q', reverseCopy_apply, twistCopy_apply,
            show k - 1 - (k - 1) < r.val by omega, ↓reduceDIte, y]
          exact congrArg p (Fin.ext (by simp only; omega))
        exact claim_max_degree_case1_aux ht h₄ hmono hs_ge heq1 heq1_pred C hmax hne hk_eq q'
          (fun m ↦ by
            simp only [q', reverseCopy_apply, twistCopy_apply]
            split_ifs <;> exact hx_not _)
          (hq'0 ▸ hxr) (hq'last ▸ hxy_j)
      · push Not at hchord
        let Out : Finset (Fin (pathRamseyBound ℓ)) := (C.labelGraph i).neighborFinset x \ Pset
        by_cases hout_adj : ∃ u ∈ Out, ((C.labelGraph j)ᶜ).Adj z u
        · rcases hout_adj with ⟨u, huOut, hzu⟩
          rcases Finset.mem_sdiff.mp huOut with ⟨hu_nbr, hu_notP⟩
          have hxu_i : (C.labelGraph i).Adj x u := (mem_neighborFinset _ x u).mp hu_nbr
          let p₁ := reverseCopy p
          exact ⟨j, hk_eq ▸ prependTwoCopy (by omega) p₁ ((C.labelGraph i).ne_of_adj hxu_i)
            (fun m ↦ by simp [p₁, hx_not _]) (fun m hEq ↦ hu_notP (by
              simp only [p₁, reverseCopy_apply] at hEq
              exact hEq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)))
            (hGi_le hxu_i) (by simp [p₁, z, hzu.symm])⟩
        · push Not at hout_adj
          have hIdx_img : Idx.image (fun r ↦ p r) = (C.labelGraph i).neighborFinset x ∩ Pset := by
            ext w; simp only [Idx, Pset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_inter, mem_neighborFinset]
            exact ⟨fun ⟨r, hxr, h⟩ ↦ ⟨h ▸ hxr, r, h⟩, fun ⟨hxw, r, h⟩ ↦ ⟨r, h.symm ▸ hxw, h⟩⟩
          have hsum_deg : Idx.card + Out.card = (C.labelGraph i).degree x := by
            rw [← Finset.card_image_of_injective Idx hp_inj, hIdx_img,
              ← card_neighborFinset_eq_degree]
            exact Finset.card_inter_add_card_sdiff ((C.labelGraph i).neighborFinset x) Pset
          exact False.elim (max_degree_no_chord_contra C hmax hk2 p hx_not hxz_j Idx hIdx_ne0
            hchord Out (fun _ hw ↦ (Finset.mem_sdiff.mp hw).2)
            (fun h ↦ (C.labelGraph i).ne_of_adj
              ((mem_neighborFinset _ x x).mp (Finset.mem_sdiff.mp h).1) rfl)
            hout_adj hsum_deg.ge)

end Papers.arxiv_2101_00779

end
