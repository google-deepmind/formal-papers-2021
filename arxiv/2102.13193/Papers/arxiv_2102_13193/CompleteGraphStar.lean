module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Dubinsky, César Massri, Gabriel
   Taubin, "Minimum Spanning Tree Cycle Intersection Problem", arXiv:2102.13193 (v2),
   https://arxiv.org/abs/2102.13193, DOI: https://doi.org/10.1016/j.dam.2021.01.031. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_13193.CompleteGraphCounts

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Minimum Spanning Tree Cycle Intersection: Star Optimality on Complete Graphs

Optimality and uniqueness of star spanning trees for the Minimum Spanning Tree Cycle Intersection
(MSTCI) problem on complete graphs `(⊤ : SimpleGraph V)` (`|V| > 4`), together with `n = 4`
sharpness and concrete finite-vertex witnesses, formalized under standard Lean axioms from Manuel
Dubinsky, César Massri, and Gabriel Taubin, *Minimum Spanning Tree Cycle Intersection Problem*
(`arXiv:2102.13193v2`, Section 3.3).

## Main declarations

* `Papers.«arxiv-2102.13193».length_eq_three_of_isStar_of_mem_treeCycles`,
  `Papers.«arxiv-2102.13193».isTransitless_top_of_isStar`,
  `Papers.«arxiv-2102.13193».cycleIntersectionNumber_top_of_isStar`,
  `Papers.«arxiv-2102.13193».cycleIntersectionNumber_top_starGraph`,
  `Papers.«arxiv-2102.13193».two_mul_card_treeCycles_top`,
  `Papers.«arxiv-2102.13193».two_mul_treeIntersectionNumber_top_of_isStar`,
  `Papers.«arxiv-2102.13193».treeIntersectionNumber_top_of_isStar`,
  `Papers.«arxiv-2102.13193».treeIntersectionNumber_top_starGraph`
* `Papers.«arxiv-2102.13193».cycleIntersectionNumber_top_isStar_le`,
  `Papers.«arxiv-2102.13193».treeIntersectionNumber_top_isStar_le`,
  `Papers.«arxiv-2102.13193».isMSTCISolution_top_of_isStar`,
  `Papers.«arxiv-2102.13193».exists_mem_treeCycles_top_four_le_length_of_not_isStar`,
  `Papers.«arxiv-2102.13193».treeIntersectionNumber_top_isStar_lt_of_not_isStar`,
  `Papers.«arxiv-2102.13193».isMSTCISolution_top_iff_isStar`
* `Papers.«arxiv-2102.13193».treeIntersectionNumber_top_eq_three_of_card_eq_four`,
  `Papers.«arxiv-2102.13193».exists_not_isStar_treeIntersectionNumber_top_fin4_eq`,
  `Papers.«arxiv-2102.13193».exists_not_isStar_treeIntersectionNumber_top_fin5_lt`

## Source correspondence

* Section 3.3, Star Cycle Intersection Lemma (`main.tex`, lines 590–611):
  `length_eq_three_of_isStar_of_mem_treeCycles`, `isTransitless_top_of_isStar`,
  `cycleIntersectionNumber_top_of_isStar`, `cycleIntersectionNumber_top_starGraph`,
  `two_mul_card_treeCycles_top`, `two_mul_treeIntersectionNumber_top_of_isStar`,
  `treeIntersectionNumber_top_of_isStar`, `treeIntersectionNumber_top_starGraph`.
* Section 3.3, `\label{propstar}` (`main.tex`, lines 613–665):
  `cycleIntersectionNumber_top_isStar_le`.
* Section 3.3, `\label{coromain}` (`main.tex`, lines 667–682):
  `treeIntersectionNumber_top_isStar_le`, `isMSTCISolution_top_of_isStar`.
* Section 3.3, `\label{coromain2}` and sharpness (`main.tex`, lines 691–730):
  `exists_mem_treeCycles_top_four_le_length_of_not_isStar`,
  `treeIntersectionNumber_top_isStar_lt_of_not_isStar`, `isMSTCISolution_top_iff_isStar`,
  `treeIntersectionNumber_top_eq_three_of_card_eq_four`,
  `exists_not_isStar_treeIntersectionNumber_top_fin4_eq`,
  `exists_not_isStar_treeIntersectionNumber_top_fin5_lt`.

## Formalization notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2102_13193

open SimpleGraph

/-! ### 1. Star Spanning Trees and Optimality on Complete Graphs -/

section StarOptimality
variable {V : Type*}

private lemma uniquePath_starGraph_of_coTree_adj (r : V) {u w : V}
    (hadj : ((⊤ : SimpleGraph V).coTree (starGraph r)).Adj u w) :
    ∃ (hur : (starGraph r).Adj u r) (hrw : (starGraph r).Adj r w),
      (isTree_starGraph r).uniquePath u w = Walk.cons hur (Walk.cons hrw Walk.nil) := by
  have huw : u ≠ w := hadj.ne
  have hnstar : ¬ (starGraph r).Adj u w := ((coTree_adj _ _ _ _).mp hadj).2
  have hur_ne : u ≠ r := fun hEq ↦ hnstar (starGraph_adj.mpr ⟨huw, .inl hEq⟩)
  have hwr_ne : w ≠ r := fun hEq ↦ hnstar (starGraph_adj.mpr ⟨huw, .inr hEq⟩)
  have hur : (starGraph r).Adj u r := starGraph_adj.mpr ⟨hur_ne, .inr rfl⟩
  have hrw : (starGraph r).Adj r w := starGraph_adj.mpr ⟨hwr_ne.symm, .inl rfl⟩
  let p : (starGraph r).Walk u w := Walk.cons hur (Walk.cons hrw Walk.nil)
  have hp : p.IsPath := by
    rw [Walk.isPath_def]
    simp [p, hur_ne, huw, hwr_ne.symm]
  exact ⟨hur, hrw, ((isTree_starGraph r).uniquePath_eq_of_isPath hp).symm⟩

/-- Every fundamental tree-cycle of a star spanning tree in `(⊤ : SimpleGraph V)` is a triangle
(`c.length = 3`). -/
theorem length_eq_three_of_isStar_of_mem_treeCycles [Fintype V]
    {T_s : SimpleGraph V} (hstar : T_s.IsStar) {c : SimpleCycle (⊤ : SimpleGraph V)}
    (hc : c ∈ treeCycles (⊤ : SimpleGraph V) T_s) : c.length = 3 := by
  obtain ⟨r, rfl⟩ := isStar_iff.mp hstar
  obtain ⟨e, he, rfl⟩ :=
    (mem_treeCycles_iff_exists_treeCycleOfEdge le_top (isTree_starGraph r)).mp hc
  rw [treeCycleOfEdge_def, length_treeCycleOfAdj]
  obtain ⟨_, _, hp⟩ := uniquePath_starGraph_of_coTree_adj r
    (((⊤ : SimpleGraph V).coTree (starGraph r)).mem_edgeSet.mp
      (e.mk_fst_out_snd_out.symm ▸ he))
  rw [hp]
  rfl

/-- Every fundamental tree-cycle of a star spanning tree in `(⊤ : SimpleGraph V)` is
transitless. -/
theorem isTransitless_top_of_isStar [Fintype V]
    {T_s : SimpleGraph V} (hstar : T_s.IsStar) {c : SimpleCycle (⊤ : SimpleGraph V)}
    (hc : c ∈ treeCycles (⊤ : SimpleGraph V) T_s) :
    IsTransitless (⊤ : SimpleGraph V) T_s c := by
  obtain ⟨r, rfl⟩ := isStar_iff.mp hstar
  let hT_s := isTree_starGraph r
  have hc_ncard := mem_treeCycles_iff.mp hc
  have hr_mem : r ∈ cycleVerts c := by
    obtain ⟨e, he, rfl⟩ := (mem_treeCycles_iff_exists_treeCycleOfEdge le_top hT_s).mp hc
    rw [mem_cycleVerts_treeCycleOfEdge_iff]
    obtain ⟨_, _, hp⟩ := uniquePath_starGraph_of_coTree_adj r
      (((⊤ : SimpleGraph V).coTree (starGraph r)).mem_edgeSet.mp
        (e.mk_fst_out_snd_out.symm ▸ he))
    rw [hp]
    simp
  have hcp : ∀ x : V, x ∉ cycleVerts c → cycleClosestPoint le_top hT_s hc_ncard x = r := by
    intro x hx
    refine (cycleClosestPoint_eq_iff le_top hT_s hc_ncard).mpr ⟨hr_mem, fun u hu ↦ ?_⟩
    rw [hT_s.uniquePath_length_eq_dist, hT_s.uniquePath_length_eq_dist]
    have hadj : (starGraph r).Adj x r :=
      starGraph_adj.mpr ⟨fun hEq ↦ hx (hEq ▸ hr_mem), .inr rfl⟩
    rw [dist_eq_one_iff_adj.mpr hadj]
    exact hT_s.connected.pos_dist_of_ne fun hEq ↦ hx (hEq ▸ hu)
  have hne_zero : ∀ u ∈ cycleVerts c, u ≠ r →
      (cycleClosestPointSet le_top hT_s hc_ncard u).card = 0 := by
    intro u _ hur
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨hx_nc, hx_eq⟩ := (mem_cycleClosestPointSet_iff le_top hT_s hc_ncard).mp hx
    exact hur (hx_eq.symm.trans (hcp x hx_nc))
  have hr_card : (cycleClosestPointSet le_top hT_s hc_ncard r).card =
      Fintype.card V - c.length := by
    have hsum := sum_card_cycleClosestPointSet le_top hT_s hc_ncard
    rwa [Finset.sum_eq_single r hne_zero (fun hnot ↦ (hnot hr_mem).elim)] at hsum
  have h2 := two_mul_card_transitTreeCycles_top hT_s hc
  have hsum0 : (∑ u ∈ cycleVerts c,
      (cycleClosestPointSet le_top hT_s hc_ncard u).card *
        (Fintype.card V - c.length -
          (cycleClosestPointSet le_top hT_s hc_ncard u).card)) = 0 := by
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    by_cases hur : u = r
    · subst hur; rw [hr_card, Nat.sub_self, mul_zero]
    · rw [hne_zero u hu hur, zero_mul]
  rw [hsum0] at h2
  rw [isTransitless_def]
  omega

/-- Exact cycle intersection number of any fundamental tree-cycle of a star spanning tree in
`(⊤ : SimpleGraph V)`: `\cap_{T_s}(c) = 2 * (|V| - 3)`. -/
theorem cycleIntersectionNumber_top_of_isStar [Fintype V]
    {T_s : SimpleGraph V} (hstar : T_s.IsStar) {c : SimpleCycle (⊤ : SimpleGraph V)}
    (hc : c ∈ treeCycles (⊤ : SimpleGraph V) T_s) :
    cycleIntersectionNumber (⊤ : SimpleGraph V) T_s c = 2 * (Fintype.card V - 3) := by
  have hk := length_eq_three_of_isStar_of_mem_treeCycles hstar hc
  have ht := isTransitless_top_of_isStar hstar hc
  rw [isTransitless_def] at ht
  rw [cycleIntersectionNumber_eq_card_add_card_add_card,
    card_internalTreeCycles_top (isTree_of_isStar hstar) hc,
    card_externalTreeCycles_top (isTree_of_isStar hstar) hc, ht, hk]
  omega

/-- Specialization of `cycleIntersectionNumber_top_of_isStar` to `starGraph v`. -/
theorem cycleIntersectionNumber_top_starGraph [Fintype V] (v : V)
    {c : SimpleCycle (⊤ : SimpleGraph V)}
    (hc : c ∈ treeCycles (⊤ : SimpleGraph V) (starGraph v)) :
    cycleIntersectionNumber (⊤ : SimpleGraph V) (starGraph v) c =
      2 * (Fintype.card V - 3) :=
  cycleIntersectionNumber_top_of_isStar (isStar_starGraph v) hc

/-- Cyclomatic count of fundamental tree-cycles of any spanning tree `T` in
`(⊤ : SimpleGraph V)`: `2 * |C_T| = (|V| - 1) * (|V| - 2)`. -/
theorem two_mul_card_treeCycles_top [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) :
    2 * (treeCycles (⊤ : SimpleGraph V) T).card =
      (Fintype.card V - 1) * (Fintype.card V - 2) := by
  classical
  have : Nonempty V := hT.connected.nonempty
  have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos
  have hcyc := card_treeCycles_add_card_verts (G := (⊤ : SimpleGraph V)) le_top hT
  have h2top : 2 * Nat.card (⊤ : SimpleGraph V).edgeSet =
      Fintype.card V * (Fintype.card V - 1) := by
    rw [Nat.card_coe_set_eq, ← coe_edgeFinset, Set.ncard_coe_finset]
    have hsum := (⊤ : SimpleGraph V).sum_degrees_eq_twice_card_edges
    have hdeg : ∀ x : V, (⊤ : SimpleGraph V).degree x = Fintype.card V - 1 := fun x ↦ by
      rw [degree_eq_card_sub_one_iff_isUniversal]
      exact fun _ hne ↦ hne
    simp_rw [hdeg, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
    exact hsum.symm
  rcases eq_or_lt_of_le hn1 with hn_eq | hn2
  · have hn0 : Fintype.card V = 1 := hn_eq.symm
    rw [hn0] at h2top hcyc ⊢
    omega
  · zify [hn1, show 2 ≤ Fintype.card V by omega] at h2top ⊢
    linarith

/-- Division-free doubling formula for the tree intersection number of a star spanning tree in
`(⊤ : SimpleGraph V)`. -/
theorem two_mul_treeIntersectionNumber_top_of_isStar [Fintype V]
    {T_s : SimpleGraph V} (hstar : T_s.IsStar) :
    2 * treeIntersectionNumber (⊤ : SimpleGraph V) T_s =
      (Fintype.card V - 1) * (Fintype.card V - 2) * (Fintype.card V - 3) := by
  rw [two_mul_treeIntersectionNumber (⊤ : SimpleGraph V) T_s,
    Finset.sum_congr rfl fun c hc ↦ cycleIntersectionNumber_top_of_isStar hstar hc,
    Finset.sum_const, smul_eq_mul]
  have h2 := two_mul_card_treeCycles_top (isTree_of_isStar hstar)
  calc
    (treeCycles (⊤ : SimpleGraph V) T_s).card * (2 * (Fintype.card V - 3))
      = (2 * (treeCycles (⊤ : SimpleGraph V) T_s).card) * (Fintype.card V - 3) := by ring
    _ = (Fintype.card V - 1) * (Fintype.card V - 2) * (Fintype.card V - 3) := by rw [h2]

/-- Closed-form tree intersection number of any star spanning tree in `(⊤ : SimpleGraph V)`:
`\cap(T_s) = (|V| - 1) * (|V| - 2) * (|V| - 3) / 2`. -/
theorem treeIntersectionNumber_top_of_isStar [Fintype V]
    {T_s : SimpleGraph V} (hstar : T_s.IsStar) :
    treeIntersectionNumber (⊤ : SimpleGraph V) T_s =
      (Fintype.card V - 1) * (Fintype.card V - 2) * (Fintype.card V - 3) / 2 := by
  have h := two_mul_treeIntersectionNumber_top_of_isStar hstar
  omega

/-- Specialization of `treeIntersectionNumber_top_of_isStar` to `starGraph v`. -/
theorem treeIntersectionNumber_top_starGraph [Fintype V] (v : V) :
    treeIntersectionNumber (⊤ : SimpleGraph V) (starGraph v) =
      (Fintype.card V - 1) * (Fintype.card V - 2) * (Fintype.card V - 3) / 2 :=
  treeIntersectionNumber_top_of_isStar (isStar_starGraph v)

private lemma star_quadratic_identity {n k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n) :
    2 * (2 * (n - 3)) + (k - 3) * (2 * n - 4 - k) =
      (k - 3) * k + 2 * ((n - k) * (k - 1)) := by
  rcases eq_or_lt_of_le (hk3.trans hkn) with rfl | hn3
  · have hk_eq : k = 3 := by omega
    subst hk_eq; rfl
  · zify [hk3, hkn, show 3 ≤ n by omega, show 1 ≤ k by omega,
      show 4 ≤ 2 * n by omega, show k ≤ 2 * n - 4 by omega]
    ring

/-- On `(⊤ : SimpleGraph V)`, any fundamental tree-cycle of a star spanning tree `T_s` achieves
the minimum cycle intersection number across all fundamental tree-cycles of all spanning trees
`T`. -/
theorem cycleIntersectionNumber_top_isStar_le [Fintype V]
    {T_s T : SimpleGraph V} (hstar : T_s.IsStar) (hT : T.IsTree)
    {c_s c : SimpleCycle (⊤ : SimpleGraph V)}
    (hc_s : c_s ∈ treeCycles (⊤ : SimpleGraph V) T_s)
    (hc : c ∈ treeCycles (⊤ : SimpleGraph V) T) :
    cycleIntersectionNumber (⊤ : SimpleGraph V) T_s c_s ≤
      cycleIntersectionNumber (⊤ : SimpleGraph V) T c := by
  rw [cycleIntersectionNumber_top_of_isStar hstar hc_s]
  have h2 := two_mul_cycleIntersectionNumber_top hT hc
  have hquad := star_quadratic_identity c.three_le_length c.length_le_card
  omega

/-- Every star spanning tree minimizes `treeIntersectionNumber` on `(⊤ : SimpleGraph V)` among
all spanning trees `T`. -/
theorem treeIntersectionNumber_top_isStar_le [Fintype V]
    {T_s T : SimpleGraph V} (hstar : T_s.IsStar) (hT : T.IsTree) :
    treeIntersectionNumber (⊤ : SimpleGraph V) T_s ≤
      treeIntersectionNumber (⊤ : SimpleGraph V) T := by
  have hcard : (treeCycles (⊤ : SimpleGraph V) T_s).card =
      (treeCycles (⊤ : SimpleGraph V) T).card := by
    have h1 := card_treeCycles_add_card_verts (G := (⊤ : SimpleGraph V)) le_top
      (isTree_of_isStar hstar)
    have h2 := card_treeCycles_add_card_verts (G := (⊤ : SimpleGraph V)) le_top hT
    omega
  rcases (treeCycles (⊤ : SimpleGraph V) T_s).eq_empty_or_nonempty with hemp | ⟨c_s, hc_s⟩
  · have h0 := two_mul_treeIntersectionNumber (⊤ : SimpleGraph V) T_s
    rw [hemp, Finset.sum_empty] at h0
    omega
  · have hsum_s : (∑ c' ∈ treeCycles (⊤ : SimpleGraph V) T_s,
        cycleIntersectionNumber (⊤ : SimpleGraph V) T_s c') =
        (treeCycles (⊤ : SimpleGraph V) T_s).card *
          cycleIntersectionNumber (⊤ : SimpleGraph V) T_s c_s := by
      rw [Finset.sum_congr rfl fun c' hc' ↦
        (cycleIntersectionNumber_top_of_isStar hstar hc').trans
          (cycleIntersectionNumber_top_of_isStar hstar hc_s).symm,
        Finset.sum_const, smul_eq_mul]
    have hsum_le : (treeCycles (⊤ : SimpleGraph V) T).card *
        cycleIntersectionNumber (⊤ : SimpleGraph V) T_s c_s ≤
        ∑ c ∈ treeCycles (⊤ : SimpleGraph V) T,
          cycleIntersectionNumber (⊤ : SimpleGraph V) T c := by
      simpa only [Finset.sum_const, smul_eq_mul] using
        Finset.sum_le_sum fun c hc ↦ cycleIntersectionNumber_top_isStar_le hstar hT hc_s hc
    have h2s := two_mul_treeIntersectionNumber (⊤ : SimpleGraph V) T_s
    have h2T := two_mul_treeIntersectionNumber (⊤ : SimpleGraph V) T
    rw [hsum_s, hcard] at h2s
    omega

/-- Every star spanning tree is a solution to the Minimum Spanning Tree Cycle Intersection
problem on `(⊤ : SimpleGraph V)`. -/
theorem isMSTCISolution_top_of_isStar [Fintype V]
    {T_s : SimpleGraph V} (hstar : T_s.IsStar) :
    IsMSTCISolution (⊤ : SimpleGraph V) T_s :=
  isMSTCISolution_iff.mpr ⟨le_top, isTree_of_isStar hstar,
    fun _ _ hT' ↦ treeIntersectionNumber_top_isStar_le hstar hT'⟩

private lemma exists_three_le_dist_of_not_isStar {T : SimpleGraph V} (hT : T.IsTree)
    (hnstar : ¬ T.IsStar) : ∃ a b : V, 3 ≤ T.dist a b := by
  by_contra! hle2
  let r₀ : V := hT.connected.nonempty.some
  have hnot_r₀ : ∃ u : V, u ≠ r₀ ∧ ¬ T.Adj r₀ u := by
    by_contra! hall
    exact hnstar ((isStar_iff_exists_forall_adj hT).mpr ⟨r₀, hall⟩)
  obtain ⟨u, hur₀, hnadj_ru⟩ := hnot_r₀
  have hd_ru : T.dist r₀ u = 2 := by
    have hpos : 0 < T.dist r₀ u := hT.connected.pos_dist_of_ne hur₀.symm
    have hne1 : T.dist r₀ u ≠ 1 := mt dist_eq_one_iff_adj.mp hnadj_ru
    have h2 := hle2 r₀ u
    omega
  have hp_ru_len : (hT.uniquePath r₀ u).length = 2 := by
    rw [hT.uniquePath_length_eq_dist]; exact hd_ru
  obtain ⟨w, h₁, h₂⟩ : ∃ w : V, T.Adj r₀ w ∧ T.Adj w u := by
    cases hp : hT.uniquePath r₀ u with
    | nil => rw [hp] at hp_ru_len; simp at hp_ru_len
    | @cons _ w _ h₁ q₁ =>
      cases hq₁ : q₁ with
      | nil => rw [hp, hq₁] at hp_ru_len; simp at hp_ru_len
      | @cons _ x _ h₂ q₂ =>
        cases hq₂ : q₂ with
        | nil => exact ⟨w, h₁, h₂⟩
        | cons _ _ =>
          rw [hp, hq₁, hq₂, Walk.length_cons, Walk.length_cons, Walk.length_cons] at hp_ru_len
          omega
  apply hnstar
  refine (isStar_iff_exists_forall_adj hT).mpr ⟨w, fun z hzw ↦ ?_⟩
  by_contra hnadj_wz
  have hd_wz : T.dist w z = 2 := by
    have hpos : 0 < T.dist w z := hT.connected.pos_dist_of_ne hzw.symm
    have hne1 : T.dist w z ≠ 1 := mt dist_eq_one_iff_adj.mp hnadj_wz
    have h2 := hle2 w z
    omega
  have hp_wz_len : (hT.uniquePath w z).length = 2 := by
    rw [hT.uniquePath_length_eq_dist]; exact hd_wz
  obtain ⟨m, h₃, h₄⟩ : ∃ m : V, T.Adj w m ∧ T.Adj m z := by
    cases hp : hT.uniquePath w z with
    | nil => rw [hp] at hp_wz_len; simp at hp_wz_len
    | @cons _ m _ h₃ q₁ =>
      cases hq₁ : q₁ with
      | nil => rw [hp, hq₁] at hp_wz_len; simp at hp_wz_len
      | @cons _ x _ h₄ q₂ =>
        cases hq₂ : q₂ with
        | nil => exact ⟨m, h₃, h₄⟩
        | cons _ _ =>
          rw [hp, hq₁, hq₂, Walk.length_cons, Walk.length_cons, Walk.length_cons] at hp_wz_len
          omega
  have hpath3 : ∀ {a : V}, T.Adj a w → a ≠ m → False := fun {a} haw ham ↦ by
    have haz : a ≠ z := by
      rintro rfl
      let p₂ : T.Walk a m := Walk.cons haw (Walk.cons h₃ Walk.nil)
      have hp₂ : p₂.IsPath := by rw [Walk.isPath_def]; simp [p₂, haw.ne, h₃.ne, ham]
      have hlen := congrArg Walk.length
        ((hT.uniquePath_eq_of_isPath (Walk.IsPath.of_adj h₄.symm)).trans
          (hT.uniquePath_eq_of_isPath hp₂).symm)
      simp [p₂] at hlen
    let q : T.Walk a z := Walk.cons haw (Walk.cons h₃ (Walk.cons h₄ Walk.nil))
    have hq : q.IsPath := by
      rw [Walk.isPath_def]
      simp [q, haw.ne, ham, haz, h₃.ne, hzw.symm, h₄.ne]
    have hd_az : T.dist a z = 3 := by
      rw [← hT.uniquePath_length_eq_dist, ← hT.uniquePath_eq_of_isPath hq]
      rfl
    have := hle2 a z
    omega
  by_cases hmr : r₀ = m
  · subst hmr
    exact hpath3 h₂.symm hur₀
  · exact hpath3 h₁ hmr

/-- Every non-star spanning tree `T` admits at least one fundamental tree-cycle in
`(⊤ : SimpleGraph V)` of length at least `4`. -/
theorem exists_mem_treeCycles_top_four_le_length_of_not_isStar [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hnstar : ¬ T.IsStar) :
    ∃ c ∈ treeCycles (⊤ : SimpleGraph V) T, 4 ≤ c.length := by
  obtain ⟨a, b, hab_dist⟩ := exists_three_le_dist_of_not_isStar hT hnstar
  have hab : a ≠ b := by rintro rfl; rw [dist_self] at hab_dist; omega
  have hnT : ¬ T.Adj a b := fun hadj ↦ by rw [dist_eq_one_iff_adj.mpr hadj] at hab_dist; omega
  have hadj_co : ((⊤ : SimpleGraph V).coTree T).Adj a b :=
    (coTree_adj _ _ _ _).mpr ⟨hab, hnT⟩
  refine ⟨treeCycleOfAdj le_top hT hadj_co, treeCycleOfAdj_mem_treeCycles le_top hT hadj_co, ?_⟩
  rw [length_treeCycleOfAdj, hT.uniquePath_length_eq_dist]
  omega

/-- For `|V| > 4`, every star spanning tree `T_s` has strictly smaller `treeIntersectionNumber`
on `(⊤ : SimpleGraph V)` than any non-star spanning tree `T`. -/
theorem treeIntersectionNumber_top_isStar_lt_of_not_isStar [Fintype V]
    (hn : 4 < Fintype.card V) {T_s T : SimpleGraph V}
    (hstar : T_s.IsStar) (hT : T.IsTree) (hnstar : ¬ T.IsStar) :
    treeIntersectionNumber (⊤ : SimpleGraph V) T_s <
      treeIntersectionNumber (⊤ : SimpleGraph V) T := by
  obtain ⟨c₀, hc₀, hk4⟩ := exists_mem_treeCycles_top_four_le_length_of_not_isStar hT hnstar
  have hcard : (treeCycles (⊤ : SimpleGraph V) T_s).card =
      (treeCycles (⊤ : SimpleGraph V) T).card := by
    have h1 := card_treeCycles_add_card_verts (G := (⊤ : SimpleGraph V)) le_top
      (isTree_of_isStar hstar)
    have h2 := card_treeCycles_add_card_verts (G := (⊤ : SimpleGraph V)) le_top hT
    omega
  have hs_ne : (treeCycles (⊤ : SimpleGraph V) T_s).Nonempty := by
    rw [← Finset.card_pos, hcard]
    exact Finset.card_pos.mpr ⟨c₀, hc₀⟩
  obtain ⟨c_s, hc_s⟩ := hs_ne
  have hlt_c₀ : cycleIntersectionNumber (⊤ : SimpleGraph V) T_s c_s <
      cycleIntersectionNumber (⊤ : SimpleGraph V) T c₀ := by
    rw [cycleIntersectionNumber_top_of_isStar hstar hc_s]
    have h2 := two_mul_cycleIntersectionNumber_top hT hc₀
    have hkn := c₀.length_le_card
    have hquad := star_quadratic_identity (by omega : 3 ≤ c₀.length) hkn
    have hpos : 0 < (c₀.length - 3) * (2 * Fintype.card V - 4 - c₀.length) :=
      Nat.mul_pos (by omega) (by omega)
    omega
  have hsum_s : (∑ c' ∈ treeCycles (⊤ : SimpleGraph V) T_s,
      cycleIntersectionNumber (⊤ : SimpleGraph V) T_s c') =
      (treeCycles (⊤ : SimpleGraph V) T_s).card *
        cycleIntersectionNumber (⊤ : SimpleGraph V) T_s c_s := by
    rw [Finset.sum_congr rfl fun c' hc' ↦
      (cycleIntersectionNumber_top_of_isStar hstar hc').trans
        (cycleIntersectionNumber_top_of_isStar hstar hc_s).symm,
      Finset.sum_const, smul_eq_mul]
  have hsum_lt : (treeCycles (⊤ : SimpleGraph V) T).card *
      cycleIntersectionNumber (⊤ : SimpleGraph V) T_s c_s <
      ∑ c ∈ treeCycles (⊤ : SimpleGraph V) T,
        cycleIntersectionNumber (⊤ : SimpleGraph V) T c := by
    simpa only [Finset.sum_const, smul_eq_mul] using
      Finset.sum_lt_sum (fun c hc ↦ cycleIntersectionNumber_top_isStar_le hstar hT hc_s hc)
        ⟨c₀, hc₀, hlt_c₀⟩
  have h2s := two_mul_treeIntersectionNumber (⊤ : SimpleGraph V) T_s
  have h2T := two_mul_treeIntersectionNumber (⊤ : SimpleGraph V) T
  rw [hsum_s, hcard] at h2s
  omega

/-- Complete characterization of MSTCI-optimal spanning trees on `(⊤ : SimpleGraph V)` for
`|V| > 4`: a subgraph `T` is an MSTCI solution if and only if `T` is a star graph. -/
theorem isMSTCISolution_top_iff_isStar [Fintype V] (hn : 4 < Fintype.card V)
    {T : SimpleGraph V} :
    IsMSTCISolution (⊤ : SimpleGraph V) T ↔ T.IsStar := by
  refine ⟨fun hsol ↦ ?_, isMSTCISolution_top_of_isStar⟩
  obtain ⟨-, hT, hmin⟩ := isMSTCISolution_iff.mp hsol
  by_contra hnstar
  let r : V := hT.connected.nonempty.some
  have hle := hmin (starGraph r) le_top (isTree_starGraph r)
  have hlt := treeIntersectionNumber_top_isStar_lt_of_not_isStar hn
    (isStar_starGraph r) hT hnstar
  omega

end StarOptimality

/-! ### 2. Boundary Sharpness at `n = 4` and Concrete Non-Vacuity Witnesses -/

section SharpnessAndWitnesses

/-- On any 4-vertex complete graph (`|V| = 4`), every spanning tree `T` has
`treeIntersectionNumber` equal to `3` (accounting for the sharpness of `4 < Fintype.card V` in
`treeIntersectionNumber_top_isStar_lt_of_not_isStar` and `isMSTCISolution_top_iff_isStar`). -/
theorem treeIntersectionNumber_top_eq_three_of_card_eq_four {V : Type*} [Fintype V]
    (hn : Fintype.card V = 4) {T : SimpleGraph V} (hT : T.IsTree) :
    treeIntersectionNumber (⊤ : SimpleGraph V) T = 3 := by
  have hcyc_val : ∀ c ∈ treeCycles (⊤ : SimpleGraph V) T,
      cycleIntersectionNumber (⊤ : SimpleGraph V) T c = 2 := by
    intro c hc
    have h2 := two_mul_cycleIntersectionNumber_top hT hc
    have hk3 := c.three_le_length
    have hkn := c.length_le_card
    rw [hn] at hkn h2
    have htr0 : (∑ u ∈ cycleVerts c,
        (cycleClosestPointSet le_top hT (mem_treeCycles_iff.mp hc) u).card *
          (4 - c.length -
            (cycleClosestPointSet le_top hT (mem_treeCycles_iff.mp hc) u).card)) = 0 := by
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      have hsum_q := sum_card_cycleClosestPointSet le_top hT (mem_treeCycles_iff.mp hc)
      have hle_sum : (cycleClosestPointSet le_top hT (mem_treeCycles_iff.mp hc) u).card ≤
          4 - c.length := by
        rw [← hn, ← hsum_q]
        exact Finset.single_le_sum
          (f := fun x ↦ (cycleClosestPointSet le_top hT (mem_treeCycles_iff.mp hc) x).card)
          (fun _ _ ↦ Nat.zero_le _) hu
      have hdiff : 4 - c.length ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hle_sum.trans hdiff) with h0 | h1
      · rw [h0, zero_mul]
      · have hd1 : 4 - c.length = 1 := by omega
        rw [h1, hd1, Nat.sub_self, mul_zero]
    rw [htr0, add_zero] at h2
    rcases (by omega : c.length = 3 ∨ c.length = 4) with hk | hk <;>
      · rw [hk] at h2; omega
  have hcard3 : (treeCycles (⊤ : SimpleGraph V) T).card = 3 := by
    have h2c := two_mul_card_treeCycles_top hT
    rw [hn] at h2c
    omega
  have h2T := two_mul_treeIntersectionNumber (⊤ : SimpleGraph V) T
  rw [Finset.sum_congr rfl hcyc_val, Finset.sum_const, smul_eq_mul, hcard3] at h2T
  omega

private lemma not_isStar_pathGraph_four : ¬ (pathGraph 4).IsStar := by
  rintro ⟨r, hr⟩
  have hadj : ∀ x y : Fin 4, (pathGraph 4).Adj x y ↔ (starGraph r).Adj x y :=
    fun x y ↦ by rw [hr]
  fin_cases r
  · exact absurd ((hadj 0 2).mpr (starGraph_adj.mpr ⟨by decide, .inl rfl⟩))
      (by rw [pathGraph_adj]; decide)
  · exact absurd ((hadj 1 3).mpr (starGraph_adj.mpr ⟨by decide, .inl rfl⟩))
      (by rw [pathGraph_adj]; decide)
  · exact absurd ((hadj 2 0).mpr (starGraph_adj.mpr ⟨by decide, .inl rfl⟩))
      (by rw [pathGraph_adj]; decide)
  · exact absurd ((hadj 3 1).mpr (starGraph_adj.mpr ⟨by decide, .inl rfl⟩))
      (by rw [pathGraph_adj]; decide)

private lemma not_isStar_pathGraph_five : ¬ (pathGraph 5).IsStar := by
  rintro ⟨r, hr⟩
  have hadj : ∀ x y : Fin 5, (pathGraph 5).Adj x y ↔ (starGraph r).Adj x y :=
    fun x y ↦ by rw [hr]
  fin_cases r
  · exact absurd ((hadj 0 2).mpr (starGraph_adj.mpr ⟨by decide, .inl rfl⟩))
      (by rw [pathGraph_adj]; decide)
  · exact absurd ((hadj 1 3).mpr (starGraph_adj.mpr ⟨by decide, .inl rfl⟩))
      (by rw [pathGraph_adj]; decide)
  · exact absurd ((hadj 2 0).mpr (starGraph_adj.mpr ⟨by decide, .inl rfl⟩))
      (by rw [pathGraph_adj]; decide)
  · exact absurd ((hadj 3 0).mpr (starGraph_adj.mpr ⟨by decide, .inl rfl⟩))
      (by rw [pathGraph_adj]; decide)
  · exact absurd ((hadj 4 0).mpr (starGraph_adj.mpr ⟨by decide, .inl rfl⟩))
      (by rw [pathGraph_adj]; decide)

/-- Sharpness witness at `n = 4`: on `Fin 4`, the path spanning tree `pathGraph 4` is a non-star
tree whose `treeIntersectionNumber` on `(⊤ : SimpleGraph (Fin 4))` equals that of `starGraph 0`
(both equal to `3`). -/
theorem exists_not_isStar_treeIntersectionNumber_top_fin4_eq :
    ∃ T : SimpleGraph (Fin 4), T.IsTree ∧ ¬ T.IsStar ∧
      treeIntersectionNumber (⊤ : SimpleGraph (Fin 4)) T =
        treeIntersectionNumber (⊤ : SimpleGraph (Fin 4)) (starGraph 0) ∧
      treeIntersectionNumber (⊤ : SimpleGraph (Fin 4)) T = 3 := by
  have hT : (pathGraph 4).IsTree := isTree_pathGraph_add_one 3
  have hcard : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
  have h1 := treeIntersectionNumber_top_eq_three_of_card_eq_four hcard hT
  have h2 := treeIntersectionNumber_top_eq_three_of_card_eq_four hcard
    (isTree_starGraph (0 : Fin 4))
  exact ⟨pathGraph 4, hT, not_isStar_pathGraph_four, h1.trans h2.symm, h1⟩

/-- Concrete non-vacuity witness at `n = 5`: on `Fin 5`, `pathGraph 5` is a non-star spanning
tree with strictly larger `treeIntersectionNumber` on `(⊤ : SimpleGraph (Fin 5))` than
`starGraph 0`. -/
theorem exists_not_isStar_treeIntersectionNumber_top_fin5_lt :
    ∃ T : SimpleGraph (Fin 5), T.IsTree ∧ ¬ T.IsStar ∧
      treeIntersectionNumber (⊤ : SimpleGraph (Fin 5)) (starGraph 0) <
        treeIntersectionNumber (⊤ : SimpleGraph (Fin 5)) T :=
  ⟨pathGraph 5, isTree_pathGraph_add_one 4, not_isStar_pathGraph_five,
    treeIntersectionNumber_top_isStar_lt_of_not_isStar
      (by simp : 4 < Fintype.card (Fin 5))
      (isStar_starGraph (0 : Fin 5)) (isTree_pathGraph_add_one 4) not_isStar_pathGraph_five⟩

end SharpnessAndWitnesses

end Papers.arxiv_2102_13193

end
