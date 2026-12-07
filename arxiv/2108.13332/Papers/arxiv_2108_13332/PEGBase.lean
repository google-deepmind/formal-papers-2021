module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debarnab Mitra, Lev Tauz, Lara Dolecek,
   "Overcoming Data Availability Attacks in Blockchain Systems: Short Code-Length LDPC Code
   Design for Coded Merkle Tree", arXiv:2108.13332 (v3), https://arxiv.org/abs/2108.13332, DOI:
   https://doi.org/10.1109/TCOMM.2022.3194138. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.TannerGraph
public import Papers.arxiv_2108_13332.WeakAdversary

import Mathlib.Data.List.FinRange

/-!
# Bipartite Tanner Graphs, BFS Tree Expansion, and PEG Candidate Selection

This module formalizes the base bipartite Tanner-graph representation, edge-insertion adjacency
calculus, degree-counting API, breadth-first search tree balls, and Progressive Edge Growth
(`PEG`) candidate check-node selection of Mitra–Tauz–Dolecek (`arXiv:2108.13332v3`, Sections III-B
and IV-B) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2108_13332.BipartiteTannerGraph`, `emptyTannerGraph`, `tannerMatrix`, `addEdge`,
  `vnDeg`, `cnDeg`, `minDegCNs`, `ballVNs`, `ballCNs`, `pegCandidates`,
  `pegCandidates_nonempty`, `pegCandidates_not_adj`, `vnDeg_addEdge_of_not_adj`,
  `pegCandidates_none_no_cycle`, `pegCandidates_some_girth_bound`,
  `pegCandidates_some_exists_cycle`, `argminFinset`, `pegSelectMinDeg`.

## Source correspondence

- `ms.tex`:
  - Section III-B, Algorithm 3:
    `BipartiteTannerGraph`, `tannerMatrix`, `addEdge`, `vnDeg`, `cnDeg`, `minDegCNs`,
    `ballVNs`, `ballCNs`, `pegCandidates`.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2108_13332

open InformationTheory

section BipartiteTanner

/-- Binary biadjacency representation of a Tanner graph with `m` check nodes and `n` variable
nodes (`G c v = true` iff check node `c` is connected to variable node `v`). -/
abbrev BipartiteTannerGraph (m n : ℕ) : Type := Fin m → Fin n → Bool

/-- The edgeless Tanner graph with `m` check nodes and `n` variable nodes. -/
def emptyTannerGraph (m n : ℕ) : BipartiteTannerGraph m n := fun _ _ ↦ false

/-- Binary parity-check matrix over `ZMod 2` induced by `G : BipartiteTannerGraph m n`. -/
def tannerMatrix {m n : ℕ} (G : BipartiteTannerGraph m n) : Matrix (Fin m) (Fin n) (ZMod 2) :=
  Matrix.of fun c v ↦ if G c v then 1 else 0

theorem tannerMatrix_def {m n : ℕ} (G : BipartiteTannerGraph m n) :
    tannerMatrix G = Matrix.of fun c v ↦ if G c v then 1 else 0 := rfl

@[simp, grind =] theorem tannerMatrix_apply {m n : ℕ} (G : BipartiteTannerGraph m n)
    (c : Fin m) (v : Fin n) : tannerMatrix G c v = if G c v then 1 else 0 := rfl

theorem tannerMatrix_ne_zero_iff {m n : ℕ} (G : BipartiteTannerGraph m n)
    (c : Fin m) (v : Fin n) : tannerMatrix G c v ≠ 0 ↔ G c v = true := by
  rw [tannerMatrix_apply]; cases G c v <;> simp

theorem tannerGraph_adj_inl_inr_iff {m n : ℕ} (G : BipartiteTannerGraph m n)
    (v : Fin n) (c : Fin m) :
    (tannerGraph (tannerMatrix G)).Adj (.inl v) (.inr c) ↔ G c v = true := by
  rw [tannerGraph_adj_inl_inr, tannerMatrix_ne_zero_iff]

/-- Insert edge `(c, v)` into `G`. -/
def addEdge {m n : ℕ} (G : BipartiteTannerGraph m n) (c : Fin m) (v : Fin n) :
    BipartiteTannerGraph m n :=
  fun c' v' ↦ if c' = c ∧ v' = v then true else G c' v'

theorem addEdge_def {m n : ℕ} (G : BipartiteTannerGraph m n) (c : Fin m) (v : Fin n) :
    addEdge G c v = fun c' v' ↦ if c' = c ∧ v' = v then true else G c' v' := rfl

@[simp, grind =] theorem addEdge_apply {m n : ℕ} (G : BipartiteTannerGraph m n)
    (c : Fin m) (v : Fin n) (c' : Fin m) (v' : Fin n) :
    addEdge G c v c' v' = if c' = c ∧ v' = v then true else G c' v' := rfl

/-- Adjacency in `addEdge G c v` decomposes into adjacency in `G` or the inserted edge. -/
theorem tannerGraph_addEdge_adj_iff {m n : ℕ} (G : BipartiteTannerGraph m n)
    (c : Fin m) (v : Fin n) (x y : Fin n ⊕ Fin m) :
    (tannerGraph (tannerMatrix (addEdge G c v))).Adj x y ↔
      (tannerGraph (tannerMatrix G)).Adj x y ∨ s(x, y) = s(.inl v, .inr c) := by
  rcases x with v' | c' <;> rcases y with v'' | c''
  · simp
  · rw [tannerGraph_adj_inl_inr_iff, tannerGraph_adj_inl_inr_iff, addEdge_apply, Sym2.eq_iff]
    simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, or_false]
    by_cases hc : c'' = c <;> by_cases hv : v' = v
    · subst hc; subst hv; simp
    all_goals simp [hc, hv]
  · rw [tannerGraph_adj_inr_inl, tannerGraph_adj_inr_inl,
      tannerMatrix_ne_zero_iff, tannerMatrix_ne_zero_iff, addEdge_apply, Sym2.eq_iff]
    simp only [Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, and_false, false_or]
    by_cases hc : c' = c <;> by_cases hv : v'' = v <;> simp [hc, hv]
  · simp

theorem tannerGraph_le_addEdge {m n : ℕ} (G : BipartiteTannerGraph m n) (c : Fin m) (v : Fin n) :
    tannerGraph (tannerMatrix G) ≤ tannerGraph (tannerMatrix (addEdge G c v)) :=
  fun _ _ hxy ↦ (tannerGraph_addEdge_adj_iff G c v _ _).mpr (Or.inl hxy)

/-- Degree of variable node `v` in `G`. -/
def vnDeg {m n : ℕ} (G : BipartiteTannerGraph m n) (v : Fin n) : ℕ :=
  (Finset.univ.filter fun c : Fin m ↦ G c v = true).card

theorem vnDeg_def {m n : ℕ} (G : BipartiteTannerGraph m n) (v : Fin n) :
    vnDeg G v = (Finset.univ.filter fun c : Fin m ↦ G c v = true).card := rfl

/-- Degree of check node `c` in `G`. -/
def cnDeg {m n : ℕ} (G : BipartiteTannerGraph m n) (c : Fin m) : ℕ :=
  (Finset.univ.filter fun v : Fin n ↦ G c v = true).card

theorem cnDeg_def {m n : ℕ} (G : BipartiteTannerGraph m n) (c : Fin m) :
    cnDeg G c = (Finset.univ.filter fun v : Fin n ↦ G c v = true).card := rfl

@[simp] theorem vnDeg_emptyTannerGraph (m n : ℕ) (v : Fin n) :
    vnDeg (emptyTannerGraph m n) v = 0 := by simp [vnDeg_def, emptyTannerGraph]

@[simp] theorem cnDeg_emptyTannerGraph (m n : ℕ) (c : Fin m) :
    cnDeg (emptyTannerGraph m n) c = 0 := by simp [cnDeg_def, emptyTannerGraph]

theorem tannerGraph_degree_inl_eq_vnDeg {m n : ℕ} (G : BipartiteTannerGraph m n) (v : Fin n) :
    (tannerGraph (tannerMatrix G)).degree (.inl v) = vnDeg G v := by
  rw [tannerGraph_degree_inl_eq_card_cnNeighbors, cnNeighbors_def, vnDeg_def]
  congr 1; ext c; simp

theorem tannerGraph_degree_inr_eq_cnDeg {m n : ℕ} (G : BipartiteTannerGraph m n) (c : Fin m) :
    (tannerGraph (tannerMatrix G)).degree (.inr c) = cnDeg G c := by
  rw [tannerGraph_degree_inr_eq_card_vnNeighbors, vnNeighbors_def, cnDeg_def]
  congr 1; ext v; simp

/-- Adding a non-adjacent edge `(c, v₀)` increments `vnDeg G v₀` by `1` and preserves `vnDeg` at
all other variable nodes. -/
theorem vnDeg_addEdge_of_not_adj {m n : ℕ} (G : BipartiteTannerGraph m n)
    {c : Fin m} {v₀ : Fin n} (hadj : G c v₀ = false) :
    vnDeg (addEdge G c v₀) v₀ = vnDeg G v₀ + 1 ∧
      ∀ v' : Fin n, v' ≠ v₀ → vnDeg (addEdge G c v₀) v' = vnDeg G v' := by
  refine ⟨?_, fun v' hv' ↦ by rw [vnDeg_def, vnDeg_def]; congr 1; ext c'; simp [addEdge_apply, hv']⟩
  rw [vnDeg_def, vnDeg_def]
  have hfilt : (Finset.univ.filter fun c' : Fin m ↦ addEdge G c v₀ c' v₀ = true) =
      insert c (Finset.univ.filter fun c' : Fin m ↦ G c' v₀ = true) := by
    ext c'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, addEdge_apply,
      and_true, Finset.mem_insert]
    by_cases hc : c' = c <;> simp [hc]
  rw [hfilt, Finset.card_insert_of_notMem (by simp [hadj])]

/-- Subset of check nodes in `K` attaining the minimum check-node degree in `G`. -/
def minDegCNs {m n : ℕ} (G : BipartiteTannerGraph m n) (K : Finset (Fin m)) : Finset (Fin m) :=
  if hK : K.Nonempty then K.filter fun c ↦ cnDeg G c = K.inf' hK (cnDeg G) else ∅

theorem minDegCNs_def {m n : ℕ} (G : BipartiteTannerGraph m n) (K : Finset (Fin m)) :
    minDegCNs G K = if hK : K.Nonempty then
      K.filter fun c ↦ cnDeg G c = K.inf' hK (cnDeg G) else ∅ := rfl

theorem minDegCNs_subset {m n : ℕ} (G : BipartiteTannerGraph m n) (K : Finset (Fin m)) :
    minDegCNs G K ⊆ K := by
  rw [minDegCNs_def]; split_ifs
  · exact Finset.filter_subset _ _
  · exact Finset.empty_subset _

theorem minDegCNs_nonempty {m n : ℕ} (G : BipartiteTannerGraph m n)
    {K : Finset (Fin m)} (hK : K.Nonempty) : (minDegCNs G K).Nonempty := by
  simp only [minDegCNs_def, hK, ↓reduceDIte]
  obtain ⟨c₀, hc₀K, hc₀min⟩ := Finset.exists_min_image K (cnDeg G) hK
  exact ⟨c₀, Finset.mem_filter.mpr ⟨hc₀K, le_antisymm
    ((Finset.le_inf'_iff hK (cnDeg G)).mpr fun c hc ↦ hc₀min c hc)
    (Finset.inf'_le (cnDeg G) hc₀K)⟩⟩

theorem cnDeg_le_of_mem_minDegCNs {m n : ℕ} (G : BipartiteTannerGraph m n)
    {K : Finset (Fin m)} {c c' : Fin m} (hc : c ∈ minDegCNs G K) (hc' : c' ∈ K) :
    cnDeg G c ≤ cnDeg G c' := by
  have hK : K.Nonempty := ⟨c', hc'⟩
  simp only [minDegCNs_def, hK, ↓reduceDIte, Finset.mem_filter] at hc
  exact hc.2.le.trans (Finset.inf'_le (cnDeg G) hc')

/-- Check nodes adjacent to at least one variable node in `V`. -/
def cnAdjSet {m n : ℕ} (G : BipartiteTannerGraph m n) (V : Finset (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter fun c ↦ ∃ v ∈ V, G c v = true

/-- Variable nodes adjacent to at least one check node in `C`. -/
def vnAdjSet {m n : ℕ} (G : BipartiteTannerGraph m n) (C : Finset (Fin m)) : Finset (Fin n) :=
  Finset.univ.filter fun v ↦ ∃ c ∈ C, G c v = true

/-- Simultaneous BFS expansion `(ballVNs G v₀ k, ballCNs G v₀ k)` from root `v₀`. -/
def ballPair {m n : ℕ} (G : BipartiteTannerGraph m n) (v₀ : Fin n) :
    ℕ → Finset (Fin n) × Finset (Fin m)
  | 0 => ({v₀}, cnAdjSet G {v₀})
  | k + 1 =>
    let prev := ballPair G v₀ k
    let nextV := prev.1 ∪ vnAdjSet G prev.2
    (nextV, prev.2 ∪ cnAdjSet G nextV)

/-- Variable nodes reached within `k` BFS tree levels from `v₀` (graph distance `≤ 2k`). -/
def ballVNs {m n : ℕ} (G : BipartiteTannerGraph m n) (v₀ : Fin n) (k : ℕ) : Finset (Fin n) :=
  (ballPair G v₀ k).1

/-- Check nodes reached within `k` BFS tree levels from `v₀` (graph distance `≤ 2k + 1`). -/
def ballCNs {m n : ℕ} (G : BipartiteTannerGraph m n) (v₀ : Fin n) (k : ℕ) : Finset (Fin m) :=
  (ballPair G v₀ k).2

@[simp] theorem ballVNs_zero {m n : ℕ} (G : BipartiteTannerGraph m n) (v₀ : Fin n) :
    ballVNs G v₀ 0 = {v₀} := rfl
@[simp] theorem ballCNs_zero {m n : ℕ} (G : BipartiteTannerGraph m n) (v₀ : Fin n) :
    ballCNs G v₀ 0 = cnAdjSet G {v₀} := rfl
@[simp] theorem ballVNs_succ {m n : ℕ} (G : BipartiteTannerGraph m n) (v₀ : Fin n) (k : ℕ) :
    ballVNs G v₀ (k + 1) = ballVNs G v₀ k ∪ vnAdjSet G (ballCNs G v₀ k) := rfl
@[simp] theorem ballCNs_succ {m n : ℕ} (G : BipartiteTannerGraph m n) (v₀ : Fin n) (k : ℕ) :
    ballCNs G v₀ (k + 1) = ballCNs G v₀ k ∪ cnAdjSet G (ballVNs G v₀ (k + 1)) := rfl

private lemma ballVNs_mono {m n : ℕ} (G : BipartiteTannerGraph m n) (v₀ : Fin n)
    {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) : ballVNs G v₀ k₁ ⊆ ballVNs G v₀ k₂ := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact ih.trans Finset.subset_union_left

private lemma ballCNs_mono {m n : ℕ} (G : BipartiteTannerGraph m n) (v₀ : Fin n)
    {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) : ballCNs G v₀ k₁ ⊆ ballCNs G v₀ k₂ := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact ih.trans Finset.subset_union_left

private lemma ballPair_const_of_ballVNs_eq {m n : ℕ} (G : BipartiteTannerGraph m n) (v₀ : Fin n)
    {k : ℕ} (heq : ballVNs G v₀ (k + 1) = ballVNs G v₀ k) :
    ∀ j : ℕ, ballVNs G v₀ (k + j) = ballVNs G v₀ k ∧ ballCNs G v₀ (k + j) = ballCNs G v₀ k := by
  have hcn0 : ballCNs G v₀ (k + 1) = ballCNs G v₀ k := by
    rw [ballCNs_succ, heq]; refine Finset.union_eq_left.mpr ?_
    cases k with | zero => simp | succ _ => rw [ballCNs_succ]; exact Finset.subset_union_right
  intro j; induction j with
  | zero => simp
  | succ j ih =>
    have hV : ballVNs G v₀ (k + (j + 1)) = ballVNs G v₀ k := by
      rw [← Nat.add_assoc, ballVNs_succ, ih.1, ih.2, ← ballVNs_succ, heq]
    exact ⟨hV, by
      rw [← Nat.add_assoc, ballCNs_succ, ih.2, Nat.add_assoc, hV, ← heq, ← ballCNs_succ, hcn0]⟩

private lemma exists_lt_ballVNs_succ_eq {m n : ℕ} (G : BipartiteTannerGraph m n) (v₀ : Fin n) :
    ∃ k < n, ballVNs G v₀ (k + 1) = ballVNs G v₀ k := by
  by_contra! hne
  have hcard : ∀ j ≤ n, j + 1 ≤ (ballVNs G v₀ j).card := by
    intro j hj; induction j with
    | zero => simp
    | succ j ih =>
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) (Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr
          ⟨ballVNs_mono G v₀ (Nat.le_succ j), (hne j (by omega)).symm⟩)))
  have hle : (ballVNs G v₀ n).card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (ballVNs G v₀ n)
  have := hcard n le_rfl; omega

private lemma ballCNs_subset_add {m n : ℕ} (G : BipartiteTannerGraph m n) (v₀ : Fin n) (k : ℕ) :
    ballCNs G v₀ k ⊆ ballCNs G v₀ (m + n) := by
  by_cases hk : k ≤ m + n
  · exact ballCNs_mono G v₀ hk
  · obtain ⟨k₀, _, heq⟩ := exists_lt_ballVNs_succ_eq G v₀
    have h1 := (ballPair_const_of_ballVNs_eq G v₀ heq (k - k₀)).2
    have h2 := (ballPair_const_of_ballVNs_eq G v₀ heq (m + n - k₀)).2
    rw [Nat.add_sub_of_le (by omega)] at h1; rw [Nat.add_sub_of_le (by omega)] at h2; rw [h1, h2]

private lemma walk_to_inl_mem_ball {m n : ℕ} (G : BipartiteTannerGraph m n) (v₀ : Fin n) :
    ∀ {x : Fin n ⊕ Fin m} (w : (tannerGraph (tannerMatrix G)).Walk x (.inl v₀)),
      match x with
      | .inl v => v ∈ ballVNs G v₀ (w.length / 2)
      | .inr c => c ∈ ballCNs G v₀ (w.length / 2)
  | _, .nil => by simp
  | .inl _, .cons (v := .inl _) hadj _ =>
    False.elim (not_tannerGraph_adj_inl_inl _ _ _ hadj)
  | .inr _, .cons (v := .inr _) hadj _ =>
    False.elim (not_tannerGraph_adj_inr_inr _ _ _ hadj)
  | .inl v, .cons (v := .inr c) hadj q => by
    have ih := walk_to_inl_mem_ball G v₀ q; dsimp only at ih ⊢
    obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp
      (by rw [tannerGraph_walk_even_length_iff]; simp : ¬ Even q.length)
    have hq_div : q.length / 2 = k := by omega
    rw [hq_div] at ih
    rw [show (SimpleGraph.Walk.cons hadj q).length / 2 = k + 1 by
      rw [SimpleGraph.Walk.length_cons]; omega, ballVNs_succ]
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ v, c, ih, (tannerGraph_adj_inl_inr_iff G v c).mp hadj⟩)
  | .inr c, .cons (v := .inl v) hadj q => by
    have ih := walk_to_inl_mem_ball G v₀ q; dsimp only at ih ⊢
    obtain ⟨k, hk⟩ := (tannerGraph_walk_even_length_iff _ q).mpr (by simp)
    have hq_div : q.length / 2 = k := by omega
    rw [hq_div] at ih
    rw [show (SimpleGraph.Walk.cons hadj q).length / 2 = k by
      rw [SimpleGraph.Walk.length_cons]; omega]
    have hmem : c ∈ cnAdjSet G (ballVNs G v₀ k) := Finset.mem_filter.mpr
      ⟨Finset.mem_univ c, v, ih, (tannerGraph_adj_inl_inr_iff G v c).mp hadj.symm⟩
    cases k with
    | zero => simpa using hmem
    | succ _ => rw [ballCNs_succ]; exact Finset.mem_union_right _ hmem

private lemma walk_from_inl_mem_ball {m n : ℕ} (G : BipartiteTannerGraph m n) (v₀ : Fin n)
    {x : Fin n ⊕ Fin m} (w : (tannerGraph (tannerMatrix G)).Walk (.inl v₀) x) :
    match x with
    | .inl v => v ∈ ballVNs G v₀ (w.length / 2)
    | .inr c => c ∈ ballCNs G v₀ (w.length / 2) := by
  have h := walk_to_inl_mem_ball G v₀ w.reverse
  cases x with
  | inl _ => dsimp only at h ⊢; rwa [SimpleGraph.Walk.length_reverse] at h
  | inr _ => dsimp only at h ⊢; rwa [SimpleGraph.Walk.length_reverse] at h

private lemma ball_exists_walk {m n : ℕ} (G : BipartiteTannerGraph m n) (v₀ : Fin n) :
    ∀ k : ℕ,
      (∀ v ∈ ballVNs G v₀ k,
        ∃ w : (tannerGraph (tannerMatrix G)).Walk (.inl v₀) (.inl v), w.length ≤ 2 * k) ∧
      (∀ c ∈ ballCNs G v₀ k,
        ∃ w : (tannerGraph (tannerMatrix G)).Walk (.inl v₀) (.inr c),
          w.length ≤ 2 * k + 1)
  | 0 => ⟨fun v hv ↦ by
      simp only [ballVNs_zero, Finset.mem_singleton] at hv; subst hv; exact ⟨.nil, by simp⟩,
    fun c hc ↦ by
      simp only [ballCNs_zero, cnAdjSet, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton] at hc
      obtain ⟨v, hv, hadj⟩ := hc; subst hv
      exact ⟨((tannerGraph_adj_inl_inr_iff G v c).mpr hadj).toWalk, by simp⟩⟩
  | k + 1 => by
    obtain ⟨ihV, ihC⟩ := ball_exists_walk G v₀ k
    have hV : ∀ v ∈ ballVNs G v₀ (k + 1),
        ∃ w : (tannerGraph (tannerMatrix G)).Walk (.inl v₀) (.inl v),
          w.length ≤ 2 * (k + 1) := by
      intro v hv; rcases Finset.mem_union.mp hv with hv1 | hv2
      · obtain ⟨w, hw⟩ := ihV v hv1; exact ⟨w, by omega⟩
      · simp only [vnAdjSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv2
        obtain ⟨c, hc, hadj⟩ := hv2; obtain ⟨w, hw⟩ := ihC c hc
        exact ⟨w.append ((tannerGraph_adj_inl_inr_iff G v c).mpr hadj).symm.toWalk, by simp; omega⟩
    refine ⟨hV, fun c hc ↦ ?_⟩
    rcases Finset.mem_union.mp hc with hc1 | hc2
    · obtain ⟨w, hw⟩ := ihC c hc1; exact ⟨w, by omega⟩
    · simp only [cnAdjSet, Finset.mem_filter, Finset.mem_univ, true_and] at hc2
      obtain ⟨v, hv, hadj⟩ := hc2; obtain ⟨w, hw⟩ := hV v hv
      exact ⟨w.append ((tannerGraph_adj_inl_inr_iff G v c).mpr hadj).toWalk, by simp; omega⟩

/-- Auxiliary nonemptiness witness for the minimal covering BFS depth in `pegCandidates`. -/
theorem pegCandidates_depth_nonempty {m n : ℕ} (G : BipartiteTannerGraph m n) (v₀ : Fin n)
    (hfull : ballCNs G v₀ (m + n) = Finset.univ) (h0 : ballCNs G v₀ 0 ≠ Finset.univ) :
    ((Finset.range (m + n)).filter fun d ↦ ballCNs G v₀ (d + 1) = Finset.univ).Nonempty := by
  have hmn : 0 < m + n := by
    by_contra! hle; have hm0 : m = 0 := by omega
    subst hm0; exact h0 (Subsingleton.elim _ _)
  exact ⟨m + n - 1, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), by rwa [Nat.sub_add_cancel hmn]⟩⟩

/-- Progressive Edge Growth (`PEG(G, v₀)`) candidate check-node selection: returns `(K, none)`
when check nodes unreachable from `v₀` exist ($g = \infty$), `(Finset.univ, some 2)` when `v₀` is
already adjacent to every check node, and `(K, some (2 * d + 4))` when `d + 1` is the minimum BFS
level covering all check nodes. -/
def pegCandidates {m n : ℕ} (G : BipartiteTannerGraph m n) (v₀ : Fin n) :
    Finset (Fin m) × Option ℕ :=
  if hfull : ballCNs G v₀ (m + n) = Finset.univ then
    if h0 : ballCNs G v₀ 0 = Finset.univ then (Finset.univ, some 2)
    else
      let S := (Finset.range (m + n)).filter fun d ↦ ballCNs G v₀ (d + 1) = Finset.univ
      let d := S.min' (pegCandidates_depth_nonempty G v₀ hfull h0)
      (Finset.univ \ ballCNs G v₀ d, some (2 * d + 4))
  else (Finset.univ \ ballCNs G v₀ (m + n), none)

theorem pegCandidates_def {m n : ℕ} (G : BipartiteTannerGraph m n) (v₀ : Fin n) :
    pegCandidates G v₀ =
      if hfull : ballCNs G v₀ (m + n) = Finset.univ then
        if h0 : ballCNs G v₀ 0 = Finset.univ then (Finset.univ, some 2)
        else
          let S := (Finset.range (m + n)).filter fun d ↦ ballCNs G v₀ (d + 1) = Finset.univ
          let d := S.min' (pegCandidates_depth_nonempty G v₀ hfull h0)
          (Finset.univ \ ballCNs G v₀ d, some (2 * d + 4))
      else (Finset.univ \ ballCNs G v₀ (m + n), none) := rfl

private lemma sdiff_univ_nonempty_of_ne_univ {α : Type*} [Fintype α] [DecidableEq α]
    {s : Finset α} (hs : s ≠ Finset.univ) : (Finset.univ \ s).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]; intro hemp
  exact hs (Finset.eq_univ_iff_forall.mpr fun x ↦ by
    by_contra hx; have hm : x ∈ Finset.univ \ s := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
    rw [hemp] at hm; exact Finset.notMem_empty x hm)

/-- Whenever `0 < m`, `(pegCandidates G v₀).1` is nonempty. -/
theorem pegCandidates_nonempty {m n : ℕ} (hm : 0 < m) (G : BipartiteTannerGraph m n)
    (v₀ : Fin n) : (pegCandidates G v₀).1.Nonempty := by
  by_cases hfull : ballCNs G v₀ (m + n) = Finset.univ
  · by_cases h0 : ballCNs G v₀ 0 = Finset.univ
    · simp only [pegCandidates_def, hfull, h0, ↓reduceDIte]; exact ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    · simp only [pegCandidates_def, hfull, h0, ↓reduceDIte]
      let S := (Finset.range (m + n)).filter fun d ↦ ballCNs G v₀ (d + 1) = Finset.univ
      let hne := pegCandidates_depth_nonempty G v₀ hfull h0
      refine sdiff_univ_nonempty_of_ne_univ ?_
      rcases hd_eq : S.min' hne with _ | d'
      · exact h0
      · intro heq
        have hd_lt := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem S hne)).1
        have hle := Finset.min'_le S d'
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), heq⟩)
        omega
  · simp only [pegCandidates_def, hfull, ↓reduceDIte]; exact sdiff_univ_nonempty_of_ne_univ hfull

/-- Whenever `vnDeg G v₀ < m`, every candidate check node `c ∈ (pegCandidates G v₀).1` is not yet
connected to `v₀` (`G c v₀ = false`). -/
theorem pegCandidates_not_adj {m n : ℕ} (G : BipartiteTannerGraph m n) (v₀ : Fin n)
    (hdeg : vnDeg G v₀ < m) {c : Fin m} (hc : c ∈ (pegCandidates G v₀).1) :
    G c v₀ = false := by
  have h0_eq : ballCNs G v₀ 0 = Finset.univ.filter fun c' : Fin m ↦ G c' v₀ = true := by
    ext c'; simp [ballCNs_zero, cnAdjSet]
  have h0_ne : ballCNs G v₀ 0 ≠ Finset.univ := fun heq ↦ by
    have hcard := congrArg Finset.card heq
    rw [h0_eq, ← vnDeg_def, Finset.card_univ, Fintype.card_fin] at hcard; omega
  have hnot0 : c ∉ ballCNs G v₀ 0 := by
    by_cases hfull : ballCNs G v₀ (m + n) = Finset.univ
    · simp only [pegCandidates_def, hfull, h0_ne, ↓reduceDIte] at hc
      exact fun hc0 ↦ (Finset.mem_sdiff.mp hc).2 (ballCNs_mono G v₀ (Nat.zero_le _) hc0)
    · simp only [pegCandidates_def, hfull, ↓reduceDIte] at hc
      exact fun hc0 ↦ (Finset.mem_sdiff.mp hc).2 (ballCNs_mono G v₀ (Nat.zero_le _) hc0)
  rw [h0_eq, Finset.mem_filter] at hnot0
  cases h : G c v₀
  · rfl
  · exact False.elim (hnot0 ⟨Finset.mem_univ c, h⟩)

private def transferWalk {V : Type*} {G G' : SimpleGraph V} :
    ∀ {u v : V} (p : G'.Walk u v),
      (∀ {x y : V}, G'.Adj x y → s(x, y) ∈ p.edges → G.Adj x y) → G.Walk u v
  | _, _, .nil, _ => .nil
  | _, _, .cons h q, hp =>
    .cons (hp h (List.mem_cons_self ..))
      (transferWalk q fun h' he ↦ hp h' (List.mem_cons_of_mem _ he))

private lemma transferWalk_length {V : Type*} {G G' : SimpleGraph V} :
    ∀ {u v : V} (p : G'.Walk u v) (hp : ∀ {x y : V}, G'.Adj x y → s(x, y) ∈ p.edges → G.Adj x y),
      (transferWalk p hp).length = p.length
  | _, _, .nil, _ => rfl
  | _, _, .cons _ q, hp => by
    simp only [transferWalk, SimpleGraph.Walk.length_cons]
    exact congrArg (· + 1) (transferWalk_length q fun h' he ↦ hp h' (List.mem_cons_of_mem _ he))

private lemma transferWalk_support {V : Type*} {G G' : SimpleGraph V} :
    ∀ {u v : V} (p : G'.Walk u v) (hp : ∀ {x y : V}, G'.Adj x y → s(x, y) ∈ p.edges → G.Adj x y),
      (transferWalk p hp).support = p.support
  | _, _, .nil, _ => rfl
  | _, _, .cons _ q, hp => by
    simp only [transferWalk, SimpleGraph.Walk.support_cons]
    exact congrArg (_ :: ·) (transferWalk_support q fun h' he ↦ hp h' (List.mem_cons_of_mem _ he))

private lemma transferWalk_edges {V : Type*} {G G' : SimpleGraph V} :
    ∀ {u v : V} (p : G'.Walk u v) (hp : ∀ {x y : V}, G'.Adj x y → s(x, y) ∈ p.edges → G.Adj x y),
      (transferWalk p hp).edges = p.edges
  | _, _, .nil, _ => rfl
  | _, _, .cons _ q, hp => by
    simp only [transferWalk, SimpleGraph.Walk.edges_cons]
    exact congrArg (_ :: ·) (transferWalk_edges q fun h' he ↦ hp h' (List.mem_cons_of_mem _ he))

private lemma isCycle_open_at_edge {V : Type*} {G : SimpleGraph V}
    {a u v : V} {w : G.Walk a a} (hw : w.IsCycle) (he : s(u, v) ∈ w.edges) :
    ∃ p : G.Walk u v, p.IsPath ∧ p.length + 1 = w.length ∧ s(u, v) ∉ p.edges := by
  classical
  have hu : u ∈ w.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges w he
  let w₁ : G.Walk u u := w.rotate u hu
  have hw₁ : w₁.IsCycle := hw.rotate hu
  have hlen₁ : w₁.length = w.length := SimpleGraph.Walk.length_rotate w u hu
  have he₁ : s(u, v) ∈ w₁.edges := (SimpleGraph.Walk.rotate_edges w u hu).mem_iff.mpr he
  cases hw₁_eq : w₁ with
  | nil => exact False.elim (hw₁.ne_nil hw₁_eq)
  | @cons _ b _ hadj q =>
    rw [hw₁_eq] at hw₁ hlen₁ he₁
    obtain ⟨hq_path, hnot_edge⟩ := (SimpleGraph.Walk.cons_isCycle_iff q hadj).mp hw₁
    by_cases hbv : b = v
    · subst hbv
      exact ⟨q.reverse, hq_path.reverse, by simp [← hlen₁], by simpa using hnot_edge⟩
    · have he_q : s(u, v) ∈ q.edges := by
        simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, Sym2.eq_iff] at he₁
        rcases he₁ with (⟨_, h⟩ | ⟨h, _⟩) | h2
        · exact False.elim (hbv h.symm)
        · exact False.elim (hadj.ne h)
        · exact h2
      let qr : G.Walk u b := q.reverse
      have hqr_path : qr.IsPath := hq_path.reverse
      have he_qr : s(u, v) ∈ qr.edges := by simpa [qr] using he_q
      cases hqr_eq : qr with
      | nil => simp [hqr_eq] at he_qr
      | @cons _ b₂ _ hadj₂ q₂ =>
        rw [hqr_eq] at hqr_path he_qr
        obtain ⟨hq₂_path, hu_not_q₂⟩ := (SimpleGraph.Walk.cons_isPath_iff hadj₂ q₂).mp hqr_path
        have hnot_q₂ : s(u, v) ∉ q₂.edges := fun h ↦
          hu_not_q₂ (SimpleGraph.Walk.fst_mem_support_of_mem_edges q₂ h)
        have hb₂v : b₂ = v := by
          simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, Sym2.eq_iff] at he_qr
          rcases he_qr with (⟨_, h⟩ | ⟨h, _⟩) | h2
          · exact h.symm
          · exact False.elim (hadj₂.ne h)
          · exact False.elim (hnot_q₂ (by simpa [Sym2.eq_iff] using h2))
        subst hb₂v
        have hlen_qr : (SimpleGraph.Walk.cons hadj₂ q₂).length = q.length := by
          rw [← hqr_eq]; simp [qr]
        have hnot_cat : s(u, b₂) ∉ (q₂.concat hadj.symm).edges := by
          rw [SimpleGraph.Walk.concat_eq_append, SimpleGraph.Walk.edges_append, List.mem_append]
          rintro (h1 | h2)
          · exact hnot_q₂ h1
          · simp only [SimpleGraph.Adj.edges_toWalk, List.mem_singleton, Sym2.eq_iff] at h2
            rcases h2 with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hadj.ne h1
            · exact hbv h2.symm
        refine ⟨(q₂.concat hadj.symm).reverse,
          (hq₂_path.concat hu_not_q₂ hadj.symm).reverse, ?_, ?_⟩
        · rw [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_concat]
          simp only [SimpleGraph.Walk.length_cons] at hlen_qr hlen₁; omega
        · rwa [SimpleGraph.Walk.edges_reverse, List.mem_reverse]

private lemma walk_addEdge_to_base {m n : ℕ} (G : BipartiteTannerGraph m n)
    (v₀ : Fin n) (c : Fin m) {x y : Fin n ⊕ Fin m}
    (p : (tannerGraph (tannerMatrix (addEdge G c v₀))).Walk x y)
    (hnot : s(.inl v₀, .inr c) ∉ p.edges) :
    ∃ p₀ : (tannerGraph (tannerMatrix G)).Walk x y,
      p₀.length = p.length ∧ p₀.support = p.support ∧ p₀.edges = p.edges := by
  have hp : ∀ {u w : Fin n ⊕ Fin m},
      (tannerGraph (tannerMatrix (addEdge G c v₀))).Adj u w →
      s(u, w) ∈ p.edges → (tannerGraph (tannerMatrix G)).Adj u w := fun hadj he ↦
    ((tannerGraph_addEdge_adj_iff G c v₀ _ _).mp hadj).resolve_right fun heq ↦ hnot (heq ▸ he)
  exact ⟨transferWalk p hp, transferWalk_length p hp, transferWalk_support p hp,
    transferWalk_edges p hp⟩

lemma mem_cyclesOfLength_of_not_mem_new_edge {m n : ℕ} (G : BipartiteTannerGraph m n)
    (v₀ : Fin n) (c : Fin m) {g : ℕ} {a : Fin n ⊕ Fin m}
    (w : (tannerGraph (tannerMatrix (addEdge G c v₀))).Walk a a)
    (hw : w.IsCycle) (hlen : w.length = g) (he : s(.inl v₀, .inr c) ∉ w.edges) :
    w.edges.toFinset ∈ cyclesOfLength (tannerMatrix G) g := by
  obtain ⟨w₀, hlen₀, hsupp₀, hedges₀⟩ := walk_addEdge_to_base G v₀ c w he
  have hne₀ : w₀ ≠ .nil := by
    rintro rfl; simp at hlen₀; exact hw.not_nil (SimpleGraph.Walk.length_eq_zero_iff.mp hlen₀.symm)
  have hw₀ : w₀.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def, hsupp₀, hedges₀]
    exact ⟨hw.1.edges_nodup, hne₀, hw.2⟩
  exact (mem_cyclesOfLength_iff _ g _).mpr ((isTannerCycleEdgeSet_def _ g _).mpr
    ⟨a, w₀, hw₀, hlen₀.trans hlen, congrArg List.toFinset hedges₀⟩)

/-- When `(pegCandidates G v₀).2 = none`, `c` and `v₀` lie in different connected components of
`tannerGraph (tannerMatrix G)`, and adding edge `(c, v₀)` creates no new cycles. -/
theorem pegCandidates_none_no_cycle {m n : ℕ} (G : BipartiteTannerGraph m n) (v₀ : Fin n)
    {c : Fin m} (hnone : (pegCandidates G v₀).2 = none)
    (hc : c ∈ (pegCandidates G v₀).1) :
    ¬ (tannerGraph (tannerMatrix G)).Reachable (.inl v₀) (.inr c) ∧
      ∀ g : ℕ, cyclesOfLength (tannerMatrix (addEdge G c v₀)) g =
        cyclesOfLength (tannerMatrix G) g := by
  have hnot_ball : c ∉ ballCNs G v₀ (m + n) := by
    by_cases hfull : ballCNs G v₀ (m + n) = Finset.univ
    · simp only [pegCandidates_def, hfull, ↓reduceDIte] at hnone; split_ifs at hnone
    · simp only [pegCandidates_def, hfull, ↓reduceDIte] at hc; exact (Finset.mem_sdiff.mp hc).2
  have hnreach : ¬ (tannerGraph (tannerMatrix G)).Reachable (.inl v₀) (.inr c) :=
    fun ⟨w⟩ ↦ hnot_ball (ballCNs_subset_add G v₀ (w.length / 2) (walk_from_inl_mem_ball G v₀ w))
  refine ⟨hnreach, fun g ↦ ?_⟩; ext E
  rw [mem_cyclesOfLength_iff, mem_cyclesOfLength_iff, isTannerCycleEdgeSet_def,
    isTannerCycleEdgeSet_def]
  constructor
  · rintro ⟨a, w, hw, hlen, rfl⟩
    by_cases he : s(.inl v₀, .inr c) ∈ w.edges
    · obtain ⟨p, _, _, hnot⟩ := isCycle_open_at_edge hw he
      obtain ⟨p₀, _, _, _⟩ := walk_addEdge_to_base G v₀ c p hnot; exact False.elim (hnreach ⟨p₀⟩)
    · exact (isTannerCycleEdgeSet_def _ g _).mp ((mem_cyclesOfLength_iff _ g _).mp
        (mem_cyclesOfLength_of_not_mem_new_edge G v₀ c w hw hlen he))
  · rintro ⟨a, w, hw, hlen, rfl⟩
    exact ⟨a, w.map (SimpleGraph.Hom.ofLE (tannerGraph_le_addEdge G c v₀)),
      hw.map Function.injective_id, by simpa using hlen, by simp⟩

private lemma pegCandidates_some_dist_eq {m n : ℕ} (G : BipartiteTannerGraph m n) (v₀ : Fin n)
    {c : Fin m} {g : ℕ} (hsome : (pegCandidates G v₀).2 = some g) (hg : 4 ≤ g)
    (hc : c ∈ (pegCandidates G v₀).1) :
    ∃ d : ℕ, g = 2 * d + 4 ∧ c ∉ ballCNs G v₀ d ∧ ballCNs G v₀ (d + 1) = Finset.univ := by
  by_cases hfull : ballCNs G v₀ (m + n) = Finset.univ
  · by_cases h0 : ballCNs G v₀ 0 = Finset.univ
    · simp only [pegCandidates_def, hfull, h0, ↓reduceDIte] at hsome; injection hsome; omega
    · simp only [pegCandidates_def, hfull, h0, ↓reduceDIte] at hc hsome; injection hsome with hgd
      let S := (Finset.range (m + n)).filter fun d ↦ ballCNs G v₀ (d + 1) = Finset.univ
      let hne := pegCandidates_depth_nonempty G v₀ hfull h0
      exact ⟨S.min' hne, hgd.symm, (Finset.mem_sdiff.mp hc).2,
        (Finset.mem_filter.mp (Finset.min'_mem S hne)).2⟩
  · simp only [pegCandidates_def, hfull, ↓reduceDIte] at hsome; simp at hsome

/-- When `(pegCandidates G v₀).2 = some g` with `4 ≤ g`, no cycle of length `< g` in
`addEdge G c v₀` passes through `(c, v₀)`. -/
theorem pegCandidates_some_girth_bound {m n : ℕ} (G : BipartiteTannerGraph m n) (v₀ : Fin n)
    {c : Fin m} {g : ℕ} (hsome : (pegCandidates G v₀).2 = some g) (hg : 4 ≤ g)
    (hc : c ∈ (pegCandidates G v₀).1) :
    ∀ (a : Fin n ⊕ Fin m)
      (w : (tannerGraph (tannerMatrix (addEdge G c v₀))).Walk a a),
      w.IsCycle → s(.inl v₀, .inr c) ∈ w.edges → g ≤ w.length := by
  obtain ⟨d, rfl, hnot_d, _⟩ := pegCandidates_some_dist_eq G v₀ hsome hg hc
  intro a w hw he
  obtain ⟨p, _, hp_len, hnot⟩ := isCycle_open_at_edge hw he
  obtain ⟨p₀, hp₀_len, _, _⟩ := walk_addEdge_to_base G v₀ c p hnot
  have hdiv : d < p₀.length / 2 := by
    by_contra! hle; exact hnot_d (ballCNs_mono G v₀ hle (walk_from_inl_mem_ball G v₀ p₀))
  obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp
    (by rw [tannerGraph_walk_even_length_iff]; simp : ¬ Even p₀.length)
  omega

/-- When `(pegCandidates G v₀).2 = some g` with `4 ≤ g`, adding `(c, v₀)` for
`c ∈ (pegCandidates G v₀).1` creates at least one `g`-cycle passing through `(c, v₀)`. -/
theorem pegCandidates_some_exists_cycle {m n : ℕ} (G : BipartiteTannerGraph m n) (v₀ : Fin n)
    {c : Fin m} {g : ℕ} (hsome : (pegCandidates G v₀).2 = some g) (hg : 4 ≤ g)
    (hc : c ∈ (pegCandidates G v₀).1) :
    ∃ (w : (tannerGraph (tannerMatrix (addEdge G c v₀))).Walk (.inr c) (.inr c)),
      w.IsCycle ∧ w.length = g ∧ s(.inl v₀, .inr c) ∈ w.edges := by
  obtain ⟨d, rfl, hnot_d, hfull_d1⟩ := pegCandidates_some_dist_eq G v₀ hsome hg hc
  obtain ⟨q, hq_len⟩ := (ball_exists_walk G v₀ (d + 1)).2 c (hfull_d1 ▸ Finset.mem_univ c)
  obtain ⟨p, hp_path, hp_dist⟩ := SimpleGraph.Reachable.exists_path_of_dist ⟨q⟩
  have hp_le : p.length ≤ 2 * d + 3 := by
    rw [hp_dist]; exact (SimpleGraph.dist_le q).trans (by omega)
  have hdiv : d < p.length / 2 := by
    by_contra! hle; exact hnot_d (ballCNs_mono G v₀ hle (walk_from_inl_mem_ball G v₀ p))
  obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp
    (by rw [tannerGraph_walk_even_length_iff]; simp : ¬ Even p.length)
  have hp_eq : p.length = 2 * d + 3 := by omega
  have hnot_adj_G : ¬ (tannerGraph (tannerMatrix G)).Adj (.inr c) (.inl v₀) :=
    fun hadj ↦ hnot_d (ballCNs_mono G v₀ (Nat.zero_le d) (Finset.mem_filter.mpr
      ⟨Finset.mem_univ c, v₀, Finset.mem_singleton_self v₀,
        (tannerGraph_adj_inl_inr_iff G v₀ c).mp hadj.symm⟩))
  let p' := p.map (SimpleGraph.Hom.ofLE (tannerGraph_le_addEdge G c v₀))
  have hnot_edge : s(.inr c, .inl v₀) ∉ p'.edges := by
    intro he; rw [SimpleGraph.Walk.edges_map, List.mem_map] at he
    obtain ⟨e, he_p, heq⟩ := he; have hadj_e := p.edges_subset_edgeSet he_p
    rw [SimpleGraph.Hom.coe_ofLE] at heq
    have heq' : e = s(.inr c, .inl v₀) := by simpa using heq
    rw [heq', SimpleGraph.mem_edgeSet] at hadj_e
    exact hnot_adj_G hadj_e
  have hadj_new : (tannerGraph (tannerMatrix (addEdge G c v₀))).Adj (.inr c) (.inl v₀) := by
    rw [tannerGraph_adj_inr_inl, tannerMatrix_ne_zero_iff, addEdge_apply]; simp
  refine ⟨.cons hadj_new p', (SimpleGraph.Walk.cons_isCycle_iff p' hadj_new).mpr
    ⟨hp_path.map Function.injective_id, hnot_edge⟩, by simp [p', hp_eq], by simp [Sym2.eq_swap]⟩

/-- Minimum-selecting choice over a nonempty finset `K : Finset (Fin m)`. -/
noncomputable def argminFinset {m : ℕ} {α : Type*} [LinearOrder α]
    (K : Finset (Fin m)) (hK : K.Nonempty) (f : Fin m → α) : Fin m :=
  (Finset.exists_min_image K f hK).choose

theorem argminFinset_mem {m : ℕ} {α : Type*} [LinearOrder α]
    (K : Finset (Fin m)) (hK : K.Nonempty) (f : Fin m → α) :
    argminFinset K hK f ∈ K :=
  (Finset.exists_min_image K f hK).choose_spec.1

theorem argminFinset_le {m : ℕ} {α : Type*} [LinearOrder α]
    (K : Finset (Fin m)) (hK : K.Nonempty) (f : Fin m → α) {c : Fin m} (hc : c ∈ K) :
    f (argminFinset K hK f) ≤ f c :=
  (Finset.exists_min_image K f hK).choose_spec.2 c hc

/-- Minimum-degree check-node selection among `PEG` candidates for variable node `v`. -/
noncomputable def pegSelectMinDeg {m n : ℕ} (hm : 0 < m)
    (G : BipartiteTannerGraph m n) (v : Fin n) : Fin m :=
  argminFinset (minDegCNs G (pegCandidates G v).1)
    (minDegCNs_nonempty G (pegCandidates_nonempty hm G v)) (cnDeg G)

lemma pegSelectMinDeg_mem_candidates {m n : ℕ} (hm : 0 < m)
    (G : BipartiteTannerGraph m n) (v : Fin n) :
    pegSelectMinDeg hm G v ∈ (pegCandidates G v).1 :=
  minDegCNs_subset G _ (argminFinset_mem _ _ (cnDeg G))

private lemma iterate_step_vnDeg {m n : ℕ} {S : Type*} (proj : S → BipartiteTannerGraph m n)
    (step : S → Fin n → S)
    (hstep : ∀ (st : S) (v : Fin n), vnDeg (proj st) v < m →
      vnDeg (proj (step st v)) v = vnDeg (proj st) v + 1 ∧
        ∀ v' : Fin n, v' ≠ v → vnDeg (proj (step st v)) v' = vnDeg (proj st) v') :
    ∀ (k : ℕ) (st : S) (v : Fin n), vnDeg (proj st) v + k ≤ m →
      vnDeg (proj ((fun s ↦ step s v)^[k] st)) v = vnDeg (proj st) v + k ∧
        ∀ v' : Fin n, v' ≠ v →
          vnDeg (proj ((fun s ↦ step s v)^[k] st)) v' = vnDeg (proj st) v'
  | 0, st, v, _ => ⟨by simp, fun _ _ ↦ rfl⟩
  | k + 1, st, v, hle => by
    obtain ⟨h1, h2⟩ := hstep st v (by omega)
    obtain ⟨ih1, ih2⟩ := iterate_step_vnDeg proj step hstep k (step st v) v (by omega)
    rw [Function.iterate_succ_apply, ih1, h1]
    exact ⟨by omega, fun v' hv' ↦ (ih2 v' hv').trans (h2 v' hv')⟩

private lemma foldl_iterate_vnDeg {m n : ℕ} {S : Type*}
    (proj : S → BipartiteTannerGraph m n) (step : S → Fin n → S)
    (hstep : ∀ (st : S) (v : Fin n), vnDeg (proj st) v < m →
      vnDeg (proj (step st v)) v = vnDeg (proj st) v + 1 ∧
        ∀ v' : Fin n, v' ≠ v → vnDeg (proj (step st v)) v' = vnDeg (proj st) v')
    (d_v : ℕ) (hd : d_v ≤ m) :
    ∀ (vs : List (Fin n)) (st : S), vs.Nodup → (∀ v ∈ vs, vnDeg (proj st) v = 0) →
      (∀ v ∈ vs,
        vnDeg (proj (vs.foldl (fun s v ↦ (fun u ↦ step u v)^[d_v] s) st)) v = d_v) ∧
      (∀ v ∉ vs,
        vnDeg (proj (vs.foldl (fun s v ↦ (fun u ↦ step u v)^[d_v] s) st)) v =
          vnDeg (proj st) v)
  | [], st, _, _ => ⟨fun _ h ↦ False.elim (List.not_mem_nil h), fun _ _ ↦ rfl⟩
  | v :: vs, st, hnodup, hzero => by
    rw [List.nodup_cons] at hnodup; obtain ⟨hv_notMem, hnodup_vs⟩ := hnodup
    have hv0 : vnDeg (proj st) v = 0 := hzero v List.mem_cons_self
    obtain ⟨hstep_v, hstep_other⟩ := iterate_step_vnDeg proj step hstep d_v st v (by omega)
    let st₁ := (fun u ↦ step u v)^[d_v] st
    obtain ⟨ih_in, ih_out⟩ := foldl_iterate_vnDeg proj step hstep d_v hd vs st₁ hnodup_vs
      (fun u hu ↦ by
        rw [hstep_other u (fun h ↦ hv_notMem (h ▸ hu)), hzero u (List.mem_cons_of_mem _ hu)])
    dsimp [List.foldl]
    refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
    · rcases List.mem_cons.mp hu with rfl | hu'
      · rw [ih_out u hv_notMem, hstep_v, hv0, zero_add]
      · exact ih_in u hu'
    · rw [ih_out u (fun hm ↦ hu (List.mem_cons_of_mem _ hm)),
        hstep_other u (fun h ↦ hu (h ▸ List.mem_cons_self))]

lemma finRange_foldl_vnDeg {m n : ℕ} {S : Type*} (proj : S → BipartiteTannerGraph m n)
    (init : S) (hinit : proj init = emptyTannerGraph m n) (step : S → Fin n → S)
    (hstep : ∀ (st : S) (v : Fin n), vnDeg (proj st) v < m →
      vnDeg (proj (step st v)) v = vnDeg (proj st) v + 1 ∧
        ∀ v' : Fin n, v' ≠ v → vnDeg (proj (step st v)) v' = vnDeg (proj st) v')
    {d_v : ℕ} (hd : d_v ≤ m) (v : Fin n) :
    vnDeg (proj ((List.finRange n).foldl (fun s u ↦ (fun w ↦ step w u)^[d_v] s) init)) v = d_v :=
  (foldl_iterate_vnDeg proj step hstep d_v hd (List.finRange n) init
    (List.nodup_finRange n) (fun u _ ↦ by rw [hinit, vnDeg_emptyTannerGraph])).1
    v (List.mem_finRange v)

end BipartiteTanner

end Papers.arxiv_2108_13332
