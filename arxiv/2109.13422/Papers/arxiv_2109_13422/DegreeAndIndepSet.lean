module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Bradshaw, "Hat guessing number and
   guaranteed subgraphs", arXiv:2109.13422, https://arxiv.org/abs/2109.13422. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2109.13422/README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.HatGuessing
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Data.Set.Card

import PaperLib.Combinatorics.SimpleGraph.RootedTree
import PaperLib.Probability.Combinatorics.LovaszLocalLemma
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated
import Mathlib.MeasureTheory.Measure.Count

/-!
# Maximum-Degree Bounds, Forest Hat Guessing Number, and Independent-Set Peeling

This module formalizes the foundational hat-guessing tools and intermediate bounds used in
Peter Bradshaw, *On the hat guessing number and guaranteed subgraphs* (`arXiv:2109.13422v2`),
proved under standard Lean axioms:

1. **Coloring characterization, complete graphs, and subgraph monotonicity**:
   adversary coloring equivalence `G.hatGuessingNumber < q`, Feige's exact value
   $\mathrm{HG}(K_n) = n$ on `Fin n`, and monotonicity of `SimpleGraph.HasWinningStrategy` and
   `SimpleGraph.hatGuessingNumber` under injective subgraph copies (`SimpleGraph.Copy` and `⊑`).
2. **Acyclic / forest bound**: Butler–Hajiaghayi–Kleinberg–Leighton's bound
   $\mathrm{HG}(G) \le 2$ for every finite acyclic graph (forest), proved by rooted-sector
   induction on connected tree components.
3. **Maximum-degree Lovász Local Lemma bound**: Farnik's bound $\mathrm{HG}(G) < e t$ whenever
   every vertex of a finite graph has strictly fewer than $t$ neighbors ($t \ge 1$), and its
   specialization $\mathrm{HG}(G) < e (\Delta(G) + 1)$.
4. **Bounded-degree independent-set peeling**: the bound $\mathrm{HG}(G) \le \ell^r$ when an
   independent set $U \subseteq V(G)$ of degree at most $r \ge 1$ satisfies
   $\mathrm{HG}(G \setminus U) < \ell$ ($\ell \ge 2$), iterated $(k - 1)$-colorable peeling of
   low-degree vertices, and a concrete connected cyclic paw-graph witness on `Fin 4`.

## Main declarations

- `Papers.«arxiv-2109.13422».hatGuessingNumber_lt_iff_forall_strategy`: graph-coloring
  characterization of $\mathrm{HG}(G) < q$.
- `Papers.«arxiv-2109.13422».hatGuessingNumber_completeGraph`: exact value
  $\mathrm{HG}(K_n) = n$.
- `Papers.«arxiv-2109.13422».hasWinningStrategy_of_copy`,
  `Papers.«arxiv-2109.13422».hatGuessingNumber_le_of_copy`,
  `Papers.«arxiv-2109.13422».hatGuessingNumber_le_of_isContained`: subgraph monotonicity.
- `Papers.«arxiv-2109.13422».hatGuessingNumber_le_two_of_isAcyclic`: forest bound
  $\mathrm{HG}(G) \le 2$.
- `Papers.«arxiv-2109.13422».hatGuessingNumber_lt_exp_mul_of_forall_ncard_neighborSet_lt`,
  `Papers.«arxiv-2109.13422».hatGuessingNumber_lt_exp_mul_maxDegree_add_one`: Farnik's
  Lovász Local Lemma maximum-degree bound $\mathrm{HG}(G) < e t$.
- `Papers.«arxiv-2109.13422».hatGuessingNumber_le_pow_of_isIndepSet`,
  `Papers.«arxiv-2109.13422».hatGuessingNumber_le_pow_of_isIndepSet_degree`: bounded-degree
  independent-set bound $\mathrm{HG}(G) \le \ell^r$.
- `Papers.«arxiv-2109.13422».hatGuessingNumber_lt_iter_pow_of_colorable`: iterated peeling
  bound $\mathrm{HG}(G) < (x \mapsto x^k)^k(m)$ under $(k - 1)$-colorability.
- `Papers.«arxiv-2109.13422».pawGraph`, `Papers.«arxiv-2109.13422».pawGraph_indepSet_witness`:
  connected cyclic $4$-vertex paw-graph witness for bounded-degree independent-set peeling.

## Source correspondence

Corresponds to `Hats_forbiddden_tree.tex`:
- Section 1 (lines 68–82): `hatGuessingNumber_completeGraph`,
  `hatGuessingNumber_lt_iff_forall_strategy`, `hasWinningStrategy_of_copy`,
  `hatGuessingNumber_le_of_copy`, `hatGuessingNumber_le_of_isContained`,
  `hatGuessingNumber_le_two_of_isAcyclic`.
- Section 2, Lemma 2.1 (`\label{lem:IS}`, lines 114–121) and proof of Theorem 2.2
  (`\label{thm:t-ary}`, lines 130–137): `hatGuessingNumber_le_pow_of_isIndepSet`,
  `hatGuessingNumber_le_pow_of_isIndepSet_degree`,
  `hatGuessingNumber_lt_exp_mul_of_forall_ncard_neighborSet_lt`,
  `hatGuessingNumber_lt_exp_mul_maxDegree_add_one`,
  `hatGuessingNumber_lt_iter_pow_of_colorable`.

## Formalization notes

None.
-/

@[expose] public section

open scoped Finset SimpleGraph ENNReal
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2109_13422

/-! ### 1. Coloring Characterization, Complete Graphs, and Subgraph Copy Monotonicity -/

/-- Graph-coloring characterization of $\mathrm{HG}(G) < q$: for $q > 0$, a finite graph $G$ has
hat guessing number strictly less than $q$ if and only if for every $q$-color strategy $S$, there
exists a hat assignment $\varphi : V \to \mathrm{Fin}\;q$ under which every vertex guesses
incorrectly. -/
theorem hatGuessingNumber_lt_iff_forall_strategy {V : Type*} [Finite V] {G : SimpleGraph V}
    {q : ℕ} (hq : 0 < q) :
    G.hatGuessingNumber < q ↔
      ∀ S : G.HatStrategy (Fin q), ∃ φ : V → Fin q, ∀ v : V, S.eval φ v ≠ φ v := by
  have h1 : G.hatGuessingNumber < q ↔ ¬ G.HasWinningStrategy q := by
    rw [SimpleGraph.hasWinningStrategy_iff_pos_le]
    omega
  rw [h1, SimpleGraph.hasWinningStrategy_iff]
  simp only [hq, true_and, not_exists, SimpleGraph.HatStrategy.isWinning_iff]
  constructor <;> intro h S
  · have hS := h S
    push Not at hS
    exact hS
  · intro hwin
    obtain ⟨φ, hφ⟩ := h S
    obtain ⟨v, hv⟩ := hwin φ
    exact hφ v hv

/-- Feige's theorem on complete graphs: for every $n \in \mathbb{N}$, the complete graph $K_n$ on
`Fin n` satisfies $\mathrm{HG}(K_n) = n$. -/
theorem hatGuessingNumber_completeGraph (n : ℕ) :
    (⊤ : SimpleGraph (Fin n)).hatGuessingNumber = n := by
  rcases n with _ | k
  · exact SimpleGraph.hatGuessingNumber_of_isEmpty _
  · classical
    refine le_antisymm
      ((SimpleGraph.hatGuessingNumber_le_card _).trans_eq (Fintype.card_fin (k + 1))) ?_
    let G : SimpleGraph (Fin (k + 1)) := ⊤
    let S : G.HatStrategy (Fin (k + 1)) :=
      ⟨fun u σ ↦ u - ∑ w : G.neighborSet u, σ w⟩
    have hwin : G.HasWinningStrategy (k + 1) := by
      rw [SimpleGraph.hasWinningStrategy_iff]
      refine ⟨Nat.succ_pos k, S, ?_⟩
      rw [SimpleGraph.HatStrategy.isWinning_iff]
      intro c
      let s : Fin (k + 1) := ∑ v : Fin (k + 1), c v
      refine ⟨s, ?_⟩
      rw [SimpleGraph.HatStrategy.eval_mk]
      have hsum : (∑ w : G.neighborSet s, c w.1) = ∑ v ∈ Finset.univ.erase s, c v := by
        refine Finset.sum_bij (fun w _ ↦ w.1) (fun w _ ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun v hv ↦ ?_) (fun _ _ ↦ rfl)
        · exact Finset.mem_erase.mpr ⟨(G.ne_of_adj w.2).symm, Finset.mem_univ _⟩
        · exact ⟨⟨v, (Finset.mem_erase.mp hv).1.symm⟩, Finset.mem_univ _, rfl⟩
      have htot : c s + ∑ v ∈ Finset.univ.erase s, c v = s :=
        Finset.add_sum_erase Finset.univ c (Finset.mem_univ s)
      rw [hsum]
      exact sub_eq_of_eq_add (by rw [htot])
    exact (SimpleGraph.hasWinningStrategy_iff_pos_le.mp hwin).2

/-- Pushing forward a winning $q$-color hat-guessing strategy along an injective graph
homomorphism (`SimpleGraph.Copy`). -/
theorem hasWinningStrategy_of_copy {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : H.Copy G) {q : ℕ} (h : H.HasWinningStrategy q) : G.HasWinningStrategy q := by
  classical
  rw [SimpleGraph.hasWinningStrategy_iff] at h ⊢
  obtain ⟨hq, S, hS⟩ := h
  rw [SimpleGraph.HatStrategy.isWinning_iff] at hS
  let guessG : ∀ v : V, (G.neighborSet v → Fin q) → Fin q := fun v σ ↦
    if hv : ∃ w : W, f w = v then
      let w := hv.choose
      S.guess w (fun u : H.neighborSet w ↦
        σ ⟨f u.1, by
          have hadj : G.Adj (f w) (f u.1) := f.toHom.map_adj u.2
          rwa [hv.choose_spec] at hadj⟩)
    else ⟨0, hq⟩
  refine ⟨hq, ⟨guessG⟩, ?_⟩
  rw [SimpleGraph.HatStrategy.isWinning_iff]
  intro c
  obtain ⟨w, hw⟩ := hS (fun x ↦ c (f x))
  refine ⟨f w, ?_⟩
  rw [SimpleGraph.HatStrategy.eval_mk]
  dsimp only [guessG]
  split_ifs with hex
  · have heq : hex.choose = w := f.injective hex.choose_spec
    have hguess : ∀ (w₁ w₂ : W) (hw₁₂ : w₁ = w₂) (g₁ : H.neighborSet w₁ → Fin q)
        (g₂ : H.neighborSet w₂ → Fin q),
        (∀ u : H.neighborSet w₂, g₁ ⟨u.1, hw₁₂.symm ▸ u.2⟩ = g₂ u) →
        S.guess w₁ g₁ = S.guess w₂ g₂ := by
      intro w₁ w₂ hw₁₂ g₁ g₂ hg
      subst hw₁₂
      congr 1
      exact funext hg
    rw [hguess hex.choose w heq _ (fun u : H.neighborSet w ↦ c (f u.1)) (fun _ ↦ rfl)]
    rw [SimpleGraph.HatStrategy.eval_def] at hw
    exact hw
  · exact (hex ⟨w, rfl⟩).elim

/-- Monotonicity of `SimpleGraph.hatGuessingNumber` along an injective subgraph copy on finite
vertex types. -/
theorem hatGuessingNumber_le_of_copy {V W : Type*} [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (f : H.Copy G) : H.hatGuessingNumber ≤ G.hatGuessingNumber := by
  by_cases h0 : H.hatGuessingNumber = 0
  · omega
  · have hpos : 0 < H.hatGuessingNumber := Nat.pos_of_ne_zero h0
    have hwin : H.HasWinningStrategy H.hatGuessingNumber :=
      SimpleGraph.hasWinningStrategy_iff_pos_le.mpr ⟨hpos, le_rfl⟩
    exact (SimpleGraph.hasWinningStrategy_iff_pos_le.mp (hasWinningStrategy_of_copy f hwin)).2

/-- Subgraph monotonicity of `SimpleGraph.hatGuessingNumber`: if $H \sqsubseteq G$ (`H ⊑ G`), then
$\mathrm{HG}(H) \le \mathrm{HG}(G)$. -/
theorem hatGuessingNumber_le_of_isContained {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (h : H ⊑ G) :
    H.hatGuessingNumber ≤ G.hatGuessingNumber :=
  let ⟨f⟩ := h; hatGuessingNumber_le_of_copy f

/-! ### 2. Acyclic / Forest Bound $\mathrm{HG}(G) \le 2$ -/

private lemma fin3_exists_common_of_pairs (a₁ a₂ b₁ b₂ : Fin 3) (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) :
    ∃ β : Fin 3, (β = a₁ ∨ β = a₂) ∧ (β = b₁ ∨ b₂ = β) := by
  revert a₁ a₂ b₁ b₂
  decide

private lemma fin3_succ_ne_self (a : Fin 3) : a + 1 ≠ a ∧ a + 2 ≠ a ∧ a + 1 ≠ a + 2 := by
  revert a
  decide

private lemma isTree_induce_sector {W : Type*} {T : SimpleGraph W} (hT : T.IsTree) (r c : W) :
    (T.induce (hT.sector r c)).IsTree := by
  let cRoot : hT.sector r c := ⟨c, hT.self_mem_sector r c⟩
  have hreach_c : ∀ x : hT.sector r c,
      (T.induce (hT.sector r c)).Reachable cRoot x := by
    intro ⟨x, hx⟩
    have hsupp : ∀ z ∈ (hT.uniquePath c x).support, z ∈ hT.sector r c := by
      intro z hz
      rw [hT.mem_sector_iff] at hx ⊢
      have hrcx : T.dist r c + T.dist c x = T.dist r x :=
        hT.isAncestor_iff_dist_add_dist_eq.mp hx
      have hczx : T.dist c z + T.dist z x = T.dist c x :=
        hT.dist_add_dist_eq_of_mem_uniquePath_support hz
      have htri1 : T.dist r z ≤ T.dist r c + T.dist c z := hT.connected.dist_triangle
      have htri2 : T.dist r x ≤ T.dist r z + T.dist z x := hT.connected.dist_triangle
      exact hT.isAncestor_iff_dist_add_dist_eq.mpr (by omega)
    exact ⟨(hT.uniquePath c x).induce (hT.sector r c) hsupp⟩
  have hconn : (T.induce (hT.sector r c)).Connected :=
    (T.induce (hT.sector r c)).connected_iff_exists_forall_reachable.mpr ⟨cRoot, hreach_c⟩
  exact ⟨hconn, hT.isAcyclic.induce (hT.sector r c)⟩

private lemma sector_adj_eq_root_or_mem_sector {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    {r c u w : W} (hrc : hT.IsChild r r c) (hu : u ∈ hT.sector r c) (hadj : T.Adj u w) :
    w = r ∨ w ∈ hT.sector r c := by
  rw [hT.mem_sector_iff] at hu ⊢
  rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hadj with huw | hwu
  · exact .inr (hT.isAncestor_trans hu huw.isAncestor)
  · by_cases huc : u = c
    · subst huc
      exact .inl (hwu.unique_parent hrc)
    · have hur : u ≠ r := by
        rintro rfl
        exact hT.notMem_sector_of_isChild hrc hu
      rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hur).mp hu with hcu | hpar
      · exact (huc hcu.symm).elim
      · rw [hT.isAncestor_treeParent_of_isChild hwu] at hpar
        exact .inr hpar

private lemma tree_avoid_with_root_constraint :
    ∀ (n : ℕ) {W : Type*} [Fintype W] {T : SimpleGraph W},
      Fintype.card W = n → T.IsTree → ∀ (r : W) (S : T.HatStrategy (Fin 3)) (bad : Fin 3),
        ∃ φ : W → Fin 3, φ r ≠ bad ∧ ∀ u : W, S.eval φ u ≠ φ u := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ T hcard hT r S bad
    classical
    obtain ⟨h1_ne, h2_ne, h12_ne⟩ := fin3_succ_ne_self bad
    let γ₀ : Fin 3 := bad + 1
    let γ₁ : Fin 3 := bad + 2
    -- Local strategy on each child sector given a candidate root color γ
    let subStrat (c : hT.children r r) (γ : Fin 3) :
        (T.induce (hT.sector r c.1)).HatStrategy (Fin 3) :=
      ⟨fun u σ ↦ S.guess u.1 fun w ↦
        if hwr : w.1 = r then γ
        else σ ⟨⟨w.1, (sector_adj_eq_root_or_mem_sector hT c.2 u.2 w.2).resolve_left hwr⟩, w.2⟩⟩
    -- Glue a root color γ with child-sector colorings
    let glue (γ : Fin 3) (ψ : ∀ c : hT.children r r, hT.sector r c.1 → Fin 3) (v : W) : Fin 3 :=
      if hvr : v = r then γ
      else
        let p := (hT.sigmaChildrenSectorEquiv r r).symm ⟨v, ⟨hT.isAncestor_root r v, hvr⟩⟩
        ψ p.1 p.2
    have hglue_root (γ : Fin 3) (ψ : ∀ c : hT.children r r, hT.sector r c.1 → Fin 3) :
        glue γ ψ r = γ := by simp [glue]
    have hglue_sector (γ : Fin 3) (ψ : ∀ c : hT.children r r, hT.sector r c.1 → Fin 3)
        (c : hT.children r r) (u : hT.sector r c.1) :
        glue γ ψ u.1 = ψ c u := by
      have hur : u.1 ≠ r := by
        intro h
        exact hT.notMem_sector_of_isChild c.2 (by simpa [h] using u.2)
      simp only [glue, hur, ↓reduceDIte]
      have hpair : (hT.sigmaChildrenSectorEquiv r r).symm ⟨u.1, ⟨hT.isAncestor_root r u.1, hur⟩⟩ =
          ⟨c, u⟩ := by
        apply (hT.sigmaChildrenSectorEquiv r r).injective
        rw [Equiv.apply_symm_apply]
        exact Subtype.ext rfl
      rw [hpair]
    have hglue_eval_sector (γ : Fin 3) (ψ : ∀ c : hT.children r r, hT.sector r c.1 → Fin 3)
        (c : hT.children r r) (u : hT.sector r c.1) :
        S.eval (glue γ ψ) u.1 = (subStrat c γ).eval (ψ c) u := by
      rw [SimpleGraph.HatStrategy.eval_def, SimpleGraph.HatStrategy.eval_mk]
      congr 1
      funext w
      by_cases hwr : w.1 = r
      · simp [hwr, hglue_root]
      · have hmem : w.1 ∈ hT.sector r c.1 :=
          (sector_adj_eq_root_or_mem_sector hT c.2 u.2 w.2).resolve_left hwr
        simp only [hwr, ↓reduceDIte]
        exact hglue_sector γ ψ c ⟨w.1, hmem⟩
    -- For each child c, pick a common root color β_c feasible under both γ₀ and γ₁
    have hex_child : ∀ c : hT.children r r, ∃ (β : Fin 3)
        (φ₀ φ₁ : hT.sector r c.1 → Fin 3),
        φ₀ ⟨c.1, hT.self_mem_sector r c.1⟩ = β ∧
        (∀ u, (subStrat c γ₀).eval φ₀ u ≠ φ₀ u) ∧
        φ₁ ⟨c.1, hT.self_mem_sector r c.1⟩ = β ∧
        (∀ u, (subStrat c γ₁).eval φ₁ u ≠ φ₁ u) := by
      intro c
      have hlt : Fintype.card (hT.sector r c.1) < n := by
        rw [← hcard, ← Set.toFinset_card]
        refine Finset.card_lt_univ_of_notMem (x := r) ?_
        rw [Set.mem_toFinset]
        exact hT.notMem_sector_of_isChild c.2
      have hTc : (T.induce (hT.sector r c.1)).IsTree := isTree_induce_sector hT r c.1
      set cRoot : hT.sector r c.1 := ⟨c.1, hT.self_mem_sector r c.1⟩
      obtain ⟨φ₀a, _, hφ₀a⟩ := ih _ hlt rfl hTc cRoot (subStrat c γ₀) 0
      obtain ⟨φ₀b, hne₀, hφ₀b⟩ := ih _ hlt rfl hTc cRoot (subStrat c γ₀) (φ₀a cRoot)
      obtain ⟨φ₁a, _, hφ₁a⟩ := ih _ hlt rfl hTc cRoot (subStrat c γ₁) 0
      obtain ⟨φ₁b, hne₁, hφ₁b⟩ := ih _ hlt rfl hTc cRoot (subStrat c γ₁) (φ₁a cRoot)
      obtain ⟨β, hβ₀, hβ₁⟩ := fin3_exists_common_of_pairs
        (φ₀a cRoot) (φ₀b cRoot) (φ₁a cRoot) (φ₁b cRoot) hne₀.symm hne₁.symm
      refine ⟨β, if β = φ₀a cRoot then φ₀a else φ₀b,
        if β = φ₁a cRoot then φ₁a else φ₁b, ?_, ?_, ?_, ?_⟩
      · rcases hβ₀ with rfl | rfl
        · simp [cRoot]
        · simp [cRoot, hne₀]
      · intro u; split_ifs <;> [exact hφ₀a u; exact hφ₀b u]
      · rcases hβ₁ with rfl | hβ₁'
        · simp [cRoot]
        · simp [cRoot, ← hβ₁', hne₁]
      · intro u; split_ifs <;> [exact hφ₁a u; exact hφ₁b u]
    let βc : hT.children r r → Fin 3 := fun c ↦ (hex_child c).choose
    let ψ₀ : ∀ c : hT.children r r, hT.sector r c.1 → Fin 3 :=
      fun c ↦ (hex_child c).choose_spec.choose
    let ψ₁ : ∀ c : hT.children r r, hT.sector r c.1 → Fin 3 :=
      fun c ↦ (hex_child c).choose_spec.choose_spec.choose
    have hψ_spec : ∀ c : hT.children r r,
        ψ₀ c ⟨c.1, hT.self_mem_sector r c.1⟩ = βc c ∧
        (∀ u, (subStrat c γ₀).eval (ψ₀ c) u ≠ ψ₀ c u) ∧
        ψ₁ c ⟨c.1, hT.self_mem_sector r c.1⟩ = βc c ∧
        (∀ u, (subStrat c γ₁).eval (ψ₁ c) u ≠ ψ₁ c u) :=
      fun c ↦ (hex_child c).choose_spec.choose_spec.choose_spec
    -- Both glued assignments induce the exact same guess at the root r
    have hroot_same : S.eval (glue γ₀ ψ₀) r = S.eval (glue γ₁ ψ₁) r := by
      refine S.eval_eq_of_eqOn_neighborSet fun w hadj ↦ ?_
      have hrc : hT.IsChild r r w := by
        rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hadj with hw | hw
        · exact hw
        · exact (hw.ne_root rfl).elim
      let c : hT.children r r := ⟨w, hrc⟩
      have h0 : glue γ₀ ψ₀ w = βc c :=
        (hglue_sector γ₀ ψ₀ c ⟨w, hT.self_mem_sector r w⟩).trans (hψ_spec c).1
      have h1 : glue γ₁ ψ₁ w = βc c :=
        (hglue_sector γ₁ ψ₁ c ⟨w, hT.self_mem_sector r w⟩).trans (hψ_spec c).2.2.1
      exact h0.trans h1.symm
    -- Pick whichever of γ₀ ≠ γ₁ differs from r's guess
    by_cases hg : S.eval (glue γ₀ ψ₀) r = γ₀
    · refine ⟨glue γ₁ ψ₁, ?_, fun v ↦ ?_⟩
      · rw [hglue_root γ₁ ψ₁]; exact h2_ne
      · by_cases hvr : v = r
        · rw [hvr, ← hroot_same, hg, hglue_root γ₁ ψ₁]
          exact h12_ne
        · let p := (hT.sigmaChildrenSectorEquiv r r).symm ⟨v, ⟨hT.isAncestor_root r v, hvr⟩⟩
          have hpv : p.2.1 = v := hT.sigmaChildrenSectorEquiv_symm_snd_val r r _
          rw [← hpv, hglue_eval_sector γ₁ ψ₁ p.1 p.2, hglue_sector γ₁ ψ₁ p.1 p.2]
          exact (hψ_spec p.1).2.2.2 p.2
    · refine ⟨glue γ₀ ψ₀, ?_, fun v ↦ ?_⟩
      · rw [hglue_root γ₀ ψ₀]; exact h1_ne
      · by_cases hvr : v = r
        · rw [hvr, hglue_root γ₀ ψ₀]
          exact hg
        · let p := (hT.sigmaChildrenSectorEquiv r r).symm ⟨v, ⟨hT.isAncestor_root r v, hvr⟩⟩
          have hpv : p.2.1 = v := hT.sigmaChildrenSectorEquiv_symm_snd_val r r _
          rw [← hpv, hglue_eval_sector γ₀ ψ₀ p.1 p.2, hglue_sector γ₀ ψ₀ p.1 p.2]
          exact (hψ_spec p.1).2.1 p.2

/-- **Butler–Hajiaghayi–Kleinberg–Leighton forest bound**: every finite acyclic graph $G$
satisfies $\mathrm{HG}(G) \le 2$. -/
theorem hatGuessingNumber_le_two_of_isAcyclic {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) : G.hatGuessingNumber ≤ 2 := by
  cases nonempty_fintype V
  classical
  refine Nat.le_of_lt_succ ((hatGuessingNumber_lt_iff_forall_strategy (by decide)).mpr fun S ↦ ?_)
  have hexC : ∀ C : G.ConnectedComponent,
      ∃ φC : C → Fin 3, ∀ u : C,
        (⟨fun x σ ↦ S.guess x.1 fun w ↦
            σ ⟨⟨w.1, C.mem_supp_of_adj_mem_supp x.2 w.2⟩, w.2⟩⟩ :
          C.toSimpleGraph.HatStrategy (Fin 3)).eval φC u ≠ φC u := by
    intro C
    have hTC : C.toSimpleGraph.IsTree := hG.isTree_connectedComponent C
    obtain ⟨r⟩ := hTC.connected.nonempty
    obtain ⟨φC, _, hφC⟩ := tree_avoid_with_root_constraint (Fintype.card C) rfl hTC r _ 0
    exact ⟨φC, hφC⟩
  let φC : ∀ C : G.ConnectedComponent, C → Fin 3 := fun C ↦ (hexC C).choose
  refine ⟨fun v ↦ φC (G.connectedComponentMk v) ⟨v, rfl⟩, fun v ↦ ?_⟩
  have hspec := (hexC (G.connectedComponentMk v)).choose_spec ⟨v, rfl⟩
  rw [SimpleGraph.HatStrategy.eval_mk] at hspec
  have heval : S.eval (fun x ↦ φC (G.connectedComponentMk x) ⟨x, rfl⟩) v =
      S.guess v (fun w : G.neighborSet v ↦
        φC (G.connectedComponentMk v)
          ⟨w.1, (G.connectedComponentMk v).mem_supp_of_adj_mem_supp rfl w.2⟩) := by
    rw [SimpleGraph.HatStrategy.eval_def]
    congr 1
    funext ⟨w, hadj⟩
    have hval : ∀ (C₁ C₂ : G.ConnectedComponent) (hC : C₁ = C₂) (hw₁ : w ∈ C₁) (hw₂ : w ∈ C₂),
        φC C₁ ⟨w, hw₁⟩ = φC C₂ ⟨w, hw₂⟩ := by
      intro C₁ C₂ hC hw₁ hw₂
      subst hC
      rfl
    exact hval (G.connectedComponentMk w) (G.connectedComponentMk v)
      (((G.connectedComponentMk v).mem_supp_iff w).mp
        ((G.connectedComponentMk v).mem_supp_of_adj_mem_supp rfl hadj)) rfl _
  rw [heval]
  exact hspec

/-! ### 3. Farnik's Maximum-Degree Bound via the Lovász Local Lemma -/

/-- **Farnik's Lovász Local Lemma maximum-degree bound (`ncard` form)**: if $t \ge 1$ and every
vertex of a finite graph $G$ has strictly fewer than $t$ neighbors, then
$\mathrm{HG}(G) < e t$. -/
theorem hatGuessingNumber_lt_exp_mul_of_forall_ncard_neighborSet_lt {V : Type*} [Finite V]
    {G : SimpleGraph V} {t : ℕ} (ht : 1 ≤ t) (hdeg : ∀ v : V, (G.neighborSet v).ncard < t) :
    (G.hatGuessingNumber : ℝ) < Real.exp 1 * t := by
  by_contra! hge
  let q : ℕ := G.hatGuessingNumber
  have hq_real_pos : (0 : ℝ) < q := lt_of_lt_of_le (by positivity) hge
  have hq : 0 < q := Nat.cast_pos.mp hq_real_pos
  have hwin : G.HasWinningStrategy q :=
    SimpleGraph.hasWinningStrategy_iff_pos_le.mpr ⟨hq, le_rfl⟩
  rw [SimpleGraph.hasWinningStrategy_iff] at hwin
  obtain ⟨_, S, hS⟩ := hwin
  cases nonempty_fintype V
  classical
  let Ω := V → Fin q
  let _ : MeasurableSpace Ω := ⊤
  have _ : MeasurableSingletonClass Ω := ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  have hcardΩ_pos : 0 < Fintype.card Ω := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact Nat.pow_pos hq
  have hcardΩ_ne : (Fintype.card Ω : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hcardΩ_pos.ne'
  have hcardΩ_top : (Fintype.card Ω : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  let P : Measure Ω := (Fintype.card Ω : ℝ≥0∞)⁻¹ • Measure.count
  have hP_apply : ∀ E : Set Ω, P E = (Fintype.card Ω : ℝ≥0∞)⁻¹ * (E.ncard : ℝ≥0∞) := by
    intro E
    simp only [P, smul_apply, smul_eq_mul]
    rw [Measure.count_apply_finite E E.toFinite, ← Set.ncard_eq_toFinset_card E E.toFinite]
  have _ : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    rw [hP_apply Set.univ, Set.ncard_univ, Nat.card_eq_fintype_card,
      ENNReal.inv_mul_cancel hcardΩ_ne hcardΩ_top]
  let A : V → Set Ω := fun v ↦ {ω : Ω | S.eval ω v = ω v}
  -- Coordinate-invariance measurable space at each vertex v
  let mv (v : V) : MeasurableSpace Ω :=
    { MeasurableSet' := fun B ↦ ∀ (ω : Ω) (c : Fin q), ω ∈ B ↔ Function.update ω v c ∈ B
      measurableSet_empty := fun _ _ ↦ Iff.rfl
      measurableSet_compl := fun _ hB ω c ↦ not_congr (hB ω c)
      measurableSet_iUnion := fun _ hf ω c ↦ by
        simp only [Set.mem_iUnion]
        exact exists_congr fun n ↦ hf n ω c }
  -- Factorization of A v against any v-invariant event B
  have hfactor : ∀ (v : V) (B : Set Ω),
      (∀ (ω : Ω) (c : Fin q), ω ∈ B ↔ Function.update ω v c ∈ B) →
      P (A v ∩ B) = P (A v) * P B := by
    intro v B hB
    let V' := {u : V // u ≠ v}
    let lift0 (g : V' → Fin q) : Ω := fun u ↦ if hu : u = v then ⟨0, hq⟩ else g ⟨u, hu⟩
    let B' : Set (V' → Fin q) := {g | lift0 g ∈ B}
    have hmemB : ∀ ω : Ω, ω ∈ B ↔ (fun u : V' ↦ ω u.1) ∈ B' := by
      intro ω
      have hupd : Function.update ω v ⟨0, hq⟩ = lift0 (fun u : V' ↦ ω u.1) := by
        funext u
        by_cases hu : u = v
        · subst hu; simp [lift0]
        · simp [lift0, hu]
      exact (hB ω ⟨0, hq⟩).trans (by simp [B', hupd])
    let eΩ : Ω ≃ (V' → Fin q) × Fin q :=
      { toFun := fun ω ↦ (fun u ↦ ω u.1, ω v)
        invFun := fun p ↦ Function.update (lift0 p.1) v p.2
        left_inv := fun ω ↦ by
          funext u
          by_cases hu : u = v
          · subst hu; simp
          · simp [lift0, hu]
        right_inv := fun ⟨g, c⟩ ↦ by
          refine Prod.ext (funext fun ⟨u, hu⟩ ↦ ?_) (by simp)
          simp [lift0, hu] }
    have hcardΩ_prod : Fintype.card Ω = Fintype.card (V' → Fin q) * q := by
      rw [Fintype.card_congr eΩ, Fintype.card_prod, Fintype.card_fin]
    let eB : {ω : Ω // ω ∈ B} ≃ {g : V' → Fin q // g ∈ B'} × Fin q :=
      { toFun := fun ⟨ω, hω⟩ ↦ (⟨fun u ↦ ω u.1, (hmemB ω).mp hω⟩, ω v)
        invFun := fun ⟨⟨g, hg⟩, c⟩ ↦
          ⟨Function.update (lift0 g) v c, (hB (lift0 g) c).mp hg⟩
        left_inv := fun ⟨ω, _⟩ ↦ Subtype.ext (eΩ.left_inv ω)
        right_inv := fun ⟨⟨g, _⟩, c⟩ ↦ by
          refine Prod.ext (Subtype.ext (funext fun ⟨u, hu⟩ ↦ ?_)) (by simp)
          simp [lift0, hu] }
    have hncardB : B.ncard = B'.ncard * q := by
      rw [← Nat.card_coe_set_eq B, ← Nat.card_coe_set_eq B',
        Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Fintype.card_congr eB, Fintype.card_prod, Fintype.card_fin]
    have heval_upd : ∀ (g : V' → Fin q) (c : Fin q),
        S.eval (Function.update (lift0 g) v c) v = S.eval (lift0 g) v := by
      intro g c
      refine S.eval_eq_of_eqOn_neighborSet fun w hadj ↦ ?_
      have hw : w ≠ v := (G.ne_of_adj hadj).symm
      simp [hw]
    let eAB : {ω : Ω // ω ∈ A v ∩ B} ≃ {g : V' → Fin q // g ∈ B'} :=
      { toFun := fun ⟨ω, _, hωB⟩ ↦ ⟨fun u ↦ ω u.1, (hmemB ω).mp hωB⟩
        invFun := fun ⟨g, hg⟩ ↦
          ⟨Function.update (lift0 g) v (S.eval (lift0 g) v), by
            refine ⟨?_, (hB (lift0 g) _).mp hg⟩
            change S.eval _ v = _
            rw [heval_upd, Function.update_self]⟩
        left_inv := fun ⟨ω, hωA, _⟩ ↦ by
          refine Subtype.ext (funext fun u ↦ ?_)
          by_cases hu : u = v
          · subst hu
            have heval_ω : S.eval (lift0 (fun x : V' ↦ ω x.1)) u = S.eval ω u := by
              refine S.eval_eq_of_eqOn_neighborSet fun w hadj ↦ ?_
              have hw : w ≠ u := (G.ne_of_adj hadj).symm
              simp [lift0, hw]
            simp only [Function.update_self, heval_ω]
            exact hωA
          · simp [lift0, hu]
        right_inv := fun ⟨g, _⟩ ↦ by
          refine Subtype.ext (funext fun ⟨u, hu⟩ ↦ ?_)
          simp [lift0, hu] }
    have hncardAB : (A v ∩ B).ncard = B'.ncard := by
      rw [← Nat.card_coe_set_eq (A v ∩ B), ← Nat.card_coe_set_eq B',
        Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_congr eAB
    let eA : {ω : Ω // ω ∈ A v} ≃ (V' → Fin q) :=
      { toFun := fun ⟨ω, _⟩ u ↦ ω u.1
        invFun := fun g ↦
          ⟨Function.update (lift0 g) v (S.eval (lift0 g) v), by
            change S.eval _ v = _
            rw [heval_upd, Function.update_self]⟩
        left_inv := fun ⟨ω, hωA⟩ ↦ by
          refine Subtype.ext (funext fun u ↦ ?_)
          by_cases hu : u = v
          · subst hu
            have heval_ω : S.eval (lift0 (fun x : V' ↦ ω x.1)) u = S.eval ω u := by
              refine S.eval_eq_of_eqOn_neighborSet fun w hadj ↦ ?_
              have hw : w ≠ u := (G.ne_of_adj hadj).symm
              simp [lift0, hw]
            simp only [Function.update_self, heval_ω]
            exact hωA
          · simp [lift0, hu]
        right_inv := fun g ↦ funext fun ⟨u, hu⟩ ↦ by simp [lift0, hu] }
    have hncardA : (A v).ncard = Fintype.card (V' → Fin q) := by
      rw [← Nat.card_coe_set_eq (A v), Nat.card_eq_fintype_card]
      exact Fintype.card_congr eA
    rw [hP_apply (A v ∩ B), hP_apply (A v), hP_apply B, hncardAB, hncardA, hncardB, hcardΩ_prod]
    set N : ℝ≥0∞ := (Fintype.card (V' → Fin q) : ℝ≥0∞)
    set M : ℝ≥0∞ := (B'.ncard : ℝ≥0∞)
    set Q : ℝ≥0∞ := (q : ℝ≥0∞)
    have hN_pos : 0 < Fintype.card (V' → Fin q) := by
      rw [Fintype.card_fun, Fintype.card_fin]
      exact Nat.pow_pos hq
    have hN_ne : N ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
    have hN_top : N ≠ ⊤ := ENNReal.natCast_ne_top _
    have hQ_ne : Q ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have hQ_top : Q ≠ ⊤ := ENNReal.natCast_ne_top _
    push_cast
    rw [ENNReal.mul_inv (Or.inl hN_ne) (Or.inl hN_top)]
    have hNQ : (N⁻¹ * Q⁻¹) * N = Q⁻¹ := by
      rw [mul_right_comm, ENNReal.inv_mul_cancel hN_ne hN_top, one_mul]
    have hMQ : (N⁻¹ * Q⁻¹) * (M * Q) = N⁻¹ * M := by
      calc (N⁻¹ * Q⁻¹) * (M * Q) = N⁻¹ * M * (Q⁻¹ * Q) := by ring
        _ = N⁻¹ * M := by rw [ENNReal.inv_mul_cancel hQ_ne hQ_top, mul_one]
    rw [hNQ, hMQ]
    ring
  -- Event dependency digraph verification on G.toDigraph
  have hDep : IsEventDependencyDigraph G.toDigraph A P := by
    rw [isEventDependencyDigraph_iff]
    refine ⟨fun _ ↦ MeasurableSpace.measurableSet_top, fun v ↦ ?_⟩
    have hle : MeasurableSpace.generateFrom (A '' {w | w ≠ v ∧ ¬ G.toDigraph.Adj v w}) ≤ mv v := by
      rw [MeasurableSpace.generateFrom_le_iff]
      rintro _ ⟨w, ⟨hwne, hwnadj⟩, rfl⟩ ω c
      rw [SimpleGraph.toDigraph_adj] at hwnadj
      have heval : S.eval (Function.update ω v c) w = S.eval ω w := by
        refine S.eval_eq_of_eqOn_neighborSet fun u hadj ↦ ?_
        have huv : u ≠ v := fun h ↦ hwnadj (h ▸ hadj.symm)
        simp [huv]
      change (S.eval ω w = ω w) ↔ (S.eval (Function.update ω v c) w = Function.update ω v c w)
      rw [heval, Function.update_of_ne hwne]
    refine indep_of_indep_of_le_right ?_ hle
    rw [Indep_iff]
    intro t1 t2 ht1 ht2
    have hindSet : IndepSet (A v) t2 P :=
      (indepSet_iff_measure_inter_eq_mul MeasurableSpace.measurableSet_top
        MeasurableSpace.measurableSet_top P).mpr (hfactor v t2 ht2)
    exact (IndepSet_iff (A v) t2 P).mp hindSet t1 t2 ht1
      (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton t2))
  -- Exact event probability P.real (A v) = 1 / q
  have hP_Av : ∀ v ∈ (Finset.univ : Finset V), P.real (A v) ≤ 1 / (q : ℝ) := by
    intro v _
    let V' := {u : V // u ≠ v}
    let e : {ω : Ω // ω ∈ A v} ≃ (V' → Fin q) :=
      { toFun := fun ω u ↦ ω.1 u.1
        invFun := fun g ↦
          ⟨fun u ↦ if hu : u = v then
              S.guess v (fun x ↦ g ⟨x.1, (G.ne_of_adj x.2).symm⟩)
            else g ⟨u, hu⟩, by
            have hne : ∀ x : G.neighborSet v, x.1 ≠ v := fun x ↦ (G.ne_of_adj x.2).symm
            change S.eval _ v = _
            simp [SimpleGraph.HatStrategy.eval_def, hne]⟩
        left_inv := fun ⟨ω, hω⟩ ↦ by
          ext1; funext u
          by_cases hu : u = v
          · subst hu
            change S.eval ω u = ω u at hω
            rw [SimpleGraph.HatStrategy.eval_def] at hω
            simpa using hω
          · simp [hu]
        right_inv := fun g ↦ by ext ⟨u, hu⟩; simp [hu] }
    have hncard_Av : (A v).ncard = q ^ (Fintype.card V - 1) := by
      rw [← Nat.card_coe_set_eq (A v), Nat.card_eq_fintype_card, Fintype.card_congr e,
        Fintype.card_fun, Fintype.card_fin]
      congr 1; simp [V']
    have hV_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr (hS.nonempty ⟨0, hq⟩)
    have hcard_Ω : Fintype.card Ω = q * q ^ (Fintype.card V - 1) := by
      rw [Fintype.card_fun, Fintype.card_fin]
      conv_lhs => rw [show Fintype.card V = (Fintype.card V - 1) + 1 by omega, pow_succ']
    have hreal : P.real (A v) = 1 / (q : ℝ) := by
      rw [measureReal_def, hP_apply (A v), ENNReal.toReal_mul, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, ENNReal.toReal_natCast, hncard_Av, hcard_Ω]
      push_cast
      have hpow_ne : ((q : ℝ) ^ (Fintype.card V - 1)) ≠ 0 := pow_ne_zero _ hq_real_pos.ne'
      field_simp
    exact hreal.le
  -- Degree bound in G.toDigraph
  have hout_deg : ∀ v ∈ (Finset.univ : Finset V),
      (G.toDigraph.outNeighborFinsetIn Finset.univ v).card ≤ t - 1 := by
    intro v _
    have hset : ((G.toDigraph.outNeighborFinsetIn Finset.univ v : Finset V) : Set V) =
        G.neighborSet v := by
      ext w
      simp only [Finset.mem_coe, Digraph.mem_outNeighborFinsetIn, Finset.mem_univ, true_and,
        SimpleGraph.toDigraph_adj, SimpleGraph.mem_neighborSet]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨(G.ne_of_adj h).symm, h⟩⟩
    have hlt : (G.toDigraph.outNeighborFinsetIn Finset.univ v).card < t := by
      rw [← Set.ncard_coe_finset, hset]
      exact hdeg v
    omega
  -- LLL criterion e * (1 / q) * t ≤ 1
  have hcrit : Real.exp 1 * (1 / (q : ℝ)) * ((t - 1 : ℕ) + 1 : ℝ) ≤ 1 := by
    have ht1 : ((t - 1 : ℕ) + 1 : ℝ) = (t : ℝ) := by exact_mod_cast Nat.sub_add_cancel ht
    rw [ht1, show Real.exp 1 * (1 / (q : ℝ)) * (t : ℝ) = (Real.exp 1 * t) / q by ring,
      div_le_one hq_real_pos]
    exact hge
  obtain ⟨ω, hω⟩ := exists_forall_notMem_of_symmetric_lovasz_local_lemma
    hDep hP_Av hout_deg hcrit
  rw [SimpleGraph.HatStrategy.isWinning_iff] at hS
  obtain ⟨u, hu⟩ := hS ω
  exact hω u (Finset.mem_univ u) hu

/-- **Farnik's maximum-degree bound**: for every finite graph $G$ with maximum degree
$\Delta = G.\mathrm{maxDegree}$, $\mathrm{HG}(G) < e (\Delta + 1)$. -/
theorem hatGuessingNumber_lt_exp_mul_maxDegree_add_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.hatGuessingNumber : ℝ) < Real.exp 1 * (G.maxDegree + 1) := by
  have h := hatGuessingNumber_lt_exp_mul_of_forall_ncard_neighborSet_lt (G := G)
    (t := G.maxDegree + 1) (Nat.le_add_left 1 G.maxDegree) fun v ↦ by
      rw [← G.coe_neighborFinset v, Set.ncard_coe_finset, G.card_neighborFinset_eq_degree v]
      exact Nat.lt_succ_of_le (G.degree_le_maxDegree v)
  simpa [Nat.cast_add, Nat.cast_one] using h

/-! ### 4. Bounded-Degree Independent-Set Peeling and Concrete Cyclic Witness -/

/-- **Bounded-degree independent-set peeling (`ncard` form)**: let $r \ge 1$ and $\ell \ge 2$, and
let $U \subseteq V$ be an independent set in a finite graph $G$ such that every $u \in U$ has at
most $r$ neighbors in $G$. If $\mathrm{HG}(G \setminus U) < \ell$, then
$\mathrm{HG}(G) \le \ell^r$. -/
theorem hatGuessingNumber_le_pow_of_isIndepSet {V : Type*} [Finite V] {G : SimpleGraph V}
    {U : Set V} {r ℓ : ℕ} (hr : 1 ≤ r) (hℓ : 2 ≤ ℓ) (hU : G.IsIndepSet U)
    (hdeg : ∀ u ∈ U, (G.neighborSet u).ncard ≤ r)
    (hHG : (G.induce Uᶜ).hatGuessingNumber < ℓ) : G.hatGuessingNumber ≤ ℓ ^ r := by
  cases nonempty_fintype V
  classical
  let q : ℕ := ℓ ^ r + 1
  have hℓ_le_q : ℓ ≤ q := calc
    ℓ = ℓ ^ 1 := (pow_one ℓ).symm
    _ ≤ ℓ ^ r := Nat.pow_le_pow_right (by omega) hr
    _ ≤ ℓ ^ r + 1 := Nat.le_succ _
  refine Nat.le_of_lt_succ
    ((hatGuessingNumber_lt_iff_forall_strategy (Nat.succ_pos _)).mpr fun S ↦ ?_)
  let ι : Fin ℓ → Fin q := Fin.castLE hℓ_le_q
  -- Each u ∈ U can guess at most ℓ ^ r < q colors when its neighbors take colors in ι '' univ
  have hexU : ∀ u : U, ∃ α : Fin q,
      ∀ ψ : G.neighborSet u.1 → Fin ℓ, S.guess u.1 (fun w ↦ ι (ψ w)) ≠ α := by
    intro u
    by_contra! hsurj
    have hcard_dom : Fintype.card (G.neighborSet u.1 → Fin ℓ) ≤ ℓ ^ r := by
      rw [Fintype.card_fun, Fintype.card_fin]
      have hnc : Fintype.card (G.neighborSet u.1) ≤ r := by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
        exact hdeg u.1 u.2
      exact Nat.pow_le_pow_right (by omega) hnc
    have hcard_le : Fintype.card (Fin q) ≤ Fintype.card (G.neighborSet u.1 → Fin ℓ) :=
      Fintype.card_le_of_surjective (fun ψ ↦ S.guess u.1 fun w ↦ ι (ψ w)) hsurj
    rw [Fintype.card_fin] at hcard_le
    omega
  let φU : U → Fin q := fun u ↦ (hexU u).choose
  -- Induced strategy on G \ U using Fin ℓ colors
  let S' : (G.induce Uᶜ).HatStrategy (Fin ℓ) :=
    ⟨fun v σ ↦
      let g : Fin q := S.guess v.1 fun w ↦
        if hw : w.1 ∈ U then φU ⟨w.1, hw⟩
        else ι (σ ⟨⟨w.1, hw⟩, w.2⟩)
      if hg : g.1 < ℓ then ⟨g.1, hg⟩ else ⟨0, by omega⟩⟩
  obtain ⟨ψ, hψ⟩ :=
    (hatGuessingNumber_lt_iff_forall_strategy (by omega : 0 < ℓ)).mp hHG S'
  let φ : V → Fin q := fun v ↦ if hv : v ∈ U then φU ⟨v, hv⟩ else ι (ψ ⟨v, hv⟩)
  refine ⟨φ, fun v ↦ ?_⟩
  by_cases hv : v ∈ U
  · have hno : ∀ w : G.neighborSet v, w.1 ∉ U := fun w hwU ↦
      hU hv hwU (G.ne_of_adj w.2) w.2
    have heval : S.eval φ v =
        S.guess v (fun w : G.neighborSet v ↦ ι (ψ ⟨w.1, hno w⟩)) := by
      rw [SimpleGraph.HatStrategy.eval_def]
      congr 1
      funext w
      simp [φ, hno w]
    rw [heval]
    simp only [φ, hv, ↓reduceDIte]
    exact (hexU ⟨v, hv⟩).choose_spec (fun w ↦ ψ ⟨w.1, hno w⟩)
  · have hψv := hψ ⟨v, hv⟩
    rw [SimpleGraph.HatStrategy.eval_mk] at hψv
    set g : Fin q := S.guess v fun w ↦
      if hw : w.1 ∈ U then φU ⟨w.1, hw⟩ else ι (ψ ⟨w.1, hw⟩)
    have heval : S.eval φ v = g := by
      rw [SimpleGraph.HatStrategy.eval_def]
    rw [heval]
    simp only [φ, hv, ↓reduceDIte]
    by_cases hg : g.1 < ℓ
    · simp only [hg, ↓reduceDIte] at hψv
      intro heq
      apply hψv
      apply Fin.ext
      change g.1 = (ψ ⟨v, hv⟩).1
      have hval : g.1 = (ι (ψ ⟨v, hv⟩)).1 := congrArg Fin.val heq
      exact hval
    · intro heq
      have hlt : (ι (ψ ⟨v, hv⟩)).1 < ℓ := (ψ ⟨v, hv⟩).2
      rw [← heq] at hlt
      exact hg hlt

/-- **Bounded-degree independent-set peeling (`SimpleGraph.degree` form)**: finite-graph
specialization of `hatGuessingNumber_le_pow_of_isIndepSet` under `G.degree u ≤ r`. -/
theorem hatGuessingNumber_le_pow_of_isIndepSet_degree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U : Set V} {r ℓ : ℕ} (hr : 1 ≤ r) (hℓ : 2 ≤ ℓ)
    (hU : G.IsIndepSet U) (hdeg : ∀ u ∈ U, G.degree u ≤ r)
    (hHG : (G.induce Uᶜ).hatGuessingNumber < ℓ) : G.hatGuessingNumber ≤ ℓ ^ r :=
  hatGuessingNumber_le_pow_of_isIndepSet hr hℓ hU
    (fun u hu ↦ by
      rw [← G.coe_neighborFinset u, Set.ncard_coe_finset, G.card_neighborFinset_eq_degree u]
      exact hdeg u hu)
    hHG

/-- **Iterated independent-set peeling for $(k - 1)$-colorable graphs**: if $k \ge 2$, $m \ge 2$,
$G$ is $(k - 1)$-colorable, and the induced subgraph on vertices of degree at least $k$ in $G$ has
hat guessing number strictly less than $m$, then $\mathrm{HG}(G) < (x \mapsto x^k)^k(m)$. -/
theorem hatGuessingNumber_lt_iter_pow_of_colorable {V : Type*} [Finite V] {G : SimpleGraph V}
    {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m) (hcol : G.Colorable (k - 1))
    (hHG : (G.induce {v : V | k ≤ (G.neighborSet v).ncard}).hatGuessingNumber < m) :
    G.hatGuessingNumber < ((fun x : ℕ ↦ x ^ k)^[k]) m := by
  cases nonempty_fintype V
  obtain ⟨C⟩ := hcol
  let f : ℕ → ℕ := fun x ↦ x ^ k
  have hf_ge : ∀ j : ℕ, 2 ≤ f^[j] m := by
    intro j
    induction j with
    | zero => exact hm
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      calc 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) 2
        _ ≤ (f^[j] m) ^ k := Nat.pow_le_pow_left ih k
  have hf_step : ∀ x : ℕ, 2 ≤ x → x ^ (k - 1) < f x := by
    intro x hx
    change x ^ (k - 1) < x ^ k
    have hpos : 0 < x ^ (k - 1) := Nat.pow_pos (by omega)
    conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    calc x ^ (k - 1) = x ^ (k - 1) * 1 := (Nat.mul_one _).symm
      _ < x ^ (k - 1) * x := Nat.mul_lt_mul_of_pos_left (by omega) hpos
  let S (j : ℕ) : Set V := {v : V | k ≤ (G.neighborSet v).ncard ∨ (C v).1 < j}
  have hpeel : ∀ j : ℕ, j ≤ k - 1 → (G.induce (S j)).hatGuessingNumber < f^[j] m := by
    intro j
    induction j with
    | zero =>
      intro _
      have hS0 : S 0 = {v : V | k ≤ (G.neighborSet v).ncard} := by
        ext v; simp [S]
      rwa [hS0]
    | succ j ih =>
      intro hj
      let Uj : Set (S (j + 1)) := {x : S (j + 1) | x.1 ∉ S j}
      have hUj_indep : (G.induce (S (j + 1))).IsIndepSet Uj := by
        intro x hx y hy hne hadj
        have hx_high : ¬ (k ≤ (G.neighborSet x.1).ncard) := fun h ↦ hx (.inl h)
        have hx_lt : ¬ ((C x.1).1 < j) := fun h ↦ hx (.inr h)
        have hx_j : (C x.1).1 = j := by
          rcases x.2 with h | h
          · exact (hx_high h).elim
          · omega
        have hy_high : ¬ (k ≤ (G.neighborSet y.1).ncard) := fun h ↦ hy (.inl h)
        have hy_lt : ¬ ((C y.1).1 < j) := fun h ↦ hy (.inr h)
        have hy_j : (C y.1).1 = j := by
          rcases y.2 with h | h
          · exact (hy_high h).elim
          · omega
        exact C.valid hadj (Fin.ext (hx_j.trans hy_j.symm))
      have hUj_deg : ∀ u ∈ Uj, ((G.induce (S (j + 1))).neighborSet u).ncard ≤ k - 1 := by
        intro u hu
        have hu_lt : (G.neighborSet u.1).ncard ≤ k - 1 := by
          have hnot : ¬ (k ≤ (G.neighborSet u.1).ncard) := fun h ↦ hu (.inl h)
          omega
        have hinj : Function.Injective (Subtype.val : S (j + 1) → V) := Subtype.val_injective
        have himg : Subtype.val '' ((G.induce (S (j + 1))).neighborSet u) ⊆ G.neighborSet u.1 := by
          rintro _ ⟨w, hw, rfl⟩
          exact hw
        calc ((G.induce (S (j + 1))).neighborSet u).ncard
            = (Subtype.val '' ((G.induce (S (j + 1))).neighborSet u)).ncard :=
              (Set.ncard_image_of_injective _ hinj).symm
          _ ≤ (G.neighborSet u.1).ncard := Set.ncard_le_ncard himg (G.neighborSet u.1).toFinite
          _ ≤ k - 1 := hu_lt
      have hsub : S j ⊆ S (j + 1) := by
        intro v hv
        rcases hv with h | h
        · exact .inl h
        · exact .inr (by omega)
      let ej : (G.induce (S (j + 1))).induce Ujᶜ ≃g G.induce (S j) :=
        { toFun := fun x ↦ ⟨x.1.1, by
            have hnot : ¬ (x.1.1 ∉ S j) := x.2
            exact Classical.not_not.mp hnot⟩
          invFun := fun y ↦ ⟨⟨y.1, hsub y.2⟩, fun hnot ↦ hnot y.2⟩
          left_inv := fun x ↦ Subtype.ext (Subtype.ext rfl)
          right_inv := fun y ↦ Subtype.ext rfl
          map_rel_iff' := Iff.rfl }
      have hrem : ((G.induce (S (j + 1))).induce Ujᶜ).hatGuessingNumber < f^[j] m := by
        rw [ej.hatGuessingNumber_eq]
        exact ih (by omega)
      have hle_pow : (G.induce (S (j + 1))).hatGuessingNumber ≤ (f^[j] m) ^ (k - 1) :=
        hatGuessingNumber_le_pow_of_isIndepSet (by omega) (hf_ge j) hUj_indep hUj_deg hrem
      rw [Function.iterate_succ_apply']
      exact lt_of_le_of_lt hle_pow (hf_step (f^[j] m) (hf_ge j))
  have hSn : S (k - 1) = Set.univ := by
    ext v
    simp only [S, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact .inr (C v).isLt
  have hG_lt : G.hatGuessingNumber < f^[k - 1] m := by
    have h1 := hpeel (k - 1) le_rfl
    rw [hSn, (G.induceUnivIso).hatGuessingNumber_eq] at h1
    exact h1
  have hfin : f^[k - 1] m ≤ f^[k] m := by
    conv_rhs => rw [show k = (k - 1) + 1 by omega, Function.iterate_succ_apply']
    exact Nat.le_self_pow (by omega) (f^[k - 1] m)
  exact lt_of_lt_of_le hG_lt hfin

/-- The $4$-vertex paw graph on `Fin 4`: vertices `0, 1, 2` form a triangle $K_3$ and vertex `3`
is a pendant leaf attached to `2`. -/
def pawGraph : SimpleGraph (Fin 4) where
  Adj u v :=
    u ≠ v ∧ ((u.1 < 3 ∧ v.1 < 3) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2))
  symm := ⟨by
    rintro u v ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rcases h with ⟨hu, hv⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨hv, hu⟩
    · exact .inr (.inr ⟨rfl, rfl⟩)
    · exact .inr (.inl ⟨rfl, rfl⟩)⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of adjacency in `pawGraph`. -/
theorem pawGraph_adj_def (u v : Fin 4) :
    pawGraph.Adj u v =
      (u ≠ v ∧ ((u.1 < 3 ∧ v.1 < 3) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2))) := rfl

/-- Characterization of adjacency in `pawGraph`. -/
@[simp, grind =]
theorem pawGraph_adj (u v : Fin 4) :
    pawGraph.Adj u v ↔
      u ≠ v ∧ ((u.1 < 3 ∧ v.1 < 3) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)) := Iff.rfl

instance : DecidableRel pawGraph.Adj := fun u v ↦
  inferInstanceAs
    (Decidable (u ≠ v ∧ ((u.1 < 3 ∧ v.1 < 3) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2))))

/-- **Concrete connected cyclic witness for bounded-degree independent-set peeling**: on the
$4$-vertex paw graph `pawGraph`, the pendant singleton $U = \{3\}$ is an independent set of degree
$1$, `pawGraph` is connected and cyclic, $\mathrm{HG}(\mathrm{pawGraph} \setminus U) = 3 < 4$, and
$3 \le \mathrm{HG}(\mathrm{pawGraph}) \le 4$. -/
theorem pawGraph_indepSet_witness :
    pawGraph.Connected ∧
      ¬ pawGraph.IsAcyclic ∧
      pawGraph.IsIndepSet ({3} : Set (Fin 4)) ∧
      (∀ u ∈ ({3} : Set (Fin 4)), pawGraph.degree u = 1) ∧
      (pawGraph.induce ({3} : Set (Fin 4))ᶜ).hatGuessingNumber = 3 ∧
      3 ≤ pawGraph.hatGuessingNumber ∧
      pawGraph.hatGuessingNumber ≤ 4 := by
  have hconn : pawGraph.Connected := by
    refine pawGraph.connected_iff_exists_forall_reachable.mpr ⟨2, fun x ↦ ?_⟩
    fin_cases x
    · exact (by decide : pawGraph.Adj 2 0).reachable
    · exact (by decide : pawGraph.Adj 2 1).reachable
    · exact SimpleGraph.Reachable.refl 2
    · exact (by decide : pawGraph.Adj 2 3).reachable
  have hcyc : ¬ pawGraph.IsAcyclic := by
    intro hacyc
    let q : pawGraph.Walk 1 0 :=
      .cons (by decide : pawGraph.Adj 1 2) (.cons (by decide : pawGraph.Adj 2 0) .nil)
    let p : pawGraph.Walk 0 0 := .cons (by decide : pawGraph.Adj 0 1) q
    have hq_path : q.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      decide
    have hq_edges : s((0 : Fin 4), 1) ∉ q.edges := by decide
    have hp : p.IsCycle := (SimpleGraph.Walk.cons_isCycle_iff q _).mpr ⟨hq_path, hq_edges⟩
    exact hacyc p hp
  have hindep : pawGraph.IsIndepSet ({3} : Set (Fin 4)) := by
    intro u hu v hv hne _
    rw [Set.mem_singleton_iff] at hu hv
    exact hne (hu.trans hv.symm)
  have hdeg3 : ∀ u ∈ ({3} : Set (Fin 4)), pawGraph.degree u = 1 := by
    intro u hu
    rw [Set.mem_singleton_iff.mp hu]
    decide
  let eK3 : pawGraph.induce ({3} : Set (Fin 4))ᶜ ≃g (⊤ : SimpleGraph (Fin 3)) :=
    { toFun := fun x ↦ ⟨x.1.1, by
        have hne : x.1 ≠ 3 := x.2
        have hlt := x.1.isLt
        omega⟩
      invFun := fun y ↦ ⟨⟨y.1, by omega⟩, by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        intro h
        have hv : y.1 = 3 := congrArg Fin.val h
        omega⟩
      left_inv := fun x ↦ Subtype.ext (Fin.ext rfl)
      right_inv := fun y ↦ Fin.ext rfl
      map_rel_iff' := by
        intro x y
        have hx : x.1.1 < 3 := by have hne : x.1 ≠ 3 := x.2; have := x.1.isLt; omega
        have hy : y.1.1 < 3 := by have hne : y.1 ≠ 3 := y.2; have := y.1.isLt; omega
        change (⟨x.1.1, _⟩ : Fin 3) ≠ ⟨y.1.1, _⟩ ↔ pawGraph.Adj x.1 y.1
        rw [pawGraph_adj, ne_eq, Fin.mk.injEq]
        refine ⟨fun hne_val ↦ ⟨fun hxy ↦ hne_val (congrArg Fin.val hxy), .inl ⟨hx, hy⟩⟩,
          fun ⟨hne_xy, _⟩ hval ↦ hne_xy (Fin.ext hval)⟩ }
  have hHG_compl : (pawGraph.induce ({3} : Set (Fin 4))ᶜ).hatGuessingNumber = 3 := by
    rw [eK3.hatGuessingNumber_eq, hatGuessingNumber_completeGraph 3]
  have h3_le : 3 ≤ pawGraph.hatGuessingNumber := by
    have hle := hatGuessingNumber_le_of_copy
      ((SimpleGraph.Copy.induce pawGraph ({3} : Set (Fin 4))ᶜ).comp eK3.symm.toCopy)
    rwa [hatGuessingNumber_completeGraph 3] at hle
  have hle_4 : pawGraph.hatGuessingNumber ≤ 4 := by
    have h := hatGuessingNumber_le_pow_of_isIndepSet_degree (G := pawGraph)
      (U := ({3} : Set (Fin 4))) (r := 1) (ℓ := 4) le_rfl (by decide) hindep
      (fun u hu ↦ (hdeg3 u hu).le) (by omega)
    simpa using h
  exact ⟨hconn, hcyc, hindep, hdeg3, hHG_compl, h3_le, hle_4⟩

end Papers.arxiv_2109_13422
