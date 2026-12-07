module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoël Perreau, "On the embeddability of
   countably branching bundle graphs into dual spaces", arXiv:2104.10494,
   https://arxiv.org/abs/2104.10494. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachLocalTheory.LpBlockNondistortability
public import Papers.arxiv_2104_10494.Defs

import Mathlib.Data.Nat.Nth
import Papers.arxiv_2104_10494.SubspaceApprox

/-!
# Section 1: Asymptotic Trees, Ramsey Stabilization & Unconditional Structure (`arXiv:2104.10494v1`)

Formalizes Section 1 tree, Ramsey, asymptotic structure, nondistortability, and unconditional
finite tree property results from Yoël Perreau, *On the embeddability of countably branching
bundle graphs into dual spaces* (`arXiv:2104.10494v1`):

1. **Compatible linear orderings** (Remark 1): weight-monotone subtree enumerations
   (`compatibleLinearOrder_of_weight_mono`), sum-plus-length weight
   (`strictAncestor_length_add_sum`), and maximum-coordinate weight on strictly increasing tuples
   (`strictAncestor_listMax_of_strictMono`).
2. **Finite-height tree Ramsey theorem** (`exists_fullSubtreeEmb_monochromatic`).
3. **Weak$^*$ and weak tree reformulation of asymptotic structure** (Lemma 1.1):
   `inWeakStarAsymptoticStructure_of_exists_tree`,
   `exists_tree_of_inWeakStarAsymptoticStructure`,
   `inWeakStarAsymptoticStructure_iff_exists_tree`, and weak counterparts
   `inWeakAsymptoticStructure_of_exists_tree`,
   `exists_tree_of_inWeakAsymptoticStructure`,
   `inWeakAsymptoticStructure_iff_exists_tree`.
4. **Finite $\ell_p$ and $c_0$ block nondistortability** (Theorems 1.2 & 1.3):
   `james_c0_nondistortability`, `krivine_rosenthal_lp_nondistortability`.
5. **Weak$^*$ and weak unconditional finite tree property** (Lemma 1.5):
   `exists_fullSubtreeEmb_uncond_weakStar`,
   `hasWeakStarUncondAsymptoticStructureWith_of_finiteTreePropertyWith`,
   `hasWeakStarUncondFiniteTreePropertyWith_of_asymptoticStructureWith`,
   `hasWeakStarUncondAsymptoticStructure_iff_finiteTreeProperty`, and weak counterparts
   `exists_fullSubtreeEmb_uncond_weak`,
   `hasWeakUncondAsymptoticStructureWith_of_finiteTreePropertyWith`,
   `hasWeakUncondFiniteTreePropertyWith_of_asymptoticStructureWith`,
   `hasWeakUncondAsymptoticStructure_iff_finiteTreeProperty`.

## Source correspondence

* `cbbg_in_dual_spaces.tex`:
  - Section 1.1 (`L128–136`): Remark 1 (`compatibleLinearOrder_of_weight_mono`,
    `strictAncestor_length_add_sum`, `strictAncestor_listMax_of_strictMono`).
  - Section 1.3 (`L178–219`): Lemma 1.1 (`inWeakStarAsymptoticStructure_iff_exists_tree`,
    `inWeakAsymptoticStructure_iff_exists_tree`).
  - Section 1.3 (`L224–234`): Theorems 1.2 & 1.3 (`james_c0_nondistortability`,
    `krivine_rosenthal_lp_nondistortability`).
  - Section 1.3 (`L258–277`): Lemma 1.5 (`exists_fullSubtreeEmb_uncond_weakStar`,
    `hasWeakStarUncondAsymptoticStructure_iff_finiteTreeProperty`, and weak counterparts).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Metric Set Topology TopologicalSpace
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2104_10494

universe u

open NormedSpace

/-! ### 1. Remark 1: Compatible Linear Orderings -/

section Remark11

/-- Any bijection `σ : ℕ ≃ T` on a subtree `T ⊆ CountableTreeSeq N` that is monotone with respect
to a strictly prefix-monotone weight function `w : CountableTreeSeq N → ℕ` is a compatible linear
ordering of `T`. -/
theorem compatibleLinearOrder_of_weight_mono {N : ℕ} {T : Set (CountableTreeSeq N)}
    (σ : ℕ ≃ T) (w : CountableTreeSeq N → ℕ)
    (hw : ∀ ⦃s t : CountableTreeSeq N⦄, s ∈ T → t ∈ T → IsTreeStrictAncestor s t → w s < w t)
    (hmono : Monotone fun i : ℕ ↦ w (σ i).1) :
    IsCompatibleSubtreeOrder σ := by
  rw [isCompatibleSubtreeOrder_iff]
  intro i s hs
  refine ⟨σ.symm s, ?_, σ.apply_symm_apply s⟩
  by_contra hnot
  have hle : i ≤ σ.symm s := Nat.le_of_not_lt hnot
  have h1 : w (σ i).1 ≤ w s.1 := by
    have := hmono hle
    simpa only [Equiv.apply_symm_apply] using this
  have h2 : w s.1 < w (σ i).1 := hw s.2 (σ i).2 hs
  omega

/-- Strict tree ancestry strictly increases `s.1.length + s.1.sum` (equivalently
`∑ (s_i + 1)` for `0`-indexed `ℕ`). -/
theorem strictAncestor_length_add_sum {N : ℕ} {s t : CountableTreeSeq N}
    (hst : IsTreeStrictAncestor s t) :
    s.1.length + s.1.sum < t.1.length + t.1.sum := by
  rw [isTreeStrictAncestor_iff_prefix_and_length_lt] at hst
  rcases hst with ⟨⟨u, hu⟩, hlen⟩
  have hsum : s.1.sum ≤ t.1.sum := by
    rw [← hu, List.sum_append]
    omega
  omega

private theorem le_foldl_max_of_mem :
    ∀ (l : List ℕ) (a x : ℕ), x ∈ l → x ≤ l.foldl max a
  | [], _, _, hx => by cases hx
  | y :: ys, a, x, hx => by
      rcases List.mem_cons.mp hx with rfl | hmem
      · have hle : ∀ (r : List ℕ) (b : ℕ), b ≤ r.foldl max b := by
          intro r
          induction r with
          | nil => intro b; exact le_rfl
          | cons z zs ih => intro b; exact le_trans (le_max_left b z) (ih (max b z))
        exact le_trans (le_max_right a x) (hle ys (max a x))
      · exact le_foldl_max_of_mem ys (max a y) x hmem

private theorem foldl_max_lt_of_forall_lt :
    ∀ (l : List ℕ) (a m : ℕ), a < m → (∀ x ∈ l, x < m) → l.foldl max a < m
  | [], _, _, ha, _ => ha
  | x :: xs, a, m, ha, hxs =>
      foldl_max_lt_of_forall_lt xs (max a x) m
        (max_lt ha (hxs x (List.mem_cons_self ..)))
        (fun y hy ↦ hxs y (List.mem_cons_of_mem x hy))

/-- On strictly increasing sequences (`t.1.IsChain (· < ·)`), the maximum shifted coordinate
`(s.1.map (· + 1)).foldl max 0` (which is `0` at the root and `max_i (s_i + 1)` otherwise) is
strictly prefix-monotone. -/
theorem strictAncestor_listMax_of_strictMono {N : ℕ} {s t : CountableTreeSeq N}
    (ht : t.1.IsChain (· < ·)) (hst : IsTreeStrictAncestor s t) :
    (s.1.map (· + 1)).foldl max 0 < (t.1.map (· + 1)).foldl max 0 := by
  rw [isTreeStrictAncestor_iff_prefix_and_length_lt] at hst
  rcases hst with ⟨⟨u, hu⟩, hlen⟩
  have hu_ne : u ≠ [] := by
    intro h0
    rw [h0, List.append_nil] at hu
    rw [hu] at hlen
    omega
  let b : ℕ := u.getLast hu_ne
  have hb_mem_u : b ∈ u := List.getLast_mem hu_ne
  have hb_mem_t : b ∈ t.1 := by
    rw [← hu]
    exact List.mem_append_right s.1 hb_mem_u
  have hpair : t.1.Pairwise (· < ·) := List.isChain_iff_pairwise.mp ht
  rw [← hu] at hpair
  have hs_lt_b : ∀ x ∈ s.1, x < b := fun x hx ↦
    (List.pairwise_append.mp hpair).2.2 x hx b hb_mem_u
  have hlt : (s.1.map (· + 1)).foldl max 0 < b + 1 := by
    refine foldl_max_lt_of_forall_lt (s.1.map (· + 1)) 0 (b + 1) (Nat.succ_pos b) ?_
    intro y hy
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact Nat.add_lt_add_right (hs_lt_b x hx) 1
  have hle : b + 1 ≤ (t.1.map (· + 1)).foldl max 0 :=
    le_foldl_max_of_mem (t.1.map (· + 1)) 0 (b + 1) (List.mem_map_of_mem hb_mem_t)
  omega

end Remark11

/-! ### 2. Finite-Height Tree Ramsey Theorem -/

section TreeRamsey

private theorem isFullSubtree_range_of_emb_data {N : ℕ}
    (toFun : CountableTreeSeq N → CountableTreeSeq N)
    (length_eq : ∀ s, (toFun s).1.length = s.1.length)
    (map_root : toFun (rootTreeSeq N) = rootTreeSeq N)
    (childIdx : ∀ (s : CountableTreeSeq N), s.1.length < N → ℕ → ℕ)
    (strictMono_childIdx : ∀ (s : CountableTreeSeq N) (hs : s.1.length < N),
      StrictMono (childIdx s hs))
    (map_child : ∀ (s : CountableTreeSeq N) (hs : s.1.length < N) (k : ℕ),
      toFun (childTreeSeq s k hs) =
        childTreeSeq (toFun s) (childIdx s hs k) (by rw [length_eq]; exact hs)) :
    IsFullSubtree (Set.range toFun) := by
  let φ : FullSubtreeEmb N (Set.range toFun) :=
    { toFun := toFun
      mem_range' := fun s ↦ ⟨s, rfl⟩
      length_eq := length_eq
      map_root := map_root
      childIdx := childIdx
      strictMono_childIdx := strictMono_childIdx
      map_child := map_child }
  rw [isFullSubtree_iff, isSubtree_iff]
  refine ⟨⟨⟨toFun (rootTreeSeq N), rootTreeSeq N, rfl⟩, ?_⟩, ?_⟩
  · intro s t ht hpref
    rcases ht with ⟨u, rfl⟩
    have hs_eq : s = truncTreeSeq (φ.toFun u) s.1.length := by
      apply Subtype.ext
      rw [val_truncTreeSeq]
      rcases hpref with ⟨w, hw⟩
      rw [← hw, List.take_left]
    rw [hs_eq, ← φ.map_trunc u s.1.length]
    exact ⟨truncTreeSeq u s.1.length, rfl⟩
  · intro t ht hlt
    rcases ht with ⟨u, rfl⟩
    have hu_lt : u.1.length < N := by rw [← length_eq u]; exact hlt
    have hsub : Set.range (childIdx u hu_lt) ⊆
        {n : ℕ | childTreeSeq (toFun u) n hlt ∈ Set.range toFun} := by
      rintro n ⟨k, rfl⟩
      refine ⟨childTreeSeq u k hu_lt, ?_⟩
      simpa using map_child u hu_lt k
    exact (Set.infinite_range_of_injective (strictMono_childIdx u hu_lt).injective).mono hsub

/-- Finite-height tree Ramsey theorem: any finite coloring of the leaves of `CountableTreeSeq N`
is monochromatic on a full subtree embedding `φ : FullSubtreeEmb N T`. -/
theorem exists_fullSubtreeEmb_monochromatic {N : ℕ} {α : Type*} [Finite α]
    (c : {s : CountableTreeSeq N // s.1.length = N} → α) :
    ∃ (T : Set (CountableTreeSeq N)) (_hT : IsFullSubtree T) (φ : FullSubtreeEmb N T) (a : α),
      ∀ (s : CountableTreeSeq N) (hs : s.1.length = N),
        c ⟨φ.toFun s, by rw [φ.length_eq]; exact hs⟩ = a := by
  induction N with
  | zero =>
    have hT : IsFullSubtree (Set.univ : Set (CountableTreeSeq 0)) := by
      rw [isFullSubtree_iff, isSubtree_iff]
      refine ⟨⟨⟨rootTreeSeq 0, trivial⟩, fun _ _ _ _ ↦ trivial⟩, ?_⟩
      intro t _ ht
      omega
    refine ⟨Set.univ, hT,
      { toFun := id
        mem_range' := fun _ ↦ trivial
        length_eq := fun _ ↦ rfl
        map_root := rfl
        childIdx := fun _ hs ↦ False.elim (Nat.not_lt_zero _ hs)
        strictMono_childIdx := fun _ hs ↦ False.elim (Nat.not_lt_zero _ hs)
        map_child := fun _ hs ↦ False.elim (Nat.not_lt_zero _ hs) },
      c ⟨rootTreeSeq 0, by simp⟩, fun s hs ↦ ?_⟩
    have hs0 : s = rootTreeSeq 0 := Subtype.ext (by simp [List.eq_nil_of_length_eq_zero hs])
    subst hs0
    rfl
  | succ N ih =>
    let ck : ℕ → {t : CountableTreeSeq N // t.1.length = N} → α := fun k t ↦
      c ⟨⟨k :: t.1.1, by simp [t.2]⟩, by simp [t.2]⟩
    have hstep (k : ℕ) := ih (ck k)
    choose Tk hTk φk ak hak using hstep
    obtain ⟨a, ha_inf⟩ := Finite.exists_infinite_fiber ak
    have ha_set : {k : ℕ | ak k = a}.Infinite := Set.infinite_coe_iff.mp ha_inf
    let f : ℕ → ℕ := Nat.nth (fun k : ℕ ↦ ak k = a)
    have hf_strict : StrictMono f := Nat.nth_strictMono ha_set
    have hf_mem : ∀ k : ℕ, ak (f k) = a := Nat.nth_mem_of_infinite ha_set
    let toFun : CountableTreeSeq (N + 1) → CountableTreeSeq (N + 1) := fun s ↦
      match hlist : s.1 with
      | [] => rootTreeSeq (N + 1)
      | k :: r =>
        let rTree : CountableTreeSeq N :=
          ⟨r, by have := s.2; rw [hlist] at this; simpa using this⟩
        ⟨f k :: ((φk (f k)).toFun rTree).1, by
          simp [(φk (f k)).length_eq]
          have := s.2
          rw [hlist] at this
          simpa using this⟩
    have hlen : ∀ s, (toFun s).1.length = s.1.length := by
      intro ⟨l, hl⟩
      cases l with
      | nil => simp [toFun]
      | cons k r => simp [toFun, (φk (f k)).length_eq]
    have hroot : toFun (rootTreeSeq (N + 1)) = rootTreeSeq (N + 1) := by
      have h : rootTreeSeq (N + 1) = ⟨[], Nat.zero_le _⟩ := Subtype.ext (val_rootTreeSeq (N + 1))
      calc toFun (rootTreeSeq (N + 1)) = toFun ⟨[], Nat.zero_le _⟩ := congrArg toFun h
        _ = rootTreeSeq (N + 1) := rfl
    let childIdx : ∀ (s : CountableTreeSeq (N + 1)), s.1.length < N + 1 → ℕ → ℕ :=
      fun s hs ↦
        match hlist : s.1 with
        | [] => f
        | k :: r =>
          let rTree : CountableTreeSeq N :=
            ⟨r, by have := s.2; rw [hlist] at this; simpa using this⟩
          have hr_lt : rTree.1.length < N := by
            dsimp only [rTree]; rw [hlist] at hs; simpa using hs
          (φk (f k)).childIdx rTree hr_lt
    have hstrict : ∀ (s : CountableTreeSeq (N + 1)) (hs : s.1.length < N + 1),
        StrictMono (childIdx s hs) := by
      intro ⟨l, hl⟩ hs
      cases l with
      | nil => exact hf_strict
      | cons k r => exact (φk (f k)).strictMono_childIdx _ _
    have hchild : ∀ (s : CountableTreeSeq (N + 1)) (hs : s.1.length < N + 1) (m : ℕ),
        toFun (childTreeSeq s m hs) =
          childTreeSeq (toFun s) (childIdx s hs m) (by rw [hlen]; exact hs) := by
      intro ⟨l, hl⟩ hs m
      cases l with
      | nil =>
        apply Subtype.ext
        have h1 : (childTreeSeq (⟨[], hl⟩ : CountableTreeSeq (N + 1)) m hs).1 = [m] := by simp
        have hr0 : (⟨[], Nat.zero_le N⟩ : CountableTreeSeq N) = rootTreeSeq N :=
          Subtype.ext (by simp)
        have h2 : (toFun (childTreeSeq (⟨[], hl⟩ : CountableTreeSeq (N + 1)) m hs)).1 =
            f m :: ((φk (f m)).toFun (rootTreeSeq N)).1 := by
          have hch : childTreeSeq (⟨[], hl⟩ : CountableTreeSeq (N + 1)) m hs =
              ⟨[m], by simp⟩ := Subtype.ext h1
          rw [hch]
          simp [toFun, hr0]
        rw [h2, (φk (f m)).map_root, val_rootTreeSeq, val_childTreeSeq]
        have hto0 : (toFun ⟨[], hl⟩).1 = [] := by simp [toFun]
        simp [hto0, childIdx]
      | cons k r =>
        apply Subtype.ext
        let rTree : CountableTreeSeq N := ⟨r, by simpa using hl⟩
        have hr_lt : rTree.1.length < N := by dsimp [rTree]; simpa using hs
        have hch : childTreeSeq (⟨k :: r, hl⟩ : CountableTreeSeq (N + 1)) m hs =
            ⟨k :: (r ++ [m]), by simp at hs ⊢; omega⟩ := Subtype.ext (by simp)
        have hrec : ((φk (f k)).toFun (childTreeSeq rTree m hr_lt)).1 =
            ((φk (f k)).toFun rTree).1 ++ [(φk (f k)).childIdx rTree hr_lt m] := by
          rw [(φk (f k)).map_child rTree hr_lt m, val_childTreeSeq]
        have hrc : (⟨r ++ [m], by simp at hs ⊢; omega⟩ : CountableTreeSeq N) =
            childTreeSeq rTree m hr_lt := Subtype.ext (by simp [rTree])
        rw [hch, val_childTreeSeq]
        simp only [toFun, hrc, hrec, childIdx, List.cons_append]
        rfl
    have hT := isFullSubtree_range_of_emb_data toFun hlen hroot childIdx hstrict hchild
    let φ : FullSubtreeEmb (N + 1) (Set.range toFun) :=
      { toFun := toFun
        mem_range' := fun s ↦ ⟨s, rfl⟩
        length_eq := hlen
        map_root := hroot
        childIdx := childIdx
        strictMono_childIdx := hstrict
        map_child := hchild }
    refine ⟨Set.range toFun, hT, φ, a, fun s hs ↦ ?_⟩
    rcases s with ⟨l, hl⟩
    cases l with
    | nil => simp at hs
    | cons k r =>
      have hr_len : r.length = N := by simpa using hs
      let rTree : CountableTreeSeq N := ⟨r, hr_len.le⟩
      have hcolor := hak (f k) rTree hr_len
      rw [hf_mem k] at hcolor
      exact hcolor

private def pullbackUnrootedTree {n : ℕ} {T : Set (CountableTreeSeq n)}
    (φ : FullSubtreeEmb n T) {E : Type*} (x : NonRootTreeSeq n → E) :
    NonRootTreeSeq n → E :=
  fun s ↦ x ⟨φ.toFun s.1, fun h ↦ s.2 (φ.injective (h.trans φ.map_root.symm))⟩

private theorem pullbackUnrootedTree_branch {n : ℕ} {T : Set (CountableTreeSeq n)}
    (φ : FullSubtreeEmb n T) {E : Type*} (x : NonRootTreeSeq n → E)
    (s : CountableTreeSeq n) (hs : s.1.length = n) (i : Fin n) :
    pullbackUnrootedTree φ x ⟨truncTreeSeq s (i.1 + 1), truncTreeSeq_succ_ne_root (by omega)⟩ =
      x ⟨truncTreeSeq (φ.toFun s) (i.1 + 1),
        truncTreeSeq_succ_ne_root (by rw [φ.length_eq]; omega)⟩ := by
  dsimp only [pullbackUnrootedTree]
  exact congrArg x (Subtype.ext (φ.map_trunc s (i.1 + 1)))

end TreeRamsey

/-! ### 3. Lemma 1.1: Weak$^*$ and Weak Tree Reformulation of Asymptotic Structure -/

section Lemma11

private theorem game_congr {n : ℕ} {E : Type*}
    (G : (k : ℕ) → k ≤ n → (Fin (n - k) → E) → Prop)
    {k₁ k₂ : ℕ} (hk : k₁ = k₂) (h₁ : k₁ ≤ n) (h₂ : k₂ ≤ n)
    {acc₁ : Fin (n - k₁) → E} {acc₂ : Fin (n - k₂) → E}
    (hacc : ∀ i : Fin (n - k₁), acc₁ i = acc₂ ⟨i.1, by omega⟩) :
    G k₁ h₁ acc₁ → G k₂ h₂ acc₂ := by
  subst hk
  have hfun : acc₁ = acc₂ := funext fun i ↦ hacc i
  subst hfun
  exact id

private def buildBranchFromGame {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (Submodule ℝ E)}
    (G : (k : ℕ) → k ≤ n → (Fin (n - k) → E) → Prop)
    (hG_step : ∀ (k : ℕ) (hk : k + 1 ≤ n) (acc : Fin (n - (k + 1)) → E),
      G (k + 1) hk acc → ∀ Z ∈ S, ∃ x : Z, ‖(x : E)‖ = 1 ∧
        G k (by omega) (Fin.snoc (α := fun _ ↦ E) acc (x : E) ∘ Fin.cast (by omega)))
    (Z : ℕ → Submodule ℝ E) (hZ : ∀ k, Z k ∈ S)
    (hinit : G n (le_refl n) (fun i : Fin (n - n) ↦ Fin.elim0 (Fin.cast (by omega) i))) :
    (r : List ℕ) → (hr : r.length ≤ n) →
      {acc : Fin r.length → E //
        (∀ i, ‖acc i‖ = 1) ∧
        (∀ (k : ℕ) (r' : List ℕ) (heq : r = k :: r'),
          acc ⟨r'.length, by rw [heq]; simp⟩ ∈ Z k) ∧
        G (n - r.length) (Nat.sub_le n r.length) (acc ∘ Fin.cast (by omega))}
  | [], _ =>
      ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, (fun _ _ h ↦ by cases h),
        game_congr G (by omega) (le_refl n) (Nat.sub_le n 0)
          (fun i ↦ Fin.elim0 (Fin.cast (by omega) i)) hinit⟩
  | k :: r', hr =>
      let prev := buildBranchFromGame G hG_step Z hZ hinit r' (by simp at hr; omega)
      let m : ℕ := n - (r'.length + 1)
      have hm_le : m + 1 ≤ n := by simp at hr; omega
      have hm_eq : n - r'.length = m + 1 := by simp at hr; omega
      have hcast_prev : n - (m + 1) = r'.length := by simp at hr; omega
      have hstep : G (m + 1) hm_le (prev.1 ∘ Fin.cast hcast_prev) :=
        game_congr G hm_eq (Nat.sub_le n r'.length) hm_le (fun _ ↦ rfl) prev.2.2.2
      let hch := hG_step m hm_le (prev.1 ∘ Fin.cast hcast_prev) hstep (Z k) (hZ k)
      let x : Z k := hch.choose
      have hx_norm : ‖(x : E)‖ = 1 := hch.choose_spec.1
      have hx_game : G m (by omega)
          (Fin.snoc (α := fun _ ↦ E) (prev.1 ∘ Fin.cast hcast_prev) (x : E) ∘
            Fin.cast (by omega)) := hch.choose_spec.2
      let acc : Fin (r'.length + 1) → E := Fin.snoc (α := fun _ ↦ E) prev.1 (x : E)
      ⟨acc,
        fun i ↦ Fin.lastCases (by simpa [acc] using hx_norm)
          (fun j ↦ by simpa [acc] using prev.2.1 j) i,
        fun k' r'' heq ↦ by
          injection heq with hk' hr''
          subst hk' hr''
          have hlast : (⟨r'.length, by simp⟩ : Fin (r'.length + 1)) = Fin.last r'.length := rfl
          simp [acc, hlast],
        game_congr G (by simp [m]) (by omega) (Nat.sub_le n (k :: r').length)
          (fun i ↦ by
            dsimp only [Function.comp_apply, acc]
            have hi_lt_succ : i.1 < r'.length + 1 := by simp [m] at hr ⊢; omega
            by_cases hi : i.1 < r'.length
            · have h1 : Fin.cast (by omega : n - m = n - (m + 1) + 1) i =
                  Fin.castSucc ⟨i.1, by omega⟩ := Fin.ext rfl
              have h2 : Fin.cast (by simp at hr; omega :
                  n - (n - (k :: r').length) = (k :: r').length)
                  ⟨i.1, by simp [m]⟩ = Fin.castSucc ⟨i.1, hi⟩ := Fin.ext rfl
              rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_castSucc]
              rfl
            · have hi_eq : i.1 = r'.length := by omega
              have h1 : Fin.cast (by omega : n - m = n - (m + 1) + 1) i =
                  Fin.last (n - (m + 1)) := Fin.ext (by simp [hi_eq, m]; omega)
              have h2 : Fin.cast (by simp at hr; omega :
                  n - (n - (k :: r').length) = (k :: r').length)
                  ⟨i.1, by simp [m]⟩ = Fin.last r'.length := Fin.ext (by simp [hi_eq])
              rw [h1, h2, Fin.snoc_last, Fin.snoc_last])
          hx_game⟩

private theorem buildBranchFromGame_congr {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set (Submodule ℝ E)}
    (G : (k : ℕ) → k ≤ n → (Fin (n - k) → E) → Prop)
    (hG_step : ∀ (k : ℕ) (hk : k + 1 ≤ n) (acc : Fin (n - (k + 1)) → E),
      G (k + 1) hk acc → ∀ Z ∈ S, ∃ x : Z, ‖(x : E)‖ = 1 ∧
        G k (by omega) (Fin.snoc (α := fun _ ↦ E) acc (x : E) ∘ Fin.cast (by omega)))
    (Z : ℕ → Submodule ℝ E) (hZ : ∀ k, Z k ∈ S)
    (hinit : G n (le_refl n) (fun i : Fin (n - n) ↦ Fin.elim0 (Fin.cast (by omega) i)))
    {r₁ r₂ : List ℕ} (heq : r₁ = r₂) (h₁ : r₁.length ≤ n) (h₂ : r₂.length ≤ n)
    {j₁ j₂ : ℕ} (hj : j₁ = j₂) (hj₁ : j₁ < r₁.length) (hj₂ : j₂ < r₂.length) :
    (buildBranchFromGame G hG_step Z hZ hinit r₁ h₁).1 ⟨j₁, hj₁⟩ =
      (buildBranchFromGame G hG_step Z hZ hinit r₂ h₂).1 ⟨j₂, hj₂⟩ := by
  subst heq; subst hj; rfl

private theorem buildBranchFromGame_prefix {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set (Submodule ℝ E)}
    (G : (k : ℕ) → k ≤ n → (Fin (n - k) → E) → Prop)
    (hG_step : ∀ (k : ℕ) (hk : k + 1 ≤ n) (acc : Fin (n - (k + 1)) → E),
      G (k + 1) hk acc → ∀ Z ∈ S, ∃ x : Z, ‖(x : E)‖ = 1 ∧
        G k (by omega) (Fin.snoc (α := fun _ ↦ E) acc (x : E) ∘ Fin.cast (by omega)))
    (Z : ℕ → Submodule ℝ E) (hZ : ∀ k, Z k ∈ S)
    (hinit : G n (le_refl n) (fun i : Fin (n - n) ↦ Fin.elim0 (Fin.cast (by omega) i))) :
    ∀ (r : List ℕ) (hr : r.length ≤ n) (j : ℕ) (hj : j < r.length),
      (buildBranchFromGame G hG_step Z hZ hinit r hr).1 ⟨j, hj⟩ =
        (buildBranchFromGame G hG_step Z hZ hinit (r.drop (r.length - (j + 1))) (by simp; omega)).1
          ⟨j, by simp; omega⟩
  | [], _, _, hj => by simp at hj
  | k :: r', hr, j, hj => by
    by_cases hlt : j < r'.length
    · have hsnoc : (buildBranchFromGame G hG_step Z hZ hinit (k :: r') hr).1 ⟨j, hj⟩ =
          (buildBranchFromGame G hG_step Z hZ hinit r' (by simp at hr; omega)).1 ⟨j, hlt⟩ := by
        change Fin.snoc (α := fun _ ↦ E)
          (buildBranchFromGame G hG_step Z hZ hinit r' _).1 _ (Fin.castSucc ⟨j, hlt⟩) = _
        rw [Fin.snoc_castSucc]
      rw [hsnoc]
      have hdrop : (k :: r').drop ((k :: r').length - (j + 1)) =
          r'.drop (r'.length - (j + 1)) := by
        have hsub : (k :: r').length - (j + 1) = (r'.length - (j + 1)) + 1 := by simp; omega
        rw [hsub, List.drop_succ_cons]
      exact (buildBranchFromGame_prefix G hG_step Z hZ hinit r' (by simp at hr; omega) j hlt).trans
        (buildBranchFromGame_congr G hG_step Z hZ hinit hdrop.symm _ _ rfl _ _)
    · have hj_eq : j = r'.length := by simp at hj; omega
      have hdrop : (k :: r').drop ((k :: r').length - (j + 1)) = k :: r' := by
        have hsub : (k :: r').length - (j + 1) = 0 := by simp [hj_eq]
        rw [hsub, List.drop_zero]
      exact buildBranchFromGame_congr G hG_step Z hZ hinit hdrop.symm _ _ rfl _ _

private theorem exists_tree_from_game {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (Submodule ℝ E)}
    (G : (k : ℕ) → k ≤ n → (Fin (n - k) → E) → Prop)
    (hG_step : ∀ (k : ℕ) (hk : k + 1 ≤ n) (acc : Fin (n - (k + 1)) → E),
      G (k + 1) hk acc → ∀ Z ∈ S, ∃ x : Z, ‖(x : E)‖ = 1 ∧
        G k (by omega) (Fin.snoc (α := fun _ ↦ E) acc (x : E) ∘ Fin.cast (by omega)))
    (Z : ℕ → Submodule ℝ E) (hZ : ∀ k, Z k ∈ S)
    (hinit : G n (le_refl n) (fun i : Fin (n - n) ↦ Fin.elim0 (Fin.cast (by omega) i))) :
    ∃ x : NonRootTreeSeq n → E,
      (∀ s, ‖x s‖ = 1) ∧
      (∀ (t : CountableTreeSeq n) (ht : t.1.length < n) (k : ℕ),
        x ⟨childTreeSeq t k ht, childTreeSeq_ne_root t k ht⟩ ∈ Z k) ∧
      (∀ (s : CountableTreeSeq n) (hs : s.1.length = n),
        G 0 (Nat.zero_le n) (fun i : Fin (n - 0) ↦
          x ⟨truncTreeSeq s (i.1 + 1), truncTreeSeq_succ_ne_root (by omega)⟩)) := by
  let x : NonRootTreeSeq n → E := fun s ↦
    have hpos : 0 < s.1.1.length := by
      cases h : s.1.1 with
      | nil => exact absurd (Subtype.ext (by simpa using h)) s.2
      | cons _ _ => simp
    (buildBranchFromGame G hG_step Z hZ hinit s.1.1.reverse (by simpa using s.1.2)).1
      ⟨s.1.1.length - 1, by simp; omega⟩
  refine ⟨x, fun s ↦ (buildBranchFromGame G hG_step Z hZ hinit _ _).2.1 _, ?_, ?_⟩
  · intro t ht k
    have hrev : (childTreeSeq t k ht).1.reverse = k :: t.1.reverse := by
      rw [val_childTreeSeq, List.reverse_append]; rfl
    have hmem := (buildBranchFromGame G hG_step Z hZ hinit (childTreeSeq t k ht).1.reverse
      (by simpa using (childTreeSeq t k ht).2)).2.2.1 k t.1.reverse hrev
    have hidx : (⟨(childTreeSeq t k ht).1.length - 1, by simp⟩ :
        Fin (childTreeSeq t k ht).1.reverse.length) = ⟨t.1.reverse.length, by simp⟩ := by
      ext; simp
    simpa only [x, hidx] using hmem
  · intro s hs
    have h0 := (buildBranchFromGame G hG_step Z hZ hinit s.1.reverse (by simpa using s.2)).2.2.2
    refine game_congr G (by simp [hs]) (Nat.sub_le n _) (Nat.zero_le n) (fun i ↦ ?_) h0
    dsimp only [Function.comp_apply]
    have hi_lt : i.1 < s.1.reverse.length := by simp [hs]; omega
    have hpref := buildBranchFromGame_prefix G hG_step Z hZ hinit
      s.1.reverse (by simpa using s.2) i.1 hi_lt
    have hdrop : s.1.reverse.drop (s.1.reverse.length - (i.1 + 1)) =
        (truncTreeSeq s (i.1 + 1)).1.reverse := by
      rw [val_truncTreeSeq, List.reverse_take]
      simp [hs]
    have hlen_tr : (truncTreeSeq s (i.1 + 1)).1.length = i.1 + 1 := by
      rw [val_truncTreeSeq, List.length_take_of_le (by omega)]
    exact hpref.trans (buildBranchFromGame_congr G hG_step Z hZ hinit hdrop _ _
      (by dsimp; omega) _ _)

private theorem tendsto_weakStar_zero_of_mem_kerInter_dense
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {d : ℕ → X} (hd : DenseRange d) {u : ℕ → StrongDual ℝ X}
    (hnorm : ∀ k, ‖u k‖ ≤ 1)
    (hker : ∀ k, u k ∈ AsymptoticConvexity.weakStarKerInterSubspace ℝ X (fun i : Fin k ↦ d i)) :
    ∀ y : X, Tendsto (fun k ↦ u k y) atTop (𝓝 0) := by
  intro y
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨N, hN⟩ := Metric.denseRange_iff.mp hd y η hη
  refine ⟨N + 1, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hzero : u k (d N) = 0 :=
    (AsymptoticConvexity.mem_weakStarKerInterSubspace_iff ℝ X (fun i : Fin k ↦ d i) (u k)).mp
      (hker k) ⟨N, by omega⟩
  have hsub : u k y = u k (y - d N) := by rw [map_sub, hzero, sub_zero]
  rw [hsub]
  calc |u k (y - d N)| = ‖u k (y - d N)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖u k‖ * ‖y - d N‖ := (u k).le_opNorm (y - d N)
    _ ≤ 1 * ‖y - d N‖ := mul_le_mul_of_nonneg_right (hnorm k) (norm_nonneg _)
    _ = dist y (d N) := by rw [one_mul, dist_eq_norm]
    _ < η := hN

private theorem tendsto_weak_zero_of_mem_kerInter_dense
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : ℕ → StrongDual ℝ X} (hf : DenseRange f) {u : ℕ → X}
    (hnorm : ∀ k, ‖u k‖ ≤ 1)
    (hker : ∀ k, u k ∈ AsymptoticConvexity.kerInterSubspace ℝ X (fun i : Fin k ↦ f i)) :
    ∀ g : StrongDual ℝ X, Tendsto (fun k ↦ g (u k)) atTop (𝓝 0) := by
  intro g
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨N, hN⟩ := Metric.denseRange_iff.mp hf g η hη
  refine ⟨N + 1, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hzero : f N (u k) = 0 :=
    (AsymptoticConvexity.mem_kerInterSubspace_iff ℝ X (fun i : Fin k ↦ f i) (u k)).mp
      (hker k) ⟨N, by omega⟩
  have hsub : g (u k) = (g - f N) (u k) := by simp [hzero]
  rw [hsub]
  calc |(g - f N) (u k)| = ‖(g - f N) (u k)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖g - f N‖ * ‖u k‖ := (g - f N).le_opNorm (u k)
    _ ≤ ‖g - f N‖ * 1 := mul_le_mul_of_nonneg_left (hnorm k) (norm_nonneg _)
    _ = dist g (f N) := by rw [mul_one, dist_eq_norm]
    _ < η := hN

private theorem truncTreeSeq_child_of_lt {n : ℕ} (s : CountableTreeSeq n) (m : ℕ)
    (hs : s.1.length + 1 ≤ n) {j : ℕ} (hj : j ≤ s.1.length) :
    truncTreeSeq (childTreeSeq s m hs) j = truncTreeSeq s j := by
  apply Subtype.ext
  simp [List.take_append_of_le_length hj]

private theorem close_child_snoc {n k : ℕ} {E : Type*} [NormedAddCommGroup E]
    (hk : k + 1 ≤ n) {s : CountableTreeSeq n} (hs : s.1.length = n - (k + 1))
    {M : ℕ} {δ : ℝ} {x : NonRootTreeSeq n → E} {acc : Fin (n - (k + 1)) → E} {z : E}
    (hclose : ∀ i : Fin (n - (k + 1)),
      ‖x ⟨truncTreeSeq s (i.1 + 1), truncTreeSeq_succ_ne_root (by omega)⟩ - acc i‖ ≤ δ)
    (hz : ‖x ⟨childTreeSeq s M (by omega), childTreeSeq_ne_root s M (by omega)⟩ - z‖ ≤ δ) :
    ∀ i : Fin (n - k),
      ‖x ⟨truncTreeSeq (childTreeSeq s M (by omega)) (i.1 + 1),
          truncTreeSeq_succ_ne_root (by simp; omega)⟩ -
        (Fin.snoc (α := fun _ ↦ E) acc z ∘ Fin.cast (by omega)) i‖ ≤ δ := by
  intro i
  dsimp only [Function.comp_apply]
  have hslt : s.1.length < n := by omega
  by_cases hi : i.1 < n - (k + 1)
  · have hcast : Fin.cast (by omega : n - k = n - (k + 1) + 1) i =
        Fin.castSucc ⟨i.1, hi⟩ := Fin.ext rfl
    rw [hcast, Fin.snoc_castSucc]
    have htr : (⟨truncTreeSeq (childTreeSeq s M hslt) (i.1 + 1),
        truncTreeSeq_succ_ne_root (by simp; omega)⟩ : NonRootTreeSeq n) =
        ⟨truncTreeSeq s (i.1 + 1), truncTreeSeq_succ_ne_root (by omega)⟩ :=
      Subtype.ext (truncTreeSeq_child_of_lt s M hslt (by omega))
    rw [htr]
    exact hclose ⟨i.1, hi⟩
  · have hi_eq : i.1 = n - (k + 1) := by omega
    have hcast : Fin.cast (by omega : n - k = n - (k + 1) + 1) i =
        Fin.last (n - (k + 1)) := Fin.ext (by simp [hi_eq])
    rw [hcast, Fin.snoc_last]
    have htr : (⟨truncTreeSeq (childTreeSeq s M hslt) (i.1 + 1),
        truncTreeSeq_succ_ne_root (by simp; omega)⟩ : NonRootTreeSeq n) =
        ⟨childTreeSeq s M hslt, childTreeSeq_ne_root s M hslt⟩ :=
      Subtype.ext (truncTreeSeq_of_length_le _ (by simp; omega))
    rw [htr]
    exact hz

private theorem game_of_exists_tree {n : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set (Submodule ℝ E)} {C ε δ : ℝ} {e : Fin n → F}
    (G : (k : ℕ) → k ≤ n → (Fin (n - k) → E) → Prop)
    (hG_zero : ∀ (h0 : 0 ≤ n) (acc : Fin (n - 0) → E),
      AreEquivTuples (C * (1 + ε)) (fun i : Fin n ↦ acc ⟨i.1, by omega⟩) e → G 0 h0 acc)
    (hG_succ : ∀ (k : ℕ) (hk : k + 1 ≤ n) (acc : Fin (n - (k + 1)) → E),
      (∀ Z ∈ S, ∃ x : Z, ‖(x : E)‖ = 1 ∧
        G k (by omega) (Fin.snoc (α := fun _ ↦ E) acc (x : E) ∘ Fin.cast (by omega))) →
      G (k + 1) hk acc)
    (hδ_spec : ∀ (v w : Fin n → E), (∀ i, ‖v i‖ = 1) →
      AreEquivTuples (C * (1 + δ)) v e → (∀ i, ‖v i - w i‖ ≤ δ) →
      AreEquivTuples (C * (1 + ε)) w e)
    (x : NonRootTreeSeq n → E) (hx_norm : ∀ s, ‖x s‖ = 1)
    (hx_approx : ∀ (s : CountableTreeSeq n) (hs : s.1.length < n) (Z : Submodule ℝ E),
      Z ∈ S → ∃ m : ℕ, ∃ z : Z, ‖(z : E)‖ = 1 ∧
        ‖x ⟨childTreeSeq s m hs, childTreeSeq_ne_root s m hs⟩ - (z : E)‖ ≤ δ)
    (hx_branch : ∀ (s : CountableTreeSeq n) (hs : s.1.length = n),
      AreEquivTuples (C * (1 + δ))
        (fun i : Fin n ↦ x ⟨truncTreeSeq s (i.1 + 1), truncTreeSeq_succ_ne_root (by omega)⟩) e) :
    G n (le_refl n) (fun i : Fin (n - n) ↦ Fin.elim0 (Fin.cast (by omega) i)) := by
  have hrec : ∀ (k : ℕ) (hk : k ≤ n) (s : CountableTreeSeq n) (hs : s.1.length = n - k)
      (acc : Fin (n - k) → E),
      (∀ i : Fin (n - k),
        ‖x ⟨truncTreeSeq s (i.1 + 1), truncTreeSeq_succ_ne_root (by omega)⟩ - acc i‖ ≤ δ) →
      G k hk acc := by
    intro k
    induction k with
    | zero =>
      intro hk s hs acc hclose
      refine hG_zero hk acc ?_
      have hsn : s.1.length = n := by omega
      exact hδ_spec
        (fun i ↦ x ⟨truncTreeSeq s (i.1 + 1), truncTreeSeq_succ_ne_root (by omega)⟩)
        (fun i ↦ acc ⟨i.1, by omega⟩) (fun _ ↦ hx_norm _) (hx_branch s hsn)
        (fun i ↦ hclose ⟨i.1, by omega⟩)
    | succ k ih =>
      intro hk s hs acc hclose
      refine hG_succ k hk acc fun Z hZ ↦ ?_
      have hslt : s.1.length < n := by omega
      obtain ⟨M, z, hz_norm, hz_dist⟩ := hx_approx s hslt Z hZ
      refine ⟨z, hz_norm, ih (by omega) (childTreeSeq s M hslt) (by simp; omega)
        (Fin.snoc (α := fun _ ↦ E) acc (z : E) ∘ Fin.cast (by omega))
        (close_child_snoc hk hs hclose hz_dist)⟩
  exact hrec n (le_refl n) (rootTreeSeq n) (by simp)
    (fun i : Fin (n - n) ↦ Fin.elim0 (Fin.cast (by omega) i))
    (fun i ↦ Fin.elim0 (Fin.cast (by omega) i))

/-- **Lemma 1.1 (reverse direction, weak$^*$, no separability needed)**: if for every `ε > 0`
there exists a weak$^*$-null normalized unrooted tree of height `n` whose branches are all
`C * (1 + ε)`-equivalent to `e`, then `e` lies in the `n`-th weak$^*$ asymptotic structure of
`StrongDual ℝ X` up to `C`. -/
theorem inWeakStarAsymptoticStructure_of_exists_tree {n : ℕ} {X F : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {C : ℝ} {e : Fin n → F} (hC : 1 ≤ C) (he : LinearIndependent ℝ e) (he_norm : ∀ i, ‖e i‖ = 1)
    (htree : ∀ ε : ℝ, 0 < ε → ∃ xStar : NonRootTreeSeq n → StrongDual ℝ X,
      IsWeakStarNullUnrootedTree xStar ∧ (∀ s, ‖xStar s‖ = 1) ∧
      ∀ (s : CountableTreeSeq n) (hs : s.1.length = n),
        AreEquivTuples (C * (1 + ε))
          (fun i : Fin n ↦ xStar ⟨truncTreeSeq s (i.1 + 1),
            truncTreeSeq_succ_ne_root (by omega)⟩) e) :
    InWeakStarAsymptoticStructure (X := X) C e := by
  rw [inWeakStarAsymptoticStructure_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδ_spec⟩ := exists_perturb_delta_areEquivTuples he he_norm hC hε
  obtain ⟨xStar, hx_null, hx_norm, hx_branch⟩ := htree δ hδ
  refine game_of_exists_tree (WeakStarAsymptoticGame (X := X) (C * (1 + ε)) e)
    (fun h0 acc h ↦ (weakStarAsymptoticGame_zero h0 acc).mpr h)
    (fun k hk acc h ↦ (weakStarAsymptoticGame_succ hk acc).mpr h)
    hδ_spec xStar hx_norm (fun s hs Z hZ ↦ ?_) hx_branch
  have hev := weakStarNull_eventually_close_sphere
    (zStar := fun m ↦ xStar ⟨childTreeSeq s m hs, childTreeSeq_ne_root s m hs⟩)
    (isWeakStarNullUnrootedTree_iff.mp hx_null s hs) (fun m ↦ hx_norm _) hZ hδ
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨z, hz_n, hz_d⟩ := hM M le_rfl
  exact ⟨M, z, hz_n, le_of_lt hz_d⟩

/-- **Lemma 1.1 (forward direction, weak$^*$)**: if `X` is separable and `e` belongs to the
`n`-th weak$^*$ asymptotic structure of `StrongDual ℝ X` up to `C`, then for every `ε > 0`, there
exists a weak$^*$-null normalized unrooted tree of height `n` whose branches are all
`C * (1 + ε)`-equivalent to `e`. -/
theorem exists_tree_of_inWeakStarAsymptoticStructure {n : ℕ} {X F : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [SeparableSpace X]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {C : ℝ} {e : Fin n → F}
    (hIn : InWeakStarAsymptoticStructure (X := X) C e) :
    ∀ ε : ℝ, 0 < ε → ∃ xStar : NonRootTreeSeq n → StrongDual ℝ X,
      IsWeakStarNullUnrootedTree xStar ∧ (∀ s, ‖xStar s‖ = 1) ∧
      ∀ (s : CountableTreeSeq n) (hs : s.1.length = n),
        AreEquivTuples (C * (1 + ε))
          (fun i : Fin n ↦ xStar ⟨truncTreeSeq s (i.1 + 1),
            truncTreeSeq_succ_ne_root (by omega)⟩) e := by
  intro ε hε
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq X
  let Z : ℕ → Submodule ℝ (StrongDual ℝ X) :=
    fun k ↦ AsymptoticConvexity.weakStarKerInterSubspace ℝ X (fun i : Fin k ↦ d i)
  have hZ : ∀ k, Z k ∈ AsymptoticConvexity.weakStarCofSubspaces ℝ X :=
    fun k ↦ AsymptoticConvexity.weakStarKerInterSubspace_mem_weakStarCofSubspaces ℝ X _
  have hinit := (inWeakStarAsymptoticStructure_iff.mp hIn) ε hε
  obtain ⟨xStar, hx_norm, hx_mem, hx_end⟩ := exists_tree_from_game
    (WeakStarAsymptoticGame (X := X) (C * (1 + ε)) e)
    (fun k hk acc h ↦ (weakStarAsymptoticGame_succ hk acc).mp h) Z hZ hinit
  refine ⟨xStar, ?_, hx_norm, fun s hs ↦ (weakStarAsymptoticGame_zero _ _).mp (hx_end s hs)⟩
  rw [isWeakStarNullUnrootedTree_iff]
  intro t ht y
  exact tendsto_weakStar_zero_of_mem_kerInter_dense hd (fun k ↦ (hx_norm _).le)
    (fun k ↦ hx_mem t ht k) y

/-- **Lemma 1.1 (weak$^*$ equivalence)**: for separable `X`, `e` belongs to the `n`-th weak$^*$
asymptotic structure of `StrongDual ℝ X` up to `C ≥ 1` iff for every `ε > 0`, there is a
weak$^*$-null normalized unrooted tree of height `n` whose branches are all
`C * (1 + ε)`-equivalent to `e`. -/
theorem inWeakStarAsymptoticStructure_iff_exists_tree {n : ℕ} {X F : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [SeparableSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {C : ℝ} {e : Fin n → F} (hC : 1 ≤ C) (he : LinearIndependent ℝ e) (he_norm : ∀ i, ‖e i‖ = 1) :
    InWeakStarAsymptoticStructure (X := X) C e ↔
      ∀ ε : ℝ, 0 < ε → ∃ xStar : NonRootTreeSeq n → StrongDual ℝ X,
        IsWeakStarNullUnrootedTree xStar ∧ (∀ s, ‖xStar s‖ = 1) ∧
        ∀ (s : CountableTreeSeq n) (hs : s.1.length = n),
          AreEquivTuples (C * (1 + ε))
            (fun i : Fin n ↦ xStar ⟨truncTreeSeq s (i.1 + 1),
              truncTreeSeq_succ_ne_root (by omega)⟩) e :=
  ⟨exists_tree_of_inWeakStarAsymptoticStructure,
    inWeakStarAsymptoticStructure_of_exists_tree hC he he_norm⟩

/-- **Lemma 1.1 (reverse direction, weak, no separability needed)**: if for every `ε > 0`
there exists a weakly null normalized unrooted tree of height `n` in `X` whose branches are all
`C * (1 + ε)`-equivalent to `e`, then `e` lies in the `n`-th asymptotic structure of `X` up to
`C`. -/
theorem inWeakAsymptoticStructure_of_exists_tree {n : ℕ} {X F : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {C : ℝ} {e : Fin n → F} (hC : 1 ≤ C) (he : LinearIndependent ℝ e) (he_norm : ∀ i, ‖e i‖ = 1)
    (htree : ∀ ε : ℝ, 0 < ε → ∃ x : NonRootTreeSeq n → X,
      IsWeakNullUnrootedTree x ∧ (∀ s, ‖x s‖ = 1) ∧
      ∀ (s : CountableTreeSeq n) (hs : s.1.length = n),
        AreEquivTuples (C * (1 + ε))
          (fun i : Fin n ↦ x ⟨truncTreeSeq s (i.1 + 1),
            truncTreeSeq_succ_ne_root (by omega)⟩) e) :
    InWeakAsymptoticStructure (X := X) C e := by
  rw [inWeakAsymptoticStructure_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδ_spec⟩ := exists_perturb_delta_areEquivTuples he he_norm hC hε
  obtain ⟨x, hx_null, hx_norm, hx_branch⟩ := htree δ hδ
  refine game_of_exists_tree (WeakAsymptoticGame (X := X) (C * (1 + ε)) e)
    (fun h0 acc h ↦ (weakAsymptoticGame_zero h0 acc).mpr h)
    (fun k hk acc h ↦ (weakAsymptoticGame_succ hk acc).mpr h)
    hδ_spec x hx_norm (fun s hs Y hY ↦ ?_) hx_branch
  have hev := weakNull_eventually_close_sphere
    (z := fun m ↦ x ⟨childTreeSeq s m hs, childTreeSeq_ne_root s m hs⟩)
    (isWeakNullUnrootedTree_iff.mp hx_null s hs) (fun m ↦ hx_norm _) hY hδ
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨y, hy_n, hy_d⟩ := hM M le_rfl
  exact ⟨M, y, hy_n, le_of_lt hy_d⟩

/-- **Lemma 1.1 (forward direction, weak)**: if `StrongDual ℝ X` is separable and `e` belongs to
the `n`-th asymptotic structure of `X` up to `C`, then for every `ε > 0`, there exists a weakly
null normalized unrooted tree of height `n` in `X` whose branches are all
`C * (1 + ε)`-equivalent to `e`. -/
theorem exists_tree_of_inWeakAsymptoticStructure {n : ℕ} {X F : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [SeparableSpace (StrongDual ℝ X)]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {C : ℝ} {e : Fin n → F}
    (hIn : InWeakAsymptoticStructure (X := X) C e) :
    ∀ ε : ℝ, 0 < ε → ∃ x : NonRootTreeSeq n → X,
      IsWeakNullUnrootedTree x ∧ (∀ s, ‖x s‖ = 1) ∧
      ∀ (s : CountableTreeSeq n) (hs : s.1.length = n),
        AreEquivTuples (C * (1 + ε))
          (fun i : Fin n ↦ x ⟨truncTreeSeq s (i.1 + 1),
            truncTreeSeq_succ_ne_root (by omega)⟩) e := by
  intro ε hε
  obtain ⟨f, hf⟩ := TopologicalSpace.exists_dense_seq (StrongDual ℝ X)
  let Y : ℕ → Submodule ℝ X :=
    fun k ↦ AsymptoticConvexity.kerInterSubspace ℝ X (fun i : Fin k ↦ f i)
  have hY : ∀ k, Y k ∈ AsymptoticConvexity.cofSubspaces ℝ X :=
    fun k ↦ AsymptoticConvexity.kerInterSubspace_mem_cofSubspaces ℝ X _
  have hinit := (inWeakAsymptoticStructure_iff.mp hIn) ε hε
  obtain ⟨x, hx_norm, hx_mem, hx_end⟩ := exists_tree_from_game
    (WeakAsymptoticGame (X := X) (C * (1 + ε)) e)
    (fun k hk acc h ↦ (weakAsymptoticGame_succ hk acc).mp h) Y hY hinit
  refine ⟨x, ?_, hx_norm, fun s hs ↦ (weakAsymptoticGame_zero _ _).mp (hx_end s hs)⟩
  rw [isWeakNullUnrootedTree_iff]
  intro t ht g
  exact tendsto_weak_zero_of_mem_kerInter_dense hf (fun k ↦ (hx_norm _).le)
    (fun k ↦ hx_mem t ht k) g

/-- **Lemma 1.1 (weak equivalence)**: for `X` with separable dual, `e` belongs to the `n`-th
asymptotic structure of `X` up to `C ≥ 1` iff for every `ε > 0`, there is a weakly null normalized
unrooted tree of height `n` in `X` whose branches are all `C * (1 + ε)`-equivalent to `e`. -/
theorem inWeakAsymptoticStructure_iff_exists_tree {n : ℕ} {X F : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [SeparableSpace (StrongDual ℝ X)]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {C : ℝ} {e : Fin n → F} (hC : 1 ≤ C) (he : LinearIndependent ℝ e) (he_norm : ∀ i, ‖e i‖ = 1) :
    InWeakAsymptoticStructure (X := X) C e ↔
      ∀ ε : ℝ, 0 < ε → ∃ x : NonRootTreeSeq n → X,
        IsWeakNullUnrootedTree x ∧ (∀ s, ‖x s‖ = 1) ∧
        ∀ (s : CountableTreeSeq n) (hs : s.1.length = n),
          AreEquivTuples (C * (1 + ε))
            (fun i : Fin n ↦ x ⟨truncTreeSeq s (i.1 + 1),
              truncTreeSeq_succ_ne_root (by omega)⟩) e :=
  ⟨exists_tree_of_inWeakAsymptoticStructure,
    inWeakAsymptoticStructure_of_exists_tree hC he he_norm⟩

end Lemma11

/-! ### 4. Theorems 1.2 & 1.3: Finite `c₀` and `ℓ_p` Block Nondistortability -/

section Theorems12_13

private theorem areEquivTuples_block_of_raw (p : ℝ≥0∞) [Fact (1 ≤ p)] {m : ℕ} {C ε : ℝ}
    (hε : 0 < ε)
    (hraw : ∀ δ : ℝ, 0 < δ → ∃ n : ℕ, 1 ≤ n ∧
      ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : Fin n → E) (A B : ℝ),
        0 < A → 0 < B → A * B ≤ C →
        (∀ a : Fin n → ℝ,
          A⁻¹ * ‖WithLp.toLp p a‖ ≤ ‖∑ i, a i • e i‖ ∧
            ‖∑ i, a i • e i‖ ≤ B * ‖WithLp.toLp p a‖) →
        ∃ f : Fin m → E, IsNormalizedBlockBasis e f ∧
          ∀ b : Fin m → ℝ,
            (1 + δ)⁻¹ * ‖WithLp.toLp p b‖ ≤ ‖∑ j, b j • f j‖ ∧
              ‖∑ j, b j • f j‖ ≤ (1 + δ) * ‖WithLp.toLp p b‖) :
    ∃ n : ℕ, 1 ≤ n ∧
      ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : Fin n → E),
        AreEquivTuples C e (lpBasis p n) →
        ∃ f : Fin m → E, IsNormalizedBlockBasis e f ∧ AreEquivTuples (1 + ε) f (lpBasis p m) := by
  let δ : ℝ := min (ε / 3) 1
  have hδ : 0 < δ := lt_min (by linarith) one_pos
  have hsq : (1 + δ) * (1 + δ) ≤ 1 + ε := by
    have h1 : δ ≤ ε / 3 := min_le_left _ _
    have h2 : δ ≤ 1 := min_le_right _ _
    nlinarith
  obtain ⟨n, hn, hblock⟩ := hraw δ hδ
  refine ⟨n, hn, fun e he ↦ ?_⟩
  obtain ⟨A, B, hA, hB, hAB, hbounds⟩ := areEquivTuples_iff.mp he
  have hbounds' : ∀ a : Fin n → ℝ,
      A⁻¹ * ‖WithLp.toLp p a‖ ≤ ‖∑ i, a i • e i‖ ∧ ‖∑ i, a i • e i‖ ≤ B * ‖WithLp.toLp p a‖ :=
    fun a ↦ by simpa only [sum_smul_lpBasis] using hbounds a
  obtain ⟨f, hf_block, hf_eq⟩ := hblock e A B hA hB hAB hbounds'
  refine ⟨f, hf_block, areEquivTuples_iff.mpr ⟨1 + δ, 1 + δ, by linarith, by linarith, hsq,
    fun b ↦ by simpa only [sum_smul_lpBasis] using hf_eq b⟩⟩

/-- **Theorem 1.2 (James, finite nondistortability of `c₀`)**: wired directly to
`NormedSpace.exists_ellInfty_blockBasis` (proved under standard Lean axioms). -/
theorem james_c0_nondistortability (m : ℕ) (hm : 1 ≤ m) (C : ℝ) (hC : 1 ≤ C)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, 1 ≤ n ∧
      ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : Fin n → E),
        AreEquivTuples C e (lpBasis ⊤ n) →
        ∃ f : Fin m → E, IsNormalizedBlockBasis e f ∧ AreEquivTuples (1 + ε) f (lpBasis ⊤ m) :=
  areEquivTuples_block_of_raw.{u} ⊤ hε fun δ hδ ↦
    NormedSpace.exists_ellInfty_blockBasis.{u} m hm C hC δ hδ

private theorem ellOne_nondistortability (m : ℕ) (hm : 1 ≤ m) (C : ℝ) (hC : 1 ≤ C)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, 1 ≤ n ∧
      ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : Fin n → E),
        AreEquivTuples C e (lpBasis 1 n) →
        ∃ f : Fin m → E, IsNormalizedBlockBasis e f ∧ AreEquivTuples (1 + ε) f (lpBasis 1 m) :=
  areEquivTuples_block_of_raw.{u} 1 hε fun δ hδ ↦
    NormedSpace.exists_ellOne_blockBasis.{u} m hm C hC δ hδ

/-- **Theorem 1.3 (Krivine/Rosenthal, finite nondistortability of `ℓ_p`, `1 ≤ p < ∞`)**: wired to
`NormedSpace.exists_ellOne_blockBasis` for `p = 1` and `NormedSpace.exists_lp_blockBasis` for
`1 < p < ∞` (both proved under standard Lean axioms in `PaperLib`). -/
theorem krivine_rosenthal_lp_nondistortability (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (m : ℕ) (hm : 1 ≤ m) (C : ℝ) (hC : 1 ≤ C) (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, 1 ≤ n ∧
      ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : Fin n → E),
        AreEquivTuples C e (lpBasis p n) →
        ∃ f : Fin m → E, IsNormalizedBlockBasis e f ∧ AreEquivTuples (1 + ε) f (lpBasis p m) := by
  by_cases hp1 : p = 1
  · subst hp1
    exact ellOne_nondistortability.{u} m hm C hC ε hε
  · refine areEquivTuples_block_of_raw.{u} p hε fun δ hδ ↦ ?_
    have hp_real : 1 ≤ p.toReal := by
      simpa using ENNReal.toReal_mono hp (Fact.out : (1 : ℝ≥0∞) ≤ p)
    have hp_eq : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hp
    rw [← hp_eq]
    exact NormedSpace.exists_lp_blockBasis.{u} p.toReal hp_real m hm C hC δ hδ

end Theorems12_13

/-! ### 5. Lemma 1.5: Weak$^*$ and Weak Unconditional Finite Tree Property -/

section Lemma15

private theorem sum_abs_le_of_isUnconditionalTuple {n : ℕ} {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {C : ℝ} {w : Fin n → E}
    (hC : 1 ≤ C) (hw_norm : ∀ i, ‖w i‖ = 1) (hw_unc : IsUnconditionalTuple C w)
    (a : Fin n → ℝ) :
    ∑ i : Fin n, |a i| ≤ ((n : ℝ) + 1) * (1 + C) * ‖∑ i : Fin n, a i • w i‖ := by
  have hcoord : ∀ i : Fin n, |a i| ≤ (1 + C) * ‖∑ j : Fin n, a j • w j‖ := by
    intro i
    let τ : Fin n → ℝ := fun j ↦ if j = i then 1 else -1
    have hτ : ∀ j, |τ j| = 1 := fun j ↦ by dsimp only [τ]; split_ifs <;> norm_num
    have hsum : (∑ j : Fin n, a j • w j) + ∑ j : Fin n, (τ j * a j) • w j =
        (2 * a i) • w i := by
      rw [← Finset.sum_add_distrib, Finset.sum_eq_single i]
      · simp [τ, two_mul, add_smul]
      · intro j _ hji; simp [τ, hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have h2 : 2 * |a i| ≤ (1 + C) * ‖∑ j : Fin n, a j • w j‖ := by
      calc 2 * |a i|
          = ‖(2 * a i) • w i‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_mul,
              abs_of_pos (by norm_num : (0 : ℝ) < 2), hw_norm i, mul_one]
        _ = ‖(∑ j : Fin n, a j • w j) + ∑ j : Fin n, (τ j * a j) • w j‖ := by rw [hsum]
        _ ≤ ‖∑ j : Fin n, a j • w j‖ + ‖∑ j : Fin n, (τ j * a j) • w j‖ := norm_add_le _ _
        _ ≤ ‖∑ j : Fin n, a j • w j‖ + C * ‖∑ j : Fin n, a j • w j‖ := by
            linarith [isUnconditionalTuple_iff.mp hw_unc a τ hτ]
        _ = (1 + C) * ‖∑ j : Fin n, a j • w j‖ := by ring
    linarith [abs_nonneg (a i)]
  calc ∑ i : Fin n, |a i|
      ≤ ∑ _i : Fin n, (1 + C) * ‖∑ j : Fin n, a j • w j‖ :=
        Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = (n : ℝ) * ((1 + C) * ‖∑ j : Fin n, a j • w j‖) := by simp
    _ ≤ ((n : ℝ) + 1) * (1 + C) * ‖∑ j : Fin n, a j • w j‖ := by
        have hnonneg : 0 ≤ (1 + C) * ‖∑ j : Fin n, a j • w j‖ := by positivity
        nlinarith

private theorem exists_perturb_delta_isUnconditionalTuple (n : ℕ) {C ε : ℝ}
    (hC : 1 ≤ C) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
        (v w : Fin n → E), (∀ i, ‖w i‖ = 1) → IsUnconditionalTuple C w →
        (∀ i, ‖v i - w i‖ ≤ δ) → IsUnconditionalTuple (C + ε) v := by
  let M : ℝ := ((n : ℝ) + 1) * (1 + C)
  have hM_pos : 0 < M := by positivity
  let δ : ℝ := ε / ((1 + C + ε) * M)
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  have hδM : δ * M = ε / (1 + C + ε) := by
    dsimp only [δ]
    field_simp [hM_pos.ne', (by linarith : (1 + C + ε) ≠ 0)]
  have hcoef : C + δ * M = (C + ε) * (1 - δ * M) := by
    rw [hδM]
    field_simp [(by linarith : (1 + C + ε) ≠ 0)]
    ring
  refine ⟨δ, hδ_pos, fun v w hw_norm hw_unc hvw ↦ ?_⟩
  rw [isUnconditionalTuple_iff]
  intro a σ hσ
  have hl1 : ∑ i : Fin n, |a i| ≤ M * ‖∑ i : Fin n, a i • w i‖ :=
    sum_abs_le_of_isUnconditionalTuple hC hw_norm hw_unc a
  have hdiff (c : Fin n → ℝ) (hc : ∀ i, |c i| = |a i|) :
      ‖(∑ i : Fin n, c i • v i) - ∑ i : Fin n, c i • w i‖ ≤
        (δ * M) * ‖∑ i : Fin n, a i • w i‖ := by
    calc ‖(∑ i : Fin n, c i • v i) - ∑ i : Fin n, c i • w i‖
        = ‖∑ i : Fin n, c i • (v i - w i)‖ := by
          rw [← Finset.sum_sub_distrib]
          exact congrArg norm (Finset.sum_congr rfl fun i _ ↦ (smul_sub _ _ _).symm)
      _ ≤ ∑ i : Fin n, ‖c i • (v i - w i)‖ := norm_sum_le _ _
      _ = ∑ i : Fin n, |a i| * ‖v i - w i‖ :=
          Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs, hc i]
      _ ≤ ∑ i : Fin n, |a i| * δ :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hvw i) (abs_nonneg _)
      _ = δ * ∑ i : Fin n, |a i| := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ δ * (M * ‖∑ i : Fin n, a i • w i‖) := mul_le_mul_of_nonneg_left hl1 hδ_pos.le
      _ = (δ * M) * ‖∑ i : Fin n, a i • w i‖ := by ring
  have hdiff1 : ‖(∑ i : Fin n, a i • w i) - ∑ i : Fin n, a i • v i‖ ≤
      (δ * M) * ‖∑ i : Fin n, a i • w i‖ := by
    rw [norm_sub_rev]
    exact hdiff a fun _ ↦ rfl
  have hdiff2 : ‖(∑ i : Fin n, (σ i * a i) • v i) - ∑ i : Fin n, (σ i * a i) • w i‖ ≤
      (δ * M) * ‖∑ i : Fin n, a i • w i‖ :=
    hdiff (fun i ↦ σ i * a i) fun i ↦ by rw [abs_mul, hσ i, one_mul]
  have hlow : (1 - δ * M) * ‖∑ i : Fin n, a i • w i‖ ≤ ‖∑ i : Fin n, a i • v i‖ := by
    have htri := norm_sub_norm_le (∑ i : Fin n, a i • w i) (∑ i : Fin n, a i • v i)
    linarith
  have hup : ‖∑ i : Fin n, (σ i * a i) • v i‖ ≤ (C + δ * M) * ‖∑ i : Fin n, a i • w i‖ := by
    have htri := norm_sub_norm_le (∑ i : Fin n, (σ i * a i) • v i)
      (∑ i : Fin n, (σ i * a i) • w i)
    have hunc := isUnconditionalTuple_iff.mp hw_unc a σ hσ
    linarith
  calc ‖∑ i : Fin n, (σ i * a i) • v i‖
      ≤ (C + δ * M) * ‖∑ i : Fin n, a i • w i‖ := hup
    _ = (C + ε) * ((1 - δ * M) * ‖∑ i : Fin n, a i • w i‖) := by rw [hcoef]; ring
    _ ≤ (C + ε) * ‖∑ i : Fin n, a i • v i‖ := mul_le_mul_of_nonneg_left hlow (by linarith)

private theorem exists_branch_of_uncondGame {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set (Submodule ℝ E)} {C δ : ℝ}
    (G : (k : ℕ) → k ≤ n → (Fin (n - k) → E) → Prop)
    (hG_zero : ∀ (h0 : 0 ≤ n) (acc : Fin (n - 0) → E),
      G 0 h0 acc → IsUnconditionalTuple C (fun i : Fin n ↦ acc ⟨i.1, by omega⟩))
    (hG_succ : ∀ (k : ℕ) (hk : k + 1 ≤ n) (acc : Fin (n - (k + 1)) → E),
      G (k + 1) hk acc →
        ∃ Z ∈ S, ∀ z : Z, ‖(z : E)‖ = 1 →
          G k (by omega) (Fin.snoc (α := fun _ ↦ E) acc (z : E) ∘ Fin.cast (by omega)))
    (hinit : G n (le_refl n) (fun i : Fin (n - n) ↦ Fin.elim0 (Fin.cast (by omega) i)))
    (x : NonRootTreeSeq n → E)
    (hx_approx : ∀ (s : CountableTreeSeq n) (hs : s.1.length < n) (Z : Submodule ℝ E),
      Z ∈ S → ∃ m : ℕ, ∃ z : Z, ‖(z : E)‖ = 1 ∧
        ‖x ⟨childTreeSeq s m hs, childTreeSeq_ne_root s m hs⟩ - (z : E)‖ ≤ δ) :
    ∃ (s : CountableTreeSeq n) (hs : s.1.length = n) (w : Fin n → E),
      (∀ i, ‖w i‖ = 1) ∧ IsUnconditionalTuple C w ∧
      ∀ i : Fin n,
        ‖x ⟨truncTreeSeq s (i.1 + 1), truncTreeSeq_succ_ne_root (by omega)⟩ - w i‖ ≤ δ := by
  have hrec : ∀ (k : ℕ) (hk : k ≤ n) (s : CountableTreeSeq n) (hs : s.1.length = n - k)
      (acc : Fin (n - k) → E),
      (∀ i, ‖acc i‖ = 1) →
      (∀ i : Fin (n - k),
        ‖x ⟨truncTreeSeq s (i.1 + 1), truncTreeSeq_succ_ne_root (by omega)⟩ - acc i‖ ≤ δ) →
      G k hk acc →
      ∃ (t : CountableTreeSeq n) (ht : t.1.length = n) (w : Fin n → E),
        (∀ i, ‖w i‖ = 1) ∧ IsUnconditionalTuple C w ∧
        ∀ i : Fin n,
          ‖x ⟨truncTreeSeq t (i.1 + 1), truncTreeSeq_succ_ne_root (by omega)⟩ - w i‖ ≤ δ := by
    intro k
    induction k with
    | zero =>
      intro hk s hs acc hacc_norm hclose hG
      exact ⟨s, by omega, fun i : Fin n ↦ acc ⟨i.1, by omega⟩,
        fun i ↦ hacc_norm ⟨i.1, by omega⟩, hG_zero hk acc hG,
        fun i ↦ hclose ⟨i.1, by omega⟩⟩
    | succ k ih =>
      intro hk s hs acc hacc_norm hclose hG
      obtain ⟨Z, hZ, hZ_next⟩ := hG_succ k hk acc hG
      have hslt : s.1.length < n := by omega
      obtain ⟨M, z, hz_norm, hz_dist⟩ := hx_approx s hslt Z hZ
      refine ih (by omega) (childTreeSeq s M hslt) (by simp; omega)
        (Fin.snoc (α := fun _ ↦ E) acc (z : E) ∘ Fin.cast (by omega))
        (fun i ↦ by
          dsimp only [Function.comp_apply]
          exact Fin.lastCases (by simpa using hz_norm) (fun j ↦ by simpa using hacc_norm j)
            (Fin.cast (by omega : n - k = n - (k + 1) + 1) i))
        (close_child_snoc hk hs hclose hz_dist) (hZ_next z hz_norm)
  exact hrec n (le_refl n) (rootTreeSeq n) (by simp)
    (fun i : Fin (n - n) ↦ Fin.elim0 (Fin.cast (by omega) i))
    (fun i ↦ Fin.elim0 (Fin.cast (by omega) i))
    (fun i ↦ Fin.elim0 (Fin.cast (by omega) i)) hinit

private theorem exists_fullSubtreeEmb_uncond_aux {n : ℕ} {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {C : ℝ}
    (x : NonRootTreeSeq n → E)
    (hbranch : ∀ (T : Set (CountableTreeSeq n)) (_hT : IsFullSubtree T) (φ : FullSubtreeEmb n T),
      ∃ (s : CountableTreeSeq n) (hs : s.1.length = n),
        IsUnconditionalTuple C
          (fun i : Fin n ↦ pullbackUnrootedTree φ x
            ⟨truncTreeSeq s (i.1 + 1), truncTreeSeq_succ_ne_root (by omega)⟩)) :
    ∃ (T : Set (CountableTreeSeq n)) (_hT : IsFullSubtree T) (φ : FullSubtreeEmb n T),
      ∀ (s : CountableTreeSeq n) (hs : s.1.length = n),
        IsUnconditionalTuple C
          (fun i : Fin n ↦ x ⟨truncTreeSeq (φ.toFun s) (i.1 + 1),
            truncTreeSeq_succ_ne_root (by rw [φ.length_eq]; omega)⟩) := by
  classical
  let c : {s : CountableTreeSeq n // s.1.length = n} → Bool := fun s ↦
    decide (IsUnconditionalTuple C
      (fun i : Fin n ↦ x ⟨truncTreeSeq s.1 (i.1 + 1),
        truncTreeSeq_succ_ne_root (by have := s.2; omega)⟩))
  obtain ⟨T, hT, φ, b, hmono⟩ := exists_fullSubtreeEmb_monochromatic c
  obtain ⟨s₀, hs₀, hunc₀⟩ := hbranch T hT φ
  have hunc₀' : IsUnconditionalTuple C
      (fun i : Fin n ↦ x ⟨truncTreeSeq (φ.toFun s₀) (i.1 + 1),
        truncTreeSeq_succ_ne_root (by rw [φ.length_eq]; omega)⟩) := by
    convert hunc₀ using 1
    funext i
    exact (pullbackUnrootedTree_branch φ x s₀ hs₀ i).symm
  have hb : b = true := by
    rw [← hmono s₀ hs₀]
    simpa only [c, decide_eq_true_eq] using hunc₀'
  refine ⟨T, hT, φ, fun s hs ↦ ?_⟩
  have hcs : c ⟨φ.toFun s, by rw [φ.length_eq]; exact hs⟩ = true := by rw [hmono s hs, hb]
  simpa only [c, decide_eq_true_eq] using hcs

private theorem exists_tree_no_uncond_of_not_game {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set (Submodule ℝ E)} {C : ℝ}
    (G : (k : ℕ) → k ≤ n → (Fin (n - k) → E) → Prop)
    (hG_zero : ∀ (h0 : 0 ≤ n) (acc : Fin (n - 0) → E),
      IsUnconditionalTuple C (fun i : Fin n ↦ acc ⟨i.1, by omega⟩) → G 0 h0 acc)
    (hG_succ : ∀ (k : ℕ) (hk : k + 1 ≤ n) (acc : Fin (n - (k + 1)) → E),
      G (k + 1) hk acc ↔
        ∃ Z ∈ S, ∀ z : Z, ‖(z : E)‖ = 1 →
          G k (by omega) (Fin.snoc (α := fun _ ↦ E) acc (z : E) ∘ Fin.cast (by omega)))
    (Z : ℕ → Submodule ℝ E) (hZ : ∀ k, Z k ∈ S)
    (hnot : ¬ G n (le_refl n) (fun i : Fin (n - n) ↦ Fin.elim0 (Fin.cast (by omega) i))) :
    ∃ x : NonRootTreeSeq n → E,
      (∀ s, ‖x s‖ = 1) ∧
      (∀ (t : CountableTreeSeq n) (ht : t.1.length < n) (k : ℕ),
        x ⟨childTreeSeq t k ht, childTreeSeq_ne_root t k ht⟩ ∈ Z k) ∧
      (∀ (s : CountableTreeSeq n) (hs : s.1.length = n),
        ¬ IsUnconditionalTuple C (fun i : Fin n ↦
          x ⟨truncTreeSeq s (i.1 + 1), truncTreeSeq_succ_ne_root (by omega)⟩)) := by
  have hstep : ∀ (k : ℕ) (hk : k + 1 ≤ n) (acc : Fin (n - (k + 1)) → E),
      ¬ G (k + 1) hk acc → ∀ W ∈ S, ∃ x : W, ‖(x : E)‖ = 1 ∧
        ¬ G k (by omega) (Fin.snoc (α := fun _ ↦ E) acc (x : E) ∘ Fin.cast (by omega)) := by
    intro k hk acc hG W hW
    rw [hG_succ k hk acc] at hG
    push Not at hG
    exact hG W hW
  obtain ⟨x, hx_norm, hx_mem, hx_end⟩ :=
    exists_tree_from_game (fun k hk acc ↦ ¬ G k hk acc) hstep Z hZ hnot
  exact ⟨x, hx_norm, hx_mem, fun s hs hunc ↦ hx_end s hs (hG_zero (Nat.zero_le n) _ hunc)⟩

/-- **Lemma 1.5 (Ramsey full subtree, weak$^*$)**: if `StrongDual ℝ X` has the `C`-weak$^*$
unconditional finite tree property, then every weak$^*$-null normalized unrooted tree of height
`n ≥ 1` admits a full subtree embedding whose branches are all `C`-unconditional. -/
theorem exists_fullSubtreeEmb_uncond_weakStar {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {C : ℝ} (hFTP : HasWeakStarUncondFiniteTreePropertyWith X C)
    {n : ℕ} (hn : 1 ≤ n) {xStar : NonRootTreeSeq n → StrongDual ℝ X}
    (hx_null : IsWeakStarNullUnrootedTree xStar) (hx_norm : ∀ s, ‖xStar s‖ = 1) :
    ∃ (T : Set (CountableTreeSeq n)) (_hT : IsFullSubtree T) (φ : FullSubtreeEmb n T),
      ∀ (s : CountableTreeSeq n) (hs : s.1.length = n),
        IsUnconditionalTuple C
          (fun i : Fin n ↦ xStar ⟨truncTreeSeq (φ.toFun s) (i.1 + 1),
            truncTreeSeq_succ_ne_root (by rw [φ.length_eq]; omega)⟩) :=
  exists_fullSubtreeEmb_uncond_aux xStar fun _T _hT φ ↦
    (hasWeakStarUncondFiniteTreePropertyWith_iff.mp hFTP).2 n hn (pullbackUnrootedTree φ xStar)
      (φ.isWeakStarNullUnrootedTree_comp hx_null) (fun _ ↦ hx_norm _)

/-- **Lemma 1.5 (quantitative direction 1, weak$^*$)**: for separable `X`, the `C`-weak$^*$
unconditional finite tree property implies a `C`-weak$^*$ unconditional asymptotic structure
(contrapositively: failure of `C`-weak$^*$ unconditional asymptotic structure yields a weak$^*$-null
normalized unrooted tree with no `C`-unconditional branch). -/
theorem hasWeakStarUncondAsymptoticStructureWith_of_finiteTreePropertyWith {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [SeparableSpace X] {C : ℝ}
    (hFTP : HasWeakStarUncondFiniteTreePropertyWith X C) :
    HasWeakStarUncondAsymptoticStructureWith X C := by
  rw [hasWeakStarUncondAsymptoticStructureWith_iff]
  refine ⟨(hasWeakStarUncondFiniteTreePropertyWith_iff.mp hFTP).1, fun n hn ↦ ?_⟩
  by_contra hnot
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq X
  let Z : ℕ → Submodule ℝ (StrongDual ℝ X) :=
    fun k ↦ AsymptoticConvexity.weakStarKerInterSubspace ℝ X (fun i : Fin k ↦ d i)
  have hZ : ∀ k, Z k ∈ AsymptoticConvexity.weakStarCofSubspaces ℝ X :=
    fun k ↦ AsymptoticConvexity.weakStarKerInterSubspace_mem_weakStarCofSubspaces ℝ X _
  obtain ⟨xStar, hx_norm, hx_mem, hx_end⟩ := exists_tree_no_uncond_of_not_game
    (WeakStarUncondGame (X := X) C) (fun h0 acc ↦ (weakStarUncondGame_zero h0 acc).mpr)
    (fun k hk acc ↦ weakStarUncondGame_succ hk acc) Z hZ hnot
  have hx_null : IsWeakStarNullUnrootedTree xStar := by
    rw [isWeakStarNullUnrootedTree_iff]
    intro t ht y
    exact tendsto_weakStar_zero_of_mem_kerInter_dense hd (fun _ ↦ (hx_norm _).le)
      (fun k ↦ hx_mem t ht k) y
  obtain ⟨s, hs, hunc⟩ :=
    (hasWeakStarUncondFiniteTreePropertyWith_iff.mp hFTP).2 n hn xStar hx_null hx_norm
  exact hx_end s hs hunc

/-- **Lemma 1.5 (quantitative direction 2, weak$^*$, no separability needed)**: if `StrongDual ℝ X`
has a `C`-weak$^*$ unconditional asymptotic structure, then for every `ε > 0`, it has the
`(C + ε)`-weak$^*$ unconditional finite tree property. -/
theorem hasWeakStarUncondFiniteTreePropertyWith_of_asymptoticStructureWith {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {C ε : ℝ}
    (hUAS : HasWeakStarUncondAsymptoticStructureWith X C) (hε : 0 < ε) :
    HasWeakStarUncondFiniteTreePropertyWith X (C + ε) := by
  obtain ⟨hC, hgame⟩ := hasWeakStarUncondAsymptoticStructureWith_iff.mp hUAS
  rw [hasWeakStarUncondFiniteTreePropertyWith_iff]
  refine ⟨by linarith, fun n hn xStar hx_null hx_norm ↦ ?_⟩
  obtain ⟨δ, hδ, hδ_spec⟩ := exists_perturb_delta_isUnconditionalTuple n hC hε
  obtain ⟨s, hs, w, hw_norm, hw_unc, hclose⟩ := exists_branch_of_uncondGame
    (WeakStarUncondGame (X := X) C) (fun h0 acc h ↦ (weakStarUncondGame_zero h0 acc).mp h)
    (fun k hk acc h ↦ (weakStarUncondGame_succ hk acc).mp h) (hgame n hn) xStar
    (fun t ht Z hZ ↦ by
      have hev := weakStarNull_eventually_close_sphere
        (zStar := fun m ↦ xStar ⟨childTreeSeq t m ht, childTreeSeq_ne_root t m ht⟩)
        (isWeakStarNullUnrootedTree_iff.mp hx_null t ht) (fun _ ↦ hx_norm _) hZ hδ
      obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
      obtain ⟨z, hz_n, hz_d⟩ := hM M le_rfl
      exact ⟨M, z, hz_n, le_of_lt hz_d⟩)
  exact ⟨s, hs, hδ_spec _ w hw_norm hw_unc hclose⟩

/-- **Lemma 1.5 (weak$^*$ equivalence)**: for separable `X`, `StrongDual ℝ X` has a weak$^*$
unconditional asymptotic structure iff it has the weak$^*$ unconditional finite tree property. -/
theorem hasWeakStarUncondAsymptoticStructure_iff_finiteTreeProperty {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [SeparableSpace X] :
    HasWeakStarUncondAsymptoticStructure X ↔ HasWeakStarUncondFiniteTreeProperty X := by
  rw [hasWeakStarUncondAsymptoticStructure_iff, hasWeakStarUncondFiniteTreeProperty_iff]
  exact ⟨fun ⟨C, hC⟩ ↦
      ⟨C + 1, hasWeakStarUncondFiniteTreePropertyWith_of_asymptoticStructureWith hC one_pos⟩,
    fun ⟨C, hC⟩ ↦ ⟨C, hasWeakStarUncondAsymptoticStructureWith_of_finiteTreePropertyWith hC⟩⟩

/-- **Lemma 1.5 (Ramsey full subtree, weak)**: if `X` has the `C`-unconditional finite tree
property, then every weakly null normalized unrooted tree of height `n ≥ 1` in `X` admits a full
subtree embedding whose branches are all `C`-unconditional. -/
theorem exists_fullSubtreeEmb_uncond_weak {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {C : ℝ} (hFTP : HasWeakUncondFiniteTreePropertyWith X C)
    {n : ℕ} (hn : 1 ≤ n) {x : NonRootTreeSeq n → X}
    (hx_null : IsWeakNullUnrootedTree x) (hx_norm : ∀ s, ‖x s‖ = 1) :
    ∃ (T : Set (CountableTreeSeq n)) (_hT : IsFullSubtree T) (φ : FullSubtreeEmb n T),
      ∀ (s : CountableTreeSeq n) (hs : s.1.length = n),
        IsUnconditionalTuple C
          (fun i : Fin n ↦ x ⟨truncTreeSeq (φ.toFun s) (i.1 + 1),
            truncTreeSeq_succ_ne_root (by rw [φ.length_eq]; omega)⟩) :=
  exists_fullSubtreeEmb_uncond_aux x fun _T _hT φ ↦
    (hasWeakUncondFiniteTreePropertyWith_iff.mp hFTP).2 n hn (pullbackUnrootedTree φ x)
      (φ.isWeakNullUnrootedTree_comp hx_null) (fun _ ↦ hx_norm _)

/-- **Lemma 1.5 (quantitative direction 1, weak)**: for `X` with separable dual, the
`C`-unconditional finite tree property implies a `C`-unconditional asymptotic structure. -/
theorem hasWeakUncondAsymptoticStructureWith_of_finiteTreePropertyWith {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [SeparableSpace (StrongDual ℝ X)] {C : ℝ}
    (hFTP : HasWeakUncondFiniteTreePropertyWith X C) :
    HasWeakUncondAsymptoticStructureWith X C := by
  rw [hasWeakUncondAsymptoticStructureWith_iff]
  refine ⟨(hasWeakUncondFiniteTreePropertyWith_iff.mp hFTP).1, fun n hn ↦ ?_⟩
  by_contra hnot
  obtain ⟨f, hf⟩ := TopologicalSpace.exists_dense_seq (StrongDual ℝ X)
  let Y : ℕ → Submodule ℝ X :=
    fun k ↦ AsymptoticConvexity.kerInterSubspace ℝ X (fun i : Fin k ↦ f i)
  have hY : ∀ k, Y k ∈ AsymptoticConvexity.cofSubspaces ℝ X :=
    fun k ↦ AsymptoticConvexity.kerInterSubspace_mem_cofSubspaces ℝ X _
  obtain ⟨x, hx_norm, hx_mem, hx_end⟩ := exists_tree_no_uncond_of_not_game
    (WeakUncondGame (X := X) C) (fun h0 acc ↦ (weakUncondGame_zero h0 acc).mpr)
    (fun k hk acc ↦ weakUncondGame_succ hk acc) Y hY hnot
  have hx_null : IsWeakNullUnrootedTree x := by
    rw [isWeakNullUnrootedTree_iff]
    intro t ht g
    exact tendsto_weak_zero_of_mem_kerInter_dense hf (fun _ ↦ (hx_norm _).le)
      (fun k ↦ hx_mem t ht k) g
  obtain ⟨s, hs, hunc⟩ :=
    (hasWeakUncondFiniteTreePropertyWith_iff.mp hFTP).2 n hn x hx_null hx_norm
  exact hx_end s hs hunc

/-- **Lemma 1.5 (quantitative direction 2, weak, no separability needed)**: if `X` has a
`C`-unconditional asymptotic structure, then for every `ε > 0`, `X` has the `(C + ε)`-unconditional
finite tree property. -/
theorem hasWeakUncondFiniteTreePropertyWith_of_asymptoticStructureWith {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {C ε : ℝ}
    (hUAS : HasWeakUncondAsymptoticStructureWith X C) (hε : 0 < ε) :
    HasWeakUncondFiniteTreePropertyWith X (C + ε) := by
  obtain ⟨hC, hgame⟩ := hasWeakUncondAsymptoticStructureWith_iff.mp hUAS
  rw [hasWeakUncondFiniteTreePropertyWith_iff]
  refine ⟨by linarith, fun n hn x hx_null hx_norm ↦ ?_⟩
  obtain ⟨δ, hδ, hδ_spec⟩ := exists_perturb_delta_isUnconditionalTuple n hC hε
  obtain ⟨s, hs, w, hw_norm, hw_unc, hclose⟩ := exists_branch_of_uncondGame
    (WeakUncondGame (X := X) C) (fun h0 acc h ↦ (weakUncondGame_zero h0 acc).mp h)
    (fun k hk acc h ↦ (weakUncondGame_succ hk acc).mp h) (hgame n hn) x
    (fun t ht Y hY ↦ by
      have hev := weakNull_eventually_close_sphere
        (z := fun m ↦ x ⟨childTreeSeq t m ht, childTreeSeq_ne_root t m ht⟩)
        (isWeakNullUnrootedTree_iff.mp hx_null t ht) (fun _ ↦ hx_norm _) hY hδ
      obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
      obtain ⟨y, hy_n, hy_d⟩ := hM M le_rfl
      exact ⟨M, y, hy_n, le_of_lt hy_d⟩)
  exact ⟨s, hs, hδ_spec _ w hw_norm hw_unc hclose⟩

/-- **Lemma 1.5 (weak equivalence)**: for `X` with separable dual, `X` has an unconditional
asymptotic structure iff it has the unconditional finite tree property. -/
theorem hasWeakUncondAsymptoticStructure_iff_finiteTreeProperty {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [SeparableSpace (StrongDual ℝ X)] :
    HasWeakUncondAsymptoticStructure X ↔ HasWeakUncondFiniteTreeProperty X := by
  rw [hasWeakUncondAsymptoticStructure_iff, hasWeakUncondFiniteTreeProperty_iff]
  exact ⟨fun ⟨C, hC⟩ ↦
      ⟨C + 1, hasWeakUncondFiniteTreePropertyWith_of_asymptoticStructureWith hC one_pos⟩,
    fun ⟨C, hC⟩ ↦ ⟨C, hasWeakUncondAsymptoticStructureWith_of_finiteTreePropertyWith hC⟩⟩

end Lemma15

end Papers.arxiv_2104_10494

end
