module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bandyapadhyay, Anil Maheshwari,
   Michiel Smid, "Exact and Approximation Algorithms for Many-To-Many Point Matching in the
   Plane", arXiv:2109.07524, https://arxiv.org/abs/2109.07524. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_07524.MatchDSBase
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hungarian Search Heap Hierarchy and Construction (`arXiv:2109.07524`, Section 6.2)

Defines the multi-level heap data structure `HSHeaps` for dynamic bichromatic closest pairs in
Hungarian search (`main.tex:801-824`) on any `BicliqueInstance nS nT` using verified balanced BSTs
(`Cslib.DataStructure.AVLTree`), proves **Observation** (`main.tex:810-812`) on construction space
and time, and proves the bi-clique batch update specifications (`insertRIntoCliques_spec`,
`eraseBFromCliques_spec`).

## Main definitions

* `HSHeaps`, `HSHeaps.init`, `hsBuildSpace`, `hsBuildVisits`, `HSHeapsInv`.
* `HSHeaps.addLeft`, `HSHeaps.removeRight`, `HSHeaps.updateClosestPair`, `HSHeaps.queryMin`.

## Main results

* `hungarianSearchDS_build_space_and_time` (**Observation**, `main.tex:810-812`):
  space `≤ 2 * inst.coverSize + 2 * (nS + nT)` and build visits `O((n + coverSize) log n)`.
* `HSHeapsInv.card_bounds`, `insertRIntoCliques_spec`, `eraseBFromCliques_spec`.
-/

public section

namespace Papers.arxiv_2109_07524

open Cslib.DataStructure

section HeapKeysAndSync

variable {nS nT : ℕ}

/-- Key for `u ∈ R₀` inside max-heap `H_k^r`: `(-σ_R(u), u + 1)`. -/
def hsKeyR0 (σR : LeftV nS nT → ℤ) (u : Fin nS) : MatchKey :=
  toLex (-σR (Sum.inl u), u.val + 1)

/-- Key for `v ∈ B₀` inside max-heap `H_k^b`: `(-σ_B(v), v + 1)`. -/
def hsKeyB0 (σB : RightV nS nT → ℤ) (v : Fin nT) : MatchKey :=
  toLex (-σB (Sum.inl v), v.val + 1)

/-- Key for `v ∈ R₁` inside max-heap `H_1^r`: `(-σ_R(v̂), v + 1)`. -/
def hsKeyR1 (σR : LeftV nS nT → ℤ) (v : Fin nT) : MatchKey :=
  toLex (-σR (Sum.inr v), v.val + 1)

/-- Key for `u ∈ B₁` inside max-heap `H_1^b`: `(-σ_B(û), u + 1)`. -/
def hsKeyB1 (σB : RightV nS nT → ℤ) (u : Fin nS) : MatchKey :=
  toLex (-σB (Sum.inr u), u.val + 1)

/-- Key for an `E₂` crossing edge `(u, û)` inside `H_{23}`: even tag `2 * u`. -/
def hsKeyE2 (inst : BicliqueInstance nS nT) (σR : LeftV nS nT → ℤ) (σB : RightV nS nT → ℤ)
    (u : Fin nS) : MatchKey :=
  toLex ((inst.wE2 u : ℤ) - σR (Sum.inl u) - σB (Sum.inr u), 2 * u.val)

/-- Key for an `E₃` crossing edge `(v̂, v)` inside `H_{23}`: odd tag `2 * v + 1`. -/
def hsKeyE3 (inst : BicliqueInstance nS nT) (σR : LeftV nS nT → ℤ) (σB : RightV nS nT → ℤ)
    (v : Fin nT) : MatchKey :=
  toLex ((inst.wE3 v : ℤ) - σR (Sum.inr v) - σB (Sum.inl v), 2 * v.val + 1)

@[simp] theorem hsKeyR0_fst (σR : LeftV nS nT → ℤ) (u : Fin nS) :
    (ofLex (hsKeyR0 σR u)).1 = -σR (Sum.inl u) := by rfl
@[simp] theorem hsKeyR0_snd (σR : LeftV nS nT → ℤ) (u : Fin nS) :
    (ofLex (hsKeyR0 σR u)).2 = u.val + 1 := by rfl
@[simp] theorem hsKeyB0_fst (σB : RightV nS nT → ℤ) (v : Fin nT) :
    (ofLex (hsKeyB0 σB v)).1 = -σB (Sum.inl v) := by rfl
@[simp] theorem hsKeyB0_snd (σB : RightV nS nT → ℤ) (v : Fin nT) :
    (ofLex (hsKeyB0 σB v)).2 = v.val + 1 := by rfl
@[simp] theorem hsKeyR1_fst (σR : LeftV nS nT → ℤ) (v : Fin nT) :
    (ofLex (hsKeyR1 σR v)).1 = -σR (Sum.inr v) := by rfl
@[simp] theorem hsKeyR1_snd (σR : LeftV nS nT → ℤ) (v : Fin nT) :
    (ofLex (hsKeyR1 σR v)).2 = v.val + 1 := by rfl
@[simp] theorem hsKeyB1_fst (σB : RightV nS nT → ℤ) (u : Fin nS) :
    (ofLex (hsKeyB1 σB u)).1 = -σB (Sum.inr u) := by rfl
@[simp] theorem hsKeyB1_snd (σB : RightV nS nT → ℤ) (u : Fin nS) :
    (ofLex (hsKeyB1 σB u)).2 = u.val + 1 := by rfl
@[simp] theorem hsKeyE2_fst (inst : BicliqueInstance nS nT) (σR : LeftV nS nT → ℤ)
    (σB : RightV nS nT → ℤ) (u : Fin nS) :
    (ofLex (hsKeyE2 inst σR σB u)).1 =
      (inst.wE2 u : ℤ) - σR (Sum.inl u) - σB (Sum.inr u) := by rfl
@[simp] theorem hsKeyE2_snd (inst : BicliqueInstance nS nT) (σR : LeftV nS nT → ℤ)
    (σB : RightV nS nT → ℤ) (u : Fin nS) :
    (ofLex (hsKeyE2 inst σR σB u)).2 = 2 * u.val := by rfl
@[simp] theorem hsKeyE3_fst (inst : BicliqueInstance nS nT) (σR : LeftV nS nT → ℤ)
    (σB : RightV nS nT → ℤ) (v : Fin nT) :
    (ofLex (hsKeyE3 inst σR σB v)).1 =
      (inst.wE3 v : ℤ) - σR (Sum.inr v) - σB (Sum.inl v) := by rfl
@[simp] theorem hsKeyE3_snd (inst : BicliqueInstance nS nT) (σR : LeftV nS nT → ℤ)
    (σB : RightV nS nT → ℤ) (v : Fin nT) :
    (ofLex (hsKeyE3 inst σR σB v)).2 = 2 * v.val + 1 := by rfl

theorem hsKeyR0_congr {σ₁ σ₂ : LeftV nS nT → ℤ} {u : Fin nS}
    (h : σ₁ (Sum.inl u) = σ₂ (Sum.inl u)) : hsKeyR0 σ₁ u = hsKeyR0 σ₂ u := by
  simp [hsKeyR0, h]

theorem hsKeyR1_congr {σ₁ σ₂ : LeftV nS nT → ℤ} {v : Fin nT}
    (h : σ₁ (Sum.inr v) = σ₂ (Sum.inr v)) : hsKeyR1 σ₁ v = hsKeyR1 σ₂ v := by
  simp [hsKeyR1, h]

theorem hsKeyE2_congr {inst : BicliqueInstance nS nT} {σ₁ σ₂ : LeftV nS nT → ℤ}
    {σB : RightV nS nT → ℤ} {u : Fin nS}
    (h : σ₁ (Sum.inl u) = σ₂ (Sum.inl u)) : hsKeyE2 inst σ₁ σB u = hsKeyE2 inst σ₂ σB u := by
  simp [hsKeyE2, h]

theorem hsKeyE3_congr {inst : BicliqueInstance nS nT} {σ₁ σ₂ : LeftV nS nT → ℤ}
    {σB : RightV nS nT → ℤ} {v : Fin nT}
    (h : σ₁ (Sum.inr v) = σ₂ (Sum.inr v)) : hsKeyE3 inst σ₁ σB v = hsKeyE3 inst σ₂ σB v := by
  simp [hsKeyE3, h]

theorem hsKeyR0_inj (σR : LeftV nS nT → ℤ) : Function.Injective (hsKeyR0 σR) := fun _ _ h =>
  Fin.ext (by have h2 := congrArg (fun x => (ofLex x).2) h; simp only [hsKeyR0_snd] at h2; omega)

theorem hsKeyB0_inj (σB : RightV nS nT → ℤ) : Function.Injective (hsKeyB0 σB) := fun _ _ h =>
  Fin.ext (by have h2 := congrArg (fun x => (ofLex x).2) h; simp only [hsKeyB0_snd] at h2; omega)

theorem hsKeyR1_inj (σR : LeftV nS nT → ℤ) : Function.Injective (hsKeyR1 σR) := fun _ _ h =>
  Fin.ext (by have h2 := congrArg (fun x => (ofLex x).2) h; simp only [hsKeyR1_snd] at h2; omega)

theorem hsKeyB1_inj (σB : RightV nS nT → ℤ) : Function.Injective (hsKeyB1 σB) := fun _ _ h =>
  Fin.ext (by have h2 := congrArg (fun x => (ofLex x).2) h; simp only [hsKeyB1_snd] at h2; omega)

theorem hsKeyE2_inj (inst : BicliqueInstance nS nT) (σR : LeftV nS nT → ℤ)
    (σB : RightV nS nT → ℤ) : Function.Injective (hsKeyE2 inst σR σB) := fun u₁ u₂ h =>
  Fin.ext (by
    have h2 := congrArg (fun x => (ofLex x).2)
      (h : hsKeyE2 inst σR σB u₁ = hsKeyE2 inst σR σB u₂)
    simp only [hsKeyE2_snd] at h2
    omega)

theorem hsKeyE3_inj (inst : BicliqueInstance nS nT) (σR : LeftV nS nT → ℤ)
    (σB : RightV nS nT → ℤ) : Function.Injective (hsKeyE3 inst σR σB) := fun v₁ v₂ h =>
  Fin.ext (by
    have h2 := congrArg (fun x => (ofLex x).2)
      (h : hsKeyE3 inst σR σB v₁ = hsKeyE3 inst σR σB v₂)
    simp only [hsKeyE3_snd] at h2
    omega)

theorem hsKeyE2_ne_hsKeyE3 (inst : BicliqueInstance nS nT) (σR : LeftV nS nT → ℤ)
    (σB : RightV nS nT → ℤ) (u : Fin nS) (v : Fin nT) :
    hsKeyE2 inst σR σB u ≠ hsKeyE3 inst σR σB v := fun h => by
  have h2 := congrArg (fun x => (ofLex x).2)
    (h : hsKeyE2 inst σR σB u = hsKeyE3 inst σR σB v)
  simp only [hsKeyE2_snd, hsKeyE3_snd] at h2
  omega

/-- Value of a paired two-heap component (`E₁` or bi-clique `k`): `w + min(hR) + min(hB)` when
both heaps are nonempty, `none` otherwise. -/
def pairCompVal (w : ℕ) (hR hB : AVLTree MatchKey) : Option ℤ :=
  match AVLTree.minimum hR, AVLTree.minimum hB with
  | some r, some b => some ((w : ℤ) + (ofLex r).1 + (ofLex b).1)
  | _, _ => none

theorem pairCompVal_eq (w : ℕ) (hR hB : AVLTree MatchKey) :
    pairCompVal w hR hB =
      match AVLTree.minimum hR, AVLTree.minimum hB with
      | some r, some b => some ((w : ℤ) + (ofLex r).1 + (ofLex b).1)
      | _, _ => none := by
  rfl

/-- Value of the `E₂ ∪ E₃` component: `min(h23)` when nonempty, `none` otherwise. -/
def e23CompVal (h23 : AVLTree MatchKey) : Option ℤ :=
  (AVLTree.minimum h23).map fun x => (ofLex x).1

theorem e23CompVal_eq (h23 : AVLTree MatchKey) :
    e23CompVal h23 = (AVLTree.minimum h23).map fun x => (ofLex x).1 := by
  rfl

/-- Update the global min-heap `hGlobal` for a single component `tag` from `cachedTag tag` to
`newVal`, returning the updated `(hGlobal', cachedTag', visits)`. -/
def syncGlobalTag (hGlobal : AVLTree MatchKey) (cachedTag : ℕ → Option ℤ)
    (tag : ℕ) (newVal : Option ℤ) : AVLTree MatchKey × (ℕ → Option ℤ) × ℕ :=
  let g1 := match cachedTag tag with
    | none => hGlobal
    | some oldP => AVLTree.erase (toLex (oldP, tag)) hGlobal
  let v1 := match cachedTag tag with
    | none => 0
    | some oldP => AVLTree.eraseVisits (toLex (oldP, tag)) hGlobal + 1
  let g2 := match newVal with
    | none => g1
    | some newP => AVLTree.insert (toLex (newP, tag)) g1
  let v2 := match newVal with
    | none => 0
    | some newP => AVLTree.searchVisits (toLex (newP, tag)) g1 + 1
  (g2, Function.update cachedTag tag newVal, v1 + v2)

@[simp]
theorem syncGlobalTag_cachedTag (hGlobal : AVLTree MatchKey) (cachedTag : ℕ → Option ℤ)
    (tag : ℕ) (newVal : Option ℤ) :
    (syncGlobalTag hGlobal cachedTag tag newVal).2.1 = Function.update cachedTag tag newVal := by
  rfl

theorem syncGlobalTag_spec {hGlobal : AVLTree MatchKey} {cachedTag : ℕ → Option ℤ}
    (hvalid : hGlobal.Valid)
    (hspec : ∀ x : MatchKey, x ∈ hGlobal.elements ↔ cachedTag (ofLex x).2 = some (ofLex x).1)
    (tag : ℕ) (newVal : Option ℤ) :
    let res := syncGlobalTag hGlobal cachedTag tag newVal
    res.1.Valid ∧
      (∀ x : MatchKey, x ∈ res.1.elements ↔ res.2.1 (ofLex x).2 = some (ofLex x).1) ∧
      res.2.2 ≤ 2 * (2 * Nat.log 2 (hGlobal.elements.card + 1) + 1) := by
  intro res
  set g1 := match cachedTag tag with
    | none => hGlobal
    | some oldP => AVLTree.erase (toLex (oldP, tag)) hGlobal
  set v1 := match cachedTag tag with
    | none => 0
    | some oldP => AVLTree.eraseVisits (toLex (oldP, tag)) hGlobal + 1
  have hg1_valid : g1.Valid := by
    cases h : cachedTag tag <;> simp only [g1, h]
    · exact hvalid
    · exact AVLTree.valid_erase hvalid _
  have hg1_card : g1.elements.card ≤ hGlobal.elements.card := by
    cases h : cachedTag tag <;> simp only [g1, h]
    · exact le_rfl
    · rw [AVLTree.elements_erase hvalid.ordered]; exact Finset.card_erase_le
  have hg1_spec : ∀ x : MatchKey, x ∈ g1.elements ↔
      (ofLex x).2 ≠ tag ∧ cachedTag (ofLex x).2 = some (ofLex x).1 := by
    intro x
    cases h : cachedTag tag with
    | none =>
      simp only [g1, h, hspec]
      refine ⟨fun hx => ⟨fun ht => (by rw [ht, h] at hx; cases hx), hx⟩, fun hx => hx.2⟩
    | some oldP =>
      simp only [g1, h, AVLTree.elements_erase hvalid.ordered, Finset.mem_erase, hspec]
      constructor
      · rintro ⟨hne, hx⟩
        refine ⟨fun ht => hne ?_, hx⟩
        apply ofLex.injective
        ext
        · rw [ht, h] at hx; simpa using (Option.some.inj hx).symm
        · simpa using ht
      · rintro ⟨hne, hx⟩
        exact ⟨fun heq => hne (by simpa using congrArg (fun z => (ofLex z).2) heq), hx⟩
  have hv1_le : v1 ≤ 2 * Nat.log 2 (hGlobal.elements.card + 1) + 1 := by
    cases h : cachedTag tag with
    | none => simp only [v1, h]; exact Nat.zero_le _
    | some oldP =>
      simp only [v1, h]
      have h1 := AVLTree.eraseVisits_le_cachedHeight hvalid.heightConsistent (toLex (oldP, tag))
      have h2 := hvalid.cachedHeight_le_two_mul_log
      exact Nat.add_le_add_right (h1.trans h2) 1
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [res, syncGlobalTag]
    cases newVal with
    | none => exact hg1_valid
    | some newP => exact AVLTree.valid_insert hg1_valid _
  · intro x
    dsimp only [res, syncGlobalTag]
    cases newVal with
    | none =>
      dsimp only
      rw [hg1_spec]
      by_cases ht : (ofLex x).2 = tag
      · simp [ht]
      · simp [ht]
    | some newP =>
      dsimp only
      rw [AVLTree.elements_insert, Finset.mem_insert, hg1_spec]
      by_cases ht : (ofLex x).2 = tag
      · simp only [ht, Function.update_self, ne_eq, not_true_eq_false, false_and, or_false]
        constructor
        · intro heq
          have h1 := congrArg (fun z => (ofLex z).1) heq
          simpa using h1.symm
        · intro h1
          apply ofLex.injective
          ext
          · simpa using (Option.some.inj h1).symm
          · simpa using ht
      · simp only [Function.update_of_ne ht, ne_eq, ht, not_false_eq_true, true_and]
        refine ⟨fun h => h.resolve_left fun heq =>
          ht (by simpa using congrArg (fun z => (ofLex z).2) heq), Or.inr⟩
  · cases hnew : newVal with
    | none =>
      have hsum : res.2.2 = v1 + 0 := by simp [res, syncGlobalTag, hnew, v1]
      omega
    | some newP =>
      have hsum : res.2.2 = v1 + (AVLTree.searchVisits (toLex (newP, tag)) g1 + 1) := by
        simp [res, syncGlobalTag, hnew, v1, g1]
      have h1 := AVLTree.searchVisits_le_cachedHeight hg1_valid.heightConsistent
        (toLex (newP, tag))
      have h2 := hg1_valid.cachedHeight_le_two_mul_log
      have h3 : Nat.log 2 (g1.elements.card + 1) ≤ Nat.log 2 (hGlobal.elements.card + 1) :=
        Nat.log_mono_right (by omega)
      omega

/-- Global logarithmic tree-height upper bound `H_glob = 2 ⌊log₂(coverSize + nS + nT + 3)⌋ + 1`. -/
def hsTreeBound (inst : BicliqueInstance nS nT) : ℕ :=
  2 * Nat.log 2 (inst.coverSize + nS + nT + 3) + 1

theorem hsTreeBound_eq (inst : BicliqueInstance nS nT) :
    hsTreeBound inst = 2 * Nat.log 2 (inst.coverSize + nS + nT + 3) + 1 := by rfl

end HeapKeysAndSync

section HSHeapsDef

variable {nS nT : ℕ}

/-- Build initial max-heap `H_k^b` storing all `v ∈ Q_k` with keys `-σ_B(v)` (`main.tex:806`). -/
def buildHSBHeap (inst : BicliqueInstance nS nT) (σB : RightV nS nT → ℤ)
    (k : Fin inst.cliques.length) : AVLTree MatchKey × ℕ :=
  let vs := (List.finRange nT).filter fun v => decide (v ∈ (inst.cliques.get k).Q)
  avlInsertMany (vs.map (hsKeyB0 σB)) .nil

/-- Build initial max-heap `H_1^b` storing all `u ∈ B₁` with keys `-σ_B(û)` (`main.tex:806`). -/
def buildHS1BHeap (nS nT : ℕ) (σB : RightV nS nT → ℤ) : AVLTree MatchKey × ℕ :=
  avlInsertMany ((List.finRange nS).map (hsKeyB1 σB)) .nil

theorem valid_buildHSBHeap (inst : BicliqueInstance nS nT) (σB : RightV nS nT → ℤ)
    (k : Fin inst.cliques.length) : (buildHSBHeap inst σB k).1.Valid := by
  dsimp only [buildHSBHeap]
  exact valid_avlInsertMany
    (((List.finRange nT).filter fun v => decide (v ∈ (inst.cliques.get k).Q)).map (hsKeyB0 σB))
    AVLTree.valid_nil

theorem elements_buildHSBHeap (inst : BicliqueInstance nS nT) (σB : RightV nS nT → ℤ)
    (k : Fin inst.cliques.length) :
    (buildHSBHeap inst σB k).1.elements = (inst.cliques.get k).Q.image (hsKeyB0 σB) := by
  simp only [buildHSBHeap, elements_avlInsertMany, AVLTree.elements_nil, Finset.empty_union]
  have hQ : (inst.cliques.get k).Q.image (hsKeyB0 σB) =
      (((List.finRange nT).filter fun v => decide (v ∈ (inst.cliques.get k).Q)).map
        (hsKeyB0 σB)).toFinset := by
    ext x
    simp [List.mem_toFinset]
  exact hQ.symm

theorem visits_buildHSBHeap_le (inst : BicliqueInstance nS nT) (σB : RightV nS nT → ℤ)
    (k : Fin inst.cliques.length) :
    (buildHSBHeap inst σB k).2 ≤
      (inst.cliques.get k).Q.card * (2 * Nat.log 2 (nT + 1) + 1) := by
  have hlen :
      ((List.finRange nT).filter fun v => decide (v ∈ (inst.cliques.get k).Q)).length =
        (inst.cliques.get k).Q.card := by
    have hnd : ((List.finRange nT).filter fun v => decide (v ∈ (inst.cliques.get k).Q)).Nodup :=
      (List.nodup_finRange nT).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext v; simp
  have hle : (buildHSBHeap inst σB k).2 ≤
      (((List.finRange nT).filter fun v => decide (v ∈ (inst.cliques.get k).Q)).map
        (hsKeyB0 σB)).length * (2 * Nat.log 2 (nT + 1) + 1) := by
    dsimp only [buildHSBHeap]
    apply visits_avlInsertMany_le _ AVLTree.valid_nil
    simp only [AVLTree.elements_nil, Finset.card_empty, zero_add, List.length_map]
    rw [hlen]
    simpa using Finset.card_le_univ (inst.cliques.get k).Q
  rw [List.length_map, hlen] at hle
  exact hle

theorem valid_buildHS1BHeap (nS nT : ℕ) (σB : RightV nS nT → ℤ) :
    (buildHS1BHeap nS nT σB).1.Valid :=
  valid_avlInsertMany _ AVLTree.valid_nil

theorem elements_buildHS1BHeap (nS nT : ℕ) (σB : RightV nS nT → ℤ) :
    (buildHS1BHeap nS nT σB).1.elements =
      (Finset.univ : Finset (Fin nS)).image (hsKeyB1 σB) := by
  simp only [buildHS1BHeap, elements_avlInsertMany, AVLTree.elements_nil, Finset.empty_union]
  ext x
  simp [List.mem_toFinset]

theorem visits_buildHS1BHeap_le (nS nT : ℕ) (σB : RightV nS nT → ℤ) :
    (buildHS1BHeap nS nT σB).2 ≤ nS * (2 * Nat.log 2 (nS + 1) + 1) := by
  have hle : (buildHS1BHeap nS nT σB).2 ≤
      ((List.finRange nS).map (hsKeyB1 σB)).length * (2 * Nat.log 2 (nS + 1) + 1) := by
    apply visits_avlInsertMany_le _ AVLTree.valid_nil
    simp
  simpa using hle

/-- The Hungarian Search multi-level heap data structure (`main.tex:806`). -/
structure HSHeaps (inst : BicliqueInstance nS nT) where
  /-- Per-bi-clique max-heaps `H_k^r` on `P_k ∩ R'`. -/
  hR : Fin inst.cliques.length → AVLTree MatchKey
  /-- Per-bi-clique max-heaps `H_k^b` on `Q_k ∩ B'`. -/
  hB : Fin inst.cliques.length → AVLTree MatchKey
  /-- Max-heap `H_1^r` on `R_1 ∩ R'`. -/
  h1R : AVLTree MatchKey
  /-- Max-heap `H_1^b` on `B_1 ∩ B'`. -/
  h1B : AVLTree MatchKey
  /-- Min-heap `H_{23}` on crossing edges in `(E_2 ∪ E_3) ∩ (R' × B')`. -/
  h23 : AVLTree MatchKey
  /-- Global min-heap `H` storing the current best value of each nonempty component. -/
  hGlobal : AVLTree MatchKey
  /-- Cached current value per component tag (`0 = E₁`, `1 = E₂ ∪ E₃`, `k + 2 = clique k`). -/
  cachedTag : ℕ → Option ℤ

/-- Initial `HSHeaps` for `R' = ∅`, `B' = univ` (`main.tex:806`). -/
def HSHeaps.init (inst : BicliqueInstance nS nT) (σB : RightV nS nT → ℤ) : HSHeaps inst where
  hR _ := .nil
  hB k := (buildHSBHeap inst σB k).1
  h1R := .nil
  h1B := (buildHS1BHeap nS nT σB).1
  h23 := .nil
  hGlobal := .nil
  cachedTag _ := none

/-- Space complexity of `HSHeaps`: initial heap nodes plus index lists (`main.tex:808-812`). -/
def hsBuildSpace (inst : BicliqueInstance nS nT) (σB : RightV nS nT → ℤ) : ℕ :=
  (∑ k : Fin inst.cliques.length, (buildHSBHeap inst σB k).1.numNodes) +
    (buildHS1BHeap nS nT σB).1.numNodes +
    (∑ u : Fin nS, (initIdxR inst u).length) +
    (∑ v : Fin nT, (initIdxB inst v).length) +
    (nS + nT)

/-- Construction visits of `HSHeaps` (`main.tex:808-812`). -/
def hsBuildVisits (inst : BicliqueInstance nS nT) (σB : RightV nS nT → ℤ) : ℕ :=
  (∑ k : Fin inst.cliques.length, (buildHSBHeap inst σB k).2) +
    (buildHS1BHeap nS nT σB).2 +
    (∑ u : Fin nS, (initIdxR inst u).length) +
    (∑ v : Fin nT, (initIdxB inst v).length) +
    (nS + nT)

/-- **Observation (`main.tex:810-812`)**: the Hungarian Search data structure uses
`O(n + coverSize)` space and `O((n + coverSize) log n)` construction time. -/
theorem hungarianSearchDS_build_space_and_time (inst : BicliqueInstance nS nT)
    (σB : RightV nS nT → ℤ) :
    hsBuildSpace inst σB ≤ 2 * inst.coverSize + 2 * (nS + nT) ∧
    hsBuildVisits inst σB ≤
      (inst.coverSize + (nS + nT)) * (2 * Nat.log 2 (nS + nT + 1) + 2) := by
  have hQ_sum : (∑ k : Fin inst.cliques.length, (inst.cliques.get k).Q.card) =
      (inst.cliques.map fun b => b.Q.card).sum := by
    rw [Fin.sum_univ_def]
    exact congrArg List.sum (map_finRange_get_comp inst.cliques (fun b => b.Q.card))
  have hQ_le_cov : (∑ k : Fin inst.cliques.length, (inst.cliques.get k).Q.card) ≤
      inst.coverSize := by
    rw [hQ_sum, ← sum_initIdxB_eq, ← sum_initIdx_eq_coverSize]
    omega
  have hnodes_k : ∀ k : Fin inst.cliques.length,
      (buildHSBHeap inst σB k).1.numNodes ≤ (inst.cliques.get k).Q.card := by
    intro k
    rw [← AVLTree.card_elements (valid_buildHSBHeap inst σB k).ordered, elements_buildHSBHeap]
    exact Finset.card_image_le
  have hnodes_1 : (buildHS1BHeap nS nT σB).1.numNodes ≤ nS := by
    rw [← AVLTree.card_elements (valid_buildHS1BHeap nS nT σB).ordered, elements_buildHS1BHeap]
    exact Finset.card_image_le.trans (by simp)
  constructor
  · unfold hsBuildSpace
    have hs1 : ∑ k : Fin inst.cliques.length, (buildHSBHeap inst σB k).1.numNodes ≤
        ∑ k : Fin inst.cliques.length, (inst.cliques.get k).Q.card :=
      Finset.sum_le_sum fun k _ => hnodes_k k
    have hidx := sum_initIdx_eq_coverSize inst
    omega
  · unfold hsBuildVisits
    have hlogT : Nat.log 2 (nT + 1) ≤ Nat.log 2 (nS + nT + 1) := Nat.log_mono_right (by omega)
    have hlogS : Nat.log 2 (nS + 1) ≤ Nat.log 2 (nS + nT + 1) := Nat.log_mono_right (by omega)
    have hv1 : ∑ k : Fin inst.cliques.length, (buildHSBHeap inst σB k).2 ≤
        (∑ k : Fin inst.cliques.length, (inst.cliques.get k).Q.card) *
          (2 * Nat.log 2 (nS + nT + 1) + 1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ => (visits_buildHSBHeap_le inst σB k).trans ?_
      exact Nat.mul_le_mul_left _ (by omega)
    have hv2 : (buildHS1BHeap nS nT σB).2 ≤ nS * (2 * Nat.log 2 (nS + nT + 1) + 1) :=
      (visits_buildHS1BHeap_le nS nT σB).trans (Nat.mul_le_mul_left _ (by omega))
    have hv1' : ∑ k : Fin inst.cliques.length, (buildHSBHeap inst σB k).2 ≤
        inst.coverSize * (2 * Nat.log 2 (nS + nT + 1) + 1) :=
      hv1.trans (Nat.mul_le_mul_right _ hQ_le_cov)
    have hidx := sum_initIdx_eq_coverSize inst
    calc (∑ k : Fin inst.cliques.length, (buildHSBHeap inst σB k).2) +
          (buildHS1BHeap nS nT σB).2 +
          (∑ u : Fin nS, (initIdxR inst u).length) +
          (∑ v : Fin nT, (initIdxB inst v).length) + (nS + nT)
        ≤ inst.coverSize * (2 * Nat.log 2 (nS + nT + 1) + 1) +
          (nS + nT) * (2 * Nat.log 2 (nS + nT + 1) + 1) + inst.coverSize + (nS + nT) := by
            have hns_le : nS * (2 * Nat.log 2 (nS + nT + 1) + 1) ≤
                (nS + nT) * (2 * Nat.log 2 (nS + nT + 1) + 1) :=
              Nat.mul_le_mul_right _ (by omega)
            omega
      _ = (inst.coverSize + (nS + nT)) * (2 * Nat.log 2 (nS + nT + 1) + 2) := by ring

/-- Exact structural invariant relating `HSHeaps` to `(R', B', σR, σB)`. -/
structure HSHeapsInv (inst : BicliqueInstance nS nT)
    (R' : Finset (LeftV nS nT)) (B' : Finset (RightV nS nT))
    (σR : LeftV nS nT → ℤ) (σB : RightV nS nT → ℤ)
    (h : HSHeaps inst) : Prop where
  hR_valid : ∀ k, (h.hR k).Valid
  hR_spec : ∀ k : Fin inst.cliques.length,
    (h.hR k).elements =
      ((inst.cliques.get k).P.filter fun u => Sum.inl u ∈ R').image (hsKeyR0 σR)
  hB_valid : ∀ k, (h.hB k).Valid
  hB_spec : ∀ k : Fin inst.cliques.length,
    (h.hB k).elements =
      ((inst.cliques.get k).Q.filter fun v => Sum.inl v ∈ B').image (hsKeyB0 σB)
  h1R_valid : h.h1R.Valid
  h1R_spec : h.h1R.elements =
    ((Finset.univ : Finset (Fin nT)).filter fun v => Sum.inr v ∈ R').image (hsKeyR1 σR)
  h1B_valid : h.h1B.Valid
  h1B_spec : h.h1B.elements =
    ((Finset.univ : Finset (Fin nS)).filter fun u => Sum.inr u ∈ B').image (hsKeyB1 σB)
  h23_valid : h.h23.Valid
  h23_spec : h.h23.elements =
    (((Finset.univ : Finset (Fin nS)).filter fun u =>
        Sum.inl u ∈ R' ∧ Sum.inr u ∈ B').image (hsKeyE2 inst σR σB)) ∪
    (((Finset.univ : Finset (Fin nT)).filter fun v =>
        Sum.inr v ∈ R' ∧ Sum.inl v ∈ B').image (hsKeyE3 inst σR σB))
  hGlobal_valid : h.hGlobal.Valid
  hGlobal_spec : ∀ x : MatchKey,
    x ∈ h.hGlobal.elements ↔ h.cachedTag (ofLex x).2 = some (ofLex x).1
  cached_0 : h.cachedTag 0 = pairCompVal inst.wE1 h.h1R h.h1B
  cached_1 : h.cachedTag 1 = e23CompVal h.h23
  cached_clique : ∀ k : Fin inst.cliques.length,
    h.cachedTag (k.val + 2) = pairCompVal (inst.cliques.get k).weight (h.hR k) (h.hB k)
  cached_gt : ∀ tag, inst.cliques.length + 2 ≤ tag → h.cachedTag tag = none

theorem hsHeapsInv_init (inst : BicliqueInstance nS nT)
    (σR : LeftV nS nT → ℤ) (σB : RightV nS nT → ℤ) :
    HSHeapsInv inst ∅ Finset.univ σR σB (HSHeaps.init inst σB) where
  hR_valid _ := AVLTree.valid_nil
  hR_spec k := by simp [HSHeaps.init]
  hB_valid := valid_buildHSBHeap inst σB
  hB_spec k := by simp [HSHeaps.init, elements_buildHSBHeap]
  h1R_valid := AVLTree.valid_nil
  h1R_spec := by simp [HSHeaps.init]
  h1B_valid := valid_buildHS1BHeap nS nT σB
  h1B_spec := by simp [HSHeaps.init, elements_buildHS1BHeap]
  h23_valid := AVLTree.valid_nil
  h23_spec := by simp [HSHeaps.init]
  hGlobal_valid := AVLTree.valid_nil
  hGlobal_spec _ := by simp [HSHeaps.init]
  cached_0 := by simp [HSHeaps.init, pairCompVal, AVLTree.minimum]
  cached_1 := by simp [HSHeaps.init, e23CompVal, AVLTree.minimum]
  cached_clique _ := by simp [HSHeaps.init, pairCompVal, AVLTree.minimum]
  cached_gt _ _ := rfl

/-- Cardinality bound on `hGlobal` from its tag specification: at most `inst.coverSize + 2`. -/
theorem card_hGlobal_le_of_spec {inst : BicliqueInstance nS nT}
    {hR hB : Fin inst.cliques.length → AVLTree MatchKey}
    {hGlobal : AVLTree MatchKey} {cachedTag : ℕ → Option ℤ}
    (hR_val : ∀ k, (hR k).Valid)
    (hR_ne : ∀ k, (hR k).elements.Nonempty → (inst.cliques.get k).P.Nonempty)
    (hG_spec : ∀ x : MatchKey, x ∈ hGlobal.elements ↔ cachedTag (ofLex x).2 = some (ofLex x).1)
    (hc_k : ∀ k : Fin inst.cliques.length,
      cachedTag (k.val + 2) = pairCompVal (inst.cliques.get k).weight (hR k) (hB k))
    (hc_gt : ∀ tag, inst.cliques.length + 2 ≤ tag → cachedTag tag = none) :
    hGlobal.elements.card ≤ inst.coverSize + 2 := by
  let nonEmptyCliques : Finset (Fin inst.cliques.length) :=
    Finset.univ.filter fun k => (inst.cliques.get k).P.Nonempty
  let tagPool : Finset ℕ := {0, 1} ∪ nonEmptyCliques.image (fun k => k.val + 2)
  have hcard_le : hGlobal.elements.card ≤ tagPool.card := by
    refine Finset.card_le_card_of_injOn (fun x => (ofLex x).2) ?_ ?_
    · intro x hx
      have hct := (hG_spec x).mp hx
      have hlt : (ofLex x).2 < inst.cliques.length + 2 := by
        by_contra hge
        push Not at hge
        rw [hc_gt _ hge] at hct
        cases hct
      by_cases h0 : (ofLex x).2 = 0
      · simp [tagPool, h0]
      · by_cases h1 : (ofLex x).2 = 1
        · simp [tagPool, h1]
        · have hk_lt : (ofLex x).2 - 2 < inst.cliques.length := by omega
          let k : Fin inst.cliques.length := ⟨(ofLex x).2 - 2, hk_lt⟩
          have hk_eq : k.val + 2 = (ofLex x).2 := by dsimp only [k]; omega
          rw [← hk_eq, hc_k k] at hct
          have hneR : (hR k).elements.Nonempty := by
            unfold pairCompVal at hct
            cases hmr : AVLTree.minimum (hR k) with
            | none => simp [hmr] at hct
            | some r =>
              have hs := AVLTree.minimum_spec (hR_val k).ordered
              rw [hmr] at hs
              exact ⟨r, hs.1⟩
          refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, ?_, hk_eq⟩)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, hR_ne k hneR⟩
    · intro x hx y hy heq
      dsimp only at heq
      have hx' := (hG_spec x).mp hx
      have hy' := (hG_spec y).mp hy
      rw [heq] at hx'
      have h1 : (ofLex x).1 = (ofLex y).1 := Option.some.inj (hx'.symm.trans hy')
      apply ofLex.injective
      exact Prod.ext h1 heq
  have hpool : tagPool.card ≤ inst.coverSize + 2 := by
    have h1 : tagPool.card ≤ ({0, 1} : Finset ℕ).card + nonEmptyCliques.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
    have h2 :
        nonEmptyCliques.card ≤ ∑ k : Fin inst.cliques.length, (inst.cliques.get k).P.card := by
      calc nonEmptyCliques.card
          = ∑ _k ∈ nonEmptyCliques, 1 := by simp
        _ ≤ ∑ k ∈ nonEmptyCliques, (inst.cliques.get k).P.card :=
            Finset.sum_le_sum fun k hk => Finset.card_pos.mpr (Finset.mem_filter.mp hk).2
        _ ≤ ∑ k : Fin inst.cliques.length, (inst.cliques.get k).P.card :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have h3 : ∑ k : Fin inst.cliques.length, (inst.cliques.get k).P.card ≤ inst.coverSize := by
      have hP_sum : ∑ k : Fin inst.cliques.length, (inst.cliques.get k).P.card =
          (inst.cliques.map fun b => b.P.card).sum := by
        rw [Fin.sum_univ_def]
        exact congrArg List.sum (map_finRange_get_comp inst.cliques (fun b => b.P.card))
      rw [hP_sum, ← sum_initIdxR_eq, ← sum_initIdx_eq_coverSize]
      omega
    have h01 : ({0, 1} : Finset ℕ).card = 2 := by decide
    omega
  exact hcard_le.trans hpool

theorem height_le_hsTreeBound {inst : BicliqueInstance nS nT} {t : AVLTree MatchKey}
    (ht : t.Valid) (hcard : t.elements.card ≤ inst.coverSize + nS + nT + 2) :
    t.cachedHeight + 1 ≤ hsTreeBound inst := by
  have h1 := ht.cachedHeight_le_two_mul_log
  have h2 : Nat.log 2 (t.elements.card + 1) ≤ Nat.log 2 (inst.coverSize + nS + nT + 3) :=
    Nat.log_mono_right (by omega)
  rw [hsTreeBound_eq]
  omega

/-- Cardinality bounds on all heaps in `HSHeaps`. -/
theorem HSHeapsInv.card_bounds {inst : BicliqueInstance nS nT}
    {R' : Finset (LeftV nS nT)} {B' : Finset (RightV nS nT)}
    {σR : LeftV nS nT → ℤ} {σB : RightV nS nT → ℤ} {h : HSHeaps inst}
    (hinv : HSHeapsInv inst R' B' σR σB h) :
    (∀ k, (h.hR k).elements.card ≤ nS) ∧
    (∀ k, (h.hB k).elements.card ≤ nT) ∧
    h.h1R.elements.card ≤ nT ∧
    h.h1B.elements.card ≤ nS ∧
    h.h23.elements.card ≤ nS + nT ∧
    h.hGlobal.elements.card ≤ inst.coverSize + 2 := by
  have hR_c : ∀ k, (h.hR k).elements.card ≤ nS := fun k => by
    rw [hinv.hR_spec k]
    calc (((inst.cliques.get k).P.filter fun u => Sum.inl u ∈ R').image (hsKeyR0 σR)).card
        ≤ ((inst.cliques.get k).P.filter fun u => Sum.inl u ∈ R').card := Finset.card_image_le
      _ ≤ (inst.cliques.get k).P.card := Finset.card_filter_le _ _
      _ ≤ nS := by simpa using Finset.card_le_univ (inst.cliques.get k).P
  have hB_c : ∀ k, (h.hB k).elements.card ≤ nT := fun k => by
    rw [hinv.hB_spec k]
    calc (((inst.cliques.get k).Q.filter fun v => Sum.inl v ∈ B').image (hsKeyB0 σB)).card
        ≤ ((inst.cliques.get k).Q.filter fun v => Sum.inl v ∈ B').card := Finset.card_image_le
      _ ≤ (inst.cliques.get k).Q.card := Finset.card_filter_le _ _
      _ ≤ nT := by simpa using Finset.card_le_univ (inst.cliques.get k).Q
  have h1R_c : h.h1R.elements.card ≤ nT := by
    rw [hinv.h1R_spec]
    calc (((Finset.univ : Finset (Fin nT)).filter _).image _).card
        ≤ ((Finset.univ : Finset (Fin nT)).filter _).card := Finset.card_image_le
      _ ≤ nT := by simpa using Finset.card_filter_le (Finset.univ : Finset (Fin nT)) _
  have h1B_c : h.h1B.elements.card ≤ nS := by
    rw [hinv.h1B_spec]
    calc (((Finset.univ : Finset (Fin nS)).filter _).image _).card
        ≤ ((Finset.univ : Finset (Fin nS)).filter _).card := Finset.card_image_le
      _ ≤ nS := by simpa using Finset.card_filter_le (Finset.univ : Finset (Fin nS)) _
  have h23_c : h.h23.elements.card ≤ nS + nT := by
    rw [hinv.h23_spec]
    refine (Finset.card_union_le _ _).trans ?_
    have h1 : (((Finset.univ : Finset (Fin nS)).filter fun u =>
          Sum.inl u ∈ R' ∧ Sum.inr u ∈ B').image (hsKeyE2 inst σR σB)).card ≤ nS :=
      calc _ ≤ ((Finset.univ : Finset (Fin nS)).filter fun u =>
            Sum.inl u ∈ R' ∧ Sum.inr u ∈ B').card := Finset.card_image_le
        _ ≤ nS := by simpa using Finset.card_filter_le (Finset.univ : Finset (Fin nS)) _
    have h2 : (((Finset.univ : Finset (Fin nT)).filter fun v =>
          Sum.inr v ∈ R' ∧ Sum.inl v ∈ B').image (hsKeyE3 inst σR σB)).card ≤ nT :=
      calc _ ≤ ((Finset.univ : Finset (Fin nT)).filter fun v =>
            Sum.inr v ∈ R' ∧ Sum.inl v ∈ B').card := Finset.card_image_le
        _ ≤ nT := by simpa using Finset.card_filter_le (Finset.univ : Finset (Fin nT)) _
    omega
  have hRne : ∀ k, (h.hR k).elements.Nonempty → (inst.cliques.get k).P.Nonempty :=
    fun k ⟨x, hx⟩ => by
    rw [hinv.hR_spec k] at hx
    obtain ⟨u, hu, _⟩ := Finset.mem_image.mp hx
    exact ⟨u, (Finset.mem_filter.mp hu).1⟩
  have hG_c : h.hGlobal.elements.card ≤ inst.coverSize + 2 :=
    card_hGlobal_le_of_spec hinv.hR_valid hRne hinv.hGlobal_spec hinv.cached_clique hinv.cached_gt
  exact ⟨hR_c, hB_c, h1R_c, h1B_c, h23_c, hG_c⟩

end HSHeapsDef

section HSHeapsOps

variable {nS nT : ℕ}

/-- Insert `u ∈ R₀` into all bi-clique heaps `H_k^r` (`k ∈ ks`) and sync `hGlobal`. -/
def insertRIntoCliques (inst : BicliqueInstance nS nT) (σR : LeftV nS nT → ℤ)
    (u : Fin nS) : List (Fin inst.cliques.length) →
    HSHeaps inst → HSHeaps inst × ℕ
  | [], h => (h, 0)
  | k :: rest, h =>
    let key := hsKeyR0 σR u
    let tk := h.hR k
    let vIns := AVLTree.searchVisits key tk + 1
    let tk' := AVLTree.insert key tk
    let vMin := AVLTree.minimumVisits tk' + 1 + AVLTree.minimumVisits (h.hB k) + 1
    let newVal := pairCompVal (inst.cliques.get k).weight tk' (h.hB k)
    let sg := syncGlobalTag h.hGlobal h.cachedTag (k.val + 2) newVal
    let h' : HSHeaps inst :=
      { h with hR := Function.update h.hR k tk', hGlobal := sg.1, cachedTag := sg.2.1 }
    let res := insertRIntoCliques inst σR u rest h'
    (res.1, vIns + vMin + sg.2.2 + res.2)

/-- Erase `v ∈ B₀` from all bi-clique heaps `H_k^b` (`k ∈ ks`) and sync `hGlobal`. -/
def eraseBFromCliques (inst : BicliqueInstance nS nT) (σB : RightV nS nT → ℤ)
    (v : Fin nT) : List (Fin inst.cliques.length) →
    HSHeaps inst → HSHeaps inst × ℕ
  | [], h => (h, 0)
  | k :: rest, h =>
    let key := hsKeyB0 σB v
    let tk := h.hB k
    let vEr := AVLTree.eraseVisits key tk + 1
    let tk' := AVLTree.erase key tk
    let vMin := AVLTree.minimumVisits (h.hR k) + 1 + AVLTree.minimumVisits tk' + 1
    let newVal := pairCompVal (inst.cliques.get k).weight (h.hR k) tk'
    let sg := syncGlobalTag h.hGlobal h.cachedTag (k.val + 2) newVal
    let h' : HSHeaps inst :=
      { h with hB := Function.update h.hB k tk', hGlobal := sg.1, cachedTag := sg.2.1 }
    let res := eraseBFromCliques inst σB v rest h'
    (res.1, vEr + vMin + sg.2.2 + res.2)

theorem insertRIntoCliques_spec {inst : BicliqueInstance nS nT}
    {σR : LeftV nS nT → ℤ} (u₀ : Fin nS) (ks : List (Fin inst.cliques.length))
    (hks : ∀ k ∈ ks, u₀ ∈ (inst.cliques.get k).P) :
    ∀ {h : HSHeaps inst},
      (∀ k, (h.hR k).Valid) →
      (∀ k, (h.hR k).elements ⊆ (inst.cliques.get k).P.image (hsKeyR0 σR)) →
      (∀ k, (h.hB k).Valid) →
      (∀ k, (h.hB k).elements.card ≤ nT) →
      h.hGlobal.Valid →
      (∀ x, x ∈ h.hGlobal.elements ↔ h.cachedTag (ofLex x).2 = some (ofLex x).1) →
      h.cachedTag 0 = pairCompVal inst.wE1 h.h1R h.h1B →
      h.cachedTag 1 = e23CompVal h.h23 →
      (∀ k : Fin inst.cliques.length,
        h.cachedTag (k.val + 2) = pairCompVal (inst.cliques.get k).weight (h.hR k) (h.hB k)) →
      (∀ tag, inst.cliques.length + 2 ≤ tag → h.cachedTag tag = none) →
      let res := insertRIntoCliques inst σR u₀ ks h
      (∀ k, (res.1.hR k).Valid) ∧
      (∀ k, (res.1.hR k).elements =
        if k ∈ ks then insert (hsKeyR0 σR u₀) (h.hR k).elements else (h.hR k).elements) ∧
      res.1.hB = h.hB ∧ res.1.h1R = h.h1R ∧ res.1.h1B = h.h1B ∧ res.1.h23 = h.h23 ∧
      res.1.hGlobal.Valid ∧
      (∀ x, x ∈ res.1.hGlobal.elements ↔ res.1.cachedTag (ofLex x).2 = some (ofLex x).1) ∧
      res.1.cachedTag 0 = pairCompVal inst.wE1 res.1.h1R res.1.h1B ∧
      res.1.cachedTag 1 = e23CompVal res.1.h23 ∧
      (∀ k : Fin inst.cliques.length,
        res.1.cachedTag (k.val + 2) =
          pairCompVal (inst.cliques.get k).weight (res.1.hR k) (res.1.hB k)) ∧
      (∀ tag, inst.cliques.length + 2 ≤ tag → res.1.cachedTag tag = none) ∧
      res.2 ≤ 5 * ks.length * hsTreeBound inst := by
  induction ks with
  | nil =>
    intro h hRv _ _ _ hGv hGs hc0 hc1 hck hcgt
    exact ⟨hRv, fun _ => by simp [insertRIntoCliques], rfl, rfl, rfl, rfl,
      hGv, hGs, hc0, hc1, hck, hcgt, by simp [insertRIntoCliques]⟩
  | cons k rest ih =>
    intro h hRv hRsub hBv hBc hGv hGs hc0 hc1 hck hcgt
    have hkP : u₀ ∈ (inst.cliques.get k).P := hks k List.mem_cons_self
    have hRne : ∀ j, (h.hR j).elements.Nonempty → (inst.cliques.get j).P.Nonempty :=
      fun j ⟨x, hx⟩ => by
      obtain ⟨u, hu, _⟩ := Finset.mem_image.mp (hRsub j hx)
      exact ⟨u, hu⟩
    have hRc : ∀ j, (h.hR j).elements.card ≤ nS := fun j =>
      calc (h.hR j).elements.card
          ≤ ((inst.cliques.get j).P.image (hsKeyR0 σR)).card := Finset.card_le_card (hRsub j)
        _ ≤ (inst.cliques.get j).P.card := Finset.card_image_le
        _ ≤ nS := by simpa using Finset.card_le_univ (inst.cliques.get j).P
    have hGc : h.hGlobal.elements.card ≤ inst.coverSize + 2 :=
      card_hGlobal_le_of_spec hRv hRne hGs hck hcgt
    set key := hsKeyR0 σR u₀
    set tk' := AVLTree.insert key (h.hR k)
    have htk'_v : tk'.Valid := AVLTree.valid_insert (hRv k) key
    have htk'_sub : tk'.elements ⊆ (inst.cliques.get k).P.image (hsKeyR0 σR) := by
      rw [AVLTree.elements_insert]
      exact Finset.insert_subset (Finset.mem_image_of_mem _ hkP) (hRsub k)
    have htk'_card : tk'.elements.card ≤ nS :=
      calc tk'.elements.card
          ≤ ((inst.cliques.get k).P.image (hsKeyR0 σR)).card := Finset.card_le_card htk'_sub
        _ ≤ (inst.cliques.get k).P.card := Finset.card_image_le
        _ ≤ nS := by simpa using Finset.card_le_univ (inst.cliques.get k).P
    have hsync := syncGlobalTag_spec hGv hGs (k.val + 2)
      (pairCompVal (inst.cliques.get k).weight tk' (h.hB k))
    set sg := syncGlobalTag h.hGlobal h.cachedTag (k.val + 2)
      (pairCompVal (inst.cliques.get k).weight tk' (h.hB k))
    set h' : HSHeaps inst :=
      { h with hR := Function.update h.hR k tk', hGlobal := sg.1, cachedTag := sg.2.1 }
    have hRv' : ∀ j, (h'.hR j).Valid := fun j => by
      by_cases hjk : j = k
      · subst hjk; simp [h', htk'_v]
      · simp [h', hjk, hRv j]
    have hRsub' : ∀ j, (h'.hR j).elements ⊆ (inst.cliques.get j).P.image (hsKeyR0 σR) := fun j => by
      by_cases hjk : j = k
      · subst hjk; simpa [h'] using htk'_sub
      · simpa [h', hjk] using hRsub j
    have hc0' : h'.cachedTag 0 = pairCompVal inst.wE1 h'.h1R h'.h1B := by
      simp only [h', sg, syncGlobalTag_cachedTag]
      rw [Function.update_of_ne (by omega)]; exact hc0
    have hc1' : h'.cachedTag 1 = e23CompVal h'.h23 := by
      simp only [h', sg, syncGlobalTag_cachedTag]
      rw [Function.update_of_ne (by omega)]; exact hc1
    have hck' : ∀ j : Fin inst.cliques.length,
        h'.cachedTag (j.val + 2) = pairCompVal (inst.cliques.get j).weight (h'.hR j) (h'.hB j) := by
      intro j
      simp only [h', sg, syncGlobalTag_cachedTag]
      by_cases hjk : j = k
      · subst hjk; simp
      · have hne : j.val + 2 ≠ k.val + 2 := fun heq => hjk (Fin.ext (by omega))
        rw [Function.update_of_ne hne, Function.update_of_ne hjk]
        exact hck j
    have hcgt' : ∀ tag, inst.cliques.length + 2 ≤ tag → h'.cachedTag tag = none := by
      intro tag htag
      simp only [h', sg, syncGlobalTag_cachedTag]
      rw [Function.update_of_ne (by omega)]
      exact hcgt tag htag
    have hih := ih (fun j hj => hks j (List.mem_cons_of_mem k hj))
      hRv' hRsub' hBv hBc hsync.1 hsync.2.1 hc0' hc1' hck' hcgt'
    have hvIns : AVLTree.searchVisits key (h.hR k) + 1 ≤ hsTreeBound inst :=
      (Nat.add_le_add_right
        (AVLTree.searchVisits_le_cachedHeight (hRv k).heightConsistent key) 1).trans
        (height_le_hsTreeBound (hRv k) (by have := hRc k; omega))
    have hvMinR : AVLTree.minimumVisits tk' + 1 ≤ hsTreeBound inst :=
      (Nat.add_le_add_right (AVLTree.minimumVisits_le_cachedHeight htk'_v.heightConsistent) 1).trans
        (height_le_hsTreeBound htk'_v (by omega))
    have hvMinB : AVLTree.minimumVisits (h.hB k) + 1 ≤ hsTreeBound inst :=
      (Nat.add_le_add_right
        (AVLTree.minimumVisits_le_cachedHeight (hBv k).heightConsistent) 1).trans
        (height_le_hsTreeBound (hBv k) (by have := hBc k; omega))
    have hvSync : sg.2.2 ≤ 2 * hsTreeBound inst := by
      have hlog : Nat.log 2 (h.hGlobal.elements.card + 1) ≤
          Nat.log 2 (inst.coverSize + nS + nT + 3) :=
        Nat.log_mono_right (by omega)
      rw [hsTreeBound_eq]
      have h2 := hsync.2.2
      omega
    refine ⟨hih.1, fun j => ?_, hih.2.2.1, hih.2.2.2.1, hih.2.2.2.2.1, hih.2.2.2.2.2.1,
      hih.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.2.1,
      hih.2.2.2.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
    · change ((insertRIntoCliques inst σR u₀ rest h').1.hR j).elements = _
      rw [hih.2.1 j]
      simp only [List.mem_cons]
      by_cases hjk : j = k
      · subst hjk
        simp only [h', Function.update_self, true_or, ↓reduceIte, tk', AVLTree.elements_insert]
        split_ifs
        · exact Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)
        · rfl
      · simp [h', hjk]
    · change (AVLTree.searchVisits key (h.hR k) + 1) +
          (AVLTree.minimumVisits tk' + 1 + AVLTree.minimumVisits (h.hB k) + 1) +
          sg.2.2 + (insertRIntoCliques inst σR u₀ rest h').2 ≤ _
      simp only [List.length_cons]
      have hrest := hih.2.2.2.2.2.2.2.2.2.2.2.2
      nlinarith

theorem eraseBFromCliques_spec {inst : BicliqueInstance nS nT}
    {σB : RightV nS nT → ℤ} (v₀ : Fin nT) (ks : List (Fin inst.cliques.length)) :
    ∀ {h : HSHeaps inst},
      (∀ k, (h.hR k).Valid) →
      (∀ k, (h.hR k).elements.card ≤ nS) →
      (∀ k, (h.hR k).elements.Nonempty → (inst.cliques.get k).P.Nonempty) →
      (∀ k, (h.hB k).Valid) →
      (∀ k, (h.hB k).elements.card ≤ nT) →
      h.hGlobal.Valid →
      (∀ x, x ∈ h.hGlobal.elements ↔ h.cachedTag (ofLex x).2 = some (ofLex x).1) →
      h.cachedTag 0 = pairCompVal inst.wE1 h.h1R h.h1B →
      h.cachedTag 1 = e23CompVal h.h23 →
      (∀ k : Fin inst.cliques.length,
        h.cachedTag (k.val + 2) = pairCompVal (inst.cliques.get k).weight (h.hR k) (h.hB k)) →
      (∀ tag, inst.cliques.length + 2 ≤ tag → h.cachedTag tag = none) →
      let res := eraseBFromCliques inst σB v₀ ks h
      res.1.hR = h.hR ∧
      (∀ k, (res.1.hB k).Valid) ∧
      (∀ k, (res.1.hB k).elements =
        if k ∈ ks then (h.hB k).elements.erase (hsKeyB0 σB v₀) else (h.hB k).elements) ∧
      res.1.h1R = h.h1R ∧ res.1.h1B = h.h1B ∧ res.1.h23 = h.h23 ∧
      res.1.hGlobal.Valid ∧
      (∀ x, x ∈ res.1.hGlobal.elements ↔ res.1.cachedTag (ofLex x).2 = some (ofLex x).1) ∧
      res.1.cachedTag 0 = pairCompVal inst.wE1 res.1.h1R res.1.h1B ∧
      res.1.cachedTag 1 = e23CompVal res.1.h23 ∧
      (∀ k : Fin inst.cliques.length,
        res.1.cachedTag (k.val + 2) =
          pairCompVal (inst.cliques.get k).weight (res.1.hR k) (res.1.hB k)) ∧
      (∀ tag, inst.cliques.length + 2 ≤ tag → res.1.cachedTag tag = none) ∧
      res.2 ≤ 5 * ks.length * hsTreeBound inst := by
  induction ks with
  | nil =>
    intro h _ _ _ hBv _ hGv hGs hc0 hc1 hck hcgt
    exact ⟨rfl, hBv, fun _ => by simp [eraseBFromCliques], rfl, rfl, rfl,
      hGv, hGs, hc0, hc1, hck, hcgt, by simp [eraseBFromCliques]⟩
  | cons k rest ih =>
    intro h hRv hRc hRne hBv hBc hGv hGs hc0 hc1 hck hcgt
    have hGc : h.hGlobal.elements.card ≤ inst.coverSize + 2 :=
      card_hGlobal_le_of_spec hRv hRne hGs hck hcgt
    set key := hsKeyB0 σB v₀
    set tk' := AVLTree.erase key (h.hB k)
    have htk'_v : tk'.Valid := AVLTree.valid_erase (hBv k) key
    have htk'_card : tk'.elements.card ≤ nT := by
      rw [AVLTree.elements_erase (hBv k).ordered]
      exact Finset.card_erase_le.trans (hBc k)
    have hsync := syncGlobalTag_spec hGv hGs (k.val + 2)
      (pairCompVal (inst.cliques.get k).weight (h.hR k) tk')
    set sg := syncGlobalTag h.hGlobal h.cachedTag (k.val + 2)
      (pairCompVal (inst.cliques.get k).weight (h.hR k) tk')
    set h' : HSHeaps inst :=
      { h with hB := Function.update h.hB k tk', hGlobal := sg.1, cachedTag := sg.2.1 }
    have hBv' : ∀ j, (h'.hB j).Valid := fun j => by
      by_cases hjk : j = k
      · subst hjk; simp [h', htk'_v]
      · simp [h', hjk, hBv j]
    have hBc' : ∀ j, (h'.hB j).elements.card ≤ nT := fun j => by
      by_cases hjk : j = k
      · subst hjk; simpa [h'] using htk'_card
      · simpa [h', hjk] using hBc j
    have hc0' : h'.cachedTag 0 = pairCompVal inst.wE1 h'.h1R h'.h1B := by
      simp only [h', sg, syncGlobalTag_cachedTag]
      rw [Function.update_of_ne (by omega)]; exact hc0
    have hc1' : h'.cachedTag 1 = e23CompVal h'.h23 := by
      simp only [h', sg, syncGlobalTag_cachedTag]
      rw [Function.update_of_ne (by omega)]; exact hc1
    have hck' : ∀ j : Fin inst.cliques.length,
        h'.cachedTag (j.val + 2) = pairCompVal (inst.cliques.get j).weight (h'.hR j) (h'.hB j) := by
      intro j
      simp only [h', sg, syncGlobalTag_cachedTag]
      by_cases hjk : j = k
      · subst hjk; simp
      · have hne : j.val + 2 ≠ k.val + 2 := fun heq => hjk (Fin.ext (by omega))
        rw [Function.update_of_ne hne, Function.update_of_ne hjk]
        exact hck j
    have hcgt' : ∀ tag, inst.cliques.length + 2 ≤ tag → h'.cachedTag tag = none := by
      intro tag htag
      simp only [h', sg, syncGlobalTag_cachedTag]
      rw [Function.update_of_ne (by omega)]
      exact hcgt tag htag
    have hih := ih (h := h') hRv hRc hRne hBv' hBc' hsync.1 hsync.2.1 hc0' hc1' hck' hcgt'
    have hvEr : AVLTree.eraseVisits key (h.hB k) + 1 ≤ hsTreeBound inst :=
      (Nat.add_le_add_right
        (AVLTree.eraseVisits_le_cachedHeight (hBv k).heightConsistent key) 1).trans
        (height_le_hsTreeBound (hBv k) (by have := hBc k; omega))
    have hvMinR : AVLTree.minimumVisits (h.hR k) + 1 ≤ hsTreeBound inst :=
      (Nat.add_le_add_right
        (AVLTree.minimumVisits_le_cachedHeight (hRv k).heightConsistent) 1).trans
        (height_le_hsTreeBound (hRv k) (by have := hRc k; omega))
    have hvMinB : AVLTree.minimumVisits tk' + 1 ≤ hsTreeBound inst :=
      (Nat.add_le_add_right
        (AVLTree.minimumVisits_le_cachedHeight htk'_v.heightConsistent) 1).trans
        (height_le_hsTreeBound htk'_v (by omega))
    have hvSync : sg.2.2 ≤ 2 * hsTreeBound inst := by
      have hlog : Nat.log 2 (h.hGlobal.elements.card + 1) ≤
          Nat.log 2 (inst.coverSize + nS + nT + 3) :=
        Nat.log_mono_right (by omega)
      rw [hsTreeBound_eq]
      have h2 := hsync.2.2
      omega
    refine ⟨hih.1, hih.2.1, fun j => ?_, hih.2.2.2.1, hih.2.2.2.2.1, hih.2.2.2.2.2.1,
      hih.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.2.1,
      hih.2.2.2.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
    · change ((eraseBFromCliques inst σB v₀ rest h').1.hB j).elements = _
      rw [hih.2.2.1 j]
      simp only [List.mem_cons]
      by_cases hjk : j = k
      · subst hjk
        simp only [h', Function.update_self, true_or, ↓reduceIte, tk',
          AVLTree.elements_erase (hBv j).ordered]
        split_ifs
        · exact Finset.erase_idem
        · rfl
      · simp [h', hjk]
    · change (AVLTree.eraseVisits key (h.hB k) + 1) +
          (AVLTree.minimumVisits (h.hR k) + 1 + AVLTree.minimumVisits tk' + 1) +
          sg.2.2 + (eraseBFromCliques inst σB v₀ rest h').2 ≤ _
      simp only [List.length_cons]
      have hrest := hih.2.2.2.2.2.2.2.2.2.2.2.2
      nlinarith

end HSHeapsOps

end Papers.arxiv_2109_07524
