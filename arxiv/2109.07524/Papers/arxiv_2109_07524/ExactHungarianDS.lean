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

public import Papers.arxiv_2109_07524.ExactHungarianDSBase
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Executed Exact Hungarian Algorithm (`arXiv:2109.07524`, Theorem 1 & Section 3)

Implements `exactDSExtend`, the executed Hungarian search loop `exactDSSearchLoop` using
`ExactDSQuery` and `O(1)` `MateTable.getR`, and the full exact algorithm `exactDSHungarian` /
`exactDSManyToMany`, proving `O(n² · (log n)^max(d, 1))` executed operation charge
(`thm_exact_perfect_ds`) and non-vacuity (`exactDSHungarian_nonvacuity`).
-/

public section

namespace Papers.arxiv_2109_07524

open Cslib.Algorithms.Lean.MaxFlow
open Cslib.DataStructure

section ExecutedDSAlgorithm

variable {nS nT : ℕ}

/-- Forest extension on `ExactDS` using precomputed `ImplicitReduction` edge weights
(`main.tex:529, 533, 547-554`): removes `v` from `𝒟₁`/`H₁ᵇ`/`H₂₃`, inserts `u'` into
`𝒟₁`/`H₁ʳ`/`H₂₃` with newly frozen weights, and charges exact operation costs/counts. -/
noncomputable def exactDSExtendOn
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (red : ImplicitReduction nS nT)
    (d1 : DynamicBCP nS nT s t) (ds : ExactDS nS nT s t d1)
    (u : LeftV nS nT) (v : RightV nS nT) (u' : LeftV nS nT) :
    ExactDS nS nT s t d1 :=
  let st₂ := exactSearchExtend ds.st u v u'
  let d1_afterB :=
    match v with
    | Sum.inl v₀ => d1.eraseB ds.d1State v₀
    | Sum.inr _ => (ds.d1State, 0)
  let opsB : ℕ :=
    match v with
    | Sum.inl _ => 1
    | Sum.inr _ => 0
  let d1_afterR :=
    match u' with
    | Sum.inl u₀ => d1.insertR d1_afterB.1 u₀ (st₂.σR (Sum.inl u₀))
    | Sum.inr _ => (d1_afterB.1, 0)
  let opsR : ℕ :=
    match u' with
    | Sum.inl _ => 1
    | Sum.inr _ => 0
  let h1R_res :=
    match u' with
    | Sum.inr w =>
      let k := h1RKey st₂.σR w
      (ds.h1R.insert k, AVLTree.searchVisits k ds.h1R + 1)
    | Sum.inl _ => (ds.h1R, 0)
  let h1B_res :=
    match v with
    | Sum.inr x₀ =>
      let k := h1BKey ds.st.σB x₀
      (ds.h1B.erase k, AVLTree.eraseVisits k ds.h1B + 1)
    | Sum.inl _ => (ds.h1B, 0)
  let xDel : Fin nS ⊕ Fin nT := Sum.swap v
  let kDel := h23KeyOn red ds.st.σR ds.st.σB xDel
  let t23_1 := ds.h23.erase kDel
  let visDel := AVLTree.eraseVisits kDel ds.h23 + 1
  let xIns : Fin nS ⊕ Fin nT := u'
  let h23_res :=
    if (e23Pair xIns).2 ∈ st₂.B' then
      let kIns := h23KeyOn red st₂.σR st₂.σB xIns
      (t23_1.insert kIns, visDel + (AVLTree.searchVisits kIns t23_1 + 1))
    else
      (t23_1, visDel)
  { st := st₂
    mate := ds.mate
    d1State := d1_afterR.1
    h1R := h1R_res.1
    h1B := h1B_res.1
    h23 := h23_res.1
    d1BuildCost := ds.d1BuildCost
    d1OpCost := ds.d1OpCost + d1_afterB.2 + d1_afterR.2
    d1Ops := ds.d1Ops + opsB + opsR
    heapVisits := ds.heapVisits + h1R_res.2 + h1B_res.2 + h23_res.2
    mateUpdates := ds.mateUpdates }

/-- Forest extension on `ExactDS` (`main.tex:529, 533, 547-554`). -/
noncomputable def exactDSExtend (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (d1 : DynamicBCP nS nT s t)
    (ds : ExactDS nS nT s t d1)
    (u : LeftV nS nT) (v : RightV nS nT) (u' : LeftV nS nT) :
    ExactDS nS nT s t d1 :=
  exactDSExtendOn s t (mkImplicitReduction hnS hnT s t) d1 ds u v u'

theorem exactDSExtendOn_spec {hnS : 0 < nS} {hnT : 0 < nT}
    {s : Fin nS → Point2D} {t : Fin nT → Point2D} {red : ImplicitReduction nS nT}
    {d1 : DynamicBCP nS nT s t}
    {M : Finset (LeftV nS nT × RightV nS nT)} {ds : ExactDS nS nT s t d1}
    (hinv : ExactDSInvOn hnS hnT s t red d1 M ds)
    {u u' : LeftV nS nT} {v : RightV nS nT}
    (hu : u ∈ ds.st.R') (hv : v ∈ ds.st.B')
    (hG : reductionGraph nS nT (u, v) = true)
    (hadm : ds.st.y u + ds.st.z v = reductionCost hnS hnT s t (u, v))
    (hmat : (u', v) ∈ M) :
    let ds₂ := exactDSExtendOn s t red d1 ds u v u'
    ExactDSInvOn hnS hnT s t red d1 M ds₂ ∧
    ds₂.d1BuildCost = ds.d1BuildCost ∧
    ds₂.d1Ops ≤ ds.d1Ops + 2 ∧
    ds₂.heapVisits ≤ ds.heapVisits + 4 * (2 * Nat.log 2 (nS + nT + 1) + 1) ∧
    ds₂.mateUpdates = ds.mateUpdates := by
  have hu'_not_R' : u' ∉ ds.st.R' := fun hu'R =>
    hinv.search.matched_R'_imp_B u' v hmat hu'R hv
  dsimp only [exactDSExtendOn]
  set st₂ := exactSearchExtend ds.st u v u'
  have hsearch₂ : ExactSearchInv (reductionCost hnS hnT s t) M st₂ :=
    exactSearchExtend_inv hinv.search hu hv hG hadm hmat
  -- 1. Prove `d1_reach` preservation
  obtain ⟨R₀', B₀', σR₀₀, σB₀₀, σR₀, σB₀, hσR₀, hσB₀, hd1_reach⟩ := hinv.d1_reach
  set d1_afterB :=
    match v with
    | Sum.inl v₀ => d1.eraseB ds.d1State v₀
    | Sum.inr _ => (ds.d1State, 0)
  set opsB : ℕ :=
    match v with
    | Sum.inl _ => 1
    | Sum.inr _ => 0
  have hd1_reach_afterB : d1.ValidReach R₀' B₀' σR₀₀ σB₀₀ d1_afterB.1
      ((ds.d1BuildCost + ds.d1OpCost) + d1_afterB.2) (ds.d1Ops + opsB)
      (r0Active ds.st.R') (b0Active st₂.B') σR₀ σB₀ := by
    cases v with
    | inl v₀ =>
      have hB₀' : (b0Active ds.st.B').erase v₀ = b0Active st₂.B' := by
        ext b
        simp [mem_b0Active, st₂, Finset.mem_erase, Sum.inl.injEq]
      rw [← hB₀']
      exact hd1_reach.eraseB v₀
    | inr x₀ =>
      have hB₀' : b0Active ds.st.B' = b0Active st₂.B' := by
        ext b
        simp [mem_b0Active, st₂, Finset.mem_erase]
      rw [← hB₀']
      simpa [d1_afterB, opsB] using hd1_reach
  have hσB₀_after : ∀ b ∈ b0Active st₂.B', σB₀ b = st₂.σB (Sum.inl b) := by
    intro b hb
    have hb' : Sum.inl b ∈ ds.st.B'.erase v := by simpa [mem_b0Active, st₂] using hb
    have hne : (Sum.inl b : RightV nS nT) ≠ v := (Finset.mem_erase.mp hb').1
    have hb_old : b ∈ b0Active ds.st.B' := (mem_b0Active _ _).mpr (Finset.mem_erase.mp hb').2
    rw [hσB₀ b hb_old]
    simp [st₂, hne]
  set d1_afterR :=
    match u' with
    | Sum.inl u₀ => d1.insertR d1_afterB.1 u₀ (st₂.σR (Sum.inl u₀))
    | Sum.inr _ => (d1_afterB.1, 0)
  set opsR : ℕ :=
    match u' with
    | Sum.inl _ => 1
    | Sum.inr _ => 0
  have hd1_reach₂ : ∃ (R₀'' : Finset (Fin nS)) (B₀'' : Finset (Fin nT))
      (σR₀₀' : Fin nS → ℝ) (σB₀₀' : Fin nT → ℝ) (σR₂ : Fin nS → ℝ) (σB₂ : Fin nT → ℝ),
      (∀ a ∈ r0Active st₂.R', σR₂ a = st₂.σR (Sum.inl a)) ∧
      (∀ b ∈ b0Active st₂.B', σB₂ b = st₂.σB (Sum.inl b)) ∧
      d1.ValidReach R₀'' B₀'' σR₀₀' σB₀₀' d1_afterR.1
        (ds.d1BuildCost + (ds.d1OpCost + d1_afterB.2 + d1_afterR.2))
        (ds.d1Ops + opsB + opsR)
        (r0Active st₂.R') (b0Active st₂.B') σR₂ σB₂ := by
    have hcost_eq : ds.d1BuildCost + (ds.d1OpCost + d1_afterB.2 + d1_afterR.2) =
        ((ds.d1BuildCost + ds.d1OpCost) + d1_afterB.2) + d1_afterR.2 := by ring
    rw [hcost_eq]
    cases u' with
    | inl u₀ =>
      refine ⟨R₀', B₀', σR₀₀, σB₀₀, Function.update σR₀ u₀ (st₂.σR (Sum.inl u₀)), σB₀,
        ?_, hσB₀_after, ?_⟩
      · intro a ha
        by_cases hau : a = u₀
        · subst hau; simp
        · have ha_old : a ∈ r0Active ds.st.R' := by
            simp only [mem_r0Active, st₂, exactSearchExtend_R', Finset.mem_insert,
              Sum.inl.injEq] at ha
            rcases ha with rfl | h
            · exact absurd rfl hau
            · exact (mem_r0Active _ _).mpr h
          simp [hσR₀ a ha_old, st₂, exactSearchExtend_σR, hau]
      · have hr0_eq : insert u₀ (r0Active ds.st.R') = r0Active st₂.R' := by
          ext a
          simp [mem_r0Active, st₂, Finset.mem_insert, Sum.inl.injEq]
        rw [← hr0_eq]
        exact hd1_reach_afterB.insertR u₀ (st₂.σR (Sum.inl u₀))
    | inr w₀ =>
      have hr0_eq : r0Active st₂.R' = r0Active ds.st.R' := by
        ext a
        simp [mem_r0Active, st₂]
      refine ⟨R₀', B₀', σR₀₀, σB₀₀, σR₀, σB₀, ?_, hσB₀_after, ?_⟩
      · intro a ha
        rw [hr0_eq] at ha
        rw [hσR₀ a ha]
        simp [st₂]
      · rw [hr0_eq]
        simpa [d1_afterR, opsR] using hd1_reach_afterB
  -- 2. Prove `h1R` valid, elems, visits
  set h1R_res :=
    match u' with
    | Sum.inr w =>
      let k := h1RKey st₂.σR w
      (ds.h1R.insert k, AVLTree.searchVisits k ds.h1R + 1)
    | Sum.inl _ => (ds.h1R, 0)
  have h1R_valid₂ : h1R_res.1.Valid := by
    cases u' with
    | inl _ => exact hinv.h1R_valid
    | inr w => exact AVLTree.valid_insert hinv.h1R_valid _
  have h1R_elems₂ : h1R_res.1.elements = (r1Active st₂.R').image (h1RKey st₂.σR) := by
    cases u' with
    | inl a =>
      have hr1_eq : r1Active st₂.R' = r1Active ds.st.R' := by
        ext w; simp [mem_r1Active, st₂]
      rw [hinv.h1R_elems, hr1_eq]
      refine Finset.image_congr fun w _ => ?_
      exact h1RKey_congr (by simp [st₂])
    | inr w =>
      rw [AVLTree.elements_insert, hinv.h1R_elems]
      have hr1_eq : r1Active st₂.R' = insert w (r1Active ds.st.R') := by
        ext w'; simp [mem_r1Active, st₂, Sum.inr.injEq]
      rw [hr1_eq, Finset.image_insert]
      congr 1
      refine Finset.image_congr fun w' hw' => ?_
      have hne : w' ≠ w := fun h => by
        subst h
        exact hu'_not_R' ((mem_r1Active _ _).mp hw')
      exact h1RKey_congr (by simp [st₂, hne])
  have h1R_vis : h1R_res.2 ≤ 2 * Nat.log 2 (nS + nT + 1) + 1 := by
    cases u' with
    | inl _ => exact Nat.zero_le _
    | inr w =>
      have h1 := AVLTree.searchVisits_le_cachedHeight hinv.h1R_valid.heightConsistent
        (h1RKey st₂.σR w)
      have h2 := hinv.h1R_valid.cachedHeight_le_two_mul_log
      have hcard : ds.h1R.elements.card ≤ nS + nT := by
        rw [hinv.h1R_elems]
        exact (Finset.card_image_le).trans ((card_r1Active_le _).trans (Nat.le_add_left _ _))
      have hlog : Nat.log 2 (ds.h1R.elements.card + 1) ≤ Nat.log 2 (nS + nT + 1) :=
        Nat.log_mono_right (Nat.add_le_add_right hcard 1)
      dsimp only [h1R_res]
      omega
  -- 3. Prove `h1B` valid, elems, visits
  set h1B_res :=
    match v with
    | Sum.inr x₀ =>
      let k := h1BKey ds.st.σB x₀
      (ds.h1B.erase k, AVLTree.eraseVisits k ds.h1B + 1)
    | Sum.inl _ => (ds.h1B, 0)
  have h1B_valid₂ : h1B_res.1.Valid := by
    cases v with
    | inl _ => exact hinv.h1B_valid
    | inr x₀ => exact AVLTree.valid_erase hinv.h1B_valid _
  have h1B_elems₂ : h1B_res.1.elements = (b1Active st₂.B').image (h1BKey st₂.σB) := by
    cases v with
    | inl v₀ =>
      have hb1_eq : b1Active st₂.B' = b1Active ds.st.B' := by
        ext x; simp [mem_b1Active, st₂, Finset.mem_erase]
      rw [hinv.h1B_elems, hb1_eq]
      refine Finset.image_congr fun x _ => ?_
      exact h1BKey_congr (by simp [st₂])
    | inr x₀ =>
      rw [AVLTree.elements_erase hinv.h1B_valid.ordered, hinv.h1B_elems]
      have hb1_eq : b1Active st₂.B' = (b1Active ds.st.B').erase x₀ := by
        ext x; simp [mem_b1Active, st₂, Finset.mem_erase, Sum.inr.injEq]
      rw [hb1_eq]
      have her : ((b1Active ds.st.B').image (h1BKey ds.st.σB)).erase (h1BKey ds.st.σB x₀) =
          ((b1Active ds.st.B').erase x₀).image (h1BKey ds.st.σB) := by
        ext k
        simp only [Finset.mem_erase, Finset.mem_image]
        constructor
        · rintro ⟨hkne, x, hx, rfl⟩
          exact ⟨x, ⟨fun h => hkne (by subst h; rfl), hx⟩, rfl⟩
        · rintro ⟨x, ⟨hxne, hx⟩, rfl⟩
          exact ⟨fun h => hxne (h1BKey_inj ds.st.σB h), x, hx, rfl⟩
      rw [her]
      refine Finset.image_congr fun x hx => ?_
      have hxne : x ≠ x₀ := (Finset.mem_erase.mp hx).1
      exact h1BKey_congr (by simp [st₂, hxne])
  have h1B_vis : h1B_res.2 ≤ 2 * Nat.log 2 (nS + nT + 1) + 1 := by
    cases v with
    | inl _ => exact Nat.zero_le _
    | inr x₀ =>
      have h1 := AVLTree.eraseVisits_le_cachedHeight hinv.h1B_valid.heightConsistent
        (h1BKey ds.st.σB x₀)
      have h2 := hinv.h1B_valid.cachedHeight_le_two_mul_log
      have hcard : ds.h1B.elements.card ≤ nS + nT := by
        rw [hinv.h1B_elems]
        exact (Finset.card_image_le).trans ((card_b1Active_le _).trans (Nat.le_add_right _ _))
      have hlog : Nat.log 2 (ds.h1B.elements.card + 1) ≤ Nat.log 2 (nS + nT + 1) :=
        Nat.log_mono_right (Nat.add_le_add_right hcard 1)
      dsimp only [h1B_res]
      omega
  -- 4. Prove `h23` valid, elems, visits
  set xDel : Fin nS ⊕ Fin nT := Sum.swap v
  set kDel := h23KeyOn red ds.st.σR ds.st.σB xDel
  set t23_1 := ds.h23.erase kDel
  set visDel := AVLTree.eraseVisits kDel ds.h23 + 1
  set xIns : Fin nS ⊕ Fin nT := u'
  set h23_res :=
    if (e23Pair xIns).2 ∈ st₂.B' then
      let kIns := h23KeyOn red st₂.σR st₂.σB xIns
      (t23_1.insert kIns, visDel + (AVLTree.searchVisits kIns t23_1 + 1))
    else
      (t23_1, visDel)
  have hxDel_unique : ∀ x : Fin nS ⊕ Fin nT, (e23Pair x).2 = v ↔ x = xDel := by
    intro x
    cases x <;> cases v <;> simp [xDel]
  have hxIns_unique : ∀ x : Fin nS ⊕ Fin nT, (e23Pair x).1 = u' ↔ x = xIns := by
    intro x
    cases x <;> cases u' <;> simp [xIns]
  have ht23_1_valid : t23_1.Valid := AVLTree.valid_erase hinv.h23_valid kDel
  have ht23_1_elems : t23_1.elements =
      (e23Active ds.st.R' st₂.B').image (h23KeyOn red ds.st.σR ds.st.σB) := by
    rw [AVLTree.elements_erase hinv.h23_valid.ordered, hinv.h23_elems]
    ext k
    simp only [Finset.mem_erase, Finset.mem_image, mem_e23Active, st₂, exactSearchExtend_B']
    constructor
    · rintro ⟨hkne, x, ⟨hxR, hxB⟩, rfl⟩
      have hxne : x ≠ xDel := fun h => hkne (by subst h; rfl)
      have hsnd : (e23Pair x).2 ≠ v := fun h => hxne ((hxDel_unique x).mp h)
      exact ⟨x, ⟨hxR, hsnd, hxB⟩, rfl⟩
    · rintro ⟨x, ⟨hxR, hsnd, hxB⟩, rfl⟩
      have hxne : x ≠ xDel := fun h => hsnd ((hxDel_unique x).mpr h)
      exact ⟨fun h => hxne (h23KeyOn_inj red ds.st.σR ds.st.σB h), x, ⟨hxR, hxB⟩, rfl⟩
  have he23_congr : ∀ x ∈ e23Active ds.st.R' st₂.B',
      h23KeyOn red st₂.σR st₂.σB x = h23KeyOn red ds.st.σR ds.st.σB x := by
    intro x hx
    simp only [mem_e23Active, st₂, exactSearchExtend_B', Finset.mem_erase] at hx
    have hfst : (e23Pair x).1 ≠ u' := by
      intro h
      rw [h] at hx
      exact hu'_not_R' hx.1
    have hsnd : (e23Pair x).2 ≠ v := hx.2.1
    exact h23KeyOn_congr (by simp [st₂, hfst]) (by simp [st₂, hsnd])
  have ht23_2_valid : h23_res.1.Valid := by
    dsimp only [h23_res]
    split_ifs
    · exact AVLTree.valid_insert ht23_1_valid _
    · exact ht23_1_valid
  have ht23_2_elems : h23_res.1.elements =
      (e23Active st₂.R' st₂.B').image (h23KeyOn red st₂.σR st₂.σB) := by
    have ht23_1_congr : t23_1.elements =
        (e23Active ds.st.R' st₂.B').image (h23KeyOn red st₂.σR st₂.σB) := by
      rw [ht23_1_elems]
      exact (Finset.image_congr fun x hx => (he23_congr x hx).symm)
    have hact_split : e23Active st₂.R' st₂.B' =
        if (e23Pair xIns).2 ∈ st₂.B' then insert xIns (e23Active ds.st.R' st₂.B')
        else e23Active ds.st.R' st₂.B' := by
      split_ifs with hmem
      · ext x
        simp only [mem_e23Active, Finset.mem_insert, st₂, exactSearchExtend_R', hxIns_unique]
        constructor
        · rintro ⟨rfl | hxR, hxB⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxR, hxB⟩
        · rintro (rfl | ⟨hxR, hxB⟩)
          · exact ⟨Or.inl rfl, hmem⟩
          · exact ⟨Or.inr hxR, hxB⟩
      · ext x
        simp only [mem_e23Active, Finset.mem_insert, st₂, exactSearchExtend_R', hxIns_unique]
        constructor
        · rintro ⟨rfl | hxR, hxB⟩
          · exact absurd hxB hmem
          · exact ⟨hxR, hxB⟩
        · rintro ⟨hxR, hxB⟩
          exact ⟨Or.inr hxR, hxB⟩
    rw [hact_split]
    dsimp only [h23_res]
    split_ifs with hmem
    · rw [AVLTree.elements_insert, ht23_1_congr, Finset.image_insert]
    · exact ht23_1_congr
  have h23_vis_del : visDel ≤ 2 * Nat.log 2 (nS + nT + 1) + 1 := by
    have h1 := AVLTree.eraseVisits_le_cachedHeight hinv.h23_valid.heightConsistent kDel
    have h2 := hinv.h23_valid.cachedHeight_le_two_mul_log
    have hcard : ds.h23.elements.card ≤ nS + nT := by
      rw [hinv.h23_elems]
      exact (Finset.card_image_le).trans (card_e23Active_le _ _)
    have hlog : Nat.log 2 (ds.h23.elements.card + 1) ≤ Nat.log 2 (nS + nT + 1) :=
      Nat.log_mono_right (Nat.add_le_add_right hcard 1)
    dsimp only [visDel]
    omega
  have h23_vis_total : h23_res.2 ≤ 2 * (2 * Nat.log 2 (nS + nT + 1) + 1) := by
    dsimp only [h23_res]
    split_ifs
    · have h1 := AVLTree.searchVisits_le_cachedHeight ht23_1_valid.heightConsistent
        (h23KeyOn red st₂.σR st₂.σB xIns)
      have h2 := ht23_1_valid.cachedHeight_le_two_mul_log
      have hcard : t23_1.elements.card ≤ nS + nT := by
        rw [ht23_1_elems]
        exact (Finset.card_image_le).trans (card_e23Active_le _ _)
      have hlog : Nat.log 2 (t23_1.elements.card + 1) ≤ Nat.log 2 (nS + nT + 1) :=
        Nat.log_mono_right (Nat.add_le_add_right hcard 1)
      omega
    · exact h23_vis_del.trans (by omega)
  refine ⟨⟨hinv.red_cost, hsearch₂, hinv.mate, ?_, h1R_valid₂, h1R_elems₂,
    h1B_valid₂, h1B_elems₂, ht23_2_valid, ht23_2_elems⟩, rfl, ?_, ?_, rfl⟩
  · dsimp only [xIns]
    obtain ⟨R₀'', B₀'', σR₀₀', σB₀₀', σR₂, σB₂, hR₂, hB₂, hreach₂⟩ := hd1_reach₂
    refine ⟨R₀'', B₀'', σR₀₀', σB₀₀', σR₂, σB₂, hR₂, hB₂, ?_⟩
    cases v <;> cases u' <;> simpa [opsB, opsR] using hreach₂
  · dsimp only [xIns]
    cases v <;> cases u' <;> dsimp only <;> omega
  · omega

theorem exactDSExtend_spec {hnS : 0 < nS} {hnT : 0 < nT}
    {s : Fin nS → Point2D} {t : Fin nT → Point2D} {d1 : DynamicBCP nS nT s t}
    {d1Build d1Op : ℕ → ℕ} (hd1 : d1.HasCostBounds d1Build d1Op)
    {M : Finset (LeftV nS nT × RightV nS nT)} {ds : ExactDS nS nT s t d1}
    (hinv : ExactDSInv hnS hnT s t d1 M ds)
    {u u' : LeftV nS nT} {v : RightV nS nT}
    (hu : u ∈ ds.st.R') (hv : v ∈ ds.st.B')
    (hG : reductionGraph nS nT (u, v) = true)
    (hadm : ds.st.y u + ds.st.z v = reductionCost hnS hnT s t (u, v))
    (hmat : (u', v) ∈ M) :
    let ds₂ := exactDSExtend hnS hnT s t d1 ds u v u'
    ExactDSInv hnS hnT s t d1 M ds₂ ∧
    ds₂.d1BuildCost = ds.d1BuildCost ∧
    ds₂.d1OpCost ≤ ds.d1OpCost + 2 * d1Op (nS + nT) ∧
    ds₂.heapVisits ≤ ds.heapVisits + 4 * (2 * Nat.log 2 (nS + nT + 1) + 1) ∧
    ds₂.mateUpdates = ds.mateUpdates := by
  have hext := exactDSExtendOn_spec hinv hu hv hG hadm hmat
  refine ⟨hext.1, hext.2.1, ?_, hext.2.2.2.1, hext.2.2.2.2⟩
  dsimp only [exactDSExtend, exactDSExtendOn]
  cases v with
  | inl v₀ =>
    have hb := hd1.eraseB_le ds.d1State v₀
    cases u' with
    | inl u₀ =>
      have hr := hd1.insertR_le (d1.eraseB ds.d1State v₀).1 u₀
        ((exactSearchExtend ds.st u (Sum.inl v₀) (Sum.inl u₀)).σR (Sum.inl u₀))
      dsimp only
      omega
    | inr w₀ =>
      dsimp only
      omega
  | inr x₀ =>
    cases u' with
    | inl u₀ =>
      have hr := hd1.insertR_le ds.d1State u₀
        ((exactSearchExtend ds.st u (Sum.inr x₀) (Sum.inl u₀)).σR (Sum.inl u₀))
      dsimp only
      omega
    | inr w₀ =>
      dsimp only
      omega

theorem isMateTable_augment_of_isAugmentingPath
    {M : Finset (LeftV nS nT × RightV nS nT)} {mate : MateTable nS nT}
    (hm : IsMateTable M mate) (hM : IsMatching (reductionGraph nS nT) M)
    {p : List (LeftV nS nT × RightV nS nT)}
    (hp : IsAugmentingPath (reductionGraph nS nT) M p) :
    IsMateTable (augment M p.toFinset) (mate.updateEdges p) :=
  isMateTable_updateEdges hm hp.nodup_left hp.nodup_right (hp.compat_iff hM)

/-- Output of a single executed Hungarian search via `𝒟 = (𝒟₁, H₁ʳ, H₁ᵇ, H₂₃)` and `MateTable`. -/
structure ExactDSSearchResult (nS nT : ℕ) where
  /-- Resulting matching after the executed search/loop. -/
  M : Finset (LeftV nS nT × RightV nS nT)
  /-- Resulting left dual potentials `y`. -/
  y : LeftV nS nT → ℝ
  /-- Resulting right dual potentials `z`. -/
  z : RightV nS nT → ℝ
  /-- Resulting two-sided `O(1)` matching table. -/
  mate : MateTable nS nT
  /-- Number of forest-extension / augmentation steps executed. -/
  steps : ℕ
  /-- Accumulated `𝒟₁` build/preprocessing operation cost. -/
  d1BuildCost : ℕ
  /-- Accumulated `𝒟₁` update and query operation cost. -/
  d1OpCost : ℕ
  /-- Total number of `𝒟₁` updates and queries executed. -/
  d1Ops : ℕ
  /-- Accumulated `AVLTree` visit count across `H₁ʳ`, `H₁ᵇ`, and `H₂₃`. -/
  heapVisits : ℕ
  /-- Accumulated `MateTable` update count. -/
  mateUpdates : ℕ

/-- Inner loop of executed Hungarian search (`main.tex:529-554`) parameterized by precomputed
`ImplicitReduction` edge weights, using `exactDSQueryOn`, `mate.getR` (`O(1)`),
`exactDSDualAdjust`, `exactDSExtendOn`, and `mate.updateEdges`. -/
noncomputable def exactDSSearchLoopOn (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (red : ImplicitReduction nS nT)
    (d1 : DynamicBCP nS nT s t)
    (M : Finset (LeftV nS nT × RightV nS nT)) :
    ℕ → ExactDS nS nT s t d1 → ExactDSSearchResult nS nT
  | 0, ds =>
    ⟨M, ds.st.y, ds.st.z, ds.mate, 0,
      ds.d1BuildCost, ds.d1OpCost, ds.d1Ops, ds.heapVisits, ds.mateUpdates⟩
  | k + 1, ds =>
    let q := exactDSQueryOn red s t d1 ds
    let ds₀ : ExactDS nS nT s t d1 :=
      { ds with
        d1OpCost := ds.d1OpCost + q.d1Cost
        d1Ops := ds.d1Ops + 1
        heapVisits := ds.heapVisits + q.heapVis }
    match q.edge with
    | none =>
      ⟨M, ds₀.st.y, ds₀.st.z, ds₀.mate, 0,
        ds₀.d1BuildCost, ds₀.d1OpCost, ds₀.d1Ops, ds₀.heapVisits, ds₀.mateUpdates⟩
    | some eStar =>
      let δ := red.cost eStar - ds₀.st.y eStar.1 - ds₀.st.z eStar.2
      let ds₁ := exactDSDualAdjust ds₀ δ
      match ds₁.mate.getR eStar.2 with
      | some u' =>
        let ds₂ := exactDSExtendOn s t red d1 ds₁ eStar.1 eStar.2 u'
        let res := exactDSSearchLoopOn hnS hnT s t red d1 M k ds₂
        ⟨res.M, res.y, res.z, res.mate, res.steps + 1,
          res.d1BuildCost, res.d1OpCost, res.d1Ops, res.heapVisits, res.mateUpdates⟩
      | none =>
        let p := ds₁.st.path eStar.1 ++ [eStar]
        ⟨augment M p.toFinset, ds₁.st.y, ds₁.st.z, ds₁.mate.updateEdges p, 1,
          ds₁.d1BuildCost, ds₁.d1OpCost, ds₁.d1Ops, ds₁.heapVisits, ds₁.mateUpdates + p.length⟩

/-- Inner loop of executed Hungarian search (`main.tex:529-554`). -/
noncomputable def exactDSSearchLoop (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (d1 : DynamicBCP nS nT s t)
    (M : Finset (LeftV nS nT × RightV nS nT)) :
    ℕ → ExactDS nS nT s t d1 → ExactDSSearchResult nS nT :=
  exactDSSearchLoopOn hnS hnT s t (mkImplicitReduction hnS hnT s t) d1 M

private theorem exactDSSearchLoopOn_spec (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (red : ImplicitReduction nS nT)
    (d1 : DynamicBCP nS nT s t)
    {d1Build d1Op : ℕ → ℕ} (hd1 : d1.HasAmortizedCostBounds d1Build d1Op)
    (M : Finset (LeftV nS nT × RightV nS nT)) :
    ∀ (k : ℕ) (ds : ExactDS nS nT s t d1),
      ExactDSInvOn hnS hnT s t red d1 M ds →
      M.card < Fintype.card (LeftV nS nT) →
      ds.st.B'.card ≤ k →
      let res := exactDSSearchLoopOn hnS hnT s t red d1 M k ds
      IsTightMatching (reductionGraph nS nT) (reductionCost hnS hnT s t) res.y res.z res.M ∧
      IsMateTable res.M res.mate ∧
      M.card < res.M.card ∧
      res.steps ≤ ds.st.B'.card ∧
      res.d1Ops ≤ ds.d1Ops + 3 * res.steps ∧
      res.d1BuildCost + res.d1OpCost ≤ d1Build (nS + nT) + res.d1Ops * d1Op (nS + nT) ∧
      res.heapVisits ≤ ds.heapVisits + 7 * res.steps * (2 * Nat.log 2 (nS + nT + 1) + 1) ∧
      res.mateUpdates ≤ ds.mateUpdates + (nS + nT) := by
  intro k
  induction k with
  | zero =>
    intro ds hinv hcard hB
    have hne := crossingEdges_nonempty_of_not_perfect hinv.search hcard
    obtain ⟨e, he⟩ := hne
    have hBpos : 0 < ds.st.B'.card := Finset.card_pos.mpr ⟨e.2, (mem_crossingEdges.mp he).2.1⟩
    omega
  | succ k ih =>
    intro ds hinv hcard hB
    set q := exactDSQueryOn red s t d1 ds
    have hq := exactDSQueryOn_spec hinv
    set ds₀ : ExactDS nS nT s t d1 :=
      { ds with
        d1OpCost := ds.d1OpCost + q.d1Cost
        d1Ops := ds.d1Ops + 1
        heapVisits := ds.heapVisits + q.heapVis }
    have hd1_reach₀ : ∃ (R₀' : Finset (Fin nS)) (B₀' : Finset (Fin nT))
        (σR₀₀ : Fin nS → ℝ) (σB₀₀ : Fin nT → ℝ) (σR₀ : Fin nS → ℝ) (σB₀ : Fin nT → ℝ),
        (∀ u ∈ r0Active ds₀.st.R', σR₀ u = ds₀.st.σR (Sum.inl u)) ∧
        (∀ v ∈ b0Active ds₀.st.B', σB₀ v = ds₀.st.σB (Sum.inl v)) ∧
        d1.ValidReach R₀' B₀' σR₀₀ σB₀₀ ds₀.d1State
          (ds₀.d1BuildCost + ds₀.d1OpCost) ds₀.d1Ops
          (r0Active ds₀.st.R') (b0Active ds₀.st.B') σR₀ σB₀ := by
      obtain ⟨R₀', B₀', σR₀₀, σB₀₀, σR₀, σB₀, hσR, hσB, hreach⟩ := hinv.d1_reach
      refine ⟨R₀', B₀', σR₀₀, σB₀₀, σR₀, σB₀, hσR, hσB, ?_⟩
      have hcost_eq : ds₀.d1BuildCost + ds₀.d1OpCost =
          (ds.d1BuildCost + ds.d1OpCost) + (d1.queryMin ds.d1State).2 := by
        dsimp only [ds₀, q]
        rw [exactDSQueryOn_d1Cost, Nat.add_assoc]
      rw [hcost_eq]
      exact hreach.queryMin
    have hinv₀ : ExactDSInvOn hnS hnT s t red d1 M ds₀ :=
      { red_cost := hinv.red_cost
        search := hinv.search
        mate := hinv.mate
        d1_reach := hd1_reach₀
        h1R_valid := hinv.h1R_valid
        h1R_elems := hinv.h1R_elems
        h1B_valid := hinv.h1B_valid
        h1B_elems := hinv.h1B_elems
        h23_valid := hinv.h23_valid
        h23_elems := hinv.h23_elems }
    cases hqe : q.edge with
    | none =>
      exfalso
      have hne := crossingEdges_nonempty_of_not_perfect hinv.search hcard
      have hempty := hq.2.1 hqe
      rw [hempty] at hne
      exact Finset.not_nonempty_empty hne
    | some eStar =>
      have ⟨heStar_mem, heStar_min⟩ := hq.2.2 eStar hqe
      have hcross := mem_crossingEdges.mp heStar_mem
      set δ := red.cost eStar - ds₀.st.y eStar.1 - ds₀.st.z eStar.2
      have hδ_eq : δ = reductionCost hnS hnT s t eStar - ds.st.y eStar.1 - ds.st.z eStar.2 := by
        simp [δ, ds₀, hinv.red_cost]
      have hδ_nonneg : 0 ≤ δ := by
        have hf := (isTightMatching_iff.mp hinv.search.tight).2.1 eStar.1 eStar.2 hcross.2.2
        rw [hδ_eq]
        linarith
      have hδ_le : ∀ e ∈ crossingEdges nS nT ds₀.st.R' ds₀.st.B',
          δ ≤ reductionCost hnS hnT s t e - ds₀.st.y e.1 - ds₀.st.z e.2 := by
        intro e he
        have he' := mem_crossingEdges.mp he
        have hw := heStar_min e he
        dsimp only at hw
        have hslack_star := exactSearch_slack_eq hinv.search hcross.1 hcross.2.1
        have hslack_e := exactSearch_slack_eq hinv.search he'.1 he'.2.1
        rw [hδ_eq]
        change reductionCost hnS hnT s t eStar - ds.st.y eStar.1 - ds.st.z eStar.2 ≤
          reductionCost hnS hnT s t e - ds.st.y e.1 - ds.st.z e.2
        linarith
      set ds₁ := exactDSDualAdjust ds₀ δ
      have hinv₁ : ExactDSInvOn hnS hnT s t red d1 M ds₁ :=
        exactDSDualAdjustOn_inv hinv₀ hδ_nonneg hδ_le
      have heStarR : eStar.1 ∈ ds₁.st.R' := by simpa [ds₁, ds₀] using hcross.1
      have heStarB : eStar.2 ∈ ds₁.st.B' := by simpa [ds₁, ds₀] using hcross.2.1
      have hadm : ds₁.st.y eStar.1 + ds₁.st.z eStar.2 = reductionCost hnS hnT s t eStar := by
        simp only [ds₁, exactDSDualAdjust_st, ds₀, exactSearchDualAdjust_y,
          exactSearchDualAdjust_z, hcross.1, hcross.2.1, not_true_eq_false, ↓reduceIte]
        rw [hδ_eq]
        linarith
      cases hmateR : ds₁.mate.getR eStar.2 with
      | some u' =>
        have hu'_mat : (u', eStar.2) ∈ M := hinv₁.mate.some_mem hmateR
        set ds₂ := exactDSExtendOn s t red d1 ds₁ eStar.1 eStar.2 u'
        have hext := exactDSExtendOn_spec hinv₁ heStarR heStarB hcross.2.2 hadm hu'_mat
        have hB₂ : ds₂.st.B'.card = ds.st.B'.card - 1 := by
          simpa [ds₂, exactDSExtendOn, ds₁, exactDSDualAdjust_st, ds₀,
            exactSearchExtend_B'] using Finset.card_erase_of_mem hcross.2.1
        have hBpos : 0 < ds.st.B'.card := Finset.card_pos.mpr ⟨eStar.2, hcross.2.1⟩
        have hrec := ih ds₂ hext.1 hcard (by omega)
        set res := exactDSSearchLoopOn hnS hnT s t red d1 M k ds₂
        have hres_eq : exactDSSearchLoopOn hnS hnT s t red d1 M (k + 1) ds =
            ⟨res.M, res.y, res.z, res.mate, res.steps + 1,
              res.d1BuildCost, res.d1OpCost, res.d1Ops, res.heapVisits, res.mateUpdates⟩ := by
          dsimp only [exactDSSearchLoopOn]
          split
          · rename_i heq; exact absurd (hqe.symm.trans heq) (by simp)
          · rename_i e' heq
            have he_eq : e' = eStar := Option.some.inj (heq.symm.trans hqe)
            subst he_eq
            split
            · rename_i u'' hu''
              have hu_eq : u'' = u' := Option.some.inj (hu''.symm.trans hmateR)
              subst hu_eq
              rfl
            · rename_i hu''
              exact absurd (hmateR.symm.trans hu'') (by simp)
        rw [hres_eq]
        dsimp only
        refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, ?_, ?_, hrec.2.2.2.2.2.1, ?_, ?_⟩
        · omega
        · have h1 : res.d1Ops ≤ ds₂.d1Ops + 3 * res.steps := hrec.2.2.2.2.1
          have h2 : ds₂.d1Ops ≤ ds.d1Ops + 1 + 2 := by
            simpa [ds₁, ds₀] using hext.2.2.1
          omega
        · have h1 : res.heapVisits ≤
              ds₂.heapVisits + 7 * res.steps * (2 * Nat.log 2 (nS + nT + 1) + 1) :=
            hrec.2.2.2.2.2.2.1
          have h2 : ds₂.heapVisits ≤
              ds.heapVisits + q.heapVis + 4 * (2 * Nat.log 2 (nS + nT + 1) + 1) := by
            simpa [ds₁, ds₀] using hext.2.2.2.1
          have h3 : q.heapVis ≤ 3 * (2 * Nat.log 2 (nS + nT + 1) + 1) := hq.1
          have hmul : 7 * (res.steps + 1) * (2 * Nat.log 2 (nS + nT + 1) + 1) =
              7 * res.steps * (2 * Nat.log 2 (nS + nT + 1) + 1) +
                7 * (2 * Nat.log 2 (nS + nT + 1) + 1) := by ring
          omega
        · have h1 : res.mateUpdates ≤ ds₂.mateUpdates + (nS + nT) := hrec.2.2.2.2.2.2.2
          have h2 : ds₂.mateUpdates = ds.mateUpdates := by
            simpa [ds₁, ds₀] using hext.2.2.2.2
          omega
      | none =>
        have hv_free : eStar.2 ∉ matchedRight M := hinv₁.mate.none_not_mem hmateR
        have haug :=
          exactSearchAugment_spec hinv₁.search heStarR heStarB hv_free hcross.2.2 hadm
        have hmate_aug : IsMateTable (augment M (ds₁.st.path eStar.1 ++ [eStar]).toFinset)
            (ds₁.mate.updateEdges (ds₁.st.path eStar.1 ++ [eStar])) :=
          isMateTable_augment_of_isAugmentingPath hinv₁.mate
            (isTightMatching_iff.mp hinv₁.search.tight).1 haug.1
        have hp_len : (ds₁.st.path eStar.1 ++ [eStar]).length ≤ nS + nT := by
          have hnd := haug.1.nodup_left
          have hcardL : ((ds₁.st.path eStar.1 ++ [eStar]).map Prod.fst).length ≤
              Fintype.card (LeftV nS nT) := by
            have := hnd.length_le_card
            simpa using this
          rw [List.length_map, card_leftV] at hcardL
          exact hcardL
        have hBpos : 0 < ds.st.B'.card := Finset.card_pos.mpr ⟨eStar.2, hcross.2.1⟩
        have hres_eq : exactDSSearchLoopOn hnS hnT s t red d1 M (k + 1) ds =
            let p := ds₁.st.path eStar.1 ++ [eStar]
            ⟨augment M p.toFinset, ds₁.st.y, ds₁.st.z, ds₁.mate.updateEdges p, 1,
              ds₁.d1BuildCost, ds₁.d1OpCost, ds₁.d1Ops, ds₁.heapVisits,
              ds₁.mateUpdates + p.length⟩ := by
          dsimp only [exactDSSearchLoopOn]
          split
          · rename_i heq; exact absurd (hqe.symm.trans heq) (by simp)
          · rename_i e' heq
            have he_eq : e' = eStar := Option.some.inj (heq.symm.trans hqe)
            subst he_eq
            split
            · rename_i u'' hu''
              exact absurd (hmateR.symm.trans hu'') (by simp)
            · rfl
        rw [hres_eq]
        dsimp only
        obtain ⟨R₀', B₀', σR₀₀, σB₀₀, σR₀, σB₀, _, _, hreach₁⟩ := hinv₁.d1_reach
        have hamort := hd1.le hreach₁
        refine ⟨haug.2.1, hmate_aug, haug.2.2, hBpos, ?_, hamort, ?_, ?_⟩
        · simp only [ds₁, ds₀, exactDSDualAdjust_d1Ops]
          omega
        · have hq1 : q.heapVis ≤ 3 * (2 * Nat.log 2 (nS + nT + 1) + 1) := hq.1
          simp only [ds₁, ds₀, exactDSDualAdjust_heapVisits]
          omega
        · have hp' : ((exactDSDualAdjust ds₀ δ).st.path eStar.1 ++ [eStar]).length ≤ nS + nT :=
            hp_len
          dsimp only [ds₀] at hp'
          simp only [ds₁, ds₀, exactDSDualAdjust_mateUpdates]
          omega

/-- One complete executed Hungarian search via `ExactDS` on `red`, taking at most `nS + nT`
steps. -/
noncomputable def exactDSHungarianSearchOn (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (red : ImplicitReduction nS nT)
    (d1 : DynamicBCP nS nT s t) (M : Finset (LeftV nS nT × RightV nS nT))
    (y : LeftV nS nT → ℝ) (z : RightV nS nT → ℝ) (mate : MateTable nS nT) :
    ExactDSSearchResult nS nT :=
  exactDSSearchLoopOn hnS hnT s t red d1 M (nS + nT)
    (exactDSSearchInitOn s t d1 red y z M mate)

/-- One complete executed Hungarian search via `ExactDS`, taking at most `nS + nT` steps. -/
noncomputable def exactDSHungarianSearch (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (d1 : DynamicBCP nS nT s t)
    (M : Finset (LeftV nS nT × RightV nS nT))
    (y : LeftV nS nT → ℝ) (z : RightV nS nT → ℝ) (mate : MateTable nS nT) :
    ExactDSSearchResult nS nT :=
  exactDSHungarianSearchOn hnS hnT s t (mkImplicitReduction hnS hnT s t) d1 M y z mate

theorem exactDSHungarianSearchOn_spec (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (red : ImplicitReduction nS nT)
    (hred : red.cost = reductionCost hnS hnT s t) (d1 : DynamicBCP nS nT s t)
    {d1Build d1Op : ℕ → ℕ} (hd1 : d1.HasAmortizedCostBounds d1Build d1Op)
    {M : Finset (LeftV nS nT × RightV nS nT)} {y : LeftV nS nT → ℝ} {z : RightV nS nT → ℝ}
    {mate : MateTable nS nT}
    (htight : IsTightMatching (reductionGraph nS nT) (reductionCost hnS hnT s t) y z M)
    (hmate : IsMateTable M mate)
    (hcard : M.card < Fintype.card (LeftV nS nT)) :
    let res := exactDSHungarianSearchOn hnS hnT s t red d1 M y z mate
    IsTightMatching (reductionGraph nS nT) (reductionCost hnS hnT s t) res.y res.z res.M ∧
    IsMateTable res.M res.mate ∧
    M.card < res.M.card ∧
    res.steps ≤ nS + nT ∧
    res.d1Ops ≤ 3 * res.steps ∧
    res.d1BuildCost + res.d1OpCost ≤ d1Build (nS + nT) + 3 * res.steps * d1Op (nS + nT) ∧
    res.heapVisits ≤
      (2 * (nS + nT) + 7 * res.steps) * (2 * Nat.log 2 (nS + nT + 1) + 1) ∧
    res.mateUpdates ≤ nS + nT := by
  have hinit := exactDSSearchInitOn_spec hnS hnT s t d1 hred htight hmate
  have hB : (exactDSSearchInitOn s t d1 red y z M mate).st.B'.card = nS + nT := by
    rw [exactDSSearchInitOn_B', Finset.card_univ]
    exact card_rightV nS nT
  have hloop := exactDSSearchLoopOn_spec hnS hnT s t red d1 hd1 M (nS + nT)
    (exactDSSearchInitOn s t d1 red y z M mate) hinit.1 hcard hB.le
  dsimp only [exactDSHungarianSearchOn]
  have hops : (exactDSSearchLoopOn hnS hnT s t red d1 M (nS + nT)
      (exactDSSearchInitOn s t d1 red y z M mate)).d1Ops ≤
      3 * (exactDSSearchLoopOn hnS hnT s t red d1 M (nS + nT)
        (exactDSSearchInitOn s t d1 red y z M mate)).steps := by
    have := hloop.2.2.2.2.1
    rw [hinit.2.2.1] at this
    simpa using this
  refine ⟨hloop.1, hloop.2.1, hloop.2.2.1, hB ▸ hloop.2.2.2.1, hops, ?_, ?_, ?_⟩
  · have hsum := hloop.2.2.2.2.2.1
    have hmul : (exactDSSearchLoopOn hnS hnT s t red d1 M (nS + nT)
          (exactDSSearchInitOn s t d1 red y z M mate)).d1Ops * d1Op (nS + nT) ≤
        (3 * (exactDSSearchLoopOn hnS hnT s t red d1 M (nS + nT)
          (exactDSSearchInitOn s t d1 red y z M mate)).steps) * d1Op (nS + nT) :=
      Nat.mul_le_mul_right _ hops
    exact hsum.trans (Nat.add_le_add_left hmul _)
  · have h1 := hloop.2.2.2.2.2.2.1
    have h2 := hinit.2.2.2.1
    calc (exactDSSearchLoopOn hnS hnT s t red d1 M (nS + nT)
            (exactDSSearchInitOn s t d1 red y z M mate)).heapVisits
        ≤ 2 * (nS + nT) * (2 * Nat.log 2 (nS + nT + 1) + 1) +
            7 * (exactDSSearchLoopOn hnS hnT s t red d1 M (nS + nT)
              (exactDSSearchInitOn s t d1 red y z M mate)).steps *
              (2 * Nat.log 2 (nS + nT + 1) + 1) := by omega
      _ = (2 * (nS + nT) + 7 * (exactDSSearchLoopOn hnS hnT s t red d1 M (nS + nT)
              (exactDSSearchInitOn s t d1 red y z M mate)).steps) *
            (2 * Nat.log 2 (nS + nT + 1) + 1) := by ring
  · have := hloop.2.2.2.2.2.2.2
    rw [hinit.2.2.2.2] at this
    simpa using this

theorem exactDSHungarianSearch_spec (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (d1 : DynamicBCP nS nT s t)
    {d1Build d1Op : ℕ → ℕ} (hd1 : d1.HasAmortizedCostBounds d1Build d1Op)
    {M : Finset (LeftV nS nT × RightV nS nT)} {y : LeftV nS nT → ℝ} {z : RightV nS nT → ℝ}
    {mate : MateTable nS nT}
    (htight : IsTightMatching (reductionGraph nS nT) (reductionCost hnS hnT s t) y z M)
    (hmate : IsMateTable M mate)
    (hcard : M.card < Fintype.card (LeftV nS nT)) :
    let res := exactDSHungarianSearch hnS hnT s t d1 M y z mate
    IsTightMatching (reductionGraph nS nT) (reductionCost hnS hnT s t) res.y res.z res.M ∧
    IsMateTable res.M res.mate ∧
    M.card < res.M.card ∧
    res.steps ≤ nS + nT ∧
    res.d1BuildCost + res.d1OpCost ≤ d1Build (nS + nT) + 3 * res.steps * d1Op (nS + nT) ∧
    res.heapVisits ≤
      (2 * (nS + nT) + 7 * res.steps) * (2 * Nat.log 2 (nS + nT + 1) + 1) ∧
    res.mateUpdates ≤ nS + nT := by
  have h := exactDSHungarianSearchOn_spec hnS hnT s t (mkImplicitReduction hnS hnT s t)
    (mkImplicitReduction_cost_eq hnS hnT s t) d1 hd1 htight hmate hcard
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

/-- Outer loop of the executed exact Hungarian algorithm parameterized by `red`. -/
noncomputable def exactDSHungarianLoopOn (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (red : ImplicitReduction nS nT)
    (d1 : DynamicBCP nS nT s t) :
    ℕ → ExactDSSearchResult nS nT → ExactDSSearchResult nS nT
  | 0, acc => acc
  | k + 1, acc =>
    if acc.M.card < Fintype.card (LeftV nS nT) then
      let r := exactDSHungarianSearchOn hnS hnT s t red d1 acc.M acc.y acc.z acc.mate
      exactDSHungarianLoopOn hnS hnT s t red d1 k
        ⟨r.M, r.y, r.z, r.mate, acc.steps + r.steps,
          acc.d1BuildCost + r.d1BuildCost, acc.d1OpCost + r.d1OpCost, acc.d1Ops + r.d1Ops,
          acc.heapVisits + r.heapVisits, acc.mateUpdates + r.mateUpdates⟩
    else
      acc

/-- Outer loop of the executed exact Hungarian algorithm: runs up to `k` searches via `ExactDS`. -/
noncomputable def exactDSHungarianLoop (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (d1 : DynamicBCP nS nT s t) :
    ℕ → ExactDSSearchResult nS nT → ExactDSSearchResult nS nT :=
  exactDSHungarianLoopOn hnS hnT s t (mkImplicitReduction hnS hnT s t) d1

private theorem exactDSHungarianLoopOn_spec (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (red : ImplicitReduction nS nT)
    (hred : red.cost = reductionCost hnS hnT s t) (d1 : DynamicBCP nS nT s t)
    {d1Build d1Op : ℕ → ℕ} (hd1 : d1.HasAmortizedCostBounds d1Build d1Op) :
    ∀ (k : ℕ) (acc : ExactDSSearchResult nS nT),
      IsTightMatching (reductionGraph nS nT) (reductionCost hnS hnT s t) acc.y acc.z acc.M →
      IsMateTable acc.M acc.mate →
      Fintype.card (LeftV nS nT) - acc.M.card ≤ k →
      let res := exactDSHungarianLoopOn hnS hnT s t red d1 k acc
      IsTightMatching (reductionGraph nS nT) (reductionCost hnS hnT s t) res.y res.z res.M ∧
      IsMateTable res.M res.mate ∧
      res.M.card = Fintype.card (LeftV nS nT) ∧
      res.steps ≤ acc.steps + k * (nS + nT) ∧
      res.d1BuildCost + res.d1OpCost ≤ acc.d1BuildCost + acc.d1OpCost +
        k * d1Build (nS + nT) + 3 * (res.steps - acc.steps) * d1Op (nS + nT) ∧
      res.heapVisits ≤ acc.heapVisits +
        (2 * k * (nS + nT) + 7 * (res.steps - acc.steps)) *
          (2 * Nat.log 2 (nS + nT + 1) + 1) ∧
      res.mateUpdates ≤ acc.mateUpdates + k * (nS + nT) ∧
      acc.steps ≤ res.steps := by
  intro k
  induction k with
  | zero =>
    intro acc htight hmate hrem
    have hle : acc.M.card ≤ Fintype.card (LeftV nS nT) :=
      (isTightMatching_iff.mp htight).1.card_le_card_left
    simp only [exactDSHungarianLoopOn, zero_mul, add_zero, Nat.sub_self, mul_zero]
    exact ⟨htight, hmate, by omega, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
  | succ k ih =>
    intro acc htight hmate hrem
    simp only [exactDSHungarianLoopOn]
    split_ifs with hlt
    · have hs := exactDSHungarianSearchOn_spec hnS hnT s t red hred d1 hd1 htight hmate hlt
      set r := exactDSHungarianSearchOn hnS hnT s t red d1 acc.M acc.y acc.z acc.mate
      have hrec := ih ⟨r.M, r.y, r.z, r.mate, acc.steps + r.steps,
        acc.d1BuildCost + r.d1BuildCost, acc.d1OpCost + r.d1OpCost, acc.d1Ops + r.d1Ops,
        acc.heapVisits + r.heapVisits, acc.mateUpdates + r.mateUpdates⟩ hs.1 hs.2.1 (by
          dsimp only; omega)
      set res := exactDSHungarianLoopOn hnS hnT s t red d1 k
        ⟨r.M, r.y, r.z, r.mate, acc.steps + r.steps,
          acc.d1BuildCost + r.d1BuildCost, acc.d1OpCost + r.d1OpCost, acc.d1Ops + r.d1Ops,
          acc.heapVisits + r.heapVisits, acc.mateUpdates + r.mateUpdates⟩
      have hsteps_ge : acc.steps + r.steps ≤ res.steps := hrec.2.2.2.2.2.2.2
      have hsub_eq : res.steps - (acc.steps + r.steps) + r.steps = res.steps - acc.steps := by
        omega
      refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, ?_, ?_, ?_, ?_, by omega⟩
      · calc res.steps ≤ acc.steps + r.steps + k * (nS + nT) := hrec.2.2.2.1
          _ ≤ acc.steps + (nS + nT) + k * (nS + nT) := by linarith [hs.2.2.2.1]
          _ = acc.steps + (k + 1) * (nS + nT) := by ring
      · calc res.d1BuildCost + res.d1OpCost
            ≤ (acc.d1BuildCost + r.d1BuildCost) + (acc.d1OpCost + r.d1OpCost) +
                k * d1Build (nS + nT) +
                3 * (res.steps - (acc.steps + r.steps)) * d1Op (nS + nT) := hrec.2.2.2.2.1
          _ = acc.d1BuildCost + acc.d1OpCost + (r.d1BuildCost + r.d1OpCost) +
                k * d1Build (nS + nT) +
                3 * (res.steps - (acc.steps + r.steps)) * d1Op (nS + nT) := by ring
          _ ≤ acc.d1BuildCost + acc.d1OpCost +
                (d1Build (nS + nT) + 3 * r.steps * d1Op (nS + nT)) +
                k * d1Build (nS + nT) +
                3 * (res.steps - (acc.steps + r.steps)) * d1Op (nS + nT) := by
              linarith [hs.2.2.2.2.2.1]
          _ = acc.d1BuildCost + acc.d1OpCost + (k + 1) * d1Build (nS + nT) +
                3 * (res.steps - (acc.steps + r.steps) + r.steps) * d1Op (nS + nT) := by ring
          _ = acc.d1BuildCost + acc.d1OpCost + (k + 1) * d1Build (nS + nT) +
                3 * (res.steps - acc.steps) * d1Op (nS + nT) := by rw [hsub_eq]
      · set L := 2 * Nat.log 2 (nS + nT + 1) + 1
        calc res.heapVisits
            ≤ acc.heapVisits + r.heapVisits +
                (2 * k * (nS + nT) + 7 * (res.steps - (acc.steps + r.steps))) * L :=
              hrec.2.2.2.2.2.1
          _ ≤ acc.heapVisits + (2 * (nS + nT) + 7 * r.steps) * L +
                (2 * k * (nS + nT) + 7 * (res.steps - (acc.steps + r.steps))) * L := by
              linarith [hs.2.2.2.2.2.2.1]
          _ = acc.heapVisits +
                (2 * (k + 1) * (nS + nT) + 7 * (res.steps - (acc.steps + r.steps) + r.steps)) *
                  L := by ring
          _ = acc.heapVisits + (2 * (k + 1) * (nS + nT) + 7 * (res.steps - acc.steps)) * L := by
              rw [hsub_eq]
      · calc res.mateUpdates ≤ acc.mateUpdates + r.mateUpdates + k * (nS + nT) :=
            hrec.2.2.2.2.2.2.1
          _ ≤ acc.mateUpdates + (nS + nT) + k * (nS + nT) := by linarith [hs.2.2.2.2.2.2.2]
          _ = acc.mateUpdates + (k + 1) * (nS + nT) := by ring
    · have hle : acc.M.card ≤ Fintype.card (LeftV nS nT) :=
        (isTightMatching_iff.mp htight).1.card_le_card_left
      refine ⟨htight, hmate, by omega, Nat.le_add_right _ _, ?_, ?_, ?_, le_rfl⟩
      · simp only [Nat.sub_self, mul_zero, zero_mul, add_zero]
        exact Nat.le_add_right _ _
      · simp only [Nat.sub_self, mul_zero, add_zero]
        exact Nat.le_add_right _ _
      · exact Nat.le_add_right _ _

/-- Executed Exact Hungarian Algorithm on precomputed `ImplicitReduction` edge costs
(`main.tex:503-554`). -/
noncomputable def exactDSHungarianOn (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (red : ImplicitReduction nS nT)
    (d1 : DynamicBCP nS nT s t) :
    ExactDSSearchResult nS nT :=
  exactDSHungarianLoopOn hnS hnT s t red d1 (nS + nT)
    ⟨∅, fun _ => 0, fun _ => 0, MateTable.empty nS nT, 0, 0, 0, 0, 0, 0⟩

/-- **Executed Exact Hungarian Algorithm on `I`** (`main.tex:503-554`): starts from
`M = ∅`, `y = 0`, `z = 0`, `MateTable.empty`, and runs up to `nS + nT` searches using `ExactDS`. -/
noncomputable def exactDSHungarian (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (d1 : DynamicBCP nS nT s t) :
    ExactDSSearchResult nS nT :=
  exactDSHungarianOn hnS hnT s t (mkImplicitReduction hnS hnT s t) d1

/-- **Executed Exact Hungarian Algorithm wired to `PlanarNN`** (`main.tex:485-486, 503-554`):
builds `red` using `nnS` and `nnT` and runs `exactDSHungarianOn` over those executed weights. -/
noncomputable def exactDSHungarianWithNN (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D)
    (nnS : PlanarNN hnS s) (nnT : PlanarNN hnT t) (d1 : DynamicBCP nS nT s t) :
    ExactDSSearchResult nS nT :=
  exactDSHungarianOn hnS hnT s t (mkImplicitReductionWithNN nnS nnT).1 d1

/-- Total executed work charge of `exactDSHungarianWithNN`: executed `PlanarNN` reduction setup
`(mkImplicitReductionWithNN nnS nnT).2` plus the executed `𝒟₁` build/operation costs, `AVLTree`
heap visits, and `MateTable` updates recorded directly by `exactDSHungarianWithNN`. -/
noncomputable def exactDSChargeTotalWithNN (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D)
    (nnS : PlanarNN hnS s) (nnT : PlanarNN hnT t) (d1 : DynamicBCP nS nT s t) : ℕ :=
  let r := mkImplicitReductionWithNN nnS nnT
  let res := exactDSHungarianOn hnS hnT s t r.1 d1
  r.2 + res.d1BuildCost + res.d1OpCost + res.heapVisits + res.mateUpdates

/-- Total executed work charge of `exactDSHungarian`: Voronoi/Kirkpatrick reduction setup
(`nnChargeTotal`) plus the executed `𝒟₁` build/operation costs, `AVLTree` heap visits, and
`MateTable` updates recorded directly by `exactDSHungarian`. -/
noncomputable def exactDSChargeTotal (prepCost queryCost : ℕ → ℕ)
    {nS nT : ℕ} (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (d1 : DynamicBCP nS nT s t) : ℕ :=
  let res := exactDSHungarian hnS hnT s t d1
  nnChargeTotal prepCost queryCost nS nT +
    res.d1BuildCost + res.d1OpCost + res.heapVisits + res.mateUpdates

/-- Post-condition bundle for `exactDSHungarianOn`, `exactDSHungarianWithNN`, and
`exactDSHungarian` under `d1.HasAmortizedCostBounds`. -/
abbrev ExactDSHungarianSpec {nS nT : ℕ} (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D)
    (d1Build d1Op : ℕ → ℕ) (res : ExactDSSearchResult nS nT) : Prop :=
  IsMinCostPerfectMatching (reductionGraph nS nT) (reductionCost hnS hnT s t) res.M ∧
  IsMateTable res.M res.mate ∧
  res.steps ≤ (nS + nT) ^ 2 ∧
  res.d1BuildCost + res.d1OpCost ≤
    (nS + nT) * d1Build (nS + nT) + 3 * res.steps * d1Op (nS + nT) ∧
  res.heapVisits ≤
    (2 * (nS + nT) ^ 2 + 7 * res.steps) * (2 * Nat.log 2 (nS + nT + 1) + 1) ∧
  res.mateUpdates ≤ (nS + nT) ^ 2

/-- **Correctness & amortized executed cost bounds of `exactDSHungarianOn`**: returns a
minimum-cost perfect matching of `I` in at most `(nS + nT)²` steps under
`d1.HasAmortizedCostBounds`. -/
theorem exactDSHungarianOn_correct (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (red : ImplicitReduction nS nT)
    (hred : red.cost = reductionCost hnS hnT s t) (d1 : DynamicBCP nS nT s t)
    {d1Build d1Op : ℕ → ℕ} (hd1 : d1.HasAmortizedCostBounds d1Build d1Op) :
    ExactDSHungarianSpec hnS hnT s t d1Build d1Op
      (exactDSHungarianOn hnS hnT s t red d1) := by
  have hinit : IsTightMatching (reductionGraph nS nT) (reductionCost hnS hnT s t)
      (fun _ => 0) (fun _ => 0) ∅ := by
    rw [isTightMatching_iff]
    refine ⟨⟨by simp, by simp, by simp⟩, fun u v _ => ?_, by simp⟩
    simpa using reductionCost_nonneg hnS hnT s t (u, v)
  have hspec := exactDSHungarianLoopOn_spec hnS hnT s t red hred d1 hd1 (nS + nT)
    ⟨∅, fun _ => 0, fun _ => 0, MateTable.empty nS nT, 0, 0, 0, 0, 0, 0⟩
    hinit (isMateTable_empty nS nT) (by simp)
  refine ⟨isMinCostPerfectMatching_of_tightMatching
    (isPerfectMatching_of_card_eq (isTightMatching_iff.mp hspec.1).1 hspec.2.2.1) hspec.1,
    hspec.2.1, ?_, ?_, ?_, ?_⟩
  · simpa [exactDSHungarianOn, sq] using hspec.2.2.2.1
  · simpa [exactDSHungarianOn] using hspec.2.2.2.2.1
  · simpa [exactDSHungarianOn, sq, mul_assoc] using hspec.2.2.2.2.2.1
  · simpa [exactDSHungarianOn, sq] using hspec.2.2.2.2.2.2.1

/-- **Correctness & amortized executed cost bounds of `exactDSHungarianWithNN`**. -/
theorem exactDSHungarianWithNN_correct (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D)
    (nnS : PlanarNN hnS s) (nnT : PlanarNN hnT t) (d1 : DynamicBCP nS nT s t)
    {d1Build d1Op : ℕ → ℕ} (hd1 : d1.HasAmortizedCostBounds d1Build d1Op) :
    ExactDSHungarianSpec hnS hnT s t d1Build d1Op
      (exactDSHungarianWithNN hnS hnT s t nnS nnT d1) :=
  exactDSHungarianOn_correct hnS hnT s t (mkImplicitReductionWithNN nnS nnT).1
    (mkImplicitReductionWithNN_cost_eq nnS nnT) d1 hd1

/-- **Correctness & amortized executed cost bounds of `exactDSHungarian`**: returns a
minimum-cost perfect matching of `I` in at most `(nS + nT)²` steps, with explicit executed
counter bounds under `d1.HasAmortizedCostBounds`. -/
theorem exactDSHungarian_correct (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (d1 : DynamicBCP nS nT s t)
    {d1Build d1Op : ℕ → ℕ} (hd1 : d1.HasAmortizedCostBounds d1Build d1Op) :
    ExactDSHungarianSpec hnS hnT s t d1Build d1Op
      (exactDSHungarian hnS hnT s t d1) :=
  exactDSHungarianOn_correct hnS hnT s t (mkImplicitReduction hnS hnT s t)
    (mkImplicitReduction_cost_eq hnS hnT s t) d1 hd1

/-- Executed exact many-to-many matching extracted from `exactDSHungarianWithNN` (indexed form). -/
noncomputable def exactDSManyToManyIdxWithNN (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D)
    (nnS : PlanarNN hnS s) (nnT : PlanarNN hnT t) (d1 : DynamicBCP nS nT s t) :
    Finset (Fin nS × Fin nT) :=
  perfectToManyToManyIdx hnS hnT s t (exactDSHungarianWithNN hnS hnT s t nnS nnT d1).M

/-- Executed exact many-to-many matching extracted from `exactDSHungarian` (indexed form). -/
noncomputable def exactDSManyToManyIdx (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (d1 : DynamicBCP nS nT s t) :
    Finset (Fin nS × Fin nT) :=
  perfectToManyToManyIdx hnS hnT s t (exactDSHungarian hnS hnT s t d1).M

theorem exactDSManyToManyIdx_correct (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (d1 : DynamicBCP nS nT s t)
    {d1Build d1Op : ℕ → ℕ} (hd1 : d1.HasAmortizedCostBounds d1Build d1Op) :
    IsMinCostManyToManyIdx s t (exactDSManyToManyIdx hnS hnT s t d1) :=
  isMinCostManyToManyIdx_of_minCostPerfect hnS hnT s t
    (exactDSHungarian_correct hnS hnT s t d1 hd1).1

/-- Executed exact many-to-many matching for `S, T : Finset Point2D` wired to `PlanarNN`. -/
noncomputable def exactDSManyToManyWithNN (S T : Finset Point2D) (hS : S.Nonempty) (hT : T.Nonempty)
    (nnS : PlanarNN hS.card_pos (finsetPoints S))
    (nnT : PlanarNN hT.card_pos (finsetPoints T))
    (d1 : DynamicBCP S.card T.card (finsetPoints S) (finsetPoints T)) :
    Finset (Point2D × Point2D) :=
  idxToFinsetMatching S T
    (exactDSManyToManyIdxWithNN hS.card_pos hT.card_pos
      (finsetPoints S) (finsetPoints T) nnS nnT d1)

theorem exactDSManyToManyWithNN_correct (S T : Finset Point2D) (hS : S.Nonempty) (hT : T.Nonempty)
    (nnS : PlanarNN hS.card_pos (finsetPoints S))
    (nnT : PlanarNN hT.card_pos (finsetPoints T))
    (d1 : DynamicBCP S.card T.card (finsetPoints S) (finsetPoints T))
    {d1Build d1Op : ℕ → ℕ} (hd1 : d1.HasAmortizedCostBounds d1Build d1Op) :
    IsMinCostManyToManyMatching S T (exactDSManyToManyWithNN S T hS hT nnS nnT d1) := by
  have hidx := isMinCostManyToManyIdx_of_minCostPerfect hS.card_pos hT.card_pos
    (finsetPoints S) (finsetPoints T)
    (exactDSHungarianWithNN_correct hS.card_pos hT.card_pos
      (finsetPoints S) (finsetPoints T) nnS nnT d1 hd1).1
  obtain ⟨hval, hmin⟩ := isMinCostManyToManyIdx_iff.mp hidx
  refine isMinCostManyToManyMatching_iff.mpr
    ⟨isManyToManyMatching_idxToFinsetMatching hval, fun M' hM' => ?_⟩
  rw [exactDSManyToManyWithNN, exactDSManyToManyIdxWithNN, m2mCost_idxToFinsetMatching,
    ← m2mIdxCost_finsetToIdxMatching (isManyToManyMatching_iff.mp hM').1]
  exact hmin _ (isManyToManyIdx_finsetToIdxMatching hM')

/-- Executed exact many-to-many matching for finite planar point sets `S, T : Finset Point2D`. -/
noncomputable def exactDSManyToMany (S T : Finset Point2D) (hS : S.Nonempty) (hT : T.Nonempty)
    (d1 : DynamicBCP S.card T.card (finsetPoints S) (finsetPoints T)) :
    Finset (Point2D × Point2D) :=
  idxToFinsetMatching S T
    (exactDSManyToManyIdx hS.card_pos hT.card_pos (finsetPoints S) (finsetPoints T) d1)

theorem exactDSManyToMany_correct (S T : Finset Point2D) (hS : S.Nonempty) (hT : T.Nonempty)
    (d1 : DynamicBCP S.card T.card (finsetPoints S) (finsetPoints T))
    {d1Build d1Op : ℕ → ℕ} (hd1 : d1.HasAmortizedCostBounds d1Build d1Op) :
    IsMinCostManyToManyMatching S T (exactDSManyToMany S T hS hT d1) := by
  have hidx := exactDSManyToManyIdx_correct hS.card_pos hT.card_pos
    (finsetPoints S) (finsetPoints T) d1 hd1
  obtain ⟨hval, hmin⟩ := isMinCostManyToManyIdx_iff.mp hidx
  refine isMinCostManyToManyMatching_iff.mpr
    ⟨isManyToManyMatching_idxToFinsetMatching hval, fun M' hM' => ?_⟩
  rw [exactDSManyToMany, m2mCost_idxToFinsetMatching,
    ← m2mIdxCost_finsetToIdxMatching (isManyToManyMatching_iff.mp hM').1]
  exact hmin _ (isManyToManyIdx_finsetToIdxMatching hM')

/-- **Theorem 1 (`thm:exact-perfect`, `main.tex:503-505`, executed 3-component `𝒟` form)**:
for any planar nearest-neighbor structures `nnS`, `nnT` (`O(k log k)` build, `O(log k)` query)
and any planar dynamic closest-pair structure `d1 : DynamicBCP nS nT s t` whose **amortized**
build/op cost bounds satisfy `O(n · (log n)^d)` and `O((log n)^d)` (`kaplan2020dynamic`,
`main.tex:554`), `exactDSHungarianWithNN` / `exactDSManyToManyWithNN` (and `exactDSHungarian` /
`exactDSManyToMany`) compute an exact minimum-cost matching and incur total executed charge
`exactDSChargeTotalWithNN = O(n² · (log n)^max(d, 1))`. -/
theorem thm_exact_perfect_ds (C d : ℕ) :
    (∀ {nS nT : ℕ} (hnS : 0 < nS) (hnT : 0 < nT) (s : Fin nS → Point2D) (t : Fin nT → Point2D)
      (nnS : PlanarNN hnS s) (nnT : PlanarNN hnT t)
      (d1 : DynamicBCP nS nT s t) {d1Build d1Op : ℕ → ℕ}
      (_hd1 : d1.HasAmortizedCostBounds d1Build d1Op),
      IsMinCostPerfectMatching (reductionGraph nS nT) (reductionCost hnS hnT s t)
        (exactDSHungarianWithNN hnS hnT s t nnS nnT d1).M ∧
      (exactDSHungarianWithNN hnS hnT s t nnS nnT d1).steps ≤ (nS + nT) ^ 2 ∧
      IsMinCostPerfectMatching (reductionGraph nS nT) (reductionCost hnS hnT s t)
        (exactDSHungarian hnS hnT s t d1).M ∧
      (exactDSHungarian hnS hnT s t d1).steps ≤ (nS + nT) ^ 2) ∧
    (∀ (S T : Finset Point2D) (hS : S.Nonempty) (hT : T.Nonempty)
      (nnS : PlanarNN hS.card_pos (finsetPoints S))
      (nnT : PlanarNN hT.card_pos (finsetPoints T))
      (d1 : DynamicBCP S.card T.card (finsetPoints S) (finsetPoints T)) {d1Build d1Op : ℕ → ℕ}
      (_hd1 : d1.HasAmortizedCostBounds d1Build d1Op),
      IsMinCostManyToManyMatching S T (exactDSManyToManyWithNN S T hS hT nnS nnT d1) ∧
      IsMinCostManyToManyMatching S T (exactDSManyToMany S T hS hT d1)) ∧
    ∃ f : ℕ → ℕ, Monotone f ∧
      (fun n : ℕ => (f n : ℝ)) =O[Filter.atTop]
        (fun n : ℕ => ((n : ℝ) ^ 2 * (Nat.log 2 n : ℝ) ^ max d 1)) ∧
      ∀ (prepCost queryCost d1Build d1Op : ℕ → ℕ),
        (∀ k, prepCost k ≤ C * k * (Nat.log 2 k + 1)) →
        (∀ k, queryCost k ≤ C * (Nat.log 2 k + 1)) →
        (∀ k, d1Build k ≤ C * k * (Nat.log 2 k + 1) ^ d) →
        (∀ k, d1Op k ≤ C * (Nat.log 2 k + 1) ^ d) →
        ∀ {nS nT : ℕ} (hnS : 0 < nS) (hnT : 0 < nT)
          (s : Fin nS → Point2D) (t : Fin nT → Point2D)
          (nnS : PlanarNN hnS s) (nnT : PlanarNN hnT t)
          (d1 : DynamicBCP nS nT s t),
          nnS.HasCostBounds prepCost queryCost →
          nnT.HasCostBounds prepCost queryCost →
          d1.HasAmortizedCostBounds d1Build d1Op →
          exactDSChargeTotalWithNN hnS hnT s t nnS nnT d1 ≤ f (nS + nT) := by
  let p : ℕ := max d 1
  let f : ℕ → ℕ := fun n => (6 * C + 47) * n ^ 2 * (Nat.log 2 n + 1) ^ p
  refine ⟨fun hnS hnT s t nnS nnT d1 _ _ hd1 =>
      ⟨(exactDSHungarianWithNN_correct hnS hnT s t nnS nnT d1 hd1).1,
       (exactDSHungarianWithNN_correct hnS hnT s t nnS nnT d1 hd1).2.2.1,
       (exactDSHungarian_correct hnS hnT s t d1 hd1).1,
       (exactDSHungarian_correct hnS hnT s t d1 hd1).2.2.1⟩,
    fun S T hS hT nnS nnT d1 _ _ hd1 =>
      ⟨exactDSManyToManyWithNN_correct S T hS hT nnS nnT d1 hd1,
       exactDSManyToMany_correct S T hS hT d1 hd1⟩,
    f, ?_, ?_, ?_⟩
  · intro a b hab
    have hlog : Nat.log 2 a ≤ Nat.log 2 b := Nat.log_mono_right hab
    have hsq : a ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hab 2
    have hpow : (Nat.log 2 a + 1) ^ p ≤ (Nat.log 2 b + 1) ^ p :=
      Nat.pow_le_pow_left (Nat.add_le_add_right hlog 1) p
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hsq) hpow
  · refine Asymptotics.IsBigO.of_bound (((6 * C + 47) * 2 ^ p : ℕ) : ℝ) ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hL : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by simpa using hn)
    have h1 : (Nat.log 2 n + 1) ^ p ≤ (2 * Nat.log 2 n) ^ p :=
      Nat.pow_le_pow_left (by omega) p
    have hbound : f n ≤ ((6 * C + 47) * 2 ^ p) * (n ^ 2 * (Nat.log 2 n) ^ p) := by
      simp only [f]
      calc (6 * C + 47) * n ^ 2 * (Nat.log 2 n + 1) ^ p
          ≤ (6 * C + 47) * n ^ 2 * (2 * Nat.log 2 n) ^ p := Nat.mul_le_mul_left _ h1
        _ = ((6 * C + 47) * 2 ^ p) * (n ^ 2 * (Nat.log 2 n) ^ p) := by rw [mul_pow]; ring
    have hreal : (f n : ℝ) ≤
        (((6 * C + 47) * 2 ^ p : ℕ) : ℝ) * (((n ^ 2 * (Nat.log 2 n) ^ p : ℕ)) : ℝ) := by
      exact_mod_cast hbound
    rw [Real.norm_natCast, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simpa [Nat.cast_mul, Nat.cast_pow] using hreal
  · intro prepCost queryCost d1Build d1Op hprep hquery hd1B hd1O
      nS nT hnS hnT s t nnS nnT d1 hnnS hnnT hd1
    set n := nS + nT
    have hn_pos : 1 ≤ n := by omega
    have hcorr := exactDSHungarianWithNN_correct hnS hnT s t nnS nnT d1 hd1
    have hsteps : (exactDSHungarianWithNN hnS hnT s t nnS nnT d1).steps ≤ n ^ 2 := hcorr.2.2.1
    have hbuild_op_exec := hcorr.2.2.2.1
    have hheap_exec := hcorr.2.2.2.2.1
    have hmate_exec := hcorr.2.2.2.2.2
    have hpow_d : (Nat.log 2 n + 1) ^ d ≤ (Nat.log 2 n + 1) ^ p :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left d 1)
    have hpow_1 : Nat.log 2 n + 1 ≤ (Nat.log 2 n + 1) ^ p := by
      simpa using Nat.pow_le_pow_right (Nat.succ_pos (Nat.log 2 n)) (le_max_right d 1)
    have hlogS : Nat.log 2 nS ≤ Nat.log 2 n := Nat.log_mono_right (Nat.le_add_right _ _)
    have hlogT : Nat.log 2 nT ≤ Nat.log 2 n := Nat.log_mono_right (Nat.le_add_left _ _)
    have hnn_exec := mkImplicitReductionWithNN_snd_le nnS nnT hnnS hnnT
    have hnn : (mkImplicitReductionWithNN nnS nnT).2 ≤ (2 * C + 1) * n * (Nat.log 2 n + 1) := by
      have hpS := (hprep nS).trans (Nat.mul_le_mul_left (C * nS) (Nat.add_le_add_right hlogS 1))
      have hpT := (hprep nT).trans (Nat.mul_le_mul_left (C * nT) (Nat.add_le_add_right hlogT 1))
      have hqS := Nat.mul_le_mul_left nT
        ((hquery nS).trans (Nat.mul_le_mul_left C (Nat.add_le_add_right hlogS 1)))
      have hqT := Nat.mul_le_mul_left nS
        ((hquery nT).trans (Nat.mul_le_mul_left C (Nat.add_le_add_right hlogT 1)))
      rw [nnChargeTotal_eq] at hnn_exec
      have hn_def : nS + nT = n := rfl
      have hlin : n ≤ n * (Nat.log 2 n + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      nlinarith
    have hn_le_sq : n ≤ n ^ 2 := by nlinarith
    have hnn' : (mkImplicitReductionWithNN nnS nnT).2 ≤
        (2 * C + 1) * n ^ 2 * (Nat.log 2 n + 1) ^ p := by
      calc (mkImplicitReductionWithNN nnS nnT).2
          ≤ (2 * C + 1) * n * (Nat.log 2 n + 1) := hnn
        _ ≤ (2 * C + 1) * n ^ 2 * (Nat.log 2 n + 1) ^ p :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hn_le_sq) hpow_1
    have hbuild_op : (exactDSHungarianWithNN hnS hnT s t nnS nnT d1).d1BuildCost +
        (exactDSHungarianWithNN hnS hnT s t nnS nnT d1).d1OpCost ≤
        4 * C * n ^ 2 * (Nat.log 2 n + 1) ^ p := by
      have hbuild_ub : n * d1Build n ≤ C * n ^ 2 * (Nat.log 2 n + 1) ^ p := by
        calc n * d1Build n
            ≤ n * (C * n * (Nat.log 2 n + 1) ^ d) := Nat.mul_le_mul_left n (hd1B n)
          _ = C * n ^ 2 * (Nat.log 2 n + 1) ^ d := by ring
          _ ≤ C * n ^ 2 * (Nat.log 2 n + 1) ^ p := Nat.mul_le_mul_left _ hpow_d
      have hop_ub : 3 * (exactDSHungarianWithNN hnS hnT s t nnS nnT d1).steps * d1Op n ≤
          3 * C * n ^ 2 * (Nat.log 2 n + 1) ^ p := by
        calc 3 * (exactDSHungarianWithNN hnS hnT s t nnS nnT d1).steps * d1Op n
            ≤ 3 * n ^ 2 * (C * (Nat.log 2 n + 1) ^ d) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 3 hsteps) (hd1O n)
          _ = 3 * C * n ^ 2 * (Nat.log 2 n + 1) ^ d := by ring
          _ ≤ 3 * C * n ^ 2 * (Nat.log 2 n + 1) ^ p := Nat.mul_le_mul_left _ hpow_d
      change (exactDSHungarianWithNN hnS hnT s t nnS nnT d1).d1BuildCost +
          (exactDSHungarianWithNN hnS hnT s t nnS nnT d1).d1OpCost ≤
          n * d1Build n +
          3 * (exactDSHungarianWithNN hnS hnT s t nnS nnT d1).steps * d1Op n at hbuild_op_exec
      linarith
    have hlog_n1 : Nat.log 2 (n + 1) ≤ Nat.log 2 n + 1 := by
      have hle2n : n + 1 ≤ 2 * n := by omega
      have h1 : Nat.log 2 (n + 1) ≤ Nat.log 2 (2 * n) := Nat.log_mono_right hle2n
      have hlt : 2 * n < 2 ^ (Nat.log 2 n + 2) := by
        have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
        calc 2 * n < 2 * 2 ^ (Nat.log 2 n + 1) := Nat.mul_lt_mul_of_pos_left this (by norm_num)
          _ = 2 ^ (Nat.log 2 n + 2) := by rw [← pow_succ']
      have h2 := Nat.log_lt_of_lt_pow (by omega) hlt
      omega
    have hheap : (exactDSHungarianWithNN hnS hnT s t nnS nnT d1).heapVisits ≤
        45 * n ^ 2 * (Nat.log 2 n + 1) ^ p := by
      have h9 : 2 * n ^ 2 + 7 * (exactDSHungarianWithNN hnS hnT s t nnS nnT d1).steps ≤
          9 * n ^ 2 := by omega
      have hL : 2 * Nat.log 2 (n + 1) + 1 ≤ 5 * (Nat.log 2 n + 1) := by omega
      calc (exactDSHungarianWithNN hnS hnT s t nnS nnT d1).heapVisits
          ≤ (2 * n ^ 2 + 7 * (exactDSHungarianWithNN hnS hnT s t nnS nnT d1).steps) *
              (2 * Nat.log 2 (n + 1) + 1) := hheap_exec
        _ ≤ (9 * n ^ 2) * (5 * (Nat.log 2 n + 1)) := Nat.mul_le_mul h9 hL
        _ = 45 * n ^ 2 * (Nat.log 2 n + 1) := by ring
        _ ≤ 45 * n ^ 2 * (Nat.log 2 n + 1) ^ p := Nat.mul_le_mul_left _ hpow_1
    have hmate : (exactDSHungarianWithNN hnS hnT s t nnS nnT d1).mateUpdates ≤
        1 * n ^ 2 * (Nat.log 2 n + 1) ^ p := by
      have hpow_pos : 1 ≤ (Nat.log 2 n + 1) ^ p := Nat.one_le_pow _ _ (Nat.succ_pos _)
      calc (exactDSHungarianWithNN hnS hnT s t nnS nnT d1).mateUpdates
          ≤ n ^ 2 := hmate_exec
        _ = 1 * n ^ 2 * 1 := by ring
        _ ≤ 1 * n ^ 2 * (Nat.log 2 n + 1) ^ p := Nat.mul_le_mul_left _ hpow_pos
    change (mkImplicitReductionWithNN nnS nnT).2 +
      (exactDSHungarianWithNN hnS hnT s t nnS nnT d1).d1BuildCost +
      (exactDSHungarianWithNN hnS hnT s t nnS nnT d1).d1OpCost +
      (exactDSHungarianWithNN hnS hnT s t nnS nnT d1).heapVisits +
      (exactDSHungarianWithNN hnS hnT s t nnS nnT d1).mateUpdates ≤ f n
    simp only [f]
    linarith

/-- Non-vacuity witness for the executed 3-component Exact Hungarian algorithm
(`thm_exact_perfect_ds`), instantiating `PlanarNN.canonical` and `DynamicBCP.canonical` with
`C = 1, d = 0`. -/
theorem exactDSHungarian_nonvacuity (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) :
    let nnS := PlanarNN.canonical hnS s
    let nnT := PlanarNN.canonical hnT t
    let d1 := DynamicBCP.canonical nS nT s t
    IsMinCostPerfectMatching (reductionGraph nS nT) (reductionCost hnS hnT s t)
      (exactDSHungarianWithNN hnS hnT s t nnS nnT d1).M ∧
    (exactDSHungarianWithNN hnS hnT s t nnS nnT d1).steps ≤ (nS + nT) ^ 2 ∧
    exactDSChargeTotalWithNN hnS hnT s t nnS nnT d1 ≤
      (6 * 1 + 47) * (nS + nT) ^ 2 * (Nat.log 2 (nS + nT) + 1) ^ max 0 1 := by
  dsimp only
  set nnS := PlanarNN.canonical hnS s
  set nnT := PlanarNN.canonical hnT t
  set d1 := DynamicBCP.canonical nS nT s t
  have hnnS := PlanarNN.canonical_hasCostBounds hnS s
  have hnnT := PlanarNN.canonical_hasCostBounds hnT t
  have hd1 := DynamicBCP.canonical_hasAmortizedCostBounds nS nT s t
  have hc := exactDSHungarianWithNN_correct hnS hnT s t nnS nnT d1 hd1
  refine ⟨hc.1, hc.2.2.1, ?_⟩
  set n := nS + nT
  have hn_pos : 1 ≤ n := by omega
  have hsteps : (exactDSHungarianWithNN hnS hnT s t nnS nnT d1).steps ≤ n ^ 2 := hc.2.2.1
  have hlogS : Nat.log 2 nS ≤ Nat.log 2 n := Nat.log_mono_right (Nat.le_add_right _ _)
  have hlogT : Nat.log 2 nT ≤ Nat.log 2 n := Nat.log_mono_right (Nat.le_add_left _ _)
  have hnn_exec := mkImplicitReductionWithNN_snd_le nnS nnT hnnS hnnT
  have hnn : (mkImplicitReductionWithNN nnS nnT).2 ≤ 3 * n * (Nat.log 2 n + 1) := by
    rw [nnChargeTotal_eq] at hnn_exec
    have hn_def : nS + nT = n := rfl
    have hlin : n ≤ n * (Nat.log 2 n + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    nlinarith [Nat.mul_le_mul_left nS (Nat.add_le_add_right hlogT 1),
      Nat.mul_le_mul_left nT (Nat.add_le_add_right hlogS 1)]
  have hn_le_sq : n ≤ n ^ 2 := by nlinarith
  have hlog_n1 : Nat.log 2 (n + 1) ≤ Nat.log 2 n + 1 := by
    have hlt : 2 * n < 2 ^ (Nat.log 2 n + 2) := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
      calc 2 * n < 2 * 2 ^ (Nat.log 2 n + 1) := Nat.mul_lt_mul_of_pos_left this (by norm_num)
        _ = 2 ^ (Nat.log 2 n + 2) := by rw [← pow_succ']
    have h2lt := Nat.log_lt_of_lt_pow (by omega) hlt
    have h1 : Nat.log 2 (n + 1) ≤ Nat.log 2 (2 * n) := Nat.log_mono_right (by omega)
    omega
  have hpow1 : 1 ≤ Nat.log 2 n + 1 := Nat.succ_pos _
  have h9 : 2 * n ^ 2 + 7 * (exactDSHungarianWithNN hnS hnT s t nnS nnT d1).steps ≤
      9 * n ^ 2 := by omega
  have hL : 2 * Nat.log 2 (n + 1) + 1 ≤ 5 * (Nat.log 2 n + 1) := by omega
  have hheap : (exactDSHungarianWithNN hnS hnT s t nnS nnT d1).heapVisits ≤
      45 * n ^ 2 * (Nat.log 2 n + 1) := by
    calc (exactDSHungarianWithNN hnS hnT s t nnS nnT d1).heapVisits
        ≤ (2 * n ^ 2 + 7 * (exactDSHungarianWithNN hnS hnT s t nnS nnT d1).steps) *
            (2 * Nat.log 2 (n + 1) + 1) := hc.2.2.2.2.1
      _ ≤ (9 * n ^ 2) * (5 * (Nat.log 2 n + 1)) := Nat.mul_le_mul h9 hL
      _ = 45 * n ^ 2 * (Nat.log 2 n + 1) := by ring
  dsimp only [exactDSChargeTotalWithNN]
  have hbuild_op_n : (exactDSHungarianWithNN hnS hnT s t nnS nnT d1).d1BuildCost +
      (exactDSHungarianWithNN hnS hnT s t nnS nnT d1).d1OpCost ≤
      4 * n ^ 2 * (Nat.log 2 n + 1) := by
    have hbo := hc.2.2.2.1
    change (exactDSHungarianWithNN hnS hnT s t nnS nnT d1).d1BuildCost +
        (exactDSHungarianWithNN hnS hnT s t nnS nnT d1).d1OpCost ≤
        n * n + 3 * (exactDSHungarianWithNN hnS hnT s t nnS nnT d1).steps * 1 at hbo
    have h1 : n * n + 3 * (exactDSHungarianWithNN hnS hnT s t nnS nnT d1).steps * 1 ≤
        4 * n ^ 2 := by nlinarith
    have h2 : 4 * n ^ 2 ≤ 4 * n ^ 2 * (Nat.log 2 n + 1) := by nlinarith
    omega
  have hmate_n : (exactDSHungarianWithNN hnS hnT s t nnS nnT d1).mateUpdates ≤
      n ^ 2 * (Nat.log 2 n + 1) :=
    (hc.2.2.2.2.2).trans (Nat.le_mul_of_pos_right _ hpow1)
  have hnn_n : (mkImplicitReductionWithNN nnS nnT).2 ≤ 3 * n ^ 2 * (Nat.log 2 n + 1) := by
    calc (mkImplicitReductionWithNN nnS nnT).2 ≤ 3 * n * (Nat.log 2 n + 1) := hnn
      _ ≤ 3 * n ^ 2 * (Nat.log 2 n + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hn_le_sq)
  simp only [max_eq_right (Nat.zero_le 1), pow_one]
  dsimp only [exactDSHungarianWithNN] at hheap hbuild_op_n hmate_n ⊢
  linarith

end ExecutedDSAlgorithm

end Papers.arxiv_2109_07524
