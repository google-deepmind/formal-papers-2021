module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elod P. Csirmaz, Laszlo Csirmaz, "Algebra
   of Data Reconciliation", arXiv:2110.06313 (v3), https://arxiv.org/abs/2110.06313. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2110_06313.NodeTree
public import «Papers».arxiv_2110_06313.Defs
public import «Papers».arxiv_2110_06313.Rewriting
public import «Papers».arxiv_2110_06313.SimpleSeqBasics
public import «Papers».arxiv_2110_06313.OrderChains
public import «Papers».arxiv_2110_06313.SimpleSets
public import «Papers».arxiv_2110_06313.StructuralTheorem
public import «Papers».arxiv_2110_06313.RewritingTheorem
public import Mathlib.Data.Finset.Dedup

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Perm.Basic
import TauCeti.RepresentationTheory.Quiver.Acyclic.Basic
import TauCeti.RepresentationTheory.Quiver.Acyclic.TopologicalSort

/-!
# Update Detection and Quadratic Simplification

This module formalizes Section 6 (``) and Theorem `` of
*Algebra of Data Reconciliation* (`arXiv:2110.06313v3`) under standard Lean axioms:
1. **Acyclic `≪` topological sort**: both the `TauCeti` quiver-topological-sort proof
   (`exists_honorsOrder_perm_of_list`) and a computable quadratic-time in-degree algorithm
   (`orderRelSort`, `orderRelSort_steps_le`).
2. **State-based update detection (Theorem ``)**: `detectDiffList`,
   `updateDetector`, `updateDetection_of_perm_honorsOrder`, `exists_updateSeq`,
   `updateDetector_correct`, and `updateDetection_finite`.
3. **Operation-based simplification (Theorem ``)**: `update_of_seq_simple`
   and the quadratic backward-search/commute/contract algorithm `simplifySeqAlgo` with exact
   soundness (`simplifySeqAlgo_spec`), quadratic step bound (`simplifySeqAlgo_steps_le`), and
   execution preservation (`simplifySeqAlgo_of_evalSeq`).
4. **Informal update detection summary (Theorem ``)**:
   `informal_update_detection`, together with a non-degenerate `Fin 3` instantiation.

## Main declarations

* `exists_honorsOrder_perm_of_list`, `orderRelSort`, `orderRelSort_perm`,
  `orderRelSort_honorsOrder`, `orderRelSort_steps_le`.
* `detectDiffList`, `updateDetector`, `updateDetection_of_perm_honorsOrder`, `exists_updateSeq`,
  `updateDetector_correct`, `updateDetection_finite`.
* `update_of_seq_simple`, `simplifySeqAlgo`, `simplifySeqAlgo_spec`, `simplifySeqAlgo_steps_le`,
  `simplifySeqAlgo_of_evalSeq`.
* `informal_update_detection`, `threeNode_updateDetection_example`.

## Source correspondence

* Section 6 (Topological sort for `≪`): `exists_honorsOrder_perm_of_list`, `orderRelSort`.
* Theorem ``: `updateDetection_of_perm_honorsOrder`, `exists_updateSeq`,
  `updateDetector_correct`, `updateDetection_finite`.
* Theorem ``: `update_of_seq_simple`, `simplifySeqAlgo`,
  `simplifySeqAlgo_spec`, `simplifySeqAlgo_steps_le`, `simplifySeqAlgo_of_evalSeq`.
* Theorem ``: `informal_update_detection`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2110_06313

public section

universe u v w z

section TopologicalSort

variable {N : Type u} {D : Type v} {F : Type w} {E : Type z}

private def orderRelBool [DecidableEq N] (T : NodeStructure N)
    (σ τ : Command N D F E) : Bool :=
  (decide (T.parent σ.node = some τ.node) &&
    (decide (σ.inType = .dir) || decide (σ.inType = .file)) &&
    decide (σ.outType = .empty) &&
    decide (τ.inType = .dir) &&
    (decide (τ.outType = .file) || decide (τ.outType = .empty))) ||
  (decide (T.parent τ.node = some σ.node) &&
    (decide (σ.inType = .empty) || decide (σ.inType = .file)) &&
    decide (σ.outType = .dir) &&
    decide (τ.inType = .empty) &&
    (decide (τ.outType = .file) || decide (τ.outType = .dir)))

private theorem orderRelBool_eq_true [DecidableEq N] (T : NodeStructure N)
    (σ τ : Command N D F E) :
    orderRelBool T σ τ = true ↔ OrderRel T σ τ := by
  unfold orderRelBool
  rw [orderRel_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  tauto

/-- Using `TauCeti.Quiver.IsAcyclic.exists_pairwise_isEmpty_hom`, any duplicate-free list `l` of
commands admits a permutation `l'` honoring `≪` (`OrderRel`). -/
theorem exists_honorsOrder_perm_of_list {T : NodeStructure N}
    {l : List (Command N D F E)} (hnd : l.Nodup) :
    ∃ l' : List (Command N D F E), l'.Perm l ∧ HonorsOrder T (FreeMonoid.ofList l') := by
  classical
  let _ : _root_.Quiver (Command N D F E) := ⟨fun a b ↦ PLift (OrderRel T b a)⟩
  have hpath : ∀ {a b : Command N D F E} (p : _root_.Quiver.Path a b),
      0 < p.length → Relation.TransGen (OrderRel T) b a := by
    intro a b p hp
    induction p with
    | nil => simp at hp
    | @cons b c p' e ih =>
      cases p' with
      | nil => exact Relation.TransGen.single e.down
      | cons p'' e' => exact Relation.TransGen.head e.down (ih (by simp))
  have hacyc : TauCeti.Quiver.IsAcyclic (Command N D F E) :=
    TauCeti.Quiver.isAcyclic_iff_forall_not_length_pos.mpr fun a p hp ↦
      OrderRel.no_cycle a (hpath p hp)
  obtain ⟨l', hnd', hmem', hpw⟩ :=
    TauCeti.Quiver.IsAcyclic.exists_pairwise_isEmpty_hom hacyc l.toFinset
  refine ⟨l', (List.perm_ext_iff_of_nodup hnd' hnd).mpr fun x ↦ ?_,
    honorsOrder_ofList_iff.mpr (hpw.imp fun h hord ↦ h.false ⟨hord⟩)⟩
  simpa using hmem' x

private def extractZeroDeg (N : Type u) (D : Type v) (F : Type w) (E : Type z) :
    List (Command N D F E × ℕ × ℕ) →
      Option ((Command N D F E × ℕ × ℕ) × List (Command N D F E × ℕ × ℕ)) × ℕ
  | [] => (none, 0)
  | x :: xs =>
    if x.2.2 = 0 then (some (x, xs), 1)
    else
      let r := extractZeroDeg N D F E xs
      match r.1 with
      | none => (none, r.2 + 1)
      | some (p, rest) => (some (p, x :: rest), r.2 + 1)

private theorem extractZeroDeg_none {N : Type u} {D : Type v} {F : Type w} {E : Type z}
    {rem : List (Command N D F E × ℕ × ℕ)} {k : ℕ}
    (h : extractZeroDeg N D F E rem = (none, k)) :
    (∀ x ∈ rem, x.2.2 ≠ 0) ∧ k ≤ rem.length := by
  induction rem generalizing k with
  | nil =>
    simp only [extractZeroDeg, Prod.mk.injEq] at h
    exact ⟨(fun _ hx ↦ by cases hx), by omega⟩
  | cons x xs ih =>
    unfold extractZeroDeg at h
    dsimp only at h
    split_ifs at h with hx0
    · simp at h
    · cases hxs : extractZeroDeg N D F E xs with
      | mk opt k' =>
        rw [hxs] at h
        cases opt with
        | none =>
          simp only [Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩
          obtain ⟨hmem, hlen⟩ := ih hxs
          refine ⟨fun y hy ↦ ?_, by simp; omega⟩
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact hx0
          · exact hmem y hy'
        | some pr =>
          simp at h

private theorem extractZeroDeg_some {N : Type u} {D : Type v} {F : Type w} {E : Type z}
    {rem : List (Command N D F E × ℕ × ℕ)}
    {p : Command N D F E × ℕ × ℕ} {rest : List (Command N D F E × ℕ × ℕ)} {k : ℕ}
    (h : extractZeroDeg N D F E rem = (some (p, rest), k)) :
    p.2.2 = 0 ∧ rem.Perm (p :: rest) ∧ rest.length + 1 = rem.length ∧ k ≤ rem.length := by
  induction rem generalizing p rest k with
  | nil => simp [extractZeroDeg] at h
  | cons x xs ih =>
    unfold extractZeroDeg at h
    dsimp only at h
    split_ifs at h with hx0
    · simp only [Prod.mk.injEq, Option.some.injEq] at h
      rcases h with ⟨hp, rfl⟩
      rcases hp with ⟨rfl, rfl⟩
      exact ⟨hx0, List.Perm.refl _, by simp, by simp⟩
    · cases hxs : extractZeroDeg N D F E xs with
      | mk opt k' =>
        rw [hxs] at h
        cases opt with
        | none => simp at h
        | some pr =>
          rcases pr with ⟨p', rest'⟩
          simp only [Prod.mk.injEq, Option.some.injEq] at h
          rcases h with ⟨hp, rfl⟩
          rcases hp with ⟨rfl, rfl⟩
          obtain ⟨hp0, hperm, hlen, hk⟩ := ih hxs
          refine ⟨hp0, ?_, by simp only [List.length_cons] at hlen ⊢; omega, by simp; omega⟩
          exact (hperm.cons x).trans (List.Perm.swap p' x rest')

private def peelOrderRel [DecidableEq N] (T : NodeStructure N) :
    ℕ → List (Command N D F E × ℕ × ℕ) → List (Command N D F E) × ℕ
  | 0, _ => ([], 0)
  | fuel + 1, rem =>
    let res := extractZeroDeg N D F E rem
    match res.1 with
    | none => ([], res.2)
    | some (p, rest) =>
      let rest' := rest.map fun q ↦
        (q.1, q.2.1, if orderRelBool T p.1 q.1 then q.2.2 - 1 else q.2.2)
      let recRes := peelOrderRel T fuel rest'
      (p.1 :: recRes.1, res.2 + rest.length + recRes.2)

private def InDegInv [DecidableEq N] (T : NodeStructure N)
    (rem : List (Command N D F E × ℕ × ℕ)) : Prop :=
  ∀ p ∈ rem, p.2.2 = (rem.filter fun q ↦ orderRelBool T q.1 p.1).length

private theorem filter_length_cons_eq_add {α : Type*} (p : α → Bool) (x : α) (xs : List α) :
    ((x :: xs).filter p).length = (if p x then 1 else 0) + (xs.filter p).length := by
  rw [List.filter_cons]
  cases hpx : p x <;> simp [Nat.add_comm]

private theorem inDegInv_step [DecidableEq N] {T : NodeStructure N}
    {rem : List (Command N D F E × ℕ × ℕ)} (hinv : InDegInv T rem)
    {p : Command N D F E × ℕ × ℕ} {rest : List (Command N D F E × ℕ × ℕ)}
    (hperm : rem.Perm (p :: rest)) :
    InDegInv T (rest.map fun q ↦
      (q.1, q.2.1, if orderRelBool T p.1 q.1 then q.2.2 - 1 else q.2.2)) := by
  intro q hq
  rw [List.mem_map] at hq
  obtain ⟨r, hr, rfl⟩ := hq
  have hr_rem : r ∈ rem := hperm.mem_iff.mpr (List.mem_cons_of_mem p hr)
  have hlen_r := hinv r hr_rem
  have hfilt_perm : (rem.filter fun z ↦ orderRelBool T z.1 r.1).Perm
      ((p :: rest).filter fun z ↦ orderRelBool T z.1 r.1) :=
    hperm.filter _
  rw [hfilt_perm.length_eq, filter_length_cons_eq_add] at hlen_r
  have hmap_len : ((rest.map fun q ↦
      (q.1, q.2.1, if orderRelBool T p.1 q.1 then q.2.2 - 1 else q.2.2)).filter
      fun z ↦ orderRelBool T z.1 r.1).length =
      (rest.filter fun z ↦ orderRelBool T z.1 r.1).length := by
    rw [List.filter_map, List.length_map]
    rfl
  rw [hmap_len]
  dsimp only
  split_ifs with hpq
  · rw [hpq] at hlen_r
    simp only [↓reduceIte] at hlen_r
    omega
  · have hfalse : orderRelBool T p.1 r.1 = false := by
      cases hb : orderRelBool T p.1 r.1
      · rfl
      · exact absurd hb hpq
    rw [hfalse] at hlen_r
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hlen_r
    exact hlen_r

private theorem peelOrderRel_spec [DecidableEq N] (T : NodeStructure N) :
    ∀ (m : ℕ) (rem : List (Command N D F E × ℕ × ℕ)),
      rem.length = m → InDegInv T rem →
      (peelOrderRel T m rem).1.Perm (rem.map Prod.fst) ∧
        HonorsOrder T (FreeMonoid.ofList (peelOrderRel T m rem).1) ∧
        (peelOrderRel T m rem).2 ≤ m * (m + 1) := by
  intro m
  induction m with
  | zero =>
    intro rem hlen _
    have hnil : rem = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    simp [peelOrderRel]
  | succ m ih =>
    intro rem hlen hinv
    have hne : rem ≠ [] := fun h ↦ by subst h; simp at hlen
    unfold peelOrderRel
    dsimp only
    cases h : extractZeroDeg N D F E rem with
    | mk opt k =>
      cases opt with
      | none =>
        exfalso
        obtain ⟨hnonzero, _⟩ := extractZeroDeg_none h
        have hseq_ne : FreeMonoid.ofList (rem.map Prod.fst) ≠ 1 := fun heq ↦ by
          have := congrArg FreeMonoid.toList heq
          simp [hne] at this
        obtain ⟨σ, hlead⟩ := exists_isLeader_of_ne_one (T := T) hseq_ne
        obtain ⟨hσ_mem, hσ_min⟩ := isLeader_iff.mp hlead
        rw [FreeMonoid.toList_ofList, List.mem_map] at hσ_mem
        obtain ⟨p, hp_rem, rfl⟩ := hσ_mem
        have hp_zero : p.2.2 = 0 := by
          rw [hinv p hp_rem, List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro q hq hord
          rw [orderRelBool_eq_true] at hord
          exact hσ_min q.1 (List.mem_map_of_mem hq) hord
        exact hnonzero p hp_rem hp_zero
      | some pr =>
        rcases pr with ⟨p, rest⟩
        obtain ⟨hp0, hperm, hlen_r, hk⟩ := extractZeroDeg_some h
        let rest' := rest.map fun q ↦
          (q.1, q.2.1, if orderRelBool T p.1 q.1 then q.2.2 - 1 else q.2.2)
        have hlen_rest' : rest'.length = m := by simp [rest']; omega
        have hinv' := inDegInv_step hinv hperm
        obtain ⟨ih_perm, ih_hon, ih_steps⟩ := ih rest' hlen_rest' hinv'
        have hmap_rest' : rest'.map Prod.fst = rest.map Prod.fst := by
          simp [rest', List.map_map, Function.comp_def]
        refine ⟨?_, ?_, ?_⟩
        · exact (ih_perm.cons p.1).trans (by
            simpa [hmap_rest'] using (hperm.map Prod.fst).symm)
        · rw [honorsOrder_ofList_iff, List.pairwise_cons]
          refine ⟨fun y hy hord ↦ ?_, honorsOrder_ofList_iff.mp ih_hon⟩
          have hy_rest : y ∈ rest.map Prod.fst := by
            rw [← hmap_rest']; exact ih_perm.mem_iff.mp hy
          rw [List.mem_map] at hy_rest
          obtain ⟨q, hq_rest, rfl⟩ := hy_rest
          have hq_rem : q ∈ rem := hperm.mem_iff.mpr (List.mem_cons_of_mem p hq_rest)
          have hp_rem : p ∈ rem := hperm.mem_iff.mpr (List.mem_cons_self ..)
          have hzero := hinv p hp_rem
          rw [hp0] at hzero
          have hnil_f : rem.filter (fun z ↦ orderRelBool T z.1 p.1) = [] :=
            List.length_eq_zero_iff.mp hzero.symm
          have hq_false := List.filter_eq_nil_iff.mp hnil_f q hq_rem
          exact hq_false ((orderRelBool_eq_true T q.1 p.1).mpr hord)
        · have hm : rest.length = m := by omega
          have hk' : k ≤ m + 1 := by omega
          have hmul : (m + 1) * (m + 2) = m * (m + 1) + (m + 1) + (m + 1) := by
            rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_comm (m + 1) m]
          change k + rest.length + (peelOrderRel T m rest').2 ≤ (m + 1) * (m + 1 + 1)
          rw [show m + 1 + 1 = m + 2 from rfl, hmul]
          omega

/-- Computable quadratic-time topological sort ordering any list `l` of commands to honor `≪`
(`OrderRel`), returning `(sorted, opCount)`. -/
def orderRelSort [DecidableEq N] (T : NodeStructure N)
    (l : List (Command N D F E)) : List (Command N D F E) × ℕ :=
  let indexed := l.zipIdx
  let init := indexed.map fun p ↦
    (p.1, p.2, (indexed.filter fun q ↦ orderRelBool T q.1 p.1).length)
  let res := peelOrderRel T init.length init
  (res.1, l.length * l.length + res.2)

private theorem orderRelSort_inDegInv [DecidableEq N] (T : NodeStructure N)
    (l : List (Command N D F E)) :
    InDegInv T (l.zipIdx.map fun p ↦
      (p.1, p.2, (l.zipIdx.filter fun q ↦ orderRelBool T q.1 p.1).length)) := by
  intro p hp
  rw [List.mem_map] at hp
  obtain ⟨⟨c, i⟩, _, rfl⟩ := hp
  dsimp only
  rw [List.filter_map, List.length_map]
  rfl

private theorem list_map_fst_zipIdx {α : Type*} (l : List α) :
    ∀ n : ℕ, (l.zipIdx n).map Prod.fst = l := by
  induction l with
  | nil => intro n; rfl
  | cons x xs ih => intro n; simp [List.zipIdx_cons, ih (n + 1)]

private theorem orderRelSort_init_map [DecidableEq N] (T : NodeStructure N)
    (l : List (Command N D F E)) :
    (l.zipIdx.map fun p ↦
      (p.1, p.2, (l.zipIdx.filter fun q ↦ orderRelBool T q.1 p.1).length)).map Prod.fst = l := by
  rw [List.map_map]
  have hc : (Prod.fst ∘ fun p : Command N D F E × ℕ ↦
      (p.1, p.2, (l.zipIdx.filter fun q ↦ orderRelBool T q.1 p.1).length)) = Prod.fst := rfl
  rw [hc]
  exact list_map_fst_zipIdx l 0

theorem orderRelSort_perm [DecidableEq N] (T : NodeStructure N)
    (l : List (Command N D F E)) :
    (orderRelSort T l).1.Perm l := by
  unfold orderRelSort
  dsimp only
  have hinv := orderRelSort_inDegInv T l
  have hlen : (l.zipIdx.map fun p ↦
      (p.1, p.2, (l.zipIdx.filter fun q ↦ orderRelBool T q.1 p.1).length)).length = l.length := by
    simp
  have hperm := (peelOrderRel_spec T _ _ rfl hinv).1
  rw [hlen, orderRelSort_init_map T l] at hperm
  rw [hlen]
  exact hperm

theorem orderRelSort_honorsOrder [DecidableEq N] (T : NodeStructure N)
    (l : List (Command N D F E)) :
    HonorsOrder T (FreeMonoid.ofList (orderRelSort T l).1) := by
  unfold orderRelSort
  dsimp only
  exact (peelOrderRel_spec T _ _ rfl (orderRelSort_inDegInv T l)).2.1

theorem orderRelSort_steps_le [DecidableEq N] (T : NodeStructure N)
    (l : List (Command N D F E)) :
    (orderRelSort T l).2 ≤ 2 * l.length ^ 2 + l.length ∧
      (orderRelSort T l).2 ≤ 3 * l.length ^ 2 := by
  unfold orderRelSort
  dsimp only
  have hsteps := (peelOrderRel_spec T _ _ rfl (orderRelSort_inDegInv T l)).2.2
  have hlen : (l.zipIdx.map fun p ↦
      (p.1, p.2, (l.zipIdx.filter fun q ↦ orderRelBool T q.1 p.1).length)).length = l.length := by
    simp
  rw [hlen] at hsteps ⊢
  have hm : l.length * (l.length + 1) = l.length * l.length + l.length := by
    rw [Nat.mul_add, Nat.mul_one]
  constructor
  · rw [Nat.pow_two]; omega
  · rw [Nat.pow_two]
    have hle : l.length ≤ l.length * l.length := Nat.le_mul_self l.length
    omega

end TopologicalSort

section UpdateDetectionTheorem1

variable {N : Type u} {D : Type v} {F : Type w} {E : Type z}

/-- Computable difference-command extraction over a node list `S`: inspects `Φ₀ n` and `Φ₁ n`
for each `n ∈ S`, returning `⟨n, (Φ₀ n).tp, Φ₁ n⟩` whenever `Φ₀ n ≠ Φ₁ n`. -/
def detectDiffList [DecidableEq D] [DecidableEq F] [DecidableEq E]
    {T : NodeStructure N} (S : List N) (Φ₀ Φ₁ : Filesystem T D F E) :
    List (Command N D F E) :=
  (S.filter (fun n ↦ decide (Φ₀ n ≠ Φ₁ n))).map (fun n ↦ ⟨n, (Φ₀ n).tp, Φ₁ n⟩)

theorem detectDiffList_perm [DecidableEq N] [DecidableEq D] [DecidableEq F] [DecidableEq E]
    {T : NodeStructure N} {S : List N} (hnd : S.Nodup) (Φ₀ Φ₁ : Filesystem T D F E) :
    (detectDiffList S Φ₀ Φ₁).Perm (diffCommandsList S.toFinset Φ₀ Φ₁) := by
  have hf1 : (detectDiffList S Φ₀ Φ₁).Nodup := by
    unfold detectDiffList
    exact List.Nodup.map (fun a b hab ↦ congrArg Command.node hab) (hnd.filter _)
  have hf2 : (diffCommandsList S.toFinset Φ₀ Φ₁).Nodup :=
    List.Nodup.of_map Command.node (nodup_nodes_diffCommandsList S.toFinset Φ₀ Φ₁)
  rw [List.perm_ext_iff_of_nodup hf1 hf2]
  intro σ
  rw [mem_diffCommandsList_iff]
  simp only [detectDiffList, List.mem_map, List.mem_filter, decide_eq_true_eq, List.mem_toFinset]
  constructor
  · rintro ⟨n, ⟨hnS, hne⟩, rfl⟩
    exact ⟨n, hnS, hne, rfl⟩
  · rintro ⟨n, hnS, hne, rfl⟩
    exact ⟨n, ⟨hnS, hne⟩, rfl⟩

/-- Computable state-based update detector combining `detectDiffList` and quadratic
`orderRelSort`, returning `(α, sortOps)`. -/
def updateDetector [DecidableEq N] [DecidableEq D] [DecidableEq F] [DecidableEq E]
    {T : NodeStructure N} (S : List N) (Φ₀ Φ₁ : Filesystem T D F E) :
    CommandSeq N D F E × ℕ :=
  let diffs := detectDiffList S Φ₀ Φ₁
  let res := orderRelSort T diffs
  (FreeMonoid.ofList res.1, res.2)

/-- Theorem `` (general form): if `Φ₀` and `Φ₁` agree outside `S : Finset N`,
then any sequence `α` obtained by ordering `diffCommandsList S Φ₀ Φ₁` to honor `≪` is simple and
satisfies `evalSeq T α Φ₀ = some Φ₁`. -/
theorem updateDetection_of_perm_honorsOrder {T : NodeStructure N} (S : Finset N)
    {Φ₀ Φ₁ : Filesystem T D F E} (hagree : ∀ n, n ∉ S → Φ₀ n = Φ₁ n)
    {α : CommandSeq N D F E} (hperm : α.toList.Perm (diffCommandsList S Φ₀ Φ₁))
    (hhon : HonorsOrder T α) :
    Simple α ∧ evalSeq T α Φ₀ = some Φ₁ := by
  obtain ⟨β, hpermβ, hevalβ⟩ := functional_completeness S Φ₀ Φ₁ hagree
  have hsim_diff : Simple (FreeMonoid.ofList (diffCommandsList S Φ₀ Φ₁)) :=
    simple_ofList_iff.mpr (nodup_nodes_diffCommandsList S Φ₀ Φ₁)
  have hsimβ : Simple β := hsim_diff.perm (by simpa using hpermβ.symm)
  have hsimα : Simple α := hsim_diff.perm (by simpa using hperm.symm)
  have hnzβ : ¬ Wequiv T (wordOf β) 0 := fun h0 ↦ by
    have hsem := (semEquiv_def _ _ _).mp (Wequiv.semEquiv h0) Φ₀
    rw [evalWord_coe, evalWord_zero, hevalβ] at hsem
    cases hsem
  have hweq : Wequiv T (wordOf α) (wordOf β) :=
    struct_thm_b hsimβ hnzβ (hpermβ.trans hperm.symm) hhon
  have hsem := (semEquiv_def _ _ _).mp (Wequiv.semEquiv hweq) Φ₀
  rw [evalWord_coe, evalWord_coe, hevalβ] at hsem
  exact ⟨hsimα, hsem⟩

/-- Existence of a canonical `≪`-honoring simple update sequence from `Φ₀` to `Φ₁` whenever `Φ₀`
and `Φ₁` agree outside `S : Finset N`. -/
theorem exists_updateSeq {T : NodeStructure N} (S : Finset N)
    {Φ₀ Φ₁ : Filesystem T D F E} (hagree : ∀ n, n ∉ S → Φ₀ n = Φ₁ n) :
    ∃ α : CommandSeq N D F E,
      Simple α ∧ HonorsOrder T α ∧
        α.toList.Perm (diffCommandsList S Φ₀ Φ₁) ∧ evalSeq T α Φ₀ = some Φ₁ := by
  have hnd : (diffCommandsList S Φ₀ Φ₁).Nodup :=
    List.Nodup.of_map Command.node (nodup_nodes_diffCommandsList S Φ₀ Φ₁)
  obtain ⟨l', hperm, hhon⟩ := exists_honorsOrder_perm_of_list (T := T) hnd
  let α : CommandSeq N D F E := FreeMonoid.ofList l'
  have hperm' : α.toList.Perm (diffCommandsList S Φ₀ Φ₁) := by simpa [α] using hperm
  have hhon' : HonorsOrder T α := by simpa [α] using hhon
  obtain ⟨hsim, heval⟩ := updateDetection_of_perm_honorsOrder S hagree hperm' hhon'
  exact ⟨α, hsim, hhon', hperm', heval⟩

/-- Theorem `` (computable detector): `updateDetector S Φ₀ Φ₁` produces a
simple `≪`-honoring permutation of `diffCommandsList S.toFinset Φ₀ Φ₁` mapping `Φ₀` to `Φ₁` with
quadratic sorting complexity `≤ 3 * α.toList.length ^ 2`. -/
theorem updateDetector_correct [DecidableEq N] [DecidableEq D] [DecidableEq F] [DecidableEq E]
    {T : NodeStructure N} {S : List N} (hnd : S.Nodup)
    {Φ₀ Φ₁ : Filesystem T D F E} (hagree : ∀ n, n ∉ S → Φ₀ n = Φ₁ n) :
    let res := updateDetector S Φ₀ Φ₁
    Simple res.1 ∧ HonorsOrder T res.1 ∧
      res.1.toList.Perm (diffCommandsList S.toFinset Φ₀ Φ₁) ∧
      evalSeq T res.1 Φ₀ = some Φ₁ ∧ res.2 ≤ 3 * res.1.toList.length ^ 2 := by
  intro res
  have hperm_sort : res.1.toList.Perm (detectDiffList S Φ₀ Φ₁) := by
    simpa [res, updateDetector] using orderRelSort_perm T (detectDiffList S Φ₀ Φ₁)
  have hperm : res.1.toList.Perm (diffCommandsList S.toFinset Φ₀ Φ₁) :=
    hperm_sort.trans (detectDiffList_perm hnd Φ₀ Φ₁)
  have hhon : HonorsOrder T res.1 := by
    simpa [res, updateDetector] using orderRelSort_honorsOrder T (detectDiffList S Φ₀ Φ₁)
  have hagree' : ∀ n, n ∉ S.toFinset → Φ₀ n = Φ₁ n := fun n hn ↦
    hagree n (by simpa using hn)
  obtain ⟨hsim, heval⟩ := updateDetection_of_perm_honorsOrder S.toFinset hagree' hperm hhon
  have hsteps : res.2 ≤ 3 * (detectDiffList S Φ₀ Φ₁).length ^ 2 :=
    (orderRelSort_steps_le T (detectDiffList S Φ₀ Φ₁)).2
  have hlen : res.1.toList.length = (detectDiffList S Φ₀ Φ₁).length := hperm_sort.length_eq
  exact ⟨hsim, hhon, hperm, heval, hlen ▸ hsteps⟩

/-- Theorem `` over finite node structures `[Finite N]`: no explicit node set
`S` is needed. -/
theorem updateDetection_finite [Finite N] {T : NodeStructure N}
    (Φ₀ Φ₁ : Filesystem T D F E) :
    ∃ α : CommandSeq N D F E,
      Simple α ∧ HonorsOrder T α ∧ evalSeq T α Φ₀ = some Φ₁ ∧
        (∀ σ ∈ α.toList, Φ₀ σ.node ≠ Φ₁ σ.node ∧ σ = ⟨σ.node, (Φ₀ σ.node).tp, Φ₁ σ.node⟩) := by
  classical
  have instFin : Fintype N := Fintype.ofFinite N
  obtain ⟨α, hsim, hhon, hperm, heval⟩ :=
    exists_updateSeq (T := T) (Finset.univ : Finset N) (Φ₀ := Φ₀) (Φ₁ := Φ₁)
      (fun n hn ↦ absurd (Finset.mem_univ n) hn)
  refine ⟨α, hsim, hhon, heval, fun σ hσ ↦ ?_⟩
  obtain ⟨n, _, hne, rfl⟩ := mem_diffCommandsList_iff.mp (hperm.mem_iff.mp hσ)
  exact ⟨hne, rfl⟩

end UpdateDetectionTheorem1

section UpdateDetectionTheorem2

variable {N : Type u} {D : Type v} {F : Type w} {E : Type z}

private def indepBool [DecidableEq N] {T : NodeStructure N} [DecidableRel T.lt]
    (τ σ : Command N D F E) : Bool :=
  decide (τ.node ≠ σ.node) &&
    ((decide (τ.node ≠ σ.node) && !decide (T.lt τ.node σ.node) && !decide (T.lt σ.node τ.node)) ||
      (decide (T.lt τ.node σ.node) && ((decide (τ.inType = .dir) && decide (τ.outType = .dir)) ||
        (decide (σ.inType = .empty) && decide (σ.outType = .empty)))) ||
      (decide (T.lt σ.node τ.node) && ((decide (σ.inType = .dir) && decide (σ.outType = .dir)) ||
        (decide (τ.inType = .empty) && decide (τ.outType = .empty)))))

private theorem indepBool_eq_true [DecidableEq N] {T : NodeStructure N} [DecidableRel T.lt]
    (τ σ : Command N D F E) : indepBool (T := T) τ σ = true ↔ Indep T τ σ := by
  unfold indepBool; rw [indep_iff]
  have hinc : (τ.node ≠ σ.node ∧ ¬ T.lt τ.node σ.node ∧ ¬ T.lt σ.node τ.node) ↔
      T.IndepNodes τ.node σ.node := by
    rw [T.indepNodes_iff, T.le_iff_eq_or_lt, T.le_iff_eq_or_lt]; tauto
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    decide_eq_true_eq]; rw [← hinc]; tauto

private def splitAtSameNode [DecidableEq N] (n : N) :
    List (Command N D F E) →
      Option (List (Command N D F E) × Command N D F E × List (Command N D F E)) × ℕ
  | [] => (none, 0)
  | x :: xs =>
    if x.node = n then (some ([], x, xs), 1)
    else
      let r := splitAtSameNode n xs
      (r.1.map (fun (pre, τ, mid) ↦ (x :: pre, τ, mid)), r.2 + 1)

private theorem splitAtSameNode_none [DecidableEq N] {n : N} {l : List (Command N D F E)}
    {k : ℕ} (h : splitAtSameNode n l = (none, k)) :
    (∀ x ∈ l, x.node ≠ n) ∧ k ≤ l.length := by
  induction l generalizing k with
  | nil => simp [splitAtSameNode] at h; exact ⟨(fun _ hx ↦ by cases hx), by omega⟩
  | cons x xs ih =>
    unfold splitAtSameNode at h
    dsimp only at h
    split_ifs at h with hxn
    · simp at h
    · cases hxs : splitAtSameNode n xs with
      | mk opt k' =>
        rw [hxs] at h
        cases opt with
        | none =>
          simp only [Option.map_none, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩
          obtain ⟨hall, hlen⟩ := ih hxs
          refine ⟨fun y hy ↦ ?_, by simp; omega⟩
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact hxn
          · exact hall y hy'
        | some pr =>
          simp at h

private theorem splitAtSameNode_some [DecidableEq N] {n : N} {l : List (Command N D F E)}
    {pre mid : List (Command N D F E)} {τ : Command N D F E} {k : ℕ}
    (h : splitAtSameNode n l = (some (pre, τ, mid), k)) :
    l = pre ++ τ :: mid ∧ τ.node = n ∧ k ≤ l.length := by
  induction l generalizing pre mid τ k with
  | nil => simp [splitAtSameNode] at h
  | cons x xs ih =>
    unfold splitAtSameNode at h
    dsimp only at h
    split_ifs at h with hxn
    · simp only [Prod.mk.injEq, Option.some.injEq] at h
      rcases h with ⟨hp, rfl⟩
      rcases hp with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, hxn, by simp⟩
    · cases hxs : splitAtSameNode n xs with
      | mk opt k' =>
        rw [hxs] at h
        cases opt with
        | none => simp at h
        | some pr =>
          rcases pr with ⟨pre', τ', mid'⟩
          simp only [Option.map_some, Prod.mk.injEq, Option.some.injEq] at h
          rcases h with ⟨hp, rfl⟩
          rcases hp with ⟨rfl, rfl, rfl⟩
          obtain ⟨heq, htn, hk⟩ := ih hxs
          exact ⟨by simp [heq], htn, by simp; omega⟩

private def splitFrontIndep [DecidableEq N] {T : NodeStructure N} [DecidableRel T.lt]
    (τ : Command N D F E) :
    List (Command N D F E) → (List (Command N D F E) × List (Command N D F E)) × ℕ
  | [] => (([], []), 0)
  | x :: xs =>
    if indepBool (T := T) τ x then
      let r := splitFrontIndep (T := T) τ xs
      ((x :: r.1.1, r.1.2), r.2 + 1)
    else (([], x :: xs), 1)

private theorem splitFrontIndep_spec [DecidableEq N] {T : NodeStructure N} [DecidableRel T.lt]
    (τ : Command N D F E) (mid : List (Command N D F E)) :
    let r := splitFrontIndep (T := T) τ mid
    r.1.1 ++ r.1.2 = mid ∧
      (∀ x ∈ r.1.1, Indep T τ x) ∧
      (∀ τ' midRest, r.1.2 = τ' :: midRest → ¬ Indep T τ τ') ∧
      r.2 ≤ mid.length := by
  induction mid with
  | nil => simp [splitFrontIndep]
  | cons x xs ih =>
    unfold splitFrontIndep
    dsimp only
    split_ifs with hix
    · rcases ih with ⟨happ, hind, hhead, hlen⟩
      refine ⟨by simp [happ], fun y hy ↦ ?_, hhead, by simp; omega⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact (indepBool_eq_true τ y).mp hix
      · exact hind y hy'
    · refine ⟨rfl, (fun y hy ↦ by cases hy), fun τ' midRest heq ↦ ?_, by simp⟩
      obtain ⟨rfl, _⟩ := List.cons.inj heq
      exact fun hi ↦ hix ((indepBool_eq_true τ x).mpr hi)

private def allIndepLeft [DecidableEq N] {T : NodeStructure N} [DecidableRel T.lt]
    (σ : Command N D F E) : List (Command N D F E) → Bool × ℕ
  | [] => (true, 0)
  | x :: xs =>
    if indepBool (T := T) x σ then
      let r := allIndepLeft (T := T) σ xs
      (r.1, r.2 + 1)
    else (false, 1)

private theorem allIndepLeft_spec [DecidableEq N] {T : NodeStructure N} [DecidableRel T.lt]
    (σ : Command N D F E) (l : List (Command N D F E)) :
    let r := allIndepLeft (T := T) σ l
    (r.1 = true ↔ ∀ x ∈ l, Indep T x σ) ∧ r.2 ≤ l.length := by
  induction l with
  | nil => simp [allIndepLeft]
  | cons x xs ih =>
    unfold allIndepLeft
    dsimp only
    split_ifs with hix
    · rcases ih with ⟨hiff, hlen⟩
      refine ⟨⟨fun h y hy ↦ ?_, fun hall ↦ hiff.mpr fun y hy ↦ hall y (List.mem_cons_of_mem x hy)⟩,
        by simp; omega⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact (indepBool_eq_true y σ).mp hix
      · exact hiff.mp h y hy'
    · refine ⟨⟨fun h ↦ by simp at h, fun hall ↦ False.elim ?_⟩, by simp⟩
      exact hix ((indepBool_eq_true x σ).mpr (hall x (List.mem_cons_self ..)))

private theorem wequiv_zero_of_exists_not_indep_right {T : NodeStructure N}
    {τ τ' σ : Command N D F E} (hnode : τ.node = σ.node) (hord_ττ' : OrderRel T τ τ') :
    ∀ (mid' : List (Command N D F E)),
      Simple (FreeMonoid.ofList (τ :: τ' :: mid')) →
      Simple (FreeMonoid.ofList ((τ' :: mid') ++ [σ])) →
      (∃ x ∈ τ' :: mid', ¬ Indep T x σ) →
      Wequiv T (listW (τ :: (τ' :: mid') ++ [σ])) 0 := by
  intro mid'
  induction mid' using List.reverseRecOn with
  | nil =>
    intro _ hs_r hex
    have hne : τ'.node ≠ σ.node := by
      simpa using Simple.disjoint_nodes_of_append hs_r (by simp) (by simp)
    have hnind : ¬ Indep T τ' σ := by
      rcases hex with ⟨x, hx, hnx⟩
      simp only [List.mem_singleton] at hx
      exact hx ▸ hnx
    by_cases hord_τ'σ : OrderRel T τ' σ
    · exfalso
      rcases transGen_orderRel_dir ((Relation.TransGen.single hord_ττ').tail hord_τ'σ) with
        ⟨_, _, hlt⟩ | ⟨_, _, hlt⟩ <;> exact T.lt_irrefl _ (hnode ▸ hlt)
    · have heq : τ :: [τ'] ++ [σ] = [τ] ++ [τ', σ] ++ [] := by simp
      rw [heq]
      exact wequiv_zero_of_subword [τ] [τ', σ] [] (Wequiv.break_diff hne hord_τ'σ hnind)
  | append_singleton mid'' σ' ih =>
    intro hs_l hs_r hex
    have hσ'_ne_σ : σ'.node ≠ σ.node := by
      have hs : Simple (FreeMonoid.ofList ((τ' :: mid'' ++ [σ']) ++ [σ])) := by simpa using hs_r
      exact Simple.disjoint_nodes_of_append hs (by simp) (by simp)
    by_cases hind : Indep T σ' σ
    · have hswap : Wequiv T (listW (τ :: (τ' :: (mid'' ++ [σ'])) ++ [σ]))
          (listW ((τ :: (τ' :: mid'') ++ [σ]) ++ [σ'])) := by
        have heq₁ : τ :: (τ' :: (mid'' ++ [σ'])) ++ [σ] =
            (τ :: τ' :: mid'') ++ [σ', σ] ++ [] := by simp [List.append_assoc]
        have heq₂ : (τ :: (τ' :: mid'') ++ [σ]) ++ [σ'] =
            (τ :: τ' :: mid'') ++ [σ, σ'] ++ [] := by simp [List.append_assoc]
        rw [heq₁, heq₂]
        exact wequiv_ofList_congr_mid (τ :: τ' :: mid'') [σ', σ] [σ, σ'] [] (Wequiv.swap hind)
      have hs_l' : Simple (FreeMonoid.ofList (τ :: τ' :: mid'')) := Simple.sublist (by simp) hs_l
      have hs_r' : Simple (FreeMonoid.ofList ((τ' :: mid'') ++ [σ])) :=
        Simple.sublist (by simp) hs_r
      have hex' : ∃ x ∈ τ' :: mid'', ¬ Indep T x σ := by
        obtain ⟨x, hx, hnx⟩ := hex
        simp only [List.mem_cons, List.mem_append] at hx
        rcases hx with rfl | hx'' | hx_s
        · exact ⟨x, List.mem_cons_self .., hnx⟩
        · exact ⟨x, List.mem_cons_of_mem τ' hx'', hnx⟩
        · simp only [List.not_mem_nil, or_false] at hx_s
          exact absurd (hx_s ▸ hind) hnx
      have hsub := ih hs_l' hs_r' hex'
      refine hswap.trans ?_
      have heq₃ : (τ :: (τ' :: mid'') ++ [σ]) ++ [σ'] =
          [] ++ (τ :: (τ' :: mid'') ++ [σ]) ++ [σ'] := by simp
      rw [heq₃]
      exact wequiv_zero_of_subword [] (τ :: (τ' :: mid'') ++ [σ]) [σ'] hsub
    · by_cases hord_σ'σ : OrderRel T σ' σ
      · have hs_r' : Simple (FreeMonoid.ofList ((τ' :: mid'' ++ [σ']) ++ [σ])) := by
          simpa [List.append_assoc] using hs_r
        have h0_r := wequiv_zero_of_orderRel_neighbors_same_node (l_mid := τ' :: mid'' ++ [σ'])
          hnode (List.mem_cons_self ..) (by simp) hord_ττ' hord_σ'σ hs_r'
        have heq₃ : τ :: (τ' :: (mid'' ++ [σ'])) ++ [σ] =
            [τ] ++ ((τ' :: mid'' ++ [σ']) ++ [σ]) ++ [] := by simp [List.append_assoc]
        rw [heq₃]
        exact wequiv_zero_of_subword [τ] ((τ' :: mid'' ++ [σ']) ++ [σ]) [] h0_r
      · have heq₁ : τ :: (τ' :: (mid'' ++ [σ'])) ++ [σ] =
            (τ :: τ' :: mid'') ++ [σ', σ] ++ [] := by simp [List.append_assoc]
        rw [heq₁]
        exact wequiv_zero_of_subword (τ :: τ' :: mid'') [σ', σ] []
          (Wequiv.break_diff hσ'_ne_σ hord_σ'σ hind)

private theorem eqStep_ofList_congr_mid {T : NodeStructure N}
    (pre mid₁ mid₂ post : List (Command N D F E))
    (h : Relation.ReflTransGen (EqStep T) (listW mid₁) (listW mid₂)) :
    Relation.ReflTransGen (EqStep T) (listW (pre ++ mid₁ ++ post))
      (listW (pre ++ mid₂ ++ post)) := by
  rw [listW_append, listW_append, listW_append, listW_append]
  suffices ∀ {w₁ w₂ : CommandWord N D F E},
      Relation.ReflTransGen (EqStep T) w₁ w₂ →
      Relation.ReflTransGen (EqStep T) (listW pre * w₁ * listW post)
        (listW pre * w₂ * listW post) by
    simpa [mul_assoc] using this h
  intro w₁ w₂ hw
  induction hw with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact ih.tail ((hstep.mul_left (listW pre)).mul_right (listW post))

private theorem eqStep_pull_tau_right {T : NodeStructure N}
    (τ : Command N D F E) (mid₁ : List (Command N D F E)) (hind : ∀ x ∈ mid₁, Indep T τ x)
    (suf : List (Command N D F E)) :
    Relation.ReflTransGen (EqStep T) (listW (τ :: mid₁ ++ suf))
      (listW (mid₁ ++ [τ] ++ suf)) := by
  induction mid₁ with
  | nil => exact Relation.ReflTransGen.refl
  | cons x xs ih =>
    have hx : Indep T τ x := hind x (List.mem_cons_self ..)
    have hxs : ∀ y ∈ xs, Indep T τ y := fun y hy ↦ hind y (List.mem_cons_of_mem x hy)
    have h1 : Relation.ReflTransGen (EqStep T) (listW (τ :: (x :: xs) ++ suf))
        (listW ([x] ++ (τ :: xs ++ suf))) := by
      have heq₁ : τ :: (x :: xs) ++ suf = [] ++ [τ, x] ++ (xs ++ suf) := by simp
      have heq₂ : [x] ++ (τ :: xs ++ suf) = [] ++ [x, τ] ++ (xs ++ suf) := by simp
      rw [heq₁, heq₂]
      exact eqStep_ofList_congr_mid [] [τ, x] [x, τ] (xs ++ suf)
        (Relation.ReflTransGen.single
          (by simpa [listW, pairW, singleW, WithZero.coe_mul] using EqStep.swap (T := T) 1 1 hx))
    have h2 : Relation.ReflTransGen (EqStep T) (listW ([x] ++ (τ :: xs ++ suf) ++ []))
        (listW ([x] ++ (xs ++ [τ] ++ suf) ++ [])) :=
      eqStep_ofList_congr_mid [x] (τ :: xs ++ suf) (xs ++ [τ] ++ suf) [] (ih hxs)
    simpa [List.append_assoc] using h1.trans (by simpa [List.append_nil] using h2)

private theorem eqStep_pull_sigma_left {T : NodeStructure N}
    (σ : Command N D F E) (pre : List (Command N D F E))
    (mid₂ : List (Command N D F E)) (hind : ∀ y ∈ mid₂, Indep T y σ) :
    Relation.ReflTransGen (EqStep T) (listW (pre ++ mid₂ ++ [σ]))
      (listW (pre ++ [σ] ++ mid₂)) := by
  induction mid₂ using List.reverseRecOn with
  | nil => simp [Relation.ReflTransGen.refl]
  | append_singleton xs y ih =>
    have hy : Indep T y σ := hind y (by simp)
    have hxs : ∀ z ∈ xs, Indep T z σ := fun z hz ↦ hind z (List.mem_append_left [y] hz)
    have h1 : Relation.ReflTransGen (EqStep T) (listW (pre ++ (xs ++ [y]) ++ [σ]))
        (listW ((pre ++ xs) ++ [σ, y])) := by
      have heq₁ : pre ++ (xs ++ [y]) ++ [σ] = (pre ++ xs) ++ [y, σ] ++ [] := by
        simp [List.append_assoc]
      have heq₂ : (pre ++ xs) ++ [σ, y] = (pre ++ xs) ++ [σ, y] ++ [] := by simp
      rw [heq₁, heq₂]
      exact eqStep_ofList_congr_mid (pre ++ xs) [y, σ] [σ, y] []
        (Relation.ReflTransGen.single
          (by simpa [listW, pairW, singleW, WithZero.coe_mul] using EqStep.swap (T := T) 1 1 hy))
    have h2 : Relation.ReflTransGen (EqStep T) (listW ([] ++ (pre ++ xs ++ [σ]) ++ [y]))
        (listW ([] ++ (pre ++ [σ] ++ xs) ++ [y])) :=
      eqStep_ofList_congr_mid [] (pre ++ xs ++ [σ]) (pre ++ [σ] ++ xs) [y] (ih hxs)
    simpa [List.append_assoc] using h1.trans (by simpa [List.append_assoc] using h2)

private def stepSimplify [DecidableEq N] {T : NodeStructure N} [DecidableRel T.lt]
    (acc : List (Command N D F E)) (σ : Command N D F E) :
    Option (List (Command N D F E)) × ℕ :=
  let sp := splitAtSameNode σ.node acc
  match sp.1 with
  | none => (some (acc ++ [σ]), sp.2)
  | some (pre, τ, mid) =>
    let sf := splitFrontIndep (T := T) τ mid
    match sf.1.2 with
    | [] =>
      if τ.outType = σ.inType then
        (some (pre ++ sf.1.1 ++ [⟨τ.node, τ.inType, σ.outVal⟩]), sp.2 + sf.2)
      else (none, sp.2 + sf.2)
    | τ' :: midRest =>
      if !orderRelBool T τ τ' then (none, sp.2 + sf.2 + 1)
      else
        let al := allIndepLeft (T := T) σ (τ' :: midRest)
        if al.1 && decide (τ.outType = σ.inType) then
          (some (pre ++ sf.1.1 ++ [⟨τ.node, τ.inType, σ.outVal⟩] ++ (τ' :: midRest)),
            sp.2 + sf.2 + 1 + al.2)
        else (none, sp.2 + sf.2 + 1 + al.2)

private theorem simple_replace_mid {pre mid mid₁ mid₂ : List (Command N D F E)}
    {τ σ : Command N D F E} (hmid : mid₁ ++ mid₂ = mid)
    (hsim : Simple (FreeMonoid.ofList (pre ++ τ :: mid))) :
    Simple (FreeMonoid.ofList (pre ++ mid₁ ++ [⟨τ.node, τ.inType, σ.outVal⟩] ++ mid₂)) := by
  let ω : Command N D F E := ⟨τ.node, τ.inType, σ.outVal⟩
  have hperm : ((pre ++ mid₁ ++ [ω] ++ mid₂).map Command.node).Perm
      ((pre ++ τ :: mid).map Command.node) := by
    rw [← hmid]
    simp only [List.append_assoc, List.map_append, List.map_cons, List.map_nil]
    have hp1 : (mid₁.map Command.node ++ ω.node :: mid₂.map Command.node).Perm
        (τ.node :: (mid₁.map Command.node ++ mid₂.map Command.node)) := by
      change (mid₁.map Command.node ++ τ.node :: mid₂.map Command.node).Perm _
      exact List.perm_middle
    exact (List.Perm.append_left (pre.map Command.node) hp1).trans (by simp)
  rw [simple_ofList_iff] at hsim ⊢
  exact hperm.nodup_iff.mpr hsim

private theorem stepSimplify_spec [DecidableEq N] {T : NodeStructure N} [DecidableRel T.lt]
    (acc : List (Command N D F E)) (σ : Command N D F E)
    (hsim : Simple (FreeMonoid.ofList acc)) :
    (stepSimplify (T := T) acc σ).2 ≤ 3 * acc.length ∧
      match (stepSimplify (T := T) acc σ).1 with
      | some acc' =>
        Simple (FreeMonoid.ofList acc') ∧
          acc'.length ≤ acc.length + 1 ∧
          (∀ rest : List (Command N D F E),
            Wxle T (listW (acc ++ σ :: rest)) (listW (acc' ++ rest)) ∧
              (Wequiv T (listW (acc' ++ rest)) 0 → Wequiv T (listW (acc ++ σ :: rest)) 0))
      | none => Wequiv T (listW (acc ++ [σ])) 0 := by
  unfold stepSimplify
  dsimp only
  cases hsp : splitAtSameNode σ.node acc with
  | mk opt k1 =>
    cases opt with
    | none =>
      obtain ⟨hall, hk1⟩ := splitAtSameNode_none hsp
      have hsim' : Simple (FreeMonoid.ofList (acc ++ [σ])) := by
        rw [show FreeMonoid.ofList (acc ++ [σ]) = FreeMonoid.ofList acc * FreeMonoid.of σ from
          freeMonoid_eq_of_toList_eq (by simp), Simple.mul_of]
        exact ⟨hsim, hall⟩
      dsimp only
      refine ⟨by omega, hsim', by simp, fun rest ↦ ?_⟩
      have heq : (acc ++ [σ]) ++ rest = acc ++ σ :: rest := by simp [List.append_assoc]
      rw [heq]
      exact ⟨Wxle.refl T _, id⟩
    | some trip =>
      rcases trip with ⟨pre, τ, mid⟩
      obtain ⟨hacc, hnode, hk1⟩ := splitAtSameNode_some hsp
      have hacc_len : acc.length = pre.length + 1 + mid.length := by
        rw [hacc, List.length_append, List.length_cons]; omega
      have hs_mid_l : Simple (FreeMonoid.ofList (τ :: mid)) :=
        Simple.of_append_right (hacc ▸ hsim)
      have hs_mid_r : Simple (FreeMonoid.ofList (mid ++ [σ])) := by
        have hs_l' : Simple (FreeMonoid.of τ * FreeMonoid.ofList mid) := by
          simpa [FreeMonoid.ofList_cons] using hs_mid_l
        obtain ⟨hdisj, hsmid⟩ := Simple.of_mul.mp hs_l'
        rw [show FreeMonoid.ofList (mid ++ [σ]) = FreeMonoid.ofList mid * FreeMonoid.of σ from
          freeMonoid_eq_of_toList_eq (by simp), Simple.mul_of]
        exact ⟨hsmid, fun x hx ↦ hnode ▸ hdisj x hx⟩
      have hsf := splitFrontIndep_spec (T := T) τ mid
      dsimp only at hsf
      rcases hsf with ⟨hmid_eq, hind_f, hhead_f, hk2⟩
      cases hm2 : (splitFrontIndep (T := T) τ mid).1.2 with
      | nil =>
        rw [hm2, List.append_nil] at hmid_eq
        have hind_m : ∀ x ∈ mid, Indep T τ x := hmid_eq ▸ hind_f
        simp only [hm2]
        rw [hmid_eq]
        by_cases htp : τ.outType = σ.inType
        · simp only [htp, ↓reduceIte]
          let ω : Command N D F E := ⟨τ.node, τ.inType, σ.outVal⟩
          have hsim' : Simple (FreeMonoid.ofList (pre ++ mid ++ [ω])) := by
            have hsr := simple_replace_mid (pre := pre) (mid := mid) (mid₁ := mid) (mid₂ := [])
              (τ := τ) (σ := σ) (by simp) (hacc ▸ hsim)
            simpa [ω, List.append_assoc] using hsr
          have hlen' : (pre ++ mid ++ [ω]).length ≤ acc.length + 1 := by
            simp [hacc_len]; omega
          refine ⟨by omega, hsim', hlen', fun rest ↦ ?_⟩
          have hr_sw : Relation.ReflTransGen (EqStep T) (listW (acc ++ σ :: rest))
              (listW ((pre ++ mid) ++ [τ, σ] ++ rest)) := by
            have ha : acc ++ σ :: rest = pre ++ (τ :: mid ++ [σ]) ++ rest := by
              simp [hacc, List.append_assoc]
            have hb : (pre ++ mid) ++ [τ, σ] ++ rest = pre ++ (mid ++ [τ] ++ [σ]) ++ rest := by
              simp [List.append_assoc]
            rw [ha, hb]
            exact eqStep_ofList_congr_mid pre (τ :: mid ++ [σ]) (mid ++ [τ] ++ [σ]) rest
              (eqStep_pull_tau_right τ mid hind_m [σ])
          have heq_fin : (pre ++ mid ++ [ω]) ++ rest = (pre ++ mid) ++ [ω] ++ rest := by
            simp [List.append_assoc, ω]
          rw [heq_fin]
          exact ⟨(Wxle.of_eqStep_reflTransGen hr_sw).trans
              (wxle_ofList_congr_mid (pre ++ mid) [τ, σ] [ω] rest (Wxle.contract hnode htp)),
            fun h0 ↦ Wequiv.trans ((wequiv_def T _ _).mpr (Or.inl hr_sw))
              (wequiv_zero_of_contract_pair hnode htp h0)⟩
        · simp only [htp, ↓reduceIte]
          refine ⟨by omega, ?_⟩
          have hr_sw : Relation.ReflTransGen (EqStep T) (listW (acc ++ [σ]))
              (listW ((pre ++ mid) ++ [τ, σ] ++ [])) := by
            have ha : acc ++ [σ] = pre ++ (τ :: mid ++ [σ]) ++ [] := by
              simp [hacc, List.append_assoc]
            have hb : (pre ++ mid) ++ [τ, σ] ++ [] = pre ++ (mid ++ [τ] ++ [σ]) ++ [] := by
              simp [List.append_assoc]
            rw [ha, hb]
            exact eqStep_ofList_congr_mid pre (τ :: mid ++ [σ]) (mid ++ [τ] ++ [σ]) []
              (eqStep_pull_tau_right τ mid hind_m [σ])
          exact Wequiv.trans ((wequiv_def T _ _).mpr (Or.inl hr_sw))
            (wequiv_zero_of_subword (pre ++ mid) [τ, σ] [] (Wequiv.break_same hnode htp))
      | cons τ' midRest =>
        simp only [hm2]
        have hnind_ττ' : ¬ Indep T τ τ' := hhead_f τ' midRest hm2
        have hmid_len : mid.length ≥ 1 := by
          have := congrArg List.length hmid_eq
          rw [hm2, List.length_append, List.length_cons] at this
          omega
        by_cases hord_ττ' : OrderRel T τ τ'
        · have hord_b : orderRelBool T τ τ' = true := (orderRelBool_eq_true T τ τ').mpr hord_ττ'
          simp only [hord_b, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hal := allIndepLeft_spec (T := T) σ (τ' :: midRest)
          dsimp only at hal
          rcases hal with ⟨hal_iff, hal_len⟩
          have hal_le_mid : (allIndepLeft (T := T) σ (τ' :: midRest)).2 ≤ mid.length := by
            have := congrArg List.length hmid_eq
            rw [hm2, List.length_append] at this
            omega
          by_cases hcond :
              (allIndepLeft (T := T) σ (τ' :: midRest)).1 = true ∧ τ.outType = σ.inType
          · have hbool : ((allIndepLeft (T := T) σ (τ' :: midRest)).1 &&
                decide (τ.outType = σ.inType)) = true := by
              rw [hcond.1, Bool.true_and, decide_eq_true_eq]
              exact hcond.2
            simp only [hbool, ↓reduceIte]
            let mid₁ := (splitFrontIndep (T := T) τ mid).1.1
            let mid₂ := τ' :: midRest
            let ω : Command N D F E := ⟨τ.node, τ.inType, σ.outVal⟩
            have hmid_eq' : mid₁ ++ mid₂ = mid := by simpa [mid₁, mid₂, hm2] using hmid_eq
            have hind_r : ∀ y ∈ mid₂, Indep T y σ := hal_iff.mp hcond.1
            have hsim' : Simple (FreeMonoid.ofList (pre ++ mid₁ ++ [ω] ++ mid₂)) :=
              simple_replace_mid hmid_eq' (hacc ▸ hsim)
            have hlen' : (pre ++ mid₁ ++ [ω] ++ mid₂).length ≤ acc.length + 1 := by
              have hl := congrArg List.length hmid_eq'
              rw [List.length_append] at hl
              simp only [List.length_append, List.length_cons, List.length_nil, hacc_len]
              omega
            refine ⟨by omega, hsim', hlen', fun rest ↦ ?_⟩
            have hr_sw : Relation.ReflTransGen (EqStep T) (listW (acc ++ σ :: rest))
                (listW ((pre ++ mid₁) ++ [τ, σ] ++ (mid₂ ++ rest))) := by
              have hr_a : Relation.ReflTransGen (EqStep T)
                  (listW (pre ++ (τ :: mid₁ ++ (mid₂ ++ [σ])) ++ rest))
                  (listW (pre ++ (mid₁ ++ [τ] ++ (mid₂ ++ [σ])) ++ rest)) :=
                eqStep_ofList_congr_mid pre (τ :: mid₁ ++ (mid₂ ++ [σ]))
                  (mid₁ ++ [τ] ++ (mid₂ ++ [σ])) rest
                  (eqStep_pull_tau_right τ mid₁ hind_f (mid₂ ++ [σ]))
              have hr_b : Relation.ReflTransGen (EqStep T)
                  (listW ((pre ++ mid₁ ++ [τ]) ++ (mid₂ ++ [σ]) ++ rest))
                  (listW ((pre ++ mid₁ ++ [τ]) ++ ([σ] ++ mid₂) ++ rest)) :=
                eqStep_ofList_congr_mid (pre ++ mid₁ ++ [τ]) (mid₂ ++ [σ]) ([σ] ++ mid₂) rest
                  (by simpa using eqStep_pull_sigma_left σ [] mid₂ hind_r)
              have ha' : pre ++ (τ :: mid₁ ++ (mid₂ ++ [σ])) ++ rest = acc ++ σ :: rest := by
                simp [hacc, ← hmid_eq', List.append_assoc]
              have hb' : pre ++ (mid₁ ++ [τ] ++ (mid₂ ++ [σ])) ++ rest =
                  (pre ++ mid₁ ++ [τ]) ++ (mid₂ ++ [σ]) ++ rest := by
                simp [List.append_assoc]
              have hc' : (pre ++ mid₁ ++ [τ]) ++ ([σ] ++ mid₂) ++ rest =
                  (pre ++ mid₁) ++ [τ, σ] ++ (mid₂ ++ rest) := by
                simp [List.append_assoc]
              rw [← ha']; rw [hb'] at hr_a; rw [hc'] at hr_b
              exact hr_a.trans hr_b
            have heq_fin : (pre ++ mid₁ ++ [ω] ++ mid₂) ++ rest =
                (pre ++ mid₁) ++ [ω] ++ (mid₂ ++ rest) := by
              simp [List.append_assoc]
            change Wxle T (listW (acc ++ σ :: rest))
                (listW ((pre ++ mid₁ ++ [ω] ++ mid₂) ++ rest)) ∧
              (Wequiv T (listW ((pre ++ mid₁ ++ [ω] ++ mid₂) ++ rest)) 0 →
                Wequiv T (listW (acc ++ σ :: rest)) 0)
            rw [heq_fin]
            exact ⟨(Wxle.of_eqStep_reflTransGen hr_sw).trans
                (wxle_ofList_congr_mid (pre ++ mid₁) [τ, σ] [ω] (mid₂ ++ rest)
                  (Wxle.contract hnode hcond.2)),
              fun h0 ↦ Wequiv.trans ((wequiv_def T _ _).mpr (Or.inl hr_sw))
                (wequiv_zero_of_contract_pair hnode hcond.2 h0)⟩
          · have hbool : ((allIndepLeft (T := T) σ (τ' :: midRest)).1 &&
                decide (τ.outType = σ.inType)) = false := by
              rw [Bool.and_eq_false_iff, Bool.eq_false_iff, decide_eq_false_iff_not]
              push Not at hcond
              by_cases h1 : (allIndepLeft (T := T) σ (τ' :: midRest)).1 = true
              · exact Or.inr (hcond h1)
              · exact Or.inl h1
            simp only [hbool, Bool.false_eq_true, ↓reduceIte]
            refine ⟨by omega, ?_⟩
            let mid₁ := (splitFrontIndep (T := T) τ mid).1.1
            let mid₂ := τ' :: midRest
            have hmid_eq' : mid₁ ++ mid₂ = mid := by simpa [mid₁, mid₂, hm2] using hmid_eq
            have hr_a : Relation.ReflTransGen (EqStep T) (listW (acc ++ [σ]))
                (listW ((pre ++ mid₁) ++ (τ :: mid₂ ++ [σ]) ++ [])) := by
              have ha : acc ++ [σ] = pre ++ (τ :: mid₁ ++ (mid₂ ++ [σ])) ++ [] := by
                simp [hacc, ← hmid_eq', List.append_assoc]
              have hb : (pre ++ mid₁) ++ (τ :: mid₂ ++ [σ]) ++ [] =
                  pre ++ (mid₁ ++ [τ] ++ (mid₂ ++ [σ])) ++ [] := by
                simp [List.append_assoc]
              rw [ha, hb]
              exact eqStep_ofList_congr_mid pre (τ :: mid₁ ++ (mid₂ ++ [σ]))
                (mid₁ ++ [τ] ++ (mid₂ ++ [σ])) []
                (eqStep_pull_tau_right τ mid₁ hind_f (mid₂ ++ [σ]))
            by_cases hall_r : (allIndepLeft (T := T) σ mid₂).1 = true
            · have htp : τ.outType ≠ σ.inType := fun h ↦ hcond ⟨hall_r, h⟩
              have hind_r : ∀ y ∈ mid₂, Indep T y σ := hal_iff.mp hall_r
              have hr_b : Relation.ReflTransGen (EqStep T)
                  (listW ((pre ++ mid₁) ++ (τ :: mid₂ ++ [σ]) ++ []))
                  (listW ((pre ++ mid₁) ++ [τ, σ] ++ mid₂)) := by
                have hc : (pre ++ mid₁) ++ (τ :: mid₂ ++ [σ]) ++ [] =
                    (pre ++ mid₁ ++ [τ]) ++ (mid₂ ++ [σ]) ++ [] := by
                  simp [List.append_assoc]
                have hd : (pre ++ mid₁) ++ [τ, σ] ++ mid₂ =
                    (pre ++ mid₁ ++ [τ]) ++ ([σ] ++ mid₂) ++ [] := by
                  simp [List.append_assoc]
                rw [hc, hd]
                exact eqStep_ofList_congr_mid (pre ++ mid₁ ++ [τ]) (mid₂ ++ [σ]) ([σ] ++ mid₂) []
                  (by simpa using eqStep_pull_sigma_left σ [] mid₂ hind_r)
              exact Wequiv.trans ((wequiv_def T _ _).mpr (Or.inl (hr_a.trans hr_b)))
                (wequiv_zero_of_subword (pre ++ mid₁) [τ, σ] mid₂ (Wequiv.break_same hnode htp))
            · have hex : ∃ x ∈ τ' :: midRest, ¬ Indep T x σ := by
                by_contra hnone; push Not at hnone
                exact hall_r (hal_iff.mpr hnone)
              have hs_l' : Simple (FreeMonoid.ofList (τ :: τ' :: midRest)) := by
                have hsub : (τ :: τ' :: midRest).Sublist (τ :: mid) := by
                  rw [← hmid_eq']; exact List.Sublist.cons_cons τ (List.sublist_append_right _ _)
                exact Simple.sublist hsub hs_mid_l
              have hs_r' : Simple (FreeMonoid.ofList ((τ' :: midRest) ++ [σ])) := by
                have hsub : ((τ' :: midRest) ++ [σ]).Sublist (mid ++ [σ]) := by
                  rw [← hmid_eq']; exact (List.sublist_append_right _ _).append_right [σ]
                exact Simple.sublist hsub hs_mid_r
              have h0_seg := wequiv_zero_of_exists_not_indep_right hnode hord_ττ' midRest
                hs_l' hs_r' hex
              exact Wequiv.trans ((wequiv_def T _ _).mpr (Or.inl hr_a))
                (wequiv_zero_of_subword (pre ++ mid₁) (τ :: mid₂ ++ [σ]) [] h0_seg)
        · have hord_b : orderRelBool T τ τ' = false := by
            cases hb : orderRelBool T τ τ'
            · rfl
            · exact absurd ((orderRelBool_eq_true T τ τ').mp hb) hord_ττ'
          simp only [hord_b, Bool.not_false, ↓reduceIte]
          refine ⟨by omega, ?_⟩
          let mid₁ := (splitFrontIndep (T := T) τ mid).1.1
          have hmid_eq' : mid₁ ++ τ' :: midRest = mid := by simpa [mid₁, hm2] using hmid_eq
          have hττ'_ne : τ.node ≠ τ'.node := by
            have h1 : Simple (FreeMonoid.ofList ([τ] ++ mid)) := by simpa using hs_mid_l
            exact Simple.disjoint_nodes_of_append h1 (by simp)
              (hmid_eq' ▸ List.mem_append_right mid₁ (List.mem_cons_self ..))
          have hr_a : Relation.ReflTransGen (EqStep T) (listW (acc ++ [σ]))
              (listW ((pre ++ mid₁) ++ [τ, τ'] ++ (midRest ++ [σ]))) := by
            have ha : acc ++ [σ] = pre ++ (τ :: mid₁ ++ (τ' :: midRest ++ [σ])) ++ [] := by
              simp [hacc, ← hmid_eq', List.append_assoc]
            have hb : (pre ++ mid₁) ++ [τ, τ'] ++ (midRest ++ [σ]) =
                pre ++ (mid₁ ++ [τ] ++ (τ' :: midRest ++ [σ])) ++ [] := by
              simp [List.append_assoc]
            rw [ha, hb]
            exact eqStep_ofList_congr_mid pre (τ :: mid₁ ++ (τ' :: midRest ++ [σ]))
              (mid₁ ++ [τ] ++ (τ' :: midRest ++ [σ])) []
              (eqStep_pull_tau_right τ mid₁ hind_f (τ' :: midRest ++ [σ]))
          exact Wequiv.trans ((wequiv_def T _ _).mpr (Or.inl hr_a))
            (wequiv_zero_of_subword (pre ++ mid₁) [τ, τ'] (midRest ++ [σ])
              (Wequiv.break_diff hττ'_ne hord_ττ' hnind_ττ'))

private def simplifyLoop [DecidableEq N] {T : NodeStructure N} [DecidableRel T.lt] :
    List (Command N D F E) → List (Command N D F E) → Option (List (Command N D F E)) × ℕ
  | acc, [] => (some acc, 0)
  | acc, σ :: rest =>
    let r := stepSimplify (T := T) acc σ
    match r.1 with
    | none => (none, r.2)
    | some acc' =>
      let recRes := simplifyLoop (T := T) acc' rest
      (recRes.1, r.2 + recRes.2)

private theorem simplifyLoop_spec [DecidableEq N] {T : NodeStructure N} [DecidableRel T.lt] :
    ∀ (rest acc : List (Command N D F E)),
      Simple (FreeMonoid.ofList acc) →
      (simplifyLoop (T := T) acc rest).2 ≤ 3 * (acc.length + rest.length) * rest.length ∧
        match (simplifyLoop (T := T) acc rest).1 with
        | some res =>
          Simple (FreeMonoid.ofList res) ∧ Wxle T (listW (acc ++ rest)) (listW res)
        | none => Wequiv T (listW (acc ++ rest)) 0 := by
  intro rest
  induction rest with
  | nil =>
    intro acc hsim
    simp only [simplifyLoop, List.length_nil, add_zero, mul_zero, Std.le_refl, simple_iff,
      List.append_nil, Wxle.refl, and_true, true_and]
    exact simple_iff.mp hsim
  | cons σ rest ih =>
    intro acc hsim
    unfold simplifyLoop
    dsimp only
    have hstep := stepSimplify_spec (T := T) acc σ hsim
    cases hr : (stepSimplify (T := T) acc σ).1 with
    | none =>
      rw [hr] at hstep
      dsimp only at hstep ⊢
      refine ⟨?_, ?_⟩
      · have h1 : (stepSimplify (T := T) acc σ).2 ≤ 3 * acc.length := hstep.1
        have h2 : 3 * acc.length ≤ 3 * (acc.length + (rest.length + 1)) := by omega
        have h3 : 3 * (acc.length + (rest.length + 1)) ≤
            3 * (acc.length + (rest.length + 1)) * (rest.length + 1) := by
          calc 3 * (acc.length + (rest.length + 1))
              = 3 * (acc.length + (rest.length + 1)) * 1 := (Nat.mul_one _).symm
            _ ≤ 3 * (acc.length + (rest.length + 1)) * (rest.length + 1) :=
              Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.zero_le _))
        simp only [List.length_cons]
        omega
      · have heq : acc ++ σ :: rest = [] ++ (acc ++ [σ]) ++ rest := by simp [List.append_assoc]
        rw [heq]
        exact wequiv_zero_of_subword [] (acc ++ [σ]) rest hstep.2
    | some acc' =>
      rw [hr] at hstep
      dsimp only at hstep
      rcases hstep with ⟨hcost, hsim', hlen', hrel⟩
      obtain ⟨ih_cost, ih_spec⟩ := ih acc' hsim'
      have hcost_tot : (stepSimplify (T := T) acc σ).2 + (simplifyLoop (T := T) acc' rest).2 ≤
          3 * (acc.length + (σ :: rest).length) * (σ :: rest).length := by
        simp only [List.length_cons]
        have hn : acc'.length + rest.length ≤ acc.length + (rest.length + 1) := by omega
        have hmul1 : 3 * (acc'.length + rest.length) * rest.length ≤
            3 * (acc.length + (rest.length + 1)) * rest.length :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hn)
        have hmul2 : 3 * acc.length ≤ 3 * (acc.length + (rest.length + 1)) := by omega
        have hsplit : 3 * (acc.length + (rest.length + 1)) * (rest.length + 1) =
            3 * (acc.length + (rest.length + 1)) * rest.length +
              3 * (acc.length + (rest.length + 1)) :=
          Nat.mul_succ _ _
        omega
      refine ⟨hcost_tot, ?_⟩
      cases hrec : (simplifyLoop (T := T) acc' rest).1 with
      | none =>
        rw [hrec] at ih_spec
        exact (hrel rest).2 ih_spec
      | some res =>
        rw [hrec] at ih_spec
        exact ⟨ih_spec.1, (hrel rest).1.trans ih_spec.2⟩

/-- Computable quadratic-time sequence simplification algorithm implementing Theorem
``: scans left-to-right, locating any prior same-node command `τ`, commuting
`τ` ahead and `σ` backward when independent, and contracting `[τ, σ]` into a single command (or
returning `none` when a breaking pair arises). Returns `(simplified?, opCount)`. -/
def simplifySeqAlgo [DecidableEq N] (T : NodeStructure N) [DecidableRel T.lt]
    (αStar : CommandSeq N D F E) : Option (CommandSeq N D F E) × ℕ :=
  let r := simplifyLoop (T := T) [] αStar.toList
  (r.1.map FreeMonoid.ofList, r.2)

theorem simplifySeqAlgo_steps_le [DecidableEq N] (T : NodeStructure N) [DecidableRel T.lt]
    (αStar : CommandSeq N D F E) :
    (simplifySeqAlgo T αStar).2 ≤ 3 * αStar.toList.length ^ 2 := by
  unfold simplifySeqAlgo
  have h := (simplifyLoop_spec (T := T) αStar.toList [] Simple.one).1
  simpa [Nat.pow_two, mul_assoc] using h

theorem simplifySeqAlgo_spec [DecidableEq N] (T : NodeStructure N) [DecidableRel T.lt]
    (αStar : CommandSeq N D F E) :
    match (simplifySeqAlgo T αStar).1 with
    | some α => Simple α ∧ Wxle T (↑αStar : CommandWord N D F E) (↑α : CommandWord N D F E)
    | none => Wequiv T (↑αStar : CommandWord N D F E) 0 := by
  unfold simplifySeqAlgo
  have h := (simplifyLoop_spec (T := T) αStar.toList [] Simple.one).2
  dsimp only
  cases hres : (simplifyLoop (T := T) [] αStar.toList).1 with
  | none =>
    rw [hres] at h
    simpa [listW] using h
  | some res =>
    rw [hres] at h
    simpa [listW] using h

/-- Semantic consequence of `simplifySeqAlgo`: if `evalSeq T αStar Φ₀ = some Φ₁`, then
`simplifySeqAlgo T αStar` succeeds in `≤ 3 * αStar.toList.length ^ 2` steps and returns a simple
sequence `α` with `αStar ≤ʷ α` and `evalSeq T α Φ₀ = some Φ₁`. -/
theorem simplifySeqAlgo_of_evalSeq [DecidableEq N] (T : NodeStructure N) [DecidableRel T.lt]
    {αStar : CommandSeq N D F E} {Φ₀ Φ₁ : Filesystem T D F E}
    (heval : evalSeq T αStar Φ₀ = some Φ₁) :
    ∃ α : CommandSeq N D F E,
      (simplifySeqAlgo T αStar).1 = some α ∧
        Simple α ∧
        Wxle T (↑αStar : CommandWord N D F E) (↑α : CommandWord N D F E) ∧
        evalSeq T α Φ₀ = some Φ₁ ∧
        (simplifySeqAlgo T αStar).2 ≤ 3 * αStar.toList.length ^ 2 := by
  have hspec := simplifySeqAlgo_spec T αStar
  cases halgo : (simplifySeqAlgo T αStar).1 with
  | none =>
    rw [halgo] at hspec
    exfalso
    have hsem := (semEquiv_def _ _ _).mp (Wequiv.semEquiv hspec) Φ₀
    rw [evalWord_coe, evalWord_zero, heval] at hsem
    cases hsem
  | some α =>
    rw [halgo] at hspec
    have hext := (semExtends_def _ _ _).mp hspec.2.semExtends Φ₀
    rw [evalWord_coe, evalWord_coe, heval] at hext
    exact ⟨α, rfl, hspec.1, hspec.2, (hext (by simp)).symm, simplifySeqAlgo_steps_le T αStar⟩

/-- Theorem `` (existential form without decidability assumptions): if
`evalSeq T αStar Φ₀ = some Φ₁`, there exists a simple sequence `α` with `αStar ≤ʷ α` and
`evalSeq T α Φ₀ = some Φ₁`. -/
theorem update_of_seq_simple {T : NodeStructure N}
    {αStar : CommandSeq N D F E} {Φ₀ Φ₁ : Filesystem T D F E}
    (heval : evalSeq T αStar Φ₀ = some Φ₁) :
    ∃ α : CommandSeq N D F E,
      Simple α ∧
        Wxle T (↑αStar : CommandWord N D F E) (↑α : CommandWord N D F E) ∧
        evalSeq T α Φ₀ = some Φ₁ := by
  rcases exists_simple_wxle (T := T) αStar with h0 | ⟨α, hsim, hwx⟩
  · exfalso
    have hsem := (semEquiv_def _ _ _).mp (Wequiv.semEquiv h0) Φ₀
    rw [evalWord_coe, evalWord_zero, heval] at hsem
    cases hsem
  · have hext := (semExtends_def _ _ _).mp hwx.semExtends Φ₀
    rw [evalWord_coe, evalWord_coe, heval] at hext
    exact ⟨α, hsim, hwx, (hext (by simp)).symm⟩

end UpdateDetectionTheorem2

section InformalTheorem1AndExample

variable {N : Type u} {D : Type v} {F : Type w} {E : Type z}

/-- Theorem `` (Informal update detection summary):
(a) Given filesystems `Φ₀, Φ₁` differing only inside a finite node list `S` (`S.Nodup`),
`updateDetector S Φ₀ Φ₁` extracts difference commands on `S` and orders them in quadratic time
`≤ 3 * α.toList.length ^ 2` into a simple `≪`-honoring sequence `α` satisfying
`evalSeq T α Φ₀ = some Φ₁`;
(b) Given any sequence `αStar` with `evalSeq T αStar Φ₀ = some Φ₁`, `simplifySeqAlgo` computes a
simple sequence `α` with `αStar ≤ʷ α` and `evalSeq T α Φ₀ = some Φ₁` in quadratic time
`≤ 3 * αStar.toList.length ^ 2`. -/
theorem informal_update_detection [DecidableEq N] [DecidableEq D] [DecidableEq F] [DecidableEq E]
    (T : NodeStructure N) [DecidableRel T.lt] :
    (∀ (S : List N), S.Nodup → ∀ (Φ₀ Φ₁ : Filesystem T D F E),
      (∀ n, n ∉ S → Φ₀ n = Φ₁ n) →
      let res := updateDetector S Φ₀ Φ₁
      Simple res.1 ∧ HonorsOrder T res.1 ∧
        evalSeq T res.1 Φ₀ = some Φ₁ ∧ res.2 ≤ 3 * res.1.toList.length ^ 2) ∧
    (∀ (αStar : CommandSeq N D F E) (Φ₀ Φ₁ : Filesystem T D F E),
      evalSeq T αStar Φ₀ = some Φ₁ →
      ∃ α : CommandSeq N D F E,
        (simplifySeqAlgo T αStar).1 = some α ∧
        Simple α ∧ Wxle T (↑αStar : CommandWord N D F E) (↑α : CommandWord N D F E) ∧
        evalSeq T α Φ₀ = some Φ₁ ∧
        (simplifySeqAlgo T αStar).2 ≤ 3 * αStar.toList.length ^ 2) := by
  refine ⟨fun S hnd Φ₀ Φ₁ hagree ↦ ?_,
    fun αStar Φ₀ Φ₁ heval ↦ simplifySeqAlgo_of_evalSeq T heval⟩
  have h := updateDetector_correct hnd hagree
  exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩

@[elab_as_elim]
private theorem fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2)
    (i : Fin 3) : P i := by
  rcases i with ⟨_ | _ | _ | k, hk⟩
  exacts [h0, h1, h2, absurd hk (by omega)]

/-- Concrete 3-node filesystem tree (`0 → 1 → 2`) on `Fin 3`. -/
def threeNodeTree : NodeStructure (Fin 3) where
  parent
    | 0 => none
    | 1 => some 0
    | 2 => some 1
  wf := Subrelation.wf (r := InvImage (· < ·) Fin.val) (fun {p c} h ↦ by
    revert h; cases c using fin3_cases with
    | h0 => exact fun h ↦ by cases h
    | h1 | h2 => exact fun h ↦ by cases h; dsimp [InvImage]; decide)
    (InvImage.wf Fin.val Nat.lt_wfRel.wf)

private theorem threeNodeTree_parent_eq (n : Fin 3) : threeNodeTree.parent n =
    match n with | 0 => none | 1 => some 0 | 2 => some 1 := rfl

theorem threeNodeTree_lt_iff (a b : Fin 3) :
    threeNodeTree.lt a b ↔ (a = 0 ∧ b ≠ 0) ∨ (a = 1 ∧ b = 2) := by
  constructor
  · intro h; rw [threeNodeTree.lt_def] at h
    induction h using Relation.TransGen.head_induction_on with
    | single hp =>
      rw [threeNodeTree.parentRel_iff, threeNodeTree_parent_eq] at hp
      revert hp; cases b using fin3_cases with
      | h0 => exact fun h ↦ by cases h
      | h1 => exact fun h ↦ by cases h; exact .inl ⟨rfl, by decide⟩
      | h2 => exact fun h ↦ by cases h; exact .inr ⟨rfl, rfl⟩
    | @head x y hxy _ ih =>
      rw [threeNodeTree.parentRel_iff, threeNodeTree_parent_eq] at hxy
      revert hxy; cases y using fin3_cases with
      | h0 => exact fun h ↦ by cases h
      | h1 => exact fun h ↦ by cases h; rcases ih with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
      | h2 => exact fun h ↦ by cases h; rcases ih with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp at h1
  · have pr {p c : Fin 3} (h : threeNodeTree.parent c = some p) : threeNodeTree.lt p c := by
      rw [threeNodeTree.lt_def]; exact Relation.TransGen.single (threeNodeTree.parentRel_iff.mpr h)
    rintro (⟨rfl, hb⟩ | ⟨rfl, rfl⟩)
    · revert hb; cases b using fin3_cases with
      | h0 => exact fun h ↦ absurd rfl h
      | h1 => exact fun _ ↦ pr rfl
      | h2 => exact fun _ ↦ threeNodeTree.lt_trans (b := 1) (pr rfl) (pr rfl)
    · exact pr rfl

/-- Decidability of strict ancestry `threeNodeTree.lt`. -/
local instance instDecidableRelThreeNodeTreeLt : DecidableRel threeNodeTree.lt := fun a b ↦
  decidable_of_iff _ (threeNodeTree_lt_iff a b).symm

theorem threeNode_isTree (f : Fin 3 → FsValue String String Unit)
    (h0 : (f 0).tp = .dir) (h1 : (f 1).tp = .dir ∨ (f 2).tp = .empty) :
    threeNodeTree.IsTree f := by
  refine NodeStructure.IsTree.of_finite fun m p hmp hm ↦ ?_
  rw [threeNodeTree_parent_eq] at hmp
  revert hmp hm; cases m using fin3_cases with
  | h0 => exact fun h _ ↦ by cases h
  | h1 => exact fun h _ ↦ by cases h; exact h0
  | h2 => exact fun h hm ↦ by cases h; exact h1.elim id (fun he ↦ absurd he hm)

/-- Non-degenerate `Fin 3` instantiation of both `updateDetector` (`thm:update-1`) and
`simplifySeqAlgo` (`thm:update-2`), where `2` must be deleted before `1` (`≪`) and a non-simple
4-command sequence simplifies in quadratic steps to the canonical 2-command simple sequence. -/
theorem threeNode_updateDetection_example :
    let T := threeNodeTree
    let Φ₀ : Filesystem T String String Unit :=
      ⟨fun | 0 => .dir "root" | 1 => .dir "sub" | 2 => .file "old.txt",
        threeNode_isTree _ rfl (.inl rfl)⟩
    let Φ₁ : Filesystem T String String Unit :=
      ⟨fun | 0 => .dir "root" | 1 => .file "merged" | 2 => .empty (),
        threeNode_isTree _ rfl (.inr rfl)⟩
    let σ₁ : Command (Fin 3) String String Unit := ⟨1, .dir, .file "merged"⟩
    let σ₂ : Command (Fin 3) String String Unit := ⟨2, .file, .empty ()⟩
    let det := updateDetector [0, 1, 2] Φ₀ Φ₁
    let αStar : CommandSeq (Fin 3) String String Unit := FreeMonoid.ofList
      [⟨2, .file, .file "tmp.txt"⟩, ⟨1, .dir, .dir "sub2"⟩, σ₂, σ₁]
    let simpRes := simplifySeqAlgo T αStar
    det.1 = FreeMonoid.ofList [σ₂, σ₁] ∧
      Simple det.1 ∧ HonorsOrder T det.1 ∧ evalSeq T det.1 Φ₀ = some Φ₁ ∧
      det.2 ≤ 3 * det.1.toList.length ^ 2 ∧
      simpRes.1 = some (FreeMonoid.ofList [σ₂, σ₁]) ∧
      Simple (FreeMonoid.ofList [σ₂, σ₁]) ∧
      Wxle T (↑αStar : CommandWord (Fin 3) String String Unit)
        (↑(FreeMonoid.ofList [σ₂, σ₁]) : CommandWord (Fin 3) String String Unit) ∧
      evalSeq T αStar Φ₀ = some Φ₁ ∧
      simpRes.2 ≤ 3 * αStar.toList.length ^ 2 := by
  intro T Φ₀ Φ₁ σ₁ σ₂ det αStar simpRes
  have hnd : ([0, 1, 2] : List (Fin 3)).Nodup := by decide
  have hagree : ∀ n : Fin 3, n ∉ ([0, 1, 2] : List (Fin 3)) → Φ₀ n = Φ₁ n := fun n hn ↦ by
    cases n using fin3_cases <;> simp at hn
  have hdiff : detectDiffList [0, 1, 2] Φ₀ Φ₁ = [σ₁, σ₂] := by
    simp [detectDiffList, Φ₀, Φ₁, σ₁, σ₂]
  have hdet_eq : det.1 = FreeMonoid.ofList [σ₂, σ₁] := by
    dsimp [det, updateDetector, T]
    rw [hdiff]
    simp [orderRelSort, peelOrderRel, extractZeroDeg, orderRelBool, threeNodeTree_parent_eq,
      σ₁, σ₂]
  have hdet := updateDetector_correct hnd hagree
  have hsimp_list : (simplifyLoop (T := T) [] αStar.toList).1 = some [σ₂, σ₁] := by
    dsimp [αStar, T, σ₁, σ₂]
    simp [simplifyLoop, stepSimplify, splitAtSameNode, splitFrontIndep, indepBool,
      threeNodeTree_lt_iff]
  have hsimp_eq : simpRes.1 = some (FreeMonoid.ofList [σ₂, σ₁]) :=
    congrArg (Option.map FreeMonoid.ofList) hsimp_list
  have step {Φ : Filesystem T String String Unit} {σ : Command (Fin 3) String String Unit}
      (h1 : (Φ σ.node).tp = σ.inType) (h2 : T.IsTree (Function.update Φ σ.node σ.outVal)) :
      σ.apply T Φ = some (Φ.update σ.node σ.outVal h2) :=
    Command.apply_eq_some_iff.mpr ⟨h1, by convert h2, by simp, fun m hm ↦ by simp [hm]⟩
  let Ψ₁ := Φ₀.update 2 (.file "tmp.txt") (threeNode_isTree _ (by simp [Φ₀]) (.inl (by simp [Φ₀])))
  let Ψ₂ := Ψ₁.update 1 (.dir "sub2") (threeNode_isTree _ (by simp [Ψ₁, Φ₀]) (.inl (by simp)))
  let Ψ₃ := Ψ₂.update 2 (.empty ()) (threeNode_isTree _ (by simp [Ψ₂, Ψ₁, Φ₀]) (.inr (by simp)))
  let Ψ₄ := Ψ₃.update 1 (.file "merged") (threeNode_isTree _ (by simp [Ψ₃, Ψ₂, Ψ₁, Φ₀])
    (.inr (by simp [Ψ₃])))
  have hΨ₄ : Ψ₄ = Φ₁ := by
    ext n; cases n using fin3_cases <;> simp [Ψ₄, Ψ₃, Ψ₂, Ψ₁, Φ₀, Φ₁]
  have heval_star : evalSeq T αStar Φ₀ = some Φ₁ := by
    have hs1 : (⟨2, .file, .file "tmp.txt"⟩ : Command (Fin 3) String String Unit).apply T Φ₀ =
        some Ψ₁ := step (by simp [Φ₀]) _
    have hs2 : (⟨1, .dir, .dir "sub2"⟩ : Command (Fin 3) String String Unit).apply T Ψ₁ =
        some Ψ₂ := step (by simp [Ψ₁, Φ₀]) _
    have hs3 : σ₂.apply T Ψ₂ = some Ψ₃ := step (by simp [Ψ₂, Ψ₁, σ₂]) _
    have hs4 : σ₁.apply T Ψ₃ = some Ψ₄ := step (by simp [Ψ₃, Ψ₂, σ₁]) _
    dsimp [αStar]
    rw [evalSeq_of_mul, hs1, Option.bind_some, evalSeq_of_mul, hs2, Option.bind_some,
      evalSeq_of_mul, hs3, Option.bind_some, evalSeq_of_mul, hs4, Option.bind_some, evalSeq_one,
      hΨ₄]
  have hsimp := simplifySeqAlgo_of_evalSeq T heval_star
  obtain ⟨α, hαeq, hαsim, hαwx, _, hαsteps⟩ := hsimp
  have hα_val : α = FreeMonoid.ofList [σ₂, σ₁] := Option.some.inj (hαeq.symm.trans hsimp_eq)
  subst hα_val
  exact ⟨hdet_eq, hdet.1, hdet.2.1, hdet.2.2.2.1, hdet.2.2.2.2,
    hsimp_eq, hαsim, hαwx, heval_star, hαsteps⟩

end InformalTheorem1AndExample

end

end Papers.arxiv_2110_06313

