module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pitambar Khanra, Subrata Ghosh, Karin
   Alfaro-Bittner, Prosenjit Kundu, Stefano Boccaletti, Chittaranjan Hens, Pinaki Pal,
   "Identifying symmetries and predicting cluster synchronization in complex networks",
   arXiv:2102.06957 (v2), https://arxiv.org/abs/2102.06957, DOI:
   https://doi.org/10.1016/j.chaos.2021.111703. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_06957.EigenvectorCentrality
public import Papers.arxiv_2102_06957.ZacharyData
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases

/-!
# Zachary Karate Club Symmetry Group and Exact EVC Orbit Separation

This module establishes the connectivity and edge count of the 34-node Zachary karate club graph
`karate34`, determines its full automorphism group of order `480` isomorphic to `S₂ × S₂ × S₅`
together with six explicit generators and exact vertex orbits, and proves that the Perron–Frobenius
eigenvector centrality `evc karate34` separates all 27 orbits of `karate34`.

## Main declarations

* **Basic graph properties**: `karate34_edgeFinset_card`, `karate34_connected`.
* **Generators and walk invariant**: `karateGen1`, `karateGen2`, `karateGen3`, `karateGen4`,
  `karateGen5`, `karateGen6`, `karateWalkSig`, `karateWalkSig_def`, `karateWalkSig_aut`.
* **Symmetry group structure**: `karate34_aut_fixes_singleton`, `karate34_aut_4_5_6`,
  `karate34AutEquiv`, `karate34_aut_card`, `karate34_aut_generated_by_gens`,
  `karate34_sameOrbit_iff`.
* **Exact EVC orbit separation**: `karate34_rayleigh_bound`, `karate34_evc_ne_of_W_ne`,
  `karate34_evc_eq_iff_sameOrbit`.

## Source correspondence

* `Paper_Cluster.tex`, `Figure1`(b) and lines 130, 179: `karate34_edgeFinset_card`,
  `karate34_connected`, `karate34_aut_card`, `karate34_sameOrbit_iff`,
  `karate34_evc_eq_iff_sameOrbit`.
* `Supplementary.tex`, Sec. I–II (`Karate_Club`, `multi_Fig1`): `karateGen1`–`karateGen6`,
  `karate34_aut_generated_by_gens`, `karate34AutEquiv`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_06957

open Matrix SimpleGraph
open scoped Papers.arxiv_2102_06957

/-! ### 1. Basic Properties of `karate34` -/

private lemma foldl_add_eq_add_sum {M : Type*} [AddCommMonoid M] :
    ∀ (n : Nat) (f : Fin n → M) (init : M),
      Fin.foldl n (fun acc k ↦ acc + f k) init = init + ∑ k : Fin n, f k
  | 0, _, init => by simp [Fin.foldl]
  | n + 1, f, init => by
    rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc,
      foldl_add_eq_add_sum n (fun k ↦ f k.castSucc) init, add_assoc]

private lemma foldl_add_eq_sum {M : Type*} [AddCommMonoid M] {n : Nat} (f : Fin n → M) :
    Fin.foldl n (fun acc k ↦ acc + f k) 0 = ∑ k : Fin n, f k := by
  simpa using foldl_add_eq_add_sum n f 0

private lemma foldl_step_congr {α : Type*} {n : Nat} (f g : α → Fin n → α)
    (h : ∀ a k, f a k = g a k) (init : α) : Fin.foldl n f init = Fin.foldl n g init := by
  have hfg : f = g := funext₂ h; subst hfg; rfl

private def karate34DegVec : Vector Nat 34 :=
  #v[16, 9, 10, 6, 3, 4, 4, 4, 5, 2, 3, 1, 2, 5, 2, 2, 2, 2, 2, 3, 2, 2, 2, 5, 3, 3, 2, 4, 3,
    4, 4, 6, 12, 17]

private lemma karate34DegVec_eq :
    ∀ i : Fin 34,
      Fin.foldl 34 (fun s j ↦ s + if karate34Adj i j = true then 1 else 0) 0 =
        karate34DegVec[i] := by
  decide

private lemma karate34_degree_eq (i : Fin 34) : karate34.degree i = karate34DegVec[i] := by
  rw [← karate34DegVec_eq i, foldl_add_eq_sum (M := Nat),
    ← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
    Finset.card_filter]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [karate34_adj_iff]

/-- The 34-node Zachary karate club graph has exactly `78` undirected edges. -/
theorem karate34_edgeFinset_card : karate34.edgeFinset.card = 78 := by
  have hsum : ∑ i : Fin 34, karate34.degree i = 156 := by
    have hvec : ∑ i : Fin 34, karate34DegVec[i] = 156 := by decide
    simpa only [karate34_degree_eq] using hvec
  have hhand := SimpleGraph.sum_degrees_eq_twice_card_edges karate34
  omega

private lemma karate34_reach_check :
    karate34Adj 0 5 = true ∧ karate34Adj 0 31 = true ∧ karate34Adj 0 8 = true ∧
      karate34Adj 8 33 = true ∧
      ∀ v : Fin 34, v = 0 ∨ karate34Adj 0 v = true ∨ karate34Adj 5 v = true ∨
        karate34Adj 31 v = true ∨ karate34Adj 33 v = true := by
  decide

/-- The 34-node Zachary karate club graph is connected. -/
theorem karate34_connected : karate34.Connected := by
  have h05 : karate34.Reachable 0 5 :=
    ((karate34_adj_iff 0 5).mpr karate34_reach_check.1).reachable
  have h031 : karate34.Reachable 0 31 :=
    ((karate34_adj_iff 0 31).mpr karate34_reach_check.2.1).reachable
  have h033 : karate34.Reachable 0 33 :=
    ((karate34_adj_iff 0 8).mpr karate34_reach_check.2.2.1).reachable.trans
      ((karate34_adj_iff 8 33).mpr karate34_reach_check.2.2.2.1).reachable
  have hreach : ∀ v : Fin 34, karate34.Reachable 0 v := fun v ↦ by
    rcases karate34_reach_check.2.2.2.2 v with rfl | hv | hv | hv | hv
    · exact SimpleGraph.Reachable.refl 0
    · exact ((karate34_adj_iff 0 v).mpr hv).reachable
    · exact h05.trans ((karate34_adj_iff 5 v).mpr hv).reachable
    · exact h031.trans ((karate34_adj_iff 31 v).mpr hv).reachable
    · exact h033.trans ((karate34_adj_iff 33 v).mpr hv).reachable
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

/-! ### 2. Symmetry Group and Generators of `karate34` -/

private def isFive (i : Fin 34) : Bool :=
  i == 14 || i == 15 || i == 18 || i == 20 || i == 22

private lemma karate34Adj_symm (i j : Fin 34) : karate34Adj i j = karate34Adj j i :=
  Bool.eq_iff_iff.mpr (by simp only [← karate34_adj_iff, karate34.adj_comm])

private lemma twin5_rows :
    ∀ j : Fin 34,
      karate34Adj 14 14 = false ∧
      karate34Adj 15 j = karate34Adj 14 j ∧ karate34Adj 18 j = karate34Adj 14 j ∧
      karate34Adj 20 j = karate34Adj 14 j ∧ karate34Adj 22 j = karate34Adj 14 j := by
  decide

private lemma twin5_adj_row {a : Fin 34} (ha : isFive a = true) (j : Fin 34) :
    karate34Adj a j = karate34Adj 14 j := by
  fin_cases a <;> simp_all [isFive, twin5_rows j]

private lemma twin5_adj_col (i : Fin 34) {b : Fin 34} (hb : isFive b = true) :
    karate34Adj i b = karate34Adj i 14 := by
  rw [karate34Adj_symm i b, twin5_adj_row hb i, karate34Adj_symm 14 i]

private lemma twin5_adj {a b : Fin 34} (ha : isFive a = true) (hb : isFive b = true) :
    karate34Adj a b = false := by
  rw [twin5_adj_row ha b, twin5_adj_col 14 hb, (twin5_rows 14).1]

private lemma five_support_map_rel (f : Fin 34 → Fin 34)
    (hf_in : ∀ x, isFive x = true → isFive (f x) = true)
    (hf_out : ∀ x, isFive x = false → f x = x) {a b : Fin 34} :
    karate34.Adj (f a) (f b) ↔ karate34.Adj a b := by
  simp only [karate34_adj_iff]
  by_cases ha : isFive a = true <;> by_cases hb : isFive b = true
  · simp [twin5_adj ha hb, twin5_adj (hf_in a ha) (hf_in b hb)]
  · have hb' : isFive b = false := Bool.eq_false_iff.mpr hb
    simp [hf_out b hb', twin5_adj_row ha b, twin5_adj_row (hf_in a ha) b]
  · have ha' : isFive a = false := Bool.eq_false_iff.mpr ha
    simp [hf_out a ha', twin5_adj_col a hb, twin5_adj_col a (hf_in b hb)]
  · have ha' : isFive a = false := Bool.eq_false_iff.mpr ha
    have hb' : isFive b = false := Bool.eq_false_iff.mpr hb
    simp [hf_out a ha', hf_out b hb']

private lemma swap_five_map_rel {x y : Fin 34} (hx : isFive x = true) (hy : isFive y = true)
    {a b : Fin 34} :
    karate34.Adj (Equiv.swap x y a) (Equiv.swap x y b) ↔ karate34.Adj a b :=
  five_support_map_rel (Equiv.swap x y)
    (fun z hz ↦ by rw [Equiv.swap_apply_def]; split_ifs <;> assumption)
    (fun z hz ↦ Equiv.swap_apply_of_ne_of_ne (by rintro rfl; simp_all) (by rintro rfl; simp_all))

private lemma perm_support_map_rel (σ : Equiv.Perm (Fin 34)) (S : Fin 34 → Bool)
    (hrow : ∀ a, S a = true → ∀ b, karate34Adj (σ a) (σ b) = karate34Adj a b)
    (hout : ∀ a, S a = false → σ a = a) {a b : Fin 34} :
    karate34.Adj (σ a) (σ b) ↔ karate34.Adj a b := by
  simp only [karate34_adj_iff]
  by_cases ha : S a = true
  · rw [hrow a ha b]
  · have ha' : S a = false := Bool.eq_false_iff.mpr ha
    by_cases hb : S b = true
    · rw [karate34Adj_symm (σ a) (σ b), hrow b hb a, karate34Adj_symm b a]
    · rw [hout a ha', hout b (Bool.eq_false_iff.mpr hb)]

private lemma swap17_map_rel {a b : Fin 34} :
    karate34.Adj (Equiv.swap (17 : Fin 34) 21 a) (Equiv.swap 17 21 b) ↔ karate34.Adj a b :=
  perm_support_map_rel (Equiv.swap 17 21) (fun x ↦ x == 17 || x == 21)
    (fun x hx y ↦ by fin_cases x <;> simp at hx <;> revert y <;> decide)
    (by decide)

private lemma gen6_map_rel {a b : Fin 34} :
    let σ := (Equiv.swap (4 : Fin 34) 10).trans (Equiv.swap 5 6)
    karate34.Adj (σ a) (σ b) ↔ karate34.Adj a b :=
  perm_support_map_rel ((Equiv.swap (4 : Fin 34) 10).trans (Equiv.swap 5 6))
    (fun x ↦ x == 4 || x == 10 || x == 5 || x == 6)
    (fun x hx y ↦ by fin_cases x <;> simp at hx <;> revert y <;> decide)
    (by decide)

/-- First generator of `Aut(karate34)`: transposition swapping vertices `20` and `22`. -/
def karateGen1 : karate34 ≃g karate34 where
  toEquiv := Equiv.swap 20 22
  map_rel_iff' := by exact swap_five_map_rel (by decide) (by decide)

/-- Second generator of `Aut(karate34)`: transposition swapping vertices `18` and `20`. -/
def karateGen2 : karate34 ≃g karate34 where
  toEquiv := Equiv.swap 18 20
  map_rel_iff' := by exact swap_five_map_rel (by decide) (by decide)

/-- Third generator of `Aut(karate34)`: transposition swapping vertices `17` and `21`. -/
def karateGen3 : karate34 ≃g karate34 where
  toEquiv := Equiv.swap 17 21
  map_rel_iff' := by exact swap17_map_rel

/-- Fourth generator of `Aut(karate34)`: transposition swapping vertices `15` and `18`. -/
def karateGen4 : karate34 ≃g karate34 where
  toEquiv := Equiv.swap 15 18
  map_rel_iff' := by exact swap_five_map_rel (by decide) (by decide)

/-- Fifth generator of `Aut(karate34)`: transposition swapping vertices `14` and `15`. -/
def karateGen5 : karate34 ≃g karate34 where
  toEquiv := Equiv.swap 14 15
  map_rel_iff' := by exact swap_five_map_rel (by decide) (by decide)

/-- Sixth generator of `Aut(karate34)`: double transposition `(4 10)(5 6)`. -/
def karateGen6 : karate34 ≃g karate34 where
  toEquiv := (Equiv.swap (4 : Fin 34) 10).trans (Equiv.swap 5 6)
  map_rel_iff' := by exact gen6_map_rel

/-- Underlying permutation of `karateGen1`. -/
@[simp] theorem karateGen1_toEquiv : karateGen1.toEquiv = Equiv.swap (20 : Fin 34) 22 := rfl

/-- Underlying permutation of `karateGen2`. -/
@[simp] theorem karateGen2_toEquiv : karateGen2.toEquiv = Equiv.swap (18 : Fin 34) 20 := rfl

/-- Underlying permutation of `karateGen3`. -/
@[simp] theorem karateGen3_toEquiv : karateGen3.toEquiv = Equiv.swap (17 : Fin 34) 21 := rfl

/-- Underlying permutation of `karateGen4`. -/
@[simp] theorem karateGen4_toEquiv : karateGen4.toEquiv = Equiv.swap (15 : Fin 34) 18 := rfl

/-- Underlying permutation of `karateGen5`. -/
@[simp] theorem karateGen5_toEquiv : karateGen5.toEquiv = Equiv.swap (14 : Fin 34) 15 := rfl

/-- Underlying permutation of `karateGen6`. -/
@[simp] theorem karateGen6_toEquiv :
    karateGen6.toEquiv = (Equiv.swap (4 : Fin 34) 10).trans (Equiv.swap 5 6) := rfl

/-- Two-step walk invariant `(deg i, ∑ j ∈ N(i), deg j)` on `karate34`. -/
def karateWalkSig (i : Fin 34) : Nat × Nat :=
  (karate34.degree i, ∑ j ∈ karate34.neighborFinset i, karate34.degree j)

/-- Definitional unfolding of `karateWalkSig`. -/
theorem karateWalkSig_def (i : Fin 34) :
    karateWalkSig i = (karate34.degree i, ∑ j ∈ karate34.neighborFinset i, karate34.degree j) :=
  rfl

/-- Every automorphism of `karate34` preserves `karateWalkSig`. -/
theorem karateWalkSig_aut (φ : karate34 ≃g karate34) (i : Fin 34) :
    karateWalkSig (φ i) = karateWalkSig i := by
  rw [karateWalkSig_def, karateWalkSig_def, φ.degree_eq i]
  have hsum : ∑ j ∈ karate34.neighborFinset (φ i), karate34.degree j =
      ∑ j ∈ karate34.neighborFinset i, karate34.degree j := by
    refine Finset.sum_nbij' (fun j ↦ φ.symm j) (fun k ↦ φ k) ?_ ?_ ?_ ?_ ?_
    · intro j hj; rw [SimpleGraph.mem_neighborFinset] at hj ⊢
      have h := φ.symm.map_adj_iff.mpr hj
      rwa [φ.symm_apply_apply] at h
    · intro k hk; rw [SimpleGraph.mem_neighborFinset] at hk ⊢; exact φ.map_adj_iff.mpr hk
    · intro j _; exact φ.apply_symm_apply j
    · intro k _; exact φ.symm_apply_apply k
    · intro j _; exact (φ.symm.degree_eq j).symm
  exact Prod.ext rfl hsum

private def karate34WalkVec : Vector (Nat × Nat) 34 :=
  #v[(16, 69), (9, 52), (10, 66), (6, 46), (3, 23), (4, 25), (4, 25), (4, 41), (5, 59), (2, 27),
    (3, 23), (1, 16), (2, 22), (5, 58), (2, 29), (2, 29), (2, 8), (2, 25), (2, 29), (3, 42),
    (2, 29), (2, 25), (2, 29), (5, 40), (3, 13), (3, 14), (2, 21), (4, 35), (3, 33), (4, 36),
    (4, 43), (6, 54), (12, 61), (17, 65)]

private lemma karateWalkVec_check :
    ∀ v : Fin 34,
      (karate34DegVec[v],
        Fin.foldl 34 (fun s j ↦ s + if karate34Adj v j = true then karate34DegVec[j] else 0) 0) =
        karate34WalkVec[v] := by
  decide

private lemma karateWalkSig_eq_vec (i : Fin 34) : karateWalkSig i = karate34WalkVec[i] := by
  have hsum : ∑ j ∈ karate34.neighborFinset i, karate34.degree j =
      Fin.foldl 34 (fun s j ↦ s + if karate34Adj i j = true then karate34DegVec[j] else 0) 0 := by
    rw [foldl_add_eq_sum (M := Nat), SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [karate34_adj_iff, karate34_degree_eq]
  rw [karateWalkSig_def, karate34_degree_eq, hsum, karateWalkVec_check i]

private def orbitRep (i : Fin 34) : Fin 34 :=
  if i = 4 ∨ i = 10 then 4 else if i = 5 ∨ i = 6 then 5 else if i = 17 ∨ i = 21 then 17
  else if isFive i then 14 else i

private def walkSigRep (p : Nat × Nat) : Fin 34 :=
  match p with
  | (16, 69) => 0 | (9, 52) => 1 | (10, 66) => 2 | (6, 46) => 3 | (3, 23) => 4 | (4, 25) => 5
  | (4, 41) => 7 | (5, 59) => 8 | (2, 27) => 9 | (1, 16) => 11 | (2, 22) => 12 | (5, 58) => 13
  | (2, 29) => 14 | (2, 8) => 16 | (2, 25) => 17 | (3, 42) => 19 | (5, 40) => 23 | (3, 13) => 24
  | (3, 14) => 25 | (2, 21) => 26 | (4, 35) => 27 | (3, 33) => 28 | (4, 36) => 29 | (4, 43) => 30
  | (6, 54) => 31 | (12, 61) => 32 | (17, 65) => 33 | _ => 0

private lemma walkSigRep_vec : ∀ i : Fin 34, walkSigRep karate34WalkVec[i] = orbitRep i := by
  decide

private lemma orbitRep_aut (φ : karate34 ≃g karate34) (i : Fin 34) :
    orbitRep (φ i) = orbitRep i := by
  rw [← walkSigRep_vec (φ i), ← walkSigRep_vec i, ← karateWalkSig_eq_vec (φ i),
    ← karateWalkSig_eq_vec i, karateWalkSig_aut φ i]

private lemma orbitRep_props :
    ∀ i : Fin 34,
      (orbitRep i = 4 ↔ i = 4 ∨ i = 10) ∧
      (orbitRep i = 5 ↔ i = 5 ∨ i = 6) ∧
      (orbitRep i = 17 ↔ i = 17 ∨ i = 21) ∧
      (orbitRep i = 14 ↔ isFive i = true) ∧
      (isFive i = true ↔ i ∈ ({14, 15, 18, 20, 22} : Finset (Fin 34))) := by
  decide

private lemma orbitRep_eq_bool :
    ∀ u v : Fin 34, (orbitRep u == orbitRep v) =
      (u == v || ((u == 4 || u == 10) && (v == 4 || v == 10)) ||
        ((u == 5 || u == 6) && (v == 5 || v == 6)) ||
        ((u == 17 || u == 21) && (v == 17 || v == 21)) || (isFive u && isFive v)) := by
  decide

private lemma orbitRep_eq_iff (u v : Fin 34) :
    orbitRep u = orbitRep v ↔
      u = v ∨
        (u ∈ ({4, 10} : Finset (Fin 34)) ∧ v ∈ ({4, 10} : Finset (Fin 34))) ∨
        (u ∈ ({5, 6} : Finset (Fin 34)) ∧ v ∈ ({5, 6} : Finset (Fin 34))) ∨
        (u ∈ ({17, 21} : Finset (Fin 34)) ∧ v ∈ ({17, 21} : Finset (Fin 34))) ∨
        (u ∈ ({14, 15, 18, 20, 22} : Finset (Fin 34)) ∧
          v ∈ ({14, 15, 18, 20, 22} : Finset (Fin 34))) := by
  have hb := congrArg (· = true) (orbitRep_eq_bool u v)
  simpa [beq_iff_eq, Bool.or_eq_true, Bool.and_eq_true, (orbitRep_props u).2.2.2.2,
    (orbitRep_props v).2.2.2.2, or_assoc] using hb

/-- Any automorphism of `karate34` fixes the 23 vertices outside the four nontrivial orbits. -/
theorem karate34_aut_fixes_singleton (φ : karate34 ≃g karate34) {i : Fin 34}
    (h4 : i ∉ ({4, 10} : Finset (Fin 34))) (h5 : i ∉ ({5, 6} : Finset (Fin 34)))
    (h17 : i ∉ ({17, 21} : Finset (Fin 34)))
    (hfive : i ∉ ({14, 15, 18, 20, 22} : Finset (Fin 34))) :
    φ i = i := by
  rcases (orbitRep_eq_iff (φ i) i).mp (orbitRep_aut φ i) with
    h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> simp_all

private lemma karate34_adj_4_5_6 :
    karate34.Adj 4 6 ∧ ¬ karate34.Adj 4 5 ∧ karate34.Adj 10 5 ∧ ¬ karate34.Adj 10 6 := by
  simp only [karate34_adj_iff]; decide

/-- The action of any automorphism on `{4, 10}` determines its action on `{5, 6}`. -/
theorem karate34_aut_4_5_6 (φ : karate34 ≃g karate34) :
    (φ 4 = 4 → φ 5 = 5 ∧ φ 6 = 6) ∧ (φ 4 = 10 → φ 5 = 6 ∧ φ 6 = 5) := by
  have h5 := (orbitRep_props (φ 5)).2.1.mp ((orbitRep_aut φ 5).trans (by decide))
  have h6 := (orbitRep_props (φ 6)).2.1.mp ((orbitRep_aut φ 6).trans (by decide))
  have h46 : karate34.Adj (φ 4) (φ 6) := φ.map_adj_iff.mpr karate34_adj_4_5_6.1
  have hne : φ 5 ≠ φ 6 := φ.injective.ne (by decide)
  constructor <;> intro h4 <;> rw [h4] at h46 <;>
    rcases h5 with h5 | h5 <;> rcases h6 with h6 | h6 <;> simp_all [karate34_adj_4_5_6]

private def pairIdx (x y : Fin 34) (a : Fin 2) : Fin 34 := if a = 0 then x else y
private def pairInv (x : Fin 34) (i : Fin 34) : Fin 2 := if i = x then 0 else 1
private def fiveIdx (a : Fin 5) : Fin 34 :=
  match a.val with | 0 => 14 | 1 => 15 | 2 => 18 | 3 => 20 | _ => 22
private def fiveInv (i : Fin 34) : Fin 5 :=
  if i = 14 then 0 else if i = 15 then 1 else if i = 18 then 2 else if i = 20 then 3 else 4

private lemma pair_five_props :
    (∀ a : Fin 2, pairInv 4 (pairIdx 4 10 a) = a ∧ orbitRep (pairIdx 4 10 a) = 4 ∧
      pairInv 17 (pairIdx 17 21 a) = a ∧ orbitRep (pairIdx 17 21 a) = 17) ∧
    (∀ a : Fin 5, fiveInv (fiveIdx a) = a ∧ isFive (fiveIdx a) = true ∧
      orbitRep (fiveIdx a) = 14) ∧
    (∀ i : Fin 34, (orbitRep i = 4 → pairIdx 4 10 (pairInv 4 i) = i) ∧
      (orbitRep i = 17 → pairIdx 17 21 (pairInv 17 i) = i) ∧
      (orbitRep i = 14 → fiveIdx (fiveInv i) = i) ∧
      (isFive i = true → fiveIdx (fiveInv i) = i)) := by
  decide

private def restrictAut {k : Nat} (f : Fin k → Fin 34) (g : Fin 34 → Fin k) (r : Fin 34)
    (hgf : ∀ a, g (f a) = a) (hfg : ∀ i, orbitRep i = r → f (g i) = i)
    (hf : ∀ a, orbitRep (f a) = r) (φ : karate34 ≃g karate34) : Equiv.Perm (Fin k) where
  toFun a := g (φ (f a))
  invFun b := g (φ.symm (f b))
  left_inv a := by
    dsimp only; rw [hfg _ ((orbitRep_aut φ _).trans (hf a)), RelIso.symm_apply_apply, hgf]
  right_inv b := by
    dsimp only; rw [hfg _ ((orbitRep_aut φ.symm _).trans (hf b)), RelIso.apply_symm_apply, hgf]

private def lift5 (ρ : Equiv.Perm (Fin 5)) : karate34 ≃g karate34 where
  toFun i := if isFive i then fiveIdx (ρ (fiveInv i)) else i
  invFun i := if isFive i then fiveIdx (ρ.symm (fiveInv i)) else i
  left_inv i := by
    by_cases hi : isFive i = true
    · simp [hi, (pair_five_props.2.1 _).2.1, (pair_five_props.2.1 _).1,
        (pair_five_props.2.2 i).2.2.2]
    · simp [hi]
  right_inv i := by
    by_cases hi : isFive i = true
    · simp [hi, (pair_five_props.2.1 _).2.1, (pair_five_props.2.1 _).1,
        (pair_five_props.2.2 i).2.2.2]
    · simp [hi]
  map_rel_iff' {a b} :=
    five_support_map_rel (fun i ↦ if isFive i then fiveIdx (ρ (fiveInv i)) else i)
      (fun x hx ↦ by simp [hx, (pair_five_props.2.1 _).2.1]) (fun x hx ↦ by simp [hx])

private def autToTriple (φ : karate34 ≃g karate34) :
    Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2) × Equiv.Perm (Fin 5) :=
  (restrictAut (pairIdx 4 10) (pairInv 4) 4 (fun a ↦ (pair_five_props.1 a).1)
      (fun i ↦ (pair_five_props.2.2 i).1) (fun a ↦ (pair_five_props.1 a).2.1) φ,
   restrictAut (pairIdx 17 21) (pairInv 17) 17 (fun a ↦ (pair_five_props.1 a).2.2.1)
      (fun i ↦ (pair_five_props.2.2 i).2.1) (fun a ↦ (pair_five_props.1 a).2.2.2) φ,
   restrictAut fiveIdx fiveInv 14 (fun a ↦ (pair_five_props.2.1 a).1)
      (fun i ↦ (pair_five_props.2.2 i).2.2.1) (fun a ↦ (pair_five_props.2.1 a).2.2) φ)

private def tripleToAut (p : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2) × Equiv.Perm (Fin 5)) :
    karate34 ≃g karate34 :=
  (if p.1 0 = 0 then 1 else karateGen6) * (if p.2.1 0 = 0 then 1 else karateGen3) * lift5 p.2.2

private lemma autToTriple_mul (φ ψ : karate34 ≃g karate34) :
    autToTriple (φ * ψ) = autToTriple φ * autToTriple ψ := by
  refine Prod.ext (Equiv.Perm.ext fun a ↦ ?_)
    (Prod.ext (Equiv.Perm.ext fun a ↦ ?_) (Equiv.Perm.ext fun a ↦ ?_)) <;>
    simp only [autToTriple, restrictAut, Prod.fst_mul, Prod.snd_mul, Equiv.Perm.mul_apply,
      Equiv.coe_fn_mk, RelIso.mul_apply]
  · rw [(pair_five_props.2.2 _).1 ((orbitRep_aut ψ _).trans (pair_five_props.1 a).2.1)]
  · rw [(pair_five_props.2.2 _).2.1 ((orbitRep_aut ψ _).trans (pair_five_props.1 a).2.2.2)]
  · rw [(pair_five_props.2.2 _).2.2.1 ((orbitRep_aut ψ _).trans (pair_five_props.2.1 a).2.2)]

private lemma perm_fin2_cases (σ : Equiv.Perm (Fin 2)) : σ = 1 ∨ σ = Equiv.swap 0 1 := by
  have h0 : σ 0 = 0 ∨ σ 0 = 1 := by omega
  have h1 : σ 1 = 0 ∨ σ 1 = 1 := by omega
  rcases h0 with h0 | h0
  · refine Or.inl (Equiv.Perm.ext fun x ↦ ?_)
    fin_cases x
    · exact h0
    · rcases h1 with h1 | h1
      · exact absurd (σ.injective (h1.trans h0.symm)) (by decide)
      · exact h1
  · refine Or.inr (Equiv.Perm.ext fun x ↦ ?_)
    fin_cases x
    · exact h0
    · rcases h1 with h1 | h1
      · exact h1
      · exact absurd (σ.injective (h1.trans h0.symm)) (by decide)

private lemma autToTriple_one : autToTriple 1 = (1, 1, 1) := by
  refine Prod.ext (Equiv.Perm.ext fun x ↦ ?_)
    (Prod.ext (Equiv.Perm.ext fun x ↦ ?_) (Equiv.Perm.ext fun x ↦ ?_)) <;>
    fin_cases x <;> decide

private lemma autToTriple_gen6 : autToTriple karateGen6 = (Equiv.swap 0 1, 1, 1) := by
  refine Prod.ext (Equiv.Perm.ext fun x ↦ ?_)
    (Prod.ext (Equiv.Perm.ext fun x ↦ ?_) (Equiv.Perm.ext fun x ↦ ?_)) <;>
    fin_cases x <;> decide

private lemma autToTriple_gen3 : autToTriple karateGen3 = (1, Equiv.swap 0 1, 1) := by
  refine Prod.ext (Equiv.Perm.ext fun x ↦ ?_)
    (Prod.ext (Equiv.Perm.ext fun x ↦ ?_) (Equiv.Perm.ext fun x ↦ ?_)) <;>
    fin_cases x <;> decide

private lemma autToTriple_tripleToAut
    (p : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2) × Equiv.Perm (Fin 5)) :
    autToTriple (tripleToAut p) = p := by
  rw [tripleToAut, autToTriple_mul, autToTriple_mul]
  have h1 : autToTriple (if p.1 0 = 0 then 1 else karateGen6) = (p.1, 1, 1) := by
    rcases perm_fin2_cases p.1 with hp | hp <;> simp [hp, autToTriple_one, autToTriple_gen6]
  have h2 : autToTriple (if p.2.1 0 = 0 then 1 else karateGen3) = (1, p.2.1, 1) := by
    rcases perm_fin2_cases p.2.1 with hp | hp <;> simp [hp, autToTriple_one, autToTriple_gen3]
  have h3 : autToTriple (lift5 p.2.2) = (1, 1, p.2.2) := by
    refine Prod.ext (Equiv.Perm.ext fun x ↦ ?_)
      (Prod.ext (Equiv.Perm.ext fun x ↦ ?_) (Equiv.Perm.ext fun x ↦ ?_))
    · have hx : isFive (pairIdx 4 10 x) = false := by fin_cases x <;> decide
      simp [autToTriple, restrictAut, lift5, hx, (pair_five_props.1 x).1]
    · have hx : isFive (pairIdx 17 21 x) = false := by fin_cases x <;> decide
      simp [autToTriple, restrictAut, lift5, hx, (pair_five_props.1 x).2.2.1]
    · simp only [autToTriple, restrictAut, lift5, Equiv.coe_fn_mk, RelIso.coe_fn_mk,
        (pair_five_props.2.1 x).2.1, ↓reduceIte, (pair_five_props.2.1 x).1]
      exact (pair_five_props.2.1 (p.2.2 x)).1
  rw [h1, h2, h3]
  ext <;> simp

private lemma autToTriple_eq_one_imp (χ : karate34 ≃g karate34)
    (h : autToTriple χ = (1, 1, 1)) : χ = 1 := by
  have h1 : (autToTriple χ).1 = 1 := congrArg Prod.fst h
  have h2 : (autToTriple χ).2.1 = 1 := congrArg (fun x ↦ x.2.1) h
  have h3 : (autToTriple χ).2.2 = 1 := congrArg (fun x ↦ x.2.2) h
  have h4 : χ 4 = 4 := by
    have hm := (orbitRep_props (χ 4)).1.mp ((orbitRep_aut χ 4).trans (by decide))
    have h0 : pairInv 4 (χ 4) = 0 := congrArg (· 0) h1
    rcases hm with h | h <;> simp_all [pairInv]
  have h10 : χ 10 = 10 := by
    have hm := (orbitRep_props (χ 10)).1.mp ((orbitRep_aut χ 10).trans (by decide))
    have h0 : pairInv 4 (χ 10) = 1 := congrArg (· 1) h1
    rcases hm with h | h <;> simp_all [pairInv]
  have h56 := (karate34_aut_4_5_6 χ).1 h4
  have h17 : χ 17 = 17 := by
    have hm := (orbitRep_props (χ 17)).2.2.1.mp ((orbitRep_aut χ 17).trans (by decide))
    have h0 : pairInv 17 (χ 17) = 0 := congrArg (· 0) h2
    rcases hm with h | h <;> simp_all [pairInv]
  have h21 : χ 21 = 21 := by
    have hm := (orbitRep_props (χ 21)).2.2.1.mp ((orbitRep_aut χ 21).trans (by decide))
    have h0 : pairInv 17 (χ 21) = 1 := congrArg (· 1) h2
    rcases hm with h | h <;> simp_all [pairInv]
  refine RelIso.ext fun i ↦ ?_
  by_cases hi5 : isFive i = true
  · have hrep : orbitRep (χ i) = 14 :=
      (orbitRep_aut χ i).trans ((orbitRep_props i).2.2.2.1.mpr hi5)
    have hinv : fiveInv (χ i) = fiveInv i := by
      have hc := congrArg (· (fiveInv i)) h3
      simpa [autToTriple, restrictAut, (pair_five_props.2.2 i).2.2.2 hi5] using hc
    calc χ i = fiveIdx (fiveInv (χ i)) := ((pair_five_props.2.2 (χ i)).2.2.1 hrep).symm
      _ = fiveIdx (fiveInv i) := congrArg fiveIdx hinv
      _ = i := (pair_five_props.2.2 i).2.2.2 hi5
  · by_cases hi4 : i = 4 ∨ i = 10 ∨ i = 5 ∨ i = 6 ∨ i = 17 ∨ i = 21
    · rcases hi4 with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [h4, h10, h56.1, h56.2, h17, h21]
    · push Not at hi4
      have hnotfive : i ∉ ({14, 15, 18, 20, 22} : Finset (Fin 34)) := fun hm ↦
        hi5 ((orbitRep_props i).2.2.2.2.mpr hm)
      exact karate34_aut_fixes_singleton χ (by simp [hi4.1, hi4.2.1])
        (by simp [hi4.2.2.1, hi4.2.2.2.1]) (by simp [hi4.2.2.2.2.1, hi4.2.2.2.2.2]) hnotfive

private lemma tripleToAut_autToTriple (φ : karate34 ≃g karate34) :
    tripleToAut (autToTriple φ) = φ := by
  have hinv : autToTriple φ⁻¹ = (autToTriple φ)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← autToTriple_mul, inv_mul_cancel, autToTriple_one]; rfl
  have hmul : autToTriple (tripleToAut (autToTriple φ) * φ⁻¹) = (1, 1, 1) := by
    rw [autToTriple_mul, autToTriple_tripleToAut, hinv, mul_inv_cancel]; rfl
  exact eq_of_mul_inv_eq_one (autToTriple_eq_one_imp _ hmul)

/-- Explicit group isomorphism `Aut(karate34) ≃* S₂ × S₂ × S₅`. -/
def karate34AutEquiv :
    (karate34 ≃g karate34) ≃* Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2) × Equiv.Perm (Fin 5) where
  toFun φ :=
    let p4 : Fin 2 → Fin 34 := fun a ↦ if a = 0 then 4 else 10
    let q4 : Fin 34 → Fin 2 := fun i ↦ if i = 4 then 0 else 1
    let p17 : Fin 2 → Fin 34 := fun a ↦ if a = 0 then 17 else 21
    let q17 : Fin 34 → Fin 2 := fun i ↦ if i = 17 then 0 else 1
    let p5 : Fin 5 → Fin 34 :=
      fun a ↦ match a.val with | 0 => 14 | 1 => 15 | 2 => 18 | 3 => 20 | _ => 22
    let q5 : Fin 34 → Fin 5 := fun i ↦
      if i = 14 then 0 else if i = 15 then 1 else if i = 18 then 2 else if i = 20 then 3 else 4
    (⟨fun a ↦ q4 (φ (p4 a)), fun b ↦ q4 (φ.symm (p4 b)),
        by exact (autToTriple φ).1.left_inv, by exact (autToTriple φ).1.right_inv⟩,
     ⟨fun a ↦ q17 (φ (p17 a)), fun b ↦ q17 (φ.symm (p17 b)),
        by exact (autToTriple φ).2.1.left_inv, by exact (autToTriple φ).2.1.right_inv⟩,
     ⟨fun a ↦ q5 (φ (p5 a)), fun b ↦ q5 (φ.symm (p5 b)),
        by exact (autToTriple φ).2.2.left_inv, by exact (autToTriple φ).2.2.right_inv⟩)
  invFun p :=
    let p5 : Fin 5 → Fin 34 :=
      fun a ↦ match a.val with | 0 => 14 | 1 => 15 | 2 => 18 | 3 => 20 | _ => 22
    let q5 : Fin 34 → Fin 5 := fun i ↦
      if i = 14 then 0 else if i = 15 then 1 else if i = 18 then 2 else if i = 20 then 3 else 4
    let f5 : Fin 34 → Bool := fun i ↦ i == 14 || i == 15 || i == 18 || i == 20 || i == 22
    (if p.1 0 = 0 then 1 else karateGen6) *
      (if p.2.1 0 = 0 then 1 else karateGen3) *
      { toFun := fun i ↦ if f5 i then p5 (p.2.2 (q5 i)) else i
        invFun := fun i ↦ if f5 i then p5 (p.2.2.symm (q5 i)) else i
        left_inv := by exact (lift5 p.2.2).left_inv
        right_inv := by exact (lift5 p.2.2).right_inv
        map_rel_iff' := by exact (lift5 p.2.2).map_rel_iff' }
  left_inv := by exact tripleToAut_autToTriple
  right_inv := by exact autToTriple_tripleToAut
  map_mul' := by exact autToTriple_mul

noncomputable instance instFintypeKarate34Aut : Fintype (karate34 ≃g karate34) :=
  @Fintype.ofFinite _ (Finite.of_injective (fun φ ↦ (φ : Fin 34 → Fin 34)) DFunLike.coe_injective)

/-- The automorphism group of `karate34` has order `480`. -/
theorem karate34_aut_card : Fintype.card (karate34 ≃g karate34) = 480 := by
  rw [Fintype.card_congr karate34AutEquiv.toEquiv]
  simp only [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]
  norm_num

private lemma swap_conj_eq {α : Type*} [DecidableEq α] (a b c : α)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Equiv.swap a b * Equiv.swap b c * Equiv.swap a b = Equiv.swap a c := by
  refine Equiv.Perm.ext fun x ↦ ?_
  by_cases hxa : x = a <;> by_cases hxb : x = b <;> by_cases hxc : x = c <;>
    simp_all [Equiv.swap_apply_def, Ne.symm hab, Ne.symm hac, Ne.symm hbc]

private lemma perm_fin5_closure_adj_swaps :
    Subgroup.closure
      ({Equiv.swap (0 : Fin 5) 1, Equiv.swap 1 2, Equiv.swap 2 3, Equiv.swap 3 4} :
        Set (Equiv.Perm (Fin 5))) = ⊤ := by
  set K := Subgroup.closure
    ({Equiv.swap (0 : Fin 5) 1, Equiv.swap 1 2, Equiv.swap 2 3, Equiv.swap 3 4} :
      Set (Equiv.Perm (Fin 5)))
  have h01 : Equiv.swap (0 : Fin 5) 1 ∈ K := Subgroup.subset_closure (by simp)
  have h12 : Equiv.swap (1 : Fin 5) 2 ∈ K := Subgroup.subset_closure (by simp)
  have h23 : Equiv.swap (2 : Fin 5) 3 ∈ K := Subgroup.subset_closure (by simp)
  have h34 : Equiv.swap (3 : Fin 5) 4 ∈ K := Subgroup.subset_closure (by simp)
  have h02 : Equiv.swap (0 : Fin 5) 2 ∈ K :=
    swap_conj_eq (0 : Fin 5) 1 2 (by decide) (by decide) (by decide) ▸
      K.mul_mem (K.mul_mem h01 h12) h01
  have h03 : Equiv.swap (0 : Fin 5) 3 ∈ K :=
    swap_conj_eq (0 : Fin 5) 2 3 (by decide) (by decide) (by decide) ▸
      K.mul_mem (K.mul_mem h02 h23) h02
  have h04 : Equiv.swap (0 : Fin 5) 4 ∈ K :=
    swap_conj_eq (0 : Fin 5) 3 4 (by decide) (by decide) (by decide) ▸
      K.mul_mem (K.mul_mem h03 h34) h03
  have hswap0 : ∀ a : Fin 5, Equiv.swap 0 a ∈ K := fun a ↦ by
    fin_cases a <;> first
      | (simp only [Fin.isValue, Fin.zero_eta, Equiv.swap_self]; exact K.one_mem)
      | exact h01 | exact h02 | exact h03 | exact h04
  have hswap : ∀ a b : Fin 5, Equiv.swap a b ∈ K := fun a b ↦ by
    by_cases ha : a = 0
    · subst ha; exact hswap0 b
    · by_cases hb : b = 0
      · subst hb; rw [Equiv.swap_comm]; exact hswap0 a
      · by_cases hab : a = b
        · subst hab; simp only [Equiv.swap_self]; exact K.one_mem
        · rw [← swap_conj_eq a 0 b ha hab (Ne.symm hb), Equiv.swap_comm a 0]
          exact K.mul_mem (K.mul_mem (hswap0 a) (hswap0 b)) (hswap0 a)
  rw [eq_top_iff]
  intro σ _
  exact σ.swap_induction_on K.one_mem fun {π x y} _ hπ ↦ K.mul_mem (hswap x y) hπ

private lemma lift5_gens_check :
    ∀ i : Fin 34,
      (if isFive i then fiveIdx (Equiv.swap 0 1 (fiveInv i)) else i) = Equiv.swap 14 15 i ∧
      (if isFive i then fiveIdx (Equiv.swap 1 2 (fiveInv i)) else i) = Equiv.swap 15 18 i ∧
      (if isFive i then fiveIdx (Equiv.swap 2 3 (fiveInv i)) else i) = Equiv.swap 18 20 i ∧
      (if isFive i then fiveIdx (Equiv.swap 3 4 (fiveInv i)) else i) = Equiv.swap 20 22 i := by
  decide

private lemma lift5_gens :
    lift5 (Equiv.swap 0 1) = karateGen5 ∧ lift5 (Equiv.swap 1 2) = karateGen4 ∧
      lift5 (Equiv.swap 2 3) = karateGen2 ∧ lift5 (Equiv.swap 3 4) = karateGen1 :=
  ⟨RelIso.ext fun i ↦ (lift5_gens_check i).1, RelIso.ext fun i ↦ (lift5_gens_check i).2.1,
    RelIso.ext fun i ↦ (lift5_gens_check i).2.2.1, RelIso.ext fun i ↦ (lift5_gens_check i).2.2.2⟩

/-- The six explicit generators generate the entire automorphism group of `karate34`. -/
theorem karate34_aut_generated_by_gens :
    Subgroup.closure
      ({karateGen1, karateGen2, karateGen3, karateGen4, karateGen5, karateGen6} :
        Set (karate34 ≃g karate34)) = ⊤ := by
  set H := Subgroup.closure
    ({karateGen1, karateGen2, karateGen3, karateGen4, karateGen5, karateGen6} :
      Set (karate34 ≃g karate34))
  rw [eq_top_iff]
  intro φ _
  rw [← karate34AutEquiv.symm_apply_apply φ]
  change tripleToAut (autToTriple φ) ∈ H
  rw [tripleToAut]
  have h1 : (if (autToTriple φ).1 0 = 0 then (1 : karate34 ≃g karate34) else karateGen6) ∈ H := by
    split_ifs <;> [exact H.one_mem; exact Subgroup.subset_closure (by simp)]
  have h2 :
      (if (autToTriple φ).2.1 0 = 0 then (1 : karate34 ≃g karate34) else karateGen3) ∈ H := by
    split_ifs <;> [exact H.one_mem; exact Subgroup.subset_closure (by simp)]
  have h3 : lift5 (autToTriple φ).2.2 ∈ H := by
    let lift5Hom : Equiv.Perm (Fin 5) →* (karate34 ≃g karate34) :=
      { toFun := lift5
        map_one' := by
          refine RelIso.ext fun i ↦ ?_
          by_cases hi : isFive i = true <;> simp [lift5, hi, (pair_five_props.2.2 i).2.2.2]
        map_mul' := fun ρ₁ ρ₂ ↦ by
          refine RelIso.ext fun i ↦ ?_
          by_cases hi : isFive i = true <;>
            simp [lift5, hi, (pair_five_props.2.1 _).2.1, (pair_five_props.2.1 _).1] }
    have hsub : Subgroup.closure
        ({Equiv.swap (0 : Fin 5) 1, Equiv.swap 1 2, Equiv.swap 2 3, Equiv.swap 3 4} :
          Set (Equiv.Perm (Fin 5))) ≤ H.comap lift5Hom := by
      rw [Subgroup.closure_le]
      intro σ hσ
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
      rcases hσ with rfl | rfl | rfl | rfl
      · change lift5 (Equiv.swap 0 1) ∈ H
        rw [lift5_gens.1]; exact Subgroup.subset_closure (by simp)
      · change lift5 (Equiv.swap 1 2) ∈ H
        rw [lift5_gens.2.1]; exact Subgroup.subset_closure (by simp)
      · change lift5 (Equiv.swap 2 3) ∈ H
        rw [lift5_gens.2.2.1]; exact Subgroup.subset_closure (by simp)
      · change lift5 (Equiv.swap 3 4) ∈ H
        rw [lift5_gens.2.2.2]; exact Subgroup.subset_closure (by simp)
    rw [perm_fin5_closure_adj_swaps] at hsub
    exact Subgroup.mem_comap.mp (hsub (Subgroup.mem_top _))
  exact H.mul_mem (H.mul_mem h1 h2) h3

/-- Exact characterization of the 27 vertex automorphism orbits of `karate34`. -/
theorem karate34_sameOrbit_iff (u v : Fin 34) :
    sameOrbit karate34 u v ↔
      u = v ∨
        (u ∈ ({4, 10} : Finset (Fin 34)) ∧ v ∈ ({4, 10} : Finset (Fin 34))) ∨
        (u ∈ ({5, 6} : Finset (Fin 34)) ∧ v ∈ ({5, 6} : Finset (Fin 34))) ∨
        (u ∈ ({17, 21} : Finset (Fin 34)) ∧ v ∈ ({17, 21} : Finset (Fin 34))) ∨
        (u ∈ ({14, 15, 18, 20, 22} : Finset (Fin 34)) ∧
          v ∈ ({14, 15, 18, 20, 22} : Finset (Fin 34))) := by
  rw [← orbitRep_eq_iff u v, sameOrbit_iff]
  refine ⟨fun ⟨φ, hφ⟩ ↦ hφ ▸ (orbitRep_aut φ u).symm, fun hcl ↦ ?_⟩
  rcases (orbitRep_eq_iff u v).mp hcl with rfl | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact ⟨1, rfl⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
      first | exact ⟨1, rfl⟩ | exact ⟨karateGen6, by decide⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
      first | exact ⟨1, rfl⟩ | exact ⟨karateGen6, by decide⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
      first | exact ⟨1, rfl⟩ | exact ⟨karateGen3, by decide⟩
  · refine ⟨lift5 (Equiv.swap (fiveInv u) (fiveInv v)), ?_⟩
    change (if isFive u then fiveIdx (Equiv.swap (fiveInv u) (fiveInv v) (fiveInv u))
      else u) = v
    simp only [(orbitRep_props u).2.2.2.2.mpr hu, ↓reduceIte, Equiv.swap_apply_left,
      (pair_five_props.2.2 v).2.2.2 ((orbitRep_props v).2.2.2.2.mpr hv)]

/-! ### 3. Exact EVC Separation of All 27 Orbits -/

private lemma foldl_ite_ne_add_eq_sum (i : Fin 34) (f : Fin 34 → Nat) :
    Fin.foldl 34 (fun s j ↦ if j = i then s else s + f j) 0 = ∑ j with j ≠ i, f j := by
  have hfun : (fun (s : Nat) (j : Fin 34) ↦ if j = i then s else s + f j) =
      (fun s j ↦ s + if j = i then 0 else f j) := by
    funext s j; split_ifs <;> simp
  rw [hfun, foldl_add_eq_sum (M := Nat), Finset.sum_filter]
  exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j = i <;> simp [hj]

private lemma natAbs_cast_real (x : Int) : ((x.natAbs : Nat) : ℝ) = |(x : ℝ)| := by
  rcases Int.natAbs_eq x with h | h
  · have hx : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by omega : (0 : Int) ≤ x)
    have h1 : ((x.natAbs : Nat) : Int) = x := h.symm
    rw [← Int.cast_natCast, h1, abs_of_nonneg hx]
  · have hx : (x : ℝ) ≤ 0 := by exact_mod_cast (by omega : x ≤ (0 : Int))
    have h1 : ((x.natAbs : Nat) : Int) = -x := by omega
    rw [← Int.cast_natCast, h1, Int.cast_neg, abs_of_nonpos hx]

private lemma karate34_rem_diagDom_real (i : Fin 34) :
    ∑ j with j ≠ i, |(karate34Rem i j : ℝ)| ≤ (karate34Rem i i : ℝ) := by
  have hnat := karate34_diagDom_row i
  rw [foldl_ite_ne_add_eq_sum i (fun j ↦ Int.natAbs (karate34Rem i j))] at hnat
  have hreal : (((∑ j with j ≠ i, (karate34Rem i j).natAbs : Nat) : Int) : ℝ) ≤
      (karate34Rem i i : ℝ) := Int.cast_le.mpr hnat
  rw [Int.cast_natCast, Nat.cast_sum] at hreal
  simpa only [natAbs_cast_real] using hreal

/-- Certified Rayleigh upper bound orthogonal to `w = karate34W`:
`y ⬝ᵥ (A *ᵥ y) - (3 / 2^40) * (w ⬝ᵥ y)^2 ≤ (25 / 4) * (y ⬝ᵥ y)`. -/
theorem karate34_rayleigh_bound (y : Fin 34 → ℝ) :
    y ⬝ᵥ (karate34.adjMatrix ℝ *ᵥ y) -
        (3 / (1099511627776 : ℝ)) * ((fun i ↦ (karate34W i : ℝ)) ⬝ᵥ y) ^ 2 ≤
      (25 / 4 : ℝ) * (y ⬝ᵥ y) := by
  let w : Fin 34 → ℝ := fun i ↦ (karate34W i : ℝ)
  let R : Matrix (Fin 34) (Fin 34) ℝ := fun i j ↦ (karate34Rem i j : ℝ)
  let L : Fin 34 → Fin 34 → ℝ := fun i k ↦ (karate34Chol i k : ℝ)
  have hR_symm : R.IsSymm := by ext i j; exact Int.cast_inj.mpr (karate34Rem_symm j i)
  have hR_nn : 0 ≤ y ⬝ᵥ (R *ᵥ y) :=
    dotProduct_mulVec_nonneg_of_diagDom hR_symm karate34_rem_diagDom_real y
  have hR_entry : ∀ i j : Fin 34, R i j =
      (if i = j then (25 / 4 : ℝ) * (1099511627776 : ℝ) else 0) -
        (1099511627776 : ℝ) * karate34.adjMatrix ℝ i j + 3 * w i * w j -
        (268435456 : ℝ) * ∑ k : Fin 34, L i k * L j k := fun i j ↦ by
    simp only [R, w, L, karate34Rem_def]
    rw [foldl_add_eq_sum (M := Int)]
    push_cast
    have hdiag : (if i = j then (6871947673600 : ℝ) else 0) =
        if i = j then (25 / 4 : ℝ) * (1099511627776 : ℝ) else 0 := by split_ifs <;> norm_num
    have hadj : (if karate34Adj i j = true then (1099511627776 : ℝ) else 0) =
        (1099511627776 : ℝ) * karate34.adjMatrix ℝ i j := by
      simp only [SimpleGraph.adjMatrix_apply, karate34_adj_iff]
      split_ifs <;> norm_num
    rw [hdiag, hadj]
  have hchol : ∑ i : Fin 34, ∑ j : Fin 34, (∑ k : Fin 34, L i k * L j k) * y i * y j =
      ∑ k : Fin 34, (∑ i : Fin 34, L i k * y i) ^ 2 := by
    calc ∑ i : Fin 34, ∑ j : Fin 34, (∑ k : Fin 34, L i k * L j k) * y i * y j
        = ∑ i : Fin 34, ∑ k : Fin 34, ∑ j : Fin 34, L i k * L j k * y i * y j := by
          simp_rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ k : Fin 34, ∑ i : Fin 34, ∑ j : Fin 34, L i k * L j k * y i * y j := Finset.sum_comm
      _ = ∑ k : Fin 34, (∑ i : Fin 34, L i k * y i) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have h1 : ∑ i : Fin 34, ∑ j : Fin 34,
      (if i = j then (25 / 4 : ℝ) * (1099511627776 : ℝ) else 0) * y i * y j =
      (1099511627776 : ℝ) * ((25 / 4 : ℝ) * (y ⬝ᵥ y)) := by
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : ∑ i : Fin 34, ∑ j : Fin 34, karate34.adjMatrix ℝ i j * y i * y j =
      y ⬝ᵥ (karate34.adjMatrix ℝ *ᵥ y) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hquad : y ⬝ᵥ (R *ᵥ y) =
      (1099511627776 : ℝ) * ((25 / 4 : ℝ) * (y ⬝ᵥ y) - y ⬝ᵥ (karate34.adjMatrix ℝ *ᵥ y)) +
        3 * (w ⬝ᵥ y) ^ 2 - (268435456 : ℝ) * ∑ k : Fin 34, (∑ i : Fin 34, L i k * y i) ^ 2 := by
    have hRmul : y ⬝ᵥ (R *ᵥ y) = ∑ i : Fin 34, ∑ j : Fin 34,
        ((if i = j then (25 / 4 : ℝ) * (1099511627776 : ℝ) else 0) * y i * y j -
          (1099511627776 : ℝ) * (karate34.adjMatrix ℝ i j * y i * y j) +
          3 * (w i * y i * (w j * y j)) -
          (268435456 : ℝ) * ((∑ k : Fin 34, L i k * L j k) * y i * y j)) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hR_entry i j]; ring
    have hw_dot : ∑ i : Fin 34, w i * y i * ∑ j : Fin 34, w j * y j = (w ⬝ᵥ y) ^ 2 := by
      rw [← Finset.sum_mul, ← dotProduct, sq]
    rw [hRmul]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hchol, h1, h2,
      hw_dot]
    ring
  have hchol_nn : 0 ≤ (268435456 : ℝ) * ∑ k : Fin 34, (∑ i : Fin 34, L i k * y i) ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hscaled : 0 ≤ (1099511627776 : ℝ) *
      ((25 / 4 : ℝ) * (y ⬝ᵥ y) - y ⬝ᵥ (karate34.adjMatrix ℝ *ᵥ y) +
        (3 / (1099511627776 : ℝ)) * (w ⬝ᵥ y) ^ 2) := by
    have heq : (1099511627776 : ℝ) *
        ((25 / 4 : ℝ) * (y ⬝ᵥ y) - y ⬝ᵥ (karate34.adjMatrix ℝ *ᵥ y) +
          (3 / (1099511627776 : ℝ)) * (w ⬝ᵥ y) ^ 2) =
        y ⬝ᵥ (R *ᵥ y) + (268435456 : ℝ) * ∑ k : Fin 34, (∑ i : Fin 34, L i k * y i) ^ 2 := by
      rw [hquad]; ring
    linarith
  have hdiv := nonneg_of_mul_nonneg_right hscaled (by norm_num)
  linarith

private lemma karate34Res2_eq_sum :
    karate34Res2 = ∑ i : Fin 34,
      (16384 * (∑ j : Fin 34, if karate34Adj i j = true then karate34W j else 0) -
        110194 * karate34W i) ^ 2 := by
  have hfold : karate34Res2 = Fin.foldl 34 (fun s i ↦
      let awi := Fin.foldl 34 (fun a j ↦ if karate34Adj i j then a + karate34W j else a) 0
      let d := 16384 * awi - 110194 * karate34W i
      s + d * d) 0 := rfl
  rw [hfold]
  have hinner : ∀ i : Fin 34,
      Fin.foldl 34 (fun a j ↦ if karate34Adj i j then a + karate34W j else a) 0 =
        ∑ j : Fin 34, if karate34Adj i j = true then karate34W j else 0 := fun i ↦ by
    rw [foldl_step_congr _ (fun a j ↦ a + if karate34Adj i j = true then karate34W j else 0)
        (fun a j ↦ by split_ifs <;> simp) 0,
      foldl_add_eq_sum (M := Int)]
  rw [foldl_step_congr _ (fun s i ↦ s +
      (16384 * (∑ j : Fin 34, if karate34Adj i j = true then karate34W j else 0) -
        110194 * karate34W i) ^ 2)
      (fun s i ↦ by dsimp only; rw [hinner i, sq]) 0,
    foldl_add_eq_sum (M := Int)]

private lemma karate34_res_dot_eq :
    let w : Fin 34 → ℝ := fun i ↦ (karate34W i : ℝ)
    let lamHat : ℝ := 110194 / 16384
    (karate34.adjMatrix ℝ *ᵥ w - lamHat • w) ⬝ᵥ (karate34.adjMatrix ℝ *ᵥ w - lamHat • w) =
      (karate34Res2 : ℝ) / (16384 : ℝ) ^ 2 := by
  intro w lamHat
  have hcast : (karate34Res2 : ℝ) = ∑ i : Fin 34,
      ((16384 : ℝ) * (karate34.adjMatrix ℝ *ᵥ w) i - (110194 : ℝ) * w i) ^ 2 := by
    rw [karate34Res2_eq_sum]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmul : (karate34.adjMatrix ℝ *ᵥ w) i =
        ∑ j : Fin 34, if karate34Adj i j = true then w j else 0 := by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [SimpleGraph.adjMatrix_apply, karate34_adj_iff]
      split_ifs <;> simp
    rw [hmul]
  rw [hcast]
  simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, lamHat, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  field_simp

/-- Vertices of `karate34` with distinct quantized Perron weights `karate34W` have distinct EVC. -/
theorem karate34_evc_ne_of_W_ne (i j : Fin 34) (hne : karate34W i ≠ karate34W j) :
    evc karate34 i ≠ evc karate34 j := by
  let w : Fin 34 → ℝ := fun k ↦ (karate34W k : ℝ)
  let μ : ℝ := 25 / 4
  let lamHat : ℝ := 110194 / 16384
  have hμ : μ < lamHat := by norm_num [μ, lamHat]
  have hres_lt : 2 * (karate34Res2 : ℝ) < (60746436 : ℝ) * 408 * 408 := by
    exact_mod_cast karate34_res2_lt
  have hmin : (408 : ℝ) ≤ |w i - w j| := by
    have hir : (((408 : Nat) : Int) : ℝ) ≤
        (((Int.natAbs (karate34W i - karate34W j) : Nat) : Int) : ℝ) :=
      Int.cast_le.mpr (Int.ofNat_le.mpr (karate34_min_gap i j hne))
    rw [Int.cast_natCast, Int.cast_natCast] at hir
    simpa only [Nat.cast_ofNat, natAbs_cast_real, Int.cast_sub, w] using hir
  have hsq_diff : (408 : ℝ) ^ 2 ≤ (w i - w j) ^ 2 := by nlinarith [sq_abs (w i - w j)]
  have hgap_sq : (lamHat - μ) ^ 2 = (60746436 : ℝ) / (16384 : ℝ) ^ 2 := by norm_num [lamHat, μ]
  have hgap :
      2 * ((karate34.adjMatrix ℝ *ᵥ w - lamHat • w) ⬝ᵥ
          (karate34.adjMatrix ℝ *ᵥ w - lamHat • w)) <
        (lamHat - μ) ^ 2 * (w i - w j) ^ 2 := by
    rw [karate34_res_dot_eq, hgap_sq]
    have h1 : 2 * (karate34Res2 : ℝ) < (60746436 : ℝ) * (w i - w j) ^ 2 := by nlinarith
    calc 2 * ((karate34Res2 : ℝ) / (16384 : ℝ) ^ 2)
        = (2 * (karate34Res2 : ℝ)) / (16384 : ℝ) ^ 2 := by ring
      _ < ((60746436 : ℝ) * (w i - w j) ^ 2) / (16384 : ℝ) ^ 2 :=
          div_lt_div_of_pos_right h1 (by norm_num)
      _ = ((60746436 : ℝ) / (16384 : ℝ) ^ 2) * (w i - w j) ^ 2 := by ring
  exact evc_ne_of_rayleigh_residual karate34_connected hμ karate34_rayleigh_bound hgap

private def wClass (w : Int) : Nat :=
  match w with
  | 372760 => 0 | 278879 => 1 | 332600 => 2 | 221438 => 3 | 79659 => 4 | 83344 => 5
  | 179264 => 7 | 238450 => 8 | 107662 => 9 | 55423 => 11 | 88347 => 12 | 237474 => 13
  | 106329 => 14 | 24784 => 16 | 96888 => 17 | 155098 => 19 | 157411 => 23 | 59824 => 24
  | 62082 => 25 | 79251 => 26 | 139961 => 27 | 137445 => 28 | 141517 => 29 | 183247 => 30
  | 200314 => 31 | 323637 => 32 | 391500 => 33 | _ => 99

private lemma wClass_karate34W : ∀ i : Fin 34, wClass (karate34W i) = (orbitRep i).val := by
  decide

/-- Exact characterization of EVC equality on `karate34`: two vertices have identical eigenvector
centrality if and only if they belong to the same automorphism orbit. -/
theorem karate34_evc_eq_iff_sameOrbit (u v : Fin 34) :
    evc karate34 u = evc karate34 v ↔ sameOrbit karate34 u v := by
  refine ⟨fun heq ↦ ?_, evc_eq_of_sameOrbit karate34_connected⟩
  have hw : karate34W u = karate34W v := by
    by_contra hne
    exact karate34_evc_ne_of_W_ne u v hne heq
  rw [karate34_sameOrbit_iff, ← orbitRep_eq_iff u v, Fin.ext_iff, ← wClass_karate34W u,
    ← wClass_karate34W v, hw]

end Papers.arxiv_2102_06957
