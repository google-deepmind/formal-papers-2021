module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ashwin Nayak, "Deterministic Algorithms for the Hidden Subgroup Problem", arXiv:2104.14436 (v3),
https://arxiv.org/abs/2104.14436 (DOI: 10.26421/QIC22.9-10-3). Original paper copyright (c)
2021-2022 the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Computability.QueryComplexity.HiddenSubgroup
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases

/-!
# Deterministic Complexity of the Simon Problem (`arXiv:2104.14436v3`)

This module formalizes Section 2 (Theorem 2.1, ``, and Equations (2.1)--(2.2))
of Ashwin Nayak, *"Deterministic Algorithms for the Hidden Subgroup Problem"*, `arXiv:2104.14436v3`
(`main.tex`), establishing tight upper and lower bounds for the
deterministic query complexity of Simon's problem over `(Fin k → ZMod 2) → S`.

## Main declarations

- `Papers.arxiv_2104_14436.simonAlgorithm`: deterministic oracle algorithm querying the
  $2^{\lfloor k/2 \rfloor}$ prefix vectors $u 0^{\lceil k/2 \rceil}$ and $2^{\lceil k/2 \rceil}$
  suffix vectors $0^{\lfloor k/2 \rfloor} v$ via `QueryComplexity.OracleAlg.queryMap` and returning
  `some (x + y)` on a colliding pair `x ≠ y` with `f x = f y`, or `none` if no collision occurs.
- `Papers.arxiv_2104_14436.simonAlgorithm_queries`: exact query count
  `(simonAlgorithm k S).queries f = 2 ^ (k / 2) + 2 ^ ((k + 1) / 2)`.
- `Papers.arxiv_2104_14436.simonAlgorithm_run_of_injective`,
  `Papers.arxiv_2104_14436.simonAlgorithm_run_of_hides`: correctness of `simonAlgorithm` on
  injective oracles and on oracles hiding a nonzero Simon element
  $s \in \mathbb{F}_2^k \setminus \{0\}$.
- `Papers.arxiv_2104_14436.simon_det_lower_bound`: deterministic query lower bound
  $q \le \mathrm{queries}(A, f_0)$ where $q$ is the least positive integer with
  $\binom{q}{2} \ge 2^k - 1$.
- `Papers.arxiv_2104_14436.simon_det_lower_bound_ge_rpow`: real-power lower bound
  $2^{(k + 1) / 2} \le q$ for $k \ge 2$ (Equations (2.1)--(2.2)).
- `Papers.arxiv_2104_14436.thm_simon_det`: combined upper and lower bound theorem for the
  deterministic query complexity of the Simon problem (``).

## Source correspondence

- `` (`main.tex`, Section 2, Theorem 2.1):
  `Papers.arxiv_2104_14436.simonAlgorithm`, `Papers.arxiv_2104_14436.simonAlgorithm_queries`,
  `Papers.arxiv_2104_14436.simonAlgorithm_run_of_injective`,
  `Papers.arxiv_2104_14436.simonAlgorithm_run_of_hides`,
  `Papers.arxiv_2104_14436.simon_det_lower_bound`, `Papers.arxiv_2104_14436.thm_simon_det`.
- Equations (2.1)--(2.2) (`main.tex`, Section 2):
  `Papers.arxiv_2104_14436.simon_det_lower_bound_ge_rpow`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_14436

open QueryComplexity

section Helpers

/-- Exhaustive list of all $2^m$ binary vectors in `Fin m → ZMod 2`. -/
def allBitVecs : (m : ℕ) → List (Fin m → ZMod 2)
  | 0 => [![ ]]
  | m + 1 => (allBitVecs m).map (Fin.cons 0) ++ (allBitVecs m).map (Fin.cons 1)

/-- Definitional unfolding of `Papers.arxiv_2104_14436.allBitVecs`. -/
lemma allBitVecs_def (m : ℕ) :
    allBitVecs m =
      match m with
      | 0 => [![ ]]
      | m + 1 => (allBitVecs m).map (Fin.cons 0) ++ (allBitVecs m).map (Fin.cons 1) := by
  cases m <;> rfl

private lemma length_allBitVecs (m : ℕ) : (allBitVecs m).length = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [allBitVecs_def]
    simp only [List.length_append, List.length_map, ih]
    ring

private lemma zmod2_eq_zero_or_one (b : ZMod 2) : b = 0 ∨ b = 1 := by
  fin_cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma mem_allBitVecs {m : ℕ} (u : Fin m → ZMod 2) : u ∈ allBitVecs m := by
  induction m with
  | zero =>
    have hu : u = ![] := Subsingleton.elim u ![]
    rw [hu, allBitVecs_def]
    exact List.mem_singleton_self _
  | succ m ih =>
    rw [← Fin.cons_self_tail u, allBitVecs_def, List.mem_append]
    rcases zmod2_eq_zero_or_one (u 0) with h | h <;> rw [h]
    · exact Or.inl (List.mem_map_of_mem (ih (Fin.tail u)))
    · exact Or.inr (List.mem_map_of_mem (ih (Fin.tail u)))

/-- Embed a prefix vector `u : Fin (k / 2) → ZMod 2` into `Fin k → ZMod 2` by zero-padding the
trailing coordinates. -/
def padRight (k : ℕ) (u : Fin (k / 2) → ZMod 2) : Fin k → ZMod 2 :=
  fun i ↦ if h : i.1 < k / 2 then u ⟨i.1, h⟩ else 0

/-- Definitional unfolding of `Papers.arxiv_2104_14436.padRight`. -/
lemma padRight_def (k : ℕ) (u : Fin (k / 2) → ZMod 2) :
    padRight k u = fun i ↦ if h : i.1 < k / 2 then u ⟨i.1, h⟩ else 0 := rfl

/-- Embed a suffix vector `v : Fin (k - k / 2) → ZMod 2` into `Fin k → ZMod 2` by zero-padding
the leading `k / 2` coordinates. -/
def padLeft (k : ℕ) (v : Fin (k - k / 2) → ZMod 2) : Fin k → ZMod 2 :=
  fun i ↦ if h : i.1 < k / 2 then 0 else v ⟨i.1 - k / 2, by omega⟩

/-- Definitional unfolding of `Papers.arxiv_2104_14436.padLeft`. -/
lemma padLeft_def (k : ℕ) (v : Fin (k - k / 2) → ZMod 2) :
    padLeft k v = fun i ↦ if h : i.1 < k / 2 then 0 else v ⟨i.1 - k / 2, by omega⟩ := rfl

private lemma exists_padRight_add_padLeft {k : ℕ} (s : Fin k → ZMod 2) (hs : s ≠ 0) :
    ∃ u : Fin (k / 2) → ZMod 2, ∃ v : Fin (k - k / 2) → ZMod 2,
      padRight k u ≠ padLeft k v ∧ padRight k u + padLeft k v = s := by
  let u : Fin (k / 2) → ZMod 2 := fun j ↦ s ⟨j.1, by omega⟩
  let v : Fin (k - k / 2) → ZMod 2 := fun j ↦ s ⟨k / 2 + j.1, by omega⟩
  have hsum : padRight k u + padLeft k v = s := by
    ext i
    simp only [Pi.add_apply, padRight_def, padLeft_def]
    split_ifs with h
    · simp [u]
    · simp only [v, zero_add]
      congr 1
      ext
      dsimp
      omega
  refine ⟨u, v, fun heq ↦ hs ?_, hsum⟩
  rw [← hsum]
  ext i
  have hi := congrFun heq i
  simp only [Pi.add_apply, padRight_def, padLeft_def] at hi ⊢
  split_ifs with h
  · simp only [h, ↓reduceDIte] at hi ⊢
    rw [hi, add_zero]
    rfl
  · simp only [h, ↓reduceDIte] at hi ⊢
    rw [← hi, zero_add]
    rfl

/-- Query list of length $2^{\lfloor k/2 \rfloor} + 2^{\lceil k/2 \rceil}$ enumerating all
zero-padded prefix vectors $u 0^{\lceil k/2 \rceil}$ followed by all zero-padded suffix vectors
$0^{\lfloor k/2 \rfloor} v$. -/
def simonQueryList (k : ℕ) : List (Fin k → ZMod 2) :=
  ((allBitVecs (k / 2)).map (padRight k)) ++ ((allBitVecs (k - k / 2)).map (padLeft k))

/-- Definitional unfolding of `Papers.arxiv_2104_14436.simonQueryList`. -/
lemma simonQueryList_def (k : ℕ) :
    simonQueryList k =
      ((allBitVecs (k / 2)).map (padRight k)) ++ ((allBitVecs (k - k / 2)).map (padLeft k)) := rfl

private lemma length_simonQueryList (k : ℕ) :
    (simonQueryList k).length = 2 ^ (k / 2) + 2 ^ ((k + 1) / 2) := by
  simp only [simonQueryList_def, List.length_append, List.length_map, length_allBitVecs]
  congr 2
  omega

/-- Scan a list of `(query, answer)` pairs for a colliding pair `x ≠ y` with equal answers and
return `some (x + y)` if found, or `none` otherwise. -/
def findSimonCollision {Q S : Type*} [DecidableEq Q] [DecidableEq S] [Add Q] :
    List (Q × S) → Option Q
  | [] => none
  | (x, sx) :: rest =>
    match rest.find? (fun p ↦ decide (x ≠ p.1 ∧ sx = p.2)) with
    | some (y, _) => some (x + y)
    | none => findSimonCollision rest

/-- Definitional unfolding of `Papers.arxiv_2104_14436.findSimonCollision`. -/
lemma findSimonCollision_def {Q S : Type*} [DecidableEq Q] [DecidableEq S] [Add Q]
    (pairs : List (Q × S)) :
    findSimonCollision pairs =
      match pairs with
      | [] => none
      | (x, sx) :: rest =>
        match rest.find? (fun p ↦ decide (x ≠ p.1 ∧ sx = p.2)) with
        | some (y, _) => some (x + y)
        | none => findSimonCollision rest := by
  cases pairs with
  | nil => rfl
  | cons hd rest => rcases hd with ⟨x, sx⟩; rfl

private lemma findSimonCollision_eq_some {Q S : Type*} [DecidableEq Q] [DecidableEq S] [Add Q]
    {pairs : List (Q × S)} {z : Q} (hz : findSimonCollision pairs = some z) :
    ∃ x y : Q, ∃ s : S, (x, s) ∈ pairs ∧ (y, s) ∈ pairs ∧ x ≠ y ∧ z = x + y := by
  induction pairs with
  | nil => rw [findSimonCollision_def] at hz; cases hz
  | cons hd rest ih =>
    rcases hd with ⟨x, sx⟩
    rw [findSimonCollision_def] at hz
    dsimp only at hz
    cases hfind : rest.find? (fun p ↦ decide (x ≠ p.1 ∧ sx = p.2)) with
    | some q =>
      rcases q with ⟨y, sy⟩
      rw [hfind] at hz
      injection hz with hxy
      have hmem := List.mem_of_find?_eq_some hfind
      have hpred := List.find?_some hfind
      simp only [decide_eq_true_eq] at hpred
      rcases hpred with ⟨hne, rfl⟩
      exact ⟨x, y, sx, List.mem_cons_self, List.mem_cons_of_mem _ hmem, hne, hxy.symm⟩
    | none =>
      rw [hfind] at hz
      obtain ⟨a, b, s, ha, hb, hne, hab⟩ := ih hz
      exact ⟨a, b, s, List.mem_cons_of_mem _ ha, List.mem_cons_of_mem _ hb, hne, hab⟩

private lemma findSimonCollision_ne_none_of_mem {Q S : Type*} [DecidableEq Q] [DecidableEq S]
    [Add Q] {pairs : List (Q × S)} {u v : Q} {s : S}
    (hu : (u, s) ∈ pairs) (hv : (v, s) ∈ pairs) (huv : u ≠ v) :
    findSimonCollision pairs ≠ none := by
  induction pairs with
  | nil => cases hu
  | cons hd rest ih =>
    rcases hd with ⟨x, sx⟩
    rw [findSimonCollision_def]
    dsimp only
    cases hfind : rest.find? (fun p ↦ decide (x ≠ p.1 ∧ sx = p.2)) with
    | some q => simp
    | none =>
      have hno : ∀ p ∈ rest, ¬ (x ≠ p.1 ∧ sx = p.2) := by
        intro p hp hpred
        have hfalse := List.find?_eq_none.mp hfind p hp
        simp [hpred] at hfalse
      have hu_rest : (u, s) ∈ rest := by
        rcases List.mem_cons.mp hu with hhd | hrest
        · injection hhd with hux hsx
          subst hux hsx
          rcases List.mem_cons.mp hv with hhdv | hvrest
          · injection hhdv with huv_eq
            exact False.elim (huv huv_eq.symm)
          · exact False.elim (hno (v, s) hvrest ⟨huv, rfl⟩)
        · exact hrest
      have hv_rest : (v, s) ∈ rest := by
        rcases List.mem_cons.mp hv with hhd | hrest
        · injection hhd with hvx hsx
          subst hvx hsx
          exact False.elim (hno (u, s) hu_rest ⟨huv.symm, rfl⟩)
        · exact hrest
      exact ih hu_rest hv_rest

end Helpers

/-- Deterministic query algorithm for Simon's problem with parameter `k`: queries the
$2^{\lfloor k/2 \rfloor}$ prefix vectors $u 0^{\lceil k/2 \rceil}$ and $2^{\lceil k/2 \rceil}$
suffix vectors $0^{\lfloor k/2 \rfloor} v$ via `OracleAlg.queryMap`, returning `some (x + y)` if a
colliding pair `x ≠ y` with `f x = f y` is observed, and `none` otherwise. -/
def simonAlgorithm (k : ℕ) (S : Type*) [DecidableEq S] :
    OracleAlg (Fin k → ZMod 2) (fun _ ↦ S) (Option (Fin k → ZMod 2)) :=
  (OracleAlg.queryMap (simonQueryList k)).map findSimonCollision

/-- Definitional unfolding of `Papers.arxiv_2104_14436.simonAlgorithm`. -/
lemma simonAlgorithm_def (k : ℕ) (S : Type*) [DecidableEq S] :
    simonAlgorithm k S = (OracleAlg.queryMap (simonQueryList k)).map findSimonCollision := rfl

/-- `Papers.arxiv_2104_14436.simonAlgorithm` issues exactly
$2^{\lfloor k/2 \rfloor} + 2^{\lceil k/2 \rceil}$ oracle queries on every input function. -/
@[simp, grind =]
theorem simonAlgorithm_queries (k : ℕ) (S : Type*) [DecidableEq S] (f : (Fin k → ZMod 2) → S) :
    (simonAlgorithm k S).queries f = 2 ^ (k / 2) + 2 ^ ((k + 1) / 2) := by
  rw [simonAlgorithm_def, OracleAlg.queries_map, OracleAlg.queries_queryMap, length_simonQueryList]

/-- When `f : (Fin k → ZMod 2) → S` is injective, `Papers.arxiv_2104_14436.simonAlgorithm`
returns `none`. -/
theorem simonAlgorithm_run_of_injective {k : ℕ} {S : Type*} [DecidableEq S]
    {f : (Fin k → ZMod 2) → S} (hf : Function.Injective f) :
    (simonAlgorithm k S).run f = none := by
  rw [simonAlgorithm_def, OracleAlg.run_map]
  by_contra hne
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.mp hne
  obtain ⟨x, y, s, hx, hy, hxy, _⟩ := findSimonCollision_eq_some (Q := Fin k → ZMod 2) hz
  rw [OracleAlg.mem_run_queryMap_iff] at hx hy
  exact hxy (hf (hx.2.trans hy.2.symm))

/-- When `f : (Fin k → ZMod 2) → S` hides a nonzero Simon element `s ≠ 0`,
`Papers.arxiv_2104_14436.simonAlgorithm` finds and returns `some s`. -/
theorem simonAlgorithm_run_of_hides {k : ℕ} {S : Type*} [DecidableEq S]
    {f : (Fin k → ZMod 2) → S} {s : Fin k → ZMod 2}
    (hf : HidesSimonElement k f s) (hs : s ≠ 0) :
    (simonAlgorithm k S).run f = some s := by
  rw [simonAlgorithm_def, OracleAlg.run_map]
  obtain ⟨u, v, huv, huv_sum⟩ := exists_padRight_add_padLeft s hs
  have hu_mem : padRight k u ∈ simonQueryList k :=
    simonQueryList_def k ▸ List.mem_append_left _ (List.mem_map_of_mem (mem_allBitVecs u))
  have hv_mem : padLeft k v ∈ simonQueryList k :=
    simonQueryList_def k ▸ List.mem_append_right _ (List.mem_map_of_mem (mem_allBitVecs v))
  have hfu : (padRight k u, f (padRight k u)) ∈ (OracleAlg.queryMap (simonQueryList k)).run f :=
    (OracleAlg.mem_run_queryMap_iff _ _ _).mpr ⟨hu_mem, rfl⟩
  have hfv : (padLeft k v, f (padLeft k v)) ∈ (OracleAlg.queryMap (simonQueryList k)).run f :=
    (OracleAlg.mem_run_queryMap_iff _ _ _).mpr ⟨hv_mem, rfl⟩
  have hf_eq : f (padRight k u) = f (padLeft k v) := (hf _ _).mpr (Or.inr huv_sum)
  have hne : findSimonCollision ((OracleAlg.queryMap (simonQueryList k)).run f) ≠ none :=
    findSimonCollision_ne_none_of_mem hfu (hf_eq ▸ hfv) huv
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.mp hne
  obtain ⟨x, y, s', hx, hy, hxy, rfl⟩ := findSimonCollision_eq_some (Q := Fin k → ZMod 2) hz
  rw [OracleAlg.mem_run_queryMap_iff] at hx hy
  rw [hz, hf.eq_of_eq_of_ne (hx.2.trans hy.2.symm) hxy]

/-- Deterministic query complexity lower bound for the Simon problem: for $k \ge 1$ and
$|S| \ge 2^k$, any deterministic algorithm distinguishing injective oracles from oracles hiding a
nonzero Simon element must issue at least $q$ queries on every injective oracle $f_0$, where $q$ is
the least positive integer satisfying $\binom{q}{2} \ge 2^k - 1$. -/
theorem simon_det_lower_bound {k : ℕ} {S : Type*} [Fintype S]
    (hk : 1 ≤ k) (hs : 2 ^ k ≤ Fintype.card S)
    (alg : OracleAlg (Fin k → ZMod 2) (fun _ ↦ S) Bool)
    (hinj : ∀ f : (Fin k → ZMod 2) → S, Function.Injective f → alg.run f = true)
    (hhid : ∀ (f : (Fin k → ZMod 2) → S) (s : Fin k → ZMod 2),
      s ≠ 0 → HidesSimonElement k f s → alg.run f = false)
    (f₀ : (Fin k → ZMod 2) → S) (hf₀ : Function.Injective f₀)
    {q : ℕ} (hq : IsLeast { n : ℕ | 0 < n ∧ 2 ^ k - 1 ≤ Nat.choose n 2 } q) :
    q ≤ alg.queries f₀ := by
  by_contra hlt
  push Not at hlt
  set t := alg.queries f₀
  have hpow2 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have ht_choose : Nat.choose t 2 ≤ 2 ^ k - 2 := by
    by_cases ht0 : t = 0
    · rw [ht0, Nat.choose_zero_succ]
      omega
    · have ht_pos : 0 < t := Nat.pos_of_ne_zero ht0
      have hnot : ¬ (2 ^ k - 1 ≤ Nat.choose t 2) := fun hge ↦
        Nat.not_le_of_gt hlt (hq.2 ⟨ht_pos, hge⟩)
      omega
  set qs := alg.queriedFinset f₀
  have hqs_card : qs.card ≤ t := alg.card_queriedFinset_le_queries f₀
  let pairSums : Finset (Fin k → ZMod 2) := (qs.powersetCard 2).image (fun P ↦ ∑ z ∈ P, z)
  have hpair_card : pairSums.card ≤ 2 ^ k - 2 := by
    calc pairSums.card ≤ (qs.powersetCard 2).card := Finset.card_image_le
      _ = Nat.choose qs.card 2 := Finset.card_powersetCard 2 qs
      _ ≤ Nat.choose t 2 := Nat.choose_le_choose 2 hqs_card
      _ ≤ 2 ^ k - 2 := ht_choose
  let forbidden : Finset (Fin k → ZMod 2) := insert 0 pairSums
  have hforb_lt : forbidden.card < (Finset.univ : Finset (Fin k → ZMod 2)).card := by
    have hcard_univ : (Finset.univ : Finset (Fin k → ZMod 2)).card = 2 ^ k := by
      simp [ZMod.card]
    have hle : forbidden.card ≤ pairSums.card + 1 := Finset.card_insert_le 0 pairSums
    omega
  have hdiff_pos : 0 < (Finset.univ \ forbidden).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ forbidden)]
    omega
  obtain ⟨s, hs_mem⟩ := Finset.card_pos.mp hdiff_pos
  rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hs_mem
  have hs0 : s ≠ 0 := hs_mem.2.1
  have hs_not_pair : s ∉ pairSums := hs_mem.2.2
  have hqs_sum : ∀ x ∈ qs, ∀ y ∈ qs, x + y ≠ s := by
    intro x hx y hy hxy
    by_cases heq : x = y
    · subst heq
      have hxx : x + x = 0 := by
        ext i
        simp only [Pi.add_apply, Pi.zero_apply]
        rcases zmod2_eq_zero_or_one (x i) with h | h <;> rw [h] <;> rfl
      exact hs0 (hxy.symm.trans hxx)
    · have hpair_mem : ({x, y} : Finset (Fin k → ZMod 2)) ∈ qs.powersetCard 2 :=
        Finset.mem_powersetCard.mpr
          ⟨Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy), Finset.card_pair heq⟩
      have hsum_mem : x + y ∈ pairSums := by
        refine Finset.mem_image.mpr ⟨{x, y}, hpair_mem, ?_⟩
        rw [Finset.sum_pair heq]
      exact hs_not_pair (hxy ▸ hsum_mem)
  obtain ⟨f₁, hf₁, hag⟩ := HidesSimonElement.exists_agree_of_pair_sum_ne k hs hf₀ qs hs0 hqs_sum
  have hrun_eq : alg.run f₀ = alg.run f₁ :=
    alg.run_eq_of_eqOn_queriedFinset fun x hx ↦ (hag x hx).symm
  have htrue : alg.run f₀ = true := hinj f₀ hf₀
  have hfalse : alg.run f₁ = false := hhid f₁ s hs0 hf₁
  rw [hrun_eq, hfalse] at htrue
  exact Bool.false_ne_true htrue

/-- Real-power lower bound: for $k \ge 2$ and $\binom{q}{2} \ge 2^k - 1$, we have
$2^{(k + 1) / 2} \le q$. -/
theorem simon_det_lower_bound_ge_rpow {k q : ℕ} (hk : 2 ≤ k) (hq : 2 ^ k - 1 ≤ Nat.choose q 2) :
    (2 : ℝ) ^ (((k : ℝ) + 1) / 2) ≤ (q : ℝ) := by
  have hpow4 : 4 ≤ 2 ^ k := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have hmul : 2 * (2 ^ k - 1) ≤ q * (q - 1) := by
    rw [Nat.choose_two_right] at hq
    omega
  have hq3 : 3 ≤ q := by
    by_contra hlt
    have hqq : q * (q - 1) ≤ 2 := by
      rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2) with rfl | rfl | rfl <;> omega
    omega
  have hnat_sq : 2 ^ (k + 1) ≤ q ^ 2 := by
    have hpow_eq : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have hq_sq : q * q = q * (q - 1) + q := by
      zify
      rw [Nat.cast_sub (by omega : 1 ≤ q)]
      ring
    rw [sq, hq_sq]
    omega
  have hreal_sq : ((2 : ℝ) ^ (((k : ℝ) + 1) / 2)) ^ 2 ≤ (q : ℝ) ^ 2 := by
    have hrpow : ((2 : ℝ) ^ (((k : ℝ) + 1) / 2)) ^ 2 = (2 : ℝ) ^ (k + 1) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (((k : ℝ) + 1) / 2)) 2,
        ← Real.rpow_mul (by norm_num)]
      have hexp : (((k : ℝ) + 1) / 2) * (2 : ℕ) = ((k + 1 : ℕ) : ℝ) := by
        push_cast
        ring
      rw [hexp, Real.rpow_natCast]
    rw [hrpow]
    exact_mod_cast hnat_sq
  exact le_of_sq_le_sq hreal_sq (Nat.cast_nonneg q)

private lemma exists_simon_choose_ge (k : ℕ) :
    ∃ n : ℕ, 0 < n ∧ 2 ^ k - 1 ≤ Nat.choose n 2 := by
  refine ⟨2 ^ k + 1, Nat.succ_pos _, ?_⟩
  rw [Nat.choose_two_right, Nat.add_sub_cancel]
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hdiv : 2 ^ k ≤ (2 ^ k + 1) * 2 ^ k / 2 := by
    rw [Nat.le_div_iff_mul_le (by decide)]
    nlinarith
  omega

/-- Deterministic upper and lower query-complexity bounds for Simon's problem: for every $k \ge 1$
and finite codomain $S$ with $|S| \ge 2^k$, `Papers.arxiv_2104_14436.simonAlgorithm` solves
Simon's problem in $2^{\lfloor k/2 \rfloor} + 2^{\lceil k/2 \rceil}$ queries (returning `some s`
when hiding $s \ne 0$ and `none` when injective), while any deterministic decision algorithm
requires at least $q$ queries on every injective oracle, where $q$ is the least positive integer
with $\binom{q}{2} \ge 2^k - 1$ (satisfying $q \ge 2^{(k+1)/2}$ for $k \ge 2$). -/
theorem thm_simon_det (k : ℕ) (hk : 1 ≤ k) (S : Type*) [Fintype S] [DecidableEq S]
    (hs : 2 ^ k ≤ Fintype.card S) :
    (∀ f : (Fin k → ZMod 2) → S,
      (simonAlgorithm k S).queries f = 2 ^ (k / 2) + 2 ^ ((k + 1) / 2)) ∧
    (∀ f : (Fin k → ZMod 2) → S,
      Function.Injective f → (simonAlgorithm k S).run f = none) ∧
    (∀ (f : (Fin k → ZMod 2) → S) (s : Fin k → ZMod 2),
      s ≠ 0 → HidesSimonElement k f s → (simonAlgorithm k S).run f = some s) ∧
    (∃ q : ℕ, IsLeast { n : ℕ | 0 < n ∧ 2 ^ k - 1 ≤ Nat.choose n 2 } q ∧
      (2 ≤ k → (2 : ℝ) ^ (((k : ℝ) + 1) / 2) ≤ (q : ℝ)) ∧
      ∀ (alg : OracleAlg (Fin k → ZMod 2) (fun _ ↦ S) Bool),
        (∀ f : (Fin k → ZMod 2) → S, Function.Injective f → alg.run f = true) →
        (∀ (f : (Fin k → ZMod 2) → S) (s : Fin k → ZMod 2),
          s ≠ 0 → HidesSimonElement k f s → alg.run f = false) →
        ∀ f₀ : (Fin k → ZMod 2) → S, Function.Injective f₀ → q ≤ alg.queries f₀) := by
  classical
  refine ⟨simonAlgorithm_queries k S, fun _ hf ↦ simonAlgorithm_run_of_injective hf,
    fun _ _ hs0 hf ↦ simonAlgorithm_run_of_hides hf hs0, ?_⟩
  refine ⟨Nat.find (exists_simon_choose_ge k),
    ⟨Nat.find_spec (exists_simon_choose_ge k), fun _ hm ↦ Nat.find_min' _ hm⟩, ?_, ?_⟩
  · intro hk2
    exact simon_det_lower_bound_ge_rpow hk2 (Nat.find_spec (exists_simon_choose_ge k)).2
  · intro alg hinj hhid f₀ hf₀
    exact simon_det_lower_bound hk hs alg hinj hhid f₀ hf₀
      ⟨Nat.find_spec (exists_simon_choose_ge k), fun _ hm ↦ Nat.find_min' _ hm⟩

/-- Concrete Simon witness for `k = 2` on `Fin 2 → ZMod 2`: `simonAlgorithm` uses `4` queries,
returns `none` on `id`, returns `some ![1, 1]` on `fun x ↦ ![x 0 + x 1, 0]`, and `q = 3` is the
least integer satisfying `2 ^ 2 - 1 ≤ Nat.choose q 2`. -/
theorem simon_witness_fin2 :
    let f : (Fin 2 → ZMod 2) → (Fin 2 → ZMod 2) := fun x ↦ ![x 0 + x 1, 0]
    (simonAlgorithm 2 (Fin 2 → ZMod 2)).queries f = 4 ∧
      (simonAlgorithm 2 (Fin 2 → ZMod 2)).run id = none ∧
      (simonAlgorithm 2 (Fin 2 → ZMod 2)).run f = some ![1, 1] ∧
      IsLeast { n : ℕ | 0 < n ∧ 2 ^ 2 - 1 ≤ Nat.choose n 2 } 3 := by
  intro f
  have hf : HidesSimonElement 2 f ![1, 1] := by
    intro x y; fin_cases x <;> fin_cases y <;> decide
  have hs : 2 ^ 2 ≤ Fintype.card (Fin 2 → ZMod 2) := by decide
  obtain ⟨hq, hinj, hhid, -⟩ := thm_simon_det 2 (by decide) (Fin 2 → ZMod 2) hs
  refine ⟨by rw [hq f]; decide, hinj id Function.injective_id, hhid f ![1, 1] (by decide) hf, ?_⟩
  refine ⟨⟨by decide, by decide⟩, fun n hn ↦ ?_⟩
  by_contra hlt
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;> simp_all

end Papers.arxiv_2104_14436
