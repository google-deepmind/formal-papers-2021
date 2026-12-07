module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kirill Ivanov, Rüdiger Urbanke, "On the
   efficiency of polar-like decoding for symmetric codes", arXiv:2104.06084 (v4),
   https://arxiv.org/abs/2104.06084. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_06084.PartiallySymmetricBlocks

/-!
# Algorithm 1 for Optimal Partially Symmetric Monomial Codes

This module formalizes Algorithm 1 (``) from Section IV-C ("Code construction")
of Kirill Ivanov and Rüdiger Urbanke, *"On the efficiency of polar-like decoding for symmetric
codes"*, `arXiv:2104.06084v4`:

1. **Algorithm 1 (`alg1Loop1`, `alg1Loop2`, `alg1Loop3`, `alg1MonomialSet`, `alg1Code`)**: the
   three-loop greedy removal procedure from the rate-$1$ code $\mathcal{C}_m$ removing whole
   $\tau$-shells, degree-$\hat{d}$ layers within $\tau = \hat{l}$, and individual suffix blocks
   of size $\binom{t}{\hat{l}}$.
2. **Structural specification (`alg1MonomialSet_layered_spec`)**: for every $t \le m$ and
   $k \le 2^m$, Algorithm 1 outputs a layered set `layeredSet m t l S` with
   $k \le |\text{alg1MonomialSet } m\, t\, k| < k + \binom{t}{l}$.
3. **Exact optimality at block-aligned dimensions (`alg1Code_target_deriv_eq_lb`)**: whenever
   $k = \sum_{i < l} \binom{t}{i} 2^{m-t} + q \binom{t}{l} = \sum_{i < l} \binom{t}{i} 2^{m-t} +
   j \frac{\mathrm{lcm}(l, t)}{l}$, `alg1Code m t k` has exact dimension $k$ and every target
   partial derivative attains equality in the partial-symmetry lower bound (`\eqref{eq:lb}`).

## Main declarations

* `suffixListOfWeight`, `alg1Loop1`, `alg1Loop1_zero`, `alg1Loop1_succ`, `alg1Loop2`,
  `alg1Loop2_zero`, `alg1Loop2_succ`, `alg1Loop3`, `alg1MonomialSet`, `alg1MonomialSet_def`,
  `alg1Code`, `alg1Code_def`, `isMonomialCode_alg1Code`, `alg1Loop3_noop`.
* `alg1Loop2_subset`, `alg1Loop3_subset`, `mem_alg1Loop2_perm`, `mem_alg1Loop3_perm`.
* `alg1MonomialSet_layered_spec`, `alg1Code_target_deriv_eq_lb`.

## Source correspondence

* `subcodes.tex` (compiled via `symcodes.tex`):
  Section IV-C, Algorithm 1 (``).
-/

@[expose] public section

noncomputable section

open Finset Submodule
open scoped BigOperators

namespace Papers.arxiv_2104_06084

section Algorithm1

/-- Deterministic list of all valid suffixes of weight `r` in reverse binary order. -/
def suffixListOfWeight (m t r : ℕ) : List (Fin m → ZMod 2) :=
  ((List.finRange (2 ^ m)).reverse.map (bitVecOfFinEquiv m)).filter
    fun s ↦ decide ((∀ j : Fin m, j.1 < t → s j = 0) ∧ hammingNorm s = r)

private lemma suffixListOfWeight_nodup (m t r : ℕ) : (suffixListOfWeight m t r).Nodup :=
  List.Nodup.filter _
    (List.Nodup.map (bitVecOfFinEquiv m).injective
      (List.nodup_reverse.mpr (List.nodup_finRange (2 ^ m))))

private lemma mem_suffixListOfWeight_iff {m t r : ℕ} {s : Fin m → ZMod 2} :
    s ∈ suffixListOfWeight m t r ↔ s ∈ validSuffixes m t ∧ hammingNorm s = r := by
  simp only [suffixListOfWeight, List.mem_filter, List.mem_map, List.mem_reverse,
    List.mem_finRange, true_and, decide_eq_true_eq, mem_validSuffixes_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨⟨(bitVecOfFinEquiv m).symm s, Equiv.apply_symm_apply _ _⟩, h⟩⟩

private lemma length_suffixListOfWeight {m t r : ℕ} (htm : t ≤ m) :
    (suffixListOfWeight m t r).length = Nat.choose (m - t) r := by
  rw [← List.toFinset_card_of_nodup (suffixListOfWeight_nodup m t r)]
  have heq : (suffixListOfWeight m t r).toFinset =
      (validSuffixes m t).filter fun s ↦ hammingNorm s = r := by
    ext s; simp [mem_suffixListOfWeight_iff]
  rw [heq, card_validSuffixes_weight htm]

/-- First while-loop of Algorithm 1: removes whole $\tau$-shells `lHat` descending from `t` while
`k + 2^(m-t) * C(t, lHat) ≤ k'`. -/
def alg1Loop1 (m t k : ℕ) :
    ℕ → ℕ → Finset (Fin m → ZMod 2) → ℕ × ℕ × Finset (Fin m → ZMod 2)
  | 0, k', M =>
    let step := 2 ^ (m - t) * Nat.choose t 0
    if k + step ≤ k' then (0, k' - step, M.filter fun v ↦ tauWeight m t v ≠ 0) else (0, k', M)
  | lHat + 1, k', M =>
    let step := 2 ^ (m - t) * Nat.choose t (lHat + 1)
    if k + step ≤ k' then
      alg1Loop1 m t k lHat (k' - step) (M.filter fun v ↦ tauWeight m t v ≠ lHat + 1)
    else (lHat + 1, k', M)

/-- Second while-loop of Algorithm 1: removes degree-`lHat + rHat` layers within $\tau = \hat{l}$
for `rHat` descending from `m - t` while `k + C(t, lHat) * C(m - t, rHat) ≤ k'`. -/
def alg1Loop2 (m t k lHat : ℕ) :
    ℕ → ℕ → Finset (Fin m → ZMod 2) → ℕ × ℕ × Finset (Fin m → ZMod 2)
  | 0, k', M =>
    let step := Nat.choose t lHat * Nat.choose (m - t) 0
    if k + step ≤ k' then
      (0, k' - step, M.filter fun v ↦ ¬(tauWeight m t v = lHat ∧ suffixWeight m t v = 0))
    else (0, k', M)
  | rHat + 1, k', M =>
    let step := Nat.choose t lHat * Nat.choose (m - t) (rHat + 1)
    if k + step ≤ k' then
      alg1Loop2 m t k lHat rHat (k' - step)
        (M.filter fun v ↦ ¬(tauWeight m t v = lHat ∧ suffixWeight m t v = rHat + 1))
    else (rHat + 1, k', M)

/-- Third while-loop of Algorithm 1: removes individual `suffixBlock m t lHat s` blocks of size
`C(t, lHat)` along `rem` while `k + C(t, lHat) ≤ k'`. -/
def alg1Loop3 (m t k lHat : ℕ) :
    List (Fin m → ZMod 2) → ℕ → Finset (Fin m → ZMod 2) → ℕ × Finset (Fin m → ZMod 2)
  | [], k', M => (k', M)
  | s :: rest, k', M =>
    let step := Nat.choose t lHat
    if k + step ≤ k' then
      alg1Loop3 m t k lHat rest (k' - step) (M \ suffixBlock m t lHat s)
    else (k', M)

/-- Monomial generating set produced by Algorithm 1 for length `2 ^ m`, symmetry parameter `t`,
and target dimension `k`. -/
def alg1MonomialSet (m t k : ℕ) : Finset (Fin m → ZMod 2) :=
  let (lHat, k1, M1) := alg1Loop1 m t k t (2 ^ m) Finset.univ
  let (rHat, k2, M2) := alg1Loop2 m t k lHat (m - t) k1 M1
  (alg1Loop3 m t k lHat (suffixListOfWeight m t rHat) k2 M2).2

/-- Definitional formula for `alg1MonomialSet`. -/
theorem alg1MonomialSet_def (m t k : ℕ) :
    alg1MonomialSet m t k =
      let (lHat, k1, M1) := alg1Loop1 m t k t (2 ^ m) Finset.univ
      let (rHat, k2, M2) := alg1Loop2 m t k lHat (m - t) k1 M1
      (alg1Loop3 m t k lHat (suffixListOfWeight m t rHat) k2 M2).2 :=
  rfl

/-- Partially symmetric monomial code constructed by Algorithm 1. -/
def alg1Code (m t k : ℕ) : TauCeti.LinearCode (ZMod 2) (Fin m → ZMod 2) :=
  monomialCode (alg1MonomialSet m t k)

/-- Definitional formula for `alg1Code`. -/
theorem alg1Code_def (m t k : ℕ) :
    alg1Code m t k = monomialCode (alg1MonomialSet m t k) :=
  rfl

/-- Every code produced by Algorithm 1 is a monomial code. -/
@[simp]
theorem isMonomialCode_alg1Code (m t k : ℕ) : IsMonomialCode (alg1Code m t k) :=
  isMonomialCode_monomialCode _

/-- When `k + t.choose lHat > M.card`, the third loop leaves `M` unchanged. -/
theorem alg1Loop3_noop {m t k lHat : ℕ} {M : Finset (Fin m → ZMod 2)}
    (hstep : ¬(k + Nat.choose t lHat ≤ M.card)) :
    ∀ rem : List (Fin m → ZMod 2), (alg1Loop3 m t k lHat rem M.card M).2 = M := by
  intro rem
  cases rem with
  | nil => rfl
  | cons s rest => simp [alg1Loop3, hstep]

/-- Base-case unfolding lemma for `alg1Loop1`. -/
theorem alg1Loop1_zero (m t k k' : ℕ) (M : Finset (Fin m → ZMod 2)) :
    alg1Loop1 m t k 0 k' M =
      let step := 2 ^ (m - t) * Nat.choose t 0
      if k + step ≤ k' then (0, k' - step, M.filter fun v ↦ tauWeight m t v ≠ 0) else (0, k', M) :=
  rfl

/-- Step unfolding lemma for `alg1Loop1`. -/
theorem alg1Loop1_succ (m t k lHat k' : ℕ) (M : Finset (Fin m → ZMod 2)) :
    alg1Loop1 m t k (lHat + 1) k' M =
      let step := 2 ^ (m - t) * Nat.choose t (lHat + 1)
      if k + step ≤ k' then
        alg1Loop1 m t k lHat (k' - step) (M.filter fun v ↦ tauWeight m t v ≠ lHat + 1)
      else (lHat + 1, k', M) :=
  rfl

/-- Base-case unfolding lemma for `alg1Loop2`. -/
theorem alg1Loop2_zero (m t k lHat k' : ℕ) (M : Finset (Fin m → ZMod 2)) :
    alg1Loop2 m t k lHat 0 k' M =
      let step := Nat.choose t lHat * Nat.choose (m - t) 0
      if k + step ≤ k' then
        (0, k' - step, M.filter fun v ↦ ¬(tauWeight m t v = lHat ∧ suffixWeight m t v = 0))
      else (0, k', M) :=
  rfl

/-- Step unfolding lemma for `alg1Loop2`. -/
theorem alg1Loop2_succ (m t k lHat rHat k' : ℕ) (M : Finset (Fin m → ZMod 2)) :
    alg1Loop2 m t k lHat (rHat + 1) k' M =
      let step := Nat.choose t lHat * Nat.choose (m - t) (rHat + 1)
      if k + step ≤ k' then
        alg1Loop2 m t k lHat rHat (k' - step)
          (M.filter fun v ↦ ¬(tauWeight m t v = lHat ∧ suffixWeight m t v = rHat + 1))
      else (rHat + 1, k', M) :=
  rfl

/-- `alg1Loop2` only removes elements from its input monomial set `M`. -/
theorem alg1Loop2_subset (m t k lHat : ℕ) :
    ∀ (d k' : ℕ) (M : Finset (Fin m → ZMod 2)), (alg1Loop2 m t k lHat d k' M).2.2 ⊆ M := by
  intro d
  induction d with
  | zero =>
    intro k' M; dsimp only [alg1Loop2]; split_ifs
    · exact Finset.filter_subset _ M
    · exact Finset.Subset.refl M
  | succ d ih =>
    intro k' M; dsimp only [alg1Loop2]; split_ifs
    · exact (ih _ _).trans (Finset.filter_subset _ M)
    · exact Finset.Subset.refl M

/-- `alg1Loop3` only removes elements from its input monomial set `M`. -/
theorem alg1Loop3_subset (m t k lHat : ℕ) :
    ∀ (rem : List (Fin m → ZMod 2)) (k' : ℕ) (M : Finset (Fin m → ZMod 2)),
      (alg1Loop3 m t k lHat rem k' M).2 ⊆ M := by
  intro rem
  induction rem with
  | nil => intro _ M; exact Finset.Subset.refl M
  | cons s rest ih =>
    intro k' M; dsimp only [alg1Loop3]; split_ifs
    · exact (ih _ _).trans Finset.sdiff_subset
    · exact Finset.Subset.refl M

/-- `alg1Loop2` preserves invariance under coordinate permutations preserving `{j | j < t}`. -/
theorem mem_alg1Loop2_perm {m t k lHat : ℕ} (σ : Equiv.Perm (Fin m))
    (hσ : ∀ j : Fin m, j.1 < t ↔ (σ j).1 < t) :
    ∀ (d k' : ℕ) (M : Finset (Fin m → ZMod 2)),
      (∀ v, v ∈ M ↔ (v ∘ σ) ∈ M) →
      ∀ v, v ∈ (alg1Loop2 m t k lHat d k' M).2.2 ↔
        (v ∘ σ) ∈ (alg1Loop2 m t k lHat d k' M).2.2 := by
  intro d
  induction d with
  | zero =>
    intro k' M hM v; dsimp only [alg1Loop2]; split_ifs
    · simp only [Finset.mem_filter, hM v, tauWeight_comp_perm σ hσ v, suffixWeight_comp_perm σ hσ v]
    · exact hM v
  | succ d ih =>
    intro k' M hM v; dsimp only [alg1Loop2]; split_ifs
    · exact ih _ _ (fun w ↦ by
        simp only [Finset.mem_filter, hM w, tauWeight_comp_perm σ hσ w,
          suffixWeight_comp_perm σ hσ w]) v
    · exact hM v

/-- `alg1Loop3` preserves invariance under coordinate permutations fixing suffix coordinates
`j ≥ t`. -/
theorem mem_alg1Loop3_perm {m t k lHat : ℕ} (σ : Equiv.Perm (Fin m))
    (hσ : ∀ j : Fin m, j.1 < t ↔ (σ j).1 < t) (hfix : ∀ j : Fin m, t ≤ j.1 → σ j = j) :
    ∀ (rem : List (Fin m → ZMod 2)) (k' : ℕ) (M : Finset (Fin m → ZMod 2)),
      (∀ v, v ∈ M ↔ (v ∘ σ) ∈ M) →
      ∀ v, v ∈ (alg1Loop3 m t k lHat rem k' M).2 ↔
        (v ∘ σ) ∈ (alg1Loop3 m t k lHat rem k' M).2 := by
  have hmask : ∀ v : Fin m → ZMod 2, suffixMask m t (v ∘ σ) = suffixMask m t v := fun v ↦ by
    ext j; by_cases hj : t ≤ j.1
    · simp [suffixMask_apply, hj, hfix j hj]
    · simp [suffixMask_apply, hj]
  intro rem
  induction rem with
  | nil => intro _ _ hM v; exact hM v
  | cons s rest ih =>
    intro k' M hM v; dsimp only [alg1Loop3]; split_ifs
    · exact ih _ _ (fun w ↦ by
        simp only [Finset.mem_sdiff, hM w, mem_suffixBlock_iff, tauWeight_comp_perm σ hσ w,
          hmask w]) v
    · exact hM v

private lemma alg1Loop1_inv {m t k : ℕ} (htm : t ≤ m) :
    ∀ (l : ℕ), l ≤ t →
      let k' := ∑ i ∈ Finset.range (l + 1), Nat.choose t i * 2 ^ (m - t)
      let M := layeredSet m t l (validSuffixes m t)
      k ≤ k' →
      let res := alg1Loop1 m t k l k' M
      res.1 ≤ t ∧ k ≤ res.2.1 ∧
        ((res.2.1 = 0 ∧ res.2.2 = ∅ ∧ res.1 = 0) ∨
          (res.2.2 = layeredSet m t res.1 (validSuffixes m t) ∧
            res.2.1 = (layeredSet m t res.1 (validSuffixes m t)).card ∧
            res.2.1 < k + 2 ^ (m - t) * Nat.choose t res.1)) := by
  intro l
  induction l with
  | zero =>
    intro h0 k' M hk
    have hcardM : M.card = k' := by
      dsimp only [M, k']
      rw [card_layeredSet htm (Finset.Subset.refl _), card_validSuffixes htm]
      simp [mul_comm]
    dsimp only [alg1Loop1]
    split_ifs with hcond
    · dsimp only
      refine ⟨Nat.zero_le t, by omega, Or.inl ⟨?_, ?_, rfl⟩⟩
      · dsimp only [k'] at hcond ⊢; simp at hcond ⊢
      · ext v; simp only [M, layeredSet_validSuffixes_eq_le, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.notMem_empty, iff_false]
        omega
    · dsimp only
      exact ⟨Nat.zero_le t, hk, Or.inr ⟨rfl, hcardM.symm, by omega⟩⟩
  | succ l ih =>
    intro hl k' M hk
    have hcardM : M.card = k' := by
      dsimp only [M, k']
      rw [card_layeredSet htm (Finset.Subset.refl _), card_validSuffixes htm]
      conv_rhs => rw [Finset.sum_range_succ]
      rw [mul_comm (2 ^ (m - t))]
    have hstep_sub : k' - 2 ^ (m - t) * Nat.choose t (l + 1) =
        ∑ i ∈ Finset.range (l + 1), Nat.choose t i * 2 ^ (m - t) := by
      dsimp only [k']; rw [Finset.sum_range_succ, mul_comm (2 ^ (m - t))]; omega
    have hfiltM : (M.filter fun v ↦ tauWeight m t v ≠ l + 1) =
        layeredSet m t l (validSuffixes m t) := by
      ext v
      simp only [M, layeredSet_validSuffixes_eq_le, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    dsimp only [alg1Loop1]
    split_ifs with hcond
    · rw [hstep_sub, hfiltM]
      exact ih (by omega) (by omega)
    · dsimp only
      exact ⟨hl, hk, Or.inr ⟨rfl, hcardM.symm, by omega⟩⟩

private lemma alg1Loop2_inv {m t k lHat : ℕ} (htm : t ≤ m) :
    ∀ (r : ℕ), r ≤ m - t →
      let S := (validSuffixes m t).filter fun s ↦ hammingNorm s ≤ r
      let M := layeredSet m t lHat S
      k ≤ M.card →
      M.card < k + 2 ^ (m - t) * Nat.choose t lHat →
      let res := alg1Loop2 m t k lHat r M.card M
      let S_res := (validSuffixes m t).filter fun s ↦ hammingNorm s ≤ res.1
      res.1 ≤ m - t ∧ k ≤ res.2.1 ∧
        ((res.2.1 = (layeredSet m t lHat ∅).card ∧ res.2.2 = layeredSet m t lHat ∅ ∧ res.1 = 0) ∨
          (res.2.2 = layeredSet m t lHat S_res ∧ res.2.1 = res.2.2.card ∧
            res.2.1 < k + Nat.choose t lHat * Nat.choose (m - t) res.1)) := by
  intro r
  induction r with
  | zero =>
    intro hr S M hk hlt
    have hSsub : S ⊆ validSuffixes m t := Finset.filter_subset _ _
    have hS0 : S = (validSuffixes m t).filter fun s ↦ hammingNorm s = 0 := by
      ext s; simp only [S, Finset.mem_filter, Nat.le_zero]
    have hScard : S.card = Nat.choose (m - t) 0 := by
      rw [hS0, card_validSuffixes_weight htm]
    have hfiltM :
        (M.filter fun v ↦ ¬(tauWeight m t v = lHat ∧ suffixWeight m t v = 0)) =
          layeredSet m t lHat ∅ := by
      ext v
      simp only [M, layeredSet_def, Finset.mem_filter, Finset.mem_union, Finset.mem_univ,
        true_and, Finset.mem_biUnion, mem_suffixBlock_iff, Finset.notMem_empty, false_and,
        exists_false, or_false]
      constructor
      · rintro ⟨hlt_or | ⟨s, hsS, htau, hmask⟩, hnot⟩
        · exact hlt_or
        · exfalso; apply hnot
          have h0 : hammingNorm s = 0 := Nat.le_zero.mp (Finset.mem_filter.mp hsS).2
          rw [← hmask, hammingNorm_suffixMask] at h0
          exact ⟨htau, h0⟩
      · intro hlt'; exact ⟨Or.inl hlt', fun h ↦ by omega⟩
    dsimp only [alg1Loop2]
    split_ifs with hcond
    · dsimp only
      refine ⟨Nat.zero_le _, by omega, Or.inl ⟨?_, hfiltM, rfl⟩⟩
      rw [card_layeredSet htm hSsub, card_layeredSet htm (Finset.empty_subset _), hScard]
      simp [mul_comm]
    · dsimp only
      exact ⟨hr, hk, Or.inr ⟨rfl, rfl, by omega⟩⟩
  | succ r ih =>
    intro hr S M hk hlt
    have hSsub : S ⊆ validSuffixes m t := Finset.filter_subset _ _
    let S' : Finset (Fin m → ZMod 2) := (validSuffixes m t).filter fun s ↦ hammingNorm s ≤ r
    have hS'sub : S' ⊆ validSuffixes m t := Finset.filter_subset _ _
    have hS_split : S = S' ∪ ((validSuffixes m t).filter fun s ↦ hammingNorm s = r + 1) := by
      ext s
      simp only [S, S', Finset.mem_union, Finset.mem_filter]
      have hle_iff : hammingNorm s ≤ r + 1 ↔ hammingNorm s ≤ r ∨ hammingNorm s = r + 1 := by omega
      tauto
    have hS_disj : Disjoint S' ((validSuffixes m t).filter fun s ↦ hammingNorm s = r + 1) :=
      Finset.disjoint_left.mpr fun s h1 h2 ↦ by
        have := (Finset.mem_filter.mp h1).2
        have := (Finset.mem_filter.mp h2).2
        omega
    have hScard : S.card = S'.card + Nat.choose (m - t) (r + 1) := by
      rw [hS_split, Finset.card_union_of_disjoint hS_disj, card_validSuffixes_weight htm]
    have hcard_sub :
        M.card - Nat.choose t lHat * Nat.choose (m - t) (r + 1) =
          (layeredSet m t lHat S').card := by
      rw [card_layeredSet htm hSsub, card_layeredSet htm hS'sub, hScard, add_mul,
        mul_comm (Nat.choose t lHat)]
      omega
    have hfiltM :
        (M.filter fun v ↦ ¬(tauWeight m t v = lHat ∧ suffixWeight m t v = r + 1)) =
          layeredSet m t lHat S' := by
      ext v
      simp only [M, layeredSet_def, Finset.mem_filter, Finset.mem_union, Finset.mem_univ,
        true_and, Finset.mem_biUnion, mem_suffixBlock_iff]
      constructor
      · rintro ⟨hlt_or | ⟨s, hsS, htau, hmask⟩, hnot⟩
        · exact Or.inl hlt_or
        · refine Or.inr ⟨s, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hsS).1, ?_⟩, htau, hmask⟩
          have hle := (Finset.mem_filter.mp hsS).2
          have hne : suffixWeight m t v ≠ r + 1 := fun h ↦ hnot ⟨htau, h⟩
          rw [← hmask, hammingNorm_suffixMask] at hle ⊢
          omega
      · rintro (hlt_or | ⟨s, hsS', htau, hmask⟩)
        · exact ⟨Or.inl hlt_or, fun h ↦ by omega⟩
        · refine ⟨Or.inr ⟨s, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hsS').1,
            Nat.le_succ_of_le (Finset.mem_filter.mp hsS').2⟩, htau, hmask⟩, fun h ↦ ?_⟩
          have hle := (Finset.mem_filter.mp hsS').2
          rw [← hmask, hammingNorm_suffixMask] at hle
          omega
    dsimp only [alg1Loop2]
    split_ifs with hcond
    · rw [hcard_sub, hfiltM]
      have hcard_sub' :
          M.card - Nat.choose t lHat * Nat.choose (m - t) (r + 1) =
            (layeredSet m t lHat ((validSuffixes m t).filter fun s ↦ hammingNorm s ≤ r)).card :=
        hcard_sub
      exact ih (by omega) (by omega) (by omega)
    · dsimp only
      exact ⟨hr, hk, Or.inr ⟨rfl, rfl, by omega⟩⟩

private lemma alg1Loop3_inv {m t k lHat : ℕ} (htm : t ≤ m) :
    ∀ (rem : List (Fin m → ZMod 2)) (S : Finset (Fin m → ZMod 2)),
      rem.Nodup → S ⊆ validSuffixes m t →
      (∀ s ∈ rem, s ∈ S) →
      let M := layeredSet m t lHat S
      k ≤ M.card →
      M.card < k + Nat.choose t lHat * rem.length →
      ∃ S' ⊆ S,
        (alg1Loop3 m t k lHat rem M.card M).2 = layeredSet m t lHat S' ∧
        (alg1Loop3 m t k lHat rem M.card M).1 = (layeredSet m t lHat S').card ∧
        k ≤ (layeredSet m t lHat S').card ∧
        (layeredSet m t lHat S').card < k + Nat.choose t lHat := by
  intro rem
  induction rem with
  | nil =>
    intro S _ _ _ M hk hlt
    simp at hlt; omega
  | cons s rest ih =>
    intro S hnodup hSsub hmem M hk hlt
    have hsS : s ∈ S := hmem s (List.mem_cons_self ..)
    have hrest_nodup : rest.Nodup := (List.nodup_cons.mp hnodup).2
    have hs_not_rest : s ∉ rest := (List.nodup_cons.mp hnodup).1
    have hS'sub : S.erase s ⊆ validSuffixes m t := (Finset.erase_subset s S).trans hSsub
    have hrest_mem : ∀ u ∈ rest, u ∈ S.erase s := fun u hu ↦
      Finset.mem_erase.mpr ⟨fun h ↦ hs_not_rest (h ▸ hu), hmem u (List.mem_cons_of_mem s hu)⟩
    have hsdiff : M \ suffixBlock m t lHat s = layeredSet m t lHat (S.erase s) := by
      ext v
      simp only [M, layeredSet_def, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_erase, mem_suffixBlock_iff]
      constructor
      · rintro ⟨hlt_or | ⟨u, huS, htau, hmask⟩, hnot⟩
        · exact Or.inl hlt_or
        · refine Or.inr ⟨u, ⟨fun h ↦ hnot ⟨htau, h ▸ hmask⟩, huS⟩, htau, hmask⟩
      · rintro (hlt_or | ⟨u, ⟨hne, huS⟩, htau, hmask⟩)
        · exact ⟨Or.inl hlt_or, fun h ↦ by omega⟩
        · exact ⟨Or.inr ⟨u, huS, htau, hmask⟩, fun h ↦ hne (hmask.symm.trans h.2)⟩
    have hcard_sub : M.card - Nat.choose t lHat = (layeredSet m t lHat (S.erase s)).card := by
      rw [card_layeredSet htm hSsub, card_layeredSet htm hS'sub,
        ← Finset.card_erase_add_one hsS, add_mul, one_mul]
      omega
    dsimp only [alg1Loop3]
    split_ifs with hcond
    · rw [hcard_sub, hsdiff]
      have hlt' : (layeredSet m t lHat (S.erase s)).card <
          k + Nat.choose t lHat * rest.length := by
        rw [List.length_cons, Nat.mul_succ] at hlt
        omega
      obtain ⟨S', hS'er, h2, h1, hlo, hhi⟩ := ih (S.erase s) hrest_nodup hS'sub hrest_mem
        (by omega) hlt'
      exact ⟨S', hS'er.trans (Finset.erase_subset s S), h2, h1, hlo, hhi⟩
    · dsimp only [M] at hcond ⊢
      exact ⟨S, Finset.Subset.refl S, rfl, rfl, hk, by omega⟩

/-- **Structural specification of Algorithm 1**: for `t ≤ m` and `k ≤ 2 ^ m`, the set
`alg1MonomialSet m t k` has the exact form `layeredSet m t l S` for some `l ≤ t` and
`S ⊆ validSuffixes m t`, with
`∑ i < l, C(t, i) * 2^(m - t) ≤ k ≤ (alg1MonomialSet m t k).card < k + t.choose l`. -/
theorem alg1MonomialSet_layered_spec {m t k : ℕ} (htm : t ≤ m) (hk : k ≤ 2 ^ m) :
    ∃ (l : ℕ) (S : Finset (Fin m → ZMod 2)),
      l ≤ t ∧ S ⊆ validSuffixes m t ∧
      alg1MonomialSet m t k = layeredSet m t l S ∧
      (∑ i ∈ Finset.range l, Nat.choose t i * 2 ^ (m - t)) ≤ k ∧
      k ≤ (alg1MonomialSet m t k).card ∧
      (alg1MonomialSet m t k).card < k + Nat.choose t l := by
  have hk_sum : ∑ i ∈ Finset.range (t + 1), Nat.choose t i * 2 ^ (m - t) = 2 ^ m := by
    rw [← Finset.sum_mul, Nat.sum_range_choose, ← pow_add, Nat.add_sub_cancel' htm]
  have huniv : layeredSet m t t (validSuffixes m t) = Finset.univ := by
    rw [layeredSet_validSuffixes_eq_le]
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rw [tauWeight_eq_subsetWeight, subsetWeight_def]
    exact (Finset.card_filter_le _ _).trans_eq (card_prefix_finset htm)
  have h1 := alg1Loop1_inv htm t (le_refl t) (hk_sum.symm ▸ hk)
  rw [hk_sum, huniv] at h1
  set r1 := alg1Loop1 m t k t (2 ^ m) Finset.univ with hr1
  rcases h1 with ⟨hl1, hk1, ⟨hk10, hM1empty, hl10⟩ | ⟨hM1, hcard1, hlt1⟩⟩
  · have hk0 : k = 0 := by omega
    subst hk0
    have hres : alg1MonomialSet m t 0 = ∅ := by
      rw [alg1MonomialSet_def, ← hr1]
      dsimp only
      rw [hk10, hM1empty, hl10]
      have h2 : alg1Loop2 m t 0 0 (m - t) 0 ∅ = (m - t, 0, ∅) := by
        cases hmt : m - t with
        | zero => simp [alg1Loop2]
        | succ d =>
          simp only [alg1Loop2, Nat.choose_zero_right, one_mul, zero_add]
          rw [hmt, Nat.choose_self]
          simp
      rw [h2]
      have hstep : ¬(0 + Nat.choose t 0 ≤ (∅ : Finset (Fin m → ZMod 2)).card) := by simp
      exact alg1Loop3_noop hstep _
    refine ⟨0, ∅, Nat.zero_le t, Finset.empty_subset _, ?_, by simp, by simp [hres], by simp [hres]⟩
    rw [hres, layeredSet_def]; simp
  · have hshell_lt_k : ∑ i ∈ Finset.range r1.1, Nat.choose t i * 2 ^ (m - t) < k := by
      have hcard_r1 : r1.2.1 =
          (∑ i ∈ Finset.range r1.1, Nat.choose t i * 2 ^ (m - t)) +
            2 ^ (m - t) * Nat.choose t r1.1 := by
        rw [hcard1, card_layeredSet htm (Finset.Subset.refl _), card_validSuffixes htm]
      omega
    have h2 := alg1Loop2_inv (k := k) (lHat := r1.1) htm (m - t) (le_refl (m - t))
    have hSfull : ((validSuffixes m t).filter fun s ↦ hammingNorm s ≤ m - t) =
        validSuffixes m t := by
      ext s; simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hsV
      rw [← card_suffix_finset htm]
      refine Finset.card_le_card fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
      by_contra hlt
      exact (Finset.mem_filter.mp hj).2 (mem_validSuffixes_iff.mp hsV j (not_le.mp hlt))
    dsimp only at h2
    rw [hSfull, ← hcard1, ← hM1] at h2
    specialize h2 hk1 hlt1
    set r2 := alg1Loop2 m t k r1.1 (m - t) r1.2.1 r1.2.2 with hr2
    rcases h2 with ⟨_, hk2, ⟨hcard2, _, _⟩ | ⟨hM2, hcard2, hlt2⟩⟩
    · exfalso
      rw [hcard2, card_layeredSet htm (Finset.empty_subset _)] at hk2
      simp at hk2
      omega
    · let S2 := (validSuffixes m t).filter fun s ↦ hammingNorm s ≤ r2.1
      have h3 := alg1Loop3_inv (m := m) (t := t) (k := k) (lHat := r1.1) htm
        (suffixListOfWeight m t r2.1) S2 (suffixListOfWeight_nodup m t r2.1)
        (Finset.filter_subset _ _)
        (fun s hs ↦ by
          rcases mem_suffixListOfWeight_iff.mp hs with ⟨hsV, hsr⟩
          exact Finset.mem_filter.mpr ⟨hsV, hsr.le⟩)
        (by rw [← hM2, ← hcard2]; exact hk2)
        (by rw [← hM2, ← hcard2, length_suffixListOfWeight htm]; exact hlt2)
      obtain ⟨S', hS'sub, hM3, _, hlo3, hhi3⟩ := h3
      refine ⟨r1.1, S', hl1, hS'sub.trans (Finset.filter_subset _ _), ?_, hshell_lt_k.le, ?_, ?_⟩
      · rw [alg1MonomialSet_def, ← hr1]; dsimp only; rw [← hr2]
        rw [hcard2, hM2]; exact hM3
      · rw [alg1MonomialSet_def, ← hr1]; dsimp only; rw [← hr2]
        rw [hcard2, hM2, hM3]; exact hlo3
      · rw [alg1MonomialSet_def, ← hr1]; dsimp only; rw [← hr2]
        rw [hcard2, hM2, hM3]; exact hhi3

/-- **Exact optimality of Algorithm 1 at block-aligned dimensions**: when `1 ≤ t ≤ m`, `l ≤ t`,
`q < 2 ^ (m - t)`, and `k = ∑_{i < l} C(t, i) 2^(m-t) + q * C(t, l) = ∑_{i < l} C(t, i) 2^(m-t) +
j * (lcm l t / l)`, `alg1Code m t k` has exact dimension `k` and every target derivative
(`i.1 < t`) achieves equality in the partial-symmetry lower bound. -/
theorem alg1Code_target_deriv_eq_lb {m t l q j k : ℕ} (ht1 : 1 ≤ t) (htm : t ≤ m) (hlt : l ≤ t)
    (hq : q < 2 ^ (m - t))
    (hk_q : k = (∑ i ∈ Finset.range l, Nat.choose t i * 2 ^ (m - t)) + q * Nat.choose t l)
    (hjq : q * Nat.choose t l = j * (Nat.lcm l t / l)) :
    Module.finrank (ZMod 2) (alg1Code m t k) = k ∧
    ∀ i : Fin m, i.1 < t →
      Module.finrank (ZMod 2) (partialDerivCode i (alg1Code m t k)) =
        (∑ r ∈ Finset.range (l - 1), Nat.choose (t - 1) r * 2 ^ (m - t)) +
          j * (Nat.lcm l t / t) := by
  have hk_lt_succ : k < ∑ i ∈ Finset.range (l + 1), Nat.choose t i * 2 ^ (m - t) := by
    rw [Finset.sum_range_succ, hk_q]
    have hpos : 0 < Nat.choose t l := Nat.choose_pos hlt
    have hmul : q * Nat.choose t l < Nat.choose t l * 2 ^ (m - t) := by
      rw [mul_comm]; exact Nat.mul_lt_mul_of_pos_left hq hpos
    omega
  have hk_le : k ≤ 2 ^ m := by
    calc k ≤ ∑ i ∈ Finset.range (l + 1), Nat.choose t i * 2 ^ (m - t) := hk_lt_succ.le
      _ ≤ ∑ i ∈ Finset.range (t + 1), Nat.choose t i * 2 ^ (m - t) :=
          Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      _ = 2 ^ m := by
          rw [← Finset.sum_mul, Nat.sum_range_choose, ← pow_add, Nat.add_sub_cancel' htm]
  obtain ⟨l', S, hl't, hSsub, hM, hshell_le, hlo, hhi⟩ := alg1MonomialSet_layered_spec htm hk_le
  have hS_le : S.card ≤ 2 ^ (m - t) :=
    (Finset.card_le_card hSsub).trans_eq (card_validSuffixes htm)
  have hcardM : (alg1MonomialSet m t k).card =
      (∑ i ∈ Finset.range l', Nat.choose t i * 2 ^ (m - t)) + S.card * Nat.choose t l' := by
    rw [hM, card_layeredSet htm hSsub]
  have hnorm : ∃ S' ⊆ validSuffixes m t,
      alg1MonomialSet m t k = layeredSet m t l S' ∧ S'.card = q := by
    rcases lt_trichotomy l' l with hlt' | heq_l | hgt'
    · have hle_sum :
          (∑ i ∈ Finset.range l', Nat.choose t i * 2 ^ (m - t)) + S.card * Nat.choose t l' ≤
            ∑ i ∈ Finset.range l, Nat.choose t i * 2 ^ (m - t) := by
        calc (∑ i ∈ Finset.range l', Nat.choose t i * 2 ^ (m - t)) + S.card * Nat.choose t l'
            ≤ (∑ i ∈ Finset.range l', Nat.choose t i * 2 ^ (m - t)) +
                2 ^ (m - t) * Nat.choose t l' := by gcongr
          _ = ∑ i ∈ Finset.range (l' + 1), Nat.choose t i * 2 ^ (m - t) := by
              rw [Finset.sum_range_succ, mul_comm (2 ^ (m - t))]
          _ ≤ ∑ i ∈ Finset.range l, Nat.choose t i * 2 ^ (m - t) :=
              Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      have hq0 : q = 0 := by
        have hpos : 0 < Nat.choose t l := Nat.choose_pos hlt
        nlinarith
      have hSfull : S = validSuffixes m t := Finset.eq_of_subset_of_card_le hSsub (by
        rw [card_validSuffixes htm]
        have hsum_le :
            ∑ i ∈ Finset.range (l' + 1), Nat.choose t i * 2 ^ (m - t) ≤
              ∑ i ∈ Finset.range l, Nat.choose t i * 2 ^ (m - t) :=
          Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
        have hpos' : 0 < Nat.choose t l' := Nat.choose_pos hl't
        rw [Finset.sum_range_succ, mul_comm (Nat.choose t l')] at hsum_le
        nlinarith)
      have hl'succ : l' + 1 = l := by
        by_contra hne
        have hle2 : l' + 2 ≤ l := by omega
        have hpos2 : 0 < Nat.choose t (l' + 1) * 2 ^ (m - t) :=
          Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.two_pow_pos _)
        have hstrict :
            ∑ i ∈ Finset.range (l' + 1), Nat.choose t i * 2 ^ (m - t) <
              ∑ i ∈ Finset.range l, Nat.choose t i * 2 ^ (m - t) := by
          calc ∑ i ∈ Finset.range (l' + 1), Nat.choose t i * 2 ^ (m - t)
              < ∑ i ∈ Finset.range (l' + 2), Nat.choose t i * 2 ^ (m - t) := by
                conv_rhs => rw [Finset.sum_range_succ]
                omega
            _ ≤ ∑ i ∈ Finset.range l, Nat.choose t i * 2 ^ (m - t) :=
                Finset.sum_le_sum_of_subset (Finset.range_mono hle2)
        have heq_l' : (alg1MonomialSet m t k).card =
            ∑ i ∈ Finset.range (l' + 1), Nat.choose t i * 2 ^ (m - t) := by
          rw [hcardM, hSfull, card_validSuffixes htm, Finset.sum_range_succ,
            mul_comm (2 ^ (m - t))]
        omega
      refine ⟨∅, Finset.empty_subset _, ?_, by simp [hq0]⟩
      rw [hM, hSfull, layeredSet_validSuffixes_eq_le, layeredSet_def, Finset.biUnion_empty,
        Finset.union_empty]
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · subst heq_l
      refine ⟨S, hSsub, hM, ?_⟩
      have hpos : 0 < Nat.choose t l' := Nat.choose_pos hlt
      have h1 : q * Nat.choose t l' ≤ S.card * Nat.choose t l' := by omega
      have h2 : S.card * Nat.choose t l' < (q + 1) * Nat.choose t l' := by
        rw [add_mul, one_mul]; omega
      have hle1 : q ≤ S.card := Nat.le_of_mul_le_mul_right h1 hpos
      have hlt2 : S.card < q + 1 := Nat.lt_of_mul_lt_mul_right h2
      omega
    · exfalso
      have hge :
          ∑ i ∈ Finset.range (l + 1), Nat.choose t i * 2 ^ (m - t) ≤
            ∑ i ∈ Finset.range l', Nat.choose t i * 2 ^ (m - t) :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      omega
  obtain ⟨S', hS'sub, hM', hS'card⟩ := hnorm
  have hdim : Module.finrank (ZMod 2) (alg1Code m t k) = k := by
    rw [alg1Code_def, hM', finrank_monomialCode, card_layeredSet htm hS'sub, hS'card, hk_q]
  refine ⟨hdim, fun i hi ↦ ?_⟩
  rw [alg1Code_def, hM', finrank_partialDerivCode_layeredSet_target htm hS'sub hi, hS'card]
  congr 1
  cases l with
  | zero => simp
  | succ l' =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have habs : (l' + 1) * Nat.choose t (l' + 1) = t * Nat.choose (t - 1) l' := by
      have ht_eq : t = (t - 1) + 1 := (Nat.sub_add_cancel ht1).symm
      conv_lhs => rw [ht_eq, mul_comm, ← Nat.add_one_mul_choose_eq (t - 1) l']
      rw [← ht_eq, mul_comm]
    have hmul : t * (q * Nat.choose (t - 1) l') = t * (j * (Nat.lcm (l' + 1) t / t)) := by
      calc t * (q * Nat.choose (t - 1) l')
          = q * (t * Nat.choose (t - 1) l') := by ring
        _ = q * ((l' + 1) * Nat.choose t (l' + 1)) := by rw [← habs]
        _ = (l' + 1) * (q * Nat.choose t (l' + 1)) := by ring
        _ = (l' + 1) * (j * (Nat.lcm (l' + 1) t / (l' + 1))) := by rw [hjq]
        _ = j * ((l' + 1) * (Nat.lcm (l' + 1) t / (l' + 1))) := by ring
        _ = j * Nat.lcm (l' + 1) t := by rw [Nat.mul_div_cancel' (Nat.dvd_lcm_left _ _)]
        _ = j * (t * (Nat.lcm (l' + 1) t / t)) := by
            rw [Nat.mul_div_cancel' (Nat.dvd_lcm_right _ _)]
        _ = t * (j * (Nat.lcm (l' + 1) t / t)) := by ring
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < t) hmul

end Algorithm1

end Papers.arxiv_2104_06084
