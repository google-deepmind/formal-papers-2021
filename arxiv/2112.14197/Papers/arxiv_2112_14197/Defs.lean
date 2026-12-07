module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Dudek, Jarosław Grytczuk, Andrzej
   Ruciński, "Long twins in random words", arXiv:2112.14197, https://arxiv.org/abs/2112.14197.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Find
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Module
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Foundations for Twins in Finite and Random Words

Foundational definitions and elementary properties for Dudek–Grytczuk–Ruciński, *Long twins in
random words* (`arXiv:2112.14197v3`), covering:

1. **Deterministic $r$-twins and extremal functions**:
   `IsRTwinFamily`, `HasRTwins`, `maxTwinLen` ($t^{(r)}(w)$ and $t(w) = t^{(2)}(w)$), and
   `minMaxTwinLen` ($t^{(r)}(n, k)$), with concatenation superadditivity, alphabet relabeling
   invariance, the trivial bound $t^{(r)}(n, k) \ge \lfloor n / (rk) \rfloor$, and the explicit
   length-27 ternary word witnessing $3$-twins of length $5$ and its $4$-letter extension.
2. **Random word models ($W(n; p_1, \dots, p_k)$, $W_k(n)$, $W(n; M_1, \dots, M_k)$)**:
   `binomialWordPMF` and `binomialWordMeasure`, `uniformWordMeasure`,
   `fixedCountWords` and `fixedCountWordMeasure`.
3. **Conditioning and two-round generation equivalences**:
   exact equivalence between `uniformWordMeasure` conditioned on fixed letter counts and
   `fixedCountWordMeasure`, and the two-round generation equivalence for
   `fixedCountWordMeasure` with $k + 1$ letters (Phase 1 choosing the positions of letters
   $0, \dots, k-1$, Phase 2 placing the $(k+1)$-st letter independently among the remaining
   gaps).

## Main declarations

- `IsRTwinFamily`, `HasRTwins`, `maxTwinLen`, `minMaxTwinLen`:
  deterministic $r$-twins and maximum twin length in words of length $n$ over `[k]`.
- `maxTwinLen_append_ge`, `minMaxTwinLen_ge_div`, `ternary27Word`, `quaternary30Word`:
  concatenation superadditivity, pigeonhole lower bound, and Section 3.3 explicit witnesses.
- `binomialWordPMF`, `binomialWordMeasure`, `uniformWordMeasure`,
  `fixedCountWords`, `fixedCountWordMeasure`:
  binomial, uniform, and fixed-count random word probability models.
- `cond_letterCount_uniformWordMeasure`, `fixedCountWordMeasure_eq_twoRound`:
  conditioning identity $W_k(n) \mid (\text{counts} = M) = W(n; M)$ and the two-round
  generation theorem for $W(N; M_1, \dots, M_{k+1})$.

## Source correspondence

- `main.tex` (`arXiv:2112.14197v3`):
  - Section 1 (`sec:intro`): `IsRTwinFamily`, `HasRTwins`, `maxTwinLen`, `minMaxTwinLen`.
  - Section 2 (`sec:random-models`): `binomialWordPMF`, `binomialWordMeasure`,
    `uniformWordMeasure`, `fixedCountWords`, `fixedCountWordMeasure`,
    `cond_letterCount_uniformWordMeasure`.
  - Section 3.3 (length-27 ternary witness and $4$-letter extension):
    `ternary27Word`, `ternary27Word_hasRTwins`, `quaternary30Word`, `quaternary30Word_hasRTwins`.
  - Section 3.3 / Lemma 3.4 setup (two-round generation of $W(N; M_1, \dots, M_{k+1})$):
    `fixedCountWordMeasure_eq_twoRound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_14197

open Finset MeasureTheory
open scoped ENNReal NNReal ProbabilityTheory

/-! ### 1. Deterministic $r$-Twins and Extremal Functions -/

section Twins

/-- A family of `r` pairwise disjoint order-preserving embeddings `Fin t ↪o Fin n` into a word
`w : Fin n → α` whose extracted length-`t` subwords are all equal. -/
structure IsRTwinFamily {α : Type*} {n : ℕ} (r t : ℕ) (w : Fin n → α) where
  /-- The `r` index embeddings `Fin t ↪o Fin n`. -/
  emb : Fin r → (Fin t ↪o Fin n)
  /-- Disjointness of the images of distinct embeddings. -/
  disjoint : Pairwise fun a b ↦ Disjoint (Set.range (emb a)) (Set.range (emb b))
  /-- All `r` extracted subwords coincide across `a, b : Fin r`. -/
  agree : ∀ (a b : Fin r) (i : Fin t), w (emb a i) = w (emb b i)

lemma IsRTwinFamily.emb_ne {α : Type*} {n r t : ℕ} {w : Fin n → α}
    (F : IsRTwinFamily r t w) {a b : Fin r} (hab : a ≠ b) (i j : Fin t) :
    F.emb a i ≠ F.emb b j := by
  intro h
  have hd : Disjoint (Set.range (F.emb a)) (Set.range (F.emb b)) := F.disjoint hab
  rw [Set.disjoint_left] at hd
  exact hd ⟨i, rfl⟩ ⟨j, h.symm⟩

/-- Transfer an `IsRTwinFamily` along any alphabet map `f : α → β`. -/
def IsRTwinFamily.map {α β : Type*} {n r t : ℕ} {w : Fin n → α} (f : α → β)
    (F : IsRTwinFamily r t w) : IsRTwinFamily r t (f ∘ w) where
  emb := F.emb
  disjoint := F.disjoint
  agree a b i := congrArg f (F.agree a b i)

/-- Restrict an `IsRTwinFamily` of length `t'` to any smaller length `t ≤ t'`. -/
def IsRTwinFamily.take {α : Type*} {n r t t' : ℕ} {w : Fin n → α}
    (h : t ≤ t') (F : IsRTwinFamily r t' w) : IsRTwinFamily r t w where
  emb a := (Fin.castLEOrderEmb h).trans (F.emb a)
  disjoint a b hab := by
    have hd : Disjoint (Set.range (F.emb a)) (Set.range (F.emb b)) := F.disjoint hab
    refine hd.mono ?_ ?_
    · rintro _ ⟨i, rfl⟩; exact ⟨Fin.castLE h i, rfl⟩
    · rintro _ ⟨i, rfl⟩; exact ⟨Fin.castLE h i, rfl⟩
  agree a b i := F.agree a b (Fin.castLE h i)

/-- Reindex an `IsRTwinFamily` along an order embedding `Fin n ↪o Fin m`. -/
def IsRTwinFamily.compIndex {α : Type*} {n m r t : ℕ} {w : Fin m → α}
    (e : Fin n ↪o Fin m) (F : IsRTwinFamily r t (w ∘ e)) : IsRTwinFamily r t w where
  emb a := (F.emb a).trans e
  disjoint a b hab := by
    change Disjoint (Set.range ((F.emb a).trans e)) (Set.range ((F.emb b).trans e))
    rw [Set.disjoint_left]
    rintro x ⟨i, rfl⟩ ⟨j, hj⟩
    exact F.emb_ne hab i j (e.injective hj.symm)
  agree a b i := F.agree a b i

/-- Existence of `r` pairwise disjoint identical subwords of length `t` in `w : Fin n → α`. -/
def HasRTwins {α : Type*} {n : ℕ} (r t : ℕ) (w : Fin n → α) : Prop :=
  Nonempty (IsRTwinFamily r t w)

lemma hasRTwins_def {α : Type*} {n : ℕ} (r t : ℕ) (w : Fin n → α) :
    HasRTwins r t w ↔ Nonempty (IsRTwinFamily r t w) :=
  Iff.rfl

/-- Explicit witness characterization of `HasRTwins r t w` using `Fin t ↪o Fin n`. -/
lemma hasRTwins_iff {α : Type*} {n : ℕ} (r t : ℕ) (w : Fin n → α) :
    HasRTwins r t w ↔
      ∃ emb : Fin r → (Fin t ↪o Fin n),
        (Pairwise fun a b ↦ Disjoint (Set.range (emb a)) (Set.range (emb b))) ∧
        (∀ (a b : Fin r) (i : Fin t), w (emb a i) = w (emb b i)) :=
  ⟨fun ⟨F⟩ ↦ ⟨F.emb, F.disjoint, F.agree⟩, fun ⟨emb, hd, ha⟩ ↦ ⟨⟨emb, hd, ha⟩⟩⟩

/-- Every word contains `r`-twins of length `0`. -/
@[simp]
lemma hasRTwins_zero {α : Type*} {n : ℕ} (r : ℕ) (w : Fin n → α) :
    HasRTwins r 0 w :=
  ⟨{ emb := fun _ ↦ OrderEmbedding.ofStrictMono Fin.elim0 (fun a ↦ Fin.elim0 a)
     disjoint := fun _ _ _ ↦ by
       change Disjoint (Set.range (Fin.elim0 : Fin 0 → Fin n))
         (Set.range (Fin.elim0 : Fin 0 → Fin n))
       rw [Set.disjoint_left]
       rintro _ ⟨i, _⟩
       exact Fin.elim0 i
     agree := fun _ _ i ↦ Fin.elim0 i }⟩

/-- If `HasRTwins r t w`, then `r * t ≤ n`. -/
lemma mul_le_of_hasRTwins {α : Type*} {n r t : ℕ} {w : Fin n → α}
    (h : HasRTwins r t w) : r * t ≤ n := by
  classical
  obtain ⟨F⟩ := h
  have hdisj : ((Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint
      (fun a ↦ Finset.univ.map (F.emb a).toEmbedding) := by
    intro a _ b _ hab
    change Disjoint (Finset.univ.map (F.emb a).toEmbedding)
      (Finset.univ.map (F.emb b).toEmbedding)
    rw [Finset.disjoint_left]
    intro x ha hb
    rw [Finset.mem_map] at ha hb
    rcases ha with ⟨i, _, rfl⟩
    rcases hb with ⟨j, _, hj⟩
    exact F.emb_ne hab i j hj.symm
  have hcard :
      ((Finset.univ : Finset (Fin r)).biUnion
        (fun a ↦ Finset.univ.map (F.emb a).toEmbedding)).card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ
      ((Finset.univ : Finset (Fin r)).biUnion
        (fun a ↦ Finset.univ.map (F.emb a).toEmbedding))
  rw [Finset.card_biUnion hdisj] at hcard
  simpa [Finset.card_map, Fintype.card_fin] using hcard

/-- If `r ≥ 1` and `HasRTwins r t w`, then `t ≤ n`. -/
lemma le_of_hasRTwins {α : Type*} {n r t : ℕ} {w : Fin n → α}
    (hr : 1 ≤ r) (h : HasRTwins r t w) : t ≤ n :=
  le_trans (Nat.le_mul_of_pos_left t hr) (mul_le_of_hasRTwins h)

/-- Monotonicity of `HasRTwins` in the twin length `t`. -/
lemma HasRTwins.mono_len {α : Type*} {n r t t' : ℕ} {w : Fin n → α}
    (ht : t ≤ t') (h : HasRTwins r t' w) : HasRTwins r t w :=
  ⟨h.some.take ht⟩

/-- Mapping letters of a word preserves `HasRTwins`. -/
lemma HasRTwins.map {α β : Type*} {n r t : ℕ} {w : Fin n → α} (f : α → β)
    (h : HasRTwins r t w) : HasRTwins r t (f ∘ w) :=
  ⟨h.some.map f⟩

/-- An injective alphabet map preserves and reflects `HasRTwins`. -/
lemma hasRTwins_map_iff {α β : Type*} {n r t : ℕ} {w : Fin n → α} {f : α → β}
    (hf : Function.Injective f) : HasRTwins r t (f ∘ w) ↔ HasRTwins r t w :=
  ⟨fun ⟨F⟩ ↦ ⟨{
    emb := F.emb
    disjoint := F.disjoint
    agree a b i := hf (F.agree a b i) }⟩, HasRTwins.map f⟩

lemma HasRTwins.compIndex {α : Type*} {n m r t : ℕ} {w : Fin m → α}
    (e : Fin n ↪o Fin m) (h : HasRTwins r t (w ∘ e)) : HasRTwins r t w :=
  ⟨h.some.compIndex e⟩

/-- `HasRTwins r t w` is decidable when `α` has decidable equality. -/
instance instDecidableHasRTwins {α : Type*} [DecidableEq α] {n : ℕ} (r t : ℕ)
    (w : Fin n → α) : Decidable (HasRTwins r t w) := by
  classical
  let P (emb : Fin r → (Fin t → Fin n)) : Prop :=
    (∀ a, StrictMono (emb a)) ∧
    (∀ a b, a ≠ b → ∀ i j, emb a i ≠ emb b j) ∧
    (∀ a b i, w (emb a i) = w (emb b i))
  have hiff : HasRTwins r t w ↔ ∃ emb : Fin r → (Fin t → Fin n), P emb := by
    rw [hasRTwins_iff]
    constructor
    · rintro ⟨emb, hd, ha⟩
      refine ⟨fun a i ↦ emb a i, fun a ↦ (emb a).strictMono, fun a b hab i j h ↦ ?_, ha⟩
      have hdis : Disjoint (Set.range (emb a)) (Set.range (emb b)) := hd hab
      rw [Set.disjoint_left] at hdis
      exact hdis ⟨i, rfl⟩ ⟨j, h.symm⟩
    · rintro ⟨emb, hmono, hdisj, ha⟩
      refine ⟨fun a ↦ OrderEmbedding.ofStrictMono (emb a) (hmono a), fun a b hab ↦ ?_, ha⟩
      change Disjoint (Set.range (OrderEmbedding.ofStrictMono (emb a) (hmono a)))
        (Set.range (OrderEmbedding.ofStrictMono (emb b) (hmono b)))
      rw [Set.disjoint_left]
      rintro x ⟨i, rfl⟩ ⟨j, hj⟩
      exact hdisj a b hab i j hj.symm
  exact decidable_of_iff (∃ emb : Fin r → (Fin t → Fin n), P emb) hiff.symm

/-- Superadditivity of `HasRTwins`: concatenating `u : Fin m → α` and `v : Fin n → α` with
`HasRTwins r s u` and `HasRTwins r t v` yields `HasRTwins r (s + t) (Fin.append u v)`. -/
lemma hasRTwins_append {α : Type*} {m n r s t : ℕ} {u : Fin m → α} {v : Fin n → α}
    (hu : HasRTwins r s u) (hv : HasRTwins r t v) :
    HasRTwins r (s + t) (Fin.append u v) := by
  obtain ⟨Fu⟩ := hu
  obtain ⟨Fv⟩ := hv
  let emb (a : Fin r) : Fin (s + t) → Fin (m + n) :=
    Fin.addCases (fun i ↦ Fin.castAdd n (Fu.emb a i)) (fun j ↦ Fin.natAdd m (Fv.emb a j))
  have hmono : ∀ a, StrictMono (emb a) := by
    intro a i j hij
    cases i using Fin.addCases with
    | left i₁ =>
      cases j using Fin.addCases with
      | left j₁ =>
        simp only [emb, Fin.addCases_left]
        have h1 : i₁.val < j₁.val := hij
        have hlt : Fu.emb a i₁ < Fu.emb a j₁ :=
          (Fu.emb a).lt_iff_lt.mpr (Fin.val_fin_lt.mp h1)
        exact Fin.val_fin_lt.mpr hlt
      | right j₂ =>
        simp only [emb, Fin.addCases_left, Fin.addCases_right]
        change (Fin.castAdd n (Fu.emb a i₁)).val < (Fin.natAdd m (Fv.emb a j₂)).val
        simp only [Fin.val_castAdd, Fin.val_natAdd]
        omega
    | right i₂ =>
      cases j using Fin.addCases with
      | left j₁ =>
        exfalso
        have h1 : (Fin.natAdd s i₂).val < (Fin.castAdd t j₁).val := hij
        simp only [Fin.val_natAdd, Fin.val_castAdd] at h1
        omega
      | right j₂ =>
        simp only [emb, Fin.addCases_right]
        exact (Fin.natAdd_lt_natAdd_iff m).mpr ((Fv.emb a).lt_iff_lt.mpr
          ((Fin.natAdd_lt_natAdd_iff s).mp hij))
  refine ⟨{
    emb := fun a ↦ OrderEmbedding.ofStrictMono (emb a) (hmono a)
    disjoint := fun a b hab ↦ ?_
    agree := fun a b k ↦ ?_
  }⟩
  · change Disjoint (Set.range (OrderEmbedding.ofStrictMono (emb a) (hmono a)))
      (Set.range (OrderEmbedding.ofStrictMono (emb b) (hmono b)))
    rw [Set.disjoint_left]
    rintro x ⟨i, rfl⟩ ⟨j, hj⟩
    cases i using Fin.addCases with
    | left i₁ =>
      cases j using Fin.addCases with
      | left j₁ =>
        simp only [OrderEmbedding.coe_ofStrictMono, emb, Fin.addCases_left] at hj
        exact Fu.emb_ne hab i₁ j₁ (Fin.castAdd_injective m n hj.symm)
      | right j₂ =>
        simp only [OrderEmbedding.coe_ofStrictMono, emb, Fin.addCases_left,
          Fin.addCases_right] at hj
        have hval := congrArg Fin.val hj
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
        omega
    | right i₂ =>
      cases j using Fin.addCases with
      | left j₁ =>
        simp only [OrderEmbedding.coe_ofStrictMono, emb, Fin.addCases_left,
          Fin.addCases_right] at hj
        have hval := congrArg Fin.val hj
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
        omega
      | right j₂ =>
        simp only [OrderEmbedding.coe_ofStrictMono, emb, Fin.addCases_right] at hj
        exact Fv.emb_ne hab i₂ j₂ (Fin.natAdd_injective n m hj.symm)
  · cases k using Fin.addCases with
    | left i₁ =>
      simp only [OrderEmbedding.coe_ofStrictMono, emb, Fin.addCases_left, Fin.append_left]
      exact Fu.agree a b i₁
    | right j₂ =>
      simp only [OrderEmbedding.coe_ofStrictMono, emb, Fin.addCases_right, Fin.append_right]
      exact Fv.agree a b j₂

/-- Maximum length `t^{(r)}(w)` of `r`-twins in a finite word `w : Fin n → α`. -/
noncomputable def maxTwinLen {α : Type*} {n : ℕ} (r : ℕ) (w : Fin n → α) : ℕ := by
  classical
  exact Nat.findGreatest (fun t ↦ HasRTwins r t w) n

lemma maxTwinLen_def {α : Type*} {n : ℕ} (r : ℕ) (w : Fin n → α) :
    ∀ [DecidablePred (fun t ↦ HasRTwins r t w)],
      maxTwinLen r w = Nat.findGreatest (fun t ↦ HasRTwins r t w) n := by
  intro _
  classical
  simp only [maxTwinLen]
  congr!

lemma maxTwinLen_le {α : Type*} {n : ℕ} (r : ℕ) (w : Fin n → α) :
    maxTwinLen r w ≤ n := by
  classical
  exact Nat.findGreatest_le n

lemma hasRTwins_maxTwinLen {α : Type*} {n : ℕ} (r : ℕ) (w : Fin n → α) :
    HasRTwins r (maxTwinLen r w) w := by
  classical
  exact Nat.findGreatest_spec (P := fun t ↦ HasRTwins r t w) (Nat.zero_le n) (hasRTwins_zero r w)

lemma le_maxTwinLen {α : Type*} {n r t : ℕ} {w : Fin n → α}
    (hr : 1 ≤ r) (h : HasRTwins r t w) : t ≤ maxTwinLen r w := by
  classical
  exact Nat.le_findGreatest (le_of_hasRTwins hr h) h

lemma le_maxTwinLen_iff {α : Type*} {n r t : ℕ} {w : Fin n → α}
    (hr : 1 ≤ r) : t ≤ maxTwinLen r w ↔ HasRTwins r t w :=
  ⟨fun h ↦ (hasRTwins_maxTwinLen r w).mono_len h, le_maxTwinLen hr⟩

lemma maxTwinLen_lt_iff {α : Type*} {n r t : ℕ} {w : Fin n → α}
    (hr : 1 ≤ r) : maxTwinLen r w < t ↔ ¬ HasRTwins r t w := by
  rw [← not_le, le_maxTwinLen_iff hr]

lemma mul_maxTwinLen_le {α : Type*} {n : ℕ} (r : ℕ) (w : Fin n → α) :
    r * maxTwinLen r w ≤ n :=
  mul_le_of_hasRTwins (hasRTwins_maxTwinLen r w)

@[simp]
lemma maxTwinLen_map_of_injective {α β : Type*} {n r : ℕ} {w : Fin n → α} {f : α → β}
    (hf : Function.Injective f) : maxTwinLen r (f ∘ w) = maxTwinLen r w := by
  classical
  simp only [maxTwinLen]
  congr 1
  ext t
  exact hasRTwins_map_iff hf

lemma maxTwinLen_le_maxTwinLen_of_comp {α : Type*} {n m r : ℕ} {w : Fin m → α}
    (hr : 1 ≤ r) (e : Fin n ↪o Fin m) :
    maxTwinLen r (w ∘ e) ≤ maxTwinLen r w :=
  le_maxTwinLen hr ((hasRTwins_maxTwinLen r (w ∘ e)).compIndex e)

/-- Superadditivity of `maxTwinLen`: for `r ≥ 1`,
`maxTwinLen r u + maxTwinLen r v ≤ maxTwinLen r (Fin.append u v)`. -/
theorem maxTwinLen_append_ge {α : Type*} {m n r : ℕ} (hr : 1 ≤ r)
    (u : Fin m → α) (v : Fin n → α) :
    maxTwinLen r u + maxTwinLen r v ≤ maxTwinLen r (Fin.append u v) :=
  le_maxTwinLen hr (hasRTwins_append (hasRTwins_maxTwinLen r u) (hasRTwins_maxTwinLen r v))

/-- Worst-case maximum `r`-twin length `t^{(r)}(n, k)` over all `k`-letter words of length `n`. -/
noncomputable def minMaxTwinLen (r n k : ℕ) : ℕ :=
  if h : (Finset.univ : Finset (Fin n → Fin k)).Nonempty then
    Finset.univ.inf' h (maxTwinLen r)
  else 0

lemma minMaxTwinLen_le_iff {r n k t : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    t ≤ minMaxTwinLen r n k ↔ ∀ w : Fin n → Fin k, HasRTwins r t w := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hne : (Finset.univ : Finset (Fin n → Fin k)).Nonempty := Finset.univ_nonempty
  simp only [minMaxTwinLen, dite_eq_left hne, Finset.le_inf'_iff, Finset.mem_univ, true_implies]
  exact ⟨fun h w ↦ (hasRTwins_maxTwinLen r w).mono_len (h w), fun h w ↦ le_maxTwinLen hr (h w)⟩

/-- Monotonicity of `minMaxTwinLen r n k` in the word length `n`. -/
lemma minMaxTwinLen_mono_len {r m n k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) (hmn : m ≤ n) :
    minMaxTwinLen r m k ≤ minMaxTwinLen r n k := by
  rw [minMaxTwinLen_le_iff hr hk]
  intro w
  exact ((minMaxTwinLen_le_iff hr hk).mp le_rfl (w ∘ Fin.castLE hmn)).compIndex
    (Fin.castLEOrderEmb hmn)

/-- Superadditivity of `minMaxTwinLen r n k` in `n`. -/
lemma minMaxTwinLen_add_ge {r m n k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    minMaxTwinLen r m k + minMaxTwinLen r n k ≤ minMaxTwinLen r (m + n) k := by
  rw [minMaxTwinLen_le_iff hr hk]
  intro w
  let u : Fin m → Fin k := fun i ↦ w (Fin.castAdd n i)
  let v : Fin n → Fin k := fun j ↦ w (Fin.natAdd m j)
  have hu : HasRTwins r (minMaxTwinLen r m k) u :=
    (minMaxTwinLen_le_iff hr hk).mp le_rfl u
  have hv : HasRTwins r (minMaxTwinLen r n k) v :=
    (minMaxTwinLen_le_iff hr hk).mp le_rfl v
  have huv : Fin.append u v = w := by
    ext i
    cases i using Fin.addCases with
    | left i₁ => simp [u]
    | right j₂ => simp [v]
  simpa [huv] using hasRTwins_append hu hv

/-- Pigeonhole lower bound: every word `w : Fin n → Fin k` with `r ≥ 1` and `k ≥ 1` has
`r`-twins of length at least `n / (r * k)` (and in particular `minMaxTwinLen r n k ≥ n / (r * k)`).
-/
theorem hasRTwins_div_of_word {n r k : ℕ} (hk : 1 ≤ k) (w : Fin n → Fin k) :
    HasRTwins r (n / (r * k)) w := by
  classical
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  let fiber (c : Fin k) : Finset (Fin n) := Finset.univ.filter fun i ↦ w i = c
  have hsum : ∑ c : Fin k, (fiber c).card = n := by
    simpa [fiber, Fintype.card_fin] using
      (Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin n))
        (Finset.univ : Finset (Fin k)) w)
  have hge : ∃ c : Fin k, n / k ≤ (fiber c).card := by
    by_contra hlt
    push Not at hlt
    have h1 : ∀ c : Fin k, (fiber c).card + 1 ≤ n / k := fun c ↦ hlt c
    have hsum_le : ∑ c : Fin k, ((fiber c).card + 1) ≤ ∑ _c : Fin k, (n / k) :=
      Finset.sum_le_sum fun c _ ↦ h1 c
    rw [Finset.sum_add_distrib, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, smul_eq_mul] at hsum_le
    have hk0 : 0 < k := hk
    have hmod : n = k * (n / k) + n % k := (Nat.div_add_mod n k).symm
    have hrem : n % k < k := Nat.mod_lt n hk0
    omega
  obtain ⟨c, hc⟩ := hge
  set m := n / (r * k)
  have hm_mul : r * m ≤ (fiber c).card := by
    have hm_le : r * (n / (r * k)) ≤ n / k := by
      rw [mul_comm r k, ← Nat.div_div_eq_div_mul]
      exact Nat.mul_div_le (n / k) r
    exact le_trans hm_le hc
  let e := (fiber c).orderEmbOfCardLe hm_mul
  have he_mem : ∀ idx : Fin (r * m), w (e idx) = c := fun idx ↦ by
    have hm : e idx ∈ fiber c := Finset.orderEmbOfCardLe_mem (fiber c) hm_mul idx
    exact (Finset.mem_filter.mp hm).2
  let pairEmb (a : Fin r) : Fin m ↪o Fin (r * m) :=
    OrderEmbedding.ofStrictMono (fun i ↦ ⟨a.val * m + i.val, by
      have ha : a.val + 1 ≤ r := a.isLt
      have hi : i.val < m := i.isLt
      nlinarith⟩) (fun i j hij ↦ by
        change a.val * m + i.val < a.val * m + j.val
        exact Nat.add_lt_add_left hij _)
  refine ⟨{
    emb := fun a ↦ (pairEmb a).trans e
    disjoint := fun a b hab ↦ ?_
    agree := fun a b i ↦ by
      simp only [RelEmbedding.coe_trans, Function.comp_apply, he_mem]
  }⟩
  change Disjoint (Set.range ((pairEmb a).trans e)) (Set.range ((pairEmb b).trans e))
  rw [Set.disjoint_left]
  rintro x ⟨i, rfl⟩ ⟨j, hj⟩
  have hij : pairEmb a i = pairEmb b j := e.injective hj.symm
  have hval : a.val * m + i.val = b.val * m + j.val := congrArg Fin.val hij
  have hi : i.val < m := i.isLt
  have hj' : j.val < m := j.isLt
  have habv : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
  rcases lt_or_gt_of_ne habv with hlt | hlt
  · have : a.val * m + m ≤ b.val * m := by nlinarith
    omega
  · have : b.val * m + m ≤ a.val * m := by nlinarith
    omega

/-- Trivial pigeonhole lower bound `n / (r * k) ≤ minMaxTwinLen r n k`. -/
theorem minMaxTwinLen_ge_div {n r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    n / (r * k) ≤ minMaxTwinLen r n k := by
  rw [minMaxTwinLen_le_iff hr hk]
  exact hasRTwins_div_of_word hk

/-- The explicit 27-letter ternary word `b a a c a c b b a b c a c a c a b b c b a c c c b a b`
from Section 3.3 containing `3`-twins `a a b c c` of length `5`. -/
def ternary27Word : Fin 27 → Fin 3 :=
  ![1, 0, 0, 2, 0, 2, 1, 1, 0, 1, 2, 0, 2, 0, 2, 0, 1, 1, 2, 1, 0, 2, 2, 2, 1, 0, 1]

/-- `ternary27Word` contains `3`-twins of length `5` (`a a b c c`). -/
theorem ternary27Word_hasRTwins : HasRTwins 3 5 ternary27Word := by
  let p0 : Fin 5 → Fin 27 := ![1, 2, 7, 10, 18]
  let p1 : Fin 5 → Fin 27 := ![4, 8, 9, 12, 22]
  let p2 : Fin 5 → Fin 27 := ![11, 15, 19, 21, 23]
  have hm0 : StrictMono p0 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [p0]
  have hm1 : StrictMono p1 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [p1]
  have hm2 : StrictMono p2 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [p2]
  let emb : Fin 3 → (Fin 5 ↪o Fin 27)
    | 0 => OrderEmbedding.ofStrictMono p0 hm0
    | 1 => OrderEmbedding.ofStrictMono p1 hm1
    | 2 => OrderEmbedding.ofStrictMono p2 hm2
  refine ⟨{ emb := emb, disjoint := ?_, agree := ?_ }⟩
  · intro a b hab
    rw [Set.disjoint_left]
    rintro x ⟨i, rfl⟩ ⟨j, hj⟩
    fin_cases a <;> fin_cases b <;>
      first
      | exact absurd rfl hab
      | (fin_cases i <;> fin_cases j <;> simp_all [emb, p0, p1, p2])
  · intro a b i
    fin_cases a <;> fin_cases b <;> fin_cases i <;>
      simp [emb, ternary27Word, p0, p1, p2]

/-- The explicit 30-letter `4`-letter extension of `ternary27Word` from Section 3.3
containing `3`-twins `a d a b c c` of length `6`. -/
def quaternary30Word : Fin 30 → Fin 4 :=
  ![1, 0, 3, 0, 2, 0, 3, 2, 1, 1, 0, 1, 2, 0, 3, 2, 0, 2, 0, 1, 1, 2, 1, 0, 2, 2, 2, 1, 0, 1]

/-- `quaternary30Word` contains `3`-twins of length `6` (`a d a b c c`). -/
theorem quaternary30Word_hasRTwins : HasRTwins 3 6 quaternary30Word := by
  let p0 : Fin 6 → Fin 30 := ![1, 2, 3, 9, 12, 21]
  let p1 : Fin 6 → Fin 30 := ![5, 6, 10, 11, 15, 25]
  let p2 : Fin 6 → Fin 30 := ![13, 14, 18, 22, 24, 26]
  have hm0 : StrictMono p0 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [p0]
  have hm1 : StrictMono p1 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [p1]
  have hm2 : StrictMono p2 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [p2]
  let emb : Fin 3 → (Fin 6 ↪o Fin 30)
    | 0 => OrderEmbedding.ofStrictMono p0 hm0
    | 1 => OrderEmbedding.ofStrictMono p1 hm1
    | 2 => OrderEmbedding.ofStrictMono p2 hm2
  refine ⟨{ emb := emb, disjoint := ?_, agree := ?_ }⟩
  · intro a b hab
    rw [Set.disjoint_left]
    rintro x ⟨i, rfl⟩ ⟨j, hj⟩
    fin_cases a <;> fin_cases b <;>
      first
      | exact absurd rfl hab
      | (fin_cases i <;> fin_cases j <;> simp_all [emb, p0, p1, p2])
  · intro a b i
    fin_cases a <;> fin_cases b <;> fin_cases i <;>
      simp [emb, quaternary30Word, p0, p1, p2]

end Twins

/-! ### 2. Random Word Models -/

section RandomWordModels

/-- Letter count vector of a word `w : Fin n → Fin k`. -/
def letterCount {n k : ℕ} (w : Fin n → Fin k) (c : Fin k) : ℕ :=
  (Finset.univ.filter fun i ↦ w i = c).card

lemma letterCount_def {n k : ℕ} (w : Fin n → Fin k) (c : Fin k) :
    letterCount w c = (Finset.univ.filter fun i ↦ w i = c).card := by
  simp only [letterCount]

lemma sum_letterCount {n k : ℕ} (w : Fin n → Fin k) :
    ∑ c : Fin k, letterCount w c = n := by
  simpa [letterCount, Fintype.card_fin] using
    (Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin n))
      (Finset.univ : Finset (Fin k)) w)

/-- The binomial random word `W(n; p_1, \dots, p_k)` as a `PMF (Fin n → Fin k)`, where each
coordinate is drawn independently with probabilities `p : Fin k → ℝ≥0` satisfying `∑ c, p c = 1`.
-/
noncomputable def binomialWordPMF (n k : ℕ) (p : Fin k → ℝ≥0) (hp : ∑ c : Fin k, p c = 1) :
    PMF (Fin n → Fin k) :=
  ⟨fun w ↦ ↑(∏ i : Fin n, p (w i)), by
    have hsum : ∑ w : Fin n → Fin k, ∏ i : Fin n, p (w i) = 1 := by
      rw [← Fintype.prod_sum (fun (_ : Fin n) (c : Fin k) ↦ p c)]
      simp [hp]
    have hsum_enn : ∑ w : Fin n → Fin k, (↑(∏ i : Fin n, p (w i)) : ℝ≥0∞) = 1 := by
      exact_mod_cast hsum
    rw [← hsum_enn]
    exact hasSum_fintype _⟩

lemma binomialWordPMF_apply {n k : ℕ} (p : Fin k → ℝ≥0) (hp : ∑ c : Fin k, p c = 1)
    (w : Fin n → Fin k) :
    binomialWordPMF n k p hp w = ↑(∏ i : Fin n, p (w i)) := by
  rfl

/-- Alternative product expression `∏ c : Fin k, p c ^ letterCount w c` for
`binomialWordPMF`. -/
lemma binomialWordPMF_apply_eq_prod_pow {n k : ℕ} (p : Fin k → ℝ≥0) (hp : ∑ c : Fin k, p c = 1)
    (w : Fin n → Fin k) :
    binomialWordPMF n k p hp w = ↑(∏ c : Fin k, p c ^ letterCount w c) := by
  rw [binomialWordPMF_apply]
  congr 1
  rw [← Finset.prod_fiberwise (Finset.univ : Finset (Fin n)) w (fun i ↦ p (w i))]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  have hconst : ∏ i ∈ Finset.univ with w i = c, p (w i) =
      ∏ _i ∈ Finset.univ with w _i = c, p c :=
    Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
  rw [hconst, Finset.prod_const, letterCount]

/-- Measure representation of `W(n; p_1, \dots, p_k)`. -/
noncomputable def binomialWordMeasure (n k : ℕ) (p : Fin k → ℝ≥0) (hp : ∑ c : Fin k, p c = 1) :
    Measure (Fin n → Fin k) :=
  (binomialWordPMF n k p hp).toMeasure

lemma isProbabilityMeasure_binomialWordMeasure {n k : ℕ} (p : Fin k → ℝ≥0)
    (hp : ∑ c : Fin k, p c = 1) :
    IsProbabilityMeasure (binomialWordMeasure n k p hp) := by
  rw [binomialWordMeasure]
  infer_instance

lemma binomialWordMeasure_singleton {n k : ℕ} (p : Fin k → ℝ≥0) (hp : ∑ c : Fin k, p c = 1)
    (w : Fin n → Fin k) :
    binomialWordMeasure n k p hp {w} = ↑(∏ i : Fin n, p (w i)) := by
  rw [binomialWordMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton w),
    binomialWordPMF_apply]

lemma binomialWordMeasure_real_singleton {n k : ℕ} (p : Fin k → ℝ≥0) (hp : ∑ c : Fin k, p c = 1)
    (w : Fin n → Fin k) :
    (binomialWordMeasure n k p hp).real {w} = ∏ i : Fin n, (p (w i) : ℝ) := by
  rw [measureReal_def, binomialWordMeasure_singleton, ENNReal.coe_toReal]
  push_cast
  rfl

/-- The uniform random word `W_k(n)` on `k ≥ 1` letters of length `n`. -/
noncomputable def uniformWordMeasure (n k : ℕ) (_hk : 1 ≤ k) : Measure (Fin n → Fin k) :=
  Measure.uniformOfFinset (Finset.univ : Finset (Fin n → Fin k))

lemma isProbabilityMeasure_uniformWordMeasure {n k : ℕ} (hk : 1 ≤ k) :
    IsProbabilityMeasure (uniformWordMeasure n k hk) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  rw [isProbabilityMeasure_iff, uniformWordMeasure, Measure.uniformOfFinset_apply]
  have hk0 : k ≠ 0 := by omega
  have hcard : (Finset.univ : Finset (Fin n → Fin k)).card = k ^ n := by
    simp
  have hne : ((Finset.univ : Finset (Fin n → Fin k)).card : ℝ≥0∞) ≠ 0 := by
    rw [hcard]
    exact Nat.cast_ne_zero.mpr (pow_ne_zero n hk0)
  have hnt : ((Finset.univ : Finset (Fin n → Fin k)).card : ℝ≥0∞) ≠ ∞ :=
    ENNReal.natCast_ne_top _
  simp only [Set.mem_univ, Finset.filter_true]
  exact ENNReal.div_self hne hnt

lemma uniformWordMeasure_singleton {n k : ℕ} (hk : 1 ≤ k) (w : Fin n → Fin k) :
    uniformWordMeasure n k hk {w} = ((k ^ n : ℕ) : ℝ≥0∞)⁻¹ := by
  have hcard : (Finset.univ : Finset (Fin n → Fin k)).card = k ^ n := by
    simp
  rw [uniformWordMeasure, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ w),
    hcard]

lemma uniformWordMeasure_real_singleton {n k : ℕ} (hk : 1 ≤ k) (w : Fin n → Fin k) :
    (uniformWordMeasure n k hk).real {w} = ((k : ℝ) ^ n)⁻¹ := by
  rw [measureReal_def, uniformWordMeasure_singleton hk w, ENNReal.toReal_inv]
  norm_cast

/-- `W_k(n)` coincides with `W(n; 1/k, ..., 1/k)`. -/
theorem uniformWordMeasure_eq_binomialWordMeasure {n k : ℕ} (hk : 1 ≤ k) :
    uniformWordMeasure n k hk =
      binomialWordMeasure n k (fun _ ↦ ((k : ℝ≥0)⁻¹)) (by
        have hk0 : (k : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hk0]) := by
  refine Measure.ext_of_singleton fun w ↦ ?_
  rw [uniformWordMeasure_singleton hk w, binomialWordMeasure_singleton]
  have hk0 : (k : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow,
    ENNReal.coe_inv (pow_ne_zero n hk0)]
  norm_cast

/-- Finset of all words `Fin n → Fin k` having exact letter counts `M : Fin k → ℕ`. -/
def fixedCountWords (n k : ℕ) (M : Fin k → ℕ) : Finset (Fin n → Fin k) :=
  Finset.univ.filter fun w ↦ letterCount w = M

@[simp]
lemma mem_fixedCountWords {n k : ℕ} {M : Fin k → ℕ} {w : Fin n → Fin k} :
    w ∈ fixedCountWords n k M ↔ letterCount w = M := by
  simp [fixedCountWords]

private lemma multinomial_univ_last_split {k : ℕ} (M : Fin (k + 1) → ℕ) :
    Nat.multinomial Finset.univ M =
      (M (Fin.last k) + ∑ c : Fin k, M c.castSucc).choose (M (Fin.last k)) *
        Nat.multinomial Finset.univ (fun c : Fin k ↦ M c.castSucc) := by
  let c₀ : Fin (k + 1) := Fin.last k
  have huniv : Finset.univ = insert c₀ (Finset.univ.erase c₀) :=
    (Finset.insert_erase (Finset.mem_univ c₀)).symm
  have herase : Finset.univ.erase c₀ = Finset.univ.map Fin.castSuccEmb := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map,
      Fin.castSuccEmb_apply]
    constructor
    · intro hx
      cases x using Fin.lastCases with
      | last => exact absurd rfl hx
      | cast y => exact ⟨y, trivial, rfl⟩
    · rintro ⟨y, _, rfl⟩
      exact Fin.castSucc_ne_last y
  rw [huniv, Nat.multinomial_insert (Finset.notMem_erase c₀ Finset.univ), herase, Finset.sum_map]
  simp only [Fin.castSuccEmb_apply, c₀]
  congr 1
  simp only [Nat.multinomial, Finset.sum_map, Finset.prod_map, Fin.castSuccEmb_apply]

/-- Helper assembling a length-`N` word over `Fin (k + 1)` from a subset `A : Finset (Fin N)` of
positions carrying letters `< k` and a subword `v : Fin m → Fin k` on `A` (enumerated in
increasing order). When `A.card ≠ m`, it defaults to the constant `Fin.last k` word so the
signature stays total without requiring a proof argument. -/
def insertLastLetterWord {N k m : ℕ} (A : Finset (Fin N)) (v : Fin m → Fin k) :
    Fin N → Fin (k + 1) :=
  if hA : A.card = m then
    fun i ↦ if hi : i ∈ A then (v ((A.orderIsoOfFin hA).symm ⟨i, hi⟩)).castSucc else Fin.last k
  else
    fun _ ↦ Fin.last k

lemma insertLastLetterWord_apply_of_card {N k m : ℕ} {A : Finset (Fin N)} (hA : A.card = m)
    (v : Fin m → Fin k) (i : Fin N) :
    insertLastLetterWord A v i =
      if hi : i ∈ A then (v ((A.orderIsoOfFin hA).symm ⟨i, hi⟩)).castSucc else Fin.last k := by
  simp only [insertLastLetterWord, dite_eq_left hA]

lemma insertLastLetterWord_mem_fixedCountWords {N k : ℕ} (M : Fin (k + 1) → ℕ)
    (hsum : ∑ c : Fin (k + 1), M c = N) {A : Finset (Fin N)}
    (hA : A.card = N - M (Fin.last k))
    {v : Fin (N - M (Fin.last k)) → Fin k}
    (hv : v ∈ fixedCountWords (N - M (Fin.last k)) k (fun c ↦ M c.castSucc)) :
    insertLastLetterWord A v ∈ fixedCountWords N (k + 1) M := by
  have hMk : M (Fin.last k) ≤ N := by
    rw [← hsum]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
  rw [mem_fixedCountWords] at hv ⊢
  ext c
  cases c using Fin.lastCases with
  | last =>
    rw [letterCount]
    have hfilt : (Finset.univ.filter fun i : Fin N ↦ insertLastLetterWord A v i = Fin.last k) =
        Aᶜ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
        insertLastLetterWord_apply_of_card hA]
      split_ifs with hi
      · simp only [Fin.castSucc_ne_last, hi, not_true_eq_false]
      · simp [hi]
    rw [hfilt, Finset.card_compl, Fintype.card_fin, hA]
    omega
  | cast c' =>
    rw [letterCount]
    have hfilt : (Finset.univ.filter fun i : Fin N ↦
        insertLastLetterWord A v i = c'.castSucc).card =
        (Finset.univ.filter fun j : Fin (N - M (Fin.last k)) ↦ v j = c').card := by
      let e := A.orderEmbOfFin hA
      refine Finset.card_bij (fun i hi ↦ ?_) ?_ ?_ ?_
      · have hi' := (Finset.mem_filter.mp hi).2
        have hiA : i ∈ A := by
          by_contra hni
          simp [insertLastLetterWord_apply_of_card hA, hni] at hi'
          exact Fin.castSucc_ne_last c' hi'.symm
        exact (A.orderIsoOfFin hA).symm ⟨i, hiA⟩
      · intro i hi
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hi' := (Finset.mem_filter.mp hi).2
        have hiA : i ∈ A := by
          by_contra hni
          simp [insertLastLetterWord_apply_of_card hA, hni] at hi'
          exact Fin.castSucc_ne_last c' hi'.symm
        simp only [insertLastLetterWord_apply_of_card hA, dite_eq_left hiA] at hi'
        exact Fin.castSucc_injective k hi'
      · intro i₁ hi₁ i₂ hi₂ heq
        have hi₁' := (Finset.mem_filter.mp hi₁).2
        have hi₂' := (Finset.mem_filter.mp hi₂).2
        have hi₁A : i₁ ∈ A := by
          by_contra hni
          simp [insertLastLetterWord_apply_of_card hA, hni] at hi₁'
          exact Fin.castSucc_ne_last c' hi₁'.symm
        have hi₂A : i₂ ∈ A := by
          by_contra hni
          simp [insertLastLetterWord_apply_of_card hA, hni] at hi₂'
          exact Fin.castSucc_ne_last c' hi₂'.symm
        have heq' : (A.orderIsoOfFin hA).symm ⟨i₁, hi₁A⟩ =
            (A.orderIsoOfFin hA).symm ⟨i₂, hi₂A⟩ := heq
        exact Subtype.ext_iff.mp ((A.orderIsoOfFin hA).symm.injective heq')
      · intro j hj
        rw [Finset.mem_filter] at hj
        have hejA : e j ∈ A := Finset.orderEmbOfFin_mem A hA j
        refine ⟨e j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simp only [insertLastLetterWord_apply_of_card hA, dite_eq_left hejA]
          have hjj : (A.orderIsoOfFin hA).symm ⟨e j, hejA⟩ = j := by
            apply (A.orderIsoOfFin hA).injective
            ext
            simp [e]
          rw [hjj, hj.2]
        · apply (A.orderIsoOfFin hA).injective
          ext
          simp [e]
    rw [hfilt]
    exact congrFun hv c'

/-- Recover the subset of positions carrying letters `< k` and the corresponding subword from a
word `w : Fin N → Fin (k + 1)`. -/
lemma insertLastLetterWord_eq_iff {N k m : ℕ} (w : Fin N → Fin (k + 1))
    (A : Finset (Fin N)) (hA : A.card = m) (v : Fin m → Fin k) :
    insertLastLetterWord A v = w ↔
      A = (Finset.univ.filter fun i : Fin N ↦ w i ≠ Fin.last k) ∧
      ∀ j : Fin m, (v j).castSucc = w (A.orderEmbOfFin hA j) := by
  constructor
  · rintro rfl
    refine ⟨?_, ?_⟩
    · ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        insertLastLetterWord_apply_of_card hA]
      split_ifs with hi
      · simp [hi, Fin.castSucc_ne_last]
      · simp [hi]
    · intro j
      have hejA : A.orderEmbOfFin hA j ∈ A := Finset.orderEmbOfFin_mem A hA j
      simp only [insertLastLetterWord_apply_of_card hA, dite_eq_left hejA]
      have hjj : (A.orderIsoOfFin hA).symm ⟨A.orderEmbOfFin hA j, hejA⟩ = j := by
        apply (A.orderIsoOfFin hA).injective
        ext
        simp
      rw [hjj]
  · rintro ⟨rfl, hv_eq⟩
    ext i
    simp only [insertLastLetterWord_apply_of_card hA]
    split_ifs with hi
    · have h1 := hv_eq ((Finset.univ.filter fun i ↦ w i ≠ Fin.last k).orderIsoOfFin hA |>.symm
        ⟨i, hi⟩)
      have heq :
          (Finset.univ.filter fun i ↦ w i ≠ Fin.last k).orderEmbOfFin hA
            (((Finset.univ.filter fun i ↦ w i ≠ Fin.last k).orderIsoOfFin hA).symm ⟨i, hi⟩) =
            i := by
        change (((Finset.univ.filter fun i ↦ w i ≠ Fin.last k).orderIsoOfFin hA)
          (((Finset.univ.filter fun i ↦ w i ≠ Fin.last k).orderIsoOfFin hA).symm ⟨i, hi⟩)).1 =
            i
        simp
      rw [h1, heq]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
      exact congrArg Fin.val hi.symm

private lemma card_fixedCountWords_aux :
    ∀ (k n : ℕ) (M : Fin k → ℕ),
      ∑ c : Fin k, M c = n →
      (fixedCountWords n k M).card = Nat.multinomial Finset.univ M
  | 0, n, M, hsum => by
    have hn : n = 0 := by simpa using hsum.symm
    subst hn
    have huniv : (fixedCountWords 0 0 M).card = 1 := by
      have h1 : fixedCountWords 0 0 M = Finset.univ := by
        ext w
        simp only [mem_fixedCountWords, Finset.mem_univ, iff_true]
        ext c
        exact Fin.elim0 c
      rw [h1, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]
    rw [huniv]
    simp [Nat.multinomial]
  | k + 1, n, M, hsum => by
    classical
    let c₀ : Fin (k + 1) := Fin.last k
    have hM0 : M c₀ ≤ n := by
      rw [← hsum]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c₀)
    let m := n - M c₀
    let M' : Fin k → ℕ := fun c ↦ M c.castSucc
    have hsum' : ∑ c : Fin k, M' c = m := by
      have hsp := Fin.sum_univ_castSucc M
      rw [hsum] at hsp
      have hsp' : (∑ i : Fin k, M' i) + M c₀ = n := hsp.symm
      omega
    have ih := card_fixedCountWords_aux k m M' hsum'
    let S := (Finset.univ : Finset (Fin n)).powersetCard m
    let T := fixedCountWords m k M'
    have hcard_prod : (S ×ˢ T).card = Nat.multinomial Finset.univ M := by
      rw [Finset.card_product, ih, show S = Finset.univ.powersetCard m from rfl,
        Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, multinomial_univ_last_split M]
      change n.choose m * Nat.multinomial Finset.univ M' =
        (M c₀ + ∑ c : Fin k, M' c).choose (M c₀) * Nat.multinomial Finset.univ M'
      rw [hsum', show M c₀ + m = n by omega,
        Nat.choose_symm_of_eq_add (show n = M c₀ + m by omega)]
    rw [← hcard_prod]
    refine (Finset.card_bij (fun (p : Finset (Fin n) × (Fin m → Fin k)) _ ↦
        insertLastLetterWord p.1 p.2) ?_ ?_ ?_).symm
    · rintro ⟨A, v⟩ hp
      rw [Finset.mem_product] at hp
      have hA : A.card = m := (Finset.mem_powersetCard.mp hp.1).2
      exact insertLastLetterWord_mem_fixedCountWords M hsum hA hp.2
    · rintro ⟨A₁, v₁⟩ hp₁ ⟨A₂, v₂⟩ hp₂ heq
      rw [Finset.mem_product] at hp₁ hp₂
      have hA₁ : A₁.card = m := (Finset.mem_powersetCard.mp hp₁.1).2
      have hA₂ : A₂.card = m := (Finset.mem_powersetCard.mp hp₂.1).2
      have hiff1 := (insertLastLetterWord_eq_iff (insertLastLetterWord A₂ v₂) A₁ hA₁ v₁).mp heq
      have hiff2 := (insertLastLetterWord_eq_iff (insertLastLetterWord A₂ v₂) A₂ hA₂ v₂).mp rfl
      have hAeq : A₁ = A₂ := hiff1.1.trans hiff2.1.symm
      subst hAeq
      congr 1
      ext j
      exact congrArg Fin.val (Fin.castSucc_injective k ((hiff1.2 j).trans (hiff2.2 j).symm))
    · intro w hw
      have hw_last : (Finset.univ.filter fun i : Fin n ↦ w i = c₀).card = M c₀ := by
        simpa [letterCount] using congrFun (mem_fixedCountWords.mp hw) c₀
      let A : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ w i ≠ c₀
      have hA : A.card = m := by
        have hcompl : A = (Finset.univ.filter fun i : Fin n ↦ w i = c₀)ᶜ := by
          ext i; simp [A]
        rw [hcompl, Finset.card_compl, Fintype.card_fin, hw_last]
      let e := A.orderEmbOfFin hA
      let v : Fin m → Fin k := fun j ↦
        ⟨(w (e j)).val, by
          have hej : e j ∈ A := Finset.orderEmbOfFin_mem A hA j
          have hne : w (e j) ≠ c₀ := (Finset.mem_filter.mp hej).2
          have hlt : (w (e j)).val < k + 1 := (w (e j)).isLt
          have hne' : (w (e j)).val ≠ k := fun h ↦ hne (Fin.ext h)
          omega⟩
      refine ⟨(A, v), Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        hA⟩, ?_⟩, ?_⟩
      · rw [mem_fixedCountWords]
        ext c
        rw [letterCount]
        have hfc : (Finset.univ.filter fun j : Fin m ↦ v j = c).card =
            (Finset.univ.filter fun i : Fin n ↦ w i = c.castSucc).card := by
          refine Finset.card_bij (fun j _ ↦ e j) ?_ ?_ ?_
          · intro j hj
            rw [Finset.mem_filter] at hj ⊢
            refine ⟨Finset.mem_univ _, ?_⟩
            apply Fin.ext
            simpa [v] using congrArg Fin.val hj.2
          · intro j₁ _ j₂ _ heq
            exact e.injective heq
          · intro i hi
            rw [Finset.mem_filter] at hi
            have hiA : i ∈ A := by
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_⟩
              rw [hi.2]
              exact Fin.castSucc_ne_last c
            let j := (A.orderIsoOfFin hA).symm ⟨i, hiA⟩
            refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · have hej : e j = i := by
                change ((A.orderIsoOfFin hA) j).1 = i
                simp [j]
              apply Fin.ext
              simp [v, hej, hi.2]
            · change ((A.orderIsoOfFin hA) j).1 = i
              simp [j]
        rw [hfc]
        exact congrFun (mem_fixedCountWords.mp hw) c.castSucc
      · rw [insertLastLetterWord_eq_iff w A hA v]
        refine ⟨rfl, fun j ↦ ?_⟩
        apply Fin.ext
        rfl

/-- Exact cardinality of `fixedCountWords n k M`: the multinomial coefficient
`Nat.multinomial Finset.univ M` whenever `∑ c, M c = n`. -/
theorem card_fixedCountWords {n k : ℕ} {M : Fin k → ℕ} (hsum : ∑ c : Fin k, M c = n) :
    (fixedCountWords n k M).card = Nat.multinomial Finset.univ M :=
  card_fixedCountWords_aux k n M hsum

lemma fixedCountWords_nonempty {n k : ℕ} {M : Fin k → ℕ} (hsum : ∑ c : Fin k, M c = n) :
    (fixedCountWords n k M).Nonempty := by
  rw [← Finset.card_pos, card_fixedCountWords hsum]
  exact Nat.multinomial_pos _ _

/-- Measure representation of `W(n; M_1, \dots, M_k)` (uniform over `fixedCountWords n k M`). -/
noncomputable def fixedCountWordMeasure {n k : ℕ} (M : Fin k → ℕ)
    (_hsum : ∑ c : Fin k, M c = n) : Measure (Fin n → Fin k) :=
  Measure.uniformOfFinset (fixedCountWords n k M)

lemma isProbabilityMeasure_fixedCountWordMeasure {n k : ℕ} (M : Fin k → ℕ)
    (hsum : ∑ c : Fin k, M c = n) :
    IsProbabilityMeasure (fixedCountWordMeasure M hsum) := by
  rw [isProbabilityMeasure_iff, fixedCountWordMeasure, Measure.uniformOfFinset_apply]
  have hne : ((fixedCountWords n k M).card : ℝ≥0∞) ≠ 0 := by
    rw [card_fixedCountWords hsum]
    exact Nat.cast_ne_zero.mpr (Nat.multinomial_pos _ _).ne'
  have hnt : ((fixedCountWords n k M).card : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  simp only [Set.mem_univ, Finset.filter_true]
  exact ENNReal.div_self hne hnt

lemma fixedCountWordMeasure_singleton {n k : ℕ} {M : Fin k → ℕ} (hsum : ∑ c : Fin k, M c = n)
    (w : Fin n → Fin k) :
    fixedCountWordMeasure M hsum {w} =
      if w ∈ fixedCountWords n k M then (Nat.multinomial Finset.univ M : ℝ≥0∞)⁻¹ else 0 := by
  classical
  rw [fixedCountWordMeasure, Measure.uniformOfFinset_apply_singleton, card_fixedCountWords hsum]
  congr!

lemma fixedCountWordMeasure_real_singleton {n k : ℕ} {M : Fin k → ℕ}
    (hsum : ∑ c : Fin k, M c = n) (w : Fin n → Fin k) :
    (fixedCountWordMeasure M hsum).real {w} =
      if w ∈ fixedCountWords n k M then ((Nat.multinomial Finset.univ M : ℝ))⁻¹ else 0 := by
  rw [measureReal_def, fixedCountWordMeasure_singleton]
  split_ifs <;> simp

end RandomWordModels

/-! ### 3. Conditioning and Two-Round Equivalences -/

section Equivalences

/-- Conditioning `uniformWordMeasure n k hk` on the event `{w | letterCount w = M}` produces
`fixedCountWordMeasure M hsum`. -/
theorem cond_letterCount_uniformWordMeasure {n k : ℕ} (hk : 1 ≤ k) (M : Fin k → ℕ)
    (hsum : ∑ c : Fin k, M c = n) :
    (uniformWordMeasure n k hk)[| {w | letterCount w = M}] =
      fixedCountWordMeasure M hsum := by
  classical
  let S : Set (Fin n → Fin k) := {w | letterCount w = M}
  have hS_eq : S = (fixedCountWords n k M : Set (Fin n → Fin k)) := by
    ext w; simp [S]
  have hmeasS : uniformWordMeasure n k hk S =
      (Nat.multinomial Finset.univ M : ℝ≥0∞) * ((k ^ n : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [hS_eq, uniformWordMeasure, Measure.uniformOfFinset, sum_apply]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (MeasurableSet.of_discrete)]
    rw [← Finset.sum_subset (Finset.subset_univ (fixedCountWords n k M))]
    · have hterm : ∀ x ∈ fixedCountWords n k M,
          ((Finset.univ : Finset (Fin n → Fin k)).card : ℝ≥0∞)⁻¹ *
            Set.indicator (fixedCountWords n k M : Set (Fin n → Fin k)) 1 x =
            ((k ^ n : ℕ) : ℝ≥0∞)⁻¹ := by
        intro x hx
        have hx' : x ∈ (fixedCountWords n k M : Set (Fin n → Fin k)) := hx
        rw [Set.indicator_of_mem hx', Pi.one_apply, mul_one, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin]
        simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_fixedCountWords hsum, nsmul_eq_mul]
    · intro x _ hx
      have hx' : x ∉ (fixedCountWords n k M : Set (Fin n → Fin k)) := hx
      rw [Set.indicator_of_notMem hx', mul_zero]
  refine Measure.ext_of_singleton fun w ↦ ?_
  rw [ProbabilityTheory.cond_apply (MeasurableSet.of_discrete) _ {w}, hmeasS]
  by_cases hw : w ∈ fixedCountWords n k M
  · have h_inter : S ∩ {w} = {w} := Set.inter_eq_right.mpr (by
      rw [Set.singleton_subset_iff, hS_eq]
      exact hw)
    rw [h_inter, uniformWordMeasure_singleton hk w, fixedCountWordMeasure_singleton hsum w,
      ite_eq_left hw, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (Nat.multinomial_pos _ _).ne'))
        (Or.inl (ENNReal.natCast_ne_top _)),
      inv_inv, mul_assoc, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (pow_ne_zero n
        (by omega))) (ENNReal.natCast_ne_top _), mul_one]
  · have h_inter : S ∩ {w} = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦ by
      rw [Set.mem_inter_iff, Set.mem_singleton_iff] at hx
      rcases hx with ⟨hxS, rfl⟩
      rw [hS_eq] at hxS
      exact hw hxS
    rw [h_inter, measure_empty, mul_zero, fixedCountWordMeasure_singleton hsum w, ite_eq_right hw]

/-- Two-round generation theorem for `W(N; M_1, \dots, M_{k+1})`:
choosing a subset `A` of `N - M_{k+1}` positions uniformly at random and independently choosing a
word `v ~ W(N - M_{k+1}; M_1, \dots, M_k)`, then inserting the remaining `M_{k+1}` copies of
letter `k` outside `A`, produces the exact distribution `W(N; M_1, \dots, M_{k+1})`. -/
theorem fixedCountWordMeasure_eq_twoRound {N k : ℕ} (M : Fin (k + 1) → ℕ)
    (hsum : ∑ c : Fin (k + 1), M c = N) :
    let m := N - M (Fin.last k)
    let M' : Fin k → ℕ := fun c ↦ M c.castSucc
    have hMk : M (Fin.last k) ≤ N := by
      rw [← hsum]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
    have hsum' : ∑ c : Fin k, M' c = m := by
      have hsp := Fin.sum_univ_castSucc M
      rw [hsum] at hsp
      have hsp' : (∑ c : Fin k, M' c) + M (Fin.last k) = N := hsp.symm
      omega
    let S : Finset (Finset (Fin N)) := Finset.univ.powersetCard m
    let subsetMeasure : Measure (Finset (Fin N)) := Measure.uniformOfFinset S
    fixedCountWordMeasure M hsum =
      (subsetMeasure.prod (fixedCountWordMeasure M' hsum')).map
        (fun p ↦ insertLastLetterWord p.1 p.2) := by
  classical
  intro m M' hMk hsum' S subsetMeasure
  have hScard : S.card = N.choose m := by
    rw [show S = Finset.univ.powersetCard m from rfl, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
  have hSpos : 0 < S.card := by
    rw [hScard]
    exact Nat.choose_pos (Nat.sub_le N _)
  have hprobSub : IsProbabilityMeasure subsetMeasure := by
    rw [isProbabilityMeasure_iff, show subsetMeasure = Measure.uniformOfFinset S from rfl,
      Measure.uniformOfFinset_apply]
    have hne : (S.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hSpos.ne'
    have hnt : (S.card : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
    simp only [Set.mem_univ, Finset.filter_true]
    exact ENNReal.div_self hne hnt
  have hprobFC : IsProbabilityMeasure (fixedCountWordMeasure M' hsum') :=
    isProbabilityMeasure_fixedCountWordMeasure M' hsum'
  have hmult : Nat.multinomial Finset.univ M =
      N.choose m * Nat.multinomial Finset.univ M' := by
    rw [multinomial_univ_last_split M]
    change (M (Fin.last k) + ∑ c : Fin k, M' c).choose (M (Fin.last k)) *
        Nat.multinomial Finset.univ M' = N.choose m * Nat.multinomial Finset.univ M'
    rw [hsum', show M (Fin.last k) + m = N by omega,
      Nat.choose_symm_of_eq_add (show N = M (Fin.last k) + m by omega)]
  refine Measure.ext_of_singleton fun w ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton w)]
  have hprod_singleton : ∀ (A : Finset (Fin N)) (v : Fin m → Fin k),
      (subsetMeasure.prod (fixedCountWordMeasure M' hsum')) {(A, v)} =
        if A ∈ S ∧ v ∈ fixedCountWords m k M' then
          (Nat.multinomial Finset.univ M : ℝ≥0∞)⁻¹
        else 0 := by
    intro A v
    rw [← Set.singleton_prod_singleton, Measure.prod_prod]
    rw [show subsetMeasure = Measure.uniformOfFinset S from rfl,
      Measure.uniformOfFinset_apply_singleton, hScard,
      fixedCountWordMeasure_singleton hsum' v]
    by_cases hA : A ∈ S <;> by_cases hv : v ∈ fixedCountWords m k M'
    · rw [ite_eq_left hA, ite_eq_left hv, ite_eq_left ⟨hA, hv⟩, hmult]
      push_cast
      exact (ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (Nat.choose_pos
        (Nat.sub_le N _)).ne')) (Or.inl (ENNReal.natCast_ne_top _))).symm
    · rw [ite_eq_left hA, ite_eq_right hv, mul_zero]
      symm
      exact ite_eq_right fun h ↦ hv h.2
    · rw [ite_eq_right hA, zero_mul]
      symm
      exact ite_eq_right fun h ↦ hA h.1
    · rw [ite_eq_right hA, zero_mul]
      symm
      exact ite_eq_right fun h ↦ hA h.1
  let Supp : Set (Finset (Fin N) × (Fin m → Fin k)) :=
    (S : Set (Finset (Fin N))) ×ˢ (fixedCountWords m k M' : Set (Fin m → Fin k))
  have hsupport : (subsetMeasure.prod (fixedCountWordMeasure M' hsum')) Suppᶜ = 0 := by
    have hcompl_eq : Suppᶜ =
        ((S : Set (Finset (Fin N)))ᶜ ×ˢ Set.univ) ∪
          (Set.univ ×ˢ (fixedCountWords m k M' : Set (Fin m → Fin k))ᶜ) := by
      ext ⟨A, v⟩; simp [Supp, and_comm]; tauto
    rw [hcompl_eq]
    refine measure_union_null ?_ ?_
    · rw [Measure.prod_prod, show subsetMeasure = Measure.uniformOfFinset S from rfl,
        Measure.uniformOfFinset]
      have hsub_zero : (∑ a ∈ S, (S.card : ℝ≥0∞)⁻¹ • Measure.dirac a)
          (S : Set (Finset (Fin N)))ᶜ = 0 := by
        rw [sum_apply]
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hnot : x ∉ (S : Set (Finset (Fin N)))ᶜ := not_not.mpr hx
        simp only [smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ (MeasurableSet.of_discrete),
          Set.indicator_of_notMem hnot, mul_zero]
      rw [hsub_zero, zero_mul]
    · rw [Measure.prod_prod, fixedCountWordMeasure, Measure.uniformOfFinset]
      have hfc_zero : (∑ v ∈ fixedCountWords m k M',
          ((fixedCountWords m k M').card : ℝ≥0∞)⁻¹ • Measure.dirac v)
          (fixedCountWords m k M' : Set (Fin m → Fin k))ᶜ = 0 := by
        rw [sum_apply]
        refine Finset.sum_eq_zero fun v hv ↦ ?_
        have hnot : v ∉ (fixedCountWords m k M' : Set (Fin m → Fin k))ᶜ := not_not.mpr hv
        simp only [smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ (MeasurableSet.of_discrete),
          Set.indicator_of_notMem hnot, mul_zero]
      rw [hfc_zero, mul_zero]
  have hinter_eq : ∀ T : Set (Finset (Fin N) × (Fin m → Fin k)),
      (subsetMeasure.prod (fixedCountWordMeasure M' hsum')) (T ∩ Supp) =
        (subsetMeasure.prod (fixedCountWordMeasure M' hsum')) T := by
    intro T
    have hsdiff : T \ Supp ⊆ Suppᶜ := fun x hx ↦ hx.2
    have hzero : (subsetMeasure.prod (fixedCountWordMeasure M' hsum')) (T \ Supp) = 0 :=
      measure_mono_null hsdiff hsupport
    have hsplit := measure_inter_add_sdiff₀
      (μ := subsetMeasure.prod (fixedCountWordMeasure M' hsum'))
      T (MeasurableSet.of_discrete (s := Supp)).nullMeasurableSet
    rw [hzero, add_zero] at hsplit
    exact hsplit
  by_cases hw : w ∈ fixedCountWords N (k + 1) M
  · have hA₀_card : (Finset.univ.filter fun i : Fin N ↦ w i ≠ Fin.last k).card = m := by
      have hw_last :
          (Finset.univ.filter fun i : Fin N ↦ w i = Fin.last k).card = M (Fin.last k) := by
        simpa [letterCount] using congrFun (mem_fixedCountWords.mp hw) (Fin.last k)
      have hcompl : (Finset.univ.filter fun i : Fin N ↦ w i ≠ Fin.last k) =
          (Finset.univ.filter fun i : Fin N ↦ w i = Fin.last k)ᶜ := by
        ext i; simp
      rw [hcompl, Finset.card_compl, Fintype.card_fin, hw_last]
    let A₀ : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ w i ≠ Fin.last k
    let e₀ := A₀.orderEmbOfFin hA₀_card
    let v₀ : Fin m → Fin k := fun j ↦
      ⟨(w (e₀ j)).val, by
        have hej : e₀ j ∈ A₀ := Finset.orderEmbOfFin_mem A₀ hA₀_card j
        have hne : w (e₀ j) ≠ Fin.last k := (Finset.mem_filter.mp hej).2
        have hlt : (w (e₀ j)).val < k + 1 := (w (e₀ j)).isLt
        have hne' : (w (e₀ j)).val ≠ k := fun heq ↦ hne (Fin.ext heq)
        omega⟩
    have hA₀_S : A₀ ∈ S := by
      rw [show S = Finset.univ.powersetCard m from rfl, Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, hA₀_card⟩
    have hv₀_fc : v₀ ∈ fixedCountWords m k M' := by
      rw [mem_fixedCountWords]
      ext c
      rw [letterCount]
      have hfc : (Finset.univ.filter fun j : Fin m ↦ v₀ j = c).card =
          (Finset.univ.filter fun i : Fin N ↦ w i = c.castSucc).card := by
        refine Finset.card_bij (fun j _ ↦ e₀ j) ?_ ?_ ?_
        · intro j hj
          rw [Finset.mem_filter] at hj ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          apply Fin.ext
          simpa [v₀] using congrArg Fin.val hj.2
        · intro j₁ _ j₂ _ heq
          exact e₀.injective heq
        · intro i hi
          rw [Finset.mem_filter] at hi
          have hiA : i ∈ A₀ := by
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            rw [hi.2]
            exact Fin.castSucc_ne_last c
          let j := (A₀.orderIsoOfFin hA₀_card).symm ⟨i, hiA⟩
          refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · have hej : e₀ j = i := by
              change ((A₀.orderIsoOfFin hA₀_card) j).1 = i
              simp [j]
            apply Fin.ext
            simp [v₀, hej, hi.2]
          · change ((A₀.orderIsoOfFin hA₀_card) j).1 = i
            simp [j]
      rw [hfc]
      exact congrFun (mem_fixedCountWords.mp hw) c.castSucc
    have h_eq : insertLastLetterWord A₀ v₀ = w := by
      rw [insertLastLetterWord_eq_iff w A₀ hA₀_card v₀]
      refine ⟨rfl, fun j ↦ ?_⟩
      apply Fin.ext
      rfl
    have hpre_sub : (fun p : Finset (Fin N) × (Fin m → Fin k) ↦
        insertLastLetterWord p.1 p.2) ⁻¹' {w} ∩ Supp = {(A₀, v₀)} := by
      ext ⟨A, v⟩
      simp only [Supp, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod,
        Finset.mem_coe, Prod.mk.injEq]
      constructor
      · rintro ⟨hins, hAS, hvfc⟩
        have hAcard : A.card = m :=
          (Finset.mem_powersetCard.mp (show A ∈ Finset.univ.powersetCard m from hAS)).2
        obtain ⟨rfl, hveq⟩ := (insertLastLetterWord_eq_iff w A hAcard v).mp hins
        refine ⟨rfl, ?_⟩
        ext j
        have hveqj : (v j).castSucc = w (A₀.orderEmbOfFin hAcard j) := hveq j
        have hv0j : (v₀ j).castSucc = w (e₀ j) := Fin.ext rfl
        have hcast : (v j).castSucc = (v₀ j).castSucc := hveqj.trans hv0j.symm
        exact congrArg Fin.val (Fin.castSucc_injective k hcast)
      · rintro ⟨rfl, rfl⟩
        exact ⟨h_eq, hA₀_S, hv₀_fc⟩
    have hmeas_pre : (subsetMeasure.prod (fixedCountWordMeasure M' hsum'))
        ((fun p : Finset (Fin N) × (Fin m → Fin k) ↦ insertLastLetterWord p.1 p.2) ⁻¹' {w}) =
        (subsetMeasure.prod (fixedCountWordMeasure M' hsum')) {(A₀, v₀)} := by
      rw [← hinter_eq, hpre_sub]
    rw [hmeas_pre, hprod_singleton A₀ v₀, ite_eq_left ⟨hA₀_S, hv₀_fc⟩,
      fixedCountWordMeasure_singleton hsum w, ite_eq_left hw]
  · have h_empty : ((fun p : Finset (Fin N) × (Fin m → Fin k) ↦
        insertLastLetterWord p.1 p.2) ⁻¹' {w}) ∩ Supp = ∅ := by
      ext ⟨A, v⟩
      simp only [Supp, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod,
        Finset.mem_coe, Set.mem_empty_iff_false, iff_false, not_and]
      intro hins hAS hvfc
      have hAcard : A.card = m :=
        (Finset.mem_powersetCard.mp (show A ∈ Finset.univ.powersetCard m from hAS)).2
      have hmem := insertLastLetterWord_mem_fixedCountWords M hsum hAcard hvfc
      rw [hins] at hmem
      exact hw hmem
    have hmeas_pre : (subsetMeasure.prod (fixedCountWordMeasure M' hsum'))
        ((fun p : Finset (Fin N) × (Fin m → Fin k) ↦
          insertLastLetterWord p.1 p.2) ⁻¹' {w}) = 0 := by
      rw [← hinter_eq, h_empty, measure_empty]
    rw [hmeas_pre, fixedCountWordMeasure_singleton hsum w, ite_eq_right hw]

end Equivalences

end Papers.arxiv_2112_14197

