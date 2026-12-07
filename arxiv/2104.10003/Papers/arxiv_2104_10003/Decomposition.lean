module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Lauziere, Ryan Christensen, Hari
   Shroff, Radu Balan, "An Exact Hypergraph Matching Algorithm for Nuclear Identification in
   Embryonic Caenorhabditis elegans", arXiv:2104.10003 (v3), https://arxiv.org/abs/2104.10003,
   DOI: https://doi.org/10.1371/journal.pone.0277343. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_10003.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hypergraphical Objective Decomposition (`arXiv:2104.10003v3`)

Formalizes Supporting Information *Hypergraphical Objective Decomposition* (Theorem 1) of
`arXiv:2104.10003v3` (`plos_latex_template.tex`, lines 677–894)
under standard Lean axioms: forward nested sums (Eq. (7)), reversed branch sums (Eq. (5) and
Theorem 1's `Ξ^{(d)}_m` display), branch hyperedge partition, single- and plural-branching
proofs (`single_branch_{three,four,succ}`, `plural_branch_{four,succ}`), Theorem 1
(`hypergraphObjective_decomposition{,_of_dvd,_matrix}`), `branchPartialCost`, and a `Fin 6`
witness (`witness{Dissimilarity,Embedding,_decomposition,_strictly_positive}`).
-/

public section

namespace Papers.arxiv_2104_10003

/-! ### 1. Branch Vertices and Explicit Iterated-Sum Equivalences -/

section IteratedSums

/-- Reference vertices in `Fin n₁` assigned at branch `m`: `(m - 1) * k ≤ i < m * k`. -/
def branchVertices (n₁ k m : ℕ) : Finset (Fin n₁) :=
  Finset.univ.filter fun i : Fin n₁ ↦ (m - 1) * k ≤ (i : ℕ) ∧ (i : ℕ) < m * k

theorem branchVertices_def (n₁ k m : ℕ) :
    branchVertices n₁ k m =
      Finset.univ.filter fun i : Fin n₁ ↦ (m - 1) * k ≤ (i : ℕ) ∧ (i : ℕ) < m * k := by rfl

@[simp, grind =]
theorem mem_branchVertices_iff {n₁ k m : ℕ} {i : Fin n₁} :
    i ∈ branchVertices n₁ k m ↔ (m - 1) * k ≤ (i : ℕ) ∧ (i : ℕ) < m * k := by
  simp [branchVertices]

/-- For single-branching (`k = 1`), branch `m` (`1 ≤ m ≤ n₁`) is `{⟨m - 1, _⟩}`. -/
theorem branchVertices_one {n₁ m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n₁) :
    branchVertices n₁ 1 m = {⟨m - 1, by omega⟩} := by
  ext i; simp only [mem_branchVertices_iff, mul_one, Finset.mem_singleton, Fin.ext_iff]; omega

private lemma strictMono_vec1 {α : Type*} [Preorder α] (a : α) : StrictMono ![a] :=
  fun x y hxy ↦ by fin_cases x; fin_cases y; cases hxy
private lemma strictMono_vec2_iff {α : Type*} [Preorder α] (a b : α) :
    StrictMono ![a, b] ↔ a < b := by
  rw [Fin.strictMono_iff_lt_succ]; exact ⟨fun h ↦ h 0, fun h i ↦ by fin_cases i; exact h⟩
private lemma strictMono_vec3_iff {α : Type*} [Preorder α] (a b c : α) :
    StrictMono ![a, b, c] ↔ a < b ∧ b < c := by
  rw [Fin.strictMono_iff_lt_succ]
  exact ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ i ↦ by fin_cases i <;> assumption⟩
private lemma strictMono_vec4_iff {α : Type*} [Preorder α] (a b c d : α) :
    StrictMono ![a, b, c, d] ↔ a < b ∧ b < c ∧ c < d := by
  rw [Fin.strictMono_iff_lt_succ]
  exact ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma comp_vec1 {α β : Type*} (f : α → β) (a : α) :
    f ∘ ![a] = ![f a] := funext fun r ↦ by fin_cases r; rfl
private lemma comp_vec2 {α β : Type*} (f : α → β) (a b : α) :
    f ∘ ![a, b] = ![f a, f b] := funext fun r ↦ by fin_cases r <;> rfl
private lemma comp_vec3 {α β : Type*} (f : α → β) (a b c : α) :
    f ∘ ![a, b, c] = ![f a, f b, f c] := funext fun r ↦ by fin_cases r <;> rfl
private lemma comp_vec4 {α β : Type*} (f : α → β) (a b c d : α) :
    f ∘ ![a, b, c, d] = ![f a, f b, f c, f d] := funext fun r ↦ by fin_cases r <;> rfl

private lemma sum_fin_succ {α : Type*} [Fintype α] {d : ℕ} (g : (Fin (d + 1) → α) → ℝ) :
    ∑ l : Fin (d + 1) → α, g l = ∑ a : α, ∑ l' : Fin d → α, g (Fin.cons a l') := by
  conv_rhs => rw [Finset.sum_sigma']
  refine (Finset.sum_bij (fun p _ ↦ Fin.cons p.1 p.2) (fun _ _ ↦ Finset.mem_univ _)
    ?_ ?_ fun _ _ ↦ rfl).symm
  · intro _ _ _ _ h; exact Sigma.ext (congr_fun h 0) (heq_of_eq (funext fun r ↦ congr_fun h r.succ))
  · intro l _; exact ⟨⟨l 0, Fin.tail l⟩, Finset.mem_univ _, Fin.cons_self_tail l⟩
private lemma sum_fin0 {α : Type*} [Fintype α] (g : (Fin 0 → α) → ℝ) :
    ∑ l : Fin 0 → α, g l = g finZeroElim := by
  rw [Finset.univ_unique, Finset.sum_singleton]; exact congrArg g (Subsingleton.elim _ _)
private lemma sum_fin1 {α : Type*} [Fintype α] (g : (Fin 1 → α) → ℝ) :
    ∑ l : Fin 1 → α, g l = ∑ a : α, g ![a] := by
  rw [sum_fin_succ]; exact Finset.sum_congr rfl fun _ _ ↦ sum_fin0 _
private lemma sum_fin2 {α : Type*} [Fintype α] (g : (Fin 2 → α) → ℝ) :
    ∑ l : Fin 2 → α, g l = ∑ a : α, ∑ b : α, g ![a, b] := by
  rw [sum_fin_succ]; exact Finset.sum_congr rfl fun _ _ ↦ sum_fin1 _
private lemma sum_fin3 {α : Type*} [Fintype α] (g : (Fin 3 → α) → ℝ) :
    ∑ l : Fin 3 → α, g l = ∑ a : α, ∑ b : α, ∑ c : α, g ![a, b, c] := by
  rw [sum_fin_succ]; exact Finset.sum_congr rfl fun _ _ ↦ sum_fin2 _
private lemma sum_fin4 {α : Type*} [Fintype α] (g : (Fin 4 → α) → ℝ) :
    ∑ l : Fin 4 → α, g l = ∑ a : α, ∑ b : α, ∑ c : α, ∑ d : α, g ![a, b, c, d] := by
  rw [sum_fin_succ]; exact Finset.sum_congr rfl fun _ _ ↦ sum_fin3 _
private lemma sum_sigma_three {α : Type*} (s : Finset α) (t₁ t₂ : α → Finset α)
    (f : α → α → α → ℝ) : (∑ a ∈ s, ∑ b ∈ t₁ a, ∑ c ∈ t₂ b, f a b c) =
      ∑ p ∈ s.sigma (fun a ↦ (t₁ a).sigma t₂), f p.1 p.2.1 p.2.2 := by
  rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_sigma' (t₁ a) t₂ (f a), Finset.sum_sigma']
private lemma sum_sigma_four {α : Type*} (s : Finset α) (t₁ t₂ t₃ : α → Finset α)
    (f : α → α → α → α → ℝ) :
    (∑ a ∈ s, ∑ b ∈ t₁ a, ∑ c ∈ t₂ b, ∑ d ∈ t₃ c, f a b c d) =
      ∑ p ∈ s.sigma (fun a ↦ (t₁ a).sigma (fun b ↦ (t₂ b).sigma t₃)),
        f p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  rw [Finset.sum_congr rfl fun a _ ↦ sum_sigma_three (t₁ a) t₂ t₃ (f a), Finset.sum_sigma']

/-- Summation over `strictMonoTuples 1 n₁` reduces to a single sum over `Fin n₁`. -/
theorem sum_strictMonoTuples_one (n₁ : ℕ) (g : (Fin 1 → Fin n₁) → ℝ) :
    ∑ l ∈ strictMonoTuples 1 n₁, g l = ∑ i₁ : Fin n₁, g ![i₁] := by
  refine (Finset.sum_bij (fun i₁ _ ↦ ![i₁])
    (fun i₁ _ ↦ mem_strictMonoTuples_iff.mpr (strictMono_vec1 i₁))
    ?_ ?_ fun _ _ ↦ rfl).symm
  · intro _ _ _ _ h; exact congr_fun h 0
  · intro l _; exact ⟨l 0, Finset.mem_univ _, by ext r; fin_cases r; rfl⟩

/-- Summation over `strictMonoTuples 2 n₁` equals `∑ i₁, ∑ i₂ > i₁`. -/
theorem sum_strictMonoTuples_two (n₁ : ℕ) (g : (Fin 2 → Fin n₁) → ℝ) :
    ∑ l ∈ strictMonoTuples 2 n₁, g l =
      ∑ i₁ : Fin n₁, ∑ i₂ ∈ Finset.univ.filter (fun i₂ ↦ i₁ < i₂), g ![i₁, i₂] := by
  conv_rhs => rw [Finset.sum_sigma']
  refine (Finset.sum_bij (fun p _ ↦ ![p.1, p.2]) ?_ ?_ ?_ fun _ _ ↦ rfl).symm
  · intro p hp; simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
    exact mem_strictMonoTuples_iff.mpr ((strictMono_vec2_iff p.1 p.2).mpr hp)
  · intro _ _ _ _ h; exact Sigma.ext (congr_fun h 0) (heq_of_eq (congr_fun h 1))
  · intro l hl; have hl' : l = ![l 0, l 1] := by ext r; fin_cases r <;> rfl
    exact ⟨⟨l 0, l 1⟩, by
      simp [(strictMono_vec2_iff (l 0) (l 1)).mp (hl' ▸ mem_strictMonoTuples_iff.mp hl)], hl'.symm⟩

/-- Summation over `strictMonoTuples 3 n₁` equals `∑ i₁, ∑ i₂ > i₁, ∑ i₃ > i₂`. -/
theorem sum_strictMonoTuples_three (n₁ : ℕ) (g : (Fin 3 → Fin n₁) → ℝ) :
    ∑ l ∈ strictMonoTuples 3 n₁, g l =
      ∑ i₁ : Fin n₁, ∑ i₂ ∈ Finset.univ.filter (fun i₂ ↦ i₁ < i₂),
        ∑ i₃ ∈ Finset.univ.filter (fun i₃ ↦ i₂ < i₃), g ![i₁, i₂, i₃] := by
  rw [sum_sigma_three]
  refine (Finset.sum_bij (fun p _ ↦ ![p.1, p.2.1, p.2.2]) ?_ ?_ ?_ fun _ _ ↦ rfl).symm
  · intro p hp; simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
    exact mem_strictMonoTuples_iff.mpr ((strictMono_vec3_iff p.1 p.2.1 p.2.2).mpr hp)
  · rintro ⟨_, ⟨_, _⟩⟩ _ ⟨_, ⟨_, _⟩⟩ _ h
    cases congr_fun h 0; cases congr_fun h 1; cases congr_fun h 2; rfl
  · intro l hl; have hl' : l = ![l 0, l 1, l 2] := by ext r; fin_cases r <;> rfl
    exact ⟨⟨l 0, ⟨l 1, l 2⟩⟩, by
      simp [(strictMono_vec3_iff (l 0) (l 1) (l 2)).mp (hl' ▸ mem_strictMonoTuples_iff.mp hl)],
      hl'.symm⟩

/-- Summation over `strictMonoTuples 4 n₁` equals `∑ i₁, ∑ i₂ > i₁, ∑ i₃ > i₂, ∑ i₄ > i₃`. -/
theorem sum_strictMonoTuples_four (n₁ : ℕ) (g : (Fin 4 → Fin n₁) → ℝ) :
    ∑ l ∈ strictMonoTuples 4 n₁, g l =
      ∑ i₁ : Fin n₁, ∑ i₂ ∈ Finset.univ.filter (fun i₂ ↦ i₁ < i₂),
        ∑ i₃ ∈ Finset.univ.filter (fun i₃ ↦ i₂ < i₃),
          ∑ i₄ ∈ Finset.univ.filter (fun i₄ ↦ i₃ < i₄), g ![i₁, i₂, i₃, i₄] := by
  rw [sum_sigma_four]
  refine (Finset.sum_bij (fun p _ ↦ ![p.1, p.2.1, p.2.2.1, p.2.2.2]) ?_ ?_ ?_ fun _ _ ↦ rfl).symm
  · intro p hp; simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
    exact mem_strictMonoTuples_iff.mpr ((strictMono_vec4_iff _ _ _ _).mpr ⟨hp.1, hp.2.1, hp.2.2⟩)
  · rintro ⟨_, ⟨_, ⟨_, _⟩⟩⟩ _ ⟨_, ⟨_, ⟨_, _⟩⟩⟩ _ h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := And.intro (congr_fun h 0)
      (And.intro (congr_fun h 1) (And.intro (congr_fun h 2) (congr_fun h 3))); rfl
  · intro l hl; have hl' : l = ![l 0, l 1, l 2, l 3] := by ext r; fin_cases r <;> rfl
    exact ⟨⟨l 0, ⟨l 1, ⟨l 2, l 3⟩⟩⟩, by
      simp [(strictMono_vec4_iff (l 0) (l 1) (l 2) (l 3)).mp
        (hl' ▸ mem_strictMonoTuples_iff.mp hl)], hl'.symm⟩

/-- Explicit iterated-sum form of `degreeObjective Z 1 X`. -/
theorem degreeObjective_one_eq_sum {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂)
    (X : Matrix (Fin n₁) (Fin n₂) ℝ) :
    degreeObjective Z 1 X = ∑ i₁ : Fin n₁, ∑ j₁ : Fin n₂, Z 1 ![i₁] ![j₁] * X i₁ j₁ := by
  rw [degreeObjective_apply, sum_strictMonoTuples_one]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [sum_fin1]; simp

/-- Explicit sum form of `degreeObjective Z 1 (embeddingToMatrix σ)`. -/
theorem degreeObjective_one_embeddingToMatrix {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂)
    (σ : Fin n₁ ↪ Fin n₂) :
    degreeObjective Z 1 (embeddingToMatrix σ) = ∑ i₁ : Fin n₁, Z 1 ![i₁] ![σ i₁] := by
  rw [degreeObjective_embeddingToMatrix, sum_strictMonoTuples_one]; simp_rw [comp_vec1]

/-- Explicit interleaved iterated-sum form of `degreeObjective Z 2 X`. -/
theorem degreeObjective_two_eq_sum {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂)
    (X : Matrix (Fin n₁) (Fin n₂) ℝ) :
    degreeObjective Z 2 X =
      ∑ i₁ : Fin n₁, ∑ j₁ : Fin n₂,
        ∑ i₂ ∈ Finset.univ.filter (fun i₂ ↦ i₁ < i₂), ∑ j₂ : Fin n₂,
          Z 2 ![i₁, i₂] ![j₁, j₂] * X i₁ j₁ * X i₂ j₂ := by
  have hp (a b : Fin n₁) (x y : Fin n₂) :
      ∏ r : Fin 2, X (![a, b] r) (![x, y] r) = X a x * X b y := by simp [Fin.prod_univ_two]
  rw [degreeObjective_apply, sum_strictMonoTuples_two]; simp_rw [sum_fin2, hp, mul_assoc]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- Explicit iterated-sum form of `degreeObjective Z 2 (embeddingToMatrix σ)`. -/
theorem degreeObjective_two_embeddingToMatrix {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂)
    (σ : Fin n₁ ↪ Fin n₂) :
    degreeObjective Z 2 (embeddingToMatrix σ) =
      ∑ i₁ : Fin n₁, ∑ i₂ ∈ Finset.univ.filter (fun i₂ ↦ i₁ < i₂),
        Z 2 ![i₁, i₂] ![σ i₁, σ i₂] := by
  rw [degreeObjective_embeddingToMatrix, sum_strictMonoTuples_two]; simp_rw [comp_vec2]

/-- Explicit interleaved iterated-sum form of `degreeObjective Z 3 X`. -/
theorem degreeObjective_three_eq_sum {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂)
    (X : Matrix (Fin n₁) (Fin n₂) ℝ) :
    degreeObjective Z 3 X =
      ∑ i₁ : Fin n₁, ∑ j₁ : Fin n₂,
        ∑ i₂ ∈ Finset.univ.filter (fun i₂ ↦ i₁ < i₂), ∑ j₂ : Fin n₂,
          ∑ i₃ ∈ Finset.univ.filter (fun i₃ ↦ i₂ < i₃), ∑ j₃ : Fin n₂,
            Z 3 ![i₁, i₂, i₃] ![j₁, j₂, j₃] * X i₁ j₁ * X i₂ j₂ * X i₃ j₃ := by
  have hp (a b c : Fin n₁) (x y z : Fin n₂) :
      ∏ r : Fin 3, X (![a, b, c] r) (![x, y, z] r) = X a x * X b y * X c z := by
    simp [Fin.prod_univ_three, mul_assoc]
  rw [degreeObjective_apply, sum_strictMonoTuples_three]; simp_rw [sum_fin3, hp, mul_assoc]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- Explicit iterated-sum form of `degreeObjective Z 3 (embeddingToMatrix σ)`. -/
theorem degreeObjective_three_embeddingToMatrix {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂)
    (σ : Fin n₁ ↪ Fin n₂) :
    degreeObjective Z 3 (embeddingToMatrix σ) =
      ∑ i₁ : Fin n₁, ∑ i₂ ∈ Finset.univ.filter (fun i₂ ↦ i₁ < i₂),
        ∑ i₃ ∈ Finset.univ.filter (fun i₃ ↦ i₂ < i₃),
          Z 3 ![i₁, i₂, i₃] ![σ i₁, σ i₂, σ i₃] := by
  rw [degreeObjective_embeddingToMatrix, sum_strictMonoTuples_three]; simp_rw [comp_vec3]

/-- Explicit interleaved iterated-sum form of `degreeObjective Z 4 X`. -/
theorem degreeObjective_four_eq_sum {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂)
    (X : Matrix (Fin n₁) (Fin n₂) ℝ) :
    degreeObjective Z 4 X =
      ∑ i₁ : Fin n₁, ∑ j₁ : Fin n₂,
        ∑ i₂ ∈ Finset.univ.filter (fun i₂ ↦ i₁ < i₂), ∑ j₂ : Fin n₂,
          ∑ i₃ ∈ Finset.univ.filter (fun i₃ ↦ i₂ < i₃), ∑ j₃ : Fin n₂,
            ∑ i₄ ∈ Finset.univ.filter (fun i₄ ↦ i₃ < i₄), ∑ j₄ : Fin n₂,
              Z 4 ![i₁, i₂, i₃, i₄] ![j₁, j₂, j₃, j₄] * X i₁ j₁ * X i₂ j₂ * X i₃ j₃ *
                X i₄ j₄ := by
  have hp (a b c d : Fin n₁) (w x y z : Fin n₂) :
      ∏ r : Fin 4, X (![a, b, c, d] r) (![w, x, y, z] r) = X a w * X b x * X c y * X d z := by
    simp [Fin.prod_univ_four, mul_assoc]
  rw [degreeObjective_apply, sum_strictMonoTuples_four]; simp_rw [sum_fin4, hp, mul_assoc]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm,
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- Explicit iterated-sum form of `degreeObjective Z 4 (embeddingToMatrix σ)`. -/
theorem degreeObjective_four_embeddingToMatrix {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂)
    (σ : Fin n₁ ↪ Fin n₂) :
    degreeObjective Z 4 (embeddingToMatrix σ) =
      ∑ i₁ : Fin n₁, ∑ i₂ ∈ Finset.univ.filter (fun i₂ ↦ i₁ < i₂),
        ∑ i₃ ∈ Finset.univ.filter (fun i₃ ↦ i₂ < i₃),
          ∑ i₄ ∈ Finset.univ.filter (fun i₄ ↦ i₃ < i₄),
            Z 4 ![i₁, i₂, i₃, i₄] ![σ i₁, σ i₂, σ i₃, σ i₄] := by
  rw [degreeObjective_embeddingToMatrix, sum_strictMonoTuples_four]; simp_rw [comp_vec4]

/-- Explicit sum form of `branchDegreeCost Z k m 1 φ`. -/
theorem branchDegreeCost_one_eq_sum {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂) (k m : ℕ)
    (φ : Fin n₁ → Fin n₂) :
    branchDegreeCost Z k m 1 φ = ∑ i₁ ∈ branchVertices n₁ k m, Z 1 ![i₁] ![φ i₁] := by
  rw [branchDegreeCost_apply]
  refine (Finset.sum_bij (fun i₁ _ ↦ ![i₁])
    (fun _ hi₁ ↦ mem_branchHyperedges_iff.mpr ⟨strictMono_vec1 _, Nat.zero_lt_one,
      mem_branchVertices_iff.mp hi₁⟩) ?_ ?_ fun i₁ _ ↦ by rw [comp_vec1]).symm
  · intro _ _ _ _ h; exact congr_fun h 0
  · intro l hl; rcases mem_branchHyperedges_iff.mp hl with ⟨_, _, hlo, hhi⟩
    exact ⟨l 0, mem_branchVertices_iff.mpr ⟨hlo, hhi⟩, by ext r; fin_cases r; rfl⟩

/-- Reversed iterated-sum form of `branchDegreeCost Z k m 2 φ`. -/
theorem branchDegreeCost_two_eq_sum {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂) (k m : ℕ)
    (φ : Fin n₁ → Fin n₂) :
    branchDegreeCost Z k m 2 φ =
      ∑ i₂ ∈ branchVertices n₁ k m,
        ∑ i₁ ∈ Finset.univ.filter (fun i₁ ↦ i₁ < i₂), Z 2 ![i₁, i₂] ![φ i₁, φ i₂] := by
  rw [branchDegreeCost_apply]; conv_rhs => rw [Finset.sum_sigma']
  refine (Finset.sum_bij (fun p _ ↦ ![p.2, p.1]) ?_ ?_ ?_ fun p _ ↦ by rw [comp_vec2]).symm
  · intro p hp; simp only [Finset.mem_sigma, mem_branchVertices_iff, Finset.mem_filter,
      Finset.mem_univ, true_and] at hp
    have h1 : ![p.2, p.1] ⟨2 - 1, Nat.sub_lt (by decide) Nat.zero_lt_one⟩ = p.1 := rfl
    exact mem_branchHyperedges_iff.mpr ⟨(strictMono_vec2_iff p.2 p.1).mpr hp.2, by omega, h1 ▸ hp.1⟩
  · intro _ _ _ _ h; exact Sigma.ext (congr_fun h 1) (heq_of_eq (congr_fun h 0))
  · intro l hl; rcases mem_branchHyperedges_iff.mp hl with ⟨hmono, _, hlo, hhi⟩
    have hl' : l = ![l 0, l 1] := by ext r; fin_cases r <;> rfl
    have h1 : l ⟨2 - 1, by decide⟩ = l 1 := rfl
    rw [h1] at hlo hhi
    exact ⟨⟨l 1, l 0⟩, by
      simp [(strictMono_vec2_iff (l 0) (l 1)).mp (hl' ▸ hmono), hlo, hhi], hl'.symm⟩

/-- Reversed iterated-sum form of `branchDegreeCost Z k m 3 φ`. -/
theorem branchDegreeCost_three_eq_sum {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂) (k m : ℕ)
    (φ : Fin n₁ → Fin n₂) :
    branchDegreeCost Z k m 3 φ =
      ∑ i₃ ∈ branchVertices n₁ k m,
        ∑ i₂ ∈ Finset.univ.filter (fun i₂ ↦ i₂ < i₃),
          ∑ i₁ ∈ Finset.univ.filter (fun i₁ ↦ i₁ < i₂),
            Z 3 ![i₁, i₂, i₃] ![φ i₁, φ i₂, φ i₃] := by
  rw [branchDegreeCost_apply, sum_sigma_three]
  refine (Finset.sum_bij (fun p _ ↦ ![p.2.2, p.2.1, p.1]) ?_ ?_ ?_
    fun p _ ↦ by rw [comp_vec3]).symm
  · intro p hp; simp only [Finset.mem_sigma, mem_branchVertices_iff, Finset.mem_filter,
      Finset.mem_univ, true_and] at hp
    have h2 : ![p.2.2, p.2.1, p.1] ⟨3 - 1, Nat.sub_lt (by decide) Nat.zero_lt_one⟩ = p.1 := rfl
    exact mem_branchHyperedges_iff.mpr
      ⟨(strictMono_vec3_iff p.2.2 p.2.1 p.1).mpr ⟨hp.2.2, hp.2.1⟩, by omega, h2 ▸ hp.1⟩
  · rintro ⟨_, ⟨_, _⟩⟩ _ ⟨_, ⟨_, _⟩⟩ _ h
    cases congr_fun h 0; cases congr_fun h 1; cases congr_fun h 2; rfl
  · intro l hl; rcases mem_branchHyperedges_iff.mp hl with ⟨hmono, _, hlo, hhi⟩
    have hl' : l = ![l 0, l 1, l 2] := by ext r; fin_cases r <;> rfl
    have hlt := (strictMono_vec3_iff (l 0) (l 1) (l 2)).mp (hl' ▸ hmono)
    have h2 : l ⟨3 - 1, by decide⟩ = l 2 := rfl
    rw [h2] at hlo hhi; exact ⟨⟨l 2, ⟨l 1, l 0⟩⟩, by simp [hlt.1, hlt.2, hlo, hhi], hl'.symm⟩

/-- Explicit single-branching formula for `selectionRule1` when `0 < n₁`. -/
theorem selectionRule1_single {n₁ n₂ : ℕ} (hn : 0 < n₁) (Z : DissimilarityFamily n₁ n₂)
    (φ : Fin n₁ → Fin n₂) : selectionRule1 Z 1 φ = Z 1 ![⟨0, hn⟩] ![φ ⟨0, hn⟩] := by
  rw [selectionRule1_apply, Finset.Icc_self, Finset.sum_singleton, branchDegreeCost_one_eq_sum,
    branchVertices_one (le_refl 1) hn, Finset.sum_singleton]

/-- Explicit single-branching formula for `selectionRule Z 1 m` when `2 ≤ m ≤ n₁`. -/
theorem selectionRule_single_of_two_le {n₁ n₂ m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n₁)
    (Z : DissimilarityFamily n₁ n₂) (φ : Fin n₁ → Fin n₂) :
    selectionRule Z 1 m φ = Z 1 ![⟨m - 1, by omega⟩] ![φ ⟨m - 1, by omega⟩] +
      ∑ i₁ ∈ Finset.univ.filter (fun i₁ : Fin n₁ ↦ i₁ < ⟨m - 1, by omega⟩),
        Z 2 ![i₁, ⟨m - 1, by omega⟩] ![φ i₁, φ ⟨m - 1, by omega⟩] := by
  rw [selectionRule_of_two_le Z 1 hm φ, mul_one,
    show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide, Finset.sum_pair (by decide),
    branchDegreeCost_one_eq_sum, branchDegreeCost_two_eq_sum, branchVertices_one (by omega) hmn,
    Finset.sum_singleton, Finset.sum_singleton]

end IteratedSums

/-! ### 2. Hyperedge Branch Partition and Prefix Restriction -/

section BranchPartition

private lemma icc_insert_succ {a m : ℕ} (ha : a ≤ m + 1) :
    Finset.Icc a (m + 1) = insert (m + 1) (Finset.Icc a m) := by
  ext p; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
private lemma icc_union_split {a b c : ℕ} (hab : a ≤ b + 1) (hbc : b ≤ c) :
    Finset.Icc a c = Finset.Icc a b ∪ Finset.Icc (b + 1) c := by
  ext d; simp only [Finset.mem_Icc, Finset.mem_union]; omega
private lemma icc_disjoint {a b c d : ℕ} (hbc : b < c) :
    Disjoint (Finset.Icc a b) (Finset.Icc c d) := by
  rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega

/-- Every hyperedge resolved at branch `m` is a strictly increasing `d`-tuple in `Fin n₁`. -/
theorem branchHyperedges_subset_strictMonoTuples (n₁ k m d : ℕ) :
    branchHyperedges n₁ k m d ⊆ strictMonoTuples d n₁ :=
  fun _ hl ↦ mem_strictMonoTuples_iff.mpr (mem_branchHyperedges_iff.mp hl).1

/-- Whenever `0 < d`, `0 < k`, and `n₁ ≤ M * k`, `branchHyperedges n₁ k m d` partitions
`strictMonoTuples d n₁` across `1 ≤ m ≤ M`. -/
theorem strictMonoTuples_eq_biUnion_branchHyperedges {n₁ k M d : ℕ}
    (hd : 0 < d) (hk : 0 < k) (hn : n₁ ≤ M * k) :
    strictMonoTuples d n₁ = (Finset.Icc 1 M).biUnion (fun m ↦ branchHyperedges n₁ k m d) := by
  ext l; simp only [mem_strictMonoTuples_iff, Finset.mem_biUnion, Finset.mem_Icc,
    mem_branchHyperedges_iff]
  refine ⟨fun hl ↦ ?_, fun ⟨_, _, hl, _⟩ ↦ hl⟩
  let last : Fin d := ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩
  let v : ℕ := (l last : ℕ)
  have hhi : v < (v / k + 1) * k := by
    have h1 := Nat.div_add_mod v k; have h2 := Nat.mod_lt v hk
    have h3 : (v / k + 1) * k = k * (v / k) + k := by ring
    omega
  exact ⟨v / k + 1, ⟨Nat.succ_le_succ (Nat.zero_le _),
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact lt_of_lt_of_le (l last).isLt hn)⟩,
    hl, hd, by rw [Nat.add_sub_cancel, Nat.mul_comm]; exact Nat.mul_div_le v k, hhi⟩

/-- Sum of degree-`d` branch costs across `1 ≤ m ≤ M` over `strictMonoTuples d n₁`. -/
theorem sum_branchDegreeCost_eq_sum_strictMonoTuples {n₁ n₂ k M d : ℕ}
    (hd : 0 < d) (hk : 0 < k) (hn : n₁ ≤ M * k)
    (Z : DissimilarityFamily n₁ n₂) (φ : Fin n₁ → Fin n₂) :
    ∑ m ∈ Finset.Icc 1 M, branchDegreeCost Z k m d φ =
      ∑ l ∈ strictMonoTuples d n₁, Z d l (φ ∘ l) := by
  simp only [branchDegreeCost_apply]
  rw [← Finset.sum_biUnion fun _ _ _ _ hne ↦ disjoint_branchHyperedges hne,
    ← strictMonoTuples_eq_biUnion_branchHyperedges hd hk hn]

/-- Sum of degree-`d` branch costs across `1 ≤ m ≤ M` equals `degreeObjective Z d`. -/
theorem sum_branchDegreeCost_eq_degreeObjective {n₁ n₂ k M d : ℕ}
    (hd : 0 < d) (hk : 0 < k) (hn : n₁ ≤ M * k)
    (Z : DissimilarityFamily n₁ n₂) (σ : Fin n₁ ↪ Fin n₂) :
    ∑ m ∈ Finset.Icc 1 M, branchDegreeCost Z k m d σ =
      degreeObjective Z d (embeddingToMatrix σ) := by
  rw [degreeObjective_embeddingToMatrix]
  exact sum_branchDegreeCost_eq_sum_strictMonoTuples hd hk hn Z σ

/-- Restriction of a dissimilarity family on `Fin n₁` to the prefix `Fin m` (`m ≤ n₁`). -/
def restrictDissimilarity {n₁ n₂ m : ℕ} (Z : DissimilarityFamily n₁ n₂) (hm : m ≤ n₁) :
    DissimilarityFamily m n₂ := fun d l l' ↦ Z d (Fin.castLE hm ∘ l) l'

theorem restrictDissimilarity_def {n₁ n₂ m : ℕ} (Z : DissimilarityFamily n₁ n₂) (hm : m ≤ n₁) :
    restrictDissimilarity Z hm = fun d l l' ↦ Z d (Fin.castLE hm ∘ l) l' := by rfl

@[simp, grind =]
theorem restrictDissimilarity_apply {n₁ n₂ m : ℕ} (Z : DissimilarityFamily n₁ n₂) (hm : m ≤ n₁)
    (d : ℕ) (l : Fin d → Fin m) (l' : Fin d → Fin n₂) :
    restrictDissimilarity Z hm d l l' = Z d (Fin.castLE hm ∘ l) l' := by rfl

private lemma branchDegreeCost_restrictDissimilarity {n₁ n₂ m k p d : ℕ} (hm : m ≤ n₁)
    (hp : p * k ≤ m) (Z : DissimilarityFamily n₁ n₂) (φ : Fin n₁ → Fin n₂) :
    branchDegreeCost (restrictDissimilarity Z hm) k p d (φ ∘ Fin.castLE hm) =
      branchDegreeCost Z k p d φ := by
  simp only [branchDegreeCost_apply, restrictDissimilarity_apply]
  refine Finset.sum_bij (fun l _ ↦ Fin.castLE hm ∘ l) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro l hl; rcases mem_branchHyperedges_iff.mp hl with ⟨hmono, hd, hlo, hhi⟩
    exact mem_branchHyperedges_iff.mpr ⟨(Fin.strictMono_castLE hm).comp hmono, hd, hlo, hhi⟩
  · intro _ _ _ _ h; ext r; exact congr_arg (Fin.val : Fin n₁ → ℕ) (congr_fun h r)
  · intro l hl; rcases mem_branchHyperedges_iff.mp hl with ⟨hmono, hd, hlo, hhi⟩
    have hc : ∀ r, (l r : ℕ) < m := fun r ↦ lt_of_lt_of_le (branchHyperedges_coord_lt hl r)
      (by rw [assignedPrefixLen_apply]; exact le_trans (min_le_left _ _) hp)
    exact ⟨fun r ↦ ⟨(l r : ℕ), hc r⟩, mem_branchHyperedges_iff.mpr
      ⟨fun _ _ hab ↦ Fin.lt_def.mpr (hmono hab), hd, hlo, hhi⟩, by ext r; rfl⟩

private lemma selectionRule_restrict_emb {n₁ n₂ m k p : ℕ} (hm : m ≤ n₁) (hp : p * k ≤ m)
    (Z : DissimilarityFamily n₁ n₂) (σ : Fin n₁ ↪ Fin n₂) :
    selectionRule (restrictDissimilarity Z hm) k p ((Fin.castLEEmb hm).trans σ) =
      selectionRule Z k p σ := by
  rcases Nat.eq_zero_or_pos p with rfl | hp0
  · simp
  · rw [selectionRule_eq_sum_Icc_two_mul _ k hp0, selectionRule_eq_sum_Icc_two_mul _ k hp0]
    exact Finset.sum_congr rfl fun d _ ↦ branchDegreeCost_restrictDissimilarity hm hp Z σ

private lemma aggregationRule_restrict_emb {n₁ n₂ m k p : ℕ} (hm : m ≤ n₁) (hp : p * k ≤ m)
    (Z : DissimilarityFamily n₁ n₂) (σ : Fin n₁ ↪ Fin n₂) :
    aggregationRule (restrictDissimilarity Z hm) k p ((Fin.castLEEmb hm).trans σ) =
      aggregationRule Z k p σ := by
  rw [aggregationRule_apply, aggregationRule_apply]
  exact Finset.sum_congr rfl fun d _ ↦ branchDegreeCost_restrictDissimilarity hm hp Z σ

private lemma sum_prefix_rules_restrict {n₁ n₂ m' m k : ℕ} (hm' : m' = m * k) (hle : m' ≤ n₁)
    (Z : DissimilarityFamily n₁ n₂) (σ : Fin n₁ ↪ Fin n₂) :
    (∑ p ∈ Finset.Icc 1 m,
        selectionRule (restrictDissimilarity Z hle) k p ((Fin.castLEEmb hle).trans σ)) +
      (∑ p ∈ Finset.Icc 3 m,
        aggregationRule (restrictDissimilarity Z hle) k p ((Fin.castLEEmb hle).trans σ)) =
      (∑ p ∈ Finset.Icc 1 m, selectionRule Z k p σ) +
        ∑ p ∈ Finset.Icc 3 m, aggregationRule Z k p σ := by
  congr 1 <;> refine Finset.sum_congr rfl fun p hp ↦ ?_
  · exact selectionRule_restrict_emb hle
      (hm' ▸ Nat.mul_le_mul_right k (Finset.mem_Icc.mp hp).2) Z σ
  · exact aggregationRule_restrict_emb hle
      (hm' ▸ Nat.mul_le_mul_right k (Finset.mem_Icc.mp hp).2) Z σ

private lemma degreeObjective_restrict_add_branchDegreeCost {n₁ m' m k n₂ d : ℕ} (hk : 0 < k)
    (hd : 0 < d) (hm' : m' = m * k) (hle : m' ≤ n₁) (hn : n₁ ≤ (m + 1) * k)
    (Z : DissimilarityFamily n₁ n₂) (σ : Fin n₁ ↪ Fin n₂) :
    degreeObjective (restrictDissimilarity Z hle) d
        (embeddingToMatrix ((Fin.castLEEmb hle).trans σ)) +
      branchDegreeCost Z k (m + 1) d σ = degreeObjective Z d (embeddingToMatrix σ) := by
  have h1 : degreeObjective (restrictDissimilarity Z hle) d
      (embeddingToMatrix ((Fin.castLEEmb hle).trans σ)) =
      ∑ p ∈ Finset.Icc 1 m, branchDegreeCost Z k p d σ := by
    rw [← sum_branchDegreeCost_eq_degreeObjective hd hk (le_of_eq hm')]
    exact Finset.sum_congr rfl fun p hp ↦ branchDegreeCost_restrictDissimilarity hle
      (hm' ▸ Nat.mul_le_mul_right k (Finset.mem_Icc.mp hp).2) Z σ
  rw [h1, ← sum_branchDegreeCost_eq_degreeObjective hd hk hn Z σ,
    icc_insert_succ (by omega), Finset.sum_insert (by simp), add_comm]

private lemma branchDegreeCost_top_eq_degreeObjective {n₁ n₂ m k d : ℕ} (hk : 0 < k)
    (hd : m * k < d) (hn : n₁ ≤ (m + 1) * k) (Z : DissimilarityFamily n₁ n₂)
    (σ : Fin n₁ ↪ Fin n₂) :
    branchDegreeCost Z k (m + 1) d σ = degreeObjective Z d (embeddingToMatrix σ) := by
  have hsum := sum_branchDegreeCost_eq_degreeObjective (n₁ := n₁) (k := k) (M := m + 1) (d := d)
    (by omega) hk hn Z σ
  rw [icc_insert_succ (by omega), Finset.sum_insert (by simp)] at hsum
  have hzero : ∑ p ∈ Finset.Icc 1 m, branchDegreeCost Z k p d σ = 0 :=
    Finset.sum_eq_zero fun _ hp ↦ branchDegreeCost_eq_zero_of_gt Z
      (by have := Nat.mul_le_mul_right k (Finset.mem_Icc.mp hp).2; omega) σ
  rwa [hzero, add_zero] at hsum

private lemma selection_add_aggregation_eq_sum {n₁ n₂ k m N : ℕ} (hm : 1 ≤ m)
    (hN2 : 2 * k ≤ N) (hNm : m * k ≤ N) (Z : DissimilarityFamily n₁ n₂) (φ : Fin n₁ → Fin n₂) :
    selectionRule Z k m φ + aggregationRule Z k m φ =
      ∑ d ∈ Finset.Icc 1 N, branchDegreeCost Z k m d φ := by
  rw [selectionRule_eq_sum_Icc_two_mul Z k hm φ, aggregationRule_apply,
    ← Finset.sum_union (icc_disjoint (by omega))]
  refine Finset.sum_subset (fun d hd ↦ by
    simp only [Finset.mem_union, Finset.mem_Icc] at hd ⊢; omega) fun d hd hnot ↦ ?_
  simp only [Finset.mem_union, Finset.mem_Icc] at hd hnot
  exact branchDegreeCost_eq_zero_of_gt Z (by omega) φ

private lemma sum_selection_add_aggregation_eq {n₁ n₂ k M N : ℕ}
    (hN2 : 2 * k ≤ N) (hNM : M * k ≤ N) (Z : DissimilarityFamily n₁ n₂) (φ : Fin n₁ → Fin n₂) :
    (∑ m ∈ Finset.Icc 1 M, selectionRule Z k m φ) +
        (∑ m ∈ Finset.Icc 3 M, aggregationRule Z k m φ) =
      ∑ d ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 M, branchDegreeCost Z k m d φ := by
  have hagg : ∑ m ∈ Finset.Icc 3 M, aggregationRule Z k m φ =
      ∑ m ∈ Finset.Icc 1 M, aggregationRule Z k m φ :=
    Finset.sum_subset (Finset.Icc_subset_Icc (by decide) le_rfl) fun m hm hnot ↦ by
      simp only [Finset.mem_Icc] at hm hnot; exact aggregationRule_of_le_two Z k (by omega) φ
  rw [hagg, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun m hm ↦
    selection_add_aggregation_eq_sum (Finset.mem_Icc.mp hm).1 hN2
      (le_trans (Nat.mul_le_mul_right k (Finset.mem_Icc.mp hm).2) hNM) Z φ, Finset.sum_comm]

end BranchPartition

/-! ### 3. Single-Branching (`k = 1`) Case-by-Case and Inductive Proof -/

section SingleBranching

/-- Base case `n₁ = 3` for single-branching (`k = 1`): `H₁ + H₂ + H₃ + I₃` recovers the
degree-`3` hypergraph matching objective. -/
theorem single_branch_three {n₂ : ℕ} (Z : DissimilarityFamily 3 n₂) (σ : Fin 3 ↪ Fin n₂) :
    selectionRule Z 1 1 σ + selectionRule Z 1 2 σ + selectionRule Z 1 3 σ +
        aggregationRule Z 1 3 σ =
      hypergraphObjective Z (embeddingToMatrix σ) := by
  have hgt : Finset.univ.filter (fun i : Fin 3 ↦ (0 : Fin 3) < i) = {1, 2} ∧
      Finset.univ.filter (fun i : Fin 3 ↦ (1 : Fin 3) < i) = {2} ∧
      Finset.univ.filter (fun i : Fin 3 ↦ (2 : Fin 3) < i) = ∅ := by decide
  have hlt : Finset.univ.filter (fun i : Fin 3 ↦ i < 1) = {0} ∧
      Finset.univ.filter (fun i : Fin 3 ↦ i < 2) = {0, 1} ∧
      Finset.univ.filter (fun i : Fin 3 ↦ i < 0) = ∅ := by decide
  have hH1 : selectionRule Z 1 1 σ = Z 1 ![0] ![σ 0] := by
    rw [selectionRule_one, selectionRule1_single (by decide) Z σ]; rfl
  have hH2 : selectionRule Z 1 2 σ = Z 1 ![1] ![σ 1] + Z 2 ![0, 1] ![σ 0, σ 1] := by
    rw [selectionRule_single_of_two_le (by decide) (by decide) Z σ,
      show (⟨2 - 1, by omega⟩ : Fin 3) = 1 from rfl, hlt.1, Finset.sum_singleton]
  have hH3 : selectionRule Z 1 3 σ =
      Z 1 ![2] ![σ 2] + Z 2 ![0, 2] ![σ 0, σ 2] + Z 2 ![1, 2] ![σ 1, σ 2] := by
    rw [selectionRule_single_of_two_le (by decide) (by decide) Z σ,
      show (⟨3 - 1, by omega⟩ : Fin 3) = 2 from rfl, hlt.2.1, Finset.sum_pair (by decide)]; ring
  have hI3 : aggregationRule Z 1 3 σ = Z 3 ![0, 1, 2] ![σ 0, σ 1, σ 2] := by
    rw [aggregationRule_apply, mul_one, mul_one, Finset.Icc_self, Finset.sum_singleton,
      branchDegreeCost_three_eq_sum, branchVertices_one (n₁ := 3) (m := 3) (by decide) (by decide),
      show (⟨3 - 1, by omega⟩ : Fin 3) = 2 from rfl, Finset.sum_singleton, hlt.2.1,
      Finset.sum_pair (by decide), hlt.2.2, hlt.1, Finset.sum_empty, Finset.sum_singleton, zero_add]
  rw [hypergraphObjective_apply, show Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    degreeObjective_one_embeddingToMatrix, degreeObjective_two_embeddingToMatrix,
    degreeObjective_three_embeddingToMatrix, Fin.sum_univ_three, Fin.sum_univ_three,
    Fin.sum_univ_three, hH1, hH2, hH3, hI3]
  simp only [hgt.1, hgt.2.1, hgt.2.2, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2),
    Finset.sum_singleton, Finset.sum_empty, add_zero]
  ring

/-- Base case `n₁ = 4` for single-branching (`k = 1`): `H₁ + H₂ + H₃ + I₃ + H₄ + I₄` recovers
the degree-`4` hypergraph matching objective. -/
theorem single_branch_four {n₂ : ℕ} (Z : DissimilarityFamily 4 n₂) (σ : Fin 4 ↪ Fin n₂) :
    selectionRule Z 1 1 σ + selectionRule Z 1 2 σ + selectionRule Z 1 3 σ +
        aggregationRule Z 1 3 σ + selectionRule Z 1 4 σ + aggregationRule Z 1 4 σ =
      hypergraphObjective Z (embeddingToMatrix σ) := by
  have hle : 3 ≤ 4 := by decide
  have hprev := single_branch_three (restrictDissimilarity Z hle) ((Fin.castLEEmb hle).trans σ)
  repeat rw [selectionRule_restrict_emb hle (by decide) Z σ] at hprev
  rw [aggregationRule_restrict_emb hle (by decide) Z σ, hypergraphObjective_apply,
    show Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide, Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)] at hprev
  have hH4 : selectionRule Z 1 4 σ = branchDegreeCost Z 1 4 1 σ + branchDegreeCost Z 1 4 2 σ := by
    rw [selectionRule_of_two_le Z 1 (by decide) σ, mul_one,
      show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide, Finset.sum_pair (by decide)]
  have hI4 : aggregationRule Z 1 4 σ = branchDegreeCost Z 1 4 3 σ + branchDegreeCost Z 1 4 4 σ := by
    rw [aggregationRule_apply, mul_one, mul_one,
      show Finset.Icc 3 4 = ({3, 4} : Finset ℕ) by decide, Finset.sum_pair (by decide)]
  have hd (d : ℕ) (hd0 : 0 < d) : degreeObjective (restrictDissimilarity Z hle) d
      (embeddingToMatrix ((Fin.castLEEmb hle).trans σ)) + branchDegreeCost Z 1 4 d σ =
      degreeObjective Z d (embeddingToMatrix σ) :=
    degreeObjective_restrict_add_branchDegreeCost (m := 3) (k := 1)
      (by decide) hd0 rfl hle (by decide) Z σ
  have hd4 := branchDegreeCost_top_eq_degreeObjective (m := 3) (k := 1) (d := 4)
    (by decide) (by decide) (by decide) Z σ
  rw [hprev, hH4, hI4, hypergraphObjective_apply,
    show Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  linarith [hd 1 (by decide), hd 2 (by decide), hd 3 (by decide), hd4]

/-- Inductive step `m → m + 1` for single-branching (`k = 1`, `2 ≤ m`), decomposing degrees
`{1}`, `{2}`, `{3, …, m}`, and `{m + 1}`. -/
theorem single_branch_succ {m n₂ : ℕ} (hm : 2 ≤ m)
    (Z : DissimilarityFamily (m + 1) n₂) (σ : Fin (m + 1) ↪ Fin n₂)
    (ih : (∑ p ∈ Finset.Icc 1 m, selectionRule (restrictDissimilarity Z (Nat.le_succ m)) 1 p
        ((Fin.castLEEmb (Nat.le_succ m)).trans σ)) +
      (∑ p ∈ Finset.Icc 3 m, aggregationRule (restrictDissimilarity Z (Nat.le_succ m)) 1 p
        ((Fin.castLEEmb (Nat.le_succ m)).trans σ)) =
      hypergraphObjective (restrictDissimilarity Z (Nat.le_succ m))
        (embeddingToMatrix ((Fin.castLEEmb (Nat.le_succ m)).trans σ))) :
    (∑ p ∈ Finset.Icc 1 (m + 1), selectionRule Z 1 p σ) +
      (∑ p ∈ Finset.Icc 3 (m + 1), aggregationRule Z 1 p σ) =
      hypergraphObjective Z (embeddingToMatrix σ) := by
  let hle : m ≤ m + 1 := Nat.le_succ m
  let Z' := restrictDissimilarity Z hle
  let σ' := (Fin.castLEEmb hle).trans σ
  have ih' : (∑ p ∈ Finset.Icc 1 m, selectionRule Z 1 p σ) +
      (∑ p ∈ Finset.Icc 3 m, aggregationRule Z 1 p σ) =
      ∑ d ∈ Finset.Icc 1 m, degreeObjective Z' d (embeddingToMatrix σ') := by
    rw [← sum_prefix_rules_restrict (Nat.mul_one m).symm hle Z σ]
    simpa only [hypergraphObjective_apply] using ih
  have hIcc_m : Finset.Icc 1 m = insert 1 (insert 2 (Finset.Icc 3 m)) := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hIcc_m1 : Finset.Icc 1 (m + 1) = insert 1 (insert 2 (insert (m + 1) (Finset.Icc 3 m))) := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hHm1 : selectionRule Z 1 (m + 1) σ =
      branchDegreeCost Z 1 (m + 1) 1 σ + branchDegreeCost Z 1 (m + 1) 2 σ := by
    rw [selectionRule_of_two_le Z 1 (by omega) σ, mul_one,
      show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide, Finset.sum_pair (by decide)]
  have hIm1 : aggregationRule Z 1 (m + 1) σ =
      (∑ d ∈ Finset.Icc 3 m, branchDegreeCost Z 1 (m + 1) d σ) +
        branchDegreeCost Z 1 (m + 1) (m + 1) σ := by
    rw [aggregationRule_apply, mul_one, mul_one, icc_insert_succ (by omega),
      Finset.sum_insert (by simp), add_comm]
  have hd (d : ℕ) (hd0 : 0 < d) : degreeObjective Z' d (embeddingToMatrix σ') +
      branchDegreeCost Z 1 (m + 1) d σ = degreeObjective Z d (embeddingToMatrix σ) :=
    degreeObjective_restrict_add_branchDegreeCost
      (by decide) hd0 (Nat.mul_one m).symm hle (by simp) Z σ
  have hsum_mid : (∑ d ∈ Finset.Icc 3 m, degreeObjective Z' d (embeddingToMatrix σ')) +
      ∑ d ∈ Finset.Icc 3 m, branchDegreeCost Z 1 (m + 1) d σ =
      ∑ d ∈ Finset.Icc 3 m, degreeObjective Z d (embeddingToMatrix σ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d hd' ↦ hd d (by have := (Finset.mem_Icc.mp hd').1; omega)
  have hd_top := branchDegreeCost_top_eq_degreeObjective (m := m) (k := 1) (d := m + 1)
    (by decide) (by simp) (by simp) Z σ
  conv at ih' => rhs; rw [hIcc_m, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  rw [icc_insert_succ (by omega), Finset.sum_insert (by simp), icc_insert_succ (by omega),
    Finset.sum_insert (by simp), hypergraphObjective_apply, hIcc_m1,
    Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_insert (by simp)]
  linarith [ih', hHm1, hIm1, hd 1 (by decide), hd 2 (by decide), hsum_mid, hd_top]

end SingleBranching

/-! ### 4. Plural-Branching (`k > 1`) Base Case `M = 4` and Inductive Step -/

section PluralBranching

/-- Base case `M = 4` (`n₁ = 4 * k`, `1 < k`) for plural-branching across `{1}`, `{2, …, k}`,
`{k + 1, …, 2k}`, `{2k + 1, …, 3k}`, and `{3k + 1, …, 4k}`. -/
theorem plural_branch_four {k n₂ : ℕ} (hk : 1 < k) (Z : DissimilarityFamily (4 * k) n₂)
    (σ : Fin (4 * k) ↪ Fin n₂) :
    selectionRule Z k 1 σ + selectionRule Z k 2 σ + selectionRule Z k 3 σ +
        selectionRule Z k 4 σ + aggregationRule Z k 3 σ + aggregationRule Z k 4 σ =
      hypergraphObjective Z (embeddingToMatrix σ) := by
  have hk0 : 0 < k := by omega
  have h4 (f : ℕ → ℝ) : ∑ m ∈ Finset.Icc 1 4, f m = f 1 + f 2 + f 3 + f 4 := by
    rw [show Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    ring
  have hsum_H : selectionRule Z k 1 σ + selectionRule Z k 2 σ + selectionRule Z k 3 σ +
      selectionRule Z k 4 σ =
      ∑ d ∈ Finset.Icc 1 (2 * k), ∑ m ∈ Finset.Icc 1 4, branchDegreeCost Z k m d σ := by
    rw [← h4 (fun m ↦ selectionRule Z k m σ), Finset.sum_congr rfl fun m hm ↦
      selectionRule_eq_sum_Icc_two_mul Z k (Finset.mem_Icc.mp hm).1 σ, Finset.sum_comm]
  have hsum_I : aggregationRule Z k 3 σ + aggregationRule Z k 4 σ =
      (∑ d ∈ Finset.Icc (2 * k + 1) (3 * k), ∑ m ∈ Finset.Icc 1 4, branchDegreeCost Z k m d σ) +
        ∑ d ∈ Finset.Icc (3 * k + 1) (4 * k), ∑ m ∈ Finset.Icc 1 4, branchDegreeCost Z k m d σ := by
    rw [aggregationRule_apply, aggregationRule_apply,
      icc_union_split (b := 3 * k) (c := 4 * k) (by omega) (by omega),
      Finset.sum_union (icc_disjoint (b := 3 * k) (c := 3 * k + 1) (by omega)),
      ← add_assoc, ← Finset.sum_add_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun d hd ↦ ?_
    · have := (Finset.mem_Icc.mp hd).1
      rw [h4 (fun m ↦ branchDegreeCost Z k m d σ),
        branchDegreeCost_eq_zero_of_gt Z (m := 1) (by omega) σ,
        branchDegreeCost_eq_zero_of_gt Z (m := 2) (by omega) σ]; ring
    · have := (Finset.mem_Icc.mp hd).1
      rw [h4 (fun m ↦ branchDegreeCost Z k m d σ),
        branchDegreeCost_eq_zero_of_gt Z (m := 1) (by omega) σ,
        branchDegreeCost_eq_zero_of_gt Z (m := 2) (by omega) σ,
        branchDegreeCost_eq_zero_of_gt Z (m := 3) (by omega) σ]; ring
  have hdeg (a b : ℕ) (ha : 1 ≤ a) :
      ∑ d ∈ Finset.Icc a b, ∑ m ∈ Finset.Icc 1 4, branchDegreeCost Z k m d σ =
        ∑ d ∈ Finset.Icc a b, degreeObjective Z d (embeddingToMatrix σ) :=
    Finset.sum_congr rfl fun d hd ↦ sum_branchDegreeCost_eq_degreeObjective
      (by have := (Finset.mem_Icc.mp hd).1; omega) hk0 (le_refl (4 * k)) Z σ
  have hsplit1 : Finset.Icc 1 (2 * k) = insert 1 (Finset.Icc 2 (2 * k)) := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hsplit_all : Finset.Icc 1 (4 * k) =
      insert 1 ((Finset.Icc 2 k ∪ Finset.Icc (k + 1) (2 * k)) ∪
        (Finset.Icc (2 * k + 1) (3 * k) ∪ Finset.Icc (3 * k + 1) (4 * k))) := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 2 k ∪ Finset.Icc (k + 1) (2 * k))
      (Finset.Icc (2 * k + 1) (3 * k) ∪ Finset.Icc (3 * k + 1) (4 * k)) := by
    rw [Finset.disjoint_left]; intro d h1 h2
    simp only [Finset.mem_union, Finset.mem_Icc] at h1 h2; omega
  have hgroup1 := sum_branchDegreeCost_eq_degreeObjective (n₁ := 4 * k) (k := k) (M := 4) (d := 1)
    (by decide) hk0 (le_refl (4 * k)) Z σ
  rw [add_assoc _ (aggregationRule Z k 3 σ), hsum_H, hsum_I, hsplit1, Finset.sum_insert (by simp),
    hgroup1, hdeg 2 (2 * k) (by decide), hdeg (2 * k + 1) (3 * k) (by omega),
    hdeg (3 * k + 1) (4 * k) (by omega), hypergraphObjective_apply, hsplit_all,
    Finset.sum_insert (by simp), Finset.sum_union hdisj,
    Finset.sum_union (icc_disjoint (by omega)), Finset.sum_union (icc_disjoint (by omega)),
    icc_union_split (a := 2) (b := k) (c := 2 * k) (by omega) (by omega),
    Finset.sum_union (icc_disjoint (by omega))]
  ring

/-- Inductive step `m → m + 1` for plural-branching (`1 < k`, `2 ≤ m`), covering `{1}`,
`{2, …, 2k}`, `{2k + 1, …, mk}`, and `{mk + 1, …, (m + 1)k}`. -/
theorem plural_branch_succ {m k n₂ : ℕ} (hk : 1 < k) (hm : 2 ≤ m)
    (Z : DissimilarityFamily ((m + 1) * k) n₂) (σ : Fin ((m + 1) * k) ↪ Fin n₂)
    (ih : (∑ p ∈ Finset.Icc 1 m,
        selectionRule (restrictDissimilarity Z (Nat.mul_le_mul_right k (Nat.le_succ m))) k p
          ((Fin.castLEEmb (Nat.mul_le_mul_right k (Nat.le_succ m))).trans σ)) +
      (∑ p ∈ Finset.Icc 3 m,
        aggregationRule (restrictDissimilarity Z (Nat.mul_le_mul_right k (Nat.le_succ m))) k p
          ((Fin.castLEEmb (Nat.mul_le_mul_right k (Nat.le_succ m))).trans σ)) =
      hypergraphObjective (restrictDissimilarity Z (Nat.mul_le_mul_right k (Nat.le_succ m)))
        (embeddingToMatrix ((Fin.castLEEmb (Nat.mul_le_mul_right k (Nat.le_succ m))).trans σ))) :
    (∑ p ∈ Finset.Icc 1 (m + 1), selectionRule Z k p σ) +
      (∑ p ∈ Finset.Icc 3 (m + 1), aggregationRule Z k p σ) =
      hypergraphObjective Z (embeddingToMatrix σ) := by
  have hk0 : 0 < k := by omega
  have hmk : 2 * k ≤ m * k := Nat.mul_le_mul_right k hm
  let hle : m * k ≤ (m + 1) * k := Nat.mul_le_mul_right k (Nat.le_succ m)
  let Z' := restrictDissimilarity Z hle
  let σ' := (Fin.castLEEmb hle).trans σ
  have ih' : (∑ p ∈ Finset.Icc 1 m, selectionRule Z k p σ) +
      (∑ p ∈ Finset.Icc 3 m, aggregationRule Z k p σ) =
      ∑ d ∈ Finset.Icc 1 (m * k), degreeObjective Z' d (embeddingToMatrix σ') := by
    rw [← sum_prefix_rules_restrict rfl hle Z σ]; simpa only [hypergraphObjective_apply] using ih
  have hHm1 : selectionRule Z k (m + 1) σ = branchDegreeCost Z k (m + 1) 1 σ +
      ∑ d ∈ Finset.Icc 2 (2 * k), branchDegreeCost Z k (m + 1) d σ := by
    rw [selectionRule_of_two_le Z k (by omega) σ,
      show Finset.Icc 1 (2 * k) = insert 1 (Finset.Icc 2 (2 * k)) by
        ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp)]
  have hIm1 : aggregationRule Z k (m + 1) σ =
      (∑ d ∈ Finset.Icc (2 * k + 1) (m * k), branchDegreeCost Z k (m + 1) d σ) +
        ∑ d ∈ Finset.Icc (m * k + 1) ((m + 1) * k), branchDegreeCost Z k (m + 1) d σ := by
    rw [aggregationRule_apply, icc_union_split (b := m * k) (by omega) hle,
      Finset.sum_union (icc_disjoint (b := m * k) (c := m * k + 1) (by omega))]
  have hIcc_m : Finset.Icc 1 (m * k) =
      insert 1 (Finset.Icc 2 (2 * k) ∪ Finset.Icc (2 * k + 1) (m * k)) := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union]; omega
  have hIcc_m1 : Finset.Icc 1 ((m + 1) * k) =
      insert 1 ((Finset.Icc 2 (2 * k) ∪ Finset.Icc (2 * k + 1) (m * k)) ∪
        Finset.Icc (m * k + 1) ((m + 1) * k)) := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 2 (2 * k) ∪ Finset.Icc (2 * k + 1) (m * k))
      (Finset.Icc (m * k + 1) ((m + 1) * k)) := by
    rw [Finset.disjoint_left]; intro d h1 h2
    simp only [Finset.mem_union, Finset.mem_Icc] at h1 h2; omega
  have hd1 := degreeObjective_restrict_add_branchDegreeCost (m := m) (k := k) (d := 1)
    hk0 (by decide) rfl hle (le_refl _) Z σ
  have hsum_rng (a b : ℕ) (ha : 1 ≤ a) :
      (∑ d ∈ Finset.Icc a b, degreeObjective Z' d (embeddingToMatrix σ')) +
          ∑ d ∈ Finset.Icc a b, branchDegreeCost Z k (m + 1) d σ =
        ∑ d ∈ Finset.Icc a b, degreeObjective Z d (embeddingToMatrix σ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d hd ↦ degreeObjective_restrict_add_branchDegreeCost
      hk0 (by have := (Finset.mem_Icc.mp hd).1; omega) rfl hle (le_refl _) Z σ
  have hsum_top :
      ∑ d ∈ Finset.Icc (m * k + 1) ((m + 1) * k), branchDegreeCost Z k (m + 1) d σ =
        ∑ d ∈ Finset.Icc (m * k + 1) ((m + 1) * k), degreeObjective Z d (embeddingToMatrix σ) :=
    Finset.sum_congr rfl fun d hd ↦
      branchDegreeCost_top_eq_degreeObjective hk0 (Finset.mem_Icc.mp hd).1 (le_refl _) Z σ
  conv at ih' =>
    rhs; rw [hIcc_m, Finset.sum_insert (by simp; omega), Finset.sum_union (icc_disjoint (by omega))]
  rw [icc_insert_succ (by omega), Finset.sum_insert (by simp), icc_insert_succ (by omega),
    Finset.sum_insert (by simp), hypergraphObjective_apply, hIcc_m1,
    Finset.sum_insert (by simp; omega), Finset.sum_union hdisj,
    Finset.sum_union (icc_disjoint (by omega))]
  dsimp only [Z', σ'] at ih' hsum_rng
  linarith [ih', hHm1, hIm1, hd1, hsum_rng 2 (2 * k) (by decide),
    hsum_rng (2 * k + 1) (m * k) (by omega), hsum_top]

end PluralBranching

/-! ### 5. General Hypergraphical Objective Decomposition (Theorem 1) -/

section MainDecomposition

/-- General hypergraphical objective decomposition for any `n₁ n₂ k : ℕ` with `0 < k` and
`M = branchCount n₁ k`. -/
theorem hypergraphObjective_decomposition {n₁ n₂ k : ℕ} (hk : 0 < k)
    (Z : DissimilarityFamily n₁ n₂) (σ : Fin n₁ ↪ Fin n₂) :
    hypergraphObjective Z (embeddingToMatrix σ) =
      (∑ m ∈ Finset.Icc 1 (branchCount n₁ k), selectionRule Z k m σ) +
        ∑ m ∈ Finset.Icc 3 (branchCount n₁ k), aggregationRule Z k m σ := by
  let M : ℕ := branchCount n₁ k
  have hle : n₁ ≤ M * k := le_branchCount_mul hk
  rw [sum_selection_add_aggregation_eq (le_max_left (2 * k) (M * k)) (le_max_right _ _) Z σ,
    Finset.sum_congr rfl fun d hd ↦
      sum_branchDegreeCost_eq_degreeObjective (Finset.mem_Icc.mp hd).1 hk hle Z σ,
    hypergraphObjective_apply]
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right (le_trans hle (le_max_right _ _)))
    fun d hd hnot ↦ ?_
  simp only [Finset.mem_Icc] at hd hnot
  rw [degreeObjective_embeddingToMatrix, strictMonoTuples_eq_empty_of_lt (by omega),
    Finset.sum_empty]

/-- Divisible paper-statement form of Theorem 1 for `1 ≤ k ≤ n₁`, `k ∣ n₁`, and `M = n₁ / k`. -/
theorem hypergraphObjective_decomposition_of_dvd {n₁ n₂ k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n₁)
    (hdvd : k ∣ n₁) (Z : DissimilarityFamily n₁ n₂) (σ : Fin n₁ ↪ Fin n₂) :
    hypergraphObjective Z (embeddingToMatrix σ) =
      (∑ m ∈ Finset.Icc 1 (n₁ / k), selectionRule Z k m σ) +
        ∑ m ∈ Finset.Icc 3 (n₁ / k), aggregationRule Z k m σ := by
  have hMpos : 1 ≤ n₁ / k := Nat.div_pos hkn hk
  have hsplit : Finset.Icc 1 (n₁ / k) = insert 1 (Finset.Icc 2 (n₁ / k)) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hdecomp := hypergraphObjective_decomposition hk Z σ
  rw [branchCount_eq_div_of_dvd hk hdvd, hsplit] at hdecomp
  rw [hsplit]; exact hdecomp

/-- Matrix form of the hypergraphical objective decomposition for any assignment matrix `X`. -/
theorem hypergraphObjective_decomposition_matrix {n₁ n₂ k : ℕ} (hk : 0 < k)
    (Z : DissimilarityFamily n₁ n₂) {X : Matrix (Fin n₁) (Fin n₂) ℝ} (hX : IsAssignmentMatrix X) :
    hypergraphObjective Z X =
      (∑ m ∈ Finset.Icc 1 (branchCount n₁ k), selectionRule Z k m (matrixToEmbedding X hX)) +
        ∑ m ∈ Finset.Icc 3 (branchCount n₁ k),
          aggregationRule Z k m (matrixToEmbedding X hX) := by
  conv_lhs => rw [← embeddingToMatrix_matrixToEmbedding hX]
  exact hypergraphObjective_decomposition hk Z (matrixToEmbedding X hX)

end MainDecomposition

/-! ### 6. Prefix Partial-Cost API and Non-negativity Bounds -/

section PrefixPartialCost

/-- Cumulative branch-and-bound objective cost accumulated through branch `m` (`1`-indexed). -/
def branchPartialCost {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂) (k m : ℕ)
    (φ : Fin n₁ → Fin n₂) : ℝ :=
  (∑ p ∈ Finset.Icc 1 m, selectionRule Z k p φ) + ∑ p ∈ Finset.Icc 3 m, aggregationRule Z k p φ

theorem branchPartialCost_def {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂) (k m : ℕ) :
    branchPartialCost Z k m = fun φ ↦ (∑ p ∈ Finset.Icc 1 m, selectionRule Z k p φ) +
      ∑ p ∈ Finset.Icc 3 m, aggregationRule Z k p φ := by rfl

@[simp, grind =]
theorem branchPartialCost_apply {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂) (k m : ℕ)
    (φ : Fin n₁ → Fin n₂) :
    branchPartialCost Z k m φ = (∑ p ∈ Finset.Icc 1 m, selectionRule Z k p φ) +
      ∑ p ∈ Finset.Icc 3 m, aggregationRule Z k p φ := by rfl

/-- At branch `0`, no vertices are assigned and the cumulative partial cost vanishes. -/
theorem branchPartialCost_zero {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂) (k : ℕ)
    (φ : Fin n₁ → Fin n₂) : branchPartialCost Z k 0 φ = 0 := by simp

/-- After the initial branch `m = 1`, the cumulative partial cost equals `selectionRule1`. -/
theorem branchPartialCost_one {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂) (k : ℕ)
    (φ : Fin n₁ → Fin n₂) : branchPartialCost Z k 1 φ = selectionRule1 Z k φ := by simp

/-- Inductive recurrence advancing `branchPartialCost` from branch `m` to `m + 1`. -/
theorem branchPartialCost_succ {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂) (k m : ℕ)
    (φ : Fin n₁ → Fin n₂) :
    branchPartialCost Z k (m + 1) φ =
      branchPartialCost Z k m φ + selectionRule Z k (m + 1) φ + aggregationRule Z k (m + 1) φ := by
  simp only [branchPartialCost_apply]
  rw [icc_insert_succ (by omega : 1 ≤ m + 1), Finset.sum_insert (by simp)]
  by_cases hm : m < 2
  · rw [Finset.Icc_eq_empty (by omega : ¬3 ≤ m), Finset.Icc_eq_empty (by omega : ¬3 ≤ m + 1),
      aggregationRule_of_le_two Z k (by omega) φ]
    simp only [Finset.sum_empty, add_zero]; ring
  · rw [icc_insert_succ (by omega : 3 ≤ m + 1), Finset.sum_insert (by simp)]; ring

/-- Prefix-locality of `branchPartialCost`: depends only on `v < assignedPrefixLen n₁ k m`. -/
theorem branchPartialCost_congr {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂) (k m : ℕ)
    {φ₁ φ₂ : Fin n₁ → Fin n₂}
    (h : ∀ v : Fin n₁, (v : ℕ) < assignedPrefixLen n₁ k m → φ₁ v = φ₂ v) :
    branchPartialCost Z k m φ₁ = branchPartialCost Z k m φ₂ := by
  have hle : ∀ p ≤ m, ∀ v : Fin n₁, (v : ℕ) < assignedPrefixLen n₁ k p → φ₁ v = φ₂ v :=
    fun p hpm v hv ↦ h v (lt_of_lt_of_le hv (by
      simp only [assignedPrefixLen_apply]; exact min_le_min_right n₁ (Nat.mul_le_mul_right k hpm)))
  simp only [branchPartialCost_apply]
  congr 1 <;> refine Finset.sum_congr rfl fun p hp ↦ ?_
  · exact selectionRule_congr Z k p (hle p (Finset.mem_Icc.mp hp).2)
  · exact aggregationRule_congr Z k p (hle p (Finset.mem_Icc.mp hp).2)

/-- At completion (`m = branchCount n₁ k`), `branchPartialCost` equals `hypergraphObjective`. -/
theorem branchPartialCost_branchCount {n₁ n₂ k : ℕ} (hk : 0 < k)
    (Z : DissimilarityFamily n₁ n₂) (σ : Fin n₁ ↪ Fin n₂) :
    branchPartialCost Z k (branchCount n₁ k) σ = hypergraphObjective Z (embeddingToMatrix σ) :=
  (hypergraphObjective_decomposition hk Z σ).symm

/-- Monotonicity of `branchPartialCost` in `m` under non-negative dissimilarities. -/
theorem branchPartialCost_mono {n₁ n₂ : ℕ} {Z : DissimilarityFamily n₁ n₂}
    (hZ : IsNonnegDissimilarity Z) (k : ℕ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (φ : Fin n₁ → Fin n₂) :
    branchPartialCost Z k m₁ φ ≤ branchPartialCost Z k m₂ φ := by
  simp only [branchPartialCost_apply]
  exact add_le_add
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hm)
      fun p _ _ ↦ selectionRule_nonneg hZ k p φ)
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hm)
      fun p _ _ ↦ aggregationRule_nonneg hZ k p φ)

/-- Branch-and-bound lower bound for `m ≤ branchCount n₁ k`. -/
theorem branchPartialCost_le_hypergraphObjective {n₁ n₂ k m : ℕ} (hk : 0 < k)
    {Z : DissimilarityFamily n₁ n₂} (hZ : IsNonnegDissimilarity Z) (hm : m ≤ branchCount n₁ k)
    (σ : Fin n₁ ↪ Fin n₂) :
    branchPartialCost Z k m σ ≤ hypergraphObjective Z (embeddingToMatrix σ) := by
  rw [← branchPartialCost_branchCount hk Z σ]; exact branchPartialCost_mono hZ k hm σ

/-- Branch-and-bound pruning bound adding `selectionRule Z k (m + 1) σ`. -/
theorem branchPartialCost_add_selection_le_hypergraphObjective {n₁ n₂ k m : ℕ} (hk : 0 < k)
    {Z : DissimilarityFamily n₁ n₂} (hZ : IsNonnegDissimilarity Z) (hm : m < branchCount n₁ k)
    (σ : Fin n₁ ↪ Fin n₂) :
    branchPartialCost Z k m σ + selectionRule Z k (m + 1) σ ≤
      hypergraphObjective Z (embeddingToMatrix σ) := by
  have h1 := branchPartialCost_le_hypergraphObjective hk hZ hm σ
  rw [branchPartialCost_succ] at h1
  linarith [aggregationRule_nonneg hZ k (m + 1) σ]

end PrefixPartialCost

/-! ### 7. Non-vacuous `Fin 6` Witness (`n₁ = 6`, `n₂ = 8`, `k = 2`, `M = 3`) -/

section NonVacuityWitness

/-- Concrete nontrivial strictly positive dissimilarity family on `n₁ = 6`, `n₂ = 8`. -/
def witnessDissimilarity : DissimilarityFamily 6 8 :=
  fun _ l l' ↦ 1 + ∑ r, (((l r : ℕ) : ℝ) + 1) * (((l' r : ℕ) : ℝ) + 1)

theorem witnessDissimilarity_def : witnessDissimilarity =
    fun _ l l' ↦ 1 + ∑ r, (((l r : ℕ) : ℝ) + 1) * (((l' r : ℕ) : ℝ) + 1) := by rfl

@[simp, grind =]
theorem witnessDissimilarity_apply (d : ℕ) (l : Fin d → Fin 6) (l' : Fin d → Fin 8) :
    witnessDissimilarity d l l' =
      1 + ∑ r, (((l r : ℕ) : ℝ) + 1) * (((l' r : ℕ) : ℝ) + 1) := by rfl

/-- Concrete non-identity injective correspondence `Fin 6 ↪ Fin 8`. -/
def witnessEmbedding : Fin 6 ↪ Fin 8 where
  toFun i := ⟨(i : ℕ) + 1, by omega⟩
  inj' _ _ h := by ext; have := congrArg Fin.val h; dsimp at this; omega

@[simp, grind =]
theorem witnessEmbedding_apply (i : Fin 6) :
    witnessEmbedding i = ⟨(i : ℕ) + 1, by omega⟩ := by rfl

private lemma one_le_witnessDissimilarity (d : ℕ) (l : Fin d → Fin 6) (l' : Fin d → Fin 8) :
    1 ≤ witnessDissimilarity d l l' := by
  rw [witnessDissimilarity_apply]
  have hsum : 0 ≤ ∑ r : Fin d, (((l r : ℕ) : ℝ) + 1) * (((l' r : ℕ) : ℝ) + 1) :=
    Finset.sum_nonneg fun r _ ↦ mul_nonneg (by positivity) (by positivity)
  linarith

/-- `witnessDissimilarity` is entrywise non-negative across all degrees. -/
theorem isNonnegDissimilarity_witnessDissimilarity : IsNonnegDissimilarity witnessDissimilarity :=
  isNonnegDissimilarity_iff.mpr fun d l l' ↦ by linarith [one_le_witnessDissimilarity d l l']

/-- Concrete verification of Theorem 1 for `n₁ = 6`, `n₂ = 8`, `k = 2` (`M = 3`). -/
theorem witness_decomposition :
    branchCount 6 2 = 3 ∧
      hypergraphObjective witnessDissimilarity (embeddingToMatrix witnessEmbedding) =
        selectionRule witnessDissimilarity 2 1 witnessEmbedding +
          selectionRule witnessDissimilarity 2 2 witnessEmbedding +
          selectionRule witnessDissimilarity 2 3 witnessEmbedding +
          aggregationRule witnessDissimilarity 2 3 witnessEmbedding ∧
      branchPartialCost witnessDissimilarity 2 3 witnessEmbedding =
        hypergraphObjective witnessDissimilarity (embeddingToMatrix witnessEmbedding) := by
  have hM : branchCount 6 2 = 3 := by rw [branchCount_def]
  have hdecomp := hypergraphObjective_decomposition (by decide : 0 < 2)
    witnessDissimilarity witnessEmbedding
  rw [hM, show Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide, Finset.sum_insert (by decide),
    Finset.sum_pair (by decide), Finset.Icc_self, Finset.sum_singleton] at hdecomp
  exact ⟨hM, by linarith, by
    simpa [hM] using branchPartialCost_branchCount (by decide : 0 < 2)
      witnessDissimilarity witnessEmbedding⟩

/-- Strict positivity of every branch term (`H₁`, `H₂`, `H₃`, `I₃`), degree-`6` cost,
and full objective on the `n₁ = 6, n₂ = 8, k = 2` witness. -/
theorem witness_strictly_positive :
    0 < selectionRule witnessDissimilarity 2 1 witnessEmbedding ∧
      0 < selectionRule witnessDissimilarity 2 2 witnessEmbedding ∧
      0 < selectionRule witnessDissimilarity 2 3 witnessEmbedding ∧
      0 < aggregationRule witnessDissimilarity 2 3 witnessEmbedding ∧
      0 < branchDegreeCost witnessDissimilarity 2 3 6 witnessEmbedding ∧
      0 < hypergraphObjective witnessDissimilarity (embeddingToMatrix witnessEmbedding) := by
  have hnonneg := isNonnegDissimilarity_witnessDissimilarity
  have hdeg_pos : ∀ {m d : ℕ} {l : Fin d → Fin 6}, l ∈ branchHyperedges 6 2 m d →
      0 < branchDegreeCost witnessDissimilarity 2 m d witnessEmbedding := by
    intro m d l hl; rw [branchDegreeCost_apply]
    have hle := Finset.single_le_sum
      (fun l₀ _ ↦ isNonnegDissimilarity_iff.mp hnonneg d l₀ (witnessEmbedding ∘ l₀)) hl
    linarith [one_le_witnessDissimilarity d l (witnessEmbedding ∘ l)]
  have hsel_pos (m : ℕ) (hm1 : 1 ≤ m) (hm3 : m ≤ 3) :
      0 < selectionRule witnessDissimilarity 2 m witnessEmbedding := by
    rw [selectionRule_eq_sum_Icc_two_mul _ 2 hm1]
    have hl : (![⟨2 * (m - 1), by omega⟩] : Fin 1 → Fin 6) ∈ branchHyperedges 6 2 m 1 :=
      mem_branchHyperedges_iff.mpr
        ⟨strictMono_vec1 _, Nat.zero_lt_one, by dsimp; omega, by dsimp; omega⟩
    have hle := Finset.single_le_sum
      (fun d _ ↦ branchDegreeCost_nonneg hnonneg 2 m d witnessEmbedding)
      (Finset.mem_Icc.mpr ⟨by decide, by decide⟩ : 1 ∈ Finset.Icc 1 (2 * 2))
    linarith [hdeg_pos hl]
  have hdeg6 : 0 < branchDegreeCost witnessDissimilarity 2 3 6 witnessEmbedding :=
    hdeg_pos (mem_branchHyperedges_iff.mpr ⟨strictMono_id, by decide, by decide, by decide⟩)
  have hI3 : 0 < aggregationRule witnessDissimilarity 2 3 witnessEmbedding := by
    rw [aggregationRule_apply]
    have hle := Finset.single_le_sum
      (fun d _ ↦ branchDegreeCost_nonneg hnonneg 2 3 d witnessEmbedding)
      (Finset.mem_Icc.mpr ⟨by decide, by decide⟩ : 6 ∈ Finset.Icc (2 * 2 + 1) (3 * 2))
    linarith
  have h1 := hsel_pos 1 (by decide) (by decide)
  have h2 := hsel_pos 2 (by decide) (by decide)
  have h3 := hsel_pos 3 (by decide) (by decide)
  exact ⟨h1, h2, h3, hI3, hdeg6, by rw [witness_decomposition.2.1]; linarith⟩

end NonVacuityWitness

end Papers.arxiv_2104_10003
