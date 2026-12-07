module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samvel Kh. Darbinyan, Gregory Z. Gutin, "On
   d-panconnected tournaments with large semidegrees", arXiv:2112.08807 (v1),
   https://arxiv.org/abs/2112.08807, DOI: https://doi.org/10.1016/j.disc.2022.112931. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_08807.FamilyG

/-!
# Sharpness Witnesses, Literal Disproofs, and Intended-Domain Non-Vacuity

This module constructs the concrete extremal tournaments, compiling literal counterexamples,
hypothesis-sharpness witnesses, and intended-domain joint non-vacuity witnesses for
Darbinyan and Gutin's paper *On $d$-panconnected tournaments with large semidegrees*
(`arXiv:2112.08807v1`, `main.tex`) under standard Lean axioms:

1. **Rotational regular tournaments (`Papers.arxiv_2112_08807.cycRegTournament`)** on
   `Fin (2 * m + 1)`.
2. **Concrete $\mathcal{G}$ and $\mathcal{G} - S$ witnesses (`k = 1, 2`) and literal disproofs**
   (`Papers.arxiv_2112_08807.theorem_1_6_literal_eq_false`,
   `Papers.arxiv_2112_08807.theorem_1_6_literal_le_false`,
   `Papers.arxiv_2112_08807.remark_2_literal_false`).
3. **Hypothesis-sharpness constructions**:
   `Papers.arxiv_2112_08807.remark3Tournament11`,
   `Papers.arxiv_2112_08807.remark4Tournament9`,
   `Papers.arxiv_2112_08807.lemma32iiSharpness11`, and
   `Papers.arxiv_2112_08807.lemma32iiOrderSharpness9`.
4. **Intended-domain joint non-vacuity**:
   `Papers.arxiv_2112_08807.theorem_1_5_joint_nonvacuity`.

## Main declarations

- `Papers.arxiv_2112_08807.cycRegTournament`,
  `Papers.arxiv_2112_08807.isRegularTournament_cycRegTournament`
- `Papers.arxiv_2112_08807.familyGWitnessOne`,
  `Papers.arxiv_2112_08807.familyGMinusSWitnessOne`,
  `Papers.arxiv_2112_08807.familyGWitnessTwo`,
  `Papers.arxiv_2112_08807.familyGMinusSWitnessTwo`
- `Papers.arxiv_2112_08807.theorem_1_6_literal_eq_false`,
  `Papers.arxiv_2112_08807.theorem_1_6_literal_le_false`,
  `Papers.arxiv_2112_08807.remark_2_literal_false`
- `Papers.arxiv_2112_08807.remark3InNeighbors`,
  `Papers.arxiv_2112_08807.remark3Tournament11`,
  `Papers.arxiv_2112_08807.remark3Tournament11_sharpness`
- `Papers.arxiv_2112_08807.remark4Tournament9`,
  `Papers.arxiv_2112_08807.remark4Tournament9_sharpness`
- `Papers.arxiv_2112_08807.lemma32iiSharpness11`,
  `Papers.arxiv_2112_08807.lemma32iiSharpness11_sharpness`,
  `Papers.arxiv_2112_08807.lemma32iiOrderSharpness9`,
  `Papers.arxiv_2112_08807.lemma32iiOrderSharpness9_sharpness`
- `Papers.arxiv_2112_08807.theorem_1_5_joint_nonvacuity`

## Source correspondence

- `main.tex`:  (Theorem 1.5, L121–123),
  and Remark 2 (Theorem 1.6, L136–152, L238–244), Remark 3 (L164–177), (ii) sharpness
  (Lemma 3.2(ii), L285–298), Remark 4 (L830–836).

## Formalization Notes

- In `main.tex` L136–138 and L149–152 (Remark 2), the second branch literally
  writes `\cal G` instead of `{G - S | G ∈ \cal G}` (cf. L242); refuted by
  `Papers.arxiv_2112_08807.familyGMinusSWitnessTwo` (`p = 13`, `m = 2`, `p + m = 15 ≥ 11`,
  `5 * m + 3 = 13`).
-/

public section

namespace Papers.arxiv_2112_08807

open Digraph Finset Function

/-! ### Section 1: Rotational Regular Tournaments and Finite Verification Helpers -/

section RotationalRegularTournament

/-- Rotational regular tournament on `Fin (2 * m + 1)` in which `i` dominates `j` iff the cyclic
forward distance `(j - i) mod (2 * m + 1)` lies in `{1, ..., m}`. -/
def cycRegTournament (m : ℕ) : Digraph (Fin (2 * m + 1)) where
  Adj i j :=
    1 ≤ (j.1 + (2 * m + 1) - i.1) % (2 * m + 1) ∧ (j.1 + (2 * m + 1) - i.1) % (2 * m + 1) ≤ m

/-- Definitional unfolding of `cycRegTournament`. -/
lemma cycRegTournament_def (m : ℕ) :
    cycRegTournament m = ⟨fun i j : Fin (2 * m + 1) ↦
      1 ≤ (j.1 + (2 * m + 1) - i.1) % (2 * m + 1) ∧
        (j.1 + (2 * m + 1) - i.1) % (2 * m + 1) ≤ m⟩ := by rfl

/-- Adjacency characterization for `cycRegTournament`. -/
@[simp, grind =] theorem cycRegTournament_adj (m : ℕ) (i j : Fin (2 * m + 1)) :
    (cycRegTournament m).Adj i j ↔
      1 ≤ (j.1 + (2 * m + 1) - i.1) % (2 * m + 1) ∧
        (j.1 + (2 * m + 1) - i.1) % (2 * m + 1) ≤ m := by rfl

/-- Decidable adjacency instance for `cycRegTournament`. -/
instance instDecidableRelCycRegTournamentAdj (m : ℕ) :
    DecidableRel (cycRegTournament m).Adj :=
  fun i j ↦ decidable_of_iff' _ (cycRegTournament_adj m i j)

private lemma cycReg_mod_sum {m : ℕ} {i j : Fin (2 * m + 1)} (hne : i ≠ j) :
    1 ≤ (j.1 + (2 * m + 1) - i.1) % (2 * m + 1) ∧
      1 ≤ (i.1 + (2 * m + 1) - j.1) % (2 * m + 1) ∧
      (j.1 + (2 * m + 1) - i.1) % (2 * m + 1) +
        (i.1 + (2 * m + 1) - j.1) % (2 * m + 1) = 2 * m + 1 := by
  have hval_ne : i.1 ≠ j.1 := fun h ↦ hne (Fin.ext h)
  have hi := i.2; have hj := j.2
  rcases Nat.lt_or_gt_of_ne hval_ne with hlt | hgt
  · have h1 : (j.1 + (2 * m + 1) - i.1) % (2 * m + 1) = j.1 - i.1 := by
      rw [show j.1 + (2 * m + 1) - i.1 = (j.1 - i.1) + (2 * m + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 := Nat.mod_eq_of_lt (a := i.1 + (2 * m + 1) - j.1) (b := 2 * m + 1) (by omega)
    omega
  · have h1 := Nat.mod_eq_of_lt (a := j.1 + (2 * m + 1) - i.1) (b := 2 * m + 1) (by omega)
    have h2 : (i.1 + (2 * m + 1) - j.1) % (2 * m + 1) = i.1 - j.1 := by
      rw [show i.1 + (2 * m + 1) - j.1 = (i.1 - j.1) + (2 * m + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

/-- `cycRegTournament m` is a tournament for every `m : ℕ`. -/
theorem isTournament_cycRegTournament (m : ℕ) : (cycRegTournament m).IsTournament := by
  rw [isTournament_iff_isLoopless_and_forall_ne, isLoopless_iff]
  refine ⟨fun u ↦ ?_, fun u v hne ↦ ?_⟩
  · simp [cycRegTournament_adj, show u.1 + (2 * m + 1) - u.1 = 2 * m + 1 by omega]
  · obtain ⟨h1, h2, hsum⟩ := cycReg_mod_sum hne; simp only [cycRegTournament_adj]; omega

/-- Every vertex of `cycRegTournament m` has outdegree `m`. -/
@[simp] theorem outDegree_cycRegTournament (m : ℕ) (v : Fin (2 * m + 1)) :
    (cycRegTournament m).outDegree v = m := by
  rw [outDegree_eq_card_filter]; trans #(Finset.univ : Finset (Fin m)); swap; · simp
  let N := 2 * m + 1
  have hstep : ∀ t : Fin m, (((v.1 + (t.1 + 1)) % N) + N - v.1) % N = t.1 + 1 := fun t ↦ by
    have hv := v.2; have ht := t.2
    by_cases hlt : v.1 + (t.1 + 1) < N
    · rw [Nat.mod_eq_of_lt hlt, show v.1 + (t.1 + 1) + N - v.1 = (t.1 + 1) + N by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · have hsub_lt : v.1 + (t.1 + 1) - N < N := by omega
      have hmod : (v.1 + (t.1 + 1)) % N = v.1 + (t.1 + 1) - N := by
        conv_lhs => rw [show v.1 + (t.1 + 1) = (v.1 + (t.1 + 1) - N) + N by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt]
      rw [hmod, show v.1 + (t.1 + 1) - N + N - v.1 = t.1 + 1 by omega,
        Nat.mod_eq_of_lt (by omega)]
  refine (Finset.card_bij (fun (t : Fin m) _ ↦
      (⟨(v.1 + (t.1 + 1)) % N, Nat.mod_lt _ (by omega)⟩ : Fin N)) ?_ ?_ ?_).symm
  · intro t _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, cycRegTournament_adj]
    have hs := hstep t; have ht := t.2; dsimp only [N] at hs ⊢; rw [hs]; omega
  · intro t₁ _ t₂ _ heq
    have hval := congrArg Fin.val heq; have hs₁ := hstep t₁; have hs₂ := hstep t₂
    dsimp only at hval; rw [hval] at hs₁; exact Fin.ext (by omega)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, cycRegTournament_adj] at hj
    let d := (j.1 + N - v.1) % N; have hd1 : 1 ≤ d := hj.1; have hdm : d ≤ m := hj.2
    refine ⟨⟨d - 1, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
    dsimp only [d]; rw [show v.1 + (d - 1 + 1) = v.1 + d by omega, Nat.add_mod_mod,
      show v.1 + (j.1 + N - v.1) = j.1 + N by have := v.2; omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt j.2]

/-- Every vertex of `cycRegTournament m` has indegree `m`. -/
@[simp] theorem inDegree_cycRegTournament (m : ℕ) (v : Fin (2 * m + 1)) :
    (cycRegTournament m).inDegree v = m := by
  have hsum := (isTournament_cycRegTournament m).outDegree_add_inDegree v
  rw [outDegree_cycRegTournament, Fintype.card_fin] at hsum; omega

/-- `cycRegTournament m` is a regular tournament for every `m : ℕ`. -/
theorem isRegularTournament_cycRegTournament (m : ℕ) :
    (cycRegTournament m).IsRegularTournament := by
  exact isRegularTournament_iff.mpr ⟨isTournament_cycRegTournament m, fun v ↦ by simp⟩

private lemma isTournament_of_fin_dichotomy {N : ℕ} {D : Digraph (Fin N)}
    (hloop : ∀ u : Fin N, ¬ D.Adj u u)
    (hdich : ∀ u : Fin N, ∀ v : Fin N, u ≠ v → (D.Adj u v ↔ ¬ D.Adj v u)) :
    D.IsTournament := by
  rw [isTournament_iff_isLoopless_and_forall_ne, isLoopless_iff]
  exact ⟨hloop, fun u v hne ↦ hdich u v hne⟩

private lemma isRegularTournament_of_fin_inDegree_lt {N : ℕ} {D : Digraph (Fin N)}
    [DecidableRel D.Adj] (hT : D.IsTournament)
    (hin : ∀ v : Fin N, 2 * #{u : Fin N | D.Adj u v} < N) : D.IsRegularTournament := by
  refine hT.isRegularTournament_of_forall_two_mul_inDegree_lt fun v ↦ ?_
  rw [inDegree_eq_card_filter, Fintype.card_fin]; exact hin v

private lemma isRegularOn_finset_of_filter_lt {N : ℕ} {D : Digraph (Fin N)}
    [DecidableRel D.Adj] (hT : D.IsTournament) {U : Finset (Fin N)}
    (hin : ∀ u ∈ U, 2 * #{y ∈ U | D.Adj y u} < #U) : IsRegularOn D (U : Set (Fin N)) := by
  classical
  rw [isRegularOn_iff]
  convert regular_induce_finset_of_forall_two_mul_lt hT fun u hu ↦ ?_
  have heq : inNeighborFinset D u U = {y ∈ U | D.Adj y u} := by ext y; simp [mem_inNeighborFinset]
  rw [heq]; exact hin u hu

private lemma hasDirectedPathOfLength_three_induce_compl {V : Type*} {D : Digraph V}
    {S : Finset V} {v₀ v₁ v₂ v₃ : V} (hv₀ : v₀ ∉ (S : Set V)) (hv₁ : v₁ ∉ (S : Set V))
    (hv₂ : v₂ ∉ (S : Set V)) (hv₃ : v₃ ∉ (S : Set V)) (hnd : [v₀, v₁, v₂, v₃].Nodup)
    (h01 : D.Adj v₀ v₁) (h12 : D.Adj v₁ v₂) (h23 : D.Adj v₂ v₃) :
    (D.induce ((S : Set V)ᶜ)).HasDirectedPathOfLength ⟨v₀, hv₀⟩ ⟨v₃, hv₃⟩ 3 := by
  rw [hasDirectedPathOfLength_iff]
  refine ⟨[⟨v₀, hv₀⟩, ⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩, ⟨v₃, hv₃⟩],
    ⟨⟨List.cons_ne_nil _ _, List.Nodup.of_map Subtype.val hnd, ?_⟩, rfl, rfl⟩, rfl⟩
  simp only [List.isChain_cons_cons, List.isChain_singleton, induce_adj, and_true]
  exact ⟨h01, h12, h23⟩

private lemma hasDirectedPathOfLength_four_induce_compl {V : Type*} {D : Digraph V}
    {S : Finset V} {v₀ v₁ v₂ v₃ v₄ : V} (hv₀ : v₀ ∉ (S : Set V)) (hv₁ : v₁ ∉ (S : Set V))
    (hv₂ : v₂ ∉ (S : Set V)) (hv₃ : v₃ ∉ (S : Set V)) (hv₄ : v₄ ∉ (S : Set V))
    (hnd : [v₀, v₁, v₂, v₃, v₄].Nodup)
    (h01 : D.Adj v₀ v₁) (h12 : D.Adj v₁ v₂) (h23 : D.Adj v₂ v₃) (h34 : D.Adj v₃ v₄) :
    (D.induce ((S : Set V)ᶜ)).HasDirectedPathOfLength ⟨v₀, hv₀⟩ ⟨v₄, hv₄⟩ 4 := by
  rw [hasDirectedPathOfLength_iff]
  refine ⟨[⟨v₀, hv₀⟩, ⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩, ⟨v₃, hv₃⟩, ⟨v₄, hv₄⟩],
    ⟨⟨List.cons_ne_nil _ _, List.Nodup.of_map Subtype.val hnd, ?_⟩, rfl, rfl⟩, rfl⟩
  simp only [List.isChain_cons_cons, List.isChain_singleton, induce_adj, and_true]
  exact ⟨h01, h12, h23, h34⟩

private lemma not_hasDirectedPathOfLength_four_induce_compl {V : Type*} {D : Digraph V}
    {S : Finset V} {u v : V} (hu : u ∉ (S : Set V)) (hv : v ∉ (S : Set V))
    (hno : ∀ v₁ v₂ v₃ : V, v₁ ∉ S → v₂ ∉ S → v₃ ∉ S → [u, v₁, v₂, v₃, v].Nodup →
      D.Adj u v₁ → D.Adj v₁ v₂ → D.Adj v₂ v₃ → D.Adj v₃ v → False) :
    ¬ (D.induce ((S : Set V)ᶜ)).HasDirectedPathOfLength ⟨u, hu⟩ ⟨v, hv⟩ 4 := by
  rw [hasDirectedPathOfLength_iff]; rintro ⟨Q, hQ, hlen⟩
  rcases Q with _ | ⟨q₀, _ | ⟨q₁, _ | ⟨q₂, _ | ⟨q₃, _ | ⟨q₄, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
  have hq₀ : q₀ = ⟨u, hu⟩ := by simpa using hQ.head?_eq
  have hq₄ : q₄ = ⟨v, hv⟩ := by simpa using hQ.getLast?_eq
  subst hq₀ hq₄
  have hnd : [u, q₁.1, q₂.1, q₃.1, v].Nodup := hQ.isDirectedPath.nodup.map Subtype.val_injective
  have hch := hQ.isDirectedPath.isChain
  simp only [List.isChain_cons_cons, List.isChain_singleton, induce_adj, and_true] at hch
  exact hno q₁.1 q₂.1 q₃.1 q₁.2 q₂.2 q₃.2 hnd hch.1 hch.2.1 hch.2.2.1 hch.2.2.2

private lemma not_hasDirectedPathOfLength_ge_three_of_unique_bridge {V : Type*} {D : Digraph V}
    {S : Finset V} {x y z : V} (hxS : x ∉ (S : Set V)) (hyS : y ∉ (S : Set V))
    (hout : ∀ w : V, w ∉ S → w ≠ y → D.Adj x w → w = z)
    (hin : ∀ w : V, w ∉ S → w ≠ x → D.Adj w y → w = z) {r : ℕ} (hr : 3 ≤ r) :
    ¬ (D.induce ((S : Set V)ᶜ)).HasDirectedPathOfLength ⟨x, hxS⟩ ⟨y, hyS⟩ r := by
  rw [hasDirectedPathOfLength_induce_compl_iff]; rintro ⟨f, hf0, hfr, hfS, hfinj, hfadj⟩
  have h1y : f 1 ≠ y := fun h ↦ by
    have idx := hfinj ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (h.trans hfr.symm); omega
  have hr1x : f (r - 1) ≠ x := fun h ↦ by
    have idx := hfinj ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (h.trans hf0.symm); omega
  have hf1 : f 1 = z := hout (f 1) (hfS 1 (by omega)) h1y (hf0 ▸ hfadj 0 (by omega))
  have hfr1 : f (r - 1) = z := hin (f (r - 1)) (hfS (r - 1) (by omega)) hr1x
    (by have hs := hfadj (r - 1) (by omega); rwa [show r - 1 + 1 = r by omega, hfr] at hs)
  have idx := hfinj ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (hf1.trans hfr1.symm); omega

end RotationalRegularTournament

/-! ### Section 2: Concrete `G` and `G - S` Witnesses and Literal Disproofs
(`main.tex`  / Theorem 1.6 and Remark 2) -/

section ConcreteFamilyGWitnesses

/-- Concrete regular tournament on `Fin 9` belonging to $\mathcal{G}$ at parameter `k = 1`, with
partition `x = 0`, `y = 1`, `A = {2}`, `C = {3}`, `z = 4`, `B = {5, 6, 7}`, `S = {8}`. -/
def familyGWitnessOne : Digraph (Fin 9) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 4 ∨ v = 8)) ∨ ((u = 3 ∨ (5 ≤ u.1 ∧ u.1 ≤ 7)) ∧ v = 0) ∨
    (u = 1 ∧ (v = 2 ∨ (5 ≤ v.1 ∧ v.1 ≤ 7))) ∨ ((u = 3 ∨ u = 4 ∨ u = 8) ∧ v = 1) ∨
    ((u = 3 ∨ u = 4) ∧ v = 2) ∨ (u = 2 ∧ 5 ≤ v.1) ∨ (u = 3 ∧ v = 4) ∨ (5 ≤ u.1 ∧ v = 3) ∨
    (4 ≤ u.1 ∧ 4 ≤ v.1 ∧ 1 ≤ (v.1 + 5 - u.1) % 5 ∧ (v.1 + 5 - u.1) % 5 ≤ 2)

/-- Definitional unfolding of `familyGWitnessOne`. -/
lemma familyGWitnessOne_def :
    familyGWitnessOne = ⟨fun u v : Fin 9 ↦
      (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 4 ∨ v = 8)) ∨ ((u = 3 ∨ (5 ≤ u.1 ∧ u.1 ≤ 7)) ∧ v = 0) ∨
      (u = 1 ∧ (v = 2 ∨ (5 ≤ v.1 ∧ v.1 ≤ 7))) ∨ ((u = 3 ∨ u = 4 ∨ u = 8) ∧ v = 1) ∨
      ((u = 3 ∨ u = 4) ∧ v = 2) ∨ (u = 2 ∧ 5 ≤ v.1) ∨ (u = 3 ∧ v = 4) ∨ (5 ≤ u.1 ∧ v = 3) ∨
      (4 ≤ u.1 ∧ 4 ≤ v.1 ∧ 1 ≤ (v.1 + 5 - u.1) % 5 ∧ (v.1 + 5 - u.1) % 5 ≤ 2)⟩ := by rfl

/-- Adjacency characterization for `familyGWitnessOne`. -/
@[simp, grind =] theorem familyGWitnessOne_adj (u v : Fin 9) :
    familyGWitnessOne.Adj u v ↔
      (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 4 ∨ v = 8)) ∨ ((u = 3 ∨ (5 ≤ u.1 ∧ u.1 ≤ 7)) ∧ v = 0) ∨
      (u = 1 ∧ (v = 2 ∨ (5 ≤ v.1 ∧ v.1 ≤ 7))) ∨ ((u = 3 ∨ u = 4 ∨ u = 8) ∧ v = 1) ∨
      ((u = 3 ∨ u = 4) ∧ v = 2) ∨ (u = 2 ∧ 5 ≤ v.1) ∨ (u = 3 ∧ v = 4) ∨ (5 ≤ u.1 ∧ v = 3) ∨
      (4 ≤ u.1 ∧ 4 ≤ v.1 ∧ 1 ≤ (v.1 + 5 - u.1) % 5 ∧ (v.1 + 5 - u.1) % 5 ≤ 2) := by rfl

/-- Decidable adjacency instance for `familyGWitnessOne`. -/
instance instDecidableRelFamilyGWitnessOneAdj : DecidableRel familyGWitnessOne.Adj :=
  fun u v ↦ decidable_of_iff' _ (familyGWitnessOne_adj u v)

/-- Concrete `1`-irregular tournament on `Fin 8` belonging to $\mathcal{G} - S$ (`k = 1`),
obtained by deleting `S = {8}` from `familyGWitnessOne`. -/
def familyGMinusSWitnessOne : Digraph (Fin 8) where
  Adj u v := familyGWitnessOne.Adj (Fin.castAdd 1 u) (Fin.castAdd 1 v)

/-- Definitional unfolding of `familyGMinusSWitnessOne`. -/
lemma familyGMinusSWitnessOne_def :
    familyGMinusSWitnessOne =
      ⟨fun u v : Fin 8 ↦ familyGWitnessOne.Adj (Fin.castAdd 1 u) (Fin.castAdd 1 v)⟩ := by rfl

/-- Adjacency characterization for `familyGMinusSWitnessOne`. -/
@[simp, grind =] theorem familyGMinusSWitnessOne_adj (u v : Fin 8) :
    familyGMinusSWitnessOne.Adj u v ↔
      familyGWitnessOne.Adj (Fin.castAdd 1 u) (Fin.castAdd 1 v) := by rfl

/-- Decidable adjacency instance for `familyGMinusSWitnessOne`. -/
instance instDecidableRelFamilyGMinusSWitnessOneAdj :
    DecidableRel familyGMinusSWitnessOne.Adj :=
  fun u v ↦ decidable_of_iff' _ (familyGMinusSWitnessOne_adj u v)

/-- Concrete regular tournament on `Fin 15` belonging to $\mathcal{G}$ at parameter `k = 2`, with
partition `x = 0`, `y = 1`, `A = {2, 3, 4}`, `C = {5, 6, 7}`, `z = 8`, `B = {9, 10, 11, 12}`,
and `S = {13, 14}`. -/
def familyGWitnessTwo : Digraph (Fin 15) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ (2 ≤ v.1 ∧ v.1 ≤ 4) ∨ v = 8 ∨ 13 ≤ v.1)) ∨
    (((5 ≤ u.1 ∧ u.1 ≤ 7) ∨ (9 ≤ u.1 ∧ u.1 ≤ 12)) ∧ v = 0) ∨
    (u = 1 ∧ ((2 ≤ v.1 ∧ v.1 ≤ 4) ∨ (9 ≤ v.1 ∧ v.1 ≤ 12))) ∨
    (((5 ≤ u.1 ∧ u.1 ≤ 8) ∨ 13 ≤ u.1) ∧ v = 1) ∨
    (2 ≤ u.1 ∧ u.1 ≤ 4 ∧ 2 ≤ v.1 ∧ v.1 ≤ 4 ∧ (v.1 + 3 - u.1) % 3 = 1) ∨
    (5 ≤ u.1 ∧ u.1 ≤ 8 ∧ 2 ≤ v.1 ∧ v.1 ≤ 4) ∨ (2 ≤ u.1 ∧ u.1 ≤ 4 ∧ 9 ≤ v.1) ∨
    (5 ≤ u.1 ∧ u.1 ≤ 7 ∧ 5 ≤ v.1 ∧ v.1 ≤ 7 ∧ (v.1 + 3 - u.1) % 3 = 1) ∨
    (5 ≤ u.1 ∧ u.1 ≤ 7 ∧ v = 8) ∨ (9 ≤ u.1 ∧ 5 ≤ v.1 ∧ v.1 ≤ 7) ∨
    (8 ≤ u.1 ∧ 8 ≤ v.1 ∧ 1 ≤ (v.1 + 7 - u.1) % 7 ∧ (v.1 + 7 - u.1) % 7 ≤ 3)

/-- Definitional unfolding of `familyGWitnessTwo`. -/
lemma familyGWitnessTwo_def :
    familyGWitnessTwo = ⟨fun u v : Fin 15 ↦
      (u = 0 ∧ (v = 1 ∨ (2 ≤ v.1 ∧ v.1 ≤ 4) ∨ v = 8 ∨ 13 ≤ v.1)) ∨
      (((5 ≤ u.1 ∧ u.1 ≤ 7) ∨ (9 ≤ u.1 ∧ u.1 ≤ 12)) ∧ v = 0) ∨
      (u = 1 ∧ ((2 ≤ v.1 ∧ v.1 ≤ 4) ∨ (9 ≤ v.1 ∧ v.1 ≤ 12))) ∨
      (((5 ≤ u.1 ∧ u.1 ≤ 8) ∨ 13 ≤ u.1) ∧ v = 1) ∨
      (2 ≤ u.1 ∧ u.1 ≤ 4 ∧ 2 ≤ v.1 ∧ v.1 ≤ 4 ∧ (v.1 + 3 - u.1) % 3 = 1) ∨
      (5 ≤ u.1 ∧ u.1 ≤ 8 ∧ 2 ≤ v.1 ∧ v.1 ≤ 4) ∨ (2 ≤ u.1 ∧ u.1 ≤ 4 ∧ 9 ≤ v.1) ∨
      (5 ≤ u.1 ∧ u.1 ≤ 7 ∧ 5 ≤ v.1 ∧ v.1 ≤ 7 ∧ (v.1 + 3 - u.1) % 3 = 1) ∨
      (5 ≤ u.1 ∧ u.1 ≤ 7 ∧ v = 8) ∨ (9 ≤ u.1 ∧ 5 ≤ v.1 ∧ v.1 ≤ 7) ∨
      (8 ≤ u.1 ∧ 8 ≤ v.1 ∧ 1 ≤ (v.1 + 7 - u.1) % 7 ∧ (v.1 + 7 - u.1) % 7 ≤ 3)⟩ := by rfl

/-- Adjacency characterization for `familyGWitnessTwo`. -/
@[simp, grind =] theorem familyGWitnessTwo_adj (u v : Fin 15) :
    familyGWitnessTwo.Adj u v ↔
      (u = 0 ∧ (v = 1 ∨ (2 ≤ v.1 ∧ v.1 ≤ 4) ∨ v = 8 ∨ 13 ≤ v.1)) ∨
      (((5 ≤ u.1 ∧ u.1 ≤ 7) ∨ (9 ≤ u.1 ∧ u.1 ≤ 12)) ∧ v = 0) ∨
      (u = 1 ∧ ((2 ≤ v.1 ∧ v.1 ≤ 4) ∨ (9 ≤ v.1 ∧ v.1 ≤ 12))) ∨
      (((5 ≤ u.1 ∧ u.1 ≤ 8) ∨ 13 ≤ u.1) ∧ v = 1) ∨
      (2 ≤ u.1 ∧ u.1 ≤ 4 ∧ 2 ≤ v.1 ∧ v.1 ≤ 4 ∧ (v.1 + 3 - u.1) % 3 = 1) ∨
      (5 ≤ u.1 ∧ u.1 ≤ 8 ∧ 2 ≤ v.1 ∧ v.1 ≤ 4) ∨ (2 ≤ u.1 ∧ u.1 ≤ 4 ∧ 9 ≤ v.1) ∨
      (5 ≤ u.1 ∧ u.1 ≤ 7 ∧ 5 ≤ v.1 ∧ v.1 ≤ 7 ∧ (v.1 + 3 - u.1) % 3 = 1) ∨
      (5 ≤ u.1 ∧ u.1 ≤ 7 ∧ v = 8) ∨ (9 ≤ u.1 ∧ 5 ≤ v.1 ∧ v.1 ≤ 7) ∨
      (8 ≤ u.1 ∧ 8 ≤ v.1 ∧ 1 ≤ (v.1 + 7 - u.1) % 7 ∧ (v.1 + 7 - u.1) % 7 ≤ 3) := by rfl

/-- Decidable adjacency instance for `familyGWitnessTwo`. -/
instance instDecidableRelFamilyGWitnessTwoAdj : DecidableRel familyGWitnessTwo.Adj :=
  fun u v ↦ decidable_of_iff' _ (familyGWitnessTwo_adj u v)

/-- Concrete `2`-irregular tournament on `Fin 13` belonging to $\mathcal{G} - S$ (`k = 2`),
obtained by deleting `S = {13, 14}` from `familyGWitnessTwo`. -/
def familyGMinusSWitnessTwo : Digraph (Fin 13) where
  Adj u v := familyGWitnessTwo.Adj (Fin.castAdd 2 u) (Fin.castAdd 2 v)

/-- Definitional unfolding of `familyGMinusSWitnessTwo`. -/
lemma familyGMinusSWitnessTwo_def :
    familyGMinusSWitnessTwo =
      ⟨fun u v : Fin 13 ↦ familyGWitnessTwo.Adj (Fin.castAdd 2 u) (Fin.castAdd 2 v)⟩ := by rfl

/-- Adjacency characterization for `familyGMinusSWitnessTwo`. -/
@[simp, grind =] theorem familyGMinusSWitnessTwo_adj (u v : Fin 13) :
    familyGMinusSWitnessTwo.Adj u v ↔
      familyGWitnessTwo.Adj (Fin.castAdd 2 u) (Fin.castAdd 2 v) := by rfl

/-- Decidable adjacency instance for `familyGMinusSWitnessTwo`. -/
instance instDecidableRelFamilyGMinusSWitnessTwoAdj :
    DecidableRel familyGMinusSWitnessTwo.Adj :=
  fun u v ↦ decidable_of_iff' _ (familyGMinusSWitnessTwo_adj u v)

private lemma isFamilyGMinusS_of_castAdd {n k : ℕ} {G : Digraph (Fin (n + k))}
    {H : Digraph (Fin n)} {x y z : Fin (n + k)} {A B C S : Finset (Fin (n + k))}
    (hpart : IsFamilyGPartition G k x y z A B C S)
    (hS : S = Finset.univ.map ⟨Fin.natAdd n, Fin.natAdd_injective k n⟩)
    (hadj : ∀ u v : Fin n, H.Adj u v ↔ G.Adj (Fin.castAdd k u) (Fin.castAdd k v)) :
    IsFamilyGMinusS H := by
  rw [isFamilyGMinusS_iff]
  let e : Fin n ⊕ Fin k ≃ Fin (n + k) := finSumFinEquiv
  let G' : Digraph (Fin n ⊕ Fin k) := { Adj := fun a b ↦ G.Adj (e a) (e b) }
  let φ : G.Iso G' := { toEquiv := e.symm, map_rel_iff' := by simp [G', e.apply_symm_apply] }
  have himg : S.map φ.toEmbedding = Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext w
    simp only [hS, Finset.mem_map, Finset.mem_univ, true_and, Equiv.toEmbedding_apply,
      RelIso.coe_fn_toEquiv, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨j, (e.symm_apply_eq.mpr (finSumFinEquiv_apply_right j).symm).symm⟩
    · rintro ⟨j, rfl⟩
      exact ⟨Fin.natAdd n j, ⟨j, rfl⟩, e.symm_apply_eq.mpr (finSumFinEquiv_apply_right j).symm⟩
  refine ⟨k, G', φ x, φ y, φ z, A.map φ.toEmbedding, B.map φ.toEmbedding, C.map φ.toEmbedding,
    himg ▸ hpart.map_iso φ, fun u v ↦ ?_⟩
  change G.Adj (e (.inl u)) (e (.inl v)) ↔ H.Adj u v
  rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_left, hadj]

/-- `familyGWitnessOne` satisfies `IsFamilyGPartition` at `k = 1`. -/
theorem isFamilyGPartition_familyGWitnessOne :
    IsFamilyGPartition familyGWitnessOne 1 0 1 4 {2} {5, 6, 7} {3} {8} := by
  have hT : familyGWitnessOne.IsTournament :=
    isTournament_of_fin_dichotomy (by decide) (fun u ↦ by fin_cases u <;> decide)
  have hreg : familyGWitnessOne.IsRegularTournament :=
    isRegularTournament_of_fin_inDegree_lt hT (fun v ↦ by fin_cases v <;> decide)
  have hzBS_eq : {w : Fin 9 | w = 4 ∨ w ∈ ({5, 6, 7} : Finset (Fin 9)) ∨
      w ∈ ({8} : Finset (Fin 9))} = (({4, 5, 6, 7, 8} : Finset (Fin 9)) : Set (Fin 9)) := by
    ext w; fin_cases w <;> decide
  rw [isFamilyGPartition_iff]
  refine ⟨le_rfl, hreg, by simp, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    isRegularOn_finset_of_filter_lt hT (by decide),
    isRegularOn_finset_of_filter_lt hT (by decide),
    by rw [hzBS_eq]; exact isRegularOn_finset_of_filter_lt hT (by decide),
    ?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide, by decide, by decide, by decide⟩ <;>
  · rw [dominatesSet_iff]; decide

/-- `familyGWitnessOne` belongs to the regular tournament family $\mathcal{G}$. -/
theorem isFamilyGTournament_familyGWitnessOne : IsFamilyGTournament familyGWitnessOne := by
  rw [isFamilyGTournament_iff]
  exact ⟨1, 0, 1, 4, {2}, {5, 6, 7}, {3}, {8}, isFamilyGPartition_familyGWitnessOne⟩

/-- `familyGMinusSWitnessOne` is a tournament on `Fin 8`. -/
theorem isTournament_familyGMinusSWitnessOne : familyGMinusSWitnessOne.IsTournament := by
  exact isTournament_of_fin_dichotomy (by decide) (fun u ↦ by fin_cases u <;> decide)

/-- `familyGMinusSWitnessOne` belongs to the deleted family $\mathcal{G} - S$. -/
theorem isFamilyGMinusS_familyGMinusSWitnessOne : IsFamilyGMinusS familyGMinusSWitnessOne := by
  exact isFamilyGMinusS_of_castAdd (n := 8) (k := 1) isFamilyGPartition_familyGWitnessOne
    (by ext w; fin_cases w <;> decide) (fun u v ↦ familyGMinusSWitnessOne_adj u v)

/-- `familyGMinusSWitnessOne` has irregularity `1` (hence is almost regular). -/
theorem irregularity_familyGMinusSWitnessOne : familyGMinusSWitnessOne.irregularity = 1 := by
  obtain ⟨k, _, hcard, hirr⟩ := isFamilyGMinusS_familyGMinusSWitnessOne.exists_card_and_irregularity
  rw [Fintype.card_fin] at hcard; omega

/-- `familyGMinusSWitnessOne` is not strongly panconnected. -/
theorem not_isStronglyPanconnected_familyGMinusSWitnessOne :
    ¬ familyGMinusSWitnessOne.IsStronglyPanconnected :=
  isFamilyGMinusS_familyGMinusSWitnessOne.not_isStronglyPanconnected

/-- `familyGMinusSWitnessOne` does not belong to $\mathcal{G}$. -/
theorem not_isFamilyGTournament_familyGMinusSWitnessOne :
    ¬ IsFamilyGTournament familyGMinusSWitnessOne := fun hG ↦ by
  have h0 := (isRegularTournament_iff_irregularity_eq_zero.mp hG.isRegularTournament).2
  have h1 := irregularity_familyGMinusSWitnessOne; omega

/-- `familyGWitnessTwo` satisfies `IsFamilyGPartition` at `k = 2`. -/
theorem isFamilyGPartition_familyGWitnessTwo :
    IsFamilyGPartition familyGWitnessTwo 2 0 1 8
      {2, 3, 4} {9, 10, 11, 12} {5, 6, 7} {13, 14} := by
  have hT : familyGWitnessTwo.IsTournament :=
    isTournament_of_fin_dichotomy (by decide) (fun u ↦ by fin_cases u <;> decide)
  have hreg : familyGWitnessTwo.IsRegularTournament :=
    isRegularTournament_of_fin_inDegree_lt hT (fun v ↦ by fin_cases v <;> decide)
  have hzBS_eq : {w : Fin 15 | w = 8 ∨ w ∈ ({9, 10, 11, 12} : Finset (Fin 15)) ∨
      w ∈ ({13, 14} : Finset (Fin 15))} =
      (({8, 9, 10, 11, 12, 13, 14} : Finset (Fin 15)) : Set (Fin 15)) := by
    ext w; fin_cases w <;> decide
  rw [isFamilyGPartition_iff]
  refine ⟨by decide, hreg, by simp, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    isRegularOn_finset_of_filter_lt hT (by decide), isRegularOn_finset_of_filter_lt hT (by decide),
    by rw [hzBS_eq]; exact isRegularOn_finset_of_filter_lt hT (by decide),
    ?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide, by decide, by decide, by decide⟩ <;>
  · rw [dominatesSet_iff]; decide

/-- `familyGWitnessTwo` belongs to the regular tournament family $\mathcal{G}$. -/
theorem isFamilyGTournament_familyGWitnessTwo : IsFamilyGTournament familyGWitnessTwo := by
  rw [isFamilyGTournament_iff]
  exact ⟨2, 0, 1, 8, {2, 3, 4}, {9, 10, 11, 12}, {5, 6, 7}, {13, 14},
    isFamilyGPartition_familyGWitnessTwo⟩

/-- `familyGMinusSWitnessTwo` is a tournament on `Fin 13`. -/
theorem isTournament_familyGMinusSWitnessTwo : familyGMinusSWitnessTwo.IsTournament := by
  exact isTournament_of_fin_dichotomy (by decide) (fun u ↦ by fin_cases u <;> decide)

/-- `familyGMinusSWitnessTwo` belongs to the deleted family $\mathcal{G} - S$. -/
theorem isFamilyGMinusS_familyGMinusSWitnessTwo : IsFamilyGMinusS familyGMinusSWitnessTwo := by
  exact isFamilyGMinusS_of_castAdd (n := 13) (k := 2) isFamilyGPartition_familyGWitnessTwo
    (by ext w; fin_cases w <;> decide) (fun u v ↦ familyGMinusSWitnessTwo_adj u v)

/-- `familyGMinusSWitnessTwo` has exact irregularity `2`. -/
theorem irregularity_familyGMinusSWitnessTwo : familyGMinusSWitnessTwo.irregularity = 2 := by
  obtain ⟨k, _, hcard, hirr⟩ := isFamilyGMinusS_familyGMinusSWitnessTwo.exists_card_and_irregularity
  rw [Fintype.card_fin] at hcard; omega

/-- `familyGMinusSWitnessTwo` fails strong panconnectivity. -/
theorem not_isStronglyPanconnected_familyGMinusSWitnessTwo :
    ¬ familyGMinusSWitnessTwo.IsStronglyPanconnected :=
  isFamilyGMinusS_familyGMinusSWitnessTwo.not_isStronglyPanconnected

/-- `familyGMinusSWitnessTwo` does not belong to the regular family $\mathcal{G}$. -/
theorem not_isFamilyGTournament_familyGMinusSWitnessTwo :
    ¬ IsFamilyGTournament familyGMinusSWitnessTwo := fun hG ↦ by
  have h0 := (isRegularTournament_iff_irregularity_eq_zero.mp hG.isRegularTournament).2
  have h2 := irregularity_familyGMinusSWitnessTwo; omega

/-- Compiling disproof of the literal `irregularity = m` strong-panconnectivity dichotomy when the
exceptional clause is written as `IsFamilyGTournament` instead of `IsFamilyGMinusS`, witnessed on
`Fin 13` at `m = 2` (`13 + 2 = 15 ≥ 11`, `5 * 2 + 3 = 13`). -/
theorem theorem_1_6_literal_eq_false :
    ¬ ∀ {V : Type} [Fintype V] (T : Digraph V) (m : ℕ),
      T.IsTournament → T.irregularity = m →
      11 ≤ Fintype.card V + m → 5 * m + 3 ≤ Fintype.card V →
      T.IsStronglyPanconnected ∨ IsFamilyGTournament T := by
  intro h
  rcases h familyGMinusSWitnessTwo 2 isTournament_familyGMinusSWitnessTwo
      irregularity_familyGMinusSWitnessTwo (by simp) (by simp) with hpan | hG
  · exact not_isStronglyPanconnected_familyGMinusSWitnessTwo hpan
  · exact not_isFamilyGTournament_familyGMinusSWitnessTwo hG

/-- Compiling disproof of the literal `irregularity ≤ m` strong-panconnectivity dichotomy when the
exceptional clause is written as `IsFamilyGTournament` instead of `IsFamilyGMinusS`. -/
theorem theorem_1_6_literal_le_false :
    ¬ ∀ {V : Type} [Fintype V] (T : Digraph V) (m : ℕ),
      T.IsTournament → T.irregularity ≤ m →
      11 ≤ Fintype.card V + m → 5 * m + 3 ≤ Fintype.card V →
      T.IsStronglyPanconnected ∨ IsFamilyGTournament T :=
  fun h ↦ theorem_1_6_literal_eq_false fun T m hT hm h11 h5 ↦ h T m hT (le_of_eq hm) h11 h5

/-- Compiling disproof of the literal semidegree reformulation (`(2p - 1) / 5 ≤ d^±(v) ≤
(3p - 4) / 5`) with `IsFamilyGTournament` instead of `IsFamilyGMinusS`, even after supplying
`11 ≤ card V + irregularity`, instantiated at `familyGMinusSWitnessTwo` (`p = 13`, `m = 2`). -/
theorem remark_2_literal_false :
    ¬ ∀ {V : Type} [Fintype V] (T : Digraph V),
      T.IsTournament → 11 ≤ Fintype.card V + T.irregularity →
      (∀ v : V,
        2 * Fintype.card V - 1 ≤ 5 * T.outDegree v ∧
        5 * T.outDegree v ≤ 3 * Fintype.card V - 4 ∧
        2 * Fintype.card V - 1 ≤ 5 * T.inDegree v ∧
        5 * T.inDegree v ≤ 3 * Fintype.card V - 4) →
      T.IsStronglyPanconnected ∨ IsFamilyGTournament T := by
  intro h
  have hT := isTournament_familyGMinusSWitnessTwo
  have hirr := irregularity_familyGMinusSWitnessTwo
  have hsemi : ∀ v : Fin 13,
      2 * Fintype.card (Fin 13) - 1 ≤ 5 * familyGMinusSWitnessTwo.outDegree v ∧
      5 * familyGMinusSWitnessTwo.outDegree v ≤ 3 * Fintype.card (Fin 13) - 4 ∧
      2 * Fintype.card (Fin 13) - 1 ≤ 5 * familyGMinusSWitnessTwo.inDegree v ∧
      5 * familyGMinusSWitnessTwo.inDegree v ≤ 3 * Fintype.card (Fin 13) - 4 := fun v ↦ by
    obtain ⟨ho₁, ho₂⟩ := (hT.irregularity_le_iff_two_mul_outDegree.mp (le_of_eq hirr)) v
    obtain ⟨hi₁, hi₂⟩ := (hT.irregularity_le_iff_two_mul_inDegree.mp (le_of_eq hirr)) v
    rw [Fintype.card_fin] at ho₁ ho₂ hi₁ hi₂ ⊢; omega
  rcases h familyGMinusSWitnessTwo hT (by simp [hirr]) hsemi with hpan | hG
  · exact not_isStronglyPanconnected_familyGMinusSWitnessTwo hpan
  · exact not_isFamilyGTournament_familyGMinusSWitnessTwo hG

end ConcreteFamilyGWitnesses

/-! ### Section 3: Deletion-Bound Sharpness on `Fin 11` (`|S| = (n - 1) / 2`)
(`main.tex` Remark 3) -/

section Remark3Sharpness

/-- Explicit in-neighborhood table `N⁻(v)` on `Fin 11`
(`0:x₀, 1:x₁, 2:x₂, 3:x₃, 4:u₁, 5:u₂, 6:u₃, 7:u₄, 8:z, 9:v₁, 10:v₂`) for `S = {9, 10}`. -/
def remark3InNeighbors (v : Fin 11) : Finset (Fin 11) :=
  if v = 0 then {4, 5, 6, 7, 8} else if v = 1 then {0, 6, 7, 8, 10}
  else if v = 2 then {0, 1, 6, 7, 8} else if v = 3 then {0, 1, 2, 9, 10}
  else if v = 4 then {1, 2, 3, 7, 10} else if v = 5 then {1, 2, 3, 4, 9}
  else if v = 6 then {3, 4, 5, 9, 10} else if v = 7 then {3, 5, 6, 9, 10}
  else if v = 8 then {3, 4, 5, 6, 7} else if v = 9 then {0, 1, 2, 4, 8}
  else {0, 2, 5, 8, 9}

/-- Definitional unfolding of `remark3InNeighbors`. -/
lemma remark3InNeighbors_def (v : Fin 11) :
    remark3InNeighbors v =
      if v = 0 then {4, 5, 6, 7, 8} else if v = 1 then {0, 6, 7, 8, 10}
      else if v = 2 then {0, 1, 6, 7, 8} else if v = 3 then {0, 1, 2, 9, 10}
      else if v = 4 then {1, 2, 3, 7, 10} else if v = 5 then {1, 2, 3, 4, 9}
      else if v = 6 then {3, 4, 5, 9, 10} else if v = 7 then {3, 5, 6, 9, 10}
      else if v = 8 then {3, 4, 5, 6, 7} else if v = 9 then {0, 1, 2, 4, 8}
      else {0, 2, 5, 8, 9} := by rfl

/-- Membership characterization for `remark3InNeighbors`. -/
@[grind =] theorem mem_remark3InNeighbors (u v : Fin 11) :
    u ∈ remark3InNeighbors v ↔
      u ∈ (if v = 0 then ({4, 5, 6, 7, 8} : Finset (Fin 11)) else if v = 1 then {0, 6, 7, 8, 10}
        else if v = 2 then {0, 1, 6, 7, 8} else if v = 3 then {0, 1, 2, 9, 10}
        else if v = 4 then {1, 2, 3, 7, 10} else if v = 5 then {1, 2, 3, 4, 9}
        else if v = 6 then {3, 4, 5, 9, 10} else if v = 7 then {3, 5, 6, 9, 10}
        else if v = 8 then {3, 4, 5, 6, 7} else if v = 9 then {0, 1, 2, 4, 8}
        else {0, 2, 5, 8, 9}) := by rfl

/-- Regular tournament of order `11` (`n = 5`) defined from `remark3InNeighbors` so that deleting
`S = {9, 10}` (`#S = 2 = (5 - 1) / 2`) leaves a directed `(0, 3)`-path of length `3` but no
`(0, 3)`-path of length `4`. -/
def remark3Tournament11 : Digraph (Fin 11) where
  Adj u v := u ∈ remark3InNeighbors v

/-- Definitional unfolding of `remark3Tournament11`. -/
lemma remark3Tournament11_def :
    remark3Tournament11 = ⟨fun u v : Fin 11 ↦ u ∈ remark3InNeighbors v⟩ := by rfl

/-- Adjacency characterization for `remark3Tournament11`. -/
@[simp, grind =] theorem remark3Tournament11_adj (u v : Fin 11) :
    remark3Tournament11.Adj u v ↔ u ∈ remark3InNeighbors v := by rfl

/-- Decidable adjacency instance for `remark3Tournament11`. -/
instance instDecidableRelRemark3Tournament11Adj : DecidableRel remark3Tournament11.Adj :=
  fun u v ↦ decidable_of_iff' _ (remark3Tournament11_adj u v)

/-- `remark3Tournament11` is a regular tournament on `Fin 11`. -/
theorem isRegularTournament_remark3Tournament11 : remark3Tournament11.IsRegularTournament := by
  exact isRegularTournament_of_fin_inDegree_lt
    (isTournament_of_fin_dichotomy (by decide) (fun u ↦ by fin_cases u <;> decide))
    (fun v ↦ by fin_cases v <;> decide)

/-- Sharpness of the deletion bound `2 * #S ≤ n - 2` on order `2 * 5 + 1 = 11`: at `S = {9, 10}`
(`#S = 2`, `2 * #S = 5 - 1`), `remark3Tournament11 - S` contains a directed `(0, 3)`-path of
length `3` (`[0, 1, 2, 3]`) but no directed `(0, 3)`-path of length `4`. -/
theorem remark3Tournament11_sharpness :
    remark3Tournament11.IsRegularTournament ∧ Fintype.card (Fin 11) = 2 * 5 + 1 ∧
      ∃ (S : Finset (Fin 11)) (hx : (0 : Fin 11) ∉ (S : Set (Fin 11)))
        (hy : (3 : Fin 11) ∉ (S : Set (Fin 11))),
        S = {9, 10} ∧ #S = 2 ∧ 2 * #S = 5 - 1 ∧
        (remark3Tournament11.induce ((S : Set (Fin 11))ᶜ)).HasDirectedPathOfLength
          ⟨0, hx⟩ ⟨3, hy⟩ 3 ∧
        ¬ (remark3Tournament11.induce ((S : Set (Fin 11))ᶜ)).HasDirectedPathOfLength
          ⟨0, hx⟩ ⟨3, hy⟩ 4 := by
  let S : Finset (Fin 11) := {9, 10}
  have hx : (0 : Fin 11) ∉ (S : Set (Fin 11)) := by decide
  have hy : (3 : Fin 11) ∉ (S : Set (Fin 11)) := by decide
  refine ⟨isRegularTournament_remark3Tournament11, by simp, S, hx, hy, rfl, by decide, by decide,
    hasDirectedPathOfLength_three_induce_compl hx (v₁ := 1) (by decide) (v₂ := 2) (by decide) hy
      (by decide) (by decide) (by decide) (by decide), ?_⟩
  refine not_hasDirectedPathOfLength_four_induce_compl hx hy
    fun v₁ v₂ v₃ hv₁S hv₂S hv₃S hnd h01 h12 h23 h33 ↦ ?_
  have hv₁_ne3 : v₁ ≠ 3 := by simp only [List.nodup_cons, List.mem_cons] at hnd; tauto
  have hv₃_ne0 : v₃ ≠ 0 := by simp only [List.nodup_cons, List.mem_cons] at hnd; tauto
  have hv₁ : v₁ = 1 ∨ v₁ = 2 := by
    fin_cases v₁ <;> first | exact absurd h01 (by decide) | exact absurd rfl hv₁_ne3 |
      exact absurd (by decide) hv₁S | decide
  have hv₃ : v₃ = 1 ∨ v₃ = 2 := by
    fin_cases v₃ <;> first | exact absurd h33 (by decide) | exact absurd rfl hv₃_ne0 |
      exact absurd (by decide) hv₃S | decide
  rcases hv₁ with rfl | rfl <;> rcases hv₃ with rfl | rfl
  · simp only [List.nodup_cons, List.mem_cons] at hnd; tauto
  · fin_cases v₂ <;> first | exact absurd h12 (by decide) | exact absurd h23 (by decide)
  · fin_cases v₂ <;> first | exact absurd h12 (by decide) | exact absurd h23 (by decide) |
      exact absurd (by decide) hv₂S
  · simp only [List.nodup_cons, List.mem_cons] at hnd; tauto

end Remark3Sharpness

/-! ### Section 4: Order-Bound Sharpness on `Fin 9` (`2n + 1 = 9`, `main.tex` Remark 4) -/

section Remark4Sharpness

/-- Regular tournament of order `9` (`n = 4`) on vertices
`0:x, 1:y, 2:u, 3:v, 4:z, 5:a₁, 6:a₂, 7:b₁, 8:b₂` showing that `2n + 1 ≥ 11` cannot be lowered
to `9`: deleting `S = {4}` (`2 * #S + 2 = 4 ≤ n`) leaves `[0, 2, 3, 1]` of length `3` but no
`(0, 1)`-path of length `4`. -/
def remark4Tournament9 : Digraph (Fin 9) where
  Adj p q :=
    (p = 0 ∧ (q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4)) ∨ ((p = 2 ∨ p = 3 ∨ p = 4) ∧ q = 1) ∨
    ((p = 7 ∨ p = 8) ∧ (q = 2 ∨ q = 3)) ∨ ((p = 2 ∨ p = 3) ∧ (q = 5 ∨ q = 6)) ∨
    (p = 1 ∧ 5 ≤ q.1) ∨ (5 ≤ p.1 ∧ q = 0) ∨ ((p = 5 ∨ p = 6) ∧ q = 4) ∨
    (p = 4 ∧ (q = 7 ∨ q = 8)) ∨ (p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 4) ∨ (p = 4 ∧ q = 2) ∨
    (p = 5 ∧ q = 6) ∨ (p = 7 ∧ q = 8) ∨ (p = 5 ∧ q = 7) ∨ (p = 6 ∧ q = 8) ∨
    (p = 8 ∧ q = 5) ∨ (p = 6 ∧ q = 7)

/-- Definitional unfolding of `remark4Tournament9`. -/
lemma remark4Tournament9_def :
    remark4Tournament9 = ⟨fun p q : Fin 9 ↦
      (p = 0 ∧ (q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4)) ∨ ((p = 2 ∨ p = 3 ∨ p = 4) ∧ q = 1) ∨
      ((p = 7 ∨ p = 8) ∧ (q = 2 ∨ q = 3)) ∨ ((p = 2 ∨ p = 3) ∧ (q = 5 ∨ q = 6)) ∨
      (p = 1 ∧ 5 ≤ q.1) ∨ (5 ≤ p.1 ∧ q = 0) ∨ ((p = 5 ∨ p = 6) ∧ q = 4) ∨
      (p = 4 ∧ (q = 7 ∨ q = 8)) ∨ (p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 4) ∨ (p = 4 ∧ q = 2) ∨
      (p = 5 ∧ q = 6) ∨ (p = 7 ∧ q = 8) ∨ (p = 5 ∧ q = 7) ∨ (p = 6 ∧ q = 8) ∨
      (p = 8 ∧ q = 5) ∨ (p = 6 ∧ q = 7)⟩ := by rfl

/-- Adjacency characterization for `remark4Tournament9`. -/
@[simp, grind =] theorem remark4Tournament9_adj (p q : Fin 9) :
    remark4Tournament9.Adj p q ↔
      (p = 0 ∧ (q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4)) ∨ ((p = 2 ∨ p = 3 ∨ p = 4) ∧ q = 1) ∨
      ((p = 7 ∨ p = 8) ∧ (q = 2 ∨ q = 3)) ∨ ((p = 2 ∨ p = 3) ∧ (q = 5 ∨ q = 6)) ∨
      (p = 1 ∧ 5 ≤ q.1) ∨ (5 ≤ p.1 ∧ q = 0) ∨ ((p = 5 ∨ p = 6) ∧ q = 4) ∨
      (p = 4 ∧ (q = 7 ∨ q = 8)) ∨ (p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 4) ∨ (p = 4 ∧ q = 2) ∨
      (p = 5 ∧ q = 6) ∨ (p = 7 ∧ q = 8) ∨ (p = 5 ∧ q = 7) ∨ (p = 6 ∧ q = 8) ∨
      (p = 8 ∧ q = 5) ∨ (p = 6 ∧ q = 7) := by rfl

/-- Decidable adjacency instance for `remark4Tournament9`. -/
instance instDecidableRelRemark4Tournament9Adj : DecidableRel remark4Tournament9.Adj :=
  fun p q ↦ decidable_of_iff' _ (remark4Tournament9_adj p q)

/-- `remark4Tournament9` is a regular tournament on `Fin 9`. -/
theorem isRegularTournament_remark4Tournament9 : remark4Tournament9.IsRegularTournament := by
  exact isRegularTournament_of_fin_inDegree_lt
    (isTournament_of_fin_dichotomy (by decide) (fun u ↦ by fin_cases u <;> decide))
    (fun v ↦ by fin_cases v <;> decide)

/-- Sharpness of the order lower bound `2n + 1 ≥ 11` (`n ≥ 5`): `remark4Tournament9` is regular of
order `2 * 4 + 1 = 9`, and at `S = {4}` (`#S = 1`, `2 * #S + 2 ≤ 4`) the subtournament
`remark4Tournament9 - S` contains a directed `(0, 1)`-path of length `3` (`[0, 2, 3, 1]`) but no
directed `(0, 1)`-path of length `4`. -/
theorem remark4Tournament9_sharpness :
    remark4Tournament9.IsRegularTournament ∧ Fintype.card (Fin 9) = 2 * 4 + 1 ∧
      ∃ (S : Finset (Fin 9)) (hx : (0 : Fin 9) ∉ (S : Set (Fin 9)))
        (hy : (1 : Fin 9) ∉ (S : Set (Fin 9))),
        S = {4} ∧ #S = 1 ∧ 2 * #S + 2 ≤ 4 ∧
        (remark4Tournament9.induce ((S : Set (Fin 9))ᶜ)).HasDirectedPathOfLength
          ⟨0, hx⟩ ⟨1, hy⟩ 3 ∧
        ¬ (remark4Tournament9.induce ((S : Set (Fin 9))ᶜ)).HasDirectedPathOfLength
          ⟨0, hx⟩ ⟨1, hy⟩ 4 := by
  let S : Finset (Fin 9) := {4}
  have hx : (0 : Fin 9) ∉ (S : Set (Fin 9)) := by decide
  have hy : (1 : Fin 9) ∉ (S : Set (Fin 9)) := by decide
  refine ⟨isRegularTournament_remark4Tournament9, by simp, S, hx, hy, rfl, by decide, by decide,
    hasDirectedPathOfLength_three_induce_compl hx (v₁ := 2) (by decide) (v₂ := 3) (by decide) hy
      (by decide) (by decide) (by decide) (by decide), ?_⟩
  refine not_hasDirectedPathOfLength_four_induce_compl hx hy
    fun v₁ v₂ v₃ hv₁S hv₂S hv₃S hnd h01 h12 h23 h31 ↦ ?_
  have hv₁_ne1 : v₁ ≠ 1 := by simp only [List.nodup_cons, List.mem_cons] at hnd; tauto
  have hv₃_ne0 : v₃ ≠ 0 := by simp only [List.nodup_cons, List.mem_cons] at hnd; tauto
  have hv₁ : v₁ = 2 ∨ v₁ = 3 := by
    fin_cases v₁ <;> first | exact absurd h01 (by decide) | exact absurd rfl hv₁_ne1 |
      exact absurd (by decide) hv₁S | decide
  have hv₃ : v₃ = 2 ∨ v₃ = 3 := by
    fin_cases v₃ <;> first | exact absurd h31 (by decide) | exact absurd rfl hv₃_ne0 |
      exact absurd (by decide) hv₃S | decide
  rcases hv₁ with rfl | rfl <;> rcases hv₃ with rfl | rfl
  · simp only [List.nodup_cons, List.mem_cons] at hnd; tauto
  · fin_cases v₂ <;> first | exact absurd h12 (by decide) | exact absurd h23 (by decide)
  · fin_cases v₂ <;> first | exact absurd h12 (by decide) | exact absurd h23 (by decide) |
      exact absurd (by decide) hv₂S
  · simp only [List.nodup_cons, List.mem_cons] at hnd; tauto

end Remark4Sharpness

/-! ### Section 5: `{3, 4}`-Path Fallback Sharpness
(`main.tex` (ii) / Lemma 3.2(ii)) -/

section Section3Sharpness

/-- Regular tournament of order `11` (`n = 5`) on `{0:x, 1:y, 2:z} ∪ A ∪ S`
(`A = {3, 4, 5, 6, 7}`, `S = {8, 9, 10}`) where `{z} ∪ A ∪ S` carries a regular tournament of
order `9`; deleting `S` (`#S = 3 = (5 + 1) / 2`) destroys all `(x, y)`-paths of length `≥ 3`. -/
def lemma32iiSharpness11 : Digraph (Fin 11) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2 ∨ 8 ≤ v.1)) ∨ ((3 ≤ u.1 ∧ u.1 ≤ 7) ∧ v = 0) ∨
    ((u = 2 ∨ 8 ≤ u.1) ∧ v = 1) ∨ (u = 1 ∧ 3 ≤ v.1 ∧ v.1 ≤ 7) ∨
    (2 ≤ u.1 ∧ 2 ≤ v.1 ∧ 1 ≤ (v.1 + 9 - u.1) % 9 ∧ (v.1 + 9 - u.1) % 9 ≤ 4)

/-- Definitional unfolding of `lemma32iiSharpness11`. -/
lemma lemma32iiSharpness11_def :
    lemma32iiSharpness11 = ⟨fun u v : Fin 11 ↦
      (u = 0 ∧ (v = 1 ∨ v = 2 ∨ 8 ≤ v.1)) ∨ ((3 ≤ u.1 ∧ u.1 ≤ 7) ∧ v = 0) ∨
      ((u = 2 ∨ 8 ≤ u.1) ∧ v = 1) ∨ (u = 1 ∧ 3 ≤ v.1 ∧ v.1 ≤ 7) ∨
      (2 ≤ u.1 ∧ 2 ≤ v.1 ∧ 1 ≤ (v.1 + 9 - u.1) % 9 ∧ (v.1 + 9 - u.1) % 9 ≤ 4)⟩ := by rfl

/-- Adjacency characterization for `lemma32iiSharpness11`. -/
@[simp, grind =] theorem lemma32iiSharpness11_adj (u v : Fin 11) :
    lemma32iiSharpness11.Adj u v ↔
      (u = 0 ∧ (v = 1 ∨ v = 2 ∨ 8 ≤ v.1)) ∨ ((3 ≤ u.1 ∧ u.1 ≤ 7) ∧ v = 0) ∨
      ((u = 2 ∨ 8 ≤ u.1) ∧ v = 1) ∨ (u = 1 ∧ 3 ≤ v.1 ∧ v.1 ≤ 7) ∨
      (2 ≤ u.1 ∧ 2 ≤ v.1 ∧ 1 ≤ (v.1 + 9 - u.1) % 9 ∧ (v.1 + 9 - u.1) % 9 ≤ 4) := by rfl

/-- Decidable adjacency instance for `lemma32iiSharpness11`. -/
instance instDecidableRelLemma32iiSharpness11Adj : DecidableRel lemma32iiSharpness11.Adj :=
  fun u v ↦ decidable_of_iff' _ (lemma32iiSharpness11_adj u v)

/-- `lemma32iiSharpness11` is a regular tournament on `Fin 11`. -/
theorem isRegularTournament_lemma32iiSharpness11 :
    lemma32iiSharpness11.IsRegularTournament := by
  exact isRegularTournament_of_fin_inDegree_lt
    (isTournament_of_fin_dichotomy (by decide) (fun u ↦ by fin_cases u <;> decide))
    (fun v ↦ by fin_cases v <;> decide)

/-- Sharpness of `2 * #S ≤ n` for the `{3, 4}`-path fallback at `n = 5`: `lemma32iiSharpness11` is
regular of order `11 = 2 * 5 + 1`, and for `S = {8, 9, 10}` (`#S = 3`, `2 * #S = 5 + 1`) the
subtournament `lemma32iiSharpness11 - S` has no `(0, 1)`-path of any length `r ≥ 3` (in particular,
neither length `3` nor length `4`). -/
theorem lemma32iiSharpness11_sharpness :
    lemma32iiSharpness11.IsRegularTournament ∧ Fintype.card (Fin 11) = 2 * 5 + 1 ∧
      ∃ (S : Finset (Fin 11)) (hx : (0 : Fin 11) ∉ (S : Set (Fin 11)))
        (hy : (1 : Fin 11) ∉ (S : Set (Fin 11))),
        S = {8, 9, 10} ∧ #S = 3 ∧ 2 * #S = 5 + 1 ∧
        (∀ r : ℕ, 3 ≤ r →
          ¬ (lemma32iiSharpness11.induce ((S : Set (Fin 11))ᶜ)).HasDirectedPathOfLength
            ⟨0, hx⟩ ⟨1, hy⟩ r) ∧
        ¬ (lemma32iiSharpness11.induce ((S : Set (Fin 11))ᶜ)).HasDirectedPathOfLength
          ⟨0, hx⟩ ⟨1, hy⟩ 3 ∧
        ¬ (lemma32iiSharpness11.induce ((S : Set (Fin 11))ᶜ)).HasDirectedPathOfLength
          ⟨0, hx⟩ ⟨1, hy⟩ 4 := by
  let S : Finset (Fin 11) := {8, 9, 10}
  have hx : (0 : Fin 11) ∉ (S : Set (Fin 11)) := by decide
  have hy : (1 : Fin 11) ∉ (S : Set (Fin 11)) := by decide
  have hno : ∀ r : ℕ, 3 ≤ r →
      ¬ (lemma32iiSharpness11.induce ((S : Set (Fin 11))ᶜ)).HasDirectedPathOfLength
        ⟨0, hx⟩ ⟨1, hy⟩ r := fun _ hr ↦
    not_hasDirectedPathOfLength_ge_three_of_unique_bridge
      (D := lemma32iiSharpness11) (z := 2) hx hy
      (fun w hwS hwy hadj ↦ by
        fin_cases w <;> first | exact absurd hadj (by decide) | exact absurd rfl hwy |
          exact absurd (by decide) hwS | rfl)
      (fun w hwS hwx hadj ↦ by
        fin_cases w <;> first | exact absurd hadj (by decide) | exact absurd rfl hwx |
          exact absurd (by decide) hwS | rfl) hr
  exact ⟨isRegularTournament_lemma32iiSharpness11, by simp, S, hx, hy, rfl, by decide, by decide,
    hno, hno 3 le_rfl, hno 4 (by decide)⟩

/-- Regular tournament of order `9` (`n = 4`) on `{0:x, 1:y, 2:z} ∪ B ∪ S` (`B = {3, 4, 5, 6}`,
`S = {7, 8}`) showing that `n ≥ 5` is sharp for the `{3, 4}`-path fallback when `2 * #S ≤ n`. -/
def lemma32iiOrderSharpness9 : Digraph (Fin 9) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2 ∨ 7 ≤ v.1)) ∨ ((3 ≤ u.1 ∧ u.1 ≤ 6) ∧ v = 0) ∨
    ((u = 2 ∨ 7 ≤ u.1) ∧ v = 1) ∨ (u = 1 ∧ 3 ≤ v.1 ∧ v.1 ≤ 6) ∨
    (2 ≤ u.1 ∧ 2 ≤ v.1 ∧ 1 ≤ (v.1 + 7 - u.1) % 7 ∧ (v.1 + 7 - u.1) % 7 ≤ 3)

/-- Definitional unfolding of `lemma32iiOrderSharpness9`. -/
lemma lemma32iiOrderSharpness9_def :
    lemma32iiOrderSharpness9 = ⟨fun u v : Fin 9 ↦
      (u = 0 ∧ (v = 1 ∨ v = 2 ∨ 7 ≤ v.1)) ∨ ((3 ≤ u.1 ∧ u.1 ≤ 6) ∧ v = 0) ∨
      ((u = 2 ∨ 7 ≤ u.1) ∧ v = 1) ∨ (u = 1 ∧ 3 ≤ v.1 ∧ v.1 ≤ 6) ∨
      (2 ≤ u.1 ∧ 2 ≤ v.1 ∧ 1 ≤ (v.1 + 7 - u.1) % 7 ∧ (v.1 + 7 - u.1) % 7 ≤ 3)⟩ := by rfl

/-- Adjacency characterization for `lemma32iiOrderSharpness9`. -/
@[simp, grind =] theorem lemma32iiOrderSharpness9_adj (u v : Fin 9) :
    lemma32iiOrderSharpness9.Adj u v ↔
      (u = 0 ∧ (v = 1 ∨ v = 2 ∨ 7 ≤ v.1)) ∨ ((3 ≤ u.1 ∧ u.1 ≤ 6) ∧ v = 0) ∨
      ((u = 2 ∨ 7 ≤ u.1) ∧ v = 1) ∨ (u = 1 ∧ 3 ≤ v.1 ∧ v.1 ≤ 6) ∨
      (2 ≤ u.1 ∧ 2 ≤ v.1 ∧ 1 ≤ (v.1 + 7 - u.1) % 7 ∧ (v.1 + 7 - u.1) % 7 ≤ 3) := by rfl

/-- Decidable adjacency instance for `lemma32iiOrderSharpness9`. -/
instance instDecidableRelLemma32iiOrderSharpness9Adj :
    DecidableRel lemma32iiOrderSharpness9.Adj :=
  fun u v ↦ decidable_of_iff' _ (lemma32iiOrderSharpness9_adj u v)

/-- `lemma32iiOrderSharpness9` is a regular tournament on `Fin 9`. -/
theorem isRegularTournament_lemma32iiOrderSharpness9 :
    lemma32iiOrderSharpness9.IsRegularTournament := by
  exact isRegularTournament_of_fin_inDegree_lt
    (isTournament_of_fin_dichotomy (by decide) (fun u ↦ by fin_cases u <;> decide))
    (fun v ↦ by fin_cases v <;> decide)

/-- Sharpness of `n ≥ 5` for the `{3, 4}`-path fallback: `lemma32iiOrderSharpness9` is regular of
order `9 = 2 * 4 + 1` with `S = {7, 8}` satisfying `2 * #S ≤ 4`, yet `lemma32iiOrderSharpness9 - S`
has neither a length-`3` nor a length-`4` `(0, 1)`-path. -/
theorem lemma32iiOrderSharpness9_sharpness :
    lemma32iiOrderSharpness9.IsRegularTournament ∧ Fintype.card (Fin 9) = 2 * 4 + 1 ∧
      ∃ (S : Finset (Fin 9)) (hx : (0 : Fin 9) ∉ (S : Set (Fin 9)))
        (hy : (1 : Fin 9) ∉ (S : Set (Fin 9))),
        S = {7, 8} ∧ #S = 2 ∧ 2 * #S ≤ 4 ∧
        ¬ (lemma32iiOrderSharpness9.induce ((S : Set (Fin 9))ᶜ)).HasDirectedPathOfLength
          ⟨0, hx⟩ ⟨1, hy⟩ 3 ∧
        ¬ (lemma32iiOrderSharpness9.induce ((S : Set (Fin 9))ᶜ)).HasDirectedPathOfLength
          ⟨0, hx⟩ ⟨1, hy⟩ 4 := by
  let S : Finset (Fin 9) := {7, 8}
  have hx : (0 : Fin 9) ∉ (S : Set (Fin 9)) := by decide
  have hy : (1 : Fin 9) ∉ (S : Set (Fin 9)) := by decide
  have hno : ∀ r : ℕ, 3 ≤ r →
      ¬ (lemma32iiOrderSharpness9.induce ((S : Set (Fin 9))ᶜ)).HasDirectedPathOfLength
        ⟨0, hx⟩ ⟨1, hy⟩ r := fun _ hr ↦
    not_hasDirectedPathOfLength_ge_three_of_unique_bridge
      (D := lemma32iiOrderSharpness9) (z := 2) hx hy
      (fun w hwS hwy hadj ↦ by
        fin_cases w <;> first | exact absurd hadj (by decide) | exact absurd rfl hwy |
          exact absurd (by decide) hwS | rfl)
      (fun w hwS hwx hadj ↦ by
        fin_cases w <;> first | exact absurd hadj (by decide) | exact absurd rfl hwx |
          exact absurd (by decide) hwS | rfl) hr
  exact ⟨isRegularTournament_lemma32iiOrderSharpness9, by simp, S, hx, hy, rfl, by decide,
    by decide, hno 3 le_rfl, hno 4 (by decide)⟩

end Section3Sharpness

/-! ### Section 6: Non-Degenerate Intended-Domain Joint Non-Vacuity Witness
(`main.tex`  / Theorem 1.5) -/

section JointNonVacuity

/-- Non-degenerate intended-domain joint non-vacuity witness on `cycRegTournament 6` (`Fin 13`,
`n = 6 ≥ 5`) with nonempty deleted vertex set `S = {11, 12}` attaining `2 * #S + 2 = 6 ≤ n`,
distinct surviving vertices `x = 0`, `y = 4`, and explicit `(0, 4)`-paths `[0, 1, 2, 4]` of length
`3` and `[0, 1, 2, 3, 4]` of length `4` in `(cycRegTournament 6) - S`. -/
theorem theorem_1_5_joint_nonvacuity :
    (cycRegTournament 6).IsRegularTournament ∧ Fintype.card (Fin 13) = 2 * 6 + 1 ∧ 5 ≤ 6 ∧
      ∃ (S : Finset (Fin 13)) (hx : (0 : Fin 13) ∉ (S : Set (Fin 13)))
        (hy : (4 : Fin 13) ∉ (S : Set (Fin 13))),
        S = {11, 12} ∧ S.Nonempty ∧ #S = 2 ∧ 2 * #S + 2 ≤ 6 ∧
        (0 : Fin 13) ≠ 4 ∧ 3 ≤ 3 ∧ 3 ≤ 2 * 6 - #S - 1 ∧
        ((cycRegTournament 6).induce ((S : Set (Fin 13))ᶜ)).HasDirectedPathOfLength
          ⟨0, hx⟩ ⟨4, hy⟩ 3 ∧
        ((cycRegTournament 6).induce ((S : Set (Fin 13))ᶜ)).HasDirectedPathOfLength
          ⟨0, hx⟩ ⟨4, hy⟩ 4 := by
  let S : Finset (Fin 13) := {11, 12}
  have hx : (0 : Fin 13) ∉ (S : Set (Fin 13)) := by decide
  have hy : (4 : Fin 13) ∉ (S : Set (Fin 13)) := by decide
  exact ⟨isRegularTournament_cycRegTournament 6, by simp, by decide, S, hx, hy, rfl, by decide,
    by decide, by decide, by decide, le_rfl, by decide,
    hasDirectedPathOfLength_three_induce_compl hx (v₁ := 1) (by decide) (v₂ := 2) (by decide) hy
      (by decide) (by decide) (by decide) (by decide),
    hasDirectedPathOfLength_four_induce_compl hx (v₁ := 1) (by decide) (v₂ := 2) (by decide)
      (v₃ := 3) (by decide) hy (by decide) (by decide) (by decide) (by decide) (by decide)⟩

end JointNonVacuity

end Papers.arxiv_2112_08807
