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

public import Papers.arxiv_2112_08807.SharpnessWitnesses

/-!
# Companion Sharpness Constructions on Orders 7, 13, and 15

This module formalizes the three companion finite sharpness constructions from Sections 1 and 3 of
Darbinyan and Gutin (`arXiv:2112.08807v1`, `main.tex`) under
standard Lean axioms:

1. **Even-`n` deletion-bound sharpness on `Fin 13` (`n = 6`, `#S = 3 = n / 2`)**
   (`Papers.arxiv_2112_08807.remark3Tournament13`,
   `Papers.arxiv_2112_08807.remark3Tournament13_sharpness` — `main.tex` Section 1 Remark 3,
   L164–166): a regular tournament of order `2 * 6 + 1 = 13` containing `S = {10, 11, 12}` of size
   `6 / 2 = 3` such that `T - S` has a directed `(0, 3)`-path of length `3` (`[0, 1, 2, 3]`) and no
   directed `(0, 3)`-path of length `4`.
2. **Order-`7` sharpness for the `{3, 4}`-path fallback (`n = 3`, `#S = 1 ≤ n / 2`)**
   (`Papers.arxiv_2112_08807.lemma32iiOrderSharpness7`,
   `Papers.arxiv_2112_08807.lemma32iiOrderSharpness7_sharpness` — `main.tex` Section 3,
   L283–289): a regular tournament of order `2 * 3 + 1 = 7` on `{x, y, z} ∪ B ∪ S` (`#B = 3`,
   `#S = 1`) for which `T - S` contains neither a length-`3` nor a length-`4` `(x, y)`-path.
3. **Order-`15` deletion-bound sharpness construction `(b)` (`n = 7`, `#S = 4 = (n + 1) / 2`)**
   (`Papers.arxiv_2112_08807.lemma32iiSharpness15`,
   `Papers.arxiv_2112_08807.lemma32iiSharpness15_sharpness` — `main.tex` Section 3 `(b)`,
   L300–314): the explicit `15`-vertex regular tournament on `{x, y, z, u, v} ∪ A ∪ B ∪ S`
   (`#A = #B = 3`, `#S = 4`) where `T - S` contains no `(x, y)`-path of length `3` or `4`, yet
   contains a directed `(x, y)`-path of every length `r ∈ {5, 6, 7, 8, 9, 10}`.

## Main declarations

- `Papers.arxiv_2112_08807.remark3InNeighbors13`,
  `Papers.arxiv_2112_08807.remark3Tournament13`,
  `Papers.arxiv_2112_08807.isRegularTournament_remark3Tournament13`,
  `Papers.arxiv_2112_08807.remark3Tournament13_sharpness`
- `Papers.arxiv_2112_08807.lemma32iiOrderSharpness7`,
  `Papers.arxiv_2112_08807.isRegularTournament_lemma32iiOrderSharpness7`,
  `Papers.arxiv_2112_08807.lemma32iiOrderSharpness7_sharpness`
- `Papers.arxiv_2112_08807.lemma32iiSharpness15InNeighbors`,
  `Papers.arxiv_2112_08807.lemma32iiSharpness15`,
  `Papers.arxiv_2112_08807.isRegularTournament_lemma32iiSharpness15`,
  `Papers.arxiv_2112_08807.lemma32iiSharpness15_sharpness`

## Source correspondence

- `main.tex`: Section 1 Remark 3 (`2n + 1 = 13`, L164–166) and
  Section 3 (ii) sharpness (`2n + 1 = 7`, L283–289; `(b)` `2n + 1 = 15`, L300–314).

## Formalization Notes

- None in this module; see `README.md#formalization-notes` for paper-level statement notes.
-/

public section

namespace Papers.arxiv_2112_08807

open Digraph Finset Function

/-! ### Section 1: Internal Finite Verification Helpers -/

section Helpers

private lemma isTournament_of_fin_dichotomy' {N : ℕ} {D : Digraph (Fin N)}
    (hloop : ∀ u : Fin N, ¬ D.Adj u u)
    (hdich : ∀ u : Fin N, ∀ v : Fin N, u ≠ v → (D.Adj u v ↔ ¬ D.Adj v u)) :
    D.IsTournament := by
  rw [isTournament_iff_isLoopless_and_forall_ne, isLoopless_iff]
  exact ⟨hloop, fun u v hne ↦ hdich u v hne⟩

private lemma isRegularTournament_of_fin_inDegree_lt' {N : ℕ} {D : Digraph (Fin N)}
    [DecidableRel D.Adj] (hT : D.IsTournament)
    (hin : ∀ v : Fin N, 2 * #{u : Fin N | D.Adj u v} < N) : D.IsRegularTournament := by
  refine hT.isRegularTournament_of_forall_two_mul_inDegree_lt fun v ↦ ?_
  rw [inDegree_eq_card_filter, Fintype.card_fin]; exact hin v

private lemma hasDirectedPathOfLength_induce_compl_of_list {V : Type*} {D : Digraph V}
    {S : Finset V} {x y : V} (hx : x ∉ (S : Set V)) (hy : y ∉ (S : Set V))
    {r : ℕ} (L : List V) (hS : ∀ w ∈ L, w ∉ (S : Set V))
    (hne : L ≠ []) (hhead : L.head? = some x) (hlast : L.getLast? = some y)
    (hnd : L.Nodup) (hch : L.IsChain D.Adj) (hlen : L.length = r + 1) :
    (D.induce ((S : Set V)ᶜ)).HasDirectedPathOfLength ⟨x, hx⟩ ⟨y, hy⟩ r := by
  let Q : List ↑((S : Set V)ᶜ) := L.pmap (fun w (hw : w ∉ (S : Set V)) ↦ ⟨w, hw⟩) hS
  have hmap : Q.map Subtype.val = L := by
    rw [List.map_pmap]; exact List.pmap_eq_self.mpr fun _ _ ↦ rfl
  have hQne : Q ≠ [] := fun hnil ↦ hne (by simpa [hnil] using hmap.symm)
  have hQnd : Q.Nodup := List.Nodup.of_map Subtype.val (hmap.symm ▸ hnd)
  have hQch : Q.IsChain (D.induce ((S : Set V)ᶜ)).Adj :=
    ((List.isChain_map Subtype.val).mp (hmap.symm ▸ hch)).imp fun {_ _} h ↦ induce_adj.mpr h
  have hQhead : Q.head? = some ⟨x, hx⟩ := by
    apply Option.map_injective Subtype.val_injective
    rw [← List.head?_map, hmap, hhead]; rfl
  have hQlast : Q.getLast? = some ⟨y, hy⟩ := by
    apply Option.map_injective Subtype.val_injective
    rw [← List.getLast?_map, hmap, hlast]; rfl
  have hQlen : Q.length = r + 1 := by
    rw [← List.length_map Subtype.val, hmap, hlen]
  rw [hasDirectedPathOfLength_iff]
  exact ⟨Q, ⟨⟨hQne, hQnd, hQch⟩, hQhead, hQlast⟩, hQlen⟩

private lemma not_hasDirectedPathOfLength_three_induce_compl {V : Type*} {D : Digraph V}
    {S : Finset V} {u v : V} (hu : u ∉ (S : Set V)) (hv : v ∉ (S : Set V))
    (hno : ∀ v₁ v₂ : V, v₁ ∉ S → v₂ ∉ S → [u, v₁, v₂, v].Nodup →
      D.Adj u v₁ → D.Adj v₁ v₂ → D.Adj v₂ v → False) :
    ¬ (D.induce ((S : Set V)ᶜ)).HasDirectedPathOfLength ⟨u, hu⟩ ⟨v, hv⟩ 3 := by
  rw [hasDirectedPathOfLength_iff]; rintro ⟨Q, hQ, hlen⟩
  rcases Q with _ | ⟨q₀, _ | ⟨q₁, _ | ⟨q₂, _ | ⟨q₃, _ | _⟩⟩⟩⟩ <;> simp at hlen
  have hq₀ : q₀ = ⟨u, hu⟩ := by simpa using hQ.head?_eq
  have hq₃ : q₃ = ⟨v, hv⟩ := by simpa using hQ.getLast?_eq
  subst hq₀ hq₃
  have hnd : [u, q₁.1, q₂.1, v].Nodup := hQ.isDirectedPath.nodup.map Subtype.val_injective
  have hch := hQ.isDirectedPath.isChain
  simp only [List.isChain_cons_cons, List.isChain_singleton, induce_adj, and_true] at hch
  exact hno q₁.1 q₂.1 q₁.2 q₂.2 hnd hch.1 hch.2.1 hch.2.2

private lemma not_hasDirectedPathOfLength_four_induce_compl' {V : Type*} {D : Digraph V}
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

private lemma not_hasDirectedPathOfLength_ge_three_of_unique_bridge' {V : Type*} {D : Digraph V}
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

end Helpers

/-! ### Section 2: Even-`n` Deletion-Bound Sharpness on `Fin 13` (`|S| = n / 2 = 3`) -/

section Remark3EvenSharpness

/-- Explicit in-neighborhood table `N⁻(v)` on `Fin 13`
(`0:x₀, 1:x₁, 2:x₂, 3:x₃, 4:u₁, 5:u₂, 6:u₃, 7:u₄, 8:z, 9:z', 10:v₁, 11:v₂, 12:v₃`)
for `S = {10, 11, 12}`. -/
def remark3InNeighbors13 (v : Fin 13) : Finset (Fin 13) :=
  if v = 0 then {4, 5, 6, 7, 8, 9} else if v = 1 then {0, 6, 7, 8, 9, 11}
  else if v = 2 then {0, 1, 6, 7, 8, 9} else if v = 3 then {0, 1, 2, 10, 11, 12}
  else if v = 4 then {1, 2, 3, 7, 10, 11} else if v = 5 then {1, 2, 3, 4, 10, 12}
  else if v = 6 then {3, 4, 5, 10, 11, 12} else if v = 7 then {3, 5, 6, 10, 11, 12}
  else if v = 8 then {3, 4, 5, 6, 7, 12} else if v = 9 then {3, 4, 5, 6, 7, 8}
  else if v = 10 then {0, 1, 2, 8, 9, 12} else if v = 11 then {0, 2, 5, 8, 9, 10}
  else {0, 1, 2, 4, 9, 11}

/-- Definitional unfolding of `remark3InNeighbors13`. -/
lemma remark3InNeighbors13_def (v : Fin 13) :
    remark3InNeighbors13 v =
      if v = 0 then {4, 5, 6, 7, 8, 9} else if v = 1 then {0, 6, 7, 8, 9, 11}
      else if v = 2 then {0, 1, 6, 7, 8, 9} else if v = 3 then {0, 1, 2, 10, 11, 12}
      else if v = 4 then {1, 2, 3, 7, 10, 11} else if v = 5 then {1, 2, 3, 4, 10, 12}
      else if v = 6 then {3, 4, 5, 10, 11, 12} else if v = 7 then {3, 5, 6, 10, 11, 12}
      else if v = 8 then {3, 4, 5, 6, 7, 12} else if v = 9 then {3, 4, 5, 6, 7, 8}
      else if v = 10 then {0, 1, 2, 8, 9, 12} else if v = 11 then {0, 2, 5, 8, 9, 10}
      else {0, 1, 2, 4, 9, 11} := by rfl

/-- Membership characterization for `remark3InNeighbors13`. -/
@[grind =] theorem mem_remark3InNeighbors13 (u v : Fin 13) :
    u ∈ remark3InNeighbors13 v ↔
      u ∈ (if v = 0 then ({4, 5, 6, 7, 8, 9} : Finset (Fin 13))
        else if v = 1 then {0, 6, 7, 8, 9, 11}
        else if v = 2 then {0, 1, 6, 7, 8, 9} else if v = 3 then {0, 1, 2, 10, 11, 12}
        else if v = 4 then {1, 2, 3, 7, 10, 11} else if v = 5 then {1, 2, 3, 4, 10, 12}
        else if v = 6 then {3, 4, 5, 10, 11, 12} else if v = 7 then {3, 5, 6, 10, 11, 12}
        else if v = 8 then {3, 4, 5, 6, 7, 12} else if v = 9 then {3, 4, 5, 6, 7, 8}
        else if v = 10 then {0, 1, 2, 8, 9, 12} else if v = 11 then {0, 2, 5, 8, 9, 10}
        else {0, 1, 2, 4, 9, 11}) := by rfl

/-- Regular tournament of order `13` (`n = 6`) defined from `remark3InNeighbors13` so that deleting
`S = {10, 11, 12}` (`#S = 3 = 6 / 2`) leaves a directed `(0, 3)`-path of length `3` but no
`(0, 3)`-path of length `4`. -/
def remark3Tournament13 : Digraph (Fin 13) where
  Adj u v := u ∈ remark3InNeighbors13 v

/-- Definitional unfolding of `remark3Tournament13`. -/
lemma remark3Tournament13_def :
    remark3Tournament13 = ⟨fun u v : Fin 13 ↦ u ∈ remark3InNeighbors13 v⟩ := by rfl

/-- Adjacency characterization for `remark3Tournament13`. -/
@[simp, grind =] theorem remark3Tournament13_adj (u v : Fin 13) :
    remark3Tournament13.Adj u v ↔ u ∈ remark3InNeighbors13 v := by rfl

/-- Decidable adjacency instance for `remark3Tournament13`. -/
instance instDecidableRelRemark3Tournament13Adj : DecidableRel remark3Tournament13.Adj :=
  fun u v ↦ decidable_of_iff' _ (remark3Tournament13_adj u v)

/-- `remark3Tournament13` is a regular tournament on `Fin 13`. -/
theorem isRegularTournament_remark3Tournament13 : remark3Tournament13.IsRegularTournament := by
  exact isRegularTournament_of_fin_inDegree_lt'
    (isTournament_of_fin_dichotomy' (by decide) (fun u ↦ by fin_cases u <;> decide))
    (fun v ↦ by fin_cases v <;> decide)

/-- Sharpness of the deletion bound `2 * #S ≤ n - 2` at even `n = 6` (`2 * 6 + 1 = 13`): at
`S = {10, 11, 12}` (`#S = 3 = 6 / 2`), `remark3Tournament13 - S` contains a directed `(0, 3)`-path
of length `3` (`[0, 1, 2, 3]`) but no directed `(0, 3)`-path of length `4`. -/
theorem remark3Tournament13_sharpness :
    remark3Tournament13.IsRegularTournament ∧ Fintype.card (Fin 13) = 2 * 6 + 1 ∧
      ∃ (S : Finset (Fin 13)) (hx : (0 : Fin 13) ∉ (S : Set (Fin 13)))
        (hy : (3 : Fin 13) ∉ (S : Set (Fin 13))),
        S = {10, 11, 12} ∧ #S = 3 ∧ 2 * #S = 6 ∧ (0 : Fin 13) ≠ 3 ∧
        (remark3Tournament13.induce ((S : Set (Fin 13))ᶜ)).HasDirectedPathOfLength
          ⟨0, hx⟩ ⟨3, hy⟩ 3 ∧
        ¬ (remark3Tournament13.induce ((S : Set (Fin 13))ᶜ)).HasDirectedPathOfLength
          ⟨0, hx⟩ ⟨3, hy⟩ 4 := by
  let S : Finset (Fin 13) := {10, 11, 12}
  have hx : (0 : Fin 13) ∉ (S : Set (Fin 13)) := by decide
  have hy : (3 : Fin 13) ∉ (S : Set (Fin 13)) := by decide
  refine ⟨isRegularTournament_remark3Tournament13, by simp, S, hx, hy, rfl, by decide, by decide,
    by decide, hasDirectedPathOfLength_induce_compl_of_list hx hy [0, 1, 2, 3]
      (by decide) (by decide) rfl rfl (by decide) (by decide) rfl, ?_⟩
  refine not_hasDirectedPathOfLength_four_induce_compl' hx hy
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

end Remark3EvenSharpness

/-! ### Section 3: Order-`7` and Order-`15` Sharpness for `{3, 4}`-Path Fallback -/

section Section3CompanionSharpness

/-- Regular tournament of order `7` (`n = 3`) on `{0:x, 1:y, 2:z} ∪ B ∪ S` (`B = {3, 4, 5}`,
`S = {6}`) where `{z} ∪ B ∪ S` carries a rotational regular tournament of order `5`, showing that
`n ≥ 5` cannot be lowered to `n = 3` when `2 * #S ≤ n`. -/
def lemma32iiOrderSharpness7 : Digraph (Fin 7) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 6)) ∨ ((3 ≤ u.1 ∧ u.1 ≤ 5) ∧ v = 0) ∨
    ((u = 2 ∨ u = 6) ∧ v = 1) ∨ (u = 1 ∧ 3 ≤ v.1 ∧ v.1 ≤ 5) ∨
    (2 ≤ u.1 ∧ 2 ≤ v.1 ∧ 1 ≤ (v.1 + 5 - u.1) % 5 ∧ (v.1 + 5 - u.1) % 5 ≤ 2)

/-- Definitional unfolding of `lemma32iiOrderSharpness7`. -/
lemma lemma32iiOrderSharpness7_def :
    lemma32iiOrderSharpness7 = ⟨fun u v : Fin 7 ↦
      (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 6)) ∨ ((3 ≤ u.1 ∧ u.1 ≤ 5) ∧ v = 0) ∨
      ((u = 2 ∨ u = 6) ∧ v = 1) ∨ (u = 1 ∧ 3 ≤ v.1 ∧ v.1 ≤ 5) ∨
      (2 ≤ u.1 ∧ 2 ≤ v.1 ∧ 1 ≤ (v.1 + 5 - u.1) % 5 ∧ (v.1 + 5 - u.1) % 5 ≤ 2)⟩ := by rfl

/-- Adjacency characterization for `lemma32iiOrderSharpness7`. -/
@[simp, grind =] theorem lemma32iiOrderSharpness7_adj (u v : Fin 7) :
    lemma32iiOrderSharpness7.Adj u v ↔
      (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 6)) ∨ ((3 ≤ u.1 ∧ u.1 ≤ 5) ∧ v = 0) ∨
      ((u = 2 ∨ u = 6) ∧ v = 1) ∨ (u = 1 ∧ 3 ≤ v.1 ∧ v.1 ≤ 5) ∨
      (2 ≤ u.1 ∧ 2 ≤ v.1 ∧ 1 ≤ (v.1 + 5 - u.1) % 5 ∧ (v.1 + 5 - u.1) % 5 ≤ 2) := by rfl

/-- Decidable adjacency instance for `lemma32iiOrderSharpness7`. -/
instance instDecidableRelLemma32iiOrderSharpness7Adj :
    DecidableRel lemma32iiOrderSharpness7.Adj :=
  fun u v ↦ decidable_of_iff' _ (lemma32iiOrderSharpness7_adj u v)

/-- `lemma32iiOrderSharpness7` is a regular tournament on `Fin 7`. -/
theorem isRegularTournament_lemma32iiOrderSharpness7 :
    lemma32iiOrderSharpness7.IsRegularTournament := by
  exact isRegularTournament_of_fin_inDegree_lt'
    (isTournament_of_fin_dichotomy' (by decide) (fun u ↦ by fin_cases u <;> decide))
    (fun v ↦ by fin_cases v <;> decide)

/-- Sharpness of `n ≥ 5` at `n = 3` (`2 * 3 + 1 = 7`): `lemma32iiOrderSharpness7` is regular of
order `7` with `S = {6}` (`#S = 1`, `2 * #S ≤ 3`), yet `lemma32iiOrderSharpness7 - S` has neither a
length-`3` nor a length-`4` `(0, 1)`-path. -/
theorem lemma32iiOrderSharpness7_sharpness :
    lemma32iiOrderSharpness7.IsRegularTournament ∧ Fintype.card (Fin 7) = 2 * 3 + 1 ∧
      ∃ (S : Finset (Fin 7)) (hx : (0 : Fin 7) ∉ (S : Set (Fin 7)))
        (hy : (1 : Fin 7) ∉ (S : Set (Fin 7))),
        S = {6} ∧ #S = 1 ∧ 2 * #S ≤ 3 ∧
        ¬ (lemma32iiOrderSharpness7.induce ((S : Set (Fin 7))ᶜ)).HasDirectedPathOfLength
          ⟨0, hx⟩ ⟨1, hy⟩ 3 ∧
        ¬ (lemma32iiOrderSharpness7.induce ((S : Set (Fin 7))ᶜ)).HasDirectedPathOfLength
          ⟨0, hx⟩ ⟨1, hy⟩ 4 := by
  let S : Finset (Fin 7) := {6}
  have hx : (0 : Fin 7) ∉ (S : Set (Fin 7)) := by decide
  have hy : (1 : Fin 7) ∉ (S : Set (Fin 7)) := by decide
  have hno : ∀ r : ℕ, 3 ≤ r →
      ¬ (lemma32iiOrderSharpness7.induce ((S : Set (Fin 7))ᶜ)).HasDirectedPathOfLength
        ⟨0, hx⟩ ⟨1, hy⟩ r := fun _ hr ↦
    not_hasDirectedPathOfLength_ge_three_of_unique_bridge'
      (D := lemma32iiOrderSharpness7) (z := 2) hx hy
      (fun w hwS hwy hadj ↦ by
        fin_cases w <;> first | exact absurd hadj (by decide) | exact absurd rfl hwy |
          exact absurd (by decide) hwS | rfl)
      (fun w hwS hwx hadj ↦ by
        fin_cases w <;> first | exact absurd hadj (by decide) | exact absurd rfl hwx |
          exact absurd (by decide) hwS | rfl) hr
  exact ⟨isRegularTournament_lemma32iiOrderSharpness7, by simp, S, hx, hy, rfl, by decide,
    by decide, hno 3 le_rfl, hno 4 (by decide)⟩

/-- Explicit in-neighborhood table `N⁻(w)` on `Fin 15`
(`0:x, 1:y, 2:z, 3:u, 4:v`, `A = {5, 6, 7}`, `B = {8, 9, 10}`, `S = {11:a₁, 12:a₂, 13:b₁, 14:b₂}`)
for the `15`-vertex regular tournament where `T - S` lacks `(x, y)`-paths of lengths `3` and `4`
yet contains `(x, y)`-paths of every length `5, 6, ..., 10`. -/
def lemma32iiSharpness15InNeighbors (w : Fin 15) : Finset (Fin 15) :=
  if w = 0 then {4, 5, 6, 7, 8, 9, 10}
  else if w = 1 then {0, 2, 4, 11, 12, 13, 14}
  else if w = 2 then {0, 4, 8, 9, 10, 13, 14}
  else if w = 3 then {0, 1, 2, 4, 8, 9, 10}
  else if w = 4 then {8, 9, 10, 11, 12, 13, 14}
  else if w = 5 then {1, 2, 3, 4, 7, 13, 14}
  else if w = 6 then {1, 2, 3, 4, 5, 13, 14}
  else if w = 7 then {1, 2, 3, 4, 6, 13, 14}
  else if w = 8 then {1, 5, 6, 7, 10, 11, 12}
  else if w = 9 then {1, 5, 6, 7, 8, 11, 12}
  else if w = 10 then {1, 5, 6, 7, 9, 11, 12}
  else if w = 11 then {0, 2, 3, 5, 6, 7, 14}
  else if w = 12 then {0, 2, 3, 5, 6, 7, 11}
  else if w = 13 then {0, 3, 8, 9, 10, 11, 12}
  else {0, 3, 8, 9, 10, 12, 13}

/-- Definitional unfolding of `lemma32iiSharpness15InNeighbors`. -/
lemma lemma32iiSharpness15InNeighbors_def (w : Fin 15) :
    lemma32iiSharpness15InNeighbors w =
      if w = 0 then {4, 5, 6, 7, 8, 9, 10}
      else if w = 1 then {0, 2, 4, 11, 12, 13, 14}
      else if w = 2 then {0, 4, 8, 9, 10, 13, 14}
      else if w = 3 then {0, 1, 2, 4, 8, 9, 10}
      else if w = 4 then {8, 9, 10, 11, 12, 13, 14}
      else if w = 5 then {1, 2, 3, 4, 7, 13, 14}
      else if w = 6 then {1, 2, 3, 4, 5, 13, 14}
      else if w = 7 then {1, 2, 3, 4, 6, 13, 14}
      else if w = 8 then {1, 5, 6, 7, 10, 11, 12}
      else if w = 9 then {1, 5, 6, 7, 8, 11, 12}
      else if w = 10 then {1, 5, 6, 7, 9, 11, 12}
      else if w = 11 then {0, 2, 3, 5, 6, 7, 14}
      else if w = 12 then {0, 2, 3, 5, 6, 7, 11}
      else if w = 13 then {0, 3, 8, 9, 10, 11, 12}
      else {0, 3, 8, 9, 10, 12, 13} := by rfl

/-- Membership characterization for `lemma32iiSharpness15InNeighbors`. -/
@[grind =] theorem mem_lemma32iiSharpness15InNeighbors (p q : Fin 15) :
    p ∈ lemma32iiSharpness15InNeighbors q ↔
      p ∈ (if q = 0 then ({4, 5, 6, 7, 8, 9, 10} : Finset (Fin 15))
        else if q = 1 then {0, 2, 4, 11, 12, 13, 14}
        else if q = 2 then {0, 4, 8, 9, 10, 13, 14}
        else if q = 3 then {0, 1, 2, 4, 8, 9, 10}
        else if q = 4 then {8, 9, 10, 11, 12, 13, 14}
        else if q = 5 then {1, 2, 3, 4, 7, 13, 14}
        else if q = 6 then {1, 2, 3, 4, 5, 13, 14}
        else if q = 7 then {1, 2, 3, 4, 6, 13, 14}
        else if q = 8 then {1, 5, 6, 7, 10, 11, 12}
        else if q = 9 then {1, 5, 6, 7, 8, 11, 12}
        else if q = 10 then {1, 5, 6, 7, 9, 11, 12}
        else if q = 11 then {0, 2, 3, 5, 6, 7, 14}
        else if q = 12 then {0, 2, 3, 5, 6, 7, 11}
        else if q = 13 then {0, 3, 8, 9, 10, 11, 12}
        else {0, 3, 8, 9, 10, 12, 13}) := by rfl

/-- Regular tournament of order `15` (`n = 7`) on `{x, y, z, u, v} ∪ A ∪ B ∪ S`
(`A = {5, 6, 7}`, `B = {8, 9, 10}`, `S = {11, 12, 13, 14}`) such that deleting `S`
(`#S = 4 = (7 + 1) / 2`) eliminates `(x, y)`-paths of lengths `3` and `4` while preserving
`(x, y)`-paths of every length `5, 6, ..., 10`. -/
def lemma32iiSharpness15 : Digraph (Fin 15) where
  Adj p q := p ∈ lemma32iiSharpness15InNeighbors q

/-- Definitional unfolding of `lemma32iiSharpness15`. -/
lemma lemma32iiSharpness15_def :
    lemma32iiSharpness15 = ⟨fun p q : Fin 15 ↦ p ∈ lemma32iiSharpness15InNeighbors q⟩ := by rfl

/-- Adjacency characterization for `lemma32iiSharpness15`. -/
@[simp, grind =] theorem lemma32iiSharpness15_adj (p q : Fin 15) :
    lemma32iiSharpness15.Adj p q ↔ p ∈ lemma32iiSharpness15InNeighbors q := by rfl

/-- Decidable adjacency instance for `lemma32iiSharpness15`. -/
instance instDecidableRelLemma32iiSharpness15Adj : DecidableRel lemma32iiSharpness15.Adj :=
  fun p q ↦ decidable_of_iff' _ (lemma32iiSharpness15_adj p q)

/-- `lemma32iiSharpness15` is a regular tournament on `Fin 15`. -/
theorem isRegularTournament_lemma32iiSharpness15 :
    lemma32iiSharpness15.IsRegularTournament := by
  exact isRegularTournament_of_fin_inDegree_lt'
    (isTournament_of_fin_dichotomy' (by decide) (fun u ↦ by fin_cases u <;> decide))
    (fun v ↦ by fin_cases v <;> decide)

/-- Sharpness of `2 * #S ≤ n` at `n = 7` (`2 * 7 + 1 = 15`): `lemma32iiSharpness15` is regular of
order `15`, and for `S = {11, 12, 13, 14}` (`#S = 4`, `2 * #S = 7 + 1`) the subtournament
`lemma32iiSharpness15 - S` has no directed `(0, 1)`-path of length `3` or `4`, yet contains a
directed `(0, 1)`-path of every length `r` with `5 ≤ r ≤ 10`. -/
theorem lemma32iiSharpness15_sharpness :
    lemma32iiSharpness15.IsRegularTournament ∧ Fintype.card (Fin 15) = 2 * 7 + 1 ∧
      ∃ (S : Finset (Fin 15)) (hx : (0 : Fin 15) ∉ (S : Set (Fin 15)))
        (hy : (1 : Fin 15) ∉ (S : Set (Fin 15))),
        S = {11, 12, 13, 14} ∧ #S = 4 ∧ 2 * #S = 7 + 1 ∧
        ¬ (lemma32iiSharpness15.induce ((S : Set (Fin 15))ᶜ)).HasDirectedPathOfLength
          ⟨0, hx⟩ ⟨1, hy⟩ 3 ∧
        ¬ (lemma32iiSharpness15.induce ((S : Set (Fin 15))ᶜ)).HasDirectedPathOfLength
          ⟨0, hx⟩ ⟨1, hy⟩ 4 ∧
        ∀ r : ℕ, 5 ≤ r → r ≤ 10 →
          (lemma32iiSharpness15.induce ((S : Set (Fin 15))ᶜ)).HasDirectedPathOfLength
            ⟨0, hx⟩ ⟨1, hy⟩ r := by
  let S : Finset (Fin 15) := {11, 12, 13, 14}
  have hx : (0 : Fin 15) ∉ (S : Set (Fin 15)) := by decide
  have hy : (1 : Fin 15) ∉ (S : Set (Fin 15)) := by decide
  refine ⟨isRegularTournament_lemma32iiSharpness15, by simp, S, hx, hy, rfl, by decide, by decide,
    ?_, ?_, ?_⟩
  · refine not_hasDirectedPathOfLength_three_induce_compl hx hy
      fun v₁ v₂ hv₁S hv₂S hnd h01 h12 h21 ↦ ?_
    have hv₁_ne1 : v₁ ≠ 1 := by simp only [List.nodup_cons, List.mem_cons] at hnd; tauto
    have hv₂_ne0 : v₂ ≠ 0 := by simp only [List.nodup_cons, List.mem_cons] at hnd; tauto
    have hv₁ : v₁ = 2 ∨ v₁ = 3 := by
      fin_cases v₁ <;> first | exact absurd h01 (by decide) | exact absurd rfl hv₁_ne1 |
        exact absurd (by decide) hv₁S | decide
    have hv₂ : v₂ = 2 ∨ v₂ = 4 := by
      fin_cases v₂ <;> first | exact absurd h21 (by decide) | exact absurd rfl hv₂_ne0 |
        exact absurd (by decide) hv₂S | decide
    rcases hv₁ with rfl | rfl <;> rcases hv₂ with rfl | rfl
    · simp only [List.nodup_cons, List.mem_cons] at hnd; tauto
    · exact absurd h12 (by decide)
    · exact absurd h12 (by decide)
    · exact absurd h12 (by decide)
  · refine not_hasDirectedPathOfLength_four_induce_compl' hx hy
      fun v₁ v₂ v₃ hv₁S hv₂S hv₃S hnd h01 h12 h23 h31 ↦ ?_
    have hv₁_ne1 : v₁ ≠ 1 := by simp only [List.nodup_cons, List.mem_cons] at hnd; tauto
    have hv₃_ne0 : v₃ ≠ 0 := by simp only [List.nodup_cons, List.mem_cons] at hnd; tauto
    have hv₁ : v₁ = 2 ∨ v₁ = 3 := by
      fin_cases v₁ <;> first | exact absurd h01 (by decide) | exact absurd rfl hv₁_ne1 |
        exact absurd (by decide) hv₁S | decide
    have hv₃ : v₃ = 2 ∨ v₃ = 4 := by
      fin_cases v₃ <;> first | exact absurd h31 (by decide) | exact absurd rfl hv₃_ne0 |
        exact absurd (by decide) hv₃S | decide
    rcases hv₁ with rfl | rfl <;> rcases hv₃ with rfl | rfl
    · simp only [List.nodup_cons, List.mem_cons] at hnd; tauto
    · fin_cases v₂ <;> first | exact absurd h12 (by decide) | exact absurd h23 (by decide) |
        exact absurd (by decide) hv₂S
    · fin_cases v₂ <;> first | exact absurd h12 (by decide) | exact absurd h23 (by decide) |
        exact absurd (by decide) hv₂S
    · fin_cases v₂ <;> first | exact absurd h12 (by decide) | exact absurd h23 (by decide) |
        exact absurd (by decide) hv₂S
  · intro r hr5 hr10
    interval_cases r
    · exact hasDirectedPathOfLength_induce_compl_of_list hx hy [0, 3, 5, 8, 4, 1]
        (by decide) (by decide) rfl rfl (by decide) (by decide) rfl
    · exact hasDirectedPathOfLength_induce_compl_of_list hx hy [0, 2, 3, 5, 8, 4, 1]
        (by decide) (by decide) rfl rfl (by decide) (by decide) rfl
    · exact hasDirectedPathOfLength_induce_compl_of_list hx hy [0, 2, 3, 5, 6, 8, 4, 1]
        (by decide) (by decide) rfl rfl (by decide) (by decide) rfl
    · exact hasDirectedPathOfLength_induce_compl_of_list hx hy [0, 2, 3, 5, 6, 7, 8, 4, 1]
        (by decide) (by decide) rfl rfl (by decide) (by decide) rfl
    · exact hasDirectedPathOfLength_induce_compl_of_list hx hy [0, 2, 3, 5, 6, 7, 8, 9, 4, 1]
        (by decide) (by decide) rfl rfl (by decide) (by decide) rfl
    · exact hasDirectedPathOfLength_induce_compl_of_list hx hy [0, 2, 3, 5, 6, 7, 8, 9, 10, 4, 1]
        (by decide) (by decide) rfl rfl (by decide) (by decide) rfl

end Section3CompanionSharpness

end Papers.arxiv_2112_08807
