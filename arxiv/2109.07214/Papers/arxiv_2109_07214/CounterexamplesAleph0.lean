/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2109_07214.Negligible

import PaperLib.Topology.Instances.BrouwerCantor
import Mathlib.Topology.Instances.CantorSet

/-!
# Counterexamples at $\tau = \aleph_0$ for Unguarded Coordinate Reduction

This module constructs explicit Lean counterexamples on $\mathrm{Fin}\,2 \to \mathfrak{C}$,
$\mathbb{N} \to (\mathbb{N} \to \mathrm{Bool})$, and $\mathbb{N} \to \mathfrak{C}$ showing that
the finite-factor disjunction $\aleph_0 < \tau \lor \forall a \in C,\, \mathrm{Finite}\,(F\,a)$
(respectively $\forall a,\, \mathrm{Finite}\,(F\,a)$) in Lemma 2.2 and Corollary 2.3 of
`arXiv:2109.07214v2` cannot be omitted when $\tau = \aleph_0$ and factor spaces are infinite.

## Main declarations

- `Papers.arxiv_2109_07214.counterexample_lemma_2_2_aleph0`
- `Papers.arxiv_2109_07214.counterexample_corollary_2_3_aleph0`
- `Papers.arxiv_2109_07214.counterexample_corollary_2_3_aleph0_cantor`

## Source correspondence

- Specification file: `main.tex` (`arXiv:2109.07214v2`), Section 2
  (Lemma 2.2 and Corollary 2.3).

## Formalization Notes

- In `arXiv:2109.07214v2`, Lemma 2.2 and Corollary 2.3 omit the finite-factor hypothesis when
  $\tau = \aleph_0$; see `README.md#formalization-notes`.
-/

public section

open Set Cardinal

namespace Papers.arxiv_2109_07214

private lemma interior_singleton_nat_bool_eq_empty (x : ℕ → Bool) :
    interior ({x} : Set (ℕ → Bool)) = ∅ := by
  rw [eq_empty_iff_forall_notMem]; intro y hy
  obtain ⟨I, V, hV, hVsub⟩ := exists_finset_open_pi_subset isOpen_interior hy
  have hyx : y = x := interior_subset hy; subst hyx
  obtain ⟨n, hnI⟩ := I.exists_notMem
  let y' : ℕ → Bool := Function.update y n (!y n)
  have hy'V : y' ∈ Set.pi (↑I) V := fun m hm ↦ by
    have hmn : m ≠ n := fun h ↦ hnI (h ▸ Finset.mem_coe.mp hm)
    simpa [y', hmn] using (hV m).2
  exact Bool.not_ne_self (y n) (by simpa [y'] using congr_fun (interior_subset (hVsub hy'V)) n)

private lemma image_domRestrict_diag_eq_univ {Y : Type*} (y₀ : Y) (B : Set ℕ) :
    (B \ {0}).domRestrict '' {x : ℕ → Y | x 0 = x 1} = Set.univ := by
  classical
  refine Set.eq_univ_of_forall fun w ↦ ?_
  let v : Y := if h1 : (1 : ℕ) ∈ B \ {0} then w ⟨1, h1⟩ else y₀
  let x : ℕ → Y := fun n ↦ if h : n ∈ B \ {0} then w ⟨n, h⟩ else v
  refine ⟨x, ?_, by funext ⟨b, hb⟩; exact dite_eq_left hb⟩
  have h0 : (0 : ℕ) ∉ B \ ({0} : Set ℕ) := fun h ↦ h.2 rfl
  change x 0 = x 1; dsimp only [x]; rw [dite_eq_right h0]
  by_cases h1 : (1 : ℕ) ∈ B \ ({0} : Set ℕ)
  · rw [dite_eq_left h1]; dsimp only [v]; rw [dite_eq_left h1]
  · rw [dite_eq_right h1]

/-- Counterexample showing that the guard $\aleph_0 < \tau \lor \forall a \in C,\,
\mathrm{Finite}\,(F\,a)$ in Lemma 2.2 cannot be omitted at $\tau = \aleph_0$: on
$\mathrm{Fin}\,2 \to \mathfrak{C}$ with $C = \{0\}$ and diagonal $P$, $P$ is closed,
$\#C < \aleph_0$, every fiber is $\aleph_0$-negligible, yet
$\pi_{A \setminus C}(P) = X_{A \setminus C}$. -/
theorem counterexample_lemma_2_2_aleph0 :
    ∃ (A : Type) (F : A → Type) (_ : ∀ a, MetricSpace (F a)) (_ : ∀ a, CompactSpace (F a))
      (_ : ∀ a, Nonempty (F a)) (P : Set (∀ a, F a)) (C : Set A),
      IsClosed P ∧ #C < Cardinal.aleph0 ∧
        (∀ z ∈ C.domRestrict '' P,
          IsCardNegligible Cardinal.aleph0
            ((Cᶜ).domRestrict '' {x ∈ P | C.domRestrict x = z})) ∧
        (Cᶜ).domRestrict '' P = Set.univ := by
  have : CompactSpace ↥cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  refine ⟨Fin 2, fun _ ↦ ↥cantorSet, inferInstance, inferInstance,
    fun _ ↦ ⟨⟨0, zero_mem_cantorSet⟩⟩, {x : Fin 2 → ↥cantorSet | x 0 = x 1}, {0},
    isClosed_eq (continuous_apply 0) (continuous_apply 1), by simp, ?_, ?_⟩
  · intro z _
    have : Unique ↥(({0} : Set (Fin 2))ᶜ) :=
      { default := ⟨1, by simp⟩
        uniq := fun ⟨i, hi⟩ ↦ Subtype.ext (by
          fin_cases i
          · exact False.elim (hi (Set.mem_singleton _))
          · rfl) }
    let e : (∀ a : ↥(({0} : Set (Fin 2))ᶜ), ↥cantorSet) ≃ₜ (ℕ → Bool) :=
      (Homeomorph.funUnique ↥(({0} : Set (Fin 2))ᶜ) ↥cantorSet).trans
        cantorSetHomeomorphNatToBool
    let y₀ : ∀ a : ↥(({0} : Set (Fin 2))ᶜ), ↥cantorSet := fun _ ↦ z ⟨0, rfl⟩
    have hsub : (({0} : Set (Fin 2))ᶜ).domRestrict ''
        {x : Fin 2 → ↥cantorSet | x 0 = x 1 ∧ ({0} : Set (Fin 2)).domRestrict x = z} ⊆ {y₀} := by
      rintro _ ⟨x, ⟨hx01, hxz⟩, rfl⟩; funext ⟨i, hi⟩; fin_cases i
      · exact False.elim (hi (Set.mem_singleton _))
      · exact hx01.symm.trans (congr_fun hxz ⟨0, rfl⟩)
    have hneg_sing : IsCardNegligible Cardinal.aleph0 ({y₀} : Set _) := by
      have hpre : e ⁻¹' {e y₀} = {y₀} := by ext w; simp [e.injective.eq_iff]
      rw [← hpre, homeomorph_isCardNegligible_preimage_iff e,
        isCardNegligible_aleph0_iff_isNowhereDense_of_isClosed isClosed_singleton,
        isClosed_singleton.isNowhereDense_iff]
      exact interior_singleton_nat_bool_eq_empty (e y₀)
    exact hneg_sing.mono hsub
  · refine Set.eq_univ_of_forall fun w ↦ ⟨fun _ ↦ w ⟨1, by simp⟩, rfl, ?_⟩
    funext ⟨i, hi⟩; fin_cases i
    · exact False.elim (hi (Set.mem_singleton _))
    · rfl

/-- Counterexample showing that the guard $\aleph_0 < \tau \lor \forall a,\,
\mathrm{Finite}\,(F\,a)$ in Corollary 2.3 cannot be omitted at $\tau = \aleph_0$: on
$\mathbb{N} \to (\mathbb{N} \to \mathrm{Bool})$ with $C = \{0\}$ and
$P = \{x \mid x(0) = x(1)\}$, $P$ is closed and $\aleph_0$-negligible and $\#C < \aleph_0$, yet
for every $B \supseteq C$, $\pi_{B \setminus C}(P) = X_{B \setminus C}$ is not nowhere dense. -/
theorem counterexample_corollary_2_3_aleph0 :
    let C : Set ℕ := {0}
    let P : Set (ℕ → (ℕ → Bool)) := {x | x 0 = x 1}
    IsClosed P ∧ IsCardNegligible Cardinal.aleph0 P ∧ #C < Cardinal.aleph0 ∧
      ∀ B : Set ℕ, C ⊆ B →
        (B \ C).domRestrict '' P = Set.univ ∧ ¬ IsNowhereDense ((B \ C).domRestrict '' P) := by
  classical
  dsimp only
  have hP_closed : IsClosed ({x : ℕ → (ℕ → Bool) | x 0 = x 1}) :=
    isClosed_eq (continuous_apply 0) (continuous_apply 1)
  refine ⟨hP_closed, ?_, by simp, ?_⟩
  · rw [isCardNegligible_aleph0_iff_isNowhereDense_of_isClosed hP_closed,
      hP_closed.isNowhereDense_iff, eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨I, V, hV, hVsub⟩ := exists_finset_open_pi_subset isOpen_interior hx
    have hx01 : x 0 = x 1 := interior_subset hx
    obtain ⟨J, W, hW, hJW⟩ := exists_finset_open_pi_subset (hV 0).1 (hV 0).2
    obtain ⟨n, hnJ⟩ := J.exists_notMem
    let y₀ : ℕ → Bool := Function.update (x 0) n (!(x 0 n))
    have hy₀_V0 : y₀ ∈ V 0 := hJW fun m hm ↦ by
      have hmn : m ≠ n := fun h ↦ hnJ (h ▸ Finset.mem_coe.mp hm)
      simpa [y₀, hmn] using (hW m).2
    have hy₀_ne : y₀ ≠ x 0 := fun h ↦
      Bool.not_ne_self (x 0 n) (by simpa [y₀] using congr_fun h n)
    let x' : ℕ → (ℕ → Bool) := Function.update x 0 y₀
    have hx'_mem : x' ∈ Set.pi (↑I) V := fun m _ ↦ by
      rcases eq_or_ne m 0 with rfl | hm0
      · simpa [x'] using hy₀_V0
      · simpa [x', hm0] using (hV m).2
    exact hy₀_ne (by calc y₀ = x' 0 := by simp [x']
      _ = x' 1 := interior_subset (hVsub hx'_mem)
      _ = x 1 := by simp [x']
      _ = x 0 := hx01.symm)
  · intro B _
    have him := image_domRestrict_diag_eq_univ (fun _ : ℕ ↦ false) B
    refine ⟨him, fun hnd ↦ ?_⟩
    rw [him, IsNowhereDense, closure_univ, interior_univ] at hnd
    exact (Set.univ_nonempty : (Set.univ : Set (∀ b : ↥(B \ {0}), ℕ → Bool)).Nonempty).ne_empty hnd

/-- Metric-factor variant on $\mathbb{N} \to \mathfrak{C}$ refuting the unguarded
$\tau = \aleph_0$ coordinate reduction statement under all standing compact-metric hypotheses. -/
theorem counterexample_corollary_2_3_aleph0_cantor :
    ∃ (A : Type) (F : A → Type) (_ : ∀ a, MetricSpace (F a)) (_ : ∀ a, CompactSpace (F a))
      (_ : ∀ a, Nonempty (F a)) (P : Set (∀ a, F a)) (C : Set A),
      IsClosed P ∧ IsCardNegligible Cardinal.aleph0 P ∧ #C < Cardinal.aleph0 ∧
        ∀ B : Set A, C ⊆ B → ¬ IsNowhereDense ((B \ C).domRestrict '' P) := by
  have : CompactSpace ↥cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  let e : (ℕ → ↥cantorSet) ≃ₜ (ℕ → (ℕ → Bool)) :=
    Homeomorph.piCongrRight fun _ ↦ cantorSetHomeomorphNatToBool
  have hP_pre : e ⁻¹' {x : ℕ → (ℕ → Bool) | x 0 = x 1} = {x : ℕ → ↥cantorSet | x 0 = x 1} := by
    ext x; simp [e, cantorSetHomeomorphNatToBool.injective.eq_iff]
  obtain ⟨_, hP_neg, hC_lt, _⟩ := counterexample_corollary_2_3_aleph0
  refine ⟨ℕ, fun _ ↦ ↥cantorSet, inferInstance, inferInstance,
    fun _ ↦ ⟨⟨0, zero_mem_cantorSet⟩⟩, {x : ℕ → ↥cantorSet | x 0 = x 1}, {0},
    isClosed_eq (continuous_apply 0) (continuous_apply 1), ?_, hC_lt, ?_⟩
  · rw [← hP_pre, homeomorph_isCardNegligible_preimage_iff e]; exact hP_neg
  · intro B _ hnd
    have him := image_domRestrict_diag_eq_univ (⟨0, zero_mem_cantorSet⟩ : ↥cantorSet) B
    rw [him, IsNowhereDense, closure_univ, interior_univ] at hnd
    exact (Set.nonempty_iff_ne_empty.mp ⟨fun _ ↦ ⟨0, zero_mem_cantorSet⟩, Set.mem_univ _⟩) hnd

end Papers.arxiv_2109_07214
