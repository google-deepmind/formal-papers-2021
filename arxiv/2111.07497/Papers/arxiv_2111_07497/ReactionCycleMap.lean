module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Chen, Wu-Jun Gao, Lu-Yao Qiao, Ying
   Sheng, "The limit of mesoscopic one-way fluxes in a nonequilibrium chemical reaction with
   complex mechanism", arXiv:2111.07497 (v1), https://arxiv.org/abs/2111.07497. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.CycleFluxPath
public import Papers.arxiv_2111_07497.ReactionNetwork

/-!
# Reaction Cycles, Stoichiometric Balance, and Mesoscopic Reaction Cycle Fluxes

Formalization of Sections 2.3–2.4 and Lemma 3.1 of Yong Chen, Wu-Jun Gao, Lu-Yao Qiao, and Ying
Sheng, *The limit of mesoscopic one-way fluxes in a nonequilibrium chemical reaction with complex
mechanism* (`arXiv:2111.07497v1`):
* Section 2.3: specialization of the Qian--Qian--Qian sample-path cycle-flux
  ergodic theorem to the CME Markov generator `cmeGenerator`;
* Section 2.4 and Section 3: forward,
  backward, and net reaction-cycle maps `forwardCycleCount` ($\phi^+$), `backwardCycleCount`
  ($\phi^-$), and `netCycleCount` ($\phi$), reaction-graph cycle admissibility
  `IsReactionGraphCycle`, signed-count identities (`netCycleCount_eq_sub`,
  `sum_forward_add_backward_eq_length`), the stoichiometric balance equation $\Xi^Y \tilde{c} = 0$,
  and the mesoscopic reaction cycle flux `reactionCycleFlux` ($\omega_{\tilde c}$);
* Section 3 Lemma 3.1: indicator-product decomposition of $\omega_{\tilde c}$
  across cycle lengths `2 ≤ s ≤ |S|` (`reactionCycleFlux_eq_sum_length`).

## Main declarations

* In `Papers.arxiv_2111_07497.ChemicalReactionNetwork`:
  `forwardCycleCount`, `backwardCycleCount`, `netCycleCount`, `IsReactionGraphCycle`,
  `netCycleCount_eq_sub`, `sum_forward_add_backward_eq_length`,
  `stoichY_mulVec_netCycleCount_eq_zero`.
* In `Papers.arxiv_2111_07497.ChemicalReactionNetwork.MassActionKinetics`:
  `ae_tendsto_cmeSampleCycleCount_div`, `reactionCycleFlux`, `reactionCycleFlux_eq_sum_length`.

## Source correspondence

`main.tex` (`arXiv:2111.07497v1`, Sections 2.3–2.4 & 3):
* Definition 2.2 (lines 356–387): `MassActionKinetics.ae_tendsto_cmeSampleCycleCount_div`.
* Section 2.4 & Definition 2.3 (lines 389–400): `netCycleCount`,
  `stoichY_mulVec_netCycleCount_eq_zero`, `MassActionKinetics.reactionCycleFlux`.
* Lemma 3.1 (lines 406–427): `MassActionKinetics.reactionCycleFlux_eq_sum_length`.
* Definition 3.3, Remark 3.4 (lines 504–518): `forwardCycleCount`, `backwardCycleCount`,
  `netCycleCount_eq_sub`, `sum_forward_add_backward_eq_length`.

## Formalization Notes

* Remark 3.4(2) (line 516) requires `HasDistinctSignedInternalColumns` rather
  than literal full-matrix column distinctness (`HasDistinctStoichColumns`); see
  `ErrataCounterexamples.lean` and `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix Topology NNReal

namespace Papers.arxiv_2111_07497
namespace ChemicalReactionNetwork

/-! ### 1. Forward, backward, and net reaction-cycle maps (Sections 2.4 & 3) -/

section ReactionCycleMaps

variable {N₁ N₂ M : ℕ}

/-- Forward reaction count `c_ℓ^+` along a directed cycle `c` in a finite counting space `S`:
the number of directed edges `(u, v)` of `c` matching `v = u + colY ℓ`. -/
@[expose] def forwardCycleCount (crn : ChemicalReactionNetwork N₁ N₂ M) {S : Finset (Fin N₂ → ℕ)}
    (c : Cycle S) (ℓ : Fin M) : ℕ :=
  (c.edgeCycle.toMultiset.filter fun e : S × S ↦
    (fun j ↦ (e.2.1 j : ℤ)) = (fun j ↦ (e.1.1 j : ℤ)) + crn.colY ℓ).card

theorem forwardCycleCount_def (crn : ChemicalReactionNetwork N₁ N₂ M) {S : Finset (Fin N₂ → ℕ)}
    (c : Cycle S) (ℓ : Fin M) :
    crn.forwardCycleCount c ℓ =
      (c.edgeCycle.toMultiset.filter fun e : S × S ↦
        (fun j ↦ (e.2.1 j : ℤ)) = (fun j ↦ (e.1.1 j : ℤ)) + crn.colY ℓ).card := by rfl

/-- Backward reaction count `c_ℓ^-` along a directed cycle `c` in a finite counting space `S`:
the number of directed edges `(u, v)` of `c` matching `v = u - colY ℓ`. -/
@[expose] def backwardCycleCount (crn : ChemicalReactionNetwork N₁ N₂ M) {S : Finset (Fin N₂ → ℕ)}
    (c : Cycle S) (ℓ : Fin M) : ℕ :=
  (c.edgeCycle.toMultiset.filter fun e : S × S ↦
    (fun j ↦ (e.2.1 j : ℤ)) = (fun j ↦ (e.1.1 j : ℤ)) - crn.colY ℓ).card

theorem backwardCycleCount_def (crn : ChemicalReactionNetwork N₁ N₂ M) {S : Finset (Fin N₂ → ℕ)}
    (c : Cycle S) (ℓ : Fin M) :
    crn.backwardCycleCount c ℓ =
      (c.edgeCycle.toMultiset.filter fun e : S × S ↦
        (fun j ↦ (e.2.1 j : ℤ)) = (fun j ↦ (e.1.1 j : ℤ)) - crn.colY ℓ).card := by rfl

/-- Net reaction-cycle vector `φ(c) = (c₁, …, c_M) : Fin M → ℤ` with `c_ℓ = c_ℓ^+ - c_ℓ^-`. -/
@[expose] def netCycleCount (crn : ChemicalReactionNetwork N₁ N₂ M) {S : Finset (Fin N₂ → ℕ)}
    (c : Cycle S) : Fin M → ℤ :=
  fun ℓ ↦ (crn.forwardCycleCount c ℓ : ℤ) - (crn.backwardCycleCount c ℓ : ℤ)

theorem netCycleCount_def (crn : ChemicalReactionNetwork N₁ N₂ M) {S : Finset (Fin N₂ → ℕ)}
    (c : Cycle S) (ℓ : Fin M) :
    crn.netCycleCount c ℓ =
      (crn.forwardCycleCount c ℓ : ℤ) - (crn.backwardCycleCount c ℓ : ℤ) := by rfl

/-- Remark 3.4(1): `c_ℓ = c_ℓ^+ - c_ℓ^-` with nonnegative counts. -/
theorem netCycleCount_eq_sub (crn : ChemicalReactionNetwork N₁ N₂ M) {S : Finset (Fin N₂ → ℕ)}
    (c : Cycle S) (ℓ : Fin M) :
    crn.netCycleCount c ℓ =
      (crn.forwardCycleCount c ℓ : ℤ) - (crn.backwardCycleCount c ℓ : ℤ) ∧
      0 ≤ (crn.forwardCycleCount c ℓ : ℤ) ∧ 0 ≤ (crn.backwardCycleCount c ℓ : ℤ) :=
  ⟨rfl, Int.natCast_nonneg _, Int.natCast_nonneg _⟩

/-- A directed cycle `c` in `S` is a **reaction-graph cycle** if every directed edge `(u, v)` of
`c` is realized by some forward or backward elementary reaction `±colY ℓ`. -/
def IsReactionGraphCycle (crn : ChemicalReactionNetwork N₁ N₂ M) {S : Finset (Fin N₂ → ℕ)}
    (c : Cycle S) : Prop :=
  ∀ e ∈ c.edgeCycle.toMultiset,
    ∃ ℓ : Fin M,
      (fun j ↦ (e.2.1 j : ℤ)) = (fun j ↦ (e.1.1 j : ℤ)) + crn.colY ℓ ∨
      (fun j ↦ (e.2.1 j : ℤ)) = (fun j ↦ (e.1.1 j : ℤ)) - crn.colY ℓ

theorem isReactionGraphCycle_def (crn : ChemicalReactionNetwork N₁ N₂ M) {S : Finset (Fin N₂ → ℕ)}
    (c : Cycle S) :
    crn.IsReactionGraphCycle c ↔
      ∀ e ∈ c.edgeCycle.toMultiset,
        ∃ ℓ : Fin M,
          (fun j ↦ (e.2.1 j : ℤ)) = (fun j ↦ (e.1.1 j : ℤ)) + crn.colY ℓ ∨
          (fun j ↦ (e.2.1 j : ℤ)) = (fun j ↦ (e.1.1 j : ℤ)) - crn.colY ℓ := by
  exact Iff.refl (crn.IsReactionGraphCycle c)

private lemma multiset_card_filter_eq_sum {α : Type*} (m : Multiset α) (p : α → Prop)
    [DecidablePred p] : (m.filter p).card = (m.map fun a ↦ if p a then (1 : ℕ) else 0).sum := by
  induction m using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    by_cases hp : p a
    · rw [Multiset.filter_cons_of_pos s hp, Multiset.card_cons, Multiset.map_cons,
        Multiset.sum_cons, ite_eq_left hp, ih, Nat.add_comm]
    · rw [Multiset.filter_cons_of_neg s hp, Multiset.map_cons, Multiset.sum_cons,
        ite_eq_right hp, ih, Nat.zero_add]

private lemma sum_edge_indicator_eq_one {crn : ChemicalReactionNetwork N₁ N₂ M}
    (huniq : crn.HasDistinctSignedInternalColumns) {S : Finset (Fin N₂ → ℕ)} {e : S × S}
    (he : ∃ ℓ : Fin M,
      (fun j ↦ (e.2.1 j : ℤ)) = (fun j ↦ (e.1.1 j : ℤ)) + crn.colY ℓ ∨
      (fun j ↦ (e.2.1 j : ℤ)) = (fun j ↦ (e.1.1 j : ℤ)) - crn.colY ℓ) :
    (∑ ℓ : Fin M,
      ((if (fun j ↦ (e.2.1 j : ℤ)) = (fun j ↦ (e.1.1 j : ℤ)) + crn.colY ℓ then (1 : ℕ) else 0) +
       (if (fun j ↦ (e.2.1 j : ℤ)) = (fun j ↦ (e.1.1 j : ℤ)) - crn.colY ℓ then 1 else 0))) = 1 := by
  obtain ⟨ℓ₀, hℓ₀ | hℓ₀⟩ := he
  · have hsub0 : (fun j ↦ (e.2.1 j : ℤ)) - (fun j ↦ (e.1.1 j : ℤ)) = crn.colY ℓ₀ := by
      ext j; have hj := congrFun hℓ₀ j; dsimp at hj ⊢; omega
    rw [Finset.sum_eq_single ℓ₀]
    · have hne : (fun j ↦ (e.2.1 j : ℤ)) ≠ (fun j ↦ (e.1.1 j : ℤ)) - crn.colY ℓ₀ := fun hneg ↦ by
        have h1 : (fun j ↦ (e.2.1 j : ℤ)) - (fun j ↦ (e.1.1 j : ℤ)) = -crn.colY ℓ₀ := by
          ext j; have hj := congrFun hneg j; dsimp at hj ⊢; omega
        exact huniq.colY_ne_neg ℓ₀ ℓ₀ (hsub0.symm.trans h1)
      rw [ite_eq_left hℓ₀, ite_eq_right hne, add_zero]
    · intro m _ hmℓ
      have h1 : (fun j ↦ (e.2.1 j : ℤ)) ≠ (fun j ↦ (e.1.1 j : ℤ)) + crn.colY m := fun hp ↦ by
        have hs : (fun j ↦ (e.2.1 j : ℤ)) - (fun j ↦ (e.1.1 j : ℤ)) = crn.colY m := by
          ext j; have hj := congrFun hp j; dsimp at hj ⊢; omega
        exact hmℓ (huniq.colY_injective (hs.symm.trans hsub0))
      have h2 : (fun j ↦ (e.2.1 j : ℤ)) ≠ (fun j ↦ (e.1.1 j : ℤ)) - crn.colY m := fun hn ↦ by
        have hs : (fun j ↦ (e.2.1 j : ℤ)) - (fun j ↦ (e.1.1 j : ℤ)) = -crn.colY m := by
          ext j; have hj := congrFun hn j; dsimp at hj ⊢; omega
        exact huniq.colY_ne_neg ℓ₀ m (hsub0.symm.trans hs)
      rw [ite_eq_right h1, ite_eq_right h2, add_zero]
    · intro h; exact absurd (Finset.mem_univ ℓ₀) h
  · have hsub0 : (fun j ↦ (e.2.1 j : ℤ)) - (fun j ↦ (e.1.1 j : ℤ)) = -crn.colY ℓ₀ := by
      ext j; have hj := congrFun hℓ₀ j; dsimp at hj ⊢; omega
    rw [Finset.sum_eq_single ℓ₀]
    · have hne : (fun j ↦ (e.2.1 j : ℤ)) ≠ (fun j ↦ (e.1.1 j : ℤ)) + crn.colY ℓ₀ := fun hpos ↦ by
        have h1 : (fun j ↦ (e.2.1 j : ℤ)) - (fun j ↦ (e.1.1 j : ℤ)) = crn.colY ℓ₀ := by
          ext j; have hj := congrFun hpos j; dsimp at hj ⊢; omega
        exact huniq.colY_ne_neg ℓ₀ ℓ₀ (h1.symm.trans hsub0)
      rw [ite_eq_right hne, ite_eq_left hℓ₀, zero_add]
    · intro m _ hmℓ
      have h1 : (fun j ↦ (e.2.1 j : ℤ)) ≠ (fun j ↦ (e.1.1 j : ℤ)) + crn.colY m := fun hp ↦ by
        have hs : (fun j ↦ (e.2.1 j : ℤ)) - (fun j ↦ (e.1.1 j : ℤ)) = crn.colY m := by
          ext j; have hj := congrFun hp j; dsimp at hj ⊢; omega
        exact huniq.colY_ne_neg m ℓ₀ (hs.symm.trans hsub0)
      have h2 : (fun j ↦ (e.2.1 j : ℤ)) ≠ (fun j ↦ (e.1.1 j : ℤ)) - crn.colY m := fun hn ↦ by
        have hs : (fun j ↦ (e.2.1 j : ℤ)) - (fun j ↦ (e.1.1 j : ℤ)) = -crn.colY m := by
          ext j; have hj := congrFun hn j; dsimp at hj ⊢; omega
        exact hmℓ (huniq.colY_injective (neg_inj.mp (hs.symm.trans hsub0)))
      rw [ite_eq_right h1, ite_eq_right h2, add_zero]
    · intro h; exact absurd (Finset.mem_univ ℓ₀) h

/-- Remark 3.4(2): under `HasDistinctSignedInternalColumns`, for any
reaction-graph cycle `c`, the total count of forward and backward reactions equals `c.length`. -/
theorem sum_forward_add_backward_eq_length {crn : ChemicalReactionNetwork N₁ N₂ M}
    (huniq : crn.HasDistinctSignedInternalColumns) {S : Finset (Fin N₂ → ℕ)} {c : Cycle S}
    (hc : crn.IsReactionGraphCycle c) :
    ∑ ℓ : Fin M, (crn.forwardCycleCount c ℓ + crn.backwardCycleCount c ℓ) = c.length := by
  simp_rw [forwardCycleCount_def, backwardCycleCount_def, multiset_card_filter_eq_sum]
  have hcomm : ∀ (m : Multiset (S × S)) (f g : Fin M → S × S → ℕ),
      (∑ ℓ : Fin M, ((m.map (f ℓ)).sum + (m.map (g ℓ)).sum)) =
        (m.map fun e ↦ ∑ ℓ : Fin M, (f ℓ e + g ℓ e)).sum := fun m f g ↦ by
    induction m using Multiset.induction with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, ← ih]
      simp only [Finset.sum_add_distrib]
      omega
  rw [hcomm]
  have hmap : (c.edgeCycle.toMultiset.map fun e ↦
      ∑ ℓ : Fin M,
        ((if (fun j ↦ (e.2.1 j : ℤ)) = (fun j ↦ (e.1.1 j : ℤ)) + crn.colY ℓ then (1 : ℕ) else 0) +
         (if (fun j ↦ (e.2.1 j : ℤ)) = (fun j ↦ (e.1.1 j : ℤ)) - crn.colY ℓ then 1 else 0))) =
      c.edgeCycle.toMultiset.map fun _ ↦ (1 : ℕ) :=
    Multiset.map_congr rfl fun e he ↦ sum_edge_indicator_eq_one huniq (hc e he)
  rw [hmap, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_one,
    Cycle.card_toMultiset, Cycle.length_edgeCycle]

private lemma sum_edge_displacement_eq_zero {S : Finset (Fin N₂ → ℕ)} (c : Cycle S) (j : Fin N₂) :
    (c.edgeCycle.toMultiset.map fun e : S × S ↦ (e.2.1 j : ℤ) - (e.1.1 j : ℤ)).sum = 0 := by
  induction c using Quotient.inductionOn' with | h l =>
  simp only [Cycle.mk''_eq_coe, Cycle.edgeCycle_def, Cycle.coe_toMultiset, Multiset.map_coe,
    Multiset.sum_coe]
  cases l with
  | nil => simp
  | cons a t =>
    rw [List.rotate_cons_succ, List.rotate_zero]
    suffices key : ∀ (x : S) (xs : List S),
        (((x :: xs).zip (xs ++ [a])).map fun e : S × S ↦ (e.2.1 j : ℤ) - (e.1.1 j : ℤ)).sum =
          (a.1 j : ℤ) - (x.1 j : ℤ) by
      simpa using key a t
    intro x xs
    induction xs generalizing x with
    | nil => simp
    | cons y ys ih =>
      simp only [List.cons_append, List.zip_cons_cons, List.map_cons, List.sum_cons, ih y]
      ring

private lemma sum_stoich_edge_eq_displacement {crn : ChemicalReactionNetwork N₁ N₂ M}
    (huniq : crn.HasDistinctSignedInternalColumns) {S : Finset (Fin N₂ → ℕ)} {e : S × S}
    (he : ∃ ℓ : Fin M,
      (fun j ↦ (e.2.1 j : ℤ)) = (fun j ↦ (e.1.1 j : ℤ)) + crn.colY ℓ ∨
      (fun j ↦ (e.2.1 j : ℤ)) = (fun j ↦ (e.1.1 j : ℤ)) - crn.colY ℓ) (j : Fin N₂) :
    (∑ ℓ : Fin M, crn.stoichY j ℓ *
      ((if (fun i ↦ (e.2.1 i : ℤ)) = (fun i ↦ (e.1.1 i : ℤ)) + crn.colY ℓ then (1 : ℤ) else 0) -
       (if (fun i ↦ (e.2.1 i : ℤ)) = (fun i ↦ (e.1.1 i : ℤ)) - crn.colY ℓ then 1 else 0))) =
      (e.2.1 j : ℤ) - (e.1.1 j : ℤ) := by
  obtain ⟨ℓ₀, hℓ₀ | hℓ₀⟩ := he
  · have hsub0 : (fun i ↦ (e.2.1 i : ℤ)) - (fun i ↦ (e.1.1 i : ℤ)) = crn.colY ℓ₀ := by
      ext i; have hi := congrFun hℓ₀ i; dsimp at hi ⊢; omega
    rw [Finset.sum_eq_single ℓ₀]
    · have hne : (fun i ↦ (e.2.1 i : ℤ)) ≠ (fun i ↦ (e.1.1 i : ℤ)) - crn.colY ℓ₀ := fun hn ↦ by
        have hs : (fun i ↦ (e.2.1 i : ℤ)) - (fun i ↦ (e.1.1 i : ℤ)) = -crn.colY ℓ₀ := by
          ext i; have hi := congrFun hn i; dsimp at hi ⊢; omega
        exact huniq.colY_ne_neg ℓ₀ ℓ₀ (hsub0.symm.trans hs)
      rw [ite_eq_left hℓ₀, ite_eq_right hne, sub_zero, mul_one]
      have hj := congrFun hsub0 j; simpa using hj.symm
    · intro m _ hmℓ
      have h1 : (fun i ↦ (e.2.1 i : ℤ)) ≠ (fun i ↦ (e.1.1 i : ℤ)) + crn.colY m := fun hp ↦ by
        have hs : (fun i ↦ (e.2.1 i : ℤ)) - (fun i ↦ (e.1.1 i : ℤ)) = crn.colY m := by
          ext i; have hi := congrFun hp i; dsimp at hi ⊢; omega
        exact hmℓ (huniq.colY_injective (hs.symm.trans hsub0))
      have h2 : (fun i ↦ (e.2.1 i : ℤ)) ≠ (fun i ↦ (e.1.1 i : ℤ)) - crn.colY m := fun hn ↦ by
        have hs : (fun i ↦ (e.2.1 i : ℤ)) - (fun i ↦ (e.1.1 i : ℤ)) = -crn.colY m := by
          ext i; have hi := congrFun hn i; dsimp at hi ⊢; omega
        exact huniq.colY_ne_neg ℓ₀ m (hsub0.symm.trans hs)
      rw [ite_eq_right h1, ite_eq_right h2, sub_self, mul_zero]
    · intro h; exact absurd (Finset.mem_univ ℓ₀) h
  · have hsub0 : (fun i ↦ (e.2.1 i : ℤ)) - (fun i ↦ (e.1.1 i : ℤ)) = -crn.colY ℓ₀ := by
      ext i; have hi := congrFun hℓ₀ i; dsimp at hi ⊢; omega
    rw [Finset.sum_eq_single ℓ₀]
    · have hne : (fun i ↦ (e.2.1 i : ℤ)) ≠ (fun i ↦ (e.1.1 i : ℤ)) + crn.colY ℓ₀ := fun hp ↦ by
        have hs : (fun i ↦ (e.2.1 i : ℤ)) - (fun i ↦ (e.1.1 i : ℤ)) = crn.colY ℓ₀ := by
          ext i; have hi := congrFun hp i; dsimp at hi ⊢; omega
        exact huniq.colY_ne_neg ℓ₀ ℓ₀ (hs.symm.trans hsub0)
      rw [ite_eq_right hne, ite_eq_left hℓ₀, zero_sub, mul_neg, mul_one]
      have hj := congrFun hsub0 j; simpa using hj.symm
    · intro m _ hmℓ
      have h1 : (fun i ↦ (e.2.1 i : ℤ)) ≠ (fun i ↦ (e.1.1 i : ℤ)) + crn.colY m := fun hp ↦ by
        have hs : (fun i ↦ (e.2.1 i : ℤ)) - (fun i ↦ (e.1.1 i : ℤ)) = crn.colY m := by
          ext i; have hi := congrFun hp i; dsimp at hi ⊢; omega
        exact huniq.colY_ne_neg m ℓ₀ (hs.symm.trans hsub0)
      have h2 : (fun i ↦ (e.2.1 i : ℤ)) ≠ (fun i ↦ (e.1.1 i : ℤ)) - crn.colY m := fun hn ↦ by
        have hs : (fun i ↦ (e.2.1 i : ℤ)) - (fun i ↦ (e.1.1 i : ℤ)) = -crn.colY m := by
          ext i; have hi := congrFun hn i; dsimp at hi ⊢; omega
        exact hmℓ (huniq.colY_injective (neg_inj.mp (hs.symm.trans hsub0)))
      rw [ite_eq_right h1, ite_eq_right h2, sub_self, mul_zero]
    · intro h; exact absurd (Finset.mem_univ ℓ₀) h

/-- **Section 2.4 Stoichiometric Cycle Balance**: for any reaction-graph cycle `c`
under `HasDistinctSignedInternalColumns`, the net reaction-cycle vector `c̃ = φ(c)` lies in the
nullspace of the internal stoichiometric matrix: `Ξ^Y *ᵥ c̃ = 0`. -/
theorem stoichY_mulVec_netCycleCount_eq_zero {crn : ChemicalReactionNetwork N₁ N₂ M}
    (huniq : crn.HasDistinctSignedInternalColumns) {S : Finset (Fin N₂ → ℕ)} {c : Cycle S}
    (hc : crn.IsReactionGraphCycle c) :
    crn.stoichY *ᵥ crn.netCycleCount c = 0 := by
  ext j
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, netCycleCount_def, forwardCycleCount_def,
    backwardCycleCount_def, multiset_card_filter_eq_sum]
  have hcast : ∀ (m : Multiset (S × S)) (f g : Fin M → S × S → ℕ) (w : Fin M → ℤ),
      (∑ ℓ : Fin M, w ℓ * (((m.map (f ℓ)).sum : ℤ) - ((m.map (g ℓ)).sum : ℤ))) =
        (m.map fun e ↦ ∑ ℓ : Fin M, w ℓ * ((f ℓ e : ℤ) - (g ℓ e : ℤ))).sum := fun m f g w ↦ by
    induction m using Multiset.induction with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Nat.cast_add, ← ih]
      have hlin : ∀ ℓ : Fin M,
          w ℓ * ((f ℓ a : ℤ) + ((s.map (f ℓ)).sum : ℤ) -
              ((g ℓ a : ℤ) + ((s.map (g ℓ)).sum : ℤ))) =
            w ℓ * ((f ℓ a : ℤ) - (g ℓ a : ℤ)) +
              w ℓ * (((s.map (f ℓ)).sum : ℤ) - ((s.map (g ℓ)).sum : ℤ)) := fun ℓ ↦ by ring
      simp_rw [hlin, Finset.sum_add_distrib]
  rw [hcast]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hmap : (c.edgeCycle.toMultiset.map fun e ↦
      ∑ ℓ : Fin M, crn.stoichY j ℓ *
        ((if (fun i ↦ (e.2.1 i : ℤ)) = (fun i ↦ (e.1.1 i : ℤ)) + crn.colY ℓ then (1 : ℤ) else 0) -
         (if (fun i ↦ (e.2.1 i : ℤ)) = (fun i ↦ (e.1.1 i : ℤ)) - crn.colY ℓ then 1 else 0))) =
      c.edgeCycle.toMultiset.map fun e ↦ (e.2.1 j : ℤ) - (e.1.1 j : ℤ) :=
    Multiset.map_congr rfl fun e he ↦ sum_stoich_edge_eq_displacement huniq (hc e he) j
  rw [hmap, sum_edge_displacement_eq_zero]

end ReactionCycleMaps

/-! ### 2. CME sample-path cycle flux and mesoscopic reaction cycle flux (Sections 2.3–3) -/

namespace MassActionKinetics

section MesoscopicReactionCycleFlux

variable {N₁ N₂ M : ℕ} {crn : ChemicalReactionNetwork N₁ N₂ M}

/-- **Section 2.3 CME Sample-Path Cycle-Flux Ergodic Theorem**: for any
jump-hold realization `(X, E)` of an irreducible CME Markov chain on a nontrivial finite counting
space `S`, the sample-path cycle frequency `w_{c, t} / t` converges almost surely to the algebraic
cycle flux `(cmeGenerator).cycleFlux c`. -/
theorem ae_tendsto_cmeSampleCycleCount_div {Ω : Type*} [MeasurableSpace Ω]
    (kin : MassActionKinetics crn) (S : Finset (Fin N₂ → ℕ)) [Nontrivial S]
    (nx : Fin N₁ → ℝ) (V : ℝ)
    (hirr : (kin.cmeGenerator S nx V).IsIrreducibleGenerator) (z₀ : S)
    {P : Measure Ω} {X : Ω → ℕ → S} {E : Ω → ℕ → ℝ≥0}
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (hCTMC : Matrix.IsCTMCJumpHold hirr.isMarkovGenerator z₀ P X E)
    {c : Cycle S} (hc : c.IsSimpleCycle) :
    ∀ᵐ ω ∂P,
      Tendsto (fun t : ℝ≥0 ↦
          (Matrix.ctmcSampleCycleCount (kin.cmeGenerator S nx V) c (X ω) (E ω) t : ℝ) / (t : ℝ))
        atTop (𝓝 ((kin.cmeGenerator S nx V).cycleFlux c)) :=
  Matrix.ae_tendsto_ctmcSampleCycleCount_div (Q := kin.cmeGenerator S nx V) hirr z₀ hCTMC hc

/-- **Section 2.4** Mesoscopic reaction cycle flux `ω_{c̃}`: sum of directed cycle
fluxes `ω_c` over all simple directed cycles `c` in `S` with net reaction count `φ(c) = c̃`. -/
noncomputable def reactionCycleFlux (kin : MassActionKinetics crn) (S : Finset (Fin N₂ → ℕ))
    (nx : Fin N₁ → ℝ) (V : ℝ) (ctilde : Fin M → ℤ) : ℝ :=
  ∑ c : {c : Cycle S // c.IsSimpleCycle},
    if crn.netCycleCount c.1 = ctilde then (kin.cmeGenerator S nx V).cycleFlux c.1 else 0

theorem reactionCycleFlux_def (kin : MassActionKinetics crn) (S : Finset (Fin N₂ → ℕ))
    (nx : Fin N₁ → ℝ) (V : ℝ) (ctilde : Fin M → ℤ) :
    kin.reactionCycleFlux S nx V ctilde =
      ∑ c : {c : Cycle S // c.IsSimpleCycle},
        if crn.netCycleCount c.1 = ctilde then (kin.cmeGenerator S nx V).cycleFlux c.1 else 0 :=
  by rfl

/-- **Lemma 3.1**: `ω_{c̃}` decomposes by simple-cycle length `s ∈ [2, |S|]` with
the explicit coordinatewise indicator product `∏ ℓ, 1_{c_ℓ(c) = c̃_ℓ}`. -/
theorem reactionCycleFlux_eq_sum_length (kin : MassActionKinetics crn) (S : Finset (Fin N₂ → ℕ))
    (nx : Fin N₁ → ℝ) (V : ℝ) (ctilde : Fin M → ℤ) :
    kin.reactionCycleFlux S nx V ctilde =
      ∑ s ∈ Finset.Icc 2 S.card,
        ∑ c : {c : Cycle S // c.IsSimpleCycle},
          if c.1.length = s then
            (kin.cmeGenerator S nx V).cycleFlux c.1 *
              ∏ ℓ : Fin M, if crn.netCycleCount c.1 ℓ = ctilde ℓ then (1 : ℝ) else 0
          else 0 := by
  rw [reactionCycleFlux_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hlen2 : 2 ≤ c.1.length := c.2.two_le_length
  have hlenS : c.1.length ≤ S.card := by
    have h1 := Finset.card_le_univ c.1.toFinset
    rw [Cycle.card_toFinset_eq_length c.2.nodup, Fintype.card_coe] at h1
    exact h1
  rw [Finset.sum_eq_single c.1.length]
  · simp only [↓reduceIte]
    by_cases h : crn.netCycleCount c.1 = ctilde
    · rw [ite_eq_left h]
      have hprod : (∏ ℓ : Fin M, if crn.netCycleCount c.1 ℓ = ctilde ℓ then (1 : ℝ) else 0) = 1 :=
        Finset.prod_eq_one fun ℓ _ ↦ by rw [congrFun h ℓ, ite_eq_left rfl]
      rw [hprod, mul_one]
    · rw [ite_eq_right h]
      have hex : ∃ ℓ : Fin M, crn.netCycleCount c.1 ℓ ≠ ctilde ℓ := by
        by_contra hall; push Not at hall; exact h (funext hall)
      obtain ⟨ℓ₀, hℓ₀⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ ℓ₀) (ite_eq_right hℓ₀), mul_zero]
  · intro s _ hne; exact ite_eq_right (Ne.symm hne)
  · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨hlen2, hlenS⟩) hnot

end MesoscopicReactionCycleFlux

end MassActionKinetics

end ChemicalReactionNetwork
end Papers.arxiv_2111_07497
