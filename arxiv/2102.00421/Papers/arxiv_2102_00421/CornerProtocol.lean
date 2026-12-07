module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nati Linial, Adi Shraibman, "Larger
   Corner-Free Sets from Better NOF Exactly-$N$ Protocols", arXiv:2102.00421,
   https://arxiv.org/abs/2102.00421. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.CornerFreeDensity
public import PaperLib.Computability.CommunicationComplexity.ExactlyN
public import Mathlib.Combinatorics.Additive.Corner.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.Pigeonhole

/-!
# Claim 1.2 and the Protocol-to-Corners Bridge for `arXiv:2102.00421`

This module formalizes Section 1.1 (Claim 1.2, `\label{claim_CFL_1}`) and the Section 3
conjecture-translation bridge (Conjecture 3.1 $\implies$ Conjecture 3.2) of Nati Linial and
Adi Shraibman, *"Larger Corner-Free Sets from Better NOF Exactly-$N$ Protocols"*
(`arXiv:2102.00421v2`), using standard Lean axioms only.

## Main declarations

- `Papers.«arxiv-2102.00421».oneRoundFiber`, `Papers.«arxiv-2102.00421».activeTriangle`,
  `Papers.«arxiv-2102.00421».activeOneRoundFiber`: message fibers $S(T)$ of $P_z$ on $[N]^2$ and
  their restriction to the active triangle $\{(x, y) \in [N]^2 \mid x + y < N\}$.
- `Papers.«arxiv-2102.00421».exists_optimal_oneRound_exactlyN`,
  `Papers.«arxiv-2102.00421».exists_optimal_oneRound_additionFun`,
  `Papers.«arxiv-2102.00421».exists_optimal_oneRound_additionGridFun`: Claim 1.2(1), showing that
  minimal one-round protocols exist with $P_z$-message length at most $C_3(f)$ and total
  blackboard transcript length in $[C_3(f), C_3(f) + 2]$.
- `Papers.«arxiv-2102.00421».exists_optimal_oneRound_exactlyN_fiber_not_isCornerFree`,
  `Papers.«arxiv-2102.00421».counterexample_exactlyN_two_fiber_not_isCornerFree`: counterexample
  for every $N \ge 2$ showing that Claim 1.2(2) fails literally on the inactive region
  $x + y \ge N$ of `[N]^3`, even for optimal one-round protocols for `exactlyNFun N`.
- `Papers.«arxiv-2102.00421».isCornerFree_oneRoundFiber_of_computes_additionFun`,
  `Papers.«arxiv-2102.00421».isCornerFree_activeOneRoundFiber_of_computes_exactlyNFun`: the two
  sharp repairs of Claim 1.2(2) — full fibers $S(T)$ are corner-free for `additionFun N` on
  $[N] \times [N] \times [2N]$, and active-triangle fibers $S(T) \cap \{x + y < N\}$ are
  corner-free for `exactlyNFun N` on $[N]^3$.
- `Papers.«arxiv-2102.00421».sq_le_two_pow_mul_maxCornerFreeCard_of_additionFun`,
  `Papers.«arxiv-2102.00421».two_zpow_neg_le_cornerFreeDensity_of_additionFun`,
  `Papers.«arxiv-2102.00421».sq_le_two_pow_mul_maxCornerFreeCard_of_exactlyNFun`,
  `Papers.«arxiv-2102.00421».sq_le_two_pow_mul_maxCornerFreeCard_of_exactlyNFun_two_mul_add_one`:
  pigeonhole lower bounds on `Finset.maxCornerFreeCard N` and `Finset.cornerFreeDensity N`.
- `Papers.«arxiv-2102.00421».exactlyNSubSqrtLogConjecture_imp_cornerFreeSubSqrtLogConjecture`,
  `Papers.«arxiv-2102.00421».exactlyNPolyLogLogConjecture_imp_cornerFreePolyLogLogConjecture`:
  Section 3 implications translating Conjecture 3.1 (`ExactlyNSubSqrtLogConjecture` and
  `ExactlyNPolyLogLogConjecture`) into Conjecture 3.2 (`Finset.CornerFreeSubSqrtLogConjecture`
  and `Finset.CornerFreePolyLogLogConjecture`).

## Source correspondence

- `shraibman2021.tex` Section 1.1, lines 237–252 (`\label{claim_CFL_1}`): Claim 1.2(1)–(2),
  counterexample on $x + y \ge N$, and sharp repairs for `additionFun N` and `activeOneRoundFiber`.
- `shraibman2021.tex` Section 3, lines 581–594: translation from Conjecture 3.1 to Conjecture 3.2.
-/

public section

namespace Papers.arxiv_2102_00421

open CommunicationComplexity

/-! ### Message Fibers and the Active Triangle -/

section Fibers

/-- The message fiber $S(T) = \{(x, y) \in [N]^2 \mid \mathbb{T}(x, y) = T\}$ of player $P_z$
in a one-round NOF protocol `R` on `[N] × [N] × X₂`. -/
def oneRoundFiber {N m : ℕ} {X₂ : Type*}
    (R : OneRoundNOFProtocol (GridElem N) (GridElem N) X₂ m) (T : Fin m → Bool) :
    Finset (ℕ × ℕ) :=
  (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦
    if h : p.1 ∈ Finset.Icc 1 N ∧ p.2 ∈ Finset.Icc 1 N then
      R.msgPz ⟨p.1, h.1⟩ ⟨p.2, h.2⟩ = T
    else False

/-- Definitional equality unfolding `oneRoundFiber`. -/
lemma oneRoundFiber_def {N m : ℕ} {X₂ : Type*}
    (R : OneRoundNOFProtocol (GridElem N) (GridElem N) X₂ m) (T : Fin m → Bool) :
    oneRoundFiber R T =
      (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦
        if h : p.1 ∈ Finset.Icc 1 N ∧ p.2 ∈ Finset.Icc 1 N then
          R.msgPz ⟨p.1, h.1⟩ ⟨p.2, h.2⟩ = T
        else False := by rfl

/-- Membership characterization of `oneRoundFiber`. -/
@[simp, grind =] lemma mem_oneRoundFiber {N m : ℕ} {X₂ : Type*}
    {R : OneRoundNOFProtocol (GridElem N) (GridElem N) X₂ m} {T : Fin m → Bool} {p : ℕ × ℕ} :
    p ∈ oneRoundFiber R T ↔
      ∃ (hx : p.1 ∈ Finset.Icc 1 N) (hy : p.2 ∈ Finset.Icc 1 N),
        R.msgPz ⟨p.1, hx⟩ ⟨p.2, hy⟩ = T := by
  rw [oneRoundFiber_def, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨hx, hy⟩, hmsg⟩
    simp only [hx, hy, and_self, dite_true] at hmsg
    exact ⟨hx, hy, hmsg⟩
  · rintro ⟨hx, hy, hmsg⟩
    refine ⟨⟨hx, hy⟩, ?_⟩
    simp only [hx, hy, and_self, dite_true]
    exact hmsg

/-- Every message fiber `oneRoundFiber R T` is a subset of `[N] × [N]`. -/
lemma oneRoundFiber_subset {N m : ℕ} {X₂ : Type*}
    (R : OneRoundNOFProtocol (GridElem N) (GridElem N) X₂ m) (T : Fin m → Bool) :
    oneRoundFiber R T ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N := by
  rw [oneRoundFiber_def]
  exact Finset.filter_subset _ _

/-- The active triangle $\{(x, y) \in [N]^2 \mid x + y < N\}$ where `x + y + z = N` has a valid
solution `z ∈ [N]`. -/
def activeTriangle (N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦ p.1 + p.2 < N

/-- Definitional equality unfolding `activeTriangle`. -/
lemma activeTriangle_def (N : ℕ) :
    activeTriangle N = (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦ p.1 + p.2 < N := by rfl

/-- Membership characterization of `activeTriangle`. -/
@[simp, grind =] lemma mem_activeTriangle {N : ℕ} {p : ℕ × ℕ} :
    p ∈ activeTriangle N ↔ p.1 ∈ Finset.Icc 1 N ∧ p.2 ∈ Finset.Icc 1 N ∧ p.1 + p.2 < N := by
  rw [activeTriangle_def, Finset.mem_filter, Finset.mem_product, and_assoc]

/-- `activeTriangle N` is a subset of `[N] × [N]`. -/
lemma activeTriangle_subset (N : ℕ) : activeTriangle N ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N := by
  rw [activeTriangle_def]
  exact Finset.filter_subset _ _

/-- Exact cardinality identity `2 * #(activeTriangle N) = (N - 1) * (N - 2)` for all `N : ℕ`. -/
theorem two_mul_card_activeTriangle (N : ℕ) :
    2 * (activeTriangle N).card = (N - 1) * (N - 2) := by
  induction N with
  | zero => simp [activeTriangle_def]
  | succ N ih =>
    cases N with
    | zero =>
      have hEmpty : activeTriangle 1 = ∅ := by
        ext p
        simp only [mem_activeTriangle, Finset.mem_Icc, Finset.notMem_empty, iff_false]
        omega
      simp [hEmpty]
    | succ M =>
      let diag : Finset (ℕ × ℕ) := (Finset.Icc 1 M).image fun x ↦ (x, M + 1 - x)
      have hdisj : Disjoint (activeTriangle (M + 1)) diag := by
        rw [Finset.disjoint_left]
        intro p hp hpd
        rw [mem_activeTriangle] at hp
        rcases Finset.mem_image.mp hpd with ⟨x, hx, rfl⟩
        rw [Finset.mem_Icc] at hx
        omega
      have hunion : activeTriangle (M + 2) = activeTriangle (M + 1) ∪ diag := by
        ext ⟨x, y⟩
        simp only [mem_activeTriangle, Finset.mem_union, Finset.mem_Icc, diag, Finset.mem_image,
          Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, hsum⟩
          by_cases hlt : x + y < M + 1
          · left; exact ⟨⟨hx1, by omega⟩, ⟨hy1, by omega⟩, hlt⟩
          · right; refine ⟨x, ⟨hx1, by omega⟩, rfl, by omega⟩
        · rintro (⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, hlt⟩ | ⟨a, ⟨ha1, ha2⟩, rfl, rfl⟩)
          · exact ⟨⟨hx1, by omega⟩, ⟨hy1, by omega⟩, by omega⟩
          · exact ⟨⟨ha1, by omega⟩, ⟨by omega, by omega⟩, by omega⟩
      have hcard_diag : diag.card = M := by
        rw [Finset.card_image_of_injOn]
        · simp
        · intro a _ b _ hab
          exact (Prod.mk.inj hab).1
      rw [hunion, Finset.card_union_of_disjoint hdisj, hcard_diag, mul_add, ih]
      cases M with
      | zero => simp
      | succ k =>
        have h1 : k + 1 + 1 - 1 = k + 1 := by omega
        have h2 : k + 1 + 1 - 2 = k := by omega
        have h3 : k + 1 + 2 - 1 = k + 2 := by omega
        have h4 : k + 1 + 2 - 2 = k + 1 := by omega
        rw [h1, h2, h3, h4]
        ring

/-- Active-region message fiber $S(T) \cap \{(x, y) \in [N]^2 \mid x + y < N\}$. -/
def activeOneRoundFiber {N m : ℕ} {X₂ : Type*}
    (R : OneRoundNOFProtocol (GridElem N) (GridElem N) X₂ m) (T : Fin m → Bool) :
    Finset (ℕ × ℕ) :=
  (oneRoundFiber R T).filter fun p ↦ p.1 + p.2 < N

/-- Definitional equality unfolding `activeOneRoundFiber`. -/
lemma activeOneRoundFiber_def {N m : ℕ} {X₂ : Type*}
    (R : OneRoundNOFProtocol (GridElem N) (GridElem N) X₂ m) (T : Fin m → Bool) :
    activeOneRoundFiber R T = (oneRoundFiber R T).filter fun p ↦ p.1 + p.2 < N := by rfl

/-- Membership characterization of `activeOneRoundFiber`. -/
@[simp, grind =] lemma mem_activeOneRoundFiber {N m : ℕ} {X₂ : Type*}
    {R : OneRoundNOFProtocol (GridElem N) (GridElem N) X₂ m} {T : Fin m → Bool} {p : ℕ × ℕ} :
    p ∈ activeOneRoundFiber R T ↔ p ∈ oneRoundFiber R T ∧ p.1 + p.2 < N := by
  rw [activeOneRoundFiber_def, Finset.mem_filter]

/-- Every `activeOneRoundFiber R T` is a subset of `[N] × [N]`. -/
lemma activeOneRoundFiber_subset {N m : ℕ} {X₂ : Type*}
    (R : OneRoundNOFProtocol (GridElem N) (GridElem N) X₂ m) (T : Fin m → Bool) :
    activeOneRoundFiber R T ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N := by
  rw [activeOneRoundFiber_def]
  exact (Finset.filter_subset _ _).trans (oneRoundFiber_subset R T)

end Fibers

/-! ### Claim 1.2(1): Optimality of One-Round Protocols -/

section Claim1_2_Part1

/-- **Claim 1.2(1) for `exactlyNFun N`**: there exists an optimal one-round protocol for
`exactlyNFun N` whose `P_z`-message length `m = oneRoundNOFComplexity (exactlyNFun N)` satisfies
`m ≤ nofComplexity (exactlyNFun N) ≤ m + 2` (so total blackboard cost `m + 2` lies in
`[C_3, C_3 + 2]`). -/
theorem exists_optimal_oneRound_exactlyN (N : ℕ) :
    ∃ R : OneRoundNOFProtocol (GridElem N) (GridElem N) (GridElem N)
        (oneRoundNOFComplexity (exactlyNFun N)),
      R.Computes (exactlyNFun N) ∧
      oneRoundNOFComplexity (exactlyNFun N) ≤ nofComplexity (exactlyNFun N) ∧
      nofComplexity (exactlyNFun N) ≤ oneRoundNOFComplexity (exactlyNFun N) + 2 := by
  have hmem : HasOneRoundNOFComplexity (exactlyNFun N) (oneRoundNOFComplexity (exactlyNFun N)) := by
    rw [oneRoundNOFComplexity_def]
    exact Nat.sInf_mem (s := {m | HasOneRoundNOFComplexity (exactlyNFun N) m})
      ⟨_, hasOneRoundNOFComplexity_exactlyNFun N⟩
  rcases hasOneRoundNOFComplexity_iff.mp hmem with ⟨R, hR⟩
  exact ⟨R, hR, oneRoundNOFComplexity_exactlyNFun_le N,
    nofComplexity_exactlyNFun_le_oneRound_add_two N⟩

/-- **Claim 1.2(1) for `additionFun N`**: optimal one-round protocol existence and exact
`[C_3, C_3 + 2]` blackboard cost optimality on `[N] × [N] × [2N]`. -/
theorem exists_optimal_oneRound_additionFun (N : ℕ) :
    ∃ R : OneRoundNOFProtocol (GridElem N) (GridElem N) (GridElem (2 * N))
        (oneRoundNOFComplexity (additionFun N)),
      R.Computes (additionFun N) ∧
      oneRoundNOFComplexity (additionFun N) ≤ nofComplexity (additionFun N) ∧
      nofComplexity (additionFun N) ≤ oneRoundNOFComplexity (additionFun N) + 2 := by
  have hmem : HasOneRoundNOFComplexity (additionFun N) (oneRoundNOFComplexity (additionFun N)) := by
    rw [oneRoundNOFComplexity_def]
    exact Nat.sInf_mem (s := {m | HasOneRoundNOFComplexity (additionFun N) m})
      ⟨_, hasOneRoundNOFComplexity_additionFun N⟩
  rcases hasOneRoundNOFComplexity_iff.mp hmem with ⟨R, hR⟩
  exact ⟨R, hR, oneRoundNOFComplexity_additionFun_le N,
    nofComplexity_additionFun_le_oneRound_add_two N⟩

/-- **Claim 1.2(1) for `additionGridFun N`**: optimal one-round protocol existence and exact
`[C_3, C_3 + 2]` blackboard cost optimality on `[N]^3`. -/
theorem exists_optimal_oneRound_additionGridFun (N : ℕ) :
    ∃ R : OneRoundNOFProtocol (GridElem N) (GridElem N) (GridElem N)
        (oneRoundNOFComplexity (additionGridFun N)),
      R.Computes (additionGridFun N) ∧
      oneRoundNOFComplexity (additionGridFun N) ≤ nofComplexity (additionGridFun N) ∧
      nofComplexity (additionGridFun N) ≤ oneRoundNOFComplexity (additionGridFun N) + 2 := by
  have hmem : HasOneRoundNOFComplexity (additionGridFun N)
      (oneRoundNOFComplexity (additionGridFun N)) := by
    rw [oneRoundNOFComplexity_def]
    exact Nat.sInf_mem (s := {m | HasOneRoundNOFComplexity (additionGridFun N) m})
      ⟨_, hasOneRoundNOFComplexity_additionGridFun_of_nof (hasNOFComplexity_additionGridFun N)⟩
  rcases hasOneRoundNOFComplexity_iff.mp hmem with ⟨R, hR⟩
  exact ⟨R, hR, oneRoundNOFComplexity_additionGridFun_le N,
    nofComplexity_additionGridFun_le_oneRound_add_two N⟩

end Claim1_2_Part1

/-! ### Claim 1.2(2): Inactive-Region Counterexample and Sharp Repairs -/

section Claim1_2_Part2

private def mkFin3 {X : Fin 3 → Type*} (x : X 0) (y : X 1) (z : X 2) : ∀ i : Fin 3, X i
  | ⟨0, _⟩ => x | ⟨1, _⟩ => y | ⟨2, _⟩ => z

/-- **Counterexample to Literal Claim 1.2(2) on `[N]^3` for all `N ≥ 2`**: for every `N ≥ 2`,
there exists an *optimal* one-round NOF protocol `R` for `exactlyNFun N` (attaining minimum
`P_z`-message length `oneRoundNOFComplexity (exactlyNFun N)`) and a message `T` whose full fiber
`oneRoundFiber R T` contains the nontrivial corner `(N - 1, N - 1), (N - 1, N), (N, N - 1)` and
is therefore NOT corner-free. -/
theorem exists_optimal_oneRound_exactlyN_fiber_not_isCornerFree {N : ℕ} (hN : 2 ≤ N) :
    ∃ (R : OneRoundNOFProtocol (GridElem N) (GridElem N) (GridElem N)
        (oneRoundNOFComplexity (exactlyNFun N)))
      (T : Fin (oneRoundNOFComplexity (exactlyNFun N)) → Bool),
      R.Computes (exactlyNFun N) ∧ ¬ IsCornerFree (oneRoundFiber R T : Set (ℕ × ℕ)) := by
  obtain ⟨R₀, hR₀, _, _⟩ := exists_optimal_oneRound_exactlyN N
  let T₀ : Fin (oneRoundNOFComplexity (exactlyNFun N)) → Bool := fun _ ↦ false
  let R : OneRoundNOFProtocol (GridElem N) (GridElem N) (GridElem N)
      (oneRoundNOFComplexity (exactlyNFun N)) :=
    { msgPz := fun x y ↦ if N - 1 ≤ x.1 ∧ N - 1 ≤ y.1 then T₀ else R₀.msgPz x y
      bitPx := fun y z T ↦ if N - 1 ≤ y.1 then false else R₀.bitPx y z T
      bitPy := fun x z T ↦ if N - 1 ≤ x.1 then false else R₀.bitPy x z T }
  refine ⟨R, T₀, ?_, ?_⟩
  · rw [OneRoundNOFProtocol.computes_iff]
    intro w
    have hx1 : 1 ≤ (w 0 : ℕ) := (Finset.mem_Icc.mp (w 0).2).1
    have hy1 : 1 ≤ (w 1 : ℕ) := (Finset.mem_Icc.mp (w 1).2).1
    have hz1 : 1 ≤ (w 2 : ℕ) := (Finset.mem_Icc.mp (w 2).2).1
    by_cases hx : N - 1 ≤ (w 0 : ℕ)
    · have hfalse : exactlyNFun N w = false := by
        rw [exactlyNFun_apply]; exact decide_eq_false (by omega)
      rw [hfalse, OneRoundNOFProtocol.run_apply]
      simp [R, hx]
    · by_cases hy : N - 1 ≤ (w 1 : ℕ)
      · have hfalse : exactlyNFun N w = false := by
          rw [exactlyNFun_apply]; exact decide_eq_false (by omega)
        rw [hfalse, OneRoundNOFProtocol.run_apply]
        simp [R, hy]
      · have hrun : R.run (w 0) (w 1) (w 2) = R₀.run (w 0) (w 1) (w 2) := by
          simp only [OneRoundNOFProtocol.run_apply, R, hx, hy, false_and, ↓reduceIte]
        rw [hrun, OneRoundNOFProtocol.computes_iff.mp hR₀ w]
  · intro hcf
    have hmem1 : N - 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hmem2 : N ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hp11 : (N - 1, N - 1) ∈ (oneRoundFiber R T₀ : Set (ℕ × ℕ)) := by
      rw [Finset.mem_coe, mem_oneRoundFiber]
      exact ⟨hmem1, hmem1, by simp [R]⟩
    have hp12 : (N - 1, N) ∈ (oneRoundFiber R T₀ : Set (ℕ × ℕ)) := by
      rw [Finset.mem_coe, mem_oneRoundFiber]
      exact ⟨hmem1, hmem2, by simp [R, show N - 1 ≤ N by omega]⟩
    have hp21 : (N, N - 1) ∈ (oneRoundFiber R T₀ : Set (ℕ × ℕ)) := by
      rw [Finset.mem_coe, mem_oneRoundFiber]
      exact ⟨hmem2, hmem1, by simp [R, show N - 1 ≤ N by omega]⟩
    have hcorner : IsCorner (oneRoundFiber R T₀ : Set (ℕ × ℕ)) (N - 1) (N - 1) N N :=
      ⟨hp11, hp12, hp21, by omega⟩
    have heq := hcf hcorner
    omega

/-- Concrete `N = 2` counterexample: the `0`-bit one-round protocol for `exactlyNFun 2` has full
fiber `{1, 2} × {1, 2}` containing the nontrivial corner `(1, 1), (1, 2), (2, 1)`. -/
theorem counterexample_exactlyN_two_fiber_not_isCornerFree :
    let R : OneRoundNOFProtocol (GridElem 2) (GridElem 2) (GridElem 2) 0 :=
      ⟨fun _ _ ↦ Fin.elim0, fun _ _ _ ↦ false, fun _ _ _ ↦ false⟩
    R.Computes (exactlyNFun 2) ∧ ¬ IsCornerFree (oneRoundFiber R Fin.elim0 : Set (ℕ × ℕ)) := by
  intro R
  refine ⟨OneRoundNOFProtocol.computes_iff.mpr fun w ↦ ?_, fun hcf ↦ ?_⟩
  · have hx1 : 1 ≤ (w 0 : ℕ) := (Finset.mem_Icc.mp (w 0).2).1
    have hy1 : 1 ≤ (w 1 : ℕ) := (Finset.mem_Icc.mp (w 1).2).1
    have hz1 : 1 ≤ (w 2 : ℕ) := (Finset.mem_Icc.mp (w 2).2).1
    rw [OneRoundNOFProtocol.run_apply, exactlyNFun_apply]
    exact (decide_eq_false (by omega)).symm
  · have h1 : 1 ∈ Finset.Icc 1 2 := by simp
    have h2 : 2 ∈ Finset.Icc 1 2 := by simp
    have hcorner : IsCorner (oneRoundFiber R Fin.elim0 : Set (ℕ × ℕ)) 1 1 2 2 :=
      ⟨by rw [Finset.mem_coe, mem_oneRoundFiber]; exact ⟨h1, h1, rfl⟩,
       by rw [Finset.mem_coe, mem_oneRoundFiber]; exact ⟨h1, h2, rfl⟩,
       by rw [Finset.mem_coe, mem_oneRoundFiber]; exact ⟨h2, h1, rfl⟩, by omega⟩
    have heq := hcf hcorner
    omega

/-- **Claim 1.2(2) — Sharp Repair A (Addition Problem on `[N] × [N] × [2N]`)**: for any one-round
NOF protocol `R` computing `additionFun N` and every `P_z`-message `T`, the full message fiber
`oneRoundFiber R T` is corner-free. -/
theorem isCornerFree_oneRoundFiber_of_computes_additionFun {N m : ℕ}
    {R : OneRoundNOFProtocol (GridElem N) (GridElem N) (GridElem (2 * N)) m}
    (hR : R.Computes (additionFun N)) (T : Fin m → Bool) :
    IsCornerFree (oneRoundFiber R T : Set (ℕ × ℕ)) := by
  have hR' := OneRoundNOFProtocol.computes_iff.mp hR
  intro x₁ y₁ x₂ y₂ hc
  rcases mem_oneRoundFiber.mp (Finset.mem_coe.mp hc.fst_fst_mem) with ⟨hx₁, hy₁, hT₁₁⟩
  rcases mem_oneRoundFiber.mp (Finset.mem_coe.mp hc.fst_snd_mem) with ⟨_, hy₂, hT₁₂⟩
  rcases mem_oneRoundFiber.mp (Finset.mem_coe.mp hc.snd_fst_mem) with ⟨hx₂, _, hT₂₁⟩
  have hz_mem : x₂ + y₁ ∈ Finset.Icc 1 (2 * N) := Finset.mem_Icc.mpr
    ⟨by have := (Finset.mem_Icc.mp hx₂).1; omega,
     by have := (Finset.mem_Icc.mp hx₂).2; have := (Finset.mem_Icc.mp hy₁).2; omega⟩
  let z : GridElem (2 * N) := ⟨x₂ + y₁, hz_mem⟩
  have h21 : R.run ⟨x₂, hx₂⟩ ⟨y₁, hy₁⟩ z = true := by
    have hw := hR' (mkFin3 (X := additionDom N) ⟨x₂, hx₂⟩ ⟨y₁, hy₁⟩ z)
    rw [additionFun_apply] at hw
    simpa [mkFin3, z] using hw
  have h12 : R.run ⟨x₁, hx₁⟩ ⟨y₂, hy₂⟩ z = true := by
    have hw := hR' (mkFin3 (X := additionDom N) ⟨x₁, hx₁⟩ ⟨y₂, hy₂⟩ z)
    rw [additionFun_apply] at hw
    have hadd := hc.add_eq_add
    simpa [mkFin3, z, hadd] using hw
  rw [OneRoundNOFProtocol.run_apply, hT₂₁, Bool.and_eq_true] at h21
  rw [OneRoundNOFProtocol.run_apply, hT₁₂, Bool.and_eq_true] at h12
  have h11 : R.run ⟨x₁, hx₁⟩ ⟨y₁, hy₁⟩ z = true := by
    rw [OneRoundNOFProtocol.run_apply, hT₁₁, h21.1, h12.2]; rfl
  have hw11 := hR' (mkFin3 (X := additionDom N) ⟨x₁, hx₁⟩ ⟨y₁, hy₁⟩ z)
  rw [show mkFin3 (X := additionDom N) ⟨x₁, hx₁⟩ ⟨y₁, hy₁⟩ z 0 = ⟨x₁, hx₁⟩ from rfl,
    show mkFin3 (X := additionDom N) ⟨x₁, hx₁⟩ ⟨y₁, hy₁⟩ z 1 = ⟨y₁, hy₁⟩ from rfl,
    show mkFin3 (X := additionDom N) ⟨x₁, hx₁⟩ ⟨y₁, hy₁⟩ z 2 = z from rfl,
    h11, additionFun_apply] at hw11
  have heq : x₁ + y₁ = x₂ + y₁ := by
    have := (decide_eq_true_eq.mp hw11.symm)
    simpa [mkFin3, z] using this
  omega

/-- **Claim 1.2(2) — Sharp Repair B (Active-Triangle Restriction for `exactlyNFun N`)**: for any
one-round NOF protocol `R` computing `exactlyNFun N` and every `P_z`-message `T`, the active-region
message fiber `activeOneRoundFiber R T` is corner-free. -/
theorem isCornerFree_activeOneRoundFiber_of_computes_exactlyNFun {N m : ℕ}
    {R : OneRoundNOFProtocol (GridElem N) (GridElem N) (GridElem N) m}
    (hR : R.Computes (exactlyNFun N)) (T : Fin m → Bool) :
    IsCornerFree (activeOneRoundFiber R T : Set (ℕ × ℕ)) := by
  have hR' := OneRoundNOFProtocol.computes_iff.mp hR
  intro x₁ y₁ x₂ y₂ hc
  rcases mem_activeOneRoundFiber.mp (Finset.mem_coe.mp hc.fst_fst_mem) with ⟨hm₁₁, _⟩
  rcases mem_activeOneRoundFiber.mp (Finset.mem_coe.mp hc.fst_snd_mem) with ⟨hm₁₂, _⟩
  rcases mem_activeOneRoundFiber.mp (Finset.mem_coe.mp hc.snd_fst_mem) with ⟨hm₂₁, hlt₂₁⟩
  rcases mem_oneRoundFiber.mp hm₁₁ with ⟨hx₁, hy₁, hT₁₁⟩
  rcases mem_oneRoundFiber.mp hm₁₂ with ⟨_, hy₂, hT₁₂⟩
  rcases mem_oneRoundFiber.mp hm₂₁ with ⟨hx₂, _, hT₂₁⟩
  have hz_mem : N - (x₂ + y₁) ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  let z : GridElem N := ⟨N - (x₂ + y₁), hz_mem⟩
  have h21 : R.run ⟨x₂, hx₂⟩ ⟨y₁, hy₁⟩ z = true := by
    have hw := hR' (mkFin3 (X := fun _ ↦ GridElem N) ⟨x₂, hx₂⟩ ⟨y₁, hy₁⟩ z)
    rw [exactlyNFun_apply] at hw
    simpa [mkFin3, z, show x₂ + y₁ + (N - (x₂ + y₁)) = N by omega] using hw
  have h12 : R.run ⟨x₁, hx₁⟩ ⟨y₂, hy₂⟩ z = true := by
    have hw := hR' (mkFin3 (X := fun _ ↦ GridElem N) ⟨x₁, hx₁⟩ ⟨y₂, hy₂⟩ z)
    rw [exactlyNFun_apply] at hw
    have hadd := hc.add_eq_add
    simpa [mkFin3, z, show x₁ + y₂ + (N - (x₂ + y₁)) = N by omega] using hw
  rw [OneRoundNOFProtocol.run_apply, hT₂₁, Bool.and_eq_true] at h21
  rw [OneRoundNOFProtocol.run_apply, hT₁₂, Bool.and_eq_true] at h12
  have h11 : R.run ⟨x₁, hx₁⟩ ⟨y₁, hy₁⟩ z = true := by
    rw [OneRoundNOFProtocol.run_apply, hT₁₁, h21.1, h12.2]; rfl
  have hw11 := hR' (mkFin3 (X := fun _ ↦ GridElem N) ⟨x₁, hx₁⟩ ⟨y₁, hy₁⟩ z)
  rw [show mkFin3 (X := fun _ ↦ GridElem N) ⟨x₁, hx₁⟩ ⟨y₁, hy₁⟩ z 0 = ⟨x₁, hx₁⟩ from rfl,
    show mkFin3 (X := fun _ ↦ GridElem N) ⟨x₁, hx₁⟩ ⟨y₁, hy₁⟩ z 1 = ⟨y₁, hy₁⟩ from rfl,
    show mkFin3 (X := fun _ ↦ GridElem N) ⟨x₁, hx₁⟩ ⟨y₁, hy₁⟩ z 2 = z from rfl,
    h11, exactlyNFun_apply] at hw11
  have heq : x₁ + y₁ + (N - (x₂ + y₁)) = N := by
    have := decide_eq_true_eq.mp hw11.symm
    simpa [mkFin3, z] using this
  omega

end Claim1_2_Part2

/-! ### Pigeonhole Bridge: NOF Protocols to Large Corner-Free Sets -/

section PigeonholeBridge

private lemma exists_card_le_two_pow_mul_filter {α : Type*} {m : ℕ}
    (S : Finset α) (f : α → (Fin m → Bool)) :
    ∃ T : Fin m → Bool, S.card ≤ 2 ^ m * (S.filter fun a ↦ f a = T).card := by
  have huniv : (Finset.univ : Finset (Fin m → Bool)).Nonempty :=
    ⟨fun _ ↦ false, Finset.mem_univ _⟩
  obtain ⟨T, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun T : Fin m → Bool ↦ (S.filter fun a ↦ f a = T).card) huniv
  refine ⟨T, ?_⟩
  calc S.card
      = ∑ T' : Fin m → Bool, (S.filter fun a ↦ f a = T').card := by
          rw [← Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)]
    _ ≤ ∑ _T' : Fin m → Bool, (S.filter fun a ↦ f a = T).card :=
          Finset.sum_le_sum fun T' _ ↦ hmax T' (Finset.mem_univ T')
    _ = 2 ^ m * (S.filter fun a ↦ f a = T).card := by
          simp [Finset.sum_const]

private def gridMsg {N m : ℕ} {X₂ : Type*}
    (R : OneRoundNOFProtocol (GridElem N) (GridElem N) X₂ m) (p : ℕ × ℕ) : Fin m → Bool :=
  if h : p.1 ∈ Finset.Icc 1 N ∧ p.2 ∈ Finset.Icc 1 N then
    R.msgPz ⟨p.1, h.1⟩ ⟨p.2, h.2⟩
  else fun _ ↦ false

private lemma filter_gridMsg_eq_oneRoundFiber {N m : ℕ} {X₂ : Type*}
    (R : OneRoundNOFProtocol (GridElem N) (GridElem N) X₂ m) (T : Fin m → Bool) :
    ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦ gridMsg R p = T) = oneRoundFiber R T := by
  ext p
  rw [Finset.mem_filter, Finset.mem_product, mem_oneRoundFiber]
  constructor
  · rintro ⟨⟨hx, hy⟩, hmsg⟩
    simp only [gridMsg, hx, hy, and_self, dite_true] at hmsg
    exact ⟨hx, hy, hmsg⟩
  · rintro ⟨hx, hy, hmsg⟩
    refine ⟨⟨hx, hy⟩, ?_⟩
    simp only [gridMsg, hx, hy, and_self, dite_true]
    exact hmsg

private lemma filter_gridMsg_activeTriangle_eq {N m : ℕ} {X₂ : Type*}
    (R : OneRoundNOFProtocol (GridElem N) (GridElem N) X₂ m) (T : Fin m → Bool) :
    ((activeTriangle N).filter fun p ↦ gridMsg R p = T) = activeOneRoundFiber R T := by
  ext p
  rw [Finset.mem_filter, mem_activeTriangle, mem_activeOneRoundFiber, mem_oneRoundFiber]
  constructor
  · rintro ⟨⟨hx, hy, hlt⟩, hmsg⟩
    simp only [gridMsg, hx, hy, and_self, dite_true] at hmsg
    exact ⟨⟨hx, hy, hmsg⟩, hlt⟩
  · rintro ⟨⟨hx, hy, hmsg⟩, hlt⟩
    refine ⟨⟨hx, hy, hlt⟩, ?_⟩
    simp only [gridMsg, hx, hy, and_self, dite_true]
    exact hmsg

/-- Any one-round NOF protocol with `m`-bit `P_z` message computing `additionFun N` yields a
corner-free fiber `oneRoundFiber R T ⊆ [N]^2` with `N ^ 2 ≤ 2 ^ m * #(oneRoundFiber R T)`. -/
theorem exists_cornerFree_of_oneRound_additionFun {N m : ℕ}
    {R : OneRoundNOFProtocol (GridElem N) (GridElem N) (GridElem (2 * N)) m}
    (hR : R.Computes (additionFun N)) :
    ∃ T : Fin m → Bool,
      IsCornerFree (oneRoundFiber R T : Set (ℕ × ℕ)) ∧
      N ^ 2 ≤ 2 ^ m * (oneRoundFiber R T).card := by
  obtain ⟨T, hT⟩ := exists_card_le_two_pow_mul_filter (Finset.Icc 1 N ×ˢ Finset.Icc 1 N) (gridMsg R)
  rw [filter_gridMsg_eq_oneRoundFiber, Finset.card_product] at hT
  simp only [Nat.card_Icc, add_tsub_cancel_right, ← sq] at hT
  exact ⟨T, isCornerFree_oneRoundFiber_of_computes_additionFun hR T, hT⟩

/-- Any `c`-bit NOF protocol computing `additionFun N` yields a corner-free subset `A ⊆ [N]^2`
satisfying `N ^ 2 ≤ 2 ^ c * A.card` (zero factor loss). -/
theorem exists_cornerFree_of_nof_additionFun {N c : ℕ}
    {P : NOFProtocol (additionDom N) Bool c} (hP : P.Computes (additionFun N)) :
    ∃ A ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
      IsCornerFree (A : Set (ℕ × ℕ)) ∧ N ^ 2 ≤ 2 ^ c * A.card := by
  rcases hasOneRoundNOFComplexity_iff.mp
    (hasOneRoundNOFComplexity_additionFun_of_nof ⟨P, hP⟩) with ⟨R, hR⟩
  obtain ⟨T, hcf, hcard⟩ := exists_cornerFree_of_oneRound_additionFun hR
  exact ⟨oneRoundFiber R T, oneRoundFiber_subset R T, hcf, hcard⟩

/-- From optimal NOF complexity of `additionFun N`: there exists a corner-free subset `A ⊆ [N]^2`
with `N ^ 2 ≤ 2 ^ (nofComplexity (additionFun N)) * A.card`. -/
theorem exists_cornerFree_of_nofComplexity_additionFun (N : ℕ) :
    ∃ A ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
      IsCornerFree (A : Set (ℕ × ℕ)) ∧
      N ^ 2 ≤ 2 ^ (nofComplexity (additionFun N)) * A.card := by
  rcases Nat.sInf_mem (s := {c | HasNOFComplexity (additionFun N) c})
    ⟨_, hasNOFComplexity_additionFun N⟩ with ⟨P, hP⟩
  exact exists_cornerFree_of_nof_additionFun hP

/-- Any one-round NOF protocol with `m`-bit `P_z` message computing `exactlyNFun N` yields a
corner-free active fiber `activeOneRoundFiber R T ⊆ [N]^2` with
`(N - 1) * (N - 2) ≤ 2 ^ (m + 1) * #(activeOneRoundFiber R T)`. -/
theorem exists_cornerFree_of_oneRound_exactlyNFun {N m : ℕ}
    {R : OneRoundNOFProtocol (GridElem N) (GridElem N) (GridElem N) m}
    (hR : R.Computes (exactlyNFun N)) :
    ∃ T : Fin m → Bool,
      IsCornerFree (activeOneRoundFiber R T : Set (ℕ × ℕ)) ∧
      (N - 1) * (N - 2) ≤ 2 ^ (m + 1) * (activeOneRoundFiber R T).card := by
  obtain ⟨T, hT⟩ := exists_card_le_two_pow_mul_filter (activeTriangle N) (gridMsg R)
  rw [filter_gridMsg_activeTriangle_eq] at hT
  refine ⟨T, isCornerFree_activeOneRoundFiber_of_computes_exactlyNFun hR T, ?_⟩
  calc (N - 1) * (N - 2)
      = 2 * (activeTriangle N).card := (two_mul_card_activeTriangle N).symm
    _ ≤ 2 * (2 ^ m * (activeOneRoundFiber R T).card) := Nat.mul_le_mul_left 2 hT
    _ = 2 ^ (m + 1) * (activeOneRoundFiber R T).card := by ring

/-- Any `c`-bit NOF protocol computing `exactlyNFun N` yields a corner-free subset `A ⊆ [N]^2`
satisfying `(N - 1) * (N - 2) ≤ 2 ^ (c + 1) * A.card`. -/
theorem exists_cornerFree_of_nof_exactlyNFun {N c : ℕ}
    {P : NOFProtocol (fun _ : Fin 3 ↦ GridElem N) Bool c} (hP : P.Computes (exactlyNFun N)) :
    ∃ A ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
      IsCornerFree (A : Set (ℕ × ℕ)) ∧ (N - 1) * (N - 2) ≤ 2 ^ (c + 1) * A.card := by
  rcases hasOneRoundNOFComplexity_iff.mp
    (hasOneRoundNOFComplexity_exactlyNFun_of_nof ⟨P, hP⟩) with ⟨R, hR⟩
  obtain ⟨T, hcf, hcard⟩ := exists_cornerFree_of_oneRound_exactlyNFun hR
  exact ⟨activeOneRoundFiber R T, activeOneRoundFiber_subset R T, hcf, hcard⟩

/-- For `N ≥ 4`, any `c`-bit NOF protocol computing `exactlyNFun N` at the *same* `N` yields a
corner-free subset `A ⊆ [N]^2` satisfying `N ^ 2 ≤ 2 ^ (c + 3) * A.card`. -/
theorem exists_cornerFree_of_nof_exactlyNFun_ge_four {N c : ℕ} (hN : 4 ≤ N)
    {P : NOFProtocol (fun _ : Fin 3 ↦ GridElem N) Bool c} (hP : P.Computes (exactlyNFun N)) :
    ∃ A ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
      IsCornerFree (A : Set (ℕ × ℕ)) ∧ N ^ 2 ≤ 2 ^ (c + 3) * A.card := by
  obtain ⟨A, hAsub, hAcf, hcard⟩ := exists_cornerFree_of_nof_exactlyNFun hP
  refine ⟨A, hAsub, hAcf, ?_⟩
  have hsq : N ^ 2 ≤ 4 * ((N - 1) * (N - 2)) := by
    have h1 : N = (N - 4) + 4 := by omega
    set k := N - 4
    have h2 : N - 1 = k + 3 := by omega
    have h3 : N - 2 = k + 2 := by omega
    rw [h2, h3, h1]
    nlinarith
  calc N ^ 2
      ≤ 4 * ((N - 1) * (N - 2)) := hsq
    _ ≤ 4 * (2 ^ (c + 1) * A.card) := Nat.mul_le_mul_left 4 hcard
    _ = 2 ^ (c + 3) * A.card := by ring

/-- Any `c`-bit NOF protocol computing `exactlyNFun (2 * N + 1)` yields a corner-free subset
`A ⊆ [N]^2` with exact factor `N ^ 2 ≤ 2 ^ c * A.card`. -/
theorem exists_cornerFree_of_nof_exactlyNFun_two_mul_add_one {N c : ℕ}
    {P : NOFProtocol (fun _ : Fin 3 ↦ GridElem (2 * N + 1)) Bool c}
    (hP : P.Computes (exactlyNFun (2 * N + 1))) :
    ∃ A ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
      IsCornerFree (A : Set (ℕ × ℕ)) ∧ N ^ 2 ≤ 2 ^ c * A.card := by
  let φ : ∀ i : Fin 3, additionDom N i → GridElem (2 * N + 1)
    | ⟨0, _⟩ => fun x ↦ ⟨x.1, Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp x.2).1, by have := (Finset.mem_Icc.mp x.2).2; omega⟩⟩
    | ⟨1, _⟩ => fun y ↦ ⟨y.1, Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp y.2).1, by have := (Finset.mem_Icc.mp y.2).2; omega⟩⟩
    | ⟨2, _⟩ => fun z ↦ ⟨2 * N + 1 - z.1, Finset.mem_Icc.mpr
        ⟨by have := (Finset.mem_Icc.mp z.2).2; omega,
         by have := (Finset.mem_Icc.mp z.2).1; omega⟩⟩
  have hQ : (P.comap φ).Computes (additionFun N) := hP.comap φ fun x ↦ by
    have hz := (Finset.mem_Icc.mp (x 2).2).2
    simp only [exactlyNFun_apply, additionFun_apply, φ]
    congr 1; exact propext (by omega)
  exact exists_cornerFree_of_nof_additionFun hQ

/-- Optimal-complexity corollary for `exactlyNFun N` (all `N`). -/
theorem exists_cornerFree_of_nofComplexity_exactlyNFun (N : ℕ) :
    ∃ A ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
      IsCornerFree (A : Set (ℕ × ℕ)) ∧
      (N - 1) * (N - 2) ≤ 2 ^ (nofComplexity (exactlyNFun N) + 1) * A.card := by
  rcases Nat.sInf_mem (s := {c | HasNOFComplexity (exactlyNFun N) c})
    ⟨_, hasNOFComplexity_exactlyNFun N⟩ with ⟨P, hP⟩
  exact exists_cornerFree_of_nof_exactlyNFun hP

/-- Optimal-complexity corollary for `exactlyNFun N` (`N ≥ 4`, same `N`). -/
theorem exists_cornerFree_of_nofComplexity_exactlyNFun_ge_four {N : ℕ} (hN : 4 ≤ N) :
    ∃ A ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
      IsCornerFree (A : Set (ℕ × ℕ)) ∧
      N ^ 2 ≤ 2 ^ (nofComplexity (exactlyNFun N) + 3) * A.card := by
  rcases Nat.sInf_mem (s := {c | HasNOFComplexity (exactlyNFun N) c})
    ⟨_, hasNOFComplexity_exactlyNFun N⟩ with ⟨P, hP⟩
  exact exists_cornerFree_of_nof_exactlyNFun_ge_four hN hP

/-- Optimal-complexity corollary via `exactlyNFun (2 * N + 1)` (exact factor `2 ^ c`). -/
theorem exists_cornerFree_of_nofComplexity_exactlyNFun_two_mul_add_one (N : ℕ) :
    ∃ A ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
      IsCornerFree (A : Set (ℕ × ℕ)) ∧
      N ^ 2 ≤ 2 ^ (nofComplexity (exactlyNFun (2 * N + 1))) * A.card := by
  rcases Nat.sInf_mem (s := {c | HasNOFComplexity (exactlyNFun (2 * N + 1)) c})
    ⟨_, hasNOFComplexity_exactlyNFun (2 * N + 1)⟩ with ⟨P, hP⟩
  exact exists_cornerFree_of_nof_exactlyNFun_two_mul_add_one hP

private lemma two_rpow_neg_le_div_sq {N k a : ℕ} (hN : 1 ≤ N) (h : N ^ 2 ≤ 2 ^ k * a) :
    (2 : ℝ) ^ (-(k : ℝ)) ≤ (a : ℝ) / (N : ℝ) ^ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hcast : ((N : ℝ) ^ 2) ≤ (2 : ℝ) ^ k * (a : ℝ) := by exact_mod_cast h
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, inv_eq_one_div,
    div_le_div_iff₀ h2pos hNpos]
  linarith

/-- Real-valued density form of `exists_cornerFree_of_nof_additionFun` (`N ≥ 1`). -/
theorem exists_cornerFree_density_of_nof_additionFun {N c : ℕ} (hN : 1 ≤ N)
    {P : NOFProtocol (additionDom N) Bool c} (hP : P.Computes (additionFun N)) :
    ∃ A ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
      IsCornerFree (A : Set (ℕ × ℕ)) ∧ (2 : ℝ) ^ (-(c : ℝ)) ≤ (A.card : ℝ) / (N : ℝ) ^ 2 := by
  obtain ⟨A, hsub, hcf, hcard⟩ := exists_cornerFree_of_nof_additionFun hP
  exact ⟨A, hsub, hcf, two_rpow_neg_le_div_sq hN hcard⟩

/-- Real-valued density form via `exactlyNFun (2 * N + 1)` (`N ≥ 1`). -/
theorem exists_cornerFree_density_of_nof_exactlyNFun_two_mul_add_one {N c : ℕ} (hN : 1 ≤ N)
    {P : NOFProtocol (fun _ : Fin 3 ↦ GridElem (2 * N + 1)) Bool c}
    (hP : P.Computes (exactlyNFun (2 * N + 1))) :
    ∃ A ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
      IsCornerFree (A : Set (ℕ × ℕ)) ∧ (2 : ℝ) ^ (-(c : ℝ)) ≤ (A.card : ℝ) / (N : ℝ) ^ 2 := by
  obtain ⟨A, hsub, hcf, hcard⟩ := exists_cornerFree_of_nof_exactlyNFun_two_mul_add_one hP
  exact ⟨A, hsub, hcf, two_rpow_neg_le_div_sq hN hcard⟩

/-- Real-valued density form from `nofComplexity (exactlyNFun N)` at the same `N ≥ 4`. -/
theorem exists_cornerFree_density_of_nofComplexity_exactlyNFun {N : ℕ} (hN : 4 ≤ N) :
    ∃ A ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
      IsCornerFree (A : Set (ℕ × ℕ)) ∧
      (2 : ℝ) ^ (-((nofComplexity (exactlyNFun N) : ℝ) + 3)) ≤ (A.card : ℝ) / (N : ℝ) ^ 2 := by
  obtain ⟨A, hsub, hcf, hcard⟩ := exists_cornerFree_of_nofComplexity_exactlyNFun_ge_four hN
  refine ⟨A, hsub, hcf, ?_⟩
  have h := two_rpow_neg_le_div_sq (by omega : 1 ≤ N) hcard
  simpa [Nat.cast_add] using h

/-- Canonical extremal cardinality bound from any `c`-bit NOF protocol computing `additionFun N`:
`N ^ 2 ≤ 2 ^ c * Finset.maxCornerFreeCard N`. -/
theorem sq_le_two_pow_mul_maxCornerFreeCard_of_additionFun {N c : ℕ}
    {P : NOFProtocol (additionDom N) Bool c} (hP : P.Computes (additionFun N)) :
    N ^ 2 ≤ 2 ^ c * Finset.maxCornerFreeCard N := by
  obtain ⟨A, hsub, hcf, hcard⟩ := exists_cornerFree_of_nof_additionFun hP
  exact hcard.trans (Nat.mul_le_mul_left (2 ^ c) (Finset.card_le_maxCornerFreeCard hsub hcf))

/-- Canonical extremal density bound from any `c`-bit NOF protocol computing `additionFun N`
(`1 ≤ N`): `(2 : ℝ) ^ (-(c : ℤ)) ≤ Finset.cornerFreeDensity N`. -/
theorem two_zpow_neg_le_cornerFreeDensity_of_additionFun {N c : ℕ} (hN : 1 ≤ N)
    {P : NOFProtocol (additionDom N) Bool c} (hP : P.Computes (additionFun N)) :
    (2 : ℝ) ^ (-(c : ℤ)) ≤ Finset.cornerFreeDensity N := by
  obtain ⟨A, hsub, hcf, hdens⟩ := exists_cornerFree_density_of_nof_additionFun hN hP
  rw [← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast]
  exact hdens.trans (Finset.div_sq_le_cornerFreeDensity hsub hcf)

/-- Canonical extremal cardinality bound from `nofComplexity (exactlyNFun N)` for `4 ≤ N`:
`N ^ 2 ≤ 2 ^ (nofComplexity (exactlyNFun N) + 3) * Finset.maxCornerFreeCard N`. -/
theorem sq_le_two_pow_mul_maxCornerFreeCard_of_exactlyNFun {N : ℕ} (hN : 4 ≤ N) :
    N ^ 2 ≤ 2 ^ (nofComplexity (exactlyNFun N) + 3) * Finset.maxCornerFreeCard N := by
  obtain ⟨A, hsub, hcf, hcard⟩ := exists_cornerFree_of_nofComplexity_exactlyNFun_ge_four hN
  exact hcard.trans (Nat.mul_le_mul_left _ (Finset.card_le_maxCornerFreeCard hsub hcf))

/-- Exact zero-loss extremal cardinality bound via `exactlyNFun (2 * N + 1)` for every `N : ℕ`:
`N ^ 2 ≤ 2 ^ nofComplexity (exactlyNFun (2 * N + 1)) * Finset.maxCornerFreeCard N`. -/
theorem sq_le_two_pow_mul_maxCornerFreeCard_of_exactlyNFun_two_mul_add_one (N : ℕ) :
    N ^ 2 ≤ 2 ^ nofComplexity (exactlyNFun (2 * N + 1)) * Finset.maxCornerFreeCard N := by
  obtain ⟨A, hsub, hcf, hcard⟩ := exists_cornerFree_of_nofComplexity_exactlyNFun_two_mul_add_one N
  exact hcard.trans (Nat.mul_le_mul_left _ (Finset.card_le_maxCornerFreeCard hsub hcf))

end PigeonholeBridge

/-! ### Section 3: Translation from Conjecture 3.1 to Conjecture 3.2 -/

section ConjectureTranslation

private lemma tendsto_sqrt_logb_two_nat :
    Filter.Tendsto (fun N : ℕ ↦ Real.sqrt (Real.logb 2 (N : ℝ))) Filter.atTop Filter.atTop :=
  Real.tendsto_sqrt_atTop.comp
    ((Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop)

private lemma tendsto_logb_two_logb_two_nat :
    Filter.Tendsto (fun N : ℕ ↦ Real.logb 2 (Real.logb 2 (N : ℝ))) Filter.atTop Filter.atTop :=
  (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp
    ((Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop)

/-- **Section 3 Translation (Part 1, explicit subset form)**: Conjecture 3.1
($C_3(\mathrm{Exactly}_N) = o(\sqrt{\log_2 N})$) implies the existence of a function
$e(N) = o(\sqrt{\log_2 N})$ such that eventually `[N] × [N]` contains a corner-free subset of
density at least $2^{-e(N)}$. -/
theorem exists_cornerFree_subSqrtLog_of_exactlyNSubSqrtLogConjecture
    (h : ExactlyNSubSqrtLogConjecture) :
    ∃ e : ℕ → ℝ,
      Asymptotics.IsLittleO Filter.atTop e (fun N : ℕ ↦ Real.sqrt (Real.logb 2 (N : ℝ))) ∧
      ∀ᶠ N : ℕ in Filter.atTop,
        ∃ A ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
          IsCornerFree (A : Set (ℕ × ℕ)) ∧ (2 : ℝ) ^ (-e N) ≤ (A.card : ℝ) / (N : ℝ) ^ 2 := by
  refine ⟨fun N ↦ (nofComplexity (exactlyNFun N) : ℝ) + 3, ?_, ?_⟩
  · have h3 : Asymptotics.IsLittleO Filter.atTop (fun _ : ℕ ↦ (3 : ℝ))
        (fun N : ℕ ↦ Real.sqrt (Real.logb 2 (N : ℝ))) :=
      Asymptotics.isLittleO_const_left.mpr (Or.inr
        (tendsto_norm_atTop_atTop.comp tendsto_sqrt_logb_two_nat))
    exact (exactlyNSubSqrtLogConjecture_iff.mp h).add h3
  · filter_upwards [Filter.eventually_ge_atTop 4] with N hN
    exact exists_cornerFree_density_of_nofComplexity_exactlyNFun hN

/-- **Section 3 Translation (Part 2, explicit subset form)**: the stronger Conjecture 3.1
($C_3(\mathrm{Exactly}_N) \le (\log_2 \log_2 N)^{O(1)}$) implies that there exists $C' > 0$ such
that eventually `[N] × [N]` contains a corner-free subset of density at least
$2^{-(\log_2 \log_2 N)^{C'}}$. -/
theorem exists_cornerFree_polyLogLog_of_exactlyNPolyLogLogConjecture
    (h : ExactlyNPolyLogLogConjecture) :
    ∃ C' : ℝ, 0 < C' ∧
      ∀ᶠ N : ℕ in Filter.atTop,
        ∃ A ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
          IsCornerFree (A : Set (ℕ × ℕ)) ∧
          (2 : ℝ) ^ (-((Real.logb 2 (Real.logb 2 (N : ℝ))) ^ C')) ≤
            (A.card : ℝ) / (N : ℝ) ^ 2 := by
  rcases exactlyNPolyLogLogConjecture_iff.mp h with ⟨C, hC, hEv⟩
  refine ⟨C + 1, by linarith, ?_⟩
  filter_upwards [hEv, Filter.eventually_ge_atTop 4,
    tendsto_logb_two_logb_two_nat.eventually_ge_atTop (4 : ℝ)] with N hN h4 hll
  obtain ⟨A, hsub, hcf, hdens⟩ := exists_cornerFree_density_of_nofComplexity_exactlyNFun h4
  refine ⟨A, hsub, hcf, le_trans ?_ hdens⟩
  have h1 : (1 : ℝ) ≤ Real.logb 2 (Real.logb 2 (N : ℝ)) := by linarith
  have hpow1 : (1 : ℝ) ≤ (Real.logb 2 (Real.logb 2 (N : ℝ))) ^ C :=
    Real.one_le_rpow h1 hC.le
  have hexp : (nofComplexity (exactlyNFun N) : ℝ) + 3 ≤
      (Real.logb 2 (Real.logb 2 (N : ℝ))) ^ (C + 1) := by
    calc (nofComplexity (exactlyNFun N) : ℝ) + 3
        ≤ (Real.logb 2 (Real.logb 2 (N : ℝ))) ^ C + 3 := by linarith
      _ ≤ (Real.logb 2 (Real.logb 2 (N : ℝ))) ^ C + 3 * (Real.logb 2 (Real.logb 2 (N : ℝ))) ^ C :=
          by linarith
      _ = 4 * (Real.logb 2 (Real.logb 2 (N : ℝ))) ^ C := by ring
      _ ≤ Real.logb 2 (Real.logb 2 (N : ℝ)) * (Real.logb 2 (Real.logb 2 (N : ℝ))) ^ C :=
          mul_le_mul_of_nonneg_right hll (by linarith)
      _ = (Real.logb 2 (Real.logb 2 (N : ℝ))) ^ (C + 1) := by
          rw [Real.rpow_add (by linarith), Real.rpow_one, mul_comm]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith)

/-- **Section 3 Conjecture Translation (`shraibman2021.tex` lines 581–589)**:
`ExactlyNSubSqrtLogConjecture` implies `Finset.CornerFreeSubSqrtLogConjecture`. -/
theorem exactlyNSubSqrtLogConjecture_imp_cornerFreeSubSqrtLogConjecture
    (h : ExactlyNSubSqrtLogConjecture) : Finset.CornerFreeSubSqrtLogConjecture := by
  obtain ⟨e, he, hEv⟩ := exists_cornerFree_subSqrtLog_of_exactlyNSubSqrtLogConjecture h
  rw [Finset.cornerFreeSubSqrtLogConjecture_iff]
  refine ⟨e, he, ?_⟩
  filter_upwards [hEv] with N ⟨A, hsub, hcf, hdens⟩
  exact hdens.trans (Finset.div_sq_le_cornerFreeDensity hsub hcf)

/-- **Section 3 Conjecture Translation (`shraibman2021.tex` lines 581–594)**:
`ExactlyNPolyLogLogConjecture` implies `Finset.CornerFreePolyLogLogConjecture`. -/
theorem exactlyNPolyLogLogConjecture_imp_cornerFreePolyLogLogConjecture
    (h : ExactlyNPolyLogLogConjecture) : Finset.CornerFreePolyLogLogConjecture := by
  obtain ⟨C', hC', hEv⟩ := exists_cornerFree_polyLogLog_of_exactlyNPolyLogLogConjecture h
  rw [Finset.cornerFreePolyLogLogConjecture_iff]
  refine ⟨C', hC', ?_⟩
  filter_upwards [hEv] with N ⟨A, hsub, hcf, hdens⟩
  exact hdens.trans (Finset.div_sq_le_cornerFreeDensity hsub hcf)

end ConjectureTranslation

end Papers.arxiv_2102_00421
