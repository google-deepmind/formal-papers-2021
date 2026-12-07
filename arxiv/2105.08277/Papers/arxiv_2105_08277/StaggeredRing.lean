module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takao Komatsu, "Asymmetric Circular Graph
   with Hosoya Index and Negative Continued Fractions", arXiv:2105.08277,
   https://arxiv.org/abs/2105.08277. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2105_08277.CircularGraphs

import PaperLib.Combinatorics.Graph.Tree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Graph.Delete

/-!
# Staggered Circular Multigraphs and Negative Continued Fractions

Formalization of the staggered non-uniform circular multigraph `U_{n,m}^{(r,s)}`, its closing-bond
decomposition into two alternating caterpillar-bond multigraphs, the auxiliary recurrences `f_k`
and `g_k`, the negative continued fraction and Binet-type closed-form identities of Theorem 1
(``), the positive caterpillar-bond conversion of Remark (2), and explicit
evaluations for `U_{2,3}^{(1,5)}`, Kekulé benzene `C_6H_6 = U_{3,1}^{(2,1)}`, and OEIS sequences
from Sections 2–3 of Komatsu (`arXiv:2105.08277v2`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2105_08277.staggeredRingGraph`,
  `Papers.arxiv_2105_08277.instLooplessStaggeredRingGraph`,
  `Papers.arxiv_2105_08277.connected_staggeredRingGraph`,
  `Papers.arxiv_2105_08277.staggeredRingParam`,
  `Papers.arxiv_2105_08277.hosoyaIndex_caterpillarBond_two_eq_staggeredRingParam`,
  `Papers.arxiv_2105_08277.hosoyaIndex_staggeredRingGraph_decomp`:
  staggered circular multigraph `U_{n,m}^{(r,s)}`, parameter `M = (m + 1)^2 + r + s`, and
  caterpillar-bond decomposition (`\eqref{eq:g-2subg}`).
- `Papers.arxiv_2105_08277.staggeredSubgraphSeqF`,
  `Papers.arxiv_2105_08277.staggeredSubgraphSeqG`,
  `Papers.arxiv_2105_08277.hosoyaIndex_staggeredRingGraph_eq_f_add_s_mul_g`,
  `Papers.arxiv_2105_08277.hosoyaIndex_staggeredRingGraph_eq_lucasRecSeq`,
  `Papers.arxiv_2105_08277.staggeredRingSeq`:
  auxiliary sequences `f_k` and `g_k`, their even-index three-term linear recurrences, and
  identification of `u_n = Z(U_{n,m}^{(r,s)})` with `lucasRecSeq M (r * s) n`.
- `Papers.arxiv_2105_08277.evalNegCFConst_staggeredRingGraph`,
  `Papers.arxiv_2105_08277.hosoyaIndex_staggeredRingGraph_div_eq_negCF`,
  `Papers.arxiv_2105_08277.hosoyaIndex_staggeredRingGraph_eq_binet`,
  `Papers.arxiv_2105_08277.hosoyaIndex_staggeredRingGraph_eq_remark2_caterpillarBond`:
  Theorem 1 negative continued fraction and Binet closed form, together with the Remark (2)
  conversion to `D_{2n-1}` when `M > 2 r s`.
- `Papers.arxiv_2105_08277.hosoyaIndex_staggeredRingGraph_two_three_one_five`,
  `Papers.arxiv_2105_08277.benzeneGraph`,
  `Papers.arxiv_2105_08277.hosoyaIndex_benzeneGraph`,
  `Papers.arxiv_2105_08277.hosoyaIndex_benzeneGraph_binet`,
  `Papers.arxiv_2105_08277.staggeredRingSeq_oeis_A056236`,
  `Papers.arxiv_2105_08277.staggeredRingSeq_oeis_related`:
  explicit evaluations for `U_{2,3}^{(1,5)}`, benzene `C_6H_6 = U_{3,1}^{(2,1)}`, and OEIS
  sequences `A056236`, `A228569`, `A228842`, `A094433`, and `A074601`.

## Source correspondence

- Benzene Kekulé structure `C_6H_6 = U_{3,1}^{(2,1)}` (Section 2 lines 272–283, Section 3 lines
  353–361 of `main.tex`).
- Definition of `U_{n,m}^{(r,s)}` and illustrated example `U_{2,3}^{(1,5)}` (Section 3, lines
  303–316).
- Theorem 1 (``, lines 319–330) and Remarks (1)–(2) (lines 333–350).
- OEIS sequence specializations `U_{n,0}^{(1,2)}`, `U_{n,0}^{(1,3)}`, `U_{n,0}^{(1,4)}`,
  `U_{n,0}^{(2,3)}`, and `U_{n,0}^{(3,4)}` (Section 3, lines 362–366).
- Proof of Theorem 1 via `\eqref{eq:g-2subg}` and even-index recurrences for `f_{2n}` and `g_{2n}`
  (Section 3, lines 371–432).

## Formalization Notes

None for the results formalized in this module.
-/

public section

open Set
open scoped Graph Finset

namespace Papers.arxiv_2105_08277

/-! ### Staggered Circular Multigraph Carrier and Closing-Bond Decomposition -/

section StaggeredRing

private theorem cast_lucasRecSeq {R : Type*} [Ring R] (M rs : ℤ) (k : ℕ) :
    ((lucasRecSeq M rs k : ℤ) : R) = lucasRecSeq (M : R) (rs : R) k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | d
    · simp
    · simp
    · rw [lucasRecSeq_succ_succ, lucasRecSeq_succ_succ, Int.cast_sub, Int.cast_mul, Int.cast_mul,
        ih (d + 1) (by omega), ih d (by omega)]

/-- Vertex type of the staggered circular multigraph `U_{n,m}^{(r,s)}`: `2n` ring vertices
`Fin (2 * n)` together with `m` pendant leaf vertices attached to each ring vertex. -/
abbrev StaggeredRingVert (n m : ℕ) : Type :=
  Fin (2 * n) ⊕ (Fin (2 * n) × Fin m)

/-- Edge type of `U_{n,m}^{(r,s)}`: `m` pendant leaf edges at each ring vertex together with
alternating `r`-fold and `s`-fold parallel bond bundles along the `2n` ring steps. -/
abbrev StaggeredRingEdge (n m r s : ℕ) : Type :=
  (Fin (2 * n) × Fin m) ⊕ (Σ i : Fin (2 * n), Fin (if Even i.val then r else s))

/-- Endpoint map for `staggeredRingGraph n m r s`. -/
def staggeredRingEnds (n m r s : ℕ) :
    StaggeredRingEdge n m r s → Sym2 (StaggeredRingVert n m)
  | .inl (i, k) => s(.inl i, .inr (i, k))
  | .inr ⟨i, _⟩ => s(.inl i, .inl ⟨(i.val + 1) % (2 * n), Nat.mod_lt _ i.pos⟩)

/-- Endpoint pair of a pendant leaf edge `.inl (i, k)` in `staggeredRingEnds`. -/
@[simp]
theorem staggeredRingEnds_inl (n m r s : ℕ) (i : Fin (2 * n)) (k : Fin m) :
    staggeredRingEnds n m r s (.inl (i, k)) = s(.inl i, .inr (i, k)) := by
  rfl

/-- Endpoint pair of a cycle bond edge `.inr ⟨i, j⟩` in `staggeredRingEnds`. -/
@[simp]
theorem staggeredRingEnds_inr (n m r s : ℕ) (i : Fin (2 * n))
    (j : Fin (if Even i.val then r else s)) :
    staggeredRingEnds n m r s (.inr ⟨i, j⟩) =
      s(.inl i, .inl ⟨(i.val + 1) % (2 * n), Nat.mod_lt _ i.pos⟩) := by
  rfl

/-- Staggered non-uniform circular multigraph `U_{n,m}^{(r,s)}` on `2n` ring vertices, each
carrying `m` pendant branches, with alternating `r`-fold and `s`-fold ring bond bundles. -/
def staggeredRingGraph (n m r s : ℕ) :
    Graph (StaggeredRingVert n m) (StaggeredRingEdge n m r s) :=
  graphOfEnds (staggeredRingEnds n m r s)

/-- Unfolding characterization of `staggeredRingGraph`. -/
theorem staggeredRingGraph_def (n m r s : ℕ) :
    staggeredRingGraph n m r s = graphOfEnds (staggeredRingEnds n m r s) := by
  rfl

/-- Vertex set of `staggeredRingGraph n m r s`. -/
@[simp]
theorem vertexSet_staggeredRingGraph (n m r s : ℕ) :
    V(staggeredRingGraph n m r s) = Set.univ := by
  rfl

/-- Edge set of `staggeredRingGraph n m r s`. -/
@[simp]
theorem edgeSet_staggeredRingGraph (n m r s : ℕ) :
    E(staggeredRingGraph n m r s) = Set.univ := by
  rfl

/-- Link relation of `staggeredRingGraph n m r s` in terms of `staggeredRingEnds`. -/
@[simp]
theorem isLink_staggeredRingGraph (n m r s : ℕ)
    (e : StaggeredRingEdge n m r s) (x y : StaggeredRingVert n m) :
    (staggeredRingGraph n m r s).IsLink e x y ↔ staggeredRingEnds n m r s e = s(x, y) := by
  rfl

private def ringBondIsoStaggeredRing (n m r s : ℕ) :
    (ringBondGraph (2 * n) m (fun i ↦ if Even i then r else s)).Iso
      (staggeredRingGraph n m r s) := by
  rw [ringBondGraph_def, staggeredRingGraph_def]
  refine isoGraphOfEnds (Equiv.refl _) (Equiv.refl _) fun e ↦ ?_
  rcases e with ⟨i, k⟩ | ⟨i, j⟩ <;> simp

/-- Every staggered circular multigraph `U_{n,m}^{(r,s)}` is loopless. -/
instance instLooplessStaggeredRingGraph (n m r s : ℕ) :
    (staggeredRingGraph n m r s).Loopless := by
  rw [staggeredRingGraph_def]
  refine loopless_graphOfEnds_of_not_isDiag fun e ↦ ?_
  rcases n with _ | k
  · rcases e with ⟨i, _⟩ | ⟨i, _⟩ <;> exact Fin.elim0 i
  · rcases e with ⟨i, k'⟩ | ⟨i, _⟩
    · simp
    · simp only [staggeredRingEnds_inr, Sym2.mk_isDiag_iff, Sum.inl.injEq, Fin.ext_iff]
      have hi := i.isLt
      by_cases hlt : i.val + 1 < 2 * (k + 1)
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · rw [show i.val + 1 = 2 * (k + 1) by omega, Nat.mod_self]; omega

/-- For `n, r, s ≥ 1`, `staggeredRingGraph n m r s` is connected. -/
theorem connected_staggeredRingGraph {n r s : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) (hs : 1 ≤ s) (m : ℕ) :
    (staggeredRingGraph n m r s).Connected :=
  (ringBondIsoStaggeredRing n m r s).connected
    (connected_ringBondGraph (N := 2 * n) (by omega) m (fun i ↦ if Even i then r else s)
      (fun _ _ ↦ by split_ifs <;> assumption))

/-- Recurrence trace parameter `M = (m + 1)^2 + r + s` associated with `U_{n,m}^{(r,s)}`. -/
def staggeredRingParam (m r s : ℕ) : ℕ :=
  (m + 1) ^ 2 + r + s

/-- Unfolding characterization of `staggeredRingParam`. -/
@[simp]
theorem staggeredRingParam_apply (m r s : ℕ) :
    staggeredRingParam m r s = (m + 1) ^ 2 + r + s := by
  rfl

/-- The two-vertex caterpillar-bond multigraph `D_2(m + 1, m + 1; r + s)` has Hosoya index
`staggeredRingParam m r s = (m + 1)^2 + r + s`. -/
theorem hosoyaIndex_caterpillarBond_two_eq_staggeredRingParam (m r s : ℕ) :
    (caterpillarBondGraph (fun _ ↦ m + 1) (fun _ ↦ r + s) 2).hosoyaIndex =
      staggeredRingParam m r s := by
  rw [hosoyaIndex_caterpillarBondGraph _ _ (by omega) (fun _ _ ↦ by omega)]
  change continuantNum (fun _ ↦ m + 1) (fun _ ↦ r + s) 1 = staggeredRingParam m r s
  rw [continuantNum_one, staggeredRingParam_apply]
  ring

/-- For all `n ≥ 1` and `m, r, s : ℕ`, deleting the closing `s`-fold bond bundle decomposes
`Z(U_{n,m}^{(r,s)})` into the sum of
`Z(D_{2n}(m + 1, ..., m + 1; r, s, r, ..., r))` and
`s * Z(D_{2n-2}(m + 1, ..., m + 1; s, r, s, ..., s))`. -/
theorem hosoyaIndex_staggeredRingGraph_decomp {n : ℕ} (hn : 1 ≤ n) (m r s : ℕ) :
    (staggeredRingGraph n m r s).hosoyaIndex =
      (caterpillarBondGraph (fun _ ↦ m + 1) (fun k ↦ if Odd k then r else s) (2 * n)).hosoyaIndex +
        s * (caterpillarBondGraph (fun _ ↦ m + 1)
          (fun k ↦ if Odd k then s else r) (2 * n - 2)).hosoyaIndex := by
  have hdecomp := hosoyaIndex_ringBondGraph_decomp (N := 2 * n) (by omega) m
    (fun i ↦ if Even i then r else s)
  have hlast : ¬ Even (2 * n - 1) := Nat.not_even_iff_odd.mpr ⟨n - 1, by omega⟩
  have hiso₁ : (caterpillarBondGraph (fun _ ↦ m + 1)
      (fun k ↦ if Even (k - 1) then r else s) (2 * n)).Iso
      (caterpillarBondGraph (fun _ ↦ m + 1) (fun k ↦ if Odd k then r else s) (2 * n)) :=
    caterpillarBondGraphIsoOfEq (fun _ _ ↦ rfl) fun k hk _ ↦
      if_congr (by rw [Nat.even_iff, Nat.odd_iff]; omega) rfl rfl
  have hiso₂ : (caterpillarBondGraph (fun _ ↦ m + 1)
      (fun k ↦ if Even k then r else s) (2 * n - 2)).Iso
      (caterpillarBondGraph (fun _ ↦ m + 1) (fun k ↦ if Odd k then s else r) (2 * n - 2)) :=
    caterpillarBondGraphIsoOfEq (fun _ _ ↦ rfl) fun k _ _ ↦ by
      by_cases hk : Even k
      · simp [hk, Nat.not_odd_iff_even.mpr hk]
      · simp [hk, Nat.not_even_iff_odd.mp hk]
  rw [← (ringBondIsoStaggeredRing n m r s).hosoyaIndex_eq, hdecomp,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hlast), hiso₁.hosoyaIndex_eq, hiso₂.hosoyaIndex_eq]

/-! ### Auxiliary Subgraph Sequences and Three-Term Linear Recurrences -/

/-- First alternating caterpillar-bond auxiliary sequence `f_k`, defined by `f_0 = 1`,
`f_1 = m + 1`, and `f_{k+2} = (m + 1) f_{k+1} + (if Even (k + 2) then r else s) f_k`. -/
def staggeredSubgraphSeqF (m r s : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => m + 1
  | k + 2 =>
    (m + 1) * staggeredSubgraphSeqF m r s (k + 1) +
      (if Even (k + 2) then r else s) * staggeredSubgraphSeqF m r s k

/-- Initial value `f_0 = 1` of `staggeredSubgraphSeqF`. -/
@[simp]
theorem staggeredSubgraphSeqF_zero (m r s : ℕ) : staggeredSubgraphSeqF m r s 0 = 1 := by
  rfl

/-- Initial value `f_1 = m + 1` of `staggeredSubgraphSeqF`. -/
@[simp]
theorem staggeredSubgraphSeqF_one (m r s : ℕ) : staggeredSubgraphSeqF m r s 1 = m + 1 := by
  rfl

/-- Two-step recurrence step for `staggeredSubgraphSeqF`. -/
@[simp]
theorem staggeredSubgraphSeqF_succ_succ (m r s k : ℕ) :
    staggeredSubgraphSeqF m r s (k + 2) =
      (m + 1) * staggeredSubgraphSeqF m r s (k + 1) +
        (if Even (k + 2) then r else s) * staggeredSubgraphSeqF m r s k := by
  rfl

/-- For every `k : ℕ`, `staggeredSubgraphSeqF m r s k` equals the Hosoya index of the alternating
caterpillar-bond multigraph `D_k(m + 1, ..., m + 1; r, s, r, ...)`. -/
theorem staggeredSubgraphSeqF_eq_hosoyaIndex (m r s k : ℕ) :
    staggeredSubgraphSeqF m r s k =
      (caterpillarBondGraph (fun _ ↦ m + 1) (fun j ↦ if Odd j then r else s) k).hosoyaIndex := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | d
    · simp
    · rw [staggeredSubgraphSeqF_one, hosoyaIndex_caterpillarBondGraph_one _ _ (by omega)]
    · rw [staggeredSubgraphSeqF_succ_succ,
        hosoyaIndex_caterpillarBondGraph_step _ _ d (by omega),
        ← ih (d + 1) (by omega), ← ih d (by omega)]
      rw [if_congr (show Even (d + 2) ↔ Odd (d + 1) by rw [Nat.even_iff, Nat.odd_iff]; omega)
        rfl rfl]

/-- Even-index linear recurrence for `staggeredSubgraphSeqF`:
`f_{2(n+2)} = ((m + 1)^2 + r + s) f_{2(n+1)} - r s f_{2n}`. -/
theorem staggeredSubgraphSeqF_even_recurrence (m r s n : ℕ) :
    (staggeredSubgraphSeqF m r s (2 * (n + 2)) : ℤ) =
      (staggeredRingParam m r s : ℤ) * (staggeredSubgraphSeqF m r s (2 * (n + 1)) : ℤ) -
        (r : ℤ) * (s : ℤ) * (staggeredSubgraphSeqF m r s (2 * n) : ℤ) := by
  have hev4 : Even (2 * n + 4) := ⟨n + 2, by omega⟩
  have hodd3 : ¬ Even (2 * n + 3) := Nat.not_even_iff_odd.mpr ⟨n + 1, by omega⟩
  have hev2 : Even (2 * n + 2) := ⟨n + 1, by omega⟩
  have h4Z : (staggeredSubgraphSeqF m r s (2 * (n + 2)) : ℤ) =
      (m + 1 : ℤ) * staggeredSubgraphSeqF m r s (2 * n + 3) +
        (r : ℤ) * staggeredSubgraphSeqF m r s (2 * (n + 1)) := by
    have h := staggeredSubgraphSeqF_succ_succ m r s (2 * n + 2)
    rw [show 2 * n + 2 + 2 = 2 * n + 4 by omega,
      ite_eq_left_iff.mpr (fun hn ↦ absurd hev4 hn),
      show 2 * n + 4 = 2 * (n + 2) by omega,
      show 2 * n + 2 + 1 = 2 * n + 3 by omega,
      show 2 * n + 2 = 2 * (n + 1) by omega] at h
    exact_mod_cast h
  have h3Z : (staggeredSubgraphSeqF m r s (2 * n + 3) : ℤ) =
      (m + 1 : ℤ) * staggeredSubgraphSeqF m r s (2 * (n + 1)) +
        (s : ℤ) * staggeredSubgraphSeqF m r s (2 * n + 1) := by
    have h := staggeredSubgraphSeqF_succ_succ m r s (2 * n + 1)
    rw [show 2 * n + 1 + 2 = 2 * n + 3 by omega,
      ite_eq_right_iff.mpr (fun hn ↦ absurd hn hodd3),
      show 2 * n + 1 + 1 = 2 * (n + 1) by omega] at h
    exact_mod_cast h
  have h2Z : (staggeredSubgraphSeqF m r s (2 * (n + 1)) : ℤ) =
      (m + 1 : ℤ) * staggeredSubgraphSeqF m r s (2 * n + 1) +
        (r : ℤ) * staggeredSubgraphSeqF m r s (2 * n) := by
    have h := staggeredSubgraphSeqF_succ_succ m r s (2 * n)
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hev2 hn),
      show 2 * n + 2 = 2 * (n + 1) by omega] at h
    exact_mod_cast h
  simp only [staggeredRingParam_apply, Nat.cast_add, Nat.cast_pow]
  linear_combination h4Z + (m + 1 : ℤ) * h3Z - (s : ℤ) * h2Z

/-- Second alternating caterpillar-bond auxiliary rational sequence `g_k`, defined by
`g_0 = 1 / s`, `g_1 = 0`, and
`g_{k+2} = (m + 1) g_{k+1} + (if Even (k + 2) then s else r) g_k`. -/
def staggeredSubgraphSeqG (m r s : ℕ) : ℕ → ℚ
  | 0 => 1 / (s : ℚ)
  | 1 => 0
  | k + 2 =>
    (m + 1 : ℚ) * staggeredSubgraphSeqG m r s (k + 1) +
      (if Even (k + 2) then (s : ℚ) else (r : ℚ)) * staggeredSubgraphSeqG m r s k

/-- Initial value `g_0 = 1 / s` of `staggeredSubgraphSeqG`. -/
@[simp]
theorem staggeredSubgraphSeqG_zero (m r s : ℕ) :
    staggeredSubgraphSeqG m r s 0 = 1 / (s : ℚ) := by
  rfl

/-- Initial value `g_1 = 0` of `staggeredSubgraphSeqG`. -/
@[simp]
theorem staggeredSubgraphSeqG_one (m r s : ℕ) : staggeredSubgraphSeqG m r s 1 = 0 := by
  rfl

/-- Two-step recurrence step for `staggeredSubgraphSeqG`. -/
@[simp]
theorem staggeredSubgraphSeqG_succ_succ (m r s k : ℕ) :
    staggeredSubgraphSeqG m r s (k + 2) =
      (m + 1 : ℚ) * staggeredSubgraphSeqG m r s (k + 1) +
        (if Even (k + 2) then (s : ℚ) else (r : ℚ)) * staggeredSubgraphSeqG m r s k := by
  rfl

/-- When `1 ≤ s` and `2 ≤ k`, `staggeredSubgraphSeqG m r s k` equals the Hosoya index of the
alternating caterpillar-bond multigraph `D_{k-2}(m + 1, ..., m + 1; s, r, s, ...)`. -/
theorem staggeredSubgraphSeqG_eq_hosoyaIndex {s : ℕ} (hs : 1 ≤ s) (m r : ℕ) {k : ℕ}
    (hk : 2 ≤ k) :
    staggeredSubgraphSeqG m r s k =
      ((caterpillarBondGraph (fun _ ↦ m + 1)
        (fun j ↦ if Odd j then s else r) (k - 2)).hosoyaIndex : ℚ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  suffices h : ∀ d : ℕ, staggeredSubgraphSeqG m r s (2 + d) =
      (staggeredSubgraphSeqF m s r d : ℚ) by
    rw [h d, staggeredSubgraphSeqF_eq_hosoyaIndex, Nat.add_sub_cancel_left]
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rcases d with _ | _ | d'
    · have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp [show Even (2 : ℕ) from ⟨1, rfl⟩, hs0]
    · have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [show 2 + (0 + 1) = 1 + 2 from rfl, staggeredSubgraphSeqF_one,
        staggeredSubgraphSeqG_succ_succ, show (1 : ℕ) + 1 = 0 + 2 from rfl,
        staggeredSubgraphSeqG_succ_succ, staggeredSubgraphSeqG_one, staggeredSubgraphSeqG_zero]
      simp [show ¬ Even (3 : ℕ) by decide, show Even (2 : ℕ) from ⟨1, rfl⟩, hs0]
    · rw [show 2 + (d' + 1 + 1) = (2 + d') + 2 by omega, staggeredSubgraphSeqG_succ_succ,
        show 2 + d' + 1 = 2 + (d' + 1) by omega,
        ih (d' + 1) (by omega), ih d' (by omega),
        show d' + 1 + 1 = d' + 2 from rfl, staggeredSubgraphSeqF_succ_succ]
      push_cast
      rw [if_congr (show Even ((2 + d') + 2) ↔ Even (d' + 2) by
        rw [Nat.even_iff, Nat.even_iff]; omega) rfl rfl]

/-- Even-index linear recurrence for `staggeredSubgraphSeqG`:
`g_{2(n+2)} = ((m + 1)^2 + r + s) g_{2(n+1)} - r s g_{2n}` for all `n : ℕ`. -/
theorem staggeredSubgraphSeqG_even_recurrence (m r s n : ℕ) :
    staggeredSubgraphSeqG m r s (2 * (n + 2)) =
      (staggeredRingParam m r s : ℚ) * staggeredSubgraphSeqG m r s (2 * (n + 1)) -
        (r : ℚ) * (s : ℚ) * staggeredSubgraphSeqG m r s (2 * n) := by
  have hev4 : Even (2 * n + 4) := ⟨n + 2, by omega⟩
  have hodd3 : ¬ Even (2 * n + 3) := Nat.not_even_iff_odd.mpr ⟨n + 1, by omega⟩
  have hev2 : Even (2 * n + 2) := ⟨n + 1, by omega⟩
  have h4 : staggeredSubgraphSeqG m r s (2 * (n + 2)) =
      (m + 1 : ℚ) * staggeredSubgraphSeqG m r s (2 * n + 3) +
        (s : ℚ) * staggeredSubgraphSeqG m r s (2 * (n + 1)) := by
    have h := staggeredSubgraphSeqG_succ_succ m r s (2 * n + 2)
    rwa [show 2 * n + 2 + 2 = 2 * n + 4 by omega,
      ite_eq_left_iff.mpr (fun hn ↦ absurd hev4 hn),
      show 2 * n + 4 = 2 * (n + 2) by omega,
      show 2 * n + 2 + 1 = 2 * n + 3 by omega,
      show 2 * n + 2 = 2 * (n + 1) by omega] at h
  have h3 : staggeredSubgraphSeqG m r s (2 * n + 3) =
      (m + 1 : ℚ) * staggeredSubgraphSeqG m r s (2 * (n + 1)) +
        (r : ℚ) * staggeredSubgraphSeqG m r s (2 * n + 1) := by
    have h := staggeredSubgraphSeqG_succ_succ m r s (2 * n + 1)
    rwa [show 2 * n + 1 + 2 = 2 * n + 3 by omega,
      ite_eq_right_iff.mpr (fun hn ↦ absurd hn hodd3),
      show 2 * n + 1 + 1 = 2 * (n + 1) by omega] at h
  have h2 : staggeredSubgraphSeqG m r s (2 * (n + 1)) =
      (m + 1 : ℚ) * staggeredSubgraphSeqG m r s (2 * n + 1) +
        (s : ℚ) * staggeredSubgraphSeqG m r s (2 * n) := by
    have h := staggeredSubgraphSeqG_succ_succ m r s (2 * n)
    rwa [ite_eq_left_iff.mpr (fun hn ↦ absurd hev2 hn),
      show 2 * n + 2 = 2 * (n + 1) by omega] at h
  simp only [staggeredRingParam_apply, Nat.cast_add, Nat.cast_pow]
  linear_combination h4 + (m + 1 : ℚ) * h3 - (r : ℚ) * h2

/-- Over `ℚ`, for `n ≥ 1` and `s ≥ 1`, the Hosoya index of `U_{n,m}^{(r,s)}` decomposes as
`f_{2n} + s * g_{2n}`. -/
theorem hosoyaIndex_staggeredRingGraph_eq_f_add_s_mul_g {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s)
    (m r : ℕ) :
    ((staggeredRingGraph n m r s).hosoyaIndex : ℚ) =
      (staggeredSubgraphSeqF m r s (2 * n) : ℚ) +
        (s : ℚ) * staggeredSubgraphSeqG m r s (2 * n) := by
  rw [hosoyaIndex_staggeredRingGraph_decomp hn m r s,
    ← staggeredSubgraphSeqF_eq_hosoyaIndex m r s (2 * n),
    Nat.cast_add, Nat.cast_mul,
    staggeredSubgraphSeqG_eq_hosoyaIndex hs m r (by omega)]

/-- For all `n ≥ 1` and `m, r, s : ℕ`, the Hosoya index of `U_{n,m}^{(r,s)}` equals the three-term
linear recurrence `lucasRecSeq M (r * s) n` where `M = (m + 1)^2 + r + s`. -/
theorem hosoyaIndex_staggeredRingGraph_eq_lucasRecSeq {n : ℕ} (hn : 1 ≤ n) (m r s : ℕ) :
    ((staggeredRingGraph n m r s).hosoyaIndex : ℤ) =
      lucasRecSeq (staggeredRingParam m r s : ℤ) ((r * s : ℕ) : ℤ) n := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · rw [hosoyaIndex_staggeredRingGraph_decomp hn m r 0, zero_mul, add_zero,
      ← staggeredSubgraphSeqF_eq_hosoyaIndex m r 0 (2 * n)]
    suffices h0 : ∀ k : ℕ, (staggeredSubgraphSeqF m r 0 (2 * k) : ℤ) =
        if k = 0 then 1 else lucasRecSeq (staggeredRingParam m r 0 : ℤ) 0 k by
      simpa [show n ≠ 0 by omega] using h0 n
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | _ | d
      · rfl
      · change (staggeredSubgraphSeqF m r 0 2 : ℤ) = (staggeredRingParam m r 0 : ℤ)
        have hev2 : Even (2 : ℕ) := ⟨1, rfl⟩
        rw [show (2 : ℕ) = 0 + 2 from rfl, staggeredSubgraphSeqF_succ_succ,
          staggeredSubgraphSeqF_one, staggeredSubgraphSeqF_zero, staggeredRingParam_apply]
        simp only [show 0 + 2 = 2 from rfl, hev2, ↓reduceIte]
        push_cast; ring
      · rw [show d + 1 + 1 = d + 2 from rfl, staggeredSubgraphSeqF_even_recurrence m r 0 d,
          ih (d + 1) (by omega), ite_eq_right_iff.mpr (by omega), lucasRecSeq_succ_succ]
        simp
  · suffices hQ : ((staggeredRingGraph n m r s).hosoyaIndex : ℚ) =
        lucasRecSeq (staggeredRingParam m r s : ℚ) ((r * s : ℕ) : ℚ) n by
      have hZ := cast_lucasRecSeq (R := ℚ) (staggeredRingParam m r s : ℤ) ((r * s : ℕ) : ℤ) n
      simp only [Int.cast_natCast] at hZ
      exact_mod_cast hQ.trans hZ.symm
    rw [hosoyaIndex_staggeredRingGraph_eq_f_add_s_mul_g hn hs m r]
    suffices hu : ∀ k : ℕ,
        (staggeredSubgraphSeqF m r s (2 * k) : ℚ) +
            (s : ℚ) * staggeredSubgraphSeqG m r s (2 * k) =
          lucasRecSeq (staggeredRingParam m r s : ℚ) ((r * s : ℕ) : ℚ) k from hu n
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | _ | d
      · have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simp [hs0]; norm_num
      · have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hev2 : Even (2 : ℕ) := ⟨1, rfl⟩
        change (staggeredSubgraphSeqF m r s (0 + 2) : ℚ) +
          (s : ℚ) * staggeredSubgraphSeqG m r s (0 + 2) = (staggeredRingParam m r s : ℚ)
        rw [staggeredSubgraphSeqF_succ_succ, staggeredSubgraphSeqG_succ_succ,
          staggeredSubgraphSeqF_one, staggeredSubgraphSeqF_zero,
          staggeredSubgraphSeqG_one, staggeredSubgraphSeqG_zero, staggeredRingParam_apply]
        simp only [show 0 + 2 = 2 from rfl, hev2, ↓reduceIte]
        push_cast; field_simp [hs0]; ring
      · have hfQ : (staggeredSubgraphSeqF m r s (2 * (d + 2)) : ℚ) =
            (staggeredRingParam m r s : ℚ) * staggeredSubgraphSeqF m r s (2 * (d + 1)) -
              (r : ℚ) * (s : ℚ) * staggeredSubgraphSeqF m r s (2 * d) := by
          exact_mod_cast staggeredSubgraphSeqF_even_recurrence m r s d
        rw [show d + 1 + 1 = d + 2 from rfl, lucasRecSeq_succ_succ,
          ← ih (d + 1) (by omega), ← ih d (by omega),
          hfQ, staggeredSubgraphSeqG_even_recurrence m r s d]
        push_cast; ring

/-! ### Negative Continued Fraction, Binet Closed Form, Positive Conversion, and Examples -/

/-- Extended staggered-ring Hosoya sequence `u_n`, defined by `u_0 = 2` and
`u_n = Z(U_{n,m}^{(r,s)})` for `n ≥ 1`. -/
noncomputable def staggeredRingSeq (m r s n : ℕ) : ℕ :=
  if n = 0 then 2 else (staggeredRingGraph n m r s).hosoyaIndex

/-- Unfolding characterization of `staggeredRingSeq`. -/
theorem staggeredRingSeq_def (m r s n : ℕ) :
    staggeredRingSeq m r s n = if n = 0 then 2 else (staggeredRingGraph n m r s).hosoyaIndex := by
  rfl

/-- Initial term `u_0 = 2` of `staggeredRingSeq`. -/
@[simp]
theorem staggeredRingSeq_zero (m r s : ℕ) : staggeredRingSeq m r s 0 = 2 := by
  rfl

/-- For `n ≥ 1`, `staggeredRingSeq m r s n` agrees with
`(staggeredRingGraph n m r s).hosoyaIndex`. -/
@[simp]
theorem staggeredRingSeq_of_pos (m r s : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    staggeredRingSeq m r s n = (staggeredRingGraph n m r s).hosoyaIndex := by
  rw [staggeredRingSeq_def, ite_eq_right_iff.mpr (by omega)]

/-- Every term `staggeredRingSeq m r s n` is strictly positive. -/
theorem staggeredRingSeq_pos (m r s n : ℕ) : 0 < staggeredRingSeq m r s n := by
  rcases n with _ | k
  · rw [staggeredRingSeq_zero]
    omega
  · rw [staggeredRingSeq_of_pos m r s (by omega)]
    exact Graph.hosoyaIndex_pos _

/-- For every `n : ℕ`, `staggeredRingSeq m r s n` equals `lucasRecSeq M (r * s) n` in `ℤ`. -/
theorem staggeredRingSeq_eq_lucasRecSeq (m r s n : ℕ) :
    (staggeredRingSeq m r s n : ℤ) =
      lucasRecSeq (staggeredRingParam m r s : ℤ) ((r * s : ℕ) : ℤ) n := by
  rcases n with _ | k
  · simp
  · rw [staggeredRingSeq_of_pos m r s (by omega)]
    exact hosoyaIndex_staggeredRingGraph_eq_lucasRecSeq (by omega) m r s

/-- For `n ≥ 1`, unreduced evaluation of the `n`-step negative continued fraction
`M - rs / (M - ... - rs / (M - M / 2))` yields the numerator-denominator pair `(u_n, u_{n-1})`. -/
theorem evalNegCFConst_staggeredRingGraph {n : ℕ} (hn : 1 ≤ n) (m r s : ℕ) :
    evalNegCFConst (staggeredRingParam m r s : ℤ) ((r * s : ℕ) : ℤ) n =
      (((staggeredRingGraph n m r s).hosoyaIndex : ℤ),
       if n = 1 then 2 else ((staggeredRingGraph (n - 1) m r s).hosoyaIndex : ℤ)) := by
  rcases n with _ | k
  · omega
  · rw [evalNegCFConst_succ_eq_lucasRecSeq,
      ← hosoyaIndex_staggeredRingGraph_eq_lucasRecSeq (by omega) m r s]
    rcases k with _ | k'
    · simp
    · simp [hosoyaIndex_staggeredRingGraph_eq_lucasRecSeq (n := k' + 1) (by omega) m r s]

/-- For `n ≥ 1`, the ratio `u_n / u_{n-1}` (with `u_{n-1} > 0`) equals both the quotient of the
unreduced `n`-step negative continued fraction pair and the `n`-th convergent of the associated
`GenContFract ℝ`. -/
theorem hosoyaIndex_staggeredRingGraph_div_eq_negCF {n : ℕ} (hn : 1 ≤ n) (m r s : ℕ) :
    (0 : ℝ) < staggeredRingSeq m r s (n - 1) ∧
    (staggeredRingSeq m r s n : ℝ) / (staggeredRingSeq m r s (n - 1) : ℝ) =
      (evalNegCFConst (staggeredRingParam m r s : ℝ) ((r * s : ℕ) : ℝ) n).1 /
        (evalNegCFConst (staggeredRingParam m r s : ℝ) ((r * s : ℕ) : ℝ) n).2 ∧
    (staggeredRingSeq m r s n : ℝ) / (staggeredRingSeq m r s (n - 1) : ℝ) =
      (genContFractOfSeq
        (negCFConstDenSeq (staggeredRingParam m r s : ℝ) n)
        (fun k ↦ -negCFConstNumSeq (staggeredRingParam m r s : ℝ) ((r * s : ℕ) : ℝ) n k)).convs
        n := by
  have hpos : (0 : ℝ) < staggeredRingSeq m r s (n - 1) :=
    Nat.cast_pos.mpr (staggeredRingSeq_pos m r s (n - 1))
  have hcast : ∀ k : ℕ,
      (staggeredRingSeq m r s k : ℝ) =
        lucasRecSeq (staggeredRingParam m r s : ℝ) ((r * s : ℕ) : ℝ) k := fun k ↦ by
    have hZ : ((staggeredRingSeq m r s k : ℤ) : ℝ) = _ :=
      congrArg Int.cast (staggeredRingSeq_eq_lucasRecSeq m r s k)
    simpa [cast_lucasRecSeq] using hZ
  rcases n with _ | k
  · omega
  · have hpair : evalNegCFConst (staggeredRingParam m r s : ℝ) ((r * s : ℕ) : ℝ) (k + 1) =
        ((staggeredRingSeq m r s (k + 1) : ℝ), (staggeredRingSeq m r s k : ℝ)) := by
      rw [evalNegCFConst_succ_eq_lucasRecSeq, hcast (k + 1), hcast k]
    refine ⟨hpos, by rw [Nat.add_sub_cancel, hpair], ?_⟩
    rw [Nat.add_sub_cancel, genContFractOfSeq_convs_eq]
    have hgen : evalGenCFPair
        (negCFConstDenSeq (staggeredRingParam m r s : ℝ) (k + 1))
        (fun j ↦ -negCFConstNumSeq (staggeredRingParam m r s : ℝ)
          ((r * s : ℕ) : ℝ) (k + 1) j) (k + 1) =
        ((staggeredRingSeq m r s (k + 1) : ℝ), (staggeredRingSeq m r s k : ℝ)) := by
      rw [← evalNegCFPair_eq_evalGenCFPair_neg]
      exact hpair
    rw [evalGenCFPair_eq_continuant] at hgen
    rw [← (Prod.mk.inj hgen).1, ← (Prod.mk.inj hgen).2]

/-- Strict positivity of the characteristic discriminant `M^2 - 4 r s > 0` for
`M = (m + 1)^2 + r + s`. -/
theorem four_mul_lt_staggeredRingParam_sq (m r s : ℕ) :
    4 * (r : ℝ) * (s : ℝ) < (staggeredRingParam m r s : ℝ) ^ 2 := by
  simp only [staggeredRingParam_apply, Nat.cast_add, Nat.cast_pow, Nat.cast_one]
  have hm : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hsq : (0 : ℝ) ≤ ((r : ℝ) - s) ^ 2 := sq_nonneg ((r : ℝ) - s)
  nlinarith

/-- Nonnegativity bound `4 r s ≤ M^2` for `M = (m + 1)^2 + r + s`. -/
theorem four_mul_le_staggeredRingParam_sq (m r s : ℕ) :
    4 * (r : ℝ) * (s : ℝ) ≤ (staggeredRingParam m r s : ℝ) ^ 2 :=
  (four_mul_lt_staggeredRingParam_sq m r s).le

/-- Binet-type closed-form formula for the Hosoya index of `U_{n,m}^{(r,s)}`: for all `n ≥ 1` and
`m, r, s : ℕ`,
`Z(U_{n,m}^{(r,s)}) = ((M + √(M^2 - 4rs)) / 2)^n + ((M - √(M^2 - 4rs)) / 2)^n`
where `M = (m + 1)^2 + r + s`. -/
theorem hosoyaIndex_staggeredRingGraph_eq_binet {n : ℕ} (hn : 1 ≤ n) (m r s : ℕ) :
    ((staggeredRingGraph n m r s).hosoyaIndex : ℝ) =
      charRootPos (staggeredRingParam m r s : ℝ) (r : ℝ) (s : ℝ) ^ n +
        charRootNeg (staggeredRingParam m r s : ℝ) (r : ℝ) (s : ℝ) ^ n := by
  have hZ : (((staggeredRingGraph n m r s).hosoyaIndex : ℤ) : ℝ) = _ :=
    congrArg Int.cast (hosoyaIndex_staggeredRingGraph_eq_lucasRecSeq hn m r s)
  simp only [cast_lucasRecSeq, Int.cast_natCast, Nat.cast_mul, Int.cast_mul] at hZ
  rw [hZ, lucasRecSeq_eq_binet (four_mul_le_staggeredRingParam_sq m r s) n]

/-- Natural-number spine-weight sequence `(M - 1, 1, M - rs - 1, 1, ..., M - rs - 1, 1, M - 2rs)`
of the length-`(2n - 1)` positive caterpillar-bond multigraph associated with `U_{n,m}^{(r,s)}`. -/
def remark2GraphSpineSeq (m r s n k : ℕ) : ℕ :=
  let M := staggeredRingParam m r s
  if k = 0 then M - 1
  else if k = 2 * n - 2 then M - 2 * (r * s)
  else if Even k then M - r * s - 1
  else 1

/-- Natural-number bond-multiplicity sequence `(_, 1, rs, 1, rs, ..., rs, 1, 2rs)` of the
length-`(2n - 1)` positive caterpillar-bond multigraph associated with `U_{n,m}^{(r,s)}`. -/
def remark2GraphBondSeq (r s n k : ℕ) : ℕ :=
  if k = 2 * n - 2 then 2 * (r * s)
  else if Even k then r * s
  else 1

/-- Unfolding characterization of `remark2GraphSpineSeq`. -/
theorem remark2GraphSpineSeq_def (m r s n k : ℕ) :
    remark2GraphSpineSeq m r s n k =
      if k = 0 then staggeredRingParam m r s - 1
      else if k = 2 * n - 2 then staggeredRingParam m r s - 2 * (r * s)
      else if Even k then staggeredRingParam m r s - r * s - 1
      else 1 := by
  rfl

/-- Unfolding characterization of `remark2GraphBondSeq`. -/
theorem remark2GraphBondSeq_def (r s n k : ℕ) :
    remark2GraphBondSeq r s n k =
      if k = 2 * n - 2 then 2 * (r * s)
      else if Even k then r * s
      else 1 := by
  rfl

private theorem one_le_remark2GraphSpineSeq {m r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hM : 2 * (r * s) < staggeredRingParam m r s) (n k : ℕ) :
    1 ≤ remark2GraphSpineSeq m r s n k := by
  have hrs : 1 ≤ r * s := Nat.mul_le_mul hr hs
  rw [remark2GraphSpineSeq_def]
  split_ifs <;> omega

private theorem cast_remark2GraphSpineSeq {m r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hM : 2 * (r * s) < staggeredRingParam m r s) (n k : ℕ) :
    (remark2GraphSpineSeq m r s n k : ℤ) =
      remark2PosDenSeq (staggeredRingParam m r s : ℤ) ((r * s : ℕ) : ℤ) n k := by
  have hrs : 1 ≤ r * s := Nat.mul_le_mul hr hs
  rw [remark2GraphSpineSeq_def]
  change _ =
    if k = 0 then (staggeredRingParam m r s : ℤ) - 1
    else if k = 2 * n - 2 then (staggeredRingParam m r s : ℤ) - 2 * ((r * s : ℕ) : ℤ)
    else if Even k then (staggeredRingParam m r s : ℤ) - ((r * s : ℕ) : ℤ) - 1
    else 1
  split_ifs <;> omega

private theorem cast_remark2GraphBondSeq (r s n k : ℕ) :
    (remark2GraphBondSeq r s n k : ℤ) = remark2PosNumSeq ((r * s : ℕ) : ℤ) n k := by
  rw [remark2GraphBondSeq_def]
  change _ =
    if k = 2 * n - 2 then 2 * ((r * s : ℕ) : ℤ)
    else if Even k then ((r * s : ℕ) : ℤ)
    else 1
  split_ifs <;> push_cast <;> rfl

/-- When `1 ≤ r`, `1 ≤ s`, `2 * (r * s) < M`, and `2 ≤ n`, the length-`(2n - 1)` caterpillar-bond
multigraph defined by `remark2GraphSpineSeq` and `remark2GraphBondSeq` has Hosoya index
`Z(U_{n,m}^{(r,s)})`, and deleting its initial spine vertex yields `Z(U_{n-1,m}^{(r,s)})`. -/
theorem hosoyaIndex_staggeredRingGraph_eq_remark2_caterpillarBond
    {n m r s : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hM : 2 * (r * s) < staggeredRingParam m r s) :
    (caterpillarBondGraph (remark2GraphSpineSeq m r s n)
        (remark2GraphBondSeq r s n) (2 * n - 1)).hosoyaIndex =
      (staggeredRingGraph n m r s).hosoyaIndex ∧
    ((caterpillarBondGraph (remark2GraphSpineSeq m r s n)
        (remark2GraphBondSeq r s n) (2 * n - 1)).deleteVerts
        {.inl ⟨0, by omega⟩}).hosoyaIndex =
      (staggeredRingGraph (n - 1) m r s).hosoyaIndex := by
  have hcastNum : ∀ j : ℕ,
      ((continuantNum (remark2GraphSpineSeq m r s n) (remark2GraphBondSeq r s n) j : ℕ) : ℤ) =
        continuantNum (remark2PosDenSeq (staggeredRingParam m r s : ℤ) ((r * s : ℕ) : ℤ) n)
          (remark2PosNumSeq ((r * s : ℕ) : ℤ) n) j := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      rcases j with _ | _ | d
      · exact cast_remark2GraphSpineSeq hr hs hM n 0
      · rw [continuantNum_one, continuantNum_one, Nat.cast_add, Nat.cast_mul,
          cast_remark2GraphSpineSeq hr hs hM n 0, cast_remark2GraphSpineSeq hr hs hM n 1,
          cast_remark2GraphBondSeq r s n 1]
      · rw [continuantNum_succ_succ, continuantNum_succ_succ, Nat.cast_add, Nat.cast_mul,
          Nat.cast_mul, cast_remark2GraphSpineSeq hr hs hM n (d + 2),
          cast_remark2GraphBondSeq r s n (d + 2), ih (d + 1) (by omega), ih d (by omega)]
  have hcastDen : ∀ j : ℕ,
      ((continuantDen (remark2GraphSpineSeq m r s n) (remark2GraphBondSeq r s n) j : ℕ) : ℤ) =
        continuantDen (remark2PosDenSeq (staggeredRingParam m r s : ℤ) ((r * s : ℕ) : ℤ) n)
          (remark2PosNumSeq ((r * s : ℕ) : ℤ) n) j := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      rcases j with _ | _ | d
      · rfl
      · exact cast_remark2GraphSpineSeq hr hs hM n 1
      · rw [continuantDen_succ_succ, continuantDen_succ_succ, Nat.cast_add, Nat.cast_mul,
          Nat.cast_mul, cast_remark2GraphSpineSeq hr hs hM n (d + 2),
          cast_remark2GraphBondSeq r s n (d + 2), ih (d + 1) (by omega), ih d (by omega)]
  have hsub : 2 * n - 1 - 1 = 2 * n - 2 := by omega
  constructor
  · rw [hosoyaIndex_caterpillarBondGraph _ _ (by omega)
      (fun k _ ↦ one_le_remark2GraphSpineSeq hr hs hM n k), hsub]
    exact Int.ofNat.inj <| (hcastNum (2 * n - 2)).trans <|
      (continuantNum_remark2_eq_lucasRecSeq _ _ hn).trans
        (hosoyaIndex_staggeredRingGraph_eq_lucasRecSeq (by omega) m r s).symm
  · rw [hosoyaIndex_deleteVerts_head_caterpillarBondGraph _ _ (by omega)
      (fun k _ ↦ one_le_remark2GraphSpineSeq hr hs hM n k), hsub]
    exact Int.ofNat.inj <| (hcastDen (2 * n - 2)).trans <|
      (continuantDen_remark2_eq_lucasRecSeq _ _ hn).trans
        (hosoyaIndex_staggeredRingGraph_eq_lucasRecSeq (by omega) m r s).symm

/-- Explicit Hosoya index evaluation `Z(U_{2,3}^{(1,5)}) = 474` for the staggered circular
multigraph on four ring vertices with three pendant branches per ring vertex and alternating bond
multiplicities `1` and `5`. -/
theorem hosoyaIndex_staggeredRingGraph_two_three_one_five :
    (staggeredRingGraph 2 3 1 5).hosoyaIndex = 474 := by
  have hZ : ((staggeredRingGraph 2 3 1 5).hosoyaIndex : ℤ) = 474 := by
    rw [hosoyaIndex_staggeredRingGraph_eq_lucasRecSeq (by omega)]
    rfl
  exact Int.ofNat.inj hZ

/-- Kekulé benzene multigraph `C_6H_6 = U_{3,1}^{(2,1)}` on six ring vertices, each carrying one
pendant hydrogen leaf, with alternating double and single carbon-carbon ring bonds. -/
def benzeneGraph : Graph (StaggeredRingVert 3 1) (StaggeredRingEdge 3 1 2 1) :=
  staggeredRingGraph 3 1 2 1

/-- Unfolding characterization of `benzeneGraph`. -/
theorem benzeneGraph_def : benzeneGraph = staggeredRingGraph 3 1 2 1 := by
  rfl

/-- Hosoya index evaluations `Z(U_{3,1}^{(2,1)}) = 301` for Kekulé benzene and
`Z(U_{2,1}^{(2,1)}) = 45`, together with the unreduced negative continued fraction evaluation
`7 - 2 / (7 - 2 / (7 - 7 / 2)) = (301, 45)`. -/
theorem hosoyaIndex_benzeneGraph :
    benzeneGraph.hosoyaIndex = 301 ∧
      (staggeredRingGraph 2 1 2 1).hosoyaIndex = 45 ∧
      evalNegCFConst (staggeredRingParam 1 2 1 : ℤ) ((2 * 1 : ℕ) : ℤ) 3 = (301, 45) := by
  have h3 : (benzeneGraph.hosoyaIndex : ℤ) = 301 := by
    rw [benzeneGraph_def, hosoyaIndex_staggeredRingGraph_eq_lucasRecSeq (by omega)]
    rfl
  have h2 : ((staggeredRingGraph 2 1 2 1).hosoyaIndex : ℤ) = 45 := by
    rw [hosoyaIndex_staggeredRingGraph_eq_lucasRecSeq (by omega)]
    rfl
  refine ⟨Int.ofNat.inj h3, Int.ofNat.inj h2, ?_⟩
  rw [evalNegCFConst_succ_eq_lucasRecSeq]
  rfl

/-- Binet closed-form evaluation `((7 + √41) / 2)^3 + ((7 - √41) / 2)^3 = 301` for Kekulé
benzene. -/
theorem hosoyaIndex_benzeneGraph_binet :
    (benzeneGraph.hosoyaIndex : ℝ) =
        ((7 + Real.sqrt 41) / 2) ^ 3 + ((7 - Real.sqrt 41) / 2) ^ 3 ∧
      ((7 + Real.sqrt 41) / 2) ^ 3 + ((7 - Real.sqrt 41) / 2) ^ 3 = 301 := by
  have h1 : charRootPos 7 2 1 = (7 + Real.sqrt 41) / 2 := by
    change (7 + Real.sqrt (7 ^ 2 - 4 * 2 * 1)) / 2 = _
    norm_num
  have h2 : charRootNeg 7 2 1 = (7 - Real.sqrt 41) / 2 := by
    change (7 - Real.sqrt (7 ^ 2 - 4 * 2 * 1)) / 2 = _
    norm_num
  have hM : (staggeredRingParam 1 2 1 : ℝ) = 7 := by simp
  rw [← h1, ← h2, benzeneGraph_def, hosoyaIndex_staggeredRingGraph_eq_binet (by omega), hM]
  exact ⟨by norm_num, lucasRecSeq_benzene_binet⟩

/-- Initial terms `u_0, ..., u_{10}` of `staggeredRingSeq 0 1 2` (`U_{n,0}^{(1,2)}`, OEIS
`A056236`). -/
theorem staggeredRingSeq_oeis_A056236 :
    (List.range 11).map (staggeredRingSeq 0 1 2) =
      [2, 4, 12, 40, 136, 464, 1584, 5408, 18464, 63040, 215232] := by
  have h : ∀ n : ℕ, staggeredRingSeq 0 1 2 n =
      (lucasRecSeq (4 : ℤ) 2 n).toNat := fun n ↦ by
    have hZ := staggeredRingSeq_eq_lucasRecSeq 0 1 2 n
    simp only [staggeredRingParam_apply] at hZ
    norm_num at hZ
    exact (Int.toNat_natCast (staggeredRingSeq 0 1 2 n)).symm.trans (congrArg Int.toNat hZ)
  rw [funext h]
  decide

/-- Initial terms `u_0, ..., u_5` of `staggeredRingSeq 0 r s` for `(r, s) ∈ {(1, 3), (1, 4),
(2, 3), (3, 4)}` (OEIS `A228569`, `A228842`, `A094433`, and `A074601`). -/
theorem staggeredRingSeq_oeis_related :
    (List.range 6).map (staggeredRingSeq 0 1 3) = [2, 5, 19, 80, 343, 1475] ∧
    (List.range 6).map (staggeredRingSeq 0 1 4) = [2, 6, 28, 144, 752, 3936] ∧
    (List.range 6).map (staggeredRingSeq 0 2 3) = [2, 6, 24, 108, 504, 2376] ∧
    (List.range 6).map (staggeredRingSeq 0 3 4) = [2, 8, 40, 224, 1312, 7808] := by
  have h (r s : ℕ) (n : ℕ) : staggeredRingSeq 0 r s n =
      (lucasRecSeq (((0 + 1) ^ 2 + r + s : ℕ) : ℤ) ((r * s : ℕ) : ℤ) n).toNat := by
    have hZ := staggeredRingSeq_eq_lucasRecSeq 0 r s n
    rw [staggeredRingParam_apply] at hZ
    exact (Int.toNat_natCast (staggeredRingSeq 0 r s n)).symm.trans (congrArg Int.toNat hZ)
  rw [funext (h 1 3), funext (h 1 4), funext (h 2 3), funext (h 3 4)]
  decide

end StaggeredRing

end Papers.arxiv_2105_08277
