/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import PaperLib.Topology.Cardinal.SetPiCharacter
public import Papers.arxiv_2109_07214.Negligible

/-!
# Mednikov's Negligibility Theorem via Set $\pi$-Character

This module proves Mednikov's Lemma 6 (`isCardNegligible_iff_le_setPiCharacter`) on the canonical
set $\pi$-character `TopologicalSpace.setPiCharacter` via
`TopologicalSpace.le_setPiCharacter_pi_iff`: for any closed nonempty subset $P$ of a product of
nonempty compact metric spaces and $\tau \ge \aleph_0$, $P$ is $\tau$-negligible if and only if
$\tau \le \pi\chi(P, X)$.

## Main declarations

- `Papers.arxiv_2109_07214.isCardNegligible_iff_le_setPiCharacter`

## Source correspondence

- Specification file: `main.tex` (`arXiv:2109.07214v2`), Section 2
  (set $\pi$-character $\pi\chi(F, X)$ and Lemma 2.2 proof citing Mednikov `\cite[Lemma 6]{me}`).

## Formalization Notes

None.
-/

public section

open TopologicalSpace Set Cardinal

namespace Papers.arxiv_2109_07214

universe u

/-- Mednikov's characterization of $\tau$-negligibility: for a closed nonempty subset $P$ of a
product $X = \prod_{a \in A} F_a$ of nonempty compact metric spaces and $\tau \ge \aleph_0$,
$P$ is $\tau$-negligible in $X$ if and only if $\tau \le \pi\chi(P, X)$. -/
theorem isCardNegligible_iff_le_setPiCharacter {A : Type u} {F : A → Type u}
    [∀ a, MetricSpace (F a)] [∀ a, CompactSpace (F a)] [∀ a, Nonempty (F a)]
    {P : Set (∀ a, F a)} (hP_closed : IsClosed P) (hP_ne : P.Nonempty)
    {tau : Cardinal.{u}} (htau : Cardinal.aleph0 ≤ tau) :
    IsCardNegligible tau P ↔ tau ≤ setPiCharacter P := by
  rw [isCardNegligible_iff_forall_sInter htau P, le_setPiCharacter_pi_iff hP_closed hP_ne htau]

end Papers.arxiv_2109_07214
