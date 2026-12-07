# Formalization of *Collatz mapping on $\mathbb{Z}/10\mathbb{Z}$* (`arXiv:2102.02650v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This document records minor notation and boundary discrepancies observed while formalizing `main.tex` (`arXiv:2102.02650v2`), together with the exact formulations adopted in Lean and compiling witness theorems under standard Lean axioms in `Papers/arxiv_2102_02650/`.

## Source & Attribution

- **Title**: *Collatz mapping on $\mathbb{Z}/10\mathbb{Z}$*
- **Author(s)**: Benyamin Khanzadeh Holasou
- **Copyright**: Copyright © 2021 Benyamin Khanzadeh Holasou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.02650 (`arXiv:2102.02650v2`); arXiv math.GM (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `NumberTheory.CollatzConjecture` (`PaperLib.NumberTheory.Diophantine.Collatz`), `GeneralizedCollatzConjecture`, and `NoNonTrivialCollatzCycles` (`Papers.arxiv_2102_02650.GeneralizedConjecture`) are stated as explicit `Prop` predicates rather than axioms.

## Mathematical Scope

This formalization covers all definitions, lemmas, remarks, the directed transition graph on $\mathbb{Z}/10\mathbb{Z}$ (including its TikZ diagram), and Conjecture 1 ("Generalized Collatz") from `main.tex` (`arXiv:2102.02650v2`), together with explicit boundary witnesses documented in `## Formalization Notes`.

- **Canonical carriers**: Built directly on `PNat.collatzStep : ℕ+ → ℕ+` and `NumberTheory.CollatzConjecture` (`PaperLib.NumberTheory.Diophantine.Collatz`), `ZMod 10` (`Mathlib.Data.ZMod.Basic`), and `Digraph (ZMod 10)` with `Digraph.outDegree` and `Digraph.arcCount` (`Mathlib.Combinatorics.Digraph.Basic` and `PaperLib.Combinatorics.Digraph.Basic`).

## Module Structure

| Module | Source section | Summary of formalized results |
|:--- |:--- |:--- |
| `Papers/arxiv_2102_02650.lean` | Root | Re-exports all four modules under `Papers.arxiv_2102_02650`. |
| `Papers/arxiv_2102_02650/ClosedLoops.lean` | §1, §2.1 | Positive-index equivalence `collatzConjecture_iff_exists_pos`, closed loops `IsClosedLoop` $(a_0, \dots, a_k)$, $m$-fold concatenation `repeatLoop` (`repeatLoop_one_apply`), the fundamental cycle $(1, 4, 2, 1)$ (`trivialCycle`), the absorbing map `collatzStar` ($\mathrm{Col}_*$), modulo-$6$ forward congruences, and exact preimage fibers `collatzStep_preimage_eq`. |
| `Papers/arxiv_2102_02650/ResidueClasses.lean` | §3 | Partition of $\mathbb{N}^+$ into positive residue classes `posResidueClass` $[k]^+$ modulo $10$, shift/zero-boundary identities and counterexample witnesses (`posResidueClass_natCast_eq_add_zero`, `notMem_add_zero_posResidueClass`, `zero_mem_ten_mul_and_notMem_posResidueClass_zero`, `posResidueClass_zero_eq_add_zero`), base-$10$ expansion formula (`mem_posResidueClass_iff_decimal`, Eq. ``), parity-class transition rules (Lemma ``), and properties `(P0)`–`(P9)` (Remark ``). |
| `Papers/arxiv_2102_02650/ModTenDigraph.lean` | §4 (``) | The directed transition graph `collatzModTenDigraph : Digraph (ZMod 10)`, exact classification of all $15$ arcs from the TikZ figure (`collatzModTenDigraph_adj_iff`, `arcCount_collatzModTenDigraph`), homomorphism `modTenDigraphHom` from the Collatz functional digraph on $\mathbb{N}^+$, and out-degree parity characterization (Lemma ``). |
| `Papers/arxiv_2102_02650/GeneralizedConjecture.lean` | §5 | Open conjecture `GeneralizedCollatzConjecture` (Conjecture 1), literal `(C2)` non-divergence equivalence `isBoundedCollatzOrbit_iff_not_tendsto_atTop`, unconditional pigeonhole convergence (`eventually_one_of_bounded_of_no_orbit_cycle`) with non-degenerate witness `nonTrivial_bounded_no_orbit_cycle_witness`, unconditional equivalences `generalizedCollatzConjecture_iff_noNonTrivialCycles` and `collatzConjecture_iff_generalizedCollatzConjecture_and_bounded`, conditional equivalence with `NumberTheory.CollatzConjecture` assuming bounded orbits, and compiling boundary witnesses/disproofs for `## Formalization Notes`. |

## 1. Closed-Loop Transition Index and Concatenation Underbrace (`main.tex:68`, Subsection 2.1)

- **Source statement**: A closed loop $a = (a_0, \dots, a_k)$ of positive integers is defined by $a_k = a_0$ and $a_i = \mathrm{Col}^i(a_{i-1})$ for $i \in \{1, \dots, k\}$. The $m$-fold loop $a^m$ ($m \ge 1$) is described in prose as concatenating $m - 1$ copies of $(a_1, \dots, a_k)$ to the right of $a$, while the displayed formula writes $a^m = (a_0, \underbrace{a_1, \dots, a_k}_{(m-1)\text{-copies}})$.
- **Note**:
  1. Iterating $\mathrm{Col}$ $i$ times from $a_{i-1}$ rather than once gives $a_i = \mathrm{Col}^{i(i+1)/2}(a_0)$ instead of $a_i = \mathrm{Col}^i(a_0) = \mathrm{Col}(a_{i-1})$. On the fundamental cycle $(1, 4, 2, 1)$ discussed immediately afterward (`main.tex:70`), $a_2 = 2$ whereas $\mathrm{Col}^2(a_1) = \mathrm{Col}^2(4) = 1 \ne 2$.
  2. Concatenating $m - 1$ copies of $(a_1, \dots, a_k)$ to the right of $a = (a_0, a_1, \dots, a_k)$ yields $m$ copies of $(a_1, \dots, a_k)$ after $a_0$ (total length $mk + 1$, recovering $a^1 = a$ at $m = 1$), rather than $m - 1$ copies.
- **Lean formalization & witness**: `IsClosedLoop` (`Papers/arxiv_2102_02650/ClosedLoops.lean`) uses the single-step recurrence $a_{i+1} = \mathrm{Col}(a_i)$, which yields $a_i = \mathrm{Col}^i(a_0)$ (`IsClosedLoop.iterate_eq`), $\mathrm{Col}^{mk}(a_0) = a_0$ (`IsClosedLoop.iterate_mul_eq`), and `isClosedLoop_trivialCycle`. The $m$-fold concatenation `repeatLoop` satisfies `isClosedLoop_repeatLoop` and `repeatLoop_one_apply` ($a^1 = a$). The index discrepancy is verified in `trivialCycle_two_ne_iterate_two` (`Papers/arxiv_2102_02650/GeneralizedConjecture.lean`).

## 2. Residue-Class Shift & Zero-Boundary Formula (`main.tex:92`, Section 3)

- **Source statement**: After defining $[0]^+ = \{10, 20, \dots\}$ and $[k]^+ = [k] \cap \mathbb{N}$ (`main.tex:86–91`), `main.tex:92` writes $[k]^+ = \{10t + k \mid t \ge 0\} = [0]^+ + \{k\}$.
- **Note**:
  1. For $k = 0$, the set $\{10t + 0 \mid t \ge 0\} = \{0, 10, 20, \dots\}$ contains $0 \notin \mathbb{N}^+$, whereas $[0]^+ = \{10, 20, \dots\}$ requires $t \ge 1$.
  2. For $1 \le k \le 9$, every element of $[0]^+ + \{k\} = \{10 + k, 20 + k, \dots\}$ is at least $10 + k > k$, so $k \in [k]^+ \setminus ([0]^+ + \{k\})$; the exact identity for $1 \le k \le 9$ is $[k]^+ = ([0]^+ + \{k\}) \cup \{k\}$, whereas $[k]^+ = [0]^+ + \{k\}$ holds only at $k = 0$.
- **Lean formalization & witness**: In `Papers/arxiv_2102_02650/ResidueClasses.lean`, `mem_posResidueClass_natCast_iff` states membership in `ℕ+`, `posResidueClass_natCast_eq_add_zero` proves $[k]^+ = ([0]^+ + \{k\}) \cup \{k\}$ for $1 \le k < 10$, `posResidueClass_zero_eq_add_zero` proves the $k = 0$ case, and the boundary counterexamples are verified in `zero_mem_ten_mul_and_notMem_posResidueClass_zero` and `notMem_add_zero_posResidueClass`.

## 3. Residue-Class Representative Shorthand (`main.tex:109, 114–119, 132`, Sections 3–4)

- **Source statement**: Remark `` (`main.tex:109`) writes $[k]^+ = k$ for $k \in \{0, \dots, 9\}$, Remark `` (`main.tex:114–119`) writes `(P0)`–`(P9)` as $\mathrm{Col}(k) \in [b_1]^+ \cup [b_2]^+$, and Section `` (`main.tex:132`) writes $E = \{(a, b) \mid \mathrm{Col}(a) \equiv b \pmod{10}\}$.
- **Note**: Pointwise evaluation at the single integer $k$ rather than across the residue class $[k]^+ = [k] \cap \mathbb{N}^+$ does not stay in $\mathbb{N}^+$ at $k = 0$ ($\mathrm{Col}(0) = 0 \notin [5]^+ \cup [0]^+$) and misses the second outgoing arc on even classes (for instance, $\mathrm{Col}(2) = 1 \in [1]^+$ and $1 \notin [6]^+$, whereas $12 \in [2]^+$ satisfies $\mathrm{Col}(12) = 6 \in [6]^+$, giving the arc $2 \to 6$ in the TikZ diagram of `main.tex:148–184`).
- **Lean formalization & witness**: Remark `` is formalized via set images `PNat.collatzStep '' posResidueClass k` (`collatzStep_image_zero` through `collatzStep_image_nine_subset` in `Papers/arxiv_2102_02650/ResidueClasses.lean`), and `collatzModTenDigraph` (`Papers/arxiv_2102_02650/ModTenDigraph.lean`) defines adjacency by $\exists x \in [a]^+,\; \mathrm{Col}(x) \in [b]^+$, matching all $15$ arcs of the TikZ figure and Lemma ``. The pointwise behavior at $2$ and $12$ is verified in `collatzStep_two_notMem_six`.

## 4. Trivial-Cycle Guard & Divergent-Orbit Hypothesis in Conjecture 1 (`main.tex:190–198`, Section 5)

- **Source statement**: Conjecture 1 ("Generalized Collatz", `main.tex:190–196`) states that for $m \in \mathbb{N}$, the sequence $\mathrm{Col}^n(m)$ ($n \ge 1$) reaches $1$ if and only if `(C1)` $\lim_{n\to\infty}\mathrm{Col}^n(m) \notin \{m\}$ and `(C2)` $\lim_{n\to\infty}\mathrm{Col}^n(m) \ne \infty$, and `main.tex:198` states that this conjecture is equivalent to the Collatz conjecture.
- **Note**:
  1. For $m \in \{1, 2, 4\}$, $\mathrm{Col}^n(m)$ reaches $1$ ($n \ge 1$), yet $\mathrm{Col}^3(m) = m$ and the tail cycles perpetually through $(1, 4, 2)$ rather than converging to a single limit in $\mathbb{N}^+$; even under the absorbing map $\mathrm{Col}_*$, $\mathrm{Col}_*^n(1) = 1$ violates `(C1)` at $m = 1$. Thus the unguarded literal biconditional fails unconditionally under both $\mathrm{Col}$ and $\mathrm{Col}_*$.
  2. For `(C2)`, non-divergence to infinity ($\neg \mathrm{Tendsto}(\mathrm{Col}^n(m), \mathrm{atTop}, \mathrm{atTop})$) is unconditionally equivalent to orbit boundedness (`IsBoundedCollatzOrbit m`, proved in `isBoundedCollatzOrbit_iff_not_tendsto_atTop`). Formalizing `(C1)` as non-revisiting outside the trivial cycle $\{1, 2, 4\}$ (`HasNoNonTrivialCycle m`, equivalently $\forall n \ge 1,\; \mathrm{Col}_*^n(m) \ne m$ for $m \notin \{1, 2, 4\}$), Conjecture 1 (`GeneralizedCollatzConjecture`) is unconditionally equivalent to the non-existence of non-trivial Collatz cycles (`NoNonTrivialCollatzCycles`, proved in `generalizedCollatzConjecture_iff_noNonTrivialCycles`), while `NumberTheory.CollatzConjecture` is unconditionally equivalent to `GeneralizedCollatzConjecture ∧ ∀ m : ℕ+, IsBoundedCollatzOrbit m` (`collatzConjecture_iff_generalizedCollatzConjecture_and_bounded`). If a divergent trajectory $m$ existed, both sides of Conjecture 1 would be false at $m$; thus Conjecture 1 implies `NumberTheory.CollatzConjecture` under the additional hypothesis that every orbit is bounded (`generalizedCollatzConjecture_iff_collatzConjecture_of_bounded`).
- **Lean formalization & witness**: `GeneralizedCollatzConjecture`, `isBoundedCollatzOrbit_iff_not_tendsto_atTop`, `generalizedCollatzConjecture_iff_noNonTrivialCycles`, `collatzConjecture_imp_generalizedCollatzConjecture`, `collatzConjecture_iff_generalizedCollatzConjecture_and_bounded`, `generalizedCollatzConjecture_iff_collatzConjecture_of_bounded`, the $\{1, 2, 4\}$ boundary witness `trivialCycle_revisits_self`, and the unguarded-Conjecture-1 disproofs `not_unguarded_generalizedCollatzConjecture` and `not_unguarded_collatzStar_generalizedCollatzConjecture` are formalized in `Papers/arxiv_2102_02650/GeneralizedConjecture.lean`.
