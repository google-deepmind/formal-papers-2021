# A New Menon-Type Identity Derived from Group Actions (`arXiv:2105.12241`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Marius Tărnăuceanu, *A new Menon-type identity derived
from group actions* (`arXiv:2105.12241`, `main.tex`).

## Source & Attribution

- **Title**: A new Menon-type identity derived from group actions
- **Author**: Marius Tărnăuceanu (Faculty of Mathematics, "Al.I. Cuza" University, Iași, Romania)
- **Copyright**: Copyright © 2021 Marius Tărnăuceanu (retained by the original author under the
  source license; no separate copyright macro is embedded in
  `main.tex`).
- **Source**: [https://arxiv.org/abs/2105.12241](https://arxiv.org/abs/2105.12241) (`arXiv:2105.12241v1`,
  arXiv publication date `2021-05-25`, manuscript date May 26, 2021; staged TeX at
  `main.tex`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0
  ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)),
  the source work is provided "as-is" and without warranties of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2105_12241.lean`,
  `Papers/arxiv_2105_12241/Action.lean`, `Papers/arxiv_2105_12241/MainTheorem.lean`) and this
  documentation (`README.md`) are an AI-generated formalization adapted from the source
  preprint, translating its definitions, lemmas, theorems, corollaries, and proofs into Lean 4.
- **Non-Endorsement Notice**: No endorsement by or affiliation with the original author or
  copyright holder is implied.

## Scope & Supporting Foundations

- **Scope**: Every theorem, lemma, corollary, and numbered identity in the compiled source
  `main.tex` (Menon's identity, Weighted Form of Burnside's Lemma
  eq. `(1)` and ordinary Burnside specialization, Theorem 1 eqs. `(2)`–`(3)`, Corollary 2 eq. `(4)`,
  the prime-divisor lower bound on $\psi(\mathbb{Z}_n)$, Corollary 3 eq. `(5)`, and the Section 2
  unit-power action proof) is formalized without `sorry` under standard Lean axioms.
- **Reusable mathematical foundations**: Built directly on Mathlib and TauCeti together with
  reusable modules in `PaperLib`:
  - `PaperLib.GroupTheory.GroupAction.WeightedBurnside` (orbit-invariant weight descent
    `MulAction.orbitWeight` and the Weighted Burnside Lemma over additive monoids, commutative
    $\mathbb{Q}$-algebras, and characteristic-zero fields),
  - `PaperLib.GroupTheory.ElementOrderSum.CyclicSubgroup` (subset element-order sums
    `Monoid.setElementOrderSum`, cyclic subgroups `Group.cyclicSubgroups`, counts
    `Group.cyclicSubgroupCount`, order sum `Group.cyclicSubgroupOrderSum`, and cyclic
    evaluations),
  - `PaperLib.GroupTheory.ElementOrderSum.Basic` (including
    `Nat.div_mul_sq_le_cyclicElementOrderSum` for $\psi(C_n) \ge \frac{q}{p + 1} n^2$),
  - `PaperLib.GroupTheory.Order.FrobeniusCount` (power-solution loci `Monoid.powSolSet`), and
  - `PaperLib.NumberTheory.ArithmeticFunction.Menon` (classical Menon's identity proved via
    Burnside's lemma on $(\mathbb{Z}/n\mathbb{Z})^\times \curvearrowright \mathbb{Z}/n\mathbb{Z}$).
- **Formalization notes**: `None.` (see `## Formalization Notes`).

## Module Structure & Source Correspondence

- **Umbrella**: [`Papers/arxiv_2105_12241.lean`](Papers/arxiv_2105_12241/)
  (`'Papers.arxiv_2105_12241'`, all paper declarations inside `namespace Papers.arxiv_2105_12241`,
  with the scoped action instance in `namespace Papers.arxiv_2105_12241.UnitsPowAction`).

| Module | Source section (`main.tex`) | Key Lean declarations |
|:--- |:--- |:--- |
| [`Action.lean`](Papers/arxiv_2105_12241/Action.lean) | Section 2 (`lines 113–125`) | `UnitsPowAction.instMulActionUnitsZModCard`, `unitsPow_smul_def`, `mem_orbit_unitsPow_iff_zpowers_eq`, `orderOf_unitsPow_smul`, `orbitQuotientEquivCyclicSubgroups`, `sum_orbitWeight_orderOf_eq_cyclicSubgroupOrderSum`, `fixedBy_unitsPow_eq_powSolSet_gcd`, `sum_fixedBy_orderOf_eq_setElementOrderSum_powSolSet_gcd` |
| [`MainTheorem.lean`](Papers/arxiv_2105_12241/MainTheorem.lean) | Section 1 (`lines 54–111`) and Section 2 (`lines 122–125`) | `menon_identity`, `menon_identity_Icc`, `weighted_burnside`, `burnside_of_weighted_burnside`, `theorem_one`, `theorem_one_Icc`, `theorem_one_divisor_sum`, `corollary_two`, `corollary_two_pos`, `corollary_two_Icc`, `minFac_div_maxPrimeFac_add_one_mul_sq_le_cyclicElementOrderSum`, `corollary_three`, `corollary_three_Icc`, `corollary_three_real`, `theorem_one_witness_perm_fin_three`, `corollary_two_three_witness_six` |

## Intended-Domain Non-Vacuity Witnesses

- **Non-abelian group witness (`theorem_one_witness_perm_fin_three`)**: On the non-abelian
  symmetric group $S_3 = \mathrm{Equiv.Perm}\ (\mathrm{Fin}\ 3)$ of order $6$ (where the
  power-solution locus $G_2$ of elements squaring to $1$ has size $4$ and is not a subgroup), both
  Theorem 1 identities evaluate to $20 = \varphi(6)\,\sigma(S_3) = 2 \cdot 10$.
- **Composite arithmetic witness (`corollary_two_three_witness_six`)**: At $n = 6$ (smallest prime
  divisor $q = 2$, largest prime divisor $p = 3$), Corollary 2 gives $24 = \varphi(6)\,\sigma_1(6) =
  2 \cdot 12$ and both inequalities in Corollary 3 are strict: $10 < 12 < 20$.

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2105_12241'
lake exe axioms --module 'Papers.arxiv_2105_12241'
```
