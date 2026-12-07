# Formalization of arXiv:2101.06667 — *$\mathfrak{X}$-elements in multiplicative lattices — A generalization of $J$-ideals, $n$-ideals and $r$-ideals in rings*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Root umbrella**: `Papers/arxiv_2101_06667.lean` (`Papers.arxiv_2101_06667`)
- **Metadata**: `Papers/arxiv_2101_06667/formalization.yaml` (`v0.4`)
- **Layer hygiene**: Strictly `Mathlib`-only (`0` `PaperLib.*` imports, `0` cross-paper imports, `0` unscoped global instances on upstream types)

## Source & Attribution

- **Title**: *$\mathfrak{X}$-elements in multiplicative lattices -- A generalization of $J$-ideals, $n$-ideals and $r$-ideals in rings*
- **Author(s)**: Sachin Sarode, Vinayak Joshi
- **Copyright**: Copyright © 2021 Sachin Sarode, Vinayak Joshi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.06667 (`arXiv:2101.06667v1`); arXiv math.AC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Definition 1.1 (``, `main.tex:L120-241`) | `MultiplicativeLattice.lean` | `IsSemiIdeal`, `IsLatticeIdeal`, `IsPrimeSemiIdeal`, `IsPrimeLatticeIdeal`, `IsMinimalPrimeSemiIdeal`, `IsMinimalPrimeLatticeIdeal`, `principalLatticeIdeal`, `IsMultiplicativeLattice`, `compactElements`, `IsOneCompact`, `IsCompactLattice`, `IsCLattice`, `IsPrimeElement`, `isPrimeElement_iff_compact`, `IsMinimalPrimeElement`, `latticeRadical`, `isCompactElement_le_latticeRadical_iff`, `IsRadicalElement`, `IsDomainLattice`, `IsPrimaryElement`, `IsMaximalElement`, `IsMaximalElement.isPrimeElement`, `jacobsonRadical`, `IsLocalLattice`, `IsMultiplicativelyClosed`, `IsMClosed`, `isPrimeElement_iff_isMClosed_compl_Iic`, `IsNilpotentElement`, `IsReducedLattice`, `zeroDivisors`, `nilpotentElements_subset_zeroDivisors`, `latticeColon`, `latticeAnnihilator`, `instIsMultiplicativeLatticeIdeal`, `instIsCLatticeIdeal`, `isPrime_ideal_iff_isPrimeElement` |
| Definition 2.1 (``, `main.tex:L256`) | `XElements.lean` | `IsXElement` |
| Example 2.2 (``, Fig. 1 ``, `main.tex:L260-282`) | `Examples.lean` | `Example22Lattice`, `example22X`, `not_isReducedLattice_example22Lattice`, `isMClosed_example22X`, `isXElement_example22X_of_ne_top` |
| Remark 2.3 (`main.tex:L288-291`) | `XElements.lean` | `not_isXElement_singleton_top` |
| Lemma 2.4 (``, `main.tex:L294-295`) | `XElements.lean` | `IsXElement.Iic_subset`, `isXElement_iff_isPrimeElement_of_Iic_eq` |
| Remark 2.5 (``, `main.tex:L307-309`) | `Examples.lean` | `zmod12X`, `not_isReducedLattice_ideal_zmod12`, `isMClosed_zmod12X`, `zmod12_mem_and_not_isXElement` |
| Lemma 2.6 (``, `main.tex:L312-314`) | `XElements.lean` | `IsXElement.mono` |
| Lemma 2.7 (``, `main.tex:L320-322`) | `XElements.lean` | `IsLocalLattice.isXElement_Iic_of_ne_top` |
| Lemma 2.8 (``, `main.tex:L329-331`) | `XElements.lean` | `isLocalLattice_of_forall_proper_isXElement_Iic`, `existsUnique_isMaximalElement_of_forall_proper_isXElement_Iic`, `isMeetIrreducible_of_forall_proper_isXElement_Iic` |
| Lemma 2.9 (``, `main.tex:L339`) | `XElements.lean` | `isXElement_iInf`, `isXElement_sInf` |
| Remark 2.10 (``, `main.tex:L345-346`) | `Examples.lean` | `zmod15X`, `isMClosed_zmod15X`, `zmod15_span_three_and_five_isXElement_and_sup_not_isXElement` |
| Lemma 2.11 (``, `main.tex:L348`) | `XElements.lean` | `isXElement_iff_forall_notMem_eq_latticeColon`, `isXElement_iff_forall_notMem_eq_latticeColon_general`, `IsXElement.isXElement_latticeColon_of_notMem` |
| Lemma 2.12 (``, `main.tex:L358-365`) | `XElements.lean` | `isXElement_tfae`, `IsXElement.isXElement_latticeColon_of_not_le` |
| Lemma 2.13 (``, `main.tex:L375`) | `XElements.lean` | `isPrimeElement_of_maximal_isXElement` |
| Lemma 2.14 (``, `main.tex:L384-387`) | `XElements.lean` | `isXElement_Iic_iff_forall_compact` |
| Lemma 2.15 (``, `main.tex:L394-398`) | `XElements.lean` | `isXElement_Iic_iff_eq_of_isPrimeElement` |
| Corollary 2.16 (``, `main.tex:L404-406`) | `XElements.lean`, `Counterexamples.lean` | `isXElement_Iic_iff_eq_of_isMaximalElement`, `corollary_2_16_counterexample_at_top`, `corollary_2_16_counterexample_ideal_int` |
| Theorem 2.17 (``, `main.tex:L418-427`) | `XElements.lean` | `exists_isXElement_Iic_sInf_primes_iff_isPrimeElement`, `isPrimeElement_sInf_primes_iff_ncard_minimalPrimeElements_eq_one`, `exists_isXElement_Iic_sInf_primes_iff_ncard_minimalPrimeElements_eq_one` |
| Lemma 2.18 (``, `main.tex:L444-446`) | `XElements.lean` | `latticeRadical_eq_sInf_isMinimalPrimeOver`, `latticeRadical_eq_sInf_isPrimeElement_ge` |
| Lemma 2.19 (``, `main.tex:L449-450`) | `XElements.lean` | `isXElement_Iic_sInf_primes_iff_isPrimaryElement_and_radical_eq` |
| Lemma 2.20 (``, `main.tex:L455-458`) | `XElements.lean` | `isXElement_Iic_jacobsonRadical_iff` |
| Lemma 2.21 (``, `main.tex:L463-465`) | `XElements.lean` | `IsXElement.eq_of_mul_eq_mul_of_notMem`, `IsXElement.mul_eq_left_of_notMem` |
| Definition 2.22 (``, `main.tex:L474-475`) | `XElements.lean` | `IsXMultiplicativelyClosed` |
| Remark 2.23 (``, `main.tex:L479-484`) | `Examples.lean` | `example22SetA`, `isXMultiplicativelyClosed_and_not_isMultiplicativelyClosed_example22SetA`, `isMultiplicativelyClosed_and_not_isXMultiplicativelyClosed_singleton_top_zmod12` |
| Lemma 2.24 (``, `main.tex:L487-488`) | `XElements.lean` | `IsXElement.isXMultiplicativelyClosed_compactElements_diff_Iic`, `isXElement_Iic_iff_isXMultiplicativelyClosed_compactElements_diff_Iic`, `isXElement_iff_isXMultiplicativelyClosed_of_isCompactLattice` |
| Theorem 2.25 (``, `main.tex:L504-508`) | `XElements.lean` | `exists_isXElement_Iic_maximal_disjoint` |
| Theorem 2.26 (``, `main.tex:L516-520`) | `XElements.lean` | `exists_isXElement_maximal_disjoint_of_isCompactLattice` |
| Definition 3.1 (``, `main.tex:L533-541`) | `Applications.lean` | `ringElemAnnihilator`, `zeroDivisorsSet`, `IsRIdeal`, `IsNIdeal`, `IsJIdeal` |
| Definition 3.2 (``, `main.tex:L545-553`) | `Applications.lean` | `IsRElement`, `IsNElement`, `IsJElement`, `isNElement_iff_isXElement_Iic_latticeRadical_bot`, `isJElement_iff_isXElement_Iic_jacobsonRadical` |
| Theorem 3.3 (``, `main.tex:L560-563`) | `Applications.lean` | `isRIdeal_iff_forall_ideal_mul_le` |
| Theorem 3.4 (``, `main.tex:L565-572`) | `Applications.lean` | `isNIdeal_tfae` |
| Theorem 3.5 (``, `main.tex:L574-582`) | `Applications.lean` | `isJIdeal_tfae` |
| Theorem 3.6 (``, `main.tex:L585`) | `Applications.lean` | `isRIdeal_iff_isRElement`, `IsRElement.isRIdeal` |
| Remark 3.7 & Question 3.8 (``, `main.tex:L596-604`) | `Applications.lean` | `IsStrongAnnihilatorRing`, `IsPropertyARing`, `isRIdeal_iff_isRElement_of_isStrongAnnihilatorRing`, `isRIdeal_iff_isRElement_of_isPropertyARing`, `forall_isRIdeal_imp_isRElement_iff_isPropertyARing` |
| Theorem 3.9 (``, `main.tex:L606`) | `Applications.lean` | `isNIdeal_iff_isNElement` |
| Theorem 3.10 (``, `main.tex:L616`) | `Applications.lean` | `isJIdeal_iff_isJElement` |
| Proposition 3.11 (``, `main.tex:L642-644`) | `Applications.lean` | `IsNElement.isRElement`, `IsNElement.isJElement`, `IsNElement.isRElement_and_isJElement` |
| Proposition 3.12 (`main.tex:L648-650`) | `Applications.lean` | `IsNIdeal.isRIdeal`, `IsNIdeal.isJIdeal`, `IsNIdeal.isRIdeal_and_isJIdeal` |
| Proposition 3.13 (`main.tex:L657-666`) | `Applications.lean`, `Counterexamples.lean` | `isLocalRing_iff_forall_proper_isJIdeal`, `isLocalRing_iff_nontrivial_and_forall_proper_isJIdeal`, `proposition_3_13_counterexample_of_subsingleton`, `proposition_3_13_counterexample_zmod_one` |

## Module Breakdown

| Module | Role |
| :--- | :--- |
| `Papers/arxiv_2101_06667/MultiplicativeLattice.lean` | Section 1 (`Definition 1.1`): multiplicative lattices, $c$-lattices, radicals, residuation, and `Ideal R` instance |
| `Papers/arxiv_2101_06667/XElements.lean` | Section 2: general theory of $\mathfrak{X}$-elements and $\mathfrak{X}$-multiplicatively closed subsets |
| `Papers/arxiv_2101_06667/Examples.lean` | Section 2 concrete finite lattice (`Example22Lattice`) and `ZMod 12` / `ZMod 15` examples |
| `Papers/arxiv_2101_06667/Applications.lean` | Section 3: $r$-, $n$-, and $J$-elements, ring-ideal equivalences, Noetherian & Property-(A) theorems |
| `Papers/arxiv_2101_06667/Counterexamples.lean` | Boundary counterexamples for `Corollary 2.16` (`j = ⊤`) and `Proposition 3.13` (`1 = 0`) |
| `Papers/arxiv_2101_06667.lean` | Root umbrella re-exporting all package modules |

## Formalization Notes

### Corollary 2.16 (``, `main.tex:L404-406`): Properness Condition `j ≠ ⊤`

In `Lemma 2.14` (``), the authors explicitly assume that $j$ is a proper element of the $c$-lattice $L$ when setting $\mathfrak{X} = (j]$, and in `Lemma 2.15` (``) properness of $j$ follows from $j \le i < 1$. In `Corollary 2.16` (``), the hypothesis $j \ne 1$ (`j ≠ ⊤`) is omitted from the printed statement, even though the proof step *"By Lemma 2.4, we have $i \le j$. Thus by the maximality of $i$, we have $i = j$"* uses $j < 1$. When $j = \top$, $\mathfrak{X} = (\top] = L$ is $M$-closed and every maximal element $i$ is vacuously an $\mathfrak{X}$-element while $i \ne \top = j$. We formalize both the general and concrete `Ideal ℤ` boundary counterexamples (`corollary_2_16_counterexample_at_top` and `corollary_2_16_counterexample_ideal_int` in `Counterexamples.lean`) alongside the sharp repaired theorem `isXElement_Iic_iff_eq_of_isMaximalElement` (`hj : j ≠ ⊤`, in `XElements.lean`).

### Proposition 3.13 (`main.tex:L657-666`): Non-Triviality Condition `Nontrivial R`

In `Proposition 3.13` (`main.tex:L657-666`), the equivalence between (1) *"$R$ is a local ring"* (`IsLocalRing R`, requiring a unique maximal ideal and hence $1 \ne 0$) and (2) *"every proper ideal of $R$ is a $J$-ideal"* tacitly assumes $1 \ne 0$ (`[Nontrivial R]`): in the zero ring (`Subsingleton R`, e.g. `ZMod 1`), there are no proper ideals so (2) holds vacuously, whereas $J(\operatorname{Id}(R)) = \bigwedge \emptyset = \top$ violates the explicit precondition $m \in L \setminus \{1\}$ of `Lemma 2.8` (``) invoked in `(2) ⇒ (1)`. We formalize both the general `Subsingleton` and concrete `ZMod 1` boundary counterexamples (`proposition_3_13_counterexample_of_subsingleton` and `proposition_3_13_counterexample_zmod_one` in `Counterexamples.lean`) alongside the sharp `[Nontrivial R]` equivalence `isLocalRing_iff_forall_proper_isJIdeal` and the unconditional equivalence `isLocalRing_iff_nontrivial_and_forall_proper_isJIdeal` (in `Applications.lean`).

### Inline Prose Note in Definition 1.1 (`main.tex:L217-222`)

In `Definition 1.1` (`main.tex:L217-220`), a *multiplicatively closed* subset is defined as a non-empty subset of $L_*$ closed under multiplication, whereas an *$M$-closed* subset is a non-empty subset of $L$ closed under multiplication; hence every multiplicatively closed subset is $M$-closed (`IsMultiplicativelyClosed.isMClosed`), with equality on compact lattices (`isMultiplicativelyClosed_iff_isMClosed_of_isCompactLattice`), reversing the swapped prose sentence on line 222.
