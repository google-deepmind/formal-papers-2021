# Algebras describing pseudocomplemented, relatively pseudocomplemented and sectionally pseudocomplemented posets (`arXiv:2103.12582v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Algebras describing pseudocomplemented, relatively pseudocomplemented and sectionally pseudocomplemented posets*
- **Author(s)**: Ivan Chajda, Helmut Länger
- **Copyright**: Copyright © 2021 Ivan Chajda, Helmut Länger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.12582 (`arXiv:2103.12582v1`, 2021-03-23); arXiv math.RA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, theorems, lemmas, examples (Figures 1–5 and the nine-element non-strong bounded sectionally pseudocomplemented poset), and Section 6–7 congruence/decomposition claims of Chajda and Länger (`arXiv:2103.12582v1`). All declarations in `Papers/arxiv_2103_12582/` are proved strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external megatheorem axioms. Three minor discrepancies discovered in the preprint—Figure 4 (`Fig4Poset`), the unrestricted Section 5 sectional adjointness converse, and the Section 6(iv) weak-regularity term choice—are rigorously documented with counterexamples and sharp repairs in [Formalization Notes](#formalization-notes).

Foundational poset/order-theoretic definitions and textbook lemmas used across multiple results live in `PaperLib/`:

- `PaperLib.Order.Lattice.CommDirectoid`: commutative meet- and join-directoids (`CommMeetDirectoid`, `CommJoinDirectoid`), induced posets, assigned directoids (`IsAssignedMeetDirectoid`, `IsAssignedJoinDirectoid`), and `Order.BowtiePoset`.
- `PaperLib.Order.Lattice.LambdaLattice`: Snášel $\lambda$-lattices (`LambdaLattice`), induced posets, and assigned $\lambda$-lattices (`IsAssignedLambdaLattice`).
- `PaperLib.Order.Heyting.PseudocomplementedPoset`: Larmerová–Rachůnek distributive posets (`IsDistribPoset`), pseudocomplemented posets/quadruples, Stone posets/quadruples, and the cone-equality characterization theorem.
- `PaperLib.Order.Heyting.SectionalPseudocomplement`: relatively, sectionally, and strongly sectionally pseudocomplemented posets/quadruples and closed-interval sectional adjointness.

## Paper Module Map (`Papers.arxiv_2103_12582`)

| Module | Paper Coverage | Key Declarations |
| :--- | :--- | :--- |
| [UniversalCriteria.lean](Papers/arxiv_2103_12582/UniversalCriteria.lean) | §6 universal criteria & §7 Fraser–Horn | `IsCongruencePermutable`, `IsArithmetical`, `IsWeaklyRegularAt`, `IsMaltsevTermOn`, `IsMajorityTermOn`, `IsWeakRegularityTermSeqOn`, `isFactorPair_ker_prod_of_equiv`, `exists_congruence_prod_eq_of_isCongruenceDistributive`, `congruenceProdOrderIso` |
| [ConeAlgebras.lean](Papers/arxiv_2103_12582/ConeAlgebras.lean) | §2 preliminaries (`lem1`), §3 (`th1`, Stone, `th6`), §4 (`th3`, `th4`) | `inducedPosetOrderIso_meet`, `inducedPosetOrderIso_join`, `inducedPosetOrderIso_lambda`, `lem1_lowerBounds_eq`, `lem1_upperBounds_eq`, `IsAssignedPseudocomplAlgebra`, `IsAssignedStoneAlgebra`, `isPseudocomplementedPoset_iff_cone_equalities`, `IsAssignedRelPseudocomplAlgebra`, `assignedRelPseudocomplAlgebra_identities` |
| [SectionalAlgebras.lean](Papers/arxiv_2103_12582/SectionalAlgebras.lean) | §5 (`th2`, `th5`, `equ1`, `equ2`, strongly SPC, adjointness repair) | `erratum2_sectImp_glb_counterexample_bool`, `sectImp_isGLB_iff_mem_Icc_of_le`, `IsAssignedSectPseudocomplAlgebra`, `IsAssignedSectPseudocomplTopAlgebra`, `IsAssignedStronglySectPseudocomplAlgebra`, `assignedSectPseudocomplAlgebra_inf_sup_sectImp_eq`, `assignedSectPseudocomplTopAlgebra_identities`, `isStronglySectPseudocomplementedPoset_iff_assignedAlgebra` |
| [CongruenceTerms.lean](Papers/arxiv_2103_12582/CongruenceTerms.lean) | §6 signatures, terms & Theorem (i)–(v) | `stoneAlgLang`, `StoneAssignedAlg`, `relPcAlgLang`, `RelPcAssignedAlg`, `sectPcAlgLang`, `SectPcAssignedAlg`, `sectPcTopAlgLang`, `SectPcTopAssignedAlg`, `isCongruenceDistributive_stoneAssignedAlg`, `isCongruencePermutable_and_weaklyRegular_relPcAssignedAlg`, `isCongruenceDistributive_sectPcAssignedAlg`, `isCongruenceDistributive_and_weaklyRegular_sectPcTopAssignedAlg`, `isArithmetical_and_weaklyRegular_stronglySectPcTopAssignedAlg` |
| [FactorDecompositions.lean](Papers/arxiv_2103_12582/FactorDecompositions.lean) | §7 direct-product poset decomposition via factor congruences | `RelPcAssignedAlg.poset_prod_decomp_iff_exists_assigned_factor_congruences`, `SectPcAssignedAlg.poset_prod_decomp_iff_exists_assigned_factor_congruences`, `SectPcTopAssignedAlg.poset_prod_decomp_iff_exists_assigned_factor_congruences`, `SectPcTopAssignedAlg.strongly_poset_prod_decomp_iff_exists_assigned_factor_congruences` |
| [ExamplesOneToThree.lean](Papers/arxiv_2103_12582/ExamplesOneToThree.lean) | §3–§4 Figures 1–3 (`ex1`, Fig. 2, Fig. 3, §4 implication) | `Fig1Poset`, `not_isStonePoset_fig1Star`, `isRelPseudocomplementedPoset_fig1Imp`, `Fig2Poset`, `isStonePoset_fig2Star`, `Fig3Poset`, `isDistribPoset_fig3`, `isStonePoset_fig3Star` |
| [ExamplesFourToNonStrong.lean](Papers/arxiv_2103_12582/ExamplesFourToNonStrong.lean) | §5 Fig. 4 & repairs, Fig. 5, 9-element non-strong `[CLP21]` poset | `Fig4Poset`, `erratum1_not_exists_isSectPseudocomplementedPoset_fig4`, `AntichainTwo`, `ParallelChainsFour`, `Fig5Poset`, `isStronglySectPseudocomplementedPoset_fig5`, `NonStrongSpcPoset`, `not_isStronglySectPseudocomplementedPoset_nonStrongSpcPoset`, `erratum3_nonStrong_paper_cs_term_ne`, `erratum3_nonStrong_repaired_cs_term_eq` |
| [ProductDecompositions.lean](Papers/arxiv_2103_12582/ProductDecompositions.lean) | §7 Fraser–Horn product decomposition, non-uniqueness & §6/§7 benchmarks | `isMajorityTermOn_prod`, `exists_congruence_prod_eq_stoneAssignedAlg`, `exists_congruence_prod_eq_sectPcAssignedAlg`, `exists_congruence_prod_eq_sectPcTopAssignedAlg`, `exists_distinct_congruences_relPc_fig1`, `isArithmetical_and_weaklyRegular_stronglySectPc_fig5`, `isCongruenceDistributive_and_weaklyRegular_sectPcTop_nonStrong`, `exists_nontrivial_factor_congruences_sectPcTop_bool_prod` |

## Summary of Main Results

1. **Cone & Directoid Algebra Equivalences (§2–§5)**: Every pseudocomplemented, Stone, relatively pseudocomplemented, sectionally pseudocomplemented (with or without `1`), and strongly sectionally pseudocomplemented poset is characterized iff-equivalently by identities and first-order implications over any assigned commutative meet-directoid or $\lambda$-lattice (`th1`, `th3`, `th2`), together with purely algebraic derivations of `imp x x = one`, `imp one x = x`, `inf x (imp (imp x y) y) = x` (`th4`), and `sectImp x x = one`, `sectImp one x = x` (`th5`), as well as the cone-equality characterization on bounded distributive posets (`th6`).
2. **Congruence Properties (§6)**: For assigned algebras on concrete first-order signatures, Stone poset algebras and general sectionally pseudocomplemented poset algebras admit Snášel's majority term and are congruence-distributive; relatively pseudocomplemented algebras admit a Maltsev term and two-step weak-regularity sequence at `1` (`congruence-permutable` + `1`-weakly-regular); unital sectionally pseudocomplemented algebras are congruence-distributive and `1`-weakly-regular (repaired via `t_i(x, y) = (x ⊔ y) ∘ y`); and strongly sectionally pseudocomplemented algebras are arithmetical and `1`-weakly-regular.
3. **Factor Decompositions & Concrete Examples (§7, Figs. 1–5)**: Nontrivial factor congruence pairs `(θ, φ)` (`θ ≠ ⊤`, `φ ≠ ⊤`, `θ ⊔ φ = ⊤`, `θ ⊓ φ = ⊥`, `θ.Permutes φ`) characterize nontrivial direct product decompositions `P ≃o Q₁ × Q₂` (`Nontrivial Q₁`, `Nontrivial Q₂`) in both directions; congruences on binary products of congruence-distributive assigned algebras factor uniquely (`Con(A₁) × Con(A₂) ≃o Con(A₁ × A₂)`); distinct assigned meet-directoids on `Fig1Poset` can induce distinct congruences (`exists_distinct_congruences_relPc_fig1`); and all finite poset examples (`Fig1Poset`, `Fig2Poset`, `Fig3Poset`, `Fig5Poset`, `NonStrongSpcPoset`, `AntichainTwo`, `ParallelChainsFour`) are explicitly constructed and verified.

## Formalization Notes

During formalization of Ivan Chajda and Helmut Länger, *Algebras describing pseudocomplemented, relatively pseudocomplemented and sectionally pseudocomplemented posets* (`arXiv:2103.12582v1`, 2021-03-23), three minor mathematical discrepancies were identified in the compiled LaTeX source (`main.tex`). All three are proved as formal counterexamples/disproofs under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and sharp repaired formulations covering all downstream results are verified in full.

---

### 1. Figure 4 Four-Element Crown Is Not Sectionally Pseudocomplemented (`main.tex:534-561`)

- **Source location**: Section 5, unlabelled Example (`main.tex:534-561`, `arXiv:2103.12582v1`), Figure 4.
- **Original claim**: Defining `x ∘ y := y` on the four-element crown `{a, b, c, d}` (`a, b < c, d`) yields a sectionally pseudocomplemented poset `(P, ≤, ∘)` without a top element.
- **Discrepancy**: For `x = y = a`, we have `U(a, a) = {a, c, d}`, so `L(U(a, a), c) = L({a, c, d}) ∩ L(c) = {a} = L(a)` and likewise `L(U(a, a), d) = {a} = L(a)`. Any sectional pseudocomplement `a ∘ a` would have to satisfy `c ≤ a ∘ a` and `d ≤ a ∘ a`. With `a ∘ a = a`, `c ≤ a` fails (contradicting the `x ∘ y := y` prescription); moreover, since `c` and `d` have no common upper bound in the crown, **no** binary operation `∘` makes Figure 4 sectionally pseudocomplemented.
- **Formal disproofs & non-vacuity** (in [ExamplesFourToNonStrong.lean](Papers/arxiv_2103_12582/ExamplesFourToNonStrong.lean), under standard Lean axioms):
  - `Papers.arxiv_2103_12582.erratum1_not_isSectPseudocomplementedPoset_fig4_snd`: disproves `IsSectPseudocomplementedPoset Fig4Poset (fun _ y ↦ y)` on the nontrivial crown `Fig4Poset`.
  - `Papers.arxiv_2103_12582.erratum1_not_exists_isSectPseudocomplementedPoset_fig4`: disproves `∃ sectImp, IsSectPseudocomplementedPoset Fig4Poset sectImp` altogether.
- **Sharp repairs & valid witnesses** (in [ExamplesFourToNonStrong.lean](Papers/arxiv_2103_12582/ExamplesFourToNonStrong.lean)):
  - The right-projection operation `x ∘ y := y` does make any discrete poset, such as the two-element antichain `AntichainTwo`, a non-unital sectionally pseudocomplemented non-lattice poset (`isSectPseudocomplementedPoset_antichainTwo`, `not_exists_isTop_antichainTwo`, `not_exists_isLUB_antichainTwo`).
  - For a non-discrete poset without a top element or lattice joins, two parallel two-element chains `ParallelChainsFour` (`a < c`, `b < d`) with `a ∘ a = c`, `b ∘ b = d`, and `x ∘ y = y` otherwise is sectionally pseudocomplemented (`isSectPseudocomplementedPoset_parallelChainsFour`, `not_exists_isTop_parallelChainsFour`, `not_exists_isLUB_parallelChainsFour_a_b`).

---

### 2. Missing Lower Bound `b ≤ c` in Section 5 Sectional Adjointness (`main.tex:630-633`)

- **Source location**: Section 5 remark (`main.tex:630-633`, `arXiv:2103.12582v1`).
- **Original claim**: For elements `a, b` of a sectionally pseudocomplemented poset with `b ≤ a`, "`a ∧ c = b` if and only if `c ≤ a ∘ b`".
- **Discrepancy**: In the two-element Boolean algebra `Bool` (viewed as a sectionally pseudocomplemented poset via `(· ⇨ ·)`), taking `a = b = true` and `c = false` satisfies `b ≤ a` and `c ≤ a ∘ b` (`false ≤ (true ⇨ true)`), yet `a ∧ c = false ≠ true = b` (`¬ IsGLB {true, false} true`). The equivalence holds only inside the upper cone `[b, ∞)` (i.e. requiring `b ≤ c`, which turns the relation into closed-interval membership `c ∈ [b, a ∘ b]`).
- **Formal disproof & non-vacuity** (in [SectionalAlgebras.lean](Papers/arxiv_2103_12582/SectionalAlgebras.lean), under standard Lean axioms):
  - `Papers.arxiv_2103_12582.erratum2_sectImp_glb_counterexample_bool`: proves jointly on `Bool` that `IsSectPseudocomplementedPoset Bool (· ⇨ ·)`, `true ≤ true`, `false ≤ (true ⇨ true)`, and `¬ IsGLB ({true, false} : Set Bool) true`.
- **Sharp repair** (in [SectionalAlgebras.lean](Papers/arxiv_2103_12582/SectionalAlgebras.lean)):
  - `Papers.arxiv_2103_12582.sectImp_isGLB_iff_mem_Icc_of_le`: under `b ≤ a`, proves `IsGLB {a, c} b ↔ b ≤ c ∧ c ≤ sectImp a b`, together with `Papers.arxiv_2103_12582.sectImp_isGLB_self_of_le` (`IsGLB {a, sectImp a b} b`).

---

### 3. Unadjusted Csákány Terms in Proof of Section 6(iv) (`main.tex:839`)

- **Source location**: Section 6, proof of Theorem part (iv) (`main.tex:839`, citing statement at `main.tex:798`, `arXiv:2103.12582v1`).
- **Original claim**: The proof of weak regularity in Theorem 6(iv) for a down-directed sectionally pseudocomplemented poset with `1` states: "This follows like in (i) and (ii) using Theorem~\ref{th5} instead of Theorem~\ref{th4}."
- **Discrepancy**: Theorem `\ref{th5}` proves `x ∘ x ≈ 1` and `1 ∘ x ≈ x`, which suffice for the diagonal and step equations of part (ii)'s Csákány sequence `t₀(x, y) = x ∘ y`, `t₁(x, y) = y ∘ x`, `s₀(u, v, x, y) = (u ∘ y) ⊓ x`, `s₁(u, v, x, y) = (v ∘ x) ⊓ y`. However, the endpoint equations `((x ∘ y) ∘ y) ⊓ x ≈ x` and `((y ∘ x) ∘ x) ⊓ y ≈ y` use Theorem `\ref{th4}(c)` (`x ≤ (x ∘ y) ∘ y`), which characterizes **strongly** sectionally pseudocomplemented posets (used in part (v)), and can fail in a bounded sectionally pseudocomplemented poset with `1` that is not strongly sectionally pseudocomplemented (as in `[CLP21]`, cited at `main.tex:620`).
- **Formal counterexample & non-vacuity** (in [ExamplesFourToNonStrong.lean](Papers/arxiv_2103_12582/ExamplesFourToNonStrong.lean), under standard Lean axioms):
  - On the bounded nine-element poset `NonStrongSpcPoset` satisfying both `IsSectPseudocomplementedPoset NonStrongSpcPoset nonStrongSectImp` (`isSectPseudocomplementedPoset_nonStrongSpcPoset`) and `IsAssignedLambdaLattice nonStrongSup nonStrongInf` (`isAssignedLambdaLattice_nonStrongSpcPoset`), `not_isStronglySectPseudocomplementedPoset_nonStrongSpcPoset` refutes the strong condition, and `erratum3_nonStrong_paper_cs_term_ne` proves `nonStrongInf (nonStrongSectImp (nonStrongSectImp .p4 .p1) .p1) .p4 ≠ .p4`.
- **Sharp repair** (in [CongruenceTerms.lean](Papers/arxiv_2103_12582/CongruenceTerms.lean) and [ProductDecompositions.lean](Papers/arxiv_2103_12582/ProductDecompositions.lean)):
  - Replacing `t₀(x, y) = x ∘ y`, `t₁(x, y) = y ∘ x` by the join-adjusted terms `t₀(x, y) = (x ⊔ y) ∘ y` and `t₁(x, y) = (y ⊔ x) ∘ x` (`sectPcTopRegWeakRegBinTerms`) preserves `t_i(x, x) = 1` via `x ⊔ x = x` and achieves `x ≤ x ⊔ y ≤ ((x ⊔ y) ∘ y) ∘ y` in **every** sectionally pseudocomplemented poset with `1` (`assignedSectPseudocomplAlgebra_inf_sup_sectImp_eq`, `isWeakRegularityTermSeqOn_sectPcTopAssignedAlg`). Thus the **statement** of Theorem 6(iv) holds in full generality (`isCongruenceDistributive_and_weaklyRegular_sectPcTopAssignedAlg`, instantiated on `NonStrongSpcPoset` in `isCongruenceDistributive_and_weaklyRegular_sectPcTop_nonStrong`, with term comparison `erratum3_nonStrong_repaired_cs_term_eq`).
