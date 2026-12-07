# Local Systems of Simple Locally Finite Associative Algebras

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Hasan M S Shlaka, *Local Systems of Simple Locally Finite Associative Algebras* (`arXiv:2101.02276v1`, 6 January 2021).

## Source & Attribution

- **Title**: *Local Systems of Simple Locally Finite Associative Algebras*
- **Author(s)**: Hasan M S Shlaka
- **Copyright**: Copyright © 2021 Hasan M S Shlaka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.02276 (`arXiv:2101.02276v1`, 6 January 2021); arXiv math.RA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Scope**: Formalizes all mathematical definitions, lemmas, propositions, theorems, and corollaries in Sections 3, 4, and 5 of `arXiv:2101.02276v1` for infinite-dimensional simple locally finite associative algebras over an algebraically closed field $F$, together with a concrete witness $M_\infty(\overline{\mathbb{Q}})$ (`FinMatrixInf (AlgebraicClosure ℚ)`, reusing `Matrix.FinSuppMatrix ℕ (AlgebraicClosure ℚ)`) confirming that the hypotheses and conclusions of all main theorems are jointly inhabited on a genuinely non-unital algebra.
- **Axioms**: All proofs are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on `Mathlib`, `TauCeti` (specifically the non-unital Jacobson radical and split Wedderburn–Artin block decomposition), `PaperLib.Algebra.Algebra.AlgebraIdeal.Basic`, and `PaperLib.LinearAlgebra.Matrix.FinSuppMatrix`.

## Formalization Notes

- **Proposition 3.4(2) (`isLocalSystem_idealClosure_subalgebra`)**: In the source paper, the statement of Proposition 3.4(2) omits explicit finite-dimensionality and non-zero hypotheses on the subalgebra $P$, although both are used in its proof (to apply Lemma 3.3 and to ensure $\bigcap_{\beta \in \Gamma_P} A_\beta^P \neq 0$) and are stated explicitly for the subspace $S$ in Proposition 3.5. The formalization makes both hypotheses explicit (`[FiniteDimensional F P]` and `P ≠ ⊥`), since for $P = 0$ every generated ideal $A_\beta^P$ is zero and the family does not form a local system of a non-zero algebra.
- **Definition 5.7 (`IsConicalLocalSystem`)**: Condition (3) of a conical local system in the source paper requires that the restriction of any natural $A_\alpha$-module to $A_1$ has a non-trivial composition factor. Over an algebraically closed field $F$, for a finite-dimensional perfect algebra $A_\alpha$, this is equivalent to requiring that no maximal two-sided algebra ideal $M$ of $A_\alpha$ contains $A_1$, which is the formulation used in `IsConicalLocalSystem`.
- **Section 2 scope**: The expository Example 2.4 (chains of matrix algebras for countable-dimensional locally simple algebras) is not separately formalized; `Examples.lean` formalizes the Section 2 motivating example $M_\infty(F)$ (Equation (2.1)) and instantiates the main results of Sections 3–5 on $M_\infty(\overline{\mathbb{Q}})$.

## Module Overview

- [`Papers/arxiv_2101_02276.lean`](Papers/arxiv_2101_02276/): Root module exporting the full formalization.
- [`Papers/arxiv_2101_02276/Defs.lean`](Papers/arxiv_2101_02276/Defs.lean): Two-sided algebra ideals (`Algebra.AlgebraIdeal` from `PaperLib.Algebra.Algebra.AlgebraIdeal.Basic`), ideal closures (`idealClosure`), subalgebra powers (`subalgPow`), perfect/nilpotent/residually nilpotent algebras (`IsPerfectAlgebra`, `IsNilpotentAlgebra`, `IsResiduallyNilpotentAlgebra`), locally finite algebras (`IsLocallyFinite`), local systems (`IsLocalSystem`, `IsPerfectLocalSystem`, `IsSimpleLocalSystem`), `1`-perfect algebras (`IsOnePerfectAlgebra`), the `1`-perfect radical (`onePerfectRadical`), algebra rank (`algebraRank`), and conical local systems (`IsConicalLocalSystem`).
- [`Papers/arxiv_2101_02276/LocalSystems.lean`](Papers/arxiv_2101_02276/LocalSystems.lean): Section 3 results on local systems, ideal closures, and residual non-nilpotency.
- [`Papers/arxiv_2101_02276/StructureLemmas.lean`](Papers/arxiv_2101_02276/StructureLemmas.lean): Power stabilization ($B^\infty = B^N$) and nilpotency of the non-unital Jacobson radical in finite-dimensional algebras.
- [`Papers/arxiv_2101_02276/WedderburnLift.lean`](Papers/arxiv_2101_02276/WedderburnLift.lean): Split Wedderburn–Artin decomposition of $B / \operatorname{rad} B$ over an algebraically closed field and orthogonal-modulo-radical idempotent lifting.
- [`Papers/arxiv_2101_02276/LeftIdealLevi.lean`](Papers/arxiv_2101_02276/LeftIdealLevi.lean): Unital and non-unital Wedderburn–Malcev left-ideal splitting theorem (`exists_subalgebra_isCompl_jacobson_of_leftIdeal`, `exists_nonUnitalSubalgebra_isCompl_jacobson_of_leftIdeal`, Theorem 4.4, citing Theorem 6 of Baranov–Mudrov–Shlaka).
- [`Papers/arxiv_2101_02276/MatrixLift.lean`](Papers/arxiv_2101_02276/MatrixLift.lean): Characterization of maximal two-sided ideals as simple matrix block kernels, algebra rank bounds, lifting simple matrix subalgebras $M_{d_i}(F)$, and avoiding maximal ideals via $B^\infty$.
- [`Papers/arxiv_2101_02276/PerfectSystems.lean`](Papers/arxiv_2101_02276/PerfectSystems.lean): Section 4 results on perfect local systems, maximal ideals with trivial intersection, and perfect local systems of arbitrarily large rank.
- [`Papers/arxiv_2101_02276/OnePerfectAlgebras.lean`](Papers/arxiv_2101_02276/OnePerfectAlgebras.lean): Section 5 properties of `1`-perfect ideals and the `1`-perfect radical.
- [`Papers/arxiv_2101_02276/OnePerfectConical.lean`](Papers/arxiv_2101_02276/OnePerfectConical.lean): Section 5 existence theorems for `1`-perfect local systems, conical local systems of arbitrarily large rank, and `1`-perfect conical local systems.
- [`Papers/arxiv_2101_02276/Examples.lean`](Papers/arxiv_2101_02276/Examples.lean): Realizes the finitary infinite matrix algebra $M_\infty(F)$ (`FinMatrixInf F`) via `Matrix.FinSuppMatrix ℕ F` (`PaperLib.LinearAlgebra.Matrix.FinSuppMatrix`) and gives concrete instantiations of Corollary 3.8, Theorem 4.1, Theorem 5.6, Theorem 5.8, and Theorem 5.9 on $M_\infty(\overline{\mathbb{Q}})$.

## Source Correspondence (`arXiv:2101.02276v1`)

| Source item | Lean 4 declaration (`Papers.arxiv_2101_02276`) | Module |
| :--- | :--- | :--- |
| Section 3, Lemma 3.1 | `isLocalSystem_iff_forall_finiteDimensional_le` | `LocalSystems.lean` |
| Section 3, Lemma 3.2 | `isLocalSystem_of_finite_iUnion` | `LocalSystems.lean` |
| Section 3, Lemma 3.3 | `isLocalSystem_restrict_le` | `LocalSystems.lean` |
| Section 3, Proposition 3.4(1) | `iInf_algebraIdeal_eq_bot_or_exists_le` | `LocalSystems.lean` |
| Section 3, Proposition 3.4(2) | `isLocalSystem_idealClosure_subalgebra` | `LocalSystems.lean` |
| Section 3, Proposition 3.5 | `isLocalSystem_idealClosure_submodule` | `LocalSystems.lean` |
| Section 3, Theorem 3.7 | `exists_not_isResiduallyNilpotent` | `LocalSystems.lean` |
| Section 3, Corollary 3.8 | `not_isLocallyResiduallyNilpotent` | `LocalSystems.lean` |
| Section 4, Theorem 4.1 | `isPerfectLocalSystem_perfectCore`, `exists_isPerfectLocalSystem` | `PerfectSystems.lean` |
| Section 4, Lemma 4.2(1) | `exists_le_inf_jacobson_eq_bot_of_isLocalSystem`, `exists_lt_inf_jacobson_eq_bot_of_isLocalSystem` | `PerfectSystems.lean` |
| Section 4, Lemma 4.2(2) | `exists_forall_le_inf_jacobson_eq_bot` | `PerfectSystems.lean` |
| Section 4, Theorem 4.3 | `exists_le_maximal_inf_eq_bot` | `PerfectSystems.lean` |
| Section 4, Theorem 4.4 (Theorem 6 of Baranov–Mudrov–Shlaka) | `exists_nonUnitalSubalgebra_isCompl_jacobson_of_leftIdeal`, `exists_subalgebra_isCompl_jacobson_of_leftIdeal` | `LeftIdealLevi.lean` |
| Section 4, Theorem 4.5 | `exists_isPerfectLocalSystem_rank_ge` | `PerfectSystems.lean` |
| Section 5, Lemma 5.2 (parts (i)–(ii)) | `isOnePerfectAlgebra_iSup`, `isOnePerfectAlgebra_sup`, `isOnePerfectAlgebra_comap_quotient` | `OnePerfectAlgebras.lean` |
| Section 5, Lemma 5.4 | `isAlgebraIdeal_of_isPerfect_ideal` | `OnePerfectAlgebras.lean` |
| Section 5, Proposition 5.5 (parts (1)–(4)) | `isPerfectAlgebra_onePerfectRadical`, `onePerfectRadical_onePerfectRadical`, `onePerfectRadical_quotient_eq_bot`, `eq_onePerfectRadical_of_maximal_codimOne_chain` | `OnePerfectAlgebras.lean` |
| Section 5, Theorem 5.6 | `exists_isOnePerfectLocalSystem` | `OnePerfectConical.lean` |
| Section 5, Definition 5.7 | `IsConicalLocalSystem` | `Defs.lean` |
| Section 5, Theorem 5.8 | `exists_isConicalLocalSystem_rank_ge` | `OnePerfectConical.lean` |
| Section 5, Theorem 5.9 | `exists_isOnePerfect_isConicalLocalSystem` | `OnePerfectConical.lean` |
