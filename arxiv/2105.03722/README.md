# Partial Classification of Irreducible Modules for Loop-Witt Algebras (`arXiv:2105.03722v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Partial classification of irreducible modules for loop-Witt algebras*
- **Author(s)**: Priyanshu Chakraborty, S. Eswara Rao
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2105.03722 (`arXiv:2105.03722v1`); arXiv math.RT (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Formalization of all compiled definitions, lemmas, propositions, and main theorems of `arXiv:2105.03722v1` for all $n \ge 1$ (covering both the multivariate case $n \ge 2$ and the one-variable case $n = 1$ in Section 4). One statement discrepancy in Section 4 (`main.tex` Proposition 2.3(2), which writes "$V$ is an irreducible module for $\mathbb{C}$" instead of $\overline{V}^\alpha$) is repaired in `proposition_2_3_part2` with a compiling counterexample (`proposition_2_3_part2_counterexample`), as documented in [Formalization Notes](#formalization-notes).

## Mathematical Overview

Let $K$ be an algebraically closed field of characteristic zero, $A = K[t_1^{\pm 1}, \dots, t_n^{\pm 1}]$ (`AddMonoidAlgebra K (Fin n → ℤ)`), $\mathcal{W}_n = \mathrm{Der}_K(A)$ the multivariate Witt algebra, and $B$ a unital commutative associative $K$-algebra. The loop-Witt algebra is the current Lie algebra
$$\tau = (A \rtimes \mathcal{W}_n) \otimes_K B$$
with Cartan subalgebra $\mathcal{H} = H \otimes_K 1 = (K t^0 \oplus \mathfrak{h}) \otimes_K 1 \subseteq \tau$, where $H = K t^0 \oplus \mathfrak{h}$ and $\mathfrak{h} = \mathrm{span}_K \{D(e_i, 0) : 1 \le i \le n\}$.

Chakraborty and Eswara Rao classify all irreducible $\tau$-modules $V$ satisfying:
1. $V$ is a weight module with respect to $\mathcal{H}$ (`IsLoopWittWeightModule`) with finite-dimensional weight spaces, and
2. the induced action of $A \otimes_K B$ on $V$ is associative (`IsAssociativeLoopWittModule`) with $(1 \otimes 1) \cdot v = v$.

The classification proceeds by showing that $A \otimes_K B$ acts through a central character $\psi : B \toₐ[K] K$ (`centralChar`), constructing auxiliary operator subalgebras $D, D_1, T_B \subseteq \mathrm{End}_K(V)$ and $D_2 \subseteq \tau$ together with the universal enveloping algebra quotient $U(\tau)/L$, proving via finite-codimension annihilation of $\widetilde{D} = \mathrm{Der}_K(A) \otimes_K \ker \psi$ on $V/W$ that $D(u, 0) b$ acts as a scalar on $V_\alpha$ (Lemma 2.3), establishing the evaluation identity $(X \otimes b) \cdot v = \psi(b) (X \otimes 1) \cdot v$ (Theorem 2.2), and reducing to the classification of irreducible weight modules over $A \rtimes \mathcal{W}_n$ for both $n \ge 2$ and $n = 1$ (Theorem 2.3 and Section 4).

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations (`namespace Papers.arxiv_2105_03722`) |
| :--- | :--- | :--- |
| §2–§3 Preliminaries, Definition 3.1, $F^\alpha(\mu, \psi)$ | `Papers/arxiv_2105_03722/Defs.lean` | `LoopWitt`, `loopCartan`, `IsAssociativeLoopWittModule`, `IsLoopWittWeightModule`, `EvalLarssonTensorField`, `isLoopWittWeightModule`, `finiteDimensional_weightSpace`, `isIrreducible` |
| §3 Lattice weight decomposition | `Papers/arxiv_2105_03722/WeightDecomp.lean` | `baseWittLieHom`, `baseWitt_isAssociative`, `loopWittWeightSpaceEquiv`, `exists_alpha_isInternal_loopWittWeightSpace` |
| §3 Quotient $U(\tau)/L$ and separating representation | `Papers/arxiv_2105_03722/ULQuot.lean` | `ULQuot`, `ulι`, `ulQuotToEnd`, `TU`, `DU`, `T1U`, `D1U`, `wderTensorToEndLoopRing` |
| §3 Central character $\psi$, $T(u,r,b_1,b_2)$, $D$, Lemma 2.1 | `Papers/arxiv_2105_03722/CentralAndD.lean` | `centralChar`, `monomial_lie_eq_smul_one`, `centralChar_ker_isMaximal`, `TOp4`, `lie_TOp4`, `DSubalg`, `isIrreducible_weightSpace_DSubalg` |
| §3 $T_1(u,r,b_1,b_2)$, $D_1$, $I(u,r,b_1,b_2)$, $D_2$, Proposition 2.1(1),(2),(4) | `Papers/arxiv_2105_03722/Subalgebras.lean` | `T1Op`, `lie_T1Op`, `D1Subalg`, `isIrreducible_weightSpace_D1Subalg`, `IElem`, `lie_IElem`, `D2Subalg` |
| §3 Shift-augmentation quotient $V/W$, $D_2$-module | `Papers/arxiv_2105_03722/ShiftQuotient.lean` | `shiftAugSubmodule`, `mk_T1Op_eq_IElem_lie`, `shiftAugQuotEquivWeightSpace`, `isIrreducible_shiftAugQuotient_D2Subalg`, `D2ToEndWeightSpace` |
| §3 Universal $D_1 \le U(\tau)/L$, Proposition 2.1(3)–(6) | `Papers/arxiv_2105_03722/UniversalD1.lean` | `piD1ToD2`, `piD1ToD2_surjective`, `d1uToD1Subalg`, `isIrreducible_weightSpace_D1U`, `shiftAugQuotEquivD1U` |
| §3 Ideal $\widetilde{D}$, Claim, Lemma 2.3 | `Papers/arxiv_2105_03722/ScalarAction.lean` | `tildeDIdeal`, `derivedSeriesOfIdeal_tildeDIdeal_le`, `derMaxIdealPow_le_ker`, `exists_loopDeriv_zero_smul_weightSpace` |
| §4 $T' = \mathfrak{m} d$, Lemma 2.4, twisted tensor module | `Papers/arxiv_2105_03722/TwistedAugTensor.lean` | `oneVarAugElem`, `oneVarTPrime`, `lemma_2_4`, `TwistedAugTensor`, `TwistedAugTensor.wittDerivOne_lie_tmul` |
| §4 Proposition 2.2, Lemma 2.5, Proposition 2.3 ($n = 1$) | `Papers/arxiv_2105_03722/OneVariable.lean` | `proposition_2_2`, `lemma_2_5_part1`, `lemma_2_5_part2`, `proposition_2_3_part1`, `proposition_2_3_part2`, `proposition_2_3_part2_counterexample` |
| §3–§4 Theorem 2.1, $T_B$, Theorem 2.2, Theorem 2.3 | `Papers/arxiv_2105_03722/Classification.lean` | `theorem_2_1`, `TOp`, `TBSubalg`, `lie_TOp`, `theorem_2_2`, `theorem_2_3`, `theorem_2_3_one_variable` |
| Root re-export | `Papers/arxiv_2105_03722.lean` | Re-exports all paper modules |

## Reusable Library Foundations (`PaperLib/Algebra/Lie/Witt/`)

Paper-independent structural results used by the formalization are organized in `PaperLib/Algebra/Lie/Witt/`:

* `Reductive.lean`: solvable ideals in finite-dimensional irreducible representations of reductive Lie algebras act by scalars (Lemma 2.2).
* `LaurentDeriv.lean`: multivariate Laurent Witt algebra $\mathcal{W}_n = \mathrm{Der}_K(A)$, Cartan subalgebra $\mathfrak{h}$, and augmentation filtration $\mathfrak{m}^k \mathcal{W}_n$.
* `SemiDirect.lean`: semidirect product $A \rtimes \mathcal{W}_n$, Cartan subalgebra $H$, and weight-space shifts.
* `OneVariable.lean`: one-variable Witt subalgebra $T' = \mathfrak{m} d$, polynomial conjugation identity (Lemma 2.5), and $\mathfrak{m}^2 d \overline{V}^\alpha = 0$ (Proposition 2.3(1)).
* `TensorField.lean`: Larsson tensor field modules $F^\alpha(M)$ and irreducibility of $F^\alpha(L(\mu))$.
* `Classification.lean` & `WeightClassification.lean`: classification of irreducible weight modules over $A \rtimes \mathcal{W}_n$ for all $n \ge 1$ (Theorem 2.1 and Section 4 Propositions 2.2–2.3).

## Formalization Notes

### 1. Proposition 2.3(2) (`arXiv:2105.03722v1`, Section 4, ``, `main.tex:461`)

- **Literal statement in source**: Proposition 2.3(2) states:
  *"$V$ is an irreducible module for $\mathbb{C}$ and satisfy the actions given in Theorem \ref{t2.1}$"*.
- **Statement discrepancy**: Under the standing assumptions of Section 4 ($V$ an irreducible
  associative weight module over $K[t^{\pm 1}] \rtimes \mathrm{Der}_K(K[t^{\pm 1}])$ with
  finite-dimensional weight spaces), the module $V$ itself is infinite-dimensional over $K$
  (hence not a 1-dimensional irreducible $K$-module), and $\mathfrak{m}^2 \mathrm{Der}_K(K[t^{\pm 1}])$
  does not annihilate $V$. As shown in the paper's proof (`main.tex:467–468`), the 1-dimensional
  irreducible quotient over $\mathfrak{m} d / \mathfrak{m}^2 d \simeq K$ is the augmentation
  quotient $\overline{V}^\alpha$ (`AugQuotient K 1 V`), rather than $V$, and it is this scalar
  action on $\overline{V}^\alpha$ together with Proposition 2.2 (`TwistedAugTensor`) that yields
  the explicit formulas on $V \simeq F^\alpha(L(c))$ in Theorem 2.1.
- **Compiling counterexample**: [`proposition_2_3_part2_counterexample`](Papers/arxiv_2105_03722/OneVariable.lean) shows
  that $V = F^0(L(0))$ (`LarssonTensorField K 1 (TauCeti.glIrreducible 1 0) 0`) satisfies every
  standing hypothesis of Section 4 while satisfying `¬ FiniteDimensional K V`,
  `¬ ∃ (_ : LieRingModule K V) (_ : LieModule K K V), LieModule.IsIrreducible K K V`, and
  `∃ x ∈ augIdealDerivIdeal K 1 2 _, ∃ v : V, ⁅wittInr x, v⁆ ≠ 0`.
- **Formalized repair**: [`proposition_2_3_part2`](Papers/arxiv_2105_03722/OneVariable.lean) proves
  `Module.finrank K (AugQuotient K 1 V) = 1`, the induced $d_r$-action on
  $\overline{V}^\alpha \otimes K[t^{\pm 1}]$, and $V \simeq F^\alpha(L(c))$ as
  $(K[t^{\pm 1}] \rtimes \mathrm{Der}_K(K[t^{\pm 1}]))$-modules.
