# A Class of Irreducible Modules for Loop-Virasoro Algebras (`arXiv:2112.13525`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Priyanshu Chakraborty and Punita Batra, *"A class of irreducible modules for loop-Virasoro algebras"*, establishing the construction, endomorphism ring, irreducibility criteria, and isomorphism classification of tensor product modules $V^\phi_{\alpha, \beta, \psi} = V(\phi) \otimes_{\mathbb{C}} V'_{\alpha, \beta, \psi}$ over the loop-Virasoro Lie algebra $\mathrm{Vir}_B = B \otimes_{\mathbb{C}} \mathrm{Vir}$.

## Formalization Notes

The notes below record statement discrepancies identified during the formalization of Priyanshu Chakraborty and Punita Batra, *"A class of irreducible modules for loop-Virasoro algebras"* (`main.tex`, `arXiv:2112.13525`), together with compiling Lean 4 counterexamples and sharp amended formulations.

### 1. Conjunction vs. Disjunction in Lemma 2.1(2)

- **Source location**: `main.tex`, Section 2(3), Lemma 2.1, item 2 (line 115):
  > "The $Vir$ module $V_{\alpha, \beta}$ is irreducible if and only if $\alpha \notin \mathbb Z$ and $\beta \notin \{0,1\}$."
- **Note**: By the Kac–Raina classification of intermediate series modules over the Virasoro algebra (cited as [1] in the paper), $V_{\alpha, \beta}$ is reducible if and only if $\alpha \in \mathbb{Z}$ **and** $\beta \in \{0, 1\}$ (specifically, $V_{m, 0} \simeq V_{0, 0}$ and $V_{m, 1} \simeq V_{0, 1}$ for $m \in \mathbb{Z}$). Negating both conditions yields the sharp irreducibility criterion: $V_{\alpha, \beta}$ is irreducible if and only if $\alpha \notin \mathbb{Z}$ **or** $\beta \notin \{0, 1\}$. Using "and" instead of "or" excludes all irreducible modules with $\alpha \in \mathbb{Z}$ and $\beta \notin \{0, 1\}$ as well as all irreducible modules with $\alpha \notin \mathbb{Z}$ and $\beta \in \{0, 1\}$.
- **Compiling counterexample**: [`Papers.arxiv_2112_13525.erratum_lemma_2_1_part_2_counterexample`](Papers/arxiv_2112_13525/IsomorphismClass.lean) proves that both $V_{0, 2}$ (where $\alpha = 0 \in \mathbb{Z}$) and $V_{1/2, 0}$ (where $\beta = 0 \in \{0, 1\}$) are irreducible modules over `LieAlgebra.Virasoro ℂ`.
- **Formalized statement**: [`Papers.arxiv_2112_13525.intermediate_isIrreducible_iff`](Papers/arxiv_2112_13525/TensorIntermediate.lean) proves
  $$\mathrm{IsIrreducible}_{\mathbb{C},\,\mathrm{Vir}}(V_{\alpha, \beta}) \iff (\forall m \in \mathbb{Z},\; \alpha \neq m) \lor (\beta \neq 0 \land \beta \neq 1).$$

### 2. Vanishing of Eq. (3.2) for $(\alpha, \beta) = (0, 0)$ Inside the Proof of Proposition 3.1

- **Source location**: `main.tex`, Section 3, proof of Proposition 3.1 (Eq. (3.2), lines 171–175):
  > $(\alpha+i+m+2n\beta)(\alpha+m+n\beta)(\alpha+n+m+n\beta) \neq (\alpha+m+2n\beta)(\alpha+i+m+n\beta)(\alpha+i+n+m+n\beta)$ for $1 \leq i \leq k$. "This is possible since equality of (3.1) and (3.2) gives only finitely many solutions for $n$."
- **Note**: Under the paper's standing assumptions ($0 \le \operatorname{Re}\alpha < 1$, $\beta \neq 1$) and Case III of Proposition 3.1 ($(\alpha, \beta) = (0, 0)$, $m \in \mathbb{Z} \setminus \{0\}$), taking $(\alpha, \beta) = (0, 0)$, $m = -1$, and $i = 1$ causes the factor $(\alpha + i + m + 2n\beta)$ on the left-hand side and $(\alpha + i + m + n\beta)$ on the right-hand side of Eq. (3.2) to vanish identically. Consequently, equality holds in Eq. (3.2) for **all** $n \in \mathbb{N}$ rather than finitely many $n$. Proposition 3.1 itself remains valid because when $(\alpha, \beta) = (0, 0)$ and $m + i = 0$, the basis vector $v_{m+i} = v_0$ is already zero in the irreducible quotient $V'_{0, 0} = V_{0, 0} / \mathbb{C} v_0$, so the corresponding tensor summand $x_{-i} \otimes v_{m+i}$ vanishes in $V^\phi_{0, 0, \psi}$ and Eq. (3.2) is only required for indices $1 \le i \le k$ with $v_{m+i} \neq 0$.
- **Compiling counterexample**: [`Papers.arxiv_2112_13525.erratum_eq_3_2_counterexample`](Papers/arxiv_2112_13525/IsomorphismClass.lean) proves that for $(\alpha, \beta) = (0, 0)$, $m = -1$, and $i = 1$, both sides of Eq. (3.2) are equal for every $n : \mathbb{N}$.
- **Formalized statement**: Proposition 3.1 ([`Papers.arxiv_2112_13525.endTensorIrreducibleModuleEquiv`](Papers/arxiv_2112_13525/Endomorphism.lean) and [`Papers.arxiv_2112_13525.endTensorIrreducibleModuleAlgEquiv`](Papers/arxiv_2112_13525/Endomorphism.lean)) holds unconditionally under $0 \le \operatorname{Re}\alpha < 1$ and $\beta \neq 1$ by restricting Eq. (3.2) to indices $1 \le i \le k$ for which $v_{m+i} \neq 0$ in $V'_{\alpha, \beta, \psi}$.

### 3. Weight-Space Dimensions in Section 2(5) and Remark 4.1

- **Source location**: `main.tex`, Section 2(5) (line 152) and Remark 4.1 (lines 350–352):
  > "Hence every weight spaces of $V^\phi_{\alpha, \beta, \psi}$ are infinite dimensional."
- **Note**: When $\phi \neq 0$, every $(\phi(d_0) + \alpha + n)$-weight space ($n \in \mathbb{Z}$) of $V^\phi_{\alpha, \beta, \psi}$ is indeed infinite-dimensional over $\mathbb{C}$. However, at $\phi = 0$, the irreducible highest-weight quotient $V(0)$ is $1$-dimensional (spanned by $v_0$), so every weight space of $V^0_{\alpha, \beta, \psi}$ is finite-dimensional of dimension at most $1$.
- **Compiling witness**: [`Papers.arxiv_2112_13525.finrank_irreducibleHighestWeight_zero`](Papers/arxiv_2112_13525/TensorIntermediate.lean) proves $\dim_{\mathbb{C}} V(0) = 1$, and [`Papers.arxiv_2112_13525.finite_weightSpace_tensorIrreducibleModule_zero`](Papers/arxiv_2112_13525/TensorIntermediate.lean) proves that every weight space of $V^0_{\alpha, \beta, \psi}$ is finite-dimensional of dimension $\le 1$.
- **Formalized statement**: [`Papers.arxiv_2112_13525.not_finite_weightSpace_tensorIrreducibleModule`](Papers/arxiv_2112_13525/TensorIntermediate.lean) proves unconditionally that for $\phi \neq 0$, every $(\phi(d_0) + \alpha + n)$-weight space of $V^\phi_{\alpha, \beta, \psi}$ is infinite-dimensional over $\mathbb{C}$.

## Source & Attribution

- **Title**: *A class of irreducible modules for loop-Virasoro algebras*
- **Author(s)**: Priyanshu Chakraborty, Punita Batra
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2112.13525 (`arXiv:2112.13525v1`); DOI: https://doi.org/10.1142/s0219498823501566; Journal of Algebra and Its Applications
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, theorems, corollaries, and counterexamples in `Papers/arxiv_2112_13525/` and the supporting Virasoro modules in `PaperLib/Algebra/Virasoro/` are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.

Three statement discrepancies in `main.tex` (`arXiv:2112.13525`)—the conjunction vs. disjunction in Lemma 2.1(2), the non-vanishing domain of Eq. (3.2) inside Proposition 3.1 when $(\alpha, \beta) = (0, 0)$, and the $\phi \neq 0$ qualification for infinite-dimensional weight spaces in Section 2(5) and Remark 4.1—are documented with compiling counterexamples and sharp statements in `## Formalization Notes`.

## Module Structure & Source Mapping

| Source Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Virasoro algebra & triangular decomposition (Sec. 2(2)) | `PaperLib/Algebra/Virasoro/Basic.lean` | `LieAlgebra.Virasoro`, `d`, `c`, `L`, `centralCoeff`, `negSubalgebra`, `zeroSubalgebra`, `posSubalgebra`, `borelSubalgebra`, `isCompl_negSubalgebra_borelSubalgebra` |
| Intermediate series $V_{\alpha, \beta}$ & Kac–Raina classification (Sec. 2(3), Lemma 2.1) | `PaperLib/Algebra/Virasoro/IntermediateSeries.lean` | `LieAlgebra.Virasoro.IntermediateSeries`, `IrreducibleIntermediate`, `shiftEquiv`, `isIrreducible_iff`, `zeroLine`, `codimOneSubmodule`, `zeroEquivOne` |
| Loop-Virasoro algebra $\mathrm{Vir}_B$ & weight modules (Sec. 2(3), Sec. 2(5) Def. 2.1) | [`LoopVirasoro.lean`](Papers/arxiv_2112_13525/LoopVirasoro.lean) | `LoopVirasoro`, `d`, `c`, `d₁`, `c₁`, `ofVirasoro`, `negSubalgebra`, `zeroSubalgebra`, `posSubalgebra`, `borelSubalgebra`, `weightSpace`, `IsWeightModule`, `IsHighestWeightModule`, `IsLowestWeightModule` |
| Verma module $M(\phi)$ & irreducible quotient $V(\phi)$ (Sec. 2(5)) | [`VermaModule.lean`](Papers/arxiv_2112_13525/VermaModule.lean) | `borelCharacter`, `VermaModule`, `vermaGenerator`, `universalEnvelopingEquivVermaModule`, `iSup_weightSpace_vermaModule`, `maximalSubmodule`, `isGreatest_maximalSubmodule`, `IrreducibleHighestWeight`, `highestWeightVec`, `isIrreducible_irreducibleHighestWeight` |
| Evaluation modules $V'_{\alpha, \beta, \psi}$ & tensor product $V^\phi_{\alpha, \beta, \psi}$ (Sec. 2(3)–(5), Lemma 2.1) | [`TensorIntermediate.lean`](Papers/arxiv_2112_13525/TensorIntermediate.lean) | `evalLieHom`, `intermediateShiftEquiv`, `intermediate_isIrreducible_iff`, `intermediate_zeroLine`, `intermediate_codimOneSubmodule`, `irreducibleIntermediateZeroEquivOne`, `LoopIntermediate`, `LoopIrreducibleIntermediate`, `loopV`, `isIrreducible_loopIrreducibleIntermediate`, `TensorIrreducibleModule`, `isWeightModule_tensorIrreducibleModule`, `weightSpace_tensorIrreducibleModule_eq_iSup`, `not_finite_weightSpace_tensorIrreducibleModule`, `finrank_irreducibleHighestWeight_zero`, `finite_weightSpace_tensorIrreducibleModule_zero`, `tensorShiftEquiv`, `tensorZeroEquivOne` |
| Generation & endomorphism ring (Sec. 3, Lemma 3.1, Prop. 3.1) | [`Endomorphism.lean`](Papers/arxiv_2112_13525/Endomorphism.lean) | `lieSpan_highestWeightVec_tmul_loopV_eq_top`, `lieSpan_highestWeightVec_tmul_loopV_all_eq_top`, `lieSpan_highestWeightVec_tmul_loopV_zero_zero_eq_top`, `endTensorIrreducibleModuleEquiv`, `endTensorIrreducibleModuleEquiv_comp`, `endTensorIrreducibleModuleAlgEquiv`, `indecomposable_tensorIrreducibleModule` |
| Irreducibility criteria (Sec. 3, Theorem 3.1, Cor. 3.1, Remark 3.1) | [`Irreducibility.lean`](Papers/arxiv_2112_13525/Irreducibility.lean) | `isIrreducible_tensorIrreducibleModule_iff`, `isIrreducible_tensorIrreducibleModule_of_eval_ne_zero`, `exists_nonunit_ker_eval_of_not_isLocalRing` |
| Isomorphism classification, non-vacuity & formalization notes (Sec. 4, Lemma 4.1, Theorem 4.1, Remark 4.1) | [`IsomorphismClass.lean`](Papers/arxiv_2112_13525/IsomorphismClass.lean) | `eval_eq_of_nonempty_lieModuleEquiv`, `nonempty_lieModuleEquiv_iff`, `not_nonempty_lieModuleEquiv_of_ne`, `exists_nonisomorphic_tensorIrreducibleModules`, `erratum_lemma_2_1_part_2_counterexample`, `erratum_eq_3_2_counterexample` |
