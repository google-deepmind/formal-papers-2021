# Classification in Chains of Three-Dimensional Real Evolution Algebras (`arXiv:2107.02756`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of B. A. Narkuziyev and U. A. Rozikov, *Classification in chains of
three-dimensional real evolution algebras* (`arXiv:2107.02756`).

## Formalization Notes

The notes below record mathematical discrepancies observed in the compiled LaTeX source
`NR-FlowAlg.tex` of:

- **B. A. Narkuziyev, U. A. Rozikov**, *Classification in chains of three-dimensional real
  evolution algebras*, `arXiv:2107.02756` (2021).

---

### 1. Isomorphism between `E₂` and `E₃` (Section 1, lines 198–250)

#### Source statement (`NR-FlowAlg.tex`, Section 1, lines 198–250)

In Section 1 (citing Imomkulov [4]), the paper states that three-dimensional real evolution
algebras with $\dim(E^2) = 1$ are classified into twelve pairwise non-isomorphic algebras
$E_1, \dots, E_{12}$, where $E_2$ and $E_3$ have structure matrices

$$
E_2 : \begin{pmatrix} 1 & 1 & 0 \\ -1 & -1 & 0 \\ 1 & 1 & 0 \end{pmatrix},
\qquad
E_3 : \begin{pmatrix} 1 & 1 & 0 \\ -1 & -1 & 0 \\ -1 & -1 & 0 \end{pmatrix}.
$$

#### Note

$E_2$ and $E_3$ are in fact isomorphic as real (non-unital, commutative) evolution algebras.
Equivalently, up to isomorphism there are eleven (not twelve) three-dimensional real evolution
algebras with $\dim(E^2) = 1$: the six non-solvable classes $E_4, \dots, E_9$, the three
3-step nilpotent classes $E_{10}, E_{11}, E_{12}$, the degenerate 2-step solvable non-nilpotent
class $E_1$, and a single non-degenerate 2-step solvable class represented by $E_2 \cong E_3$.

Explicitly, if $\{e_1, e_2, e_3\}$ is the natural basis of $E_2$ and $\{f_1, f_2, f_3\}$ is the
natural basis of $E_3$, the invertible linear involution
$$
\varphi(x_1 e_1 + x_2 e_2 + x_3 e_3) = -x_2 f_1 - x_1 f_2 + x_3 f_3
$$
satisfies $\varphi(e_1 + e_2) = -(f_1 + f_2)$ and
- $\varphi(e_1)^2 = (-f_2)^2 = -(f_1 + f_2) = \varphi(e_1^2)$,
- $\varphi(e_2)^2 = (-f_1)^2 = +(f_1 + f_2) = \varphi(e_2^2)$,
- $\varphi(e_3)^2 = f_3^2 = -(f_1 + f_2) = \varphi(e_3^2)$,
- $\varphi(e_i)\varphi(e_j) = 0 = \varphi(e_i e_j)$ for $i \neq j$.

Conceptually, for any rank-one multiplication $x \cdot y = B(x,y)\,v$ with $B(v,v) = 0$, the
scaling $(B, v) \mapsto (-B, -v)$ preserves the algebra multiplication while negating the
signature of $B$ from $(2, 1)$ (for $E_2$) to $(1, 2)$ (for $E_3$).

#### Lean verification

The explicit non-unital $\mathbb{R}$-algebra isomorphism is constructed and verified in
`Papers/arxiv_2107_02756/Foundations.lean`:
- `Papers.arxiv_2107_02756.equivE2E3 : algE2 ≃ₙₐ[ℝ] algE3`
- `Papers.arxiv_2107_02756.nonempty_equiv_E2_E3 : Nonempty (algE2 ≃ₙₐ[ℝ] algE3)`

#### Impact on the main results

None of the individual classification theorems (Lemmas 1–3, Theorems 1–3, Remarks 1–2, or
Examples 1–3) are affected: whenever a theorem asserts that a chain algebra $E_i^{[s,t]}$ is
isomorphic to $E_2$ (respectively $E_3$), that isomorphism holds as stated (and simultaneously
implies isomorphism with $E_3$, respectively $E_2$). In particular, every algebra on the list
$E_1, \dots, E_{12}$ still occurs in Example 3 (`example3_contains_all_E1_to_E12`).

## Source & Attribution

- **Title**: Classification in chains of three-dimensional real evolution algebras
- **Authors**: B. A. Narkuziyev, U. A. Rozikov
- **Copyright**: Copyright © 2021 B. A. Narkuziyev and U. A. Rozikov (retained by the authors
  under the license below)
- **Source**: `arXiv:2107.02756v1` (<https://arxiv.org/abs/2107.02756>), formalized from
  `NR-FlowAlg.tex`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  <https://creativecommons.org/licenses/by/4.0/> (full legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source work is provided under CC BY 4.0 without warranties
  (see Section 5 of the CC BY 4.0 legal code at
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2107_02756/`,
  together with this `README.md`, constitute an
  AI-generated formalization adapted from the source preprint, translating its definitions,
  statements, and proofs into Lean 4. No endorsement by or affiliation with the original authors
  or copyright holders is implied.

## Mathematical Scope

Every theorem, lemma, remark, and concrete example in `NR-FlowAlg.tex` is formalized in Lean with
standard axioms (`propext`, `Classical.choice`, `Quot.sound`) using the canonical matrix-model
carrier `EvolutionAlgebra.OfMatrix` (from `PaperLib.Algebra.EvolutionAlgebra.Basic`) and
non-unital $\mathbb{R}$-algebra isomorphisms `≃ₙₐ[ℝ]`:

1. **Chains of evolution algebras (Definition 1 & Section 1)**:
   - Formalizes `IsChainOfEvolutionAlgebras` via the Chapman–Kolmogorov matrix equation
     $M^{[s,t]} = M^{[s,\tau]} M^{[\tau,t]}$ for $0 \le s < \tau < t$.
   - Defines the three-dimensional real evolution algebras $E_0, E_1, \dots, E_{12}$ and the three
     chains $E_1^{[s,t]}$, $E_2^{[s,t]}$, $E_3^{[s,t]}$, proving the Chapman–Kolmogorov identity
     for all three chains.
   - Constructs an explicit non-unital $\mathbb{R}$-algebra isomorphism `equivE2E3 : algE2 ≃ₙₐ[ℝ] algE3`
     documenting that $E_2 \cong E_3$ (see `## Formalization Notes`).
2. **Chain 1 (`E₁^{[s,t]}`, Section 2.1)**:
   - Lemma 1: complete classification of constant-row evolution algebras `matrixConstRow λ μ γ`
     with $\lambda + \mu + \gamma \neq 0$ into $E_4, \dots, E_9$, together with non-isomorphism
     theorems excluding $E_1, E_2, E_3, E_{10}, E_{11}, E_{12}$.
   - Theorem 1, Remark 1, and Example 1 (concrete time-domain partition for
     $g(s) = 4s - 16$, $f(s) = 4s^2 - 24s + 32$, $1/h(s) = s + 1$).
3. **Chain 2 (`E₂^{[s,t]}`, Section 2.2)**:
   - Lemma 2: classification of the two-parameter constant-row family
     `matrixConstRow (1 + a) (1 - b) (b - a)`.
   - Theorem 2, Remark 2, and Example 2 (concrete time-domain partition for
     $\varphi(s) = s^2 - 8s + 13$, $\psi(s) = s^2 - 5$, including the trivial regime $t \ge a$).
4. **Chain 3 (`E₃^{[s,t]}`, Section 2.3)**:
   - Lemma 3 (Parts I, II, and III): complete classification of the five-parameter rank-one
     family `matrixRankOne α β γ λ μ`.
   - Theorem 3 (items (a)–(s)): complete classification of $E_3^{[s,t]}$.
   - Example 3: verifies that the denominator $\eta(s) + \varphi_1(s)\vartheta(s) + \varphi_2(s)\kappa(s)$
     is strictly nonzero for all $s \ge 0$, proves the Chapman–Kolmogorov property, establishes all
     nine time-domain cases (Cases 1–9), and proves that all twelve algebras $E_1, \dots, E_{12}$
     appear in the chain (`example3_contains_all_E1_to_E12`).

## Section-to-Module Mapping

| Source section (`NR-FlowAlg.tex`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 1 (Definition 1, $E_1, \dots, E_{12}$, $E_1^{[s,t]}, E_2^{[s,t]}, E_3^{[s,t]}$) | `Papers/arxiv_2107_02756/Foundations.lean` | `IsChainOfEvolutionAlgebras`, `matrixE0`–`matrixE12`, `algE0`–`algE12`, `equivOfBasisChange`, `equivE2E3`, `matrixChain1`–`matrixChain3`, `isChainOfEvolutionAlgebras_matrixChain1`–`3` |
| Section 2.1 (Lemma 1, Theorem 1, Remark 1, Example 1) | `Papers/arxiv_2107_02756/Chain1.lean` | `matrixConstRow_equiv_E4`–`E9`, `matrixConstRow_classification`, `algChain1_equiv_E4`–`E9`, `algChain1_not_equiv_E1_E2_E3_E10_E11_E12`, `example1_classification` |
| Section 2.2 (Lemma 2, Theorem 2, Remark 2, Example 2) | `Papers/arxiv_2107_02756/Chain2.lean` | `matrixTwoParam_equiv_E4`–`E9`, `matrixTwoParam_classification`, `algChain2_equiv_E4`–`E9`, `algChain2_equiv_E0`, `algChain2_not_equiv_E1_E2_E3_E10_E11_E12`, `example2_classification` |
| Section 2.3 (Lemma 3, Theorem 3) | `Papers/arxiv_2107_02756/Chain3.lean` | `matrixRankOne_equiv_E1_partI`–`E12_partIII`, `algChain3_equiv_E1`–`E12_partIII` |
| Section 2.3 (Example 3, Cases 1–9) | `Papers/arxiv_2107_02756/Example3.lean` | `example3_denom_ne_zero`, `example3_isChain`, `example3_case1`–`example3_case9`, `example3_contains_all_E1_to_E12` |

## Building and Verification

```bash
lake build Papers.arxiv_2107_02756.Chain1 Papers.arxiv_2107_02756.Chain2 Papers.arxiv_2107_02756.Example3
lake exe runLinter --no-build Papers.arxiv_2107_02756.Foundations Papers.arxiv_2107_02756.Chain1 Papers.arxiv_2107_02756.Chain2 Papers.arxiv_2107_02756.Chain3 Papers.arxiv_2107_02756.Example3
lake exe axioms --module Papers.arxiv_2107_02756.Example3
```
