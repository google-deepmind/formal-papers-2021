# Homothetic Rota–Baxter Systems and $\mathrm{Dyck}^m$-Algebras

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tomasz Brzeziński, *Homothetic Rota-Baxter systems and Dyck$^m$-algebras*
(`arXiv:2112.00332v1`).

## Formalization Notes

The notes below record three minor typographical and boundary discrepancies encountered while
formalizing the compiled LaTeX source `main.tex` of Tomasz
Brzeziński, *Homothetic Rota-Baxter systems and Dyck$^m$-algebras* (`arXiv:2112.00332v1`). None of
these affect the main mathematical conclusions of the preprint; in each case we record the exact
source location in `arXiv:2112.00332v1`, a Lean 4 counterexample on concrete algebras over the
field $\mathbb{Q}$ satisfying all standing assumptions of the paper, and the amended statement
proved in the formalization.

---

### 1. Triple Direct-Sum Multiplication in the Nijenhuis Characterization

- **Source location**: Subsection 2.1 (`main.tex`, lines 118–139 of `arXiv:2112.00332v1`).
- **Printed text**: On the vector space $B = A \oplus A \oplus A$, the displayed multiplication is
  written as
  $$\begin{pmatrix} a \\ b \\ c \end{pmatrix} \begin{pmatrix} a' \\ b' \\ c' \end{pmatrix} = \begin{pmatrix} ab \\ a'b' \\ ac' + cb' \end{pmatrix},$$
  followed by the assertion that $(A, R, S)$ is a Rota–Baxter system if and only if the block
  operator $N(a, b, c) = (R(c), S(c), 0)^T$ is an associative Nijenhuis operator on $B$ (citing
  A. Das, `arXiv:2007.13652`).
- **Note**: In the first two coordinates, $(ab, a'b')$ transposes the middle entries $b$ and
  $a'$ relative to Das's semidirect-extension product $(aa', bb', ac' + cb')$. Under the literal
  formula `RotaBaxterSystem.literalTripleMul` on $B = \mathbb{Q}^3$ (for the associative
  $\mathbb{Q}$-algebra $A = \mathbb{Q}$), multiplication is neither left-distributive over addition
  nor associative, and the Rota–Baxter system $(\mathrm{id}_{\mathbb{Q}}, 0)$ fails the Nijenhuis
  identity Eq. (4) at $x = y = (0, 0, 1)^T$.
- **Counterexamples in Lean**:
  - `RotaBaxterSystem.literalTripleMul_not_distrib_rat`
  - `RotaBaxterSystem.literalTripleMul_not_assoc_rat`
  - `RotaBaxterSystem.literalTripleMul_not_nijenhuis_rat`
    (in `Papers/arxiv_2112_00332/RotaBaxterSystem.lean`)
- **Formalized statement**: Equipping `RotaBaxterSystem.NijenhuisTriple A` with Das's associative
  product $(a, b, c)(a', b', c') = (aa', bb', ac' + cb')$ makes $B$ an associative algebra, and
  `isRotaBaxterSystem_iff_isNijenhuisOp` proves unconditionally that $(A, R, S)$ is a Rota–Baxter
  system if and only if `RotaBaxterSystem.nijenhuisMatrixOp R S` is a Nijenhuis operator on $B$.

---

### 2. Positive Degree Requirement $m \ge 1$ in Theorem 1

- **Source location**: Section 3, Theorem 1 (`main.tex`, lines 244–254 and
  301–305 of `arXiv:2112.00332v1`; cf. Subsection 2.3, lines 213 and 230).
- **Printed text**: Subsection 2.3 introduces $\mathrm{Dyck}^m$-algebras for a natural number $m$
  and explicitly includes $m = 0$ ("Dyck$^m$-algebras generalize associative algebras (the $m = 0$
  case)", line 230). Theorem 1 then states: "Let $(A, R, S, \sigma)$ be a homothetic Rota–Baxter
  system and let $m$ be any natural number. Define $m + 1$ linear operations $\ast_i: A \otimes A
  \to A$, $i = 0, \ldots, m$ as follows: $a \ast_0 b = R(a)b$ for $i = 0$, $a \ast_i b =
  (-1)^{i+1} a\sigma b$ for $i = 1, \ldots, m - 1$, and $a \ast_m b = aS(b) -
  \frac{1 + (-1)^m}{2} a\sigma b$ for $i = m$. Then $(A, \{\ast_i\}_{i=0}^m)$ is a
  $\mathrm{Dyck}^m$-algebra."
- **Note**: In Theorem 1 (matching Theorem 20 and Proposition 21 of Martinez, Reyes, and
  Ronco, where $\mathrm{Dyck}^m$-algebras are indexed by integers $m \ge 1$, and as implicitly used
  in the even-$m$ proof step on line 303 where $1 \le m - 1$), the index $m$ must satisfy $m \ge 1$.
  At $m = 0$, the index $0$ belongs simultaneously to both the $i = 0$ clause $R(a)b$ and the
  $i = m$ clause $aS(b) - a\sigma b$; on the unital associative $\mathbb{Q}$-algebra
  $B = M_2(\mathbb{Q}) \times M_2(\mathbb{Q})$, a single homothetic Rota–Baxter system
  `HomotheticRotaBaxterSystem.matTwoProdZeroCounterexample` (with $\sigma = 1$) witnesses that the
  two boundary formulas disagree and that neither $(a, b) \mapsto R(a)b$ nor
  $(a, b) \mapsto aS(b) - a\sigma b$ is associative ($\mathrm{Dyck}^0$).
- **Counterexamples in Lean**:
  - `HomotheticRotaBaxterSystem.matTwoProdZeroCounterexample_zero_clauses_ne`
  - `HomotheticRotaBaxterSystem.matTwoProdZeroCounterexample_not_isDyckAlgebra_zero_fst`
  - `HomotheticRotaBaxterSystem.matTwoProdZeroCounterexample_not_isDyckAlgebra_zero_last`
    (in `Papers/arxiv_2112_00332/HomotheticRotaBaxter.lean`)
- **Formalized statement**: `HomotheticRotaBaxterSystem.isDyckAlgebra`,
  `IsHomotheticRotaBaxterSystem.isDyckAlgebra`, `HomotheticRotaBaxterSystem.dyckAlgebra` (under
  `hm : 1 ≤ m`), and `HomotheticRotaBaxterSystem.dyckAlgebraSucc` (for `n + 1`) prove Theorem 1 for
  every integer $m \ge 1$.

---

### 3. Intermediate Display Eq. (13) in the Proof of Theorem 1

- **Source location**: Section 3, Proof of Theorem 1, Eq. (13) (`main.tex`, line 284 of
  `arXiv:2112.00332v1`).
- **Printed text**: For odd $m$ and odd $i$ ($1 \le i \le m - 1$), after reducing Eq. (10d) to
  $a \ast_i (b \ast_0 c + b \ast_1 c) = (a \ast_m b) \ast_i c$, Eq. (13) rewrites this identity
  as
  $$R(a)(R(b)c + b\sigma c) = (aS(b))\sigma c.$$
- **Note**: For odd $i \in \{1, \ldots, m - 1\}$, $(-1)^{i+1} = 1$, so the outer operation
  on the left-hand side is $a \ast_i x = a\sigma x$ rather than $R(a)x$. On the weights $(3, 2)$
  homothetic Rota–Baxter system `HomotheticRotaBaxterSystem.matTwoThreeTwo` on $M_2(\mathbb{Q})$
  (where $R(X) = -E_{00}X$, $S(X) = (I_2 - E_{00})X$, and $\sigma = 1$), evaluating the printed
  equation at $a = b = c = I_2$ yields $-E_{00}(I_2 - E_{00}) = 0$ on the left-hand side and
  $I_2 - E_{00} = E_{11} \neq 0$ on the right-hand side.
- **Counterexample in Lean**:
  - `HomotheticRotaBaxterSystem.not_literal_odd_eq_matTwoThreeTwo`
    (in `Papers/arxiv_2112_00332/HomotheticRotaBaxter.lean`)
- **Formalized statement**: Replacing $R(a)(\cdots)$ by $a\sigma(\cdots)$ gives the intended identity
  $$a\sigma(R(b)c + b\sigma c) = (aS(b))\sigma c,$$
  proved universally in `HomotheticRotaBaxterSystem.middleMul_fstOp_mul_add_middleMul_eq` from the
  homothetic constraint $S(b)\sigma - \sigma R(b) = \sigma b \sigma$, completing the proof of
  Theorem 1 without affecting its statement.

## Source & Attribution

- **Title**: *Homothetic Rota-Baxter systems and Dyck$^m$-algebras*
- **Author**: Tomasz Brzeziński (Swansea University; University of Białystok)
- **Copyright**: Copyright © 2021 Tomasz Brzeziński (retained under the license below)
- **Source**: https://arxiv.org/abs/2112.00332v1 (`arXiv:2112.00332v1`, posted 2021-12-01)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original preprint is provided "as-is" and without warranties of
  any kind, as set forth in Section 5 of the CC BY 4.0 license
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2112_00332/`,
  `Papers/arxiv_2112_00332.lean`, and `README.md` constitute an AI-generated formal
  mathematical translation and adaptation of `arXiv:2112.00332v1` into Lean 4 (generalizing scalar
  and ring assumptions where algebraically natural and recording minor typographical notes in
  `## Formalization Notes`). No endorsement by, or affiliation with, the original author is implied.

## Mathematical Scope

Every definition, remark, lemma, construction, and theorem in the compiled source of
`arXiv:2112.00332v1` is formalized inside `namespace Papers.arxiv_2112_00332` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, zero
external megatheorems, and zero open-conjecture assumptions:

1. **Generalized Rota–Baxter operators and Rota–Baxter systems (Section 1 & Subsection 2.1)**:
   - Generalized Rota–Baxter operators $\bar{R} : A \to_R A$ of weights $(\alpha, \beta)$ satisfying
     $\bar{R}(a)\bar{R}(b) = \bar{R}(\bar{R}(a)b + a\bar{R}(b) + \alpha ab) + \beta ab$, reducing at
     $\beta = 0$ to weighted Rota–Baxter operators (`IsGenRotaBaxterOperator`,
     `GenRotaBaxterOperator`, `GenRotaBaxterOperator.equivRotaBaxterOperatorZeroRight`).
   - Rota–Baxter systems $(A, R, S)$ satisfying $R(a)R(b) = R(R(a)b + aS(b))$ and
     $S(a)S(b) = S(R(a)b + aS(b))$, together with Das's equivalence with associative Nijenhuis
     operators $N(a, b, c) = (R(c), S(c), 0)$ on $B = A \oplus A \oplus A$ equipped with
     $(a, b, c)(a', b', c') = (aa', bb', ac' + cb')$ (`isRotaBaxterSystem_iff_isNijenhuisOp`).
   - Lemma 1: Vieta affine-shift embedding
     $(R, S) = (\bar{R} + \lambda\,\mathrm{id}, \bar{R} + \mu\,\mathrm{id})$ for
     $\alpha = \lambda + \mu$, $\beta = \lambda \mu$ (`IsGenRotaBaxterOperator.isRotaBaxterSystem`
     and its exact converse `isRotaBaxterSystem_add_smul_id_iff_isGenRotaBaxterOperator`), induced
     Loday dendriform algebras (`RotaBaxterSystem.dendriformAlgebra`), weights $(3, 2)$
     specialization, and the real/complex non-algebraically-closed base field obstruction.
2. **Double operators, multiplier algebras, double homothetisms, and corona algebras (Subsection 2.2)**:
   - Double operators $\sigma = (\vec{\sigma}, \overleftarrow{\sigma})$ isomorphic as a unital
     $R$-algebra to $\mathrm{End}_R(A) \times \mathrm{End}_R(A)^{\mathrm{op}}$ (`DoubleOperator`,
     `DoubleOperator.algEquivEndProdOp`).
   - Algebraic bimultiplications / multipliers forming a unital $R$-algebra (`Bimultiplication`),
     double homothetisms / self-permutable bimultiplications (`DoubleHomothetism`) characterized by
     commutativity of $\vec{\sigma}$ and $\overleftarrow{\sigma}$ in $\mathrm{End}_R(A)$, and
     bracket-omission identities for $a\sigma b$ and $\sigma a \sigma$.
   - Inner homothetisms $s \mapsto \bar{s}$ forming a two-sided ideal
     `Bimultiplication.innerIdeal R A` in the multiplier algebra, the quotient `CoronaAlgebra R A`,
     scalar rescalings `DoubleHomothetism.scalar`, unital collapse `Bimultiplication R A ≃ₐ[R] A`,
     and noncommutative / non-unital witnesses over $\mathbb{Q}$.
3. **$\mathrm{Dyck}^m$-algebras and splitting of associativity (Subsection 2.3)**:
   - $\mathrm{Dyck}^m$-algebras `DyckAlgebra R m A` and morphisms `DyckHom` for all $m \in \mathbb{N}$.
   - Total associativity of $a \ast b = \sum_{i=0}^m a \ast_i b$ (`DyckAlgebra.totalMul_assoc`,
     `DyckAlgebra.Assoc`), equivalence at $m = 0$ with associative multiplications
     (`DyckAlgebra.zeroEquivAssoc`), and equivalence at $m = 1$ with Loday's dendriform algebras
     (`DyckAlgebra.oneEquivDendriform`).
4. **Homothetic Rota–Baxter systems and $\mathrm{Dyck}^m$-algebras (Subsection 2.2 & Section 3)**:
   - Homothetic Rota–Baxter systems $(A, R, S, \sigma)$ satisfying
     $S(a)\sigma - \sigma R(a) = \sigma a \sigma$ (`IsHomotheticRotaBaxterSystem`,
     `HomotheticRotaBaxterSystem`), discriminant homothetisms $\gamma = \pm\sqrt{\alpha^2 - 4\beta}$
     for generalized Rota–Baxter operators (`IsGenRotaBaxterOperator.isHomotheticRotaBaxterSystem`,
     `IsGenRotaBaxterOperator.isHomotheticRotaBaxterSystem_of_sq_eq`,
     `IsGenRotaBaxterOperator.isHomotheticRotaBaxterSystem_real_sqrt_of_le`,
     `IsGenRotaBaxterOperator.isHomotheticRotaBaxterSystem_real_neg_sqrt_of_le`).
   - Theorem 1: construction of $\mathrm{Dyck}^m$-algebras from any homothetic
     Rota–Baxter system for every integer $m \ge 1$ (`HomotheticRotaBaxterSystem.isDyckAlgebra`,
     `HomotheticRotaBaxterSystem.dyckAlgebra`, `HomotheticRotaBaxterSystem.dyckAlgebraSucc`),
     compatibility with total multiplication and $m = 1$ dendriform splitting, recovery of the
     Martinez–Reyes–Ronco weights $(3, 2)$ formulas (`GenRotaBaxterOperator.dyckAlgebraThreeTwo`),
     and noncommutative $M_2(\mathbb{Q})$ realizations including strictly non-scalar homothetisms
     (`HomotheticRotaBaxterSystem.matTwoNonScalar`).

See `## Formalization Notes` for three minor typographical and boundary notes in `arXiv:2112.00332v1`.

## Section-to-Module Mapping

| Paper section (`arXiv:2112.00332v1`) | Lean module | Key declarations (in `Papers.arxiv_2112_00332`) |
|:--- |:--- |:--- |
| §1 Introduction & §2.1 Rota–Baxter systems (Lemma 1) | `Papers/arxiv_2112_00332/RotaBaxterSystem.lean` | `IsGenRotaBaxterOperator`, `GenRotaBaxterOperator`, `IsRotaBaxterSystem`, `RotaBaxterSystem`, `isRotaBaxterSystem_iff_isNijenhuisOp`, `IsGenRotaBaxterOperator.isRotaBaxterSystem`, `RotaBaxterSystem.dendriformAlgebra` |
| §2.2 Homothetisms (lines 160–194) | `Papers/arxiv_2112_00332/Homothetism.lean` | `DoubleOperator`, `IsBimultiplication`, `Bimultiplication`, `IsDoubleHomothetism`, `DoubleHomothetism`, `Bimultiplication.innerIdeal`, `CoronaAlgebra`, `DoubleHomothetism.scalar`, `Bimultiplication.algEquivOfUnital` |
| §2.3 $\mathrm{Dyck}^m$-algebras | `Papers/arxiv_2112_00332/DyckAlgebra.lean` | `IsDyckAlgebra`, `DyckAlgebra`, `DyckHom`, `DyckAlgebra.totalMul_assoc`, `DyckAlgebra.Assoc`, `DyckAlgebra.zeroEquivAssoc`, `DyckAlgebra.oneEquivDendriform` |
| §2.2 Homothetic Rota–Baxter systems (lines 195–209) & §3 Main theorem (Theorem 1) | `Papers/arxiv_2112_00332/HomotheticRotaBaxter.lean` | `IsHomotheticRotaBaxterSystem`, `HomotheticRotaBaxterSystem`, `IsGenRotaBaxterOperator.isHomotheticRotaBaxterSystem`, `HomotheticRotaBaxterSystem.dyckOps`, `HomotheticRotaBaxterSystem.isDyckAlgebra`, `HomotheticRotaBaxterSystem.dyckAlgebra`, `GenRotaBaxterOperator.dyckAlgebraThreeTwo`, `HomotheticRotaBaxterSystem.matTwoNonScalar` |
| Top-level paper umbrella | `Papers/arxiv_2112_00332.lean` | Re-exports all four modules above |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2112_00332
lake exe module-system PaperLib Papers
```
