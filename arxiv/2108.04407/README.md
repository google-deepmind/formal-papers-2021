# Reynolds $n$-Lie Algebras and NS-$n$-Lie Algebras (`arXiv:2108.04407v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement discrepancies encountered while formalizing Shuai Hou and Yunhe Sheng, *Reynolds $n$-Lie algebras and NS-$n$-Lie algebras*, `arXiv:2108.04407v2` (published in *Comm. Algebra* 51 (2) (2023), 779–798; DOI: https://doi.org/10.1080/00927872.2022.2113403), in Lean 4 under standard Lean axioms. Each item below gives the exact compiled source location in `arXiv:2108.04407v2`, a concrete counterexample on genuine finite-dimensional algebras over $\mathbb{R}$ satisfying all standing and local hypotheses of the paper, and the sharp amended statement proved in `Papers/arxiv_2108_04407/`.

---

### 1. Corollary 4.3 (``, `main.tex` lines 975–981, `arXiv:2108.04407v2`)

#### Source statement (`arXiv:2108.04407v2`)
Given a Reynolds $n$-Lie algebra $(\mathfrak{g}, [\cdot, \dots, \cdot]_{\mathfrak{g}}, R)$ and a linear form $f \in \mathfrak{g}^*$ with $f([x_1, \dots, x_n]_{\mathfrak{g}}) = 0$ such that $R$ is also a Reynolds operator on the $(n + 1)$-Lie algebra $\mathfrak{g}_f$ of Lemma 4.1 (`\eqref{constrcuted-n+1-Alge}`), Corollary 4.3 states that $(\mathfrak{g}, \{\cdot, \dots, \cdot\}_R, R)$ is a Reynolds $(n + 1)$-Lie algebra where $\{\cdot, \dots, \cdot\}_R$ is displayed (`main.tex` lines 978–979) as
$$\{x_1, x_2, \dots, x_{n+1}\}_R = \sum_{i=1}^{n+1} \sum_{j=1,\, j \neq i}^{n+1} (-1)^{n - i + j} f(Rx_j)\,[Rx_1, \dots, \widehat{Rx_i}, \dots, \widehat{Rx_j}, \dots, Rx_{n+1}, x_i]_{\mathfrak{g}} + \sum_{j=1}^{n+1} (-1)^{j-1} f(Rx_j)\,[Rx_1, \dots, \widehat{Rx_j}, \dots, Rx_{n+1}]_{\mathfrak{g}}.$$

#### Discrepancy and compiling counterexample
Corollary 4.3 applies Theorem 2.6 (`\eqref{induce-n-Lie}`) to the $(n + 1)$-Lie algebra $\mathfrak{g}_f = (\mathfrak{g}, \{\cdot, \dots, \cdot\})$:
$$\{x_1, \dots, x_{n+1}\}_R = \sum_{i=1}^{n+1} (-1)^{n + 1 - i} \{Rx_1, \dots, \widehat{Rx_i}, \dots, Rx_{n+1}, x_i\} - \{Rx_1, \dots, Rx_{n+1}\}.$$
Expanding $\{Rx_1, \dots, \widehat{Rx_i}, \dots, Rx_{n+1}, x_i\}$ via `\eqref{constrcuted-n+1-Alge}` (as done in the proof of Theorem 4.2 on `main.tex` lines 965–966) differs from the displayed formula in lines 978–979 in three places:
1. For $j > i$, omitting $Rx_i$ shifts $Rx_j$ from position $j$ to position $j - 1$, giving sign $(-1)^{(n + 1 - i) + (j - 2)} = (-1)^{n - i + j - 1}$ rather than $(-1)^{n - i + j}$ (which holds for $j < i$).
2. Evaluating $f$ on the $(n + 1)$-st slot $x_i$ contributes an additional sum $\sum_{i=1}^{n+1} (-1)^{i-1} f(x_i)\,[Rx_1, \dots, \widehat{Rx_i}, \dots, Rx_{n+1}]_{\mathfrak{g}}$ omitted from lines 978–979.
3. The final sum $-\{Rx_1, \dots, Rx_{n+1}\}$ carries a minus sign rather than a plus sign.

On the paper's own $3$-dimensional real Lie algebra $\mathfrak{g}$ from Example 4.4 (`main.tex` lines 983–1059, $n = 2$, basis $\{e_1, e_2, e_3\}$ with $[e_1, e_2] = e_2$, trace $f(e_1) = 1, f(e_2) = 0, f(e_3) = 1$, and simultaneous Reynolds operator $R = \begin{pmatrix} 1 & 0 & 1 \\ 1 & 0 & 1 \\ 0 & 0 & 0 \end{pmatrix}$ from Example 4.4's first matrix family at $a_{11} = a_{21} = a_{13} = a_{23} = 1$), the printed formula evaluates on $(e_1, e_1, e_1)$ to $2 e_2 \neq 0$ and is therefore not alternating:
- Counterexample: `Papers.arxiv_2108_04407.cor43PrintedBracket_not_alternating` (`Papers/arxiv_2108_04407/TraceConstructions.lean`).

#### Amended statement
With $\{\cdot, \dots, \cdot\}_R$ defined as the induced $(n + 1)$-Lie bracket of Theorem 2.6 on $\mathfrak{g}_f$, $(\mathfrak{g}, \{\cdot, \dots, \cdot\}_R, R)$ is a Reynolds $(n + 1)$-Lie algebra (`Papers.arxiv_2108_04407.traceExtendedInducedReynoldsFilippovAlgebra`), and its explicit expansion in terms of $f$, $R$, and $[\cdot, \dots, \cdot]_{\mathfrak{g}}$ is proved in both slot-update form (`Papers.arxiv_2108_04407.reynoldsInducedBracket_traceExtension_eq_update`) and omitted-slot double-removal form (`Papers.arxiv_2108_04407.reynoldsInducedBracket_traceExtension_eq_doubleRemove`):
$$\{x_1, \dots, x_{n+1}\}_R = \sum_{i=1}^{n+1} \left(\sum_{j=1}^{i-1} (-1)^{n - i + j} + \sum_{j=i+1}^{n+1} (-1)^{n - i + j - 1}\right) f(Rx_j)\,[Rx_1, \dots, \widehat{Rx_i}, \dots, \widehat{Rx_j}, \dots, Rx_{n+1}, x_i]_{\mathfrak{g}} + \sum_{i=1}^{n+1} (-1)^{i-1} f(x_i)\,[Rx_1, \dots, \widehat{Rx_i}, \dots, Rx_{n+1}]_{\mathfrak{g}} - \sum_{j=1}^{n+1} (-1)^{j-1} f(Rx_j)\,[Rx_1, \dots, \widehat{Rx_j}, \dots, Rx_{n+1}]_{\mathfrak{g}}.$$

---

### 2. Proposition 4.6 (``, `main.tex` lines 1077–1100, `arXiv:2108.04407v2`)

#### Source statement (`arXiv:2108.04407v2`)
For a Reynolds commutative associative algebra $(\mathfrak{g}, \cdot, R)$, a derivation $D \in \mathrm{Der}(\mathfrak{g})$ with $DR = RD$, and $f \in \mathfrak{g}^*$ satisfying $f(D(x) \cdot y) = f(x \cdot D(y))$, Proposition 4.6 asserts that $R$ is a Reynolds operator on the $3$-Lie algebra $(\mathfrak{g}, \{\cdot, \cdot, \cdot\}_{f, D})$ if and only if
$$\begin{vmatrix} f(x) & f(y) & f(z) \\ D(Rx) & D(Ry) & D(Rz) \\ Rx & Ry & Rz \end{vmatrix} = 0.$$

#### Discrepancy and compiling counterexample
In the proof (`main.tex` lines 1088–1099), $R$ is shown to be a Reynolds operator on the Lie algebra $(\mathfrak{g}, [\cdot, \cdot]_D)$ where $[x, y]_D = D(x) \cdot y - D(y) \cdot x$, and Theorem 4.2 (``, `\eqref{n+1Reynold-equation}`) is then applied at $n = 2$. However, `\eqref{n+1Reynold-equation}` applies an outer $R$ to each Lie bracket:
$$f(x)\,R([Ry, Rz]_D) - f(y)\,R([Rx, Rz]_D) + f(z)\,R([Rx, Ry]_D) = R\!\left(\begin{vmatrix} f(x) & f(y) & f(z) \\ D(Rx) & D(Ry) & D(Rz) \\ Rx & Ry & Rz \end{vmatrix}\right) = 0.$$
When $\ker(R) \neq \{0\}$, vanishing of $R(\det[\dots])$ does not force vanishing of the bare determinant $\det[\dots]$: on the $9$-dimensional commutative associative unital $\mathbb{R}$-algebra $A = \mathbb{R}[s, t]/(s^3, t^3)$ with $D = s^2 \partial_s$, associative Reynolds operator $R(s^i) = s^i t,\; R(s^i t) = \frac{1}{2} s^i t^2,\; R(s^i t^2) = 0$, and $f(\sum c_{i,j} s^i t^j) = c_{0,1}$, the $3$-Lie bracket $\{\cdot, \cdot, \cdot\}_{f, D}$ is non-abelian ($\{t, 1, s\}_{f, D} = -s^2 \neq 0$) and $R$ is a $3$-Lie Reynolds operator on $(A, \{\cdot, \cdot, \cdot\}_{f, D})$, yet at $(x, y, z) = (t, 1, s)$ the bare determinant in `\eqref{eq:Reynolds-1-operator}` equals $-s^2 t^2 \neq 0$:
- Counterexample: `Papers.arxiv_2108_04407.prop46_printed_necessity_counterexample` (`Papers/arxiv_2108_04407/DeterminantConstructions.lean`).

#### Amended statement
- Exact characterization (`R(\det[\dots]) = 0`): `Papers.arxiv_2108_04407.isReynoldsOperator_traceDerivationThreeLie_iff` and `Papers.arxiv_2108_04407.isReynoldsOperator_traceDerivation_iff`.
- Sufficiency of `\eqref{eq:Reynolds-1-operator}` (and equivalence when $R$ is injective): `Papers.arxiv_2108_04407.isReynoldsOperator_traceDerivationThreeLie_of_det_eq_zero` and `Papers.arxiv_2108_04407.isReynoldsOperator_traceDerivationThreeLie_iff_det_of_injective`.

---

### 3. Lemma 4.7 (``, `main.tex` lines 1110–1125, `arXiv:2108.04407v2`)

#### Source statement (`arXiv:2108.04407v2`)
For an associative Reynolds operator $R$ on a commutative associative algebra $(\mathfrak{g}, \cdot)$ and column vectors $\vec{x}, \vec{y}, \vec{z} \in \mathfrak{g}^3$, Lemma 4.7 states
$$\begin{vmatrix} R(\vec{x}) & R(\vec{y}) & R(\vec{z}) \end{vmatrix} = R\!\left(\begin{vmatrix} R(\vec{x}) & R(\vec{y}) & \vec{z} \end{vmatrix} + \mathrm{c.p.}\right) - R\!\left(\begin{vmatrix} R(\vec{x}) & R(\vec{y}) & R(\vec{z}) \end{vmatrix}\right).$$

#### Discrepancy and compiling counterexample
Applying the associative Reynolds identity $R(a) R(b) = R(R(a) b + a R(b) - R(a) R(b))$ twice to a triple product $R(a) R(b) R(c)$ (setting $w = R(a) b + a R(b) - R(a) R(b)$ so $R(w) = R(a) R(b)$) yields
$$R(a) R(b) R(c) = R\bigl(R(w) c + w R(c) - R(w) R(c)\bigr) = R\bigl(R(a) R(b) c + R(a) b R(c) + a R(b) R(c)\bigr) - 2\,R\bigl(R(a) R(b) R(c)\bigr),$$
with coefficient $-2$ rather than $-1$ on the final term. On $\mathfrak{g} = \mathbb{R}$ with the identity associative Reynolds operator $R = \mathrm{Id}_{\mathbb{R}}$ and the standard basis $\vec{x} = e_1, \vec{y} = e_2, \vec{z} = e_3 \in \mathbb{R}^3$, the left-hand side of Lemma 4.7 is $1$ whereas the printed right-hand side is $(1 + 1 + 1) - 1 = 2 \neq 1$:
- Counterexample: `Papers.arxiv_2108_04407.lemma47_printed_counterexample` (`Papers/arxiv_2108_04407/DeterminantConstructions.lean`).

#### Amended statement
- Exact determinant identity with coefficient $-2$: `Papers.arxiv_2108_04407.det_map_reynolds_eq` (and `Papers.arxiv_2108_04407.IsAssocReynolds.mul_three_eq`).
- Scaled identity for $R_2 := 2 R$ (restoring coefficient $-1$): `Papers.arxiv_2108_04407.det_map_two_smul_reynolds_eq`.

---

### 4. Propositions 4.9 and 4.11 (``, `main.tex` lines 1135–1151 and 1164–1170, `arXiv:2108.04407v2`)

#### Source statements (`arXiv:2108.04407v2`)
Given a Reynolds commutative associative algebra $(\mathfrak{g}, \cdot, R)$ and commuting derivations $D_1, D_2 \in \mathrm{Der}(\mathfrak{g})$ (Proposition 4.9) or pairwise commuting derivations $D_1, D_2, D_3 \in \mathrm{Der}(\mathfrak{g})$ (Proposition 4.11) commuting with $R$, Propositions 4.9 and 4.11 state that $R$ is a Reynolds operator on the Wronskian $3$-Lie algebra $\llbracket x_1, x_2, x_3 \rrbracket = \det[\mathrm{Id}; D_1; D_2](x_1, x_2, x_3)$ (`\eqref{eq:Rota-Baxter 2}`) and on the Jacobian $3$-Lie algebra $\llbracket x, y, z \rrbracket = \det[D_1; D_2; D_3](x, y, z)$ (`\eqref{eq:Rota-Baxter 3}`), respectively.

#### Discrepancy and compiling counterexamples
Both proofs invoke Lemma 4.7 directly (`main.tex` lines 1140–1149 and 1169). Because Lemma 4.7 carries coefficient $-2$ on $R(\det[R\vec{x}, R\vec{y}, R\vec{z}])$ whereas the $3$-Lie Reynolds identity (`\eqref{n-Reynolds}` at $n = 3$) carries coefficient $-1$ (reflecting the arity factor $n - 1 = 2$ in Proposition 2.8), it is the scaled operator $2R$ that is unconditionally a $3$-Lie Reynolds operator on $(\mathfrak{g}, \llbracket \cdot, \cdot, \cdot \rrbracket)$, whereas $R$ itself satisfies the $3$-Lie Reynolds identity if and only if $R(\llbracket Rx_1, Rx_2, Rx_3 \rrbracket) = 0$ for all $x_1, x_2, x_3 \in \mathfrak{g}$.
- On the $9$-dimensional commutative associative unital $\mathbb{R}$-algebra $\mathbb{R}[x, y]/(x^3, y^3)$ with associative Reynolds operator $R = \mathrm{Id}$ and commuting derivations $D_1 = x^2 \partial_x$, $D_2 = y^2 \partial_y$, we have $\llbracket 1, x, y \rrbracket = x^2 y^2 \neq 0$, so $R = \mathrm{Id}$ does not satisfy the $3$-Lie Reynolds identity (`x^2 y^2 \neq 2 x^2 y^2`): `Papers.arxiv_2108_04407.prop49_printed_counterexample`.
- On the $27$-dimensional commutative associative unital $\mathbb{R}$-algebra $\mathbb{R}[x, y, z]/(x^3, y^3, z^3)$ with associative Reynolds operator $R = \mathrm{Id}$ and pairwise commuting derivations $D_1 = x^2 \partial_x, D_2 = y^2 \partial_y, D_3 = z^2 \partial_z$, we have $\llbracket x, y, z \rrbracket = x^2 y^2 z^2 \neq 0$, so $R = \mathrm{Id}$ does not satisfy the $3$-Lie Reynolds identity: `Papers.arxiv_2108_04407.prop411_printed_counterexample`.

#### Amended statements
- Unconditional $3$-Lie Reynolds property for $2R$: `Papers.arxiv_2108_04407.isReynoldsOperator_two_smul_wronskianThreeLie` and `Papers.arxiv_2108_04407.isReynoldsOperator_two_smul_jacobianThreeLie` (instantiated on non-scalar Reynolds operators in `Papers.arxiv_2108_04407.exists_nonScalar_wronskian_reynolds` and `Papers.arxiv_2108_04407.exists_nonScalar_jacobian_reynolds`).
- Exact characterization for unscaled $R$ (`R(\llbracket Rx_1, Rx_2, Rx_3 \rrbracket) = 0`): `Papers.arxiv_2108_04407.isReynoldsOperator_wronskianThreeLie_iff` and `Papers.arxiv_2108_04407.isReynoldsOperator_jacobianThreeLie_iff`.

## Source & Attribution

- **Title**: *Reynolds $n$-Lie algebras and NS-$n$-Lie algebras*
- **Author(s)**: Shuai Hou, Yunhe Sheng
- **Copyright**: Copyright © 2021 Shuai Hou, Yunhe Sheng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.04407 (`arXiv:2108.04407v2`); DOI: https://doi.org/10.1080/00927872.2022.2113403; *Comm. Algebra* 51 (2) (2023), 779–798
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes `arXiv:2108.04407v2` in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or unproved hypotheses. All paper-specific declarations live inside `namespace Papers.arxiv_2108_04407` and are exported through `Papers/arxiv_2108_04407.lean`.

Four statement discrepancies in Section 4 of `arXiv:2108.04407v2` (in Corollary 4.3, Proposition 4.6, Lemma 4.7, and Propositions 4.9 and 4.11) are documented in `## Formalization Notes`, each accompanied by a compiling counterexample on a finite-dimensional real algebra satisfying all standing assumptions together with the sharp amended theorem.

## Section-to-Module Mapping

### Paper Modules (`Papers/arxiv_2108_04407/`)

| Source section (`arXiv:2108.04407v2`) | Lean module | Formalized content |
|:--- |:--- |:--- |
| Section 2.1 (`main.tex` L379–551) | `Papers/arxiv_2108_04407/ReynoldsOperator.lean` | Definitions 2.4–2.5 (`IsReynoldsOperator`, `ReynoldsOperator`, `ReynoldsFilippovAlgebra`, `IsReynoldsHom`, `ReynoldsHom`), Theorem 2.6 (`reynoldsInducedBracket`, `ReynoldsInduced`, items (a)–(d)), Propositions 2.7–2.8 (`isDerivation_symm_sub_inv_smul_id`, `isReynoldsOperator_symm_of_eq_add_inv_smul_id`), Proposition 2.9 & locally nilpotent specialization (`isReynoldsOperator_reynoldsOfDerivationHasSum`, `isReynoldsOperator_reynoldsOfLocallyNilpotentDerivation`), and a non-scalar witness on `DetFilippov ℝ 3`. |
| Section 2.2 (`main.tex` L552–673) | `Papers/arxiv_2108_04407/Cohomology.lean` | Lemma 2.10 (`reynoldsRepresentation`), closed $1$-cochain criteria (`one_cocycle_reynolds_iff`, `one_cocycle_reynolds_iff_update`), degree-$0$ differential $\delta_R$ and Proposition 2.11 (`reynoldsZeroDifferential`, `reynoldsZeroDifferential_mem_cocycles`), and Theorem 2.12 & Definition 2.13 (`ReynoldsCochain`, `reynoldsCoboundary`, `reynoldsCoboundary_comp_reynoldsCoboundary`, `ReynoldsCohomology`). |
| Section 2.3 (`main.tex` L675–735) | `Papers/arxiv_2108_04407/Deformations.lean` | Dual-number base change $K[\varepsilon] \cong K[t]/(t^2)$ (`dualNumberEquivQuotSq`), Definition 2.14 and $1$-cocycle equivalence (`GeneratesInfinitesimalDeformation`, `generatesInfinitesimalDeformation_iff_bracket_eq`, `generatesInfinitesimalDeformation_iff_mem_cocycles`), Definition 2.15 (`InfinitesimalDeformationEquiv`, `IsTrivialInfinitesimalDeformation`), and Theorem 2.16 (`cohomologyClass_eq_of_infinitesimalDeformationEquiv`). |
| Section 3.1 (`main.tex` L736–868) | `Papers/arxiv_2108_04407/NSFilippovAlgebra.lean` | Definition 3.1 (`NSFilippovAlgebra`, `subAdjacentBracket`), Remark 3.2 (`IsFilippovPreLie` bridged at `n = 2` to `LeftPreLieAlgebra`, $n$-Lie and binary NS-Lie specializations), Theorem 3.3 (`SubAdjacentFilippov`, `nsLeftRepresentation`), and Theorem 3.4 (`ReynoldsNSFilippov`, with non-degeneracy witnesses). |
| Section 3.2 (`main.tex` L869–939) | `Papers/arxiv_2108_04407/NijenhuisNSFilippov.lean` | Definition 3.5, Lemma 3.6 (`nijenhuisRepresentation`, `nijenhuisRepresentationOfProof`), and Theorem 3.7 (`nijenhuisNSSkewBracket`, `NijenhuisNSFilippov`, and `detProdProjNijenhuisNSFilippov_nondegenerate`). |
| Section 4.1 (`main.tex` L940–1060) | `Papers/arxiv_2108_04407/TraceConstructions.lean` | Lemma 4.1 & Theorem 4.2 (`isReynoldsOperator_traceExtension_iff`, `isReynoldsOperator_traceExtendedFilippov_iff`), Corollary 4.3 (`traceExtendedInducedReynoldsFilippovAlgebra`, `reynoldsInducedBracket_traceExtension_eq_doubleRemove`, counterexample `cor43PrintedBracket_not_alternating`), and Example 4.4 (`Example44Lie`, `example44_isReynolds_lie_iff`, `example44_isReynolds_threeLie_iff`, `example44_simultaneous_reynolds_iff`, `isSimultaneousReynolds_example44Matrix1`, `isSimultaneousReynolds_example44Matrix2`). |
| Section 4.2 (`main.tex` L1061–1171) | `Papers/arxiv_2108_04407/DeterminantConstructions.lean` | Associative Reynolds operators (`IsAssocReynolds`, `isAssocReynolds_iff_turbulence`), Lemma 4.5 & Proposition 4.6 (`isReynoldsOperator_derivationLieAlgebra`, `isReynoldsOperator_traceDerivationThreeLie_iff`, `isReynoldsOperator_traceDerivationThreeLie_of_det_eq_zero`, `prop46_printed_necessity_counterexample`), Lemma 4.7 (`det_map_reynolds_eq`, `det_map_two_smul_reynolds_eq`, `lemma47_printed_counterexample`), and Lemmas 4.8, 4.10 & Propositions 4.9, 4.11 (`isReynoldsOperator_two_smul_wronskianThreeLie`, `isReynoldsOperator_wronskianThreeLie_iff`, `isReynoldsOperator_two_smul_jacobianThreeLie`, `isReynoldsOperator_jacobianThreeLie_iff`, `prop49_printed_counterexample`, `prop411_printed_counterexample`, and non-scalar witnesses). |

### Shared Foundations (`PaperLib/Algebra/Lie/FilippovAlgebra/`)

- `PaperLib.Algebra.Lie.FilippovAlgebra.Basic`: Filippov ($n$-Lie) algebras, morphisms, derivations, fundamental adjoint action `adExterior`, scalar extension `S ⊗[R] L`, binary `LieAlgebra` and ternary `IsLie3Algebra` equivalences, and Filippov's determinant $n$-Lie algebra `DetFilippov R n`.
- `PaperLib.Algebra.Lie.FilippovAlgebra.Representation`: fundamental left Leibniz algebra `FundamentalLeibniz` on $\bigwedge^{n-1}_R L$, Kasymov representations `FilippovRepresentation`, and semi-direct products `FilippovSemidirect`.
- `PaperLib.Algebra.Lie.FilippovAlgebra.Cohomology`: Takhtajan ambient and skew-symmetric $n$-Lie cochain complexes, Cartan calculus, $\partial_\rho \circ \partial_\rho = 0$, and Takhtajan cohomology modules.
- `PaperLib.Algebra.Lie.FilippovAlgebra.Nijenhuis`: iterated Nijenhuis brackets, Nijenhuis operators `IsNijenhuis`, and deformed Filippov algebras `NijenhuisDeformed`.
- `PaperLib.Algebra.Lie.FilippovAlgebra.TraceExtension`: $(n + 1)$-ary trace extensions `TraceExtendedFilippov` by bracket-annihilating linear forms.
- `PaperLib.Algebra.Lie.FilippovAlgebra.DeterminantThreeLie`: trace–derivation, Wronskian, and Jacobian (`NambuJacobian`) determinant $3$-Lie algebras on commutative associative algebras.
