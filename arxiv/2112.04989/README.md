# The geometry of one-weight codes in the sum-rank metric

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alessandro Neri, Paolo Santonastaso, and Ferdinando Zullo, *"The geometry of one-weight codes in the sum-rank metric"*, *Journal of Combinatorial Theory, Series A* **194** (2023), 105703 (`arXiv:2112.04989`).

## Source & Attribution

- **Title**: *The geometry of one-weight codes in the sum-rank metric*
- **Author(s)**: Alessandro Neri, Paolo Santonastaso, Ferdinando Zullo
- **Copyright**: Copyright © 2023 Alessandro Neri, Paolo Santonastaso, Ferdinando Zullo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.04989 (`arXiv:2112.04989v1`); DOI: https://doi.org/10.1016/j.jcta.2022.105703; *Journal of Combinatorial Theory, Series A* **194** (2023), 105703
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Coverage

- **Compiled TeX coverage**: All mathematical definitions, lemmas, propositions, theorems, corollaries, concrete examples, and the concatenation/non-orbitality remarks (Remarks 6.3, 6.4, and 7.16) in Sections 2–7 of `main.tex` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s or unproven conjectures. Sections 1 and 8 consist of narrative introduction, conclusions, and open problems, while expository remarks (the Baer subgeometry partition remark in Section 6.2, the non-puncturing discussion in Section 7.1, and historical literature classifications such as Payne's $q = 2$ translation hyperovals, the Csajbók–Marino–Polverino–Zanella $m = 4$ classification, and Martínez-Peñas's dual-perfect simplex comparison) remain as narrative context.
- **Explicit statement repairs**: Three statements in Sections 4 and 7.1 omit hypotheses required for validity over all parameters (`a_i ≠ 0` in evaluation pairs, `2 ≤ [E : F]` in the lower bound $q + 1 \le t$ of Corollary 7.2, and injectivity `i ↦ a_i` / `i ↦ N(a_i)` for twisted linearized Reed–Solomon tuples). The main theorems formalize the sharp repaired statements, and [`Errata.lean`](Papers/arxiv_2112_04989/Errata.lean) verifies finite-field counterexamples to the unqualified literal statements; see [Formalization Notes](#formalization-notes).

## Section-to-Module Map

| Source section (`main.tex`) | Content | Lean module(s) |
| :--- | :--- | :--- |
| §2.1–2.3 | Matrix & vector sum-rank metrics, Singleton bound, linear isometry group | [`BasicMetrics.lean`](Papers/arxiv_2112_04989/BasicMetrics.lean), [`BasicIsometries.lean`](Papers/arxiv_2112_04989/BasicIsometries.lean) |
| §2.4–2.5 | Basis expansion isometry, supports, 4-way nondegeneracy characterization, $\mathbb{F}_4/\mathbb{F}_2$ witness | [`Basic.lean`](Papers/arxiv_2112_04989/Basic.lean) |
| §3 | $[\mathbf{n},k,d]_{q^m/q}$ systems, weight–hyperplane formula, 1-to-1 correspondence $\Psi/\Phi$, MSRD design criterion | [`Systems.lean`](Papers/arxiv_2112_04989/Systems.lean), [`SystemSections.lean`](Papers/arxiv_2112_04989/SystemSections.lean) |
| §4 | Skew polynomials, operator evaluation, linearized and doubly-extended LRS codes, disjoint pseudoregulus, 1-weight MSRD codes | [`DoublyExtendedLRS.lean`](Papers/arxiv_2112_04989/DoublyExtendedLRS.lean), [`DoublyExtendedLRS1w.lean`](Papers/arxiv_2112_04989/DoublyExtendedLRS1w.lean) |
| §5.1 | Extended projective point multisets $\mathrm{Ext}(\mathcal{U})$, associated Hamming code, rank-list weight formula | [`AssociatedHamming.lean`](Papers/arxiv_2112_04989/AssociatedHamming.lean) |
| §5.2 | Constant rank-profile codes, Bonisoli parameter divisibility/weight constraints, $[(3,3),2]_{4/2}$ example | [`ConstantRankProfile.lean`](Papers/arxiv_2112_04989/ConstantRankProfile.lean) |
| §6.1 | Transitive group actions on $\mathbb{P}(E^k)$, orbital constant rank-profile construction | [`OrbitalConstruction.lean`](Papers/arxiv_2112_04989/OrbitalConstruction.lean) |
| §6.1, §7.2 | Concatenation of constant rank-profile codes (Remark 6.3), non-orbitality of 2D doubly-extended LRS & lifting systems (Remarks 6.4, 7.16), club witness | [`NonOrbitalRemarks.lean`](Papers/arxiv_2112_04989/NonOrbitalRemarks.lean) |
| §6.2 | Sum-rank $n$-simplex codes via Singer subgroups, canonical rank-code weight theorem, conjugacy equivalence, orbit bound, $\mathbb{F}_4/\mathbb{F}_2$ example | [`OrbitalSimplexSystem.lean`](Papers/arxiv_2112_04989/OrbitalSimplexSystem.lean), [`OrbitalSimplexEquiv.lean`](Papers/arxiv_2112_04989/OrbitalSimplexEquiv.lean), [`OrbitalSimplex.lean`](Papers/arxiv_2112_04989/OrbitalSimplex.lean) |
| §7.0–7.1 | Multi-linear sets, scattered multi-linear characterization of 1-weight MSRD codes, bounds on $t$ | [`MultiLinearSets.lean`](Papers/arxiv_2112_04989/MultiLinearSets.lean) |
| §7.1 | Extremal $t = q + 1$ block-length classification, $2$-fold LRS codes, $\mathbb{F}_{16}/\mathbb{F}_2$ example | [`TwoFoldLRS.lean`](Papers/arxiv_2112_04989/TwoFoldLRS.lean) |
| §7.1 | Twisted LRS scatteredness, MSRD theorem, point-completion 1-weight MSRD codes | [`TwistedLRS.lean`](Papers/arxiv_2112_04989/TwistedLRS.lean) |
| §7.1–7.2 | Subgroup completions ($\mathbb{F}_{25}/\mathbb{F}_5$ witness), general lifting $\mathcal{M}(\mathcal{U})$ | [`LiftingConstruction.lean`](Papers/arxiv_2112_04989/LiftingConstruction.lean) |
| §7.2 | Trace $(m-1)$-club subspace and its lifted 1-weight sum-rank code | [`ClubConstruction.lean`](Papers/arxiv_2112_04989/ClubConstruction.lean) |
| §4, §7.1 | Finite-field counterexamples to under-hypothesized statements | [`Errata.lean`](Papers/arxiv_2112_04989/Errata.lean), [Formalization Notes](#formalization-notes) |

## Formalization Notes

This note records three statement discrepancies identified when formalizing `main.tex` (*"The geometry of one-weight codes in the sum-rank metric"*, `arXiv:2112.04989`, JCTA 2023) in Lean 4. Each entry cites the compiled source location, states the missing assumption and concrete finite-field counterexample proved in [`Errata.lean`](Papers/arxiv_2112_04989/Errata.lean), and identifies the repaired Lean theorem.

### 1. Section 4: Missing nonvanishing hypothesis $a_i \neq 0$ in evaluation pairs (`main.tex:702-703`)

- **Compiled source location**: Definition 4.1 (evaluation pair, `main.tex:702-703`), propagated to Definition 4.2 (`main.tex:707-712`), Proposition 4.3 (`main.tex:720-726`), Theorem 4.6 (`main.tex:750-758`), and Theorem 4.9 (`main.tex:831-835`).
- **Discrepancy**: The definition asks only that $a = (a_1, \dots, a_t) \in \mathbb{F}_{q^m}^t$ has pairwise distinct $E/F$-norms and $\beta \in \mathbb{F}_{q^m}^n$ is $\mathbb{F}_q$-linearly independent, omitting $a_i \in \mathbb{F}_{q^m}^\times$. When some $a_i = 0$ (which has norm $0$, distinct from every nonzero norm), $x \in E[x;\sigma]_{<k}$ evaluates to $0$ on block $i$, collapsing dimension for $t = 1$ or creating a hyperplane intersection of dimension $m > k - 1$ for $k = 2$.
- **Counterexamples ([`Errata.lean`](Papers/arxiv_2112_04989/Errata.lean))**:
  1. `errata_rawEvaluationPair_lrs_not_msrd_gf4`: over $\mathbb{F}_4 / \mathbb{F}_2$ ($q = 2, m = 2, t = 1 = q - 1, k = 2, a = (0)$), `IsRawEvaluationPair` holds, yet `linearizedRSCode σ 2 a β` has dimension $1 < 2$.
  2. `errata_rawEvaluationPair_extendedLRS_not_msrd_gf4`: in the same setting, `extendedLRSCode σ 2 a β 1 1` is nondegenerate of dimension $2$ and satisfies `IsRawEvaluationPair`, yet evaluation of $x$ has weight $1$ while $1$ has weight $\ge 2$, refuting both Theorem 4.6 and Theorem 4.9.
  3. `errata_rawEvaluationPair_lrs_hyperplane_gf9`: over $\mathbb{F}_9 / \mathbb{F}_3$ ($q = 3, m = 2, t = 2 = q - 1, k = 2, a = (1, 0)$) with non-vacuously distinct norms $\mathrm{N}(1) = 1 \neq 0 = \mathrm{N}(0)$, the hyperplane $\{(x_0, 0)\}$ meets block subspace $\mathcal{U}_2$ in dimension $2 > 1 = k - 1$, refuting Proposition 4.3 and the MSRD property of both `linearizedRSCode` and `extendedLRSCode`.
- **Repaired formulation**: `IsEvaluationPair` (`DoublyExtendedLRS.lean`) requires `∀ i, a i ≠ 0` alongside pairwise distinct norms and $\mathbb{F}_q$-linear independence of $\beta$. Under `IsEvaluationPair`, `linearizedRSCode_isMSRD`, `linearizedRSCode_hyperplane_sum_finrank_le`, `extendedLRSCode_isMSRD`, and `doublyExtendedLRSCode_two_isOneWeight_isMSRD` (`DoublyExtendedLRS1w.lean`) hold unconditionally.

### 2. Section 7.1: Lower bound $q + 1 \le t$ in Corollary 7.2 requires $2 \le [\mathbb{F}_{q^m} : \mathbb{F}_q]$ (`main.tex:1243-1251`)

- **Compiled source location**: Corollary 7.2 (`main.tex:1243-1251`, lower bound at line 1248).
- **Discrepancy**: The proof at `main.tex:1254` applies the Blokhuis–Lavrauw scattered rank bound $n_i \le m$ to deduce $q^m + 1 \le t (q^m - 1)/(q - 1)$ and hence $q + 1 \le t$. That bound requires a proper field extension $m \ge 2$ (whereas $m = 1$ is permitted under the paper's standing notation at `main.tex:289` and explicitly considered at `main.tex:743-745`). For $m = 1$, the full space $\mathbb{F}_q^2$ is scattered over $\mathbb{F}_q$, giving $n_1 = 2 > 1 = m$.
- **Counterexample ([`Errata.lean`](Papers/arxiv_2112_04989/Errata.lean))**: `errata_boundt_one_block_degree_one` constructs $F = \mathbb{F}_2$ ($q = 2, m = 1, t = 1, \mathbf{n} = (2)$) and $C = \mathbb{F}_2^2$ with system $\mathcal{U} = (\mathbb{F}_2^2)$, proving that $C$ is a nondegenerate one-weight MSRD $[(2), 2, 1]_{2/2}$ code while $t = 1 < 3 = q + 1$.
- **Repaired formulation**: `oneWeight_msrd_blockCount_bounds` (`MultiLinearSets.lean`) proves the exact cardinality formula of Corollary 7.2, `t ≤ q ^ m + 1`, and `t ≡ 1 [MOD q]` for all $m \ge 1$, and proves `q + 1 ≤ t` under the added hypothesis `2 ≤ Module.finrank F E`.

### 3. Section 7.1: Condition $a_i \neq a_j$ vs. $i \neq j$ in Theorem 7.10 and Lemma 7.11 (`main.tex:1362-1382`)

- **Compiled source location**: Theorem 7.10 (`main.tex:1363`) and Lemma 7.11 (`main.tex:1378`).
- **Discrepancy**: Both statements write "$\mathrm{N}_{q^m/q}(a_i) \neq \mathrm{N}_{q^m/q}(a_j)$ if $a_i \neq a_j$" rather than if $i \neq j$. For an ordered tuple $a = (a_1, \dots, a_t) \in (E^\times)^t$ with repeated coordinates ($a_i = a_j$ for some $i \neq j$), the literal implication holds vacuously, yet repeated blocks yield identical subspaces $\mathcal{U}_i = \mathcal{U}_j$, so the multi-linear set has multi-weight $\ge 2$ on $L_{\mathcal{U}_i}$ and the twisted LRS code fails to be MSRD.
- **Counterexample ([`Errata.lean`](Papers/arxiv_2112_04989/Errata.lean))**: `errata_twistedLRS_equal_blocks_gf9` takes $F = \mathbb{F}_3$, $E = \mathbb{F}_9$, $t = 2, m = 2$, $a = (1, 1)$, and $\eta \in \mathbb{F}_9^\times$ with $\mathrm{N}(\eta) = 2 \notin \langle \mathrm{N}(1) \rangle = \{1\}$, verifying all literal hypotheses while proving `¬ IsScatteredMultiLinearSet E (twistedLRSSystem σ a η)` and `¬ IsMSRD F (twistedLRSCode σ a γ η)` (specifically constructing a nonzero codeword of sum-rank weight $\le 2 < 3 = t m - 1$).
- **Repaired formulation**: `isScatteredMultiLinearSet_twistedLRSSystem` and `twistedLRSCode_isMSRD` (`TwistedLRS.lean`) assume `Function.Injective (fun i ↦ Algebra.norm F (a i))` (with the standing code-dimension condition `2 ≤ t * m` from Definition 2.2 made explicit in `twistedLRSCode_isMSRD`).
