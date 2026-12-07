# Formalization of `arXiv:2102.02544v3`: Decoding Reed–Solomon Codes by Solving a Bilinear System with a Gröbner Basis Approach

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All locations refer to `main.tex` (`arXiv:2102.02544v3`), where
propositions, facts, remarks, theorems, and lemmas share a single `[Th]` counter (`Proposition 1`,
`Fact 2`, `Proposition 3`, `Remark 4`, `Theorem 5`, `Lemma 6`, `Lemma 7`, `Lemma 8`), while
`Algorithm 1` uses the `algorithm` counter.

### 1. Stopping Criterion of Algorithm 1 (lines 323–335) and Proposition 3 (lines 404–409)

- **Source statement**: Algorithm 1 initializes $\mathcal{S}$ with the input system and repeats
  $\mathcal{S} \gets \mathrm{Pol}(\mathrm{EchelonForm}(\mathcal{M}^{\mathrm{acaulay}}_D(\mathcal{S})))$
  until $\dim_{\mathbb{F}_q} \mathcal{S}$ has not increased compared with the previous iterate, and
  Proposition 3 asserts that at $D = 2$ the output $\mathcal{I}_2$ of Algorithm 1 on the bilinear
  system Eq. (2) contains $\mathrm{coeff}(\Lambda(X) R^j(X) \bmod G(X), X^u)$ for all
  $j \in \llbracket 1, q_1 \rrbracket$ and $u \in \llbracket t + (k - 1)j + 1, n - 1 \rrbracket$.
- **Note**: When every input polynomial in $\mathcal{S}$ has total degree equal to $D$ (as holds for all $n$ generators of Eq. (2) at $D = 2$), the first Macaulay row-echelon pass multiplies only by the degree-$0$ monomial $1$, so $\dim_{\mathbb{F}_q} \mathrm{Pol}(\mathrm{EchelonForm}(\mathcal{M}_D(\mathcal{S}))) = \dim_{\mathbb{F}_q} \mathcal{S}$ even when linear combinations drop in degree to $1$. Stopping after that first pass omits degree-$\le D$ multiples of the newly uncovered degree-$1$ equations, breaking invariance under span-equivalent inputs and giving a counterexample to Proposition 3 whenever $q_1 \ge 2$.
- **Counterexamples (`erratum_algo_simpleGrobner` and `erratum_prop_sudan_naive_dgb`, `Counterexamples.lean`)**:
  1. Over $\mathbb{F}_7$ in three variables $(X_0, X_1, X_2)$ under `degRevLex` at $D = 2$, the span-equivalent lists
     $$\mathcal{S}_0 = [X_0^2 + X_1, X_0^2 + X_2] \quad\text{and}\quad \mathcal{S}'_0 = [X_0^2 + X_2, X_1 - X_2]$$
     span the same $2$-dimensional $\mathbb{F}_7$-subspace, yet the literal loop (`naiveRepeatUntilDGB`) stops after one pass on $\mathcal{S}_0$ with dimension $2$ and misses $X_0(X_1 - X_2)$, while including $X_0(X_1 - X_2)$ on $\mathcal{S}'_0$.
  2. On the $[7, 2]_7$ Reed–Solomon code with evaluation points $a_\ell = \ell$, message $P(X) = 0$, error positions $\mathcal{E} = \{1, 2, 3\}$ ($t = 3$, $q_1 = 3 \ge 2$), and received word $b = (0, 1, 1, 2, 0, 0, 0)$, the literal loop (`naiveRepeatUntilDGB`) at $D = 2$ stops after one pass and does not contain $\mathrm{coeff}(\Lambda(X) R^2(X) \bmod G(X), X^6)$ ($j = 2, u = 6$), whereas the fixed-point $D$-Gröbner span does.
- **Amended formalization**: `dGroebnerBasis` (`MacaulayAlgorithm.lean`) runs the dimension-monotone loop starting from `echelonPolys m D S` (`dGroebnerBasisLoop m D (echelonPolys m D S)`), guaranteeing a fixed point of $\mathrm{span} \circ \mathrm{Pol}(\mathrm{EchelonForm}(\mathcal{M}_D(-)))$ that is invariant under span-preserving input changes (`dGroebnerSpan_eq_of_span_eq`), closed under bounded-degree multiplication (`mul_mem_dGroebnerSpan`), and satisfies Proposition 3 (`mem_dGroebnerSpan_two_coeff_sudanPoly`), Lemma 8 (`coeffInIdeal_chiPoly_sub_and_high`), and Theorem 5 (`coeffInIdeal_chiPolyHigh`, `coeffInIdeal_chiPoly_mixed`).

### 2. Error-Evaluator Interpolation Formula (Eq. (8), line 456)

- **Source statement**: Eq. (8) states
  $$\Omega(a_i) = -e_i \quad \text{for all } i \in \llbracket 1, n \rrbracket \text{ with } e_i \neq 0,$$
  alongside $\Lambda(P - R) = \Omega G$ (Eq. (9), line 461), where $\Lambda(X) = \prod_{j \in \mathcal{E}}(X - a_j)$ and $G(X) = \prod_{j=1}^n(X - a_j)$.
- **Note**: Canceling $\Lambda(X)$ from $\Lambda(X)(P(X) - R(X)) = \Omega(X)G(X)$ yields
  $$P(X) - R(X) = \Omega(X) \prod_{j \notin \mathcal{E}} (X - a_j).$$
  Evaluating at $X = a_i$ for $i \in \mathcal{E}$ (where $R(a_i) = b_i$ and $b_i - P(a_i) = e_i$) gives $\Omega(a_i) \prod_{j \notin \mathcal{E}} (a_i - a_j) = -e_i$, so $\Omega(a_i)$ differs from $-e_i$ by the factor $\prod_{j \notin \mathcal{E}} (a_i - a_j)^{-1}$ whenever that product is not $1$. All subsequent results in Sections 3.2–4 use $\Omega = -(\Lambda R \div G)$ (Eq. (12)) and are unaffected.
- **Counterexample (`erratum_eq_interpolation`, `Counterexamples.lean`)**: Over $\mathbb{F}_7$ for the $[6, 2]_7$ Reed–Solomon code with $a_\ell = \ell$, message $P(X) = 2 + 3X$, single error position $\mathcal{E} = \{1\}$, and $e_1 = 1$, we have $\Lambda_{\mathcal{E}}(P - R) = \Omega G$ and $\prod_{j \notin \mathcal{E}}(a_1 - a_j) \equiv 3 \not\equiv 1 \pmod 7$, whence $\Omega(a_1) \neq -e_1$.
- **Amended formalization**: `eval_groundErrorEvaluator_mul_prod` and `eval_groundErrorEvaluator_mem` (`ErrorEvaluator.lean`) state $\Omega(a_i) \prod_{j \notin \mathcal{E}}(a_i - a_j) = -(b_i - P(a_i))$ and $\Omega(a_i) = -(b_i - P(a_i)) / \prod_{j \notin \mathcal{E}}(a_i - a_j)$.

### 3. Boundary Case $s = 0$ in Theorem 5 (lines 511–519) and Lemma 6 (line 535)

- **Source statement**: Theorem 5 states both $\chi(s, u)_H \in_{\mathrm{coef}} \mathcal{I}_{s+1}$ and $\chi(s, u)\chi(s', u') - \chi(s + s', u + u') \in_{\mathrm{coef}} \mathcal{I}_{s+s'+1}$ "for all nonnegative integers $s, s'$, $u \le q_s$, $u' \le q_{s'}$" (whereas its proof on line 641 restricts to "positive integers $s_1$ and $s_2$"), and Lemma 6 states $\chi(s, s) = (\Lambda R + \Omega G)^s$ without restricting $s \ge 1$.
- **Note**: At $s = 0$, the threshold $q_0 = \max\{u \in \mathbb{N} : u(k - 1) \le -1\}$ is undefined in $\mathbb{N}$ (empty set), and at $(s, u) = (0, 0)$ the `u ≥ s` branch of $\chi(s, u)$ (lines 505–508) evaluates the empty sum $\sum_{i=0}^{-1}$ modulo $G^0 = 1$, giving $\chi(0, 0) = 0 \neq 1 = (\Lambda R + \Omega G)^0$. Likewise, at $(s, s') = (0, 1)$ and $(u, u') = (0, 0)$,
  $$\chi(0, 0)\chi(1, 0) - \chi(1, 0) = -\Lambda,$$
  whose $X^t$-coefficient is $-1 \notin \mathcal{I}_2$ whenever the bilinear system is satisfiable.
- **Counterexample (`erratum_lem_chiss_and_th_main_zero`, `Counterexamples.lean`)**: On a $[4, 2]_7$ Reed–Solomon code with $P(X) = 1 + 2X$ and $t = 1$ nonzero error ($\mathcal{E} = \{1\}, e_1 = 3$), both $\chi(0, 0) \neq (\Lambda R + \Omega G)^0$ and $-\Lambda \notin_{\mathrm{coef}} \mathcal{I}_2$ hold.
- **Amended formalization**: `chiPoly_self` (`PowerDecoding.lean`) and `coeffInIdeal_chiPoly_sub_and_high`, `coeffInIdeal_chiPolyHigh`, `coeffInIdeal_chiPoly_mixed`, and `coeffInIdeal_chiPolyHigh_and_mixed` (`MainTheorem.lean`) require `1 ≤ s` (respectively `1 ≤ s₁` and `1 ≤ s₂`).

## Source & Attribution

- **Title**: *Decoding Reed-Solomon codes by solving a bilinear system with a Gröbner basis approach*
- **Author(s)**: Magali Bardet, Rocco Mora, Jean-Pierre Tillich
- **Copyright**: Copyright © 2021 Magali Bardet, Rocco Mora, Jean-Pierre Tillich (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.02544 (`arXiv:2102.02544v3`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- All mathematical definitions, algorithms, facts, remarks, lemmas, propositions, and theorems from Sections 1–4 of `main.tex` (`arXiv:2102.02544v3`) are formalized (`sorry`-free, using the compiled shared `[Th]` counter: `Proposition 1`, `Fact 2`, `Proposition 3`, `Remark 4`, `Theorem 5`, `Lemma 6`, `Lemma 7`, `Lemma 8`, plus `Algorithm 1`):
  - Bilinear decoding system, two-way decoding correspondence on canonical Reed–Solomon codes (`TauCeti.reedSolomonCode`), and linearized reformulation;
  - Graded monomial orders (`TauCeti.MonomialOrder.degRevLex`, `MonomialOrder.degLex`), Macaulay matrices (`macaulayMatrix`) and row reduction (`TauCeti.rowReduce`), reduced Gröbner bases `{X i - C (r i)}` of radical singleton-zero-locus ideals both over `AlgebraicClosure F` in general and directly over the ground field `F` for the bilinear Reed–Solomon system (`isReducedGroebnerBasis_bilinearSystem_of_isRadical_unique`), degree falls (`IsDegreeFall`), constructive $D$-Gröbner bases (`dGroebnerBasis`), and existence of a full Gröbner basis threshold $D$ (`exists_echelonPolys_isGroebnerBasis`, `exists_dGroebnerBasis_isGroebnerBasis`);
  - Key equation equivalence (`P Λ ≡ R Λ mod G`), Lagrange coefficient reconstruction (Fact 2, Proposition 1), direct linear equations, unique recovery up to $2t + k \le n$ (`unique_recovery_of_two_mul_add_le`), and degree-2 elimination up to Sudan's radius (Proposition 3, Remark 4);
  - Ground error evaluator `Ω`, divisibility `Λ_E (P - R) = Ω G`, corrected interpolation formula, Nielsen's power-decoding identities, symbolic `Ω` (with direct key-equation span and evaluation derivations) and `χ(s, u)`, Lemmas 6–8, and Theorem 5;
  - Section 4 quotient polynomials $\mathcal{M}_{s, u}$ (`mPoly`), congruence modulo $G^{s - 1}$, membership in $\mathcal{I}_{s+1}$, degree bounds, and error-locator-only variable dependence.
- **Empirical tables excluded**: Section 4 (lines 703–817, Tables 1–3) reports empirical Magma `v2.25-6` clock-cycle timings and matrix sizes for $[64, 27]_{64}$, $[256, 63]_{256}$, and $[37, 5]_{61}$ instances; those experimental benchmarks are outside the scope of algebraic theorem proving, while the algebraic definitions $\mathcal{M}_{s, u}$ and their ideal-membership properties in Section 4 are proved in full.
- **Conventions, formalization notes & intended-domain verification**: Coordinates $1 \le \ell \le n$ in `main.tex` are indexed `0`-based by `Fin n`, and the standing parameter bound $t + k \le n$ (under which $\deg(\Lambda P) < n = \deg G$) is stated explicitly where used. Three statement discrepancies in `arXiv:2102.02544v3` are repaired and paired with compiling counterexamples in [Counterexamples.lean](Papers/arxiv_2102_02544/Counterexamples.lean) (see `## Formalization Notes`). Explicit `[4, 2]_7` (`t = 1`, unique decoding and radical unique-solution reduced Gröbner basis), `[8, 3]_{11}` (`t = 3`, beyond unique decoding), and `[6, 3]_7` (`t = 3`, beyond Sudan's $D=2$ radius) regimes in [DecodingRegimes.lean](Papers/arxiv_2102_02544/DecodingRegimes.lean) verify joint satisfiability of all main theorem hypotheses.

## Module Inventory (`namespace Papers.arxiv_2102_02544`)

| Module | Contents | Source Sections |
|:--- |:--- |:--- |
| [BilinearSystem.lean](Papers/arxiv_2102_02544/BilinearSystem.lean) | Unknowns `Fin k ⊕ Fin t`, symbolic `P`, `Λ`, ground `Λ_E`, bilinear system, two-way decoding correspondence, linearized variables `z_s` | Sections 1–2 (Eq. (1), Eq. (2), Eq. (4)) |
| [MacaulayMatrix.lean](Papers/arxiv_2102_02544/MacaulayMatrix.lean) | `IsGradedMonomialOrder`, Macaulay matrices & echelon extraction, `IsDegreeFall`, reduced GB `{X i - C (r i)}` of radical singleton ideals | Section 2 |
| [MacaulayAlgorithm.lean](Papers/arxiv_2102_02544/MacaulayAlgorithm.lean) | Dimension-monotone `dGroebnerBasis`, span invariance, bounded-degree multiplication closure, full-GB threshold `D`, `coeffInIdeal`, `coeffTotalDegreeLE` | Sections 2 & 3.2 (Algorithm 1) |
| [KeyEquation.lean](Papers/arxiv_2102_02544/KeyEquation.lean) | Vanishing poly `G`, interpolant `R`, Fact 2 Lagrange reconstruction, Proposition 1 span/Gröbner equivalence, direct linear equations | Section 3.1 (Eq. (5)) |
| [SudanElimination.lean](Papers/arxiv_2102_02544/SudanElimination.lean) | Linearized elimination of `z_s`, unique recovery up to $2t + k \le n$, `sudanMaxPower` ($q_1$), `sudanPoly`, Remark 4, Proposition 3 | Sections 2 & 3.1 (Proposition 3, Remark 4) |
| [ErrorEvaluator.lean](Papers/arxiv_2102_02544/ErrorEvaluator.lean) | Ground error evaluator `Ω`, `Λ_E (P - R) = Ω G`, corrected `Ω(a_i)` evaluation, Nielsen's power-decoding identities | Section 3.2 (Eqs. (8)–(11)) |
| [SymbolicEvaluator.lean](Papers/arxiv_2102_02544/SymbolicEvaluator.lean) | Symbolic error evaluator `Ω` (`symbolicErrorEvaluator`), key-equation membership in key-equation span and `I₂`, evaluation derivation, `powerMaxIndex` ($q_s$) | Section 3.2 (Eq. (12)) |
| [PowerDecoding.lean](Papers/arxiv_2102_02544/PowerDecoding.lean) | Polynomials `chiPoly` ($\chi(s, u)$) and `chiPolyHigh`, closed form for `u < s`, total-degree/`λ_j`-only bounds, Lemma 6, Lemma 7 | Sections 3.2–3.3 (Lemma 6, Lemma 7) |
| [MainTheorem.lean](Papers/arxiv_2102_02544/MainTheorem.lean) | Lemma 8 (`coeffInIdeal_chiPoly_sub_and_high`), Theorem 5 (`coeffInIdeal_chiPolyHigh`, `coeffInIdeal_chiPoly_mixed`, `coeffInIdeal_chiPolyHigh_and_mixed`), total-degree & variable support | Sections 3.2–3.3 (Lemma 8, Theorem 5) |
| [QuotientIdentities.lean](Papers/arxiv_2102_02544/QuotientIdentities.lean) | Section 4 quotient polynomials `mPoly` ($\mathcal{M}_{s,u}$), congruence modulo $G^{s-1}$, membership in $\mathcal{I}_{s+1}$, degree & variable support | Section 4 ($\mathcal{M}_{s,u}$) |
| [DecodingRegimes.lean](Papers/arxiv_2102_02544/DecodingRegimes.lean) | Ground-field reduced GB theorem for the bilinear system, linearized `IsDegreeFall`, and `[4, 2]_7`, `[8, 3]_{11}`, `[6, 3]_7` Reed–Solomon decoding regimes | Sections 2–4 |
| [Counterexamples.lean](Papers/arxiv_2102_02544/Counterexamples.lean) | Compiling counterexamples (`naiveRepeatUntilDGB`, `erratum_algo_simpleGrobner`, `erratum_prop_sudan_naive_dgb`, `erratum_eq_interpolation`, `erratum_lem_chiss_and_th_main_zero`) | Formalization notes verification |
| [../arxiv-2102.02544.lean](Papers/arxiv_2102_02544/) | Umbrella module re-exporting all 12 submodules | Full paper |

## Paper-to-Lean Correspondence

| Source Reference (`main.tex`, `arXiv:2102.02544v3`) | Lean Declaration(s) |
|:--- |:--- |
| Eq. (1) (error locator) | `groundErrorLocator`, `errorLocatorVarPoly` |
| Eq. (2) & decoding equivalence | `bilinearSystemEq`, `bilinearSystemList`, `eval_bilinearSystemEq_eq_zero_of_decoding`, `decoding_of_eval_bilinearSystemEq_eq_zero` |
| Eq. (4), `z_s` elimination & unique recovery ($2t + k \le n$) | `linearizedProductVar`, `bilinearSystemEq_eq_linearized`, `linearized_elim_eq`, `linearized_elim_eq_of_poly`, `isDegreeFall_linearized_elim`, `unique_recovery_of_two_mul_add_le` |
| Sec. 2: graded orders, Macaulay matrices, degree falls | `IsGradedMonomialOrder`, `macaulayMatrix`, `echelonPolys`, `IsDegreeFall` |
| Sec. 2: reduced GB of radical unique-solution ideal | `ideal_eq_span_X_sub_C_of_isRadical_zeroLocus_algebraicClosure`, `isReducedGroebnerBasis_of_isRadical_zeroLocus_algebraicClosure`, `isReducedGroebnerBasis_bilinearSystem_of_isRadical_unique` |
| Algorithm 1 & full-GB `D` | `dGroebnerBasis`, `dGroebnerSpan`, `mul_mem_dGroebnerSpan`, `dGroebnerSpan_eq_of_span_eq`, `exists_echelonPolys_isGroebnerBasis`, `exists_dGroebnerBasis_isGroebnerBasis` |
| Eq. (5), Proposition 1 & Fact 2 | `supportVanishingPoly`, `lagrangeInterpPoly`, `lagrange_coeff_expansion`, `keyEquationList`, `span_keyEquationList_eq`, `dGroebnerSpan_keyEquationList_eq` |
| Sec. 3.1: direct linear equations ($d \ge t + k - 1$) | `coeff_keyEquationRemPoly_of_add_le`, `coeff_keyEquationRemPoly_top` |
| Proposition 3 & Remark 4 | `sudanMaxPower`, `sudanPoly`, `coeffTotalDegreeLE_sudanPoly`, `vars_coeff_sudanPoly_subset`, `mem_dGroebnerSpan_two_coeff_sudanPoly` |
| Eq. (9), Eq. (8) (repaired) | `groundErrorEvaluator`, `degree_groundErrorEvaluator_lt`, `groundErrorEvaluator_mul_supportVanishingPoly`, `eval_groundErrorEvaluator_mul_prod`, `eval_groundErrorEvaluator_mem` |
| Eq. (10), Eq. (11) (Nielsen) | `nielsen_identity_lt`, `nielsen_identity_mod_ge` |
| Eq. (12), $q_s$, $\chi(s, u)$, $\chi(s, u)_H$ | `symbolicErrorEvaluator`, `degree_symbolicErrorEvaluator_lt`, `coeffInIdeal_keyEquation_sub_symbolicErrorEvaluator_span`, `symbolicErrorEvaluator_mul_supportVanishingPoly_of_eval_eq_zero`, `powerMaxIndex`, `chiPoly`, `chiPoly_eq_mul_of_lt`, `chiPolyHigh`, `coeffTotalDegreeLE_chiPoly`, `vars_coeff_chiPoly_subset` |
| Lemma 6 | `chiPoly_self` (with `1 ≤ s`) |
| Lemma 7 | `chiPoly_mul_messagePoly_sub_succ_of_lt`, `chiPoly_mul_messagePoly_sub_succ_mod_of_ge` |
| Lemma 8 | `coeffInIdeal_chiPoly_sub_and_high` |
| Theorem 5 | `coeffInIdeal_chiPolyHigh`, `coeffInIdeal_chiPoly_mixed`, `coeffInIdeal_chiPolyHigh_and_mixed`, `coeffTotalDegreeLE_chiPoly_mixed`, `vars_coeff_chiPoly_mixed_subset` |
| Sec. 4 quotient polynomials $\mathcal{M}_{s,u}$ | `mPoly`, `chiPoly_mul_chiPoly_one_zero_mod_eq`, `chiPoly_mul_chiPoly_one_zero_sub_eq_mPoly_mul`, `coeffInIdeal_mPoly`, `coeffTotalDegreeLE_mPoly`, `vars_coeff_mPoly_subset` |
| Joint intended-domain regimes | `rs42_unique_and_radical_groebner_regime`, `rs83_beyond_unique_regime`, `rs63_beyond_sudan_regime` |
