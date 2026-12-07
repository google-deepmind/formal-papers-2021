# Formalization of *The Polynomial Profile of Distance Games on Paths and Cycles* (`arXiv:2111.09349v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Svenja Huntemann and Lexi A. Nash, *The Polynomial Profile of Distance Games on Paths and Cycles* (`arXiv:2111.09349v1`, `Paperv2.tex`), built on canonical `Mathlib` and `PaperLib` graph/polynomial/power-series carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero extra axioms and zero `sorry`. All formalized definitions, examples, propositions, theorems, generating functions, and tables are proved in `namespace Papers.arxiv_2111_09349`, and the paper's complete bipartite recurrence conjecture (`Conjecture` `\ref{ConjBipartite}`) is also proved unconditionally.

Minor typographical and sign discrepancies identified in the source preprint are documented with formal counterexamples and adjusted formulations in `## Formalization Notes`.

## Formalization Notes

The notes below record minor typographical and sign discrepancies identified while formalizing Svenja Huntemann and Lexi A. Nash, *The Polynomial Profile of Distance Games on Paths and Cycles* (`arXiv:2111.09349v1`, `Paperv2.tex`). Every affected formula has a clean adjusted formulation established in `namespace Papers.arxiv_2111_09349` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Index Transposition in Polynomial Profile Definition (`Paperv2.tex:157`)

- **Preprint text**: Section 2 defines $P_{G,B}(x,y) = \sum_{k=0}^n \sum_{j=0}^k f_{j,k-j} x^j y^{k-j}$ "where $f_{j,j-k}$ is the number of position with $j$ Left pieces and $k-j$ Right pieces."
- **Note**: In the prose, $f_{j,j-k}$ transposes $k - j$ to $j - k$; the displayed formula and surrounding verbal explanation ("$j$ Left pieces and $k-j$ Right pieces") intend $f_{j,k-j}$.
- **Formalization**: `Papers.arxiv_2111_09349.polynomialProfile_eq_double_sum` (`Defs.lean`) uses `countPositions G B j (k - j)`, matching the displayed formula and combinatorial description.

### 2. Sign Typo in Quoted `Snort` Path Generating Function (`Paperv2.tex:307`)

- **Preprint text**: Section 3 quotes from Brown et al.:
  $$GF_{\mathrm{Snort}}(x,y,t) = \frac{1 - xyt^2}{1 - (xt + yt + xyt^2 + t(1 - xyt^2))}.$$
- **Note**: Inside the subtracted parenthesis in the denominator, `+ xyt^2` has the opposite sign from the correct recurrence; it should be `- xyt^2` (giving $P_n = (1 + x + y) P_{n-1} - xy P_{n-2} - xy P_{n-3}$ rather than $+ xy P_{n-2}$). Clearing the denominator and evaluating at $x = y = 1$ yields a `t^2` coefficient of $-3 \neq -1$.
- **Lean 4 counterexample and formalization**:
  - Refuted in `Papers.arxiv_2111_09349.snort_path_gf_paper_ne` (`PathsEnCis.lean`).
  - Amended in `Papers.arxiv_2111_09349.snort_path_gf` and `Papers.arxiv_2111_09349.snort_path_profile_rec`.

### 3. Exponent Typo in `EnCis(k)` Proof Display (`Paperv2.tex:404`)

- **Preprint text**: The concluding display of the proof of the second Proposition in Section 3.1 writes $t^{k=1}$ in the numerator of $GF_{\mathrm{EnCis}(k)}(1,1,t)$ (and drops a closing parenthesis in the denominator).
- **Note**: This is a keyboard typo for $t^{k+1}$; the Proposition statement itself (`Paperv2.tex:375`) prints the correct exponent $t^{k+1}$.
- **Formalization**: `Papers.arxiv_2111_09349.enCis_path_total_gf` (`PathsEnCis.lean`) proves the exact generating function with $t^{k+1}$.

### 4. Missing `+`, Grouping Parentheses, and Index Typo in `EnSnort(k)` Generating Functions (`Paperv2.tex:414–421, 431–432, 456`)

- **Preprint text**:
  - `Paperv2.tex:431–432` (`EnSnort(2)` example) prints denominator $1 - \bigl(\frac{xt}{1-xt-xt^2}\frac{yt}{1-yt-yt^2}\bigr)\bigl(\frac{t^2}{1-t}\bigr)$ (adjacent fractions multiplied instead of added) and writes $+\epsilon$ instead of $+1$ in the rightmost algebraic factor.
  - `Paperv2.tex:456` (`EnSnort(k)` Proposition) prints denominator $1 - \frac{xt}{1-\sum_{i=1}^k xt^i} + \frac{yt}{1-\sum_{i=1}^k yt^i}\bigl(\frac{t^k}{1-t}\bigr)$, omitting grouping parentheses around the two block sums.
  - `Paperv2.tex:414–421` also writes $S_B^k$ / $E^k$ in the regular-expression shorthand where $E^{k-1}$ matches the algebraic denominators and `Paperv2.tex:426` prints `|` before `EE^*`.
- **Note**:
  - Without `+` in the `EnSnort(2)` denominator, setting $y = 0$ collapses the second denominator factor to $1$ and miscounts the $t^3$ coefficient by missing $x$ (and similarly $y$ at $x = 0$).
  - Without parentheses around the sum of the two blocks in the general `EnSnort(k)` denominator, the fraction reads as $1 - \mathrm{block}_X + \mathrm{block}_Y \cdot \frac{t^k}{1-t}$, which makes the $t^1$ coefficient $1 + 2x + y \neq 1 + x + y$ for every $k \ge 1$.
- **Lean 4 counterexample and formalization**:
  - Refuted in `Papers.arxiv_2111_09349.enSnort2_path_gf_literal_false` (`k = 2`) and `Papers.arxiv_2111_09349.enSnort_path_gf_literal_false` (all $k \ge 1$) (`PathsEnSnort.lean`).
  - Amended in `Papers.arxiv_2111_09349.enSnort2_path_gf` and `Papers.arxiv_2111_09349.enSnort_path_gf`.

### 5. `n = 2` Univariate Entry in `Tab:initialCis2` (`Paperv2.tex:486`)

- **Preprint text**: Table `Tab:initialCis2` lists $P_{\mathrm{Cis}_2, P_2}(x,y) = 1 + 2x + 2y + x^2 + y^2 + 2xy$ and $P_{\mathrm{Cis}_2, P_2}(1) = 9$, while the middle column prints $P_{\mathrm{Cis}_2, P_2}(x) = 1 + 4x + 3x^2$.
- **Note**: Evaluating $P_{\mathrm{Cis}_2, P_2}(x,y)$ at $x = y$ yields $1 + 4x + 4x^2$ (consistent with $1 + 4 + 4 = 9$), not $1 + 4x + 3x^2$ (whose coefficients sum to $8$).
- **Lean 4 counterexample and formalization**:
  - Refuted in `Papers.arxiv_2111_09349.cis2_path_2_univariate_literal_false` (`PathsCis2.lean`).
  - Repaired value proved in `Papers.arxiv_2111_09349.cis2_path_2_univariate`.

### 6. Path Index Typo in `Cis` Cycle Recurrence and Proof Shift (`Paperv2.tex:534, 550, 558`)

- **Preprint text**: The first Proposition in Section 4.1 (`Paperv2.tex:534`) states:
  $$P_{\mathrm{Cis}, C_n}(x,y) = P_{\mathrm{Cis}, P_{n-1}}(x,y) + (x + y) P_{\mathrm{Cis}, P_{n-2}}(x,y) \quad (n \ge 4),$$
  followed by total positions $2^n + (-1)^n$ (`Paperv2.tex:536`). Inside the proof (`Paperv2.tex:550, 558`), the total path formula is quoted as $(2^n - (-1)^n)/3$ rather than $(2^{n+2} - (-1)^{n+2})/3$, leading to $2^{n-2} + (-1)^n$.
- **Note**: As derived in the proof itself (`Paperv2.tex:542, 546`), colouring $v_0$ removes $v_0, v_1, v_{n-1}$, leaving $P_{n-3}$ rather than $P_{n-2}$. At $n = 4$ and $x = y = 1$, $P_{\mathrm{Cis}, C_4}(1) = 17$, whereas $P_{\mathrm{Cis}, P_3}(1) + 2 P_{\mathrm{Cis}, P_2}(1) = 11 + 2 \cdot 5 = 21$. Using the true path closed form $3 P_{\mathrm{Cis}, P_m}(1) = 2^{m+2} - (-1)^{m+2}$ confirms that the stated total count $2^n + (-1)^n$ (`Paperv2.tex:536`) is exact for all $n \ge 4$.
- **Lean 4 counterexample and formalization**:
  - Refuted at $n = 4$ in `Papers.arxiv_2111_09349.cis_cycle_4_rec_literal_false` (`Cycles.lean`).
  - Repaired recurrence and exact total count proved in `Papers.arxiv_2111_09349.cis_cycle_refinedProfile_rec` ($n \ge 3$), `Papers.arxiv_2111_09349.cis_cycle_profile_rec` ($n \ge 4$), and `Papers.arxiv_2111_09349.cis_cycle_total_eq` ($n \ge 4$).

### 7. Numerator Exponent Typo in `Cis` Cycle Generating Function (`Paperv2.tex:567`)

- **Preprint text**: The second Proposition in Section 4.1 (`Paperv2.tex:567`) prints
  $$GF_{\mathrm{Cis}, C_n}(1, x, y, t) = \frac{1 + x^2 t^2 + y^2 t^2}{1 - t - xt^2 - yt^2}.$$
- **Note**: As shown in the proof (`Paperv2.tex:613–615`), the numerator before setting $e = 1$ is $1 + xet^2 + yet^2$, which specializes to $1 + xt^2 + yt^2$ rather than $1 + x^2 t^2 + y^2 t^2$. At $n = 4$ and $x = y = 2$, the actual $t^4$ coefficient is $49$, whereas the printed numerator gives $69$. Additionally, at $n = 1$ the loopless simple cycle graph `SimpleGraph.cycleGraph 1` has $P_{\mathrm{Cis}, C_1}(x, y) = 1 + x + y$, whereas the generating function has $t^1$ coefficient $1$ (corresponding to a vertex with a self-loop); for $n = 0$ and all $n \ge 2$ the repaired generating function matches `SimpleGraph.cycleGraph n` exactly.
- **Lean 4 counterexample and formalization**:
  - Refuted at $n = 4$ in `Papers.arxiv_2111_09349.cis_cycle_gf_literal_false` (`Cycles.lean`).
  - Repaired coefficient-wise identities for `n = 0 ∨ 2 ≤ n` proved in `Papers.arxiv_2111_09349.cis_cycle_refinedGF_coeff`, `Papers.arxiv_2111_09349.cis_cycle_gf_coeff`, and `Papers.arxiv_2111_09349.cis_cycle_total_gf_coeff`.

### 8. Proof-Body Typos in `Col` Cycle Recurrence (`Paperv2.tex:636–637, 654`)

- **Preprint text**: In the proof of Proposition `col(1)` (`Paperv2.tex:627`), Cases 2 and 3 (`Paperv2.tex:636–637`) state that $v_1$ and $v_{n-1}$ are "necessarily the same colour as $v_0$", and the concluding display (`Paperv2.tex:654`) writes $2 P_{\mathrm{Col}, C_{n-4}}(1)$ in place of $2 P_{\mathrm{Col}, P_{n-4}}(1)$.
- **Note**: In `Col`, adjacent vertices cannot share a colour, so coloured neighbours of $v_0$ must take the opposite colour; moreover, the Proposition statement at `Paperv2.tex:627` (and the `Snort` companion at `Paperv2.tex:659`) correctly writes $2 P_{\mathrm{Col}, P_{n-4}}(1)$. Evaluating at $n = 7$ yields $477$ from the Proposition statement versus $469$ with $C_3$ in place of $P_3$.
- **Formalization**: `Papers.arxiv_2111_09349.col_cycle_total_rec` and `Papers.arxiv_2111_09349.snort_cycle_total_rec` prove the exact statements (`Cycles.lean`), and `Papers.arxiv_2111_09349.col_cycle_7_proof_typo_ne` records the $n = 7$ distinction ($477 \neq 469$).

## Source & Attribution

- **Title**: *The Polynomial Profile of Distance Games on Paths and Cycles*
- **Author(s)**: Svenja Huntemann, Lexi A. Nash
- **Copyright**: Copyright © 2021 Svenja Huntemann, Lexi A. Nash (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.09349 (`arXiv:2111.09349v1`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Canonical carriers**: Boards and distances use Mathlib's `SimpleGraph`, `SimpleGraph.edist`, `SimpleGraph.pathGraph`, `SimpleGraph.cycleGraph`, and `completeBipartiteGraph`. Univariate profiles and total counts are connected to `SimpleGraph.independencePolynomial` and `SimpleGraph.merrifieldSimmonsIndex` from `PaperLib.Combinatorics.Domination.Basic`. Generating functions use `PowerSeries (MvPolynomial Player ℤ)`, `PowerSeries (MvPolynomial (Option Player) ℤ)`, and `PowerSeries ℤ`.
- **Conjecture resolved unconditionally**: Section 4.3's conjectured recurrence for `Col` and `Snort` on complete bipartite graphs $K_{m,n}$ is proved directly from the exact closed form with $c_m = 2(3^m - 2^{m+1} + 1)$ (`col_completeBipartite_rec`, `snort_completeBipartite_rec`).

## Module Map

- [`../arxiv-2111.09349.lean`](Papers/arxiv_2111_09349/): Root umbrella importing all seven modules below.
- [`Defs.lean`](Papers/arxiv_2111_09349/Defs.lean): Section 2 core definitions (`Player`, `DistanceGame`, `colGame`, `snortGame`, `cisGame`, `enColGame`, `enSnortGame`, `enCisGame`, `cis2Game`, `IsLegalPosition`, `IsLegalColoring`, `countPositions`, `polynomialProfile`, `univariateProfile`, `totalPositions`, `alternatingProfile`, `refinedProfile`, `profileGF`, `refinedProfileGF`, `totalGF`, `auxiliaryBoard`), graph-isomorphism invariance (`Iso.*`), independence-polynomial / Merrifield–Simmons equivalences, and sanity witnesses.
- [`GraphDist.lean`](Papers/arxiv_2111_09349/GraphDist.lean): Extended-distance (`edist`) and legal-coloring characterizations on `SimpleGraph.pathGraph n`, `SimpleGraph.cycleGraph n`, and `completeBipartiteGraph V W`, plus vertex-splitting weight identities.
- [`PathsEnCis.lean`](Papers/arxiv_2111_09349/PathsEnCis.lean): Section 3.1 (`enCis_path_refinedProfile_le`, `enCis_path_profile_le`, `enCis_path_total_le`, `enCis_path_refinedProfile_rec`, `enCis_path_profile_rec`, `enCis_path_total_rec`, `enCis_path_refinedGF`, `enCis_path_gf`, `enCis_path_total_gf`) and Section 3 background generating functions and recurrences (`cis_path_gf`, `cis_path_total_gf`, `cis_path_total_eq`, `col_path_gf`, `col_path_profile_rec`, `snort_path_gf`, `snort_path_profile_rec`, and `snort_path_gf_paper_ne`).
- [`PathsEnSnort.lean`](Papers/arxiv_2111_09349/PathsEnSnort.lean): Section 3.2 (`enSnort_path_profile_le`, `enSnort_path_univariate_le`, `enSnort_path_total_le`, Table `Tab:initialEnsnort` entries `enSnort2_path_{0,1,2,3}_{profile,univariate,total}`, formal disproofs `enSnort2_path_gf_literal_false` and `enSnort_path_gf_literal_false`, and sharp repaired generating functions `enSnort2_path_gf` and `enSnort_path_gf`).
- [`PathsCis2.lean`](Papers/arxiv_2111_09349/PathsCis2.lean): Section 3.3 (`cis2_path_{0,1,2,3}_{refined,profile,univariate,total}` for Table `Tab:initialCis2`, `cis2_path_2_univariate_literal_false`, recurrences `cis2_path_{refinedProfile,profile,total}_rec` for `n ≥ 4`, and generating functions `cis2_path_{refinedGF,gf,total_gf}`).
- [`Cycles.lean`](Papers/arxiv_2111_09349/Cycles.lean): Sections 4.1–4.2 (`cis_cycle_refinedProfile_rec`, `cis_cycle_profile_rec`, `cis_cycle_4_rec_literal_false`, `cis_cycle_total_eq`, coefficient-wise generating functions `cis_cycle_{refinedGF,gf,total_gf}_coeff` for `n = 0 ∨ 2 ≤ n`, `cis_cycle_gf_literal_false`, cycle total recurrences `col_cycle_total_rec` and `snort_cycle_total_rec` for `n ≥ 4`, concrete values `col_cycle_total_4_5_6` / `snort_cycle_total_4_5_6`, and `col_cycle_7_proof_typo_ne`).
- [`BipartiteAndExamples.lean`](Papers/arxiv_2111_09349/BipartiteAndExamples.lean): Section 2 examples (`cis_path4_one_one_positions`, `cis_path4_one_one_count`, `cis_path4_{profile,univariate,total,alternating}` for Figure `\ref{6xy}`, `auxiliaryBoard_{col,snort}_cycle4_adj_iff`, `col_cycle4_profile`, `snort_cycle4_profile` for Figures `\ref{colC4}` and `\ref{snortC4}`) and Section 4.3 (`col_eq_snort_{univariate,total}_of_isBipartite` for Theorem `\ref{doppelganger}`, `{snort,col,cis}_completeBipartite_{profile,total}`, `{snort,col,cis}_star_total`, `bipartiteRecConst`, `bipartiteRecConst_vals`, `{col,snort}_completeBipartite_rec`, and `tab_kmnSnortCol_samples`).
