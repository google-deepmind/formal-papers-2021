# A Blurred View of Van der Waerden Type Theorems (`arXiv:2102.04651`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vojtech Rödl and Marcelo Sales, *A blurred view of Van der Waerden type
theorems*, `arXiv:2102.04651` (`arXiv:2102.04651v2`, 2021-11-26; *Combinatorics, Probability and
Computing*, DOI: https://doi.org/10.1017/s0963548321000535).

All definitions, intermediate lemmas, propositions, corollaries, and main theorems of
`FuzzyAP_k.tex` (`arXiv:2102.04651v2`) are formalized inside
`namespace Papers.arxiv_2102_04651` and verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no external axioms or open-conjecture hypotheses.

## Source & Attribution

- **Title**: *A blurred view of Van der Waerden type theorems*
- **Author(s)**: Vojtech Rödl, Marcelo Sales
- **Copyright**: Copyright © 2021 Vojtech Rödl, Marcelo Sales (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.04651 (`arXiv:2102.04651`, version `arXiv:2102.04651v2`);
  DOI: https://doi.org/10.1017/s0963548321000535; *Combinatorics, Probability and Computing*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the accompanying
  [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization
  adapted from the source preprint. No endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Mathematical Summary

For $\varepsilon > 0$ and integers $k, r, m, N \ge 1$:
- An **$\varepsilon$-approximate arithmetic progression** $\mathrm{AP}_k(\varepsilon)$ is a
  $k$-element subset $X = \{x_0, \dots, x_{k-1}\} \subseteq [N]$ admitting $a \in \mathbb{R}$ and
  $d > 0$ with $|x_i - (a + i d)| < \varepsilon d$ for all $0 \le i < k$. The **blurred Van der
  Waerden number** $W_\varepsilon(k, r)$ is the least $N$ such that every $r$-coloring of $[N]$
  contains a monochromatic $\mathrm{AP}_k(\varepsilon)$.
  Theorem 1.3 (`approxVanDerWaerden_bounds`) proves that for every $r \ge 1$, there exist
  $\varepsilon_0, c_r > 0$ such that whenever $0 < \varepsilon \le \varepsilon_0$ and
  $k \ge 2^r r! \varepsilon^{-1} \log^r(1/(5\varepsilon))$,
  $$c_r \frac{k^r}{\varepsilon^{r-1} (\log(1/\varepsilon))^{\binom{r+1}{2}-1}}
    \le W_\varepsilon(k, r) \le \frac{2 k^r}{\varepsilon^{r-1}}.$$
- An **$\varepsilon$-approximate $m$-dimensional cube** $C_\varepsilon(m, k)$ is a $k^m$-element
  subset $X = \{x_{\vec{v}} : \vec{v} \in \{0, \dots, k-1\}^m\} \subseteq [N]^m$ admitting
  $\vec{a} \in \mathbb{R}^m$ and $d > 0$ with
  $\|x_{\vec{v}} - (\vec{a} + d\vec{v})\|_2 < \varepsilon d$ for all $\vec{v}$. Denoting by
  $f_\varepsilon(N, m, k)$ the maximum size of a $C_\varepsilon(m, k)$-free subset of $[N]^m$,
  Theorem 1.7 (`approxCubeFreeNumber_bounds`) proves that for every $k \ge 3$, there exist
  constants $c_1, c_2 > 0$ depending only on $k$ and $m$ such that for every
  $0 < \varepsilon < 1/125$, there exists $N_0 = N_0(k, \varepsilon) \ge 1$ (uniform in $m$)
  such that for all $m \ge 1$, all $N \ge N_0$, and $\ell = \lceil \log_2 k \rceil$,
  $$N^{m - c_1 (\log(1/\varepsilon))^{1/\ell - 1}}
    \le f_\varepsilon(N, m, k)
    \le N^{m - c_2 (\log(1/\varepsilon))^{-1}}.$$

## Module Map

### Paper Modules (`Papers/arxiv_2102_04651/`)

- `Papers/arxiv_2102_04651/Defs.lean`: discrete boxes `boxFinset`, `IsApproxArithProg`,
  `HasApproxArithProg`, `HasMonoApproxArithProg`, strict-ordering and interval-slice lemmas,
  $\{1, 3, 6\}$ witnesses, classical Van der Waerden (`vanDerWaerden_thm`), and
  `approxVanDerWaerden`.
- `Papers/arxiv_2102_04651/CubeDefs.lean`: Euclidean grid embedding `natVecToEuclidean`,
  `IsApproxCube`, `HasApproxCube`, axis-line projection to `IsApproxArithProg`, perturbed $2 \times
  2$ square witness, classical Szemerédi (`szemeredi_thm`) and Furstenberg–Katznelson
  (`furstenberg_katznelson_thm`) theorems, `cubeFreeNumber`, and `approxCubeFreeNumber`.
- `Papers/arxiv_2102_04651/AlternateLabeling.lean`: $r$-iterated base-$t$ blow-ups
  `blowupArithProgSet`, upper bound `approxVanDerWaerden_upper_bound`, $(r - 1, 1; D)$-alternate
  labelings (`IsAlternateLabelingReal`, `IsAlternateLabelingNat`), transversal length bound
  (`length_le_of_alternateLabeling_transversal`), $D$-block concentration
  (`exists_dBlock_inter_card_ge`), two-color warmup (`not_hasMonoApproxArithProg_two_warmup`), and
  Chebyshev $\psi(x)$ / least-common-multiple bounds (`exists_abs_chebyshev_psi_sub_lt`,
  `exists_exp_le_lcm_upper_half`).
- `Papers/arxiv_2102_04651/LowerBoundDefs.lean`: four-level interval partition ($Y_i$, $Y_{i,j}$,
  $Z_u^{i,j}$, $Z_{u,v}^{i,j}$), inductive $r$-coloring `inductiveColoring`, block pullback
  freeness (`not_hasMonoApproxArithProg_intervalZuv`), and shifted alternate-labeling construction
  (`exists_alternateLabelingNat_on_intervalYij`).
- `Papers/arxiv_2102_04651/InductiveScales.lean`: integer scale parameters (`inductiveSHalf`,
  `inductiveW`, `inductiveT`, `inductiveK0`, `inductiveM0`) and inductive binomial-exponent bound
  propagation (`exists_inductive_scales`).
- `Papers/arxiv_2102_04651/LargeProportion.lean`: non-resonance index existence
  (`exists_index_far_from_multiples`), large-proportion interval concentration
  (`exists_intervalYij_inter_card_ge`), and inductive coloring step
  (`not_hasMonoApproxArithProg_inductiveColoring`).
- `Papers/arxiv_2102_04651/ApproxVanDerWaerden.lean`: inductive lower-bound coloring theorem
  (`exists_coloring_no_approxArithProg_lower_bound`), main blurred Van der Waerden theorem
  (`approxVanDerWaerden_bounds`), and multicolor witness (`approxVanDerWaerden_bounds_nonvacuous`).
- `Papers/arxiv_2102_04651/GapRigidity.lean`: consecutive-gap ratio bound $|(x_{j+1}-x_j)/(x_{i+1}-x_i) - 1| < 5\varepsilon$ (`abs_sub_div_sub_one_lt_of_strictMono_mem`).
- `Papers/arxiv_2102_04651/ApproxSzemerediLower.lean`: Rankin progression-free specialization
  (`rankin_cubeFreeNumber_one_lt`), one-dimensional $\mathrm{AP}_k(\varepsilon)$-free construction
  (`exists_no_approxArithProg_rankin_lower`), and $m$-dimensional product lift
  (`exists_no_approxCube_rankin_lower`, `approxCubeFreeNumber_rankin_lower`).
- `Papers/arxiv_2102_04651/BlowupCube.lean`: $m$-dimensional cube blow-up `blowupCubeSet`, density
  forcing (`hasApproxCube_of_density_blowupCubeSet`), container upper bound
  (`exists_dense_approxCube_container`), and boundary counterexamples.
- `Papers/arxiv_2102_04651/ApproxSzemerediUpper.lean`: grid translation averaging
  (`exists_translate_inter_card_ge`) and upper density threshold (`hasApproxCube_of_rpow_lt_card_of_le`,
  `hasApproxCube_of_rpow_lt_card`).
- `Papers/arxiv_2102_04651/ApproxSzemeredi.lean`: upper bound (`approxCubeFreeNumber_upper_of_le`,
  `approxCubeFreeNumber_upper`), two-sided bounds on $f_\varepsilon(N, m, k)$
  (`approxCubeFreeNumber_bounds`), and multidimensional witness
  (`approxCubeFreeNumber_bounds_nonvacuous`).

### Shared Prerequisite Modules (`PaperLib/`)

- `PaperLib/Combinatorics/Additive/RankinProgressionFree.lean`: Behrend–Rankin sphere-slicing
  construction of $k$-term progression-free subsets of $[N]$ of size at least
  $N \exp(-c (\log N)^{1/\lceil\log_2 k\rceil})$.
- `PaperLib/Combinatorics/HypergraphRegularity/CubeSzemeredi.lean`: homothetic lattice cubes
  `Finset.HasHomotheticCube`, multidimensional Furstenberg–Katznelson density theorem via
  Loeb-space hypergraph simplex removal (`HypergraphRegularity.Loeb.simplex_removal_fin`,
  `Finset.furstenberg_katznelson_cube`), and one-dimensional Szemerédi specialization
  (`Nat.szemeredi_arithProg_of_cube`).

## Source Correspondence

| Source item (`FuzzyAP_k.tex`) | Lean declaration (`Papers.arxiv_2102_04651`) |
| --- | --- |
| Theorem 1.1 | `vanDerWaerden_thm` |
| Definition 1.2 | `IsApproxArithProg`, `approxVanDerWaerden` |
| Theorem 1.3 | `approxVanDerWaerden_bounds` |
| Theorem 1.4 | `szemeredi_thm` |
| Theorem 1.5 | `furstenberg_katznelson_thm` |
| Definition 1.6 | `IsApproxCube`, `approxCubeFreeNumber` |
| Theorem 1.7 | `approxCubeFreeNumber_bounds` |
| Proposition 2.1 | `hasMonoApproxArithProg_blowupArithProgSet` |
| Lemma 2.2 | `length_le_of_alternateLabeling_transversal` |
| Proposition 2.3 | `exists_dBlock_inter_card_ge` |
| Theorem 2.4 | `exists_abs_chebyshev_psi_sub_lt` |
| Theorem 2.5 | `exists_coloring_no_approxArithProg_lower_bound` |
| Proposition 2.6 | `exists_index_far_from_multiples` |
| Proposition 2.7 | `exists_intervalYij_inter_card_ge` |
| Equation (11) | `rankin_cubeFreeNumber_one_lt` |
| Proposition 3.1 | `abs_sub_div_sub_one_lt_of_strictMono_mem` |
| Lemma 3.2 | `exists_no_approxArithProg_rankin_lower` |
| Corollary 3.3 (Section 3.1) | `exists_no_approxCube_rankin_lower` |
| Lemma 3.4 | `exists_dense_approxCube_container` |
| Proposition 3.5 | `hasApproxCube_of_density_blowupCubeSet` |
| Lemma 3.6 | `exists_translate_inter_card_ge` |
| Proposition 3.7 (Section 3.2) | `hasApproxCube_of_rpow_lt_card_of_le`, `hasApproxCube_of_rpow_lt_card` |

## Formalization Notes

Source audited: Vojtech Rödl and Marcelo Sales, *A blurred view of Van der Waerden type theorems*,
`arXiv:2102.04651` (`arXiv:2102.04651v2`, 2021-11-26; *Combinatorics, Probability and Computing*,
DOI `10.1017/s0963548321000535`), compiled file `FuzzyAP_k.tex`.

All main theorems of the paper (Theorem 1.1, Theorem 1.3, Theorem 1.4, Theorem 1.5, and
Theorem 1.7) hold as stated under standard Lean axioms. Below we record three statement-level
domain omissions in the auxiliary lemmas of Section 3.2 (Upper bound), each verified with a
compiling Lean 4 counterexample on genuine grid carriers and paired with the repaired lemma used in
the proof of Theorem 1.7, together with two tacit domain guards made explicit in Lean.

---

### 1. Lemma 3.4: Container Upper Bound (`FuzzyAP_k.tex` lines 785–787)

- **Compiled statement**: Given positive real numbers $\alpha, \varepsilon > 0$ and integers
  $m \ge 1$ and $k \ge 3$, there exists
  $N_0 := N_0(\alpha, \varepsilon, m, k) \le (k\sqrt{m}/\varepsilon)^{2 k^m \log(1/\alpha)}$ and a
  subset $A \subseteq [N_0]^m$ (printed as $A \subseteq [N]^m$ in line 786, and $A \subseteq [N_0]^m$
  in line 847) such that every $X \subseteq A$ with $|X| \ge \alpha |A|$ contains a
  $C_\varepsilon(m, k)$.
- **Discrepancy**: Even within the standing parameter regime $m \ge 1$, $k \ge 3$, and
  $0 < \varepsilon < 1/125$ of Theorem 1.7, allowing $\alpha \in (0, 1)$ arbitrarily close to $1$
  causes $\log(1/\alpha) \to 0^+$, so $(k\sqrt{m}/\varepsilon)^{2 k^m \log(1/\alpha)} < 2$, forcing
  $N_0 \le 1$; on $[N_0]^1 \subseteq \{1\}$, no subset $A$ can force a $3$-point configuration
  $C_\varepsilon(1, 3)$. Similarly, without an upper bound on $\varepsilon$, taking
  $\varepsilon > k\sqrt{m}$ makes $(k\sqrt{m}/\varepsilon)^{2 k^m \log(1/\alpha)} < 1$, forcing
  $N_0 = 0$.
- **Lean counterexamples**:
  - `Papers.arxiv_2102_04651.not_upperSzemeredi_alpha_near_one_erratum`
    (`Papers/arxiv_2102_04651/BlowupCube.lean`): at $m = 1$, $k = 3$,
    $\varepsilon = 1/200 \in (0, 1/125)$, and $\alpha = 99/100$, proves
    $600^{6 \log(100/99)} < 2$, so every $N_0$ satisfying the stated bound has $N_0 \le 1$ and no
    $A \subseteq [N_0]^1$ forces $C_{1/200}(1, 3)$ at density $99/100$.
  - `Papers.arxiv_2102_04651.not_upperSzemeredi_large_eps_erratum`
    (`Papers/arxiv_2102_04651/BlowupCube.lean`): at $m = 1$, $k = 3$, $\varepsilon = 10$,
    $\alpha = 1/2$, proves $(3/10)^{6 \log 2} < 1$, forcing $N_0 = 0$.
- **Sharp repair**: `Papers.arxiv_2102_04651.exists_dense_approxCube_container` proves the exact
  bound $1 \le N_0 \le (k\sqrt{m}/\varepsilon)^{2 k^m \log(1/\alpha)}$ for all $m \ge 1$,
  $k \ge 3$, $0 < \alpha \le 1/2$, and $0 < \varepsilon \le 1$.

---

### 2. Proposition 3.5: Blow-Up Density (`FuzzyAP_k.tex` lines 792–803)

- **Compiled statement**: Inside the proof of Lemma 3.4 (under $\varepsilon > 0$, $m \ge 1$,
  $k \ge 3$), defines the $r$-iterated cube blow-up $A_r$ with base $t = k\sqrt{m}/\varepsilon$
  (integer $\lceil k\sqrt{m}/\varepsilon \rceil$), states $|A_r| = k^{rm}$, and asserts in
  Proposition 3.5 that for $0 < \alpha < 1$ and $r \ge 1$ with
  $\alpha > ((k^m - 1)/k^m)^r$, every $X \subseteq A_r$ with $|X| \ge \alpha |A_r|$ contains a
  $C_\varepsilon(m, k)$.
- **Discrepancy**: Both $|A_r| = k^{rm}$ (digit injectivity) and the geometric-series diameter
  estimate in line 826 require $t \ge k$, which holds when $0 < \varepsilon \le \sqrt{m}$ (automatic
  whenever $\varepsilon \le 1 \le \sqrt{m}$), but fails for unguarded $\varepsilon > \sqrt{m}$.
- **Lean counterexamples**:
  - `Papers.arxiv_2102_04651.not_card_blowupCubeSet_eq_erratum`
    (`Papers/arxiv_2102_04651/BlowupCube.lean`): at $m = 1$, $k = 3$, $r = 2$, $t = 2 < 3$, proves
    $|A_2| = 7 \ne 3^{2 \cdot 1}$.
  - `Papers.arxiv_2102_04651.not_propSimpleUpper_unguarded_erratum`
    (`Papers/arxiv_2102_04651/BlowupCube.lean`): at $m = 1$, $k = 3$, $r = 10$, $\varepsilon = 3$
    ($t = \lceil 3\sqrt{1}/3 \rceil = 1$), $\alpha = 1/25 > (2/3)^{10}$, the singleton $X = \{0\}$
    satisfies $|X| = 1 \ge \frac{1}{25}|A_{10}|$ yet contains no $C_3(1, 3)$.
- **Sharp repair**: `Papers.arxiv_2102_04651.card_blowupCubeSet` ($k \le t$) and
  `Papers.arxiv_2102_04651.hasApproxCube_of_density_blowupCubeSet` ($0 < \varepsilon \le \sqrt{m}$,
  generalizing $0 < \alpha < 1$ to all $\alpha > 0$).

---

### 3. Proposition 3.7: Final Grid Density (`FuzzyAP_k.tex` lines 869–875)

- **Compiled statement**: Let $N, m$ and $k$ be integers and $\varepsilon > 0$. Then there exists a
  positive constant $c_2$ depending only on $k$ and $m$ such that if $S \subseteq [N]^m$ satisfies
  $|S| > N^{m - c_2 (\log(1/\varepsilon))^{-1}}$, then $S$ contains a $C_\varepsilon(m, k)$.
- **Discrepancy**: When $N < k$, $[N]^m$ contains no $k$-term configuration at all (even for
  $\varepsilon = 1/200 < 1/125$), and without an upper bound on $\varepsilon$ (such as
  $\varepsilon \le 1/2$), $\log(1/\varepsilon)$ can be arbitrarily small so a singleton $S$
  exceeds $N^{1 - c_2/\log(1/\varepsilon)}$ for every $c_2 > 0$.
- **Lean counterexamples**:
  - `Papers.arxiv_2102_04651.not_finalProp_smallN_erratum`
    (`Papers/arxiv_2102_04651/ApproxSzemerediUpper.lean`): at $m = 1$, $k = 3$,
    $\varepsilon = 1/200 \in (0, 1/125)$, and $N = 2 < k$, proves that for every $c_2 > 0$,
    $|[2]^1| = 2 > 2^{1 - c_2 / \log 200}$ while $[2]^1$ contains no $C_{1/200}(1, 3)$.
  - `Papers.arxiv_2102_04651.not_finalProp_largeEps_erratum`
    (`Papers/arxiv_2102_04651/ApproxSzemerediUpper.lean`): for every $c_2 > 0$, exhibits
    $\varepsilon \in (0, 1)$ close to $1$ such that for all $N \ge 2$, a singleton $S \subseteq [N]^1$
    satisfies $|S| = 1 > N^{1 - c_2 / \log(1/\varepsilon)}$ and contains no $C_\varepsilon(1, 3)$.
- **Sharp repair**: `Papers.arxiv_2102_04651.hasApproxCube_of_rpow_lt_card_of_le` (and
  `hasApproxCube_of_rpow_lt_card`) proves the threshold for all $m \ge 1$, $k \ge 3$,
  $0 < \varepsilon \le 1/2$, and all $N \ge k$ (combining the container/averaging proof for
  $N \ge N_1(m, k, \varepsilon)$ with disjoint exact-cube packing for
  $k \le N < N_1(m, k, \varepsilon)$ by shrinking $c_2(m, k)$). Combined with the uniform-in-$m$
  Rankin lower bound, this yields $N_0 = N_0(k, \varepsilon)$ uniform in $m$ in Theorem 1.7
  (`approxCubeFreeNumber_bounds`).

---

### 4. Tacit Domain Guards

- **Proposition 2.1 (`FuzzyAP_k.tex` lines 317–319)**:
  `Papers.arxiv_2102_04651.hasMonoApproxArithProg_blowupArithProgSet`
  (`Papers/arxiv_2102_04651/AlternateLabeling.lean`) explicitly includes the tacit hypothesis
  $\varepsilon \le 1$ (alongside $r \ge 1$, $k \ge 1$, and $\varepsilon > 0$) so that
  $t = \lceil k/\varepsilon \rceil \ge k$, guaranteeing base-$t$ digit-expansion injectivity and
  the geometric-series diameter bound used in line 330; this holds automatically in the target
  regime $0 < \varepsilon \le \varepsilon_0 \le 1/10$ of Theorem 1.3.
- **Proposition 2.3 (`FuzzyAP_k.tex` lines 425–427)**:
  `Papers.arxiv_2102_04651.exists_dBlock_inter_card_ge`
  (`Papers/arxiv_2102_04651/AlternateLabeling.lean`) explicitly includes the tacit hypothesis
  $r \ge 2$ (rather than $r \ge 1$) so that the denominator $r - 1$ in $\ell / (r - 1)$ is
  positive; when $r = 1$, a $(0, 1; D)$-alternate labeling assigns $-1$ everywhere, so no
  $+1$-monochromatic subset exists.
