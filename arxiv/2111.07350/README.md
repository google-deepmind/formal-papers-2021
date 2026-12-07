# Formalization of *A modular equality for $m$-ovoids of elliptic quadrics* (`arXiv:2111.07350v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 (`v4.36.0`) formalization of the paper:

- **Title**: *A modular equality for $m$-ovoids of elliptic quadrics*
- **Authors**: Alexander L. Gavrilyuk, Klaus Metsch, and Francesco Pavese
- **Preprint**: [arXiv:2111.07350](https://arxiv.org/abs/2111.07350) (formalized version: `arXiv:2111.07350v1`, dated 2021-11-14; source in the source archive)
- **Entrypoint**: [`Papers/arxiv_2111_07350.lean`](Papers/arxiv_2111_07350/)

## Formalization Notes

The notes below record statement discrepancies found while formalizing the compiled source
`text12.tex` (`arXiv:2111.07350v1`, *"A modular equality for
$m$-ovoids of elliptic quadrics"*, Alexander L. Gavrilyuk, Klaus Metsch, and Francesco Pavese).

---

### 1. Self-orthogonality characterization in characteristic $2$

- **Source location**: `text12.tex` (`arXiv:2111.07350v1`),
  Section 2, line 110:
  > *"Note that $P\in P^{\perp}$ if and only if $P\in \mathcal{Q}_r$"*
- **Note**: Over fields of characteristic $2$, the associated polar bilinear form
  $B(\mathbf{x}, \mathbf{y}) = f(\mathbf{x} + \mathbf{y}) - f(\mathbf{x}) - f(\mathbf{y})$
  satisfies $B(\mathbf{x}, \mathbf{x}) = 2 f(\mathbf{x}) = 0$ for every vector $\mathbf{x}$. Hence
  $P \in P^\perp$ holds for **every** point $P \in \mathrm{PG}(2r+1, q)$ when $q$ is even,
  whether or not $P$ lies on $\mathcal{Q}_r$. The equivalence $P \in P^\perp \iff P \in \mathcal{Q}_r$
  requires odd characteristic ($\mathrm{char}(\mathbb{F}_q) \neq 2$). In the remainder of the paper,
  tangent hyperplanes are correctly defined via $P \in \mathcal{Q}_r$, and all subsequent counting
  and modular results hold in both odd and even characteristic.
- **Lean counterexample**: In [`EllipticQuadric.lean`](Papers/arxiv_2111_07350/EllipticQuadric.lean),
  `Papers.arxiv_2111_07350.isEllipticQuadricForm_stdEllipticQuadricForm_zmod_two` constructs the
  rank-$1$ elliptic quadric $\mathcal{Q}^-(3, 2)$ over $\mathbb{F}_2$,
  `Papers.arxiv_2111_07350.mem_pointPolarHyperplane_self_of_two_eq_zero` proves $P \in P^\perp$
  for all points in characteristic $2$, and
  `Papers.arxiv_2111_07350.exists_mem_pointPolarHyperplane_self_notMem_zmod_two` exhibits the
  external point $P = [(0, 0, 1, 0)] \notin \mathcal{Q}^-(3, 2)$ satisfying
  `P ∈ pointPolarHyperplane Q P ∧ P ∉ projectiveQuadric Q`.
- **Amended Lean statements**:
  - `Papers.arxiv_2111_07350.mem_pointPolarHyperplane_self_iff_of_two_ne_zero`
    ([`EllipticQuadric.lean`](Papers/arxiv_2111_07350/EllipticQuadric.lean)): proves
    `P ∈ pointPolarHyperplane Q P ↔ P ∈ projectiveQuadric Q` under `(2 : K) ≠ 0`.
  - `Papers.arxiv_2111_07350.mem_pointPolarHyperplane_self_iff_of_odd_card`
    ([`EllipticQuadric.lean`](Papers/arxiv_2111_07350/EllipticQuadric.lean)): finite-field version under `Odd (Nat.card K)`.

---

### 2. Upper endpoint in the displayed count of admissible $m$ values

- **Source location**: `text12.tex` (`arXiv:2111.07350v1`),
  Section 3, lines 925–930:
  > *"Combining Lemma 3.3 together with Theorem 1.1, we get that the number of
  > admissible values of $m$ for an $m$-ovoid of $\mathcal{Q}_r$ equals:*
  > $2^t \cdot (q^{r-2} + q^{r-4} + \dots + q) + 1$, *if $r$ is odd,*
  > $p_1^{\lfloor k_1/2 \rfloor} \cdot \dots \cdot p_t^{\lfloor k_t/2 \rfloor} \cdot (q^{r-2} + q^{r-4} + \dots + q^2 + 1)$, *if $r$ is even and $q \not\equiv 1 \pmod 4$,*
  > $2 \cdot p_2^{\lfloor k_2/2 \rfloor} \cdot \dots \cdot p_t^{\lfloor k_t/2 \rfloor} \cdot (q^{r-2} + q^{r-4} + \dots + q^2 + 1)$, *if $r$ is even and $q \equiv 1 \pmod 4$."*
- **Note**: As stated in Section 1 (line 28), the parameter $m$ of an $m$-ovoid
  of $\mathcal{Q}^-(2r+1, q)$ ranges over $0 \le m \le \frac{q^r - 1}{q - 1}$, with trivial
  endpoints $m = 0$ (empty ovoid) and $m = \frac{q^r - 1}{q - 1}$ (all points of $\mathcal{Q}_r$).
  Both trivial values satisfy $F(m) \equiv 0 \pmod{q + 1}$:
  - When $r$ is even, $\frac{q^r - 1}{q - 1} = (q + 1)(q^{r-2} + \dots + q^2 + 1) \equiv 0 \pmod{q + 1}$,
    so splitting $[0, \frac{q^r - 1}{q - 1})$ into $(q^{r-2} + \dots + 1)$ periods of length $q + 1$
    yields the displayed product, omitting the upper trivial endpoint $m = \frac{q^r - 1}{q - 1}$.
  - When $r$ is odd, $\frac{q^r - 1}{q - 1} = (q + 1)(q^{r-2} + \dots + q) + 1$, leaving two
    integers at the end of the $(q^{r-2} + \dots + q)$ full periods—namely
    $(q + 1)(q^{r-2} + \dots + q) \equiv 0 \pmod{q + 1}$ and
    $\frac{q^r - 1}{q - 1} \equiv 1 \pmod{q + 1}$, both of which satisfy
    $m^2 - m \equiv 0 \pmod{q + 1}$. Adding $+1$ instead of $+2$ therefore counts only the
    half-open interval $[0, \frac{q^r - 1}{q - 1})$, again omitting the upper trivial endpoint
    $m = \frac{q^r - 1}{q - 1}$.
  Consequently, the displayed expression
  (`Papers.arxiv_2111_07350.paperDisplayedAdmissibleCount q r`) counts solutions in the half-open
  interval $0 \le m < \frac{q^r - 1}{q - 1}$: over all admissible $0 \le m \le \frac{q^r - 1}{q - 1}$
  the exact count is $+1$ larger, and over nontrivial values $1 \le m < \frac{q^r - 1}{q - 1}$ the
  exact count is $-1$ smaller.
- **Lean counterexamples**:
  - `Papers.arxiv_2111_07350.admissible_count_discrepancy_q2_r3` ([`SolutionCount.lean`](Papers/arxiv_2111_07350/SolutionCount.lean)):
    on $\mathcal{Q}^-(7, 2)$ ($q = 2, r = 3$, generator point count $7$), the displayed expression
    evaluates to $5$, whereas $[0, 7]$ contains $6$ solutions ($\{0, 1, 3, 4, 6, 7\}$) and $[1, 7)$
    contains $4$ solutions ($\{1, 3, 4, 6\}$). Moreover, `isMOvoid_projectiveQuadric` confirms that
    the full quadric on `stdEllipticQuadricForm (K := ZMod 2) 3 1 1` is a $7$-ovoid.
  - `Papers.arxiv_2111_07350.admissible_count_discrepancy_q3_r2` ([`SolutionCount.lean`](Papers/arxiv_2111_07350/SolutionCount.lean)):
    on $\mathcal{Q}^-(5, 3)$ ($q = 3, r = 2$, generator point count $4$), the displayed expression
    evaluates to $2$, whereas $[0, 4]$ contains $3$ solutions ($\{0, 2, 4\}$) and $[1, 4)$ contains
    $1$ solution ($\{2\}$).
- **Amended Lean statements**:
  - `Papers.arxiv_2111_07350.card_Ico_ellipticModularPoly_modEq_zero` ([`SolutionCount.lean`](Papers/arxiv_2111_07350/SolutionCount.lean)):
    exact solution count on $[0, \frac{q^r - 1}{q - 1})$ equals `paperDisplayedAdmissibleCount q r`.
  - `Papers.arxiv_2111_07350.card_Icc_ellipticModularPoly_modEq_zero` ([`SolutionCount.lean`](Papers/arxiv_2111_07350/SolutionCount.lean))
    and `Papers.arxiv_2111_07350.card_admissible_m_of_ellipticQuadric` ([`ModularEquality.lean`](Papers/arxiv_2111_07350/ModularEquality.lean)):
    exact solution count on $[0, \frac{q^r - 1}{q - 1}]$ equals
    `paperDisplayedAdmissibleCount q r + 1`.
  - `Papers.arxiv_2111_07350.card_Ico_one_ellipticModularPoly_modEq_zero` ([`SolutionCount.lean`](Papers/arxiv_2111_07350/SolutionCount.lean))
    and `Papers.arxiv_2111_07350.card_nontrivial_admissible_m_of_ellipticQuadric` ([`ModularEquality.lean`](Papers/arxiv_2111_07350/ModularEquality.lean)):
    exact nontrivial-range count on $[1, \frac{q^r - 1}{q - 1})$ equals
    `paperDisplayedAdmissibleCount q r - 1`.

## Source & Attribution

- **Title**: *A modular equality for $m$-ovoids of elliptic quadrics*
- **Authors**: Alexander L. Gavrilyuk, Klaus Metsch, and Francesco Pavese
- **Copyright**: Copyright © 2021 Alexander L. Gavrilyuk, Klaus Metsch, and Francesco Pavese (retained by the authors under the CC BY 4.0 license; no explicit `\copyright` macro is present in the source archive).
- **Source**: <https://arxiv.org/abs/2111.07350> (`arXiv:2111.07350v1`, recorded in `SOURCE_LICENSE.txt`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties**: The source work and this formalization are provided without warranties of any kind (see Section 5, *Disclaimer of Warranties and Limitation of Liability*, of <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2111_07350.lean`, the modules under `Papers/arxiv_2111_07350/`, this `README.md`) is an AI-generated adaptation derived from `arXiv:2111.07350v1`, translating the paper's mathematical definitions, theorems, and proofs into Lean 4 (with formalization notes documented in `## Formalization Notes`). No endorsement by or affiliation with the original authors, their institutions, or the licensors is implied.

## Scope

- **Formalized scope**: All formal definitions, lemmas, theorems, corollaries, and inequalities stated in the compiled LaTeX source `text12.tex` (Sections 1–4) are formalized in `namespace Papers.arxiv_2111_07350` across arbitrary finite fields $\mathbb{F}_q$ (in both odd and even characteristic) using canonical projective spaces (`Projectivization F V`), quadratic forms (`QuadraticForm F V`), quotient polar spaces (`TangentQuotient`), and finite simple graphs (`SimpleGraph`), together with explicit Kelly field-reduction constructions of nontrivial $m$-ovoids and $1$-systems on $\mathcal{Q}^-(7, 2)$ and $\mathcal{Q}^-(7, 3)$ (instantiating Remark 1.2) in [`Witnesses.lean`](Papers/arxiv_2111_07350/Witnesses.lean).
- **Discrepancies documented**: Two mathematical statement discrepancies in `arXiv:2111.07350v1` (`text12.tex`, line 110 and lines 925–930) are documented with compiling counterexamples and sharp amended statements in `## Formalization Notes`.

## Source-to-Module Mapping

| Source (`text12.tex`) | Content | Lean Module | Key Declarations (`Papers.arxiv_2111_07350.*`) |
|:--- |:--- |:--- |:--- |
| §1, Eq. (1.1) (ll. 10–15) | Eisfeld / De Bruyn–Suzuki bounds for connected regular graphs | [`SpectralBound.lean`](Papers/arxiv_2111_07350/SpectralBound.lean) | `orderedAdjPairs_bounds_of_isRegularOfDegree`, `leastAdjEigenvalue_mul_add_eq_orderedAdjPairs_iff`, `orderedAdjPairs_eq_secondLargestAdjEigenvalue_mul_add_iff` |
| §1, ll. 16–25 | Collinearity graph $\Gamma(\mathcal{Q}^-(2r+1, q))$, SRG parameters, spectrum, Eq. (1.1) equality $\iff m$-ovoid | [`CollinearityGraph.lean`](Papers/arxiv_2111_07350/CollinearityGraph.lean) | `ellipticCollinearityGraph`, `isSRGWith_ellipticCollinearityGraph`, `leastAdjEigenvalue_ellipticCollinearityGraph`, `secondLargestAdjEigenvalue_ellipticCollinearityGraph`, `ellipticCollinearityGraph_lower_eq_iff_isMOvoid` |
| §1–2, ll. 20–29, 96–114 | Polar duality, hyperbolic splitting, elliptic quadric forms, standard models | [`EllipticQuadric.lean`](Papers/arxiv_2111_07350/EllipticQuadric.lean) | `polarSubspace`, `pointPolarHyperplane`, `IsEllipticQuadricForm`, `IsQuadricGenerator`, `maximal_isTotallyIsotropic_iff_finrank_eq`, `stdEllipticQuadricForm`, `exists_stdEllipticQuadricForm` |
| §2, l. 112 | Quotient polar space $P_0^\perp / P_0$ and line space $\mathsf{L}(P_0)$ | [`PolarQuotient.lean`](Papers/arxiv_2111_07350/PolarQuotient.lean) | `TangentQuotient`, `quotientQuadricForm`, `isEllipticQuadricForm_quotientQuadricForm`, `quadricLinesThrough`, `quadricLinesThroughEquiv`, `quotientGeneratorEquiv` |
| §2, ll. 102–105, 192, 202 | Exact counts $k_r$, hyperplane sections, codimension-$2$ sections, generators | [`EllipticQuadricCounting.lean`](Papers/arxiv_2111_07350/EllipticQuadricCounting.lean) | `ellipticQuadricCard`, `ncard_projectiveQuadric`, `ncard_pointPolarHyperplane_inter_projectiveQuadric`, `ncard_nonTangentHyperplane_inter_projectiveQuadric`, `ncard_isQuadricGenerator` |
| §1–2, ll. 20–30, 161–168 | $m$-ovoids, size $m(q^{r+1}+1)$, complements, tangent intersection Eq. (2.1) | [`MOvoid.lean`](Papers/arxiv_2111_07350/MOvoid.lean) | `IsMOvoid`, `IsMOvoid.ncard_eq`, `IsMOvoid.sdiff`, `IsMOvoid.nontrivial_iff`, `ncard_pointPolarHyperplane_inter_of_isMOvoid` |
| §2, ll. 170–380 | Weighted $m$-ovoids Eq. (2.2), Lemma 2.1, Lemma 2.2, Lemma 2.3, Corollary 2.4 | [`WeightedOvoid.lean`](Papers/arxiv_2111_07350/WeightedOvoid.lean) | `IsWeightedMOvoid`, `IsWeightedMOvoid.pointWeightSum_polarSubspace_cleared`, `IsWeightedMOvoid.pointWeightSum_polarSubspace_rat`, `quotientWeight`, `isWeightedMOvoid_quotientWeight`, `weightedNormSq_eq_quotient`, `weightedNormSq_modEq` |
| §1 & §3, Eq. (1.2), ll. 899–930 | Modular polynomial $F(m)$, Lemma 3.3, admissible-$m$ counts | [`SolutionCount.lean`](Papers/arxiv_2111_07350/SolutionCount.lean) | `ellipticModularPoly`, `card_Icc_mod_sq_sub_self_eq`, `card_Icc_mod_sq_eq`, `card_Icc_mod_sq_add_half_eq_of_intModEq_neg_one`, `card_Icc_mod_sq_add_half_eq_of_intModEq_one`, `paperDisplayedAdmissibleCount`, `card_Ico_ellipticModularPoly_modEq_zero`, `card_Icc_ellipticModularPoly_modEq_zero` |
| §2–3, ll. 233–236, 726–775, 866–930 | Lemma 3.1, Lemma 3.2, Theorem 1.1, admissible-count bounds | [`ModularEquality.lean`](Papers/arxiv_2111_07350/ModularEquality.lean) | `ncard_polarSubspace_inter_of_isMOvoid`, `ncard_polarSubspace_inter_of_isMOvoid_rat`, `weightedNormSq_quotientWeight_indicator`, `weightedNormSq_quotientWeight_indicator_modEq`, `ellipticQuadric_mOvoid_modular`, `card_admissible_m_of_ellipticQuadric`, `card_nontrivial_admissible_m_of_ellipticQuadric` |
| §4, ll. 932–986 | Theorem 4.1, $m \ge q+1$ for $r=3$, $1$-systems | [`OneSystem.lean`](Papers/arxiv_2111_07350/OneSystem.lean) | `sum_quadricLinesThrough_mul_pred_eq`, `m_ge_lowerBound_of_isMOvoid`, `add_one_le_of_isMOvoid_rank_three`, `IsOneSystem`, `exists_isOneSystem_of_isMOvoid_rank_three`, `isMOvoid_biUnion_of_isOneSystem` |
| §4, ll. 987–992 | Theorem 4.2: Classification of $m$-ovoids of $\mathcal{Q}^-(7, 2)$ | [`QMinus7Two.lean`](Papers/arxiv_2111_07350/QMinus7Two.lean) | `m_eq_three_or_four_of_nontrivial_isMOvoid_qminus7_two`, `exists_isOneSystem_of_three_ovoid_qminus7_two`, `sdiff_isMOvoid_three_of_four_ovoid_qminus7_two`, `qminus7_two_classification` |
| §4, ll. 994–1017 | Theorem 4.3: $m$-ovoids and $4$-ovoids of $\mathcal{Q}^-(7, 3)$ | [`Characterization.lean`](Papers/arxiv_2111_07350/Characterization.lean) | `m_mem_four_five_eight_nine_of_nontrivial_isMOvoid_qminus7_three`, `exists_isOneSystem_of_four_ovoid_qminus7_three`, `sdiff_isMOvoid_four_of_nine_ovoid_qminus7_three`, `qminus7_three_characterization` |
| §1 & §4 (Remark 1.2, Kelly construction) | Explicit nontrivial $1$-systems and $m$-ovoids on $\mathcal{Q}^-(7, 2)$ and $\mathcal{Q}^-(7, 3)$ | [`Witnesses.lean`](Papers/arxiv_2111_07350/Witnesses.lean) | `exists_kelly_mOvoid_qminus7_two`, `exists_kelly_mOvoid_qminus7_three`, `intended_domain_joint_witness` |
