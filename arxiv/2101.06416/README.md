# A New Method to Generate Superoscillating Functions and Supershifts

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Y. Aharonov, F. Colombo, I. Sabadini, T. Shushi, D. C. Struppa, and J. Tollaksen
- **Source**: *Proceedings of the Royal Society A* **477** (2021), 20210020, DOI
  `10.1098/rspa.2021.0020` (`arXiv:2101.06416v1`)
- **Umbrella module**: `Papers/arxiv_2101_06416.lean` (`Papers.arxiv_2101_06416`)

## Formalization Notes

This document records two minor mathematical discrepancies encountered when formalizing the
compiled LaTeX source `main.tex` (`arXiv:2101.06416v1`:
Y. Aharonov, F. Colombo, I. Sabadini, T. Shushi, D. C. Struppa, and J. Tollaksen, *A new method to
generate superoscillating functions and supershifts*, Proc. R. Soc. A **477** (2021), 20210020,
DOI `10.1098/rspa.2021.0020`). All core theorems of Sections 2 and 4 hold unconditionally as stated
under standard Lean axioms.

---

### 1. Parity Condition `Odd m` in Section 1(II), Equation (5)

- **Source location**: `main.tex`, Section 1, item (II), Equation (5), lines
  224–228, `arXiv:2101.06416v1`.
- **Source statement**: Applying Problem 1.1 to the frequencies
  $h_j(n) = (1 - 2j/n)^m$ for fixed $m \in \mathbb{N}$ and $|a| > 1$ is stated to determine
  coefficients $X_j(n, a)$ such that
  $$\lim_{n \to \infty} \sum_{j=0}^n X_j(n, a) e^{i(1 - 2j/n)^m x} = e^{iax}.$$
- **Note**: When $m$ is an even natural number (for instance $m = 2 \ge 1$) and
  $n \ge 1$, the endpoint nodes coincide:
  $$h_0(n) = 1^m = 1 = (-1)^m = h_n(n)$$
  (and more generally $h_j(n) = h_{n - j}(n)$ for all $0 \le j \le n$). Although every node
  $h_j(n)$ lies in $[-1, 1]$, the nodes fail to be pairwise distinct. By the off-node converse to
  Theorem 2.1 (`Papers.arxiv_2101_06416.exists_deriv_fourierSum_zero_eq_iff_injective_of_mem_Icc`),
  when $h_j(n) \in [-1, 1]$ and $|a| > 1$, the derivative-matching linear system
  $f_n^{(p)}(0) = (ia)^p$ ($0 \le p \le n$) of Problem 1.1 admits **no** solution
  $X \in \mathbb{C}^{n+1}$ unless $j \mapsto h_j(n)$ is injective.
- **Lean counterexamples** (`Papers/arxiv_2101_06416/NodeFamilies.lean`):
  - `Papers.arxiv_2101_06416.not_exists_deriv_fourierSum_equidistantBandFreq_pow_of_even`: for
    every even $m \in \mathbb{N}$, every $n \ge 1$, and every $a \in \mathbb{R}$ with $|a| > 1$,
    all nodes $(1 - 2j/n)^m$ belong to $[-1, 1]$, yet no tuple $X : \mathrm{Fin}\,(n + 1) \to \mathbb{C}$
    satisfies $f_n^{(p)}(0) = (ia)^p$ for all $0 \le p \le n$.
  - `Papers.arxiv_2101_06416.not_exists_solution_problem1_even_witness`: concrete specialization at
    $m = 2$, $n = 2$, $a = 2$ satisfying $h_j(2) \in [-1, 1]$ and $|2| > 1$.
- **Amended statements** (`Papers/arxiv_2101_06416/NodeFamilies.lean`):
  - When $m$ is odd (`Odd m`), $t \mapsto t^m$ is strictly increasing on $\mathbb{R}$, so
    $j \mapsto (1 - 2j/n)^m$ is injective in $[-1, 1]$ for all $n \ge 1$
    (`Papers.arxiv_2101_06416.injective_equidistantBandFreq_pow_of_odd`), Problem 1.1 admits the
    unique Lagrange solution $X_j(n, a)$, and the sequence converges uniformly on every compact
    subset of $\mathbb{R}$ (and pointwise on $\mathbb{R}$) to $e^{iax}$, forming a superoscillating
    sequence (`Papers.arxiv_2101_06416.tendstoUniformlyOn_lagrangeSuperoscFun_pow_odd`,
    `Papers.arxiv_2101_06416.tendsto_lagrangeSuperoscFun_pow_odd`,
    `Papers.arxiv_2101_06416.isSuperoscillatingSeq_lagrangeSuperoscFun_pow_odd`).

---

### 2. Omitted Numerator Exponent and Band Bound in Section 3, Example 3.3

- **Source location**: `main.tex`, Section 3, Example 3.3, lines
  537–551, `arXiv:2101.06416v1`.
- **Source statement**: For $n \in \mathbb{N}$, $p \in \mathbb{N}$, and
  $h_j(n) = 1 - (2j/n)^p$ ($0 \le j \le n$), line 540 computes
  $h_k(n) - a = 1 - (2k/n)^p - a$, and line 549 displays the resulting superoscillating sequence as
  $$f_n(x) = \sum_{j=0}^n \prod_{k=0,\, k \neq j}^n \frac{n^p}{2^p}
    \left(\frac{1 - \frac{2k}{n} - a}{j^p - k^p}\right) e^{i(1 - (2j/n)^p)x}.$$
- **Note**:
  1. In the final displayed product on line 549, the numerator is written as
     $1 - \frac{2k}{n} - a$ rather than $1 - \left(\frac{2k}{n}\right)^p - a$ from line 540. For
     $p \ge 2$, the unexponentiated sum no longer satisfies $f_n^{(q)}(0) = (ia)^q$: at $p = 2$,
     $n = 2$, $a = 2$, and $x = 0$, it evaluates to $2/3 \neq 1 = (2i)^0$.
  2. For $p \ge 2$ and $n \ge 1$, the $j = n$ node equals $h_n(n) = 1 - 2^p \le -3 < -1$, which
     lies outside the unit frequency band $[-1, 1]$ prescribed in Problem 1.1.
- **Lean counterexamples** (`Papers/arxiv_2101_06416/NodeFamilies.lean`):
  - `Papers.arxiv_2101_06416.example33WrittenSum_two_two_two_zero`: at $p = 2$, $n = 2$, $a = 2$,
    and $x = 0$, the literal displayed sum `Papers.arxiv_2101_06416.example33WrittenSum 2 2 2 0`
    equals $2/3 \neq 1$.
  - `Papers.arxiv_2101_06416.powerRatioFreq_last_lt_neg_one`: for all $p \ge 2$ and $n \ge 1$,
    `Papers.arxiv_2101_06416.powerRatioFreq p n (Fin.last n) = 1 - 2 ^ p < -1`.
- **Amended statements** (`Papers/arxiv_2101_06416/NodeFamilies.lean`):
  - Restoring the exponent $p$ from line 540 in the numerator $1 - (2k/n)^p - a$ gives the exact
    Lagrange extrapolant `Papers.arxiv_2101_06416.lagrangeSuperoscFun_powerRatioFreq_eq` for all
    $p \ge 1$ and $n \ge 1$, satisfying $f_n^{(q)}(0) = (ia)^q$ for $0 \le q \le n$
    (`Papers.arxiv_2101_06416.iteratedDeriv_lagrangeSuperoscFun_powerRatioFreq_zero`) and
    converging uniformly on compact subsets of $\mathbb{R}$ to $e^{iax}$
    (`Papers.arxiv_2101_06416.tendstoUniformlyOn_lagrangeSuperoscFun_powerRatioFreq`, using the
    uniform frequency bound $|1 - (2j/n)^p| \le 1 + 2^p$).
  - Normalizing the node spacing to $h_j(n) = 1 - 2(j/n)^p$
    (`Papers.arxiv_2101_06416.unitPowerRatioFreq`) keeps all frequencies inside $[-1, 1]$ for all
    $p, n, j$ (`Papers.arxiv_2101_06416.unitPowerRatioFreq_mem_Icc`) and yields a
    $[-1, 1]$-band-limited superoscillating sequence for all $p \ge 1$ and $|a| > 1$
    (`Papers.arxiv_2101_06416.isSuperoscillatingSeq_unitPowerRatioFreq`).

## Source & Attribution

- **Title**: *A new method to generate superoscillating functions and supershifts*
- **Author(s)**: Y. Aharonov, F. Colombo, I. Sabadini, T. Shushi, D. C. Struppa, J. Tollaksen
- **Copyright**: Copyright © 2021 Y. Aharonov, F. Colombo, I. Sabadini, T. Shushi, D. C. Struppa, J. Tollaksen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.06416 (`arXiv:2101.06416v1`); DOI: https://doi.org/10.1098/rspa.2021.0020; arXiv math-ph (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes all four sections of `arXiv:2101.06416v1` unconditionally in Lean using
only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No custom axioms, external
pillar declarations, or unproven conjecture hypotheses are used. Two minor statement discrepancies
in Section 1(II) and Example 3.3 are documented with compiling counterexamples and sharp repaired
theorems in `## Formalization Notes`.

## Mathematical Overview

Given arbitrary pairwise distinct band-limited frequencies $h_0(n), \dots, h_n(n) \in [-1, 1]$ and
an exterior target frequency $a \in \mathbb{R}$ with $|a| > 1$, the paper constructs finite
exponential sums $f_n(x) = \sum_{j=0}^n X_j(n, a) e^{i h_j(n) x}$ by imposing exact origin
derivative matching $f_n^{(p)}(0) = (ia)^p$ for $0 \le p \le n$. Because the resulting linear
system has transposed Vandermonde matrix $H(n)_{p, j} = h_j(n)^p$, Cramer's rule yields explicit
Lagrange extrapolation weights
$$X_j(n, a) = \prod_{k=0,\, k \neq j}^n \frac{h_k(n) - a}{h_k(n) - h_j(n)}.$$
Viewing $f_n(x)$ as the degree-$n$ Lagrange interpolating polynomial of the entire function
$\lambda \mapsto e^{i \lambda x}$ (and, in Section 4, of any entire family
$\lambda \mapsto G(\lambda x)$) evaluated at the exterior point $\lambda = a$, Walsh's Hermite
circle integral error bound establishes uniform convergence on compact subsets of $\mathbb{R}$ to
$e^{iax}$ (and $G(ax)$), realizing both superoscillations and supershifts across arbitrary bounded
arrays of distinct nodes.

## Section-to-Module Mapping

| Source section (`arXiv:2101.06416v1`) | Module | Key Lean declarations |
|:--- |:--- |:--- |
| Complex Lagrange extrapolation & Walsh's entire convergence | `PaperLib/Analysis/Complex/EntireLagrange.lean` | `Lagrange.cramerWeight`, `Lagrange.vandermondeTranspose`, `Lagrange.vandermondeColUpdate`, `Lagrange.cramerWeight_eq_det_vandermondeColUpdate_div_det`, `Lagrange.existsUnique_sum_mul_pow_eq`, `Lagrange.exists_sum_mul_pow_eq_iff_injective`, `Complex.sub_sum_cramerWeight_eq_circleIntegral`, `Complex.norm_sub_sum_cramerWeight_le_of_sphere_le`, `Complex.tendstoUniformlyOn_sum_cramerWeight_of_entire`, `Complex.tendstoUniformlyOn_sum_cramerWeight_mul_entire_real`, `Complex.not_tendsto_sum_cramerWeight_inv_sub_three_halves` |
| Shared definitions (Equations (1)–(4), Definition 4.1, Equation (15), Problem 4.5) | `Papers/arxiv_2101_06416/Defs.lean` | `Papers.arxiv_2101_06416.equidistantBandFreq`, `Papers.arxiv_2101_06416.aharonovBerryCoeff`, `Papers.arxiv_2101_06416.aharonovBerryTrig`, `Papers.arxiv_2101_06416.aharonovBerrySeq`, `Papers.arxiv_2101_06416.fourierSum`, `Papers.arxiv_2101_06416.genFourierSeq`, `Papers.arxiv_2101_06416.IsSuperoscillatingOn`, `Papers.arxiv_2101_06416.IsSuperoscillatingSeq`, `Papers.arxiv_2101_06416.mappedSuperoscillationSeq`, `Papers.arxiv_2101_06416.lagrangeSuperoscFun`, `Papers.arxiv_2101_06416.supershiftApprox`, `Papers.arxiv_2101_06416.AdmitsSupershiftAt`, `Papers.arxiv_2101_06416.AdmitsSupershift`, `Papers.arxiv_2101_06416.AdmitsUniformSupershiftAt`, `Papers.arxiv_2101_06416.entireSupershiftSum`, `Papers.arxiv_2101_06416.lagrangeSupershiftFun`, `Papers.arxiv_2101_06416.canonicalBandNodes` |
| Section 1 (Equations (1)–(3)) & Section 3(II) combinatorial moments | `Papers/arxiv_2101_06416/PrototypicalMoments.lean` | `Papers.arxiv_2101_06416.aharonovBerryTrig_eq_aharonovBerrySeq`, `Papers.arxiv_2101_06416.iteratedDeriv_fourierSum`, `Papers.arxiv_2101_06416.abs_sum_aharonovBerryCoeff_mul_pow_le`, `Papers.arxiv_2101_06416.iteratedDeriv_two_aharonovBerrySeq_zero_ne`, `Papers.arxiv_2101_06416.tendsto_sum_aharonovBerryCoeff_mul_pow`, `Papers.arxiv_2101_06416.tendsto_iteratedDeriv_aharonovBerrySeq_zero` |
| Section 1 (Equation (4), Section 1(I)) & Section 3(I) prototypical superoscillation limits | `Papers/arxiv_2101_06416/PrototypicalSuperoscillation.lean` | `Papers.arxiv_2101_06416.tendstoUniformlyOn_mappedSuperoscillationSeq`, `Papers.arxiv_2101_06416.isSuperoscillatingOn_mappedSuperoscillationSeq`, `Papers.arxiv_2101_06416.isSuperoscillatingSeq_mappedSuperoscillationSeq`, `Papers.arxiv_2101_06416.isSuperoscillatingSeq_aharonovBerrySeq`, `Papers.arxiv_2101_06416.isSuperoscillatingSeq_mappedPow`, `Papers.arxiv_2101_06416.isSuperoscillatingSeq_aharonovBerrySeq_pow_param`, `Papers.arxiv_2101_06416.tendsto_one_add_mul_div_pow_exp`, `Papers.arxiv_2101_06416.aharonovBerrySeq_section1_witness` |
| Section 1 (Problem 1.1, Remark 1.2, Section 1(III)), Section 2 (Theorems 2.1 & 2.2, Equations (6)–(8), (11)–(12)), & Section 3(III) | `Papers/arxiv_2101_06416/LagrangeSuperoscillation.lean` | `Papers.arxiv_2101_06416.existsUnique_deriv_fourierSum_zero_eq`, `Papers.arxiv_2101_06416.exists_deriv_fourierSum_zero_eq_iff_injective_of_mem_Icc`, `Papers.arxiv_2101_06416.deriv_fourierSum_zero_eq_iff_eq_cramerWeight`, `Papers.arxiv_2101_06416.cramerWeight_real_eq_det_div_det`, `Papers.arxiv_2101_06416.taylorPoly_lagrangeSuperoscFun_eq_exp`, `Papers.arxiv_2101_06416.cramerWeight_equidistantBandFreq_ne_aharonovBerryCoeff`, `Papers.arxiv_2101_06416.tendstoUniformlyOn_lagrangeSuperoscFun`, `Papers.arxiv_2101_06416.isSuperoscillatingSeq_lagrangeSuperoscFun`, `Papers.arxiv_2101_06416.lagrangeSuperoscFun_section2_witness` |
| Section 1(II) (Equation (5)) & Section 3 Examples 3.1–3.3 | `Papers/arxiv_2101_06416/NodeFamilies.lean` | `Papers.arxiv_2101_06416.not_exists_deriv_fourierSum_equidistantBandFreq_pow_of_even`, `Papers.arxiv_2101_06416.not_exists_solution_problem1_even_witness`, `Papers.arxiv_2101_06416.isSuperoscillatingSeq_lagrangeSuperoscFun_pow_odd`, `Papers.arxiv_2101_06416.lagrangeSuperoscFun_equidistantBandFreq_eq`, `Papers.arxiv_2101_06416.tendstoUniformlyOn_lagrangeSuperoscFun_equidistantBandFreq`, `Papers.arxiv_2101_06416.lagrangeSuperoscFun_powerDenomFreq_eq`, `Papers.arxiv_2101_06416.tendstoUniformlyOn_lagrangeSuperoscFun_powerDenomFreq`, `Papers.arxiv_2101_06416.example33WrittenSum_two_two_two_zero`, `Papers.arxiv_2101_06416.powerRatioFreq_last_lt_neg_one`, `Papers.arxiv_2101_06416.lagrangeSuperoscFun_powerRatioFreq_eq`, `Papers.arxiv_2101_06416.isSuperoscillatingSeq_unitPowerRatioFreq` |
| Section 4 (Definition 4.1, Equation (15), Remarks 4.2–4.4, Problem 4.5, Equation (16), Theorem 4.6) | `Papers/arxiv_2101_06416/Supershift.lean` | `Papers.arxiv_2101_06416.AdmitsSupershiftAt.mono`, `Papers.arxiv_2101_06416.admitsSupershiftAt_ofReal`, `Papers.arxiv_2101_06416.admitsSupershiftAt_exp_of_aharonovBerry`, `Papers.arxiv_2101_06416.IsSuperoscillatingOn.admitsUniformSupershiftAt`, `Papers.arxiv_2101_06416.differentiable_iff_forall_real_differentiable_mul`, `Papers.arxiv_2101_06416.existsUnique_deriv_entireSupershiftSum_zero_eq`, `Papers.arxiv_2101_06416.not_existsUnique_deriv_entireSupershiftSum_cos`, `Papers.arxiv_2101_06416.tendstoUniformlyOn_lagrangeSupershiftFun`, `Papers.arxiv_2101_06416.existsUnique_and_admitsSupershift_entire`, `Papers.arxiv_2101_06416.existsUnique_and_admitsSupershift_of_forall_real_differentiable`, `Papers.arxiv_2101_06416.admitsUniformSupershiftAt_entire_mul`, `Papers.arxiv_2101_06416.admitsSupershiftAt_entire_mul_on`, `Papers.arxiv_2101_06416.biExpEntire_supershift_witness` |
