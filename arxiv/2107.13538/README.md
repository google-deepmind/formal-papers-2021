# Formalization of *On constructions and properties of self-dual generalized bent functions* (`arXiv:2107.13538v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization (under standard Lean axioms: `propext`, `Classical.choice`, `Quot.sound`) of all definitions, propositions, theorems, and corollaries in `arXiv:2107.13538v1`.

## Formalization Notes

The notes below record statement discrepancies identified during the Lean 4 formalization of:

* Aleksandr Kutsenko, *"On constructions and properties of self-dual generalized bent functions"*, `arXiv:2107.13538v1` (https://arxiv.org/abs/2107.13538).

All line numbers below refer to `main.tex` of `arXiv:2107.13538v1`. Every counterexample is verified on the paper's canonical generalized Boolean function carriers (`GenBoolFun n q := (Fin n → ZMod 2) → ZMod q`) satisfying the paper's standing assumption ($q \ge 2$ positive and even).

---

### 1. Subsection 4.2 Proposition (`main.tex`, lines 456–458): Minimal Lee Distance for $q > 8$

#### Source statement (`arXiv:2107.13538v1`, Subsection 4.2, lines 456–458)

> **Proposition.** *The minimal Lee distance between generalized (anti-)self-dual Maiorana–McFarland bent functions in $n$ variables is equal to $q \cdot 2^{n-3}$.*

#### Note

In the proof (`main.tex`, lines 460–464, which takes $r \in \{1, 2, \dots, n/2 - 1\}$ and therefore implicitly requires $n = 2k \ge 4$, i.e., $k \ge 2$), the $r = 0$ branch of the Lee distance spectrum is set aside with the remark that for distinct $f_1, f_2 \in \mathrm{SB}_{\mathcal{GM}^q}^+(n) \cup \mathrm{SB}_{\mathcal{GM}^q}^-(n)$ with $r = 0$, the Lee distance is either $D = w \cdot 2^n \ge 2^n$ (for $w \ge 1$) or $D = 2^{n-1}(q - 2w) \ge 2^n$ (for $w < q/2$), while the $r \ge 1$ branches satisfy $D \ge q \cdot 2^{n-3}$ (attained at $r = 1$ with $w = q/2$ or $w = 0$). Comparing the $r \ge 1$ minimum $q \cdot 2^{n-3}$ against the $r = 0$ minimum $2^n$ requires $q \cdot 2^{n-3} \le 2^n$, which holds if and only if $q \le 8$.

When $q > 8$ (for instance $q = 10$ and $n = 4$), taking two constant shifts $f_1(x, y) = \frac{q}{2}\langle x, y \rangle$ and $f_2(x, y) = \frac{q}{2}\langle x, y \rangle + 1$ in $\mathrm{SB}_{\mathcal{GM}^q}^+(n)$ gives $f_1 \ne f_2$ and

$$\mathrm{dist}_L(f_1, f_2) = 2^n \cdot \mathrm{wt}_L(-1) = 2^n < q \cdot 2^{n-3}.$$

Specifically, at $q = 10$ and $n = 4$, $\mathrm{dist}_L(f_1, f_2) = 16 < 20 = 10 \cdot 2^{4-3}$.

#### Counterexample and sharp amended statement in Lean

In `Papers/arxiv_2107_13538/LeeSpectrum.lean`:

- **Counterexample (`Papers.arxiv_2107_13538.counterexample_min_leeDist_q10_n4`)**: Exhibits $f_1, f_2 \in \mathrm{SB}_{\mathcal{GM}^{10}}^+(4)$ with $f_1 \ne f_2$ and $\mathrm{dist}_L(f_1, f_2) = 16 < 10 \cdot 2^{4-3}$.
- **Sharp repaired lower bound (`Papers.arxiv_2107_13538.leeDist_ge_min_gen_mm`)**: Proves that for all $k \ge 2$ ($n = 2k \ge 4$), even $q \ge 2$, and distinct $f_1, f_2 \in \mathrm{SB}_{\mathcal{GM}^q}^+(2k) \cup \mathrm{SB}_{\mathcal{GM}^q}^-(2k)$,
  $$\min(q \cdot 2^{2k-3},\; 2^{2k}) \le \mathrm{dist}_L(f_1, f_2).$$
- **Sharp attainment (`Papers.arxiv_2107_13538.exists_leeDist_eq_min_gen_mm`)**: Proves that $\min(q \cdot 2^{2k-3}, 2^{2k})$ is attained by distinct functions in $\mathrm{SB}_{\mathcal{GM}^q}^+(2k)$ for every $k \ge 2$ and even $q \ge 2$ (recovering $q \cdot 2^{2k-3}$ whenever $q \le 8$).

---

### 2. Subsection 4.2 Corollary (`main.tex`, lines 512–514): Lee Distance vs. Hamming Distance

#### Source statement (`arXiv:2107.13538v1`, Subsection 4.2, lines 512–514)

> **Corollary.** *The minimal Hamming distance $2^{n-2}$ between quadratic (generalized) bent functions is attainable on the sets of self-dual and anti-self-dual Maiorana–McFarland bent functions from $\mathcal{GM}_n^q$ only for $q = 2$.*

#### Note

This corollary appears at the end of Subsection 4.2 (*Lee distance spectrum*) as an immediate consequence of comparing Paterson's $2^{n-2}$ bound for quadratic generalized Reed–Muller codes (`main.tex`, line 511) with the minimal **Lee** distance bound of Subsection 4.2. However, the text of line 513 writes *"minimal Hamming distance"* instead of *"minimal Lee distance"*.

By Subsection 4.1 Proposition (`main.tex`, lines 393–399), the Hamming distance spectrum of $\mathrm{SB}_{\mathcal{GM}^q}^+(n) \cup \mathrm{SB}_{\mathcal{GM}^q}^-(n)$ is independent of $q$ and coincides with the binary Maiorana–McFarland Hamming spectrum for every even $q \ge 2$. In particular, for $n = 2k \ge 4$ ($r = 1$), the Hamming distance $2^{n-1}(1 - 2^{-1}) = 2^{n-2}$ is attained on $\mathrm{SB}_{\mathcal{GM}^q}^+(n)$ for every even $q \ge 2$ (for example, $q = 4, n = 4$). By contrast, for the **Lee** distance, $\min(q \cdot 2^{n-3}, 2^n) > 2^{n-2}$ for every even $q \ge 4$, so Lee distance $2^{n-2}$ is attained between distinct elements of $\mathrm{SB}_{\mathcal{GM}^q}^+(n) \cup \mathrm{SB}_{\mathcal{GM}^q}^-(n)$ if and only if $q = 2$.

#### Counterexample and sharp amended statement in Lean

In `Papers/arxiv_2107_13538/LeeSpectrum.lean`:

- **Counterexample (`Papers.arxiv_2107_13538.counterexample_corollary_hamming_q4_n4`)**: Exhibits distinct $f_1, f_2 \in \mathrm{SB}_{\mathcal{GM}^4}^+(4)$ ($q = 4 \ne 2$) with $\mathrm{dist}_H(f_1, f_2) = 2^{4-2} = 4$.
- **Sharp amended corollary (`Papers.arxiv_2107_13538.exists_distinct_leeDist_eq_two_pow_sub_two_iff`)**: Proves that for all $k \ge 2$ ($n = 2k \ge 4$) and even $q \ge 2$, there exist distinct $f_1, f_2 \in \mathrm{SB}_{\mathcal{GM}^q}^+(2k) \cup \mathrm{SB}_{\mathcal{GM}^q}^-(2k)$ with $\mathrm{dist}_L(f_1, f_2) = 2^{2k-2}$ if and only if $q = 2$.

---

### 3. Section 5 Theorem `` (`main.tex`, lines 550–556): Evenness of $n$

#### Source statement (`arXiv:2107.13538v1`, Section 5, lines 550–552)

> **Theorem (``).** *Let $n \geqslant 4$, then the linear span of sign functions of (anti-)self-dual gbent functions in $n$ variables has dimension $2^{n-1}$.*

#### Note

The statement omits the assumption that $n$ is **even**. In the proof (`main.tex`, lines 554–556), the theorem is deduced from Theorem 2 of Kutsenko (2020) for Boolean (anti-)self-dual bent functions ($q = 2$), which only exist when $n$ is even: for any odd $n$ and $q = 2$, $H_f(0) = \sum_{x \in \mathbb{F}_2^n} (-1)^{f(x)} \in \mathbb{Z}$ cannot satisfy $|H_f(0)|^2 = 2^n$, so $\mathrm{SB}_2^+(n) = \mathrm{SB}_2^-(n) = \emptyset$. In particular, for $n = 5 \ge 4$ and $q = 2$ (positive even), the linear span of sign functions of (anti-)self-dual gbent functions in $5$ variables has dimension $0 \ne 2^{5-1} = 16$.

#### Counterexample and sharp amended statement in Lean

In `Papers/arxiv_2107_13538/SignFunctions.lean`:

- **Counterexamples (`Papers.arxiv_2107_13538.counterexample_basis_generalized_selfDual_q2_n5`, `Papers.arxiv_2107_13538.counterexample_basis_generalized_antiSelfDual_q2_n5`)**: Prove that $\mathrm{SB}_2^+(5) = \emptyset$ and $\mathrm{SB}_2^-(5) = \emptyset$, so the $\mathbb{C}$-linear spans of their sign functions have dimension $\ne 2^{5-1}$.
- **Sharp amended theorems (`Papers.arxiv_2107_13538.finrank_span_signFun_selfDual`, `Papers.arxiv_2107_13538.finrank_span_signFun_antiSelfDual`)**: Prove that for every **even** $n \ge 4$ and positive even $q$, the $\mathbb{C}$-linear span of sign functions of self-dual (respectively, anti-self-dual) gbent functions in $n$ variables has dimension $2^{n-1}$.

## Source & Attribution

- **Title**: *On constructions and properties of self-dual generalized bent functions*
- **Author**: Aleksandr Kutsenko (Sobolev Institute of Mathematics & Novosibirsk State University, Novosibirsk, Russia)
- **Copyright**: Copyright © 2021 Aleksandr Kutsenko, retained under the Creative Commons Attribution 4.0 International license.
- **Source**: https://arxiv.org/abs/2107.13538 — formalized from version `arXiv:2107.13538v1` (28 July 2021).
- **Source Paper License**: Creative Commons Attribution 4.0 International (**CC BY 4.0**) — canonical summary https://creativecommons.org/licenses/by/4.0/ and full legal code https://creativecommons.org/licenses/by/4.0/legalcode.
- **Disclaimer of Warranties**: The original source paper is provided "as-is" without warranties or representations of any kind, as set forth in Section 5 (*Disclaimer of Warranties and Limitation of Liability*) of the CC BY 4.0 legal code (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: All Lean 4 modules in `Papers/arxiv_2107_13538/` (and `Papers/arxiv_2107_13538.lean`), together with this `README.md`, constitute an AI-generated formal mathematical translation and adaptation of `arXiv:2107.13538v1` in Lean 4, including first-principles proofs of cited prerequisites and sharp repaired formulations of two Lee-distance statements in Subsection 4.2 and the sign-span dimension theorem in Section 5. No endorsement by, or affiliation with, the original author is implied.

## Mathematical Scope

All results in Sections 2–7 of `arXiv:2107.13538v1` are proved from first principles under standard Lean axioms on canonical Mathlib algebraic and analytic types (`Fin n → ZMod 2`, `ZMod q`, `Matrix.orthogonalGroup (Fin k) (ZMod 2)`, `GaloisField 2 m`, and `ℂ`):

- **Prerequisite results proved from first principles** (no external axioms or unproved assumptions):
  - Binary Maiorana–McFarland self-dual Hamming distance spectrum (Kutsenko, 2018), proved via orthogonal-difference parity and cyclic permutation matrices in `HammingSpectrum.lean`.
  - Bivariate partial-spread ($\mathcal{PS}_{ap}$) Walsh–Hadamard transform duality (Martinsen–Meidl–Stănică, 2017) and the Seroussi–Lempel existence of self-dual $\mathbb{F}_2$-bases of $\mathbb{F}_{2^m}$ in `Dillon.lean`.
  - Iterative spanning of the $\pm 1$ Walsh–Hadamard eigenspaces $\ker(\mathcal{H}_n \mp I_{2^n})$ by Boolean self-dual and anti-self-dual bent sign vectors for even $n \ge 4$ (Kutsenko, 2020) in `SignFunctions.lean`.
  - Binary bit decomposition of $2^k$-ary self-dual gbent functions (Hodžić–Meidl–Pasalic, 2018, specialized to self-dual functions) via the irreducibility of $\Phi_{2^k}(X)$ over $\mathbb{Q}$ in `Properties.lean`.
- **Statement discrepancies documented in `## Formalization Notes`**:
  - Subsection 4.2 Proposition: for $q > 8$, constant-shift pairs at $r = 0$ have Lee distance $2^n < q \cdot 2^{n-3}$; we formalize both an explicit counterexample at $q = 10, n = 4$ and the sharp universal formula $\min(q \cdot 2^{2k-3}, 2^{2k})$ for all $k \ge 2$ and even $q \ge 2$.
  - Subsection 4.2 Corollary: the Reed–Muller comparison $2^{n-2}$ holds only for $q = 2$ with respect to the **Lee** metric (`exists_distinct_leeDist_eq_two_pow_sub_two_iff`), whereas Hamming distance $2^{n-2}$ is attained for every even $q \ge 2$ (`counterexample_corollary_hamming_q4_n4`).
  - Section 5 Theorem (``): the source statement writes $n \ge 4$ without specifying that $n$ is even, whereas for odd $n = 5$ and $q = 2$, $\mathrm{SB}_2^\pm(5) = \emptyset$ and the span has dimension $0 \ne 2^{5-1}$ (`counterexample_basis_generalized_selfDual_q2_n5`, `counterexample_basis_generalized_antiSelfDual_q2_n5`); we prove the sharp amended result for all even $n \ge 4$ (`finrank_span_signFun_selfDual`, `finrank_span_signFun_antiSelfDual`).
- **Non-theorem illustrative material**: Table 1 in Section 7 (``), which tabulates computational orbit sizes of quaternary self-dual bent functions in $4$ variables, is an illustrative example summary rather than a formal theorem statement.

## Section-to-Module Mapping

| Paper Section (`arXiv:2107.13538v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella export | [`Papers/arxiv_2107_13538.lean`](Papers/arxiv_2107_13538/) | Re-exports all modules below |
| **Section 2**: Notation (``) | [`Basic.lean`](Papers/arxiv_2107_13538/Basic.lean) | `GenBoolFun`, `omega`, `signFun`, `leeWeight`, `leeDist`, `genWalshHadamard`, `normHadamard`, `IsGbent`, `IsDualGbent`, `IsSelfDualGbent`, `IsAntiSelfDualGbent`, `selfDualGbentSet`, `antiSelfDualGbentSet` |
| **Section 3.1, 3.2, 3.4**: Direct sum, Maiorana–McFarland (``), and Iterative constructions (``) | [`Constructions.lean`](Papers/arxiv_2107_13538/Constructions.lean) | `isDualGbent_directSumList`, `isSelfDualGbent_directSum`, `genMMFun`, `isSelfDualGbent_genMMFun_iff`, `isAntiSelfDualGbent_genMMFun_iff`, `card_selfDualMMSet`, `card_antiSelfDualMMSet`, `isSelfDualGbent_iterative_one`, `isSelfDualGbent_iterative_two`, `isGbent_iterative_two` |
| **Section 3.3**: Dillon $\mathcal{PS}_{ap}$ functions (``) | [`Dillon.lean`](Papers/arxiv_2107_13538/Dillon.lean) | `dillonGenBoolFun`, `isSelfDualGbentOnField_dillon`, `IsSelfDualBasis`, `exists_selfDualBasis_finiteField`, `isSelfDualGbent_dillon_coord`, `exists_dillon_selfDual_witness` |
| **Section 4.1**: Hamming distance spectrum | [`HammingSpectrum.lean`](Papers/arxiv_2107_13538/HammingSpectrum.lean) | `hammingSpectrumSet`, `hammingSpectrum_bool_mm`, `hammingSpectrum_gen_mm_eq_bool` |
| **Section 4.2**: Lee distance spectrum & minimal Lee distance | [`LeeSpectrum.lean`](Papers/arxiv_2107_13538/LeeSpectrum.lean) | `leeSpectrumSet`, `leeSpectrum_gen_mm`, `counterexample_min_leeDist_q10_n4`, `leeDist_ge_min_gen_mm`, `exists_leeDist_eq_min_gen_mm`, `counterexample_corollary_hamming_q4_n4`, `exists_distinct_leeDist_eq_two_pow_sub_two_iff` |
| **Section 5**: Sign functions of (anti-)self-dual gbent functions (``, ``) | [`SignFunctions.lean`](Papers/arxiv_2107_13538/SignFunctions.lean) | `hadamardPlusEigenspace`, `hadamardMinusEigenspace`, `isCompl_hadamardEigenspaces`, `finrank_hadamardPlusEigenspace`, `card_selfDualGbentSet_two`, `finrank_span_signFun_selfDual`, `finrank_span_signFun_antiSelfDual`, `counterexample_basis_generalized_selfDual_q2_n5`, `counterexample_basis_generalized_antiSelfDual_q2_n5`, `signComponents_orthogonality` |
| **Section 6**: Upper bound, non-affinity, and two-variable symmetry (``) | [`Properties.lean`](Papers/arxiv_2107_13538/Properties.lean) | `card_selfDualGbentSet_two_pow_le`, `exists_selfDualGbent_three_eight`, `genAffineFun`, `not_isSelfDualGbent_genAffineFun`, `not_isAntiSelfDualGbent_genAffineFun`, `twoVarSymmetricFun`, `isSelfDualGbent_twoVarSymmetricFun_iff` |
| **Section 7**: Symmetries (``, ``) | [`Symmetries.lean`](Papers/arxiv_2107_13538/Symmetries.lean) | `extendedOrthAction`, `isSelfDualGbent_extendedOrthAction`, `isAntiSelfDualGbent_extendedOrthAction`, `selfDualEquivAntiSelfDual`, `card_selfDualGbentSet_eq_card_antiSelfDualGbentSet` |
