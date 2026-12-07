# On Positional Representation of Integer Vectors (`arXiv:2103.02599`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Edita Pelantová and Tomáš Vávra,
*On positional representation of integer vectors* (`arXiv:2103.02599`,
DOI `10.1016/j.laa.2021.10.018`).

## Scope

All compiled definitions, claims, lemmas, propositions, theorems, corollaries, and examples in
`main.tex` (up to `\end{document}`, excluding commented-out
sections) are formalized and proved unconditionally under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero extra axioms and zero external megatheorems. Four
intermediate statement-level discrepancies in the source preprint are documented with
machine-checked counterexamples and adjusted formulations in `## Formalization Notes`; all headline results
(Theorem 1, Corollary 2, Proposition 4, Theorem 16,
and the Section 4–5 examples) hold as stated.

## Module Structure

### Shared Library Foundations (`PaperLib`)

* [`PaperLib/LinearAlgebra/Jordan/RealJordan/Blocks.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/Jordan/RealJordan/Blocks.lean):
  concrete `2 × 2` conformal blocks, real and complex-conjugate real Jordan blocks,
  block-diagonal assembly `PaperLib.Matrix.realBlockDiag`, determinants, truncated Neumann-series inverses,
  and constructively weighted adapted Euclidean norms for contractive and expansive blocks.
* [`PaperLib/LinearAlgebra/Jordan/RealJordan/NormalForm.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/Jordan/RealJordan/NormalForm.lean):
  existence of the real Jordan normal form for arbitrary real square matrices
  (`PaperLib.Matrix.exists_realJordanForm`, `PaperLib.Matrix.exists_realJordanForm_gl`), determinant-modulus
  consequences, invariant spectral block projections onto the expansive, unimodular, and
  contractive subspaces, and asymptotic decay of negative powers on the expansive subspace.

### Paper Formalization (`Papers.arxiv_2103_02599`)

* [`Papers/arxiv-2103.02599.lean`](Papers/arxiv_2103_02599/): top-level umbrella re-exporting all
  paper modules.
* [`Papers/arxiv-2103.02599/Defs.lean`](Papers/arxiv_2103_02599/Defs.lean): integer-vector embedding `intCastVec`,
  nonsingular integer matrix powers `realZPow` via `GL ι ℝ`, finite positional representation sets
  `posFinSet` / `intPosFinSet`, perturbation set `perturbationSet`, close lattices
  `IsCloseToIntLattice` (Definition 3), rational denominator lattice `ratDenomLattice`,
  and matrix-power lattice `intZPowLattice`.
* [`Papers/arxiv-2103.02599/DenominatorCharacterization.lean`](Papers/arxiv_2103_02599/DenominatorCharacterization.lean):
  shift invariance and subgroup closure (Corollary 2 Part 1, Section 4 Lemma 14),
  basis-vector criterion (Claim 15 + counterexample without $\mathbb{Z}^m \subseteq
  \mathrm{Fin}_{\mathcal{D}}(M)$), modular nilpotence characterization (Theorem 16),
  unimodular collapse, and the Section 4 $2 \times 2$ examples (`M₁ = [[2, 1], [2, 2]]`,
  `M₂ = [[1, 2], [2, 2]]`).
* [`Papers/arxiv-2103.02599/ContractiveExpansiveBlocks.lean`](Papers/arxiv_2103_02599/ContractiveExpansiveBlocks.lean):
  adapted-norm contraction and eventual trapping for contractive blocks (Section 3.2,
  Lemma 10, Corollary 11), and coordinatewise rounding for
  expansive blocks (Section 3.3, Lemma 12, amended Corollary 13 with
  counterexamples).
* [`Papers/arxiv-2103.02599/UnimodularBlocks.lean`](Papers/arxiv_2103_02599/UnimodularBlocks.lean): block-pair Euclidean
  slices and threshold index (Section 3.1, Definition 5), five-point cross digits
  (Claims 6–7), one-step index descent for complex-conjugate and real
  $\lambda = \pm 1$ unimodular Jordan blocks (Lemma 8 and repaired real case with
  counterexample), and eventual stabilization (amended Corollary 9 with
  counterexample).
* [`Papers/arxiv-2103.02599/MainTheorem.lean`](Papers/arxiv_2103_02599/MainTheorem.lean): combined block-diagonal
  stabilization (Section 3.4, amended Claim A with counterexample, Claim B), finite prefix
  representation (Section 2, Proposition 4), main existence theorem
  (Section 2, Theorem 1), lattice equality existence corollary (Corollary 2
  Part 2), and the finite-digit upgrade of the Section 4 example.
* [`Papers/arxiv-2103.02599/Examples.lean`](Papers/arxiv_2103_02599/Examples.lean): unconditional formalizations of the
  Section 5 negative Tribonacci companion-matrix example (lines 822–838, containing
  eq. (9), including a self-contained proof of the finite base-$\beta$ representation
  in $\mathbb{Z}[\beta]$) and the quarter-turn rotation matrix example.

## Formalization Notes

Source: Edita Pelantová and Tomáš Vávra, *On positional representation of integer vectors*,
`arXiv:2103.02599` (`main.tex`, DOI
`10.1016/j.laa.2021.10.018`).

All main results of the paper — Theorem 1, Corollary 2, Proposition 4, Theorem 16, and all
Section 4–5 examples — hold as stated and
are formalized under standard Lean axioms. The four statement-level discrepancies below occur in
intermediate claims or auxiliary corollaries in the compiled TeX source; each is witnessed by a
machine-checked counterexample under the paper's standing assumptions and accompanied by its sharp
repair.

### 1. Real unimodular digit set remark (Section 3.1, lines 540–541)

- **Compiled statement**: Following Lemma 8, the remark on lines 540–541 states that
  in the real unimodular case $\lambda = \pm 1$, the digit set
  $\{(a_1, \dots, a_m)^T : a_i \in \{-1, 0, 1\}\}$ suffices for the one-step index-descent
  analogue of Lemma 8.
- **Counterexample**: [`Papers.arxiv_2103_02599.not_unimodularJordanOne_smallDigits_fin_two`](Papers/arxiv_2103_02599/UnimodularBlocks.lean)
  shows that for the $2 \times 2$ real Jordan block $J = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$
  ($m = 2$, $\lambda = 1$) and $\mathcal{D} = \{-1, 0, 1\}^2$, no positive thresholds
  $K_1, K_2 > 0$ satisfy the one-step index-descent inequalities uniformly over all
  $\varepsilon \in \mathcal{E} = \{\varepsilon \in \mathbb{R}^2 : \|\varepsilon\|_\infty < 1/3\}$.
  In brief, keeping $\mathrm{ind}(y) = 0$ on $x = (0, 0)$ and $x = (0, K_2 - 1/8)$ under
  $\varepsilon = (0, \pm 1/4)$ forces $K_2 > 5/8$, after which at $x = (K_1 + 2, K_2 - 1/8)$ with
  $\varepsilon = 0$ the superdiagonal coupling $K_2 - 1/8 > 1/2$ outweighs any digit $d_1 \le 1$,
  preventing $|y_1| \le |x_1| - 1/2$.
- **Formalization**: Using the scaled one-dimensional cross digits $\{0, \pm 3 q_i\}$ (directly analogous
  to the $2 \times 2$ cross digits of Claim 6) restores one-step index descent
  (`exists_digitSet_unimodularJordanOne`, `exists_feedback_unimodularJordanOne`) and eventual
  orbit boundedness (`unimodularJordanOne_eventually_bounded`).

### 2. Quantifier order between digits and perturbations (Corollary 9, lines 544–556; Corollary 13, lines 646–657; Claim A, lines 691–696)

- **Compiled statements**: Corollary 9 (lines 544–556), Corollary 13
  (lines 646–657), and Section 3.4 Claim A (lines 691–696) quantify the digit sequence
  $(d_{i+1})_{i \in \mathbb{N}}$ existentially before universally quantifying over all perturbation
  sequences $(\varepsilon_{i+1})_{i \in \mathbb{N}}$ in $\mathcal{E}$.
- **Counterexamples**:
  - [`Papers.arxiv_2103_02599.not_unitCoro_exists_forall_fin_one`](Papers/arxiv_2103_02599/UnimodularBlocks.lean) and
    [`Papers.arxiv_2103_02599.not_unitCoro_index_exists_forall_fin_one`](Papers/arxiv_2103_02599/UnimodularBlocks.lean):
    for the $1 \times 1$ unimodular Jordan block $J = (1)$, any finite digit set
    $\mathcal{D} \subset \mathbb{Z}^1$, and any initial point $x \in \mathbb{R}^1$, comparing the
    constant perturbations $\varepsilon_n = 0$ and $\varepsilon'_n = 1/4$ gives linear drift
    $x'^{(N)} - x^{(N)} = N / 4 \to \infty$, so no single digit sequence keeps norms uniformly
    bounded (or $\mathrm{ind}(x^{(N)}) = 0$) over all perturbation sequences.
  - [`Papers.arxiv_2103_02599.not_expandCoro_exists_forall`](Papers/arxiv_2103_02599/ContractiveExpansiveBlocks.lean):
    for the $1 \times 1$ expansive Jordan block $J = (2)$ at $x = 0$ ($\|x\|_\infty \le 1$),
    comparing $\varepsilon_n = 0$ and $\varepsilon'_n = 1/4$ gives exponential drift
    $x'^{(N)} - x^{(N)} = (2^N - 1)/4$, precluding eventual $\|x^{(N)}\|_\infty < 1$ for any
    perturbation-independent digit sequence.
  - [`Papers.arxiv_2103_02599.not_claimA_exists_forall`](Papers/arxiv_2103_02599/MainTheorem.lean):
    for the single-block real Jordan form $J = (1)$ at $x = 0$ ($\|\pi_e(0)\|_\infty = 0 \le 1$),
    no fixed digit sequence and constant $C$ keep $\|x^{(N)}\|_\infty < C$ uniformly across all
    perturbation sequences in $\mathcal{E}$.
- **Formalization**: Choosing digits via a uniform state-feedback selector $d_{n+1} = d(x^{(n)})$ — and
  in particular reversing the quantifiers to $\forall (\varepsilon_n), \exists (d_n)$ — makes all
  three results true (`unimodularJordanTwo_eventually_bounded`,
  `unimodularJordanOne_eventually_bounded`, `expansiveRealJordanBlock_eventually_lt`,
  `expansiveRealJordanBlock_forall_exists_eventually_lt`,
  `exists_blockDiag_feedback_eventually_bounded`, `claimA_eventually_bounded`). This feedback form
  is exactly what is needed to deduce Claim B (`exists_closeLattice_orbit_eventually_bounded`),
  Proposition 4, and Theorem 1 as stated.

### 3. Omitted initial-norm hypothesis in Corollary 13 (Section 3.3, lines 646–657)

- **Compiled statement**: Corollary 13 (lines 646–657) takes $\mathcal{D}$ as in
  Lemma 12 and quantifies over all $x \in \mathbb{R}^m$, omitting the initial bound
  $\|x\|_\infty \le 1$ assumed in Lemma 12 (line 636) and in Claim A (line 692).
- **Counterexample**: [`Papers.arxiv_2103_02599.not_expandCoro_without_norm_le_one`](Papers/arxiv_2103_02599/ContractiveExpansiveBlocks.lean)
  shows that for $J = (2)$ and the digit set
  $\mathcal{D} = \{d \in \mathbb{Z} : |d| \le 2|\lambda| + 2 + 1/3\}$ constructed in the proof of
  Lemma 12, starting at $x = 10$ with $\varepsilon_n = 0$ yields $x^{(n)} \ge 10$ for
  every $n \in \mathbb{N}$ and every digit sequence in $\mathcal{D}$, so $\|x^{(N)}\|_\infty < 1$
  never holds.
- **Formalization**: Restoring $\|x\|_\infty \le 1$ alongside the feedback/quantifier-order repair yields
  `expansiveRealJordanBlock_eventually_lt` and
  `expansiveRealJordanBlock_forall_exists_eventually_lt`, matching the hypothesis
  $\|\pi_e(x)\|_\infty \le 1$ under which the corollary is applied in Section 3.4.

### 4. Implicit integer-covering assumption in Claim 15 (Section 4, lines 755–768)

- **Compiled statement**: Claim 15 (line 755) asserts the equivalence
  $\mathrm{Fin}_{\mathcal{D}}(M) = \bigcup_{k \in \mathbb{N}} \frac{1}{\Delta^k}\mathbb{Z}^m
  \iff \forall i \in \{1, \dots, m\},\; \exists \ell_i \in \mathbb{N},\;
  \frac{1}{\Delta} e_i \in M^{-\ell_i}(\mathbb{Z}^m)$
  without stating the hypothesis $\mathbb{Z}^m \subseteq \mathrm{Fin}_{\mathcal{D}}(M)$ that is
  invoked on line 764 via Item (3) of Lemma 14 and stated explicitly in
  Theorem 16 (line 772).
- **Counterexample**: [`Papers.arxiv_2103_02599.not_claimC1_without_intRange_subset`](Papers/arxiv_2103_02599/DenominatorCharacterization.lean)
  shows on the canonical binary system $M = (2)$ ($\Delta = 2$) with digit set
  $\mathcal{D} = \{0, 1\}$ (discussed on line 742) that $0 \in \mathcal{D}$ and
  $\frac{1}{2} e_1 \in M^{-1}(\mathbb{Z})$, yet $-1 \notin \mathrm{Fin}_{\mathcal{D}}(M)$, so
  $\mathrm{Fin}_{\mathcal{D}}(M) \neq \bigcup_{k \in \mathbb{N}} \frac{1}{2^k}\mathbb{Z}$.
- **Formalization**: The $(\Rightarrow)$ implication holds unconditionally
  (`basisVec_mem_of_intPosFinSet_eq_ratDenomLattice`), the full equivalence holds unconditionally
  for $\bigcup_{n \in \mathbb{Z}} M^n \mathbb{Z}^m$
  (`intZPowLattice_eq_ratDenomLattice_iff_basisVec_mem`), and the full equivalence for
  $\mathrm{Fin}_{\mathcal{D}}(M)$ holds once $\mathbb{Z}^m \subseteq \mathrm{Fin}_{\mathcal{D}}(M)$
  is made explicit (`intPosFinSet_eq_ratDenomLattice_iff_basisVec_mem`).

## Source & Attribution

- **Title**: *On positional representation of integer vectors*
- **Author(s)**: Edita Pelantová, Tomáš Vávra
- **Copyright**: Copyright © 2022 Edita Pelantová, Tomáš Vávra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.02599 (`arXiv:2103.02599v1`); DOI: https://doi.org/10.1016/j.laa.2021.10.018; Linear Algebra and its Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
