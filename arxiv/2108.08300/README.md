# Renormalized Wolfram Model Exhibiting Non-Relativistic Quantum Behavior (`arXiv:2108.08300v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of José Manuel Rodríguez Caballero, *Renormalized Wolfram model exhibiting
non-relativistic quantum behavior*, `arXiv:2108.08300v1` (`2021-08-17`), compiled from
`JMRCaballero.tex`
together with Figures 1–2 (`pic1.png`, `pic2.png`).

## Scope

- Every definition, concrete example (Figures 1 and 2 for $K = 2$ up to level $3$), structural
  property, Schrödinger ODE derivation and uniqueness theorem, matrix-exponential compound-limit
  formula, and continuum template limit in the paper is formalized inside
  `namespace Papers.arxiv_2108_08300` strictly under standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`).
- **Minor repairable normalization discrepancy (Section 4)**: At `JMRCaballero.tex:121`, the paper
  states $\lim_{K \to \infty} (1 / K^K)^t |T_{\lfloor tK \rfloor}\rangle = |\Psi(t)\rangle$.
  As detailed in [Formalization Notes](#formalization-notes), this literal expression holds if and only if
  $t \in \mathbb{N}$ (`tendsto_paper_normalized_template_iff`), fails for every non-integer
  $t \ge 0$ (`not_tendsto_paper_normalized_template_of_non_nat`; e.g., collapsing to $0$ along
  odd $K$ at $t = 1/2$), and is sharply repaired for all $t \ge 0$ by the exact norm-cancelling
  prefactor $1 / K^{\lfloor tK \rfloor}$ (`tendsto_normalized_template_floor`).
- **Domain notes**: Following Section 2 (`K` a positive integer), the coarse-graining of `initWord K`
  (`a_0 ≠ a_K`) uses `0 < K`, and the level-index continuum limit uses $t \ge 0$ so that
  $\lfloor tK \rfloor \in \mathbb{N}$ indexes multiway levels, while the Schrödinger equation and
  $\exp(-i t \sigma_x)|0\rangle = |\Psi(t)\rangle$ are proved for all $t \in \mathbb{R}$.

## Source & Attribution

- **Title**: *Renormalized Wolfram model exhibiting non-relativistic quantum behavior*
- **Author(s)**: José Manuel Rodríguez Caballero
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2108.08300 (`arXiv:2108.08300v1`); arXiv quant-ph (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- [`Papers/arxiv_2108_08300.lean`](Papers/arxiv_2108_08300/) (`Papers.arxiv_2108_08300`):
  Root umbrella module re-exporting all formalization components.
- [`Papers/arxiv_2108_08300/WolframModel.lean`](Papers/arxiv_2108_08300/WolframModel.lean):
  Section 2 and Figure 1 (`pic1.png`) — alphabet `Fin (K + 1)`, words in
  `FreeMonoid (Fin (K + 1))`, right-concatenation rule `wolframRuleList` / `wolframStep`,
  multiway levels `wolframLevelList` / `wolframLevel`, initial word `initWord`, cardinality and
  duplicate-freeness theorems, and explicit $K = 2$ multiway levels $0$–$3$.
- [`Papers/arxiv_2108_08300/Renormalization.lean`](Papers/arxiv_2108_08300/Renormalization.lean):
  Section 3, Figure 2 (`pic2.png`), and the Pauli-$x$ Hamiltonian — computational basis vectors
  `ket`, `ket0`, `ket1` in `Fin 2 → ℂ`, `pauliX` via `TauCeti.pauli ![1, 0, 0]`, word
  coarse-graining `coarseGrain`, renormalized rule multiset `renormRuleMultiset`, renormalized
  evolution `renormStep` / `renormLevel`, intertwining `renormStep_coarseGrain` /
  `renormLevel_eq_map_coarseGrain`, concrete $K = 2$ levels $0$–$3$, and templates
  `template K k = |T_k⟩` with their matrix-power formula `template_eq_inv_pow_mulVec`.
- [`Papers/arxiv_2108_08300/SchrodingerLimit.lean`](Papers/arxiv_2108_08300/SchrodingerLimit.lean):
  Section 4 — wave function `psi`, Schrödinger ODE `I_smul_deriv_psi`, uniqueness
  `schrodinger_unique` via `TauCeti.eq_dysonSeriesLeft_apply`, matrix exponential identity
  `exp_neg_I_smul_pauliX_mulVec_ket0`, compound-interest matrix limit
  `tendsto_exp_neg_I_smul_pauliX`, sharp continuum limit `tendsto_normalized_template_floor`,
  integer-time convergence `tendsto_paper_normalized_template_of_nat`, and non-integer disproofs
  `not_tendsto_paper_normalized_template_half` and
  `not_tendsto_paper_normalized_template_of_non_nat`.
- [`PaperLib/Analysis/Matrix/ExponentialLimit.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Matrix/ExponentialLimit.lean):
  Reusable Banach-algebra and square-matrix exponential product formulas
  `NormedSpace.tendsto_one_add_smul_pow_exp_of_tendsto`,
  `NormedSpace.tendsto_one_add_inv_smul_pow_floor_exp`,
  `Matrix.tendsto_one_add_inv_smul_pow_exp`, and
  `Matrix.tendsto_one_add_inv_smul_pow_mulVec_exp` underlying Section 4.

## Source Correspondence

| Source section (`JMRCaballero.tex`) | Content | Key Lean declarations |
| :--- | :--- | :--- |
| Section 1 (lines 40–45) | Background & motivation prose | No formal mathematical claims |
| Section 2 (lines 46–65) | Alphabet $\Sigma$, $\Omega$, multiway levels | `wolframRuleList`, `wolframStep`, `wolframLevel`, `initWord`, `wolframLevel_card`, `wolframLevel_nodup` |
| Figure 1 (`pic1.png`, line 63) | $K = 2$, $w_0 = a_0$ multiway tree (levels $0$–$3$) | `wolframLevel_two_initWord_{zero..three}_card`, `wolframLevelList_two_initWord_{zero..three}` |
| Section 3 (lines 66–102) | Coarse-graining, $\omega$, renormalized levels, $\|T_k\rangle$ | `countLast`, `coarseGrain`, `renormRuleMultiset`, `renormStep`, `renormLevel`, `renormLevel_eq_map_coarseGrain`, `template`, `template_eq_pow_mulVec`, `template_eq_inv_pow_mulVec` |
| Figure 2 (`pic2.png`, line 96) | $K = 2$, $\|0\rangle$ renormalized tree (levels $0$–$3$) | `renormLevel_two_ket0_{zero..three}`, `template_two_{zero..three}` |
| Section 4 (lines 104–116) | Pauli-$x$ Schrödinger ODE & $\|\Psi(t)\rangle$ | `pauliX`, `psi`, `hasDerivAt_psi`, `I_smul_deriv_psi`, `schrodinger_unique`, `exp_neg_I_smul_pauliX_mulVec_ket0` |
| Section 4 (lines 124–127) | Matrix exponential formula $\lim_{n\to\infty}(1 + n^{-1} M)^n = e^M$ | `Matrix.tendsto_one_add_inv_smul_pow_exp`, `tendsto_exp_neg_I_smul_pauliX` |
| Section 4 (lines 119–122) | Normalized template limit & sharp repair | `tendsto_normalized_template_floor`, `tendsto_paper_normalized_template_nat`, `tendsto_paper_normalized_template_half_odd_subseq`, `not_tendsto_paper_normalized_template_of_non_nat`, `tendsto_paper_normalized_template_iff` |
| Conclusions / Ack. (lines 130–142) | Discussion & bibliography prose | No formal mathematical claims |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2108_08300'
```

## Formalization Notes

This document records statement discrepancies identified while formalizing José Manuel Rodríguez
Caballero, *Renormalized Wolfram model exhibiting non-relativistic quantum behavior*,
`arXiv:2108.08300v1` (`2021-08-17`), from `JMRCaballero.tex`.
All counterexamples, characterizations, and repairs below are formalized in Lean 4 strictly under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Normalization prefactor in the continuum limit (Section 4)

- **Source location**: `JMRCaballero.tex:121` (`arXiv:2108.08300v1`,
  Section 4, "Schrödinger equation").
- **Compiled statement**: For the $k$-th template $|T_k\rangle$ and the Pauli-$x$ wave function
  $|\Psi(t)\rangle = (\cos t)|0\rangle - i(\sin t)|1\rangle$, the paper writes:
  $$\lim_{K \to \infty} \left(\frac{1}{K^K}\right)^t |T_{\lfloor tK \rfloor}\rangle = |\Psi(t)\rangle.$$

### Mathematical discrepancy

By `Papers.arxiv_2108_08300.template_eq_inv_pow_mulVec`
(`Papers/arxiv_2108_08300/Renormalization.lean`), for every positive integer $K$ and every
$k \in \mathbb{N}$,
$$|T_k\rangle = K^k \left(I + \frac{1}{K}(-i \sigma_x)\right)^k |0\rangle.$$
Setting $k = \lfloor tK \rfloor$ for $t \ge 0$, the matrix-power vector
$\bigl(I + K^{-1}(-i \sigma_x)\bigr)^{\lfloor tK \rfloor} |0\rangle$ converges to
$\exp(-i t \sigma_x)|0\rangle = |\Psi(t)\rangle \ne 0$ as $K \to \infty$
(`Papers.arxiv_2108_08300.tendsto_inv_pow_floor_smul_template`,
`Papers.arxiv_2108_08300.exp_neg_I_smul_pauliX_mulVec_ket0`,
`Papers.arxiv_2108_08300.psi_ne_zero`).

However, the paper's scalar prefactor $(1 / K^K)^t = K^{-tK}$ cancels $K^{tK}$ rather than
$K^{\lfloor tK \rfloor}$, leaving a residual prefactor
$$\left(\frac{1}{K^K}\right)^t K^{\lfloor tK \rfloor} = K^{-(tK - \lfloor tK \rfloor)} = K^{-\{tK\}}.$$
Whenever $t \ge 0$ is not a natural number, the fractional parts $\{tK\}$ do not converge to $0$
as $K \to \infty$, so $K^{-\{tK\}}$ does not converge to $1$ and the literal sequence does not
converge to $|\Psi(t)\rangle$.

### Formalized disproofs and characterization

All of the following theorems live in `Papers/arxiv_2108_08300/SchrodingerLimit.lean` inside
`namespace Papers.arxiv_2108_08300` and use only standard Lean axioms:

1. **Explicit counterexample at $t = 1/2$**:
   - `Papers.arxiv_2108_08300.tendsto_paper_normalized_template_half_odd_subseq`: along the odd
     subsequence $K = 2m + 1$, $\{K / 2\} = 1/2$, so the scaled sequence equals
     $(2m + 1)^{-1/2} (I + (2m + 1)^{-1}(-i\sigma_x))^m |0\rangle$ and converges to $0$.
   - `Papers.arxiv_2108_08300.not_tendsto_paper_normalized_template_half`: since
     $|\Psi(1/2)\rangle \ne 0$, the sequence $(1 / K^K)^{1/2} |T_{\lfloor K / 2 \rfloor}\rangle$
     does not converge to $|\Psi(1/2)\rangle$.
2. **General refutation for all non-integer $t \ge 0$**:
   - `Papers.arxiv_2108_08300.not_tendsto_paper_normalized_template_of_non_nat`: for every real
     $t \ge 0$ with $\forall n \in \mathbb{N},\; t \ne n$, the literal normalized sequence fails to
     converge to $|\Psi(t)\rangle$.
3. **Verbatim integer-time truth and exact iff characterization**:
   - `Papers.arxiv_2108_08300.tendsto_paper_normalized_template_nat` and
     `Papers.arxiv_2108_08300.tendsto_paper_normalized_template_of_nat`: when $t = n \in
     \mathbb{N}$, $\{nK\} = 0$ and the paper's literal formula holds verbatim.
   - `Papers.arxiv_2108_08300.tendsto_paper_normalized_template_iff`: for $t \ge 0$, the literal
     formula converges to $|\Psi(t)\rangle$ if and only if $\exists n \in \mathbb{N},\; t = n$.

### Sharp repair

Replacing the prefactor $(1 / K^K)^t$ by $1 / K^{\lfloor tK \rfloor}$ cancels $K^{\lfloor tK \rfloor}$
exactly and establishes convergence to $|\Psi(t)\rangle$ for every real $t \ge 0$:

- `Papers.arxiv_2108_08300.tendsto_normalized_template_floor`: for all $t \ge 0$,
  $$\lim_{K \to \infty} \frac{1}{K^{\lfloor tK \rfloor}} |T_{\lfloor tK \rfloor}\rangle = |\Psi(t)\rangle.$$
- `Papers.arxiv_2108_08300.tendsto_inv_pow_floor_smul_template`: equivalent inverse-power form
  $(K^{\lfloor tK \rfloor})^{-1} |T_{\lfloor tK \rfloor}\rangle \to |\Psi(t)\rangle$.

No other compiled statement discrepancies were found in `JMRCaballero.tex`.
