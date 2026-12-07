# An Explicit Formula of Powers of the $2 \times 2$ Quantum Matrices and Its Applications

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Genki Shibukawa's paper *An explicit formula of powers of the $2\times 2$
quantum matrices and its applications* (`arXiv:2112.15464v1`).

## Formalization Notes

The core results and proof methods of Genki Shibukawa, *An explicit formula of powers of the
$2\times 2$ quantum matrices and its applications* (`arXiv:2112.15464v1`), are mathematically sound.
During formalization of `arXiv:2112.15464v1`, four minor exponent-sign and boundary-index
discrepancies were noted in displayed formulas and remarks; each is amended in its sharp form and
accompanied by a machine-checked counterexample on a concrete noncommutative $2 \times 2$ quantum
matrix over $\mathbb{Q}$.

---

### 1. Corollary 1.3, Eq. (1.15) (`main.tex` lines 287–290)

- **Source location (`arXiv:2112.15464v1`)**: Section 1, Corollary 1.3, Eq. (1.15)
  (`main.tex` lines 279–293).
- **Note**: For a positive integer $m$, the second equality for $\hat{d}_m$ is printed with
  negative exponents of $q$:
  $$\hat{d}_m = q^{-\frac{m-1}{2}} f_{m-1}(\tau') \hat{d} - q^{-\frac{m}{2}} \delta f_{m-2}(\tau') = a_m.$$
  Since $\hat{A}$ is a $q^{-1}$-quantum matrix with $\hat{d} = a$ and $\hat{d}_m = a_m$, applying
  $q \mapsto q^{-1}$ to the $\tau'$-expression for $d_m$ in Eq. (1.11) (`main.tex`
  lines 234–237) — or comparing directly with Eq. (1.8) (`main.tex` lines 205–207) —
  flips the exponents to $+\frac{m-1}{2}$ and $+\frac{m}{2}$.
- **Counterexample**: `QuantumTorus.quantumAdjoint_pow_two_apply_11_ne_neg_exp_left` (`Powers.lean`)
  verifies on the noncommutative determinant-$1$ quantum matrix
  `QuantumTorus.witnessQuantumMatrix` over $\mathbb{Q}$ at $q = 4$ ($q^{1/2} = 2$) and $m = 2$ that
  $(\hat{M}^2)_{1,1} \ne q^{-1/2} f_1(\tau', \delta) \hat{M}_{1,1} - q^{-1} \delta f_0(\tau', \delta)$.
- **Formalized statement**: `Matrix.IsQuantumMatrix.quantumAdjoint_pow_apply_11_eq_left` (`Powers.lean`)
  proves for all $m \ge 1$:
  $$\hat{d}_m = q^{\frac{m-1}{2}} f_{m-1}(\tau', \delta) \hat{d} - q^{\frac{m}{2}} \delta f_{m-2}(\tau', \delta).$$

---

### 2. Theorem 1.4, Eq. (1.18) (`main.tex` line 324)

- **Source location (`arXiv:2112.15464v1`)**: Section 1, Theorem 1.4, Eq. (1.18)
  (`main.tex` lines 317–325).
- **Note**: In the $m \ge n$ case of
  $-q^m c_m a_n + a_m c_n = c_n d_m - q^m d_n c_m$, the right-hand side is printed as
  $-q^{n-m} \delta^n c_{m-n}$. In the proof in Section 3 (Eq. (3.3), `main.tex` line 509),
  the $(1, 0)$ entry of $\delta^n \hat{A}^{m-n}$ is derived via $\hat{c}_{m-n} = -q^{m-n} c_{m-n}$
  as $-q^{m-n} \delta^n c_{m-n}$; the statement on line 324 carries $n - m$ in place of $m - n$.
- **Counterexample**: `QuantumTorus.vzw_rel3_two_one_ne_neg_sub_exp` (`Applications.lean`) verifies
  on `QuantumTorus.witnessQuantumMatrix` ($q = 4$ over $\mathbb{Q}$) at strictly positive integers
  $m = 2, n = 1$ ($m \ge n$) that $-q^2 c_2 a_1 + a_2 c_1 \ne -q^{1-2} \delta^1 c_{2-1}$.
- **Formalized statement**: `Matrix.IsQuantumMatrix.vzw_rel3_left` and
  `Matrix.IsQuantumMatrix.vzw_rel3_right` (`Applications.lean`) prove for all $m, n \in \mathbb{N}$
  that the $m \ge n$ branch equals $-q^{m-n} \delta^n c_{m-n}$.

---

### 3. Remark 2.2 (2), Extension of Corollary 1.2 to $n = 0$ (`main.tex` line 423)

- **Source location (`arXiv:2112.15464v1`)**: Section 2, Remark 2.2 (2) (`main.tex` lines 399–423).
- **Note**: After establishing the alternative diagonal formulas Eq. (2.2) and
  Eq. (2.3) (which involve $f_n$ and $f_{n-1}$ and hold for all $n \ge 0$, including
  $n = 0$), line 423 remarks that Corollary 1.2 is therefore also
  true for $n = 0$. However, Eqs. (1.8) and (1.11) in
  Corollary 1.2 evaluate $f_{n-2}(\tau)$ at $n = 0$, i.e. $f_{-2}(\tau)$ (left undefined in
  `main.tex` lines 80 and 175), and require $1 = a_0 = q^{1/2} a f_{-1}(\tau) - \delta f_{-2}(\tau) = -\delta f_{-2}(\tau)$,
  which admits a solution $f_{-2}(\tau) = -\delta^{-1}$ only when the quantum determinant $\delta$
  is invertible.
- **Counterexample**: `QuantumMatrixTwo.not_exists_pow_zero_apply_00_eq_sub_qDet_mul` (`Powers.lean`)
  proves over Manin's coordinate algebra $\mathcal{A}_q(\mathrm{Mat}(2))$ (`QuantumMatrixTwo ℚ (twoUnit ^ 2)`
  at $q = 4$) that no element $z$ in the algebra satisfies
  $(A^0)_{0,0} = q^{1/2} a f_{-1}(\tau, \delta) - \delta z$.
- **Amended statements**: `Matrix.IsQuantumMatrix.pow_apply_00_eq_chebyshev_sub_right`,
  `pow_apply_00_eq_chebyshev_sub_left`, `pow_apply_11_eq_chebyshev_sub_right`,
  `pow_apply_11_eq_chebyshev_sub_left`, `pow_apply_01_eq_right`, `pow_apply_01_eq_left`,
  `pow_apply_10_eq_right`, and `pow_apply_10_eq_left` (`Powers.lean`) hold unconditionally for all
  $n \in \mathbb{N}$ (including $n = 0$), while `Matrix.pow_zero_apply_00_eq_of_unit_quantumDet`
  records the $n = 0$ identity via $f_{-2} = -\delta^{-1}$ whenever $\delta$ is a unit.

---

### 4. Remark 2.2 (3), Higher Twisted Traces $\tau_n$ and $\tau'_n$ (`main.tex` lines 426–439)

- **Source location (`arXiv:2112.15464v1`)**: Section 2, Remark 2.2 (3) (`main.tex` lines 424–440).
- **Note**:
  1. In `main.tex` lines 426–427, the trace expansions
     $\tau_n := \mathrm{tr}(A^n C^n) = q^{n/2} a_n + q^{-n/2} b_n$ and
     $\tau'_n := \mathrm{tr}(C^{-n} A^n) = q^{-n/2} a_n + q^{n/2} b_n$ print the off-diagonal
     entry $b_n$ in place of the diagonal entry $d_n$.
  2. From the valid second-order recurrences Eq. (2.4)
     ($\tau_{n+1} = \tau_n \tau - \tau_{n-1} \delta$, $\tau'_{n+1} = \tau'_n \tau' - \tau'_{n-1} \delta$
     for $n \ge 1$) and $\tau_1 = \tau$, $\tau'_1 = \tau'$, `main.tex` line 438 concludes
     $\tau_n = f_n(\tau)$ and $\tau'_n = f_n(\tau')$. Because $\tau_0 = \mathrm{tr}(E_2) = 2$
     whereas $f_0(\tau) = 1$ (so $\tau_2 = \tau^2 - 2\delta$ whereas $f_2(\tau) = \tau^2 - \delta$),
     the twisted traces instead satisfy the Chebyshev-of-the-first-kind relation
     $\tau_n = f_n(\tau, \delta) - \delta f_{n-2}(\tau, \delta)$ for $n \ge 1$.
- **Counterexamples**: `QuantumTorus.quantumTraceRightPow_one_ne_offDiag_sum`,
  `QuantumTorus.quantumTraceRightPow_two_ne_bivariateChebyshev`, and
  `QuantumTorus.quantumTraceLeftPow_two_ne_bivariateChebyshev` (`Powers.lean`) refute the $b_n$
  expansion at $n = 1$ and the $\tau_2 = f_2(\tau, \delta)$ / $\tau'_2 = f_2(\tau', \delta)$
  equalities at $n = 2$ on `QuantumTorus.witnessQuantumMatrix` over $\mathbb{Q}$.
- **Amended statements**: `Matrix.quantumTraceRightPow_apply`, `Matrix.quantumTraceLeftPow_apply`,
  `Matrix.IsQuantumMatrix.quantumTraceRightPow_add_one`,
  `Matrix.IsQuantumMatrix.quantumTraceLeftPow_add_one`,
  `Matrix.IsQuantumMatrix.quantumTraceRightPow_eq_bivariateChebyshev_sub`, and
  `Matrix.IsQuantumMatrix.quantumTraceLeftPow_eq_bivariateChebyshev_sub` (`Powers.lean`).

## Source & Attribution

- **Title**: *An explicit formula of powers of the $2\times 2$ quantum matrices and its
  applications*
- **Author**: Genki Shibukawa
- **Copyright**: Copyright © 2021 Genki Shibukawa (retained under the Creative Commons Attribution
  4.0 International license)
- **Source**: https://arxiv.org/abs/2112.15464 — formalized version: `arXiv:2112.15464v1`
  (submitted 31 December 2021; MSC 2020: 16T20, 33C45, 81R50)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is licensed without warranties of any kind, as
  set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2112_15464.lean` and
  `Papers/arxiv_2112_15464/*.lean`, together with `README.md`, are an AI-generated
  formalization adapted from `arXiv:2112.15464v1`, translating its definitions, lemmas, theorems,
  corollaries, remarks, and proofs into machine-checked Lean 4 and documenting minor statement
  discrepancies in `## Formalization Notes`. No endorsement by, or affiliation with, the original author or
  copyright holder is implied.

## Mathematical Scope & Verification Summary

Every definition, lemma, theorem, corollary, and mathematical remark across Sections 1–3 of
`arXiv:2112.15464v1` is formalized and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no external axiomatized theorems and no unproven
conjectural assumptions.

Key mathematical features of the formalization:

1. **Natural ring and algebra generality**: Whereas the preprint fixes a base field $k$, all
   results are proved over an arbitrary commutative ring `R` and a not-necessarily-commutative
   `R`-algebra `A`, parameterized by a unit `q : Rˣ` (or `v : Rˣ` with $q = v^2$ where
   half-integral powers $q^{\pm 1/2}$ appear explicitly in the statement).
2. **Square-root-free Vokos–Zumino–Wess and $q^n$-closure theorems**: Theorem 1.4
   and Corollary 3.1 involve only integer powers of
   $q$, while Shibukawa's proof routes through the half-power weight matrix
   $C = \mathrm{diag}(q^{1/2}, q^{-1/2})$. By constructing the universal quadratic extension
   $A[t]/(t^2 - q)$ (`QuantumSqrtExt q A`) and lifting along its injective canonical embedding
   `QuantumSqrtExt.inlRingHom q A`, Theorem 1.4, Corollary 3.1, and the matrix adjoint power law
   $\hat{M}_q^m = \widehat{M^m}_{q^m}$ are proved unconditionally for arbitrary `q : Rˣ` without
   requiring $q$ to admit a square root in `R`.
3. **Canonical quantum-group instantiations**: The predicates and main theorems are connected
   directly to Manin's universal $2 \times 2$ quantum matrix bialgebra $M_q(2; R)$
   (`QuantumMatrixTwo R q`), the quantum special linear Hopf algebra $\mathrm{SL}_q(2; R)$
   (`QuantumSL2 R q`), and concrete noncommutative matrices over the rational quantum torus
   (`QuantumTorus`).
4. **Statement discrepancies**: Minor exponent-sign and boundary-index slips in Corollary 1.3
   (Eq. (1.15)), Theorem 1.4 (Eq. (1.18)), and Remark 2.2 (2)–(3)
   are documented in `## Formalization Notes` alongside their amended statements and concrete
   noncommutative counterexamples.

## Module Structure & Source Mapping

| Module | Paper Coverage (`arXiv:2112.15464v1`) | Principal Lean Declarations |
|:--- |:--- |:--- |
| [`Chebyshev.lean`](Papers/arxiv_2112_15464/Chebyshev.lean) | Section 1 (Eq. (1.1), $f_n(x, y)$, $U_n(x)$, Eq. (1.3)) | `Polynomial.Chebyshev.bivariateChebyshev`, `bivariateChebyshev_add_one_left`, `bivariateChebyshev_one_right_eq_eval_S`, `Matrix.pow_fin_two_eq_bivariateChebyshev` |
| [`QuantumMatrix.lean`](Papers/arxiv_2112_15464/QuantumMatrix.lean) | Section 1 & Section 3 (Eq. $(R_q)$, $\hat{A}$, Eq. (1.5), $\delta$, $C$, $\tau, \tau'$) | `Matrix.IsQuantumMatrix`, `Matrix.quantumAdjoint`, `Matrix.quantumDet`, `Matrix.quantumWeightPow`, `Matrix.quantumTraceRight`, `Matrix.quantumTraceLeft`, `QuantumSqrtExt` |
| [`Powers.lean`](Papers/arxiv_2112_15464/Powers.lean) | Theorem 1.1, Corollary 1.2, Corollary 1.3, Lemma 2.1 (Eq. (2.1)), Remark 2.2 (1)–(3) | `Matrix.IsQuantumMatrix.sq_eq_mul_quantumWeightPow_sub`, `pow_eq_right`, `pow_eq_left`, `pow_apply_00_eq_right`–`pow_apply_11_eq_left`, `quantumAdjoint_pow`, `quantumTraceRightPow_add_one` |
| [`Applications.lean`](Papers/arxiv_2112_15464/Applications.lean) | Theorem 1.4, Section 3 (Eqs. (3.1)–(3.3)), Corollary 3.1 | `Matrix.IsQuantumMatrix.quantumAdjoint_pow_mul_pow`, `vzw_rel1_left`–`vzw_rel5`, `Matrix.IsQuantumMatrix.pow`, `Matrix.IsQuantumMatrix.quantumDet_pow` |
| [`../arxiv_2112_15464.lean`](Papers/arxiv_2112_15464/) | Top-level umbrella re-exporting all modules | Re-exports `Chebyshev`, `QuantumMatrix`, `Powers`, and `Applications` |
