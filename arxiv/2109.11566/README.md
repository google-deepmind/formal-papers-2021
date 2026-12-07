# Progress Towards Analytically Optimal Angles in Quantum Approximate Optimisation (`arXiv:2109.11566v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of `arXiv:2109.11566v1` (*Mathematics* **10**(15):2601 (2022), DOI `10.3390/math10152601`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on the canonical multi-qubit quantum-information carriers `QuantumInformation.QubitSpace n` and `QuantumInformation.qaoaUnitary`.

## Formalization Notes

All notes below refer to the compiled LaTeX source `QAOA.tex` of `arXiv:2109.11566v1` (*Progress towards analytically optimal angles in quantum approximate optimisation*, *Mathematics* **10**(15):2601 (2022), DOI `10.3390/math10152601`). Note that in `QAOA.tex:L29-36`, `remark` and `proposition` share the `theorem` counter, so Theorems 6 and 9 in `QAOA.tex` correspond to Theorems 1 and 2 in the journal typeset version.

### 1. Remark 1 (`QAOA.tex:L106-113`, Eq. (6)): Depth Factor in $(-1)^{np} g_p^*$ and $p = 1$ Domain Reduction

- **Source statement (`arXiv:2109.11566v1`, `QAOA.tex:L106-113`)**: Under the affine transformation $(\gamma_k, \beta_k) \mapsto (2\pi - \gamma_k, \pi - \beta_k)$, Remark 1 states that the overlap transforms as $g_p \mapsto (-1)^n g_p^*$ and concludes that this narrows the search space from $[0, 2\pi)^p \times [0, \pi)^p$ to $[0, \pi)^p \times [0, \pi)^p$.
- **Note**: Each layer's mixer unitary satisfies $U_M(\pi - \beta_k) \overline{\psi} = (-1)^n \overline{U_M(\beta_k)\psi}$, so across $p$ layers the global phase factor is $(-1)^{np}$ rather than $(-1)^n$ (which coincides with $(-1)^n$ when $p$ is odd or $n$ is even, in particular for $p = 1$, but equals $+1 \ne -1$ when $n$ is odd and $p$ is even). In addition, because the transformation invertibly maps $(\gamma_1, \dots, \gamma_p)$ simultaneously to $(2\pi - \gamma_1, \dots, 2\pi - \gamma_p)$ rather than flipping coordinates independently, it reduces the search domain to $[0, \pi) \times [0, 2\pi)^{p-1} \times [0, \pi)^p$ (which equals $[0, \pi) \times [0, \pi)$ for $p = 1$).
- **Formalized resolution (`Symmetry.lean`)**:
  - `Papers.arxiv_2109_11566.qaoaOverlap_inversion` proves the exact identity $g_p(2\pi - \gamma, \pi - \beta) = (-1)^{np} g_p(\gamma, \beta)^*$ for all $n, p$, and `norm_qaoaOverlap_inversion` proves $|g_p(2\pi - \gamma, \pi - \beta)| = |g_p(\gamma, \beta)|$.
  - `Papers.arxiv_2109_11566.qaoaOverlapOne_inversion` and `isRestrictedOptOne_iff_isGlobalOptOne` establish the exact $(-1)^n g_1^*$ phase and $[0, \pi)^2$ search-space equivalence for $p = 1$.
  - `Papers.arxiv_2109_11566.qaoaOverlap_inversion_remark1_counterexample` provides a concrete $n = 1, p = 2$ witness ($\gamma = (0, 0)$, $\beta = (\pi/4, \pi/4)$) where $g_2(2\pi - \gamma, \pi - \beta) = g_2^* = \frac{i}{\sqrt{2}} \ne (-1)^1 g_2^*$.

### 2. Theorems 6 & 9 (`QAOA.tex:L163-224`, `L250-286`): Principal-Argument Branch and Inversion Twin on $[0, 2\pi) \times [0, \pi)$

- **Source statement (`arXiv:2109.11566v1`, `QAOA.tex:L163-166`, `L214-223`, `L250-253`)**: Theorem 6 states that optimal $p = 1$ QAOA parameters satisfy $\gamma = \pi - 2\beta$, deduced in `QAOA.tex:L218` via $\arg A = \pi - \beta$ from Eq. (18) ($A\sqrt{2^n} = -n\cos^{n-1}\beta\, e^{-i\beta}$), and Theorem 9 states that optimal $p = 1$ parameters converge as $n\beta \to \pi$ and $\gamma \to \pi$.
- **Note**: On the full fundamental box $[0, 2\pi) \times [0, \pi)$ introduced in `QAOA.tex:L94`, affine inversion $(\gamma, \beta) \mapsto (2\pi - \gamma, \pi - \beta)$ maps every interior restricted maximizer $(\gamma_*, \beta_*) \in (0, \pi) \times (0, \pi/2)$ (which satisfies $\gamma_* = \pi - 2\beta_*$ and $n\beta_* \to \pi$) to a second global maximizer $(\gamma', \beta') = (2\pi - \gamma_*, \pi - \beta_*) \in (\pi, 2\pi) \times (\pi/2, \pi)$ achieving the exact same overlap modulus, where $\gamma' = 3\pi - 2\beta'$ and $\beta' \to \pi$ (for even $n \ge 2$, $\cos^{n-1}\beta' < 0$ shifts $\arg A$ by $\pi$; for odd $n$, $\arg g = -\gamma \pmod{2\pi}$ selects the $2\pi$-shifted branch). Furthermore, for the degenerate qubit count $n = 0$, $|g_1(\gamma, \beta)| = 1$ is constant so $n \ge 1$ is needed. Within the symmetry-reduced region $[0, \pi) \times [0, \pi)$ established in Remark 1 (`QAOA.tex:L112`), $\gamma = \pi - 2\beta$ and $n\beta_n \to \pi$, $\gamma_n \to \pi$ hold unconditionally for all $n \ge 1$.
- **Formalized resolution (`SingleLayer.lean`, `Asymptotics.lean`)**:
  - Rather than taking multi-valued complex arguments, the proof eliminates the nonzero real factor $-n\cos^{n-1}\beta$ in Eq. (15) algebraically to prove $e^{i(\gamma + 2\beta)} = -1$ for every unrestricted maximizer (`linear_relation_unrestricted`).
  - `Papers.arxiv_2109_11566.linear_relation` and `opt_beta` prove $\gamma = \pi - 2\beta$ (for $n \ge 1$) and $n\beta_n \to \pi$, $\gamma_n \to \pi$ on the symmetry-reduced domain $[0, \pi) \times [0, \pi)$.
  - `Papers.arxiv_2109_11566.linear_relation_global` and `opt_beta_global` prove the exact counterparts on the full domain $[0, 2\pi) \times [0, \pi)$: $\gamma = \pi - 2\beta \lor \gamma = 3\pi - 2\beta$, $\gamma_n \to \pi$, and $n \min(\beta_n, \pi - \beta_n) \to \pi$.
  - `Papers.arxiv_2109_11566.linear_relation_n_one_twin_witness` verifies at $n = 1$ that both $(\pi/2, \pi/4)$ and $(3\pi/2, 3\pi/4)$ lie in $[0, 2\pi) \times [0, \pi)$ and achieve $|g_1| = 1$, with $3\pi/2 \ne \pi - 2(3\pi/4)$; `linear_relation_n_zero_counterexample` records the $n = 0$ boundary witness.

### 3. Section 4.1, Eq. (30) (`QAOA.tex:L360-364`): Outermost-Layer Shift in the Depth-$(p + 1)$ Overlap Recursion

- **Source statement (`arXiv:2109.11566v1`, `QAOA.tex:L361-364`, Eq. (30))**: Section 4.1 writes the depth-$(p+1)$ overlap recursion as
  $$g_{p+1}(\bm\gamma, \bm\beta, \gamma_{p+1}, \beta_{p+1}) = g_p(\bm\gamma, \tilde{\bm\beta}) + g_p(\bm\gamma, \bm\beta)\cos^n\beta_{p+1}(e^{-i\gamma_{p+1}} - 1)$$
  with $\tilde{\bm\beta} = (\beta_1 + \beta_{p+1}, \dots, \beta_p + \beta_{p+1})$.
- **Note**: Expanding $e^{-i\beta_{p+1} H_x} e^{-i\gamma_{p+1} P} |\psi_p(\bm\gamma, \bm\beta)\rangle = e^{-i\beta_{p+1} H_x}|\psi_p(\bm\gamma, \bm\beta)\rangle + (e^{-i\gamma_{p+1}} - 1) g_p(\bm\gamma, \bm\beta) e^{-i\beta_{p+1} H_x}|t\rangle$, the outer propagator $e^{-i\beta_{p+1} H_x}$ merges only with the immediately adjacent final mixer $e^{-i\beta_p H_x}$ of $|\psi_p\rangle$ (since intermediate phase unitaries $e^{-i\gamma_k P}$ do not commute with $H_x$). Hence for $p \ge 2$, $\tilde{\bm\beta} = (\beta_1, \dots, \beta_{p-1}, \beta_p + \beta_{p+1})$ shifts only the last coordinate $\beta_p$. Note that for $p = 1$ (computing $g_2$ from $g_1$, the case used in `QAOA.tex:L366`), there is only one mixer parameter $\beta_1$, so both formulas agree.
- **Formalized resolution (`Symmetry.lean`)**:
  - `Papers.arxiv_2109_11566.qaoaOverlap_succ_rec` proves the exact recursion for all $p = m + 1 \ge 1$ using `Function.update β (Fin.last m) (β (Fin.last m) + β')`, and `qaoaOverlap_two_rec` specializes it to $p = 1 \to 2$.
  - `Papers.arxiv_2109_11566.qaoaOverlap_succ_all_shift_counterexample` exhibits a concrete $n = 1, p = 2$ witness ($\gamma = (\pi/2, \pi/2)$, $\beta = (\pi/4, 0)$, $\gamma_3 = 0$, $\beta_3 = \pi/2$) where $g_3 = 0$ while shifting all coordinates $\beta_k \mapsto \beta_k + \beta_3$ gives $i \ne 0$.

## Source & Attribution

- **Title**: *Progress towards analytically optimal angles in quantum approximate optimisation*
- **Author(s)**: D. Rabinovich, R. Sengupta, E. Campos, V. Akshay, J. Biamonte
- **Copyright**: Copyright © 2021 D. Rabinovich, R. Sengupta, E. Campos, V. Akshay, J. Biamonte (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.11566 (`arXiv:2109.11566v1`); DOI: https://doi.org/10.3390/math10152601; Mathematics 10(15):2601 (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized results**: Every mathematical definition, proposition, theorem, remark, and analytical derivation in Sections 1--4.1 of `QAOA.tex` (`arXiv:2109.11566v1`; note that in `QAOA.tex`, `remark` and `proposition` share the `theorem` counter, so Proposition 2, Theorem 6, and Theorem 9 in `QAOA.tex` correspond to Proposition 1, Theorem 1, and Theorem 2 in the journal typeset version) is formalized:
  - **Section 2 (`Defs.lean`, `Symmetry.lean`)**: Target projector $P = |t\rangle\langle t|$, orthogonal complement $P^\perp = \mathbb{1} - P$, equal superposition $|+\rangle^{\otimes n}$, operator-exponential identities connecting `diagPhaseUnitary` and `qaoaMixerUnitary` to `NormedSpace.exp`, ground-state energy equivalence Eq. (5), Remark 1 affine inversion symmetry $(\gamma, \beta) \mapsto (2\pi - \gamma, \pi - \beta)$ (Eq. (6)), Proposition 2 (Eq. (7)) and Remark 3 (`QAOA.tex:L133-136`) target independence of $g_p^{(t)}(\gamma, \beta)$ and optimal parameter sets via the bit-flip involution $U_t = \prod_{j : t_j} X_j$, angle periodicity, and single-layer domain equivalences between $[0, \pi)^2$, $[0, 2\pi) \times [0, \pi)$, and $\mathbb{R}^2$.
  - **Section 3 (`SingleLayer.lean`, `Asymptotics.lean`)**: Explicit $p = 1$ overlap formulas (Eq. (8), Eq. (20), Eq. (21)), exact operator derivatives and `[H_x, P]` commutator identities (Eqs. (10)--(18), including $A\sqrt{2^n} = -n\cos^{n-1}\beta\, e^{-i\beta}$), Remark 7 trivial solutions, Remark 8 complex phase alignment, single-layer maximizer existence, **Theorem 6** ($\gamma = \pi - 2\beta$ on $[0, \pi)^2$, $\gamma = \pi - 2\beta \lor \gamma = 3\pi - 2\beta$ on $[0, 2\pi) \times [0, \pi)$, and $e^{i(\gamma + 2\beta)} = -1$ on $\mathbb{R}^2$), critical-point equation Eq. (24) ($\sin((n+2)\beta) = \sin(2\beta)\cos^n\beta$) and Eq. (26), **Theorem 9** ($n\beta_n \to \pi$ and $\gamma_n \to \pi$ as $n \to \infty$), Remark 10 $O(n^{-3})$ asymptotic expansions (Eqs. (28)--(29)), and Remark 11 $O(n^{-2})$ single-layer parameter concentration.
  - **Section 4 (`Symmetry.lean`)**: Corrected depth-$(p+1)$ overlap recursion (Eq. (30), `QAOA.tex:L361-364`) shifting the outermost mixer angle $\beta_p \mapsto \beta_p + \beta_{p+1}$ (agreeing with `QAOA.tex` at $p = 1 \to 2$). The remaining content of Section 4 (Subsections 4.1--4.4, including Figure 1) consists of numerical observations for deeper circuits ($p \ge 2$, $n \le 17$) that the authors explicitly present as lacking analytical proofs; those empirical observations are outside the theorem scope.
- **Statement discrepancies**: Three minor statement discrepancies in `arXiv:2109.11566v1` (the $(-1)^{np}$ exponent and $p = 1$ domain reduction in Remark 1, the twin inversion branch on $[0, 2\pi) \times [0, \pi)$ and $n \ge 1$ guard in Theorems 6 and 9, and the outermost-layer shift in the Section 4.1 Eq. (30) depth-$(p+1)$ overlap recursion) are documented with kernel-verified counterexamples in `## Formalization Notes` above.

## Module Layout

All modules live under `namespace Papers.arxiv_2109_11566`:

| File | Description |
|:--- |:--- |
| `Papers/arxiv_2109_11566/Defs.lean` | Projectors $P, P^\perp$, $|+\rangle^{\otimes n}$, `qaoaTargetState`, `qaoaOverlap`, optimality predicates, `bitFlipTargetUnitary`, and `NormedSpace.exp` operator-exponential bridges. |
| `Papers/arxiv_2109_11566/Symmetry.lean` | Energy-overlap equivalence Eq. (5), Remark 1 inversion symmetry Eq. (6), Proposition 2 and Remark 3 target independence, periodicity, single-layer domain equivalences, and Section 4.1 Eq. (30) depth-$(p+1)$ overlap recursion. |
| `Papers/arxiv_2109_11566/SingleLayer.lean` | Explicit $p = 1$ overlap identities, operator derivatives and `[H_x, P]` commutator evaluations, Remarks 7--8, maximizer existence, and Theorem 6. |
| `Papers/arxiv_2109_11566/Asymptotics.lean` | Transcendental equation Eq. (24), quantitative $1/n$ bounds, Theorem 9, Remark 10 $O(n^{-3})$ expansions (Eqs. (28)--(29)), and Remark 11 $O(n^{-2})$ parameter concentration. |
