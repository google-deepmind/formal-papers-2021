# Variational Setting for Cracked Beams and Shallow Arches (`arXiv:2110.06406v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Variational setting for cracked beams and shallow arches* by Semion
Gutman, Junhong Ha, and Sudeok Shon (`arXiv:2110.06406v1`). All definitions, intermediate lemmas,
theorems, remarks, and eigenvalue characterizations in the preprint are formalized inside
`namespace Papers.arxiv_2110_06406` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero custom axioms and zero unproved hypotheses.

## Formalization Notes

The notes below record statement adjustments and clarifications encountered while formalizing
S. Gutman, J. Ha, and S. Shon, *Variational setting for cracked beams and shallow arches*,
`arXiv:2110.06406v1` (`g37ar.tex`), under standard Lean axioms.

### 1. Omitted Constant Factor $c$ in the Second Inequality of Equation `(3.8)` (Lemma 3.1(ii))

- **Source location**: `arXiv:2110.06406v1` (`g37ar.tex`, Section 3, Lemma 3.1(ii), equation `(3.8)`,
  line 263).
- **Source statement**: Lemma 3.1 begins with *"Let $c \geq 0$ denote various constants independent
  of $u \in V$"*, and equation `(3.8)` displays
  $$|u'|_H \leq c\|u\|_V, \quad \text{and} \quad \sup\{|u'(x)|,\ x \in [0, \pi]\} \leq \|u\|_V.$$
- **Mathematical note**: In the proof of Lemma 3.1(ii) (lines 299–302, equation `(3.12)`), the
  authors derive $|u'(b) - u'(a)| \leq c\|u\|_V$ and conclude $u'(b) \leq c\|u\|_V$ together with
  the symmetric lower bound, so the factor $c$ was intended on the right-hand side of the second
  inequality in `(3.8)` as well. Without a constant factor $c > 1$, the unit-constant inequality
  $\sup_{x \in [0, \pi]} |u'(x)| \leq \|u\|_V$ does not hold on $[0, \pi]$: for the smooth cubic
  function $u(x) = x(\pi - x)(2\pi - x)$, one has $u(0) = u(\pi) = 0$, $u \in C^\infty([0, \pi])$,
  $J[u'](x_i) = 0$ at every interior node, $u'(0) = 2\pi^2$, and $u''(x) = 6(x - \pi)$, giving
  $$\|u\|_V^2 = \int_0^\pi 36(x - \pi)^2\,dx = 12\pi^3 < 4\pi^4 = |u'(0)|^2 \leq \bigl(\sup_{x \in [0,\pi]} |u'(x)|\bigr)^2$$
  since $\pi > 3$.
- **Lean counterexample and amended statement** (`Papers/arxiv_2110_06406/HilbertEmbeddings.lean`):
  - Counterexample on `VSpace P` for every crack count `m : ℕ` and every partition
    `P : CrackPartition m`: `Papers.arxiv_2110_06406.VSpace.cubicSlopeWitness`,
    `Papers.arxiv_2110_06406.VSpace.norm_cubicSlopeWitness_sq`, and
    `Papers.arxiv_2110_06406.VSpace.norm_cubicSlopeWitness_lt_supNormDeriv1`.
  - Amended bound with explicit constant $c = \sqrt{\pi + m}$:
    `Papers.arxiv_2110_06406.VSpace.supNormDeriv1_le_mul_norm` and
    `Papers.arxiv_2110_06406.VSpace.exists_supNormDeriv1_le_mul_norm`.

### 2. Explicit Simplicity Hypothesis for Normalization Uniqueness Up to Sign (Section 5)

- **Source location**: `arXiv:2110.06406v1` (`g37ar.tex`, Section 5, following equation `(5.20)`,
  line 635).
- **Source statement**: After constructing an eigenfunction $\varphi_k = \varphi_s + \varphi_l$
  from a non-trivial solution of $\mathbf{U}(\lambda_k)\bar{\mathbf{x}} = \bar{0}$, the paper
  remarks: *"One may want to normalize $\varphi_k$ in $H$ to achieve its uniqueness, up to a sign."*
- **Mathematical note**: Uniqueness of a unit-norm eigenfunction up to sign holds when the
  corresponding eigenspace is one-dimensional (i.e., the eigenvalue is simple), which the paper
  does not state or prove. From the $2 \times 2$ hinged transition-matrix reduction, the
  formalization establishes unconditionally that every eigenspace has dimension at most $2$.
- **Lean formalization** (`Papers/arxiv_2110_06406/EigenvalueMethods.lean`):
  - Unconditional dimension bound `Module.finrank ℝ (crackedEigenspace P θ mu) ≤ 2`:
    `Papers.arxiv_2110_06406.finrank_crackedEigenspace_le_two`.
  - Uniqueness up to sign with the explicit simplicity hypothesis
    `Module.finrank ℝ (crackedEigenspace P θ mu) = 1`:
    `Papers.arxiv_2110_06406.eq_or_eq_neg_of_finrank_eq_one_of_norm_valH_eq_one`.

### 3. Upper Cutoff $\hat\mu \le 4/5$ for Positivity of the Single-Sided Crack Flexibility in Equation `(5.27)` (Section 5)

- **Source location**: `arXiv:2110.06406v1` (`g37ar.tex`, Section 5, equation `(5.27)`).
- **Source statement**: For a single-sided crack of depth ratio $\hat\mu = a/H$ in a rectangular
  cross-section of height $H$, equation `(5.27)` cites the Ostachowicz–Krawczuk polynomial
  $$\theta = 6\pi H\hat\mu^2 (0.6384 - 1.035\hat\mu + 3.7201\hat\mu^2 - 5.1773\hat\mu^3 + 7.553\hat\mu^4 - 7.332\hat\mu^5).$$
- **Mathematical note**: As an empirical polynomial fit for moderate crack depths, the quintic
  factor becomes negative near $\hat\mu = 1$ (at $\hat\mu = 1$, its value is $-1.6328 < 0$, so
  `singleSidedFlexibility 1 1 < 0`). Consequently, strict positivity $\theta > 0$ requires an
  upper bound on $\hat\mu$.
- **Lean formalization** (`Papers/arxiv_2110_06406/FourthOrderModes.lean`):
  - The positivity lemma `Papers.arxiv_2110_06406.singleSidedFlexibility_pos` includes the explicit
    upper cutoff `muHat ≤ 4 / 5` (together with `0 < H` and `0 < muHat`), on which the quintic
    factor is strictly positive.

## Source & Attribution

- **Title**: *Variational setting for cracked beams and shallow arches*
- **Author(s)**: Semion Gutman, Junhong Ha, Sudeok Shon
- **Copyright**: Copyright © 2021 Semion Gutman, Junhong Ha, Sudeok Shon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.06406 (`arXiv:2110.06406v1`); DOI: https://doi.org/10.1007/s00419-022-02174-6
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

For a beam or shallow arch on $[0, \pi]$ partitioned by $m$ interior crack locations
$0 = x_0 < x_1 < \dots < x_m < x_{m+1} = \pi$ into subintervals $l_i = (x_{i-1}, x_i)$ with
rotational spring flexibilities $\theta_i > 0$, the formalization establishes:

1. **Cracked-beam Hilbert spaces and Gelfand triple (Sections 2–3)**:
   - Direct-sum Lebesgue space $H = \bigoplus_{i=1}^{m+1} L^2(l_i)$ (`HSpace`, isometric to
     $L^2(0, \pi)$ via `l2IntervalEquiv`) and piecewise Sobolev space
     $X = \bigoplus_{i=1}^{m+1} H^2(l_i)$ (`PiecewiseH2`), built over genuine subinterval Sobolev
     spaces $W^{2,2}(l_i)$.
   - Trace and jump functionals $J[u](x_i) = u(x_i^+) - u(x_i^-)$ and
     $J[u'](x_i) = u'(x_i^+) - u'(x_i^-)$, closed subspace $V \subset X$ of codimension $m + 2$
     with inner product $((u, v))_V = \sum_{i=1}^{m+1} (u'', v'')_i + \sum_{i=1}^m J[u'](x_i) J[v'](x_i)$,
     pointwise and $L^2$ Sobolev bounds (Lemma 3.1), equivalence of the norms $N_1$, $N_2$, and
     $\|\cdot\|_V$ and completeness of $V$ (Lemma 3.2), compact dense embeddings
     $V \hookrightarrow H_0^1(0, \pi) \hookrightarrow H$ (Lemma 3.3), and the Gelfand triple
     $V \hookrightarrow H \hookrightarrow V'$.

2. **Variational operator $\mathcal{A}$, boundary absorption, and spectral basis (Section 4)**:
   - Continuous symmetric coercive bilinear form and operator $\mathcal{A} : V \to V'$
     (Definition 4.1) and Lax–Milgram isomorphism $V \simeq V'$ (Lemma 4.2).
   - Operator domain $D(\mathcal{A}) = \{u \in V : \mathcal{A}u \in H\}$, subinterval
     $H^4(l_i) = W^{4,2}(l_i)$ regularity with $\mathcal{A}u = u''''$ almost everywhere on each
     $l_i$, absorption of the hinged boundary conditions $u(0) = u(\pi) = u''(0) = u''(\pi) = 0$
     and crack junction conditions $J[u](x_i) = J[u''](x_i) = J[u'''](x_i) = 0$,
     $J[u'](x_i) = \theta_i u''(x_i^+)$, unique solvability of $\mathcal{A}u = f$ in
     $D(\mathcal{A})$ for every $f \in H$ (Theorem 4.3), and explicit witness showing
     $D(\mathcal{A}) \not\subset H^4(0, \pi)$ when $m > 0$.
   - Complete orthonormal eigenbasis $\{\varphi_k\}_{k \ge 0}$ of $H$ in $D(\mathcal{A})$ with
     positive monotone divergent eigenvalues $0 < \lambda_0^4 \le \lambda_1^4 \le \dots \to \infty$
     satisfying $\mathcal{A}\varphi_k = \lambda_k^4 \varphi_k$ and the hinged and crack conditions
     (Lemma 4.4), together with the crack-free specialization $V \simeq H^2(0, \pi) \cap H_0^1(0, \pi)$
     for $m = 0$.

3. **Transition matrices, Modified Shifrin method, and physical frequencies (Section 5)**:
   - Unique orthogonal decomposition $u = u_s + u_l$ into $u_s \in H_0^1(0, \pi) \cap H^2(0, \pi)$
     and $u_l \in V_l$ ($\dim V_l = m$, orthonormal tent basis $\{w_i\}$) with explicit
     double-integral formula for $u_s$ (Lemma 5.1).
   - Subinterval $C^4$ regularity of variational eigenfunctions, linear equivalence between the
     variational eigenspace at $\lambda^4$ ($\lambda > 0$), the kernel of the $2 \times 2$ hinged
     transition matrix $B^{(m+1)} T^{(m)} \cdots T^{(1)} [\cdot, 0, \cdot, 0]^T$, and the kernel of
     the $(m + 4) \times (m + 4)$ Modified Shifrin matrix $\mathbf{U}(\lambda)$, yielding the exact
     determinant characterizations $\det = 0$ and infinitely many positive roots of
     $\det(\mathbf{U}(\lambda)) = 0$.
   - Dimensional beam rescaling on $(0, L)$, natural frequencies
     $\omega_k = \lambda_k^2 (\pi / L)^2 \sqrt{EI / (\rho A)}$, Ostachowicz–Krawczuk single-sided
     and double-sided rectangular crack flexibilities $\theta(\hat\mu)$, and a joint two-crack
     shallow-arch instantiation (`twoCrackArch_joint_witness`).

## Section-to-Module Mapping

| Paper section | Module | Main declarations |
|:--- |:--- |:--- |
| Sections 2–3 | `Papers/arxiv_2110_06406/PartitionSpaces.lean` | `CrackPartition`, `HSpace`, `l2IntervalEquiv`, `SubintervalH2`, `PiecewiseH2`, `jumpValL`, `jumpDeriv1L`, `vSubmodule`, `finrank_quotient_vSubmodule`, `VSpace` |
| Section 3 (Lemmas 3.1–3.3) | `Papers/arxiv_2110_06406/HilbertEmbeddings.lean` | `VSpace.integral_deriv2_eq_evalDeriv1_sub_sum_jump`, `VSpace.supNormDeriv1_le_mul_norm`, `VSpace.cubicSlopeWitness`, `VSpace.norm_equiv_normN1`, `VSpace.instCompleteSpace`, `isCompactOperator_embedH`, `denseRange_embedH`, `embedDualH` |
| Section 4 (Def. 4.1, Lemma 4.2, Thm. 4.3) | `Papers/arxiv_2110_06406/VariationalOperator.lean` | `crackedBilin`, `crackedOperator`, `isCoercive_crackedBilin`, `crackedOperatorCLE`, `operatorDomain`, `operatorActionH`, `wkpFour`, `wkpFourDeriv4L2_eq_operatorActionH`, `existsUnique_crackedOperator_eq_embedDualH` |
| Section 4 (Thm. 4.3(i), Lemma 4.4) | `Papers/arxiv_2110_06406/VariationalSpectrum.lean` | `boundary_and_crack_conditions_of_mem_operatorDomain`, `mem_operatorDomain_of_bendingMoment`, `not_global_h4_of_mem_operatorDomain`, `exists_cracked_eigenbasis`, `spectralBasis`, `spectralEigenvalue`, `spectralEigenfunction` |
| Section 5 (ODE modes, matrices, scaling) | `Papers/arxiv_2110_06406/FourthOrderModes.lean` | `subintervalMode`, `existsUnique_subintervalMode_of_ode`, `transitionMatrix`, `hingedTransitionMatrix`, `shifrinM`, `shifrinSmoothSol`, `shifrinMatrix`, `naturalBeamFrequency`, `doubleSidedFlexibility`, `singleSidedFlexibility` |
| Sections 4–5 (Remark `(4.6)`, Lemma 5.1) | `Papers/arxiv_2110_06406/SmoothLinearSplit.lean` | `piecewiseLinearSubmodule`, `tentBasis`, `finrank_piecewiseLinearSubmodule`, `H2InterH10`, `smoothSubmoduleCLE`, `uniformVSpaceCLE`, `VSpace.smoothPart`, `VSpace.linearPart`, `existsUnique_h2InterH10_add_piecewiseLinear` |
| Section 5 (Eigenvalue methods & physical modes) | `Papers/arxiv_2110_06406/EigenvalueMethods.lean` | `crackedEigenspace`, `transitionEigenspaceEquiv`, `exists_ne_zero_mem_crackedEigenspace_iff_hingedTransitionMatrix_det_eq_zero`, `shifrinEigenspaceEquiv`, `exists_ne_zero_mem_crackedEigenspace_iff_shifrinMatrix_det_eq_zero`, `infinite_shifrinMatrix_det_eq_zero`, `contDiffOn_and_physical_ode_physicalEigenmode`, `twoCrackArch_joint_witness` |
