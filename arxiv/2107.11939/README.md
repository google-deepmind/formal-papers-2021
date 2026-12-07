# Relaxed Indexability and Index Policy for Partially Observable Restless Bandits

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Keqin Liu, *Relaxed Indexability and Index Policy for Partially
Observable Restless Bandits* (`arXiv:2107.11939v4`).

## Formalization Notes

All references below refer to the compiled LaTeX source
`Liu21MSwEC_v3.tex` of Keqin Liu, *Relaxed Indexability and Index
Policy for Partially Observable Restless Bandits* (`arXiv:2107.11939v4`, Management Science,
2025). Every discrepancy below is accompanied by a machine-checked counterexample on a primitive
3-state row-stochastic Markov chain with strictly increasing state rewards $0 = B_0 < B_1 < B_2$,
together with the proved amended statement.

### 1. Lemma 2 (lines 355–357; proof lines 1341–1362): Unconditional connectedness of $P(m)$ and $C(m)$

- **Source statement (`arXiv:2107.11939v4`, lines 355–357)**: For rewards
  $0 = B_0 \le \cdots \le B_{K-1}$ and subsidy $m \in (0, B_{K-1})$, Lemma 2 states that the
  decision boundary $C(m)$ is compact and simply connected and partitions the belief simplex
  $\mathbb{X}$ into two disjoint connected subspaces $A(m)$ and $P(m)$. In the proof
  (Steps 3–4, lines 1341–1362), the author constructs a homeomorphism $h$
  from $\overline{A(m)}$ to a $(K-1)$-ball, picks the extreme point
  $x_0 = (0, \dots, 0, 1) \in \overline{A(m)} - C(m)$ (the top-reward vertex $e_{K-1}$), and
  claims that on every simplex boundary hyperplane $P$ intersecting $C(m)$ there is a deformation
  retract from $P - x_0$ to $P \cap C(m)$ inducing a deformation retract from
  $\mathbb{S}^{K-2} - h(x_0)$ to $h(C(m))$, and that $P(m)$ is formed by $C(m)$ together with the
  simplex boundary faces containing the passive vertices. This argument breaks down when $K \ge 3$
  and $A(m)$ meets the opposite face $F_{K-1} = \{\omega : \omega_{K-1} = 0\}$ (which does not
  contain $x_0$): an open convex active set $A(m)$ crossing $F_{K-1}$ between two passive vertices
  separates both $P(m)$ and $C(m)$ into disconnected components.
- **Formal counterexample (`Papers/arxiv_2107_11939/Boundary.lean`)**: Take $K = 3$, $\beta =
  9/10$, $m = 11/10$, $B = (0, 1, 20)$ (so $0 = B_0 < B_1 < m < B_2$), and the primitive
  row-stochastic matrix
  $$P = \begin{pmatrix} 1/100 & 1/100 & 98/100 \\ 98/100 & 1/100 & 1/100 \\ 1/100 & 1/100 & 98/100 \end{pmatrix}.$$
  Because column 1 is constant $1/100$ and rows $0$ and $2$ coincide, $\omega P^2$ collapses to a
  fixed point $q^*$ for every belief $\omega$, yielding an exact rational closed-form value
  function. At $\omega^* = (1/10, 9/10, 0) \in F_2 = \{\omega : \omega_2 = 0\}$, the active action
  is strictly preferred over the passive action, so $\omega^* \in A(m)$ while $e_0, e_1 \in P(m)$
  and $e_2 \in A(m)$. By convexity of $A(m)$, the entire segment $[e_2, \omega^*]$ lies in $A(m)$
  and separates both $P(m)$ and $C(m)$ across the hyperplane $9\omega_0 - \omega_1 = 0$.
  Formalized in `counterexampleP_mem_rowStochastic`, `counterexampleP_isPrimitive`,
  `counterexample_passiveSet_not_connected`, and `counterexample_decisionBoundary_not_connected`.
- **Amended statement (`Papers/arxiv_2107_11939/Boundary.lean`)**: Unconditionally, $A(m)$ is
  open and convex, $C(m) = \partial A(m)$ has empty interior, and radial projection from any active
  vertex $e_k$ ($m < B_k$) gives a homeomorphism $C(m) \simeq P(m) \cap F_k$, where
  $F_k = \{\omega : \omega_k = 0\}$ (`decisionBoundaryHomeoPassiveOppositeFace`). Moreover, both
  $C(m)$ and $P(m)$ are contractible (hence path-connected and simply connected) whenever either
  (a) exactly one vertex is passive, $B_{i_0} < m < B_i$ for all $i \ne i_0$
  (`decisionBoundaryHomeoSimplexOfSinglePassive`, `passiveSet_contractible_of_single_passive`), or
  (b) the opposite face $F_k$ of an active vertex $e_k$ lies wholly in $P(m)$
  (`decisionBoundaryHomeoSimplexOfPassiveOppositeFace`,
  `passiveSet_contractible_of_passive_oppositeFace`).

### 2. Theorem EC.1, Cases 1.3 and 1.5 (Section EC.7, lines 1684–1700): Off-by-one constant `+ 2` instead of `+ 1`

- **Source statement (`arXiv:2107.11939v4`, Section EC.7, lines 1684–1700)**: In Case 1.3
  ($a_1 b_1 = 0$, $b_2 > 0$, $a_2 < 0$, $\max\{h(0), h(1)\} \le r^* < c$), the paper gives
  $L(\omega, \omega^*) = \lfloor \log_{b_2}((c - r^*)/(-a_2)) \rfloor + 2$, and symmetrically in
  Case 1.5 ($a_2 b_2 = 0$, $b_1 > 0$, $a_1 < 0$) with $(a_1, b_1)$. Since $h(k) = a_2 b_2^k + c$
  for all $k \ge 1$ and $0 < b_2 < 1$, $h(k) > r^* \iff b_2^k < (c - r^*)/(-a_2) \iff k >
  \log_{b_2}((c - r^*)/(-a_2))$, whose smallest integer solution is
  $\lfloor \log_{b_2}((c - r^*)/(-a_2)) \rfloor + 1$ (matching Case 1.1).
- **Formal counterexample (`Papers/arxiv_2107_11939/FirstCrossingReal.lean`)**: With
  $$P_{13} = \begin{pmatrix} 3/4 & 1/8 & 1/8 \\ 3/4 & 1/8 & 1/8 \\ 1/4 & 1/8 & 5/8 \end{pmatrix}, \quad B_{13} = (0, 1/2, 1), \quad \omega = (1, 0, 0), \quad \omega^* = (3/4, 0, 1/4),$$
  we have $r^* = 1/4$, $h(k) = (-1/16)\cdot 0^k + (-1/4)\cdot(1/2)^k + 5/16$,
  $\max\{h(0), h(1), h(2)\} \le 1/4 < 5/16$, and $\log_{1/2}((5/16 - 1/4)/(1/4)) = \log_{1/2}(1/4) = 2$.
  The true first-crossing time is $L(\omega, \omega^*) = 3$ (since $h(3) = 9/32 > 1/4$), whereas
  the stated `+ 2` formula yields $4$. Formalized in `counterexample_case1_3` (covering Case 1.5
  symmetrically by swapping the two terms).
- **Amended statement (`Papers/arxiv_2107_11939/FirstCrossingReal.lean`)**: Proved with `+ 1` in
  `firstCrossing_case1_3` and `firstCrossing_case1_5`.

### 3. Theorem EC.1, Cases 1.12 and 1.13 (Section EC.7, lines 1723–1741): Negative logarithm base and missing even-parity floor in Case 1.12

- **Source statement (`arXiv:2107.11939v4`, Section EC.7, lines 1723–1741)**: Both Case 1.12 and
  Case 1.13 assume $b_1 < 0 < b_2$, yet write $\log_{b_1/b_2}$ with negative base $b_1/b_2 < 0$
  instead of $\log_{-b_1/b_2}$ (in the proof of Theorem EC.1, the inequality uses
  $z(k) = (b_1/b_2)^k$ restricted to even integers $k$, where $(b_1/b_2)^k = (-b_1/b_2)^k > 0$,
  while Cases 1.17–1.18 explicitly write the positive base $-b_1/b_2$). In addition, Case 1.12
  tests the peak at $h(\lfloor \log_{-b_1/b_2}(z_1) \rfloor + 2)$ using the ordinary integer floor
  rather than the maximum even integer $\lfloor \log_{-b_1/b_2}(z_1) \rfloor_e + 2$. When
  $\lfloor \log_{-b_1/b_2}(z_1) \rfloor$ is odd, $\lfloor \log_{-b_1/b_2}(z_1) \rfloor + 2$ is an
  odd index, where $h$ lies on the lower oscillating branch rather than the even-index maximum.
- **Formal counterexample (`Papers/arxiv_2107_11939/FirstCrossingReal.lean`)**: With
  $$P_{12} = \begin{pmatrix} 1/8 & 5/8 & 1/4 \\ 5/8 & 1/8 & 1/4 \\ 1/4 & 1/4 & 1/2 \end{pmatrix}, \quad B_{12} = (0, 1, 10), \quad \omega = (2/5, 3/5, 0), \quad \omega^* = (1/3, 1/3, 1/3),$$
  we have $r^* = 11/3$, $h(k) = (1/10)(-1/2)^k + (-19/6)(1/4)^k + 11/3$, $-b_1/b_2 = 2$, and
  $z_1 = 475/12 \in (2^5, 2^6)$, so $\lfloor \log_2 z_1 \rfloor = 5$ (odd). At index $5 + 2 = 7$,
  $h(7) < r^*$, so the paper's criterion returns $L = \infty$, whereas $h(6) > r^*$ and
  $L(\omega, \omega^*) = 6$. Formalized in `counterexample_case1_12`.
- **Amended statements (`Papers/arxiv_2107_11939/FirstCrossingReal.lean`)**: Proved with positive
  base $-b_1/b_2$ and even floor `floorEven` in `firstCrossing_case1_12`, and with positive base
  $-b_1/b_2$ in `firstCrossing_case1_13`.

### 4. Theorem EC.1, Case 1.17 (Section EC.7, lines 1759–1768): Missing odd-parity floor

- **Source statement (`arXiv:2107.11939v4`, Section EC.7, lines 1759–1768)**: In Case 1.17
  ($a_1, a_2, b_1 < 0$, $b_2 > 0$, $|b_1| > b_2$), the peak occurs on the odd-index subsequence, at
  $\lfloor \log_{-b_1/b_2}(z_2) \rfloor_o + 2$, where $\lfloor x \rfloor_o$ is the largest odd
  integer not exceeding $x$. The paper writes the ordinary floor
  $\lfloor \log_{-b_1/b_2}(z_2) \rfloor + 2$, which lands on an even index (on the lower branch)
  whenever $\lfloor \log_{-b_1/b_2}(z_2) \rfloor$ is even.
- **Formal counterexample (`Papers/arxiv_2107_11939/FirstCrossingReal.lean`)**: Using the same
  primitive chain $P_{12}$ and rewards $B_{12}$ as above with $\omega = (7/10, 3/10, 0)$ and
  $\omega^* = (1/3, 1/3, 1/3)$, we have $r^* = 11/3$,
  $h(k) = (-1/5)(-1/2)^k + (-19/6)(1/4)^k + 11/3$, and $z_2 = 475/24 \in (2^4, 2^5)$, so
  $\lfloor \log_2 z_2 \rfloor = 4$ (even). At index $4 + 2 = 6$, $h(6) < r^*$, so the paper's
  criterion returns $L = \infty$, whereas $h(5) > r^*$ and $L(\omega, \omega^*) = 5$. Formalized
  in `counterexample_case1_17`.
- **Amended statement (`Papers/arxiv_2107_11939/FirstCrossingReal.lean`)**: Proved using
  `floorOdd` in `firstCrossing_case1_17`.

### 5. Theorem EC.1, Case 2.1 (Section EC.7, lines 1809–1817): Peak index $h(z_3 + 1)$ instead of $h(\lceil z_3 \rceil)$

- **Source statement (`arXiv:2107.11939v4`, Section EC.7, lines 1809–1817)**: In Case 2.1
  ($b > 0$, $c > 0$, $h(k) = a b^k + c k b^{k-1} + d$), the discrete sequence $h(k)$ satisfies
  $h(k+1) > h(k) \iff k < z_3$ where $z_3 = (ab - ab^2 - cb)/(c(b - 1))$. When $z_3 > 0$, the
  integer maximizer of $h(k)$ is $k_{\max} = \lceil z_3 \rceil$ (equal to $k_1 + 1$ where $k_1$ is
  the largest integer strictly less than $z_3$). The theorem statement instead writes
  $h(z_3 + 1)$, which is neither an integer index in general nor equal to the discrete maximum
  $h(\lceil z_3 \rceil)$ when $z_3 \notin \mathbb{Z}$.
- **Formal counterexample (`Papers/arxiv_2107_11939/FirstCrossingJordanComplex.lean`)**: With
  $$P_{21} = \begin{pmatrix} 17/24 & 5/24 & 1/12 \\ 1/8 & 5/8 & 1/4 \\ 1/6 & 1/6 & 2/3 \end{pmatrix}, \quad B_{21} = (0, 1, 4), \quad \omega = (0, 1, 0), \quad \omega^* = (1/192, 93/128, 103/384),$$
  we have $r^* = 691/384$, $h(k) = (-2/3)(1/2)^k + (7/24)k(1/2)^{k-1} + 5/3$, and
  $z_3 = 15/7 \notin \mathbb{Z}$ with $\lceil z_3 \rceil = 3$. Both $h(\lceil z_3 \rceil + 1) =
  h(4) < r^*$ and the real-argument extension $h_{\mathbb{R}}(z_3 + 1) < r^*$ fall strictly below
  $r^*$, whereas $h(3) = 692/384 > 691/384 = r^*$ and $L(\omega, \omega^*) = 3$. Formalized in
  `counterexample_case2_1`.
- **Amended statement (`Papers/arxiv_2107_11939/FirstCrossingJordanComplex.lean`)**: Proved using
  `⌈z₃⌉.toNat` in `firstCrossing_case2_1`.

## Source & Attribution

- **Title**: *Relaxed Indexability and Index Policy for Partially Observable Restless Bandits*
- **Author(s)**: Keqin Liu
- **Copyright**: Copyright © 2021 Keqin Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.11939 (`arXiv:2107.11939v4`); DOI: https://doi.org/10.1287/mnsc.2022.02831; Management Science, 2025
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

- **Axioms**: Every theorem in this formalization is proved strictly under standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or external assumptions.
- **Version**: Formalized from `arXiv:2107.11939v4` (`Liu21MSwEC_v3.tex`).
- **Coverage**: Covers all mathematical definitions, lemmas, theorems, and the main index
  algorithm in Sections 2–3 and Section EC.7 of the e-companion (Definitions 1–2, Lemmas 1–3,
  Theorems 1–3, Algorithm 1, Lemma EC.1, and Theorem EC.1). The numerical simulation experiments
  in Section 4 (Numerical Examples) are empirical evaluations and are not formalized.
- **Amended statements**: Five discrepancies in `arXiv:2107.11939v4` (Lemma 2 and Cases 1.3/1.5,
  1.12/1.13, 1.17, and 2.1 of Theorem EC.1) are documented with formal counterexamples on
  primitive 3-state row-stochastic chains and proved in sharpened/amended form; see
  `## Formalization Notes`.

## Canonical Mathematical Carriers

All definitions and theorems are formulated directly on canonical library types:

- **Belief simplex**: `Convexity.StdSimplex ℝ (Fin K)` (compact, path-connected probability
  simplex over `K` Markov states).
- **Markov transition matrices**: `Matrix.rowStochastic ℝ (Fin K)` with `Matrix.IsPrimitive` for
  irreducible aperiodic (regular) Markov chains, reusing Perron–Frobenius spectral results from
  `TauCeti.LinearAlgebra.Matrix.PerronFrobenius.{Irreducible,Primitive}` and
  `PaperLib.LinearAlgebra.Matrix.Substochastic`.
- **Value function**: unique fixed point of the Bellman contraction operator on
  `BoundedContinuousFunction (Convexity.StdSimplex ℝ (Fin K)) ℝ`.
- **First-crossing time**: `ℕ∞` (`ENat`).

All paper-specific declarations live inside `namespace Papers.arxiv_2107_11939`.

## Section-to-Module Map

| Source Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 2.1–2.3, Def. 1 (Indexability & Whittle index) | `Papers/arxiv_2107_11939/Defs.lean` | `beliefUpdate`, `bellmanOp`, `valueFn`, `activeSet`, `passiveSet`, `decisionBoundary`, `IsIndexable`, `IsMultiArmIndexable`, `whittleIndex`, `firstCrossing` |
| Sec. 2.3, Lemma 1 | `Papers/arxiv_2107_11939/ValueFunction.lean` | `finiteHorizonValue_tendsto_valueFn`, `valueFn_convex_belief`, `valueFn_lipschitz_l1_belief`, `valueFn_convexOn_subsidy`, `valueFn_lipschitzWith_subsidy`, `valueFn_monotone_subsidy`, `whittleIndex_mem_decisionBoundary` |
| Sec. 2.3, Lemma 2 | `Papers/arxiv_2107_11939/Boundary.lean` | `activeSet_isOpen`, `activeSet_convex`, `decisionBoundary_eq_frontier_activeSet`, `interior_decisionBoundary_eq_empty`, `decisionBoundaryHomeoPassiveOppositeFace`, `decisionBoundaryHomeoSimplexOfSinglePassive`, `decisionBoundaryHomeoSimplexOfPassiveOppositeFace`, `counterexample_passiveSet_not_connected`, `counterexample_decisionBoundary_not_connected` |
| Sec. 2.4, Theorem 1 & Theorem 2 | `Papers/arxiv_2107_11939/Indexability.lean` | `passiveTime`, `exists_optimalPolicy_eq_passiveTime`, `passiveTime_continuousWithinAt_Ici`, `hasDerivWithinAt_valueFn_Ici`, `isIndexable_iff_rightDeriv`, `isIndexable_of_beta_le_half`, `isMultiArmIndexable_of_beta_le_half` |
| Sec. 3.1–3.3, Lemma 3, Def. 2, Theorem 3, Alg. 1 | `Papers/arxiv_2107_11939/RelaxedIndexability.lean` | `linearThresholdPolicy`, `isUnit_thresholdSystemMat`, `existsUnique_thresholdRowValues`, `hasDerivAt_thresholdValueFn`, `IsRelaxedIndexable`, `approxWhittleIndex`, `isRelaxedIndexable_iff`, `approxWhittleIndex_eq_unique_subsidy`, `algWhittleIndex`, `algWhittleIndex_eq_approxWhittleIndex`, `whittlePolicyStep` |
| Sec. 2.1 (Eq. (3)), Sec. EC.7, Lemma EC.1 | `Papers/arxiv_2107_11939/SpectralK3.lean` | `existsUnique_stationaryBelief`, `tendsto_beliefUpdatePow_stationary`, `jordanForm1`, `jordanForm2`, `jordanForm_trichotomy`, `kStepReward_trichotomy` |
| Sec. EC.7, Theorem EC.1 Base & Case 1 (1.1–1.23) | `Papers/arxiv_2107_11939/FirstCrossingReal.lean` | `firstCrossing_eq_zero`, `firstCrossing_eq_one`, `firstCrossing_eq_two`, `firstCrossing_case1_1`–`firstCrossing_case1_22`, `firstCrossing_case1_swap`, `counterexample_case1_3`, `counterexample_case1_12`, `counterexample_case1_17` |
| Sec. EC.7, Theorem EC.1 Cases 2 (2.1–2.5) & 3 (3.1–3.8) | `Papers/arxiv_2107_11939/FirstCrossingJordanComplex.lean` | `firstCrossing_case2_1`–`firstCrossing_case2_5_b_zero`, `firstCrossing_case3_1`–`firstCrossing_case3_8`, `counterexample_case2_1`, `joint_intended_domain_nonvacuity` |
