# Formalization of `arXiv:2110.03910v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shamshad Husain and Uqba Rafat, *"Inertial Modified S-Iteration Process
for Split Monotone Inclusion and Fixed Point Problem In Real Hilbert Space"* (`arXiv:2110.03910v1`,
submitted 2021-10-08).

## Formalization Notes

The notes below record mathematical adjustments and clarifications identified during the Lean 4
formalization of Shamshad Husain and Uqba Rafat, *"Inertial Modified S-Iteration Process for Split
Monotone Inclusion and Fixed Point Problem In Real Hilbert Space"* (`arXiv:2110.03910v1`, source
file `ASVAO-Template.tex`), together with machine-checked counterexamples and repairs verified
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Lemma 2.1 (`ASVAO-Template.tex:183–191`) — `liminf` Hypotheses

- **Source statement (`ASVAO-Template.tex:183–191`, `arXiv:2110.03910v1`)**:
  For $\delta \in (0, 1)$, $\alpha_n \in [\delta, 1 - \delta]$, and sequences $(x_n), (y_n)$ in a
  real Hilbert space $\mathcal{H}$ satisfying
  1. $\liminf_{n \to \infty} \|x_n\| \le c$,
  2. $\liminf_{n \to \infty} \|y_n\| \le c$, and
  3. $\liminf_{n \to \infty} \|\alpha_n x_n + (1 - \alpha_n) y_n\| = c$ for some $c \ge 0$,
  the text states that $\liminf_{n \to \infty} \|x_n - y_n\| = 0$.

- **Discrepancy (`Papers.arxiv_2110_03910.lemma_2_1_counterexample`)**:
  The literal $\liminf$ formulation does not hold, even for bounded sequences. On $\mathcal{H} =
  \mathbb{R}$ with $\delta = 1/2$, $\alpha_n = 1/2$, $c = 1$, $x_{2k} = 0$, $x_{2k+1} = 2$,
  $y_{2k} = 2$, and $y_{2k+1} = 0$, the sequences $(x_n)$ and $(y_n)$ are bounded with
  $\liminf_{n\to\infty} \|x_n\| = 0 \le 1$, $\liminf_{n\to\infty} \|y_n\| = 0 \le 1$, and
  $\alpha_n x_n + (1 - \alpha_n) y_n = 1$ for every $n$ (so its $\liminf$ equals $1$), yet
  $\|x_n - y_n\| = 2$ for every $n$ and hence $\liminf_{n\to\infty} \|x_n - y_n\| = 2 \ne 0$.

- **Repair (`Papers.arxiv_2110_03910.lemma_2_1_repaired`)**:
  Replacing the first two hypotheses with upper-boundedness (`IsBoundedUnder (· ≤ ·) atTop`,
  guarding Mathlib's $\mathbb{R}$-valued `Filter.limsup` against `sInf ∅ = 0` on unbounded
  sequences) and $\limsup_{n\to\infty} \|x_n\| \le c$, $\limsup_{n\to\infty} \|y_n\| \le c$
  yields the sharp amended statement concluding full convergence
  $\lim_{n\to\infty} \|x_n - y_n\| = 0$ (matching Nakajo–Takahashi 2003, cited as `[26]`, and
  the $\limsup$ inequalities actually established in the proof of Theorem 3.1 at
  `ASVAO-Template.tex:377, 384`).

---

### 2. Section 2 Definitions — Semicompactness and Convergence Rates (`ASVAO-Template.tex:167–177`)

- **Semicompactness (`Papers.arxiv_2110_03910.IsSemicompactOn`)**:
  The source definition (`ASVAO-Template.tex:167–169`) omits explicit sequence boundedness
  when paraphrasing Shahzad–Al-Dubiban (`[25]`). `IsSemicompactOn` includes
  `Bornology.IsBounded (Set.range x)` per `[25]`; because semicompactness appears as a
  hypothesis in Theorem 3.4, this weakens the hypothesis on $\mathcal{S}$ and strictly
  strengthens `theorem_3_4`, `theorem_3_4_general`, and `theorem_3_4_of_cocoercive`
  (`Papers.arxiv_2110_03910.isSemicompactOn_of_unbounded` records that the literal unbounded
  condition implies `IsSemicompactOn`).

- **Convergence-rate predicates (`Papers.arxiv_2110_03910.ConvergesFasterThan`, `HasSameConvergenceRate`)**:
  Both definitions (`ASVAO-Template.tex:170–177`) include the eventual non-degeneracy
  hypothesis $\forall^\infty n,\; v_n \ne v^*$ to guard against Lean's `/ 0 = 0` division
  totalization in $|u_n - u^*| / |v_n - v^*|$.

---

### 3. Lemma 2.4 (`ASVAO-Template.tex:212–222`) — Omitted Conclusion of Opial's Lemma

- **Source statement (`ASVAO-Template.tex:212–222`, `arXiv:2110.03910v1`)**:
  Lemma 2.4 states the two standard hypotheses of Opial's weak convergence lemma (citing `[30]`)—
  for a nonempty subset $C \subseteq \mathcal{H}$ and sequence $(x_n)$ in $\mathcal{H}$,
  (1) $\lim_{n\to\infty} \|x_n - x\|$ exists for every $x \in C$, and (2) every sequential weak
  cluster point of $(x_n)$ belongs to $C$—and omits the final conclusion sentence.

- **Formalization (`Papers.arxiv_2110_03910.lemma_2_4`)**:
  The Lean formalization restores the standard conclusion that $(x_n)$ converges weakly to a unique
  point $x^* \in C$.

---

### 4. Section 1 Domain Notation, Cocoercivity Bounds, and Section 3 Theorems (`ASVAO-Template.tex:108, 255–269, 425–497`)

- **Domain notation (`ASVAO-Template.tex:108`)**:
  Section 1 writes $g_1 : \mathcal{H}_1 \to \mathcal{H}_2$ and $g_2 : \mathcal{H}_1 \to \mathcal{H}_2$,
  a minor typographical slip for $g_1 : \mathcal{H}_1 \to \mathcal{H}_1$ and
  $g_2 : \mathcal{H}_2 \to \mathcal{H}_2$ as used in Equations (1.2)–(1.3) and in the definitions of
  $\mathcal{U}$ and $\mathcal{V}$. The formalization uses the intended domains in
  `Papers.arxiv_2110_03910.smipSolSet` and `Papers.arxiv_2110_03910.splitResolventOp`.

- **Cocoercivity stepsize condition (`Papers.arxiv_2110_03910.lipschitzWith_one_splitResolventOp`)**:
  In the pure-resolvent case $g_1 = 0, g_2 = 0$, the splitting operator $\mathfrak{J}'$ is
  nonexpansive for any $\lambda > 0$ and $0 \le \gamma$ with $\gamma \|A^* A\| < 2$
  (`Papers.arxiv_2110_03910.lipschitzWith_one_splitResolventOp_zero`). When $g_1$ is
  $\mu$-cocoercive and $g_2$ is $\nu$-cocoercive with $g_1, g_2 \ne 0$, nonexpansiveness of
  `splitResolventOp` requires the explicit cocoercivity stepsize bounds
  $0 < \lambda \le 2 \min(\mu, \nu)$ and $0 \le \gamma \|A\|^2 \le 2 - \lambda / (2\nu)$, which
  are stated explicitly in `Papers.arxiv_2110_03910.lipschitzWith_one_splitResolventOp` and the
  `theorem_3_*_of_cocoercive` specializations.

- **Redundant boundedness conditions `(D3)`–`(D4)` (`Papers.arxiv_2110_03910.inertialModS_d3_d4_hold`)**:
  Theorem 3.1 (`ASVAO-Template.tex:260–261`) lists `(D3)` and `(D4)` as extra hypotheses.
  `inertialModS_d3_d4_hold` proves both automatically from `(D1)`–`(D2)`, nonexpansiveness of
  $\mathcal{S}$ and $\mathfrak{J}'$, and existence of a common fixed point, so `theorem_3_1`–
  `theorem_3_4` (and their `_general` and `_of_cocoercive` variants) omit `(D3)`–`(D4)` and
  strictly strengthen the stated theorems.

- **Proof refinements in Theorems 3.2 and 3.3 (`ASVAO-Template.tex:430, 441–446, 472–473, 478`)**:
  `theorem_3_2` establishes weak convergence to a common fixed point in
  $\mathcal{F}(\mathcal{S}) \cap \mathrm{Fix}(\mathfrak{J}')$ without asserting
  $\mathrm{Fix}(\mathfrak{J}') = \Omega$ in the intermediate proof step, and `theorem_3_3` is
  proved rigorously via uniform Cauchy tail bounds on `Metric.infDist` without the invalid
  infimum splitting or assuming closedness of $\Sigma$.

---

### 5. Example 1 & Table 1 (Eq. (4.1), Table 1, `ASVAO-Template.tex:500–540`)

- **Source claims (`ASVAO-Template.tex:500–540`, `arXiv:2110.03910v1`)**:
  Section 4 defines $\mathcal{H}_1 = \mathcal{H}_2 = \mathbb{R}$, $\mathcal{U}(x) = (9x - 7)/2$,
  $\mathcal{V}(x) = (5x - 2)/3$, $A(x) = -x/2$, $\mathcal{S}(x) = (x + 3)/4$, $\theta_n = 0.98$,
  $\gamma = 0.000025$, $\alpha_n = 1/(n+1)$, and $\beta_n = (n+1)/(n+2)$. Example 1 and the
  caption of Table 1 (`ASVAO-Template.tex:509, 539`) assert that $x^* = 1 \in \Sigma =
  \mathcal{F}(\mathcal{S}) \cap \Omega$, and Table 1 (`ASVAO-Template.tex:519–533`) lists
  iterates beginning with `-0.100000, -0.100000, 0.804445` (for $x_0 = -0.1$) and
  `0.100000, 0.840001, 1.092317` (for $x_0 = 0.1$).

- **Fixed-point and nonexpansiveness discrepancy (`Papers.arxiv_2110_03910.example_4_1_fixedPoint_discrepancy`)**:
  Although $\mathcal{S}(1) = \mathcal{U}(1) = \mathcal{V}(1) = 1$, direct evaluation of
  $\mathfrak{J}'(x) = \mathcal{U}(x + \gamma A^*(\mathcal{V}(Ax) - Ax))$ gives
  $\mathfrak{J}'(1) = 1 + 9/160000 \ne 1$, so $1 \notin \mathrm{Fix}(\mathfrak{J}')$ (and hence
  $1 \notin \Sigma$). In addition, $\mathcal{U}$, $\mathcal{V}$, and $\mathfrak{J}'$ are expansive
  affine maps with slopes $9/2$, $5/3$, and $9/2 + 3/160000$ respectively (not nonexpansive),
  and $\theta_n = 0.98$ is not summable, so Example 1 does not satisfy the hypotheses of Theorems
  3.1–3.4.

- **Table 1 iterate discrepancy (`Papers.arxiv_2110_03910.example_4_1_table_discrepancy`)**:
  Under the exact recurrence (4.1) (`ASVAO-Template.tex:501–507`), step $n = 2$ yields
  `exampleSeq (-1/10) (-1/10) 2 < -3/10`, `exampleSeq (1/10) (1/10) 2 < 1/10`, and
  `3/2 < exampleSeq (1/10) (840001/1000000) 2`, differing from the tabulated entries in Table 1
  (`ASVAO-Template.tex:519–522`).

- **Unconditional convergence (`Papers.arxiv_2110_03910.example_4_1_tendsto_one`)**:
  Despite these discrepancies, the exact recurrence (4.1) still converges unconditionally to $1$
  for every initial pair $(x_0, x_1) \in \mathbb{R}^2$ because $\alpha_n = 1/(n+1) \to 0$
  suppresses the expansive slope of $\mathfrak{J}'$. An infinite-dimensional $\ell^2(\mathbb{N})$
  instance jointly satisfying every hypothesis and conclusion of Theorems 3.1–3.4 is proved in
  `Papers.arxiv_2110_03910.joint_nonvacuity_l2`.

## Source & Attribution

- **Title**: *Inertial Modified S-Iteration Process for Split Monotone Inclusion and Fixed Point Problem In Real Hilbert Space*
- **Author(s)**: Shamshad Husain, Uqba Rafat
- **Copyright**: Copyright © 2021 Shamshad Husain, Uqba Rafat (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.03910v1 (`arXiv:2110.03910v1`, submitted 2021-10-08); arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: All Section 1 and Section 2 definitions and preliminary lemmas, Algorithm
  (3.1), weak convergence Theorems 3.1–3.2, strong convergence Theorems 3.3–3.4, and Section 4
  Example 1 are formalized in `namespace Papers.arxiv_2110_03910`. Literal discrepancies in
  Lemma 2.1 and Example 1 / Table 1 (Eq. (4.1), Table 1) are shown not to hold as stated via
  counterexample and repaired/analyzed under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`); see `## Formalization Notes`.
- **Shared canonical carriers**: Reuses maximal monotone operators and resolvents
  (`MonotoneOperator.IsMaximalMonotone`, `MonotoneOperator.resolvent`,
  `MonotoneOperator.forwardBackwardOp`, `MonotoneOperator.isFixedPt_forwardBackwardOp_iff`,
  `MonotoneOperator.isAveragedIoc_forwardBackwardOp`), cocoercivity (`IsCocoercive`,
  `isFirmlyNonexpansive_iff_isCocoercive_one`), Hilbert identity (`norm_combo_sq`), Opial weak
  convergence (`NormedSpace.HasOpialShifted`,
  `Optimization.existsUnique_mem_and_tendsto_toWeakSpace_of_forall_tendsto_norm_sub`), Browder
  demiclosedness (`lipschitzWith_one_isWeaklyRegularOn`), Robbins–Siegmund boundedness
  (`robbins_siegmund_bddAbove`), convex normal cones (`VariationalAnalysis.convexNormalCone`),
  Hilbert adjoints (`ContinuousLinearMap.adjoint`), and `lp (fun _ : ℕ ↦ ℝ) 2`.

## Modules & Source Correspondence

- [`Preliminaries.lean`](Papers/arxiv_2110_03910/Preliminaries.lean) — Section 1 & Section 2 (`ASVAO-Template.tex:75–227`):
  - `resolvent_properties`, `smipSolSet`, `splitResolventOp`,
    `smipSolSet_subset_fixedPoints_splitResolventOp`, `lipschitzWith_one_splitResolventOp`,
    `splitResolventOp_zero_zero`, `lipschitzWith_one_splitResolventOp_zero`.
  - `identity_2_1` (Eq. (2.1)), `hilbert_opial_le`, `IsSemicompactOn`,
    `isSemicompactOn_of_unbounded`, `ConvergesFasterThan`, `HasSameConvergenceRate`,
    `SatisfiesConditionB`.
  - `lemma_2_1_counterexample`, `lemma_2_1_repaired` (Lemma 2.1), `lemma_2_2`,
    `lemma_2_2_strong` (Lemma 2.2), `lemma_2_3` (Lemma 2.3), `lemma_2_4` (Lemma 2.4),
    `lemma_2_5` (Lemma 2.5).
- [`Algorithm.lean`](Papers/arxiv_2110_03910/Algorithm.lean) — Section 3 algorithm & estimates
  (`ASVAO-Template.tex:246–262, 278–327`):
  - `inertialModSSeq`, `inertialModSW`, `inertialModSY` (Algorithm (3.1)).
  - `norm_inertialModSSeq_succ_sub_le`, `inertialModS_bounded_sub`, `norm_inertialModSSeq_sq_step`,
    `inertialModS_delta_summable`, `inertialModS_d3_d4_hold`.
- [`WeakConvergence.lean`](Papers/arxiv_2110_03910/WeakConvergence.lean) — Section 3 weak convergence
  (`ASVAO-Template.tex:245–269, 425–431`):
  - `theorem_3_1_general`, `theorem_3_1`, `theorem_3_1_of_cocoercive` (Theorem 3.1).
  - `theorem_3_2_general`, `theorem_3_2`, `theorem_3_2_of_cocoercive` (Theorem 3.2).
- [`StrongConvergence.lean`](Papers/arxiv_2110_03910/StrongConvergence.lean) — Section 3 strong convergence
  (`ASVAO-Template.tex:434–497`):
  - `theorem_3_3_general`, `theorem_3_3`, `theorem_3_3_of_cocoercive` (Theorem 3.3).
  - `theorem_3_4_general`, `theorem_3_4`, `theorem_3_4_of_cocoercive` (Theorem 3.4).
- [`Examples.lean`](Papers/arxiv_2110_03910/Examples.lean) — Section 4 numerical example & joint witness
  (`ASVAO-Template.tex:499–541`):
  - `exampleS`, `exampleU`, `exampleV`, `exampleA`, `exampleJ'`, `exampleSeq` (Eq. (4.1)).
  - `example_4_1_fixedPoint_discrepancy`, `example_4_1_table_discrepancy` (Table 1),
    `example_4_1_tendsto_one`.
  - `l2Witness_not_finiteDimensional`, `joint_nonvacuity_l2`.
