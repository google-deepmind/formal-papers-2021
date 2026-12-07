# Formalization of `arXiv:2110.02191`

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *"Upper bound on the rate of convergence and truncation bound for non-homogeneous birth and death processes on $\mathbb{Z}$"* (`arXiv:2110.02191v4`, compiled source `srzk_2021_10_15.tex`, dated 2021-10-15).

## Source & Attribution

- **Title**: *Upper bound on the rate of convergence and truncation bound for nonhomogeneous birth and death processes on $\mathbb{Z}$*
- **Author(s)**: Yacov Satin, Rostislav Razumchik, Alexander Zeifman, Ivan Kovalev
- **Copyright**: Copyright © 2021 Yacov Satin, Rostislav Razumchik, Alexander Zeifman, Ivan Kovalev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.02191 (`arXiv:2110.02191v4`); arXiv math.PR (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) below are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

All formal definitions, lemmas, theorems, corollaries, numerical examples, and statement-discrepancy witnesses are proved inside `namespace Papers.arxiv_2110_02191` strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.

- **Covered mathematical content**: Sections 2–4 of `srzk_2021_10_15.tex` (up to `\end{document}` at line 1710), including Figure 1 (`fig-eps-converted-to.pdf`), the Kolmogorov forward ODE in $\ell^1(\mathbb{Z})$, the semigroup/semicirculant reduction $D^*$, diagonal similarity $D^{**}$ and inhomogeneous Duhamel bounds, Theorem 1 (repaired rate bound and weak ergodicity for all initial distributions), Corollary 1 (repaired tail concentration inequalities), two-sided truncation bounds (Theorem 2 and the repaired mean truncation bound), and both numerical examples in Section 4.
- **Unformalized descriptive elements**: Figures 2–5 (`p0onZsex1a.png`, `onZvarEx1.png`, `p0onZsex2a.png`, `onZmeanEx2.png`, `onZvarEx2.png`) and accompanying numerical plot commentary are simulation visualizations rather than mathematical theorems; all explicit analytic formulas and error bounds reported in Section 4 are proved formally.
- **Statement notes**: Several intermediate inequalities and boundary expressions in Section 3 and two minor formula typos in Section 4 require repaired statements as documented with compiling counterexamples in [Formalization Notes](#formalization-notes).

## Module Map

### Reusable Background Modules (`PaperLib/`)

| Module | Mathematical Role |
| :--- | :--- |
| `PaperLib/Analysis/SequenceSpace/L1Operators.lean` | Operator norms, Lozinskii–Dahlquist $\ell^1$ logarithmic norms, and column-bounded infinite matrix operators on $\ell^1(\iota)$ |
| `PaperLib/Analysis/ODE/InhomogeneousLinear.lean` | Strongly integrable linear propagators on Banach spaces, dominated logarithmic-norm estimates, and inhomogeneous Duhamel bounds |

### Paper Modules (`Papers/arxiv_2110_02191/`)

| File | Mathematical Content |
| :--- | :--- |
| [`BilateralProcess.lean`](Papers/arxiv_2110_02191/BilateralProcess.lean) | Section 2 (`BilateralBDP`, `generatorOp`, `bdpProp`, `bdpProb`): $\ell^1$ generator norm, Kolmogorov forward well-posedness, $\ell^1$ contraction, nonnegativity and mass conservation |
| [`SemigroupTransform.lean`](Papers/arxiv_2110_02191/SemigroupTransform.lean) | Reduction to $\mathbb{Z}\setminus\{0\}$ (`reducedOp`, `forcingVec`), semicirculant transform `tailSumEntry` ($D^*$), bounded inverse `semicirculantInvOp` ($(D^*)^{-1}$), sharp $2\|D^*(\mathbf{z}_1-\mathbf{z}_2)\|_1$ bound, and intertwining with $B^*(t)$ |
| [`WeightedTransform.lean`](Papers/arxiv_2110_02191/WeightedTransform.lean) | Diagonal inverse `diagInvOp` ($(D^{**})^{-1}$), exponents `betaStarStarTerm` ($\beta^{**}_k$) and `betaStarStar` ($\beta^{**}$), `weightedOp` ($B^{**}(t)$), Cauchy propagator `weightedProp` ($V(t,s)$), and weighted Duhamel bridge |
| [`Convergence.lean`](Papers/arxiv_2110_02191/Convergence.lean) | Repaired Theorem 1 (`theorem1_bound`, `theorem1_weakErgodicity`, `theorem1`), repaired Corollary 1 (`corollary1_lower_tail`, `corollary1_upper_tail`, `corollary1`, `corollary1_zero_initial`), and Section 3 counterexamples |
| [`TruncatedProcess.lean`](Papers/arxiv_2110_02191/TruncatedProcess.lean) | Two-sided truncation `truncBDP` ($X^*(t)$ on $[N_1, N_2]$), support invariance, finite-state exponent `betaStar`, and coordinatewise tail estimates (`trunc_coord_le`) |
| [`Truncation.lean`](Papers/arxiv_2110_02191/Truncation.lean) | Difference Duhamel equation, exact $D^*$ cancellation, `weighted_trunc_diff_norm_le`, `theorem2_sharp`, `theorem2` (Eq. (12)), and repaired `mean_truncation_bound` |
| [`TruncationErrata.lean`](Papers/arxiv_2110_02191/TruncationErrata.lean) | Counterexamples for unrestricted $\beta^*_{N_2+1}$, the factor-of-$2$ step in Theorem 2, and the mean truncation bound |
| [`ExampleOne.lean`](Papers/arxiv_2110_02191/ExampleOne.lean) | Section 4, Example 1: general Eq. (20) formula, $S=2$ convergence and $N=150$ truncation bounds ($\le 2\times 10^{-8}$), plus comparison with the unsimplified Eq. (12) formula |
| [`ExampleTwo.lean`](Papers/arxiv_2110_02191/ExampleTwo.lean) | Section 4, Example 2: double-ended queueing / taxicab model, general Eq. (21) formula, $N=150$ truncation bounds ($\le 10^{-7}$), and $\delta<1$ counterexample |
| [Formalization Notes](#formalization-notes) | Formalized statement discrepancies, counterexamples, and verified repairs |

## Formalization Notes

All references below are to the compiled preprint source `srzk_2021_10_15.tex` (`arXiv:2110.02191v4`, dated 2021-10-15). Every discrepancy recorded here is witnessed by a compiling theorem on genuine $\ell^1(\mathbb{Z})$ probability distributions and `BilateralBDP` instances inside `namespace Papers.arxiv_2110_02191`.

### 1. Sign Error in the Semicirculant Formal Power Series Product (L622)

- **Source location**: `srzk_2021_10_15.tex:622` (`P_L(z) P_U(z) = \sum_{i=0}^\infty z^i (i+1)`).
- **Discrepancy**: Since $D^*_L$ has all lower-triangular entries equal to $-1$, its associated formal power series is $P_L(z) = -\sum_{i=0}^\infty z^i = -(1-z)^{-1}$, while $P_U(z) = \sum_{i=0}^\infty z^i = (1-z)^{-1}$. Hence $P_L(z) P_U(z) = -\sum_{n=0}^\infty (n+1) z^n$ carries a negative sign, consistent with the stated reciprocal $(P_L(z) P_U(z))^{-1} = -1 + 2z - z^2$ at L623.
- **Formalization**: [`semicirculant_power_series_sign_erratum`](Papers/arxiv_2110_02191/SemigroupTransform.lean#L1095) and [`semicirculant_power_series_cauchy_ne`](Papers/arxiv_2110_02191/Convergence.lean#L1106) verify that $\sum_{k=0}^n (-1)\cdot 1 = -(n+1) \neq n+1$ and that multiplication with $(-1 + 2z - z^2)$ gives the multiplicative identity $1$.

### 2. Theorem 1 Formula Eq. (3) and Intermediate Norm Inequality (L458–466, L832–836)

- **Source location**: `srzk_2021_10_15.tex:458-466` (Eq. (3)) and `srzk_2021_10_15.tex:832-836`.
- **Discrepancies**:
  1. At L832–836, the paper writes $\|{\bf p}^*(t) - {\bf p}^{**}(t)\| \le 2\|{\bf z}^*(t) - {\bf z}^{**}(t)\| \le \|D{\bf z}^*(t) - D{\bf z}^{**}(t)\|$. For ${\bf p}^* = \delta_1$, ${\bf p}^{**} = \delta_0$, and $d_k \equiv 1$, one has $2\|{\bf z}^* - {\bf z}^{**}\|_1 = 2$ whereas $\|D({\bf z}^* - {\bf z}^{**})\|_1 = 1$.
  2. In Eq. (3) (L458–466), the missing factor of $2$, missing absolute value $|p^*_k(0) - p^{**}_k(0)|$, and stray upper limit $^N$ on the infinite sum yield RHS $1 < 2 = \|{\bf p}^*(0) - {\bf p}^{**}(0)\|_1$ at $t = 0$ for ${\bf p}^*(0) = \delta_1$, ${\bf p}^{**}(0) = \delta_0$, $d_k \equiv 1$ (and similarly on a process satisfying every hypothesis of Theorem 1 with $d_k = 2^{|k|-1}$).
  3. At L808, $\inf_k \beta^{**}_k(t) < \infty$ is a typographical slip for $\inf_k \beta^{**}_k(t) > -\infty$ (lower boundedness `BddBelow`, ensuring $B^{**}(t)$ is bounded in $\ell^1$).
- **Counterexamples & Repairs**:
  - [`theorem1_intermediate_inequality_erratum`](Papers/arxiv_2110_02191/Convergence.lean#L719), [`theorem1_missing_factor_two_erratum`](Papers/arxiv_2110_02191/Convergence.lean#L771), and the full-hypothesis witness [`theorem1_missing_factor_two_witness`](Papers/arxiv_2110_02191/Convergence.lean#L977) on `absorbingZeroBDP` with `geomWeightSeq`.
  - Sharp true bound [`norm_sub_le_two_norm_reducedVec`](Papers/arxiv_2110_02191/SemigroupTransform.lean#L463) / [`norm_diff_le_two_norm_of_fullInvOp`](Papers/arxiv_2110_02191/WeightedTransform.lean#L1210): $\|{\bf p}^* - {\bf p}^{**}\|_1 \le 2\|D^*({\bf z}^* - {\bf z}^{**})\|_1 \le 2\|D({\bf z}^* - {\bf z}^{**})\|_1$.
  - Repaired Theorem 1 ([`theorem1_bound`](Papers/arxiv_2110_02191/Convergence.lean#L156) and [`theorem1`](Papers/arxiv_2110_02191/Convergence.lean#L267)) proves the factor-$2$ bound with $|p^*_k(0) - p^{**}_k(0)|$ when the weighted prefix series is summable, and deduces weak ergodicity (`theorem1_weakErgodicity`) for **all** initial probability distributions via finite-support $\ell^1$ density ([`exists_finset_probVec_close`](Papers/arxiv_2110_02191/BilateralProcess.lean#L250)) and $\ell^1$ contraction ([`norm_bdpProb_sub_le`](Papers/arxiv_2110_02191/BilateralProcess.lean#L993)).

### 3. Corollary 1 Finite Initial Sum Typo (L868, L914, L918, L968, L979)

- **Source location**: `srzk_2021_10_15.tex:868`, `914`, `918`, `968`, `979` (Eq. (9), Eq. (11)).
- **Discrepancies**: The upper bound Eq. (11) writes $p_k(t)$ inside the initial-condition term at L914/L918 (meaning $p_k(0)$) and truncates the initial-condition sum in Eq. (9), L968, and L979 to $k \in [-N, N] \setminus \{0\}$ instead of $k \in \mathbb{Z} \setminus \{0\}$. For $t = 0$, $N = 1$, and initial distribution ${\bf p}(0) = \delta_2$, $\Pr(|X(0)| \ge 1) = 1$, whereas the finite-sum RHS equals $0$ when $\overline{\lambda}_0 = \overline{\mu}_0 = 0$.
- **Counterexamples & Repairs**:
  - [`corollary1_finite_initial_sum_erratum`](Papers/arxiv_2110_02191/Convergence.lean#L1014) and the full-hypothesis witness [`corollary1_finite_initial_sum_witness`](Papers/arxiv_2110_02191/Convergence.lean#L1059) on `absorbingZeroBDP`.
  - Repaired Corollary 1 (`corollary1_lower_tail`, `corollary1_upper_tail`, [`corollary1`](Papers/arxiv_2110_02191/Convergence.lean#L627), and the $X(0) = 0$ specialization [`corollary1_zero_initial`](Papers/arxiv_2110_02191/Convergence.lean#L677)) sums over all $k \in \mathbb{Z} \setminus \{0\}$.

### 4. Truncated Exponent $\beta^*(t)$ Indexing in Theorem 2 (L1113)

- **Source location**: `srzk_2021_10_15.tex:1113` (`\beta^*(t) = \inf_{k \in \mathbb{Z}\setminus\{0\}} \beta^*_k(t)`).
- **Discrepancy**: Extending the infimum for the truncated process $X^*(t)$ on $\{N_1, \dots, N_2\}$ over all $k \in \mathbb{Z} \setminus \{0\}$ instead of restricting to $k \in [N_1, N_2] \setminus \{0\}$ evaluates $\beta^*_{N_2+1}(t) = -(d^*_{N_2} / d^*_{N_2+1})\mu_{N_2}(t) < 0$ whenever $\mu_{N_2}(t) > 0$. On Example 1 ($N_1 = -150$, $N_2 = 150$, $d^*_k = (4/3)^{|k|-1}$), the restricted finite-state infimum is $\ge 1/3$, while the unrestricted infimum is $\le -9/2$.
- **Counterexample & Repair**:
  - [`truncation_betaStar_unrestricted_erratum`](Papers/arxiv_2110_02191/TruncationErrata.lean#L161).
  - Repaired definition [`betaStar`](Papers/arxiv_2110_02191/TruncatedProcess.lean#L284) takes the infimum over [`TruncIndex`](Papers/arxiv_2110_02191/TruncatedProcess.lean#L251) ($k \in [N_1, N_2] \setminus \{0\}$), matching the finite-state operator on $\ell^1([N_1, N_2] \setminus \{0\})$. (In addition, L1153 has a minor index typo $N_1$ for $N_2$ in $\sum_{j=1}^{N_1} d_j$, and L1185 omits the standing requirement $\min(d_{-1}, d_1) \le d_k$ when replacing $d_k$ by $d = \min(d_{-1}, d_1)$ in Eq. (12).)

### 5. Intermediate Inequality in Theorem 2 Proof (L1212)

- **Source location**: `srzk_2021_10_15.tex:1212` ($\|{\bf p}(t) - {\bf p}^*(t)\| \le \frac{1}{d}\|D({\bf z}(t) - {\bf z}^*(t))\|$).
- **Discrepancy**: Passing from L1190 to L1195 omits the state-$0$ error $|p_0(t) - p^*_0(t)|$, losing a factor of $2$ (witnessed, for example, by ${\bf p} = \delta_1$, ${\bf p}^* = \delta_0$). In addition, the inequality at L1212 fails due to sign cancellation / reversed triangle inequality in $D^*({\bf z} - {\bf z}^*)$: for ${\bf p} = \delta_1$, ${\bf p}^* = \delta_2$, and $d_k \equiv 1$ ($d = 1$), $|p_0 - p^*_0| = 0$, yet $D^*({\bf z} - {\bf z}^*) = e_2$ gives $\frac{1}{d}\|D({\bf z} - {\bf z}^*)\|_1 = 1 < 2 = \|{\bf p} - {\bf p}^*\|_1$ (and $1 < 3$ on the weighted prefix sum). Conversely, in the preceding step L1155, exact $D^*$ cancellation eliminates the prefix sums $\sum_{j=N_1}^{-1} d_j$ and $\sum_{j=1}^{N_2} d_j$ (replacing them with single boundary weights $d_{N_1-1}$ and $d_{N_2+1}$).
- **Counterexample & Repairs**:
  - [`theorem2_intermediate_inequality_erratum`](Papers/arxiv_2110_02191/TruncationErrata.lean#L430).
  - [`theorem2_sharp`](Papers/arxiv_2110_02191/Truncation.lean#L552) proves the sharp bound with factor $2/c$ ($c \le d_k$) and single boundary weights $d_{N_1-1}, d_{N_2+1}$; [`theorem2`](Papers/arxiv_2110_02191/Truncation.lean#L594) recovers verbatim Eq. (12) whenever $\min(d_{-1}, d_1) \le d_k$ for all $k$.

### 6. Mean Truncation Bound (L1231, L1259, L1265)

- **Source location**: `srzk_2021_10_15.tex:1231`, `1259`, `1265`.
- **Discrepancies**:
  1. L1231 and L1265 write $k|p_k(t) - p^*_k(t)|$ instead of $|k||p_k(t) - p^*_k(t)|$ (signed vs absolute weights; corrected to $|k|$ at L1378 and L1483).
  2. At L1259, the claimed inequality $\sum_{k \neq 0} |k||p_k - p^*_k| \le \frac{1}{W}\|D({\bf z} - {\bf z}^*)\|_1$ fails both for finite-support distributions (${\bf p} = \delta_1$, ${\bf p}^* = \delta_2$, $d_k \equiv 1$, $W = 1$: LHS $= 3 > 1 =$ RHS) and asymptotically when $d_k \equiv 1$ ($W = 1$), where $\sum_{k \neq 0} |k||p_k - p^*_k|$ can diverge while $D({\bf z} - {\bf z}^*) \in \ell^1$. The proof step L1250–1259 replaces $k$ by $\sum_{j=1}^k d_j / W$, which bounds $|k|$ only if $\sup_k |k| / \sum_{j=1}^k d_j < \infty$, whereas the sharp column norm of $D^{-1}$ against $|k|$ requires $\sup_{j \neq 0} (2|j| - 1)/d_j < \infty$.
- **Counterexamples & Repair**:
  - [`mean_truncation_intermediate_erratum`](Papers/arxiv_2110_02191/TruncationErrata.lean#L544) and [`mean_truncation_d_const_divergence_erratum`](Papers/arxiv_2110_02191/TruncationErrata.lean#L602).
  - Repaired bound [`mean_truncation_bound`](Papers/arxiv_2110_02191/Truncation.lean#L715) assumes a uniform bound $C$ on $(2|j|-1)/d_j$ and proves both `Summable` and the bound with constant $C$ (which still covers the geometric weights used in Examples 1 and 2).

### 7. Numerical Examples Typos and Loose Bound Check (L1320, L1370–1379, L1450)

- **Source locations**: `srzk_2021_10_15.tex:1320`, `1370–1379`, and `1450`.
- **Discrepancies**:
  1. In Example 1 (L1320), the condition for $\mu_i(t) h$ reads $j - i = 1$ (duplicating L1319) instead of $j - i = -1$, and L1321 states $-(\lambda(t)+\mu_i(t))h$ instead of $1 - (\lambda(t)+\mu_i(t))h$. Moreover, using the exact $D^*$ cancellation of [`theorem2_sharp`](Papers/arxiv_2110_02191/Truncation.lean#L552) and [`mean_truncation_bound`](Papers/arxiv_2110_02191/Truncation.lean#L715) ($C = 6$), all three bounds (`‖D(z - z*)‖₁`, `‖p - p*‖₁`, and `∑ |k||p_k - p*_k|`) lie strictly below $2 \times 10^{-8}$ (`ex1_trunc_weighted_diff_le`, [`ex1_trunc_prob_bound`](Papers/arxiv_2110_02191/ExampleOne.lean#L953), [`ex1_trunc_mean_bound`](Papers/arxiv_2110_02191/ExampleOne.lean#L1017)), whereas the unsimplified L1176 and Eq. (12) formulas evaluate strictly above $2 \times 10^{-8}$ at $N = 150$ ([`ex1_loose_theor2_gt_two_e_neg_eight`](Papers/arxiv_2110_02191/ExampleOne.lean#L1040)).
  2. In Example 2 (L1450), the condition on $\delta$ is printed as $\delta < 1$ instead of $\delta > 1$. When $\delta = 7/8 < 1$ and $c = 2$ on `ex2BDP`, $\beta^{**}(t) \le -7/64 < 0$ and $\inf_k d_k = 0 \neq 1$ ([`ex2_delta_lt_one_erratum`](Papers/arxiv_2110_02191/ExampleTwo.lean#L978)). With $\delta = 8/7 > 1$ and $\delta^* = \sqrt{2} > 1$, all bounds in Example 2 hold cleanly ([`ex2_trunc_prob_bound`](Papers/arxiv_2110_02191/ExampleTwo.lean#L898), [`ex2_trunc_mean_bound`](Papers/arxiv_2110_02191/ExampleTwo.lean#L954)).
