# Frequency Limited $\mathcal{H}_2$ Optimal Model Reduction of Large-Scale Sparse Dynamical Systems (`arXiv:2101.04566v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All citations refer to the compiled LaTeX source `main1.tex` of
`arXiv:2101.04566v1` (Xin Du, M. Monir Uddin, A. Mostakim Fony, Md. Tanzim Hossain, and
Mohammaed Sahadat-Hossain, *Frequency Limited $\mathcal{H}_2$ Optimal Model Reduction of
Large-Scale Sparse Dynamical Systems*). Every item below is accompanied by a compiling
counterexample on genuine, non-degenerate Hurwitz-stable dynamical systems in
`Papers/arxiv_2101_04566/Errata.lean` and a proved amended statement in the corresponding module.

### 1. Cross-term sign in the controllability $\mathcal{H}_2$-error trace formula (Section 2, eq. `eq:gensys:eerrex`)

- **Source location**: `main1.tex`, Section 2, eq. `eq:gensys:eerrex`, line 186
  (`arXiv:2101.04566v1`).
- **Note**: With $C_\Xi = [C, -\hat{C}]$ and
  $P_\Xi = \begin{bmatrix} P & M \\ M^\mathsf{T} & \hat{P} \end{bmatrix}$, the controllability
  trace formula prints
  $\sqrt{\mathrm{Tr}(C P C^\mathsf{T}) + \mathrm{Tr}(\hat{C} \hat{P} \hat{C}^\mathsf{T}) + 2\,\mathrm{Tr}(C M \hat{C}^\mathsf{T})}$.
  Because the second block of $C_\Xi$ carries a minus sign, expanding
  $\mathrm{Tr}(C_\Xi P_\Xi C_\Xi^\mathsf{T})$ yields $-2\,\mathrm{Tr}(C M \hat{C}^\mathsf{T})$.
  (In contrast, the observability formula with $B_\Xi = \binom{B}{\hat{B}}$ has
  $+2\,\mathrm{Tr}(B^\mathsf{T} N \hat{B})$ because the negative sign is already absorbed into the
  Sylvester equation $A^\mathsf{T} N + E^\mathsf{T} N \hat{A} - C^\mathsf{T} \hat{C} = 0$.)
- **Counterexample**: `Papers.arxiv_2101_04566.erratum_trace_cross_sign`
  (`Papers/arxiv_2101_04566/Errata.lean`) instantiates identical Hurwitz-stable $2 \times 2$ full
  and reduced realizations ($E = I_2, A = \hat{A} = -I_2, B = \hat{B} = I_2, C = \hat{C} = I_2$).
  The unique error Lyapunov solution has $P = M = \hat{P} = \frac{1}{2} I_2$, giving
  $\mathrm{Tr}(C_\Xi P_\Xi C_\Xi^\mathsf{T}) = 0$ (matching $G - \hat{G} = 0$), whereas the
  printed $+2\,\mathrm{Tr}(C M \hat{C}^\mathsf{T})$ formula evaluates to $4 \ne 0$.
- **Formalized statement**: `Papers.arxiv_2101_04566.trace_errorRealization_ctrl`
  (`Papers/arxiv_2101_04566/InfiniteHorizon.lean`).

### 2. $E^{-1}$-scaling mismatch between the Wilson conditions and reduced-order matrices (Section 2, eqs. `eq:gensys:wilsoncondition2` and `eq:gensys:reducedmatrices`)

- **Source location**: `main1.tex`, Section 2, eqs.
  `eq:gensys:wilsoncondition1`–`eq:gensys:reducedmatrices`, lines 206–220 (`arXiv:2101.04566v1`).
- **Note**: For the unscaled generalized Sylvester equations
  $A M + E M \hat{A}^\mathsf{T} + B \hat{B}^\mathsf{T} = 0$ (`eq:gensys:splitedlyap3`) and
  $A^\mathsf{T} N + E^\mathsf{T} N \hat{A} - C^\mathsf{T} \hat{C} = 0$ (`eq:gensys:splitedlyap6`),
  the stationarity conditions for $\Xi^2$ are $\hat{Q} \hat{P} + N^\mathsf{T} E M = 0$,
  $\hat{Q} \hat{B} + N^\mathsf{T} B = 0$, and $\hat{C} \hat{P} - C M = 0$, which yield
  $W^\mathsf{T} E V = I_r$, $\hat{A} = W^\mathsf{T} A V$, $\hat{B} = W^\mathsf{T} B$, and
  $\hat{C} = C V$ with $V = M \hat{P}^{-1}$ and $W^\mathsf{T} = -\hat{Q}^{-1} N^\mathsf{T}$.
  The preprint instead prints $\hat{Q} \hat{B} + N^\mathsf{T} E^{-1} B = 0$ in
  `eq:gensys:wilsoncondition2` and $\hat{A} = W^\mathsf{T} E^{-1} A V$, $\hat{B} = W^\mathsf{T} B$
  in `eq:gensys:reducedmatrices` (mixing the $E$-biorthogonal convention $W^\mathsf{T} E V = I_r$
  with the $E^{-1}$-scaled Euclidean convention $W_0^\mathsf{T} V_0 = I_r$ used in Algorithms 1 and
  2; in addition, lines 196–198 write $\nabla_{\hat{A}}\Xi$ for $\nabla_{\hat{A}}(\Xi^2)$ with
  cross-Gramian symbols $(W, V)$ in place of $(N, M)$).
- **Counterexample**: `Papers.arxiv_2101_04566.erratum_wilson_E_inv_mismatch`
  (`Papers/arxiv_2101_04566/Errata.lean`) takes the Hurwitz-stable $2 \times 2$ generalized
  realization $E = 2 I_2$, $A = -2 I_2$, $B = 2 I_2$, $C = I_2$ and exact reduced realization
  $\hat{A} = -I_2$, $\hat{B} = I_2$, $\hat{C} = I_2$. All three repaired Wilson conditions hold
  with $W^\mathsf{T} E V = I_2$ and $W^\mathsf{T} A V = \hat{A}$, while
  $\hat{Q} \hat{B} + N^\mathsf{T} E^{-1} B \ne 0$ and
  $W^\mathsf{T} E^{-1} A V = -\frac{1}{2} I_2 \ne \hat{A}$.
- **Amended theorems**: `Papers.arxiv_2101_04566.IsWilsonStationary`,
  `Papers.arxiv_2101_04566.hasDerivAt_h2ErrorSq`,
  `Papers.arxiv_2101_04566.wilson_biorthogonal`, `Papers.arxiv_2101_04566.wilson_Bhat_eq`,
  `Papers.arxiv_2101_04566.wilson_Chat_eq`, `Papers.arxiv_2101_04566.wilson_Ahat_eq`,
  `Papers.arxiv_2101_04566.wilson_Ahat_eq_dual`, `Papers.arxiv_2101_04566.wilsonHerm_Ahat_eq`,
  `Papers.arxiv_2101_04566.wilsonHerm_Ahat_eq_dual`
  (`Papers/arxiv_2101_04566/WilsonConditions.lean`), and
  `Papers.arxiv_2101_04566.petrovGalerkinRealization_E_inv`
  (`Papers/arxiv_2101_04566/TSIA.lean`).

### 3. Omitted inverse and sign in the frequency-domain Gramian integrands (Sections 2 and 3, eq. `eq:sec:flmor:flgram`)

- **Source location**: `main1.tex`, Section 2 (lines 106–110) and Section 3, eq.
  `eq:sec:flmor:flgram` (lines 272–275) (`arXiv:2101.04566v1`).
- **Note**: The right factor in the controllability Gramian integrand is written
  $(\imath \nu E^\mathsf{T} - A^\mathsf{T})$ instead of
  $(-\imath \nu E^\mathsf{T} - A^\mathsf{T})^{-1} = ((\imath \nu E - A)^{-1})^\mathrm{H}$ (and
  similarly for the observability Gramian integrand). Without the inverse and conjugate sign, the
  integrand does not satisfy the frequency-limited Lyapunov equation `eq:flmor:flimgrams`.
- **Counterexample**: `Papers.arxiv_2101_04566.erratum_gramian_integrand_missing_inv`
  (`Papers/arxiv_2101_04566/Errata.lean`) evaluates both integrands on the Hurwitz-stable
  $2 \times 2$ realization $E = I_2, A = -I_2, B = I_2$ at $\nu = 1$, showing that the true
  integrand equals $\frac{1}{2} I_2$ whereas the printed integrand equals $I_2$.
- **Amended definitions and theorems**: `Papers.arxiv_2101_04566.infiniteFreqCtrlGramian`,
  `Papers.arxiv_2101_04566.infiniteFreqObsGramian`
  (`Papers/arxiv_2101_04566/InfiniteHorizon.lean`),
  `Papers.arxiv_2101_04566.freqLimitedCtrlGramian`,
  `Papers.arxiv_2101_04566.freqLimitedObsGramian`,
  `Papers.arxiv_2101_04566.freqLimitedCtrlGramian_lyap`, and
  `Papers.arxiv_2101_04566.freqLimitedObsGramian_lyap`
  (`Papers/arxiv_2101_04566/FrequencyLimited.lean`).

### 4. Omitted transposes and cross-term sign in the frequency-limited observability block equations (Section 3, eqs. `eq:flmor:splitedlyap4`–`eq:flmor:splitedlyap6` and `eq:flmor:alg:se2`)

- **Source location**: `main1.tex`, Section 3, eqs.
  `eq:flmor:splitedlyap4`–`eq:flmor:splitedlyap6` (lines 330–335) and Algorithm 2, eq.
  `eq:flmor:alg:se2` (line 367) (`arXiv:2101.04566v1`).
- **Note**: Splitting the error observability Lyapunov equation
  $A_\Xi^\mathrm{H} Q_{\Xi,\omega} E_\Xi + E_\Xi^\mathrm{H} Q_{\Xi,\omega} A_\Xi + C_{\Xi,\omega}^* C_\Xi^\mathrm{H} C_\Xi + C_\Xi^\mathrm{H} C_\Xi C_{\Xi,\omega} = 0$
  with $C_\Xi = [C, -\hat{C}]$ produces
  $A^\mathrm{H} Q_\omega E + E^\mathrm{H} Q_\omega A + C_\omega^* C^\mathrm{H} C + C^\mathrm{H} C C_\omega = 0$,
  $\hat{A}^\mathrm{H} \hat{Q}_\omega + \hat{Q}_\omega \hat{A} + \hat{C}_\omega^* \hat{C}^\mathrm{H} \hat{C} + \hat{C}^\mathrm{H} \hat{C} \hat{C}_\omega = 0$,
  and
  $A^\mathrm{H} N_\omega + E^\mathrm{H} N_\omega \hat{A} - C_\omega^* C^\mathrm{H} \hat{C} - C^\mathrm{H} \hat{C} \hat{C}_\omega = 0$.
  Equations `eq:flmor:splitedlyap4`–`eq:flmor:splitedlyap6` and `eq:flmor:alg:se2` transpose $E$
  and $\hat{A}$ on the right instead of $A$ and $E$ on the left (repeating the controllability
  pattern) and print $+C_\omega^* C^\mathsf{T} \hat{C}$ instead of
  $-C_\omega^* C^\mathsf{T} \hat{C}$.
- **Counterexample**: `Papers.arxiv_2101_04566.erratum_fl_obs_lyap_transpose`
  (`Papers/arxiv_2101_04566/Errata.lean`) verifies on a non-symmetric Hurwitz-stable $2 \times 2$
  realization that the unique solution $N_\omega$ of the true block $(1, 2)$ equation produces a
  nonzero residual in the printed equation `eq:flmor:splitedlyap6`.
- **Amended theorems**: `Papers.arxiv_2101_04566.errorRealization_freqLimited_obsLyap_iff`
  (`Papers/arxiv_2101_04566/FrequencyLimited.lean`) and
  `Papers.arxiv_2101_04566.freqLimitedObsSylvester_schur_solve`
  (`Papers/arxiv_2101_04566/SylvesterSolvers.lean`).

### 5. Omitted $E_1^{-1}$ factor in $\hat{J}_2$ (and typo $\hat{J}_4^{-1}$) in index-1 structured reduced matrices (Section 5, eq. `eq:rmat4dae`)

- **Source location**: `main1.tex`, Section 5, eq. `eq:rmat4dae`, lines 473–482
  (`arXiv:2101.04566v1`).
- **Note**: Projecting the Schur-eliminated state and input matrices
  $A = J_1 - J_2 J_4^{-1} J_3$ and $B = B_1 - J_2 J_4^{-1} B_2$ under the paper's $E_1^{-1}$-scaled
  convention $\hat{A} = W^\mathsf{T} E_1^{-1} A V$, $\hat{B} = W^\mathsf{T} E_1^{-1} B$ gives
  $\hat{A} = (W^\mathsf{T} E_1^{-1} J_1 V) - (W^\mathsf{T} E_1^{-1} J_2) J_4^{-1} (J_3 V)$ and
  $\hat{B} = (W^\mathsf{T} E_1^{-1} B_1) - (W^\mathsf{T} E_1^{-1} J_2) J_4^{-1} B_2$.
  Line 481 omits $E_1^{-1}$ from $\hat{J}_2 = W^\mathsf{T} J_2$ (and line 474 writes
  $\hat{J}_4^{-1}$ in place of $J_4^{-1}$).
- **Counterexample**: `Papers.arxiv_2101_04566.erratum_index1_J2_missing_E1_inv`
  (`Papers/arxiv_2101_04566/Errata.lean`) instantiates a $2 \times 2$ index-1 realization with
  $E_1 = 2 I_2$, showing that $\hat{J}_1 - (W^\mathsf{T} J_2) J_4^{-1} (J_3 V) = (-3/2)$ differs
  from the projected reduced state matrix $W^\mathsf{T} E_1^{-1} A V = (-1)$.
- **Amended definition and theorem**: `Papers.arxiv_2101_04566.Index1Realization.reducedRealization`
  and `Papers.arxiv_2101_04566.Index1Realization.reducedRealization_eq_projected`
  (`Papers/arxiv_2101_04566/Index1Equivalence.lean`).

### 6. Schur factorization argument $\hat{A}$ versus $\hat{A}^\mathsf{T}$ and notation typos in Algorithms 3 and 4 (Sections 4 and 5)

- **Source location**: `main1.tex`, Section 4, eqs. `eq:sgse:gsylv_sol`–`eq:gsylv_sol1`
  and Algorithm 3 (``, lines 382–441); Section 5, Algorithm 4
  (``, lines 486–552) (`arXiv:2101.04566v1`).
- **Note**: Equation `eq:sgse:gsylv_sol` is $A X + E X \hat{A}^\mathsf{T} + F = 0$, whereas
  Step 1 of Algorithms 3 and 4 takes the Schur decomposition of $\hat{A} = Q S Q^*$ rather than
  $\hat{A}^\mathsf{T} = Q S Q^*$ (or $\hat{A}^\mathrm{H} = Q S Q^*$ over $\mathbb{C}$, in addition
  to printing $U^*$ / $Z^*$ for $Q^*$ in the final back-transformation and index $S_{ii}$ for
  $S_{jj}$ in Section 5). When $\hat{A}$ is non-symmetric, substituting $\hat{A} = Q S Q^*$ solves
  $A X + E X \hat{A} + F = 0$ rather than $A X + E X \hat{A}^\mathsf{T} + F = 0$.
- **Counterexample**: `Papers.arxiv_2101_04566.erratum_schur_transpose_mismatch`
  (`Papers/arxiv_2101_04566/Errata.lean`) takes upper-triangular non-symmetric
  $\hat{A} = \begin{bmatrix} -1 & 1 \\ 0 & -2 \end{bmatrix}$ and proves that solving with the
  upper-triangular factor of $\hat{A}$ yields $X$ satisfying $A X + E X \hat{A} + F = 0$ while
  $A X + E X \hat{A}^\mathsf{T} + F \ne 0$.
- **Amended theorems**: `Matrix.semiGenSylvesterSchurSolve_spec`
  (`PaperLib/NumericalAnalysis/LinearAlgebra/SemiGeneralizedSylvester.lean`),
  `Papers.arxiv_2101_04566.freqLimitedCtrlSylvester_schur_solve`, and
  `Papers.arxiv_2101_04566.index1SylvesterSchurSolve_spec`
  (`Papers/arxiv_2101_04566/SylvesterSolvers.lean`).

### 7. Prefactor sign and pencil sign in the complex-logarithm filter formulas (Section 3 and Algorithm 4)

- **Source location**: `main1.tex`, Section 3 (lines 286–287 and 309–310) and Section 5,
  Algorithm 4 (``, lines 522–523) (`arXiv:2101.04566v1`).
- **Note**: Evaluating the filter integrals
  $B_\omega = \frac{1}{2\pi} \int_{\omega_1}^{\omega_2} E(\imath \nu E - A)^{-1} \, d\nu$ and
  $C_\omega = \frac{1}{2\pi} \int_{\omega_1}^{\omega_2} (\imath \nu E - A)^{-1} E \, d\nu$ on a
  Hurwitz-stable pencil ($\mathrm{Re}(\lambda) < 0$, so $\mathrm{Re}(\imath \nu - \lambda) > 0$ on
  the principal branch) yields
  $B_\omega = -\frac{\imath}{2\pi}\bigl(\ln(\imath\omega_2 E - A) - \ln(\imath\omega_1 E - A)\bigr)$
  and similarly for $C_\omega$. Lines 286–287, 309–310, and 522–523 instead write
  $+\frac{\imath}{2\pi}\ln\bigl((A + \imath\omega_2 E)(A + \imath\omega_1 E)^{-1}\bigr)$ and
  $+\frac{\imath}{2\pi}\ln\bigl((\hat{A} + \imath\omega_1 I)^{-1}(\hat{A} + \imath\omega_2 I)\bigr)$.
  Because $\lambda + \imath\omega = -\overline{(\imath\omega - \lambda)}$ for real $\lambda < 0$,
  both sign changes together replace $B_\omega$ and $\hat{B}_\omega$ by their complex conjugates on
  asymmetric frequency bands $[\omega_1, \omega_2]$ (and fail to commute when $A E \ne E A$), so
  substituting the printed formulas into the cross-Gramian Sylvester equation `eq:flmor:splitedlyap3`
  negates the imaginary part of $B_\omega B \hat{B}^\mathrm{H} + B \hat{B}^\mathrm{H} \hat{B}_\omega^\mathrm{H}$.
- **Counterexample**: `Papers.arxiv_2101_04566.erratum_fl_filter_log_sign_and_order`
  (`Papers/arxiv_2101_04566/Errata.lean`) evaluates both expressions on the Hurwitz-stable pair
  $(E, A, B) = (I_2, -I_2, I_2)$ and $(\hat{A}, \hat{B}) = (-2 I_2, I_2)$ over $[\omega_1, \omega_2] = [0, 1]$,
  showing that $B_\omega = -\frac{\imath}{2\pi}\log(1 + \imath) I_2$ differs from the printed
  $+\frac{\imath}{2\pi}\log(1 - \imath) I_2$ and that the unique cross-Gramian solution $M_\omega$
  produces a nonzero residual when $(B_\omega, \hat{B}_\omega)$ are replaced by the printed
  logarithm formulas.
- **Amended definitions and theorems**: `Papers.arxiv_2101_04566.freqLimitedFilterLeft`,
  `Papers.arxiv_2101_04566.freqLimitedFilterRight` (`Papers/arxiv_2101_04566/Defs.lean`),
  `Papers.arxiv_2101_04566.integral_inv_imag_sub_eq_log`,
  `Papers.arxiv_2101_04566.freqLimitedFilterLeft_eq_log_of_biorthogonal`, and
  `Papers.arxiv_2101_04566.freqLimitedFilterRight_eq_log_of_biorthogonal`
  (`Papers/arxiv_2101_04566/FrequencyLimited.lean`).

### 8. Filter-intertwining requirement for Wilson stationarity of FL-TSIA fixed points (Section 3, lines 340–345 and Algorithm 2)

- **Source location**: `main1.tex`, Section 3, lines 340–345 and Algorithm 2
  (``, lines 354–373) (`arXiv:2101.04566v1`).
- **Note**: Lines 342–344 state that constructing $(V, W)$ from $(M_\omega, N_\omega)$ in
  the frequency-limited Two-Sided Iteration Algorithm yields a reduced-order model satisfying
  Wilson's first-order optimality conditions. On a finite frequency band $[\omega_1, \omega_2]$,
  multiplying the controllability Sylvester equation
  $A M_\omega + E M_\omega \hat{A}^\mathrm{H} + B_\omega B \hat{B}^\mathrm{H} + B \hat{B}^\mathrm{H} \hat{B}_\omega^\mathrm{H} = 0$
  on the left by $W^\mathrm{H}$ produces $W^\mathrm{H} (B_\omega B) \hat{B}^\mathrm{H}$ rather than
  $\hat{B}_\omega \hat{B} \hat{B}^\mathrm{H}$ unless the filter-intertwining identity
  $W^\mathrm{H} (B_\omega B) = \hat{B}_\omega \hat{B}$ holds (and dually
  $(C C_\omega) M_\omega = \hat{C} \hat{C}_\omega$; moreover, exact first-order
  $\mathcal{H}_{2,\omega}$ stationarity with respect to $\hat{A}$ also involves the Fréchet
  derivative of $\hat{B}_\omega(\hat{A})$). Without filter intertwining, $\hat{P}_\omega \ne I_r$
  and $\hat{C} \hat{P}_\omega - C M_\omega \ne 0$ even at an exact fixed point with $E = I_n$.
- **Counterexample**: `Papers.arxiv_2101_04566.erratum_fl_tsia_fixedPoint_not_wilson`
  (`Papers/arxiv_2101_04566/Errata.lean`) constructs a Hurwitz-stable $2 \times 2$ standard
  realization ($E = I_2$, $A = \mathrm{diag}(-(\sqrt{3})^{-1}, -\sqrt{3})$) and minimal
  Hurwitz-stable $1 \times 1$ reduced realization ($\hat{E} = 1, \hat{A} = -1,
  \hat{B} = \hat{C} = \sqrt{144/35}$) on $[\omega_1, \omega_2] = [-1, 1]$. Here
  $B_\omega = \mathrm{diag}(1/3, 1/6)$ and $\hat{B}_\omega = (1/4)$, `flTsiaStep sys red (-1) 1 =
  red` holds as an exact fixed point with invertible $M_\omega^\mathrm{H} N_\omega = -1$, yet the
  unique reduced frequency-limited controllability Gramian is $\hat{P}_\omega = \frac{36}{35} I_1
  \ne I_1$ and `IsHermitianWilsonStationary` fails for every $\hat{Q}_\omega$.
- **Amended theorems**: `Papers.arxiv_2101_04566.flTsia_intertwining_of_invariant`,
  `Papers.arxiv_2101_04566.flTsia_fixedPoint_isWilsonStationary`,
  `Papers.arxiv_2101_04566.flTsiaStep_fixedPoint_isWilsonStationary_of_E_eq_one`
  (`Papers/arxiv_2101_04566/TSIA.lean`), and the infinite-horizon filter limits
  `Papers.arxiv_2101_04566.tendsto_freqLimitedFilterLeft_atTop` and
  `Papers.arxiv_2101_04566.tendsto_freqLimitedFilterRight_atTop`
  (`Papers/arxiv_2101_04566/PlancherelGramians.lean`).

## Source & Attribution

- **Title**: *Frequency Limited $\mathcal{H}_2$ Optimal Model Reduction of Large-Scale Sparse Dynamical Systems*
- **Author(s)**: Xin Du, M. Monir Uddin, A. Mostakim Fony, Md. Tanzim Hossain, Mohammaed Sahadat-Hossain
- **Copyright**: Copyright © 2021 Xin Du, M. Monir Uddin, A. Mostakim Fony, Md. Tanzim Hossain, Mohammaed Sahadat-Hossain (retained under the Creative Commons license below)
- **Source**: https://arxiv.org/abs/2101.04566 (`arXiv:2101.04566v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original source paper is provided under CC BY 4.0 without warranties of any kind (see Section 5 of the [CC BY 4.0 legal code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2101_04566.lean`, `Papers/arxiv_2101_04566/*.lean`, and `Papers/arxiv_2101_04566/README.md`) is an AI-generated adaptation that translates and formalizes the mathematical definitions, identities, optimality conditions, and algorithmic correctness theorems of Sections 2–5 of `arXiv:2101.04566v1` in Lean 4, with documented repairs for eight typographical, sign, scaling, and filter-intertwining discrepancies in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory formalizes Sections 2–5 of `arXiv:2101.04566v1` in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), isolated inside `namespace Papers.arxiv_2101_04566`:

- **Section 2 (Generalized LTI realizations, Plancherel Gramian duality, Wilson stationarity, and TSIA)**:
  - Generalized and standard state-space realizations (`DescriptorRealization`, `DescriptorRealization.std`), time-domain differential trajectories (`DescriptorRealization.IsTrajectoryOn`), and transfer functions $G(s) = C(s E - A)^{-1} B + D$ via `Matrix.pencilTransfer`.
  - Infinite-horizon time-domain and frequency-domain controllability and observability Gramians (`genCtrlGramian`, `genObsGramian`, `infiniteFreqCtrlGramian`, `infiniteFreqObsGramian`), Plancherel time-frequency Gramian coincidence (`genCtrlGramian_toComplex_eq_infiniteFreqCtrlGramian`, `genObsGramian_toComplex_eq_infiniteFreqObsGramian`), unique Hurwitz Lyapunov solvability (`existsUnique_genCtrlLyap`, `existsUnique_genObsLyap`, `existsUnique_infiniteFreqCtrlLyap`, `existsUnique_infiniteFreqObsLyap`), and $\mathcal{H}_2$-norm trace formulas (`h2Norm`, `h2NormSq_sub_transfer_eq_trace`, `h2Norm_sub_transfer_eq_sqrt_trace`, `h2NormSq_real_sub_transfer_eq_trace`, `h2Norm_real_sub_transfer_eq_sqrt_trace`).
  - Error realization (`DescriptorRealization.errorRealization`), transfer-function difference (`DescriptorRealization.transfer_errorRealization`), 6-equation block decomposition of the error controllability and observability Lyapunov equations (`errorRealization_ctrlLyap_iff`, `errorRealization_obsLyap_iff`), and squared $\mathcal{H}_2$-error trace expansions (`trace_errorRealization_ctrl`, `trace_errorRealization_obs`).
  - Frobenius gradients (`wilsonGradA`, `wilsonGradB`, `wilsonGradC`), pathwise real directional derivatives (`h2ErrorSq_directional_variation`, `hasDerivAt_h2ErrorSq`), Wilson first-order stationarity (`IsWilsonStationary`, `IsHermitianWilsonStationary`), oblique $E$-biorthogonality (`wilson_biorthogonal`, `wilsonHerm_biorthogonal`), idempotence (`wilson_obliqueProj_idem`, `wilsonHerm_obliqueProj_idem`), recovery of $\hat{A}, \hat{B}, \hat{C}$ (`wilson_Ahat_eq`, `wilson_Ahat_eq_dual`, `wilsonHerm_Ahat_eq`, `wilsonHerm_Ahat_eq_dual`, `wilson_Bhat_eq`, `wilson_Chat_eq`), Petrov–Galerkin basis-change transfer invariance (`petrovGalerkinRealization_transfer_basis_inv`), TSIA iterations (`tsiaStep`, `tsiaIter`), and fixed-point Wilson stationarity (`tsia_fixedPoint_isWilsonStationary`, `tsiaStep_fixedPoint_isWilsonStationary_of_E_eq_one`).
- **Section 3 (Frequency-limited Gramians, complex-logarithm filters, principal-value limits, and FL-TSIA)**:
  - Frequency-limited controllability and observability Gramians on $[\omega_1, \omega_2]$ (`freqLimitedCtrlGramian`, `freqLimitedObsGramian`), left and right frequency-limited filter integrals (`freqLimitedFilterLeft`, `freqLimitedFilterRight`), closed-form spectral principal-logarithm and arctangent-logarithm evaluations (`integral_inv_imag_sub_eq_log`, `freqLimitedFilterLeft_eq_log_of_biorthogonal`, `freqLimitedFilterRight_eq_log_of_biorthogonal`, `integral_inv_imag_sub_eq_arctan_sub_log`), and symmetric principal-value convergence $B_{[-R,R]}, C_{[-R,R]} \to \frac{1}{2} I_n$ on general Hurwitz pencils (`tendsto_freqLimitedFilterLeft_atTop`, `tendsto_freqLimitedFilterRight_atTop`).
  - Frequency-limited $\mathcal{H}_{2,\omega}$-norm (`freqLimitedH2Norm`, `freqLimitedH2NormSq`), Parseval trace identities (`freqLimitedH2NormSq_pencilTransfer_eq_trace`, `freqLimitedH2NormSq_sub_transfer_eq_trace`, `freqLimitedH2Norm_sub_transfer_eq_sqrt_trace`), and Hermitian block trace expansions (`trace_errorRealization_herm_ctrl`, `trace_errorRealization_herm_obs`).
  - Unique solvability of algebraic frequency-limited Lyapunov equations (`freqLimitedCtrlGramian_lyap`, `freqLimitedObsGramian_lyap`, `existsUnique_freqLimitedCtrlLyap`, `existsUnique_freqLimitedObsLyap`), 6-equation block decomposition of the frequency-limited error Lyapunov equations (`errorRealization_freqLimited_ctrlLyap_iff`, `errorRealization_freqLimited_obsLyap_iff`), and frequency-limited TSIA iterations and filter-intertwined fixed-point stationarity (`flTsiaStep`, `flTsiaIter`, `flTsia_intertwining_of_invariant`, `flTsia_fixedPoint_isWilsonStationary`, `flTsiaStep_fixedPoint_isWilsonStationary_of_E_eq_one`).
- **Section 4 (Schur-reduced semi-generalized Sylvester equations — Algorithm 3)**:
  - Paper-independent Schur-reduced column back-substitution solver and complex/real unique solvability in `PaperLib/NumericalAnalysis/LinearAlgebra/SemiGeneralizedSylvester.lean` (`Matrix.semiGenSylvesterTriSolve`, `Matrix.semiGenSylvesterSchurSolve`, `Matrix.existsUnique_semiGenSylvester_complex`, `Matrix.existsUnique_semiGenSylvester_real`).
  - Specializations to infinite-horizon and frequency-limited controllability and observability Sylvester equations (`ctrlSylvester_schur_solve`, `obsSylvester_schur_solve`, `freqLimitedCtrlSylvester_schur_solve`, `freqLimitedObsSylvester_schur_solve`).
- **Section 5 (Structured index-1 descriptor systems — Algorithm 4)**:
  - Structured index-1 DAE realizations (`Index1Realization`), block descriptor realization (`toFullRealization`), Schur-complement generalized ODE realization (`toGenRealization`), and exact time-domain trajectory equivalence (`toFullRealization_isTrajectoryOn_iff`, `isTrajectoryOn_iff_toGenRealization`).
  - Finite-eigenvalue coincidence (`det_pencil_eq`, `isUnit_pencil_iff`), exact transfer-function equivalence (`transfer_eq_toGenRealization`), and sparse structured reduced-order assembly proved equal to projecting the Schur-eliminated system (`reducedRealization_eq_projected`).
  - Sparse saddle-point column solvers (`index1SylvesterTriSolve`, `index1SylvesterSchurSolve`, `index1FreqLimitedCtrlSchurSolve`, `index1FreqLimitedObsSchurSolve`) implementing Algorithm 4 without forming $A = J_1 - J_2 J_4^{-1} J_3$, proved identically equal to the dense Schur-complement solvers with full correctness and uniqueness.
- **Scope boundary (Section 6)**: Section 6 reports empirical Python benchmark runs on the ISS, CBM, TCO, and Brazilian Power System models (tables and sigma plots), which are numerical experiments rather than mathematical theorems and are not formalized.

## Module Map

| Paper section | Module | Key declarations (`namespace Papers.arxiv_2101_04566` unless noted) |
|:--- |:--- |:--- |
| Sections 2, 3, 5 (carriers) | `Papers/arxiv_2101_04566/Defs.lean` | `DescriptorRealization`, `DescriptorRealization.IsTrajectoryOn`, `DescriptorRealization.transfer`, `DescriptorRealization.errorRealization`, `Index1Realization`, `Index1Realization.IsTrajectoryOn`, `freqLimitedFilterLeft`, `freqLimitedFilterRight` |
| Section 2 | `Papers/arxiv_2101_04566/InfiniteHorizon.lean` | `genCtrlGramian`, `genObsGramian`, `existsUnique_genCtrlLyap`, `existsUnique_genObsLyap`, `h2Norm`, `h2NormSq_sub_transfer_eq_trace`, `errorRealization_ctrlLyap_iff`, `errorRealization_obsLyap_iff`, `trace_errorRealization_ctrl`, `trace_errorRealization_obs` |
| Section 3 | `Papers/arxiv_2101_04566/FrequencyLimited.lean` | `freqLimitedFilterLeft_eq_log_of_biorthogonal`, `freqLimitedFilterRight_eq_log_of_biorthogonal`, `freqLimitedCtrlGramian`, `freqLimitedObsGramian`, `freqLimitedH2Norm`, `freqLimitedH2NormSq_sub_transfer_eq_trace`, `freqLimitedCtrlGramian_lyap`, `freqLimitedObsGramian_lyap`, `errorRealization_freqLimited_ctrlLyap_iff`, `errorRealization_freqLimited_obsLyap_iff` |
| Sections 2–3 | `Papers/arxiv_2101_04566/FilterLimits.lean` | `integral_inv_imag_sub_eq_arctan_sub_log`, `tendsto_pv_inv_imag_sub`, `tendsto_pv_pow_inv_imag_sub`, `tendsto_freqLimitedFilterLeft_of_isUpperTriangular` |
| Sections 2–3 | `Papers/arxiv_2101_04566/PlancherelGramians.lean` | `tendsto_freqLimitedFilterLeft_atTop`, `tendsto_freqLimitedFilterRight_atTop`, `infiniteFreqCtrlGramian_lyap`, `infiniteFreqObsGramian_lyap`, `existsUnique_freqLimitedCtrlLyap`, `existsUnique_freqLimitedObsLyap`, `genCtrlGramian_toComplex_eq_infiniteFreqCtrlGramian`, `genObsGramian_toComplex_eq_infiniteFreqObsGramian`, `h2Norm_real_sub_transfer_eq_sqrt_trace`, `trace_errorRealization_herm_ctrl`, `trace_errorRealization_herm_obs` |
| Section 2 | `Papers/arxiv_2101_04566/WilsonConditions.lean` | `wilsonGradA`, `wilsonGradB`, `wilsonGradC`, `hasDerivAt_h2ErrorSq`, `IsWilsonStationary`, `IsHermitianWilsonStationary`, `wilson_biorthogonal`, `wilson_obliqueProj_idem`, `wilson_Ahat_eq`, `wilson_Ahat_eq_dual`, `wilsonHerm_Ahat_eq`, `wilsonHerm_Ahat_eq_dual` |
| Sections 2–3 | `Papers/arxiv_2101_04566/TSIA.lean` | `petrovGalerkinRealization`, `petrovGalerkinRealization_transfer_basis_inv`, `tsiaStep`, `tsiaIter`, `tsia_fixedPoint_isWilsonStationary`, `flTsiaStep`, `flTsiaIter`, `flTsia_fixedPoint_isWilsonStationary`, `flTsiaStep_fixedPoint_isWilsonStationary_of_E_eq_one` |
| Section 4 (reusable) | `PaperLib/NumericalAnalysis/LinearAlgebra/SemiGeneralizedSylvester.lean` | `Matrix.semiGenSylvesterTriSolve`, `Matrix.semiGenSylvesterSchurSolve`, `Matrix.existsUnique_semiGenSylvester_complex`, `Matrix.existsUnique_semiGenSylvester_real`, `Matrix.index1SaddleMatrix`, `Matrix.inv_index1SaddleMatrix_mulVec_inl` |
| Section 5 | `Papers/arxiv_2101_04566/Index1Equivalence.lean` | `Index1Realization.isTrajectoryOn_iff_toGenRealization`, `Index1Realization.det_pencil_eq`, `Index1Realization.transfer_eq_toGenRealization`, `Index1Realization.reducedRealization_eq_projected` |
| Sections 4–5 | `Papers/arxiv_2101_04566/SylvesterSolvers.lean` | `ctrlSylvester_schur_solve`, `obsSylvester_schur_solve`, `freqLimitedCtrlSylvester_schur_solve`, `freqLimitedObsSylvester_schur_solve`, `index1SylvesterSchurSolve`, `index1SylvesterSchurSolve_eq_dense`, `index1FreqLimitedCtrlSchurSolve_spec`, `index1FreqLimitedObsSchurSolve_spec` |
| Formalization notes & Witnesses | `Papers/arxiv_2101_04566/Errata.lean` | `erratum_trace_cross_sign`, `erratum_wilson_E_inv_mismatch`, `erratum_gramian_integrand_missing_inv`, `erratum_fl_obs_lyap_transpose`, `erratum_index1_J2_missing_E1_inv`, `erratum_schur_transpose_mismatch`, `erratum_fl_filter_log_sign_and_order`, `erratum_fl_tsia_fixedPoint_not_wilson`, `joint_index1_flmor_witness` |
| Export | `Papers/arxiv_2101_04566.lean` | Re-exports all paper modules |
