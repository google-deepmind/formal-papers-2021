# Tight Constraints on Probabilistic Convertibility of Quantum States (`arXiv:2112.11321v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bartosz Regula, *"Tight constraints on probabilistic convertibility of
quantum states"*, `arXiv:2112.11321v4` (*Quantum* 6, 817 (2022)), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record three minor boundary-regime statement discrepancies identified while
formalizing Bartosz Regula, *"Tight constraints on probabilistic convertibility of quantum states"*,
`arXiv:2112.11321v4` (*Quantum* 6, 817 (2022), DOI: https://doi.org/10.22331/q-2022-09-22-817).
Each item cites the exact location in `probabilistic_long_quantum.tex`
(`arXiv:2112.11321v4`), explains the mathematical boundary condition, points to a compiling
counterexample on genuine density matrices and resource sets in
`Papers/arxiv_2112_11321/ErrataWitnesses.lean`, and states the sharp amended hypothesis proved in
the formalization.

---

### 1. Finite-Robustness Hypothesis on Golden Target States in Corollaries 13 & 14 and Theorem 20

- **Source location (`arXiv:2112.11321v4`)**:
  - Corollary 13 (`probabilistic_long_quantum.tex`, lines 1285–1295, proof at lines 1300–1302);
  - Corollary 14 (unlabelled corollary, `probabilistic_long_quantum.tex`, lines 1306–1316, converse
    direction at lines 1311–1316);
  - Theorem 20 (`probabilistic_long_quantum.tex`, golden-state equality clauses (i)–(ii) at lines
    1582–1588).
- **Description**:
  In Corollaries 13–14 and the golden-state equality clauses of Theorem 20, a maximally resourceful
  ("golden") pure state $\phi_\star$ is defined as a pure state maximizing the generalised robustness
  $R_{\mathcal{F}}$ among all states of the same dimension, and the proofs invoke
  $R_{\mathcal{F}}(\phi_\star) = F_{\mathcal{F}}(\phi_\star)^{-1}$ (citing Regula, *J. Phys. A* 53,
  365303 (2020), Theorem 4). As noted in Section 2.3 (line 525), $R_{\mathcal{F}}$ is finite on all
  states if and only if $\mathcal{F}$ contains a full-rank state. When $\mathcal{F}$ contains no
  full-rank state, a pure state $\phi_\star$ whose support is not contained in the support of any
  free state has $R_{\mathcal{F}}(\phi_\star) = \infty$ (hence maximizes $R_{\mathcal{F}}$), whereas
  $F_{\mathcal{F}}(\phi_\star)^{-1}$ can be finite (or $\infty$ while $0 \cdot \infty$ conventions
  differ), causing $R_{\mathcal{F}}(\phi_\star) = F_{\mathcal{F}}(\phi_\star)^{-1}$ and the stated
  equalities to fail:
  1. For Corollary 13, on a qutrit (`Fin 3`) with the affine resource set
     $\mathcal{F} = \{\mathrm{diag}(p, 1-p, 0) : p \in [0, 1]\}$, the pure state
     $\phi_\star = |2\rangle\langle 2|$ has $R_{\mathcal{F}}(\phi_\star) = \infty$ (maximizing
     $R_{\mathcal{F}}$) and $F_{\mathcal{F}}(\phi_\star) = 0$. Taking the input pure state
     $\rho = |+\rangle_{01}\langle +|_{01}$ gives $\Omega_{\mathcal{F}}(\rho) = \infty$, so the
     right-hand side of the displayed equation in Corollary 13 (`probabilistic_long_quantum.tex`,
     line 1292) evaluates to $0$ (under the theorem's $0 \cdot \infty = \infty$ convention from
     Theorem 9), while $R_{\mathcal{F}}(\rho) \le 2 < \infty$ forces every free operation
     $\mathcal{E} \in \mathcal{O}$ to map $\rho$ into $\mathrm{span}\{0, 1\}$, yielding
     $1 - F(\mathcal{E}(\rho)/\mathrm{Tr}\,\mathcal{E}(\rho), \phi_\star) = 1 \ne 0$.
  2. For Theorem 20, on a qubit (`Fin 2`) with the affine singleton free set
     $\mathcal{F} = \{|0\rangle\langle 0|\}$, input $\rho = |0\rangle\langle 0|$, and target
     $\phi_\star = |+\rangle\langle +|$, one has
     $R_{\mathcal{F}}(\phi_\star) = R_{\mathcal{F}}^{\mathcal{F}}(\phi_\star) = \infty$ and
     $V_{\mathcal{F}}(\phi_\star) = V_{\mathrm{aff}(\mathcal{F})}(\phi_\star) = 1/2$, so both
     conditions (i) and (ii) hold, yet at $p = 1$ one has
     $1 - E(\rho \to \phi_\star, 1) = \Theta_1(\rho \mid 2) = 1/2$ while
     $\Theta_1(\rho \mid \infty) = \Theta_1^{\mathrm{aff}}(\rho \mid \infty) = 0$.
- **Compiling counterexamples**:
  - `Papers.arxiv_2112_11321.counterexample_cor_prob_error_tight_infinite_robustness`
    (`Papers/arxiv_2112_11321/ErrataWitnesses.lean`)
  - `Papers.arxiv_2112_11321.counterexample_thm_prob_ve_bounds_golden_infinite_robustness`
    (`Papers/arxiv_2112_11321/ErrataWitnesses.lean`)
- **Formalization**:
  Include the explicit finiteness hypothesis `robustness F_out φ < ⊤` (together with `φ ∉ F_out` in
  Corollaries 13–14, matching "resourceful pure state") in
  `Papers.arxiv_2112_11321.robustness_eq_inv_stateOverlap_of_isMax`,
  `Papers.arxiv_2112_11321.infDistillError_eq_of_isMax`,
  `Papers.arxiv_2112_11321.exists_probDistill_of_inv_stateOverlap_le`,
  `Papers.arxiv_2112_11321.distill_tradeoff_eq_of_isMax_stdRobustness`, and
  `Papers.arxiv_2112_11321.distill_tradeoff_eq_of_isMax_affineOverlap`.

---

### 2. Noise-Threshold Upper Bound $\varepsilon \le 1 - \lambda^{-1}$ in Corollary 15

- **Source location (`arXiv:2112.11321v4`)**:
  Corollary 15 (`probabilistic_long_quantum.tex`, lines 1331–1339, proof at lines 1341–1353).
- **Description**:
  Corollary 15 fixes $\varepsilon \in (0, 1)$ and defines the isotropic-like state
  $$\rho_\varepsilon = (1 - \varepsilon)\phi + \varepsilon \frac{\lambda \sigma - \phi}{\lambda - 1}$$
  where $R_{\mathcal{F}}(\phi) = F_{\mathcal{F}}(\phi)^{-1} = \lambda$ and $\phi \le \lambda \sigma$
  with $\sigma \in \mathcal{F}$, claiming that no free probabilistic transformation
  $\rho_\varepsilon \xrightarrow{\mathcal{O}} \tau$ can achieve $F(\tau, \phi) \ge 1 - \varepsilon' > 1 - \varepsilon$.
  The proof imports the projective robustness bound
  $\Omega_{\mathcal{F}}(\rho_\varepsilon) \le \frac{1 - \varepsilon}{\varepsilon}(\lambda - 1)$ from
  the proof of Theorem 12 (`probabilistic_long_quantum.tex`, lines 1234–1246), where that bound was
  derived under the small-error assumption $1 - \varepsilon \ge \frac{\varepsilon}{\lambda - 1}$,
  i.e., $\varepsilon \le \frac{\lambda - 1}{\lambda} = 1 - \lambda^{-1} = 1 - F_{\mathcal{F}}(\phi)$.
  When $\varepsilon \in (1 - \lambda^{-1}, 1)$, the isotropic state $\rho_\varepsilon$ has fidelity
  $F(\rho_\varepsilon, \phi) = 1 - \varepsilon < \lambda^{-1} = \langle \phi, \sigma \rangle = F(\sigma, \phi)$,
  so the deterministic constant channel $\mathcal{E}(X) = (\mathrm{Tr}\,X)\,\sigma \in \mathcal{O}$
  maps $\rho_\varepsilon$ directly to the free state $\tau = \sigma \in \mathcal{F}$ with strictly
  larger fidelity $1 - \varepsilon' = \lambda^{-1} > 1 - \varepsilon$. For instance, in single-qubit
  coherence ($\mathcal{F} = \mathrm{coherenceFreeStates}(\mathrm{Fin}\,2)$) with
  $\phi = |+\rangle\langle +|$, $\sigma = I/2 \in \mathcal{F}$, and $\lambda = 2$, choosing
  $\varepsilon = 3/4 \in (1/2, 1)$ gives $F(\rho_{3/4}, \phi) = 1/4$, while preparing $\sigma = I/2$
  achieves $F(\sigma, \phi) = 1/2 = 1 - 1/2 > 1/4$.
- **Compiling counterexample**:
  `Papers.arxiv_2112_11321.counterexample_cor_isotropic_nogo_large_error`
  (`Papers/arxiv_2112_11321/ErrataWitnesses.lean`).
- **Formalization**:
  Restrict the noise parameter to the non-trivial distillation regime
  `0 < ε` and `ε ≤ 1 - lam⁻¹` (where `F(ρ_ε, φ) = 1 - ε ≥ F(σ, φ)`) in
  `Papers.arxiv_2112_11321.isotropicState_not_probConvertsTo_higher_fidelity`.

---

### 3. Inequality Relaxation $\langle W, \rho \rangle \ge (1 - \varepsilon)\langle Z, \rho \rangle$ in $\Xi_\varepsilon^{\mathrm{aff}}$ (Theorem 20 & Proposition 21)

- **Source location (`arXiv:2112.11321v4`)**:
  Definition of $\Xi_\varepsilon^{\mathrm{aff}}(\rho \mid t)$ (`probabilistic_long_quantum.tex`,
  lines 1546–1549), Theorem 20 (`probabilistic_long_quantum.tex`, line 1573), and Proposition 21
  (the first unlabelled proposition in Section 5.2, `probabilistic_long_quantum.tex`, lines
  1614–1622, proof at lines 1623–1637).
- **Description**:
  Lines 1546–1549 define both $\Xi_\varepsilon(\rho \mid t)$ and
  $\Xi_\varepsilon^{\mathrm{aff}}(\rho \mid t)$ with the equality constraint
  $\langle W, \rho \rangle = (1 - \varepsilon)\langle Z, \rho \rangle$, while $\Xi_\varepsilon^{\mathrm{aff}}$
  imposes the affine equality constraint $\langle W, \sigma \rangle = \frac{1}{t}\langle Z, \sigma \rangle$
  for all $\sigma \in \mathcal{F}$. In the proof of the upper bound (lines 1624–1626), the author
  notes for $\Xi_\varepsilon$ that $\langle W, \rho \rangle \ge (1 - \varepsilon)\langle Z, \rho \rangle$
  gives the same optimum because $W$ can be scaled down when strict inequality holds. For
  $\Xi_\varepsilon^{\mathrm{aff}}$, however, scaling $W$ down breaks the affine equality
  constraint $\langle W, \sigma \rangle = \frac{1}{t}\langle Z, \sigma \rangle$ on $\mathcal{F}$.
  Specifically, whenever $\rho \in \mathcal{F}$ and $1 - \varepsilon < \frac{1}{t}$, any pair $(W, Z)$
  satisfying both $\langle W, \rho \rangle = (1 - \varepsilon)\langle Z, \rho \rangle$ and
  $\langle W, \rho \rangle = \frac{1}{t}\langle Z, \rho \rangle$ must have $\langle Z, \rho \rangle = 0$,
  forcing $\Xi_\varepsilon^{\mathrm{aff}}(\rho \mid t) = 0$. In single-qubit coherence with
  $\rho = I/2 \in \mathcal{F}$, $\phi = |+\rangle\langle +|$ ($V_{\mathrm{aff}(\mathcal{F})}(\phi)^{-1} = 2$),
  and $\varepsilon = 3/4$, the identity channel $\mathcal{E} = \mathrm{id} \in \mathcal{O}$ achieves
  $F(\rho, \phi) = 1/2 \ge 1 - 3/4$ with probability $1$, so $P(\rho \to \phi, 3/4) = 1$, whereas
  the equality-constrained program gives $\Xi_{3/4}^{\mathrm{aff,eq}}(\rho \mid 2) = 0 < 1$.
- **Compiling counterexample**:
  `Papers.arxiv_2112_11321.counterexample_approxProbProgramAff_eq_constraint`
  (`Papers/arxiv_2112_11321/ErrataWitnesses.lean`), evaluated on the literal equality-constrained
  program `Papers.arxiv_2112_11321.approxProbProgramAffEq`.
- **Formalization**:
  Formulate `Papers.arxiv_2112_11321.approxProbProgramAff` with the inequality constraint
  `(1 - ε) * Matrix.hermTraceInner Z ρ ≤ Matrix.hermTraceInner W ρ` (which reduces to exact equality
  at $\varepsilon = 0$ since $W \le Z$, preserves the measure-and-prepare lower bound
  `approxProbProgramAff_le_maxDistillProb`, makes the adjoint witness $(W, Z) = (\mathcal{E}^\dagger(\phi), \mathcal{E}^\dagger(\mathbb{1}))$
  directly feasible in `maxDistillProb_le_approxProbProgramAff`, and restores exact golden-state
  equality in `distill_tradeoff_eq_of_isMax_affineOverlap`).

## Source & Attribution

- **Title**: *Tight constraints on probabilistic convertibility of quantum states*
- **Author(s)**: Bartosz Regula
- **Copyright**: Copyright © 2021 Bartosz Regula (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.11321 (`arXiv:2112.11321v4`); DOI: https://doi.org/10.22331/q-2022-09-22-817; *Quantum* 6, 817 (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

Every numbered theorem, proposition, lemma, and corollary in the compiled source of
`arXiv:2112.11321v4` (Sections 2–5 and Appendix A), together with the computability SDP
instantiations, external prerequisites cited in proofs (Douglas's range-inclusion lemma, Haapasalo's
eigenvalue identity, Slater conic strong duality, and Regula's golden-state identity
$R_{\mathcal{F}}(\phi_\star) = F_{\mathcal{F}}(\phi_\star)^{-1}$), and remarks containing concrete
mathematical claims, is formalized in `namespace Papers.arxiv_2112_11321` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero imported megatheorems and zero open
conjectures.

Quantum states, channels, cones, and semidefinite programs are represented directly on canonical
shared carriers: `Matrix m m ℂ`, `Matrix.IsDensityMatrix`, `Matrix.PosSemidef`, `Matrix.PosDef`,
`Matrix.HermFrobenius`, `Matrix.hermTraceInner`, `ProperCone.hermPsdCone`,
`Matrix m m ℂ →CP Matrix n n ℂ`, and `Matrix.kronecker`. Three minor boundary-regime statement
discrepancies in `arXiv:2112.11321v4` are documented with compiling counterexamples and sharp
repairs in `## Formalization Notes` and `Papers/arxiv_2112_11321/ErrataWitnesses.lean`.

## Section-to-Module Mapping

| Paper Section (`arXiv:2112.11321v4`) | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| §2.1, §3.2, §4: Quantum states, fidelity, supports & resource sets | `Papers/arxiv_2112_11321/Operations.lean` | `pureState`, `IsPureState`, `uhlmannFidelity`, `uhlmannFidelity_le_one`, `suppProj`, Douglas's lemma (`exists_pos_smul_ge_iff_ker_le`), `IsResourceSet`, `IsConvexResourceSet`, `IsAffineResourceSet`, `isAffineResourceSet_iff_span` |
| §2.1–2.2: Free operations & probabilistic convertibility | `Papers/arxiv_2112_11321/Channels.lean` | `choiMatrix`, `hsAdjoint`, `measurePrepareCP`, `IsCPTNI`, `IsFreeOp`, `isCompact_choiMatrix_isFreeOp`, `ProbConvertsTo`, `probConvertsTo_iff_seq` |
| §2.3, §3: Resource monotones & projective robustness | `Papers/arxiv_2112_11321/Monotones.lean` | `freeCone`, `freeDualCone`, `rMax`, `rMaxFree`, `robustness`, `weight`, `stdRobustness`, `projRobustness`, `freeProjRobustness`, scaling, attainment & cone monotonicity |
| §3.1, §4.1, §5.1: SDP instantiations, overlaps & golden-state duality | `Papers/arxiv_2112_11321/RobustnessDuality.lean` | Coherence, imaginarity, singleton & PPT SDPs (`projRobustness_coherence_eq_sInf`, `projRobustness_ppt_eq_sInf`, `freeProjRobustness_ppt_eq_sInf`), `stateOverlap`, `affineOverlap`, `robustness_eq_sSup_dual`, `robustness_eq_inv_stateOverlap_of_isMax` |
| §3.1: Properties of $\Omega_{\mathcal{F}}$ and $\Omega_{\mathcal{F}}^{\mathcal{F}}$ | `Papers/arxiv_2112_11321/ProjectiveProperties.lean` | Theorem 1 (i, iv–viii), Lemma 2 (`iSup_rMax_eq_inv_minEigenvalue`), Corollary 3 (iii–vi), Kronecker & tensor-power sub-multiplicativity, faithfulness, quasiconvexity, sequential lower semicontinuity |
| §3.1, §3.3: Conic & affine dual formulations | `Papers/arxiv_2112_11321/ProjectiveDuality.lean` | Theorem 1 (iii) (`projRobustness_eq_sSup_dual`, `projRobustness_eq_sSup_ratio`), Corollary 3 (ii) (`freeProjRobustness_eq_sSup_dual`, `freeProjRobustness_eq_sSup_ratio`), `inv_projRobustness_eq_sInf_dual`, Lemma 6 (`projRobustness_eq_sSup_affine_dual`, `inv_projRobustness_eq_sInf_affine_dual`) |
| §3.2–3.3: Necessary & sufficient convertibility conditions | `Papers/arxiv_2112_11321/Convertibility.lean` | Theorem 4 (`projRobustness_and_freeProjRobustness_mono_probConvertsTo`), Theorem 5 (`probConvertsTo_of_affine`, `probConvertsTo_iff_projRobustness_le_of_affine`), Theorem 7 (`probConvertsTo_of_convex`), Lemma 8 (`exists_exact_of_affine_of_achiev_omega`, `exists_exact_of_convex_of_achiev_omega`), infinite-robustness interconvertibility |
| §4.1–4.3: Probabilistic resource distillation & overheads | `Papers/arxiv_2112_11321/Distillation.lean` | Theorem 9 (`probDistill_error_lower_bound`), Corollary 10 (`distill_overhead_pow_bound`, `distill_overhead_log_bound`), Lemma 11 (`probDistill_eigenvalue_bound`) & `fang_liu_counterexample`, Theorem 12 (`exists_probDistill_of_convex`, `exists_probDistill_of_affine`), Corollary 13 (`infDistillError_eq_of_isMax`), Corollary 14 (`inv_stateOverlap_le_of_probDistill`, `exists_probDistill_of_inv_stateOverlap_le`), Corollary 15 (`isotropicState_not_probConvertsTo_higher_fidelity`) |
| §5.1: General bounds on achievable probability | `Papers/arxiv_2112_11321/TradeoffProb.lean` | `maxProb`, `probProgram`, `probProgramAff`, Eq. (105) (`min_one_div_le_maxProb`), Proposition 18 (`maxProb_le_probProgram`, `maxProb_le_probProgramAff`), Proposition 19 (`probProgram_le_maxProb`, `probProgramAff_le_maxProb`), Theorems 16 & 17 (`maxProb_bounds`, `maxProb_bounds_aff`) |
| §5.2: Probability-error trade-offs in distillation | `Papers/arxiv_2112_11321/TradeoffDistill.lean` | `maxDistillProb`, `minDistillError`, `approxProbProgram`, `approxProbProgramAff`, `fidelityProgram`, `fidelityProgramAff`, Propositions 21 & 22, Theorem 20 (`distill_tradeoff_bounds`, `distill_tradeoff_eq_of_isMax_stdRobustness`, `distill_tradeoff_eq_of_isMax_affineOverlap`) |
| Appendix A: Channel discrimination & exclusion | `Papers/arxiv_2112_11321/ChannelDiscrimination.lean` | `IsCPTP`, `IsPOVM`, `IsChannelEnsemble`, `channelDiscProb`, Theorem 23 (`channelDiscAdvantage_le_projRobustness`, `sSup_channelDiscAdvantage_eq_projRobustness`, `sSup_channelDiscAdvantage_fin_eq_projRobustness`) |
| Boundary counterexamples & domain witnesses | `Papers/arxiv_2112_11321/ErrataWitnesses.lean` | Compiling counterexamples for `## Formalization Notes` items 1–3 and intended-domain non-vacuity theorems on coherence and bipartite PPT entanglement |
