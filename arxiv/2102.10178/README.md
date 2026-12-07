# Dynamical Approach to the TAP Equations for the Sherrington–Kirkpatrick Model (`arXiv:2102.10178`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the high-temperature correlation decay, hierarchical and classical
Thouless–Anderson–Palmer (TAP) equations, overlap concentration, and off-diagonal two-point second
moment asymptotics for the Sherrington–Kirkpatrick (SK) spin-glass model from `arXiv:2102.10178`.

## Source & Attribution

- **Title**: *Dynamical Approach to the TAP Equations for the Sherrington–Kirkpatrick Model*
- **Author(s)**: Arka Adhikari, Christian Brennecke, Per von Soosten, Horng-Tzer Yau
- **Copyright**: Copyright © 2021 Arka Adhikari, Christian Brennecke, Per von Soosten, Horng-Tzer Yau (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.10178 (`arXiv:2102.10178v1`, dated February 19, 2021); DOI: https://doi.org/10.1007/s10955-021-02773-7; Journal of Statistical Physics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: Every numbered theorem, proposition, corollary, and lemma proved in
  `arXiv:2102.10178v1` for the $2$-spin Sherrington–Kirkpatrick model (`\eqref{eq:HN}`) at
  $0 \le t < \log 2$ is formalized inside `namespace Papers.arxiv_2102_10178`, both on the
  canonical product Gaussian space `skStdMeasure N` and in law-invariant form (`_of_hasLaw`) on any
  probability space `(Ω, P)` carrying symmetric zero-diagonal couplings whose upper-triangular
  entries are independent $\mathcal{N}(0, t/N)$ random variables (`ProbabilityTheory.HasLaw`), with a
  non-degenerate joint-hypothesis witness (`exists_nontrivial_skMatrix_hasLaw`).
  Row-wise Brownian interpolation at speed $1/N$ is formalized via Gaussian row-scale interpolation
  (`skRowScaledMatrix`) and Stein/Gaussian integration by parts (`integral_skRowScaledMatrix_hasDerivAt`),
  which induces the identical one-time marginal laws and $L^p$ differential evolution.
- **Statement repairs**: Two source statements (`` in Section 4 and
  `` in Section 1) omit the off-diagonal condition $i \neq j$ present in
  Theorem 1.1 (``) and Corollary 1.4 (``). Both are formalized with
  `i ≠ j`, accompanied by compiling counterexamples at $i = j$, $t = 0$, $h = 0$ in
  `Papers/arxiv_2102_10178/Errata.lean` (see `## Formalization Notes` below). In Proposition
  1.2 (``) and `\eqref{eq:concentrationLp}`, positivity $0 < N$ guards
  division by $N$ in the empirical overlap $q_N = N^{-1} \sum_{k=1}^N m_k^2$.
- **Informal commentary outside formal theorem scope**: Heuristic discussions and unproved remarks
  in the paper—namely Remark 1.5 (``, deformed-GOE resolvent heuristics),
  the introductory discussion of mixed $p$-spin extensions (``, `main.tex`
  lines 265–299, where the authors state that the paper focuses exclusively on the $2$-spin model
  `\eqref{eq:HN}`), and the remarks following Lemma 3.1 on numerical Gronwall constant optimization
  ($\approx 0.83$) and small-$t_p$ higher-$L^p$ variants—are not formalized as theorems.

## Main Results & Source Correspondence

All declarations below reside in `namespace Papers.arxiv_2102_10178`:

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| SK Hamiltonian `\eqref{eq:HN}`, reduced Hamiltonian $H_N^{[A, B]}$, Gibbs expectation $\langle \cdot \rangle^{[A, B]}$, $m_i^{[A]}$, $m_{ij}^{[A]}$, $m_{ijk}^{[A]}$, $\delta_i$, $\varepsilon_i$, $q_N$, $q_N^{(B)}$, bridge to `ProbabilityTheory.isingExpect` | `skReducedHam`, `skExpect`, `skMag`, `skTwoPt`, `skThreePt`, `skDelta`, `skEps`, `skOverlapMean`, `skOverlapMeanOff`, `skExpect_empty_eq_isingExpect` | `Model.lean` |
| Two-replica overlap $R_{1,2}(\sigma^1, \sigma^2)$ and identity $q_N = \langle R_{1,2} \rangle$ (lines 159, 197) | `skReplicaOverlap`, `skOverlapMean_eq_replica_expect` | `TAPMag.lean` |
| Fixed-point equation $q = \mathbb{E}\tanh^2(h + \sqrt{t q}\, Z)$ and Almeida–Thouless denominator $1 - t\,\mathbb{E}\,\mathrm{sech}^4(h + \sqrt{t q}\, Z) > 0$ (`\eqref{eq:ATline}`) | `skTapOverlapFn`, `existsUnique_skTapOverlapFn_fixedPoint`, `skTapOverlap`, `skTapOverlap_spec`, `skSech4Mean`, `one_sub_mul_skSech4Mean_pos` | `OverlapFixedPoint.lean` |
| Conditional spin identities `\eqref{eq:condid}` and `\eqref{eq:condid2}` (lines 342–351) | `skTwoPt_eq_var_mul_delta`, `skThreePt_eq_cond` | `ConditionalIdentities.lean` |
| **Lemma 3.1** (``) & Remark 2 (`\eqref{eq:L2bnddimjA}`): uniform $L^{2+\varepsilon}$ two-point correlation decay | `exists_eps_forall_skDelta_skMag_rpow_integral_uniform_le`, `exists_eps_forall_skTwoPt_rpow_integral_uniform_le`, `exists_eps_forall_skTwoPt_rpow_integral_le`, `exists_eps_forall_skTwoPt_rpow_integral_le_of_hasLaw` | `CorrelationDecayTwoPt.lean` |
| **Lemma 3.2** (``) & Remark 1: uniform $L^2$ three-point correlation decay | `exists_eps_forall_skDelta_skTwoPt_sq_integral_uniform_le`, `exists_eps_forall_skThreePt_sq_integral_uniform_le`, `exists_eps_forall_skThreePt_sq_integral_le`, `exists_eps_forall_skThreePt_sq_integral_le_of_hasLaw` | `CorrelationDecayThreePt.lean` |
| **Lemma 4.1** (``, `\eqref{eq:hTAP1}`): hierarchical magnetization TAP equation | `artanh_skMag_sub_cavity_sq_integral_le`, `skMag_sub_tanh_cavity_sq_integral_le`, `skMag_sub_tanh_cavity_sq_integral_le_of_hasLaw` | `HierarchicalMagTAP.lean` |
| **Lemma 4.2** (``, repaired with `i ≠ j`): linear-cavity hierarchical two-point TAP equation | `exists_eps_forall_skTwoPt_sub_linear_cavity_sq_integral_le`, `exists_eps_forall_skTwoPt_sub_linear_cavity_sq_integral_le_of_hasLaw` | `HierarchicalTwoPtTAP.lean` |
| **Theorem 1.1** (``, `\eqref{eq:hTAP1}`, `\eqref{eq:hTAP2}`): combined hierarchical TAP equations | `exists_eps_forall_skTwoPt_sub_tanh_cavity_sq_integral_le`, `sk_hierarchical_tap_equations`, `sk_hierarchical_tap_equations_of_hasLaw` | `HierarchicalTAP.lean` |
| **Proposition 1.2** (``, `\eqref{eq:concentration}`) & `\eqref{eq:concentrationLp}`: $L^2$ and $L^p$ overlap concentration | `skOverlapMean_sub_skTapOverlap_sq_integral_le`, `skOverlapMean_sub_fixedPt_sq_integral_le`, `skOverlapMean_sub_skTapOverlap_sq_integral_le_of_hasLaw`, `skOverlapMean_sub_skTapOverlap_rpow_integral_le`, `skOverlapMean_sub_fixedPt_rpow_integral_le`, `skOverlapMean_sub_skTapOverlap_rpow_integral_le_of_hasLaw` | `OverlapConcentration.lean` |
| **Proposition 1.3** (``, `\eqref{eq:2normmij}`, repaired with `i ≠ j`): off-diagonal two-point second moment asymptotic | `exists_eps_forall_skTwoPt_sq_integral_asymptotic`, `exists_eps_forall_skTwoPt_sq_integral_asymptotic_fixedPt`, `exists_eps_forall_skTwoPt_sq_integral_asymptotic_of_hasLaw`, `exists_eps_forall_skTwoPt_sq_integral_asymptotic_fixedPt_of_hasLaw` | `TwoPtSecondMoment.lean` |
| **Corollary 1.4** (``, `\eqref{eq:TAP1}`, `\eqref{eq:TAP2}`) & fixed-point overlap form (line 240): classical TAP equations | `sk_tap_mag_equation`, `sk_tap_mag_equation_fixedPt`, `sk_tap_mag_equation_of_hasLaw`, `sk_tap_mag_equation_fixedPt_of_hasLaw`, `sk_tap_twoPt_equation`, `sk_tap_twoPt_equation_of_hasLaw`, `sk_classical_tap_equations`, `sk_classical_tap_equations_of_hasLaw` | `TAPMag.lean`, `TAPTwoPt.lean` |
| Off-diagonal counterexamples for `lm:hTAP2` and `prop:mij2norm` at `i = j` and non-degenerate disorder witness | `errata_lm_hTAP2_false_without_ne`, `errata_prop_mij2norm_false_without_ne`, `exists_nontrivial_skMatrix_hasLaw` | `Errata.lean`, `GaussianSK.lean` |

## Module Architecture

- `Papers/arxiv_2102_10178.lean`: Top-level umbrella re-exporting all paper modules.
- `Papers/arxiv_2102_10178/Model.lean`: Coupling bonds `SKBond`, symmetric coupling matrices,
  reduced SK Hamiltonians $H_N^{[A, B]}$, Gibbs expectations, observables, uniform bounds, and
  bridge to `ProbabilityTheory.isingExpect`.
- `Papers/arxiv_2102_10178/ConditionalIdentities.lean`: Spin-conditioning identities (`eq:condid`,
  `eq:condid2`) and zero-row decoupling.
- `Papers/arxiv_2102_10178/GaussianSK.lean`: Product standard Gaussian disorder `skStdMeasure`,
  law transfer via `HasLaw`, Gaussian integration by parts, row-scale interpolation, Gronwall
  lemma, and product-space Fubini splitting.
- `Papers/arxiv_2102_10178/Derivatives.lean`: Global $C^\infty$ regularity and first/second
  single-bond derivative formulas (`eq:TAP1pf2`, `eq:TAPpf2`, `eq:TAPpf3`).
- `Papers/arxiv_2102_10178/DerivBounds.lean`: Uniform single-bond derivative bounds and structured
  estimate on $\partial_{ik}^2 m_{kj}$.
- `Papers/arxiv_2102_10178/PolyBounds.lean`: Polynomial-growth $C^2$ closure (`PolyDerivBounded`)
  and smooth power surrogates $(x^2 + \eta)^{1 + \varepsilon/2}$.
- `Papers/arxiv_2102_10178/OverlapFixedPoint.lean`: Existence, uniqueness, and Lipschitz contraction
  for $q = \mathbb{E}\tanh^2(h + \sqrt{t q}\, Z)$, together with $\mathrm{sech}^4$ moment estimates.
- `Papers/arxiv_2102_10178/CorrelationDecayTwoPt.lean`: Uniform $L^{2+\varepsilon}$, $L^2$, and
  $L^4$ decay bounds for two-point correlations (`lm:L2bndmij`, `eq:L2bnddimjA`).
- `Papers/arxiv_2102_10178/CavityBounds.lean`: Zero-row conditioning reductions, one-site
  magnetization cavity removal, and Gaussian row-sum $L^2$/$L^4$ moments.
- `Papers/arxiv_2102_10178/CorrelationDecayThreePt.lean`: Uniform $L^2$ and $L^4$ decay bounds for
  three-point correlations (`lm:L2bndmijk` and Remark 1).
- `Papers/arxiv_2102_10178/CavityRemovalTwoPt.lean`: Two-point and mixed-product cavity removal
  estimates (`eq:ito2pt`, `eq:ito2pt2`, pointwise `eq:app2`).
- `Papers/arxiv_2102_10178/HierarchicalMagTAP.lean`: Hierarchical magnetization TAP equation
  (`lm:hTAP1`, `eq:hTAP1`).
- `Papers/arxiv_2102_10178/HierarchicalTwoPtTAP.lean`: Repaired linear-cavity hierarchical
  two-point TAP equation (`lm:hTAP2`).
- `Papers/arxiv_2102_10178/HierarchicalTAP.lean`: Cavity row-sum $L^4$ bounds and Theorem 1.1
  (`thm:main`, `eq:hTAP1`, `eq:hTAP2`).
- `Papers/arxiv_2102_10178/OverlapConcentration.lean`: Fubini Gaussian cavity-field identities and
  $L^2$/$L^p$ overlap concentration (`prop:concentration`, `eq:concentration`,
  `eq:concentrationLp`).
- `Papers/arxiv_2102_10178/TAPMag.lean`: Two-replica overlap identity and classical magnetization
  TAP equations (`cor:main` part 1, `eq:TAP1`, and fixed-point overlap form).
- `Papers/arxiv_2102_10178/TAPTwoPtTaylor.lean`: Single-bond derivative of $m_{kj}$ and diagonal /
  third-order Taylor remainder bounds ($T_3, T_4$) for two-point TAP.
- `Papers/arxiv_2102_10178/TAPTwoPtBounds.lean`: Zero-order and quadratic Taylor remainder bounds
  ($T_1, T_2$) and combined remainder estimate (`eq:TAP2pf1`).
- `Papers/arxiv_2102_10178/TAPTwoPt.lean`: Correlation matrix `skTwoPtMatrix`, centered coupling
  variance fluctuation bounds, classical two-point TAP equation (`eq:TAP2`), and combined
  Corollary 1.4 (`sk_classical_tap_equations`).
- `Papers/arxiv_2102_10178/PermutationSymmetry.lean`: Site-permutation invariance of `skStdMeasure`
  and SK observables, and summed mixed-moment cavity removal (`eq:app2`).
- `Papers/arxiv_2102_10178/TwoPtContractionDeriv.lean`: Bond-derivative $L^2$ bounds for mixed
  magnetization–correlation products.
- `Papers/arxiv_2102_10178/TwoPtContraction.lean`: High-temperature contraction bounds for
  $\mathbb{E}[(N^{-1}\sum_{l \neq i, j} m_l m_{lj})^2]$ and its cavity counterpart.
- `Papers/arxiv_2102_10178/TwoPtSecondMoment.lean`: $\mathrm{sech}^4$ cavity Fubini identity and
  Proposition 1.3 (`prop:mij2norm`, `eq:2normmij`).
- `Papers/arxiv_2102_10178/Errata.lean`: Formal counterexamples for `lm:hTAP2` and `prop:mij2norm`
  at $i = j$.

## Formalization Notes

While Theorem 1.1 (``, ``, `main.tex`
lines 180–182, `arXiv:2102.10178v1`) and Corollary 1.4 (``, ``,
`main.tex` lines 234–238) explicitly restrict their two-point Thouless–Anderson–Palmer bounds to
off-diagonal site pairs $i \neq j$, two related statements in `arXiv:2102.10178v1` omit the
condition $i \neq j$ in their formal display (though their proofs rely on $i \neq j$). In both
cases, we prove a formal counterexample at $i = j$ under standard Lean axioms together with the
repaired statement carrying `i ≠ j` and all downstream results:

1. **Lemma 4.2 (``, `main.tex` lines 517–520,
   `arXiv:2102.10178v1`)**: The stated inequality
   $$\mathbb{E}\bigg[m_{ij} - (1 - m_i^2) \sum_{k \neq i} g_{ik} m_{kj}^{(i)}\bigg]^2
     \le \frac{C}{N^{1 + \epsilon/2}}$$
   omits $i \neq j$ (line 533 of the proof separates $k \neq i, j$ and bounds the $k = j$ term via
   $m_j^{[i]}(s) - m_j^{(i)}$, which requires $i \neq j$). At $t = 0 \in [0, \log 2)$, $h = 0$,
   $N = \lceil C \rceil + 2 \ge 2$, and $i = j$, all couplings vanish identically, $m_i = 0$,
   $m_{ii} = \langle \sigma_i^2 \rangle - m_i^2 = 1$, and the cavity sum vanishes, giving left-hand
   side $1 > C / N^{1 + \epsilon/2}$.
   - **Formal counterexample**: `Papers.arxiv_2102_10178.errata_lm_hTAP2_false_without_ne`
     (`Papers/arxiv_2102_10178/Errata.lean`, standard Lean axioms only).
   - **Repaired formalization (with `i ≠ j`)**:
     `Papers.arxiv_2102_10178.exists_eps_forall_skTwoPt_sub_linear_cavity_sq_integral_le` and
     `Papers.arxiv_2102_10178.exists_eps_forall_skTwoPt_sub_linear_cavity_sq_integral_le_of_hasLaw`
     (`Papers/arxiv_2102_10178/HierarchicalTwoPtTAP.lean`).
2. **Proposition 1.3 (``, ``,
   `main.tex` lines 220–223, `arXiv:2102.10178v1`)**: The stated
   asymptotic
   $$\mathbb{E}\, m_{ij}^2 = \frac{t}{N}
     \bigg[1 - \mathbb{E}\frac{t}{\cosh^4(h + \sqrt{t q}\, Z)}\bigg]^{-1}
     \bigg[\mathbb{E}\frac{1}{\cosh^4(h + \sqrt{t q}\, Z)}\bigg]^2 + \Theta,
     \qquad |\Theta| \le \frac{C}{N^{1 + \epsilon}}$$
   omits $i \neq j$ (its proof in Section 6, lines 832 and 841, invokes `\eqref{eq:hTAP2}` from
   Theorem 1.1 and splits $l \neq i, j$, both requiring $i \neq j$). At $t = 0 \in [0, \log 2)$,
   $h = 0$, $N = \lceil C \rceil + 2 \ge 2$, and $i = j$, $\mathbb{E}\, m_{ii}^2 = 1$ while the
   leading-order term vanishes, giving $|\Theta| = 1 > C / N^{1 + \epsilon}$.
   - **Formal counterexample**: `Papers.arxiv_2102_10178.errata_prop_mij2norm_false_without_ne`
     (`Papers/arxiv_2102_10178/Errata.lean`, standard Lean axioms only).
   - **Repaired formalization (with `i ≠ j`)**:
     `Papers.arxiv_2102_10178.exists_eps_forall_skTwoPt_sq_integral_asymptotic`,
     `Papers.arxiv_2102_10178.exists_eps_forall_skTwoPt_sq_integral_asymptotic_fixedPt`,
     `Papers.arxiv_2102_10178.exists_eps_forall_skTwoPt_sq_integral_asymptotic_of_hasLaw`, and
     `Papers.arxiv_2102_10178.exists_eps_forall_skTwoPt_sq_integral_asymptotic_fixedPt_of_hasLaw`
     (`Papers/arxiv_2102_10178/TwoPtSecondMoment.lean`).
