# Formalization of `arXiv:2103.15102`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Michael Kupper and José Miguel Zapata, *Weakly maxitive set functions and their possibility distributions* (`arXiv:2103.15102v3`, 2023-03-21), residing in namespace `Papers.arxiv_2103_15102`.

## Source & Attribution

- **Title**: *Weakly maxitive set functions and their possibility distributions*
- **Author(s)**: Michael Kupper, José Miguel Zapata
- **Copyright**: Copyright © 2021 Michael Kupper, José Miguel Zapata (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.15102 (`arXiv:2103.15102`, pinned to `arXiv:2103.15102v3`, 2023-03-21); arXiv math.PR (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Coverage

- **Coverage**: Formalizes every definition, assumption, example, lemma, proposition, theorem, and corollary across Sections 3–7 and Appendices A–B of `main.tex` (`arXiv:2103.15102v3`), including Remark 4.3, Example 7.1 (upper previsions), Corollary 7.4 (capacity-limit equivalence between mLDP and mLP), the full four-part monotone Cramér theorem (Theorem 7.9, including the open-upper `liminf` lower bound Eq. (7.10)), topological group separation and compact upset closedness (Appendix A), and the compactly localized capacity bound (Appendix B, Lemma B.1). Sections 2 and 8 provide background motivation and concluding summary prose for these results.
- **Proofs from first principles**: All internal proofs and cited auxiliary results (Cattaneo's convex integral representation, Petit's Propositions 12.2, 12.5, and 12.7 on i.i.d. sample means, Husain's separation argument on preordered topological abelian groups, Nachbin's ordered Urysohn theorem, and Fenchel–Moreau biconjugation) are proved directly from `Mathlib`, `TauCeti`, and `PaperLib` under standard Lean axioms.
- **Additional sharpness results**:
  - For Remarks 3.2, 5.2, and 5.8, `PreorderedGroups.lean` proves cone preorders, Assumption 3.1, the $G_+ = \{0\}$ equivalence with `NormalSpace`, and `Order.IsNormallyOrderedSpace` for every first-countable (in particular metrizable, via Birkhoff–Kakutani) and Lindelöf topological abelian group without assuming $T_2$ separation or closedness of $G_+$.
  - For Lemma B.1 (`main.tex:1481–1504`), `AsymptoticCapacities.lean` proves all three localized bounds under the minimal Borel measurability hypothesis `(hKm : MeasurableSet K)` without assuming `T2Space E`, together with the non-Hausdorff proof-technique sharpness witness `witness_rem7_3_nonClosed_compact`.
- **Statement discrepancies (repaired)**: Four minor presentation oversights in Remark 5.8 and Section 7.2 of `arXiv:2103.15102v3` are formally addressed under standard Lean axioms in [`Papers/arxiv_2103_15102/Errata.lean`](Papers/arxiv_2103_15102/Errata.lean) and paired with repaired or sharp theorems in [`Papers/arxiv_2103_15102/CapacityLaplace.lean`](Papers/arxiv_2103_15102/CapacityLaplace.lean) and [`Papers/arxiv_2103_15102/Cramer.lean`](Papers/arxiv_2103_15102/Cramer.lean). See [Formalization Notes](#formalization-notes).

## Module Overview

| Module | Source section (`main.tex`) | Summary |
| :--- | :--- | :--- |
| [`Papers.arxiv_2103_15102`](Papers/arxiv_2103_15102/) | All | Top-level umbrella re-exporting all submodules |
| [`Defs`](Papers/arxiv_2103_15102/Defs.lean) | §§3–5, 7 | Set families ($\mathcal{O}^\uparrow$, $\mathcal{C}^\uparrow$, $\mathcal{C}_c^\uparrow$, $\mathcal{OC}^\uparrow$), `HasBasisUpperLower`, `HasMonotoneSeparation`, function spaces, `Concentration`, `maxitiveIntegral`, `minimalRate`, `IsWeaklyMaxitive`, `IsTight`, `SatisfiesMLDP`, `SatisfiesMLP`, sublinear expectations, `IsConvexTight` |
| [`MaxitiveBounds`](Papers/arxiv_2103_15102/MaxitiveBounds.lean) | §3 (`216–545`) | Lemma 3.3, Proposition 3.4, Theorem 3.5 (monotone Varadhan equivalences), Lemma 3.6, Proposition 3.8, Proposition 3.9, Corollary 3.11 |
| [`Representation`](Papers/arxiv_2103_15102/Representation.lean) | §4 (`547–652`) | Lemma 4.1 truncation continuity, Theorem 4.2 maxitive integral representation of weakly maxitive nonlinear expectations, Remark 4.3 indicator determination |
| [`PreorderedGroups`](Papers/arxiv_2103_15102/PreorderedGroups.lean) | Rems. 3.2, 5.2, 5.8; App. A (`240–246`, `681–685`, `846–854`, `1362–1473`) | Cone preorder, Assumption 3.1 verification, first-countable/metrizable (Birkhoff–Kakutani) and Lindelöf ordered normality, Theorem A.1 dyadic separation, Lemma A.2 closedness of compact upsets |
| [`LaplacePrinciple`](Papers/arxiv_2103_15102/LaplacePrinciple.lean) | §5 (`662–843`) | Lemma 5.3, Lemma 5.4, Proposition 5.6 uniqueness, Theorem 5.7 equivalence of mLP and mLDP (via `Order.IsNormallyOrderedSpace` or downwards compactly generated sublevel sets) |
| [`ConvexRate`](Papers/arxiv_2103_15102/ConvexRate.lean) | §6 (`859–943`) | Convex open basis, Lemma 6.1 convexity of `minimalRate`, positive dual cone $E_+^*$, Fenchel–Moreau duality (Proposition 6.2, Corollary 6.3) |
| [`AsymptoticCapacities`](Papers/arxiv_2103_15102/AsymptoticCapacities.lean) | §7.1, App. B (`957–1055`, `1476–1504`) | `asympCapacityConcentration`, Lemma 7.2 weak maxitivity, Proposition 7.3 exponential and Choquet integral representations, Lemma B.1 compact localization (Borel compact $K$, no `T2Space`) |
| [`CapacityLaplace`](Papers/arxiv_2103_15102/CapacityLaplace.lean) | Rem. 5.8, §7.1 (`853`, `971–975`, `1057–1107`) | Example 7.1 `upperPrevision`, Corollary 7.4 capacity-limit equivalence between mLDP and mLP, sharp coercive sublevel result for Remark 5.8 on $\mathbb{R}$, joint non-vacuity witness |
| [`SampleMeans`](Papers/arxiv_2103_15102/SampleMeans.lean) | §7.2 (`1113–1166`) | Borel expectation, `sampleMeanConcentration`, direct proofs of Petit Propositions 12.2 and 12.5 (Lemma 7.5), Lemma 7.6 convexity |
| [`Cramer`](Papers/arxiv_2103_15102/Cramer.lean) | §7.2 (`1169–1315`) | Direct proof of Petit Proposition 12.7 (`isConvexInnerRegular`), Lemma 7.8, `logMgf`, `logMgfPosConjugate`, `sampleMeanLowerConcentration`, Theorem 7.9 (`monotoneCramer_theorem`, `monotoneCramer_theorem_logMgfPosConjugate`) |
| [`Errata`](Papers/arxiv_2103_15102/Errata.lean) | Rem. 5.8, §7.2 | Formal disproofs of the Section 7.2 literal typos and Remark 5.8 real-line sublevel claim, plus joint non-vacuity witness for Theorem 7.9 |

## Source-to-Lean Correspondence

| Source item (`main.tex`, `arXiv:2103.15102v3`) | Lean declaration(s) in `Papers.arxiv_2103_15102` |
| :--- | :--- |
| Assumption 3.1 (`231–237`) | `HasBasisUpperLower` |
| Remark 3.2 (`240–246`) | `conePreorder`, `hasBasisUpperLower_of_topologicalAddGroup`, `hasBasisUpperLower_opens_of_topologicalAddGroup` |
| Lemma 3.3 (`253–265`) | `isOpenUpper_iff_compl_isClosedLower`, `isClosedUpper_iff_compl_isOpenLower`, `IsIncLsc.isOpenUpper_gt`, `IsIncUsc.isClosedUpper_ge`, `HasBasisUpperLower.isOpenUpper_upperClosure`, `HasBasisUpperLower.isUpperSet_closure` |
| Proposition 3.4 (`315–319`) | `concentration_eq_maxitiveIntegral_negInfIndicator`, `concentration_eq_iInf_maxitiveIntegral_constNegIndicator` |
| Theorem 3.5 (`342–368`) | `mVaradhan_lower_iff`, `mVaradhan_upper_iff`, `mVaradhan_upper_compactGen_iff` |
| Lemma 3.6 (`409–414`) | `neg_minimalRate_eq_iInf_nhds`, `minimalRate_satisfies_LDPL`, `minimalRate_le_of_LDPL` |
| Definition 3.7 & Proposition 3.8 (`446–466`) | `IsWeaklyMaxitive`, `IsWeaklyMaxitiveFunctional`, `SatisfiesMLDP.isWeaklyMaxitive`, `SatisfiesMLDP.isWeaklyMaxitiveFunctional`, `isWeaklyMaxitive_of_mldp` |
| Proposition 3.9 (`483–485`) | `IsWeaklyMaxitive.satisfies_upper_compactGen` |
| Definition 3.10 & Corollary 3.11 (`503–528`) | `IsTight`, `IsWeaklyMaxitive.satisfies_upper_of_isTight` |
| Lemma 4.1 (`551–554`) | `tendsto_maxitiveIntegral_min_nat`, `tendsto_maxitiveIntegral_max_neg_nat` |
| Theorem 4.2 (`583–596`) | `inducedConcentration`, `inducedConcentration_apply`, `maxitiveIntegral_representation` |
| Remark 4.3 (`649–652`) | `eq_of_eq_negInfIndicator` |
| Assumption 5.1 (`672–679`) | `HasMonotoneSeparation` |
| Remark 5.2 (`681–685`) | `hasBasisUpperLower_of_topologicalAddGroup`, `hasMonotoneSeparation_of_topologicalAddGroup` |
| Lemma 5.3 (`689–691`) | `exists_basis_closure_upperClosure_subset` |
| Lemma 5.4 (`701–707`) | `minimalRate_eq_iSup_isIncContBdd`, `neg_minimalRate_eq_iInf_closure_nhds`, `minimalRate_characterization` |
| Definition 5.5 (Eqs. (5.1)–(5.2), `728–739`) | `SatisfiesMLDP`, `SatisfiesMLP` |
| Proposition 5.6 (`751–758`) | `rateIncLscEnvelope_le_minimalRate_of_upper`, `minimalRate_le_rateIncLscEnvelope_of_lower`, `eq_minimalRate_of_satisfiesMLDP` |
| Theorem 5.7 (`785–796`) | `satisfiesMLP_iff_satisfiesMLDP_of_normallyOrdered`, `satisfiesMLP_iff_satisfiesMLDP_of_compactSublevel`, `satisfiesMLP_iff_satisfiesMLDP` |
| Remark 5.8 (`846–854`) | `isNormallyOrderedSpace_trivialCone_iff_normalSpace`, `isNormallyOrderedSpace_of_firstCountableTopology`, `isNormallyOrderedSpace_of_metrizableSpace`, `isNormallyOrderedSpace_of_lindelofSpace`, `exists_compact_lowerClosure_sublevel_real_of_coercive` (sharp repair of `main.tex:853`; literal statement disproved in `Errata.lean`) |
| Lemma 6.1 (`869–875`) | `convex_epigraph_minimalRate`, `minimalRate_convex_ineq`, `convexOn_minimalRate_toReal` |
| Proposition 6.2 (`908–913`) | `minimalRate_eq_iSup_dualCone` |
| Corollary 6.3 (`935–938`) | `eq_iSup_dualCone_of_satisfiesMLDP` |
| Example 7.1 (`971–975`) | `upperPrevision`, `isSublinearExpectationOnBorel_upperPrevision` |
| Lemma 7.2 (`986–988`) | `isWeaklyMaxitive_asympCapacityConcentration` |
| Proposition 7.3 (`1004–1011`) | `maxitiveIntegral_asympCapacityConcentration_eq_limsup_exp`, `maxitiveIntegral_asympCapacityConcentration_eq_limsup_choquet` |
| Corollary 7.4 (Eqs. (7.3)–(7.4), `1057–1069`) | `tendsto_log_exp_of_liminf_limsup_capacity`, `liminf_limsup_capacity_of_tendsto_log_exp`, `capacity_ldp_iff_lp`, `joint_nonvacuity_capacity_ldp_iff_lp` |
| Lemma 7.5 (`1122–1131`) | `sampleMeanConcentration_eq_iSup_of_convex`, `tendsto_sampleMeanConcentration_of_convex_isOpenUpper` |
| Lemma 7.6 (`1139–1141`) | `convex_epigraph_minimalRate_sampleMean`, `minimalRate_sampleMean_convex_ineq`, `convexOn_minimalRate_sampleMean_toReal` |
| Definition 7.7 (`1169–1171`) | `IsConvexTight`, `IsConvexInnerRegular`, `IsConvexTight.isConvexInnerRegular` |
| Lemma 7.8 (`1178–1184`) | `le_log_lintegral_indicator_of_isConvexTight` |
| Theorem 7.9 (`1217–1238`) | `logMgfPosConjugate`, `minimalRate_sampleMean_eq_iSup_sub_logMgf`, `minimalRate_sampleMean_eq_logMgfPosConjugate`, `sampleMeanConcentration_upper_compactGen` (repaired), `sampleMeanLowerConcentration`, `sampleMeanConcentration_lower_isOpenUpper` (repaired), `tendsto_log_prob_sampleMean_of_convex_isOpenUpper` (repaired), `monotoneCramer_theorem`, `monotoneCramer_theorem_logMgfPosConjugate` |
| Theorem A.1 (`1371–1380`) | `exists_monotone_continuous_sep_closedUpper`, `exists_monotone_continuous_sep_closedLower`, `hasMonotoneSeparation_of_topologicalAddGroup` |
| Lemma A.2 (`1462–1465`) | `isClosed_upperClosure_of_isCompact`, `isClosed_lowerClosure_of_isCompact` |
| Lemma B.1 (`1481–1488`) | `limsup_exp_indicator_compact_eq_maxitiveIntegral`, `maxitiveIntegral_indicator_compact_le_iSup_sub_minimalRate`, `limsup_exp_indicator_compact_le_iSup_sub_minimalRate`, `witness_rem7_3_nonClosed_compact` (`(hKm : MeasurableSet K)`, without `T2Space`) |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2103_15102
```

## Formalization Notes

All notes below concern compiled claims in Michael Kupper and José Miguel Zapata, *Weakly maxitive set functions and their possibility distributions* (`arXiv:2103.15102v3`, 2023-03-21), file `main.tex`. Each discrepancy is a minor presentation oversight whose intended mathematical statement (or sharp domain of validity) is formalized cleanly: we prove formal disproofs and counterexamples in [`Papers/arxiv_2103_15102/Errata.lean`](Papers/arxiv_2103_15102/Errata.lean) strictly under standard Lean axioms and formalize the repaired or sharp statements in [`Papers/arxiv_2103_15102/CapacityLaplace.lean`](Papers/arxiv_2103_15102/CapacityLaplace.lean) and [`Papers/arxiv_2103_15102/Cramer.lean`](Papers/arxiv_2103_15102/Cramer.lean).

### 1. Missing `\log` in Theorem 7.9 Upper and Lower Bounds (Eq. (7.9), Eq. (7.10), `main.tex:1224–1231`)

- **Compiled source statement** (`main.tex:1225`, `1229`):
  $$\limsup_{n\to\infty}\tfrac{1}{n}\mathbb{P}(X_n\in C)\le -\inf_{x\in C} \Lambda^\ast_+(x) \quad\mbox{ for all }C\in\mathcal{C}_c^\uparrow,$$
  $$\liminf_{n\to\infty}\tfrac{1}{n}\mathbb{P}(X_n\in O)\ge -\inf_{x\in O} \Lambda^\ast_+(x) \quad\mbox{ for all }O\in\mathcal{O}^\uparrow.$$
- **Discrepancy**: The `\log` before $\mathbb{P}(X_n \in C)$ and $\mathbb{P}(X_n \in O)$ was omitted in both displayed equations (though used throughout the proof on `main.tex:1278–1285` and in Eq. (7.12) at `main.tex:1328`). Because $0 \le \mathbb{P}(X_n \in A) \le 1$, we have $\frac{1}{n}\mathbb{P}(X_n \in A) \to 0$: for Eq. (7.9), the literal left-hand side is $0$, which exceeds $-\inf_{x \in C} \Lambda_+^*(x)$ whenever $\inf_{x \in C} \Lambda_+^*(x) > 0$; for Eq. (7.10), omitting `\log` weakens the inequality to the trivial bound $0 \ge -\inf_{x \in O} \Lambda_+^*(x)$.
- **Formal disproof** (`Papers.arxiv_2103_15102.disproof_literal_eq_upperCramer` in `Errata.lean`): Constructed under standard Lean axioms for i.i.d. fair Bernoulli(1/2) random variables on $(\mathbb{R}, [0,\infty))$ with $C = [3/4, \infty) \in \mathcal{C}_c^\uparrow$, showing $\inf_{x \in C} I_{\min}(x) \ge I_{\min}(3/4) \ge \frac{3}{4} - \log\!\bigl(\frac{1 + e}{2}\bigr) > 0$ while $\limsup_{n\to\infty} \frac{1}{n}\mathbb{P}(X_n \in C) = 0$.
- **Repaired statements**: `Papers.arxiv_2103_15102.sampleMeanConcentration_upper_compactGen` and `Papers.arxiv_2103_15102.sampleMeanConcentration_lower_isOpenUpper` (and the corresponding conjuncts of `monotoneCramer_theorem` and `monotoneCramer_theorem_logMgfPosConjugate`) restore `ENNReal.log (P (sampleMean ξ n ⁻¹' ·))`.

### 2. Missing `\log` in Theorem 7.9 Convex-Open Limit (`main.tex:1232–1237`)

- **Compiled source statement** (`main.tex:1234–1236`):
  $$\lim_{n\to\infty}\tfrac{1}{n}\mathbb{P}(X_n\in O) = -\inf_{x\in O} \Lambda^\ast_+(x) \quad\mbox{ for all convex }O\in\mathcal{O}^\uparrow.$$
- **Discrepancy**: As in Item 1, `\log` was omitted in the display (though included throughout the proof on `main.tex:1291–1311`). Since $\frac{1}{n}\mathbb{P}(X_n \in O) \to 0$, equality fails whenever $0 < \inf_{x \in O} \Lambda_+^*(x)$.
- **Formal disproof** (`Papers.arxiv_2103_15102.disproof_literal_convexOpen_limit` in `Errata.lean`): Constructed under standard Lean axioms on the same fair Bernoulli(1/2) witness in $(\mathbb{R}, [0,\infty))$ with $O = (3/4, \infty)$, verifying convex tightness of every $X_n$ and closedness of $[0, \infty)$ while refuting convergence to $-\inf_{x \in O} I_{\min}(x) < 0$.
- **Repaired statement**: `Papers.arxiv_2103_15102.tendsto_log_prob_sampleMean_of_convex_isOpenUpper` (and the fourth conjunct of `monotoneCramer_theorem` and `monotoneCramer_theorem_logMgfPosConjugate`) restores `ENNReal.log (P (sampleMean ξ n ⁻¹' O))`.

### 3. Codomain of the Logarithmic Moment Generating Function (`main.tex:1210–1213`)

- **Compiled source statement** (`main.tex:1212`):
  $$\Lambda\colon E^\ast_+\to[0,\infty],\quad \Lambda(\mu):=\log\mathbb{E}_{\mathbb{P}}[\exp(\mu(\xi))].$$
- **Discrepancy**: The codomain is written as $[0, \infty]$ rather than $[-\infty, \infty]$. When $\xi$ takes negative values with respect to $\mu \in E_+^*$, $\mathbb{E}_{\mathbb{P}}[\exp(\mu(\xi))]$ can be strictly less than $1$, making $\Lambda(\mu) < 0$.
- **Formal disproof** (`Papers.arxiv_2103_15102.disproof_literal_logMgf_nonneg` in `Errata.lean`): Constructed under standard Lean axioms on i.i.d. bounded random variables taking values in $\{-2, -1\} \subseteq \mathbb{R}$ with cone $[0,\infty)$ and $\mu = \mathrm{id} \in E_+^*$, giving $\Lambda(\mathrm{id}) \le -1 < 0$.
- **Repaired definition**: `Papers.arxiv_2103_15102.logMgf` uses codomain `EReal` ($[-\infty, \infty]$), and `joint_nonvacuity_monotoneCramer` confirms joint satisfiability of all hypotheses of Theorem 7.9 on a non-degenerate witness.

### 4. Real-Line Sublevel Set Formula and Coercivity in Remark 5.8 (`main.tex:853`)

- **Compiled source statement** (`main.tex:853`):
  > "In case that $E=\mathbb{R}$ is the real line, then every increasing lower semicontinuous function $I\colon E\to[0,\infty)$ satisfies that $\{I\le \alpha\}=(-\infty,I(\alpha)]={\downarrow}\{I(\alpha)\}$, and has therefore compactly generated sublevel sets."
- **Discrepancy**: Two issues affect the literal statement: (i) without coercivity at $+\infty$ (i.e., $\forall \alpha \in \mathbb{R}, \exists b \in \mathbb{R}, I(b) > \alpha$), a bounded increasing continuous function $I \colon \mathbb{R} \to [0, \infty)$ has $\{I \le \alpha\} = \mathbb{R}$ for large $\alpha$, which cannot equal ${\downarrow}K$ for any compact $K \subseteq \mathbb{R}$; and (ii) even when $I$ is coercive, the right endpoint of $\{I \le \alpha\}$ is $x_\alpha = \sup\{x \in \mathbb{R} \mid I(x) \le \alpha\}$ (or the set is $\emptyset$), not $I(\alpha)$.
- **Formal disproofs** (`Papers.arxiv_2103_15102.disproof_literal_remark5_8_real_sublevel` and `Papers.arxiv_2103_15102.disproof_literal_remark5_8_formula_coercive` in `Errata.lean`): Constructed under standard Lean axioms using $I(x) = e^x / (1 + e^x)$ at $\alpha = 1$ (strictly increasing, continuous, finite-valued, with $\{I \le 1\} = \mathbb{R}$ not downwards compactly generated) and $I(x) = \max(0, x - 1)$ at $\alpha = 0$ (coercive, continuous, with $\{I \le 0\} = (-\infty, 1] \ne (-\infty, 0] = (-\infty, I(0)]$).
- **Sharp positive result**: `Papers.arxiv_2103_15102.exists_compact_lowerClosure_sublevel_real_of_coercive` in `CapacityLaplace.lean` proves that every increasing, lower semicontinuous, coercive function $I \colon \mathbb{R} \to [0, \infty]$ has downwards compactly generated sublevel sets $\{I \le \alpha\} = {\downarrow}K_\alpha$ (with $K_\alpha = \emptyset$ or $K_\alpha = \{x_\alpha\}$).
