# T-Count and T-Depth of Any Multi-Qubit Unitary (`arXiv:2110.10292`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vlad Gheorghiu, Michele Mosca, and Priyanka Mukhopadhyay, *"T-count and T-depth of any multi-qubit unitary"* (`arXiv:2110.10292`), all inside `namespace Papers.arxiv_2110_10292` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), reusing `Mathlib`, `Cslib`, and `CslibFrontier`.

**Scope summary:** All sound definitions, preliminaries, T-count decomposition, amplitude and conjugation tests, Algorithms 1–2, Clifford reconstruction, search-space bounds, T-depth generating-set decomposition on $\mathbb{V}_n^{\mathrm{full}}$, Definition A.1, and Appendix B benchmark unitaries are formalized. Repairable statement tightenings are documented with explicit counterexamples and sharp repairs in [Formalization Notes](#formalization-notes). For Appendix A.4, **Fact A.3** and **Theorem A.1** are proved mutually incompatible at $n = 7$ (see [Formalization Notes](#formalization-notes)); the strictly dependent Section 5 T-depth complexity claim ($O(n \cdot 12^n)$ space and $O((2n \cdot 12^n)^{\mathcal{T}_d^\epsilon(W)})$ time) is omitted rather than wrapped conditionally.

## Source & Attribution

- **Title**: *T-count and T-depth of any multi-qubit unitary*
- **Author(s)**: Vlad Gheorghiu, Michele Mosca, Priyanka Mukhopadhyay
- **Copyright**: Copyright © 2021 Vlad Gheorghiu, Michele Mosca, Priyanka Mukhopadhyay (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.10292 (`arXiv:2110.10292`); DOI: https://doi.org/10.1038/s41534-022-00651-y
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

All notes below refer to compiled claims in the paper's LaTeX source (`main.tex`, `arXiv:2110.10292`) and ship public standard-Lean-axioms counterexamples/disproofs together with sharp repairs where applicable:

1. **Lemmas A.1 and A.2 strictness (`main.tex:913-919`, `main.tex:921-927`, `arXiv:2110.10292`):** The non-strict inequalities $\sqrt{1 - \prod_{i=1}^m (1 - \epsilon_i^2)} \le \sum_{i=1}^m \epsilon_i$ and $\min\{1, \sqrt{\dots}\} \le \epsilon_1 + \epsilon_2$ hold unconditionally (`Papers.arxiv_2110_10292.lem_composeTensor_le`, `Papers.arxiv_2110_10292.lem_mult2_le`). The strict inequalities `<` stated in `main.tex:916` and `main.tex:924` do not hold when at most one $\epsilon_i$ is positive (e.g., $\epsilon_1 = 0$ or $m = 1$), as shown by `Papers.arxiv_2110_10292.lem_composeTensor_strict_lt_counterexample` and `Papers.arxiv_2110_10292.lem_mult2_strict_lt_counterexample`. Sharp strict bounds under the exact non-degeneracy hypotheses ($\exists i \neq j,\, 0 < \epsilon_i \wedge 0 < \epsilon_j$ and $0 < \epsilon_1 \wedge 0 < \epsilon_2$) are proved in `Papers.arxiv_2110_10292.lem_composeTensor_strict_lt` and `Papers.arxiv_2110_10292.lem_mult2_strict_lt`.
2. **Theorems 3.1 and 3.2 range $\epsilon \le 1$ and Equation (6) (`main.tex:444, 448-455, 495-502`, `arXiv:2110.10292`):**
   - Theorems 3.1 and 3.2 state $\epsilon \ge 0$ without $\epsilon \le 1$, whereas their proof uses $1 - \epsilon^2 \ge 0$ to deduce $\sum_{P \neq \mathbb{I}} |e_P|^2 \le 1 - (1 - \epsilon^2)^2$. For $n = 1$, $\epsilon = 6/5$, $E = X$, $C_0 = \mathbb{I}$, and $P_1 = X$, the hypotheses hold with $|\mathrm{Tr}(E)| = 0 \ge 2(1 - \epsilon^2)$ yet the claimed bound fails (`Papers.arxiv_2110_10292.thm_coeffEC_counterexample_gt_one`). Adding $0 \le \epsilon \le 1$ repairs both theorems (`Papers.arxiv_2110_10292.thm_coeffEC`, `Papers.arxiv_2110_10292.thm_coeffEQ`).
   - Equation (6) (`main.tex:444`) writes $|\mathrm{Tr}(E^\dagger C_0^\dagger P_1)| = |\mathrm{Tr}(E C_0 P_1)|$, which fails because $(E C_0 P_1)^\dagger = P_1 C_0^\dagger E^\dagger$ rather than $E^\dagger C_0^\dagger P_1$: at $n = 1$, $E = S$, $C_0 = HS$, $P_1 = X$, the left-hand side is $0$ and the right-hand side is $\sqrt{2}$ (`Papers.arxiv_2110_10292.eqn_distCliff_counterexample`). Applying Theorem 3.1 directly to $E^\dagger$ and $C_0^\dagger \in \mathcal{C}_n$ yields the exact bound needed by Algorithm 2 (`Papers.arxiv_2110_10292.thm_coeffEC_adj`).
3. **Amplitude-gap separation threshold (`main.tex:512-528`, `arXiv:2110.10292`):** Positivity of the interval gap $(1 - \epsilon^2)/\sqrt{M} - 2\sqrt{M(2\epsilon^2 - \epsilon^4)} > 0$ is equivalent to $\epsilon^2 < 1 - \sqrt{1 - 1/(1 + 4M^2)}$ (`Papers.arxiv_2110_10292.amplitude_gap_pos_iff`). Because the right-hand side decreases with $M$, evaluating it at $M = 1$ yields the upper endpoint $\epsilon \le 0.3249\dots$ (`main.tex:527`), which is not sufficient for $M \ge 2$: at $M = 2$ and $\epsilon = 3/10$, the gap is strictly negative (`Papers.arxiv_2110_10292.amplitude_gap_M2_counterexample`).
4. **Theorem 3.3 and Corollary 3.1 (`main.tex:606-613`, `main.tex:633-643`, `arXiv:2110.10292`):** The proof at `main.tex:619-628` omits cross-terms between $e_{\mathbb{I}}$ and $e_P$ ($P \neq \mathbb{I}$), which contribute at order $O(\epsilon)$ rather than $O(\epsilon^2)$, and drops a factor of $2$ in the diagonal lower bound. At $n = 1$ and $\epsilon = 1/10$, the diagonal unitary $E_0 = \mathrm{diag}(\frac{99 - i\sqrt{199}}{100}, \frac{99 + i\sqrt{199}}{100})$ satisfies $|\mathrm{Tr}(E_0)| = 2(1 - \epsilon^2)$ while violating:
   - the Corollary 3.1 peak lower bound $1 - 3\epsilon^2 + \epsilon^4$ (`Papers.arxiv_2110_10292.cor_conjCliff_counterexample_lower`);
   - the Corollary 3.1 / Theorem 3.3 off-peak upper bound $2\epsilon^2 - \epsilon^4$ (`Papers.arxiv_2110_10292.cor_conjCliff_counterexample_else`);
   - both the upper bound $|\alpha_{\hat P}|$ and lower bound $|\alpha_{\hat P}|(1 - 3\epsilon^2 + \epsilon^4)$ in the nonzero case of Theorem 3.3 at $Q = T, P' = X$ (`Papers.arxiv_2110_10292.thm_conj_counterexample_nonzero`).

   Sharp repairs are proved in `Papers.arxiv_2110_10292.thm_conj_repaired` ($|\mathrm{Tr}((E^\dagger Q P' Q^\dagger E)\overline{P})/2^n - \alpha_{\overline{P}}| \le 2\sqrt{2}\,\epsilon$ for all $\epsilon \ge 0$) and `Papers.arxiv_2110_10292.cor_conjCliff_repaired` (exact sharp peak lower bound $1 - 4\epsilon^2 + 2\epsilon^4$ and exact sharp off-peak bound $2(1-\epsilon^2)\sqrt{2\epsilon^2 - \epsilon^4}$ whenever $1 - 4\epsilon^2 + 2\epsilon^4 \ge 0$), with strict separation between peak and off-peak intervals for $0 \le \epsilon \le 1/4$ (`Papers.arxiv_2110_10292.conj_gap_pos`). Algorithms 1 and 2 (`passesConjugationTest`, `algoDecide`, `algoDecide_complete`, `algoDecide_zero_sound`, `algoMin_zero_exact`) are formalized using the repaired conjugation bounds.
5. **Appendix A.4 generating set $\mathbb{V}_n$ (`main.tex:775, 943-975`, `arXiv:2110.10292`):** Section 5 defines $\mathbb{V}_n^{\mathrm{full}}$ (`fullTDepthOneSet`), which is finite (`Papers.arxiv_2110_10292.finite_fullTDepthOneSet`) and satisfies Theorem A.1 (`Papers.arxiv_2110_10292.thm_claim_dense_fullTDepthOneSet`), while Appendix A.4's Definition A.1 defines $\mathbb{V}_n^{\mathrm{constr}}$ (`constructiveVn`), which is inhabited (`Papers.arxiv_2110_10292.exists_validCliffordChoice`) and satisfies Fact A.3 (`Papers.arxiv_2110_10292.fact_Vn_constructiveVn`). Using the diagonal T-depth-1 family $U_A = C_A^{-1} T^{\otimes n} C_A$ indexed by $A \in \mathrm{SL}_n(\mathbb{F}_2)$, third discrete differences prove coset injectivity modulo $U(1) \cdot \mathcal{C}_n$ (`Papers.arxiv_2110_10292.diagBasisUnitary_coset_inj`), showing at $n = 7$ that $\mathbb{V}_7^{\mathrm{full}}$ contains at least $|\mathrm{SL}_7(\mathbb{F}_2)| / 7! = 32{,}509{,}919{,}232 > 501{,}645{,}312 = 2 \cdot 7 \cdot 12^7$ distinct $U(1) \cdot \mathcal{C}_7$-cosets. Consequently, at $n = 7$ no set of size $\le 2n \cdot 12^n$ can cover $\mathbb{V}_7^{\mathrm{full}}$ modulo $U(1) \cdot \mathcal{C}_7$ (`Papers.arxiv_2110_10292.not_exists_tDepthOne_generating_set_card_le`), simultaneously disproving Fact A.3 on `fullTDepthOneSet 7` (`Papers.arxiv_2110_10292.fact_Vn_fullTDepthOneSet_false`) and Theorem A.1 on `constructiveVn 7 cliffChoice` for every Clifford lookup table (`Papers.arxiv_2110_10292.claim_dense_constructiveVn_false`). Downstream results not formalized (depend on Fact A.3): Section 5 T-depth synthesis space complexity $O(n \cdot 12^n)$ and time complexity $O((2n \cdot 12^n)^{\mathcal{T}_d^\epsilon(W)})$ (`main.tex:789` and Table 1 at `main.tex:261`, `arXiv:2110.10292`).
6. **Conjecture 1 (`main.tex:299-302`) and Section 4 (`main.tex:689-760`):** Conjecture 1 is an informal open complexity conjecture not assumed by any theorem in the paper. Section 4 reports empirical C++ runtime benchmarks on the Appendix B two-qubit gates $cR_z(\theta)$ (`cRzGate`) and $G(\theta)$ (`givensGate`) and QFT unitaries.

## Module Structure

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv_2110_10292.lean](Papers/arxiv_2110_10292/) | Root entrypoint re-exporting all submodules |
| [Pauli.lean](Papers/arxiv_2110_10292/Pauli.lean) | $n$-qubit Pauli group $\mathcal{P}_n$, symplectic pairing, trace orthogonality, Cauchy-Schwarz, Fact 2.2 / Fact A.2 |
| [Distance.lean](Papers/arxiv_2110_10292/Distance.lean) | Definition 2.1 (`globalPhaseDist`), Equation (4), Lemmas A.1–A.2 (bounds, strict conditions, counterexamples) |
| [Clifford.lean](Papers/arxiv_2110_10292/Clifford.lean) | Clifford group $\mathcal{C}_n = \langle H, S, \mathrm{CNOT}\rangle$, Pauli conjugation, Fact A.1 ($O(n)$ circuits), $\mathrm{SL}_n(\mathbb{F}_2) \hookrightarrow \mathcal{C}_n$ |
| [CliffordStructure.lean](Papers/arxiv_2110_10292/CliffordStructure.lean) | Fact 2.1 (Clifford Pauli equimodularity), Equation (2), Clifford normalizer characterization |
| [TCount.lean](Papers/arxiv_2110_10292/TCount.lean) | Clifford+T circuits, $\mathcal{T}(U)$, $\mathcal{T}^\epsilon(W)$, $R(P)$, Theorem 2.1 (`thm_decompose`), Appendix B gates `cRzGate` & `givensGate` |
| [Algorithm.lean](Papers/arxiv_2110_10292/Algorithm.lean) | Theorems 3.1–3.2 (repaired), counterexamples (Equation (6), $\epsilon > 1$, amplitude gap, Theorem 3.3, Corollary 3.1), repaired Theorem 3.3 & Corollary 3.1, Algorithms 1–2, Section 3.2 Clifford reconstruction, search-space bounds |
| [TDepth.lean](Papers/arxiv_2110_10292/TDepth.lean) | Parallel T-layers, $\mathcal{T}_d(U)$, $\mathcal{T}_d^\epsilon(W)$, `fullTDepthOneSet`, Theorem A.1 on $\mathbb{V}_n^{\mathrm{full}}$, Section 5 T-depth algorithm, Definition A.1, Fact A.3 on $\mathbb{V}_n^{\mathrm{constr}}$ |
| [TDepthRefutation.lean](Papers/arxiv_2110_10292/TDepthRefutation.lean) | Symbolic pigeonhole disproof at $n = 7$ (`diagBasisUnitary_coset_inj`, `card_sl_zmod2`, `not_exists_tDepthOne_generating_set_card_le`, `fact_Vn_fullTDepthOneSet_false`, `claim_dense_constructiveVn_false`) and 2-qubit witness (`witness_two_qubit_exact_tCount_tDepth_one`) |

## Statement Mapping

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2110_10292.*`) | Status |
| :--- | :--- | :--- |
| Fact 2.1 (L333–336) | `fact_cliffCoeff` | Proved |
| Fact 2.2 / Fact A.2 (L338–345, L863–881) | `pauliCoeff_eq_of_eq_sum`, `matrix_eq_sum_pauliCoeff`, `sum_norm_sq_pauliCoeff_eq_one` | Proved |
| Equation (2) (L361–364) | `clifford_pauliCoeff_norm_eq_inv_sqrt` | Proved |
| Definition 2.1 (L374–378) | `globalPhaseDist` | Defined |
| Equation (4) (L380–384) | `norm_trace_ge_of_globalPhaseDist_le` | Proved |
| Theorem 2.1 (L395–402) | `thm_decompose` | Proved |
| $\epsilon$-T-count at $\epsilon = 0$ (L408–411) | `epsTCount`, `epsTCount_spec`, `epsTCount_zero_eq_tCount` | Proved |
| Equation (6) (L444) | `eqn_distCliff_counterexample`, `thm_coeffEC_adj` | Counterexample + repair |
| Theorem 3.1 (L448–455) | `thm_coeffEC`, `thm_coeffEC_counterexample_gt_one` | Repaired ($\epsilon \le 1$) + counterexample |
| Theorem 3.2 (L495–502) | `thm_coeffEQ` | Repaired ($\epsilon \le 1$) |
| Amplitude gap threshold (L512–528) | `amplitude_gap_pos_iff`, `amplitude_gap_M2_counterexample` | Exact iff + counterexample |
| Algorithms 1–2 (L537–600) | `passesAmplitudeTest`, `passesConjugationTest`, `algoDecide`, `algoDecide_complete`, `algoDecide_zero_sound`, `algoMin_zero_exact` | Proved (repaired conjugation bounds) |
| Theorem 3.3 (L606–613) | `thm_conj_repaired`, `thm_conj_counterexample_nonzero` | Counterexample + sharp repair |
| Corollary 3.1 (L633–643) | `cor_conjCliff_repaired`, `conj_gap_pos`, `cor_conjCliff_counterexample_lower`, `cor_conjCliff_counterexample_else` | Counterexamples + sharp repair |
| Non-Clifford multi-Pauli conjugation (L647–652) | `not_clifford_iff_exists_multi_pauli_conj` | Proved |
| Section 3.2 Clifford reconstruction (L666–675) | `reconstructClifford_eq_phase_mul` | Proved |
| Section 3 T-count search-space complexity (L685) | `card_pauliRot_and_searchSpace` | Proved |
| Section 5 T-depth & $\epsilon$-T-depth (L766–787) | `tDepth`, `epsTDepth`, `epsTDepth_zero_eq_tDepth`, `finite_fullTDepthOneSet`, `algoDecideTDepth`, `algoDecideTDepth_complete`, `algoMinTDepth_zero_exact` | Proved |
| Section 5 T-depth complexity (L789, Table 1 L261) | — | Omitted (depends on refuted Fact A.3) |
| Fact A.1 (L858–861) | `fact_cliffConj_circuit`, `fact_cliffConj` | Proved |
| Lemma A.1 (L913–919) | `lem_composeTensor_le`, `lem_composeTensor_strict_lt`, `lem_composeTensor_strict_lt_counterexample` | Proved + sharp strictness + counterexample |
| Lemma A.2 (L921–927) | `lem_mult2_le`, `lem_mult2_strict_lt`, `lem_mult2_strict_lt_counterexample` | Proved + sharp strictness + counterexample |
| Definition A.1 (L943–962) | `IsValidCliffordChoice`, `exists_validCliffordChoice`, `constructiveVn` | Defined + non-vacuity |
| Theorem A.1 (L965–968) | `thm_claim_dense_fullTDepthOneSet` (on $\mathbb{V}_n^{\mathrm{full}}$); `claim_dense_constructiveVn_false` (on $\mathbb{V}_7^{\mathrm{constr}}$) | Proved on $\mathbb{V}_n^{\mathrm{full}}$; refuted on $\mathbb{V}_7^{\mathrm{constr}}$ |
| Fact A.3 (L970–975) | `fact_Vn_constructiveVn` (on $\mathbb{V}_n^{\mathrm{constr}}$); `fact_Vn_fullTDepthOneSet_false` (on $\mathbb{V}_7^{\mathrm{full}}$); `not_exists_tDepthOne_generating_set_card_le` | Proved on $\mathbb{V}_n^{\mathrm{constr}}$; refuted on $\mathbb{V}_7^{\mathrm{full}}$ |
| Appendix B gates (L983–1000) | `cRzGate`, `cRzGate_apply`, `givensGate`, `givensGate_apply` | Defined + verified |
