# Information leak and incompatibility of physical context: A modified approach (`arXiv:2102.07732v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the finite-dimensional quantum information-leak and context-incompatibility theory developed by Arindam Mitra, Gautam Sharma, and Sibasish Ghosh (`arXiv:2102.07732v3`).

## Source & Attribution

- **Title**: *Information leak and incompatibility of physical context: A modified approach*
- **Author(s)**: Arindam Mitra, Gautam Sharma, Sibasish Ghosh
- **Copyright**: Copyright © 2021 Arindam Mitra, Gautam Sharma, Sibasish Ghosh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.07732 (`arXiv:2102.07732v3`); DOI: https://doi.org/10.1103/PhysRevA.104.032225; Phys. Rev. A 104, 032225 (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) below are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized target**: All compiled definitions, intermediate arguments, theorems, examples, and analytic Figure 1 curve calculations in Sections II–IV of `arXiv:2102.07732v3` (`Physical_context.tex`; the external graphic `Plot.pdf` itself is not included in this repository).
- **Statement discrepancies and Conjecture 1**: Four mathematical discrepancies in `Physical_context.tex` (non-uniqueness of Holevo-maximizing instruments for general POVMs, omitted outcome-probability weights in the conditional-entropy expansion of memory-assisted modified IPC, an extra depolarizing mix in the intermediate marginal $\sigma_A$ of Example 2, and non-single-valuedness of leakage difference in concurrence on $[1/2, p_*]$ alongside a counterexample to the general formulation of Conjecture 1) are proved via explicit compiling counterexamples with verified sharp formulations, and a fifth note records the analytic endpoint values at $p = 1$ (in bits) relevant to the Figure 1 normalization caption; see [Formalization Notes](#formalization-notes).

## Module Map

### Paper Modules (`namespace Papers.arxiv_2102_07732`)

| Module | Sections Covered | Highlights |
| :--- | :--- | :--- |
| [`Papers/arxiv_2102_07732.lean`](Papers/arxiv_2102_07732/) | Umbrella export | Re-exports all paper modules. |
| [`OldContext.lean`](Papers/arxiv_2102_07732/OldContext.lean) | Sec. II.C, II.E, III.A | Theorem 1 parent-channel characterization (`parentChannel_characterization`), Angelo information content, original IPC vanishing for commuting rank-1 sharp observables, and depolarizing-channel negativity (`generalizedOldIPC_depolarizingChannel_nonpos`, `exists_compatibleInstrument_generalizedOldIPC_lt_zero`). |
| [`InformationLeak.lean`](Papers/arxiv_2102_07732/InformationLeak.lean) | Sec. III.B | Outcome probabilities and totalization-guarded conditional states, instrument & post-channel Holevo quantities, modified information leak nonnegativity (`modifiedInfoLeak_nonneg`), and Alice/Eve Naimark parent-instrument optimality (`modifiedInfoLeak_naimarkParentInstrument_le`, `instrumentHolevo_le_naimarkParentInstrument`, `optimalInfoLeak_le`). |
| [`ModifiedIPC.lean`](Papers/arxiv_2102_07732/ModifiedIPC.lean) | Sec. III.C–D, Ex. 1 | Constrained maximum Holevo attainment by compactness in Choi space (`exists_max_compatibleInstruments`), `modifiedIPC`, `sharpModifiedIPC`, rank-1 sharp Eq. (26) (`sharpModifiedIPC_eq_sub_oldIPC`), commuting vanishing, non-uniqueness counterexample (`exists_nonunique_maximizer_modifiedInfoLeak`), and QKD Example 1 (`example1OldAvg_eq_zero`, `example1ModifiedAvg_eq`, `example1ModifiedAvg_le`). |
| [`MemoryContext.lean`](Papers/arxiv_2102_07732/MemoryContext.lean) | Sec. IV | Memory-assisted original IPC (`oldIPCMemory`) and coherent-info increase (`oldIPC_le_oldIPCMemory`), product-state factorization (`memCondState₁_eq_kronecker_of_pos`), nonnegativity & weighted repair (`modifiedIPCMemory_eq`), unweighted counterexamples (`exists_unweighted_memory_incompatibility_ne`), memory monotonicity (`modifiedIPCMemory_le_sharpModifiedIPC`), and duality (`oldIPC_sub_oldIPCMemory_eq_neg_modified`). |
| [`MemoryExample.lean`](Papers/arxiv_2102_07732/MemoryExample.lean) | Sec. IV Ex. 2, Fig. 1, Conj. 1 | General Example 2 marginals and Eq. (35) (`leakageDiff_example2State`), $\sigma_A$ discrepancy counterexample, $\sigma_y$-eigenbasis closed forms (`leakageDiff_example2YState_eq`, `quantumMutualInformation_example2YState_eq`, `woottersConcurrence_example2YState_eq`), threshold $p_* = (\sqrt{7}-1)/3$, monotonicity & Figure 1 endpoint/concurrence notes (`plot_not_normalized`, `leakageDiff_not_function_of_concurrence`), disproof of Conjecture 1 (`not_memoryCorrelationLeakageConjecture`), and family-restricted monotonicity (`example2_leakage_antitone_in_mutualInfo`). |

### Shared Library Foundations

The paper formalization builds directly on reusable quantum-information modules in `PaperLib.InformationTheory.QuantumEntropy`:
`QuantumChannel`, `QuantumInstrument`, `ParentChannel` (Heinosaari–Miyadera parent-channel factorization, Naimark dilation, Choi-space compactness), `DataProcessingExtra` (Lindblad–Uhlmann data processing inequality for `Matrix.relativeEntropy`, Kronecker additivity and continuity of `Matrix.vonNeumannEntropy`), and `Holevo` (classical-quantum states, Holevo DPI, tripartite quantum conditional mutual information).

## Formalization Notes

All notes below concern compiled statements in `Physical_context.tex` of `arXiv:2102.07732v3`. Items 1–3 and 5 are each backed by a compiling formal counterexample and a verified sharp formulation proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); Item 4 formally verifies the unnormalized analytic endpoint values at $p = 1$ in bits relevant to the Figure 1 caption (the external figure file `Plot.pdf` is not bundled with this repository).

### 1. Non-Uniqueness of Holevo-Maximizing Instruments in General Contexts

- **Compiled location**: Section III.C, Eqs. (22)–(24) and Definition 2 (`Physical_context.tex:309–327`, `arXiv:2102.07732v3`).
- **Source statement**: Defines $\mathfrak{I}(\mathbb{C}) = I^H_c(\rho, \mathcal{I}_{\mathbb{X}, \max}^{\mathcal{H}}, \mathcal{I}_{\mathbb{Y}})$, referring to $\mathcal{I}_{\mathbb{X}, \max}^{\mathcal{H}}$ as *"the $\mathbb{X}$-compatible instrument that maximizes $\chi(\rho, \mathcal{I}_{\mathbb{X}}^{\mathcal{H}})$."*
- **Discrepancy**: The compatible instrument maximizing $\chi(\rho, \Phi)$ over $\mathcal{J}_{\mathbb{X}}^{\mathcal{H}'}$ need not be unique, and distinct maximizers can induce different values of the resulting modified information leak $I^H_c(\rho, \Phi, \mathcal{I}_{\mathbb{Y}})$.
- **Formal counterexample (`ModifiedIPC.lean`)**: `Papers.arxiv_2102_07732.exists_nonunique_maximizer_modifiedInfoLeak`. Taking $\rho = \tfrac{1}{2}\Id_2$ and $\mathbb{X} = \mathbb{Y} = \sigma_z$ (`pauliZPOVM`), both the Lüders instrument $\Phi_1 = \mathrm{luedersInstrument}(\sigma_z)$ and its Hadamard-rotated post-processing $\Phi_2$ belong to `compatibleInstruments (Fin 2) pauliZPOVM` and attain the constrained maximum `constrainedMaxHolevo (Fin 2) ρ pauliZPOVM = Real.log 2`, yet `modifiedInfoLeak Φ₁ (luedersInstrument pauliZPOVM) ρ = 0` whereas `modifiedInfoLeak Φ₂ (luedersInstrument pauliZPOVM) ρ = Real.log 2`.
- **Sharp formulation**: Fix a canonical maximizer (for sharp $X$ on the same Hilbert space, `luedersInstrument X` is proved optimal in `constrainedMaxHolevo_of_isSharpObservable`), or optimize/quantify explicitly over all maximizers.

### 2. Omitted Probability Weights in Memory-Assisted Modified IPC

- **Compiled location**: Section IV, Eq. (31) lines 3–4 (`Physical_context.tex:407–412`, `arXiv:2102.07732v3`).
- **Source statement**: Expands $\mathfrak{I}^{mem}(\mathbb{C}) = S(\rho_{AM}) - S(\rho_{A'M}) - \sum_x S(\rho^x_{AM}) + \sum_x S(\rho^x_{A'M}) = S(\rho_{AM}) - S(\rho_{A'M}) + \sum_x S(\rho^x_{A'})$.
- **Discrepancy**: For $\rho_{CAM} = \sum_x p_x \ket{x}\bra{x} \otimes \rho^x_{AM}$, block-diagonal entropy yields $S(\rho_{CAM}) = H(p) + \sum_x p_x S(\rho^x_{AM})$, so the conditional entropy terms must be weighted by the outcome probabilities $p_x$. Omitting $p_x$ leaves an unweighted sum that differs from `modifiedIPCMemory`.
- **Formal counterexamples (`MemoryContext.lean`)**: `Papers.arxiv_2102_07732.exists_unweighted_memory_condState_ne` (Eq. (31), line 3) and `Papers.arxiv_2102_07732.exists_unweighted_memory_incompatibility_ne` (Eq. (31), line 4). On $\sigma_{in,M} = (\tfrac{1}{2}\Id_2) \otimes (\tfrac{1}{2}\Id_2)$ with $X = S_z$ and $Y = S_x$, the unweighted expressions equal $2\ln 2$ while `modifiedIPCMemory` equals $\ln 2$.
- **Sharp repair**: `Papers.arxiv_2102_07732.modifiedIPCMemory_eq` proves the weighted identity $\mathfrak{I}^{mem}(\mathbb{C}) = S(\rho_{AM}) - S(\rho_{A'M}) + \sum_x p_x S(\mathcal{N}_Y(X_x))$, which implies Eq. (32) (`Physical_context.tex:416–419`, `sharpModifiedIPC_sub_modifiedIPCMemory_eq`).

### 3. Post-$S_z$ Marginal $\sigma_A$ in Example 2

- **Compiled location**: Section IV, Example 2 (`Physical_context.tex:431–432`, `arXiv:2102.07732v3`).
- **Source statement**: After setting $\sigma_{in,M} = p\ket{\psi_{in,M}}\bra{\psi_{in,M}} + \frac{1-p}{4}\Id_4$, $p'_i = \tr[(\ket{i}\bra{i} \otimes \Id)\sigma_{in,M}]$, and $\sigma^i_{AM} = \ket{i}\bra{i} \otimes [p\ket{\phi'_i}\bra{\phi'_i} + \frac{1-p}{2p'_i}\frac{\Id}{2}]$, the text states $\sigma_A = \tr_M \sigma_{AM} = p\sum_i p'_i \ket{i}\bra{i} + (1 - p)\frac{\Id}{2}$.
- **Discrepancy**: In `Physical_context.tex:431`, the intermediate formula for $\sigma^i_{AM}$ omits the factor $p_i / p'_i$ on the first term $p\ket{\phi'_i}\bra{\phi'_i}$ (so $\tr(\sigma^i_{AM}) = p + \frac{1-p}{2p'_i} \neq 1$ unless $p'_i = 1/2$), and this propagates into line 432's $\sigma_A$. Because the $(1-p)/2$ mixing weight is already incorporated into $p'_i$, tracing out $M$ from $\sigma_{AM} = \sum_i p'_i \sigma^i_{AM}$ yields $\sigma_A = \sum_i p'_i \ket{i}\bra{i}$ directly; applying $p(\cdot) + (1-p)\frac{\Id}{2}$ a second time changes the diagonal entries.
- **Formal counterexample (`MemoryExample.lean`)**: `Papers.arxiv_2102_07732.exists_example2_sigmaA_discrepancy`. For $U_A = U_M = \Id_2$, $p = 1/2$, $\alpha' = 1$, $\beta' = 0$, the true $(0,0)$ entry of $\tr_M[\sigma_{AM}]$ is $3/4$, whereas the source formula evaluates to $5/8$.
- **Sharp repair**: `Papers.arxiv_2102_07732.partialTraceRight_memPostState₁_pauliZPOVM` proves $\sigma_A = \sum_i p'_i \ket{i}\bra{i}$. In the subsequent $\sigma_y$-eigenbasis specialization ($\alpha = 1/4$, $\beta = 3/4$), $p'_0 = p'_1 = 1/2$, so $\sigma_A = \Id_2 / 2$ holds as used in Eq. (35) (`Physical_context.tex:434–441`).

### 4. Figure 1 Normalization Caption and Analytic Endpoint Values

- **Compiled location**: Section IV, Figure 1 caption (`Physical_context.tex:444–447`, `arXiv:2102.07732v3`).
- **Source statement**: *"All quantities are normalized i.e., all of them have been divided by their maximum values."*
- **Note**: The external figure file `Plot.pdf` is not bundled with this repository, so Lean does not verify the rendered graphic itself. Formally, the unnormalized analytic curves on $[1/2, 1]$ (with entropies measured in bits, i.e., divided by $\ln 2$) do not attain $1$ at their $p = 1$ maxima: initial mutual information exceeds $1$ while concurrence and leakage difference both remain strictly below $1$.
- **Formal verification (`MemoryExample.lean`)**: `Papers.arxiv_2102_07732.plot_not_normalized` formally verifies only these unnormalized analytic endpoint values at $p = 1$ in bits: `example2InitMutualInfoClosed 1 / Real.log 2 > 1` ($2 H_2(1/4) \approx 1.6226$), `example2ConcurrenceClosed 1 < 1` ($\sqrt{3}/2 \approx 0.8660$), and `example2LeakageDiffClosed 1 / Real.log 2 < 1` ($H_2(1/4) \approx 0.8113$).
- **Clarification**: If Figure 1 plots the unnormalized analytic quantities (in bits), the caption should describe them as unnormalized; if normalized curves are intended, each quantity should be divided by its maximum value on $[1/2, 1]$.

### 5. Non-Single-Valuedness in Concurrence and General Form of Conjecture 1

- **Compiled location**: Section IV, Example 2 discussion (`Physical_context.tex:448`) and Conjecture 1 (`Physical_context.tex:451–453`, `arXiv:2102.07732v3`).
- **Source statements**:
  1. Example 2 states *"the information leakage difference is a monotonically increasing function of both concurrence and mutual information in the state $\sigma_{in,M}$."*
  2. Conjecture 1 states *"With increment of correlation between the memory and the input state, information leakage monotonically decreases."*
- **Discrepancies**:
  1. On the separable region $[1/2, p_*]$ with exact threshold $p_* = (\sqrt{7}-1)/3 \approx 0.54858$, Wootters concurrence vanishes identically (`example2ConcurrenceClosed p = 0`), while `example2LeakageDiffClosed` strictly increases from $0$ at $p = 1/2$ to a positive value at $p_*$. Thus the leakage difference is not a single-valued function of concurrence over $[1/2, 1]$.
  2. When interpreted across arbitrary bipartite memory states $\sigma_1, \sigma_2$ sharing the same fixed input marginal $\sigma_{in} = \tr_M[\sigma_k]$ with correlation measured by initial quantum mutual information $I(A:M)_{\sigma_k}$, Conjecture 1 does not hold generally because the alignment between memory correlations and the measurement bases $(X, Y)$ affects leakage independently of $I(A:M)$.
- **Formal disproofs (`MemoryExample.lean`)**:
  - `Papers.arxiv_2102_07732.leakageDiff_not_function_of_concurrence` proves `¬ ∃ f : ℝ → ℝ, ∀ p ∈ Set.Icc (2⁻¹ : ℝ) 1, example2LeakageDiffClosed p = f (example2ConcurrenceClosed p)`.
  - `Papers.arxiv_2102_07732.not_memoryCorrelationLeakageConjecture` refutes `MemoryCorrelationLeakageConjecture` using $\sigma_{in} = \tfrac{1}{2}\Id_2$, $X = \sigma_z$, $Y = \sigma_x$, $\sigma_2 = \tfrac{1}{2}(\ket{+}\bra{+} \otimes \ket{0}\bra{0} + \ket{-}\bra{-} \otimes \ket{1}\bra{1})$ ($I(A:M)_{\sigma_2} = \ln 2$, $\mathfrak{I}^{mem}(\sigma_2) = \ln 2$), and $\sigma_1 = \tfrac{3}{4}\cdot\tfrac{1}{2}(\ket{00}\bra{00}+\ket{11}\bra{11}) + \tfrac{1}{4}(\tfrac{1}{2}\Id_2 \otimes \tfrac{1}{2}\Id_2)$ ($I(A:M)_{\sigma_1} = \ln 2 - H_2(7/8) < \ln 2$, yet $\mathfrak{I}^{mem}(\sigma_1) = H_2(7/8) < \ln 2$).
- **Sharp repairs**:
  1. Functional monotonicity with respect to concurrence holds strictly on the entangled interval $[p_*, 1]$ (`strictMonoOn_example2ConcurrenceClosed_threshold`, `strictMonoOn_example2LeakageDiffClosed`), while functional monotonicity with respect to initial mutual information holds on the full interval $[1/2, 1]$.
  2. `Papers.arxiv_2102_07732.example2_leakage_antitone_in_mutualInfo` establishes the valid family-restricted version of Conjecture 1 along the $\sigma_y$-eigenbasis interpolation family `example2YState p` for $p \in [1/2, 1]$.
