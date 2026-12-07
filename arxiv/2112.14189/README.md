# Functional Equations for the Stochastic Exponential (`arXiv:2112.14189v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Functional Equations for the Stochastic Exponential*
- **Author(s)**: Beso Chikvinidze, Michael Mania, Revaz Tevzadze
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2112.14189v1 (`arXiv:2112.14189v1`); arXiv math.PR (submitted `2021-12-28`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

*Source scope note*: This formalization tracks `arXiv:2112.14189v1` (submitted `2021-12-28`), specifically the compiled body of `main.tex` (lines 1–806, ending at `\end{document}`; uncompiled trailing material on lines 808–826 is excluded).

## Scope & Verification

All definitions, lemmas, propositions, theorems, counterexamples, and remarks of the compiled paper are formalized **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms and zero `sorry`s, inside `namespace Papers.arxiv_2112_14189`.

## Formalization Notes

Four verified discrepancies in intermediate statements or proofs of the compiled source (`main.tex`, `arXiv:2112.14189v1`, submitted `2021-12-28`) are documented below, together with explicit counterexamples on canonical Wiener and semimartingale spaces and repaired statements:

1. **Theorem 1, measurable equivalence `(b') ↔ (c')` (`main.tex:307–315, 395–400`):**
   - *Source claim:* A measurable, strictly positive function $f : \mathbb{R}_+ \times \mathbb{R} \to (0, \infty)$ solves the Section 2 functional equation $f(\langle X \rangle_t, X_t)\,f(\langle Y \rangle_t, Y_t) = f(\langle X + Y \rangle_t, X_t + Y_t + \langle X, Y \rangle_t)$ on the elementary class $\mathcal{M}^W(I)$ (`(b')`) if and only if $f(u, v) = e^{c v - \frac{c}{2} u}$ almost everywhere with respect to 2D Lebesgue measure on $\mathbb{R}_+ \times \mathbb{R}$ for some $c \in \mathbb{R}$ (`(c')`).
   - *Discrepancy:* For any elementary Brownian integral $M_t = \int_0^t \mathbf{1}_{[a, b]}(s)\,dW_s \in \mathcal{M}^W(I)$, the quadratic variation $\langle M \rangle_t = \operatorname{Leb}([a, b] \cap [0, t])$ is deterministic, so $(\langle M \rangle_t, M_t)$ concentrates on a single vertical slice $\{u_0\} \times \mathbb{R}$ of 2D Lebesgue measure zero (and `(b')` also forces $f(0, 0) = 1$).
   - *Counterexample & repair:* Taking $f(u, v) = 2$ for $u = 1$ and $f(u, v) = 1$ otherwise gives a Borel-measurable strictly positive function equal to $e^{0 \cdot v - 0 \cdot u / 2} = 1$ 2D Lebesgue almost everywhere on $\mathbb{R}_+ \times \mathbb{R}$ that fails `(b')` (`Papers.arxiv_2112_14189.exists_counterexample_theorem_1_c'_not_b'`). The exact necessary and sufficient condition equivalent to `(b')` is `f 0 0 = 1` together with slicewise 1D Lebesgue almost-everywhere equality $f(u, \cdot) = e^{c \cdot - \frac{c}{2} u}$ for every $u > 0$, formalized in `Papers.arxiv_2112_14189.theorem_1_measurable_b'_to_c'`, `Papers.arxiv_2112_14189.theorem_1_measurable_c_repaired_to_b'`, and `Papers.arxiv_2112_14189.theorem_1_measurable_iff_repaired` (`Papers/arxiv_2112_14189/Section2.lean`).

2. **Lemma 1, intermediate proof identity (`main.tex:525`):**
   - *Source claim:* For $X = \ln f(t/2, W_{t/2})$ and $Y = \ln f(t/2, W_t - W_{t/2})$, line 525 writes $\ln f(t/2, W_{t/2}) - \ln f(t/2, W_t - W_{t/2}) = \ln f(t, 2W_{t/2} - W_t)$ $P$-a.s.
   - *Discrepancy:* For $f(u, v) = e^{c v - \frac{c}{2} u}$, the left-hand side equals $c(2W_{t/2} - W_t)$ whereas the right-hand side equals $c(2W_{t/2} - W_t) - \frac{c}{2} t$, differing everywhere by $\frac{c}{2} t$ when $c \neq 0$ and $t > 0$.
   - *Counterexample & formalization:* On canonical Wiener space `(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi)` with $f(u, v) = e^{v - u/2}$ ($c = 1$) at $t = 2$, the two sides differ everywhere by $1 \neq 0$ (`Papers.arxiv_2112_14189.exists_counterexample_lemma_1_proof_line_525` in `Papers/arxiv_2112_14189/Section3.lean`). Lemma 1 itself ($E|f(t, W_t)|^p < \infty$ for all $t \ge 0, p \in \mathbb{R}$) holds and is proved unconditionally via `theorem_1_measurable_b'_to_c'` in `Papers.arxiv_2112_14189.lemma_1`.

3. **Theorem 3, additivity domain in the forward proof (`main.tex:711–715`):**
   - *Source claim:* After deducing $h(t, X + Y) = h(t, X) + h(t, Y)$ for all $X, Y \in \mathcal{S}$, lines 711–715 conclude that $h(t, \omega + \omega') = h(t, \omega) + h(t, \omega')$ holds for all $\omega, \omega' \in C([0, T], \mathbb{R})$.
   - *Discrepancy:* By definition (`main.tex:218, 278`), every $X \in \mathcal{S}$ satisfies $X_0 = 0$ $P$-a.s., so the Theorem 3 functional equation $F(t, X)\,F(t, Y) = F(t, X + Y + \langle X, Y \rangle)$ constrains $h(t, \cdot)$ only on the closed hyperplane $C_0([0, T], \mathbb{R}) = \{\omega \in C([0, T], \mathbb{R}) \mid \omega(0) = 0\}$.
   - *Counterexample & repair:* Setting $h(t, \omega) = \omega(0)^2$ gives a continuous non-anticipative functional whose induced $F \equiv 1$ belongs to $\mathcal{C}$, agrees with $\exp(h(t, X - \frac{1}{2}\langle X \rangle))$ on $\mathcal{S}$, solves `SolvesNonAnticipativeEq`, and is additive on $C_0([0, T], \mathbb{R})$, yet fails additivity on $C([0, T], \mathbb{R})$ since $h(0, \mathbf{1} + \mathbf{1}) = 4 \neq 2 = h(0, \mathbf{1}) + h(0, \mathbf{1})$ (`Papers.arxiv_2112_14189.non_additive_classC_solution_witness` in `Papers/arxiv_2112_14189/Section4.lean`). Passing to the shifted functional $\tilde{h}(t, \omega) = h(t, \omega - \omega(0)\mathbf{1})$ restores additivity on all of $C([0, T], \mathbb{R})$ without changing $F$ on $\mathcal{S}$, establishing Theorem 3 in `Papers.arxiv_2112_14189.theorem_3_forward`, `Papers.arxiv_2112_14189.theorem_3_converse`, and `Papers.arxiv_2112_14189.theorem_3` (`Papers/arxiv_2112_14189/Section4Theorem3.lean`).

4. **Remark 2, kernel support cutoff and quantifier over `X ∈ 𝒮` (`main.tex:756–758`):**
   - *Source claim:* Remark 2 takes $\mathcal{K}(t, s) = v(t)$ where $v$ is not of finite variation and states that $F(t, X) = e^{v(t)(X_t - \frac{1}{2}\langle X \rangle_t)}$ is not a stochastic exponential for any $X \in \mathcal{S}$, noting that for $X = W$ the process $v(t)(W_t - \frac{1}{2}t)$ is not a semimartingale.
   - *Discrepancies & faithful formalization:* First, Theorem 3 requires $\mathcal{K}(t, s) = 0$ for $t \le s$, so producing $e^{v(t)(X_t - \frac{1}{2}\langle X \rangle_t)}$ from the Theorem 3 kernel representation $F(t, X) = \exp\!\left(\int_0^t \mathcal{K}(t, s)\,d(X_s - \frac{1}{2}\langle X \rangle_s)\right)$ requires the temporal cutoff $\mathcal{K}(t, s) = v(t)\mathbf{1}_{[0, t)}(s)$ (`Papers.arxiv_2112_14189.remark_2_kernel_in_classC`). Second, for the zero semimartingale $X = 0 \in \mathcal{S}$, $F(t, 0) = 1 = \mathcal{E}_t(0)$ is a stochastic exponential (`Papers.arxiv_2112_14189.zero_semimartingale_stochasticExp_witness` in `Papers/arxiv_2112_14189/Section4.lean`). For Brownian motion $X = W$ and any continuous $v$ failing bounded variation on some nondegenerate subinterval $[a, b] \subseteq (0, T]$, `Papers.arxiv_2112_14189.remark_2_not_semimartingale_of_not_bv`, `Papers.arxiv_2112_14189.remark_2_not_stochasticExp_of_not_bv`, and `Papers.arxiv_2112_14189.exists_gluedWiener_remark_2_witness` prove that $v(t)(W_t - \frac{1}{2}t)$ is not a continuous semimartingale and $F(\cdot, W)$ is not a stochastic exponential.

## Module Structure

### Paper Modules (`Papers.arxiv_2112_14189`)

- `Papers/arxiv_2112_14189.lean`: Top-level re-export umbrella.
- `Papers/arxiv_2112_14189/Semimartingale.lean`:
  - `IsLocalPredictableQuadVar`, `IsLocalCovariation`, uniqueness up to indistinguishability, and polarization (`IsLocalPredictableQuadVar.add_eq_indist`).
  - `IsContinuousSemimartingaleDecomp` (class $\mathcal{S}$ of continuous semimartingales vanishing at $0$), closure under continuous BV deterministic paths, Brownian motion, (local) Itô integrals, Itô processes, and sum-plus-covariation (`isContinuousSemimartingaleDecomp_add_covar`).
  - Elementary deterministic-indicator Brownian integrals $\mathcal{M}^W(I)$ (`detIccIntegrand`, `brownianIntegrable_detIcc`, `itoQuadVar_detIcc`, `itoIntegral_detIcc_ae_eq`) and concrete Wiener-space witness `exists_gluedWiener_semimartingale_witness`.
- `Papers/arxiv_2112_14189/Section2.lean`:
  - `SatisfiesLobSemimartingale` and `SatisfiesLobElementary` (the Section 2 multiplicative functional equation).
  - **Theorem 1 (continuous)**: `theorem_1_a_to_b`, `theorem_1_c_to_a`, `theorem_1_b_to_c`, `theorem_1_continuous_tfae`.
  - **Theorem 1 (measurable & repair)**: `theorem_1_measurable_b'_to_c'`, `exists_counterexample_theorem_1_c'_not_b'`, `theorem_1_measurable_c_repaired_to_b'`, `theorem_1_measurable_iff_repaired`.
  - **Single-Brownian counterexample & Proposition 1**: `singleBrownianCounterexample`, `singleBrownianCounterexample_eq_self`, `singleBrownianCounterexample_not_exp`, `singleBrownianCounterexample_not_satisfiesLobElementary`, and `proposition_1`.
- `Papers/arxiv_2112_14189/Section3.lean`:
  - **Lemma 1**: `lemma_1` (integrability of $|f(t, W_t)|^p$ for all $t \ge 0, p \in \mathbb{R}$) and `exists_counterexample_lemma_1_proof_line_525`.
  - **Proposition 2**: `proposition_2_i`, `proposition_2_ii`, `proposition_2`.
  - **Theorem 2**: `SatisfiesMartingaleChar`, `theorem_2_d_to_c` (backward heat PDE proof), `theorem_2_tfae`.
- `Papers/arxiv_2112_14189/Section4Bridge.lean`:
  - Non-anticipative path functionals (`pathToIcc`, `IsNonAnticipativeIcc`, `IsContinuousNonAnticipativeIcc`), finite-horizon Stieltjes dual pairings (`stieltjesPairingIcc`, `stieltjesPairingIccCLM`), class $\mathcal{C}$ (`evalNonAnticipativeExp`, `IsInClassC`, `SolvesNonAnticipativeEq`), kernel predicates (`IsKernelSolutionCondition`, `IsKernelSolutionRep`, `kernelFunctional`), and the pathwise-to-stochastic IBP bridge `stieltjesPairingIcc_localItoIntegral_ae_eq`.
- `Papers/arxiv_2112_14189/Section4Theorem3.lean`:
  - **Theorem 3**: `theorem_3_forward`, `theorem_3_converse`, `theorem_3`.
- `Papers/arxiv_2112_14189/Section4Remark1.lean`:
  - **Remark 1**: `remark_1_continuous_modification` (continuous and $\gamma$-Hölder modifications for $0 < \gamma < 1/2$ via Kolmogorov continuity).
- `Papers/arxiv_2112_14189/Section4Remark2.lean` & `Papers/arxiv_2112_14189/Section4.lean`:
  - **Remark 2**: `IsStochasticExponentialOn`, `remark_2_kernel_in_classC`, `remark2NonBVKernelFn`, `remark2NonBVKernelFn_continuous`, `remark2NonBVKernelFn_not_boundedVariationOn`, `remark_2_not_semimartingale_of_not_bv`, `remark_2_not_stochasticExp_of_not_bv`, `exists_gluedWiener_remark_2_witness`, and Section 4 witnesses (`non_additive_classC_solution_witness`, `zero_semimartingale_stochasticExp_witness`).

### Reusable Prerequisite Modules

- `PaperLib/Analysis/FunctionalEquation/AlmostAdditive.lean`: Erdős–de Bruijn almost-additive representation, measurable linear classification, and exponential/Pexider corollaries on $\mathbb{R}$.
- `PaperLib/Analysis/PDE/GaussianHeatFlow.lean`: Backward heat flow $u(t, x) = E[g(x + W_{T - t})]$ on $L^1(\mathcal{N}(0, T))$, interior $C^{1,2}$ regularity, and $\partial_t u + \frac{1}{2}\partial_{xx} u = 0$.
- `PaperLib/MeasureTheory/Measure/SignedStieltjesIBP.lean`: Cumulative distribution functions of finite signed Radon measures on $[0, T]$, non-anticipative support localization, and Lebesgue–Stieltjes integration by parts.
