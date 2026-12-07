# Invariant Curves for Degenerate Hyperbolic Maps of the Plane (`arXiv:2108.04887`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Charles Fefferman, *Invariant Curves for Degenerate Hyperbolic Maps of
the Plane* (`arXiv:2108.04887`, `main1.tex`), verified without
`sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) over `Mathlib`
and `TauCeti`.

## Formalization Notes

1. **Continuity at `x = 0` in Assertion 9 (``) and Theorem 1.1 (III) (``)**
   - **Compiled location**: `main1.tex`, Section 2.6, Assertion 9
     (``, lines 1246–1258) and Section 1, Theorem 1.1 (III) (``,
     line 153).
   - **Note**: The compiled statement of Assertion 9 assumes that
     $\tilde{F} : [0, \tilde{\delta}] \to \mathbb{R}$ satisfies
     $x^{-2/3}\tilde{F}(x) \to 0$ as $x \to 0^+$ and backward invariance
     $\forall \bar{x} \in [0, \tilde{\delta}], \exists \hat{x} \in [0, \bar{x}],\, (\bar{x}, \tilde{F}(\bar{x})) = \Phi(\hat{x}, \tilde{F}(\hat{x}))$,
     without assuming continuity of $\tilde{F}$ at $x = 0$, and concludes that
     $\tilde{F} = F_N$ on the closed interval $[0, \delta]$ for some $\delta > 0$ (and likewise
     Theorem 1.1 (III) concludes $\tilde{F} = F$ on $[0, \delta^{\#}]$). The proof in Section 2.6
     (line 1321) establishes $\tilde{F}(x_0) = 0$ for all sufficiently small positive $x_0 > 0$,
     which does not constrain the value $\tilde{F}(0)$ if $\tilde{F}$ is discontinuous at $0$.
   - **Counterexample**: In `Papers/arxiv_2108_04887/Uniqueness.lean`
     (`Papers.arxiv_2108_04887.assertion9_zero_counterexample`), consider the planar map
     $$\Phi(x, y) = (x + x^2,\, -y + x y + 2 y^3)$$
     ($\mu = 0, \lambda = 1$, smooth on $U = \mathbb{R}^2$) and the function
     $$\tilde{F}(x) = \begin{cases} 1 & \text{if } x = 0, \\ 0 & \text{if } x > 0 \end{cases}$$
     on $[0, 1]$. Then $x^{-2/3}\tilde{F}(x) = 0 \to 0$ as $x \to 0^+$; for $\bar{x} = 0$ we have
     $(0, \tilde{F}(0)) = (0, 1) = \Phi(0, 1)$ with $\hat{x} = 0$, while for every
     $\bar{x} \in (0, 1]$ the unique $\hat{x} \in (0, \bar{x}]$ solving $\hat{x} + \hat{x}^2 = \bar{x}$
     satisfies $(\bar{x}, \tilde{F}(\bar{x})) = (\bar{x}, 0) = \Phi(\hat{x}, \tilde{F}(\hat{x}))$
     (moreover, $B((0, 0), 1/2) \cap \Phi^{-1}(\mathrm{graph}(\tilde{F}|_{[0, 1/4]})) \subset \mathrm{graph}(\tilde{F}|_{[0, 1/4]})$).
     However, $|F_N(x)| \le C_N x^3$ forces $F_N(0) = 0 \ne 1 = \tilde{F}(0)$, so
     $\tilde{F} = F_N$ fails on $[0, \delta]$ for every $\delta > 0$.
   - **Resolution**: `Papers.arxiv_2108_04887.assertion9_pos` proves the unamended uniqueness
     statement on the half-open interval $(0, \delta]$, while
     `Papers.arxiv_2108_04887.assertion9`, `Papers.arxiv_2108_04887.assertion9_localPreimage`,
     and `Papers.arxiv_2108_04887.theorem_1_1` (III) establish equality on $[0, \delta]$ (resp.
     $[0, \delta^{\#}]$) under the continuity hypothesis `ContinuousWithinAt F̃ (Icc 0 δ̃) 0`.

## Source & Attribution

- **Title**: *Invariant Curves for Degenerate Hyperbolic Maps of the Plane*
- **Author(s)**: Charles Fefferman
- **Copyright**: Copyright © 2021 Charles Fefferman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.04887 (`arXiv:2108.04887v2`); arXiv math.DS (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all definitions, intermediate lemmas/assertions, and main theorems across
  Sections 1 and 2.1–2.7 of `main1.tex`:
  - Degenerate hyperbolic planar maps of the form `(2)` (`IsDegenerateHyperbolic`) and normal forms
    of arbitrary order `N` (`IsNormalForm`), together with third-order Hadamard factorization and
    iterated polynomial shear conjugacy (Section 2.1).
  - First-order and higher-order curve-bound preservation along forward graph images
    (Assertions 1–5, Section 2.2).
  - Weighted shadowing inequality and orbit iteration (Lemma 1.2, Section 2.3).
  - Approximate invariance of iterated horizontal segments and Arzelà–Ascoli passage to the limit
    (Assertions 6–8, Sections 2.4–2.5).
  - Straightened-coordinate Taylor estimates and local uniqueness among curves continuous at `0`
    with `x ^ (-2/3) * F̃(x) → 0` as `x → 0⁺` (Assertion 9, Section 2.6; see
    `## Formalization Notes` for the `x = 0` continuity note and counterexample).
  - Smoothness bootstrap (`C^∞`) and existence, invariance, cubic tangency, and uniqueness of the
    unstable invariant curve (Theorem 1.1, Section 1 and Section 2.7), together with an explicit
    instantiation on the quadratic model map `modelMap μ lam`.
- **Appendix**: The Appendix (supplied by I. Baldomà, E. Fontich, and M. Pau) sketches an
  alternative deduction of Theorem 1.1 from Theorem 2.1 of Baldomà–Fontich–de la Llave–Pau (2007);
  this formalization establishes Theorem 1.1 directly and unconditionally from first principles
  via Sections 2.1–2.7.

## Module Map

| Module | Source Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2108_04887.lean` | Umbrella | Re-exports all eight submodules below |
| `Papers/arxiv_2108_04887/Defs.lean` | Sec. 1 `(2)`, Sec. 2.1 | `IsDegenerateHyperbolic`, `IsNormalForm`, `graphOn`, `modelMap`, `isNormalForm_three_of_isDegenerateHyperbolic`, `normalForm_step`, `exists_poly_conjugacy_normalForm` |
| `Papers/arxiv_2108_04887/Shadowing.lean` | Sec. 1 Lem. 1.2, Sec. 2.3 | `shadowDist`, `shadowing_lemma`, `shadowing_iterate` |
| `Papers/arxiv_2108_04887/CurveBounds.lean` | Sec. 2.2 (Assertions 1–3) | `SatisfiesCurveBounds`, `assertion1`, `assertion2`, `exists_smooth_graph_image`, `assertion3` |
| `Papers/arxiv_2108_04887/HigherCurveBounds.lean` | Sec. 2.2 (Assertions 4–5) | `assertion4`, `assertion5` |
| `Papers/arxiv_2108_04887/ApproxLimit.lean` | Sec. 2.4–2.5 (Assertions 6–8) | `assertion6`, `assertion7`, `assertion8` |
| `Papers/arxiv_2108_04887/ShiftedEstimates.lean` | Sec. 2.6 (Taylor estimates) | `derivWithin_quadratic_bound`, `shifted_map_estimates` |
| `Papers/arxiv_2108_04887/Uniqueness.lean` | Sec. 2.6 (Assertion 9) | `assertion9_pos`, `assertion9`, `assertion9_localPreimage`, `assertion9_zero_counterexample` |
| `Papers/arxiv_2108_04887/MainTheorem.lean` | Sec. 1 Thm. 1.1, Sec. 2.7 | `theorem_1_1`, `exists_invariant_curve_modelMap` |
