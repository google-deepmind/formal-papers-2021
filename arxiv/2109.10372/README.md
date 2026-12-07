# Formalization of `arXiv:2109.10372v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Xenia Fisenko, Sotiris Konstantinou-Rizos, and Pavlos Xenitidis,
*A discrete Darboux--Lax scheme for integrable difference equations* (`arXiv:2109.10372v1`).

## Formalization Notes

Source: Xenia Fisenko, Sotiris Konstantinou-Rizos, and Pavlos Xenitidis, *A discrete Darboux--Lax scheme for integrable difference equations*, `arXiv:2109.10372v1` (`FKX_2021.tex`).

1. **Printed `+` signs in the first two Darboux-matrix determining equations (Subsection 4.1, lines 337–338)**
   - **Source location**: `FKX_2021.tex`, Subsection 4.1 (*The discrete Darboux--Lax scheme for the Adler--Yamilov system*), lines 337–338:
     ```latex
     c_1 (p_{10} + p_{00} (\alpha + p_{00} q_{10})) - c_2 (\tilde{p}_{10} + \tilde{p}_{00} (\alpha + \tilde{p}_{00} \tilde{q}_{10})) = g^{(4)}_{00} \tilde{p}_{00} - g^{(1)}_{00} p_{00},
     c_1 (p_{01} + p_{00} (\beta  + p_{00} q_{01})) - c_2 (\tilde{p}_{01} + \tilde{p}_{00} (\beta  + \tilde{p}_{00} \tilde{q}_{01})) = g^{(4)}_{00} \tilde{p}_{00} - g^{(1)}_{00} p_{00}.
     ```
   - **Note**: Expanding the `(1, 2)`-entry of the `\lambda^0` determining equation (`FKX_2021.tex`, line 328) and substituting `g^{(2)} = c_1 p - c_2 \tilde{p}` (line 321) and `(\mathcal{S} - 1)(g^{(1)}), (\mathcal{T} - 1)(g^{(1)})` (line 324) yields `-` signs before `p_{00}(\alpha + p_{00} q_{10})`, `\tilde{p}_{00}(\alpha + \tilde{p}_{00} \tilde{q}_{10})`, `p_{00}(\beta + p_{00} q_{01})`, and `\tilde{p}_{00}(\beta + \tilde{p}_{00} \tilde{q}_{01})` rather than the printed `+` signs:
     ```latex
     c_1 (p_{10} - p_{00} (\alpha + p_{00} q_{10})) - c_2 (\tilde{p}_{10} - \tilde{p}_{00} (\alpha + \tilde{p}_{00} \tilde{q}_{10})) = g^{(4)}_{00} \tilde{p}_{00} - g^{(1)}_{00} p_{00},
     c_1 (p_{01} - p_{00} (\beta  + p_{00} q_{01})) - c_2 (\tilde{p}_{01} - \tilde{p}_{00} (\beta  + \tilde{p}_{00} \tilde{q}_{01})) = g^{(4)}_{00} \tilde{p}_{00} - g^{(1)}_{00} p_{00}.
     ```
     Note that the specialized Case 1 and Case 2 formulas (lines 387–408) match the corrected `-` signs (`-c_2(\tilde{p}_{10} - \tilde{p}_{00}(\alpha + \tilde{p}_{00}\tilde{q}_{10})) = g^{(4)}_{00}\tilde{p}_{00} - g^{(1)}_{00}p_{00}` simplifies directly to `\tilde{p}_{10} = p_{00} + \frac{\alpha-\varepsilon}{1+\tilde{p}_{00}q_{10}}\tilde{p}_{00}`).
   - **Counterexample & formal verification**: `Papers.arxiv_2109_10372.ay_det_B_3a_printed_sign_counterexample` (`Papers/arxiv_2109_10372/AdlerYamilov.lean`) exhibits explicit Adler-Yamilov solutions `(p, q) = (0, 0)` and `(\tilde{p}, \tilde{q}) = (2^m, 0)` with parameters `(\alpha, \beta, \varepsilon) = (2, 3, 1)` over `\mathbb{R}` satisfying all linear-ansatz determining equations (`c_1 = 0, c_2 = 1, g^{(1)} = 1, g^{(4)} = 1`) for which both printed `+`-sign equations fail at `(0, 0)`, while `Papers.arxiv_2109_10372.ay_linear_darboux_coeff_equations` proves the corrected `-`-sign identities over any field `\mathbb{k}` with `2 \ne 0`.

2. **Generic spectral-parameter invertibility and rational nondegeneracy**
   - In Definition 3.1 (`DiscreteLaxPair.IsDarbouxTransform`), polynomial Darboux matrices such as the Case 1 and Case 2 Adler-Yamilov matrices `ayDarbouxB` and `ayDarbouxC` have determinant `\lambda + \varepsilon` (vanishing at `\lambda = -\varepsilon`), and the Adler-Yamilov Lax matrices have determinants `\lambda + \alpha` and `\lambda + \beta` (vanishing at `\lambda = -\alpha, -\beta`). Accordingly, `IsDarbouxTransform` requires the cleared-denominator Darboux covariance equations for all `\lambda \in \mathbb{k}` together with invertibility at all but finitely many spectral parameters (and at least one `\lambda`), matching the paper's generic spectral-parameter conventions and instantiating directly on both `ayDarbouxB` and `ayDarbouxC` in `AdlerYamilovBacklund.lean`.
   - In Definition 2.1 (`IsBacklundTransformation`), both forward and backward integrability (existence of integrated lattice solutions) and solution-preservation implications are required. Because the rational Adler-Yamilov system and its Case 1/2 auto-Bäcklund relations involve denominators `1 + p_{00} q_{11}`, `1 + \tilde{p}_{00} q_{10}`, `1 + \tilde{p}_{00} q_{01}`, `\alpha - \varepsilon - \tilde{p}_{00}(q_{00} - \tilde{q}_{10})`, and `\beta - \varepsilon - \tilde{p}_{00}(q_{00} - \tilde{q}_{01})`, those denominators are guarded explicitly via `IsAdlerYamilovNondeg`, `IsAYBacklund1Nondeg`, and `IsAYBacklund1InvNondeg`, with unconditional global real solutions proved for the Figure 3 and Figure 4 parameter regimes.

## Source & Attribution

- **Title**: *A discrete Darboux--Lax scheme for integrable difference equations*
- **Author(s)**: Xenia Fisenko, Sotiris Konstantinou-Rizos, Pavlos Xenitidis
- **Copyright**: Copyright © 2021 Xenia Fisenko, Sotiris Konstantinou-Rizos, Pavlos Xenitidis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.10372 (`arXiv:2109.10372v1`); DOI: https://doi.org/10.1016/j.chaos.2022.112059; arXiv nlin.SI (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, and derivations in Sections 1–4 of `FKX_2021.tex` (up to `\end{document}`) are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) over arbitrary fields `𝕜` (with `[NeZero (2 : 𝕜)]` where quadratic spectral-parameter coefficients are separated, and instantiated concretely on `ℝ` for the non-singular one-soliton and two-soliton parameter regimes).

## Module Map

- `Papers/arxiv_2109_10372/DiscreteDarbouxLax.lean`: lattice shift operators `𝒮` and `𝒯` on `ℤ × ℤ`, quad-graph systems, discrete matrix Lax pairs and zero-curvature compatibility, Bäcklund transformations (Definition 2.1, with integrability and solution preservation), discrete Darboux transformations (Definition 3.1, cleared-denominator covariance and generic spectral invertibility), fundamental-solution transport (Proposition 3.2), preservation of zero-curvature compatibility, constancy of determinant, linear Darboux ansatz, and Bianchi four-matrix permutability.
- `Papers/arxiv_2109_10372/AdlerYamilov.lean`: the Adler-Yamilov system, its `2 × 2` spectral Lax pair, equivalence between zero-curvature compatibility and the Adler-Yamilov equations, and spectral-parameter polynomial expansion of the linear Darboux determining equations.
- `Papers/arxiv_2109_10372/AdlerYamilovBacklund.lean`: Case 1 (`c₁ = 0, c₂ = 1`) Darboux matrix `ayDarbouxB`, Case 2 (`c₁ = 1, c₂ = 0`) Darboux matrix `ayDarbouxC`, instantiations of Section 3's Darboux framework (`IsDarbouxTransform`, `maps_fundamental_solutions`, `preserves_compatibility`, `det_const`), auto-Bäcklund transformation and rearranged inverse form, forward and converse preservation of Adler-Yamilov solutions, and nonlinear Bianchi superposition principle.
- `Papers/arxiv_2109_10372/AdlerYamilovSolitons.lean`: seed solution and its derivation from `(0, 0)`, Riccati linearization and potential, two-parameter one-soliton family, four-parameter two-soliton family via Bianchi superposition, and non-singular real realizations for Figures 3 and 4.
- `## Formalization Notes`: source discrepancy record for the printed `+` signs in Subsection 4.1 (lines 337–338) and spectral/nondegeneracy notes.
