# *SIS/R model on Bi-Uniform Hypergraph* (`arXiv:2112.15427v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Rohan Nuckchady's *SIS/R model on Bi-Uniform Hypergraph* (`arXiv:2112.15427v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *SIS/R model on Bi-Uniform Hypergraph*
- **Author(s)**: Rohan Nuckchady
- **Copyright**: Copyright © 2021 Rohan Nuckchady (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.15427 (`arXiv:2112.15427v1`); arXiv q-bio.PE (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable mathematical definition, construction, exact continuous-time Markov chain model, theorem, and structural identity in `Paperarxiv.tex` (`arXiv:2112.15427v1`) is formalized under standard Lean axioms. Minor statement discrepancies in display equations and prose remarks are repaired in the main modules and documented alongside formal counterexamples in [Formalization Notes](#formalization-notes). The stochastic simulation curves and qualitative commentary in the *Results* and *Discussion* sections (Figures 1–7) are empirical visualizations and carry no additional formal theorem statements beyond the incidence-matrix transition equations, mean-field ODE closure, and steady-state analysis formalized in `BiUniformMeanField.lean` and `Errata.lean`.

## Module Map

| Module | Summary | Source Correspondence |
| :--- | :--- | :--- |
| [`Papers.arxiv_2112_15427.Defs`](Papers/arxiv_2112_15427/Defs.lean) | Node states `{S, I}` and `{S, I, D}`, 2-uniform graph recovery, Poisson jump probabilities, hyperedge infection weights, `S^k` and `R^k` partitions with exact cardinalities, expectations, and Kolmogorov semigroup bridges | Definitions 1–4, 6 (`Paperarxiv.tex:35-56, 132-133`) |
| [`Papers.arxiv_2112_15427.SISModel`](Papers/arxiv_2112_15427/SISModel.lean) | Exact hypergraph SIS CTMC generator `Q`, forward matrix `P = Qᵀ`, block tridiagonal decomposition (`A^k`, `B^k`, `C^k`), and Theorem 5 (`d[S]/dt`, `d[I]/dt`) with a `Fin 3` witness | Exact SIS description and Theorem 5 (`Paperarxiv.tex:50-127`) |
| [`Papers.arxiv_2112_15427.SISRModel`](Papers/arxiv_2112_15427/SISRModel.lean) | Exact hypergraph SISR CTMC generator, `S^k` blocks (`A_1^k`, `B_1^k`, `C_1^k`), `R^k` blocks (`M^k`, `N^k`, `L^k`), Theorem 6 (`d[I]/dt`, `d[S]/dt`, `d[D]/dt`), SIS/SIR limits, and a `Fin 3` witness | Exact SISR description, Definition 7, and Theorem 6 (`Paperarxiv.tex:128-207`) |
| [`Papers.arxiv_2112_15427.BiUniformMeanField`](Papers/arxiv_2112_15427/BiUniformMeanField.lean) | Bi-uniform hypergraphs via disjoint uniform `Finpartition`s, `arctan` rate, incidence matrix `J` identities, homogeneous-edge mean-field closure with covariance and Dirac exactness, closed 3D ODE equilibria, and a `Fin 6` witness | Simulation Methods and mean-field closure (`Paperarxiv.tex:208-241`) |
| [`Papers.arxiv_2112_15427.Errata`](Papers/arxiv_2112_15427/Errata.lean) | Counterexamples and verified repairs for statement discrepancies in Definition 3, `B^k_{ii}`, `N^k`, simulation deactivation threshold, and steady-state characterization | `Paperarxiv.tex:46, 95, 160, 178, 236, 240` |
| [`Papers.arxiv_2112_15427`](Papers/arxiv_2112_15427/) | Root re-export module | Full paper |

## Formalization Notes

All formalizable mathematical definitions and theorems (Theorems 5 and 6, bi-uniform hypergraph decompositions, incidence-matrix identities, and closed mean-field ODE properties) in `Paperarxiv.tex` (`arXiv:2112.15427v1`) hold after accounting for five minor presentation discrepancies in display formulas and prose remarks. Formal counterexamples and verified repairs under standard Lean axioms are collected in [`Errata.lean`](Papers/arxiv_2112_15427/Errata.lean).

1. **Missing `τ` scalar factor in Definition 3 display (`Paperarxiv.tex:44-46`, `arXiv:2112.15427v1`)**
   - *Source*: Line 44 states that each hyperedge contributes `f(n) τ`, and lines 77, 120, and 236 multiply the edge sum by `τ`, whereas the display equation at line 46 prints `r_S = ∑_{h ∈ H_S} f(n_h)`.
   - *Formalization*: `Papers.arxiv_2112_15427.erratum_def3_missing_tau` exhibits `τ = 2` on `fin3Hypergraph` where the unscaled sum differs from `sisNodeInfectionRate`, while `Papers.arxiv_2112_15427.def3_rate_repaired` and `sisNodeInfectionRate` include the factor `τ`.

2. **SIS diagonal block `B^k_{ii}` formula (`Paperarxiv.tex:93-95`, `arXiv:2112.15427v1`)**
   - *Source*: Line 95 writes `B_{ij}^k = N_{SI} - γ(k + 1)` on the diagonal (`i = j`), omitting the minus sign and `τ` factor on `N_{SI}` and using `k + 1` instead of `k` (whereas line 108 and line 120 use `(e_{k-1} C^{k-1})_i = γ k` and `(e_{k+1} A^{k+1})_i = τ N_{SI}`).
   - *Formalization*: `Papers.arxiv_2112_15427.erratum_sisBlockB_diag` verifies on `fin3Hypergraph` (`k = 1`, `τ = γ = 1`) that `N_{SI} - γ(k + 1)` disagrees with `sisBlockB` and violates column-sum cancellation, while `Papers.arxiv_2112_15427.sisBlockB_repaired_colSum` establishes `B^k_{ii} = -τ N_{SI} - γ k` and `e_{k+1} A^{k+1} + e_k B^k + e_{k-1} C^{k-1} = 0`.

3. **Deactivation compartment typo in Definition 7 and off-diagonal entries of `N^k` (`Paperarxiv.tex:137, 160, 178`, `arXiv:2112.15427v1`)**
   - *Source*: Line 137 refers to deactivation as a process "between `S` and `D`", whereas line 134, line 149, and Theorem 6 describe `I → D` transitions. Because `I → D` preserves the susceptible count `k`, these transitions stay within `R^k` as off-diagonal entries of `N^k` (rate `β`), so line 160 ("determined as in the case of the SIS model") and line 178 (`N^k_{ii} = (e_k N^k)_i`) omit the off-diagonal deactivation sum `+β N_I`.
   - *Formalization*: `Papers.arxiv_2112_15427.sisrRate` models `I → D` deactivation faithfully, `Papers.arxiv_2112_15427.erratum_sisrBlockN_diag_ne_colSum` and `Papers.arxiv_2112_15427.erratum_sisrBlockN_fin3_witness` prove `N^k_{jj} ≠ (e_k N^k)_j` whenever `β ≠ 0` and `N_I > 0`, and `Papers.arxiv_2112_15427.sisrBlockN_repaired_colSum` verifies the column-sum identity `(e_k N^k)_j = -(e_{k+1} M^{k+1})_j - (e_{k-1} L^{k-1})_j` used to prove Theorem 6.

4. **Sign typo in stochastic simulation deactivation threshold (`Paperarxiv.tex:236`, `arXiv:2112.15427v1`)**
   - *Source*: Line 236 tests `r_i < 2 - exp(-β δt) + exp(-γ δt)` together with `r_i > 1 - exp(-γ δt)` for `r_i ∈ (0, 1)`.
   - *Formalization*: `Papers.arxiv_2112_15427.erratum_deactivation_threshold_gt_one` proves `1 < 2 - exp(-β δt) + exp(-γ δt)` for all `β ≥ 0, δt ≥ 0, γ ∈ ℝ`, and `Papers.arxiv_2112_15427.deactivation_threshold_repaired` proves that replacing `+ exp(-γ δt)` by `- exp(-γ δt)` yields the exact deactivation probability `1 - exp(-β δt)`.

5. **Non-uniqueness of disease-free steady states (`Paperarxiv.tex:240`, `arXiv:2112.15427v1`)**
   - *Source*: Line 240 states that steady-state solutions of the SISR equations satisfy `[I] = 0, [S] = 0, [D] = N` whenever `β, γ > 0`.
   - *Formalization*: Under the standing convention `f(0) = 0` (satisfied by `arctanRate`), every state `(s, 0, N - s)` with `[I] = 0` is an equilibrium of the closed mean-field ODE (`Papers.arxiv_2112_15427.erratum_steadyState_meanField`, `sisrMeanFieldRHS_equilibrium_line`), and the all-susceptible Dirac mass `(N, 0, 0)` is stationary in the exact CTMC (`Papers.arxiv_2112_15427.erratum_steadyState_exact_ctmc`).
