# Robust Cell-Load Learning with a Small Sample Set

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, propositions, theorems, and
appendices of *Robust Cell-Load Learning with a Small Sample Set* (`arXiv:2103.11467v1`), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external
megatheorems or conditional conjecture hypotheses.

## Formalization Notes

The core results of `arXiv:2103.11467v1` (Lemma 1, Theorem 1, Theorem 2, Proposition 1, Fact 5,
Proposition 2, and the monotone-smoothing linear program) hold under standard Lean axioms. During
formalization, four minor typographical, scope, or boundary discrepancies in the compiled source
`daniyal_jrnl_signal_processing_oct.tex` were identified:

1. **Appendix A-C (lines 836–844): Inverted power-gain ratio in off-diagonal Jacobian display.**
   In Appendix A-C, the off-diagonal entry (`i ≠ k`) of `∇_ρ^g(r, ρ)` for `g(r, ρ) = ρ - q(ρ, r)`
   is printed with numerator factor `(p_i G_{i,j}) / (p_k G_{k,j})`. By the chain rule applied to
   `γ_{i,j}(ρ) = p_i G_{i,j} / (∑_{m ≠ i} p_m G_{m,j} ρ_m + σ²)`, differentiating with respect to
   `ρ_k` (`k ≠ i`) brings down `-p_k G_{k,j} / (p_i G_{i,j}) * γ_{i,j}²`, so the exact ratio is
   `(p_k G_{k,j}) / (p_i G_{i,j})`. Notably, Appendix A-D (lines 852–855) immediately uses the
   correct ratio `(∑_{k ≠ i} ρ_k p_k G_{k,j}) / (p_i G_{i,j})` when proving invertibility of
   `∇_ρ^g(r, ρ)`, so Theorem 2 is unaffected.
   - *Counterexample witness*: `Papers.arxiv_2103_11467.exists_appendixC_printed_formula_ne_deriv`
     (`ImplicitDifferentiability.lean`) exhibits a feasible fixed point `(r, ρ)` of a concrete
     `LoadCouplingNetwork 2 2` (with disjoint per-cell user sets and `r_min` inducing `ρ_min`)
     where `∂g_0 / ∂ρ_1` disagrees with the printed inverted-ratio expression.
   - *Formalized statement*: `LoadCouplingNetwork.jacobianLoadEntry`,
     `LoadCouplingNetwork.hasDerivAt_residualMap_load`, and
     `LoadCouplingNetwork.deriv_residualMap_load` (`ImplicitDifferentiability.lean`).

2. **Section V-B, Proposition 2 (lines 524–555): Strict uncertainty inequality requires `L_i > 0`.**
   Proposition 2 states for `L ∈ ℝ_{≥ 0}^M` (Definition 4 / Fact 5) and `r ∉ 𝒟` that whenever
   condition (a) or condition (b) is violated, `U_mon(r) < U(r)`. In the proof (lines 549–551),
   the strict norm inequality `‖(r^{k*} - r)_+‖ < ‖r^{k*} - r‖` is multiplied by `L_i` to conclude
   `ρ_i^{k*} - L_i ‖r^{k*} - r‖ < ρ_i^{k*} - L_i ‖(r^{k*} - r)_+‖`, which requires `L_i > 0`
   rather than merely `L_i ≥ 0` (when `L_i = 0`, both `U_mon(r)` and `U(r)` equal `0`).
   - *Counterexample witness*: `Papers.arxiv_2103_11467.exists_proposition_three_eq_of_lipschitz_zero`
     (`MinimaxApproximation.lean`) exhibits a concrete `LoadCouplingNetwork 1 2`, a constant
     `0`-Lipschitz monotone map `f* : ℛ → ℒ`, and incomparable feasible rate vectors
     `r^1 = (2, 1), r = (1, 2) ∈ ℛ` with `r ∉ 𝒟` where `U_mon(r) = U(r) = 0`.
   - *Formalized statements*: `proposition_three_le` holds for all `L_i ≥ 0`, and
     `proposition_three_lt` adds the sharp positivity hypothesis `0 < L i`
     (`MinimaxApproximation.lean`).

3. **Section V-A, Definition 7 / Problem 2 (lines 483–492) and Fact 5 (lines 497–510): Codomain
   of unclipped central bounds and interpolant.**
   Problem 2 restricts candidate interpolants `g` to `C(ℛ, ℝ_{>0}^M)` (while Problem 1 uses
   `C(ℛ, ℝ_{≥ 0}^M)`), whereas Fact 5 defines `g*_i(r) = (σ_l^i(r) + σ_u^i(r)) / 2` using the
   unclipped Beliakov lower envelope `σ_l^i(r) = max_k {ρ_i^k - L_i ‖(r^k - r)_+‖}` without taking
   `max(·, ρ_{min,i})` or `max(·, 0)`. Even when `L_i` is the exact least Lipschitz constant of
   `f*_i` on `ℛ`, `L_i ‖(r^k - r)_+‖` can exceed `ρ_i^k`, causing both `σ_l^i(r)` and `g*_i(r)` to
   take strictly negative values on `ℛ`.
   - *Counterexample witness*:
     `Papers.arxiv_2103_11467.exists_centralLowerBound_neg_on_feasibleRateRegion`
     (`MinimaxApproximation.lean`) constructs a `LoadCouplingNetwork 1 1` (with `r_min` inducing
     `ρ_min`), a map `f* : ℛ → ℒ` in `LIMF(ℛ, L)` whose exact least Lipschitz constant on `ℛ` is
     `L_0 = 2`, and feasible rate points `r^0, r ∈ ℛ` for which both `σ_l^0(r) < 0` and
     `g*_0(r) < 0`.
   - *Formalized statement*: `centralInterpolant_minimaxOptimal` and
     `LoadCouplingNetwork.implicitLoad_minimaxOptimal` (`MinimaxApproximation.lean`) prove minimax
     optimality of Beliakov's unclipped central interpolant over the domain-restricted
     `ℝ^M`-valued `LIMF(ℛ, L)` interpolation class (`Beliakov 2005`).

4. **Section V (Theorem 2 proof, line 462) and Appendix A-D (lines 849–862): Nonsingularity of
   `∇_ρ^g(r, ρ)` requires the fixed-point identity `q(ρ, r) = ρ`.**
   The proof of Theorem 2(a) (line 462) and the opening of Appendix A-D (line 849) state that
   `∇_ρ^g(r, ρ)` is nonsingular on all of `\widetilde{ℛ} × ℝ_{>0}^M`. However, the proof in
   Appendix A-D (line 862) invokes the fixed-point identity `q(ρ, r) = ρ` to show generalized
   diagonal dominance (`∇_ρ^g(r, ρ) ρ > 0`), and `det ∇_ρ^g(r, ρ) = 0` can occur off the
   fixed-point locus. Because the implicit function theorem (Fact 2) only requires invertibility
   along the zero locus `g(r, ρ) = 0` (i.e., `q(ρ, r) = ρ`), Theorem 2(a) is unaffected.
   - *Formalized statements*: `LoadCouplingNetwork.jacobianLoadMatrix_mulVec_pos`,
     `LoadCouplingNetwork.isUnit_det_jacobianLoadMatrix`, and
     `LoadCouplingNetwork.isInvertible_fderiv_residualMap_load` (`ImplicitDifferentiability.lean`)
     explicitly require `net.loadMap rho r = rho`.

## Source & Attribution

- **Title**: *Robust Cell-Load Learning with a Small Sample Set*
- **Author(s)**: Daniyal Amir Awan, Renato L. G. Cavalcante, Slawomir Stanczak
- **Copyright**: Copyright © 2021 Daniyal Amir Awan, Renato L. G. Cavalcante, Slawomir Stanczak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.11467 (`arXiv:2103.11467v1`); IEEE Transactions on Signal Processing, Volume 68, 2020
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2103_11467` and are verified under **standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). Every mathematical definition, background
characterization, intermediate lemma, proposition, theorem, algorithmic predictor, and mathematical
appendix in Sections II–VI and Appendices A-A–A-F of `arXiv:2103.11467v1` is formalized. Section VII
consists solely of empirical NS3 discrete-event packet-level LTE simulation benchmarks and timing
tables without mathematical theorems and is outside the scope of mathematical formalization. See
`## Formalization Notes` for four minor statement, scope, or display discrepancies noted during
formalization.

## Module Structure

- `Papers/arxiv_2103_11467/Defs.lean`: Componentwise positive part (`posPartVec`), Euclidean `ℓ₂`
  norm (`euclideanNorm`), boundedness / sequential closedness / sequential compactness predicates
  (Definition 1), monotonic (`IsMonotoneOnSet`, Definition 2), `L`-Lipschitz (`IsVecLipschitzOnSet`,
  Definition 3), `LIMF` (`IsLIMF`, Definition 4), and equicontinuous function classes
  (Definition 5), the OFDMA nonlinear load-coupling network structure (`LoadCouplingNetwork`),
  SINR and load mappings, feasible rate region `ℛ`, feasible cell-load set `ℒ` (Definition 6),
  and solvable rate domain `\widetilde{ℛ}`.
- `Papers/arxiv_2103_11467/FeasibleRegion.lean`: Equivalence of sequential and topological
  boundedness/closedness/compactness, proof that the load mapping `Γ_r` is a standard interference
  function (`Optimization.IsStandardInterference`), fixed-point uniqueness (Fact 3), rate
  monotonicity (Fact 4), the canonical implicit load map (`LoadCouplingNetwork.implicitLoad`),
  boundedness (Lemma 1), compactness (Theorem 1), nonemptiness, and componentwise meet-closedness
  of `ℛ`, compactness of `ℒ`, and a coupled two-cell feasibility witness.
- `Papers/arxiv_2103_11467/ImplicitDifferentiability.lean`: Finite-dimensional implicit function
  theorem (Fact 2), exact partial derivatives and Jacobian matrices of `g(r, ρ) = ρ - q(ρ, r)`
  (Appendices A-B–A-C), nonsingularity of `∇_ρ^g(r, ρ)` at positive fixed points via generalized
  diagonal dominance (Appendix A-D), openness of `\widetilde{ℛ}`, and `C¹` / `LIMF` regularity of
  implicit fixed-point maps (Theorem 2).
- `Papers/arxiv_2103_11467/FunctionCompactness.lean`: Norm equivalence bounds, uniform
  equicontinuity of `L`-Lipschitz families (Remark 1 & Appendix A-A), Arzelà–Ascoli compactness
  characterizations and comparison with finite-dimensional Heine–Borel compactness (Fact 1 &
  Remark 2), closedness of monotonic and `L`-Lipschitz sets (Appendix A-E, Lemma 2), and
  compactness of the `LIMF` class (Proposition 1).
- `Papers/arxiv_2103_11467/MinimaxApproximation.lean`: End-to-end `C¹` and `LIMF` theorems for
  `LoadCouplingNetwork.implicitLoad`, Chebyshev worst-case error, Beliakov central bounds and
  minimax optimal interpolant on meet-closed domains and `ℛ` (Problems 1–2, Definition 7, Fact 5),
  and uncertainty reduction via monotonicity prior knowledge (Remark 3 & Proposition 2).
- `Papers/arxiv_2103_11467/MonotoneSmoothing.lean`: Strongin empirical Lipschitz estimation
  (Section VI-C), monotone-smoothing compatibility, two-way linear program equivalence and
  minimizer existence (Appendix A-F), and the on-demand predictor (Section VI, Algorithm 1).
