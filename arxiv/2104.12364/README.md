# Observability for Port-Hamiltonian Systems (`arXiv:2104.12364v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Birgit Jacob and Hans Zwart, *"Observability for port-Hamiltonian systems"* (`arXiv:2104.12364v1`, source TeX `JaZw20.tex`).

## Scope

- All declarations in `Papers/arxiv_2104_12364/` live inside `namespace Papers.arxiv_2104_12364` and depend strictly on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). Zero custom axioms or postulated external theorems are used.
- Every compiled definition, example, lemma, proposition, and theorem in `JaZw20.tex` is formalized on canonical shared carriers (`Mathlib`, `TauCeti`, `PaperLib.Analysis.Semigroups.Observability.Basic`, and `PaperLib.Analysis.Semigroups.Observability.Hautus`).
- **Strictly generalized main results**: `PortHamiltonianSemigroup.thm_main` (Theorem 3.1), `PortHamiltonianSemigroup.prop_thmJaKa_repaired` (Proposition 3.1), and `PortHamiltonianSemigroup.thm_main_2` (Theorem 3.2) drop redundant hypotheses that are never used in the proofs (strong stability of the unperturbed semigroup in Theorem 3.1, the semigroup contraction property in Proposition 3.1, and strong stability of the perturbed semigroup `A - (Re G₀) H` in Theorem 3.2).
- **Errata counterexamples & sharp repairs**: Four compiled statements in `JaZw20.tex` (Proposition 2.1, Proposition 3.1, Lemma 5.1, and Lemma 5.2) require sharper hypotheses, sign corrections, or endpoint ordering constraints, and `JaZw20.tex:310` omits a `1/2` normalization factor in the energy norm/inner-product notation. Genuine-carrier counterexamples refuting the literal unqualified statements (under standard Lean axioms) and sharp repaired theorems are documented in [Formalization Notes](#formalization-notes) and proved in `ErrataCounterexamples.lean`, `Section4Main.lean`, `Section5ODE.lean`, and `PaperLib.Analysis.Semigroups.Observability.{Basic,Hautus}`.

## Module Map

### Paper Modules (`Papers/arxiv_2104_12364/`)

| Module | Contents |
| :--- | :--- |
| [Defs.lean](Papers/arxiv_2104_12364/Defs.lean) | `PortHamiltonianSystem`, smooth Hamiltonian representative `Hsmooth`, weighted energy Hilbert space `EnergyVec`, differential operator `phOperator`, boundary observation `phOutput`, `PortHamiltonianSemigroup`, and perturbed operator `phPerturbedOperator`. |
| [Section4.lean](Papers/arxiv_2104_12364/Section4.lean) | Transported semigroup observation operator `output`, boundary effort/flow transformation (`R₀`, `J_swap`, `P_mat`), energy identity `lemma_L4_1` (Lemma 4.1), Lyapunov inequalities `prop_lya` / `prop_lya_perturbed` (Proposition 4.1), infinite-time observability `thm_main_infinite_time`, and classical `D(A)` orbit regularity. |
| [Section4Main.lean](Papers/arxiv_2104_12364/Section4Main.lean) | Finite-time exact observability `PortHamiltonianSemigroup.thm_main` (Theorem 3.1) via characteristic cutoff multipliers on `D(A²)` and Yosida resolvent approximation, plus repaired `PortHamiltonianSemigroup.prop_thmJaKa_repaired` (Proposition 3.1). |
| [Section5ODE.lean](Papers/arxiv_2104_12364/Section5ODE.lean) | Spatial ODE propagator `propagator`, corrected Duhamel formula `lemma_lsgode_duhamel`, two-sided exponential bounds `lemma_lsgode_bounds` (Lemma 5.2), and strip-uniform propagator bound `exists_uniform_propagator_bound_of_re_mem_Icc`. |
| [Section5Main.lean](Papers/arxiv_2104_12364/Section5Main.lean) | Finite-dimensional loss-of-observability example `example_loss_of_observability` (Example 3.1) and infinite-time approximate observability `PortHamiltonianSemigroup.thm_main_2` (Theorem 3.2) via the half-plane Hautus test and ODE propagator bounds. |
| [ErrataCounterexamples.lean](Papers/arxiv_2104_12364/ErrataCounterexamples.lean) | Genuine-carrier counterexamples `erratum_lyap0_counterexample`, `erratum_thmJaKa_counterexample`, `erratum_ht_g0_counterexample`, and `erratum_lsgode_counterexample` refuting literal unqualified statements of Proposition 2.1, Proposition 3.1, Lemma 5.1, and Lemma 5.2. |

### Shared Semigroup Observability Prerequisites (`PaperLib/`)

| Module | Contents |
| :--- | :--- |
| [../../PaperLib/Analysis/Semigroups/Observability/Basic.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Semigroups/Observability/Basic.lean) | Abstract admissibility, finite-time and infinite-time exact observability, infinite-time approximate observability, Lyapunov equations/inequalities, and repaired equivalence `SemigroupObservability.exactObservable_lyapunov_tfae_of_infiniteTimeAdmissible`. |
| [../../PaperLib/Analysis/Semigroups/Observability/Hautus.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Semigroups/Observability/Hautus.lean) | Left-half-plane Hautus criteria, perturbation stability under `L`, contradiction-sequence extraction, and `isApproxObservableInfiniteTime_of_isUniformlyExponentiallyStable_of_satisfiesHautusTest`. |

## Source & Attribution

- **Title**: *Observability for port-Hamiltonian systems*
- **Author(s)**: Birgit Jacob, Hans Zwart
- **Copyright**: Copyright © 2021 Birgit Jacob, Hans Zwart (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2104.12364v1> (`arXiv:2104.12364v1`); arXiv math.OC (2021-04-26).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (<https://creativecommons.org/licenses/by/4.0/>, legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: AI-generated Lean 4 mathematical formalization and documentation adapted from the source preprint; no endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

All mathematical statements in this directory follow Birgit Jacob and Hans Zwart, *"Observability for port-Hamiltonian systems"* (`arXiv:2104.12364v1`, `JaZw20.tex`). Five repairable discrepancies between the literal preprint text and sound mathematical statements were encountered during formalization. Each mathematical counterexample and sharp repair below is verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Missing infinite-time admissibility hypothesis in Proposition 2.1** (`JaZw20.tex:202-222`, `arXiv:2104.12364v1`)
   - **Preprint statement**: Claims that for the generator `A` of a strongly stable `C₀`-semigroup and a linear observation operator `C : D(A) → Y`, infinite-time exact observability (`(1)`) is equivalent to solving the Lyapunov equation (`(2)`) and the Lyapunov inequality (`(3)`), without assuming that `C` is an infinite-time admissible observation operator.
   - **Discrepancy**: Without infinite-time admissibility of `C`, `(1)` does not imply `(2)` or `(3)`. Take `X = Y = ℓ²(ℕ, ℂ)` with the diagonal contraction semigroup generated by `A e_{2m} = -(m + 1)^2 e_{2m}`, `A e_{2m+1} = -2(m + 1)^2 e_{2m+1}`, and graph-bounded observation `(C x)_m = (m + 1)^2 x_{2m} + (m + 1) x_{2m+1}`. Then `(C, A)` is uniformly exponentially stable and infinite-time exactly observable (`δ = 1 / 200`), yet `C` is not infinite-time admissible (`‖C T(·) e_{2m}‖_{L²(0,∞)}^2 = (m + 1)^2 / 2 → ∞`) and no bounded coercive operator `L` satisfies even the Lyapunov inequality.
   - **Counterexample**: `Papers.arxiv_2104_12364.erratum_lyap0_counterexample` (`ErrataCounterexamples.lean`).
   - **Sharp repair**: `SemigroupObservability.exactObservable_lyapunov_tfae_of_infiniteTimeAdmissible` (`PaperLib/Analysis/Semigroups/Observability/Basic.lean`), which adds `IsInfiniteTimeAdmissibleObservationOperator S hS C`.

2. **Missing invertibility of `W_BC` in Proposition 3.1** (`JaZw20.tex:331-336`, `arXiv:2104.12364v1`)
   - **Preprint statement**: States that if `A` generates a contraction semigroup and `G₀* = -G₀`, then the port-Hamiltonian system is exactly observable in finite time, without requiring the combined boundary matrix `W_BC` (`[W_{B,1} W_{B,0}; W_{C,1} W_{C,0}]`) to be invertible.
   - **Discrepancy**: Full row rank of `[W_{B,1} W_{B,0}]` and `[W_{C,1} W_{C,0}]` individually does not prevent `W_BC` from being singular. For `n = 1` with `P₁ = 1`, `G₀ = 0`, `H = 1`, `W_{B,1} = W_{C,1} = 1`, and `W_{B,0} = W_{C,0} = 0`, the operator `A x = x'` on `{x ∈ H¹(0,1) : x(1) = 0}` generates the nilpotent left-shift `C₀`-contraction semigroup and satisfies `G₀* = -G₀`, while `C x = x(1) = 0` identically on `D(A)` so exact observability fails.
   - **Counterexample**: `Papers.arxiv_2104_12364.erratum_thmJaKa_counterexample` (`ErrataCounterexamples.lean`).
   - **Sharp repair**: `Papers.arxiv_2104_12364.PortHamiltonianSemigroup.prop_thmJaKa_repaired` (`Section4Main.lean`), which assumes `IsUnit sys.W_BC` (and does not require contractivity of the semigroup).

3. **Missing admissibility / Lyapunov inequality in Lemma 5.1** (`JaZw20.tex:478-484`, `arXiv:2104.12364v1`)
   - **Preprint statement**: States that if `(C, A)` is finite-time exactly observable, `A` generates a strongly stable `C₀`-semigroup, and `G` is a bounded operator, then the perturbed half-plane Hautus test `‖(s I - A - G) x‖² + |Re s| ‖C x‖² ≥ m (Re s)² ‖x‖²` holds on `Re s < -α` for some `α, m > 0`.
   - **Discrepancy**: Without admissibility (or an appropriate Lyapunov inequality), finite-time exact observability does not imply the half-plane Hautus test even for `G = 0`. On `X = Y = ℓ²(ℕ, ℂ)` with diagonal semigroup `A e_{2m} = -(m + 3)^2 e_{2m}`, `A e_{2m+1} = -((m + 3)^2 + (m + 3)) e_{2m+1}`, and graph-bounded observation `(C x)_m = (m + 3)^2 (x_{2m} + x_{2m+1})`, the system is uniformly exponentially stable and finite-time exactly observable (`t₀ = 1`, `δ = 1 / 128`), yet testing `v_k = e_{2k} - e_{2k+1}` at `s_k = -(k + 3)^2` gives `C v_k = 0` and `‖(s_k I - A) v_k‖ = k + 3`, violating the half-plane Hautus estimate as `k → ∞`.
   - **Counterexample**: `Papers.arxiv_2104_12364.erratum_ht_g0_counterexample` (`ErrataCounterexamples.lean`).
   - **Sharp repairs**: `SemigroupObservability.satisfiesHalfPlaneHautusTest_of_isExactObservableInfiniteTime_of_infiniteTimeAdmissible` and `SemigroupObservability.satisfiesHalfPlaneHautusTest_of_lyapunovIneq_of_eq_add` (`PaperLib/Analysis/Semigroups/Observability/Hautus.lean`).

4. **Duhamel integral sign and domain-ordering condition in Lemma 5.2** (`JaZw20.tex:526-544`, `arXiv:2104.12364v1`)
   - **Preprint statement**: Writes a `+` sign before the Duhamel integral in the variation-of-constants formula for `s x(ζ) = (P₁ d/dζ + G₀)(H x)(ζ) + f(ζ)`, and states both upper and lower exponential propagator bounds `M e^{|Re s| c₀ (ζ - τ)}` and `M_low e^{-|Re s| c_low (ζ - τ)}` without restricting to `0 ≤ τ ≤ ζ ≤ 1`.
   - **Discrepancy**:
     1. Differentiating `H(ζ) x(ζ)` directly gives `(H x)' = P₁⁻¹ (s x - G₀ H x - f)`, so the variation-of-constants term carries a `-` sign rather than `+`. For `n = 1`, `P₁ = 1`, `G₀ = 0`, `H = 1`, `s = 0`, `u(ζ) = -ζ`, and `f(ζ) = 1`, we have `u' + f = 0 = s u` and `u(0) = 0`, while the `+` formula evaluates to `+1 ≠ -1 = u(1)`.
     2. In the same `n = 1` example, the propagator is `Ψˢ(ζ, τ) = e^{s(ζ - τ)}`, so when `ζ = 0 < 1 = τ` (`ζ - τ = -1`), taking `s = -k` violates any upper bound `M e^{k c₀ (ζ - τ)} ≤ M` as `k → ∞`, and taking `s = +k` violates any lower bound `M_low e^{-k c_low (ζ - τ)} ≥ M_low` as `k → ∞`. Both exponential bounds hold once `0 ≤ τ ≤ ζ ≤ 1` is assumed. (Also, `lemma_lsgode_duhamel` evaluates point values via the continuous representative `Hsmooth`.)
   - **Counterexample**: `Papers.arxiv_2104_12364.erratum_lsgode_counterexample` (`ErrataCounterexamples.lean`).
   - **Sharp repairs**: `Papers.arxiv_2104_12364.PortHamiltonianSystem.lemma_lsgode_duhamel` and `Papers.arxiv_2104_12364.PortHamiltonianSystem.lemma_lsgode_bounds` (`Section5ODE.lean`).

5. **Energy inner-product / norm notation typo** (`JaZw20.tex:310` vs. `JaZw20.tex:432-457`, `arXiv:2104.12364v1`)
   - **Preprint statement**: Line 310 defines the energy inner product as `\langle x, x \rangle_X := \sqrt{\langle x, {\mathcal H} x \rangle}`, omitting the factor `1/2` and writing `\langle x, x \rangle_X` in place of the norm `‖x‖_X`.
   - **Discrepancy**: Subsequent computations in `JaZw20.tex:432-457` use the bilinear inner product `⟨x, y⟩_X = (1/2) ∫₀¹ ⟨x(ζ), H(ζ) y(ζ)⟩ dζ` and associated norm `‖x‖_X = √⟨x, x⟩_X`. The formalization uses this consistent Hilbert-space structure (`EnergyVec.inner_def`, `EnergyVec.norm_def` in `Defs.lean`).

*(Note: Theorem 3.1 at `JaZw20.tex:345-357` and Theorem 3.2 at `JaZw20.tex:384-393` also list strong stability of `A` and of `A - (Re G₀) H` among their hypotheses; those extra assumptions are benign and unused in the proofs, so `PortHamiltonianSemigroup.thm_main` and `PortHamiltonianSemigroup.thm_main_2` prove the strictly stronger statements omitting them.)*
