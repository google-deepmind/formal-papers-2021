# Formalization of *On the stability and null-controllability of an infinite system of linear differential equations*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All citations below refer to the compiled LaTeX source `main.tex` (`arXiv:2111.13045`). Three compiled statements omit domain restrictions under which they fail as literally quantified; each is documented below together with a formal Lean counterexample on the paper's actual `ℓ²(ℕ, ℝ)` carriers and the corresponding repaired Lean theorem.

### 1. Exponential norm bound at negative times (Proposition ``)

- **Source location**: `main.tex`, Section 1, line 142 (``).
- **Note**: The proposition states that for every $\mathbf{y}_0 \in \ell^2$ and every $t \in \mathbb{R}$,
  $$\|e^{tA}\mathbf{y}_0\|_2 \le e^{(1+\lambda)t}\|\mathbf{y}_0\|_2.$$
  While this holds for all $t \ge 0$, it fails for every $t < 0$ and every $\lambda \in \mathbb{R}$. Indeed, for the basis vector $\mathbf{e}_0 = (1, 0, 0, \dots) \in \ell^2$, we have $E \mathbf{e}_0 = 0$, hence $e^{tE}\mathbf{e}_0 = \mathbf{e}_0$ and
  $$\|e^{tA}\mathbf{e}_0\|_2 = e^{\lambda t}\|\mathbf{e}_0\|_2 > e^{(1+\lambda)t}\|\mathbf{e}_0\|_2 \quad \text{whenever } t < 0.$$
  In general, the sharp bound valid for all $t \in \mathbb{R}$ is $\|e^{tA}\| \le e^{\lambda t + |t|}$, which reduces to $e^{(1+\lambda)t}$ when $t \ge 0$.
- **Lean counterexample**: `Papers.arxiv_2111_13045.exists_norm_expOp_systemOp_gt_at_neg_time` in [`Stability.lean`](Papers/arxiv_2111_13045/Stability.lean) shows that for every `lam : ℝ` and every `t < 0`, there exists `y₀ : SeqL2` with `Real.exp ((1 + lam) * t) * ‖y₀‖ < ‖expOp (systemOp lam) t y₀‖`.
- **Formalized statement**: `Papers.arxiv_2111_13045.norm_expOp_systemOp_apply_le_of_nonneg` in [`Stability.lean`](Papers/arxiv_2111_13045/Stability.lean) (assuming `0 ≤ t`) and `Papers.arxiv_2111_13045.norm_expOp_systemOpLp_le` in [`Basic.lean`](Papers/arxiv_2111_13045/Basic.lean) (proving `‖expOp (systemOpLp p lam) t‖ ≤ Real.exp (lam * t + |t|)` for all `t : ℝ`).

### 2. Gramian positive definiteness and invertibility at non-positive times (Section 3 Gramian Lemma)

- **Source location**: `main.tex`, Section 3 (``), lines 297–299.
- **Note**: The lemma states that for every $\tau \in \mathbb{R}$, the Gramian $W(\tau) = \int_0^\tau e^{-sA} e^{-sA^*}\,ds$ is positive definite, invertible, and satisfies $\|W(\tau)\mathbf{y}\|_2 \ge \kappa \|\mathbf{y}\|_2$. At $\tau = 0$, $W(0) = 0$ is neither positive definite nor invertible; for $\tau < 0$,
  $$\langle W(\tau)\mathbf{y}, \mathbf{y}\rangle = -\int_\tau^0 \|e^{-sA^*}\mathbf{y}\|_2^2\,ds < 0 \quad \text{for every } \mathbf{y} \neq 0,$$
  so $W(\tau)$ is strictly negative definite. The proof in `main.tex` (lines 343–365) implicitly assumes $\tau > 0$ when choosing $\varepsilon \in (0, \tau)$. Moreover, the coercivity constant $\kappa$ obtained there depends on $\varepsilon \in (0, \tau)$, so it is uniform over $\tau \in [\tau_0, \infty)$ for any fixed $\tau_0 > 0$, rather than uniform over all $\tau > 0$.
- **Lean counterexamples**: `Papers.arxiv_2111_13045.not_isUnit_gramianOp_zero`, `Papers.arxiv_2111_13045.not_posDef_gramianOp_zero`, and `Papers.arxiv_2111_13045.gramianOp_neg_def` in [`Gramian.lean`](Papers/arxiv_2111_13045/Gramian.lean).
- **Amended statements**: `Papers.arxiv_2111_13045.gramianOp_properties_of_pos` (all conclusions for `0 < tau`) and `Papers.arxiv_2111_13045.exists_kappa_gramianOp_uniform` (uniform `kappa > 0` across `tau0 ≤ tau` for any fixed `0 < tau0`) in [`Gramian.lean`](Papers/arxiv_2111_13045/Gramian.lean).

### 3. Quartic transfer time estimate without a lower time threshold (Theorem ``(iii))

- **Source location**: `main.tex`, Section 1 (`` (iii)), line 170, and Section 3, lines 449–458.
- **Note**: Item (iii) states that for $\lambda < -1$, the system can be steered from any $\mathbf{y}_0 \in \ell^2$ to $0$ in time $\tau \ge \|\mathbf{y}_0\|_2^4 / (\kappa \rho^4)$ for a constant $\kappa$ independent of $\mathbf{y}_0$. This fails for sufficiently small nonzero $\mathbf{y}_0$ when no positive lower bound on $\tau$ is imposed:
  1. In the proof, $\|W(\tau)^{-1}\| \le \kappa^{-1}$ is uniform only on $[\tau_0, \infty)$ for a fixed $\tau_0 > 0$ (since $\|W(\tau)\| = O(\tau)$ as $\tau \to 0^+$ forces $\|W(\tau)^{-1}\| \to \infty$ as $\tau \to 0^+$).
  2. Independently of the specific choice of $\kappa > 0$, taking $\tau = \|\mathbf{y}_0\|_2^4 / (\kappa \rho^4)$ yields $\sqrt{\tau} = O(\|\mathbf{y}_0\|_2^2)$, whereas Duhamel's formula and Cauchy–Schwarz require
     $$\|\mathbf{y}_0\|_2 = \left\|\int_0^\tau e^{-sA}\mathbf{f}(s)\,ds\right\|_2 \le e^{\tau(1+|\lambda|)}\sqrt{\tau}\,\rho,$$
     which cannot hold for small nonzero $\mathbf{y}_0$.
- **Lean counterexample**: `Papers.arxiv_2111_13045.not_forall_transfer_time_quartic_without_lower_bound` in [`Controllability.lean`](Papers/arxiv_2111_13045/Controllability.lean) proves that for every `lam : ℝ`, `rho > 0`, and `kappa > 0`, there exists a nonzero `y₀ : SeqL2` such that `τ = ‖y₀‖^4 / (kappa * rho^4) > 0` yet no `rho`-admissible control steers `y₀` to `0` at time `τ`.
- **Formalized statement**: `Papers.arxiv_2111_13045.exists_transfer_time_quartic_of_lt_neg_one` in [`Controllability.lean`](Papers/arxiv_2111_13045/Controllability.lean) establishes the existence of uniform constants `τ₀ > 0` and `κ > 0` such that every `τ ≥ max τ₀ (‖y₀‖^4 / (κ * ρ^4))` yields an admissible Gramian steering control to `0`.

## Source & Attribution

- **Title**: *On the stability and null-controllability of an infinite system of linear differential equations*
- **Author(s)**: Abdulla Azamov, Gafurjan Ibragimov, Khudoyor Mamayusupov, Marks Ruziboev
- **Copyright**: Copyright © 2021 Abdulla Azamov, Gafurjan Ibragimov, Khudoyor Mamayusupov, Marks Ruziboev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.13045 (`arXiv:2111.13045v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all formalizable compiled statements in Sections 1–3 of `main.tex` (`arXiv:2111.13045`). Section 4 (``) consists of qualitative discussion and open questions and contains no formal theorems.

- **Carriers**: genuine sequence spaces `lp (fun _ : ℕ ↦ ℝ) 2` (`ℓ²`) and `lp (fun _ : ℕ ↦ ℝ) ⊤` (`ℓ∞`), the unilateral backward shift via `SequenceSpace.lpUniBackwardShiftCLM`, the operator exponential semigroup `TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded`, and Duhamel mild solutions and controllability Gramians aligned with `SemilinearControl.linearMildSolution` and `SemilinearControl.controllabilityGramian`.
- **Statement repairs**: three statements in `arXiv:2111.13045` require additional domain restrictions (`t ≥ 0` in the exponential norm bound of Proposition ``, `τ > 0` in the Section 3 Gramian lemma, and a uniform lower time threshold `τ ≥ max τ₀ (‖y₀‖₂⁴ / (κ ρ⁴))` in Theorem ``(iii)). Each discrepancy is proved false as originally stated by an explicit Lean counterexample and formalized in amended form; see `## Formalization Notes`.

## Section-to-Module Mapping

All declarations live in `namespace Papers.arxiv_2111_13045` and are re-exported by [Papers/arxiv_2111_13045.lean](Papers/arxiv_2111_13045/).

| Source Section / Label | Mathematical Content | Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Sec. 1 (``, ``) | Sequence spaces `ℓ²`, `ℓ∞`, shift `E`, `E E* = I`, generator `A = λ I + E`, `e^{tA}` | [`Basic.lean`](Papers/arxiv_2111_13045/Basic.lean) | `SeqL2`, `SeqLInfty`, `leftShiftLp`, `leftShiftL2_comp_adjoint`, `systemOp`, `expOp`, `hasDerivAt_expOp_systemOp_coord` |
| Sec. 1–2 (``, ``) | Duhamel mild solution and continuity on `[0, T]` for `f ∈ L²([0, T], ℓ²)` | [`Basic.lean`](Papers/arxiv_2111_13045/Basic.lean) | `mildSolution`, `mildSolution_eq_linearMildSolution`, `mildSolution_coord`, `continuousOn_mildSolution` |
| Sec. 1 (``) | Admissibility and local/global null-controllability predicates | [`Stability.lean`](Papers/arxiv_2111_13045/Stability.lean) | `IsAdmissibleControl`, `IsNullControllableFrom`, `IsLocallyNullControllable`, `IsGloballyNullControllable` |
| Sec. 1–2 (``, ``) | Forward-time bound (`t ≥ 0`), asymptotic stability iff `λ ≤ -1`, negative-time counterexample | [`Stability.lean`](Papers/arxiv_2111_13045/Stability.lean) | `norm_expOp_systemOp_apply_le_of_nonneg`, `isGloballyAsymptoticallyStable_iff`, `isAsymptoticallyStable_iff`, `exists_norm_expOp_systemOp_gt_at_neg_time` |
| Sec. 2.1, Remark 1 | At `λ = -1` in `ℓ∞`, `0` is Lyapunov stable but not asymptotically stable | [`Stability.lean`](Papers/arxiv_2111_13045/Stability.lean) | `allOnesLInfty`, `expOp_systemOpLInfty_neg_one_allOnes`, `isLyapunovStable_systemOpLInfty_neg_one`, `not_isAsymptoticallyStable_systemOpLInfty_neg_one` |
| Sec. 3 (``) | Invertibility and inverse bound for coercive self-adjoint Hilbert operators | [`Gramian.lean`](Papers/arxiv_2111_13045/Gramian.lean) | `isUnit_and_norm_ringInverse_le_of_selfAdjoint_coercive` |
| Sec. 3 (``, Gramian lemma) | Gramian `W(τ)`, self-adjointness, coercivity/invertibility for `τ > 0`, counterexamples at `τ ≤ 0` | [`Gramian.lean`](Papers/arxiv_2111_13045/Gramian.lean) | `gramianOp`, `gramianOp_eq_controllabilityGramian`, `exists_kappa_gramianOp_uniform`, `gramianOp_properties_of_pos`, `not_isUnit_gramianOp_zero`, `not_posDef_gramianOp_zero`, `gramianOp_neg_def` |
| Sec. 1 & 3 (`` (i)–(iii)) | Explicit Gramian control, local (`λ ∈ ℝ`) and global (`λ ≤ -1`) null-controllability, repaired quartic time bound, small-state counterexample, non-vacuity witness | [`Controllability.lean`](Papers/arxiv_2111_13045/Controllability.lean) | `gramianControl`, `mildSolution_gramianControl`, `isLocallyNullControllable_all`, `isGloballyNullControllable_of_le_neg_one`, `exists_transfer_time_quartic_of_lt_neg_one`, `not_forall_transfer_time_quartic_without_lower_bound`, `exists_intended_domain_witness` |

## Build & Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2111_13045'
```
