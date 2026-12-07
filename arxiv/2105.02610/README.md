# Relationships between the generalized central series of Leibniz algebras

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Relationships between the generalized central series of Leibniz algebras*
- **Author**: Aleksandr A. Pypka (Oles Honchar Dnipro National University, Dnipro, Ukraine)
- **Copyright**: Copyright © 2021 Aleksandr A. Pypka (retained under CC BY 4.0)
- **Source**: [arXiv:2105.02610v1](https://arxiv.org/abs/2105.02610) (`2021-05-06`, `math.RA`; staged source `main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — canonical URL <https://creativecommons.org/licenses/by/4.0/>, legal code <https://creativecommons.org/licenses/by/4.0/legalcode>
- **Disclaimer of Warranties**: The source preprint is provided without warranties of any kind (see Section 5 of CC BY 4.0 at <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` are an AI-generated Lean 4 formalization adapted from the original preprint. Mathematical definitions, theorems, and proofs were translated and verified in Lean 4; see `## Formalization Notes` below for a note on an intermediate proof step in Section 3. No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope

This formalization covers all definitions, theorems, propositions, corollaries, and cited preliminaries in Sections 1–3 of `main.tex` (`arXiv:2105.02610v1`, dated `2021-05-06`):

- **Full codimension generality**: None of the main theorems or corollaries assume global finite-dimensionality of `L` or `Der_F(L)` (`FiniteDimensional F L`). Each result assumes only the finite codimensions stated in the preprint (`D / Ad^l(L)`, `L / A_L(D)`, `L / ζ(L)`, `L / Z`, or `L / ζ_k(L)`).
- **Bridge to Lie algebras**: Lie corollaries are connected directly to Mathlib's `LieDerivation F L L`, `LieAlgebra.center`, `LieAlgebra.derivedSeries`, `LieSubmodule.ucs`, and `LieModule.lowerCentralSeries`.

## Formalization Notes

### Section 3, line 203 (`main.tex:201-205`, `arXiv:2105.02610v1`)

In the inductive step (`m ≥ 2`) of the proof of Theorem B (`main.tex:201-205`), the preprint defines `K / Z_1 = γ_m(L / Z_1, η(D))` (`K = γ_m(L, D) + Z_1`), notes `dim_F(K / Z_1) ≤ β(k, m - 1, t) = r`, and writes:

> *"Thus we can apply Theorem A to $K$. We have that $[K, D]$ is finite-dimensional and $\mathrm{dim}_F([K, D]) \leqslant r(k + r)$."*

When restricting derivations in `D` to the `D`-invariant subalgebra `K`, the restriction homomorphism maps `D / Ad^l(L)` surjectively onto `D|_K / im(Ad^l(L)|_K)` (of dimension at most `k`), rather than onto `D|_K / Ad^l(K)`. Because inner left-adjoint derivations `l_a` (`a ∈ L \ K`) need not restrict to inner derivations of `K`, `dim_F(D|_K / Ad^l(K))` can strictly exceed `k = dim_F(D / Ad^l(L))`, and `dim_F([K, D])` can strictly exceed `r(k + r)` when `r = dim_F(K / Z_1)`.

- **Counterexample (`Papers/arxiv_2105_02610/RestrictionCounterexample.lean`)**: `Papers.arxiv_2105_02610.Section3Line203Counterexample` constructs a 4-dimensional left Leibniz algebra over `ZMod 2` with `D = Ad^l(L)` (`k = 0`, `m = 2`, `t = 2`, `K = γ_2(L, D) ⊔ Z_1`, `r = dim(K / Z_1) = dim(K / A_K(D|_K)) = 1`), and `Papers.arxiv_2105_02610.Section3Line203Counterexample.section3_line203_counterexample` proves under standard Lean axioms that all hypotheses of Theorem B hold while `0 < dim(D|_K / Ad^l(K))` and `1 * (0 + 1) < dim([K, D]) = 2`.
- **Repair preserving Theorem B (`Papers/arxiv_2105_02610/TheoremB.lean`)**: Both the statement of Theorem B and the recursive bound `β(k, m, t)` hold unconditionally (`Papers.arxiv_2105_02610.Section3Line203Counterexample.theoremB_holds` verifies `dim γ_3(L, D) = 2 ≤ 16 = baerBound 0 2 2` on the same algebra). In `Papers.arxiv_2105_02610.theoremB_explicit`, the inductive step bounds `γ_{m+1}(L, D) = [γ_m(L, D), D]` directly via `[ζ_m(L, D), γ_m(L, D)] = 0` and `D(Z_1) = 0`, giving `dim_F(γ_{m+1}(L, D)) ≤ r(k + t) ≤ β(k, m - 1, t)(k + β(k, m - 1, t)) = β(k, m, t)`.

## Module Structure & Source Correspondence

Foundational left Leibniz ideal, quotient, center, Schur bound, derivation, inner adjoint ideal `Ad^l(L)`, `D`-invariance, and transfinite upper/lower `D`-central series machinery resides in `PaperLib.Algebra.NonAssociative.Leibniz` (`Ideal`, `Derivation`, `CentralSeries`). The paper modules in [`Papers/arxiv_2105_02610.lean`](Papers/arxiv_2105_02610/) specialize and extend this theory directly to `arXiv:2105.02610v1`:

| Source section / result (`main.tex`) | Module | Key Lean declarations |
| :--- | :--- | :--- |
| §1 (lines 51–70): Leibniz identity, asymmetric centers, `[KOP2016]` Examples 2.1 & 3.1, codimension bounds | [`Preliminaries.lean`](Papers/arxiv_2105_02610/Preliminaries.lean) | `Papers.arxiv_2105_02610.leibniz_lie_sub`, `Papers.arxiv_2105_02610.finiteDimensional_quotient_center_of_dCenter`, `Papers.arxiv_2105_02610.LeftActionLeibniz`, `Papers.arxiv_2105_02610.LeftActionLeibniz.leftCenter_finrank_ne_rightCenter_finrank`, `Papers.arxiv_2105_02610.LeftActionLeibniz.exists_codim_leftCenter_one_infinite_derivedIdeal` |
| §2 (lines 92–146): Abelianization `L_ab` and induced derivation `α_ab` | [`TheoremA.lean`](Papers/arxiv_2105_02610/TheoremA.lean) | `Papers.arxiv_2105_02610.abelianizationDeriv`, `Papers.arxiv_2105_02610.abelianizationDerivHom`, `Papers.arxiv_2105_02610.adIdeal_le_ker_abelianizationDerivHom`, `Papers.arxiv_2105_02610.finiteDimensional_range_abelianizationDeriv` |
| §1 (line 73) & §2 (lines 88–155): Theorem A (`dim [L, D] ≤ t(k + t)`) | [`TheoremA.lean`](Papers/arxiv_2105_02610/TheoremA.lean) | `Papers.arxiv_2105_02610.theoremA` |
| §2, Corollaries 2.1 & 2.2 (lines 158–166): Leibniz & Lie Schur bounds | [`TheoremA.lean`](Papers/arxiv_2105_02610/TheoremA.lean) | `Papers.arxiv_2105_02610.corollary_2_1`, `Papers.arxiv_2105_02610.corollary_2_2` |
| §2 (line 168) & Corollaries 2.3 & 2.4 (lines 170–178): Stitzinger–Turner global finiteness & Hegarty bounds | [`TheoremA.lean`](Papers/arxiv_2105_02610/TheoremA.lean) | `Papers.arxiv_2105_02610.finiteDimensional_of_quotient_dCenter_top`, `Papers.arxiv_2105_02610.finiteDimensional_derivation_of_quotient_dCenter_top`, `Papers.arxiv_2105_02610.corollary_2_3`, `Papers.arxiv_2105_02610.finiteDimensional_lieDerivation_of_quotient_iInf_ker`, `Papers.arxiv_2105_02610.corollary_2_4_dDerived`, `Papers.arxiv_2105_02610.corollary_2_4` |
| §1 (line 85) & §3 (lines 180–208): Recursive bound `β(k, m, t)` and Theorem B | [`TheoremB.lean`](Papers/arxiv_2105_02610/TheoremB.lean) | `Papers.arxiv_2105_02610.baerBound`, `Papers.arxiv_2105_02610.theoremB_explicit`, `Papers.arxiv_2105_02610.theoremB` |
| §3, Corollaries 3.1 & 3.2 (lines 212–220): Leibniz & Lie Baer bounds | [`BaerCorollaries.lean`](Papers/arxiv_2105_02610/BaerCorollaries.lean) | `Papers.arxiv_2105_02610.finiteDimensional_lowerCentralSeries_le_pow`, `Papers.arxiv_2105_02610.corollary_3_1`, `Papers.arxiv_2105_02610.corollary_3_2_centralSeries`, `Papers.arxiv_2105_02610.corollary_3_2` |
| §3 (lines 201–205): Intermediate subalgebra-restriction counterexample | [`RestrictionCounterexample.lean`](Papers/arxiv_2105_02610/RestrictionCounterexample.lean) | `Papers.arxiv_2105_02610.Section3Line203Counterexample.section3_line203_counterexample`, `Papers.arxiv_2105_02610.Section3Line203Counterexample.theoremB_holds` |
| Non-vacuity infinite-dimensional outer-derivation witness | [`InfiniteOuterWitness.lean`](Papers/arxiv_2105_02610/InfiniteOuterWitness.lean) | `Papers.arxiv_2105_02610.InfiniteOuterHypercenterWitness.theoremA_and_theoremB_nonvacuity` |
| Sharpness (`CyclicLeibniz ℚ`), Heisenberg, & Hegarty witnesses | [`Examples.lean`](Papers/arxiv_2105_02610/Examples.lean) | `Papers.arxiv_2105_02610.cyclicLeibniz_corollary_2_1_and_3_1_sharp`, `Papers.arxiv_2105_02610.heisenberg_corollary_2_2_and_3_2_witness`, `Papers.arxiv_2105_02610.hegarty_corollary_2_3_and_2_4_witness` |

## Concrete Witnesses

- **Joint infinite-dimensional non-Lie witness** (`Papers.arxiv_2105_02610.InfiniteOuterHypercenterWitness` in [`InfiniteOuterWitness.lean`](Papers/arxiv_2105_02610/InfiniteOuterWitness.lean)): equips `CyclicLeibniz ℚ × CyclicLeibniz ℚ × (ℕ →₀ ℚ)` with an outer scaling derivation extension `D = Ad^l ⊕ ℚ · outerScale`, simultaneously inhabiting all hypotheses of `Papers.arxiv_2105_02610.theoremA` (`k = 1`, `t_A = 3`, `dim [L, D] = 3 ≤ 12`) and `Papers.arxiv_2105_02610.theoremB_explicit` (`m = 2`, infinite-dimensional `upperDHypercenter`, `t = 2`, `dim γ_3(L, D) = 2 ≤ baerBound 1 2 2 = 42`).
- **Benchmark sharpness, Hegarty & Lie examples** ([`Examples.lean`](Papers/arxiv_2105_02610/Examples.lean)): `CyclicLeibniz ℚ` attains exact equality `1 = 1^2` in `Papers.arxiv_2105_02610.corollary_2_1` and `Papers.arxiv_2105_02610.corollary_3_1`, `TauCeti.heisenberg ℚ` instantiates `Papers.arxiv_2105_02610.corollary_2_2` and `Papers.arxiv_2105_02610.corollary_3_2` (`dim(H / ζ(H)) = 2`, `dim [H, H] = 1 ≤ 3`), and `Papers.arxiv_2105_02610.hegarty_corollary_2_3_and_2_4_witness` instantiates `Papers.arxiv_2105_02610.corollary_2_3` and `Papers.arxiv_2105_02610.corollary_2_4`.
- **Section 3 line 203 counterexample** (`Papers.arxiv_2105_02610.Section3Line203Counterexample` in [`RestrictionCounterexample.lean`](Papers/arxiv_2105_02610/RestrictionCounterexample.lean)): a 4-dimensional left Leibniz algebra over `ZMod 2` demonstrating why the intermediate restriction step on line 203 fails even though Theorem B itself holds (see `## Formalization Notes`).
