# Twisted Rota-Baxter Operators on 3-Lie Algebras and NS-3-Lie Algebras (`arXiv:2107.13950`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below refer to the compiled LaTeX source in `main.tex` (`arXiv:2107.13950`, excluding uncompiled `\emptycomment{...}` blocks such as L1417–1437). Each mathematical discrepancy under the paper's standing assumptions has a compiling Lean 4 counterexample theorem and a verified adjusted formulation, all proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. §4.2 Example 1: Unguarded Reynolds Operator on `F[t⁻¹, t]` (`main.tex` L1341–1353)

- **Source location**: `main.tex` §4.2, Example 1, L1341–1353 (equations `` and ``).
- **Note**: The source defines `R : A → A` on the entire Laurent polynomial 3-Lie algebra `A = F[t⁻¹, t]` by `R(t^l) = (1/l) t^l` for all `l ∈ ℤ` and concludes from ``–`` that `R` is a Reynolds operator on all of `A`. At `l = 0`, `1/l` is undefined, and no choice of `R(t⁰)` extends `l ↦ (1/l) t^l` (`l ≠ 0`) to a Reynolds operator on `A`: for `(t⁻², t¹, t²)`, the bracket `[t⁻², t¹, t²]_A = 8 t⁰` lies in degree `l + m + n - 1 = 0`, so the left-hand side of the Reynolds identity evaluates to `((-2)⁻¹ · 1⁻¹ · 2⁻¹ · 8) t⁰ = -2 t⁰ ≠ 0`, whereas the right-hand side simplifies inside `R` to `R(0) = 0`.
- **Lean counterexample**: `Papers.arxiv_2107_13950.laurent_no_reynoldsOp_extending` in [ReynoldsLaurentExample.lean](Papers/arxiv_2107_13950/ReynoldsLaurentExample.lean) proves `¬ IsReynoldsOp K (LaurentThreeLie K) R` over every field `K` with `2 ≠ 0` and every `K`-linear map `R` satisfying `R(t^l) = (l : K)⁻¹ • t^l` for `l ≠ 0`.
- **Formalization**: Restricting to the positive-degree 3-Lie subalgebra `A_+ = span {t^l | l ≥ 1}` (`laurentPosSubalgebra`), which is closed under `[·, ·, ·]_A` since `l, m, n ≥ 1` implies `l + m + n - 1 ≥ 2 ≥ 1`, `laurentPosReynoldsOp` is a Reynolds operator over any characteristic-zero field `K` (`isReynoldsOp_laurentPosReynoldsOp`), and `laurentPosDeformed_bracket_basis` verifies the deformed 3-Lie bracket `[t^l, t^m, t^n]_R` on `A_+`.

### 2. §4.2 Example 1: Sign and Index Typos in the Induced NS-3-Lie Brackets (`main.tex` L1369–1370)

- **Source location**: `main.tex` §4.2, Example 1, L1369–1370.
- **Note**:
  1. Line 1369 writes `{t^l, t^m, t^n} = -{t^l, t^m, t^n}` (repeating `(l, m, n)` instead of `-{t^m, t^l, t^n}`), which forces `{·, ·, ·} = 0` whenever `2 ≠ 0`, contradicting `{t¹, t², t³} = (1/2) [t¹, t², t³]_A = -2 t⁵ ≠ 0`.
  2. Line 1370 omits the minus sign from Corollary ``, writing `[t^l, t^m, t^n] = +(1/(lmn)) [t^l, t^m, t^n]_A` instead of `-(1/(lmn)) [t^l, t^m, t^n]_A`. Even on the repaired positive subalgebra `A_+`, pairing `{x, y, z} = [R x, R y, z]_A` with the positive sign `[x, y, z] = +[R x, R y, R z]_A` violates the fourth NS-3-Lie axiom `` at `(t¹, t², t¹, t³, t⁴)`: the coefficient of `t⁹` is `-18/7` on the left-hand side and `-124/45` on the right-hand side (`-18/7 - (-124/45) = 58/315 ≠ 0`).
- **Lean counterexamples**: `Papers.arxiv_2107_13950.laurent_nsCurl_self_neg_eq_zero` and `Papers.arxiv_2107_13950.laurentPos_plus_sign_not_ns_lie_four` in [ReynoldsLaurentExample.lean](Papers/arxiv_2107_13950/ReynoldsLaurentExample.lean).
- **Formalization**: `laurentPosNS_nsCurl_basis` (`{t^l, t^m, t^n} = (lm)⁻¹ [t^l, t^m, t^n]_A`, skew in the first two arguments) and `laurentPosNS_nsBracket_basis` (`[t^l, t^m, t^n] = -(lmn)⁻¹ [t^l, t^m, t^n]_A`) verify the induced `ReynoldsNSThreeLie` structure on `laurentPosSubalgebra K`.

### 3. §4.2 Example 2: Unguarded Reynolds Operator on `ω_∞` (`main.tex` L1389–1404)

- **Source location**: `main.tex` §4.2, Example 2, L1389–1404 (equations `` and ``).
- **Note**: The source defines `R : ⟨ω^a_m⟩ → ⟨ω^a_m⟩` on all of `ω_∞` by `R(ω^a_m) = (m + a + 1)⁻¹ ω^a_m` (`m, a ∈ ℤ`). When `m + a + 1 = 0`, the denominator vanishes, and no linear extension assigning any value on the locus `m + a + 1 = 0` is a Reynolds operator on `ω_∞`: for `(ω⁰₋₃, ω¹₋₁, ω⁰₁)` (weights `-2, 1, 2`), `[ω⁰₋₃, ω¹₋₁, ω⁰₁] = -4 ω²₋₃` lands on the zero-weight line `(-3) + 2 + 1 = 0`, giving left-hand side `+1 · ω²₋₃ ≠ 0` while the right-hand side evaluates to `R(0) = 0`.
- **Lean counterexample**: `Papers.arxiv_2107_13950.omegaInfty_no_reynoldsOp_extending` in [ReynoldsOmegaExample.lean](Papers/arxiv_2107_13950/ReynoldsOmegaExample.lean) proves `¬ IsReynoldsOp K (OmegaInfty K) R` over every field `K` with `2 ≠ 0` and every `K`-linear map `R` satisfying `R(ω^a_m) = (m + a + 1)⁻¹ • ω^a_m` whenever `m + a + 1 ≠ 0`.
- **Formalization**: Restricting to the positive-weight 3-Lie subalgebra `W_+ = span {ω^a_m | m + a + 1 ≥ 1}` (`omegaPosSubalgebra`), which is closed under `[·, ·, ·]` because `(m + a + 1) + (n + b + 1) + (p + c + 1) - 1 ≥ 2 ≥ 1`, `omegaPosReynoldsOp` is a Reynolds operator over any characteristic-zero field `K` (`isReynoldsOp_omegaPosReynoldsOp`), and `omegaPosDeformed_bracket_basis`, `omegaPosNS_nsCurl_basis`, and `omegaPosNS_nsBracket_basis` give the induced deformed 3-Lie and NS-3-Lie brackets on `W_+`.

### Typographical Notes

- **§4.1 3-dimensional example (`main.tex` L1181, L1187)**: Line 1181 writes `[e_i, e_j, e_k] = (-1)^{\tau(ijk)}(-M_{22} - M_{33}e_1 - M_{12}e_2 + M_{13}e_3)` for distinct `i, j, k`, omitting the basis vector `e_1` on `-M_{22}`; the corrected vector expression `(-1)^{\tau(ijk)}(-(M_{22} + M_{33})e_1 - M_{12}e_2 + M_{13}e_3)` is verified in `canonicalBasis_nsBracket_distinct` in [NijenhuisOperators.lean](Papers/arxiv_2107_13950/NijenhuisOperators.lean). (In addition, line 1187 in the intermediate proof expansion writes `[Ne_i, Ne_i, e_k]_𝔤` for `[Ne_i, Ne_j, e_k]_𝔤`.)

## Source & Attribution

- **Title**: *Twisted Rota-Baxter operators on 3-Lie algebras and NS-3-Lie algebras*
- **Author(s)**: Shuai Hou, Yunhe Sheng
- **Copyright**: Copyright © 2021 Shuai Hou, Yunhe Sheng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.13950 (`arXiv:2107.13950v1`); DOI: https://doi.org/10.1142/S0219887821502236; Int. J. Geom. Methods Mod. Phys.18 (14) (2021), 2150223 (29 pages)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized coverage**: All compiled definitions, lemmas, propositions, theorems, corollaries, remarks, and examples in `main.tex` (up to `\end{document}`, excluding `%`-comments and uncompiled `\emptycomment{...}` blocks).
- **Verified domain & sign repairs**: See `## Formalization Notes` for compiled statement discrepancies and their verified disproofs and repairs:
  - In §4.2 Examples 1 and 2 (`main.tex` L1341–1404), the unguarded formulas `R(t^l) = (1/l) t^l` on all of `K[t⁻¹, t]` and `R(ω^a_m) = (m + a + 1)⁻¹ ω^a_m` on all of `ω_∞` fail to extend to Reynolds operators over any field `K` with `2 ≠ 0` (`laurent_no_reynoldsOp_extending`, `omegaInfty_no_reynoldsOp_extending`). Both examples hold after restricting to the positive-weight subalgebras `A_+ = span {t^l | l ≥ 1}` (`laurentPosSubalgebra`) and `W_+ = span {ω^a_m | m + a + 1 ≥ 1}` (`omegaPosSubalgebra`).
  - In §4.2 Example 1 (`main.tex` L1369–1370), the self-negation typo `{t^l, t^m, t^n} = -{t^l, t^m, t^n}` (`laurent_nsCurl_self_neg_eq_zero`) and the missing minus sign on `[t^l, t^m, t^n]` (`laurentPos_plus_sign_not_ns_lie_four`) are disproved and repaired (`laurentPosNS_nsCurl_basis`, `laurentPosNS_nsBracket_basis`).
  - In §4.1 (`main.tex` L1181), the omitted basis vector `e₁` on `-M_{22}` in the three-dimensional NS-3-Lie bracket formula is restored in `canonicalBasis_nsBracket_distinct`.
- **Standing algebraic hypotheses**: Where the paper varies a scalar deformation parameter or divides by `2` and basis weights, the corresponding theorems explicitly record `[Field K] [CharZero K]` (§2.3 polynomial-coefficient extraction and §4.2 Reynolds examples) or `[NeZero (2 : K)]` / `[Invertible (2 : R)]` (§4.2 invertible Reynolds/derivation correspondences).

## Module Map

### Reusable 3-Lie Library (`PaperLib`)

- `PaperLib.Algebra.NonAssociative.ThreeLie.Basic` — `ThreeLie.Ring`, `ThreeLie.Algebra`, homomorphisms, equivalences, subalgebras, derivations, representations via `L [⋀^Fin 2]→ₗ[R] Module.End R V`, and `ThreeLie.CanonicalThreeDim`.
- `PaperLib.Algebra.NonAssociative.ThreeLie.Cohomology` — 3-Lie cochain complex `C^n(L, V)` (`L [⋀^Fin 2]→ₗ[R] ...`), coboundary `d² = 0`, 2-cocycles, and cohomology.
- `PaperLib.Algebra.NonAssociative.ThreeLie.AbelianExtension` — 2-cocycle twisted semidirect product `TwistedSemidirect` (`L ⋉_Φ V`).
- `PaperLib.Algebra.NonAssociative.ThreeLie.Nijenhuis` — Nijenhuis operators `ThreeLie.IsNijenhuisOp` and deformed 3-Lie algebras `ThreeLie.Deformed`.

### Paper Modules (`Papers.arxiv_2107_13950`)

- [TwistedRotaBaxter.lean](Papers/arxiv_2107_13950/TwistedRotaBaxter.lean) (§2.1 & §2.3 morphisms) — `IsTwistedRotaBaxterOp`, relative and weight-zero specializations, construction from invertible linear maps, graph characterization in `L ⋉_Φ V`, induced 3-Lie algebra `(V, [·, ·, ·]_T)`, shear automorphism `Ψ_f`, `T`-admissible 1-cocycles, and morphisms/isomorphisms (`TwistedRBHom`, `TwistedRBIso`).
- [Cohomology.lean](Papers/arxiv_2107_13950/Cohomology.lean) (§2.2) — Induced representation `(L; ϱ)`, coboundaries `d_T` and `δ`, cochain complex `twistedRBComplex`, and cohomology `TwistedRBCohomology` (`H^n_T(V; L)`).
- [Deformations.lean](Papers/arxiv_2107_13950/Deformations.lean) (§2.3) — Infinitesimal deformations, degree-by-degree equations, equivalence and triviality, Nijenhuis-element identities, `H^2_T(V; L)` invariance, and non-vacuity witness on `ThreeLie.CanonicalThreeDim`.
- [NS3LieAlgebra.lean](Papers/arxiv_2107_13950/NS3LieAlgebra.lean) (§3) — `NSThreeLieRing`, `NSThreeLieAlgebra`, `ThreePreLieRing`, `ThreePreLieAlgebra`, sub-adjacent 3-Lie algebra `SubAdjacentThreeLie`, induced NS-3-Lie algebra `InducedNSThreeLie`, and functoriality.
- [NijenhuisOperators.lean](Papers/arxiv_2107_13950/NijenhuisOperators.lean) (§4.1) — `nijenhuisRep`, 2-cocycle `nijenhuisCocycle2`, `NijenhuisNSThreeLie`, and explicit `3 × 3` minor formulas on `ThreeLie.CanonicalThreeDim`.
- [ReynoldsOperators.lean](Papers/arxiv_2107_13950/ReynoldsOperators.lean) (§4.2 theory) — `IsReynoldsOp`, `ReynoldsThreeLieAlgebra`, `ReynoldsDeformed`, twisted Rota-Baxter characterization, `ReynoldsNSThreeLie`, invertible Reynolds/derivation correspondences, and non-scalar invertible witness.
- [ReynoldsLaurentExample.lean](Papers/arxiv_2107_13950/ReynoldsLaurentExample.lean) (§4.2 Example 1) — `LaurentThreeLie`, full-algebra and sign disproofs, and `laurentPosSubalgebra` repair.
- [ReynoldsOmegaExample.lean](Papers/arxiv_2107_13950/ReynoldsOmegaExample.lean) (§4.2 Example 2) — `OmegaInfty`, full-algebra disproof, and `omegaPosSubalgebra` repair.
- [../arxiv-2107.13950.lean](Papers/arxiv_2107_13950/) — Root umbrella re-exporting all eight paper modules.

## Verification

- Build: `lake build`
- Axioms: `lake exe axioms --module 'Papers.arxiv_2107_13950'`
- Linter & module system: `lake exe runLinter --no-build` and `lake exe module-system 'Papers.arxiv_2107_13950'`
