# Exponentials of General Multivectors in 3D Clifford Algebras (`arXiv:2104.01905v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Adolfas Dargys and Artūras Acus, *"Exponentials of general multivector (MV) in 3D Clifford algebras"* (`arXiv:2104.01905v1`, `expdim3D.tex`).

## Formalization Notes

All items below concern compiled statements in `expdim3D.tex` (`arXiv:2104.01905v1`, Adolfas Dargys and Artūras Acus, *"Exponentials of general multivector (MV) in 3D Clifford algebras"*). Each discrepancy is verified by an explicit counterexample theorem in [`Papers/arxiv_2104_01905/Errata.lean`](Papers/arxiv_2104_01905/Errata.lean) proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on genuine `CliffordAlgebra (TauCeti.realCliffordForm p q)` carriers, together with an amended theorem in the corresponding section module.

1. **Center square-root domain and branch-2 denominator in `Cl(0, 3)` (`expdim3D.tex:367, 373–376`, Sec. 3.1)**
   - **Printed statement**: Claims that `a_S > 0` and `a_S^2 > a_I^2` hold for all nonzero vector-plus-bivector multivectors, and gives the second branch of `Eq. (3.6)` with denominator `√2 √(a_S - √(a_S^2 - a_I^2))` under `a_S^2 > a_I^2`.
   - **Counterexamples**:
     - `Papers.arxiv_2104_01905.erratum1_cl03_aS_sq_gt_aI_sq_counterexample`: for `e₁ + e₂₃ ≠ 0`, `a_S = 2` and `a_I = -2`, so `a_S^2 = a_I^2`.
     - `Papers.arxiv_2104_01905.erratum1_cl03_branch2_denom_zero_counterexample`: for `e₁ ≠ 0`, both `a_S = 1 > 0` and `a_S^2 > a_I^2 = 0` hold, yet `a_S - √(a_S^2 - a_I^2) = 0`.
   - **Resolution**: `Papers.arxiv_2104_01905.cl03_center_sqrt_neg_branch` (`ExpCl03.lean`) adds the necessary nonvanishing hypothesis `haI : aI ≠ 0`.

2. **Alternative `Cl(1, 2) ↔ Cl(3, 0)` generator mapping (`expdim3D.tex:476–480`, Sec. 4)**
   - **Printed statement**: Lists `e₁ ↔ e₁₂`, `e₂ ↔ e₁₃`, `e₃ ↔ e₁`, `e₁₂ ↔ e₂₃`, `e₁₃ ↔ e₂`, `e₂₃ ↔ e₃` (with `I ↔ I`) as an isomorphism between `Cl(1, 2)` and `Cl(3, 0)`.
   - **Counterexamples**:
     - `Papers.arxiv_2104_01905.erratum2_cl12_to_cl30_alt_impossible`: no `ℝ`-algebra homomorphism `Cl(1, 2) → Cl(3, 0)` maps `e₁ ↦ e₁₂`, because `e₁^2 = 1` in `Cl(1, 2)` while `e₁₂^2 = -1` in `Cl(3, 0)`.
     - `Papers.arxiv_2104_01905.erratum2_cl30_to_cl12_alt_impossible`: no `ℝ`-algebra homomorphism `Cl(3, 0) → Cl(1, 2)` satisfies `e₁ ↦ e₁₂`, `e₂ ↦ e₁₃`, `e₃ ↦ e₁`, and `e₁₂ ↦ e₂₃`, because `e₁₂ * e₁₃ = -e₂₃` in `Cl(1, 2)`.
   - **Resolution**: `Papers.arxiv_2104_01905.cl30ToCl12Iso2Repaired` (`Isomorphisms.lean`) provides the sign-repaired equivalence `Cl(3, 0) ≃ₐ[ℝ] Cl(1, 2)` (`e₁₂ ↦ -e₂₃`, `e₁₃ ↦ -e₂`, `e₂₃ ↦ -e₃`, `I ↦ -I`, verified in `erratum2_cl30_to_cl12_repaired_signs`), and `cl12ToCl30Iso2` provides an alternative `Cl(1, 2) ≃ₐ[ℝ] Cl(3, 0)` mapping `e₁ ↦ e₂`, `e₂ ↦ e₂₃`, `e₃ ↦ e₁₂`.

3. **Vector-plus-bivector determinant formula (`expdim3D.tex:486–491`, Eq. (4.3), Sec. 4.1)**
   - **Printed statement**: Writes `Det(v + B) = (a_S^2 + a_I^2)^2 = a₊^2 + a₋^2`.
   - **Counterexamples**:
     - `Papers.arxiv_2104_01905.erratum3_cl30_det_eq_4_3_counterexample`: at `e₁ + e₂` in `Cl(3, 0)`, `Det(e₁ + e₂) = 4`, whereas `(a_S^2 + a_I^2)^2 = 16` and `a₊^2 + a₋^2 = 2`.
     - `Papers.arxiv_2104_01905.erratum3_cl12_det_eq_4_3_counterexample`: at `2 e₁` in `Cl(1, 2)`, `Det(2 e₁) = 16`, whereas `(a_S^2 + a_I^2)^2 = 256` and `a₊^2 + a₋^2 = 4`.
   - **Resolution**: `Papers.arxiv_2104_01905.cl3012_det_vec_biv` (`ExpCl30Cl12.lean`) proves `Det(v + B) = a_S^2 + a_I^2 = (a₊^2 + a₋^2)^2`.

4. **Nonvanishing vector and bivector components at `|c| = 0` in `Cl(3, 0)` and `Cl(1, 2)` (`expdim3D.tex:516–520`, Sec. 4.1)**
   - **Printed statement**: Claims that when `|c| = 0`, all vector and bivector coefficients of `exp(A)` vanish (`b₁ = b₂ = b₃ = b₁₂ = b₁₃ = b₂₃ = 0`).
   - **Counterexample**: `Papers.arxiv_2104_01905.erratum4_cl30_normC_eq_zero_counterexample` (and `cl30_normC_eq_zero_counterexample`) shows that `A = e₁ + e₁₂` in `Cl(3, 0)` has `|c| = 0`, yet `exp(A) = 1 + e₁ + e₁₂` has `coeff₁ = 1 ≠ 0` and `coeff₁₂ = 1 ≠ 0`.
   - **Resolution**: `Papers.arxiv_2104_01905.exp_cl3012_of_normC_eq_zero` (`ExpCl30Cl12.lean`) proves `(v + B)^2 = 0` and `exp(A) = e^{a₀}(cos a₁₂₃ + I sin a₁₂₃)(1 + v + B)`.

5. **Nonvanishing vector and bivector components at `a₊^2 = a₋^2 = 0` in `Cl(2, 1)` (`expdim3D.tex:625–628`, Sec. 5.1)**
   - **Printed statement**: Claims that the vector and bivector components of `exp(A)` vanish when `a₊^2 = 0` and `a₋^2 = 0` simultaneously.
   - **Counterexample**: `Papers.arxiv_2104_01905.erratum5_cl21_both_zero_counterexample` shows that `A = e₂ + e₃` in `Cl(2, 1)` satisfies `a₊^2 = a₋^2 = 0`, yet `exp(A) = 1 + e₂ + e₃` has `coeff₂ = 1 ≠ 0` and `coeff₃ = 1 ≠ 0`.
   - **Resolution**: `Papers.arxiv_2104_01905.exp_cl21_of_both_zero` (`ExpCl21.lean`) retains the linear `v + B` terms.

6. **Missing pseudoscalar `I` in complexified `sin A` for `Cl(0, 3)` and `Cl(2, 1)` (`expdim3D.tex:770`, Eq. (7.2), Sec. 7)**
   - **Printed statement**: Prints `sin A = (i / 2)(exp(-i I A) - exp(i I A))` for complexified `Cl(0, 3)` and `Cl(2, 1)`.
   - **Counterexamples**: `Papers.arxiv_2104_01905.erratum6_cl03_sin_eq_7_2` and `erratum6_cl21_sin_eq_7_2` (from `erratum6_cl03_cl21_sin_eq_7_2`) show that at `A = 1`, the printed expression evaluates to `(sin 1) • I`, whereas `gaSinC 1 = (sin 1) • 1 ≠ (sin 1) • I`.
   - **Resolution**: `Papers.arxiv_2104_01905.gaSinC_eq_cl03_cl21` (`TrigAndHyp.lean`) restores the pseudoscalar factor to `(i I / 2)(exp(-i I A) - exp(i I A))`.

7. **Rotating-frame Pauli–Schrödinger derivation and resonance sign (`expdim3D.tex:872–875, 885, 891–896, 910–913, 923`, Sec. 8.1)**
   - **(a) Intermediate `S̃ B(t) S` (`expdim3D.tex:872–874`)**: Writes `+ B₁ sin(σ ω t)(e₂ cos ωt + σ e₁ sin ωt)` in the final term instead of `+ B₁ sin(σ ω t)(-e₂ cos ωt + σ e₁ sin ωt)` (omitting the minus sign on `e₂ cos ωt`, or equivalently `-B₁ sin(σ ω t)(e₂ cos ωt - σ e₁ sin ωt)`; flipping only `+ σ e₁ sin ωt` to `- σ e₁ sin ωt` yields `e₁ cos(2ωt) + σ e₂ sin(2ωt) ≠ e₁` at `B₀ = 0, B₁ = 1, σ = 1`, refuted by `Papers.arxiv_2104_01905.erratum7a_single_sign_flip_counterexample`). Refuted at `σ = 1, B₀ = 0, B₁ = 1, ω = 1, t = π/4` by `Papers.arxiv_2104_01905.erratum7a_rotatingFrame_printed_counterexample`; intermediate identity proved in `erratum7a_rotatingFrame_repaired_intermediate` and reduced to `B₁ e₁ + B₀ e₃` in `rotatingFrame_magneticField`.
   - **(b) `Eq. (8.5)` (`expdim3D.tex:885`)**: Omits the time factor `t` inside `exp(...)`. Refuted by `Papers.arxiv_2104_01905.erratum7b_eq_8_5_missing_t_counterexample`; repaired in `pauliSchrodingerSolution` and `hasDerivAt_pauliSchrodingerSolution`.
   - **(c) `Eq. (8.6)` (`expdim3D.tex:891–896`)**: Writes `α t / 2` and `α⁻¹` instead of `α t` and `(2 α)⁻¹`. Refuted by `Papers.arxiv_2104_01905.erratum7c_eq_8_6_printed_counterexample` (showing non-unitarity `1 + 3 sin²(1/2) > 1` and ODE failure); repaired in `pauliSchrodingerSolution_eq_expanded`.
   - **(d) `Eq. (8.7)` (`expdim3D.tex:910–913`)**: Omits `ω₁ / (2 α)` and writes `α t / 2` inside both factors and `cos`/`sin`. Refuted by `Papers.arxiv_2104_01905.erratum7d_eq_8_7_printed_counterexample`; repaired in `spinDownComponent_pauliSchrodinger`.
   - **(e) Anticlockwise resonance condition (`expdim3D.tex:923`)**: Prints `ω - ω₀ = 0` for anticlockwise rotation (`σ = 1`) instead of `ω + ω₀ = 0`. Refuted by `Papers.arxiv_2104_01905.erratum7e_anticlockwise_resonance_counterexample`; repaired in `resonance_anticlockwise`.

8. **Even-subalgebra correspondence arrays `Cl⁺(1, 3) ↔ Cl(3, 0)` (first array) and `Cl⁺(3, 1) ↔ Cl(3, 0)` (fourth array) (`expdim3D.tex:962–967, 988–993`, Sec. 8.2)**
   - **Printed statements**: The first correspondence array (`expdim3D.tex:962–967`) lists `e₁₂ ↔ e₁`, `e₁₃ ↔ e₂`, `e₂₃ ↔ e₁₂`; the fourth array (`expdim3D.tex:988–993`) lists `e₁₄ ↔ e₃`, `e₂₄ ↔ e₂`, `e₃₄ ↔ e₁`, `e₁₂ ↔ e₂₃`.
   - **Counterexamples**:
     - `Papers.arxiv_2104_01905.erratum8_cl13_table1_impossible`: incompatible with `e₁₂ e₁₃ = -e₂₃` in `Cl⁺(1, 3)` vs `e₁ e₂ = e₁₂` in `Cl(3, 0)`.
     - `Papers.arxiv_2104_01905.erratum8_cl31_table4_impossible`: incompatible with `e₁₄ e₂₄ = e₁₂` in `Cl⁺(3, 1)` vs `e₃ e₂ = -e₂₃` in `Cl(3, 0)`.
   - **Resolution**: `Papers.arxiv_2104_01905.cl13EvenToCl30Iso1Repaired` and `cl31EvenToCl30Iso2Repaired` (`Isomorphisms.lean`, summarized in `erratum8_even_repaired_signs`) negate the three bivectors and the 4D pseudoscalar.

9. **Coordinate-free `H` and `Cl(0, 3)` `a_±` formulas (`expdim3D.tex:1024, 1031–1032`, Eqs. (9.2)–(9.3), Sec. 9)**
   - **Printed statements**: `Eq. (9.2)` (`expdim3D.tex:1024`) writes `H = a^2 + B^2 + 2 i I (a ∧ B)` (missing the square on `H`); `Eq. (9.3)` (`expdim3D.tex:1031–1032`) writes `a₊ = √(a^2 - B^2 + 2 I (a ∧ B))` and `a₋ = √(a^2 - B^2 - 2 I (a ∧ B))` in `Cl(0, 3)`.
   - **Counterexamples**:
     - `Papers.arxiv_2104_01905.erratum9a_eq_9_2_h_vs_hSq_counterexample`: at `v = 2 e₁, B = 0` in `Cl(3, 0)`, the printed RHS equals `4`, whereas any square root `H` of `H² = 4` satisfies `H = ±2 ≠ 4`.
     - `Papers.arxiv_2104_01905.erratum9b_eq_9_3_cl03_counterexample`: at `v = e₁, B = 0` in `Cl(0, 3)`, both printed radicands equal `-1`, whereas `a₊^2 = a₋^2 = 1`.
   - **Resolution**: `Papers.arxiv_2104_01905.hSqCoords_coordinateFree`, `cl03_aPos_sq_coordinateFree`, `cl03_aNeg_sq_coordinateFree`, and `cl03_aPos_aNeg_eq_sqrt_coordinateFree` (`Applications.lean`).

### Typographical / Notational Formalization Notes

- `Eq. (2.3)` (`expdim3D.tex:265`) prints `ba_3`, `ba_{13}`, and `a_{123}` for `b_3`, `b_{13}`, and `b_{123}` (corrected immediately in `Theorem 3.1`, `expdim3D.tex:282`).
- `expdim3D.tex:398, 522, 634` write `a_0 ≡ s` and `a_{123} ≡ S` when comparing with the center square-root parameters of `[AcusDargysPreprint2020]`, referring to the center coefficients `a_S, a_I`; similarly `expdim3D.tex:401, 637` print `a_- = a_S - a_I = 0` for `a_-^2 = a_S - a_I = 0`.
- `Eq. (9.1)` (`expdim3D.tex:1012–1014`) uses `a_{31} = -a_{13}` while earlier sections use increasing-index `a_{13}`, formalized in `hSqCoords`/`hConjSqCoords` with `+ i a₁₃` / `- i a₁₃`.
- In Appendix A (`expdim3D.tex:1219`), the printed numerical `e₂`-coefficient of `sin A''` (`0.2887099`) differs in the seventh decimal place from `0.28870899...`.

## Source & Attribution

- **Title**: *Exponentials of general multivector (MV) in 3D Clifford algebras*
- **Author(s)**: Adolfas Dargys, Arturas Acus
- **Copyright**: © Vilnius University (verbatim source notice: `\copyright\ Vilnius University\\[24pt]`)
- **Source**: https://arxiv.org/abs/2104.01905v1 (`arXiv:2104.01905v1`); arXiv math.RA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Canonical carriers**: Real 3D and 4D Clifford algebras are modeled by `CliffordAlgebra (TauCeti.realCliffordForm p q)`, with even subalgebras `CliffordAlgebra.even (TauCeti.realCliffordForm p q)`, scalar extraction via `CliffordAlgebra.scalarTrace`, normed exponential `NormedSpace.exp`, complexification `TauCeti.CliffordAlgebra.ofBaseChangeAux`, and quaternion/matrix representations from `TauCeti`.
- **Coverage**: Formalizes all compiled mathematical content across Sections 2–9 and Appendix A of `expdim3D.tex`:
  - **Sec. 2 (`Notation`)**: Inverse-degree lexicographic basis, anticommutation relations (`Eq. (2.1)`), coordinate expansion `mkMV` / `coeff*` (`Eqs. (2.2)–(2.3)`), involutions, and full geometric product `mkMV_mul`.
  - **Secs. 3–5 (`Theorems 3.1, 4.1, 5.1`)**: Exact coordinate exponentials in `Cl(0, 3)`, `Cl(3, 0)`, `Cl(1, 2)`, and `Cl(2, 1)` proved via the ODE uniqueness criterion (`Eq. (3.3)`), uniform `Real.sinc`/`cl21Si`/`cl21Co` extensions across degenerate loci, center square roots, determinant factorizations, the nilpotent `|c| = 0` exponential in `Cl(3, 0)`/`Cl(1, 2)`, and `Cl(1, 2) ≃ₐ[ℝ] Cl(3, 0)`.
  - **Sec. 6 (`ParticularCases`)**: Pure bivector, pure vector, and scalar-plus-pseudoscalar exponentials (including hyperbolic, trigonometric, and null cases) across all four 3D signatures, plus `exp A * exp (-A) = 1`.
  - **Sec. 7 (`TrigAndHyp` & `Determinant`)**: Power-series commutativity at a shared argument, real and complexified GA hyperbolic/trigonometric functions (`Eqs. (7.1)–(7.5)`), multivector adjugate/determinant/inverse (`Eqs. (7.6)–(7.7)`), and multiplicativity of `mvDet`.
  - **Sec. 8 (`Applications` & `Isomorphisms`)**: Rotating-frame solution of the Pauli–Schrödinger equation (`Eqs. (8.1)–(8.6)`), spin-down projection, transition probability (`Eqs. (8.7)–(8.8)`), and Rabi resonance (`expdim3D.tex:921–925`), clockwise vs. anticlockwise resonance positions (Fig. 1), and the even-subalgebra isomorphisms `Cl⁺(1, 3), Cl⁺(3, 1) ≃ₐ[ℝ] Cl(3, 0)`.
  - **Sec. 9 (`Applications`)**: Complex scalars `H²`, `(H*)²`, the 81-term identity `H² (H*)² = |c|²` (`Eq. (9.1)`), and repaired coordinate-free forms (`Eqs. (9.2)–(9.3)`).
  - **Appendix A (`Appendix`)**: Numerical test multivectors `A'` and `A''`, exact determinant `Det(A') = 71129` and bracket `16 < 71129^(1/4) < 17`, strict decrease `Det(A''^n) → 0`, degree-`≤ 6` Taylor remainder norm bounds (`< 1/100` and `< 1/1000`), exact rational coefficients of `gaCosh6 A''` and `gaCos6 A''`, invertibility of `cosh A''` and `cos A''`, and pairwise commutativity of all 13 evaluated functions. (Note: the paper's symbolic Mathematica check remarks and 8-significant-figure floating-point tables are backed by exact algebraic proofs, rigorous operator-norm remainder bounds, and exact rational truncations rather than floating-point approximation tables.)
  - **Discrepancies repaired and refuted (`Errata` & `## Formalization Notes`)**: Nine verified statement discrepancies in intermediate remarks, correspondence arrays, determinant factorizations, complexified `sin A`, Pauli–Schrödinger formulas, and coordinate-free `H`/`a_±` formulas are refuted on genuine Clifford-algebra carriers in `Papers.arxiv_2104_01905.Errata` and proved in amended form in the main modules.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers.arxiv_2104_01905`](Papers/arxiv_2104_01905/) | Root umbrella exporting all formalization modules |
| [`Papers.arxiv_2104_01905.Basic`](Papers/arxiv_2104_01905/Basic.lean) | Basis elements, `mkMV`/`coeff*`/`ext_mv`, involutions, `mvAdj`/`mvDet`, ODE uniqueness, `sinc`/`sinhc` calculus |
| [`Papers.arxiv_2104_01905.Algebra3D`](Papers/arxiv_2104_01905/Algebra3D.lean) | Signature weights, squares, pseudoscalar centrality, `mkMV_mul`, involution coordinate rules |
| [`Papers.arxiv_2104_01905.Determinant`](Papers/arxiv_2104_01905/Determinant.lean) | `mvDetReal`, coordinate formula, multiplicativity across all 3D signatures, `mvInv` |
| [`Papers.arxiv_2104_01905.ExpCl03`](Papers/arxiv_2104_01905/ExpCl03.lean) | `Cl(0, 3)` exponential (`Theorem 3.1`), center square roots, special cases |
| [`Papers.arxiv_2104_01905.ExpCl30Cl12`](Papers/arxiv_2104_01905/ExpCl30Cl12.lean) | `Cl(3, 0)` and `Cl(1, 2)` exponentials (`Theorem 4.1`), `|c| = 0` nilpotent exponential |
| [`Papers.arxiv_2104_01905.ExpCl21`](Papers/arxiv_2104_01905/ExpCl21.lean) | `Cl(2, 1)` exponential (`Theorem 5.1`), `cl21Si`/`cl21Co`, center square roots, special cases |
| [`Papers.arxiv_2104_01905.Isomorphisms`](Papers/arxiv_2104_01905/Isomorphisms.lean) | `Cl(1, 2) ≃ₐ[ℝ] Cl(3, 0)` and `Cl⁺(1, 3), Cl⁺(3, 1) ≃ₐ[ℝ] Cl(3, 0)` with `exp` compatibility |
| [`Papers.arxiv_2104_01905.ParticularCases`](Papers/arxiv_2104_01905/ParticularCases.lean) | Pure bivector, pure vector, and scalar+pseudoscalar exponentials and inverse checks |
| [`Papers.arxiv_2104_01905.TrigAndHyp`](Papers/arxiv_2104_01905/TrigAndHyp.lean) | Power-series commutativity and real/complexified GA hyperbolic & trigonometric functions |
| [`Papers.arxiv_2104_01905.Applications`](Papers/arxiv_2104_01905/Applications.lean) | Pauli–Schrödinger Rabi oscillations (`Sec. 8.1`) and coordinate-free `H²`, `a_±²` (`Sec. 9`) |
| [`Papers.arxiv_2104_01905.Appendix`](Papers/arxiv_2104_01905/Appendix.lean) | Appendix A `A'`, `A''`, `Det` bounds, norm/Taylor remainder bounds, invertibility, commutativity |
| [`Papers.arxiv_2104_01905.Errata`](Papers/arxiv_2104_01905/Errata.lean) | Concrete Clifford-algebra counterexamples refuting the nine source discrepancies |
| [Formalization Notes](#formalization-notes) | Detailed catalogue of statement discrepancies and formalization notes |

## Key Formalized Declarations

- `Papers.arxiv_2104_01905.eq_exp_of_hasDerivAt`: ODE uniqueness for `NormedSpace.exp` (`Eq. (3.3)`).
- `Papers.arxiv_2104_01905.exp_cl03`, `exp_cl03_of_ne_zero`: `Theorem 3.1` (`Cl(0, 3)`).
- `Papers.arxiv_2104_01905.exp_cl30`, `exp_cl12`, `exp_cl3012_of_normC_eq_zero`: `Theorem 4.1` and `|c| = 0` nilpotent formula (`Cl(3, 0)` and `Cl(1, 2)`).
- `Papers.arxiv_2104_01905.exp_cl21`, `exp_cl21_of_ne_zero`: `Theorem 5.1` (`Cl(2, 1)`).
- `Papers.arxiv_2104_01905.cl12ToCl30Iso1`, `cl12ToCl30Iso2`, `cl30ToCl12Iso2Repaired`, `cl13EvenToCl30Iso2`, `cl13EvenToCl30Iso1Repaired`, `cl31EvenToCl30Iso1`, `cl31EvenToCl30Iso2Repaired`: 3D and 4D-even algebra isomorphisms.
- `Papers.arxiv_2104_01905.mvDetReal_mul`, `mul_mvInv`, `mvInv_mul`: determinant multiplicativity and two-sided inverse.
- `Papers.arxiv_2104_01905.gaCosh_sq_sub_gaSinh_sq`, `gaCos_sq_add_gaSin_sq`, `gaTanh_mul_gaCosh`, `gaTan_mul_gaCos`: GA hyperbolic and trigonometric identities.
- `Papers.arxiv_2104_01905.hasDerivAt_pauliSchrodingerSolution`, `spinDownComponent_normSq`, `rabi_resonance_prob`, `fig1_resonance_positions`: Pauli–Schrödinger ODE solution and Rabi resonance.
- `Papers.arxiv_2104_01905.hSqCoords_mul_hConjSqCoords`, `hSqCoords_coordinateFree`, `cl03_aPos_sq_coordinateFree`, `cl03_aNeg_sq_coordinateFree`: coordinate-free `H²` and `a_±²`.
- `Papers.arxiv_2104_01905.mvDetReal_mvAPrime0`, `tendsto_mvDetReal_mvADoublePrime_pow`, `norm_gaCosh_sub_gaCosh6_mvADoublePrime`, `commute_ga_functions_appendix`: Appendix A bounds and commutativity.
