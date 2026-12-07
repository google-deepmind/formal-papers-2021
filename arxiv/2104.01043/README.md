# Quantum Algorithms and Oracles with the Scalable ZX-calculus (`arXiv:2104.01043`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **Quantum Algorithms and Oracles with the Scalable ZX-calculus** by Titouan Carette, Yohann D'Anello, and Simon Perdrix (`arXiv:2104.01043`, DOI `10.4204/EPTCS.343.10`), verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.

## Source & Attribution

- **Title**: *Quantum Algorithms and Oracles with the Scalable ZX-calculus*
- **Author(s)**: Titouan Carette, Yohann D'Anello, Simon Perdrix
- **Copyright**: Copyright © 2021 Titouan Carette, Yohann D'Anello, Simon Perdrix (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.01043 (`arXiv:2104.01043v2`); DOI: https://doi.org/10.4204/EPTCS.343.10
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Module Organization

All declarations live in `namespace Papers.arxiv_2104_01043` and are re-exported by [`Papers/arxiv_2104_01043.lean`](Papers/arxiv_2104_01043/):

| Module | Contents | Source (`main.tex`) |
| :--- | :--- | :--- |
| [`Prop.lean`](Papers/arxiv_2104_01043/Prop.lean) | Monochromatic symmetric and compact-closed props (`MonoProp`, `CompactMonoProp`), `ScalableObj`, interleaving/uninterleaving, thickening, multiplexing | §1.1–§1.2 (`104–166`) |
| [`ScalableProp.lean`](Papers/arxiv_2104_01043/ScalableProp.lean) | Free scalable prop `S(P)`, `ScalableHom.strip`, rewiring, **Lemma 1** (`rewiring_lemma`), and rectangular box morphisms (`boxHom`, `strip_boxHom`) | §1.2 (`166–187`) |
| [`NormalForm.lean`](Papers/arxiv_2104_01043/NormalForm.lean) | Thickening `thickenHom`, **Lemma 2** (`normal_form_lemma`), and faithfulness (`strip_injective`) | §1.2 (`188–202`) |
| [`Iteration.lean`](Papers/arxiv_2104_01043/Iteration.lean) | Compact-closed feedback trace (`feedbackTrace`) and **Lemma 3** (`iteration_lemma`) | §1.2, App. (`203–212, 680–702`) |
| [`CPM.lean`](Papers/arxiv_2104_01043/CPM.lean) | Concrete compact-closed props `FHilb₂` (`fhilbProp`) and `CPM₂` (`cpmProp`), partial trace bridges to `Cslib.Quantum`, global-phase equivalence, and `literal_cup_cap_snake_false` | §1.4 (`253–269, 360–370`) |
| [`Arachnids.lean`](Papers/arxiv_2104_01043/Arachnids.lean) | Well-tempered star `★ = 2^{-1/4}`, `hadamardPow`, scalable Z-spiders, X-spiders, and H-boxes with splitting, flexsymmetry, leg-bending, fusion, and color-change laws | §1.3–§1.4 (`214–279`) |
| [`Gates.lean`](Papers/arxiv_2104_01043/Gates.lean) | Scalable bialgebra laws (`rgb`, `hgb`, `hgr`), qubit states (`|0⟩`, `|1⟩`, `|+⟩`, `|-⟩`), and exact matrix bridges for `NOT`, `Z`, `CNOT`, `CZ`, `Toffoli` | §1.3–§1.4 (`251, 286–359`) |
| [`Oracles.lean`](Papers/arxiv_2104_01043/Oracles.lean) | Function arrows, **Lemma 4** (`isBalancedFn_iff_zState`, `injective_iff_zMerge`), red matrix arrows (`rowred`, `colred`, `span_eq_cospan_iff`, `ihad`), yellow matrix arrows (`isBoolSemiModHom_iff_existsUnique_matrix`, `rowyel`, `colyel`), quantum oracles (`U_f`), and diagonal phase oracles (`D_f`) | §2, App. (`372–476, 704–730`) |
| [`Algorithms.lean`](Papers/arxiv_2104_01043/Algorithms.lean) | Diagrammatic verifications of Bernstein–Vazirani, multi-bit Deutsch–Jozsa, and Simon's algorithm (with symmetric `𝔽₂`-matrix construction and even-weight projector witness) | §3.1–§3.3 (`482–580`) |
| [`Grover.lean`](Papers/arxiv_2104_01043/Grover.lean) | **Lemma 5** (`grover_isometry_lemma`), appendix `4 × 2` identity, Grover's algorithm via `iterHom` (Lemma 3) and Lemma 5, probability/asymptotic theorems, `Cslib.Quantum` bridge, and non-vacuity witnesses | §3.4, App. (`581–662, 740–833`) |

## Upstream Reuse

The formalization directly bridges against upstream `Mathlib` and `CslibFrontier` (`Cslib.Quantum`) definitions and theorems:

- **Quantum gates & transforms**: `Cslib.Quantum.Gate.hadamard`, `Gate.not`, `Gate.cnot`, `Gate.toffoli`, `Cslib.Quantum.pauliZ`, `Cslib.Quantum.hadamardTransform`.
- **Partial trace**: `Cslib.Quantum.partialTraceLeft` and `Cslib.Quantum.partialTraceRight`, matched entrywise to `CPMMap.discard` in `CPM.lean`.
- **Query-complexity algorithms**: `Cslib.Quantum.regProb_run_bernsteinVazirani`, `Cslib.Quantum.regProb_run_bernsteinVazirani_zero`, `Cslib.Quantum.regProb_run_grover`, and `Cslib.Quantum.grover_success`, matched to the scalable ZX circuit probabilities in `Algorithms.lean` and `Grover.lean`.

## Main Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2104_01043.*`) |
| :--- | :--- |
| Monochromatic & compact-closed props (§1.1, `104–138`) | `MonoProp`, `CompactMonoProp`, `fhilbProp`, `cpmProp` |
| Scalable construction `S(P)` & `strip` (§1.2, `144–171`) | `ScalableObj`, `ScalableHom`, `ScalableHom.strip`, `strip_injective` |
| **Lemma 1** — Rewiring lemma (`173–175`) | `rewiring_lemma`, `IsRewiring`, `rewireHom` |
| Box morphisms (`177–181`) | `boxHom`, `strip_boxHom`, `boxHom_id`, `boxHom_comp`, `boxHom_tensor` |
| **Lemma 2** — Normal form lemma (`197–199`) | `normal_form_lemma`, `thickenHom` |
| **Lemma 3** — Iteration lemma (`203–210, 680–702`) | `iteration_lemma`, `feedbackTrace`, `iterHom`, `ScalableHom.pow` |
| Scalable arachnids & laws (§1.3–§1.4, `214–279`) | `zSpider`, `xSpider`, `hBox`, `zSpider_split`, `xSpider_split`, `hBox_split`, `zSpider_flexsymmetric`, `xSpider_flexsymmetric`, `hBox_flexsymmetric`, `zSpider_bend_leg`, `xSpider_bend_leg`, `hBox_bend_leg`, `zSpider_fusion`, `xSpider_fusion`, `hBox_fusion`, `hadamardPow_mul_zSpider_mul_hadamardPow` |
| Bialgebra laws, states, gates (`251, 286–359`) | `bialgebra_rgb`, `hBox_zMerge_absorb`, `bialgebra_hgr`, `ketZero_density_apply`, `ketOne_density_apply`, `ketPlus_density_apply`, `ketMinus_density_apply`, `xPhase_pi_eq_gate_not`, `zPhase_pi_eq_pauliZ`, `diagram_cnot_eq_gate_cnot`, `diagram_cz_eq_czMatrix`, `diagram_toffoli_eq_gate_toffoli` |
| Function arrows & **Lemma 4** (`376–405, 704–730`) | `funcArrow`, `funcArrow_apply_xBasisState`, `zEffect_mul_funcArrow`, `zCopy_mul_funcArrow`, `isBalancedFn_iff_zState`, `isBalancedFn_iff_zState_cpm`, `injective_iff_zMerge`, `injective_iff_zMerge_cpm`, `IsBalancedFn.surjective`, `exists_surjective_not_isBalanced` |
| Red matrix arrows, Span/Cospan, `ihad` (`407–434`) | `redArrow`, `redArrow_apply_zero`, `redArrow_mul_xXor`, `redArrow_stackRows`, `redArrow_stackCols`, `span_eq_cospan_iff`, `hadamardPow_mul_redArrow_mul_hadamardPow` |
| Yellow matrix arrows (`451–455`) | `boolAndFun`, `yellowArrow`, `isBoolSemiModHom_iff_existsUnique_matrix`, `yellowArrow_apply_ones`, `yellowArrow_mul_and`, `yellowArrow_stackRows`, `yellowArrow_stackCols` |
| Quantum & diagonal oracles (`456–475`) | `funcArrow_unitary_iff_bijective`, `quantumOracle`, `quantumOracle_involution`, `quantumOracle_unitary`, `quantumOracle_recover_funcArrow`, `quantumOracle_and_eq_toffoli`, `diagOracle`, `diagOracleMulti_eq_diagram`, `diagOracleMulti_from_quantumOracle`, `diagOracleMulti_from_quantumOracle_cpm` |
| Bernstein–Vazirani (§3.1, `482–507`) | `bernsteinVazirani_diag_fhilb`, `bernsteinVazirani_diagram_fhilb`, `bernsteinVazirani_cpm`, `bernsteinVazirani_eq_cslib_prob` |
| Multi-bit Deutsch–Jozsa (§3.2, `508–548`) | `djAmp_eq_diagram`, `deutschJozsa_prob_zero_of_balanced`, `deutschJozsa_prob_zero_of_const`, `deutschJozsa_prob_zero_cpm`, `deutschJozsa_eq_cslib_prob` |
| Simon's algorithm (§3.3, `549–580`) | `IsStrictlyPeriodic`, `simonSymmMatrix`, `exists_symm_ker_span_of_ne_zero`, `exists_bijective_comp_of_strictly_periodic`, `simon_output_eq_uniform_perp`, `no_idempotent_projector_of_self_perp`, `no_idempotent_symm_projector_even_weight` |
| **Lemma 5** & Grover (§3.4, `581–662, 740–833`) | `grover_appendix_matrix_identity`, `grover_isometry_lemma`, `groverStep_eq_conj_groverStepZero`, `grover_prob_eq_cos_sq`, `grover_iterHom_cpm_prob`, `grover_prob_eq_cslib_and_success`, `groverMu_asymptotic` |

Unconditional non-degenerate ground witnesses for the main hypotheses are provided by `witness_balanced_dj`, `witness_injective_zMerge`, `witness_simon_periodic`, and `witness_grover_unique_marked` in [`Grover.lean`](Papers/arxiv_2104_01043/Grover.lean).

## Notational Conventions

- **Lemma 2 rewiring direction (`main.tex:198`)**: On the input side of the normal form, the rewiring morphism has domain `a` and codomain `[1]^{|a|}` (`γ_{a, [1]^{|a|}}`), matching `normal_form_lemma`.
- **Arachnid matrix formulas (`main.tex:273–277`)**: Matrix composition acts right-to-left (`B * A` applies `A` then `B`), while prop composition `D.comp f g` follows left-to-right diagrammatic order; the X-spider formula includes the standard parity phase factor `π` in `e^{i(a_j + π ∑ x_{i,j})}`, verifying all spider fusion, color-change, and bialgebra identities with exact scalar `1`.
- **Appendix Lemma 4 fiber count (`main.tex:720`)**: Each fiber `f⁻¹({y})` of a balanced map `BitString n → BitString m` has cardinality `2^{n - m}`, yielding the exact `2^{(n - m)/2}` scaling after incorporating the well-tempered normalizations of `funcArrow f` and `zState n 0`.
- **Grover angle convention (`main.tex:631, 654–660` vs. `main.tex:741, 810`)**: `groverMu n = 2 * Real.arccos (-1 / √(2^n))` uses radians uniformly, matching the main-text probability formula `cos²((2k + 1) μ / 2)` and asymptotic `μ(n) = π + 2 / √(2^n) + o(1 / √(2^n))`.

## Formalization Notes

Two literal displays in the compiled source (`main.tex`, `arXiv:2104.01043`) require minor mathematical repairs under the paper's standing assumptions; both are accompanied by compiling standard-Lean-axiom counterexamples and repaired proofs:

1. **`CPM₂` compact-closed cup and cap (`main.tex:259`, `arXiv:2104.01043`)**: The text writes the cup and cap of `CPM₂` as `1 ↦ ∑_x |xx⟩⟨xx|` and `ρ ↦ ∑_x ⟨xx|ρ|xx⟩`, omitting the off-diagonal cross terms `|xx⟩⟨yy|`. As verified by `Papers.arxiv_2104_01043.literal_cup_cap_snake_false`, the diagonal-only maps send `|0⟩⟨1|` to `0` and fail the compact-closed snake identity. Using the standard Kraus-lifted compact structure `CPMMap.ofMatrix (fhilbCup n)` and `CPMMap.ofMatrix (fhilbCap n)` in `cpmProp` satisfies all compact-closed axioms and every downstream theorem.
2. **Simon's matrix `h` over `𝔽₂` (`main.tex:572`, `arXiv:2104.01043`)**: The text refers to `h` as an orthogonal projector onto `s^⊥` (satisfying both `hᵀ = h` and `h² = h`). Over `𝔽₂`, however, any nonzero `s` of even Hamming weight satisfies `s · s = 0` (`s ∈ s^⊥`), so no idempotent matrix (`h² = h`) can have both `ker h = {0, s}` and `im h = s^⊥`. This obstruction is proved generally in `Papers.arxiv_2104_01043.no_idempotent_projector_of_self_perp` and witnessed for `n = 2`, `s = (1, 1)` in `Papers.arxiv_2104_01043.no_idempotent_symm_projector_even_weight`. The diagrammatic verification of Simon's algorithm only requires a symmetric matrix (`hᵀ = h`) with `ker h = {0, s}` and `im h = s^⊥`, which exists for every nonzero `s` (even or odd weight) and is constructed in `Papers.arxiv_2104_01043.simonSymmMatrix` and `Papers.arxiv_2104_01043.exists_symm_ker_span_of_ne_zero`, completing `Papers.arxiv_2104_01043.simon_output_eq_uniform_perp` (witnessed on even-weight `s = (1, 1)` by `witness_simon_periodic`).
