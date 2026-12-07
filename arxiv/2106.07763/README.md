# String Diagrammatic Electrical Circuit Theory

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *String Diagrammatic Electrical Circuit Theory*
- **Author(s)**: Guillaume Boisseau, Paweł Sobociński
- **Copyright**: Copyright © 2021 Guillaume Boisseau, Paweł Sobociński (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.07763 (`arXiv:2106.07763`); DOI: https://doi.org/10.4204/EPTCS.372.13
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes Guillaume Boisseau and Paweł Sobociński, *String Diagrammatic Electrical
Circuit Theory* (`arXiv:2106.07763`), in Lean 4 under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). It builds the free props of Graphical Linear Algebra (`GLA`) and
Graphical Affine Algebra (`GAA`), their denotational semantics in `LinRel` and `AffRel`, the
coloured prop `EECirc` of extended electrical circuits over `RatFunc ℝ`, the impedance calculus,
the Independent Measurement and Superposition Theorems, Kirchhoff's structural invariants, the
Representation Theorem, the Expressivity Theorem, and both the Passive and Full Thévenin Theorems.

All declarations live in `namespace Papers.arxiv_2106_07763` and are exported through
`Papers/arxiv_2106_07763.lean`.

## Formalized Results

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2106_07763` |
| :--- | :--- |
| Section 2: `LinRel`, `AffRel`, `GLA`, `GAA`, semantics, order, duality (`main.tex:172-268`) | `LinRel`, `AffRel`, `LinRel.transpose`, `LinRel.colorSwap`, `GLA`, `GAA`, `GLA.eval`, `GAA.eval`, `GLA.exists_eval_eq`, `GAA.exists_eval_eq`, `GAA.wunit_le_bunit`, `GAA.one_dup`, `GAA.one_del`, `GAA.one_empty` |
| Section 2.1 & Figure 1: `ECirc`, `EECirc`, compositional semantics (`main.tex:270-360`) | `WireType`, `EECirc`, `EECirc.IsBasicCircuit`, `EECirc.toGAA`, `EECirc.eval`, `SemEq`, `SemLe`, `mem_eval_resistor`, `mem_eval_vsource`, `mem_eval_csource`, `mem_eval_inductor`, `mem_eval_capacitor`, `mem_eval_junction`, `mem_eval_cojunction`, `mem_eval_circcounit`, `mem_eval_circunit` |
| Section 3: Impedance boxes & basic component representations (`main.tex:363-386`) | `EECirc.impedanceBox`, `wire_semEq_impedance`, `vsource_semEq_impedance`, `csource_semEq_impedance`, `resistor_semEq_impedance`, `inductor_semEq_impedance`, `capacitor_semEq_impedance` |
| **Lemma** (`lem:impedanceProperties`, `main.tex:395-426`, App. A.1 `main.tex:1042-1068`) | `impedance_series`, `impedance_parallel`, `impedance_bend`, `impedance_closed`, `impedance_loop` |
| **Corollary** (`main.tex:429-464`): directionlessness & polarity reversal | `bend_resistor`, `bend_inductor`, `bend_capacitor`, `bend_vsource`, `bend_csource` |
| **Proposition** (`main.tex:471-556`): classical textbook circuit equivalences (i)–(iv) | `resistors_series`, `gla_series_resistors`, `resistors_parallel`, `gla_parallel_resistors_factor`, `gla_parallel_resistors_scalar`, `csource_par_resistor`, `bend_csource_par_resistor`, `vsources_parallel_eq`, `vsources_parallel_ne` |
| Section 4: Coloured prop `EECirc` & generalized impedance boxes (`main.tex:560-611`) | `EECirc.genImpedance`, `genImpedanceGAA`, `mem_eval_genImpedance` |
| **Observation** (`main.tex:614-625`): breaching walls of impedance boxes | `genImpedance_breach_left`, `genImpedance_breach_right` |
| Section 4.1: Meters, controlled sources, impedance forms & worked example (`main.tex:628-704`) | `mem_eval_voltmeter`, `mem_eval_ampmeter`, `mem_eval_cvsource`, `mem_eval_ccsource`, `voltmeter_semEq_genImpedance`, `ampmeter_semEq_genImpedance`, `ccsource_semEq_genImpedance`, `cvsource_semEq_genImpedance`, `battery_resistor_ammeter_eval` |
| Section 4.2: Ignored meters (`main.tex:721-728`) | `ignored_ampmeter_semEq_wire`, `ignored_voltmeter_semEq_openCircuit` |
| **Theorem** (`thm:im`, Independent Measurement Theorem, `main.tex:730-779`) | `independent_measurement_le`, `independent_measurement_eq`, `shortCircuitedTwoAmmeterCirc`, `independent_measurement_strict_example` |
| Section 4.3: Zeroed controlled sources (`main.tex:788-797`) | `zero_ccsource_semEq_openCircuit`, `zero_cvsource_semEq_wire` |
| **Theorem** (`thm:superposition`, Superposition Theorem & independent-source extension, `main.tex:805-848`) | `superposition_le`, `superposition_eq`, `superposition_with_independent_sources` |
| **Proposition** (`prop:relativePotentials`, Relativity of potentials, `main.tex:865-879`, App. A.2 `main.tex:1071-1151`) | `RespectsRelativePotentials`, `relativity_of_potentials`, `shiftAllVoltagesCirc`, `relativity_of_potentials_diagram` |
| **Proposition** (`prop:conservationCurrents`, Conservation of currents, `main.tex:881-894`) | `RespectsConservationCurrents`, `conservation_of_currents`, `measureTotalCurrentCirc`, `conservation_of_currents_diagram` |
| **Theorem** (`thm:representation`, Representation Theorem, `main.tex:896-908`, App. A.3 `main.tex:1154-1185`) | `onePortImpedanceGAA`, `representation_onePort`, `genOnePortImpedanceGAA`, `representation_genOnePort` |
| Section 5.2: `GAA` generators from textbook elements & measurement-controlled sources (`main.tex:920-965`, `main.tex:977-997`) | `bunitCirc`, `wunitCirc`, `bcounitCirc`, `wcounitCirc`, `bcomultCirc`, `bmultCirc`, `wmultCirc`, `wcomultCirc`, `oneCirc`, `antipodeCirc`, `scalarNNRealCirc`, `scalarXCirc`, `coscalarXCirc`, `invertInfoCirc`, `exists_textbookCircuit_ofGAA`, `expressivity_info`, `vccsource`, `ccvsource` |
| **Theorem** (`thm:expressivity`, Expressivity Theorem, `main.tex:966-975`, App. A.4 `main.tex:1188-1222`) | `EECirc.IsTextbookCircuit`, `expressivity_theorem` |
| **Lemma** (`thm:passive-thevenin`, Passive Thévenin Theorem, App. A.5 `main.tex:1227-1250`) | `extendLinear`, `sympOrth`, `IsLagrangian`, `IsPassive`, `exists_real_lagrangian_passive_of_isResistorOnly`, `passive_thevenin` |
| **Theorem** (`thm:theveninFull`, Thévenin's Theorem, `main.tex:1009-1021`, App. A.5 `main.tex:1252-1272`) | `zeroSources`, `eval_eq_bot_or_real_translate_zeroSources`, `thevenin_theorem` |
| Non-vacuity & sharpness witnesses | `witness_independent_measurement_eq`, `witness_superposition_eq`, `witness_superposition_with_independent_sources`, `witness_expressivity_theorem`, `witness_passive_thevenin`, `witness_thevenin_vsource_resistor`, `witness_thevenin_csource`, `witness_thevenin_empty` |

## Modules

- `Papers/arxiv_2106_07763/Relations.lean`: `LinRel` and `AffRel` over a field `k`, relational
  transpose, color-swap duality, and linear-map function characterizations.
- `Papers/arxiv_2106_07763/GraphicalAlgebra.lean`: `GLA`, `GAA`, compositional semantics,
  inversions/duality, and full expressivity onto `LinRel` and `AffRel`.
- `Papers/arxiv_2106_07763/Circuits.lean`: coloured prop `EECirc`, circuit fragments, impedance
  boxes, combinators (`wire`, `openCircuit`, `cup`, `cap`, `bend`, `par`, `loop`, `closed`), and
  generator semantics.
- `Papers/arxiv_2106_07763/ImpedanceCalculus.lean`: Section 3 impedance calculus, Section 4
  breaching observation, meter/source laws, worked battery–resistor–ammeter calculation, and
  Figure 1 literal-sign counterexamples.
- `Papers/arxiv_2106_07763/Measurement.lean`: relational and circuit-level Independent Measurement
  Theorem (`thm:im`), short-circuited source sharpness example, Superposition Theorem
  (`thm:superposition`) via `LinRel.transpose` duality, and independent-source superposition.
- `Papers/arxiv_2106_07763/Structural.lean`: pointwise and diagrammatic proofs of Relativity of
  Potentials (`prop:relativePotentials`) and Conservation of Currents (`prop:conservationCurrents`).
- `Papers/arxiv_2106_07763/Representation.lean`: Representation Theorem (`thm:representation`) for
  one-port and generalized one-port circuits.
- `Papers/arxiv_2106_07763/ExpressivityInfo.lean`: pure-information-wire expressivity of all `GAA`
  generators using only `EECirc.IsTextbookCircuit`, plus `vccsource` and `ccvsource`.
- `Papers/arxiv_2106_07763/ExpressivityHarnesses.lean`: wire-sorting permutations (`toSortedCirc`,
  `fromSortedCirc`) and electrical port harnesses (`inPortHarness`, `outPortHarness`).
- `Papers/arxiv_2106_07763/Expressivity.lean`: full Expressivity Theorem (`thm:expressivity`).
- `Papers/arxiv_2106_07763/Thevenin.lean`: real base extension (`extendLinear`), real retraction
  (`ratFuncRetract`), symplectic Lagrangian and passivity invariants, Passive Thévenin Lemma
  (`thm:passive-thevenin`), and Full Thévenin's Theorem (`thm:theveninFull`).
- `Papers/arxiv_2106_07763/Witnesses.lean`: unconditional non-degenerate electrical circuit
  witnesses for all headline theorems and boundary-case counterexamples.
- `Papers/arxiv_2106_07763.lean`: root umbrella module exporting all submodules.

## Formalization Notes

1. **Oriented KCL sign in Figure 1 (`main.tex:337,343`, `arXiv:2106.07763`)**:
   In Figure 1 (`fig:circsemantics`), the relational text beside the `GAA` diagrams for `junction`
   (`main.tex:337`) and `cojunction` (`main.tex:343`) writes the unoriented equation
   `i₁ + i₂ + i₃ = 0`, whereas the accompanying `GAA` diagrams in `graffles/junctiongla.pdf` and
   `graffles/cojunctiongla.pdf` use the white comultiplication (`wcomult`, `i₁ = i₂ + i₃`) and
   white multiplication (`wmult`, `i₂ + i₃ = i₁`) without an antipode. Under the literal text
   equation `i₁ + i₂ + i₃ = 0`, current conservation (`prop:conservationCurrents`) fails
   (`Papers.arxiv_2106_07763.junctionLiteralRel_not_conserves_current`) and two parallel unit
   resistors acquire negative equivalent resistance `-1/2` rather than `+1/2`
   (`Papers.arxiv_2106_07763.junctionLiteralRel_parallel_resistors_negative`). Following the
   `GAA` diagrams and all subsequent proofs in Sections 3–5, `EECirc.junction` and
   `EECirc.cojunction` use the oriented equations `i₁ = i₂ + i₃` and `i₂ + i₃ = i₁`.

2. **Non-empty wire-count hypothesis in equality clauses of `thm:im` and `thm:superposition` (`main.tex:749-750,824-826`, `arXiv:2106.07763`)**:
   In **Theorem `thm:im`** (`main.tex:749-750`), when `n = 0` (zero meter outputs), the single-meter
   function hypothesis holds vacuously for every circuit `C : EECirc (info^m) []`, including
   inconsistent circuits with `C.eval = ⊥`, whereas `independentMeasurementsCirc C` evaluates to
   `⊤` (`Papers.arxiv_2106_07763.independent_measurement_eq_zero_counterexample`). Dually, in
   **Theorem `thm:superposition`** (`main.tex:824-826`), when `m = 0` (zero source inputs), the
   single-source function hypothesis holds vacuously while `superpositionCirc C` only emits `0`
   even for source-free circuits whose outputs are unconstrained
   (`Papers.arxiv_2106_07763.superposition_eq_zero_counterexample`). Accordingly, the equality
   theorems `Papers.arxiv_2106_07763.independent_measurement_eq` and
   `Papers.arxiv_2106_07763.superposition_eq` include the sharp hypotheses `0 < n` and `0 < m`,
   while the inclusions `independent_measurement_le` and `superposition_le` hold unconditionally
   for all `m, n : ℕ`.
