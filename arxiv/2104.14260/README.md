# Gödel's Incompleteness Theorems for Hereditarily Finite Sets (`arXiv:2104.14260v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lawrence C. Paulson, *"A Machine-Assisted Proof of G\"odel's
Incompleteness Theorems for the Theory of Hereditarily Finite Sets"*, Review of Symbolic Logic 7:3
(2014), 484–498 (`arXiv:2104.14260v1`). All definitions, intermediate constructions, and theorems
from `logic-paper.tex` are formalized inside
`namespace Papers.arxiv_2104_14260` under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *A Machine-Assisted Proof of G\"odel's Incompleteness Theorems for the Theory of Hereditarily Finite Sets*
- **Author(s)**: Lawrence C. Paulson
- **Copyright**: Copyright © 2021 Lawrence C. Paulson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.14260 (`arXiv:2104.14260v1`); DOI: https://doi.org/10.1017/S1755020314000112; Review of Symbolic Logic 7:3 (2014), 484–498
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Role of `extraAxiom` (Paulson Footnote 2)**: Paulson's Hilbert calculus `HFThm extraAxiom H A`
  is parameterized by an arbitrary formula `extraAxiom : HFFormula`. As noted in Footnote 2 of the
  paper (`logic-paper.tex` lines 340–345), soundness in `HFSet` (`∀ e, extraAxiom.evalIn HFSet e`)
  is not required for `goedel_I_half`, `hbl1`, `hbl2`, `hbl3`, `loeb_thm`, `sigma_completeness`, or
  `goedel_II`, nor for pure-HF (`extraAxiom = .tru`), whereas `pf_quot_imp_hfthm`,
  `proved_iff_proved_Pf`, and the unrefutability/truth parts of `goedel_I` explicitly assume
  validity of `extraAxiom` in `HFSet`. The module `SecondIncompleteness` proves that this
  assumption is indispensable even for consistent extensions (`extraAxiom = pfForm .tru (quotFm .fls)`).

## Main Results & Source Correspondence

| Paper Reference (`logic-paper.tex`) | Lean Declaration(s) (`Papers.arxiv_2104_14260`) |
|:--- |:--- |
| `(HF1)`–`(HF3)`, Ackermann ordering (Secs. 3, 7) | `HFSet`, `HFSet.hf1`–`hf3`, `HFSet.ackermannEquiv` |
| Nominal syntax `tm`, `fm`, `subst_fm`, `SUBS` (Secs. 2–3) | `HFTerm`, `HFFormula`, `HFFormula.subst`, `HFFormula.subset` |
| Calculus `hfthm` & `Extensionality` (Sec. 3) | `HFThm`, `LinearHFThm`, `HFThm.sound`, `HFThm.complete`, `HFThm.extensionality` |
| Strict & general `Σ` (`ss_fm`, `Sigma_fm`), `IsDelta` (Secs. 1, 3) | `IsStrictSigma`, `IsSigma`, `IsDelta`, `SigmaCompleteness` |
| `Sigma_fm_imp_thm`, `eqn:true`, `eqn:false` (Secs. 1, 3) | `sigmaFm_imp_hfthm`, `sigmaFm_subst_imp_hfthm`, `deltaFm_subst_neg_imp_hfthm` |
| `MakeForm` / `MakeFormP`, `AbstForm`, `SubstForm` (Sec. 4) | `MakeFormIn`/`makeFormForm`, `AbstFormIn`, `SubstFormIn`, `IsTermIn`, `IsFormIn` |
| `proved_iff_proved_Pf`, `PfP` (Sec. 4) | `PfIn`/`pfForm`, `pfIn_hfSet_iff`, `hbl1`, `proved_iff_proved_Pf`, `hbl2` |
| `KRP`, `prove_KRP`, `KRP_unique`, `diagonal` (Sec. 5) | `KRPIn`/`krpForm`, `prove_KRP`, `krp_unique`, `diagonal` |
| `Goedel_I` (Sec. 5, Fig. 1) | `goedel_I`, `goedel_I_half`, `goedel_I_tru` |
| Section 6 capture counterexample & valid `QR` replacement | `sec6_capture_counterexample`, `sec6_pf_step1_hfthm`, `sec6_pf_step2_hfthm` |
| `QR` (`eqn:Q0`, `eqn:Q1`), non-functionality, `H` (Secs. 6–7) | `QRIn`/`qrForm`, `exists_qrIn`, `qrIn_multi_valued`, `HQIn`/`hqForm`, `HQIn.unique` |
| `eqn:star`, `eqn:star-in`, `eqn:star-eq`, `all2` step (Secs. 6–7) | `eqn_star_in`, `eqn_star_eq`, `eqn_star_in_hfthm`, `eqn_star_eq_hfthm`, `eqn_star_in_and_subset_hfthm`, `sigma_completeness` |
| `HBL3`, Löb's theorem, Gödel II, consistency (Sec. 6) | `hbl3`, `loeb_thm`, `goedel_II`, `goedel_II_formalized`, `not_hfthm_fls_tru`, `goedel_II_tru` |
| Footnote 2 necessity witness | `consistent_pf_tru_fls`, `omega_inconsistent_pf_fls`, `not_pf_quot_imp_hfthm_pf_tru_fls` |

## Module Map

| Module | Summary |
|:--- |:--- |
| `Papers.arxiv_2104_14260` (`Papers/arxiv_2104_14260.lean`) | Umbrella module re-exporting all paper modules |
| `HFSet.lean` | Canonical hereditarily finite sets $V_\omega$, `(HF1)`–`(HF3)`, Ackermann isomorphism |
| `Syntax.lean` | Nominal $\alpha$-quotient `HFFormula`, de Bruijn syntax, Tarski evaluation `evalIn` |
| `ModelSetTheory.lean` | `IsHFModel`, internal separation, `IsOrdIn`, `IsSeqIn`, `OrdAddIn` |
| `Calculus.lean` | 9-rule calculus `HFThm`, deduction theorem, soundness, `LinearHFThm` |
| `Completeness.lean` | First-order completeness `HFThm.complete` and elementary set equivalences |
| `SyntaxCoding.lean` | Gödel codes `q*`, pseudo-coding `vquotTerm`/`vquotFm`, `IsVarCodeIn`, `IsConstTermIn` |
| `Sigma.lean` | `IsStrictSigma`, `IsSigma`, `IsDelta`, `eqForm`, closure properties |
| `FormulaCoding.lean` | `AbstTermIn` / `abstTermForm`, uniqueness and de Bruijn term agreement |
| `AbstFormCoding.lean` | `AbstFormIn` / `abstFormForm`, uniqueness and free-variable characterization |
| `SubstitutionCoding.lean` | `SubstTermIn` / `substTermForm`, constancy, and Section 6 capture counterexample |
| `SigmaCompleteness.lean` | Positive negation `neqForm`/`nonMemForm`, `IsDelta` closure, `HFSet.toConstTerm`, `sigmaFm_imp_hfthm` |
| `SubstFormCoding.lean` | `SubstFormIn` / `substFormForm`, uniqueness, constructors, `IsSigma` status |
| `WellFormedCoding.lean` | `MakeFormIn`, `IsTermIn`, `IsFormIn`, abstraction totality, `IsSigma` status |
| `QuotationRel.lean` | Unrestricted `QRIn`, non-functionality, single-valued `HQIn`, `HQIn.qrIn` |
| `DiagonalKRP.lean` | `KRPIn` / `krpForm`, `prove_KRP`, `krp_unique`, `diagonal` |
| `AxiomCoding.lean` | Coded axiom schemas `IsBoolAxIn`..`IsExtraAxIn`, `IsAxiomIn`, `IsSigma` status |
| `ProofPredicate.lean` | Provability predicate `PfIn` / `pfForm`, `pfIn_hfSet_iff`, `hbl1`, `proved_iff_proved_Pf`, `hbl2`, `PfIn.subst` |
| `FirstIncompleteness.lean` | `goedel_I`, `goedel_I_half`, `goedel_I_tru`, Section 6 replacement sequence |
| `CodedSigmaCompleteness.lean` | `OrdAddIn.comm`, simultaneous `k₁ + k₂` induction, bounded quantifier step, `sigma_completeness` |
| `SecondIncompleteness.lean` | `hbl3`, `loeb_thm`, `goedel_II`, `not_hfthm_fls_tru`, consistent $\omega$-inconsistent witness |

## Build & Verification

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2104_14260'
```
