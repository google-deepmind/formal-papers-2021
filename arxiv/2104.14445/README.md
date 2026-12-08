# Trakhtenbrot's Theorem in Coq: Finite Model Theory through the Constructive Lens

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dominik Kirst and Dominique Larchey-Wendling, *Trakhtenbrot's Theorem in Coq: Finite Model Theory through the Constructive Lens* (`arXiv:2104.14445v5`, *Logical Methods in Computer Science*, Volume 18, Issue 2, 2022).

All definitions, reductions, decision procedures, enumerations, lemmas, theorems, corollaries, and synthetic undecidability observations in the compiled paper are formalized in `namespace Papers.arxiv_2104_14445` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with every reduction function, decision procedure, enumeration, and finite-model construction implemented computably (no `noncomputable` declarations and no external megatheorems).

## Scope

- **Computability**: Every computational `def` — reductions, deciders, enumerations, finite quotients, weak powersets, and hereditarily finite set encodings — is computable (`Prop`-level proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); zero `noncomputable` declarations).
- **Completeness**: Covers all compiled mathematical content across Sections 2–7 of `paper.tex` (`arXiv:2104.14445v5`), including:
  - Synthetic decidability, enumerability, many-one reductions, `BPCP`, and constructive finiteness (finite PHP without discreteness, well-foundedness of strict orders, finite decidable quotients, finite discrete bijections, weak powerset).
  - Equality-free constructive first-order logic in unscoped de Bruijn syntax, Tarski semantics, decidability of finite satisfaction, and `SAT`/`FSAT`/`FSAT'`/`FSATEQ`.
  - Direct reduction `BPCP ⪯ FSATEQ(Σ_BPCP; ≡)` (Theorem 3.1, Lemmas 3.2–3.3), plus a bridge equivalence to `PostCorrespondence.Instance.HasFiniteSolution` on non-empty Boolean tiles.
  - Constructive finite model theory: bounded first-order indistinguishability, bisimulation and finite convergence (Theorems 4.3–4.5), model discreteness removal `FSAT ↔ FSAT'` (Theorem 4.7), equality elimination `FSATEQ ⪯ FSAT` (Theorem 4.8), discrete-to-finite signature conversion (Lemma 4.9), function elimination (Lemma 4.10), bounded-arity relational compression (Lemma 4.11, Fact 4.12), hereditarily finite set compression `FSAT'(∅; {P^n}) ⪯ FSAT(∅; {∈^2})` and `reln_hfs` (Theorems 4.13–4.14, realized computably via Ackermann coding on `ℕ`), discrete-to-binary reduction (Theorem 4.15), and non-monadic embeddings (Lemma 4.16, Fact 4.17).
  - Decidability of finite satisfiability for fixed finite domains, monadic relational signatures, monadic function removal, discrete monadic and propositional signatures, and the sharp Boolean discernability characterization (Section 5).
  - Final signature classification: enumerability of `FSAT` for data-type signatures (Theorem 6.1), Full Monadic FOL decidability (Theorem 6.2), Full Trakhtenbrot's Theorem `BPCP ⪯ FSAT(Σ)` (Theorem 6.3), and the synthetic undecidability / non-co-enumerability consequences (Observation 6.4).
  - Application to separation logic (`SL` and `MSL`): forward and backward model translations (Lemmas 7.2–7.3), the reduction chain `FSAT' ⪯ FSAT'_c ⪯ MSLSAT ⪯ SLSAT` (Theorem 7.4, proved both for the literal `paper.tex` separating conjunction and for the disjoint-heap variant `SLSATDisj`), and `BPCP ⪯ SLSAT` (Corollary 7.5, Observation 7.6).
- **Formalization notes**: See `## Formalization Notes` below.

## Formalization Notes

- **Dual formalization of Separation Logic `*` (Definition 7.1, Theorem 7.4, Corollary 7.5)**: Definition 7.1 in `arXiv:2104.14445v5` writes the heap-splitting semantics of the separating conjunction `*` without an explicit disjointness side-condition on the two subheaps. To stay faithful to the printed text while also covering the standard disjoint-heap semantics, `SeparationLogic.lean` provides both the verbatim semantics (`SLForm.Sat`, `SLSAT`) and the disjoint-split variant (`SLForm.SatDisj`, `SLSATDisj`), and both Theorem 7.4 (`mslsat_reduces_slsat` / `mslsat_reduces_slsatDisj`) and Corollary 7.5 (`fsat'_discrete_reduces_slsat` / `fsat'_discrete_reduces_slsatDisj`, `bpcp_reduces_slsat` / `bpcp_reduces_slsatDisj`) are verified for both versions.
- **Explicit binary/discrete signature qualification in Corollary 7.5**: The reduction from `FSAT'(Σ)` to `SLSAT` (and `SLSATDisj`) factors through the discrete-to-binary signature reduction (Theorem 4.15) followed by Theorem 7.4 on the binary relational signature. Accordingly, `fsat'_discrete_reduces_slsat` (and `fsat'_discrete_reduces_slsatDisj`) explicitly records the discreteness assumption (`[DecidableEq S.Funcs] [DecidableEq S.Preds]`) on `Σ`, alongside the direct binary-signature reductions `fsat_binary_reduces_slsat` and `fsat_binary_reduces_slsatDisj`.

## Module Map

| File | Paper Sections | Key Declarations |
|:--- |:--- |:--- |
| [Papers/arxiv_2104_14445.lean](Papers/arxiv_2104_14445/) | Umbrella | Exports all modules below |
| [Papers/arxiv_2104_14445/Defs.lean](Papers/arxiv_2104_14445/Defs.lean) | §§2.2–2.3 | `SyntheticDecidable`, `OptEnum`, `ManyOneRed`, `BPCP`, `instDecidableBPCPDeriv`, `ListFinite`, `php_rel`, `wf_strict_order_finite`, `decidable_equiv_fin_quotient`, `finite_discrete_equiv_fin`, `finite_weak_dec_powerset` |
| [Papers/arxiv_2104_14445/FirstOrder.lean](Papers/arxiv_2104_14445/FirstOrder.lean) | §2.4 | `FOSig`, `FOTerm`, `FOForm`, `FOModel`, `FOForm.Sat`, `FOForm.decidableSat`, `SAT`, `FSAT`, `FSAT'`, `FSATEQ`, `FSATIn`, `FSAT'c` |
| [Papers/arxiv_2104_14445/BPCPToFSATEQ.lean](Papers/arxiv_2104_14445/BPCPToFSATEQ.lean) | §3 | `sigBPCP`, `bpcpEncode`, `sigBPCP_encode_sound`, `sigBPCP_encode_complete`, `bpcp_reduces_fsateq`, `postCorrespondence_hasFiniteSolution_iff_bpcp` |
| [Papers/arxiv_2104_14445/DiscreteModels.lean](Papers/arxiv_2104_14445/DiscreteModels.lean) | §§4.1–4.2, §4.3 | `foIndist`, `fomOp`, `fom_eq_fol_characterization`, `fom_eq_finite`, `fo_bisimilar_dec_congr`, `quotient_fsat`, `fsat_iff_fsat'`, `fsateq_reduces_fsat`, `sig_discrete_to_pos` |
| [Papers/arxiv_2104_14445/HFSCompression.lean](Papers/arxiv_2104_14445/HFSCompression.lean) | §4.4 | `hfMem`, `hfVN`, `hfPowerset`, `hfOPair`, `hfTuple`, `mbIsTupleIn`, `reln_hfs`, `compressEncode`, `compressEncode_sound`, `compressEncode_complete_fsat` |
| [Papers/arxiv_2104_14445/SignatureReductions.lean](Papers/arxiv_2104_14445/SignatureReductions.lean) | §§4.3–4.5 | `remove_functions`, `fsat_uniform`, `fsat_one_rel`, `fsat_nocst`, `fsat_rel_bounded_one_rel`, `compress_relations`, `discrete_to_binary`, `fsat_rel2_to_funN_rel1`, `fsat_rel_2_to_n`, `fsat_relN_any`, `fsat_funN_rel1_any` |
| [Papers/arxiv_2104_14445/MonadicDecidability.lean](Papers/arxiv_2104_14445/MonadicDecidability.lean) | §5.1 | `FOSig.IsMonadic`, `FOSig.IsPropositional`, `fsatIn_dec`, `fsat'_iff_exists_fin`, `fsat_monadic_rel_dec`, `fsat_monadic_remove_funcs`, `fsat_monadic_to_uniform_one`, `fsat_prop_to_empty_funcs`, `fsat_empty_funcs_to_prop`, `full_monadic_discrete` |
| [Papers/arxiv_2104_14445/SeparationLogic.lean](Papers/arxiv_2104_14445/SeparationLogic.lean) | §7 | `SLForm`, `MSLForm`, `SLSAT`, `SLSATDisj`, `MSLSAT`, `sl_reduction_forwards`, `sl_reduction_backwards`, `fsat'_reduces_fsat'c`, `fsat'c_binary_reduces_mslsat`, `mslsat_reduces_slsat`, `mslsat_reduces_slsatDisj` |
| [Papers/arxiv_2104_14445/Classification.lean](Papers/arxiv_2104_14445/Classification.lean) | §§5.2, 6, 7 | `Discernable`, `Undiscernable`, `fsat_dec_implies_discernable_rels_dec`, `fsat_dec_implies_discernable_syms_dec`, `sig_discernable_dec_to_discrete`, `fsat_full_monadic_discern`, `fsat_prop_discern`, `fsat_opt_enum`, `full_monadic_fol`, `full_trakhtenbrot`, `fsat_not_decidable_of_bpcp`, `fsat_not_coenum_of_bpcp`, `fsat'_discrete_reduces_slsat`, `bpcp_reduces_slsat`, `slsat_not_decidable_of_bpcp`, `slsat_not_coenum_of_bpcp` |

## Source & Attribution

- **Title**: *Trakhtenbrot's Theorem in Coq: Finite Model Theory through the Constructive Lens*
- **Author(s)**: Dominik Kirst, Dominique Larchey-Wendling
- **Copyright**: Copyright © 2021 Dominik Kirst, Dominique Larchey-Wendling (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.14445 (`arXiv:2104.14445v5`); DOI: https://doi.org/10.46298/lmcs-18(2:17)2022; Logical Methods in Computer Science, Volume 18, Issue 2 (June 14, 2022) lmcs:7422
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Related formalizations

- **Companion Rocq/Coq formalization (Dominik Kirst, Dominique Larchey-Wendling)** ([https://github.com/uds-psl/coq-library-undecidability](https://github.com/uds-psl/coq-library-undecidability)) — Original Rocq/Coq formalization referenced in arXiv:2104.14445; this Lean 4 package is an independent AI-generated formalization from the paper.
