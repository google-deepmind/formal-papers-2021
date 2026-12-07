# Face reduction and the immobile indices approaches to regularization of linear Copositive Programming problems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Olga I. Kostyukova and Tatiana V. Tchemisova, *"Face reduction and the
immobile indices approaches to regularization of linear Copositive Programming problems"*
(`arXiv:2109.00080v1`).

## Scope & Verification

All compiled definitions, lemmas, theorems, remarks, duality statements, facial reduction
properties, and regularization algorithms (`REG-LCoP`, procedure `DAM`, and its compressed
modification) of `arXiv:2109.00080v1` are formalized in `namespace Papers.arxiv_2109_00080` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

One local formula discrepancy in Eq. (22) (`main.tex:484-490`, defining $\mathcal{CP}(W)$ via the
convex hull rather than the conic hull of $\{t t^\top : t \in \Omega(W)\}$) is formally refuted on
a $2 \times 2$ copositive problem satisfying all standing assumptions and sharply repaired using
the conic hull; see [Formalization Notes](#formalization-notes).

## Module Map

- `Papers/arxiv_2109_00080/Defs.lean`: Core definitions (`LinearCoP`, standard simplex `simplexSet`,
  equivalent SIP formulation, Remark 1 `LinearCoP.remark1_shift`, interior characterization of
  `ProperCone.copositiveCone`, normalized immobile indices `LinearCoP.immobileIndices`, supports
  `posSupport`/`zeroSupport`, first- and second-order zero-ray optimality, $\ell_1$-distance
  `l1Dist`/`l1DistSet`, `sigmaVal`, `omegaSet`, `LinearCoP.calX`, and minimal face
  `LinearCoP.minimalFace`).
- `Papers/arxiv_2109_00080/ImmobileAndReformulation.lean`: Lemma 1 (`LOK`)
  (`LinearCoP.hasSlater_iff_immobileIndices_eq_empty`,
  `LinearCoP.immobileIndices_eq_empty_or_finite_union_isCompactPolyhedron`), polytope vertex set
  `LinearCoP.immobileVertices`, cones `coneK0` and `coneK0Bar`, inclusion
  `coneK0_le_copositiveCone`, Theorem 1 (`L25-02-1`, `LinearCoP.theorem1_calX_eq_feasibleSet`), and
  the Slater-type condition `LinearCoP.exists_slater_type_on_omegaSet`.
- `Papers/arxiv_2109_00080/SIPDuality.lean`: Bipolar closure
  (`innerDual_innerDual_eq_closure_pointedCone`), conic Carathéodory theorem
  (`exists_conic_caratheodory`), $\dim \mathcal{S}(p) = p(p+1)/2$ (`finrank_symmFrobenius`),
  $\mathcal{CP}^p$ Carathéodory representation (`exists_cp_caratheodory_rep`), closedness of
  $C_{sip} + C_{lin}$ (`isClosed_conic_add_fg`), linear SIP Farkas and Carathéodory KKT optimality
  (`sip_farkas_of_slater`, `sip_optimality_caratheodory`), and conic strong duality under
  generalized Slater (`LinearCoP.strong_duality_of_mem_intrinsicInterior`).
- `Papers/arxiv_2109_00080/MinimalFaceAndDuality.lean`: Section 3.1 minimal-face generalized Slater
  and strong duality (`LinearCoP.exists_mem_intrinsicInterior_minimalFace`,
  `LinearCoP.minimalFace_strong_duality`), Theorem 2 (`T3`,
  `LinearCoP.theorem2_minimalFace_eq_Kmin1_and_Kmin2`), dual cones `conePStar`, `cpCone`, and
  `coneK0StarBold`, Eq. (22) literal-formula disproof (`erratum1_eq19_literal_false`) and sharp
  repair (`innerDual_coneK0_eq_closure_cpCone_add_conePStar`), one-step strong duality
  (`LinearCoP.oneStep_strong_duality_boldK0Star`, `LinearCoP.oneStep_strong_duality_K0Star`), face
  inclusions (`LinearCoP.minimalFace_subset_coneK0Bar_subset_coneK0`), exposedness of
  $\overline{\mathcal{K}}_0$ (`isExposed_coneK0Bar`), and $2 \times 2$ witnesses that
  $\mathcal{K}_0$ need not be a face (`exists_coneK0_not_isFaceOf`) and $\mathbf{F}_{min}$ need not
  be exposed (`exists_minimalFace_not_isExposed`).
- `Papers/arxiv_2109_00080/FacialReduction.lean`: Section 4.1 Waki–Muramatsu facial reduction
  (`WakiMuramatsuRun`), iteration bound $k \le \dim(\mathrm{Ker} \mathcal{A})$
  (`WakiMuramatsuRun.le_finrank_ker`), termination (`WakiMuramatsuRun.exists_terminal_extension`),
  minimal-face correctness (`WakiMuramatsuRun.eq_minimalFace_of_isTerminal`), $Y_1$ Carathéodory
  bound (`wakiMuramatsu_iter0_Y1_rep`), $\mathcal{F}_1^*$ dual cone
  (`innerDual_copositive_inter_perp`), and closure essentiality witness
  (`exists_closure_essential_in_F1_dual`).
- `Papers/arxiv_2109_00080/RegLCoP.lean`: Section 4.2.1 Algorithm `REG-LCoP` (`RegLCoPState`,
  `LinearCoP.regLCoP_iter0_step`, `dam_single_reduce`, `RegLCoPState.step_of_not_neg_mu`,
  `LinearCoP.regLCoP_terminates`, Remark 2 `LinearCoP.feasibleSet_eq_empty_iff_sip0`), Section
  4.2.2 properties (I)–(III) and dual cones (`innerDual_regFaceCone`), and Section 4.2.3 compressed
  modification (`LinearCoP.compressed_modification`, `RegLCoPTrace.compressed`,
  `LinearCoP.regLCoP_terminates_compressed`).

## Source & Attribution

- **Title**: *Face reduction and the immobile indices approaches to regularization of linear Copositive Programming problems*
- **Author(s)**: Olga Kostyukova, Tatiana Tchemisova
- **Copyright**: Copyright © 2021 Olga Kostyukova, Tatiana Tchemisova (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.00080 (`arXiv:2109.00080v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

1. **Dual cone formula for $\mathcal{K}_0^*$ (`main.tex:484-490`, Eq. (22), `arXiv:2109.00080v1`)**:
   - **Source statement**: In Section 3.2, the paper defines
     $\mathcal{CP}(W) := \mathrm{conv}\{t t^\top : t \in \Omega(W)\}$ and states
     $\mathcal{K}_0^* = \mathrm{cl}\{D \in \mathcal{S}(p) : D \in \mathcal{CP}(W) \oplus \mathcal{P}^*\}$.
   - **Discrepancy**: Because $\Omega(W) \subseteq T$ is bounded, the convex hull $\mathcal{CP}(W)$
     is bounded (every matrix in $\mathcal{CP}(W)$ has entries in $[0, 1]$) rather than a cone, so
     $\mathrm{cl}(\mathcal{CP}(W) \oplus \mathcal{P}^*)$ fails to be a cone and is strictly
     smaller than $\mathcal{K}_0^*$. On the $2 \times 2$ linear copositive problem
     $A_0 = e_2 e_2^\top$, $A_1 = 0$, $c = 0$ (which satisfies all standing assumptions: $p = 2 > 1$,
     $X = \mathbb{R} \neq \emptyset$, $T_{im} = W = \{e_1\} \neq \emptyset$), every matrix in
     $\mathrm{cl}(\mathcal{CP}(W) \oplus \mathcal{P}^*)$ has $(2, 2)$-entry at most $1$,
     whereas $2 e_2 e_2^\top \in \mathcal{K}_0^*$ has $(2, 2)$-entry equal to $2$.
   - **Formal counterexample**: `Papers.arxiv_2109_00080.erratum1_eq19_literal_false`
     (in `Papers/arxiv_2109_00080/MinimalFaceAndDuality.lean`), proved under standard Lean axioms.
   - **Sharp repair**: Replacing the convex hull $\mathrm{conv}\{t t^\top : t \in \Omega(W)\}$
     by the conic hull $\mathrm{cone}\{t t^\top : t \in \Omega(W)\}$ restores exact equality
     $\mathcal{K}_0^* = \mathrm{cl}(\mathrm{cone}\{t t^\top : t \in \Omega(W)\} \oplus \mathcal{P}^*)$,
     formally proved in `Papers.arxiv_2109_00080.innerDual_coneK0_eq_closure_cpCone_add_conePStar`.
     All downstream Section 3.2 duality results (including strong duality with both $\mathbf{K}_0^*$
     and $\mathcal{K}_0^*$) hold intact.
