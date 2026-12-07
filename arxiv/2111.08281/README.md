# Invariants and Dualities of a Certain Parabolic Group

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bin Liu, *Invariants and dualities of a certain parabolic group* (`arXiv:2111.08281v1`).

## Source & Attribution

- **Title**: *Invariants and dualities of a certain parabolic group*
- **Author(s)**: Bin Liu
- **Copyright**: Copyright © 2021 Bin Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.08281 (`arXiv:2111.08281v1`); arXiv math.RT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, theorems, and remarks in Sections 1–3 of `main.tex` (`arXiv:2111.08281v1`) completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.

In addition to the paper's original results in Sections 2 and 3, the cited background results from `[BYY]` (Shu–Xue–Yao, *On Enhanced Reductive Groups (I)*) stated in Section 1 and Section 3 — including the DDHA representation $\Xi$ (Lemma 1.1), the direct-sum decomposition $D(n,r) = \bigoplus_{l=0}^r D(n,r)_l$ (eq. `(1.16)`), Levi Schur–Weyl duality (Theorem 1.3), parabolic Schur–Weyl duality (Theorem 1.4), the basis statement `[BYY, Remark 3.6]` used in Lemma 2.1, and Proposition 3.1 (`[BYY, Proposition 5.5]`) — are all proved directly from scratch under standard Lean axioms. All results are formalized over arbitrary commutative rings or infinite fields with $(r!) \neq 0$ (and specialized to characteristic zero, including $\mathbb{C}$).

All declarations are isolated inside `namespace Papers.arxiv_2111_08281` and re-exported by [`Papers/arxiv_2111_08281.lean`](Papers/arxiv_2111_08281/).

## Section-to-Module Mapping

| Paper Section / Result (`arXiv:2111.08281v1`) | Lean Module | Key Declarations |
|---|---|---|
| §1.1: Enhanced group $\underline{G} = G \times_\rho V$, enhanced space $\underline{V} = V \oplus k\eta$, embeddings $\mathrm{GL}(V), \mathbf{G}_m, \underline{\mathrm{GL}(V)} \hookrightarrow \mathrm{GL}(\underline{V})$, Levi & parabolic subgroups (eqs. `(1.1)`–`(1.4)`) | `EnhancedSpace.lean` | `EnhancedGroup`, `expVec`, `unipotentSubgroup`, `isIrreducible_comp_fstHom_iff`, `EnhancedSpace`, `ofVec`, `eta`, `enhancedRep`, `glEmbed`, `gmEmbed`, `enhancedGLEmbed`, `expGL`, `leviSubgroup`, `parabolicSubgroup`, `leviSubgroupMulEquiv`, `parabolicSubgroupMulEquiv`, `parabolicSubgroup_eq_submoduleStabilizer` |
| §1.2–§1.3: Classical Schur–Weyl duality (eqs. `(1.5)`–`(1.7)`), slot and level tensor decompositions $\underline{V}^{\otimes r} = \bigoplus_I \underline{V}_I^{\otimes r} = \bigoplus_{l=0}^r \underline{V}_l^{\otimes r}$ | `TensorDecomposition.lean` | `glTensorPowerRep`, `permTensorRep`, `phiRep`, `psiRep`, `centralizer_glTensorPowerRep_eq_permRange`, `centralizer_permTensorRep_eq_glRange`, `setProj`, `setSubspace`, `directSum_isInternal_setSubspace`, `levelProj`, `levelSubspace`, `directSum_isInternal_levelSubspace`, `setSubspaceFirstEquiv` |
| §1.3–§1.4: Degenerate double Hecke algebras $\mathcal{H}_r^l$ and $\mathcal{H}_r$ (eqs. `(1.8)`–`(1.13)`), infinite-dimensionality | `Algebra.lean` | `LevelDDHA`, `DDHA`, `LevelDDHA.lift`, `DDHA.lift`, `LevelDDHA.symGroupHom`, `DDHA.symGroupHom`, `DDHA.fromLevel`, `DDHA.toLevel`, `LevelDDHA.not_finite_of_pos_of_lt`, `DDHA.not_finite_of_two_le` |
| §1.3: Subset-permutation operators $x_\sigma^I$, representations $\Xi$ (Lemma 1.1) and $\Xi^{(l)}$ (Remark 1.2) | `DDHARep.lean` | `shiftPerm`, `subsetPermEmb`, `subsetPermOp`, `ddhaRep`, `ddhaRep_comp_symGroupHom`, `ddhaRep_x`, `levelDDHARep`, `levelDDHANonUnitalRep` |
| §1.4: Finite-dimensional DDHA $D(n,r) = \bigoplus_{l=0}^r D(n,r)_l$ (eq. `(1.16)`), Levi Schur–Weyl duality (Theorem 1.3), parabolic Schur–Weyl duality (Theorem 1.4) | `LeviDuality.lean` | `finiteDDHA`, `finiteDDHALevel`, `directSum_isInternal_finiteDDHALevel`, `centralizer_leviSubgroup_eq_finiteDDHA`, `centralizer_finiteDDHA_eq_adjoin_leviSubgroup`, `parabolicInvariantsDDHA`, `centralizer_parabolicSubgroup_eq_parabolicInvariantsDDHA` |
| §2: Unipotent difference tensors $A_w^J$ and key vanishing lemma (Lemma 2.3) | `KeyLemma.lean` | `slotVecA`, `slotVecB`, `tensorA`, `tensorB`, `tensorADiff`, `phiRep_expGL_tensorB_eq_add`, `setSubspace_compl_le_ker_of_tensorADiff`, `mul_setProj_eq_of_tensorADiff_compl` |
| §2: Slot-restricted operators $\sigma^{[I]}$, shifts $E_{J, I}$, Lemma 2.1, Remark 2.2, `[BYY, Remark 3.6]` basis, and Theorem 2.4 (`[BYY, Conjecture 5.4]`) | `MainTheorem.lean` | `restrictToSet`, `shiftEnd`, `slotSubmodule`, `directSum_isInternal_slotSubmodule_level`, `directSum_isInternal_slotSubmodule`, `linearIndependent_shiftEnd_mul_subsetPermOp`, `span_shiftEnd_mul_subsetPermOp_eq_finiteDDHALevel`, `parabolicInvariantsDDHA_eq_psiRep_range`, `centralizer_parabolicSubgroup_eq_psiRep_range`, `centralizer_parabolicSubgroup_eq_psiRep_range_of_charZero` |
| §3: Mixed tensor representation, isomorphism $T : \underline{V}^{\otimes r} \otimes \underline{V}^{*\otimes r} \simeq_P \mathrm{End}_k(\underline{V}^{\otimes r})$, mixed tensors $C_\sigma$ (eq. `(3.1)`), Propositions 3.1 and 3.2 | `EnhancedInvariants.lean` | `mixedTensorRep`, `mixedTensorEquivEnd`, `mixedPermTensor`, `mixedTensorEquivEnd_mixedPermTensor`, `invariants_mixedTensorRep_eq_span_of_parabolicInvariantsDDHA_eq`, `invariants_mixedTensorRep_eq_span`, `invariants_mixedTensorRep_eq_span_of_charZero`, `linearIndependent_mixedPermTensor` |
| Umbrella export | `../arxiv_2111_08281.lean` | Re-exports all eight modules above |

## Formalization Notes

- **Theorem 1.3 (`main.tex:310`)**: In the second display equation of Theorem 1.3, the source text prints $\mathbb{C}\Psi(\mathrm{GL}_n \times \mathbf{G}_m)$, whereas $\Psi$ denotes the symmetric-group representation and $\Phi$ denotes the $\mathrm{GL}(\underline{V})$-representation. The formalization (`centralizer_finiteDDHA_eq_adjoin_leviSubgroup`) uses `phiRep` ($\Phi$), matching the intended Levi double-centralizer statement.
- **Minor typographical slips in `main.tex`**:
  - Line 217 (Classical Schur–Weyl duality): $\mathrm{End}_{\mathrm{GL}(\underline{V})}(V^{\otimes r})$ is formalized as `centralizer_glTensorPowerRep_eq_permRange` on $\underline{V}^{\otimes r}$ (`EnhancedSpace k V`).
  - Line 242 (generators of $\mathcal{H}_r$): $\mathbf{x}_\sigma^{(l)}$ is stated with $\sigma \in \mathfrak{S}_r$ in the prose, while eq. `(1.13)` and Lemma 1.1(2) use $\sigma \in \mathfrak{S}_l$ (`DDHA.x l σ` with `σ : Equiv.Perm (Fin l.1)`).
- **Ring/field generality**: While the source works over $\mathbb{C}$, the Lean formalization states definitions and algebraic results over arbitrary commutative rings `k`, Schur–Weyl duality over infinite fields with `(r!) ≠ 0` (with `CharZero` specializations), and makes dimensional hypotheses (`r ≤ Module.finrank k V` or `r ≤ n + 1`) explicit.
