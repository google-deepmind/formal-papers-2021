# Cryptanalysis of Semidirect Product Key Exchange Using Matrices Over Non-Commutative Rings

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Christopher Battarbee, Delaram Kahrobaei, and Siamak F. Shahandashti,
*Cryptanalysis of Semidirect Product Key Exchange Using Matrices Over Non-Commutative Rings*
(`arXiv:2105.07692`). Every definition, lemma, proposition, theorem, and cryptanalytic key-recovery
argument in `main.tex` is formalized unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom
axioms or megatheorems.

## Source & Attribution

- **Title**: *Cryptanalysis of Semidirect Product Key Exchange Using Matrices Over Non-Commutative Rings*
- **Author(s)**: Christopher Battarbee, Delaram Kahrobaei, Siamak F. Shahandashti
- **Copyright**: Copyright © 2021 Christopher Battarbee, Delaram Kahrobaei, Siamak F. Shahandashti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.07692 (`arXiv:2105.07692v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live in `namespace Papers.arxiv_2105_07692` and are re-exported by
`Papers/arxiv_2105_07692.lean`:

| Module | Paper Section | Contents |
| :--- | :--- | :--- |
| `Papers.arxiv_2105_07692.MAKE` | §2, §3 | MAKE semidirect product `MakeSemidirect`, exponentiation `makeGen_pow`, key agreement `make_key_agreement`, and telescoping `make_telescoping`. |
| `Papers.arxiv_2105_07692.CayleyHamiltonAttack` | §3 | Cayley–Hamilton power reduction `exists_pow_eq_sum_of_commRing`, vectorization `vecFin`/`unvecFin`, operator `attackMatrix`, Lemma 1 (`lemma_attack_lemmas`), and commutative-ring / $\mathbb{Z}_p$ attack (`commutative_attack_key_recovery`, `zmod_attack_key_recovery`). |
| `Papers.arxiv_2105_07692.NonCommutativeAttack` | §4, §4.1, Appendix | Block-matrix embedding `blockMatrixRingHom`, Theorem 1 (`thm_inj_ring_hom`), Propositions 1 & 2 (`prop_s_exists`, `prop_zero`), and non-commutative key recovery (`noncomm_attack_exists_solution`, `noncomm_attack_recover_psi_key`, `noncomm_attack_unique_key`). |
| `Papers.arxiv_2105_07692.GroupRing` | §5, §5.1, §5.2 | Left-regular representation `leftRegMatrix`/`leftRegGLRep`, linear independence `linearIndependent_leftRegMatrix`, Proposition 3 (`prop_phi_exists`, `prop_phi_exists_fintype`), blockwise inversion (`groupRingMatrixInv`, `blockGroupRingInv`), end-to-end attack (`group_ring_make_attack_recovery`), and concrete $M_2(\mathbb{Z}_7[S_3])$ non-vacuity witnesses (`monoidAlgebra_perm_fin3_noncomm`, `make_noncomm_attack_witness`). |

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2105_07692.*`) |
| :--- | :--- |
| §2 MAKE semidirect product & exponentiation (`main.tex:48-51`) | `MakeSemidirect`, `makeAction`, `makeGen_pow` |
| §2 Key agreement $K_A = K_B$ (`main.tex:61-68`) | `makeKeyAlice`, `makeKeyBob`, `make_key_agreement`, `make_key_agreement_zmod` |
| §3 Telescoping equality (`main.tex:76`) | `make_telescoping`, `make_telescoping'` |
| §3 Cayley–Hamilton power reduction (`main.tex:79-80`) | `exists_pow_eq_sum_of_commRing`, `exists_pow_eq_sum_zmod` |
| **Lemma 1** (``, `main.tex:84-90`) | `lemma_attack_exists_vec`, `lemma_attack_kernel_invariant`, `lemma_attack_lemmas` |
| §3 Commutative / $\mathbb{Z}_p$ attack (`main.tex:92-97`) | `commutative_attack_exists_solution`, `commutative_attack_key_recovery`, `zmod_attack_key_recovery` |
| **Theorem 1** (``, `main.tex:104-111`) | `blockMatrixRingHom`, `blockMatrixRingHom_apply_blockIndex`, `thm_inj_ring_hom` |
| **Proposition 1** (``, `main.tex:144-147`, Appendix `main.tex:248-260`) | `prop_s_exists` |
| **Proposition 2** (``, `main.tex:149-151`, Appendix `main.tex:262-276`) | `prop_zero` |
| §4.1 Extended non-commutative attack (`main.tex:155-180`) | `noncomm_telescoping`, `noncomm_attack_exists_solution`, `noncomm_attack_recover_psi_key`, `noncomm_attack_eq_key_of_psi_eq`, `noncomm_attack_unique_key` |
| §5 Left-regular representation (`main.tex:194-196`) | `leftRegMatrix`, `leftRegRep`, `leftRegGLRep`, `linearIndependent_leftRegMatrix` |
| **Proposition 3** (``, `main.tex:206-217`) | `groupRingMatrixAlgHom`, `groupRingMatrixHom`, `prop_phi_exists`, `prop_phi_exists_fintype` |
| §5.2 Inverting $\psi$ & group-ring key recovery (`main.tex:221-223`) | `groupRingMatrixInv`, `existsUnique_decomp_in_leftRegMatrix_basis`, `blockGroupRingInv`, `blockGroupRingInv_leftInverse`, `group_ring_make_attack_recovery` |

## Formalization Notes

- **Endomorphism action for non-invertible matrices (§2, `main.tex:48-49`)**: Section 2 remarks that the action $(H_1^i, H_2^i) \cdot M = H_1^i M H_2^i$ of the cyclic semigroup $S$ on $(M_n(R), +)$ yields a homomorphism into $\mathrm{Aut}(G)$, even though $H_1, H_2$ are chosen non-invertible. Mathematically, each $(H_1^i, H_2^i)$ acts by an additive endomorphism (`Matrix (Fin n) (Fin n) R →+ Matrix (Fin n) (Fin n) R`), which already suffices to make `MakeSemidirect H₁ H₂` a genuine associative monoid (`Monoid`) satisfying the exact multiplication, exponentiation, and key-agreement identities of Section 2 for all matrices $H_1, H_2$ (invertible or non-invertible).
- **Generality of algebraic statements**: `thm_inj_ring_hom` (Theorem 1) holds over arbitrary rings `R` and `S` without needing commutativity of `S`; `make_key_agreement` holds over any semiring `R`; `make_telescoping` holds over any ring `R`; and Lemma 1 (`lemma_attack_exists_vec`, `lemma_attack_kernel_invariant`) is proved over an arbitrary commutative ring `S` and specialized 1:1 to `ZMod p` in `lemma_attack_lemmas`.
- **Group-ring carrier and explicit inversion (§5)**: Group rings $R[G]$ are represented by Mathlib's canonical `MonoidAlgebra R G`. Because $(\phi(x))_{k, j} = x_{e(k) e(j)^{-1}}$ (`groupRingMatrixHom_apply_entry`), the identity column $j = e^{-1}(1)$ directly yields the explicit $R$-linear left inverse `groupRingMatrixInv` and blockwise inverse `blockGroupRingInv` of $\psi$.
- **Non-degenerate intended-domain witness**: `monoidAlgebra_perm_fin3_noncomm` and `make_noncomm_attack_witness` instantiate the entire attack unconditionally over $M_2(\mathbb{Z}_7[S_3])$ ($m = 6, n = 2, k = 12$) with non-invertible, non-commuting matrices $H_1, H_2$, distinct transcripts $A \neq B$, and a nonzero shared key $K_A = K_B$.
