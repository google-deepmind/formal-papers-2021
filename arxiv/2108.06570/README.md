# On the Counterexamples to the Unit Conjecture for Group Rings (`arXiv:2108.06570v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Donald S. Passman, *"On the counterexamples to the unit conjecture for
group rings"*, `arXiv:2108.06570v2` (`main.tex`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Overview

This formalization covers all definitions, constructions, identities, propositions, and theorems in
`arXiv:2108.06570v2` under standard Lean axioms:

- **Torsion-free group & finite-index matrix embedding**: presentation of the Promislow group
  $\mathfrak{G} = \langle a, b \mid b^{-1} a^2 b = a^{-2},\, a^{-1} b^2 a = b^{-2} \rangle$,
  proof that $\mathfrak{G}$ is torsion-free (`isMulTorsionFree_promislowGroup`), identification of
  $\mathfrak{H} = \langle x, y, z \rangle \cong \mathbb{Z}^3$ of index $4$ with Klein four-group
  quotient, and the faithful inverse-closed $4 \times 4$ trivariate Laurent matrix embedding
  $R[\mathfrak{G}] \hookrightarrow M_4(R[x^{\pm 1}, y^{\pm 1}, z^{\pm 1}])$
  (`promislowMatrixRingHom`).
- **Gardam's unit, Murray's two-parameter family, and the triply infinite family**: explicit
  constructions in $\mathbb{F}_d[\mathfrak{G}]$ of Gardam's unit ($d = 2$), Murray's two-parameter
  units $u_{t,w}$ and inverses $u'_{t,w}$ for every prime $d$ and $t, w \in \mathbb{Z}$, and the
  triply infinite generalized family $u_{n,t,w}$ and $u'_{n,t,w}$ for every prime $d$, $n \ge 1$,
  and $t, w \in \mathbb{Z}$, together with two-sided invertibility (`murrayUnitGen_mul_inv`,
  `murrayUnitInvGen_mul_self`), nontriviality (`isNontrivialGroupRingUnit_gardamUnit`,
  `isNontrivialGroupRingUnit_murrayUnit`, `isNontrivialGroupRingUnit_murrayUnitGen`), and parameter
  injectivity (`murrayUnit_injective`, `murrayUnitGen_injective`).
- **Proposition 1 ($\det U = \det U' = 1$)**: proved via specialization to $z = 1$ and
  $x = y = -1$ (`det_matU`, `det_matUInv`), extended to the generalized matrices $U_{d,n,t,w}$
  and $U'_{d,n,t,w}$ for all primes $d$ and all $n \in \mathbb{N}$ (`det_matUGen`,
  `det_matUInvGen`), including the parity behavior $\overline{H} = 0$ ($n$ even) versus
  $\overline{H} = I$ ($n$ odd) at $d = 2$.
- **Proposition 2 ($z^t \sigma_{t,w}(u_0) = u$)**: endomorphisms $\sigma_{t,w}$ of $\mathfrak{G}$
  inducing $u_{t,w} = z^t \sigma_{t,w}(u_0)$ (`murrayUnit_eq_z_pow_mul_endo_base`) and its
  $(n, t, w)$ generalization (`murrayUnitGen_eq_z_pow_mul_endo_base`), plus additional nontrivial
  units pushed forward along transitive coset-permuting automorphisms and odd-power coset-fixing
  endomorphisms (`isNontrivialGroupRingUnit_mapDomain_aut`,
  `isNontrivialGroupRingUnit_mapDomain_promislowOddPowEndo`).

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers.arxiv_2108_06570`](Papers/arxiv_2108_06570/) | Top-level umbrella re-exporting all six leaf modules. |
| [`SubgroupMatrixEmbedding.lean`](Papers/arxiv_2108_06570/SubgroupMatrixEmbedding.lean) | Trivial/nontrivial group-ring units, faithful finite-index right-coset matrix embeddings $R[G] \hookrightarrow M_n(R[H])$, and Laurent specialization criterion (`evalZOneAlgHom`, `evalXYNegOneAlgHom`). |
| [`PromislowGroup.lean`](Papers/arxiv_2108_06570/PromislowGroup.lean) | Presentation of $\mathfrak{G}$, normal free abelian subgroup $\mathfrak{H} \cong \mathbb{Z}^3$ of index $4$ with $\mathfrak{G}/\mathfrak{H} \cong V_4$, torsion-freeness, coset-fixing endomorphisms $\sigma_{t,w}$, odd-power endomorphisms, and coset-permuting automorphisms. |
| [`MatrixRepresentation.lean`](Papers/arxiv_2108_06570/MatrixRepresentation.lean) | Faithful $4 \times 4$ Laurent matrix representation `promislowMatrixRingHom`, generator matrices $A, B, C, X, Y, Z$, and Murray matrices $U, U', U_{d,n,t,w}, U'_{d,n,t,w}$. |
| [`MurrayUnits.lean`](Papers/arxiv_2108_06570/MurrayUnits.lean) | Group-ring units $u, u', u_{t,w}, u'_{t,w}, u_{n,t,w}, u'_{n,t,w}$ in $\mathbb{F}_d[\mathfrak{G}]$ and Proposition 2 ($z^t \sigma_{t,w}(u_0) = u$ and its $(n, t, w)$ generalization). |
| [`UnitFamilies.lean`](Papers/arxiv_2108_06570/UnitFamilies.lean) | Two-sided invertibility in $\mathbb{F}_d[\mathfrak{G}]$, nontriviality of Gardam's unit and all generalized Murray units, injectivity of $(t, w) \mapsto u_{t,w}$ and $(n, t, w) \mapsto u_{n,t,w}$, and automorphism/endomorphism orbits. |
| [`Determinants.lean`](Papers/arxiv_2108_06570/Determinants.lean) | Matrix-representation bridge, Proposition 1 ($\det U = \det U' = 1$) and its $(n, t, w)$ generalization including $d = 2$ parity of $n$, and joint non-vacuity verification. |

## Paper-to-Lean Correspondence

| Paper Location (`main.tex`) | Mathematical Statement / Construction | Lean Declaration(s) |
|:--- |:--- |:--- |
| Lines 36–47 | Promislow group $\mathfrak{G}$, subgroup $\mathfrak{H} = \langle x, y, z \rangle \cong \mathbb{Z}^3$ of index $4$, $\mathfrak{G}/\mathfrak{H} \cong V_4$, torsion-freeness | `PromislowGroup`, `abelianSubgroup`, `abelianSubgroupEquiv`, `abelianSubgroup_index`, `isKleinFour_quotient_abelianSubgroup`, `isMulTorsionFree_promislowGroup` |
| Lines 48–66 | Gardam's unit $u \in \mathbb{F}_2[\mathfrak{G}]$ and its two-sided inverse | `gardamUnit`, `isUnit_murrayUnit0`, `isNontrivialGroupRingUnit_gardamUnit` |
| Lines 68–88 | Faithful $4 \times 4$ matrix representation $R[\mathfrak{G}] \hookrightarrow M_4(R[x^{\pm 1}, y^{\pm 1}, z^{\pm 1}])$ and generator matrices $A, B, C, X, Y, Z$ | `promislowMatrixRingHom`, `promislowMatrixRingHom_injective`, `isUnit_promislowMatrixRingHom_iff`, `matA`, `matB`, `matC`, `matX`, `matY`, `matZ` |
| Lines 89–101 | Murray's units $u, u' \in \mathbb{F}_d[\mathfrak{G}]$ and matrices $U, U'$ for prime $d$ and $t, w \in \mathbb{Z}$ | `murrayUnit`, `murrayUnitInv`, `matU`, `matUInv`, `isUnit_murrayUnit`, `isNontrivialGroupRingUnit_murrayUnit` |
| Lines 102–150 | Proposition 1: $\det U = \det U' = 1$ | `det_matU`, `det_matUInv`, `det_promislowMatrixRingHom_murrayUnit`, `det_promislowMatrixRingHom_gardamUnit` |
| Lines 151–189 | Proposition 2: coset-fixing endomorphisms $\sigma_{t,w}$ of $\mathfrak{G}$ satisfy $z^t \sigma_{t,w}(u_0) = u$ | `promislowEndo`, `promislowEndo_injective`, `promislowEndo_surjective_iff`, `murrayUnit_eq_z_pow_mul_endo_base` |
| Lines 191–205 | Transitive coset-permuting automorphisms, odd-power coset-fixing endomorphisms, and triply infinite family $u_{n,t,w}$ with generalized Propositions 1 & 2 | `exists_aut_coset_transitive`, `isNontrivialGroupRingUnit_mapDomain_aut`, `promislowOddPowEndo`, `isNontrivialGroupRingUnit_mapDomain_promislowOddPowEndo`, `murrayUnitGen`, `murrayUnitGen_injective`, `murrayUnitGen_eq_z_pow_mul_endo_base`, `det_matUGen`, `det_matUInvGen` |

## Source & Attribution

- **Title**: *On the counterexamples to the unit conjecture for group rings*
- **Author**: Donald S. Passman
- **Source**: `arXiv:2108.06570v2` ([https://arxiv.org/abs/2108.06570](https://arxiv.org/abs/2108.06570)), local snapshot in `main.tex`
- **License**: Public domain dedication under CC0 1.0 Universal ([https://creativecommons.org/publicdomain/zero/1.0/](https://creativecommons.org/publicdomain/zero/1.0/); legal code at [https://creativecommons.org/publicdomain/zero/1.0/legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode))
- **Disclaimer & Adaptation Notice**: Provided without warranties of any kind (see CC0 1.0 §4, [https://creativecommons.org/publicdomain/zero/1.0/legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode)). This repository contains an AI-generated Lean 4 formalization adapted from the source preprint; no endorsement by the original author is implied.
