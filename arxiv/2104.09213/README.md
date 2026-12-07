# A computational proof of the existence of the Dual Isogeny (`arXiv:2104.09213`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Markos Karameris, *"A computational proof of the existence of the Dual Isogeny"* (`arXiv:2104.09213`), proved completely under standard Lean axioms.

## Overview

The paper gives an alternative proof of the existence of the dual isogeny $\hat{\phi}$ for an elliptic curve $E$ over a perfect field $K$, replacing the standard Galois-correspondence argument for Silverman III.4.11 with an explicit Vélu coset-sum computation for normalized isogenies, together with a computational algorithm for constructing $\hat{\phi}$ via Vélu's formulae.

This formalization covers all definitions, remarks, lemmas, propositions, and algorithmic steps in `Dual_Iso.tex`:

- Normalized isogenies (`φ^* ω' = ω`), inseparability obstruction, and the arbitrary-characteristic normalization and uniqueness of Vélu's isogeny (`veluIsogeny W Φ`).
- Karameris's exact Vélu coset-sum pullback identities for nested finite subgroups $\Phi' \le \Phi$, yielding the explicit factorization $\lambda \circ \phi = \psi$ for normalized isogenies (Proposition 2, ``).
- Existence of normalizing variable-change isomorphisms $i : E' \to E''$ with $i \circ \phi$ normalized (Section 2 Proposition) and the explicit pullback formula $i^*(\omega') = u^{-1}\omega$ for $i(x, y) = (u^2 x + t_1, u^3 y + t_2 u^2 x + t_3)$ (Section 3 Lemma).
- Full isogeny factorization (Proposition 1, ``) via normalizing variable changes and left-Frobenius splitting $\psi = \pi^r \circ \psi_{\mathrm{sep}}$ over a perfect field, and the resulting existence and uniqueness of the dual isogeny $\hat{\phi}$ for separable and arbitrary isogenies.
- Section 3's Steps 1–7 computational dual algorithm (both the prime-to-$p$ separable case and the general case), together with concrete counterexamples and sharp repairs for three mathematical errata in Section 3 (documented in [Formalization Notes](#formalization-notes)).

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv_2104_09213.lean`](Papers/arxiv_2104_09213/) | Umbrella module re-exporting all four submodules. |
| [`Papers/arxiv_2104_09213/Normalized.lean`](Papers/arxiv_2104_09213/Normalized.lean) | `IsNormalized`, arbitrary-characteristic `coeff 1 φ.formalSeries = isogenyDifferentialScale φ`, `isNormalized_veluIsogeny`, Vélu translation invariance and uniqueness, normalizing isomorphism existence, and explicit variable-change differential scaling `i^* ω' = u⁻¹ ω`. |
| [`Papers/arxiv_2104_09213/VeluFactorization.lean`](Papers/arxiv_2104_09213/VeluFactorization.lean) | `veluImageSubgroup`, Vélu coset-sum pullback identities (`fieldPullback_veluIsogeny_veluX`, `fieldPullback_veluIsogeny_veluY`), `veluCurve_veluImageSubgroup`, `veluIsogeny_comp_veluIsogeny`, `geometricKer`, Proposition 2 over an arbitrary field via Vélu factorization + Galois descent (`existsUnique_comp_eq_of_isNormalized`, plus rational-kernel forms `existsUnique_comp_eq_of_isNormalized_of_card_ker` and `existsUnique_comp_eq_of_isNormalized_of_isSepClosed`), separable and full Proposition 1 over an arbitrary (perfect) field (`existsUnique_comp_eq_of_isSeparable`, `existsUnique_comp_eq`, `existsUnique_comp_eq_of_isSepClosed`), and left-Frobenius splitting (`exists_iterateRelativeFrobeniusIsogeny_comp_isSeparable_eq`). |
| [`Papers/arxiv_2104_09213/DualComputation.lean`](Papers/arxiv_2104_09213/DualComputation.lean) | Step 2 dual Frobenius extraction from `[p]` (`exists_dualFrobenius_from_mulByInt_p`), iterated Step 2 dual Frobenius (`exists_iteratedVerschiebung_comp`), dual isogeny existence over an arbitrary perfect field (`existsUnique_dual_of_isSeparable`, `existsUnique_dual`), `[m]` differential scale and normalization, and Steps 1–7 computational dual algorithms over an arbitrary (perfect) field (`computational_dual_primeToChar`, `computational_dual_general`). |
| [`Papers/arxiv_2104_09213/ErrataCounterexamples.lean`](Papers/arxiv_2104_09213/ErrataCounterexamples.lean) | Concrete compiling counterexamples and sharp repairs on short Weierstrass elliptic curves over `ZMod 5` and `𝔽₂₅` (perfect fields of characteristic `5 ≠ 2, 3`, satisfying every standing assumption of `Dual_Iso.tex:40-41`) for all three Section 3 errata. |

## Paper-to-Lean Correspondence

All public declarations live in `namespace Papers.arxiv_2104_09213`.

| Paper reference (`Dual_Iso.tex`) | Lean declaration(s) |
| :--- | :--- |
| Section 1 Definition (L43–45) | `IsNormalized`, `isNormalized_iff`, `isNormalized_iff_isogenyDifferentialScale_eq_one` |
| Section 1 Proposition (``, L47–49) | `existsUnique_comp_eq`, `existsUnique_comp_eq_of_isSeparable`, `existsUnique_comp_eq_of_isSepClosed` |
| Section 1 Theorem 6.1 remark (L50) | `existsUnique_dual_of_isSeparable`, `existsUnique_dual` |
| Section 1 inseparability remark (L50) | `not_isNormalized_of_not_isSeparable`, `isSeparable_of_isNormalized` |
| Section 1 Eq. (1) & Remark (L51–59) | `isNormalized_veluIsogeny`, `pointMap_veluIsogeny_add_mem`, `existsUnique_normalized_variableChange_veluIsogeny`, `variableChange_eq_one_of_isNormalized_of_isShortNF` |
| Section 2 Proposition (``, L62–72) | `veluImageSubgroup`, `fieldPullback_veluIsogeny_veluX`, `fieldPullback_veluIsogeny_veluY`, `veluCurve_veluImageSubgroup`, `veluIsogeny_comp_veluIsogeny`, `geometricKer`, `existsUnique_comp_eq_of_isNormalized`, `existsUnique_comp_eq_of_isNormalized_of_card_ker`, `existsUnique_comp_eq_of_isNormalized_of_isSepClosed`, `pointMap_zero_and_surjective_of_comp_eq` |
| Section 2 Proposition (L74–76) | `exists_variableChangeIsogeny_comp_isNormalized` |
| Section 2 proof of separable Prop. 1 (L80–83) | `existsUnique_comp_eq_of_isSeparable` |
| Section 2 Remark on inseparable `ψ` (L84–87) | `exists_iterateRelativeFrobeniusIsogeny_comp_isSeparable_eq`, `existsUnique_comp_eq` |
| Section 3 Step 2 (L92, 99) | `exists_dualFrobenius_from_mulByInt_p`, `exists_iteratedVerschiebung_comp` |
| Section 3 Remark & Lemma (L101–110) | `pointMap_variableChangeIsogeny_inv_some`, `pullbackDifferential_variableChangeIsogeny_inv`, `isNormalized_variableChangeIsogeny_inv_comp_iff` |
| Section 3 `[m]` normalization (L113) | `isogenyDifferentialScale_mulByIntIsogenyOfNeZero`, `isNormalized_variableChangeIsogeny_inv_comp_mulByInt` |
| Section 3 Steps 1–7 (L89–99, 111–116) | `computational_dual_primeToChar`, `computational_dual_general` |
| Section 3 Errata & repairs (L93, 97, 113–114) | `counterexample_reciprocal_scaling_not_normalized`, `repair_reciprocal_scaling_normalized`, `counterexample_supersingular_mulByInt_factorization`, `counterexample_ordinary_mulByIntSep_scale`, `repair_ordinary_mulByIntSep_normalized`, `counterexample_step7_codomain_mismatch`, `counterexample_step7_noncommuting_frobenius` |

## Scope and Conventions

- **Axioms**: Every theorem in this formalization is proved under standard Lean axioms with zero `sorry`s and no additional axioms.
- **Characteristic**: Although the paper assumes $\mathrm{char}(K) \neq 2, 3$ for simplicity, our main theorems (`isNormalized_veluIsogeny`, `existsUnique_comp_eq_of_isNormalized`, `existsUnique_comp_eq`, `existsUnique_dual`, and the computational dual algorithms) hold in arbitrary characteristic for general Weierstrass elliptic curves. The uniqueness of normalized variable changes between short Weierstrass normal forms (`variableChange_eq_one_of_isNormalized_of_isShortNF`) explicitly records `(2 : F) ≠ 0` and `(3 : F) ≠ 0`.
- **Field generality and geometric kernels**: All headline theorems hold over an arbitrary field `F` (`existsUnique_comp_eq_of_isNormalized`, `existsUnique_comp_eq_of_isSeparable`, `computational_dual_primeToChar`) or an arbitrary perfect field `F` (`existsUnique_comp_eq`, `existsUnique_dual_of_isSeparable`, `existsUnique_dual`, `computational_dual_general`), including finite fields (such as `ZMod 5` and `𝔽₂₅`) and number fields (such as `ℚ`). In `VeluFactorization.lean`, `geometricKer φ` denotes the kernel of `φ.baseChange (SeparableClosure F)`; Propositions 1–2 are proved via Karameris's Vélu coset-sum factorization over `SeparableClosure F` followed by Galois descent to `F`, with the rational-kernel forms (`existsUnique_comp_eq_of_isNormalized_of_card_ker`, `existsUnique_comp_eq_of_isNormalized_of_isSepClosed`, `existsUnique_comp_eq_of_isSepClosed`) also recorded.
- **Errata**: Three formulas in Section 3 of `Dual_Iso.tex` are mathematically false as stated under the paper's standing assumptions; see [Formalization Notes](#formalization-notes) for the statements, concrete counterexamples on short Weierstrass elliptic curves over the perfect fields `ZMod 5` and `𝔽₂₅` (`char = 5 ≠ 2, 3`), and sharp repairs.

## Source & Attribution

- **Title**: *A computational proof of the existence of the Dual Isogeny*
- **Author(s)**: Markos Karameris (M. Karameris)
- **Copyright**: Copyright © 2021 Markos Karameris (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.09213 (`arXiv:2104.09213v2`); arXiv math.NT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Source: Markos Karameris, *"A computational proof of the existence of the Dual Isogeny"*, `arXiv:2104.09213` (`Dual_Iso.tex`).

The standing assumptions of the paper (`Dual_Iso.tex:40-41`) are that $E$ is an elliptic curve over a perfect field $K$ with $\mathrm{char}(K) \neq 2, 3$. The three items below identify mathematical inaccuracies in Section 3 of `Dual_Iso.tex` that fail under all standing assumptions. Each is accompanied by a compiling counterexample on a short Weierstrass elliptic curve over $\mathbb{F}_5$ or $\mathbb{F}_{25}$ (both perfect fields of characteristic $5 \neq 2, 3$) in [`Papers/arxiv_2104_09213/ErrataCounterexamples.lean`](Papers/arxiv_2104_09213/ErrataCounterexamples.lean), together with a sharp repair in [`Papers/arxiv_2104_09213/Normalized.lean`](Papers/arxiv_2104_09213/Normalized.lean) and [`Papers/arxiv_2104_09213/DualComputation.lean`](Papers/arxiv_2104_09213/DualComputation.lean).

### 1. Reciprocal scaling parameter in normalization (`Dual_Iso.tex:113-114`)

- **Compiled statement**: Following the Lemma (`Dual_Iso.tex:105-110`), which proves that $i_\phi(x, y) = (u^2 x + t_1, u^3 y + t_2 u^2 x + t_3)$ satisfies $i_\phi^*(\omega') = u^{-1}\omega$, Section 3 (`Dual_Iso.tex:113-114`) concludes:
  - for $\phi_{\mathrm{sep}}$ with $\phi_{\mathrm{sep}}^*(\omega') = c\omega$, set $u = c^{-1}$;
  - for $[m]_{\mathrm{sep}}$, set $u = (m / p^e)^{-1}$.
- **Why this fails**: By functoriality of pullback,
  $$(i_\phi \circ \phi_{\mathrm{sep}})^*(\omega'') = \phi_{\mathrm{sep}}^*(i_\phi^*(\omega'')) = \phi_{\mathrm{sep}}^*(u^{-1} \omega') = u^{-1} c\,\omega.$$
  Thus $i_\phi \circ \phi_{\mathrm{sep}}$ is normalized if and only if $u^{-1} c = 1$, i.e. $u = c$. Setting $u = c^{-1}$ instead yields $(i_\phi \circ \phi_{\mathrm{sep}})^*(\omega'') = c^2 \omega$, which fails to equal $\omega$ whenever $c^2 \neq 1$.
- **Counterexample**: On the ordinary elliptic curve $E : y^2 = x^3 + x + 1$ over $\mathbb{F}_5$ (`ordCurve5`) and the separable isogeny $[2]$ (`mulTwoOrd5`), we have $c = 2 \in \mathbb{F}_5^\times$. Setting $u = 2^{-1} = 3$ produces $(i \circ [2])^*(\omega'') = 4\omega \neq \omega$, so $i \circ [2]$ is not normalized (`counterexample_reciprocal_scaling_not_normalized`).
- **Sharp repair**: Set $u = c$ (and $u = m$ when $p \nmid m$). Proved as an exact equivalence in `isNormalized_variableChangeIsogeny_inv_comp_iff`, verified on `ordCurve5` in `repair_reciprocal_scaling_normalized`, and used throughout `computational_dual_primeToChar` and `computational_dual_general`.

### 2. Inseparable exponent and differential scale of $[m]_{\mathrm{sep}}$ when $p \mid m$ (`Dual_Iso.tex:93, 113`)

- **Compiled statement**: Step 3 (`Dual_Iso.tex:93`) writes $[m] = \pi^e \circ [m]_{\mathrm{sep}}$ and the first bullet (`Dual_Iso.tex:113`) states that for $[m]_{\mathrm{sep}}$ one sets $u = (m / p^e)^{-1}$ where $p^{e+1} \nmid m$ (i.e., $e = v_p(m)$).
- **Why this fails**: When $p \mid m$, two distinct obstructions arise:
  1. *Supersingular inseparable degree*: If $E$ is supersingular, $[p]$ is purely inseparable of degree $p^2$, so the inseparable degree of $[m]$ is $p^{2 v_p(m)}$, not $p^{v_p(m)}$. Consequently, $[m]$ does not factor as $\pi^{v_p(m)} \circ [m]_{\mathrm{sep}}$ with $[m]_{\mathrm{sep}}$ separable.
  2. *Ordinary differential scale*: Even when $E$ is ordinary over $\mathbb{F}_p$ so that $e = v_p(m)$ does give a separable $[m]_{\mathrm{sep}}$, the invariant-differential pullback scalar of $[p]_{\mathrm{sep}} = \hat{\pi}$ is the Frobenius trace $a_p \bmod p$ (the Hasse invariant), not $1$. More generally, for $m = p^e m_0$ with $p \nmid m_0$, the pullback scalar of $[m]_{\mathrm{sep}}$ is $m_0 a_p^e \bmod p$, not $m_0 = m / p^e$.
- **Counterexamples**:
  - *Supersingular*: On $E : y^2 = x^3 + 1$ over $\mathbb{F}_5$ (`ssCurve5`), which is supersingular (`#E(\mathbb{F}_5) = 6`), $m = 5$ has $v_5(5) = 1$, yet there is no separable isogeny $\psi : E \to E$ satisfying $\pi \circ \psi = [5]$ (`counterexample_supersingular_mulByInt_factorization`).
  - *Ordinary*: On $E : y^2 = x^3 + x + 1$ over $\mathbb{F}_5$ (`ordCurve5`), which is ordinary (`#E(\mathbb{F}_5) = 9`, Frobenius trace $a_5 = -3$), we have $[5] = \pi \circ \hat{\pi}$ with $[5]_{\mathrm{sep}} = \hat{\pi}$ separable, $e = 1$, and $m / 5^e = 1$. However, $\hat{\pi}^*(\omega) = (-3)\omega = 2\omega \neq \omega$, so neither $u = 1$ nor $u = 1^{-1}$ normalizes $[5]_{\mathrm{sep}}$ (`counterexample_ordinary_mulByIntSep_scale`).
- **Sharp repair**: Factor $[m] = \pi^e \circ [m]_{\mathrm{sep}}$ using the true inseparable exponent $e$ (namely $e = v_p(m)$ for ordinary curves and $e = 2 v_p(m)$ for supersingular curves), and normalize $[m]_{\mathrm{sep}}$ using its actual differential scale $u = \mathrm{isogenyDifferentialScale}([m]_{\mathrm{sep}})$ (e.g. $u = 2$ on `ordCurve5`, verified in `repair_ordinary_mulByIntSep_normalized`, and carried out in general in `computational_dual_general`).

### 3. Swapped composition order in Step 7 (`Dual_Iso.tex:97`)

- **Compiled statement**: With $[m] = \pi^e \circ [m]_{\mathrm{sep}}$ (Step 3), $\phi_{\mathrm{norm}} = i_\phi \circ \phi_{\mathrm{sep}}$ (Step 4), $[m]_{\mathrm{norm}} = i_{[m]} \circ [m]_{\mathrm{sep}}$ (Step 5), and $\lambda \circ \phi_{\mathrm{norm}} = [m]_{\mathrm{norm}}$ (Step 6), Step 7 (`Dual_Iso.tex:97`) sets
  $$\widehat{\phi_{\mathrm{sep}}} = i_{[m]}^{-1} \circ \pi^e \circ \lambda \circ i_\phi.$$
- **Why this fails**: Substituting Steps 4–5 into Step 6 gives $\lambda \circ i_\phi \circ \phi_{\mathrm{sep}} = i_{[m]} \circ [m]_{\mathrm{sep}}$, hence $[m]_{\mathrm{sep}} = i_{[m]}^{-1} \circ \lambda \circ i_\phi \circ \phi_{\mathrm{sep}}$. Composing on the left with $\pi^e$ yields
  $$[m] = \pi^e \circ [m]_{\mathrm{sep}} = (\pi^e \circ i_{[m]}^{-1} \circ \lambda \circ i_\phi) \circ \phi_{\mathrm{sep}}.$$
  Interchanging $\pi^e$ and $i_{[m]}^{-1}$ fails in two ways:
  1. *Codomain mismatch*: When $[m]_{\mathrm{sep}} : E_n \to E_m$ has $E_m \neq E_n$ (so $\pi^e : E_m \to E_n$ is a relative Frobenius between distinct curves) and $i_{[m]} : E_m \to E_{m,\mathrm{norm}}$, the swapped composite $i_{[m]}^{-1} \circ \pi^e$ (even when $\pi^e$ is taken on $E_{m,\mathrm{norm}}$) lands in $E_m$ rather than $E_n$.
  2. *Non-commutativity on the same curve*: Even when $i_{[m]}^{-1}$ and $\pi^e$ are both endomorphisms of the same curve $E$, they fail to commute whenever the scaling unit $u$ is not fixed by the $p^e$-Frobenius, because $\pi^e \circ i_{[m]}^{-1}$ applies Frobenius to the coefficients of $i_{[m]}^{-1}$.
- **Counterexamples**:
  - *Codomain mismatch*: Over $\mathbb{F}_{25} = \mathbb{F}_5[X]/(X^2 + X + 1)$ with primitive cube root of unity $\zeta$, on $E : y^2 = x^3 + \zeta x$ (`twistCurve25`), its $5$-Frobenius twist $E^{(5)} : y^2 = x^3 + \zeta^2 x$ is distinct from $E$ and maps via $i(x, y) = ((2\zeta)^2 x, (2\zeta)^3 y)$ to $E_0 : y^2 = x^3 + x$ (`baseCurve25`). The swapped composite $i^{-1} \circ \pi_{E_0}$ lands in $E^{(5)} \neq E$, whereas $\pi_{E^{(5)}} \circ i^{-1}$ lands in $E$ (`counterexample_step7_codomain_mismatch`).
  - *Non-commuting endomorphisms*: On $E : y^2 = x^3 + 1$ over $\mathbb{F}_{25}$ (`ssCurve25`), both the $5$-Frobenius $\pi_5$ (`frob5SSCurve25`) and the scaling inverse $i^{-1}(x, y) = (\zeta x, y)$ (`autInvSSCurve25`) are endomorphisms of $E$, yet $i^{-1} \circ \pi_5 \neq \pi_5 \circ i^{-1}$ because $\zeta^5 = \zeta^2 \neq \zeta$ (`counterexample_step7_noncommuting_frobenius`).
- **Sharp repair**: Use $\widehat{\phi_{\mathrm{sep}}} = \pi^e \circ i_{[m]}^{-1} \circ \lambda \circ i_\phi$, proved in `computational_dual_general`.
