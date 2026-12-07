# Constructing Totally $p$-adic Numbers of Small Height

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sara Checcoli and Arno Fehm, *"Constructing totally $p$-adic numbers of
small height"* (`arXiv:2101.08631`).

## Formalization Notes

All main statements of Sara Checcoli and Arno Fehm, *"Constructing totally $p$-adic numbers of
small height"* (`arXiv:2101.08631`, dated 2021-01-21) — Theorems 1.1, 1.2, and 1.3, Propositions
2.1–2.5, the auxiliary Claims, and Remark 2.6 — hold as stated and are proved under standard Lean
axioms without weakening. One intermediate inequality in the proof of Proposition 2.5 requires a
`+ 1` correction, documented below.

### 1. Intermediate generator displacement inequality in the proof of Proposition 2.5

- **Source location**: `main.tex`, Section 2.2, proof of
  Proposition 2.5, line 402 (`arXiv:2101.08631`).
- **Source proof step**: For a Galois extension $E/F$ of $p$-adic local fields and an integral
  generator $\alpha \in \mathcal{O}_E$ of $\mathcal{O}_E$ as an $\mathcal{O}_F$-algebra, the proof
  cites Serre, *Local Fields*, Chapter IV, Exercise 3(c), to assert
  $$c_0 = \max_{1 \neq \sigma \in G} v_{\mathfrak{P}}(\alpha - \sigma\alpha) \leq \frac{e(\mathfrak{P}|p)}{p - 1}.$$
- **Note**: In Serre's convention (Chapter IV, §1), the lower ramification index is
  $i_G(\sigma) = v_{\mathfrak{P}}(\sigma\alpha - \alpha)$, and Exercise 3(c) bounds the jump
  $i_G(\sigma) - 1 \leq e(\mathfrak{P}|p) / (p - 1)$ rather than $i_G(\sigma)$ itself. Consequently
  the sharp upper bound on $c_0$ is
  $$c_0 \leq \frac{e(\mathfrak{P}|p)}{p - 1} + 1.$$
  On the wildly ramified quadratic extension $E = \mathbb{Q}_2(\sqrt{2})$ over $F = \mathbb{Q}_2$
  (where $p = 2$, $e(\mathfrak{P}|2) = 2$, and $e(\mathfrak{P}|2)/(p-1) = 2$), every
  $\mathcal{O}_{\mathbb{Q}_2}$-algebra generator $\alpha$ of $\mathcal{O}_{\mathbb{Q}_2(\sqrt{2})}$
  — including the unit generator $\alpha = 1 + \sqrt{2} \in \mathcal{O}_E^\times$ — satisfies
  $v_{\mathfrak{P}}(\alpha - \sigma\alpha) = 3 > 2$ for the nonidentity automorphism $\sigma$.
- **Lean counterexample**:
  - `Papers.arxiv_2101_08631.erratum_dyadicSqrtTwo_displacement`
    (`Papers/arxiv-2101.08631/LocalRepresentatives.lean`): proves that for every integral algebra
    generator `α` of `𝒪[ℚ₂(√2)]` over `𝒪[ℚ₂]` and every nonidentity
    `σ ∈ Gal(ℚ₂(√2) / ℚ₂)`, `addVal 𝒪[ℚ₂(√2)] (α - σ • α) = 3` and
    `e(ℚ₂(√2) / 2) / (2 - 1) < 3`.
  - `Papers.arxiv_2101_08631.erratum_dyadicSqrtTwo_counterexample`
    (`Papers/arxiv-2101.08631/LocalRepresentatives.lean`): exhibits the explicit unit generator
    `1 + √2 ∈ 𝒪[ℚ₂(√2)]ˣ` and nonidentity `σ ∈ Gal(ℚ₂(√2) / ℚ₂)` with displacement valuation `3`
    versus `e(ℚ₂(√2) / 2) / (2 - 1) = 2`.
- **Amended proof step and unchanged proposition**:
  - `Papers.arxiv_2101_08631.generator_displacement_nat_le` and
    `Papers.arxiv_2101_08631.generator_displacement_le` prove the sharp bound
    `(v - 1) * (p - 1) ≤ e(E / p)`, equivalently `c₀ ≤ e(E / p) / (p - 1) + 1`.
  - `Papers.arxiv_2101_08631.ceil_add_div_ramificationIndex_le` shows that because
    `e(E / p) = e(E / F) * e(F / p)`, the sharp bound `c₀ ≤ e(E / p) / (p - 1) + 1` still implies
    `⌈c₀ / e(E / F)⌉ ≤ e(F / p) / (p - 1) + 1`, recovering the exact conclusion
    `c ≤ e(E / F) * (d + |G| + e(F / p) / (p - 1) + 1)` of Proposition 2.5
    (`Papers.arxiv_2101_08631.prop_galois_representatives_padic`) with no change to any
    statement in the paper.

## Source & Attribution

- **Title**: *Constructing totally $p$-adic numbers of small height*
- **Author(s)**: Sara Checcoli, Arno Fehm
- **Copyright**: Copyright © 2021 Sara Checcoli, Arno Fehm (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.08631 (`arXiv:2101.08631v1`); arXiv math.NT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Status

Every theorem, proposition, claim, and proof step in `main.tex`
(Theorems 1.1–1.3, Propositions 2.1–2.5, the auxiliary Claims, Remark 2.6, and Sections 3.1–3.4)
is formalized completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`s and no additional axioms.

All results are stated on canonical `Mathlib` and `TauCeti` carriers:
- `NumberField.absLogHeight₁` for the absolute logarithmic Weil height on `AlgebraicClosure K`;
- `IsDedekindDomain.HeightOneSpectrum (𝓞 K)` and `v.adicCompletion K` for finite places and
  completions of a number field `K`;
- `IsNonarchimedeanLocalField`, `ValuativeExtension`, `TauCeti.ramificationIndex`,
  `TauCeti.inertiaDegree`, and `TauCeti.absoluteRamificationIndex` for local field invariants;
- `IntermediateField K (AlgebraicClosure K)` and `NumberField.RingOfIntegers` for the maximal
  Galois subextension `L` and its ring of integers `𝓞 L`;
- `TauCeti.DyadicSqrtTwo` (`ℚ₂(√2) / ℚ₂`) for concrete intended-domain instantiations of both
  lower and upper height bounds and the wild-ramification displacement witness.

See `## Formalization Notes` for one intermediate proof-step discrepancy in the proof of
Proposition 2.5 (line 402 of `main.tex`), which does not affect any theorem or proposition
statement in the paper.

## Paper-to-Module Mapping

All public declarations live in `namespace Papers.arxiv_2101_08631` and are re-exported by
[`Papers/arxiv-2101.08631.lean`](Papers/arxiv_2101_08631/).

| Source item (`main.tex`) | Module | Lean declaration(s) | Notes |
|:--- |:--- |:--- |:--- |
| Theorem 1.1 (L74–83) | `LowerBound.lean` | `thm_BZ_lower`, `dyadicSqrtTwo_BZ_lower_witness` | Generalizes to arbitrary finite extensions `E_i / ℚ_{p_i}` |
| Theorem 1.2 (L85–91) | `UpperBound.lean` | `thm_BZ_upper` | Covers arbitrary (possibly repeated) primes and `n = 0` |
| Theorem 1.3 (eqs. (1.1)–(1.2), L101–125) | `MainTheorem.lean`, `UpperBound.lean` | `mainConstant`, `maxGaloisContainedCompletion`, `thm_main_effective`, `thm_main`, `dyadicSqrtTwo_main_witness` | Asymptotic `liminf` bound, infinitude in `𝓞 L`, and effective degree/height bounds |
| Proposition 2.1 (L214–227) | `Preliminaries.lean` | `prop_dirichlet` | Simultaneous Dirichlet approximation bound |
| Proposition 2.2 (L231–243) | `Preliminaries.lean` | `deltaK`, `prop_small_rep` | Small representatives in `𝓞 K ⧸ a` via geometry of numbers |
| Proposition 2.3 (L246–266) | `Preliminaries.lean` | `addVal`, `prop_hensel_val` | Generalizes to arbitrary nonarchimedean local fields via Hasse derivatives |
| Proposition 2.4 (L271–305) | `Preliminaries.lean` | `prop_min_root_height_of_splits`, `prop_min_root_height` | Minimal-height root bound via Mahler measure |
| Proposition 2.5 & Claim (L327–403) | `LocalRepresentatives.lean` | `prop_galois_representatives`, `prop_galois_representatives_padic`, `generator_displacement_le`, `ceil_add_div_ramificationIndex_le`, `erratum_dyadicSqrtTwo_counterexample`, `dyadicSqrtTwo_galois_representatives` | General local-field case generalizes to arbitrary finite extensions; sharp `+ 1` proof repair for the `p`-adic case |
| Remark 2.6 (L405–408) | `LocalRepresentatives.lean` | `injOn_quotient_mk_of_le` | Monotonicity of injectivity in `c` |
| Maximal Galois extension & completion invariants (Sec. 1–3) | `GaloisExtension.lean` | `maxGaloisContainedHom`, `maxGaloisContainedHom_eq_iSup`, `primeUnder`, `absNorm_eq_primeUnder_pow_inertiaDeg`, `absoluteRamificationIndex_adicCompletion` | Lattice characterization and local-global completion invariants |
| Section 3.1 (L430–454) | `GlobalConstruction.lean` | `choose_degree_params` | Degree parameter selection (`n = 1` and `n > 1`) |
| Section 3.2 Claim (L460–517) | `LocalApproximation.lean` | `roots_of_congruent_monic_poly`, `claim_local_polynomial` | Local Galois-invariant polynomial approximation and root perturbation |
| Section 3.2 (L519–545) | `GlobalConstruction.lean` | `construct_global_polynomial`, `construct_global_polynomial_local_splitting`, `dyadicSqrtTwo_global_construction_witness` | Auxiliary prime via Bertrand's postulate, CRT lifting, irreducibility, and coefficient bounds |
| Section 3.3 (L548–584) | `LocalApproximation.lean` | `local_roots_of_congruence`, `local_roots_of_congruence_div` | Hensel lifting of all `d * r` roots into `E_i` |
| Section 3.4 (L585–635) | `HeightEstimates.lean` | `inertiaDeg_int_le_finrank`, `one_le_deltaK`, `auxPlace_absNorm_rpow_lt`, `effective_log_height_bound` | Explicit logarithmic height bound assembly |

## Building

```bash
lake build
```
