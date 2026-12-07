# Formalization of arXiv:2110.07987 — *Non-Induced Representations of Finite Cyclic Groups*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization of Ramanujan Srihari,
*Non-Induced Representations of Finite Cyclic Groups* (`arXiv:2110.07987v1`), proved entirely in
standard Lean axioms (`[propext, Classical.choice, Quot.sound]`). All declarations live under
`namespace Papers.arxiv_2110_07987`.

## Formalization Notes

The notes below record boundary and omitted-hypothesis discrepancies observed while formalizing Ramanujan
Srihari, *Non-Induced Representations of Finite Cyclic Groups* (`arXiv:2110.07987v1`,
`main.tex`). All routine implicit assumptions (such as primality of
$p$ in $\mathrm{ord}_p(n)$) are treated silently as standard mathematical conventions; only
statements whose compiled wording admits a literal counterexample are listed here.

---

### 1. Infinite-dimensional irreducible representations in Lemma 2.2

- **Source location**: `main.tex`, lines 125–127 (`arXiv:2110.07987v1`,
  Section 2, Lemma 2.2).
- **Note**: Lemma 2.2 states: *"Let $K$ be an algebraically closed field and $G$ an Abelian
  group. Then any irreducible $K$-representation of $G$ is one-dimensional."* Unlike Lemma 2.1
  (line 116) and the preceding prose (line 123), the statement of Lemma 2.2 omits
  the finite-dimensionality assumption on the representation space $V$. Over an algebraically closed
  field $K$, an infinite abelian group can admit infinite-dimensional irreducible $K$-representations
  (for example, $G = K(T)^\times$ acting by multiplication on the rational function field $K(T)$,
  which is a simple $K[G]$-module of infinite $K$-dimension).
- **Lean counterexample**:
  [`Representation.isIrreducible_and_not_finiteDimensional_ratFuncMul`](Papers/arxiv_2110_07987/CyclicRepRing.lean) shows for
  every field $K$ (including algebraically closed fields of characteristic zero) that the
  multiplication action [`Representation.ratFuncMul`](Papers/arxiv_2110_07987/CyclicRepRing.lean) of `(RatFunc K)ˣ` on
  `RatFunc K` is irreducible, not finite-dimensional over $K$, and has `Module.rank K (RatFunc K) ≠ 1`.
- **Amended statements**:
  - Assuming finite-dimensionality of $V$: Mathlib's
    `Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative` and the bundled finite-dimensional
    form [`FDRep.finrank_eq_one_of_simple_commGroup`](Papers/arxiv_2110_07987/CyclicRepRing.lean).
  - Assuming $G$ is finite (the standing regime used in the remainder of Section 2):
    [`Representation.finiteDimensional_and_finrank_eq_one_of_isIrreducible`](Papers/arxiv_2110_07987/CyclicRepRing.lean),
    without assuming `[FiniteDimensional K V]`.

---

### 2. The boundary case $n = 1$ in Theorem 3.1 and Proposition 5.1

- **Source location**: `main.tex`, lines 208–214 (`arXiv:2110.07987v1`,
  Section 3, Theorem 3.1) and lines 377–382 (Section 5, Proposition 5.1).
- **Note**: Both Theorem 3.1 and Proposition 5.1 assume only that $n$ is a positive
  integer ($n \ge 1$). At $n = 1$, there are no divisors $d > 1$ of $1$ and $1$ has $t = 0$ prime
  divisors:
  - In Proposition 5.1, the empty sum $\sum_{i=1}^0 \frac{X^1 - 1}{X^{1/p_i} - 1} f_i(X)$ is $0 \in \mathbb{Z}[X]$,
    whereas $\Phi_1(X) = X - 1 \neq 0$.
  - In Theorem 3.1, the ideal $\langle P_{1,d} : d > 1,\, d \mid 1 \rangle \subseteq \mathbb{Z}[X]$
    is the zero ideal $(0)$, whereas $\langle \Phi_1(X) \rangle = \langle X - 1 \rangle \neq (0)$.
  Note that the main quotient-ring theorem (Theorem 1.1) remains true at $n = 1$ because in
  the quotient $\mathbb{Z}[X] / \langle X^n - 1 \rangle$ one works modulo $X^1 - 1 = \Phi_1(X)$.
- **Lean counterexamples**:
  - [`Polynomial.not_exists_sum_primeFactors_cyclotomicSubpoly_mul_eq_cyclotomic_one`](Papers/arxiv_2110_07987/CyclotomicIdeal.lean)
    and [`Polynomial.not_exists_sum_primeFactors_div_mul_eq_cyclotomic_one`](Papers/arxiv_2110_07987/CyclotomicIdeal.lean).
  - [`Polynomial.cyclotomicSubpolyIdeal_one_ne_span_cyclotomic_one`](Papers/arxiv_2110_07987/CyclotomicIdeal.lean) and
    [`Polynomial.span_cyclotomicSubpoly_one_ne_span_cyclotomic_one`](Papers/arxiv_2110_07987/CyclotomicIdeal.lean).
- **Amended statements**:
  - Under the sharp hypothesis $1 < n$ in $\mathbb{Z}[X]$:
    [`Polynomial.exists_sum_primeFactors_cyclotomicSubpoly_mul_eq_cyclotomic`](Papers/arxiv_2110_07987/CyclotomicIdeal.lean),
    [`Polynomial.exists_sum_primeFactors_div_mul_eq_cyclotomic`](Papers/arxiv_2110_07987/CyclotomicIdeal.lean),
    [`Polynomial.cyclotomicSubpolyIdeal_eq_span_cyclotomic`](Papers/arxiv_2110_07987/CyclotomicIdeal.lean), and
    [`Polynomial.span_cyclotomicSubpoly_eq_span_cyclotomic`](Papers/arxiv_2110_07987/CyclotomicIdeal.lean).
  - For all $0 < n$ (including $n = 1$) in the quotient presentation modulo $X^n - 1$:
    [`Polynomial.span_X_pow_sub_one_sup_cyclotomicSubpolyIdeal`](Papers/arxiv_2110_07987/CyclotomicIdeal.lean) and
    [`Polynomial.quotXPowSubOneQuotSubpolyEquivQuotCyclotomic`](Papers/arxiv_2110_07987/CyclotomicIdeal.lean), yielding
    [`TauCeti.repRingQuotProperIndEquiv`](Papers/arxiv_2110_07987/MainTheorem.lean) unconditionally for all finite cyclic
    groups.

## Source & Attribution

- **Title**: Non-Induced Representations of Finite Cyclic Groups
- **Author**: Ramanujan Srihari
- **Copyright**: Copyright © 2021 Ramanujan Srihari (retained under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2110.07987](https://arxiv.org/abs/2110.07987) (`arXiv:2110.07987v1`, submitted 2021-10-15)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work is provided under CC BY 4.0 as-is, without warranties or representations of any kind (see Section 5 of the [CC BY 4.0 legal code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2110_07987/*.lean` and `README.md`) is an AI-generated adaptation translating and proving the mathematical definitions, lemmas, propositions, and theorems of the preprint in Lean 4, including explicit boundary-case counterexamples and repaired statements documented in `## Formalization Notes`. No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope & Foundations

- **Namespace**: `Papers.arxiv_2110_07987`
- **Pinned source**: `main.tex` (`arXiv:2110.07987v1`)
- **Reused library foundations**:
  - `TauCeti.RepresentationTheory.RepresentationRing.{Basic,Induction,Restriction,Injective}` (`TauCeti.repRing`, `TauCeti.repRingCharacter`, `TauCeti.repRingRes`, `TauCeti.repRingInd`, `TauCeti.repRingIndIdeal`)
  - `TauCeti.RepresentationTheory.LinearCharacter.Basic` (`FDRep.ofLinearCharacter`, `Representation.ofLinearCharacter`)
  - `TauCeti.RepresentationTheory.Induction.Character` and `TauCeti.RepresentationTheory.CharacterTable.Determined`
  - `PaperLib.RepresentationTheory.RepresentationRing.CharacterPairing` (`TauCeti.linearIndependent_int_of_simple`, `TauCeti.repRingFamilyIndIdeal`)
- **Axiom & Completeness Status**: All compiled theorems, propositions, and lemmas in Sections 1–5 are formalized with `0` errors, `0` warnings, `0` `sorry`s, and standard axioms only (`[propext, Classical.choice, Quot.sound]`). Boundary discrepancies in Lemma 2.2, Theorem 3.1, and Proposition 5.1 are formally refuted and amended in `## Formalization Notes`.

## Mathematical Overview

1. **Representation Ring of Finite Cyclic Groups ([`CyclicRepRing.lean`](Papers/arxiv_2110_07987/CyclicRepRing.lean))**:
   - Proves Schur's scalar lemma (`Representation.exists_units_smul_of_isIrreducible`) for finite-dimensional irreducible representations of commutative groups over algebraically closed fields, exhibits the infinite-dimensional counterexample `Representation.ratFuncMul` for arbitrary commutative groups when finite-dimensionality is omitted (Lemma 2.2), and proves both the finite-dimensional and finite-group sharp forms.
   - Defines the primitive linear character `TauCeti.primitiveChar` and bundled representation `FDRep.primitiveCharRep` for a generator $\sigma$ and primitive $|G|$-th root of unity $\zeta$, establishes tensor-power compatibility (`FDRep.tensorPow`, `FDRep.tensorPowOfLinearCharacterIso`), classifies all irreducible representations of a finite cyclic group uniquely as $\chi_G^k$ ($0 \le k < |G|$), and constructs the explicit ring isomorphisms $R_K(G) \cong \mathbb{Z}[\chi_G] \cong \mathbb{Z}[X]/\langle X^{|G|} - 1 \rangle$ (`TauCeti.repRingEquivAdjoinPrimitiveChar`, `TauCeti.cyclicRepRingEquivQuot`).
2. **Cyclotomic Preliminaries ([`CyclotomicPrelim.lean`](Papers/arxiv_2110_07987/CyclotomicPrelim.lean))**:
   - Defines the subgroup-induction polynomials $P_{n,d}(X) = \sum_{k=0}^{d-1} X^{k(n/d)}$ (`Polynomial.cyclotomicSubpoly`) with $\Phi_n \mid P_{n,d}$ for $1 < d \mid n$, establishes Möbius inversion over $\mathrm{Frac}(\mathbb{Z}[X])$ (`Polynomial.cyclotomic_eq_prod_X_pow_sub_one_moebius`), proves the prime-power composition and division identities (`Polynomial.cyclotomic_mul_prime_pow_eq_comp`, `Polynomial.cyclotomic_mul_prime_eq_div`, `Polynomial.cyclotomic_eq_div_padicValNat`), proves integrality of prime-quotient ratios (`Polynomial.X_pow_sub_one_mul_cyclotomic_dvd`), and establishes $\langle X^{\gcd(a,b)} - 1 \rangle = \langle X^a - 1, X^b - 1 \rangle$ (`Polynomial.span_X_pow_gcd_sub_one`).
3. **Cyclotomic Ideal Generation ([`CyclotomicIdeal.lean`](Papers/arxiv_2110_07987/CyclotomicIdeal.lean))**:
   - Proves the forward inclusion $\langle P_{n,d} : d > 1,\, d \mid n \rangle \subseteq \langle \Phi_n(X) \rangle$ for all $0 < n$, proves by induction on $|\mathrm{primeFactors}(n)|$ that $\Phi_n(X) \in \sum_{p \mid n} P_{n,p}(X)\mathbb{Z}[X]$ for $1 < n$ (`Polynomial.exists_sum_primeFactors_cyclotomicSubpoly_mul_eq_cyclotomic`), deduces $\langle P_{n,d} : d > 1,\, d \mid n \rangle = \langle \Phi_n(X) \rangle$ for $1 < n$ (`Polynomial.cyclotomicSubpolyIdeal_eq_span_cyclotomic`), constructs the $n = 1$ boundary counterexamples, and proves the all-$n \ge 1$ quotient bridge `Polynomial.quotXPowSubOneQuotSubpolyEquivQuotCyclotomic`.
4. **Induction Ideals & Main Theorem ([`MainTheorem.lean`](Papers/arxiv_2110_07987/MainTheorem.lean))**:
   - Classifies subgroups $H = \langle \sigma^{[G:H]} \rangle$ of a finite cyclic group, restricts $\chi_G$ to $\langle \sigma^d \rangle$, proves surjectivity of restriction $R_K(G) \to R_K(H)$ (`TauCeti.repRingRes_subtype_surjective`) and the principal-ideal reduction $\mathrm{Ind}_H^G(R_K(H)) = \langle \mathrm{Ind}_H^G(\mathbbm{1}_H) \rangle$ (`TauCeti.repRingIndIdeal_eq_span_ind_one`).
   - Proves $\mathrm{Ind}_H^G(\mathbbm{1}_H) \cong \bigoplus_{k=0}^{d-1} \chi_G^{\otimes k(n/d)}$ via character equality (`FDRep.nonempty_indFDRep_trivial_iso_biproduct_tensorPow`), identifies the image of $\sum_{H < G} \mathrm{Ind}_H^G(R_K(H))$ in $\mathbb{Z}[X]/\langle X^n - 1 \rangle$, and establishes the main theorem `TauCeti.repRingQuotProperIndEquiv` for every finite cyclic group $G$ of order $n$ together with nontriviality (`TauCeti.nontrivial_repRingQuotProperInd`, `TauCeti.properIndIdeal_lt_top`) and a concrete instantiation on $G = \mathrm{Multiplicative}(\mathbb{Z}/12\mathbb{Z})$ over $\mathbb{C}$ (`TauCeti.repRingQuotProperIndEquivComplexZModTwelve`).

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1, Def. of $R_K(G)$ (lines 44–55) | `CyclicRepRing.lean` | `TauCeti.repRing`, `TauCeti.SplitK0.of` |
| Sec. 1, $\mathrm{Res}^G_H$, $\mathrm{Ind}_H^G$, ideal property (lines 62–73) | `MainTheorem.lean` | `TauCeti.repRingRes`, `TauCeti.repRingInd`, `TauCeti.repRingIndIdeal` |
| Sec. 1, Thm. 1.1 (lines 83–89) | `MainTheorem.lean` | `TauCeti.repRingQuotProperIndEquiv`, `TauCeti.nonempty_repRingQuotProperInd_ringEquiv`, `TauCeti.repRingQuotProperFamilyIndEquiv`, `TauCeti.nontrivial_repRingQuotProperInd`, `TauCeti.repRingQuotProperIndEquivComplexZModTwelve` |
| Sec. 2, Lemma 2.1 (lines 115–117) | `CyclicRepRing.lean` | `Representation.exists_units_smul_of_isIrreducible`, `FDRep.exists_units_smul_of_simple` |
| Sec. 2, Lemma 2.2 (lines 125–127) | `CyclicRepRing.lean` | `Representation.ratFuncMul`, `Representation.isIrreducible_and_not_finiteDimensional_ratFuncMul`, `FDRep.finrank_eq_one_of_simple_commGroup`, `Representation.finiteDimensional_and_finrank_eq_one_of_isIrreducible` |
| Sec. 2, Prop. 2.1 (lines 131–137) | `CyclicRepRing.lean` | `TauCeti.primitiveChar`, `FDRep.primitiveCharRep`, `FDRep.tensorPow`, `Representation.existsUnique_lt_equiv_primitiveChar_pow`, `FDRep.existsUnique_lt_iso_tensorPow_primitiveCharRep` |
| Sec. 2, Eq. (2) (lines 140–143) | `CyclicRepRing.lean` | `TauCeti.adjoin_int_primitiveCharRep_eq_top`, `TauCeti.repRingEquivAdjoinPrimitiveChar`, `TauCeti.cyclicRepRingEquivQuot` |
| Sec. 3, Restriction & principal ideal (lines 147–160) | `MainTheorem.lean` | `Subgroup.eq_zpowers_pow_index`, `TauCeti.primitiveChar_comp_zpowers_pow_subtype`, `FDRep.exists_iso_actionRes_subtype`, `TauCeti.repRingRes_subtype_surjective`, `TauCeti.repRingIndIdeal_eq_span_ind_one` |
| Sec. 3, Prop. 3.1 (lines 161–194) | `MainTheorem.lean` | `TauCeti.character_indFDRep_trivial_zpowers_pow`, `FDRep.nonempty_indFDRep_trivial_iso_biproduct_tensorPow`, `FDRep.nonempty_indFDRep_trivial_iso_biproduct_ofLinearCharacter`, `TauCeti.repRingInd_zpowers_pow_one`, `TauCeti.map_cyclicRepRingEquivQuot_properIndIdeal` |
| Sec. 3, Thm. 3.1 (lines 198–214) | `CyclotomicPrelim.lean`, `CyclotomicIdeal.lean` | `Polynomial.cyclotomicSubpoly`, `Polynomial.cyclotomicSubpolyIdeal_eq_span_cyclotomic`, `Polynomial.span_cyclotomicSubpoly_eq_span_cyclotomic`, `Polynomial.cyclotomicSubpolyIdeal_one_ne_span_cyclotomic_one`, `Polynomial.quotXPowSubOneQuotSubpolyEquivQuotCyclotomic` |
| Sec. 4, Lemma 4.1 (lines 220–232) | `CyclotomicPrelim.lean` | `Polynomial.cyclotomic_mul_prime_pow_eq_comp`, `Polynomial.cyclotomic_mul_prime_mul_eq_comp`, `Polynomial.cyclotomic_mul_prime_eq_div` |
| Sec. 4, Eq. (5) (Möbius formula, lines 240–242) | `CyclotomicPrelim.lean` | `Polynomial.cyclotomic_eq_prod_X_pow_sub_one_moebius` |
| Sec. 4, Prop. 4.1 (lines 276–281) | `CyclotomicPrelim.lean` | `Polynomial.cyclotomic_mul_comp_padicValNat_sub_one`, `Polynomial.cyclotomic_eq_div_padicValNat` |
| Sec. 4, Prop. 4.2 (lines 295–300) | `CyclotomicPrelim.lean` | `Polynomial.X_pow_sub_one_mul_cyclotomic_dvd`, `Polynomial.X_pow_div_prime_mul_cyclotomic_mem_range` |
| Sec. 4, Lemma 4.2 (lines 332–338) | `CyclotomicPrelim.lean` | `Polynomial.span_X_pow_gcd_sub_one` |
| Sec. 5, $\Phi_n \mid P_{n,d}$ & Prop. 5.1 (lines 367–436) | `CyclotomicPrelim.lean`, `CyclotomicIdeal.lean` | `Polynomial.cyclotomic_dvd_cyclotomicSubpoly`, `Polynomial.cyclotomicSubpolyIdeal_le_span_cyclotomic`, `Polynomial.exists_sum_primeFactors_cyclotomicSubpoly_mul_eq_cyclotomic`, `Polynomial.exists_sum_primeFactors_div_mul_eq_cyclotomic`, `Polynomial.not_exists_sum_primeFactors_cyclotomicSubpoly_mul_eq_cyclotomic_one` |

## Module Breakdown

| Module | Lean File |
|:--- |:--- |
| `Papers.arxiv_2110_07987.CyclicRepRing` | `Papers/arxiv_2110_07987/CyclicRepRing.lean` |
| `Papers.arxiv_2110_07987.CyclotomicPrelim` | `Papers/arxiv_2110_07987/CyclotomicPrelim.lean` |
| `Papers.arxiv_2110_07987.CyclotomicIdeal` | `Papers/arxiv_2110_07987/CyclotomicIdeal.lean` |
| `Papers.arxiv_2110_07987.MainTheorem` | `Papers/arxiv_2110_07987/MainTheorem.lean` |

Total Lean LOC: **2,477** across the 4 modules in `Papers/arxiv_2110_07987/`.
