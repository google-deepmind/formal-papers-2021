# Formalization of `arXiv:2109.14043v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of:

> John A. Beachy and Mauricio Medina-Bárcenas,
> *"The nilpotency of the prime radical of a Goldie module"*, `arXiv:2109.14043v2` (2021).

## Overview & Scope

Every result in this formalization is proved under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s.

During formalization, several unamended intermediate assertions in Sections 3 and 4 of
`arXiv:2109.14043v2` were found to require additional hypotheses:
- **Section 3–4 radical identities**: Proposition 3.10 Part 2 (`Lfiyrad`), Corollary 3.11 (`Lsp`),
  Corollary 3.13 (`nesL`), and Proposition 4.4 (`accnillocnil`) fail as stated without a
  nilpotency / Goldie hypothesis;
- **Section 4 annihilator identities and DCC**: Lemma 4.7 (`rannintersection`), the
  double-annihilator identity and DCC conclusion in Lemma 4.8 (`dccannr`), full invariance of
  $\mathbf{r}_N(K)$ in the Section 4 Remark (`prime_radical_14Jan22_.tex:550`), and the right
  half of Corollary 4.11 (`dccrn`) fail without $M^{(\Lambda)}$-projectivity;
- **Section 4 nil-submodule chain lemmas**: Lemma 4.12 (`rannncero`) and Proposition 4.13 (`subm`)
  fail at $N = 0$ (since $0 < M$ is a proper fully invariant nil-submodule with $\mathbf{r}_0(0) = 0$)
  and hold unconditionally as stated for every nonzero $N \neq 0$.

We prove formal counterexamples to these unamended assertions in
`Papers/arxiv_2109_14043/Counterexamples.lean`,
`Papers/arxiv_2109_14043/CounterexamplesAnn.lean`, and
`Papers/arxiv_2109_14043/CounterexamplesDCC.lean`, together with formal obstruction characterizations
and sharp amended versions in Sections 3–5 (see `## Formalization Notes` for full details).

All main theorems and downstream corollaries of the paper — including Corollary 3.14 (`prnilnet`),
Lemma 3.16 (`Lsumas`), Proposition 3.17, Corollary 3.18 (`rsp`), Corollary 3.19, Lemma 4.3
(`nilpsubnil`), Lemma 4.12 (`rannncero`, for $N \neq 0$), Proposition 4.13 (`subm`, for $N \neq 0$),
Lemma 5.1 (`accmoduloann`), Lemma 5.2 (`fmret`), Lemma 5.3 (`mgolsgol`),
**Theorem 5.4 (`main`)**, and **Corollary 5.5 (`primenilgoldie`)** — hold **unconditionally as
stated** and are proved faithfully in full generality.

## Module Map

| Module | Contents |
|---|---|
| `Papers/arxiv_2109_14043/Defs.lean` | Section 2 definitions (`IsRelProjective`, `IsQuasiProjective`, `IsCoprodProjective`, `submoduleProd`, `submodulePow`, `IsNilpotentSubmodule`, `IsPrimeSubmodule`, `IsSemiprimeSubmodule`, `HasAnnihilatorACC`, `IsGoldieModule`), Lemmas 2.1–2.3, and Section 3–4 carriers |
| `Papers/arxiv_2109_14043/Lanski.lean` | Lanski's Lemma 8 and Lanski's Theorem 1 (1969) for right Goldie rings, nilpotency of nil right ideals and of the prime radical |
| `Papers/arxiv_2109_14043/Section3Basic.lean` | Lemma 3.2, Example 3.4, Remarks 3.5–3.6, Lemma 3.7, Remark 3.8, Lemma 3.9, Proposition 3.10 (Part 1 & repaired Part 2), amended Corollary 3.11, and `isSemiprimeModule_iff_levitzkiRadical_eq_bot` |
| `Papers/arxiv_2109_14043/Section3Radical.lean` | Prime radical API, amended Corollary 3.13, Corollary 3.14, Example 3.15 (`ℤ/p^nℤ`), Lemma 3.16, Proposition 3.17, Corollary 3.18, and Corollary 3.19 |
| `Papers/arxiv_2109_14043/LanskiCounterRing.lean` | Non-nilpotent nil $\mathbb{F}_2$-algebra `LanskiAlg`, unitization `LanskiRing`, and block-triangular ring `TriRing` |
| `Papers/arxiv_2109_14043/Counterexamples.lean` | Projective module `CounterModule` with ACC on annihilators and `ℤ × ZMod 2`, proving counterexamples to unamended Prop 3.10 Part 2, Cor 3.11, Cor 3.13, Prop 4.4, and Lemma 4.7, plus verification that `CounterSubmodule` still satisfies Lemma 4.12 and Prop 4.13 |
| `Papers/arxiv_2109_14043/CounterexamplesAnn.lean` | 4-dimensional $\mathbb{F}_2$-algebra `Ex4Ring` on `(ZMod 2)^4` and `ZMod 2` counterexamples for the Section 4 Remark on `relRightAnn`, Lemma 4.8 proof identity, and Lemma 4.12 / Prop 4.13 at `N = ⊥` |
| `Papers/arxiv_2109_14043/DccCounterRing.lean` | Rational vector space `DccVec` and subring `DccRing` of `End_ℚ(DccVec)` for the annihilator DCC counterexamples |
| `Papers/arxiv_2109_14043/CounterexamplesDCC.lean` | `HasAnnihilatorACC DccRing DccVec` and strictly descending chains refuting unamended Lemma 4.8 DCC and Corollary 4.11 (right half) |
| `Papers/arxiv_2109_14043/Section4Ann.lean` | Proposition 4.1, Example 4.2 (`End_ℤ(ℤ_{p^∞}) ≃+* ℤ_[p]` on `Rat.PruferGroup p`), Remark 4.6, amended Lemmas 4.7–4.8, Lemma 4.9, Proposition 4.10, Section 4 Remark, and Corollary 4.11 |
| `Papers/arxiv_2109_14043/Section4Nil.lean` | Herstein–Small (1964) Lemma 1, unconditional Lemma 4.3 (`nilpsubnil`), unconditional Lemma 4.12 (`relRightAnn_self_ne_bot`) and Proposition 4.13 (`exists_subm_seq`) for nonzero `N`, and locally-nilpotent / FG / projective corollaries |
| `Papers/arxiv_2109_14043/Section5.lean` | Lemmas 5.1–5.3, unconditional Theorem 5.4 (`main`), unconditional Corollary 5.5 (`primenilgoldie`), Goldie repairs for Sections 3–4, and non-vacuity witness on `ZMod 4` |

## Theorem Correspondence (`prime_radical_14Jan22_.tex`)

All declarations live inside `namespace Papers.arxiv_2109_14043`.

| Paper Result | Lean Declaration(s) | Status |
|---|---|---|
| Lemma 2.1 (`proddirsumm`) | `submoduleProd_map_subtype_le`, `submoduleProd_map_subtype_eq_of_isCompl` | Proved |
| Lemma 2.2 (`fprod`) | `IsQuasiProjective.map_submoduleProd`, `submoduleProd_map_left_le` | Proved |
| Lemma 2.3 (`epiproduct`) | `IsQuasiProjective.map_mkQ_submoduleProd`, `IsQuasiProjective.epiproduct` | Proved |
| Def 3.1 (`nil-submodule`) | `IsNilSubmodule` | Defined |
| Lemma 3.2 (`factornil`) | `IsQuasiProjective.isNilSubmodule_map_mkQ` | Proved |
| Def 3.3 (`locally nilpotent`) | `IsLocallyNilpotentSubmodule` | Defined |
| Example 3.4 ($\mathbb{Q}$ over $\mathbb{Z}$) | `isLocallyNilpotentSubmodule_top_int_rat`, `not_isNilpotentSubmodule_top_int_rat` | Proved |
| Remark 3.5 | `isLocallyNilpotent_ideal_of_isLocallyNilpotentSubmodule` | Proved |
| Remark 3.6 | `IsLocallyNilpotentSubmodule.isNilSubmodule`, `IsNilpotentSubmodule.isLocallyNilpotentSubmodule` | Proved |
| Lemma 3.7 (`fgnilp`) | `IsCoprodProjective.isNilpotentSubmodule_of_fg_of_isLocallyNilpotent` | Proved |
| Remark 3.8 | `IsCoprodProjective.isNilpotentSubmodule_sup` | Proved |
| Lemma 3.9 (`sumlocnil`) | `IsCoprodProjective.isLocallyNilpotentSubmodule_sup` | Proved |
| Proposition 3.10 (`Lfiyrad`) | `IsCoprodProjective.isLocallyNilpotentSubmodule_levitzkiRadical`, `isFullyInvariant_levitzkiRadical`; `counterexample_prop_3_10_part2`; `levitzkiRadical_quotient_eq_bot_of_isNilpotent`, `levitzkiRadical_quotient_eq_bot_of_isGoldie` | Part 1 proved; Part 2 disproved & repaired (`## Formalization Notes`) |
| Corollary 3.11 (`Lsp`) | `counterexample_cor_3_11`; `IsCoprodProjective.isSemiprimeSubmodule_levitzkiRadical_of_isNilpotent`, `isSemiprimeSubmodule_levitzkiRadical_of_isGoldie` | Disproved & repaired (`## Formalization Notes`) |
| Def 3.12 (`prime radical`) | `primeRadical` | Defined |
| Corollary 3.13 (`nesL`) | `counterexample_cor_3_13`; `IsCoprodProjective.levitzkiRadical_le_primeRadical`, `primeRadical_eq_levitzkiRadical_of_isSemiprime`, `primeRadical_eq_levitzkiRadical_of_isNilpotent`, `IsQuasiProjective.primeRadical_eq_levitzkiRadical_of_isNoetherian`, `primeRadical_eq_levitzkiRadical_of_isGoldie` | Disproved & repaired (`## Formalization Notes`) |
| Corollary 3.14 (`prnilnet`) | `IsQuasiProjective.isNilpotentSubmodule_primeRadical_of_isNoetherian` | Proved unconditionally |
| Example 3.15 ($\mathbb{Z}/p^n\mathbb{Z}$) | `isQuasiProjective_int_zmod`, `levitzkiRadical_int_zmod_prime_pow`, `isNilpotentSubmodule_levitzkiRadical_int_zmod_prime_pow` | Proved |
| Lemma 3.16 (`Lsumas`) | `IsCoprodProjective.levitzkiRadical_directSum`, `levitzkiRadical_finsupp`, `levitzkiRadical_prod` | Proved unconditionally |
| Proposition 3.17 | `IsCoprodProjective.isSemiprimeModule_directSum_iff` | Proved unconditionally |
| Corollary 3.18 (`rsp`) | `semiprimeRing_tfae`, `semiprimeRing_right_tfae` | Proved unconditionally |
| Corollary 3.19 | `isNilpotent_primeRadical_tfae`, `isNilpotent_primeRadical_right_tfae` | Proved unconditionally |
| Proposition 4.1 (`maccsacc`) | `HasAnnihilatorACC.hasRightAnnihilatorACC_end` | Proved |
| Example 4.2 ($\mathbb{Z}_{p^\infty}$) | `pruferEndRingEquivPadicInt`, `isNoetherianRing_end_pruferGroup`, `hasRightAnnihilatorACC_end_pruferGroup`, `not_hasAnnihilatorACC_pruferGroup` | Proved |
| Lemma 4.3 (`nilpsubnil`) | `HasRightAnnihilatorACC.exists_sq_zero_of_nil_rightIdeal`, `IsQuasiProjective.exists_nonzero_nilpotent_submodule_quotient`, `IsCoprodProjective.exists_nonzero_nilpotent_submodule_quotient`, `IsCoprodProjective.isNilSubmodule_le_primeRadical`, `IsQuasiProjective.exists_nonzero_nilpotent_submodule_of_isNilSubmodule`, `exists_nonzero_nilpotent_submodule_quotient_of_hasAnnihilatorACC`, `exists_nonzero_nilpotent_submodule_quotient_of_isLocallyNilpotent`, `IsCoprodProjective.exists_nonzero_nilpotent_submodule_quotient_of_le_primeRadical`, `IsQuasiProjective.lemma_4_3_obstruction` | Proved unconditionally (`## Formalization Notes`) |
| Proposition 4.4 (`accnillocnil`) | `counterexample_prop_4_4`; `IsCoprodProjective.isLocallyNilpotentSubmodule_of_isNilSubmodule_of_isGoldie` | Disproved & repaired (`## Formalization Notes`) |
| Def 4.5 & Remark 4.6 | `leftAnnSubmodule`, `rightAnnSubmodule`, `isFullyInvariant_leftAnnSubmodule`, `le_leftAnnSubmodule_iff`, `IsCoprodProjective.le_rightAnnSubmodule_iff`, `IsCoprodProjective.isFullyInvariant_rightAnnSubmodule` | Proved |
| Lemma 4.7 (`rannintersection`) | `counterexample_lemma_4_7`; `IsCoprodProjective.iInf_rightAnnSubmodule` | Disproved & repaired (`## Formalization Notes`) |
| Lemma 4.8 (`dccannr`) | `counterexample_lemma_4_8_proof_identity`, `counterexample_lemma_4_8_dcc`; `IsCoprodProjective.rightAnnSubmodule_leftAnnSubmodule_rightAnnSubmodule`, `IsCoprodProjective.wellFoundedLT_rightAnnSubmodule` | Disproved & repaired (`## Formalization Notes`) |
| Lemma 4.9 (`dccl`) | `endSetLeftAnn_biInf_ker_endSetLeftAnn`, `biInf_ker_endSetLeftAnn_biInf_ker`, `hasAnnihilatorACC_iff_wellFoundedLT_endSetLeftAnn` | Proved unconditionally |
| Proposition 4.10 (`factorrightacc`) | `IsCoprodProjective.hasAnnihilatorACC_quotient_rightAnnSubmodule` | Proved |
| Section 4 Remark & Corollary 4.11 (`dccrn`) | `isFullyInvariant_relLeftAnn`, `counterexample_rightAnnSubmodule_not_isFullyInvariant`, `counterexample_section4_remark_relRightAnn`, `counterexample_cor_4_11_right`, `IsCoprodProjective.isFullyInvariant_relRightAnn`, `HasAnnihilatorACC.wellFoundedGT_relLeftAnn`, `IsCoprodProjective.wellFoundedLT_relRightAnn` | Left unconditional; right disproved & repaired (`## Formalization Notes`) |
| Lemma 4.12 (`rannncero`) | `counterexample_lemma_4_12_bot`, `IsCoprodProjective.relRightAnn_self_ne_bot`, `IsCoprodProjective.relRightAnn_self_ne_bot_of_isLocallyNilpotent`, `IsCoprodProjective.relRightAnn_self_ne_bot_of_isNilSubmodule_of_fg`, `relRightAnn_self_ne_bot_of_isNilSubmodule_of_projective`, `IsCoprodProjective.lemma_4_12_obstruction`, `IsCoprodProjective.lemma_4_12_nil_obstruction`, `counterSubmodule_relRightAnn_self_ne_bot` | Disproved at `⊥`; proved unconditionally for `N ≠ ⊥` (`## Formalization Notes`) |
| Proposition 4.13 (`subm`) | `counterexample_prop_4_13_bot`, `IsCoprodProjective.exists_subm_seq`, `IsCoprodProjective.exists_subm_seq_of_isLocallyNilpotent`, `IsCoprodProjective.exists_subm_seq_of_isNilSubmodule_of_fg`, `exists_subm_seq_of_isNilSubmodule_of_projective`, `IsCoprodProjective.prop_4_13_obstruction`, `IsCoprodProjective.prop_4_13_nil_obstruction`, `counterSubmodule_prop_4_13_holds` | Disproved at `⊥`; proved unconditionally for `N ≠ ⊥` (`## Formalization Notes`) |
| Lemma 5.1 (`accmoduloann`) | `isFullyInvariant_biInf_ker_of_isTwoSided`, `IsQuasiProjective.hasAnnihilatorACC_quotient_ideal_ker`, `IsQuasiProjective.hasAnnihilatorACC_quotient_leftAnnSubmodule` | Proved |
| Lemma 5.2 (`fmret`) | `IsCoprodProjective.isRetractable_quotient_rightAnnSubmodule`, `IsCoprodProjective.isRetractable_quotient_leftAnnSubmodule`, `IsCoprodProjective.isRetractable_quotient_annihilators` | Proved |
| Lemma 5.3 (`mgolsgol`) | `IsCoprodProjective.isRightGoldieRing_end` | Proved |
| Theorem 5.4 (`main`) | `IsCoprodProjective.isNilpotentSubmodule_of_isNilSubmodule_of_isGoldie` | Proved unconditionally (generalized beyond `N < ⊤` / full invariance) |
| Corollary 5.5 (`primenilgoldie`) | `IsCoprodProjective.isNilpotentSubmodule_primeRadical_of_isGoldie`, `IsCoprodProjective.primeRadical_lt_top_of_isGoldie` | Proved unconditionally |
| Non-vacuity witness | `nonvacuity_main_theorem` | Proved |

## Formalization Notes

This note records mathematical discrepancies found in the compiled preprint
John A. Beachy and Mauricio Medina-Bárcenas, *"The nilpotency of the prime radical of a Goldie
module"* (`arXiv:2109.14043v2`, `prime_radical_14Jan22_.tex`),
together with formally verified counterexamples (all proved under standard Lean axioms) and sharp
repairs.

All downstream main results of the paper — including Corollary 3.14 (`prnilnet`), Lemma 3.16
(`Lsumas`), Proposition 3.17, Corollary 3.18 (`rsp`), Corollary 3.19, Lemma 5.1 (`accmoduloann`),
Lemma 5.2 (`fmret`), Lemma 5.3 (`mgolsgol`), **Theorem 5.4 (`main`)**, and **Corollary 5.5
(`primenilgoldie`)** — hold unconditionally as stated.

---

### 1. Proposition 3.10, Part 2 (`Lfiyrad`), Corollary 3.11 (`Lsp`), Corollary 3.13 (`nesL`), and Proposition 4.4 (`accnillocnil`)

- **Source locations (`arXiv:2109.14043v2`)**:
  - Proposition 3.10, second assertion (`prime_radical_14Jan22_.tex:298-300`):
    claims $\mathfrak{L}(M/\mathfrak{L}(M)) = 0$ for every $M^{(\Lambda)}$-projective module $M$.
  - Corollary 3.11 (`prime_radical_14Jan22_.tex:315-317`): claims $\mathfrak{L}(M)$
    is a semiprime submodule of every $M^{(\Lambda)}$-projective module $M$.
  - Corollary 3.13 (`prime_radical_14Jan22_.tex:333-335`): claims the prime radical
    of $M$ equals $\mathfrak{L}(M)$ for every $M^{(\Lambda)}$-projective module $M$.
  - Proposition 4.4 (`prime_radical_14Jan22_.tex:460-464`): claims every
    fully invariant nil-submodule $N$ of an $M^{(\Lambda)}$-projective module $M$ with ACC on
    annihilators is locally nilpotent.

- **Cause of the discrepancy**:
  In the proof of Proposition 3.10 (`prime_radical_14Jan22_.tex:312`), lifting a cyclic nilpotent
  submodule $R(x + \mathfrak{L}(M))$ of $M/\mathfrak{L}(M)$ only yields $(Rx)^\ell \subseteq
  \mathfrak{L}(M)$. Unlike the ring-theoretic Levitzki radical (where a finite subset generates
  only finitely many words of length $\ell$), the module product $(Rx)_M (Rx) = \sum_{f \in
  \operatorname{Hom}_R(M, Rx)} f(Rx)$ ranges over infinitely many homomorphisms and need not be
  finitely generated. Consequently $(Rx)_M (Rx) \subseteq \mathfrak{L}(M)$ does not imply that
  $(Rx)_M (Rx)$ is nilpotent, nor that $Rx$ is locally nilpotent. Corollaries 3.11 and 3.13 and
  Proposition 4.4 each depend on this assertion (Proposition 4.4 also invokes Lemma 4.3 at
  $K = \mathfrak{L}(M)$).

- **Formalized counterexample**:
  Let $A$ (`Papers.arxiv_2109_14043.LanskiAlg`) be the non-unital $\mathbb{F}_2$-algebra on
  strictly increasing nonempty words in $\mathbb{N}$ with multiplication $u \cdot v = uv$ if
  $\max(u) < \min(v)$ and $0$ otherwise, $R_A = \mathbb{F}_2 \oplus A$
  (`Papers.arxiv_2109_14043.LanskiRing`), and let $T = \begin{pmatrix} R_A & R_A \\ A & R_A
  \end{pmatrix}$ (`Papers.arxiv_2109_14043.TriRing`). The finitely generated projective left
  $T$-module $M = T e_{22} \cong R_A \times R_A$ (`Papers.arxiv_2109_14043.CounterModule`) is
  $M^{(\Lambda)}$-projective (`isCoprodProjective_counterModule`) and satisfies ACC on annihilators
  (`hasAnnihilatorACC_counterModule`). Its cyclic fully invariant proper submodule
  $N = T(1, 0) = R_A \times A$ (`Papers.arxiv_2109_14043.CounterSubmodule`) is a nil-submodule
  (`counterSubmodule_isNilSubmodule`) that is not nilpotent (`counterSubmodule_pow_ne_bot`) and
  hence not locally nilpotent (`counterSubmodule_not_isLocallyNilpotent`), whereas
  $\mathfrak{L}(M) = A \times A$ (`levitzkiRadical_counterModule_eq`) and
  $N_M N \subseteq \mathfrak{L}(M)$ (`submoduleProd_counterSubmodule_le_levitzkiRadical`).
  This yields four formally verified disproof theorems in
  `Papers/arxiv_2109_14043/Counterexamples.lean`:
  - `Papers.arxiv_2109_14043.counterexample_prop_3_10_part2`
  - `Papers.arxiv_2109_14043.counterexample_cor_3_11`
  - `Papers.arxiv_2109_14043.counterexample_cor_3_13`
  - `Papers.arxiv_2109_14043.counterexample_prop_4_4`

- **Adjusted formulations proved**:
  - Proposition 3.10 Part 1 (`isLocallyNilpotentSubmodule_levitzkiRadical`,
    `isFullyInvariant_levitzkiRadical`) and the inclusion $\mathfrak{L}(M) \le \operatorname{rad}(M)$
    (`levitzkiRadical_le_primeRadical`) hold unconditionally for every $M^{(\Lambda)}$-projective
    module $M$.
  - Whenever $\mathfrak{L}(M)$ is nilpotent (in particular, whenever $M$ is Noetherian
    quasi-projective, or $M$ is $M^{(\Lambda)}$-projective, retractable, and Goldie), all four
    assertions hold:
    - `Papers.arxiv_2109_14043.IsCoprodProjective.levitzkiRadical_quotient_eq_bot_of_isNilpotent`
      and `levitzkiRadical_quotient_eq_bot_of_isGoldie`
    - `Papers.arxiv_2109_14043.IsCoprodProjective.isSemiprimeSubmodule_levitzkiRadical_of_isNilpotent`
      and `isSemiprimeSubmodule_levitzkiRadical_of_isGoldie`
    - `Papers.arxiv_2109_14043.IsCoprodProjective.primeRadical_eq_levitzkiRadical_of_isSemiprime`,
      `primeRadical_eq_levitzkiRadical_of_isNilpotent`,
      `IsQuasiProjective.primeRadical_eq_levitzkiRadical_of_isNoetherian`, and
      `primeRadical_eq_levitzkiRadical_of_isGoldie`
    - `Papers.arxiv_2109_14043.IsCoprodProjective.isLocallyNilpotentSubmodule_of_isNilSubmodule_of_isGoldie`

---

### 2. Lemma 4.7 (`rannintersection`), Lemma 4.8 (`dccannr`), Section 4 Remark, and Corollary 4.11 (`dccrn`)

- **Source locations (`arXiv:2109.14043v2`)**:
  - Lemma 4.7 (`prime_radical_14Jan22_.tex:487-489`): claims
    $\bigcap_{i \in I} \operatorname{Ann}^r_M(N_i) = \operatorname{Ann}^r_M(\sum_{i \in I} N_i)$
    for an arbitrary module $M$ (without assuming $M^{(\Lambda)}$-projectivity).
  - Lemma 4.8 proof step (`prime_radical_14Jan22_.tex:502`): claims
    $\operatorname{Ann}^r_M(\operatorname{Ann}_M(\operatorname{Ann}^r_M(K))) =
    \operatorname{Ann}^r_M(K)$ for an arbitrary module $M$ (used to deduce DCC on
    $\{\operatorname{Ann}^r_M(N) \mid N \le M\}$ and on $\{\mathbf{r}_N(K) \mid K \le N\}$ in
    Corollary 4.11).
  - Section 4 Remark (`prime_radical_14Jan22_.tex:550`): claims that for any module $M$, any fully
    invariant submodule $N \le M$, and any $K \le N$, $\mathbf{r}_N(K) =
    \operatorname{Ann}^r_M(K) \cap N$ is fully invariant in $M$ (without assuming
    $M^{(\Lambda)}$-projectivity).

- **Cause of the discrepancies**:
  The proofs (`prime_radical_14Jan22_.tex:484,493,502,550`) rely on $N_M \operatorname{Ann}^r_M(N) = 0$
  and full invariance of $\operatorname{Ann}^r_M(N)$. As noted in Remark 4.6
  (`prime_radical_14Jan22_.tex:484`), both properties hold when $M$ is $M^{(\Lambda)}$-projective,
  because then the module product distributes over arbitrary sums on the right and commutes with
  endomorphisms on the right. Without $M^{(\Lambda)}$-projectivity, $N_M \operatorname{Ann}^r_M(N)$
  can be nonzero, $\operatorname{Ann}^r_M(K)$ need not be fully invariant, and the Galois
  double-annihilator identity $\operatorname{Ann}^r_M(\operatorname{Ann}_M(\operatorname{Ann}^r_M(K))) =
  \operatorname{Ann}^r_M(K)$ can fail.

- **Formalized counterexamples**:
  1. **Lemma 4.7 (`counterexample_lemma_4_7` in `Papers/arxiv_2109_14043/Counterexamples.lean`)**:
     For the $\mathbb{Z}$-module $M = \mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ with
     $N_1 = \mathbb{Z}(0, 1)$ and $N_2 = \mathbb{Z}(2, 0)$, one has
     $\operatorname{Ann}^r_M(N_1) = M$, $\operatorname{Ann}^r_M(N_2) = N_1$, and
     $\operatorname{Ann}^r_M(N_1 + N_2) = 0$, so
     $\operatorname{Ann}^r_M(N_1) \cap \operatorname{Ann}^r_M(N_2) = N_1 \neq 0 =
     \operatorname{Ann}^r_M(N_1 + N_2)$.
  2. **Section 4 Remark on $\mathbf{r}_N(K)$ (`counterexample_rightAnnSubmodule_not_isFullyInvariant`
     and `counterexample_section4_remark_relRightAnn` in
     `Papers/arxiv_2109_14043/CounterexamplesAnn.lean`)**:
     Let $R$ (`Ex4Ring`) be the 4-dimensional unital $\mathbb{F}_2$-subalgebra of
     $\operatorname{End}_{\mathbb{F}_2}(\mathbb{F}_2^4)$ generated by
     $A(x_0,x_1,x_2,x_3) = (x_0,0,0,0)$, $B(x_0,x_1,x_2,x_3) = (x_1,0,0,0)$, and
     $C(x_0,x_1,x_2,x_3) = (0,0,x_3,0)$ acting on $M = \mathbb{F}_2^4$ (`Ex4Vec`). For $N = M$
     (which is fully invariant in $M$) and $K = \operatorname{span}(e_0, e_2) \le N$,
     $\mathbf{r}_N(K) = \operatorname{Ann}^r_M(K) = \{y \in \mathbb{F}_2^4 \mid y_1 = y_3\}$ is not
     invariant under the $R$-endomorphism $(x_0,x_1,x_2,x_3) \mapsto (x_0, x_1, 0, 0)$.
  3. **Lemma 4.8 proof identity (`counterexample_lemma_4_8_proof_identity` in
     `Papers/arxiv_2109_14043/CounterexamplesAnn.lean`)**:
     On the same $R$-module $M = \mathbb{F}_2^4$, taking $K' = \operatorname{span}(e_2, e_3)$ gives
     $\operatorname{Ann}^r_M(K') = \{y \mid y_3 = 0\}$,
     $\operatorname{Ann}_M(\operatorname{Ann}^r_M(K')) = \operatorname{span}(e_2)$, and
     $\operatorname{Ann}^r_M(\operatorname{Ann}_M(\operatorname{Ann}^r_M(K'))) = M \neq
     \operatorname{Ann}^r_M(K')$.
  4. **Lemma 4.8 DCC and Corollary 4.11 right half (`counterexample_lemma_4_8_dcc` and
     `counterexample_cor_4_11_right` in `Papers/arxiv_2109_14043/CounterexamplesDCC.lean`)**:
     Over the rational vector space $M = \text{DccVec}$ (`top_0, top_1, top_2, u_0, u_1, u_2`,
     $(v_k)_{k \in \mathbb{N}}$, and $(w_{i,k}, g_{i,k}, h_{i,k})_{i,k \in \mathbb{N}}$) equipped
     with the subring $R = \text{DccRing} \subseteq \operatorname{End}_{\mathbb{Q}}(M)$ constructed
     in `Papers/arxiv_2109_14043/DccCounterRing.lean`, every $R$-endomorphism has the form
     $\lambda \operatorname{id} + c X + d Y$, so $M$ satisfies ACC on annihilators
     (`hasAnnihilatorACC_dccVec`). However, for $N_n = R(n \cdot \text{top}_0 - \text{top}_1)$,
     we have $\operatorname{Ann}^r_M(N_n) = \{m \in M \mid m.\text{top}_0 = m.\text{top}_1 =
     m.\text{top}_2 = 0 \land \forall k < n,\; m.v_k = 0\}$, forming an infinite strictly
     descending chain in $\{\operatorname{Ann}^r_M(N) \mid N \le M\}$ and (taking $N = M$) in
     $\{\mathbf{r}_M(K) \mid K \le M\}$.

- **Adjusted formulations proved**:
  Adding `IsCoprodProjective R M` (matching Remark 4.6) restores Lemma 4.7
  (`Papers.arxiv_2109_14043.IsCoprodProjective.iInf_rightAnnSubmodule`), both Galois identities
  and DCC in Lemma 4.8 (`IsCoprodProjective.rightAnnSubmodule_leftAnnSubmodule_rightAnnSubmodule`,
  `IsCoprodProjective.leftAnnSubmodule_rightAnnSubmodule_leftAnnSubmodule`,
  `IsCoprodProjective.wellFoundedLT_rightAnnSubmodule`), full invariance of $\mathbf{r}_N(K)$ in the
  Section 4 Remark (`IsCoprodProjective.isFullyInvariant_relRightAnn`), and the right-annihilator
  half of Corollary 4.11 (`IsCoprodProjective.wellFoundedLT_relRightAnn`). Both full invariance of
  $\mathbf{l}_N(K)$ (`isFullyInvariant_relLeftAnn`) and the left-annihilator half of Corollary 4.11
  (`HasAnnihilatorACC.wellFoundedGT_relLeftAnn`) hold unconditionally without
  $M^{(\Lambda)}$-projectivity.

---

### 3. Lemma 4.3 (`nilpsubnil`), Lemma 4.12 (`rannncero`), and Proposition 4.13 (`subm`)

- **Lemma 4.3 (`prime_radical_14Jan22_.tex:442-458`) — proved unconditionally as stated**:
  The manuscript's proof assumes $\operatorname{Hom}_R(M, N)$ is nil (whereas Definition 3.1
  assumes $\operatorname{Hom}_R(M, Rn)$ is nil for each $n \in N$) and applies Proposition 4.1 to
  $M/K$ (whereas ACC on annihilators does not pass to arbitrary quotients $M/K$). Despite these
  two gaps in the written proof, **the unamended statement of Lemma 4.3 holds unconditionally**
  (`IsQuasiProjective.exists_nonzero_nilpotent_submodule_quotient` and
  `IsCoprodProjective.exists_nonzero_nilpotent_submodule_quotient` in
  `Papers/arxiv_2109_14043/Section4Nil.lean`):
  - Any counterexample $(M, K, N)$ would produce, for any $x \in N \setminus K$, a nonzero nil right
    ideal $J = \{g \in \operatorname{End}_R(M/K) \mid \operatorname{range}(g) \le R\bar{x}\}$
    with no nonzero square-zero right ideals (`IsQuasiProjective.lemma_4_3_obstruction`).
  - Lifting an $m$-sequence $g_{n+1} = g_n s'_n g_n$ along $R x \twoheadrightarrow R\bar{x}$ via
    quasi-projectivity yields an $m$-sequence $f_{n+1} = f_n s_n f_n$ in $\operatorname{End}_R(M)$
    such that $\operatorname{range}(f_n s_n) \le Rx \le N$. Since $N$ is a nil-submodule, each
    $f_n s_n$ is nilpotent, forcing a strictly ascending chain of right annihilator ideals
    $\operatorname{r}_{\operatorname{End}_R(M)}(f_n)$ that contradicts Proposition 4.1
    (`HasRightAnnihilatorACC (Module.End R M)`).
  - As an immediate unconditional corollary, `IsCoprodProjective.isNilSubmodule_le_primeRadical`
    shows $N \le \operatorname{rad}(M)$ for every nil-submodule $N \le M$ when $M$ is
    $M^{(\Lambda)}$-projective with ACC on annihilators.
  - We also retain the sharper hypotheses-free-on-ACC quotient forms for $K = 0$, quotient ACC,
    locally nilpotent $N$, and $N \le \operatorname{rad}(M)$.

- **Lemma 4.12 (`prime_radical_14Jan22_.tex:567-575`) and Proposition 4.13
  (`prime_radical_14Jan22_.tex:593-606`) — proved unconditionally for all $N \neq 0$**:
  Both statements omit the hypothesis $N \neq 0$ (since $0 < M$ is a proper fully invariant
  nil-submodule of any nonzero module $M$, and $\mathbf{r}_0(0) = 0$ — verified in
  `counterexample_lemma_4_12_bot` and `counterexample_prop_4_13_bot` in
  `Papers/arxiv_2109_14043/CounterexamplesAnn.lean`), and both proofs invoke Proposition 4.4
  (refuted in §1 above). Nevertheless, **both Lemma 4.12 and Proposition 4.13 hold unconditionally
  for every nonzero fully invariant nil-submodule $N \neq 0$** (without assuming local nilpotency
  of $N$, finite generation of $M$, or projectivity of $M$):
  - **Unconditional Lemma 4.12 (`IsCoprodProjective.relRightAnn_self_ne_bot`)**:
    If $\mathbf{r}_N(N) = 0$, DCC on relative right annihilators yields a nonzero finitely
    generated $K_0 \le N$ with $\mathbf{r}_N(K_0) = 0$. For any nonzero finitely generated
    $K \le N$ with $\mathbf{r}_N(K) = 0$, every $h \in \operatorname{End}_R(M)$ with
    $\operatorname{range}(h) \le K$ lies in $\operatorname{rad}(\operatorname{End}_R(M)) \le
    \mathfrak{L}(\operatorname{End}_R(M))$; taking a minimal left annihilator of a nonempty
    finite subset of $I_K = \{h \in \operatorname{End}_R(M) \mid \operatorname{range}(h) \le K\}$
    and a maximal nonzero product $g \in I_K$ gives $g(K) = 0$ and $g(x) \neq 0$ for some
    $x \in N$. Iterating $K_{n+1} = K_n + Rx_n$ yields an infinite strictly ascending chain of
    annihilator submodules $A_n = \bigcap_{k \ge n} \ker(g_k)$, contradicting
    `HasAnnihilatorACC R M`.
  - **Unconditional Proposition 4.13 (`IsCoprodProjective.exists_subm_seq`)**:
    Applying `IsCoprodProjective.relRightAnn_self_ne_bot` both to $N$ in $M$ and to
    $(N + \operatorname{Ann}^r_M(P)) / \operatorname{Ann}^r_M(P)$ in each quotient
    $M / \operatorname{Ann}^r_M(P)$ (using Proposition 4.10 and Lemma 3.2) constructs the
    required sequence $(A_k)_{k \in \mathbb{N}}$ unconditionally for all $N \neq 0$.
  - **Specializations and retained corollaries**:
    We also retain the locally nilpotent forms (`relRightAnn_self_ne_bot_of_isLocallyNilpotent`,
    `exists_subm_seq_of_isLocallyNilpotent`, which do not require full invariance), the FG and
    projective corollaries (`relRightAnn_self_ne_bot_of_isNilSubmodule_of_fg`,
    `relRightAnn_self_ne_bot_of_isNilSubmodule_of_projective`,
    `exists_subm_seq_of_isNilSubmodule_of_fg`, `exists_subm_seq_of_isNilSubmodule_of_projective`),
    the obstruction theorems (`lemma_4_12_obstruction`, `lemma_4_12_nil_obstruction`,
    `prop_4_13_obstruction`, `prop_4_13_nil_obstruction`), and the explicit verification on
    `CounterSubmodule` (`counterSubmodule_relRightAnn_self_ne_bot`,
    `counterSubmodule_prop_4_13_holds` in `Papers/arxiv_2109_14043/Counterexamples.lean`).
  For retractable Goldie modules, Theorem 5.4 (`main`) and Corollary 5.5 (`primenilgoldie`) are
  proved unconditionally in `Papers/arxiv_2109_14043/Section5.lean` via Lemma 5.3 (`mgolsgol`) and
  Lanski's Theorem 1 (`Papers/arxiv_2109_14043/Lanski.lean`), without relying on the refuted Section
  3–4 statements.

## Source & Attribution

- **Title**: *The nilpotency of the prime radical of a Goldie module*
- **Author(s)**: John A. Beachy, Mauricio Medina-Bárcenas
- **Copyright**: Copyright © 2021 John A. Beachy, Mauricio Medina-Bárcenas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.14043 (`arXiv:2109.14043v2`); arXiv math.RA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
