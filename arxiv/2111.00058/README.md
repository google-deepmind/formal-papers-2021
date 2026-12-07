# Proving dualities for $q$MZVs with connected sums (`arXiv:2111.00058`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Benjamin Brindle's paper *Proving dualities for $q$MZVs
with connected sums* (`arXiv:2111.00058`, `math.NT`, 2021).

## Formalization Notes

Source: Benjamin Brindle, *Proving dualities for $q$MZVs with connected sums*, `arXiv:2111.00058`
(`main.tex`).

None.

## Source & Attribution

- **Title**: *Proving dualities for qMZVs with connected sums*
- **Author(s)**: Benjamin Brindle
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain
  Dedication.
- **Source**: https://arxiv.org/abs/2111.00058 (`arXiv:2111.00058v1`); arXiv math.NT (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  (https://creativecommons.org/publicdomain/zero/1.0/, legal code:
  https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of
  CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion
  `README.md` files are an AI-generated mathematical formalization adapted from the
  source preprint. No endorsement by or affiliation with the original authors or copyright holders
  is implied.

## Verification Scope

All definitions, intermediate constructions, propositions, theorems, corollaries, examples, and
remarks from the compiled paper (`main.tex`) are formalized and
verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero
`sorry`s and zero external megatheorems.

- Analytic series statements are formalized for real $0 < q < 1$ (and $|x| < 1$ for connected
  sums), matching the analytic setting of Section 3 (`main.tex:322`).
- Combinatorial index-duality operations (`MultipleZeta.szDual`, `MultipleZeta.mzvDual`) and their
  involution/weight identities hold unconditionally on index lists (`List ℕ`).
- No formalization notes were found in any compiled theorem, proposition, or corollary statement
  (`## Formalization Notes`).

## Module Map

- **`PaperLib/NumberTheory/MultipleZeta/QMultipleZeta.lean`** (reusable shared module):
  - `MultipleZeta.IsAdmissible`, `MultipleZeta.IsSZAdmissible`
  - `MultipleZeta.szDual` ($\mathbf{k}^\dagger$), `MultipleZeta.mzvDual` ($\mathbf{k}^\vee$),
    block decompositions, involutivity, weight preservation, and shift compatibility
    $(\mathbf{k} - \mathbf{1})^\dagger = \mathbf{k}^\vee - \mathbf{1}$
  - `MultipleZeta.bradleyZhaoQMZV` ($\zeta_q^{\mathrm{BZ}}$),
    `MultipleZeta.schlesingerZudilinQMZV` ($\zeta_q^{\mathrm{SZ}}$), absolute summability for
    $0 < q < 1$, and classical limit
    $\lim_{q \to 1^-} (1 - q)^{\mathrm{wt}(\mathbf{k})}\zeta_q^{\mathrm{BZ}}(\mathbf{k}) =
    \zeta(\mathbf{k})$
- **`Papers/arxiv_2111_00058/ConnectedSum.lean`**:
  - `Papers.arxiv_2111_00058.connectedSum` ($Z_q(\mathbf{k}; \boldsymbol{\ell}; x)$) and
    `connectedSumENNReal` using `TauCeti.qPochhammer (q * x) q m`
  - Remark `cs-rem`: symmetry (`connectedSum_comm`), extended-real positivity/convergence dichotomy
    (`connectedSumENNReal_pos`, `connectedSumENNReal_lt_top_iff_summable`), evaluation at $x = 0$
    (`connectedSum_nil_right_zero`), and limit as $x \to 1^-$ (`tendsto_connectedSum_nil_right_one`)
  - Proposition `Boundary conditions` (`summable_connectedSumTerm_nil_right`) and joint nonempty
    summability (`summable_connectedSumTerm_of_nonempty`)
- **`Papers/arxiv_2111_00058/Transport.lean`**:
  - Telescoping identity (`connRatio`, `connRatio_sub_step`, `hasSum_connRatio_telescoping`)
  - Theorem `thm: transport rel` (`connectedSum_transport_zero_cons` [`T1`],
    `connectedSum_transport_succ_cons` [`T2`])
  - Block transport `cs-szdual-eq` (`connectedSum_block_transport`), Corollary `cs-dagger`
    (`connectedSum_nil_right_eq_nil_left_szDual`), and concrete Example
    (`example_connectedSum_one_zero`, `example_schlesingerZudilin_one_zero`)
- **`Papers/arxiv_2111_00058/TaylorSeries.lean`**:
  - Index shifting (`addIndex`, `isAdmissible_addIndex`) and compositions (`compositionFinset`)
  - Generalized Taylor series around $x = a$ (`generalTaylorTerm`, `generalTaylorSeries`,
    `taylorCoeff`, `summable_generalTaylorTerm`, `generalTaylorSeries_pos`,
    `connectedSum_taylor_at`, `generalTaylorSeries_one_pred`, `taylorCoeff_one_pred`,
    `generalTaylorSeries_one`)
- **`Papers/arxiv_2111_00058/Dualities.lean`**:
  - Theorem `SZ-dual` (`Papers.arxiv_2111_00058.sz_duality`)
  - Theorem `BZ-dual` (`Papers.arxiv_2111_00058.bz_duality`) and concrete Example deduction
    (`Papers.arxiv_2111_00058.example_bradleyZhao_two_one`)
  - Theorem `MZV-dual` (`Papers.arxiv_2111_00058.mzv_duality`)
  - Theorem `q-Ohno` (`Papers.arxiv_2111_00058.q_ohno_relation`)
- **`Papers/arxiv_2111_00058.lean`**: umbrella entry point re-exporting all modules of the
  formalization.
