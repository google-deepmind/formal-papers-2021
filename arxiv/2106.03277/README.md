# Transposed Hom-Poisson and Hom-pre-Lie Poisson Algebras and Bialgebras (`arXiv:2106.03277v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Ismail Laraiedh and Sergei Silvestrov, *Transposed Hom-Poisson and Hom-pre-Lie Poisson algebras and bialgebras* (`arXiv:2106.03277v1`).

All definitions, examples, lemmas, propositions, theorems, corollaries, and inline `\xymatrix` commutative diagrams from Sections 2–5 of `main.tex` are formalized without `sorry` and without custom axioms. Where printed statements in `arXiv:2106.03277v1` contain sign, index, or missing-hypothesis discrepancies, compiling counterexamples and sharp amended theorems are documented in `## Formalization Notes`.

## Formalization Notes

The notes below record statement discrepancies identified while formalizing Ismail Laraiedh and Sergei Silvestrov, *Transposed Hom-Poisson and Hom-pre-Lie Poisson algebras and bialgebras* (`main.tex`, `arXiv:2106.03277v1`) in Lean 4. Each item cites the exact compiled location in `arXiv:2106.03277v1`, summarizes the discrepancy, references a compiling Lean counterexample constructed on genuine finite-dimensional algebras satisfying all standing and local assumptions of the paper (valid over any characteristic-zero field `K`, and hence over algebraically closed fields of characteristic `0`), and points to the sharp amended theorem.

---

### Section 2: Transposed Hom-Poisson Algebras, Bimodules, and Matched Pairs

#### 1. Example 2.18 (`main.tex` lines 524–532)

- **Note**: The 3-dimensional bracket and linear map on `span {e₁, e₂, e₃}` are stated as forming a Hom-Poisson algebra for unconstrained parameters `a, b, c, d, λ₁, …, λ₆ ∈ K`. However, Hom-associativity on `(e₁, e₁, e₂)` and `(e₁, e₁, e₃)` forces `λ₃ = λ₅ = 0`, and the Hom-Leibniz identity further requires `a λ₁ + c λ₂ = 0`, `b λ₁ + d λ₂ = 0`, `c λ₄ = d λ₄ = c λ₆ = d λ₆ = 0`.
- **Counterexamples**:
  - `Papers.arxiv_2106_03277.not_isCommHomAssociative_ex218_counterexample`
  - `Papers.arxiv_2106_03277.not_isHomPoisson_ex218_counterexample`
  - `Papers.arxiv_2106_03277.not_isHomPoisson_ex218_homAssoc_counterexample`
- **Formalized statement**: `Papers.arxiv_2106_03277.isHomPoisson_ex218_iff` gives the exact 8-equation parameter characterization, realized nontrivially by `Papers.arxiv_2106_03277.isHomPoisson_ex218_nontrivial_witness`.

#### 2. Example 2.24 (`main.tex` lines 683–692, ``)

- **Note**: With multiplication `e₁ · e₁ = -e₁`, `e₁ · e₂ = e₂ · e₁ = e₂`, the printed map `α = -id` fails Hom-associativity at `(e₁, e₁, e₂)` in characteristic `≠ 2` (`(e₁ · e₁) · α(e₂) = e₂ ≠ -e₂ = α(e₁) · (e₁ · e₂)`). Additionally, line 690 prints `{eᵢ, eⱼ} = 0` for `(i, j) ≠ (1, 2)`, omitting the skew-symmetric value `{e₂, e₁} = -λ e₂`.
- **Counterexamples**:
  - `Papers.arxiv_2106_03277.not_isCommHomAssociative_ex224_neg_id`
  - `Papers.arxiv_2106_03277.not_isTransposedHomPoisson_ex224_neg_id`
  - `Papers.arxiv_2106_03277.not_isHomPoisson_ex224_neg_id`
- **Amended statements**: Taking `α(e₁) = -e₁, α(e₂) = e₂` (`ex224Alpha`) yields `Papers.arxiv_2106_03277.isTransposedHomPoisson_ex224`; alternatively, keeping `α = -id` and setting `e₁ · e₁ = e₁` (`LinearMap.dualNumMul K`) yields `Papers.arxiv_2106_03277.isTransposedHomPoisson_dualNum_ex224`. Both satisfy Example 2.32 (`isHomPoisson_ex224_iff`, `isHomPoisson_dualNum_ex224_iff`: Hom-Poisson iff `λ = 0`).

#### 3. Example 2.29 (`main.tex` lines 750–756)

- **Note**: For `e₁ · e₂ = e₂ · e₁ = e₁`, `e₂ · e₂ = e₂`, the printed bracket `{e₁, e₂} = e₂` fails the transposed Leibniz identity at `(e₁, e₂, e₁)` (`2 e₁ · {e₁, e₂} = 2 e₁ ≠ 0 = {e₁ · e₁, e₂} + {e₁, e₁ · e₂}`) and fails the transposed Hom-Leibniz identity for `α_{e₁}` at `(e₁, e₂, e₂)`.
- **Counterexamples**:
  - `Papers.arxiv_2106_03277.not_isTransposedHomPoisson_ex229Bad_id`
  - `Papers.arxiv_2106_03277.not_isTransposedHomPoisson_ex229Bad_alpha`
- **Amended statements**: Replacing `{e₁, e₂} = e₂` by `{e₁, e₂} = e₁` (`ex229BrFixed`) gives a genuine transposed Poisson algebra `Papers.arxiv_2106_03277.isTransposedHomPoisson_ex229Fixed_id` and its `α_{e₁}`-twist `Papers.arxiv_2106_03277.isTransposedHomPoisson_ex229Fixed`.

#### 4. Theorem 2.11 (`main.tex` lines 396–408, ``)

- **Note**: Equation `\eqref{comm1}` prints `s_A(s_B(b)x) β(x)` instead of `s_A(s_B(b)x) β(a)` (which is not well-typed unless `A = B`), and `\eqref{comm3}` symmetrically prints `s_B(s_A(y)a) α(a)` instead of `s_B(s_A(y)a) α(x)`.
- **Counterexample**: `Papers.arxiv_2106_03277.thm2_11_printed_misprint_counterexample` (exhibits an `A = B` matched pair whose bicrossed product is commutative Hom-associative while both printed equations fail).
- **Amended statements**: `LinearMap.IsHomAssocMatchedPair`, `Papers.arxiv_2106_03277.isCommHomAssociative_bicrossed`, and `Papers.arxiv_2106_03277.isCommHomAssociative_bicrossed_iff`.

#### 5. Example 2.40 (`main.tex` lines 892–895)

- **Note**: The example asserts that `(S_·, ad, α, A)` is a regular representation of any transposed Hom-Poisson algebra `(A, ·, {·, ·}, α)`. Because Definition 2.38 includes the equivariance condition `\eqref{ismail.0}`, `(S_·, ad, α, A)` is a representation if and only if both `·` and `{·, ·}` are multiplicative with respect to `α`.
- **Counterexample**: `Papers.arxiv_2106_03277.ex2_40_regular_counterexample` (`(nonMultPreLieMul R, commBracket (nonMultPreLieAst R), nonMultPreLieAlpha R)`).
- **Formalized statement**: `Papers.arxiv_2106_03277.isTransposedHomPoissonRep_regular_iff` and `LinearMap.IsTransposedHomPoisson.isTransposedHomPoissonRep_regular`.

#### 6. Theorem 2.41 (`main.tex` lines 896–932, `\eqref{isma1l.2}`–`\eqref{isma1ll.1}`)

- **Note**: Equations `\eqref{isma1l.2}`–`\eqref{isma1ll.1}` omit the dual Hom-associative and Hom-Lie representation compatibility laws (`β ∘ s(x · y) = s(y) ∘ s(α x)` and `-(β ∘ ρ({x, y})) = ρ(y) ∘ ρ(α x) - ρ(x) ∘ ρ(α y)`), misplace `β` on the LHS of `\eqref{isma1l.2}` and RHS of `\eqref{ismaill.3}`, reverse the sign of `s(x)ρ(α y) - s(y)ρ(α x)` in `\eqref{isma1l.2}`, omit `α` inside `s` in `\eqref{isma1ll.1}` (`β ∘ s(x) = s(x) ∘ β` instead of `β ∘ s(α x) = s(x) ∘ β`), and line 911 writes `α^*` instead of `α` on the `A`-summand in the semidirect twist `α + β^*` (in addition, line 898 defines both `s^*` and `ρ^*` with negative signs while the theorem writes `(-s^*, ρ^*, β^*, V^*)`, matching `(Module.Dual.transpose ∘ₗ s, dualNegTrans ρ)`).
- **Counterexample**: `Papers.arxiv_2106_03277.thm2_41_printed_counterexample` (all six structural maps `μ, br, α, s, ρ, β` nonzero).
- **Amended statements**: `Papers.arxiv_2106_03277.IsTransposedHomPoissonRep.dual_rep`, `Papers.arxiv_2106_03277.isTransposedHomPoissonRep_dual_rep_iff`, `Papers.arxiv_2106_03277.IsTransposedHomPoissonRep.isTransposedHomPoisson_semidirect_dual`, and `Papers.arxiv_2106_03277.isTransposedHomPoisson_semidirect_dual_iff` (over `LinearMap.IsTransposedHomPoissonRep.dual` and `LinearMap.isTransposedHomPoissonRep_dual_iff`).

#### 7. Example 2.42 (`main.tex` lines 933–935)

- **Note**: Asserts that `(A, S, ad, α)` and `(A^*, -S^*, ad^*, α^*)` are representations of any transposed Hom-Poisson algebra `(A, ·, {·, ·}, α)`. Beyond multiplicativity for the regular representation, the dual regular representation generally fails even when `α = id` unless `(3 : ℕ) • z · {x, y} = 0` and `(3 : ℕ) • {x · y, z} = 0` (so in characteristic `0`, iff `(A, ·, {·, ·})` is also an ordinary Poisson algebra).
- **Counterexamples**: `Papers.arxiv_2106_03277.ex2_42_regular_counterexample` and `Papers.arxiv_2106_03277.ex2_42_dual_regular_counterexample`.
- **Amended statements**: `Papers.arxiv_2106_03277.isTransposedHomPoissonRep_dual_regular_id_iff` and `Papers.arxiv_2106_03277.isTransposedHomPoissonRep_dual_regular_id_charZero_iff`.

#### 8. Theorem 2.43 (`main.tex` lines 936–971, `\eqref{101}`–`\eqref{104}`)

- **Note**: Line 938 omits the transposed Hom-Poisson representation hypotheses (`IsTransposedHomPoissonRep`) for `(s_A, ρ_A, β, B)` and `(s_B, ρ_B, α, A)`, stating only matched-pair conditions on the associative and Lie parts separately. Furthermore, `\eqref{101}` prints `ρ_B(s_B(a)x)β(b)` instead of `ρ_A(s_B(a)x)β(b)`, `\eqref{103}` prints `ρ_A(s_A(x)a)α(a)` and `{α(y), s_B(a)y}_A` instead of `ρ_B(s_A(x)a)α(y)` and `{α(x), s_B(a)y}_A`, and line 961 writes `l_A, r_A, l_B, r_B` instead of `s_A, s_B`.
- **Counterexamples**: `Papers.arxiv_2106_03277.thm2_43_missing_rep_counterexample` and `Papers.arxiv_2106_03277.thm2_43_printed_index_typos_counterexample`.
- **Amended statements**: `LinearMap.IsTransposedHomPoissonMatchedPair`, `Papers.arxiv_2106_03277.isTransposedHomPoisson_bicrossed`, and `Papers.arxiv_2106_03277.isTransposedHomPoisson_bicrossed_iff`.

---

### Section 3: Manin Triples and Transposed Hom-Poisson Bialgebras

#### 9. Theorem 3.5 (`main.tex` lines 1018–1065)

- **Note**:
  1. *Omitted centroid hypotheses*: The proof omits the twisting map `α + α^*` in evaluating `B_d`; genuine Hom-invariance requires the centroid identities `α(x · y) = α(x) · y` and `α({x, y}) = {α(x), y}` on both `A` and `A^*`.
  2. *Sign of `ad^*` (line 1026)*: Line 1026 defines `⟨ad^*_{br}(x) u^*, v⟩ = +⟨u^*, {x, v}⟩`, which gives an anti-representation rather than a Hom-Lie representation; the coadjoint action required in the matched pair is `-ad^* = dualNegTrans (leftAction br)`.
  3. *Bijectivity of `α`*: Uniqueness of the double operations `(μ_D, br_D)` as the coadjoint bicrossed product requires `α` to be bijective.
  4. *Equivariance `\eqref{Cond2}` (`α²`-stability)*: Even with bijective centroidal `α`, the `(⇒)` converse requires `α²`-stability `(α² x) · y = (α x) · y`, `{α² x, y} = {α x, y}` (and duals on `A^*`) for the coadjoint actions to satisfy `\eqref{Cond2}`.
- **Counterexamples**:
  - `Papers.arxiv_2106_03277.thm35_centroid_counterexample`
  - `Papers.arxiv_2106_03277.thm35_printed_sign_counterexample`
  - `Papers.arxiv_2106_03277.thm35_nonbijective_counterexample`
  - `Papers.arxiv_2106_03277.thm35_cond2_counterexample`
- **Amended statements**: `Papers.arxiv_2106_03277.isStdHomManinTriple_of_matchedPair_repaired`, `Papers.arxiv_2106_03277.IsStdHomManinTriple.eq_coadjBicrossed_from_dual`, and `Papers.arxiv_2106_03277.isStdHomManinTriple_iff_matchedPair_repaired`.

#### 10. Definition 3.6 (`main.tex` line 1076)

- **Note**: In Definition 3.6 line 1076, the coboundary condition is printed as `δ({x, y}) = (ad_x ⊗ α + α ⊗ ad_x) δ(y)) r` instead of `δ(x) = (ad_x ⊗ α + α ⊗ ad_x) r`.
- **Counterexample**: `Papers.arxiv_2106_03277.cobLieWitness_printed_L1076_fails` (on the coboundary Hom-Lie bialgebra `Papers.arxiv_2106_03277.isCoboundaryHomLieBialgebra_witness`).
- **Formalized statement**: `LinearMap.IsCoboundaryHomLieBialgebra`.

#### 11. Definition 3.8 (`main.tex` lines 1098–1107)

- **Note**:
  1. Line 1098 writes `(α ⊗ Δ) δ(x) = (δ ⊗ α) Δ(x) + (τ ⊗ id)(α ⊗ δ) Δ(x)`, swapping `Δ` and `δ` and omitting the factor of `2` on the left-hand side (`2 (α ⊗ δ) Δ(x)` is dual to the transposed Hom-Leibniz identity).
  2. Lines 1100–1107 state compatibility conditions replacing `·` by `∘`, omitting factors of `2` and 8 of the 10 matched-pair dual compatibility equations, and asserting Hom-Lie and infinitesimal Hom-bialgebra cocycle laws (which follow for `α = id` — `transposedHomPoissonBialgebra_id_implies` — but do not agree with the standard Manin triple / matched pair conditions when `α ≠ id`).
- **Counterexamples**:
  - `Papers.arxiv_2106_03277.dualNumCoalgebra_fails_printed_L1098`
  - `Papers.arxiv_2106_03277.sqZeroExt_zeroBr_fails_repaired_bialg_and_manin`
  - `Papers.arxiv_2106_03277.alphaZero_satisfies_bialg_not_infinitesimal`
- **Amended definitions**: `LinearMap.IsTransposedHomPoissonCoalgebra` and `LinearMap.IsTransposedHomPoissonBialgebra`.

#### 12. Theorem 3.9 (`main.tex` lines 1110–1122)

- **Note**: Beyond finite-dimensionality, the centroid identities, bijectivity of `α`, `α²`-stability, the `-ad^*` sign, and the matched-pair slot order from Theorem 3.5, the equivalence between `(1)` transposed Hom-Poisson bialgebra and `(2)`/`(3)` coadjoint matched pair / standard Manin triple requires the coadjoint representation compatibility conditions (`IsTransposedHomPoissonRep` on `A` and `A^*`), which force the `3`-torsion identities `3 · μ (α z) {x, y} = 0` and `3 · {μ (α x) y, z} = 0` (and duals) — automatically impossible over characteristic `0` unless all mixed products vanish.
- **Counterexample**: `Papers.arxiv_2106_03277.thm39_dualNum_missing_torsion_counterexample` (exhibits `(dualNumMul K, dualNumBracket K, 0, 0, id)` satisfying `(1)` while both `(2)` and `(3)` fail).
- **Amended statements & witnesses**: `Papers.arxiv_2106_03277.thm39_equiv_repaired`, `Papers.arxiv_2106_03277.thm39_charZero_torsion_equiv`, `Papers.arxiv_2106_03277.thm39_witness_charZero` (`Fin 4 → K` over any characteristic-zero field `K` with bijective `α ≠ id` and all four structural operations nonzero), and the characteristic-`3` realization `Papers.arxiv_2106_03277.thm39_witness_zmod3`.

---

### Section 4: Hom-pre-Lie Poisson Algebras

#### 13. Theorem 4.6 (`main.tex` lines 1223, 1233, `\eqref{Lie11}`, `\eqref{Lie13}`)

- **Note**: Equation `\eqref{Lie11}` prints `r_{*_A}(r_{*_B}(b)x) β(a)` instead of `r_{*_A}(l_{*_B}(b)x) β(a)`, and `\eqref{Lie13}` prints `{x, y}_B` and `r_{*_A}(y) x a` instead of `{x, y}_A` and `l_{*_A}(y) a`.
- **Counterexample**: `Papers.arxiv_2106_03277.thm46Counter_printed_lie11_fails` (on the Hom-pre-Lie matched pair `thm46Counter_isHomPreLieMatchedPair`).
- **Amended statements**: `LinearMap.IsHomPreLieMatchedPair` and `Papers.arxiv_2106_03277.isHomPreLieMatchedPair_bicrossed`.

#### 14. Example 4.9 (`main.tex` lines 1276–1280)

- **Note**: With `e₁ · e₁ = a e₂`, `e₁ * e₁ = e₁`, `e₁ * e₂ = e₂`, and `α = 2 id`, compatibility `(x · y) * α(z) = α(x) · (y * z)` on `(e₁, e₁, e₁)` reads `0 = 2 a e₂`, so over `CharZero K` the example is a Hom-pre-Lie Poisson algebra if and only if `a = 0`.
- **Counterexamples**: `Papers.arxiv_2106_03277.not_isHomPreLiePoisson_ex49_one` and `Papers.arxiv_2106_03277.not_isHomPreLiePoisson_ex49_of_ne_zero`.
- **Formalized statement**: `Papers.arxiv_2106_03277.isHomPreLiePoisson_ex49_iff`.

#### 15. Example 4.18 and Proposition 4.19 (`main.tex` lines 1467–1514)

- **Note**: The regular action (`Ex 4.18`) and morphism pullback action (`Prop 4.19`) satisfy the five mixed compatibility laws, but bimodule equivariance (`β ∘ s(x) = s(α x) ∘ β`, and similarly for `l_*`, `r_*`) requires multiplicativity (`IsMultiplicativeHomAlg`) of both operations of the target algebra.
- **Counterexamples**:
  - `Papers.arxiv_2106_03277.not_isHomPreLiePoissonBimodule_regular_nonMultPreLie`
  - `Papers.arxiv_2106_03277.not_isHomPreLiePoissonBimodule_pullback_nonMultPreLie`
- **Amended statements**: `Papers.arxiv_2106_03277.isHomPreLiePoissonBimodule_regular_iff`, `isHomPreLiePoissonBimodule_regular_repaired`, and `isHomPreLiePoissonBimodule_pullback_repaired`.

#### 16. Corollary 4.22 (`main.tex` lines 1591–1597)

- **Note**: Applying Theorem 4.21 with `α' = α^p` and `β' = β^q` requires `β^q ∘ s(x) = s(α^p(x)) ∘ β^q` (and similarly for `l_*`, `r_*`), which can fail when `p ≠ q` even for the regular bimodule of a multiplicative Hom-pre-Lie Poisson algebra.
- **Counterexample**: `Papers.arxiv_2106_03277.not_isHomPreLiePoissonBimodule_cor422_p0_q1` (`p = 0, q = 1` on the Yau-twisted dual-number algebra `cor422Mul` with `α(x₀, x₁) = (x₀, 2 x₁)`).
- **Formalized statement**: `Papers.arxiv_2106_03277.twist_pow_homPreLiePoissonBimodule` (for matching exponents `p = q`).

#### 17. Theorem 4.23 (`main.tex` lines 1617–1647, `\eqref{eq_matched_pre_5}`, `\eqref{eq_matched_pre_10}`)

- **Note**: Equation `\eqref{eq_matched_pre_10}` prints `(ρ_B(a)x) ·_A α(x)` and `-α(x) *_A (l_{*_B}(a) y)` instead of `(ρ_B(a)x) ·_A α(y)` and `-α(x) *_A (s_B(a) y)`, and `\eqref{eq_matched_pre_5}` symmetrically prints `-β(a) *_B (l_{*_A}(x) b)` instead of `-β(a) *_B (s_A(x) b)` (minor notation typos also appear in `\eqref{eq_matched_pre_4}`, `\eqref{eq_matched_pre_6}`, and `\eqref{eq_matched_pre_9}`).
- **Counterexample**: `Papers.arxiv_2106_03277.matchedWitness_printed_eq_matched_pre_fails`.
- **Amended statements**: `LinearMap.IsHomPreLiePoissonMatchedPair`, `Papers.arxiv_2106_03277.isHomPreLiePoisson_bicrossed_iff`, and `Papers.arxiv_2106_03277.isHomPreLiePoisson_bicrossed`.

---

### Section 5: $\mathcal{O}$-Operators and Rota–Baxter Operators

#### 18. Lemma 5.2 and Lemma 5.6 (`main.tex` lines 1690–1696, 1731–1737)

- **Note**: Lemma 5.2 (``) states its hypothesis on `(l, r, β, V)` while defining `u ◇ v = s(T u) v + s(T v) u` via `s` (`s` itself must be a commutative Hom-associative bimodule for `(V, ◇, β)` to be commutative Hom-associative). Lemma 5.6 (``) writes `(V, *, α)` for the induced Hom-pre-Lie algebra on a Hom-module `(V, β)` where the twist map `(V, *, β)` is required.
- **Counterexamples**:
  - `Papers.arxiv_2106_03277.lem5_2_non_bimodule_counterexample`
  - `Papers.arxiv_2106_03277.lem5_6_printed_alpha_counterexample`
- **Amended statements**: `Papers.arxiv_2106_03277.homAssocOOperator_structure` and `Papers.arxiv_2106_03277.homLieOOperator_structure`.

#### 19. Examples 5.5, 5.9, and 5.12 (`main.tex` lines 1728–1730, 1747–1749, 1810–1815)

- **Note**: Defining Rota–Baxter operators via the regular/adjoint representation implicitly assumes `(ad, α)` and `(S_·, ad, α)` are representations, which holds if and only if the underlying operations are multiplicative (`IsMultiplicativeHomAlg`).
- **Counterexample**: `Papers.arxiv_2106_03277.nonMult_not_regular_rep`.
- **Amended statements**: `Papers.arxiv_2106_03277.isHomLieRep_regular_iff_isMultiplicativeHomAlg`, `Papers.arxiv_2106_03277.isTransposedHomPoissonRep_regular_iff`, `Papers.arxiv_2106_03277.homLieRotaBaxter_structure`, and `Papers.arxiv_2106_03277.transposedHomPoissonRotaBaxter_repaired`.

#### 20. Theorem 5.10, Corollary 5.11, and Example 5.12 (`main.tex` lines 1750–1815)

- **Note**:
  1. *Twist map and sign (Theorem 5.10)*: Line 1753 writes `(V, ◇, *, α)` instead of `(V, ◇, *, β)`, and line 1786 prints `+ ρ(T(β(v))) s(T(w)) u` instead of `- ρ(T(β(v))) s(T(w)) u`.
  2. *Hom-pre-Lie Poisson compatibility (Theorem 5.10 & Example 5.12)*: The induced operations `u ◇ v = s(T u) v + s(T v) u` and `u * v = ρ(T u) v` on `V` (and their pushforwards `(◇', *')` on `T(V)`) do not in general satisfy the Hom-pre-Lie Poisson compatibility identities (`\eqref{eq:pre-Poisson 1}`, `\eqref{eq:pre-Poisson 2}`) — even when `T` is an invertible Rota–Baxter operator (`truncPolyKRB K` on `Fin 3 → K`). They always yield a transposed Hom-Poisson algebra `(V, ◇, [·, ·]_C, β)` with morphism `T` onto the subalgebra `T(V)`, a Hom-pre-Lie structure `*'` on `T(V)` with morphism `T`, and a two-sided Hom-ideal `ker T`, while Hom-pre-Lie Poisson compatibility holds iff `homPreLiePoissonOOpDefect₁ = 0`.
  3. *Invertible $\mathcal{O}$-operator equivalence (Corollary 5.11)*: Both directions fail as stated. `(K, ·, 0, id)` is a pre-Lie Poisson algebra that admits no invertible $\mathcal{O}$-operator for any representation `(s, ρ, β, V)` over characteristic `0` (and `id` is never an associative $\mathcal{O}$-operator on a nontrivial unital commutative ring); conversely, `x *' y = T(ρ(x) T⁻¹(y))` generally fails `IsHomPreLiePoisson` (`truncPolyKRBEquiv K`).
- **Counterexamples**:
  - `Papers.arxiv_2106_03277.not_isHomPreLiePoisson_truncPolyK_induced`
  - `Papers.arxiv_2106_03277.not_isHomPreLiePoisson_truncPolyK_range`
  - `Papers.arxiv_2106_03277.not_exists_invertible_oOperator_baseField`
  - `LinearMap.not_isHomAssocOOperator_id` / `Papers.arxiv_2106_03277.not_isTransposedHomPoissonOOperator_id`
  - `Papers.arxiv_2106_03277.not_isHomPreLiePoisson_invOOpPreLie_truncPolyK`
- **Amended statements**:
  - `Papers.arxiv_2106_03277.transposedHomPoissonOOperator_repaired` and `Papers.arxiv_2106_03277.transposedHomPoissonRotaBaxter_repaired`
  - `Papers.arxiv_2106_03277.isHomPreLiePoisson_oOperator_iff_defect₁`, `Papers.arxiv_2106_03277.isHomPreLiePoisson_invOOpPreLie_iff`, and `Papers.arxiv_2106_03277.isHomPreLiePoisson_rotaBaxter_iff`
  - `Papers.arxiv_2106_03277.exists_multiplicative_homPreLie_iff_exists_invertible_homLieOOperator` (exact invertible $\mathcal{O}$-operator equivalence on the Hom-Lie side).

## Source & Attribution

- **Title**: *Transposed Hom-Poisson and Hom-pre-Lie Poisson algebras and bialgebras*
- **Author(s)**: Ismail Laraiedh, Sergei Silvestrov
- **Copyright**: Copyright © 2021 Ismail Laraiedh, Sergei Silvestrov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.03277 (`arXiv:2106.03277v1`); arXiv math.RA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Generality**: Canonical algebraic structures and constructions in `PaperLib.Algebra.HomAlgebra.*` are universe-polymorphic over arbitrary commutative rings `R` (or modules with `[Invertible (2 : R)]` where division by `2` is genuinely used); paper-level specializations in `Papers.arxiv_2106_03277` verify all hypotheses over general fields `K` (and `[CharZero K]` where characteristic zero is required, as well as characteristic-`3` witnesses where `3`-torsion is sharp).
- **Diagrams**: All four inline `\xymatrix` diagrams in Section 4 (`main.tex` lines 1291–1303 and 1401–1404) are formalized (`Papers.arxiv_2106_03277.isHomPairHom_iff_tensorProduct_diagrams`, `Papers.arxiv_2106_03277.subadjacent_transposedHomPoisson`, and `Papers.arxiv_2106_03277.subadjacent_diagram_commutes`).

## Module Structure

- `Papers/arxiv_2106_03277.lean` (`Papers.arxiv_2106_03277`): top-level module exporting all five paper modules.
- Shared reusable Hom-algebra foundations in `PaperLib/Algebra/HomAlgebra/`:
  - `PaperLib.Algebra.HomAlgebra.TransposedPoisson`: Hom-module, Hom-associative, Hom-Lie, Hom-Poisson, transposed Hom-Poisson, Hom-pre-Lie, and Hom-pre-Lie Poisson predicates, morphisms, ideals/subalgebras, derivations/Wronskian brackets, tensor products, Yau twists, rigidity, and separation witnesses.
  - `PaperLib.Algebra.HomAlgebra.Representation`: bimodules and representations, semidirect products on `A × V`, regular and pullback representations, Yau twists, and dual representation equivalences.
  - `PaperLib.Algebra.HomAlgebra.MatchedPair`: matched pairs and bicrossed products on `A × B`, sub-adjacent matched-pair reductions, and dual/regular witnesses.
  - `PaperLib.Algebra.HomAlgebra.OOperator`: associative, Hom-Lie, and transposed Hom-Poisson $\mathcal{O}$-operators and Rota–Baxter operators, induced structures, range subalgebras, and kernel invariance.
  - `PaperLib.Algebra.HomAlgebra.Coalgebra`: Hom-coalgebra predicates, triple-tensor associator/permutation maps, `dualComulMul`, and dual algebra–coalgebra equivalences.
  - `PaperLib.Algebra.HomAlgebra.Bialgebra`: invariant bilinear forms, Manin triples, standard Manin triples, Hom-Lie/infinitesimal/transposed Hom-Poisson bialgebras, forced `3`-torsion, and `3`- and `4`-dimensional witnesses.
  - `PaperLib.Algebra.HomAlgebra.Duality`: coadjoint actions, finite-dimensional bialgebra / matched-pair / standard Manin triple equivalences, and `3`- and `4`-dimensional realizations.
- Paper modules inside `namespace Papers.arxiv_2106_03277`:
  - `Papers/arxiv_2106_03277/TransposedHomPoisson.lean` (Section 2, Part 1)
  - `Papers/arxiv_2106_03277/MatchedPairs.lean` (Section 2, Part 2)
  - `Papers/arxiv_2106_03277/ManinTriples.lean` (Section 3)
  - `Papers/arxiv_2106_03277/HomPreLiePoisson.lean` (Section 4)
  - `Papers/arxiv_2106_03277/OOperators.lean` (Section 5)

## Section-to-Declaration Correspondence

| Source (`main.tex`, `arXiv:2106.03277v1`) | Lean declarations |
|:--- |:--- |
| Sec. 2: Defs 2.1–2.8, Exs 2.6–2.7 | `LinearMap.IsHomIntertwiner`, `isHomIntertwiner_iff_apply`, `isMultiplicativeHomAlg_iff_isHomAlgHom`, `isHomAssociative_iff_homAssociator`, `ex26Mul₁`, `ex26Mul₂`, `ex27Mul₁`, `ex27Mul₂`, `isHomDerivation_iff_apply` (`TransposedHomPoisson.lean`) |
| Sec. 2: Defs 2.9, 2.14, Props 2.10, 2.15, Thms 2.11, 2.16 | `LinearMap.IsHomAssocBimodule`, `LinearMap.IsHomLieRep`, `LinearMap.IsHomAssocMatchedPair`, `LinearMap.IsHomLieMatchedPair`, `isCommHomAssociative_semidirect_of_bimodule`, `isCommHomAssociative_semidirect_iff`, `isCommHomAssociative_bicrossed`, `isCommHomAssociative_bicrossed_iff`, `isHomLieBracket_semidirect_of_rep`, `isHomLieBracket_semidirect_iff`, `isHomLieBracket_bicrossed`, `isHomLieBracket_bicrossed_iff`, `homSemidirect_isHomPairHom_inl`, `homBicrossed_isHomPairHom_inl`, `thm2_11_printed_misprint_counterexample` (`MatchedPairs.lean`) |
| Sec. 2: Def 2.12, Ex 2.13, Def 2.17, Ex 2.18, Prop 2.19 | `isHomLieBracket_iff_alt`, `isHomLieBracket_commDerivBracket`, `isHomPoisson_iff_left`, `isHomPoisson_commDerivBracket`, `isHomPoisson_ex218_iff` (`TransposedHomPoisson.lean`) |
| Sec. 2: Defs 2.20–2.21, Props 2.22–2.23, Ex 2.24 | `LinearMap.IsTransposedHomPoisson`, `isTransposedHomPoisson_iff_half`, `isHomIdeal_isHomSubalgebra`, `isTransposedHomPoisson_homTensor`, `isTransposedHomPoisson_homWronskianBracket`, `isTransposedHomPoisson_ex224` (`TransposedHomPoisson.lean`) |
| Sec. 2: Lems 2.25–2.27, 2.30, Thm 2.28, Ex 2.29, Prop 2.31, Ex 2.32 | `mixed_mul_bracket_of_id`, `mixed_mul_bracket_ring`, `isCommHomAssociative_mul_left`, `isHomLieBracket_mul_left`, `isTransposedHomPoisson_mul_left`, `isTransposedHomPoisson_ex229Fixed`, `cyclic_mul_apply_of_isTransposedHomPoisson`, `isHomPoisson_and_isTransposedHomPoisson_iff` (`TransposedHomPoisson.lean`) |
| Sec. 2: Defs 2.34, 2.36, Thm 2.35, Prop 2.37 | `yauTwist_of_transposedPoisson`, `yauTwist_isHomPairHom`, `not_isRigid_of_yauTwist`, `nonRigid_witness_2d` (`TransposedHomPoisson.lean`) |
| Sec. 2: Def 2.38, Prop 2.39, Ex 2.40, Thm 2.41, Ex 2.42, Thm 2.43 | `isTransposedHomPoissonRep_iff_smul_two`, `isTransposedHomPoisson_semidirect_of_rep`, `isTransposedHomPoisson_semidirect_iff`, `isTransposedHomPoissonRep_regular_iff`, `IsTransposedHomPoissonRep.dual_rep`, `isTransposedHomPoissonRep_dual_rep_iff`, `IsTransposedHomPoissonRep.isTransposedHomPoisson_semidirect_dual`, `isTransposedHomPoisson_semidirect_dual_iff`, `isTransposedHomPoissonRep_dual_regular_id_iff`, `isTransposedHomPoisson_bicrossed`, `isTransposedHomPoisson_bicrossed_iff`, `thm2_41_printed_counterexample`, `thm2_43_missing_rep_counterexample`, `thm2_43_printed_index_typos_counterexample` (`MatchedPairs.lean`) |
| Sec. 3: Defs 3.1–3.3, Rmk 3.4 | `isInvariantHomBilinForm_iff_apply`, `isTransposedHomPoisson_subalgebra`, `stdManinBilinForm_apply_eq`, `stdHomManinTriple_factors`, `isHomManinTriple_of_stdHomManinTriple` (`ManinTriples.lean`) |
| Sec. 3: Thm 3.5 | `isStdHomManinTriple_of_matchedPair_repaired`, `IsStdHomManinTriple.eq_coadjBicrossed_from_dual`, `isStdHomManinTriple_iff_matchedPair_repaired`, `stdHomManinTriple_three_nsmul_zero`, `thm35_centroid_counterexample`, `thm35_printed_sign_counterexample`, `thm35_nonbijective_counterexample`, `thm35_cond2_counterexample` (`ManinTriples.lean`) |
| Sec. 3: Defs 3.6–3.8 | `isCoboundaryHomLieBialgebra_witness`, `cobLieWitness_printed_L1076_fails`, `isCoboundaryInfinitesimalHomBialgebra_witness`, `isTransposedHomPoissonCoalgebra_dualNum`, `dualNumCoalgebra_fails_printed_L1098`, `sqZeroExt_zeroBr_fails_repaired_bialg_and_manin`, `alphaZero_satisfies_bialg_not_infinitesimal`, `transposedHomPoissonBialgebra_id_implies` (`ManinTriples.lean`) |
| Sec. 3: Thm 3.9 | `thm39_equiv_repaired`, `thm39_charZero_torsion_equiv`, `thm39_dualNum_missing_torsion_counterexample`, `thm39_witness_charZero`, `thm39_witness_zmod3` (`ManinTriples.lean`) |
| Sec. 4: Def 4.1, Lem 4.2, Def 4.3, Props 4.4–4.5, 4.7, Thm 4.6 | `homLieBracket_commBracket`, `isHomPreLie_semidirect_of_bimodule`, `isHomLieRep_sub_of_bimodule`, `isHomPreLieMatchedPair_bicrossed`, `isHomLieMatchedPair_sub_of_homPreLieMatchedPair`, `thm46Counter_printed_lie11_fails` (`HomPreLiePoisson.lean`) |
| Sec. 4: Defs 4.8, 4.10, Ex 4.9, Thms 4.11, 4.15, Props 4.12, 4.14, Cor 4.13 | `isHomPreLiePoisson_ex49_iff`, `isHomPairHom_iff_tensorProduct_diagrams`, `yauTwist_homPreLiePoisson`, `yauTwist_homPairHom`, `twist_morphism_homPreLiePoisson`, `derivedType1_homPreLiePoisson`, `derivedType2_homPreLiePoisson`, `homTensor_homPreLiePoisson`, `subadjacent_transposedHomPoisson`, `subadjacent_diagram_commutes` (`HomPreLiePoisson.lean`) |
| Sec. 4: Def 4.16, Props 4.17, 4.19, Ex 4.18, Cors 4.20, 4.22, 4.24, Thms 4.21, 4.23 | `isHomPreLiePoisson_semidirect_of_bimodule`, `isHomPreLiePoissonBimodule_regular_iff`, `isHomPreLiePoissonBimodule_regular_repaired`, `isHomPreLiePoissonBimodule_pullback_repaired`, `isTransposedHomPoissonRep_sub_of_bimodule`, `twist_homPreLiePoissonBimodule`, `twist_pow_homPreLiePoissonBimodule`, `isHomPreLiePoisson_bicrossed_iff`, `isHomPreLiePoisson_bicrossed`, `isTransposedHomPoissonMatchedPair_sub_of_homPreLiePoissonMatchedPair`, `matchedWitness_printed_eq_matched_pre_fails` (`HomPreLiePoisson.lean`) |
| Sec. 5: Defs 5.1, 5.4, 5.8, Lems 5.2, 5.6, Cors 5.3, 5.7, Exs 5.5, 5.9 | `homAssocOOperator_structure`, `homLieOOperator_structure`, `lem5_2_non_bimodule_counterexample`, `lem5_6_printed_alpha_counterexample`, `isHomLieRep_regular_iff_isMultiplicativeHomAlg`, `homLieRotaBaxter_structure`, `nonMult_not_regular_rep` (`OOperators.lean`) |
| Sec. 5: Thm 5.10, Cor 5.11, Ex 5.12 | `homPreLiePoissonOOpDefect₁_eq`, `isHomPreLiePoisson_oOperator_iff_defect₁`, `transposedHomPoissonOOperator_repaired`, `not_isHomPreLiePoisson_truncPolyK_induced`, `not_isHomPreLiePoisson_truncPolyK_range`, `not_exists_invertible_oOperator_baseField`, `not_isHomPreLiePoisson_invOOpPreLie_truncPolyK`, `exists_multiplicative_homPreLie_iff_exists_invertible_homLieOOperator`, `isHomPreLiePoisson_invOOpPreLie_iff`, `transposedHomPoissonRotaBaxter_repaired`, `isHomPreLiePoisson_rotaBaxter_iff` (`OOperators.lean`) |
