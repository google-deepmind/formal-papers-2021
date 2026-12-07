# Formalization of *Centers of Multilinear Forms and Applications* (`arXiv:2110.07915`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of:

> Hua-Lin Huang, Huajun Lu, Yu Ye, and Chi Zhang,
> *Centers of Multilinear Forms and Applications*, `arXiv:2110.07915`
> (`main.tex`).

## Formalization Notes

Paper: *Centers of Multilinear Forms and Applications* (Hua-Lin Huang, Huajun Lu, Yu Ye, Chi Zhang)
Source: `main.tex`

Five boundary omissions in `main.tex` are documented below with exact source locations,
mathematical explanations of counterexamples satisfying all remaining standing hypotheses (including
$d > 2$ and $\mathrm{char}\,\mathbb{k} = 0$ or $\mathrm{char}\,\mathbb{k} > d$ on `main.tex` line
115), compiling Lean 4 disproofs, and sharp amended theorems.

---

### Note 1a — Example 2.3 (`n ≥ 3`): Cardinality Bound on Distinct Ratios

1. **Source location**: `main.tex`, Example 2.3, lines 184–191:
   > *"If $n \geq 3$, let $p_1, \dots, p_n, q_1, \dots, q_n$ be $2n$ nonzero elements of $\mathbb{k}$ such that $\frac{p_j}{p_i} \neq \frac{q_j}{q_i}$ whenever $i \neq j$."*

2. **Counterexample explanation**: The pairwise ratio inequality $p_j / p_i \neq q_j / q_i$ ($i \neq j$) is equivalent to $p_i / q_i \neq p_j / q_j$ for $i \neq j$, i.e. injectivity of $i \mapsto p_i q_i^{-1} \in \mathbb{k}^\times$. Over a finite field $\mathbb{k}$ of characteristic $> d$ (for example $\mathbb{k} = \mathbb{F}_5$, $\mathrm{char}\,\mathbb{F}_5 = 5 > 3 = d$), $|\mathbb{F}_5^\times| = 4$, so by the pigeonhole principle no such parameter tuple exists whenever $n \geq |\mathbb{k}|$ (in particular at $n = 5$). Note that central jointly nondegenerate $d$-linear forms *do* exist unconditionally over every field for every $d \geq 3$ and $n \geq 1$, via a cyclic-shift slice construction that avoids distinct nonzero scalar parameters.

3. **Lean 4 counterexample and formalization**:
   - `Papers.arxiv_2110_07915.not_exists_exampleHigherDimParams_zmod5` in `Papers/arxiv_2110_07915/MatrixSliceCenter.lean` (`ZMod 5`, `n = 5`).

4. **Sharp amended theorems**:
   - `Papers.arxiv_2110_07915.exists_exampleHigherDimParams_of_lt_card` (`n < Nat.card k`), `Papers.arxiv_2110_07915.exists_exampleHigherDimParams_of_infinite` (`[Infinite k]`), `Papers.arxiv_2110_07915.isCentral_exampleHigherDimForm`, and `Papers.arxiv_2110_07915.isJointNondegenerate_exampleHigherDimForm` in `Papers/arxiv_2110_07915/MatrixSliceCenter.lean`.
   - Unconditional field-independent replacement over **every** field `k` for all `3 ≤ d` and `1 ≤ n`: `Papers.arxiv_2110_07915.universalCentralForm`, `Papers.arxiv_2110_07915.isCentral_universalCentralForm`, `Papers.arxiv_2110_07915.isJointNondegenerate_universalCentralForm`, `Papers.arxiv_2110_07915.exists_isCentral_and_isJointNondegenerate`, and `Papers.arxiv_2110_07915.exists_isCentral_and_isJointNondegenerate_form` in `Papers/arxiv_2110_07915/ZariskiCentral.lean`.

---

### Note 1b — Theorem 1.3 & Theorem 3.4(4): Zero-Dimensional Domain `dim V = 0`

1. **Source location**: `main.tex`, Theorem 1.3 (lines 105–107) and Theorem 3.4(4) (line 244):
   > *"The set of all central $d$-linear forms is Zariski open and dense in $T_{d,n}$."*
   > *"$C_{V,d,T}$ is a Zariski open and dense subset of $M_{V,d,T}$."*

2. **Counterexample explanation**: When $\dim_{\mathbb{k}} V = 0$ (`Subsingleton V`), $\mathrm{End}_{\mathbb{k}}(V) = \{0\}$ has $\mathbb{k}$-dimension $0$, whereas $\dim_{\mathbb{k}} \mathbb{k} = 1$, so $Z(V, T, \Theta) \not\cong \mathbb{k}$ for the unique $d$-linear map $\Theta = 0$. Consequently $C_{V,d,T} = \emptyset$ on the singleton space $M_{V,d,T} = \{0\}$, which is open but **not** dense even over $\mathbb{k} = \mathbb{C}$ with $d = 3$.

3. **Lean 4 counterexample and formalization**:
   - `Papers.arxiv_2110_07915.not_dense_zariski_setOf_isCentral_subsingleton_domain` in `Papers/arxiv_2110_07915/ZariskiCentral.lean` (`k = ℂ`, `V = Fin 0 → ℂ`, `T = ℂ`, `d = 3`).

4. **Sharp amended theorems**:
   - Unconditional Zariski openness (including `Subsingleton V`): `Papers.arxiv_2110_07915.isOpen_zariski_setOf_isCentral` and `Papers.arxiv_2110_07915.isOpen_zariski_setOf_isCentral_form` in `Papers/arxiv_2110_07915/ZariskiCentral.lean`.
   - Zariski openness and density with `[Nontrivial V]`: `Papers.arxiv_2110_07915.isOpen_and_dense_zariski_setOf_isCentral_form` and `Papers.arxiv_2110_07915.isOpen_and_dense_zariski_setOf_isCentral` in `Papers/arxiv_2110_07915/ZariskiCentral.lean`.

---

### Note 1c — Theorem 3.4(4): Zero-Dimensional Codomain `dim T = 0` with `dim V ≥ 2`

1. **Source location**: `main.tex`, Definition 3.1 (line 203) and Theorem 3.4(4) (lines 238–244):
   > *"Let $V$ and $T$ be two finite dimensional vector spaces over $\mathbb{k}$."*
   > *"$C_{V,d,T}$ is a Zariski open and dense subset of $M_{V,d,T}$."*

2. **Counterexample explanation**: When $\dim_{\mathbb{k}} T = 0$ (`Subsingleton T`) and $\dim_{\mathbb{k}} V \geq 2$, the space $M_{V,d,T} = \{0\}$ consists solely of the zero map $\Theta = 0$, whose center is $Z(V, T, 0) = \mathrm{End}_{\mathbb{k}}(V)$ of dimension $(\dim_{\mathbb{k}} V)^2 \geq 4 \neq 1$. Thus $C_{V,d,T} = \emptyset$, which is not dense in $M_{V,d,T} = \{0\}$ even over $\mathbb{k} = \mathbb{C}$ with $V = \mathbb{C}^2$ and $d = 3$. (Notice that if $(V, T)$ admits at least one jointly nondegenerate $d$-linear map $\Theta_0$ as in line 239 with $\dim_{\mathbb{k}} V \geq 1$, then $T$ is automatically nontrivial.)

3. **Lean 4 counterexample and formalization**:
   - `Papers.arxiv_2110_07915.not_dense_zariski_setOf_isCentral_subsingleton_codomain` in `Papers/arxiv_2110_07915/ZariskiCentral.lean` (`k = ℂ`, `V = Fin 2 → ℂ`, `T = Fin 0 → ℂ`, `d = 3`).

4. **Sharp amended theorems**:
   - `Papers.arxiv_2110_07915.isOpen_and_dense_zariski_setOf_isCentral` (`[Nontrivial V] [Nontrivial T]`) and `Papers.arxiv_2110_07915.IsJointNondegenerate.isOpen_and_dense_zariski_setOf_isCentral` (`[Nontrivial V]` + jointly nondegenerate witness `Θ₀`) in `Papers/arxiv_2110_07915/ZariskiCentral.lean`.

---

### Note 1d — Theorem 1.3 & Theorem 3.4(4): Affine Rational-Point Zariski Density over Finite Fields

1. **Source location**: `main.tex`, line 115, Theorem 1.3 (lines 105–107), Proof of Theorem 1.3 (line 194), and Theorem 3.4(4) (line 244):
   > *"Throughout we assume that $d > 2$ is an integer, $\mathbb{k}$ is a field of characteristic $0$ or $> d$."*
   > *"Consequently, $C$ is a nonempty Zariski open set of $T_{d,n}$ and so is dense."*

2. **Counterexample explanation**: The paper defines $T_{d,n}$ (line 103) and $M_{V,d,T}$ (line 238) as the $\mathbb{k}$-vector spaces of $\mathbb{k}$-rational multilinear forms/maps equipped with the affine polynomial Zariski topology (`Module.zariskiTopology`). Over a finite field $\mathbb{k}$ of characteristic $> d$ — e.g. $\mathbb{k} = \mathbb{F}_5$ ($\mathrm{char}\,\mathbb{F}_5 = 5 > 3$) with $n = 2$ and $d = 3$ — $T_{3,2}(\mathbb{F}_5)$ is a finite $\mathrm{T}_1$ topological space, hence discrete: every subset is closed, so a nonempty Zariski open subset is dense if and only if it equals the entire space. Since $0 \in T_{3,2}(\mathbb{F}_5)$ has center $M_2(\mathbb{F}_5)$ of dimension $4 > 1$, $0 \notin C$, so $\overline{C} = C \neq T_{3,2}(\mathbb{F}_5)$ and $C$ is **not** dense. Over any infinite field $\mathbb{k}$ (`[Infinite k]`), `Module.zariskiTopology` is irreducible (`IrreducibleSpace`), so nonempty Zariski open subsets are indeed dense.

3. **Lean 4 counterexample and formalization**:
   - `Papers.arxiv_2110_07915.not_dense_zariski_setOf_isCentral_zmod5` in `Papers/arxiv_2110_07915/ZariskiCentral.lean` (`k = ZMod 5`, `V = Fin 2 → ZMod 5`, `T = ZMod 5`, `d = 3`).

4. **Sharp amended theorems**:
   - Unconditional Zariski openness over every field: `Papers.arxiv_2110_07915.isOpen_zariski_setOf_isCentral` and `Papers.arxiv_2110_07915.isOpen_zariski_setOf_isCentral_form` in `Papers/arxiv_2110_07915/ZariskiCentral.lean`.
   - Zariski openness and density over infinite fields (`[Infinite k]`): `Papers.arxiv_2110_07915.dense_zariski_setOf_isCentral`, `Papers.arxiv_2110_07915.dense_zariski_setOf_isCentral_form`, `Papers.arxiv_2110_07915.isOpen_and_dense_zariski_setOf_isCentral`, `Papers.arxiv_2110_07915.isOpen_and_dense_zariski_setOf_isCentral_form`, and `Papers.arxiv_2110_07915.IsJointNondegenerate.isOpen_and_dense_zariski_setOf_isCentral` in `Papers/arxiv_2110_07915/ZariskiCentral.lean`.

---

### Note 2 — Theorem 3.8(1): `1`-Dimensional Zero Indecomposable Summands Break `r = s`

1. **Source location**: `main.tex`, Theorem 3.8(1) (line 319):
   > *"Suppose $\Delta \simeq_s \Theta$. Let $\Delta = \Delta_0 \oplus \Delta_1 \oplus \cdots \oplus \Delta_r$ (resp. $\Theta = \Theta_0 \oplus \Theta_1 \oplus \cdots \oplus \Theta_s$) be the decomposition of $\Delta$ (resp. $\Theta$) as direct sum of zero maps and indecomposable $d$-linear maps where $\Delta_0$ and $\Theta_0$ are zero maps and the other $\Delta_i$'s and $\Theta_i$'s are indecomposable. Then we have $r = s$, and $\Delta_i \simeq \Theta_i$ for each $i$ after suitable reordering of $\Theta_i$'s."*

2. **Counterexample explanation**: By Definition 3.1(3) (line 207), a $d$-linear map $(L, T, \Xi)$ on a nonzero vector space $L$ is decomposable if and only if $L = L_1 \oplus L_2$ for two *nonzero* subspaces $L_1, L_2$. When $\dim_{\mathbb{k}} L = 1$, no such nontrivial subspace splitting exists, so the $1$-dimensional zero map $(L, T, 0)$ is **indecomposable** (`Papers.arxiv_2110_07915.isIndecomposable_of_finrank_eq_one`). Taking $\mathbb{k} = \mathbb{C}$, $d = 3$, and $\Delta = \Theta = 0$ on $\mathbb{C}^3 = \mathrm{span}(e_1) \oplus \mathrm{span}(e_2) \oplus \mathrm{span}(e_3)$, the two decompositions
   - $U_0 = \mathrm{span}(e_1, e_2)$ ($\Delta_0 = 0$) and $U_1 = \mathrm{span}(e_3)$ ($\Delta_1 = 0$, indecomposable, $r = 1$), versus
   - $V_0 = \mathrm{span}(e_1)$ ($\Theta_0 = 0$), $V_1 = \mathrm{span}(e_2)$, and $V_2 = \mathrm{span}(e_3)$ ($\Theta_1 = \Theta_2 = 0$, both indecomposable, $s = 2$)
   satisfy every hypothesis of line 319 yet have $r = 1 \neq 2 = s$. In the paper's proof (line 326), the authors implicitly define $U_0$ and $V_0$ to be the *entire* joint radicals of $\Delta$ and $\Theta$, which is equivalent to requiring the indecomposable summands $\Delta_1, \dots, \Delta_r$ and $\Theta_1, \dots, \Theta_s$ to be **nonzero** (and hence jointly nondegenerate by `Papers.arxiv_2110_07915.IsIndecomposable.isJointNondegenerate_or_eq_zero_and_finrank_eq_one`). Note also the typographical $\Delta_i \simeq \Theta_i$ on line 319 for $\Delta_i \simeq_s \Theta_i$, as explicitly proved and cited on lines 335 and 349.

3. **Lean 4 counterexample and formalization**:
   - `Papers.arxiv_2110_07915.not_card_eq_of_zero_indecomposable_summands` (with `Papers.arxiv_2110_07915.isIndecomposable_of_finrank_eq_one`) in `Papers/arxiv_2110_07915/SymmetricEquivalence.lean`.

4. **Sharp amended theorems**:
   - Uniqueness for arbitrary zero-plus-nonzero-indecomposable splittings: `Papers.arxiv_2110_07915.exists_equiv_symmetricallyEquivalentWith_of_zero_and_nonzero_indecomposable`, `Papers.arxiv_2110_07915.exists_equiv_symmetricallyEquivalent_of_zero_and_nonzero_indecomposable`, `Papers.arxiv_2110_07915.exists_fin_equiv_symmetricallyEquivalentWith_of_zero_and_nonzero_indecomposable`, and `Papers.arxiv_2110_07915.exists_fin_equiv_symmetricallyEquivalent_of_zero_and_nonzero_indecomposable` in `Papers/arxiv_2110_07915/SymmetricEquivalence.lean`.
   - Canonical existence and summandwise symmetric equivalence splitting off `jointRadical`: `Papers.arxiv_2110_07915.exists_zero_and_indecomposable_decomposition_of_isSymmetricallyEquivalentWith` and `Papers.arxiv_2110_07915.exists_zero_and_indecomposable_decomposition_of_isSymmetricallyEquivalent` in `Papers/arxiv_2110_07915/SymmetricEquivalence.lean`.

## Source & Attribution

- **Title**: *Centers of multilinear forms and applications*
- **Author(s)**: Hua-Lin Huang, Huajun Lu, Yu Ye, Chi Zhang
- **Copyright**: Copyright © 2023 Hua-Lin Huang, Huajun Lu, Yu Ye, Chi Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.07915 (`arXiv:2110.07915v1`); DOI: https://doi.org/10.1016/j.laa.2023.05.012; Linear Algebra and its Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Canonical Carriers

- **$d$-linear maps and forms**: `(Fin d → V) →ₘₗ[k] T` (`MultilinearMap k (fun _ : Fin d ↦ V) T`), specializing directly to $d$-linear forms when `T = k`.
- **Centers and centrality**: `centerSubmodule : Submodule k (Module.End k V)` and `center hd : Subalgebra k (Module.End k V)` (`3 ≤ d`), with `IsCentral Θ hd := Nonempty (center Θ hd ≃ₐ[k] k)`.
- **Zariski topology on multilinear spaces**: `Module.zariskiTopology k ((Fin d → V) →ₘₗ[k] T)` from `PaperLib.AlgebraicGeometry.Variety.ModuleZariski`.
- **Homogeneous polynomials, Hessian centers, and Jacobian ideals**: `MvPolynomial σ k`, `MvPolynomial.IsHomogeneous`, `TauCeti.hessian (MvPolynomial.pderiv (R := k)) f`, `MvPolynomial.jacobianIdeal`, and `MvPolynomial.linearSubst`.
- **Symmetric equivalence, isomorphism, and congruence**: both fixed-target relations (`IsSymmetricallyEquivalentWith ψ`, `IsIsomorphicWith ψ`, and congruence `IsFormSymmetricallyEquivalent`, `IsCongruent` for `ψ = id`) and variable-target relations (`IsSymmetricallyEquivalent`, `IsIsomorphic`). Providing both levels faithfully captures Definition 3.2 while keeping scalar factors $a \in \mathbb{k}^\times$ (Theorem 3.8(2)) and sign summands $-\Theta_2$ (even-$d$ real corollary, matching Belitskii–Sergeichuk `[bs]`) non-vacuous and directly applicable to polynomial forms (Theorem 1.4).

## Module Architecture & Source Correspondence

Exported via [`Papers/arxiv_2110_07915.lean`](Papers/arxiv_2110_07915/):

1. [`Papers/arxiv_2110_07915/LocalAlgebraUnits.lean`](Papers/arxiv_2110_07915/LocalAlgebraUnits.lean) — Lemma 3.6 (`unitsPowerClassQuotientEquivResidueField`, `unitsPowerClassQuotientEquiv`, `unitsPowerClassQuotientEquivBaseField`, `exists_eq_units_map_mul_pow`), algebraic core of Proposition 3.7 (`iff_forall_isLocalRing_tensorProduct`, `forall_isLocalRing_tensorProduct_iff`), and real local algebra unit power-root lemmas (`exists_pow_eq_of_odd_real`, `exists_pow_eq_or_neg_of_even_real`).
2. [`Papers/arxiv_2110_07915/Center.lean`](Papers/arxiv_2110_07915/Center.lean) — Definition 1.1, Eq. (2.1), Definition 3.1(1)–(2), Definition 3.3, Theorem 1.2(1), and Theorem 3.4(1).
3. [`Papers/arxiv_2110_07915/DirectSumDecomposition.lean`](Papers/arxiv_2110_07915/DirectSumDecomposition.lean) — Section 2 direct-sum definitions, Definition 3.1(3), Definition 3.2(3), radical splitting (`exists_isCompl_jointRadical_splitting`), joint nondegeneracy of direct sums, and summand center algebra isomorphisms (`IsOrthogonalSplitting.centerAlgEquivPi`).
4. [`Papers/arxiv_2110_07915/KrullSchmidtDecomposition.lean`](Papers/arxiv_2110_07915/KrullSchmidtDecomposition.lean) — Theorem 1.2(2)–(3), Remark 2.2(1), and Theorem 3.4(2)–(3): complete orthogonal idempotent bijection, local-center indecomposability, and Krull–Schmidt existence and uniqueness.
5. [`Papers/arxiv_2110_07915/MatrixSliceCenter.lean`](Papers/arxiv_2110_07915/MatrixSliceCenter.lean) — Eq. (2.2) (`sliceMatrix`, `centerAlgEquivFormMatrixCenter`, `centerAlgEquivMapMatrixCenter`, `basisCenterAlgEquivFormMatrixCenter`), Example 2.3 (`exampleDimTwoForm`, `exampleHigherDimForm`), and compiling disproof for Formalization note 1a (`not_exists_exampleHigherDimParams_zmod5`).
6. [`Papers/arxiv_2110_07915/ZariskiCentral.lean`](Papers/arxiv_2110_07915/ZariskiCentral.lean) — Unconditional central form (`universalCentralForm`), Theorem 1.3, Theorem 3.4(4), and compiling disproofs for Formalization notes 1b–1d.
7. [`Papers/arxiv_2110_07915/AbsoluteIndecomposable.lean`](Papers/arxiv_2110_07915/AbsoluteIndecomposable.lean) — Scalar extension of centers (`centerBaseChangeAlgEquiv`), `IsAbsolutelyIndecomposable`, Proposition 3.7, `IsCentral.isAbsolutelyIndecomposable`, `isAbsolutelyIndecomposable_iff_isIndecomposable_of_isAlgClosed`, and real sharpness witnesses separating `IsCentral`, `IsAbsolutelyIndecomposable`, and `IsIndecomposable`.
8. [`Papers/arxiv_2110_07915/SymmetricEquivalence.lean`](Papers/arxiv_2110_07915/SymmetricEquivalence.lean) — Definition 3.2(1)–(2), Proposition 3.5 (`slotRatioCenterUnit`, `centerEquivOfSymmetricallyEquivalent`), radical preservation, amended Theorem 3.8(1), and compiling disproof for Note 2 (`not_card_eq_of_zero_indecomposable_summands`).
9. [`Papers/arxiv_2110_07915/AssociatedSymmetricForm.lean`](Papers/arxiv_2110_07915/AssociatedSymmetricForm.lean) — Iterated partial derivatives (`iteratedPDerivLinearMap`), iterated Euler identity, associated symmetric $d$-linear form (`associatedSymmetricForm`), Eq. (3.2) (`eval_pderiv_eq_mul_associatedSymmetricForm`), and directional derivative contraction (`curryLeft_associatedSymmetricForm`).
10. [`Papers/arxiv_2110_07915/PolynomialCenter.lean`](Papers/arxiv_2110_07915/PolynomialCenter.lean) — Hessian center `Z(f)` and $Z(V,\Theta) \cong Z(f)$ (`centerAlgEquivHessianCenter`), `[hlyz2, Lemma 3.10]` under standard Lean axioms (`mem_hessianCenterSubmodule_of_pderiv_eq`), Eq. (3.3) (`exists_gl_matrix_pderiv_of_jacobianIdeal_eq`), degenerate variable elimination (`eq_rename_and_jacobianIdeal_aeval_sumElim_eq`), and binary cubic Fermat benchmark witness.
11. [`Papers/arxiv_2110_07915/DonagiTorelli.lean`](Papers/arxiv_2110_07915/DonagiTorelli.lean) — Theorem 3.8(2)–(3), Corollary 3.9(1)–(3) over $\mathbb{C}$ and $\mathbb{R}$, Theorem 1.4 (Donagi's Torelli theorem: `exists_units_matrix_linearSubst_of_jacobianIdeal_eq`), and joint intended-domain non-vacuity and sharpness witnesses (`donagiTorelli_cubic_complex_witness`, `not_exists_linearSubst_of_jacobianIdeal_eq_rat`, `exists_even_real_isFormSymmetricallyEquivalent_and_not_isCongruent`).
