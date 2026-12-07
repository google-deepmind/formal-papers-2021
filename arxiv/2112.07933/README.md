# Characteristic Polynomials and Finitely Dimensional Representations of $\mathfrak{sl}(2, \mathbb{C})$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Characteristic polynomials and finitely dimensional representations of $\mathfrak{sl}(2, \mathbb{C})$*
- **Author(s)**: Tianyi Jiang and Shoumin Liu
- **Source**: https://arxiv.org/abs/2112.07933 (`arXiv:2112.07933v1`)
- **Source Paper License**: CC0-1.0 (https://creativecommons.org/publicdomain/zero/1.0/)
- **Copyright**: Dedicated to the public domain under CC0-1.0.
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source work. No endorsement by or affiliation with the original authors or copyright holders is implied.

Lean 4 (`v4.36.0`) formalization of Tianyi Jiang and Shoumin Liu, *Characteristic polynomials and finitely dimensional representations of $\mathfrak{sl}(2, \mathbb{C})$* (`main.tex`).

## Module Architecture

| Module | Source Section | Key Contents |
|:--- |:--- |:--- |
| [CharacteristicPolynomial.lean](Papers/arxiv_2112_07933/CharacteristicPolynomial.lean) | Sec. 3 Def (L462–465), Sec. 4 `d_{n,\phi}` (L546–547) | Four-variable characteristic polynomial `charPolyRep` / `charPoly`, determinant evaluation & base-change API, Cartan multiplicities `cartanMultRep` / `cartanMult`, weight symmetry, finite support, and dimension sum. |
| [Conjugation.lean](Papers/arxiv_2112_07933/Conjugation.lean) | Sec. 2 , , Sec. 3  | Matrix conjugation Lie automorphisms `conjMatrixLieEquiv`, Note 1 disproof & repaired $\det(h') = -1$ theorem `exists_gl_conj_eq_of_det_eq_neg_one`, Lie automorphism conjugation of finite-dim representations, and Cartan spectrum invariance. |
| [HuZhang.lean](Papers/arxiv_2112_07933/HuZhang.lean) | Sec. 1 `\eqref{fpi}`, Sec. 3 , `\eqref{fbsc}`, `\eqref{fm}` | Automorphism invariance of `charPolyRep`, explicit Hu–Zhang conjugated triple `(hzH', hzE1', hzE2')` and `\eqref{fbsc}`, irreducible polynomial formula `\eqref{fpi}` (`charPoly_of_isIrreducible`), Note 2 disproof & repaired Hu–Zhang theorem (`Finset.Icc 0 m`) + `\eqref{fm}`, and non-vacuity benchmark. |
| [Decomposition.lean](Papers/arxiv_2112_07933/Decomposition.lean) | Sec. 4 , , , Cor. L590–592 | Weight-product factorization `charPoly_eq_finprod` (`\eqref{fv}`) and `charPoly_eq_prod_Icc` (`\eqref{fN}`), deterministic multiplicity recovery `polyCartanMult`, monotonicity $d_{n+2} \le d_n$, isomorphism classification `nonempty_lieModuleEquiv_iff_charPoly_eq`, image characterization `mem_range_charPoly_iff`, and $6$-dim reducible benchmark. |
| [Monoid.lean](Papers/arxiv_2112_07933/Monoid.lean) | Sec. 5 , , ,  | Quadratic extension ring `SqrtQuadExt` ($\mathbb{C}[\sqrt{z_1^2 + z_2 z_3}, z_0, z_1, z_2, z_3]$), polynomial set `charPolySet`, resolution product `resProd` and eigenbasis factorization, tensor-product identity `resProd_charPoly`, `CommMonoid charPolySet` with unit $z_0$, Clebsch–Gordan product corollary `resProd_sl2IrredPoly_of_le`, and benchmark on `Sl2Std ℂ 2 ⊗ Sl2Std ℂ 1`. |
| [Adjoint.lean](Papers/arxiv_2112_07933/Adjoint.lean) | Sec. 6 , , , Rem. L695–696 | Root embeddings `sl2EmbedSingle` / `adSl2Embed` / `adSl2Embed₀` into $\mathfrak{sl}(n, \mathbb{C})$, exact Cartan multiplicities `cartanMultRep_ad_comp_adSl2Embed₀`, Note 3 disproof & repaired  (`z₀^(n² - 4n + 5)`), Weyl (`TauCeti.weylAut`) & Lie automorphism invariance, `permMatrixGL` conjugation corollary , and `n = 2, 3` benchmarks. |
| [../arxiv-2112.07933.lean](Papers/arxiv_2112_07933/) | Full paper | Umbrella module publicly exporting all six sub-modules (`'Papers.arxiv_2112_07933'`). |

## Formalization Notes

Formalization target: Tianyi Jiang and Shoumin Liu, *Characteristic polynomials and finitely dimensional representations of $\mathfrak{sl}(2, \mathbb{C})$* (`main.tex`).

Three statements in the source manuscript do not hold as stated as literally printed; each has a compiling Lean disproof and a sharp amended theorem. Two additional minor typos inside proofs/displays are documented below.

---

### Note 1 — Determinant Target in Theorem 

1. **Source location**: `main.tex`, Section 2, Theorem  (line 436) and its proof (line 442).
2. **Counterexample & explanation**: The source prints
   `Suppose that we have a matrix h' \in \mathfrak{sl}(2, \C) with \det(h) = -1`
   (writing $\det(h) = -1$ for the fixed standard Cartan matrix $h = E_{00} - E_{11}$ rather than $\det(h') = -1$). Because $\det(h) = -1$ holds unconditionally, any trace-zero matrix $h'$ satisfies the literal hypothesis; taking $h' = 0 \in \mathfrak{sl}(2, \mathbb{C})$ gives a matrix not conjugate under $GL(2, \mathbb{C})$ to $h \ne 0$.
3. **Lean 4 counterexample and formalization**:
   - `LieAlgebra.Sl2Charpoly.erratum_hinsl2_printed_false` ([Conjugation.lean](Papers/arxiv_2112_07933/Conjugation.lean)).
4. **Sharp amended theorem**:
   - `LieAlgebra.Sl2Charpoly.exists_gl_conj_eq_of_det_eq_neg_one`,
   - `LieAlgebra.Sl2Charpoly.isSl2Triple_conj_of_det_eq_neg_one`, and
   - `LieAlgebra.Sl2Charpoly.exists_isSl2Triple_conj_of_det_eq_neg_one` ([Conjugation.lean](Papers/arxiv_2112_07933/Conjugation.lean)),
   which impose the intended hypothesis `(hdet : h'.val.det = -1)`.

---

### Note 2 — Off-by-One Lower Index in Hu–Zhang Conjecture

1. **Source location**: `main.tex`, Section 3, displayed conjecture formula on line 467.
2. **Counterexample & explanation**: The displayed statement writes
   $$f_m(z_0, z_1) = \prod_{i=1}^{m} \left(z_0 - (m - 2i)\sqrt{z_1^2 + 1}\right),$$
   starting the product at $i = 1$ instead of $i = 0$ (contrast line 522 in the proof, which starts at $i = 0$). Omitting $i = 0$ drops the factor $(z_0 - m\sqrt{z_1^2 + 1})$: at $m = 0, z_0 = 0, z_1 = 0$, the LHS is $f_0(0, 0) = 0$ while the empty product is $1$; at $m = 1, z_0 = 0, z_1 = 0$, the LHS is $f_1(0, 0) = -1$ while the single $i = 1$ factor gives $1$.
3. **Lean 4 counterexample and formalization**:
   - `LieAlgebra.Sl2Charpoly.erratum_huZhang_printed_false_zero`,
   - `LieAlgebra.Sl2Charpoly.erratum_huZhang_printed_false_one`, and
   - `LieAlgebra.Sl2Charpoly.erratum_huZhang_printed_false` ([HuZhang.lean](Papers/arxiv_2112_07933/HuZhang.lean)).
4. **Sharp amended theorem**:
   - `LieAlgebra.Sl2Charpoly.eval_charPoly_sl2Std_huZhang`,
   - `LieAlgebra.Sl2Charpoly.eval_charPoly_sl2Std_huZhang_sub`,
   - `LieAlgebra.Sl2Charpoly.eval_charPoly_sl2Std_huZhang_cpow`,
   - `LieAlgebra.Sl2Charpoly.eval_charPoly_sl2Std_huZhang_sub_cpow`, and
   - `LieAlgebra.Sl2Charpoly.eval_charPoly_of_isIrreducible_huZhang*` ([HuZhang.lean](Papers/arxiv_2112_07933/HuZhang.lean)),
   which product over `Finset.Icc 0 m`, together with the square-root-free split formula `\eqref{fm}` in `eval_charPoly_sl2Std_huZhang_split` and `eval_charPoly_of_isIrreducible_huZhang_split`.

---

### Note 3 — Missing $n - 1$ Cartan Weight-Zero Vectors in Theorem 

1. **Source location**: `main.tex`, Section 6, Theorem  (line 668) and its proof (line 679).
2. **Counterexample & explanation**: The source prints
   $$f_{\mathrm{ad} \circ \phi}(z_0, z_1, z_2, z_3) = z_0^{n^2 - 5n + 6} \left(z_0^2 - (z_1^2 + z_2 z_3)\right)^{2n - 4} \left(z_0^2 - 4(z_1^2 + z_2 z_3)\right).$$
   In the proof (lines 674–679), the authors note `[h_1, h_i] = 0` for $1 \le i \le n - 1$, yet count only the $(n - 2)(n - 3) = n^2 - 5n + 6$ off-diagonal weight-$0$ vectors $e_{ij}$ ($3 \le i \ne j \le n$) and omit all $n - 1$ Cartan basis elements $h_1, \dots, h_{n-1}$. The true multiplicity of weight $0$ for $\mathrm{ad}(h_1)$ on $\mathfrak{sl}(n, \mathbb{C})$ is
   $$(n - 1) + (n^2 - 5n + 6) = n^2 - 4n + 5.$$
   Consequently, the printed formula has total degree $(n^2 - 5n + 6) + 2(2n - 4) + 2 = n^2 - n$ rather than $\dim \mathfrak{sl}(n, \mathbb{C}) = n^2 - 1$ for every $n \ge 2$. In particular, at $(z_0, z_1, z_2, z_3) = (2, 0, 0, 0)$:
   - at $n = 2$, true value is $2^3 = 8$ vs. printed $2^2 = 4$;
   - at $n = 3$, true value is $2^8 = 256$ vs. printed $2^6 = 64$.
3. **Lean 4 counterexample and formalization**:
   - `LieAlgebra.Sl2Charpoly.erratum_adSl2_printed_false_two`,
   - `LieAlgebra.Sl2Charpoly.erratum_adSl2_printed_false_three`, and
   - `LieAlgebra.Sl2Charpoly.erratum_adSl2_printed_false` ([Adjoint.lean](Papers/arxiv_2112_07933/Adjoint.lean)).
4. **Sharp amended theorem**:
   - `LieAlgebra.Sl2Charpoly.cartanMultRep_ad_comp_adSl2Embed₀`,
   - `LieAlgebra.Sl2Charpoly.charPolyRep_ad_comp_adSl2Embed₀`, and
   - `LieAlgebra.Sl2Charpoly.eval_charPolyRep_ad_comp_adSl2Embed₀` ([Adjoint.lean](Papers/arxiv_2112_07933/Adjoint.lean)),
   using `adSl2CharPolyRepaired n`, whose `ℕ`-exponent `n ^ 2 + 5 - 4 * n` equals $n^2 - 4n + 5 \ge 1$ without truncation for all $n \ge 2$, and whose Corollary  (`charPolyRep_ad_comp_adSl2Embed`, `eval_charPolyRep_ad_comp_adSl2Embed`, `eval_charPolyRep_ad_comp_adSl2Embed_eq`) likewise uses the corrected exponent.

---

### Minor Typographical Notes Inside Proofs / Displays

- **Section 4, Proof of Theorem , Eq. `\eqref{fN}`** (`main.tex`, lines 578–580): prints $(z_1 + z_2 z_3)$ instead of $(z_1^2 + z_2 z_3)$ (compare Eq. `\eqref{fv}` on line 553 and Corollary on line 591), and writes $d_N \ge 1$ which implicitly excludes the zero-dimensional representation ($N = 0, d_0 = 0$). All formalized theorems in [Decomposition.lean](Papers/arxiv_2112_07933/Decomposition.lean) (`charPoly_eq_prod_Icc`, `nonempty_lieModuleEquiv_iff_charPoly_eq`, `mem_range_charPoly_iff`) use `X 1 ^ 2 + X 2 * X 3` and cover zero-dimensional representations without side conditions.
- **Section 6, Corollary  and its proof** (`main.tex`, lines 687 and 691): prints double equality `==` on line 687 and `\alpha_i = \epsilon_{i+1} - \epsilon_{i+1}` (for $\epsilon_i - \epsilon_{i+1}$) on line 691; the mathematical claim holds and is proved via permutation-matrix conjugation `permMatrixGL` and general Lie automorphism invariance in [Adjoint.lean](Papers/arxiv_2112_07933/Adjoint.lean).

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system PaperLib Papers
lake exe axioms --module 'Papers.arxiv_2112_07933'
```
