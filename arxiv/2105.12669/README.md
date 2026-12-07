# Automorphism Groups and Classification of Gradings of Finite-Dimensional Associative Algebras

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of G. Militaru, *The automorphisms group and the classification of gradings of finite dimensional associative algebras* (`arXiv:2105.12669v1`, *Results in Mathematics* 77, 13 (2022)).

## Source & Attribution

- **Title**: *The automorphisms group and the classification of gradings of finite dimensional associative algebras*
- **Author(s)**: G. Militaru
- **Copyright**: Copyright © 2021 G. Militaru (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.12669 (`arXiv:2105.12669v1`); DOI: https://doi.org/10.1007/s00025-021-01509-z; Results Math 77, 13 (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized source**: `main.tex` (`arXiv:2105.12669v1`, submitted `2021-05-26`, published in *Results Math* 77, 13 (2022)). Formalization covers strictly the compiled body preceding `\end{document}` (lines 1–931); uncompiled trailing notes after `\end{document}` (lines 932–1012) and the two open questions at the end of Section 1 (lines 514–522) are excluded.

## Formalization Notes

Three minor presentation discrepancies occur in Section 2, Example `\exlabel{a(A)2}` (`main.tex` lines 790–819, `arXiv:2105.12669v1`) for the upper-triangular $2 \times 2$ matrix algebra $A = T_2(k) \subseteq M_2(k)$ over an arbitrary field $k$; each is witnessed by compiling counterexamples under standard Lean axioms and resolved via a complete 15-relation presentation in [`ExampleUpperTriangular.lean`](Papers/arxiv_2105_12669/ExampleUpperTriangular.lean):

1. **Basis element $e_{21}$ vs. $e_{12}$ (`main.tex:796`, `arXiv:2105.12669v1`)**: The source text lists the basis $\{e_1 := I_2,\, e_2 := e_{21},\, e_3 := e_{22}\}$ of $T_2(k)$. However, $e_{21}$ has a nonzero $(2, 1)$-entry and does not lie in $T_2(k)$ (`Papers.arxiv_2105_12669.CoendAlg.e21_notMem_upperTriangular2`), whereas the structure constants on `main.tex:814` ($\tau_{1,j}^j = \tau_{j,1}^j = \tau_{2,3}^2 = \tau_{3,3}^3 = 1$) correspond to $e_2 := e_{12}$ (since $e_{12} e_{22} = e_{12}$ and $e_{22} e_{12} = 0$, while $e_{21} e_{22} = 0$ and $e_{22} e_{21} = e_{21}$). The formalization uses the ordered basis `{I₂, e₁₂, e₂₂}` (`Papers.arxiv_2105_12669.CoendAlg.upperTriangularBasis`, with structure constants verified in `Papers.arxiv_2105_12669.CoendAlg.upperTriangularBasis_repr_mul`).
2. **Misprinted $(2, 2, 3)$ relation (`main.tex:803–804`, `arXiv:2105.12669v1`)**: Lines 803–804 print $x_{12} x_{23} + x_{23} x_{13} + x_{22} x_{33} = x_{22}$, whereas substituting the structure constants $\tau_{1,j}^j = \tau_{j,1}^j = \tau_{2,3}^2 = \tau_{3,3}^3 = 1$ into `\eqlabel{relatii2}` for $(a, i, j) = (2, 2, 3)$ gives $x_{12} x_{23} + x_{22} x_{13} + x_{22} x_{33} = x_{22}$ (middle term $x_{22} x_{13}$ rather than $x_{23} x_{13}$). Over every field $k$, `Papers.arxiv_2105_12669.CoendAlg.paper_rel223_fails_in_coendAlg` refutes the printed relation in `CoendAlg k (UpperTriangular2 k) (UpperTriangular2 k)` via the character induced under `homFieldEquiv` by `flipIdemEndo k`.
3. **Omission of the $(3, 3, 2)$ and $(3, 3, 3)$ relations (`main.tex:800–809`, `main.tex:816–818`, `arXiv:2105.12669v1`)**: The source lists 13 relations (omitting $(3, 3, 2)$ and $(3, 3, 3)$) and states that only those 13 remain out of the 27 relations `\eqlabel{relatii2}`. For $a = 3$ and $(i, j) \in \{(3, 2), (3, 3)\}$, two further non-redundant relations arise: $x_{13} x_{32} + x_{33}(x_{12} + x_{32}) = 0$ and $x_{13} x_{33} + x_{33}(x_{13} + x_{33}) = x_{33}$. Over every field $k$, `Papers.arxiv_2105_12669.CoendAlg.paper_omitted_333_independent` and `Papers.arxiv_2105_12669.CoendAlg.paper_omitted_332_independent` prove that both relations hold in `CoendAlg k (UpperTriangular2 k) (UpperTriangular2 k)` while failing in both the exact 13-relation quotient (`RingQuot (PaperUpperTriangularRel k)`) and its $(2,2,3)$-corrected 13-relation variant (`RingQuot (PaperUpperTriangularFixedRel k)`). The complete 15-relation presentation is formalized in `Papers.arxiv_2105_12669.CoendAlg.UpperTriangularCoendRel` / `UpperTriangularCoendRep` and proved isomorphic to `CoendAlg k (UpperTriangular2 k) (UpperTriangular2 k)` by `Papers.arxiv_2105_12669.CoendAlg.UpperTriangularCoendRep.equivCoendAlg`.

## Main Results Formalized

1. **Tambara's left-adjoint functor $a(A, -)$ (`\thlabel{adjunctie}`, `\colabel{morlbz}`, `\delabel{alguniv}`, `\colabel{initialobj}`)**:
   - Construction of `Algebra.CoendAlg k A B` (recalled as `Papers.arxiv_2105_12669.CoendAlg k A B`) for any finite-dimensional $k$-algebra $A$ and arbitrary $k$-algebra $B$, together with the universal homomorphism `Papers.arxiv_2105_12669.CoendAlg.unit` ($\eta_B : B \to_k A \otimes_k a(A, B)$), the natural bijection `Papers.arxiv_2105_12669.CoendAlg.adjEquiv`, the categorical adjunction `Papers.arxiv_2105_12669.CoendAlg.adjunction : functor k A ⊣ tensorLeft (AlgCat.of k A)`, and the scalar specialization `Papers.arxiv_2105_12669.CoendAlg.homFieldEquiv : (CoendAlg k A B →ₐ[k] k) ≃ (B →ₐ[k] A)`.
   - Basis-dependent structure-constant presentation `Papers.arxiv_2105_12669.CoendBasisAlg` / `Papers.arxiv_2105_12669.SelfBasisAlg` and canonical isomorphism `Papers.arxiv_2105_12669.CoendBasisAlg.equivCoendAlg` onto `CoendAlg k A B`.
2. **Universal coacting bialgebra $a(A)$ (`\prlabel{bialgebra}`, `\thlabel{univbialg}`)**:
   - Canonical `Bialgebra k (Algebra.CoendAlg k A A)` instance with $\Delta(x_{ij}) = \sum_s x_{is} \otimes x_{sj}$ and $\varepsilon(x_{ij}) = \delta_{ij}$, canonical right `CoendAlg k A A`-comodule algebra structure on $A$, uniqueness of the coalgebra and bialgebra structures making $(A, \eta_A)$ a right comodule (`Papers.arxiv_2105_12669.CoendAlg.eq_instCoalgebra_of_comodule`, `eq_instBialgebra_of_comodule`), and initial-object universal property `liftBialg`, `equivBialgHomOfComoduleAlgebra`, `existsUnique_bialgHom_of_comodule`.
3. **Automorphism group and classification of $G$-gradings (`\thlabel{automorf}`, `\prlabel{graduari}`, `\delabel{conjug}`, `\thlabel{nouaclas}`)**:
   - Convolution monoid isomorphisms `Papers.arxiv_2105_12669.CoendAlg.convAlgHomEquivEndAlg` and `finiteDualGroupLikeEquivEndAlg : GroupLike k (FiniteDual k (CoendAlg k A A)) ≃* (A →ₐ[k] A)`, restricting to the group isomorphism `finiteDualGroupLikeUnitsEquivAut : (GroupLike k (FiniteDual k (CoendAlg k A A)))ˣ ≃* (A ≃ₐ[k] A)` and the matrix invertibility criterion `isUnit_withConv_algHom_iff_isUnit_matrix`.
   - Bijection `Papers.arxiv_2105_12669.CoendAlg.bialgHomEquivGroupGrading : (CoendAlg k A A →ₐc[k] MonoidAlgebra k G) ≃ Algebra.GroupGrading k G A` characterizing homogeneous components via `((Id_A ⊗ θ) ∘ η_A)(x) = x ⊗ [g]` and mapping the counit-induced trivial bialgebra map to the trivial grading.
   - Conjugation equivalence `Papers.arxiv_2105_12669.CoendAlg.AreConjugate` / `conjugateSetoid` by invertible group-like elements of $a(A)^{\circ}$ in the convolution algebra `WithConv (CoendAlg k A A →ₗ[k] MonoidAlgebra k G)`, equivalence `isomorphic_grading_iff_areConjugate`, and quotient classification bijection `conjugateBialgHomEquivGradingClasses`.
4. **Explicit examples and concrete witnesses (`\exlabel{a(A)1}`, `\exlabel{a(A)2}`)**:
   - $k[X]/(X^2)$ (`DualNumber k`): bialgebra isomorphism `Papers.arxiv_2105_12669.CoendAlg.DualNumberCoendAlg k ≃ₐc[k] CoendAlg k (DualNumber k) (DualNumber k)`, computation of `(DualNumber k ≃ₐ[k] DualNumber k) ≃* kˣ` and `((Polynomial k ⧸ Ideal.span {X^2}) ≃ₐ[k] _) ≃* kˣ`, noncommutativity witness `xGen_mul_yGen_ne` over $\mathbb{Q}$, and non-conjugacy witness `dualNumberGradings_not_conjugate`.
   - Upper-triangular $2 \times 2$ matrices `UpperTriangular2 k`: ordered basis `{I₂, e₁₂, e₂₂}`, repaired 15-relation presentation `Papers.arxiv_2105_12669.CoendAlg.UpperTriangularCoendRep k ≃ₐ[k] CoendAlg k (UpperTriangular2 k) (UpperTriangular2 k)`, compiling counterexamples over every field `k`, and concrete rational automorphism and non-trivial $\mathbb{Z}/2\mathbb{Z}$-grading witnesses `upperTriangularShear_witness`, `upperTriangularParityGrading_witness` (alongside the nonabelian $\mathbb{Q}[S_3]$ witness `permThreeSelfGrading_witness`).

## Section-to-Module Map

| Source section / item | Lean module | Key declarations (`Papers.arxiv_2105_12669.*`) |
| :--- | :--- | :--- |
| Section 1 (`\thlabel{adjunctie}`, `\colabel{morlbz}`, `\colabel{initialobj}`) | [`CoendAlgebra.lean`](Papers/arxiv_2105_12669/CoendAlgebra.lean) | `CoendRel`, `CoendAlg`, `CoendAlg.unit`, `CoendAlg.adjEquiv`, `CoendAlg.adjunction`, `CoendAlg.homFieldEquiv` |
| Section 1 (`\eqlabel{relatii}`, `\eqlabel{relatii2}`, basis existence) | [`BasisPresentation.lean`](Papers/arxiv_2105_12669/BasisPresentation.lean) | `CoendBasisAlg`, `CoendBasisAlg.equivCoendAlg`, `SelfBasisAlg`, `CoendAlg.exists_basis_one` |
| Section 1 (`\prlabel{bialgebra}`, `\thlabel{univbialg}`) | [`UniversalBialgebra.lean`](Papers/arxiv_2105_12669/UniversalBialgebra.lean) | `CoendAlg.comulAlgHom`, `CoendAlg.counitAlgHom`, `CoendAlg.eq_instCoalgebra_of_comodule`, `CoendAlg.liftBialg`, `CoendAlg.existsUnique_bialgHom_of_comodule` |
| Section 2 (`\thlabel{automorf}`, `\prlabel{graduari}`, `\delabel{conjug}`, `\thlabel{nouaclas}`) | [`AutomorphismsAndGradings.lean`](Papers/arxiv_2105_12669/AutomorphismsAndGradings.lean) | `CoendAlg.finiteDualGroupLikeUnitsEquivAut`, `CoendAlg.bialgHomEquivGroupGrading`, `CoendAlg.AreConjugate`, `CoendAlg.conjugateBialgHomEquivGradingClasses`, `CoendAlg.permThreeSelfGrading_witness` |
| Section 2, Example `\exlabel{a(A)1}` | [`ExampleDualNumber.lean`](Papers/arxiv_2105_12669/ExampleDualNumber.lean) | `CoendAlg.DualNumberCoendAlg`, `CoendAlg.DualNumberCoendAlg.equivCoendAlg`, `CoendAlg.DualNumberCoendAlg.dualNumberAutEquivUnits`, `CoendAlg.DualNumberCoendAlg.polyQuotXSqAutEquivUnits` |
| Section 2, Example `\exlabel{a(A)2}` | [`ExampleUpperTriangular.lean`](Papers/arxiv_2105_12669/ExampleUpperTriangular.lean) | `CoendAlg.UpperTriangular2`, `CoendAlg.UpperTriangularCoendRep.equivCoendAlg`, `CoendAlg.e21_notMem_upperTriangular2`, `CoendAlg.paper_rel223_fails_in_coendAlg`, `CoendAlg.paper_omitted_333_independent`, `CoendAlg.paper_omitted_332_independent` |
| Reusable coendomorphism / coalgebra / grading infrastructure | `PaperLib.Algebra.*` | `Coendomorphism.{Basic,Adjunction,BasisPresentation,UniversalBialgebra}`, `FiniteDual`, `GroupGrading`, `ComoduleAlgebra`, `DualNumber` |
| Root umbrella export | [`../arxiv-2105.12669.lean`](Papers/arxiv_2105_12669/) | Exports all six modules above |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2105_12669'
```
