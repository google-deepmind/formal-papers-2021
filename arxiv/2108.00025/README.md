# $*$-Lie-Type Maps on $C^*$-Algebras (`arXiv:2108.00025v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Title**: *$*$-Lie-type maps on $C^*$-algebras*
- **Authors**: Ruth Nascimento Ferreira, Bruno Leonardo Macedo Ferreira, Henrique Guzzo Junior, and Bruno Tadeu Costa
- **e-Print**: `arXiv:2108.00025v1` (`math.OA`)
- **Publication**: *Communications in Algebra*, 50(11), 2022, DOI: `10.1080/00927872.2022.2082459`

## Formalization Notes

Source: Ruth Nascimento Ferreira, Bruno Leonardo Macedo Ferreira, Henrique Guzzo Junior, and
Bruno Tadeu Costa, *$*$-Lie-type maps on $C^*$-algebras*, `arXiv:2108.00025v1`
(`main.tex`).

Every definition, claim, lemma, theorem, and corollary statement across Sections 1–3 of
`arXiv:2108.00025v1` holds as stated for all integers $n \ge 2$. One intermediate polynomial
identity displayed inside the unnumbered remark following Theorem 2.2 requires a minor adjustment
for $n \ge 3$:

### 1. Intermediate Real-Part Polynomial Identity in Section 2 Remark (`main.tex`, lines 428–432, `arXiv:2108.00025v1`)

#### Source statement

In the unnumbered `\begin{remark} ... \end{remark}` following the statement of Theorem 2.2
(`main.tex`, lines 425–433, `arXiv:2108.00025v1`), denoting by $\mathcal{R}(A) = \frac{1}{2}(A + A^*)$
the real part of $A \in \mathfrak{A}$, the first display writes:

$$
\varphi(2^{n-1}\mathcal{R}(A)) = \varphi(2^{n-2}(A + A^*))
  = \varphi(p_{n_*}(iA, -iI_{\mathfrak{A}}, I_{\mathfrak{A}}, \dots, I_{\mathfrak{A}}))
  = p_{n_*}(i\varphi(A), -i\varphi(I_{\mathfrak{A}}), I_{\mathfrak{A}'}, \dots, I_{\mathfrak{A}'})
  = 2^{n-2}(\varphi(A) + \varphi(A)^*)
  = 2^{n-1}\mathcal{R}(\varphi(A)).
$$

#### Note

At $n = 2$, $p_{2_*}(iA, -iI_{\mathfrak{A}}) = (iA)(-iI_{\mathfrak{A}}) - (-iI_{\mathfrak{A}})(iA)^*
= A + A^*$, which is self-adjoint. Consequently, for every integer $n \ge 3$, applying the next
$*$-Lie bracket against $I_{\mathfrak{A}}$ yields

$$
p_{3_*}(iA, -iI_{\mathfrak{A}}, I_{\mathfrak{A}})
  = [A + A^*, I_{\mathfrak{A}}]_* = (A + A^*) - (A + A^*)^* = 0,
$$

and therefore $p_{n_*}(iA, -iI_{\mathfrak{A}}, I_{\mathfrak{A}}, \dots, I_{\mathfrak{A}}) = 0$
identically for all $n \ge 3$. Since $\varphi(0) = 0$, the middle terms vanish for $n \ge 3$,
whereas $\varphi(2^{n-2}(A + A^*)) = 2^{n-1} I_{\mathfrak{A}'} \ne 0$ at $A = I_{\mathfrak{A}}$ in
any nontrivial unital $C^*$-algebra.

Note that this remark is not invoked in any subsequent proof in the paper: under the hypotheses of
Theorem 2.2, $\varphi$ is already $*$-additive by Theorem 2.1 and preserves complex scalar
multiplication, so the outer conclusion $\varphi(2^{n-1}\mathcal{R}(A)) = 2^{n-1}\mathcal{R}(\varphi(A))$
(and $\varphi(\mathcal{R}(A)) = \mathcal{R}(\varphi(A))$) holds unconditionally for all $n \ge 2$.
Moreover, replacing $-iI_{\mathfrak{A}}$ by $I_{\mathfrak{A}} \in \{P_1, P_2, I_{\mathfrak{A}}\}$ in
the second slot gives $p_{n_*}(iA, I_{\mathfrak{A}}, \dots, I_{\mathfrak{A}}) = 2^{n-2} i (A + A^*)$
for every $n \ge 2$, so $-i\,\varphi(p_{n_*}(iA, I_{\mathfrak{A}}, \dots, I_{\mathfrak{A}})) =
\varphi(2^{n-2}(A + A^*))$ holds uniformly for all $n \ge 2$.

#### Lean counterexample and amended statement

- **Vanishing for all $n \ge 3$**:
  `CStarAlgebra.starLiePoly_starLieTuple_I_smul_neg_I_one_eq_zero_of_three_le`
  (`Papers/arxiv_2108_00025/Examples.lean`) proves
  `StarRing.starLiePoly n (StarRing.starLieTuple n (Complex.I • a) (-Complex.I • 1) 1) = 0` for
  all $n \ge 3$, while `CStarAlgebra.starLiePoly_starLieTuple_I_smul_neg_I_one_two` confirms the
  identity at $n = 2$.
- **Concrete counterexample satisfying all hypotheses of Theorem 2.2**:
  `CStarAlgebra.cstarMatrix_remark_realPart_discrepancy` (`Papers/arxiv_2108_00025/Examples.lean`)
  instantiates $\mathfrak{A} = \mathfrak{A}' = M_2(\mathbb{C})$ (`CStarMatrix (Fin 2) (Fin 2) ℂ`
  with its operator $C^*$-norm), the nontrivial $*$-projection $P_1 = E_{00}$
  (`CStarAlgebra.cstarMatrixProj0`), $\varphi = \mathrm{id}$, $n = 3$, and $A = I_{M_2(\mathbb{C})}$,
  verifies every standing and local hypothesis of Theorem 2.2 (including $(\spadesuit)$,
  $(\clubsuit)$, $(\bullet)$, and `StarRing.IsMulStarLieMap 3 id`), and proves
  $\varphi(2^{3-2}(1 + 1^*)) \ne \varphi(p_{3_*}(i \cdot 1, -i \cdot 1, 1))$.
- **Amended identity for all $n \ge 2$**:
  `CStarAlgebra.map_realPart_of_starLiePoly` (`Papers/arxiv_2108_00025/StarIsomorphism.lean`) proves
  both $\varphi(\mathcal{R}(A)) = \mathcal{R}(\varphi(A))$,
  $\varphi(2^{n-1}\mathcal{R}(A)) = 2^{n-1}\mathcal{R}(\varphi(A))$, and the uniform polynomial
  representation $\varphi(2^{n-1}\mathcal{R}(A)) = -i\,\varphi(p_{n_*}(iA, I_{\mathfrak{A}}, \dots,
  I_{\mathfrak{A}}))$ for all integers $n \ge 2$.

## Source & Attribution

- **Title**: *$*$-Lie-type maps on $C^*$-algebras*
- **Author(s)**: Ruth Nascimento Ferreira, Bruno Leonardo Macedo Ferreira, Henrique Guzzo Junior, Bruno Tadeu Costa
- **Copyright**: Copyright © 2021 Ruth Nascimento Ferreira, Bruno Leonardo Macedo Ferreira, Henrique Guzzo Junior, Bruno Tadeu Costa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.00025 (`arXiv:2108.00025`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory provides a complete, `sorry`-free formalization of all definitions, claims, lemmas,
theorems, remarks, and corollaries across Sections 1–3 of `arXiv:2108.00025v1` in Lean with
standard axioms (`propext`, `Classical.choice`, and `Quot.sound`). No external megatheorems, custom
axioms, or unproven conjectures are assumed; the operator-algebraic prerequisites invoked in
Section 3 (primality of nontrivial factor von Neumann algebras and Miers's full-central-support
projection theorem for von Neumann algebras without central summands of type $\mathrm{I}_1$) are
proved from scratch under standard Lean axioms on Mathlib's `CStarAlgebra` and
`VonNeumannAlgebra H` carriers.

## Mathematical Summary

For elements $x, y$ of a $*$-ring $\mathfrak{R}$, the $*$-Jordan and $*$-Lie products are
$x \bullet y = x y + y x^*$ and $[x, y]_* = x y - y x^*$, and the iterated $*$-Lie polynomials are
defined inductively by $p_{1_*}(x_1) = x_1$ and
$p_{n_*}(x_1, \dots, x_n) = [p_{(n-1)_*}(x_1, \dots, x_{n-1}), x_n]_*$ for integers $n \ge 2$. A
(not necessarily additive) map $\varphi \colon \mathfrak{R} \to \mathfrak{R}'$ is a *multiplicative
$*$-Lie $n$-map* if $\varphi(p_{n_*}(x_1, \dots, x_n)) = p_{n_*}(\varphi(x_1), \dots, \varphi(x_n))$.

Given unital $C^*$-algebras $\mathfrak{A}, \mathfrak{A}'$ and complementary nontrivial
$*$-projections $P_1, P_2 = I_{\mathfrak{A}} - P_1 \in \mathfrak{A}$ satisfying the Peirce
faithfulness condition $(\spadesuit)\; P_j \mathfrak{A} X = \{0\} \implies X = 0$:

1. **Theorem 2.1** (`CStarAlgebra.isStarAdditive_of_starLiePoly`): Every bijective unital map
   $\varphi \colon \mathfrak{A} \to \mathfrak{A}'$ preserving $p_{n_*}(A, B, \Xi, \dots, \Xi)$ for
   all $A, B \in \mathfrak{A}$ and $\Xi \in \{P_1, P_2, I_{\mathfrak{A}}\}$ ($n \ge 2$) is
   $*$-additive ($\varphi(A + B) = \varphi(A) + \varphi(B)$ and $\varphi(A^*) = \varphi(A)^*$).
2. **Theorem 2.2** (`CStarAlgebra.isStarAlgIso_of_starLiePoly`): If in addition $\varphi$ preserves
   complex scalar multiplication and satisfies $(\clubsuit)\; \varphi(P_j) \mathfrak{A}' Y = \{0\}
   \implies Y = 0$, then $\varphi$ is a complex $*$-algebra isomorphism (`StarRing.IsStarAlgIso ℂ φ`,
   bundled as `CStarAlgebra.starAlgEquivOfStarLiePoly : A ≃⋆ₐ[ℂ] A'`). Moreover, in any unital
   $C^*$-algebra $\mathfrak{A}'$, condition $(\clubsuit)$ follows automatically from $(\spadesuit)$
   and the remaining hypotheses (`CStarAlgebra.peirceProj_image_mul_eq_zero_imp_of_starLiePoly`).
3. **Corollaries 3.1–3.4**: Necessary and sufficient characterizations of complex-homogeneous
   bijective unital multiplicative $*$-Lie $n$-maps ($n \ge 2$) as $*$-isomorphisms on general unital
   $C^*$-algebras under $(\spadesuit)$ and $(\clubsuit)$, on prime unital $C^*$-algebras containing a
   nontrivial $*$-projection, on concrete von Neumann algebras without central summands of type
   $\mathrm{I}_1$, and on factor von Neumann algebras.

## Section-to-Module Mapping

| Paper Section (`arXiv:2108.00025v1`) | Module | Contents |
|:--- |:--- |:--- |
| Section 1 & Claim 2.1 | `Papers/arxiv_2108_00025/Defs.lean` | `starJordan`, `starLie`, `starLiePoly`, `starLieTuple`, `IsMulStarLieMap`, `IsStarAdditive`, `IsStarAlgIso`, `IsNontrivialStarProjection`, Peirce spaces `peirceSet`, and Claim 2.1 (`star_image_peirceSet_subset`) |
| Section 2, Claims 2.2–2.3, Lemmas 2.1–2.5, Theorem 2.1 | `Papers/arxiv_2108_00025/StarAdditivity.lean` | Additivity across Peirce blocks for all $n \ge 2$ (`map_add_diag_of_mem_peirceSet`, `map_add_offDiag_of_mem_peirceSet`, `map_add_peirce_four`, `map_add_same_offDiag_of_mem_peirceSet`, `map_add_same_diag_of_mem_peirceSet`) and Theorem 2.1 (`isStarAdditive_of_starLiePoly`) |
| Section 2, Remark 2.1, Claim 2.4, Lemmas 2.6–2.9, Theorem 2.2 | `Papers/arxiv_2108_00025/StarIsomorphism.lean` | Real/imaginary part identities, projection preservation (`isStarProjection_map_peirceProj`), Peirce-corner invariance and multiplicativity, automatic $(\clubsuit)$, and Theorem 2.2 (`isStarAlgIso_of_starLiePoly`, `starAlgEquivOfStarLiePoly`) |
| Section 3 prerequisites | `Papers/arxiv_2108_00025/VonNeumannPrelim.lean` | `VonNeumannAlgebra.HasNoTypeI1CentralSummand`, Miers's full-central-support projection separation (`exists_starProjection_mul_eq_zero_imp`), factorial primality (`IsFactor.isPrimeRing`), and non-scalar projection existence (`exists_nontrivial_isStarProjection_of_ne_bot`) |
| Section 3, Corollaries 3.1–3.4 | `Papers/arxiv_2108_00025/Corollaries.lean` | `isMulStarLieMap_iff_isStarAlgIso`, `bijective_unital_isMulStarLieMap_iff_isStarAlgIso_of_isPrimeRing`, `bijective_unital_isMulStarLieMap_iff_isStarAlgIso_of_hasNoTypeI1CentralSummand`, and `bijective_unital_isMulStarLieMap_iff_isStarAlgIso_of_isFactor` |
| Concrete realizations & sharpness | `Papers/arxiv_2108_00025/Examples.lean` | Non-identity coordinate-swap $*$-isomorphism witnesses on $M_2(\mathbb{C})$ and $\mathcal{B}(\mathbb{C}^2)$, matrix transpose sharpness (`not_isMulStarLieMap_cstarMatrixTranspose`), and the Remark 2.1 ($n = 3$) counterexample |
| Umbrella export | `Papers/arxiv_2108_00025.lean` | Public re-export of all modules above |
