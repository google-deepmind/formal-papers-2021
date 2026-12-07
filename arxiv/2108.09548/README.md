# Implication in finite posets with pseudocomplemented sections

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ivan Chajda and Helmut Länger, *Implication in finite posets with pseudocomplemented sections* (`arXiv:2108.09548v1`). All Lean declarations live in namespace `Papers.arxiv_2108_09548`.

## Formalization Notes

Source checked: `main.tex` (`arXiv:2108.09548v1`, Ivan Chajda and Helmut Länger, *Implication in finite posets with pseudocomplemented sections*).

Every discrepancy documented below is accompanied by a compiling counterexample on genuine poset/lattice carriers in `Papers/arxiv_2108_09548/Errata.lean` and a sharp amended formulation where applicable.

### 1. Figure 1 `a → 0` Table Entry (Section 1, `main.tex` line 118)

- **Source statement**: For the 5-element pentagon lattice $N_5 = \{0, a, b, c, 1\}$ ($0 < a < c < 1$, $0 < b < 1$) depicted in Figure 1, equation `(1)` defines $x \rightarrow y := (x \vee y)^y$. The printed $\rightarrow$ table on line 118 gives $a \rightarrow 0 = c$.
- **Note**: Since $a \vee 0 = a$, the formula gives $a \rightarrow 0 = a^0$. Both the companion $x^y$ table on line 108 and the poset order give $a^0 = b$ (because $L(a, b) = \{0\}$, whereas $L(a, c) = \{0, a\} \neq \{0\}$). Thus $a \rightarrow 0 = \{b\} \neq \{c\}$.
- **Counterexample & verification**: `Papers.arxiv_2108_09548.Order.Errata.fig1_pentagon_imp_a_zero` and `Papers.arxiv_2108_09548.Order.Examples.PentagonN5.secImp_eq_table`.

### 2. Sufficiency of `(I1)–(I5)` Without `(I6)` in Remark 3.4 (Section 3, `main.tex` lines 456–458)

- **Source statement**: Theorem 3.3 defines $x \le y :\Leftrightarrow x \rightarrow y = 1$ and $x^y := x \rightarrow y$ for $y \le x$, concluding that $\mathbb{P}(\mathbf{A})$ is a finite poset with pseudocomplemented sections. Remark 3.4 states that condition `(I6)` of Definition 3.1 is not needed in the proof of Theorem 3.3, only for showing the correspondence is one-to-one.
- **Note**: Axioms `(I1)–(I5)` alone neither force $x \rightarrow y$ to be a singleton when $y \le x$ nor force the induced poset $(A, \le, 1)$ to have pseudocomplemented sections:
  1. On the 2-element Boolean lattice `Bool`, setting $\mathrm{true} \rightarrow \mathrm{false} := \{\mathrm{false}, \mathrm{true}\}$ and $x \rightarrow y := \{\mathrm{true}\}$ otherwise satisfies `(I1)–(I5)` while $\mathrm{true} \rightarrow \mathrm{false}$ is not a singleton, so $x^y := x \rightarrow y$ is not single-valued.
  2. On the 10-element bounded poset $\{0, z_1, z_2, x, u_0, u_1, u_2, w_1, w_2, 1\}$ with $0 < z_1, z_2 < x < 1$, $0 < u_0 < u_1, u_2 < w_1, w_2 < 1$, $z_1 < w_1$, and $z_2 < w_2$, setting $x \rightarrow 0 := \{w_1, w_2\}$ and using sectional pseudocomplements (which exist for all other comparable pairs) satisfies `(I1)–(I5)`, yet in the induced poset $[0, 1]$ the set $\{v \mid L(x, v) = \{0\}\} = \{0, u_0, u_1, u_2\}$ has two incomparable maximal elements $u_1, u_2$ and no greatest element, so $[0, 1]$ is not pseudocomplemented.
- **Counterexample and formalization**:
  - Counterexamples: `Papers.arxiv_2108_09548.Order.Errata.boolCoreAlgebra`, `Papers.arxiv_2108_09548.Order.Errata.boolCoreAlgebra_imp_not_subsingleton`, `Papers.arxiv_2108_09548.Order.Errata.TenPoset`, `Papers.arxiv_2108_09548.Order.Errata.tenCoreAlgebra`, and `Papers.arxiv_2108_09548.Order.Errata.tenCoreAlgebra_not_secPseudocompl`.
  - Repair: `Papers.arxiv_2108_09548.Order.IAlgebraCore.toSecPseudocomplOrder` (`ImplicationAlgebra.lean`) retains `(I1)–(I5)` and explicitly assumes `(alg.imp x y).Subsingleton` whenever `alg.imp y x = {alg.top}`; under full `Papers.arxiv_2108_09548.Order.IAlgebra`, this singleton property follows directly from `(I2)` and `(I6)` (`Papers.arxiv_2108_09548.Order.IAlgebra.imp_subsingleton_of_le`).

### 3. Subset Lifting and Associativity of `⊙` (Section 4, `main.tex` lines 563, 573, 597–601)

- **Source statement**: Section 4 defines $x \odot y := \Max L(x, y)$ and extends it to subsets via $A \odot B := \Max L(A, B)$ (`main.tex` line 563, where $L(A, B) = L(A \cup B)$). Definition 4.1(i) requires $\odot$ to be associative, and the proof of Theorem 4.2 (lines 597–601) rewrites $L(\Max L(a, b)) = L(a, b)$ to deduce $(a \odot b) \odot c = a \odot (b \odot c)$.
- **Note**: In a general poset, $L(\Max L(a, b))$ can be strictly smaller than $L(a, b)$, causing associativity to fail under $A \odot_{\mathrm{raw}} B := \Max L(A \cup B)$ as well as under unmaximized elementwise union $\bigcup_{u \in A} \bigcup_{v \in B} (u \odot v)$. On the 7-element poset of Figure 3 (`Papers.arxiv_2108_09548.Order.Examples.SevenPoset`) with $a = d$, $b = e$, $c = b$:
  - $d \odot e = \{b, c\}$ and $L(b, c) = \{0\}$, so $(d \odot e) \odot_{\mathrm{raw}} b = \Max(L(\{b, c\}) \cap L(b)) = \{0\}$, whereas $d \odot_{\mathrm{raw}} (e \odot b) = \Max L(d, b) = \{b\}$.
  - Under elementwise union without taking maximal elements, $(d \odot e) \odot_{\mathrm{elem}} b = (b \odot b) \cup (c \odot b) = \{0, b\} \neq \{b\}$.
- **Counterexample and formalization**:
  - Counterexamples: `Papers.arxiv_2108_09548.Order.Errata.sec4_rawSetConj_not_assoc` and `Papers.arxiv_2108_09548.Order.Errata.sec4_elemUnionConj_not_assoc`.
  - Repair: `Papers.arxiv_2108_09548.Order.downSetConj conj A B := Max (⋃ x ∈ A, ⋃ y ∈ B, conj x y)` (`UnsharpResiduation.lean`) preserves the downward-closed cone $\bigcup_{x \in A} \bigcup_{y \in B} L(x, y)$ and is proved associative for arbitrary subsets $A, B, C$ in any finite poset (`Papers.arxiv_2108_09548.Order.downSetConj_secConj_assoc`).

### 4. Monotonicity Quantifier Order in Definition 4.1(ii) (Section 4, `main.tex` lines 574, 602–606)

- **Source statement**: Using the paper's set-inequality convention ($A \le t$ means $s \le t$ for all $s \in A$, `main.tex` line 130), Definition 4.1(ii) states that $x \le y$ and $z \in P$ imply $\exists t \in y \odot z,\; x \odot z \le t$, i.e., $\exists t \in y \odot z,\; \forall s \in x \odot z,\; s \le t$. The proof of Theorem 4.2 infers this from $\Max L(a, c) \subseteq L(b, c)$.
- **Note**: The inclusion $\Max L(a, c) \subseteq L(b, c)$ yields elementwise domination ($\forall s \in x \odot z,\; \exists t \in y \odot z,\; s \le t$), not a single $t \in y \odot z$ above every element of $x \odot z$. Already on `SevenPoset` with $d \le d$ and $z = e$, $d \odot e = \{b, c\}$ has no greatest element $t \in \{b, c\}$. Moreover, on the bounded 7-element poset $\{0, b, c, d, e, f, 1\}$ ($0 < b, c < d < f < 1$, $0 < b, c < e < 1$), which has pseudocomplemented sections, strict inequality $d < f$ holds while $d \odot e = f \odot e = \{b, c\}$, so no $t \in f \odot e$ satisfies $\forall s \in d \odot e,\; s \le t$.
- **Counterexample and formalization**:
  - Counterexamples: `Papers.arxiv_2108_09548.Order.Errata.sec4_literal_mono_fails_sevenPoset`, `Papers.arxiv_2108_09548.Order.Errata.SevenStrictPoset`, and `Papers.arxiv_2108_09548.Order.Errata.sec4_literal_mono_fails_strict`.
  - Repair: `Papers.arxiv_2108_09548.Order.IsUnsharplyResiduated.mono_left` (`UnsharpResiduation.lean`) uses the elementwise monotonicity law $\forall s \in x \odot z,\; \exists t \in y \odot z,\; s \le t$, proved for every finite poset with pseudocomplemented sections in `Papers.arxiv_2108_09548.Order.secConj_mono_left` and `Papers.arxiv_2108_09548.Order.SecPseudocomplPoset.isDivisibleUnsharplyResiduated`.

## Source & Attribution

- **Title**: *Implication in finite posets with pseudocomplemented sections*
- **Author(s)**: Ivan Chajda and Helmut Länger
- **Copyright**: Copyright © 2021 the author(s) (retained under the source license)
- **Source**: [https://arxiv.org/abs/2108.09548v1](https://arxiv.org/abs/2108.09548v1) (`arXiv:2108.09548v1`, dated 2021-08-21; `main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work is provided under CC BY 4.0 without warranties of any kind (see Section 5 of the [CC BY 4.0 legal code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2108_09548/*.lean` and `README.md`) is an AI-generated adaptation translating and formalizing the mathematical definitions, statements, proofs, and concrete finite examples of the source preprint into Lean 4 (licensed under Apache-2.0), with explicit statement repairs and counterexamples documented in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All formalizable definitions, lemmas, propositions, theorems, remarks, and concrete finite examples from Sections 1–4 of `main.tex` are formalized faithfully on genuine `PartialOrder` / `Lattice` / `BoundedOrder` / `Set.Ici` carriers.
- **Repaired source statements**: Four statement discrepancies identified in the preprint (see `## Formalization Notes` and `Papers/arxiv_2108_09548/Errata.lean`) have compiling counterexamples on finite posets alongside sharp amended formulations in `ImplicationAlgebra.lean` and `UnsharpResiduation.lean`.

## Module Map

| Module | Sections | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2108_09548/Basic.lean` | Sections 2–3 | `Order.minElts`, `Order.maxElts`, `Order.PseudocomplementedPoset` (`(P1)–(P4)`), Glivenko's theorem (`Order.RegularSubposet.isComplementedPoset`), relative/sectional pseudocomplements (`Order.sectionalPseudocompl_le_sectionPseudocompl`), `Order.SecPseudocomplPoset`, `Order.SecPseudocomplOrder`, `Order.secCompl`, `Order.secImp` (Remark 2.2, Lemma 2.3, Proposition 2.4, Proposition 2.5, Remark 3.6) |
| `Papers/arxiv_2108_09548/ImplicationAlgebra.lean` | Section 3 | `Order.IAlgebraCore`, repaired Remark 3.4 (`Order.IAlgebraCore.toSecPseudocomplOrder`), `Order.IAlgebra` (Definition 3.1), `ℙ ↦ 𝕀(ℙ)` (Theorem 3.2), `𝔸 ↦ ℙ(𝔸)` (Theorem 3.3), mutual inverses and equivalence `Order.secPseudocomplOrderEquivIAlgebra` (Theorem 3.5) |
| `Papers/arxiv_2108_09548/UnsharpResiduation.lean` | Section 4 | `Order.IsRelativelyResiduated` and equational characterization, `Order.secConj`, `Order.rawSetConj`, repaired `Order.downSetConj` with subset associativity (`Order.downSetConj_secConj_assoc`), `Order.IsUnsharplyResiduated`, `Order.IsDivisibleUnsharplyResiduated`, `Order.SecPseudocomplPoset.isDivisibleUnsharplyResiduated` (Definition 4.1, Theorem 4.2), and lattice compatibility (`Order.SecPseudocomplPoset.isRelativelyResiduated_of_lattice`) |
| `Papers/arxiv_2108_09548/Examples.lean` | Sections 1–4 | Figure 1 (`PentagonN5`), Figure 2 (`CrownSix`), Figure 3 (`SevenPoset`), Figure 4 (`FourDiamondM2`), full `scompl`/`secImp`/`relTable`/`secConj` tables, Glivenko order isomorphism `sevenPosetRegularEquivM2`, Example 4.3 checks, and joint non-vacuity witnesses |
| `Papers/arxiv_2108_09548/Errata.lean` | Sections 1, 3, 4 | Compiling counterexamples for the four documented statement discrepancies (`fig1_pentagon_imp_a_zero`, `boolCoreAlgebra_imp_not_subsingleton`, `tenCoreAlgebra_not_secPseudocompl`, `sec4_rawSetConj_not_assoc`, `sec4_elemUnionConj_not_assoc`, `sec4_literal_mono_fails_sevenPoset`, `sec4_literal_mono_fails_strict`) |

## Statement Correspondence

(All `Order.*` declarations below are in namespace `Papers.arxiv_2108_09548`.)

- **Section 1**: Equation (1) (`Order.secImp_eq_of_isLUB`, `Order.secImp_eq_singleton_sup_secCompl`); Figure 1 (`Order.Examples.PentagonN5`, `not_distrib`, `not_relPseudocompl`, `secImp_eq_table`).
- **Section 2**: Pseudocomplemented posets (`Order.PseudocomplementedPoset`); finite posets with pseudocomplemented sections (`Order.SecPseudocomplPoset`, `Order.secImp`, `Order.secImp_nonempty`); Remark 2.2 (`Order.isGreatest_secCompl`); Lemma 2.3 (`Order.secImp_eq_of_isLUB`, `Order.secImp_eq_of_le`); Proposition 2.4 (`Order.secImp_eq_singleton_top_iff`, `Order.secImp_sup_eq_of_isLUB`, `Order.secImp_top_left`, `Order.le_mem_secImp`, `Order.secImpSetRight_secImp`); Proposition 2.5 (`Order.secImp_anti_left_of_isLUB`, `Order.le_mem_secImp_secImp_of_isLUB`, `Order.secImp_involution_of_isLUB`); relative/sectional pseudocomplements (`Order.IsRelativePseudocompl`, `Order.IsSectionalPseudocompl`); Remark 2.6 (`Order.sectionalPseudocompl_le_sectionPseudocompl`); Example 2.7 / Figure 2 (`Order.Examples.CrownSix`, `sectionalPseudocompl_a_b`, `isRelativelyPseudocomplemented`, `secImp_eq_table`, `secImp_a_b`); Example 2.8 / Figure 3 (`Order.Examples.SevenPoset`, `not_relPseudocompl`, `secImp_eq_table`).
- **Section 3**: Definition 3.1 (`Order.IAlgebraCore`, `Order.IAlgebra`); Theorem 3.2 (`Order.SecPseudocomplPoset.toIAlgebra`, `Order.SecPseudocomplOrder.toIAlgebra`); Theorem 3.3 (`Order.IAlgebra.toSecPseudocomplOrder`); Remark 3.4 (repaired in `Order.IAlgebraCore.toSecPseudocomplOrder`); Theorem 3.5 (`Order.secPseudocomplOrder_toIAlgebra_toSecPseudocomplOrder`, `Order.secCompl_toIAlgebra_toSecPseudocomplOrder`, `Order.IAlgebra.toIAlgebra_toSecPseudocomplOrder`, `Order.secPseudocomplOrderEquivIAlgebra`); `(P1)–(P4)` (`Order.toPseudocomplementedPoset`, `Order.PseudocomplementedPoset.{pcompl_bot, pcompl_top, pcompl_anti, le_pcompl_pcompl, pcompl_pcompl_pcompl}`); Remark 3.6 (`Order.secImp_contraposition`); Proposition 3.7 (`Order.RegularSubposet`, `Order.IsComplementedPoset`, `Order.RegularSubposet.isComplementedPoset`); Example 3.8 / Figure 4 (`Order.Examples.FourDiamondM2`, `isComplementedPoset`, `sevenPosetRegularEquivM2`, `sevenPosetRegularEquivM2_compl`).
- **Section 4**: Relatively residuated lattices (`Order.IsRelativelyResiduated`, `Order.isRelativelyResiduated_iff_equational`); unsharp conjunction (`Order.secConj`, `Order.secConj_self`, `Order.downSetConj`, `Order.downSetConj_secConj_assoc`); Definition 4.1 (`Order.IsUnsharplyResiduated`, `Order.IsDivisibleUnsharplyResiduated`); Theorem 4.2 (`Order.SecPseudocomplPoset.isDivisibleUnsharplyResiduated`, `Order.mem_secConj_iff_unsharpAdj`, `Order.downSetConj_secConj_secImp_inter_Ici`); lattice compatibility (`Order.secConj_eq_singleton_inf`, `Order.secImp_eq_singleton_sup_secCompl`, `Order.secConj_sup_le_iff_le_secImp`, `Order.SecPseudocomplPoset.isRelativelyResiduated_of_lattice`); Example 4.3 (`Order.Examples.SevenPoset.secConj_eq_table`, `Order.Examples.SevenPoset.example_4_3_checks`).
