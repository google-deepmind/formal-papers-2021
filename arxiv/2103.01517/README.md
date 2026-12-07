# Invariant Bilinear Forms under the Rigid Motions of a Regular Polygon (`arXiv:2103.01517`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two mathematical statement discrepancies identified while formalizing `arXiv:2103.01517v1` (*Invariant bilinear forms under the rigid motions of a regular polygon*, Dilchand Mahto and Jagmohan Tanti, `main.tex`). Both items arise in Section 3 and its summary in Theorem 1.4; all results in Sections 1–2 and 4–6 (Theorems 1.1, 1.2, 1.3, 2.1, 2.2, 3.2, 3.3, 3.4, Corollaries 3.2, 3.3, Lemmas 4.1–4.4, Theorem 5.1, and Corollaries 5.1–5.2) hold as stated. Every counterexample below is machine-checked on canonical carriers in `Papers/arxiv_2103_01517/Errata.lean`.

---

### Item 1: Count of Faithful and Non-Faithful Irreducible Representations

- **Source location (`arXiv:2103.01517v1`)**:
  - Theorem 3.1 (``, `main.tex:380-386`)
  - Corollary 3.1 (``, `main.tex:394-400`)
  - Theorem 1.4(1) (``, `main.tex:176`)
  - Discussion in Section 2.1 (`main.tex:221-223`)
- **Published statement**: For $m = \prod_{p \mid m} p^{l_p} \ge 3$ and $G = D_m$, Theorem 3.1 states that the number of irreducible representations of $D_m$ with non-trivial kernel is
  $$\prod_{p \mid m} (l_p + 1) + |Z(G)| - 1 = d(m) + |Z(G)| - 1,$$
  and Corollary 3.1 / Theorem 1.4(1) deduce that the number of faithful irreducible representations is
  $$\left\lfloor \frac{m-1}{2} \right\rfloor - \prod_{p \mid m} (l_p + 1) + |Z(G)| + 1 = \left\lfloor \frac{m-1}{2} \right\rfloor - d(m) + |Z(G)| + 1.$$
- **Note**: By Theorem 3.2 (`isFaithful_irrepRep_degTwo_iff`), the $t$-th degree-2 irreducible representation $\rho_{2|Z(G)|+t}$ ($1 \le t \le \lfloor(m-1)/2\rfloor$) has non-trivial kernel if and only if $\gcd(m, t) > 1$. The proof of Theorem 3.1 equates the set $\{1 \le t \le \lfloor(m-1)/2\rfloor : \gcd(m, t) > 1\}$ with the set of divisors of $m$ strictly between $1$ and $m/2$ (which has cardinality $d(m) - |Z(G)| - 1$, a count that *is* accurate for distinct kernel subgroups and hence makes Corollary 3.3 hold verbatim). Whenever $m$ has an integer $1 < t < m/2$ that shares a common factor with $m$ without dividing $m$, the divisor formula undercounts non-faithful degree-2 representations and overcounts faithful ones.
- **Concrete counterexample ($m = 10 \ge 3$)**: Take $m = 10 = 2^1 \cdot 5^1$, so $|Z(D_{10})| = 2$, $d(10) = (1+1)(1+1) = 4$, and $\lfloor(10-1)/2\rfloor = 4$. Among $t \in \{1, 2, 3, 4\}$:
  - $\gcd(10, t) = 1$ holds only for $t \in \{1, 3\}$ ($2$ faithful irreducible representations), while
  - $\gcd(10, t) > 1$ holds for $t \in \{2, 4\}$ ($2$ non-faithful degree-2 representations, together with $4$ degree-1 representations, giving $6$ non-faithful irreducible representations in total), because $t = 4$ satisfies $\gcd(10, 4) = 2 > 1$ even though $4 \nmid 10$.
  The formula in `main.tex` gives $4 + 2 - 1 = 5$ non-faithful and $4 - 4 + 2 + 1 = 3$ faithful irreducible representations instead of $6$ and $2$.
- **Amended statements & Lean declarations**: Since $t \leftrightarrow m - t$ pairs coprime residues in $(0, m/2)$ with those in $(m/2, m)$ for $m \ge 3$, the exact number of faithful irreducible representations is $\varphi(m)/2$, and the exact number of irreducible representations with non-trivial kernel is $2|Z(D_m)| + \lfloor(m-1)/2\rfloor - \varphi(m)/2$:
  - Amended theorems: `Papers.arxiv_2103_01517.card_faithful_irrep` and `Papers.arxiv_2103_01517.card_nonfaithful_irrep` (`Papers/arxiv_2103_01517/FaithfulAndImages.lean`).
  - Compiling counterexamples: `Papers.arxiv_2103_01517.erratum1_m10_faithful_count` and `Papers.arxiv_2103_01517.erratum1_m10_nonfaithful_count` (`Papers/arxiv_2103_01517/Errata.lean`).

---

### Item 2: Image Subgroup $\rho(D_m)$ of a Finite-Degree Representation for Even $m$

- **Source location (`arXiv:2103.01517v1`)**:
  - Corollary 3.4 (``, `main.tex:434-441`)
  - Theorem 1.4(2) (``, `main.tex:178`)
- **Published statement**: For any finite-degree representation $\rho$ of $D_m$, $\rho(D_m)$ is isomorphic to $\mathbb{Z}_1$, $\mathbb{Z}_2$, or $D_L$ where $L = \mathrm{lcm}\{m / \gcd(m, t) \mid \text{$t$-th degree-2 irrep appearing in $\rho$}\}$.
- **Note**: For odd $m \ge 3$, only two degree-1 irreducible representations exist ($\rho_1 = 1$ and $\rho_2$ trivial on rotations), so the published statement holds verbatim (`image_rep_odd`). For even $m \ge 4$, $D_m$ has four degree-1 irreducible representations $\rho_1, \rho_2, \rho_3, \rho_4$ (Table 2, `main.tex:322-338`), where $\rho_3(a) = \rho_4(a) = -1$ have order $2$ on the rotation generator $a$:
  1. **(Pure degree-1 Klein-four image)**: If $\rho$ is a direct sum of degree-1 representations containing at least two distinct non-trivial summands among $\{\rho_2, \rho_3, \rho_4\}$, then $\rho(D_m) \simeq \mathbb{Z}_2 \times \mathbb{Z}_2 \simeq D_2$ (order $4$), whereas the proof (`main.tex:439`) assumes $\rho(D_m) \simeq \mathbb{Z}_1$ or $\mathbb{Z}_2$, and the empty degree-2 lcm equals $1$ ($|D_1| = 2 \ne 4$).
  2. **(Degree-1 rotation sign doubling odd degree-2 lcm)**: If $m$ is twice an odd integer (e.g. $m = 6$), $\rho$ contains $\rho_3$ or $\rho_4$, and every active degree-2 constituent has odd rotation order $m / \gcd(m, t)$, then $\rho_3(a) = -1$ or $\rho_4(a) = -1$ contributes an extra factor of $2$ to the order of $\rho(a)$, making $\rho(D_m) \simeq D_{2L}$ rather than $D_L$.
- **Concrete counterexamples ($m = 4$ and $m = 6$)**:
  - At $m = 4$, $\rho = \rho_2 \oplus \rho_3$ has degree $2$, no degree-2 summands ($L = 1$), $\rho(a) = \mathrm{diag}(1, -1)$, and $\rho(b) = \mathrm{diag}(-1, -1)$, so $\rho(D_4) \simeq D_2$ of order $4$ (isomorphic to neither $\mathbb{Z}_1$, $\mathbb{Z}_2$, nor $D_1$).
  - At $m = 6$, $\rho = \rho_4 \oplus \rho_6$ (combining $\rho_4$ with the $t = 2$ degree-2 representation $\rho_{4+2}$) has degree $3$ and $L = 6 / \gcd(6, 2) = 3$, yet $\rho(a)$ has order $\mathrm{lcm}(3, 2) = 6$, so $\rho(D_6) \simeq D_6$ of order $12$ rather than $D_3$ of order $6$.
- **Amended statements & Lean declarations**: Defining `rotOrderLcm hm ρ` as the least common multiple of `activeDegTwoLcm hm ρ` with $2$ (when $m$ is even and $\rho_3$ or $\rho_4$ appears with positive multiplicity) or $1$ (otherwise) gives the exact order of $\rho(a)$ (`orderOf_rep_r_one`), and $\rho(D_m)$ is always isomorphic to $\mathbb{Z}_1$, $\mathbb{Z}_2$, or $D_{\mathrm{rotOrderLcm}(\rho)}$ (which specializes to $D_2$ in case (1) and $D_{2L}$ in case (2), and coincides with `activeDegTwoLcm` whenever $m$ is odd):
  - Verbatim odd-$m$ theorem: `Papers.arxiv_2103_01517.image_rep_odd` (`Papers/arxiv_2103_01517/FaithfulAndImages.lean`).
  - Repaired general theorems: `Papers.arxiv_2103_01517.image_rep_classification`, `Papers.arxiv_2103_01517.image_rep_of_degTwo_active`, and `Papers.arxiv_2103_01517.image_rep_pure_degOne_two_nontrivial` (`Papers/arxiv_2103_01517/FaithfulAndImages.lean`).
  - Compiling counterexamples: `Papers.arxiv_2103_01517.erratum2a_m4_pure_degOne_klein_four` and `Papers.arxiv_2103_01517.erratum2b_m6_degOne_shifts_degTwo_lcm` (`Papers/arxiv_2103_01517/Errata.lean`).

## Source & Attribution

- **Title**: *Invariant bilinear forms under the rigid motions of a regular polygon*
- **Author(s)**: Dilchand Mahto, Jagmohan Tanti
- **Copyright**: Copyright © 2021 Dilchand Mahto, Jagmohan Tanti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.01517 (`arXiv:2103.01517`, `arXiv:2103.01517v1`, submitted 2021-03-02); arXiv math.GR (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical definitions, lemmas, propositions, corollaries, and main theorems of `arXiv:2103.01517v1` (`main.tex`) in Lean 4 inside `namespace Papers.arxiv_2103_01517`.

All declarations are proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero megatheorems, and zero open-conjecture hypotheses. Every statement is formulated directly on canonical `Mathlib` and `TauCeti` carriers:

- **Dihedral group** $D_m$ of order $2m$: `DihedralGroup m` (`Mathlib.GroupTheory.SpecificGroups.Dihedral`), with rotation generator $a = \mathrm{DihedralGroup.r}\ 1$ and reflection generator $b = \mathrm{DihedralGroup.sr}\ 0$.
- **Representations & characters**: `Representation F G V` (`Mathlib.RepresentationTheory.Basic`), `Representation.character` (`Mathlib.RepresentationTheory.Character`), `Representation.directSum`, and `Representation.pi` (`TauCeti.RepresentationTheory.Pi`).
- **Invariant bilinear forms**: `LinearMap.BilinForm F V` (`Mathlib.LinearAlgebra.Matrix.BilinearForm`), `TauCeti.Representation.IsInvariantForm`, `TauCeti.Representation.invariantForms`, `TauCeti.Representation.symmetricInvariantForms`, and `TauCeti.Representation.alternatingInvariantForms` (`TauCeti.RepresentationTheory.InvariantForm`).

Two minor mathematical statement discrepancies in Section 3 and Theorem 1.4 of `arXiv:2103.01517v1` are documented with self-contained proofs and compiling counterexamples in `## Formalization Notes` and `Papers/arxiv_2103_01517/Errata.lean`, alongside the repaired general theorems (and the verbatim odd-$m$ specialization where the original formula holds unchanged).

## Module Structure & Main Results

- **`Papers/arxiv_2103_01517/Defs.lean`** — Core definitions and Section 1–2 preliminaries:
  - `repMatrix`, `invariantMatrixSpace`, `invariantFormsEquivMatrixSpace`: matrix realization $\Xi'_G = \{X \in M_n(F) \mid C_{\rho(g)}^T X C_{\rho(g)} = X\}$ and canonical linear equivalence $\Xi_G \simeq_F \Xi'_G$.
  - `invariantFormsEquivOfEquiv`, `symmetricInvariantFormsEquivOfEquiv`, `alternatingInvariantFormsEquivOfEquiv`, `nondegenerate_invariantFormsEquivOfEquiv_iff`: transport of invariant bilinear forms across representation equivalences.
  - `IsDegenerateInvariantSpace`: degenerate-invariant-space predicate (Definition 4.1).
  - `RepClass`: isomorphism classes of $n$-degree representations over $F$.
  - `character_eq_trace_repMatrix`, `maschke_semisimple`, `nonempty_equiv_iff_character_eq`: character trace formula, Maschke's theorem, and character classification (Theorems 2.1–2.2).
  - `card_center_dihedral`, `card_center_dihedral_odd`, `card_center_dihedral_even`: $|Z(D_m)| = 1$ for odd $m \ge 3$ and $|Z(D_m)| = 2$ for even $m \ge 4$.
- **`Papers/arxiv_2103_01517/ExplicitIrreps.lean`** — Explicit real-orthogonal irreducible representations (Section 2.1–2.4, Tables 1 & 2):
  - `IrrepIdx m`, `irrepDeg`, `card_irrepIdx_eq_two_mul_center_add`, `sum_irrepDeg_sq`: index set of size $r = 2|Z(D_m)| + \lfloor(m-1)/2\rfloor$ and $\sum_{i=1}^r d_i^2 = 2m$.
  - `degOneSign`, `rotMat`, `reflMat`, `degTwoAngle`, `degTwoMat`, `irrepMat`, `irrepRep`: explicit degree-1 and degree-2 representations satisfying $M(g)^T M(g) = I$.
- **`Papers/arxiv_2103_01517/Irreps.lean`** — Irreducibility, completeness, and isotypic decomposition (Section 2):
  - `irrepRep_isIrreducible`, `irrepRep_pairwise_not_equiv`, `degTwo_character_orthonormal`: irreducibility, pairwise non-equivalence, and explicit cosine character orthonormality.
  - `card_conjClasses_dihedral`, `exists_unique_irrep_equiv`: conjugacy-class count and completeness of `irrepRep`.
  - `multiplicity`, `modelRep`, `equiv_modelRep`, `character_eq_sum_multiplicity`, `sum_irrepDeg_mul_multiplicity`, `nonempty_equiv_iff_multiplicity_eq`: canonical decomposition $\rho \simeq \bigoplus_{i=1}^r k_i \rho_i$, character expansion, degree-sum identity $\sum d_i k_i = \dim_{\mathbb{C}} V$, and multiplicity classification.
- **`Papers/arxiv_2103_01517/Counting.lean`** — Representation counting (Theorem 1.1):
  - `card_tuples_sum_eq`, `repClassEquivMultiplicity`, `card_repClass_dihedral`, `card_repClass_dihedral_Icc`: for $m \ge 3$, the number of isomorphism classes of $n$-degree complex representations of $D_m$ equals
    $$\sum_{s=0}^{\lfloor n/2 \rfloor} \binom{s + \lfloor (m-3)/2 \rfloor}{\lfloor (m-3)/2 \rfloor} \binom{n - 2s + 2|Z(D_m)| - 1}{2|Z(D_m)| - 1}.$$
- **`Papers/arxiv_2103_01517/FaithfulAndImages.lean`** — Faithful representations and image groups (Section 3 & Theorem 1.4):
  - `mem_ker_irrepRep_degTwo_iff`, `ker_irrepRep_degTwo_eq_bot_iff`, `isFaithful_irrepRep_degTwo_iff`: kernel description and faithfulness criterion $\gcd(m, t) = 1$ (Theorem 3.2).
  - `card_faithful_irrep`, `card_nonfaithful_irrep`: repaired exact counts $\varphi(m)/2$ and $2|Z(D_m)| + \lfloor(m-1)/2\rfloor - \varphi(m)/2$ (amended Theorem 3.1, Corollary 3.1, Theorem 1.4(1)).
  - `range_degOne_nontrivial`, `range_irred_degTwo`, `range_irred_nontrivial`, `card_irrepImageClass`, `card_irrepImageClass_primeFactors`: image groups $\mathbb{Z}_2$ and $D_{m/\gcd(m,t)}$ (Theorems 3.3–3.4, Corollary 3.2) and exact count $2 + d(m) - |Z(D_m)|$ of non-isomorphic irreducible images (Corollary 3.3).
  - `orderOf_rep_r_one`, `image_rep_odd`, `image_rep_classification`, `image_rep_of_degTwo_active`, `image_rep_pure_degOne_two_nontrivial`: verbatim odd-$m$ and repaired general-$m$ classification of $\rho(D_m)$ as $\mathbb{Z}_1$, $\mathbb{Z}_2$, or $D_{\mathrm{rotOrderLcm}(\rho)}$ (Corollary 3.4 & Theorem 1.4(2)).
- **`Papers/arxiv_2103_01517/InvariantForms.lean`** — Structure, non-degeneracy, and dimensions of invariant bilinear forms (Sections 4–5, Theorems 1.2 & 1.3, Subsection 6.1):
  - `mem_invariantMatrixSpace_modelRep_iff_exists_blocks`, `note4_1`, `isInternal_blockSubspace`, `blockSubspaceEquiv`, `finrank_blockSubspace`, `invariantFormsEquivPiMatrix`, `invariantFormsEquivDirectSumMatrix`: explicit Kronecker-scalar block structure (Remark 4.1, Note 4.1) and $\Xi'_G = \bigoplus_{i=1}^r \mathbb{W}_{(G, k_i\rho_i)} \simeq \bigoplus_{i=1}^r M_{k_i}(\mathbb{C})$ with $\dim \mathbb{W}_{(G, k_i\rho_i)} = k_i^2$ (Theorem 1.2).
  - `isUnit_det_of_forall_diagBlock`, `not_nondegenerate_toBilin_iff_exists_diagBlock_det_eq_zero`, `exists_nondegenerate_invariantForm`, `exists_nondegenerate_invariantForm_irrep`, `exists_nondegenerate_iff_forall_irrep`, `infinite_nondegenerate_invariantForms_dihedral`, `not_isDegenerateInvariantSpace`: block-determinant criteria, universal existence of non-degenerate invariant bilinear forms, infinitude when $\dim_{\mathbb{C}} V > 0$, and absence of degenerate invariant spaces (Lemmas 4.1–4.4, Remark 4.2, Theorem 1.3, Subsection 6.1).
  - `finrank_invariantForms`, `finrank_symmetricInvariantForms`, `finrank_alternatingInvariantForms`, `isAlt_iff_isSkewSymm`: exact dimensions $\sum_{i=1}^r k_i^2$, $\sum_{i=1}^r k_i(k_i+1)/2$, and $\sum_{i=1}^r k_i(k_i-1)/2$ (Theorem 5.1, Corollaries 5.1–5.2).
- **`Papers/arxiv_2103_01517/Errata.lean`** — Compiling counterexamples (`erratum1_m10_faithful_count`, `erratum1_m10_nonfaithful_count`, `erratum2a_m4_pure_degOne_klein_four`, `erratum2b_m6_degOne_shifts_degTwo_lcm`) and joint intended-domain instantiations on $D_5$ and $D_6$ (`nonvacuity_d5_degree5`, `nonvacuity_d6_counts_and_forms`).
- **`Papers/arxiv_2103_01517.lean`** — Top-level umbrella module re-exporting all submodules.
