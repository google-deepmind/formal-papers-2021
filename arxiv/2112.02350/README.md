# Invertibility Properties of Operator Matrices on Hilbert Spaces (`arXiv:2112.02350v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nikola Sarajlija, *Invertibility properties of operator matrices on Hilbert
spaces* (`arXiv:2112.02350v3`; *Adv. Oper. Theory* **8**, 39 (2023)).

## Source & Attribution

- **Title**: *Invertibility properties of operator matrices on Hilbert spaces*
- **Author(s)**: Nikola Sarajlija
- **Copyright**: Copyright © 2022 Nikola Sarajlija (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.02350 (`arXiv:2112.02350v3`); DOI: https://doi.org/10.1007/s43036-023-00268-8; Adv. Oper. Theory 8, 39 (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope and Verification

This directory formalizes all definitions, preliminary lemmas, main completion theorems, $2 \times 2$
specializations, perturbation-spectrum corollaries, and remarks in
`main.tex` (`arXiv:2112.02350v3`). Every declaration is verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms.

- **Hilbert-space and operator-matrix carriers**: Given universe-polymorphic complex Hilbert spaces
  `H : Fin n → Type u` (and `H₁ H₂ : Type u` for $n = 2$), the finite $L^2$ direct sums
  $\mathcal{H}_1 \oplus \cdots \oplus \mathcal{H}_n$ and $\mathcal{H}_1 \oplus \mathcal{H}_2$ are
  represented canonically by `PiLp 2 H` and `WithLp 2 (H₁ × H₂)`. Partial upper-triangular operator
  matrices $T_n^d(A)$ and $T_2^d(A_{12})$ are formalized as bounded linear operators
  `upperTriangularOp D A : PiLp 2 H →L[ℂ] PiLp 2 H` and
  `upperTriangularOp2 D₁ D₂ A₁₂ : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂)`.
- **Fredholm and semi-Fredholm invariants**: Nullity $\alpha(T)$, deficiency $\beta(T)$, index
  $\mathrm{ind}(T)$, extended index, upper/lower semi-Fredholm and Fredholm classes
  $\Phi_+(\mathcal{H}), \Phi_-(\mathcal{H}), \Phi(\mathcal{H})$, upper/lower semi-Weyl classes
  $\Phi_+^-(\mathcal{H}), \Phi_-^+(\mathcal{H})$, and the spectra $\sigma_{SF+}$,
  $\sigma_{SF-}$, $\sigma_e$, $\sigma_{aw}$, and $\sigma_{sw}$ are imported from
  `PaperLib.Analysis.Fredholm.SemiFredholm`, `PaperLib.Analysis.Fredholm.SemiWeylSpectra`,
  and `PaperLib.Analysis.Fredholm.EssentialSpectrum`.
- **Separability hypotheses**: Matching Remarks 2.4 and 2.19, all
  sufficiency theorems `(i) ⇒ (ii)` assume `[∀ i, SeparableSpace (H i)]` (used to construct
  orthonormal Hilbert-basis isometries between infinite-dimensional kernels and coranges), whereas
  all necessity theorems `(ii) ⇒ (iii)` are proved without any separability assumption.

## Formalization Notes

- **Deficiency notation $\beta(T)$ in Section 1 (`main.tex:52` vs. Theorem 1.2 and Lemma 1.3, `arXiv:2112.02350v3`)**:
  In `main.tex:52`, the preliminary prose introduces nullity and deficiency via
  $\alpha(T) = \dim \mathcal{N}(T)$ and $\beta(T) = \dim \mathcal{N}(T^*)$, and
  `main.tex:61, 65` defines $\Phi_-(\mathcal{H}) = \{T \in \mathcal{B}(\mathcal{H}) : \beta(T) < \infty\}$
  without an explicit closed-range clause. However, Theorem 1.2 (Kato's lemma, `main.tex:107–112`,
  citing Caradus–Pfaffenberger–Yood, Corollary 3.2.5) states $\beta(T) < \infty \implies \mathcal{R}(T)\text{ is closed}$,
  and Lemma 1.3 (`main.tex:116–122`) states $\beta(T) = \alpha(T^*)$ as a
  closed-range lemma. Under the literal reading $\dim \mathcal{N}(T^*)$, the diagonal operator
  $e_k \mapsto (k + 1)^{-1} e_k$ on any infinite-dimensional separable complex Hilbert space has
  $\alpha(T) = 0$ and $\dim \mathcal{N}(T^*) = 0 < \infty$ while $\mathcal{R}(T)$ is dense and
  non-closed (so $T \notin \Phi_-(\mathcal{H})$); this counterexample is formalized under
  standard Lean axioms in
  `Papers.arxiv_2112_02350.exists_counterexample_literal_kato_deficiency` and
  `Papers.arxiv_2112_02350.exists_nullity_adjoint_eq_zero_and_not_isClosed_range`
  (`Papers/arxiv_2112_02350/HilbertBlocks.lean`). Following the cited Caradus–Pfaffenberger–Yood
  convention and Lemma 1.3, the formalization interprets $\beta(T)$ throughout as
  the algebraic codimension $\dim(\mathcal{H} / \mathcal{R}(T))$ (`ContinuousLinearMap.deficiency`),
  which agrees with $\dim \mathcal{N}(T^*)$ whenever $\mathcal{R}(T)$ is closed
  (`Papers.arxiv_2112_02350.deficiency_eq_nullity_adjoint_of_isClosed_range`) and validates
  Theorem 1.2, Lemma 1.3, and all results in Section 2 under standard Lean axioms.

## Module Structure

| File | Description |
| :--- | :--- |
| `Papers/arxiv_2112_02350.lean` | Umbrella module re-exporting all ten submodules. |
| `Papers/arxiv_2112_02350/Defs.lean` | `UpperTriangularEntries`, `zeroEntries`, `upperTriangularOp`, `upperTriangularOp2`, and basic evaluation/shift API (Equation `(1.1)`). |
| `Papers/arxiv_2112_02350/Preliminaries.lean` | Binary $2 \times 2$ transfer (`withLpProdEquivPiLpTwo`), unitary coordinate-reversal adjoint conjugation `upperTriangularOp_adjoint_conj`, spectral sign bridges, and Section 1 preliminaries (Lemma 1.1, Theorem 1.2, Lemma 1.3, Lemma 1.4). |
| `Papers/arxiv_2112_02350/DiagonalInvariants.lean` | Conjugation and product invariants (`conj_invariants`, `prodMap_invariants`), `piLpConsEquiv`, diagonal $A = 0$ operator matrix invariants, and shared `Fin n` / `ℕ∞` helpers. |
| `Papers/arxiv_2112_02350/HilbertBlocks.lean` | Separable Hilbert-space $\ell^2(\mathbb{N}, \mathbb{C})$ basis isomorphisms, the Section 1 notation-discrepancy counterexamples (`exists_counterexample_literal_kato_deficiency`, `exists_nullity_adjoint_eq_zero_and_not_isClosed_range`), separable building blocks, and orthogonal `ker`/`range` split equivalences. |
| `Papers/arxiv_2112_02350/HilbertSplitting.lean` | Orthogonal `ker`/`range` block diagonalization (`liftKerToCorangeOp`) and single-row and interval completion constructions (`exists_single_row_completion_upperSemiFredholm`, `exists_interval_completion_isFredholm`). |
| `Papers/arxiv_2112_02350/TriangularNecessity.lean` | Separability-free $2 \times 2$ block-shear necessity reductions (`master_upperSemiFredholm_necessity`, `sum_nullity_le_sum_deficiency_of_isUpperSemiWeyl`, `master_lowerSemiFredholm_necessity`, `sum_deficiency_le_sum_nullity_of_isLowerSemiWeyl`). |
| `Papers/arxiv_2112_02350/UpperSemiWeyl.lean` | Upper semi-Weyl completion theorems and perturbation-spectrum enclosures for $n \ge 2$ and $n = 2$ (Theorem 2.1, Remark 2.4, Corollary 2.5, Theorem 2.7, Corollary 2.8). |
| `Papers/arxiv_2112_02350/Weylness.lean` | Lower semi-Weyl completion theorems and perturbation-spectrum enclosures for $n \ge 2$ and $n = 2$ (Theorem 2.9, Corollary 2.12, Theorem 2.14, Corollary 2.15). |
| `Papers/arxiv_2112_02350/SemiFredholmCompletions.lean` | Subsection 2.1 upper and lower semi-Fredholm completion theorems and perturbation-spectrum enclosures for $n \ge 2$ and $n = 2$ (Theorem 2.16–Corollary 2.30). |
| `Papers/arxiv_2112_02350/Fredholmness.lean` | Resolvent complements (`main.tex:79`), compactness/nonemptiness (`main.tex:78`), Fredholm completion theorems and essential perturbation spectra (Theorem 2.31–Corollary 2.37), and concrete separable Hilbert witnesses (`exists_fredholm_completion_lpDoubleShift`, `exists_interval_fredholm_completion_witness`, `exists_upperSemiWeyl_completion_nonUpperSemiFredholm_witness`, `exists_nonclosed_range_counterexample_zhang`). |

## Source-to-Lean Correspondence

All Lean names below live in `namespace Papers.arxiv_2112_02350`.

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Section 1 spectral compactness and nonemptiness (`main.tex:78`) | `isCompact_upperSemiFredholmSpectrum`, `isCompact_lowerSemiFredholmSpectrum`, `isCompact_upperSemiWeylSpectrum`, `isCompact_lowerSemiWeylSpectrum`, `isCompact_essentialSpectrum_paper`, `upperSemiFredholmSpectrum_nonempty`, `lowerSemiFredholmSpectrum_nonempty`, `upperSemiWeylSpectrum_nonempty`, `lowerSemiWeylSpectrum_nonempty`, `essentialSpectrum_nonempty_paper` (`Fredholmness.lean`) |
| Section 1 resolvents (`main.tex:79`) | `upperSemiFredholmResolvent`, `lowerSemiFredholmResolvent`, `essentialResolvent`, `upperSemiWeylResolvent`, `lowerSemiWeylResolvent` (`Fredholmness.lean`) |
| Equation `(1.1)` ($T_n^d(A)$, $T_2^d(A_{12})$, and $T_n^d(A)^*$) | `UpperTriangularEntries`, `zeroEntries`, `upperTriangularOp`, `upperTriangularOp2` (`Defs.lean`), `withLpProdEquivPiLpTwo`, `upperTriangularOp_adjoint_conj`, `adjoint_upperTriangularOp_apply` (`Preliminaries.lean`) |
| Lemma 1.1 (`main.tex:99–105`) | `upperSemiFredholm_topLeft_of_upperTriangularOp`, `upperSemiFredholmSpectrum_topLeft_subset`, `lowerSemiFredholm_last_of_upperTriangularOp`, `lowerSemiFredholmSpectrum_last_subset`, `lowerSemiFredholm_bottomRight_of_upperTriangularOp`, `lowerSemiFredholmSpectrum_bottomRight_subset` (`Preliminaries.lean`) |
| Theorem 1.2 (Kato's lemma, `main.tex:107–112`) | `isClosed_range_of_deficiency_lt_top` (`Preliminaries.lean`; literal `main.tex:52` counterexamples `exists_counterexample_literal_kato_deficiency` and `exists_nullity_adjoint_eq_zero_and_not_isClosed_range` in `HilbertBlocks.lean`) |
| Lemma 1.3 (`main.tex:116–122`) | `nullity_eq_deficiency_adjoint_of_isClosed_range`, `deficiency_eq_nullity_adjoint_of_isClosed_range`, `isUpperSemiFredholm_iff_isLowerSemiFredholm_adjoint`, `isLowerSemiFredholm_iff_isUpperSemiFredholm_adjoint`, `extendedIndex_adjoint_of_isClosed_range`, `index_adjoint_of_isClosed_range` (`Preliminaries.lean`) |
| Lemma 1.4 (`main.tex:124–126`) | `isClosed_range_iff_isClosed_range_adjoint` (`Preliminaries.lean`) |
| Equations `(2.1)`–`(2.3)` | `liftKerToCorangeOp` (`HilbertBlocks.lean`), `rangeOrthogonalSplitEquiv_liftKerToCorangeOp_symm` (`HilbertSplitting.lean`), `master_upperSemiFredholm_necessity`, `master_lowerSemiFredholm_necessity` (`TriangularNecessity.lean`) |
| Theorem 2.1 (`main.tex:132–142`) & Remark 2.4 (`main.tex:273–275`) | `exists_upperTriangularOp_isUpperSemiWeyl_of_sufficient`, `upperSemiWeyl_necessity_of_exists_upperTriangularOp`, `upperSemiWeyl_completion_implications` (`UpperSemiWeyl.lean`), `exists_upperSemiWeyl_completion_nonUpperSemiFredholm_witness` (`Fredholmness.lean`) |
| Corollary 2.5 (`main.tex:278–295`) | `iInter_upperSemiWeylSpectrum_enclosure` (`UpperSemiWeyl.lean`) |
| Theorem 2.7 (`main.tex:301–309`) & Remark (`main.tex:311`) | `exists_upperTriangularOp2_isUpperSemiWeyl_of_sufficient`, `upperSemiWeyl2_necessity_of_exists_upperTriangularOp2`, `upperSemiWeyl2_completion_implications` (`UpperSemiWeyl.lean`), `exists_nonclosed_range_counterexample_zhang` (`Fredholmness.lean`) |
| Corollary 2.8 (`main.tex:312–328`) | `iInter_upperSemiWeylSpectrum_upperTriangularOp2_enclosure` (`UpperSemiWeyl.lean`) |
| Theorem 2.9 (`main.tex:331–339`) | `exists_upperTriangularOp_isLowerSemiWeyl_of_sufficient`, `lowerSemiWeyl_necessity_of_exists_upperTriangularOp`, `lowerSemiWeyl_completion_implications` (`Weylness.lean`) |
| Corollary 2.12 (`main.tex:348–366`) | `iInter_lowerSemiWeylSpectrum_enclosure` (`Weylness.lean`) |
| Theorem 2.14 (`main.tex:374–382`) | `exists_upperTriangularOp2_isLowerSemiWeyl_of_sufficient`, `lowerSemiWeyl2_necessity_of_exists_upperTriangularOp2`, `lowerSemiWeyl2_completion_implications` (`Weylness.lean`) |
| Corollary 2.15 (`main.tex:383–399`) | `iInter_lowerSemiWeylSpectrum_upperTriangularOp2_enclosure` (`Weylness.lean`) |
| Theorem 2.16 (`main.tex:404–414`) & Remark 2.19 (`main.tex:421–423`) | `exists_upperTriangularOp_isUpperSemiFredholm_of_sufficient`, `upperSemiFredholm_necessity_of_exists_upperTriangularOp`, `upperSemiFredholm_completion_implications` (`SemiFredholmCompletions.lean`) |
| Corollary 2.20 (`main.tex:425–439`) | `iInter_upperSemiFredholmSpectrum_enclosure` (`SemiFredholmCompletions.lean`) |
| Theorem 2.22 (`main.tex:444–452`) | `exists_upperTriangularOp2_isUpperSemiFredholm_of_sufficient`, `upperSemiFredholm2_necessity_of_exists_upperTriangularOp2`, `upperSemiFredholm2_completion_implications` (`SemiFredholmCompletions.lean`) |
| Corollary 2.23 (`main.tex:454–467`) | `iInter_upperSemiFredholmSpectrum_upperTriangularOp2_enclosure` (`SemiFredholmCompletions.lean`) |
| Theorem 2.24 (`main.tex:470–478`) | `exists_upperTriangularOp_isLowerSemiFredholm_of_sufficient`, `lowerSemiFredholm_necessity_of_exists_upperTriangularOp`, `lowerSemiFredholm_completion_implications` (`SemiFredholmCompletions.lean`) |
| Corollary 2.27 (`main.tex:486–499`) | `iInter_lowerSemiFredholmSpectrum_enclosure` (`SemiFredholmCompletions.lean`) |
| Theorem 2.29 (`main.tex:503–511`) | `exists_upperTriangularOp2_isLowerSemiFredholm_of_sufficient`, `lowerSemiFredholm2_necessity_of_exists_upperTriangularOp2`, `lowerSemiFredholm2_completion_implications` (`SemiFredholmCompletions.lean`) |
| Corollary 2.30 (`main.tex:512–524`) | `iInter_lowerSemiFredholmSpectrum_upperTriangularOp2_enclosure` (`SemiFredholmCompletions.lean`) |
| Theorem 2.31 (`main.tex:527–535`) | `exists_upperTriangularOp_isFredholm_of_sufficient`, `fredholm_necessity_of_exists_upperTriangularOp`, `fredholm_completion_implications`, `exists_interval_fredholm_completion_witness` (`Fredholmness.lean`) |
| Corollary 2.34 (`main.tex:551–574`) | `iInter_essentialSpectrum_enclosure` (`Fredholmness.lean`) |
| Theorem 2.36 (`main.tex:581–587`) | `exists_upperTriangularOp2_isFredholm_iff_conditions` (`Fredholmness.lean`) |
| Corollary 2.37 (`main.tex:589–601`) | `iInter_essentialSpectrum_upperTriangularOp2_eq`, `exists_fredholm_completion_lpDoubleShift` (`Fredholmness.lean`) |
| Vacuous boundary-index remarks (`main.tex:143, 340, 415, 479, 536`) | Captured directly by strict inequalities `0 < s.val`, `s.val + 1 < n`, `s < j`, and `k < s` on `Fin n` |
