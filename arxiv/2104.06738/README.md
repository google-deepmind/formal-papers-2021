# `arxiv-2104.06738`: A Characterisation of $L_1$-Preduals in Terms of Extending Lipschitz Maps

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of:

> Abraham Rueda Zoca, *A characterisation of $L_1$-preduals in terms of extending Lipschitz maps*,
> `main.tex` (`arXiv:2104.06738v1`).

## Source & Attribution

- **Title**: *A characterisation of $L_1$-preduals in terms of extending Lipschitz maps*
- **Author(s)**: Abraham Rueda Zoca
- **Copyright**: Copyright © 2021 Abraham Rueda Zoca (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.06738 (`arXiv:2104.06738v1`; published version: *Journal of Functional Analysis*, DOI: https://doi.org/10.1016/j.jfa.2021.109221)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture Overview

The formalization separates general mathematical foundations (`PaperLib/`) from the paper-specific definitions, bridges, witnesses, fixed-$\varepsilon$ counterexamples, extension implications, and main characterization theorems (`Papers/arxiv_2104_06738/`).

### Shared Mathematical Foundations (`PaperLib/`)

* **`PaperLib/Topology/MetricSpace/LipschitzSeminorm.lean`**: global Lipschitz predicate `Metric.IsLipschitz`, optimal real Lipschitz seminorm `Metric.lipschitzSeminorm` (totalized cleanly to `0` off Lipschitz maps), algebraic/convexity bounds, and sharp McShane–Whitney extension (`Metric.IsLipschitz.exists_extension_lipschitzSeminorm_eq`).
* **`PaperLib/Topology/MetricSpace/BiLipschitzDistortion.lean`**: scale-invariant metric bi-Lipschitz distortion `Metric.IsBiLipschitzDistortion` and its calculus.
* **`PaperLib/Analysis/LipschitzFree/{LipZero,Basic,CompactMap}.lean`**: the pointed Lipschitz Banach space `LipZeroMap M o X`, the Lipschitz-free space `LipschitzFree M o`, universal linearization `LipschitzFree.liftEquiv`, subspace isometry `LipschitzFree.mapSubtype`, nonlinear Lipschitz compact maps `Metric.IsLipschitzCompact`, and the Jiménez-Vargas–Sepulcre–Villegas-Vallecillos linearization equivalence `LipschitzFree.isLipschitzCompact_iff_isCompactOperator_lift`.
* **`PaperLib/Analysis/Normed/L1Predual/{LocallyComplemented,FourBall,Basic,Lindenstrauss}.lean`**: locally complemented submodules `PaperLib.Analysis.Normed.L1Predual.IsLocallyComplemented`, the Dixmier projection `PaperLib.Analysis.Normed.L1Predual.dixmierProj`, local reflexivity placement of `E` in `E**`, the $4$-ball intersection property `PaperLib.Analysis.Normed.L1Predual.HasFourBallIntersectionProperty`, `PaperLib.Analysis.Normed.L1Predual.evalLpInftyLi`, the $L_1$-predual predicate `PaperLib.Analysis.Normed.L1Predual.IsL1Predual`, and Lindenstrauss's characterization `PaperLib.Analysis.Normed.L1Predual.lindenstrauss_isL1Predual_tfae` (Theorem 6.1) together with its consequences `IsLocallyComplemented.isL1Predual` and `IsL1Predual.of_doubleDual`.

### Paper Modules (`Papers/arxiv_2104_06738/`)

* **`Papers/arxiv_2104_06738/Defs.lean`**: the six nonlinear and Lipschitz-free extension predicates (`HasLipschitzCompactExtension`, `HasLipschitzCompactToLipExtension`, `HasFreeCompactExtension`, `HasEpsilonFiniteExtensionProperty`, `HasAlmostFiniteExtensionProperty`, `HasZeroFiniteFourPointExtensionProperty`) and their definitional unfolding lemmas.
* **`Papers/arxiv_2104_06738/BridgesAndWitnesses.lean`**: constant-shift, finite-domain, and isometric helpers for `Metric.IsLipschitz` and `Metric.lipschitzSeminorm`, elementary bridges (`(2) ⇒ (2') ⇒ (4)` and `(5) ⇒ (6)`), domain-universe transfers, and `[Nontrivial]` positive witnesses on `ℝ` and negative witnesses on `EuclideanSpace ℝ (Fin 2)` (proved under standard Lean axioms).
* **`Papers/arxiv_2104_06738/ErrataCounterexample.lean`**: counterexamples on $\ell_1^3(\mathbb{R})$ (`PiLp 1 (fun _ : Fin 3 ↦ ℝ)`) and universal existential-$\varepsilon$ refutations (proved under standard Lean axioms) refuting the literal fixed-$\varepsilon$ statements of Proposition 3.2 and Theorem 3.4 at $\varepsilon = 2$.
* **`Papers/arxiv_2104_06738/ExtensionProps.lean`**: 1-to-1 recalls of Lemma 2.1 and bidual descent, `(1) ⇒ (3)` and `(2) ⇔ (3)` via `LipschitzFree`, `(1) ⇒ (2)`, Dixmier-projection bidual operator descent (Remark 3.3, under standard Lean axioms), and `(6) ⇒ (1)` via `HasFourBallIntersectionProperty` and `evalLpInftyLi`.
* **`Papers/arxiv_2104_06738/BidualAndCharacterization.lean`**: bidual descent `(4) ⇒ (5)` via the Principle of Local Reflexivity and weak-star compactness (`WeakDual.isCompact_closedBall`, under standard Lean axioms), sufficiency of `HasAlmostFiniteExtensionProperty` for `IsL1Predual` (repaired Theorem 3.4), the seven-way equivalence `Papers.arxiv_2104_06738.l1Predual_lipschitz_tfae`, pairwise characterizations, $(1+\varepsilon)$-bi-Lipschitz / Banach–Mazur distance-`1` stability corollaries (Corollary 3.7), and joint witnesses.

## Source-to-Lean Correspondence

| Source (`main.tex`) | Lean Declaration(s) | Module / Status |
| :--- | :--- | :--- |
| Section 2 (`L181–218`) | `Metric.lipschitzSeminorm`, `LipZeroMap`, `LipschitzFree`, `Metric.IsLipschitzCompact`, `PaperLib.Analysis.Normed.L1Predual.IsLocallyComplemented`, `Papers.arxiv_2104_06738.isLipschitz_add_const`, `Papers.arxiv_2104_06738.isLipschitz_of_finite` | `PaperLib/` + `BridgesAndWitnesses.lean` |
| Lemma 2.1 (`L220–230`) | `Papers.arxiv_2104_06738.isL1Predual_of_isLocallyComplemented`, `Papers.arxiv_2104_06738.isL1Predual_of_doubleDual` | `ExtensionProps.lean` (1-to-1 recalls of `Lindenstrauss.lean`) |
| Theorem 3.1 (`L237–250`) | `Papers.arxiv_2104_06738.isL1Predual_hasFreeCompactExtension`, `Papers.arxiv_2104_06738.HasFreeCompactExtension.hasLipschitzCompactExtension`, `Papers.arxiv_2104_06738.isL1Predual_hasLipschitzCompactExtension` | `ExtensionProps.lean` |
| Section 3, Def. $\varepsilon$-finite ext. (`L252`) | `Papers.arxiv_2104_06738.HasEpsilonFiniteExtensionProperty`, `Papers.arxiv_2104_06738.HasAlmostFiniteExtensionProperty`, `Papers.arxiv_2104_06738.HasZeroFiniteFourPointExtensionProperty` | `Defs.lean` |
| Proposition 3.2 (`L258–281`) | Repaired: `Papers.arxiv_2104_06738.HasAlmostFiniteExtensionProperty.hasEpsilonFiniteExtensionProperty_doubleDual_zero`; Counterexamples: `Papers.arxiv_2104_06738.erratum_prop_bidual_fixed_epsilon_counterexample`, `Papers.arxiv_2104_06738.not_prop_bidual_existential_epsilon` | `BidualAndCharacterization.lean`, `ErrataCounterexample.lean` (see `## Formalization Notes`) |
| Remark 3.3 (`L283–289`) | `Papers.arxiv_2104_06738.isL1Predual_iff_hasDoubleDualOperatorExtension`, `Papers.arxiv_2104_06738.hasDoubleDualOperatorExtension_of_doubleDual`, `Papers.arxiv_2104_06738.hasDoubleDualOperatorExtension_isL1Predual_doubleDual`, `Papers.arxiv_2104_06738.hasDoubleDualOperatorExtension_isL1Predual`, `Papers.arxiv_2104_06738.hasDoubleDualOperatorExtension_doubleDual_iff` | `ExtensionProps.lean` |
| Theorem 3.4 (`L293–305`) | Repaired: `Papers.arxiv_2104_06738.HasAlmostFiniteExtensionProperty.isL1Predual`; Counterexamples: `Papers.arxiv_2104_06738.erratum_theo_condinece_fixed_epsilon_counterexample`, `Papers.arxiv_2104_06738.not_theo_condinece_existential_epsilon` | `BidualAndCharacterization.lean`, `ErrataCounterexample.lean` (see `## Formalization Notes`) |
| Theorem 3.5 (`L309–329`) | `Papers.arxiv_2104_06738.l1Predual_lipschitz_tfae` and `Papers.arxiv_2104_06738.isL1Predual_iff_*` (6 pairwise equivalences) | `BidualAndCharacterization.lean` |
| Corollary 3.7 (`L343–351`) | `Papers.arxiv_2104_06738.isL1Predual_of_forall_equiv_lipschitzSeminorm_mul_le`, `Papers.arxiv_2104_06738.isL1Predual_of_forall_isBiLipschitzDistortion`, `Papers.arxiv_2104_06738.isL1Predual_of_banachMazurDist_eq_one` (and `_iff_` forms) | `BidualAndCharacterization.lean` |

## Formalization Notes

### 1. Proposition 3.2 — Fixed-$\varepsilon$ vs. Almost-Finite Extension Hypothesis

* **Source location**: `main.tex:252,258–260` (`arXiv:2104.06738v1`):
  > "Let $X$ be a Banach space with the $\varepsilon$-finite extension property. Then $X^{**}$ has the $0$-finite extension property."
* **Statement discrepancy**: Line 252 defines the $\varepsilon$-finite extension property for a fixed parameter $\varepsilon$, whereas the proof at lines 263 and 271 constructs a net over pairs $(\varepsilon, F)$ for all $\varepsilon > 0$ (matching item `(4)` of Theorem 3.5 at line 320, `HasAlmostFiniteExtensionProperty`).
* **Counterexample**: Fix $\varepsilon = 2$ and take the real Banach space $X = \ell_1^3(\mathbb{R})$ (`PiLp 1 (fun _ : Fin 3 ↦ ℝ)`). Extending each of the three coordinates via sharp McShane–Whitney extension and summing shows that $\ell_1^3(\mathbb{R})$ satisfies `HasEpsilonFiniteExtensionProperty.{0, v} _ 2`. Yet its bidual fails the $4$-to-$5$-point $0$-finite extension property (and hence fails the $0$-finite extension property) on the five-point configuration $M_0 = \{m_0, m_1, m_2, m_3, m_4\} \subseteq (\mathbb{R}^3, \|\cdot\|_\infty)$ consisting of the four alternating cube vertices $m_0 = (1,-1,-1)$, $m_1 = (-1,1,-1)$, $m_2 = (-1,-1,1)$, $m_3 = (1,1,1)$ and center $m_4 = (0,0,0)$.
* **Lean refutations and sharp repair**:
  * Counterexamples (standard Lean axioms): `Papers.arxiv_2104_06738.piLp_one_fin3_hasEpsilonFiniteExtensionProperty_two`, `Papers.arxiv_2104_06738.piLp_one_fin3_doubleDual_not_hasZeroFiniteFourPointExtensionProperty`, `Papers.arxiv_2104_06738.piLp_one_fin3_doubleDual_not_hasEpsilonFiniteExtensionProperty_zero`, `Papers.arxiv_2104_06738.erratum_prop_bidual_fixed_epsilon_counterexample`, and `Papers.arxiv_2104_06738.not_prop_bidual_existential_epsilon`.
  * Sharp repair (standard Lean axioms): `Papers.arxiv_2104_06738.HasAlmostFiniteExtensionProperty.hasEpsilonFiniteExtensionProperty_doubleDual_zero` replaces the fixed-$\varepsilon$ premise with `HasAlmostFiniteExtensionProperty.{u, v} X` ($\forall \varepsilon > 0$), matching the compactness argument in `main.tex:263–281`.

### 2. Theorem 3.4 — Fixed-$\varepsilon$ vs. Almost-Finite Extension Hypothesis

* **Source location**: `main.tex:293–295` (`arXiv:2104.06738v1`):
  > "Let $X$ be a Banach space with the $\varepsilon$-finite extension property. Then $X$ is an $L_1$-predual."
* **Counterexample**: Again taking $\varepsilon = 2$ and $X = \ell_1^3(\mathbb{R})$, $X$ satisfies the fixed-$2$-finite extension property, while its strong dual $\ell_\infty^3(\mathbb{R})$ contains four unit-norm sign functionals $\phi_0, \phi_1, \phi_2, \phi_3$ with $\sum_{i=0}^3 \phi_i = 0$ and $\|\phi_i \pm \phi_j\| = 2$ for $i \neq j$; under any linear isometry into $L_1(\mu)$, the identity $2(|x| + |y|) - |x + y| - |x - y| = 2\min(|x|, |y|)$ forces pairwise a.e.-disjoint supports, contradicting $\sum_{i=0}^3 e(\phi_i) = 0$ and $\|e(\phi_0)\|_{L_1} = 1$.
* **Lean refutations and sharp repair**:
  * Counterexamples (standard Lean axioms): `Papers.arxiv_2104_06738.piLp_one_fin3_hasEpsilonFiniteExtensionProperty_two`, `Papers.arxiv_2104_06738.piLp_one_fin3_not_isL1Predual`, `Papers.arxiv_2104_06738.erratum_theo_condinece_fixed_epsilon_counterexample`, and `Papers.arxiv_2104_06738.not_theo_condinece_existential_epsilon`.
  * Sharp repair and downstream completeness: `Papers.arxiv_2104_06738.HasAlmostFiniteExtensionProperty.isL1Predual` proves `IsL1Predual X` from `HasAlmostFiniteExtensionProperty.{u, v} X` (without requiring `[CompleteSpace X]`), and all downstream theorems (`Papers.arxiv_2104_06738.l1Predual_lipschitz_tfae`, its six pairwise equivalences, and the stability corollaries) hold in full under `HasAlmostFiniteExtensionProperty`.
