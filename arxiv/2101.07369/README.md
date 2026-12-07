# The Real Part of the Complementary Error Function (`arXiv:2101.07369`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of Yossi Lonke's preprint *The real part of the complementary error function*, proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on top of `Mathlib`, `TauCeti`, and `PaperLib.Analysis.SpecialFunctions.ComplexErfc`.

## Formalization Notes

See [Formalization Notes](#formalization-notes) for a brief note on a minor proof-text sign slip in `main.tex:70` ("non-negative" for "non-positive" on $S$, immediately self-corrected in line 75 via $\mathrm{erf}(-z) = -\mathrm{erf}(z)$). The main Proposition and the rest of the proof are completely unaffected.

### Minor proof-text sign slip on $\mathrm{Re}(\mathrm{erf}(z))$ in $S$

- **Location:** Proof of Proposition (`main.tex:70`, `arXiv:2101.07369v1`).
- **Source text:** To prove $\mathrm{Re}(\mathrm{erfc}(z)) \ge 1$ on $S$, the proof states: *"It clearly suffices to show that $\mathrm{erf}(z) = 1 - \mathrm{erfc}(z)$ has a non-negative real part in $S$."*
- **Formalization note:** Since $\mathrm{erfc}(z) = 1 - \mathrm{erf}(z)$, the condition $\mathrm{Re}(\mathrm{erfc}(z)) \ge 1$ on $S$ is equivalent to $\mathrm{Re}(\mathrm{erf}(z)) \le 0$ ("non-positive", not "non-negative") on $S$. Indeed, at $z = -1 \in S$, $\mathrm{Re}(\mathrm{erf}(-1)) = -\mathrm{erf}(1) < 0$, formalized under standard Lean axioms in `Papers.arxiv_2101_07369.re_erf_neg_one_lt_zero`.
- **Repair:** The intended sign $\mathrm{Re}(\mathrm{erf}(z)) \le 0$ on $S$ is formalized in `Papers.arxiv_2101_07369.re_erf_nonpos_of_mem_erfcNonnegReSector`. The source proof itself immediately applies oddness $\mathrm{erf}(-z) = -\mathrm{erf}(z)$ in line 75 to pass to the correct equivalent goal $\mathrm{Re}(\mathrm{erf}(z)) \ge 0$ on $T = -S$, so the Proposition and all subsequent arguments are unaffected.

## Source & Attribution

- **Title:** The real part of the complementary error function
- **Author:** Yossi Lonke (Independent Research, Tel-Aviv, Israel; ORCID `0000-0001-7493-5085`)
- **Copyright:** Copyright © 2021 Yossi Lonke (retained under the source license)
- **Source:** [https://arxiv.org/abs/2101.07369](https://arxiv.org/abs/2101.07369) (`arXiv:2101.07369`, `math.FA`, dated 2021-01-14; staged LaTeX source `main.tex`)
- **Source Paper License:** Creative Commons Attribution 4.0 International (CC BY 4.0), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties:** The source work and its contents are provided without warranties of any kind (see Section 5 of CC BY 4.0 at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice:** This Lean 4 formalization (`Papers/arxiv_2101_07369.lean`, `Papers/arxiv_2101_07369/*.lean`, `PaperLib/Analysis/SpecialFunctions/ComplexErfc.lean`, and `README.md`) is an AI-generated adaptation translating and formally verifying the mathematical statements and proofs of the source preprint in Lean 4. No endorsement by or affiliation with the original author or copyright holder is implied.

## Mathematical Summary

The formalization establishes Lonke's main theorem:

- On the closed angular sector $S = \{0\} \cup \{z \in \mathbb{C} : |\mathrm{Arg}\, z| \ge 3\pi/4\}$ (`Papers.arxiv_2101_07369.erfcNonnegReSector`), the complementary error function satisfies
  $$\mathrm{Re}\bigl(\mathrm{erfc}(z)\bigr) \ge 1,$$
  with equality if and only if $z = 0$ (`Papers.arxiv_2101_07369.one_le_re_erfc_of_mem_erfcNonnegReSector`, `Papers.arxiv_2101_07369.re_erfc_eq_one_iff_of_mem_erfcNonnegReSector`).
- For every nonzero $z$ satisfying $|\mathrm{Arg}\, z| \ge 3\pi/4$, strict inequality $\mathrm{Re}(\mathrm{erfc}(z)) > 1$ holds (`Papers.arxiv_2101_07369.one_lt_re_erfc_of_three_pi_div_four_le_abs_arg`), and in particular $\mathrm{erfc}$ has no zeros in $S$ (`Papers.arxiv_2101_07369.erfc_ne_zero_of_mem_erfcNonnegReSector`), strengthening Theorem 1 of Elbert and Laforgia (2008).

The proof proceeds faithfully through every step of the preprint:

1. Defining `Complex.erfc z = 1 - Complex.erf z`, proving Schwarz reflection, path and improper half-line integral representations, and proving Strand's (1965) right-half-plane modulus estimate (`Complex.norm_erfc_lt_strand`) from first principles via the improper half-line integral (`PaperLib.Analysis.SpecialFunctions.ComplexErfc`).
2. Characterizing the reflected sector $T = -S = \{z \in \mathbb{C} : |\mathrm{Arg}\, z| \le \pi/4\}$ via $|\mathrm{Im}\, z| \le \mathrm{Re}\, z$ (`Papers/arxiv_2101_07369/Sector.lean`), handling the origin explicitly alongside Mathlib's convention `Complex.arg 0 = 0`.
3. Discharging the region $\mathrm{Re}\, z > \sqrt{2/\pi}$ using Strand's estimate, and decomposing $\mathrm{Re}(\mathrm{erf}(z))$ for $0 \le \mathrm{Im}\, z \le \mathrm{Re}\, z \le \sqrt{2/\pi}$ along the hyperbolic contour from $0$ to $a = \sqrt{x^2 - y^2}$ and $t \mapsto t + i\sqrt{t^2 - a^2}$ on $[a, x]$, where the oscillatory phase $2t\sqrt{t^2 - a^2}$ remains in $[0, 4/\pi] \subset [0, \pi/2)$ (`Papers/arxiv_2101_07369/RealPartBound.lean`).

## Module Correspondence

| Source location (`main.tex`) | Module | Key Lean declarations |
|:--- |:--- |:--- |
| `\eqref{eq:erfc}` (lines 55–57), `\eqref{eq:erf}` (lines 70–74), `\eqref{strand}` (lines 77–82) | `PaperLib.Analysis.SpecialFunctions.ComplexErfc` | `Complex.erfc`, `Complex.erfc_eq_integral_Ioi`, `Complex.erf_eq_integral_segment`, `Complex.erf_conj`, `Complex.norm_erfc_lt_strand`, `Complex.re_erf_pos_of_re_gt_sqrt_two_div_pi` |
| Lines 58–60, 67, 75–76 ($S$, $T = -S$) | `Papers.arxiv_2101_07369.Sector` | `Papers.arxiv_2101_07369.erfcNonnegReSector`, `Papers.arxiv_2101_07369.erfNonnegReSector`, `Papers.arxiv_2101_07369.mem_erfNonnegReSector_iff`, `Papers.arxiv_2101_07369.mem_erfcNonnegReSector_iff`, `Papers.arxiv_2101_07369.neg_erfcNonnegReSector_eq` |
| Proposition (``, lines 63–70), `\eqref{eq:gammaPath}`, `\eqref{easyPart}`, `\eqref{realPart}`, Remark (lines 84–118) | `Papers.arxiv_2101_07369.RealPartBound` | `Papers.arxiv_2101_07369.erfHyperbolaParam`, `Papers.arxiv_2101_07369.erfHyperbolaRealIntegrand`, `Papers.arxiv_2101_07369.integral_easyPart`, `Papers.arxiv_2101_07369.re_erf_eq_easyPart_add_realPart`, `Papers.arxiv_2101_07369.re_erf_diag_eq`, `Papers.arxiv_2101_07369.re_erf_nonpos_of_mem_erfcNonnegReSector`, `Papers.arxiv_2101_07369.one_le_re_erfc_of_mem_erfcNonnegReSector`, `Papers.arxiv_2101_07369.re_erfc_eq_one_iff_of_mem_erfcNonnegReSector`, `Papers.arxiv_2101_07369.one_lt_re_erfc_of_three_pi_div_four_le_abs_arg`, `Papers.arxiv_2101_07369.erfc_ne_zero_of_mem_erfcNonnegReSector`, `Papers.arxiv_2101_07369.re_erf_neg_one_lt_zero` |

## Verification

- Target umbrella: `Papers.arxiv_2101_07369` (plus reusable foundation `PaperLib.Analysis.SpecialFunctions.ComplexErfc`).
- Scoped `lake build`, `lake exe runLinter --no-build`, `lake exe module-system`, and `lake exe axioms --module` verify zero `sorry`s, zero linter warnings, and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
