# Alternative Proofs of Shafer's Inequality for Inverse Hyperbolic Tangent (`arXiv:2103.14037v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yogesh J. Bagul and Ramkrishna M. Dhaigude, *Alternative proofs of Shafer's inequality for inverse hyperbolic tangent*, `arXiv:2103.14037v2` (published in *J. Math. Inequal.*, 16(3), 2022, 909–913).

## Formalization Notes

No mathematical discrepancies were identified in the compiled statements or proofs of `main.tex` (`arXiv:2103.14037v2`).

Note that Section 1 of `main.tex` explicitly corrects a denominator misprint in an earlier paper by L. Zhu (*J. Math. Inequal.*, 2(4), 2008, 571–574), replacing $t^4 \cosh^2 t$ with $B(t) = t^2 \sinh^2 t$; this correction is part of the source paper itself and is formalized in `Papers/arxiv_2103_14037/Basic.lean` (`zhuDenom_ne_mistaken`) and `Papers/arxiv_2103_14037/PowerSeriesProof.lean`.

## Source & Attribution

- **Title**: *Alternative proofs of Shafer's inequality for inverse hyperbolic tangent*
- **Author(s)**: Yogesh J. Bagul, Ramkrishna M. Dhaigude
- **Copyright**: Copyright © 2021 Yogesh J. Bagul, Ramkrishna M. Dhaigude (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.14037 (`arXiv:2103.14037v2`); DOI: https://doi.org/10.7153/jmi-2022-16-61; *J. Math. Inequal.*, 16(3), 2022, 909–913
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled statements and all three proofs from `main.tex` (`arXiv:2103.14037v2`) are formalized in Lean 4 and verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

1. **Corrected power series ratio monotonicity proof (Section 1)**: formalizes Lemma 1 (``) via `PaperLib.Analysis.MonotoneRatio.BiernackiKrzyz`, corrects the denominator of $I(t) = A(t)/B(t)$ to $B(t) = t^2 \sinh^2 t$, establishes the power series expansions $A(t) = \sum_{n=1}^\infty a_n t^{2n+2}$ and $B(t) = \sum_{n=1}^\infty b_n t^{2n+2}$, proves monotonicity of $a_n / b_n = 1 + 2 c_n$, and deduces Theorem 1 (``, ``).
2. **First simple calculus proof (Section 2)**: establishes positivity of $f(t) = 12 \sinh^2 t + 2 t^2 \sinh^2 t - 9 t \sinh t \cosh t - 3 t^2 = 5 B(t) - 3 A(t)$ on $(0, \infty)$ by differentiating four times to $f^{(4)}(t) = 16 t^2 \sinh^2 t + 16 t \cosh t (t \cosh t - \sinh t) > 0$.
3. **Second simple calculus proof (Section 2)**: proves $I'(t) = -\frac{1}{4 t^3 \sinh^3 t} i(t)$, expands $i(t) = \sum_{n=4}^\infty \frac{d_n}{(2n+1)!} t^{2n+1}$ with $d_n = 3^{2n+1}(2n - 7) + 64 n^3 + 48 n^2 + 2 n + 21 > 0$, proves $H(x)$ is strictly decreasing on $(0, \sqrt{15}/4)$, and evaluates $H(0^+) = 80 / 3$.

## Module Structure

- `Papers/arxiv_2103_14037.lean`: top-level module re-exporting all formalization modules.
- `Papers/arxiv_2103_14037/Basic.lean`: definitions of $H(x)$ (`zhuH`), $A(t)$ (`zhuNumer`), corrected $B(t) = t^2 \sinh^2 t$ (`zhuDenom`), $I(t) = A(t)/B(t)$ (`zhuQuot`), the identity $H(\tanh t) = 16 I(t)$, and equivalence with Shafer's inequality on $(0, \sqrt{15}/4)$.
- `Papers/arxiv_2103_14037/PowerSeriesProof.lean`: Lemma 1 (`strictMonoOn_tsum_pow_div_of_strictMono`, `strictAntiOn_tsum_pow_div_of_strictAnti`), power series expansions of $A(t)$ and $B(t)$, ratio monotonicity, right-hand limits $I(0^+) = 5/3$ and $H(0^+) = 80/3$, and `shafer_artanh_ineq_of_powerSeries`.
- `Papers/arxiv_2103_14037/CalculusProofs.lean`: the fourth-derivative proof (`shafer_artanh_ineq_of_fourthDeriv`), the derivative power series proof (`shafer_artanh_ineq_of_derivativeSeries`), the main theorem `shafer_artanh_ineq`, and the evaluation `shafer_artanh_ineq_half` at $x = 1/2$.
