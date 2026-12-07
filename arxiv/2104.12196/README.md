# Formalization of `arXiv:2104.12196` (Labib Haddad)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Labib Haddad's French-language paper *Des critères de transcendance inspirés par un texte de Kolberg daté de 1962. II* (`arXiv:2104.12196`, `main.tex`).

## Source & Attribution

- **Title**: *Des critères de transcendance inspirés par un texte de Kolberg daté de 1962. II*
- **Author(s)**: Labib Haddad
- **Copyright**: Copyright © 2021 Labib Haddad (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.12196 (`arXiv:2104.12196v1`); arXiv math.NT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Formalizes 100% of the compiled mathematical definitions, constructions, lemmas, propositions, examples, and theorems in `main.tex` (`arXiv:2104.12196`), translated from the original French text into English Lean 4 identifiers and docstrings. Two literal statement discrepancies in intermediate criteria (`main.tex:186` and `main.tex:328–330`) are witnessed by explicit counterexamples and proved in sharply repaired form under [Formalization Notes](#formalization-notes).

## Module Architecture

| Module | Mathematical Contents |
| :--- | :--- |
| [`Papers/arxiv_2104_12196.lean`](Papers/arxiv_2104_12196/) | Root export umbrella re-exporting all eight modules |
| [`Criterion.lean`](Papers/arxiv_2104_12196/Criterion.lean) | Lindemann's theorem for $x = t e^{-t}$, rational powers of algebraic numbers, `RatFunc.eval` at transcendental points, exceptional set $E(g)$, repaired rational-function criterion, and Note 1 counterexamples |
| [`AssociatedSeq.lean`](Papers/arxiv_2104_12196/AssociatedSeq.lean) | Reciprocal triangular transforms `associatedToOrigSeq` / `origToAssociatedSeq`, `origAssociatedLinearEquiv`, and formal EGF substitution $H(X e^{-X}) = G(X)$ |
| [`AssociatedSeries.lean`](Papers/arxiv_2104_12196/AssociatedSeries.lean) | Complex Cayley tree function $T(x)$, star-convex `kolbergDomain`, left inverse $T(t e^{-t}) = t$, branch identity $(t e^{-t})^y = t^y e^{-y t}$, and analytic associated-series bridge |
| [`RatFuncTwoVar.lean`](Papers/arxiv_2104_12196/RatFuncTwoVar.lean) | Two-variable rational functions $\overline{\mathbb{Q}}(y)(t)$, coefficient pole sets, specialization homomorphisms, `RatFunc.deriv` analyticity (`hasDerivAt_ratFunc_eval`), continuity, and ODE specialization |
| [`Quartets.lean`](Papers/arxiv_2104_12196/Quartets.lean) | `Quartet`, `(1k)`–`(8k)`, `shift` and linear combinations, analytic ODE uniqueness `analytic_ode_five_k_unique`, `FertileQuartet`, repaired `kolbergization_criterion`, non-vacuity `unitFertileQuartet`, and Note 2 counterexamples |
| [`KolbergQuartet.lean`](Papers/arxiv_2104_12196/KolbergQuartet.lean) | Kolberg's quartet $\mathcal{K}$ (`kolbergQuartet`), Abel-binomial identity $H_1(x, y) = y^{-1} e^{y T(x)}$, rational factors `kolbergR`, exact pole characterization, and `kolbergFertileQuartet` |
| [`KolbergTheorem.lean`](Papers/arxiv_2104_12196/KolbergTheorem.lean) | Linear-combination theorem `kolberg_linearComb_transcendental`, Kolberg's 1962 theorem `kolberg_theorem` (covering $r \ne 0$ and $r = 0$), and Haddad's `haddad_example` |
| [`Illustration.lean`](Papers/arxiv_2104_12196/Illustration.lean) | Explicit reciprocity formulas $u_0 \dots u_7$, Haddad's fertile quartet $\mathcal{K}^\sharp$ (`haddadSharpFertileQuartet`), linear-combination theorem, and *Théorème dièse* (`haddad_diesis_theorem`, `haddad_diesis_theorem_at_zero`) |

## Source Correspondence (French Labels to Lean Declarations)

| Original French Label (`main.tex`) | Lean Declaration(s) |
| :--- | :--- |
| *Théorème* (Kolberg 1962, lines 141–142) | `kolberg_theorem_summable`, `kolberg_theorem` |
| *Exemple* (Haddad, lines 148–159) | `haddad_example_summable`, `haddad_example` |
| *Le théorème de Lindemann* (lines 176–178) | `complex_transcendental_mul_exp_neg_of_isAlgebraic`, `complex_transcendental_of_mul_exp_neg_isAlgebraic`, `real_transcendental_mul_exp_neg_of_isAlgebraic`, `real_transcendental_of_mul_exp_neg_isAlgebraic`, `real_transcendental_neg_lambertW_neg` |
| *Le critère de transcendance* (lines 182–186) | `monomialExceptionalSet`, `complex_transcendental_cpow_mul_eval`, `real_transcendental_rpow_mul_eval` (+ Note 1 counterexamples in [Formalization Notes](#formalization-notes)) |
| *La notion de série associée* (lines 195–213) | `associatedToOrigSeq`, `origToAssociatedSeq`, `origAssociatedLinearEquiv`, `subst_mulExpNegSeries_egf_associated`, `tsum_egf_mul_exp_neg_eq_of_associated`, `tsum_egf_eq_apply_treeSeries` |
| *Les quatuors*, `(1k)`–`(8k)` (lines 219–288) | `Quartet`, `Quartet.ofH`, `Quartet.rel1`, `Quartet.rel2`, `Quartet.rel3`, `Quartet.rel4`, `Quartet.rel5`, `Quartet.rel6`, `Quartet.rel7`, `Quartet.rel8` |
| *Opérations sur les quatuors* (lines 294–297) | `Quartet.shift`, `Quartet.smul`, `Quartet.add`, `Quartet.zero`, `Quartet.linearComb` |
| *Le quatuor de Kolberg* (lines 304–307) | `kolbergDomainY`, `kolbergTerm`, `kolbergH`, `kolbergQuartet`, `kolbergH_one` |
| *Description de la kolbergisation* & *Remarque* (lines 310–350) | `FertileQuartet`, `FertileQuartet.poleSet`, `FertileQuartet.shift`, `FertileQuartet.linearComb`, `kolbergization_criterion`, `kolbergFertileQuartet`, `kolberg_linearComb_transcendental` (+ Note 2 counterexamples in [Formalization Notes](#formalization-notes)) |
| *Illustration — Un exemple de kolbergisation* (lines 351–410) | `haddadSharpV`, `haddadSharpU`, `hasSum_haddadSharpV_egf`, `associatedToOrigSeq_haddadSharpV`, `haddadSharpU_zero`–`haddadSharpU_seven`, `haddadSharpQuartet`, `haddadSharpG_zero`, `haddadSharpF_zero`, `haddadSharpFertileQuartet`, `haddad_sharp_linearComb_transcendental` |
| *Théorème dièse* (lines 420–421) | `haddad_diesis_summable`, `haddad_diesis_theorem`, `haddad_diesis_theorem_at_zero` |

## Formalization Notes

- **Display misprint at `main.tex:398–399`**: The displayed formulas for $H_0(x, y)$ and $K_0(x, y)$ print `2n^2 n`, omitting the minus sign present in the recurrence formula `2n^2 - n` (`main.tex:375`) and general $K_k(x, y)$ formula (`main.tex:401`). The formalization (`haddadSharpU`, `haddadSharpTerm`) follows `2 * n ^ 2 - n`.
- **Origin term at $r = 0$ in *Théorème dièse* (`main.tex:420–421`)**: The statement allows $r = 0$ while starting the sum at $n = 0$, where $(r^2 + 2nr + 2n^2 - n)(n + r)^{n - a}$ produces $0 \cdot 0^{-a}$ at $n = 0$. To avoid the $0^{-a}$ singularity cleanly, `haddad_diesis_theorem` covers $r \ne 0, -1, -2, \dots$ and `haddad_diesis_theorem_at_zero` covers $r = 0$ with $n \ge 1$ (`if n = 0 then 0 else ...`, which also equals Lean's totalized $n = 0$ value $0$).
- **Prose conclusion (`main.tex:428`)**: *Pour conclure* is open-ended mathematical commentary with no formalizable claim.
- **Part I formula correction (`main.tex:212, 446`)**: Lines 212 and 446 of `main.tex` record a correction to Part I (`arXiv:2103.13307v1`, replacing $(-n)^{n-m}$ by $(-m)^{n-m}$ in the inverse reciprocity formula); line 206 of `main.tex` already states the corrected formula with $(-m)^{n-m}$, which matches `Papers.arxiv_2104_12196.origToAssociatedSeq`.

The subsections below record the two literal statement discrepancies in `main.tex` (`arXiv:2104.12196`), together with their Lean 4 counterexample witnesses and sharply repaired theorems under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

### 1. Rational-Function Transcendence Criterion (`main.tex:186`, `arXiv:2104.12196`)

**Source statement** (*Le critère de transcendance*, `main.tex:186`):
> *Soit $g(s)$ une fraction rationnelle en $s$ dont les coefficients sont des nombres algébriques.
> On désigne par $E$ l'ensemble (exceptionnel) des nombres entiers $n \in \mathbb{Z}$ pour lesquels
> la fraction rationnelle $s^n g(s)$ est constante. On se donne un nombre rationnel
> $r \in \mathbb{Q} \smallsetminus E$. Alors, si $t$ est un nombre transcendant, le nombre
> $t^r g(r)$ l'est également.*

**Statement discrepancies**:
1. **Evaluation variable typo ($g(r)$ vs. $g(t)$)**: Because $g$ has algebraic coefficients and
   $r \in \mathbb{Q}$, $g(r)$ is algebraic, so $t^r g(r)$ need not be transcendental when $r = 0$
   (or when $g(r) = 0$). For instance, taking $g(s) = s + 1 \ne 0$, $r = 0 \notin E(g) = \emptyset$,
   and $t = e$, we obtain $t^0 g(0) = 1 \in \mathbb{Q}$.
2. **Omitted nonvanishing hypothesis ($g \ne 0$)**: When $g = 0$, the exceptional set is
   $E(0) = \mathbb{Z}$ (since $s^n \cdot 0 = 0$ is constant for all $n \in \mathbb{Z}$), so
   $r = 1/2 \in \mathbb{Q} \smallsetminus \mathbb{Z}$ satisfies the stated hypotheses while
   $t^{1/2} g(t) = 0 \in \mathbb{Q}$.

**Formalized counterexamples and sharp repairs** (in `Papers/arxiv_2104_12196/Criterion.lean`):
- `Papers.arxiv_2104_12196.not_transcendental_cpow_mul_eval_ratCast_counterexample` proves the
  existence of $g \ne 0$, $r \in \mathbb{Q} \smallsetminus E(g)$, and transcendental $t \in \mathbb{C}$
  such that $t^r g(r)$ is not transcendental over $\mathbb{Q}$.
- `Papers.arxiv_2104_12196.not_transcendental_cpow_mul_eval_zero_ratFunc_counterexample` proves
  that $g \ne 0$ cannot be omitted even with $g(t)$.
- `Papers.arxiv_2104_12196.complex_transcendental_cpow_mul_eval` and
  `Papers.arxiv_2104_12196.real_transcendental_rpow_mul_eval` formalize the repaired criterion with
  $g \ne 0$ and $t^r g(t)$.

### 2. Kolbergization Linear-Combination Criterion (`main.tex:328–330`, `arXiv:2104.12196`)

**Source statement** (*Description de la kolbergisation*, `main.tex:328–330`):
> *Soient $A_k, k \in I$, des nombres algébriques non tous nuls. On se donne un nombbre
> $r \in \mathbb{Q} \smallsetminus Y(I)$. La combinaison linéaire $L = \sum_{k \in I} A_k K_k(x, r)$
> est un nombre transcendant lorsque $x$ est algébrique non nul !*

**Statement discrepancies**:
1. **Omitted non-exceptionality of the combined rational factor ($g \ne 0$ and $r \notin E(g)$)**:
   The proof at `main.tex:332` writes $L = \sum_k A_k F_k(t, r) = t^r g(t)$ with
   $g(t) = \sum_{k \in I} A_k R_k(t, r)$ and invokes the rational-function criterion, which requires
   $g \ne 0$ and $r \notin E(g)$. For the fertile quartet $\mathcal{K}_{\mathrm{unit}}$ generated by
   $F_1(t, y) = t^y$ ($R_1(t, y) = 1$, $Y(\{1\}) = \emptyset$), taking $I = \{1\}$, $A_1 = 1$,
   $r = 0 \notin Y(\{1\})$, and $x = 1/4$ ($0 < |x| < e^{-1}$) gives $g(t) = 1$ with
   $0 \in E(1) = \{0\}$ and $L = K_1(1/4, 0) = (1/4)^0 \cdot 1 = 1 \in \mathbb{Q}$.
2. **Omitted convergence disk condition ($|x| < 1/e$)**: Unlike *Théorème* (`main.tex:141`),
   *Exemple* (`main.tex:148`), and *Théorème dièse* (`main.tex:420`), the informal statement at
   `main.tex:328–330` omits the radius bound $0 < |x| < 1/e$ needed for the power series $H_k(x, r)$
   and the tree-series inversion $x = T(x) e^{-T(x)}$ to converge; for example, Kolberg's series at
   $x = 1$, $r = 1$, $k = 0$ diverges because $\|(1 + n)^n / n!\| \ge 1$ for all $n \in \mathbb{N}$.

**Formalized counterexamples and sharp repairs** (in `Papers/arxiv_2104_12196/Quartets.lean`):
- `Papers.arxiv_2104_12196.kolbergization_criterion_missing_exceptional_counterexample` refutes the
  literal statement without $r \notin E(g)$ using `unitFertileQuartet` (paired with the non-vacuity
  theorem `Papers.arxiv_2104_12196.unitFertileQuartet_nonvacuity` showing that
  `unitFertileQuartet.K 1 (1 / 4) 1` is transcendental over $\mathbb{Q}$).
- `Papers.arxiv_2104_12196.not_summable_kolberg_series_at_one` proves divergence of Kolberg's
  series at $x = 1$.
- `Papers.arxiv_2104_12196.kolbergization_criterion` and
  `Papers.arxiv_2104_12196.kolbergization_criterion_of_not_mem_poleSet` formalize the sharp
  criterion with explicit hypotheses $g \ne 0$, $r \notin E(g)$, and $\|x\| < e^{-1}$ (and the
  applications to $\mathcal{K}$ and $\mathcal{K}^\sharp$ in `kolberg_linearComb_transcendental` and
  `haddad_sharp_linearComb_transcendental` verify $g \ne 0$ and $r \notin E(g)$ directly).
