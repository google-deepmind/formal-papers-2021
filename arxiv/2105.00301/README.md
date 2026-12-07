# Shrinking Target Theorem for Ergodic Transformations of `[0, 1)` (`arXiv:2105.00301`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization under standard Lean axioms of Shrey Sanadhya,
*"A shrinking target theorem for ergodic transformations of the unit interval"* (`arXiv:2105.00301`,
*Discrete and Continuous Dynamical Systems*, 2022, DOI: `10.3934/dcds.2022042`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Shrey
Sanadhya, *"A shrinking target theorem for ergodic transformations of the unit interval"*
(`arXiv:2105.00301`, *Discrete and Continuous Dynamical Systems*, 2022, DOI:
`10.3934/dcds.2022042`, compiled source `templateSB.tex`).

### 1. Pairwise intersection measure in Section 3 (``, Proposition 3.4)

#### Compiled source statement

In `templateSB.tex` (lines 281–302, `\begin{proposition}`), for an arbitrary
ergodic Lebesgue measure-preserving map $f : [0, 1) \to [0, 1)$, the paper asserts that for all
$j, k \in \mathbb{N}$ with $j < k$:
$$\lambda_2(S \cap V'_j \cap V'_k) = 4\, b'_j\, b'_k,$$
where $S = [0, 1)^2$ and
$$V'_n = \bigcup_{m \in \mathbb{Z}} \{(\alpha, y) \in [0, 1) \times \mathbb{R} : |f^n y - n\alpha - m| \le b'_n\}.$$
In the proof (lines 289–302), the substitution $z_y = f^n y$ is used simultaneously for $n = j$ and
$n = k$ (treating $z_y$ as if the pair $(f^j y, f^k y)$ distributed like $(z, z)$ on $[0, 1)$, which
holds when $f$ is a rotation or translation of $[0, 1)$ by an angle, where $f^k y - f^j y$ is constant
modulo $1$).

#### Discrepancy and compiling counterexample

Because $z_j = f^j y$ and $z_k = f^k y$ depend non-trivially on $y$ for general ergodic
transformations, $\lambda_2(S \cap V'_j \cap V'_k) = 4 b'_j b'_k$ does not hold unconditionally for
arbitrary ergodic Lebesgue measure-preserving maps on $[0, 1)$.

Specifically, for the ergodic Lebesgue measure-preserving doubling map
$f(y) = 2y \bmod 1$ (`doublingIco`), we have $f^2(y) \equiv 2 f(y) \pmod 1$. Whenever
$d_{\mathbb{T}}(\alpha, 2y) \le b'_2 / 2$, both $d_{\mathbb{T}}(\alpha, f(y)) \le b'_1$ and
$d_{\mathbb{T}}(2\alpha, f^2(y)) \le 2 \cdot (b'_2 / 2) = b'_2$ hold automatically. Hence
$$\lambda_2(S \cap V'_1 \cap V'_2) \ge b'_2 > 4\, b'_1\, b'_2$$
for every positive decreasing sequence $\{b'_n\}$ with $b'_1 < 1/16$ and $b'_2 < 1/32$ (such as the
sequence produced by Proposition 3.2).

- **Lean counterexample**: `Papers.arxiv_2105_00301.prop_3_4_counterexample` in
  `Papers/arxiv_2105_00301/AreaAndErrata.lean`.

#### Unconditional repair restoring the proof of Theorem 2.5

Two faithful repairs recover Lemma 3.5 (``) and the rest of Section 3 without
altering the main results (Theorem 2.5 and Corollary 2.6):

1. **General $f$ via 3D phase-shifted coordinates `(x, α, y)`** (`phaseShiftedEvent`,
   `measure_phaseShiftedEvent`, `measure_phaseShiftedEvent_inter`,
   `exists_union_phaseShiftedEvent_measure_ge_fifteen_sixtyfourths`): fixing $y \in [0, 1)$ and
   considering events in $(x, \alpha) \in [0, 1)^2$ where $d_{\mathbb{T}}(x + n\alpha, f^n y) \le r_n$,
   the shear $(x, \alpha) \mapsto (x + j\alpha, x + k\alpha) \pmod 1$ preserves $\lambda_2$ for all
   $j < k$ regardless of $f$. Consequently,
   $$\lambda_2(E_j(y) \cap E_k(y)) = 4\, r_j\, r_k$$
   holds unconditionally for every map $f : [0, 1) \to [0, 1)$ and every $y \in [0, 1)$. Integrating
   over $y \in [0, 1)$ via Fubini gives the lower bound $\ge 15/64 > 1/8$ on the 3D limsup set in
   $(x, \alpha, y)$, which feeds directly into Proposition 3.6 (`prop_3_6_euclidean`, `prop_3_6_circle`),
   Lemma 3.8 (`lem_3_8_euclidean`, `lem_3_8_circle`), and Theorem 2.5
   (`shrinking_target_ergodic_unitInterval`).
2. **Direct 2D identity for interval rotations** (`measure_Vset_inter_rotAlpha`,
   `exists_union_Vset_rotAlpha_measure_gt_one_eighth`): when $f = R_\beta$ is an interval rotation,
   $R_\beta^k y - R_\beta^j y \equiv (k - j)\beta \pmod 1$, so the original $x = 0$ identity
   $\lambda_2(S \cap V_j \cap V_k) = 4 b_j b_k$ holds verbatim.

### 2. Standard formalization hypotheses

Routine background conventions from `templateSB.tex`—specifically measurability of $f$ (implied by
being measure-preserving in Lean's `MeasurePreserving`), positivity $b_n > 0$ for all $n \ge 1$ in
Proposition 3.2 / Theorem 2.5 / Corollary 2.6, and explicit Euclidean vs circle metric statements—are
incorporated as standard hypotheses in the corresponding signatures and do not represent discrepancies
in the paper's statements.

## Source & Attribution

- **Title**: *A shrinking target theorem for ergodic transformations of the unit interval*
- **Author(s)**: Shrey Sanadhya
- **Copyright**: Copyright © 2022 Shrey Sanadhya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.00301 (`arXiv:2105.00301v3`); DOI: https://doi.org/10.3934/dcds.2022042; Discrete and Continuous Dynamical Systems (Rank #241)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized results**:
  - **Theorem 2.5 (``)**: proved in both the Euclidean interval metric
    (`shrinking_target_ergodic_unitInterval`, `shrinking_target_ergodic_unitInterval_volume`) and the
    flat circle metric (`shrinking_target_ergodic_unitCircle`) for **every** ergodic Lebesgue
    measure-preserving map `f : [0, 1) → [0, 1)` and **every** decreasing sequence of positive real
    numbers with divergent sum.
  - **Corollary 2.6 (``)**: proved for ergodic unit-length interval exchange
    transformations across three canonical representations (`shrinking_target_ergodic_ietRestrictedMap`,
    `shrinking_target_ergodic_iet`, `shrinking_target_ergodic_intervalExchange`).
  - **Section 3 proofs and repaired independence**: Proposition 3.2 (`exists_shrinking_subseq`),
    Proposition 3.3 (`measure_unitSquare_inter_Vset`, `measureReal_unitSquare_inter_Vset`,
    `measure_unitStrip_inter_Uset_zero`, `measureReal_unitStrip_inter_Uset_zero`), explicit
    disproof of the literal `x = 0` pairwise independence formula in Proposition 3.4 for the ergodic
    doubling map (`prop_3_4_counterexample`) together with its unconditional `(x, α, y)` shear repair
    (`measure_phaseShiftedEvent_inter`, `measureReal_phaseShiftedEvent_inter`,
    `exists_union_phaseShiftedEvent_measure_ge_fifteen_sixtyfourths`)
    and `x = 0` rotation repair (`measure_Vset_inter_rotAlpha`, `measureReal_Vset_inter_rotAlpha`),
    Proposition 3.6 (`prop_3_6_euclidean`,
    `prop_3_6_circle`), Lemma 3.7 (`measure_inter_interval_gt_of_periodic`), and the Koopman-spectrum
    zero–one full-measure step Lemma 3.8 (`lem_3_8_euclidean`, `lem_3_8_circle`).
  - **Cited background not re-proved**: background survey results cited in Sections 1–2 (Theorem 1.1
    of Kurzweil, Theorems 2.2–2.4 of Chaika, Galatolo, and Marchese) are background literature and
    not part of the paper's new results. Note also that `templateSB.tex`
    does not record a distinct arXiv `vN` tag in local metadata; the formalization corresponds verbatim
    to the staged source `templateSB.tex`.
- **Formalization notes**: See `## Formalization Notes` for details on the Section 3 statement discrepancy
  (`Proposition 3.4` / ``) and its compiling counterexample and repair.

## Section-to-Module Mapping

| Source section / item | Lean module | Main declarations |
|:--- |:--- |:--- |
| `[0, 1)` measure, `R_α`, shear `(x + jα, x + kα)` | `Papers/arxiv_2105_00301/Basic.lean` | `lebesgueIco`, `rotAlpha`, `icoUnitCircleEquiv`, `phiJK`, `measurePreserving_phiJK` |
| Proposition 3.2 (thinned sequence `b'`) | `Papers/arxiv_2105_00301/Basic.lean` | `exists_shrinking_subseq` |
| Lemma 3.7 (``) | `Papers/arxiv_2105_00301/Basic.lean` | `measure_inter_interval_gt_of_periodic` |
| Remark 1, `U_{n,m}`, `V_n`, `W`, Proposition 3.3 | `Papers/arxiv_2105_00301/AreaAndErrata.lean` | `extIterate`, `Uset`, `Vset`, `Wset`, `measure_unitSquare_inter_Vset`, `measureReal_unitSquare_inter_Vset`, `measure_unitStrip_inter_Uset_zero`, `measureReal_unitStrip_inter_Uset_zero` |
| Proposition 3.4 counterexample & amended Lemma 3.5 | `Papers/arxiv_2105_00301/AreaAndErrata.lean` | `prop_3_4_counterexample`, `phaseShiftedEvent`, `measure_phaseShiftedEvent_inter`, `measureReal_phaseShiftedEvent_inter`, `exists_union_phaseShiftedEvent_measure_ge_fifteen_sixtyfourths`, `measure_Vset_inter_rotAlpha`, `measureReal_Vset_inter_rotAlpha` |
| Proposition 3.6 (``) | `Papers/arxiv_2105_00301/MainTheorem.lean` | `shrinkingTargetEuclideanSet`, `shrinkingTargetCircleSet`, `prop_3_6_euclidean`, `prop_3_6_circle` |
| Lemma 3.8 (``) | `Papers/arxiv_2105_00301/MainTheorem.lean` | `lem_3_8_euclidean`, `lem_3_8_circle` |
| Theorem 2.5 (``) | `Papers/arxiv_2105_00301/MainTheorem.lean` | `shrinking_target_ergodic_unitInterval`, `shrinking_target_ergodic_unitCircle`, `shrinking_target_ergodic_unitInterval_volume` |
| Corollary 2.6 (``) & witnesses | `Papers/arxiv_2105_00301/MainTheorem.lean` | `shrinking_target_ergodic_ietRestrictedMap`, `shrinking_target_ergodic_iet`, `shrinking_target_ergodic_intervalExchange`, `witness_shrinking_target_doubling`, `witness_shrinking_target_irrational_rot`, `witness_shrinking_target_ergodic_iet` |
| Top-level paper export | `Papers/arxiv_2105_00301.lean` | Re-exports `Basic`, `AreaAndErrata`, and `MainTheorem` |
