# Separating Topological Recurrence from Measurable Recurrence (`arXiv:2108.01642v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of John T. Griesmer, *Separating topological recurrence from measurable recurrence: exposition and extension of Kriz's example* (`arXiv:2108.01642v4`).

## Formalization Notes

The notes below record minor proof-step discrepancies found in John T. Griesmer, *Separating topological recurrence from measurable recurrence: exposition and extension of Kriz's example*, `arXiv:2108.01642v4` (`main.tex`), along with the corresponding Lean counterexamples and repairs.

### 1. One-Sided Right-Trimming in the Proof of Lemma 3.4

- **Compiled location**: Section 3.1, proof of Lemma 3.4 (`main.tex`, lines 349–352 of `arXiv:2108.01642v4`).
- **Note**: The lemma assumes only that $S \subseteq \mathbb{Z}$ is finite and $\delta$-nonrecurrent (not necessarily $S \subseteq \mathbb{N}$), defines $k = \max\{|n| : n \in S\}$, chooses $t \in \mathbb{Z}$ with $|(A - t) \cap [m]| \ge \bar{d}(A)m$, and sets $B = (A - t) \cap [m - 2k]$, asserting that $B \subseteq [m - 2k]$ implies $B + S, B + S + S \subseteq [m]$. When $S$ contains negative elements and $0 \in A - t$ (or any element $< 2k$), elements of $B + S$ or $B + S + S$ can be negative and fall outside $[0, m)$.
- **Counterexample**: [`not_isFinBlockNonrecurrent_rightTrim_negSingleton`](Papers/arxiv_2108_01642/Counterexamples.lean#L196) constructs $S = \{-1\}$, $A = 2\mathbb{Z}$, $\delta = 1/4$, $k = 1$, $m = 10$, and $t = 0$. All hypotheses of Lemma 3.4 and the proof's parameter bounds hold ($\bar{d}(A) = 1/2 > 1/4$, $(A - A) \cap S = \varnothing$, $\bar{d}(A)m - 2k = 3 > \delta m = 2.5$), yet $0 \in B = (A - \{0\}) \cap [0, 8)$ gives $-1 \in B + S \setminus [0, 10)$, so `IsFinBlockNonrecurrent (1 / 4) S B 10` fails.
- **Formalization**: Trim on both ends by setting $B = (A - t) \cap \{2k, \dots, m - 2k - 1\}$ (requiring $m \ge 4k + 1$ and $\bar{d}(A)m - 4k > \delta m$). At most $4k$ elements are removed, so $|B| > \delta m$ and both $B + S \subseteq [m]$ and $B + S + S \subseteq [m]$ hold for every finite $S \subseteq \mathbb{Z}$ (`eventually_exists_isFinBlockNonrecurrent` in [`PieceAssembly.lean`](Papers/arxiv_2108_01642/PieceAssembly.lean#L386)).

### 2. Base-Step Interval Bound in the Proof of Theorem 1.1

- **Compiled location**: Section 3.2, proof of Theorem 1.1 (`main.tex`, line 462 of `arXiv:2108.01642v4`).
- **Note**: The base case sets $S_1 = \{1\}$, $m_1 = 2$, and $C_1 = \{0\}$ and claims conditions (i)–(iii) hold for $k = 1$. Condition (ii) requires $C_1 + S_1 + S_1 \subseteq [m_1] = \{0, 1\}$, whereas $C_1 + S_1 + S_1 = \{2\} \not\subseteq \{0, 1\}$.
- **Counterexample**: [`not_isFinBlockNonrecurrent_singleton_one_zero_two`](Papers/arxiv_2108_01642/Counterexamples.lean#L270) verifies for all $\delta < 1/2$ that $S_1 = \{1\}$, $C_1 = \{0\}$, $m_1 = 2$ satisfies $1$-chromatic recurrence, $C_1 \subseteq [0, 2)$, $C_1 + S_1 \subseteq [0, 2)$, $|C_1| = 1 > 2\delta$, and $(C_1 - C_1) \cap S_1 = \varnothing$, while $2 \in C_1 + S_1 + S_1 \setminus [0, 2)$ refutes `IsFinBlockNonrecurrent δ {1} {0} 2`.
- **Formalization**: Choosing $N \ge 1$ with $\delta(2N + 1) < N$, $m_1 = 2N + 1$, and $C_1 = \{0, 2, \dots, 2(N - 1)\}$ satisfies all base-case conditions (i)–(iii) (`exists_isFinBlockNonrecurrent_singleton` in [`MainTheorems.lean`](Papers/arxiv_2108_01642/MainTheorems.lean#L252) specialized to $t = 1$).

### 3. Base-Step Interval Bound in the Proof of Theorem 1.2

- **Compiled location**: Section 3.3, proof of Theorem 1.2 (`main.tex`, line 492 of `arXiv:2108.01642v4`).
- **Note**: For $\delta \in (0, 1/2)$, the base case chooses $t \in E - E$ with $t > (1/2 - \delta)^{-1} > 2$, $S_1 = \{t\}$, $C_1 = [t - 1] = \{0, \dots, t - 2\}$, and $m_1 = 2t$, asserting conditions (i)–(iii) for $k = 1$. However, $0 \in C_1$ (since $t \ge 3$) yields $2t = 0 + t + t \in C_1 + S_1 + S_1$, which lies outside $[2t] = \{0, \dots, 2t - 1\}$.
- **Counterexample**: [`not_isFinBlockNonrecurrent_Ico_sub_one_two_mul`](Papers/arxiv_2108_01642/Counterexamples.lean#L316) and [`exists_infinite_sub_mem_not_isFinBlockNonrecurrent_base`](Papers/arxiv_2108_01642/Counterexamples.lean#L365) show for every $\delta \in (0, 1/2)$ and $t > (1/2 - \delta)^{-1}$ (and concretely $E = \mathbb{Z}$, $\delta = 1/4$, $t = 5 \in E - E$) that all stated hypotheses hold while $2t \in C_1 + S_1 + S_1 \setminus [0, 2t)$ refutes `IsFinBlockNonrecurrent δ {t} (Set.Ico 0 (t - 1)) (2 * t.toNat)`.
- **Formalization**: Taking $N \ge 1$ with $\delta(2N + 1) < N$, $m_1 = (2N + 1)t$, and $C_1 = \bigcup_{q=0}^{N-1} (2qt + \{0, \dots, t - 1\})$ yields $|C_1| = Nt > \delta m_1$, $(C_1 - C_1) \cap \{t\} = \varnothing$, and $C_1 + \{t\} + \{t\} \subseteq [0, m_1)$ for every $\delta < 1/2$ and every $t \ge 1$ in $E - E$ (`exists_isFinBlockNonrecurrent_singleton` in [`MainTheorems.lean`](Papers/arxiv_2108_01642/MainTheorems.lean#L252)).

### 4. Missing Dense-Orbit Assumption when Invoking Lemma 4.4 in Lemma 4.5

- **Compiled location**: Section 4, proof of Lemma 4.5 (`main.tex`, lines 597–599 of `arXiv:2108.01642v4`).
- **Note**: Lemma 4.5 states its conclusion for an arbitrary $\bm\alpha \in \mathbb{T}^d$, while its proof constructs $B = A_{\varepsilon'}^\square$ satisfying $B \cap (B + R + V_\varepsilon) = \varnothing$ and directly applies Lemma 4.4 to $B$ without checking that $\mathbb{Z}\bm\alpha$ is dense in $\mathbb{T}^d$. When $\mathbb{Z}\bm\alpha$ is not dense, neither the conclusion of Lemma 4.3 nor the return-time density of $C = \{n \in \mathbb{Z} : n\bm\alpha \in B\}$ needs to hold.
- **Counterexample**: [`not_dense_and_empty_preimage_dyadicBoxUnion_zero`](Papers/arxiv_2108_01642/Counterexamples.lean#L419) constructs $d = 1$, $\delta = 1/4$, $R = \{1/2\} \subseteq G_1$, $A = \{0\} \subseteq G_1$, $\varepsilon' = 1/16$, $B = A_{\varepsilon'}^\square$, and $\bm\alpha = 0 \in \mathbb{T}^1$. All hypotheses of the construction hold ($R$ is $(1/4)$-nonrecurrent, $\mu(B) = 3/8 > 1/4$, $B \cap (B + R + V_\varepsilon) = \varnothing$ for small $\varepsilon > 0$), yet $\mathbb{Z}\bm\alpha = \{0\}$ is not dense in $\mathbb{T}^1$ and the untranslated return-time set $\{n \in \mathbb{Z} : n\bm\alpha \in B\}$ is empty (upper density $0$).
- **Formalization**: Lemma 4.5 itself holds unconditionally (and uniformly in $\bm\alpha \in \mathbb{T}^d$) by averaging the indicator of $B$ over translates $B - \mathbf{y}$ with respect to Haar measure $\mu$ on $\mathbb{T}^d$ and applying reverse Fatou's lemma (`MeasureTheory.limsup_lintegral_le`) to find a translate $\mathbf{y}_0 \in \mathbb{T}^d$ such that $C_{\mathbf{y}_0} = \{n \in \mathbb{Z} : n\bm\alpha + \mathbf{y}_0 \in B\}$ has $\bar{d}(C_{\mathbf{y}_0}) > \delta$ (`isIntNonrecurrent_preimage_thickening_uniform` in [`BohrHamming.lean`](Papers/arxiv_2108_01642/BohrHamming.lean#L604)).

## Source & Attribution

- **Title**: *Separating topological recurrence from measurable recurrence: exposition and extension of Kriz's example*
- **Author(s)**: John T. Griesmer
- **Copyright**: Copyright © 2021 John T. Griesmer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.01642 (`arXiv:2108.01642v4`); arXiv math.DS (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled definition, lemma, proposition, theorem, corollary, and open-conjecture statement in `main.tex` (up to `\end{document}`, excluding `%`-commented draft sections) is formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external `megatheorem` axioms.
- Lovász's Kneser theorem (Theorem 2.2) is proved unconditionally by importing `SimpleGraph.chromaticNumber_kneserGraph_fin` from `PaperLib.Combinatorics.SimpleGraph.Schrijver.Chromatic`.
- Section 8 open conjectures (Conjecture 8.1 and Conjecture 8.2) are stated as explicit `Prop` definitions (`HereditaryChromaticRecurrenceConjecture` and `ChromaticTildeHRecurrenceConjecture`) rather than assumed.
- Four minor proof-step discrepancies in `arXiv:2108.01642v4` (Lemma 3.4, base cases of Theorem 1.1 and Theorem 1.2, and the invocation of Lemma 4.4 inside Lemma 4.5) are resolved in the proofs and accompanied by genuine-carrier counterexamples in [`Counterexamples.lean`](Papers/arxiv_2108_01642/Counterexamples.lean); see `## Formalization Notes`.

## Module Map

| Module | Mathematical Content |
|:--- |:--- |
| [`IntDensity.lean`](Papers/arxiv_2108_01642/IntDensity.lean) | Integer prefix counts `intPrefixCard`, upper asymptotic density `intUpperDensity`, subadditivity, and `HasIntDensity` built on `Dynamics.upperNaturalDensity` |
| [`RecurrenceDefs.lean`](Papers/arxiv_2108_01642/RecurrenceDefs.lean) | Finite-group `IsFinDensityRecurrent`, `IsFinNonrecurrent`, general `IsChromaticRecurrentK`, Cayley chromatic-number characterizations, `IsIntDensityRecurrent`, `IsIntNonrecurrent`, `IsDensityRecurrent`, `IsChromaticRecurrent`, and `IsBohrRecurrent` |
| [`ModelSetting.lean`](Papers/arxiv_2108_01642/ModelSetting.lean) | Lovász's Kneser theorem, chromatic lower bound, Hamming balls in $(\mathbb{Z}/2\mathbb{Z})^d$, central binomial decay, and Kříž's model theorem (Theorem 2.1) |
| [`CayleyLifting.lean`](Papers/arxiv_2108_01642/CayleyLifting.lean) | Lifting finite subgraphs and chromatic lower bounds of Cayley graphs from topological abelian groups (Lemma 5.1) |
| [`TorusBoxes.lean`](Papers/arxiv_2108_01642/TorusBoxes.lean) | Circle intervals, open/closed torus boxes on `UnitAddTorus (Fin d)`, finite disjoint unions of boxes, Haar measures, and null frontiers |
| [`UniformDistribution.lean`](Papers/arxiv_2108_01642/UniformDistribution.lean) | Uniform distribution, Jordan-measurable Portmanteau density, Weyl's criterion, box return-time densities (Lemma 4.3), mixing (Lemma 7.2), and Baire-category existence of dense $E\alpha$ orbits (Lemma 6.2) |
| [`BoxEquidistribution.lean`](Papers/arxiv_2108_01642/BoxEquidistribution.lean) | Closed-box equidistribution equivalence (`isUniformlyDistributedTorus_iff_closedTorusBox`) and denseness of uniformly distributed sequences |
| [`BohrHamming.lean`](Papers/arxiv_2108_01642/BohrHamming.lean) | Dyadic subgroup $G_d \subseteq \mathbb{T}^d$, $\varepsilon$-copies $\tilde{H}(\alpha; k, \varepsilon)$, shrunk half-cubes $A_\varepsilon^\square$, nonrecurrence lifting (Lemmas 4.4 and 4.5), and $\tilde{H}$ properties |
| [`PieceAssembly.lean`](Papers/arxiv_2108_01642/PieceAssembly.lean) | Integer dilations, quotient sets (Lemma 6.1), finite-block nonrecurrence `IsFinBlockNonrecurrent`, witness existence (Lemma 3.4), two-piece combining (Lemma 3.6), and `natAbsImage` |
| [`MainTheorems.lean`](Papers/arxiv_2108_01642/MainTheorems.lean) | Finite pieces, repaired inductive tower, Kříž's theorem (Theorem 1.1), difference-set separation (Theorem 1.2), Bohr-recurrence corollary (Corollary 8.5), density recurrence of $(E - E) \setminus \{0\}$, and Section 8 open conjectures |
| [`Counterexamples.lean`](Papers/arxiv_2108_01642/Counterexamples.lean) | Counterexamples verifying the four compiled proof-step discrepancies and sharpness benchmarks for recurrence predicates |

## Building & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2108_01642
lake exe axioms --module Papers.arxiv_2108_01642
```
