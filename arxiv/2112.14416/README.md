# Irreducibility of Enumerable Betting-Strategies (`arXiv:2112.14416`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of George Barmpalias and Lu Liu, *"Irreducibility of enumerable
betting-strategies"* (`arXiv:2112.14416`, `2021-12-29`). All formalized results in
`namespace Papers.arxiv_2112_14416` are verified with zero `sorry`s under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no megatheorems or custom axioms.

All three main theorems (Theorem 1.2, Theorem 1.3, and Theorem 1.5) and all supporting game
reductions of Sections 2–4 are proved unconditionally. Two literal statements in Section 4 —
**Claim 4.4** (`generalizebetting3combine.tex:122–131`) and **Claim 4.7**
(`generalizebetting3combine.tex:168–183`) — fail as stated without additional side conditions
(`claim4_4_literal_false` and `claim4_7_literal_false`) and are formally proved with sharp repairs
(`exists_nonRandom_not_succeedsOn_stabilized` and `claim4_7_repaired`). Neither omission affects
**Theorem 1.5**, which is proved unconditionally. See
[Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Irreducibility of enumerable betting-strategies*
- **Author(s)**: George Barmpalias, Lu Liu
- **Copyright**: Copyright © 2021 George Barmpalias, Lu Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.14416 (`arXiv:2112.14416v2`); arXiv math.PR (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results

- **Theorem 1.2** (`sidedcombine-main2.tex:378–383`):
  `Papers.arxiv_2112_14416.exists_nonRandom_not_succeedsOn_singleSided` (`SingleSided.lean`) —
  constructs a non-Martin-Löf-random sequence `X : ℕ → Bool` on which no single-sided left-c.e.
  supermartingale succeeds.
- **Theorem 1.3** (`sidedcombine-main2.tex:388–392`):
  `Papers.arxiv_2112_14416.exists_nonRandom_not_succeedsOn_kastergale` (`Kastergale.lean`) —
  constructs a non-Martin-Löf-random sequence on which no kastergale succeeds.
- **Theorem 1.5** (`sidedcombine-main2.tex:419–423`):
  `Papers.arxiv_2112_14416.exists_nonRandom_not_succeedsOn_kastergale_or_muchgale`
  (`Subclasses.lean`) — constructs a non-Martin-Löf-random sequence on which no kastergale and no
  muchgale succeeds.
- **Section 2 (Single-Sided Games & Variance Method)**: `claim_singleSided_root_gap_le_var` (Claim
  2.16), `sum_strIntegral_condVarVec_le` (Claim 2.17), `ReceivesAttention` (Definition 2.10;
  Eq. (12)), `canWinFrom_of_receivesAttention` (Fact 2.11), `singleSided_restrictedDynamicWins`
  (Lemma 2.15), `singleSided_dynamicWinsStrict` (Lemma 2.9), `singleSided_catchWins_delta`
  (Lemma 2.5), and `singleSided_catchWins` (Lemma 2.2).
- **Section 3 (Kastergales & Variance-to-Catching Reductions)**:
  `exists_enumCEKastergale_eq_of_nil_le_one`, `kastergale_varianceWins_one` (Strategy 3.16),
  `kastergale_varianceWins` (Lemma 3.15), `kastergale_restrictedDynamicWins` (Lemma 3.11),
  `kastergale_dynamicWinsStrict` (Lemma 3.8), `kastergale_catchWins_delta` (Lemma 3.5), and
  `kastergale_catchWins` (Lemma 3.2).
- **Section 4 ($\mathcal{M}$-Gales, Repairs & Counterexamples)**: `IsMGale`, `IsComputableMGale`,
  `isComputableMGale_kastergale_iff` and `isComputableMGale_muchgale_of_isMuchgale` (Example 4.1),
  `not_muchgalePeriodClass_subset_succ`, `muchgalePeriodClass_varianceWins_one`,
  `muchgaleApproxClass_varianceWins_one`, `exists_nonRandom_not_succeedsOn_stabilized` (repaired
  Claim 4.4), `claim4_4_literal_false` / `claim4_4_standing_nonvacuous`, `claim4_7_literal_false` /
  `claim4_7_standing_nonvacuous`, and `claim4_7_repaired`. Section 4 also remarks on the open
  conjecture (Eq. (3)) concerning general computable $\mathcal{M}$-gales, which is not claimed as a
  theorem and is not axiomatized.

## Formalization Notes

Three formalization notes clarify Section 4 of the compiled LaTeX source (`arXiv:2112.14416`), each
verified inside `namespace Papers.arxiv_2112_14416` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Literal Claim 4.4 (`generalizebetting3combine.tex:122–131`, `arXiv:2112.14416`)**:
   Claim 4.4 considers an increasing hierarchy $\mathcal{M}_0 \subseteq \mathcal{M}_1 \subseteq \cdots$
   of uniformly $\Pi^0_1$, nondecreasing, subsequence-closed, scale-closed, homogeneous classes of
   finite supermartingale approximations where Alice wins the $(c, n, k)$-$\mathcal{M}_l$-game for
   all $l, k \in \mathbb{N}, c < 1, \varepsilon > 0$, and asserts a non-Martin-Löf-random sequence
   defeating every computable $\left(\bigcup_l \mathcal{M}_l\right)$-gale. Requiring only that each
   finite prefix $[M_0, \dots, M_t]$ belong to $\bigcup_l \mathcal{M}_l$ — without bounding the level
   $l$ independently of $t$ for each fixed strategy — allows a computable sequence to climb
   arbitrarily high in the union and converge to Levin's universal left-c.e. supermartingale
   `optimalCESupermartingale`, which succeeds on every non-Martin-Löf-random sequence.
   - **Refutation & non-vacuity witness**: `Papers.arxiv_2112_14416.claim4_4_literal_false` and
     `Papers.arxiv_2112_14416.claim4_4_standing_nonvacuous` (`SubclassesCounters.lean`), using
     $\mathcal{M}_l := \mathrm{muchgaleApproxClass}\ l$ (which satisfies `ClassCatchWins` for all
     `l, k : ℕ` via `classCatchWins_of_fin_one`) and the truncated diagonal computable rational
     sequence `diagTrunc t σ`, forming a computable $\left(\bigcup_l \mathcal{M}_l\right)$-gale
     whose prefixes lie in `muchgalePeriodClass (t + 2) ⊆ muchgaleApproxClass (t + 1)` while
     converging to `optimalCESupermartingale`.
   - **Sharp repair**: `Papers.arxiv_2112_14416.exists_nonRandom_not_succeedsOn_stabilized`
     (`Subclasses.lean`) adds a computable level bound `lvlOf : ℕ → ℕ` requiring every finite prefix
     of strategy `m` to remain inside `𝓜 (lvlOf m)`.
   - **Downstream results & Theorem 1.5 (`sidedcombine-main2.tex:419–423`)**: no downstream results
     depend on the literal unstabilized form; **Theorem 1.5** is proved unconditionally via
     index-stabilized computable approximations in
     `Papers.arxiv_2112_14416.exists_nonRandom_not_succeedsOn_kastergale_or_muchgale`
     (`Subclasses.lean`), since `kasterStageRat` stabilizes inside `kastergaleApproxClass` and
     `liStageRat (l + 1) i` stabilizes inside `muchgaleApproxClass l`.

2. **Claim 4.7 (`generalizebetting3combine.tex:168–183`, `arXiv:2112.14416`)**:
   Section 4 defines $\mathcal{M}$ as a set of supermartingale-approximations
   (`generalizebetting3combine.tex:16–20`), and lines `140–142` and `165` explicitly carry the
   standing supermartingale hypothesis (`IsSupermartingaleClass`). Under that standing hypothesis,
   the statement header of Claim 4.7 assumes only that $\mathcal{M}$ is nondecreasing and homogeneous
   (`IsNondecreasingClass` and `IsHomogeneousClass`), omitting scale-closure (`IsScaleClosedClass`,
   and similarly `IsSubsequenceClosedClass`) needed to scale subgames across coordinates for
   $k \ge 2$.
   - **Counterexample & non-vacuity witness**: `Papers.arxiv_2112_14416.claim4_7_literal_false`
     and `Papers.arxiv_2112_14416.claim4_7_standing_nonvacuous` (`SubclassesCounters.lean`)
     construct `halfOrUnitClass` (nonempty nondecreasing lists of supermartingales each bounded by
     $1 / 2$ everywhere or at least $1$ everywhere), which is uniformly $\Pi^0_1$ and satisfies
     `IsSupermartingaleClass`, `IsNondecreasingClass`, `IsHomogeneousClass`, and
     `IsSubsequenceClosedClass` and non-vacuously wins `ClassVarianceWins ![halfOrUnitClass] a 1 1`
     for every $a > 0$, yet `halfMartingale` defeats
     `ClassCatchWins (fun _ : Fin 2 ↦ halfOrUnitClass) (1 / 2) 1 n (1 / 4)` for every
     $n \in \mathbb{N}$.
   - **Sharp repair**: `Papers.arxiv_2112_14416.claim4_7_repaired` (`SubclassesCounters.lean`) and
     `classCatchWins_of_fin_one` / `classVarianceWins_of_fin_one` (`GameMultiCoordVariance.lean`)
     add `IsScaleClosedClass` (and `IsSubsequenceClosedClass`) alongside `IsSupermartingaleClass`,
     `IsNondecreasingClass`, and `IsHomogeneousClass`, recovering the full $k$-coordinate
     catching and variance reductions.

3. **Fixed-period classes and cumulative nesting (`generalizebetting3combine.tex:25–30`, `arXiv:2112.14416`)**:
   Example 4.1 defines the fixed-period classes `muchgalePeriodClass l` and their union
   $\mathcal{M} = \bigcup_l \mathcal{M}_l$, without claiming `muchgalePeriodClass l ⊆ muchgalePeriodClass (l + 1)`.
   Indeed, `Papers.arxiv_2112_14416.not_muchgalePeriodClass_subset_succ` (`Subclasses.lean`) shows
   via the left-c.e. martingale `oddBet` (which is $(2, 0)$-betting but fails $(3, i)$-betting for
   all $i < 3$) that raw fixed-period classes are not nested. To supply the monotone hierarchy
   $\mathcal{M}_l \subseteq \mathcal{M}_{l+1}$ required by Section 4's Claim 4.4 setup while
   preserving the exact union, `muchgaleApproxClass l` (`MuchgaleApproxClass.lean`) takes the
   cumulative nested union $\bigcup_{m=1}^{l+1} \mathrm{muchgalePeriodClass}\ m$, satisfying
   `muchgaleApproxClass_mono`, `iUnion_muchgaleApproxClass_eq`, uniform $\Pi^0_1$ representability,
   closure completeness, and 1-coordinate variance wins for all $l \in \mathbb{N}$.

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2112_14416.lean` | Root module re-exporting all 23 paper modules |
| `Papers/arxiv_2112_14416/Defs.lean` | Sidedness (`IsSidedAt`, `IsISided`, `IsPSided`, `IsOptSided`), kastergales, muchgales, separation witnesses |
| `Papers/arxiv_2112_14416/RatBoxes.lean` | Computable rational open-box constraints and evaluation on `ℕ × List Bool → ℝ` |
| `Papers/arxiv_2112_14416/Pi01ApproxClass.lean` | Uniformly $\Pi^0_1$ approximation classes (`IsUniformPi01ApproxClass`, `supermartingaleApproxSet`) |
| `Papers/arxiv_2112_14416/CompactCubeCover.lean` | Compactness and finite open-box covers for closed non-empty $\Pi^0_1$ strategy families |
| `Papers/arxiv_2112_14416/MeasureVariance.lean` | Tree cut integrals, conditional expectation/variance, Claim 2.16 and Claim 2.17 |
| `Papers/arxiv_2112_14416/BottomUpEnvelopes.lean` | Stagewise rational envelopes `sidedStageRat` and universal single-sided enumeration `enumCESided` |
| `Papers/arxiv_2112_14416/LIBettingApprox.lean` | Stagewise rational approximations `liStageRat` and universal $(l, i)$-betting enumeration `enumCELIBetting` |
| `Papers/arxiv_2112_14416/KastergaleStageRat.lean` | Effective stage approximations `kasterStageRat` for partial-Boolean-sided strategies |
| `Papers/arxiv_2112_14416/KastergaleUniversal.lean` | Membership in `kastergaleApproxClass` and completeness `exists_enumCEKastergale_eq_of_nil_le_one` |
| `Papers/arxiv_2112_14416/SidedApproxClasses.lean` | `singleSidedApproxClass`, `kastergaleApproxClass`, uniform $\Pi^0_1$ and closure proofs |
| `Papers/arxiv_2112_14416/MuchgaleApproxClass.lean` | `muchgalePeriodClass`, nested cumulative `muchgaleApproxClass`, uniform $\Pi^0_1$ and closure proofs |
| `Papers/arxiv_2112_14416/GameCore.lean` | Finite sequential game engine (`CanWinFrom`, `Strategy`, catching/dynamic/variance games, truncation bridge) |
| `Papers/arxiv_2112_14416/GameNestingDynamic.lean` | Nesting, iterated amplification, `ReceivesAttention`, `canWinFrom_of_receivesAttention`, dynamic-to-catching |
| `Papers/arxiv_2112_14416/GameRestriction.lean` | Restriction removal (`classDynamicWinsStrict_of_restricted`, `classCatchWins_of_forall_restricted`) |
| `Papers/arxiv_2112_14416/GameVarianceReduction.lean` | Single-coordinate variance-to-restricted-dynamic reduction (`classRestrictedDynamicWins_of_classVarianceWins`) |
| `Papers/arxiv_2112_14416/GameMultiCoordVariance.lean` | Inductive multi-coordinate reductions (`classCatchWins_of_fin_one`, `classVarianceWins_of_fin_one`) |
| `Papers/arxiv_2112_14416/WinCert.lean` | Decidable finite winning certificates for catching games against $\Pi^0_1$ approximation classes |
| `Papers/arxiv_2112_14416/WinCertExtract.lean` | Primitive-recursive extraction of winning trees from `ClassCatchWins` |
| `Papers/arxiv_2112_14416/EffectiveMLConstruction.lean` | General effective Martin-Löf test construction `exists_nonRandom_not_succeedsOn_of_stageRat` |
| `Papers/arxiv_2112_14416/SingleSided.lean` | Ternary DFS tree construction, Section 2 lemmas, and Theorem 1.2 (`exists_nonRandom_not_succeedsOn_singleSided`) |
| `Papers/arxiv_2112_14416/Kastergale.lean` | Strategy 3.16, Section 3 game reductions, and Theorem 1.3 (`exists_nonRandom_not_succeedsOn_kastergale`) |
| `Papers/arxiv_2112_14416/Subclasses.lean` | `IsMGale`, `IsComputableMGale`, Example 4.1, muchgale games, repaired Claim 4.4, and Theorem 1.5 |
| `Papers/arxiv_2112_14416/SubclassesCounters.lean` | Refutation `claim4_4_literal_false`, non-vacuity `claim4_4_standing_nonvacuous`, counterexample `claim4_7_literal_false`, `claim4_7_standing_nonvacuous`, and repair `claim4_7_repaired` |

## Verification Status

- All 24 Lean 4 modules (the root export module and 23 submodules) build cleanly without
  warnings or errors and opt into the Lean 4 `module` system.
- Axioms: standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`s.
