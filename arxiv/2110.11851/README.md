# Voting Algorithms for Unique Games on Complete Graphs (`arXiv:2110.11851`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of *Voting algorithms for unique games on complete graphs* by
Antoine Méot, Arnaud de Mesmay, Moritz Mühlenthaler, and Alantha Newman (`arXiv:2110.11851`),
proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry` and zero custom axioms.

**Scope summary:** All sound definitions, claims, lemmas, observations, and theorems in Sections
1–5 and Appendices A–C (including unconditional proofs of the cited Karpinski–Schudy Max-2-CSP
theorem and Giotis–Guruswami `MinDisAgree[2]` `NP`-hardness) are formally proved under standard
Lean axioms. One even-`n` tie-breaking discrepancy in Lemma 3.3 is documented with a compiling `K_6`
counterexample and sharp repair from which all downstream complete-graph results follow verbatim.
Four closely coupled everywhere-dense claims in Section 3.5 / Appendix B (`Claim B.4`, `Claim B.5`,
`Lemma B.1`, and `Theorem 3.9`) are false as stated on complete tripartite graphs `K_{t,t,t}`
(`δ = 1/3`) and are formally negated under standard Lean axioms (see `## Formalization Notes`),
alongside proved repaired everywhere-dense bounds in `DenseVoting.lean`.

## Source & Attribution

- **Title**: *Voting algorithms for unique games on complete graphs*
- **Author(s)**: Antoine Méot, Arnaud de Mesmay, Moritz Mühlenthaler, Alantha Newman
- **Copyright**: Copyright © 2021 Antoine Méot, Arnaud de Mesmay, Moritz Mühlenthaler, Alantha Newman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.11851 (`arXiv:2110.11851v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

1. **Lemma 3.3 (`main.tex:599–601`, `arXiv:2110.11851`) — even-`n` tie-breaking
   threshold and sharp repair:**
   The paper (`main.tex:596–597`) defines a vertex `v` as *flippable* when its red degree is at
   least `(n - 1)/2 - ε(n - 1) = (n - 1)/ν`. On `K_6` (`n = 6` even, `q = 2`, 3-edge red matching
   `matchingSixInstance`, `OPT ≡ 0`, `OPT_val = 3`, `m = 15`, `ε = 1/5 < 1/2`), pivot `p = 0` has
   red degree `1 ≤ ε(n - 1) = 1`, and vertex `v = 1` has red degree `1 < (6 - 1)/2 - (1/5)(6 - 1)
   = 3/2` (so `v = 1` is not flippable under the literal threshold), yet receives a `2–2` vote tie
   and is flipped (`FIN(1) = 1 ≠ 0`) under the valid plurality rule `tieBreakToOne`
   (`Papers.arxiv_2110_11851.lemma_flips_literal_counterexample` in `Voting.lean`, proved under
   standard Lean axioms).
   Using the exact strict-majority boundary `2 * (redVoters + rogueVoters) < n - 2`
   (`not_flipped_of_not_sharpFlippable`) — and proving that the literal statement holds verbatim
   for every odd `n ≥ 3` (`not_flipped_of_not_flippable_odd`) — preserves the exact bound on the
   number of flipped vertices (`card_flipped_le`) and yields verbatim proofs of Lemma 3.4, Lemma
   3.5, Lemma 3.6, Lemma 3.2, Theorem 3.1, Theorem 3.7, and Theorem 3.8.

2. **Section 3.5 & Appendix B (`Claim B.4`, `Claim B.5`, `Lemma B.1`, `Theorem 3.9`,
   `main.tex:859–865, 1144–1306`, `arXiv:2110.11851`) — missing abstaining-neighbor charges:**
   In the proof of Claim B.4 (`main.tex:1265–1299`), the charging analysis counts edges from a
   flipped vertex `v` to the voting set `N_p ∩ N_v`, accounting for `≤ 2r + f` charges, but does
   not include edges between `v` and *abstaining* neighbors `u ∈ N_v \ N_p` (of which there can
   be up to `δ n` in a `(1 - δ)`-everywhere-dense graph). On the complete tripartite graph
   `K_{t,t,t}` (`δ = 1/3`, `tripartiteCounterexample t` in `DenseCounterexample.lean`), placing
   `t/2 + 2` red edges between a single vertex `v₁` in part 1 and part 2 (and similarly for one
   special vertex in each part) gives `OPT_val = 3(t/2 + 2)`, while for every pivot `p` and every
   plurality rule `tie`, at least one special vertex flips and breaks its `t - (t/2 + 2)` green
   edges to abstaining neighbors in `p`'s own part, producing `VAL = 5t/2 + 2`
   (`VAL / OPT_val → 5/3`, exceeding `1/(1 - δ) = 3/2` even as `ε → 0`).

   On the well-posed definitions `IsEverywhereDense` and `UniqueGamesInstance.denseVotingBestVal`,
   all standing hypotheses are jointly inhabited by `Papers.arxiv_2110_11851.tripartite_nonvacuity`
   (`K_{200,200,200}`, `δ = 1/3`, `ε = 306 / 120000`, `ε + δ < 1/2`, `q = 2`), and the literal
   statements of all four claims are negated under standard Lean axioms:
   - **Claim B.4 (`main.tex:1245–1248`, `arXiv:2110.11851`)** — negated under standard Lean axioms
     by `Papers.arxiv_2110_11851.refute_dense_charges` (on `tripartiteCounterexample 40`, `n = 120`,
     `δ = 1/3`, optimal assignment `OPT ≡ 0`, pivot `p = (0, 39)` with `r = 0 ≤ ε d(p)`, flipped
     vertex `v₁ = (1, 0)` incurs exact net charge `36` for every plurality tie-breaking rule,
     exceeding both `2r + f = 2` and `2ε(n - 1) + ενn < 15`).
   - **Claim B.5 (`main.tex:1303–1306`, `arXiv:2110.11851`)** — negated under standard Lean axioms
     by `Papers.arxiv_2110_11851.refute_dense_main_lemma` (second inequality on
     `tripartiteCounterexample 200`, `n = 600`, `δ = 1/3`, `OPT_val = 306`, `VAL = 502` for every
     plurality rule).
   - **Lemma B.1 (`main.tex:1144–1149`, `arXiv:2110.11851`)** — negated under standard Lean axioms
     by `Papers.arxiv_2110_11851.refute_dense_main_lemma` (first inequality on
     `tripartiteCounterexample 200`, where
     `OPT_val * (1 + 2ν(2+ν)ε/(1-δ)) < 502 = VAL` for every plurality rule).
   - **Theorem 3.9 (`main.tex:859–865`, `arXiv:2110.11851`)** — negated under standard Lean axioms
     by `Papers.arxiv_2110_11851.refute_dense_main_theorem`: for *any* function `c : ℝ → ℝ` having
     any finite right limit `L` as `ε → 0⁺` (including `L = 16`), there exist `t ≥ 16` and
     `ε ∈ (0, 1/2)` such that `tripartiteCounterexample t` is `(1 - ε)`-satisfiable and
     `(1 - 1/3)`-everywhere-dense yet `m * (ε + c ε * ε^2) / (1 - δ) < denseVotingBestVal tie`
     for every plurality rule `tie` (asymptotically `VAL / m = (5/12) / k` whereas
     `ε / (1 - δ) = (3/8) / k`, a constant factor `10/9` gap as `ε → 0`).

   No downstream results outside Section 3.5 / Appendix B depend on `Claim B.4`, `Claim B.5`,
   `Lemma B.1`, or `Theorem 3.9`; in particular, Theorem 4.2 in Section 4 relies solely on the
   complete-graph Lemma 3.2 (`voting_main_lemma`), which is proved in full. In addition,
   `DenseVoting.lean` proves the sound Claims B.2–B.3 (`dense_not_flipped_of_not_flippable`,
   `dense_card_flippable_le`) and the repaired bounds incorporating the `δ n` abstaining-neighbor
   term (`dense_charge_le_repaired`, `dense_val_sub_opt_le_repaired`).

3. **Theorem 5.1 (`main.tex:941–944, 1349–1380`, `arXiv:2110.11851`) —
   intra-group constraints for `q = 3`:**
   For `q ≥ 3`, the appendix proof reduces `MinDisAgree[2]` to `Min-Unique-Games(q)-Full` by
   attaching `q` large cliques `G_0, …, G_{q-1}` with cyclic shift permutations between distinct
   groups. When `q = 3`, using the identity permutation inside each `G_i` leaves an unintended
   solution that agrees on two of the three groups; replacing the intra-group constraints by the
   non-cyclic permutation `skipPerm` (still a valid bijection on `Fin q` for every `q ≥ 3`) seals
   the `q = 3` case cleanly so `minUniqueGamesFull_npHard` holds unconditionally for all `q ≥ 2`.

4. **Unconditional proofs of cited external results and explicit constants:**
   - **Theorem 4.1 (`karpinski_schudy_max2csp`, `MaxTwoCSP.lean`, `PTAS.lean`):** Proved
     unconditionally under standard Lean axioms via an explicit block-sampling greedy Max-2-CSP
     algorithm and second-moment / Hoeffding analysis (reusing `Cslib.Probability.PMF.pi` and
     Hoeffding inequalities from `CslibFrontier`).
   - **Giotis–Guruswami `MinDisAgree[2]` `NP`-hardness (`MinDisAgree2_npHard`, `HardnessNP.lean`):**
     Proved unconditionally under standard Lean axioms by polynomial-time reduction from
     `Cslib.Complexity.SimpleMaxCut` (`SimpleMaxCut_npHard`).
   - **Lemma C.1 (`doubleCloud_exists`, `DoubleCloud.lean`):** Proved unconditionally for all
     positive `q, ℓ` (generalizing the paper's `ℓ > q`, `q ∣ ℓ` assumptions) with explicit
     deviation constant `√(log q + 2) * ℓ^(3/2)`.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2110_11851.lean` | Top-level umbrella re-exporting all 16 submodules |
| `Papers/arxiv_2110_11851/Defs.lean` | `UniqueGamesInstance`, `LinearEqInstance`, `optVal`, plurality rules, complete/dense voting operators |
| `Papers/arxiv_2110_11851/Pivot.lean` | Section 2 & Appendix A (`Theorem 2.1`, `Claims A.1–A.3`, `Appendix A.1` tight example) |
| `Papers/arxiv_2110_11851/Voting.lean` | Sections 3.1 & 3.4 (`K_6` counterexample + repair of `Lemma 3.3`, `Lemmas 3.2, 3.4–3.6`, `Theorems 3.1, 3.8`) |
| `Papers/arxiv_2110_11851/VotingRand.lean` | Sections 3.2–3.3 (two-step majority equivalence, `Theorem 3.7` sharp `24` and `32`) |
| `Papers/arxiv_2110_11851/DenseVoting.lean` | Section 3.5 & Appendix B (`Claims B.2–B.3`, repaired dense charge & value bounds) |
| `Papers/arxiv_2110_11851/DenseCounterexample.lean` | Section 3.5 & Appendix B (`K_{t,t,t}` refutations of `Claim B.4`, `Claim B.5`, `Lemma B.1`, `Theorem 3.9`, `tripartite_nonvacuity`) |
| `Papers/arxiv_2110_11851/MaxTwoCSP.lean` | `MaxTwoCSP` carrier, Karpinski–Schudy sampling algorithm, martingale/variance bounds |
| `Papers/arxiv_2110_11851/PTAS.lean` | Section 4 (`Theorem 4.1`, `Theorem 4.2`, `Observation 4.3`) |
| `Papers/arxiv_2110_11851/HardnessDefs.lean` | Encoded decision problems `MinDisAgree2`, `MinLinEqFull`, `MinUniqueGamesFull` |
| `Papers/arxiv_2110_11851/HardnessNP.lean` | Unconditional Giotis–Guruswami `SimpleMaxCut ≤_p MinDisAgree2` and `MinDisAgree2_npHard` |
| `Papers/arxiv_2110_11851/HardnessUG.lean` | Section 5 & Appendix C (`Theorem 5.1`: `minLinEqFull_two_npHard`, `minUniqueGamesFull_npHard`) |
| `Papers/arxiv_2110_11851/DoubleCloud.lean` | Appendix C (`Lemma C.1`, `Claims C.2–C.4`, `bitsModPMF_bias`) |
| `Papers/arxiv_2110_11851/MinLinEqDefs.lean` | Encoded general-graph `MinLinEq q` and polynomial-time reduction `maxCutToMinLinEq` |
| `Papers/arxiv_2110_11851/MinLinEqBranch3.lean` | `q ≥ 3` clique-plus-midpoint gadget correctness for `maxCutToMinLinEq` |
| `Papers/arxiv_2110_11851/MinLinEqGeneral.lean` | Stage 1 of `Theorem 5.2` (`SimpleMaxCut ≤_p MinLinEq q`, `minLinEq_npHard` for all `q ≥ 2`) |
| `Papers/arxiv_2110_11851/HardnessRandom.lean` | Stage 2 of `Theorem 5.2` (`blowupReduce`, `bpReducible_MinLinEq_MinLinEqFull`, `minLinEqFull_not_mem_P_unless_NP_subset_BPP`) |

## Upstream Declarations Reused

- **`Mathlib`**: `SimpleGraph`, `Sym2`, `ZMod`, `Equiv.Perm`, `PMF`, `Finset`, `Fintype`,
  `Filter.Tendsto`, `Real.log`, `Real.exp`, `Real.sqrt`, `Polynomial`.
- **`CslibFrontier`**:
  - Complexity classes & reductions: `Cslib.Complexity.P`, `Cslib.Complexity.NP`,
    `Cslib.Complexity.NPHard`, `Cslib.Complexity.BPP`, `Cslib.Complexity.PolyTimeReducible`,
    `Cslib.Complexity.PolyTimeReducible.mem_BPP`, `Cslib.Complexity.BPReducible`,
    `Cslib.Complexity.bpReducible_iff`, `Cslib.Complexity.BoundedErrorAt`,
    `Cslib.Complexity.DecidesWithBoundedError`.
  - Base `NP`-complete problem: `Cslib.Complexity.SimpleMaxCut`,
    `Cslib.Complexity.SimpleMaxCutInstance`, `Cslib.Complexity.SimpleMaxCut_npHard`,
    `Cslib.Complexity.Graph`.
  - Polynomial-time multi-tape Turing machine framework: `Turing.MultiTapeTM.ComputableInPolyTime`,
    `enc_structure`, `encUnary`, `encNat`, `encBool`, `encBits`, `encList`, `encPair`, `ofBits`,
    and certified list/binary/unary combinators.
  - Discrete probability & concentration: `Cslib.Probability.PMF.uniformOfFintype`,
    `Cslib.Probability.PMF.pi`, `Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_card_mul`,
    `Cslib.BitString.equivFin`.

## Fidelity Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Problem 1 (`Min-Unique-Games(q)-Full`, `main.tex:223–229`) | `UniqueGamesInstance`, `UniqueGamesInstance.unsatCount`, `UniqueGamesInstance.optVal`, `MinUniqueGamesFullInstance`, `MinUniqueGamesFull` | Complete graph `⊤ : SimpleGraph V`, alphabet `Q` (`Fin q` with `0 < q`), bijections `π u v : Equiv.Perm Q` with `π_symm` and `π_diag`; matches source 1:1. | Minimize unsatisfied edges over assignments `V → Q`; decision version `optVal ≤ bound` matches source 1:1. | Canonical `SimpleGraph`, `Equiv.Perm`, `Sym2`, `enc_structure`. | Non-degenerate instances inhabited (`matchingSixInstance`, `pivotTightInstance`, `tripartiteCounterexample`); `optVal_eq_min_deletion` bridges edge-deletion and assignment views. | `FAITHFUL` |
| Problem 2 (`Min-Lin-Eq(q)-Full`, `main.tex:240–246`) | `LinearEqInstance`, `LinearEqInstance.toUG`, `MinLinEqFullInstance`, `MinLinEqFull` | Complete graph `⊤ : SimpleGraph V`, modulus `q : ℕ`, skew-symmetric offsets `c u v : ZMod q` with `c_skew` and `c_diag`; matches source 1:1. | Minimize unsatisfied constraints `x_u - x_v ≠ c_{uv} mod q`; embeds into `UniqueGamesInstance` via `toUG`. | Canonical `ZMod q`, `SimpleGraph`, `enc_structure`. | Shift invariance (`unsatCount_add_const`) and `toUG` faithfulness verified; totalizations guarded (`[NeZero q]`). | `FAITHFUL` |
| Claim A.1 (`main.tex:992–995`) | `trianglePacking_le_primalLP`, `trianglePacking_le_optVal` | Any fractional packing `y : Finset V → ℝ` of inconsistent triangles (`TrianglePacking I y`) on `LinearEqInstance V ⊤ q`; exact match. | `∑ t ∈ inconsistentTriangles I, y t ≤ optVal` (and `≤ ∑ e, x e` for any primal LP feasible `x`); exact match. | `TrianglePacking`, `PrimalLPFeasible`, `inconsistentTriangles`, `LinearEqInstance.toUG`. | Non-empty finite carrier; `pivotDual_feasible` inhabits `TrianglePacking` on arbitrary non-trivial instances. | `FAITHFUL` |
| Claim A.2 (`main.tex:1014–1016`) | `satisfiedGraph_no_inconsistent_cycle` | Any `LinearEqInstance V ⊤ q`, assignment `x : V → ZMod q`, and cycle `c` of edges all satisfied by `x`; exact match. | `¬ IsInconsistentCycle I c`; exact match. | `IsInconsistentCycle`, `LinearEqInstance.toUG`, `SatisfiesEdge`. | Direct cycle-telescoping proof over `ZMod q`; all parameters match source 1:1. | `FAITHFUL` |
| Claim A.3 (`main.tex:1026–1029`) & Eq. (1) (`main.tex:1040`) | `pivotDual_feasible`, `expected_pivot_unsat_eq_sum_triangles` | Nonempty finite `V`, `LinearEqInstance V ⊤ q`; exact match. | `y'_t = p_t / 3` is a valid `TrianglePacking` and `(1/n) ∑_p unsatCount (pivotAssign p 0) = ∑_{t ∈ T} p_t`; exact match. | `TrianglePacking`, `inconsistentTriangles`, `pivotAssign`. | Exact double-counting over triples; denominator `n > 0` guarded by `[Nonempty V]`. | `FAITHFUL` |
| Theorem 2.1 (`main.tex:453–456`) | `pivot_three_approx_expected`, `pivot_three_approx_derand`, `pivot_three_approx_expected_lp` | Nonempty finite `V`, `LinearEqInstance V ⊤ q`; exact match. | Expected unsatisfied count of random-pivot algorithm `≤ 3 * optVal` (and `≤ 3 * LP_opt`), and best pivot achieves `≤ 3 * optVal`; exact match. | `LinearEqInstance`, `pivotAssign`, `optVal`, `PrimalLPFeasible`. | Non-vacuous on `pivotTightInstance n` (`n ≥ 7`); all hypotheses match source 1:1. | `FAITHFUL` |
| Appendix A.1 Tight example (`main.tex:1065–1091`) | `pivotTightInstance`, `optVal_pivotTightInstance`, `unsatCount_pivot_pivotTightInstance`, `pivotTight_ratio_tendsto` | `q = 2`, `n ≥ 7` (`n ≥ 5` for pivot cost), Hamilton-cycle red edges on `K_n`; exact match. | `optVal = n`, every pivot yields `3n - 12` unsatisfied edges, and `(3n - 12) / n → 3` as `n → ∞`; exact match. | `pivotTightInstance`, `pivotAssign`, `Filter.Tendsto`. | Concrete `n ≥ 7` instances constructively verified; exact limit in `ℝ`. | `FAITHFUL` |
| Lemma 3.3 (`main.tex:599–601`) | `lemma_flips_literal_counterexample`, `not_flipped_of_not_sharpFlippable`, `not_flipped_of_not_flippable_odd` | Complete graph `K_n`, `OPT`, pivot `p` with `r ≤ ε(n-1)`, plurality rule `tie`; literal even-`n` tie boundary `(n-1)/2 - ε(n-1)` fails on `K_6` (`matchingSixInstance`), repaired via sharp strict-majority threshold `2*(redVoters + rogueVoters) < n - 2` (and proved verbatim for odd `n ≥ 3`). | Non-flippable vertex satisfies `votingFin I tie p (opt p) v = opt v`; counterexample exhibits flipped vertex under literal threshold on `K_6`. | `UniqueGamesInstance.votingFin`, `IsPluralityRule`, `redVoters`, `rogueVoters`, `matchingSixInstance`. | Compiling `0`-sorry `K_6` counterexample under standard Lean axioms plus sharp repair proving all downstream lemmas. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Lemma 3.4 (`main.tex:615–617`) | `card_flippable_le`, `card_flipped_le` | Complete graph `K_n`, `0 ≤ ε < 1/2`, `ν = 2/(1 - 2ε)`, `OPT` with `unsatCount = ε m`, good pivot `p`; exact match. | Number of flippable/flipped vertices is at most `ε ν n`; exact match. | `redVoters`, `votingFin`, `IsPluralityRule`. | Uses sharp repair of Lemma 3.3; denominator `1 - 2ε > 0` guarded by `ε < 1/2`. | `FAITHFUL` |
| Lemma 3.5 (`main.tex:637–640`) | `charge_le_two_r_add_flipped`, `charge_le` | Complete graph `K_n`, flipped vertex `v`, pivot `p` with `r ≤ ε(n-1)`, `f ≤ ε ν n`; exact match. | Net charge on `v` is at most `2r + f ≤ 2ε(n-1) + ενn`; exact match. | `posCharge`, `negChargeUnique`, `unsatCount_sub_le_sum_charges`. | Exact 4-way voter partition (`G_1, G_2, R_1, R_2`) verified; all hypotheses used. | `FAITHFUL` |
| Lemma 3.6 (`main.tex:711–713`) | `voting_val_sub_opt_le` | Complete graph `K_n` (`n ≥ 3`), `0 ≤ ε < 1/2`, `ν = 2/(1 - 2ε)`, good pivot `p`; exact match with explicit finite-`n` factor `n/(n-1)`. | `VAL - OPT_val ≤ OPT_val * 2εν(2+ν) * (n/(n-1))` (i.e. `(1 + o(1)) * OPT_val * 2εν(2+ν)`); exact match. | `votingFin`, `optVal`, `unsatCount_sub_le_sum_charges`. | Non-degenerate for all `n ≥ 3`; `n/(n-1)` explicitly tracked instead of opaque `o(1)`. | `FAITHFUL` |
| Lemma 3.2 (`main.tex:548–552`) | `voting_main_lemma` | `(1 - ε)`-satisfiable `UniqueGamesInstance V ⊤ Q` (`n ≥ 3`, `0 ≤ ε < 1/2`), any plurality rule `tie`; exact match. | `votingBestVal I tie ≤ m * (ε + 2ε^2 ν(2+ν) * (n/(n-1)))` with explicit `o(1)` term; exact match. | `UniqueGamesInstance.votingBestVal`, `IsEpsSatisfiable`, `IsPluralityRule`. | Non-vacuous on `matchingSixInstance` and `pivotTightInstance`; all constants explicit. | `FAITHFUL` |
| Theorem 3.1 (`main.tex:537–542`) | `voting_minLinEq_main`, `tendsto_votingConst` | `(1 - ε)`-satisfiable `LinearEqInstance V ⊤ q` (`n ≥ 3`, `0 ≤ ε < 1/2`), any plurality rule `tie`; exact match. | `linEqVotingBestVal I tie ≤ m * (ε + votingConst ε * ε^2)` (using shift invariance to fix pivot label `0`, matching `O(qn^3)` runtime), with `Tendsto votingConst (𝓝[≥] 0) (𝓝 16)`; exact match. | `LinearEqInstance`, `linEqVotingBestVal`, `votingConst`, `Filter.Tendsto`. | Explicit `votingConst` tending to `16` as `ε → 0⁺`; non-vacuous on `K_6`, `K_7`. | `FAITHFUL` |
| Section 3.2 Equivalent `O(n^2)` implementation (`main.tex:739–759`) | `twoPathCount`, `twoPathCount_eq_voteCount`, `twoStepMajorityGraph`, `pivot_twoStepMajority_eq_voting` | `LinearEqInstance V ⊤ q`, skew plurality rule `tie`; exact match. | Pivoting on the 2-step majority graph `twoStepMajorityGraph` produces the exact same labeling as the Voting Algorithm; exact match. | `twoPathCount`, `twoStepMajorityGraph`, `pivotAssign`, `votingFin`. | Direct algebraic bijection between 2-paths and votes over `ZMod q`. | `FAITHFUL` |
| Theorem 3.7 (`main.tex:773–778`) | `randomized_voting_main`, `randomized_voting_main_sharp`, `tendsto_randVotingConst24`, `tendsto_randVotingConst32` | `(1 - ε)`-satisfiable `LinearEqInstance V ⊤ q` (`n ≥ 3`, `0 ≤ ε < 1/2`), plurality rule `tie`; exact match. | At least `n/2` pivots (probability `≥ 1/2`) satisfy `unsatCount ≤ m * (ε + randVotingConst32 ε * ε^2)` (and sharpened `randVotingConst24`), with right limits `32` and `24` as `ε → 0⁺`; generalizes slightly with sharp `24`. | `LinearEqInstance`, `votingFin`, `randVotingConst24`, `randVotingConst32`. | Markov counting on pivot red degrees (`card_pivots_low_redDeg`); exact `1/2` probability. | `GENERALIZES` |
| Theorem 3.8 (`main.tex:789–795`) | `voting_ugc_main`, `tendsto_votingConst` | `(1 - ε)`-satisfiable `UniqueGamesInstance V ⊤ Q` (`n ≥ 3`, `0 ≤ ε < 1/2`, `[Nonempty Q]`), plurality rule `tie`; exact match. | `votingBestVal I tie ≤ m * (ε + votingConst ε * ε^2)` with `votingConst ε → 16` as `ε → 0⁺`; exact match. | `UniqueGamesInstance`, `votingBestVal`, `votingConst`. | Non-vacuous on arbitrary finite alphabet `Q` (`|Q| ≥ 2`, `n ≥ 3`). | `FAITHFUL` |
| Claim B.2 (`main.tex:1193–1195`) | `dense_pivot_not_flipped`, `dense_not_flipped_of_not_flippable` | `(1 - δ)`-everywhere-dense `G`, `UniqueGamesInstance V G Q`, good pivot `p`, plurality rule `tie`; exact match. | Non-flippable vertex (and pivot `p`) satisfies `denseVotingFin I tie p (opt p) v = opt v`; exact match. | `IsEverywhereDense`, `denseVotingFin`, `denseVoters`, `IsPluralityRule`. | Verified cleanly with pivot voting included (`denseVoters`). | `FAITHFUL` |
| Claim B.3 (`main.tex:1209–1211`) | `dense_card_flippable_le` | `(1 - δ)`-everywhere-dense `G`, `UniqueGamesInstance V G Q`, `ε + δ < 1/2`, `ν = 2/(1 - 2ε - 2δ)`; exact match. | Number of flippable vertices is at most `ε ν n`; exact match. | `IsEverywhereDense`, `denseVoters`, `card_denseVoters_ge`. | Guarded denominator `1 - 2ε - 2δ > 0`; non-vacuous via `tripartite_nonvacuity`. | `FAITHFUL` |
| Claim B.4 (`main.tex:1245–1248`) | `refute_dense_charges` (and repaired `dense_charge_le_repaired`) | All standing + local hypotheses of Appendix B (`tripartiteCounterexample 40`, `δ = 1/3`, `OPT ≡ 0`, pivot `p` with `r = 0 ≤ ε d(p)`, any plurality rule `tie`). | Refutes `charge(v₁) ≤ 2ε(n-1) + ενn` (actual net charge `36` vs `< 15`, due to omitted `N_v \ N_p` abstaining neighbors); repaired bound `dense_charge_le_repaired` proved separately. | `tripartiteCounterexample`, `densePosCharge`, `denseNegChargeUnique`, `IsEverywhereDense`. | Joint standing-hypothesis non-vacuity proved by `tripartite_nonvacuity`; `0`-sorry disproof under standard Lean axioms. | `SOURCE_REFUTED (disproved by Papers.arxiv_2110_11851.refute_dense_charges; logged in README.md ## Formalization Notes)` |
| Claim B.5 (`main.tex:1303–1306`) | `refute_dense_main_lemma` (and repaired `dense_val_sub_opt_le_repaired`) | All standing hypotheses of Appendix B (`tripartiteCounterexample 200`, `n = 600`, `δ = 1/3`, `ε = 306/120000`, `ε + δ < 1/2`, any plurality rule `tie`). | Refutes `VAL - OPT_val ≤ OPT_val * 2εν(2+ν)/(1-δ) + ε^2 ν^2 n` (`VAL = 502`, `OPT_val = 306`); repaired bound proved in `DenseVoting.lean`. | `tripartiteCounterexample`, `denseVotingBestVal`, `IsEverywhereDense`. | Joint non-vacuity via `tripartite_nonvacuity`; `0`-sorry disproof under standard Lean axioms. | `SOURCE_REFUTED (disproved by Papers.arxiv_2110_11851.refute_dense_main_lemma; logged in README.md ## Formalization Notes)` |
| Lemma B.1 (`main.tex:1144–1149`) | `refute_dense_main_lemma` | All standing hypotheses of Appendix B (`tripartiteCounterexample 200`, `δ = 1/3`, `ε + δ < 1/2`, any plurality rule `tie`). | Refutes `VAL ≤ OPT_val * (1 + 2ν(2+ν)ε/(1-δ))` (`VAL = 502 > RHS`). | `tripartiteCounterexample`, `denseVotingBestVal`, `IsEverywhereDense`. | Joint non-vacuity via `tripartite_nonvacuity`; `0`-sorry disproof under standard Lean axioms. | `SOURCE_REFUTED (disproved by Papers.arxiv_2110_11851.refute_dense_main_lemma; logged in README.md ## Formalization Notes)` |
| Theorem 3.9 (`main.tex:859–865`) | `refute_dense_main_theorem` | Arbitrary function `c : ℝ → ℝ` with any finite right limit `L` at `0⁺`, all standing hypotheses (`0 < ε < 1/2`, `δ = 1/3`, `(1 - ε)`-satisfiable, `(1 - δ)`-everywhere-dense, any plurality rule `tie`). | Refutes `VAL ≤ m * (ε + c ε * ε^2) / (1 - δ)` on `tripartiteCounterexample t` for sufficiently large even `t ≥ 16`. | `tripartiteCounterexample`, `denseVotingBestVal`, `IsEverywhereDense`, `IsEpsSatisfiable`, `Filter.Tendsto`. | Joint non-vacuity via `tripartite_nonvacuity`; `0`-sorry disproof under standard Lean axioms; zero external downstream dependents. | `SOURCE_REFUTED (disproved by Papers.arxiv_2110_11851.refute_dense_main_theorem; logged in README.md ## Formalization Notes)` |
| Theorem 4.1 (`main.tex:879–883`, Karpinski–Schudy 2009 Thm 7) | `karpinski_schudy_max2csp`, `maxTwoCSPSteps_bound` | Any `MaxTwoCSP n q` (`0 < n`, `0 < q`) and `0 < τ`; exact match. | Expected satisfied value of `maxTwoCSPSampleAlgo` is `≥ maxOptVal - τ n^2` with step count `≤ C_1 n^2 + 2^{C_2 / τ^2}` (`maxTwoCSPSteps_bound`); exact match, proved unconditionally. | `MaxTwoCSP`, `maxTwoCSPSampleAlgo`, `maxTwoCSPSteps`, `PMF.uniformOfFintype`. | Genuine `MaxTwoCSP` carrier bridged to `UniqueGamesInstance` via `toMaxTwoCSP_maxOptVal_add_optVal`; zero custom axioms. | `FAITHFUL` |
| Theorem 4.2 (`main.tex:894–898`) | `ugc_ptas`, `ugcPTAS_steps_bound`, `linEq_ptas_quadratic_steps` | Constant alphabet `0 < q`, `3 ≤ n`, `0 < τ`, any `UniqueGamesInstance (Fin n) ⊤ (Fin q)`; exact match. | Expected unsatisfied count of `ugcPTASVal` is `≤ (1 + τ) * optVal` with step count `≤ C_1 n^3 + 2^{C_2 / τ^4}` (and `O(n^2) + 2^{O(1/τ^4)}` via randomized voting in `linEq_ptas_quadratic_steps`); exact match. | `ugcPTASVal`, `UniqueGamesInstance.votingBestVal`, `maxTwoCSPSampleAlgo`. | Wires directly to `voting_main_lemma` (Lemma 3.2) and `karpinski_schudy_max2csp` (Theorem 4.1). | `FAITHFUL` |
| Observation 4.3 (`main.tex:913–919`) | `superRobust_and_maxPTAS_implies_minPTAS`, `npo_ptas_of_complementary_max_ptas_and_superRobust` | Any minimization CSP family with complementary maximization PTAS and super-robust algorithm (`ε + O(ε^2)`); exact match. | Yields a `(1 + τ)`-PTAS for the minimization problem for every `τ > 0`; exact match. | Real/natural arithmetic on constraint counts and optimal values. | Direct case split on `optMin / numC < τ'` vs `≥ τ'`; non-vacuous and parameter-complete. | `FAITHFUL` |
| Theorem 5.1 (`main.tex:941–944`) | `minLinEqFull_two_npHard`, `minUniqueGamesFull_npHard` | `q = 2` for `MinLinEqFull 2`, any `2 ≤ q` for `MinUniqueGamesFull`; exact match (`q = 1` is trivially satisfiable). | Both `MinLinEqFull 2` and `MinUniqueGamesFull hq` are `NPHard` with respect to `encMinLinEqFull` / `encMinUniqueGamesFull` via unconditional `SimpleMaxCut ≤_p MinDisAgree2 ≤_p ...`; exact match. | `NPHard`, `PolyTimeReducible`, `MinDisAgree2`, `MinLinEqFull`, `MinUniqueGamesFull`, `SimpleMaxCut_npHard`. | Full `CslibFrontier` multi-tape TM polynomial-time certificates; `q = 3` intra-group edge fix verified (`skipPerm`); genuine decoded `UniqueGamesInstance` carrier. | `FAITHFUL` |
| Lemma C.1 (`main.tex:1384–1392`) | `doubleCloud_exists`, `doubleCloud_linearEq_exists` | Any positive integers `q, ℓ` (strictly generalizes paper's `ℓ > q`, `q ∣ ℓ`). | Existence of `C : Fin ℓ → Fin ℓ → ZMod q` (and `LinearEqInstance` on `K_{ℓ,ℓ}`) with `\|sat(C, x, y) - ℓ^2 / q\| ≤ √(log q + 2) * ℓ^(3/2)` for all `x, y`; generalizes with explicit constant. | `completeBipartiteGraph`, `bipartiteLinearEq`, `bipartiteSatCount`, `PMF.pi_sum_abs_sub_mean_ge_card_mul`. | Explicit Hoeffding + union bound over `q^{2ℓ}` labelings; non-vacuous for all `q, ℓ ≥ 1`. | `GENERALIZES` |
| Claims C.2, C.3, C.4 (`main.tex:1483–1486, 1490–1492, 1505–1507`) | `blowup_optVal_approx`, `blowupStar_optVal_le`, `le_blowupStar_optVal`, `blowupStar_optVal_eq` | Any `LinearEqInstance (Fin n) G q` (`0 < q`, `0 < k`), non-edge gadgets satisfying deviation bound `≤ E`; exact match. | `\|val(G^k) - val(G^k_⋆) - k^2 \|B\| (q-1)/q\| ≤ \|B\| E` and `val(G^k_⋆) = k^2 * val(G)`; exact match. | `blowupFull`, `blowupStar`, `blowupStarGraph`, `nonEdges`, `bipartiteSatCount`. | Exact bijections on `Sym2 (Fin n × Fin k)` and representative-averaging proof of Claim C.4. | `FAITHFUL` |
| Theorem 5.2 (`main.tex:955–957`) | `minLinEq_npHard`, `bpReducible_MinLinEq_MinLinEqFull`, `minLinEqFull_not_mem_P_unless_NP_subset_BPP`, `minLinEqFull_not_mem_P_of_not_NP_subset_BPP` | Any `2 ≤ q` (`q = 1` is trivial); exact match. | General-graph `MinLinEq q` is `NPHard`, `MinLinEq q ≤_r MinLinEqFull q` (`BPReducible`), and `MinLinEqFull q ∈ P → ∀ enc, NP enc ⊆ BPP enc` (i.e. unless `NP ⊆ BPP`, `MinLinEqFull q ∉ P`); exact match. | `BPReducible`, `bpReducible_iff`, `P`, `NP`, `BPP`, `NPHard`, `MinLinEq`, `MinLinEqFull`, `blowupReduce`. | Certified poly-time `blowupReduce` using `(blowupCoinPoly q)` coin flips and exact `bitsModPMF_bias` + Hoeffding union bound; zero custom axioms. | `FAITHFUL` |
