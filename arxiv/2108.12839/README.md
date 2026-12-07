# Restricted Positional Games (`arXiv:2108.12839v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Pranav Avadhanam and Siddhartha G. Jena, *Restricted Positional Games*
(`arXiv:2108.12839v1`).

## Formalization Notes

The notes below record two mathematical boundary discrepancies encountered while formalizing the
compiled LaTeX source of Pranav Avadhanam and Siddhartha G. Jena, *Restricted Positional Games*
(`arXiv:2108.12839v1`, `main.tex`).

### 1. Dimension Hypothesis $d \ge 2$ in the Section 4 Layer Halving Lemma (`main.tex`, lines 91–96)

- **Source location**: `arXiv:2108.12839v1`, Section 4, first unnumbered Lemma and proof
  (`main.tex`, lines 91–96).
- **Source statement**:
  > Every $2$-coloring of $[n]^d$ such that $\lceil \frac{n}{2} \rceil$ layers are colored by a
  > halving coloring $C$ and $\lfloor \frac{n}{2} \rfloor$ layers are colored by $C'$ is an element
  > of $TP_{C2T}(n, d)$.
- **Note**:
  1. **Statement at $d = 1$ ($n \ge 2$)**: When $d = 1$ and $n \ge 2$, the board $[n]^1$ is a
     single column of height $n$, and each $0$-dimensional layer $L_i \cong [n]^0$ consists of a
     single vertex. The unique halving coloring $C$ of $[n]^0$ assigns the first player's color
     (`true` / `"X"`) to that vertex, whereas its color-flip $C'$ assigns the second player's color
     (`false` / `"O"`). Assigning $C'$ to the bottom layer $L_1$ and $C$ to $\lceil n / 2 \rceil$
     of the remaining layers (with $C'$ on the remaining $\lfloor n / 2 \rfloor - 1$ layers) gives
     a $2$-coloring with $\lceil n / 2 \rceil$ layers colored by $C$ and $\lfloor n / 2 \rfloor$
     layers colored by $C'$. However, as observed in Section 3 (`main.tex`, line 64), the opening
     move of every Connect-Tac-Toe play must claim a vertex in $L_1$ with color `"X"`, so no
     coloring in $TP_{C2T}(n, 1)$ can color $L_1$ by `"O"`.
  2. **Intermediate count at $d = 2$ (`main.tex`, line 95)**: For odd $n \ge 3$, line 95 of the
     proof asserts that $\lfloor n^{d-1} / 2 \rfloor - \lceil n / 2 \rceil > |X|$ columns are
     available with opposite color in $L_w$ outside $X$. At $d = 2$, $\lfloor n / 2 \rfloor -
     \lceil n / 2 \rceil = -1$, so this inequality does not hold even when $|X| = 0$. Nevertheless,
     the lemma statement itself remains true for $d = 2$ (and all $d \ge 2$) because playing an
     unclaimed vertex from $X \subseteq L_{w-1}$ immediately unlocks the vertex directly above it
     in $L_w$, allowing an inductive cascade pairing across columns.
- **Formal counterexample in Lean**:
  - `Papers.arxiv_2108_12839.layerCompositeColoring_three_one_notMem_terminalPositions` and
    `Papers.arxiv_2108_12839.exists_layerCompositeColoring_notMem_terminalPositions_three_one`
    ([`LayerColoring.lean`](Papers/arxiv_2108_12839/LayerColoring.lean)): explicit counterexample on $[3]^1$ (`n = 3`,
    `d = 1`) with $L_1$ colored by $C'$ and $L_2, L_3$ colored by $C$.
  - `Papers.arxiv_2108_12839.exists_layerCompositeColoring_notMem_terminalPositions_dim_one`
    ([`LayerColoring.lean`](Papers/arxiv_2108_12839/LayerColoring.lean)): general counterexample at $d = 1$ for every
    $n \ge 2$.
- **Sharp amended statement and downstream impact**:
  - `Papers.arxiv_2108_12839.layerCompositeColoring_mem_terminalPositions_connectTacToeGame` and
    `Papers.arxiv_2108_12839.mem_terminalPositions_connectTacToeGame_of_layer_halving`
    ([`LayerColoring.lean`](Papers/arxiv_2108_12839/LayerColoring.lean)): proves the lemma for all $d \ge 2$.
  - `Papers.arxiv_2108_12839.forall_layerCompositeColoring_mem_terminalPositions_iff`
    ([`LayerColoring.lean`](Papers/arxiv_2108_12839/LayerColoring.lean)): proves that for $n, d \ge 1$, the property holds
    for all halving layer colorings $C$ and layer selections if and only if $d \ge 2$ or $n = 1$.
  - Because $\mathrm{HJ}_{\mathrm{C2T}}(n) \ge 2$ for every $n \ge 2$
    (`Papers.arxiv_2108_12839.two_le_c2tHalesJewett`), the proof of the main theorem (`main.tex`,
    lines 103–109) invokes this lemma only at dimension $d = \mathrm{HJ}_{\mathrm{C2T}}(n) \ge 2$,
    so the headline bound $\mathrm{HJ}_{\mathrm{C2T}}(n) > (n - 6) / (4 \log_2 n)$ holds without
    modification (`Papers.arxiv_2108_12839.c2tHalesJewett_gt_sub_six_div_four_mul_logb` in
    [`HalesJewettC2T.lean`](Papers/arxiv_2108_12839/HalesJewettC2T.lean)).

### 2. Side-Length Hypothesis $n \ge 2$ in the Section 4 Folklore Geometric-Line-Count Lemma (`main.tex`, lines 97–102)

- **Source location**: `arXiv:2108.12839v1`, Section 4, Lemma `[Folklore]` (`main.tex`, lines
  97–102).
- **Source statement**:
  > There are $\frac{(n+2)^d-n^d}{2}$ geometric lines in the $[n]^d$ board.
- **Note**: When $n = 1$, the increasing progression $(1, \dots, n)$, decreasing progression
  $(n, \dots, 1)$, and constant progression $(a, \dots, a)$ in each coordinate coincide as the
  singleton sequence $(1)$, and the unique geometric line on $[1]^d$ has only one vertex (so it does
  not admit two distinct orientations). Consequently, there is only $1$ geometric line in $[1]^d$
  for every $d$, whereas $((1 + 2)^d - 1^d) / 2 = (3^d - 1) / 2 \ne 1$ whenever $d \ne 1$ (for
  example, at $n = 1, d = 2$, $[1]^2$ contains $1$ geometric line rather than
  $((1 + 2)^2 - 1^2) / 2 = 4$). For $n \ge 2$, the three coordinate progressions are pairwise
  distinct and each geometric line has two opposite orientations, so the stated formula holds.
- **Formalization and downstream impact**:
  - `Combinatorics.card_geometricLines` and `Combinatorics.two_mul_card_geometricLines_add_pow`
    ([`PaperLib/Combinatorics/PositionalGame/GeometricLine.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/PositionalGame/GeometricLine.lean)):
    proves the line-count identity under the side-length guard $n \ge 2$, while
    `Combinatorics.card_geometricLines_one` records the $n = 1$ boundary case (`1` geometric line
    in $[1]^d$).
  - Because the main logarithmic lower bound (`Papers.arxiv_2108_12839.c2tHalesJewett_gt_sub_six_div_four_mul_logb`)
    requires $n \ge 2$ (so that $\log_2 n > 0$), `Papers.arxiv_2108_12839.geometricLines_trichotomy`
    and the main theorem in [`HalesJewettC2T.lean`](Papers/arxiv_2108_12839/HalesJewettC2T.lean) apply without change.

## Source & Attribution

- **Title**: Restricted Positional Games
- **Authors**: Pranav Avadhanam, Siddhartha G. Jena
- **Copyright**: Copyright © 2021 Pranav Avadhanam, Siddhartha G. Jena (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2108.12839 (`arXiv:2108.12839v1`, submitted 2021-08-29)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided under `CC BY 4.0` without warranties
  of any kind (see Section 5 of `CC BY 4.0`,
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2108_12839/*.lean`,
  together with this `README.md`, are an AI-generated formalization adapted from `arXiv:2108.12839v1`,
  translating its mathematical definitions, statements, and proofs into Lean 4 (distributed under
  Apache-2.0). No endorsement by or affiliation with the original authors or copyright holders is
  implied.

## Mathematical Scope & Verification Status

All compiled definitions, lemmas, corollaries, and theorems in Sections 1–4 of `arXiv:2108.12839v1`
— including the cited classical pillars (Nash / Hales–Jewett Strategy-Stealing, the Hales–Jewett
theorem and strict dimension-threshold corollary, the folklore geometric line count, and the
Beck–Pegden–Vijay exponential lower bound on the geometric and halving Hales–Jewett numbers) as
well as all Connect-Tac-Toe (`C2T`) play enumerations, terminal-position separations, the repaired
layer halving lemma, and the main logarithmic lower bound on $\mathrm{HJ}_{\mathrm{C2T}}(n)$ — are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with zero `sorry`s and zero custom or `megatheorem` axioms.

Two minor boundary omissions in Section 4 — the dimension guard $d \ge 2$ in the layer halving
lemma (`main.tex`, lines 91–96) and the side-length guard $n \ge 2$ in the folklore
geometric-line-count lemma (`main.tex`, lines 97–102) — are documented in `## Formalization Notes`
with explicit $d = 1$ and $n = 1$ boundary statements; because $\mathrm{HJ}_{\mathrm{C2T}}(n) \ge 2$
for all $n \ge 2$, the paper's main theorem holds without modification.

## Module Overview

| Module | Scope |
|:--- |:--- |
| [`PaperLib/Combinatorics/PositionalGame/GeometricLine.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/PositionalGame/GeometricLine.lean) | Geometric lines in $[n]^d$, direction-word bijection and line count $((n + 2)^d - n^d) / 2$ ($n \ge 2$), proper and halving $2$-colorings, $n^d$ Tic-Tac-Toe achievement game, $\mathrm{HJ}(n)$ and $\mathrm{HJ}_{1/2}(n)$, strict threshold corollary, and soft existential first-player-win criterion |
| [`PaperLib/Combinatorics/PositionalGame/BeckPegdenVijay.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/PositionalGame/BeckPegdenVijay.lean) | Proof under standard Lean axioms of the Beck–Pegden–Vijay exponential lower bound $\mathrm{HJ}(n) \ge \mathrm{HJ}_{1/2}(n) \ge 2^{(n - 2)/4} / (3(n - 2)^4)$ ($n \ge 3$) via coordinate-flip involutions, linear-and-quadratic centered coordinate sums, and the symmetric Lovász Local Lemma |
| [`RestrictedGame.lean`](Papers/arxiv_2108_12839/RestrictedGame.lean) | Sections 1 & 3: general restricted positional games $(X, F, \mathcal{A})$, valid partial and full plays, unrestricted factorial play count, stone sets and terminal positions, game-tree strategy predicates, finite determinacy, and equivalence with `Combinatorics.MoverWins` / `Combinatorics.MoverDraws` |
| [`ConnectTacToe.lean`](Papers/arxiv_2108_12839/ConnectTacToe.lean) | Sections 2 & 3: generalized columns and layers on $[n]^d$, gravity-restricted available moves $\mathcal{A}$, `ticTacToeGame` and `connectTacToeGame`, $3^3$ worked partial play, exact play count $|\mathrm{Pl}_{\mathrm{C2T}}(n, d)| = (n^d)! / (n!)^{n^{d-1}}$, and strict terminal-position inequality $|\mathrm{TP}_{\mathrm{C2T}}(n, d)| < |\mathrm{TP}_{\mathrm{3T}}(n, d)|$ for $n, d > 1$ |
| [`LayerColoring.lean`](Papers/arxiv_2108_12839/LayerColoring.lean) | Section 4: boolean color-flips $C'$, composite layer colorings, horizontal and vertical line non-monochromaticity, $d = 1$ counterexamples, and the sharp $d \ge 2$ layer halving theorem (with exact characterization $d \ge 2 \lor n = 1$) |
| [`HalesJewettC2T.lean`](Papers/arxiv_2108_12839/HalesJewettC2T.lean) | Section 4: win numbers $w(n)$ and $w_{\mathrm{C2T}}(n)$, Strategy-Stealing for $n^d$ Tic-Tac-Toe, $\mathrm{HJ}_{\mathrm{C2T}}(n) \le \mathrm{HJ}_{1/2}(n) \le \mathrm{HJ}(n)$, cross-layer geometric line decomposition, greedy layer-by-layer halving, and the main theorem $\mathrm{HJ}_{\mathrm{C2T}}(n) > (n - 6) / (4 \log_2 n)$ ($n \ge 2$) |

## Source-to-Lean Correspondence

| Compiled Source Item (`main.tex`) | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Strong positional games, plays, partial plays, positions, terminal positions (Sec. 1 & 3, lines 32–33, 57) | `Papers.arxiv_2108_12839.RestrictedPositionalGame`, `Papers.arxiv_2108_12839.unrestrictedPositionalGame`, `Papers.arxiv_2108_12839.RestrictedPositionalGame.IsValidPartialPlay`, `Papers.arxiv_2108_12839.RestrictedPositionalGame.plays`, `Papers.arxiv_2108_12839.partialPosition`, `Papers.arxiv_2108_12839.terminalPosition`, `Papers.arxiv_2108_12839.RestrictedPositionalGame.terminalPositions` | `RestrictedGame` |
| Geometric lines in $[n]^d$ and $n^d$ Tic-Tac-Toe (Sec. 1, line 39) | `Combinatorics.IsGeometricLine`, `Combinatorics.geometricLines`, `Papers.arxiv_2108_12839.ticTacToeGame`, `Papers.arxiv_2108_12839.card_plays_ticTacToeGame` | `GeometricLine`, `ConnectTacToe` |
| Definition [Connect-Tac-Toe] & $3^3$ example (Sec. 2, lines 43–55) | `Papers.arxiv_2108_12839.gridColumn`, `Papers.arxiv_2108_12839.connectTacToeAvailableSet`, `Papers.arxiv_2108_12839.connectTacToeGame`, `Papers.arxiv_2108_12839.isValidPartialPlay_connectTacToeGame_p33`, `Papers.arxiv_2108_12839.card_available_connectTacToeGame_p33` | `ConnectTacToe` |
| Lemma: $\lvert \mathrm{Pl}_{\mathrm{C2T}}(n, d) \rvert = \lvert \mathrm{Pl}_{\mathrm{3T}}(n, d) \rvert / (n!)^{n^{d-1}}$ (Sec. 3, lines 58–63) | `Papers.arxiv_2108_12839.plays_connectTacToeGame_subset`, `Papers.arxiv_2108_12839.card_plays_connectTacToeGame_mul`, `Papers.arxiv_2108_12839.card_plays_connectTacToeGame`, `Papers.arxiv_2108_12839.card_plays_connectTacToeGame_eq_div_factorial`, `Papers.arxiv_2108_12839.card_plays_connectTacToeGame_eq_multinomial` | `ConnectTacToe` |
| Halving colorings, layers $L_i$, and $\lvert \mathrm{TP}_{\mathrm{C2T}}(n, d) \rvert < \lvert \mathrm{TP}_{\mathrm{3T}}(n, d) \rvert$ for $n, d > 1$ (Sec. 3, line 64) | `Combinatorics.IsHalvingColoring`, `Papers.arxiv_2108_12839.gridLayer`, `Papers.arxiv_2108_12839.mem_terminalPositions_ticTacToeGame_iff`, `Papers.arxiv_2108_12839.card_terminalPositions_ticTacToeGame`, `Papers.arxiv_2108_12839.notMem_terminalPositions_connectTacToeGame_of_bottom_false`, `Papers.arxiv_2108_12839.card_terminalPositions_connectTacToeGame_lt` | `GeometricLine`, `ConnectTacToe` |
| Win numbers $w(n)$, $w_{\mathrm{C2T}}(n)$ & soft existential criterion (Sec. 4, line 71) | `Papers.arxiv_2108_12839.winNumber3T`, `Papers.arxiv_2108_12839.winNumberC2T`, `Papers.arxiv_2108_12839.winNumber3T_le_geometricHalesJewett`, `Papers.arxiv_2108_12839.firstPlayerWins_ticTacToeGame_halvingHalesJewett`, `Papers.arxiv_2108_12839.firstPlayerWins_ticTacToeGame_of_geometricHalesJewett_le` | `GeometricLine`, `HalesJewettC2T` |
| Theorem [Strategy-Stealing] (Sec. 4, lines 72–75) | `Combinatorics.moverDraws_ticTacToe`, `Papers.arxiv_2108_12839.firstPlayerDrawsOrWins_ticTacToeGame` | `GeometricLine`, `HalesJewettC2T` |
| Theorem [Hales–Jewett] (Sec. 4, lines 76–78) | `Combinatorics.geometricHalesJewett`, `Combinatorics.one_le_geometricHalesJewett`, `Combinatorics.not_isProperGeometricColoring_geometricHalesJewett`, `Combinatorics.exists_isProperGeometricColoring_of_lt_geometricHalesJewett` | `GeometricLine` |
| Corollary [$\mathrm{HJ}(n)$ is a strict threshold] (Sec. 4, lines 80–85) | `Combinatorics.not_isProperGeometricColoring_of_geometricHalesJewett_le`, `Combinatorics.exists_isProperGeometricColoring_of_lt_geometricHalesJewett`, `Combinatorics.exists_isProperGeometricColoring_of_lt_geometricHalesJewett_of_two_le` | `GeometricLine` |
| $\mathrm{HJ}(n) \ge \mathrm{HJ}_{1/2}(n) \ge \mathrm{HJ}_{\mathrm{C2T}}(n)$ (Sec. 4, line 86) | `Combinatorics.halvingHalesJewett`, `Papers.arxiv_2108_12839.c2tHalesJewett`, `Papers.arxiv_2108_12839.c2tHalesJewett_le_halvingHalesJewett_le_geometricHalesJewett` | `GeometricLine`, `HalesJewettC2T` |
| Theorem [Beck–Pegden–Vijay] (Sec. 4, lines 87–89) | `Combinatorics.beck_pegden_vijay`, `Combinatorics.beck_pegden_vijay_halvingHalesJewett`, `Combinatorics.beck_pegden_vijay_geometricHalesJewett` | `BeckPegdenVijay`, `HalesJewettC2T` |
| Color-flip $C'$ and Layer Halving Lemma (Sec. 4, lines 90–96; see `## Formalization Notes`) | `Papers.arxiv_2108_12839.colorFlip`, `Papers.arxiv_2108_12839.exists_layerCompositeColoring_notMem_terminalPositions_three_one`, `Papers.arxiv_2108_12839.layerCompositeColoring_mem_terminalPositions_connectTacToeGame`, `Papers.arxiv_2108_12839.mem_terminalPositions_connectTacToeGame_of_layer_halving`, `Papers.arxiv_2108_12839.forall_layerCompositeColoring_mem_terminalPositions_iff` | `LayerColoring` |
| Lemma [Folklore]: $((n + 2)^d - n^d) / 2$ geometric lines (Sec. 4, lines 97–102; see `## Formalization Notes`) | `Combinatorics.isGeometricLine_iff_exists_word`, `Combinatorics.revGeometricWord_ne_self`, `Combinatorics.image_geometricLineOfWord_eq_iff`, `Combinatorics.two_mul_card_geometricLines_add_pow`, `Combinatorics.card_geometricLines`, `Combinatorics.card_geometricLines_one` | `GeometricLine` |
| Theorem: $\mathrm{HJ}_{\mathrm{C2T}}(n) > (n - 6) / (4 \log_2 n)$ (Sec. 4, lines 103–109) | `Papers.arxiv_2108_12839.div_two_lt_log_add_two_c2tHalesJewett`, `Papers.arxiv_2108_12839.cast_div_two_lt_logb_add_two_c2tHalesJewett`, `Papers.arxiv_2108_12839.c2tHalesJewett_gt_sub_six_div_four_mul_logb`, `Papers.arxiv_2108_12839.c2tHalesJewett_and_beck_pegden_vijay_bounds` | `HalesJewettC2T` |
