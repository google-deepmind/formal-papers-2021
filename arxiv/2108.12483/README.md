# Rigid Folding Equations of Degree-6 Origami Vertices (`arXiv:2108.12483v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Johnna Farnham, Thomas C. Hull, and Aubrey Rumbolt,
*"Rigid folding equations of degree-6 origami vertices"* (`arXiv:2108.12483v2`, *Proceedings of the
Royal Society A*, DOI `10.1098/rspa.2022.0051`).

## Scope

Every compiled theorem, example, table entry, and explicit rigid-folding equation in
`FHR-degree-6-origami-2.tex` is formalized and proved under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

Local discrepancies discovered in the source manuscript (the bird's-foot remark in Section 2, the
$k = 4$ count and missing $k = 3$ pattern `(111232)` in Table 1 / Section 4.3, sign/factor typos in
the proof of Theorem 4.1, omitted factor/formatting typos in Theorem 4.3, the Mode 2 signs in
Theorem 4.4, and intermediate matrix displays in Sections 4.5–4.6) are each formally refuted by
explicit counterexamples and proved in their sharp repaired form; see
[Formalization Notes](#formalization-notes). Section 5 (Conclusion / open questions) and numerical simulation plots
carry no formal theorem obligations.

## Source & Attribution

- **Title**: *Rigid folding equations of degree-6 origami vertices*
- **Author(s)**: Johnna Farnham, Thomas C. Hull, Aubrey Rumbolt
- **Copyright**: Copyright © 2022 Johnna Farnham, Thomas C. Hull, Aubrey Rumbolt (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.12483 (`arXiv:2108.12483v2`); DOI: https://doi.org/10.1098/rspa.2022.0051; *Proceedings of the Royal Society A*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Reusable Library Addition

- `PaperLib/Combinatorics/Enumerative/BraceletPattern.lean` (`Combinatorics.BraceletPattern n k`):
  general theory of $k$-color $n$-bead bracelet patterns (surjective colorings of $\mathbb{Z}/n\mathbb{Z}$
  modulo $D_n \times S_k$), exact cardinalities for small $(n, k)$, and explicit pattern representatives.

## Paper Module Map

All paper declarations live inside `namespace Papers.arxiv_2108_12483` and are re-exported by
`Papers/arxiv_2108_12483.lean`.

| Module | Paper Section / Content |
| :--- | :--- |
| `Papers/arxiv_2108_12483/Basic.lean` | §2: Single-vertex crease patterns, `SO(3)` crease rotations, rigid folded states, configuration space, Belcastro–Hull closure (`eq:R=I`). |
| `Papers/arxiv_2108_12483/SecondOrder.lean` | §2: 1st- and 2nd-order Taylor expansion of the rotation product (`eq:2nd-order`). |
| `Papers/arxiv_2108_12483/Realizability.lean` | §2: Parameterized rigid foldings, non-flat-fold angle bounds, local realizability near `0`, and `g60Pattern`. |
| `Papers/arxiv_2108_12483/DegreeFour.lean` | §2: Theorem 2.1 (`thm:deg4`), bird's-foot remark & erratum, Example 2.1 Trifold (`ex:trifold`, `eq:trifold`). |
| `Papers/arxiv_2108_12483/BraceletClassification.lean` | §3: Table 1 (`table1`) bracelet pattern counts ($k = 1, \dots, 6$), `(123232)` collapse, and 2nd-order classification on `g60Pattern`. |
| `Papers/arxiv_2108_12483/Pattern111232.lean` | §3 / §4.3: Global 1-DOF non-self-intersecting rigid folding realization of `(111232)` on `g60Pattern`. |
| `Papers/arxiv_2108_12483/GeneralizedTrifold.lean` | §4.1: Theorem 4.1 (`thm:gentrifold`), trace factorization (`eq:gentri1`), Mode 1 & Mode 2 (`eq:gentrifold`). |
| `Papers/arxiv_2108_12483/BowTieAndOpposites.lean` | §4.2–4.3: Theorem 4.2 (`thm:genbowtie`, `eq:genbowtie`) via vertex splitting; 2-DOF generalized opposites (`eq:opp1`) and bow-tie slices. |
| `Papers/arxiv_2108_12483/IglooConfig.lean` | §4.4: Theorem 4.3 (`thm:iglooconfig`, `eq:iglooconfig1`, `eq:iglooconfig2`, `eq:iglooprod2`) and 2-DOF realization of $I_{\alpha,\beta}$. |
| `Papers/arxiv_2108_12483/IglooModes.lean` | §4.4: Theorem 4.4 (`thm:genigloo`) parallel-pleat Mode 1 & Mode 2 (counterexample + repair) and $\beta = \pi/2$, $\alpha = \pi/2$ degenerations. |
| `Papers/arxiv_2108_12483/ReschTessellation.lean` | §4.4: Example 4.1 (`ex:Resch`) coupled 7-vertex 1-DOF Resch triangle twist tessellation. |
| `Papers/arxiv_2108_12483/TwoPair.lean` | §4.5: Theorem 4.5 (`thm:112234`, `eq:2pair3`–`eq:2pair6`) and swap symmetry on `g60Pattern`. |
| `Papers/arxiv_2108_12483/TwoPairExistence.lean` | §4.5: Non-self-intersecting 1-DOF rigid folding existence for `(112234)` on `g60Pattern`. |
| `Papers/arxiv_2108_12483/GeneralCase.lean` | §4.6: Fully general `(123456)` (`eq:gen1`–`eq:gen4`), inadmissible region, and almost-general `(112345)`. |

## Main Paper-to-Lean Correspondence

| Paper Item (`FHR-degree-6-origami-2.tex`) | Primary Lean Declarations (`Papers.arxiv_2108_12483.*`) |
| :--- | :--- |
| §2 Belcastro–Hull closure (`eq:R=I`) | `belcastroHullProduct_eq_one_of_isRigidFoldedState`, `InConfigSpace.belcastroHullProduct_eq_one` |
| §2 2nd-order Taylor identity (`eq:2nd-order`) | `secondOrder_taylor_eq`, `firstOrderMatrix_eq_zero_iff`, `secondOrderVelMatrix_eq_zero_iff` |
| Theorem 2.1 (`thm:deg4`) | `belcastroHullProduct_deg4Pattern_eq_one_iff`, `inConfigSpace_deg4Pattern_imp`, `exists_deg4_mode1_rigidFolding`, `exists_deg4_mode2_rigidFolding` |
| §2 Bird's-foot remark (see [Formalization Notes](#formalization-notes)) | `deg4MultP_ne_deg4MultQ_of_birdsFoot`, `inConfigSpace_birdsFootPattern_imp`, `exists_birdsFoot_book_rigidFolding` |
| Example 2.1 Trifold (`ex:trifold`, `eq:trifold`) | `secondOrderVelMatrix_g60_trifold_eq_zero_iff`, `trifold_mode_of_isRigidFolding`, `exists_trifold_mode1_rigidFolding`, `exists_trifold_mode2_rigidFolding` |
| §3 Table 1 (`table1`) & `(123232)` collapse | `card_braceletPattern_six_{one..six}`, `admitsSecondOrderG60_six_{one..six}_iff`, `secondOrderVelMatrix_g60Pattern_pattern123232_iff`, `exists_isRigidFolding_pattern111232` |
| Theorem 4.1 (`thm:gentrifold`, `eq:gentrifold`) | `trace_genTrifoldStep_eq_factor_mul`, `genTrifold_mode_of_isRigidFolding`, `exists_genTrifold_mode1_rigidFolding`, `exists_genTrifold_mode2_rigidFolding` |
| Theorem 4.2 (`thm:genbowtie`, `eq:genbowtie`) | `belcastroHullProduct_genBowTieMode1_of_birdsFoot`, `belcastroHullProduct_genBowTieMode2_of_deg4`, `genBowTieMode{1,2}_of_isRigidFolding`, `exists_genBowTie_mode{1,2}_rigidFolding` |
| §4.3 Generalized opposites (`eq:opp1`) | `secondOrderVelMatrix_genOpposites_eq_zero_iff`, `genOpposites_eq_of_isRigidFolding`, `exists_genOpposites_inConfigSpace_2dof`, `genOpposites_eq_bowTie_mode{1,2_of_eq_three,2_of_eq_two}` |
| Theorem 4.3 (`thm:iglooconfig`, `eq:iglooconfig1`–`2`) | `thm_iglooconfig_necessity`, `thm_iglooconfig_tan_of_inConfigSpace`, `belcastroHullProduct_genIglooPattern_eq_one_of_eqs`, `exists_genIgloo_twoDOF_inConfigSpace` |
| Theorem 4.4 (`thm:genigloo`) & Note 4 | `iglooMode1_tan_rho{1_div_four,2_sub_rho4,3_div_two}`, `exists_genIgloo_mode1_rigidFolding`, `thm_genigloo_mode2_paper_counterexample`, `iglooMode2_tan_rho{1_div_four,2_add_rho4,3_div_two}`, `exists_genIgloo_mode2_rigidFolding`, `iglooMode{1,2}_{beta,alpha}_pi_div_two` |
| Example 4.1 Resch tessellation (`ex:Resch`) | `resch_center_trifold_mode1`, `resch_inner_matches_center`, `resch_outer_matches_center_and_inner`, `exists_resch_coupled_rigidFolding` |
| Theorem 4.5 (`thm:112234`, `eq:2pair3`–`5`) | `twoPair_matrix_eq_iff`, `twoPair_eq_{three,four,five}`, `thm_112234`, `twoPair_inConfigSpace_swap_iff`, `exists_twoPair_isRigidFolding`, `exists_twoPair_inConfigSpace` |
| §4.6 Fully & almost general (`eq:gen1`–`4`) | `general_cos_rho2_eq`, `general_rho1_eq`, `general_rho1_eq_of_small`, `not_inConfigSpace_general_zero_half_pi`, `almostGeneral_cos_rho2_eq`, `almostGeneral_rho1_eq` |

## Formalization Notes

This document records verified mathematical discrepancies found in the compiled LaTeX source
`FHR-degree-6-origami-2.tex` of Johnna Farnham, Thomas C. Hull,
and Aubrey Rumbolt, *"Rigid folding equations of degree-6 origami vertices"* (`arXiv:2108.12483v2`,
*Proc. R. Soc. A*, DOI `10.1098/rspa.2022.0051`). Each discrepancy below is a local, repairable
error for which we provide both a formal counterexample to the literal printed claim and a formal
proof of the corrected statement under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

---

### 1. Bird's-foot specialization remark (`FHR-degree-6-origami-2.tex:98`)

- **Literal statement**: In Section 2 (``), the remark for the bird's-foot
  specialization $\alpha = \beta < \pi/2$ of Theorem 2.1 (``) states that
  $p(\alpha,\beta) = q(\alpha,\beta)$ and that consequently there is only one rigid folding mode.
- **Discrepancy & counterexample**: At $\alpha = \beta \in (0, \pi/2)$,
  $p(\alpha,\alpha) = \cos \alpha > 0$ (`Papers.arxiv_2108_12483.deg4MultP_self`) whereas
  $q(\alpha,\alpha) = 0$ (`Papers.arxiv_2108_12483.deg4MultQ_self`), so
  $p(\alpha,\alpha) \neq q(\alpha,\alpha)$
  (`Papers.arxiv_2108_12483.deg4MultP_ne_deg4MultQ_of_birdsFoot`, concrete instance at
  $\alpha = \pi/4$ in `Papers.arxiv_2108_12483.deg4MultP_ne_deg4MultQ_pi_div_four`).
- **Correction**: The bird's-foot vertex actually admits two distinct rigid folding modes: Mode 1
  ($\rho_1 = -\rho_3$, $\rho_2 = \rho_4$, $\tan(\rho_1/2) = \cos\alpha \tan(\rho_2/2)$) and a
  second book-fold mode along the collinear crease pair $(c_1, c_3)$ with $\rho_1 = \rho_3$ and
  $\rho_2 = \rho_4 = 0$ (`Papers.arxiv_2108_12483.belcastroHullProduct_birdsFootPattern_eq_one_iff`,
  `Papers.arxiv_2108_12483.inConfigSpace_birdsFootPattern_imp`,
  `Papers.arxiv_2108_12483.exists_birdsFoot_book_rigidFolding`).

---

### 2. Table 1 count of 4-color 6-bead bracelet patterns (`FHR-degree-6-origami-2.tex:180`)

- **Literal statement**: Row $k = 4$, column 2 of Table 1 (``) lists `10`
  $4$-color bracelet patterns on 6 beads.
- **Discrepancy & counterexample**: Under the dihedral group $D_6$ acting on positions and $S_4$
  acting on color labels, there are exactly $11$ surjective $4$-color bracelet patterns on 6 beads,
  not $10$ (`Papers.arxiv_2108_12483.card_braceletPattern_six_four`,
  `Papers.arxiv_2108_12483.card_braceletPattern_six_four_ne_ten`).
- **Correction**: The exact counts for $k = 1, \dots, 6$ are $(1, 7, 14, 11, 3, 1)$, and the
  second-order classification of rigid foldings for $k = 4$ still yields exactly the two patterns
  `(123432)` (igloo) and `(112234)` (two pair)
  (`Papers.arxiv_2108_12483.admitsSecondOrderG60_six_four_iff`).

---

### 3. Table 1 ($k = 3$) and Section 4.3 uniqueness claim for `(123123)` (`FHR-degree-6-origami-2.tex:179, 273`)

- **Literal statement**: Row $k = 3$ of Table 1 (``, line 179) lists only `1` rigid
  folding pattern `(123123)`, and Section 4.3 (``, line 273) states that `(123123)`
  is the only 3-color bracelet pattern whose rigid folding symmetry for $G_{60}$ does not reduce to
  the trifold, the bow tie, or fail to rigidly fold.
- **Discrepancy & counterexample**: The 3-color bracelet pattern `(111232)` (i.e., folding angles
  $(\rho_1, \rho_1, \rho_1, \rho_2, \rho_3, \rho_2)$ with $\rho_1, \rho_2, \rho_3$ pairwise
  distinct) admits both a non-trivial 2nd-order velocity solution on $G_{60}$
  (`Papers.arxiv_2108_12483.admitsSecondOrderG60_six_three_iff`,
  `Papers.arxiv_2108_12483.oppositesBracelet_ne_pattern111232`) and a genuine 1-DOF
  non-self-intersecting global rigid folding on $G_{60}$ with all three angle values strictly
  distinct (`Papers.arxiv_2108_12483.exists_isRigidFolding_pattern111232`,
  `Papers.arxiv_2108_12483.exists_inConfigSpace_pattern111232`).
- **Correction**: Exactly two 3-color bracelet patterns on $G_{60}$ admit genuine 3-color rigid
  foldings: `(123123)` (opposites, 2-DOF) and `(111232)` (1-DOF). All other 3-color patterns either
  have no non-trivial 2nd-order solution or collapse to fewer colors.

---

### 4. Proof of Theorem 4.1 (``): sign and factor selection (`FHR-degree-6-origami-2.tex:226, 233`)

- **Literal statements**:
  1. Line 226 writes the linear-in-cosine term of $\mathrm{Tr}(M)$ in `` as
     $-\cos(\beta - \pi/6)\sin\beta(\cos\rho_1 - \cos\rho_2)$.
  2. Line 233 asserts that at $\rho_1 = \rho_2 = 0$ the second factor (`... - 1`) in
     `` evaluates to $-2$ and that the first factor (`... + 1`) gives the
     configuration space.
- **Discrepancies & counterexamples**:
  1. At $\beta = \pi/3$ and $\rho_1 = \rho_2 = 0$, the literal minus sign gives $\mathrm{Tr}(M)$
     distinct from the true trace (`Papers.arxiv_2108_12483.genTrifold_trace_paper_minus_ne`).
  2. Using the principal positive square root $\sqrt{(\cos\beta - 1)(S - 1)} > 0$ on
     $\beta \in (0, 2\pi/3)$, the common bracket evaluates to $+1$ at $\rho_1 = \rho_2 = 0$
     (`Papers.arxiv_2108_12483.genTrifoldFactor_zero_zero`), so the first factor evaluates to $+2$
     (`Papers.arxiv_2108_12483.genTrifold_first_factor_zero_zero`) and the second factor vanishes
     (`Papers.arxiv_2108_12483.genTrifold_second_factor_zero_zero`).
- **Correction**: Replacing $(\cos\rho_1 - \cos\rho_2)$ by $(\cos\rho_1 + \cos\rho_2)$ gives the
  exact trace (`Papers.arxiv_2108_12483.trace_genTrifoldStep`) and exact factorization
  (`Papers.arxiv_2108_12483.trace_genTrifoldStep_eq_factor_mul`), whose second factor yields the
  stated Theorem 4.1 equation `` verbatim
  (`Papers.arxiv_2108_12483.genTrifold_second_factor_eq_zero_iff`,
  `Papers.arxiv_2108_12483.genTrifold_mode_of_isRigidFolding`).

---

### 5. Theorem 4.3 (``): omitted factor in `` and formatting typos in `` (`FHR-degree-6-origami-2.tex:343-350, 371`)

- **Literal statements**:
  1. In `` (line 371), the leading term on the left-hand side is printed as
     $\cos\alpha(\cos\beta\cos\rho_2\cos\rho_3 - \sin\rho_2\sin\rho_3)$, omitting a factor of
     $\sin(\alpha+\beta)$.
  2. In `` (lines 343–350), the term
     $-\sin\alpha\cos\alpha(\cos\rho_2 - 1)(\cos^2(\alpha+\beta)\cos\rho_3 + \sin^2(\alpha+\beta))$
     is placed inside the parentheses multiplied by $\sin\alpha\cos(\alpha+\beta)$, and the
     denominator omits a `+` sign between $\sin\alpha\sin\rho_2\cos\rho_3$ and
     $(\sin\alpha\cos\beta\cos\rho_2 + \cos\alpha\sin\beta)\sin\rho_3$.
- **Discrepancies & counterexamples**:
  1. Literal `` fails even at the unfolded state $\rho = 0$ on
     $I_{\pi/3,\pi/3}$, where the LHS evaluates to $1/4 - \sqrt{3}/8 \neq 0$ while the RHS is $0$
     (`Papers.arxiv_2108_12483.igloo_eq_iglooprod2_paper_ne`).
  2. Literal `` disagrees with $\tan(\rho_4/2)$ on a valid
     `belcastroHullProduct = 1` configuration of $I_{\pi/3,\pi/3}$ at $\rho_2 = \rho_3 = \pi/3$
     (`Papers.arxiv_2108_12483.igloo_eq_iglooconfig2_paper_ne`).
- **Correction**: Restoring the factor $\sin(\alpha+\beta)$ in `` yields the
  exact singularity-free relation (`Papers.arxiv_2108_12483.iglooHalfImage_two_eq_zero_iff`) and
  `` verbatim (`Papers.arxiv_2108_12483.igloo_tan_rho1_div_two_eq`).
  Moving the numerator term outside the parentheses and restoring the `+` sign in the denominator
  yields the exact flip-symmetric relation for $\tan(\rho_4/2)$
  (`Papers.arxiv_2108_12483.igloo_tan_rho4_div_two_eq`,
  `Papers.arxiv_2108_12483.thm_iglooconfig_tan_of_inConfigSpace`).

---

### 6. Theorem 4.4 (``): Mode 2 signs for $\rho_1$ and $\rho_2$ (`FHR-degree-6-origami-2.tex:414-416`)

- **Literal statement**: The displayed Mode 2 formulas for $\rho_1$ and $\rho_2$ in Theorem 4.4
  (lines 414–416) repeat the Mode 1 equations
  $\tan(\rho_1/4) = \frac{1-\tan(\beta/2)}{1+\tan(\beta/2)}\tan(\rho_4/4)$ and
  $\tan(\rho_2/2 - \rho_4/4) = -\frac{1-\tan(\alpha/2)}{1+\tan(\alpha/2)}\frac{1-\tan(\beta/2)}{1+\tan(\beta/2)}\tan(\rho_4/4)$.
- **Discrepancy & counterexample**: With these signs, the Mode 2 formulas disagree with
  Figure 9(b) (``, where crease $c_4$ carries pleat multipliers $-1,-1$, giving
  $s = -\rho_4/2$) and with Note 4 (line 446, which states $\rho_2 = -\rho_4/2$ in Mode 2 when
  $\beta = \pi/2$ or $\alpha = \pi/2$), and fail the Belcastro–Hull closure equation on
  $I_{\pi/3,\pi/3}$ at $\rho_4 = 4\arctan(1/2)$
  (`Papers.arxiv_2108_12483.thm_genigloo_mode2_paper_counterexample`).
- **Correction**: Negating $\rho_4/4$ in the first two Mode 2 equations gives
  $\tan(\rho_1/4) = -\frac{1-\tan(\beta/2)}{1+\tan(\beta/2)}\tan(\rho_4/4)$ and
  $\tan(\rho_2/2 + \rho_4/4) = \frac{1-\tan(\alpha/2)}{1+\tan(\alpha/2)}\frac{1-\tan(\beta/2)}{1+\tan(\beta/2)}\tan(\rho_4/4)$
  together with the paper's $\tan(\rho_3/2)$ formula verbatim, which satisfies exact Belcastro–Hull
  closure (`Papers.arxiv_2108_12483.belcastroHullProduct_genIglooPattern_mode2`), yields a
  genuine rigid folding (`Papers.arxiv_2108_12483.exists_genIgloo_mode2_rigidFolding`), matches
  Note 4 (`Papers.arxiv_2108_12483.iglooMode2_beta_pi_div_two`,
  `Papers.arxiv_2108_12483.iglooMode2_alpha_pi_div_two`), and couples consistently in the Resch
  tessellation (`Papers.arxiv_2108_12483.exists_resch_coupled_rigidFolding`).

---

### 7. Proof of Theorem 4.5 (``): intermediate matrix displays `` and `` (`FHR-degree-6-origami-2.tex:498-505`)

- **Literal statements**: In the proof of Theorem 4.5:
  1. `` (line 499) writes the RHS as
     $R_z(\pi/3) R_x(\rho_1) R_z(-\pi/3) R_x(\rho_1) c_3$ (swapping the order of $R(c_1,\rho_1)$
     and $R(c_2,\rho_1)$).
  2. `` (line 504) writes the RHS as
     $R_z(-2\pi/3) R_x(-\rho_2) R_z(2\pi/3) R_z(-\pi/2) R_x(-\rho_2) R_z(\pi/3) c_4$ (reversing
     crease order and printing $R_z(-\pi/2)$ instead of $R_z(-\pi/3)$).
- **Discrepancies & counterexamples**: Both printed right-hand sides differ from the left-hand-side
  rotated crease vectors (`Papers.arxiv_2108_12483.twoPair_eq_one_paper_rhs_ne`,
  `Papers.arxiv_2108_12483.twoPair_eq_two_paper_rhs_ne`).
- **Correction**: Using the exact rotated vectors $R(c_1,\rho_1)R(c_2,\rho_1)c_3$ and
  $R(c_6,-\rho_2)R(c_5,-\rho_2)c_4$ gives dot product $1/2$
  (`Papers.arxiv_2108_12483.twoPair_cutCrease_dotProduct_eq`), and all three theorem equations
  ``, ``, and `` in Theorem 4.5 hold verbatim
  (`Papers.arxiv_2108_12483.thm_112234`).

---

### 8. Section 4.6 (``): matrix displays ``, ``, inline $v$, and principal-branch scope of `` (`FHR-degree-6-origami-2.tex:539-561`)

- **Literal statements**:
  1. `` (line 540) writes $R_z(-\pi/2)$ instead of $R_z(-\pi/3)$.
  2. Line 557 swaps $R_x$ and $R_z$ in $v = R_x(\pi/3) R_z(\rho_2) R_x(-\pi/3) c_3$.
  3. `` (line 547) uses $(\rho_4,\rho_5,\rho_6)$ instead of $(-\rho_4,-\rho_5,-\rho_6)$
     when folding clockwise from the fixed sector between $c_1$ and $c_6$.
- **Discrepancies & counterexamples**:
  1. Literal `` disagrees with $R(c_1,\rho_1)R(c_2,\rho_2)c_3$
     (`Papers.arxiv_2108_12483.general_eq_one_paper_rhs_ne`).
  2. The swapped inline formula for $v$ disagrees with the displayed coordinate vector
     $\langle (1 - 3\cos\rho_2)/4, \frac{\sqrt{3}}{2}\cos^2(\rho_2/2), \frac{\sqrt{3}}{2}\sin\rho_2 \rangle$
     (`Papers.arxiv_2108_12483.general_unrotated_paper_swap_ne`).
  3. Omitting the minus signs in `` leaves the $x$-coordinate (and hence
     ``) invariant (`Papers.arxiv_2108_12483.genLeftVec_neg`), but negates $u_z$
     and causes literal `` to fail on valid configurations
     (`Papers.arxiv_2108_12483.general_eq_two_omitted_neg_counterexample`).
- **Correction**: Using $R_z(-\pi/3)$ in ``, $v = R_z(\pi/3)R_x(\rho_2)R_z(-\pi/3)c_3$,
  and $(-\rho_4,-\rho_5,-\rho_6)$ in `` recovers the displayed $v$
  (`Papers.arxiv_2108_12483.genUnrotatedVec_eq`), Equation `` verbatim
  (`Papers.arxiv_2108_12483.general_cos_rho2_eq`), and Equation `` on the principal
  $\arctan$ branch where $u_y > 0$ and $\rho_1 + \arctan(2\tan(\rho_2/2)) \in (-\pi/2, \pi/2)$
  (`Papers.arxiv_2108_12483.general_rho1_eq`, `Papers.arxiv_2108_12483.general_rho1_eq_of_small`,
  and the almost-general specializations `Papers.arxiv_2108_12483.almostGeneral_cos_rho2_eq`,
  `Papers.arxiv_2108_12483.almostGeneral_rho1_eq`).
