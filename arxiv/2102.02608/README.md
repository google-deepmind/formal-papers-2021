# Minimizing the Alphabet Size in Codes with Restricted Error Sets (`arXiv:2102.02608v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mira Gonen, Michael Langberg, and Alex Sprintson, *"Minimizing the alphabet
size in codes with restricted error sets"* (`arXiv:2102.02608v1`; the later 2024 journal version in
*IEEE Transactions on Information Theory*, DOI `10.1109/tit.2024.3352052`, adds Ishay Haviv as a
fourth coauthor, who is commented out in the `arXiv:2102.02608v1` source
`CodedCooperative31.tex:114-118` and noted in `NOTICE`).

All compiled definitions, propositions, theorems, and corollaries from
`CodedCooperative31.tex` (`arXiv:2102.02608v1`) are formalized in
`namespace Papers.arxiv_2102_02608` with zero `sorry`s.

## Source & Attribution

* **Title**: *Minimizing the alphabet size in codes with restricted error sets*
* **Authors**: Mira Gonen, Michael Langberg, Alex Sprintson (matching `arXiv:2102.02608v1`; the
  subsequent 2024 IEEE journal version adds Ishay Haviv per `NOTICE`)
* **Copyright**: Copyright © 2021 Mira Gonen, Michael Langberg, Alex Sprintson (retained under CC BY 4.0).
* **Source**: `arXiv:2102.02608v1` (<https://arxiv.org/abs/2102.02608>), later published in *IEEE
  Transactions on Information Theory* (DOI: <https://doi.org/10.1109/tit.2024.3352052>)
* **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
* **Warranty Disclaimer**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0;
  see <https://creativecommons.org/licenses/by/4.0/legalcode>).
* **Adaptation Notice**: Adapted work (AI-generated Lean 4 formalization and documentation) derived
  from `arXiv:2102.02608v1` by translating the mathematical definitions, theorem statements, and
  proofs into Lean 4.
* **Non-Endorsement**: No endorsement of this formalization by the original authors or publisher is
  implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):**
  `CodingTheory.NonlinearMDSConjecture` and `CodingTheory.LinearMDSConjecture`
  (`PaperLib.InformationTheory.Coding.NonlinearMDSConjecture`), matching Conjectures 1 and 2
  and characterized via exact equivalences in
  `Papers.arxiv_2102_02608.nonlinearMDSConjecture_iff_completeUniformFin` and
  `Papers.arxiv_2102_02608.linearMDSConjecture_iff_completeUniformFin`.

## Formalization Notes

Three compiled statement formulations in `CodedCooperative31.tex`
(`arXiv:2102.02608v1`) admit counterexamples as literally stated and are formalized with both
explicit finite-hypergraph counterexamples and sharp repairs:

1. **Uniformity hypothesis in Lemma 1(2) (`CodedCooperative31.tex:436`, `arXiv:2102.02608v1`)**:
   Part (2) states $\chi_k(G) \le \chi_k(G_{q,k})$ for every hypergraph $G$ with $q_k(G) = q$,
   omitting the $k$-uniformity condition on $G$. At $q = 2$ and $k = 3$,
   `Papers.arxiv_2102_02608.lemSubgraphTwo_counterexample` constructs a `14`-vertex non-uniform
   hypergraph `Papers.arxiv_2102_02608.lemSubgraphTwoCounterexample` (`3`-edges and `4`-edges)
   with $q_3(G) = 2$ and $\chi_3(G) \ge 8 > 7 = \chi_3(G_{2,3})$. Adding `hu : G.IsUniform k`
   recovers the bound (`Papers.arxiv_2102_02608.kChromaticNumber_le_extremalHypergraph`), and
   all downstream uses (Proposition 2, Proposition 3) hold on uniform hypergraphs.

2. **Parity in Proposition 4 (`CodedCooperative31.tex:576`, `arXiv:2102.02608v1`)**:
   The floor bound $p_k(G) \le p_k(\kappa_{\chi, \lfloor (\chi - k)/2 \rfloor})$ ($\chi = \chi(\bar{G})$)
   relies on $\chi - k$ being even (as noted at the start of its proof). When $\chi - k$ is odd,
   `Papers.arxiv_2102_02608.odd_parity_counterexample_prop4` exhibits the `7`-vertex Fano plane
   hypergraph `Papers.arxiv_2102_02608.fanoHypergraph` at $k = 2$, which satisfies $p_2(G) < \infty$,
   $p_2(G) \ge 6$, and $\chi(\bar{G}) = 7$, while $p_2(\kappa_{7, \lfloor (7-2)/2 \rfloor}) =
   p_2(\kappa_{7,2}) \le 3$. Using $t = \lceil (\chi - k)/2 \rceil = (\chi - k + 1)/2$ on $2t + k$
   vertices (`Papers.arxiv_2102_02608.errorMinAlphabet_le_completeUniformFin_edgeComplement`), or
   assuming `Even (χ - k)`
   (`Papers.arxiv_2102_02608.errorMinAlphabet_le_completeUniformFin_edgeComplement_of_even`),
   restores the bound.

3. **Parity in Corollary 2 (`CodedCooperative31.tex:706-707`, `arXiv:2102.02608v1`)**:
   The initial chain $p_k(G^{\mathrm{err}}) \le q_k(G^{\mathrm{era}}) \le
   q_k(\kappa_{\chi_k(G^{\mathrm{era}}),k}) \le [\chi_k(G^{\mathrm{era}})-1]_{\mathrm{pp}}$ holds
   unconditionally (`Papers.arxiv_2102_02608.corollaryOne_valid_chain`), whereas the deduced
   floor inequality $p_k(G^{\mathrm{err}}) \le p_k(\kappa_{\chi, \lfloor (\chi - k)/2 \rfloor})$
   ($\chi = \chi_k(G^{\mathrm{era}})$) fails when $\chi - k$ is odd because $p_k(\kappa_{\chi, t}) =
   q_k(\kappa_{\chi, \chi - 2t})$ gives $\chi - 2\lfloor(\chi - k)/2\rfloor = k + 1 > k$
   (the same parity condition applies to the prose identity at `CodedCooperative31.tex:546`,
   formalized via `Papers.arxiv_2102_02608.errorMinAlphabet_completeUniformFin_half` under
   `Even (n - k)` and `Papers.arxiv_2102_02608.errorMinAlphabet_completeUniformFin`).
   `Papers.arxiv_2102_02608.corollaryOne_second_ineq_counterexample` constructs an `8`-vertex
   hypergraph `errorLiftHypergraph 5 2 (completeUniformFin 5 2)` at $k = 2$ with $p_2(G^{\mathrm{err}}) = 4$
   and $\chi_2(G^{\mathrm{era}}) = 5$, while $p_2(\kappa_{5, \lfloor (5-2)/2 \rfloor}) = 2 < 4$.
   The valid finite $\chi$-vertex bound is `Papers.arxiv_2102_02608.corollaryOne_valid_chain`
   ($p_k(G^{\mathrm{err}}) \le q_k(\kappa_{\chi,k}) \le [\chi-1]_{\mathrm{pp}}$). Keeping $\chi$
   vertices while replacing the floor with $\lceil (\chi - k)/2 \rceil$ would make
   $p_k(\kappa_{\chi, \lceil (\chi - k)/2 \rceil}) = \top$ on odd $\chi - k$ with $k \ge 1$
   (since $2\lceil (\chi - k)/2 \rceil = \chi - k + 1$ leaves only $k - 1 < k$ uncorrupted
   coordinates); instead, taking $t = \lceil (\chi - k)/2 \rceil = (\chi - k + 1)/2$ on $2t + k$
   vertices yields the finite bound `Papers.arxiv_2102_02608.corollaryOne_ceil_repair`
   ($p_k(G^{\mathrm{err}}) \le p_k(\kappa_{2t + k, t}) = q_k(\kappa_{2t + k, k}) < \infty$,
   finiteness proved in `Papers.arxiv_2102_02608.corollaryOne_ceil_repair_lt_top`), and when
   `Even (χ - k)`, `Papers.arxiv_2102_02608.corollaryOne_of_even` recovers the exact
   $\chi$-vertex bound $p_k(G^{\mathrm{err}}) \le p_k(\kappa_{\chi, (\chi - k)/2})$.

### Implicit Coding-Theory Conventions

* **Nontrivial alphabets (`2 ≤ q`)**: All alphabet-size minimization parameters
  (`erasureMinAlphabet`, `errorMinAlphabet`, `detectMinAlphabet`, `avgErasureMinAlphabet`,
  `avgErrorMinAlphabet`, and `avgDetectMinAlphabet`, matching Definitions 1, 5, 6, and 7)
  explicitly require `2 ≤ q` (and linear parameters `linearErasureMinAlphabet` and
  `linearErrorMinAlphabet` quantify over finite fields `F`, for which `2 ≤ Fintype.card F` holds
  automatically). This captures the standard coding-theory convention of nontrivial alphabets,
  preventing singleton alphabets (`q = 1`) from vacuously admitting encoders when $E(G) = \emptyset$
  or $k = 0$.
* **Encoder injectivity in error detection (`Function.Injective C`)**: Both
  `IsErrorDetectionScheme` (Definition 6) and `IsAvgDetectionScheme`
  (Definition 7) explicitly include `Function.Injective C` alongside the
  boolean detection criterion, ensuring distinct messages map to distinct codewords (which is
  required for the error-detection / erasure-correction duality in Proposition 6,
  and excludes constant encoders when $E(G) = \emptyset$ or edges
  cover all vertices).
* **Active vertex set in Theorem 3 (`V(G_err) = Set.univ`)**: Because `Hypergraph α` carries an
  explicit `vertexSet : Set α`, `Papers.arxiv_2102_02608.exists_errorHypergraph_eq_erasureMinAlphabet`
  (Theorem 3) explicitly proves `V(G_err) = Set.univ`, `V(G_err).ncard = 2 * n - k`,
  and `∀ e ∈ E(G_err), e.ncard ≤ n - k`, ensuring $G^{\mathrm{err}}$ genuinely has $N = 2n - k$
  active vertices.

## Module Map

| Module | Paper Section / Results | Key Declarations |
| :--- | :--- | :--- |
| `PaperLib/InformationTheory/Coding/NonlinearMDSConjecture.lean` | §2 (Conjectures 1–2) | `CodingTheory.IsNonlinearMDS`, `CodingTheory.NonlinearMDSConjecture`, `CodingTheory.LinearMDSConjecture`, `CodingTheory.nonlinearMDSConjectureAt_two` |
| `Papers/arxiv_2102_02608/formalization.yaml` | Provenance manifest | Schema `v0.4` metadata and CC BY 4.0 license manifest |
| `Papers/arxiv_2102_02608.lean` | Umbrella export | Re-exports all thirteen modules of `Papers.arxiv_2102_02608` |
| `Papers/arxiv_2102_02608/Defs.lean` | §1–§2 (Definitions 1–3, Theorem 1) | `nextPrimePow`, `enextPrimePowSubOne`, `completeUniform`, `completeUniformFin`, `edgeComplement`, `errorToErasure`, `IsStrongColoring`, `strongChromaticNumber`, `IsKColoring`, `kChromaticNumber`, `erasureMinAlphabet`, `linearErasureMinAlphabet` |
| `Papers/arxiv_2102_02608/ChromaticReduction.lean` | §2–§3, §6 (Conjectures 1–2, Theorem 1, Definitions 5–8) | `IsErrorCodeScheme`, `errorMinAlphabet`, `linearErrorMinAlphabet`, `IsErrorDetectionScheme`, `detectMinAlphabet`, `IsApproxKColoring`, `approxKChromaticNumber`, `avgErasureMinAlphabet`, `avgErrorMinAlphabet`, `avgDetectMinAlphabet`, `nonlinearMDSConjecture_iff_completeUniformFin`, `linearMDSConjecture_iff_completeUniformFin`, `erasureMinAlphabet_le_completeUniformFin`, `erasureMinAlphabet_le_enextPrimePowSubOne` |
| `Papers/arxiv_2102_02608/ExtremalHypergraphs.lean` | §2 (Definition 4, Lemma 1, Propositions 1–2) | `isBalancedVec`, `extremalHypergraph`, `erasureMinAlphabet_extremalHypergraph_le`, `kChromaticNumber_le_extremalHypergraph`, `le_kChromaticNumber_extremalHypergraph`, `kChromaticNumber_extremalHypergraph_le`, `extremalHypergraph_kChromaticNumber_bounds`, `kChromaticNumber_extremalHypergraph_two_three`, `lemSubgraphTwo_counterexample`, `normalizedLinearHypergraph`, `linearErasureMinAlphabet_normalizedLinearHypergraph_le`, `le_kChromaticNumber_normalizedLinearHypergraph` |
| `Papers/arxiv_2102_02608/ErrorErasureReduction.lean` | §3–§5 (Propositions 4–6, Corollary 2, Theorem 3) | `errorMinAlphabet_le_completeUniformFin_edgeComplement`, `errorMinAlphabet_le_completeUniformFin_edgeComplement_of_even`, `odd_parity_counterexample_prop4`, `errorMinAlphabet_cycleSixGraph`, `errorMinAlphabet_completeUniformFin_six_two`, `isGoodErrorEncoder_iff_errorToErasure`, `errorMinAlphabet_eq_errorToErasure`, `linearErrorMinAlphabet_eq_errorToErasure`, `corollaryOne_valid_chain`, `corollaryOne_ceil_repair`, `corollaryOne_ceil_repair_lt_top`, `corollaryOne_of_even`, `corollaryOne_second_ineq_counterexample`, `exists_errorHypergraph_eq_erasureMinAlphabet`, `detectMinAlphabet_eq_erasureMinAlphabet_edgeComplement` |
| `Papers/arxiv_2102_02608/AverageError.lean` | §6 (Theorem 5, Remark) | `avgErasureMinAlphabet_le_enextPrimePowSubOne`, `approxKChromaticNumber_completeUniformFin_le`, `avgErasureMinAlphabet_completeUniformFin_le`, `avgDetectMinAlphabet_le_enextPrimePowSubOne_edgeComplement`, `avgDetectMinAlphabet_completeUniformFin_le`, `avgErrorMinAlphabet_errorLiftHypergraph_le_enextPrimePowSubOne`, `avgErrorMinAlphabet_errorLiftHypergraph_completeUniformFin_le` |
| `Papers/arxiv_2102_02608/LehmanTable.lean` | §2 (Proposition 3) | `AreAdjacentThreeTwo`, `Bits280`, `getMaskBits280`, `canonVecs_balanced_at`, `adjMasks_testBit_iff` |
| `Papers/arxiv_2102_02608/LehmanCanon.lean` | §2 (Proposition 3) | `Vec9`, `VecTree`, `canonVecTree`, `canonVec9`, `canonIdx`, `canonIdx_spec`, `vecOfIdx`, `vecOfIdx_eq`, `allRangeAux`, `allRangeAux_true` |
| `Papers/arxiv_2102_02608/LehmanSearchCert.lean` | §2 (Proposition 3) | `ValidFiveCol`, `checkFiveColorCert`, `checkFiveColorCert_sound`, `refute_F24_F108`, `refute_F24_one4` |
| `Papers/arxiv_2102_02608/LehmanSearchBranch4.lean` | §2 (Proposition 3) | `refute_18_29` |
| `Papers/arxiv_2102_02608/LehmanSearchBranch54.lean` | §2 (Proposition 3) | `refute_18_54_F29` |
| `Papers/arxiv_2102_02608/LehmanSearchBranchOrb108.lean` | §2 (Proposition 3) | `refute_18_F24_s1`, `refute_18_F24_s2`, `refute_18_F24_s3`, `refute_18_F24_s7`, `refute_18_F24_s8`, `refute_18_F24_s22`, `refute_18_F24_s84`, `refute_18_F24_F108` |
| `Papers/arxiv_2102_02608/LehmanSearch.lean` | §2 (Proposition 3) | `six_le_strongChromaticNumber_extremalHypergraph_three_two` |
| `Papers/arxiv_2102_02608/LehmanGap.lean` | §2, §4 (Proposition 3, Corollary 4) | `kChromaticNumber_extremalHypergraph_three_two`, `erasureMinAlphabet_extremalHypergraph_three_two`, `propositionThree_lehmanGap`, `corollaryTwo_nonlinear_outperforms_linear` |
