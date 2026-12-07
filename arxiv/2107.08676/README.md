# Formalization of arXiv:2107.08676 — *Influence of a Set of Variables on a Boolean Function*

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Aniruddha Biswas and Palash Sarkar, *Influence of a Set of Variables on a Boolean Function* ([arXiv:2107.08676](https://arxiv.org/abs/2107.08676))
- **Published version**: *SIAM Journal on Discrete Mathematics* (2023), DOI: [10.1137/22m1503531](https://doi.org/10.1137/22m1503531)
- **Source**: `output.tex`
- **Root umbrella**: `Papers/arxiv_2107_08676.lean` (`Papers.arxiv_2107_08676`)
- **`PaperLib` modules authored**:
  - `PaperLib.Analysis.BooleanFunction.Autocorrelation`
  - `PaperLib.Analysis.BooleanFunction.FourierEntropy`
- **Reused foundations**:
  - `PaperLib.Analysis.BooleanFunction.{SpectralCalculus,SpectralDecomposition,Influence}`
  - `PaperLib.Combinatorics.BooleanFunction.{BentFunction,Sensitivity}`
  - `PaperLib.InformationTheory.Entropy.SourceCoding`
- **Verification**: `0` errors, `0` warnings, `0` `sorry`s.
- **Open-conjecture disclosure**: The generalized FEI/FMEI statements in `CryptoAndFEI.lean` (`forall_zmodRho_le_of_fourierEntropyInfluenceConjecture`, `forall_fintype_zmodRho_le_of_fourierEntropyInfluenceConjecture`, `forall_zmodMinEntropyRho_le_of_fourierMinEntropyInfluenceConjecture`, `forall_zmodLevelMinEntropyRho_le_of_fourierMinEntropyInfluenceConjecture`, and their FEI variants) are conditional theorems taking the `Prop` conjectures `BooleanFunction.FourierEntropyInfluenceConjecture` or `BooleanFunction.FourierMinEntropyInfluenceConjecture` (`PaperLib/Analysis/BooleanFunction/FourierEntropy.lean`) as explicit hypotheses. All remaining theorems in the formalization are unconditional.

## Formalization Notes

All differences from the source statements found in `output.tex` (*Influence of
a Set of Variables on a Boolean Function*, Aniruddha Biswas and Palash Sarkar) are documented
below: (1) exact source location, (2) mathematical explanation of
the counterexample, (3) compiling Lean 4 counterexample satisfying all remaining original hypotheses,
and (4) sharp amended theorem(s).

---

### 1. Sign in the exponent of Theorem 10: $1 - 2^{\#T}$ instead of $1 - 2^{-\#T}$ (Subsection 3.4, lines 936, 941, 944)

1. **Source location**: `output.tex`, Subsection 3.4, Theorem 10, line 936 (and repeated in the proof at
   lines 941 and 944).
2. **Counterexample explanation**: Theorem 10 states that $f$ is bent if and
   only if for every nonempty $T \subseteq [n]$, $\mathrm{inf}_f(T) = 1 - 2^{\#T}$. Because
   $\#T \ge 1$ implies $1 - 2^{\#T} \le -1 < 0$ whereas $0 \le \mathrm{inf}_f(T) \le 1$, no Boolean
   function can satisfy $\mathrm{inf}_f(T) = 1 - 2^{\#T}$ on a nonempty subset $T$. For the
   canonical $2$-variable bent function $f(x_0, x_1) = x_0 x_1$ (`BooleanFunction.andTwoZMod`) and
   $T = \{0\}$, we have $\mathrm{inf}_f(\{0\}) = 1/2 \ne -1 = 1 - 2^1$. The true identity (which
   the paper itself states four lines later at line 960 for $\mathrm{PC}(k)$) is
   $\mathrm{inf}_f(T) = 1 - 2^{-\#T}$.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2107_08676/CryptoAndFEI.lean`):
   - `Papers.arxiv_2107_08676.erratum_bent_setInf_exponent_sign_witness`
   - `Papers.arxiv_2107_08676.not_isZModBent_iff_forall_nonempty_setInf_exponent_sign`
4. **Sharp amended theorems** (`Papers/arxiv_2107_08676/CryptoAndFEI.lean`):
   - `Papers.arxiv_2107_08676.isZModBent_iff_forall_nonempty_setInf_eq`
   - `Papers.arxiv_2107_08676.IsZModBent.tInf_eq`
   - `Papers.arxiv_2107_08676.forall_nonempty_setInf_andTwoZMod`

---

### 2. Claim in Remark 9 that sub-additivity fails for pseudo-influence (Section 4, line 1089)

1. **Source location**: `output.tex`, Section 4,
   Remark 9, line 1089 (*"Further, the third point of Theorem 12
   shows that $\mathrm{PI}_f(T)$ is non-increasing with $T$. As a consequence, sub-additivity does
   not hold for $\mathrm{PI}_f(T)$."*).
2. **Counterexample explanation**: Theorem 12 item 3 proves that
   $\mathrm{PI}_f$ is anti-monotone ($\mathrm{PI}_f(S) \le \mathrm{PI}_f(T)$ whenever
   $T \subseteq S$), and item 1 proves $\mathrm{PI}_f \ge 0$. Far from refuting sub-additivity
   $\mathrm{PI}_f(S \cup T) \le \mathrm{PI}_f(S) + \mathrm{PI}_f(T)$ (as defined at line 612),
   anti-monotonicity combined with nonnegativity immediately **implies** sub-additivity:
   $$\mathrm{PI}_f(S \cup T) \le \mathrm{PI}_f(S) \le \mathrm{PI}_f(S) + \mathrm{PI}_f(T)$$
   for every Boolean function $f$ and all $S, T \subseteq [n]$. The genuine desiderata that
   $\mathrm{PI}_f$ fails are monotonicity (increasing with $T$) and positivity on non-degenerate
   sets of variables.
3. **Compiling Lean disproof** (`Papers/arxiv_2107_08676/PseudoInfluence.lean`):
   - `Papers.arxiv_2107_08676.pseudoInf_union_le_add` (universal proof of sub-additivity for all
     $f, S, T$, giving a counterexample to the non-sub-additivity claim)
4. **Sharp corrected property theorems** (`Papers/arxiv_2107_08676/PseudoInfluence.lean`):
   - `Papers.arxiv_2107_08676.pseudoInf_anti` (monotonicity failure / anti-monotonicity)
   - `Papers.arxiv_2107_08676.pseudoInf_piNonDegenerateZeroWitness_univ` and
     `Papers.arxiv_2107_08676.not_isDegenerateOn_piNonDegenerateZeroWitness` (zero pseudo-influence on a
     non-degenerate variable set)

---

### 3. Omitted affine complement $\langle \mathbf{1}, \mathbf{X} \rangle \oplus 1$ in Theorem 13 item 1 (Section 4, lines 1105, 1116)

1. **Source location**: `output.tex`, Section 4,
   Theorem 13 item 1, line 1105 (and proof line 1116).
2. **Counterexample explanation**: Item 1 asserts that for $1 \le t \le n$, $t\text{-}\mathrm{PI}(f)$
   attains its maximum value $1$ if and only if $f(\mathbf{X}) = \langle \mathbf{1}, \mathbf{X} \rangle$.
   However, pseudo-influence is invariant under adding constants ($f \mapsto f \oplus 1$), since
   $W_{f \oplus 1}(\mathbf{1}) = -W_f(\mathbf{1})$ so $W_{f \oplus 1}(\mathbf{1})^2 = W_f(\mathbf{1})^2$.
   On $n = 1$, $t = 1$, the function $f(x_0) = x_0 \oplus 1$ satisfies
   $1\text{-}\mathrm{PI}(f) = 1$, even though $f(0) = 1 \ne 0 = \langle \mathbf{1}, 0 \rangle$.
   The exact characterization is $f(\mathbf{X}) = \langle \mathbf{1}, \mathbf{X} \rangle \oplus c$
   for some constant $c \in \mathbb{F}_2$.
3. **Compiling Lean counterexample** (`Papers/arxiv_2107_08676/PseudoInfluence.lean`):
   - `Papers.arxiv_2107_08676.erratum_tPseudoInf_eq_one_complement_witness`
4. **Sharp amended theorems** (`Papers/arxiv_2107_08676/PseudoInfluence.lean`):
   - `Papers.arxiv_2107_08676.tPseudoInf_eq_one_iff_walshTransform_one_sq`
   - `Papers.arxiv_2107_08676.tPseudoInf_eq_one_iff`

---

### 4. Missing $\binom{n}{t}$ normalization factor (and missing $\mathrm{e}\ell \ge 1, k \ge 1$ guards) in the quoted Tal Lemmas 31 and 34 and their $t\text{-}\mathrm{inf}$ extensions (Section 4, lines 1142–1149)

1. **Source location**: `output.tex`, Section 4,
   discussion following Remark 10, lines 1142–1149.
2. **Counterexample explanation**: Tal (2017) defines $t$-level influence without dividing by
   $\binom{n}{t}$ (i.e., $\sum_{|T|=t} J_f(T) = \binom{n}{t} \cdot t\text{-}\mathrm{PI}(f)$).
   Biswas and Sarkar inadvertently substitute their $\binom{n}{t}^{-1}$-normalized $t\text{-}\mathrm{PI}(f)$
   and $t\text{-}\mathrm{inf}(f)$ into Tal's Lemmas 31 and 34:
   - **Mis-normalized Lemma 34 (`L_{1,t}(f) ≤ 2^t · t-PI(f)` and `≤ 2^t · t-inf(f)`)**:
     For $f(x_0, x_1, x_2, x_3) = x_0 x_1 + x_2 x_3$ on $\mathbb{F}_2^4$ at $t = 2$,
     $L_{1,2}(f) = 6 \cdot (1/4) = 3/2 > 1 = 2^2 \cdot 2\text{-}\mathrm{PI}(f)$. Similarly, for
     $f(x) = x_0 x_1$ on $\mathbb{F}_2^{16}$ at $t = 2$, $L_{1,2}(f) \ge 1/2 > 59/120 \ge 2^2 \cdot 2\text{-}\mathrm{inf}(f)$.
   - **Mis-normalized Lemma 31 (`t-PI(f) ≤ C · ℓ^t → W^{≥ k}(f) ≤ C · e · ℓ · e^{-(k-1)/(eℓ)}`)**:
     For the dictator $f(x) = x_0$ on $\mathbb{F}_2^4$ with $C = 1$, $\ell = 1/4$, $k = 1$,
     $1\text{-}\mathrm{PI}(f) = 1/4 = C \ell^1$ and $t\text{-}\mathrm{PI}(f) = 0 \le C \ell^t$ for
     $t \ge 2$, yet $W^{\ge 1}(f) = 1 > \mathrm{e}/4 = C \mathrm{e} \ell \mathrm{e}^{-(1-1)/(\mathrm{e}\ell)}$.
   Restoring the factor $\binom{n}{t}$ (and imposing $k \ge 1$, $\mathrm{e}\ell \ge 1$ in Lemma 31)
   recovers the true Tal inequalities and their extensions to $\binom{n}{t} \cdot t\text{-}\mathrm{inf}(f)$.
   (Additionally, line 1142 writes $\sum_{\mathbf{u}=t}$ as a typographical slip for
   $\sum_{\mathrm{wt}(\mathbf{u})=t}$.)
3. **Compiling Lean counterexamples** (`Papers/arxiv_2107_08676/PseudoInfluence.lean`):
   - `Papers.arxiv_2107_08676.erratum_tal_lemma34_normalized_pseudoInf_witness`
   - `Papers.arxiv_2107_08676.erratum_tal_lemma34_normalized_tInf_witness`
   - `Papers.arxiv_2107_08676.erratum_tal_lemma31_normalized_witness`
4. **Sharp amended theorems** (`Papers/arxiv_2107_08676/PseudoInfluence.lean`):
   - `Papers.arxiv_2107_08676.fourierL1At_le_two_pow_sub_one_mul_choose_mul_tPseudoInf`
   - `Papers.arxiv_2107_08676.fourierL1At_le_two_pow_mul_choose_mul_tPseudoInf`
   - `Papers.arxiv_2107_08676.fourierL1At_le_two_pow_sub_one_mul_choose_mul_tInf`
   - `Papers.arxiv_2107_08676.fourierL1At_le_two_pow_mul_choose_mul_tInf`
   - `Papers.arxiv_2107_08676.fourierWeightGe_le_of_choose_mul_tPseudoInf_le`
   - `Papers.arxiv_2107_08676.fourierWeightGe_le_of_choose_mul_tInf_le`

---

### 5. Missing non-constancy hypothesis in Theorem 14 item 3 for $T = [n]$ (Section 5, line 1198)

1. **Source location**: `output.tex`, Section 5,
   Theorem 14 item 3, line 1198 (*"In particular, if $T = [n]$, then
   $\mathcal{I}_f(T) = 1$."*).
2. **Counterexample explanation**: When $T = [n]$, $\overline{T} = \emptyset$ and there is a single
   trivial restriction $f_{\mathbf{X}_\emptyset \leftarrow ()} = f$, so $\mathcal{I}_f([n]) = 1$ if
   and only if $f$ itself is non-constant. For any constant Boolean function (e.g., $f \equiv 0$ on
   $n = 1$), $\mathcal{I}_f([n]) = 0 \ne 1$.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2107_08676/BenOrLinial.lean`):
   - `Papers.arxiv_2107_08676.erratum_benOrLinialInf_univ_const_zero_witness`
   - `Papers.arxiv_2107_08676.not_forall_benOrLinialInf_univ_eq_one`
4. **Sharp amended theorem** (`Papers/arxiv_2107_08676/BenOrLinial.lean`):
   - `Papers.arxiv_2107_08676.benOrLinialInf_univ_eq_one_iff_nonconst`

---

### Minor Typographical Notes (Informal Proof / Notation Only)

- Line 186: writes $\mathbf{x} = (x_1, \ldots, x_2)$ instead of $(x_1, \ldots, x_n)$.
- Line 191: writes $\langle \mathbf{x}, \mathbf{y} \rangle = \mathbf{0}_n$ instead of $0 \in \mathbb{F}_2$.
- Line 306: writes $\bm{\alpha} \le \chi_{\overline{T}}$ under the sum instead of $\bm{\alpha} \in \mathbb{F}_2^{n-t}$.
- Line 520: writes $(1 - x_t)^t$ instead of $(1 - x_t)^{1/t}$ inside the proof of Theorem 3 (the theorem statement at line 515 and subsequent line 522 are unaffected).
- Line 779 (Theorem 8): writes $\binom{n - \mathrm{wt}(\bm{\alpha})}{t - \mathrm{wt}(\bm{\alpha})}$ summed over all $\bm{\alpha} \in \mathbb{F}_2^n$ with the standard binomial convention $\binom{n-k}{t-k} = 0$ for $k > t$ (formalized both with explicit $\mathrm{wt}_H(\alpha) \le t$ filtering in `tInf_eq_path_expansion` and with $\binom{|\iota| - \mathrm{wt}_H(\alpha)}{|\iota| - t}$ over the full cube in `tInf_eq_path_expansion_sum_univ`).

## Source & Attribution

- **Title**: *Influence of a Set of Variables on a Boolean Function*
- **Author(s)**: Aniruddha Biswas, Palash Sarkar
- **Copyright**: Copyright © 2021 Aniruddha Biswas, Palash Sarkar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.08676 (`arXiv:2107.08676v3`)
- **Published Journal**: *SIAM Journal on Discrete Mathematics*, 2023, DOI: `10.1137/22m1503531`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Highlights

1. **Boolean Autocorrelation & Fourier Entropy (`PaperLib/Analysis/BooleanFunction/`)**:
   - `Autocorrelation.lean`: develops normalized discrete autocorrelation `autoCorrG` / `zmodAutoCorr`, Walsh–Fourier transforms `zmodFourier` / `zmodWalshTransform`, Wiener–Khintchine identities, first-order and restriction Poisson summation over $\mathbb{F}_2$-subspaces (`poissonSummation_f2`, `sum_zmodWalshTransform_sq_restrict`), spectral/autocorrelation characterizations of `SatisfiesPC`, `IsResilient`, `IsZModBalanced` (`zmodWalshTransform_eq_zero_iff_isZModBalanced`), and `IsZModBent`, and the even-dimension bentness existence characterization (`IsZModBent.even_card`, `exists_isZModBent_fin_iff_even`, `exists_isZModBent_iff_even`).
   - `FourierEntropy.lean`: defines `fourierPMF`, base-$2$ `fourierShannonEntropy`, and `fourierMinEntropy` via `InformationTheory.pmfEntropyBase` / `pmfMinEntropy`, proves coordinate-reindexing invariance, unconditional FEI bounds for degree-$\le 1$ functions and $J$-juntas, sharpness witnesses on `andTwo` / `andThree`, and the canonical `Prop` predicates `FourierEntropyInfluenceConjecture` and `FourierMinEntropyInfluenceConjecture`.
2. **Preliminaries, Restrictions, Prior Influences & `Bool` Bridge (`Preliminaries.lean`)**:
   - Formalizes `chiVec`, `complFinset`, `singleOne`, `coordLE`, `zmodVecSupport`, `zmodFunSupport`, `zmodExpect`, `zmodVar`, level-$k$ spectral weights `zmodFourierLevelWeight`, Poisson coset specializations, coordinate restriction `restrictInZMod`, `IsDegenerateOn`, `IsZModJunta`, all four prior notions of set-variable influence (`benOrLinialInf`, `blaisInf`, `gangopadhyayStanicaInf`, `talInf`), and the full spectral/influence bridge `zmodToBoolCubeEquiv` / `boolSignOfZMod` to `ι → Bool`.
3. **Auto-Correlation Set-Variable Influence & Total $t$-Influence (`SetInfluence.lean`, `TotalInfluence.lean`)**:
   - Defines `setInf` and `tInf`, proving Walsh–Fourier and restriction-variance formulas (Theorems 1 & 4, Corollary 2), all five basic desiderata (Theorem 5), and the Gangopadhyay–Stănică non-degeneracy separation witness (`gsCounterexampleFun`).
   - Proves the combinatorial level-weight and `PMF` expectation formulas for `tInf` (Theorem 2), the generalized Poincaré inequality `poincare_tInf` with equality at $t = |\iota|$ (Corollary 1), extremal characterizations via $(|\iota|-t)$-resiliency and constancy (Theorem 6), monotonicity in $t$ (Theorem 7), and spectral tail concentration bounds including the `Nat.find` minimal threshold (Theorem 3).
4. **Hypercube Cut-Path Geometry & Path Expansion (`HypercubePaths.lean`, `PathExpansion.lean`)**:
   - Formalizes `hypercubeGraph ι`, proves the $t!$ shortest-path counting theorem (`card_path_length_eq_hammingNorm`), defines `edgeBoundary` and `cutPathCount`, proves Proposition 1 and Remark 6, and derives the path expansion formula for `tInf` (Theorem 8) together with its $t = 1$ edge-expansion specializations.
5. **Probabilistic Interpretations & Junta Bounds (`ProbabilisticAndJunta.lean`)**:
   - Defines shift-disagreement influence `probShiftInf`, proves $\mu_f(T) = I_f(T) = \mathrm{inf}_f(T)/2$ (Theorem 9) and Remark 7, proves the junta $t$-influence upper bound (Proposition 2), and formalizes `IsFarFromZModJunta` with $\mathrm{inf}_f(\overline{S}) \ge 2\varepsilon$ and $I_f(\overline{S}) \ge \varepsilon$ (Proposition 3).
6. **Cryptographic Characterizations & Generalized FEI/FMEI (`CryptoAndFEI.lean`)**:
   - Proves $\mathrm{PC}(k)$ influence formulas, repairs Theorem 10 (`1 - 2^{-\#T}` instead of `1 - 2^{\#T}`, with compiling disproof on `andTwoZMod`), defines `zmodFourierEntropy` and `zmodRho`, proves antitonicity in $t$, conditional generalized FEI/FMEI theorems from canonical `FourierEntropyInfluenceConjecture` / `FourierMinEntropyInfluenceConjecture`, fixed-constant non-converse separation, and the min-entropy variants of Remark 8.
7. **Pseudo-Influence & Tal's Influence (`PseudoInfluence.lean`)**:
   - Defines `pseudoInf` and `tPseudoInf`, proves Walsh–Fourier characterizations (Theorem 11), basic properties (Theorem 12), sub-additivity via anti-monotonicity (refuting Remark 9), non-degenerate vanishing witnesses, domination `pseudoInf ≤ setInf` (Proposition 4), repaired extremal characterizations (Theorem 13), identity `talInf = pseudoInf` (Remark 10), and repaired unnormalized Tal Lemmas 31 and 34 alongside counterexamples to the mis-normalized quotes.
8. **Ben-Or–Linial Influence (`BenOrLinial.lean`)**:
   - Formalizes `tBenOrLinialInf`, Proposition 5, Theorem 14 (including the repaired non-constancy condition at $T = \iota$), the 6-variable sub-additivity counterexample (`blSubaddCounterexampleFun`), comparison `setInf ≤ benOrLinialInf` (Theorem 15), coarse comparison families (`andFinFun`, `andXorBalancedFun`), Theorem 16, and Remark 12.

## Source-to-Lean Correspondence

| Paper Item (`output.tex`) | Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Sec. 2 & Subsec. 2.1, Rem. 1 | `Autocorrelation.lean`, `Preliminaries.lean` | `zmodWalshTransform_eq_zero_iff_isZModBalanced`, `exists_isZModBent_fin_iff_even`, `exists_isZModBent_iff_even`, `chiVec`, `complFinset`, `singleOne`, `coordLE`, `zmodExpect`, `zmodVar`, `zmodFourierLevelWeight`, `restrictInZMod`, `IsDegenerateOn`, `IsZModJunta`, `singleVarInf`, `totalVarInf`, `benOrLinialInf`, `blaisInf`, `gangopadhyayStanicaInf`, `talDeriv`, `talInf`, `boolSignOfZMod` |
| Sec. 3 intro, Thms 1, 4, 5, Cor 2, Rem 5 | `SetInfluence.lean` | `setInf`, `tInf`, `setInf_eq_sum_walshTransform_sq`, `setInf_eq_one_sub_avg_restrictZMod_walsh_zero_sq`, `setInf_eq_zpow_sum_zmodVar_restrictZMod`, `setInf_eq_zero_iff_isDegenerateOn`, `setInf_eq_one_iff_forall_restrictZMod_balanced`, `setInf_mono`, `setInf_union_le_add`, `gsCounterexampleFun` |
| Sec. 3, Thms 2, 3, 6, 7, Cor 1 | `TotalInfluence.lean` | `combIntersectCount`, `zmodWalshPMF`, `tInf_eq_sum_zmodFourierLevelWeight`, `tInf_eq_expect_intersectSubsetCount`, `poincare_tInf`, `tInf_card_eq_four_mul_zmodVar`, `tInf_eq_one_iff_isResilient`, `tInf_eq_zero_iff_const`, `tInf_mono`, `IsFourierSpectrumConcentrated`, `isFourierSpectrumConcentrated_of_bound`, `isFourierSpectrumConcentrated_natFind` |
| Subsec. 3.1, Prop 1, Rem 6, Thm 8, $t=1$ edge expansion | `HypercubePaths.lean`, `PathExpansion.lean` | `hypercubeGraph`, `card_path_length_eq_hammingNorm`, `edgeBoundary`, `cutPathCount`, `zmodAutoCorr_eq_one_sub_cutPathCount_div`, `zmodWalshTransform_sq_eq_cutPathCount`, `tInf_eq_path_expansion`, `tInf_eq_path_expansion_sum_univ`, `tInf_one_eq_edgeBoundary_card_div`, `totalVarInf_eq_edgeBoundary_card_div` |
| Subsecs. 3.2–3.3, Thm 9, Rem 7, Props 2–3 | `ProbabilisticAndJunta.lean` | `probShiftInf`, `blaisInf_eq_prob_restrictZMod`, `probShiftInf_eq_half_setInf`, `blaisInf_eq_half_setInf`, `blaisInf_mono`, `blaisInf_union_le_add`, `tInf_le_of_isZModJunta`, `IsFarFromZModJunta`, `two_mul_le_setInf_complFinset_of_isFarFromZModJunta` |
| Subsecs. 3.4–3.5, Thm 10 (repaired), $\mathrm{PC}(k)$, FEI/FMEI, Rem 8 | `CryptoAndFEI.lean` | `SatisfiesPC.setInf_eq`, `SatisfiesPC.tInf_eq`, `isZModBent_iff_forall_nonempty_setInf_eq`, `erratum_bent_setInf_exponent_sign_witness`, `zmodFourierEntropy`, `zmodRho`, `zmodRho_antitone`, `forall_zmodRho_le_of_fourierEntropyInfluenceConjecture`, `zmodFourierMinEntropy`, `zmodLevelMinEntropy` |
| Sec. 4, Rem 3, Thms 11–13, Rem 9, Prop 4, Rem 10 | `PseudoInfluence.lean` | `pseudoInf`, `tPseudoInf`, `pseudoInf_eq_sum_walshTransform_sq`, `tPseudoInf_eq_sum_zmodFourierLevelWeight`, `pseudoInf_eq_zero_of_isDegenerateOn`, `pseudoInf_anti`, `pseudoInf_union_le_add`, `pseudoInf_le_setInf`, `tPseudoInf_eq_one_iff`, `tPseudoInf_eq_zero_iff`, `talInf_eq_pseudoInf`, `fourierL1At_le_two_pow_sub_one_mul_choose_mul_tPseudoInf`, `fourierWeightGe_le_of_choose_mul_tPseudoInf_le` |
| Sec. 5, Prop 5, Thms 14–16, Rems 11, 12 | `BenOrLinial.lean` | `tBenOrLinialInf`, `benOrLinialInf_eq_one_sub_card_walsh_zero_sq_eq_one`, `benOrLinialInf_eq_zero_iff_isDegenerateOn`, `benOrLinialInf_univ_eq_one_iff_nonconst`, `benOrLinialInf_mono`, `blSubaddCounterexampleFun`, `setInf_le_benOrLinialInf`, `andFinFun`, `andXorBalancedFun`, `tBenOrLinialInf_eq_one_iff`, `tBenOrLinialInf_eq_zero_iff_const`, `setInf_le_of_benOrLinialInf_le` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `PaperLib/Analysis/BooleanFunction/Autocorrelation.lean` | 1,297 |
| `PaperLib/Analysis/BooleanFunction/FourierEntropy.lean` | 1,221 |
| `Papers/arxiv_2107_08676/Preliminaries.lean` | 1,345 |
| `Papers/arxiv_2107_08676/SetInfluence.lean` | 583 |
| `Papers/arxiv_2107_08676/HypercubePaths.lean` | 643 |
| `Papers/arxiv_2107_08676/TotalInfluence.lean` | 1,067 |
| `Papers/arxiv_2107_08676/PathExpansion.lean` | 620 |
| `Papers/arxiv_2107_08676/ProbabilisticAndJunta.lean` | 1,140 |
| `Papers/arxiv_2107_08676/PseudoInfluence.lean` | 1,491 |
| `Papers/arxiv_2107_08676/CryptoAndFEI.lean` | 818 |
| `Papers/arxiv_2107_08676/BenOrLinial.lean` | 1,068 |
| `Papers/arxiv_2107_08676.lean` | 164 |
