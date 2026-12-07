# Recovering or Testing Extended-Affine Equivalence (`arXiv:2103.00078`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Anne Canteaut, Alain Couvreur, and Léo Perrin, *Recovering or Testing
Extended-Affine Equivalence*, *IEEE Transactions on Information Theory* (2022),
DOI [`10.1109/tit.2022.3166692`](https://doi.org/10.1109/tit.2022.3166692),
[`arXiv:2103.00078`](https://arxiv.org/abs/2103.00078).

* **Formalized source**: `ArXiv_final_2.tex` (author-accepted final manuscript for
  `arXiv:2103.00078`).
* **Umbrella module**: [`Papers/arxiv_2103_00078.lean`](Papers/arxiv_2103_00078/)
* **Axioms**: standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), zero
  `sorry`.

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source
`ArXiv_final_2.tex` (`arXiv:2103.00078`, author-accepted final manuscript), together with
compiling Lean 4 counterexamples on genuine intended-domain objects and amended theorems.

---

### 1. Quadratic EA Chain Rule for $J_{\mathrm{lin}}$ (``, Section 3.2, lines 1029–1042)

* **Compiled source statement**: For two EA-equivalent quadratic functions $F, G : \mathbb{F}_2^n \to \mathbb{F}_2^m$ with $G = A \circ F \circ B + C$ ($A, B$ affine permutations with linear parts $A_0, B_0$ and $C$ affine), `` asserts that for all $x \in \mathbb{F}_2^n$,
  $$J_{\mathrm{lin}} G(x) = A_0 \cdot J_{\mathrm{lin}} F(B(x)) \cdot B_0.$$
* **Note**: In the proof step at line 1067, $\Delta_{B_0 e_j} F(B(x)) + \Delta_{B_0 e_j} F(B(0))$ equals $\Delta_{B_0 e_j} F(B_0 x) + \Delta_{B_0 e_j} F(0) = J_{\mathrm{lin}} F(B_0 x) \cdot B_0 e_j$ rather than $J_{\mathrm{lin}} F(B(x)) \cdot B_0 e_j$ because $x \mapsto \Delta_u F(x) + \Delta_u F(0)$ is linear (not affine with arbitrary shift $B(0)$). When $B(0) \neq 0$, $J_{\mathrm{lin}} F(B(x)) = J_{\mathrm{lin}} F(B_0 x) + J_{\mathrm{lin}} F(B(0))$ retains the extra term $J_{\mathrm{lin}} F(B(0))$. Note that Section 3.3 (line 1219, after reducing to $B(0) = 0$) and the proof of `` (line 2524) use the correct linear argument $B_0 x$.
* **Lean counterexample**: `Papers.arxiv_2103_00078.not_linJacobian_ea_apply_eq` in `Papers/arxiv_2103_00078/Jacobian.lean`, constructed on the 2-bit quadratic APN function $F(x_0, x_1) = (x_0 x_1, 0)$ with $A = \mathrm{id}$, $B(x) = x + e_0$, $C = 0$, $G = F \circ B$, and $x = 0$.
* **Formalized statement**: `Papers.arxiv_2103_00078.linJacobian_ea_eq` in `Papers/arxiv_2103_00078/Jacobian.lean`, proving
  $$J_{\mathrm{lin}} G(x) = A_0 \cdot J_{\mathrm{lin}} F(B_0 x) \cdot B_0$$
  for all quadratic $F$, all affine permutations $A, B$, and all affine $C$ (with `Papers.arxiv_2103_00078.linJacobian_ea_eq_of_map_zero` recovering the $B(x)$ formula when $B(0) = 0$).

---

### 2. Transpose vs. Inverse Transpose in Subspace-to-CCZ Maps (Sections 4.3–4.4, lines 2709–2714, 2757–2760, and 2933–2937)

* **Compiled source statement**:
  1. In Section 4.3 (lines 2709–2714 and 2757–2760), given complementary $n$-dimensional subspaces $U, V \subseteq \mathcal{Z}_F$, the text instructs to construct a linear permutation $L$ of $(\mathbb{F}_2^n)^2$ such that $L(U) = \mathcal{V}$ and $L(V) = \mathcal{V}^\perp$, and then apply $L^T$ to $\Gamma_F$ to obtain the graph $\Gamma_G = L^T(\Gamma_F)$ of a permutation $G$.
  2. Similarly, in Section 4.4 (lines 2933–2937), the text describes iterating over $6$-dimensional subspaces $V_i \subseteq \mathcal{Z}_F$, generating a linear permutation $\mathcal{L}$ such that $\mathcal{L}(\mathcal{V}) = V_i$, and taking $G$ with $\Gamma_G = \mathcal{L}(\Gamma_F)$.
* **Note**: By ``, a linear permutation $\mathcal{A}$ is admissible for $F$ if and only if $\mathcal{A}^T(\mathcal{V}) \subseteq \mathcal{Z}_F$, and by ``, $\mathcal{A}(\Gamma_F)$ is the graph of a permutation if and only if $\mathcal{A}^T(\mathcal{V}) \subseteq \mathcal{Z}_F$ and $\mathcal{A}^T(\mathcal{V}^\perp) \subseteq \mathcal{Z}_F$. When $L(U) = \mathcal{V}$ and $L(V) = \mathcal{V}^\perp$, we have $L^{-1}(\mathcal{V}) = U$ and $L^{-1}(\mathcal{V}^\perp) = V$, so the map whose transpose sends $(\mathcal{V}, \mathcal{V}^\perp) \mapsto (U, V)$ is $(L^{-1})^T = (L^T)^{-1}$, not $L^T$ (whose transpose is $L$, and $L(\mathcal{V})$ need not lie in $\mathcal{Z}_F$). Likewise, when $\mathcal{L}(\mathcal{V}) = V_i \subseteq \mathcal{Z}_F$, admissibility holds for $\mathcal{L}^T$ (or for $\mathcal{L}$ when $\mathcal{L}^T(\mathcal{V}) = V_i$), not necessarily for $\mathcal{L}$ itself.
* **Lean counterexample**: `Papers.arxiv_2103_00078.not_forall_compl_walshZeroSubspaces_transpose_admissible` in `Papers/arxiv_2103_00078/CCZPartitioning.lean`, constructed on the 3-bit quadratic APN permutation $x \mapsto x^3$ over $\mathbb{F}_8$ with explicit complementary subspaces $U, V \in \mathrm{walshZeroSubspaces}(F)$ and a linear permutation $L$ mapping $U \mapsto \mathcal{V}$ and $V \mapsto \mathcal{V}^\perp$ for which neither $L^T$ nor $L^{-1}$ is admissible for $F$, whereas $(L^T)^{-1} = (L^{-1})^T$ is admissible and yields a permutation.
* **Amended statements**: `Papers.arxiv_2103_00078.bijective_cczImageFun_of_isCompl`, `Papers.arxiv_2103_00078.bijective_cczImageFun_of_isCompl_map_eq`, and `Papers.arxiv_2103_00078.exists_linearEquiv_isCompl_perm` in `Papers/arxiv_2103_00078/CCZPartitioning.lean`.

---

### 3. Missing Branch Swap in the Generalized Open Butterfly Formula (Section 4.3, lines 2778–2795, 2853–2855, and Figure 1 at lines 2897–2898)

* **Compiled source statement**: Section 4.3 introduces the generalized open butterflies $\mathsf{H}_{\alpha,\beta} : (\mathbb{F}_{2^3})^2 \to (\mathbb{F}_{2^3})^2$ as involutions (explicitly used at lines 2853–2855 and the 6-twist self-loops in Figure 1 at lines 2897–2898), writing the coordinate formula (line 2791) as
  $$\mathsf{H}_{\alpha,\beta}(x, y) = \bigl(T_y^{-1}(x),\, T_{T_y^{-1}(x)}(y)\bigr), \qquad T_y(x) = (x + \alpha y)^3 + \beta y^3.$$
* **Note**: Without swapping the two output branches $(u, v) \mapsto (v, u)$ at the end of the Feistel structure, the printed map $(x, y) \mapsto (T_y^{-1}(x),\, T_{T_y^{-1}(x)}(y))$ is in general not an involution—even on the paper's parameter set $\alpha \neq 0$, $\mathrm{Tr}(\alpha) = 0$ with $\beta = 1$ (representative of $\mathcal{A}_0$) or $\beta = \alpha^3 + \alpha^{-1}$ (representative of $\mathcal{A}_1$). With the output branch swap $(x, y) \mapsto (T_{T_y^{-1}(x)}(y),\, T_y^{-1}(x))$, writing $u = T_y^{-1}(x)$ and $v = T_u(y)$ gives $(x, y) \mapsto (v, u) \mapsto (T_{T_u^{-1}(v)}(u), T_u^{-1}(v)) = (T_y(u), y) = (x, y)$, which is an involution for every $\alpha, \beta \in \mathbb{F}_{2^3}$.
* **Lean counterexample**: `Papers.arxiv_2103_00078.not_involutive_openButterflyRaw_f8` in `Papers/arxiv_2103_00078/KimAndBanff.lean`, exhibiting $\alpha \in \mathbb{F}_{2^3}$ with $\alpha \neq 0$ and $\mathrm{Tr}(\alpha) = 0$ such that for both $\beta = 1$ and $\beta = \alpha^3 + \alpha^{-1}$, the raw unswapped map `Papers.arxiv_2103_00078.openButterflyRaw` fails involutivity at $(0, 1)$.
* **Amended statements**: `Papers.arxiv_2103_00078.openButterfly_involutive` and `Papers.arxiv_2103_00078.openButterfly_bijective` in `Papers/arxiv_2103_00078/KimAndBanff.lean` for the branch-swapped Feistel open butterfly `Papers.arxiv_2103_00078.openButterfly`, proving it is an involution (and bijection) over any finite field $K$ of characteristic $2$ with $\gcd(3, |K| - 1) = 1$ (including $\mathbb{F}_{2^3}$), and `Papers.arxiv_2103_00078.openButterflyRaw_eq_swap_comp_openButterfly` showing the two maps differ by `Prod.swap`.

## Source & Attribution

- **Title**: *Recovering or Testing Extended-Affine Equivalence*
- **Author(s)**: Anne Canteaut, Alain Couvreur, Léo Perrin
- **Copyright**: Copyright © 2021 Anne Canteaut, Alain Couvreur, Léo Perrin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.00078 (`arXiv:2103.00078v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Limitations

The formalization faithfully covers all mathematical definitions, invariants, algebraic and
linear-algebraic theorems, the quadratic EA-recovery algorithm (`Papers.arxiv_2103_00078.eaRecover`) with
soundness and completeness proofs, the ortho-derivative theory for quadratic APN functions, the
CCZ-to-EA partitioning theory, and the explicit 6-bit Kim/Banff functions (with certified APN
proofs for all 13 Banff functions) and 3-bit generalized open butterflies from Sections 1–4.4 of
`ArXiv_final_2.tex`.

The following empirical, computational, and literature-only parts of the paper are outside the
scope of this formalization:
* Asymptotic binary-operation runtime bounds (`` and Section 3.3.5
  complexity estimates).
* SageMath experimental rank-distribution tests and running times (Tables 1–3, Sections 3.3.3 and
  3.3.5).
* Cited external invariants and theorems referenced without internal definitions or proofs in the
  paper (specifically $\Gamma$-rank, $\Delta$-rank, and distance invariant $\Pi$ in Table 2 /
  Section 4.1.1, the converse of associated-code equivalence, and Yoshiara's theorem on quadratic
  APN CCZ/EA coincidence).
* Exhaustive Grassmannian tree searches over $\mathbb{F}_2^{12}$ (enumerating the 222
  $6$-dimensional subspaces in $\mathcal{Z}_\kappa$, their 512 permutations, and the Table 5
  invariants in Sections 4.3–4.4).
* Empirical classification of the 21,102 8-bit quadratic APN functions from external datasets
  (Section 4.5, Table 6, Figure 2).

## Module Architecture

| Module | Paper Sections | Core Contents |
|:--- |:--- |:--- |
| [`EquivalenceAndSpectra.lean`](Papers/arxiv_2103_00078/EquivalenceAndSpectra.lean) | Sec. 1, Sec. 2, Sec. 4.1.1 | Affine / EA / CCZ equivalence, `assocCode` code-equivalence preservation, DDT, `diffUniformity`, `diffSpectrum`, `fullDdtMult`, PN/APN bounds, Walsh transform and spectra, EA $\implies$ CCZ, CCZ invariance of spectra |
| [`DegreeAndPolarization.lean`](Papers/arxiv_2103_00078/DegreeAndPolarization.lean) | Sec. 2, Sec. 3.2–3.3, Sec. 4.1.1 | `boolDeg`, `vecBoolDeg`, Reed–Muller bridge, EA degree invariance, degree $\le 1 \iff$ affine, quadratic ANF expansion, `polarizedDeriv` bilinearity and APN kernel criterion |
| [`Jacobian.lean`](Papers/arxiv_2103_00078/Jacobian.lean) | Sec. 3.1–3.2 | `jacobianMat`, `polyJacobian`, ANF Jacobian identity, polynomial chain rule and non-ANF/Boolean counterexamples, `linJacobian`, derivative symmetry, $J_{\mathrm{lin}} F(a) \cdot a = 0$, repaired EA chain rule `linJacobian_ea_eq`, QAM correspondence |
| [`EARecovery.lean`](Papers/arxiv_2103_00078/EARecovery.lean) | Sec. 3.3 | Linear inner/outer reduction, $(C_0, a)$ deduction, `rankTable` / `rankDist` and full DDT identity, APN rank characterization, guess linear systems and rank upper bounds, `eaRecover` soundness and completeness, Gold quadratic APN theorem |
| [`SpectralInvariants.lean`](Papers/arxiv_2103_00078/SpectralInvariants.lean) | Sec. 4.1.1, Sec. 4.2, Sec. 4.3 | `walshZeroes`, `inputSubspace`, `outputSubspace`, `thicknessSpectrum`, `sigmaMultiplicities`, bent/non-bent component subspace counts and EA/CCZ invariance, admissibility and permutation criteria, permutation-shift EA criterion |
| [`OrthoDerivative.lean`](Papers/arxiv_2103_00078/OrthoDerivative.lean) | Sec. 4.1.2 | `IsOrthoDerivative`, `IsCanonicalOrthoDerivative`, `orthoDerivative`, hyperplane and existence/uniqueness APN characterizations, left-kernel identity for $J_{\mathrm{lin}}$, `orthoDerivative_ea_eq`, EA invariance of ortho-derivative spectra, odd-dimension bijectivity iff |
| [`CCZPartitioning.lean`](Papers/arxiv_2103_00078/CCZPartitioning.lean) | Sec. 4.1, Sec. 4.2–4.4 | `prodTranspose` involution, `cczImageFun`, two-step partitioning correctness, subspace realization and same-subspace EA equivalence, `#(walshZeroSubspaces F)` upper bound and thickness-spectrum lower bound, complementary-subspace permutation construction and $3$-bit counterexample |
| [`KimAndBanff.lean`](Papers/arxiv_2103_00078/KimAndBanff.lean) | Sec. 4.3–4.4 | Explicit fields `F64` ($\mathbb{F}_{2^6}$) and `F8` ($\mathbb{F}_{2^3}$), `kimMap`, all 13 `banffList` functions with certified `IsAlmostPerfectNonlinear` and degree $\le 2$ proofs, `openButterfly` involution theorem, and $\mathbb{F}_8$ counterexample for `openButterflyRaw` |

## Main Source Correspondence

* **Equivalence, Codes, Derivatives, and Spectra** (`EquivalenceAndSpectra.lean`,
  `DegreeAndPolarization.lean`):
  * Affine, EA, and CCZ equivalence (`IsAffineEquiv`, `IsExtendedAffineEquiv`, `IsCCZEquiv`),
    admissible affine permutations (`IsAdmissibleAffine`), and code permutation equivalence
    (`isCCZEquiv_imp_codePermutationEquivalent`).
  * DDT entries, differential uniformity (`two_pow_le_diffUniformity`, `two_le_diffUniformity`),
    evenness of nonzero-direction DDT entries (`even_ddtEntry_of_ne_zero`), differential and
    extended Walsh spectra, and CCZ invariance (`IsCCZEquiv.diffSpectrum_eq`,
    `IsCCZEquiv.extendedWalshSpectrum_eq`).
  * Algebraic degree (`boolDeg`, `vecBoolDeg`), Reed–Muller equivalence
    (`boolDeg_le_iff_mem_reedMullerCode`), EA invariance (`vecBoolDeg_ea_eq_of_two_le`),
    affine characterization (`isAffineMap_iff_vecBoolDeg_le_one`), quadratic ANF expansion
    (`quadratic_anf_expansion`), and polarized derivative bilinearity and APN kernel characterization
    (`isAlmostPerfectNonlinear_iff_polarizedDeriv_eq_zero_of_vecBoolDeg_le_two`).
* **Jacobian Matrix, QAM, and EA-Recovery** (`Jacobian.lean`, `EARecovery.lean`):
  * Boolean vs. formal polynomial Jacobian (`jacobianMat_eq_map_polyJacobian_anf`), polynomial
    chain rule (`polyJacobian_ea_comp`) and Boolean failure example
    (`booleanChainRule_counterexample`).
  * Linear part $J_{\mathrm{lin}} F(x)$ (`linJacobian_mulVec_of_vecBoolDeg_le_two`,
    `linJacobian_mulVec_comm_of_vecBoolDeg_le_two`, `linJacobian_mulVec_self_of_vecBoolDeg_le_two`),
    repaired EA chain rule (`linJacobian_ea_eq`), and QAM correspondence
    (`vecMul_basis_linJacobian_eq_qamMatrix`).
  * Rank table and DDT identity (`rankDist_mul_two_pow_eq_fullDdtMult`), APN rank criterion
    (`isAlmostPerfectNonlinear_iff_forall_ne_zero_rank_linJacobian_eq`), linear system rank bounds
    (`finrank_range_jacobianIntertwiningMap_le`, `finrank_range_eaGuessLinearMap_le`,
    `finrank_range_eaMultiGuessLinearMap_le`), $(C_0, a)$ deduction (`isExtendedAffineEquiv_of_deduce`),
    algorithm soundness and completeness (`eaRecover_sound`, `eaRecover_complete`,
    `eaRecover_complete_full_threshold`), and Gold quadratic APN functions
    (`isAlmostPerfectNonlinear_goldVecFun`).
* **EA-Partitioning, Ortho-Derivative, Kim Mapping, Banff List, and Open Butterflies**
  (`SpectralInvariants.lean`, `OrthoDerivative.lean`, `CCZPartitioning.lean`, `KimAndBanff.lean`):
  * CCZ/EA invariants: Walsh zero subspace count (`IsCCZEquiv.card_walshZeroSubspaces_eq`),
    thickness spectrum (`IsExtendedAffineEquiv.thicknessSpectrum_eq`), $\Sigma^k$-multiplicities
    (`IsExtendedAffineEquiv.sigmaMultiplicities_eq`), and bent/non-bent component subspace counts
    (`IsExtendedAffineEquiv.bentComponentSubspaceCount_eq`,
    `IsExtendedAffineEquiv.nonBentComponentSubspaceCount_eq`).
  * Walsh-zeroes admissibility and permutation criteria
    (`isAdmissibleAffine_iff_map_inputSubspace_subset_walshZeroes`,
    `bijective_iff_inputSubspace_and_outputSubspace_subset_walshZeroes`) and permutation-shift EA
    criterion (`isExtendedAffineEquiv_iff_perm_affineEquiv`).
  * Ortho-derivatives (`isAlmostPerfectNonlinear_iff_existsUnique_orthoDerivative`,
    `vecMul_linJacobian_eq_zero_iff`, `orthoDerivative_ea_eq`,
    `IsExtendedAffineEquiv.orthoDerivative_isAffineEquiv`, `bijective_orthoDerivative_iff_odd`).
  * CCZ-to-EA bounds (`card_le_card_walshZeroSubspaces_of_pairwise_not_ea`,
    `card_image_thicknessSpectrum_le_of_ccz`), complementary-subspace permutation construction
    (`bijective_cczImageFun_of_isCompl`, `exists_linearEquiv_isCompl_perm`), all 13 Banff
    functions certified APN (`isAlmostPerfectNonlinear_banffList`, `isAlmostPerfectNonlinear_kimMap`),
    and generalized open butterfly involution (`openButterfly_involutive`).

## Verification

Verified with `lake build`,
`lake exe runLinter --no-build` (including axiom checks confirming all
public declarations depend solely on standard Lean axioms `propext`, `Classical.choice`,
`Quot.sound` with zero `sorry`), and `lake exe module-system 'Papers.arxiv_2103_00078'` (all 9
modules of `Papers.arxiv_2103_00078`).
