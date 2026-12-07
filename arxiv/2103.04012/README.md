# Formalization of `arXiv:2103.04012`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Diameter two properties in some vector-valued function spaces*
- **Author(s)**: Han Ju Lee, Hyung-Joon Tag
- **Copyright**: Copyright © 2021 Han Ju Lee, Hyung-Joon Tag (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.04012 (`arXiv:2103.04012v2`); arXiv math.FA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable definition, proposition, lemma, theorem, corollary, and remark in the compiled source `main.tex` is formalized in Lean 4 and proved **strictly under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms. See [Formalization Notes](#formalization-notes) for statement discrepancies (including an explicit counterexample on `FunctionAlgebra.diskPolynomialSubalgebra` showing that norm-closedness cannot be omitted in the Kim–Lee Urysohn lemma) and proof-level notes.

All standing hypotheses from Section 2 (`main.tex:113`, nontrivial complex Banach spaces $X, Y$ for ball-algebra and vector-valued ball-space corollaries; compact Hausdorff $K$) are explicitly carried in the corresponding Lean theorem signatures.

## Architecture & Supporting Modules

Reused general theory and paper-specific formalization modules:

- **Reusable library foundations**:
  - `PaperLib.Analysis.DiameterTwo.Diametral`: `IsDeltaPoint`, `IsDaugavetPoint`, `HasConvexDLD2P`, `HasDLD2P`, `HasDD2P`, `HasSSD2P`, point-wise characterizations, AHLP projection criterion (`isDeltaPoint_iff_forall_opNorm_id_sub_proj_ge_two`), Becerra Guerrero–López Pérez $\infty$-sum stability (`HasD2P.prod_top`), and `RCLike` / `LinearIsometryEquiv` transfers.
  - `PaperLib.Analysis.BanachAlgebra.UniformAlgebra`: `IsFunctionAlgebra`, `IsUniformAlgebra`, Gelfand range uniform algebra isometry, `IsSomewhatRegular`, `StrongPeakPoint`, `StrongPeakPointCompact`, Kim–Lee peaking lemma (`urysohn_strongPeak`), and `diskPolynomialSubalgebra`.
  - `PaperLib.Analysis.BanachAlgebra.ShilovBoundary`: boundaries, Shilov boundary, state space, Choquet boundary, strong boundary points (Dales 4.3.2, 4.3.5, 4.3.7a), closed boundary restriction isometry, and isolated Shilov peak construction.
  - `PaperLib.Analysis.BanachAlgebra.SymmetricDiameterTwo`: Cascales–Guirao–Kadets Urysohn lemma (`urysohn_strongBoundary`), somewhat regularity on the Shilov boundary (`isSomewhatRegular_restrictShilov`), and Abrahamsen–Nygaard–Põldvere $\mathrm{SSD2P}$ theorem (`hasSSD2P_of_infiniteDimensional`).
- **Paper modules** (`Papers/arxiv_2103_04012/`):
  - `CompatibleTopology.lean`: compatible dual-pair topologies $\tau$, Mackey–Arens orderings, norm-closed $1$-norming dual `(X, τ)*`, and completeness of `CompatibleContinuousMap` (`prop:ckxbanach`).
  - `FunctionSpaceAndBallAlgebras.lean`: `IsBoundedVectorFunctionSpace` (`def:functionspacevector`), $C_b(B_X, Y)$, $A_b(B_X, Y)$, and $A_u(B_X, Y)$.
  - `VectorFunctionSpace.lean`: `IsVectorFunctionSpace` (`def:funtionspace`), `ContainsTensorProduct`, scalar uniform algebra specialization, and isometric boundary/Shilov restrictions (`lem:AKXisom`).
  - `SSD2PAndD2P.lean`: $\mathrm{SSD2P}$ of infinite-dimensional uniform algebras (`th:mainA`) and $C_b, A_b, A_u(B_X)$, $\infty$-sum D2P (`lem:inftysum`), and the three-case proof of the D2P for $A(K, (X, \tau))$ (`th:d2pakx`) and its norm/weak/weak$^*$ specializations.
  - `GelfandRepresentation.lean`: isometric Gelfand isomorphism of $A(\Omega, X)$ into $A(M_A, (X^{**}, w^*))$ (`thm:Gelfand` and its three propositions), plus the D2P for $A(\Omega, X)$ and $C_b, A_b, A_u(B_X, Y)$.
  - `DaugavetAndDeltaPoints.lean`: projection criterion (`lem:deltapoint`), norm-attainment at a Shilov limit point (`th:dpointakx`, `cor:daugavetakx`), characterization for uniformly convex $X$ and scalar $A(K)$ (`th:deqakx`, `th:dpoint`), and equivalence of Daugavet, $\mathrm{DD2P}$, $\mathrm{DLD2P}$, and no isolated Shilov points (`lemma:equiDau`).
  - `StrongPeakConvexDLD2P.lean`: Kim–Lee Urysohn lemma (`lem:urysohnsp`) with non-closed polynomial counterexample, sufficient condition for $\mathrm{convex\text{-}DLD2P}$, and the separating example $C(\{1/(n+1) : n \in \mathbb{N}\} \cup \{0\})$.

## Statement Mapping (`main.tex`)

| Paper item | Location | Lean declaration(s) |
| :--- | :--- | :--- |
| Def (Classical D2Ps) | `main.tex:87-93` | `NormedSpace.HasSD2P`, `HasD2P`, `HasLD2P` |
| Def ($\Delta$-point, Daugavet pt) | `main.tex:97` | `NormedSpace.deltaSet`, `IsDeltaPoint`, `IsDaugavetPoint` |
| Def (Diametral D2Ps) & equivs | `main.tex:99-108` | `NormedSpace.HasConvexDLD2P`, `HasDLD2P`, `HasDD2P`, `hasDLD2P_iff_forall_isDeltaPoint`, `hasDaugavetProperty_iff_forall_isDaugavetPoint` |
| Compatible dual-pair $\tau$ | `main.tex:114-116` | `IsCompatibleDualPair`, `.norm_le_top`, `.top_le_weak`, `.mackeyTopology_le_top`, `.bddAbove_norm_of_isCompact` |
| Prop `prop:ckxbanach` | `main.tex:121-143` | `CompatibleContinuousMap`, `CompatibleContinuousMap.instCompleteSpace` |
| Uniform / function algebras | `main.tex:145-146` | `FunctionAlgebra.IsFunctionAlgebra`, `FunctionAlgebra.IsUniformAlgebra` |
| Def `def:funtionspace` | `main.tex:149-155` | `IsVectorFunctionSpace`, `ContainsTensorProduct` |
| Boundaries, Choquet, Shilov | `main.tex:158` | `FunctionAlgebra.IsBoundary`, `shilovBoundary`, `choquetBoundary`, `StrongBoundaryPoint`, `mem_choquetBoundary_iff_strongBoundaryPoint`, `shilovBoundary_eq_closure_choquetBoundary` |
| Lemma `th:urysohn` (CGK 2.5) | `main.tex:163-168` | `FunctionAlgebra.urysohn_strongBoundary` |
| Lemma `lem:AKXisom` | `main.tex:173-183` | `norm_restrict_eq_of_isBoundary`, `restrictBoundaryEquiv`, `isVectorFunctionSpace_restrictBoundary` |
| Lemma `lem:auxiso` | `main.tex:187-193` | `FunctionAlgebra.exists_peak_isolated_shilovBoundary` |
| §3 Defs (`SSD2P`, somewhat reg.) | `main.tex:198-208` | `NormedSpace.HasSSD2P`, `FunctionAlgebra.IsSomewhatRegular`, `uniformAlgebra_isSomewhatRegular_shilov` |
| Thm `th:mainA` (ANP 2.2) | `main.tex:209-211` | `uniformAlgebra_hasSSD2P` (`FunctionAlgebra.hasSSD2P_of_infiniteDimensional`) |
| §3 Cor ($C_b, A_b, A_u(B_X)$ SSD2P) | `main.tex:215-217` | `closedUnitBallContinuous_hasSSD2P`, `closedUnitBallHolomorphic_hasSSD2P`, `closedUnitBallHolomorphicUnif_hasSSD2P` |
| Lemma `lem:inftysum` (BL 2.2) | `main.tex:225-227` | `hasD2P_prod_top` (`NormedSpace.HasD2P.prod_top`) |
| Thm `th:d2pakx` | `main.tex:230-285` | `isVectorFunctionSpace_hasD2P` |
| §4 Cor ($A(K,X), A(K,(X,w)), A(K,(X^*,w^*))$) | `main.tex:289-291` | `isVectorFunctionSpace_norm_hasD2P`, `isVectorFunctionSpace_weak_hasD2P`, `isVectorFunctionSpace_weakDual_hasD2P` |
| Def `def:functionspacevector` | `main.tex:295-301` | `IsBoundedVectorFunctionSpace` |
| §4 Prop (Gelfand isometry) | `main.tex:314-333` | `vectorGelfandMap`, `norm_vectorGelfandMap`, `vectorGelfandEquiv` |
| Prop `prop:conduno` | `main.tex:337-343` | `baseAlgebraSet_gelfandRangeSubmodule`, `isUniformAlgebra_base_gelfandRangeSubmodule` |
| Prop `prop:condtres` | `main.tex:345-357` | `smul_mem_gelfandRangeSubmodule` |
| Thm `thm:Gelfand` | `main.tex:308-310` | `isVectorFunctionSpace_gelfandRange` |
| §4 Cor ($A(\Omega, X)$ D2P) | `main.tex:361-363` | `isBoundedVectorFunctionSpace_hasD2P` |
| §4 Cor ($C_b, A_b, A_u(B_X, Y)$ D2P) | `main.tex:366-368` | `closedUnitBallContinuous_vector_hasD2P`, `closedUnitBallHolomorphic_vector_hasD2P`, `closedUnitBallHolomorphicUnif_vector_hasD2P` |
| Lemma `lem:deltapoint` | `main.tex:376-382` | `isDeltaPoint_iff_opNorm_id_sub_proj_ge_two` |
| Thm `th:dpointakx` | `main.tex:386-431` | `isDaugavetPoint_of_norm_attained_limit` |
| Cor `cor:daugavetakx` | `main.tex:435-437` | `hasDaugavetProperty_of_no_isolated_shilov` |
| Thm `th:deqakx` | `main.tex:444-498` | `exists_limit_shilov_norm_eq_of_isDeltaPoint`, `isDaugavetPoint_isDeltaPoint_tfae` |
| Cor `th:dpoint` | `main.tex:501-508` | `uniformAlgebra_isDaugavetPoint_tfae` |
| §5 Thm (Daugavet/DD2P/DLD2P equiv) | `main.tex:512-528` | `no_isolated_shilov_of_hasDLD2P`, `hasDaugavetProperty_tfae_of_uniformConvex` |
| Cor `lemma:equiDau` | `main.tex:531-539` | `uniformAlgebra_hasDaugavetProperty_tfae` |
| Lemma `lem:urysohnsp` (KL 3) | `main.tex:543-548` | `urysohn_strongPeak`, `urysohn_strongPeak_compact`, `urysohn_strongPeak_counterexample_nonclosed` |
| §5 Thm ($\mathrm{convex\text{-}DLD2P}$) | `main.tex:551-598` | `hasConvexDLD2P_of_strongPeak_inter_derived_shilov` |
| Cor `th:convexdld2p` | `main.tex:600-602` | `uniformAlgebra_hasConvexDLD2P_of_strongPeak_inter_derived_shilov` |
| §5 Remark ($C(\{1/n\}\cup\{0\})$) | `main.tex:604-606` | `convergentSeqCompact`, `convergentSeqSpace_hasConvexDLD2P_and_not_hasDLD2P` |

## Formalization Notes

Notes compiled against `main.tex` (`arXiv:2103.04012`, version submitted 2021-03-05).

### 1. Statement Discrepancies

### 1.1 Omitted norm-closedness hypothesis in `lem:urysohnsp` (`main.tex:543-548`)
- **Source text (`main.tex:543-544`)**: "Let $\Omega$ be a Hausdorff space and $A$ be a subalgebra of $C_b(\Omega)$. Suppose that $U$ is an open subset of $\Omega$ and $t_0 \in U \cap \rho(A)$." (In addition, line 544 prints `K \ U` instead of `\Omega \ U`.)
- **Discrepancy**: As stated without requiring $A$ to be closed in $C_b(\Omega)$, the conclusion fails. On the closed unit disk $\overline{\mathbb{D}} = \{z \in \mathbb{C} : |z| \le 1\}$, the subalgebra $\mathbb{C}[z]$ of polynomial functions (`FunctionAlgebra.diskPolynomialSubalgebra`) contains $1$ as a strong peak point (witnessed by $(1 + z)/2$), yet no polynomial $\varphi \in \mathbb{C}[z]$ can satisfy $\|\varphi\| = 1 = \varphi(1)$, $|\varphi(z)| < 1/2$ for $|z - 1| \ge 1/2$, and $|\varphi(z)| + \frac{1}{2}|1 - \varphi(z)| \le 1$ on $\overline{\mathbb{D}}$ (an elementary Taylor-series boundary-angle check at $z = 1$ forces $\varphi'(1) > 0$, after which evaluating along $z = e^{i\theta}$ for small $\theta > 0$ violates the inequality linearly in $\theta$).
- **Formalization**: `FunctionAlgebra.urysohn_strongPeak` (and `Papers.arxiv_2103_04012.urysohn_strongPeak`) includes the closedness hypothesis `IsClosed (A : Set (Ω →ᵇ ℂ))` (matching Kim–Lee [KL, Lemma 3], where $A$ is a closed subalgebra / uniform algebra). The non-closed counterexample is formally proved in `Papers.arxiv_2103_04012.urysohn_strongPeak_counterexample_nonclosed`.

### 1.2 Scalar-domain typo in `Corollary th:dpoint` (`main.tex:501-508`)
- **Source text (`main.tex:502, 506`)**: "Let $K$ be a compact Hausdorff space and let $\Gamma$ be the Shilov boundary of $A(K)$. Then for $f \in S_{A(K, X)}$, the following are equivalent: ... $\|f\|_\infty = |f(t_0)|$."
- **Discrepancy**: Line 502 prints $S_{A(K, X)}$ instead of $S_{A(K)}$, whereas the surrounding sentence (line 500: "consequences for a scalar-valued uniform algebra") and item (iii) ($|f(t_0)| = \|f\|_\infty$) show that $f \in S_{A(K)}$ is intended.
- **Formalization**: `Papers.arxiv_2103_04012.uniformAlgebra_isDaugavetPoint_tfae` is stated for $f$ on the unit sphere of a scalar uniform algebra $A \subseteq C(K, \mathbb{C})$.

### 2. Proof-Level Notes & Generalization

- **`th:dpointakx` (`main.tex:395`)**: The source proof picks the neighborhood $U = \{t \in \Gamma : \|f(t) - f(t_0)\|_X < \varepsilon\}$, which need not be open when $\tau$ is strictly coarser than the norm topology (such as the weak or weak$^*$ topology). Our proof (`isDaugavetPoint_of_norm_attained_limit`) instead chooses a compatible dual functional $x^* \in (X, \tau)^*$ with $\|x^*\| = 1$ and $\operatorname{Re} x^*(f(t_0)) > 1 - \varepsilon/4$ and sets $U = \{t \in \Gamma : \operatorname{Re} x^*(f(t)) > 1 - \varepsilon/4\}$, which is $\tau$-open for every compatible dual-pair topology and directly gives $\|f(t_n) + f(t_0)\|_X > 2 - \varepsilon$. The theorem statement itself is unchanged.
- **`th:d2pakx` Case (ii) (`main.tex:268`)**: The source proof evaluates $1 / \|a(t_n)\|_X$ starting from an arbitrary $a \in W \cap S_{A(\Gamma, X)}$ assuming $a(t_0) \ne 0$ at an accumulation point $t_0$ of isolated points $(t_n)$. In `isVectorFunctionSpace_hasD2P`, any initial $a_0 \in W \cap B_{A(\Gamma, X)}$ is first radially perturbed inside $W \cap B_{A(\Gamma, X)}$ by adding a small multiple of a map $g_0 \in A(\Gamma, X)$ with $y^*(g_0) = 1$, guaranteeing $a(t_0) \ne 0$; `ClusterPt` yields the subsequence in $a^{-1}(V)$ without sequential compactness.
- **`th:deqakx` (`main.tex:467, 474, 483-493`)**: In `(ii) ⇒ (iii)`, our proof (`exists_limit_shilov_norm_eq_of_isDeltaPoint`) handles $\Gamma \setminus F = \emptyset$ directly by cases, takes $\lambda_0 \in S_\mathbb{C}$ (rather than $B_\mathbb{C}$) in line 474, notes that `1/(2|F|) + 1 - (1 - \delta)/|F| + (|F| - 1)/|F| = 2 - (3/2 - \delta)/|F| \le 2 - 1/(2|F|)` since $\delta = \delta_X(1/(2|F|)) \le 1/4$, and drops the extraneous $\lambda_0$ in line 493.
- **Section 5 `convex-DLD2P` theorem (`main.tex:551-553`)**: While the paper states this theorem assuming $X$ is uniformly convex, the proof only applies `th:dpointakx` (which holds for an arbitrary complex Banach space $X$) to conclude $f_1, f_2 \in \Delta$. Accordingly, `hasConvexDLD2P_of_strongPeak_inter_derived_shilov` omits the unused `[UniformConvexSpace X]` hypothesis, strictly generalizing the result.
