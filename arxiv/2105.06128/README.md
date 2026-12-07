# The Bernstein Center in Natural Characteristic (`arXiv:2105.06128`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Konstantin Ardakov and Peter Schneider, *"The Bernstein center in natural characteristic"* (`arXiv:2105.06128`, `2021-05-13`).

## Formalization Notes

**Source**: Konstantin Ardakov, Peter Schneider, *"The Bernstein center in natural characteristic"*, `arXiv:2105.06128v2` (`2021-05-13`), `main.tex`.

### 1. Statement Discrepancy in Corollary `cor:OrbitSumsGen` (Section 5, lines 510–517)

#### Compiled Source Claim

In `main.tex`, Section 5, Corollary `cor:OrbitSumsGen` (lines 510–517), under the assumptions that $\Gamma$ is a pro-$p$ group acting continuously on a profinite set $Y$, $R$ is a ring of characteristic $p$, and $\Delta_\Gamma(Y)$ is closed in $Y$, the source states that the natural map
$$j : R[[\Gamma \backslash \Delta_\Gamma(Y)]] \to R[[\Delta_\Gamma(Y)]]^\Gamma$$
is an isomorphism (with the proof stating that $j$ extends $\upsilon_{\Delta_\Gamma(Y)}$ and has closed image by functoriality of the $Z \mapsto R[[Z]]$ construction).

#### Counterexample to the Unweighted Quotient Module Formulation

If $R[[\Gamma \backslash \Delta_\Gamma(Y)]]$ is interpreted as the unweighted profinite permutation module of the quotient profinite space $\Gamma \backslash \Delta_\Gamma(Y)$ (as $Z \mapsto R[[Z]]$ is covariant, the quotient map $\Delta_\Gamma(Y) \twoheadrightarrow \Gamma \backslash \Delta_\Gamma(Y)$ induces a continuous surjection $R[[\Delta_\Gamma(Y)]] \twoheadrightarrow R[[\Gamma \backslash \Delta_\Gamma(Y)]]$ in the opposite direction, rather than an embedding $j$ into $R[[\Delta_\Gamma(Y)]]^\Gamma$), then in general no continuous map
$$j : R[[\Gamma \backslash \Delta_\Gamma(Y)]] \to R[[\Delta_\Gamma(Y)]]^\Gamma$$
can agree with the orbit-sum map $\upsilon_{\Delta_\Gamma(Y)}$ on discrete orbit basis elements.

Specifically, [`corOrbitSumsGen_unweighted_counterexample`](Papers/arxiv_2105_06128/ProfinitePermutation/ClosedDelta.lean) constructs a counterexample for every prime $p$:
- Take $\Gamma = \mathrm{Multiplicative}(\mathbb{Z}/p\mathbb{Z})$ (a finite $p$-group, hence pro-$p$), $R = \mathbb{Z}/p\mathbb{Z}$ (characteristic $p$), and $Y = (\mathbb{N} \times \mathbb{Z}/p\mathbb{Z}) \cup \{\infty\}$ (`CounterexampleY p`, the Alexandroff one-point compactification of $\mathbb{N} \times \mathbb{Z}/p\mathbb{Z}$) where $\Gamma$ acts by translation on the $\mathbb{Z}/p\mathbb{Z}$ factor and fixes $\infty$.
- Every $\Gamma$-orbit on $Y$ is finite (either size $p$ or size $1$), so $\Delta_\Gamma(Y) = Y$ is closed and $Y$ is profinite with a continuous $\Gamma$-action, satisfying all hypotheses of Corollary `cor:OrbitSumsGen`.
- The sequence of $p$-element orbits $O_n = \{n\} \times \mathbb{Z}/p\mathbb{Z}$ converges to the fixed point $\{\infty\}$ in $\Gamma \backslash Y$, so the discrete orbit basis elements $[O_n]$ converge to $[\{\infty\}]$ in the unweighted profinite permutation module $R[[\Gamma \backslash Y]]$.
- However, in $R[[Y]]^\Gamma$ with $\mathrm{char}(R) = p$, any projection onto a $\Gamma$-stable open partition $\mathcal{Q}$ containing $\infty$ eventually merges all $p$ points of $O_n$ into the $\Gamma$-invariant piece containing $\infty$ (since $O_n \subset Q_\infty$ for large $n$), giving coefficient $p = 0 \in R$; hence $\upsilon_Y(O_n) \to 0$ in $R[[Y]]^\Gamma$, whereas $\upsilon_Y(\{\infty\}) \neq 0$ (seen at the discrete partition $\bot$). By continuity, any extension $j$ would force $\upsilon_Y(\{\infty\}) = 0$, a contradiction.

#### Adjusted formulation Formalized in Lean

1. **Weighted projective limit (`f:GenInv`)**: Replacing $R[[\Gamma \backslash \Delta_\Gamma(Y)]]$ with the weighted projective limit `OrbitPermLimit R Γ (finiteOrbitSet Γ Y)` = $\varprojlim_{\mathcal{Q} \in \mathfrak{Q}(\Delta_\Gamma(Y))} R[\Gamma \backslash \mathcal{Q}]$ with weighted transition maps $\sigma_{\mathcal{Q}\mathcal{R}}(\mathcal{C}) = \frac{|\mathcal{C}|}{|\pi_{\mathcal{Q}\mathcal{R}}(\mathcal{C})|} \pi_{\mathcal{Q}\mathcal{R}}(\mathcal{C})$ repairs the isomorphism completely: [`orbitLimitEquivInvariantsOfIsClosed`](Papers/arxiv_2105_06128/ProfinitePermutation/ClosedDelta.lean) establishes a topological $R$-linear isomorphism `OrbitPermLimit R Γ (finiteOrbitSet Γ Y) ≃L[R] PermModuleInvariants R Γ (finiteOrbitSet Γ Y)`, and [`permModuleInvariantsEquivOfIsClosed`](Papers/arxiv_2105_06128/ProfinitePermutation/ClosedDelta.lean) establishes `PermModuleInvariants R Γ (finiteOrbitSet Γ Y) ≃L[R] PermModuleInvariants R Γ Y` whenever $\Delta_\Gamma(Y)$ is closed.
2. **Trivial-action equivalence for downstream results**: When $\Gamma$ acts trivially on $\Delta_\Gamma(Y)$ (no orbit-size multiplicity arises), [`permModuleTrivialEquiv`](Papers/arxiv_2105_06128/ProfinitePermutation/ClosedDelta.lean) identifies `PermModuleInvariants R Γ X` canonically with the unweighted profinite permutation module `PermModule R PUnit X`. In Section 6 (`prop-Ard2`), under `HasNoProperOpenCentralizers G`, the twisted action of $U_w$ on $\Delta_{U_w}(U)$ is indeed trivial (either $\Delta_{U_w}(U) = \emptyset$ or $w \in Z(G)$ and $\Delta_{U_w}(U) = Z(G) \cap U = Z(U)$ is central in $U$), so all subsequent results in Section 6 and Section 1 hold verbatim as stated.

## Source & Attribution

- **Title**: *The Bernstein center in natural characteristic*
- **Author(s)**: Konstantin Ardakov, Peter Schneider
- **Copyright**: Copyright © 2021 Konstantin Ardakov, Peter Schneider (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.06128 (`arXiv:2105.06128`); arXiv math.RT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Status

All definitions, lemmas, propositions, theorems, corollaries, remarks, and examples from `main.tex` (Sections 1–7) are formalized in Lean 4 under `namespace Papers.arxiv_2105_06128` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no custom or external axioms.

A statement discrepancy in Section 5, Corollary `cor:OrbitSumsGen` (regarding the unweighted profinite permutation module $R[[\Gamma \backslash \Delta_\Gamma(Y)]]$ versus the weighted projective limit $\varprojlim_{\mathcal{Q}} R[\Gamma \backslash \mathcal{Q}]$) is documented in `## Formalization Notes` together with an explicit compiling counterexample for every prime $p$ and its adjusted formulation used downstream.

## Main Results Formalized

1. **Positselski's Theorem & Bi-Equivariant Endomorphisms (§2, §7)**:
   - Smooth compactly supported functions `SmoothCompactlySupported G k` ($C_c^\infty(G, k)$) with left, right, and bi-regular smooth representations (`leftRegularRep`, `rightRegularRep`, `biRegularRep`).
   - Isomorphism `thetaAlgEquiv : forgetfulEndAlgebra k G ≃ₐ[k] End_{Mod(G_r)}(C_c^∞(G, k))` (`prop:Pos`, proved via `lem:A1`, `lem:A2`, and Steps 1–6 in §7) and `bernsteinCenterEquivEndBiRegular : 𝔷(G) ≃ₐ[k] End_{Mod(G × G)}(C_c^∞(G, k))` (`cor:B`).
2. **Completed Center Algebra & Natural Map $\Phi$ (§3, §6 `lem:ResSurj`)**:
   - Completed group algebra `completedAbelianGroupAlgebra k Z` ($\widehat{k[Z]} = \varprojlim_{Z' \in \mathrm{Op}_c(Z)} k[Z/Z']$), direct-product decomposition (`rem:hkZdesc`), and local-field unit specialization $\widehat{k[F^\times]} \simeqₐ[k] k[T, T^{-1}][[o_F^\times]]$.
   - Injective $k$-algebra homomorphism `phiAlgHom : k̂[Z(G)] →ₐ[k] 𝔷(G)` (`lem:k[[ZG]]action`, `lem:PhiMap`, `prop:Phi_C`), isomorphism `phiCommAlgEquiv` for commutative locally profinite groups (`prop:commutative`), injective map `centerToBernsteinCenterAlgHom : 𝔷(Z(G)) →ₐ[k] 𝔷(G)` (`cor:Z-G`), and surjective restriction `resClosedSubgroup` (`lem:ResSurj`).
3. **Universal Endomorphism Ring (§4)**:
   - Compact smooth induction `indLeftObj`, transitivity of induction (`f:trans-ind`, `f:Gr`, `f:Ur`), first Frobenius reciprocity (`f:frob-rec`), Mackey decomposition across double coset transversals (`f:mackey`), second Frobenius reciprocity (`f:frob2`, `f:frob2iso`), completed-group-algebra identification `k[[U_ℓ]] ≃ End_{Mod(U_r)}(C^∞(U, k))`, and embedding `omegaUMap : End_{Mod(G × U)}(C) → ∏ w, k[[U]]_w` with its exact image description (`f:OmegaU`, `f:imOmegaU`).
4. **Fixed Points in Profinite Permutation Modules (§5)**:
   - Open clopen stabilizers (`OpenStab`), existence and cofinality of $\Gamma$-stable open partitions (`lem:EqRefsExist`, `lem:EqPtsCofinal`), permutation modules `PermModule R Γ Y` ($R[[Y]]$), finite invariants (`FiniteInvariants`), weighted transition maps `sigmaQR` (`f:sigmaQR`, `f:GenInv`), current criterion (`lem:currents`), density of finite-orbit sums for pro-$p$ actions in characteristic $p$ (`FixedPoint`), sharp weighted isomorphism + trivial-action equivalence repairing `cor:OrbitSumsGen` (see `## Formalization Notes`), and the $\mathbb{Z}_p$-example where $\Delta_\Gamma(Y)$ is open and not closed.
5. **Main Bernstein Center Isomorphisms (§1, §6 part 1)**:
   - Under `LocallyProP G p` and `HasNoProperOpenCentralizers G` over a ring `k` of characteristic $p$: characterization of $k[[U]]_w$ as $k[[Z(U)]]$ for $w \in \mathcal{Z}$ and $0$ otherwise (`prop:Ard`, `lem:centraliser`, `rem:centers`, `prop:twistedDelta`, `cor:CalcTwDelta`, `prop-Ard2`), commutative restriction diagram (`lem:DiagComm`), and main $k$-algebra isomorphisms `phiAlgEquiv : k̂[Z(G)] ≃ₐ[k] 𝔷(G)` (`thm:MainIntro`, `thm:Main`) and `centerToBernsteinCenterAlgEquiv : 𝔷(Z(G)) ≃ₐ[k] 𝔷(G)` (`cor:Main`, Intro Corollary).
6. **Algebraic Groups over Nonarchimedean Local Fields (§6 parts 2–3)**:
   - Local Inverse Function Theorem charts on submersive presentations (`SubmersiveIFT`), valuation-density of Zariski-dense opens (`prop:density`), locally compact / Hausdorff / totally disconnected / locally pro-$p$ structure on $G(F)$ (`GroupSchemePoints`), absence of proper open centralizers (`noProperOpenCentralizers_points`) and finite center for semisimple affine group schemes (`finite_center_points_semisimple`), Theorem `thm:open-cent` (`openCentralizer_bernsteinCenter_points` and characteristic-zero Cartier specialization), Corollary `cor:semisimple` (`semisimpleGroupAlgebraEquivBernsteinCenter`), and concrete $\mathbb{Q}_p$-rational point witnesses on $\mathrm{SL}_2(\mathbb{Q}_p)$ and $\mathbb{G}_m(\mathbb{Q}_p)$ over $\mathbb{Z}/p\mathbb{Z}$.

## Module Map

| Module | Sections / Labels Covered |
|:--- |:--- |
| [`../arxiv_2105_06128.lean`](Papers/arxiv_2105_06128/) | Root module re-exporting all sections |
| [`Positselski/`](Papers/arxiv_2105_06128/Positselski.lean) (`SmoothFunctions`, `PositselskiTheorem`) | §1–§2 (`SmoothCompactlySupported`, `𝔷(G)`, `prop:Pos`, `cor:B`), §7 (`lem:A1`, `lem:A2`, Steps 1–6) |
| [`BernsteinCenter/`](Papers/arxiv_2105_06128/BernsteinCenter.lean) (`CompletedCenterAlgebra`, `CenterAction`) | §2 (`Op_c`), §3 (`k̂[Z]`, `rem:hkZdesc`, `Fˣ`, `lem:k[[ZG]]action`, `lem:PhiMap`, `prop:Phi_C`, `prop:commutative`, `cor:Z-G`), §6 (`lem:ResSurj`) |
| [`UniversalEndomorphism/`](Papers/arxiv_2105_06128/UniversalEndomorphism.lean) (`CompactInduction`, `Mackey`, `OmegaMap`, `TwistedEndomorphisms`) | §4 (`f:trans-ind`, `f:Gr`, `f:Ur`, `f:frob-rec`, `f:mackey`, `f:frob2`, `f:frob2iso`, `f:Omega`, `f:imOmega`, `f:OmegaU`, `f:imOmegaU`) |
| [`ProfinitePermutation/`](Papers/arxiv_2105_06128/ProfinitePermutation.lean) (`Partitions`, `OrbitInvariants`, `Module`, `ClosedDelta`) | §5 (`OpenStab`, `lem:EqRefsExist`, `lem:EqPtsCofinal`, `R[[Y]]`, `FiniteInvariants`, `f:GenInv`, `lem:currents`, `FixedPoint`, repaired `cor:OrbitSumsGen`, $\mathbb{Z}_p$ example) |
| [`TwistedActions/`](Papers/arxiv_2105_06128/TwistedActions.lean) (`Bridge`, `MainTheorem`) | §6 (`prop:Ard`–`prop-Ard2`, `f:ResFI`, `lem:DiagComm`, `prop:Main`, `thm:Main`, `cor:Main`), §1 (`thm:MainIntro`, Intro Corollary) |
| [`SubmersiveIFT.lean`](Papers/arxiv_2105_06128/SubmersiveIFT.lean) | §6 (`prop:density` local IFT chart helper) |
| [`SmoothPointDensity.lean`](Papers/arxiv_2105_06128/SmoothPointDensity.lean) | §6 (`prop:density`, point-space local compactness / Hausdorff / total disconnectedness) |
| [`GroupSchemePoints.lean`](Papers/arxiv_2105_06128/GroupSchemePoints.lean) | §6 (topological group and locally pro-$p$ structure on $G(F)$) |
| [`AlgebraicGroupCentralizers.lean`](Papers/arxiv_2105_06128/AlgebraicGroupCentralizers.lean) | §6 (`thm:open-cent` centralizer step, `cor:semisimple` finiteness, `SL₂`/`𝔾ₘ` centralizer witnesses) |
| [`AlgebraicGroups.lean`](Papers/arxiv_2105_06128/AlgebraicGroups.lean) | §6 (`locallyProP_points`, `thm:open-cent`, Cartier char-0 remark, `cor:semisimple`, `𝔾ₘ(F) ≃ₜ* Fˣ`, `SL₂(ℚ_[p])`/`𝔾ₘ(ℚ_[p])` witnesses) |
