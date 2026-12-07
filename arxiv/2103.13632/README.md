# Switching Equivalence of Hermitian Adjacency Matrices of Mixed Graphs

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Monu Kadyan and Bikash Bhattacharjya, *Switching equivalence of Hermitian adjacency matrices of mixed graphs* (`arXiv:2103.13632`, revised `2023-02-16`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no `sorry`s and no additional axioms.

## Formalization Notes

The notes below record two hypotheses omitted in theorem statements of Monu Kadyan and Bikash Bhattacharjya, *Switching equivalence of Hermitian adjacency matrices of mixed graphs* (`arXiv:2103.13632`), together with compiling counterexamples and amended formulations in this formalization, as well as a nonemptiness guard in Theorem 2.11.

### 1. Bipartite switching equivalence between $A$ and $-A$ (Theorem 2.7, `main.tex:205`)

- **Compiled statement (`arXiv:2103.13632`, Section 2, Theorem 2.7, `main.tex:205`)**: "If $A \in \mathcal{H}_n(\Gamma)$, then $A$ and $-A$ are switching equivalent if and only if $G_A$ is bipartite."
- **Note**: For $-A$ to belong to $\mathcal{H}_n(\Gamma)$ and for a bipartite $\{1, -1\}$-valued switching matrix $D(\theta)$ to take entries in $\Gamma$, the gain subgroup $\Gamma \le \mathbb{T}$ must contain $-1$. When $-1 \notin \Gamma$, even a bipartite graph with $A \in \mathcal{H}_n(\Gamma)$ can fail to be switching equivalent to $-A$ over $\Gamma$. The eigenvalue-symmetry corollary (Corollary 2.8, `main.tex:210`) still holds unconditionally for any subgroup $\Gamma \le \mathbb{T}$ by passing to a subgroup containing $-1$.
- **Counterexample (`Papers.arxiv_2103_13632.not_isSwitchingEquiv_neg_of_bot` in [Foundations.lean](Papers/arxiv_2103_13632/Foundations.lean))**: Taking $\Gamma = \{1\}$ (`⊥ : Subgroup Circle`) and $A$ to be the ordinary $\{0, 1\}$-adjacency matrix of $K_2$ on `Fin 2`, $A$ satisfies `InHermitianGainSet ⊥ A` and `(matrixGraph A).IsBipartite`, while diagonal switching over $\{1\}$ leaves $A$ unchanged and $A \neq -A$, so `¬ IsSwitchingEquiv ⊥ A (-A)`.
- **Amended theorem (`Papers.arxiv_2103_13632.isSwitchingEquiv_neg_iff_isBipartite` in [Foundations.lean](Papers/arxiv_2103_13632/Foundations.lean))**: Explicitly adds the hypothesis `(-1 : Circle) ∈ Γ`, under which the equivalence holds in full generality; `spectrumMultiset_symm_of_isBipartite` remains proved without requiring `-1 ∈ Γ`.

### 2. Orbit characterization of switching isomorphism (Theorem 5.2, `main.tex:741`)

- **Compiled statement (`arXiv:2103.13632`, Section 5, Theorem 5.2, `main.tex:741`)**: "If $A, B \in \mathcal{H}_n(\Gamma)$, then the gain graphs $G_A^\zeta$ and $G_B^\zeta$ are switching isomorphic if and only if $[A]$ and $[B]$ belong to the same orbit of $\Omega_{\mathcal{M}}(A)$ under the action of $\mathrm{Aut}(G_A)$."
- **Note**: The set $\Omega_{\mathcal{M}}(A)$ is defined in `main.tex:729-730` as the quotient of $\mathcal{M}(A) = \{B \in \mathcal{H}_n(\Gamma) \mid G_B = G_A\}$ by switching equivalence, and the proof at `main.tex:744` uses $G_A = G_C = G_B$ to infer that a gain-graph isomorphism $G_A^\zeta \cong G_C^\zeta$ yields $f \in \mathrm{Aut}(G_A)$. Without the assumption $G_A = G_B$, two matrices in $\mathcal{H}_n(\Gamma)$ with isomorphic but distinct underlying simple graphs are switching isomorphic yet fail to satisfy `matrixGraph B = matrixGraph A`, so $[B]$ does not lie in $\Omega_{\mathcal{M}}(A)$.
- **Counterexample (`Papers.arxiv_2103_13632.exists_isSwitchingIso_matrixGraph_ne` in [Automorphisms.lean](Papers/arxiv_2103_13632/Automorphisms.lean))**: On `Fin 3` over any subgroup $\Gamma \le \mathbb{T}$, the single-edge adjacency matrices `edge01Matrix` (edge $\{0, 1\}$) and `edge12Matrix` (edge $\{1, 2\}$) both belong to `InHermitianGainSet Γ` and satisfy `IsSwitchingIso Γ edge01Matrix edge12Matrix` via swapping $0$ and $2$, yet `matrixGraph edge12Matrix ≠ matrixGraph edge01Matrix` and there is no `f ∈ graphAut (matrixGraph edge01Matrix)` such that `IsSwitchingEquiv Γ (reindexMatrix f edge01Matrix) edge12Matrix`.
- **Amended theorem (`Papers.arxiv_2103_13632.isSwitchingIso_iff_mem_orbit` in [Automorphisms.lean](Papers/arxiv_2103_13632/Automorphisms.lean))**: Explicitly adds the hypothesis `matrixGraph B = matrixGraph A` ($B \in \mathcal{M}(A)$), under which the equivalence holds cleanly.

### 3. Spectral-symmetry bipartiteness criterion (Theorem 2.11, `main.tex:262-264`)

- **Compiled statement (`arXiv:2103.13632`, Section 2, Theorem 2.11, `main.tex:262-264`)**: "Let $A \in \mathcal{H}_n(\Gamma)$ and $\sum_{C \in \mathcal{C}_k(G_A)} \Re_A(C) \neq 0$ for all $k$, where $\mathcal{C}_k(G_A)$ is the set of all cycles of length $k$ in $G_A$. If eigenvalues of $A$ are symmetric about zero, then $G_A$ is bipartite."
- **Note**: For any finite graph $G_A$, $\mathcal{C}_k(G_A)$ is empty for $k < 3$ and for $k > n$, so an unguarded $\forall k$ quantifier over an empty sum $\sum_{C \in \emptyset} \Re_A(C) = 0$ would render the hypothesis false and the theorem vacuous. Both `Papers.arxiv_2103_13632.isBipartite_of_spectrumMultiset_symm_of_odd` (restricted to odd $k$) and `Papers.arxiv_2103_13632.isBipartite_of_spectrumMultiset_symm` in [Cospectrality.lean](Papers/arxiv_2103_13632/Cospectrality.lean) guard the quantification by `(cyclesOfLength (matrixGraph A) k).Nonempty`, capturing all cycle lengths present in $G_A$ (witnessed non-vacuously on `cycleGraph 4` by `isBipartite_witness_cycleGraph_four`).

## Source & Attribution

- **Title**: *Switching equivalence of Hermitian adjacency matrices of mixed graphs*
- **Author(s)**: Monu Kadyan, Bikash Bhattacharjya
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2103.13632 (`arXiv:2103.13632v2`); arXiv math.CO (submitted 2021-03-25, revised 2023-02-16)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Context

- **Axiom footprint**: Every theorem in `Papers.arxiv_2103_13632` and its supporting `PaperLib` carrier module depends only on the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Formalization notes (`## Formalization Notes`)**: Two statements in `arXiv:2103.13632` omit a hypothesis used in their proofs and admit counterexamples in full generality:
  1. Theorem 2.7 (`main.tex:205`, switching equivalence between $A$ and $-A$ iff $G_A$ is bipartite) requires `-1 ∈ Γ` (`not_isSwitchingEquiv_neg_of_bot` provides a `K_2` counterexample when `Γ = ⊥`, while `isSwitchingEquiv_neg_iff_isBipartite` proves the equivalence assuming `-1 ∈ Γ`, and `spectrumMultiset_symm_of_isBipartite` still holds for arbitrary `Γ`).
  2. Theorem 5.2 (`main.tex:741`, the `Aut(G_A)`-orbit characterization of switching isomorphism) requires `matrixGraph B = matrixGraph A` (`exists_isSwitchingIso_matrixGraph_ne` constructs a `Fin 3` counterexample when $G_A \neq G_B$, while `isSwitchingIso_iff_mem_orbit` proves the equivalence assuming `matrixGraph B = matrixGraph A`).
- **Cycle-length nonempty guard in `Cospectrality.lean`**: In Theorem 2.11 (`main.tex:262-264`), the condition $\sum_{C \in \mathcal{C}_k(G_A)} \Re_A(C) \neq 0$ ranges over cycle lengths `k` present in $G_A$. Both `isBipartite_of_spectrumMultiset_symm_of_odd` (restricted to odd `k`) and `isBipartite_of_spectrumMultiset_symm` quantify over `(cyclesOfLength (matrixGraph A) k).Nonempty` so empty sums at absent cycle lengths do not render the theorem vacuous (witnessed on `cycleGraph 4` by `isBipartite_witness_cycleGraph_four`).

## Module Map

All paper declarations live in `namespace Papers.arxiv_2103_13632` across the 12 concrete module leaves under [`Papers/arxiv_2103_13632/`](Papers/arxiv_2103_13632/).

- [`Foundations.lean`](Papers/arxiv_2103_13632/Foundations.lean) — Hermitian $\Gamma$-gain matrices (`InHermitianGainSet`), walk gains, diagonal switching equivalence, maximal forests and fundamental cycles, non-bridge/forest/chordless-cycle characterizations (Section 2, `main.tex:132-203`), bipartite switching with `-A` and spectral symmetry (`main.tex:205-213`), and the Figure 1 mixed triangle `c3MixedMatrix` (`main.tex:215-246`).
- [`Spectral.lean`](Papers/arxiv_2103_13632/Spectral.lean) — Elementary subgraphs $\mathcal{E}_k(G)$, directed cycle gains, and the Sachs-type characteristic polynomial coefficient and determinant formulas (`main.tex:248-258`).
- [`Cospectrality.lean`](Papers/arxiv_2103_13632/Cospectrality.lean) — Spectral-symmetry bipartiteness theorem (`main.tex:262-264`), Figure 2 cospectral mixed bowties (`bowtiePhiMatrix`, `bowtieGammaMatrix`, `main.tex:266-363`), and real-gain cospectrality characterizations (`main.tex:368-399`).
- [`CycleCounting.lean`](Papers/arxiv_2103_13632/CycleCounting.lean) — Mixed-graph gain-tuple counts $\alpha_x(n)$, transition matrix `L` and complement `Q = J_4 - L`, and closed-form parity/gain formulas (`main.tex:466-501`).
- [`MixedGraphs.lean`](Papers/arxiv_2103_13632/MixedGraphs.lean) — Fourth-root subgroup $\Gamma_4$, `MixedGraph G`, switching classes $\Omega_{\mathcal{M}}(G)$, fundamental-cycle and cyclomatic-number bounds `3^{ν(G)} ≤ |Ω_M(G)| ≤ 4^{ν(G)}`, and the two-private-edge equality theorem (`main.tex:88-105`, `403-430`).
- [`MixedStructure.lean`](Papers/arxiv_2103_13632/MixedStructure.lean) — Cactus theorem for negative and imaginary mixed graphs (`main.tex:435-441`) with `cycleGraph 3`, `completeGraph (Fin 4)`, and `bowtieTwoTriangles` witnesses, plus Cartesian products $G^\phi \square D^\gamma$ and their Kronecker-sum and switching theorems (`main.tex:443-451`).
- [`ClassSizes.lean`](Papers/arxiv_2103_13632/ClassSizes.lean) — Cut-edge lower bound `3^{|S|} ≤ |[G^φ]|` with equality on forests (`main.tex:459-464`) and closed-form switching-class sizes of mixed cycles $C_n^\phi$ (`main.tex:503-523`).
- [`BlockSizes.lean`](Papers/arxiv_2103_13632/BlockSizes.lean) — Restricted gain graphs $G^R$, block-product factorization $|[G^R]| = \prod_B |[G_B^R]|$, and the cactus switching-class size corollary (`main.tex:525-551`).
- [`PlaneGraphs.lean`](Papers/arxiv_2103_13632/PlaneGraphs.lean) — Shared inner-face gains $\zeta_{G^\phi}(E_{pq})$, inner-face switching characterization, admissible face-gain matrices $\Gamma_G(y)$, surjectivity of $T : [G^\phi] \to \Gamma_G(y)$, Theorem 4.8 (`card_switchingClass_planeGraph`), and `card_switchingClasses_planeGraph` (`main.tex:553-598`, `692-709`).
- [`ThetaGraph.lean`](Papers/arxiv_2103_13632/ThetaGraph.lean) and [`ThetaExample.lean`](Papers/arxiv_2103_13632/ThetaExample.lean) — Parameterized theta graph $\Theta(n_{11}, n_{12}, n_{22})$, `2`-vertex-connectivity, explicit genus-`0` surface embedding (Figure 3), exact $\Gamma_G(1, 1)$ and $\Gamma_G(1, -1)$ class-size formulas (`main.tex:601-688`), and concrete `Θ(2, 2, 2)` numerical witnesses (`51` and `46`).
- [`Automorphisms.lean`](Papers/arxiv_2103_13632/Automorphisms.lean) — Gain-graph isomorphisms and automorphisms, monomial characterization of switching isomorphism, directed/undirected automorphism intersections, and the $\mathrm{Aut}(G_A)$-orbit theorem (`main.tex:714-747`).

### Supporting Reusable Carrier Module

- `PaperLib/Combinatorics/SurfaceEmbedding/PlaneGraph.lean` — Reusable `SimpleGraph.PlaneGraph` structure on `TauCeti.SurfaceModel` genus-`0` closed 2-cell embeddings, providing 2-connected strong face cycles, dart orientation pairing, shared inner-face edge decompositions, and cycle-boundary orientation lemmas.

## Verification

```bash
lake build --no-ansi -q
lake exe runLinter --no-build Papers.arxiv_2103_13632.Foundations Papers.arxiv_2103_13632.Spectral Papers.arxiv_2103_13632.Cospectrality Papers.arxiv_2103_13632.CycleCounting Papers.arxiv_2103_13632.MixedGraphs Papers.arxiv_2103_13632.MixedStructure Papers.arxiv_2103_13632.ClassSizes Papers.arxiv_2103_13632.BlockSizes Papers.arxiv_2103_13632.PlaneGraphs Papers.arxiv_2103_13632.ThetaGraph Papers.arxiv_2103_13632.ThetaExample Papers.arxiv_2103_13632.Automorphisms
lake exe module-system Papers.arxiv_2103_13632.Foundations Papers.arxiv_2103_13632.Spectral Papers.arxiv_2103_13632.Cospectrality Papers.arxiv_2103_13632.CycleCounting Papers.arxiv_2103_13632.MixedGraphs Papers.arxiv_2103_13632.MixedStructure Papers.arxiv_2103_13632.ClassSizes Papers.arxiv_2103_13632.BlockSizes Papers.arxiv_2103_13632.PlaneGraphs Papers.arxiv_2103_13632.ThetaGraph Papers.arxiv_2103_13632.ThetaExample Papers.arxiv_2103_13632.Automorphisms
lake exe axioms --module Papers.arxiv_2103_13632.Foundations --module Papers.arxiv_2103_13632.Spectral --module Papers.arxiv_2103_13632.Cospectrality --module Papers.arxiv_2103_13632.CycleCounting --module Papers.arxiv_2103_13632.MixedGraphs --module Papers.arxiv_2103_13632.MixedStructure --module Papers.arxiv_2103_13632.ClassSizes --module Papers.arxiv_2103_13632.BlockSizes --module Papers.arxiv_2103_13632.PlaneGraphs --module Papers.arxiv_2103_13632.ThetaGraph --module Papers.arxiv_2103_13632.ThetaExample --module Papers.arxiv_2103_13632.Automorphisms
```
