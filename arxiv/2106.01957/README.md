# Shadowing as a Structural Property of the Space of Dynamical Systems

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jonathan Meddaugh, *"Shadowing as a Structural Property of the Space of Dynamical Systems"* (`arXiv:2106.01957v2`, DOI `10.3934/dcds.2021197`, *Discrete and Continuous Dynamical Systems*).

## Source & Attribution

- **Title**: *Shadowing as a Structural Property of the Space of Dynamical Systems*
- **Author(s)**: Jonathan Meddaugh
- **Copyright**: Copyright © 2021 Jonathan Meddaugh (`arXiv:2106.01957v2`; published in *Discrete and Continuous Dynamical Systems*, 2022; retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.01957 (`arXiv:2106.01957v2`); DOI: https://doi.org/10.3934/dcds.2021197; *Discrete and Continuous Dynamical Systems*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results in this formalization are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms:

- Every compiled definition, remark, lemma, proposition, theorem, and corollary in `CGPOTP.tex` (Sections 1–5) is formalized in `namespace Papers.arxiv_2106_01957`, building directly on canonical `Mathlib` uniform-convergence (`UniformFun`), continuous-map (`C(X, X)`), and `PaperLib` shadowing (`Dynamics.HasShadowing`, `Dynamics.IsDeltaPseudoOrbit`) and Horvath extension (`Topology.CStructure`, `Topology.CStructure.exists_continuous_extension_of_isMCSpace`) carriers.
- Section 5's open question asking whether there exist compact continuous dynamical systems having `CGPOTP` without `FGPOTP` (Question 27) is formalized as the proposition `CGPOTPNotFGPOTPQuestion`.

## Formalization Notes

The formalization follows the compiled numbering of `CGPOTP.tex` (arXiv:2106.01957v2) and incorporates the following minor clarifications and local repairs to preserve the intended statements and proofs:

- **Lemma 5 (`exists_uniformFun_orbit_of_consistent`)**: The source statement writes "for all $i \le N$, $g^i(z) = x_i$" with an unbound variable $N$, whereas the proof constructs $g$ satisfying $g(x_i) = x_{i+1}$ for all $i \in \omega$. The formalization states the intended full-orbit conclusion `∀ i : ℕ, (UniformFun.toFun g)^[i] (x 0) = x i` (and generalizes $f$ to any self-map on a bounded metric space).
- **Lemma 6 (`isolated_periodic_or_at_most_once_uniformFun`, `isolated_periodic_or_at_most_once_uniformFun_iSup`)**: The source statement omits the positivity hypothesis $\delta' > 0$, although the proof immediately begins "Fix $\delta' > 0$" (and $\delta' \le 0$ would make the strict supremum bound impossible). The formalization includes the explicit hypothesis `(hδ' : 0 < δ')`.
- **Theorem 10 (Horvath extension theorem, `Topology.CStructure.exists_continuous_extension_of_isMCSpace`)**: The cited statement omits the nonemptiness hypothesis on the closed subset $A \subseteq X$, which is needed to exclude the degenerate edge case $A = \emptyset$, $Y = \emptyset$, $X \neq \emptyset$ (where $Y$ is vacuously an $mc$-space and no map $X \to Y$ exists). The formalization includes `(hAne : A.Nonempty)`, which is satisfied at every call site in the paper ($C_p = \partial X_p \cup \{p\}$).
- **Lemma 17 (`isolated_periodic_or_at_most_once_continuous`, `isolated_periodic_or_at_most_once_continuous_iSup`, and their map-level variants)**: As in Lemma 6, the source statement omits $\delta' > 0$ while the proof begins "Fix $\delta' > 0$". The formalization includes `(hδ' : 0 < δ')`.
- **Definition 25 (`HasCGPOTP`)**: In Section 5, the prose definition of `CGPOTP` repeats "functionally generated $\delta$-pseudo-orbit" in place of "continuously generated $\delta$-pseudo-orbit". `HasCGPOTP` formalizes the intended continuously generated condition matching Definition 24, the preceding sentence, and Corollary 26.

## Module Structure

- [`Papers/arxiv_2106_01957.lean`](Papers/arxiv_2106_01957/): Top-level module re-exporting all formalization components.
- [`Papers/arxiv_2106_01957/Defs.lean`](Papers/arxiv_2106_01957/Defs.lean): Core definitions for autonomous and nonautonomous pseudo-orbits and shadowing (`IsDeltaPseudoOrbit`, `HasShadowing`, `nonautonomousIterate`, `IsDeltaPseudoOrbitSeq`, `HasShadowingSeq`), perturbable spaces and maps (`IsPerturbableSpace`, `IsWeaklyPerturbableSpace`, `IsPerturbableMap`), functionally and continuously generated pseudo-orbit tracing properties (`HasFGPOTP`, `HasCGPOTP`), orbit sets (`orbitSet`), upper Hausdorff semicontinuity (`IsUpperHausdorffSemicontinuousAt`), and Question 27 (`CGPOTPNotFGPOTPQuestion`).
- [`Papers/arxiv_2106_01957/FunctionSpace.lean`](Papers/arxiv_2106_01957/FunctionSpace.lean): Structural characterizations of shadowing in the nonautonomous space $(X^X)^\omega$ (Theorem 3: `hasShadowingSeq_iff_uniformFun`; Corollary 4: `hasShadowing_iff_seq`) and the space $X^X$ of all self-maps (Lemma 5: `exists_uniformFun_orbit_of_consistent`; Lemma 6: `isolated_periodic_or_at_most_once_uniformFun`; Theorem 7, previewed in Section 1: `hasShadowing_iff_uniformFun`).
- [`Papers/arxiv_2106_01957/ContinuousPerturbability.lean`](Papers/arxiv_2106_01957/ContinuousPerturbability.lean): Sufficient topological conditions for perturbability (Proposition 11: `isPerturbableSpace_of_isMCSpace` via Horvath's extension theorem, `isPerturbableSpace_of_totallyDisconnectedSpace`, and concrete witnesses on `[0, 1]` and `ℕ → Bool`), nonautonomous continuous shadowing (Lemma 13, Theorem 14: `hasShadowingSeqC_iff`; Corollary 15: `hasShadowing_iff_seqC`), and finite-prefix continuous approximation (Lemma 16: `exists_continuousMap_approx_orbit_of_isPerturbableMap`, `exists_continuousMap_approx_orbit`).
- [`Papers/arxiv_2106_01957/ContinuousShadowing.lean`](Papers/arxiv_2106_01957/ContinuousShadowing.lean): Structural characterization of shadowing in $\mathcal{C}(X)$ for perturbable spaces and maps (Lemma 17: `isolated_periodic_or_at_most_once_continuous`; Theorem 18, previewed in Section 1: `hasShadowing_iff_continuousMap`; Corollary 19: `hasShadowing_iff_continuousMap_of_totallyDisconnected_or_isMCSpace`; Theorem 21: `hasShadowing_iff_continuousMap_of_isPerturbableMap`), equivalence of shadowing, `FGPOTP`, and `CGPOTP` (Corollary 26: `hasShadowing_iff_hasFGPOTP`, `HasFGPOTP.hasCGPOTP`, `hasShadowing_of_isPerturbableSpace_of_hasCGPOTP`), and equivalence with upper Hausdorff semicontinuity of the orbit map (Theorem 29: `hasShadowing_iff_isUpperHausdorffSemicontinuousAt_orbitSet`).
- [`PaperLib/Topology/ContinuousMap/HorvathExtension.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Topology/ContinuousMap/HorvathExtension.lean): Paper-independent formalization of Horvath's $c$-structures, $F$-sets, $mc$-spaces, and Horvath's generalized Dugundji extension theorem (Theorem 10: `Topology.CStructure.exists_continuous_extension_of_isMCSpace`).
