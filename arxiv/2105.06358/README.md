# Inductive limits of quasi locally Baire spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Thomas E. Gilsdorf, *Inductive limits of quasi locally Baire spaces* (`arXiv:2105.06358`).

All definitions, intermediate lemmas, main theorems, and distinguishing examples from `main.tex` are formalized and machine-checked under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no additional axioms.

## Formalization Notes

See `## Formalization Notes` (`None.`).

Source: Thomas E. Gilsdorf, *Inductive limits of quasi locally Baire spaces* (`arXiv:2105.06358`, `main.tex`).

## Source & Attribution

- **Title**: *Inductive limits of quasi locally Baire spaces*
- **Author(s)**: Thomas E. Gilsdorf
- **Copyright**: Copyright © 2021 Thomas E. Gilsdorf (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.06358 (`arXiv:2105.06358v1`); arXiv math.FA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- **`PaperLib/Analysis/LocallyConvex/OpenMapping/StrictWeb.lean`**: Reusable library theory of strict absolutely convex De Wilde webs (`LocallyConvex.StrictWeb`, `LocallyConvex.StrictlyWebbedSpace`), permanence under countable seminorms / Fréchet / Banach spaces, closed subspaces, continuous linear surjections, and countable unions, topological compatibility of strict strands, and W. Robertson's localization theorem for closed-graph linear maps from first-countable Baire spaces.
- **`Papers/arxiv_2105_06358.lean`**: Top-level module re-exporting all formalization submodules.
- **`Papers/arxiv_2105_06358/Defs.lean`**: Standing conventions over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, disks (`IsDisk`), bounded disks (`IsBoundedKDisk`), Banach and Baire disks (`IsKBanachDisk`, `IsBaireDisk`), locally complete and locally Baire spaces (`IsLocallyComplete`, `IsLocallyBaire`), Definition 1 (`IsQuasiLocallyComplete`), Definition 2 (`IsQuasiLocallyBaire`), locally convex inductive limits (`indlimTopology` via `TauCeti.finalLocallyConvexTopology`), regularity (`IsRegular`), strict webbedness of inductive limits (`indlimTopology_strictlyWebbedSpace`), and Hausdorffness of regular inductive limits (`indlimTopology_t2Space_of_isRegular`).
- **`Papers/arxiv_2105_06358/InductiveLimit.lean`**: Lemma 1 (`lemma1`), closed-graph and local-Baireness helper lemmas (`diskSpanInclusionLinear_isClosed_graph`, `isLocallyBaire_of_strictlyWebbed_isQuasiLocallyBaire`), Theorem 1(a) (`theorem1_a`), Qiu's theorem corollary (`theorem1_a_of_quasiLocallyComplete`), Theorem 1(b) (`theorem1_b`), combined Theorem 1 (`theorem1`), and an infinite-dimensional strict LF-space joint-hypothesis witness (`theorem1_nonvacuous`).
- **`Papers/arxiv_2105_06358/Examples.lean`**: Normed-space characterizations of local completeness and local Baireness (`normed_isLocallyComplete_iff_completeSpace`, `normed_isLocallyBaire_iff_baireSpace`), Example 1 (`example1_of_infiniteDimensional_banach`, `example1_lp_two`: quasi-locally complete, non-locally Baire strictly finer norm on any infinite-dimensional Banach space), and Example 3 (`example3_weakSpace_of_infiniteDimensional_banach`, `example3_weakSpace_lp_two`: strictly webbed, locally complete, locally Baire, non-barrelled, non-Baire weak topology on any infinite-dimensional Banach space).
- **`Papers/arxiv_2105_06358/IncompleteBaire.lean`**: Duality-compatible topologies (`IsCompatibleTopology`), Mackey invariance of von Neumann bounded sets and Banach disks (`isVonNBounded_iff_of_isCompatibleTopology`, `isKBanachDisk_iff_of_isCompatibleTopology`, `isLocallyComplete_iff_of_isCompatibleTopology`, `isCompatibleQuasiLocallyComplete_iff_isLocallyComplete`), and Example 2 (`exists_incomplete_baire_normedSpace`, `example2_exists_incomplete_baire_space`: construction of an incomplete normed Baire subspace of $\ell^2(\mathbb{K})$ that is locally Baire and quasi-locally Baire, yet neither locally complete in any compatible locally convex topology nor quasi-locally complete with respect to compatible topologies).

## Correspondence with the Source Paper

| Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2105_06358`) |
|---|---|
| Standing definitions (`main.tex:58`) | `IsDisk`, `IsBoundedKDisk`, `IsKBanachDisk`, `IsBaireDisk`, `IsLocallyComplete`, `IsLocallyBaire`, `indlimTopology`, `IsRegular` |
| Definition 1 (`main.tex:69-70`) | `IsQuasiLocallyComplete` |
| Definition 2 (`main.tex:74-75`) | `IsQuasiLocallyBaire` |
| Lemma 1 (`main.tex:81-82`) | `lemma1` |
| Theorem 1(a) (`main.tex:60-62`) | `theorem1_a` |
| Theorem 1(b) (`main.tex:60, 63`) | `theorem1_b` |
| Theorem 1 (`main.tex:60-65`) | `theorem1` |
| Example 1 (`main.tex:98-101`) | `example1_of_infiniteDimensional_banach`, `example1_lp_two` |
| Example 2 (`main.tex:104-107`) | `exists_incomplete_baire_normedSpace`, `example2_exists_incomplete_baire_space` |
| Example 3 (`main.tex:112-114`) | `example3_weakSpace_of_infiniteDimensional_banach`, `example3_weakSpace_lp_two` |
