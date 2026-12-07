# Formalization of `arXiv:2105.02760v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

* **Paper**: Sean Eberhard, *"Sharply transitive sets in $\mathrm{PGL}_2(K)$"* (`arXiv:2105.02760v2`)
* **Source file**: `P1.tex`
* **Umbrella module**: `Papers.arxiv_2105_02760` (`Papers/arxiv_2105_02760.lean`)

## Source & Attribution

- **Title**: *Sharply transitive sets in $\mathrm{PGL}_2(K)$*
- **Author(s)**: Sean Eberhard
- **Copyright**: Copyright © 2021 Sean Eberhard (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.02760 (`arXiv:2105.02760v2`); DOI: https://doi.org/10.1515/advgeom-2021-0029
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization establishes the Bader–Lunardon–Thas theorem and its coset corollary via Sean Eberhard's self-contained finite-field proof:

1. **General sharply transitive subsets & Latin squares (`PaperLib.GroupTheory.SharplyTransitive.Basic`)**:
   - `MulAction.IsSharplyTransitive X S` (`∀ x y : X, ∃! g : G, g ∈ S ∧ g • x = y`), basepoint orbit bijection `MulAction.equivOfBasepoint : S ≃ X`, cardinality identity `Nat.card S = Nat.card X`, fixed-point-freeness when `1 ∈ S`, multiplicative-closure subgroup criteria, and invariance under inversion, left/right translation, and conjugation.
   - Bijection between sharply transitive subsets of `Equiv.Perm α` and row-permutation sets of `LatinSquare α` (`LatinSquare.rowEquiv_injective`, `LatinSquare.isSharplyTransitive_range_rowEquiv`, `MulAction.IsSharplyTransitive.exists_latinSquare_range_rowEquiv`, `MulAction.IsSharplyTransitive.existsUnique_latinSquare_isReducedAt`), together with `MulAction.permFinThreeCosetWitness` and the normalized `5 × 5` non-subgroup separation witness `MulAction.permFinFiveNonSubgroupWitness`.
2. **Projective line coordinate action, entry ratios & non-split tori (`Papers.arxiv_2105_02760.ProjectiveLineOps`)**:
   - Explicit coordinate characterizations of `PGL(2, K)` acting on `ℙ K (Fin 2 → K)`, scalar-invariant entry ratios `Papers.arxiv_2105_02760.entryRatioCA`, `entryRatioBD`, `entryRatioAB`, `entryRatioDC`, upper-unitriangular transvections `upperUnitGL` / `upperUnitPGL`, and regular non-split torus subgroups `nonSplitTorusPGL F E` built on `TauCeti.GL2NonSplitTorusHom`.
3. **Eberhard's Key Lemma (`Papers.arxiv_2105_02760.TangentLemma`)**:
   - `Papers.arxiv_2105_02760.eberhard_key_lemma` (Eberhard's finite-field analog of Segre's lemma of the tangents, `P1.tex` lines 178–190), proved unconditionally over every finite field `K` including all coincidence cases `g₁ = g₄` and/or `g₂ = g₃`.
4. **Bader–Lunardon–Thas Theorem, Abstract Corollary & Witnesses (`Papers.arxiv_2105_02760.MainTheorem`)**:
   - `Papers.arxiv_2105_02760.mul_mem_of_isSharplyTransitive_one_mem`: multiplicative closure of `1`-containing sharply transitive subsets of `PGL(2, K)` over finite `K` (`P1.tex` lines 225–269).
   - `Papers.arxiv_2105_02760.exists_subgroup_eq_of_isSharplyTransitive_one_mem` & `Papers.arxiv_2105_02760.exists_regular_subgroup_eq_of_isSharplyTransitive_one_mem`: Bader–Lunardon–Thas theorem (`P1.tex`, ``, lines 161–165).
   - `Papers.arxiv_2105_02760.exists_leftCoset_subgroup_of_isSharplyTransitive`, `exists_rightCoset_subgroup_of_isSharplyTransitive`, `exists_leftCoset_and_rightCoset_subgroup_of_isSharplyTransitive`, & `isSharplyTransitive_iff_exists_leftCoset_regularSubgroup`: left-coset, right-coset, dual, and biconditional forms of the Abstract Corollary (`P1.tex`, lines 136–137).
   - Joint intended-domain witnesses: universal non-split torus regularity (`isSharplyTransitive_nonSplitTorusPGL`, `isSimplyTransitive_nonSplitTorusPGL`), shifted non-subgroup cosets (`upperUnit_mul_nonSplitTorusPGL_witness`), and concrete finite-field witnesses over $\mathbb{F}_3$ (`zmodThree_nonSplitTorus_witness`, order-4 regular subgroup, shifted non-subgroup coset, and joint `eberhard_key_lemma` quadruple with $M_2 \neq M_3$) and $\mathbb{F}_2$ (`zmodTwo_nonSplitTorus_witness`, order-3 regular subgroup and shifted non-subgroup coset).

## Source Notes

* Line 143 of `P1.tex` has a minor typographical prose slip writing *"there is a unique $g \in G$ such that $gx = y$"* where *"unique $g \in S$"* is meant. This does not invalidate any theorem or lemma claim (`## Formalization Notes` is `None.`), and `MulAction.IsSharplyTransitive` formalizes the intended `g ∈ S` condition.
* Historical remarks in `P1.tex` citing Dickson's classification of regular subgroups (lines 149–158) and the remark on sharply 2-transitive subsets corresponding to projective planes (line 145) are contextual background rather than claims proved or asserted as theorems in the paper.
