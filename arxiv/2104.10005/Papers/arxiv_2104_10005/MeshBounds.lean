module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vojtech Dvorak, Ohad Klein, "Probability
   Mass of Rademacher Sums Beyond One Standard Deviation", arXiv:2104.10005v4,
   https://arxiv.org/abs/2104.10005, DOI: https://doi.org/10.1137/21m1428212. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_10005.MeshBounds0325
public import Papers.arxiv_2104_10005.MeshBounds16
public import Papers.arxiv_2104_10005.MeshBounds025

/-!
# Certified 2D and 3D Mesh Lower Bounds for `arXiv:2104.10005v4`

This module re-exports the three kernel-certified adaptive mesh lower bounds:
- `mesh_0325_cert` (from `MeshBounds0325`),
- `mesh_16_cert` (from `MeshBounds16`), and
- `mesh_025_cert` (from `MeshBounds025`).
-/
