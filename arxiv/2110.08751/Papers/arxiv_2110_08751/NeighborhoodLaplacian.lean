module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jürgen Jost, Raffaella Mulas, Dong Zhang,
   "Petals and Books: The largest Laplacian spectral gap from 1", arXiv:2110.08751,
   https://arxiv.org/abs/2110.08751, DOI: https://doi.org/10.1002/jgt.22999. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jürgen Jost, Raffaella Mulas, and Dong Zhang,
"Petals and books: The largest Laplacian spectral gap from 1", arXiv:2110.08751 (v5),
https://arxiv.org/abs/2110.08751 (Journal of Graph Theory, https://doi.org/10.1002/jgt.22999).
Original paper copyright (c) 2023 Jürgen Jost, Raffaella Mulas, and Dong Zhang, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
or copyright holders is implied. See README.md.
-/

public import Papers.arxiv_2110_08751.PetalBookSpectra
public import Papers.arxiv_2110_08751.SpectralGap

/-!
# Gap Intervals and Neighborhood Graph Laplacians

This module formalizes exact normalized Laplacian spectral-gap evaluations on petal and bipartite
book graphs, normalized Laplacian gap intervals, and the spectral theory and sharp eigenvalue bounds
for Bauer–Jost neighborhood graph Laplacians `Δ^[ℓ] = I - (I - Δ)^ℓ` in Jürgen Jost, Raffaella
Mulas, and Dong Zhang, *Petals and books: The largest Laplacian spectral gap from 1*
(`arXiv:2110.08751v5`):

1. **Exact spectral gap `ε = 1 / 2` for petal and book graphs**: evaluates `normLapGapFromOne` to
   `1 / 2` on `SimpleGraph.friendshipGraph m` (`1 ≤ m`), `bipartiteBookGraph m` (`1 ≤ m`), and
   arbitrary finite graphs satisfying `IsPetalGraph` or `IsBipartiteBookGraph`, and records
   simultaneous presence of both `1 / 2` and `3 / 2` in the spectrum on at least `4` vertices.
2. **Normalized Laplacian gap intervals (`IsNormLapGapInterval`)**: defines normalized Laplacian gap
   intervals for graph properties and proves that `(1 / 2, 3 / 2)` is a gap interval for the class
   of connected simple graphs, witnessed by petal graphs of arbitrarily large odd order.
3. **Neighborhood graph Laplacians (`neighborhoodRwNormLap`, `neighborhoodNormLapMatrix`)**: defines
   the `ℓ`-step random-walk and symmetric neighborhood Laplacians `I - (I - Δ)^ℓ` and
   `1 - (1 - ℒ)^ℓ`, proves unconditional `D^{1/2}` intertwining and the exact spectral mapping
   `μ = 1 - (1 - λ_i)^ℓ`, establishes the universal gap-power bound `∃ i, |1 - λ_i^[ℓ]| ≤ ε(G)^ℓ`
   and the even-`ℓ` identity `λ_max^[ℓ] = 1 - ε(G)^ℓ` (hence `1 - ε(G)^ℓ ≤ λ_max^[ℓ] ≤ 1`), and
   proves sharpness of both even-`ℓ` bounds via petal/book graphs (`1 - 1 / 2^ℓ`) and
   `SimpleGraph.pathGraph 3` (`1`).

## Main declarations

- **Petal and book `normLapGapFromOne` evaluations**:
  `normLapGapFromOne_friendshipGraph`, `normLapGapFromOne_bipartiteBookGraph`,
  `IsPetalGraph.normLapGapFromOne_eq_half`, `IsBipartiteBookGraph.normLapGapFromOne_eq_half`,
  `IsPetalGraph.mem_range_ascNormLapEigenvalue_half_and_three_halves`,
  `IsBipartiteBookGraph.mem_range_ascNormLapEigenvalue_half_and_three_halves`.
- **Gap intervals**: `IsNormLapGapInterval`, `isNormLapGapInterval_def`,
  `isNormLapGapInterval_iff`, `isNormLapGapInterval_connected_half_three_halves`.
- **Neighborhood graph Laplacians and sharp bounds**:
  `neighborhoodRwNormLap`, `neighborhoodNormLapMatrix`,
  `sqrtDegMatrix_mulVec_neighborhoodRwNormLap`, `ascNeighborhoodNormLapEigenvalue`,
  `maxNeighborhoodNormLapEigenvalue`, `mem_range_ascNeighborhoodNormLapEigenvalue_iff`,
  `mem_range_ascNeighborhoodNormLapEigenvalue_iff_exists_rw`,
  `exists_ascNeighborhoodNormLapEigenvalue_abs_one_sub_le`,
  `exists_ascNeighborhoodNormLapEigenvalue_abs_one_sub_le_inv_two_pow`,
  `maxNeighborhoodNormLapEigenvalue_eq_one_sub_pow_normLapGapFromOne`,
  `one_sub_pow_normLapGapFromOne_le_maxNeighborhoodNormLapEigenvalue`,
  `one_sub_inv_two_pow_le_maxNeighborhoodNormLapEigenvalue`,
  `maxNeighborhoodNormLapEigenvalue_le_one`,
  `maxNeighborhoodNormLapEigenvalue_friendshipGraph_one`,
  `maxNeighborhoodNormLapEigenvalue_eq_of_isPetalGraph_or_isBipartiteBookGraph`,
  `maxNeighborhoodNormLapEigenvalue_pathGraph_three`.

## Implementation notes

- Standing convention on neighborhood order in Theorem 5 (``, line 238, "When `ℓ`
  is even, ... and both bounds are sharp"): in `Gap1.tex`, the neighborhood order satisfies `ℓ ≥ 1`
  per line 218 (`{Γ^[ℓ]}_{ℓ=1}^∞`). The general inequality `1 - ε(G)^ℓ ≤ λ_N^[ℓ] ≤ 1` holds for all
  even `ℓ ≥ 0` (reducing to `0 ≤ 0 ≤ 1` at `ℓ = 0`), while upper-bound sharpness `λ_N^[ℓ] = 1` on
  graphs with eigenvalue `1` (such as `SimpleGraph.pathGraph 3`) requires `1 ≤ ℓ` since
  `(1 - 1)^0 = 1` gives `λ_N^[0] = 0`.

## Source correspondence

Corresponds to `arXiv:2110.08751v5` (`Gap1.tex`):
- Section 1 (line 86) and Section 2 (lines 117 & 140):
  `normLapGapFromOne_friendshipGraph`, `normLapGapFromOne_bipartiteBookGraph`,
  `IsPetalGraph.normLapGapFromOne_eq_half`, `IsBipartiteBookGraph.normLapGapFromOne_eq_half`.
- Section 2, Remark 2 (lines 199–202):
  `IsNormLapGapInterval`, `isNormLapGapInterval_connected_half_three_halves`.
- Section 2, Theorem 5 (``, lines 215–240):
  `neighborhoodRwNormLap`, `neighborhoodNormLapMatrix`,
  `ascNeighborhoodNormLapEigenvalue`, `maxNeighborhoodNormLapEigenvalue`,
  `exists_ascNeighborhoodNormLapEigenvalue_abs_one_sub_le`,
  `exists_ascNeighborhoodNormLapEigenvalue_abs_one_sub_le_inv_two_pow`,
  `one_sub_pow_normLapGapFromOne_le_maxNeighborhoodNormLapEigenvalue`,
  `one_sub_inv_two_pow_le_maxNeighborhoodNormLapEigenvalue`,
  `maxNeighborhoodNormLapEigenvalue_le_one`,
  `maxNeighborhoodNormLapEigenvalue_friendshipGraph_one`,
  `maxNeighborhoodNormLapEigenvalue_pathGraph_three`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Matrix
open scoped InnerProductSpace

namespace Papers.arxiv_2110_08751

open SimpleGraph

/-! ### 1. Exact `normLapGapFromOne` Evaluations for Petal and Book Graphs -/

section PetalBookGapEvaluations

/-- For `1 ≤ m`, the `m`-petal graph `SimpleGraph.friendshipGraph m` has normalized Laplacian
spectral gap from `1` equal to `1 / 2`. -/
theorem normLapGapFromOne_friendshipGraph {m : ℕ} (hm : 1 ≤ m) :
    normLapGapFromOne (friendshipGraph m) = 1 / 2 := by
  have : Nonempty (Fin 1 ⊕ Σ _ : Fin m, Fin 2) := ⟨.inl 0⟩
  obtain ⟨hall, k, hk⟩ := inf_abs_one_sub_ascNormLapEigenvalue_friendshipGraph hm
  refine le_antisymm ?_ ?_
  · exact (normLapGapFromOne_le_abs_one_sub (friendshipGraph m) k).trans_eq hk
  · rw [normLapGapFromOne_eq_inf']
    exact Finset.le_inf' _ _ fun i _ ↦ hall i

/-- For `1 ≤ m`, the `m`-book graph `bipartiteBookGraph m` has normalized Laplacian spectral gap
from `1` equal to `1 / 2`. -/
theorem normLapGapFromOne_bipartiteBookGraph {m : ℕ} (hm : 1 ≤ m) :
    normLapGapFromOne (bipartiteBookGraph m) = 1 / 2 := by
  obtain ⟨hall, k, hk⟩ := inf_abs_one_sub_ascNormLapEigenvalue_bipartiteBookGraph hm
  refine le_antisymm ?_ ?_
  · exact (normLapGapFromOne_le_abs_one_sub (bipartiteBookGraph m) k).trans_eq hk
  · rw [normLapGapFromOne_eq_inf']
    exact Finset.le_inf' _ _ fun i _ ↦ hall i

/-- Every finite petal graph has normalized Laplacian spectral gap from `1` equal to `1 / 2`. -/
theorem IsPetalGraph.normLapGapFromOne_eq_half {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : (IsPetalGraph G)) : (normLapGapFromOne G) = 1 / 2 := by
  obtain ⟨m, hm, ⟨e⟩⟩ := hG
  rw [(Iso.normLapGapFromOne_eq e), normLapGapFromOne_friendshipGraph hm]

/-- Every finite bipartite book graph has normalized Laplacian spectral gap from `1` equal to
`1 / 2`. -/
theorem IsBipartiteBookGraph.normLapGapFromOne_eq_half {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : (IsBipartiteBookGraph G)) : (normLapGapFromOne G) = 1 / 2 := by
  obtain ⟨m, hm, ⟨e⟩⟩ := hG
  rw [(Iso.normLapGapFromOne_eq e), normLapGapFromOne_bipartiteBookGraph hm]

private lemma iso_mem_range_ascNormLapEigenvalue_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (μ : ℝ) :
    μ ∈ Set.range G.ascNormLapEigenvalue ↔ μ ∈ Set.range H.ascNormLapEigenvalue := by
  let c := finCongr (Fintype.card_congr e.toEquiv).symm
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨c.symm i, ?_⟩
    rw [e.ascNormLapEigenvalue_eq, Function.comp_apply, Equiv.apply_symm_apply]
  · rintro ⟨j, rfl⟩
    refine ⟨c j, ?_⟩
    rw [e.ascNormLapEigenvalue_eq, Function.comp_apply]

/-- Every finite petal graph on at least `4` vertices (`m ≥ 2`) has both `1 / 2` and `3 / 2` as
normalized Laplacian eigenvalues. -/
theorem IsPetalGraph.mem_range_ascNormLapEigenvalue_half_and_three_halves {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : (IsPetalGraph G)) (hN : 4 ≤ Fintype.card V) :
    (1 / 2 : ℝ) ∈ Set.range G.ascNormLapEigenvalue ∧
      (3 / 2 : ℝ) ∈ Set.range G.ascNormLapEigenvalue := by
  obtain ⟨m, hm, ⟨e⟩⟩ := hG
  have hcard : Fintype.card V = 2 * m + 1 := by
    rw [Fintype.card_congr e.toEquiv, card_friendshipGraph_verts]
  have hm2 : 2 ≤ m := by omega
  rw [iso_mem_range_ascNormLapEigenvalue_iff e, iso_mem_range_ascNormLapEigenvalue_iff e,
    mem_range_ascNormLapEigenvalue_friendshipGraph_iff hm,
    mem_range_ascNormLapEigenvalue_friendshipGraph_iff hm]
  exact ⟨Or.inr (Or.inl ⟨hm2, rfl⟩), Or.inr (Or.inr rfl)⟩

/-- Every finite bipartite book graph has both `1 / 2` and `3 / 2` as normalized Laplacian
eigenvalues. -/
theorem IsBipartiteBookGraph.mem_range_ascNormLapEigenvalue_half_and_three_halves {V : Type*}
    [Fintype V] {G : SimpleGraph V} (hG : (IsBipartiteBookGraph G)) :
    (1 / 2 : ℝ) ∈ Set.range G.ascNormLapEigenvalue ∧
      (3 / 2 : ℝ) ∈ Set.range G.ascNormLapEigenvalue := by
  obtain ⟨m, hm, ⟨e⟩⟩ := hG
  rw [iso_mem_range_ascNormLapEigenvalue_iff e, iso_mem_range_ascNormLapEigenvalue_iff e,
    mem_range_ascNormLapEigenvalue_bipartiteBookGraph_iff hm,
    mem_range_ascNormLapEigenvalue_bipartiteBookGraph_iff hm]
  exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl))⟩

end PetalBookGapEvaluations

/-! ### 2. Normalized Laplacian Gap Intervals -/

section GapIntervals

/-- An open interval `(a, b)` is a normalized Laplacian gap interval for a graph property `P` if
`a < b` and for every threshold `N₀ : ℕ` there exists an order `N ≥ N₀` and a graph
`G : SimpleGraph (Fin N)` satisfying `P G` whose normalized Laplacian spectrum avoids
`Set.Ioo a b`. -/
def IsNormLapGapInterval (P : ∀ {W : Type} [Fintype W], SimpleGraph W → Prop) (a b : ℝ) : Prop :=
  a < b ∧ ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧ ∃ G : SimpleGraph (Fin N),
    P G ∧ ∀ i : Fin (Fintype.card (Fin N)), G.ascNormLapEigenvalue i ∉ Set.Ioo a b

/-- Definitional unfolding of `IsNormLapGapInterval`. -/
theorem isNormLapGapInterval_def (P : ∀ {W : Type} [Fintype W], SimpleGraph W → Prop) (a b : ℝ) :
    IsNormLapGapInterval P a b =
      (a < b ∧ ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧ ∃ G : SimpleGraph (Fin N),
        P G ∧ ∀ i : Fin (Fintype.card (Fin N)), G.ascNormLapEigenvalue i ∉ Set.Ioo a b) := rfl

@[simp, grind =]
theorem isNormLapGapInterval_iff {P : ∀ {W : Type} [Fintype W], SimpleGraph W → Prop} {a b : ℝ} :
    IsNormLapGapInterval P a b ↔
      a < b ∧ ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧ ∃ G : SimpleGraph (Fin N),
        P G ∧ ∀ i : Fin (Fintype.card (Fin N)), G.ascNormLapEigenvalue i ∉ Set.Ioo a b := Iff.rfl

/-- The open interval `(1 / 2, 3 / 2)` is a normalized Laplacian gap interval for the class of
connected simple graphs, witnessed by petal graphs of arbitrarily large odd order. -/
theorem isNormLapGapInterval_connected_half_three_halves :
    IsNormLapGapInterval (fun G ↦ G.Connected) (1 / 2) (3 / 2) := by
  refine ⟨by norm_num, fun N₀ ↦ ?_⟩
  let m : ℕ := N₀ + 1
  have hm : 1 ≤ m := by omega
  let N : ℕ := 2 * m + 1
  have hcard : Fintype.card (Fin 1 ⊕ Σ _ : Fin m, Fin 2) = N := card_friendshipGraph_verts m
  let e₀ : (Fin 1 ⊕ Σ _ : Fin m, Fin 2) ≃ Fin N := Fintype.equivFinOfCardEq hcard
  let G : SimpleGraph (Fin N) := (friendshipGraph m).map e₀.toEmbedding
  let iso : friendshipGraph m ≃g G := Iso.map e₀ (friendshipGraph m)
  refine ⟨N, by omega, G, iso.connected_iff.mp (connected_friendshipGraph m), fun i hmem ↦ ?_⟩
  have hgap : (normLapGapFromOne G) = 1 / 2 := by
    rw [← (Iso.normLapGapFromOne_eq iso), normLapGapFromOne_friendshipGraph hm]
  have hle : (1 / 2 : ℝ) ≤ |1 - G.ascNormLapEigenvalue i| :=
    hgap ▸ (normLapGapFromOne_le_abs_one_sub G) i
  have hlt : |1 - G.ascNormLapEigenvalue i| < 1 / 2 :=
    abs_lt.mpr ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
  linarith

end GapIntervals

/-! ### 3. Neighborhood Graph Laplacians `Δ^[ℓ] = I - (I - Δ)^ℓ` and Sharp Eigenvalue Bounds -/

section NeighborhoodLaplacian

variable {V : Type*} [Fintype V]

/-- The `l`-th neighborhood random-walk normalized Laplace operator
`Δ_G^[l] = I - (I - Δ_G)^l : (V → ℝ) →ₗ[ℝ] (V → ℝ)`. -/
noncomputable def neighborhoodRwNormLap (G : SimpleGraph V) (l : ℕ) : (V → ℝ) →ₗ[ℝ] (V → ℝ) :=
  LinearMap.id - (LinearMap.id - G.rwNormLap) ^ l

/-- Definitional unfolding of `neighborhoodRwNormLap`. -/
theorem neighborhoodRwNormLap_def (G : SimpleGraph V) (l : ℕ) :
    (neighborhoodRwNormLap G) l = LinearMap.id - (LinearMap.id - G.rwNormLap) ^ l := rfl

@[simp]
theorem neighborhoodRwNormLap_zero (G : SimpleGraph V) : (neighborhoodRwNormLap G) 0 = 0 := by
  rw [neighborhoodRwNormLap_def, pow_zero]
  ext f v
  simp

@[simp]
theorem neighborhoodRwNormLap_one (G : SimpleGraph V) :
    (neighborhoodRwNormLap G) 1 = G.rwNormLap := by
  rw [neighborhoodRwNormLap_def, pow_one, sub_sub_cancel]

/-- The `l`-th symmetric neighborhood normalized Laplacian matrix
`ℒ_G^[l] = 1 - (1 - ℒ_G)^l : Matrix V V ℝ`. -/
noncomputable def neighborhoodNormLapMatrix [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (l : ℕ) : Matrix V V ℝ :=
  1 - (1 - G.normLapMatrix) ^ l

/-- Definitional unfolding of `neighborhoodNormLapMatrix`. -/
theorem neighborhoodNormLapMatrix_def [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (l : ℕ) :
    (neighborhoodNormLapMatrix G) l = 1 - (1 - G.normLapMatrix) ^ l := rfl

@[simp]
theorem neighborhoodNormLapMatrix_zero [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (neighborhoodNormLapMatrix G) 0 = 0 := by
  rw [neighborhoodNormLapMatrix_def, pow_zero, sub_self]

@[simp]
theorem neighborhoodNormLapMatrix_one [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (neighborhoodNormLapMatrix G) 1 = G.normLapMatrix := by
  rw [neighborhoodNormLapMatrix_def, pow_one, sub_sub_cancel]

private lemma isSymm_pow [DecidableEq V] {A : Matrix V V ℝ} (hA : A.IsSymm) (l : ℕ) :
    (A ^ l).IsSymm := by
  induction l with
  | zero => rw [pow_zero]; exact Matrix.isSymm_one
  | succ k ih =>
    change (A ^ (k + 1))ᵀ = A ^ (k + 1)
    conv_lhs => rw [pow_succ]
    rw [Matrix.transpose_mul, hA.eq, ih.eq, ← pow_succ']

/-- For every `l : ℕ`, `neighborhoodNormLapMatrix G l` is symmetric. -/
theorem isSymm_neighborhoodNormLapMatrix [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (l : ℕ) : ((neighborhoodNormLapMatrix G) l).IsSymm := by
  have h1 : (1 - G.normLapMatrix).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_one, G.isSymm_normLapMatrix.eq]
  rw [neighborhoodNormLapMatrix_def, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_one,
    (isSymm_pow h1 l).eq]

/-- For every `l : ℕ`, `neighborhoodNormLapMatrix G l` is Hermitian. -/
theorem isHermitian_neighborhoodNormLapMatrix [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (l : ℕ) : ((neighborhoodNormLapMatrix G) l).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    (isSymm_neighborhoodNormLapMatrix G) l]

private lemma sqrtDegMatrix_mulVec_one_sub_rwNormLap_pow [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (l : ℕ) (f : V → ℝ) :
    G.sqrtDegMatrix *ᵥ (((LinearMap.id - G.rwNormLap : (V → ℝ) →ₗ[ℝ] (V → ℝ)) ^ l) f) =
      ((1 - G.normLapMatrix) ^ l) *ᵥ (G.sqrtDegMatrix *ᵥ f) := by
  induction l with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.one_mulVec]
    rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.id_apply,
      Matrix.mulVec_sub, G.sqrtDegMatrix_mulVec_rwNormLap, ih, pow_succ',
      ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]

/-- Unconditional intertwining identity `D^{1/2} (Δ_G^[l] f) = ℒ_G^[l] (D^{1/2} f)` for every
`l : ℕ` and `f : V → ℝ`. -/
theorem sqrtDegMatrix_mulVec_neighborhoodRwNormLap [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (l : ℕ) (f : V → ℝ) :
    G.sqrtDegMatrix *ᵥ ((neighborhoodRwNormLap G) l f) =
      (neighborhoodNormLapMatrix G) l *ᵥ (G.sqrtDegMatrix *ᵥ f) := by
  rw [neighborhoodRwNormLap_def, neighborhoodNormLapMatrix_def, LinearMap.sub_apply,
    LinearMap.id_apply, Matrix.mulVec_sub, (sqrtDegMatrix_mulVec_one_sub_rwNormLap_pow G) l f,
    Matrix.sub_mulVec, Matrix.one_mulVec]

/-- Ascending eigenvalues `λ_0^[l] ≤ … ≤ λ_{|V|-1}^[l]` of the `l`-th neighborhood normalized
Laplacian `neighborhoodNormLapMatrix G l`, indexed by `Fin (Fintype.card V)`. -/
noncomputable def ascNeighborhoodNormLapEigenvalue (G : SimpleGraph V) (l : ℕ) :
    Fin (Fintype.card V) → ℝ :=
  let _ := Classical.decEq V
  let _ := Classical.decRel G.Adj
  fun i ↦ ((isHermitian_neighborhoodNormLapMatrix G) l).eigenvalues₀ i.rev

/-- Definitional unfolding of `ascNeighborhoodNormLapEigenvalue`. -/
theorem ascNeighborhoodNormLapEigenvalue_def [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (l : ℕ) :
    (ascNeighborhoodNormLapEigenvalue G) l =
      fun i ↦ ((isHermitian_neighborhoodNormLapMatrix G) l).eigenvalues₀ i.rev := by
  unfold ascNeighborhoodNormLapEigenvalue
  congr!

@[simp, grind =]
theorem ascNeighborhoodNormLapEigenvalue_apply [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (l : ℕ) (i : Fin (Fintype.card V)) :
    (ascNeighborhoodNormLapEigenvalue G) l i =
      ((isHermitian_neighborhoodNormLapMatrix G) l).eigenvalues₀ i.rev :=
  congr_fun ((ascNeighborhoodNormLapEigenvalue_def G) l) i

/-- Monotonicity of `ascNeighborhoodNormLapEigenvalue G l`. -/
theorem ascNeighborhoodNormLapEigenvalue_mono (G : SimpleGraph V) (l : ℕ) :
    Monotone ((ascNeighborhoodNormLapEigenvalue G) l) := by
  classical
  intro i j hij
  rw [ascNeighborhoodNormLapEigenvalue_apply, ascNeighborhoodNormLapEigenvalue_apply]
  exact ((isHermitian_neighborhoodNormLapMatrix G) l).eigenvalues₀_antitone (Fin.rev_le_rev.mpr hij)

/-- Largest eigenvalue `λ_{|V|-1}^[l]` of `neighborhoodNormLapMatrix G l` (evaluating to `0` when
`V` is empty). -/
noncomputable def maxNeighborhoodNormLapEigenvalue (G : SimpleGraph V) (l : ℕ) : ℝ :=
  if h : 0 < Fintype.card V then
    (ascNeighborhoodNormLapEigenvalue G) l ⟨Fintype.card V - 1, Nat.sub_lt h Nat.one_pos⟩
  else 0

/-- Definitional unfolding of `maxNeighborhoodNormLapEigenvalue`. -/
theorem maxNeighborhoodNormLapEigenvalue_def (G : SimpleGraph V) (l : ℕ) :
    (maxNeighborhoodNormLapEigenvalue G) l =
      if h : 0 < Fintype.card V then
        (ascNeighborhoodNormLapEigenvalue G) l ⟨Fintype.card V - 1, Nat.sub_lt h Nat.one_pos⟩
      else 0 := rfl

@[simp, grind =]
theorem maxNeighborhoodNormLapEigenvalue_eq [Nonempty V] (G : SimpleGraph V) (l : ℕ) :
    (maxNeighborhoodNormLapEigenvalue G) l =
      (ascNeighborhoodNormLapEigenvalue G) l
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  simp [maxNeighborhoodNormLapEigenvalue_def, Fintype.card_pos]

@[simp]
theorem maxNeighborhoodNormLapEigenvalue_isEmpty [IsEmpty V] (G : SimpleGraph V) (l : ℕ) :
    (maxNeighborhoodNormLapEigenvalue G) l = 0 := by
  simp [maxNeighborhoodNormLapEigenvalue_def]

/-- Every ascending eigenvalue of `G.neighborhoodNormLapMatrix l` is at most
`G.maxNeighborhoodNormLapEigenvalue l`. -/
theorem le_maxNeighborhoodNormLapEigenvalue (G : SimpleGraph V) (l : ℕ)
    (i : Fin (Fintype.card V)) :
    (ascNeighborhoodNormLapEigenvalue G) l i ≤ (maxNeighborhoodNormLapEigenvalue G) l := by
  have : Nonempty V := Fintype.card_pos_iff.mp i.pos
  rw [(maxNeighborhoodNormLapEigenvalue_eq G) l]
  exact (ascNeighborhoodNormLapEigenvalue_mono G) l (by change i.val ≤ Fintype.card V - 1; omega)

private lemma mulVec_one_sub_pow_of_eigenvector [DecidableEq V] {A : Matrix V V ℝ} {y : V → ℝ}
    {μ : ℝ} (hy : A *ᵥ y = μ • y) (l : ℕ) :
    ((1 - A) ^ l) *ᵥ y = ((1 - μ) ^ l) • y := by
  induction l with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, Matrix.sub_mulVec,
      Matrix.one_mulVec, hy]
    ext v
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, pow_succ]
    ring

private lemma mem_range_ascNeighborhoodNormLapEigenvalue_iff_exists_mulVec [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (l : ℕ) (μ : ℝ) :
    μ ∈ Set.range ((ascNeighborhoodNormLapEigenvalue G) l) ↔
      ∃ y : V → ℝ, y ≠ 0 ∧ (neighborhoodNormLapMatrix G) l *ᵥ y = μ • y := by
  let hH := (isHermitian_neighborhoodNormLapMatrix G) l
  let b := hH.eigenvectorBasis
  let e : Fin (Fintype.card V) ≃ V :=
    Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)))
  have hrange : Set.range ((ascNeighborhoodNormLapEigenvalue G) l) = Set.range hH.eigenvalues := by
    ext ν
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨e i, by simpa [e, Matrix.IsHermitian.eigenvalues] using hi⟩,
      fun ⟨v, hv⟩ ↦ ⟨e.symm v, by simpa [e, Matrix.IsHermitian.eigenvalues] using hv⟩⟩
  rw [hrange]
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨⇑(b v), fun h0 ↦ ?_, hH.mulVec_eigenvectorBasis v⟩
    have hnorm := b.orthonormal.1 v
    have hz : b v = 0 := by ext w; exact congr_fun h0 w
    simp [hz] at hnorm
  · rintro ⟨y, hy0, hy⟩
    let x : EuclideanSpace ℝ V := WithLp.toLp 2 y
    have hx0 : x ≠ 0 := fun h ↦ hy0 (by ext w; exact congr_fun (congrArg WithLp.ofLp h) w)
    have hrepr0 : b.repr x ≠ 0 := by simpa using hx0
    obtain ⟨v, hv⟩ : ∃ v : V, b.repr x v ≠ 0 := by
      by_contra! hall
      exact hrepr0 (by ext w; exact hall w)
    refine ⟨v, ?_⟩
    have h1 : inner ℝ (b v) (WithLp.toLp 2 ((neighborhoodNormLapMatrix G) l *ᵥ y)) =
        hH.eigenvalues v * b.repr x v := by
      rw [b.repr_apply_apply]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, x]
      rw [dotProduct_comm, ← ((isSymm_neighborhoodNormLapMatrix G) l).dotProduct_mulVec_comm,
        hH.mulVec_eigenvectorBasis v, dotProduct_smul, smul_eq_mul, dotProduct_comm]
    have h2 : inner ℝ (b v) (WithLp.toLp 2 ((neighborhoodNormLapMatrix G) l *ᵥ y)) =
        μ * b.repr x v := by
      have hsmul : WithLp.toLp 2 ((neighborhoodNormLapMatrix G) l *ᵥ y) = μ • x := by
        ext w; simp [x, hy]
      rw [hsmul, inner_smul_right, b.repr_apply_apply]
    exact mul_right_cancel₀ hv (h1.symm.trans h2)

/-- Exact spectral mapping for the neighborhood normalized Laplacian: the eigenvalues of
`G.neighborhoodNormLapMatrix l` are precisely `1 - (1 - λ_i)^l` as `λ_i` ranges over
`G.ascNormLapEigenvalue`. -/
theorem mem_range_ascNeighborhoodNormLapEigenvalue_iff (G : SimpleGraph V) (l : ℕ) (μ : ℝ) :
    μ ∈ Set.range ((ascNeighborhoodNormLapEigenvalue G) l) ↔
      ∃ i : Fin (Fintype.card V), μ = 1 - (1 - G.ascNormLapEigenvalue i) ^ l := by
  let _ := Classical.decEq V
  let _ := Classical.decRel G.Adj
  rw [(mem_range_ascNeighborhoodNormLapEigenvalue_iff_exists_mulVec G) l μ]
  let hL := G.isHermitian_normLapMatrix
  let e : Fin (Fintype.card V) ≃ V :=
    Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)))
  let B : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V) :=
    hL.eigenvectorBasis.reindex e.symm
  have hBeig_L : ∀ i, G.normLapMatrix *ᵥ ⇑(B i) = G.ascNormLapEigenvalue i • ⇑(B i) := fun i ↦ by
    have h := hL.mulVec_eigenvectorBasis (e i)
    simpa [B, e, Matrix.IsHermitian.eigenvalues] using h
  have hBeig_nl : ∀ i, (neighborhoodNormLapMatrix G) l *ᵥ ⇑(B i) =
      (1 - (1 - G.ascNormLapEigenvalue i) ^ l) • ⇑(B i) := fun i ↦ by
    rw [neighborhoodNormLapMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec,
      mulVec_one_sub_pow_of_eigenvector (hBeig_L i) l, sub_smul, one_smul]
  constructor
  · rintro ⟨y, hy0, hy⟩
    let x : EuclideanSpace ℝ V := WithLp.toLp 2 y
    have hx0 : x ≠ 0 := fun h ↦ hy0 (by ext w; exact congr_fun (congrArg WithLp.ofLp h) w)
    have hrepr0 : B.repr x ≠ 0 := by simpa using hx0
    obtain ⟨i, hi⟩ : ∃ i, B.repr x i ≠ 0 := by
      by_contra! hall
      exact hrepr0 (by ext j; exact hall j)
    refine ⟨i, ?_⟩
    have h1 : inner ℝ (B i) (WithLp.toLp 2 ((neighborhoodNormLapMatrix G) l *ᵥ y)) =
        (1 - (1 - G.ascNormLapEigenvalue i) ^ l) * B.repr x i := by
      rw [B.repr_apply_apply]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, x]
      rw [dotProduct_comm, ← ((isSymm_neighborhoodNormLapMatrix G) l).dotProduct_mulVec_comm,
        hBeig_nl i, dotProduct_smul, smul_eq_mul, dotProduct_comm]
    have h2 : inner ℝ (B i) (WithLp.toLp 2 ((neighborhoodNormLapMatrix G) l *ᵥ y)) =
        μ * B.repr x i := by
      have hsmul : WithLp.toLp 2 ((neighborhoodNormLapMatrix G) l *ᵥ y) = μ • x := by
        ext w; simp [x, hy]
      rw [hsmul, inner_smul_right, B.repr_apply_apply]
    exact (mul_right_cancel₀ hi (h1.symm.trans h2)).symm
  · rintro ⟨i, rfl⟩
    refine ⟨⇑(B i), fun h0 ↦ ?_, hBeig_nl i⟩
    have hnorm := B.orthonormal.1 i
    have hz : B i = 0 := by ext w; exact congr_fun h0 w
    simp [hz] at hnorm

/-- When every vertex of `G` has positive degree, the eigenvalues of `G.neighborhoodRwNormLap l`
coincide with `Set.range (G.ascNeighborhoodNormLapEigenvalue l)`. -/
theorem mem_range_ascNeighborhoodNormLapEigenvalue_iff_exists_rw {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v) (l : ℕ) (μ : ℝ) :
    μ ∈ Set.range ((ascNeighborhoodNormLapEigenvalue G) l) ↔
      ∃ u : V → ℝ, u ≠ 0 ∧ (neighborhoodRwNormLap G) l u = μ • u := by
  let _ := Classical.decEq V
  rw [(mem_range_ascNeighborhoodNormLapEigenvalue_iff_exists_mulVec G) l μ]
  constructor
  · rintro ⟨y, hy0, hy⟩
    let u : V → ℝ := G.invSqrtDegMatrix *ᵥ y
    have hsu : G.sqrtDegMatrix *ᵥ u = y := by
      ext v
      have hne : Real.sqrt (G.degree v) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg v))).ne'
      simp [u, mul_inv_cancel_left₀ hne]
    refine ⟨u, fun h0 ↦ hy0 (by rw [← hsu, h0, Matrix.mulVec_zero]), ?_⟩
    have hmul : G.sqrtDegMatrix *ᵥ ((neighborhoodRwNormLap G) l u) =
        G.sqrtDegMatrix *ᵥ (μ • u) := by
      rw [(sqrtDegMatrix_mulVec_neighborhoodRwNormLap G) l u, Matrix.mulVec_smul, hsu, hy]
    ext v
    have hne : Real.sqrt (G.degree v) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg v))).ne'
    have hv := congr_fun hmul v
    rw [sqrtDegMatrix_mulVec_apply, sqrtDegMatrix_mulVec_apply] at hv
    exact mul_left_cancel₀ hne hv
  · rintro ⟨u, hu0, hu⟩
    refine ⟨G.sqrtDegMatrix *ᵥ u, fun h0 ↦ hu0 ?_, ?_⟩
    · ext v
      have hne : Real.sqrt (G.degree v) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg v))).ne'
      have hv := congr_fun h0 v
      rw [sqrtDegMatrix_mulVec_apply, Pi.zero_apply] at hv
      exact (mul_eq_zero.mp hv).resolve_left hne
    · rw [← (sqrtDegMatrix_mulVec_neighborhoodRwNormLap G) l u, hu, Matrix.mulVec_smul]

/-- On any nonempty finite graph `G`, there exists an eigenvalue `λ_i^[l]` of the `l`-th
neighborhood normalized Laplacian satisfying `|1 - λ_i^[l]| ≤ G.normLapGapFromOne ^ l`. -/
theorem exists_ascNeighborhoodNormLapEigenvalue_abs_one_sub_le [Nonempty V] (G : SimpleGraph V)
    (l : ℕ) :
    ∃ i : Fin (Fintype.card V),
      |1 - (ascNeighborhoodNormLapEigenvalue G) l i| ≤ (normLapGapFromOne G) ^ l := by
  obtain ⟨j, hj⟩ := (exists_ascNormLapEigenvalue_abs_one_sub_eq G)
  obtain ⟨i, hi⟩ := ((mem_range_ascNeighborhoodNormLapEigenvalue_iff G) l
    (1 - (1 - G.ascNormLapEigenvalue j) ^ l)).mpr ⟨j, rfl⟩
  refine ⟨i, ?_⟩
  rw [hi, sub_sub_cancel, abs_pow, hj]

/-- If `G.normLapGapFromOne ≤ 1 / 2` on a nonempty finite graph `G`, then some eigenvalue of the
`l`-th neighborhood normalized Laplacian satisfies `|1 - λ_i^[l]| ≤ 1 / 2 ^ l`. -/
theorem exists_ascNeighborhoodNormLapEigenvalue_abs_one_sub_le_inv_two_pow [Nonempty V]
    {G : SimpleGraph V} (hgap : (normLapGapFromOne G) ≤ 1 / 2) (l : ℕ) :
    ∃ i : Fin (Fintype.card V),
      |1 - (ascNeighborhoodNormLapEigenvalue G) l i| ≤ 1 / (2 : ℝ) ^ l := by
  obtain ⟨i, hi⟩ := (exists_ascNeighborhoodNormLapEigenvalue_abs_one_sub_le G) l
  refine ⟨i, hi.trans ?_⟩
  rw [← _root_.one_div_pow]
  exact pow_le_pow_left₀ (normLapGapFromOne_nonneg G) hgap l

/-- For even `l` on a nonempty finite graph `G`, the largest eigenvalue of
`G.neighborhoodNormLapMatrix l` equals `1 - G.normLapGapFromOne ^ l`. -/
theorem maxNeighborhoodNormLapEigenvalue_eq_one_sub_pow_normLapGapFromOne [Nonempty V]
    (G : SimpleGraph V) {l : ℕ} (heven : Even l) :
    (maxNeighborhoodNormLapEigenvalue G) l = 1 - (normLapGapFromOne G) ^ l := by
  refine le_antisymm ?_ ?_
  · rw [(maxNeighborhoodNormLapEigenvalue_eq G) l]
    obtain ⟨j, hj⟩ := ((mem_range_ascNeighborhoodNormLapEigenvalue_iff G) l _).mp
      ⟨⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩, rfl⟩
    rw [hj]
    have hpow_eq : (1 - G.ascNormLapEigenvalue j) ^ l = |1 - G.ascNormLapEigenvalue j| ^ l := by
      rw [pow_abs, abs_of_nonneg (heven.pow_nonneg _)]
    rw [hpow_eq]
    have hle : (normLapGapFromOne G) ^ l ≤ |1 - G.ascNormLapEigenvalue j| ^ l :=
      pow_le_pow_left₀ (normLapGapFromOne_nonneg G) ((normLapGapFromOne_le_abs_one_sub G) j) l
    linarith
  · obtain ⟨j, hj⟩ := (exists_ascNormLapEigenvalue_abs_one_sub_eq G)
    obtain ⟨i, hi⟩ := ((mem_range_ascNeighborhoodNormLapEigenvalue_iff G) l
      (1 - (1 - G.ascNormLapEigenvalue j) ^ l)).mpr ⟨j, rfl⟩
    have hpow_eq : (normLapGapFromOne G) ^ l = (1 - G.ascNormLapEigenvalue j) ^ l := by
      rw [← hj, pow_abs, abs_of_nonneg (heven.pow_nonneg _)]
    calc 1 - (normLapGapFromOne G) ^ l
        = (ascNeighborhoodNormLapEigenvalue G) l i := by rw [hi, hpow_eq]
      _ ≤ (maxNeighborhoodNormLapEigenvalue G) l := (le_maxNeighborhoodNormLapEigenvalue G) l i

/-- For even `l` on a nonempty finite graph `G`,
`1 - G.normLapGapFromOne ^ l ≤ G.maxNeighborhoodNormLapEigenvalue l`. -/
theorem one_sub_pow_normLapGapFromOne_le_maxNeighborhoodNormLapEigenvalue [Nonempty V]
    (G : SimpleGraph V) {l : ℕ} (heven : Even l) :
    1 - (normLapGapFromOne G) ^ l ≤ (maxNeighborhoodNormLapEigenvalue G) l :=
  ((maxNeighborhoodNormLapEigenvalue_eq_one_sub_pow_normLapGapFromOne G) heven).ge

/-- For even `l`, `G.maxNeighborhoodNormLapEigenvalue l ≤ 1`. -/
theorem maxNeighborhoodNormLapEigenvalue_le_one (G : SimpleGraph V) {l : ℕ} (heven : Even l) :
    (maxNeighborhoodNormLapEigenvalue G) l ≤ 1 := by
  rcases isEmpty_or_nonempty V with _ | _
  · simp
  · rw [(maxNeighborhoodNormLapEigenvalue_eq_one_sub_pow_normLapGapFromOne G) heven]
    have hnn : 0 ≤ (normLapGapFromOne G) ^ l := heven.pow_nonneg _
    linarith

/-- If `G.normLapGapFromOne ≤ 1 / 2` on a nonempty finite graph `G` and `Even l`, then
`1 - 1 / 2 ^ l ≤ G.maxNeighborhoodNormLapEigenvalue l ≤ 1`. -/
theorem one_sub_inv_two_pow_le_maxNeighborhoodNormLapEigenvalue [Nonempty V] {G : SimpleGraph V}
    (hgap : (normLapGapFromOne G) ≤ 1 / 2) {l : ℕ} (heven : Even l) :
    1 - 1 / (2 : ℝ) ^ l ≤ (maxNeighborhoodNormLapEigenvalue G) l := by
  rw [(maxNeighborhoodNormLapEigenvalue_eq_one_sub_pow_normLapGapFromOne G) heven,
    ← _root_.one_div_pow]
  have hpow : (normLapGapFromOne G) ^ l ≤ (1 / 2 : ℝ) ^ l :=
    pow_le_pow_left₀ (normLapGapFromOne_nonneg G) hgap l
  linarith

/-- Lower-bound sharpness for even-order neighborhood Laplacians on any petal or bipartite book
graph: for even `l`, `G.maxNeighborhoodNormLapEigenvalue l = 1 - 1 / 2 ^ l`. -/
theorem maxNeighborhoodNormLapEigenvalue_eq_of_isPetalGraph_or_isBipartiteBookGraph
    {G : SimpleGraph V} (hG : (IsPetalGraph G) ∨ (IsBipartiteBookGraph G)) {l : ℕ}
    (heven : Even l) :
    (maxNeighborhoodNormLapEigenvalue G) l = 1 - 1 / (2 : ℝ) ^ l := by
  have hcard_pos : 0 < Fintype.card V := by
    rcases hG with hp | hb
    · have := (IsPetalGraph.three_le_card hp); omega
    · have := (IsBipartiteBookGraph.four_le_card hb); omega
  have : Nonempty V := Fintype.card_pos_iff.mp hcard_pos
  have hgap : (normLapGapFromOne G) = 1 / 2 :=
    hG.elim IsPetalGraph.normLapGapFromOne_eq_half IsBipartiteBookGraph.normLapGapFromOne_eq_half
  rw [(maxNeighborhoodNormLapEigenvalue_eq_one_sub_pow_normLapGapFromOne G) heven, hgap,
    _root_.one_div_pow]

/-- Lower-bound sharpness witness on the `1`-petal graph `friendshipGraph 1` (`K₃`): for even `l`,
`maxNeighborhoodNormLapEigenvalue (friendshipGraph 1) l = 1 - 1 / 2 ^ l`. -/
theorem maxNeighborhoodNormLapEigenvalue_friendshipGraph_one {l : ℕ} (heven : Even l) :
    maxNeighborhoodNormLapEigenvalue (friendshipGraph 1) l = 1 - 1 / (2 : ℝ) ^ l :=
  maxNeighborhoodNormLapEigenvalue_eq_of_isPetalGraph_or_isBipartiteBookGraph
    (Or.inl (isPetalGraph_friendshipGraph le_rfl)) heven

/-- Upper-bound sharpness witness on `pathGraph 3` (`P₃`): for `1 ≤ l` and `Even l`,
`maxNeighborhoodNormLapEigenvalue (pathGraph 3) l = 1`. -/
theorem maxNeighborhoodNormLapEigenvalue_pathGraph_three {l : ℕ} (hl : 1 ≤ l) (heven : Even l) :
    maxNeighborhoodNormLapEigenvalue (pathGraph 3) l = 1 := by
  have hgap0 : normLapGapFromOne (pathGraph 3) = 0 := by
    refine le_antisymm ?_ (normLapGapFromOne_nonneg (pathGraph 3))
    calc normLapGapFromOne (pathGraph 3)
        ≤ |1 - (pathGraph 3).ascNormLapEigenvalue 1| :=
          normLapGapFromOne_le_abs_one_sub (pathGraph 3) 1
      _ = 0 := by rw [ascNormLapEigenvalue_pathGraph_three_one, sub_self, abs_zero]
  rw [maxNeighborhoodNormLapEigenvalue_eq_one_sub_pow_normLapGapFromOne (pathGraph 3) heven, hgap0,
    zero_pow (by omega : l ≠ 0), sub_zero]

end NeighborhoodLaplacian

end Papers.arxiv_2110_08751
