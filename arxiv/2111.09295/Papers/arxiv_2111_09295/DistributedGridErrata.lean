module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas Lenseth, Boris Goldfarb, "Merging
   discrete Morse vector fields: a case of stubborn geometric parallelization", arXiv:2111.09295
   (v1), https://arxiv.org/abs/2111.09295, DOI: https://doi.org/10.3390/a14120360. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09295.DistributedGridLoop3Witness

import Mathlib.Tactic

/-!
# Counterexamples to the Raw Algorithm 2 Loop 3 and Loop 4 Pseudocode (`SecRef{PA}`)

This module proves counterexamples demonstrating the necessity of the two repairs to Algorithm 2
(*Distributed `ProcessLowerStars` on a 2D Digital Image*, lines 878 and 883 of
`stubbornly.tex`) in Douglas Lenseth and Boris Goldfarb,
*"Merging discrete Morse vector fields: a case of stubborn geometric parallelization"*,
`arXiv:2111.09295v2`.

## Main declarations

- **Loop 3 erratum witness (`stubbornly.tex`, line 878)**:
  `not_distributedProcessLowerStars_raw_loop3`, proving on a `2 × 2` grid that the unedited
  Loop 3 subtraction `V_{i,j}^\cap[1,0] \ V_{i,j}^\cap[1,1]` omits the valid `1`-to-`2` cell pair
  `l3pw = ([1,2] × {4} ≤ [1,2] × [3,4])` from both `alg2Loop3Raw G g 1 0` and
  `alg2Loop4WithRawLoop3 G g 1`.
- **Loop 4 erratum witness (`stubbornly.tex`, line 883)**:
  `not_distributedProcessLowerStars_raw_loop4`, proving on a `1 × 3` grid that indexing `V'_{m,j}`
  instead of accumulated `V'_j` drops the bottom-row pair `({1} × {0} ≤ [0,1] × {0})`.

## Source correspondence

- Algorithm 2, Loop 3 (`stubbornly.tex`, line 878): `not_distributedProcessLowerStars_raw_loop3`.
- Algorithm 2, Loop 4 (`stubbornly.tex`, line 883): `not_distributedProcessLowerStars_raw_loop4`.

## Formalization Notes

- **Algorithm 2, Loop 3 (`stubbornly.tex`, line 878)**: unedited pseudocode subtracts
  `V_{i,j}^\cap[1,0] \ V_{i,j}^\cap[1,1]` rather than `V_{i,j}^\cap[0,1] \ V_{i,j}^\cap[1,1]`;
  disproved by `not_distributedProcessLowerStars_raw_loop3` and repaired in `alg2Loop3` /
  `alg2Loop3_eq`.
- **Algorithm 2, Loop 4 (`stubbornly.tex`, line 883)**: unedited pseudocode writes
  `V'_{j+1} = (V'_{m,j} ∪ V'_{m,j+1}) \ ...` rather than accumulating `V'_j`; disproved by
  `not_distributedProcessLowerStars_raw_loop4` and repaired in `alg2Loop4` /
  `distributedProcessLowerStars_eq`.
-/

public section

namespace Papers.arxiv_2111_09295

section Loop3Erratum

/-- **Loop 3 Erratum Counterexample (`stubbornly.tex`, line 878)**: on a `2 × 2` grid `G` with
breakpoints `[0, 3, 6] × [0, 3, 6]` and injective grayscale function `loop3CounterG`, the unedited
Loop 3 update fails both on the Loop 3 subproblem (`alg2Loop3Raw G g 1 0`) and on the full
Algorithm 2 output (`alg2Loop4WithRawLoop3 G g 1`): specifically, the `1`-to-`2` cell pair
`([1, 2] × {4} ≤ [1, 2] × [3, 4])` belongs to `processLowerStars (gridComplex G) g` and to the
exact Loop 3 output `processLowerStars (vertEnlargedStripInterPrefix G 1 0) g`, yet is omitted from
both `alg2Loop3Raw G g 1 0` and `alg2Loop4WithRawLoop3 G g 1`. -/
theorem not_distributedProcessLowerStars_raw_loop3 :
    ∃ (G : GridSubdivision) (g : (ℕ ⊕ ℕ → Bool) → ℝ),
      G.m = 2 ∧ G.ℓ = 2 ∧ Set.InjOn g (gridComplex G).vertexSet ∧
      alg2Loop3Raw G g 1 0 ≠ processLowerStars (vertEnlargedStripInterPrefix G 1 0) g ∧
      alg2Loop4WithRawLoop3 G g 1 ≠ processLowerStars (gridComplex G) g := by
  let G : GridSubdivision := ⟨2, 2, (3 * ·), (3 * ·), by omega, by omega,
    fun _ _ ↦ by omega, fun _ _ ↦ by omega⟩
  have hGm : G.m = 2 := rfl
  have hGℓ : G.ℓ = 2 := rfl
  have hK_eq : gridComplex G = rectComplex 0 6 0 6 := by rw [gridComplex_def]; rfl
  have hgK : Set.InjOn loop3CounterG (gridComplex G).vertexSet := hK_eq ▸ loop3CounterG_injOn
  have h10_eq : rectNbhd (gridComplex G) (stripInterPrefix G 0 0) 1 0 ⊓
      rectNbhd (gridComplex G) (enlargedPatch G 1 0 ⊓ enlargedPatch G 1 1) 1 0 =
      rectComplex 1 5 2 4 := by
    rw [stripInterPrefix_eq G (by omega) (by omega),
      enlargedPatch_vert_inter_eq G (by omega) (by omega), gridComplex_def,
      patchHiX_of_lt G (i := 0) (by omega), patchLoX_of_pos G (i := 1) (by omega) (by omega),
      show (1 : ℕ) = G.m - 1 from rfl, patchHiX_last (G := G)]
    change rectNbhd (rectComplex 0 6 0 6) (rectComplex 0 4 2 4) 1 0 ⊓
        rectNbhd (rectComplex 0 6 0 6) (rectComplex 2 6 2 4) 1 0 = rectComplex 1 5 2 4
    rw [rectNbhd_rectComplex (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      rectNbhd_rectComplex (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      rectComplex_inf]
    rfl
  have h11_eq : rectNbhd (gridComplex G) (vertEnlargedStripInterPrefix G 0 0) 1 0 ⊓
      rectNbhd (gridComplex G)
        (rectNbhd (gridComplex G) (enlargedPatch G 1 0) 0 1 ⊓
          rectNbhd (gridComplex G) (enlargedPatch G 1 1) 0 1) 1 0 =
      rectComplex 1 5 1 5 := by
    rw [vertEnlargedStripInterPrefix_eq G (by omega) (by omega),
      enlargedPatch_vertNbhd_inter_eq G (by omega) (by omega), gridComplex_def,
      patchHiX_of_lt G (i := 0) (by omega), patchLoX_of_pos G (i := 1) (by omega) (by omega),
      show (1 : ℕ) = G.m - 1 from rfl, patchHiX_last (G := G)]
    change rectNbhd (rectComplex 0 6 0 6) (rectComplex 0 4 1 5) 1 0 ⊓
        rectNbhd (rectComplex 0 6 0 6) (rectComplex 2 6 1 5) 1 0 = rectComplex 1 5 1 5
    rw [rectNbhd_rectComplex (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      rectNbhd_rectComplex (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      rectComplex_inf]
    rfl
  have hT_eq : vertEnlargedStripInterPrefix G 1 0 = rectComplex 0 6 1 5 := by
    rw [vertEnlargedStripInterPrefix_eq G (by omega) (by omega),
      show (1 : ℕ) = G.m - 1 from rfl, patchHiX_last (G := G)]
    rfl
  have hL2_eq : stripInterPrefix G 1 0 = rectComplex 0 6 2 4 := by
    rw [stripInterPrefix_eq G (by omega) (by omega),
      show (1 : ℕ) = G.m - 1 from rfl, patchHiX_last (G := G)]
    rfl
  have hface_K : l3pw.face ∈ lowerStar (rectComplex 0 6 0 6) loop3CounterG (rectVertex 1 4) := by
    rw [l3pw_face]
    exact (l3_lowerStar_iff (by omega) (by omega) (by omega) (by omega) l3eR).mpr
      (by right; right; right; right; left; exact ⟨by omega, rfl⟩)
  have hmem_T : l3pw ∈ processLowerStars (vertEnlargedStripInterPrefix G 1 0) loop3CounterG := by
    rw [hT_eq, mem_processLowerStars_iff_lowerStarPairs_of_subcomplex
      (rectComplex_mono (by omega) (by omega) (by omega) (by omega))
      loop3CounterG_injOn
      (mem_vertexSet_rectComplex_iff.mpr ⟨1, 4, by omega, by omega, by omega, by omega, rfl⟩)
      hface_K]
    have hst : cubicalStar (rectComplex 0 4 1 5) (CubicalComplex.point (rectVertex 1 4)) =
        cubicalStar (rectComplex 0 6 1 5) (CubicalComplex.point (rectVertex 1 4)) := by
      rw [cubicalStar_point_rectComplex (by omega) (by omega) (by omega) (by omega),
        cubicalStar_point_rectComplex (by omega) (by omega) (by omega) (by omega)]
      rfl
    rw [← lowerStarPairs_eq_of_subcomplex_star_eq
      (rectComplex_mono (by omega) (by omega) (by omega) (by omega))
      loop3CounterG_injOn hst]
    exact (mem_processLowerStars_iff_lowerStarPairs_of_subcomplex
      (rectComplex_mono (by omega) (by omega) (by omega) (by omega))
      loop3CounterG_injOn
      (mem_vertexSet_rectComplex_iff.mpr ⟨1, 4, by omega, by omega, by omega, by omega, rfl⟩)
      hface_K).mp loop3_mem_U0
  have hmem_G : l3pw ∈ processLowerStars (gridComplex G) loop3CounterG := by
    rw [hK_eq, mem_processLowerStars_iff_lowerStarPairs_of_subcomplex le_rfl loop3CounterG_injOn
      (mem_vertexSet_rectComplex_iff.mpr ⟨1, 4, by omega, by omega, by omega, by omega, rfl⟩)
      hface_K]
    have hst : cubicalStar (rectComplex 0 4 1 5) (CubicalComplex.point (rectVertex 1 4)) =
        cubicalStar (rectComplex 0 6 0 6) (CubicalComplex.point (rectVertex 1 4)) := by
      rw [cubicalStar_point_rectComplex (by omega) (by omega) (by omega) (by omega),
        cubicalStar_point_rectComplex (by omega) (by omega) (by omega) (by omega)]
      rfl
    rw [← lowerStarPairs_eq_of_subcomplex_star_eq
      (rectComplex_mono (by omega) (by omega) (by omega) (by omega))
      loop3CounterG_injOn hst]
    exact (mem_processLowerStars_iff_lowerStarPairs_of_subcomplex
      (rectComplex_mono (by omega) (by omega) (by omega) (by omega))
      loop3CounterG_injOn
      (mem_vertexSet_rectComplex_iff.mpr ⟨1, 4, by omega, by omega, by omega, by omega, rfl⟩)
      hface_K).mp loop3_mem_U0
  have hnot_raw3 : l3pw ∉ alg2Loop3Raw G loop3CounterG 1 0 := fun h ↦ by
    rw [alg2Loop3Raw_succ, alg2CornerOverlapNbhd10_def, alg2CornerOverlapNbhd11_def,
      h10_eq, h11_eq] at h
    exact h.2 ⟨loop3_mem_V10, loop3_notMem_V11⟩
  refine ⟨G, loop3CounterG, rfl, rfl, hgK, ?_, ?_⟩
  · intro heq; exact hnot_raw3 (heq ▸ hmem_T)
  · intro heq
    have hnot_raw4 : l3pw ∉ alg2Loop4WithRawLoop3 G loop3CounterG 1 := fun h ↦ by
      rw [alg2Loop4WithRawLoop3_succ, show G.m - 1 = 1 from rfl,
        alg2Loop2_eq G hgK (by omega) (by omega), hL2_eq] at h
      exact h.2 ⟨loop3_mem_L2, hnot_raw3⟩
    exact hnot_raw4 (heq ▸ hmem_G)

end Loop3Erratum

section Loop4Erratum

private noncomputable def loop4CounterG (v : ℕ ⊕ ℕ → Bool) : ℝ :=
  (coordX6 v : ℝ) + 10 * (coordY9 v : ℝ)

private theorem loop4CounterG_rectVertex {x y : ℕ} (hx : x ≤ 6) (hy : y ≤ 9) :
    loop4CounterG (rectVertex x y) = (x : ℝ) + 10 * (y : ℝ) := by
  rw [loop4CounterG, coordX6_rectVertex hx, coordY9_rectVertex hy]

private theorem loop4CounterG_injOn :
    Set.InjOn loop4CounterG (rectComplex 0 3 0 9).vertexSet := by
  intro u hu v hv huv
  obtain ⟨x₁, y₁, _, hx₁, _, hy₁, rfl⟩ := mem_vertexSet_rectComplex_iff.mp hu
  obtain ⟨x₂, y₂, _, hx₂, _, hy₂, rfl⟩ := mem_vertexSet_rectComplex_iff.mp hv
  rw [loop4CounterG_rectVertex (by omega) hy₁, loop4CounterG_rectVertex (by omega) hy₂] at huv
  have hint : (x₁ : ℤ) + 10 * (y₁ : ℤ) = (x₂ : ℤ) + 10 * (y₂ : ℤ) := by exact_mod_cast huv
  have hxy : x₁ = x₂ ∧ y₁ = y₂ := by omega
  rw [hxy.1, hxy.2]

private theorem loop4_notMem_rect_of_lo_pos {g : (ℕ ⊕ ℕ → Bool) → ℝ} {y₀ y₁ : ℕ} (hy₀ : 0 < y₀)
    {p : CubicalCellPair (ℕ ⊕ ℕ)} (hpface : p.face = Subcube.vertex (rectVertex 1 0)) :
    p ∉ processLowerStars (rectComplex 0 3 y₀ y₁) g := by
  intro hp
  obtain ⟨x, hxV, hpx⟩ := mem_processLowerStars_iff.mp hp
  have hvK : Subcube.vertex (rectVertex 1 0) ∈ (rectComplex 0 3 y₀ y₁).cells :=
    hpface ▸ (mem_lowerStar_of_mem_lowerStarPairs hxV hpx).1.1
  have hv_mem : rectVertex 1 0 ∈ (rectComplex 0 3 y₀ y₁).vertexSet :=
    CubicalComplex.mem_vertexSet_iff.mpr hvK
  obtain ⟨x₀, y', _, _, hy', _, hveq⟩ := mem_vertexSet_rectComplex_iff.mp hv_mem
  have hy0 : 0 = y' := (rectVertex_injective hveq).2
  omega

/-- **Loop 4 Erratum Counterexample (`stubbornly.tex`, line 883)**: on a `1 × 3` grid `G` with
breakpoints `[0, 3] × [0, 3, 6, 9]` and linear injective grayscale function `loop4CounterG`, the
unedited Loop 4 update `alg2Loop4Raw G g 2` omits the bottom-row pair
`({1} × {0} ≤ [0, 1] × {0}) ∈ processLowerStars (gridComplex G) g` because step `j = 1`
overwrites the accumulated field `V'_1` with `V'_{m, 1}`. -/
theorem not_distributedProcessLowerStars_raw_loop4 :
    ∃ (G : GridSubdivision) (g : (ℕ ⊕ ℕ → Bool) → ℝ),
      G.m = 1 ∧ G.ℓ = 3 ∧ Set.InjOn g (gridComplex G).vertexSet ∧
      alg2Loop4Raw G g (G.ℓ - 1) ≠ processLowerStars (gridComplex G) g := by
  let G : GridSubdivision := ⟨1, 3, (3 * ·), (3 * ·), by omega, by omega,
    fun _ _ ↦ by omega, fun _ _ ↦ by omega⟩
  have hGm : G.m = 1 := rfl
  have hGℓ : G.ℓ = 3 := rfl
  have hK_eq : gridComplex G = rectComplex 0 3 0 9 := by rw [gridComplex_def]; rfl
  have hgK : Set.InjOn loop4CounterG (gridComplex G).vertexSet := hK_eq ▸ loop4CounterG_injOn
  refine ⟨G, loop4CounterG, rfl, rfl, hgK, ?_⟩
  let v10 := Subcube.vertex (rectVertex 1 0)
  let eL := rectHorizEdge 0 0
  let p0 : CubicalCellPair (ℕ ⊕ ℕ) :=
    ⟨v10, eL, Subcube.vertex_le_iff.mpr ((mem_verts_rectHorizEdge_iff 0 0 _).mpr (Or.inr rfl)),
      by rw [rectHorizEdge_dim, Subcube.dim_vertex]⟩
  have hv10_mem : rectVertex 1 0 ∈ (gridComplex G).vertexSet := by
    rw [hK_eq, mem_vertexSet_rectComplex_iff]
    exact ⟨1, 0, by omega, by omega, by omega, by omega, rfl⟩
  classical
  have hlowL : lowerStar (gridComplex G) loop4CounterG (rectVertex 1 0) =
      ({v10, eL} : Finset (Subcube (ℕ ⊕ ℕ))) := by
    ext σ
    rw [hK_eq, mem_lowerStar_iff, CubicalComplex.mem_cells_iff, ← and_assoc,
      mem_rectComplex_and_rectVertex_mem (by omega) (by omega) le_rfl (by omega),
      Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    have hlt_v : ∀ x y, x ≤ 3 → y ≤ 9 → (x = 0 ∧ y = 0 ∨ x = 1 ∧ y = 0) ∨
        loop4CounterG (rectVertex 1 0) < loop4CounterG (rectVertex x y) := fun x y hx hy ↦ by
      rw [loop4CounterG_rectVertex (by omega) (by omega), loop4CounterG_rectVertex (by omega) hy]
      by_cases hy0 : y = 0
      · subst hy0; rcases Nat.lt_trichotomy x 1 with h | rfl | h
        · left; left; exact ⟨by omega, rfl⟩
        · left; right; exact ⟨rfl, rfl⟩
        · right; exact_mod_cast (by omega : 1 + 10 * 0 < x + 10 * 0)
      · right; exact_mod_cast (by omega : 1 + 10 * 0 < x + 10 * y)
    constructor
    · rintro ⟨hmem, hmax⟩
      rcases hmem with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨h0, _⟩ |
          ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, h0, _⟩ | ⟨_, h0, _⟩
      · left; rfl
      · exfalso
        have := hmax (rectVertex 2 0) ((mem_verts_rectHorizEdge_iff 1 0 _).mpr (Or.inr rfl))
        rcases hlt_v 2 0 (by omega) (by omega) with ⟨⟨_, _⟩ | ⟨_, _⟩⟩ | h <;>
          first | omega | linarith
      · right; rfl
      · exfalso
        have := hmax (rectVertex 1 1) ((mem_verts_rectVertEdge_iff 1 0 _).mpr (Or.inr rfl))
        rcases hlt_v 1 1 (by omega) (by omega) with ⟨⟨_, _⟩ | ⟨_, _⟩⟩ | h <;>
          first | omega | linarith
      · omega
      · exfalso
        have := hmax (rectVertex 2 0) ((mem_verts_rectCell2D_iff 1 0 _).mpr (Or.inr (Or.inl rfl)))
        rcases hlt_v 2 0 (by omega) (by omega) with ⟨⟨_, _⟩ | ⟨_, _⟩⟩ | h <;>
          first | omega | linarith
      · exfalso
        have := hmax (rectVertex 1 1)
          ((mem_verts_rectCell2D_iff 0 0 _).mpr (Or.inr (Or.inr (Or.inr rfl))))
        rcases hlt_v 1 1 (by omega) (by omega) with ⟨⟨_, _⟩ | ⟨_, _⟩⟩ | h <;>
          first | omega | linarith
      · omega
      · omega
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, fun y hy ↦ by rw [(by simpa [v10] using hy : y = rectVertex 1 0)]⟩
      · refine ⟨Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩)), fun y hy ↦ ?_⟩
        rcases (mem_verts_rectHorizEdge_iff 0 0 y).mp hy with rfl | rfl
        · rw [loop4CounterG_rectVertex (by omega) (by omega),
            loop4CounterG_rectVertex (by omega) (by omega)]; norm_num
        · exact le_rfl
  have hp0_mem : p0 ∈ processLowerStars (gridComplex G) loop4CounterG := by
    refine mem_processLowerStars_iff.mpr ⟨rectVertex 1 0, hv10_mem, ?_⟩
    rw [lowerStarPairs_eq_of_finset hlowL]
    set L : Finset (Subcube (ℕ ⊕ ℕ)) := {v10, eL}
    have hc1 : L.filter (fun σ ↦ σ.dim = 1) = {eL} := by
      ext σ; simp only [L, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨by rintro ⟨rfl | rfl, hs⟩ <;> [exact absurd hs (by rw [Subcube.dim_vertex]; omega);
          rfl],
        fun h ↦ by subst h; exact ⟨Or.inr rfl, rectHorizEdge_dim 0 0⟩⟩
    have h1 : (L.filter fun σ ↦ σ.dim = 1).Nonempty := ⟨eL, hc1 ▸ Finset.mem_singleton_self _⟩
    have hmin : minCellByG loop4CounterG (L.filter fun σ ↦ σ.dim = 1) h1 = eL :=
      minCellByG_eq_of_lt loop4CounterG h1 (hc1 ▸ Finset.mem_singleton_self eL)
        fun _ hb hne ↦ by rw [hc1, Finset.mem_singleton] at hb; exact (hne hb).elim
    have hpair1 : v10 ≤ minCellByG loop4CounterG (L.filter fun σ ↦ σ.dim = 1) h1 ∧
        (minCellByG loop4CounterG (L.filter fun σ ↦ σ.dim = 1) h1).dim = v10.dim + 1 := by
      rw [hmin]
      exact ⟨Subcube.vertex_le_iff.mpr ((mem_verts_rectHorizEdge_iff 0 0 _).mpr (Or.inr rfl)),
        by rw [rectHorizEdge_dim, Subcube.dim_vertex]⟩
    rw [runLowerStarFinset_of_nonempty loop4CounterG (rectVertex 1 0) L
      (Finset.mem_insert_self _ _) h1 hpair1]
    dsimp only
    set u0 : Finset (Subcube (ℕ ⊕ ℕ)) := insert v10 {eL}
    have hu : insert (Subcube.vertex (rectVertex 1 0))
        {minCellByG loop4CounterG (L.filter fun σ ↦ σ.dim = 1) h1} = u0 := by
      rw [hmin]
    have hrc : readyCofacesIn L u0
        (minCellByG loop4CounterG (L.filter fun σ ↦ σ.dim = 1) h1) = ∅ := by
      rw [hmin]
      ext z
      simp only [mem_readyCofacesIn, L, u0, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and]
      rintro (rfl | rfl) _ hd hn _
      · rw [Subcube.dim_vertex, rectHorizEdge_dim] at hd; omega
      · exact hn (Or.inr rfl)
    have hpq0 : (L.filter fun σ ↦ σ.dim = 1).erase
        (minCellByG loop4CounterG (L.filter fun σ ↦ σ.dim = 1) h1) = ∅ := by
      rw [hmin, hc1, Finset.erase_singleton]
    have hpairEq : (⟨Subcube.vertex (rectVertex 1 0),
        minCellByG loop4CounterG (L.filter fun σ ↦ σ.dim = 1) h1,
        hpair1.1, hpair1.2⟩ : CubicalCellPair (ℕ ⊕ ℕ)) = p0 := by
      ext1 <;> [rfl; exact hmin]
    rw [hu, hrc, hpq0, hpairEq, runLowerStarLoop_eq_done loop4CounterG L u0 ∅ ∅ {p0} ∅
      ⟨Finset.empty_subset _, Finset.empty_subset _⟩
      Finset.not_nonempty_empty Finset.not_nonempty_empty]
    exact Finset.mem_coe.mpr (Finset.mem_singleton_self p0)
  have hp0_not : p0 ∉ alg2Loop4Raw G loop4CounterG (G.ℓ - 1) := by
    intro hmem
    change p0 ∈ alg2Loop4Raw G loop4CounterG (1 + 1) at hmem
    rw [alg2Loop4Raw_succ] at hmem
    have h12 : p0 ∈ alg2Loop1 G loop4CounterG (G.m - 1) 1 ∨
        p0 ∈ alg2Loop1 G loop4CounterG (G.m - 1) 2 := hmem.1
    rcases h12 with h1 | h2
    · rw [alg2Loop1_eq G hgK (by omega) (by omega), horizStripPrefix_eq G (by omega) (by omega),
        patchHiX_last, patchLoY_of_pos G (by omega) (by omega)] at h1
      change p0 ∈ processLowerStars (rectComplex 0 3 2 _) loop4CounterG at h1
      exact loop4_notMem_rect_of_lo_pos (by omega) rfl h1
    · rw [alg2Loop1_eq G hgK (by omega) (by omega), horizStripPrefix_eq G (by omega) (by omega),
        patchHiX_last, patchLoY_of_pos G (by omega) (by omega)] at h2
      change p0 ∈ processLowerStars (rectComplex 0 3 5 _) loop4CounterG at h2
      exact loop4_notMem_rect_of_lo_pos (by omega) rfl h2
  intro heq
  exact hp0_not (heq ▸ hp0_mem)

end Loop4Erratum

end Papers.arxiv_2111_09295
