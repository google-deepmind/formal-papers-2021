module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Erich Cavalcanti, "Feynman Amplitudes in Periodically Compactified Spaces -- Spin 0",
arXiv:2105.14425 (v2), https://arxiv.org/abs/2105.14425, DOI: 10.1103/PhysRevD.104.085019.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2105_14425.AmplitudeDefs

import PaperLib.Combinatorics.Graph.Tree
import Mathlib.Tactic.FinCases
import Papers.arxiv_2105_14425.SymanzikTwoTrees

/-!
# Two-Loop Ball-2 and Three-Loop Pokéball Diagram Examples in `g φ³`

Explicit Symanzik polynomials `U` and `V`, loop quadratic matrix `M`, adjugate matrix `A`, loop
linear vector `B`, and sectorized `(s, t)` / barred representations for the second two-loop 1PI
propagator diagram (`ball2Graph`) and the three-loop 1PI propagator diagram (`pokeballGraph`) in
periodically compactified `g φ³` theory (`arXiv:2105.14425v2`, Section 5), proved under standard
Lean axioms without subset enumeration.

## Main declarations

- `Papers.arxiv_2105_14425.ball2Graph`,
  `Papers.arxiv_2105_14425.isTrailingSpanningTree_ball2Graph`,
  `Papers.arxiv_2105_14425.ball2Graph_connected`
- `Papers.arxiv_2105_14425.loopMatrix_ball2Graph`,
  `Papers.arxiv_2105_14425.adjugateLoopMatrix_ball2Graph`,
  `Papers.arxiv_2105_14425.loopLinearVec_ball2Graph`,
  `Papers.arxiv_2105_14425.symanzikU_ball2Graph`,
  `Papers.arxiv_2105_14425.symanzikUTree_ball2Graph`,
  `Papers.arxiv_2105_14425.symanzikV_ball2Graph`,
  `Papers.arxiv_2105_14425.symanzikVTree_ball2Graph`
- `Papers.arxiv_2105_14425.symanzikU_ball2Graph_sectorCoord`,
  `Papers.arxiv_2105_14425.symanzikV_ball2Graph_sectorCoord`,
  `Papers.arxiv_2105_14425.loopMatrix_ball2Graph_sectorCoord`,
  `Papers.arxiv_2105_14425.adjugateLoopMatrix_ball2Graph_sectorCoord`,
  `Papers.arxiv_2105_14425.loopLinearVec_ball2Graph_sectorCoord`,
  `Papers.arxiv_2105_14425.barredU_ball2Graph`,
  `Papers.arxiv_2105_14425.barredV_ball2Graph_fullExternalMomentum`
- `Papers.arxiv_2105_14425.pokeballGraph`,
  `Papers.arxiv_2105_14425.isTrailingSpanningTree_pokeballGraph`,
  `Papers.arxiv_2105_14425.pokeballGraph_connected`
- `Papers.arxiv_2105_14425.loopMatrix_pokeballGraph`,
  `Papers.arxiv_2105_14425.adjugateLoopMatrix_pokeballGraph`,
  `Papers.arxiv_2105_14425.loopLinearVec_pokeballGraph`,
  `Papers.arxiv_2105_14425.symanzikU_pokeballGraph`,
  `Papers.arxiv_2105_14425.symanzikUTree_pokeballGraph`,
  `Papers.arxiv_2105_14425.symanzikV_pokeballGraph`,
  `Papers.arxiv_2105_14425.symanzikVTree_pokeballGraph`,
  `Papers.arxiv_2105_14425.barredV_pokeballGraph_fullExternalMomentum`

## Source correspondence

`CompactifiedParametricRepresentation.tex` (`arXiv:2105.14425v2`):
- Section 5 (``):
  - Second two-loop 1PI diagram (``, ``, lines 750–788):
    `ball2Graph`, `symanzikU_ball2Graph`, `symanzikV_ball2Graph`, `loopMatrix_ball2Graph`,
    `adjugateLoopMatrix_ball2Graph`, `loopLinearVec_ball2Graph`, and their `sectorCoord 4 s t` /
    barred specializations.
  - Three-loop 1PI Pokéball diagram (``, ``, lines 790–828):
    `pokeballGraph`, `symanzikU_pokeballGraph`, `symanzikV_pokeballGraph`,
    `loopMatrix_pokeballGraph`, `adjugateLoopMatrix_pokeballGraph`, `loopLinearVec_pokeballGraph`,
    and barred specializations.

## Formalization Notes

None in `` or ``.
-/

public section

noncomputable section

open Matrix
open scoped BigOperators Graph

namespace Papers.arxiv_2105_14425

/-! ### Private Algebraic and Combinatorial Evaluation Helpers -/

section Helpers

private lemma det_ne_zero_of_left_inv {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℤ}
    (h : A * B = 1) : B.det ≠ 0 := by
  intro hb
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul, hb, mul_zero, Matrix.det_one] at hd
  exact zero_ne_one hd

private lemma isTrailingSpanningTree_of_det_ne_zero {n L : ℕ}
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n)))
    (hdet : (treeIncidence G).det ≠ 0) :
    IsTrailingSpanningTree G := by
  have hsub : (reducedIncidence G).submatrix id (Fin.natAdd L) =
      (treeIncidence G).map (Int.cast : ℤ → ℝ) := by
    ext v v₀
    simp [reducedIncidence_apply, treeIncidence_apply]
  have hsq : ((reducedIncidence G).submatrix id (Fin.natAdd L)).det ^ 2 ≠ 0 := by
    rw [hsub, ← Int.cast_det]
    exact pow_ne_zero 2 (Int.cast_ne_zero.mpr hdet)
  rw [det_submatrix_reducedIncidence_sq] at hsq
  by_cases hcond :
      Function.Injective (Fin.natAdd L : Fin n → Fin (L + n)) ∧
        (G.restrictGraph (Finset.univ.image (Fin.natAdd L))).IsTree
  · exact hcond.2
  · simp [hcond] at hsq

private lemma spanningTreeFinset_nonempty_of_isTrailingSpanningTree {n L : ℕ}
    {G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))}
    (hT : IsTrailingSpanningTree G) :
    (spanningTreeFinset G).Nonempty :=
  ⟨trailingTreeEdges n L, (isTrailingSpanningTree_iff G).mp hT⟩

private lemma connected_toGraph_of_isTrailingSpanningTree {n L : ℕ}
    {G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))}
    (hT : IsTrailingSpanningTree G) :
    G.toGraph.Connected :=
  ((Graph.isSpanningTree_def _ _).mpr
    ⟨Graph.restrict_isSpanningSubgraph G.toGraph (trailingTreeEdges n L : Set (Fin (L + n))),
      hT⟩).connected

private lemma treeIncidenceReal_inv_eq_of_left_inv {n L : ℕ}
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (hT : IsTrailingSpanningTree G)
    (Einv : Matrix (Fin n) (Fin n) ℤ) (h : Einv * treeIncidence G = 1) :
    (treeIncidenceReal G)⁻¹ = Einv.map (Int.cast : ℤ → ℝ) := by
  have hEq : Einv = treeIncidenceIntInv G := by
    calc Einv = Einv * 1 := (Matrix.mul_one Einv).symm
      _ = Einv * (treeIncidence G * treeIncidenceIntInv G) := by
          rw [mul_treeIncidenceIntInv G hT]
      _ = (Einv * treeIncidence G) * treeIncidenceIntInv G := (Matrix.mul_assoc _ _ _).symm
      _ = treeIncidenceIntInv G := by rw [h, Matrix.one_mul]
  rw [← map_treeIncidenceIntInv_eq_inv G hT, hEq]

private def IsCoordAffine {I : ℕ} (F : (Fin I → ℝ) → ℝ) : Prop :=
  ∀ (u : Fin I → ℝ) (i : Fin I) (x : ℝ),
    F (Function.update u i x) =
      (2 - x) * F (Function.update u i 1) + (x - 1) * F (Function.update u i 2)

private lemma isCoordAffine_const_mul_prod {I : ℕ} (c : ℝ) (S : Finset (Fin I)) :
    IsCoordAffine (fun u : Fin I → ℝ ↦ c * ∏ j ∈ S, u j) := by
  intro u i x
  dsimp only
  by_cases hi : i ∈ S
  · have hprod : ∀ y : ℝ,
        (∏ j ∈ S, Function.update u i y j) = y * ∏ j ∈ S.erase i, u j := fun y ↦ by
      rw [← Finset.mul_prod_erase S _ hi, Function.update_self]
      congr 1
      exact Finset.prod_congr rfl fun j hj ↦
        Function.update_of_ne (Finset.ne_of_mem_erase hj) y u
    rw [hprod x, hprod 1, hprod 2]
    ring
  · have hprod : ∀ y : ℝ,
        (∏ j ∈ S, Function.update u i y j) = ∏ j ∈ S, u j := fun y ↦
      Finset.prod_congr rfl fun j hj ↦
        Function.update_of_ne (fun (hji : j = i) ↦ hi (hji ▸ hj)) y u
    rw [hprod x, hprod 1, hprod 2]
    ring

private lemma isCoordAffine_sum {I : ℕ} {α : Type*} (A : Finset α)
    (f : α → (Fin I → ℝ) → ℝ) (hf : ∀ a ∈ A, IsCoordAffine (f a)) :
    IsCoordAffine (fun u ↦ ∑ a ∈ A, f a u) := by
  intro u i x
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a ha ↦ hf a ha u i x

private lemma isCoordAffine_symanzikUTree {n I : ℕ}
    (G : DirectedMultigraph (Fin (n + 1)) (Fin I)) :
    IsCoordAffine (symanzikUTree G) := by
  have hrew : symanzikUTree G =
      fun u ↦ ∑ T ∈ spanningTreeFinset G, (1 : ℝ) * ∏ j ∈ Finset.univ \ T, u j := by
    ext u
    simp [symanzikUTree_def]
  rw [hrew]
  exact isCoordAffine_sum _ _ fun T _ ↦ isCoordAffine_const_mul_prod 1 (Finset.univ \ T)

private lemma isCoordAffine_symanzikVTree {n I : ℕ} {E : Type*} [NormedAddCommGroup E]
    (G : DirectedMultigraph (Fin (n + 1)) (Fin I)) (q : Fin n → E) :
    IsCoordAffine (fun u ↦ symanzikVTree G u q) := by
  have hrew : (fun u ↦ symanzikVTree G u q) =
      fun u ↦ ∑ K ∈ twoTreeFinset G,
        ‖twoTreeMomentum G K q‖ ^ 2 * ∏ j ∈ Finset.univ \ K, u j := by
    ext u
    exact symanzikVTree_def G u q
  rw [hrew]
  exact isCoordAffine_sum _ _ fun K _ ↦
    isCoordAffine_const_mul_prod (‖twoTreeMomentum G K q‖ ^ 2) (Finset.univ \ K)

private lemma eq_of_isCoordAffine_of_pos {I : ℕ} {F₁ F₂ : (Fin I → ℝ) → ℝ}
    (h₁ : IsCoordAffine F₁) (h₂ : IsCoordAffine F₂)
    (hpos : ∀ u : Fin I → ℝ, (∀ i, 0 < u i) → F₁ u = F₂ u) (u : Fin I → ℝ) :
    F₁ u = F₂ u := by
  suffices haux : ∀ m : ℕ, m ≤ I → ∀ v : Fin I → ℝ,
      (∀ i : Fin I, m ≤ i.1 → 0 < v i) → F₁ v = F₂ v from
    haux I le_rfl u fun i hi ↦ absurd i.isLt (not_lt.mpr hi)
  intro m
  induction m with
  | zero =>
    intro _ v hv
    exact hpos v fun i ↦ hv i (Nat.zero_le _)
  | succ m ih =>
    intro hm v hv
    let i₀ : Fin I := ⟨m, hm⟩
    have hupd : ∀ {c : ℝ}, 0 < c →
        ∀ i : Fin I, m ≤ i.1 → 0 < Function.update v i₀ c i := by
      intro c hc i hi
      by_cases hi₀ : i = i₀
      · subst hi₀; simpa using hc
      · rw [Function.update_of_ne hi₀]
        have hne : i.1 ≠ m := fun hval ↦ hi₀ (Fin.ext hval)
        exact hv i (by omega)
    have heq1 : F₁ (Function.update v i₀ 1) = F₂ (Function.update v i₀ 1) :=
      ih (Nat.le_of_succ_le hm) _ (hupd zero_lt_one)
    have heq2 : F₁ (Function.update v i₀ 2) = F₂ (Function.update v i₀ 2) :=
      ih (Nat.le_of_succ_le hm) _ (hupd zero_lt_two)
    calc F₁ v = F₁ (Function.update v i₀ (v i₀)) := by rw [Function.update_eq_self]
      _ = (2 - v i₀) * F₁ (Function.update v i₀ 1) +
            (v i₀ - 1) * F₁ (Function.update v i₀ 2) := h₁ v i₀ (v i₀)
      _ = (2 - v i₀) * F₂ (Function.update v i₀ 1) +
            (v i₀ - 1) * F₂ (Function.update v i₀ 2) := by rw [heq1, heq2]
      _ = F₂ (Function.update v i₀ (v i₀)) := (h₂ v i₀ (v i₀)).symm
      _ = F₂ v := by rw [Function.update_eq_self]

private lemma sum_double_single_zero {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (f : Fin (n + 1) → Fin (n + 1) → ℝ) (hf : ∀ v₁ v₂, v₁ ≠ 0 ∨ v₂ ≠ 0 → f v₁ v₂ = 0) :
    (∑ v₁ : Fin (n + 1), ∑ v₂ : Fin (n + 1), f v₁ v₂ * M v₁ v₂) = f 0 0 * M 0 0 := by
  rw [Finset.sum_eq_single 0 (fun v₁ _ h₁ ↦ Finset.sum_eq_zero fun v₂ _ ↦ by
      rw [hf v₁ v₂ (Or.inl h₁), zero_mul]) (fun h ↦ absurd (Finset.mem_univ 0) h),
    Finset.sum_eq_single 0 (fun v₂ _ h₂ ↦ by rw [hf 0 v₂ (Or.inr h₂), zero_mul])
      (fun h ↦ absurd (Finset.mem_univ 0) h)]

private lemma symanzikV_single_vertex {n I : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (G : DirectedMultigraph (Fin (n + 2)) (Fin I)) (u : Fin I → ℝ)
    (Q : E) (q : Fin (n + 1) → E) (hq0 : q 0 = Q)
    (hq : ∀ v : Fin (n + 1), v ≠ 0 → q v = 0) :
    symanzikV G u q = ‖Q‖ ^ 2 * symanzikV G u (fun v ↦ if v = 0 then (1 : ℝ) else 0) := by
  rw [symanzikV_def, symanzikV_real,
    sum_double_single_zero (reducedLaplacian G u)⁻¹ (fun v₁ v₂ ↦ inner ℝ (q v₁) (q v₂))
      (fun v₁ v₂ h ↦ by rcases h with h₁ | h₂ <;> [rw [hq v₁ h₁, inner_zero_left];
        rw [hq v₂ h₂, inner_zero_right]]),
    sum_double_single_zero (reducedLaplacian G u)⁻¹
      (fun v₁ v₂ ↦ (if v₁ = 0 then (1 : ℝ) else 0) * (if v₂ = 0 then (1 : ℝ) else 0))
      (fun v₁ v₂ h ↦ by rcases h with h₁ | h₂ <;> [simp [h₁]; simp [h₂]]),
    hq0, real_inner_self_eq_norm_sq]
  simp only [↓reduceIte, one_mul]
  ring

private lemma symanzikVTree_single_vertex {n I : ℕ} {E : Type*} [NormedAddCommGroup E]
    (G : DirectedMultigraph (Fin (n + 2)) (Fin I)) (u : Fin I → ℝ) (Q : E)
    (q : Fin (n + 1) → E) (hq0 : q 0 = Q) (hq : ∀ v : Fin (n + 1), v ≠ 0 → q v = 0) :
    symanzikVTree G u q =
      ‖Q‖ ^ 2 * symanzikVTree G u (fun v ↦ if v = 0 then (1 : ℝ) else 0) := by
  rw [symanzikVTree_def, symanzikVTree_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  by_cases h0 : (0 : Fin (n + 1)) ∈ twoTreeComponent G K
  · have hmq : twoTreeMomentum G K q = Q :=
      (Finset.sum_eq_single 0 (fun v _ hv ↦ hq v hv) fun hn ↦ absurd h0 hn).trans hq0
    have hm1 : twoTreeMomentum G K (fun v ↦ if v = 0 then (1 : ℝ) else 0) = 1 :=
      (Finset.sum_eq_single 0 (fun v _ hv ↦ by simp [hv]) fun hn ↦ absurd h0 hn).trans (by simp)
    simp [hmq, hm1]
  · have hmq : twoTreeMomentum G K q = 0 :=
      Finset.sum_eq_zero fun v hv ↦ hq v fun hv0 ↦ h0 (hv0 ▸ hv)
    have hm1 : twoTreeMomentum G K (fun v ↦ if v = 0 then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun v hv ↦ ite_eq_right_iff.mpr fun hv0 ↦ absurd (hv0 ▸ hv) h0
    simp [hmq, hm1]

end Helpers

/-! ### Two-Loop Ball-2 Diagram (`ball2Graph`, `n = 3, L = 2, m = 4`) -/

section Ball2

/-- Oriented multigraph for the second two-loop 1PI propagator diagram (`n = 3, L = 2`) on four
vertices (`0` external-left, `1` bubble-left, `2` bubble-right, `3` external-right reference) and
five internal edges (`0: 0 → 1`, `1: 1 → 2`, `2: 2 → 3`, `3: 3 → 0`, `4: 1 → 2`). -/
def ball2Graph : DirectedMultigraph (Fin 4) (Fin 5) where
  src := ![0, 1, 2, 3, 1]
  tgt := ![1, 2, 3, 0, 2]

/-- Definitional expansion of `Papers.arxiv_2105_14425.ball2Graph`. -/
theorem ball2Graph_def :
    ball2Graph = ⟨![0, 1, 2, 3, 1], ![1, 2, 3, 0, 2]⟩ := by rfl

/-- Source vertex map of `Papers.arxiv_2105_14425.ball2Graph`. -/
@[simp, grind =]
theorem ball2Graph_src (i : Fin 5) :
    ball2Graph.src i = (![0, 1, 2, 3, 1] : Fin 5 → Fin 4) i := by rfl

/-- Target vertex map of `Papers.arxiv_2105_14425.ball2Graph`. -/
@[simp, grind =]
theorem ball2Graph_tgt (i : Fin 5) :
    ball2Graph.tgt i = (![1, 2, 3, 0, 2] : Fin 5 → Fin 4) i := by rfl

private def ball2TreeInv : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of ![![0, 1, 1], ![-1, 0, 0], ![0, 1, 0]]

private lemma ball2TreeInv_mul_treeIncidence :
    ball2TreeInv * treeIncidence ball2Graph = 1 := by
  decide

/-- The trailing three edges `{2, 3, 4}` (`u_3, u_4, u_5`) form a spanning tree of
`ball2Graph`. -/
theorem isTrailingSpanningTree_ball2Graph : IsTrailingSpanningTree ball2Graph :=
  isTrailingSpanningTree_of_det_ne_zero ball2Graph
    (det_ne_zero_of_left_inv ball2TreeInv_mul_treeIncidence)

/-- `ball2Graph` admits at least one spanning 1-tree. -/
theorem spanningTreeFinset_ball2Graph_nonempty :
    (spanningTreeFinset ball2Graph).Nonempty :=
  spanningTreeFinset_nonempty_of_isTrailingSpanningTree isTrailingSpanningTree_ball2Graph

/-- The underlying undirected multigraph of `ball2Graph` is connected. -/
theorem ball2Graph_connected : ball2Graph.toGraph.Connected :=
  connected_toGraph_of_isTrailingSpanningTree isTrailingSpanningTree_ball2Graph

private lemma treeIncidenceReal_ball2Graph_inv :
    (treeIncidenceReal ball2Graph)⁻¹ =
      Matrix.of ![![(0 : ℝ), 1, 1], ![-1, 0, 0], ![0, 1, 0]] := by
  rw [treeIncidenceReal_inv_eq_of_left_inv ball2Graph isTrailingSpanningTree_ball2Graph
    ball2TreeInv ball2TreeInv_mul_treeIncidence]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ball2TreeInv]

private lemma loopCycleMatrix_ball2Graph :
    loopCycleMatrix ball2Graph =
      Matrix.of ![![(-1 : ℝ), 0], ![-1, 0], ![-1, 1]] := by
  rw [loopCycleMatrix_def, treeIncidenceReal_ball2Graph_inv]
  ext v₀ ℓ
  fin_cases v₀ <;> fin_cases ℓ <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, loopIncidenceReal_apply, incidenceMatrix_apply]

/-- Loop-eliminated `2 × 2` Todorov matrix `M(u)` of `ball2Graph`. -/
theorem loopMatrix_ball2Graph (u : Fin 5 → ℝ) :
    loopMatrix ball2Graph u =
      Matrix.of ![![u 0 + u 2 + u 3 + u 4, -u 4], ![-u 4, u 1 + u 4]] := by
  ext ℓ₁ ℓ₂
  rw [loopMatrix_apply, loopCycleMatrix_ball2Graph]
  (fin_cases ℓ₁ <;> fin_cases ℓ₂ <;> simp [Fin.sum_univ_three]); ring

/-- Classical `2 × 2` adjugate loop matrix `A(u)` of `ball2Graph`. -/
theorem adjugateLoopMatrix_ball2Graph (u : Fin 5 → ℝ) :
    adjugateLoopMatrix ball2Graph u =
      Matrix.of ![![u 1 + u 4, u 4], ![u 4, u 0 + u 2 + u 3 + u 4]] := by
  rw [adjugateLoopMatrix_def, loopMatrix_ball2Graph]
  ext ℓ₁ ℓ₂
  fin_cases ℓ₁ <;> fin_cases ℓ₂ <;> simp [Matrix.adjugate_fin_two]

/-- Loop linear vector `B(u, ![ω, 0, 0]) = ![u 3 * ω, 0]` of `ball2Graph`. -/
theorem loopLinearVec_ball2Graph (u : Fin 5 → ℝ) (ω : ℝ) :
    loopLinearVec ball2Graph u ![ω, 0, 0] = ![u 3 * ω, 0] := by
  ext ℓ
  rw [loopLinearVec_apply, loopCycleMatrix_ball2Graph, treeIncidenceReal_ball2Graph_inv]
  fin_cases ℓ <;> simp [Fin.sum_univ_three, Matrix.mulVec, dotProduct]

/-- First Symanzik polynomial `U(u) = u_5 u_2 + u_{134} u_{25}` of `ball2Graph` for nonzero
Schwinger parameters. -/
theorem symanzikU_ball2Graph {u : Fin 5 → ℝ} (hu : ∀ i, u i ≠ 0) :
    symanzikU ball2Graph u = u 4 * u 1 + (u 0 + u 2 + u 3) * (u 1 + u 4) := by
  rw [symanzikU_eq_det_loopMatrix ball2Graph isTrailingSpanningTree_ball2Graph hu,
    loopMatrix_ball2Graph, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Spanning 1-tree first Symanzik polynomial `symanzikUTree ball2Graph u` for all `u`. -/
theorem symanzikUTree_ball2Graph (u : Fin 5 → ℝ) :
    symanzikUTree ball2Graph u = u 4 * u 1 + (u 0 + u 2 + u 3) * (u 1 + u 4) := by
  refine eq_of_isCoordAffine_of_pos
    (F₂ := fun v : Fin 5 → ℝ ↦ v 4 * v 1 + (v 0 + v 2 + v 3) * (v 1 + v 4))
    (isCoordAffine_symanzikUTree ball2Graph)
    (fun v i x ↦ by fin_cases i <;> simp <;> ring)
    (fun v hv ↦ ?_) u
  rw [← symanzikU_eq_symanzikUTree ball2Graph fun i ↦ (hv i).ne',
    symanzikU_ball2Graph fun i ↦ (hv i).ne']

private lemma symanzikV_ball2Graph_unit {u : Fin 5 → ℝ} (hu : ∀ i, 0 < u i) :
    symanzikV ball2Graph u (fun v : Fin 3 ↦ if v = 0 then (1 : ℝ) else 0) =
      u 3 * u 1 * u 4 + u 3 * (u 0 + u 2) * (u 1 + u 4) := by
  have he0 : (fun v : Fin 3 ↦ if v = 0 then (1 : ℝ) else 0) = ![1, 0, 0] := by
    ext v
    fin_cases v <;> rfl
  rw [he0, symanzikV_eq_symanzikU_mul_treeQuadForm_sub ball2Graph
    isTrailingSpanningTree_ball2Graph hu,
    symanzikU_ball2Graph fun i ↦ (hu i).ne', loopLinearVec_ball2Graph,
    adjugateLoopMatrix_ball2Graph, treeQuadForm_apply, treeIncidenceReal_ball2Graph_inv]
  simp [Fin.sum_univ_three, Matrix.mulVec, dotProduct]
  ring

/-- Second Symanzik polynomial `V(![Q, 0, 0]; u) = ‖Q‖² (u_4 u_2 u_5 + u_4 u_{13} u_{25})` of
`ball2Graph` for strictly positive Schwinger parameters. -/
theorem symanzikV_ball2Graph {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : Fin 5 → ℝ} (hu : ∀ i, 0 < u i) (Q : E) :
    symanzikV ball2Graph u ![Q, 0, 0] =
      ‖Q‖ ^ 2 * (u 3 * u 1 * u 4 + u 3 * (u 0 + u 2) * (u 1 + u 4)) := by
  rw [symanzikV_single_vertex ball2Graph u Q ![Q, 0, 0] rfl
    (fun v hv ↦ by fin_cases v <;> simp_all), symanzikV_ball2Graph_unit hu]

/-- Spanning 2-tree second Symanzik polynomial `symanzikVTree ball2Graph u ![Q, 0, 0]` for all
`u`. -/
theorem symanzikVTree_ball2Graph {E : Type*} [NormedAddCommGroup E]
    (u : Fin 5 → ℝ) (Q : E) :
    symanzikVTree ball2Graph u ![Q, 0, 0] =
      ‖Q‖ ^ 2 * (u 3 * u 1 * u 4 + u 3 * (u 0 + u 2) * (u 1 + u 4)) := by
  rw [symanzikVTree_single_vertex ball2Graph u Q ![Q, 0, 0] rfl
    (fun v hv ↦ by fin_cases v <;> simp_all)]
  congr 1
  refine eq_of_isCoordAffine_of_pos
    (F₂ := fun v : Fin 5 → ℝ ↦ v 3 * v 1 * v 4 + v 3 * (v 0 + v 2) * (v 1 + v 4))
    (isCoordAffine_symanzikVTree ball2Graph (fun v : Fin 3 ↦ if v = 0 then (1 : ℝ) else 0))
    (fun v i x ↦ by fin_cases i <;> simp <;> ring)
    (fun v hv ↦ ?_) u
  rw [← symanzikV_eq_symanzikVTree ball2Graph spanningTreeFinset_ball2Graph_nonempty hv,
    symanzikV_ball2Graph_unit hv]

private lemma sectorCoord_four_eq (s : ℝ) (t : Fin 4 → ℝ) :
    sectorCoord 4 s t 0 = s * t 0 * t 1 * t 2 * t 3 ∧
      sectorCoord 4 s t 1 = s * t 0 * t 1 * t 2 * (1 - t 3) ∧
      sectorCoord 4 s t 2 = s * t 0 * t 1 * (1 - t 2) ∧
      sectorCoord 4 s t 3 = s * t 0 * (1 - t 1) ∧
      sectorCoord 4 s t 4 = s * (1 - t 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [sectorCoord_succ, sectorCoord_zero, Fin.snoc]

/-- Sectorized first Symanzik polynomial `symanzikUTree ball2Graph (sectorCoord 4 s t)` for all
`(s, t)`. -/
theorem symanzikUTree_ball2Graph_sectorCoord (s : ℝ) (t : Fin 4 → ℝ) :
    symanzikUTree ball2Graph (sectorCoord 4 s t) =
      s ^ 2 * t 0 *
        ((1 - t 1 * t 2 * (1 - t 3)) * (1 - t 0 + t 0 * t 1 * t 2 * (1 - t 3)) +
          t 1 * t 2 * (1 - t 0) * (1 - t 3)) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := sectorCoord_four_eq s t
  rw [symanzikUTree_ball2Graph, h0, h1, h2, h3, h4]
  ring

/-- Sectorized first Symanzik polynomial `symanzikU ball2Graph (sectorCoord 4 s t)` on
`(0, ∞) × (0, 1)^4`. -/
theorem symanzikU_ball2Graph_sectorCoord {s : ℝ} (hs : 0 < s) {t : Fin 4 → ℝ}
    (ht : t ∈ unitCube 4) :
    symanzikU ball2Graph (sectorCoord 4 s t) =
      s ^ 2 * t 0 *
        ((1 - t 1 * t 2 * (1 - t 3)) * (1 - t 0 + t 0 * t 1 * t 2 * (1 - t 3)) +
          t 1 * t 2 * (1 - t 0) * (1 - t 3)) := by
  rw [symanzikU_eq_symanzikUTree ball2Graph
    fun i ↦ (sectorCoord_pos 4 hs (mem_unitCube.mp ht) i).ne',
    symanzikUTree_ball2Graph_sectorCoord]

/-- Sectorized second Symanzik polynomial
`symanzikVTree ball2Graph (sectorCoord 4 s t) ![Q, 0, 0]` for all `(s, t)`. -/
theorem symanzikVTree_ball2Graph_sectorCoord {E : Type*} [NormedAddCommGroup E]
    (s : ℝ) (t : Fin 4 → ℝ) (Q : E) :
    symanzikVTree ball2Graph (sectorCoord 4 s t) ![Q, 0, 0] =
      ‖Q‖ ^ 2 *
        (s ^ 3 * t 0 ^ 2 * t 1 *
          (t 2 * (1 - t 0) * (1 - t 1) * (1 - t 3) +
            (1 - t 1) * (1 - t 2 + t 2 * t 3) *
              (1 - t 0 + t 0 * t 1 * t 2 * (1 - t 3)))) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := sectorCoord_four_eq s t
  rw [symanzikVTree_ball2Graph, h0, h1, h2, h3, h4]
  ring

/-- Sectorized second Symanzik polynomial `symanzikV ball2Graph (sectorCoord 4 s t) ![Q, 0, 0]` on
`(0, ∞) × (0, 1)^4`. -/
theorem symanzikV_ball2Graph_sectorCoord {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {s : ℝ} (hs : 0 < s) {t : Fin 4 → ℝ} (ht : t ∈ unitCube 4)
    (Q : E) :
    symanzikV ball2Graph (sectorCoord 4 s t) ![Q, 0, 0] =
      ‖Q‖ ^ 2 *
        (s ^ 3 * t 0 ^ 2 * t 1 *
          (t 2 * (1 - t 0) * (1 - t 1) * (1 - t 3) +
            (1 - t 1) * (1 - t 2 + t 2 * t 3) *
              (1 - t 0 + t 0 * t 1 * t 2 * (1 - t 3)))) := by
  rw [symanzikV_eq_symanzikVTree ball2Graph spanningTreeFinset_ball2Graph_nonempty
    (sectorCoord_pos 4 hs (mem_unitCube.mp ht)), symanzikVTree_ball2Graph_sectorCoord]

/-- Sectorized loop matrix `M(u(s, t))` of `ball2Graph`. -/
theorem loopMatrix_ball2Graph_sectorCoord (s : ℝ) (t : Fin 4 → ℝ) :
    loopMatrix ball2Graph (sectorCoord 4 s t) =
      s • Matrix.of
        ![![1 - t 0 * t 1 * t 2 + t 0 * t 1 * t 2 * t 3, -1 + t 0],
          ![-1 + t 0, 1 - t 0 + t 0 * t 1 * t 2 * (1 - t 3)]] := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := sectorCoord_four_eq s t
  rw [loopMatrix_ball2Graph, h0, h1, h2, h3, h4]
  ext ℓ₁ ℓ₂
  fin_cases ℓ₁ <;> fin_cases ℓ₂ <;> simp <;> ring

/-- Sectorized adjugate loop matrix `A(u(s, t))` of `ball2Graph`. -/
theorem adjugateLoopMatrix_ball2Graph_sectorCoord (s : ℝ) (t : Fin 4 → ℝ) :
    adjugateLoopMatrix ball2Graph (sectorCoord 4 s t) =
      s • Matrix.of
        ![![1 - t 0 + t 0 * t 1 * t 2 * (1 - t 3), 1 - t 0],
          ![1 - t 0, 1 - t 0 * t 1 * t 2 + t 0 * t 1 * t 2 * t 3]] := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := sectorCoord_four_eq s t
  rw [adjugateLoopMatrix_ball2Graph, h0, h1, h2, h3, h4]
  ext ℓ₁ ℓ₂
  fin_cases ℓ₁ <;> fin_cases ℓ₂ <;> simp <;> ring

/-- Sectorized loop linear vector `B(u(s, t), ![ω, 0, 0])` of `ball2Graph`. -/
theorem loopLinearVec_ball2Graph_sectorCoord (s : ℝ) (t : Fin 4 → ℝ) (ω : ℝ) :
    loopLinearVec ball2Graph (sectorCoord 4 s t) ![ω, 0, 0] =
      ![s * t 0 * ω * (1 - t 1), 0] := by
  obtain ⟨_, _, _, h3, _⟩ := sectorCoord_four_eq s t
  rw [loopLinearVec_ball2Graph, h3]
  ext ℓ
  (fin_cases ℓ <;> simp); ring

/-- Barred first Symanzik polynomial `barredU ball2Graph t` on `(0, 1)^4`. -/
theorem barredU_ball2Graph {t : Fin 4 → ℝ} (ht : t ∈ unitCube 4) :
    barredU ball2Graph t =
      t 0 *
        ((1 - t 1 * t 2 * (1 - t 3)) * (1 - t 0 + t 0 * t 1 * t 2 * (1 - t 3)) +
          t 1 * t 2 * (1 - t 0) * (1 - t 3)) := by
  rw [barredU_def, unitSectorCoord_def, symanzikU_ball2Graph_sectorCoord zero_lt_one ht]
  ring

/-- Barred second Symanzik polynomial of `ball2Graph` for full compactified external momentum
entering at vertex `0`. -/
theorem barredV_ball2Graph_fullExternalMomentum {Dnc d : ℕ} (Llen : Fin d → ℝ)
    (P : EuclideanSpace ℝ (Fin Dnc)) (np₀ : Fin d → ℤ) {t : Fin 4 → ℝ}
    (ht : t ∈ unitCube 4) :
    barredV ball2Graph
        (fullExternalMomentum Llen ![P, 0, 0] (fun α ↦ ![np₀ α, 0, 0])) t =
      (‖P‖ ^ 2 + ∑ α : Fin d, (matsubaraFreq (Llen α) (np₀ α)) ^ 2) *
        (t 0 ^ 2 * t 1 *
          (t 2 * (1 - t 0) * (1 - t 1) * (1 - t 3) +
            (1 - t 1) * (1 - t 2 + t 2 * t 3) *
              (1 - t 0 + t 0 * t 1 * t 2 * (1 - t 3)))) := by
  have hfull :
      fullExternalMomentum Llen ![P, 0, 0] (fun α ↦ ![np₀ α, 0, 0]) =
        ![fullExternalMomentum Llen ![P, 0, 0] (fun α ↦ ![np₀ α, 0, 0]) 0, 0, 0] := by
    ext v μ
    fin_cases v
    · rfl
    · rcases μ with μ | α <;> simp [fullExternalMomentum_def]
    · rcases μ with μ | α <;> simp [fullExternalMomentum_def]
  rw [barredV_def, unitSectorCoord_def, hfull,
    symanzikV_ball2Graph_sectorCoord zero_lt_one ht, norm_sq_fullExternalMomentum]
  simp only [Matrix.cons_val_zero]
  ring

end Ball2

/-! ### Three-Loop Pokéball Diagram (`pokeballGraph`, `n = 5, L = 3, m = 7`) -/

section Pokeball

/-- Oriented multigraph for the three-loop 1PI Pokéball propagator diagram (`n = 5, L = 3`) on six
vertices (`0` left, `1` top-outer, `2` bottom-outer, `3` top-inner, `4` bottom-inner, `5` right
reference) and eight internal edges (`0: 0 → 1`, `1: 1 → 5`, `2: 4 → 3`, `3: 3 → 4`, `4: 1 → 3`,
`5: 4 → 2`, `6: 5 → 2`, `7: 2 → 0`). -/
def pokeballGraph : DirectedMultigraph (Fin 6) (Fin 8) where
  src := ![0, 1, 4, 3, 1, 4, 5, 2]
  tgt := ![1, 5, 3, 4, 3, 2, 2, 0]

/-- Definitional expansion of `Papers.arxiv_2105_14425.pokeballGraph`. -/
theorem pokeballGraph_def :
    pokeballGraph = ⟨![0, 1, 4, 3, 1, 4, 5, 2], ![1, 5, 3, 4, 3, 2, 2, 0]⟩ := by rfl

/-- Source vertex map of `Papers.arxiv_2105_14425.pokeballGraph`. -/
@[simp, grind =]
theorem pokeballGraph_src (i : Fin 8) :
    pokeballGraph.src i = (![0, 1, 4, 3, 1, 4, 5, 2] : Fin 8 → Fin 6) i := by rfl

/-- Target vertex map of `Papers.arxiv_2105_14425.pokeballGraph`. -/
@[simp, grind =]
theorem pokeballGraph_tgt (i : Fin 8) :
    pokeballGraph.tgt i = (![1, 5, 3, 4, 3, 2, 2, 0] : Fin 8 → Fin 6) i := by rfl

private def pokeballTreeInv : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of
    ![![0, 1, 0, 1, 0],
      ![0, 1, 0, 0, 0],
      ![0, 1, 0, 1, 1],
      ![-1, -1, -1, -1, -1],
      ![-1, 0, 0, 0, 0]]

private lemma pokeballTreeInv_mul_treeIncidence :
    pokeballTreeInv * treeIncidence pokeballGraph = 1 := by
  decide

/-- The trailing five edges `{3, 4, 5, 6, 7}` (`u_4, u_5, u_6, u_7, u_8`) form a spanning tree of
`pokeballGraph`. -/
theorem isTrailingSpanningTree_pokeballGraph : IsTrailingSpanningTree pokeballGraph :=
  isTrailingSpanningTree_of_det_ne_zero pokeballGraph
    (det_ne_zero_of_left_inv pokeballTreeInv_mul_treeIncidence)

/-- `pokeballGraph` admits at least one spanning 1-tree. -/
theorem spanningTreeFinset_pokeballGraph_nonempty :
    (spanningTreeFinset pokeballGraph).Nonempty :=
  spanningTreeFinset_nonempty_of_isTrailingSpanningTree isTrailingSpanningTree_pokeballGraph

/-- The underlying undirected multigraph of `pokeballGraph` is connected. -/
theorem pokeballGraph_connected : pokeballGraph.toGraph.Connected :=
  connected_toGraph_of_isTrailingSpanningTree isTrailingSpanningTree_pokeballGraph

private lemma treeIncidenceReal_pokeballGraph_inv :
    (treeIncidenceReal pokeballGraph)⁻¹ =
      Matrix.of
        ![![(0 : ℝ), 1, 0, 1, 0],
          ![0, 1, 0, 0, 0],
          ![0, 1, 0, 1, 1],
          ![-1, -1, -1, -1, -1],
          ![-1, 0, 0, 0, 0]] := by
  rw [treeIncidenceReal_inv_eq_of_left_inv pokeballGraph isTrailingSpanningTree_pokeballGraph
    pokeballTreeInv pokeballTreeInv_mul_treeIncidence]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pokeballTreeInv]

private lemma loopCycleMatrix_pokeballGraph :
    loopCycleMatrix pokeballGraph =
      Matrix.of
        ![![(-1 : ℝ), 1, -1],
          ![-1, 1, 0],
          ![-1, 1, 0],
          ![0, -1, 0],
          ![-1, 0, 0]] := by
  rw [loopCycleMatrix_def, treeIncidenceReal_pokeballGraph_inv]
  ext v₀ ℓ
  fin_cases v₀ <;> fin_cases ℓ <;>
    simp [Matrix.mul_apply, Fin.sum_univ_five, loopIncidenceReal_apply, incidenceMatrix_apply]

/-- Loop-eliminated `3 × 3` Todorov matrix `M(u)` of `pokeballGraph`. -/
theorem loopMatrix_pokeballGraph (u : Fin 8 → ℝ) :
    loopMatrix pokeballGraph u =
      Matrix.of
        ![![u 0 + u 3 + u 4 + u 5 + u 7, -(u 3 + u 4 + u 5), u 3],
          ![-(u 3 + u 4 + u 5), u 1 + u 3 + u 4 + u 5 + u 6, -u 3],
          ![u 3, -u 3, u 2 + u 3]] := by
  ext ℓ₁ ℓ₂
  rw [loopMatrix_apply, loopCycleMatrix_pokeballGraph]
  fin_cases ℓ₁ <;> fin_cases ℓ₂ <;> simp [Fin.sum_univ_five] <;> ring

/-- Classical `3 × 3` adjugate loop matrix `A(u)` of `pokeballGraph`. -/
theorem adjugateLoopMatrix_pokeballGraph (u : Fin 8 → ℝ) :
    adjugateLoopMatrix pokeballGraph u =
      Matrix.of
        ![![(u 1 + u 4 + u 5 + u 6) * (u 2 + u 3) + u 2 * u 3,
            u 2 * u 3 + (u 2 + u 3) * (u 4 + u 5),
            -u 3 * (u 1 + u 6)],
          ![u 2 * u 3 + (u 2 + u 3) * (u 4 + u 5),
            (u 0 + u 4 + u 5 + u 7) * (u 2 + u 3) + u 2 * u 3,
            u 3 * (u 0 + u 7)],
          ![-u 3 * (u 1 + u 6),
            u 3 * (u 0 + u 7),
            (u 3 + u 4 + u 5) * (u 0 + u 1 + u 6 + u 7) + (u 0 + u 7) * (u 1 + u 6)]] := by
  rw [adjugateLoopMatrix_def, loopMatrix_pokeballGraph]
  ext ℓ₁ ℓ₂
  fin_cases ℓ₁ <;> fin_cases ℓ₂ <;>
    simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply] <;>
    ring

/-- Loop linear vector `B(u, ![ω, 0, 0, 0, 0]) = ![u 7 * ω, u 6 * ω, 0]` of `pokeballGraph`. -/
theorem loopLinearVec_pokeballGraph (u : Fin 8 → ℝ) (ω : ℝ) :
    loopLinearVec pokeballGraph u ![ω, 0, 0, 0, 0] = ![u 7 * ω, u 6 * ω, 0] := by
  ext ℓ
  rw [loopLinearVec_apply, loopCycleMatrix_pokeballGraph, treeIncidenceReal_pokeballGraph_inv]
  fin_cases ℓ <;> simp [Fin.sum_univ_five, Matrix.mulVec, dotProduct]

/-- First Symanzik polynomial `U(u)` of `pokeballGraph` for nonzero Schwinger parameters. -/
theorem symanzikU_pokeballGraph {u : Fin 8 → ℝ} (hu : ∀ i, u i ≠ 0) :
    symanzikU pokeballGraph u =
      (u 2 + u 3) * (u 4 + u 5) * (u 0 + u 1 + u 6 + u 7) +
        (u 2 + u 3) * (u 0 + u 7) * (u 1 + u 6) +
        u 2 * u 3 * (u 0 + u 1 + u 6 + u 7) := by
  rw [symanzikU_eq_det_loopMatrix pokeballGraph isTrailingSpanningTree_pokeballGraph hu,
    loopMatrix_pokeballGraph, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Spanning 1-tree first Symanzik polynomial `symanzikUTree pokeballGraph u` for all `u`. -/
theorem symanzikUTree_pokeballGraph (u : Fin 8 → ℝ) :
    symanzikUTree pokeballGraph u =
      (u 2 + u 3) * (u 4 + u 5) * (u 0 + u 1 + u 6 + u 7) +
        (u 2 + u 3) * (u 0 + u 7) * (u 1 + u 6) +
        u 2 * u 3 * (u 0 + u 1 + u 6 + u 7) := by
  refine eq_of_isCoordAffine_of_pos
    (F₂ := fun v : Fin 8 → ℝ ↦
      (v 2 + v 3) * (v 4 + v 5) * (v 0 + v 1 + v 6 + v 7) +
        (v 2 + v 3) * (v 0 + v 7) * (v 1 + v 6) +
        v 2 * v 3 * (v 0 + v 1 + v 6 + v 7))
    (isCoordAffine_symanzikUTree pokeballGraph)
    (fun v i x ↦ by fin_cases i <;> simp <;> ring)
    (fun v hv ↦ ?_) u
  rw [← symanzikU_eq_symanzikUTree pokeballGraph fun i ↦ (hv i).ne',
    symanzikU_pokeballGraph fun i ↦ (hv i).ne']

private lemma symanzikV_pokeballGraph_unit {u : Fin 8 → ℝ} (hu : ∀ i, 0 < u i) :
    symanzikV pokeballGraph u (fun v : Fin 5 ↦ if v = 0 then (1 : ℝ) else 0) =
      (u 0 + u 1) * (u 2 + u 3) * (u 4 + u 5) * (u 6 + u 7) +
        u 0 * u 1 * (u 2 + u 3) * (u 6 + u 7) +
        (u 0 + u 1) * u 2 * u 3 * (u 6 + u 7) +
        (u 0 + u 1) * (u 2 + u 3) * u 6 * u 7 := by
  have he0 : (fun v : Fin 5 ↦ if v = 0 then (1 : ℝ) else 0) = ![1, 0, 0, 0, 0] := by
    ext v
    fin_cases v <;> rfl
  rw [he0, symanzikV_eq_symanzikU_mul_treeQuadForm_sub pokeballGraph
    isTrailingSpanningTree_pokeballGraph hu,
    symanzikU_pokeballGraph fun i ↦ (hu i).ne', loopLinearVec_pokeballGraph,
    adjugateLoopMatrix_pokeballGraph, treeQuadForm_apply, treeIncidenceReal_pokeballGraph_inv]
  simp [Fin.sum_univ_five, Fin.sum_univ_three, Matrix.mulVec, dotProduct]
  ring

/-- Second Symanzik polynomial `V(![Q, 0, 0, 0, 0]; u)` of `pokeballGraph` for strictly positive
Schwinger parameters. -/
theorem symanzikV_pokeballGraph {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : Fin 8 → ℝ} (hu : ∀ i, 0 < u i) (Q : E) :
    symanzikV pokeballGraph u ![Q, 0, 0, 0, 0] =
      ‖Q‖ ^ 2 *
        ((u 0 + u 1) * (u 2 + u 3) * (u 4 + u 5) * (u 6 + u 7) +
          u 0 * u 1 * (u 2 + u 3) * (u 6 + u 7) +
          (u 0 + u 1) * u 2 * u 3 * (u 6 + u 7) +
          (u 0 + u 1) * (u 2 + u 3) * u 6 * u 7) := by
  rw [symanzikV_single_vertex pokeballGraph u Q ![Q, 0, 0, 0, 0] rfl
    (fun v hv ↦ by fin_cases v <;> simp_all), symanzikV_pokeballGraph_unit hu]

/-- Spanning 2-tree second Symanzik polynomial
`symanzikVTree pokeballGraph u ![Q, 0, 0, 0, 0]` for all `u`. -/
theorem symanzikVTree_pokeballGraph {E : Type*} [NormedAddCommGroup E]
    (u : Fin 8 → ℝ) (Q : E) :
    symanzikVTree pokeballGraph u ![Q, 0, 0, 0, 0] =
      ‖Q‖ ^ 2 *
        ((u 0 + u 1) * (u 2 + u 3) * (u 4 + u 5) * (u 6 + u 7) +
          u 0 * u 1 * (u 2 + u 3) * (u 6 + u 7) +
          (u 0 + u 1) * u 2 * u 3 * (u 6 + u 7) +
          (u 0 + u 1) * (u 2 + u 3) * u 6 * u 7) := by
  rw [symanzikVTree_single_vertex pokeballGraph u Q ![Q, 0, 0, 0, 0] rfl
    (fun v hv ↦ by fin_cases v <;> simp_all)]
  congr 1
  refine eq_of_isCoordAffine_of_pos
    (F₂ := fun v : Fin 8 → ℝ ↦
      (v 0 + v 1) * (v 2 + v 3) * (v 4 + v 5) * (v 6 + v 7) +
        v 0 * v 1 * (v 2 + v 3) * (v 6 + v 7) +
        (v 0 + v 1) * v 2 * v 3 * (v 6 + v 7) +
        (v 0 + v 1) * (v 2 + v 3) * v 6 * v 7)
    (isCoordAffine_symanzikVTree pokeballGraph (fun v : Fin 5 ↦ if v = 0 then (1 : ℝ) else 0))
    (fun v i x ↦ by fin_cases i <;> simp <;> ring)
    (fun v hv ↦ ?_) u
  rw [← symanzikV_eq_symanzikVTree pokeballGraph spanningTreeFinset_pokeballGraph_nonempty hv,
    symanzikV_pokeballGraph_unit hv]

/-- Barred second Symanzik polynomial of `pokeballGraph` for full compactified external momentum
entering at vertex `0`. -/
theorem barredV_pokeballGraph_fullExternalMomentum {Dnc d : ℕ} (Llen : Fin d → ℝ)
    (P : EuclideanSpace ℝ (Fin Dnc)) (np₀ : Fin d → ℤ) {t : Fin 7 → ℝ}
    (ht : t ∈ unitCube 7) :
    barredV pokeballGraph
        (fullExternalMomentum Llen ![P, 0, 0, 0, 0] (fun α ↦ ![np₀ α, 0, 0, 0, 0])) t =
      (‖P‖ ^ 2 + ∑ α : Fin d, (matsubaraFreq (Llen α) (np₀ α)) ^ 2) *
        (let u := unitSectorCoord 7 t
         (u 0 + u 1) * (u 2 + u 3) * (u 4 + u 5) * (u 6 + u 7) +
          u 0 * u 1 * (u 2 + u 3) * (u 6 + u 7) +
          (u 0 + u 1) * u 2 * u 3 * (u 6 + u 7) +
          (u 0 + u 1) * (u 2 + u 3) * u 6 * u 7) := by
  have hfull :
      fullExternalMomentum Llen ![P, 0, 0, 0, 0] (fun α ↦ ![np₀ α, 0, 0, 0, 0]) =
        ![fullExternalMomentum Llen ![P, 0, 0, 0, 0] (fun α ↦ ![np₀ α, 0, 0, 0, 0]) 0,
          0, 0, 0, 0] := by
    ext v μ
    fin_cases v
    · rfl
    all_goals rcases μ with μ | α <;> simp [fullExternalMomentum_def]
  rw [barredV_def, hfull, symanzikV_pokeballGraph (unitSectorCoord_pos 7 (mem_unitCube.mp ht)),
    norm_sq_fullExternalMomentum]
  simp only [Matrix.cons_val_zero]

end Pokeball

end Papers.arxiv_2105_14425

end
