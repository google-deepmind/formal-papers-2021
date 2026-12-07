module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Erich Cavalcanti, "Feynman Amplitudes in Periodically Compactified Spaces -- Spin 0",
arXiv:2105.14425 (v2), https://arxiv.org/abs/2105.14425, DOI: 10.1103/PhysRevD.104.085019.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2105_14425.ExamplesFishBall
public import Papers.arxiv_2105_14425.NearRedDimSectorized

import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.FinCases
import Papers.arxiv_2105_14425.JacobiTheta
import Papers.arxiv_2105_14425.ParametricRepresentation
import Papers.arxiv_2105_14425.SymanzikTwoTrees

/-!
# Two-Loop Ball-1 Diagram Example, Positive-Orthant Integrability, and Joint Non-Vacuity

Explicit Symanzik polynomials `U` and `V`, loop quadratic matrix `M`, adjugate matrix `A`, loop
linear vector `B`, sectorized `(s, t)` / barred representations, multi-loop positive-orthant
integrability, unconditional sectorized amplitude specializations, and concrete joint non-vacuity
theorems for the first two-loop 1PI propagator diagram (`ball1Graph`, `n = 3, L = 2, m = 4`) and
`fishGraph` in periodically compactified `g φ³` theory (`arXiv:2105.14425v2`, Section 5), proved
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2105_14425.ball1Graph`,
  `Papers.arxiv_2105_14425.isTrailingSpanningTree_ball1Graph`,
  `Papers.arxiv_2105_14425.spanningTreeFinset_ball1Graph_nonempty`,
  `Papers.arxiv_2105_14425.ball1Graph_connected`
- `Papers.arxiv_2105_14425.loopMatrix_ball1Graph`,
  `Papers.arxiv_2105_14425.adjugateLoopMatrix_ball1Graph`,
  `Papers.arxiv_2105_14425.loopLinearVec_ball1Graph`,
  `Papers.arxiv_2105_14425.symanzikU_ball1Graph`,
  `Papers.arxiv_2105_14425.symanzikUTree_ball1Graph`,
  `Papers.arxiv_2105_14425.symanzikV_ball1Graph`,
  `Papers.arxiv_2105_14425.symanzikVTree_ball1Graph`
- `Papers.arxiv_2105_14425.symanzikUTree_ball1Graph_sectorCoord`,
  `Papers.arxiv_2105_14425.symanzikU_ball1Graph_sectorCoord`,
  `Papers.arxiv_2105_14425.symanzikVTree_ball1Graph_sectorCoord`,
  `Papers.arxiv_2105_14425.symanzikV_ball1Graph_sectorCoord`,
  `Papers.arxiv_2105_14425.loopMatrix_ball1Graph_sectorCoord`,
  `Papers.arxiv_2105_14425.adjugateLoopMatrix_ball1Graph_sectorCoord`,
  `Papers.arxiv_2105_14425.loopLinearVec_ball1Graph_sectorCoord`,
  `Papers.arxiv_2105_14425.barredU_ball1Graph`,
  `Papers.arxiv_2105_14425.barredV_ball1Graph`,
  `Papers.arxiv_2105_14425.barredM_ball1Graph`,
  `Papers.arxiv_2105_14425.barredA_ball1Graph`,
  `Papers.arxiv_2105_14425.barredBtilde_ball1Graph`,
  `Papers.arxiv_2105_14425.barredV_ball1Graph_fullExternalMomentum`
- `Papers.arxiv_2105_14425.integrableOn_compactifiedSimplifiedIntegrand_ball1Graph`,
  `Papers.arxiv_2105_14425.nearBulkAmplitude_ball1Graph_eq_integral_angular`,
  `Papers.arxiv_2105_14425.withDeltasAmplitude_ball1Graph_eq_integral_nearBulkAngularIntegrand`,
  `Papers.arxiv_2105_14425.compactifiedSimplifiedAmplitude_ball1Graph_eq_nearRedDim`
- `Papers.arxiv_2105_14425.fishGraph_nearBulk_joint_nonvacuity`,
  `Papers.arxiv_2105_14425.ball1Graph_nearBulk_joint_nonvacuity`

## Source correspondence

`CompactifiedParametricRepresentation.tex` (`arXiv:2105.14425v2`),
Section 5 (``, lines 709–749):
- First two-loop 1PI diagram (``, ``, Eqs. 720–747): `ball1Graph`,
  its `u`-coordinate and `(s, t)`-sectorized / barred identities, positive-orthant integrability,
  and unconditional amplitude representations.

## Formalization Notes

In ``:
- Eq. (722) for `V / Q^2` in `(s, t)` coordinates has typos in the inner polynomial factor; the
  exact identity is proved in `symanzikV_ball1Graph_sectorCoord`.
- Eq. (730) for `M` and Eq. (738) for `A` in `(s, t)` coordinates omit factors of `t_1` on diagonal
  `t_2` terms; the exact matrices are proved in `loopMatrix_ball1Graph_sectorCoord` and
  `adjugateLoopMatrix_ball1Graph_sectorCoord`.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Set
open scoped BigOperators ENNReal Graph RealInnerProductSpace Topology

namespace Papers.arxiv_2105_14425

/-! ### 1. Two-Loop Ball-1 Diagram (`ball1Graph`, `n = 3, L = 2, m = 4`) -/

section Ball1

/-- Oriented multigraph for the first two-loop 1PI propagator diagram (`n = 3, L = 2`) on four
vertices (`0` left, `1` top, `2` bottom, `3` right reference) and five internal edges
(`0: 0 → 1`, `1: 1 → 3`, `2: 3 → 2`, `3: 2 → 0`, `4: 1 → 2`). -/
def ball1Graph : DirectedMultigraph (Fin 4) (Fin 5) where
  src := ![0, 1, 3, 2, 1]
  tgt := ![1, 3, 2, 0, 2]

/-- Definitional expansion of `Papers.arxiv_2105_14425.ball1Graph`. -/
theorem ball1Graph_def :
    ball1Graph = ⟨![0, 1, 3, 2, 1], ![1, 3, 2, 0, 2]⟩ := by rfl

/-- Source vertex map of `Papers.arxiv_2105_14425.ball1Graph`. -/
@[simp, grind =]
theorem ball1Graph_src (i : Fin 5) :
    ball1Graph.src i = (![0, 1, 3, 2, 1] : Fin 5 → Fin 4) i := by rfl

/-- Target vertex map of `Papers.arxiv_2105_14425.ball1Graph`. -/
@[simp, grind =]
theorem ball1Graph_tgt (i : Fin 5) :
    ball1Graph.tgt i = (![1, 3, 2, 0, 2] : Fin 5 → Fin 4) i := by rfl

private def ball1TreeInv : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of ![![-1, -1, -1], ![-1, 0, 0], ![0, 1, 0]]

private lemma ball1TreeInv_mul_treeIncidence :
    ball1TreeInv * treeIncidence ball1Graph = 1 := by
  decide

/-- The trailing three edges `{2, 3, 4}` (`u_3, u_4, u_5`) form a spanning tree of
`ball1Graph`. -/
theorem isTrailingSpanningTree_ball1Graph : IsTrailingSpanningTree ball1Graph :=
  isTrailingSpanningTree_of_treeIncidence_det_ne_zero ball1Graph
    (det_ne_zero_of_left_inv_int ball1TreeInv_mul_treeIncidence)

/-- `ball1Graph` admits at least one spanning 1-tree. -/
theorem spanningTreeFinset_ball1Graph_nonempty :
    (spanningTreeFinset ball1Graph).Nonempty :=
  spanningTreeFinset_nonempty_of_trailing isTrailingSpanningTree_ball1Graph

/-- The underlying undirected multigraph of `ball1Graph` is connected. -/
theorem ball1Graph_connected : ball1Graph.toGraph.Connected :=
  connected_of_trailing isTrailingSpanningTree_ball1Graph

private lemma treeIncidenceReal_ball1Graph_inv :
    (treeIncidenceReal ball1Graph)⁻¹ =
      Matrix.of ![![(-1 : ℝ), -1, -1], ![-1, 0, 0], ![0, 1, 0]] := by
  rw [treeIncidenceReal_inv_of_left_inv ball1Graph isTrailingSpanningTree_ball1Graph
    ball1TreeInv ball1TreeInv_mul_treeIncidence]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ball1TreeInv]

private lemma loopCycleMatrix_ball1Graph :
    loopCycleMatrix ball1Graph =
      Matrix.of ![![(0 : ℝ), -1], ![-1, 0], ![-1, 1]] := by
  rw [loopCycleMatrix_def, treeIncidenceReal_ball1Graph_inv]
  ext v₀ ℓ
  fin_cases v₀ <;> fin_cases ℓ <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, loopIncidenceReal_apply, incidenceMatrix_apply]

/-- Loop-eliminated `2 × 2` Todorov matrix `M(u)` of `ball1Graph` (Eq. 725). -/
theorem loopMatrix_ball1Graph (u : Fin 5 → ℝ) :
    loopMatrix ball1Graph u =
      Matrix.of ![![u 0 + u 3 + u 4, -u 4], ![-u 4, u 1 + u 2 + u 4]] := by
  ext ℓ₁ ℓ₂
  rw [loopMatrix_apply, loopCycleMatrix_ball1Graph]
  fin_cases ℓ₁ <;> fin_cases ℓ₂ <;> simp [Fin.sum_univ_three] <;> ring

/-- Classical `2 × 2` adjugate loop matrix `A(u)` of `ball1Graph` (Eq. 733). -/
theorem adjugateLoopMatrix_ball1Graph (u : Fin 5 → ℝ) :
    adjugateLoopMatrix ball1Graph u =
      Matrix.of ![![u 1 + u 2 + u 4, u 4], ![u 4, u 0 + u 3 + u 4]] := by
  rw [adjugateLoopMatrix_def, loopMatrix_ball1Graph]
  ext ℓ₁ ℓ₂
  fin_cases ℓ₁ <;> fin_cases ℓ₂ <;> simp [Matrix.adjugate_fin_two]

/-- Loop linear vector `B(u, ![ω, 0, 0]) = ![u 3 * ω, u 2 * ω]` of `ball1Graph` (Eq. 741). -/
theorem loopLinearVec_ball1Graph (u : Fin 5 → ℝ) (ω : ℝ) :
    loopLinearVec ball1Graph u ![ω, 0, 0] = ![u 3 * ω, u 2 * ω] := by
  ext ℓ
  rw [loopLinearVec_apply, loopCycleMatrix_ball1Graph, treeIncidenceReal_ball1Graph_inv]
  fin_cases ℓ <;> simp [Fin.sum_univ_three, Matrix.mulVec, dotProduct]

/-- First Symanzik polynomial `U(u) = u_5 u_{1234} + u_{14} u_{23}` of `ball1Graph` for nonzero
Schwinger parameters (Eq. 720). -/
theorem symanzikU_ball1Graph {u : Fin 5 → ℝ} (hu : ∀ i, u i ≠ 0) :
    symanzikU ball1Graph u = u 4 * (u 0 + u 1 + u 2 + u 3) + (u 0 + u 3) * (u 1 + u 2) := by
  rw [symanzikU_eq_det_loopMatrix ball1Graph isTrailingSpanningTree_ball1Graph hu,
    loopMatrix_ball1Graph, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Spanning 1-tree first Symanzik polynomial `symanzikUTree ball1Graph u` for all `u`
(Eq. 720). -/
theorem symanzikUTree_ball1Graph (u : Fin 5 → ℝ) :
    symanzikUTree ball1Graph u = u 4 * (u 0 + u 1 + u 2 + u 3) + (u 0 + u 3) * (u 1 + u 2) := by
  refine eq_of_isCoordAffineFn_of_pos
    (F₂ := fun v : Fin 5 → ℝ ↦ v 4 * (v 0 + v 1 + v 2 + v 3) + (v 0 + v 3) * (v 1 + v 2))
    (isCoordAffineFn_symanzikUTree ball1Graph)
    (isCoordAffineFn_of_eq fun v i x ↦ by fin_cases i <;> simp <;> ring)
    (fun v hv ↦ ?_) u
  rw [← symanzikU_eq_symanzikUTree ball1Graph fun i ↦ (hv i).ne',
    symanzikU_ball1Graph fun i ↦ (hv i).ne']

private lemma symanzikV_ball1Graph_unit {u : Fin 5 → ℝ} (hu : ∀ i, 0 < u i) :
    symanzikV ball1Graph u (fun v : Fin 3 ↦ if v = 0 then (1 : ℝ) else 0) =
      u 4 * (u 0 + u 1) * (u 2 + u 3) + (u 0 + u 1) * u 2 * u 3 + u 0 * u 1 * (u 2 + u 3) := by
  have he0 : (fun v : Fin 3 ↦ if v = 0 then (1 : ℝ) else 0) = ![1, 0, 0] := by
    ext v
    fin_cases v <;> rfl
  rw [he0, symanzikV_eq_symanzikU_mul_treeQuadForm_sub ball1Graph
    isTrailingSpanningTree_ball1Graph hu,
    symanzikU_ball1Graph fun i ↦ (hu i).ne', loopLinearVec_ball1Graph,
    adjugateLoopMatrix_ball1Graph, treeQuadForm_apply, treeIncidenceReal_ball1Graph_inv]
  simp [Fin.sum_univ_three, Matrix.mulVec, dotProduct]
  ring

/-- Second Symanzik polynomial
`V(![Q, 0, 0]; u) = ‖Q‖² (u_5 u_{12} u_{34} + u_{12} u_3 u_4 + u_1 u_2 u_{34})` of `ball1Graph`
for strictly positive Schwinger parameters (Eq. 721). -/
theorem symanzikV_ball1Graph {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : Fin 5 → ℝ} (hu : ∀ i, 0 < u i) (Q : E) :
    symanzikV ball1Graph u ![Q, 0, 0] =
      ‖Q‖ ^ 2 *
        (u 4 * (u 0 + u 1) * (u 2 + u 3) + (u 0 + u 1) * u 2 * u 3 +
          u 0 * u 1 * (u 2 + u 3)) := by
  rw [symanzikV_single_source ball1Graph u Q ![Q, 0, 0] rfl
    (fun v hv ↦ by fin_cases v <;> simp_all), symanzikV_ball1Graph_unit hu]

/-- Spanning 2-tree second Symanzik polynomial `symanzikVTree ball1Graph u ![Q, 0, 0]` for all
`u` (Eq. 721). -/
theorem symanzikVTree_ball1Graph {E : Type*} [NormedAddCommGroup E]
    (u : Fin 5 → ℝ) (Q : E) :
    symanzikVTree ball1Graph u ![Q, 0, 0] =
      ‖Q‖ ^ 2 *
        (u 4 * (u 0 + u 1) * (u 2 + u 3) + (u 0 + u 1) * u 2 * u 3 +
          u 0 * u 1 * (u 2 + u 3)) := by
  rw [symanzikVTree_single_source ball1Graph u Q ![Q, 0, 0] rfl
    (fun v hv ↦ by fin_cases v <;> simp_all)]
  congr 1
  refine eq_of_isCoordAffineFn_of_pos
    (F₂ := fun v : Fin 5 → ℝ ↦
      v 4 * (v 0 + v 1) * (v 2 + v 3) + (v 0 + v 1) * v 2 * v 3 + v 0 * v 1 * (v 2 + v 3))
    (isCoordAffineFn_symanzikVTree ball1Graph (fun v : Fin 3 ↦ if v = 0 then (1 : ℝ) else 0))
    (isCoordAffineFn_of_eq fun v i x ↦ by fin_cases i <;> simp <;> ring)
    (fun v hv ↦ ?_) u
  rw [← symanzikV_eq_symanzikVTree ball1Graph spanningTreeFinset_ball1Graph_nonempty hv,
    symanzikV_ball1Graph_unit hv]

private lemma sectorCoord_four_ball1 (s : ℝ) (t : Fin 4 → ℝ) :
    sectorCoord 4 s t 0 = s * t 0 * t 1 * t 2 * t 3 ∧
      sectorCoord 4 s t 1 = s * t 0 * t 1 * t 2 * (1 - t 3) ∧
      sectorCoord 4 s t 2 = s * t 0 * t 1 * (1 - t 2) ∧
      sectorCoord 4 s t 3 = s * t 0 * (1 - t 1) ∧
      sectorCoord 4 s t 4 = s * (1 - t 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [sectorCoord_succ, sectorCoord_zero, Fin.snoc]

/-- Sectorized first Symanzik polynomial `symanzikUTree ball1Graph (sectorCoord 4 s t)` matching
Eq. (720) verbatim for all `(s, t)`. -/
theorem symanzikUTree_ball1Graph_sectorCoord (s : ℝ) (t : Fin 4 → ℝ) :
    symanzikUTree ball1Graph (sectorCoord 4 s t) =
      s ^ 2 * (t 0 * (1 - t 0 + t 0 * t 1 * (1 - t 2 * t 3 - t 1 * (1 - t 2 * t 3) ^ 2))) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := sectorCoord_four_ball1 s t
  rw [symanzikUTree_ball1Graph, h0, h1, h2, h3, h4]
  ring

/-- Sectorized first Symanzik polynomial `symanzikU ball1Graph (sectorCoord 4 s t)` on
`(0, ∞) × (0, 1)^4` matching Eq. (720) verbatim. -/
theorem symanzikU_ball1Graph_sectorCoord {s : ℝ} (hs : 0 < s) {t : Fin 4 → ℝ}
    (ht : t ∈ unitCube 4) :
    symanzikU ball1Graph (sectorCoord 4 s t) =
      s ^ 2 * (t 0 * (1 - t 0 + t 0 * t 1 * (1 - t 2 * t 3 - t 1 * (1 - t 2 * t 3) ^ 2))) := by
  rw [symanzikU_eq_symanzikUTree ball1Graph
    fun i ↦ (sectorCoord_pos 4 hs (mem_unitCube.mp ht) i).ne',
    symanzikUTree_ball1Graph_sectorCoord]

/-- Exact sectorized second Symanzik polynomial
`symanzikVTree ball1Graph (sectorCoord 4 s t) ![Q, 0, 0]` for all `(s, t)` (repairing Eq. 722). -/
theorem symanzikVTree_ball1Graph_sectorCoord {E : Type*} [NormedAddCommGroup E]
    (s : ℝ) (t : Fin 4 → ℝ) (Q : E) :
    symanzikVTree ball1Graph (sectorCoord 4 s t) ![Q, 0, 0] =
      ‖Q‖ ^ 2 *
        (s ^ 3 * (t 0 ^ 2 * t 1 * t 2 *
          ((1 - t 0) * (1 - t 1 * t 2) + t 0 * t 1 * (1 - t 1) * (1 - t 2) +
            t 0 * t 1 * t 2 * t 3 * (1 - t 3) * (1 - t 1 * t 2)))) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := sectorCoord_four_ball1 s t
  rw [symanzikVTree_ball1Graph, h0, h1, h2, h3, h4]
  ring

/-- Exact sectorized second Symanzik polynomial
`symanzikV ball1Graph (sectorCoord 4 s t) ![Q, 0, 0]` on `(0, ∞) × (0, 1)^4`
(repairing Eq. 722). -/
theorem symanzikV_ball1Graph_sectorCoord {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {s : ℝ} (hs : 0 < s) {t : Fin 4 → ℝ} (ht : t ∈ unitCube 4)
    (Q : E) :
    symanzikV ball1Graph (sectorCoord 4 s t) ![Q, 0, 0] =
      ‖Q‖ ^ 2 *
        (s ^ 3 * (t 0 ^ 2 * t 1 * t 2 *
          ((1 - t 0) * (1 - t 1 * t 2) + t 0 * t 1 * (1 - t 1) * (1 - t 2) +
            t 0 * t 1 * t 2 * t 3 * (1 - t 3) * (1 - t 1 * t 2)))) := by
  rw [symanzikV_eq_symanzikVTree ball1Graph spanningTreeFinset_ball1Graph_nonempty
    (sectorCoord_pos 4 hs (mem_unitCube.mp ht)), symanzikVTree_ball1Graph_sectorCoord]

/-- Exact sectorized loop matrix `M(u(s, t))` of `ball1Graph` (repairing Eq. 730). -/
theorem loopMatrix_ball1Graph_sectorCoord (s : ℝ) (t : Fin 4 → ℝ) :
    loopMatrix ball1Graph (sectorCoord 4 s t) =
      s • Matrix.of
        ![![1 - t 0 * t 1 + t 0 * t 1 * t 2 * t 3, -1 + t 0],
          ![-1 + t 0, 1 - t 0 + t 0 * t 1 * (1 - t 2 * t 3)]] := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := sectorCoord_four_ball1 s t
  rw [loopMatrix_ball1Graph, h0, h1, h2, h3, h4]
  ext ℓ₁ ℓ₂
  fin_cases ℓ₁ <;> fin_cases ℓ₂ <;> simp <;> ring

/-- Exact sectorized adjugate loop matrix `A(u(s, t))` of `ball1Graph` (repairing Eq. 738). -/
theorem adjugateLoopMatrix_ball1Graph_sectorCoord (s : ℝ) (t : Fin 4 → ℝ) :
    adjugateLoopMatrix ball1Graph (sectorCoord 4 s t) =
      s • Matrix.of
        ![![1 - t 0 + t 0 * t 1 * (1 - t 2 * t 3), 1 - t 0],
          ![1 - t 0, 1 - t 0 * t 1 + t 0 * t 1 * t 2 * t 3]] := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := sectorCoord_four_ball1 s t
  rw [adjugateLoopMatrix_ball1Graph, h0, h1, h2, h3, h4]
  ext ℓ₁ ℓ₂
  fin_cases ℓ₁ <;> fin_cases ℓ₂ <;> simp <;> ring

/-- Sectorized loop linear vector `B(u(s, t), ![ω, 0, 0])` of `ball1Graph` matching Eq. (744)
verbatim. -/
theorem loopLinearVec_ball1Graph_sectorCoord (s : ℝ) (t : Fin 4 → ℝ) (ω : ℝ) :
    loopLinearVec ball1Graph (sectorCoord 4 s t) ![ω, 0, 0] =
      ![s * t 0 * ω * (1 - t 1), s * t 0 * ω * (t 1 * (1 - t 2))] := by
  obtain ⟨_, _, h2, h3, _⟩ := sectorCoord_four_ball1 s t
  rw [loopLinearVec_ball1Graph, h2, h3]
  ext ℓ
  fin_cases ℓ <;> simp <;> ring

/-- Barred first Symanzik polynomial `barredU ball1Graph t` on `(0, 1)^4` (Eq. 720). -/
theorem barredU_ball1Graph {t : Fin 4 → ℝ} (ht : t ∈ unitCube 4) :
    barredU ball1Graph t =
      t 0 * (1 - t 0 + t 0 * t 1 * (1 - t 2 * t 3 - t 1 * (1 - t 2 * t 3) ^ 2)) := by
  rw [barredU_def, unitSectorCoord_def, symanzikU_ball1Graph_sectorCoord zero_lt_one ht]
  ring

/-- Barred second Symanzik polynomial `barredV ball1Graph ![Q, 0, 0] t` on `(0, 1)^4`
(repairing Eq. 722). -/
theorem barredV_ball1Graph {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Q : E) {t : Fin 4 → ℝ} (ht : t ∈ unitCube 4) :
    barredV ball1Graph ![Q, 0, 0] t =
      ‖Q‖ ^ 2 *
        (t 0 ^ 2 * t 1 * t 2 *
          ((1 - t 0) * (1 - t 1 * t 2) + t 0 * t 1 * (1 - t 1) * (1 - t 2) +
            t 0 * t 1 * t 2 * t 3 * (1 - t 3) * (1 - t 1 * t 2))) := by
  rw [barredV_def, unitSectorCoord_def, symanzikV_ball1Graph_sectorCoord zero_lt_one ht Q]
  ring

/-- Barred loop matrix `barredM (rfl : 2 + 3 = 4 + 1) ball1Graph t` (repairing Eq. 730). -/
theorem barredM_ball1Graph (t : Fin 4 → ℝ) :
    barredM (rfl : 2 + 3 = 4 + 1) ball1Graph t =
      Matrix.of
        ![![1 - t 0 * t 1 + t 0 * t 1 * t 2 * t 3, -1 + t 0],
          ![-1 + t 0, 1 - t 0 + t 0 * t 1 * (1 - t 2 * t 3)]] := by
  rw [barredM_def]
  change loopMatrix ball1Graph (sectorCoord 4 1 t) = _
  rw [loopMatrix_ball1Graph_sectorCoord, one_smul]

/-- Barred adjugate loop matrix `barredA (rfl : 2 + 3 = 4 + 1) ball1Graph t`
(repairing Eq. 738). -/
theorem barredA_ball1Graph (t : Fin 4 → ℝ) :
    barredA (rfl : 2 + 3 = 4 + 1) ball1Graph t =
      Matrix.of
        ![![1 - t 0 + t 0 * t 1 * (1 - t 2 * t 3), 1 - t 0],
          ![1 - t 0, 1 - t 0 * t 1 + t 0 * t 1 * t 2 * t 3]] := by
  rw [barredA_def]
  change adjugateLoopMatrix ball1Graph (sectorCoord 4 1 t) = _
  rw [adjugateLoopMatrix_ball1Graph_sectorCoord, one_smul]

/-- Barred loop linear vector `barredBtilde (rfl : 2 + 3 = 4 + 1) ball1Graph ![np₀, 0, 0] t`
matching Eq. (744) verbatim. -/
theorem barredBtilde_ball1Graph (np₀ : ℤ) (t : Fin 4 → ℝ) :
    barredBtilde (rfl : 2 + 3 = 4 + 1) ball1Graph ![np₀, 0, 0] t =
      ![t 0 * (np₀ : ℝ) * (1 - t 1), t 0 * (np₀ : ℝ) * (t 1 * (1 - t 2))] := by
  have hnp : (fun v : Fin 3 ↦ ((![np₀, 0, 0] : Fin 3 → ℤ) v : ℝ)) = ![(np₀ : ℝ), 0, 0] := by
    ext v
    fin_cases v <;> simp
  rw [barredBtilde_def]
  change loopLinearVec ball1Graph (unitSectorCoord 4 t) (fun v : Fin 3 ↦
      ((![np₀, 0, 0] : Fin 3 → ℤ) v : ℝ)) = _
  rw [show (fun v : Fin 3 ↦ ((![np₀, 0, 0] : Fin 3 → ℤ) v : ℝ)) = ![(np₀ : ℝ), 0, 0] from hnp,
    unitSectorCoord_def, loopLinearVec_ball1Graph_sectorCoord]
  ext ℓ
  fin_cases ℓ <;> simp

/-- Barred second Symanzik polynomial of `ball1Graph` for full compactified external momentum
entering at vertex `0`. -/
theorem barredV_ball1Graph_fullExternalMomentum {Dnc d : ℕ} (Llen : Fin d → ℝ)
    (P : EuclideanSpace ℝ (Fin Dnc)) (np₀ : Fin d → ℤ) {t : Fin 4 → ℝ}
    (ht : t ∈ unitCube 4) :
    barredV ball1Graph
        (fullExternalMomentum Llen ![P, 0, 0] (fun α ↦ ![np₀ α, 0, 0])) t =
      (‖P‖ ^ 2 + ∑ α : Fin d, (matsubaraFreq (Llen α) (np₀ α)) ^ 2) *
        (t 0 ^ 2 * t 1 * t 2 *
          ((1 - t 0) * (1 - t 1 * t 2) + t 0 * t 1 * (1 - t 1) * (1 - t 2) +
            t 0 * t 1 * t 2 * t 3 * (1 - t 3) * (1 - t 1 * t 2))) := by
  have hfull :
      fullExternalMomentum Llen ![P, 0, 0] (fun α ↦ ![np₀ α, 0, 0]) =
        ![fullExternalMomentum Llen ![P, 0, 0] (fun α ↦ ![np₀ α, 0, 0]) 0, 0, 0] := by
    ext v μ
    fin_cases v
    · rfl
    · rcases μ with μ | α <;> simp [fullExternalMomentum_def]
    · rcases μ with μ | α <;> simp [fullExternalMomentum_def]
  rw [barredV_def, unitSectorCoord_def, hfull,
    symanzikV_ball1Graph_sectorCoord zero_lt_one ht, norm_sq_fullExternalMomentum]
  simp only [Matrix.cons_val_zero]
  ring

/-! ### 2. Multi-Loop Positive-Orthant Integrability and Unconditional Amplitude Formulas -/

private lemma summable_exp_neg_mul_sub_sq {c : ℝ} (hc : 0 < c) (x : ℝ) :
    Summable fun k : ℤ ↦ Real.exp (-c * ((k : ℝ) - x) ^ 2) := by
  let Y : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
  have hY : Y.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i; fin_cases j; rfl, fun v hv ↦ ?_⟩
    have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (by ext i; fin_cases i; exact h0)
    have hsq : 0 < (v 0) ^ 2 := sq_pos_of_ne_zero hv0
    have hdot : dotProduct v (Y *ᵥ v) = (v 0) ^ 2 := by
      simp [Y, dotProduct, Matrix.mulVec]
      ring
    rw [star_trivial, hdot]
    exact hsq
  have ht : 0 < c / Real.pi := div_pos hc Real.pi_pos
  let e : ℤ ≃ (Fin 1 → ℤ) := (Equiv.funUnique (Fin 1) ℤ).symm
  rw [← e.symm.summable_iff]
  refine (summable_cexp_neg_quadraticForm hY ht (fun _ ↦ -x) 0).norm.congr fun a ↦ ?_
  rw [Complex.norm_exp]
  congr 1
  have hdot : dotProduct (fun i : Fin 1 ↦ (a i : ℝ) + (-x))
      (Y *ᵥ fun i : Fin 1 ↦ (a i : ℝ) + (-x)) = ((a 0 : ℝ) - x) ^ 2 := by
    simp [Y, dotProduct, Matrix.mulVec]
    ring
  simp only [zero_dotProduct, Complex.ofReal_zero, mul_zero, add_zero, hdot]
  have he0 : e.symm a = a 0 := rfl
  rw [he0, show (-Real.pi * ((c / Real.pi : ℝ) : ℂ) * (((a 0 : ℝ) - x) ^ 2 : ℝ)) =
      ((-c * ((a 0 : ℝ) - x) ^ 2 : ℝ) : ℂ) by
    push_cast; field_simp [Real.pi_ne_zero], Complex.ofReal_re]

/-- **Multi-Loop Positive-Orthant Integrability of `ball1Graph`**: for massive propagators
(`∀ i, 0 < mass i`), positive compactification radii (`∀ α, 0 < Llen α`), and total dimension
`((Dnc + d : ℕ) : ℝ) / 2 < 2` (in particular for `Dnc + d = 3`, e.g. `Dnc = 1, d = 2` or
`Dnc = 2, d = 1`), `compactifiedSimplifiedIntegrand` of `ball1Graph` is integrable on
`posOrthant 5` for all external momenta `p` and Matsubara mode numbers `np`. -/
theorem integrableOn_compactifiedSimplifiedIntegrand_ball1Graph (Dnc : ℕ) {d : ℕ} (C_G : ℝ)
    {mass : Fin 5 → ℝ} (hmass : ∀ i, 0 < mass i) {Llen : Fin d → ℝ} (hLlen : ∀ α, 0 < Llen α)
    (p : Fin 3 → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin 3 → ℤ)
    (hD : ((Dnc + d : ℕ) : ℝ) / 2 < 2) :
    IntegrableOn (compactifiedSimplifiedIntegrand Dnc C_G ball1Graph mass Llen p np)
      (posOrthant 5) := by
  let r₁ : ℝ := (Dnc : ℝ) / 2
  let r₂ : ℝ := ((Dnc + d : ℕ) : ℝ) / 2
  have hr₁_lt : r₁ < 2 := by
    have hle : (Dnc : ℝ) ≤ ((Dnc + d : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right Dnc d
    dsimp only [r₁, r₂] at *
    linarith
  have hν₁ : 0 < 1 - r₁ / 2 := by linarith
  have hν₂ : 0 < 1 - r₂ / 2 := by dsimp only [r₂]; linarith
  let K : ℝ := |C_G| / (4 * Real.pi) ^ ((Dnc : ℝ) * (2 : ℝ) / 2) *
    (∏ α : Fin d, (1 / (Llen α) ^ 2) *
      (thetaBoundConst * max 1 ((4 * Real.pi ^ 2 / (Llen α) ^ 2) ^ (-(1 : ℝ) / 2))) ^ 2) *
    (4 : ℝ) ^ d
  have hK_nn : 0 ≤ K := by
    dsimp only [K]
    refine mul_nonneg (mul_nonneg (by positivity) ?_) (by positivity)
    exact Finset.prod_nonneg fun α _ ↦ mul_nonneg (by positivity) (sq_nonneg _)
  let fPair : ℝ → ℝ → ℝ → ℝ := fun r m x ↦ x ^ ((1 - r / 2) - 1) * Real.exp (-m ^ 2 * x)
  let maj : ℝ → ℝ → (Fin 5 → ℝ) → ℝ := fun a b u ↦
    ∏ i : Fin 5,
      (![fPair a (mass 0) (u 0), fPair b (mass 1) (u 1), fPair b (mass 2) (u 2),
        fPair a (mass 3) (u 3), Real.exp (-(mass 4) ^ 2 * u 4)] : Fin 5 → ℝ) i
  have hmaj_pair_int : ∀ {a b : ℝ}, 0 < 1 - a / 2 → 0 < 1 - b / 2 →
      IntegrableOn (maj a b) (posOrthant 5) := by
    intro a b ha hb
    let g : Fin 5 → ℝ → ℝ := fun i x ↦
      if i = 0 then fPair a (mass 0) x
      else if i = 1 then fPair b (mass 1) x
      else if i = 2 then fPair b (mass 2) x
      else if i = 3 then fPair a (mass 3) x
      else Real.exp (-(mass 4) ^ 2 * x)
    have hg_int : ∀ i : Fin 5, IntegrableOn (g i) (Ioi 0) := by
      intro i
      fin_cases i
      · exact integrableOn_Ioi_rpow_sub_one_mul_exp_neg ha (sq_pos_of_pos (hmass 0))
      · exact integrableOn_Ioi_rpow_sub_one_mul_exp_neg hb (sq_pos_of_pos (hmass 1))
      · exact integrableOn_Ioi_rpow_sub_one_mul_exp_neg hb (sq_pos_of_pos (hmass 2))
      · exact integrableOn_Ioi_rpow_sub_one_mul_exp_neg ha (sq_pos_of_pos (hmass 3))
      · refine (integrableOn_Ioi_rpow_sub_one_mul_exp_neg zero_lt_one
          (sq_pos_of_pos (hmass 4))).congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
        simp [g]
    refine (integrableOn_posOrthant_fin_prod g hg_int).congr_fun (fun u _ ↦ ?_)
      (measurableSet_posOrthant 5)
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    fin_cases i <;> rfl
  let M_tot : (Fin 5 → ℝ) → ℝ := fun u ↦
    K * ((2 : ℝ) ^ (-r₁) * (2 : ℝ) ^ (-r₁) * maj r₁ r₁ u +
      (2 : ℝ) ^ (-r₁) * (2 : ℝ) ^ (-r₂) * maj r₁ r₂ u +
      (2 : ℝ) ^ (-r₂) * (2 : ℝ) ^ (-r₁) * maj r₂ r₁ u +
      (2 : ℝ) ^ (-r₂) * (2 : ℝ) ^ (-r₂) * maj r₂ r₂ u)
  have hM_int : IntegrableOn M_tot (posOrthant 5) :=
    (((((hmaj_pair_int hν₁ hν₁).const_mul _).add
      ((hmaj_pair_int hν₁ hν₂).const_mul _)).add
      ((hmaj_pair_int hν₂ hν₁).const_mul _)).add
      ((hmaj_pair_int hν₂ hν₂).const_mul _)).const_mul K
  refine Integrable.mono' hM_int
    (aestronglyMeasurable_compactifiedSimplified Dnc C_G ball1Graph
      isTrailingSpanningTree_ball1Graph mass hLlen p np) ?_
  filter_upwards [ae_restrict_mem (measurableSet_posOrthant 5)] with u hu
  have hu_pos : ∀ i, 0 < u i := mem_posOrthant.mp hu
  let A₀₃ : ℝ := u 0 + u 3
  let A₁₂ : ℝ := u 1 + u 2
  have hA₀₃_pos : 0 < A₀₃ := add_pos (hu_pos 0) (hu_pos 3)
  have hA₁₂_pos : 0 < A₁₂ := add_pos (hu_pos 1) (hu_pos 2)
  have hU_eq : symanzikU ball1Graph u = u 4 * (u 0 + u 1 + u 2 + u 3) + A₀₃ * A₁₂ :=
    symanzikU_ball1Graph fun i ↦ (hu_pos i).ne'
  have hU_ge : A₀₃ * A₁₂ ≤ symanzikU ball1Graph u := by
    rw [hU_eq]
    have h4 : 0 ≤ u 4 * (u 0 + u 1 + u 2 + u 3) :=
      mul_nonneg (hu_pos 4).le (by linarith [hu_pos 0, hu_pos 1, hu_pos 2, hu_pos 3])
    linarith
  have hU_pos : 0 < symanzikU ball1Graph u := lt_of_lt_of_le (mul_pos hA₀₃_pos hA₁₂_pos) hU_ge
  have hV_nn : 0 ≤ symanzikV ball1Graph u (fullExternalMomentum Llen p np) := by
    rw [symanzikV_eq_symanzikVTree ball1Graph spanningTreeFinset_ball1Graph_nonempty hu_pos,
      symanzikVTree_def]
    exact Finset.sum_nonneg fun S _ ↦
      mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun i _ ↦ (hu_pos i).le)
  have hexpV_le : Real.exp (-(symanzikV ball1Graph u (fullExternalMomentum Llen p np) /
      symanzikU ball1Graph u)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg hV_nn hU_pos.le))
  have hU_rpow_le : (symanzikU ball1Graph u) ^ (-r₁) ≤ A₀₃ ^ (-r₁) * A₁₂ ^ (-r₁) := by
    rw [← Real.mul_rpow hA₀₃_pos.le hA₁₂_pos.le, Real.rpow_neg hU_pos.le,
      Real.rpow_neg (mul_pos hA₀₃_pos hA₁₂_pos).le]
    exact inv_anti₀ (Real.rpow_pos_of_pos (mul_pos hA₀₃_pos hA₁₂_pos) r₁)
      (Real.rpow_le_rpow (mul_pos hA₀₃_pos hA₁₂_pos).le hU_ge (by positivity : 0 ≤ r₁))
  let e2 : (Fin 2 → ℤ) ≃ ℤ × ℤ :=
    { toFun := fun w ↦ (w 0, w 1)
      invFun := fun q ↦ ![q.1, q.2]
      left_inv := fun w ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun _ ↦ rfl }
  have htheta_α : ∀ α : Fin d,
      (1 / (Llen α) ^ 2) *
        (∑' w : Fin 2 → ℤ,
          Real.exp (-(4 * Real.pi ^ 2 / (Llen α) ^ 2) *
            dotProduct
              (fun ℓ ↦ (w ℓ : ℝ) -
                ((loopMatrix ball1Graph u)⁻¹ *ᵥ
                  loopLinearVec ball1Graph u (fun v ↦ (np α v : ℝ))) ℓ)
              (loopMatrix ball1Graph u *ᵥ
                fun ℓ ↦ (w ℓ : ℝ) -
                  ((loopMatrix ball1Graph u)⁻¹ *ᵥ
                    loopLinearVec ball1Graph u (fun v ↦ (np α v : ℝ))) ℓ))) ≤
        ((1 / (Llen α) ^ 2) *
          (thetaBoundConst * max 1 ((4 * Real.pi ^ 2 / (Llen α) ^ 2) ^ (-(1 : ℝ) / 2))) ^ 2) *
          ((1 + A₀₃ ^ (-(1 : ℝ) / 2)) * (1 + A₁₂ ^ (-(1 : ℝ) / 2))) := by
    intro α
    let cα : ℝ := 4 * Real.pi ^ 2 / (Llen α) ^ 2
    have hcα : 0 < cα := by have := hLlen α; positivity
    let x : Fin 2 → ℝ :=
      (loopMatrix ball1Graph u)⁻¹ *ᵥ loopLinearVec ball1Graph u (fun v ↦ (np α v : ℝ))
    have hquad_ge : ∀ w : Fin 2 → ℤ,
        A₀₃ * ((w 0 : ℝ) - x 0) ^ 2 + A₁₂ * ((w 1 : ℝ) - x 1) ^ 2 ≤
          dotProduct (fun ℓ ↦ (w ℓ : ℝ) - x ℓ)
            (loopMatrix ball1Graph u *ᵥ fun ℓ ↦ (w ℓ : ℝ) - x ℓ) := by
      intro w
      rw [loopMatrix_ball1Graph]
      have hid :
          dotProduct (fun ℓ : Fin 2 ↦ (w ℓ : ℝ) - x ℓ)
            (Matrix.of ![![u 0 + u 3 + u 4, -u 4], ![-u 4, u 1 + u 2 + u 4]] *ᵥ
              fun ℓ : Fin 2 ↦ (w ℓ : ℝ) - x ℓ) =
          A₀₃ * ((w 0 : ℝ) - x 0) ^ 2 + A₁₂ * ((w 1 : ℝ) - x 1) ^ 2 +
            u 4 * (((w 0 : ℝ) - x 0) - ((w 1 : ℝ) - x 1)) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, A₀₃, A₁₂]
        ring
      rw [hid]
      nlinarith [hu_pos 4, sq_nonneg (((w 0 : ℝ) - x 0) - ((w 1 : ℝ) - x 1))]
    let f₀ : ℤ → ℝ := fun k ↦ Real.exp (-(cα * A₀₃) * ((k : ℝ) - x 0) ^ 2)
    let f₁ : ℤ → ℝ := fun k ↦ Real.exp (-(cα * A₁₂) * ((k : ℝ) - x 1) ^ 2)
    have hs₀ : Summable f₀ := summable_exp_neg_mul_sub_sq (mul_pos hcα hA₀₃_pos) (x 0)
    have hs₁ : Summable f₁ := summable_exp_neg_mul_sub_sq (mul_pos hcα hA₁₂_pos) (x 1)
    have hf₀_norm : Summable fun k ↦ ‖f₀ k‖ :=
      hs₀.congr fun k ↦ (Real.norm_of_nonneg (Real.exp_pos _).le).symm
    have hf₁_norm : Summable fun k ↦ ‖f₁ k‖ :=
      hs₁.congr fun k ↦ (Real.norm_of_nonneg (Real.exp_pos _).le).symm
    have hprod_sum : Summable fun q : ℤ × ℤ ↦ f₀ q.1 * f₁ q.2 :=
      summable_mul_of_summable_norm hf₀_norm hf₁_norm
    have hw_sum : Summable fun w : Fin 2 → ℤ ↦
        Real.exp (-cα * dotProduct (fun ℓ ↦ (w ℓ : ℝ) - x ℓ)
          (loopMatrix ball1Graph u *ᵥ fun ℓ ↦ (w ℓ : ℝ) - x ℓ)) :=
      summable_compactifiedLoopSum ball1Graph hu (hLlen α) (np α)
    have hterm_le : ∀ w : Fin 2 → ℤ,
        Real.exp (-cα * dotProduct (fun ℓ ↦ (w ℓ : ℝ) - x ℓ)
          (loopMatrix ball1Graph u *ᵥ fun ℓ ↦ (w ℓ : ℝ) - x ℓ)) ≤
          f₀ (e2 w).1 * f₁ (e2 w).2 := by
      intro w
      dsimp only [f₀, f₁]
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hq := mul_le_mul_of_nonneg_left (hquad_ge w) hcα.le
      change _ ≤ -(cα * A₀₃) * ((w 0 : ℝ) - x 0) ^ 2 + -(cα * A₁₂) * ((w 1 : ℝ) - x 1) ^ 2
      linarith
    have hsum_le :
        (∑' w : Fin 2 → ℤ,
          Real.exp (-cα * dotProduct (fun ℓ ↦ (w ℓ : ℝ) - x ℓ)
            (loopMatrix ball1Graph u *ᵥ fun ℓ ↦ (w ℓ : ℝ) - x ℓ))) ≤
          (∑' k : ℤ, f₀ k) * (∑' k : ℤ, f₁ k) := by
      calc (∑' w : Fin 2 → ℤ, _)
          ≤ ∑' w : Fin 2 → ℤ, f₀ (e2 w).1 * f₁ (e2 w).2 :=
            hw_sum.tsum_le_tsum hterm_le (e2.summable_iff.mpr hprod_sum)
        _ = ∑' q : ℤ × ℤ, f₀ q.1 * f₁ q.2 := e2.tsum_eq (fun q ↦ f₀ q.1 * f₁ q.2)
        _ = (∑' k : ℤ, f₀ k) * (∑' k : ℤ, f₁ k) :=
            (tsum_mul_tsum_of_summable_norm hf₀_norm hf₁_norm).symm
    have h1d_bound : ∀ {A : ℝ}, 0 < A → ∀ y : ℝ,
        (∑' k : ℤ, Real.exp (-(cα * A) * ((k : ℝ) - y) ^ 2)) ≤
          (thetaBoundConst * max 1 (cα ^ (-(1 : ℝ) / 2))) * (1 + A ^ (-(1 : ℝ) / 2)) := by
      intro A hA y
      have h1d := tsum_exp_neg_mul_sub_sq_le_bound (mul_pos hcα hA) y
      rw [Real.mul_rpow hcα.le hA.le] at h1d
      have hm1 : 1 ≤ max 1 (cα ^ (-(1 : ℝ) / 2)) := le_max_left _ _
      have hm2 : cα ^ (-(1 : ℝ) / 2) ≤ max 1 (cα ^ (-(1 : ℝ) / 2)) := le_max_right _ _
      have hA_nn : 0 ≤ A ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg hA.le _
      have hC_nn : 0 ≤ thetaBoundConst := thetaBoundConst_pos.le
      calc (∑' k : ℤ, Real.exp (-(cα * A) * ((k : ℝ) - y) ^ 2))
          ≤ thetaBoundConst * (1 + cα ^ (-(1 : ℝ) / 2) * A ^ (-(1 : ℝ) / 2)) := h1d
        _ ≤ thetaBoundConst * (max 1 (cα ^ (-(1 : ℝ) / 2)) +
              max 1 (cα ^ (-(1 : ℝ) / 2)) * A ^ (-(1 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left (add_le_add hm1 (mul_le_mul_of_nonneg_right hm2 hA_nn)) hC_nn
        _ = (thetaBoundConst * max 1 (cα ^ (-(1 : ℝ) / 2))) * (1 + A ^ (-(1 : ℝ) / 2)) := by
            ring
    have hb0 := h1d_bound hA₀₃_pos (x 0)
    have hb1 := h1d_bound hA₁₂_pos (x 1)
    have hprod_b : (∑' k : ℤ, f₀ k) * (∑' k : ℤ, f₁ k) ≤
        (thetaBoundConst * max 1 (cα ^ (-(1 : ℝ) / 2))) ^ 2 *
          ((1 + A₀₃ ^ (-(1 : ℝ) / 2)) * (1 + A₁₂ ^ (-(1 : ℝ) / 2))) := by
      have hnn0 : 0 ≤ ∑' k : ℤ, f₀ k := tsum_nonneg fun _ ↦ (Real.exp_pos _).le
      have hnn1 : 0 ≤ (thetaBoundConst * max 1 (cα ^ (-(1 : ℝ) / 2))) *
          (1 + A₁₂ ^ (-(1 : ℝ) / 2)) :=
        mul_nonneg (mul_nonneg thetaBoundConst_pos.le (le_max_of_le_left zero_le_one))
          (add_nonneg zero_le_one (Real.rpow_nonneg hA₁₂_pos.le _))
      calc (∑' k : ℤ, f₀ k) * (∑' k : ℤ, f₁ k)
          ≤ ((thetaBoundConst * max 1 (cα ^ (-(1 : ℝ) / 2))) * (1 + A₀₃ ^ (-(1 : ℝ) / 2))) *
              ((thetaBoundConst * max 1 (cα ^ (-(1 : ℝ) / 2))) * (1 + A₁₂ ^ (-(1 : ℝ) / 2))) :=
            mul_le_mul hb0 hb1 (tsum_nonneg fun _ ↦ (Real.exp_pos _).le)
              (le_trans hnn0 hb0)
        _ = _ := by ring
    have hinv_nn : 0 ≤ 1 / (Llen α) ^ 2 := by positivity
    calc (1 / (Llen α) ^ 2) * (∑' w : Fin 2 → ℤ, _)
        ≤ (1 / (Llen α) ^ 2) * ((∑' k : ℤ, f₀ k) * (∑' k : ℤ, f₁ k)) :=
          mul_le_mul_of_nonneg_left hsum_le hinv_nn
      _ ≤ (1 / (Llen α) ^ 2) *
            ((thetaBoundConst * max 1 (cα ^ (-(1 : ℝ) / 2))) ^ 2 *
              ((1 + A₀₃ ^ (-(1 : ℝ) / 2)) * (1 + A₁₂ ^ (-(1 : ℝ) / 2)))) :=
          mul_le_mul_of_nonneg_left hprod_b hinv_nn
      _ = _ := by ring
  have hprod_le :
      (∏ α : Fin d,
        (1 / (Llen α) ^ 2) *
          ∑' w : Fin 2 → ℤ,
            Real.exp (-(4 * Real.pi ^ 2 / (Llen α) ^ 2) *
              dotProduct
                (fun ℓ ↦ (w ℓ : ℝ) -
                  ((loopMatrix ball1Graph u)⁻¹ *ᵥ
                    loopLinearVec ball1Graph u (fun v ↦ (np α v : ℝ))) ℓ)
                (loopMatrix ball1Graph u *ᵥ
                  fun ℓ ↦ (w ℓ : ℝ) -
                    ((loopMatrix ball1Graph u)⁻¹ *ᵥ
                      loopLinearVec ball1Graph u (fun v ↦ (np α v : ℝ))) ℓ))) ≤
        (∏ α : Fin d, (1 / (Llen α) ^ 2) *
          (thetaBoundConst * max 1 ((4 * Real.pi ^ 2 / (Llen α) ^ 2) ^ (-(1 : ℝ) / 2))) ^ 2) *
          ((4 : ℝ) ^ d * ((1 + A₀₃ ^ (-(d : ℝ) / 2)) * (1 + A₁₂ ^ (-(d : ℝ) / 2)))) := by
    have h1 :
        (∏ α : Fin d,
          (1 / (Llen α) ^ 2) *
            ∑' w : Fin 2 → ℤ,
              Real.exp (-(4 * Real.pi ^ 2 / (Llen α) ^ 2) *
                dotProduct
                  (fun ℓ ↦ (w ℓ : ℝ) -
                    ((loopMatrix ball1Graph u)⁻¹ *ᵥ
                      loopLinearVec ball1Graph u (fun v ↦ (np α v : ℝ))) ℓ)
                  (loopMatrix ball1Graph u *ᵥ
                    fun ℓ ↦ (w ℓ : ℝ) -
                      ((loopMatrix ball1Graph u)⁻¹ *ᵥ
                        loopLinearVec ball1Graph u (fun v ↦ (np α v : ℝ))) ℓ))) ≤
          ∏ α : Fin d,
            ((1 / (Llen α) ^ 2) *
              (thetaBoundConst * max 1 ((4 * Real.pi ^ 2 / (Llen α) ^ 2) ^ (-(1 : ℝ) / 2))) ^ 2) *
              ((1 + A₀₃ ^ (-(1 : ℝ) / 2)) * (1 + A₁₂ ^ (-(1 : ℝ) / 2))) :=
      Finset.prod_le_prod₀
        (fun α _ ↦ mul_nonneg (one_div_nonneg.mpr (sq_nonneg (Llen α)))
          (tsum_nonneg fun _ ↦ (Real.exp_pos _).le))
        fun α _ ↦ htheta_α α
    have hsplit_prod :
        (∏ α : Fin d,
          ((1 / (Llen α) ^ 2) *
            (thetaBoundConst * max 1 ((4 * Real.pi ^ 2 / (Llen α) ^ 2) ^ (-(1 : ℝ) / 2))) ^ 2) *
            ((1 + A₀₃ ^ (-(1 : ℝ) / 2)) * (1 + A₁₂ ^ (-(1 : ℝ) / 2)))) =
          (∏ α : Fin d, (1 / (Llen α) ^ 2) *
            (thetaBoundConst * max 1 ((4 * Real.pi ^ 2 / (Llen α) ^ 2) ^ (-(1 : ℝ) / 2))) ^ 2) *
            ((1 + A₀₃ ^ (-(1 : ℝ) / 2)) ^ d * (1 + A₁₂ ^ (-(1 : ℝ) / 2)) ^ d) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
    rw [hsplit_prod] at h1
    have hpow₀₃ : (A₀₃ ^ (-(1 : ℝ) / 2)) ^ d = A₀₃ ^ (-(d : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hA₀₃_pos.le]
      congr 1; ring
    have hpow₁₂ : (A₁₂ ^ (-(1 : ℝ) / 2)) ^ d = A₁₂ ^ (-(d : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hA₁₂_pos.le]
      congr 1; ring
    have hb₀₃ := one_add_pow_le_two_pow_mul_self (d := d)
      (Real.rpow_nonneg hA₀₃_pos.le (-(1 : ℝ) / 2))
    have hb₁₂ := one_add_pow_le_two_pow_mul_self (d := d)
      (Real.rpow_nonneg hA₁₂_pos.le (-(1 : ℝ) / 2))
    rw [hpow₀₃] at hb₀₃
    rw [hpow₁₂] at hb₁₂
    have hprod_2 : (1 + A₀₃ ^ (-(1 : ℝ) / 2)) ^ d * (1 + A₁₂ ^ (-(1 : ℝ) / 2)) ^ d ≤
        (4 : ℝ) ^ d * ((1 + A₀₃ ^ (-(d : ℝ) / 2)) * (1 + A₁₂ ^ (-(d : ℝ) / 2))) := by
      have hm := mul_le_mul hb₀₃ hb₁₂ (pow_nonneg (by positivity) d) (by positivity)
      refine hm.trans_eq ?_
      rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
      ring
    refine h1.trans (mul_le_mul_of_nonneg_left hprod_2 ?_)
    exact Finset.prod_nonneg fun α _ ↦ mul_nonneg (by positivity) (sq_nonneg _)
  rw [compactifiedSimplifiedIntegrand_def, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
    abs_of_pos (div_pos (Real.exp_pos _) (by positivity)),
    abs_of_pos (div_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hU_pos _)),
    abs_of_nonneg (Finset.prod_nonneg fun α _ ↦
      mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ (Real.exp_pos _).le))]
  have hdiv_U :
      Real.exp (-(symanzikV ball1Graph u (fullExternalMomentum Llen p np) /
        symanzikU ball1Graph u)) / (symanzikU ball1Graph u) ^ r₁ ≤
        A₀₃ ^ (-r₁) * A₁₂ ^ (-r₁) := by
    have h1 : Real.exp (-(symanzikV ball1Graph u (fullExternalMomentum Llen p np) /
        symanzikU ball1Graph u)) / (symanzikU ball1Graph u) ^ r₁ ≤
        (symanzikU ball1Graph u) ^ (-r₁) := by
      rw [Real.rpow_neg hU_pos.le, div_eq_mul_inv]
      exact mul_le_of_le_one_left (by positivity) hexpV_le
    exact h1.trans hU_rpow_le
  have hexp_prod : Real.exp (- ∑ i : Fin 5, u i * (mass i) ^ 2) =
      Real.exp (-(mass 0) ^ 2 * u 0) * Real.exp (-(mass 1) ^ 2 * u 1) *
        Real.exp (-(mass 2) ^ 2 * u 2) * Real.exp (-(mass 3) ^ 2 * u 3) *
        Real.exp (-(mass 4) ^ 2 * u 4) := by
    rw [Fin.sum_univ_five, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have hpair_bound : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      A₀₃ ^ (-a) * A₁₂ ^ (-b) * Real.exp (- ∑ i : Fin 5, u i * (mass i) ^ 2) ≤
        (2 : ℝ) ^ (-a) * (2 : ℝ) ^ (-b) * maj a b u := by
    intro a b ha hb
    have ha03 := add_rpow_neg_le_mul_rpow_half (hu_pos 0) (hu_pos 3) ha
    have hb12 := add_rpow_neg_le_mul_rpow_half (hu_pos 1) (hu_pos 2) hb
    have hmul := mul_le_mul ha03 hb12 (Real.rpow_nonneg hA₁₂_pos.le _)
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _)
        (Real.rpow_nonneg (hu_pos 0).le _)) (Real.rpow_nonneg (hu_pos 3).le _))
    have hmul' := mul_le_mul_of_nonneg_right hmul
      (Real.exp_pos (- ∑ i : Fin 5, u i * (mass i) ^ 2)).le
    refine hmul'.trans (le_of_eq ?_)
    dsimp only [maj, fPair, A₀₃, A₁₂]
    rw [Fin.prod_univ_five]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hexp_prod, show (1 - a / 2) - 1 = -a / 2 by ring,
      show (1 - b / 2) - 1 = -b / 2 by ring]
    ring
  have hr₁_nn : 0 ≤ r₁ := by positivity
  have hr₂_nn : 0 ≤ r₂ := by positivity
  have hr_add₀₃ : A₀₃ ^ (-r₁) * A₀₃ ^ (-(d : ℝ) / 2) = A₀₃ ^ (-r₂) := by
    rw [← Real.rpow_add hA₀₃_pos]
    congr 1; dsimp only [r₁, r₂]; push_cast; ring
  have hr_add₁₂ : A₁₂ ^ (-r₁) * A₁₂ ^ (-(d : ℝ) / 2) = A₁₂ ^ (-r₂) := by
    rw [← Real.rpow_add hA₁₂_pos]
    congr 1; dsimp only [r₁, r₂]; push_cast; ring
  have hexpand :
      (A₀₃ ^ (-r₁) * A₁₂ ^ (-r₁)) *
          ((1 + A₀₃ ^ (-(d : ℝ) / 2)) * (1 + A₁₂ ^ (-(d : ℝ) / 2))) =
        A₀₃ ^ (-r₁) * A₁₂ ^ (-r₁) + A₀₃ ^ (-r₁) * A₁₂ ^ (-r₂) +
          A₀₃ ^ (-r₂) * A₁₂ ^ (-r₁) + A₀₃ ^ (-r₂) * A₁₂ ^ (-r₂) := by
    calc (A₀₃ ^ (-r₁) * A₁₂ ^ (-r₁)) *
          ((1 + A₀₃ ^ (-(d : ℝ) / 2)) * (1 + A₁₂ ^ (-(d : ℝ) / 2)))
        = (A₀₃ ^ (-r₁) + A₀₃ ^ (-r₁) * A₀₃ ^ (-(d : ℝ) / 2)) *
            (A₁₂ ^ (-r₁) + A₁₂ ^ (-r₁) * A₁₂ ^ (-(d : ℝ) / 2)) := by ring
      _ = (A₀₃ ^ (-r₁) + A₀₃ ^ (-r₂)) * (A₁₂ ^ (-r₁) + A₁₂ ^ (-r₂)) := by
            rw [hr_add₀₃, hr_add₁₂]
      _ = _ := by ring
  have hstep1 :
      |C_G| * (Real.exp (- ∑ i : Fin 5, u i * (mass i) ^ 2) /
          (4 * Real.pi) ^ ((Dnc : ℝ) * (2 : ℝ) / 2)) *
        (Real.exp (-(symanzikV ball1Graph u (fullExternalMomentum Llen p np) /
            symanzikU ball1Graph u)) /
          (symanzikU ball1Graph u) ^ r₁) ≤
        (|C_G| / (4 * Real.pi) ^ ((Dnc : ℝ) * (2 : ℝ) / 2)) *
          Real.exp (- ∑ i : Fin 5, u i * (mass i) ^ 2) * (A₀₃ ^ (-r₁) * A₁₂ ^ (-r₁)) := by
    have hc0 : 0 ≤ |C_G| * (Real.exp (- ∑ i : Fin 5, u i * (mass i) ^ 2) /
        (4 * Real.pi) ^ ((Dnc : ℝ) * (2 : ℝ) / 2)) := by positivity
    calc _ ≤ |C_G| * (Real.exp (- ∑ i : Fin 5, u i * (mass i) ^ 2) /
            (4 * Real.pi) ^ ((Dnc : ℝ) * (2 : ℝ) / 2)) * (A₀₃ ^ (-r₁) * A₁₂ ^ (-r₁)) :=
          mul_le_mul_of_nonneg_left hdiv_U hc0
      _ = _ := by ring
  have hstep2 := mul_le_mul hstep1 hprod_le
    (Finset.prod_nonneg fun α _ ↦
      mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ (Real.exp_pos _).le))
    (by positivity)
  have hmain_eq :
      (|C_G| / (4 * Real.pi) ^ ((Dnc : ℝ) * (2 : ℝ) / 2)) *
          Real.exp (- ∑ i : Fin 5, u i * (mass i) ^ 2) * (A₀₃ ^ (-r₁) * A₁₂ ^ (-r₁)) *
          ((∏ α : Fin d, (1 / (Llen α) ^ 2) *
            (thetaBoundConst * max 1 ((4 * Real.pi ^ 2 / (Llen α) ^ 2) ^ (-(1 : ℝ) / 2))) ^ 2) *
            ((4 : ℝ) ^ d * ((1 + A₀₃ ^ (-(d : ℝ) / 2)) * (1 + A₁₂ ^ (-(d : ℝ) / 2))))) =
        K * (A₀₃ ^ (-r₁) * A₁₂ ^ (-r₁) * Real.exp (- ∑ i : Fin 5, u i * (mass i) ^ 2) +
          A₀₃ ^ (-r₁) * A₁₂ ^ (-r₂) * Real.exp (- ∑ i : Fin 5, u i * (mass i) ^ 2) +
          A₀₃ ^ (-r₂) * A₁₂ ^ (-r₁) * Real.exp (- ∑ i : Fin 5, u i * (mass i) ^ 2) +
          A₀₃ ^ (-r₂) * A₁₂ ^ (-r₂) * Real.exp (- ∑ i : Fin 5, u i * (mass i) ^ 2)) := by
    calc _ = K * ((A₀₃ ^ (-r₁) * A₁₂ ^ (-r₁)) *
            ((1 + A₀₃ ^ (-(d : ℝ) / 2)) * (1 + A₁₂ ^ (-(d : ℝ) / 2)))) *
            Real.exp (- ∑ i : Fin 5, u i * (mass i) ^ 2) := by
          dsimp only [K]; ring
      _ = K * (A₀₃ ^ (-r₁) * A₁₂ ^ (-r₁) + A₀₃ ^ (-r₁) * A₁₂ ^ (-r₂) +
            A₀₃ ^ (-r₂) * A₁₂ ^ (-r₁) + A₀₃ ^ (-r₂) * A₁₂ ^ (-r₂)) *
            Real.exp (- ∑ i : Fin 5, u i * (mass i) ^ 2) := by rw [hexpand]
      _ = _ := by ring
  rw [hmain_eq] at hstep2
  have hb11 := hpair_bound hr₁_nn hr₁_nn
  have hb12' := hpair_bound hr₁_nn hr₂_nn
  have hb21 := hpair_bound hr₂_nn hr₁_nn
  have hb22 := hpair_bound hr₂_nn hr₂_nn
  have hsum4 :
      A₀₃ ^ (-r₁) * A₁₂ ^ (-r₁) * Real.exp (- ∑ i : Fin 5, u i * (mass i) ^ 2) +
        A₀₃ ^ (-r₁) * A₁₂ ^ (-r₂) * Real.exp (- ∑ i : Fin 5, u i * (mass i) ^ 2) +
        A₀₃ ^ (-r₂) * A₁₂ ^ (-r₁) * Real.exp (- ∑ i : Fin 5, u i * (mass i) ^ 2) +
        A₀₃ ^ (-r₂) * A₁₂ ^ (-r₂) * Real.exp (- ∑ i : Fin 5, u i * (mass i) ^ 2) ≤
      (2 : ℝ) ^ (-r₁) * (2 : ℝ) ^ (-r₁) * maj r₁ r₁ u +
        (2 : ℝ) ^ (-r₁) * (2 : ℝ) ^ (-r₂) * maj r₁ r₂ u +
        (2 : ℝ) ^ (-r₂) * (2 : ℝ) ^ (-r₁) * maj r₂ r₁ u +
        (2 : ℝ) ^ (-r₂) * (2 : ℝ) ^ (-r₂) * maj r₂ r₂ u := by
    linarith
  have hfinal := hstep2.trans (mul_le_mul_of_nonneg_left hsum4 hK_nn)
  simpa [r₁, Nat.cast_ofNat] using hfinal

/-- **Unconditional Ball-1 Near-Bulk Sectorized Representation**: for massive propagators
(`∀ i, 0 < mass i`), positive compactification radii (`∀ α, 0 < Llen α`), and
`((Dnc + d : ℕ) : ℝ) / 2 < 2`, `nearBulkAmplitude` of `ball1Graph` equals the unit-cube
`unitCube 4` angular integral of `nearBulkAngularIntegrand`. -/
theorem nearBulkAmplitude_ball1Graph_eq_integral_angular (Dnc : ℕ) {d : ℕ} (C_G : ℝ)
    {mass : Fin 5 → ℝ} (hmass : ∀ i, 0 < mass i) {Llen : Fin d → ℝ} (hLlen : ∀ α, 0 < Llen α)
    (p : Fin 3 → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin 3 → ℤ)
    (hD : ((Dnc + d : ℕ) : ℝ) / 2 < 2) :
    nearBulkAmplitude Dnc C_G ball1Graph mass Llen p np =
      ∫ t in unitCube 4,
        nearBulkAngularIntegrand Dnc (rfl : 2 + 3 = 4 + 1) C_G ball1Graph mass Llen p np t := by
  have hν : ((Dnc + d : ℕ) : ℝ) * ((2 : ℕ) : ℝ) / 2 < ((4 : ℕ) + 1 : ℝ) := by
    have hD' : (Dnc : ℝ) + (d : ℝ) < 4 := by push_cast at hD; linarith
    norm_num
    linarith
  exact nearBulkAmplitude_eq_integral_angular Dnc (rfl : 2 + 3 = 4 + 1) C_G ball1Graph
    isTrailingSpanningTree_ball1Graph hmass hLlen p np hν
    (integrableOn_compactifiedSimplifiedIntegrand_ball1Graph Dnc C_G hmass hLlen p np hD)

/-- **Unconditional Ball-1 Kronecker-Delta to Near-Bulk Sectorized Representation**: under the
same hypotheses as `nearBulkAmplitude_ball1Graph_eq_integral_angular`,
`(withDeltasAmplitude ... : ℂ)` equals the unit-cube `unitCube 4` angular integral of
`nearBulkAngularIntegrand`. -/
theorem withDeltasAmplitude_ball1Graph_eq_integral_nearBulkAngularIntegrand (Dnc : ℕ) {d : ℕ}
    (C_G : ℝ) {mass : Fin 5 → ℝ} (hmass : ∀ i, 0 < mass i) {Llen : Fin d → ℝ}
    (hLlen : ∀ α, 0 < Llen α) (p : Fin 3 → EuclideanSpace ℝ (Fin Dnc))
    (np : Fin d → Fin 3 → ℤ) (hD : ((Dnc + d : ℕ) : ℝ) / 2 < 2) :
    (withDeltasAmplitude Dnc C_G ball1Graph mass Llen p np : ℂ) =
      ∫ t in unitCube 4,
        nearBulkAngularIntegrand Dnc (rfl : 2 + 3 = 4 + 1) C_G ball1Graph mass Llen p np t := by
  rw [withDeltasAmplitude_eq_simplified Dnc C_G ball1Graph isTrailingSpanningTree_ball1Graph
    mass p np hLlen,
    compactifiedSimplifiedAmplitude_eq_nearBulkAmplitude Dnc C_G ball1Graph
      isTrailingSpanningTree_ball1Graph mass hLlen p np,
    nearBulkAmplitude_ball1Graph_eq_integral_angular Dnc C_G hmass hLlen p np hD]

/-- **Unconditional Ball-1 Near-Dimensional-Reduction Sectorized Representation**: for massive
propagators (`∀ i, 0 < mass i`), positive compactification radii (`∀ α, 0 < Llen α`), and
`((Dnc + d : ℕ) : ℝ) / 2 < 2`, `compactifiedSimplifiedAmplitude` of `ball1Graph` equals the
unit-cube `unitCube 4` angular integral of `nearRedDimAngularIntegrand`. -/
theorem compactifiedSimplifiedAmplitude_ball1Graph_eq_nearRedDim
    (Dnc : ℕ) {d : ℕ} (C_G : ℝ) {mass : Fin 5 → ℝ} (hmass : ∀ i, 0 < mass i)
    {Llen : Fin d → ℝ} (hLlen : ∀ α, 0 < Llen α)
    (p : Fin 3 → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin 3 → ℤ)
    (hD : ((Dnc + d : ℕ) : ℝ) / 2 < 2) :
    compactifiedSimplifiedAmplitude Dnc C_G ball1Graph mass Llen p np =
      ∫ t in unitCube 4,
        nearRedDimAngularIntegrand Dnc (rfl : 2 + 3 = 4 + 1) C_G ball1Graph mass Llen p np t := by
  have hν : ((Dnc + d : ℕ) : ℝ) * ((2 : ℕ) : ℝ) / 2 < ((4 : ℕ) + 1 : ℝ) := by
    have hD' : (Dnc : ℝ) + (d : ℝ) < 4 := by push_cast at hD; linarith
    norm_num
    linarith
  exact compactifiedSimplifiedAmplitude_eq_integral_nearRedDimAngularIntegrand Dnc
    (rfl : 2 + 3 = 4 + 1) C_G ball1Graph isTrailingSpanningTree_ball1Graph hmass hLlen p np hν
    (integrableOn_compactifiedSimplifiedIntegrand_ball1Graph Dnc C_G hmass hLlen p np hD)

/-! ### 3. Joint Intended-Domain Non-Vacuity Witnesses -/

/-- Joint intended-domain non-vacuity check for `fishGraph` at `Dnc = 1, d = 2` with distinct
radii `Llen = ![1, 2]`, distinct masses `mass = ![1, 2]`, and nonzero external momentum `(p₀, np)`,
exhibiting simultaneous satisfiability of all hypotheses and conclusions of
`integrableOn_compactifiedSimplifiedIntegrand_fishGraph` and `nearBulkAmplitude_fishGraph_eq`. -/
theorem fishGraph_nearBulk_joint_nonvacuity :
    let mass : Fin 2 → ℝ := ![1, 2]
    let Llen : Fin 2 → ℝ := ![1, 2]
    let p₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let np : Fin 2 → Fin 1 → ℤ := ![fun _ ↦ 1, fun _ ↦ -1]
    (∀ i, 0 < mass i) ∧ (∀ α, 0 < Llen α) ∧ (((1 + 2 : ℕ) : ℝ) / 2 < 2) ∧
      IsTrailingSpanningTree fishGraph ∧
      IntegrableOn (compactifiedSimplifiedIntegrand 1 1 fishGraph mass Llen ![p₀] np)
        (posOrthant 2) ∧
      nearBulkAmplitude 1 1 fishGraph mass Llen ![p₀] np =
        (1 : ℂ) *
          (∫ t in Ioo (0 : ℝ) 1,
            (((Real.Gamma (2 - ((1 + 2 : ℕ) : ℝ) / 2) /
                (4 * Real.pi) ^ (((1 + 2 : ℕ) : ℝ) / 2)) *
              (1 / (barredMassSq mass (fun _ ↦ t) +
                  ‖fullExternalMomentum Llen ![p₀] np 0‖ ^ 2 * (t * (1 - t))) ^
                (2 - ((1 + 2 : ℕ) : ℝ) / 2)) : ℝ) : ℂ)) +
        ((2 * (1 : ℝ) / (4 * Real.pi) ^ (((1 + 2 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
          (∫ t in Ioo (0 : ℝ) 1,
            ∑' n : {n : Fin 2 → ℤ // n ≠ 0},
              Complex.exp (2 * Real.pi * Complex.I *
                  ∑ α : Fin 2, (((1 - t) * (n.1 α : ℝ) * (np α 0 : ℝ) : ℝ) : ℂ)) *
                ((((∑ α : Fin 2, (Llen α) ^ 2 * (n.1 α : ℝ) ^ 2) /
                    (4 * (barredMassSq mass (fun _ ↦ t) +
                      ‖fullExternalMomentum Llen ![p₀] np 0‖ ^ 2 * (t * (1 - t))))) ^
                    ((2 - ((1 + 2 : ℕ) : ℝ) / 2) / 2) *
                  Real.besselK (2 - ((1 + 2 : ℕ) : ℝ) / 2)
                    (Real.sqrt (∑ α : Fin 2, (Llen α) ^ 2 * (n.1 α : ℝ) ^ 2) *
                      Real.sqrt (barredMassSq mass (fun _ ↦ t) +
                        ‖fullExternalMomentum Llen ![p₀] np 0‖ ^ 2 *
                          (t * (1 - t)))) : ℝ) : ℂ)) := by
  intro mass Llen p₀ np
  have hmass : ∀ i, 0 < mass i := fun i ↦ by fin_cases i <;> norm_num [mass]
  have hLlen : ∀ α, 0 < Llen α := fun α ↦ by fin_cases α <;> norm_num [Llen]
  have hD : ((1 + 2 : ℕ) : ℝ) / 2 < 2 := by norm_num
  refine ⟨hmass, hLlen, hD, isTrailingSpanningTree_fishGraph,
    integrableOn_compactifiedSimplifiedIntegrand_fishGraph 1 1 hmass hLlen ![p₀] np hD,
    nearBulkAmplitude_fishGraph_eq 1 1 hmass hLlen p₀ np hD⟩

/-- Joint intended-domain non-vacuity check for `ball1Graph` at `Dnc = 1, d = 2` with distinct
radii `Llen = ![1, 2]`, non-constant masses `mass = ![1, 2, 1, 3, 2]`, and nonzero external
momentum `(p, np)`, exhibiting simultaneous satisfiability of all hypotheses and conclusions of
`integrableOn_compactifiedSimplifiedIntegrand_ball1Graph` and
`nearBulkAmplitude_ball1Graph_eq_integral_angular`. -/
theorem ball1Graph_nearBulk_joint_nonvacuity :
    let mass : Fin 5 → ℝ := ![1, 2, 1, 3, 2]
    let Llen : Fin 2 → ℝ := ![1, 2]
    let p : Fin 3 → EuclideanSpace ℝ (Fin 1) := ![WithLp.toLp 2 ![1], 0, 0]
    let np : Fin 2 → Fin 3 → ℤ := ![![1, 0, 0], ![-1, 0, 0]]
    (∀ i, 0 < mass i) ∧ (∀ α, 0 < Llen α) ∧ (((1 + 2 : ℕ) : ℝ) / 2 < 2) ∧
      IsTrailingSpanningTree ball1Graph ∧
      IntegrableOn (compactifiedSimplifiedIntegrand 1 1 ball1Graph mass Llen p np)
        (posOrthant 5) ∧
      nearBulkAmplitude 1 1 ball1Graph mass Llen p np =
        ∫ t in unitCube 4,
          nearBulkAngularIntegrand 1 (rfl : 2 + 3 = 4 + 1) 1 ball1Graph mass Llen p np t := by
  intro mass Llen p np
  have hmass : ∀ i, 0 < mass i := fun i ↦ by fin_cases i <;> norm_num [mass]
  have hLlen : ∀ α, 0 < Llen α := fun α ↦ by fin_cases α <;> norm_num [Llen]
  have hD : ((1 + 2 : ℕ) : ℝ) / 2 < 2 := by norm_num
  refine ⟨hmass, hLlen, hD, isTrailingSpanningTree_ball1Graph,
    integrableOn_compactifiedSimplifiedIntegrand_ball1Graph 1 1 hmass hLlen p np hD,
    nearBulkAmplitude_ball1Graph_eq_integral_angular 1 1 hmass hLlen p np hD⟩

end Ball1

end Papers.arxiv_2105_14425

end
