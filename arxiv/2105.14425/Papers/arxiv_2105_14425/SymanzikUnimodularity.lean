module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Erich Cavalcanti, "Feynman Amplitudes in Periodically Compactified Spaces -- Spin 0",
arXiv:2105.14425 (v2), https://arxiv.org/abs/2105.14425, DOI: 10.1103/PhysRevD.104.085019.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.Graph.Tree
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2105_14425.Defs

/-!
# Vertex-Shift Invariance, Total Unimodularity, and Positivity of Feynman Matrices

Algebraic and combinatorial foundations for the reduced Laplacian and loop-eliminated Todorov
matrix (`arXiv:2105.14425v2`, Section 2):

1. **Vertex-shift invariance and Laplacian quadratic form**: factoring out the reference vertex
   `Fin.last n` using incidence column-sum zero (`shiftedVertex`, `sum_incidenceMatrix_smul`,
   `sum_inner_shiftedVertex`, `sum_norm_sq_div_eq_reducedLaplacian`).
2. **Spanning-tree total unimodularity and determinant dichotomy**: via walk-flow telescoping over
   `ℤ` (`walkFlow`, `sum_walkFlow_mul_incidence`), every `n × n` incidence submatrix has squared
   determinant `1` on spanning 1-trees and `0` otherwise (`det_submatrix_reducedIncidence_sq`,
   `det_treeIncidence_sq_eq_one`, `treeIncidenceIntInv`, `existsUnique_treeModes`).
3. **Positive definiteness**: `posDef_reducedLaplacian` (for connected graphs with `u_i > 0`),
   `symanzikU_pos`, `posDef_loopMatrix` (for all graphs with `u_i > 0`), and `loopMatrix_det_pos`.

## Main declarations

- `Papers.arxiv_2105_14425.shiftedVertex`,
  `Papers.arxiv_2105_14425.sum_incidenceMatrix_smul`,
  `Papers.arxiv_2105_14425.sum_inner_shiftedVertex`,
  `Papers.arxiv_2105_14425.sum_norm_sq_div_eq_reducedLaplacian`
- `Papers.arxiv_2105_14425.subIncidence`, `Papers.arxiv_2105_14425.walkFlow`,
  `Papers.arxiv_2105_14425.sum_walkFlow_mul_incidence`,
  `Papers.arxiv_2105_14425.det_submatrix_reducedIncidence_sq`,
  `Papers.arxiv_2105_14425.det_treeIncidence_sq_eq_one`,
  `Papers.arxiv_2105_14425.treeIncidenceReal_det_ne_zero`,
  `Papers.arxiv_2105_14425.treeIncidenceIntInv`,
  `Papers.arxiv_2105_14425.existsUnique_treeModes`
- `Papers.arxiv_2105_14425.posDef_reducedLaplacian`,
  `Papers.arxiv_2105_14425.symanzikU_pos`,
  `Papers.arxiv_2105_14425.posDef_loopMatrix`,
  `Papers.arxiv_2105_14425.loopMatrix_det_pos`

## Source correspondence

`CompactifiedParametricRepresentation.tex` (`arXiv:2105.14425v2`):
- Section 2 (``): vertex shift (`Eqs. 150-162`), reduced Laplacian quadratic
  form (`Eqs. 235, 241`), integer mode elimination (`Eqs. 310-316`, `existsUnique_treeModes`).

## Formalization Notes

None.
-/

public section

open Matrix
open scoped BigOperators Graph

namespace Papers.arxiv_2105_14425

/-! ### Vertex-Shift Invariance and Reduced Laplacian Quadratic Form -/

section VertexShift

variable {n I : ℕ}

/-- Vertex coordinate shifted relative to the reference vertex `Fin.last n`:
`ȳ_v = y_v - y_V` (`Eqs. 152-155`). -/
def shiftedVertex {E : Type*} [AddCommGroup E] (y : Fin (n + 1) → E) (v : Fin n) : E :=
  y v.castSucc - y (Fin.last n)

/-- Definitional expansion of `Papers.arxiv_2105_14425.shiftedVertex`. -/
theorem shiftedVertex_def {E : Type*} [AddCommGroup E] (y : Fin (n + 1) → E) (v : Fin n) :
    shiftedVertex y v = y v.castSucc - y (Fin.last n) := by rfl

@[simp, grind =]
theorem shiftedVertex_apply {E : Type*} [AddCommGroup E] (y : Fin (n + 1) → E) (v : Fin n) :
    shiftedVertex y v = y v.castSucc - y (Fin.last n) := by rfl

/-- Reduction of `∑_{v=1}^V ε_{v, i} y_v` to `∑_{v=1}^{V-1} ε_{v, i} ȳ_v` via
`∑_{v=1}^V ε_{v, i} = 0` (`Eq. 159`). -/
theorem sum_incidenceMatrix_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : DirectedMultigraph (Fin (n + 1)) (Fin I)) (y : Fin (n + 1) → E) (i : Fin I) :
    ∑ v : Fin (n + 1), (incidenceMatrix G v i : ℝ) • y v =
      ∑ v : Fin n, reducedIncidence G v i • shiftedVertex y v := by
  rw [Fin.sum_univ_castSucc]
  have hcol : (incidenceMatrix G (Fin.last n) i : ℝ) = - ∑ v : Fin n, reducedIncidence G v i := by
    have hz : (∑ v : Fin (n + 1), incidenceMatrix G v i : ℤ) = 0 := sum_incidenceMatrix_eq_zero G i
    rw [Fin.sum_univ_castSucc] at hz
    have hcast : ((∑ v : Fin n, incidenceMatrix G v.castSucc i : ℤ) : ℝ) +
        (incidenceMatrix G (Fin.last n) i : ℝ) = 0 := by
      exact_mod_cast hz
    push_cast at hcast
    simp only [reducedIncidence_apply]
    linarith
  simp only [← reducedIncidence_apply]
  rw [hcol, neg_smul, Finset.sum_smul]
  simp only [shiftedVertex_apply, smul_sub, Finset.sum_sub_distrib]
  abel

/-- Scalar specialization of `sum_incidenceMatrix_smul` for compactified coordinates. -/
theorem sum_incidenceMatrix_mul (G : DirectedMultigraph (Fin (n + 1)) (Fin I))
    (z : Fin (n + 1) → ℝ) (i : Fin I) :
    ∑ v : Fin (n + 1), (incidenceMatrix G v i : ℝ) * z v =
      ∑ v : Fin n, reducedIncidence G v i * shiftedVertex z v := by
  simpa [smul_eq_mul] using sum_incidenceMatrix_smul G z i

/-- Decoupling of the overall translation mode `y_V` under global external momentum conservation
`∑_{v=1}^V P_v = 0` (`Eqs. 172-180`). -/
theorem sum_inner_shiftedVertex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (y P : Fin (n + 1) → E) (hcons : ∑ v : Fin (n + 1), P v = 0) :
    ∑ v : Fin (n + 1), inner ℝ (y v) (P v) =
      ∑ v : Fin n, inner ℝ (shiftedVertex y v) (P v.castSucc) := by
  rw [Fin.sum_univ_castSucc]
  have hlast : P (Fin.last n) = - ∑ v : Fin n, P v.castSucc := by
    rw [Fin.sum_univ_castSucc] at hcons
    exact eq_neg_of_add_eq_zero_right hcons
  rw [hlast, inner_neg_right, inner_sum]
  simp only [shiftedVertex_apply, inner_sub_left, Finset.sum_sub_distrib]
  abel

/-- Quadratic form identity connecting edge currents to the reduced Laplacian `d_G(u)` (`Eq. 235`):
`∑_i ‖∑_v ε_{v,i} ȳ_v‖² / (4 u_i) = (1 / 4) ∑_{v₁, v₂} [d_G(u)]_{v₁, v₂} ⟪ȳ_{v₁}, ȳ_{v₂}⟫`. -/
theorem sum_norm_sq_div_eq_reducedLaplacian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (G : DirectedMultigraph (Fin (n + 1)) (Fin I)) (u : Fin I → ℝ)
    (y : Fin n → E) :
    (∑ i : Fin I, ‖∑ v : Fin n, reducedIncidence G v i • y v‖ ^ 2 / (4 * u i)) =
      (1 / 4 : ℝ) * ∑ v₁ : Fin n, ∑ v₂ : Fin n,
        reducedLaplacian G u v₁ v₂ * inner ℝ (y v₁) (y v₂) := by
  have hterm : ∀ i : Fin I,
      ‖∑ v : Fin n, reducedIncidence G v i • y v‖ ^ 2 / (4 * u i) =
        (1 / 4 : ℝ) * ∑ v₁ : Fin n, ∑ v₂ : Fin n,
          (reducedIncidence G v₁ i * reducedIncidence G v₂ i / u i) * inner ℝ (y v₁) (y v₂) := by
    intro i
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right, conj_trivial]
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v₁ _ ↦ ?_
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v₂ _ ↦ ?_
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  simp only [reducedLaplacian_apply, Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin I))) (t := (Finset.univ : Finset (Fin n)))]
  refine Finset.sum_congr rfl fun v₁ _ ↦ ?_
  exact Finset.sum_comm (s := (Finset.univ : Finset (Fin I))) (t := (Finset.univ : Finset (Fin n)))

end VertexShift

/-! ### Spanning-Tree Total Unimodularity and Incidence Submatrix Dichotomy -/

section Unimodularity

variable {n I : ℕ}

/-- Integer `n × n` submatrix of the reduced incidence matrix formed by edges
`f : Fin n → Fin I`. -/
def subIncidence (G : DirectedMultigraph (Fin (n + 1)) (Fin I)) (f : Fin n → Fin I) :
    Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun v j ↦ incidenceMatrix G v.castSucc (f j)

/-- Definitional expansion of `Papers.arxiv_2105_14425.subIncidence`. -/
theorem subIncidence_def (G : DirectedMultigraph (Fin (n + 1)) (Fin I)) (f : Fin n → Fin I) :
    subIncidence G f = Matrix.of fun v j ↦ incidenceMatrix G v.castSucc (f j) := by rfl

@[simp, grind =]
theorem subIncidence_apply (G : DirectedMultigraph (Fin (n + 1)) (Fin I)) (f : Fin n → Fin I)
    (v j : Fin n) :
    subIncidence G f v j = incidenceMatrix G v.castSucc (f j) := by rfl

/-- Integer unit flow along an undirected walk `w` in `G.restrictGraph S`, recording `+1` on
edges traversed in the forward orientation of `G` and `-1` on edges traversed in reverse. -/
def walkFlow {G : DirectedMultigraph (Fin (n + 1)) (Fin I)} {S : Finset (Fin I)} :
    ∀ {u v : Fin (n + 1)}, (G.restrictGraph S).Walk u v → Fin I → ℤ
  | _, _, .nil => fun _ ↦ 0
  | u, _, @Graph.Walk.cons _ _ _ _ y _ e' _ w' => fun e ↦
      (if e' = e then (if G.src e' = u ∧ G.tgt e' = y then 1 else -1) else 0) + walkFlow w' e

/-- Telescoping conservation identity for `walkFlow`: summing `walkFlow w e * ε_{x, e}` over `e ∈ S`
yields `(1 if u = x) - (1 if v = x)`. -/
theorem sum_walkFlow_mul_incidence {G : DirectedMultigraph (Fin (n + 1)) (Fin I)}
    {S : Finset (Fin I)} {u v : Fin (n + 1)} (w : (G.restrictGraph S).Walk u v)
    (x : Fin (n + 1)) :
    ∑ e ∈ S, walkFlow w e * incidenceMatrix G x e =
      (if u = x then 1 else 0) - (if v = x then 1 else 0) := by
  classical
  induction w with
  | nil => simp [walkFlow]
  | @cons u y v e' hadj w' ih =>
    rcases (G.restrictGraph_isLink S e' u y).mp hadj with ⟨heS, hdir⟩
    have hstep :
        (if G.src e' = u ∧ G.tgt e' = y then (1 : ℤ) else -1) * incidenceMatrix G x e' =
          (if u = x then 1 else 0) - (if y = x then 1 else 0) := by
      rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [incidenceMatrix_apply]
      · by_cases huy : G.tgt e' = G.src e'
        · simp only [incidenceMatrix_apply]
          rw [huy]
          simp
        · have hnot : ¬ (G.src e' = G.tgt e' ∧ G.tgt e' = G.src e') := fun ⟨h1, _⟩ ↦ huy h1.symm
          simp [incidenceMatrix_apply, hnot]
    have hsplit :
        (∑ e ∈ S, walkFlow (Graph.Walk.cons e' hadj w') e * incidenceMatrix G x e) =
          (∑ e ∈ S, (if e' = e then (if G.src e' = u ∧ G.tgt e' = y then 1 else -1) else 0) *
            incidenceMatrix G x e) +
          ∑ e ∈ S, walkFlow w' e * incidenceMatrix G x e := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp only [walkFlow, add_mul]
    rw [hsplit, ih]
    have hsingle :
        (∑ e ∈ S, (if e' = e then (if G.src e' = u ∧ G.tgt e' = y then (1 : ℤ) else -1) else 0) *
          incidenceMatrix G x e) =
          (if u = x then 1 else 0) - (if y = x then 1 else 0) := by
      have hfun : ∀ e : Fin I,
          (if e' = e then (if G.src e' = u ∧ G.tgt e' = y then (1 : ℤ) else -1) else 0) *
            incidenceMatrix G x e =
            if e' = e then
              (if G.src e' = u ∧ G.tgt e' = y then (1 : ℤ) else -1) * incidenceMatrix G x e
            else 0 := fun e ↦ by split_ifs <;> simp
      simp_rw [hfun]
      rw [Finset.sum_ite_eq S e'
        (fun e ↦ (if G.src e' = u ∧ G.tgt e' = y then (1 : ℤ) else -1) * incidenceMatrix G x e)]
      simp only [heS, ↓reduceIte, hstep]
    rw [hsingle]
    ring

private lemma det_subIncidence_sq_of_isTree (G : DirectedMultigraph (Fin (n + 1)) (Fin I))
    {f : Fin n → Fin I} (hf : Function.Injective f)
    (hT : (G.restrictGraph (Finset.univ.image f)).IsTree) :
    (subIncidence G f).det ^ 2 = 1 := by
  classical
  let S : Finset (Fin I) := Finset.univ.image f
  have hconn : (G.restrictGraph S).Connected := hT.connected
  have hw : ∀ v₀ : Fin n, Nonempty ((G.restrictGraph S).Walk (Fin.last n) v₀.castSucc) :=
    fun v₀ ↦ ⟨Classical.choose
      (hconn.reachable (Set.mem_univ (Fin.last n)) (Set.mem_univ v₀.castSucc)).exists_isPath⟩
  let Q : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun v₀ j ↦ - walkFlow (hw v₀).some (f j)
  have hQM : Q * (subIncidence G f)ᵀ = 1 := by
    ext v₀ i
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Q, Matrix.of_apply, Matrix.transpose_apply, subIncidence_apply, neg_mul,
      Finset.sum_neg_distrib]
    have hsum :
        (∑ j : Fin n, walkFlow (hw v₀).some (f j) * incidenceMatrix G i.castSucc (f j)) =
          ∑ e ∈ S, walkFlow (hw v₀).some e * incidenceMatrix G i.castSucc e := by
      simpa [S] using (Finset.sum_image (f := fun e ↦ walkFlow (hw v₀).some e *
        incidenceMatrix G i.castSucc e) (g := f) (s := Finset.univ)
        (fun a _ b _ h ↦ hf h)).symm
    rw [hsum, sum_walkFlow_mul_incidence (hw v₀).some i.castSucc]
    have hlast_ne : Fin.last n ≠ i.castSucc := Fin.ne_of_gt (Fin.is_lt i)
    simp only [hlast_ne, ↓reduceIte, zero_sub, neg_neg, Fin.castSucc_inj]
  have hdet : Q.det * (subIncidence G f).det = 1 := by
    have h := congrArg Matrix.det hQM
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  rcases Int.isUnit_iff.mp (isUnit_iff_exists_inv'.mpr ⟨Q.det, hdet⟩) with h1 | h1 <;> simp [h1]

private lemma det_subIncidence_eq_zero_of_not_isTree
    (G : DirectedMultigraph (Fin (n + 1)) (Fin I)) {f : Fin n → Fin I}
    (hnot : ¬ (Function.Injective f ∧ (G.restrictGraph (Finset.univ.image f)).IsTree)) :
    (subIncidence G f).det = 0 := by
  classical
  by_cases hf : Function.Injective f
  · have hnT : ¬ (G.restrictGraph (Finset.univ.image f)).IsTree := fun hT ↦ hnot ⟨hf, hT⟩
    let S : Finset (Fin I) := Finset.univ.image f
    let H : Graph (Fin (n + 1)) (Fin I) := G.restrictGraph S
    have hVfin : Finite V(H) := Set.finite_univ
    have hEfin : Finite E(H) := by
      rw [G.restrictGraph_edgeSet]
      exact Finset.finite_toSet S
    have hVcard : V(H).ncard = n + 1 := by
      rw [G.restrictGraph_vertexSet, Set.ncard_univ, Nat.card_fin]
    have hEcard : E(H).ncard = n := by
      rw [G.restrictGraph_edgeSet, Set.ncard_coe_finset,
        Finset.card_image_of_injective Finset.univ hf, Finset.card_univ, Fintype.card_fin]
    have hnc : ¬ H.Connected := by
      intro hconn
      exact hnT ((Graph.isTree_iff_connected_and_ncard_vertexSet_eq (G := H)).mpr
        ⟨hconn, by omega⟩)
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Fin (n + 1), ¬ H.Reachable x₀ (Fin.last n) := by
      by_contra hall
      push Not at hall
      exact hnc (Graph.connected_iff_forall_reachable.mpr
        ⟨⟨Fin.last n, Set.mem_univ _⟩, fun u v _ _ ↦ (hall u).trans (hall v).symm⟩)
    have hx₀_ne : x₀ ≠ Fin.last n := fun h ↦ hx₀ (h ▸ Graph.Reachable.refl (Set.mem_univ _))
    obtain ⟨v₀, rfl⟩ := Fin.exists_castSucc_eq.mpr hx₀_ne
    let c : Fin n → ℤ := fun v ↦ if H.Reachable v.castSucc v₀.castSucc then 1 else 0
    have hsum0 : (∑ v : Fin n, c v • (subIncidence G f) v) = 0 := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, subIncidence_apply]
      have hjS : f j ∈ S := Finset.mem_image_of_mem f (Finset.mem_univ j)
      have hlink : H.IsLink (f j) (G.src (f j)) (G.tgt (f j)) :=
        (G.restrictGraph_isLink S (f j) (G.src (f j)) (G.tgt (f j))).mpr ⟨hjS, Or.inl ⟨rfl, rfl⟩⟩
      have hreach : H.Reachable (G.src (f j)) v₀.castSucc ↔
          H.Reachable (G.tgt (f j)) v₀.castSucc :=
        ⟨fun h ↦ (Graph.IsLink.reachable hlink).symm.trans h,
         fun h ↦ (Graph.IsLink.reachable hlink).trans h⟩
      have hdelta : ∀ u : Fin (n + 1),
          (∑ v : Fin n, c v * (if u = v.castSucc then (1 : ℤ) else 0)) =
            if H.Reachable u v₀.castSucc then 1 else 0 := by
        intro u
        rcases Fin.eq_castSucc_or_eq_last u with ⟨w, rfl⟩ | rfl
        · rw [Finset.sum_eq_single w]
          · simp [c]
          · intro v _ hvw
            have hne : w.castSucc ≠ v.castSucc := fun h ↦ hvw (Fin.castSucc_inj.mp h).symm
            simp [hne]
          · intro hw
            exact absurd (Finset.mem_univ w) hw
        · have hnot_last : ¬ H.Reachable (Fin.last n) v₀.castSucc :=
            fun h ↦ hx₀ h.symm
          have hne_last : ∀ v : Fin n, Fin.last n ≠ v.castSucc :=
            fun v ↦ Fin.ne_of_gt (Fin.is_lt v)
          simp [hne_last, hnot_last]
      calc ∑ v : Fin n, c v * incidenceMatrix G v.castSucc (f j)
          = (∑ v : Fin n, c v * (if G.src (f j) = v.castSucc then (1 : ℤ) else 0)) -
              (∑ v : Fin n, c v * (if G.tgt (f j) = v.castSucc then (1 : ℤ) else 0)) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            simp only [incidenceMatrix_apply, mul_sub]
        _ = 0 := by rw [hdelta, hdelta, hreach, sub_self]
    have hdet := Matrix.det_updateRow_sum (subIncidence G f) v₀ c
    rw [hsum0, Matrix.det_eq_zero_of_row_eq_zero v₀ fun _ ↦ by simp] at hdet
    have hv₀_mem : v₀.castSucc ∈ V(H) := by
      rw [G.restrictGraph_vertexSet]
      exact Set.mem_univ _
    have hrv₀ : H.Reachable v₀.castSucc v₀.castSucc := Graph.Reachable.refl hv₀_mem
    have hcv₀ : c v₀ = 1 := by simp only [c, hrv₀, ↓reduceIte]
    simpa [c, hcv₀] using hdet.symm
  · have hnot_inj := hf
    rw [Function.not_injective_iff] at hnot_inj
    obtain ⟨j₁, j₂, hj_eq, hj_ne⟩ := hnot_inj
    exact Matrix.det_zero_of_column_eq hj_ne fun v ↦ by simp [subIncidence_apply, hj_eq]

/-- **Incidence Submatrix Determinant Dichotomy**: over `ℝ`, the squared determinant of the `n × n`
submatrix of `reducedIncidence G` indexed by `f : Fin n → Fin I` is `1` if `f` injects onto a
spanning tree of `G`, and `0` otherwise. -/
theorem det_submatrix_reducedIncidence_sq (G : DirectedMultigraph (Fin (n + 1)) (Fin I))
    (f : Fin n → Fin I) :
    ((reducedIncidence G).submatrix id f).det ^ 2 =
      @ite ℝ (Function.Injective f ∧ (G.restrictGraph (Finset.univ.image f)).IsTree)
        (Classical.propDecidable _) 1 0 := by
  have hcast : (reducedIncidence G).submatrix id f = (subIncidence G f).map (Int.cast : ℤ → ℝ) := by
    ext v j
    simp [reducedIncidence_apply, subIncidence_apply]
  rw [hcast, ← Int.cast_det, ← Int.cast_pow]
  by_cases hT : Function.Injective f ∧ (G.restrictGraph (Finset.univ.image f)).IsTree
  · simp [hT, det_subIncidence_sq_of_isTree G hT.1 hT.2]
  · simp [hT, det_subIncidence_eq_zero_of_not_isTree G hT]

/-- For a trailing spanning tree, the integer `n × n` matrix `treeIncidence G` (`ε̄`) is
unimodular: `(treeIncidence G).det ^ 2 = 1`. -/
theorem det_treeIncidence_sq_eq_one {n L : ℕ}
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (hT : IsTrailingSpanningTree G) :
    (treeIncidence G).det ^ 2 = 1 := by
  have hinj : Function.Injective (Fin.natAdd L : Fin n → Fin (L + n)) :=
    fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)
  have himg : Finset.univ.image (Fin.natAdd L) = trailingTreeEdges n L := rfl
  have hsub : treeIncidence G = subIncidence G (Fin.natAdd L) := by
    ext v v₀
    simp [treeIncidence_apply, subIncidence_apply]
  rw [hsub]
  exact det_subIncidence_sq_of_isTree G hinj (himg ▸ hT)

/-- Over `ℝ`, `(treeIncidenceReal G).det ^ 2 = 1` whenever `IsTrailingSpanningTree G`. -/
theorem det_treeIncidenceReal_sq_eq_one {n L : ℕ}
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (hT : IsTrailingSpanningTree G) :
    (treeIncidenceReal G).det ^ 2 = 1 := by
  rw [treeIncidenceReal_def, ← Int.cast_det, ← Int.cast_pow, det_treeIncidence_sq_eq_one G hT,
    Int.cast_one]

/-- Over `ℝ`, `(treeIncidenceReal G).det ≠ 0` whenever `IsTrailingSpanningTree G`. -/
theorem treeIncidenceReal_det_ne_zero {n L : ℕ}
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (hT : IsTrailingSpanningTree G) :
    (treeIncidenceReal G).det ≠ 0 := by
  intro hz
  have h1 := det_treeIncidenceReal_sq_eq_one G hT
  rw [hz, zero_pow two_ne_zero] at h1
  exact zero_ne_one h1

/-- Explicit integer inverse `ε̄⁻¹ = (det ε̄) • adjugate(ε̄)` of `treeIncidence G` when
`IsTrailingSpanningTree G`. -/
def treeIncidenceIntInv {n L : ℕ} (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) :
    Matrix (Fin n) (Fin n) ℤ :=
  (treeIncidence G).det • (treeIncidence G).adjugate

/-- Definitional expansion of `Papers.arxiv_2105_14425.treeIncidenceIntInv`. -/
theorem treeIncidenceIntInv_def {n L : ℕ} (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) :
    treeIncidenceIntInv G = (treeIncidence G).det • (treeIncidence G).adjugate := by rfl

/-- Left inverse identity `treeIncidenceIntInv G * treeIncidence G = 1` over `ℤ`. -/
theorem treeIncidenceIntInv_mul {n L : ℕ}
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (hT : IsTrailingSpanningTree G) :
    treeIncidenceIntInv G * treeIncidence G = 1 := by
  rw [treeIncidenceIntInv_def, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, ← sq,
    det_treeIncidence_sq_eq_one G hT, one_smul]

/-- Right inverse identity `treeIncidence G * treeIncidenceIntInv G = 1` over `ℤ`. -/
theorem mul_treeIncidenceIntInv {n L : ℕ}
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (hT : IsTrailingSpanningTree G) :
    treeIncidence G * treeIncidenceIntInv G = 1 := by
  rw [treeIncidenceIntInv_def, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, ← sq,
    det_treeIncidence_sq_eq_one G hT, one_smul]

/-- Real cast compatibility
`(treeIncidenceIntInv G : Matrix (Fin n) (Fin n) ℝ) = (treeIncidenceReal G)⁻¹`. -/
theorem map_treeIncidenceIntInv_eq_inv {n L : ℕ}
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (hT : IsTrailingSpanningTree G) :
    (treeIncidenceIntInv G).map (Int.cast : ℤ → ℝ) = (treeIncidenceReal G)⁻¹ := by
  have hmul : (treeIncidenceIntInv G).map (Int.cast : ℤ → ℝ) * treeIncidenceReal G = 1 := by
    rw [treeIncidenceReal_def]
    change (treeIncidenceIntInv G).map (Int.castRingHom ℝ) *
      (treeIncidence G).map (Int.castRingHom ℝ) = 1
    rw [← Matrix.map_mul, treeIncidenceIntInv_mul G hT]
    simp [Matrix.map_one]
  exact (Matrix.inv_eq_left_inv hmul).symm

/-- Integer Kronecker-delta elimination (`Eqs. 310-316`): when the trailing `n` edges form a
spanning tree, every integer external mode vector `np : Fin n → ℤ` and loop mode vector
`nkLoop : Fin L → ℤ` uniquely determine integer tree modes `nkTree : Fin n → ℤ` satisfying
momentum conservation at all vertices `v : Fin n`. -/
theorem existsUnique_treeModes {n L : ℕ}
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (hT : IsTrailingSpanningTree G)
    (np : Fin n → ℤ) (nkLoop : Fin L → ℤ) :
    ∃! nkTree : Fin n → ℤ, ∀ v : Fin n,
      np v =
        (∑ ℓ : Fin L, incidenceMatrix G v.castSucc (Fin.castAdd n ℓ) * nkLoop ℓ) +
          ∑ v₀ : Fin n, incidenceMatrix G v.castSucc (Fin.natAdd L v₀) * nkTree v₀ := by
  let rhs : Fin n → ℤ := fun v ↦
    np v - ∑ ℓ : Fin L, incidenceMatrix G v.castSucc (Fin.castAdd n ℓ) * nkLoop ℓ
  let sol : Fin n → ℤ := treeIncidenceIntInv G *ᵥ rhs
  have hmul : ∀ nkTree : Fin n → ℤ,
      (∀ v : Fin n,
        np v =
          (∑ ℓ : Fin L, incidenceMatrix G v.castSucc (Fin.castAdd n ℓ) * nkLoop ℓ) +
            ∑ v₀ : Fin n, incidenceMatrix G v.castSucc (Fin.natAdd L v₀) * nkTree v₀) ↔
        treeIncidence G *ᵥ nkTree = rhs := by
    intro nkTree
    rw [funext_iff]
    refine forall_congr' fun v ↦ ?_
    simp only [Matrix.mulVec, dotProduct, treeIncidence_apply, rhs]
    omega
  refine ⟨sol, (hmul sol).mpr ?_, fun nkTree hnk ↦ ?_⟩
  · dsimp [sol]
    rw [Matrix.mulVec_mulVec, mul_treeIncidenceIntInv G hT, Matrix.one_mulVec]
  · have h1 := congrArg (treeIncidenceIntInv G *ᵥ ·) ((hmul nkTree).mp hnk)
    rwa [Matrix.mulVec_mulVec, treeIncidenceIntInv_mul G hT, Matrix.one_mulVec] at h1

end Unimodularity

/-! ### Positive Definiteness of Reduced Laplacian and Loop Matrix -/

section Positivity

variable {n I : ℕ}

/-- Positive definiteness of `reducedLaplacian G u` whenever `G` contains a spanning 1-tree and
all Schwinger parameters `u_i` are strictly positive. -/
theorem posDef_reducedLaplacian (G : DirectedMultigraph (Fin (n + 1)) (Fin I))
    (hconn : (spanningTreeFinset G).Nonempty) {u : Fin I → ℝ} (hu : ∀ i, 0 < u i) :
    (reducedLaplacian G u).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isSymm_reducedLaplacian G u, fun x hx ↦ ?_⟩
  simp only [star_trivial]
  have hquad :
      dotProduct x (reducedLaplacian G u *ᵥ x) =
        ∑ i : Fin I, (∑ v : Fin n, reducedIncidence G v i * x v) ^ 2 / u i := by
    have h := (sum_norm_sq_div_eq_reducedLaplacian G u x).symm
    simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs] at h
    have hquad4 :
        (1 / 4 : ℝ) * dotProduct x (reducedLaplacian G u *ᵥ x) =
          (1 / 4 : ℝ) * ∑ i : Fin I, (∑ v : Fin n, reducedIncidence G v i * x v) ^ 2 / u i := by
      calc (1 / 4 : ℝ) * dotProduct x (reducedLaplacian G u *ᵥ x)
          = (1 / 4 : ℝ) * ∑ v₁ : Fin n, ∑ v₂ : Fin n,
              reducedLaplacian G u v₁ v₂ * (x v₂ * x v₁) := by
            congr 1
            simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
            refine Finset.sum_congr rfl fun v₁ _ ↦ Finset.sum_congr rfl fun v₂ _ ↦ ?_
            ring
        _ = ∑ i : Fin I, (∑ v : Fin n, reducedIncidence G v i * x v) ^ 2 / (4 * u i) := h
        _ = (1 / 4 : ℝ) * ∑ i : Fin I, (∑ v : Fin n, reducedIncidence G v i * x v) ^ 2 / u i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
    exact mul_left_cancel₀ (by norm_num) hquad4
  rw [hquad]
  have hnonneg : ∀ i ∈ Finset.univ,
      0 ≤ (∑ v : Fin n, reducedIncidence G v i * x v) ^ 2 / u i :=
    fun i _ ↦ div_nonneg (sq_nonneg _) (hu i).le
  obtain ⟨T, hT⟩ := hconn
  rw [mem_spanningTreeFinset] at hT
  have hTcard : T.card = n := by
    have hV : V(G.restrictGraph T).ncard = n + 1 := by
      rw [G.restrictGraph_vertexSet, Set.ncard_univ, Nat.card_fin]
    have hE : E(G.restrictGraph T).ncard = T.card := by
      rw [G.restrictGraph_edgeSet, Set.ncard_coe_finset]
    have hid := hT.ncard_vertexSet_eq_ncard_edgeSet_add_one
    omega
  let φ : Fin n ≃ T := (Fintype.equivFinOfCardEq (by simp [hTcard])).symm
  let f : Fin n → Fin I := fun j ↦ (φ j).1
  have hf_inj : Function.Injective f := fun a b hab ↦ φ.injective (Subtype.ext hab)
  have hf_img : Finset.univ.image f = T := by
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and, f]
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (φ j).2, fun he ↦ ⟨φ.symm ⟨e, he⟩, by simp⟩⟩
  have hdet_sq : ((reducedIncidence G).submatrix id f).det ^ 2 = 1 := by
    rw [det_submatrix_reducedIncidence_sq]
    simp [hf_inj, hf_img, hT]
  have hdet_ne : ((reducedIncidence G).submatrix id f).det ≠ 0 := by
    intro hz
    rw [hz, zero_pow two_ne_zero] at hdet_sq
    exact zero_ne_one hdet_sq
  have hmulVec_ne : (((reducedIncidence G).submatrix id f)ᵀ *ᵥ x) ≠ 0 := by
    intro hz
    have hdetT : ((reducedIncidence G).submatrix id f)ᵀ.det ≠ 0 := by
      rw [Matrix.det_transpose]
      exact hdet_ne
    exact hx (Matrix.eq_zero_of_mulVec_eq_zero hdetT hz)
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hmulVec_ne
  have hterm_pos : 0 < (∑ v : Fin n, reducedIncidence G v (f j₀) * x v) ^ 2 / u (f j₀) := by
    have hval : (∑ v : Fin n, reducedIncidence G v (f j₀) * x v) ≠ 0 := by
      simpa [Matrix.mulVec, dotProduct, mul_comm] using hj₀
    exact div_pos (sq_pos_of_ne_zero hval) (hu (f j₀))
  exact Finset.sum_pos' hnonneg ⟨f j₀, Finset.mem_univ _, hterm_pos⟩

/-- Strict positivity of `symanzikU G u` whenever `G` contains a spanning 1-tree and
`∀ i, 0 < u i`. -/
theorem symanzikU_pos (G : DirectedMultigraph (Fin (n + 1)) (Fin I))
    (hconn : (spanningTreeFinset G).Nonempty) {u : Fin I → ℝ} (hu : ∀ i, 0 < u i) :
    0 < symanzikU G u := by
  rw [symanzikU_def]
  exact mul_pos (Finset.prod_pos fun i _ ↦ hu i) (posDef_reducedLaplacian G hconn hu).det_pos

/-- Positive definiteness of the Todorov loop matrix `loopMatrix G u` whenever `∀ i, 0 < u i`. -/
theorem posDef_loopMatrix {n L : ℕ} (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n)))
    {u : Fin (L + n) → ℝ} (hu : ∀ i, 0 < u i) :
    (loopMatrix G u).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isSymm_loopMatrix G u, fun w hw ↦ ?_⟩
  simp only [star_trivial]
  have hquad :
      dotProduct w (loopMatrix G u *ᵥ w) =
        (∑ ℓ : Fin L, u (Fin.castAdd n ℓ) * (w ℓ) ^ 2) +
          ∑ v₀ : Fin n, u (Fin.natAdd L v₀) * (loopCycleMatrix G *ᵥ w) v₀ ^ 2 := by
    rw [loopMatrix_def, Matrix.add_mulVec, dotProduct_add]
    congr 1
    · simp only [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun ℓ _ ↦ by ring
    · rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec w (loopCycleMatrix G)ᵀ _,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
        ← Matrix.mulVec_mulVec w (Matrix.diagonal _) (loopCycleMatrix G)]
      simp only [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun v₀ _ ↦ by ring
  rw [hquad]
  obtain ⟨ℓ₀, hℓ₀⟩ := Function.ne_iff.mp hw
  have h1 : 0 < ∑ ℓ : Fin L, u (Fin.castAdd n ℓ) * (w ℓ) ^ 2 :=
    Finset.sum_pos' (fun ℓ _ ↦ mul_nonneg (hu _).le (sq_nonneg _))
      ⟨ℓ₀, Finset.mem_univ _, mul_pos (hu _) (sq_pos_of_ne_zero hℓ₀)⟩
  have h2 : 0 ≤ ∑ v₀ : Fin n, u (Fin.natAdd L v₀) * (loopCycleMatrix G *ᵥ w) v₀ ^ 2 :=
    Finset.sum_nonneg fun v₀ _ ↦ mul_nonneg (hu _).le (sq_nonneg _)
  linarith

/-- Strict positivity of `(loopMatrix G u).det` whenever `∀ i, 0 < u i`. -/
theorem loopMatrix_det_pos {n L : ℕ} (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n)))
    {u : Fin (L + n) → ℝ} (hu : ∀ i, 0 < u i) :
    0 < (loopMatrix G u).det :=
  (posDef_loopMatrix G hu).det_pos

end Positivity

end Papers.arxiv_2105_14425
