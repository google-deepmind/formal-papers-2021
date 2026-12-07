module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Erich Cavalcanti, "Feynman Amplitudes in Periodically Compactified Spaces -- Spin 0",
arXiv:2105.14425 (v2), https://arxiv.org/abs/2105.14425, DOI: 10.1103/PhysRevD.104.085019.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2105_14425.NearBulkSectorized

import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases
import Papers.arxiv_2105_14425.ParametricRepresentation
import Papers.arxiv_2105_14425.SymanzikTwoTrees

/-!
# One-Loop Fish Diagram Example and Shared Evaluation Helpers in `g φ³`

Explicit Symanzik polynomials `U` and `V`, loop quadratic matrix `M`, adjugate matrix `A`, loop
linear vector `B`, sectorized `(s, t)` / barred representations, positive-orthant integrability, and
near-bulk amplitude specialization for the one-loop `fishGraph` in periodically compactified `g φ³`
theory (`arXiv:2105.14425v2`, Section 5), proved under standard Lean axioms, together with shared
unimodular spanning-tree, coordinate-affine polynomial, and theta-majorization helpers used for
higher-loop diagrams (`ExamplesBall1.lean`).

## Main declarations

- `Papers.arxiv_2105_14425.isTrailingSpanningTree_of_treeIncidence_det_ne_zero`
- `Papers.arxiv_2105_14425.fishGraph`,
  `Papers.arxiv_2105_14425.isTrailingSpanningTree_fishGraph`,
  `Papers.arxiv_2105_14425.fishGraph_connected`
- `Papers.arxiv_2105_14425.loopMatrix_fishGraph`,
  `Papers.arxiv_2105_14425.adjugateLoopMatrix_fishGraph`,
  `Papers.arxiv_2105_14425.loopLinearVec_fishGraph`,
  `Papers.arxiv_2105_14425.symanzikU_fishGraph`,
  `Papers.arxiv_2105_14425.symanzikUTree_fishGraph`,
  `Papers.arxiv_2105_14425.symanzikV_fishGraph`,
  `Papers.arxiv_2105_14425.symanzikVTree_fishGraph`,
  `Papers.arxiv_2105_14425.barredU_fishGraph`,
  `Papers.arxiv_2105_14425.barredV_fishGraph`,
  `Papers.arxiv_2105_14425.barredM_fishGraph`,
  `Papers.arxiv_2105_14425.barredA_fishGraph`,
  `Papers.arxiv_2105_14425.barredBtilde_fishGraph`
- `Papers.arxiv_2105_14425.integrableOn_compactifiedSimplifiedIntegrand_fishGraph`,
  `Papers.arxiv_2105_14425.nearBulkAmplitude_fishGraph_eq`,
  `Papers.arxiv_2105_14425.withDeltasAmplitude_fishGraph_eq_nearBulk`

## Source correspondence

`CompactifiedParametricRepresentation.tex` (`arXiv:2105.14425v2`),
Section 5 (``, lines 666–708):
- One-loop fish diagram (``, ``, Eqs. 690–705): `fishGraph` and its
  `u`-coordinate, `(s, t)`-sectorized, and near-bulk Bessel-K amplitude identities.

## Formalization Notes

None for the one-loop fish diagram (``, Eqs. 690–705).
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Set
open scoped BigOperators ENNReal Graph RealInnerProductSpace Topology

namespace Papers.arxiv_2105_14425

/-! ### 0. Combinatorial, Multilinear, and Positive-Orthant Domination Helpers -/

section Helpers

/-- If the integer `n × n` reduced tree-incidence submatrix `treeIncidence G` has nonzero
determinant, then the trailing `n` edges form a spanning tree of `G`. -/
theorem isTrailingSpanningTree_of_treeIncidence_det_ne_zero {n L : ℕ}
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

/-- Invertibility criterion for integer matrices via a left inverse. -/
theorem det_ne_zero_of_left_inv_int {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℤ}
    (h : A * B = 1) : B.det ≠ 0 := by
  intro hb
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul, hb, mul_zero, Matrix.det_one] at hd
  exact zero_ne_one hd

/-- Nonemptiness of `spanningTreeFinset G` when `IsTrailingSpanningTree G`. -/
theorem spanningTreeFinset_nonempty_of_trailing {n L : ℕ}
    {G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))} (hT : IsTrailingSpanningTree G) :
    (spanningTreeFinset G).Nonempty :=
  ⟨trailingTreeEdges n L, (isTrailingSpanningTree_iff G).mp hT⟩

/-- Connectedness of `G.toGraph` when `IsTrailingSpanningTree G`. -/
theorem connected_of_trailing {n L : ℕ}
    {G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))} (hT : IsTrailingSpanningTree G) :
    G.toGraph.Connected :=
  ((Graph.isSpanningTree_def _ _).mpr
    ⟨Graph.restrict_isSpanningSubgraph G.toGraph (trailingTreeEdges n L : Set (Fin (L + n))),
      hT⟩).connected

/-- Inverse of `treeIncidenceReal G` computed from an explicit integer left inverse `Einv`. -/
theorem treeIncidenceReal_inv_of_left_inv {n L : ℕ}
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

/-- Coordinatewise-affine predicate on functions `Fin I → ℝ → ℝ`. -/
def IsCoordAffineFn {I : ℕ} (F : (Fin I → ℝ) → ℝ) : Prop :=
  ∀ (u : Fin I → ℝ) (i : Fin I) (x : ℝ),
    F (Function.update u i x) =
      (2 - x) * F (Function.update u i 1) + (x - 1) * F (Function.update u i 2)

/-- Definitional characterization of `IsCoordAffineFn`. -/
theorem isCoordAffineFn_iff {I : ℕ} {F : (Fin I → ℝ) → ℝ} :
    IsCoordAffineFn F ↔
      ∀ (u : Fin I → ℝ) (i : Fin I) (x : ℝ),
        F (Function.update u i x) =
          (2 - x) * F (Function.update u i 1) + (x - 1) * F (Function.update u i 2) :=
  Iff.rfl

/-- Constructor for `IsCoordAffineFn`. -/
theorem isCoordAffineFn_of_eq {I : ℕ} {F : (Fin I → ℝ) → ℝ}
    (h : ∀ (u : Fin I → ℝ) (i : Fin I) (x : ℝ),
      F (Function.update u i x) =
        (2 - x) * F (Function.update u i 1) + (x - 1) * F (Function.update u i 2)) :
    IsCoordAffineFn F := h

private lemma isCoordAffineFn_const_mul_prod {I : ℕ} (c : ℝ) (S : Finset (Fin I)) :
    IsCoordAffineFn (fun u : Fin I → ℝ ↦ c * ∏ j ∈ S, u j) := by
  intro u i x
  dsimp only
  by_cases hi : i ∈ S
  · have hprod : ∀ y : ℝ,
        (∏ j ∈ S, Function.update u i y j) = y * ∏ j ∈ S.erase i, u j := fun y ↦ by
      rw [← Finset.mul_prod_erase S _ hi, Function.update_self]
      congr 1
      exact Finset.prod_congr rfl fun j hj ↦
        Function.update_of_ne (Finset.ne_of_mem_erase hj) y u
    rw [hprod x, hprod 1, hprod 2]; ring
  · have hprod : ∀ y : ℝ,
        (∏ j ∈ S, Function.update u i y j) = ∏ j ∈ S, u j := fun y ↦
      Finset.prod_congr rfl fun j hj ↦
        Function.update_of_ne (fun (hji : j = i) ↦ hi (hji ▸ hj)) y u
    rw [hprod x, hprod 1, hprod 2]; ring

private lemma isCoordAffineFn_sum {I : ℕ} {α : Type*} (A : Finset α)
    (f : α → (Fin I → ℝ) → ℝ) (hf : ∀ a ∈ A, IsCoordAffineFn (f a)) :
    IsCoordAffineFn (fun u ↦ ∑ a ∈ A, f a u) := by
  intro u i x
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a ha ↦ hf a ha u i x

/-- `symanzikUTree G` is coordinatewise affine. -/
theorem isCoordAffineFn_symanzikUTree {n I : ℕ}
    (G : DirectedMultigraph (Fin (n + 1)) (Fin I)) :
    IsCoordAffineFn (symanzikUTree G) := by
  have hrew : symanzikUTree G =
      fun u ↦ ∑ T ∈ spanningTreeFinset G, (1 : ℝ) * ∏ j ∈ Finset.univ \ T, u j := by
    ext u; simp [symanzikUTree_def]
  rw [hrew]
  exact isCoordAffineFn_sum _ _ fun T _ ↦ isCoordAffineFn_const_mul_prod 1 (Finset.univ \ T)

/-- `symanzikVTree G · q` is coordinatewise affine. -/
theorem isCoordAffineFn_symanzikVTree {n I : ℕ} {E : Type*} [NormedAddCommGroup E]
    (G : DirectedMultigraph (Fin (n + 1)) (Fin I)) (q : Fin n → E) :
    IsCoordAffineFn (fun u ↦ symanzikVTree G u q) := by
  have hrew : (fun u ↦ symanzikVTree G u q) =
      fun u ↦ ∑ K ∈ twoTreeFinset G,
        ‖twoTreeMomentum G K q‖ ^ 2 * ∏ j ∈ Finset.univ \ K, u j := by
    ext u; exact symanzikVTree_def G u q
  rw [hrew]
  exact isCoordAffineFn_sum _ _ fun K _ ↦
    isCoordAffineFn_const_mul_prod (‖twoTreeMomentum G K q‖ ^ 2) (Finset.univ \ K)

/-- Two coordinatewise-affine functions agreeing on `(0, ∞)^I` agree everywhere. -/
theorem eq_of_isCoordAffineFn_of_pos {I : ℕ} {F₁ F₂ : (Fin I → ℝ) → ℝ}
    (h₁ : IsCoordAffineFn F₁) (h₂ : IsCoordAffineFn F₂)
    (hpos : ∀ u : Fin I → ℝ, (∀ i, 0 < u i) → F₁ u = F₂ u) (u : Fin I → ℝ) :
    F₁ u = F₂ u := by
  suffices haux : ∀ m : ℕ, m ≤ I → ∀ v : Fin I → ℝ,
      (∀ i : Fin I, m ≤ i.1 → 0 < v i) → F₁ v = F₂ v from
    haux I le_rfl u fun i hi ↦ absurd i.isLt (not_lt.mpr hi)
  intro m
  induction m with
  | zero => exact fun _ v hv ↦ hpos v fun i ↦ hv i (Nat.zero_le _)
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
    calc F₁ v = F₁ (Function.update v i₀ (v i₀)) := by rw [Function.update_eq_self]
      _ = (2 - v i₀) * F₁ (Function.update v i₀ 1) +
            (v i₀ - 1) * F₁ (Function.update v i₀ 2) := h₁ v i₀ (v i₀)
      _ = (2 - v i₀) * F₂ (Function.update v i₀ 1) +
            (v i₀ - 1) * F₂ (Function.update v i₀ 2) := by
          rw [ih (Nat.le_of_succ_le hm) _ (hupd zero_lt_one),
            ih (Nat.le_of_succ_le hm) _ (hupd zero_lt_two)]
      _ = F₂ (Function.update v i₀ (v i₀)) := (h₂ v i₀ (v i₀)).symm
      _ = F₂ v := by rw [Function.update_eq_self]

/-- Reduction of `symanzikV` for single-source external momentum at vertex `0`. -/
theorem symanzikV_single_source {n I : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (G : DirectedMultigraph (Fin (n + 2)) (Fin I)) (u : Fin I → ℝ)
    (Q : E) (q : Fin (n + 1) → E) (hq0 : q 0 = Q)
    (hq : ∀ v : Fin (n + 1), v ≠ 0 → q v = 0) :
    symanzikV G u q = ‖Q‖ ^ 2 * symanzikV G u (fun v ↦ if v = 0 then (1 : ℝ) else 0) := by
  have hsum : ∀ (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
      (f : Fin (n + 1) → Fin (n + 1) → ℝ),
      (∀ v₁ v₂, v₁ ≠ 0 ∨ v₂ ≠ 0 → f v₁ v₂ = 0) →
      (∑ v₁ : Fin (n + 1), ∑ v₂ : Fin (n + 1), f v₁ v₂ * M v₁ v₂) = f 0 0 * M 0 0 := by
    intro M f hf
    rw [Finset.sum_eq_single 0 (fun v₁ _ h₁ ↦ Finset.sum_eq_zero fun v₂ _ ↦ by
        rw [hf v₁ v₂ (Or.inl h₁), zero_mul]) (fun h ↦ absurd (Finset.mem_univ 0) h),
      Finset.sum_eq_single 0 (fun v₂ _ h₂ ↦ by rw [hf 0 v₂ (Or.inr h₂), zero_mul])
        (fun h ↦ absurd (Finset.mem_univ 0) h)]
  rw [symanzikV_def, symanzikV_real,
    hsum (reducedLaplacian G u)⁻¹ (fun v₁ v₂ ↦ inner ℝ (q v₁) (q v₂))
      (fun v₁ v₂ h ↦ by rcases h with h₁ | h₂ <;> [rw [hq v₁ h₁, inner_zero_left];
        rw [hq v₂ h₂, inner_zero_right]]),
    hsum (reducedLaplacian G u)⁻¹
      (fun v₁ v₂ ↦ (if v₁ = 0 then (1 : ℝ) else 0) * (if v₂ = 0 then (1 : ℝ) else 0))
      (fun v₁ v₂ h ↦ by rcases h with h₁ | h₂ <;> [simp [h₁]; simp [h₂]]),
    hq0, real_inner_self_eq_norm_sq]
  simp only [↓reduceIte, one_mul]; ring

/-- Reduction of `symanzikVTree` for single-source external momentum at vertex `0`. -/
theorem symanzikVTree_single_source {n I : ℕ} {E : Type*} [NormedAddCommGroup E]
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

private lemma summable_exp_neg_half_sq :
    Summable fun k : ℤ ↦ Real.exp (-(1 / 2 : ℝ) * (k : ℝ) ^ 2) := by
  have hY : (Matrix.of ![![(1 : ℝ)]]).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i; fin_cases j; rfl, fun x hx ↦ ?_⟩
    have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i; exact h0)
    have hsq : 0 < x 0 ^ 2 := sq_pos_of_ne_zero hx0
    have hdot : dotProduct x (Matrix.of ![![(1 : ℝ)]] *ᵥ x) = x 0 ^ 2 := by
      simp [dotProduct, Matrix.mulVec]; ring
    rw [star_trivial, hdot]; exact hsq
  have ht : (0 : ℝ) < (1 / 2) / Real.pi := by positivity
  let e : ℤ ≃ (Fin 1 → ℤ) := (Equiv.funUnique (Fin 1) ℤ).symm
  rw [← e.symm.summable_iff]
  refine (summable_cexp_neg_quadraticForm hY ht 0 0).norm.congr fun a ↦ ?_
  rw [Complex.norm_exp]
  congr 1
  have hdot : dotProduct (fun i : Fin 1 ↦ (a i : ℝ) + (0 : Fin 1 → ℝ) i)
      (Matrix.of ![![(1 : ℝ)]] *ᵥ fun i : Fin 1 ↦ (a i : ℝ) + (0 : Fin 1 → ℝ) i) =
      (a 0 : ℝ) ^ 2 := by
    simp [dotProduct, Matrix.mulVec]; ring
  simp only [zero_dotProduct, Complex.ofReal_zero, mul_zero, add_zero, hdot]
  have hre : (-Real.pi * (((1 / 2) / Real.pi : ℝ) : ℂ) * (((a 0 : ℝ) ^ 2 : ℝ) : ℂ)).re =
      -(1 / 2 : ℝ) * (e.symm a : ℝ) ^ 2 := by
    have he0 : e.symm a = a 0 := rfl
    rw [he0, show (-Real.pi * (((1 / 2) / Real.pi : ℝ) : ℂ) * (((a 0 : ℝ) ^ 2 : ℝ) : ℂ)) =
        ((-(1 / 2 : ℝ) * (a 0 : ℝ) ^ 2 : ℝ) : ℂ) by
      push_cast; field_simp [Real.pi_ne_zero], Complex.ofReal_re]
  exact hre

/-- Uniform 1D theta-sum domination constant. -/
def thetaBoundConst : ℝ :=
  max (Real.exp (1 / 4) * ∑' k : ℤ, Real.exp (-(1 / 2 : ℝ) * (k : ℝ) ^ 2))
    (Real.sqrt Real.pi * ∑' k : ℤ, Real.exp (-(1 / 2 : ℝ) * (k : ℝ) ^ 2))

/-- Positivity of `thetaBoundConst`. -/
theorem thetaBoundConst_pos : 0 < thetaBoundConst := by
  refine lt_max_of_lt_left (mul_pos (Real.exp_pos _) ?_)
  have hle : Real.exp (-(1 / 2 : ℝ) * ((0 : ℤ) : ℝ) ^ 2) ≤
      ∑' k : ℤ, Real.exp (-(1 / 2 : ℝ) * (k : ℝ) ^ 2) :=
    summable_exp_neg_half_sq.le_tsum 0 fun k _ ↦ (Real.exp_pos _).le
  linarith [Real.exp_pos (-(1 / 2 : ℝ) * ((0 : ℤ) : ℝ) ^ 2)]

/-- `thetaBoundConst` equals the maximum of its two defining Gaussian-bound branches. -/
theorem thetaBoundConst_eq_max :
    thetaBoundConst =
      max (Real.exp (1 / 4) * ∑' k : ℤ, Real.exp (-(1 / 2 : ℝ) * (k : ℝ) ^ 2))
        (Real.sqrt Real.pi * ∑' k : ℤ, Real.exp (-(1 / 2 : ℝ) * (k : ℝ) ^ 2)) := by
  unfold thetaBoundConst; rfl

private lemma tsum_exp_neg_mul_sub_sq_le {c : ℝ} (hc : 0 < c) (x : ℝ) :
    (∑' k : ℤ, Real.exp (-c * ((k : ℝ) - x) ^ 2)) ≤
      thetaBoundConst * (1 + c ^ (-(1 : ℝ) / 2)) := by
  have hC_pos : 0 < thetaBoundConst := thetaBoundConst_pos
  by_cases hc1 : 1 ≤ c
  · let m₀ : ℤ := round x
    let z : ℝ := x - (m₀ : ℝ)
    have hz_abs : |z| ≤ 1 / 2 := abs_sub_round x
    have hz_sq : z ^ 2 ≤ 1 / 4 := by
      have h1 : |z| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg z) hz_abs 2
      rwa [sq_abs, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num] at h1
    have hreindex :
        (∑' k : ℤ, Real.exp (-c * ((k : ℝ) - x) ^ 2)) =
          ∑' k : ℤ, Real.exp (-c * ((k : ℝ) - z) ^ 2) := by
      rw [← (Equiv.addRight m₀).tsum_eq]
      refine tsum_congr fun k ↦ ?_
      have ha : ((Equiv.addRight m₀ k : ℤ) : ℝ) = (k : ℝ) + (m₀ : ℝ) := by
        simp [Equiv.addRight]
      congr 2
      rw [ha]; dsimp only [z]; ring
    rw [hreindex]
    have hterm_le : ∀ k : ℤ,
        Real.exp (-c * ((k : ℝ) - z) ^ 2) ≤
          Real.exp (1 / 4) * Real.exp (-(1 / 2 : ℝ) * (k : ℝ) ^ 2) := fun k ↦ by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hkz : (k : ℝ) ^ 2 / 2 - z ^ 2 ≤ ((k : ℝ) - z) ^ 2 := by
        linarith [sq_nonneg ((k : ℝ) - 2 * z)]
      have hc_le : 1 * ((k : ℝ) - z) ^ 2 ≤ c * ((k : ℝ) - z) ^ 2 :=
        mul_le_mul_of_nonneg_right hc1 (sq_nonneg _)
      linarith
    have hdom : Summable fun k : ℤ ↦
        Real.exp (1 / 4) * Real.exp (-(1 / 2 : ℝ) * (k : ℝ) ^ 2) :=
      summable_exp_neg_half_sq.mul_left _
    have hsum_k : Summable fun k : ℤ ↦ Real.exp (-c * ((k : ℝ) - z) ^ 2) :=
      Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) hterm_le hdom
    calc (∑' k : ℤ, Real.exp (-c * ((k : ℝ) - z) ^ 2))
        ≤ ∑' k : ℤ, Real.exp (1 / 4) * Real.exp (-(1 / 2 : ℝ) * (k : ℝ) ^ 2) :=
          hsum_k.tsum_le_tsum hterm_le hdom
      _ = Real.exp (1 / 4) * ∑' k : ℤ, Real.exp (-(1 / 2 : ℝ) * (k : ℝ) ^ 2) := tsum_mul_left
      _ ≤ thetaBoundConst := by rw [thetaBoundConst_eq_max]; exact le_max_left _ _
      _ ≤ thetaBoundConst * (1 + c ^ (-(1 : ℝ) / 2)) := by
          have hp : 0 ≤ c ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg hc.le _
          nlinarith
  · push Not at hc1
    let Y : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![c]]
    have hY : Y.PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨by ext i j; fin_cases i; fin_cases j; rfl, fun v hv ↦ ?_⟩
      have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (by ext i; fin_cases i; exact h0)
      have hsq : 0 < c * (v 0) ^ 2 := mul_pos hc (sq_pos_of_ne_zero hv0)
      have hdot : dotProduct v (Y *ᵥ v) = c * (v 0) ^ 2 := by
        simp [Y, dotProduct, Matrix.mulVec]; ring
      rw [star_trivial, hdot]; exact hsq
    have hY_det : Y.det = c := by simp [Y]
    have hY_inv : Y⁻¹ = Matrix.of ![![c⁻¹]] := by
      refine Matrix.inv_eq_left_inv ?_
      ext i j; fin_cases i; fin_cases j
      simp [Y, Matrix.mul_apply, inv_mul_cancel₀ hc.ne']
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hjac := tsum_cexp_neg_matsubara_quadraticForm hY h2pi ![c * x]
    let e1 : (Fin 1 → ℤ) ≃ ℤ := Equiv.funUnique (Fin 1) ℤ
    have hlhs :
        (∑' a : Fin 1 → ℤ,
          Real.exp (-(4 * Real.pi ^ 2 / (2 * Real.pi) ^ 2) *
            dotProduct (fun ℓ ↦ (a ℓ : ℝ) - (Y⁻¹ *ᵥ ![c * x]) ℓ)
              (Y *ᵥ fun ℓ ↦ (a ℓ : ℝ) - (Y⁻¹ *ᵥ ![c * x]) ℓ))) =
          ∑' k : ℤ, Real.exp (-c * ((k : ℝ) - x) ^ 2) := by
      rw [← e1.symm.tsum_eq]
      refine tsum_congr fun k ↦ ?_
      have hsub : (Y⁻¹ *ᵥ ![c * x]) 0 = x := by
        rw [hY_inv]; simp [Matrix.mulVec, dotProduct]; field_simp [hc.ne']
      have h4 : -(4 * Real.pi ^ 2 / (2 * Real.pi) ^ 2) = (-1 : ℝ) := by
        field_simp [Real.pi_ne_zero]; ring
      rw [h4]
      congr 1
      have he0 : e1.symm k 0 = k := rfl
      have hdot :
          dotProduct (fun ℓ ↦ ((e1.symm k ℓ : ℝ) - (Y⁻¹ *ᵥ ![c * x]) ℓ))
            (Y *ᵥ fun ℓ ↦ ((e1.symm k ℓ : ℝ) - (Y⁻¹ *ᵥ ![c * x]) ℓ)) =
            c * ((k : ℝ) - x) ^ 2 := by
        have hY0 : Y 0 0 = c := rfl
        have hq (M : Matrix (Fin 1) (Fin 1) ℝ) (v : Fin 1 → ℝ) :
            dotProduct v (M *ᵥ v) = M 0 0 * (v 0) ^ 2 := by
          simp [dotProduct, Matrix.mulVec]; ring
        rw [hq]
        rw [he0, hsub, hY0]
      rw [hdot]; ring
    have hnorm := congrArg Norm.norm hjac
    rw [hlhs, Complex.norm_real,
      Real.norm_of_nonneg (tsum_nonneg fun _ ↦ (Real.exp_pos _).le), norm_mul,
      Complex.norm_real, hY_det] at hnorm
    have hpref_pos : 0 ≤ (2 * Real.pi) ^ 1 /
        ((4 * Real.pi) ^ ((1 : ℝ) / 2) * c ^ ((1 : ℝ) / 2)) := by positivity
    rw [show ((1 : ℕ) : ℝ) / 2 = (1 : ℝ) / 2 by norm_num, Real.norm_of_nonneg hpref_pos] at hnorm
    have hpref_eq :
        (2 * Real.pi) ^ 1 / ((4 * Real.pi) ^ ((1 : ℝ) / 2) * c ^ ((1 : ℝ) / 2)) =
          Real.sqrt Real.pi * c ^ (-(1 : ℝ) / 2) := by
      have h4pi : (4 * Real.pi) ^ ((1 : ℝ) / 2) = 2 * Real.sqrt Real.pi := by
        rw [← Real.sqrt_eq_rpow, show (4 : ℝ) * Real.pi = 2 ^ 2 * Real.pi by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      rw [pow_one, h4pi, show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hc.le]
      have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hsq_pi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
        Real.mul_self_sqrt Real.pi_pos.le
      field_simp [hsp, (Real.rpow_pos_of_pos hc (1 / 2)).ne']
      rw [show Real.sqrt Real.pi ^ 2 = Real.sqrt Real.pi * Real.sqrt Real.pi by ring, hsq_pi]
    have hrhs_le :
        ‖∑' a : Fin 1 → ℤ,
          Complex.exp (-(((2 * Real.pi) ^ 2 / 4 : ℝ) : ℂ) *
              (dotProduct (fun ℓ ↦ (a ℓ : ℝ)) (Y⁻¹ *ᵥ fun ℓ ↦ (a ℓ : ℝ)) : ℝ) +
            2 * Real.pi * Complex.I *
              (dotProduct (fun ℓ ↦ (a ℓ : ℝ)) (Y⁻¹ *ᵥ ![c * x]) : ℝ))‖ ≤
          ∑' k : ℤ, Real.exp (-(1 / 2 : ℝ) * (k : ℝ) ^ 2) := by
      have hdom_a : Summable fun a : Fin 1 → ℤ ↦
          Real.exp (-(1 / 2 : ℝ) * (a 0 : ℝ) ^ 2) := by
        rw [← e1.symm.summable_iff]
        exact summable_exp_neg_half_sq
      have hterm_a : ∀ a : Fin 1 → ℤ,
          ‖Complex.exp (-(((2 * Real.pi) ^ 2 / 4 : ℝ) : ℂ) *
              (dotProduct (fun ℓ ↦ (a ℓ : ℝ)) (Y⁻¹ *ᵥ fun ℓ ↦ (a ℓ : ℝ)) : ℝ) +
            2 * Real.pi * Complex.I *
              (dotProduct (fun ℓ ↦ (a ℓ : ℝ)) (Y⁻¹ *ᵥ ![c * x]) : ℝ))‖ ≤
            Real.exp (-(1 / 2 : ℝ) * (a 0 : ℝ) ^ 2) := fun a ↦ by
        rw [Complex.norm_exp]
        have hre :
            (-(((2 * Real.pi) ^ 2 / 4 : ℝ) : ℂ) *
              (dotProduct (fun ℓ ↦ (a ℓ : ℝ)) (Y⁻¹ *ᵥ fun ℓ ↦ (a ℓ : ℝ)) : ℝ) +
              2 * Real.pi * Complex.I *
                (dotProduct (fun ℓ ↦ (a ℓ : ℝ)) (Y⁻¹ *ᵥ ![c * x]) : ℝ)).re =
              -(Real.pi ^ 2 / c) * (a 0 : ℝ) ^ 2 := by
          rw [hY_inv]
          have hd1 : dotProduct (fun ℓ ↦ (a ℓ : ℝ))
              (Matrix.of ![![c⁻¹]] *ᵥ fun ℓ ↦ (a ℓ : ℝ)) = c⁻¹ * (a 0 : ℝ) ^ 2 := by
            simp [dotProduct, Matrix.mulVec]; ring
          have hd2 : dotProduct (fun ℓ ↦ (a ℓ : ℝ)) (Matrix.of ![![c⁻¹]] *ᵥ ![c * x]) =
              (a 0 : ℝ) * x := by
            simp [dotProduct, Matrix.mulVec, inv_mul_cancel_left₀ hc.ne']
          rw [hd1, hd2,
            show -(((2 * Real.pi) ^ 2 / 4 : ℝ) : ℂ) * ((c⁻¹ * (a 0 : ℝ) ^ 2 : ℝ) : ℂ) +
              2 * Real.pi * Complex.I * (((a 0 : ℝ) * x : ℝ) : ℂ) =
              ((-(Real.pi ^ 2 / c) * (a 0 : ℝ) ^ 2 : ℝ) : ℂ) +
                ((2 * Real.pi * ((a 0 : ℝ) * x) : ℝ) : ℂ) * Complex.I by
            push_cast; ring]
          rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_re, Complex.I_im]
          ring
        rw [hre]
        refine Real.exp_le_exp.mpr ?_
        have hpi_c : (1 / 2 : ℝ) ≤ Real.pi ^ 2 / c := by
          have hpi2 : (1 / 2 : ℝ) * c ≤ Real.pi ^ 2 := by
            have h2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
            nlinarith
          exact (le_div_iff₀ hc).mpr hpi2
        nlinarith [sq_nonneg (a 0 : ℝ)]
      have hsum_norm : Summable fun a : Fin 1 → ℤ ↦
          ‖Complex.exp (-(((2 * Real.pi) ^ 2 / 4 : ℝ) : ℂ) *
              (dotProduct (fun ℓ ↦ (a ℓ : ℝ)) (Y⁻¹ *ᵥ fun ℓ ↦ (a ℓ : ℝ)) : ℝ) +
            2 * Real.pi * Complex.I *
              (dotProduct (fun ℓ ↦ (a ℓ : ℝ)) (Y⁻¹ *ᵥ ![c * x]) : ℝ))‖ :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_a hdom_a
      calc ‖∑' a : Fin 1 → ℤ, _‖
          ≤ ∑' a : Fin 1 → ℤ, ‖_‖ := norm_tsum_le_tsum_norm hsum_norm
        _ ≤ ∑' a : Fin 1 → ℤ, Real.exp (-(1 / 2 : ℝ) * (a 0 : ℝ) ^ 2) :=
            hsum_norm.tsum_le_tsum hterm_a hdom_a
        _ = ∑' k : ℤ, Real.exp (-(1 / 2 : ℝ) * (k : ℝ) ^ 2) := by
            rw [← e1.symm.tsum_eq]; rfl
    rw [hpref_eq] at hnorm
    have hc_rpow_pos : 0 < c ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hc _
    calc (∑' k : ℤ, Real.exp (-c * ((k : ℝ) - x) ^ 2))
        ≤ (Real.sqrt Real.pi * c ^ (-(1 : ℝ) / 2)) *
            ∑' k : ℤ, Real.exp (-(1 / 2 : ℝ) * (k : ℝ) ^ 2) := by
          rw [hnorm]
          exact mul_le_mul_of_nonneg_left hrhs_le (by positivity)
      _ = (Real.sqrt Real.pi * ∑' k : ℤ, Real.exp (-(1 / 2 : ℝ) * (k : ℝ) ^ 2)) *
            c ^ (-(1 : ℝ) / 2) := by ring
      _ ≤ thetaBoundConst * c ^ (-(1 : ℝ) / 2) := by
          rw [thetaBoundConst_eq_max]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) hc_rpow_pos.le
      _ ≤ thetaBoundConst * (1 + c ^ (-(1 : ℝ) / 2)) := by nlinarith

private lemma one_add_pow_le_two_pow_mul {d : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    (1 + x) ^ d ≤ (2 : ℝ) ^ d * (1 + x ^ d) := by
  by_cases hx1 : x ≤ 1
  · have h1 : (1 + x) ^ d ≤ (2 : ℝ) ^ d :=
      pow_le_pow_left₀ (by linarith) (by linarith) d
    have hxd : 0 ≤ x ^ d := pow_nonneg hx d
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ d := by positivity
    nlinarith
  · push Not at hx1
    have h1 : (1 + x) ^ d ≤ (2 * x) ^ d :=
      pow_le_pow_left₀ (by linarith) (by linarith) d
    rw [mul_pow] at h1
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ d := by positivity
    nlinarith

private lemma add_rpow_neg_le_mul_rpow {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r) :
    (a + b) ^ (-r) ≤ (2 : ℝ) ^ (-r) * a ^ (-r / 2) * b ^ (-r / 2) := by
  have hamgm : 2 * Real.sqrt (a * b) ≤ a + b := by
    have hsq : 0 ≤ (Real.sqrt a - Real.sqrt b) ^ 2 := sq_nonneg _
    rw [sub_sq, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le, mul_assoc, ← Real.sqrt_mul ha.le] at hsq
    linarith
  have hpos : 0 < 2 * Real.sqrt (a * b) := mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos ha hb))
  have hle : (a + b) ^ (-r) ≤ (2 * Real.sqrt (a * b)) ^ (-r) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_neg hpos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hpos r) (Real.rpow_le_rpow hpos.le hamgm hr)
  refine hle.trans (le_of_eq ?_)
  rw [Real.mul_rpow two_pos.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
    Real.mul_rpow ha.le hb.le,
    Real.mul_rpow (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg hb.le _),
    ← Real.rpow_mul ha.le, ← Real.rpow_mul hb.le]
  rw [show (1 / 2 : ℝ) * -r = -r / 2 by ring]
  ring

private lemma integrableOn_posOrthant_prod :
    ∀ {I : ℕ} (f : Fin I → ℝ → ℝ), (∀ i, IntegrableOn (f i) (Ioi 0)) →
      IntegrableOn (fun u : Fin I → ℝ ↦ ∏ i : Fin I, f i (u i)) (posOrthant I)
  | 0, f, _ => by
    have hset : posOrthant 0 = Set.univ := by ext u; simp [posOrthant_def]
    rw [hset, integrableOn_univ]
    simp
  | m + 1, f, hf => by
    let e : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0
    have he_mp : MeasurePreserving e volume volume :=
      volume_preserving_piFinSuccAbove (fun _ ↦ ℝ) 0
    have hpre : e ⁻¹' (Ioi (0 : ℝ) ×ˢ posOrthant m) = posOrthant (m + 1) := by
      ext u
      simp only [mem_preimage, mem_prod, mem_Ioi, mem_posOrthant, e,
        MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply]
      exact ⟨fun ⟨h0, hs⟩ i ↦ Fin.cases h0 hs i, fun h ↦ ⟨h 0, fun j ↦ h j.succ⟩⟩
    have hprod : IntegrableOn (fun q : ℝ × (Fin m → ℝ) ↦
        f 0 q.1 * ∏ j : Fin m, f j.succ (q.2 j)) (Ioi (0 : ℝ) ×ˢ posOrthant m) := by
      rw [IntegrableOn, Measure.volume_eq_prod ℝ (Fin m → ℝ),
        ← Measure.prod_restrict]
      exact (hf 0).mul_prod (integrableOn_posOrthant_prod (fun j ↦ f j.succ) fun j ↦ hf j.succ)
    have hcomp := (he_mp.integrableOn_comp_preimage e.measurableEmbedding).mpr hprod
    rw [hpre] at hcomp
    refine hcomp.congr_fun (fun u _ ↦ ?_) (measurableSet_posOrthant (m + 1))
    simp only [Function.comp_apply, e, MeasurableEquiv.piFinSuccAbove_apply,
      Fin.insertNthEquiv_symm_apply]
    exact (Fin.prod_univ_succ fun i ↦ f i (u i)).symm

private lemma aestronglyMeasurable_compactifiedSimplifiedIntegrand (Dnc : ℕ) {d n L : ℕ}
    (C_G : ℝ) (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n)))
    (hT : IsTrailingSpanningTree G) (mass : Fin (L + n) → ℝ)
    {Llen : Fin d → ℝ} (hLlen : ∀ α, 0 < Llen α)
    (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ) :
    AEStronglyMeasurable (compactifiedSimplifiedIntegrand Dnc C_G G mass Llen p np)
      (volume.restrict (posOrthant (L + n))) := by
  let D : ℝ := ((Dnc + d : ℕ) : ℝ)
  let P := fullExternalMomentum Llen p np
  let g : (Fin (L + n) → ℝ) → ℝ := fun u ↦
    (((C_G : ℂ) *
      ((Real.exp (- ∑ i : Fin (L + n), u i * (mass i) ^ 2) /
        (4 * Real.pi) ^ (D * (L : ℝ) / 2) : ℝ) : ℂ) *
      ((Real.exp (- (symanzikVTree G u P / symanzikUTree G u)) /
        (symanzikUTree G u) ^ (D / 2) : ℝ) : ℂ) *
      ∑' w : Fin d → Fin L → ℤ,
        Complex.exp
          (- ((∑ α : Fin d, (Llen α) ^ 2 / (4 * symanzikUTree G u) *
                dotProduct (fun ℓ ↦ (w α ℓ : ℝ))
                  (adjugateLoopMatrix G u *ᵥ fun ℓ ↦ (w α ℓ : ℝ)) : ℝ) : ℂ) +
            (2 * Real.pi * Complex.I / (symanzikUTree G u : ℂ)) *
              ((∑ α : Fin d,
                dotProduct (fun ℓ ↦ (w α ℓ : ℝ))
                  (adjugateLoopMatrix G u *ᵥ
                    loopLinearVec G u (fun v ↦ (np α v : ℝ))) : ℝ) : ℂ)))).re
  have hU_meas : Measurable (symanzikUTree G) := by
    rw [show symanzikUTree G = _ from funext (symanzikUTree_def G)]
    fun_prop
  have hV_meas : Measurable (fun u ↦ symanzikVTree G u P) := by
    rw [show (fun u ↦ symanzikVTree G u P) = _ from funext fun u ↦ symanzikVTree_def G u P]
    fun_prop
  have hA_meas : ∀ ℓ₁ ℓ₂ : Fin L, Measurable (fun u ↦ adjugateLoopMatrix G u ℓ₁ ℓ₂) := by
    intro ℓ₁ ℓ₂
    simp only [adjugateLoopMatrix_def, Matrix.adjugate_apply, Matrix.det_apply']
    refine Finset.measurable_sum _ fun σ _ ↦ Measurable.mul measurable_const ?_
    refine Finset.measurable_prod _ fun j _ ↦ ?_
    simp only [Matrix.updateRow_apply]
    by_cases hj : σ j = ℓ₂
    · simp [hj]
    · simp only [hj, ↓reduceIte, loopMatrix_apply]
      fun_prop
  have hB_meas : ∀ (α : Fin d) (ℓ : Fin L),
      Measurable (fun u ↦ loopLinearVec G u (fun v ↦ (np α v : ℝ)) ℓ) := by
    intro α ℓ
    simp only [loopLinearVec_apply]
    fun_prop
  have hquad_meas : ∀ (α : Fin d) (w : Fin d → Fin L → ℤ),
      Measurable (fun u ↦ dotProduct (fun ℓ ↦ (w α ℓ : ℝ))
        (adjugateLoopMatrix G u *ᵥ fun ℓ ↦ (w α ℓ : ℝ))) := by
    intro α w
    simp only [dotProduct, Matrix.mulVec]
    exact Finset.measurable_sum _ fun ℓ₁ _ ↦
      measurable_const.mul (Finset.measurable_sum _ fun ℓ₂ _ ↦
        (hA_meas ℓ₁ ℓ₂).mul measurable_const)
  have hlin_meas : ∀ (α : Fin d) (w : Fin d → Fin L → ℤ),
      Measurable (fun u ↦ dotProduct (fun ℓ ↦ (w α ℓ : ℝ))
        (adjugateLoopMatrix G u *ᵥ loopLinearVec G u (fun v ↦ (np α v : ℝ)))) := by
    intro α w
    simp only [dotProduct, Matrix.mulVec]
    exact Finset.measurable_sum _ fun ℓ₁ _ ↦
      measurable_const.mul (Finset.measurable_sum _ fun ℓ₂ _ ↦
        (hA_meas ℓ₁ ℓ₂).mul (hB_meas α ℓ₂))
  have htsum_meas : Measurable (fun u ↦ ∑' w : Fin d → Fin L → ℤ,
      Complex.exp
        (- ((∑ α : Fin d, (Llen α) ^ 2 / (4 * symanzikUTree G u) *
              dotProduct (fun ℓ ↦ (w α ℓ : ℝ))
                (adjugateLoopMatrix G u *ᵥ fun ℓ ↦ (w α ℓ : ℝ)) : ℝ) : ℂ) +
          (2 * Real.pi * Complex.I / (symanzikUTree G u : ℂ)) *
            ((∑ α : Fin d,
              dotProduct (fun ℓ ↦ (w α ℓ : ℝ))
                (adjugateLoopMatrix G u *ᵥ
                  loopLinearVec G u (fun v ↦ (np α v : ℝ))) : ℝ) : ℂ))) := by
    refine Measurable.tsum fun w ↦ Complex.continuous_exp.measurable.comp ?_
    refine Measurable.add ?_ ?_
    · refine Measurable.neg (Complex.continuous_ofReal.measurable.comp ?_)
      exact Finset.measurable_sum _ fun α _ ↦
        (measurable_const.div (measurable_const.mul hU_meas)).mul (hquad_meas α w)
    · exact (measurable_const.div (Complex.continuous_ofReal.measurable.comp hU_meas)).mul
        (Complex.continuous_ofReal.measurable.comp
          (Finset.measurable_sum _ fun α _ ↦ hlin_meas α w))
  have hg_meas : Measurable g := by
    refine Complex.continuous_re.measurable.comp ?_
    refine (((measurable_const.mul ?_).mul ?_).mul htsum_meas)
    · refine Complex.continuous_ofReal.measurable.comp ?_
      fun_prop
    · refine Complex.continuous_ofReal.measurable.comp ?_
      exact (Real.continuous_exp.measurable.comp (Measurable.neg (hV_meas.div hU_meas))).div
        (hU_meas.pow_const _)
  refine hg_meas.aemeasurable.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_posOrthant (L + n))] with u hu
  have hu_pos : ∀ i, 0 < u i := mem_posOrthant.mp hu
  have hconn := spanningTreeFinset_nonempty_of_trailing hT
  have hU_eq : symanzikUTree G u = symanzikU G u :=
    (symanzikU_eq_symanzikUTree G fun i ↦ (hu_pos i).ne').symm
  have hV_eq : symanzikVTree G u P = symanzikV G u P :=
    (symanzikV_eq_symanzikVTree G hconn hu_pos P).symm
  have hnb := compactifiedSimplifiedIntegrand_eq_nearBulkIntegrand Dnc C_G G hT mass hLlen p np hu
  have hre := congrArg Complex.re hnb
  rw [Complex.ofReal_re] at hre
  rw [hre]
  dsimp only [g, P, D]
  rw [nearBulkIntegrand_def, hU_eq, hV_eq]

/-- Integer 1D Gaussian lattice sum upper bound used for multi-loop positive-orthant domination. -/
theorem tsum_exp_neg_mul_sub_sq_le_bound {c : ℝ} (hc : 0 < c) (x : ℝ) :
    (∑' k : ℤ, Real.exp (-c * ((k : ℝ) - x) ^ 2)) ≤
      thetaBoundConst * (1 + c ^ (-(1 : ℝ) / 2)) :=
  tsum_exp_neg_mul_sub_sq_le hc x

/-- Upper bound on `(1 + x)^d` by `2^d * (1 + x^d)` for `0 ≤ x`. -/
theorem one_add_pow_le_two_pow_mul_self {d : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    (1 + x) ^ d ≤ (2 : ℝ) ^ d * (1 + x ^ d) :=
  one_add_pow_le_two_pow_mul hx

/-- AM-GM bound `(a + b)^(-r) ≤ 2^(-r) * a^(-r/2) * b^(-r/2)` for `0 < a, b` and `0 ≤ r`. -/
theorem add_rpow_neg_le_mul_rpow_half {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r) :
    (a + b) ^ (-r) ≤ (2 : ℝ) ^ (-r) * a ^ (-r / 2) * b ^ (-r / 2) :=
  add_rpow_neg_le_mul_rpow ha hb hr

/-- Positive-orthant integrability for finite products of univariate integrable functions. -/
theorem integrableOn_posOrthant_fin_prod {I : ℕ} (f : Fin I → ℝ → ℝ)
    (hf : ∀ i, IntegrableOn (f i) (Ioi 0)) :
    IntegrableOn (fun u : Fin I → ℝ ↦ ∏ i : Fin I, f i (u i)) (posOrthant I) :=
  integrableOn_posOrthant_prod f hf

/-- Almost everywhere strong measurability of `compactifiedSimplifiedIntegrand` on
`posOrthant (L + n)` when `IsTrailingSpanningTree G` and `∀ α, 0 < Llen α`. -/
theorem aestronglyMeasurable_compactifiedSimplified (Dnc : ℕ) {d n L : ℕ}
    (C_G : ℝ) (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n)))
    (hT : IsTrailingSpanningTree G) (mass : Fin (L + n) → ℝ)
    {Llen : Fin d → ℝ} (hLlen : ∀ α, 0 < Llen α)
    (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ) :
    AEStronglyMeasurable (compactifiedSimplifiedIntegrand Dnc C_G G mass Llen p np)
      (volume.restrict (posOrthant (L + n))) :=
  aestronglyMeasurable_compactifiedSimplifiedIntegrand Dnc C_G G hT mass hLlen p np

end Helpers

/-! ### 1. One-Loop Fish Diagram (`fishGraph`, `n = 1, L = 1, m = 1`) -/

section Fish

/-- Oriented multigraph for the one-loop two-point fish diagram (`n = 1, L = 1`) on two vertices
(`0` external-left, `1` external-right reference) with internal edges `0: 0 → 1` and `1: 1 → 0`. -/
def fishGraph : DirectedMultigraph (Fin 2) (Fin 2) where
  src := ![0, 1]
  tgt := ![1, 0]

/-- Definitional expansion of `Papers.arxiv_2105_14425.fishGraph`. -/
theorem fishGraph_def : fishGraph = ⟨![0, 1], ![1, 0]⟩ := by rfl

/-- Source vertex map of `Papers.arxiv_2105_14425.fishGraph`. -/
@[simp, grind =]
theorem fishGraph_src (i : Fin 2) : fishGraph.src i = (![0, 1] : Fin 2 → Fin 2) i := by rfl

/-- Target vertex map of `Papers.arxiv_2105_14425.fishGraph`. -/
@[simp, grind =]
theorem fishGraph_tgt (i : Fin 2) : fishGraph.tgt i = (![1, 0] : Fin 2 → Fin 2) i := by rfl

private lemma treeIncidence_fishGraph_det : (treeIncidence fishGraph).det = -1 := by
  decide

/-- The trailing edge `{1}` (`u_2`) forms a spanning tree of `fishGraph`. -/
theorem isTrailingSpanningTree_fishGraph : IsTrailingSpanningTree fishGraph :=
  isTrailingSpanningTree_of_treeIncidence_det_ne_zero fishGraph
    (by rw [treeIncidence_fishGraph_det]; decide)

/-- `fishGraph` admits at least one spanning 1-tree. -/
theorem spanningTreeFinset_fishGraph_nonempty : (spanningTreeFinset fishGraph).Nonempty :=
  spanningTreeFinset_nonempty_of_trailing isTrailingSpanningTree_fishGraph

/-- The underlying undirected multigraph of `fishGraph` is connected. -/
theorem fishGraph_connected : fishGraph.toGraph.Connected :=
  connected_of_trailing isTrailingSpanningTree_fishGraph

private lemma treeIncidenceReal_fishGraph_inv :
    (treeIncidenceReal fishGraph)⁻¹ = Matrix.of ![![(-1 : ℝ)]] := by
  rw [treeIncidenceReal_inv_of_left_inv fishGraph isTrailingSpanningTree_fishGraph
    (Matrix.of ![![-1]]) (by decide)]
  ext i j; fin_cases i; fin_cases j; simp

private lemma loopCycleMatrix_fishGraph :
    loopCycleMatrix fishGraph = Matrix.of ![![(-1 : ℝ)]] := by
  rw [loopCycleMatrix_def, treeIncidenceReal_fishGraph_inv]
  ext v₀ ℓ; fin_cases v₀; fin_cases ℓ
  rw [Matrix.mul_apply, Fin.sum_univ_one]
  have hinc : loopIncidenceReal fishGraph 0 0 = 1 := by
    rw [loopIncidenceReal_apply, incidenceMatrix_apply]
    norm_num [fishGraph_src, fishGraph_tgt]
  change (Matrix.of ![![(-1 : ℝ)]] : Matrix (Fin 1) (Fin 1) ℝ) 0 0 *
      loopIncidenceReal fishGraph 0 0 = -1
  rw [hinc]; simp

/-- Loop-eliminated `1 × 1` Todorov matrix `M(u) = ![![u 0 + u 1]]` of `fishGraph` (Eq. 682). -/
theorem loopMatrix_fishGraph (u : Fin 2 → ℝ) :
    loopMatrix fishGraph u = Matrix.of ![![u 0 + u 1]] := by
  ext ℓ₁ ℓ₂
  rw [loopMatrix_apply, loopCycleMatrix_fishGraph]
  fin_cases ℓ₁; fin_cases ℓ₂; simp

/-- Classical `1 × 1` adjugate loop matrix `A(u) = ![![1]]` of `fishGraph` (Eq. 683). -/
theorem adjugateLoopMatrix_fishGraph (u : Fin 2 → ℝ) :
    adjugateLoopMatrix fishGraph u = Matrix.of ![![1]] := by
  rw [adjugateLoopMatrix_def]
  ext ℓ₁ ℓ₂; fin_cases ℓ₁; fin_cases ℓ₂; simp [Matrix.adjugate_apply]

/-- Loop linear vector `B(u, ![ω]) = ![u 1 * ω]` of `fishGraph` (Eq. 684). -/
theorem loopLinearVec_fishGraph (u : Fin 2 → ℝ) (ω : ℝ) :
    loopLinearVec fishGraph u ![ω] = ![u 1 * ω] := by
  ext ℓ
  rw [loopLinearVec_apply, loopCycleMatrix_fishGraph, treeIncidenceReal_fishGraph_inv]
  fin_cases ℓ; simp [Matrix.mulVec, dotProduct]

/-- First Symanzik polynomial `U(u) = u_1 + u_2` of `fishGraph` for nonzero Schwinger parameters
(Eq. 680). -/
theorem symanzikU_fishGraph {u : Fin 2 → ℝ} (hu : ∀ i, u i ≠ 0) :
    symanzikU fishGraph u = u 0 + u 1 := by
  rw [symanzikU_eq_det_loopMatrix fishGraph isTrailingSpanningTree_fishGraph hu,
    loopMatrix_fishGraph]
  simp

/-- Spanning 1-tree first Symanzik polynomial `symanzikUTree fishGraph u = u 0 + u 1` for all
`u` (Eq. 680). -/
theorem symanzikUTree_fishGraph (u : Fin 2 → ℝ) :
    symanzikUTree fishGraph u = u 0 + u 1 := by
  refine eq_of_isCoordAffineFn_of_pos
    (F₂ := fun v : Fin 2 → ℝ ↦ v 0 + v 1)
    (isCoordAffineFn_symanzikUTree fishGraph)
    (isCoordAffineFn_of_eq fun v i x ↦ by fin_cases i <;> simp <;> ring)
    (fun v hv ↦ ?_) u
  rw [← symanzikU_eq_symanzikUTree fishGraph fun i ↦ (hv i).ne',
    symanzikU_fishGraph fun i ↦ (hv i).ne']

private lemma symanzikV_fishGraph_unit {u : Fin 2 → ℝ} (hu : ∀ i, 0 < u i) :
    symanzikV fishGraph u (fun v : Fin 1 ↦ if v = 0 then (1 : ℝ) else 0) = u 0 * u 1 := by
  have he0 : (fun v : Fin 1 ↦ if v = 0 then (1 : ℝ) else 0) = ![1] := by
    ext v; fin_cases v; rfl
  rw [he0, symanzikV_eq_symanzikU_mul_treeQuadForm_sub fishGraph
    isTrailingSpanningTree_fishGraph hu,
    symanzikU_fishGraph fun i ↦ (hu i).ne', loopLinearVec_fishGraph,
    adjugateLoopMatrix_fishGraph, treeQuadForm_apply, treeIncidenceReal_fishGraph_inv]
  simp [Matrix.mulVec, dotProduct]; ring

/-- Second Symanzik polynomial `V(![Q]; u) = ‖Q‖² (u_1 u_2)` of `fishGraph` for strictly positive
Schwinger parameters (Eq. 681). -/
theorem symanzikV_fishGraph {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : Fin 2 → ℝ} (hu : ∀ i, 0 < u i) (Q : E) :
    symanzikV fishGraph u ![Q] = ‖Q‖ ^ 2 * (u 0 * u 1) := by
  rw [symanzikV_single_source fishGraph u Q ![Q] rfl (fun v hv ↦ by fin_cases v; contradiction),
    symanzikV_fishGraph_unit hu]

/-- Spanning 2-tree second Symanzik polynomial `symanzikVTree fishGraph u ![Q]` for all `u`
(Eq. 681). -/
theorem symanzikVTree_fishGraph {E : Type*} [NormedAddCommGroup E]
    (u : Fin 2 → ℝ) (Q : E) :
    symanzikVTree fishGraph u ![Q] = ‖Q‖ ^ 2 * (u 0 * u 1) := by
  rw [symanzikVTree_single_source fishGraph u Q ![Q] rfl
    (fun v hv ↦ by fin_cases v; contradiction)]
  congr 1
  refine eq_of_isCoordAffineFn_of_pos
    (F₂ := fun v : Fin 2 → ℝ ↦ v 0 * v 1)
    (isCoordAffineFn_symanzikVTree fishGraph (fun v : Fin 1 ↦ if v = 0 then (1 : ℝ) else 0))
    (isCoordAffineFn_of_eq fun v i x ↦ by fin_cases i <;> simp <;> ring)
    (fun v hv ↦ ?_) u
  rw [← symanzikV_eq_symanzikVTree fishGraph spanningTreeFinset_fishGraph_nonempty hv,
    symanzikV_fishGraph_unit hv]

private lemma sectorCoord_one_eq (s : ℝ) (t : Fin 1 → ℝ) :
    sectorCoord 1 s t 0 = s * t 0 ∧ sectorCoord 1 s t 1 = s * (1 - t 0) := by
  exact ⟨by simp [sectorCoord_succ, Fin.snoc],
    by simp [sectorCoord_succ, Fin.snoc]⟩

/-- Sectorized first Symanzik polynomial `symanzikUTree fishGraph (sectorCoord 1 s t) = s` for all
`(s, t)` (Eq. 680). -/
theorem symanzikUTree_fishGraph_sectorCoord (s : ℝ) (t : Fin 1 → ℝ) :
    symanzikUTree fishGraph (sectorCoord 1 s t) = s := by
  obtain ⟨h0, h1⟩ := sectorCoord_one_eq s t
  rw [symanzikUTree_fishGraph, h0, h1]; ring

/-- Sectorized first Symanzik polynomial `symanzikU fishGraph (sectorCoord 1 s t) = s` on
`(0, ∞) × (0, 1)^1` (Eq. 680). -/
theorem symanzikU_fishGraph_sectorCoord {s : ℝ} (hs : 0 < s) {t : Fin 1 → ℝ}
    (ht : t ∈ unitCube 1) :
    symanzikU fishGraph (sectorCoord 1 s t) = s := by
  rw [symanzikU_eq_symanzikUTree fishGraph
    fun i ↦ (sectorCoord_pos 1 hs (mem_unitCube.mp ht) i).ne',
    symanzikUTree_fishGraph_sectorCoord]

/-- Sectorized second Symanzik polynomial `symanzikVTree fishGraph (sectorCoord 1 s t) ![Q]` for
all `(s, t)` (Eq. 681). -/
theorem symanzikVTree_fishGraph_sectorCoord {E : Type*} [NormedAddCommGroup E]
    (s : ℝ) (t : Fin 1 → ℝ) (Q : E) :
    symanzikVTree fishGraph (sectorCoord 1 s t) ![Q] =
      ‖Q‖ ^ 2 * (s ^ 2 * (t 0 * (1 - t 0))) := by
  obtain ⟨h0, h1⟩ := sectorCoord_one_eq s t
  rw [symanzikVTree_fishGraph, h0, h1]; ring

/-- Sectorized second Symanzik polynomial `symanzikV fishGraph (sectorCoord 1 s t) ![Q]` on
`(0, ∞) × (0, 1)^1` (Eq. 681). -/
theorem symanzikV_fishGraph_sectorCoord {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {s : ℝ} (hs : 0 < s) {t : Fin 1 → ℝ} (ht : t ∈ unitCube 1) (Q : E) :
    symanzikV fishGraph (sectorCoord 1 s t) ![Q] =
      ‖Q‖ ^ 2 * (s ^ 2 * (t 0 * (1 - t 0))) := by
  rw [symanzikV_eq_symanzikVTree fishGraph spanningTreeFinset_fishGraph_nonempty
    (sectorCoord_pos 1 hs (mem_unitCube.mp ht)), symanzikVTree_fishGraph_sectorCoord]

/-- Sectorized loop matrix `M(u(s, t)) = ![![s]]` of `fishGraph` (Eq. 682). -/
theorem loopMatrix_fishGraph_sectorCoord (s : ℝ) (t : Fin 1 → ℝ) :
    loopMatrix fishGraph (sectorCoord 1 s t) = Matrix.of ![![s]] := by
  obtain ⟨h0, h1⟩ := sectorCoord_one_eq s t
  rw [loopMatrix_fishGraph, h0, h1]
  ext ℓ₁ ℓ₂; fin_cases ℓ₁; fin_cases ℓ₂; simp; ring

/-- Sectorized adjugate loop matrix `A(u(s, t)) = ![![1]]` of `fishGraph` (Eq. 683). -/
theorem adjugateLoopMatrix_fishGraph_sectorCoord (s : ℝ) (t : Fin 1 → ℝ) :
    adjugateLoopMatrix fishGraph (sectorCoord 1 s t) = Matrix.of ![![1]] :=
  adjugateLoopMatrix_fishGraph _

/-- Sectorized loop linear vector `B(u(s, t), ![ω]) = ![s * (1 - t 0) * ω]` of `fishGraph`
(Eq. 684). -/
theorem loopLinearVec_fishGraph_sectorCoord (s : ℝ) (t : Fin 1 → ℝ) (ω : ℝ) :
    loopLinearVec fishGraph (sectorCoord 1 s t) ![ω] = ![s * (1 - t 0) * ω] := by
  obtain ⟨_, h1⟩ := sectorCoord_one_eq s t
  rw [loopLinearVec_fishGraph, h1]

/-- Barred first Symanzik polynomial `barredU fishGraph t = 1` on `(0, 1)^1` (Eq. 680). -/
theorem barredU_fishGraph {t : Fin 1 → ℝ} (ht : t ∈ unitCube 1) :
    barredU fishGraph t = 1 := by
  rw [barredU_def, unitSectorCoord_def, symanzikU_fishGraph_sectorCoord zero_lt_one ht]

/-- Barred second Symanzik polynomial `barredV fishGraph ![Q] t = ‖Q‖² t(1 - t)` on `(0, 1)^1`
(Eq. 681). -/
theorem barredV_fishGraph {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Q : E) {t : Fin 1 → ℝ} (ht : t ∈ unitCube 1) :
    barredV fishGraph ![Q] t = ‖Q‖ ^ 2 * (t 0 * (1 - t 0)) := by
  rw [barredV_def, unitSectorCoord_def, symanzikV_fishGraph_sectorCoord zero_lt_one ht Q]
  ring

/-- Barred loop matrix `barredM rfl fishGraph t = ![![1]]` (Eq. 682). -/
theorem barredM_fishGraph (t : Fin 1 → ℝ) :
    barredM rfl fishGraph t = Matrix.of ![![1]] := by
  rw [barredM_def]
  exact loopMatrix_fishGraph_sectorCoord 1 t

/-- Barred adjugate matrix `barredA rfl fishGraph t = ![![1]]` (Eq. 683). -/
theorem barredA_fishGraph (t : Fin 1 → ℝ) :
    barredA rfl fishGraph t = Matrix.of ![![1]] := by
  rw [barredA_def]
  exact adjugateLoopMatrix_fishGraph _

/-- Barred loop linear vector `barredBtilde rfl fishGraph np t = ![(1 - t 0) * np 0]` (Eq. 684). -/
theorem barredBtilde_fishGraph (np : Fin 1 → ℤ) (t : Fin 1 → ℝ) :
    barredBtilde rfl fishGraph np t = ![(1 - t 0) * (np 0 : ℝ)] := by
  have hnp : (fun v : Fin 1 ↦ (np v : ℝ)) = ![(np 0 : ℝ)] := by ext v; fin_cases v; rfl
  rw [barredBtilde_def, hnp]
  change loopLinearVec fishGraph (sectorCoord 1 1 t) ![(np 0 : ℝ)] = _
  rw [loopLinearVec_fishGraph_sectorCoord]
  ext ℓ; fin_cases ℓ; simp

/-- **Positive-Orthant Integrability of the Fish Diagram**: for massive propagators
(`∀ i, 0 < mass i`), positive compactification radii (`∀ α, 0 < Llen α`), and total dimension
`((Dnc + d : ℕ) : ℝ) / 2 < 2` (`Dnc + d < 4`), `compactifiedSimplifiedIntegrand` of `fishGraph`
is integrable on `posOrthant 2`. -/
theorem integrableOn_compactifiedSimplifiedIntegrand_fishGraph (Dnc : ℕ) {d : ℕ} (C_G : ℝ)
    {mass : Fin 2 → ℝ} (hmass : ∀ i, 0 < mass i) {Llen : Fin d → ℝ} (hLlen : ∀ α, 0 < Llen α)
    (p : Fin 1 → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin 1 → ℤ)
    (hD : ((Dnc + d : ℕ) : ℝ) / 2 < 2) :
    IntegrableOn (compactifiedSimplifiedIntegrand Dnc C_G fishGraph mass Llen p np)
      (posOrthant 2) := by
  let r₁ : ℝ := (Dnc : ℝ) / 2
  let r₂ : ℝ := ((Dnc + d : ℕ) : ℝ) / 2
  have hle_D : r₁ ≤ r₂ := by
    dsimp only [r₁, r₂]
    have hnat : (Dnc : ℝ) ≤ ((Dnc + d : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right Dnc d
    linarith
  have hr₂_lt : r₂ < 2 := hD
  have hr₁_lt : r₁ < 2 := lt_of_le_of_lt hle_D hr₂_lt
  have hν₁ : 0 < 1 - r₁ / 2 := by linarith
  have hν₂ : 0 < 1 - r₂ / 2 := by linarith
  let K : ℝ := |C_G| / (4 * Real.pi) ^ ((Dnc : ℝ) * (1 : ℝ) / 2) *
    (∏ α : Fin d, (1 / (Llen α) ^ 1) *
      (thetaBoundConst * max 1 ((4 * Real.pi ^ 2 / (Llen α) ^ 2) ^ (-(1 : ℝ) / 2)))) *
    (2 : ℝ) ^ d
  have hK_nn : 0 ≤ K := by
    dsimp only [K]
    refine mul_nonneg (mul_nonneg (by positivity) ?_) (by positivity)
    exact Finset.prod_nonneg fun α _ ↦
      mul_nonneg (one_div_nonneg.mpr (pow_nonneg (hLlen α).le 1))
        (mul_nonneg thetaBoundConst_pos.le (le_max_of_le_left zero_le_one))
  let maj₁ : (Fin 2 → ℝ) → ℝ := fun u ↦
    ∏ i : Fin 2, u i ^ ((1 - r₁ / 2) - 1) * Real.exp (-(mass i) ^ 2 * u i)
  let maj₂ : (Fin 2 → ℝ) → ℝ := fun u ↦
    ∏ i : Fin 2, u i ^ ((1 - r₂ / 2) - 1) * Real.exp (-(mass i) ^ 2 * u i)
  have hmaj_int : IntegrableOn (fun u ↦
      K * ((2 : ℝ) ^ (-r₁) * maj₁ u + (2 : ℝ) ^ (-r₂) * maj₂ u)) (posOrthant 2) := by
    refine (((integrableOn_posOrthant_prod _ fun i ↦
        integrableOn_Ioi_rpow_sub_one_mul_exp_neg hν₁ (sq_pos_of_pos (hmass i))).const_mul _).add
      ((integrableOn_posOrthant_prod _ fun i ↦
        integrableOn_Ioi_rpow_sub_one_mul_exp_neg hν₂
          (sq_pos_of_pos (hmass i))).const_mul _)).const_mul K
  refine Integrable.mono' hmaj_int
    (aestronglyMeasurable_compactifiedSimplifiedIntegrand Dnc C_G fishGraph
      isTrailingSpanningTree_fishGraph mass hLlen p np) ?_
  filter_upwards [ae_restrict_mem (measurableSet_posOrthant 2)] with u hu
  have hu_pos : ∀ i, 0 < u i := mem_posOrthant.mp hu
  have hU_eq : symanzikU fishGraph u = u 0 + u 1 := symanzikU_fishGraph fun i ↦ (hu_pos i).ne'
  have hU_pos : 0 < u 0 + u 1 := add_pos (hu_pos 0) (hu_pos 1)
  have hV_nn : 0 ≤ symanzikV fishGraph u (fullExternalMomentum Llen p np) := by
    rw [symanzikV_eq_symanzikVTree fishGraph spanningTreeFinset_fishGraph_nonempty hu_pos,
      symanzikVTree_def]
    exact Finset.sum_nonneg fun S _ ↦
      mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun i _ ↦ (hu_pos i).le)
  have hexpV_le : Real.exp (-(symanzikV fishGraph u (fullExternalMomentum Llen p np) /
      symanzikU fishGraph u)) ≤ 1 := by
    rw [hU_eq, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (div_nonneg hV_nn hU_pos.le)
  let e1 : (Fin 1 → ℤ) ≃ ℤ := Equiv.funUnique (Fin 1) ℤ
  have htheta_α : ∀ α : Fin d,
      (1 / (Llen α) ^ 1) *
        (∑' w : Fin 1 → ℤ,
          Real.exp (-(4 * Real.pi ^ 2 / (Llen α) ^ 2) *
            dotProduct
              (fun ℓ ↦ (w ℓ : ℝ) -
                ((loopMatrix fishGraph u)⁻¹ *ᵥ loopLinearVec fishGraph u (fun v ↦ (np α v : ℝ))) ℓ)
              (loopMatrix fishGraph u *ᵥ
                fun ℓ ↦ (w ℓ : ℝ) -
                  ((loopMatrix fishGraph u)⁻¹ *ᵥ
                    loopLinearVec fishGraph u (fun v ↦ (np α v : ℝ))) ℓ))) ≤
        ((1 / (Llen α) ^ 1) *
          (thetaBoundConst * max 1 ((4 * Real.pi ^ 2 / (Llen α) ^ 2) ^ (-(1 : ℝ) / 2)))) *
          (1 + (u 0 + u 1) ^ (-(1 : ℝ) / 2)) := by
    intro α
    have hLα : 0 < Llen α := hLlen α
    let cα : ℝ := 4 * Real.pi ^ 2 / (Llen α) ^ 2
    have hcα : 0 < cα := by positivity
    let xα : ℝ :=
      ((loopMatrix fishGraph u)⁻¹ *ᵥ loopLinearVec fishGraph u (fun v ↦ (np α v : ℝ))) 0
    have hsum_eq :
        (∑' w : Fin 1 → ℤ,
          Real.exp (-cα *
            dotProduct
              (fun ℓ ↦ (w ℓ : ℝ) -
                ((loopMatrix fishGraph u)⁻¹ *ᵥ loopLinearVec fishGraph u (fun v ↦ (np α v : ℝ))) ℓ)
              (loopMatrix fishGraph u *ᵥ
                fun ℓ ↦ (w ℓ : ℝ) -
                  ((loopMatrix fishGraph u)⁻¹ *ᵥ
                    loopLinearVec fishGraph u (fun v ↦ (np α v : ℝ))) ℓ))) =
          ∑' k : ℤ, Real.exp (-(cα * (u 0 + u 1)) * ((k : ℝ) - xα) ^ 2) := by
      rw [← e1.symm.tsum_eq]
      refine tsum_congr fun k ↦ ?_
      have hdot :
          dotProduct
            (fun ℓ ↦ (e1.symm k ℓ : ℝ) -
              ((loopMatrix fishGraph u)⁻¹ *ᵥ loopLinearVec fishGraph u (fun v ↦ (np α v : ℝ))) ℓ)
            (loopMatrix fishGraph u *ᵥ
              fun ℓ ↦ (e1.symm k ℓ : ℝ) -
                ((loopMatrix fishGraph u)⁻¹ *ᵥ
                  loopLinearVec fishGraph u (fun v ↦ (np α v : ℝ))) ℓ) =
            (u 0 + u 1) * ((k : ℝ) - xα) ^ 2 := by
        have hM0 : (loopMatrix fishGraph u) 0 0 = u 0 + u 1 := by
          rw [loopMatrix_fishGraph]; rfl
        have hxα : ((loopMatrix fishGraph u)⁻¹ *ᵥ
            loopLinearVec fishGraph u (fun v ↦ (np α v : ℝ))) 0 = xα := rfl
        have he0 : e1.symm k 0 = k := rfl
        have hq (M : Matrix (Fin 1) (Fin 1) ℝ) (v : Fin 1 → ℝ) :
            dotProduct v (M *ᵥ v) = M 0 0 * (v 0) ^ 2 := by
          simp [dotProduct, Matrix.mulVec]; ring
        rw [hq]
        rw [he0, hxα, hM0]
      congr 1
      rw [hdot]; ring
    rw [hsum_eq]
    have h1d := tsum_exp_neg_mul_sub_sq_le (mul_pos hcα hU_pos) xα
    rw [Real.mul_rpow hcα.le hU_pos.le] at h1d
    have hm1 : 1 ≤ max 1 (cα ^ (-(1 : ℝ) / 2)) := le_max_left _ _
    have hm2 : cα ^ (-(1 : ℝ) / 2) ≤ max 1 (cα ^ (-(1 : ℝ) / 2)) := le_max_right _ _
    have hU_rpow_nn : 0 ≤ (u 0 + u 1) ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg hU_pos.le _
    have hstep : thetaBoundConst * (1 + cα ^ (-(1 : ℝ) / 2) * (u 0 + u 1) ^ (-(1 : ℝ) / 2)) ≤
        (thetaBoundConst * max 1 (cα ^ (-(1 : ℝ) / 2))) *
          (1 + (u 0 + u 1) ^ (-(1 : ℝ) / 2)) := by
      have hC_nn : 0 ≤ thetaBoundConst := thetaBoundConst_pos.le
      calc thetaBoundConst * (1 + cα ^ (-(1 : ℝ) / 2) * (u 0 + u 1) ^ (-(1 : ℝ) / 2))
          ≤ thetaBoundConst * (max 1 (cα ^ (-(1 : ℝ) / 2)) +
              max 1 (cα ^ (-(1 : ℝ) / 2)) * (u 0 + u 1) ^ (-(1 : ℝ) / 2)) := by
            refine mul_le_mul_of_nonneg_left (add_le_add hm1
              (mul_le_mul_of_nonneg_right hm2 hU_rpow_nn)) hC_nn
        _ = (thetaBoundConst * max 1 (cα ^ (-(1 : ℝ) / 2))) *
              (1 + (u 0 + u 1) ^ (-(1 : ℝ) / 2)) := by ring
    have hinv_nn : 0 ≤ 1 / (Llen α) ^ 1 := by positivity
    calc (1 / (Llen α) ^ 1) * ∑' k : ℤ, Real.exp (-(cα * (u 0 + u 1)) * ((k : ℝ) - xα) ^ 2)
        ≤ (1 / (Llen α) ^ 1) *
            ((thetaBoundConst * max 1 (cα ^ (-(1 : ℝ) / 2))) *
              (1 + (u 0 + u 1) ^ (-(1 : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_left (h1d.trans hstep) hinv_nn
      _ = _ := by ring
  have hprod_le :
      (∏ α : Fin d,
        (1 / (Llen α) ^ 1) *
          ∑' w : Fin 1 → ℤ,
            Real.exp (-(4 * Real.pi ^ 2 / (Llen α) ^ 2) *
              dotProduct
                (fun ℓ ↦ (w ℓ : ℝ) -
                  ((loopMatrix fishGraph u)⁻¹ *ᵥ
                    loopLinearVec fishGraph u (fun v ↦ (np α v : ℝ))) ℓ)
                (loopMatrix fishGraph u *ᵥ
                  fun ℓ ↦ (w ℓ : ℝ) -
                    ((loopMatrix fishGraph u)⁻¹ *ᵥ
                      loopLinearVec fishGraph u (fun v ↦ (np α v : ℝ))) ℓ))) ≤
        (∏ α : Fin d, (1 / (Llen α) ^ 1) *
          (thetaBoundConst * max 1 ((4 * Real.pi ^ 2 / (Llen α) ^ 2) ^ (-(1 : ℝ) / 2)))) *
          ((2 : ℝ) ^ d * (1 + (u 0 + u 1) ^ (-(d : ℝ) / 2))) := by
    have h1 :
        (∏ α : Fin d,
          (1 / (Llen α) ^ 1) *
            ∑' w : Fin 1 → ℤ,
              Real.exp (-(4 * Real.pi ^ 2 / (Llen α) ^ 2) *
                dotProduct
                  (fun ℓ ↦ (w ℓ : ℝ) -
                    ((loopMatrix fishGraph u)⁻¹ *ᵥ
                      loopLinearVec fishGraph u (fun v ↦ (np α v : ℝ))) ℓ)
                  (loopMatrix fishGraph u *ᵥ
                    fun ℓ ↦ (w ℓ : ℝ) -
                      ((loopMatrix fishGraph u)⁻¹ *ᵥ
                        loopLinearVec fishGraph u (fun v ↦ (np α v : ℝ))) ℓ))) ≤
          ∏ α : Fin d,
            ((1 / (Llen α) ^ 1) *
              (thetaBoundConst * max 1 ((4 * Real.pi ^ 2 / (Llen α) ^ 2) ^ (-(1 : ℝ) / 2)))) *
              (1 + (u 0 + u 1) ^ (-(1 : ℝ) / 2)) :=
      Finset.prod_le_prod₀
        (fun α _ ↦ mul_nonneg (one_div_nonneg.mpr (pow_nonneg (hLlen α).le 1))
          (tsum_nonneg fun _ ↦ (Real.exp_pos _).le))
        fun α _ ↦ htheta_α α
    have hsplit_prod :
        (∏ α : Fin d,
          ((1 / (Llen α) ^ 1) *
            (thetaBoundConst * max 1 ((4 * Real.pi ^ 2 / (Llen α) ^ 2) ^ (-(1 : ℝ) / 2)))) *
            (1 + (u 0 + u 1) ^ (-(1 : ℝ) / 2))) =
          (∏ α : Fin d, (1 / (Llen α) ^ 1) *
            (thetaBoundConst * max 1 ((4 * Real.pi ^ 2 / (Llen α) ^ 2) ^ (-(1 : ℝ) / 2)))) *
            (1 + (u 0 + u 1) ^ (-(1 : ℝ) / 2)) ^ d := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hsplit_prod] at h1
    have hpow_d : ((u 0 + u 1) ^ (-(1 : ℝ) / 2)) ^ d = (u 0 + u 1) ^ (-(d : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hU_pos.le]
      congr 1; ring
    have h2 := one_add_pow_le_two_pow_mul (d := d) (Real.rpow_nonneg hU_pos.le (-(1 : ℝ) / 2))
    rw [hpow_d] at h2
    refine h1.trans (mul_le_mul_of_nonneg_left h2 ?_)
    exact Finset.prod_nonneg fun α _ ↦ mul_nonneg (one_div_nonneg.mpr (pow_nonneg (hLlen α).le 1))
      (mul_nonneg thetaBoundConst_pos.le (le_max_of_le_left zero_le_one))
  rw [compactifiedSimplifiedIntegrand_def, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
    abs_of_pos (div_pos (Real.exp_pos _) (by positivity)),
    abs_of_pos (div_pos (Real.exp_pos _) (by rw [hU_eq]; positivity)),
    abs_of_nonneg (Finset.prod_nonneg fun α _ ↦
      mul_nonneg (one_div_nonneg.mpr (pow_nonneg (hLlen α).le 1))
        (tsum_nonneg fun _ ↦ (Real.exp_pos _).le)), hU_eq]
  have hdiv_U : Real.exp (-(symanzikV fishGraph u (fullExternalMomentum Llen p np) /
        (u 0 + u 1))) / (u 0 + u 1) ^ r₁ ≤ (u 0 + u 1) ^ (-r₁) := by
    rw [Real.rpow_neg hU_pos.le, div_eq_mul_inv]
    rw [hU_eq] at hexpV_le
    exact mul_le_of_le_one_left (by positivity) hexpV_le
  have hexp_prod : Real.exp (- ∑ i : Fin 2, u i * (mass i) ^ 2) =
      Real.exp (-(mass 0) ^ 2 * u 0) * Real.exp (-(mass 1) ^ 2 * u 1) := by
    rw [Fin.sum_univ_two, ← Real.exp_add]; congr 1; ring
  have hmaj₁_bound :
      (u 0 + u 1) ^ (-r₁) * Real.exp (- ∑ i : Fin 2, u i * (mass i) ^ 2) ≤
        (2 : ℝ) ^ (-r₁) * maj₁ u := by
    have hb := mul_le_mul_of_nonneg_right
      (add_rpow_neg_le_mul_rpow (hu_pos 0) (hu_pos 1) (by positivity : 0 ≤ r₁))
      (Real.exp_pos (- ∑ i : Fin 2, u i * (mass i) ^ 2)).le
    refine hb.trans (le_of_eq ?_)
    dsimp only [maj₁]; rw [Fin.prod_univ_two, hexp_prod]
    rw [show (1 - r₁ / 2) - 1 = -r₁ / 2 by ring]; ring
  have hmaj₂_bound :
      ((u 0 + u 1) ^ (-r₁) * (u 0 + u 1) ^ (-(d : ℝ) / 2)) *
        Real.exp (- ∑ i : Fin 2, u i * (mass i) ^ 2) ≤
        (2 : ℝ) ^ (-r₂) * maj₂ u := by
    have hrpow_add : (u 0 + u 1) ^ (-r₁) * (u 0 + u 1) ^ (-(d : ℝ) / 2) =
        (u 0 + u 1) ^ (-r₂) := by
      rw [← Real.rpow_add hU_pos]; congr 1
      dsimp only [r₁, r₂]; push_cast; ring
    rw [hrpow_add]
    have hb := mul_le_mul_of_nonneg_right
      (add_rpow_neg_le_mul_rpow (hu_pos 0) (hu_pos 1) (by positivity : 0 ≤ r₂))
      (Real.exp_pos (- ∑ i : Fin 2, u i * (mass i) ^ 2)).le
    refine hb.trans (le_of_eq ?_)
    dsimp only [maj₂]; rw [Fin.prod_univ_two, hexp_prod]
    rw [show (1 - r₂ / 2) - 1 = -r₂ / 2 by ring]; ring
  have hmain :
      |C_G| * (Real.exp (- ∑ i : Fin 2, u i * (mass i) ^ 2) /
          (4 * Real.pi) ^ ((Dnc : ℝ) * (1 : ℝ) / 2)) *
        (Real.exp (-(symanzikV fishGraph u (fullExternalMomentum Llen p np) / (u 0 + u 1))) /
          (u 0 + u 1) ^ r₁) *
        (∏ α : Fin d,
          (1 / (Llen α) ^ 1) *
            ∑' w : Fin 1 → ℤ,
              Real.exp (-(4 * Real.pi ^ 2 / (Llen α) ^ 2) *
                dotProduct
                  (fun ℓ ↦ (w ℓ : ℝ) -
                    ((loopMatrix fishGraph u)⁻¹ *ᵥ
                      loopLinearVec fishGraph u (fun v ↦ (np α v : ℝ))) ℓ)
                  (loopMatrix fishGraph u *ᵥ
                    fun ℓ ↦ (w ℓ : ℝ) -
                      ((loopMatrix fishGraph u)⁻¹ *ᵥ
                        loopLinearVec fishGraph u (fun v ↦ (np α v : ℝ))) ℓ))) ≤
        K * (((u 0 + u 1) ^ (-r₁) * Real.exp (- ∑ i : Fin 2, u i * (mass i) ^ 2)) +
          (((u 0 + u 1) ^ (-r₁) * (u 0 + u 1) ^ (-(d : ℝ) / 2)) *
            Real.exp (- ∑ i : Fin 2, u i * (mass i) ^ 2))) := by
    have hstep1 :
        |C_G| * (Real.exp (- ∑ i : Fin 2, u i * (mass i) ^ 2) /
            (4 * Real.pi) ^ ((Dnc : ℝ) * (1 : ℝ) / 2)) *
          (Real.exp (-(symanzikV fishGraph u (fullExternalMomentum Llen p np) / (u 0 + u 1))) /
            (u 0 + u 1) ^ r₁) ≤
          (|C_G| / (4 * Real.pi) ^ ((Dnc : ℝ) * (1 : ℝ) / 2)) *
            Real.exp (- ∑ i : Fin 2, u i * (mass i) ^ 2) * (u 0 + u 1) ^ (-r₁) := by
      have hc0 : 0 ≤ |C_G| * (Real.exp (- ∑ i : Fin 2, u i * (mass i) ^ 2) /
          (4 * Real.pi) ^ ((Dnc : ℝ) * (1 : ℝ) / 2)) := by positivity
      calc _ ≤ |C_G| * (Real.exp (- ∑ i : Fin 2, u i * (mass i) ^ 2) /
              (4 * Real.pi) ^ ((Dnc : ℝ) * (1 : ℝ) / 2)) * (u 0 + u 1) ^ (-r₁) :=
            mul_le_mul_of_nonneg_left hdiv_U hc0
        _ = _ := by ring
    have hstep2 := mul_le_mul hstep1 hprod_le
      (Finset.prod_nonneg fun α _ ↦
        mul_nonneg (one_div_nonneg.mpr (pow_nonneg (hLlen α).le 1))
          (tsum_nonneg fun _ ↦ (Real.exp_pos _).le))
      (by positivity)
    refine hstep2.trans (le_of_eq ?_)
    dsimp only [K]; ring
  linarith [mul_le_mul_of_nonneg_left (add_le_add hmaj₁_bound hmaj₂_bound) hK_nn]

/-- **Fish Near-Bulk Amplitude Formula (`Eqs. 690–705`)**: for massive propagators
(`∀ i, 0 < mass i`), positive compactification radii (`∀ α, 0 < Llen α`), and
`((Dnc + d : ℕ) : ℝ) / 2 < 2`, `nearBulkAmplitude` of `fishGraph` equals the `Ioo (0 : ℝ) 1`
bulk Euler Gamma integral plus finite-size Macdonald Bessel-K winding sum of Eqs. (691)–(705). -/
theorem nearBulkAmplitude_fishGraph_eq (Dnc : ℕ) {d : ℕ} (C_G : ℝ)
    {mass : Fin 2 → ℝ} (hmass : ∀ i, 0 < mass i) {Llen : Fin d → ℝ} (hLlen : ∀ α, 0 < Llen α)
    (p₀ : EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin 1 → ℤ)
    (hD : ((Dnc + d : ℕ) : ℝ) / 2 < 2) :
    nearBulkAmplitude Dnc C_G fishGraph mass Llen ![p₀] np =
      (C_G : ℂ) *
        (∫ t in Ioo (0 : ℝ) 1,
          (((Real.Gamma (2 - ((Dnc + d : ℕ) : ℝ) / 2) /
              (4 * Real.pi) ^ (((Dnc + d : ℕ) : ℝ) / 2)) *
            (1 / (barredMassSq mass (fun _ ↦ t) +
                ‖fullExternalMomentum Llen ![p₀] np 0‖ ^ 2 * (t * (1 - t))) ^
              (2 - ((Dnc + d : ℕ) : ℝ) / 2)) : ℝ) : ℂ)) +
      ((2 * C_G / (4 * Real.pi) ^ (((Dnc + d : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
        (∫ t in Ioo (0 : ℝ) 1,
          ∑' n : {n : Fin d → ℤ // n ≠ 0},
            Complex.exp (2 * Real.pi * Complex.I *
                ∑ α : Fin d, (((1 - t) * (n.1 α : ℝ) * (np α 0 : ℝ) : ℝ) : ℂ)) *
              ((((∑ α : Fin d, (Llen α) ^ 2 * (n.1 α : ℝ) ^ 2) /
                  (4 * (barredMassSq mass (fun _ ↦ t) +
                    ‖fullExternalMomentum Llen ![p₀] np 0‖ ^ 2 * (t * (1 - t))))) ^
                  ((2 - ((Dnc + d : ℕ) : ℝ) / 2) / 2) *
                Real.besselK (2 - ((Dnc + d : ℕ) : ℝ) / 2)
                  (Real.sqrt (∑ α : Fin d, (Llen α) ^ 2 * (n.1 α : ℝ) ^ 2) *
                    Real.sqrt (barredMassSq mass (fun _ ↦ t) +
                      ‖fullExternalMomentum Llen ![p₀] np 0‖ ^ 2 * (t * (1 - t)))) : ℝ) : ℂ)) := by
  let D : ℝ := ((Dnc + d : ℕ) : ℝ)
  have hν : ((Dnc + d : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / 2 < ((1 : ℕ) + 1 : ℝ) := by
    rw [Nat.cast_one, mul_one]
    exact hD.trans_eq (by norm_num)
  have hint := integrableOn_compactifiedSimplifiedIntegrand_fishGraph Dnc C_G hmass hLlen
    ![p₀] np hD
  have hang_int := integrableOn_nearBulkAngularIntegrand Dnc rfl C_G fishGraph
    isTrailingSpanningTree_fishGraph hmass hLlen ![p₀] np hν hint
  let P₀ := fullExternalMomentum Llen ![p₀] np 0
  have hP_eq : fullExternalMomentum Llen ![p₀] np = ![P₀] := by ext v; fin_cases v; rfl
  let gZero : ℝ → ℂ := fun t ↦
    (((Real.Gamma (2 - D / 2) / (4 * Real.pi) ^ (D / 2)) *
      (1 / (barredMassSq mass (fun _ ↦ t) + ‖P₀‖ ^ 2 * (t * (1 - t))) ^
        (2 - D / 2)) : ℝ) : ℂ)
  have hZero_eq : ∀ {t : Fin 1 → ℝ}, t ∈ unitCube 1 →
      nearBulkZeroTerm Dnc rfl C_G fishGraph mass Llen ![p₀] np t =
        (C_G : ℂ) * gZero (t 0) := by
    intro t ht
    have hjac1 : sectorJacobian 1 t = 1 := by simp [sectorJacobian_def]
    have hfun : (fun _ : Fin 1 ↦ t 0) = t := by ext i; fin_cases i; rfl
    have hcast_mass : (fun i : Fin 2 ↦ mass (Fin.cast rfl i)) = mass := rfl
    rw [nearBulkZeroTerm_def, castEdges_rfl, barredU_fishGraph ht, Real.one_rpow, mul_one,
      div_one, hjac1, hP_eq, barredV_fishGraph P₀ ht, hcast_mass]
    dsimp only [gZero, D]
    rw [hfun]
    have hnum : (((1 : ℕ) + 1 : ℝ) - ((Dnc + d : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / 2) =
        2 - ((Dnc + d : ℕ) : ℝ) / 2 := by norm_num
    have hnum2 : (((Dnc + d : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / 2) = ((Dnc + d : ℕ) : ℝ) / 2 := by
      norm_num
    rw [hnum, hnum2]
    push_cast; ring
  have hZero_int_Ioo : IntegrableOn gZero (Ioo (0 : ℝ) 1) := by
    have hcont : ContinuousOn gZero (Icc (0 : ℝ) 1) := by
      refine Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.mul continuousOn_const ?_)
      refine continuousOn_const.div (ContinuousOn.rpow_const ?_ fun t ht ↦ Or.inl ?_)
        fun t ht ↦ (Real.rpow_pos_of_pos ?_ _).ne'
      · simp_rw [barredMassSq_def, unitSectorCoord_def]
        rw [show (fun t : ℝ ↦ ∑ i : Fin 2, sectorCoord 1 1 (fun _ ↦ t) i * (mass i) ^ 2 +
            ‖P₀‖ ^ 2 * (t * (1 - t))) =
            fun t : ℝ ↦ t * (mass 0) ^ 2 + (1 - t) * (mass 1) ^ 2 +
              ‖P₀‖ ^ 2 * (t * (1 - t)) from funext fun t ↦ by
          rw [Fin.sum_univ_two, (sectorCoord_one_eq 1 (fun _ ↦ t)).1,
            (sectorCoord_one_eq 1 (fun _ ↦ t)).2]; ring]
        fun_prop
      · have hm_pos : 0 < min ((mass 0) ^ 2) ((mass 1) ^ 2) :=
          lt_min (sq_pos_of_pos (hmass 0)) (sq_pos_of_pos (hmass 1))
        have hM_ge : min ((mass 0) ^ 2) ((mass 1) ^ 2) ≤ barredMassSq mass (fun _ ↦ t) := by
          rw [barredMassSq_def, Fin.sum_univ_two, unitSectorCoord_def,
            (sectorCoord_one_eq 1 (fun _ ↦ t)).1, (sectorCoord_one_eq 1 (fun _ ↦ t)).2]
          nlinarith [ht.1, ht.2, min_le_left ((mass 0) ^ 2) ((mass 1) ^ 2),
            min_le_right ((mass 0) ^ 2) ((mass 1) ^ 2)]
        have hV_nn : 0 ≤ ‖P₀‖ ^ 2 * (t * (1 - t)) :=
          mul_nonneg (sq_nonneg _) (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))
        linarith
      · have hm_pos : 0 < min ((mass 0) ^ 2) ((mass 1) ^ 2) :=
          lt_min (sq_pos_of_pos (hmass 0)) (sq_pos_of_pos (hmass 1))
        have hM_ge : min ((mass 0) ^ 2) ((mass 1) ^ 2) ≤ barredMassSq mass (fun _ ↦ t) := by
          rw [barredMassSq_def, Fin.sum_univ_two, unitSectorCoord_def,
            (sectorCoord_one_eq 1 (fun _ ↦ t)).1, (sectorCoord_one_eq 1 (fun _ ↦ t)).2]
          nlinarith [ht.1, ht.2, min_le_left ((mass 0) ^ 2) ((mass 1) ^ 2),
            min_le_right ((mass 0) ^ 2) ((mass 1) ^ 2)]
        have hV_nn : 0 ≤ ‖P₀‖ ^ 2 * (t * (1 - t)) :=
          mul_nonneg (sq_nonneg _) (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))
        linarith
    exact (hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  let eu : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have heu_mp : MeasurePreserving eu volume volume := volume_preserving_funUnique (Fin 1) ℝ
  have heu_pre : eu ⁻¹' Ioo (0 : ℝ) 1 = unitCube 1 := by
    ext t
    simp only [mem_preimage, mem_unitCube, eu, MeasurableEquiv.funUnique_apply]
    exact ⟨fun h i ↦ by fin_cases i; exact h, fun h ↦ h 0⟩
  have hZero_int : IntegrableOn
      (nearBulkZeroTerm Dnc rfl C_G fishGraph mass Llen ![p₀] np) (unitCube 1) := by
    have hcomp := (heu_mp.integrableOn_comp_preimage eu.measurableEmbedding).mpr
      (hZero_int_Ioo.const_mul (C_G : ℂ))
    rw [heu_pre] at hcomp
    exact hcomp.congr_fun (fun t ht ↦ (hZero_eq ht).symm) (measurableSet_unitCube 1)
  have hBessel_int : IntegrableOn
      (nearBulkBesselSeriesTerm Dnc rfl C_G fishGraph mass Llen ![p₀] np) (unitCube 1) := by
    refine (hang_int.sub hZero_int).congr_fun (fun t _ ↦ ?_) (measurableSet_unitCube 1)
    simp [nearBulkAngularIntegrand_def]
  let gBessel : ℝ → ℂ := fun t ↦
    ∑' n : {n : Fin d → ℤ // n ≠ 0},
      Complex.exp (2 * Real.pi * Complex.I *
          ∑ α : Fin d, (((1 - t) * (n.1 α : ℝ) * (np α 0 : ℝ) : ℝ) : ℂ)) *
        ((((∑ α : Fin d, (Llen α) ^ 2 * (n.1 α : ℝ) ^ 2) /
            (4 * (barredMassSq mass (fun _ ↦ t) + ‖P₀‖ ^ 2 * (t * (1 - t))))) ^
            ((2 - D / 2) / 2) *
          Real.besselK (2 - D / 2)
            (Real.sqrt (∑ α : Fin d, (Llen α) ^ 2 * (n.1 α : ℝ) ^ 2) *
              Real.sqrt (barredMassSq mass (fun _ ↦ t) +
                ‖P₀‖ ^ 2 * (t * (1 - t)))) : ℝ) : ℂ)
  have hBessel_eq : ∀ {t : Fin 1 → ℝ}, t ∈ unitCube 1 →
      nearBulkBesselSeriesTerm Dnc rfl C_G fishGraph mass Llen ![p₀] np t =
        ((2 * C_G / (4 * Real.pi) ^ (D / 2) : ℝ) : ℂ) * gBessel (t 0) := by
    intro t ht
    have hjac1 : sectorJacobian 1 t = 1 := by simp [sectorJacobian_def]
    have hfun : (fun _ : Fin 1 ↦ t 0) = t := by ext i; fin_cases i; rfl
    have hcast_mass : (fun i : Fin 2 ↦ mass (Fin.cast rfl i)) = mass := rfl
    let ew : {w : Fin d → Fin 1 → ℤ // w ≠ 0} ≃ {n : Fin d → ℤ // n ≠ 0} :=
      { toFun := fun w ↦ ⟨fun α ↦ w.1 α 0, fun hn ↦ w.2 (by
          ext α ℓ; fin_cases ℓ; exact congrFun hn α)⟩
        invFun := fun n ↦ ⟨fun α _ ↦ n.1 α, fun hw ↦ n.2 (by
          ext α; exact congrFun (congrFun hw α) 0)⟩
        left_inv := fun w ↦ Subtype.ext (by ext α ℓ; fin_cases ℓ; rfl)
        right_inv := fun n ↦ Subtype.ext (by ext α; rfl) }
    rw [nearBulkBesselSeriesTerm_def, castEdges_rfl, barredU_fishGraph ht, Real.one_rpow,
      Complex.ofReal_one, div_one, mul_one, hjac1, hP_eq, barredV_fishGraph P₀ ht,
      barredA_fishGraph t, hcast_mass]
    simp only [div_one, mul_one]
    congr 1
    · dsimp only [D]
      push_cast
      rw [mul_one]
    · rw [← ew.symm.tsum_eq]
      dsimp only [gBessel]
      refine tsum_congr fun n ↦ ?_
      have hewn : ∀ α, (ew.symm n).1 α 0 = n.1 α := fun _ ↦ rfl
      have hphase :
          ((∑ α : Fin d,
            dotProduct (fun ℓ : Fin 1 ↦ ((ew.symm n).1 α ℓ : ℝ))
              (Matrix.of ![![(1 : ℝ)]] *ᵥ barredBtilde rfl fishGraph (np α) t) : ℝ) : ℂ) =
            ∑ α : Fin d, (((1 - t 0) * (n.1 α : ℝ) * (np α 0 : ℝ) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [barredBtilde_fishGraph]
        congr 1
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply,
          Matrix.cons_val_zero, hewn]
        ring
      have hquad :
          (∑ α : Fin d, (Llen α) ^ 2 *
            dotProduct (fun ℓ : Fin 1 ↦ ((ew.symm n).1 α ℓ : ℝ))
              (Matrix.of ![![(1 : ℝ)]] *ᵥ fun ℓ : Fin 1 ↦ ((ew.symm n).1 α ℓ : ℝ))) =
            ∑ α : Fin d, (Llen α) ^ 2 * (n.1 α : ℝ) ^ 2 := by
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        congr 1
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply,
          Matrix.cons_val_zero, hewn]
        ring
      rw [hphase, hquad]
      dsimp only [D]
      rw [hfun, show (((1 : ℕ) + 1 : ℝ) - ((Dnc + d : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / 2) =
          2 - ((Dnc + d : ℕ) : ℝ) / 2 by norm_num]
  rw [nearBulkAmplitude_eq_integral_angular Dnc rfl C_G fishGraph
    isTrailingSpanningTree_fishGraph hmass hLlen ![p₀] np hν hint]
  have hsplit :
      (∫ t in unitCube 1, nearBulkAngularIntegrand Dnc rfl C_G fishGraph mass Llen ![p₀] np t) =
        (∫ t in unitCube 1, nearBulkZeroTerm Dnc rfl C_G fishGraph mass Llen ![p₀] np t) +
          ∫ t in unitCube 1,
            nearBulkBesselSeriesTerm Dnc rfl C_G fishGraph mass Llen ![p₀] np t := by
    rw [show nearBulkAngularIntegrand Dnc rfl C_G fishGraph mass Llen ![p₀] np =
        fun t ↦ nearBulkZeroTerm Dnc rfl C_G fishGraph mass Llen ![p₀] np t +
          nearBulkBesselSeriesTerm Dnc rfl C_G fishGraph mass Llen ![p₀] np t from
      funext fun t ↦ nearBulkAngularIntegrand_def Dnc rfl C_G fishGraph mass Llen ![p₀] np t]
    exact integral_add hZero_int hBessel_int
  rw [hsplit]
  congr 1
  · have hcongr :
        (∫ t in unitCube 1, nearBulkZeroTerm Dnc rfl C_G fishGraph mass Llen ![p₀] np t) =
          ∫ t in unitCube 1, (C_G : ℂ) * gZero (eu t) :=
      setIntegral_congr_fun (measurableSet_unitCube 1) fun t ht ↦ hZero_eq ht
    rw [hcongr, ← heu_pre,
      heu_mp.setIntegral_preimage_emb eu.measurableEmbedding
        (fun s : ℝ ↦ (C_G : ℂ) * gZero s) (Ioo (0 : ℝ) 1),
      integral_const_mul]
  · have hcongr :
        (∫ t in unitCube 1, nearBulkBesselSeriesTerm Dnc rfl C_G fishGraph mass Llen ![p₀] np t) =
          ∫ t in unitCube 1,
            ((2 * C_G / (4 * Real.pi) ^ (D / 2) : ℝ) : ℂ) * gBessel (eu t) :=
      setIntegral_congr_fun (measurableSet_unitCube 1) fun t ht ↦ hBessel_eq ht
    rw [hcongr, ← heu_pre,
      heu_mp.setIntegral_preimage_emb eu.measurableEmbedding
        (fun s : ℝ ↦ ((2 * C_G / (4 * Real.pi) ^ (D / 2) : ℝ) : ℂ) * gBessel s) (Ioo (0 : ℝ) 1),
      integral_const_mul]

/-- **Fish Kronecker-Delta Amplitude to Near-Bulk Formula (`Eqs. 690–705`)**: under the same
conditions as `nearBulkAmplitude_fishGraph_eq`, `(withDeltasAmplitude ... : ℂ)` equals the explicit
`Ioo (0 : ℝ) 1` Euler Gamma + Macdonald Bessel-K sum of Eqs. (691)–(705). -/
theorem withDeltasAmplitude_fishGraph_eq_nearBulk (Dnc : ℕ) {d : ℕ} (C_G : ℝ)
    {mass : Fin 2 → ℝ} (hmass : ∀ i, 0 < mass i) {Llen : Fin d → ℝ} (hLlen : ∀ α, 0 < Llen α)
    (p₀ : EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin 1 → ℤ)
    (hD : ((Dnc + d : ℕ) : ℝ) / 2 < 2) :
    (withDeltasAmplitude Dnc C_G fishGraph mass Llen ![p₀] np : ℂ) =
      (C_G : ℂ) *
        (∫ t in Ioo (0 : ℝ) 1,
          (((Real.Gamma (2 - ((Dnc + d : ℕ) : ℝ) / 2) /
              (4 * Real.pi) ^ (((Dnc + d : ℕ) : ℝ) / 2)) *
            (1 / (barredMassSq mass (fun _ ↦ t) +
                ‖fullExternalMomentum Llen ![p₀] np 0‖ ^ 2 * (t * (1 - t))) ^
              (2 - ((Dnc + d : ℕ) : ℝ) / 2)) : ℝ) : ℂ)) +
      ((2 * C_G / (4 * Real.pi) ^ (((Dnc + d : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
        (∫ t in Ioo (0 : ℝ) 1,
          ∑' n : {n : Fin d → ℤ // n ≠ 0},
            Complex.exp (2 * Real.pi * Complex.I *
                ∑ α : Fin d, (((1 - t) * (n.1 α : ℝ) * (np α 0 : ℝ) : ℝ) : ℂ)) *
              ((((∑ α : Fin d, (Llen α) ^ 2 * (n.1 α : ℝ) ^ 2) /
                  (4 * (barredMassSq mass (fun _ ↦ t) +
                    ‖fullExternalMomentum Llen ![p₀] np 0‖ ^ 2 * (t * (1 - t))))) ^
                  ((2 - ((Dnc + d : ℕ) : ℝ) / 2) / 2) *
                Real.besselK (2 - ((Dnc + d : ℕ) : ℝ) / 2)
                  (Real.sqrt (∑ α : Fin d, (Llen α) ^ 2 * (n.1 α : ℝ) ^ 2) *
                    Real.sqrt (barredMassSq mass (fun _ ↦ t) +
                      ‖fullExternalMomentum Llen ![p₀] np 0‖ ^ 2 * (t * (1 - t)))) : ℝ) : ℂ)) := by
  rw [withDeltasAmplitude_eq_simplified Dnc C_G fishGraph isTrailingSpanningTree_fishGraph
    mass ![p₀] np hLlen,
    compactifiedSimplifiedAmplitude_eq_nearBulkAmplitude Dnc C_G fishGraph
      isTrailingSpanningTree_fishGraph mass hLlen ![p₀] np,
    nearBulkAmplitude_fishGraph_eq Dnc C_G hmass hLlen p₀ np hD]

end Fish

end Papers.arxiv_2105_14425

end
