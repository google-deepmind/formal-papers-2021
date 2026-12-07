module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Willem H. Haemers, "Hoffman's ratio bound",
   arXiv:2102.05529 (v2), https://arxiv.org/abs/2102.05529. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.AssociationScheme.Delsarte
public import PaperLib.Combinatorics.SpectralGraph.ShannonCapacity
public import PaperLib.Combinatorics.SpectralGraph.SpectralSDP
public import Papers.arxiv_2102_05529.HistoryAndSRG

import PaperLib.Combinatorics.SpectralGraph.StronglyRegular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Lovász's Sandwich, Weighted-Adjacency Hoffman Bounds, and Shannon Capacity

This module formalizes the second half of Section 3 (*History*) of Willem H. Haemers's survey
*Hoffman's ratio bound* (`arXiv:2102.05529v2`), covering Lovász's $\vartheta$-sandwich, Theorem 9,
Haemers's weighted-adjacency generalization of Hoffman's bound for $\alpha(G)$, $\vartheta(G)$, and
the Shannon zero-error capacity $\Theta(G)$ via Kronecker powers of shifted weighted adjacency
matrices, together with `[Nontrivial]` and sharpness witnesses.

## Main declarations

- **Lovász sandwich and Theorem 9**: `lovasz_sandwich`, `lovasz_thm9_hoffman`.
- **Weighted-adjacency Hoffman bounds**: `eigenvalues₀_last_le_rowSum`,
  `posSemidef_weighted_hoffman_matrix`, `weighted_hoffman_lovaszTheta_mul_le`,
  `weighted_hoffman_indepNum_mul_le`, `weighted_hoffman_indepNum_le`,
  `weighted_hoffman_indepNum_le_of_nonneg`, `weighted_hoffman_indepNum_le_of_pos`,
  `weighted_hoffman_lovaszTheta_le`, `weighted_hoffman_lovaszTheta_le_of_nonneg`,
  `weighted_hoffman_lovaszTheta_le_of_pos`, `weighted_hoffman_strongPow_indepNum_le`,
  `weighted_hoffman_shannonCapacity_mul_le`, `weighted_hoffman_shannonCapacity_le`,
  `weighted_hoffman_shannonCapacity_le_of_nonneg`, `weighted_hoffman_shannonCapacity_le_of_pos`.
- **Concrete `[Nontrivial]` and sharpness witnesses**: `cycleGraph_five_section3_witness`,
  `cycleGraph_four_compl_witness`, `nonregular_weighted_hoffman_witness`,
  `negative_weight_gap_sharpness_witness`.

## Source correspondence

Corresponds strictly to Section 3 of compiled `main.tex`:
- Lovász sandwich $\alpha(G) \le \Theta(G) \le \vartheta(G)$ and Theorem 9
  $\vartheta(G) \le -n\lambda_n / (k - \lambda_n)$: `lovasz_sandwich`, `lovasz_thm9_hoffman`.
- Weighted-adjacency Hoffman matrix $W - \lambda_n I - ((r - \lambda_n)/n) J \succeq 0$ and ratio
  bounds for $\alpha(G)$, $\vartheta(G)$, $\alpha(G^{\boxtimes m})$, and $\Theta(G)$:
  `posSemidef_weighted_hoffman_matrix`, `weighted_hoffman_indepNum_le`,
  `weighted_hoffman_lovaszTheta_le`, `weighted_hoffman_strongPow_indepNum_le`,
  `weighted_hoffman_shannonCapacity_le`.
- Concrete witnesses on `cycleGraph 5`, `cycleGraph 4`, non-regular `K₃ ⊕ K₂`, and negative-weight
  `K₂` (`lamN = r` sharpness): `cycleGraph_five_section3_witness`, `cycleGraph_four_compl_witness`,
  `nonregular_weighted_hoffman_witness`, `negative_weight_gap_sharpness_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_05529

open scoped Finset Matrix

/-! ### Private Matrix and Spectral Helpers -/

private lemma posSemidef_trace_mul_nonneg {V : Type*} [Fintype V]
    {M B : Matrix V V ℝ} (hM : M.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (M * B).trace := by
  classical
  let U : Matrix V V ℝ := (hB.isHermitian.eigenvectorUnitary : Matrix V V ℝ)
  have hB_eq : B = U * Matrix.diagonal hB.isHermitian.eigenvalues * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hB.isHermitian.spectral_theorem
  rw [hB_eq, ← Matrix.mul_assoc M, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  have hU_psd : (Uᴴ * M * U).PosSemidef := hM.conjTranspose_mul_mul_same U
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg hU_psd.diag_nonneg (hB.eigenvalues_nonneg i)

private lemma exists_unit_eigenvector_eigenvalues₀ {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} (hW : W.IsSymm) (k : Fin (Fintype.card V)) :
    ∃ u : V → ℝ, u ⬝ᵥ u = 1 ∧ W *ᵥ u = hW.isHermitian.eigenvalues₀ k • u := by
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  refine ⟨(hW.isHermitian.eigenvectorBasis (e k)).ofLp, ?_, ?_⟩
  · have hsq := congrArg (· ^ 2) (hW.isHermitian.eigenvectorBasis.norm_eq_one (e k))
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      one_pow] at hsq
    simp only [Real.norm_eq_abs, sq_abs] at hsq; simpa only [dotProduct, sq] using hsq
  · have h := hW.isHermitian.mulVec_eigenvectorBasis (e k)
    rwa [show hW.isHermitian.eigenvalues (e k) = hW.isHermitian.eigenvalues₀ k by
      simp [Matrix.IsHermitian.eigenvalues, e]] at h

/-! ### 1. Lovász Sandwich, Theorem 9, and Weighted-Adjacency Hoffman Bounds -/

section LovaszAndWeightedHoffman

variable {V : Type*} [Fintype V]

/-- **Lovász's Shannon capacity sandwich**: `α(G) ≤ Θ(G) ≤ ϑ(G)`. -/
theorem lovasz_sandwich (G : SimpleGraph V) :
    (G.indepNum : ℝ) ≤ G.shannonCapacity ∧ G.shannonCapacity ≤ G.lovaszTheta :=
  G.indepNum_le_shannonCapacity_and_le_lovaszTheta

/-- **Lovász's strengthened Hoffman ratio bound**: for any nonempty `k`-regular graph
(`1 ≤ k`), `G.lovaszTheta ≤ -|V| * lamN / (k - lamN)`, implying both `G.shannonCapacity` and
`G.indepNum` obey Hoffman's ratio bound. -/
theorem lovasz_thm9_hoffman [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hreg : G.IsRegularOfDegree k) (hk : 1 ≤ k) :
    let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
    let lamN := hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
    G.lovaszTheta ≤ -(Fintype.card V : ℝ) * lamN / ((k : ℝ) - lamN) ∧
      G.shannonCapacity ≤ -(Fintype.card V : ℝ) * lamN / ((k : ℝ) - lamN) ∧
      (G.indepNum : ℝ) ≤ -(Fintype.card V : ℝ) * lamN / ((k : ℝ) - lamN) := by
  have hlov := G.lovaszTheta_le_hoffman_ratio hreg hk
  exact ⟨hlov, G.shannonCapacity_le_lovaszTheta.trans hlov, G.indepNum_le_lovaszTheta.trans hlov⟩

section WeightedHoffmanSection

variable [DecidableEq V] [Nonempty V]

/-- For a real symmetric matrix `W` with constant row sum `r`, the least eigenvalue `lamN(W)`
satisfies `lamN(W) ≤ r`. -/
theorem eigenvalues₀_last_le_rowSum {W : Matrix V V ℝ} (hW : W.IsSymm) {r : ℝ}
    (hrow : ∀ u : V, ∑ v : V, W u v = r) :
    hW.isHermitian.eigenvalues₀
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ ≤ r := by
  have hray := SimpleGraph.eigenvalues₀_last_le_dotProduct_mulVec hW (fun _ : V ↦ (1 : ℝ))
  have hW1 : W *ᵥ (fun _ : V ↦ (1 : ℝ)) = fun _ : V ↦ r := by
    ext u; simp [Matrix.mulVec, dotProduct, hrow u]
  have h11 : (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ (fun _ : V ↦ (1 : ℝ)) = (Fintype.card V : ℝ) := by
    simp [dotProduct]
  have hq : (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ (W *ᵥ fun _ : V ↦ (1 : ℝ)) = r * (Fintype.card V : ℝ) := by
    rw [hW1]; simp [dotProduct, mul_comm]
  change hW.isHermitian.eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ *
      ((fun _ : V ↦ (1 : ℝ)) ⬝ᵥ (fun _ : V ↦ (1 : ℝ))) ≤ _ at hray
  rw [h11, hq] at hray; exact le_of_mul_le_mul_right hray (Nat.cast_pos.mpr Fintype.card_pos)

private lemma minEig_lt_zero_of_weightedAdj {G : SimpleGraph V} {W : Matrix V V ℝ}
    (hW : W ∈ G.weightedAdjSet) (hWne : W ≠ 0) :
    hW.1.isHermitian.eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ < 0 :=
  SimpleGraph.eigenvalues₀_last_lt_zero_of_trace_eq_zero hW.1
    (Finset.sum_eq_zero fun u _ ↦ hW.2.1 u) hWne

private lemma ne_zero_and_minEig_lt_zero_of_rowSum_gt {G : SimpleGraph V} {W : Matrix V V ℝ}
    (hW : W ∈ G.weightedAdjSet) {r : ℝ} (hrow : ∀ u : V, ∑ v : V, W u v = r)
    (hgap : hW.1.isHermitian.eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ < r) :
    W ≠ 0 ∧ hW.1.isHermitian.eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ < 0 := by
  have hWne : W ≠ 0 := fun h0 ↦ by
    have hr0 : r = 0 := by have hu := hrow (Classical.arbitrary V); simpa [h0] using hu.symm
    have hall := hW.1.isHermitian.eigenvalues_eq_zero_iff.mpr h0
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    have h1 := congr_fun hall (e ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩)
    simp [Matrix.IsHermitian.eigenvalues, e] at h1; linarith
  exact ⟨hWne, minEig_lt_zero_of_weightedAdj hW hWne⟩

omit [DecidableEq V] in
private lemma ne_zero_of_rowSum_pos {W : Matrix V V ℝ} {r : ℝ} (hr : 0 < r)
    (hrow : ∀ u : V, ∑ v : V, W u v = r) : W ≠ 0 := fun h0 ↦ by
  have hu := hrow (Classical.arbitrary V); simp [h0] at hu; linarith

/-- **Positive semidefiniteness of the weighted Hoffman matrix**: for any real symmetric matrix
`W` with constant row sum `r`, `W - lamN • 1 - ((r - lamN) / |V|) • J ⪰ 0`. -/
theorem posSemidef_weighted_hoffman_matrix {W : Matrix V V ℝ} (hW : W.IsSymm) {r : ℝ}
    (hrow : ∀ u : V, ∑ v : V, W u v = r) :
    let lamN := hW.isHermitian.eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
    (W - lamN • (1 : Matrix V V ℝ) -
      ((r - lamN) / (Fintype.card V : ℝ)) • Matrix.of (fun _ _ : V ↦ (1 : ℝ))).PosSemidef := by
  intro lamN
  let J : Matrix V V ℝ := Matrix.of (fun _ _ : V ↦ (1 : ℝ)); let n : ℝ := Fintype.card V
  have hn_ne : n ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have hM_herm : (W - lamN • (1 : Matrix V V ℝ) - ((r - lamN) / n) • J).IsHermitian :=
    (hW.isHermitian.sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all _))).sub
      ((Matrix.IsSymm.ext (fun _ _ ↦ rfl)).isHermitian.smul (IsSelfAdjoint.all _))
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hM_herm fun x ↦ ?_
  let s : ℝ := ∑ u : V, x u; let c : ℝ := s / n; let y : V → ℝ := fun u ↦ x u - c
  have hy_sum : (∑ u : V, y u) = 0 := by
    simp only [y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp [c, s, n]; field_simp [hn_ne]; ring
  have hRay := SimpleGraph.eigenvalues₀_last_le_dotProduct_mulVec hW y
  have hWc : ∀ a : ℝ, W *ᵥ Function.const V a = Function.const V (r * a) := fun a ↦ by
    ext u; simp [Matrix.mulVec, dotProduct, ← Finset.sum_mul, hrow u]
  have hWy_sum : (∑ v : V, (W *ᵥ y) v) = 0 := by
    have hones := hW.isHermitian.star_dotProduct_mulVec_comm (1 : V → ℝ) y
    have hW1 : W *ᵥ (1 : V → ℝ) = Function.const V r := hWc 1 |>.trans (by simp)
    rw [show (∑ v : V, (W *ᵥ y) v) = (1 : V → ℝ) ⬝ᵥ (W *ᵥ y) by simp [dotProduct]]
    simp only [star_trivial] at hones
    rw [hones, hW1]; simp [dotProduct, ← Finset.sum_mul, hy_sum]
  have hJ_q : x ⬝ᵥ (J *ᵥ x) = s * s := by
    simp [J, dotProduct, Matrix.mulVec, ← Finset.sum_mul, s]
  have h1_q : x ⬝ᵥ ((1 : Matrix V V ℝ) *ᵥ x) = y ⬝ᵥ y + c * c * n := by
    simp only [Matrix.one_mulVec]
    rw [show x ⬝ᵥ x = ∑ u : V, (y u + c) * (y u + c) by simp [dotProduct, y]]
    simp_rw [show ∀ u : V, (y u + c) * (y u + c) = y u * y u + 2 * c * y u + c * c from
      fun _ ↦ by ring, Finset.sum_add_distrib, ← Finset.mul_sum, hy_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    simp [dotProduct, n]; ring
  have hW_q : x ⬝ᵥ (W *ᵥ x) = y ⬝ᵥ (W *ᵥ y) + r * c * c * n := by
    rw [show x = y + Function.const V c from funext fun _ ↦ by simp [y], Matrix.mulVec_add,
      dotProduct_add, add_dotProduct, add_dotProduct, hWc c]
    have h1 : Function.const V c ⬝ᵥ (W *ᵥ y) = 0 := by
      rw [dotProduct]; simp only [Function.const_apply, ← Finset.mul_sum, hWy_sum, mul_zero]
    have h2 : y ⬝ᵥ Function.const V (r * c) = 0 := by
      rw [dotProduct]; simp only [Function.const_apply, ← Finset.sum_mul, hy_sum, zero_mul]
    have h3 : Function.const V c ⬝ᵥ Function.const V (r * c) = r * c * c * n := by
      simp [dotProduct, Function.const_apply, n]; ring
    rw [h1, h2, h3]; ring
  have hM_q : star x ⬝ᵥ ((W - lamN • (1 : Matrix V V ℝ) - ((r - lamN) / n) • J) *ᵥ x) =
      y ⬝ᵥ (W *ᵥ y) - lamN * (y ⬝ᵥ y) := by
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, hW_q, h1_q, hJ_q]
    rw [show s * s = (c * n) * (c * n) by rw [div_mul_cancel₀ s hn_ne]]
    field_simp [hn_ne]; ring
  rw [hM_q]; linarith

private lemma rowSum_mul_indepNum_le_of_posSemidef {W : Type*} [Fintype W] [Nonempty W]
    {H : SimpleGraph W} {M : Matrix W W ℝ} (hM_psd : M.PosSemidef)
    (hdiag : ∀ u : W, M u u = 1) (hoff : ∀ u v : W, u ≠ v → ¬ H.Adj u v → M u v = 0)
    {ρ : ℝ} (hrow : ∀ u : W, ∑ v : W, M u v = ρ) :
    ρ * (H.indepNum : ℝ) ≤ (Fintype.card W : ℝ) := by
  classical
  obtain ⟨S, hS⟩ := H.exists_isNIndepSet_indepNum; obtain ⟨w₀⟩ := ‹Nonempty W›
  have hS_pos : 0 < S.card := by
    have h1 : 1 ≤ S.card := by
      simpa [hS.card_eq] using
        (show H.IsIndepSet (({w₀} : Finset W) : Set W) by simp).card_le_indepNum
    omega
  let s : ℝ := S.card; let n : ℝ := Fintype.card W; let c : ℝ := s / n
  have hs_pos : 0 < s := Nat.cast_pos.mpr hS_pos
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  let x : W → ℝ := fun u ↦ if u ∈ S then 1 else 0
  have hquad_nn : 0 ≤ (x - Function.const W c) ⬝ᵥ (M *ᵥ (x - Function.const W c)) := by
    simpa using hM_psd.dotProduct_mulVec_nonneg (x - Function.const W c)
  have hx_sum : ∑ u : W, x u = s := by simp [x, s]
  have hxMx : x ⬝ᵥ (M *ᵥ x) = s := by
    simp only [dotProduct, Matrix.mulVec, x, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem,
      Finset.univ_inter]
    calc ∑ u ∈ S, ∑ v : W, M u v * (if v ∈ S then 1 else 0)
        = ∑ u ∈ S, ∑ v ∈ S, M u v := Finset.sum_congr rfl fun _ _ ↦ by
          simp_rw [mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
      _ = ∑ _u ∈ S, (1 : ℝ) := Finset.sum_congr rfl fun u hu ↦ by
          rw [Finset.sum_eq_single u (fun v hv hvu ↦ hoff u v hvu.symm
            (hS.isIndepSet hu hv hvu.symm)) (fun hu' ↦ absurd hu hu'), hdiag u]
      _ = s := by simp [s]
  have hMc : M *ᵥ Function.const W c = Function.const W (ρ * c) := by
    ext u; simp [Matrix.mulVec, dotProduct, ← Finset.sum_mul, hrow u]
  have hxM1 : x ⬝ᵥ (M *ᵥ Function.const W c) = c * ρ * s := by
    rw [hMc]; simp only [dotProduct, Function.const_apply, ← Finset.sum_mul, hx_sum]; ring
  have h1Mx : Function.const W c ⬝ᵥ (M *ᵥ x) = c * ρ * s := by
    have hcomm := hM_psd.isHermitian.star_dotProduct_mulVec_comm (Function.const W c) x
    simp only [star_trivial] at hcomm; rw [hcomm, hxM1]
  have h1M1 : Function.const W c ⬝ᵥ (M *ᵥ Function.const W c) = c * c * ρ * n := by
    rw [hMc]; simp [dotProduct, Function.const_apply, n]; ring
  rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hxMx, hxM1, h1Mx,
    h1M1] at hquad_nn
  rw [show s - c * ρ * s - (c * ρ * s - c * c * ρ * n) = s * (n - ρ * s) / n by
    dsimp [c]; field_simp [hn_pos.ne']; ring] at hquad_nn
  have hsub_nn := nonneg_of_mul_nonneg_right
    (nonneg_of_mul_nonneg_left hquad_nn (inv_pos.mpr hn_pos)) hs_pos
  rw [show (H.indepNum : ℝ) = s by simp [s, hS.card_eq]]; linarith

/-- **Weighted-adjacency Hoffman bound (multiplicative form) for `lovaszTheta`**: for any
`W ∈ G.weightedAdjSet` with constant row sum `r`,
`(r - lamN(W)) * ϑ(G) ≤ -|V| * lamN(W)`. -/
theorem weighted_hoffman_lovaszTheta_mul_le {G : SimpleGraph V} {W : Matrix V V ℝ}
    (hW : W ∈ G.weightedAdjSet) {r : ℝ} (hrow : ∀ u : V, ∑ v : V, W u v = r) :
    let lamN := hW.1.isHermitian.eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
    (r - lamN) * G.lovaszTheta ≤ -(Fintype.card V : ℝ) * lamN := by
  intro lamN
  obtain ⟨B₀, ⟨hpsd, htr, hadj⟩, hB₀_sum⟩ := G.exists_mem_lovaszThetaSet_eq_lovaszTheta
  rw [← hB₀_sum]
  let J : Matrix V V ℝ := Matrix.of (fun _ _ : V ↦ (1 : ℝ)); let n : ℝ := Fintype.card V
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have htr_nn : 0 ≤ ((W - lamN • (1 : Matrix V V ℝ) - ((r - lamN) / n) • J) * B₀).trace :=
    posSemidef_trace_mul_nonneg (posSemidef_weighted_hoffman_matrix hW.1 hrow) hpsd
  have hWB : (W * B₀).trace = 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
    by_cases huv : u = v
    · subst huv; simp [hW.2.1 u]
    · by_cases hGuv : G.Adj u v <;> [simp [hadj v u hGuv.symm]; simp [hW.2.2 u v huv hGuv]]
  have hJB : (J * B₀).trace = ∑ u : V, ∑ v : V, B₀ u v := by
    simp only [J, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, one_mul]
    exact Finset.sum_comm
  simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul, hWB, htr, hJB, mul_one, zero_sub] at htr_nn
  have hmul := mul_nonneg htr_nn hn_pos.le
  rw [show (-lamN - (r - lamN) / n * ∑ u : V, ∑ v : V, B₀ u v) * n =
      -n * lamN - (r - lamN) * ∑ u : V, ∑ v : V, B₀ u v by field_simp [hn_pos.ne']] at hmul
  linarith

/-- **Weighted-adjacency Hoffman bound (multiplicative form) for `indepNum`**: for any
`W ∈ G.weightedAdjSet` with constant row sum `r`, `(r - lamN(W)) * α(G) ≤ -|V| * lamN(W)`. -/
theorem weighted_hoffman_indepNum_mul_le {G : SimpleGraph V} {W : Matrix V V ℝ}
    (hW : W ∈ G.weightedAdjSet) {r : ℝ} (hrow : ∀ u : V, ∑ v : V, W u v = r) :
    let lamN := hW.1.isHermitian.eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
    (r - lamN) * (G.indepNum : ℝ) ≤ -(Fintype.card V : ℝ) * lamN := by
  exact (mul_le_mul_of_nonneg_left G.indepNum_le_lovaszTheta
    (sub_nonneg.mpr (eigenvalues₀_last_le_rowSum hW.1 hrow))).trans
    (weighted_hoffman_lovaszTheta_mul_le hW hrow)

/-- **Weighted-adjacency Hoffman bound for `indepNum`**: for any `W ∈ G.weightedAdjSet` with
constant row sum `r` satisfying `lamN(W) < r`, `α(G) ≤ -|V| * lamN(W) / (r - lamN(W))`. -/
theorem weighted_hoffman_indepNum_le {G : SimpleGraph V} {W : Matrix V V ℝ}
    (hW : W ∈ G.weightedAdjSet) {r : ℝ} (hrow : ∀ u : V, ∑ v : V, W u v = r)
    (hgap : hW.1.isHermitian.eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ < r) :
    let lamN := hW.1.isHermitian.eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
    (G.indepNum : ℝ) ≤ -(Fintype.card V : ℝ) * lamN / (r - lamN) := by
  intro lamN; rw [le_div_iff₀ (sub_pos.mpr hgap), mul_comm]
  exact weighted_hoffman_indepNum_mul_le hW hrow

/-- Weighted Hoffman `indepNum` bound when `W ≠ 0` and `0 ≤ r`. -/
theorem weighted_hoffman_indepNum_le_of_nonneg {G : SimpleGraph V} {W : Matrix V V ℝ}
    (hW : W ∈ G.weightedAdjSet) (hWne : W ≠ 0) {r : ℝ} (hr : 0 ≤ r)
    (hrow : ∀ u : V, ∑ v : V, W u v = r) :
    let lamN := hW.1.isHermitian.eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
    lamN < 0 ∧ (G.indepNum : ℝ) ≤ -(Fintype.card V : ℝ) * lamN / (r - lamN) :=
  have hlt := minEig_lt_zero_of_weightedAdj hW hWne
  ⟨hlt, weighted_hoffman_indepNum_le hW hrow (hlt.trans_le hr)⟩

/-- Weighted Hoffman `indepNum` bound when `0 < r`. -/
theorem weighted_hoffman_indepNum_le_of_pos {G : SimpleGraph V} {W : Matrix V V ℝ}
    (hW : W ∈ G.weightedAdjSet) {r : ℝ} (hr : 0 < r) (hrow : ∀ u : V, ∑ v : V, W u v = r) :
    let lamN := hW.1.isHermitian.eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
    lamN < 0 ∧ (G.indepNum : ℝ) ≤ -(Fintype.card V : ℝ) * lamN / (r - lamN) :=
  weighted_hoffman_indepNum_le_of_nonneg hW (ne_zero_of_rowSum_pos hr hrow) hr.le hrow

/-- **Weighted-adjacency Hoffman bound for `lovaszTheta`**: for any `W ∈ G.weightedAdjSet` with
constant row sum `r` satisfying `lamN(W) < r`, `ϑ(G) ≤ -|V| * lamN(W) / (r - lamN(W))`. -/
theorem weighted_hoffman_lovaszTheta_le {G : SimpleGraph V} {W : Matrix V V ℝ}
    (hW : W ∈ G.weightedAdjSet) {r : ℝ} (hrow : ∀ u : V, ∑ v : V, W u v = r)
    (hgap : hW.1.isHermitian.eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ < r) :
    let lamN := hW.1.isHermitian.eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
    G.lovaszTheta ≤ -(Fintype.card V : ℝ) * lamN / (r - lamN) := by
  intro lamN; rw [le_div_iff₀ (sub_pos.mpr hgap), mul_comm]
  exact weighted_hoffman_lovaszTheta_mul_le hW hrow

/-- Weighted Hoffman `lovaszTheta` bound when `W ≠ 0` and `0 ≤ r`. -/
theorem weighted_hoffman_lovaszTheta_le_of_nonneg {G : SimpleGraph V} {W : Matrix V V ℝ}
    (hW : W ∈ G.weightedAdjSet) (hWne : W ≠ 0) {r : ℝ} (hr : 0 ≤ r)
    (hrow : ∀ u : V, ∑ v : V, W u v = r) :
    let lamN := hW.1.isHermitian.eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
    lamN < 0 ∧ G.lovaszTheta ≤ -(Fintype.card V : ℝ) * lamN / (r - lamN) :=
  have hlt := minEig_lt_zero_of_weightedAdj hW hWne
  ⟨hlt, weighted_hoffman_lovaszTheta_le hW hrow (hlt.trans_le hr)⟩

/-- Weighted Hoffman `lovaszTheta` bound when `0 < r`. -/
theorem weighted_hoffman_lovaszTheta_le_of_pos {G : SimpleGraph V} {W : Matrix V V ℝ}
    (hW : W ∈ G.weightedAdjSet) {r : ℝ} (hr : 0 < r) (hrow : ∀ u : V, ∑ v : V, W u v = r) :
    let lamN := hW.1.isHermitian.eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
    lamN < 0 ∧ G.lovaszTheta ≤ -(Fintype.card V : ℝ) * lamN / (r - lamN) :=
  weighted_hoffman_lovaszTheta_le_of_nonneg hW (ne_zero_of_rowSum_pos hr hrow) hr.le hrow

omit [Fintype V] [DecidableEq V] [Nonempty V] in
private noncomputable def kronPow (B : Matrix V V ℝ) :
    ∀ m : ℕ, Matrix (Fin m → V) (Fin m → V) ℝ
  | 0 => Matrix.of (fun _ _ ↦ (1 : ℝ))
  | m + 1 => (B.kronecker (kronPow B m)).submatrix
      (fun u ↦ (u 0, Fin.tail u)) (fun u ↦ (u 0, Fin.tail u))

omit [Fintype V] [DecidableEq V] [Nonempty V] in
private lemma kronPow_apply {B : Matrix V V ℝ} (m : ℕ) (u v : Fin m → V) :
    kronPow B m u v = ∏ i : Fin m, B (u i) (v i) := by
  induction m with
  | zero => simp [kronPow]
  | succ m ih =>
    rw [Fin.prod_univ_succ]; simp [kronPow, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, ih,
      Fin.tail]

omit [Fintype V] [DecidableEq V] [Nonempty V] in
private lemma kronPow_posSemidef [Finite V] {B : Matrix V V ℝ} (hB : B.PosSemidef) (m : ℕ) :
    (kronPow B m).PosSemidef := by
  have : Fintype V := Fintype.ofFinite V
  induction m with
  | zero =>
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.IsSymm.ext fun _ _ ↦ rfl).isHermitian fun x ↦ ?_
    simp [kronPow, dotProduct, Matrix.mulVec, mul_self_nonneg]
  | succ m ih => exact (hB.kronecker ih).submatrix (fun u : Fin (m + 1) → V ↦ (u 0, Fin.tail u))

/-- **Haemers's direct strong-power weighted Hoffman bound** (cf. Haemers 1995):
using Kronecker powers of `1 + (-lamN)⁻¹ • W`, every strong power `G.strongPow m` (`m : ℕ`)
satisfies `α(G^{⊠ m}) ≤ (-|V| * lamN(W) / (r - lamN(W))) ^ m`. -/
theorem weighted_hoffman_strongPow_indepNum_le {G : SimpleGraph V} {W : Matrix V V ℝ}
    (hW : W ∈ G.weightedAdjSet) {r : ℝ} (hrow : ∀ u : V, ∑ v : V, W u v = r)
    (hgap : hW.1.isHermitian.eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ < r) (m : ℕ) :
    let lamN := hW.1.isHermitian.eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
    ((G.strongPow m).indepNum : ℝ) ≤ (-(Fintype.card V : ℝ) * lamN / (r - lamN)) ^ m := by
  intro lamN
  obtain ⟨_, hlamN_lt⟩ := ne_zero_and_minEig_lt_zero_of_rowSum_gt hW hrow hgap
  let B : Matrix V V ℝ := (1 : Matrix V V ℝ) + (-lamN)⁻¹ • W
  have hB_psd : B.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_one.add (hW.1.isHermitian.smul (IsSelfAdjoint.all _))) fun x ↦ ?_
    have hmul := mul_le_mul_of_nonneg_left
      (SimpleGraph.eigenvalues₀_last_le_dotProduct_mulVec hW.1 x)
      (inv_nonneg.mpr (neg_pos.mpr hlamN_lt).le)
    have hc : (-lamN)⁻¹ * (lamN * (x ⬝ᵥ x)) = -(x ⬝ᵥ x) := by
      rw [← mul_assoc, inv_neg, neg_mul, inv_mul_cancel₀ hlamN_lt.ne, neg_one_mul]
    simp only [B, star_trivial, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul]; linarith
  have hB_diag : ∀ u : V, B u u = 1 := fun u ↦ by simp [B, hW.2.1 u]
  have hB_off : ∀ u v : V, u ≠ v → ¬ G.Adj u v → B u v = 0 := fun u v huv hna ↦ by
    simp [B, Matrix.one_apply_ne huv, hW.2.2 u v huv hna]
  have hlamN_ne : lamN ≠ 0 := hlamN_lt.ne
  have hB_row : ∀ u : V, ∑ v : V, B u v = (r - lamN) / (-lamN) := fun u ↦ by
    simp only [B, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hrow u]
    rw [show ∑ v : V, (1 : Matrix V V ℝ) u v = 1 by simp [Matrix.one_apply]]
    dsimp only [lamN] at *; field_simp [hlamN_ne]; ring
  let Bm := kronPow B m
  have hBm_off : ∀ u v : Fin m → V, u ≠ v → ¬ (G.strongPow m).Adj u v → Bm u v = 0 := by
    intro u v huv hna; rw [SimpleGraph.strongPow_adj] at hna
    simp only [huv, ne_eq, not_false_eq_true, true_and, not_forall, not_or] at hna
    obtain ⟨i₀, hne, hna₀⟩ := hna
    rw [show Bm u v = ∏ i : Fin m, B (u i) (v i) from kronPow_apply m u v]
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (hB_off (u i₀) (v i₀) hne hna₀)
  have hBm_row : ∀ u : Fin m → V, ∑ v : Fin m → V, Bm u v = ((r - lamN) / (-lamN)) ^ m :=
    fun u ↦ by
      simp_rw [Bm, kronPow_apply, ← Fintype.prod_sum (fun i x ↦ B (u i) x), hB_row,
        Finset.prod_const, Finset.card_fin]
  have hbound := rowSum_mul_indepNum_le_of_posSemidef (kronPow_posSemidef hB_psd m)
    (fun u ↦ by simp [kronPow_apply, hB_diag]) hBm_off hBm_row
  have hdiv := (le_div_iff₀' (pow_pos (div_pos (sub_pos.mpr hgap)
    (neg_pos.mpr hlamN_lt)) m)).mpr hbound
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at hdiv
  refine hdiv.trans_eq ?_; rw [← div_pow, div_div_eq_mul_div]; congr 1
  dsimp only [lamN] at *; field_simp [(sub_pos.mpr hgap).ne', hlamN_ne]

/-- **Weighted-adjacency Hoffman bound (multiplicative form) for Shannon capacity**:
for any `W ∈ G.weightedAdjSet` with constant row sum `r`,
`(r - lamN(W)) * Θ(G) ≤ -|V| * lamN(W)`. -/
theorem weighted_hoffman_shannonCapacity_mul_le {G : SimpleGraph V} {W : Matrix V V ℝ}
    (hW : W ∈ G.weightedAdjSet) {r : ℝ} (hrow : ∀ u : V, ∑ v : V, W u v = r) :
    let lamN := hW.1.isHermitian.eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
    (r - lamN) * G.shannonCapacity ≤ -(Fintype.card V : ℝ) * lamN := by
  exact (mul_le_mul_of_nonneg_left G.shannonCapacity_le_lovaszTheta
    (sub_nonneg.mpr (eigenvalues₀_last_le_rowSum hW.1 hrow))).trans
    (weighted_hoffman_lovaszTheta_mul_le hW hrow)

/-- **Weighted-adjacency Hoffman bound for Shannon capacity**: for any `W ∈ G.weightedAdjSet` with
constant row sum `r` satisfying `lamN(W) < r`, `Θ(G) ≤ -|V| * lamN(W) / (r - lamN(W))`. -/
theorem weighted_hoffman_shannonCapacity_le {G : SimpleGraph V} {W : Matrix V V ℝ}
    (hW : W ∈ G.weightedAdjSet) {r : ℝ} (hrow : ∀ u : V, ∑ v : V, W u v = r)
    (hgap : hW.1.isHermitian.eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ < r) :
    let lamN := hW.1.isHermitian.eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
    G.shannonCapacity ≤ -(Fintype.card V : ℝ) * lamN / (r - lamN) := by
  intro lamN
  obtain ⟨_, hlamN_lt⟩ := ne_zero_and_minEig_lt_zero_of_rowSum_gt hW hrow hgap
  have hbound_nn : 0 ≤ -(Fintype.card V : ℝ) * lamN / (r - lamN) := by
    rw [show -(Fintype.card V : ℝ) * lamN = (Fintype.card V : ℝ) * (-lamN) by ring]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (neg_nonneg.mpr hlamN_lt.le))
      (sub_pos.mpr hgap).le
  refine csSup_le ⟨_, ⟨(1 : ℕ), by simp, rfl⟩⟩ ?_
  rintro _ ⟨m, hm, rfl⟩
  calc (((G.strongPow m).indepNum : ℝ)) ^ (1 / (m : ℝ))
      ≤ ((-(Fintype.card V : ℝ) * lamN / (r - lamN)) ^ m) ^ (1 / (m : ℝ)) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _)
          (weighted_hoffman_strongPow_indepNum_le hW hrow hgap m) (by positivity)
    _ = -(Fintype.card V : ℝ) * lamN / (r - lamN) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hbound_nn,
          mul_one_div_cancel (Nat.cast_pos.mpr hm).ne', Real.rpow_one]

/-- Weighted Hoffman Shannon capacity bound when `W ≠ 0` and `0 ≤ r`. -/
theorem weighted_hoffman_shannonCapacity_le_of_nonneg {G : SimpleGraph V} {W : Matrix V V ℝ}
    (hW : W ∈ G.weightedAdjSet) (hWne : W ≠ 0) {r : ℝ} (hr : 0 ≤ r)
    (hrow : ∀ u : V, ∑ v : V, W u v = r) :
    let lamN := hW.1.isHermitian.eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
    lamN < 0 ∧ G.shannonCapacity ≤ -(Fintype.card V : ℝ) * lamN / (r - lamN) :=
  have hlt := minEig_lt_zero_of_weightedAdj hW hWne
  ⟨hlt, weighted_hoffman_shannonCapacity_le hW hrow (hlt.trans_le hr)⟩

/-- Weighted Hoffman Shannon capacity bound when `0 < r`. -/
theorem weighted_hoffman_shannonCapacity_le_of_pos {G : SimpleGraph V} {W : Matrix V V ℝ}
    (hW : W ∈ G.weightedAdjSet) {r : ℝ} (hr : 0 < r) (hrow : ∀ u : V, ∑ v : V, W u v = r) :
    let lamN := hW.1.isHermitian.eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
    lamN < 0 ∧ G.shannonCapacity ≤ -(Fintype.card V : ℝ) * lamN / (r - lamN) :=
  weighted_hoffman_shannonCapacity_le_of_nonneg hW (ne_zero_of_rowSum_pos hr hrow) hr.le hrow

end WeightedHoffmanSection

end LovaszAndWeightedHoffman

/-! ### 2. Concrete `[Nontrivial]` and Sharpness Witnesses -/

section ConcreteWitnesses

private lemma srgEigNeg_two_zero_one :
    SimpleGraph.srgEigNeg 2 0 1 = (-1 - Real.sqrt 5) / 2 := by
  rw [SimpleGraph.srgEigNeg_def, SimpleGraph.srgDiscriminant_def]; norm_num

/-- **Benchmark witness on `cycleGraph 5`** (`srg(5, 2, 0, 1)`):
Delsarte's clique bound gives `ω(C₅) ≤ √5`, Lovász's strengthened Hoffman bound gives
`Θ(C₅) ≤ ϑ(C₅) ≤ √5`, and Hoffman's chromatic bound gives `√5 ≤ χ(C₅)`. -/
theorem cycleGraph_five_section3_witness :
    IsSymmAssociationScheme (0 : Fin 3) (srgSchemeAdj (SimpleGraph.cycleGraph 5)) ∧
      ((SimpleGraph.cycleGraph 5).cliqueNum : ℝ) ≤ Real.sqrt 5 ∧
      (SimpleGraph.cycleGraph 5).shannonCapacity ≤ Real.sqrt 5 ∧
      (SimpleGraph.cycleGraph 5).lovaszTheta ≤ Real.sqrt 5 ∧
      Real.sqrt 5 ≤ ((SimpleGraph.cycleGraph 5).chromaticNumber.toNat : ℝ) := by
  have hG := SimpleGraph.isSRGWith_cycleGraph_five
  have h5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5_pos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hdelsarte : 1 - (2 : ℝ) / SimpleGraph.srgEigNeg 2 0 1 = Real.sqrt 5 := by
    rw [srgEigNeg_two_zero_one]
    have hmul : (1 - Real.sqrt 5) * ((-1 - Real.sqrt 5) / 2) = 2 := by nlinarith [h5_sq]
    linarith [eq_div_of_mul_eq (by linarith : (-1 - Real.sqrt 5) / 2 ≠ 0) hmul]
  have hhoff : -(5 : ℝ) * SimpleGraph.srgEigNeg 2 0 1 /
      ((2 : ℝ) - SimpleGraph.srgEigNeg 2 0 1) = Real.sqrt 5 := by
    rw [srgEigNeg_two_zero_one]
    have hmul : Real.sqrt 5 * ((2 : ℝ) - (-1 - Real.sqrt 5) / 2) =
        -(5 : ℝ) * ((-1 - Real.sqrt 5) / 2) := by nlinarith [h5_sq]
    exact (eq_div_of_mul_eq (by linarith : (2 : ℝ) - (-1 - Real.sqrt 5) / 2 ≠ 0) hmul).symm
  have hlamN := srg_eigenvalues₀_last hG (by decide) (by decide)
  have hlam1 := srg_eigenvalues₀_zero hG (by decide) (by decide)
  obtain ⟨hlov, hsh, _⟩ := lovasz_thm9_hoffman (SimpleGraph.cycleGraph 5) hG.regular (by decide)
  have hne_bot : SimpleGraph.cycleGraph 5 ≠ ⊥ := fun h0 ↦ by
    have hadj : (SimpleGraph.cycleGraph 5).Adj 0 1 := by decide
    rw [h0] at hadj; exact hadj
  obtain ⟨hchi, _, _⟩ := hoffman_chromaticNumber_bound hne_bot
  rw [hlam1, hlamN] at hchi; push_cast at hchi; rw [hdelsarte] at hchi
  rw [hlamN] at hsh hlov; norm_num [Fintype.card_fin] at hsh hlov
  rw [← neg_mul, hhoff] at hsh hlov
  refine ⟨isSymmAssociationScheme_srgSchemeAdj hG (by decide) (by decide), ?_, hsh, hlov, hchi⟩
  have hc := (delsarte_cliqueNum_le_of_isSRGWith hG (by decide) (by decide)).1
  push_cast at hc; rwa [hdelsarte] at hc

/-- **Complement witness on `cycleGraph 4`** (`srg(4, 2, 0, 2)`): `srgEigPos 2 0 2 = 0` and
`(cycleGraph 4)ᶜ` is `1`-regular with least eigenvalue `-1 = -0 - 1`, even though `(cycleGraph 4)ᶜ`
is disconnected (`μ' = 0`). -/
theorem cycleGraph_four_compl_witness :
    ((SimpleGraph.cycleGraph 4)ᶜ).IsRegularOfDegree 1 ∧
      (((SimpleGraph.cycleGraph 4)ᶜ).isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀
        ⟨Fintype.card (Fin 4) - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ = -1 ∧
      ((SimpleGraph.cycleGraph 4).indepNum : ℝ) ≤ 2 := by
  have hG : (SimpleGraph.cycleGraph 4).IsSRGWith 4 2 0 2 := by
    have hc : ∀ u v : Fin 4, Fintype.card ((SimpleGraph.cycleGraph 4).commonNeighbors u v) =
        ((SimpleGraph.cycleGraph 4).neighborFinset u ∩
          (SimpleGraph.cycleGraph 4).neighborFinset v).card := fun u v ↦ by
      rw [← Set.toFinset_card]; congr 1; ext w
      simp [SimpleGraph.mem_commonNeighbors, SimpleGraph.mem_neighborFinset]
    exact ⟨Fintype.card_fin 4, fun _ ↦ SimpleGraph.cycleGraph_degree_three_le,
      fun u v huv ↦ by rw [hc]; revert u v huv; decide,
      fun u v hne hna ↦ by rw [hc]; revert u v hne hna; decide⟩
  obtain ⟨hreg, heig⟩ := srg_compl_eigenvalues hG (by decide) (by decide)
  rw [SimpleGraph.srgEigPos_two_zero_two, neg_zero, zero_sub] at heig
  have hind := srg_indepNum_le_hoffman_via_delsarte hG (by decide) (by decide)
  rw [SimpleGraph.srgEigNeg_two_zero_two] at hind
  norm_num at hind; exact ⟨hreg, heig, by exact_mod_cast hind⟩

/-- **Non-regular weighted-adjacency witness** on `K₃ ⊕ K₂` (`Fin 5`): the graph is non-regular
(`deg(0) = 2 ≠ 1 = deg(3)`), yet admits a symmetric weighted adjacency matrix `W` with constant row
sum `2` and least eigenvalue `-2`, yielding `Θ(K₃ ⊕ K₂) ≤ 5 / 2`. -/
theorem nonregular_weighted_hoffman_witness :
    let G : SimpleGraph (Fin 5) := SimpleGraph.fromRel
      (fun u v : Fin 5 ↦ (u.val < 3 ∧ v.val < 3 ∧ u ≠ v) ∨ (u = 3 ∧ v = 4))
    let W : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun u v ↦
      if u.val < 3 ∧ v.val < 3 ∧ u ≠ v then 1
      else if (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) then 2 else 0
    ¬ (∃ k, G.IsRegularOfDegree k) ∧ W ∈ G.weightedAdjSet ∧
      (∀ u : Fin 5, ∑ v : Fin 5, W u v = 2) ∧ G.shannonCapacity ≤ 5 / 2 := by
  classical
  intro G W
  have hadj : ∀ u v : Fin 5, G.Adj u v ↔
      (u.val < 3 ∧ v.val < 3 ∧ u ≠ v) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) := fun u v ↦ by
    simp only [G, SimpleGraph.fromRel_adj, ne_eq]; constructor
    · rintro ⟨_, (h1 | ⟨rfl, rfl⟩) | (⟨hv, hu, hvu⟩ | ⟨rfl, rfl⟩)⟩
      exacts [Or.inl h1, Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inl ⟨hu, hv, Ne.symm hvu⟩,
        Or.inr (Or.inr ⟨rfl, rfl⟩)]
    · rintro (⟨hu, hv, huv⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      exacts [⟨huv, Or.inl (Or.inl ⟨hu, hv, huv⟩)⟩, ⟨by decide, Or.inl (Or.inr ⟨rfl, rfl⟩)⟩,
        ⟨by decide, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩]
  have hnot_reg : ¬ ∃ k, G.IsRegularOfDegree k := by
    rintro ⟨k, hk⟩
    have s0 : G.neighborFinset 0 = {1, 2} := by
      ext x; rw [G.mem_neighborFinset, hadj]; fin_cases x <;> simp
    have s3 : G.neighborFinset 3 = {4} := by
      ext x; rw [G.mem_neighborFinset, hadj]; fin_cases x <;> simp
    have h0 := hk 0; have h3 := hk 3
    rw [← G.card_neighborFinset_eq_degree, s0, Finset.card_pair (by decide)] at h0
    rw [← G.card_neighborFinset_eq_degree, s3, Finset.card_singleton] at h3; omega
  have hW_mem : W ∈ G.weightedAdjSet := by
    refine ⟨Matrix.IsSymm.ext fun u v ↦ ?_, fun u ↦ ?_, fun u v huv hna ↦ ?_⟩
    · fin_cases u <;> fin_cases v <;> simp [W]
    · fin_cases u <;> simp [W]
    · fin_cases u <;> fin_cases v <;> simp_all [W]
  have hrow : ∀ u : Fin 5, ∑ v : Fin 5, W u v = 2 := fun u ↦ by
    rw [Fin.sum_univ_five]; fin_cases u <;> simp [W] <;> norm_num
  have hlamN_ge : -2 ≤ hW_mem.1.isHermitian.eigenvalues₀ ⟨4, by decide⟩ := by
    obtain ⟨x, hx_dot, hx_eig⟩ := exists_unit_eigenvector_eigenvalues₀ hW_mem.1 ⟨4, by decide⟩
    have hq : x ⬝ᵥ (W *ᵥ x) = hW_mem.1.isHermitian.eigenvalues₀ ⟨4, by decide⟩ := by
      rw [hx_eig, dotProduct_smul, smul_eq_mul, hx_dot, mul_one]
    have hxx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 = 1 := by
      simpa [dotProduct, Fin.sum_univ_five, sq] using hx_dot
    have hquad : x ⬝ᵥ (W *ᵥ x) =
        2 * (x 0 * x 1 + x 0 * x 2 + x 1 * x 2) + 4 * (x 3 * x 4) := by
      simp [W, dotProduct, Matrix.mulVec, Fin.sum_univ_five]; ring
    nlinarith [sq_nonneg (x 0 + x 1 + x 2), sq_nonneg (x 3 + x 4)]
  obtain ⟨hlt, hsh⟩ := weighted_hoffman_shannonCapacity_le_of_pos hW_mem (by norm_num) hrow
  have hle_52 : -(Fintype.card (Fin 5) : ℝ) * hW_mem.1.isHermitian.eigenvalues₀ ⟨4, by decide⟩ /
      (2 - hW_mem.1.isHermitian.eigenvalues₀ ⟨4, by decide⟩) ≤ 5 / 2 := by
    let μ := hW_mem.1.isHermitian.eigenvalues₀ ⟨4, by decide⟩
    change -(5 : ℝ) * μ / (2 - μ) ≤ 5 / 2
    have hlt4 : μ < 0 := hlt
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  exact ⟨hnot_reg, hW_mem, hrow, hsh.trans hle_52⟩

/-- **Sharpness witness for the eigenvalue-gap condition `lamN(W) < r`**: on
`⊤ : SimpleGraph (Fin 2)` with negative edge weight `W = -A_{K₂}` (`r = -1`, `lamN(W) = -1`),
the multiplicative bound `0 * ϑ(K₂) ≤ 2` holds, whereas the divided expression
`-2 * lamN / (r - lamN) = 0 < α(K₂) = 1`. -/
theorem negative_weight_gap_sharpness_witness :
    let G : SimpleGraph (Fin 2) := ⊤
    let W : Matrix (Fin 2) (Fin 2) ℝ := -G.adjMatrix ℝ
    W ∈ G.weightedAdjSet ∧ (∀ u : Fin 2, ∑ v : Fin 2, W u v = -1) ∧
      ∃ (hW : W ∈ G.weightedAdjSet),
        hW.1.isHermitian.eigenvalues₀ ⟨1, by decide⟩ = -1 ∧
          ((-1 : ℝ) - hW.1.isHermitian.eigenvalues₀ ⟨1, by decide⟩) * G.lovaszTheta ≤
            -(Fintype.card (Fin 2) : ℝ) * hW.1.isHermitian.eigenvalues₀ ⟨1, by decide⟩ ∧
          -(Fintype.card (Fin 2) : ℝ) * hW.1.isHermitian.eigenvalues₀ ⟨1, by decide⟩ /
            ((-1 : ℝ) - hW.1.isHermitian.eigenvalues₀ ⟨1, by decide⟩) < (G.indepNum : ℝ) := by
  intro G W
  have hW_mem : W ∈ G.weightedAdjSet :=
    ⟨G.isSymm_adjMatrix.neg, fun u ↦ by simp [W, SimpleGraph.adjMatrix_apply],
      fun u v _ hna ↦ by simp [W, SimpleGraph.adjMatrix_apply, hna]⟩
  have hrow : ∀ u : Fin 2, ∑ v : Fin 2, W u v = -1 := fun u ↦ by
    fin_cases u <;> simp [W, G, Fin.sum_univ_two]
  have hlamN_eq : hW_mem.1.isHermitian.eigenvalues₀ ⟨1, by decide⟩ = -1 := by
    have hle : hW_mem.1.isHermitian.eigenvalues₀ ⟨1, by decide⟩ ≤ -1 := by
      simpa using eigenvalues₀_last_le_rowSum hW_mem.1 hrow
    have hge : -1 ≤ hW_mem.1.isHermitian.eigenvalues₀ ⟨1, by decide⟩ := by
      obtain ⟨x, hx_dot, hx_eig⟩ := exists_unit_eigenvector_eigenvalues₀ hW_mem.1 ⟨1, by decide⟩
      have hq : x ⬝ᵥ (W *ᵥ x) = hW_mem.1.isHermitian.eigenvalues₀ ⟨1, by decide⟩ := by
        rw [hx_eig, dotProduct_smul, smul_eq_mul, hx_dot, mul_one]
      have hxx : x 0 ^ 2 + x 1 ^ 2 = 1 := by simpa [dotProduct, Fin.sum_univ_two, sq] using hx_dot
      have hquad : x ⬝ᵥ (W *ᵥ x) = -2 * x 0 * x 1 := by
        simp [W, G, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
      nlinarith [sq_nonneg (x 0 - x 1)]
    exact le_antisymm hle hge
  refine ⟨hW_mem, hrow, hW_mem, hlamN_eq, weighted_hoffman_lovaszTheta_mul_le hW_mem hrow, ?_⟩
  rw [hlamN_eq, sub_self, div_zero]
  have h1 : 1 ≤ G.indepNum :=
    (show G.IsIndepSet (({0} : Finset (Fin 2)) : Set (Fin 2)) by simp).card_le_indepNum
  exact_mod_cast (by omega : 0 < G.indepNum)

end ConcreteWitnesses

end Papers.arxiv_2102_05529
