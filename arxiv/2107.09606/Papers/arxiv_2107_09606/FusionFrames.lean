module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Akrami, P. G. Casazza, M. A. Hasankhani
   Fard, A. Rahimi, "A note on phase (norm) retrievable Real Hilbert space (fusion) frames",
   arXiv:2107.09606, https://arxiv.org/abs/2107.09606. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_09606.VectorRetrieval
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Data.Nat.Pairing

/-!
# Phase Retrievable Fusion Frames and Lifting Local Frames

Formalization of the first half of Section 2 (lines 239–284) of
`main.tex` (`arXiv:2107.09606v2`) under standard Lean axioms: weight
independence of fusion-frame retrieval, orthonormal-basis characterization of subspace phase
retrieval, the 4-subspace `ℝ³` counterexample and general impossibility, and lifting local
norm-retrievable frames (together with an infinite-index counterexample showing uniform local
frame bounds are required when `I` is infinite).

## Main declarations

- Weight independence (Remark 2.4): `isFusionFrame_weight_rescale`, `isFusionFrame_one_of_bounds`,
  `exists_isFusionFrame_one_of_isFusionFrame`, `exists_isFusionFrame_of_isFusionFrame_one`.
- Orthonormal-basis characterization (``, Theorem 2.5):
  `subspacesDoPhaseRetrieval_iff_forall_orthonormalBasis_fin`,
  `subspacesDoPhaseRetrieval_iff_forall_orthonormalBasis`,
  `orthonormalBasis_doesNormRetrieval_submodule`.
- Four-subspace `ℝ³` counterexample (lines 258–264): `stdThree`, `twistedThree`,
  `orthonormal_twistedThree`, `isFullSparkVec_stdThree_union_twistedThree`, `fiveFullSparkFamily`,
  `isFullSparkVec_fiveFullSparkFamily`, `doesPhaseRetrieval_fiveFullSparkFamily`,
  `fourSubspacesCounterexample`, `isFusionFrame_fourSubspacesCounterexample`,
  `not_subspacesDoPhaseRetrieval_fourSubspacesCounterexample`,
  `not_subspacesDoPhaseRetrieval_finFour_euclideanThree`.
- Lifting local norm-retrievable frames (``,
  Theorem 2.6): `SubspacesDoPhaseRetrieval.doesPhaseRetrieval_sigma`,
  `SubspacesDoNormRetrieval.doesNormRetrieval_sigma`,
  `IsFusionFrame.isHilbertFrame_sigma_of_uniform_bounds`,
  `IsFusionFrame.isHilbertFrame_sigma_of_fintype`,
  `exists_infinite_fusionFrame_local_frames_not_bessel`.

## Source correspondence

From `main.tex` (`arXiv:2107.09606v2`, lines 239–284):
- Remark 2.4, Theorem 2.5 (``), 4-subspace `ℝ³` example (lines 258–264), Remark (line
  265), and Theorem 2.6 (``).

## Formalization Notes

- **Theorem 2.6 (``, lines 270–272)**: For infinite
  `I`, uniform local frame bounds across `i ∈ I` are required for `{v_i f_{i,j}}` to be a Hilbert
  frame (`exists_infinite_fusionFrame_local_frames_not_bessel`; compare line 249).
-/

public section

open Filter Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal lp

namespace Papers.arxiv_2107_09606

/-! ### Weight independence and fusion-frame rescaling -/

section WeightIndependence

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Uniformly bounded positive weights `0 < c ≤ v i ≤ C` preserve fusion-frame bounds when
rescaling from unit weights `1` to `v`. -/
theorem isFusionFrame_weight_rescale {W : ι → Submodule ℝ H}
    [∀ i, (W i).HasOrthogonalProjection] {v : ι → ℝ} {A B c C : ℝ}
    (hW : IsFusionFrame W (fun _ ↦ 1) A B) (hc : 0 < c) (hcC : c ≤ C)
    (hv : ∀ i, c ≤ v i ∧ v i ≤ C) :
    IsFusionFrame W v (c ^ 2 * A) (C ^ 2 * B) := by
  obtain ⟨hA, hAB, _, hxf⟩ := isFusionFrame_iff.mp hW
  refine isFusionFrame_iff.mpr ⟨mul_pos (sq_pos_of_pos hc) hA,
    mul_le_mul (by nlinarith) hAB hA.le (sq_nonneg C),
    fun i ↦ hc.trans_le (hv i).1, fun x ↦ ?_⟩
  obtain ⟨hsum, hlow, hhigh⟩ := hxf x
  simp only [one_pow, one_mul] at hsum hlow hhigh
  have hle : ∀ i, v i ^ 2 * ‖(W i).starProjection x‖ ^ 2 ≤
      C ^ 2 * ‖(W i).starProjection x‖ ^ 2 := fun i ↦
    mul_le_mul_of_nonneg_right (by nlinarith [hc.le.trans (hv i).1, (hv i).2]) (sq_nonneg _)
  have hge : ∀ i, c ^ 2 * ‖(W i).starProjection x‖ ^ 2 ≤
      v i ^ 2 * ‖(W i).starProjection x‖ ^ 2 := fun i ↦
    mul_le_mul_of_nonneg_right (by nlinarith [(hv i).1]) (sq_nonneg _)
  have hsum_v : Summable (fun i ↦ v i ^ 2 * ‖(W i).starProjection x‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle (hsum.mul_left (C ^ 2))
  refine ⟨hsum_v, ?_, ?_⟩
  · have h1 : c ^ 2 * A * ‖x‖ ^ 2 ≤ c ^ 2 * ∑' i, ‖(W i).starProjection x‖ ^ 2 := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlow (sq_nonneg c)
    exact h1.trans (tsum_mul_left.symm.trans_le ((hsum.mul_left _).tsum_le_tsum hge hsum_v))
  · have h2 : C ^ 2 * ∑' i, ‖(W i).starProjection x‖ ^ 2 ≤ C ^ 2 * B * ‖x‖ ^ 2 := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hhigh (sq_nonneg C)
    exact ((hsum_v.tsum_le_tsum hle (hsum.mul_left _)).trans_eq tsum_mul_left).trans h2

/-- Replacing uniformly bounded positive weights `0 < c ≤ v i ≤ C` in a fusion frame by unit
weights `1` yields a fusion frame with bounds `A / C ^ 2` and `B / c ^ 2`. -/
theorem isFusionFrame_one_of_bounds {W : ι → Submodule ℝ H}
    [∀ i, (W i).HasOrthogonalProjection] {v : ι → ℝ} {A B c C : ℝ}
    (hW : IsFusionFrame W v A B) (hc : 0 < c) (hcC : c ≤ C)
    (hv : ∀ i, c ≤ v i ∧ v i ≤ C) :
    IsFusionFrame W (fun _ ↦ 1) (A / C ^ 2) (B / c ^ 2) := by
  obtain ⟨hA, hAB, _, hxf⟩ := isFusionFrame_iff.mp hW
  have hC : 0 < C := hc.trans_le hcC
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc; have hC2 : 0 < C ^ 2 := sq_pos_of_pos hC
  refine isFusionFrame_iff.mpr ⟨div_pos hA hC2, (div_le_div_of_nonneg_right hAB hC2.le).trans
    (div_le_div_of_nonneg_left (hA.le.trans hAB) hc2 (by nlinarith)), fun _ ↦ one_pos, fun x ↦ ?_⟩
  obtain ⟨hsum, hlow, hhigh⟩ := hxf x
  have hle : ∀ i, (1 : ℝ) ^ 2 * ‖(W i).starProjection x‖ ^ 2 ≤
      (c ^ 2)⁻¹ * (v i ^ 2 * ‖(W i).starProjection x‖ ^ 2) := fun i ↦ by
    have hci : c ^ 2 ≤ v i ^ 2 := by nlinarith [(hv i).1]
    rw [one_pow, one_mul, ← mul_assoc]
    calc ‖(W i).starProjection x‖ ^ 2 = (c ^ 2)⁻¹ * c ^ 2 * ‖(W i).starProjection x‖ ^ 2 := by
          field_simp [hc.ne']
      _ ≤ (c ^ 2)⁻¹ * v i ^ 2 * ‖(W i).starProjection x‖ ^ 2 := by gcongr
  have hge : ∀ i, (C ^ 2)⁻¹ * (v i ^ 2 * ‖(W i).starProjection x‖ ^ 2) ≤
      (1 : ℝ) ^ 2 * ‖(W i).starProjection x‖ ^ 2 := fun i ↦ by
    have hviC : v i ^ 2 ≤ C ^ 2 := by nlinarith [hc.le.trans (hv i).1, (hv i).2]
    rw [one_pow, one_mul, ← mul_assoc]
    calc (C ^ 2)⁻¹ * v i ^ 2 * ‖(W i).starProjection x‖ ^ 2
        ≤ (C ^ 2)⁻¹ * C ^ 2 * ‖(W i).starProjection x‖ ^ 2 := by gcongr
      _ = ‖(W i).starProjection x‖ ^ 2 := by field_simp [hC.ne']
  have hsum1 : Summable (fun i ↦ (1 : ℝ) ^ 2 * ‖(W i).starProjection x‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle (hsum.mul_left (c ^ 2)⁻¹)
  refine ⟨hsum1, ?_, ?_⟩
  · have h1 : A / C ^ 2 * ‖x‖ ^ 2 ≤ (C ^ 2)⁻¹ * ∑' i, v i ^ 2 * ‖(W i).starProjection x‖ ^ 2 := by
      rw [div_eq_inv_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hC2.le)
    exact h1.trans (tsum_mul_left.symm.trans_le ((hsum.mul_left _).tsum_le_tsum hge hsum1))
  · have h2 : (c ^ 2)⁻¹ * ∑' i, v i ^ 2 * ‖(W i).starProjection x‖ ^ 2 ≤ B / c ^ 2 * ‖x‖ ^ 2 := by
      rw [div_eq_inv_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left hhigh (inv_nonneg.mpr hc2.le)
    exact ((hsum1.tsum_le_tsum hle (hsum.mul_left _)).trans_eq tsum_mul_left).trans h2

private lemma exists_pos_bounds_finite {ι : Type*} [Finite ι] [Nonempty ι]
    {v : ι → ℝ} (hv : ∀ i, 0 < v i) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ i, c ≤ v i ∧ v i ≤ C := by
  cases nonempty_fintype ι
  let c := Finset.univ.inf' Finset.univ_nonempty v
  let C := Finset.univ.sup' Finset.univ_nonempty v
  have hc : 0 < c := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hv i
  have hb : ∀ i, c ≤ v i ∧ v i ≤ C := fun i ↦
    ⟨Finset.inf'_le v (Finset.mem_univ i), Finset.le_sup' v (Finset.mem_univ i)⟩
  let i₀ : ι := Classical.arbitrary ι
  exact ⟨c, C, hc, (hb i₀).1.trans (hb i₀).2, hb⟩

/-- Any finite fusion frame `{(W_i, v_i)}` remains a fusion frame with unit weights `1`, and
retrieval properties depend only on `W`. -/
theorem exists_isFusionFrame_one_of_isFusionFrame [Finite ι]
    {W : ι → Submodule ℝ H} [∀ i, (W i).HasOrthogonalProjection]
    {v : ι → ℝ} {A B : ℝ} (hW : IsFusionFrame W v A B) :
    ∃ A' B' : ℝ, IsFusionFrame W (fun _ ↦ 1) A' B' := by
  obtain ⟨hA, hAB, hvpos, hxf⟩ := isFusionFrame_iff.mp hW
  by_cases hι : Nonempty ι
  · obtain ⟨c, C, hc, hcC, hv⟩ := exists_pos_bounds_finite hvpos
    exact ⟨_, _, isFusionFrame_one_of_bounds hW hc hcC hv⟩
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    exact ⟨A, B, isFusionFrame_iff.mpr ⟨hA, hAB, fun i ↦ (hι ⟨i⟩).elim,
      fun x ↦ by simpa [tsum_empty] using hxf x⟩⟩

/-- Any finite unit-weight fusion frame `{(W_i, 1)}` remains a fusion frame under any positive
weights `v : ι → ℝ`. -/
theorem exists_isFusionFrame_of_isFusionFrame_one [Finite ι]
    {W : ι → Submodule ℝ H} [∀ i, (W i).HasOrthogonalProjection]
    {v : ι → ℝ} (hvpos : ∀ i, 0 < v i) {A B : ℝ}
    (hW : IsFusionFrame W (fun _ ↦ 1) A B) :
    ∃ A' B' : ℝ, IsFusionFrame W v A' B' := by
  obtain ⟨hA, hAB, _, hxf⟩ := isFusionFrame_iff.mp hW
  by_cases hι : Nonempty ι
  · obtain ⟨c, C, hc, hcC, hv⟩ := exists_pos_bounds_finite hvpos
    exact ⟨_, _, isFusionFrame_weight_rescale hW hc hcC hv⟩
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    exact ⟨A, B, isFusionFrame_iff.mpr ⟨hA, hAB, hvpos, fun x ↦ by simpa [tsum_empty] using hxf x⟩⟩
end WeightIndependence

/-! ### Orthonormal-basis characterization of subspace phase retrieval -/
section OrthonormalBasisChar
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Inner product with `w ∈ U` passes through `U.starProjection`. -/
theorem inner_starProjection_eq_inner_of_mem (U : Submodule ℝ H)
    [U.HasOrthogonalProjection] (x : H) {w : H} (hw : w ∈ U) :
    ⟪U.starProjection x, w⟫_ℝ = ⟪x, w⟫_ℝ := by
  have h := U.starProjection_inner_eq_zero x w hw
  rw [inner_sub_left, sub_eq_zero] at h; exact h.symm

private lemma inner_orthogonalProjectionOnto_eq (U : Submodule ℝ H) [U.HasOrthogonalProjection]
    (x : H) (w : U) : ⟪U.orthogonalProjectionOnto x, w⟫_ℝ = ⟪x, (w : H)⟫_ℝ := by
  change ⟪(U.orthogonalProjectionOnto x : H), (w : H)⟫_ℝ = _
  rw [U.coe_orthogonalProjectionOnto_apply x]
  exact inner_starProjection_eq_inner_of_mem U x w.2

/-- Parseval identity for an orthonormal basis of a closed subspace `U`:
`‖U.starProjection x‖ ^ 2 = ∑ j, |⟪x, (b j : H)⟫_ℝ| ^ 2`. -/
theorem norm_sq_starProjection_eq_sum_orthonormalBasis {κ : Type*} [Fintype κ]
    (U : Submodule ℝ H) [U.HasOrthogonalProjection] (b : OrthonormalBasis κ ℝ U) (x : H) :
    ‖U.starProjection x‖ ^ 2 = ∑ j : κ, |⟪x, (b j : H)⟫_ℝ| ^ 2 := by
  have hnorm : ‖U.starProjection x‖ = ‖b.repr (U.orthogonalProjectionOnto x)‖ := by
    rw [← U.coe_orthogonalProjectionOnto_apply x, Submodule.norm_coe, b.repr.norm_map]
  rw [hnorm, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [b.repr_apply_apply, Real.norm_eq_abs, real_inner_comm, inner_orthogonalProjectionOnto_eq]

/-- If `{W_i}` does phase retrieval, then concatenating any family of finite orthonormal bases
`{b i j}` for `W_i` does phase retrieval in `H`. -/
theorem SubspacesDoPhaseRetrieval.doesPhaseRetrieval_orthonormalBasis
    {W : ι → Submodule ℝ H} [∀ i, (W i).HasOrthogonalProjection]
    (hW : SubspacesDoPhaseRetrieval W) {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (b : ∀ i, OrthonormalBasis (κ i) ℝ (W i)) :
    DoesPhaseRetrieval (fun p : Σ i, κ i ↦ (b p.1 p.2 : H)) := by
  refine doesPhaseRetrieval_iff.mpr fun x y hxy ↦ (subspacesDoPhaseRetrieval_iff.mp hW) x y
    fun i ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_starProjection_eq_sum_orthonormalBasis (W i) (b i) x,
    norm_sq_starProjection_eq_sum_orthonormalBasis (W i) (b i) y]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hxy ⟨i, j⟩]

private lemma exists_onb_abs_inner_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {u v : E} (huv : ‖u‖ = ‖v‖) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E,
      ∀ j, |⟪u, b j⟫_ℝ| = |⟪v, b j⟫_ℝ| := by
  classical
  by_cases hadd : u + v = 0
  · exact ⟨stdOrthonormalBasis ℝ E, fun j ↦ by
      rw [eq_neg_of_add_eq_zero_left hadd, inner_neg_left, abs_neg]⟩
  by_cases hsub : u - v = 0
  · exact ⟨stdOrthonormalBasis ℝ E, fun j ↦ by rw [sub_eq_zero.mp hsub]⟩
  let e0 : E := ‖u + v‖⁻¹ • (u + v)
  let e1 : E := ‖u - v‖⁻¹ • (u - v)
  have he0_norm : ‖e0‖ = 1 := norm_smul_inv_norm hadd
  have he1_norm : ‖e1‖ = 1 := norm_smul_inv_norm hsub
  have huv_orth : ⟪u + v, u - v⟫_ℝ = 0 := by
    rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_comm v u, huv]; ring
  have he01_orth : ⟪e0, e1⟫_ℝ = 0 := by
    simp only [e0, e1, inner_smul_left, inner_smul_right, RCLike.conj_to_real, huv_orth, mul_zero]
  have horth2 : Orthonormal ℝ ![e0, e1] := by
    refine ⟨fun i ↦ by fin_cases i <;> assumption, fun i j hij ↦ ?_⟩
    fin_cases i <;> fin_cases j <;>
      first | exact (hij rfl).elim | exact he01_orth | exact (real_inner_comm _ _).trans he01_orth
  have hdim : 2 ≤ Module.finrank ℝ E := by
    simpa [Fintype.card_fin] using horth2.linearIndependent.fintype_card_le_finrank
  let idx0 : Fin (Module.finrank ℝ E) := ⟨0, by omega⟩
  let idx1 : Fin (Module.finrank ℝ E) := ⟨1, by omega⟩
  have h01_ne : idx0 ≠ idx1 := Fin.ne_of_val_ne (by simp [idx0, idx1])
  let vec : Fin (Module.finrank ℝ E) → E := fun j ↦
    if j = idx0 then e0 else if j = idx1 then e1 else 0
  let s : Set (Fin (Module.finrank ℝ E)) := {idx0, idx1}
  have hs_orth : Orthonormal ℝ (s.domRestrict vec) := by
    refine ⟨fun a ↦ ?_, fun a b hab ↦ ?_⟩
    · rcases a.2 with ha | ha
      · simp [vec, ha, he0_norm]
      · rw [Set.mem_singleton_iff] at ha; simp [vec, ha, h01_ne.symm, he1_norm]
    · rcases a.2 with ha | ha <;> rcases b.2 with hb | hb
      · exact absurd (Subtype.ext (ha.trans hb.symm)) hab
      · rw [Set.mem_singleton_iff] at hb; simp [vec, ha, hb, h01_ne.symm, he01_orth]
      · rw [Set.mem_singleton_iff] at ha
        simp [vec, ha, hb, h01_ne.symm, real_inner_comm, he01_orth]
      · rw [Set.mem_singleton_iff] at ha hb
        exact absurd (Subtype.ext (ha.trans hb.symm)) hab
  obtain ⟨b, hb⟩ := hs_orth.exists_orthonormalBasis_extension_of_card_eq (Fintype.card_fin _).symm
  have hb0 : b idx0 = e0 := by simpa [vec] using hb idx0 (Or.inl rfl)
  have hb1 : b idx1 = e1 := by simpa [vec, h01_ne.symm] using hb idx1 (Or.inr rfl)
  refine ⟨b, fun j ↦ ?_⟩
  by_cases hj0 : j = idx0
  · have hinner : ⟪u, u + v⟫_ℝ = ⟪v, u + v⟫_ℝ := by
      rw [inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, real_inner_comm v u, huv]; ring
    simp only [hj0, hb0, e0, inner_smul_right, hinner]
  · by_cases hj1 : j = idx1
    · have hinner : ⟪u, u - v⟫_ℝ = -⟪v, u - v⟫_ℝ := by
        rw [inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
          real_inner_self_eq_norm_sq, real_inner_comm v u, huv]; ring
      simp only [hj1, hb1, e1, inner_smul_right, hinner, mul_neg, abs_neg]
    · have hsum0 : ⟪u + v, b j⟫_ℝ = 0 := by
        have h : ⟪e0, b j⟫_ℝ = 0 := by rw [← hb0]; exact b.orthonormal.2 (Ne.symm hj0)
        rw [inner_smul_left, RCLike.conj_to_real, mul_eq_zero, inv_eq_zero, norm_eq_zero] at h
        exact h.resolve_left hadd
      have hsub0 : ⟪u - v, b j⟫_ℝ = 0 := by
        have h : ⟪e1, b j⟫_ℝ = 0 := by rw [← hb1]; exact b.orthonormal.2 (Ne.symm hj1)
        rw [inner_smul_left, RCLike.conj_to_real, mul_eq_zero, inv_eq_zero, norm_eq_zero] at h
        exact h.resolve_left hsub
      rw [inner_add_left] at hsum0; rw [inner_sub_left] at hsub0
      rw [show ⟪u, b j⟫_ℝ = 0 by linarith, show ⟪v, b j⟫_ℝ = 0 by linarith]

/-- A family of subspaces `{W_i}` in a finite-dimensional real inner product space does phase
retrieval if and only if for every choice of `Fin`-indexed orthonormal bases `{b i}` of `W_i`,
the combined family does phase retrieval. -/
theorem subspacesDoPhaseRetrieval_iff_forall_orthonormalBasis_fin
    [FiniteDimensional ℝ H] (W : ι → Submodule ℝ H) :
    SubspacesDoPhaseRetrieval W ↔
      ∀ b : ∀ i : ι, OrthonormalBasis (Fin (Module.finrank ℝ (W i))) ℝ (W i),
        DoesPhaseRetrieval (fun p : Σ i, Fin (Module.finrank ℝ (W i)) ↦ (b p.1 p.2 : H)) := by
  refine ⟨fun hW b ↦ hW.doesPhaseRetrieval_orthonormalBasis b, fun hforall ↦ ?_⟩
  rw [subspacesDoPhaseRetrieval_iff]; intro x y hxy
  have hex : ∀ i : ι, ∃ b_i : OrthonormalBasis (Fin (Module.finrank ℝ (W i))) ℝ (W i),
      ∀ j, |⟪(W i).orthogonalProjectionOnto x, b_i j⟫_ℝ| =
        |⟪(W i).orthogonalProjectionOnto y, b_i j⟫_ℝ| := fun i ↦ exists_onb_abs_inner_eq (by
    rw [← Submodule.norm_coe, ← Submodule.norm_coe,
      (W i).coe_orthogonalProjectionOnto_apply x, (W i).coe_orthogonalProjectionOnto_apply y]
    exact hxy i)
  choose b hb using hex
  refine (doesPhaseRetrieval_iff.mp (hforall b)) x y fun p ↦ ?_
  rw [← inner_orthogonalProjectionOnto_eq (W p.1) x, ← inner_orthogonalProjectionOnto_eq (W p.1) y]
  exact hb p.1 p.2

/-- Subspace phase-retrieval characterization across arbitrary finite index types in `Type w`:
`{W_i}` does phase retrieval iff for every `κ : ι → Type w` with `[∀ i, Fintype (κ i)]` and every
family of orthonormal bases `b i` of `W i`, the combined family does phase retrieval. -/
theorem subspacesDoPhaseRetrieval_iff_forall_orthonormalBasis.{w}
    [FiniteDimensional ℝ H] (W : ι → Submodule ℝ H) :
    SubspacesDoPhaseRetrieval W ↔
      ∀ (κ : ι → Type w) [∀ i, Fintype (κ i)] (b : ∀ i, OrthonormalBasis (κ i) ℝ (W i)),
        DoesPhaseRetrieval (fun p : Σ i, κ i ↦ (b p.1 p.2 : H)) := by
  refine ⟨fun hW _ _ b ↦ hW.doesPhaseRetrieval_orthonormalBasis b, fun hforall ↦
    (subspacesDoPhaseRetrieval_iff_forall_orthonormalBasis_fin W).mpr fun b ↦ ?_⟩
  have h := hforall (fun i ↦ ULift.{w} (Fin (Module.finrank ℝ (W i))))
    (fun i ↦ (b i).reindex Equiv.ulift.symm)
  rw [doesPhaseRetrieval_iff] at h ⊢
  intro x y hxy
  exact h x y fun ⟨i, ⟨j⟩⟩ ↦ by simpa using hxy ⟨i, j⟩

/-- Every finite orthonormal basis of a closed subspace `U` does norm retrieval in `U`. -/
theorem orthonormalBasis_doesNormRetrieval_submodule {κ : Type*} [Fintype κ]
    (U : Submodule ℝ H) (b : OrthonormalBasis κ ℝ U) :
    DoesNormRetrieval b := by
  rw [doesNormRetrieval_iff]; intro u v huv
  have hparseval : ∀ w : U, ‖w‖ ^ 2 = ∑ j : κ, |⟪w, b j⟫_ℝ| ^ 2 := fun w ↦ by
    rw [← b.repr.norm_map w, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [b.repr_apply_apply, Real.norm_eq_abs, real_inner_comm]
  exact (sq_eq_sq₀ (norm_nonneg u) (norm_nonneg v)).mp <| by
    rw [hparseval u, hparseval v]; exact Finset.sum_congr rfl fun j _ ↦ by rw [huv j]

end OrthonormalBasisChar

/-! ### Four-subspace `ℝ³` counterexample and general impossibility -/

section FourSubspacesCounterexample

/-- Standard basis vectors `{φ₀, φ₁, φ₂}` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def stdThree (i : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.basisFun (Fin 3) ℝ i

/-- Definitional equation for `stdThree`. -/
theorem stdThree_def (i : Fin 3) :
    stdThree i = EuclideanSpace.basisFun (Fin 3) ℝ i := by rfl

/-- Second orthonormal basis `{ψ₀, ψ₁, ψ₂}` in `EuclideanSpace ℝ (Fin 3)` forming a full-spark
union with `stdThree`. -/
noncomputable def twistedThree : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![WithLp.toLp 2 ![2 / 3, 2 / 3, 1 / 3], WithLp.toLp 2 ![-2 / 3, 1 / 3, 2 / 3],
    WithLp.toLp 2 ![1 / 3, -2 / 3, 2 / 3]]

/-- Definitional equation for `twistedThree`. -/
theorem twistedThree_def :
    twistedThree = ![WithLp.toLp 2 ![2 / 3, 2 / 3, 1 / 3],
      WithLp.toLp 2 ![-2 / 3, 1 / 3, 2 / 3],
      WithLp.toLp 2 ![1 / 3, -2 / 3, 2 / 3]] := by rfl

/-- `twistedThree` is an orthonormal family in `EuclideanSpace ℝ (Fin 3)`. -/
theorem orthonormal_twistedThree : Orthonormal ℝ twistedThree := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · have hsq : ‖twistedThree i‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      fin_cases i <;> simp [twistedThree, Fin.sum_univ_three] <;> norm_num
    nlinarith [norm_nonneg (twistedThree i)]
  · fin_cases i <;> fin_cases j <;>
      first | exact (hij rfl).elim |
        (simp only [twistedThree, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)

private noncomputable def sixFullSparkFamily : Fin 6 → EuclideanSpace ℝ (Fin 3) :=
  ![stdThree 0, stdThree 1, stdThree 2, twistedThree 0, twistedThree 1, twistedThree 2]

private lemma isFullSparkVec_sixFullSparkFamily : IsFullSparkVec sixFullSparkFamily := by
  rw [isFullSparkVec_iff_matrixIsFullSpark (by norm_num : 3 < 6) sixFullSparkFamily,
    Matrix.isFullSpark_iff_forall_det_submatrix_ne_zero
      (by norm_num : Fintype.card (Fin 3) < Fintype.card (Fin 6))]
  intro cols
  have h01 : cols 0 ≠ cols 1 := cols.injective.ne (by decide)
  have h02 : cols 0 ≠ cols 2 := cols.injective.ne (by decide)
  have h12 : cols 1 ≠ cols 2 := cols.injective.ne (by decide)
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.of_apply, id_eq]
  generalize cols 0 = a at h01 h02 ⊢
  generalize cols 1 = b at h01 h12 ⊢
  generalize cols 2 = c at h02 h12 ⊢
  fin_cases a <;> fin_cases b <;>
    first | exact absurd rfl h01 |
      (fin_cases c <;>
        first | exact absurd rfl h02 | exact absurd rfl h12 |
          (simp only [sixFullSparkFamily, stdThree, twistedThree, EuclideanSpace.basisFun_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num))

/-- The 6-vector union `Sum.elim stdThree twistedThree` of the two orthonormal bases `{φ_i}` and
`{ψ_i}` is full spark in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isFullSparkVec_stdThree_union_twistedThree :
    IsFullSparkVec (Sum.elim stdThree twistedThree) := by
  have heq : (Sum.elim stdThree twistedThree : Fin 3 ⊕ Fin 3 → EuclideanSpace ℝ (Fin 3)) =
      sixFullSparkFamily ∘ finSumFinEquiv := by
    ext x
    rcases x with i | i <;> fin_cases i <;> rfl
  rw [heq, isFullSparkVec_iff]
  obtain ⟨_, hli⟩ := isFullSparkVec_iff.mp isFullSparkVec_sixFullSparkFamily
  refine ⟨by simp, fun s hs ↦ ?_⟩
  let t : Finset (Fin 6) := s.map finSumFinEquiv.toEmbedding
  have ht : t.card = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    simpa [t] using hs
  have hlit := hli t ht
  let f : s → t := fun x ↦ ⟨finSumFinEquiv x.1, Finset.mem_map_of_mem _ x.2⟩
  have hf_inj : Function.Injective f := fun x y hxy ↦
    Subtype.ext (finSumFinEquiv.injective (congrArg Subtype.val hxy))
  exact hlit.comp f hf_inj

/-- Five-vector family `{φ₀, φ₁, φ₂, ψ₀, ψ₁}` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def fiveFullSparkFamily : Fin 5 → EuclideanSpace ℝ (Fin 3) :=
  ![stdThree 0, stdThree 1, stdThree 2, twistedThree 0, twistedThree 1]

/-- Definitional equation for `fiveFullSparkFamily`. -/
theorem fiveFullSparkFamily_def :
    fiveFullSparkFamily =
      ![stdThree 0, stdThree 1, stdThree 2, twistedThree 0, twistedThree 1] := by rfl

/-- `{φ₀, φ₁, φ₂, ψ₀, ψ₁}` is full spark in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isFullSparkVec_fiveFullSparkFamily : IsFullSparkVec fiveFullSparkFamily := by
  have heq : fiveFullSparkFamily = sixFullSparkFamily ∘ Fin.castLE (by decide) := by
    ext i; fin_cases i <;> rfl
  rw [heq, isFullSparkVec_iff]
  obtain ⟨_, hli⟩ := isFullSparkVec_iff.mp isFullSparkVec_sixFullSparkFamily
  refine ⟨by simp, fun s hs ↦ ?_⟩
  let emb : Fin 5 ↪ Fin 6 := ⟨Fin.castLE (by decide), Fin.castLE_injective _⟩
  let t : Finset (Fin 6) := s.map emb
  have ht : t.card = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by simpa [t] using hs
  have hlit := hli t ht
  let eqv : s ≃ t :=
    { toFun := fun x ↦ ⟨emb x.1, Finset.mem_map_of_mem _ x.2⟩
      invFun := fun y ↦ ⟨Classical.choose (Finset.mem_map.mp y.2),
        (Classical.choose_spec (Finset.mem_map.mp y.2)).1⟩
      left_inv := fun x ↦ Subtype.ext <| emb.injective <|
        (Classical.choose_spec (Finset.mem_map.mp (Finset.mem_map_of_mem emb x.2))).2
      right_inv := fun y ↦ Subtype.ext (Classical.choose_spec (Finset.mem_map.mp y.2)).2 }
  exact hlit.comp eqv eqv.injective

/-- `{φ₀, φ₁, φ₂, ψ₀, ψ₁}` does phase retrieval in `EuclideanSpace ℝ (Fin 3)`. -/
theorem doesPhaseRetrieval_fiveFullSparkFamily : DoesPhaseRetrieval fiveFullSparkFamily :=
  doesPhaseRetrieval_of_isFullSparkVec isFullSparkVec_fiveFullSparkFamily (by simp)

/-- Four-subspace family `W₀ = [φ₀], W₁ = [φ₁], W₂ = [φ₂], W₃ = [ψ₀, ψ₁]` in `ℝ³`. -/
noncomputable def fourSubspacesCounterexample :
    Fin 4 → Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
  ![Submodule.span ℝ {stdThree 0}, Submodule.span ℝ {stdThree 1}, Submodule.span ℝ {stdThree 2},
    Submodule.span ℝ {twistedThree 0, twistedThree 1}]

/-- Definitional equation for `fourSubspacesCounterexample`. -/
theorem fourSubspacesCounterexample_def :
    fourSubspacesCounterexample =
      ![Submodule.span ℝ {stdThree 0}, Submodule.span ℝ {stdThree 1},
        Submodule.span ℝ {stdThree 2},
        Submodule.span ℝ {twistedThree 0, twistedThree 1}] := by rfl

private lemma norm_starProjection_span_stdThree (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    ‖(Submodule.span ℝ {stdThree i}).starProjection x‖ = |x i| := by
  have hnorm : ‖stdThree i‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 i
  have hp_orth : x - x i • stdThree i ∈ (Submodule.span ℝ {stdThree i})ᗮ := by
    rw [Submodule.mem_orthogonal']; rintro w hw
    rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
    have hinner : ⟪x, stdThree i⟫_ℝ = x i := by
      simpa [stdThree, real_inner_comm] using
        ((EuclideanSpace.basisFun (Fin 3) ℝ).repr_apply_apply x i).symm
    rw [inner_smul_right, inner_sub_left, inner_smul_left, RCLike.conj_to_real, hinner,
      real_inner_self_eq_norm_sq, hnorm, one_pow, mul_one, sub_self, mul_zero]
  rw [Submodule.eq_starProjection_of_mem_orthogonal
    (Submodule.smul_mem _ _ (Submodule.subset_span rfl)) hp_orth,
    norm_smul, Real.norm_eq_abs, hnorm, mul_one]

/-- `{W_i}_{i < 4}` is a `(1, 2)`-fusion frame with unit weights in `ℝ³`. -/
theorem isFusionFrame_fourSubspacesCounterexample :
    IsFusionFrame fourSubspacesCounterexample (fun _ ↦ 1) 1 2 := by
  refine isFusionFrame_iff.mpr ⟨one_pos, by norm_num, fun _ ↦ one_pos, fun x ↦ ?_⟩
  have hsum' : ‖(Submodule.span ℝ {stdThree 0}).starProjection x‖ ^ 2 +
      ‖(Submodule.span ℝ {stdThree 1}).starProjection x‖ ^ 2 +
      ‖(Submodule.span ℝ {stdThree 2}).starProjection x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_starProjection_span_stdThree, norm_starProjection_span_stdThree,
      norm_starProjection_span_stdThree, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs]
  have hle : ‖(Submodule.span ℝ {twistedThree 0, twistedThree 1}).starProjection x‖ ^ 2 ≤
      ‖x‖ ^ 2 := by
    linarith [Submodule.norm_sq_eq_add_norm_sq_starProjection x
      (Submodule.span ℝ {twistedThree 0, twistedThree 1}),
      sq_nonneg ‖(Submodule.span ℝ {twistedThree 0, twistedThree 1})ᗮ.starProjection x‖]
  refine ⟨(hasSum_fintype _).summable, ?_, ?_⟩ <;>
    (rw [tsum_fintype, Fin.sum_univ_four]
     dsimp [fourSubspacesCounterexample]; simp only [one_pow, one_mul])
  · linarith [sq_nonneg ‖(Submodule.span ℝ {twistedThree 0, twistedThree 1}).starProjection x‖]
  · linarith

/-- `fourSubspacesCounterexample` fails `SubspacesDoPhaseRetrieval`, witnessed by
`x = (1, 1, 1)` and `y = (-1, 1, 1)`. -/
theorem not_subspacesDoPhaseRetrieval_fourSubspacesCounterexample :
    ¬ SubspacesDoPhaseRetrieval fourSubspacesCounterexample := by
  rw [subspacesDoPhaseRetrieval_iff]; intro hpr
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
  let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-1, 1, 1]
  have hstar_eq : ∀ {K₁ K₂ : Submodule ℝ (EuclideanSpace ℝ (Fin 3))},
      K₁ = K₂ → ∀ z, ‖K₁.starProjection z‖ = ‖K₂.starProjection z‖ := by rintro _ _ rfl _; rfl
  have hproj3 : ∀ z : EuclideanSpace ℝ (Fin 3),
      ‖(Submodule.span ℝ {twistedThree 0, twistedThree 1}).starProjection z‖ ^ 2 =
        ⟪z, twistedThree 0⟫_ℝ ^ 2 + ⟪z, twistedThree 1⟫_ℝ ^ 2 := fun z ↦ by
    let p := ⟪z, twistedThree 0⟫_ℝ • twistedThree 0 + ⟪z, twistedThree 1⟫_ℝ • twistedThree 1
    have h01 := orthonormal_twistedThree.2 (by decide : (0 : Fin 3) ≠ 1)
    have h10 := orthonormal_twistedThree.2 (by decide : (1 : Fin 3) ≠ 0)
    have hp_orth : z - p ∈ (Submodule.span ℝ {twistedThree 0, twistedThree 1})ᗮ := by
      rw [Submodule.mem_orthogonal']; intro w hw
      induction hw using Submodule.span_induction with
      | mem u hu =>
        rcases hu with rfl | rfl <;>
        · simp only [p, inner_sub_left, inner_add_left, inner_smul_left, RCLike.conj_to_real,
            real_inner_self_eq_norm_sq, orthonormal_twistedThree.1, h01, h10]; ring
      | zero => simp
      | add _ _ _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
      | smul _ _ _ ha => rw [inner_smul_right, ha, mul_zero]
    rw [Submodule.eq_starProjection_of_mem_orthogonal (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))) hp_orth, norm_add_sq_real]
    simp [inner_smul_left, inner_smul_right, h01, norm_smul, orthonormal_twistedThree.1]
  have heq : ∀ i : Fin 4, ‖(fourSubspacesCounterexample i).starProjection x‖ =
      ‖(fourSubspacesCounterexample i).starProjection y‖ := fun i ↦ by
    fin_cases i
    · change ‖(fourSubspacesCounterexample 0).starProjection x‖ =
        ‖(fourSubspacesCounterexample 0).starProjection y‖
      have hw : fourSubspacesCounterexample 0 = Submodule.span ℝ {stdThree 0} := rfl
      rw [hstar_eq hw x, hstar_eq hw y, norm_starProjection_span_stdThree,
        norm_starProjection_span_stdThree]; simp [x, y]
    · change ‖(fourSubspacesCounterexample 1).starProjection x‖ =
        ‖(fourSubspacesCounterexample 1).starProjection y‖
      have hw : fourSubspacesCounterexample 1 = Submodule.span ℝ {stdThree 1} := rfl
      rw [hstar_eq hw x, hstar_eq hw y, norm_starProjection_span_stdThree,
        norm_starProjection_span_stdThree]; simp [x, y]
    · change ‖(fourSubspacesCounterexample 2).starProjection x‖ =
        ‖(fourSubspacesCounterexample 2).starProjection y‖
      have hw : fourSubspacesCounterexample 2 = Submodule.span ℝ {stdThree 2} := rfl
      rw [hstar_eq hw x, hstar_eq hw y, norm_starProjection_span_stdThree,
        norm_starProjection_span_stdThree]; simp [x, y]
    · change ‖(fourSubspacesCounterexample 3).starProjection x‖ =
        ‖(fourSubspacesCounterexample 3).starProjection y‖
      have hw : fourSubspacesCounterexample 3 =
          Submodule.span ℝ {twistedThree 0, twistedThree 1} := rfl
      rw [hstar_eq hw x, hstar_eq hw y]
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [hproj3, hproj3]; simp [x, y, twistedThree, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  rcases hpr x y heq with h | h
  · have h0 := congrArg (fun z ↦ z.ofLp 0) h; simp [x, y] at h0; norm_num at h0
  · have h1 := congrArg (fun z ↦ z.ofLp 1) h; simp [x, y] at h1; norm_num at h1

private lemma exists_witness_of_trace_zero_finThree
    (W : Fin 4 → Submodule ℝ (EuclideanSpace ℝ (Fin 3)))
    (lam : Fin 3 → ℝ) (v : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
    (hprod : ∏ k : Fin 3, lam k = 0) (hlam_ne : ∃ k : Fin 3, lam k ≠ 0)
    (htrace_eq : ∀ i : Fin 4, ∑ k : Fin 3, lam k * ‖(W i).starProjection (v k)‖ ^ 2 = 0) :
    ∃ x y : EuclideanSpace ℝ (Fin 3),
      (∀ i : Fin 4, ‖(W i).starProjection x‖ = ‖(W i).starProjection y‖) ∧ x ≠ y ∧ x ≠ -y := by
  obtain ⟨k0, hk0⟩ : ∃ k0 : Fin 3, lam k0 = 0 := by
    rw [Fin.prod_univ_three] at hprod
    exact (mul_eq_zero.mp hprod).elim (fun h ↦ (mul_eq_zero.mp h).elim (⟨0, ·⟩) (⟨1, ·⟩)) (⟨2, ·⟩)
  obtain ⟨a, ha⟩ := hlam_ne; have hne_ak : a ≠ k0 := fun h ↦ ha (h ▸ hk0)
  obtain ⟨b, hab, hbk⟩ : ∃ b : Fin 3, a ≠ b ∧ b ≠ k0 := by
    fin_cases k0 <;> fin_cases a <;>
      first | exact absurd rfl hne_ak | exact ⟨0, by decide, by decide⟩ |
        exact ⟨1, by decide, by decide⟩ | exact ⟨2, by decide, by decide⟩
  have hsum_ab : ∀ i : Fin 4, lam a * ‖(W i).starProjection (v a)‖ ^ 2 +
      lam b * ‖(W i).starProjection (v b)‖ ^ 2 = 0 := fun i ↦ by
    have hinj : Function.Injective ![a, b, k0] := fun p q hpq ↦ by
      fin_cases p <;> fin_cases q <;>
        first | rfl | exact absurd hpq hab | exact absurd hpq hab.symm |
          exact absurd hpq hne_ak | exact absurd hpq hne_ak.symm |
          exact absurd hpq hbk | exact absurd hpq hbk.symm
    have hperm : (∑ p : Fin 3, lam (![a, b, k0] p) *
        ‖(W i).starProjection (v (![a, b, k0] p))‖ ^ 2) = 0 := by
      simpa using ((Equiv.ofBijective ![a, b, k0]
        ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩)).sum_comp
          (fun k ↦ lam k * ‖(W i).starProjection (v k)‖ ^ 2)).trans (htrace_eq i)
    rw [Fin.sum_univ_three] at hperm; simpa [hk0] using hperm
  by_cases hp : 0 ≤ lam a * lam b
  · refine ⟨v a, 0, fun i ↦ ?_, v.orthonormal.ne_zero a,
      fun h ↦ v.orthonormal.ne_zero a (h.trans neg_zero)⟩
    have hi : lam a ^ 2 * ‖(W i).starProjection (v a)‖ ^ 2 +
        lam a * lam b * ‖(W i).starProjection (v b)‖ ^ 2 = 0 := by
      linear_combination lam a * hsum_ab i
    have h2 : 0 ≤ lam a * lam b * ‖(W i).starProjection (v b)‖ ^ 2 := mul_nonneg hp (sq_nonneg _)
    have h3 : lam a ^ 2 * ‖(W i).starProjection (v a)‖ ^ 2 = 0 := by
      linarith [show 0 ≤ lam a ^ 2 * ‖(W i).starProjection (v a)‖ ^ 2 by positivity]
    simp [sq_eq_zero_iff.mp ((mul_eq_zero.mp h3).resolve_left (pow_ne_zero 2 ha))]
  · push Not at hp
    refine ⟨Real.sqrt |lam a| • v a, Real.sqrt |lam b| • v b, fun i ↦ ?_, fun heq ↦ ?_,
      fun heq ↦ ?_⟩
    · apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      simp only [map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        Real.sq_sqrt (abs_nonneg _)]
      have hi := hsum_ab i
      rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
      · rw [abs_of_neg ha_neg, abs_of_pos (by nlinarith : 0 < lam b)]; linarith
      · rw [abs_of_pos ha_pos, abs_of_neg (by nlinarith : lam b < 0)]; linarith
    · have hin := congrArg (fun z ↦ ⟪z, v a⟫_ℝ) heq
      simp only [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
        v.orthonormal.1 a, v.orthonormal.2 hab.symm, one_pow, mul_one, mul_zero] at hin
      linarith [Real.sqrt_pos.mpr (abs_pos.mpr ha)]
    · have hin := congrArg (fun z ↦ ⟪z, v a⟫_ℝ) heq
      simp only [inner_smul_left, inner_neg_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, v.orthonormal.1 a, v.orthonormal.2 hab.symm,
        one_pow, mul_one, mul_zero, neg_zero] at hin
      linarith [Real.sqrt_pos.mpr (abs_pos.mpr ha)]

/-- No 4-subspace family in `EuclideanSpace ℝ (Fin 3)` does phase retrieval. -/
theorem not_subspacesDoPhaseRetrieval_finFour_euclideanThree
    (W : Fin 4 → Submodule ℝ (EuclideanSpace ℝ (Fin 3))) : ¬ SubspacesDoPhaseRetrieval W := by
  classical
  let E := EuclideanSpace ℝ (Fin 3); let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let SymOps : Submodule ℝ (E →ₗ[ℝ] E) :=
    { carrier := {T | T.IsSymmetric}, zero_mem' := fun _ _ ↦ by simp
      add_mem' := fun {a b} ha hb x y ↦ by simp [inner_add_left, inner_add_right, ha x y, hb x y]
      smul_mem' := fun c T hT x y ↦ by simp [inner_smul_left, inner_smul_right, hT x y] }
  let mkSym (a b : Fin 3) : SymOps :=
    ⟨{ toFun := fun x ↦ ⟪x, e a⟫_ℝ • e b + ⟪x, e b⟫_ℝ • e a
       map_add' := fun x y ↦ by simp only [inner_add_left, add_smul]; abel
       map_smul' := fun c x ↦ by
         simp only [inner_smul_left, RCLike.conj_to_real, RingHom.id_apply, smul_add, smul_smul,
           mul_comm c] }, fun x y ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, inner_add_left, inner_add_right,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      rw [real_inner_comm (e b) y, real_inner_comm (e a) y,
        real_inner_comm (e a) x, real_inner_comm (e b) x]; ring⟩
  let basis6 : Fin 6 → SymOps :=
    ![mkSym 0 0, mkSym 1 1, mkSym 2 2, mkSym 0 1, mkSym 0 2, mkSym 1 2]
  have hli6 : LinearIndependent ℝ basis6 := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have he_orth : ∀ i j : Fin 3, ⟪e i, e j⟫_ℝ = if i = j then 1 else 0 :=
      orthonormal_iff_ite.mp e.orthonormal
    have hev : ∀ i j : Fin 3, ∑ k : Fin 6, c k * ⟪(basis6 k).1 (e i), e j⟫_ℝ = 0 := fun i j ↦ by
      simpa [Submodule.coe_sum, Submodule.coe_smul, sum_inner, inner_smul_left] using
        congrArg (fun T : E →ₗ[ℝ] E ↦ ⟪T (e i), e j⟫_ℝ) (congrArg Subtype.val hc)
    have h00 := hev 0 0; have h11 := hev 1 1; have h22 := hev 2 2
    have h01 := hev 0 1; have h02 := hev 0 2; have h12 := hev 1 2
    simp [Fin.sum_univ_six, basis6, mkSym, inner_add_left, he_orth] at h00 h11 h22 h01 h02 h12
    intro k; fin_cases k <;> assumption
  have hdim_sym : 6 ≤ Module.finrank ℝ SymOps := by
    simpa [Fintype.card_fin] using hli6.fintype_card_le_finrank
  let L : SymOps →ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun T i ↦ ∑ k : Fin 3, ⟪(W i).starProjection (e k), T.1 (e k)⟫_ℝ
      map_add' := fun _ _ ↦ by ext i; simp [inner_add_right, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by ext i; simp [inner_smul_right, Finset.mul_sum] }
  have hker_dim : 2 ≤ Module.finrank ℝ (LinearMap.ker L) := by
    have hrr := LinearMap.finrank_range_add_finrank_ker L
    have hle : Module.finrank ℝ (LinearMap.range L) ≤ 4 := by
      simpa using Submodule.finrank_le (LinearMap.range L)
    omega
  let bker := Module.finBasis ℝ (LinearMap.ker L)
  let i0 : Fin (Module.finrank ℝ (LinearMap.ker L)) := ⟨0, by omega⟩
  let i1 : Fin (Module.finrank ℝ (LinearMap.ker L)) := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := Fin.ne_of_val_ne (by simp [i0, i1])
  let M1 : E →ₗ[ℝ] E := (bker i0).1.1; let M2 : E →ₗ[ℝ] E := (bker i1).1.1
  have hM1_ker : ∀ i : Fin 4, ∑ k : Fin 3, ⟪(W i).starProjection (e k), M1 (e k)⟫_ℝ = 0 :=
    fun i ↦ congrFun (LinearMap.mem_ker.mp (bker i0).2) i
  have hM2_ker : ∀ i : Fin 4, ∑ k : Fin 3, ⟪(W i).starProjection (e k), M2 (e k)⟫_ℝ = 0 :=
    fun i ↦ congrFun (LinearMap.mem_ker.mp (bker i1).2) i
  have hex_det0 : ∃ M : E →ₗ[ℝ] E, M ≠ 0 ∧ M.IsSymmetric ∧ LinearMap.det M = 0 ∧
      (∀ i : Fin 4, ∑ k : Fin 3, ⟪(W i).starProjection (e k), M (e k)⟫_ℝ = 0) := by
    by_cases hdet2 : LinearMap.det M2 = 0
    · exact ⟨M2, fun h0 ↦ bker.ne_zero i1 (Subtype.ext (Subtype.ext h0)),
        (bker i1).1.2, hdet2, hM2_ker⟩
    · let f : ℝ → ℝ := fun t ↦ LinearMap.det (M1 + t • M2)
      let g : ℝ → ℝ := fun t ↦ LinearMap.det (t • M1 + M2)
      let B : Module.Basis (Fin 3) ℝ E := e.toBasis
      have hcont : Continuous f := by
        have h : f = fun t ↦ (LinearMap.toMatrix B B M1 + t • LinearMap.toMatrix B B M2).det :=
          funext fun t ↦ by
            change LinearMap.det (M1 + t • M2) = _
            rw [← LinearMap.det_toMatrix B, map_add, map_smul]
        exact h ▸ Continuous.matrix_det (by fun_prop)
      have hg_cont : Continuous g := by
        have h : g = fun s ↦ (s • LinearMap.toMatrix B B M1 + LinearMap.toMatrix B B M2).det :=
          funext fun s ↦ by
            change LinearMap.det (s • M1 + M2) = _
            rw [← LinearMap.det_toMatrix B, map_add, map_smul]
        exact h ▸ Continuous.matrix_det (by fun_prop)
      have hfg : ∀ t : ℝ, t ≠ 0 → f t = t ^ 3 * g t⁻¹ := fun t ht ↦ by
        have heq : M1 + t • M2 = t • (t⁻¹ • M1 + M2) := by
          ext v; simp [smul_smul, mul_inv_cancel₀ ht]
        change LinearMap.det (M1 + t • M2) = _
        rw [heq, LinearMap.det_smul, finrank_euclideanSpace_fin]
      have htend0 : Filter.Tendsto (fun s : ℝ ↦ g s * g (-s)) (nhds 0)
          (nhds (LinearMap.det M2 * LinearMap.det M2)) := by
        simpa [g] using (hg_cont.tendsto 0).mul ((hg_cont.comp continuous_neg).tendsto 0)
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
        (htend0 (Ioi_mem_nhds (mul_self_pos.mpr hdet2)))
      let R : ℝ := 2 / δ; have hR_pos : 0 < R := by positivity
      have hprod : f R * f (-R) ≤ 0 := by
        have hg_pos : 0 < g R⁻¹ * g (-R⁻¹) := hball (by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr hR_pos)]
          have : R⁻¹ = δ / 2 := by simp [R]
          linarith)
        rw [hfg R hR_pos.ne', hfg (-R) (neg_ne_zero.mpr hR_pos.ne'), inv_neg,
          show R ^ 3 * g R⁻¹ * ((-R) ^ 3 * g (-R⁻¹)) = -(R ^ 6) * (g R⁻¹ * g (-R⁻¹)) by ring]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hg_pos.le
      obtain ⟨t0, _, ht0⟩ : ∃ t0 ∈ Set.Icc (-R) R, f t0 = 0 := by
        rcases mul_nonpos_iff.mp hprod with ⟨hR_ge, hmR_le⟩ | ⟨hR_le, hmR_ge⟩
        · exact intermediate_value_Icc (by linarith) hcont.continuousOn ⟨hmR_le, hR_ge⟩
        · exact intermediate_value_Icc' (by linarith) hcont.continuousOn ⟨hR_le, hmR_ge⟩
      refine ⟨M1 + t0 • M2, fun h0 ↦ ?_, ((bker i0).1 + t0 • (bker i1).1).2, ht0, fun i ↦ ?_⟩
      · have h1 := congrArg (fun z ↦ bker.repr z i0)
          (Subtype.ext (Subtype.ext h0) : bker i0 + t0 • bker i1 = 0)
        rw [bker.repr.map_add, bker.repr.map_smul, bker.repr.map_zero, bker.repr_self,
          bker.repr_self] at h1; simp [hi01.symm] at h1
      · simp only [LinearMap.add_apply, LinearMap.smul_apply, inner_add_right, inner_smul_right,
          Finset.sum_add_distrib, ← Finset.mul_sum, hM1_ker i, hM2_ker i, mul_zero, add_zero]
  obtain ⟨M, hM0, hMsym, hMdet, hMker⟩ := hex_det0
  have hdim3 : Module.finrank ℝ E = 3 := finrank_euclideanSpace_fin
  let lam := hMsym.eigenvalues hdim3; let v := hMsym.eigenvectorBasis hdim3
  have hprod : ∏ k : Fin 3, lam k = 0 := by
    simpa [hMdet] using (hMsym.det_eq_prod_eigenvalues hdim3).symm
  have htrace_eq : ∀ i : Fin 4, ∑ k : Fin 3, lam k * ‖(W i).starProjection (v k)‖ ^ 2 = 0 :=
    fun i ↦ by
      have h1 : ∀ k : Fin 3, ⟪(W i).starProjection (e k), M (e k)⟫_ℝ =
          ∑ m : Fin 3, lam m * ⟪v m, e k⟫_ℝ * ⟪e k, (W i).starProjection (v m)⟫_ℝ := fun k ↦ by
        conv_lhs => rhs; rw [← v.sum_repr' (e k)]
        simp only [map_sum, map_smul, inner_sum, inner_smul_right]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have heig : M (v m) = lam m • v m := by simp [lam, v]
        rw [heig, inner_smul_right, (W i).inner_starProjection_left_eq_right]; ring
      have htot : ∑ k : Fin 3, ⟪(W i).starProjection (e k), M (e k)⟫_ℝ =
          ∑ m : Fin 3, lam m * ‖(W i).starProjection (v m)‖ ^ 2 := by
        simp_rw [h1]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp_rw [mul_assoc, ← Finset.mul_sum,
          e.sum_inner_mul_inner (v m) ((W i).starProjection (v m)),
          ← inner_starProjection_eq_inner_of_mem (W i) (v m) ((W i).starProjection_apply_mem _),
          real_inner_self_eq_norm_sq]
      exact htot ▸ hMker i
  have hlam_ne : ∃ k : Fin 3, lam k ≠ 0 := by
    by_contra hall; push Not at hall; apply hM0; refine LinearMap.ext fun z ↦ ?_
    rw [← v.sum_repr' z, map_sum, LinearMap.zero_apply]; refine Finset.sum_eq_zero fun m _ ↦ ?_
    have heig : M (v m) = lam m • v m := by simp [lam, v]
    rw [map_smul, heig, hall m, zero_smul, smul_zero]
  rw [subspacesDoPhaseRetrieval_iff]; intro hpr
  obtain ⟨x, y, heq, hxy, hxny⟩ :=
    exists_witness_of_trace_zero_finThree W lam v hprod hlam_ne htrace_eq
  rcases hpr x y heq with h | h <;> exact absurd h (by assumption)

end FourSubspacesCounterexample

/-! ### Lifting local norm-retrievable frames to global frames -/

section LiftingLocalFrames

private lemma norm_orthogonalProjectionOnto_eq_of_smul_doesNormRetrieval
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {W : ι → Submodule ℝ H} [∀ i, (W i).HasOrthogonalProjection]
    {v : ι → ℝ} (hv : ∀ i, v i ≠ 0) {κ : ι → Type*} {f : ∀ i, κ i → W i}
    (hf : ∀ i, DoesNormRetrieval (f i)) {x y : H}
    (hxy : ∀ p : Σ i, κ i, |⟪x, v p.1 • (f p.1 p.2 : H)⟫_ℝ| = |⟪y, v p.1 • (f p.1 p.2 : H)⟫_ℝ|)
    (i : ι) : ‖(W i).starProjection x‖ = ‖(W i).starProjection y‖ := by
  have hsub : ‖(W i).orthogonalProjectionOnto x‖ = ‖(W i).orthogonalProjectionOnto y‖ := by
    refine (doesNormRetrieval_iff.mp (hf i)) _ _ fun j ↦ ?_
    have hij := hxy ⟨i, j⟩; simp only [inner_smul_right, abs_mul] at hij
    rw [inner_orthogonalProjectionOnto_eq (W i) x, inner_orthogonalProjectionOnto_eq (W i) y]
    exact mul_left_cancel₀ (abs_ne_zero.mpr (hv i)) hij
  rw [← (W i).coe_orthogonalProjectionOnto_apply x, ← (W i).coe_orthogonalProjectionOnto_apply y,
    Submodule.norm_coe, Submodule.norm_coe]; exact hsub

/-- If `{W_i}` does phase retrieval, `v i ≠ 0` for all `i`, and each `{f i j}_j` does norm
retrieval in `W_i`, then `{v_i • f_{i,j}}_{i, j}` does phase retrieval in `H`. -/
theorem SubspacesDoPhaseRetrieval.doesPhaseRetrieval_sigma
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {W : ι → Submodule ℝ H} [∀ i, (W i).HasOrthogonalProjection]
    (hW : SubspacesDoPhaseRetrieval W) {v : ι → ℝ} (hv : ∀ i, v i ≠ 0)
    {κ : ι → Type*} {f : ∀ i, κ i → W i} (hf : ∀ i, DoesNormRetrieval (f i)) :
    DoesPhaseRetrieval (fun p : Σ i, κ i ↦ v p.1 • (f p.1 p.2 : H)) :=
  doesPhaseRetrieval_iff.mpr fun _ _ hxy ↦ (subspacesDoPhaseRetrieval_iff.mp hW) _ _
    (norm_orthogonalProjectionOnto_eq_of_smul_doesNormRetrieval hv hf hxy)

/-- If `{W_i}` does norm retrieval, `v i ≠ 0` for all `i`, and each `{f i j}_j` does norm
retrieval in `W_i`, then `{v_i • f_{i,j}}_{i, j}` does norm retrieval in `H`. -/
theorem SubspacesDoNormRetrieval.doesNormRetrieval_sigma
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {W : ι → Submodule ℝ H} [∀ i, (W i).HasOrthogonalProjection]
    (hW : SubspacesDoNormRetrieval W) {v : ι → ℝ} (hv : ∀ i, v i ≠ 0)
    {κ : ι → Type*} {f : ∀ i, κ i → W i} (hf : ∀ i, DoesNormRetrieval (f i)) :
    DoesNormRetrieval (fun p : Σ i, κ i ↦ v p.1 • (f p.1 p.2 : H)) :=
  doesNormRetrieval_iff.mpr fun _ _ hxy ↦ (subspacesDoNormRetrieval_iff.mp hW) _ _
    (norm_orthogonalProjectionOnto_eq_of_smul_doesNormRetrieval hv hf hxy)

private lemma isHilbertFrame_mono {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : κ → E} {A B A' B' : ℝ} (hg : InnerProductSpace.IsHilbertFrame ℝ g A B)
    (hA' : 0 < A') (hAA' : A' ≤ A) (hBB' : B ≤ B') :
    InnerProductSpace.IsHilbertFrame ℝ g A' B' := by
  obtain ⟨_, hAB, hxg⟩ := InnerProductSpace.isHilbertFrame_iff.mp hg
  refine InnerProductSpace.isHilbertFrame_iff.mpr ⟨hA', hAA'.trans (hAB.trans hBB'), fun x ↦ ?_⟩
  obtain ⟨hsum, hlow, hhigh⟩ := hxg x
  exact ⟨hsum, (mul_le_mul_of_nonneg_right hAA' (sq_nonneg _)).trans hlow,
    hhigh.trans (mul_le_mul_of_nonneg_right hBB' (sq_nonneg _))⟩

/-- If `(W, v)` is an `(A, B)`-fusion frame and each `f i` is an `(A', B')`-frame for `W i` with
uniform bounds `0 < A' ≤ B'`, then `{v_i • f_{i,j}}_{i, j}` is an `(A * A', B * B')`-frame. -/
theorem IsFusionFrame.isHilbertFrame_sigma_of_uniform_bounds
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {W : ι → Submodule ℝ H} [∀ i, (W i).HasOrthogonalProjection]
    {v : ι → ℝ} {A B A' B' : ℝ} (hW : IsFusionFrame W v A B)
    (hA' : 0 < A') (hA'B' : A' ≤ B') {κ : ι → Type*} {f : ∀ i, κ i → W i}
    (hf : ∀ i, InnerProductSpace.IsHilbertFrame ℝ (f i) A' B') :
    InnerProductSpace.IsHilbertFrame ℝ
      (fun p : Σ i, κ i ↦ v p.1 • (f p.1 p.2 : H)) (A * A') (B * B') := by
  obtain ⟨hA, hAB, _, hxf⟩ := isFusionFrame_iff.mp hW
  refine InnerProductSpace.isHilbertFrame_iff.mpr
    ⟨mul_pos hA hA', mul_le_mul hAB hA'B' hA'.le (hA.le.trans hAB), fun x ↦ ?_⟩
  obtain ⟨hsumW, hlowW, hhighW⟩ := hxf x
  let g : (Σ i, κ i) → ℝ := fun p ↦ ‖⟪v p.1 • (f p.1 p.2 : H), x⟫_ℝ‖ ^ 2
  have hterm : ∀ i (j : κ i),
      g ⟨i, j⟩ = v i ^ 2 * ‖⟪f i j, (W i).orthogonalProjectionOnto x⟫_ℝ‖ ^ 2 := fun i j ↦ by
    have hin : ⟪(f i j : H), x⟫_ℝ = ⟪f i j, (W i).orthogonalProjectionOnto x⟫_ℝ := by
      rw [real_inner_comm, ← inner_orthogonalProjectionOnto_eq (W i) x (f i j), real_inner_comm]
    simp only [g, inner_smul_left, RCLike.conj_to_real, Real.norm_eq_abs, mul_pow, sq_abs, hin]
  have hfiber_sum : ∀ i, Summable (fun j : κ i ↦ g ⟨i, j⟩) := fun i ↦ by
    obtain ⟨hsum_i, _, _⟩ :=
      (InnerProductSpace.isHilbertFrame_iff.mp (hf i)).2.2 ((W i).orthogonalProjectionOnto x)
    simpa only [hterm] using hsum_i.mul_left (v i ^ 2)
  have hfiber_bounds : ∀ i,
      A' * (v i ^ 2 * ‖(W i).starProjection x‖ ^ 2) ≤ (∑' j : κ i, g ⟨i, j⟩) ∧
      (∑' j : κ i, g ⟨i, j⟩) ≤ B' * (v i ^ 2 * ‖(W i).starProjection x‖ ^ 2) := fun i ↦ by
    obtain ⟨_, hlow_i, hhigh_i⟩ :=
      (InnerProductSpace.isHilbertFrame_iff.mp (hf i)).2.2 ((W i).orthogonalProjectionOnto x)
    have hnorm : ‖(W i).orthogonalProjectionOnto x‖ = ‖(W i).starProjection x‖ := by
      rw [← Submodule.norm_coe, (W i).coe_orthogonalProjectionOnto_apply x]
    have htsum_i : (∑' j : κ i, g ⟨i, j⟩) =
        v i ^ 2 * ∑' j : κ i, ‖⟪f i j, (W i).orthogonalProjectionOnto x⟫_ℝ‖ ^ 2 := by
      simp_rw [hterm]; exact tsum_mul_left
    rw [htsum_i, ← hnorm]
    exact ⟨(mul_le_mul_of_nonneg_left hlow_i (sq_nonneg _)).trans_eq' (by ring),
      (mul_le_mul_of_nonneg_left hhigh_i (sq_nonneg _)).trans_eq (by ring)⟩
  have houter_sum : Summable (fun i ↦ ∑' j : κ i, g ⟨i, j⟩) :=
    Summable.of_nonneg_of_le (fun i ↦ tsum_nonneg fun _ ↦ sq_nonneg _)
      (fun i ↦ (hfiber_bounds i).2) (hsumW.mul_left B')
  have hsum_all : Summable g :=
    (summable_sigma_of_nonneg (fun _ ↦ sq_nonneg _)).mpr ⟨hfiber_sum, houter_sum⟩
  refine ⟨hsum_all, ?_, ?_⟩
  · rw [hsum_all.tsum_sigma' hfiber_sum]
    have h1 : A * A' * ‖x‖ ^ 2 ≤ A' * ∑' i, v i ^ 2 * ‖(W i).starProjection x‖ ^ 2 := by
      rw [mul_comm A A', mul_assoc]; exact mul_le_mul_of_nonneg_left hlowW hA'.le
    exact h1.trans (tsum_mul_left.symm.trans_le
      ((hsumW.mul_left A').tsum_le_tsum (fun i ↦ (hfiber_bounds i).1) houter_sum))
  · rw [hsum_all.tsum_sigma' hfiber_sum]
    have h2 : B' * ∑' i, v i ^ 2 * ‖(W i).starProjection x‖ ^ 2 ≤ B * B' * ‖x‖ ^ 2 := by
      rw [mul_comm B B', mul_assoc]
      exact mul_le_mul_of_nonneg_left hhighW (hA'.trans_le hA'B').le
    exact ((houter_sum.tsum_le_tsum (fun i ↦ (hfiber_bounds i).2)
      (hsumW.mul_left B')).trans_eq tsum_mul_left).trans h2

/-- When `ι` is finite, local Hilbert frames with possibly varying bounds `(A' i, B' i)` lift
directly to a global Hilbert frame without a uniform-bounds hypothesis. -/
theorem IsFusionFrame.isHilbertFrame_sigma_of_fintype
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Finite ι]
    {W : ι → Submodule ℝ H} [∀ i, (W i).HasOrthogonalProjection]
    {v : ι → ℝ} {A B : ℝ} (hW : IsFusionFrame W v A B)
    {κ : ι → Type*} {f : ∀ i, κ i → W i} {A' B' : ι → ℝ}
    (hf : ∀ i, InnerProductSpace.IsHilbertFrame ℝ (f i) (A' i) (B' i)) :
    ∃ A₀ B₀ : ℝ, InnerProductSpace.IsHilbertFrame ℝ
      (fun p : Σ i, κ i ↦ v p.1 • (f p.1 p.2 : H)) A₀ B₀ := by
  by_cases hι : Nonempty ι
  · cases nonempty_fintype ι
    let A_min := Finset.univ.inf' Finset.univ_nonempty A'
    let B_max := Finset.univ.sup' Finset.univ_nonempty B'
    have hA_min : 0 < A_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦
      (InnerProductSpace.isHilbertFrame_iff.mp (hf i)).1
    let i₀ : ι := Classical.arbitrary ι
    have hAB : A_min ≤ B_max := (Finset.inf'_le A' (Finset.mem_univ i₀)).trans
      ((InnerProductSpace.isHilbertFrame_iff.mp (hf i₀)).2.1.trans
        (Finset.le_sup' B' (Finset.mem_univ i₀)))
    exact ⟨A * A_min, B * B_max, hW.isHilbertFrame_sigma_of_uniform_bounds hA_min hAB fun i ↦
      isHilbertFrame_mono (hf i) hA_min (Finset.inf'_le A' (Finset.mem_univ i))
        (Finset.le_sup' B' (Finset.mem_univ i))⟩
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    obtain ⟨hA, hAB, _, hxf⟩ := isFusionFrame_iff.mp hW
    refine ⟨A, B, InnerProductSpace.isHilbertFrame_iff.mpr ⟨hA, hAB, fun x ↦ ?_⟩⟩
    have hx_le : A * ‖x‖ ^ 2 ≤ 0 := by simpa [tsum_empty] using (hxf x).2.1
    have hx0 : ‖x‖ ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
    exact ⟨hasSum_empty.summable, by simp [tsum_empty, hx0], by simp [tsum_empty, hx0]⟩

/-- In `ℓ²(ℕ, ℝ)`, uniform local frame bounds are strictly required when `ι = ℕ` is infinite:
there exist a phase-retrievable fusion frame `(W, v)` and norm-retrievable frames `f i` for each
`W i` such that `{v_i • f_{i,j}}` is not even a Bessel family. -/
theorem exists_infinite_fusionFrame_local_frames_not_bessel :
    ∃ (W : ℕ → Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
      (_ : ∀ i, (W i).HasOrthogonalProjection)
      (v : ℕ → ℝ) (κ : ℕ → Type) (f : ∀ i, κ i → W i) (A' B' : ℕ → ℝ),
      IsFusionFrame W v 1 3 ∧ SubspacesDoPhaseRetrieval W ∧
        (∀ i, InnerProductSpace.IsHilbertFrame ℝ (f i) (A' i) (B' i) ∧
          DoesNormRetrieval (f i)) ∧
        ∀ B : ℝ, ¬ InnerProductSpace.IsBesselFamily ℝ
          (fun p : Σ i, κ i ↦ v p.1 • (f p.1 p.2 : lp (fun _ : ℕ ↦ ℝ) 2)) B := by
  let H := lp (fun _ : ℕ ↦ ℝ) 2; let e : ℕ → H := fun k ↦ lp.single 2 k (1 : ℝ)
  let pairOf : ℕ → ℕ × ℕ := fun n ↦ ((Nat.unpair n).1, (Nat.unpair n).1 + (Nat.unpair n).2 + 1)
  let W : ℕ → Submodule ℝ H := fun i ↦ match i with
    | 0 => ⊤ | n + 1 => Submodule.span ℝ {e (pairOf n).1 + e (pairOf n).2}
  have hproj : ∀ i, (W i).HasOrthogonalProjection := fun i ↦ by
    cases i with
    | zero => infer_instance
    | succ n =>
      have := FiniteDimensional.span_of_finite ℝ
        (Set.finite_singleton (e (pairOf n).1 + e (pairOf n).2))
      infer_instance
  let v : ℕ → ℝ := fun i ↦ match i with | 0 => 1 | n + 1 => (1 / 2 : ℝ) ^ (n + 1)
  have hv_pos : ∀ i, 0 < v i := fun i ↦ by cases i <;> positivity
  have he_norm : ∀ k : ℕ, ‖e k‖ = 1 := fun k ↦ by
    rw [lp.norm_single (E := fun _ : ℕ ↦ ℝ) (by norm_num) k (1 : ℝ)]; norm_num
  have he_inner : ∀ k m : ℕ, ⟪e k, e m⟫_ℝ = if k = m then 1 else 0 := fun k m ↦ by
    dsimp only [e]; rw [lp.inner_single_right, lp.single_apply]
    split_ifs with h <;> simp [h, eq_comm]
  have hff : IsFusionFrame W v 1 3 := by
    refine isFusionFrame_iff.mpr ⟨one_pos, by norm_num, hv_pos, fun x ↦ ?_⟩
    have hgeom : Summable (fun n : ℕ ↦ (1 / 4 : ℝ) ^ (n + 1) * ‖x‖ ^ 2) :=
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).comp_injective
        Nat.succ_injective).mul_right (‖x‖ ^ 2)
    have htail_le : ∀ n : ℕ,
        v (n + 1) ^ 2 * ‖(W (n + 1)).starProjection x‖ ^ 2 ≤ (1 / 4 : ℝ) ^ (n + 1) * ‖x‖ ^ 2 :=
      fun n ↦ by
        have hle : ‖(W (n + 1)).starProjection x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
          linarith [Submodule.norm_sq_eq_add_norm_sq_starProjection x (W (n + 1)),
            sq_nonneg ‖(W (n + 1))ᗮ.starProjection x‖]
        have hv2 : v (n + 1) ^ 2 = (1 / 4 : ℝ) ^ (n + 1) := by
          simp only [v]; rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [hv2]; exact mul_le_mul_of_nonneg_left hle (by positivity)
    have htail_sum : Summable (fun n : ℕ ↦ v (n + 1) ^ 2 * ‖(W (n + 1)).starProjection x‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) htail_le hgeom
    have hsum_W : Summable (fun i : ℕ ↦ v i ^ 2 * ‖(W i).starProjection x‖ ^ 2) :=
      (summable_nat_add_iff 1).mp htail_sum
    have hsplit : (∑' i : ℕ, v i ^ 2 * ‖(W i).starProjection x‖ ^ 2) =
        ‖x‖ ^ 2 + ∑' n : ℕ, v (n + 1) ^ 2 * ‖(W (n + 1)).starProjection x‖ ^ 2 := by
      have hs := hsum_W.sum_add_tsum_nat_add 1
      simp only [Finset.sum_range_one, v, one_pow, one_mul, show W 0 = ⊤ from rfl,
        Submodule.starProjection_top, ContinuousLinearMap.id_apply] at hs; exact hs.symm
    have htail_nn : 0 ≤ ∑' n : ℕ, v (n + 1) ^ 2 * ‖(W (n + 1)).starProjection x‖ ^ 2 :=
      tsum_nonneg fun _ ↦ by positivity
    refine ⟨hsum_W, by rw [hsplit, one_mul]; linarith, ?_⟩
    have h1 := htail_sum.tsum_le_tsum htail_le hgeom
    have h2 : ∑' n : ℕ, (1 / 4 : ℝ) ^ (n + 1) * ‖x‖ ^ 2 = 1 / 3 * ‖x‖ ^ 2 := by
      rw [tsum_mul_right, show (fun n : ℕ ↦ (1 / 4 : ℝ) ^ (n + 1)) =
        fun n ↦ (1 / 4 : ℝ) * (1 / 4) ^ n from funext fun n ↦ by ring,
        tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
    rw [hsplit]; linarith [sq_nonneg ‖x‖]
  have hpr_W : SubspacesDoPhaseRetrieval W := by
    rw [subspacesDoPhaseRetrieval_iff]; intro x y hxy
    have hstar_eq : ∀ {K₁ K₂ : Submodule ℝ H} [K₁.HasOrthogonalProjection]
        [K₂.HasOrthogonalProjection], K₁ = K₂ → ∀ z : H,
          ‖K₁.starProjection z‖ = ‖K₂.starProjection z‖ := by rintro _ _ _ _ rfl _; rfl
    refine (doesPhaseRetrieval_iff.mp doesPhaseRetrieval_pairSumFamily) x y fun p ↦ ?_
    let n : ℕ := Nat.pair p.1.1 (p.1.2 - p.1.1 - 1)
    have hpair_n : pairOf n = (p.1.1, p.1.2) := by
      have hp_lt : p.1.1 < p.1.2 := p.2
      simp only [pairOf, n, Nat.unpair_pair]; ext <;> dsimp; omega
    have hproj_span : ∀ u z : H, u ≠ 0 →
        ‖(Submodule.span ℝ {u}).starProjection z‖ = |⟪z, u⟫_ℝ| / ‖u‖ := fun u z hu ↦ by
      have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
      have hp_orth : z - (⟪z, u⟫_ℝ / ‖u‖ ^ 2) • u ∈ (Submodule.span ℝ {u})ᗮ := by
        rw [Submodule.mem_orthogonal']; rintro w hw
        rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
        rw [inner_smul_right, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
          real_inner_self_eq_norm_sq,
          show ⟪z, u⟫_ℝ - ⟪z, u⟫_ℝ / ‖u‖ ^ 2 * ‖u‖ ^ 2 = 0 by field_simp [hu2]; ring, mul_zero]
      rw [Submodule.eq_starProjection_of_mem_orthogonal
        (Submodule.smul_mem _ _ (Submodule.subset_span rfl)) hp_orth, norm_smul, Real.norm_eq_abs,
        abs_div, abs_pow, sq_abs]; field_simp [(norm_pos_iff.mpr hu).ne']
    have hvec_ne : pairSumFamily p ≠ 0 := fun h0 ↦ by
      simpa [pairSumFamily_def, lp.single_apply, p.2.ne] using congrArg (fun z : H ↦ z p.1.1) h0
    have hW_eq : W (n + 1) = Submodule.span ℝ {pairSumFamily p} := by
      simp [W, hpair_n, pairSumFamily_def, e]
    have hnorm_eq := (hstar_eq hW_eq x).symm.trans ((hxy (n + 1)).trans (hstar_eq hW_eq y))
    rw [hproj_span _ x hvec_ne, hproj_span _ y hvec_ne] at hnorm_eq
    field_simp [norm_ne_zero_iff.mpr hvec_ne] at hnorm_eq; exact hnorm_eq
  let κ : ℕ → Type := fun i ↦ match i with | 0 => ℕ | _ + 1 => Unit
  let u_unit : ℕ → H := fun n ↦
    ‖e (pairOf n).1 + e (pairOf n).2‖⁻¹ • (e (pairOf n).1 + e (pairOf n).2)
  have hpair_ne : ∀ n : ℕ, (pairOf n).1 ≠ (pairOf n).2 := fun n ↦ by simp only [pairOf]; omega
  have hu_ne : ∀ n : ℕ, e (pairOf n).1 + e (pairOf n).2 ≠ 0 := fun n h0 ↦ by
    have h0c := congrArg (fun z : H ↦ z (pairOf n).1) h0
    simp [e, lp.single_apply, hpair_ne n] at h0c
  have hu_mem : ∀ n : ℕ, u_unit n ∈ W (n + 1) := fun n ↦
    Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hu_norm : ∀ n : ℕ, ‖u_unit n‖ = 1 := fun n ↦ norm_smul_inv_norm (hu_ne n)
  let f : ∀ i, κ i → W i := fun i ↦ match i with
    | 0 => fun k ↦ ⟨e k, trivial⟩
    | n + 1 => fun _ ↦ ⟨(4 : ℝ) ^ (n + 1) • u_unit n, (W (n + 1)).smul_mem _ (hu_mem n)⟩
  let A' : ℕ → ℝ := fun i ↦ match i with | 0 => 1 | n + 1 => (16 : ℝ) ^ (n + 1)
  have hlocal : ∀ i, InnerProductSpace.IsHilbertFrame ℝ (f i) (A' i) (A' i) ∧
      DoesNormRetrieval (f i) := fun i ↦ by
    match i with
    | 0 =>
      have hparseval : ∀ w : W 0, Summable (fun k : ℕ ↦ ‖⟪f 0 k, w⟫_ℝ‖ ^ 2) ∧
          ∑' k : ℕ, ‖⟪f 0 k, w⟫_ℝ‖ ^ 2 = ‖w‖ ^ 2 := fun w ↦ by
        have h2pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
        have hsum : Summable (fun k : ℕ ↦ ((w : H) k) ^ 2) := by
          simpa [Real.rpow_two, Real.norm_eq_abs, sq_abs] using (lp.memℓp (w : H)).summable h2pos
        have hnorm : ‖w‖ ^ 2 = ∑' k : ℕ, ((w : H) k) ^ 2 := by
          rw [← Submodule.norm_coe]
          simpa [Real.rpow_two, Real.norm_eq_abs, sq_abs] using lp.norm_rpow_eq_tsum h2pos (w : H)
        have hcoord : ∀ k : ℕ, ‖⟪f 0 k, w⟫_ℝ‖ ^ 2 = ((w : H) k) ^ 2 := fun k ↦ by
          change ‖⟪lp.single 2 k (1 : ℝ), (w : H)⟫_ℝ‖ ^ 2 = _; rw [lp.inner_single_left]; simp
        simp_rw [hcoord]; exact ⟨hsum, hnorm.symm⟩
      refine ⟨InnerProductSpace.isHilbertFrame_iff.mpr ⟨one_pos, le_rfl, fun w ↦ ?_⟩, ?_⟩
      · obtain ⟨hsum, hts⟩ := hparseval w; exact ⟨hsum, by linarith, by linarith⟩
      · rw [doesNormRetrieval_iff]; intro w1 w2 hw12
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [← (hparseval w1).2, ← (hparseval w2).2]; refine tsum_congr fun k ↦ ?_
        simp only [Real.norm_eq_abs]
        rw [real_inner_comm w1 (f 0 k), real_inner_comm w2 (f 0 k), hw12 k]
    | n + 1 =>
      have hspan_norm : ∀ w : W (n + 1), |⟪(w : H), u_unit n⟫_ℝ| = ‖w‖ := fun w ↦ by
        have hw_mem : (w : H) ∈ Submodule.span ℝ {u_unit n} := by
          have : W (n + 1) ≤ Submodule.span ℝ {u_unit n} := by
            rw [Submodule.span_singleton_le_iff_mem]
            have hgen : e (pairOf n).1 + e (pairOf n).2 =
                ‖e (pairOf n).1 + e (pairOf n).2‖ • u_unit n := by
              simp [u_unit, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hu_ne n))]
            rw [hgen]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
          exact this w.2
        rcases Submodule.mem_span_singleton.mp hw_mem with ⟨c, hc⟩
        rw [← Submodule.norm_coe, ← hc, inner_smul_left, RCLike.conj_to_real,
          real_inner_self_eq_norm_sq, hu_norm n, one_pow, mul_one, norm_smul,
          Real.norm_eq_abs, hu_norm n, mul_one]
      refine ⟨InnerProductSpace.isHilbertFrame_iff.mpr ⟨by positivity, le_rfl, fun w ↦ ?_⟩, ?_⟩
      · have hval : ‖⟪f (n + 1) (), w⟫_ℝ‖ ^ 2 = (16 : ℝ) ^ (n + 1) * ‖w‖ ^ 2 := by
          change ‖⟪(4 : ℝ) ^ (n + 1) • u_unit n, (w : H)⟫_ℝ‖ ^ 2 = _
          rw [inner_smul_left, RCLike.conj_to_real, Real.norm_eq_abs, abs_mul,
            abs_of_pos (by positivity : (0 : ℝ) < (4 : ℝ) ^ (n + 1)), mul_pow,
            real_inner_comm (w : H) (u_unit n), hspan_norm w,
            ← pow_mul, mul_comm (n + 1) 2, pow_mul]; norm_num
        refine ⟨(hasSum_fintype _).summable, ?_, ?_⟩ <;>
          rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton, hval]
      · rw [doesNormRetrieval_iff]; intro w1 w2 hw12
        have h := hw12 ()
        change |⟪(w1 : H), (4 : ℝ) ^ (n + 1) • u_unit n⟫_ℝ| =
          |⟪(w2 : H), (4 : ℝ) ^ (n + 1) • u_unit n⟫_ℝ| at h
        rw [inner_smul_right (w1 : H), inner_smul_right (w2 : H), abs_mul, abs_mul] at h
        have hc := mul_left_cancel₀ (abs_ne_zero.mpr (by positivity : (4 : ℝ) ^ (n + 1) ≠ 0)) h
        rwa [hspan_norm w1, hspan_norm w2] at hc
  refine ⟨W, hproj, v, κ, f, A', A', hff, hpr_W, hlocal, fun B hbes ↦ ?_⟩
  obtain ⟨_, hxf⟩ := InnerProductSpace.isBesselFamily_iff.mp hbes
  obtain ⟨hsum, hle⟩ := hxf (e 0); rw [he_norm 0, one_pow, mul_one] at hle
  obtain ⟨N, hN⟩ := exists_nat_gt B
  let n : ℕ := Nat.pair 0 N; let p : Σ i, κ i := ⟨n + 1, ()⟩
  have hterm_le : ‖⟪v p.1 • (f p.1 p.2 : H), e 0⟫_ℝ‖ ^ 2 ≤ B :=
    (hsum.le_tsum p fun _ _ ↦ sq_nonneg _).trans hle
  have hpair0 : (pairOf n).1 = 0 ∧ (pairOf n).2 = N + 1 := by simp [pairOf, n]
  have hnorm_sum_sq : ‖e (pairOf n).1 + e (pairOf n).2‖ ^ 2 = 2 := by
    rw [norm_add_sq_real, he_inner _ _, ite_eq_right_iff.mpr (fun h ↦ absurd h (hpair_ne n)),
      mul_zero, add_zero, he_norm, he_norm]; norm_num
  have hinner_val : ⟪v p.1 • (f p.1 p.2 : H), e 0⟫_ℝ ^ 2 = (2 : ℝ) ^ (2 * n + 1) := by
    have hcoeff : v (n + 1) * (4 : ℝ) ^ (n + 1) = (2 : ℝ) ^ (n + 1) := by
      simp only [v]; rw [← mul_pow]; norm_num
    have hin : ⟪e (pairOf n).1 + e (pairOf n).2, e 0⟫_ℝ = 1 := by
      rw [inner_add_left, hpair0.1, hpair0.2, he_inner 0 0, he_inner (N + 1) 0]; simp
    have hval : ⟪v p.1 • (f p.1 p.2 : H), e 0⟫_ℝ =
        (2 : ℝ) ^ (n + 1) * ‖e (pairOf n).1 + e (pairOf n).2‖⁻¹ := by
      change ⟪v (n + 1) • ((4 : ℝ) ^ (n + 1) • u_unit n), e 0⟫_ℝ = _; dsimp only [u_unit]
      rw [smul_smul, inner_smul_left, RCLike.conj_to_real, hcoeff,
        inner_smul_left, RCLike.conj_to_real, hin, mul_one]
    rw [hval, mul_pow, inv_pow, hnorm_sum_sq, ← pow_mul,
      show (2 : ℝ) ^ ((n + 1) * 2) = (2 : ℝ) ^ (2 * n + 1) * 2 by ring_nf,
      mul_assoc, mul_inv_cancel₀ two_ne_zero, mul_one]
  have hpow_ge : (N : ℝ) ≤ (2 : ℝ) ^ (2 * n + 1) := by
    exact_mod_cast (by simpa [n] using Nat.right_le_pair 0 N : N ≤ n).trans
      (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have hsq_val : ‖⟪v p.1 • (f p.1 p.2 : H), e 0⟫_ℝ‖ ^ 2 = (2 : ℝ) ^ (2 * n + 1) := by
    rw [Real.norm_eq_abs, sq_abs, hinner_val]
  linarith
end LiftingLocalFrames

end Papers.arxiv_2107_09606
