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
public import PaperLib.LinearAlgebra.Determinant.Cauchy
public import TauCeti.Analysis.Normed.Operator.RingOpNorm.Banach
public import Mathlib.Analysis.Normed.Operator.CompleteCodomain
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.Module.Equiv.Basic

import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.PSeries

/-!
# Infinite-Dimensional Finitely Full Spark, Riesz Basis Rigidity, and Non-Density

Formalization of the infinite-dimensional Hilbert-space results in Section 4 (lines 573–656) of
F. Akrami, P. G. Casazza, M. A. Hasankhani Fard, and A. Rahimi, *A note on phase (norm)
retrievable Real Hilbert space (fusion) frames* (`main.tex`,
`arXiv:2107.09606v2`), under standard Lean axioms.

## Main declarations

- Norm-retrieval duplication vs. full spark (lines 573–574):
  `repeatSeq`, `doesNormRetrieval_repeatSeq`, `not_isInfiniteFullSpark_repeatSeq_hilbertBasis`.
- Coordinate projections and Example 4.6 (lines 586–589):
  `coordSubspace_starProjection_eq`, `coordSubspace_starProjection_apply`, `cauchyTruncSeq`,
  `linearIndependent_starProjection_cauchyTruncSeq`, `not_isFinitelyFullSpark_cauchyTruncSeq`,
  `cauchyInfSeq`, `isFinitelyFullSpark_cauchyInfSeq`, `linearIndependent_cauchyInfSeq`.
- Proposition 4.7 (``,
  lines 594–605):
  `pairwise_inner_eq_zero_of_isRieszSequence_of_doesNormRetrieval`,
  `pairwise_inner_eq_zero_of_isRieszBasis_of_doesNormRetrieval`.
- Lemma 4.8 (``, lines 606–625):
  `norm_inv_smul_sub_inv_smul_le`,
  `tsum_norm_inv_smul_sub_le_of_rieszSequence`, `tsum_norm_inv_smul_sub_le_of_rieszBasis`.
- Paley–Wiener Riesz-basis perturbation stability (Step 2 of Theorem 4.9, line 633):
  `stdHilbertBasisLp`, `rieszBasisSynthesisEquiv`,
  `isRieszBasis_of_tsum_norm_sub_sq_lt`, `isRieszBasis_of_tsum_norm_sub_lt`.
- Theorem 4.9 (``, lines 626–646):
  `exists_ball_not_doesNormRetrieval_of_nonOrthogonal_rieszBasis`,
  `nonOrthogonalRieszBasisLp`, `nonOrthogonalRieszBasisLp_isRieszBasis`,
  `not_dense_doesNormRetrieval_lp`.
- Example 4.10 (lines 650–656 — counterexample, repaired theorem, and witness):
  `counterexample_example4_10_literal`, `isRieszBasis_hilbertBasis_add_of_tsum_norm_lt`,
  `not_doesNormRetrieval_hilbertBasis_add_of_not_pairwise_orth`, `nonOrthPerturb`,
  `example4_10_witness`, `example4_10_witness_lp`.

## Source correspondence

From `main.tex` (`arXiv:2107.09606v2`, lines 573–656):
- Lines 573–574: `doesNormRetrieval_repeatSeq`, `not_isInfiniteFullSpark_repeatSeq_hilbertBasis`.
- Example 4.6 (lines 586–589): `cauchyTruncSeq`,
  `linearIndependent_starProjection_cauchyTruncSeq`, `not_isFinitelyFullSpark_cauchyTruncSeq`,
  `cauchyInfSeq`, `isFinitelyFullSpark_cauchyInfSeq`.
- Proposition 4.7 (``):
  `pairwise_inner_eq_zero_of_isRieszSequence_of_doesNormRetrieval`,
  `pairwise_inner_eq_zero_of_isRieszBasis_of_doesNormRetrieval`.
- Lemma 4.8 (``): `norm_inv_smul_sub_inv_smul_le`,
  `tsum_norm_inv_smul_sub_le_of_rieszSequence`, `tsum_norm_inv_smul_sub_le_of_rieszBasis`.
- Theorem 4.9 (``):
  `isRieszBasis_of_tsum_norm_sub_sq_lt`, `isRieszBasis_of_tsum_norm_sub_lt`,
  `exists_ball_not_doesNormRetrieval_of_nonOrthogonal_rieszBasis`,
  `not_dense_doesNormRetrieval_lp`.
- Example 4.10 (lines 650–656): `counterexample_example4_10_literal`,
  `isRieszBasis_hilbertBasis_add_of_tsum_norm_lt`,
  `not_doesNormRetrieval_hilbertBasis_add_of_not_pairwise_orth`, `example4_10_witness`,
  `example4_10_witness_lp`.

## Formalization Notes

1. **Example 4.6 (lines 586–589)**: The truncated finite-support sequence
   `∑_{k=0}^{n-1} (2^{i+1} + k)⁻¹ e_k` is finitely full spark on coordinate subsets
   `I ⊆ Finset.range n`, but fails `IsFinitelyFullSpark` on `ℓ²(ℕ, ℝ)` (at `I = {n}`, all
   projections vanish: `not_isFinitelyFullSpark_cauchyTruncSeq`). Extending the sum to all
   `k ∈ ℕ` yields `cauchyInfSeq ∈ ℓ²(ℕ, ℝ)`, which satisfies `IsFinitelyFullSpark` for every
   `I : Finset ℕ` (`isFinitelyFullSpark_cauchyInfSeq`).
2. **Lemma 4.8 (lines 606–625)**: The paper's proof bounds `‖φ_i/‖φ_i‖ - ψ_i/‖ψ_i‖‖` via a
   constant `2B/A²` depending on upper and lower norm bounds of both `φ` and `ψ`, whereas
   Theorem 4.9 requires `δ` to depend only on `φ` and `ε`. In fact
   `‖u/‖u‖ - v/‖v‖‖ ≤ 2 ‖u - v‖ / ‖u‖` holds for all nonzero `u, v`, so
   `δ = min (√A / 2) (ε * √A / 2)` works uniformly over all perturbations `ψ`
   (`tsum_norm_inv_smul_sub_le_of_rieszSequence`, `tsum_norm_inv_smul_sub_le_of_rieszBasis`).
3. **Example 4.10 (lines 650–656)**: Diagonal perturbations such as `x_i = (ε / 2^{i+2}) e_i`
   satisfy `x_i ≠ 0` and `∑ ‖x_i‖ = ε / 2 < ε` while remaining pairwise orthogonal and therefore
   still doing norm retrieval (`counterexample_example4_10_literal`). Adding non-orthogonality of
   `{e_i + x_i}` repairs the statement
   (`not_doesNormRetrieval_hilbertBasis_add_of_not_pairwise_orth`), realized concretely by
   `x_0 = (ε/2) e_1`, `x_i = 0` for `i ≥ 1` (`example4_10_witness`).
-/

public section

open Filter Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal lp

namespace Papers.arxiv_2107_09606

/-! ### Norm retrieval duplication vs. infinite full spark -/

section DuplicationRemark

/-- Duplicate a sequence in a Hilbert space by repeating each entry twice: `n ↦ f (n / 2)`. -/
@[expose] def repeatSeq {H : Type*} (f : ℕ → H) (n : ℕ) : H :=
  f (n / 2)

/-- Definitional equation for `repeatSeq`. -/
theorem repeatSeq_def {H : Type*} (f : ℕ → H) : repeatSeq f = fun n ↦ f (n / 2) := rfl

/-- Pointwise evaluation of `repeatSeq`. -/
@[simp, grind =]
theorem repeatSeq_apply {H : Type*} (f : ℕ → H) (n : ℕ) : repeatSeq f n = f (n / 2) := rfl

/-- Repeating a norm-retrieving sequence preserves norm retrieval. -/
theorem doesNormRetrieval_repeatSeq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : ℕ → H} (hf : DoesNormRetrieval f) : DoesNormRetrieval (repeatSeq f) := by
  rw [doesNormRetrieval_iff] at hf ⊢
  intro x y hxy
  refine hf x y fun k ↦ ?_
  simpa [repeatSeq_apply] using hxy (2 * k)

/-- Repeating a Hilbert basis fails `IsInfiniteFullSpark` because dropping index `0` and its
duplicate leaves `b 0` orthogonal to the remaining infinite subfamily. -/
theorem not_isInfiniteFullSpark_repeatSeq_hilbertBasis {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (b : HilbertBasis ℕ ℝ H) :
    ¬ IsInfiniteFullSpark (repeatSeq b) := by
  rw [isInfiniteFullSpark_iff]
  intro hfs
  let S : Set ℕ := Set.range (fun k : ℕ ↦ 2 * (k + 1))
  have hS_inf : S.Infinite := Set.infinite_range_of_injective fun i j hij ↦ by omega
  have htop := hfs S hS_inf
  have hb0_orth : b 0 ∈ (Submodule.span ℝ (repeatSeq b '' S)).topologicalClosureᗮ := by
    rw [Submodule.mem_orthogonal']
    intro z hz
    have hmem : b 0 ∈ (Submodule.span ℝ (repeatSeq b '' S))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      induction hw using Submodule.span_induction with
      | mem u hu =>
        rcases hu with ⟨n, ⟨k, rfl⟩, rfl⟩
        rw [repeatSeq_apply, show 2 * (k + 1) / 2 = k + 1 by omega]
        exact b.orthonormal.inner_eq_zero (by omega)
      | zero => simp
      | add u v _ _ hu hv => rw [inner_add_left, hu, hv, add_zero]
      | smul c u _ hu => rw [inner_smul_left, RCLike.conj_to_real, hu, mul_zero]
    have hle : (Submodule.span ℝ (repeatSeq b '' S)).topologicalClosure ≤
        (Submodule.span ℝ (repeatSeq b '' S))ᗮᗮ :=
      Submodule.topologicalClosure_minimal _ (Submodule.le_orthogonal_orthogonal _)
        (Submodule.isClosed_orthogonal _)
    exact (Submodule.mem_orthogonal' _ _).mp
      ((Submodule.le_orthogonal_orthogonal _).trans (Submodule.orthogonal_le hle) hmem) z hz
  rw [htop, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hb0_orth
  have hnorm := b.orthonormal.norm_eq_one 0
  rw [hb0_orth, norm_zero] at hnorm
  exact zero_ne_one hnorm

end DuplicationRemark

/-! ### Coordinate projections and Cauchy finitely-full-spark families (Example 4.6) -/

section Example46

/-- Explicit formula for the orthogonal projection of `v : ℓ²(ℕ, ℝ)` onto `coordSubspace I`. -/
theorem coordSubspace_starProjection_eq (I : Finset ℕ) (v : lp (fun _ : ℕ ↦ ℝ) 2) :
    (coordSubspace I).starProjection v = ∑ j ∈ I, v j • lp.single 2 j (1 : ℝ) := by
  classical
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
  · refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ ?_
    exact (lp_single_mem_coordSubspace_iff I j).mpr hj
  · intro w hw
    rw [coordSubspace_def] at hw
    induction hw using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨k, hk, rfl⟩
      rw [inner_sub_left, sum_inner]
      have hsum : (∑ j ∈ I, ⟪v j • (lp.single 2 j (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2),
          lp.single 2 k (1 : ℝ)⟫_ℝ) = v k := by
        rw [Finset.sum_eq_single k]
        · rw [inner_smul_left, RCLike.conj_to_real, lp.inner_single_right]
          simp
        · intro j _ hjk
          rw [inner_smul_left, RCLike.conj_to_real, lp.inner_single_right]
          simp [hjk]
        · intro hnk
          exact (hnk hk).elim
      rw [lp.inner_single_right, hsum]
      simp [sub_self]
    | zero => simp
    | add a b _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
    | smul c a _ ha => rw [inner_smul_right, ha, mul_zero]

/-- Coordinate evaluation of `(coordSubspace I).starProjection v`. -/
@[simp, grind =]
theorem coordSubspace_starProjection_apply (I : Finset ℕ) (v : lp (fun _ : ℕ ↦ ℝ) 2) (k : ℕ) :
    ((coordSubspace I).starProjection v : lp (fun _ : ℕ ↦ ℝ) 2) k = if k ∈ I then v k else 0 := by
  classical
  rw [coordSubspace_starProjection_eq]
  change (∑ j ∈ I, v j • (lp.single 2 j (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)) k = _
  have hcoord : ∀ (s : Finset ℕ) (k : ℕ),
      (∑ j ∈ s, v j • (lp.single 2 j (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)) k =
        ∑ j ∈ s, v j * (lp.single 2 j (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2) k := by
    intro s k
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih,
        lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  rw [hcoord]
  by_cases hk : k ∈ I
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hk).elim), Finset.sum_eq_single k]
    · simp [lp.single_apply]
    · intro j _ hjk
      simp [lp.single_apply, hjk.symm]
    · intro hnk
      exact (hnk hk).elim
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hk h).elim)]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : k ≠ j := fun h ↦ hk (h ▸ hj)
    simp [lp.single_apply, hjk]

private lemma linearIndependent_starProjection_of_cauchy {f : ℕ → lp (fun _ : ℕ ↦ ℝ) 2}
    {I s : Finset ℕ} (hs : s.card = I.card) {a : ℕ → ℝ} (ha_pos : ∀ i, 0 < a i)
    (ha_inj : Function.Injective a) (hf : ∀ i k, k ∈ I → f i k = (a i + (k : ℝ))⁻¹) :
    LinearIndependent ℝ (fun k : s ↦ (coordSubspace I).starProjection (f k.1)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  set m : ℕ := I.card
  let eI : Fin m ≃ I := (Fintype.equivFinOfCardEq (by simp [m])).symm
  let es : Fin m ≃ s := (Fintype.equivFinOfCardEq (by simp [m, hs])).symm
  let x : Fin m → ℝ := fun p ↦ ((eI p).1 : ℝ)
  let y : Fin m → ℝ := fun q ↦ a (es q).1
  have hxy : ∀ p q : Fin m, x p + y q ≠ 0 := fun p q ↦ by
    have hp0 : (0 : ℝ) ≤ x p := Nat.cast_nonneg _
    have hq0 : 0 < y q := ha_pos _
    linarith
  have hx_inj : Function.Injective x := fun p₁ p₂ h ↦
    eI.injective (Subtype.ext (Nat.cast_injective h))
  have hy_inj : Function.Injective y := fun q₁ q₂ h ↦
    es.injective (Subtype.ext (ha_inj h))
  let M : Matrix (Fin m) (Fin m) ℝ := Matrix.cauchyMatrix x y
  have hM_unit : IsUnit M := (Matrix.isUnit_cauchyMatrix_iff hxy).mpr ⟨hx_inj, hy_inj⟩
  let v : Fin m → ℝ := fun q ↦ c (es q)
  have hMv : M.mulVec v = 0 := by
    ext p
    have hcoord : (∑ k : s, c k • (coordSubspace I).starProjection (f k.1) :
        lp (fun _ : ℕ ↦ ℝ) 2) (eI p).1 = 0 := by
      rw [hc]
      simp
    have hsum_coord : ∀ (t : Finset s) (idx : ℕ),
        (∑ k ∈ t, c k • (coordSubspace I).starProjection (f k.1) :
          lp (fun _ : ℕ ↦ ℝ) 2) idx =
          ∑ k ∈ t,
            c k * ((coordSubspace I).starProjection (f k.1) : lp (fun _ : ℕ ↦ ℝ) 2) idx := by
      intro t idx
      induction t using Finset.induction_on with
      | empty => simp
      | @insert k t hkt ih =>
        rw [Finset.sum_insert hkt, Finset.sum_insert hkt, lp.coeFn_add, Pi.add_apply, ih,
          lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    rw [hsum_coord] at hcoord
    simp only [coordSubspace_starProjection_apply, (eI p).2, ↓reduceIte] at hcoord
    rw [Pi.zero_apply, Matrix.mulVec, dotProduct]
    calc ∑ q : Fin m, M p q * v q
        = ∑ q : Fin m, c (es q) * f (es q).1 (eI p).1 := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          dsimp only [M, x, y, v]
          rw [Matrix.cauchyMatrix_apply, hf (es q).1 (eI p).1 (eI p).2, add_comm, mul_comm]
      _ = ∑ k : s, c k * f k.1 (eI p).1 :=
          Equiv.sum_comp es (fun k : s ↦ c k * f k.1 (eI p).1)
      _ = 0 := hcoord
  have hv0 : v = 0 := by
    obtain ⟨u, hu⟩ := hM_unit
    have hmul : (((u⁻¹ : (Matrix (Fin m) (Fin m) ℝ)ˣ) : Matrix (Fin m) (Fin m) ℝ) * M).mulVec v =
        0 := by
      rw [← Matrix.mulVec_mulVec, hMv, Matrix.mulVec_zero]
    rw [← hu, Units.inv_mul, Matrix.one_mulVec] at hmul
    exact hmul
  intro k
  have hk := congrFun hv0 (es.symm k)
  simpa [v] using hk

/-- Finite-`n` truncated Cauchy sequence in `ℓ²(ℕ, ℝ)` defined by
`cauchyTruncSeq n i = ∑ k ∈ Finset.range n, (2 ^ (i + 1) + k)⁻¹ • e_k`. -/
noncomputable def cauchyTruncSeq (n i : ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ∑ k ∈ Finset.range n, ((2 : ℝ) ^ (i + 1) + (k : ℝ))⁻¹ • lp.single 2 k (1 : ℝ)

/-- Definitional equation for `cauchyTruncSeq`. -/
theorem cauchyTruncSeq_def (n i : ℕ) :
    cauchyTruncSeq n i =
      ∑ k ∈ Finset.range n, ((2 : ℝ) ^ (i + 1) + (k : ℝ))⁻¹ • lp.single 2 k (1 : ℝ) := by rfl

/-- Coordinate evaluation of `cauchyTruncSeq`. -/
@[simp, grind =]
theorem cauchyTruncSeq_apply (n i k : ℕ) :
    (cauchyTruncSeq n i : lp (fun _ : ℕ ↦ ℝ) 2) k =
      if k < n then ((2 : ℝ) ^ (i + 1) + (k : ℝ))⁻¹ else 0 := by
  rw [cauchyTruncSeq_def]
  have hsum : ∀ s : Finset ℕ,
      (∑ j ∈ s, ((2 : ℝ) ^ (i + 1) + (j : ℝ))⁻¹ •
        (lp.single 2 j (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)) k =
        ∑ j ∈ s, ((2 : ℝ) ^ (i + 1) + (j : ℝ))⁻¹ *
          (lp.single 2 j (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2) k := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih,
        lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  rw [hsum]
  by_cases hk : k < n
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hk).elim), Finset.sum_eq_single k]
    · simp [lp.single_apply]
    · intro j _ hjk
      simp [lp.single_apply, hjk.symm]
    · intro hnk
      exact (hnk (Finset.mem_range.mpr hk)).elim
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hk h).elim)]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : k ≠ j := fun h ↦ hk (h ▸ Finset.mem_range.mp hj)
    simp [lp.single_apply, hjk]

/-- On every coordinate subset `I ⊆ Finset.range n`, `cauchyTruncSeq n` has full spark under
orthogonal projection onto `coordSubspace I`. -/
theorem linearIndependent_starProjection_cauchyTruncSeq {n : ℕ} {I s : Finset ℕ}
    (hI : I ⊆ Finset.range n) (hs : s.card = I.card) :
    LinearIndependent ℝ
      (fun k : s ↦ (coordSubspace I).starProjection (cauchyTruncSeq n k.1)) := by
  refine linearIndependent_starProjection_of_cauchy (a := fun i : ℕ ↦ (2 : ℝ) ^ (i + 1)) hs
    (fun i ↦ by positivity) (fun i j hij ↦ ?_) fun i k hk ↦ ?_
  · have hnat : i + 1 = j + 1 :=
      (pow_right_inj₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)).mp hij
    omega
  · simp [cauchyTruncSeq_apply, Finset.mem_range.mp (hI hk)]

/-- For every `n : ℕ`, the finite-support sequence `cauchyTruncSeq n` fails `IsFinitelyFullSpark`
across all `I : Finset ℕ`, because at `I = {n}` every vector projects to `0`. -/
theorem not_isFinitelyFullSpark_cauchyTruncSeq (n : ℕ) :
    ¬ IsFinitelyFullSpark (cauchyTruncSeq n) := by
  rw [isFinitelyFullSpark_iff]
  intro hfs
  have hli := hfs {n} {0} (by simp)
  have hzero : (coordSubspace {n}).starProjection (cauchyTruncSeq n 0) = 0 := by
    ext k
    simp only [coordSubspace_starProjection_apply, cauchyTruncSeq_apply, Finset.mem_singleton,
      lp.coeFn_zero, Pi.zero_apply]
    split_ifs with hk1 hk2
    · exact (Nat.lt_irrefl _ (hk1 ▸ hk2)).elim
    · rfl
    · rfl
  have hne := hli.ne_zero (⟨0, Finset.mem_singleton_self 0⟩ : ({0} : Finset ℕ))
  exact hne hzero

private lemma memℓp_cauchyInfSeq (i : ℕ) :
    Memℓp (fun k : ℕ ↦ ((2 : ℝ) ^ (i + 1) + (k : ℝ))⁻¹) 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  refine memℓp_gen ?_
  rw [h2]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have hsum_shift : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num))
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hsum_shift
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (i + 1) :=
    one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hden : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (i + 1) + (k : ℝ) := by
    push_cast; linarith
  rw [← inv_pow]
  exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) hden) 2

/-- Infinite-support Cauchy sequence in `ℓ²(ℕ, ℝ)` with
`(cauchyInfSeq i) k = (2 ^ (i + 1) + k)⁻¹`. -/
noncomputable def cauchyInfSeq (i : ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨fun k ↦ ((2 : ℝ) ^ (i + 1) + (k : ℝ))⁻¹, memℓp_cauchyInfSeq i⟩

/-- Coordinate function equality for `cauchyInfSeq`. -/
theorem cauchyInfSeq_def (i : ℕ) :
    (cauchyInfSeq i : ℕ → ℝ) = fun k : ℕ ↦ ((2 : ℝ) ^ (i + 1) + (k : ℝ))⁻¹ := by
  ext k; rfl

/-- Coordinate evaluation of `cauchyInfSeq`. -/
@[simp, grind =]
theorem cauchyInfSeq_apply (i k : ℕ) :
    (cauchyInfSeq i : lp (fun _ : ℕ ↦ ℝ) 2) k = ((2 : ℝ) ^ (i + 1) + (k : ℝ))⁻¹ := by rfl

/-- Projecting `cauchyInfSeq i` onto `coordSubspace (Finset.range n)` recovers
`cauchyTruncSeq n i`. -/
theorem coordSubspace_starProjection_cauchyInfSeq_range (n i : ℕ) :
    (coordSubspace (Finset.range n)).starProjection (cauchyInfSeq i) = cauchyTruncSeq n i := by
  ext k
  simp [coordSubspace_starProjection_apply, cauchyInfSeq_apply, cauchyTruncSeq_apply,
    Finset.mem_range]

/-- `cauchyInfSeq` satisfies `IsFinitelyFullSpark` on `ℓ²(ℕ, ℝ)` for every finite coordinate subset
`I : Finset ℕ`. -/
theorem isFinitelyFullSpark_cauchyInfSeq : IsFinitelyFullSpark cauchyInfSeq := by
  rw [isFinitelyFullSpark_iff]
  intro I s hs
  refine linearIndependent_starProjection_of_cauchy (a := fun i : ℕ ↦ (2 : ℝ) ^ (i + 1)) hs
    (fun i ↦ by positivity) (fun i j hij ↦ ?_) fun i k _ ↦ cauchyInfSeq_apply i k
  have hnat : i + 1 = j + 1 :=
    (pow_right_inj₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)).mp hij
  omega

/-- Every finitely full spark sequence (and in particular `cauchyInfSeq`) is linearly
independent. -/
theorem linearIndependent_cauchyInfSeq : LinearIndependent ℝ cauchyInfSeq := by
  rw [linearIndependent_iff']
  intro s c hc i hi
  have hli_proj := (isFinitelyFullSpark_iff.mp isFinitelyFullSpark_cauchyInfSeq)
    (Finset.range s.card) s (Finset.card_range s.card).symm
  rw [Fintype.linearIndependent_iff] at hli_proj
  have hc_proj : ∑ k : s, c k.1 • (coordSubspace (Finset.range s.card)).starProjection
      (cauchyInfSeq k.1) = 0 := by
    have hsum : ∑ k : s, c k.1 • cauchyInfSeq k.1 = 0 := by
      rw [← Finset.sum_attach s (fun k ↦ c k • cauchyInfSeq k)] at hc
      exact hc
    have hmap := congrArg ((coordSubspace (Finset.range s.card)).starProjection) hsum
    simpa only [map_sum, map_smul, map_zero] using hmap
  exact hli_proj (fun k ↦ c k.1) hc_proj ⟨i, hi⟩

end Example46

/-! ### Proposition 4.7: Norm-retrieving Riesz bases are orthogonal -/

section RieszNormRetrieval

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Lower distance bound from `φ j` to `span (φ '' {j}ᶜ)` for an `(A, B)`-Riesz sequence. -/
theorem rieszSequence_le_norm_sub_mem_span {φ : ι → H} {A B : ℝ}
    (hr : InnerProductSpace.IsRieszSequence ℝ φ A B) (j : ι)
    {w : H} (hw : w ∈ Submodule.span ℝ (φ '' ({j}ᶜ : Set ι))) :
    A ≤ ‖φ j - w‖ ^ 2 := by
  classical
  obtain ⟨hA, _, _⟩ := InnerProductSpace.isRieszSequence_iff.mp hr
  have hrng : φ '' ({j}ᶜ : Set ι) = Set.range (fun i : ({j}ᶜ : Set ι) ↦ φ i.1) := by
    ext x; simp
  rw [hrng] at hw
  obtain ⟨c₀, hc₀⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hw
  let emb : ({j}ᶜ : Set ι) ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  let s₀ : Finset ι := c₀.support.map emb
  let s : Finset ι := insert j s₀
  let c : ι → ℝ := fun i ↦ if i = j then 1 else if hi : i ∈ ({j}ᶜ : Set ι) then -c₀ ⟨i, hi⟩ else 0
  have hj_not_s₀ : j ∉ s₀ := by
    simp only [s₀, Finset.mem_map, emb, Function.Embedding.coeFn_mk]
    rintro ⟨x, _, hxj⟩
    exact x.2 hxj
  have hc₀_sum : ∑ i ∈ s₀, c i • φ i = -w := by
    calc ∑ i ∈ s₀, c i • φ i
        = ∑ x ∈ c₀.support, c x.1 • φ x.1 := Finset.sum_map _ emb (fun i ↦ c i • φ i)
      _ = ∑ x ∈ c₀.support, (-c₀ x) • φ x.1 := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          have hxj : x.1 ≠ j := x.2
          simp [c, hxj]
      _ = -(∑ x ∈ c₀.support, c₀ x • φ x.1) := by
          simp only [neg_smul, Finset.sum_neg_distrib]
      _ = -w := by rw [← hc₀]; rfl
  have hdiff : φ j - w = ∑ i ∈ s, c i • φ i := by
    rw [Finset.sum_insert hj_not_s₀]
    have hj_term : c j • φ j = φ j := by simp [c]
    rw [hj_term, hc₀_sum, sub_eq_add_neg]
  have hlow := hr.le_norm_sum_sq s c
  have h1_le : 1 ≤ ∑ i ∈ s, ‖c i‖ ^ 2 := by
    rw [Finset.sum_insert hj_not_s₀]
    have hcj : ‖c j‖ ^ 2 = 1 := by simp [c]
    rw [hcj]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  calc A = A * 1 := (mul_one A).symm
    _ ≤ A * ∑ i ∈ s, ‖c i‖ ^ 2 := mul_le_mul_of_nonneg_left h1_le hA.le
    _ ≤ ‖∑ i ∈ s, c i • φ i‖ ^ 2 := hlow
    _ = ‖φ j - w‖ ^ 2 := by rw [← hdiff]

/-- For an `(A, B)`-Riesz sequence, `φ j` does not lie in the closure of `span (φ '' {j}ᶜ)`. -/
theorem rieszSequence_notMem_topologicalClosure_span_compl {φ : ι → H} {A B : ℝ}
    (hr : InnerProductSpace.IsRieszSequence ℝ φ A B) (j : ι) :
    φ j ∉ (Submodule.span ℝ (φ '' ({j}ᶜ : Set ι))).topologicalClosure := by
  obtain ⟨hA, _, _⟩ := InnerProductSpace.isRieszSequence_iff.mp hr
  intro hmem
  have hcl : φ j ∈ closure (Submodule.span ℝ (φ '' ({j}ᶜ : Set ι)) : Set H) := hmem
  obtain ⟨w, hw_mem, hw_dist⟩ :=
    Metric.mem_closure_iff.mp hcl (√A) (Real.sqrt_pos.mpr hA)
  have hge := rieszSequence_le_norm_sub_mem_span hr j hw_mem
  have hlt : ‖φ j - w‖ ^ 2 < A := by
    have hd : ‖φ j - w‖ < √A := by simpa [dist_eq_norm] using hw_dist
    have hsq := pow_lt_pow_left₀ hd (norm_nonneg _) (by norm_num : 2 ≠ 0)
    rwa [Real.sq_sqrt hA.le] at hsq
  linarith

/-- In any real Hilbert space, every Riesz sequence doing norm retrieval is pairwise orthogonal. -/
theorem pairwise_inner_eq_zero_of_isRieszSequence_of_doesNormRetrieval [CompleteSpace H]
    {φ : ι → H} {A B : ℝ} (hr : InnerProductSpace.IsRieszSequence ℝ φ A B)
    (hf : DoesNormRetrieval φ) : Pairwise fun i j ↦ ⟪φ i, φ j⟫_ℝ = 0 := by
  obtain ⟨hA, _, _⟩ := InnerProductSpace.isRieszSequence_iff.mp hr
  intro j k hjk
  let S : Submodule ℝ H := (Submodule.span ℝ (φ '' ({j}ᶜ : Set ι))).topologicalClosure
  have hS_closed : IsClosed (S : Set H) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace S := hS_closed.completeSpace_coe
  have hj_not_S : φ j ∉ S := rieszSequence_notMem_topologicalClosure_span_compl hr j
  let x₀ : H := φ j - S.starProjection (φ j)
  have hx₀_orth : x₀ ∈ Sᗮ := Submodule.sub_starProjection_mem_orthogonal (φ j)
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0
    have heq : φ j = S.starProjection (φ j) := sub_eq_zero.mp h0
    rw [heq] at hj_not_S
    exact hj_not_S (S.starProjection_apply_mem (φ j))
  let x : H := ‖x₀‖⁻¹ • x₀
  have hx_norm : ‖x‖ = 1 := norm_smul_inv_norm hx₀_ne
  have hx_ne : x ≠ 0 := fun h ↦ by rw [h, norm_zero] at hx_norm; exact zero_ne_one hx_norm
  have hx_orth_S : x ∈ Sᗮ := Sᗮ.smul_mem _ hx₀_orth
  have hx_orth : x ∈ (Submodule.span ℝ (φ '' ({j}ᶜ : Set ι)))ᗮ :=
    Submodule.orthogonal_le (Submodule.le_topologicalClosure _) hx_orth_S
  have hfj_sq : A ≤ ‖φ j‖ ^ 2 := by
    have h := hr.le_norm_sum_sq {j} (fun _ ↦ 1)
    simpa using h
  have hfj_ne : φ j ≠ 0 := by
    intro h0
    rw [h0, norm_zero, zero_pow (by norm_num)] at hfj_sq
    linarith
  have hfj_norm_ne : ‖φ j‖ ≠ 0 := norm_ne_zero_iff.mpr hfj_ne
  let y : H := x - (⟪x, φ j⟫_ℝ / ‖φ j‖ ^ 2) • φ j
  have hy_orth : y ∈ (Submodule.span ℝ (φ '' ({j}ᶜᶜ : Set ι)))ᗮ := by
    rw [compl_compl, Submodule.mem_orthogonal']
    intro z hz
    rw [Set.image_singleton, Submodule.mem_span_singleton] at hz
    rcases hz with ⟨c, rfl⟩
    change ⟪x - (⟪x, φ j⟫_ℝ / ‖φ j‖ ^ 2) • φ j, c • φ j⟫_ℝ = 0
    simp only [inner_smul_right, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq]
    have hsq : ‖φ j‖ ^ 2 ≠ 0 := pow_ne_zero 2 hfj_norm_ne
    have hcancel : ⟪x, φ j⟫_ℝ - ⟪x, φ j⟫_ℝ / ‖φ j‖ ^ 2 * ‖φ j‖ ^ 2 = 0 := by
      field_simp [hsq]; ring
    rw [hcancel, mul_zero]
  have hxy_orth : ⟪x, y⟫_ℝ = 0 :=
    (doesNormRetrieval_iff_orthogonal φ).mp hf {j}ᶜ x hx_orth y hy_orth
  change ⟪x, x - (⟪x, φ j⟫_ℝ / ‖φ j‖ ^ 2) • φ j⟫_ℝ = 0 at hxy_orth
  simp only [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hx_norm,
    one_pow] at hxy_orth
  have hcs_eq : ‖⟪x, φ j⟫_ℝ‖ = ‖x‖ * ‖φ j‖ := by
    have hsq : ⟪x, φ j⟫_ℝ ^ 2 = ‖φ j‖ ^ 2 := by
      have hsq0 : ‖φ j‖ ^ 2 ≠ 0 := pow_ne_zero 2 hfj_norm_ne
      field_simp [hsq0] at hxy_orth
      linarith
    rw [hx_norm, one_mul, Real.norm_eq_abs]
    exact (sq_eq_sq₀ (abs_nonneg _) (norm_nonneg _)).mp (by simpa [sq_abs] using hsq)
  obtain ⟨c, _, hcf⟩ := (norm_inner_eq_norm_iff hx_ne hfj_ne).mp hcs_eq
  have hfj_orth : φ j ∈ (Submodule.span ℝ (φ '' ({j}ᶜ : Set ι)))ᗮ :=
    hcf ▸ (Submodule.span ℝ (φ '' ({j}ᶜ : Set ι)))ᗮ.smul_mem c hx_orth
  exact (Submodule.mem_orthogonal' _ _).mp hfj_orth (φ k)
    (Submodule.subset_span ⟨k, hjk.symm, rfl⟩)

/-- If `{φ_i}` is a Riesz basis doing norm retrieval in a real Hilbert space, then `{φ_i}` is
pairwise orthogonal. -/
theorem pairwise_inner_eq_zero_of_isRieszBasis_of_doesNormRetrieval [CompleteSpace H]
    {φ : ι → H} {A B : ℝ} (hb : InnerProductSpace.IsRieszBasis ℝ φ A B)
    (hf : DoesNormRetrieval φ) : Pairwise fun i j ↦ ⟪φ i, φ j⟫_ℝ = 0 :=
  pairwise_inner_eq_zero_of_isRieszSequence_of_doesNormRetrieval
    (InnerProductSpace.isRieszBasis_iff.mp hb).1 hf

end RieszNormRetrieval

/-! ### Perturbation of normalized vectors -/

section UnitNormPerturbation

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Pointwise normalization stability: for nonzero `u, v : H`,
`‖u / ‖u‖ - v / ‖v‖‖ ≤ 2 * ‖u - v‖ / ‖u‖`. -/
theorem norm_inv_smul_sub_inv_smul_le {u v : H} (hu : u ≠ 0) (hv : v ≠ 0) :
    ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ ≤ 2 * ‖u - v‖ / ‖u‖ := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hu0 : ‖u‖ ≠ 0 := hu_pos.ne'
  have hv0 : ‖v‖ ≠ 0 := hv_pos.ne'
  have hdecomp : ‖u‖⁻¹ • u - ‖v‖⁻¹ • v =
      (‖u‖ * ‖v‖)⁻¹ • (‖v‖ • (u - v) + (‖v‖ - ‖u‖) • v) := by
    have hc1 : (‖u‖ * ‖v‖)⁻¹ * ‖v‖ = ‖u‖⁻¹ := by field_simp [hu0, hv0]
    have hc2 : (‖u‖ * ‖v‖)⁻¹ * (‖v‖ - ‖u‖) = ‖u‖⁻¹ - ‖v‖⁻¹ := by field_simp [hu0, hv0]
    calc ‖u‖⁻¹ • u - ‖v‖⁻¹ • v
        = ‖u‖⁻¹ • (u - v) + (‖u‖⁻¹ - ‖v‖⁻¹) • v := by
          rw [smul_sub, sub_smul]; abel
      _ = ((‖u‖ * ‖v‖)⁻¹ * ‖v‖) • (u - v) +
            ((‖u‖ * ‖v‖)⁻¹ * (‖v‖ - ‖u‖)) • v := by rw [hc1, hc2]
      _ = (‖u‖ * ‖v‖)⁻¹ • (‖v‖ • (u - v) + (‖v‖ - ‖u‖) • v) := by
          rw [smul_add, smul_smul, smul_smul]
  rw [hdecomp, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (mul_nonneg hu_pos.le hv_pos.le))]
  have h1 : ‖‖v‖ • (u - v) + (‖v‖ - ‖u‖) • v‖ ≤ 2 * ‖v‖ * ‖u - v‖ := by
    calc ‖‖v‖ • (u - v) + (‖v‖ - ‖u‖) • v‖
        ≤ ‖‖v‖ • (u - v)‖ + ‖(‖v‖ - ‖u‖) • v‖ := norm_add_le _ _
      _ = ‖v‖ * ‖u - v‖ + |‖v‖ - ‖u‖| * ‖v‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hv_pos.le, Real.norm_eq_abs]
      _ ≤ ‖v‖ * ‖u - v‖ + ‖v - u‖ * ‖v‖ := by
          gcongr
          exact abs_norm_sub_norm_le v u
      _ = 2 * ‖v‖ * ‖u - v‖ := by rw [norm_sub_rev]; ring
  calc (‖u‖ * ‖v‖)⁻¹ * ‖‖v‖ • (u - v) + (‖v‖ - ‖u‖) • v‖
      ≤ (‖u‖ * ‖v‖)⁻¹ * (2 * ‖v‖ * ‖u - v‖) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (mul_nonneg hu_pos.le hv_pos.le))
    _ = 2 * ‖u - v‖ / ‖u‖ := by field_simp [hu0, hv0]

private lemma norm_inv_smul_sub_inv_smul_le_of_bounds {u v : H} {A B : ℝ}
    (hA : 0 < A) (huA : A ≤ ‖u‖) (huB : ‖u‖ ≤ B) (hvA : A ≤ ‖v‖) :
    ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ ≤ (2 * B / A ^ 2) * ‖u - v‖ := by
  have hu : u ≠ 0 := norm_ne_zero_iff.mp (hA.trans_le huA).ne'
  have hv : v ≠ 0 := norm_ne_zero_iff.mp (hA.trans_le hvA).ne'
  have h1 := norm_inv_smul_sub_inv_smul_le hu hv
  have hle : 2 / ‖u‖ ≤ 2 * B / A ^ 2 := by
    have hdiv : 2 / ‖u‖ ≤ 2 / A := div_le_div_of_nonneg_left (by norm_num) hA huA
    have hAB : 2 / A ≤ 2 * B / A ^ 2 := by
      have hA_ne : A ≠ 0 := hA.ne'
      have hstep : 2 / A = (2 * A) / A ^ 2 := by field_simp [hA_ne]
      rw [hstep]
      exact div_le_div_of_nonneg_right (by linarith [huA.trans huB]) (sq_nonneg A)
    exact hdiv.trans hAB
  calc ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ ≤ 2 * ‖u - v‖ / ‖u‖ := h1
    _ = (2 / ‖u‖) * ‖u - v‖ := by ring
    _ ≤ (2 * B / A ^ 2) * ‖u - v‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)

/-- Lower norm bound `√A ≤ ‖φ i‖` for an `(A, B)`-Riesz sequence. -/
theorem rieszSequence_sqrt_le_norm {φ : ι → H} {A B : ℝ}
    (hr : InnerProductSpace.IsRieszSequence ℝ φ A B) (i : ι) : √A ≤ ‖φ i‖ := by
  classical
  have h := hr.le_norm_sum_sq {i} (fun _ ↦ 1)
  simp only [Finset.sum_singleton, norm_one, one_pow, mul_one, one_smul] at h
  rw [← Real.sqrt_sq (norm_nonneg (φ i))]
  exact Real.sqrt_le_sqrt h

/-- For any `(A, B)`-Riesz sequence `φ` and `ε > 0`, there exists `δ > 0` (depending only on `A`
and `ε`) such that every family `ψ : ι → H` satisfying `∑' i, ‖φ i - ψ i‖ ≤ δ` has `ψ i ≠ 0`
everywhere and `∑' i, ‖φ i/‖φ i‖ - ψ i/‖ψ i‖‖ ≤ ε`. -/
theorem tsum_norm_inv_smul_sub_le_of_rieszSequence {φ : ι → H} {A B ε : ℝ}
    (hr : InnerProductSpace.IsRieszSequence ℝ φ A B) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < √A ∧
      ∀ ψ : ι → H, Summable (fun i ↦ ‖φ i - ψ i‖) → (∑' i, ‖φ i - ψ i‖) ≤ δ →
        (∀ i, ψ i ≠ 0) ∧ Summable (fun i ↦ ‖‖φ i‖⁻¹ • φ i - ‖ψ i‖⁻¹ • ψ i‖) ∧
          (∑' i, ‖‖φ i‖⁻¹ • φ i - ‖ψ i‖⁻¹ • ψ i‖) ≤ ε := by
  obtain ⟨hA, _, _⟩ := InnerProductSpace.isRieszSequence_iff.mp hr
  have hsA : 0 < √A := Real.sqrt_pos.mpr hA
  refine ⟨min (√A / 2) (ε * √A / 2), lt_min (by positivity) (by positivity),
    (min_le_left _ _).trans_lt (by linarith), fun ψ hsum hle ↦ ?_⟩
  have hterm_le : ∀ i, ‖φ i - ψ i‖ ≤ √A / 2 := fun i ↦
    (hsum.le_tsum i fun _ _ ↦ norm_nonneg _).trans (hle.trans (min_le_left _ _))
  have hψ_ne : ∀ i, ψ i ≠ 0 := fun i ↦ by
    have hiA : √A ≤ ‖φ i‖ := rieszSequence_sqrt_le_norm hr i
    have htri : ‖φ i‖ ≤ ‖φ i - ψ i‖ + ‖ψ i‖ := by
      simpa using norm_add_le (φ i - ψ i) (ψ i)
    have hpos : 0 < ‖ψ i‖ := by linarith [hterm_le i]
    exact norm_ne_zero_iff.mp hpos.ne'
  have hφ_ne : ∀ i, φ i ≠ 0 := fun i ↦
    norm_ne_zero_iff.mp (hsA.trans_le (rieszSequence_sqrt_le_norm hr i)).ne'
  have hpt : ∀ i, ‖‖φ i‖⁻¹ • φ i - ‖ψ i‖⁻¹ • ψ i‖ ≤ (2 / √A) * ‖φ i - ψ i‖ := fun i ↦ by
    have h1 := norm_inv_smul_sub_inv_smul_le (hφ_ne i) (hψ_ne i)
    have h2 : 2 * ‖φ i - ψ i‖ / ‖φ i‖ ≤ 2 * ‖φ i - ψ i‖ / √A :=
      div_le_div_of_nonneg_left (by positivity) hsA (rieszSequence_sqrt_le_norm hr i)
    exact h1.trans (h2.trans_eq (by ring))
  have hsum_norm : Summable (fun i ↦ ‖‖φ i‖⁻¹ • φ i - ‖ψ i‖⁻¹ • ψ i‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt (hsum.mul_left (2 / √A))
  have htsum_le : (∑' i, ‖‖φ i‖⁻¹ • φ i - ‖ψ i‖⁻¹ • ψ i‖) ≤ ε := by
    calc (∑' i, ‖‖φ i‖⁻¹ • φ i - ‖ψ i‖⁻¹ • ψ i‖)
        ≤ ∑' i, (2 / √A) * ‖φ i - ψ i‖ := hsum_norm.tsum_le_tsum hpt (hsum.mul_left _)
      _ = (2 / √A) * ∑' i, ‖φ i - ψ i‖ := tsum_mul_left
      _ ≤ (2 / √A) * (ε * √A / 2) :=
          mul_le_mul_of_nonneg_left (hle.trans (min_le_right _ _)) (by positivity)
      _ = ε := by field_simp [hsA.ne']
  exact ⟨hψ_ne, hsum_norm, htsum_le⟩

/-- For any `(A, B)`-Riesz basis `φ : ι → H` and `ε > 0`, there exists `δ > 0` (`δ < √A`) such
that every family `ψ : ι → H` satisfying `∑' i, ‖φ i - ψ i‖ ≤ δ` has `ψ i ≠ 0` everywhere and
`∑' i, ‖φ i / ‖φ i‖ - ψ i / ‖ψ i‖‖ ≤ ε`. -/
theorem tsum_norm_inv_smul_sub_le_of_rieszBasis {φ : ι → H} {A B ε : ℝ}
    (hφ : InnerProductSpace.IsRieszBasis ℝ φ A B) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < √A ∧
      ∀ ψ : ι → H, Summable (fun i ↦ ‖φ i - ψ i‖) → (∑' i, ‖φ i - ψ i‖) ≤ δ →
        (∀ i, ψ i ≠ 0) ∧ Summable (fun i ↦ ‖‖φ i‖⁻¹ • φ i - ‖ψ i‖⁻¹ • ψ i‖) ∧
          (∑' i, ‖‖φ i‖⁻¹ • φ i - ‖ψ i‖⁻¹ • ψ i‖) ≤ ε :=
  tsum_norm_inv_smul_sub_le_of_rieszSequence (InnerProductSpace.isRieszBasis_iff.mp hφ).1 hε

end UnitNormPerturbation

/-! ### Paley–Wiener Riesz-basis perturbation stability -/

section RieszPerturbation

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma isRieszBasis_mono {φ : ι → H} {A B A' B' : ℝ}
    (hb : InnerProductSpace.IsRieszBasis ℝ φ A B) (hA' : 0 < A') (hAA' : A' ≤ A) (hBB' : B ≤ B') :
    InnerProductSpace.IsRieszBasis ℝ φ A' B' := by
  rw [InnerProductSpace.isRieszBasis_iff] at hb ⊢
  refine ⟨?_, hb.2⟩
  rw [InnerProductSpace.isRieszSequence_iff] at hb ⊢
  refine ⟨hA', (hAA'.trans hb.1.2.1).trans hBB', fun c ↦ ?_⟩
  obtain ⟨hlow, hhigh⟩ := hb.1.2.2 c
  refine ⟨(mul_le_mul_of_nonneg_right hAA' (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans
    hlow, hhigh.trans (mul_le_mul_of_nonneg_right hBB' (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))⟩

private lemma isBesselFamily_of_summable_norm_sq {d : ι → H} (hd : Summable (fun i ↦ ‖d i‖ ^ 2)) :
    InnerProductSpace.IsBesselFamily ℝ d (∑' i, ‖d i‖ ^ 2) := by
  refine InnerProductSpace.isBesselFamily_iff.mpr
    ⟨tsum_nonneg fun _ ↦ sq_nonneg _, fun x ↦ ?_⟩
  have hpt : ∀ i, ‖⟪d i, x⟫_ℝ‖ ^ 2 ≤ ‖d i‖ ^ 2 * ‖x‖ ^ 2 := fun i ↦ by
    calc ‖⟪d i, x⟫_ℝ‖ ^ 2 ≤ (‖d i‖ * ‖x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (d i) x) 2
      _ = ‖d i‖ ^ 2 * ‖x‖ ^ 2 := mul_pow _ _ 2
  have hsum : Summable (fun i ↦ ‖⟪d i, x⟫_ℝ‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt (hd.mul_right (‖x‖ ^ 2))
  refine ⟨hsum, ?_⟩
  calc (∑' i, ‖⟪d i, x⟫_ℝ‖ ^ 2) ≤ ∑' i, ‖d i‖ ^ 2 * ‖x‖ ^ 2 :=
        hsum.tsum_le_tsum hpt (hd.mul_right (‖x‖ ^ 2))
    _ = (∑' i, ‖d i‖ ^ 2) * ‖x‖ ^ 2 := tsum_mul_right

private lemma tsum_sq_le_tsum_sq_of_nonneg {a : ι → ℝ} (ha0 : ∀ i, 0 ≤ a i) (ha : Summable a) :
    Summable (fun i ↦ a i ^ 2) ∧ (∑' i, a i ^ 2) ≤ (∑' i, a i) ^ 2 := by
  have hpt : ∀ i, a i ^ 2 ≤ (∑' j, a j) * a i := fun i ↦ by
    have hle : a i ≤ ∑' j, a j := ha.le_tsum i fun j _ ↦ ha0 j
    calc a i ^ 2 = a i * a i := sq (a i)
      _ ≤ (∑' j, a j) * a i := mul_le_mul_of_nonneg_right hle (ha0 i)
  have hsum : Summable (fun i ↦ a i ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt (ha.mul_left _)
  refine ⟨hsum, ?_⟩
  calc (∑' i, a i ^ 2) ≤ ∑' i, (∑' j, a j) * a i :=
        hsum.tsum_le_tsum hpt (ha.mul_left _)
    _ = (∑' j, a j) * ∑' i, a i := tsum_mul_left
    _ = (∑' i, a i) ^ 2 := (sq _).symm

private lemma dense_span_lp_single {ι : Type*}
    (f : ι → lp (fun _ : ι ↦ ℝ) 2)
    (hf : ∀ i, f i i = 1 ∧ ∀ k ≠ i, f i k = 0) :
    Dense (Submodule.span ℝ (Set.range f) : Set (lp (fun _ : ι ↦ ℝ) 2)) := by
  classical
  rw [Metric.dense_iff]
  intro c ε hε
  have hhas : HasSum (fun i : ι ↦ lp.single 2 i (c i)) c :=
    lp.hasSum_single (E := fun _ : ι ↦ ℝ) (p := 2) (by norm_num) c
  rw [HasSum, Metric.tendsto_nhds] at hhas
  obtain ⟨s, hs⟩ := (hhas ε hε).exists
  refine ⟨∑ i ∈ s, lp.single 2 i (c i), hs, Submodule.sum_mem _ fun i _ ↦ ?_⟩
  have hsingle : lp.single 2 i (c i) = c i • f i := by
    ext k
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply]
    by_cases hki : k = i
    · subst hki; simp [(hf k).1]
    · simp [hki, (hf i).2 k hki]
  rw [hsingle]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private lemma orthonormal_lp_single :
    Orthonormal ℝ (fun n : ℕ ↦ (lp.single 2 n (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)) :=
  ⟨fun n ↦ by
    have h2 : (0 : ℝ≥0∞) < 2 := by norm_num
    rw [lp.norm_single h2]
    norm_num,
   fun m n hmn ↦ by
    dsimp only
    rw [lp.inner_single_right]
    simp [lp.single_apply, hmn.symm]⟩

/-- Canonical orthonormal Hilbert basis `{e_n}_{n : ℕ}` of `lp (fun _ : ℕ ↦ ℝ) 2`. -/
noncomputable def stdHilbertBasisLp : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
  HilbertBasis.mk orthonormal_lp_single
    (Submodule.dense_iff_topologicalClosure_eq_top.mp
      (dense_span_lp_single _ fun i ↦ ⟨by simp [lp.single_apply],
        fun k hki ↦ by simp [lp.single_apply, hki]⟩)).ge

/-- Evaluation of `stdHilbertBasisLp` at index `n : ℕ`. -/
@[simp, grind =]
theorem stdHilbertBasisLp_apply (n : ℕ) :
    (stdHilbertBasisLp n : lp (fun _ : ℕ ↦ ℝ) 2) = lp.single 2 n (1 : ℝ) :=
  congrFun (HilbertBasis.coe_mk orthonormal_lp_single _) n

section CompleteHilbertPerturbation

variable [CompleteSpace H]

/-- Synthesis isomorphism `lp (fun _ : ι ↦ ℝ) 2 ≃L[ℝ] H` of an `(A, B)`-Riesz basis `φ`, sending
each standard basis vector to `φ i`, with `‖T‖ ≤ √B` and `‖T⁻¹‖ ≤ (√A)⁻¹`. -/
noncomputable def rieszBasisSynthesisEquiv {φ : ι → H} {A B : ℝ}
    (hb : InnerProductSpace.IsRieszBasis ℝ φ A B) :
    lp (fun _ : ι ↦ ℝ) 2 ≃L[ℝ] H := by
  obtain ⟨hseq, hdense_span⟩ := InnerProductSpace.isRieszBasis_iff.mp hb
  obtain ⟨hA, _, _⟩ := InnerProductSpace.isRieszSequence_iff.mp hseq
  let T₀ : lp (fun _ : ι ↦ ℝ) 2 →L[ℝ] H := hseq.isBesselFamily.synthesisCLM
  have hsA : 0 < √A := Real.sqrt_pos.mpr hA
  let cA : ℝ≥0 := ⟨√A, Real.sqrt_nonneg A⟩
  have hcA_pos : (0 : ℝ) < (cA : ℝ) := hsA
  have hanti : AntilipschitzWith cA⁻¹ T₀ := T₀.antilipschitz_of_bound fun c ↦ by
    rw [NNReal.coe_inv]
    refine (le_inv_mul_iff₀ hcA_pos).mpr ?_
    change √A * ‖c‖ ≤ ‖T₀ c‖
    rw [← Real.sqrt_sq (norm_nonneg (T₀ c)), ← Real.sqrt_sq (norm_nonneg c),
      ← Real.sqrt_mul hA.le]
    exact Real.sqrt_le_sqrt (hseq.le_norm_synthesisCLM_sq c)
  have hdense : T₀.range.topologicalClosure = ⊤ := by
    rw [eq_top_iff, ← Submodule.dense_iff_topologicalClosure_eq_top.mp hdense_span]
    refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    classical
    exact ⟨lp.single 2 i (1 : ℝ), by simp [T₀]⟩
  have hbij := (T₀.bijective_iff_dense_range_and_antilipschitz.mpr ⟨hdense, _, hanti⟩)
  exact ContinuousLinearEquiv.ofBijective T₀
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)

/-- Coercion of `rieszBasisSynthesisEquiv` to a continuous linear map is `synthesisCLM`. -/
@[simp]
theorem coe_rieszBasisSynthesisEquiv {φ : ι → H} {A B : ℝ}
    (hb : InnerProductSpace.IsRieszBasis ℝ φ A B) :
    (rieszBasisSynthesisEquiv hb : lp (fun _ : ι ↦ ℝ) 2 →L[ℝ] H) =
      (InnerProductSpace.isRieszBasis_iff.mp hb).1.isBesselFamily.synthesisCLM := by
  ext c; rfl

/-- Pointwise evaluation of `rieszBasisSynthesisEquiv` agrees with `synthesisCLM`. -/
@[simp, grind =]
theorem rieszBasisSynthesisEquiv_apply {φ : ι → H} {A B : ℝ}
    (hb : InnerProductSpace.IsRieszBasis ℝ φ A B) (c : lp (fun _ : ι ↦ ℝ) 2) :
    rieszBasisSynthesisEquiv hb c =
      (InnerProductSpace.isRieszBasis_iff.mp hb).1.isBesselFamily.synthesisCLM c := by rfl

/-- Operator norm bound `‖(rieszBasisSynthesisEquiv hb).symm‖ ≤ (√A)⁻¹`. -/
theorem norm_rieszBasisSynthesisEquiv_symm_le {φ : ι → H} {A B : ℝ}
    (hb : InnerProductSpace.IsRieszBasis ℝ φ A B) :
    ‖((rieszBasisSynthesisEquiv hb).symm : H →L[ℝ] lp (fun _ : ι ↦ ℝ) 2)‖ ≤ (√A)⁻¹ := by
  obtain ⟨hseq, _⟩ := InnerProductSpace.isRieszBasis_iff.mp hb
  obtain ⟨hA, _, _⟩ := InnerProductSpace.isRieszSequence_iff.mp hseq
  have hsA : 0 < √A := Real.sqrt_pos.mpr hA
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hsA.le) fun y ↦ ?_
  set c := (rieszBasisSynthesisEquiv hb).symm y
  have hT : rieszBasisSynthesisEquiv hb c = y :=
    (rieszBasisSynthesisEquiv hb).apply_symm_apply y
  have hlow : √A * ‖c‖ ≤ ‖y‖ := by
    rw [← hT, ← Real.sqrt_sq (norm_nonneg c),
      ← Real.sqrt_sq (norm_nonneg (rieszBasisSynthesisEquiv hb c)), ← Real.sqrt_mul hA.le]
    exact Real.sqrt_le_sqrt (hseq.le_norm_synthesisCLM_sq c)
  exact (le_inv_mul_iff₀ hsA).mpr hlow

/-- If `φ : ι → H` is an `(A, B)`-Riesz basis of a real Hilbert space `H` and `ψ : ι → H` satisfies
`M := ∑' i, ‖φ i - ψ i‖ ^ 2 < A`, then `ψ` is a `((√A - √M) ^ 2, (√B + √M) ^ 2)`-Riesz basis. -/
theorem isRieszBasis_of_tsum_norm_sub_sq_lt {φ ψ : ι → H} {A B : ℝ}
    (hb : InnerProductSpace.IsRieszBasis ℝ φ A B)
    (hsum : Summable (fun i ↦ ‖φ i - ψ i‖ ^ 2))
    (hlt : (∑' i, ‖φ i - ψ i‖ ^ 2) < A) :
    InnerProductSpace.IsRieszBasis ℝ ψ
      ((√A - √(∑' i, ‖φ i - ψ i‖ ^ 2)) ^ 2)
      ((√B + √(∑' i, ‖φ i - ψ i‖ ^ 2)) ^ 2) := by
  classical
  obtain ⟨hseq_φ, _⟩ := InnerProductSpace.isRieszBasis_iff.mp hb
  obtain ⟨hA, hAB, _⟩ := InnerProductSpace.isRieszSequence_iff.mp hseq_φ
  set M : ℝ := ∑' i, ‖φ i - ψ i‖ ^ 2
  have hM_nonneg : 0 ≤ M := tsum_nonneg fun _ ↦ sq_nonneg _
  have hsA : 0 < √A := Real.sqrt_pos.mpr hA
  have hsM_lt : √M < √A := Real.sqrt_lt_sqrt hM_nonneg hlt
  have hsA_le_B : √A ≤ √B := Real.sqrt_le_sqrt hAB
  have hA' : 0 < (√A - √M) ^ 2 := sq_pos_of_pos (sub_pos.mpr hsM_lt)
  have hAB' : (√A - √M) ^ 2 ≤ (√B + √M) ^ 2 := by
    have h1 : 0 ≤ √A - √M := sub_nonneg.mpr hsM_lt.le
    have h2 : √A - √M ≤ √B + √M := by linarith [Real.sqrt_nonneg M]
    exact pow_le_pow_left₀ h1 h2 2
  let T := rieszBasisSynthesisEquiv hb
  let hd_bes := isBesselFamily_of_summable_norm_sq hsum
  let Δ : lp (fun _ : ι ↦ ℝ) 2 →L[ℝ] H := hd_bes.synthesisCLM
  have hΔ_norm : ‖Δ‖ ≤ √M := hd_bes.norm_synthesisCLM_le
  let R : lp (fun _ : ι ↦ ℝ) 2 →L[ℝ] lp (fun _ : ι ↦ ℝ) 2 :=
    (T.symm : H →L[ℝ] lp (fun _ : ι ↦ ℝ) 2).comp Δ
  have hR_lt : ‖R‖ < 1 := by
    calc ‖R‖ ≤ ‖(T.symm : H →L[ℝ] lp (fun _ : ι ↦ ℝ) 2)‖ * ‖Δ‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (√A)⁻¹ * √M := mul_le_mul (norm_rieszBasisSynthesisEquiv_symm_le hb) hΔ_norm
          (norm_nonneg _) (inv_nonneg.mpr hsA.le)
      _ < (√A)⁻¹ * √A := mul_lt_mul_of_pos_left hsM_lt (inv_pos.mpr hsA)
      _ = 1 := inv_mul_cancel₀ hsA.ne'
  let V : lp (fun _ : ι ↦ ℝ) 2 ≃L[ℝ] lp (fun _ : ι ↦ ℝ) 2 :=
    ContinuousLinearEquiv.unitsEquiv ℝ (lp (fun _ : ι ↦ ℝ) 2) (Units.oneSub R hR_lt)
  let U : lp (fun _ : ι ↦ ℝ) 2 ≃L[ℝ] H := V.trans T
  have hU_apply : ∀ c : lp (fun _ : ι ↦ ℝ) 2, U c = T c - Δ c := fun c ↦ by
    have hVc : V c = c - R c := by
      change ((Units.oneSub R hR_lt : (lp (fun _ : ι ↦ ℝ) 2 →L[ℝ] lp (fun _ : ι ↦ ℝ) 2)ˣ) :
        lp (fun _ : ι ↦ ℝ) 2 →L[ℝ] lp (fun _ : ι ↦ ℝ) 2) c = c - R c
      simp [Units.oneSub]
    calc U c = T (V c) := rfl
      _ = T (c - R c) := by rw [hVc]
      _ = T c - T (T.symm (Δ c)) := by simp [R]
      _ = T c - Δ c := by rw [T.apply_symm_apply]
  have hU_single : ∀ i : ι, U (lp.single 2 i (1 : ℝ)) = ψ i := fun i ↦ by
    rw [hU_apply]
    simp [T, Δ, InnerProductSpace.IsBesselFamily.synthesisCLM_single]
  have hseq : InnerProductSpace.IsRieszSequence ℝ ψ ((√A - √M) ^ 2) ((√B + √M) ^ 2) := by
    refine InnerProductSpace.isRieszSequence_iff_finset.mpr ⟨hA', hAB', fun s c ↦ ?_⟩
    let v : lp (fun _ : ι ↦ ℝ) 2 := ∑ i ∈ s, lp.single 2 i (c i)
    have hv_norm : ‖v‖ ^ 2 = ∑ i ∈ s, ‖c i‖ ^ 2 := by
      have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
      have hn := lp.norm_sum_single (E := fun _ : ι ↦ ℝ) (p := 2) (by rw [h2]; positivity) c s
      rw [h2] at hn
      simpa [v, Real.rpow_two] using hn
    have hUv : U v = ∑ i ∈ s, c i • ψ i := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsng : lp.single 2 i (c i) = c i • (lp.single 2 i (1 : ℝ) : lp (fun _ : ι ↦ ℝ) 2) := by
        ext k
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply]
        by_cases hki : k = i
        · subst hki; simp
        · simp [hki]
      rw [hsng, map_smul, hU_single]
    have hT_low : √A * ‖v‖ ≤ ‖T v‖ := by
      rw [← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_sq (norm_nonneg (T v)),
        ← Real.sqrt_mul hA.le]
      exact Real.sqrt_le_sqrt (hseq_φ.le_norm_synthesisCLM_sq v)
    have hT_high : ‖T v‖ ≤ √B * ‖v‖ := by
      have hle : ‖(T : lp (fun _ : ι ↦ ℝ) 2 →L[ℝ] H)‖ ≤ √B := by
        simpa [T] using hseq_φ.isBesselFamily.norm_synthesisCLM_le
      exact ((T : lp (fun _ : ι ↦ ℝ) 2 →L[ℝ] H).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right hle (norm_nonneg v))
    have hΔ_high : ‖Δ v‖ ≤ √M * ‖v‖ :=
      (Δ.le_opNorm v).trans (mul_le_mul_of_nonneg_right hΔ_norm (norm_nonneg v))
    have hU_low : (√A - √M) * ‖v‖ ≤ ‖U v‖ := by
      rw [hU_apply]
      have htri : ‖T v‖ ≤ ‖T v - Δ v‖ + ‖Δ v‖ := by
        simpa using norm_add_le (T v - Δ v) (Δ v)
      linarith
    have hU_high : ‖U v‖ ≤ (√B + √M) * ‖v‖ := by
      rw [hU_apply]
      exact (norm_sub_le (T v) (Δ v)).trans (by linarith)
    rw [← hv_norm, ← hUv]
    refine ⟨?_, ?_⟩
    · calc (√A - √M) ^ 2 * ‖v‖ ^ 2 = ((√A - √M) * ‖v‖) ^ 2 := by ring
        _ ≤ ‖U v‖ ^ 2 := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hsM_lt.le) (norm_nonneg _))
            hU_low 2
    · calc ‖U v‖ ^ 2 ≤ ((√B + √M) * ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hU_high 2
        _ = (√B + √M) ^ 2 * ‖v‖ ^ 2 := by ring
  refine InnerProductSpace.isRieszBasis_iff.mpr ⟨hseq, ?_⟩
  rw [Metric.dense_iff]
  intro y ε hε
  have hdense_lp := Metric.dense_iff.mp
    (dense_span_lp_single (fun i : ι ↦ (lp.single 2 i (1 : ℝ) : lp (fun _ : ι ↦ ℝ) 2))
      fun i ↦ ⟨by simp [lp.single_apply], fun k hki ↦ by simp [lp.single_apply, hki]⟩)
  have hU_pos : 0 < ‖(U : lp (fun _ : ι ↦ ℝ) 2 →L[ℝ] H)‖ + 1 := by positivity
  obtain ⟨v, hv_dist, hv_mem⟩ :=
    hdense_lp (U.symm y) (ε / (‖(U : lp (fun _ : ι ↦ ℝ) 2 →L[ℝ] H)‖ + 1)) (div_pos hε hU_pos)
  refine ⟨U v, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm] at hv_dist ⊢
    calc ‖U v - y‖ = ‖U (v - U.symm y)‖ := by rw [map_sub, U.apply_symm_apply]
      _ ≤ ‖(U : lp (fun _ : ι ↦ ℝ) 2 →L[ℝ] H)‖ * ‖v - U.symm y‖ :=
          (U : lp (fun _ : ι ↦ ℝ) 2 →L[ℝ] H).le_opNorm _
      _ < (‖(U : lp (fun _ : ι ↦ ℝ) 2 →L[ℝ] H)‖ + 1) *
            (ε / (‖(U : lp (fun _ : ι ↦ ℝ) 2 →L[ℝ] H)‖ + 1)) := by
          have h1 : ‖(U : lp (fun _ : ι ↦ ℝ) 2 →L[ℝ] H)‖ * ‖v - U.symm y‖ ≤
              (‖(U : lp (fun _ : ι ↦ ℝ) 2 →L[ℝ] H)‖ + 1) * ‖v - U.symm y‖ :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
          exact h1.trans_lt (mul_lt_mul_of_pos_left hv_dist hU_pos)
      _ = ε := mul_div_cancel₀ ε hU_pos.ne'
  · refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
      (fun c a _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha) hv_mem
    rintro _ ⟨i, rfl⟩
    rw [hU_single i]
    exact Submodule.subset_span ⟨i, rfl⟩

/-- `ℓ¹`-perturbation corollary of Paley–Wiener Riesz-basis stability:
if `∑' i, ‖φ i - ψ i‖ < √A`, then `ψ` is a
`((√A - ∑' i, ‖φ i - ψ i‖) ^ 2, (√B + ∑' i, ‖φ i - ψ i‖) ^ 2)`-Riesz basis. -/
theorem isRieszBasis_of_tsum_norm_sub_lt {φ ψ : ι → H} {A B : ℝ}
    (hb : InnerProductSpace.IsRieszBasis ℝ φ A B)
    (hsum : Summable (fun i ↦ ‖φ i - ψ i‖))
    (hlt : (∑' i, ‖φ i - ψ i‖) < √A) :
    InnerProductSpace.IsRieszBasis ℝ ψ
      ((√A - ∑' i, ‖φ i - ψ i‖) ^ 2) ((√B + ∑' i, ‖φ i - ψ i‖) ^ 2) := by
  obtain ⟨hseq_φ, _⟩ := InnerProductSpace.isRieszBasis_iff.mp hb
  obtain ⟨hA, _, _⟩ := InnerProductSpace.isRieszSequence_iff.mp hseq_φ
  set r : ℝ := ∑' i, ‖φ i - ψ i‖
  have hr_nonneg : 0 ≤ r := tsum_nonneg fun _ ↦ norm_nonneg _
  obtain ⟨hsum2, hle2⟩ := tsum_sq_le_tsum_sq_of_nonneg (fun _ ↦ norm_nonneg _) hsum
  have hlt2 : (∑' i, ‖φ i - ψ i‖ ^ 2) < A := by
    calc (∑' i, ‖φ i - ψ i‖ ^ 2) ≤ r ^ 2 := hle2
      _ < (√A) ^ 2 := pow_lt_pow_left₀ hlt hr_nonneg (by norm_num)
      _ = A := Real.sq_sqrt hA.le
  have hb2 := isRieszBasis_of_tsum_norm_sub_sq_lt hb hsum2 hlt2
  have hs2_le : √(∑' i, ‖φ i - ψ i‖ ^ 2) ≤ r := by
    rw [← Real.sqrt_sq hr_nonneg]
    exact Real.sqrt_le_sqrt hle2
  have hA' : 0 < (√A - r) ^ 2 := sq_pos_of_pos (sub_pos.mpr hlt)
  have hAA' : (√A - r) ^ 2 ≤ (√A - √(∑' i, ‖φ i - ψ i‖ ^ 2)) ^ 2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr hlt.le) (by linarith) 2
  have hBB' : (√B + √(∑' i, ‖φ i - ψ i‖ ^ 2)) ^ 2 ≤ (√B + r) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  exact isRieszBasis_mono hb2 hA' hAA' hBB'

end CompleteHilbertPerturbation

end RieszPerturbation

/-! ### Non-density of norm-retrieving sequences in `ℓ²` -/

section InfiniteNonDensity

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma norm_sub_eq_sqrt_two_iff_inner_eq_zero {x y : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖x - y‖ = √2 ↔ ⟪x, y⟫_ℝ = 0 := by
  have hsq : ‖x - y‖ ^ 2 = 2 - 2 * ⟪x, y⟫_ℝ := by
    rw [norm_sub_sq_real, hx, hy]
    ring
  constructor
  · intro h
    have h2 : ‖x - y‖ ^ 2 = 2 := by rw [h, Real.sq_sqrt (by norm_num)]
    linarith
  · intro horth
    have h2 : ‖x - y‖ ^ 2 = 2 := by linarith
    have hpos : 0 ≤ ‖x - y‖ := norm_nonneg _
    rw [← Real.sqrt_sq hpos, h2]

/-- Around any non-orthogonal Riesz basis `φ` of a real Hilbert space `H`, there is an explicit
`δ > 0` such that every `ψ` within `δ` in the `ℓ¹` or `ℓ²` perturbation metric is a Riesz basis
that fails norm retrieval. -/
theorem exists_ball_not_doesNormRetrieval_of_nonOrthogonal_rieszBasis [CompleteSpace H]
    {φ : ι → H} {A B : ℝ} (hb : InnerProductSpace.IsRieszBasis ℝ φ A B)
    (hnon : ¬ Pairwise fun i j ↦ ⟪φ i, φ j⟫_ℝ = 0) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ ψ : ι → H, Summable (fun k ↦ ‖φ k - ψ k‖) → (∑' k, ‖φ k - ψ k‖) ≤ δ →
        (∃ A' B', InnerProductSpace.IsRieszBasis ℝ ψ A' B') ∧ ¬ DoesNormRetrieval ψ) ∧
      (∀ ψ : ι → H, Summable (fun k ↦ ‖φ k - ψ k‖ ^ 2) → (∑' k, ‖φ k - ψ k‖ ^ 2) ≤ δ ^ 2 →
        (∃ A' B', InnerProductSpace.IsRieszBasis ℝ ψ A' B') ∧ ¬ DoesNormRetrieval ψ) := by
  simp only [Pairwise, not_forall] at hnon
  obtain ⟨i, j, hij, hinner⟩ := hnon
  obtain ⟨hseq, _⟩ := InnerProductSpace.isRieszBasis_iff.mp hb
  obtain ⟨hA, _, _⟩ := InnerProductSpace.isRieszSequence_iff.mp hseq
  have hsA : 0 < √A := Real.sqrt_pos.mpr hA
  have hφ_ne : ∀ k, φ k ≠ 0 := fun k ↦
    norm_ne_zero_iff.mp (hsA.trans_le (rieszSequence_sqrt_le_norm hseq k)).ne'
  let ui : H := ‖φ i‖⁻¹ • φ i
  let uj : H := ‖φ j‖⁻¹ • φ j
  have hui_norm : ‖ui‖ = 1 := norm_smul_inv_norm (hφ_ne i)
  have huj_norm : ‖uj‖ = 1 := norm_smul_inv_norm (hφ_ne j)
  have hu_inner : ⟪ui, uj⟫_ℝ ≠ 0 := by
    dsimp only [ui, uj]
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (hφ_ne i)))
      (mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (hφ_ne j))) hinner)
  have hdist_ne : ‖ui - uj‖ ≠ √2 := by
    intro heq
    exact hu_inner ((norm_sub_eq_sqrt_two_iff_inner_eq_zero hui_norm huj_norm).mp heq)
  set η : ℝ := |‖ui - uj‖ - √2|
  have hη : 0 < η := abs_pos.mpr (sub_ne_zero.mpr hdist_ne)
  set ε : ℝ := η / 3
  have hε_eq : ε = η / 3 := rfl
  have hε : 0 < ε := by positivity
  set δ : ℝ := min (√A / 2) (ε * √A / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_lt_sqrtA : δ < √A := (min_le_left _ _).trans_lt (by linarith)
  have hL2 : ∀ ψ : ι → H, Summable (fun k ↦ ‖φ k - ψ k‖ ^ 2) →
      (∑' k, ‖φ k - ψ k‖ ^ 2) ≤ δ ^ 2 →
      (∃ A' B', InnerProductSpace.IsRieszBasis ℝ ψ A' B') ∧ ¬ DoesNormRetrieval ψ := by
    intro ψ hsum2 hle2
    have hlt_A : (∑' k, ‖φ k - ψ k‖ ^ 2) < A := by
      have hsq : δ ^ 2 < (√A) ^ 2 := pow_lt_pow_left₀ hδ_lt_sqrtA hδ.le (by norm_num)
      rw [Real.sq_sqrt hA.le] at hsq
      exact hle2.trans_lt hsq
    have hψ_rb := isRieszBasis_of_tsum_norm_sub_sq_lt hb hsum2 hlt_A
    refine ⟨⟨_, _, hψ_rb⟩, fun hnr ↦ ?_⟩
    have horth := pairwise_inner_eq_zero_of_isRieszBasis_of_doesNormRetrieval hψ_rb hnr
    have hterm_le : ∀ k, ‖φ k - ψ k‖ ≤ δ := fun k ↦ by
      have hk : ‖φ k - ψ k‖ ^ 2 ≤ δ ^ 2 :=
        (hsum2.le_tsum k fun _ _ ↦ sq_nonneg _).trans hle2
      exact (sq_le_sq₀ (norm_nonneg _) hδ.le).mp hk
    have hψ_ne : ∀ k, ψ k ≠ 0 := fun k ↦ by
      have htri : ‖φ k‖ ≤ ‖φ k - ψ k‖ + ‖ψ k‖ := by
        simpa using norm_add_le (φ k - ψ k) (ψ k)
      have hle_half : ‖φ k - ψ k‖ ≤ √A / 2 := (hterm_le k).trans (min_le_left _ _)
      have hpos : 0 < ‖ψ k‖ := by linarith [rieszSequence_sqrt_le_norm hseq k]
      exact norm_ne_zero_iff.mp hpos.ne'
    have hclose : ∀ k, ‖‖φ k‖⁻¹ • φ k - ‖ψ k‖⁻¹ • ψ k‖ ≤ ε := fun k ↦ by
      have h1 := norm_inv_smul_sub_inv_smul_le (hφ_ne k) (hψ_ne k)
      have h2 : 2 * ‖φ k - ψ k‖ / ‖φ k‖ ≤ 2 * δ / √A :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (hterm_le k) (by norm_num))
          hsA (rieszSequence_sqrt_le_norm hseq k)
      have h3 : 2 * δ / √A ≤ ε := by
        have hle_eps : δ ≤ ε * √A / 2 := min_le_right _ _
        calc 2 * δ / √A ≤ 2 * (ε * √A / 2) / √A :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle_eps (by norm_num)) hsA.le
          _ = ε := by field_simp [hsA.ne']
      exact h1.trans (h2.trans h3)
    let vi : H := ‖ψ i‖⁻¹ • ψ i
    let vj : H := ‖ψ j‖⁻¹ • ψ j
    have hvi_norm : ‖vi‖ = 1 := norm_smul_inv_norm (hψ_ne i)
    have hvj_norm : ‖vj‖ = 1 := norm_smul_inv_norm (hψ_ne j)
    have hv_orth : ⟪vi, vj⟫_ℝ = 0 := by
      simp only [vi, vj, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      rw [horth hij, mul_zero, mul_zero]
    have hv_dist : ‖vi - vj‖ = √2 :=
      (norm_sub_eq_sqrt_two_iff_inner_eq_zero hvi_norm hvj_norm).mpr hv_orth
    have hdiff_le : |‖ui - uj‖ - √2| ≤ ‖ui - vi‖ + ‖uj - vj‖ := by
      rw [← hv_dist]
      calc |‖ui - uj‖ - ‖vi - vj‖|
          ≤ ‖(ui - uj) - (vi - vj)‖ := abs_norm_sub_norm_le _ _
        _ = ‖(ui - vi) - (uj - vj)‖ := by congr 1; abel
        _ ≤ ‖ui - vi‖ + ‖uj - vj‖ := norm_sub_le _ _
    have hcontra : η ≤ 2 * ε := by
      calc η = |‖ui - uj‖ - √2| := rfl
        _ ≤ ‖ui - vi‖ + ‖uj - vj‖ := hdiff_le
        _ ≤ ε + ε := add_le_add (hclose i) (hclose j)
        _ = 2 * ε := by ring
    linarith
  refine ⟨δ, hδ, fun ψ hsum1 hle1 ↦ ?_, hL2⟩
  obtain ⟨hsum2, hle2⟩ := tsum_sq_le_tsum_sq_of_nonneg (fun _ ↦ norm_nonneg _) hsum1
  have hle2_δ : (∑' k, ‖φ k - ψ k‖ ^ 2) ≤ δ ^ 2 :=
    hle2.trans (pow_le_pow_left₀ (tsum_nonneg fun _ ↦ norm_nonneg _) hle1 2)
  exact hL2 ψ hsum2 hle2_δ

/-- Explicit non-orthogonal Riesz basis `φ₀` on `lp (fun _ : ℕ ↦ ℝ) 2`:
`φ₀ 0 = e₀ + (1 / 2) • e₁` and `φ₀ (n + 1) = e_{n + 1}`. -/
noncomputable def nonOrthogonalRieszBasisLp (n : ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  if n = 0 then lp.single 2 0 (1 : ℝ) + (1 / 2 : ℝ) • lp.single 2 1 (1 : ℝ)
  else lp.single 2 n (1 : ℝ)

/-- Definitional equation for `nonOrthogonalRieszBasisLp`. -/
theorem nonOrthogonalRieszBasisLp_def (n : ℕ) :
    nonOrthogonalRieszBasisLp n =
      if n = 0 then lp.single 2 0 (1 : ℝ) + (1 / 2 : ℝ) • lp.single 2 1 (1 : ℝ)
      else lp.single 2 n (1 : ℝ) := by rfl

/-- Evaluation of `nonOrthogonalRieszBasisLp` at `0`. -/
@[simp, grind =]
theorem nonOrthogonalRieszBasisLp_zero :
    nonOrthogonalRieszBasisLp 0 =
      lp.single 2 0 (1 : ℝ) + (1 / 2 : ℝ) • lp.single 2 1 (1 : ℝ) := by rfl

/-- Evaluation of `nonOrthogonalRieszBasisLp` at `n + 1`. -/
@[simp, grind =]
theorem nonOrthogonalRieszBasisLp_succ (n : ℕ) :
    nonOrthogonalRieszBasisLp (n + 1) = lp.single 2 (n + 1) (1 : ℝ) := by rfl

/-- `nonOrthogonalRieszBasisLp` is a `(1 / 4, 9 / 4)`-Riesz basis for `ℓ²(ℕ, ℝ)` and is
non-orthogonal (`⟪φ₀ 0, φ₀ 1⟫_ℝ = 1 / 2`). -/
theorem nonOrthogonalRieszBasisLp_isRieszBasis :
    InnerProductSpace.IsRieszBasis ℝ nonOrthogonalRieszBasisLp (1 / 4) (9 / 4) ∧
      ⟪nonOrthogonalRieszBasisLp 0, nonOrthogonalRieszBasisLp 1⟫_ℝ = 1 / 2 := by
  have hb_std : InnerProductSpace.IsRieszBasis ℝ
      (fun n : ℕ ↦ (stdHilbertBasisLp n : lp (fun _ : ℕ ↦ ℝ) 2)) 1 1 :=
    stdHilbertBasisLp.isRieszBasis
  have hdiff : ∀ n : ℕ,
      (stdHilbertBasisLp n : lp (fun _ : ℕ ↦ ℝ) 2) - nonOrthogonalRieszBasisLp n =
      if n = 0 then -((1 / 2 : ℝ) • lp.single 2 1 (1 : ℝ)) else 0 := fun n ↦ by
    cases n with
    | zero =>
      simp only [stdHilbertBasisLp_apply, nonOrthogonalRieszBasisLp_zero, ↓reduceIte]
      abel
    | succ m =>
      simp only [stdHilbertBasisLp_apply, nonOrthogonalRieszBasisLp_succ, ↓reduceIte,
        Nat.succ_ne_zero]
      exact sub_self _
  have h2 : (0 : ℝ≥0∞) < 2 := by norm_num
  have hterm : ∀ n : ℕ,
      ‖(stdHilbertBasisLp n : lp (fun _ : ℕ ↦ ℝ) 2) - nonOrthogonalRieszBasisLp n‖ ^ 2 =
        if n = 0 then (1 / 4 : ℝ) else 0 := fun n ↦ by
    rw [hdiff n]
    cases n with
    | zero =>
      simp only [↓reduceIte, norm_neg, norm_smul, Real.norm_eq_abs, lp.norm_single h2,
        norm_one, mul_one]
      norm_num
    | succ m => simp
  have hsum : Summable (fun n : ℕ ↦
      ‖(stdHilbertBasisLp n : lp (fun _ : ℕ ↦ ℝ) 2) - nonOrthogonalRieszBasisLp n‖ ^ 2) := by
    rw [funext hterm]
    exact summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
      simp [Finset.mem_singleton.not.mp hn]
  have htsum : (∑' n : ℕ,
      ‖(stdHilbertBasisLp n : lp (fun _ : ℕ ↦ ℝ) 2) - nonOrthogonalRieszBasisLp n‖ ^ 2) =
      1 / 4 := by
    rw [funext hterm, tsum_eq_single 0 (fun n hn ↦ by simp [hn])]
    simp
  have hlt : (∑' n : ℕ,
      ‖(stdHilbertBasisLp n : lp (fun _ : ℕ ↦ ℝ) 2) - nonOrthogonalRieszBasisLp n‖ ^ 2) < 1 := by
    rw [htsum]; norm_num
  have hrb := isRieszBasis_of_tsum_norm_sub_sq_lt hb_std hsum hlt
  rw [htsum] at hrb
  have hA_eq : (√1 - √(1 / 4 : ℝ)) ^ 2 = 1 / 4 := by
    have h4 : √(1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [Real.sqrt_one, h4]
    norm_num
  have hB_eq : (√1 + √(1 / 4 : ℝ)) ^ 2 = 9 / 4 := by
    have h4 : √(1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [Real.sqrt_one, h4]
    norm_num
  rw [hA_eq, hB_eq] at hrb
  refine ⟨hrb, ?_⟩
  rw [nonOrthogonalRieszBasisLp_zero, nonOrthogonalRieszBasisLp_succ, inner_add_left,
    inner_smul_left, RCLike.conj_to_real, lp.inner_single_right, lp.inner_single_right]
  simp

/-- There exists a Riesz basis `φ : ℕ → ℓ²(ℕ, ℝ)` and `δ > 0` such that no sequence `ψ` within `δ`
of `φ` in `ℓ¹` (or `ℓ²`) perturbation distance does norm retrieval; equivalently, `0` is not in
the closure of norm-retrieving perturbations of `φ` in `ℓ¹(ℕ, ℓ²)` or `ℓ²(ℕ, ℓ²)`. -/
theorem not_dense_doesNormRetrieval_lp :
    (∃ φ : ℕ → lp (fun _ : ℕ ↦ ℝ) 2, ∃ δ : ℝ, 0 < δ ∧
      (∀ ψ : ℕ → lp (fun _ : ℕ ↦ ℝ) 2, Summable (fun i ↦ ‖φ i - ψ i‖) →
        (∑' i, ‖φ i - ψ i‖) ≤ δ → ¬ DoesNormRetrieval ψ) ∧
      (∀ ψ : ℕ → lp (fun _ : ℕ ↦ ℝ) 2, Summable (fun i ↦ ‖φ i - ψ i‖ ^ 2) →
        (∑' i, ‖φ i - ψ i‖ ^ 2) ≤ δ ^ 2 → ¬ DoesNormRetrieval ψ)) ∧
    ¬ Dense {c : lp (fun _ : ℕ ↦ lp (fun _ : ℕ ↦ ℝ) 2) 1 |
      DoesNormRetrieval (fun i ↦ nonOrthogonalRieszBasisLp i + c i)} ∧
    ¬ Dense {c : lp (fun _ : ℕ ↦ lp (fun _ : ℕ ↦ ℝ) 2) 2 |
      DoesNormRetrieval (fun i ↦ nonOrthogonalRieszBasisLp i + c i)} := by
  obtain ⟨hrb, hinner⟩ := nonOrthogonalRieszBasisLp_isRieszBasis
  have hnon : ¬ Pairwise fun i j ↦
      ⟪nonOrthogonalRieszBasisLp i, nonOrthogonalRieszBasisLp j⟫_ℝ = 0 := by
    intro hp
    have h0 := hp (show (0 : ℕ) ≠ 1 by omega)
    linarith
  obtain ⟨δ, hδ, hL1, hL2⟩ :=
    exists_ball_not_doesNormRetrieval_of_nonOrthogonal_rieszBasis hrb hnon
  refine ⟨⟨nonOrthogonalRieszBasisLp, δ, hδ,
    fun ψ hs hl ↦ (hL1 ψ hs hl).2, fun ψ hs hl ↦ (hL2 ψ hs hl).2⟩, ?_, ?_⟩
  · intro hd
    obtain ⟨c, hc_ball, hc_nr⟩ :=
      Metric.dense_iff.mp hd 0 δ hδ
    have hc_norm : ‖c‖ < δ := by simpa [dist_zero_right] using hc_ball
    have h1 : ((1 : ℝ≥0∞).toReal : ℝ) = 1 := by norm_num
    have hsum1 : Summable (fun i ↦ ‖(c : ℕ → lp (fun _ : ℕ ↦ ℝ) 2) i‖) := by
      simpa [h1] using (lp.memℓp c).summable (by rw [h1]; norm_num)
    have htsum1 : (∑' i, ‖(c : ℕ → lp (fun _ : ℕ ↦ ℝ) 2) i‖) = ‖c‖ := by
      have hn := lp.norm_rpow_eq_tsum (p := 1) (by rw [h1]; norm_num) c
      simpa [h1] using hn.symm
    have hsub : ∀ i, nonOrthogonalRieszBasisLp i - (nonOrthogonalRieszBasisLp i + c i) =
        -(c i) := fun i ↦ by abel
    have hsum_diff : Summable (fun i ↦ ‖nonOrthogonalRieszBasisLp i -
        (nonOrthogonalRieszBasisLp i + c i)‖) := by
      simpa [hsub, norm_neg] using hsum1
    have htsum_diff : (∑' i, ‖nonOrthogonalRieszBasisLp i -
        (nonOrthogonalRieszBasisLp i + c i)‖) ≤ δ := by
      simpa [hsub, norm_neg, htsum1] using hc_norm.le
    exact (hL1 (fun i ↦ nonOrthogonalRieszBasisLp i + c i) hsum_diff htsum_diff).2 hc_nr
  · intro hd
    obtain ⟨c, hc_ball, hc_nr⟩ :=
      Metric.dense_iff.mp hd 0 δ hδ
    have hc_norm : ‖c‖ < δ := by simpa [dist_zero_right] using hc_ball
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    have hsum2 : Summable (fun i ↦ ‖(c : ℕ → lp (fun _ : ℕ ↦ ℝ) 2) i‖ ^ 2) := by
      simpa [h2, Real.rpow_two] using (lp.memℓp c).summable (by rw [h2]; norm_num)
    have htsum2 : (∑' i, ‖(c : ℕ → lp (fun _ : ℕ ↦ ℝ) 2) i‖ ^ 2) = ‖c‖ ^ 2 := by
      have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; norm_num) c
      simpa [h2, Real.rpow_two] using hn.symm
    have hsub : ∀ i, nonOrthogonalRieszBasisLp i - (nonOrthogonalRieszBasisLp i + c i) =
        -(c i) := fun i ↦ by abel
    have hsum_diff : Summable (fun i ↦ ‖nonOrthogonalRieszBasisLp i -
        (nonOrthogonalRieszBasisLp i + c i)‖ ^ 2) := by
      simpa [hsub, norm_neg] using hsum2
    have htsum_diff : (∑' i, ‖nonOrthogonalRieszBasisLp i -
        (nonOrthogonalRieszBasisLp i + c i)‖ ^ 2) ≤ δ ^ 2 := by
      rw [show (∑' i, ‖nonOrthogonalRieszBasisLp i -
          (nonOrthogonalRieszBasisLp i + c i)‖ ^ 2) = ‖c‖ ^ 2 by
        simpa [hsub, norm_neg] using htsum2]
      exact pow_le_pow_left₀ (norm_nonneg _) hc_norm.le 2
    exact (hL2 (fun i ↦ nonOrthogonalRieszBasisLp i + c i) hsum_diff htsum_diff).2 hc_nr

end InfiniteNonDensity

/-! ### Perturbed orthonormal bases (counterexample, repair, and witness) -/

section Example410

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- If `ε < 1` and `∑' i, ‖x i‖ < ε`, then `{b i + x i}` is a `((1 - ε) ^ 2, (1 + ε) ^ 2)`-Riesz
basis. -/
theorem isRieszBasis_hilbertBasis_add_of_tsum_norm_lt (b : HilbertBasis ι ℝ H)
    {ε : ℝ} (hε1 : ε < 1) {x : ι → H}
    (hsum : Summable (fun i ↦ ‖x i‖)) (hlt : (∑' i, ‖x i‖) < ε) :
    InnerProductSpace.IsRieszBasis ℝ (fun i ↦ b i + x i) ((1 - ε) ^ 2) ((1 + ε) ^ 2) := by
  have hsub : ∀ i, ‖b i - (b i + x i)‖ = ‖x i‖ := fun i ↦ by
    rw [sub_add_cancel_left, norm_neg]
  have hsum_diff : Summable (fun i ↦ ‖b i - (b i + x i)‖) := by
    simpa [hsub] using hsum
  have hlt_diff : (∑' i, ‖b i - (b i + x i)‖) < √1 := by
    rw [Real.sqrt_one]
    simpa [hsub] using hlt.trans hε1
  have hrb := isRieszBasis_of_tsum_norm_sub_lt b.isRieszBasis hsum_diff hlt_diff
  have hr_le : (∑' i, ‖b i - (b i + x i)‖) ≤ ε := by
    simpa [hsub] using hlt.le
  have hA' : 0 < (1 - ε) ^ 2 := sq_pos_of_pos (sub_pos.mpr hε1)
  have hAA' : (1 - ε) ^ 2 ≤ (√1 - ∑' i, ‖b i - (b i + x i)‖) ^ 2 := by
    rw [Real.sqrt_one]
    exact pow_le_pow_left₀ (sub_nonneg.mpr hε1.le) (by linarith) 2
  have hBB' : (√1 + ∑' i, ‖b i - (b i + x i)‖) ^ 2 ≤ (1 + ε) ^ 2 := by
    rw [Real.sqrt_one]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  exact isRieszBasis_mono hrb hA' hAA' hBB'

/-- For any `HilbertBasis ℕ ℝ H` and `0 < ε < 1`, the coordinatewise-nonzero diagonal perturbation
`x i = ((ε / 4) * (1 / 2) ^ i) • b i` satisfies `∀ i, x i ≠ 0` and `∑' i, ‖x i‖ = ε / 2 < ε`,
yields a `((1 - ε) ^ 2, (1 + ε) ^ 2)`-Riesz basis `{b i + x i}`, yet still does norm retrieval. -/
theorem counterexample_example4_10_literal (b : HilbertBasis ℕ ℝ H) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ x : ℕ → H, (∀ i, x i ≠ 0) ∧
      Summable (fun i ↦ ‖x i‖) ∧ (∑' i, ‖x i‖) < ε ∧
      InnerProductSpace.IsRieszBasis ℝ (fun i ↦ b i + x i) ((1 - ε) ^ 2) ((1 + ε) ^ 2) ∧
      DoesNormRetrieval (fun i ↦ b i + x i) := by
  let c : ℕ → ℝ := fun i ↦ (ε / 4) * ((1 : ℝ) / 2) ^ i
  let x : ℕ → H := fun i ↦ c i • b i
  have hc_pos : ∀ i, 0 < c i := fun i ↦ by positivity
  have hnorm_x : (fun i ↦ ‖x i‖) = c := by
    ext i
    rw [norm_smul, Real.norm_of_nonneg (hc_pos i).le, b.orthonormal.norm_eq_one, mul_one]
  have hsum : Summable (fun i ↦ ‖x i‖) := by
    rw [hnorm_x]
    exact (summable_geometric_two).mul_left (ε / 4)
  have hlt : (∑' i, ‖x i‖) < ε := by
    rw [hnorm_x, tsum_mul_left, tsum_geometric_two]
    linarith
  have hx_ne : ∀ i, x i ≠ 0 := fun i ↦ by
    intro h0
    have hn : ‖x i‖ = 0 := by rw [h0, norm_zero]
    have hci : ‖x i‖ = c i := congrFun hnorm_x i
    linarith [hc_pos i]
  have hrb := isRieszBasis_hilbertBasis_add_of_tsum_norm_lt b hε1 hsum hlt
  have hsmul_eq : (fun i ↦ b i + x i) = fun i ↦ (1 + c i) • b i := by
    ext i : 1
    rw [add_smul, one_smul]
  have hnr : DoesNormRetrieval (fun i ↦ b i + x i) := by
    rw [hsmul_eq]
    exact (hilbertBasis_doesNormRetrieval b).smul fun i ↦ by linarith [hc_pos i]
  exact ⟨x, hx_ne, hsum, hlt, hrb, hnr⟩

/-- If `ε < 1`, `∑' i, ‖x i‖ < ε`, and `{b i + x i}` is not pairwise orthogonal, then
`{b i + x i}` is a `((1 - ε) ^ 2, (1 + ε) ^ 2)`-Riesz basis failing norm retrieval. -/
theorem not_doesNormRetrieval_hilbertBasis_add_of_not_pairwise_orth (b : HilbertBasis ι ℝ H)
    {ε : ℝ} (hε1 : ε < 1) {x : ι → H}
    (hsum : Summable (fun i ↦ ‖x i‖)) (hlt : (∑' i, ‖x i‖) < ε)
    (hnon : ¬ Pairwise fun i j ↦ ⟪b i + x i, b j + x j⟫_ℝ = 0) :
    InnerProductSpace.IsRieszBasis ℝ (fun i ↦ b i + x i) ((1 - ε) ^ 2) ((1 + ε) ^ 2) ∧
      ¬ DoesNormRetrieval (fun i ↦ b i + x i) := by
  have hrb := isRieszBasis_hilbertBasis_add_of_tsum_norm_lt b hε1 hsum hlt
  exact ⟨hrb, fun hnr ↦
    hnon (pairwise_inner_eq_zero_of_isRieszBasis_of_doesNormRetrieval hrb hnr)⟩

/-- Rank-one non-orthogonal perturbation `x 0 = (ε / 2) • b 1`, `x (n + 1) = 0` of a Hilbert
basis `b`. -/
noncomputable def nonOrthPerturb (b : HilbertBasis ℕ ℝ H) (ε : ℝ) (n : ℕ) : H :=
  if n = 0 then (ε / 2) • b 1 else 0

omit [CompleteSpace H] in
/-- Definitional equation for `nonOrthPerturb`. -/
theorem nonOrthPerturb_def (b : HilbertBasis ℕ ℝ H) (ε : ℝ) :
    nonOrthPerturb b ε = fun n ↦ if n = 0 then (ε / 2) • b 1 else 0 := by rfl

omit [CompleteSpace H] in
/-- Evaluation of `nonOrthPerturb` at `0`. -/
@[simp, grind =]
theorem nonOrthPerturb_zero (b : HilbertBasis ℕ ℝ H) (ε : ℝ) :
    nonOrthPerturb b ε 0 = (ε / 2) • b 1 := by rfl

omit [CompleteSpace H] in
/-- Evaluation of `nonOrthPerturb` at `n + 1`. -/
@[simp, grind =]
theorem nonOrthPerturb_succ (b : HilbertBasis ℕ ℝ H) (ε : ℝ) (n : ℕ) :
    nonOrthPerturb b ε (n + 1) = 0 := by rfl

omit [CompleteSpace H] in
/-- Summability and total `ℓ¹` norm of `nonOrthPerturb b ε`. -/
theorem tsum_norm_nonOrthPerturb (b : HilbertBasis ℕ ℝ H) {ε : ℝ} (hε : 0 ≤ ε) :
    Summable (fun i ↦ ‖nonOrthPerturb b ε i‖) ∧
      (∑' i, ‖nonOrthPerturb b ε i‖) = ε / 2 := by
  have hterm : ∀ i : ℕ, ‖nonOrthPerturb b ε i‖ = if i = 0 then ε / 2 else 0 := fun i ↦ by
    cases i with
    | zero =>
      simp only [nonOrthPerturb_zero, ↓reduceIte, norm_smul,
        Real.norm_of_nonneg (by positivity : 0 ≤ ε / 2), b.orthonormal.norm_eq_one, mul_one]
    | succ m => simp
  have hsum : Summable (fun i ↦ ‖nonOrthPerturb b ε i‖) := by
    rw [funext hterm]
    exact summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
      simp [Finset.mem_singleton.not.mp hn]
  refine ⟨hsum, ?_⟩
  rw [funext hterm, tsum_eq_single 0 (fun n hn ↦ by simp [hn])]
  simp

/-- For any `HilbertBasis ℕ ℝ H` and `0 < ε < 1`, `x := nonOrthPerturb b ε` satisfies
`∑' i, ‖x i‖ = ε / 2 < ε`, `{b i + x i}` is a `((1 - ε) ^ 2, (1 + ε) ^ 2)`-Riesz basis, and
`{b i + x i}` fails norm retrieval. -/
theorem example4_10_witness (b : HilbertBasis ℕ ℝ H) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let x := nonOrthPerturb b ε
    Summable (fun i ↦ ‖x i‖) ∧ (∑' i, ‖x i‖) < ε ∧
      InnerProductSpace.IsRieszBasis ℝ (fun i ↦ b i + x i) ((1 - ε) ^ 2) ((1 + ε) ^ 2) ∧
      ¬ DoesNormRetrieval (fun i ↦ b i + x i) := by
  obtain ⟨hsum, htsum⟩ := tsum_norm_nonOrthPerturb b hε0.le
  have hlt : (∑' i, ‖nonOrthPerturb b ε i‖) < ε := by linarith
  have hnon : ¬ Pairwise fun i j ↦
      ⟪b i + nonOrthPerturb b ε i, b j + nonOrthPerturb b ε j⟫_ℝ = 0 := by
    intro hp
    have h01 := hp (show (0 : ℕ) ≠ 1 by omega)
    simp only [nonOrthPerturb_zero, nonOrthPerturb_succ, add_zero, inner_add_left,
      inner_smul_left, RCLike.conj_to_real, b.orthonormal.inner_eq_zero (by omega : (0 : ℕ) ≠ 1),
      zero_add] at h01
    rw [real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one, one_pow, mul_one] at h01
    linarith
  obtain ⟨hrb, hnot⟩ :=
    not_doesNormRetrieval_hilbertBasis_add_of_not_pairwise_orth b hε1 hsum hlt hnon
  exact ⟨hsum, hlt, hrb, hnot⟩

/-- Concrete specialization of `example4_10_witness` to `ℓ²(ℕ, ℝ)` (`stdHilbertBasisLp`). -/
theorem example4_10_witness_lp {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let x := nonOrthPerturb stdHilbertBasisLp ε
    Summable (fun i ↦ ‖x i‖) ∧ (∑' i, ‖x i‖) < ε ∧
      InnerProductSpace.IsRieszBasis ℝ
        (fun i ↦ (stdHilbertBasisLp i : lp (fun _ : ℕ ↦ ℝ) 2) + x i)
        ((1 - ε) ^ 2) ((1 + ε) ^ 2) ∧
      ¬ DoesNormRetrieval (fun i ↦ (stdHilbertBasisLp i : lp (fun _ : ℕ ↦ ℝ) 2) + x i) :=
  example4_10_witness stdHilbertBasisLp hε0 hε1

end Example410

end Papers.arxiv_2107_09606
