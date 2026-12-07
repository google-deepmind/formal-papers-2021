module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pourya Habib Zadeh, Suvrit Sra,
   "Introducing discrepancy values of matrices with application to bounding norms of
   commutators", arXiv:2111.11855v3, https://arxiv.org/abs/2111.11855v3, DOI:
   https://doi.org/10.1016/j.laa.2022.06.026. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Toeplitz.Distribution
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2111_11855.Calculation

import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Semidefinite Programming Representations of Discrepancy Norms

Section 6.2 of *Introducing discrepancy values of matrices with application to bounding norms of
commutators* by Pourya Habib Zadeh and Suvrit Sra (`arXiv:2111.11855v3`).

## Main declarations

* Nuclear discrepancy SDP (eq. 6.4): `isGreatest_sdp_nuclear_discrepancyNorm`.
* Hermitian Loewner-order note: `im_eq_zero_of_posSemidef_add_smul_one_sub`,
  `not_posSemidef_smul_I_one`.
* Hermitian top-$k$ eigenvalue sum SDP: `hermitian_kyFan_sdp_iff`,
  `hermitian_kyFan_sdp_complex_iff`.
* Wielandt Hermitian dilation and Ky Fan / discrepancy SDPs (eqs. 6.5--6.6, using
  `Matrix.hermitianDilationFin` and `Matrix.isHermitian_hermitianDilationFin` from
  `PaperLib.Analysis.Toeplitz.Distribution`): `isLeast_sdp_kyFanNorm`,
  `isLeast_sdp_discrepancyNorm`, `isLeast_real_sdp_discrepancyNorm`.

## Source correspondence

* `computation.tex`:
  eq. (6.3)--(6.4) (`lines 59-77`), Hermitian top-$k$ SDP (`line 81`), eq. (6.5) (`lines 84-90`),
  eq. (6.6) (`\label{SDP_general}`, `lines 92-99`).

## Formalization notes

* Equation (6.3) in `computation.tex` (maximizing over traceless unitary pairs) is strictly
  smaller than `discrepancyNorm` at $n = 3$ on $\mathrm{diag}(0, 1, -1)$
  (see `exists_extremePoint_tracelessKyFanDualBall_not_mem_partialIsometry` in
  `MinimaxDuality.lean`), whereas the SDP formulation in eq. (6.4) over
  `tracelessKyFanDualBall n n` (`isGreatest_sdp_nuclear_discrepancyNorm`) is exact for all $n$.
* In `computation.tex` (lines 81--98), the Hermitian Loewner constraint $Z + s I \succeq X$ forces
  $s \in \mathbb{R}$ whenever the dimension is positive
  (`im_eq_zero_of_posSemidef_add_smul_one_sub`).
-/

public section
noncomputable section

open scoped Matrix BigOperators ComplexOrder

namespace Papers.arxiv_2111_11855

open Matrix

section SDPRepresentations
variable {n m : ℕ}

private lemma ofReal_nonneg_iff {r : ℝ} : (0 : ℂ) ≤ (r : ℂ) ↔ 0 ≤ r := by
  simp [Complex.le_def]

private lemma posSemidef_one_sub_conjTranspose_mul_iff (K : Matrix (Fin n) (Fin n) ℂ) :
    (1 - Kᴴ * K).PosSemidef ↔ kyFanNorm K 1 ≤ 1 := by
  have h1 : (1 - Kᴴ * K).IsHermitian := by
    rw [IsHermitian, conjTranspose_sub, conjTranspose_one, conjTranspose_mul,
      conjTranspose_conjTranspose]
  have hquad (x : Fin n → ℂ) :
      star x ⬝ᵥ (1 - Kᴴ * K) *ᵥ x =
        (((‖WithLp.toLp 2 x‖ ^ 2 - ‖toEuclideanLin K (WithLp.toLp 2 x)‖ ^ 2 : ℝ) : ℂ)) := by
    have hK :=
      inner_toEuclideanLin_toEuclideanLin K (1 : Matrix (Fin n) (Fin n) ℂ) (WithLp.toLp 2 x)
    have h1_lin (v : EuclideanSpace ℂ (Fin n)) :
        toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℂ) v = v := by ext i; simp
    rw [Matrix.mul_one, h1_lin] at hK
    have hinner_eq : inner ℂ (WithLp.toLp 2 x) (toEuclideanLin (Kᴴ * K) (WithLp.toLp 2 x)) =
        star x ⬝ᵥ (Kᴴ * K) *ᵥ x := by
      simp [PiLp.inner_apply, RCLike.inner_apply, toLpLin_apply, dotProduct, mul_comm]
    have hnorm_x : star x ⬝ᵥ x = ((‖WithLp.toLp 2 x‖ ^ 2 : ℝ) : ℂ) := by
      have hxx : star x ⬝ᵥ x = inner ℂ (WithLp.toLp 2 x) (WithLp.toLp 2 x) := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, dotProduct, Pi.star_apply, RCLike.star_def,
          mul_comm]
      rw [hxx, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
      simp
    have hnorm_Kx :
        star x ⬝ᵥ (Kᴴ * K) *ᵥ x = ((‖toEuclideanLin K (WithLp.toLp 2 x)‖ ^ 2 : ℝ) : ℂ) := by
      rw [← hinner_eq, ← hK, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
      simp
    rw [sub_mulVec, one_mulVec, dotProduct_sub, hnorm_x, hnorm_Kx, Complex.ofReal_sub]
  have hop_eq : ‖toEuclideanCLM (𝕜 := ℂ) K‖ = kyFanNorm K 1 := by
    have h1' : kyFanNorm K 1 = (toEuclideanLin K).singularValues 0 := by
      simp [kyFanNorm_def, LinearMap.kyFanSum_def]
    rw [h1', ← coe_toEuclideanCLM_eq_toEuclideanLin,
      ← ContinuousLinearMap.singularValue_eq_linearMap_singularValues]
    exact congrArg NNReal.toReal
      (ContinuousLinearMap.singularValue_zero (toEuclideanCLM (𝕜 := ℂ) K)).symm
  rw [posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, hpsd⟩
    rw [← hop_eq]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    have h0 := hpsd v.ofLp
    rw [hquad v.ofLp, ofReal_nonneg_iff] at h0
    have hsq : ‖toEuclideanLin K v‖ ^ 2 ≤ ‖v‖ ^ 2 := by simpa using sub_nonneg.mp h0
    have hle : ‖toEuclideanLin K v‖ ≤ ‖v‖ := by
      nlinarith [norm_nonneg (toEuclideanLin K v), norm_nonneg v]
    simpa [coe_toEuclideanCLM_eq_toEuclideanLin, one_mul] using hle
  · intro hkf
    refine ⟨h1, fun x ↦ ?_⟩
    rw [hquad x, ofReal_nonneg_iff]
    have hv := (toEuclideanCLM (𝕜 := ℂ) K).le_opNorm (WithLp.toLp 2 x)
    rw [hop_eq] at hv
    have hv' : ‖toEuclideanLin K (WithLp.toLp 2 x)‖ ≤ kyFanNorm K 1 * ‖WithLp.toLp 2 x‖ := by
      simpa [coe_toEuclideanCLM_eq_toEuclideanLin] using hv
    have hle : ‖toEuclideanLin K (WithLp.toLp 2 x)‖ ≤ ‖WithLp.toLp 2 x‖ := by
      nlinarith [norm_nonneg (WithLp.toLp 2 x)]
    nlinarith [norm_nonneg (toEuclideanLin K (WithLp.toLp 2 x)), norm_nonneg (WithLp.toLp 2 x)]

private lemma posSemidef_fromBlocks_one_iff (K : Matrix (Fin n) (Fin n) ℂ) :
    (fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) K Kᴴ 1).PosSemidef ↔ (1 - Kᴴ * K).PosSemidef := by
  have hH_blk : (fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) K Kᴴ 1).IsHermitian := by
    rw [IsHermitian, fromBlocks_conjTranspose, conjTranspose_one, conjTranspose_conjTranspose]
  have hH_schur : (1 - Kᴴ * K).IsHermitian := by
    rw [IsHermitian, conjTranspose_sub, conjTranspose_one, conjTranspose_mul,
      conjTranspose_conjTranspose]
  have hident (x y : Fin n → ℂ) :
      star (Sum.elim x y) ⬝ᵥ
          (fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) K Kᴴ 1) *ᵥ Sum.elim x y =
        star (x + K *ᵥ y) ⬝ᵥ (x + K *ᵥ y) + star y ⬝ᵥ (1 - Kᴴ * K) *ᵥ y := by
    have h1 : star (K *ᵥ y) ⬝ᵥ x = star y ⬝ᵥ (Kᴴ *ᵥ x) := by
      rw [star_mulVec, dotProduct_mulVec]
    have h2 : star (K *ᵥ y) ⬝ᵥ (K *ᵥ y) = star y ⬝ᵥ ((Kᴴ * K) *ᵥ y) := by
      rw [star_mulVec, dotProduct_mulVec, dotProduct_mulVec, vecMul_vecMul]
    have hblk : star (Sum.elim x y) ⬝ᵥ
        (fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) K Kᴴ 1) *ᵥ Sum.elim x y =
        star x ⬝ᵥ x + star x ⬝ᵥ (K *ᵥ y) + star y ⬝ᵥ (Kᴴ *ᵥ x) + star y ⬝ᵥ y := by
      rw [fromBlocks_mulVec, one_mulVec, one_mulVec]
      simp only [dotProduct, Fintype.sum_sum_type, Pi.star_apply, Sum.elim_inl, Sum.elim_inr,
        Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      ring
    rw [hblk]
    simp only [star_add, add_dotProduct, dotProduct_add, sub_mulVec, one_mulVec, dotProduct_sub,
      h1, h2]
    ring
  rw [posSemidef_iff_dotProduct_mulVec, posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, hpsd⟩
    refine ⟨hH_schur, fun y ↦ ?_⟩
    have h0 := hpsd (Sum.elim (-(K *ᵥ y)) y)
    rw [hident, neg_add_cancel, star_zero, zero_dotProduct, zero_add] at h0
    exact h0
  · rintro ⟨_, hpsd⟩
    refine ⟨hH_blk, fun z ↦ ?_⟩
    let x : Fin n → ℂ := fun i ↦ z (Sum.inl i)
    let y : Fin n → ℂ := fun i ↦ z (Sum.inr i)
    have hz : z = Sum.elim x y := by ext (i | i) <;> rfl
    rw [hz, hident]
    exact add_nonneg (dotProduct_star_self_nonneg _) (hpsd y)

/-- **Equation (6.4) (SDP for the nuclear discrepancy norm)** (`computation.tex`, lines 70--77):
for every $A \in M_n(\mathbb{C})$, the nuclear discrepancy norm $\|A\|_{(n)}^\delta$ equals the
maximum of
$\frac{1}{2}\,\mathrm{Re}\,\mathrm{tr}\!\left(\begin{pmatrix}0 & A \\ A^* & 0\end{pmatrix}
\begin{pmatrix}I_n & K \\ K^* & I_n\end{pmatrix}\right)$ over all $K \in M_n(\mathbb{C})$ with
$\begin{pmatrix}I_n & K \\ K^* & I_n\end{pmatrix} \succeq 0$ and $\mathrm{tr}(K) = 0$. -/
theorem isGreatest_sdp_nuclear_discrepancyNorm (A : Matrix (Fin n) (Fin n) ℂ) :
    IsGreatest
      ((fun K : Matrix (Fin n) (Fin n) ℂ ↦
          ((fromBlocks (0 : Matrix (Fin n) (Fin n) ℂ) A Aᴴ 0 *
            fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) K Kᴴ 1).trace.re) / 2) ''
        {K | (fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) K Kᴴ 1).PosSemidef ∧ K.trace = 0})
      (discrepancyNorm A n) := by
  have hschur (K : Matrix (Fin n) (Fin n) ℂ) :
      (fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) K Kᴴ 1).PosSemidef ↔ kyFanNorm K 1 ≤ 1 :=
    (posSemidef_fromBlocks_one_iff K).trans (posSemidef_one_sub_conjTranspose_mul_iff K)
  have htr_blk (B₁₁ B₁₂ B₂₁ B₂₂ : Matrix (Fin n) (Fin n) ℂ) :
      (fromBlocks B₁₁ B₁₂ B₂₁ B₂₂).trace = B₁₁.trace + B₂₂.trace := by
    simp [Matrix.trace, Fintype.sum_sum_type, fromBlocks]
  have hobj (K : Matrix (Fin n) (Fin n) ℂ) :
      ((fromBlocks (0 : Matrix (Fin n) (Fin n) ℂ) A Aᴴ 0 *
        fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) K Kᴴ 1).trace.re) / 2 =
        (A * Kᴴ).trace.re := by
    rw [fromBlocks_multiply]
    simp only [Matrix.zero_mul, zero_add, add_zero, Matrix.mul_one, htr_blk, Complex.add_re]
    have hconj : (Aᴴ * K).trace.re = (A * Kᴴ).trace.re := by
      have h : (A * Kᴴ).trace = star ((Aᴴ * K).trace) := by
        rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose, trace_mul_comm]
      rw [h, Complex.star_def, Complex.conj_re]
    rw [hconj]; ring
  have hmem_iff (K : Matrix (Fin n) (Fin n) ℂ) :
      ((fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) K Kᴴ 1).PosSemidef ∧ K.trace = 0) ↔
        Kᴴ ∈ tracelessKyFanDualBall n n := by
    rw [hschur, mem_tracelessKyFanDualBall_iff, mem_kyFanDualBall_iff, kyFanNorm_conjTranspose,
      kyFanNorm_conjTranspose, trace_conjTranspose, star_eq_zero]
    refine and_congr_left fun _ ↦ ⟨fun h1 ↦ ⟨h1, ?_⟩, fun h ↦ h.1⟩
    rw [kyFanNorm_eq_prefixSum_singularValuesVec, TauCeti.prefixSum_of_le le_rfl]
    calc ∑ j : Fin n, singularValuesVec K j
        ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
          rw [singularValuesVec_apply]
          exact ((toEuclideanLin K).singularValues_antitone (Nat.zero_le j)).trans
            (by simpa [kyFanNorm_def, LinearMap.kyFanSum_def] using h1)
      _ = (n : ℝ) := by simp
  have himg :
      ((fun K : Matrix (Fin n) (Fin n) ℂ ↦
          ((fromBlocks (0 : Matrix (Fin n) (Fin n) ℂ) A Aᴴ 0 *
            fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) K Kᴴ 1).trace.re) / 2) ''
        {K | (fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) K Kᴴ 1).PosSemidef ∧ K.trace = 0}) =
      ((fun M ↦ (A * M).trace.re) '' tracelessKyFanDualBall n n) := by
    ext r; simp only [Set.mem_image, Set.mem_ofPred_eq, hobj, hmem_iff]
    exact ⟨fun ⟨K, hK, h⟩ ↦ ⟨Kᴴ, hK, h⟩,
      fun ⟨M, hM, h⟩ ↦ ⟨Mᴴ, by simpa using hM, by simpa using h⟩⟩
  rw [himg]
  exact isGreatest_re_trace_tracelessKyFanDualBall A n

/-- **Loewner order forces real $s$** (`computation.tex`, lines 81--98):
for $m \ge 1$, if $Z \succeq 0$, $X$ is Hermitian, and $Z + s I_m - X \succeq 0$ over $\mathbb{C}$,
then $s.\mathrm{im} = 0$. -/
theorem im_eq_zero_of_posSemidef_add_smul_one_sub {Z X : Matrix (Fin m) (Fin m) ℂ}
    (hm : 1 ≤ m) (hZ : Z.PosSemidef) (hX : X.IsHermitian) {s : ℂ}
    (hL : (Z + s • (1 : Matrix (Fin m) (Fin m) ℂ) - X).PosSemidef) : s.im = 0 := by
  have hH : (Z + s • (1 : Matrix (Fin m) (Fin m) ℂ) - X).IsHermitian := hL.isHermitian
  have hdiag : (Z + s • (1 : Matrix (Fin m) (Fin m) ℂ) - X)ᴴ ⟨0, hm⟩ ⟨0, hm⟩ =
      (Z + s • (1 : Matrix (Fin m) (Fin m) ℂ) - X) ⟨0, hm⟩ ⟨0, hm⟩ :=
    congr_fun (congr_fun hH.eq ⟨0, hm⟩) ⟨0, hm⟩
  simp only [conjTranspose_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one, RCLike.star_def, map_sub, map_add] at hdiag
  have hZ0 : starRingEnd ℂ (Z ⟨0, hm⟩ ⟨0, hm⟩) = Z ⟨0, hm⟩ ⟨0, hm⟩ := by
    simpa [conjTranspose_apply, RCLike.star_def] using
      congr_fun (congr_fun hZ.isHermitian.eq ⟨0, hm⟩) ⟨0, hm⟩
  have hX0 : starRingEnd ℂ (X ⟨0, hm⟩ ⟨0, hm⟩) = X ⟨0, hm⟩ ⟨0, hm⟩ := by
    simpa [conjTranspose_apply, RCLike.star_def] using
      congr_fun (congr_fun hX.eq ⟨0, hm⟩) ⟨0, hm⟩
  rw [hZ0, hX0] at hdiag
  have hconj : starRingEnd ℂ s = s := by linear_combination hdiag
  have him := congrArg Complex.im hconj
  simp only [Complex.conj_im] at him
  linarith

/-- Concrete disproof that $s = i$ cannot satisfy $s I_m \succeq 0$ for $m \ge 1$. -/
theorem not_posSemidef_smul_I_one (hm : 1 ≤ m) :
    ¬ (Complex.I • (1 : Matrix (Fin m) (Fin m) ℂ)).PosSemidef := by
  intro h
  have h0 : (0 + Complex.I • (1 : Matrix (Fin m) (Fin m) ℂ) - 0).PosSemidef := by simpa using h
  have him := im_eq_zero_of_posSemidef_add_smul_one_sub hm PosSemidef.zero isHermitian_zero h0
  simp at him

/-- **Hermitian top-$k$ eigenvalue sum SDP** (`computation.tex`, line 81): for any Hermitian matrix
$X \in M_m(\mathbb{C})$, $k \le m$, and $t \in \mathbb{R}$, the sum of the $k$ largest eigenvalues
of $X$ is at most $t$ iff there exist $Z \succeq 0$ and $s \in \mathbb{R}$ with
$Z + s I_m - X \succeq 0$ and $\mathrm{Re}\,\mathrm{tr}(Z) + k s \le t$. -/
theorem hermitian_kyFan_sdp_iff {X : Matrix (Fin m) (Fin m) ℂ} (hX : X.IsHermitian)
    {k : ℕ} (hk : k ≤ m) (t : ℝ) :
    (∑ i : Fin k, hX.eigenvalues₀ ⟨i, by rw [Fintype.card_fin]; omega⟩) ≤ t ↔
      ∃ (Z : Matrix (Fin m) (Fin m) ℂ) (s : ℝ),
        Z.PosSemidef ∧ (Z + (s : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) - X).PosSemidef ∧
          Z.trace.re + (k : ℝ) * s ≤ t := by
  let e : Fin (Fintype.card (Fin m)) ≃ Fin m := finCongr (Fintype.card_fin m)
  let eqCard : Fin (Fintype.card (Fin m)) ≃ Fin m :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
  constructor
  · intro hle
    let s : ℝ :=
      if hk0 : k = 0 then
        if hm0 : m = 0 then 0 else hX.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩
      else hX.eigenvalues₀ ⟨k - 1, by rw [Fintype.card_fin]; omega⟩
    let d : Fin m → ℝ := fun j ↦ max 0 (hX.eigenvalues j - s)
    let U : unitaryGroup (Fin m) ℂ := hX.eigenvectorUnitary
    let Z : Matrix (Fin m) (Fin m) ℂ :=
      U.1 * diagonal (fun j : Fin m ↦ (d j : ℂ)) * U.1ᴴ
    have hZ_psd : Z.PosSemidef := by
      have hd_psd : (diagonal fun j : Fin m ↦ (d j : ℂ)).PosSemidef :=
        PosSemidef.diagonal fun j ↦ ofReal_nonneg_iff.mpr (le_max_left _ _)
      simpa [Z, Matrix.mul_assoc] using hd_psd.mul_mul_conjTranspose_same U.1
    have hspec : X = U.1 * diagonal (RCLike.ofReal ∘ hX.eigenvalues) * U.1ᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hX.spectral_theorem
    have hU1 : U.1 * U.1ᴴ = 1 := by simpa [star_eq_conjTranspose] using Unitary.coe_mul_star_self U
    have hL_eq : Z + (s : ℂ) • 1 - X =
        U.1 * diagonal (fun j : Fin m ↦ ((d j + s - hX.eigenvalues j : ℝ) : ℂ)) * U.1ᴴ := by
      have h1 : (s : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) =
          U.1 * diagonal (fun _ : Fin m ↦ (s : ℂ)) * U.1ᴴ := by
        rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU1]
      conv_lhs =>
        rw [h1, hspec]
        dsimp only [Z]
        simp only [← Matrix.mul_assoc, ← Matrix.add_mul, ← Matrix.sub_mul, ← Matrix.mul_add,
          ← Matrix.mul_sub]
      congr 2; ext i j
      by_cases hij : i = j <;> simp [hij]
    have hL_psd : (Z + (s : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) - X).PosSemidef := by
      rw [hL_eq]
      have hd_psd :
          (diagonal fun j : Fin m ↦ ((d j + s - hX.eigenvalues j : ℝ) : ℂ)).PosSemidef :=
        PosSemidef.diagonal fun j ↦ ofReal_nonneg_iff.mpr (by
          have : hX.eigenvalues j - s ≤ d j := le_max_right _ _
          linarith)
      simpa [Matrix.mul_assoc] using hd_psd.mul_mul_conjTranspose_same U.1
    have htrZ : Z.trace.re = ∑ r : Fin m,
        max 0 (hX.eigenvalues₀ ⟨r, by rw [Fintype.card_fin]; exact r.isLt⟩ - s) := by
      have hU2 : U.1ᴴ * U.1 = 1 := by
        simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self U
      have htr : Z.trace = (diagonal fun j : Fin m ↦ (d j : ℂ)).trace := by
        dsimp only [Z]; rw [trace_mul_cycle, hU2, one_mul]
      rw [htr, trace_diagonal, Complex.re_sum]
      simp only [Complex.ofReal_re, d, Matrix.IsHermitian.eigenvalues]
      rw [← Equiv.sum_comp eqCard]
      refine Finset.sum_nbij (fun r : Fin (Fintype.card (Fin m)) ↦ e r)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ h ↦ e.injective h)
        (fun r _ ↦ ⟨e.symm r, Finset.mem_univ _, Equiv.apply_symm_apply e r⟩) ?_
      intro r _
      simp only [eqCard, Equiv.symm_apply_apply, e, finCongr_apply, Fin.val_cast]
    refine ⟨Z, s, hZ_psd, hL_psd, ?_⟩
    rw [htrZ]
    rcases eq_or_ne k 0 with rfl | hk0
    · have hzero (r : Fin m) :
          max 0 (hX.eigenvalues₀ ⟨r, by rw [Fintype.card_fin]; exact r.isLt⟩ - s) = 0 := by
        have hm0 : m ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt r.isLt)
        have hs : s = hX.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩ := by simp [s, hm0]
        rw [hs]; exact max_eq_left (sub_nonpos.mpr
          (hX.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))))
      simp only [hzero, Finset.sum_const_zero, Nat.cast_zero, zero_mul, add_zero]
      simpa using hle
    · have hs : s = hX.eigenvalues₀ ⟨k - 1, by rw [Fintype.card_fin]; omega⟩ := by simp [s, hk0]
      let S1 : Finset (Fin m) := Finset.univ.filter fun r : Fin m ↦ (r : ℕ) < k
      have hsum_eq : ∑ r : Fin m,
            max 0 (hX.eigenvalues₀ ⟨r, by rw [Fintype.card_fin]; exact r.isLt⟩ - s) =
          ∑ i : Fin k, (hX.eigenvalues₀ ⟨i, by rw [Fintype.card_fin]; omega⟩ - s) := by
        rw [← Finset.sum_subset (Finset.subset_univ S1)]
        · symm
          refine Finset.sum_nbij (fun i : Fin k ↦ (⟨i, by omega⟩ : Fin m))
            (fun i _ ↦ by simp [S1, i.isLt])
            (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
            (fun r hr ↦ ⟨⟨r, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, by ext; rfl⟩)
            fun i _ ↦ ?_
          have hge : s ≤ hX.eigenvalues₀ ⟨i, by rw [Fintype.card_fin]; omega⟩ := by
            rw [hs]; exact hX.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega))
          exact (max_eq_right (sub_nonneg.mpr hge)).symm
        · intro r _ hr
          have hrge : k ≤ (r : ℕ) := by by_contra hlt; exact hr (by simp [S1]; omega)
          have hle_s : hX.eigenvalues₀ ⟨r, by rw [Fintype.card_fin]; exact r.isLt⟩ ≤ s := by
            rw [hs]; exact hX.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega))
          exact max_eq_left (sub_nonpos.mpr hle_s)
      rw [hsum_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin k,
        nsmul_eq_mul]
      linarith
  · rintro ⟨Z, s, hZ, hL, htr⟩
    let v : Fin m → EuclideanSpace ℂ (Fin m) := fun r ↦
      hX.eigenvectorBasis (eqCard ⟨r, by rw [Fintype.card_fin]; exact r.isLt⟩)
    have hv_on : Orthonormal ℂ v := hX.eigenvectorBasis.orthonormal.comp _ fun a b hab ↦
      Fin.ext (by simpa using congrArg Fin.val (eqCard.injective hab))
    have hXv (r : Fin m) :
        RCLike.re (inner ℂ (v r) (toEuclideanLin X (v r))) =
          hX.eigenvalues₀ ⟨r, by rw [Fintype.card_fin]; exact r.isLt⟩ := by
      have hmul := hX.mulVec_eigenvectorBasis (eqCard ⟨r, by rw [Fintype.card_fin]; exact r.isLt⟩)
      have hlin : toEuclideanLin X (v r) =
          ((hX.eigenvalues₀ ⟨r, by rw [Fintype.card_fin]; exact r.isLt⟩ : ℝ) : ℂ) • v r := by
        ext j; have hj := congr_fun hmul j
        simp only [toLpLin_apply, v, Matrix.IsHermitian.eigenvalues, eqCard,
          Equiv.symm_apply_apply, RCLike.real_smul_eq_coe_smul (K := ℂ)] at hj ⊢
        exact hj
      rw [hlin, inner_smul_right, orthonormal_iff_ite.mp hv_on r r]
      simp
    have hL_le (r : Fin m) :
        hX.eigenvalues₀ ⟨r, by rw [Fintype.card_fin]; exact r.isLt⟩ ≤
          RCLike.re (inner ℂ (v r) (toEuclideanLin Z (v r))) + s := by
      have hq := hL.re_dotProduct_nonneg (v r).ofLp
      have hinner_eq (M : Matrix (Fin m) (Fin m) ℂ) :
          RCLike.re (star (v r).ofLp ⬝ᵥ M *ᵥ (v r).ofLp) =
            RCLike.re (inner ℂ (v r) (toEuclideanLin M (v r))) := by
        simp [PiLp.inner_apply, RCLike.inner_apply, toLpLin_apply, dotProduct, mul_comm]
      rw [hinner_eq, map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.smul_apply, inner_sub_right, inner_add_right, inner_smul_right,
        map_sub, map_add, RCLike.re_to_complex, RCLike.re_to_complex, RCLike.re_to_complex] at hq
      have hs_eq :
          ((s : ℂ) * inner ℂ (v r) (toEuclideanLin (1 : Matrix (Fin m) (Fin m) ℂ) (v r))).re =
            s := by
        have hlin : toEuclideanLin (1 : Matrix (Fin m) (Fin m) ℂ) (v r) = v r := by ext j; simp
        rw [hlin, orthonormal_iff_ite.mp hv_on r r]; simp
      have hXv' : (inner ℂ (v r) (toEuclideanLin X (v r))).re =
          hX.eigenvalues₀ ⟨r, by rw [Fintype.card_fin]; exact r.isLt⟩ := hXv r
      rw [hs_eq, hXv'] at hq
      rw [RCLike.re_to_complex]
      linarith
    have hZ_nonneg (r : Fin m) : 0 ≤ RCLike.re (inner ℂ (v r) (toEuclideanLin Z (v r))) := by
      have hq := hZ.re_dotProduct_nonneg (v r).ofLp
      simpa [PiLp.inner_apply, RCLike.inner_apply, toLpLin_apply, dotProduct, mul_comm] using hq
    have htrZ_eq :
        Z.trace.re = ∑ r : Fin m, RCLike.re (inner ℂ (v r) (toEuclideanLin Z (v r))) := by
      let U : unitaryGroup (Fin m) ℂ := hX.eigenvectorUnitary
      have hU1 : U.1 * U.1ᴴ = 1 := by
        simpa [star_eq_conjTranspose] using Unitary.coe_mul_star_self U
      have htr : Z.trace = (U.1ᴴ * Z * U.1).trace := by
        rw [trace_mul_cycle, hU1, one_mul]
      rw [htr, Matrix.trace, Complex.re_sum]
      rw [← Equiv.sum_comp eqCard]
      refine Finset.sum_nbij (fun r : Fin (Fintype.card (Fin m)) ↦ e r)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ h ↦ e.injective h)
        (fun r _ ↦ ⟨e.symm r, Finset.mem_univ _, Equiv.apply_symm_apply e r⟩) ?_
      intro r _
      have hcol : ∀ j : Fin m, U.1 j (eqCard r) = (v (e r)).ofLp j := fun j ↦ by
        simp [U, v, e, Matrix.IsHermitian.eigenvectorUnitary_apply]
      have hdiag : (U.1ᴴ * Z * U.1) (eqCard r) (eqCard r) =
          inner ℂ (v (e r)) (toEuclideanLin Z (v (e r))) := by
        calc (U.1ᴴ * Z * U.1) (eqCard r) (eqCard r)
            = ∑ j : Fin m, (∑ i : Fin m, starRingEnd ℂ (U.1 i (eqCard r)) * Z i j) *
                U.1 j (eqCard r) := by
              simp [Matrix.mul_apply, conjTranspose_apply]
          _ = ∑ j : Fin m, ∑ i : Fin m,
                starRingEnd ℂ ((v (e r)).ofLp i) * Z i j * (v (e r)).ofLp j :=
              Finset.sum_congr rfl fun j _ ↦ by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hcol i, hcol j]
          _ = ∑ i : Fin m, ∑ j : Fin m,
                starRingEnd ℂ ((v (e r)).ofLp i) * Z i j * (v (e r)).ofLp j := Finset.sum_comm
          _ = ∑ i : Fin m, (∑ j : Fin m, Z i j * (v (e r)).ofLp j) *
                starRingEnd ℂ ((v (e r)).ofLp i) :=
              Finset.sum_congr rfl fun i _ ↦ by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
          _ = inner ℂ (v (e r)) (toEuclideanLin Z (v (e r))) := by
              simp [PiLp.inner_apply, RCLike.inner_apply, toLpLin_apply, mulVec, dotProduct]
      simp only [diag_apply, hdiag, RCLike.re_to_complex]
    let S1 : Finset (Fin m) := Finset.univ.filter fun r : Fin m ↦ (r : ℕ) < k
    have hsum_Z :
        ∑ i : Fin k, RCLike.re (inner ℂ (v ⟨i, by omega⟩) (toEuclideanLin Z (v ⟨i, by omega⟩))) ≤
          Z.trace.re := by
      rw [htrZ_eq]
      have h1 :
          ∑ i : Fin k,
              RCLike.re (inner ℂ (v ⟨i, by omega⟩) (toEuclideanLin Z (v ⟨i, by omega⟩))) =
            ∑ r ∈ S1, RCLike.re (inner ℂ (v r) (toEuclideanLin Z (v r))) :=
        Finset.sum_nbij (fun i : Fin k ↦ (⟨i, by omega⟩ : Fin m))
          (fun i _ ↦ by simp [S1, i.isLt])
          (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          (fun r hr ↦ ⟨⟨r, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, by ext; rfl⟩)
          (fun _ _ ↦ rfl)
      rw [h1]
      exact Finset.sum_le_univ_sum_of_nonneg hZ_nonneg
    calc ∑ i : Fin k, hX.eigenvalues₀ ⟨i, by rw [Fintype.card_fin]; omega⟩
        ≤ ∑ i : Fin k,
            (RCLike.re (inner ℂ (v ⟨i, by omega⟩) (toEuclideanLin Z (v ⟨i, by omega⟩))) + s) :=
          Finset.sum_le_sum fun i _ ↦ hL_le ⟨i, by omega⟩
      _ = (∑ i : Fin k,
            RCLike.re (inner ℂ (v ⟨i, by omega⟩) (toEuclideanLin Z (v ⟨i, by omega⟩)))) +
          (k : ℝ) * s := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
      _ ≤ Z.trace.re + (k : ℝ) * s := by linarith
      _ ≤ t := htr

/-- Complex-scalar version of `hermitian_kyFan_sdp_iff` for $1 \le m$, matching `computation.tex`
line 81 (`s : ℂ` with Hermitian Loewner order, which automatically forces `s.im = 0`). -/
theorem hermitian_kyFan_sdp_complex_iff {X : Matrix (Fin m) (Fin m) ℂ} (hX : X.IsHermitian)
    (hm : 1 ≤ m) {k : ℕ} (hk : k ≤ m) (t : ℝ) :
    (∑ i : Fin k, hX.eigenvalues₀ ⟨i, by rw [Fintype.card_fin]; omega⟩) ≤ t ↔
      ∃ (Z : Matrix (Fin m) (Fin m) ℂ) (s : ℂ),
        Z.PosSemidef ∧ (Z + s • (1 : Matrix (Fin m) (Fin m) ℂ) - X).PosSemidef ∧
          (Z.trace + (k : ℂ) * s).re ≤ t := by
  rw [hermitian_kyFan_sdp_iff hX hk t]
  constructor
  · rintro ⟨Z, s, hZ, hL, htr⟩
    refine ⟨Z, (s : ℂ), hZ, hL, ?_⟩
    simpa [Complex.add_re, Complex.mul_re] using htr
  · rintro ⟨Z, s, hZ, hL, htr⟩
    have him := im_eq_zero_of_posSemidef_add_smul_one_sub hm hZ hX hL
    have hs : s = (s.re : ℂ) := Complex.ext rfl (by simp [him])
    refine ⟨Z, s.re, hZ, by rwa [← hs], ?_⟩
    rw [hs] at htr
    simpa [Complex.add_re, Complex.mul_re] using htr

private lemma hermitianDilation_eigenvalues₀_top (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    (Matrix.isHermitian_hermitianDilationFin A).eigenvalues₀
        ⟨i, by rw [Fintype.card_fin]; omega⟩ =
      singularValuesVec A i := by
  let σ : Fin n → ℝ := singularValuesVec A
  let μ : Fin (2 * n) → ℝ := fun j ↦
    if h : (j : ℕ) < n then σ ⟨j, h⟩ else -σ ⟨2 * n - 1 - (j : ℕ), by omega⟩
  have hμ_anti : Antitone μ := fun a b hab ↦ by
    dsimp only [μ]
    by_cases ha : (a : ℕ) < n <;> by_cases hb : (b : ℕ) < n
    · simp only [ha, hb, ↓reduceDIte]
      exact antitone_singularValuesVec A (Fin.mk_le_mk.mpr (Fin.le_def.mp hab))
    · simp only [ha, hb, ↓reduceDIte]
      linarith [singularValuesVec_nonneg A ⟨a, ha⟩,
        singularValuesVec_nonneg A ⟨2 * n - 1 - (b : ℕ), by omega⟩]
    · omega
    · simp only [ha, hb, ↓reduceDIte]
      exact neg_le_neg (antitone_singularValuesVec A (Fin.mk_le_mk.mpr (by
        have := Fin.le_def.mp hab; omega)))
  let e : Fin n ⊕ Fin n ≃ Fin (2 * n) := finSumFinEquiv.trans (finCongr (two_mul n).symm)
  have hprod :
      (∏ j : Fin (2 * n), (Polynomial.X - Polynomial.C (μ j : ℂ))) =
        (∏ t : Fin n, (Polynomial.X - Polynomial.C (σ t : ℂ))) *
          (∏ t : Fin n, (Polynomial.X - Polynomial.C (-σ t : ℂ))) := by
    rw [← Equiv.prod_comp e, Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun t _ ↦ ?_
      have hval : (e (Sum.inl t) : ℕ) = t := by simp [e]
      have hlt : (e (Sum.inl t) : ℕ) < n := by rw [hval]; exact t.isLt
      have hidx : (⟨(e (Sum.inl t) : ℕ), hlt⟩ : Fin n) = t := Fin.ext hval
      simp only [μ, hlt, ↓reduceDIte, hidx]
    · rw [← Equiv.prod_comp Fin.revPerm]
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      change Polynomial.X - Polynomial.C (μ (e (Sum.inr t.rev)) : ℂ) = _
      have hval : (e (Sum.inr t.rev) : ℕ) = n + (n - 1 - (t : ℕ)) := by
        simp [e, Fin.val_rev]; omega
      have hlt : ¬ (e (Sum.inr t.rev) : ℕ) < n := by omega
      have hidx : (⟨2 * n - 1 - (e (Sum.inr t.rev) : ℕ), by omega⟩ : Fin n) = t := by
        ext; dsimp; omega
      simp only [μ, hlt, ↓reduceDIte, hidx, Complex.ofReal_neg, map_neg, sub_neg_eq_add]
  have hchar : (Matrix.hermitianDilationFin A).charpoly =
      ∏ j : Fin (2 * n), (Polynomial.X - Polynomial.C (μ j : ℂ)) := by
    rw [Matrix.charpoly_hermitianDilationFin, Matrix.charpoly_hermitianDilationBlock, hprod]
    simp [σ, singularValuesVec_apply]
  let μ' : Fin (Fintype.card (Fin (2 * n))) → ℝ :=
    fun j ↦ μ (finCongr (Fintype.card_fin (2 * n)) j)
  have hanti' : Antitone μ' := fun a b hab ↦ hμ_anti (Fin.mk_le_mk.mpr hab)
  have hchar' : (Matrix.hermitianDilationFin A).charpoly =
      ∏ j : Fin (Fintype.card (Fin (2 * n))), (Polynomial.X - Polynomial.C (μ' j : ℂ)) :=
    hchar.trans (Fintype.prod_equiv (finCongr (Fintype.card_fin (2 * n))).symm _ _ fun _ ↦ rfl)
  have hroots : (Matrix.hermitianDilationFin A).charpoly.roots.map RCLike.re =
      Multiset.map μ' Finset.univ.val := by
    rw [hchar', Polynomial.roots_prod]
    · simp [Function.comp_def]
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have heq : (Matrix.isHermitian_hermitianDilationFin A).eigenvalues₀ = μ' := by
    apply List.ofFn_injective
    rw [← (Matrix.isHermitian_hermitianDilationFin A).sort_roots_charpoly_eq_eigenvalues₀]
    simp only [hroots, Fin.univ_val_map, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact hanti'.sortedGE_ofFn
  have hi_eq := congr_fun heq ⟨i, by rw [Fintype.card_fin]; omega⟩
  rw [hi_eq]
  simp [μ', μ, i.isLt, σ]

/-- **Equation (6.5) (SDP for the Ky Fan norm)** (`computation.tex`, lines 84--90): for any
$A \in M_n(\mathbb{C})$ and $k \le n$, the Ky Fan $k$-norm $\|A\|_{(k)}$ is the minimum of
$t \ge 0$ such that there exist $Z \in M_{2n}(\mathbb{C})$ with $Z \succeq 0$ and $s \in \mathbb{R}$
satisfying $Z + s I_{2n} - \mathrm{hermitianDilationFin}(A) \succeq 0$ and
$\mathrm{Re}\,\mathrm{tr}(Z) + k s \le t$. -/
theorem isLeast_sdp_kyFanNorm (A : Matrix (Fin n) (Fin n) ℂ) {k : ℕ} (hk : k ≤ n) :
    IsLeast
      {t : ℝ | 0 ≤ t ∧ ∃ (Z : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) (s : ℝ),
        Z.PosSemidef ∧ (Z + (s : ℂ) • 1 - Matrix.hermitianDilationFin A).PosSemidef ∧
          Z.trace.re + (k : ℝ) * s ≤ t}
      (kyFanNorm A k) := by
  have hkf_eq : kyFanNorm A k =
      ∑ i : Fin k, (Matrix.isHermitian_hermitianDilationFin A).eigenvalues₀
        ⟨i, by rw [Fintype.card_fin]; omega⟩ := by
    rw [kyFanNorm_eq_prefixSum_singularValuesVec, TauCeti.prefixSum_def]
    symm
    refine Finset.sum_nbij (fun i : Fin k ↦ (⟨i, lt_of_lt_of_le i.isLt hk⟩ : Fin n))
      (fun i _ ↦ by simp [i.isLt])
      (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun j hj ↦ ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, by ext; rfl⟩)
      fun i _ ↦ hermitianDilation_eigenvalues₀_top A ⟨i, lt_of_lt_of_le i.isLt hk⟩
  refine ⟨⟨kyFanNorm_nonneg A k,
      (hermitian_kyFan_sdp_iff (Matrix.isHermitian_hermitianDilationFin A) (by omega)
        (kyFanNorm A k)).mp hkf_eq.ge⟩, ?_⟩
  rintro t ⟨_, h⟩
  rw [hkf_eq]
  exact (hermitian_kyFan_sdp_iff (Matrix.isHermitian_hermitianDilationFin A) (by omega) t).mpr h

/-- **Equation (6.6) (`\label{SDP_general}`, SDP for the discrepancy norm)** (`computation.tex`,
lines 92--99): for any $A \in M_n(\mathbb{C})$ and $k \le n$, $\|A\|_{(k)}^\delta$ is the minimum
of $t \ge 0$ over $Z \succeq 0$, $s \in \mathbb{R}$, and $\alpha \in \mathbb{C}$ satisfying
$Z + s I_{2n} - \mathrm{hermitianDilationFin}(A - \alpha I_n) \succeq 0$ and
$\mathrm{Re}\,\mathrm{tr}(Z) + k s \le t$. -/
theorem isLeast_sdp_discrepancyNorm (A : Matrix (Fin n) (Fin n) ℂ) {k : ℕ} (hk : k ≤ n) :
    IsLeast
      {t : ℝ | 0 ≤ t ∧ ∃ (Z : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) (s : ℝ) (α : ℂ),
        Z.PosSemidef ∧
          (Z + (s : ℂ) • 1 - Matrix.hermitianDilationFin (A - α • 1)).PosSemidef ∧
          Z.trace.re + (k : ℝ) * s ≤ t}
      (discrepancyNorm A k) := by
  obtain ⟨⟨α₀, hα₀⟩, hmin⟩ := isLeast_kyFanNorm_sub_smul (k := k) A
  refine ⟨?_, ?_⟩
  · have hkf := (isLeast_sdp_kyFanNorm (A - α₀ • 1) hk).1
    obtain ⟨ht0, Z, s, hZ, hL, htr⟩ := hkf
    exact ⟨hα₀ ▸ ht0, Z, s, α₀, hZ, hL, hα₀ ▸ htr⟩
  · rintro t ⟨ht0, Z, s, α, hZ, hL, htr⟩
    exact (hmin ⟨α, rfl⟩).trans
      ((isLeast_sdp_kyFanNorm (A - α • 1) hk).2 ⟨ht0, Z, s, hZ, hL, htr⟩)

private lemma posSemidef_map_conj {M : Matrix (Fin m) (Fin m) ℂ} (hM : M.PosSemidef) :
    (M.map (starRingEnd ℂ)).PosSemidef := by
  have htr : M.map (starRingEnd ℂ) = Mᵀ := by
    ext i j
    have hij := congr_fun (congr_fun hM.isHermitian.eq j) i
    simpa [conjTranspose_apply, transpose_apply, RCLike.star_def] using hij
  rw [htr]
  exact hM.transpose

private lemma posSemidef_map_ofReal {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosSemidef) :
    (M.map Complex.ofReal).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec] at hM ⊢
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [IsHermitian]; ext i j
    have hij := congr_fun (congr_fun hM.1.eq i) j
    simpa [conjTranspose_apply, RCLike.star_def] using congrArg Complex.ofReal hij
  · let a : Fin m → ℝ := fun i ↦ (x i).re
    let b : Fin m → ℝ := fun i ↦ (x i).im
    have hquad : star x ⬝ᵥ (M.map Complex.ofReal) *ᵥ x =
        ((a ⬝ᵥ M *ᵥ a + b ⬝ᵥ M *ᵥ b : ℝ) : ℂ) := by
      have hsym : ∀ i j, M i j = M j i := fun i j ↦ by
        simpa [conjTranspose_apply] using (congr_fun (congr_fun hM.1.eq i) j).symm
      have hcross : ∑ i : Fin m, ∑ j : Fin m, a i * M i j * b j =
          ∑ i : Fin m, ∑ j : Fin m, b i * M i j * a j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hsym j i]; ring
      apply Complex.ext
      · simp only [dotProduct, Matrix.mulVec, Complex.re_sum, Finset.mul_sum, Pi.star_apply,
          RCLike.star_def, Matrix.map_apply, Complex.mul_re, Complex.mul_im, Complex.conj_re,
          Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero,
          Complex.ofReal_add, Complex.add_re, a, b]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      · simp only [dotProduct, Matrix.mulVec, Complex.im_sum, Finset.mul_sum, Pi.star_apply,
          RCLike.star_def, Matrix.map_apply, Complex.mul_im, Complex.mul_re, Complex.conj_re,
          Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero]
        have hre : (∑ i : Fin m, ∑ j : Fin m,
            ((x i).re * (M i j * (x j).im) + -(x i).im * (M i j * (x j).re))) =
            (∑ i : Fin m, ∑ j : Fin m, a i * M i j * b j) -
              (∑ i : Fin m, ∑ j : Fin m, b i * M i j * a j) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by dsimp [a, b]; ring
        rw [hre, hcross, sub_self]
    rw [hquad, ofReal_nonneg_iff]
    exact add_nonneg (by simpa using hM.2 a) (by simpa using hM.2 b)

private lemma posSemidef_of_map_ofReal {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : (M.map Complex.ofReal).PosSemidef) : M.PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec] at hM ⊢
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [IsHermitian]; ext i j
    have hij := congr_fun (congr_fun hM.1.eq i) j
    have hre := congrArg Complex.re hij
    simpa [conjTranspose_apply, RCLike.star_def] using hre
  · have hq := hM.2 (fun i ↦ (x i : ℂ))
    have heq :
        star (fun i : Fin m ↦ (x i : ℂ)) ⬝ᵥ (M.map Complex.ofReal) *ᵥ (fun i ↦ (x i : ℂ)) =
          ((star x ⬝ᵥ M *ᵥ x : ℝ) : ℂ) := by
      simp [dotProduct, Matrix.mulVec, Complex.ofReal_sum]
    rw [heq, ofReal_nonneg_iff] at hq
    exact hq

/-- **Real SDP reduction** (`computation.tex`, line 99): when $A = A_{\mathbb{R}}$ is real,
restricting the SDP variables in eq. (6.6) to real symmetric positive semidefinite
$Z_{\mathbb{R}} \in M_{2n}(\mathbb{R})$ and real scalars $s, \alpha \in \mathbb{R}$ achieves the
exact same minimum $\|A\|_{(k)}^\delta$. -/
theorem isLeast_real_sdp_discrepancyNorm (A : Matrix (Fin n) (Fin n) ℝ) {k : ℕ} (hk : k ≤ n) :
    IsLeast
      {t : ℝ | 0 ≤ t ∧ ∃ (Z : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (s α : ℝ),
        Z.PosSemidef ∧
          (Z.map Complex.ofReal + (s : ℂ) • 1 -
            Matrix.hermitianDilationFin (A.map Complex.ofReal - (α : ℂ) • 1)).PosSemidef ∧
          Z.trace + (k : ℝ) * s ≤ t}
      (discrepancyNorm (A.map Complex.ofReal) k) := by
  have hC := isLeast_sdp_discrepancyNorm (A.map Complex.ofReal) hk
  refine ⟨?_, ?_⟩
  · obtain ⟨ht0, Z, s, α, hZ, hL, htr⟩ := hC.1
    let Zr : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ := Matrix.of fun i j ↦ (Z i j).re
    have hZr_map : Zr.map Complex.ofReal = ((1 / 2 : ℝ) : ℂ) • (Z + Z.map (starRingEnd ℂ)) := by
      ext i j
      simp only [Zr, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply,
        smul_eq_mul]
      apply Complex.ext
      · simp; ring
      · simp
    have hZr_psd : Zr.PosSemidef := by
      apply posSemidef_of_map_ofReal
      rw [hZr_map]
      exact (hZ.add (posSemidef_map_conj hZ)).smul (ofReal_nonneg_iff.mpr (by norm_num))
    have hconj_dil :
        (Matrix.hermitianDilationFin (A.map Complex.ofReal - α • 1)).map (starRingEnd ℂ) =
          Matrix.hermitianDilationFin (A.map Complex.ofReal - (starRingEnd ℂ α) • 1) := by
      ext i j
      rw [Matrix.hermitianDilationFin_def, Matrix.hermitianDilationFin_def,
        Matrix.hermitianDilationBlock_def, Matrix.hermitianDilationBlock_def,
        Matrix.map_apply, submatrix_apply, submatrix_apply]
      set e := (finSumFinEquiv.trans (finCongr (two_mul n).symm)).symm
      rcases e i with i' | i' <;> rcases e j with j' | j' <;>
        (by_cases hij : i' = j' <;> simp [fromBlocks, hij])
    have hL_conj : (Z.map (starRingEnd ℂ) + (s : ℂ) • 1 -
        Matrix.hermitianDilationFin
          (A.map Complex.ofReal - (starRingEnd ℂ α) • 1)).PosSemidef := by
      have hmap : (Z + (s : ℂ) • 1 -
            Matrix.hermitianDilationFin (A.map Complex.ofReal - α • 1)).map (starRingEnd ℂ) =
          Z.map (starRingEnd ℂ) + (s : ℂ) • 1 -
            Matrix.hermitianDilationFin (A.map Complex.ofReal - (starRingEnd ℂ α) • 1) := by
        rw [← hconj_dil]
        ext i j
        by_cases hij : i = j <;> simp [hij]
      rw [← hmap]
      exact posSemidef_map_conj hL
    have hdil_avg :
        ((1 / 2 : ℝ) : ℂ) • (Matrix.hermitianDilationFin (A.map Complex.ofReal - α • 1) +
          Matrix.hermitianDilationFin
            (A.map Complex.ofReal - (starRingEnd ℂ α) • 1)) =
        Matrix.hermitianDilationFin (A.map Complex.ofReal - (α.re : ℂ) • 1) := by
      ext i j
      rw [Matrix.hermitianDilationFin_def, Matrix.hermitianDilationFin_def,
        Matrix.hermitianDilationFin_def, Matrix.hermitianDilationBlock_def,
        Matrix.hermitianDilationBlock_def, Matrix.hermitianDilationBlock_def,
        Matrix.smul_apply, Matrix.add_apply, submatrix_apply, submatrix_apply, submatrix_apply,
        smul_eq_mul]
      set e := (finSumFinEquiv.trans (finCongr (two_mul n).symm)).symm
      rcases e i with i' | i' <;> rcases e j with j' | j'
      · simp [fromBlocks]
      · by_cases hij : i' = j'
        · apply Complex.ext
          · simp [fromBlocks, hij]; ring
          · simp [fromBlocks, hij]
        · apply Complex.ext
          · simp [fromBlocks, hij]; ring
          · simp [fromBlocks, hij]
      · by_cases hij : i' = j'
        · apply Complex.ext
          · simp [fromBlocks, hij]; ring
          · simp [fromBlocks, hij]
        · apply Complex.ext
          · simp [fromBlocks, hij]; ring
          · simp [fromBlocks, hij]
      · simp [fromBlocks]
    have hL_real : (Zr.map Complex.ofReal + (s : ℂ) • 1 -
        Matrix.hermitianDilationFin (A.map Complex.ofReal - (α.re : ℂ) • 1)).PosSemidef := by
      have heq : Zr.map Complex.ofReal + (s : ℂ) • 1 -
            Matrix.hermitianDilationFin (A.map Complex.ofReal - (α.re : ℂ) • 1) =
          ((1 / 2 : ℝ) : ℂ) •
            ((Z + (s : ℂ) • 1 - Matrix.hermitianDilationFin (A.map Complex.ofReal - α • 1)) +
              (Z.map (starRingEnd ℂ) + (s : ℂ) • 1 -
                Matrix.hermitianDilationFin
                  (A.map Complex.ofReal - (starRingEnd ℂ α) • 1))) := by
        rw [hZr_map, ← hdil_avg]
        ext i j; simp; ring
      rw [heq]
      exact (hL.add hL_conj).smul (ofReal_nonneg_iff.mpr (by norm_num))
    have htr_Zr : Zr.trace = Z.trace.re := by
      simp [Zr, Matrix.trace, Complex.re_sum]
    exact ⟨ht0, Zr, s, α.re, hZr_psd, hL_real, htr_Zr ▸ htr⟩
  · rintro t ⟨ht0, Z, s, α, hZ, hL, htr⟩
    refine hC.2 ⟨ht0, Z.map Complex.ofReal, s, (α : ℂ), posSemidef_map_ofReal hZ, hL, ?_⟩
    simpa [Matrix.trace, Complex.re_sum] using htr

end SDPRepresentations

end Papers.arxiv_2111_11855
