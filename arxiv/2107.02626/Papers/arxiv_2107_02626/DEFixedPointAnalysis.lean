module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, Cunhua Pan,
   Ahmet Elbir, Van Nguyen, Pandelis Kourtessis, Symeon Chatzinotas, "Asymptotic Analysis of
   Max-Min Weighted SINR for IRS-Assisted MISO Systems with Hardware Impairments",
   arXiv:2107.02626 (v1), https://arxiv.org/abs/2107.02626. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_02626.ReceiverAndDE

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import PaperLib.Analysis.Matrix.Loewner.Basic
import Papers.arxiv_2107_02626.HilbertContraction

/-!
# Analytical Properties of the Coupled Deterministic-Equivalent Fixed Point

This module establishes positivity, trace bounds, antitonicity in the power vector $\mathbf{p}$,
and quantitative strict sub-homogeneity (Yates scaling gap) for `deDeltaTrueFixedPoint` from
`ReceiverAndDE.lean`, supporting the fully coupled Proposition 2 power-optimization analysis
for `arXiv:2107.02626v1`.
-/

public section

namespace Papers.arxiv_2107_02626

open Matrix Complex BigOperators ProbabilityTheory
open scoped ComplexOrder MatrixOrder

section DEFixedPointAnalysis

variable {M K : ℕ}

private lemma posSemidef_sum {ι n : Type*} (s : Finset ι)
    {f : ι → Matrix n n ℂ} (hf : ∀ i ∈ s, (f i).PosSemidef) :
    (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma leaveOneOutRescaledCov_posSemidef' {κUE : ℝ} (hκUE : 0 ≤ κUE) {p : Fin K → ℝ}
    (hp : ∀ i, 0 ≤ p i) {R : Fin K → Matrix (Fin M) (Fin M) ℂ} (hR : ∀ i, (R i).PosSemidef)
    (j i : Fin K) : (leaveOneOutRescaledCov κUE p R j i).PosSemidef := by
  rw [leaveOneOutRescaledCov_def]
  split_ifs
  · exact Matrix.PosSemidef.zero
  · exact (hR i).smul (RCLike.ofReal_nonneg.mpr (mul_nonneg (hp i) (by linarith)))

private lemma posSemidef_le_trace_smul_one {M : ℕ} {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.PosSemidef) :
    A ≤ ((A.trace.re : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) := by
  classical
  obtain ⟨X, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  have htr : (star X * X).trace.re = ∑ a : Fin M, ∑ b : Fin M, ‖X a b‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, Matrix.star_eq_conjTranspose]
    calc
      ∑ b : Fin M, ((Xᴴ * X) b b).re
        = ∑ b : Fin M, ∑ c : Fin M, ‖X c b‖ ^ 2 := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Matrix.mul_apply, Complex.re_sum]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Matrix.conjTranspose_apply, mul_comm, Complex.star_def, Complex.mul_conj']
          norm_cast
      _ = ∑ c : Fin M, ∑ b : Fin M, ‖X c b‖ ^ 2 := Finset.sum_comm
  have h1h : ((((star X * X).trace.re : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.conjTranspose_one]
  have hHerm : ((((star X * X).trace.re : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) -
      star X * X).IsHermitian := h1h.sub hA.isHermitian
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v ↦ ?_
  · have hre_le : (star v ⬝ᵥ ((star X * X) *ᵥ v)).re ≤
        (star X * X).trace.re * (∑ b : Fin M, ‖v b‖ ^ 2) := by
      have hv_eq : star v ⬝ᵥ ((star X * X) *ᵥ v) =
          ((∑ a : Fin M, ‖(X *ᵥ v) a‖ ^ 2 : ℝ) : ℂ) := by
        rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, Matrix.star_eq_conjTranspose,
          ← Matrix.star_mulVec]
        simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [mul_comm, Complex.mul_conj']; norm_cast
      rw [hv_eq, Complex.ofReal_re, htr, Finset.sum_mul]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun b ↦ ‖X a b‖) (fun b ↦ ‖v b‖)
      have hle : ‖(X *ᵥ v) a‖ ≤ ∑ b : Fin M, ‖X a b‖ * ‖v b‖ := by
        rw [Matrix.mulVec, dotProduct]
        exact (norm_sum_le _ _).trans_eq (by simp)
      exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans hcs
    have h1_re : (star v ⬝ᵥ (((((star X * X).trace.re : ℝ) : ℂ) •
        (1 : Matrix (Fin M) (Fin M) ℂ)) *ᵥ v)).re =
        (star X * X).trace.re * (∑ b : Fin M, ‖v b‖ ^ 2) := by
      rw [← quadFormReal_def, quadFormReal_smul_real, quadFormReal_one]
    have hdiff_re : 0 ≤ (star v ⬝ᵥ (((((star X * X).trace.re : ℝ) : ℂ) •
        (1 : Matrix (Fin M) (Fin M) ℂ) - star X * X) *ᵥ v)).re := by
      rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, h1_re]
      linarith
    have him : (star v ⬝ᵥ (((((star X * X).trace.re : ℝ) : ℂ) •
        (1 : Matrix (Fin M) (Fin M) ℂ) - star X * X) *ᵥ v)).im = 0 :=
      Complex.conj_eq_iff_im.mp (hHerm.star_dotProduct_mulVec_comm v v)
    exact Complex.nonneg_iff.mpr ⟨hdiff_re, him.symm⟩

/-- For a nonzero positive semidefinite complex matrix,
$\mathrm{Re}\,\mathrm{tr}(\mathbf{A}) > 0$. -/
theorem trace_re_pos_of_posSemidef_ne_zero {M : ℕ} {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.PosSemidef) (hAne : A ≠ 0) : 0 < A.trace.re := by
  classical
  obtain ⟨X, hX⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  have hXne : X ≠ 0 := fun h0 ↦ hAne (by rw [hX, h0, mul_zero])
  have htr : A.trace.re = ∑ a : Fin M, ∑ b : Fin M, ‖X a b‖ ^ 2 := by
    rw [hX]
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, Matrix.star_eq_conjTranspose]
    calc
      ∑ b : Fin M, ((Xᴴ * X) b b).re
        = ∑ b : Fin M, ∑ a : Fin M, ‖X a b‖ ^ 2 := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Matrix.mul_apply, Complex.re_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Matrix.conjTranspose_apply, mul_comm, Complex.star_def, Complex.mul_conj']
          norm_cast
      _ = ∑ a : Fin M, ∑ b : Fin M, ‖X a b‖ ^ 2 := Finset.sum_comm
  rw [htr]
  obtain ⟨a, b, hab⟩ : ∃ a b : Fin M, X a b ≠ 0 := by
    by_contra h0; push Not at h0; exact hXne (Matrix.ext h0)
  have hpos : 0 < ∑ b' : Fin M, ‖X a b'‖ ^ 2 :=
    Finset.sum_pos' (fun b' _ ↦ sq_nonneg _)
      ⟨b, Finset.mem_univ b, sq_pos_of_pos (norm_pos_iff.mpr hab)⟩
  exact Finset.sum_pos' (fun a' _ ↦ Finset.sum_nonneg fun b' _ ↦ sq_nonneg _)
    ⟨a, Finset.mem_univ a, hpos⟩

/-- Uniform upper bound on `deDeltaTrueFixedPoint`:
$\delta_i^{\mathrm{true}} \le \frac{1}{M \sigma^2}\mathrm{Re}\,\mathrm{tr}(\mathbf{R}_i)$. -/
theorem deDeltaTrueFixedPoint_le_trace_div (hM : 1 ≤ M) {κUE κBS σSq : ℝ}
    (hκUE : 0 ≤ κUE) (hκBS : 0 ≤ κBS) (hσ : 0 < σSq) {p : Fin K → ℝ} (hp : ∀ i, 0 ≤ p i)
    {R : Fin K → Matrix (Fin M) (Fin M) ℂ} (hR : ∀ i, (R i).PosSemidef) (j i : Fin K) :
    deDeltaTrueFixedPoint κUE κBS σSq p R j i ≤ (1 / ((M : ℝ) * σSq)) * (R i).trace.re := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hRt := fun l ↦ leaveOneOutRescaledCov_posSemidef' hκUE hp hR j l
  have hS := detRxDistortionMatrix_posSemidef hκBS hp hR
  have hT_le : deResolventTrueMatrix κUE κBS σSq p (deDeltaTrueFixedPoint κUE κBS σSq p R j) R j ≤
      ((σSq⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) := by
    rw [deResolventTrueMatrix_deDeltaTrueFixedPoint hM hκUE hκBS hσ hp hR j]
    exact detEquivResolvent_le_inv_smul_one hRt hS hσ
      (detEquivFixedPoint_nonneg hM hRt hS hσ)
  have hnn : 0 ≤ (R i * (((σSq⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) -
      deResolventTrueMatrix κUE κBS σSq p
        (deDeltaTrueFixedPoint κUE κBS σSq p R j) R j)).trace.re :=
    trace_mul_re_nonneg_of_posSemidef (hR i) (Matrix.le_iff.mp hT_le)
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul] at hnn
  rw [deDeltaTrueFixedPoint_eq hM hκUE hκBS hσ hp hR j i, deDeltaParam_def, Fintype.card_fin]
  have hle : (R i * deResolventTrueMatrix κUE κBS σSq p
      (deDeltaTrueFixedPoint κUE κBS σSq p R j) R j).trace.re ≤ σSq⁻¹ * (R i).trace.re := by
    linarith
  calc
    (1 / (M : ℝ)) * (R i * deResolventTrueMatrix κUE κBS σSq p
        (deDeltaTrueFixedPoint κUE κBS σSq p R j) R j).trace.re
      ≤ (1 / (M : ℝ)) * (σSq⁻¹ * (R i).trace.re) :=
        mul_le_mul_of_nonneg_left hle (one_div_nonneg.mpr hM_pos.le)
    _ = (1 / ((M : ℝ) * σSq)) * (R i).trace.re := by ring

/-- Loewner upper bound on `deResolventTrueInvMatrix` in terms of traces of $\mathbf{R}_i$. -/
theorem deResolventTrueInvMatrix_le_smul_one (hM : 1 ≤ M) {κUE κBS σSq : ℝ}
    (hκUE : 0 ≤ κUE) (hκBS : 0 ≤ κBS) (_hσ : 0 < σSq) {p δ : Fin K → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hδ : ∀ i, 0 ≤ δ i)
    {R : Fin K → Matrix (Fin M) (Fin M) ℂ} (hR : ∀ i, (R i).PosSemidef) (j : Fin K) :
    deResolventTrueInvMatrix κUE κBS σSq p δ R j ≤
      (((1 / (M : ℝ)) * ∑ i : Fin K, p i * ((1 + κUE + κBS) * (R i).trace.re) + σSq : ℝ) : ℂ) •
        (1 : Matrix (Fin M) (Fin M) ℂ) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hR_le : ∀ i : Fin K,
      R i ≤ (((R i).trace.re : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) :=
    fun i ↦ posSemidef_le_trace_smul_one (hR i)
  have hH_le : ∀ i : Fin K,
      Matrix.hadamard 1 (R i) ≤ (((R i).trace.re : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) :=
    fun i ↦ by
      have hHpsd : (Matrix.hadamard 1 (R i)).PosSemidef :=
        Matrix.PosSemidef.hadamard Matrix.PosSemidef.one (hR i)
      simpa only [trace_hadamard_one] using posSemidef_le_trace_smul_one hHpsd
  have h1 : (∑ i ∈ Finset.univ.erase j,
      (((p i * (1 + κUE)) / ((Fintype.card (Fin M) : ℝ) *
        (1 + p i * (1 + κUE) * δ i)) : ℝ) : ℂ) • R i) ≤
      (((1 / (M : ℝ)) * ∑ i : Fin K, p i * ((1 + κUE) * (R i).trace.re) : ℝ) : ℂ) •
        (1 : Matrix (Fin M) (Fin M) ℂ) := by
    rw [Fintype.card_fin]
    have hsum_le : (∑ i ∈ Finset.univ.erase j,
        (((p i * (1 + κUE)) / ((M : ℝ) * (1 + p i * (1 + κUE) * δ i)) : ℝ) : ℂ) • R i) ≤
        ∑ i ∈ Finset.univ.erase j,
          (((p i * (1 + κUE)) / (M : ℝ) * (R i).trace.re : ℝ) : ℂ) •
            (1 : Matrix (Fin M) (Fin M) ℂ) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hden_ge : 1 ≤ 1 + p i * (1 + κUE) * δ i := by
        have := hp i; have := hδ i; nlinarith [mul_nonneg (hp i) (by linarith : 0 ≤ 1 + κUE)]
      have hcoeff_nn : 0 ≤ (p i * (1 + κUE)) / ((M : ℝ) * (1 + p i * (1 + κUE) * δ i)) :=
        div_nonneg (mul_nonneg (hp i) (by linarith)) (mul_nonneg hM_pos.le (by linarith))
      have hcoeff_le : (p i * (1 + κUE)) / ((M : ℝ) * (1 + p i * (1 + κUE) * δ i)) ≤
          (p i * (1 + κUE)) / (M : ℝ) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, ← mul_assoc]
        exact mul_le_of_le_one_right (div_nonneg (mul_nonneg (hp i) (by linarith)) hM_pos.le)
          (inv_le_one_of_one_le₀ hden_ge)
      have htr_nn : 0 ≤ (R i).trace.re :=
        (Complex.nonneg_iff.mp (hR i).trace_nonneg).1
      calc
        (((p i * (1 + κUE)) / ((M : ℝ) * (1 + p i * (1 + κUE) * δ i)) : ℝ) : ℂ) • R i
          ≤ (((p i * (1 + κUE)) / ((M : ℝ) * (1 + p i * (1 + κUE) * δ i)) : ℝ) : ℂ) •
              ((((R i).trace.re : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) := by
            rw [Matrix.le_iff, ← smul_sub]
            exact (Matrix.le_iff.mp (hR_le i)).smul (RCLike.ofReal_nonneg.mpr hcoeff_nn)
        _ ≤ (((p i * (1 + κUE)) / (M : ℝ) * (R i).trace.re : ℝ) : ℂ) •
              (1 : Matrix (Fin M) (Fin M) ℂ) := by
            rw [smul_smul, ← Complex.ofReal_mul, Matrix.le_iff, ← sub_smul, ← Complex.ofReal_sub]
            exact Matrix.PosDef.one.posSemidef.smul (RCLike.ofReal_nonneg.mpr
              (sub_nonneg.mpr (mul_le_mul_of_nonneg_right hcoeff_le htr_nn)))
    refine hsum_le.trans ?_
    have hsub_le : (∑ i ∈ Finset.univ.erase j,
        (((p i * (1 + κUE)) / (M : ℝ) * (R i).trace.re : ℝ) : ℂ) •
          (1 : Matrix (Fin M) (Fin M) ℂ)) ≤
        ∑ i : Fin K, (((p i * (1 + κUE)) / (M : ℝ) * (R i).trace.re : ℝ) : ℂ) •
          (1 : Matrix (Fin M) (Fin M) ℂ) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), le_add_iff_nonneg_left,
        Matrix.le_iff, sub_zero]
      have htr_nn : 0 ≤ (R j).trace.re :=
        (Complex.nonneg_iff.mp (hR j).trace_nonneg).1
      have h1κ : 0 ≤ 1 + κUE := by linarith
      exact Matrix.PosDef.one.posSemidef.smul
        (RCLike.ofReal_nonneg.mpr (mul_nonneg (div_nonneg (mul_nonneg (hp j) h1κ)
          hM_pos.le) htr_nn))
    refine hsub_le.trans_eq ?_
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, Finset.mul_sum]
    congr 1; exact Complex.ofReal_inj.mpr (Finset.sum_congr rfl fun i _ ↦ by ring)
  have h2 : (∑ i : Fin K, (((p i / (Fintype.card (Fin M) : ℝ)) * κBS : ℝ) : ℂ) •
        Matrix.hadamard 1 (R i)) ≤
      (((1 / (M : ℝ)) * ∑ i : Fin K, p i * (κBS * (R i).trace.re) : ℝ) : ℂ) •
        (1 : Matrix (Fin M) (Fin M) ℂ) := by
    rw [Fintype.card_fin]
    have hsum_le : (∑ i : Fin K, (((p i / (M : ℝ)) * κBS : ℝ) : ℂ) • Matrix.hadamard 1 (R i)) ≤
        ∑ i : Fin K, (((p i / (M : ℝ)) * κBS * (R i).trace.re : ℝ) : ℂ) •
          (1 : Matrix (Fin M) (Fin M) ℂ) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Matrix.le_iff]
      have hcoeff_nn : 0 ≤ (p i / (M : ℝ)) * κBS := mul_nonneg (div_nonneg (hp i) hM_pos.le) hκBS
      rw [show (((p i / (M : ℝ)) * κBS * (R i).trace.re : ℝ) : ℂ) •
          (1 : Matrix (Fin M) (Fin M) ℂ) -
          (((p i / (M : ℝ)) * κBS : ℝ) : ℂ) • Matrix.hadamard 1 (R i) =
          (((p i / (M : ℝ)) * κBS : ℝ) : ℂ) •
            ((((R i).trace.re : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) -
              Matrix.hadamard 1 (R i)) by
        rw [smul_sub, smul_smul, Complex.ofReal_mul]]
      exact (Matrix.le_iff.mp (hH_le i)).smul (RCLike.ofReal_nonneg.mpr hcoeff_nn)
    refine hsum_le.trans_eq ?_
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, Finset.mul_sum]
    congr 1; exact Complex.ofReal_inj.mpr (Finset.sum_congr rfl fun i _ ↦ by ring)
  rw [deResolventTrueInvMatrix_def]
  have hadd := add_le_add (add_le_add h1 h2)
    (le_rfl : (σSq : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) ≤ (σSq : ℂ) • 1)
  refine hadd.trans_eq ?_
  rw [← add_smul, ← add_smul, ← Complex.ofReal_add, ← Complex.ofReal_add]
  congr 1; apply Complex.ofReal_inj.mpr
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Lower bound on `deDeltaTrueFixedPoint`:
$\frac{1}{M U(\mathbf{p})}\mathrm{Re}\,\mathrm{tr}(\mathbf{R}_i) \le \delta_i^{\mathrm{true}}$
for $U(\mathbf{p}) = \frac{1}{M}\sum_l p_l(1 + \kappa_{\mathrm{UE}} + \kappa_{\mathrm{BS}})
\mathrm{Re}\,\mathrm{tr}(\mathbf{R}_l) + \sigma^2$. -/
theorem deDeltaTrueFixedPoint_lower_bound (hM : 1 ≤ M) {κUE κBS σSq : ℝ}
    (hκUE : 0 ≤ κUE) (hκBS : 0 ≤ κBS) (hσ : 0 < σSq) {p : Fin K → ℝ} (hp : ∀ i, 0 ≤ p i)
    {R : Fin K → Matrix (Fin M) (Fin M) ℂ} (hR : ∀ i, (R i).PosSemidef) (j i : Fin K) :
    let U : ℝ := (1 / (M : ℝ)) * ∑ l : Fin K, p l * ((1 + κUE + κBS) * (R l).trace.re) + σSq
    (1 / ((M : ℝ) * U)) * (R i).trace.re ≤ deDeltaTrueFixedPoint κUE κBS σSq p R j i := by
  intro U
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hU_pos : 0 < U := by
    have hsum_nn : 0 ≤ ∑ l : Fin K, p l * ((1 + κUE + κBS) * (R l).trace.re) :=
      Finset.sum_nonneg fun l _ ↦ mul_nonneg (hp l) (mul_nonneg (by linarith)
        (Complex.nonneg_iff.mp (hR l).trace_nonneg).1)
    linarith [mul_nonneg (one_div_nonneg.mpr hM_pos.le) hsum_nn]
  have hδ_nn := fun l ↦ deDeltaTrueFixedPoint_nonneg hM hκUE hκBS hσ hp hR j l
  have hinv_le : deResolventTrueInvMatrix κUE κBS σSq p
      (deDeltaTrueFixedPoint κUE κBS σSq p R j) R j ≤
      ((U : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) :=
    deResolventTrueInvMatrix_le_smul_one hM hκUE hκBS hσ hp hδ_nn hR j
  have hpd : (deResolventTrueInvMatrix κUE κBS σSq p
      (deDeltaTrueFixedPoint κUE κBS σSq p R j) R j).PosDef :=
    deResolventTrueInvMatrix_posDef hκUE hκBS hσ hp hδ_nn hR j
  have hUinv : (((U : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹ =
      ((U⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hU_pos.ne', Complex.ofReal_one, one_smul]
  have hT_ge : ((U⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) ≤
      deResolventTrueMatrix κUE κBS σSq p (deDeltaTrueFixedPoint κUE κBS σSq p R j) R j := by
    rw [deResolventTrueMatrix_def, ← hUinv]
    exact hpd.inv_le_inv hinv_le
  have hnn : 0 ≤ (R i * (deResolventTrueMatrix κUE κBS σSq p
      (deDeltaTrueFixedPoint κUE κBS σSq p R j) R j -
      ((U⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))).trace.re :=
    trace_mul_re_nonneg_of_posSemidef (hR i) (Matrix.le_iff.mp hT_ge)
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul] at hnn
  rw [deDeltaTrueFixedPoint_eq hM hκUE hκBS hσ hp hR j i, deDeltaParam_def, Fintype.card_fin]
  have hge : U⁻¹ * (R i).trace.re ≤ (R i * deResolventTrueMatrix κUE κBS σSq p
      (deDeltaTrueFixedPoint κUE κBS σSq p R j) R j).trace.re := by linarith
  calc
    (1 / ((M : ℝ) * U)) * (R i).trace.re = (1 / (M : ℝ)) * (U⁻¹ * (R i).trace.re) := by
      ring_nf
    _ ≤ (1 / (M : ℝ)) * (R i * deResolventTrueMatrix κUE κBS σSq p
        (deDeltaTrueFixedPoint κUE κBS σSq p R j) R j).trace.re :=
        mul_le_mul_of_nonneg_left hge (one_div_nonneg.mpr hM_pos.le)

/-- Strict positivity of `deDeltaTrueFixedPoint` when $\mathbf{R}_i \neq 0$. -/
theorem deDeltaTrueFixedPoint_pos (hM : 1 ≤ M) {κUE κBS σSq : ℝ}
    (hκUE : 0 ≤ κUE) (hκBS : 0 ≤ κBS) (hσ : 0 < σSq) {p : Fin K → ℝ} (hp : ∀ i, 0 ≤ p i)
    {R : Fin K → Matrix (Fin M) (Fin M) ℂ} (hR : ∀ i, (R i).PosSemidef)
    {j i : Fin K} (hRne : R i ≠ 0) :
    0 < deDeltaTrueFixedPoint κUE κBS σSq p R j i := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hsum_nn : 0 ≤ ∑ l : Fin K, p l * ((1 + κUE + κBS) * (R l).trace.re) :=
    Finset.sum_nonneg fun l _ ↦ mul_nonneg (hp l) (mul_nonneg (by linarith)
      (Complex.nonneg_iff.mp (hR l).trace_nonneg).1)
  have hU_pos : 0 < (1 / (M : ℝ)) *
      ∑ l : Fin K, p l * ((1 + κUE + κBS) * (R l).trace.re) + σSq := by
    linarith [mul_nonneg (one_div_nonneg.mpr hM_pos.le) hsum_nn]
  have hlb := deDeltaTrueFixedPoint_lower_bound hM hκUE hκBS hσ hp hR j i
  have htr := trace_re_pos_of_posSemidef_ne_zero (hR i) hRne
  exact lt_of_lt_of_le (mul_pos (one_div_pos.mpr (mul_pos hM_pos hU_pos)) htr) hlb

private lemma deResolventTrueInvMatrix_antitone_delta {κUE κBS σSq : ℝ}
    (hκUE : 0 ≤ κUE) {p δ δ' : Fin K → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hδ : ∀ i, 0 ≤ δ i) (hle : ∀ i, δ i ≤ δ' i)
    {R : Fin K → Matrix (Fin M) (Fin M) ℂ} (hR : ∀ i, (R i).PosSemidef) (j : Fin K) :
    deResolventTrueInvMatrix κUE κBS σSq p δ' R j ≤
      deResolventTrueInvMatrix κUE κBS σSq p δ R j := by
  by_cases hM0 : M = 0
  · subst hM0
    have h0 : deResolventTrueInvMatrix κUE κBS σSq p δ R j -
        deResolventTrueInvMatrix κUE κBS σSq p δ' R j = 0 := Subsingleton.elim _ _
    rw [Matrix.le_iff, h0]
    exact Matrix.PosSemidef.zero
  have hM_pos : 0 < (Fintype.card (Fin M) : ℝ) := by simp; omega
  rw [Matrix.le_iff, deResolventTrueInvMatrix_def, deResolventTrueInvMatrix_def,
    show ∀ a b s c : Matrix (Fin M) (Fin M) ℂ, (a + s + c) - (b + s + c) = a - b from
      fun _ _ _ _ ↦ by abel, ← Finset.sum_sub_distrib]
  refine posSemidef_sum _ fun i _ ↦ ?_
  rw [← sub_smul, ← Complex.ofReal_sub]
  have hpi : 0 ≤ p i * (1 + κUE) := mul_nonneg (hp i) (by linarith)
  have hd1 : 0 < (Fintype.card (Fin M) : ℝ) * (1 + p i * (1 + κUE) * δ i) := by
    have := hδ i; have := hp i
    exact mul_pos hM_pos (by nlinarith [mul_nonneg (hp i) (by linarith : 0 ≤ 1 + κUE)])
  have hden_le : (Fintype.card (Fin M) : ℝ) * (1 + p i * (1 + κUE) * δ i) ≤
      (Fintype.card (Fin M) : ℝ) * (1 + p i * (1 + κUE) * δ' i) := by
    gcongr; exact hle i
  have hsub_nn : 0 ≤ (p i * (1 + κUE)) /
      ((Fintype.card (Fin M) : ℝ) * (1 + p i * (1 + κUE) * δ i)) -
      (p i * (1 + κUE)) /
      ((Fintype.card (Fin M) : ℝ) * (1 + p i * (1 + κUE) * δ' i)) :=
    sub_nonneg.mpr (div_le_div_of_nonneg_left hpi hd1 hden_le)
  exact (hR i).smul (RCLike.ofReal_nonneg.mpr hsub_nn)

private lemma deResolventTrueInvMatrix_mono_power {κUE κBS σSq : ℝ}
    (hκUE : 0 ≤ κUE) (hκBS : 0 ≤ κBS) {p p' δ : Fin K → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hδ : ∀ i, 0 ≤ δ i) (hle : ∀ i, p i ≤ p' i)
    {R : Fin K → Matrix (Fin M) (Fin M) ℂ} (hR : ∀ i, (R i).PosSemidef) (j : Fin K) :
    deResolventTrueInvMatrix κUE κBS σSq p δ R j ≤
      deResolventTrueInvMatrix κUE κBS σSq p' δ R j := by
  by_cases hM0 : M = 0
  · subst hM0
    have h0 : deResolventTrueInvMatrix κUE κBS σSq p' δ R j -
        deResolventTrueInvMatrix κUE κBS σSq p δ R j = 0 := Subsingleton.elim _ _
    rw [Matrix.le_iff, h0]
    exact Matrix.PosSemidef.zero
  have hM_pos : 0 < (Fintype.card (Fin M) : ℝ) := by simp; omega
  rw [Matrix.le_iff, deResolventTrueInvMatrix_def, deResolventTrueInvMatrix_def,
    show ∀ a₁ b₁ c a₂ b₂ : Matrix (Fin M) (Fin M) ℂ,
      (a₂ + b₂ + c) - (a₁ + b₁ + c) = (a₂ - a₁) + (b₂ - b₁) from fun _ _ _ _ _ ↦ by abel]
  refine Matrix.PosSemidef.add ?_ ?_
  · rw [← Finset.sum_sub_distrib]
    refine posSemidef_sum _ fun i _ ↦ ?_
    rw [← sub_smul, ← Complex.ofReal_sub]
    have hcoeff_nn : 0 ≤ (p' i * (1 + κUE)) /
        ((Fintype.card (Fin M) : ℝ) * (1 + p' i * (1 + κUE) * δ i)) -
        (p i * (1 + κUE)) /
        ((Fintype.card (Fin M) : ℝ) * (1 + p i * (1 + κUE) * δ i)) := by
      have hp'i : 0 ≤ p' i := (hp i).trans (hle i)
      have h1 : 0 < 1 + p i * (1 + κUE) * δ i := by
        have := hp i; have := hδ i; nlinarith [mul_nonneg (hp i) (by linarith : 0 ≤ 1 + κUE)]
      have h2 : 0 < 1 + p' i * (1 + κUE) * δ i := by
        have := hp'i; have := hδ i; nlinarith [mul_nonneg hp'i (by linarith : 0 ≤ 1 + κUE)]
      rw [sub_nonneg, div_le_div_iff₀ (mul_pos hM_pos h1) (mul_pos hM_pos h2)]
      have hdiff : (p' i - p i) * (1 + κUE) ≥ 0 :=
        mul_nonneg (sub_nonneg.mpr (hle i)) (by linarith)
      nlinarith [mul_nonneg hM_pos.le hdiff]
    exact (hR i).smul (RCLike.ofReal_nonneg.mpr hcoeff_nn)
  · rw [← Finset.sum_sub_distrib]
    refine posSemidef_sum _ fun i _ ↦ ?_
    rw [← sub_smul, ← Complex.ofReal_sub]
    have hHpsd : (Matrix.hadamard 1 (R i)).PosSemidef :=
      Matrix.PosSemidef.hadamard Matrix.PosSemidef.one (hR i)
    have hsub : 0 ≤ (p' i / (Fintype.card (Fin M) : ℝ)) * κBS -
        (p i / (Fintype.card (Fin M) : ℝ)) * κBS := by
      rw [← sub_mul, ← sub_div]
      exact mul_nonneg (div_nonneg (sub_nonneg.mpr (hle i)) (Nat.cast_nonneg _)) hκBS
    exact hHpsd.smul (RCLike.ofReal_nonneg.mpr hsub)

private lemma deDeltaParam_comparison_yates {κUE κBS σSq₁ σSq₂ : ℝ}
    (hκUE : 0 ≤ κUE) (hκBS : 0 ≤ κBS) (hσ₁ : 0 < σSq₁) (hσ₂ : 0 < σSq₂)
    {p₁ p₂ δ₁ δ₂ : Fin K → ℝ}
    (hp₁ : ∀ i, 0 ≤ p₁ i) (hp₂ : ∀ i, 0 ≤ p₂ i)
    (hδ₁ : ∀ i, 0 ≤ δ₁ i) (hδ₂ : ∀ i, 0 ≤ δ₂ i)
    {R : Fin K → Matrix (Fin M) (Fin M) ℂ} (hR : ∀ i, (R i).PosSemidef)
    (hM : 1 ≤ M) (j : Fin K)
    (hle_inv : ∀ x : Fin K → ℝ, (∀ i, 0 ≤ x i) →
      deResolventTrueInvMatrix κUE κBS σSq₁ p₁ x R j ≤
        deResolventTrueInvMatrix κUE κBS σSq₂ p₂ x R j)
    (hfp₁ : ∀ i, δ₁ i = deDeltaParam R (deResolventTrueMatrix κUE κBS σSq₁ p₁ δ₁ R j) i)
    (hfp₂ : ∀ i, δ₂ i = deDeltaParam R (deResolventTrueMatrix κUE κBS σSq₂ p₂ δ₂ R j) i) :
    ∀ i, δ₂ i ≤ δ₁ i := by
  classical
  by_contra hnot
  push Not at hnot
  obtain ⟨i_bad, hi_bad⟩ := hnot
  have hzero : ∀ i, δ₁ i = 0 → δ₂ i = 0 := fun i h0 ↦ by
    have hR0 : R i = 0 ∨ (R i).trace.re = 0 := by
      by_contra hne; push Not at hne
      have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
      have hU : 0 < (1 / (M : ℝ)) * ∑ l : Fin K, p₁ l * ((1 + κUE + κBS) * (R l).trace.re) +
          σSq₁ := by
        have hsum_nn : 0 ≤ ∑ l : Fin K, p₁ l * ((1 + κUE + κBS) * (R l).trace.re) :=
          Finset.sum_nonneg fun l _ ↦ mul_nonneg (hp₁ l) (mul_nonneg (by linarith)
            (Complex.nonneg_iff.mp (hR l).trace_nonneg).1)
        linarith [mul_nonneg (one_div_nonneg.mpr hM_pos.le) hsum_nn]
      have hinv := deResolventTrueInvMatrix_le_smul_one hM hκUE hκBS hσ₁ hp₁ hδ₁ hR j
      have hUinv : (((((1 / (M : ℝ)) * ∑ l : Fin K,
          p₁ l * ((1 + κUE + κBS) * (R l).trace.re) + σSq₁ : ℝ) : ℂ) •
          (1 : Matrix (Fin M) (Fin M) ℂ)))⁻¹ =
          (((((1 / (M : ℝ)) * ∑ l : Fin K, p₁ l * ((1 + κUE + κBS) * (R l).trace.re) +
            σSq₁)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) := by
        apply Matrix.inv_eq_right_inv
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, ← Complex.ofReal_mul,
          mul_inv_cancel₀ hU.ne', Complex.ofReal_one, one_smul]
      have hT_ge : (((((1 / (M : ℝ)) * ∑ l : Fin K, p₁ l * ((1 + κUE + κBS) * (R l).trace.re) +
          σSq₁)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) ≤
          deResolventTrueMatrix κUE κBS σSq₁ p₁ δ₁ R j := by
        rw [deResolventTrueMatrix_def, ← hUinv]
        exact (deResolventTrueInvMatrix_posDef hκUE hκBS hσ₁ hp₁ hδ₁ hR j).inv_le_inv hinv
      have hnn := trace_mul_re_nonneg_of_posSemidef (hR i) (Matrix.le_iff.mp hT_ge)
      rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, Matrix.mul_smul, Matrix.mul_one,
        Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul] at hnn
      have hpos1 : 0 < (R i * deResolventTrueMatrix κUE κBS σSq₁ p₁ δ₁ R j).trace.re := by
        have htrp := trace_re_pos_of_posSemidef_ne_zero (hR i) hne.1
        have h1 : 0 < ((1 / (M : ℝ)) * ∑ l : Fin K, p₁ l * ((1 + κUE + κBS) * (R l).trace.re) +
            σSq₁)⁻¹ * (R i).trace.re := mul_pos (inv_pos.mpr hU) htrp
        linarith
      have hdp : 0 < deDeltaParam R (deResolventTrueMatrix κUE κBS σSq₁ p₁ δ₁ R j) i := by
        rw [deDeltaParam_def, Fintype.card_fin]
        exact mul_pos (one_div_pos.mpr hM_pos) hpos1
      linarith [hfp₁ i]
    rcases hR0 with hR0 | htr0
    · rw [hfp₂ i, deDeltaParam_def, hR0, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re,
        mul_zero]
    · have hT_le : deResolventTrueMatrix κUE κBS σSq₂ p₂ δ₂ R j ≤
          ((σSq₂⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) := by
        have h1 : ((σSq₂ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) ≤
            deResolventTrueInvMatrix κUE κBS σSq₂ p₂ δ₂ R j := by
          rw [Matrix.le_iff, deResolventTrueInvMatrix_def, add_sub_cancel_right]
          refine Matrix.PosSemidef.add (posSemidef_sum _ fun l _ ↦ ?_)
            (posSemidef_sum _ fun l _ ↦ ?_)
          · have := hp₂ l; have := hδ₂ l
            exact (hR l).smul (RCLike.ofReal_nonneg.mpr (div_nonneg (mul_nonneg (hp₂ l)
              (by linarith)) (mul_nonneg (Nat.cast_nonneg _) (by
                nlinarith [mul_nonneg (hp₂ l) (by linarith : 0 ≤ 1 + κUE)]))))
          · exact (Matrix.PosSemidef.hadamard Matrix.PosSemidef.one (hR l)).smul
              (RCLike.ofReal_nonneg.mpr (mul_nonneg (div_nonneg (hp₂ l) (Nat.cast_nonneg _)) hκBS))
        have hσinv : (((σSq₂ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)))⁻¹ =
            ((σSq₂⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) := by
          apply Matrix.inv_eq_right_inv
          rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
            ← Complex.ofReal_mul, mul_inv_cancel₀ hσ₂.ne', Complex.ofReal_one, one_smul]
        rw [deResolventTrueMatrix_def, ← hσinv]
        exact (Matrix.PosDef.one.smul (RCLike.ofReal_pos.mpr hσ₂)).inv_le_inv h1
      have hnn := trace_mul_re_nonneg_of_posSemidef (hR i) (Matrix.le_iff.mp hT_le)
      rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, Matrix.mul_smul, Matrix.mul_one,
        Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, htr0, mul_zero] at hnn
      have hdp_nn : 0 ≤ deDeltaParam R (deResolventTrueMatrix κUE κBS σSq₂ p₂ δ₂ R j) i :=
        deDeltaParam_nonneg i (hR i)
          (deResolventTrueMatrix_posDef hκUE hκBS hσ₂ hp₂ hδ₂ hR j).posSemidef
      have hdp_le : deDeltaParam R (deResolventTrueMatrix κUE κBS σSq₂ p₂ δ₂ R j) i ≤ 0 := by
        rw [deDeltaParam_def]
        exact mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr (Nat.cast_nonneg _)) (by linarith)
      linarith [hfp₂ i]
  have hi_pos : 0 < δ₁ i_bad := by
    by_contra hle
    have h0 : δ₁ i_bad = 0 := le_antisymm (not_lt.mp hle) (hδ₁ i_bad)
    have h2 : δ₂ i_bad = 0 := hzero i_bad h0
    linarith
  have hne_K : Nonempty (Fin K) := ⟨j⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i : Fin K ↦ if δ₁ i = 0 then (1 : ℝ) else δ₂ i / δ₁ i)
  let r : ℝ := if δ₁ i₀ = 0 then (1 : ℝ) else δ₂ i₀ / δ₁ i₀
  have hr_ge : ∀ i : Fin K, (if δ₁ i = 0 then (1 : ℝ) else δ₂ i / δ₁ i) ≤ r := fun i ↦
    (Finset.le_sup' (fun l : Fin K ↦ if δ₁ l = 0 then (1 : ℝ) else δ₂ l / δ₁ l)
      (Finset.mem_univ i)).trans_eq hi₀
  have hr_gt : 1 < r := by
    have hbad_gt : 1 < δ₂ i_bad / δ₁ i_bad := (one_lt_div hi_pos).mpr hi_bad
    have h1 := hr_ge i_bad
    split_ifs at h1 with h0
    · exact absurd h0 hi_pos.ne'
    · linarith
  have hi₀_ne : δ₁ i₀ ≠ 0 := fun h0 ↦ by
    have hr1 : r = 1 := by simp [r, h0]
    linarith
  have hi₀_pos : 0 < δ₁ i₀ := lt_of_le_of_ne (hδ₁ i₀) (Ne.symm hi₀_ne)
  have hr_eq : δ₂ i₀ = r * δ₁ i₀ := by
    have hr_val : r = δ₂ i₀ / δ₁ i₀ := by simp [r, hi₀_ne]
    rw [hr_val, div_mul_cancel₀ _ hi₀_ne]
  have hle_r : ∀ i : Fin K, δ₂ i ≤ r * δ₁ i := fun i ↦ by
    by_cases h0 : δ₁ i = 0
    · rw [hzero i h0, h0, mul_zero]
    · have h1 := hr_ge i
      simp only [h0, ite_false] at h1
      exact (div_le_iff₀ (lt_of_le_of_ne (hδ₁ i) (Ne.symm h0))).mp h1
  let X : Matrix (Fin M) (Fin M) ℂ := deResolventTrueInvMatrix κUE κBS σSq₁ p₁ δ₁ R j
  let Y : Matrix (Fin M) (Fin M) ℂ := deResolventTrueInvMatrix κUE κBS σSq₁ p₁ (r • δ₁) R j
  let Z : Matrix (Fin M) (Fin M) ℂ := deResolventTrueInvMatrix κUE κBS σSq₂ p₂ δ₂ R j
  have hX_pd : X.PosDef := deResolventTrueInvMatrix_posDef hκUE hκBS hσ₁ hp₁ hδ₁ hR j
  have hYZ : Y ≤ Z :=
    (deResolventTrueInvMatrix_antitone_delta hκUE hp₁ hδ₂ hle_r hR j).trans
      (hle_inv δ₂ hδ₂)
  let A : Matrix (Fin M) (Fin M) ℂ := ((r⁻¹ : ℝ) : ℂ) • X
  have hr_pos : 0 < r := by linarith
  have hA_pd : A.PosDef := by
    rw [show A = r⁻¹ • X from by ext a b; simp [A, Complex.real_smul]]
    exact hX_pd.smul (inv_pos.mpr hr_pos)
  let ε : ℝ := (1 - r⁻¹) * σSq₁
  have hε_pos : 0 < ε := mul_pos (by rw [sub_pos, inv_lt_one_iff₀]; right; exact hr_gt) hσ₁
  have hAY : A + (ε : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) ≤ Y := by
    dsimp only [Y, A, X]
    rw [Matrix.le_iff, deResolventTrueInvMatrix_def, deResolventTrueInvMatrix_def]
    simp only [Pi.smul_apply, smul_eq_mul]
    have hdiff : (∑ i ∈ Finset.univ.erase j,
          (((p₁ i * (1 + κUE)) / ((Fintype.card (Fin M) : ℝ) *
            (1 + p₁ i * (1 + κUE) * (r * δ₁ i))) : ℝ) : ℂ) • R i +
          ∑ i : Fin K, (((p₁ i / (Fintype.card (Fin M) : ℝ)) * κBS : ℝ) : ℂ) •
            Matrix.hadamard 1 (R i) + (σSq₁ : ℂ) • 1) -
        (((r⁻¹ : ℝ) : ℂ) • (∑ i ∈ Finset.univ.erase j,
          (((p₁ i * (1 + κUE)) / ((Fintype.card (Fin M) : ℝ) *
            (1 + p₁ i * (1 + κUE) * δ₁ i)) : ℝ) : ℂ) • R i +
          ∑ i : Fin K, (((p₁ i / (Fintype.card (Fin M) : ℝ)) * κBS : ℝ) : ℂ) •
            Matrix.hadamard 1 (R i) + (σSq₁ : ℂ) • 1) + (ε : ℂ) • 1) =
        (∑ i ∈ Finset.univ.erase j,
          (((p₁ i * (1 + κUE)) / ((Fintype.card (Fin M) : ℝ) *
            (1 + p₁ i * (1 + κUE) * (r * δ₁ i))) -
            r⁻¹ * ((p₁ i * (1 + κUE)) / ((Fintype.card (Fin M) : ℝ) *
            (1 + p₁ i * (1 + κUE) * δ₁ i))) : ℝ) : ℂ) • R i) +
          ((1 - r⁻¹ : ℝ) : ℂ) • ∑ i : Fin K,
            (((p₁ i / (Fintype.card (Fin M) : ℝ)) * κBS : ℝ) : ℂ) • Matrix.hadamard 1 (R i) := by
      have hsum1 : ∑ i ∈ Finset.univ.erase j,
          (((p₁ i * (1 + κUE)) / ((Fintype.card (Fin M) : ℝ) *
            (1 + p₁ i * (1 + κUE) * (r * δ₁ i))) -
            r⁻¹ * ((p₁ i * (1 + κUE)) / ((Fintype.card (Fin M) : ℝ) *
            (1 + p₁ i * (1 + κUE) * δ₁ i))) : ℝ) : ℂ) • R i =
          (∑ i ∈ Finset.univ.erase j,
            (((p₁ i * (1 + κUE)) / ((Fintype.card (Fin M) : ℝ) *
              (1 + p₁ i * (1 + κUE) * (r * δ₁ i))) : ℝ) : ℂ) • R i) -
          ((r⁻¹ : ℝ) : ℂ) • ∑ i ∈ Finset.univ.erase j,
            (((p₁ i * (1 + κUE)) / ((Fintype.card (Fin M) : ℝ) *
              (1 + p₁ i * (1 + κUE) * δ₁ i)) : ℝ) : ℂ) • R i := by
        rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_smul, ← Complex.ofReal_mul, ← sub_smul, ← Complex.ofReal_sub]
      rw [hsum1,
        show ((1 - r⁻¹ : ℝ) : ℂ) • ∑ i : Fin K,
            (((p₁ i / (Fintype.card (Fin M) : ℝ)) * κBS : ℝ) : ℂ) • Matrix.hadamard 1 (R i) =
          (∑ i : Fin K, (((p₁ i / (Fintype.card (Fin M) : ℝ)) * κBS : ℝ) : ℂ) •
            Matrix.hadamard 1 (R i)) -
          ((r⁻¹ : ℝ) : ℂ) • ∑ i : Fin K, (((p₁ i / (Fintype.card (Fin M) : ℝ)) * κBS : ℝ) : ℂ) •
            Matrix.hadamard 1 (R i) from by
          rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]]
      simp only [ε, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, smul_add,
        mul_smul, sub_smul, one_smul]
      abel
    rw [hdiff]
    refine Matrix.PosSemidef.add (posSemidef_sum _ fun i _ ↦ ?_) ?_
    · have hM_pos : (0 : ℝ) < (Fintype.card (Fin M) : ℝ) := by simp; omega
      have h2 : 0 < 1 + p₁ i * (1 + κUE) * (r * δ₁ i) := by
        have := hp₁ i; have := hδ₁ i
        nlinarith [mul_nonneg (hp₁ i) (by linarith : 0 ≤ 1 + κUE), mul_nonneg hr_pos.le (hδ₁ i)]
      have hle_den : 1 + p₁ i * (1 + κUE) * (r * δ₁ i) ≤ r * (1 + p₁ i * (1 + κUE) * δ₁ i) := by
        nlinarith [hr_gt]
      have hcoeff_nn : 0 ≤ (p₁ i * (1 + κUE)) / ((Fintype.card (Fin M) : ℝ) *
          (1 + p₁ i * (1 + κUE) * (r * δ₁ i))) -
          r⁻¹ * ((p₁ i * (1 + κUE)) / ((Fintype.card (Fin M) : ℝ) *
          (1 + p₁ i * (1 + κUE) * δ₁ i))) := by
        have hpi : 0 ≤ p₁ i * (1 + κUE) := mul_nonneg (hp₁ i) (by linarith)
        have hdiv : (1 : ℝ) / (r * (1 + p₁ i * (1 + κUE) * δ₁ i)) ≤
            1 / (1 + p₁ i * (1 + κUE) * (r * δ₁ i)) :=
          one_div_le_one_div_of_le h2 hle_den
        have hmul := mul_le_mul_of_nonneg_left hdiv (div_nonneg hpi hM_pos.le)
        rw [sub_nonneg]
        have h1d : 1 + p₁ i * (1 + κUE) * δ₁ i ≠ 0 := by
          have := hp₁ i; have := hδ₁ i
          positivity
        calc
          r⁻¹ * ((p₁ i * (1 + κUE)) / ((Fintype.card (Fin M) : ℝ) *
              (1 + p₁ i * (1 + κUE) * δ₁ i)))
            = (p₁ i * (1 + κUE) / (Fintype.card (Fin M) : ℝ)) *
                (1 / (r * (1 + p₁ i * (1 + κUE) * δ₁ i))) := by
              field_simp [hr_pos.ne', hM_pos.ne', h1d]
          _ ≤ (p₁ i * (1 + κUE) / (Fintype.card (Fin M) : ℝ)) *
                (1 / (1 + p₁ i * (1 + κUE) * (r * δ₁ i))) := hmul
          _ = (p₁ i * (1 + κUE)) / ((Fintype.card (Fin M) : ℝ) *
              (1 + p₁ i * (1 + κUE) * (r * δ₁ i))) := by
              field_simp [hM_pos.ne', h2.ne']
      exact (hR i).smul (RCLike.ofReal_nonneg.mpr hcoeff_nn)
    · have hSpsd : (∑ i : Fin K, (((p₁ i / (Fintype.card (Fin M) : ℝ)) * κBS : ℝ) : ℂ) •
          Matrix.hadamard 1 (R i)).PosSemidef :=
        posSemidef_sum _ fun i _ ↦
          (Matrix.PosSemidef.hadamard Matrix.PosSemidef.one (hR i)).smul
            (RCLike.ofReal_nonneg.mpr (mul_nonneg (div_nonneg (hp₁ i) (Nat.cast_nonneg _)) hκBS))
      exact hSpsd.smul
        (RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr (inv_le_one_iff₀.mpr (Or.inr hr_gt.le))))
  have hA_le_U : A ≤ ((r⁻¹ * ((1 / (M : ℝ)) * ∑ i : Fin K,
      p₁ i * ((1 + κUE + κBS) * (R i).trace.re) + σSq₁) : ℝ) : ℂ) •
      (1 : Matrix (Fin M) (Fin M) ℂ) := by
    have hX_le := deResolventTrueInvMatrix_le_smul_one hM hκUE hκBS hσ₁ hp₁ hδ₁ hR j
    dsimp only [A]
    rw [Matrix.le_iff, Complex.ofReal_mul, mul_smul, ← smul_sub]
    rw [Matrix.le_iff] at hX_le
    exact hX_le.smul (RCLike.ofReal_nonneg.mpr (inv_nonneg.mpr hr_pos.le))
  let L : ℝ := r⁻¹ * ((1 / (M : ℝ)) * ∑ i : Fin K,
      p₁ i * ((1 + κUE + κBS) * (R i).trace.re) + σSq₁) + 1
  have hL_pos : 0 < L := by
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
    have hsum_nn : 0 ≤ ∑ i : Fin K, p₁ i * ((1 + κUE + κBS) * (R i).trace.re) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp₁ i) (mul_nonneg (by linarith)
        (Complex.nonneg_iff.mp (hR i).trace_nonneg).1)
    have := mul_nonneg (inv_nonneg.mpr hr_pos.le)
      (add_nonneg (mul_nonneg (one_div_nonneg.mpr hM_pos.le) hsum_nn) hσ₁.le)
    linarith
  let c : ℝ := 1 + ε / L
  have hc_gt : 1 < c := by linarith [div_pos hε_pos hL_pos]
  have hcA_le_Z : ((c : ℝ) : ℂ) • A ≤ Z := by
    refine le_trans ?_ (hAY.trans hYZ)
    rw [Matrix.le_iff]
    have hdiff : (A + (ε : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) - ((c : ℝ) : ℂ) • A =
        ((ε / L : ℝ) : ℂ) • (((L : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) - A) := by
      ext a b
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, c,
        Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_div]
      have hLne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL_pos.ne'
      field_simp; ring
    rw [hdiff]
    have hLA : A ≤ ((L : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) := by
      refine hA_le_U.trans ?_
      rw [Matrix.le_iff, ← sub_smul, ← Complex.ofReal_sub]
      have h1 : 0 ≤ L - r⁻¹ * ((1 / (M : ℝ)) * ∑ i : Fin K,
          p₁ i * ((1 + κUE + κBS) * (R i).trace.re) + σSq₁) := by dsimp only [L]; norm_num
      exact Matrix.PosDef.one.posSemidef.smul (RCLike.ofReal_nonneg.mpr h1)
    exact (Matrix.le_iff.mp hLA).smul (RCLike.ofReal_nonneg.mpr (div_pos hε_pos hL_pos).le)
  have hcA_pd : (((c : ℝ) : ℂ) • A).PosDef := by
    rw [show ((c : ℝ) : ℂ) • A = c • A from by ext a b; simp [Complex.real_smul]]
    exact hA_pd.smul (by linarith)
  have hZinv_le : Z⁻¹ ≤ ((c⁻¹ * r : ℝ) : ℂ) • X⁻¹ := by
    refine (hcA_pd.inv_le_inv hcA_le_Z).trans_eq ?_
    rw [show ((c : ℝ) : ℂ) • A = ((c * r⁻¹ : ℝ) : ℂ) • X by
      simp only [A, smul_smul, Complex.ofReal_mul]]
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_nonsing_inv _ hX_pd.det_pos.ne'.isUnit,
      smul_smul, ← Complex.ofReal_mul, show c * r⁻¹ * (c⁻¹ * r) = 1 by field_simp,
      Complex.ofReal_one, one_smul]
  have hnn := trace_mul_re_nonneg_of_posSemidef (hR i₀) (Matrix.le_iff.mp hZinv_le)
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul, Complex.re_ofReal_mul] at hnn
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hδ₂_le : δ₂ i₀ ≤ c⁻¹ * (r * δ₁ i₀) := by
    have htr_le : (R i₀ * Z⁻¹).trace.re ≤ (c⁻¹ * r) * (R i₀ * X⁻¹).trace.re := by linarith
    have hmul := mul_le_mul_of_nonneg_left htr_le (one_div_nonneg.mpr hM_pos.le)
    rw [show (1 / (M : ℝ)) * (R i₀ * Z⁻¹).trace.re = δ₂ i₀ from by
        rw [hfp₂ i₀, deDeltaParam_def, Fintype.card_fin, deResolventTrueMatrix_def],
      show (1 / (M : ℝ)) * ((c⁻¹ * r) * (R i₀ * X⁻¹).trace.re) = c⁻¹ * (r * δ₁ i₀) from by
        rw [hfp₁ i₀, deDeltaParam_def, Fintype.card_fin, deResolventTrueMatrix_def]; ring] at hmul
    exact hmul
  have hcinv_lt : c⁻¹ < 1 := inv_lt_one_iff₀.mpr (Or.inr hc_gt)
  nlinarith [mul_pos hr_pos hi₀_pos]

/-- Antitonicity of `deDeltaTrueFixedPoint` in the power vector $\mathbf{p}$:
increasing transmit powers ($\mathbf{p} \le \mathbf{p}'$) decreases the deterministic-equivalent
trace parameter $\delta_i^{\mathrm{true}}$. -/
theorem deDeltaTrueFixedPoint_antitone (hM : 1 ≤ M) {κUE κBS σSq : ℝ}
    (hκUE : 0 ≤ κUE) (hκBS : 0 ≤ κBS) (hσ : 0 < σSq)
    {p p' : Fin K → ℝ} (hp : ∀ i, 0 ≤ p i) (hle : ∀ i, p i ≤ p' i)
    {R : Fin K → Matrix (Fin M) (Fin M) ℂ} (hR : ∀ i, (R i).PosSemidef) (j i : Fin K) :
    deDeltaTrueFixedPoint κUE κBS σSq p' R j i ≤
      deDeltaTrueFixedPoint κUE κBS σSq p R j i := by
  have hp' : ∀ l, 0 ≤ p' l := fun l ↦ (hp l).trans (hle l)
  exact deDeltaParam_comparison_yates hκUE hκBS hσ hσ hp hp'
    (deDeltaTrueFixedPoint_nonneg hM hκUE hκBS hσ hp hR j)
    (deDeltaTrueFixedPoint_nonneg hM hκUE hκBS hσ hp' hR j)
    hR hM j
    (fun x hx ↦ deResolventTrueInvMatrix_mono_power hκUE hκBS hp hx hle hR j)
    (deDeltaTrueFixedPoint_eq hM hκUE hκBS hσ hp hR j)
    (deDeltaTrueFixedPoint_eq hM hκUE hκBS hσ hp' hR j) i

private lemma resolvent_shift_sub_ge_spectral {M : ℕ} {B : Matrix (Fin M) (Fin M) ℂ}
    (hB_pd : B.PosDef) {U ε : ℝ} (hU : 0 < U) (hε : 0 < ε)
    (hBU : B ≤ ((U : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))
    (hBε : (B - ((ε : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosDef) :
    ((ε / U ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) ≤
      (B - ((ε : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹ - B⁻¹ := by
  classical
  have hBh := hB_pd.isHermitian
  let Q := hBh.eigenvectorUnitary
  let f := hBh.eigenvalues
  let D : Matrix (Fin M) (Fin M) ℂ := Matrix.diagonal (RCLike.ofReal ∘ f)
  have hB_spec : B = Unitary.conjStarAlgAut ℂ (Matrix (Fin M) (Fin M) ℂ) Q D :=
    hBh.spectral_theorem
  have hf_pos : ∀ a : Fin M, 0 < f a := fun a ↦ hB_pd.eigenvalues_pos a
  have hf_le : ∀ a : Fin M, f a ≤ U := fun a ↦ by
    let v : EuclideanSpace ℂ (Fin M) := hBh.eigenvectorBasis a
    have hv := (Matrix.le_iff.mp hBU).dotProduct_mulVec_nonneg (⇑v)
    have h1 : (star ⇑v ⬝ᵥ
        ((((U : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) *ᵥ ⇑v)).re = U := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      have hnorm : star ⇑v ⬝ᵥ ⇑v = 1 := by
        rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
          inner_self_eq_norm_sq_to_K, hBh.eigenvectorBasis.orthonormal.1 a]; simp
      rw [hnorm, mul_one, Complex.ofReal_re]
    have h2 : (star ⇑v ⬝ᵥ (B *ᵥ ⇑v)).re = f a := by
      simpa [v] using (hBh.eigenvalues_eq a).symm
    have hre : 0 ≤ (star ⇑v ⬝ᵥ
        (((((U : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) - B) *ᵥ ⇑v)).re :=
      (Complex.nonneg_iff.mp hv).1
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, h1, h2] at hre
    linarith
  have hf_gt_ε : ∀ a : Fin M, ε < f a := fun a ↦ by
    let v : EuclideanSpace ℂ (Fin M) := hBh.eigenvectorBasis a
    have hnorm : star ⇑v ⬝ᵥ ⇑v = 1 := by
      rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
        inner_self_eq_norm_sq_to_K, hBh.eigenvectorBasis.orthonormal.1 a]; simp
    have hv_ne : (⇑v : Fin M → ℂ) ≠ 0 := fun h0 ↦ by simp [h0] at hnorm
    have hv := hBε.dotProduct_mulVec_pos hv_ne
    have h1 : (star ⇑v ⬝ᵥ
        ((((ε : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) *ᵥ ⇑v)).re = ε := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hnorm, mul_one,
        Complex.ofReal_re]
    have h2 : (star ⇑v ⬝ᵥ (B *ᵥ ⇑v)).re = f a := by
      simpa [v] using (hBh.eigenvalues_eq a).symm
    have hre : 0 < (star ⇑v ⬝ᵥ
        ((B - (((ε : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))) *ᵥ ⇑v)).re :=
      (Complex.pos_iff.mp hv).1
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, h1, h2] at hre
    linarith
  let C : Matrix (Fin M) (Fin M) ℂ := B - ((ε : ℝ) : ℂ) • 1
  have hC_spec : C = Unitary.conjStarAlgAut ℂ (Matrix (Fin M) (Fin M) ℂ) Q
      (Matrix.diagonal fun a ↦ ((f a - ε : ℝ) : ℂ)) := by
    rw [show C = B - ((ε : ℝ) : ℂ) • 1 from rfl]
    conv_lhs => rw [hB_spec, ← map_one (Unitary.conjStarAlgAut ℂ (Matrix (Fin M) (Fin M) ℂ) Q),
      ← map_smul, ← map_sub]
    congr 1; ext a b; by_cases hab : a = b <;> simp [D, hab]
  have hBinv_spec : B⁻¹ = Unitary.conjStarAlgAut ℂ (Matrix (Fin M) (Fin M) ℂ) Q
      (Matrix.diagonal fun a ↦ (((f a)⁻¹ : ℝ) : ℂ)) := by
    apply Matrix.inv_eq_right_inv
    rw [hB_spec, ← map_mul, ← map_one (Unitary.conjStarAlgAut ℂ (Matrix (Fin M) (Fin M) ℂ) Q)]
    congr 1; ext a b; by_cases hab : a = b
    · subst hab; simp [D, (hf_pos a).ne']
    · simp [D, hab]
  have hCinv_spec : C⁻¹ = Unitary.conjStarAlgAut ℂ (Matrix (Fin M) (Fin M) ℂ) Q
      (Matrix.diagonal fun a ↦ (((f a - ε)⁻¹ : ℝ) : ℂ)) := by
    apply Matrix.inv_eq_right_inv
    rw [hC_spec, ← map_mul, ← map_one (Unitary.conjStarAlgAut ℂ (Matrix (Fin M) (Fin M) ℂ) Q)]
    congr 1; ext a b; by_cases hab : a = b
    · subst hab
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul,
        Finset.sum_ite_eq', Matrix.one_apply_eq]
      simp only [Finset.mem_univ, ↓reduceIte]
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (sub_ne_zero.mpr (hf_gt_ε a).ne'),
        Complex.ofReal_one]
    · simp [hab]
  rw [show (B - ((ε : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹ - B⁻¹ = C⁻¹ - B⁻¹ from rfl,
    Matrix.le_iff]
  have hconj_eq : C⁻¹ - B⁻¹ - ((ε / U ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) =
      Unitary.conjStarAlgAut ℂ (Matrix (Fin M) (Fin M) ℂ) Q
        (Matrix.diagonal fun a ↦ (((f a - ε)⁻¹ - (f a)⁻¹ - ε / U ^ 2 : ℝ) : ℂ)) := by
    conv_lhs =>
      rw [hCinv_spec, hBinv_spec,
        ← map_one (Unitary.conjStarAlgAut ℂ (Matrix (Fin M) (Fin M) ℂ) Q),
        ← map_smul, ← map_sub, ← map_sub]
    congr 1; ext a b; by_cases hab : a = b <;> simp [hab]
  rw [hconj_eq, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
  refine Matrix.PosSemidef.mul_mul_conjTranspose_same (Matrix.PosSemidef.diagonal fun a ↦ ?_) _
  refine RCLike.ofReal_nonneg.mpr ?_
  have hfa := hf_pos a
  have hfaε : 0 < f a - ε := sub_pos.mpr (hf_gt_ε a)
  have hU_sq : 0 < U ^ 2 := sq_pos_of_pos hU
  have hprod_le : (f a - ε) * f a ≤ U ^ 2 := by
    have h1 : f a - ε ≤ U := by linarith [hf_le a]
    have h2 : f a ≤ U := hf_le a
    nlinarith
  have hid : (f a - ε)⁻¹ - (f a)⁻¹ = ε / ((f a - ε) * f a) := by
    field_simp [hfaε.ne', hfa.ne']; ring
  rw [hid]
  exact sub_nonneg.mpr (div_le_div_of_nonneg_left hε.le (mul_pos hfaε hfa) hprod_le)

/-- Quantitative strict scaling gap for `deDeltaTrueFixedPoint`:
for $c > 1$, scaling $\mathbf{p}$ by $c$ strictly increases $p_j \delta_j(\mathbf{p})$ whenever
$\mathbf{R}_j \neq 0$, with explicit quantitative lower bound in terms of $U(\mathbf{p})$. -/
theorem deDeltaTrueFixedPoint_scale_sub_ge (hM : 1 ≤ M) {κUE κBS σSq : ℝ}
    (hκUE : 0 ≤ κUE) (hκBS : 0 ≤ κBS) (hσ : 0 < σSq)
    {p : Fin K → ℝ} (hp : ∀ i, 0 ≤ p i)
    {R : Fin K → Matrix (Fin M) (Fin M) ℂ} (hR : ∀ i, (R i).PosSemidef)
    {c : ℝ} (hc : 1 < c) (j : Fin K) :
    let U : ℝ := (1 / (M : ℝ)) * ∑ l : Fin K, p l * ((1 + κUE + κBS) * (R l).trace.re) + σSq
    ((1 - c⁻¹) * σSq / U ^ 2) * ((1 / (M : ℝ)) * (R j).trace.re) ≤
      c * deDeltaTrueFixedPoint κUE κBS σSq (c • p) R j j -
        deDeltaTrueFixedPoint κUE κBS σSq p R j j := by
  intro U
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hc_pos : 0 < c := by linarith
  have hcp : ∀ i, 0 ≤ (c • p) i := fun i ↦ mul_nonneg hc_pos.le (hp i)
  let δ₀ : Fin K → ℝ := deDeltaTrueFixedPoint κUE κBS σSq p R j
  let δ₁ : Fin K → ℝ := c • deDeltaTrueFixedPoint κUE κBS σSq (c • p) R j
  have hδ₀_nn : ∀ i, 0 ≤ δ₀ i := deDeltaTrueFixedPoint_nonneg hM hκUE hκBS hσ hp hR j
  have hδ₁_nn : ∀ i, 0 ≤ δ₁ i := fun i ↦
    mul_nonneg hc_pos.le (deDeltaTrueFixedPoint_nonneg hM hκUE hκBS hσ hcp hR j i)
  have hσ_sub : 0 < c⁻¹ * σSq := mul_pos (inv_pos.mpr hc_pos) hσ
  have hfp₀ : ∀ i, δ₀ i = deDeltaParam R (deResolventTrueMatrix κUE κBS σSq p δ₀ R j) i :=
    deDeltaTrueFixedPoint_eq hM hκUE hκBS hσ hp hR j
  have hfp₁ : ∀ i, δ₁ i =
      deDeltaParam R (deResolventTrueMatrix κUE κBS (c⁻¹ * σSq) p δ₁ R j) i := fun i ↦ by
    have heq := deDeltaTrueFixedPoint_eq hM hκUE hκBS hσ hcp hR j i
    have hU_pd := deResolventTrueInvMatrix_posDef hκUE hκBS hσ_sub hp hδ₁_nn hR j
    have hsc := deResolventTrueMatrix_scale (κUE := κUE) (κBS := κBS) (σSq := c⁻¹ * σSq)
      (p := p) (δ := δ₁) (R := R) (j := j) hc_pos.ne' hU_pd.isUnit
    rw [show c * (c⁻¹ * σSq) = σSq by field_simp,
      show c⁻¹ • δ₁ = deDeltaTrueFixedPoint κUE κBS σSq (c • p) R j by
        ext l; simp [δ₁, inv_mul_cancel_left₀ hc_pos.ne']] at hsc
    change c * deDeltaTrueFixedPoint κUE κBS σSq (c • p) R j i =
      deDeltaParam R (deResolventTrueMatrix κUE κBS (c⁻¹ * σSq) p δ₁ R j) i
    rw [heq, hsc, deDeltaParam_def, deDeltaParam_def,
      Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← Complex.ofReal_inv,
      Complex.re_ofReal_mul]
    field_simp
  have hinv_le : ∀ x : Fin K → ℝ, (∀ i, 0 ≤ x i) →
      deResolventTrueInvMatrix κUE κBS (c⁻¹ * σSq) p x R j ≤
        deResolventTrueInvMatrix κUE κBS σSq p x R j := fun x _ ↦ by
    rw [Matrix.le_iff, deResolventTrueInvMatrix_def, deResolventTrueInvMatrix_def,
      show ∀ a b d₁ d₂ : Matrix (Fin M) (Fin M) ℂ, (a + b + d₂) - (a + b + d₁) = d₂ - d₁ from
        fun _ _ _ _ ↦ by abel, ← sub_smul, ← Complex.ofReal_sub]
    have hsub_nn : 0 ≤ σSq - c⁻¹ * σSq := by
      have : c⁻¹ ≤ 1 := (inv_le_one_iff₀.mpr (Or.inr hc.le))
      nlinarith
    exact Matrix.PosDef.one.posSemidef.smul (RCLike.ofReal_nonneg.mpr hsub_nn)
  have hδ_le : ∀ i, δ₀ i ≤ δ₁ i :=
    deDeltaParam_comparison_yates hκUE hκBS hσ_sub hσ hp hp hδ₁_nn hδ₀_nn hR hM j
      hinv_le hfp₁ hfp₀
  let B : Matrix (Fin M) (Fin M) ℂ := deResolventTrueInvMatrix κUE κBS σSq p δ₀ R j
  let A : Matrix (Fin M) (Fin M) ℂ := deResolventTrueInvMatrix κUE κBS (c⁻¹ * σSq) p δ₁ R j
  let ε : ℝ := (1 - c⁻¹) * σSq
  have hε_pos : 0 < ε := mul_pos (by rw [sub_pos, inv_lt_one_iff₀]; right; exact hc) hσ
  have hA_pd : A.PosDef := deResolventTrueInvMatrix_posDef hκUE hκBS hσ_sub hp hδ₁_nn hR j
  have hB_pd : B.PosDef := deResolventTrueInvMatrix_posDef hκUE hκBS hσ hp hδ₀_nn hR j
  have hA_le_Bε : A ≤ B - ((ε : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) := by
    have h1 := deResolventTrueInvMatrix_antitone_delta (κBS := κBS) (σSq := c⁻¹ * σSq)
      hκUE hp hδ₀_nn hδ_le hR j
    refine h1.trans ?_
    dsimp only [B]
    rw [Matrix.le_iff, deResolventTrueInvMatrix_def, deResolventTrueInvMatrix_def]
    have hdiff : ((∑ i ∈ Finset.univ.erase j,
          (((p i * (1 + κUE)) / ((Fintype.card (Fin M) : ℝ) *
            (1 + p i * (1 + κUE) * δ₀ i)) : ℝ) : ℂ) • R i +
          ∑ i : Fin K, (((p i / (Fintype.card (Fin M) : ℝ)) * κBS : ℝ) : ℂ) •
            Matrix.hadamard 1 (R i) + (σSq : ℂ) • 1) -
          ((ε : ℝ) : ℂ) • 1) -
        (∑ i ∈ Finset.univ.erase j,
          (((p i * (1 + κUE)) / ((Fintype.card (Fin M) : ℝ) *
            (1 + p i * (1 + κUE) * δ₀ i)) : ℝ) : ℂ) • R i +
          ∑ i : Fin K, (((p i / (Fintype.card (Fin M) : ℝ)) * κBS : ℝ) : ℂ) •
            Matrix.hadamard 1 (R i) + ((c⁻¹ * σSq : ℝ) : ℂ) • 1) = 0 := by
      have h0 : (σSq : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) - ((ε : ℝ) : ℂ) • 1 -
          ((c⁻¹ * σSq : ℝ) : ℂ) • 1 = 0 := by
        rw [← sub_smul, ← sub_smul, ← Complex.ofReal_sub, ← Complex.ofReal_sub]
        have heq0 : σSq - ε - c⁻¹ * σSq = 0 := by dsimp only [ε]; ring
        rw [heq0, Complex.ofReal_zero, zero_smul]
      rw [show ∀ a b : Matrix (Fin M) (Fin M) ℂ,
          (a + b + (σSq : ℂ) • 1 - ((ε : ℝ) : ℂ) • 1) -
            (a + b + ((c⁻¹ * σSq : ℝ) : ℂ) • 1) =
          (σSq : ℂ) • 1 - ((ε : ℝ) : ℂ) • 1 - ((c⁻¹ * σSq : ℝ) : ℂ) • 1 from fun _ _ ↦ by abel,
        h0]
    rw [hdiff]; exact Matrix.PosSemidef.zero
  have hBε_pd : (B - ((ε : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosDef := by
    have hdiff := Matrix.le_iff.mp hA_le_Bε
    have heq : B - ((ε : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) =
        A + (B - ((ε : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) - A) := by abel
    rw [heq]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (hA_pd.isHermitian.add hdiff.isHermitian) fun v hv ↦ ?_
    rw [Matrix.add_mulVec, dotProduct_add]
    exact add_pos_of_pos_of_nonneg (hA_pd.dotProduct_mulVec_pos hv)
      (hdiff.dotProduct_mulVec_nonneg v)
  have hBε_inv_le : (B - ((ε : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹ ≤ A⁻¹ :=
    hA_pd.inv_le_inv hA_le_Bε
  have hU_pos : 0 < U := by
    have hsum_nn : 0 ≤ ∑ l : Fin K, p l * ((1 + κUE + κBS) * (R l).trace.re) :=
      Finset.sum_nonneg fun l _ ↦ mul_nonneg (hp l) (mul_nonneg (by linarith)
        (Complex.nonneg_iff.mp (hR l).trace_nonneg).1)
    linarith [mul_nonneg (one_div_nonneg.mpr hM_pos.le) hsum_nn]
  have hBU : B ≤ ((U : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) :=
    deResolventTrueInvMatrix_le_smul_one hM hκUE hκBS hσ hp hδ₀_nn hR j
  have hshift := (resolvent_shift_sub_ge_spectral hB_pd hU_pos hε_pos hBU hBε_pd).trans
    (sub_le_sub_right hBε_inv_le B⁻¹)
  have hnn := trace_mul_re_nonneg_of_posSemidef (hR j) (Matrix.le_iff.mp hshift)
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, Matrix.mul_sub, Matrix.trace_sub,
    Complex.sub_re, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul] at hnn
  have htr_ge : (ε / U ^ 2) * (R j).trace.re ≤
      (R j * A⁻¹).trace.re - (R j * B⁻¹).trace.re := by linarith
  have hmul := mul_le_mul_of_nonneg_left htr_ge (one_div_nonneg.mpr hM_pos.le)
  rw [show (1 / (M : ℝ)) * ((ε / U ^ 2) * (R j).trace.re) =
      ((1 - c⁻¹) * σSq / U ^ 2) * ((1 / (M : ℝ)) * (R j).trace.re) from by
        dsimp only [ε]; ring,
    mul_sub,
    show (1 / (M : ℝ)) * (R j * A⁻¹).trace.re = δ₁ j from by
      rw [hfp₁ j, deDeltaParam_def, Fintype.card_fin, deResolventTrueMatrix_def],
    show (1 / (M : ℝ)) * (R j * B⁻¹).trace.re = δ₀ j from by
      rw [hfp₀ j, deDeltaParam_def, Fintype.card_fin, deResolventTrueMatrix_def]] at hmul
  exact hmul

end DEFixedPointAnalysis

section CoupledPowerAnalysis

/-- Coupled deterministic-equivalent trace parameter $\delta_j(\mathbf{p}) =
\mathrm{deDeltaTrueFixedPoint}(\kappa_{\mathrm{UE}}, \kappa_{\mathrm{BS}}, \sigma^2, \mathbf{p},
\mathbf{R}, j, j)$ appearing in user $j$'s DE SINR. -/
noncomputable def coupledDeDelta {M K : ℕ} (κUE κBS σSq : ℝ)
    (R : Fin K → Matrix (Fin M) (Fin M) ℂ) (p : Fin K → ℝ) : Fin K → ℝ :=
  fun j ↦ deDeltaTrueFixedPoint κUE κBS σSq p R j j

/-- Definitional unfolding of `coupledDeDelta`. -/
theorem coupledDeDelta_def {M K : ℕ} (κUE κBS σSq : ℝ)
    (R : Fin K → Matrix (Fin M) (Fin M) ℂ) (p : Fin K → ℝ) (j : Fin K) :
    coupledDeDelta κUE κBS σSq R p j = deDeltaTrueFixedPoint κUE κBS σSq p R j j := by
  rfl

private lemma deWeightedSINR_prod_le_iff {κUE ηj x₁ x₂ : ℝ}
    (hκ : 0 ≤ κUE) (hη : 0 < ηj) (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    (x₁ / (1 + κUE * x₁)) / ηj ≤ (x₂ / (1 + κUE * x₂)) / ηj ↔ x₁ ≤ x₂ := by
  have hd₁ : 0 < 1 + κUE * x₁ := by positivity
  have hd₂ : 0 < 1 + κUE * x₂ := by positivity
  rw [div_le_div_iff_of_pos_right hη, div_le_div_iff₀ hd₁ hd₂]
  constructor <;> intro h <;> nlinarith

private lemma deWeightedSINR_prod_lt_iff {κUE ηj x₁ x₂ : ℝ}
    (hκ : 0 ≤ κUE) (hη : 0 < ηj) (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    (x₁ / (1 + κUE * x₁)) / ηj < (x₂ / (1 + κUE * x₂)) / ηj ↔ x₁ < x₂ := by
  rw [lt_iff_le_not_ge, deWeightedSINR_prod_le_iff hκ hη hx₁ hx₂,
    deWeightedSINR_prod_le_iff hκ hη hx₂ hx₁, ← lt_iff_le_not_ge]

/-- Monotonicity comparison for the coupled product $p_j \delta_j(\mathbf{p})$: if
$p_{1,j}\delta_j(\mathbf{p}_1) \le p_{2,j}\delta_j(\mathbf{p}_2)$ for all $j$, then
$\mathbf{p}_1 \le \mathbf{p}_2$ entrywise. -/
theorem coupledDeDelta_prod_le_implies_le {M K : ℕ} (hM : 1 ≤ M) [NeZero K]
    {κUE κBS σSq : ℝ} (hκUE : 0 ≤ κUE) (hκBS : 0 ≤ κBS) (hσ : 0 < σSq)
    {R : Fin K → Matrix (Fin M) (Fin M) ℂ} (hR : ∀ j, (R j).PosSemidef) (hRne : ∀ j, R j ≠ 0)
    {p₁ p₂ : Fin K → ℝ} (hp₁ : ∀ j, 0 < p₁ j) (hp₂ : ∀ j, 0 < p₂ j)
    (hle : ∀ j, p₁ j * coupledDeDelta κUE κBS σSq R p₁ j ≤
      p₂ j * coupledDeDelta κUE κBS σSq R p₂ j) :
    ∀ j, p₁ j ≤ p₂ j := by
  by_contra hnot
  push Not at hnot
  obtain ⟨j₁, hj₁⟩ := hnot
  let ratio : Fin K → ℝ := fun j ↦ p₁ j / p₂ j
  obtain ⟨j₀, _, hj₀_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty ratio
  let c : ℝ := Finset.univ.sup' Finset.univ_nonempty ratio
  have hc_eq : p₁ j₀ / p₂ j₀ = c := hj₀_eq.symm
  have hc_gt : 1 < c := by
    have h1 : 1 < ratio j₁ := (one_lt_div (hp₂ j₁)).mpr hj₁
    exact h1.trans_le (Finset.le_sup' ratio (Finset.mem_univ j₁))
  have hp₁_le : ∀ i, p₁ i ≤ (c • p₂) i := fun i ↦ by
    have hi : p₁ i / p₂ i ≤ c := Finset.le_sup' ratio (Finset.mem_univ i)
    exact (div_le_iff₀ (hp₂ i)).mp hi
  have hp₁_j₀ : p₁ j₀ = c * p₂ j₀ := (div_eq_iff (hp₂ j₀).ne').mp hc_eq
  have hanti : coupledDeDelta κUE κBS σSq R (c • p₂) j₀ ≤
      coupledDeDelta κUE κBS σSq R p₁ j₀ :=
    deDeltaTrueFixedPoint_antitone hM hκUE hκBS hσ (fun i ↦ (hp₁ i).le) hp₁_le hR j₀ j₀
  have hmul : c * coupledDeDelta κUE κBS σSq R (c • p₂) j₀ ≤
      coupledDeDelta κUE κBS σSq R p₂ j₀ := by
    have h1 : c * p₂ j₀ * coupledDeDelta κUE κBS σSq R (c • p₂) j₀ ≤
        p₂ j₀ * coupledDeDelta κUE κBS σSq R p₂ j₀ := by
      calc c * p₂ j₀ * coupledDeDelta κUE κBS σSq R (c • p₂) j₀ ≤
            p₁ j₀ * coupledDeDelta κUE κBS σSq R p₁ j₀ := by
              rw [hp₁_j₀]
              exact mul_le_mul_of_nonneg_left hanti (mul_pos (by linarith) (hp₂ j₀)).le
        _ ≤ p₂ j₀ * coupledDeDelta κUE κBS σSq R p₂ j₀ := hle j₀
    rw [mul_assoc, mul_comm (p₂ j₀) _, ← mul_assoc, mul_comm (p₂ j₀)] at h1
    exact le_of_mul_le_mul_right h1 (hp₂ j₀)
  have hgap := deDeltaTrueFixedPoint_scale_sub_ge hM hκUE hκBS hσ
    (fun i ↦ (hp₂ i).le) hR hc_gt j₀
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have htr : 0 < (R j₀).trace.re := trace_re_pos_of_posSemidef_ne_zero (hR j₀) (hRne j₀)
  have hU : 0 < (1 / (M : ℝ)) * ∑ l : Fin K, p₂ l * ((1 + κUE + κBS) * (R l).trace.re) + σSq := by
    refine add_pos_of_nonneg_of_pos (mul_nonneg (one_div_nonneg.mpr hMpos.le)
      (Finset.sum_nonneg fun l _ ↦ mul_nonneg (hp₂ l).le (mul_nonneg (by linarith)
        (trace_re_pos_of_posSemidef_ne_zero (hR l) (hRne l)).le))) hσ
  have hpos_gap : 0 < ((1 - c⁻¹) * σSq /
      ((1 / (M : ℝ)) * ∑ l : Fin K, p₂ l * ((1 + κUE + κBS) * (R l).trace.re) + σSq) ^ 2) *
      ((1 / (M : ℝ)) * (R j₀).trace.re) :=
    mul_pos (div_pos (mul_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ hc_gt)) hσ) (sq_pos_of_pos hU))
      (mul_pos (one_div_pos.mpr hMpos) htr)
  rw [coupledDeDelta_def, coupledDeDelta_def] at hmul
  linarith [hgap]

/-- Existence of a fixed point and geometric convergence for the Hilbert-normalized operator
$F(\mathbf{p})_j = \eta_j (\kappa_{\mathrm{UE}} p_j + 1 / \delta_j(\mathbf{p}))$ via
`hilbert_contraction_fixed_point`. -/
theorem coupledDeDelta_hilbert_fixed_point {M K : ℕ} (hM : 1 ≤ M) [NeZero K]
    {κUE κBS σSq pmax : ℝ} (hκUE : 0 ≤ κUE) (hκBS : 0 ≤ κBS) (hσ : 0 < σSq) (hpmax : 0 < pmax)
    {η β : Fin K → ℝ} (hη : ∀ j, 0 < η j) (hβ : ∀ j, 0 < β j)
    {R : Fin K → Matrix (Fin M) (Fin M) ℂ} (hR : ∀ j, (R j).PosSemidef) (hRne : ∀ j, R j ≠ 0) :
    let δ := coupledDeDelta κUE κBS σSq R
    let F : (Fin K → ℝ) → (Fin K → ℝ) := fun p j ↦ η j * (κUE * p j + 1 / δ p j)
    let B_bud : ℝ := (M : ℝ) * pmax
    ∃ pstar : Fin K → ℝ, (∀ j, 0 < pstar j) ∧ (∑ i : Fin K, β i * pstar i = B_bud) ∧
      ((B_bud / ∑ i : Fin K, β i * F pstar i) • F pstar = pstar) ∧
      (∀ p : ℕ → Fin K → ℝ, (∀ j, 0 < p 0 j) →
        (∀ t, p (t + 1) = (B_bud / ∑ i : Fin K, β i * F (p t) i) • F (p t)) →
        ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∃ C > 0, ∃ C' > 0, ∀ t ≥ 1,
          (∀ j, |p t j - pstar j| ≤ C * ρ ^ t) ∧
            |B_bud / ∑ i : Fin K, β i * F (p t) i -
              B_bud / ∑ i : Fin K, β i * F pstar i| ≤ C' * ρ ^ t) := by
  intro δ F B_bud
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hBpos : 0 < B_bud := mul_pos hMpos hpmax
  have hδ_pos : ∀ (p : Fin K → ℝ), (∀ j, 0 ≤ p j) → ∀ j, 0 < δ p j := fun p hp j ↦
    deDeltaTrueFixedPoint_pos hM hκUE hκBS hσ hp hR (hRne j)
  have htr : ∀ j, 0 < (R j).trace.re := fun j ↦
    trace_re_pos_of_posSemidef_ne_zero (hR j) (hRne j)
  let tr : Fin K → ℝ := fun j ↦ (R j).trace.re
  let U : (Fin K → ℝ) → ℝ := fun p ↦
    (1 / (M : ℝ)) * ∑ l : Fin K, p l * ((1 + κUE + κBS) * tr l) + σSq
  let Umax : ℝ := (1 / (M : ℝ)) * ∑ l : Fin K, (B_bud / β l) * ((1 + κUE + κBS) * tr l) + σSq
  have hUmax : 0 < Umax := by
    refine add_pos_of_nonneg_of_pos (mul_nonneg (one_div_nonneg.mpr hMpos.le)
      (Finset.sum_nonneg fun l _ ↦ mul_nonneg (div_pos hBpos (hβ l)).le
        (mul_nonneg (by linarith) (htr l).le))) hσ
  let Fmin : Fin K → ℝ := fun j ↦ η j * (((M : ℝ) * σSq) / tr j)
  let Dmax : Fin K → ℝ := fun j ↦ κUE * (B_bud / β j) + ((M : ℝ) * Umax) / tr j
  let Fmax : Fin K → ℝ := fun j ↦ η j * Dmax j
  have hFmin_pos : ∀ j, 0 < Fmin j := fun j ↦
    mul_pos (hη j) (div_pos (mul_pos hMpos hσ) (htr j))
  have hDmax_pos : ∀ j, 0 < Dmax j := fun j ↦
    add_pos_of_nonneg_of_pos (mul_nonneg hκUE (div_pos hBpos (hβ j)).le)
      (div_pos (mul_pos hMpos hUmax) (htr j))
  have hF_pos_all : ∀ p : Fin K → ℝ, (∀ j, 0 < p j) → ∀ j, 0 < F p j := fun p hp j ↦
    mul_pos (hη j) (add_pos_of_nonneg_of_pos (mul_nonneg hκUE (hp j).le)
      (one_div_pos.mpr (hδ_pos p (fun i ↦ (hp i).le) j)))
  have hδ_ub : ∀ p : Fin K → ℝ, (∀ j, 0 ≤ p j) → ∀ j,
      δ p j ≤ tr j / ((M : ℝ) * σSq) := fun p hp j ↦ by
    have h1 := deDeltaTrueFixedPoint_le_trace_div hM hκUE hκBS hσ hp hR j j
    dsimp only [δ]; rw [coupledDeDelta_def]
    calc deDeltaTrueFixedPoint κUE κBS σSq p R j j ≤ (1 / ((M : ℝ) * σSq)) * (R j).trace.re := h1
      _ = tr j / ((M : ℝ) * σSq) := by dsimp only [tr]; ring
  have hF_bounds : ∀ p : Fin K → ℝ, (∀ j, 0 < p j) → ∑ i : Fin K, β i * p i ≤ B_bud →
      ∀ j, Fmin j ≤ F p j ∧ F p j ≤ Fmax j := by
    intro p hp hp_bud j
    have hp_ub : ∀ l, p l ≤ B_bud / β l := fun l ↦ (le_div_iff₀ (hβ l)).mpr <| by
      rw [mul_comm]
      exact (Finset.single_le_sum (fun i _ ↦ mul_nonneg (hβ i).le (hp i).le)
        (Finset.mem_univ l)).trans hp_bud
    have hδp : 0 < δ p j := hδ_pos p (fun i ↦ (hp i).le) j
    have hlb1 : ((M : ℝ) * σSq) / tr j ≤ 1 / δ p j := by
      rw [div_le_div_iff₀ (htr j) hδp, one_mul, mul_comm ((M : ℝ) * σSq)]
      exact (le_div_iff₀ (mul_pos hMpos hσ)).mp (hδ_ub p (fun i ↦ (hp i).le) j)
    have hlow : Fmin j ≤ F p j := by
      refine mul_le_mul_of_nonneg_left ?_ (hη j).le
      linarith [mul_nonneg hκUE (hp j).le]
    have hUp_pos : 0 < U p := by
      refine add_pos_of_nonneg_of_pos (mul_nonneg (one_div_nonneg.mpr hMpos.le)
        (Finset.sum_nonneg fun l _ ↦ mul_nonneg (hp l).le
          (mul_nonneg (by linarith) (htr l).le))) hσ
    have hUp_le : U p ≤ Umax := by
      refine add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦
        mul_le_mul_of_nonneg_right (hp_ub l) (mul_nonneg (by linarith) (htr l).le))
        (one_div_nonneg.mpr hMpos.le)) le_rfl
    have hδ_lb : tr j / ((M : ℝ) * Umax) ≤ δ p j := by
      have h1 := deDeltaTrueFixedPoint_lower_bound hM hκUE hκBS hσ (fun i ↦ (hp i).le) hR j j
      have h2 : tr j / ((M : ℝ) * Umax) ≤ (1 / ((M : ℝ) * U p)) * tr j := by
        rw [one_div_mul_eq_div]
        exact div_le_div_of_nonneg_left (htr j).le (mul_pos hMpos hUp_pos)
          (mul_le_mul_of_nonneg_left hUp_le hMpos.le)
      dsimp only [δ]; rw [coupledDeDelta_def]
      exact h2.trans h1
    have hub1 : 1 / δ p j ≤ ((M : ℝ) * Umax) / tr j := by
      rw [div_le_div_iff₀ hδp (htr j), one_mul, mul_comm ((M : ℝ) * Umax)]
      exact (div_le_iff₀ (mul_pos hMpos hUmax)).mp hδ_lb
    have hhigh : F p j ≤ Fmax j := by
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ hub1) (hη j).le
      exact mul_le_mul_of_nonneg_left (hp_ub j) hκUE
    exact ⟨hlow, hhigh⟩
  have hF_mono : ∀ p q : Fin K → ℝ, (∀ j, 0 < p j) → (∀ j, 0 < q j) →
      (∀ j, p j ≤ q j) → ∀ j, F p j ≤ F q j := by
    intro p q hp hq hle j
    have hanti := deDeltaTrueFixedPoint_antitone hM hκUE hκBS hσ (fun i ↦ (hp i).le) hle hR j j
    have hδq := hδ_pos q (fun i ↦ (hq i).le) j
    have hinv : 1 / δ p j ≤ 1 / δ q j := one_div_le_one_div_of_le hδq hanti
    exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (hle j) hκUE) hinv)
      (hη j).le
  refine hilbert_contraction_fixed_point hβ hBpos hFmin_pos hF_pos_all hF_bounds hF_mono ?_
  intro Smin Smax B₀
  have hFmin_le_max : ∀ j, Fmin j ≤ Fmax j := by
    let p_f : Fin K → ℝ := fun j ↦ B_bud / ((K : ℝ) * β j)
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (NeZero.pos K)
    have hpf_pos : ∀ j, 0 < p_f j := fun j ↦ div_pos hBpos (mul_pos hKpos (hβ j))
    have hpf_sum : ∑ i : Fin K, β i * p_f i = B_bud := by
      have hterm : ∀ i : Fin K, β i * p_f i = B_bud / (K : ℝ) := fun i ↦ by
        dsimp only [p_f]; have hβi := (hβ i).ne'; field_simp
      simp only [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp
    exact fun j ↦ (hF_bounds p_f hpf_pos hpf_sum.le j).1.trans
      (hF_bounds p_f hpf_pos hpf_sum.le j).2
  have hSmin_pos : 0 < Smin :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hβ i) (hFmin_pos i)) Finset.univ_nonempty
  have hS_le : Smin ≤ Smax :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hFmin_le_max i) (hβ i).le
  have hB₀_ge_one : 1 ≤ B₀ := by
    have h1 : 1 ≤ Smax / Smin := (one_le_div hSmin_pos).mpr hS_le
    have h2 : 1 ≤ Finset.univ.sup' Finset.univ_nonempty fun j ↦ Fmax j / Fmin j := by
      have h0 := Finset.le_sup' (fun j ↦ Fmax j / Fmin j) (Finset.mem_univ (0 : Fin K))
      exact ((one_le_div (hFmin_pos 0)).mpr (hFmin_le_max 0)).trans h0
    simpa only [B₀, one_mul] using
      mul_le_mul h1 h2 zero_le_one (div_nonneg (hSmin_pos.le.trans hS_le) hSmin_pos.le)
  have hB₀_pos : 0 < B₀ := lt_of_lt_of_le zero_lt_one hB₀_ge_one
  let g_θ : Fin K → ℝ := fun j ↦ ((M : ℝ) * σSq ^ 3) / (B₀ * Umax ^ 2 * tr j * Dmax j)
  have hgθ_pos : ∀ j ∈ Finset.univ, 0 < g_θ j := fun j _ ↦
    div_pos (mul_pos hMpos (pow_pos hσ 3))
      (mul_pos (mul_pos (mul_pos hB₀_pos (sq_pos_of_pos hUmax)) (htr j)) (hDmax_pos j))
  let θ : ℝ := min (1 / 2 : ℝ) (Finset.univ.inf' Finset.univ_nonempty g_θ)
  have hθ_mem : θ ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨lt_min (by norm_num) ((Finset.lt_inf'_iff _).mpr hgθ_pos),
      lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩
  refine ⟨θ, hθ_mem, fun p hp hp_bud c hc1 hcB j ↦ ?_⟩
  have hθ_le : θ ≤ g_θ j := (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ j))
  have hc_pos : 0 < c := by linarith
  have hcp_pos : ∀ i, 0 < (c • p) i := fun i ↦ mul_pos hc_pos (hp i)
  let d₀ : ℝ := δ p j
  let d₁ : ℝ := δ (c • p) j
  have hd₀_pos : 0 < d₀ := hδ_pos p (fun i ↦ (hp i).le) j
  have hd₁_pos : 0 < d₁ := hδ_pos (c • p) (fun i ↦ (hcp_pos i).le) j
  have hd₀_ub : d₀ ≤ tr j / ((M : ℝ) * σSq) := hδ_ub p (fun i ↦ (hp i).le) j
  have hd₁_ub : d₁ ≤ tr j / ((M : ℝ) * σSq) := hδ_ub (c • p) (fun i ↦ (hcp_pos i).le) j
  have hprod_ub : d₀ * d₁ ≤ tr j ^ 2 / ((M : ℝ) ^ 2 * σSq ^ 2) := by
    calc d₀ * d₁ ≤ (tr j / ((M : ℝ) * σSq)) * (tr j / ((M : ℝ) * σSq)) :=
          mul_le_mul hd₀_ub hd₁_ub hd₁_pos.le (div_pos (htr j) (mul_pos hMpos hσ)).le
      _ = tr j ^ 2 / ((M : ℝ) ^ 2 * σSq ^ 2) := by ring
  have hUp_pos : 0 < U p := add_pos_of_nonneg_of_pos (mul_nonneg (one_div_nonneg.mpr hMpos.le)
    (Finset.sum_nonneg fun l _ ↦ mul_nonneg (hp l).le
      (mul_nonneg (by linarith) (htr l).le))) hσ
  have hUp_le : U p ≤ Umax := add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦
    mul_le_mul_of_nonneg_right ((le_div_iff₀ (hβ l)).mpr <| by
      rw [mul_comm]
      exact (Finset.single_le_sum (fun i _ ↦ mul_nonneg (hβ i).le (hp i).le)
        (Finset.mem_univ l)).trans hp_bud) (mul_nonneg (by linarith) (htr l).le))
    (one_div_nonneg.mpr hMpos.le)) le_rfl
  have hscale_gap := deDeltaTrueFixedPoint_scale_sub_ge hM hκUE hκBS hσ (fun i ↦ (hp i).le) hR hc1 j
  have hgap_lb : (c - 1) * (σSq * tr j / (B₀ * (M : ℝ) * Umax ^ 2)) ≤ c * d₁ - d₀ := by
    have h1mc : (c - 1) / B₀ ≤ 1 - c⁻¹ := by
      have : (c - 1) / c = 1 - c⁻¹ := by field_simp
      rw [← this]
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr hc1.le) hc_pos hcB
    have hU2 : 1 / Umax ^ 2 ≤ 1 / (U p) ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos hUp_pos) (sq_le_sq' (by linarith) hUp_le)
    have hcomb : ((c - 1) / B₀ * σSq / Umax ^ 2) * ((1 / (M : ℝ)) * tr j) ≤
        ((1 - c⁻¹) * σSq / (U p) ^ 2) * ((1 / (M : ℝ)) * tr j) := by
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (one_div_nonneg.mpr hMpos.le) (htr j).le)
      rw [div_eq_mul_one_div, div_eq_mul_one_div ((1 - c⁻¹) * σSq)]
      have h1mc_nn : 0 ≤ 1 - c⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hc1.le)
      exact mul_le_mul (mul_le_mul_of_nonneg_right h1mc hσ.le) hU2
        (one_div_nonneg.mpr (sq_pos_of_pos hUmax).le) (mul_nonneg h1mc_nn hσ.le)
    calc (c - 1) * (σSq * tr j / (B₀ * (M : ℝ) * Umax ^ 2)) =
          ((c - 1) / B₀ * σSq / Umax ^ 2) * ((1 / (M : ℝ)) * tr j) := by
            have hB₀' := hB₀_pos.ne'; have hU' := hUmax.ne'; have hM' := hMpos.ne'
            field_simp
      _ ≤ ((1 - c⁻¹) * σSq / (U p) ^ 2) * ((1 / (M : ℝ)) * tr j) := hcomb
      _ ≤ c * d₁ - d₀ := by
            dsimp only [d₁, d₀, δ]; rw [coupledDeDelta_def, coupledDeDelta_def]
            exact hscale_gap
  have hdiv_lb : (c - 1) * (((M : ℝ) * σSq ^ 3) / (B₀ * Umax ^ 2 * tr j)) ≤
      (c * d₁ - d₀) / (d₀ * d₁) := by
    have hpos_lhs : 0 ≤ (c - 1) * (σSq * tr j / (B₀ * (M : ℝ) * Umax ^ 2)) :=
      mul_nonneg (sub_nonneg.mpr hc1.le)
        (div_nonneg (mul_nonneg hσ.le (htr j).le) (mul_nonneg (mul_nonneg hB₀_pos.le hMpos.le)
          (sq_pos_of_pos hUmax).le))
    have h1 : ((c - 1) * (σSq * tr j / (B₀ * (M : ℝ) * Umax ^ 2))) /
          (tr j ^ 2 / ((M : ℝ) ^ 2 * σSq ^ 2)) ≤ (c * d₁ - d₀) / (d₀ * d₁) :=
      div_le_div₀ (hpos_lhs.trans hgap_lb) hgap_lb (mul_pos hd₀_pos hd₁_pos) hprod_ub
    calc (c - 1) * (((M : ℝ) * σSq ^ 3) / (B₀ * Umax ^ 2 * tr j)) =
          ((c - 1) * (σSq * tr j / (B₀ * (M : ℝ) * Umax ^ 2))) /
            (tr j ^ 2 / ((M : ℝ) ^ 2 * σSq ^ 2)) := by
          have hM' := hMpos.ne'; have hσ' := hσ.ne'; have htr' := (htr j).ne'
          have hB₀' := hB₀_pos.ne'; have hU' := hUmax.ne'
          field_simp
      _ ≤ (c * d₁ - d₀) / (d₀ * d₁) := h1
  have hF_ub : κUE * p j + 1 / d₀ ≤ Dmax j := by
    have h1 : (κUE * p j + 1 / d₀) ≤ Fmax j / η j := by
      have := (div_le_div_iff_of_pos_right (hη j)).mpr (hF_bounds p hp hp_bud j).2
      simpa only [F, Fmax, mul_div_cancel_left₀ _ (hη j).ne'] using this
    simpa only [Fmax, mul_div_cancel_left₀ _ (hη j).ne'] using h1
  have hθ_term : θ * (c - 1) * (κUE * p j + 1 / d₀) ≤
      (c - 1) * (((M : ℝ) * σSq ^ 3) / (B₀ * Umax ^ 2 * tr j)) := by
    calc θ * (c - 1) * (κUE * p j + 1 / d₀) ≤ g_θ j * (c - 1) * Dmax j := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hθ_le (sub_nonneg.mpr hc1.le))
            hF_ub (add_nonneg (mul_nonneg hκUE (hp j).le) (one_div_nonneg.mpr hd₀_pos.le))
            (mul_nonneg (hgθ_pos j (Finset.mem_univ j)).le (sub_nonneg.mpr hc1.le))
      _ = (c - 1) * (((M : ℝ) * σSq ^ 3) / (B₀ * Umax ^ 2 * tr j)) := by
          dsimp only [g_θ]; have hDj := (hDmax_pos j).ne'; field_simp
  have hdiff : 0 ≤ (1 + (1 - θ) * (c - 1)) * F p j - F (c • p) j := by
    have heq : (1 + (1 - θ) * (c - 1)) * F p j - F (c • p) j =
        η j * ((c * d₁ - d₀) / (d₀ * d₁) - θ * (c - 1) * (κUE * p j + 1 / d₀)) := by
      dsimp only [F, d₀, d₁]
      change (1 + (1 - θ) * (c - 1)) * (η j * (κUE * p j + 1 / δ p j)) -
          η j * (κUE * (c * p j) + 1 / δ (c • p) j) =
        η j * ((c * δ (c • p) j - δ p j) / (δ p j * δ (c • p) j) -
          θ * (c - 1) * (κUE * p j + 1 / δ p j))
      have hd₀' : δ p j ≠ 0 := hd₀_pos.ne'
      have hd₁' : δ (c • p) j ≠ 0 := hd₁_pos.ne'
      field_simp [hd₀', hd₁']; ring
    rw [heq]
    exact mul_nonneg (hη j).le (sub_nonneg.mpr (hθ_term.trans hdiv_lb))
  linarith

/-- Global max-min optimality and uniqueness for any pair $(\bar{\tau}^\star, \mathbf{p}^\star)$
that saturates the sum-power budget and equalizes all users' coupled DE weighted SINRs. -/
theorem coupledDeDelta_glob_and_uniq {M K : ℕ} (hM : 1 ≤ M) [NeZero K]
    {κUE κBS σSq pmax : ℝ} (hκUE : 0 ≤ κUE) (hκBS : 0 ≤ κBS) (hσ : 0 < σSq)
    {η β : Fin K → ℝ} (hη : ∀ j, 0 < η j) (hβ : ∀ j, 0 < β j)
    {R : Fin K → Matrix (Fin M) (Fin M) ℂ} (hR : ∀ j, (R j).PosSemidef) (hRne : ∀ j, R j ≠ 0)
    {τstar : ℝ} {pstar : Fin K → ℝ} (hpstar : ∀ j, 0 < pstar j)
    (hbudget : (1 / (M : ℝ)) * (∑ i : Fin K, β i * pstar i) = pmax)
    (hsinr : ∀ j, deWeightedSINR κUE η pstar (coupledDeDelta κUE κBS σSq R pstar) j = τstar) :
    let δ := coupledDeDelta κUE κBS σSq R
    (∀ p : Fin K → ℝ, (∀ j, 0 < p j) → (1 / (M : ℝ)) * (∑ i : Fin K, β i * p i) ≤ pmax →
      minWeightedSINR η (deSINR κUE p (δ p)) ≤ τstar ∧
        (minWeightedSINR η (deSINR κUE p (δ p)) = τstar ↔ p = pstar)) ∧
    (∀ τ' : ℝ, ∀ p' : Fin K → ℝ, 0 < τ' → (∀ j, 0 < p' j) →
      (1 / (M : ℝ)) * (∑ i : Fin K, β i * p' i) = pmax →
      (∀ j, deWeightedSINR κUE η p' (δ p') j = τ') → τ' = τstar ∧ p' = pstar) := by
  intro δ
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hδ_pos : ∀ p : Fin K → ℝ, (∀ j, 0 < p j) → ∀ j, 0 < δ p j := fun p hp j ↦
    deDeltaTrueFixedPoint_pos hM hκUE hκBS hσ (fun i ↦ (hp i).le) hR (hRne j)
  have hsinr_eq : ∀ p : Fin K → ℝ, ∀ j,
      deWeightedSINR κUE η p (δ p) j =
        ((p j * δ p j) / (1 + κUE * (p j * δ p j))) / η j := fun p j ↦ by
    rw [deWeightedSINR_def, deSINR_def]; ring_nf
  have hglob : ∀ p : Fin K → ℝ, (∀ j, 0 < p j) →
      (1 / (M : ℝ)) * (∑ i : Fin K, β i * p i) ≤ pmax →
      minWeightedSINR η (deSINR κUE p (δ p)) ≤ τstar ∧
        (minWeightedSINR η (deSINR κUE p (δ p)) = τstar ↔ p = pstar) := by
    intro p hp hp_bud
    have hprod_le_impl : (∀ j, pstar j * δ pstar j ≤ p j * δ p j) → p = pstar := by
      intro hle
      have hpstar_le :=
        coupledDeDelta_prod_le_implies_le hM hκUE hκBS hσ hR hRne hpstar hp hle
      by_contra hne
      obtain ⟨j₀, hj₀⟩ : ∃ j₀, pstar j₀ < p j₀ := by
        by_contra hall; push Not at hall
        exact hne (funext fun j ↦ (le_antisymm (hpstar_le j) (hall j)).symm)
      have hsum_lt : ∑ i : Fin K, β i * pstar i < ∑ i : Fin K, β i * p i :=
        Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hpstar_le i) (hβ i).le)
          ⟨j₀, Finset.mem_univ j₀, mul_lt_mul_of_pos_left hj₀ (hβ j₀)⟩
      have hbud_lt : pmax < (1 / (M : ℝ)) * ∑ i : Fin K, β i * p i := by
        rw [← hbudget]; exact mul_lt_mul_of_pos_left hsum_lt (one_div_pos.mpr hMpos)
      linarith
    have hle : minWeightedSINR η (deSINR κUE p (δ p)) ≤ τstar := by
      by_contra hlt; push Not at hlt
      have hpgt : ∀ j, pstar j * δ pstar j < p j * δ p j := fun j ↦ by
        have hmin_le : minWeightedSINR η (deSINR κUE p (δ p)) ≤
            deWeightedSINR κUE η p (δ p) j := by
          rw [minWeightedSINR_def, ← weightedSINR_deSINR]
          exact Finset.inf'_le _ (Finset.mem_univ j)
        have hstrict : deWeightedSINR κUE η pstar (δ pstar) j <
            deWeightedSINR κUE η p (δ p) j := (hsinr j).symm ▸ hlt.trans_le hmin_le
        rw [hsinr_eq, hsinr_eq] at hstrict
        exact (deWeightedSINR_prod_lt_iff hκUE (hη j)
          (mul_pos (hpstar j) (hδ_pos pstar hpstar j)) (mul_pos (hp j) (hδ_pos p hp j))).mp
            hstrict
      have hpeq := hprod_le_impl fun j ↦ (hpgt j).le
      subst hpeq
      exact lt_irrefl _ (hpgt 0)
    refine ⟨hle, ⟨fun heq ↦ hprod_le_impl fun j ↦ ?_, fun hpeq ↦ ?_⟩⟩
    · have hmin_le : τstar ≤ deWeightedSINR κUE η p (δ p) j := by
        rw [← heq, minWeightedSINR_def, ← weightedSINR_deSINR]
        exact Finset.inf'_le _ (Finset.mem_univ j)
      rw [← hsinr j, hsinr_eq, hsinr_eq] at hmin_le
      exact (deWeightedSINR_prod_le_iff hκUE (hη j)
        (mul_pos (hpstar j) (hδ_pos pstar hpstar j)) (mul_pos (hp j) (hδ_pos p hp j))).mp hmin_le
    · rw [hpeq]
      exact (equalized_weightedSINR_characterization hη τstar fun j ↦ by
        rw [weightedSINR_deSINR]; exact hsinr j).1
  refine ⟨hglob, fun τ' p' _ hp'_pos hp'_bud hp'_sinr ↦ ?_⟩
  have hmin' : minWeightedSINR η (deSINR κUE p' (δ p')) = τ' :=
    (equalized_weightedSINR_characterization hη τ' fun j ↦ by
      rw [weightedSINR_deSINR]; exact hp'_sinr j).1
  have hτ'_le : τ' ≤ τstar := hmin' ▸ (hglob p' hp'_pos hp'_bud.le).1
  have hτ'_ge : τstar ≤ τ' := by
    by_contra hlt; push Not at hlt
    have hplt : ∀ j, p' j * δ p' j < pstar j * δ pstar j := fun j ↦ by
      have hstrict : deWeightedSINR κUE η p' (δ p') j <
          deWeightedSINR κUE η pstar (δ pstar) j := by
        rw [hp'_sinr j, hsinr j]; exact hlt
      rw [hsinr_eq, hsinr_eq] at hstrict
      exact (deWeightedSINR_prod_lt_iff hκUE (hη j)
        (mul_pos (hp'_pos j) (hδ_pos p' hp'_pos j))
        (mul_pos (hpstar j) (hδ_pos pstar hpstar j))).mp hstrict
    have hle := coupledDeDelta_prod_le_implies_le hM hκUE hκBS hσ hR hRne hp'_pos hpstar
      fun j ↦ (hplt j).le
    have hne : p' ≠ pstar := fun h ↦ by subst h; exact lt_irrefl _ (hplt 0)
    obtain ⟨j₀, hj₀⟩ : ∃ j₀, p' j₀ < pstar j₀ := by
      by_contra hall; push Not at hall
      exact hne (funext fun j ↦ le_antisymm (hle j) (hall j))
    have hsum_lt : ∑ i : Fin K, β i * p' i < ∑ i : Fin K, β i * pstar i :=
      Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hle i) (hβ i).le)
        ⟨j₀, Finset.mem_univ j₀, mul_lt_mul_of_pos_left hj₀ (hβ j₀)⟩
    have hbud_lt : (1 / (M : ℝ)) * ∑ i : Fin K, β i * p' i < pmax := by
      rw [← hbudget]; exact mul_lt_mul_of_pos_left hsum_lt (one_div_pos.mpr hMpos)
    linarith
  have hτeq : τ' = τstar := le_antisymm hτ'_le hτ'_ge
  exact ⟨hτeq, (hglob p' hp'_pos hp'_bud.le).2.mp (hmin'.trans hτeq)⟩

end CoupledPowerAnalysis

end Papers.arxiv_2107_02626
