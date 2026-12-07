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

public import PaperLib.Analysis.OperatorIdeal.SchattenHolder
public import PaperLib.Optimization.Minimax.SionMinimax
public import Mathlib.Analysis.Convex.Extreme
public import Papers.arxiv_2111_11855.Defs

import PaperLib.Analysis.Matrix.NumericalRange
import TauCeti.Algebra.Order.BigOperators.Sum.ByParts
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Minimax Duality, Extreme Points, and Paired Rotations

Section 2 majorization preliminaries (`isWeaklyMajorizedBy_singularValuesVec_add`,
`isLogMajorizedBy_singularValuesVec_mul`, `isWeaklyMajorizedBy_singularValuesVec_mul`), the paired
rotation matrix family $R_n(\theta)$, Parker--Fillmore zero-diagonal unitary
similarity, and Section 4.1 fundamental characterizations (Lemma 4.1, Theorem 4.2, Lemma 4.2,
Sion's minimax Theorem 4.3, Theorem 4.4, Stampfli's $k = 1$ identity, and Corollary 4.5) for
`arXiv:2111.11855v3`.
-/

public section
noncomputable section

open scoped Matrix BigOperators

namespace Papers.arxiv_2111_11855

open Matrix

/-! ### 1. Section 2 weak and log-majorization preliminaries -/

section MajorizationPrelims
variable {m n : ℕ}

/-- Right-multiplying a weak majorization by an antitone nonnegative weight preserves
`TauCeti.IsWeaklyMajorizedBy` via summation by parts. -/
theorem isWeaklyMajorizedBy_mul_right_of_antitone {x y w : Fin n → ℝ}
    (hxy : TauCeti.IsWeaklyMajorizedBy x y) (hw : Antitone w) (hw0 : 0 ≤ w) :
    TauCeti.IsWeaklyMajorizedBy (x * w) (y * w) where
  antitone_left _ _ hij :=
    mul_le_mul (hxy.antitone_left hij) (hw hij) (hw0 _) (hxy.nonneg_left _)
  antitone_right _ _ hij :=
    mul_le_mul (hxy.antitone_right hij) (hw hij) (hw0 _) (hxy.nonneg_right _)
  nonneg_left i := mul_nonneg (hxy.nonneg_left i) (hw0 i)
  nonneg_right i := mul_nonneg (hxy.nonneg_right i) (hw0 i)
  prefixSum_le k := by
    let x' : ℕ → ℝ := fun i ↦ if hi : i < n then x ⟨i, hi⟩ else 0
    let y' : ℕ → ℝ := fun i ↦ if hi : i < n then y ⟨i, hi⟩ else 0
    let w' : ℕ → ℝ := fun i ↦ if hi : i < n then w ⟨i, hi⟩ else 0
    have hpx (r : ℕ) : TauCeti.prefixSum r x = ∑ i ∈ Finset.range (min r n), x' i := by
      have hx : x = fun i : Fin n ↦ x' i := by ext i; simp [x', i.isLt]
      conv_lhs => rw [hx]
      exact TauCeti.prefixSum_eq_sum_range r x'
    have hpy (r : ℕ) : TauCeti.prefixSum r y = ∑ i ∈ Finset.range (min r n), y' i := by
      have hy : y = fun i : Fin n ↦ y' i := by ext i; simp [y', i.isLt]
      conv_lhs => rw [hy]
      exact TauCeti.prefixSum_eq_sum_range r y'
    have hx_eq : TauCeti.prefixSum k (x * w) = ∑ i ∈ Finset.range (min k n), w' i * x' i := by
      have hxw : x * w = fun i : Fin n ↦ w' i * x' i := by
        ext i; simp [x', w', i.isLt, mul_comm]
      conv_lhs => rw [hxw]
      exact TauCeti.prefixSum_eq_sum_range k (fun i ↦ w' i * x' i)
    have hy_eq : TauCeti.prefixSum k (y * w) = ∑ i ∈ Finset.range (min k n), w' i * y' i := by
      have hyw : y * w = fun i : Fin n ↦ w' i * y' i := by
        ext i; simp [y', w', i.isLt, mul_comm]
      conv_lhs => rw [hyw]
      exact TauCeti.prefixSum_eq_sum_range k (fun i ↦ w' i * y' i)
    rw [hx_eq, hy_eq]; simp_rw [← smul_eq_mul]
    refine TauCeti.sum_range_smul_le_sum_range_smul (fun r hr ↦ ?_) (fun i hi ↦ ?_) ?_
    · have hrn : r ≤ n := hr.trans (min_le_right k n)
      have h1 := hpx r; have h2 := hpy r
      rw [min_eq_left hrn] at h1 h2; rw [← h1, ← h2]; exact hxy.prefixSum_le r
    · have hi1 : i + 1 < n := hi.trans_le (min_le_right k n)
      have hi0 : i < n := Nat.lt_of_succ_lt hi1
      simpa [w', hi0, hi1] using hw (Fin.mk_le_mk.mpr (Nat.le_succ i))
    · dsimp only [w']; split_ifs with h
      · exact hw0 _
      · exact le_rfl

/-- Coordinatewise product of two weak majorizations (`x * z ≺_w y * w`). -/
theorem isWeaklyMajorizedBy_mul {x y z w : Fin n → ℝ}
    (hxy : TauCeti.IsWeaklyMajorizedBy x y) (hzw : TauCeti.IsWeaklyMajorizedBy z w) :
    TauCeti.IsWeaklyMajorizedBy (x * z) (y * w) := by
  have h1 := isWeaklyMajorizedBy_mul_right_of_antitone hxy hzw.antitone_left hzw.nonneg_left
  have h2 := isWeaklyMajorizedBy_mul_right_of_antitone hzw hxy.antitone_right hxy.nonneg_right
  have h2' : TauCeti.IsWeaklyMajorizedBy (y * z) (y * w) := by
    rwa [mul_comm z y, mul_comm w y] at h2
  exact h1.trans h2'

/-- Subadditivity of singular values in weak majorization:
$\boldsymbol{\sigma}(A + B) \prec_w \boldsymbol{\sigma}(A) + \boldsymbol{\sigma}(B)$
(`Preliminaries.tex`, line 32). -/
theorem isWeaklyMajorizedBy_singularValuesVec_add (A B : Matrix (Fin m) (Fin n) ℂ) :
    TauCeti.IsWeaklyMajorizedBy (singularValuesVec (A + B))
      (singularValuesVec A + singularValuesVec B) := by
  simpa [singularValuesVec_def, Pi.add_def, map_add] using
    (toEuclideanLin A).isWeaklyMajorizedBy_singularValues_add (toEuclideanLin B) n

/-- Horn's log-majorization inequality for matrix products:
$\boldsymbol{\sigma}(A B) \prec_{\log} \boldsymbol{\sigma}(A) \boldsymbol{\sigma}(B)$. -/
theorem isLogMajorizedBy_singularValuesVec_mul (A B : Matrix (Fin n) (Fin n) ℂ) :
    TauCeti.IsLogMajorizedBy (singularValuesVec (A * B))
      (singularValuesVec A * singularValuesVec B) := by
  have hcomp : toEuclideanCLM (𝕜 := ℂ) (A * B) =
      (toEuclideanCLM (𝕜 := ℂ) A).comp (toEuclideanCLM (𝕜 := ℂ) B) := by
    ext x r
    simp [toLpLin_apply, Matrix.mulVec_mulVec]
  have hlog := (toEuclideanCLM (𝕜 := ℂ) A).isLogMajorizedBy_singularValue_comp
    (toEuclideanCLM (𝕜 := ℂ) B) n
  have heq (M : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
      ((toEuclideanCLM (𝕜 := ℂ) M).singularValue j : ℝ) = singularValuesVec M j := by
    rw [ContinuousLinearMap.singularValue_eq_linearMap_singularValues,
      coe_toEuclideanCLM_eq_toEuclideanLin]
    simp [singularValuesVec_apply]
  rw [← hcomp] at hlog
  simpa only [heq, Pi.mul_def] using hlog

/-- Horn's weak majorization inequality for matrix products:
$\boldsymbol{\sigma}(A B) \prec_w \boldsymbol{\sigma}(A) \boldsymbol{\sigma}(B)$
(`Preliminaries.tex`, line 33). -/
theorem isWeaklyMajorizedBy_singularValuesVec_mul (A B : Matrix (Fin n) (Fin n) ℂ) :
    TauCeti.IsWeaklyMajorizedBy (singularValuesVec (A * B))
      (singularValuesVec A * singularValuesVec B) := by
  simpa only [Real.rpow_one] using
    (isLogMajorizedBy_singularValuesVec_mul A B).isWeaklyMajorizedBy_rpow zero_lt_one

end MajorizationPrelims

/-! ### 2. Paired rotation matrix family $R_n(\theta)$ -/

/-- The $n \times n$ paired rotation matrix $R_n(\theta)$ (`application.tex`, Definition 5.15),
coupling opposite indices $(i, i.\mathrm{rev})$ by $2 \times 2$ rotation blocks
and fixing the central index when $n$ is odd. -/
def pairedRotation (n : ℕ) (θ : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦
    if i = j then
      if i = i.rev then 1 else (Real.cos θ : ℂ)
    else if j = i.rev then
      if i < j then -(Real.sin θ : ℂ) else (Real.sin θ : ℂ)
    else 0

theorem pairedRotation_def (n : ℕ) (θ : ℝ) :
    pairedRotation n θ = Matrix.of fun i j ↦
      if i = j then
        if i = i.rev then 1 else (Real.cos θ : ℂ)
      else if j = i.rev then
        if i < j then -(Real.sin θ : ℂ) else (Real.sin θ : ℂ)
      else 0 := by rfl

@[simp, grind =] theorem pairedRotation_apply (n : ℕ) (θ : ℝ) (i j : Fin n) :
    pairedRotation n θ i j =
      if i = j then
        if i = i.rev then 1 else (Real.cos θ : ℂ)
      else if j = i.rev then
        if i < j then -(Real.sin θ : ℂ) else (Real.sin θ : ℂ)
      else 0 := by rfl

@[simp] theorem pairedRotation_zero (n : ℕ) :
    pairedRotation n 0 = (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext i j; simp only [pairedRotation_apply, Real.cos_zero, Complex.ofReal_one, ite_self,
    Real.sin_zero, Complex.ofReal_zero, neg_zero, Matrix.one_apply]

private lemma pairedRotation_diag_self (n : ℕ) (θ : ℝ) (i : Fin n) (h : i = i.rev) :
    pairedRotation n θ i i = 1 := by
  rw [pairedRotation_apply]; split_ifs <;> first | rfl | contradiction

private lemma pairedRotation_diag_ne (n : ℕ) (θ : ℝ) (i : Fin n) (h : i ≠ i.rev) :
    pairedRotation n θ i i = (Real.cos θ : ℂ) := by
  rw [pairedRotation_apply]; split_ifs <;> first | rfl | contradiction

private lemma pairedRotation_rev_of_lt (n : ℕ) (θ : ℝ) (i : Fin n) (h : i < i.rev) :
    pairedRotation n θ i i.rev = -(Real.sin θ : ℂ) := by
  have h1 : i ≠ i.rev := h.ne
  simp only [pairedRotation_apply, h1, h, ↓reduceIte]

private lemma pairedRotation_rev_of_gt (n : ℕ) (θ : ℝ) (i : Fin n) (h : i.rev < i) :
    pairedRotation n θ i i.rev = (Real.sin θ : ℂ) := by
  have h1 : i ≠ i.rev := h.ne'
  simp only [pairedRotation_apply, h1, not_lt.mpr h.le, ↓reduceIte]

private lemma pairedRotation_zero_of_ne (n : ℕ) (θ : ℝ) (i j : Fin n) (h1 : i ≠ j)
    (h2 : j ≠ i.rev) : pairedRotation n θ i j = 0 := by
  simp only [pairedRotation_apply, h1, h2, ↓reduceIte]

@[simp] theorem pairedRotation_conjTranspose (n : ℕ) (θ : ℝ) :
    (pairedRotation n θ)ᴴ = pairedRotation n (-θ) := by
  ext i j
  rw [conjTranspose_apply, RCLike.star_def]
  by_cases hij : i = j
  · subst hij
    by_cases hrev : i = i.rev
    · rw [pairedRotation_diag_self _ _ _ hrev, pairedRotation_diag_self _ _ _ hrev, map_one]
    · rw [pairedRotation_diag_ne _ _ _ hrev, pairedRotation_diag_ne _ _ _ hrev,
        Complex.conj_ofReal, Real.cos_neg]
  · by_cases hrev : j = i.rev
    · subst hrev
      have hrev' : i = i.rev.rev := (Fin.rev_rev i).symm
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hgt' : i.rev.rev < i.rev := by rwa [Fin.rev_rev]
        have h1 : pairedRotation n θ i.rev i = (Real.sin θ : ℂ) := by
          simpa [Fin.rev_rev] using pairedRotation_rev_of_gt n θ i.rev hgt'
        rw [h1, pairedRotation_rev_of_lt n (-θ) i hlt, Complex.conj_ofReal, Real.sin_neg,
          Complex.ofReal_neg, neg_neg]
      · have hlt' : i.rev < i.rev.rev := by rwa [Fin.rev_rev]
        have h1 : pairedRotation n θ i.rev i = -(Real.sin θ : ℂ) := by
          simpa [Fin.rev_rev] using pairedRotation_rev_of_lt n θ i.rev hlt'
        rw [h1, pairedRotation_rev_of_gt n (-θ) i hgt, map_neg, Complex.conj_ofReal, Real.sin_neg,
          Complex.ofReal_neg]
    · have hrev' : i ≠ j.rev := fun h ↦ hrev (Fin.rev_eq_iff.mp h.symm)
      rw [pairedRotation_zero_of_ne n θ j i (Ne.symm hij) hrev',
        pairedRotation_zero_of_ne n (-θ) i j hij hrev, map_zero]

@[simp] theorem pairedRotation_transpose (n : ℕ) (θ : ℝ) :
    (pairedRotation n θ)ᵀ = pairedRotation n (-θ) := by
  rw [← pairedRotation_conjTranspose]
  ext i j; simp only [transpose_apply, conjTranspose_apply, pairedRotation_apply, RCLike.star_def]
  split_ifs
  · exact (map_one _).symm
  · exact (Complex.conj_ofReal _).symm
  · rw [map_neg, Complex.conj_ofReal]
  · exact (Complex.conj_ofReal _).symm
  · exact (map_zero _).symm

/-- Group law $R_n(\alpha) R_n(\beta) = R_n(\alpha + \beta)$ for `pairedRotation`. -/
theorem pairedRotation_mul_pairedRotation (n : ℕ) (α β : ℝ) :
    pairedRotation n α * pairedRotation n β = pairedRotation n (α + β) := by
  let hdiag := pairedRotation_diag_self n
  let hdiag_ne := pairedRotation_diag_ne n
  let hoff_lt := pairedRotation_rev_of_lt n
  let hoff_gt := pairedRotation_rev_of_gt n
  let hzero_at := pairedRotation_zero_of_ne n
  ext i j; rw [Matrix.mul_apply]
  by_cases hc : i = i.rev
  · rw [Finset.sum_eq_single i]
    · rw [hdiag α i hc, one_mul]
      by_cases hij : i = j
      · subst hij; rw [hdiag β i hc, hdiag (α + β) i hc]
      · have hrev : j ≠ i.rev := hc ▸ Ne.symm hij
        rw [hzero_at β i j hij hrev, hzero_at (α + β) i j hij hrev]
    · intro k _ hki
      rw [hzero_at α i k (Ne.symm hki) (hc ▸ hki), zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · have hne : i.rev ≠ i := Ne.symm hc
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i.rev⟩)]
    have hzero : ∑ k ∈ (Finset.univ.erase i).erase i.rev,
        pairedRotation n α i k * pairedRotation n β k j = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        obtain ⟨hkrev, hki⟩ := Finset.mem_erase.mp hk
        rw [hzero_at α i k (Ne.symm (Finset.mem_erase.mp hki).1) hkrev, zero_mul]
    rw [hzero, add_zero]
    have hrev_nc : i.rev ≠ i.rev.rev := by rwa [Fin.rev_rev]
    by_cases hij : j = i
    · subst hij
      rw [hdiag_ne α j hc, hdiag_ne β j hc, hdiag_ne (α + β) j hc]
      rcases lt_or_gt_of_ne hc with hlt | hgt
      · have hgt' : j.rev.rev < j.rev := by rwa [Fin.rev_rev]
        have h1 : pairedRotation n β j.rev j = (Real.sin β : ℂ) := by
          simpa [Fin.rev_rev] using hoff_gt β j.rev hgt'
        rw [hoff_lt α j hlt, h1, Real.cos_add]; push_cast; ring
      · have hlt' : j.rev < j.rev.rev := by rwa [Fin.rev_rev]
        have h1 : pairedRotation n β j.rev j = -(Real.sin β : ℂ) := by
          simpa [Fin.rev_rev] using hoff_lt β j.rev hlt'
        rw [hoff_gt α j hgt, h1, Real.cos_add]; push_cast; ring
    · by_cases hjrev : j = i.rev
      · subst hjrev
        rw [hdiag_ne α i hc, hdiag_ne β i.rev hrev_nc]
        rcases lt_or_gt_of_ne hc with hlt | hgt
        · rw [hoff_lt α i hlt, hoff_lt β i hlt, hoff_lt (α + β) i hlt, Real.sin_add]
          push_cast; ring
        · rw [hoff_gt α i hgt, hoff_gt β i hgt, hoff_gt (α + β) i hgt, Real.sin_add]
          push_cast; ring
      · have hjrev' : j ≠ i.rev.rev := by rwa [Fin.rev_rev]
        rw [hzero_at β i j (Ne.symm hij) hjrev, hzero_at β i.rev j (Ne.symm hjrev) hjrev',
          hzero_at (α + β) i j (Ne.symm hij) hjrev, mul_zero, mul_zero, add_zero]

/-- `pairedRotation n θ` belongs to the unitary group $\mathbf{U}(n)$. -/
theorem pairedRotation_mem_unitaryGroup (n : ℕ) (θ : ℝ) :
    pairedRotation n θ ∈ unitaryGroup (Fin n) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, pairedRotation_conjTranspose,
    pairedRotation_mul_pairedRotation, add_neg_cancel, pairedRotation_zero]

/-! ### 3. Parker--Fillmore zero-diagonal unitary similarity, Lemma 4.1, and Theorem 4.2 -/

private def matrixOfOrthonormalBasis {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) : unitaryGroup (Fin n) ℂ :=
  ⟨Matrix.of fun r j ↦ (b j).ofLp r, by
    have hU : (Matrix.of fun r j ↦ (b j).ofLp r)ᴴ * (Matrix.of fun r j ↦ (b j).ofLp r) = 1 := by
      ext i j
      simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
      simpa [PiLp.inner_apply, RCLike.inner_apply, mul_comm] using
        orthonormal_iff_ite.mp b.orthonormal i j
    rw [mem_unitaryGroup_iff']
    simpa [star_eq_conjTranspose] using hU⟩

/-- **Parker--Fillmore zero-diagonal unitary similarity** (used in Corollary 4.8 and Section 4.3):
every traceless matrix $M \in M_n(\mathbb{C})$ is unitarily similar to a matrix with identically
zero main diagonal. -/
theorem exists_unitary_conj_diag_eq_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (htr : M.trace = 0) :
    ∃ U : unitaryGroup (Fin n) ℂ,
      ∀ i : Fin n,
        ((U : Matrix (Fin n) (Fin n) ℂ)ᴴ * M * (U : Matrix (Fin n) (Fin n) ℂ)) i i = 0 := by
  induction n with
  | zero => exact ⟨1, fun i ↦ Fin.elim0 i⟩
  | succ m ih =>
    have h0mem : (0 : ℂ) ∈ M.numericalRange := by
      have hconv := M.convex_numericalRange
      have hw_nonneg : ∀ i : Fin (m + 1), (0 : ℝ) ≤ (1 / ((m + 1 : ℕ) : ℝ)) := fun _ ↦ by
        positivity
      have hw_sum : ∑ _i : Fin (m + 1), (1 / ((m + 1 : ℕ) : ℝ)) = 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega))]
      have hmem := hconv.sum_mem (t := Finset.univ) (w := fun _ ↦ 1 / ((m + 1 : ℕ) : ℝ))
        (z := fun i ↦ M i i) (fun i _ ↦ hw_nonneg i) hw_sum
        (fun i _ ↦ M.diag_mem_numericalRange i)
      have hsum_eq : ∑ i : Fin (m + 1), (1 / ((m + 1 : ℕ) : ℝ)) • M i i = 0 := by
        simp_rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul, ← Finset.mul_sum]
        have htr' : ∑ i : Fin (m + 1), M i i = 0 := htr
        rw [htr', mul_zero]
      rwa [hsum_eq] at hmem
    rw [M.numericalRange_eq_image_sphere] at h0mem
    obtain ⟨u₀, hu₀_mem, hu₀_zero⟩ := h0mem
    have hu₀_norm : ‖u₀‖ = 1 := by simpa [Metric.mem_sphere] using hu₀_mem
    let v : Fin (m + 1) → EuclideanSpace ℂ (Fin (m + 1)) := fun i ↦ if i = 0 then u₀ else 0
    have hv : Orthonormal ℂ (({0} : Set (Fin (m + 1))).domRestrict v) := by
      rw [orthonormal_iff_ite]; rintro ⟨i, hi⟩ ⟨j, hj⟩
      simp only [Set.mem_singleton_iff] at hi hj; subst hi; subst hj
      simp [Set.domRestrict, v, inner_self_eq_norm_sq_to_K, hu₀_norm]
    obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
    have hb0 : b 0 = u₀ := by simpa [v] using hb 0 (Set.mem_singleton 0)
    let U₁ := matrixOfOrthonormalBasis b
    let N : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := (U₁ : Matrix _ _ ℂ)ᴴ * M * (U₁ : Matrix _ _ ℂ)
    have hN00 : N 0 0 = 0 := by
      have h1 : N 0 0 = inner ℂ (b 0) (toEuclideanLin M (b 0)) := by
        calc N 0 0
            = ∑ j, (∑ r, (starRingEnd ℂ) ((b 0).ofLp r) * M r j) * (b 0).ofLp j := by
              simp [N, U₁, matrixOfOrthonormalBasis, Matrix.mul_apply, conjTranspose_apply]
          _ = ∑ j, ∑ r, (starRingEnd ℂ) ((b 0).ofLp r) * M r j * (b 0).ofLp j :=
              Finset.sum_congr rfl fun j _ ↦ Finset.sum_mul _ _ _
          _ = ∑ r, ∑ j, (starRingEnd ℂ) ((b 0).ofLp r) * M r j * (b 0).ofLp j := Finset.sum_comm
          _ = ∑ r, (∑ j, M r j * (b 0).ofLp j) * (starRingEnd ℂ) ((b 0).ofLp r) :=
              Finset.sum_congr rfl fun r _ ↦ by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
          _ = inner ℂ (b 0) (toEuclideanLin M (b 0)) := by
              simp [PiLp.inner_apply, RCLike.inner_apply, toLpLin_apply, mulVec, dotProduct]
      rw [h1, hb0]; exact hu₀_zero
    have hNtr : N.trace = 0 := by
      have hU₁ : U₁.1 * U₁.1ᴴ = 1 := by
        simpa [star_eq_conjTranspose] using Unitary.coe_mul_star_self U₁
      have hNtr' : (U₁.1ᴴ * M * U₁.1).trace = M.trace := by
        rw [trace_mul_cycle, hU₁, one_mul]
      exact hNtr'.trans htr
    let M' : Matrix (Fin m) (Fin m) ℂ := N.submatrix Fin.succ Fin.succ
    have hM'tr : M'.trace = 0 := by
      have hsplit : N.trace = N 0 0 + M'.trace := by
        simp only [Matrix.trace, diag_apply, Fin.sum_univ_succ, M', submatrix_apply]
      rw [hN00, zero_add] at hsplit; exact hsplit.symm.trans hNtr
    obtain ⟨U₂, hU₂⟩ := ih hM'tr
    let U₂_ext : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
      Matrix.of (Fin.cases (Fin.cases 1 (fun _ ↦ 0))
        (fun i ↦ Fin.cases 0 (fun j ↦ U₂.1 i j)))
    have hU₂_mem : U₂_ext ∈ unitaryGroup (Fin (m + 1)) ℂ := by
      have hsub : U₂.1ᴴ * U₂.1 = 1 := by
        simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self U₂
      rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp [U₂_ext]
      · simp [U₂_ext, Ne.symm (Fin.succ_ne_zero j')]
      · simp [U₂_ext]
      · simp only [U₂_ext, conjTranspose_apply, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
          mul_zero, zero_add]
        have hij := congr_fun (congr_fun hsub i') j'
        simpa [Matrix.mul_apply, Matrix.one_apply, Fin.succ_inj] using hij
    refine ⟨U₁ * ⟨U₂_ext, hU₂_mem⟩, fun i ↦ ?_⟩
    have hassoc : ((U₁ * ⟨U₂_ext, hU₂_mem⟩ : unitaryGroup (Fin (m + 1)) ℂ) : Matrix _ _ ℂ)ᴴ * M *
        ((U₁ * ⟨U₂_ext, hU₂_mem⟩ : unitaryGroup (Fin (m + 1)) ℂ) : Matrix _ _ ℂ) =
        U₂_extᴴ * N * U₂_ext := by
      simp only [Submonoid.coe_mul, conjTranspose_mul, Matrix.mul_assoc, N]
    rw [hassoc]
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · simp only [Matrix.mul_apply, Fin.sum_univ_succ, conjTranspose_apply, U₂_ext, Matrix.of_apply,
        Fin.cases_zero, Fin.cases_succ, star_one, star_zero, one_mul, zero_mul,
        Finset.sum_const_zero, add_zero, mul_one, mul_zero, hN00]
    · have hi' := hU₂ i'
      simp only [Matrix.mul_apply, Fin.sum_univ_succ, conjTranspose_apply, U₂_ext, Matrix.of_apply,
        Fin.cases_zero, Fin.cases_succ, star_zero, zero_mul, zero_add, mul_zero]
      have hterm : ∑ x : Fin m,
          (∑ x_1 : Fin m, (starRingEnd ℂ) (U₂.1 x_1 i') * N x_1.succ x.succ) *
          U₂.1 x i' = (U₂.1ᴴ * M' * U₂.1) i' i' := by
        simp [Matrix.mul_apply, conjTranspose_apply, M', submatrix_apply]
      exact hterm.trans hi'

/-- **Lemma 4.1** (`properties.tex`, lines 37--44): for any two $n \times m$
isometries $U, V$ with $m \le n$, there exists $Q \in \mathbf{U}(n)$ such that $Q U = V$. -/
theorem exists_unitary_mul_eq_of_isMatrixIsometry {n m : ℕ} (hmn : m ≤ n)
    {U V : Matrix (Fin n) (Fin m) ℂ} (hU : IsMatrixIsometry U) (hV : IsMatrixIsometry V) :
    ∃ Q : unitaryGroup (Fin n) ℂ, (Q : Matrix (Fin n) (Fin n) ℂ) * U = V := by
  let E : Matrix (Fin n) (Fin m) ℂ :=
    Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then (1 : ℂ) else 0
  have hext (W : Matrix (Fin n) (Fin m) ℂ) (hW : IsMatrixIsometry W) :
      ∃ R : unitaryGroup (Fin n) ℂ, R.1 * E = W := by
    let v : Fin n → EuclideanSpace ℂ (Fin n) := fun i ↦
      if hi : (i : ℕ) < m then WithLp.toLp 2 (fun r ↦ W r ⟨i, hi⟩) else 0
    let s : Set (Fin n) := {i | (i : ℕ) < m}
    have hv : Orthonormal ℂ (s.domRestrict v) := by
      rw [orthonormal_iff_ite]; rintro ⟨i, hi⟩ ⟨j, hj⟩
      simp only [s, Set.mem_ofPred_eq] at hi hj
      have hcol := congr_fun (congr_fun ((isMatrixIsometry_iff W).mp hW) ⟨i, hi⟩) ⟨j, hj⟩
      simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, Fin.mk.injEq] at hcol
      simp only [Set.domRestrict, v, hi, hj, ↓reduceDIte, Subtype.mk.injEq, Fin.ext_iff]
      simpa [PiLp.inner_apply, RCLike.inner_apply, mul_comm] using hcol
    obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
    refine ⟨matrixOfOrthonormalBasis b, ?_⟩
    ext r j
    rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE hmn j)]
    · have hj : Fin.castLE hmn j ∈ s := by simp [s, j.isLt]
      have hbj := hb (Fin.castLE hmn j) hj
      have hv_apply : (b (Fin.castLE hmn j)).ofLp r = W r j := by
        simpa [v, j.isLt] using congr_fun (congrArg WithLp.ofLp hbj) r
      simp [E, matrixOfOrthonormalBasis, hv_apply]
    · intro k _ hk
      have hkj : (k : ℕ) ≠ (j : ℕ) := fun h ↦ hk (Fin.ext h)
      simp [E, hkj]
    · intro h; exact absurd (Finset.mem_univ _) h
  obtain ⟨RU, hRU⟩ := hext U hU
  obtain ⟨RV, hRV⟩ := hext V hV
  refine ⟨RV * star RU, ?_⟩
  have hU_unit : RU.1ᴴ * RU.1 = 1 := by
    simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self RU
  calc ((RV * star RU : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * U
      = RV.1 * (RU.1ᴴ * (RU.1 * E)) := by
        rw [hRU]
        simp [Submonoid.coe_mul, Unitary.coe_star, star_eq_conjTranspose, Matrix.mul_assoc]
    _ = RV.1 * ((RU.1ᴴ * RU.1) * E) := by rw [← Matrix.mul_assoc RU.1ᴴ]
    _ = V := by rw [hU_unit, Matrix.one_mul, hRV]

/-- **Theorem 4.2** (`properties.tex`, lines 46--67): when $n \ne 1$ or
$k = 0$ (in particular for all $n \ge 2$ and all $k$), the maximum of $\|A Q\|_{(k)}^\delta$ over
$Q \in \mathbf{U}(n)$ equals the Ky Fan norm $\|A\|_{(k)}$. -/
theorem isGreatest_discrepancyNorm_mul_unitary {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hn : n ≠ 1 ∨ k = 0) :
    IsGreatest ((fun Q : unitaryGroup (Fin n) ℂ ↦
      discrepancyNorm (A * (Q : Matrix (Fin n) (Fin n) ℂ)) k) '' Set.univ)
      (kyFanNorm A k) := by
  refine ⟨?_, ?_⟩
  · rcases eq_or_ne k 0 with rfl | hk0
    · exact ⟨1, Set.mem_univ _, by simp⟩
    rcases eq_or_ne n 0 with rfl | hn0
    · exact ⟨1, Set.mem_univ _, by simp [Subsingleton.elim A 0]⟩
    have hn2 : 2 ≤ n := by have := hn.resolve_right hk0; omega
    let m := min k n
    have hmn : m ≤ n := min_le_right k n
    obtain ⟨M₀, hM₀⟩ := tracelessPartialIsometrySet_nonempty_iff.mpr (Or.inr ⟨hn2, hmn⟩)
    rw [mem_tracelessPartialIsometrySet_iff, mem_partialIsometryOrderSet_iff] at hM₀
    obtain ⟨⟨U₀, V₀, hU₀, hV₀, rfl⟩, htr₀⟩ := hM₀
    obtain ⟨_, hKFmem, hKF⟩ := (isGreatest_re_trace_partialIsometryOrderSet A hmn).1
    rw [mem_partialIsometryOrderSet_iff] at hKFmem
    obtain ⟨Uhat, Vhat, hUhat, hVhat, rfl⟩ := hKFmem
    obtain ⟨R, hR⟩ := exists_unitary_mul_eq_of_isMatrixIsometry hmn hU₀ hUhat
    have hRR : R.1ᴴ * R.1 = 1 := by
      simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self R
    have hRV₀ : IsMatrixIsometry (R.1 * V₀) := by
      rw [isMatrixIsometry_iff, conjTranspose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc R.1ᴴ, hRR, Matrix.one_mul]
      exact (isMatrixIsometry_iff V₀).mp hV₀
    obtain ⟨Q₁, hQ₁⟩ := exists_unitary_mul_eq_of_isMatrixIsometry hmn hRV₀ hVhat
    let M : Matrix (Fin n) (Fin n) ℂ := R.1 * (V₀ * U₀ᴴ) * R.1ᴴ
    have hM_mem : M ∈ tracelessKyFanDualBall n k := by
      have hRU₀ : IsMatrixIsometry (R.1 * U₀) := by rwa [hR]
      have hMp : M ∈ partialIsometryOrderSet n m :=
        (mem_partialIsometryOrderSet_iff).mpr
          ⟨R.1 * U₀, R.1 * V₀, hRU₀, hRV₀, by simp [M, conjTranspose_mul, Matrix.mul_assoc]⟩
      have hMk := (mem_kyFanDualBall_iff).mp (partialIsometryOrderSet_subset_kyFanDualBall n m hMp)
      refine (mem_tracelessKyFanDualBall_iff).mpr ⟨(mem_kyFanDualBall_iff).mpr
        ⟨hMk.1, hMk.2.trans (Nat.cast_le.mpr (min_le_left k n))⟩, ?_⟩
      dsimp only [M]; rw [trace_mul_cycle, hRR, one_mul, htr₀]
    have htr_eq : ((A * Q₁.1) * M).trace = (A * (Vhat * Uhatᴴ)).trace := by
      have hprod : Q₁.1 * M = Vhat * Uhatᴴ := by
        calc Q₁.1 * M
            = (Q₁.1 * (R.1 * V₀)) * (R.1 * U₀)ᴴ := by
              simp [M, conjTranspose_mul, Matrix.mul_assoc]
          _ = Vhat * Uhatᴴ := by rw [hQ₁, hR]
      rw [Matrix.mul_assoc A, hprod]
    have hkf_m : kyFanNorm A m = kyFanNorm A k := by
      dsimp only [m]
      rcases le_or_gt k n with hkn | hnk
      · rw [min_eq_left hkn]
      · rw [min_eq_right hnk.le, kyFanNorm_eq_prefixSum_singularValuesVec,
          kyFanNorm_eq_prefixSum_singularValuesVec, TauCeti.prefixSum_of_le le_rfl,
          TauCeti.prefixSum_of_le hnk.le]
    refine ⟨Q₁, Set.mem_univ Q₁, le_antisymm ?_ ?_⟩
    · exact (discrepancyNorm_le_kyFanNorm _ k).trans_eq (kyFanNorm_mul_unitary A Q₁ k)
    · calc kyFanNorm A k = kyFanNorm A m := hkf_m.symm
        _ = (A * (Vhat * Uhatᴴ)).trace.re := hKF.symm
        _ = ((A * Q₁.1) * M).trace.re := by rw [htr_eq]
        _ ≤ discrepancyNorm (A * Q₁.1) k :=
            (isGreatest_re_trace_tracelessKyFanDualBall _ k).2 ⟨M, hM_mem, rfl⟩
  · rintro _ ⟨Q, -, rfl⟩
    exact (discrepancyNorm_le_kyFanNorm _ k).trans_eq (kyFanNorm_mul_unitary A Q k)

/-- Source note disproof ($n = 1, k = 1$): at $n = 1$, $\|I_1 Q\|_{(1)}^\delta = 0$ for every
$Q \in \mathbf{U}(1)$ while $\|I_1\|_{(1)} = 1$, refuting Theorem 4.2 without $n \ne 1$. -/
theorem discrepancyNorm_mul_unitary_one_ne_kyFanNorm :
    (⨆ Q : unitaryGroup (Fin 1) ℂ,
      discrepancyNorm ((1 : Matrix (Fin 1) (Fin 1) ℂ) * (Q : Matrix (Fin 1) (Fin 1) ℂ)) 1) ≠
      kyFanNorm (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 := by
  have hQ (Q : unitaryGroup (Fin 1) ℂ) :
      discrepancyNorm ((1 : Matrix (Fin 1) (Fin 1) ℂ) * (Q : Matrix (Fin 1) (Fin 1) ℂ)) 1 = 0 := by
    have hscalar : ((1 : Matrix (Fin 1) (Fin 1) ℂ) * (Q : Matrix (Fin 1) (Fin 1) ℂ)) =
        ((Q : Matrix (Fin 1) (Fin 1) ℂ) 0 0) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      ext i j; fin_cases i; fin_cases j; simp
    rw [hscalar, discrepancyNorm_smul, discrepancyNorm_one, mul_zero]
  have hKF : kyFanNorm (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 = 1 := by
    rw [kyFanNorm_eq_prefixSum_singularValuesVec, TauCeti.prefixSum_of_le le_rfl,
      singularValuesVec_one]; simp
  simp_rw [hQ]; rw [ciSup_const, hKF]; norm_num

/-! ### 4. Sion minimax duality (Theorem 4.3, Theorem 4.4, Corollary 4.5, and concavity) -/

/-- **Theorem 4.3 (Sion's minimax theorem)** (`properties.tex`, lines 89--94): re-stated for
nonempty compact convex $X$ and convex $Y$ directly from
`Optimization.exists_iSup_eq_iSup_iInf_of_quasiconvexOn_quasiconcaveOn`. -/
theorem sion_minimax_ereal {E F : Type*}
    [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [Module ℝ F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    {X : Set E} {Y : Set F} {f : E → F → ℝ}
    (hX_ne : X.Nonempty) (hX_conv : Convex ℝ X) (hX_comp : IsCompact X)
    (hlsc : ∀ y ∈ Y, LowerSemicontinuousOn (fun x ↦ f x y) X)
    (hqconv : ∀ y ∈ Y, QuasiconvexOn ℝ X (fun x ↦ f x y))
    (husc : ∀ x ∈ X, UpperSemicontinuousOn (fun y ↦ f x y) Y)
    (hqconc : ∀ x ∈ X, QuasiconcaveOn ℝ Y (fun y ↦ f x y)) :
    (⨅ x ∈ X, ⨆ y ∈ Y, (f x y : EReal)) = ⨆ y ∈ Y, ⨅ x ∈ X, (f x y : EReal) := by
  obtain ⟨xStar, hxStar, hEq⟩ :=
    Optimization.exists_iSup_eq_iSup_iInf_of_quasiconvexOn_quasiconcaveOn
      hX_ne hX_conv hX_comp hlsc hqconv husc hqconc
  refine le_antisymm ?_
    (Optimization.iSup_iInf_le_iInf_iSup (X := X) (Y := Y) (L := fun x y ↦ (f x y : EReal)))
  exact (iInf₂_le xStar hxStar).trans hEq.le

private lemma isGreatest_re_trace_kyFanDualBall {n k : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) :
    IsGreatest ((fun M ↦ (B * M).trace.re) '' kyFanDualBall n k) (kyFanNorm B k) := by
  refine ⟨?_, fun _ ⟨M, hM, h⟩ ↦ h ▸ re_trace_mul_le_kyFanNorm_of_mem_kyFanDualBall B hM⟩
  let m := min k n
  have hmn : m ≤ n := min_le_right k n
  obtain ⟨M, hM, hval⟩ := (isGreatest_re_trace_partialIsometryOrderSet B hmn).1
  have hMb := (mem_kyFanDualBall_iff).mp (partialIsometryOrderSet_subset_kyFanDualBall n m hM)
  have hkf_m : kyFanNorm B m = kyFanNorm B k := by
    dsimp only [m]
    rcases le_or_gt k n with hkn | hnk
    · rw [min_eq_left hkn]
    · rw [min_eq_right hnk.le, kyFanNorm_eq_prefixSum_singularValuesVec,
        kyFanNorm_eq_prefixSum_singularValuesVec, TauCeti.prefixSum_of_le le_rfl,
        TauCeti.prefixSum_of_le hnk.le]
  exact ⟨M, (mem_kyFanDualBall_iff).mpr ⟨hMb.1, hMb.2.trans (Nat.cast_le.mpr (min_le_left k n))⟩,
    hval.trans hkf_m⟩

/-- **Theorem 4.4** (`properties.tex`, lines 96--116):
$\|A\|_{(k)}^\delta = \min_{\alpha \in \mathbb{C}} \|A - \alpha I_n\|_{(k)}$, proved via Sion's
minimax theorem on `kyFanDualBall n k` $\times \mathbb{C}$. -/
theorem isLeast_kyFanNorm_sub_smul {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    IsLeast (Set.range fun α : ℂ ↦ kyFanNorm (A - α • 1) k) (discrepancyNorm A k) := by
  have hleast_pair := isLeast_pairDiscrepancyNorm A A k
  have hrange_eq :
      (Set.range fun α : ℂ ↦ (kyFanNorm (A - α • 1) k + kyFanNorm (A - α • 1) k) / 2) =
        Set.range fun α : ℂ ↦ kyFanNorm (A - α • 1) k := by
    ext r; simp only [Set.mem_range]; exact exists_congr fun α ↦ by ring_nf
  rw [hrange_eq] at hleast_pair
  suffices hEq : discrepancyNorm A k = pairDiscrepancyNorm A A k by rwa [hEq]
  refine le_antisymm ?_ ?_
  · obtain ⟨⟨α, hα⟩, _⟩ := hleast_pair
    exact hα ▸ discrepancyNorm_le_kyFanNorm_sub_smul A α k
  · let L : ℂ → Matrix (Fin n) (Fin n) ℂ → ℝ := fun α M ↦ ((A - α • 1) * M).trace.re
    have hL_cont_x (M : Matrix (Fin n) (Fin n) ℂ) : Continuous fun α : ℂ ↦ L α M :=
      Complex.continuous_re.comp (((continuous_const.sub
        (continuous_id.smul continuous_const)).matrix_mul continuous_const).matrix_trace)
    have hL_cont_y (α : ℂ) : Continuous fun M : Matrix (Fin n) (Fin n) ℂ ↦ L α M :=
      Complex.continuous_re.comp ((continuous_const.matrix_mul continuous_id).matrix_trace)
    have hL_aff_x (M : Matrix (Fin n) (Fin n) ℂ) (a b : ℝ) (hab : a + b = 1) (α β : ℂ) :
        L (a • α + b • β) M = a * L α M + b * L β M := by
      have h1 : A - (a • α + b • β) • (1 : Matrix (Fin n) (Fin n) ℂ) =
          (a : ℂ) • (A - α • 1) + (b : ℂ) • (A - β • 1) := by
        have habC : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
        have hsmul : (a • α + b • β : ℂ) = (a : ℂ) * α + (b : ℂ) * β := by
          simp [Complex.real_smul]
        rw [hsmul, add_smul, smul_sub, smul_sub, smul_smul, smul_smul]
        calc A - (((a : ℂ) * α) • (1 : Matrix (Fin n) (Fin n) ℂ) + ((b : ℂ) * β) • 1)
            = ((a : ℂ) + (b : ℂ)) • A -
                (((a : ℂ) * α) • 1 + ((b : ℂ) * β) • 1) := by rw [habC, one_smul]
          _ = (a : ℂ) • A - ((a : ℂ) * α) • 1 + ((b : ℂ) • A - ((b : ℂ) * β) • 1) := by
                rw [add_smul]; abel
      simp only [L, h1, add_mul, smul_mul_assoc, trace_add, trace_smul, Complex.add_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, smul_eq_mul]
    have hL_conv (M : Matrix (Fin n) (Fin n) ℂ) : ConvexOn ℝ Set.univ (fun α ↦ L α M) :=
      ⟨convex_univ, fun α _ β _ a b _ _ hab ↦ (hL_aff_x M a b hab α β).le⟩
    have hL_conc (α : ℂ) : ConcaveOn ℝ (kyFanDualBall n k) (fun M ↦ L α M) :=
      ⟨convex_kyFanDualBall n k, fun M₁ _ M₂ _ a b _ _ _ ↦ by
        have heq : L α (a • M₁ + b • M₂) = a * L α M₁ + b * L α M₂ := by
          simp only [L, mul_add, mul_smul_comm, trace_add, trace_smul, Complex.add_re,
            Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
            sub_zero]
        exact heq.ge⟩
    obtain ⟨MStar, hMStar, hminimax⟩ :=
      Optimization.exists_iInf_eq_iInf_iSup_of_convexOn_concaveOn
        (X := (Set.univ : Set ℂ)) (Y := kyFanDualBall n k) (L := L)
        ⟨0, zero_mem_kyFanDualBall n k⟩ (convex_kyFanDualBall n k) (isCompact_kyFanDualBall n k)
        (fun M _ ↦ (hL_cont_x M).continuousOn) (fun M _ ↦ hL_conv M)
        (fun α _ ↦ (hL_cont_y α).continuousOn) (fun α _ ↦ hL_conc α)
    have hrhs_ge : (pairDiscrepancyNorm A A k : EReal) ≤
        ⨅ α ∈ (Set.univ : Set ℂ), ⨆ M ∈ kyFanDualBall n k, (L α M : EReal) := by
      refine le_iInf₂ fun α _ ↦ ?_
      obtain ⟨M, hM, hMval⟩ := (isGreatest_re_trace_kyFanDualBall (k := k) (A - α • 1)).1
      refine (EReal.coe_le_coe_iff.mpr (hleast_pair.2 ⟨α, rfl⟩)).trans ?_
      have hMval' : L α M = kyFanNorm (A - α • 1) k := hMval
      change (kyFanNorm (A - α • 1) k : EReal) ≤ _
      rw [← hMval']; exact le_iSup₂_of_le M hM le_rfl
    have hMStar_lower (α : ℂ) : pairDiscrepancyNorm A A k ≤ L α MStar := by
      have hle : (pairDiscrepancyNorm A A k : EReal) ≤ (L α MStar : EReal) :=
        hrhs_ge.trans (hminimax.symm.le.trans (iInf₂_le α (Set.mem_univ α)))
      exact EReal.coe_le_coe_iff.mp hle
    have hMStar_tr : MStar.trace = 0 := by
      by_contra htr
      have hnorm : 0 < ‖MStar.trace‖ := norm_pos_iff.mpr htr
      let t : ℝ := (|((A * MStar).trace.re)| + |pairDiscrepancyNorm A A k| + 1) / ‖MStar.trace‖
      let α₀ : ℂ := ((t / ‖MStar.trace‖ : ℝ) : ℂ) * starRingEnd ℂ MStar.trace
      have hαM : (α₀ * MStar.trace).re = t * ‖MStar.trace‖ := by
        have h1 : α₀ * MStar.trace = ((t / ‖MStar.trace‖ : ℝ) : ℂ) *
            ((Complex.normSq MStar.trace : ℝ) : ℂ) := by
          dsimp only [α₀]
          rw [mul_assoc, Complex.conj_mul', Complex.normSq_eq_norm_sq]; push_cast; rfl
        rw [h1, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq, sq]
        field_simp [hnorm.ne']
      have hLα : L α₀ MStar = (A * MStar).trace.re - t * ‖MStar.trace‖ := by
        simp only [L, sub_mul, smul_mul_assoc, one_mul, trace_sub, trace_smul, smul_eq_mul,
          Complex.sub_re, hαM]
      have ht_mul : t * ‖MStar.trace‖ =
          |((A * MStar).trace.re)| + |pairDiscrepancyNorm A A k| + 1 :=
        div_mul_cancel₀ _ hnorm.ne'
      have hcontra := hMStar_lower α₀
      rw [hLα, ht_mul] at hcontra
      linarith [le_abs_self ((A * MStar).trace.re), neg_le_abs (pairDiscrepancyNorm A A k)]
    have h0 := hMStar_lower 0
    simp only [L, zero_smul, sub_zero] at h0
    exact h0.trans ((isGreatest_re_trace_tracelessKyFanDualBall A k).2
      ⟨MStar, (mem_tracelessKyFanDualBall_iff).mpr ⟨hMStar, hMStar_tr⟩, rfl⟩)

/-- Exact equality `discrepancyNorm A k = pairDiscrepancyNorm A A k` (Theorem 4.4). -/
@[simp] theorem pairDiscrepancyNorm_self {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    pairDiscrepancyNorm A A k = discrepancyNorm A k := by
  have h1 := isLeast_pairDiscrepancyNorm A A k
  have h2 := isLeast_kyFanNorm_sub_smul (k := k) A
  have hrange_eq :
      (Set.range fun α : ℂ ↦ (kyFanNorm (A - α • 1) k + kyFanNorm (A - α • 1) k) / 2) =
        Set.range fun α : ℂ ↦ kyFanNorm (A - α • 1) k := by
    ext r; simp only [Set.mem_range]; exact exists_congr fun α ↦ by ring_nf
  rw [hrange_eq] at h1
  exact h1.unique h2

/-- Exact equality `pairDiscrepancyValues A A = discrepancyValues A`. -/
@[simp] theorem pairDiscrepancyValues_self {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    pairDiscrepancyValues A A = discrepancyValues A := by
  ext i; simp [pairDiscrepancyValues_apply, discrepancyValues_apply]

/-- `discrepancyValues A` is antitone (nonincreasing) for every square matrix $A$. -/
theorem antitone_discrepancyValues {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Antitone (discrepancyValues A) := by
  rw [← pairDiscrepancyValues_self A]; exact antitone_pairDiscrepancyValues A A

/-- **Corollary 4.5** (`properties.tex`, lines 137--142): when $n \ne 1$ or $k = 0$,
$\max_{U \in \mathbf{U}(n)} \min_{\alpha \in \mathbb{C}} \|A - \alpha U\|_{(k)} = \|A\|_{(k)}$. -/
theorem isGreatest_min_kyFanNorm_sub_smul_unitary {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hn : n ≠ 1 ∨ k = 0) :
    IsGreatest ((fun U : unitaryGroup (Fin n) ℂ ↦
      sInf (Set.range fun α : ℂ ↦ kyFanNorm (A - α • (U : Matrix (Fin n) (Fin n) ℂ)) k)) ''
        Set.univ)
      (kyFanNorm A k) := by
  have hterm (U : unitaryGroup (Fin n) ℂ) :
      sInf (Set.range fun α : ℂ ↦ kyFanNorm (A - α • (U : Matrix (Fin n) (Fin n) ℂ)) k) =
        discrepancyNorm (A * ((star U : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) k := by
    have hUU : U.1 * ((star U : unitaryGroup (Fin n) ℂ) : Matrix _ _ ℂ) = 1 := by
      simp [Unitary.coe_star]
    have hrange : (Set.range fun α : ℂ ↦ kyFanNorm (A - α • U.1) k) =
        Set.range fun α : ℂ ↦
          kyFanNorm (A * ((star U : unitaryGroup (Fin n) ℂ) : Matrix _ _ ℂ) - α • 1) k := by
      ext r; simp only [Set.mem_range]; refine exists_congr fun α ↦ ?_
      rw [← kyFanNorm_mul_unitary (A - α • U.1) (star U) k, sub_mul, smul_mul_assoc, hUU]
    rw [hrange, (isLeast_kyFanNorm_sub_smul _).csInf_eq]
  have himg : ((fun U : unitaryGroup (Fin n) ℂ ↦
      sInf (Set.range fun α : ℂ ↦ kyFanNorm (A - α • (U : Matrix (Fin n) (Fin n) ℂ)) k)) ''
        Set.univ) =
      ((fun Q : unitaryGroup (Fin n) ℂ ↦
        discrepancyNorm (A * (Q : Matrix (Fin n) (Fin n) ℂ)) k) '' Set.univ) := by
    ext r; simp only [Set.mem_image, Set.mem_univ, true_and, hterm]
    exact ⟨fun ⟨U, hU⟩ ↦ ⟨star U, hU⟩, fun ⟨Q, hQ⟩ ↦ ⟨star Q, by simpa using hQ⟩⟩
  rw [himg]; exact isGreatest_discrepancyNorm_mul_unitary A hn

/-! ### 5. Stampfli's $k = 1$ theorem (eq. 4.7) and Lemma 4.2 extreme points -/

private lemma norm_toEuclideanLin_eq_kyFanNorm_one {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) :
    ‖toEuclideanCLM (𝕜 := ℂ) B‖ = kyFanNorm B 1 := by
  have h1 : kyFanNorm B 1 = (toEuclideanLin B).singularValues 0 := by
    simp [kyFanNorm_def, LinearMap.kyFanSum_def]
  rw [h1, ← coe_toEuclideanCLM_eq_toEuclideanLin,
    ← ContinuousLinearMap.singularValue_eq_linearMap_singularValues]
  exact congrArg NNReal.toReal
    (ContinuousLinearMap.singularValue_zero (toEuclideanCLM (𝕜 := ℂ) B)).symm

/-- **Stampfli's theorem / eq. (4.7)** (`properties.tex`, lines 123--125): at $k = 1$,
when $n \ge 2$, $\delta_1(A) = \min_{\alpha \in \mathbb{C}} \sigma_1(A - \alpha I_n) =
\max_{\|x\| = \|y\| = 1,\, x \perp y} |\langle A x, y \rangle|$. -/
theorem discrepancyNorm_one_eq_variationalDiscrepancyNorm_one {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (hn : 2 ≤ n) :
    discrepancyNorm A 1 = variationalDiscrepancyNorm A 1 := by
  rw [← partialIsometryDiscrepancyNorm_one_eq_variationalDiscrepancyNorm_one]
  refine le_antisymm ?_ (partialIsometryDiscrepancyNorm_le_discrepancyNorm A 1)
  obtain ⟨⟨α₀, hα₀⟩, hmin⟩ := isLeast_kyFanNorm_sub_smul (k := 1) A
  let B : Matrix (Fin n) (Fin n) ℂ := A - α₀ • 1
  let R : ℝ := kyFanNorm B 1
  have hR_eq : discrepancyNorm A 1 = R := hα₀.symm
  have hR_nonneg : 0 ≤ R := kyFanNorm_nonneg B 1
  rcases eq_or_lt_of_le hR_nonneg with hR0 | hRpos
  · rw [hR_eq, ← hR0]
    have hne : (tracelessPartialIsometrySet n 1).Nonempty :=
      tracelessPartialIsometrySet_nonempty_iff.mpr (Or.inr ⟨hn, by omega⟩)
    obtain ⟨M₀, hM₀⟩ := hne
    have hnegM : -M₀ ∈ tracelessPartialIsometrySet n 1 := by
      have hM₀' := hM₀
      rw [mem_tracelessPartialIsometrySet_iff, mem_partialIsometryOrderSet_iff] at hM₀'
      obtain ⟨⟨U, V, hU, hV, rfl⟩, htr⟩ := hM₀'
      have hnegV : IsMatrixIsometry (-V) := by
        rw [isMatrixIsometry_iff, conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
        exact (isMatrixIsometry_iff V).mp hV
      exact (mem_tracelessPartialIsometrySet_iff).mpr
        ⟨(mem_partialIsometryOrderSet_iff).mpr ⟨U, -V, hU, hnegV, by simp⟩, by simp [htr]⟩
    have hgreat := isGreatest_re_trace_tracelessPartialIsometrySet A hn le_rfl (by omega)
    have h1 := hgreat.2 ⟨M₀, hM₀, rfl⟩
    have h2 := hgreat.2 ⟨-M₀, hnegM, rfl⟩
    dsimp only at h1 h2; rw [mul_neg, trace_neg, Complex.neg_re] at h2; linarith
  · let H : Matrix (Fin n) (Fin n) ℂ := ((R ^ 2 : ℝ) : ℂ) • 1 - Bᴴ * B
    have hH_herm : H.IsHermitian := by
      rw [IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, conjTranspose_mul,
        conjTranspose_conjTranspose, RCLike.star_def, Complex.conj_ofReal]
    have h1_lin (v : EuclideanSpace ℂ (Fin n)) :
        toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℂ) v = v := by
      ext i; simp
    have hB_quad (v : EuclideanSpace ℂ (Fin n)) :
        inner ℂ v (toEuclideanLin (Bᴴ * B) v) = ((‖toEuclideanLin B v‖ ^ 2 : ℝ) : ℂ) := by
      have h1 := inner_toEuclideanLin_toEuclideanLin B (1 : Matrix (Fin n) (Fin n) ℂ) v
      rw [Matrix.mul_one, h1_lin] at h1
      rw [← h1, inner_self_eq_norm_sq_to_K]; simp
    have hH_quad (v : EuclideanSpace ℂ (Fin n)) :
        inner ℂ v (toEuclideanLin H v) =
          ((R ^ 2 * ‖v‖ ^ 2 - ‖toEuclideanLin B v‖ ^ 2 : ℝ) : ℂ) := by
      simp only [H, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, h1_lin,
        inner_sub_right, inner_smul_right, hB_quad, inner_self_eq_norm_sq_to_K,
        Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow]
      rfl
    have hB_op (v : EuclideanSpace ℂ (Fin n)) : ‖toEuclideanLin B v‖ ≤ R * ‖v‖ := by
      have hR' : R = ‖toEuclideanCLM (𝕜 := ℂ) B‖ := (norm_toEuclideanLin_eq_kyFanNorm_one B).symm
      rw [hR', ← coe_toEuclideanCLM_eq_toEuclideanLin]
      exact (toEuclideanCLM (𝕜 := ℂ) B).le_opNorm v
    let W : Submodule ℂ (EuclideanSpace ℂ (Fin n)) := LinearMap.ker (toEuclideanLin H)
    have hmemW (x : EuclideanSpace ℂ (Fin n)) :
        x ∈ W ↔ ‖toEuclideanLin B x‖ = R * ‖x‖ := by
      have hH_psd : ∀ y : EuclideanSpace ℂ (Fin n), 0 ≤ (inner ℂ y (toEuclideanLin H y)).re := by
        intro y
        rw [hH_quad y, Complex.ofReal_re]
        have hBy := hB_op y
        nlinarith [norm_nonneg (toEuclideanLin B y), mul_nonneg hR_nonneg (norm_nonneg y)]
      constructor
      · intro hx
        have h0 : toEuclideanLin H x = 0 := hx
        have hq := hH_quad x
        rw [h0, inner_zero_right] at hq
        have hsq : R ^ 2 * ‖x‖ ^ 2 = ‖toEuclideanLin B x‖ ^ 2 := by
          have hre := congrArg Complex.re hq
          simp only [Complex.zero_re, Complex.ofReal_re] at hre; linarith
        nlinarith [norm_nonneg (toEuclideanLin B x), mul_nonneg hR_nonneg (norm_nonneg x),
          sq_nonneg (‖toEuclideanLin B x‖ - R * ‖x‖)]
      · intro hnorm
        change toEuclideanLin H x = 0
        have h0 : (inner ℂ x (toEuclideanLin H x)).re = 0 := by
          rw [hH_quad x, Complex.ofReal_re, hnorm]; ring
        refine ext_inner_left ℂ fun y ↦ ?_
        rw [inner_zero_right]
        by_contra hyne
        let c : ℂ := inner ℂ y (toEuclideanLin H x)
        have hc : 0 < ‖c‖ := norm_pos_iff.mpr hyne
        let z : EuclideanSpace ℂ (Fin n) := (-c) • y
        have hsym : inner ℂ x (toEuclideanLin H z) =
            starRingEnd ℂ (inner ℂ z (toEuclideanLin H x)) := by
          rw [← inner_conj_symm, ← LinearMap.adjoint_inner_right,
            ← toEuclideanLin_conjTranspose_eq_adjoint, hH_herm.eq]
        have hzx : inner ℂ z (toEuclideanLin H x) = -((‖c‖ ^ 2 : ℝ) : ℂ) := by
          dsimp only [z]
          rw [inner_smul_left, map_neg, neg_mul]
          change -(starRingEnd ℂ c * c) = -((‖c‖ ^ 2 : ℝ) : ℂ)
          rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
        have hpoly (t : ℝ) : 0 ≤ t ^ 2 * (inner ℂ z (toEuclideanLin H z)).re - 2 * t * ‖c‖ ^ 2 := by
          have hp := hH_psd (x + (t : ℂ) • z)
          have hexp : inner ℂ (x + (t : ℂ) • z) (toEuclideanLin H (x + (t : ℂ) • z)) =
              inner ℂ x (toEuclideanLin H x) +
                (t : ℂ) * (inner ℂ x (toEuclideanLin H z) + inner ℂ z (toEuclideanLin H x)) +
                ((t ^ 2 : ℝ) : ℂ) * inner ℂ z (toEuclideanLin H z) := by
            simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
              inner_smul_right, Complex.conj_ofReal]
            push_cast; ring
          rw [hexp, hsym, hzx] at hp
          simp only [Complex.add_re, h0, zero_add, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, Complex.neg_re, Complex.conj_re] at hp
          linarith
        let a : ℝ := (inner ℂ z (toEuclideanLin H z)).re
        have ha : 0 ≤ a := hH_psd z
        have hbad := hpoly (‖c‖ ^ 2 / (a + 1))
        have hden : 0 < a + 1 := by linarith
        have hlt : (‖c‖ ^ 2 / (a + 1)) ^ 2 * a - 2 * (‖c‖ ^ 2 / (a + 1)) * ‖c‖ ^ 2 < 0 := by
          have h1 : (‖c‖ ^ 2 / (a + 1)) ^ 2 * a - 2 * (‖c‖ ^ 2 / (a + 1)) * ‖c‖ ^ 2 =
              -(‖c‖ ^ 4 * (a + 2)) / (a + 1) ^ 2 := by field_simp [hden.ne']; ring
          rw [h1]; exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (by positivity)
        linarith
    have hW_ne : ∃ x₀ ∈ W, ‖x₀‖ = 1 := by
      have hkn : 1 ≤ Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) := by simp; omega
      obtain ⟨u, v, hu, hv, huv⟩ :=
        (toEuclideanLin B).exists_orthonormal_sum_inner_eq_kyFanSum hkn hkn
      have hv0 : ‖v 0‖ = 1 := hv.1 0
      have hu0 : ‖u 0‖ = 1 := hu.1 0
      have hle : ‖toEuclideanLin B (v 0)‖ ≤ R := by simpa [hv0] using hB_op (v 0)
      have hge : R ≤ ‖toEuclideanLin B (v 0)‖ := by
        have hnorm_cs := norm_inner_le_norm (𝕜 := ℂ) (u 0) (toEuclideanLin B (v 0))
        rw [Fin.sum_univ_one] at huv
        rw [hu0, one_mul, huv] at hnorm_cs
        have hkfn : R = ‖(((toEuclideanLin B).kyFanSum 1 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg ((toEuclideanLin B).kyFanSum_nonneg 1)]
          exact kyFanNorm_def B 1
        exact hkfn.le.trans hnorm_cs
      exact ⟨v 0, (hmemW (v 0)).mpr (by rw [hv0, mul_one]; exact le_antisymm hle hge), hv0⟩
    let d : ℕ := Module.finrank ℂ W
    have hd_pos : 0 < d := by
      obtain ⟨x₀, hx₀, hx₀_norm⟩ := hW_ne
      have hne : (⟨x₀, hx₀⟩ : W) ≠ 0 := fun h ↦ by
        have : x₀ = 0 := congrArg Subtype.val h; simp [this] at hx₀_norm
      exact Module.finrank_pos_iff.mpr ⟨⟨⟨x₀, hx₀⟩, 0, hne⟩⟩
    have : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
    let bW : OrthonormalBasis (Fin d) ℂ W := stdOrthonormalBasis ℂ W
    let V : Matrix (Fin n) (Fin d) ℂ := Matrix.of fun r j ↦ (bW j : EuclideanSpace ℂ (Fin n)).ofLp r
    let BW : Matrix (Fin d) (Fin d) ℂ := Vᴴ * B * V
    have hV_iso : Vᴴ * V = 1 := by
      ext i j
      simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Matrix.one_apply, V]
      simpa [PiLp.inner_apply, RCLike.inner_apply, mul_comm] using
        orthonormal_iff_ite.mp bW.orthonormal i j
    have h0_mem : (0 : ℂ) ∈ BW.numericalRange := by
      by_contra h0_not
      have hcomp := BW.isCompact_numericalRange
      have hconv := BW.convex_numericalRange
      have hne_nr : BW.numericalRange.Nonempty := BW.numericalRange_nonempty_iff.mpr inferInstance
      obtain ⟨w₀, hw₀_mem, hw₀_min⟩ := hcomp.exists_isMinOn hne_nr continuous_norm.continuousOn
      have hw₀_ne : w₀ ≠ 0 := fun h ↦ h0_not (h ▸ hw₀_mem)
      have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀_ne
      have hsep : ∀ z ∈ BW.numericalRange, ‖w₀‖ ^ 2 ≤ (starRingEnd ℂ w₀ * z).re := by
        intro z hz
        have hderiv (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
            ‖w₀‖ ^ 2 ≤ ‖w₀ + (t : ℂ) * (z - w₀)‖ ^ 2 := by
          have hmem : (1 - t) • w₀ + t • z ∈ BW.numericalRange :=
            hconv hw₀_mem hz (sub_nonneg.mpr ht1) ht0 (by ring)
          have heq : (1 - t) • w₀ + t • z = w₀ + (t : ℂ) * (z - w₀) := by
            simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring
          have hle : ‖w₀‖ ≤ ‖w₀ + (t : ℂ) * (z - w₀)‖ := by rw [← heq]; exact hw₀_min hmem
          nlinarith [norm_nonneg w₀]
        by_contra hlt
        push Not at hlt
        let δ : ℝ := ‖w₀‖ ^ 2 - (starRingEnd ℂ w₀ * z).re
        have hδ : 0 < δ := by linarith
        let C : ℝ := ‖z - w₀‖ ^ 2 + 1
        have hC : 0 < C := by positivity
        let t : ℝ := min 1 (δ / C)
        have ht0 : 0 ≤ t := le_min zero_le_one (div_nonneg hδ.le hC.le)
        have ht1 : t ≤ 1 := min_le_left _ _
        have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hδ hC)
        have ht_le : t ≤ δ / C := min_le_right _ _
        have hexp : ‖w₀ + (t : ℂ) * (z - w₀)‖ ^ 2 =
            ‖w₀‖ ^ 2 - 2 * t * δ + t ^ 2 * ‖z - w₀‖ ^ 2 := by
          have hns : ∀ u : ℂ, ‖u‖ ^ 2 = Complex.normSq u :=
            fun u ↦ (Complex.normSq_eq_norm_sq u).symm
          dsimp only [δ]
          rw [hns (w₀ + (t : ℂ) * (z - w₀)), hns w₀, hns (z - w₀),
            Complex.normSq_add, Complex.normSq_mul, Complex.normSq_ofReal]
          simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im,
            Complex.normSq_apply]
          ring
        have hbound := hderiv t ht0 ht1
        rw [hexp] at hbound
        have h1 : t * ‖z - w₀‖ ^ 2 < t * C := mul_lt_mul_of_pos_left (by dsimp [C]; linarith) ht_pos
        have h2 : t * C ≤ δ := (le_div_iff₀ hC).mp ht_le
        nlinarith
      let S : Set (EuclideanSpace ℂ (Fin n)) := Metric.sphere 0 1
      have hS_comp : IsCompact S := isCompact_sphere 0 1
      let g : EuclideanSpace ℂ (Fin n) → ℝ :=
        fun x ↦ (starRingEnd ℂ w₀ * inner ℂ x (toEuclideanLin B x)).re
      have hg_cont : Continuous g := by
        refine Complex.continuous_re.comp (continuous_const.mul ?_)
        exact continuous_id.inner (toEuclideanCLM (𝕜 := ℂ) B).continuous
      have hg_on_W : ∀ x ∈ S, x ∈ W → ‖w₀‖ ^ 2 ≤ g x := by
        intro x hxS hxW
        let y : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 fun j ↦ inner ℂ (bW j) ⟨x, hxW⟩
        have hy_norm : ‖y‖ = 1 := by
          have hparseval := bW.sum_sq_norm_inner_right ⟨x, hxW⟩
          rw [EuclideanSpace.norm_eq]
          have hnormx : ‖(⟨x, hxW⟩ : W)‖ = 1 := by simpa [S, Metric.mem_sphere] using hxS
          rw [hnormx, one_pow] at hparseval
          simpa [y] using congrArg Real.sqrt hparseval
        have hVy : toEuclideanLin V y = x := by
          have hrepr : ∑ j : Fin d, (inner ℂ (bW j) ⟨x, hxW⟩) • (bW j : EuclideanSpace ℂ (Fin n)) =
              x := by
            have h1 := congrArg Subtype.val (bW.sum_repr ⟨x, hxW⟩)
            rw [Submodule.coe_sum] at h1
            simpa only [bW.repr_apply_apply, Submodule.coe_smul] using h1
          ext r
          rw [← congr_fun (congrArg WithLp.ofLp hrepr) r]
          rw [toLpLin_apply, WithLp.ofLp_sum]
          simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
            smul_eq_mul, V, Matrix.of_apply, y]
          exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
        have hinner_eq : inner ℂ y (toEuclideanLin BW y) = inner ℂ x (toEuclideanLin B x) := by
          rw [← hVy]; exact (inner_toEuclideanLin_toEuclideanLin V B y).symm
        have hmem_nr : inner ℂ x (toEuclideanLin B x) ∈ BW.numericalRange := by
          rw [BW.numericalRange_eq_image_sphere]
          exact ⟨y, by simpa [Metric.mem_sphere] using hy_norm, hinner_eq⟩
        exact hsep _ hmem_nr
      let K : Set (EuclideanSpace ℂ (Fin n)) := S ∩ {x | g x ≤ ‖w₀‖ ^ 2 / 2}
      have hK_comp : IsCompact K := hS_comp.inter_right (isClosed_le hg_cont continuous_const)
      have hK_lt : ∃ M₀ < R, ∀ x ∈ K, ‖toEuclideanLin B x‖ ≤ M₀ := by
        rcases K.eq_empty_or_nonempty with hemp | hKne
        · exact ⟨0, hRpos, fun x hx ↦ absurd (hemp ▸ hx) (Set.notMem_empty x)⟩
        · obtain ⟨x₁, hx₁K, hx₁max⟩ := hK_comp.exists_isMaxOn hKne
            (continuous_norm.comp (toEuclideanCLM (𝕜 := ℂ) B).continuous).continuousOn
          have hx₁_norm : ‖x₁‖ = 1 := by simpa [S, Metric.mem_sphere] using hx₁K.1
          have hx₁_le : ‖toEuclideanLin B x₁‖ ≤ R := by simpa [hx₁_norm] using hB_op x₁
          have hx₁_ne : ‖toEuclideanLin B x₁‖ ≠ R := fun heq ↦ by
            have hx₁W : x₁ ∈ W := (hmemW x₁).mpr (by rw [hx₁_norm, mul_one]; exact heq)
            have hge := hg_on_W x₁ hx₁K.1 hx₁W
            have hle : g x₁ ≤ ‖w₀‖ ^ 2 / 2 := hx₁K.2
            nlinarith [sq_pos_of_pos hw₀_pos]
          exact ⟨‖toEuclideanLin B x₁‖, lt_of_le_of_ne hx₁_le hx₁_ne, fun x hx ↦ hx₁max hx⟩
      obtain ⟨M₀, hM₀_lt, hK_bound⟩ := hK_lt
      let t : ℝ := min ((R - M₀) / (2 * ‖w₀‖)) (1 / 2)
      have ht_pos : 0 < t := lt_min (div_pos (sub_pos.mpr hM₀_lt) (by positivity)) (by norm_num)
      have ht1 : t * ‖w₀‖ < R - M₀ := by
        have h1 : t ≤ (R - M₀) / (2 * ‖w₀‖) := min_le_left _ _
        have h2 : t * (2 * ‖w₀‖) ≤ R - M₀ := (le_div_iff₀ (by positivity)).mp h1
        have h3 : 0 < t * ‖w₀‖ := mul_pos ht_pos hw₀_pos
        linarith
      have ht2 : t < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      let α₁ : ℂ := α₀ + (t : ℂ) * w₀
      have hBshift : A - α₁ • 1 = B - ((t : ℂ) * w₀) • 1 := by simp [B, α₁, add_smul, sub_sub]
      have hstrict : ∀ x ∈ S, ‖toEuclideanLin (B - ((t : ℂ) * w₀) • 1) x‖ < R := by
        intro x hxS
        have hx1 : ‖x‖ = 1 := by simpa [S, Metric.mem_sphere] using hxS
        have hsub : toEuclideanLin (B - ((t : ℂ) * w₀) • 1) x =
            toEuclideanLin B x - ((t : ℂ) * w₀) • x := by
          simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, h1_lin]
        by_cases hxK : x ∈ K
        · calc ‖toEuclideanLin (B - ((t : ℂ) * w₀) • 1) x‖
              = ‖toEuclideanLin B x - ((t : ℂ) * w₀) • x‖ := by rw [hsub]
            _ ≤ ‖toEuclideanLin B x‖ + ‖((t : ℂ) * w₀) • x‖ := norm_sub_le _ _
            _ = ‖toEuclideanLin B x‖ + t * ‖w₀‖ := by
                rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le,
                  hx1, mul_one]
            _ ≤ M₀ + t * ‖w₀‖ := by linarith [hK_bound x hxK]
            _ < R := by linarith
        · have hg_gt : ‖w₀‖ ^ 2 / 2 < g x := by
            by_contra hle; push Not at hle; exact hxK ⟨hxS, hle⟩
          have hBx_le : ‖toEuclideanLin B x‖ ≤ R := by simpa [hx1] using hB_op x
          have hsq : ‖toEuclideanLin (B - ((t : ℂ) * w₀) • 1) x‖ ^ 2 < R ^ 2 := by
            have hexp : ‖toEuclideanLin (B - ((t : ℂ) * w₀) • 1) x‖ ^ 2 =
                ‖toEuclideanLin B x‖ ^ 2 - 2 * t * g x + t ^ 2 * ‖w₀‖ ^ 2 := by
              rw [hsub, @norm_sub_sq ℂ, norm_smul, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg ht_pos.le, hx1, mul_one, mul_pow]
              have hre :
                  RCLike.re (inner ℂ (toEuclideanLin B x) (((t : ℂ) * w₀) • x)) = t * g x := by
                rw [inner_smul_right]
                have hsym_in : inner ℂ (toEuclideanLin B x) x =
                    starRingEnd ℂ (inner ℂ x (toEuclideanLin B x)) := (inner_conj_symm _ _).symm
                rw [hsym_in, RCLike.re_to_complex,
                  ← Complex.conj_re ((t : ℂ) * w₀ * starRingEnd ℂ (inner ℂ x (toEuclideanLin B x))),
                  map_mul, map_mul, Complex.conj_ofReal, Complex.conj_conj, mul_assoc]
                simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
                  g]
              rw [hre]; ring
            rw [hexp]
            have h1 : ‖toEuclideanLin B x‖ ^ 2 ≤ R ^ 2 := by
              nlinarith [norm_nonneg (toEuclideanLin B x)]
            have h2 : t ^ 2 * ‖w₀‖ ^ 2 < 2 * t * g x := by
              nlinarith [sq_pos_of_pos hw₀_pos, mul_pos ht_pos (sq_pos_of_pos hw₀_pos)]
            linarith
          nlinarith [norm_nonneg (toEuclideanLin (B - ((t : ℂ) * w₀) • 1) x)]
      have hSne : S.Nonempty := ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp [S]⟩
      obtain ⟨xm, hxmS, hxm_max⟩ := hS_comp.exists_isMaxOn hSne
        (continuous_norm.comp (toEuclideanCLM (𝕜 := ℂ) (A - α₁ • 1)).continuous).continuousOn
      have hnorm_lt : kyFanNorm (A - α₁ • 1) 1 < R := by
        let M₁ : Matrix (Fin n) (Fin n) ℂ := A - α₁ • 1
        have hnormA : ‖toEuclideanCLM (𝕜 := ℂ) M₁‖ = kyFanNorm M₁ 1 :=
          norm_toEuclideanLin_eq_kyFanNorm_one M₁
        change kyFanNorm M₁ 1 < R
        rw [← hnormA]
        have hle : ‖toEuclideanCLM (𝕜 := ℂ) M₁‖ ≤ ‖toEuclideanLin M₁ xm‖ := by
          refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
          rcases eq_or_ne x 0 with rfl | hx0
          · simp
          · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
            let u : EuclideanSpace ℂ (Fin n) := (‖x‖⁻¹ : ℝ) • x
            have huS : u ∈ S := by
              simp [S, u, norm_smul, inv_mul_cancel₀ hxn.ne']
            have hbound : ‖toEuclideanLin M₁ u‖ ≤ ‖toEuclideanLin M₁ xm‖ :=
              hxm_max huS
            have hscale : ‖toEuclideanLin M₁ u‖ = ‖x‖⁻¹ * ‖toEuclideanLin M₁ x‖ := by
              simp [u, norm_smul]
            rw [hscale, inv_mul_le_iff₀ hxn] at hbound
            simpa [coe_toEuclideanCLM_eq_toEuclideanLin, mul_comm] using hbound
        exact hle.trans_lt (by dsimp only [M₁]; rw [hBshift]; exact hstrict xm hxmS)
      have hge : R ≤ kyFanNorm (A - α₁ • 1) 1 := by
        rw [← hR_eq]; exact hmin ⟨α₁, rfl⟩
      linarith
    rw [BW.numericalRange_eq_image_sphere] at h0_mem
    obtain ⟨y₀, hy₀_mem, hy₀_zero⟩ := h0_mem
    have hy₀_norm : ‖y₀‖ = 1 := by simpa [Metric.mem_sphere] using hy₀_mem
    let x : EuclideanSpace ℂ (Fin n) := toEuclideanLin V y₀
    have hx_memW : x ∈ W := by
      have hsum : x = ∑ j : Fin d, y₀.ofLp j • (bW j : EuclideanSpace ℂ (Fin n)) := by
        ext r
        change (toEuclideanLin V y₀).ofLp r = _
        rw [toLpLin_apply, WithLp.ofLp_sum]
        simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
          smul_eq_mul, V, Matrix.of_apply]
        exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      rw [hsum]; exact Submodule.sum_mem W fun j _ ↦ Submodule.smul_mem W _ (bW j).2
    have hx_norm : ‖x‖ = 1 := by
      have h1 := inner_toEuclideanLin_toEuclideanLin V (1 : Matrix (Fin n) (Fin n) ℂ) y₀
      have h1d : toEuclideanLin (1 : Matrix (Fin d) (Fin d) ℂ) y₀ = y₀ := by ext i; simp
      rw [Matrix.mul_one, hV_iso, h1_lin, h1d] at h1
      rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) x, show inner ℂ x x = inner ℂ y₀ y₀ from h1,
        ← norm_eq_sqrt_re_inner (𝕜 := ℂ) y₀]
      exact hy₀_norm
    have hBx_norm : ‖toEuclideanLin B x‖ = R := by
      rw [(hmemW x).mp hx_memW, hx_norm, mul_one]
    have hxBx : inner ℂ x (toEuclideanLin B x) = 0 := by
      simpa [x, BW, inner_toEuclideanLin_toEuclideanLin] using hy₀_zero
    let y : EuclideanSpace ℂ (Fin n) := ((R⁻¹ : ℝ) : ℂ) • toEuclideanLin B x
    have hy_norm : ‖y‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hRpos.le), hBx_norm,
        inv_mul_cancel₀ hRpos.ne']
    have hxy : inner ℂ x y = 0 := by rw [inner_smul_right, hxBx, mul_zero]
    have hAxy : inner ℂ y (toEuclideanLin A x) = (R : ℂ) := by
      have hBxy : inner ℂ y (toEuclideanLin B x) = (R : ℂ) := by
        rw [inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K, hBx_norm,
          RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
        congr 1; field_simp [hRpos.ne']
      have hAeq : toEuclideanLin A x = toEuclideanLin B x + α₀ • x := by
        simp only [B, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, h1_lin,
          sub_add_cancel]
      have hyx : inner ℂ y x = 0 := by
        rw [show inner ℂ y x = starRingEnd ℂ (inner ℂ x y) from (inner_conj_symm _ _).symm,
          hxy, map_zero]
      rw [hAeq, inner_add_right, inner_smul_right, hyx, mul_zero, add_zero, hBxy]
    let U : Matrix (Fin n) (Fin 1) ℂ := Matrix.of fun r _ ↦ y.ofLp r
    let Vm : Matrix (Fin n) (Fin 1) ℂ := Matrix.of fun r _ ↦ x.ofLp r
    have hUiso : IsMatrixIsometry U := by
      rw [isMatrixIsometry_iff]; ext i j; fin_cases i; fin_cases j
      simp only [U, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
        ↓reduceIte, RCLike.star_def]
      have h2 : inner ℂ y y = (1 : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K, hy_norm, RCLike.ofReal_one, one_pow]
      rw [PiLp.inner_apply] at h2
      simpa only [RCLike.inner_apply, mul_comm] using h2
    have hViso : IsMatrixIsometry Vm := by
      rw [isMatrixIsometry_iff]; ext i j; fin_cases i; fin_cases j
      simp only [Vm, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
        ↓reduceIte, RCLike.star_def]
      have h2 : inner ℂ x x = (1 : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K, hx_norm, RCLike.ofReal_one, one_pow]
      rw [PiLp.inner_apply] at h2
      simpa only [RCLike.inner_apply, mul_comm] using h2
    have hMmem : Vm * Uᴴ ∈ tracelessPartialIsometrySet n 1 := by
      refine (mem_tracelessPartialIsometrySet_iff).mpr
        ⟨(mem_partialIsometryOrderSet_iff).mpr ⟨U, Vm, hUiso, hViso, rfl⟩, ?_⟩
      have htr : (Vm * Uᴴ).trace = inner ℂ y x := by
        rw [trace_mul_comm]; simp [Matrix.trace, diag_apply, U, Vm, Matrix.mul_apply,
          conjTranspose_apply, PiLp.inner_apply, RCLike.inner_apply, mul_comm]
      rw [htr, ← inner_conj_symm, hxy, map_zero]
    have hAtr : (A * (Vm * Uᴴ)).trace.re = R := by
      have htr : (A * (Vm * Uᴴ)).trace = inner ℂ y (toEuclideanLin A x) := by
        rw [← Matrix.mul_assoc, trace_mul_comm]
        simp only [Matrix.trace, diag_apply, Fin.sum_univ_one, Matrix.mul_apply,
          conjTranspose_apply, U, Vm, Matrix.of_apply, toLpLin_apply, PiLp.inner_apply,
          RCLike.inner_apply, mulVec, dotProduct, RCLike.star_def]
        exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
      rw [htr, hAxy, Complex.ofReal_re]
    rw [hR_eq, ← hAtr]
    exact (isGreatest_re_trace_tracelessPartialIsometrySet A hn le_rfl (by omega)).2
      ⟨Vm * Uᴴ, hMmem, rfl⟩

/-- **Lemma 4.2 (Part 1, `properties.tex:78-80`)**: when $k \le n$, every element of
$\mathcal{P}_k(n)$ is an extreme point of `kyFanDualBall n k`. -/
theorem partialIsometryOrderSet_subset_extremePoints_kyFanDualBall {n k : ℕ} (hk : k ≤ n) :
    partialIsometryOrderSet n k ⊆ Set.extremePoints ℝ (kyFanDualBall n k) := by
  intro X hX
  rw [mem_extremePoints]
  refine ⟨partialIsometryOrderSet_subset_kyFanDualBall n k hX, ?_⟩
  intro Y hY Z hZ hopen
  obtain ⟨U, V, hU, hV, rfl⟩ := (mem_partialIsometryOrderSet_iff).mp hX
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hopen
  have htr_id : (U * Vᴴ * (V * Uᴴ)).trace = (k : ℂ) := by
    calc (U * Vᴴ * (V * Uᴴ)).trace
        = (U * (Vᴴ * V) * Uᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (U * Uᴴ).trace := by rw [(isMatrixIsometry_iff V).mp hV, Matrix.mul_one]
      _ = (Uᴴ * U).trace := trace_mul_comm U Uᴴ
      _ = (k : ℂ) := by rw [(isMatrixIsometry_iff U).mp hU, Matrix.trace_one, Fintype.card_fin]
  have hUV_kf : kyFanNorm (U * Vᴴ) k = (k : ℝ) := by
    have hmem : V * Uᴴ ∈ partialIsometryOrderSet n k :=
      (mem_partialIsometryOrderSet_iff).mpr ⟨U, V, hU, hV, rfl⟩
    have hge : (k : ℝ) ≤ kyFanNorm (U * Vᴴ) k := by
      have h2 := (isGreatest_re_trace_partialIsometryOrderSet (U * Vᴴ) hk).2 ⟨V * Uᴴ, hmem, rfl⟩
      dsimp only at h2; rwa [htr_id, Complex.natCast_re] at h2
    have hle : kyFanNorm (U * Vᴴ) k ≤ (k : ℝ) := by
      have hmem' := (mem_kyFanDualBall_iff).mp
        (partialIsometryOrderSet_subset_kyFanDualBall n k
          ((mem_partialIsometryOrderSet_iff).mpr ⟨V, U, hV, hU, rfl⟩))
      exact (monotone_kyFanNorm (U * Vᴴ) hk).trans hmem'.2
    exact le_antisymm hle hge
  have huniq (M : Matrix (Fin n) (Fin n) ℂ) (hM : M ∈ kyFanDualBall n k)
      (htrM : ((U * Vᴴ) * M).trace.re = (k : ℝ)) : M = V * Uᴴ := by
    have hFrob (W : Matrix (Fin n) (Fin n) ℂ) :
        (Wᴴ * W).trace.re = ∑ r : Fin n, ∑ s : Fin n, ‖W r s‖ ^ 2 := by
      simp only [Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      rw [RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    have hMFrob : (Mᴴ * M).trace.re ≤ (k : ℝ) := by
      obtain ⟨P, Q, hSVD⟩ := exists_unitary_mul_diagonal_mul_unitary M
      have hP : P.1ᴴ * P.1 = 1 := by
        simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self P
      have hQ : Q.1 * Q.1ᴴ = 1 := by
        simpa [star_eq_conjTranspose] using Unitary.coe_mul_star_self Q
      have htrsq : (Mᴴ * M).trace.re = ∑ i : Fin n, singularValuesVec M i ^ 2 := by
        have hm : Mᴴ * M = Q.1ᴴ *
            diagonal (fun i : Fin n ↦ ((singularValuesVec M i : ℂ) * (singularValuesVec M i : ℂ))) *
            Q.1 := by
          conv_lhs => rw [hSVD]
          simp only [conjTranspose_mul, Matrix.mul_assoc, diagonal_conjTranspose,
            singularValuesVec_apply]
          rw [← Matrix.mul_assoc P.1ᴴ P.1, hP, one_mul,
            ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal]
          simp [Complex.conj_ofReal]
        rw [hm, trace_mul_cycle, hQ, one_mul, trace_diagonal, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Complex.ofReal_mul, Complex.ofReal_re, sq]
      rw [htrsq]
      have hMb := (mem_kyFanDualBall_iff).mp hM
      have hle1 (i : Fin n) : singularValuesVec M i ≤ 1 := by
        rw [singularValuesVec_apply]
        have h0 := (toEuclideanLin M).singularValues_antitone (Nat.zero_le (i : ℕ))
        exact h0.trans (by simpa [kyFanNorm_def, LinearMap.kyFanSum_def] using hMb.1)
      calc ∑ i : Fin n, singularValuesVec M i ^ 2
          ≤ ∑ i : Fin n, singularValuesVec M i := Finset.sum_le_sum fun i _ ↦ by
            nlinarith [singularValuesVec_nonneg M i, hle1 i]
        _ = kyFanNorm M n := by
            rw [kyFanNorm_eq_prefixSum_singularValuesVec, TauCeti.prefixSum_of_le le_rfl]
        _ ≤ (k : ℝ) := hMb.2
    have hX2 : ((V * Uᴴ)ᴴ * (V * Uᴴ)).trace.re = (k : ℝ) := by
      have h1 : (V * Uᴴ)ᴴ * (V * Uᴴ) = U * Vᴴ * (V * Uᴴ) := by
        rw [conjTranspose_mul, conjTranspose_conjTranspose]
      rw [h1, htr_id, Complex.natCast_re]
    have hdiff : ((M - V * Uᴴ)ᴴ * (M - V * Uᴴ)).trace.re =
        (Mᴴ * M).trace.re + ((V * Uᴴ)ᴴ * (V * Uᴴ)).trace.re - 2 * ((U * Vᴴ) * M).trace.re := by
      have h1 : (M - V * Uᴴ)ᴴ * (M - V * Uᴴ) =
          Mᴴ * M - Mᴴ * (V * Uᴴ) - (U * Vᴴ) * M + (V * Uᴴ)ᴴ * (V * Uᴴ) := by
        rw [conjTranspose_sub, sub_mul, mul_sub, mul_sub, conjTranspose_mul,
          conjTranspose_conjTranspose]
        abel
      have h2 : (Mᴴ * (V * Uᴴ)).trace.re = ((U * Vᴴ) * M).trace.re := by
        have hc : (Mᴴ * (V * Uᴴ)).trace = starRingEnd ℂ (((U * Vᴴ) * M).trace) := by
          rw [← Complex.star_def, ← trace_conjTranspose, conjTranspose_mul, conjTranspose_mul,
            conjTranspose_conjTranspose, trace_mul_comm]
        rw [hc, Complex.conj_re]
      rw [h1, trace_add, trace_sub, trace_sub, Complex.add_re, Complex.sub_re, Complex.sub_re, h2]
      ring
    have hsum0 : ∑ r : Fin n, ∑ s : Fin n, ‖(M - V * Uᴴ) r s‖ ^ 2 ≤ 0 := by
      rw [← hFrob, hdiff, hX2, htrM]; linarith
    ext r s
    have hterm : ‖(M - V * Uᴴ) r s‖ ^ 2 ≤ 0 := by
      have hrow : ∑ s' : Fin n, ‖(M - V * Uᴴ) r s'‖ ^ 2 ≤ 0 :=
        (Finset.single_le_sum (f := fun r' ↦ ∑ s' : Fin n, ‖(M - V * Uᴴ) r' s'‖ ^ 2)
          (fun r' _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r)).trans hsum0
      exact (Finset.single_le_sum (f := fun s' ↦ ‖(M - V * Uᴴ) r s'‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ s)).trans hrow
    have h0 : ‖(M - V * Uᴴ) r s‖ = 0 := by nlinarith [norm_nonneg ((M - V * Uᴴ) r s)]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  have hYle : ((U * Vᴴ) * Y).trace.re ≤ (k : ℝ) :=
    (re_trace_mul_le_kyFanNorm_of_mem_kyFanDualBall (U * Vᴴ) hY).trans_eq hUV_kf
  have hZle : ((U * Vᴴ) * Z).trace.re ≤ (k : ℝ) :=
    (re_trace_mul_le_kyFanNorm_of_mem_kyFanDualBall (U * Vᴴ) hZ).trans_eq hUV_kf
  have hsum : a * ((U * Vᴴ) * Y).trace.re + b * ((U * Vᴴ) * Z).trace.re = (k : ℝ) := by
    have htr : ((U * Vᴴ) * (a • Y + b • Z)).trace.re = (k : ℝ) := by
      rw [hcomb, htr_id, Complex.natCast_re]
    simpa [mul_add, mul_smul_comm, trace_add, trace_smul, Complex.real_smul, Complex.add_re,
      Complex.mul_re] using htr
  have hYeq : ((U * Vᴴ) * Y).trace.re = (k : ℝ) := by nlinarith
  have hZeq : ((U * Vᴴ) * Z).trace.re = (k : ℝ) := by nlinarith
  exact ⟨huniq Y hY hYeq, huniq Z hZ hZeq⟩

/-- **Source note disproof (Lemma 4.2 Part 2, `properties.tex:79-80`)**: at $n = 3, k = 3$, the
diagonal matrix $X_0 = \mathrm{diag}(0, 1, -1)$ is an extreme point of `tracelessKyFanDualBall 3 3`
that does NOT belong to $\mathcal{P}_3^0(3)$ (having rank $2 < 3$), and yields a strict gap
`partialIsometryDiscrepancyNorm X_0 3 < discrepancyNorm X_0 3`. -/
theorem exists_extremePoint_tracelessKyFanDualBall_not_mem_partialIsometry :
    let X₀ : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![0, 1, -1]
    X₀ ∈ Set.extremePoints ℝ (tracelessKyFanDualBall 3 3) ∧
      X₀ ∉ tracelessPartialIsometrySet 3 3 ∧
      partialIsometryDiscrepancyNorm X₀ 3 < discrepancyNorm X₀ 3 := by
  intro X₀
  have hsv : singularValuesVec X₀ = ![1, 1, 0] := by
    let U : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]]
    let V : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![0, 1, 0], ![0, 0, -1], ![1, 0, 0]]
    have hU : U ∈ unitaryGroup (Fin 3) ℂ := by
      rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
      ext i j; fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_three]
    have hV : V ∈ unitaryGroup (Fin 3) ℂ := by
      rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
      ext i j; fin_cases i <;> fin_cases j <;> simp [V, Matrix.mul_apply, Fin.sum_univ_three]
    have hfac : X₀ = (⟨U, hU⟩ : unitaryGroup (Fin 3) ℂ) *
        diagonal (fun i : Fin 3 ↦ ((![1, 1, (0 : ℝ)] i : ℝ) : ℂ)) *
        (⟨V, hV⟩ : unitaryGroup (Fin 3) ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [X₀, U, V, Matrix.mul_apply, Fin.sum_univ_three, Matrix.vecMul, dotProduct]
    ext i
    rw [singularValuesVec_apply]
    exact singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary X₀ ![1, 1, 0]
      (fun j ↦ by fin_cases j <;> norm_num)
      (fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;> simp at hab ⊢)
      ⟨U, hU⟩ ⟨V, hV⟩ hfac i
  have hkf1 : kyFanNorm X₀ 1 = 1 := by
    rw [kyFanNorm_eq_prefixSum_singularValuesVec, hsv,
      TauCeti.prefixSum_succ (by omega), TauCeti.prefixSum_zero]; simp
  have hkf3 : kyFanNorm X₀ 3 = 2 := by
    rw [kyFanNorm_eq_prefixSum_singularValuesVec, hsv, TauCeti.prefixSum_of_le le_rfl,
      Fin.sum_univ_three]; norm_num
  have hX₀_mem : X₀ ∈ tracelessKyFanDualBall 3 3 :=
    (mem_tracelessKyFanDualBall_iff).mpr
      ⟨(mem_kyFanDualBall_iff).mpr ⟨hkf1.le, by norm_num [hkf3]⟩, by
        simp [X₀, Matrix.trace, Fin.sum_univ_three]⟩
  have hext : X₀ ∈ Set.extremePoints ℝ (tracelessKyFanDualBall 3 3) := by
    rw [mem_extremePoints]
    refine ⟨hX₀_mem, fun Y hY Z hZ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
    have hcol_le (M : Matrix (Fin 3) (Fin 3) ℂ) (hM : M ∈ tracelessKyFanDualBall 3 3) (j : Fin 3) :
        ∑ i : Fin 3, ‖M i j‖ ^ 2 ≤ 1 := by
      have hop : ‖toEuclideanCLM (𝕜 := ℂ) M‖ ≤ 1 := by
        rw [norm_toEuclideanLin_eq_kyFanNorm_one]
        exact ((mem_kyFanDualBall_iff).mp ((mem_tracelessKyFanDualBall_iff).mp hM).1).1
      have hvec := (toEuclideanCLM (𝕜 := ℂ) M).le_opNorm (EuclideanSpace.single j (1 : ℂ))
      have h1 : ‖toEuclideanCLM (𝕜 := ℂ) M (EuclideanSpace.single j (1 : ℂ))‖ ≤ 1 := by
        have hsn : ‖EuclideanSpace.single j (1 : ℂ)‖ = 1 := by simp
        rw [hsn, mul_one] at hvec; exact hvec.trans hop
      have hsq : ‖toEuclideanCLM (𝕜 := ℂ) M (EuclideanSpace.single j (1 : ℂ))‖ ^ 2 =
          ∑ i : Fin 3, ‖M i j‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [toLpLin_apply, Matrix.mulVec_single]
      rw [← hsq]
      nlinarith [norm_nonneg (toEuclideanCLM (𝕜 := ℂ) M (EuclideanSpace.single j (1 : ℂ)))]
    have hrow_le (M : Matrix (Fin 3) (Fin 3) ℂ) (hM : M ∈ tracelessKyFanDualBall 3 3) (i : Fin 3) :
        ∑ j : Fin 3, ‖M i j‖ ^ 2 ≤ 1 := by
      have hM' := (mem_tracelessKyFanDualBall_iff).mp hM
      have hMb := (mem_kyFanDualBall_iff).mp hM'.1
      have hMh : Mᴴ ∈ tracelessKyFanDualBall 3 3 :=
        (mem_tracelessKyFanDualBall_iff).mpr
          ⟨(mem_kyFanDualBall_iff).mpr ⟨by simpa using hMb.1, by simpa using hMb.2⟩,
            by simp [hM'.2]⟩
      simpa [conjTranspose_apply] using hcol_le Mᴴ hMh i
    have hdiag_eq (M : Matrix (Fin 3) (Fin 3) ℂ) (hM : M ∈ tracelessKyFanDualBall 3 3)
        (h11 : M 1 1 = 1) (h22 : M 2 2 = -1) : M = X₀ := by
      have h00 : M 0 0 = 0 := by
        have htr := ((mem_tracelessKyFanDualBall_iff).mp hM).2
        simp only [Matrix.trace, diag_apply, Fin.sum_univ_three, h11, h22] at htr
        linear_combination htr
      have hc1 : ∑ i : Fin 3, ‖M i 1‖ ^ 2 ≤ 1 := hcol_le M hM 1
      have hc2 : ∑ i : Fin 3, ‖M i 2‖ ^ 2 ≤ 1 := hcol_le M hM 2
      have hr1 : ∑ j : Fin 3, ‖M 1 j‖ ^ 2 ≤ 1 := hrow_le M hM 1
      have hr2 : ∑ j : Fin 3, ‖M 2 j‖ ^ 2 ≤ 1 := hrow_le M hM 2
      rw [Fin.sum_univ_three, h11, norm_one, one_pow] at hc1 hr1
      rw [Fin.sum_univ_three, h22, norm_neg, norm_one, one_pow] at hc2 hr2
      have hz01 : M 0 1 = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖M 0 1‖, sq_nonneg ‖M 2 1‖])
      have hz21 : M 2 1 = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖M 0 1‖, sq_nonneg ‖M 2 1‖])
      have hz02 : M 0 2 = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖M 0 2‖, sq_nonneg ‖M 1 2‖])
      have hz12 : M 1 2 = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖M 0 2‖, sq_nonneg ‖M 1 2‖])
      have hz10 : M 1 0 = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖M 1 0‖, sq_nonneg ‖M 1 2‖])
      have hz20 : M 2 0 = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖M 2 0‖, sq_nonneg ‖M 2 1‖])
      ext i j
      fin_cases i <;> fin_cases j <;> simp [X₀, h00, h11, h22, hz01, hz02, hz10, hz12, hz20, hz21]
    have hentry_norm (M : Matrix (Fin 3) (Fin 3) ℂ) (hM : M ∈ tracelessKyFanDualBall 3 3)
        (i j : Fin 3) : ‖M i j‖ ≤ 1 := by
      have hc := hcol_le M hM j
      have hle : ‖M i j‖ ^ 2 ≤ 1 :=
        (Finset.single_le_sum (f := fun r ↦ ‖M r j‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ i)).trans hc
      nlinarith [norm_nonneg (M i j)]
    have hcomb11 : (a : ℂ) * Y 1 1 + (b : ℂ) * Z 1 1 = 1 := by
      have h := congr_fun (congr_fun hcomb 1) 1
      simpa [X₀, Complex.real_smul] using h
    have hcomb22 : (a : ℂ) * Y 2 2 + (b : ℂ) * Z 2 2 = -1 := by
      have h := congr_fun (congr_fun hcomb 2) 2
      simpa [X₀, Complex.real_smul] using h
    have hextr_unit (u v : ℂ) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
        (heq : (a : ℂ) * u + (b : ℂ) * v = 1) : u = 1 ∧ v = 1 := by
      have hre : a * u.re + b * v.re = 1 := by
        simpa [Complex.add_re, Complex.mul_re] using congrArg Complex.re heq
      have hure : u.re ≤ 1 := (Complex.re_le_norm u).trans hu
      have hvre : v.re ≤ 1 := (Complex.re_le_norm v).trans hv
      have hu1 : u.re = 1 := by nlinarith
      have hv1 : v.re = 1 := by nlinarith
      have huim : u.im = 0 := by
        have hns : u.re ^ 2 + u.im ^ 2 ≤ 1 := by
          have := Complex.normSq_eq_norm_sq u; rw [Complex.normSq_apply] at this
          nlinarith [norm_nonneg u]
        nlinarith
      have hvim : v.im = 0 := by
        have hns : v.re ^ 2 + v.im ^ 2 ≤ 1 := by
          have := Complex.normSq_eq_norm_sq v; rw [Complex.normSq_apply] at this
          nlinarith [norm_nonneg v]
        nlinarith
      exact ⟨Complex.ext hu1 huim, Complex.ext hv1 hvim⟩
    have h11 := hextr_unit (Y 1 1) (Z 1 1) (hentry_norm Y hY 1 1) (hentry_norm Z hZ 1 1) hcomb11
    have h22 := hextr_unit (-Y 2 2) (-Z 2 2) (by simpa using hentry_norm Y hY 2 2)
      (by simpa using hentry_norm Z hZ 2 2) (by linear_combination -hcomb22)
    have hY22 : Y 2 2 = -1 := by linear_combination -h22.1
    have hZ22 : Z 2 2 = -1 := by linear_combination -h22.2
    exact ⟨hdiag_eq Y hY h11.1 hY22, hdiag_eq Z hZ h11.2 hZ22⟩
  have hnot_mem : X₀ ∉ tracelessPartialIsometrySet 3 3 := by
    intro hmem
    have hmem' := (mem_tracelessPartialIsometrySet_iff).mp hmem
    obtain ⟨U, V, hU, hV, hX⟩ := (mem_partialIsometryOrderSet_iff).mp hmem'.1
    have hXdet : X₀.det = 0 := by simp [X₀, Matrix.det_diagonal, Fin.prod_univ_three]
    have hUdet : U.det ≠ 0 := by
      have h1 : (Uᴴ * U).det = 1 := by rw [(isMatrixIsometry_iff U).mp hU, det_one]
      rw [det_mul] at h1; exact right_ne_zero_of_mul (h1.symm ▸ one_ne_zero)
    have hVdet : V.det ≠ 0 := by
      have h1 : (Vᴴ * V).det = 1 := by rw [(isMatrixIsometry_iff V).mp hV, det_one]
      rw [det_mul] at h1; exact right_ne_zero_of_mul (h1.symm ▸ one_ne_zero)
    have hdet_ne : (V * Uᴴ).det ≠ 0 := by
      rw [det_mul, det_conjTranspose]; exact mul_ne_zero hVdet (star_ne_zero.mpr hUdet)
    exact hdet_ne (hX ▸ hXdet)
  have hdisc : discrepancyNorm X₀ 3 = 2 := by
    refine le_antisymm ((discrepancyNorm_le_kyFanNorm X₀ 3).trans_eq hkf3) ?_
    have hval : (X₀ * X₀).trace.re = 2 := by
      simp [X₀, Matrix.trace, Fin.sum_univ_three]; norm_num
    rw [← hval]
    exact (isGreatest_re_trace_tracelessKyFanDualBall X₀ 3).2 ⟨X₀, hX₀_mem, rfl⟩
  have hpi_lt : partialIsometryDiscrepancyNorm X₀ 3 < 2 := by
    obtain ⟨M, hM, hval⟩ := (isGreatest_re_trace_tracelessPartialIsometrySet X₀ (by omega)
      (by omega) le_rfl).1
    rw [← hval]; dsimp only
    have hM' := (mem_tracelessPartialIsometrySet_iff).mp hM
    obtain ⟨U, V, hU, hV, hMeq⟩ := (mem_partialIsometryOrderSet_iff).mp hM'.1
    have htr := hM'.2
    have hMU : M ∈ unitaryGroup (Fin 3) ℂ := by
      have hUm : U ∈ unitaryGroup (Fin 3) ℂ :=
        mem_unitaryGroup_iff'.mpr
          (by simpa [star_eq_conjTranspose] using (isMatrixIsometry_iff U).mp hU)
      have hVm : V ∈ unitaryGroup (Fin 3) ℂ :=
        mem_unitaryGroup_iff'.mpr
          (by simpa [star_eq_conjTranspose] using (isMatrixIsometry_iff V).mp hV)
      rw [hMeq]
      exact Submonoid.mul_mem _ hVm (Unitary.star_mem hUm)
    have hM1 : Mᴴ * M = 1 := by simpa [star_eq_conjTranspose] using (mem_unitaryGroup_iff'.mp hMU)
    have hcol (j : Fin 3) : ∑ i : Fin 3, ‖M i j‖ ^ 2 = 1 := by
      have hjj := congr_fun (congr_fun hM1 j) j
      simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, ↓reduceIte] at hjj
      have hre := congrArg Complex.re hjj
      simp only [Complex.re_sum, Complex.one_re] at hre
      rw [← hre]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    have hle1 (i j : Fin 3) : ‖M i j‖ ≤ 1 := by
      have hsq : ‖M i j‖ ^ 2 ≤ 1 := by
        rw [← hcol j]
        exact Finset.single_le_sum (f := fun r ↦ ‖M r j‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ i)
      nlinarith [norm_nonneg (M i j)]
    have htrX : (X₀ * M).trace.re = (M 1 1).re - (M 2 2).re := by
      rw [Matrix.trace, Fin.sum_univ_three]
      simp [X₀, sub_eq_add_neg]
    rw [htrX]
    have h1 := (Complex.re_le_norm (M 1 1)).trans (hle1 1 1)
    have h2 : -(M 2 2).re ≤ 1 := by
      have h2' := (Complex.re_le_norm (-M 2 2)).trans (by simpa using hle1 2 2)
      simpa using h2'
    refine lt_of_le_of_ne (by linarith) fun heq ↦ ?_
    have h1re : (M 1 1).re = 1 := by linarith
    have h2re : (M 2 2).re = -1 := by linarith
    have h1eq : M 1 1 = 1 := by
      have hns : (M 1 1).re ^ 2 + (M 1 1).im ^ 2 ≤ 1 := by
        have := Complex.normSq_eq_norm_sq (M 1 1); rw [Complex.normSq_apply] at this
        nlinarith [hle1 1 1, norm_nonneg (M 1 1)]
      exact Complex.ext h1re (by simp only [Complex.one_im]; nlinarith)
    have h2eq : M 2 2 = -1 := by
      have hns : (M 2 2).re ^ 2 + (M 2 2).im ^ 2 ≤ 1 := by
        have := Complex.normSq_eq_norm_sq (M 2 2); rw [Complex.normSq_apply] at this
        nlinarith [hle1 2 2, norm_nonneg (M 2 2)]
      exact Complex.ext h2re (by simp only [Complex.neg_im, Complex.one_im, neg_zero]; nlinarith)
    have h0eq : M 0 0 = 0 := by
      simp only [Matrix.trace, diag_apply, Fin.sum_univ_three, h1eq, h2eq] at htr
      linear_combination htr
    have hM2 : M * Mᴴ = 1 := by simpa [star_eq_conjTranspose] using (mem_unitaryGroup_iff.mp hMU)
    have hrow (i : Fin 3) : ∑ j : Fin 3, ‖M i j‖ ^ 2 = 1 := by
      have hii := congr_fun (congr_fun hM2 i) i
      simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, ↓reduceIte] at hii
      have hre := congrArg Complex.re hii
      simp only [Complex.re_sum, Complex.one_re] at hre
      rw [← hre]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [RCLike.star_def, mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    have hr1 := hrow 1; have hr2 := hrow 2; have hc0 := hcol 0
    rw [Fin.sum_univ_three, h1eq, norm_one, one_pow] at hr1
    rw [Fin.sum_univ_three, h2eq, norm_neg, norm_one, one_pow] at hr2
    rw [Fin.sum_univ_three, h0eq, norm_zero, zero_pow two_ne_zero] at hc0
    have h10 : ‖M 1 0‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖M 1 0‖, sq_nonneg ‖M 1 2‖]
    have h20 : ‖M 2 0‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖M 2 0‖, sq_nonneg ‖M 2 1‖]
    linarith
  exact ⟨hext, hnot_mem, hdisc ▸ hpi_lt⟩

end Papers.arxiv_2111_11855
