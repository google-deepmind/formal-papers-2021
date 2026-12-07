module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: K. R. Parthasarathy,
"A pedagogical note on the computation of relative entropy of two n-mode gaussian states",
arXiv:2102.06708 (v2), https://arxiv.org/abs/2102.06708. Original paper copyright (c) 2021
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_06708.ProductRelativeEntropy

/-!
# Scalar and Finite-Dimensional Gaussian Entropy Formulas

This module establishes the scalar and finite-dimensional matrix entropy identities used in the
operator-level computation of Gaussian von Neumann entropy and quantum relative entropy for
Section 5 of K. R. Parthasarathy, *"A pedagogical note on the computation of relative entropy of
two $n$-mode gaussian states"*, `arXiv:2102.06708v2`.

## Main declarations

* `expectedPhotonNumber_eq_var_add_mean_sq`, `one_le_trace_of_isGaussianCovariance_one`,
  `trace_eq_one_iff_eq_half_one`, `expectedPhotonNumber_nonneg`, `expectedPhotonNumber_eq_zero_iff`,
  `gaussianCrossLogThermal_eq_sub_expectedPhotonNumber`, `hasSum_mul_log_thermalFockProb`,
  `neg_gaussianCrossLogThermal_pos`: single-mode Gaussian photon-number bounds, cross-log thermal
  evaluation, and strict positivity (Lemma 3, Eq. 5.8–5.10).
* `vonNeumannEntropy_unitary_conj`, `relativeEntropy_unitary_conj`: unitary invariance of
  finite-dimensional matrix von Neumann entropy and relative entropy (Observation 2; Lemma 4,
  Eq. 5.15).
* `trace_marginalCov_thermalDiag`, `extendedGaussianRelativeEntropy_eq_top_of_exists_top`,
  `extendedGaussianRelativeEntropy_coe`, `extendedGaussianRelativeEntropy_coe_right`,
  `gaussianRelativeEntropy_eq_neg_entropy_add`, `shannonBinRelEntropy_self`,
  `neg_binEntropy_div_sub_log_eq`, `singleModeRelEntropy_eq_classical_add_quantum`,
  `extendedSingleModeRelEntropy_eq_classical_add_quantum`,
  `gaussianRelativeEntropy_eq_classical_add_quantum`,
  `extendedSrcGaussianRelativeEntropy_eq_classical_add_quantum`: extended-real and finite-target
  relative entropy decompositions into classical Bernoulli and quantum marginal parts
  (Observations 2–4, Eq. 5.16–5.22, Remarks 1–3).

## Source correspondence

* Section 5, Lemma 3 (Eq. 5.8, Eq. 5.9–5.10):
  `expectedPhotonNumber_eq_var_add_mean_sq`, `one_le_trace_of_isGaussianCovariance_one`,
  `trace_eq_one_iff_eq_half_one`, `expectedPhotonNumber_nonneg`,
  `expectedPhotonNumber_eq_zero_iff`, `gaussianCrossLogThermal_eq_sub_expectedPhotonNumber`,
  `hasSum_mul_log_thermalFockProb`, `neg_gaussianCrossLogThermal_pos`.
* Section 5, Lemma 4 (Eq. 5.15), Observations 2–4, Eq. (5.16)–(5.22), & Remarks 1–3:
  `vonNeumannEntropy_unitary_conj`, `relativeEntropy_unitary_conj`,
  `trace_marginalCov_thermalDiag`, `extendedGaussianRelativeEntropy_eq_top_of_exists_top`,
  `extendedGaussianRelativeEntropy_coe`, `extendedGaussianRelativeEntropy_coe_right`,
  `gaussianRelativeEntropy_eq_neg_entropy_add`, `shannonBinRelEntropy_self`,
  `neg_binEntropy_div_sub_log_eq`, `singleModeRelEntropy_eq_classical_add_quantum`,
  `extendedSingleModeRelEntropy_eq_classical_add_quantum`,
  `gaussianRelativeEntropy_eq_classical_add_quantum`,
  `extendedSrcGaussianRelativeEntropy_eq_classical_add_quantum`.

## Formalization notes

None.
-/

public section

noncomputable section

open Matrix Complex
open scoped BigOperators ComplexOrder MatrixOrder

namespace Papers.arxiv_2102_06708

variable {n : ℕ}

/-! ### 1. Lemma 3: 1-mode Gaussian photon number and cross-log thermal identities -/

/-- **Equation (5.10)** in the proof of Lemma 3: expressing
$\langle a^\dagger a \rangle_{\rho(m, T)} = \frac{1}{2}\langle p^2 + q^2 - 1 \rangle_{\rho(m, T)}$
in terms of $\mathrm{Var}(p) = T_{11}$, $\mathrm{Var}(q) = T_{22}$,
$\langle p \rangle = \sqrt{2}\,\mathrm{Im}\,m$, and $\langle q \rangle = \sqrt{2}\,\mathrm{Re}\,m$
yields $\frac{1}{2}(\mathrm{Tr}\,T + 2|m|^2 - 1)$. -/
theorem expectedPhotonNumber_eq_var_add_mean_sq (m : ℂ)
    (T : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) :
    (1 / 2) *
        (T (Sum.inl 0) (Sum.inl 0) + T (Sum.inr 0) (Sum.inr 0) +
          (Real.sqrt 2 * m.im) ^ 2 + (Real.sqrt 2 * m.re) ^ 2 - 1) =
      expectedPhotonNumber m T := by
  have htr : T.trace = T (Sum.inl 0) (Sum.inl 0) + T (Sum.inr 0) (Sum.inr 0) := by
    simp [Matrix.trace, Fintype.sum_sum_type]
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [expectedPhotonNumber_def, htr, Complex.normSq_apply]
  calc
    (1 / 2) *
        (T (Sum.inl 0) (Sum.inl 0) + T (Sum.inr 0) (Sum.inr 0) +
          (Real.sqrt 2 * m.im) ^ 2 + (Real.sqrt 2 * m.re) ^ 2 - 1)
      = (1 / 2) *
          (T (Sum.inl 0) (Sum.inl 0) + T (Sum.inr 0) (Sum.inr 0) +
            (Real.sqrt 2) ^ 2 * (m.re * m.re + m.im * m.im) - 1) := by ring
    _ = (1 / 2) *
          (T (Sum.inl 0) (Sum.inl 0) + T (Sum.inr 0) (Sum.inr 0) +
            2 * (m.re * m.re + m.im * m.im) - 1) := by rw [hsq]

private theorem re_dotProduct_uncertaintyMatrix_one
    {T : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ} (hT : T.IsSymm)
    (w₁ w₂ : ℂ) :
    RCLike.re
        (dotProduct (star (Sum.elim (fun _ : Fin 1 ↦ w₁) (fun _ : Fin 1 ↦ w₂)))
          ((uncertaintyMatrix T).mulVec
            (Sum.elim (fun _ : Fin 1 ↦ w₁) (fun _ : Fin 1 ↦ w₂)))) =
      T (Sum.inl 0) (Sum.inl 0) * Complex.normSq w₁ +
        2 * T (Sum.inl 0) (Sum.inr 0) * (w₁.re * w₂.re + w₁.im * w₂.im) +
        T (Sum.inr 0) (Sum.inr 0) * Complex.normSq w₂ -
        (w₁.re * w₂.im - w₁.im * w₂.re) := by
  have hsym : T (Sum.inr 0) (Sum.inl 0) = T (Sum.inl 0) (Sum.inr 0) :=
    congrFun (congrFun hT (Sum.inl 0)) (Sum.inr 0)
  simp only [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one, Pi.star_apply,
    Sum.elim_inl, Sum.elim_inr, mulVec, uncertaintyMatrix_def, Matrix.symplecticJ_def,
    Complex.normSq_apply]
  simp [hsym]
  ring

/-- Every 1-mode quantum Gaussian covariance matrix $T$ satisfies $\mathrm{Tr}\,T \ge 1$. -/
theorem one_le_trace_of_isGaussianCovariance_one
    {T : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ} (hT : IsGaussianCovariance T) :
    1 ≤ T.trace := by
  have hsym : T.IsSymm := hT.posDef.isHermitian
  have hnonneg :=
    hT.uncertainty_posSemidef.re_dotProduct_nonneg
      (Sum.elim (fun _ : Fin 1 ↦ (1 : ℂ)) (fun _ : Fin 1 ↦ Complex.I))
  rw [re_dotProduct_uncertaintyMatrix_one hsym 1 Complex.I] at hnonneg
  have htr : T.trace = T (Sum.inl 0) (Sum.inl 0) + T (Sum.inr 0) (Sum.inr 0) := by
    simp [Matrix.trace, Fintype.sum_sum_type]
  simp only [Complex.normSq_one, Complex.normSq_I, Complex.one_re, Complex.one_im,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, sub_zero] at hnonneg
  linarith

/-- A 1-mode quantum Gaussian covariance matrix $T$ has $\mathrm{Tr}\,T = 1$ if and only if
$T = \frac{1}{2} I_2$ (the vacuum covariance matrix). -/
theorem trace_eq_one_iff_eq_half_one
    {T : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ} (hT : IsGaussianCovariance T) :
    T.trace = 1 ↔ T = (1 / 2 : ℝ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) := by
  have hsym : T.IsSymm := hT.posDef.isHermitian
  have htr : T.trace = T (Sum.inl 0) (Sum.inl 0) + T (Sum.inr 0) (Sum.inr 0) := by
    simp [Matrix.trace, Fintype.sum_sum_type]
  constructor
  · intro h1
    have hb_ineq (r : ℝ) :
        0 ≤ 2 * T (Sum.inl 0) (Sum.inr 0) * r + T (Sum.inr 0) (Sum.inr 0) * r ^ 2 := by
      have h0 :=
        hT.uncertainty_posSemidef.re_dotProduct_nonneg
          (Sum.elim (fun _ : Fin 1 ↦ (1 : ℂ)) (fun _ : Fin 1 ↦ (r : ℂ) + Complex.I))
      rw [re_dotProduct_uncertaintyMatrix_one hsym 1 ((r : ℂ) + Complex.I)] at h0
      simp only [Complex.normSq_apply, Complex.one_re, Complex.one_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at h0
      linarith
    have hb : T (Sum.inl 0) (Sum.inr 0) = 0 := by
      have hc_pos : 0 < T (Sum.inr 0) (Sum.inr 0) := hT.posDef.diag_pos
      have heval := hb_ineq (-T (Sum.inl 0) (Sum.inr 0) / T (Sum.inr 0) (Sum.inr 0))
      have hmul :
          0 ≤ (2 * T (Sum.inl 0) (Sum.inr 0) *
                (-T (Sum.inl 0) (Sum.inr 0) / T (Sum.inr 0) (Sum.inr 0)) +
              T (Sum.inr 0) (Sum.inr 0) *
                (-T (Sum.inl 0) (Sum.inr 0) / T (Sum.inr 0) (Sum.inr 0)) ^ 2) *
            T (Sum.inr 0) (Sum.inr 0) :=
        mul_nonneg heval hc_pos.le
      have hsimp :
          (2 * T (Sum.inl 0) (Sum.inr 0) *
                (-T (Sum.inl 0) (Sum.inr 0) / T (Sum.inr 0) (Sum.inr 0)) +
              T (Sum.inr 0) (Sum.inr 0) *
                (-T (Sum.inl 0) (Sum.inr 0) / T (Sum.inr 0) (Sum.inr 0)) ^ 2) *
            T (Sum.inr 0) (Sum.inr 0) =
            -(T (Sum.inl 0) (Sum.inr 0) ^ 2) := by
        field_simp [hc_pos.ne']
        ring
      rw [hsimp] at hmul
      have hsq_nonpos : T (Sum.inl 0) (Sum.inr 0) ^ 2 ≤ 0 := by linarith
      exact sq_eq_zero_iff.mp (le_antisymm hsq_nonpos (sq_nonneg _))
    have hac_ineq (r : ℝ) :
        0 ≤ 2 * (T (Sum.inl 0) (Sum.inl 0) - T (Sum.inr 0) (Sum.inr 0)) * r + 2 * r ^ 2 := by
      have h0 :=
        hT.uncertainty_posSemidef.re_dotProduct_nonneg
          (Sum.elim (fun _ : Fin 1 ↦ ((1 + r : ℝ) : ℂ))
            (fun _ : Fin 1 ↦ Complex.I * ((1 - r : ℝ) : ℂ)))
      rw [re_dotProduct_uncertaintyMatrix_one hsym
        ((1 + r : ℝ) : ℂ) (Complex.I * ((1 - r : ℝ) : ℂ))] at h0
      simp only [Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
        Complex.mul_im, Complex.I_re, Complex.I_im, hb] at h0
      nlinarith
    have hac : T (Sum.inl 0) (Sum.inl 0) = T (Sum.inr 0) (Sum.inr 0) := by
      have heval := hac_ineq (-(T (Sum.inl 0) (Sum.inl 0) - T (Sum.inr 0) (Sum.inr 0)) / 2)
      have hsq :
          (T (Sum.inl 0) (Sum.inl 0) - T (Sum.inr 0) (Sum.inr 0)) ^ 2 ≤ 0 := by
        linarith
      linarith [sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))]
    have ha : T (Sum.inl 0) (Sum.inl 0) = 1 / 2 := by linarith
    have hc : T (Sum.inr 0) (Sum.inr 0) = 1 / 2 := by linarith
    have hb' : T (Sum.inr 0) (Sum.inl 0) = 0 :=
      (congrFun (congrFun hsym (Sum.inl 0)) (Sum.inr 0)).trans hb
    ext (i | i) (j | j)
    · rw [Fin.eq_zero i, Fin.eq_zero j, ha]; simp
    · rw [Fin.eq_zero i, Fin.eq_zero j, hb]; simp
    · rw [Fin.eq_zero i, Fin.eq_zero j, hb']; simp
    · rw [Fin.eq_zero i, Fin.eq_zero j, hc]; simp
  · intro hhalf
    rw [htr, hhalf]
    simp
    norm_num

/-- The expected photon number $\langle a^\dagger a \rangle_{\rho(m, T)}$ of any 1-mode Gaussian
state is nonnegative. -/
theorem expectedPhotonNumber_nonneg (m : ℂ)
    {T : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ} (hT : IsGaussianCovariance T) :
    0 ≤ expectedPhotonNumber m T := by
  rw [expectedPhotonNumber_def]
  have h1 : 1 ≤ T.trace := one_le_trace_of_isGaussianCovariance_one hT
  have h2 : 0 ≤ Complex.normSq m := Complex.normSq_nonneg m
  linarith

/-- The expected photon number $\langle a^\dagger a \rangle_{\rho(m, T)}$ of a 1-mode Gaussian
state vanishes if and only if $m = 0$ and $T = \frac{1}{2} I_2$ (the vacuum state). -/
theorem expectedPhotonNumber_eq_zero_iff (m : ℂ)
    {T : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ} (hT : IsGaussianCovariance T) :
    expectedPhotonNumber m T = 0 ↔
      m = 0 ∧ T = (1 / 2 : ℝ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) := by
  rw [expectedPhotonNumber_def, ← trace_eq_one_iff_eq_half_one hT]
  have h1 : 1 ≤ T.trace := one_le_trace_of_isGaussianCovariance_one hT
  have h2 : 0 ≤ Complex.normSq m := Complex.normSq_nonneg m
  constructor
  · intro h0
    have hm0 : Complex.normSq m = 0 := by linarith
    refine ⟨Complex.normSq_eq_zero.mp hm0, by linarith⟩
  · rintro ⟨rfl, htr⟩
    simp [htr]

theorem gaussianCrossLogThermal_eq_sub_expectedPhotonNumber (m : ℂ)
    (T : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) (t : ℝ) :
    gaussianCrossLogThermal m T t =
      Real.log (1 - Real.exp (-t)) - t * expectedPhotonNumber m T := by
  rw [gaussianCrossLogThermal_def, expectedPhotonNumber_def]
  ring

/-- **Lemma 3 (Eq. 5.8)**: for any 1-mode state $\rho(m, T)$ with
Fock-basis photon-number distribution $q : \mathbb{N} \to \mathbb{R}$ satisfying
$\sum_{k=0}^\infty q(k) = 1$ and $\sum_{k=0}^\infty k\,q(k) =
\langle a^\dagger a \rangle_{\rho(m, T)} = \frac{1}{2}(\mathrm{Tr}\,T + 2|m|^2 - 1)$, and any
thermal state $\rho(t) = (1 - e^{-t}) e^{-t a^\dagger a}$ ($0 < t < \infty$),
$\mathrm{Tr}(\rho(m, T)\log\rho(t)) = \sum_{k=0}^\infty q(k)\log p_t(k) =
\log(1 - e^{-t}) - \frac{t}{2}(\mathrm{Tr}\,T + 2|m|^2 - 1)$. -/
theorem hasSum_mul_log_thermalFockProb (m : ℂ)
    (T : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) {t : ℝ} (ht : 0 < t)
    {q : ℕ → ℝ} (hq_sum : HasSum q 1)
    (hq_mean : HasSum (fun k : ℕ ↦ (k : ℝ) * q k) (expectedPhotonNumber m T)) :
    HasSum (fun k : ℕ ↦ q k * Real.log (thermalFockProb t k))
      (gaussianCrossLogThermal m T t) := by
  have h1 : 0 < 1 - Real.exp (-t) := one_sub_exp_neg_pos ht
  have hlog (k : ℕ) :
      q k * Real.log (thermalFockProb t k) =
        Real.log (1 - Real.exp (-t)) * q k - t * ((k : ℝ) * q k) := by
    have h2 : 0 < (Real.exp (-t)) ^ k := pow_pos (Real.exp_pos (-t)) k
    rw [thermalFockProb_def, Real.log_mul h1.ne' h2.ne', Real.log_pow, Real.log_exp]
    ring
  have hcomb := (hq_sum.mul_left (Real.log (1 - Real.exp (-t)))).sub (hq_mean.mul_left t)
  rw [mul_one, ← gaussianCrossLogThermal_eq_sub_expectedPhotonNumber] at hcomb
  exact hcomb.congr_fun fun k ↦ hlog k

/-- **Observation 3 positivity** (Section 5, line 422): for every 1-mode Gaussian state
$\rho(m, T)$ and every thermal state $\rho(t)$ ($0 < t < \infty$),
$-\mathrm{Tr}(\rho(m, T)\log\rho(t)) > 0$. -/
theorem neg_gaussianCrossLogThermal_pos (m : ℂ)
    {T : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ} (hT : IsGaussianCovariance T)
    {t : ℝ} (ht : 0 < t) :
    0 < -gaussianCrossLogThermal m T t := by
  rw [gaussianCrossLogThermal_eq_sub_expectedPhotonNumber, neg_sub]
  have hlog : Real.log (1 - Real.exp (-t)) < 0 :=
    Real.log_neg (one_sub_exp_neg_pos ht) (by linarith [Real.exp_pos (-t)])
  have hphot : 0 ≤ t * expectedPhotonNumber m T :=
    mul_nonneg ht.le (expectedPhotonNumber_nonneg m hT)
  linarith

/-! ### 2. Unitary invariance of finite-dimensional matrix entropies (Lemma 4, Eq. 5.15) -/

section UnitaryInvariance

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Observation 2 (line 408)**: von Neumann entropy is invariant under unitary conjugation
$\rho \mapsto U^\dagger \rho U$. -/
theorem vonNeumannEntropy_unitary_conj (ρ : Matrix ι ι ℂ) (U : Matrix.unitaryGroup ι ℂ) :
    Matrix.vonNeumannEntropy (U.1ᴴ * ρ * U.1) = Matrix.vonNeumannEntropy ρ := by
  have hU : (U.1ᴴ)ᴴ * U.1ᴴ = 1 := by
    simpa [star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp U.2)
  simpa using Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self hU ρ

/-- **Lemma 4 unitary invariance (Eq. 5.15, line 378)**: quantum relative entropy is invariant
under simultaneous unitary conjugation $(\rho, \sigma) \mapsto (U^\dagger \rho U,
U^\dagger \sigma U)$. -/
theorem relativeEntropy_unitary_conj (ρ σ : Matrix ι ι ℂ) (U : Matrix.unitaryGroup ι ℂ) :
    Matrix.relativeEntropy (U.1ᴴ * ρ * U.1) (U.1ᴴ * σ * U.1) =
      Matrix.relativeEntropy ρ σ := by
  have hU_right : U.1 * U.1ᴴ = 1 := by
    simpa [star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp U.2)
  have hW : (U.1ᴴ)ᴴ * U.1ᴴ = 1 := by simpa using hU_right
  have hker_iff (A : Matrix ι ι ℂ) (v : ι → ℂ) :
      v ∈ LinearMap.ker (U.1ᴴ * A * U.1).mulVecLin ↔
        U.1.mulVec v ∈ LinearMap.ker A.mulVecLin := by
    simp only [LinearMap.mem_ker, mulVecLin_apply]
    constructor
    · intro h
      have h1 := congrArg U.1.mulVec h
      rw [mulVec_mulVec, mulVec_zero, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU_right,
        Matrix.one_mul, ← mulVec_mulVec] at h1
      exact h1
    · intro h
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, h, mulVec_zero]
  have hker_le_iff :
      LinearMap.ker (U.1ᴴ * σ * U.1).mulVecLin ≤ LinearMap.ker (U.1ᴴ * ρ * U.1).mulVecLin ↔
        LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
    constructor
    · intro h w hw
      have hw' : U.1ᴴ.mulVec w ∈ LinearMap.ker (U.1ᴴ * σ * U.1).mulVecLin := by
        rw [hker_iff, mulVec_mulVec, hU_right, one_mulVec]
        exact hw
      have hρw := (hker_iff ρ (U.1ᴴ.mulVec w)).mp (h hw')
      rwa [mulVec_mulVec, hU_right, one_mulVec] at hρw
    · intro h v hv
      rw [hker_iff] at hv ⊢
      exact h hv
  by_cases hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  · have hker' :
        LinearMap.ker (U.1ᴴ * σ * U.1).mulVecLin ≤
          LinearMap.ker (U.1ᴴ * ρ * U.1).mulVecLin :=
      hker_le_iff.mpr hker
    have hcfc_ρ :
        cfc Real.log (U.1ᴴ * ρ * U.1) = U.1ᴴ * cfc Real.log ρ * U.1 := by
      simpa using Matrix.cfc_conj_of_conjTranspose_mul_self hW Real.log_zero ρ
    have hcfc_σ :
        cfc Real.log (U.1ᴴ * σ * U.1) = U.1ᴴ * cfc Real.log σ * U.1 := by
      simpa using Matrix.cfc_conj_of_conjTranspose_mul_self hW Real.log_zero σ
    rw [Matrix.relativeEntropy_of_ker_le hker', Matrix.relativeEntropy_of_ker_le hker,
      hcfc_ρ, hcfc_σ]
    have hsub :
        U.1ᴴ * cfc Real.log ρ * U.1 - U.1ᴴ * cfc Real.log σ * U.1 =
          U.1ᴴ * (cfc Real.log ρ - cfc Real.log σ) * U.1 := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
    have hmul :
        (U.1ᴴ * ρ * U.1) * (U.1ᴴ * (cfc Real.log ρ - cfc Real.log σ) * U.1) =
          U.1ᴴ * (ρ * (cfc Real.log ρ - cfc Real.log σ)) * U.1 := by
      calc
        (U.1ᴴ * ρ * U.1) * (U.1ᴴ * (cfc Real.log ρ - cfc Real.log σ) * U.1)
          = U.1ᴴ * ρ * (U.1 * U.1ᴴ) * (cfc Real.log ρ - cfc Real.log σ) * U.1 := by
            simp [Matrix.mul_assoc]
        _ = U.1ᴴ * (ρ * (cfc Real.log ρ - cfc Real.log σ)) * U.1 := by
            rw [hU_right, Matrix.mul_one]
            simp [Matrix.mul_assoc]
    have htr :
        (U.1ᴴ * (ρ * (cfc Real.log ρ - cfc Real.log σ)) * U.1).trace =
          (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace := by
      rw [Matrix.trace_mul_cycle, hU_right, Matrix.one_mul]
    rw [hsub, hmul, htr]
  · have hker' :
        ¬LinearMap.ker (U.1ᴴ * σ * U.1).mulVecLin ≤
          LinearMap.ker (U.1ᴴ * ρ * U.1).mulVecLin :=
      fun h ↦ hker (hker_le_iff.mp h)
    rw [Matrix.relativeEntropy_of_not_ker_le hker', Matrix.relativeEntropy_of_not_ker_le hker]

end UnitaryInvariance

/-! ### 3. Scalar Gaussian relative entropy decompositions (Eq. 5.16–5.22, Remarks 1–3) -/

/-- **Remark 2 (lines 485–487)**: $\coth\left(\frac{s_k}{2}\right) = 2\,\mathrm{cothHalf}(s_k)$ is
equal to the trace of the $2 \times 2$ covariance matrix of the single-mode thermal Gaussian state
$\rho(s_k)$. -/
theorem trace_marginalCov_thermalDiag (s : Fin n → ℝ) (k : Fin n) :
    (marginalCov (thermalDiag s) k).trace = 2 * cothHalf (s k) := by
  rw [trace_marginalCov]
  simp [two_mul]

/-- **Observation 3 (Eq. 5.16, first branch)**: if some mode of $\sigma$ is in the vacuum state
($t_k = \infty$) while the corresponding marginal $\rho((m_\rho)_k, T_k)$ of $\rho'$ is not the
vacuum state, then $S(\rho \parallel \sigma) = \infty$ (`⊤ : EReal`). -/
theorem extendedGaussianRelativeEntropy_eq_top_of_exists_top
    {s t : Fin n → EReal} {m_ρ : Fin n → ℂ}
    {C' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (h : ∃ k : Fin n, t k = ⊤ ∧
      (m_ρ k ≠ 0 ∨
        marginalCov C' k ≠
          (1 / 2 : ℝ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ))) :
    extendedGaussianRelativeEntropy s t m_ρ C' = ⊤ := by
  rw [extendedGaussianRelativeEntropy_def]
  exact ite_eq_left_iff.mpr fun hn ↦ (hn h).elim

/-- When all thermal parameters $s_k, t_k$ are finite, `extendedGaussianRelativeEntropy` (Eq. 5.16)
coincides with `gaussianRelativeEntropy` (Eq. 5.17). -/
theorem extendedGaussianRelativeEntropy_coe (s t : Fin n → ℝ) (m_ρ : Fin n → ℂ)
    (C' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    extendedGaussianRelativeEntropy (fun k ↦ (s k : EReal)) (fun k ↦ (t k : EReal)) m_ρ C' =
      (gaussianRelativeEntropy s t m_ρ C' : EReal) := by
  have hno_top :
      ¬∃ k : Fin n, (t k : EReal) = ⊤ ∧
        (m_ρ k ≠ 0 ∨
          marginalCov C' k ≠
            (1 / 2 : ℝ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)) := by
    rintro ⟨k, htk, _⟩
    exact EReal.coe_ne_top (t k) htk
  rw [extendedGaussianRelativeEntropy_def,
    ite_eq_right_iff.mpr fun htop ↦ (hno_top htop).elim,
    EReal.coe_eq_coe_iff, extendedGaussianVonNeumannEntropy_coe,
    gaussianVonNeumannEntropy_def, gaussianRelativeEntropy_def]
  rw [Finset.filter_true_of_mem (fun _ _ ↦ EReal.coe_lt_top _)]
  simp only [EReal.toReal_coe]
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- When all target thermal parameters $t_k$ are finite ($0 < t_k < \infty$),
`extendedGaussianRelativeEntropy` (Eq. 5.16) coincides with `extendedSrcGaussianRelativeEntropy`
(Eq. 5.17 for $0 < s_k \le \infty$, $0 < t_k < \infty$). -/
theorem extendedGaussianRelativeEntropy_coe_right (s : Fin n → EReal) (t : Fin n → ℝ)
    (m_ρ : Fin n → ℂ) (C' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    extendedGaussianRelativeEntropy s (fun k ↦ (t k : EReal)) m_ρ C' =
      (extendedSrcGaussianRelativeEntropy s t m_ρ C' : EReal) := by
  have hno_top :
      ¬∃ k : Fin n, (t k : EReal) = ⊤ ∧
        (m_ρ k ≠ 0 ∨
          marginalCov C' k ≠
            (1 / 2 : ℝ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)) := by
    rintro ⟨k, htk, _⟩
    exact EReal.coe_ne_top (t k) htk
  have hent :
      extendedGaussianVonNeumannEntropy s =
        ∑ k : Fin n, Real.binEntropy (extendedExpNeg (s k)) / (1 - extendedExpNeg (s k)) := by
    rw [extendedGaussianVonNeumannEntropy_def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : s k < ⊤
    · simp [hk.ne, extendedExpNeg_def]
    · have htop : s k = ⊤ := top_le_iff.mp (not_lt.mp hk)
      simp [htop]
  rw [extendedGaussianRelativeEntropy_def,
    ite_eq_right_iff.mpr fun htop ↦ (hno_top htop).elim,
    EReal.coe_eq_coe_iff, hent, extendedSrcGaussianRelativeEntropy_def,
    Finset.filter_true_of_mem (fun _ _ ↦ EReal.coe_lt_top _)]
  simp only [EReal.toReal_coe]
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- **First line of Equation (5.17)**:
$S(\rho \parallel \sigma) = -S(\rho) + \sum_{k=1}^n \left\{-\log(1 - e^{-t_k}) +
\frac{t_k}{2}\left[\mathrm{Tr}\,T_k + 2|(m_\rho)_k|^2 - 1\right]\right\}$. -/
theorem gaussianRelativeEntropy_eq_neg_entropy_add (s t : Fin n → ℝ) (m_ρ : Fin n → ℂ)
    (C' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    gaussianRelativeEntropy s t m_ρ C' =
      -gaussianVonNeumannEntropy s +
        ∑ k : Fin n,
          (-Real.log (1 - Real.exp (-t k)) +
            (t k / 2) * ((marginalCov C' k).trace + 2 * Complex.normSq (m_ρ k) - 1)) := by
  rw [gaussianRelativeEntropy_def, gaussianVonNeumannEntropy_def, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

@[simp]
theorem shannonBinRelEntropy_self (p : ℝ) : shannonBinRelEntropy p p = 0 := by
  simp only [shannonBinRelEntropy_def]
  ring

/-- **Equation (5.19)**: for $s > 0$ and $t \in \mathbb{R}$,
$-\frac{H(e^{-s})}{1 - e^{-s}} - \log(1 - e^{-t}) =
\frac{H(e^{-s} : e^{-t})}{1 - e^{-s}} - \frac{t e^{-s}}{1 - e^{-s}}$. -/
theorem neg_binEntropy_div_sub_log_eq {s : ℝ} (hs : 0 < s) (t : ℝ) :
    -Real.binEntropy (Real.exp (-s)) / (1 - Real.exp (-s)) -
        Real.log (1 - Real.exp (-t)) =
      shannonBinRelEntropy (Real.exp (-s)) (Real.exp (-t)) / (1 - Real.exp (-s)) -
        t * Real.exp (-s) / (1 - Real.exp (-s)) := by
  have hne : 1 - Real.exp (-s) ≠ 0 := (one_sub_exp_neg_pos hs).ne'
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog,
    shannonBinRelEntropy_def, Real.log_exp, Real.log_exp]
  field_simp [hne]
  ring

/-- **Equation (5.21)**: single-mode identity rewriting Eq. (5.18)
into its classical Bernoulli relative entropy term and quantum marginal term:
$\frac{-H(e^{-s})}{1 - e^{-s}} - \log(1 - e^{-t}) +
\frac{t}{2}(\mathrm{Tr}\,T + 2|m_\rho|^2 - 1) =
\frac{H(e^{-s} : e^{-t})}{1 - e^{-s}} +
\frac{t}{2}\left[\mathrm{Tr}\,T - \coth\left(\frac{s}{2}\right) + 2|m_\rho|^2\right]$. -/
theorem singleModeRelEntropy_eq_classical_add_quantum {s : ℝ} (hs : 0 < s) (t : ℝ)
    (m_ρ : ℂ) (T : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) :
    -Real.binEntropy (Real.exp (-s)) / (1 - Real.exp (-s)) -
        Real.log (1 - Real.exp (-t)) +
        (t / 2) * (T.trace + 2 * Complex.normSq m_ρ - 1) =
      shannonBinRelEntropy (Real.exp (-s)) (Real.exp (-t)) / (1 - Real.exp (-s)) +
        (t / 2) * (T.trace - 2 * cothHalf s + 2 * Complex.normSq m_ρ) := by
  rw [neg_binEntropy_div_sub_log_eq hs t, cothHalf_eq_one_add_two_div hs.ne']
  have hne : 1 - Real.exp (-s) ≠ 0 := (one_sub_exp_neg_pos hs).ne'
  field_simp [hne]
  ring

/-- Extended-source single-mode **Equation (5.21)** covering $0 < s \le \infty$
(including $s = \infty$ where $e^{-s} = 0$, $H(0 : e^{-t}) = -\log(1 - e^{-t})$, and
$\coth(s/2) = 1$). -/
theorem extendedSingleModeRelEntropy_eq_classical_add_quantum {s : EReal} (hs : (0 : EReal) < s)
    (t : ℝ) (m_ρ : ℂ) (T : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) :
    -Real.binEntropy (extendedExpNeg s) / (1 - extendedExpNeg s) -
        Real.log (1 - Real.exp (-t)) +
        (t / 2) * (T.trace + 2 * Complex.normSq m_ρ - 1) =
      shannonBinRelEntropy (extendedExpNeg s) (Real.exp (-t)) / (1 - extendedExpNeg s) +
        (t / 2) * (T.trace - 2 * extendedCothHalf s + 2 * Complex.normSq m_ρ) := by
  by_cases htop : s = ⊤
  · subst htop
    simp only [shannonBinRelEntropy_def, extendedExpNeg_top, extendedCothHalf_top,
      Real.binEntropy_zero, neg_zero, sub_zero, zero_mul, sub_self, Real.log_one,
      mul_zero, add_zero, zero_sub, div_one]
    ring
  · have hcoe : ((s.toReal : ℝ) : EReal) = s := EReal.coe_toReal htop hs.ne_bot
    have hs_pos : 0 < s.toReal := EReal.toReal_pos hs htop
    rw [← hcoe, extendedExpNeg_coe, extendedCothHalf_coe]
    exact singleModeRelEntropy_eq_classical_add_quantum hs_pos t m_ρ T

/-- **Main Relative Entropy Decomposition (Equation 5.22 and Remark 1)** for
finite temperatures ($0 < s_k, t_k < \infty$): $S(\rho \parallel \sigma)$ decomposes into its
classical Bernoulli relative entropy part and its quantum marginal covariance/displacement part. -/
theorem gaussianRelativeEntropy_eq_classical_add_quantum {s : Fin n → ℝ}
    (hs : ∀ k : Fin n, 0 < s k) (t : Fin n → ℝ) (m_ρ : Fin n → ℂ)
    (C' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    gaussianRelativeEntropy s t m_ρ C' =
      gaussianRelEntropyClassicalPart s t + gaussianRelEntropyQuantumPart s t m_ρ C' := by
  rw [gaussianRelativeEntropy_def, gaussianRelEntropyClassicalPart_def,
    gaussianRelEntropyQuantumPart_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact singleModeRelEntropy_eq_classical_add_quantum (hs k) (t k) (m_ρ k) (marginalCov C' k)

/-- **Main Relative Entropy Decomposition (Equation 5.22 and Remark 1)** for
extended source parameters ($0 < s_k \le \infty$) and finite target parameters ($0 < t_k < \infty$):
$S(\rho \parallel \sigma)$ decomposes into its classical Bernoulli relative entropy part and its
quantum marginal covariance/displacement part, covering the boundary case $s_k = \infty$. -/
theorem extendedSrcGaussianRelativeEntropy_eq_classical_add_quantum {s : Fin n → EReal}
    (hs : ∀ k : Fin n, (0 : EReal) < s k) (t : Fin n → ℝ) (m_ρ : Fin n → ℂ)
    (C' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    extendedSrcGaussianRelativeEntropy s t m_ρ C' =
      extendedSrcGaussianRelEntropyClassicalPart s t +
        extendedSrcGaussianRelEntropyQuantumPart s t m_ρ C' := by
  rw [extendedSrcGaussianRelativeEntropy_def, extendedSrcGaussianRelEntropyClassicalPart_def,
    extendedSrcGaussianRelEntropyQuantumPart_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact extendedSingleModeRelEntropy_eq_classical_add_quantum (hs k) (t k) (m_ρ k)
    (marginalCov C' k)

end Papers.arxiv_2102_06708
