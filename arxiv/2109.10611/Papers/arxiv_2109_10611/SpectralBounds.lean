module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohamad T. Shahab and Daniel E. Miller, "Model Reference Adaptive Control with Linear-like
Closed-loop Behavior", arXiv:2109.10611 (v2), https://arxiv.org/abs/2109.10611. Original paper
copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2109_10611.GoodModel
import Papers.arxiv_2109_10611.Perturbation
import Papers.arxiv_2109_10611.Setup

/-!
# Spectrum of the Augmented Good Model Matrix and Uniform Schur Power Decay

This module characterizes the complex spectrum of the error filter matrix $A_l$, lifted error
filter matrix $\widetilde{A}_l$, regressor good model matrix $A_g(\theta)$, and augmented good
model matrix $\widetilde{A}_g(\theta)$, defines the spectral threshold $\underline{\lambda} \in
[0, 1)$, and establishes the uniform exponential power bound
$\|\widetilde{A}_g(\theta)^k\| \le \gamma \sigma^k$ across $\theta \in \mathcal{S}_{ab}$ from
Section III.C of Shahab and Miller (`arXiv:2109.10611v2`).

## Main declarations

- `Papers.arxiv_2109_10611.continuousOn_augGoodModelMat`: continuity of $\theta \mapsto
  \widetilde{A}_g(\theta)$ on $\{\theta \mid b_0 \ne 0\}$.
- `Papers.arxiv_2109_10611.spectrum_errorFilterMat_subset`,
  `Papers.arxiv_2109_10611.spectrum_liftedErrorFilterMat_subset`,
  `Papers.arxiv_2109_10611.spectrum_goodModelMat_subset`,
  `Papers.arxiv_2109_10611.spectrum_augGoodModelMat_subset`: spectral inclusion showing every
  eigenvalue of $\widetilde{A}_g(\theta)$ lies in $\{0\} \cup \mathrm{roots}(z^m\mathbf{B}(z^{-1}))
  \cup \mathrm{roots}(z^{n'}\mathbf{L}(z^{-1}))$.
- `Papers.arxiv_2109_10611.spectralRadiusBound`,
  `Papers.arxiv_2109_10611.spectralRadiusBound_mem_Ico`,
  `Papers.arxiv_2109_10611.exists_augGoodModelMat_pow_bound`: spectral threshold
  $\underline{\lambda} \in [0, 1)$ and uniform power decay Eq. (33).

## Source correspondence

- Subsection III.C (Eq. (33), lines 1325–1346):
  `Papers.arxiv_2109_10611.continuousOn_augGoodModelMat`,
  `Papers.arxiv_2109_10611.spectrum_augGoodModelMat_subset`,
  `Papers.arxiv_2109_10611.spectralRadiusBound`,
  `Papers.arxiv_2109_10611.spectralRadiusBound_mem_Ico`,
  `Papers.arxiv_2109_10611.exists_augGoodModelMat_pow_bound`.

## Formalization notes

- In Section III.C (`MRAC_cdc_vARXIV_upload.tex:1345`), the display formula for
  $\underline{\lambda}$ writes `and` between the root conditions of $\mathbf{B}$ and $\mathbf{L}$,
  whereas lines 1329–1331 explicitly state that the eigenvalues of $\widetilde{A}_g$ are $0$, the
  roots of $\mathbf{L}(z^{-1})$, and the roots of $\mathbf{B}(z^{-1})$. Accordingly,
  `spectralRadiusBound` uses disjunction (`∨`) so that it bounds the full spectrum of
  $\widetilde{A}_g(\theta)$ across $\theta \in \mathcal{S}_{ab}$.
-/

public section

open Filter Polynomial Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator RealInnerProductSpace Topology

namespace Papers.arxiv_2109_10611

private theorem plantPolyB_def {n m : ℕ} (θ : PlantParams n m) :
    plantPolyB θ =
      ∑ i ∈ Finset.range (m + 1), Polynomial.C (θ.bCoeff i) * Polynomial.X ^ (m - i) := by
  rfl

private theorem refPolyL_def {n' d : ℕ} (ref : RefModelParams n' d) :
    refPolyL ref =
      ∑ i ∈ Finset.range (n' + 1), Polynomial.C (ref.lCoeff i) * Polynomial.X ^ (n' - i) := by
  rfl

private lemma lt_augDim_iff {n m d n' k : ℕ} (hk : k < augDim n m d n') :
    k < n + m + d + n' * (d + 1) :=
  augDim_def n m d n' ▸ hk

private lemma sum_fin_augDim_eq_range_add {n m d n' : ℕ} (f : Fin (augDim n m d n') → ℂ) :
    ∑ i : Fin (augDim n m d n'), f i =
      (∑ j ∈ Finset.range (n + m + d), if hk : j < augDim n m d n' then f ⟨j, hk⟩ else 0) +
        ∑ s ∈ Finset.range (n' * (d + 1)),
          if hk : n + m + d + s < augDim n m d n' then f ⟨n + m + d + s, hk⟩ else 0 := by
  have h1 : ∑ i : Fin (augDim n m d n'), f i =
      ∑ k ∈ Finset.range (augDim n m d n'), if hk : k < augDim n m d n' then f ⟨k, hk⟩ else 0 := by
    simpa only [Fin.is_lt, ↓reduceDIte, Fin.eta] using
      Fin.sum_univ_eq_sum_range (fun k ↦ if hk : k < augDim n m d n' then f ⟨k, hk⟩ else 0)
        (augDim n m d n')
  rw [h1, show Finset.range (augDim n m d n') = Finset.range ((n + m + d) + n' * (d + 1)) by
    rw [augDim_def], Finset.sum_range_add]

private lemma continuousOn_finset_sum' {X : Type*} [TopologicalSpace X]
    {E : Type*} [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    {ι : Type*} (s : Finset ι) {t : Set X} {f : ι → X → E}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuousOn_const : ContinuousOn (fun _ : X ↦ (0 : E)) t)
  | @insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_finset_prod' {X : Type*} [TopologicalSpace X]
    {R : Type*} [CommMonoid R] [TopologicalSpace R] [ContinuousMul R]
    {ι : Type*} (s : Finset ι) {t : Set X} {f : ι → X → R}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∏ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuousOn_const : ContinuousOn (fun _ : X ↦ (1 : R)) t)
  | @insert a s ha ih =>
    have hprod : (fun x ↦ ∏ i ∈ insert a s, f i x) = fun x ↦ f a x * ∏ i ∈ s, f i x := by
      ext x; exact Finset.prod_insert ha
    rw [hprod]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Part 4: Continuity, Spectrum, and Uniform Power Decay -/

/-- Continuity of $\theta \mapsto \widetilde{A}_g(\theta)$ on $\{\theta \mid \theta.b_0 \ne 0\}$. -/
theorem continuousOn_augGoodModelMat {n m d n' : ℕ} (ref : RefModelParams n' d) :
    ContinuousOn (fun θ : PlantParams n m ↦ augGoodModelMat θ ref) {θ | θ.b0 ≠ 0} := by
  change ContinuousOn (fun θ : PlantParams n m ↦ fun i j ↦ augGoodModelMat θ ref i j)
    {θ | θ.b0 ≠ 0}
  rw [continuousOn_pi]
  intro i
  rw [continuousOn_pi]
  intro j
  simp only [augGoodModelMat_apply]
  split_ifs with hi hj
  · simp only [goodModelMat_apply]
    split_ifs <;> first
      | exact continuousOn_const
      | exact (PlantParams.continuous_aCoeff _).continuousOn.div
          PlantParams.continuous_b0.continuousOn fun _ hθ ↦ hθ
      | exact ((PlantParams.continuous_bCoeff _).continuousOn.div
          PlantParams.continuous_b0.continuousOn fun _ hθ ↦ hθ).neg
  · simp only [goodCouplingMat_apply]
    split_ifs <;> first
      | exact continuousOn_const
      | exact (PlantParams.continuous_aCoeff _).continuousOn.div
          PlantParams.continuous_b0.continuousOn fun _ hθ ↦ hθ
  · exact continuousOn_const
  · exact continuousOn_const

private lemma mem_spectrum_iff_exists_mulVec {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (μ : ℂ) :
    μ ∈ spectrum ℂ (M.map Complex.ofRealHom) ↔
      ∃ v : Fin N → ℂ, v ≠ 0 ∧ (M.map Complex.ofRealHom) *ᵥ v = μ • v := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Classical.not_not,
    ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨v, hv_ne, hv_eq⟩
    refine ⟨v, hv_ne, ?_⟩
    ext i
    have hi := congr_fun hv_eq i
    simp only [Matrix.sub_mulVec, Pi.sub_apply, Pi.zero_apply, Matrix.algebraMap_eq_diagonal,
      Matrix.mulVec_diagonal] at hi
    exact (sub_eq_zero.mp hi).symm
  · rintro ⟨v, hv_ne, hv_eq⟩
    refine ⟨v, hv_ne, ?_⟩
    ext i
    have hi := congr_fun hv_eq i
    simp only [Matrix.sub_mulVec, Pi.sub_apply, Pi.zero_apply, Matrix.algebraMap_eq_diagonal,
      Matrix.mulVec_diagonal]
    exact sub_eq_zero.mpr hi.symm

private lemma det_sub_smul_eq_zero_iff_mem_spectrum {N : ℕ}
    (M : Matrix (Fin N) (Fin N) ℝ) (μ : ℂ) :
    Matrix.det (M.map Complex.ofRealHom - μ • 1) = 0 ↔
      μ ∈ spectrum ℂ (M.map Complex.ofRealHom) := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Classical.not_not]
  have hneg : M.map Complex.ofRealHom - μ • (1 : Matrix (Fin N) (Fin N) ℂ) =
      -(algebraMap ℂ (Matrix (Fin N) (Fin N) ℂ) μ - M.map Complex.ofRealHom) := by
    ext i j
    simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal, Matrix.one_apply]
  rw [hneg, Matrix.det_neg]
  simp

/-- Every complex eigenvalue of $A_l$ is a root of the reciprocal reference denominator
polynomial $z^{n'} \mathbf{L}(z^{-1})$. -/
theorem spectrum_errorFilterMat_subset {n' d : ℕ} (hn' : 1 ≤ n') (ref : RefModelParams n' d)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ ((errorFilterMat ref).map Complex.ofRealHom)) :
    Polynomial.aeval μ (refPolyL ref) = 0 := by
  obtain ⟨v, hv_ne, hv_eq⟩ := (mem_spectrum_iff_exists_mulVec (errorFilterMat ref) μ).mp hμ
  have hrow0 : -(∑ j : Fin n', (ref.l j : ℂ) * v j) = μ * v ⟨0, by omega⟩ := by
    have h0 := congr_fun hv_eq ⟨0, by omega⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, errorFilterMat_apply,
      ↓reduceIte, Complex.ofRealHom_eq_coe, Complex.ofReal_neg, neg_mul, Finset.sum_neg_distrib,
      Pi.smul_apply, smul_eq_mul] at h0
    exact h0
  have hshift : ∀ k : ℕ, (hk : k + 1 < n') → v ⟨k, by omega⟩ = μ * v ⟨k + 1, hk⟩ := by
    intro k hk
    have hk_eq := congr_fun hv_eq ⟨k + 1, hk⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, errorFilterMat_apply,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Complex.ofRealHom_eq_coe,
      Pi.smul_apply, smul_eq_mul] at hk_eq
    have huniq : ∑ j : Fin n', (↑(if j.1 + 1 = k + 1 then (1 : ℝ) else 0) : ℂ) * v j =
        v ⟨k, by omega⟩ := by
      rw [Finset.sum_eq_single ⟨k, by omega⟩]
      · simp
      · intro j _ hjne
        have hj_ne_k : j.1 ≠ k := fun h ↦ hjne (Fin.ext h)
        simp [hj_ne_k]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rw [huniq] at hk_eq
    exact hk_eq
  have hpow : ∀ r : ℕ, (hr : r < n') →
      v ⟨n' - 1 - r, by omega⟩ = μ ^ r * v ⟨n' - 1, by omega⟩ := by
    intro r
    induction r with
    | zero =>
      intro _
      simp
    | succ r ih =>
      intro hr
      have h1 := hshift (n' - 1 - (r + 1)) (by omega)
      have hv_eq' : v ⟨n' - 1 - (r + 1) + 1, by omega⟩ = v ⟨n' - 1 - r, by omega⟩ :=
        congr_arg v (Fin.ext (by dsimp; omega))
      rw [hv_eq', ih (by omega)] at h1
      rw [h1, pow_succ', mul_assoc]
  have hlast_ne : v ⟨n' - 1, by omega⟩ ≠ 0 := by
    intro hzero
    apply hv_ne
    ext idx
    have hp := hpow (n' - 1 - idx.1) (by omega)
    have hidx : n' - 1 - (n' - 1 - idx.1) = idx.1 := by omega
    simp only [hidx, hzero, mul_zero] at hp
    exact hp
  have heval_sum : Polynomial.aeval μ (refPolyL ref) =
      μ ^ n' + ∑ j : Fin n', (ref.l j : ℂ) * μ ^ (n' - 1 - j.1) := by
    simp only [refPolyL_def, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow]
    rw [Finset.sum_range_succ']
    have h0 : (algebraMap ℝ ℂ) (ref.lCoeff 0) * μ ^ (n' - 0) = μ ^ n' := by simp
    have htail : ∑ k ∈ Finset.range n',
        (algebraMap ℝ ℂ) (ref.lCoeff (k + 1)) * μ ^ (n' - (k + 1)) =
        ∑ j : Fin n', (ref.l j : ℂ) * μ ^ (n' - 1 - j.1) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsub : n' - (j.1 + 1) = n' - 1 - j.1 := by omega
      simp [j.2, hsub]
    rw [h0, htail, add_comm]
  have h0_pow := hpow (n' - 1) (by omega)
  have h0_idx : n' - 1 - (n' - 1) = 0 := by omega
  simp only [h0_idx] at h0_pow
  have hsum_pow : ∑ j : Fin n', (ref.l j : ℂ) * v j =
      (∑ j : Fin n', (ref.l j : ℂ) * μ ^ (n' - 1 - j.1)) * v ⟨n' - 1, by omega⟩ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_pow := hpow (n' - 1 - j.1) (by omega)
    have hj_idx : n' - 1 - (n' - 1 - j.1) = j.1 := by omega
    simp only [hj_idx] at hj_pow
    rw [hj_pow]
    ring
  rw [hsum_pow, h0_pow] at hrow0
  have hprod : Polynomial.aeval μ (refPolyL ref) * v ⟨n' - 1, by omega⟩ = 0 := by
    rw [heval_sum, add_mul]
    have hpow_n' : μ * μ ^ (n' - 1) = μ ^ n' := by
      rw [← pow_succ', show n' - 1 + 1 = n' by omega]
    linear_combination -hrow0 - hpow_n' * v ⟨n' - 1, by omega⟩
  exact (mul_eq_zero.mp hprod).resolve_right hlast_ne

/-- Every complex eigenvalue of $\widetilde{A}_l$ is either $0$ or a root of
$z^{n'} \mathbf{L}(z^{-1})$. -/
theorem spectrum_liftedErrorFilterMat_subset {n' d : ℕ} (hn' : 1 ≤ n') (ref : RefModelParams n' d)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ ((liftedErrorFilterMat ref).map Complex.ofRealHom)) :
    μ = 0 ∨ Polynomial.aeval μ (refPolyL ref) = 0 := by
  by_cases hμ0 : μ = 0
  · exact Or.inl hμ0
  · right
    obtain ⟨v, hv_ne, hv_eq⟩ :=
      (mem_spectrum_iff_exists_mulVec (liftedErrorFilterMat ref) μ).mp hμ
    have hcomm : n' * (d + 1) = (d + 1) * n' := Nat.mul_comm n' (d + 1)
    have hblock_step : ∀ q : ℕ, (hq : (q + 1) * n' < n' * (d + 1)) → ∀ r : Fin n',
        v ⟨q * n' + r.1, by
          have : q * n' + n' = (q + 1) * n' := by ring
          omega⟩ =
          μ * v ⟨(q + 1) * n' + r.1, by
            have hq1 : q + 1 < d + 1 :=
              Nat.lt_of_mul_lt_mul_right (by linarith [hcomm] : (q + 1) * n' < (d + 1) * n')
            nlinarith [r.2, hcomm]⟩ := by
      intro q hq r
      have hq1 : q + 1 < d + 1 :=
        Nat.lt_of_mul_lt_mul_right (by linarith [hcomm] : (q + 1) * n' < (d + 1) * n')
      have hi_ge : ¬((q + 1) * n' + r.1 < n') := by nlinarith
      have hk_eq := congr_fun hv_eq ⟨(q + 1) * n' + r.1, by nlinarith [r.2, hcomm]⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, liftedErrorFilterMat_apply,
        hi_ge, ↓reduceDIte, Complex.ofRealHom_eq_coe, Pi.smul_apply, smul_eq_mul] at hk_eq
      have hq_lt : q * n' + r.1 < n' * (d + 1) := by
        have : q * n' + n' = (q + 1) * n' := by ring
        omega
      have huniq : ∑ j : Fin (n' * (d + 1)),
          (↑(if j.1 + n' = (q + 1) * n' + r.1 then (1 : ℝ) else 0) : ℂ) * v j =
          v ⟨q * n' + r.1, hq_lt⟩ := by
        rw [Finset.sum_eq_single ⟨q * n' + r.1, hq_lt⟩]
        · have hj1 : q * n' + r.1 + n' = (q + 1) * n' + r.1 := by ring
          simp [hj1]
        · intro j _ hjne
          have hj1 : j.1 + n' ≠ (q + 1) * n' + r.1 := by
            intro h
            apply hjne
            ext
            dsimp
            linarith
          simp [hj1]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      rw [huniq] at hk_eq
      exact hk_eq
    have hblock_pow : ∀ s : ℕ, (hs : s ≤ d) → ∀ r : Fin n',
        v ⟨(d - s) * n' + r.1, by nlinarith [r.2, hcomm, Nat.sub_le d s]⟩ =
          μ ^ s * v ⟨d * n' + r.1, by nlinarith [r.2, hcomm]⟩ := by
      intro s
      induction s with
      | zero =>
        intro _ r
        simp
      | succ s ih =>
        intro hs r
        have hstep := hblock_step (d - (s + 1)) (by
          have hle : d - (s + 1) + 1 ≤ d := by omega
          nlinarith [hcomm]) r
        have hv_eq' :
            v ⟨(d - (s + 1) + 1) * n' + r.1, by
              have hle : d - (s + 1) + 1 ≤ d := by omega
              nlinarith [r.2, hcomm]⟩ =
              v ⟨(d - s) * n' + r.1, by nlinarith [r.2, hcomm, Nat.sub_le d s]⟩ :=
          congr_arg v (Fin.ext (by dsimp; rw [show d - (s + 1) + 1 = d - s by omega]))
        rw [hv_eq', ih (by omega) r] at hstep
        rw [hstep, pow_succ', mul_assoc]
    let w0 : Fin n' → ℂ := fun r ↦ v ⟨r.1, by
      have : n' ≤ n' * (d + 1) := Nat.le_mul_of_pos_right n' (by omega)
      omega⟩
    have hw0_ne : w0 ≠ 0 := by
      intro hw0
      apply hv_ne
      ext idx
      have hq_le : idx.1 / n' ≤ d := by
        rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
        have hsm : (d + 1) * n' = d * n' + n' := Nat.succ_mul d n'
        have hcomm2 : n' * d = d * n' := Nat.mul_comm n' d
        have hidx2 : idx.1 < d * n' + n' := by linarith [idx.2, hcomm, hsm]
        omega
      have hdm : (idx.1 / n') * n' + idx.1 % n' = idx.1 := by
        linarith [Nat.div_add_mod idx.1 n', Nat.mul_comm n' (idx.1 / n')]
      have hlast0 : v ⟨d * n' + idx.1 % n', by
        nlinarith [Nat.mod_lt idx.1 (by omega : 0 < n'), hcomm]⟩ = 0 := by
        have h0 := hblock_pow d (le_refl d) ⟨idx.1 % n', Nat.mod_lt idx.1 (by omega)⟩
        have hw := congr_fun hw0 ⟨idx.1 % n', Nat.mod_lt idx.1 (by omega)⟩
        simp only [w0, Nat.sub_self, zero_mul, zero_add, Pi.zero_apply] at h0 hw
        rw [hw] at h0
        exact (mul_eq_zero.mp h0.symm).resolve_left (pow_ne_zero d hμ0)
      have hidx_eq := hblock_pow (d - idx.1 / n') (Nat.sub_le d _)
        ⟨idx.1 % n', Nat.mod_lt idx.1 (by omega)⟩
      have hv_eq' : v ⟨(d - (d - idx.1 / n')) * n' + idx.1 % n', by
        nlinarith [Nat.mod_lt idx.1 (by omega : 0 < n'), hcomm, Nat.sub_le d (d - idx.1 / n')]⟩ =
          v idx :=
        congr_arg v (Fin.ext (by
          dsimp
          rw [Nat.sub_sub_self hq_le]
          exact hdm))
      rw [hv_eq', hlast0, mul_zero] at hidx_eq
      exact hidx_eq
    have hw0_eig : ((errorFilterMat ref).map Complex.ofRealHom) *ᵥ w0 = μ • w0 := by
      ext r
      have hr_eq := congr_fun hv_eq ⟨r.1, by
        have : n' ≤ n' * (d + 1) := Nat.le_mul_of_pos_right n' (by omega)
        omega⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, liftedErrorFilterMat_apply,
        r.2, ↓reduceDIte, Complex.ofRealHom_eq_coe, Pi.smul_apply, smul_eq_mul] at hr_eq
      have hsplit :
          ∑ x : Fin (n' * (d + 1)),
            (↑(if hj : x.1 < n' then errorFilterMat ref r ⟨x.1, hj⟩ else 0) : ℂ) * v x =
            ∑ k ∈ Finset.range (n' + n' * d),
              if hk : k < n' * (d + 1) then
                (↑(if hj : k < n' then errorFilterMat ref r ⟨k, hj⟩ else 0) : ℂ) * v ⟨k, hk⟩
              else 0 := by
        have h2 := Fin.sum_univ_eq_sum_range (fun k ↦
          if hk : k < n' * (d + 1) then
            (↑(if hj : k < n' then errorFilterMat ref r ⟨k, hj⟩ else 0) : ℂ) * v ⟨k, hk⟩
          else 0) (n' * (d + 1))
        have h2' : ∑ x : Fin (n' * (d + 1)),
            (↑(if hj : x.1 < n' then errorFilterMat ref r ⟨x.1, hj⟩ else 0) : ℂ) * v x =
            ∑ k ∈ Finset.range (n' * (d + 1)),
              if hk : k < n' * (d + 1) then
                (↑(if hj : k < n' then errorFilterMat ref r ⟨k, hj⟩ else 0) : ℂ) * v ⟨k, hk⟩
              else 0 := by
          simpa only [Fin.is_lt, ↓reduceDIte, Fin.eta] using h2
        rw [h2', show Finset.range (n' * (d + 1)) = Finset.range (n' + n' * d) by congr 1; ring]
      rw [hsplit, Finset.sum_range_add] at hr_eq
      have htail : ∑ s ∈ Finset.range (n' * d),
          (if hk : n' + s < n' * (d + 1) then
            (↑(if hj : n' + s < n' then errorFilterMat ref r ⟨n' + s, hj⟩ else 0) : ℂ) *
              v ⟨n' + s, hk⟩
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        have hnot : ¬(n' + s < n') := by omega
        split_ifs with h1 <;> simp_all
      rw [htail, add_zero, ← Fin.sum_univ_eq_sum_range] at hr_eq
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofRealHom_eq_coe]
      convert hr_eq using 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj_lt : j.1 < n' * (d + 1) := by
        have : n' ≤ n' * (d + 1) := Nat.le_mul_of_pos_right n' (by omega)
        omega
      simp [hj_lt, j.2, w0]
    exact spectrum_errorFilterMat_subset hn' ref
      ((mem_spectrum_iff_exists_mulVec (errorFilterMat ref) μ).mpr ⟨w0, hw0_ne, hw0_eig⟩)

/-- Every complex eigenvalue of $A_g(\theta)$ ($b_0 \ne 0$) is either $0$ or a root of
$z^m \mathbf{B}(z^{-1})$. -/
theorem spectrum_goodModelMat_subset {n m d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    {θ : PlantParams n m} (hb0 : θ.b0 ≠ 0)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ ((goodModelMat d θ).map Complex.ofRealHom)) :
    μ = 0 ∨ Polynomial.aeval μ (plantPolyB θ) = 0 := by
  by_cases hμ0 : μ = 0
  · exact Or.inl hμ0
  · right
    obtain ⟨v, hv_ne, hv_eq⟩ := (mem_spectrum_iff_exists_mulVec (goodModelMat d θ) μ).mp hμ
    have hy0 : v ⟨0, by omega⟩ = 0 := by
      have h0 := congr_fun hv_eq ⟨0, by omega⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, goodModelMat_apply,
        ↓reduceIte, Complex.ofRealHom_eq_coe, Complex.ofReal_zero, zero_mul,
        Finset.sum_const_zero, Pi.smul_apply, smul_eq_mul] at h0
      exact (mul_eq_zero.mp h0.symm).resolve_left hμ0
    have hy_all : ∀ k : ℕ, (hk : k < n) → v ⟨k, by omega⟩ = 0 := by
      intro k
      induction k with
      | zero =>
        intro _
        exact hy0
      | succ k ih =>
        intro hk
        have hrow := congr_fun hv_eq ⟨k + 1, by omega⟩
        have hne0 : k + 1 ≠ 0 := by omega
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, goodModelMat_apply,
          hne0, hk, ↓reduceIte, Complex.ofRealHom_eq_coe, Pi.smul_apply, smul_eq_mul] at hrow
        have huniq : ∑ j : Fin (n + m + d),
            (↑(if j.1 + 1 = k + 1 then (1 : ℝ) else 0) : ℂ) * v j = v ⟨k, by omega⟩ := by
          rw [Finset.sum_eq_single ⟨k, by omega⟩]
          · simp
          · intro j _ hjne
            have hj_ne_k : j.1 ≠ k := fun h ↦ hjne (Fin.ext h)
            simp [hj_ne_k]
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
        rw [huniq, ih (by omega)] at hrow
        exact (mul_eq_zero.mp hrow.symm).resolve_left hμ0
    have hu_shift : ∀ r : ℕ, (hr : r + 1 < m + d) →
        v ⟨n + r, by omega⟩ = μ * v ⟨n + r + 1, by omega⟩ := by
      intro r hr
      have hrow := congr_fun hv_eq ⟨n + r + 1, by omega⟩
      have hne0 : n + r + 1 ≠ 0 := by omega
      have hnot_lt : ¬(n + r + 1 < n) := by omega
      have hne_n : n + r + 1 ≠ n := by omega
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, goodModelMat_apply,
        hne0, hnot_lt, hne_n, ↓reduceIte, Complex.ofRealHom_eq_coe, Pi.smul_apply,
        smul_eq_mul] at hrow
      have huniq : ∑ j : Fin (n + m + d),
          (↑(if j.1 + 1 = n + r + 1 then (1 : ℝ) else 0) : ℂ) * v j = v ⟨n + r, by omega⟩ := by
        rw [Finset.sum_eq_single ⟨n + r, by omega⟩]
        · simp
        · intro j _ hjne
          have hj_ne_nr : j.1 ≠ n + r := fun h ↦ hjne (Fin.ext h)
          simp [hj_ne_nr]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      rw [huniq] at hrow
      exact hrow
    have hu_pow : ∀ s : ℕ, (hs : s < m + d) →
        v ⟨n + (m + d - 1 - s), by omega⟩ = μ ^ s * v ⟨n + (m + d - 1), by omega⟩ := by
      intro s
      induction s with
      | zero =>
        intro _
        simp
      | succ s ih =>
        intro hs
        have hstep := hu_shift (m + d - 1 - (s + 1)) (by omega)
        have hv_eq' : v ⟨n + (m + d - 1 - (s + 1)) + 1, by omega⟩ =
            v ⟨n + (m + d - 1 - s), by omega⟩ := congr_arg v (Fin.ext (by dsimp; omega))
        rw [hv_eq', ih (by omega)] at hstep
        rw [hstep, pow_succ', mul_assoc]
    have hu_last_ne : v ⟨n + (m + d - 1), by omega⟩ ≠ 0 := by
      intro hzero
      apply hv_ne
      ext idx
      by_cases hin : idx.1 < n
      · exact hy_all idx.1 hin
      · have hp := hu_pow (m + d - 1 - (idx.1 - n)) (by omega)
        have hidx : n + (m + d - 1 - (m + d - 1 - (idx.1 - n))) = idx.1 := by omega
        simp only [hidx, hzero, mul_zero] at hp
        exact hp
    have hrown := congr_fun hv_eq ⟨n, by omega⟩
    have hne0 : n ≠ 0 := by omega
    have hnot_lt : ¬(n < n) := Nat.lt_irrefl n
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, goodModelMat_apply,
      hne0, hnot_lt, ↓reduceIte, Complex.ofRealHom_eq_coe, Pi.smul_apply, smul_eq_mul] at hrown
    have hsplit_n :
        ∑ x : Fin (n + m + d),
          (↑(if x.1 < n then θ.aCoeff (x.1 + d + 1) / θ.b0
             else if x.1 - n < m then -(θ.bCoeff (x.1 - n + 1) / θ.b0) else 0) : ℂ) * v x =
          ∑ j ∈ Finset.range (n + (m + d)),
            if hj : j < n + m + d then
              (↑(if j < n then θ.aCoeff (j + d + 1) / θ.b0
                 else if j - n < m then -(θ.bCoeff (j - n + 1) / θ.b0) else 0) : ℂ) *
                v ⟨j, hj⟩
            else 0 := by
      have h2 := Fin.sum_univ_eq_sum_range (fun j ↦
        if hj : j < n + m + d then
          (↑(if j < n then θ.aCoeff (j + d + 1) / θ.b0
             else if j - n < m then -(θ.bCoeff (j - n + 1) / θ.b0) else 0) : ℂ) *
            v ⟨j, hj⟩
        else 0) (n + m + d)
      have h2' : ∑ x : Fin (n + m + d),
          (↑(if x.1 < n then θ.aCoeff (x.1 + d + 1) / θ.b0
             else if x.1 - n < m then -(θ.bCoeff (x.1 - n + 1) / θ.b0) else 0) : ℂ) * v x =
          ∑ j ∈ Finset.range (n + m + d),
            if hj : j < n + m + d then
              (↑(if j < n then θ.aCoeff (j + d + 1) / θ.b0
                 else if j - n < m then -(θ.bCoeff (j - n + 1) / θ.b0) else 0) : ℂ) *
                v ⟨j, hj⟩
            else 0 := by
        simpa only [Fin.is_lt, ↓reduceDIte, Fin.eta] using h2
      rw [h2', show Finset.range (n + m + d) = Finset.range (n + (m + d)) by congr 1; omega]
    rw [hsplit_n, Finset.sum_range_add] at hrown
    have hy_part : ∑ j ∈ Finset.range n,
        (if hj : j < n + m + d then
          (↑(if j < n then θ.aCoeff (j + d + 1) / θ.b0
             else if j - n < m then -(θ.bCoeff (j - n + 1) / θ.b0) else 0) : ℂ) *
            v ⟨j, hj⟩
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_lt : j < n + m + d := by have := Finset.mem_range.mp hj; omega
      simp only [hj_lt, ↓reduceDIte, hy_all j (Finset.mem_range.mp hj), mul_zero]
    rw [hy_part, zero_add, Finset.sum_range_add] at hrown
    have htail : ∑ r ∈ Finset.range d,
        (if hj : n + (m + r) < n + m + d then
          (↑(if n + (m + r) < n then θ.aCoeff (n + (m + r) + d + 1) / θ.b0
             else if n + (m + r) - n < m then
               -(θ.bCoeff (n + (m + r) - n + 1) / θ.b0)
             else 0) : ℂ) *
            v ⟨n + (m + r), hj⟩
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hr_lt : r < d := Finset.mem_range.mp hr
      have hj_lt : n + (m + r) < n + m + d := by omega
      have h1 : ¬(n + (m + r) < n) := by omega
      have h2 : ¬(n + (m + r) - n < m) := by omega
      simp [hj_lt, h1]
    rw [htail, add_zero] at hrown
    have hb_sum : ∑ r ∈ Finset.range m,
        (if hj : n + r < n + m + d then
          (↑(if n + r < n then θ.aCoeff (n + r + d + 1) / θ.b0
             else if n + r - n < m then -(θ.bCoeff (n + r - n + 1) / θ.b0) else 0) : ℂ) *
            v ⟨n + r, hj⟩
        else 0) =
        -(∑ r ∈ Finset.range m, ((θ.bCoeff (r + 1) : ℂ) / (θ.b0 : ℂ)) * μ ^ (m + d - 1 - r)) *
          v ⟨n + (m + d - 1), by omega⟩ := by
      rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr_lt : r < m := Finset.mem_range.mp hr
      have hj_lt : n + r < n + m + d := by omega
      have h1 : ¬(n + r < n) := by omega
      have h3 : n + r - n = r := by omega
      have hp := hu_pow (m + d - 1 - r) (by omega)
      have hv_eq' : v ⟨n + r, hj_lt⟩ = v ⟨n + (m + d - 1 - (m + d - 1 - r)), by omega⟩ :=
        congr_arg v (Fin.ext (by dsimp; omega))
      simp only [hj_lt, ↓reduceDIte, h1, hr_lt, h3, ↓reduceIte, hv_eq', hp,
        Complex.ofReal_neg, Complex.ofReal_div]
      ring
    have hu0_pow := hu_pow (m + d - 1) (by omega)
    have hv0_eq' : v ⟨n, by omega⟩ = v ⟨n + (m + d - 1 - (m + d - 1)), by omega⟩ :=
      congr_arg v (Fin.ext (by dsimp; omega))
    rw [hb_sum, hv0_eq', hu0_pow] at hrown
    have hb0C : (θ.b0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb0
    have heval : Polynomial.aeval μ (plantPolyB θ) =
        (θ.b0 : ℂ) * μ ^ m + ∑ r ∈ Finset.range m, (θ.bCoeff (r + 1) : ℂ) * μ ^ (m - 1 - r) := by
      simp only [plantPolyB_def, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow]
      rw [Finset.sum_range_succ']
      have h0 : (algebraMap ℝ ℂ) (θ.bCoeff 0) * μ ^ (m - 0) = (θ.b0 : ℂ) * μ ^ m := by simp
      rw [h0, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hsub : m - (r + 1) = m - 1 - r := by omega
      simp [hsub]
    have hfactor : Polynomial.aeval μ (plantPolyB θ) * (μ ^ d * v ⟨n + (m + d - 1), by omega⟩) =
        (θ.b0 : ℂ) * (μ ^ (m + d) +
          ∑ r ∈ Finset.range m, ((θ.bCoeff (r + 1) : ℂ) / (θ.b0 : ℂ)) * μ ^ (m + d - 1 - r)) *
          v ⟨n + (m + d - 1), by omega⟩ := by
      rw [heval, add_mul, Finset.sum_mul, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
      congr 1
      · rw [pow_add]; ring
      · refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hr_lt : r < m := Finset.mem_range.mp hr
        have hpow_eq : μ ^ (m - 1 - r) * μ ^ d = μ ^ (m + d - 1 - r) := by
          rw [← pow_add]
          congr 1
          omega
        calc (θ.bCoeff (r + 1) : ℂ) * μ ^ (m - 1 - r) * (μ ^ d * v ⟨n + (m + d - 1), by omega⟩)
            = (θ.bCoeff (r + 1) : ℂ) * (μ ^ (m - 1 - r) * μ ^ d) *
                v ⟨n + (m + d - 1), by omega⟩ := by ring
          _ = (θ.bCoeff (r + 1) : ℂ) * μ ^ (m + d - 1 - r) *
                v ⟨n + (m + d - 1), by omega⟩ := by rw [hpow_eq]
          _ = (θ.b0 : ℂ) * ((θ.bCoeff (r + 1) : ℂ) / (θ.b0 : ℂ) * μ ^ (m + d - 1 - r)) *
                v ⟨n + (m + d - 1), by omega⟩ := by
              rw [← mul_assoc, mul_div_cancel₀ _ hb0C]
    have hzero_rhs : (μ ^ (m + d) +
        ∑ r ∈ Finset.range m, ((θ.bCoeff (r + 1) : ℂ) / (θ.b0 : ℂ)) * μ ^ (m + d - 1 - r)) *
        v ⟨n + (m + d - 1), by omega⟩ = 0 := by
      have hpow_m : μ * μ ^ (m + d - 1) = μ ^ (m + d) := by
        rw [← pow_succ', show m + d - 1 + 1 = m + d by omega]
      linear_combination -hrown - hpow_m * v ⟨n + (m + d - 1), by omega⟩
    rw [mul_assoc, hzero_rhs, mul_zero] at hfactor
    have hprod_ne : μ ^ d * v ⟨n + (m + d - 1), by omega⟩ ≠ 0 :=
      mul_ne_zero (pow_ne_zero d hμ0) hu_last_ne
    exact (mul_eq_zero.mp hfactor).resolve_right hprod_ne

/-- Every complex eigenvalue of $\widetilde{A}_g(\theta)$ ($b_0 \ne 0$) is either $0$, a root of
$z^m \mathbf{B}(z^{-1})$, or a root of $z^{n'} \mathbf{L}(z^{-1})$. -/
theorem spectrum_augGoodModelMat_subset {n m d n' : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hn' : 1 ≤ n')
    {θ : PlantParams n m} (hb0 : θ.b0 ≠ 0) (ref : RefModelParams n' d)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ ((augGoodModelMat θ ref).map Complex.ofRealHom)) :
    μ = 0 ∨ Polynomial.aeval μ (plantPolyB θ) = 0 ∨ Polynomial.aeval μ (refPolyL ref) = 0 := by
  obtain ⟨v, hv_ne, hv_eq⟩ := (mem_spectrum_iff_exists_mulVec (augGoodModelMat θ ref) μ).mp hμ
  let v₂ : Fin (n' * (d + 1)) → ℂ := fun q ↦ v ⟨n + m + d + q.1, by rw [augDim_def]; omega⟩
  by_cases hv₂ : v₂ = 0
  · let v₁ : Fin (n + m + d) → ℂ := fun i ↦ v ⟨i.1, by rw [augDim_def]; omega⟩
    have hv₁_ne : v₁ ≠ 0 := by
      intro hv₁
      apply hv_ne
      ext idx
      by_cases hi : idx.1 < n + m + d
      · exact congr_fun hv₁ ⟨idx.1, hi⟩
      · have hidx := lt_augDim_iff idx.2
        have h0 := congr_fun hv₂ ⟨idx.1 - (n + m + d), by omega⟩
        simp only [v₂, Pi.zero_apply] at h0
        have hv_eq' :
            v ⟨n + m + d + (idx.1 - (n + m + d)), by convert idx.2 using 1; omega⟩ = v idx :=
          congr_arg v (Fin.ext (by dsimp; omega))
        rw [hv_eq'] at h0
        exact h0
    have hv₁_eig : ((goodModelMat d θ).map Complex.ofRealHom) *ᵥ v₁ = μ • v₁ := by
      ext i
      have hi := congr_fun hv_eq ⟨i.1, by rw [augDim_def]; omega⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, augGoodModelMat_apply,
        i.2, ↓reduceDIte, Complex.ofRealHom_eq_coe, Pi.smul_apply, smul_eq_mul] at hi
      rw [sum_fin_augDim_eq_range_add] at hi
      have htail : ∑ s ∈ Finset.range (n' * (d + 1)),
          (if hk : n + m + d + s < augDim n m d n' then
            (↑(if hj : n + m + d + s < n + m + d then
                 goodModelMat d θ ⟨i.1, i.2⟩ ⟨n + m + d + s, hj⟩
               else goodCouplingMat d n' θ ⟨i.1, i.2⟩
                 ⟨n + m + d + s - (n + m + d), by have hx := lt_augDim_iff hk; omega⟩) : ℂ) *
              v ⟨n + m + d + s, hk⟩
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        have hs_lt : s < n' * (d + 1) := Finset.mem_range.mp hs
        have h0 := congr_fun hv₂ ⟨s, hs_lt⟩
        simp only [v₂, Pi.zero_apply] at h0
        split_ifs <;> simp [h0]
      rw [htail, add_zero, ← Fin.sum_univ_eq_sum_range] at hi
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofRealHom_eq_coe]
      convert hi using 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj_lt : j.1 < augDim n m d n' := by rw [augDim_def]; omega
      simp [hj_lt, j.2, v₁]
    have hμ_mem : μ ∈ spectrum ℂ ((goodModelMat d θ).map Complex.ofRealHom) :=
      (mem_spectrum_iff_exists_mulVec (goodModelMat d θ) μ).mpr ⟨v₁, hv₁_ne, hv₁_eig⟩
    rcases spectrum_goodModelMat_subset hn hd hb0 hμ_mem with h0 | hB
    · exact Or.inl h0
    · exact Or.inr (Or.inl hB)
  · have hv₂_eig : ((liftedErrorFilterMat ref).map Complex.ofRealHom) *ᵥ v₂ = μ • v₂ := by
      ext q
      have hq := congr_fun hv_eq ⟨n + m + d + q.1, by rw [augDim_def]; omega⟩
      have hnot : ¬(n + m + d + q.1 < n + m + d) := by omega
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, augGoodModelMat_apply,
        hnot, ↓reduceDIte, Complex.ofRealHom_eq_coe, Pi.smul_apply, smul_eq_mul] at hq
      rw [sum_fin_augDim_eq_range_add] at hq
      have hhead : ∑ j ∈ Finset.range (n + m + d),
          (if hk : j < augDim n m d n' then
            (↑(if hj : j < n + m + d then 0
               else liftedErrorFilterMat ref
                 ⟨n + m + d + q.1 - (n + m + d), by omega⟩
                 ⟨j - (n + m + d), by have hx := lt_augDim_iff hk; omega⟩) : ℂ) *
              v ⟨j, hk⟩
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj_lt : j < n + m + d := Finset.mem_range.mp hj
        split_ifs <;> simp
      rw [hhead, zero_add, ← Fin.sum_univ_eq_sum_range] at hq
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofRealHom_eq_coe]
      convert hq using 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hr_lt : n + m + d + r.1 < augDim n m d n' := by rw [augDim_def]; omega
      have hnot_r : ¬(n + m + d + r.1 < n + m + d) := by omega
      have hsub_q : n + m + d + q.1 - (n + m + d) = q.1 := by omega
      have hsub_r : n + m + d + r.1 - (n + m + d) = r.1 := by omega
      simp [hr_lt, hnot_r, hsub_q, hsub_r, v₂]
    have hμ_mem : μ ∈ spectrum ℂ ((liftedErrorFilterMat ref).map Complex.ofRealHom) :=
      (mem_spectrum_iff_exists_mulVec (liftedErrorFilterMat ref) μ).mpr ⟨v₂, hv₂, hv₂_eig⟩
    rcases spectrum_liftedErrorFilterMat_subset hn' ref hμ_mem with h0 | hL
    · exact Or.inl h0
    · exact Or.inr (Or.inr hL)

private lemma mem_spectrum_augGoodModelMat_of_aeval_plantPolyB_eq_zero
    {n m d n' : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    {θ : PlantParams n m} (hb0 : θ.b0 ≠ 0) (ref : RefModelParams n' d)
    {μ : ℂ} (hB : Polynomial.aeval μ (plantPolyB θ) = 0) :
    μ ∈ spectrum ℂ ((augGoodModelMat θ ref).map Complex.ofRealHom) := by
  rw [mem_spectrum_iff_exists_mulVec]
  let v : Fin (augDim n m d n') → ℂ := fun idx ↦
    if h1 : idx.1 < n then 0
    else if h2 : idx.1 < n + m + d then μ ^ (m + d - 1 - (idx.1 - n))
    else 0
  refine ⟨v, ?_, ?_⟩
  · intro hv0
    have hlast := congr_fun hv0 ⟨n + (m + d - 1), by rw [augDim_def]; omega⟩
    have hnot1 : ¬(n + (m + d - 1) < n) := by omega
    have hlt2 : n + (m + d - 1) < n + m + d := by omega
    have hexp : m + d - 1 - (n + (m + d - 1) - n) = 0 := by omega
    simp only [v, hnot1, hlt2, hexp, ↓reduceDIte, pow_zero] at hlast
    exact one_ne_zero hlast
  · ext idx
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, augGoodModelMat_apply,
      goodModelMat_apply, Complex.ofRealHom_eq_coe, Pi.smul_apply, smul_eq_mul]
    rw [sum_fin_augDim_eq_range_add]
    by_cases hi : idx.1 < n + m + d
    · simp only [hi, ↓reduceDIte]
      have htail0 : ∑ s ∈ Finset.range (n' * (d + 1)),
          (if hk : n + m + d + s < augDim n m d n' then
            (↑(if hj : n + m + d + s < n + m + d then
                 if idx.1 = 0 then 0
                 else if idx.1 < n then if n + m + d + s + 1 = idx.1 then 1 else 0
                 else if idx.1 = n then
                   if n + m + d + s < n then θ.aCoeff (n + m + d + s + d + 1) / θ.b0
                   else if n + m + d + s - n < m then
                     -(θ.bCoeff (n + m + d + s - n + 1) / θ.b0)
                   else 0
                 else if n + m + d + s + 1 = idx.1 then 1 else 0
               else goodCouplingMat d n' θ ⟨idx.1, hi⟩
                 ⟨n + m + d + s - (n + m + d), by have hi2 := lt_augDim_iff hk; omega⟩) : ℂ) *
              v ⟨n + m + d + s, hk⟩
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        have h1 : ¬(n + m + d + s < n) := by omega
        have h2 : ¬(n + m + d + s < n + m + d) := by omega
        split_ifs with hk
        · have hv_s : v ⟨n + m + d + s, hk⟩ = 0 := by simp [v, h1, h2]
          rw [hv_s, mul_zero]
        · rfl
      have hhead_simpl : ∑ j ∈ Finset.range (n + m + d),
          (if hk : j < augDim n m d n' then
            (↑(if hj : j < n + m + d then
                 if idx.1 = 0 then 0
                 else if idx.1 < n then if j + 1 = idx.1 then 1 else 0
                 else if idx.1 = n then
                   if j < n then θ.aCoeff (j + d + 1) / θ.b0
                   else if j - n < m then -(θ.bCoeff (j - n + 1) / θ.b0)
                   else 0
                 else if j + 1 = idx.1 then 1 else 0
               else goodCouplingMat d n' θ ⟨idx.1, hi⟩
                 ⟨j - (n + m + d), by have hi2 := lt_augDim_iff hk; omega⟩) : ℂ) *
              v ⟨j, hk⟩
          else 0) =
          ∑ j ∈ Finset.range (n + m + d),
            (↑(if idx.1 = 0 then 0
               else if idx.1 < n then if j + 1 = idx.1 then 1 else 0
               else if idx.1 = n then
                 if j < n then θ.aCoeff (j + d + 1) / θ.b0
                 else if j - n < m then -(θ.bCoeff (j - n + 1) / θ.b0)
                 else 0
               else if j + 1 = idx.1 then 1 else 0) : ℂ) *
              (if h1 : j < n then 0
               else if h2 : j < n + m + d then μ ^ (m + d - 1 - (j - n))
               else 0) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_lt : j < n + m + d := Finset.mem_range.mp hj
        have hk_lt : j < augDim n m d n' := by rw [augDim_def]; omega
        simp only [hk_lt, hj_lt, ↓reduceDIte, v]
      rw [htail0, add_zero, hhead_simpl]
      by_cases hin : idx.1 < n
      · by_cases hi0 : idx.1 = 0
        · have h0n : 0 < n := by omega
          simp [v, hi0, h0n]
        · simp only [v, hin, hi0, ↓reduceDIte, mul_zero]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          by_cases hjn : j < n
          · simp [hjn]
          · have hj1 : j + 1 ≠ idx.1 := by omega
            simp [hj1]
      · by_cases hieq : idx.1 = n
        · have hv_eq_rhs : v idx = μ ^ (m + d - 1) := by
            have hlt : n < n + m + d := by omega
            simp [v, hieq, hlt]
          rw [hv_eq_rhs, show n + m + d = n + (m + d) by omega, Finset.sum_range_add]
          have hy0 : ∑ j ∈ Finset.range n,
              (↑(if n = 0 then 0
                 else if n < n then if j + 1 = n then 1 else 0
                 else if True then
                   if j < n then θ.aCoeff (j + d + 1) / θ.b0
                   else if j - n < m then -(θ.bCoeff (j - n + 1) / θ.b0)
                   else 0
                 else if j + 1 = n then 1 else 0) : ℂ) *
                (if h1 : j < n then 0
                 else if h2 : j < n + (m + d) then μ ^ (m + d - 1 - (j - n))
                 else 0) = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            simp [Finset.mem_range.mp hj]
          have hsub_n : ∑ j ∈ Finset.range n,
              (↑(if idx.1 = 0 then 0
                 else if idx.1 < n then if j + 1 = idx.1 then 1 else 0
                 else if idx.1 = n then
                   if j < n then θ.aCoeff (j + d + 1) / θ.b0
                   else if j - n < m then -(θ.bCoeff (j - n + 1) / θ.b0)
                   else 0
                 else if j + 1 = idx.1 then 1 else 0) : ℂ) *
                (if h1 : j < n then 0
                 else if h2 : j < n + (m + d) then μ ^ (m + d - 1 - (j - n))
                 else 0) = 0 := by
            simpa [hieq] using hy0
          rw [hsub_n, zero_add, Finset.sum_range_add]
          have htail_u : ∑ r ∈ Finset.range d,
              (↑(if idx.1 = 0 then 0
                 else if idx.1 < n then if n + (m + r) + 1 = idx.1 then 1 else 0
                 else if idx.1 = n then
                   if n + (m + r) < n then θ.aCoeff (n + (m + r) + d + 1) / θ.b0
                   else if n + (m + r) - n < m then
                     -(θ.bCoeff (n + (m + r) - n + 1) / θ.b0)
                   else 0
                 else if n + (m + r) + 1 = idx.1 then 1 else 0) : ℂ) *
                (if h1 : n + (m + r) < n then 0
                 else if h2 : n + (m + r) < n + (m + d) then
                   μ ^ (m + d - 1 - (n + (m + r) - n))
                 else 0) = 0 := by
            refine Finset.sum_eq_zero fun r _ ↦ ?_
            have h1 : n ≠ 0 := by omega
            have h2 : ¬(n + (m + r) < n) := by omega
            simp [hieq, h1, h2]
          rw [htail_u, add_zero]
          have hb0C : (θ.b0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb0
          have heval : (θ.b0 : ℂ) * μ ^ (m + d - 1) +
              ∑ r ∈ Finset.range m,
                (θ.bCoeff (r + 1) : ℂ) * μ ^ (m + d - 1 - (r + 1)) = 0 := by
            have hmul_B : Polynomial.aeval μ (plantPolyB θ) * μ ^ (d - 1) = 0 := by
              rw [hB, zero_mul]
            rw [plantPolyB_def, Finset.sum_range_succ', map_add, map_sum, add_mul,
              Finset.sum_mul] at hmul_B
            simp only [map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
              Complex.coe_algebraMap] at hmul_B
            have h0 : (θ.bCoeff 0 : ℂ) * μ ^ (m - 0) * μ ^ (d - 1) =
                (θ.b0 : ℂ) * μ ^ (m + d - 1) := by
              simp only [PlantParams.bCoeff_zero, Nat.sub_zero]
              rw [mul_assoc, ← pow_add, show m + (d - 1) = m + d - 1 by omega]
            rw [h0, add_comm] at hmul_B
            convert hmul_B using 2
            refine Finset.sum_congr rfl fun r hr ↦ ?_
            have hr_lt : r < m := Finset.mem_range.mp hr
            rw [mul_assoc, ← pow_add]
            congr 2
            omega
          have hsum_eq : ∑ r ∈ Finset.range m,
              (↑(if idx.1 = 0 then 0
                 else if idx.1 < n then if n + r + 1 = idx.1 then 1 else 0
                 else if idx.1 = n then
                   if n + r < n then θ.aCoeff (n + r + d + 1) / θ.b0
                   else if n + r - n < m then -(θ.bCoeff (n + r - n + 1) / θ.b0)
                   else 0
                 else if n + r + 1 = idx.1 then 1 else 0) : ℂ) *
                (if h1 : n + r < n then 0
                 else if h2 : n + r < n + (m + d) then μ ^ (m + d - 1 - (n + r - n))
                 else 0) =
              ∑ r ∈ Finset.range m,
                (-(θ.bCoeff (r + 1) : ℂ) / (θ.b0 : ℂ)) * μ ^ (m + d - 1 - r) := by
            refine Finset.sum_congr rfl fun r hr ↦ ?_
            have hr_lt : r < m := Finset.mem_range.mp hr
            have h1 : n ≠ 0 := by omega
            have hnn : ¬(n < n) := Nat.lt_irrefl n
            have hnr : ¬(n + r < n) := by omega
            have h4 : n + r - n = r := by omega
            have hj : n + r < n + (m + d) := by omega
            simp only [hieq, h1, hnn, hnr, h4, hr_lt, hj, ↓reduceIte, ↓reduceDIte]
            rw [Complex.ofReal_neg, Complex.ofReal_div]
            ring
          rw [hsum_eq]
          have hdiv_eq : ∑ r ∈ Finset.range m,
              (-(θ.bCoeff (r + 1) : ℂ) / (θ.b0 : ℂ)) * μ ^ (m + d - 1 - r) =
              -((1 / (θ.b0 : ℂ)) * (μ * ∑ r ∈ Finset.range m,
                (θ.bCoeff (r + 1) : ℂ) * μ ^ (m + d - 1 - (r + 1)))) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun r hr ↦ ?_
            have hr_lt : r < m := Finset.mem_range.mp hr
            have hpow_r : μ * μ ^ (m + d - 1 - (r + 1)) = μ ^ (m + d - 1 - r) := by
              rw [← pow_succ', show m + d - 1 - (r + 1) + 1 = m + d - 1 - r by omega]
            calc (-(θ.bCoeff (r + 1) : ℂ) / (θ.b0 : ℂ)) * μ ^ (m + d - 1 - r)
                = -((1 / (θ.b0 : ℂ)) * ((θ.bCoeff (r + 1) : ℂ) *
                    (μ * μ ^ (m + d - 1 - (r + 1))))) := by
                    rw [hpow_r]; ring
              _ = -((1 / (θ.b0 : ℂ)) * (μ * ((θ.bCoeff (r + 1) : ℂ) *
                    μ ^ (m + d - 1 - (r + 1))))) := by ring
          rw [hdiv_eq]
          have hsum_val : ∑ r ∈ Finset.range m,
              (θ.bCoeff (r + 1) : ℂ) * μ ^ (m + d - 1 - (r + 1)) =
              -(θ.b0 : ℂ) * μ ^ (m + d - 1) := by
            linear_combination heval
          rw [hsum_val]
          have hpow_md : μ ^ (m + d - 1) * μ = μ ^ (m + d) := by
            rw [← pow_succ, show m + d - 1 + 1 = m + d by omega]
          field_simp [hb0C]
        · simp only [v, hin, ↓reduceDIte]
          rw [Finset.sum_eq_single (idx.1 - 1)]
          · have hj_lt : idx.1 - 1 < n + m + d := by omega
            have hjn : ¬(idx.1 - 1 < n) := by omega
            have hi0 : idx.1 ≠ 0 := by omega
            have hj1 : idx.1 - 1 + 1 = idx.1 := by omega
            have hexp : m + d - 1 - (idx.1 - 1 - n) = m + d - 1 - (idx.1 - n) + 1 := by
              omega
            simp [hj_lt, hi0, hieq, hj1, hjn, hi, hexp, pow_succ']
          · intro j _ hjne
            have hj1 : j + 1 ≠ idx.1 := by omega
            have hi0 : idx.1 ≠ 0 := by omega
            simp [hi0, hieq, hj1]
          · intro hmem
            exact absurd (Finset.mem_range.mpr (by omega)) hmem
    · have hnot1 : ¬(idx.1 < n) := by omega
      simp only [v, hnot1, hi, ↓reduceDIte, mul_zero]
      have hhead0 : ∑ j ∈ Finset.range (n + m + d),
          (if hk : j < augDim n m d n' then
            (↑(if hj : j < n + m + d then 0
               else liftedErrorFilterMat ref
                 ⟨idx.1 - (n + m + d), by have hi2 := lt_augDim_iff idx.2; omega⟩
                 ⟨j - (n + m + d), by have hi2 := lt_augDim_iff hk; omega⟩) : ℂ) *
              v ⟨j, hk⟩
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj_lt : j < n + m + d := Finset.mem_range.mp hj
        split_ifs <;> simp
      have htail0 : ∑ s ∈ Finset.range (n' * (d + 1)),
          (if hk : n + m + d + s < augDim n m d n' then
            (↑(if hj : n + m + d + s < n + m + d then 0
               else liftedErrorFilterMat ref
                 ⟨idx.1 - (n + m + d), by have hi2 := lt_augDim_iff idx.2; omega⟩
                 ⟨n + m + d + s - (n + m + d), by have hi2 := lt_augDim_iff hk; omega⟩) : ℂ) *
              v ⟨n + m + d + s, hk⟩
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        have h1 : ¬(n + m + d + s < n) := by omega
        have h2 : ¬(n + m + d + s < n + m + d) := by omega
        split_ifs with hk
        · have hv_s : v ⟨n + m + d + s, hk⟩ = 0 := by simp [v, h1, h2]
          rw [hv_s, mul_zero]
        · rfl
      rw [hhead0, htail0, add_zero]

/-- Spectral radius threshold
$\underline{\lambda} = \sup \{0\} \cup \{|\mu| : \exists \theta \in \mathcal{S}_{ab},\;
\mathbf{B}(\mu^{-1}) = 0 \text{ or } \mathbf{L}(\mu^{-1}) = 0\} \in [0, 1)$ from Section III.C. -/
@[expose] noncomputable def spectralRadiusBound {n m d n' : ℕ} (S_ab : Set (PlantParams n m))
    (ref : RefModelParams n' d) : ℝ :=
  sSup ({0} ∪ {r : ℝ | ∃ (θ : PlantParams n m) (μ : ℂ),
    θ ∈ S_ab ∧
    (Polynomial.aeval μ (plantPolyB θ) = 0 ∨ Polynomial.aeval μ (refPolyL ref) = 0) ∧
    r = ‖μ‖})

/-- Under Assumption 1 (`IsAdmissiblePlantSet S_ab`) and `HasRootsInOpenUnitDisk (refPolyL ref)`,
the spectral threshold $\underline{\lambda}$ satisfies $0 \le \underline{\lambda} < 1$ and
bounds every complex eigenvalue of $\widetilde{A}_g(\theta)$ across
$\theta \in \mathcal{S}_{ab}$. -/
theorem spectralRadiusBound_mem_Ico {n m d n' : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hn' : 1 ≤ n')
    {S_ab : Set (PlantParams n m)} (hSab : IsAdmissiblePlantSet S_ab)
    {ref : RefModelParams n' d} (hrefL : HasRootsInOpenUnitDisk (refPolyL ref)) :
    spectralRadiusBound S_ab ref ∈ Set.Ico (0 : ℝ) 1 ∧
      ∀ θ ∈ S_ab, ∀ μ ∈ spectrum ℂ ((augGoodModelMat θ ref).map Complex.ofRealHom),
        ‖μ‖ ≤ spectralRadiusBound S_ab ref := by
  have : T2Space (PlantParams n m) := (PlantParams.homeomorphVec n m).isEmbedding.t2Space
  rcases hSab with ⟨hK_Sab, _, hmin, _⟩
  let 𝒜 : Set (Matrix (Fin (augDim n m d n')) (Fin (augDim n m d n')) ℝ) :=
    (fun θ ↦ augGoodModelMat θ ref) '' S_ab
  have h𝒜 : IsCompact 𝒜 :=
    hK_Sab.image_of_continuousOn
      ((continuousOn_augGoodModelMat ref).mono fun θ hθ ↦ (hmin θ hθ).1)
  have hspec_lt : ∀ θ ∈ S_ab, ∀ μ ∈ spectrum ℂ ((augGoodModelMat θ ref).map Complex.ofRealHom),
      ‖μ‖ < 1 := by
    intro θ hθ μ hμ
    rcases spectrum_augGoodModelMat_subset hn hd hn' (hmin θ hθ).1 ref hμ with h0 | hB | hL
    · simp [h0]
    · exact (hmin θ hθ).2 μ hB
    · exact hrefL μ hL
  let K : Set (PlantParams n m × ℂ) :=
    {p | p.1 ∈ S_ab ∧ ‖p.2‖ ≤ 1 ∧
      Matrix.det ((augGoodModelMat p.1 ref).map Complex.ofRealHom - p.2 • 1) = 0}
  have hK_sub : K ⊆ S_ab ×ˢ Metric.closedBall (0 : ℂ) 1 := by
    intro p hp
    exact ⟨hp.1, by simpa [Metric.mem_closedBall, dist_zero_right] using hp.2.1⟩
  have hK_closed : IsClosed K := by
    have hcont_det : ContinuousOn
        (fun p : PlantParams n m × ℂ ↦
          Matrix.det ((augGoodModelMat p.1 ref).map Complex.ofRealHom - p.2 • 1))
        (S_ab ×ˢ Metric.closedBall (0 : ℂ) 1) := by
      have hcont_entry : ∀ i j : Fin (augDim n m d n'), ContinuousOn
          (fun p : PlantParams n m × ℂ ↦
            ((augGoodModelMat p.1 ref).map Complex.ofRealHom - p.2 • 1) i j)
          (S_ab ×ˢ Metric.closedBall (0 : ℂ) 1) := by
        intro i j
        simp only [Matrix.sub_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe, Matrix.smul_apply,
          smul_eq_mul]
        refine ContinuousOn.sub ?_ ?_
        · refine Complex.continuous_ofReal.comp_continuousOn ?_
          have hcomp := ((continuousOn_augGoodModelMat ref).mono
            (fun θ hθ ↦ (hmin θ hθ).1)).comp
            (continuousOn_fst (s := S_ab ×ˢ Metric.closedBall (0 : ℂ) 1))
            (fun _ hp ↦ hp.1)
          exact (continuous_apply j).comp_continuousOn
            ((continuous_apply i).comp_continuousOn hcomp)
        · exact continuousOn_snd.mul continuousOn_const
      simp only [Matrix.det_apply]
      refine continuousOn_finset_sum' Finset.univ fun σ _ ↦ ContinuousOn.const_smul ?_ _
      exact continuousOn_finset_prod' Finset.univ fun i _ ↦ hcont_entry (σ i) i
    have hsub_eq : K = {p ∈ S_ab ×ˢ Metric.closedBall (0 : ℂ) 1 |
        Matrix.det ((augGoodModelMat p.1 ref).map Complex.ofRealHom - p.2 • 1) = 0} := by
      ext p
      simp only [K, Set.mem_ofPred_eq, Set.mem_prod, Metric.mem_closedBall, dist_zero_right]
      tauto
    rw [hsub_eq]
    exact hcont_det.preimage_isClosed_of_isClosed
      (hK_Sab.prod (isCompact_closedBall (0 : ℂ) 1)).isClosed isClosed_singleton
  have hK_comp : IsCompact K :=
    (hK_Sab.prod (isCompact_closedBall (0 : ℂ) 1)).of_isClosed_subset hK_closed hK_sub
  obtain ⟨M, hM_nonneg, hM_lt, hM_bound⟩ :
      ∃ M : ℝ, 0 ≤ M ∧ M < 1 ∧
        ∀ θ ∈ S_ab, ∀ μ ∈ spectrum ℂ ((augGoodModelMat θ ref).map Complex.ofRealHom), ‖μ‖ ≤ M := by
    by_cases hKne : K.Nonempty
    · obtain ⟨p₀, hp₀_mem, hp₀_max⟩ :=
        hK_comp.exists_isMaxOn hKne (continuous_norm.comp continuous_snd).continuousOn
      have hμ₀_spec : p₀.2 ∈ spectrum ℂ ((augGoodModelMat p₀.1 ref).map Complex.ofRealHom) :=
        (det_sub_smul_eq_zero_iff_mem_spectrum _ _).mp hp₀_mem.2.2
      refine ⟨‖p₀.2‖, norm_nonneg _, hspec_lt p₀.1 hp₀_mem.1 p₀.2 hμ₀_spec, ?_⟩
      intro θ hθ μ hμ
      have hp_mem : (θ, μ) ∈ K :=
        ⟨hθ, (hspec_lt θ hθ μ hμ).le, (det_sub_smul_eq_zero_iff_mem_spectrum _ _).mpr hμ⟩
      exact hp₀_max hp_mem
    · refine ⟨0, le_refl 0, zero_lt_one, ?_⟩
      intro θ hθ μ hμ
      exfalso
      apply hKne
      exact ⟨(θ, μ), hθ, (hspec_lt θ hθ μ hμ).le,
        (det_sub_smul_eq_zero_iff_mem_spectrum _ _).mpr hμ⟩
  let E : Set ℝ := {0} ∪ {r : ℝ | ∃ (θ : PlantParams n m) (μ : ℂ),
    θ ∈ S_ab ∧
    (Polynomial.aeval μ (plantPolyB θ) = 0 ∨ Polynomial.aeval μ (refPolyL ref) = 0) ∧
    r = ‖μ‖}
  have hE_bdd : BddAbove E := by
    refine ⟨1, ?_⟩
    rintro r (rfl | ⟨θ, μ, hθ, hroot, rfl⟩)
    · exact zero_le_one
    · rcases hroot with hB | hL
      · exact ((hmin θ hθ).2 μ hB).le
      · exact (hrefL μ hL).le
  have h0_le : 0 ≤ spectralRadiusBound S_ab ref :=
    le_csSup hE_bdd (Or.inl rfl)
  have hspec_le_sup :
      ∀ θ ∈ S_ab, ∀ μ ∈ spectrum ℂ ((augGoodModelMat θ ref).map Complex.ofRealHom),
        ‖μ‖ ≤ spectralRadiusBound S_ab ref := by
    intro θ hθ μ hμ
    rcases spectrum_augGoodModelMat_subset hn hd hn' (hmin θ hθ).1 ref hμ with h0 | hB | hL
    · simp [h0, h0_le]
    · exact le_csSup hE_bdd (Or.inr ⟨θ, μ, hθ, Or.inl hB, rfl⟩)
    · exact le_csSup hE_bdd (Or.inr ⟨θ, μ, hθ, Or.inr hL, rfl⟩)
  have hsup_le_M : spectralRadiusBound S_ab ref ≤ M := by
    refine csSup_le ⟨0, Or.inl rfl⟩ ?_
    rintro r (rfl | ⟨θ, μ, hθ, hroot, rfl⟩)
    · exact hM_nonneg
    · by_cases hμ0 : μ = 0
      · simp [hμ0, hM_nonneg]
      · have hμ_spec : μ ∈ spectrum ℂ ((augGoodModelMat θ ref).map Complex.ofRealHom) := by
          rcases hroot with hB | hL
          · exact mem_spectrum_augGoodModelMat_of_aeval_plantPolyB_eq_zero
              hn hd (hmin θ hθ).1 ref hB
          · by_cases hB' : Polynomial.aeval μ (plantPolyB θ) = 0
            · exact mem_spectrum_augGoodModelMat_of_aeval_plantPolyB_eq_zero
                hn hd (hmin θ hθ).1 ref hB'
            · rw [mem_spectrum_iff_exists_mulVec]
              -- Construct block eigenvector `[u; w]` from eigenvector `w` of `Ã_l` for root `μ`
              let w : Fin (n' * (d + 1)) → ℂ := fun q ↦
                (μ⁻¹) ^ (q.1 / n') * μ ^ (n' - 1 - q.1 % n')
              have hw_last_ne : w ⟨n' - 1, by
                  have : n' ≤ n' * (d + 1) := Nat.le_mul_of_pos_right n' (by omega)
                  omega⟩ ≠ 0 := by
                have hdiv : (n' - 1) / n' = 0 := Nat.div_eq_of_lt (by omega)
                have hmod : (n' - 1) % n' = n' - 1 := Nat.mod_eq_of_lt (by omega)
                simp only [w, hdiv, hmod, Nat.sub_self, pow_zero, mul_one]
                exact one_ne_zero
              have hw_ne : w ≠ 0 := fun hw0 ↦ hw_last_ne (congr_fun hw0 _)
              have hw_eig : ((liftedErrorFilterMat ref).map Complex.ofRealHom) *ᵥ w = μ • w := by
                ext r
                simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, liftedErrorFilterMat_apply,
                  errorFilterMat_apply, Complex.ofRealHom_eq_coe, Pi.smul_apply, smul_eq_mul]
                by_cases hr_lt : r.1 < n'
                · have hdiv_r : r.1 / n' = 0 := Nat.div_eq_of_lt hr_lt
                  have hmod_r : r.1 % n' = r.1 := Nat.mod_eq_of_lt hr_lt
                  simp only [hr_lt, ↓reduceDIte, w, hdiv_r, hmod_r, pow_zero, one_mul]
                  have h1 := Fin.sum_univ_eq_sum_range (fun x ↦
                    (↑(if hj : x < n' then
                         if r.1 = 0 then -ref.l ⟨x, hj⟩ else if x + 1 = r.1 then 1 else 0
                       else 0) : ℂ) *
                      ((μ⁻¹) ^ (x / n') * μ ^ (n' - 1 - x % n'))) (n' * (d + 1))
                  have h1' : ∑ x : Fin (n' * (d + 1)),
                      (↑(if hj : x.1 < n' then
                           if r.1 = 0 then -ref.l ⟨x.1, hj⟩ else if x.1 + 1 = r.1 then 1 else 0
                         else 0) : ℂ) *
                        ((μ⁻¹) ^ (x.1 / n') * μ ^ (n' - 1 - x.1 % n')) =
                      ∑ x ∈ Finset.range (n' * (d + 1)),
                        (↑(if hj : x < n' then
                             if r.1 = 0 then -ref.l ⟨x, hj⟩ else if x + 1 = r.1 then 1 else 0
                           else 0) : ℂ) *
                          ((μ⁻¹) ^ (x / n') * μ ^ (n' - 1 - x % n')) := by
                    simpa only [Fin.eta] using h1
                  have hrange_n' : Finset.range (n' * (d + 1)) = Finset.range (n' + n' * d) := by
                    congr 1; ring
                  rw [h1', hrange_n', Finset.sum_range_add]
                  have htail0 : ∑ s ∈ Finset.range (n' * d),
                      (↑(if hj : n' + s < n' then
                           if r.1 = 0 then -ref.l ⟨n' + s, hj⟩
                           else if n' + s + 1 = r.1 then 1 else 0
                         else 0) : ℂ) *
                        ((μ⁻¹) ^ ((n' + s) / n') * μ ^ (n' - 1 - (n' + s) % n')) = 0 := by
                    refine Finset.sum_eq_zero fun s _ ↦ ?_
                    have hnot_s : ¬(n' + s < n') := by omega
                    simp only [dite_eq_right_iff.mpr fun h ↦ absurd h hnot_s,
                      Complex.ofReal_zero, zero_mul]
                  rw [htail0, add_zero, ← Fin.sum_univ_eq_sum_range]
                  by_cases hr0 : r.1 = 0
                  · simp only [hr0, Nat.sub_zero]
                    have heval : μ ^ n' + ∑ k : Fin n',
                        (ref.l k : ℂ) * μ ^ (n' - 1 - k.1) = 0 := by
                      have hL' := hL
                      rw [refPolyL_def, map_sum, Finset.sum_range_succ'] at hL'
                      simp only [map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow] at hL'
                      have h0 : (algebraMap ℝ ℂ) (ref.lCoeff 0) * μ ^ (n' - 0) = μ ^ n' := by simp
                      have htail : ∑ k ∈ Finset.range n',
                          (algebraMap ℝ ℂ) (ref.lCoeff (k + 1)) * μ ^ (n' - (k + 1)) =
                          ∑ k : Fin n', (ref.l k : ℂ) * μ ^ (n' - 1 - k.1) := by
                        rw [← Fin.sum_univ_eq_sum_range]
                        refine Finset.sum_congr rfl fun k _ ↦ ?_
                        simp [k.2, show n' - (k.1 + 1) = n' - 1 - k.1 by omega]
                      rw [h0, htail, add_comm] at hL'
                      exact hL'
                    have hsum_eq : ∑ k : Fin n',
                        (↑(if hj : k.1 < n' then
                             if True then -ref.l ⟨k.1, hj⟩
                             else if k.1 + 1 = 0 then 1 else 0
                           else 0) : ℂ) *
                          ((μ⁻¹) ^ (k.1 / n') * μ ^ (n' - 1 - k.1 % n')) =
                        -(∑ k : Fin n', (ref.l k : ℂ) * μ ^ (n' - 1 - k.1)) := by
                      rw [← Finset.sum_neg_distrib]
                      refine Finset.sum_congr rfl fun k _ ↦ ?_
                      have hdiv_k : k.1 / n' = 0 := Nat.div_eq_of_lt k.2
                      have hmod_k : k.1 % n' = k.1 := Nat.mod_eq_of_lt k.2
                      simp [k.2, hdiv_k, hmod_k]
                    rw [hsum_eq]
                    have hpow_n' : μ * μ ^ (n' - 1) = μ ^ n' := by
                      rw [← pow_succ', show n' - 1 + 1 = n' by omega]
                    linear_combination -heval - hpow_n'
                  · rw [Finset.sum_eq_single ⟨r.1 - 1, by omega⟩]
                    · have hlt1 : r.1 - 1 < n' := by omega
                      have hdiv1 : (r.1 - 1) / n' = 0 := Nat.div_eq_of_lt hlt1
                      have hmod1 : (r.1 - 1) % n' = r.1 - 1 := Nat.mod_eq_of_lt hlt1
                      have hj1 : r.1 - 1 + 1 = r.1 := by omega
                      have hexp : n' - 1 - (r.1 - 1) = n' - 1 - r.1 + 1 := by omega
                      simp [hlt1, hr0, hj1, hdiv1, hmod1, hexp, pow_succ']
                    · intro k _ hkne
                      have hk1 : k.1 + 1 ≠ r.1 := fun h ↦ hkne (Fin.ext (by dsimp; omega))
                      simp [k.2, hr0, hk1]
                    · intro hmem
                      exact absurd (Finset.mem_univ _) hmem
                · have hr_ge : n' ≤ r.1 := Nat.le_of_not_lt hr_lt
                  simp only [hr_lt, ↓reduceDIte]
                  rw [Finset.sum_eq_single ⟨r.1 - n', by omega⟩]
                  · have hq1 : r.1 - n' + n' = r.1 := by omega
                    have hr_eq : r.1 = (r.1 - n') + n' := by omega
                    have hdiv_eq : r.1 / n' = (r.1 - n') / n' + 1 := by
                      rw [hr_eq, Nat.add_div_right _ (by omega), Nat.add_sub_cancel]
                    have hmod_eq : r.1 % n' = (r.1 - n') % n' := by
                      rw [hr_eq, Nat.add_mod_right, Nat.add_sub_cancel]
                    simp only [hq1, ↓reduceIte, Complex.ofReal_one, one_mul, w,
                      hdiv_eq, hmod_eq, pow_succ']
                    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hμ0, one_mul]
                  · intro q _ hq_ne
                    have hq1 : q.1 + n' ≠ r.1 := fun h ↦ hq_ne (Fin.ext (by dsimp; omega))
                    simp [hq1]
                  · intro hmem
                    exact absurd (Finset.mem_univ _) hmem
              have hnot_spec : μ ∉ spectrum ℂ ((goodModelMat d θ).map Complex.ofRealHom) := by
                intro hmem
                rcases spectrum_goodModelMat_subset hn hd (hmin θ hθ).1 hmem with h0 | hB_eq
                · exact hμ0 h0
                · exact hB' hB_eq
              have hunit_alg : IsUnit
                  (algebraMap ℂ (Matrix (Fin (n + m + d)) (Fin (n + m + d)) ℂ) μ -
                    (goodModelMat d θ).map Complex.ofRealHom) := by
                rw [spectrum.mem_iff] at hnot_spec
                exact Classical.not_not.mp hnot_spec
              have hunit : IsUnit ((goodModelMat d θ).map Complex.ofRealHom -
                  μ • (1 : Matrix (Fin (n + m + d)) (Fin (n + m + d)) ℂ)) := by
                have hneg : (goodModelMat d θ).map Complex.ofRealHom -
                    μ • (1 : Matrix (Fin (n + m + d)) (Fin (n + m + d)) ℂ) =
                    -(algebraMap ℂ (Matrix (Fin (n + m + d)) (Fin (n + m + d)) ℂ) μ -
                      (goodModelMat d θ).map Complex.ofRealHom) := by
                  ext i j
                  simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal, Matrix.one_apply]
                rw [hneg]
                exact hunit_alg.neg
              let M₁inv : Matrix (Fin (n + m + d)) (Fin (n + m + d)) ℂ := hunit.unit⁻¹.val
              have hM₁_mul : ((goodModelMat d θ).map Complex.ofRealHom -
                  μ • (1 : Matrix (Fin (n + m + d)) (Fin (n + m + d)) ℂ)) * M₁inv = 1 :=
                hunit.mul_val_inv
              let u : Fin (n + m + d) → ℂ :=
                -(M₁inv *ᵥ (((goodCouplingMat d n' θ).map Complex.ofRealHom) *ᵥ w))
              have hu_eq : ((goodModelMat d θ).map Complex.ofRealHom) *ᵥ u +
                  ((goodCouplingMat d n' θ).map Complex.ofRealHom) *ᵥ w = μ • u := by
                have hsub_u : ((goodModelMat d θ).map Complex.ofRealHom -
                    μ • (1 : Matrix (Fin (n + m + d)) (Fin (n + m + d)) ℂ)) *ᵥ u =
                    -(((goodCouplingMat d n' θ).map Complex.ofRealHom) *ᵥ w) := by
                  simp only [u, Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
                    hM₁_mul, Matrix.one_mul]
                ext i
                have hi := congr_fun hsub_u i
                simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
                  Pi.sub_apply, Pi.neg_apply, Pi.add_apply] at hi ⊢
                exact eq_of_sub_eq_zero (by linear_combination hi)
              let v : Fin (augDim n m d n') → ℂ := fun idx ↦
                if h1 : idx.1 < n + m + d then u ⟨idx.1, h1⟩
                else w ⟨idx.1 - (n + m + d), by have hi2 := lt_augDim_iff idx.2; omega⟩
              refine ⟨v, ?_, ?_⟩
              · intro hv0
                apply hw_ne
                ext q
                have hq0 := congr_fun hv0 ⟨n + m + d + q.1, by rw [augDim_def]; omega⟩
                have hnot : ¬(n + m + d + q.1 < n + m + d) := by omega
                simp only [v, hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Pi.zero_apply] at hq0
                exact hq0
              · ext idx
                simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, augGoodModelMat_apply,
                  Complex.ofRealHom_eq_coe, Pi.smul_apply, smul_eq_mul]
                rw [sum_fin_augDim_eq_range_add]
                by_cases hi : idx.1 < n + m + d
                · simp only [v, hi, ↓reduceDIte]
                  have hleft_eq :
                      ∑ j ∈ Finset.range (n + m + d),
                        (if hk : j < augDim n m d n' then
                          (↑(if hj : j < n + m + d then goodModelMat d θ ⟨idx.1, hi⟩ ⟨j, hj⟩
                             else goodCouplingMat d n' θ ⟨idx.1, hi⟩
                               ⟨j - (n + m + d), by have hi2 := lt_augDim_iff hk; omega⟩) : ℂ) *
                            (if h1 : j < n + m + d then u ⟨j, h1⟩
                             else w ⟨j - (n + m + d), by have hi2 := lt_augDim_iff hk; omega⟩)
                        else 0) =
                      ∑ j : Fin (n + m + d),
                        (goodModelMat d θ ⟨idx.1, hi⟩ j : ℂ) * u j := by
                    rw [← Fin.sum_univ_eq_sum_range]
                    refine Finset.sum_congr rfl fun j _ ↦ ?_
                    have hj_aug : j.1 < augDim n m d n' := by rw [augDim_def]; omega
                    simp only [hj_aug, j.2, ↓reduceDIte]
                  have hright_eq :
                      ∑ s ∈ Finset.range (n' * (d + 1)),
                        (if hk : n + m + d + s < augDim n m d n' then
                          (↑(if hj : n + m + d + s < n + m + d then
                               goodModelMat d θ ⟨idx.1, hi⟩ ⟨n + m + d + s, hj⟩
                             else goodCouplingMat d n' θ ⟨idx.1, hi⟩
                               ⟨n + m + d + s - (n + m + d), by
                                 have hi2 := lt_augDim_iff hk; omega⟩) : ℂ) *
                            (if h1 : n + m + d + s < n + m + d then u ⟨n + m + d + s, h1⟩
                             else w ⟨n + m + d + s - (n + m + d), by
                               have hi2 := lt_augDim_iff hk; omega⟩)
                        else 0) =
                      ∑ q : Fin (n' * (d + 1)),
                        (goodCouplingMat d n' θ ⟨idx.1, hi⟩ q : ℂ) * w q := by
                    rw [← Fin.sum_univ_eq_sum_range]
                    refine Finset.sum_congr rfl fun q _ ↦ ?_
                    have hq_aug : n + m + d + q.1 < augDim n m d n' := by rw [augDim_def]; omega
                    have hnot_q : ¬(n + m + d + q.1 < n + m + d) := by omega
                    have hsub_q : n + m + d + q.1 - (n + m + d) = q.1 := by omega
                    simp only [hq_aug, hnot_q, hsub_q, ↓reduceDIte]
                  rw [hleft_eq, hright_eq]
                  have hu_i := congr_fun hu_eq ⟨idx.1, hi⟩
                  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply,
                    Complex.ofRealHom_eq_coe, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu_i
                  exact hu_i
                · simp only [v, hi, ↓reduceDIte]
                  have hhead0 : ∑ j ∈ Finset.range (n + m + d),
                      (if hk : j < augDim n m d n' then
                        (↑(if hj : j < n + m + d then 0
                           else liftedErrorFilterMat ref
                             ⟨idx.1 - (n + m + d), by have hi2 := lt_augDim_iff idx.2; omega⟩
                             ⟨j - (n + m + d), by have hi2 := lt_augDim_iff hk; omega⟩) : ℂ) *
                          (if h1 : j < n + m + d then u ⟨j, h1⟩
                           else w ⟨j - (n + m + d), by have hi2 := lt_augDim_iff hk; omega⟩)
                      else 0) = 0 := by
                    refine Finset.sum_eq_zero fun j hj ↦ ?_
                    have hj_lt : j < n + m + d := Finset.mem_range.mp hj
                    split_ifs <;> simp
                  have hright_eq :
                      ∑ s ∈ Finset.range (n' * (d + 1)),
                        (if hk : n + m + d + s < augDim n m d n' then
                          (↑(if hj : n + m + d + s < n + m + d then 0
                             else liftedErrorFilterMat ref
                               ⟨idx.1 - (n + m + d), by have hi2 := lt_augDim_iff idx.2; omega⟩
                               ⟨n + m + d + s - (n + m + d), by
                                 have hi2 := lt_augDim_iff hk; omega⟩) : ℂ) *
                            (if h1 : n + m + d + s < n + m + d then u ⟨n + m + d + s, h1⟩
                             else w ⟨n + m + d + s - (n + m + d), by
                               have hi2 := lt_augDim_iff hk; omega⟩)
                        else 0) =
                      ∑ q : Fin (n' * (d + 1)),
                        (liftedErrorFilterMat ref
                          ⟨idx.1 - (n + m + d), by have hi2 := lt_augDim_iff idx.2; omega⟩ q : ℂ) *
                          w q := by
                    rw [← Fin.sum_univ_eq_sum_range]
                    refine Finset.sum_congr rfl fun q _ ↦ ?_
                    have hq_aug : n + m + d + q.1 < augDim n m d n' := by rw [augDim_def]; omega
                    have hnot_q : ¬(n + m + d + q.1 < n + m + d) := by omega
                    have hsub_q : n + m + d + q.1 - (n + m + d) = q.1 := by omega
                    simp only [hq_aug, hnot_q, hsub_q, ↓reduceDIte]
                  rw [hhead0, zero_add, hright_eq]
                  have hw_r := congr_fun hw_eig
                    ⟨idx.1 - (n + m + d), by have hi2 := lt_augDim_iff idx.2; omega⟩
                  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply,
                    Complex.ofRealHom_eq_coe, Pi.smul_apply, smul_eq_mul] at hw_r
                  exact hw_r
        exact hM_bound θ hθ μ hμ_spec
  exact ⟨⟨h0_le, lt_of_le_of_lt hsup_le_M hM_lt⟩, hspec_le_sup⟩

/-- **Uniform exponential power bound for $\widetilde{A}_g(\theta)$**:
for every $\sigma \in (\underline{\lambda}, 1)$, there exists $\gamma \ge 1$ such that
$\|\widetilde{A}_g(\theta)^k\| \le \gamma \sigma^k$ for all $\theta \in \mathcal{S}_{ab}$ and all
$k \in \mathbb{N}$. -/
theorem exists_augGoodModelMat_pow_bound {n m d n' : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hn' : 1 ≤ n')
    {S_ab : Set (PlantParams n m)} (hSab : IsAdmissiblePlantSet S_ab)
    {ref : RefModelParams n' d} (hrefL : HasRootsInOpenUnitDisk (refPolyL ref))
    {σ : ℝ} (hσ : σ ∈ Set.Ioo (spectralRadiusBound S_ab ref) 1) :
    ∃ γ : ℝ, 1 ≤ γ ∧
      ∀ θ ∈ S_ab, ∀ k : ℕ, matOpNorm (augGoodModelMat θ ref ^ k) ≤ γ * σ ^ k := by
  obtain ⟨hlam_Ico, hspec_bound⟩ := spectralRadiusBound_mem_Ico hn hd hn' hSab hrefL
  let 𝒜 : Set (Matrix (Fin (augDim n m d n')) (Fin (augDim n m d n')) ℝ) :=
    (fun θ ↦ augGoodModelMat θ ref) '' S_ab
  have h𝒜 : IsCompact 𝒜 :=
    hSab.1.image_of_continuousOn
      ((continuousOn_augGoodModelMat ref).mono fun θ hθ ↦ (hSab.2.2.1 θ hθ).1)
  obtain ⟨γ, hγ, hbound⟩ :=
    exists_uniform_pow_bound_of_isCompact h𝒜 hlam_Ico
      (by rintro _ ⟨θ, hθ, rfl⟩ μ hμ; exact hspec_bound θ hθ μ hμ) hσ
  exact ⟨γ, hγ, fun θ hθ k ↦ hbound (augGoodModelMat θ ref) ⟨θ, hθ, rfl⟩ k⟩

end Papers.arxiv_2109_10611

