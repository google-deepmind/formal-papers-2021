module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinrong Guan, Qingqing Wu, and Rui Zhang,
   "Anchor-Assisted Channel Estimation for Intelligent Reflecting Surface Aided Multiuser
   Communication", arXiv:2102.10886 (v4), https://arxiv.org/abs/2102.10886. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2102_10886.SchemeOnePhaseOne

/-!
# Scheme 2: Anchor-Assisted Estimation via Strong A1-IRS-A2 and A2-IRS-User Links

This module formalizes Section IV-A (`Phase I: Estimation of H_{bsa_1} and h_{a_1 s a_2}`),
Section IV-B (`Phase II: Estimation of h_{bu_k}, h_{a_2 s u_k} and H_{bsu_k}`), and the Section V
perturbation error decomposition of Xinrong Guan, Qingqing Wu, and Rui Zhang, *"Anchor-Assisted
Channel Estimation for Intelligent Reflecting Surface Aided Multiuser Communication"*
(`arXiv:2102.10886v4`).

## Main declarations

- `Papers.«arxiv-2102.10886».schemeTwoPhaseOne_exact`: noiseless recovery of `H_{bsa_1}` and
  `h_{a_1 s a_2}` in `τ_1 = N + 1` slots (`dftReflectionSeq N`) from anchor `A1` pilots
  (`a_{1,t} = 1`) without anchor `A2` transmitting pilots.
- `Papers.«arxiv-2102.10886».directBSUserMatrix`, `Papers.«arxiv-2102.10886».offStateBSReceived`,
  `Papers.«arxiv-2102.10886».schemeTwoDirectBSEst_exact`: IRS-off reception (`IRSReflection.off`)
  and noiseless recovery of direct BS-user channels `h_{bu_k}` in `K` pilot slots.
- `Papers.«arxiv-2102.10886».anchorA2UserReceived`,
  `Papers.«arxiv-2102.10886».anchorA2UserReceived_apply`: user `k` received signal vector `y_{u_k}`
  during anchor `A2` pilot transmission and entrywise multipath expansion
  `\sqrt{p} (h_{a_2 u_k} + h_{su_k}^T Φ_t h_{sa_2}) a_{2,t} + z_{u_k}^{(t)}`.
- `Papers.«arxiv-2102.10886».schemeTwoUserA2Est`,
  `Papers.«arxiv-2102.10886».schemeTwoUserA2Est_exact`,
  `Papers.«arxiv-2102.10886».schemeTwoUserA2Est_dft_eq`: least-squares estimator of `h_{a_2 s u_k}`,
  noiseless recovery, and closed-form `\frac{1}{N+1} \tilde{V}^H` pseudoinverse under
  `dftReflectionSeq N` (`τ_0 = N + 1`).
- `Papers.«arxiv-2102.10886».schemeTwoCascadedEst`,
  `Papers.«arxiv-2102.10886».schemeTwoCascadedEst_def`,
  `Papers.«arxiv-2102.10886».schemeTwoCascadedEst_apply`,
  `Papers.«arxiv-2102.10886».schemeTwoCascadedEst_exact`: Scheme 2 cascaded channel estimator
  `\hat{H}_{bsa_1} \mathrm{diag}(\hat{h}_{a_2 s u_k}) (\mathrm{diag}(\hat{h}_{a_1 s a_2}))^{-1}`
  and exact algebraic recovery.
- `Papers.«arxiv-2102.10886».schemeTwo_exact`, `Papers.«arxiv-2102.10886».schemeTwo_dft_exact`:
  end-to-end noiseless recovery of `H_{bsu_k}` for general nonsingular reflection schedules and for
  the minimum-overhead (`τ_1 = N + 1`, `τ_0 = N + 1`) DFT schedule.
- `Papers.«arxiv-2102.10886».schemeTwoPerturbedEst_eq`,
  `Papers.«arxiv-2102.10886».schemeTwoPerturbedEst_sub_exact`,
  `Papers.«arxiv-2102.10886».schemeTwoPerturbedEst_errorFreePhaseOne`, and
  `Papers.«arxiv-2102.10886».schemeTwoPerturbedEst_errorFreePhaseTwo`: perturbation decomposition
  and error-free Phase I / Phase II error formulas.

## Source correspondence

- Section IV-A (`manuscript_SingleColumn_arxiv.tex:593-595`): `schemeTwoPhaseOne_exact`.
- Section IV-B (`manuscript_SingleColumn_arxiv.tex:598-624`, `\label{y_u_k}`, `\label{h_a2uk}`,
  `\label{H_bsu_S2}`): `directBSUserMatrix`, `offStateBSReceived`, `schemeTwoDirectBSEst_exact`,
  `anchorA2UserReceived`, `anchorA2UserReceived_apply`, `schemeTwoUserA2Est`,
  `schemeTwoUserA2Est_exact`, `schemeTwoUserA2Est_dft_eq`, `schemeTwoCascadedEst`,
  `schemeTwoCascadedEst_exact`, `schemeTwo_exact`, `schemeTwo_dft_exact`.
- Section V (`manuscript_SingleColumn_arxiv.tex:784-788`): `schemeTwoPerturbedEst_eq`,
  `schemeTwoPerturbedEst_sub_exact`, `schemeTwoPerturbedEst_errorFreePhaseOne`,
  `schemeTwoPerturbedEst_errorFreePhaseTwo`.
-/

public section

namespace Papers.arxiv_2102_10886

open scoped ComplexConjugate Matrix

/-! ### Scheme 2 Phase I: Estimation of `H_{bsa_1}` and `h_{a_1 s a_2}` -/

/-- Closed-form right pseudoinverse `\tilde{V}^H (\tilde{V} \tilde{V}^H)^{-1} =
\frac{1}{N + 1} \tilde{V}^H` for the minimum-overhead (`τ = N + 1`) DFT IRS reflection schedule
`dftReflectionSeq N`. -/
theorem lsRightInverse_augReflectionMatrix_dftReflectionSeq (N : ℕ) :
    lsRightInverse (augReflectionMatrix (dftReflectionSeq N)) =
      ((1 : ℂ) / ((N + 1 : ℕ) : ℂ)) • (augReflectionMatrix (dftReflectionSeq N))ᴴ := by
  rw [augReflectionMatrix_dftReflectionSeq]
  exact lsRightInverse_dftRectMatrix (Nat.succ_pos N) le_rfl

/-- Scheme 2 Phase I noiseless recovery (Section IV-A): with anchor `A1` transmitting `N + 1` unit
pilot symbols (`a_{1,t} = 1`) under the DFT reflection schedule `dftReflectionSeq N` and without
anchor `A2` transmitting pilots, the BS recovers `H_{bsa_1}` and `A2` recovers `h_{a_1 s a_2}`. -/
theorem schemeTwoPhaseOne_exact {M N K : ℕ} (ch : AnchorIRSChannels M N K)
    {p₁ : ℝ} (hp₁ : 0 < p₁) :
    let v₁ := dftReflectionSeq N
    let V₁ := augReflectionMatrix v₁
    let H_bsa1_hat := cascadedPart
      (lsRightEstimateMatrix p₁ (anchorA1BSReceived ch p₁ v₁ (fun _ ↦ 1) 0) V₁)
    let h_a1sa2_hat := scalarCascadedPart
      (lsRightEstimateVec p₁ (anchorA1A2Received ch p₁ v₁ (fun _ ↦ 1) 0) V₁)
    H_bsa1_hat = ch.cascadedBSIRSA1 ∧ h_a1sa2_hat = ch.cascadedA1IRSA2 := by
  dsimp only
  have hV₁ := isUnit_det_augReflectionMatrix_dftReflectionSeq N
  exact ⟨schemeOnePhaseOneBSA1Est_exact ch hp₁ (dftReflectionSeq N) hV₁,
    schemeOnePhaseOneA1A2Est_exact ch hp₁ (dftReflectionSeq N) hV₁⟩

/-! ### Scheme 2 Phase II: Direct BS-User and Cascaded A2-IRS-User Estimation -/

/-- Stacked direct BS-user channel matrix `H_{bu} = [h_{bu_1}, ..., h_{bu_K}] ∈ ℂ^{M × K}`. -/
@[expose] def directBSUserMatrix {M N K : ℕ} (ch : AnchorIRSChannels M N K) :
    Matrix (Fin M) (Fin K) ℂ :=
  Matrix.of fun m k ↦ ch.bsToUser k m

@[simp, grind =]
theorem directBSUserMatrix_apply {M N K : ℕ} (ch : AnchorIRSChannels M N K)
    (m : Fin M) (k : Fin K) :
    directBSUserMatrix ch m k = ch.bsToUser k m :=
  rfl

/-- Signal matrix `Y_{b,\mathrm{off}} ∈ ℂ^{M × τ_3}` received at the BS when the IRS is turned off
(`IRSReflection.off N`) and the `K` users transmit pilot matrix `X ∈ ℂ^{K × τ_3}` with power `p`
and additive noise `Z` (Section IV-B). -/
noncomputable def offStateBSReceived {M N K τ₃ : ℕ} (ch : AnchorIRSChannels M N K)
    (p : ℝ) (X : Matrix (Fin K) (Fin τ₃) ℂ) (Z : Matrix (Fin M) (Fin τ₃) ℂ) :
    Matrix (Fin M) (Fin τ₃) ℂ :=
  (Real.sqrt p : ℂ) •
      Matrix.of (fun m t ↦
        ∑ k : Fin K,
          (ch.bsToUser k m +
            ch.bsToIRS.mulVec ((IRSReflection.off N).matrix.mulVec (ch.irsToUser k)) m) *
          X k t) +
    Z

/-- With the IRS turned off, the reflected BS-IRS-user links vanish so `offStateBSReceived`
simplifies to `\sqrt{p} H_{bu} X + Z`. -/
theorem offStateBSReceived_eq {M N K τ₃ : ℕ} (ch : AnchorIRSChannels M N K)
    (p : ℝ) (X : Matrix (Fin K) (Fin τ₃) ℂ) (Z : Matrix (Fin M) (Fin τ₃) ℂ) :
    offStateBSReceived ch p X Z = (Real.sqrt p : ℂ) • (directBSUserMatrix ch * X) + Z := by
  ext m t
  simp_rw [offStateBSReceived, ch.effectiveChannel_off_eq_zero]
  simp [Matrix.mul_apply]

/-- Noiseless recovery of the direct BS-user channel `h_{bu_k}` in `K` pilot slots with the IRS
turned off (`IRSReflection.off N`) and orthogonal user pilots `X = I_K` (Section IV-B). -/
theorem schemeTwoDirectBSEst_exact {M N K : ℕ} (ch : AnchorIRSChannels M N K)
    {p : ℝ} (hp : 0 < p) (k : Fin K) :
    let I_K : Matrix (Fin K) (Fin K) ℂ := 1
    (fun m ↦ lsRightEstimateMatrix p (offStateBSReceived ch p I_K 0) I_K m k) =
      ch.bsToUser k := by
  dsimp only
  have hI : IsUnit ((1 : Matrix (Fin K) (Fin K) ℂ) * (1 : Matrix (Fin K) (Fin K) ℂ)ᴴ).det := by
    simp
  rw [offStateBSReceived_eq, add_zero, lsRightEstimateMatrix_noiseless hp _ _ hI]
  ext m
  simp

/-- Signal vector `y_{u_k} ∈ ℂ^{τ_0}` received at user `k` during anchor `A2` pilot transmission
with transmit power `p`, reflection patterns `v`, pilot symbols `a_2`, and additive noise
`z_{u_k}` (Section IV-B). -/
noncomputable def anchorA2UserReceived {M N K τ₀ : ℕ} (ch : AnchorIRSChannels M N K)
    (k : Fin K) (p : ℝ) (v : Fin τ₀ → IRSReflection N) (a₂ : Fin τ₀ → ℂ)
    (z : Fin τ₀ → ℂ) : Fin τ₀ → ℂ :=
  (Real.sqrt p : ℂ) •
      ((augReflectionMatrix v * Matrix.diagonal a₂).transpose.mulVec
        (augScalarChannel (ch.a2ToUser k) (ch.cascadedA2IRSUser k))) +
    z

/-- Entry `t` of `anchorA2UserReceived` expands to the physical multipath received signal
`\sqrt{p} (h_{a_2 u_k} + h_{su_k}^T Φ_t h_{sa_2}) a_{2,t} + z_{u_k}^{(t)}`. -/
theorem anchorA2UserReceived_apply {M N K τ₀ : ℕ} (ch : AnchorIRSChannels M N K)
    (k : Fin K) (p : ℝ) (v : Fin τ₀ → IRSReflection N) (a₂ : Fin τ₀ → ℂ)
    (z : Fin τ₀ → ℂ) (t : Fin τ₀) :
    anchorA2UserReceived ch k p v a₂ z t =
      (Real.sqrt p : ℂ) *
          ((ch.a2ToUser k + dotProduct (ch.irsToUser k) ((v t).matrix.mulVec ch.irsToA2)) *
            a₂ t) +
        z t := by
  rw [ch.effectiveA2IRSUser_eq_cascaded_dotProduct (v t) k]
  have hdot := augScalarChannel_dotProduct_augReflectionVec
    (ch.a2ToUser k) (ch.cascadedA2IRSUser k) (v t).vec
  simp only [anchorA2UserReceived, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct, Matrix.transpose_apply, Matrix.mul_diagonal, augReflectionMatrix_apply]
  have hsum :
      (∑ x : Fin (N + 1), augReflectionVec (v t).vec x * a₂ t *
        augScalarChannel (ch.a2ToUser k) (ch.cascadedA2IRSUser k) x) =
        dotProduct (augScalarChannel (ch.a2ToUser k) (ch.cascadedA2IRSUser k))
          (augReflectionVec (v t).vec) * a₂ t := by
    simp only [dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum, hdot]
  rfl

/-- Scheme 2 Phase II least-squares user estimate `\hat{h}_{a_2 s u_k} ∈ ℂ^N` of the cascaded
A2-IRS-user `k` channel from received pilot vector `y_{u_k}` and IRS reflection schedule `v`
(Section IV-B). -/
@[expose] noncomputable def schemeTwoUserA2Est {N τ₀ : ℕ} (p : ℝ) (y : Fin τ₀ → ℂ)
    (v : Fin τ₀ → IRSReflection N) : Fin N → ℂ :=
  scalarCascadedPart (lsRightEstimateVec p y (augReflectionMatrix v))

/-- Definitional unfolding of `schemeTwoUserA2Est`. -/
theorem schemeTwoUserA2Est_def {N τ₀ : ℕ} (p : ℝ) (y : Fin τ₀ → ℂ)
    (v : Fin τ₀ → IRSReflection N) :
    schemeTwoUserA2Est p y v =
      scalarCascadedPart (lsRightEstimateVec p y (augReflectionMatrix v)) :=
  rfl

@[simp, grind =]
theorem schemeTwoUserA2Est_apply {N τ₀ : ℕ} (p : ℝ) (y : Fin τ₀ → ℂ)
    (v : Fin τ₀ → IRSReflection N) (n : Fin N) :
    schemeTwoUserA2Est p y v n =
      lsRightEstimateVec p y (augReflectionMatrix v) (Fin.succ n) :=
  rfl

/-- Noiseless recovery of `h_{a_2 s u_k}` at user `k` during anchor `A2` pilot transmission when
`a_{2,t} = 1`, `p > 0`, and `\tilde{V} \tilde{V}^H` is nonsingular. -/
theorem schemeTwoUserA2Est_exact {M N K τ₀ : ℕ} (ch : AnchorIRSChannels M N K)
    (k : Fin K) {p : ℝ} (hp : 0 < p) (v : Fin τ₀ → IRSReflection N)
    (hV : IsUnit (augReflectionMatrix v * (augReflectionMatrix v)ᴴ).det) :
    schemeTwoUserA2Est p (anchorA2UserReceived ch k p v (fun _ ↦ 1) 0) v =
      ch.cascadedA2IRSUser k := by
  have hdiag : (Matrix.diagonal (fun _ : Fin τ₀ ↦ (1 : ℂ))) = 1 := Matrix.diagonal_one
  rw [schemeTwoUserA2Est_def]
  simp only [anchorA2UserReceived, hdiag, Matrix.mul_one, add_zero]
  rw [lsRightEstimateVec_noiseless hp _ _ hV, scalarCascadedPart_augScalarChannel]

/-- Closed-form DFT pseudoinverse specialization of `schemeTwoUserA2Est` for the minimum-overhead
(`τ_0 = N + 1`) reflection schedule `dftReflectionSeq N`, replacing
`\tilde{V}^H (\tilde{V} \tilde{V}^H)^{-1}` by `\frac{1}{N + 1} \tilde{V}^H`. -/
theorem schemeTwoUserA2Est_dft_eq {N : ℕ} (p : ℝ) (y : Fin (N + 1) → ℂ) :
    let V := augReflectionMatrix (dftReflectionSeq N)
    schemeTwoUserA2Est p y (dftReflectionSeq N) =
      scalarCascadedPart
        (((1 / Real.sqrt p : ℝ) : ℂ) •
          ((((1 : ℂ) / ((N + 1 : ℕ) : ℂ)) • Vᴴ).transpose.mulVec y)) := by
  dsimp only
  have hinv := lsRightInverse_augReflectionMatrix_dftReflectionSeq N
  change scalarCascadedPart
    (((1 / Real.sqrt p : ℝ) : ℂ) •
      ((lsRightInverse (augReflectionMatrix (dftReflectionSeq N))).transpose.mulVec y)) = _
  rw [hinv]

/-! ### Scheme 2 Phase II: Cascaded BS-IRS-User Channel Recovery -/

/-- Scheme 2 BS estimator for the cascaded BS-IRS-user `k` channel:
`\hat{H}_{bsu_k} = \hat{H}_{bsa_1} \mathrm{diag}(\hat{h}_{a_2 s u_k})
(\mathrm{diag}(\hat{h}_{a_1 s a_2}))^{-1}` (Section IV-B). -/
@[expose] noncomputable def schemeTwoCascadedEst {M N : ℕ} (H_bsa1 : Matrix (Fin M) (Fin N) ℂ)
    (h_a2su h_a1sa2 : Fin N → ℂ) : Matrix (Fin M) (Fin N) ℂ :=
  H_bsa1 * Matrix.diagonal h_a2su * (Matrix.diagonal h_a1sa2)⁻¹

/-- Definitional unfolding of `schemeTwoCascadedEst`. -/
theorem schemeTwoCascadedEst_def {M N : ℕ} (H_bsa1 : Matrix (Fin M) (Fin N) ℂ)
    (h_a2su h_a1sa2 : Fin N → ℂ) :
    schemeTwoCascadedEst H_bsa1 h_a2su h_a1sa2 =
      H_bsa1 * Matrix.diagonal h_a2su * (Matrix.diagonal h_a1sa2)⁻¹ :=
  rfl

private lemma inv_diagonal_of_ne_zero {N : ℕ} (d : Fin N → ℂ) (hd : ∀ n : Fin N, d n ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun n ↦ (d n)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with hij
  · subst hij
    exact mul_inv_cancel₀ (hd i)
  · exact zero_mul _

@[simp, grind =]
theorem schemeTwoCascadedEst_apply {M N : ℕ} (H_bsa1 : Matrix (Fin M) (Fin N) ℂ)
    (h_a2su h_a1sa2 : Fin N → ℂ) (ha12 : ∀ n : Fin N, h_a1sa2 n ≠ 0)
    (m : Fin M) (n : Fin N) :
    schemeTwoCascadedEst H_bsa1 h_a2su h_a1sa2 m n =
      H_bsa1 m n * h_a2su n * (h_a1sa2 n)⁻¹ := by
  rw [schemeTwoCascadedEst_def, inv_diagonal_of_ne_zero h_a1sa2 ha12,
    Matrix.mul_diagonal, Matrix.mul_diagonal]

/-- Exact cascaded channel recovery for Scheme 2 from true cascaded channels:
`H_{bsa_1} \mathrm{diag}(h_{a_2 s u_k}) (\mathrm{diag}(h_{a_1 s a_2}))^{-1} = H_{bsu_k}`
whenever `h_{a_1 s a_2}(n) \ne 0` for all `n`. -/
theorem schemeTwoCascadedEst_exact {M N K : ℕ} (ch : AnchorIRSChannels M N K)
    (k : Fin K) (ha12 : ∀ n : Fin N, ch.cascadedA1IRSA2 n ≠ 0) :
    schemeTwoCascadedEst ch.cascadedBSIRSA1 (ch.cascadedA2IRSUser k) ch.cascadedA1IRSA2 =
      ch.cascadedBSIRSUser k := by
  ext m n
  rw [schemeTwoCascadedEst_apply _ _ _ ha12, ch.cascadedBSIRSA1_mul_cascadedA2IRSUser k m n,
    mul_assoc, mul_inv_cancel₀ (ha12 n), mul_one]

/-- End-to-end noiseless recovery of the cascaded BS-IRS-user `k` channel `H_{bsu_k}` in
Scheme 2 for arbitrary nonsingular Phase I and Phase II reflection schedules `v_1` and `v_0`
with unit pilot symbols (`a_{1,t} = 1`, `a_{2,t} = 1`). -/
theorem schemeTwo_exact {M N K τ₁ τ₀ : ℕ} (ch : AnchorIRSChannels M N K)
    {p₁ p : ℝ} (hp₁ : 0 < p₁) (hp : 0 < p)
    (v₁ : Fin τ₁ → IRSReflection N) (v₀ : Fin τ₀ → IRSReflection N)
    (hV₁ : IsUnit (augReflectionMatrix v₁ * (augReflectionMatrix v₁)ᴴ).det)
    (hV₀ : IsUnit (augReflectionMatrix v₀ * (augReflectionMatrix v₀)ᴴ).det)
    (ha12 : ∀ n : Fin N, ch.cascadedA1IRSA2 n ≠ 0) (k : Fin K) :
    let H_bsa1_hat := cascadedPart
      (lsRightEstimateMatrix p₁ (anchorA1BSReceived ch p₁ v₁ (fun _ ↦ 1) 0)
        (augReflectionMatrix v₁))
    let h_a1sa2_hat := scalarCascadedPart
      (lsRightEstimateVec p₁ (anchorA1A2Received ch p₁ v₁ (fun _ ↦ 1) 0)
        (augReflectionMatrix v₁))
    let h_a2su_hat := schemeTwoUserA2Est p (anchorA2UserReceived ch k p v₀ (fun _ ↦ 1) 0) v₀
    schemeTwoCascadedEst H_bsa1_hat h_a2su_hat h_a1sa2_hat = ch.cascadedBSIRSUser k := by
  dsimp only
  rw [schemeOnePhaseOneBSA1Est_exact ch hp₁ v₁ hV₁,
    schemeOnePhaseOneA1A2Est_exact ch hp₁ v₁ hV₁,
    schemeTwoUserA2Est_exact ch k hp v₀ hV₀]
  exact schemeTwoCascadedEst_exact ch k ha12

/-- Minimum-overhead (`τ_1 = N + 1`, `τ_0 = N + 1`) end-to-end noiseless recovery of
`H_{bsu_k}` in Scheme 2 using the DFT reflection schedule `dftReflectionSeq N`. -/
theorem schemeTwo_dft_exact {M N K : ℕ} (ch : AnchorIRSChannels M N K)
    {p₁ p : ℝ} (hp₁ : 0 < p₁) (hp : 0 < p)
    (ha12 : ∀ n : Fin N, ch.cascadedA1IRSA2 n ≠ 0) (k : Fin K) :
    let v := dftReflectionSeq N
    let H_bsa1_hat := cascadedPart
      (lsRightEstimateMatrix p₁ (anchorA1BSReceived ch p₁ v (fun _ ↦ 1) 0)
        (augReflectionMatrix v))
    let h_a1sa2_hat := scalarCascadedPart
      (lsRightEstimateVec p₁ (anchorA1A2Received ch p₁ v (fun _ ↦ 1) 0)
        (augReflectionMatrix v))
    let h_a2su_hat := schemeTwoUserA2Est p (anchorA2UserReceived ch k p v (fun _ ↦ 1) 0) v
    schemeTwoCascadedEst H_bsa1_hat h_a2su_hat h_a1sa2_hat = ch.cascadedBSIRSUser k :=
  schemeTwo_exact ch hp₁ hp (dftReflectionSeq N) (dftReflectionSeq N)
    (isUnit_det_augReflectionMatrix_dftReflectionSeq N)
    (isUnit_det_augReflectionMatrix_dftReflectionSeq N) ha12 k

/-! ### Section V: Perturbation Error Decomposition -/

/-- Perturbed Scheme 2 estimator decomposition (Section V): writing noisy estimates as
`\hat{H}_{bsa_1} = H + \Delta H`, `\hat{h}_{a_2 s u_k} = h_2 + \Delta h_2`, and
`\hat{h}_{a_1 s a_2} = h_1 + \Delta h_1`, the estimated cascaded channel satisfies
`\hat{H}_{bsu_k} = (H + \Delta H) \mathrm{diag}(h_2 + \Delta h_2)
(\mathrm{diag}(h_1 + \Delta h_1))^{-1}`. -/
theorem schemeTwoPerturbedEst_eq {M N : ℕ}
    (H ΔH : Matrix (Fin M) (Fin N) ℂ) (h₂ Δh₂ h₁ Δh₁ : Fin N → ℂ) :
    schemeTwoCascadedEst (H + ΔH) (h₂ + Δh₂) (h₁ + Δh₁) =
      (H + ΔH) * Matrix.diagonal (h₂ + Δh₂) * (Matrix.diagonal (h₁ + Δh₁))⁻¹ :=
  schemeTwoCascadedEst_def (H + ΔH) (h₂ + Δh₂) (h₁ + Δh₁)

/-- Exact entrywise estimation error of Scheme 2 under Phase I errors `\Delta H`,
`\Delta h_1` and Phase II error `\Delta h_2`, assuming `h_{a_1 s a_2}(n) \ne 0` and
`h_{a_1 s a_2}(n) + \Delta h_1(n) \ne 0` for all `n`. -/
theorem schemeTwoPerturbedEst_sub_exact {M N K : ℕ} (ch : AnchorIRSChannels M N K)
    (k : Fin K) (ΔH : Matrix (Fin M) (Fin N) ℂ) (Δh₂ Δh₁ : Fin N → ℂ)
    (ha12 : ∀ n : Fin N, ch.cascadedA1IRSA2 n ≠ 0)
    (ha12_pert : ∀ n : Fin N, ch.cascadedA1IRSA2 n + Δh₁ n ≠ 0)
    (m : Fin M) (n : Fin N) :
    (schemeTwoCascadedEst (ch.cascadedBSIRSA1 + ΔH)
        (ch.cascadedA2IRSUser k + Δh₂) (ch.cascadedA1IRSA2 + Δh₁) -
      ch.cascadedBSIRSUser k) m n =
      ((ΔH m n * (ch.cascadedA2IRSUser k n + Δh₂ n) +
          ch.cascadedBSIRSA1 m n * Δh₂ n) * ch.cascadedA1IRSA2 n -
        ch.cascadedBSIRSA1 m n * ch.cascadedA2IRSUser k n * Δh₁ n) /
        (ch.cascadedA1IRSA2 n * (ch.cascadedA1IRSA2 n + Δh₁ n)) := by
  have h1 : ch.cascadedA1IRSA2 n ≠ 0 := ha12 n
  have h2 : ch.cascadedA1IRSA2 n + Δh₁ n ≠ 0 := ha12_pert n
  rw [← schemeTwoCascadedEst_exact ch k ha12]
  rw [Matrix.sub_apply,
    schemeTwoCascadedEst_apply _ _ (ch.cascadedA1IRSA2 + Δh₁) ha12_pert,
    schemeTwoCascadedEst_apply _ _ ch.cascadedA1IRSA2 ha12]
  simp only [Matrix.add_apply, Pi.add_apply, ← div_eq_mul_inv]
  rw [div_sub_div _ _ h2 h1]
  congr 1 <;> ring

/-- Error-free Phase I specialization (`\Delta H = 0` and `\Delta h_1 = 0`): when Phase I
estimates are exact and `h_{a_1 s a_2}(n) \ne 0`, the Scheme 2 estimation error reduces to
`H_{bs} \mathrm{diag}(n \mapsto h_{sa_1}(n) \Delta h_2(n) / h_{a_1 s a_2}(n))`, independent
of direct BS-user channel estimation errors. -/
theorem schemeTwoPerturbedEst_errorFreePhaseOne {M N K : ℕ}
    (ch : AnchorIRSChannels M N K) (k : Fin K) (Δh₂ : Fin N → ℂ)
    (ha12 : ∀ n : Fin N, ch.cascadedA1IRSA2 n ≠ 0) :
    schemeTwoCascadedEst (ch.cascadedBSIRSA1 + 0)
        (ch.cascadedA2IRSUser k + Δh₂) (ch.cascadedA1IRSA2 + 0) -
      ch.cascadedBSIRSUser k =
      ch.bsToIRS *
        Matrix.diagonal (fun n ↦ ch.irsToA1 n * Δh₂ n / ch.cascadedA1IRSA2 n) := by
  ext m n
  have ha12_pert : ∀ n' : Fin N, ch.cascadedA1IRSA2 n' + (0 : Fin N → ℂ) n' ≠ 0 := by
    intro n'
    simpa using ha12 n'
  rw [schemeTwoPerturbedEst_sub_exact ch k 0 Δh₂ 0 ha12 ha12_pert m n]
  simp only [Matrix.zero_apply, Pi.zero_apply, zero_mul, zero_add, mul_zero, sub_zero, add_zero,
    Matrix.mul_diagonal, ch.cascadedBSIRSA1_apply]
  have h1 : ch.cascadedA1IRSA2 n ≠ 0 := ha12 n
  field_simp [h1]

/-- Error-free Phase II specialization (`\Delta h_2 = 0`): when the Phase II A2-IRS-user
estimate is exact and `h_{a_1 s a_2}(n) + \Delta h_1(n) \ne 0`, the Scheme 2 estimation error
equals `(\Delta H \mathrm{diag}(h_{a_2 s u_k}) - H_{bsu_k} \mathrm{diag}(\Delta h_1))
(\mathrm{diag}(h_{a_1 s a_2} + \Delta h_1))^{-1}`, depending solely on Phase I errors
`\Delta H` and `\Delta h_1`. -/
theorem schemeTwoPerturbedEst_errorFreePhaseTwo {M N K : ℕ}
    (ch : AnchorIRSChannels M N K) (k : Fin K)
    (ΔH : Matrix (Fin M) (Fin N) ℂ) (Δh₁ : Fin N → ℂ)
    (ha12_pert : ∀ n : Fin N, ch.cascadedA1IRSA2 n + Δh₁ n ≠ 0) :
    schemeTwoCascadedEst (ch.cascadedBSIRSA1 + ΔH)
        (ch.cascadedA2IRSUser k + 0) (ch.cascadedA1IRSA2 + Δh₁) -
      ch.cascadedBSIRSUser k =
      (ΔH * Matrix.diagonal (ch.cascadedA2IRSUser k) -
        ch.cascadedBSIRSUser k * Matrix.diagonal Δh₁) *
        (Matrix.diagonal (ch.cascadedA1IRSA2 + Δh₁))⁻¹ := by
  ext m n
  have h2 : ch.cascadedA1IRSA2 n + Δh₁ n ≠ 0 := ha12_pert n
  rw [Matrix.sub_apply,
    schemeTwoCascadedEst_apply _ _ (ch.cascadedA1IRSA2 + Δh₁) ha12_pert,
    inv_diagonal_of_ne_zero (ch.cascadedA1IRSA2 + Δh₁) ha12_pert,
    Matrix.mul_diagonal, Matrix.sub_apply,
    Matrix.mul_diagonal, Matrix.mul_diagonal, Matrix.add_apply, Pi.add_apply,
    Pi.zero_apply, add_zero]
  rw [Pi.add_apply, ← div_eq_mul_inv, ← div_eq_mul_inv, eq_div_iff h2, sub_mul,
    div_mul_cancel₀ _ h2, add_mul, ch.cascadedBSIRSA1_mul_cascadedA2IRSUser k m n]
  ring

end Papers.arxiv_2102_10886
