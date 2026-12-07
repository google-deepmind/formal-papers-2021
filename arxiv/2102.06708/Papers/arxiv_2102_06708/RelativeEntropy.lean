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

public import Papers.arxiv_2102_06708.GaussianEntropyScalar

/-!
# Relative Entropy of Two $n$-Mode Quantum Gaussian States

Operator-level Section 4 Eq. (4.6) and Section 5 von Neumann entropy, cross-entropy, and relative
entropy formulas on `BosonFockSpace n` under standard Lean axioms, completing K. R. Parthasarathy,
*"A pedagogical note on the computation of relative entropy of two $n$-mode gaussian states"*,
`arXiv:2102.06708v2`.

## Main declarations

* Eq. (4.6): `hasFiniteVonNeumannEntropy_prodThermalOp`, `opVonNeumannEntropy_prodThermalOp`,
  `hasFiniteVonNeumannEntropy_gaussianDensityOp`,
  `opVonNeumannEntropy_gaussianDensityOp_extendedStandardForm`,
  `opVonNeumannEntropy_gaussianDensityOp_standardForm`.
* Lemma 3 (Eq. 5.8–5.10): `hasSum_photonNumber_gaussianDensityOp`,
  `opCrossEntropy_gaussianDensityOp_thermalOp_coe`,
  `gaussianDensityOp_eq_rankOne_vacuumState_iff`,
  `opCrossEntropy_gaussianDensityOp_thermalOp_top_of_eq`,
  `opCrossEntropy_gaussianDensityOp_thermalOp_top_of_ne`.
* Lemma 4 (Eq. 5.11–5.15), Observations 1–4 (Eq. 5.16), Eq. (5.17), (5.22):
  `opRelativeEntropy_gaussianDensityOp_disentangle`, `modeMarginalOp_gaussianDensityOp`,
  `opRelativeEntropy_gaussianDensityOp_extendedStandardForm_eq`,
  `opRelativeEntropy_gaussianDensityOp_standardForm_eq`,
  `opRelativeEntropy_gaussianDensityOp_eq_classical_add_quantum`,
  `opRelativeEntropy_gaussianDensityOp_finiteStandardForm_eq`,
  `opRelativeEntropy_gaussianDensityOp_finite_eq_classical_add_quantum`,
  `exists_opRelativeEntropy_gaussianDensityOp_eq`,
  `exists_twoMode_entangled_opRelativeEntropy_pos`,
  `exists_pureMode_gaussian_opRelativeEntropy_eq_classical_add_quantum`.

## Formalization notes

None.
-/

public section

noncomputable section

open Matrix Complex Filter Topology InnerProductSpace
open scoped BigOperators ComplexOrder MatrixOrder ENNReal InnerProductSpace

namespace Papers.arxiv_2102_06708

variable {n : ℕ}

/-! ### 1. Operator Eq. (4.6): Von Neumann entropy of thermal products and Gaussian states -/

private theorem negMulLog_finset_prod {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ℝ) :
    Real.negMulLog (∏ k ∈ S, f k) =
      ∑ k ∈ S, Real.negMulLog (f k) * ∏ j ∈ S.erase k, f j := by
  induction S using Finset.induction with
  | empty => simp [Real.negMulLog_def]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Real.negMulLog_mul, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, Finset.mul_sum, mul_comm (∏ k ∈ s, f k) (Real.negMulLog (f a))]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun k hk ↦ ?_)
    rw [Finset.erase_insert_of_ne (by rintro rfl; exact ha hk),
      Finset.prod_insert fun h ↦ ha (Finset.erase_subset _ _ h)]; ring

private theorem hasSum_pi_prod {n : ℕ} (f : Fin n → ℕ → ℝ) (a : Fin n → ℝ)
    (hf0 : ∀ j r, 0 ≤ f j r) (hf : ∀ j, HasSum (f j) (a j)) :
    HasSum (fun m : Fin n → ℕ ↦ ∏ j : Fin n, f j (m j)) (∏ j : Fin n, a j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n + 1) ↦ ℕ)
    refine (e.hasSum_iff (f := fun m : Fin (n + 1) → ℕ ↦ ∏ j : Fin (n + 1), f j (m j))
      (a := ∏ j : Fin (n + 1), a j)).mp ?_
    have hfun : ((fun m : Fin (n + 1) → ℕ ↦ ∏ j : Fin (n + 1), f j (m j)) ∘ ⇑e) =
        fun x : ℕ × (Fin n → ℕ) ↦ f 0 x.1 * ∏ j : Fin n, f j.succ (x.2 j) := by
      funext x; simp [e, Fin.prod_univ_succ]
    rw [hfun, Fin.prod_univ_succ]
    have ih' := ih (fun j ↦ f j.succ) (fun j ↦ a j.succ) (fun j ↦ hf0 j.succ) (fun j ↦ hf j.succ)
    have hs := Summable.mul_of_nonneg (hf 0).summable ih'.summable (hf0 0)
      fun y ↦ Finset.prod_nonneg fun j _ ↦ hf0 j.succ (y j)
    exact (hf 0).mul ih' hs

private theorem hasSum_negMulLog_extendedThermalFockProb {s : EReal} (hs : (0 : EReal) < s) :
    HasSum (fun r : ℕ ↦ Real.negMulLog (extendedThermalFockProb s r))
      (if s = ⊤ then 0
      else Real.binEntropy (Real.exp (-s.toReal)) / (1 - Real.exp (-s.toReal))) := by
  by_cases hs_top : s = ⊤
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hs_top).elim]
    exact hasSum_zero.congr_fun fun r ↦ by
      rw [hs_top, extendedThermalFockProb_top, vacuumFockProb_def]
      split_ifs <;> simp [Real.negMulLog_def]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hs_top h).elim]
    have hcongr : (fun r : ℕ ↦ Real.negMulLog (extendedThermalFockProb s r)) =
        fun r : ℕ ↦ Real.negMulLog (thermalFockProb s.toReal r) := funext fun r ↦ by
      conv_lhs => rw [← EReal.coe_toReal hs_top hs.ne_bot, extendedThermalFockProb_coe]
    exact hcongr ▸ hasSum_negMulLog_thermalFockProb (EReal.toReal_pos hs hs_top)

private theorem hasSum_negMulLog_prodThermalFockProb {s : Fin n → EReal}
    (hs : ∀ k : Fin n, (0 : EReal) < s k) :
    HasSum (fun m : Fin n → ℕ ↦ Real.negMulLog (prodThermalFockProb s m))
      (extendedGaussianVonNeumannEntropy s) := by
  let S_k : Fin n → ℝ := fun k ↦ if s k = ⊤ then 0
    else Real.binEntropy (Real.exp (-(s k).toReal)) / (1 - Real.exp (-(s k).toReal))
  have hterm (k : Fin n) :
      HasSum (fun m : Fin n → ℕ ↦ Real.negMulLog (extendedThermalFockProb (s k) (m k)) *
        ∏ j ∈ Finset.univ.erase k, extendedThermalFockProb (s j) (m j)) (S_k k) := by
    let f : Fin n → ℕ → ℝ := fun j r ↦ if j = k
      then Real.negMulLog (extendedThermalFockProb (s k) r) else extendedThermalFockProb (s j) r
    let a : Fin n → ℝ := fun j ↦ if j = k then S_k k else 1
    have hf0 (j : Fin n) (r : ℕ) : 0 ≤ f j r := by
      dsimp only [f]; split_ifs
      · exact Real.negMulLog_nonneg (extendedThermalFockProb_nonneg (hs k) r) (le_hasSum
          (hasSum_extendedThermalFockProb (hs k)) r fun i _ ↦
            extendedThermalFockProb_nonneg (hs k) i)
      · exact extendedThermalFockProb_nonneg (hs j) r
    have hfa (j : Fin n) : HasSum (f j) (a j) := by
      dsimp only [f, a]; split_ifs
      exacts [hasSum_negMulLog_extendedThermalFockProb (hs k),
        hasSum_extendedThermalFockProb (hs j)]
    have hprod_m (m : Fin n → ℕ) : Real.negMulLog (extendedThermalFockProb (s k) (m k)) *
        ∏ j ∈ Finset.univ.erase k, extendedThermalFockProb (s j) (m j) =
          ∏ j : Fin n, f j (m j) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ f j (m j)) (Finset.mem_univ k)]
      exact congrArg₂ (· * ·) (by simp [f])
        (Finset.prod_congr rfl fun j hj ↦ by simp [f, (Finset.mem_erase.mp hj).1])
    have hprod_a : (∏ j : Fin n, a j) = S_k k := by
      rw [← Finset.mul_prod_erase Finset.univ a (Finset.mem_univ k)]
      simp [a, Finset.prod_eq_one fun j hj ↦
        ite_eq_right_iff.mpr fun h ↦ ((Finset.mem_erase.mp hj).1 h).elim]
    exact (hprod_a ▸ hasSum_pi_prod f a hf0 hfa).congr_fun hprod_m
  have hsum := hasSum_sum fun k (_ : k ∈ Finset.univ) ↦ hterm k
  have hsum_ent : ∑ k : Fin n, S_k k = extendedGaussianVonNeumannEntropy s := by
    rw [extendedGaussianVonNeumannEntropy_def, Finset.sum_filter]
    exact Finset.sum_congr rfl fun k _ ↦ by
      by_cases htop : s k = ⊤ <;> simp [S_k, htop, lt_top_iff_ne_top.mpr]
  exact (hsum_ent ▸ hsum).congr_fun fun m ↦ by rw [prodThermalFockProb_def, negMulLog_finset_prod]

/-- **Section 4, Equation (4.6) finiteness**: every $n$-mode product thermal state
$\rho(\mathbf{s})$ ($0 < s_k \le \infty$) has finite von Neumann entropy. -/
theorem hasFiniteVonNeumannEntropy_prodThermalOp {s : Fin n → EReal}
    (hs : ∀ k : Fin n, (0 : EReal) < s k) : HasFiniteVonNeumannEntropy (prodThermalOp s) :=
  (hasFiniteVonNeumannEntropy_iff_summable_of_eigenbasis
    (isDensityOp_prodThermalOp hs).isSelfAdjoint (fockBasis n) (prodThermalFockProb_nonneg hs)
    (fun m ↦ le_hasSum (hasSum_prodThermalFockProb hs) m fun j _ ↦ prodThermalFockProb_nonneg hs j)
    (prodThermalOp_apply_fockBasis hs)).mpr (hasSum_negMulLog_prodThermalFockProb hs).summable

/-- **Section 4, Equation (4.6) (extended-real thermal parameters)**: the von Neumann entropy of
$\rho(\mathbf{s}) = \rho(s_1) \otimes \dots \otimes \rho(s_n)$ ($0 < s_k \le \infty$) equals
$\sum_{s_k < \infty} \frac{H(e^{-s_k})}{1 - e^{-s_k}}$. -/
theorem opVonNeumannEntropy_prodThermalOp {s : Fin n → EReal}
    (hs : ∀ k : Fin n, (0 : EReal) < s k) :
    opVonNeumannEntropy (prodThermalOp s) = extendedGaussianVonNeumannEntropy s := by
  have hsum := hasSum_negMulLog_prodThermalFockProb hs
  rw [opVonNeumannEntropy_eq_tsum_of_eigenbasis (isDensityOp_prodThermalOp hs).isSelfAdjoint
    (fockBasis n) (prodThermalFockProb_nonneg hs)
    (fun m ↦ le_hasSum (hasSum_prodThermalFockProb hs) m fun j _ ↦ prodThermalFockProb_nonneg hs j)
    (prodThermalOp_apply_fockBasis hs) hsum.summable, hsum.tsum_eq]

/-- Every $n$-mode quantum Gaussian density operator on `BosonFockSpace n` has finite
von Neumann entropy. -/
theorem hasFiniteVonNeumannEntropy_gaussianDensityOp (ρ : GaussianState n) :
    HasFiniteVonNeumannEntropy (gaussianDensityOp ρ) := by
  rcases exists_gaussianDensityOp_standardForm ρ with ⟨s, _, hs, _, _, hconj⟩
  rw [hconj, conjCLM_def]; exact (hasFiniteVonNeumannEntropy_unitary_conj _
    (prodThermalOp s)).mpr (hasFiniteVonNeumannEntropy_prodThermalOp hs)

/-- **Section 4, Equation (4.6) (extended standard form)**: the von Neumann entropy of an $n$-mode
Gaussian density operator with normal-mode parameters $s_1, \dots, s_n \in (0, \infty]$ equals
`extendedGaussianVonNeumannEntropy s`. -/
theorem opVonNeumannEntropy_gaussianDensityOp_extendedStandardForm (m : Fin n → ℂ)
    (L : Matrix.symplecticGroup (Fin n) ℝ) {s : Fin n → EReal}
    (hs : ∀ k : Fin n, (0 : EReal) < s k) :
    opVonNeumannEntropy (gaussianDensityOp (extendedStandardGaussianState m L s hs)) =
      extendedGaussianVonNeumannEntropy s := by
  rw [gaussianDensityOp_extendedStandardGaussianState, conjCLM_def, opVonNeumannEntropy_unitary_conj
    _ (isDensityOp_prodThermalOp hs), opVonNeumannEntropy_prodThermalOp hs]

/-- **Section 4, Equation (4.6) (finite-temperature standard form)**: the von Neumann entropy of
an $n$-mode Gaussian density operator with $0 < s_k < \infty$ equals
$\sum_{k=1}^n \frac{H(e^{-s_k})}{1 - e^{-s_k}}$. -/
theorem opVonNeumannEntropy_gaussianDensityOp_standardForm (m : Fin n → ℂ)
    (L : Matrix.symplecticGroup (Fin n) ℝ) {s : Fin n → ℝ} (hs : ∀ k : Fin n, 0 < s k) :
    opVonNeumannEntropy (gaussianDensityOp (standardGaussianState m L s hs)) =
      gaussianVonNeumannEntropy s := by
  rw [gaussianDensityOp_standardGaussianState, conjCLM_def, opVonNeumannEntropy_unitary_conj _
    (isDensityOp_prodThermalOp fun k ↦ EReal.coe_pos.mpr (hs k)),
    opVonNeumannEntropy_prodThermalOp fun k ↦ EReal.coe_pos.mpr (hs k),
    extendedGaussianVonNeumannEntropy_coe]

/-! ### 2. Operator Lemma 3 (Eq. 5.8–5.10) and pure-vacuum cross entropy -/

private theorem hasSum_mode1 {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    {f : (Fin 1 → ℕ) → α} {a : α} (h : HasSum f a) : HasSum (fun k : ℕ ↦ f (fun _ ↦ k)) a :=
  ((Equiv.funUnique (Fin 1) ℕ).symm.hasSum_iff.mpr h).congr_fun fun _ ↦ by congr 1

private theorem tsum_mode1 {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    (f : (Fin 1 → ℕ) → α) : (∑' m : Fin 1 → ℕ, f m) = ∑' k : ℕ, f (fun _ ↦ k) := by
  rw [← (Equiv.funUnique (Fin 1) ℕ).symm.tsum_eq]; congr 1

private theorem re_dotProduct_symplecticJ_neg_mean (m : Fin 1 → ℂ) :
    let v := (Matrix.symplecticJ 1).mulVec (toRealPhase (-m))
    dotProduct v v = Complex.normSq (m 0) := by
  intro v; have hv : v (Sum.inl 0) = -(m 0).im ∧ v (Sum.inr 0) = (m 0).re := by
    simp [v, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.symplecticJ_def, toRealPhase_neg]
  simp only [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one, hv.1, hv.2,
    Complex.normSq_apply]; ring

private theorem inv_smul_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) {c : ℝ} (hc : c ≠ 0) : (c • M)⁻¹ = c⁻¹ • M⁻¹ :=
  Matrix.inv_eq_right_inv (by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_inv_cancel₀ hc, one_smul, Matrix.mul_nonsing_inv M (Ne.isUnit hM.det_pos.ne')])

private theorem hasSum_re_diag_gaussian1 (ρ₁ : GaussianState 1) :
    HasSum (fun k : ℕ ↦ RCLike.re ⟪fockBasis 1 (fun _ ↦ k),
      gaussianDensityOp ρ₁ (fockBasis 1 (fun _ ↦ k))⟫_ℂ) 1 := by
  have hdiag := hasSum_re_diag (gaussianDensityOp_mem_traceClass ρ₁) (fockBasis 1)
  rw [(isDensityOp_gaussianDensityOp ρ₁).operatorTrace, RCLike.one_re] at hdiag
  exact hasSum_mode1 hdiag

/-- **Lemma 3 photon-number expectation (Eq. 5.9–5.10)** on `BosonFockSpace 1`: for every
1-mode Gaussian state $\rho_1 = \rho(m, T)$, $\sum_{k=0}^\infty k\langle k\vert\rho_1\vert k
\rangle = \frac{1}{2}(\mathrm{Tr}\,T + 2|m|^2 - 1)$. -/
theorem hasSum_photonNumber_gaussianDensityOp (ρ₁ : GaussianState 1) :
    HasSum (fun k : ℕ ↦ (k : ℝ) * RCLike.re
        ⟪fockBasis 1 (fun _ ↦ k), gaussianDensityOp ρ₁ (fockBasis 1 (fun _ ↦ k))⟫_ℂ)
      (expectedPhotonNumber (ρ₁.mean 0) ρ₁.cov) := by
  let q : ℕ → ℝ := fun k ↦
    RCLike.re ⟪fockBasis 1 (fun _ ↦ k), gaussianDensityOp ρ₁ (fockBasis 1 (fun _ ↦ k))⟫_ℂ
  have hq0 (k) : 0 ≤ q k := (isDensityOp_gaussianDensityOp ρ₁).isPositive.re_inner_nonneg_right _
  have hq_sum : HasSum q 1 := hasSum_re_diag_gaussian1 ρ₁
  let A : ℝ → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := fun h ↦ h • ρ₁.cov + (1 - h / 2) • 1
  let v : Fin 1 ⊕ Fin 1 → ℝ := (Matrix.symplecticJ 1).mulVec (toRealPhase (-ρ₁.mean))
  let D : ℝ → ℝ := fun h ↦ (A h).det; let Q : ℝ → ℝ := fun h ↦ dotProduct v ((A h)⁻¹.mulVec v)
  let G : ℝ → ℝ := fun h ↦ Real.exp (-h * Q h) / Real.sqrt (D h)
  have hA_posDef {h : ℝ} (hh : h ∈ Set.Ioo (0 : ℝ) 1) : (A h).PosDef :=
    (ρ₁.cov_isGaussian.posDef.smul hh.1).add (Matrix.PosDef.one.smul (by linarith [hh.2]))
  have hD_pos {h} (hh : h ∈ Set.Ioo (0 : ℝ) 1) : 0 < D h := (hA_posDef hh).det_pos
  have hQ_nonneg {h : ℝ} (hh : h ∈ Set.Ioo (0 : ℝ) 1) : 0 ≤ Q h :=
    (hA_posDef hh).inv.posSemidef.dotProduct_mulVec_nonneg v
  let a := ρ₁.cov (Sum.inl 0) (Sum.inl 0); let b := ρ₁.cov (Sum.inl 0) (Sum.inr 0)
  let c := ρ₁.cov (Sum.inr 0) (Sum.inr 0)
  have hsym : ρ₁.cov (Sum.inr 0) (Sum.inl 0) = b :=
    congrFun (congrFun ρ₁.cov_isGaussian.posDef.isHermitian (Sum.inl 0)) (Sum.inr 0)
  have htr : ρ₁.cov.trace = a + c := by simp [Matrix.trace, Fintype.sum_sum_type, a, c]
  let K : ℝ := 1 / 4 - (a + c) / 2 + a * c - b ^ 2; let e : Fin 1 ⊕ Fin 1 ≃ Fin 2 := finSumFinEquiv
  have hReidx (h : ℝ) :
      Matrix.reindex e e (A h) = !![h * a + (1 - h / 2), h * b; h * b, h * c + (1 - h / 2)] := by
    have h0 : e.symm 0 = Sum.inl 0 := rfl; have h1 : e.symm 1 = Sum.inr 0 := rfl
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, h0, h1, -mul_eq_mul_left_iff, hsym] <;> rfl
  have hD_formula (h : ℝ) : D h = 1 + h * (ρ₁.cov.trace - 1) + h ^ 2 * K := by
    rw [show D h = (Matrix.reindex e e (A h)).det from (Matrix.det_reindex_self e (A h)).symm,
      hReidx, Matrix.det_fin_two, htr]; dsimp only [K]; simp; ring
  have hgen {h : ℝ} (hh : h ∈ Set.Ioo (0 : ℝ) 1) :
      HasSum (fun k : ℕ ↦ (1 - h) ^ k * q k) (G h) := by
    let u := 1 - h; have hu0 : 0 < u := by linarith [hh.2]
    let r := -Real.log u; have hr : 0 < r := neg_pos.mpr (Real.log_neg hu0 (by linarith [hh.1]))
    have hexp_r : Real.exp (-r) = u := by rw [neg_neg, Real.exp_log hu0]
    have hdiag_eq : thermalOp (r : EReal) = fockDiagOp (fun m : Fin 1 → ℕ ↦ h * u ^ (m 0)) := by
      rw [thermalOp_def]; congr 1; funext m
      rw [extendedThermalFockProb_coe, thermalFockProb_def, hexp_r]; ring
    have hw_summ : Summable fun m : Fin 1 → ℕ ↦ |h * u ^ (m 0)| :=
      (summable_abs_extendedThermalFockProb_one (EReal.coe_pos.mpr hr)).congr fun m ↦ by
        rw [extendedThermalFockProb_coe, thermalFockProb_def, hexp_r]; dsimp only [u]; ring_nf
    have hre_sum : HasSum (fun k : ℕ ↦ h * (u ^ k * q k))
        (RCLike.re (gaussianDensityOp ρ₁ ∘L thermalOp (r : EReal)).operatorTrace) := by
      have hts := hasSum_operatorTrace_comp_fockDiagOp hw_summ (gaussianDensityOp ρ₁)
      rw [← hdiag_eq] at hts
      exact (hasSum_mode1 ((Complex.reCLM.hasSum hts).congr_fun fun m ↦ by
        rw [Complex.reCLM_apply, Complex.re_ofReal_mul])).congr_fun fun k ↦ by
          dsimp only [q]; simp [mul_assoc]
    have hG_eq :
        h⁻¹ * RCLike.re (gaussianDensityOp ρ₁ ∘L thermalOp (r : EReal)).operatorTrace = G h := by
      let σr : GaussianState 1 := ⟨0, extendedThermalDiag (fun _ ↦ (r : EReal)),
        isGaussianCovariance_extendedThermalDiag (fun _ ↦ EReal.coe_pos.mpr hr)⟩
      have hint := integral_star_opCharFun_mul_of_mem_traceClass
        (gaussianDensityOp_mem_traceClass ρ₁) (thermalOp_mem_traceClass (EReal.coe_pos.mpr hr))
      rw [(isDensityOp_gaussianDensityOp ρ₁).isSelfAdjoint.adjoint_eq] at hint
      have hchar : (gaussianDensityOp ρ₁ ∘L thermalOp (r : EReal)).operatorTrace =
          (1 / (Real.pi : ℂ) ^ 1) * ∫ z : Fin 1 ⊕ Fin 1 → ℝ,
            star (charFun ρ₁ (ofRealPhase z)) * charFun σr (ofRealPhase z) := by
        rw [← hint]; congr 2; ext z
        rw [opCharFun_gaussianDensityOp, opCharFun_thermalOp (EReal.coe_pos.mpr hr)]
      have hcoth : cothHalf r = (1 - h / 2) / h := by
        rw [cothHalf_def, hexp_r, show 1 - u = h by dsimp only [u]; ring,
          show 1 + u = 2 - h by dsimp only [u]; ring]; ring
      have hσr_cov : σr.cov = ((1 - h / 2) / h) • (1 : Matrix _ _ ℝ) := by
        dsimp only [σr]; rw [extendedThermalDiag_def]; ext (i | i) (j | j) <;> simp
          [Matrix.williamsonDiag_def, Fin.eq_zero i, Fin.eq_zero j, extendedCothHalf_coe, hcoth]
      have hcov_sum : ρ₁.cov + σr.cov = h⁻¹ • A h := by
        rw [hσr_cov]; dsimp only [A]; rw [smul_add, smul_smul, smul_smul,
          inv_mul_cancel₀ hh.1.ne', one_smul, div_eq_inv_mul]
      rw [hchar, integral_mul_charFun_gaussian ρ₁ σr, RCLike.re_to_complex, Complex.ofReal_re,
        show σr.mean - ρ₁.mean = -ρ₁.mean from zero_sub _, hcov_sum, Matrix.det_smul,
        Fintype.card_sum, Fintype.card_fin, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (inv_nonneg.mpr hh.1.le), inv_smul_matrix (hA_posDef hh)
        (inv_ne_zero hh.1.ne'), inv_inv, show dotProduct v ((h • (A h)⁻¹).mulVec v) = h * Q h by
          simp [Q, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]]
      dsimp only [G, D]; field_simp [hh.1.ne']
    rw [← hG_eq]
    exact (hre_sum.mul_left h⁻¹).congr_fun fun k ↦ by dsimp only [u]; field_simp [hh.1.ne']
  have hD_lim : Tendsto D (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous fun h : ℝ ↦ 1 + h * (ρ₁.cov.trace - 1) + h ^ 2 * K := by fun_prop
    convert (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr fun h ↦
      (hD_formula h).symm; ring
  have hQ_lim : Tendsto Q (𝓝[>] 0) (𝓝 (Complex.normSq (ρ₁.mean 0))) := by
    let adj : ℝ → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := fun h ↦
      Matrix.reindex e.symm e.symm !![h * c + (1 - h / 2), -(h * b); -(h * b), h * a + (1 - h / 2)]
    have hA_inv (h : ℝ) : (A h)⁻¹ = (D h)⁻¹ • adj h := by
      have hre : Matrix.reindex e e (A h).adjugate =
          !![h * c + (1 - h / 2), -(h * b); -(h * b), h * a + (1 - h / 2)] := by
        rw [← Matrix.adjugate_reindex, hReidx, Matrix.adjugate_fin_two]; simp
      rw [Matrix.inv_def, Ring.inverse_eq_inv]
      exact congrArg ((D h)⁻¹ • ·)
        (by simpa [adj] using congrArg (Matrix.reindex e.symm e.symm) hre)
    let p : ℝ → ℝ := fun h ↦
      v (Sum.inl 0) * ((h * c + (1 - h / 2)) * v (Sum.inl 0) - h * b * v (Sum.inr 0)) +
      v (Sum.inr 0) * (-h * b * v (Sum.inl 0) + (h * a + (1 - h / 2)) * v (Sum.inr 0))
    have hp_eq (h : ℝ) : dotProduct v ((adj h).mulVec v) = p h := by
      have h00 : (adj h) (Sum.inl 0) (Sum.inl 0) = h * c + (1 - h / 2) := rfl
      have h01 : (adj h) (Sum.inl 0) (Sum.inr 0) = -(h * b) := rfl
      have h10 : (adj h) (Sum.inr 0) (Sum.inl 0) = -(h * b) := rfl
      have h11 : (adj h) (Sum.inr 0) (Sum.inr 0) = h * a + (1 - h / 2) := rfl
      simp only [dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_one,
        h00, h01, h10, h11, p]; ring
    have hp_lim : Tendsto (fun h ↦ dotProduct v ((adj h).mulVec v)) (𝓝[>] 0)
        (𝓝 (dotProduct v v)) := by
      have hc : Continuous p := by fun_prop
      convert ((hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds).congr
        fun h ↦ (hp_eq h).symm using 2; simp [p, dotProduct, Fintype.sum_sum_type]
    have hfQ := (hD_lim.inv₀ one_ne_zero).mul hp_lim
    rw [inv_one, one_mul, re_dotProduct_symplecticJ_neg_mean] at hfQ
    exact hfQ.congr fun h ↦ by simp [Q, hA_inv h, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hG_deriv : Tendsto (fun h : ℝ ↦ (1 - G h) / h) (𝓝[>] 0)
      (𝓝 (expectedPhotonNumber (ρ₁.mean 0) ρ₁.cov)) := by
    let term1 := fun h ↦ (ρ₁.cov.trace - 1 + h * K) / (Real.sqrt (D h) * (Real.sqrt (D h) + 1))
    let term2 := fun h ↦ (Real.sqrt (D h))⁻¹ * ((1 - Real.exp (-h * Q h)) / h)
    have ht1 : Tendsto term1 (𝓝[>] 0) (𝓝 ((ρ₁.cov.trace - 1) / 2)) := Tendsto.div
      (by convert (by fun_prop : Continuous fun h : ℝ ↦ ρ₁.cov.trace - 1 + h * K
        ).continuousAt.tendsto.mono_left nhdsWithin_le_nhds; ring)
      (by convert hD_lim.sqrt.mul (hD_lim.sqrt.add tendsto_const_nhds); norm_num) two_ne_zero
    have ht2_exp : Tendsto (fun h : ℝ ↦ (1 - Real.exp (-h * Q h)) / h) (𝓝[>] 0)
        (𝓝 (Complex.normSq (ρ₁.mean 0))) := by
      have hden1 : Tendsto (fun h : ℝ ↦ 1 + h * Q h) (𝓝[>] 0) (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_id.mono_left nhdsWithin_le_nhds).mul hQ_lim)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (by simpa only [div_one] using hQ_lim.div hden1 one_ne_zero) hQ_lim ?_ ?_
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with h hh
        have hpos1 : 0 < 1 + h * Q h := by linarith [mul_nonneg hh.1.le (hQ_nonneg hh)]
        have hexp_neg : Real.exp (-h * Q h) ≤ (1 + h * Q h)⁻¹ := by
          rw [show -h * Q h = -(h * Q h) by ring, Real.exp_neg]
          exact inv_anti₀ hpos1 (by linarith [Real.add_one_le_exp (h * Q h)])
        rw [Pi.div_apply, div_le_div_iff₀ hpos1 hh.1]
        nlinarith [mul_le_mul_of_nonneg_right hexp_neg hpos1.le, inv_mul_cancel₀ hpos1.ne']
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with h hh
        rw [div_le_iff₀ hh.1]; linarith [Real.add_one_le_exp (-h * Q h)]
    have ht2 : Tendsto term2 (𝓝[>] 0) (𝓝 (Complex.normSq (ρ₁.mean 0))) := by
      convert (hD_lim.sqrt.inv₀ (by norm_num)).mul ht2_exp; norm_num
    have hev_eq : (fun h : ℝ ↦ term1 h + term2 h) =ᶠ[𝓝[>] 0] (fun h : ℝ ↦ (1 - G h) / h) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with h hh
      have hsqrt_pos : 0 < Real.sqrt (D h) := Real.sqrt_pos.mpr (hD_pos hh)
      have h1 : (1 - (Real.sqrt (D h))⁻¹) / h = term1 h := by
        dsimp only [term1]; field_simp [hh.1.ne', hsqrt_pos.ne',
          mul_ne_zero hsqrt_pos.ne' (by linarith : Real.sqrt (D h) + 1 ≠ 0)]
        nlinarith [Real.mul_self_sqrt (hD_pos hh).le, hD_formula h]
      dsimp only [term2, G]; rw [← h1]; field_simp [hh.1.ne', hsqrt_pos.ne']; ring
    have hsum_lim := ht1.add ht2
    rw [show (ρ₁.cov.trace - 1) / 2 + Complex.normSq (ρ₁.mean 0) = expectedPhotonNumber
      (ρ₁.mean 0) ρ₁.cov by rw [expectedPhotonNumber_def]; ring] at hsum_lim
    exact hsum_lim.congr' hev_eq
  let hm : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 2); let um : ℕ → ℝ := fun m ↦ 1 - hm m
  have hhm_Ioo (m : ℕ) : hm m ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩
  have hum_nn (m : ℕ) : 0 ≤ um m := by linarith [(hhm_Ioo m).2]
  have hum_mono : Monotone um := fun m₁ m₂ h ↦ by
    have hle : 1 / ((m₂ : ℝ) + 2) ≤ 1 / ((m₁ : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    dsimp only [um, hm]; linarith [hle]
  have hhm_lim : Tendsto hm atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
      Eventually.of_forall fun m ↦ (hhm_Ioo m).1⟩
  have hum_lim : Tendsto um atTop (𝓝 1) := by
    simpa [um] using tendsto_const_nhds.sub (hhm_lim.mono_right nhdsWithin_le_nhds)
  let F : ℕ → ℕ → ℝ≥0∞ := fun m k ↦ ENNReal.ofReal ((∑ j ∈ Finset.range k, um m ^ j) * q k)
  have hF_mono : Monotone F := fun m₁ m₂ h k ↦ ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (hum_nn m₁) (hum_mono h) j) (hq0 k))
  have hF_iSup (k : ℕ) : (⨆ m : ℕ, F m k) = ENNReal.ofReal ((k : ℝ) * q k) := by
    have hgeom : Tendsto (fun m : ℕ ↦ ∑ j ∈ Finset.range k, um m ^ j) atTop (𝓝 (k : ℝ)) := by
      induction k with
      | zero => simp
      | succ k ih => simpa [Finset.sum_range_succ] using ih.add (hum_lim.pow k)
    exact tendsto_nhds_unique (tendsto_atTop_iSup fun m₁ m₂ h ↦ hF_mono h k)
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hgeom.mul tendsto_const_nhds))
  have hF_sum (m : ℕ) : (∑' k : ℕ, F m k) = ENNReal.ofReal ((1 - G (hm m)) / hm m) := by
    have hhas : HasSum (fun k : ℕ ↦ (∑ j ∈ Finset.range k, um m ^ j) * q k)
        ((1 - G (hm m)) / hm m) := by
      rw [div_eq_inv_mul]
      refine ((hq_sum.sub (hgen (hhm_Ioo m))).mul_left (hm m)⁻¹).congr_fun fun k ↦ ?_
      rw [geom_sum_eq (by linarith [(hhm_Ioo m).1] : um m ≠ 1) k,
        show um m - 1 = -hm m by dsimp only [um]; ring]
      dsimp only [um]; field_simp [(hhm_Ioo m).1.ne']; ring
    have hnn (k : ℕ) : 0 ≤ (∑ j ∈ Finset.range k, um m ^ j) * q k :=
      mul_nonneg (Finset.sum_nonneg fun j _ ↦ pow_nonneg (hum_nn m) j) (hq0 k)
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hhas.summable, hhas.tsum_eq]
  have hswap : (∑' k : ℕ, ENNReal.ofReal ((k : ℝ) * q k)) =
      ENNReal.ofReal (expectedPhotonNumber (ρ₁.mean 0) ρ₁.cov) := by
    rw [tsum_congr fun k ↦ (hF_iSup k).symm, ← MeasureTheory.lintegral_count,
      MeasureTheory.lintegral_iSup (fun _ ↦ .of_discrete) hF_mono]
    simp_rw [MeasureTheory.lintegral_count, hF_sum]
    exact tendsto_nhds_unique (tendsto_atTop_iSup fun m₁ m₂ h ↦ by
      rw [← hF_sum m₁, ← hF_sum m₂]; exact tsum_le_tsum fun k ↦ hF_mono h k)
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hG_deriv.comp hhm_lim))
  have hkq_nn (k : ℕ) : 0 ≤ (k : ℝ) * q k := mul_nonneg (Nat.cast_nonneg k) (hq0 k)
  have hsumm : Summable fun k : ℕ ↦ (k : ℝ) * q k :=
    (NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp
      (hswap.symm ▸ ENNReal.ofReal_ne_top))).congr fun k ↦ Real.coe_toNNReal _ (hkq_nn k)
  exact ((ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hkq_nn) (expectedPhotonNumber_nonneg
    (ρ₁.mean 0) ρ₁.cov_isGaussian)).mp ((ENNReal.ofReal_tsum_of_nonneg hkq_nn hsumm).trans hswap)) ▸
    hsumm.hasSum

/-- **Lemma 3 operator cross-entropy (finite temperature, Eq. 5.8)** on
`BosonFockSpace 1`: for every 1-mode Gaussian state $\rho_1 = \rho(m, T)$ and thermal $\rho(t)$
($0 < t < \infty$), $S_{\mathrm{cross}}(\rho_1 \parallel \rho(t)) = -\log(1 - e^{-t}) +
\frac{t}{2}(\mathrm{Tr}\,T + 2|m|^2 - 1)$. -/
theorem opCrossEntropy_gaussianDensityOp_thermalOp_coe (ρ₁ : GaussianState 1)
    {t : ℝ} (ht : 0 < t) :
    opCrossEntropy (gaussianDensityOp ρ₁) (thermalOp (t : EReal)) =
      (-gaussianCrossLogThermal (ρ₁.mean 0) ρ₁.cov t : EReal) := by
  let ν : (Fin 1 → ℕ) → ℝ := fun m ↦ thermalFockProb t (m 0)
  rw [opCrossEntropy_eq_toEReal_tsum_of_pos_eigenbasis (isDensityOp_gaussianDensityOp ρ₁)
    (isDensityOp_thermalOp (EReal.coe_pos.mpr ht)).isSelfAdjoint (fockBasis 1)
    (fun m ↦ thermalFockProb_pos ht (m 0))
    (fun m ↦ le_hasSum (hasSum_thermalFockProb ht) (m 0) fun k _ ↦ thermalFockProb_nonneg ht k)
    (fun m ↦ by rw [thermalOp_apply_fockBasis (EReal.coe_pos.mpr ht) m,
      extendedThermalFockProb_coe]), tsum_mode1]
  let q : ℕ → ℝ := fun k ↦
    RCLike.re ⟪fockBasis 1 (fun _ ↦ k), gaussianDensityOp ρ₁ (fockBasis 1 (fun _ ↦ k))⟫_ℂ
  have hq0 (k) : 0 ≤ q k := (isDensityOp_gaussianDensityOp ρ₁).isPositive.re_inner_nonneg_right _
  have hcross := ((hasSum_mul_log_thermalFockProb (ρ₁.mean 0) ρ₁.cov ht
    (hasSum_re_diag_gaussian1 ρ₁) (hasSum_photonNumber_gaussianDensityOp ρ₁)).neg).congr_fun
      fun k ↦ (by ring : q k * -Real.log (thermalFockProb t k) =
        -(q k * Real.log (thermalFockProb t k)))
  have hterm_nn (k : ℕ) : 0 ≤ q k * -Real.log (thermalFockProb t k) := mul_nonneg (hq0 k)
    (neg_nonneg.mpr (Real.log_nonpos (thermalFockProb_nonneg ht k)
      (le_hasSum (hasSum_thermalFockProb ht) k fun j _ ↦ thermalFockProb_nonneg ht j)))
  rw [show (∑' k : ℕ, ENNReal.ofReal (RCLike.re ⟪fockBasis 1 (fun _ ↦ k),
      gaussianDensityOp ρ₁ (fockBasis 1 (fun _ ↦ k))⟫_ℂ * -Real.log (ν (fun _ ↦ k)))) =
    ENNReal.ofReal (-gaussianCrossLogThermal (ρ₁.mean 0) ρ₁.cov t) from by
      change ∑' k : ℕ, ENNReal.ofReal (q k * -Real.log (thermalFockProb t k)) = _
      rw [← ENNReal.ofReal_tsum_of_nonneg hterm_nn hcross.summable, hcross.tsum_eq],
    EReal.coe_ennreal_ofReal,
    max_eq_left (neg_gaussianCrossLogThermal_pos (ρ₁.mean 0) ρ₁.cov_isGaussian ht).le,
    EReal.coe_neg]

/-- A 1-mode Gaussian density operator equals the pure vacuum projector
$\vert\Omega\rangle\langle\Omega\vert$ if and only if $m = 0$ and $T = \frac{1}{2} I_2$. -/
theorem gaussianDensityOp_eq_rankOne_vacuumState_iff (ρ₁ : GaussianState 1) :
    gaussianDensityOp ρ₁ = rankOne ℂ (vacuumState 1) (vacuumState 1) ↔
      ρ₁.mean 0 = 0 ∧ ρ₁.cov = (1 / 2 : ℝ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) := by
  rw [← gaussianDensityOp_vacuumGaussianState 1, gaussianDensityOp_injective.eq_iff,
    GaussianState.ext_iff, vacuumGaussianState_mean, vacuumGaussianState_cov]
  exact ⟨fun ⟨hm, hcov⟩ ↦ ⟨congrFun hm 0, hcov⟩,
    fun ⟨hm0, hcov⟩ ↦ ⟨funext fun k ↦ Fin.eq_zero k ▸ hm0, hcov⟩⟩

/-- **Observation 3 (vacuum target, equal case)**: when $\rho_1$ is the 1-mode vacuum state
($m = 0$ and $T = \frac{1}{2}I_2$), $S_{\mathrm{cross}}(\rho_1 \parallel \rho(\infty)) = 0$. -/
theorem opCrossEntropy_gaussianDensityOp_thermalOp_top_of_eq {ρ₁ : GaussianState 1}
    (hm : ρ₁.mean 0 = 0)
    (hcov : ρ₁.cov = (1 / 2 : ℝ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)) :
    opCrossEntropy (gaussianDensityOp ρ₁) (thermalOp ⊤) = 0 := by
  have hvac := (gaussianDensityOp_eq_rankOne_vacuumState_iff ρ₁).mpr ⟨hm, hcov⟩
  have hsupp (m : Fin 1 → ℕ) (hm0 : vacuumFockProb (m 0) = 0) :
      RCLike.re ⟪fockBasis 1 m, gaussianDensityOp ρ₁ (fockBasis 1 m)⟫_ℂ = 0 := by
    rw [hvac, rankOne_apply, vacuumState_def, (fockBasis 1).orthonormal.inner_eq_zero
      fun h ↦ by simp [← h, vacuumFockProb_def] at hm0, zero_smul, inner_zero_right, map_zero]
  rw [opCrossEntropy_eq_toEReal_tsum_of_eigenbasis (isDensityOp_gaussianDensityOp ρ₁)
    (isDensityOp_thermalOp (by simp : (0 : EReal) < ⊤)).isSelfAdjoint (fockBasis 1)
    (fun m ↦ by rw [vacuumFockProb_def]; split_ifs <;> norm_num)
    (fun m ↦ by rw [vacuumFockProb_def]; split_ifs <;> norm_num)
    (fun m ↦ by rw [thermalOp_apply_fockBasis (by simp : (0 : EReal) < ⊤) m,
      extendedThermalFockProb_top]) hsupp]
  have hzero : (fun m : Fin 1 → ℕ ↦ ENNReal.ofReal (RCLike.re ⟪fockBasis 1 m,
      gaussianDensityOp ρ₁ (fockBasis 1 m)⟫_ℂ * -Real.log (vacuumFockProb (m 0)))) =
        fun _ ↦ 0 := funext fun m ↦ by
    by_cases hm0 : m 0 = 0
    · simp [vacuumFockProb_def, hm0]
    · simp [hsupp m (by simp [vacuumFockProb_def, hm0])]
  rw [hzero, tsum_zero]; rfl

private theorem eq_rankOne_of_re_inner_eq_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {ρ : H →L[ℂ] H} (hρ : IsDensityOp ρ)
    {ψ : H} (hψ : ‖ψ‖ = 1) (hre : RCLike.re ⟪ψ, ρ ψ⟫_ℂ = 1) : ρ = rankOne ℂ ψ ψ := by
  classical
  rcases exists_eigenbasis_of_isDensityOp hρ with ⟨s, b, lam, hlam0, hlam1, hlam_sum, hev⟩
  have hinner_ρ (i : ↑s) (x : H) : ⟪b i, ρ x⟫_ℂ = (lam i : ℂ) * ⟪b i, x⟫_ℂ := by
    change ⟪b i, (ρ : H →ₗ[ℂ] H) x⟫_ℂ = _
    rw [← (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hρ.isSelfAdjoint) (b i) x]
    change ⟪ρ (b i), x⟫_ℂ = _; rw [hev i, inner_smul_left, Complex.conj_ofReal]
  have hparseval : HasSum (fun i : ↑s ↦ Complex.normSq ⟪b i, ψ⟫_ℂ) 1 := by
    have h := Complex.reCLM.hasSum (b.hasSum_inner_mul_inner ψ ψ)
    rw [show ⟪ψ, ψ⟫_ℂ = 1 by rw [inner_self_eq_norm_sq_to_K, hψ]; simp,
      Complex.reCLM_apply, Complex.one_re] at h
    exact h.congr_fun fun i ↦ by rw [Complex.reCLM_apply, ← inner_conj_symm (b i) ψ,
      Complex.mul_conj, Complex.ofReal_re, ← Complex.normSq_conj ⟪ψ, b i⟫_ℂ, inner_conj_symm]
  have hsum_lam_ψ : HasSum (fun i : ↑s ↦ lam i * Complex.normSq ⟪b i, ψ⟫_ℂ) 1 := by
    have h := Complex.reCLM.hasSum (b.hasSum_inner_mul_inner ψ (ρ ψ))
    rw [Complex.reCLM_apply, show (⟪ψ, ρ ψ⟫_ℂ).re = 1 from hre] at h
    exact h.congr_fun fun i ↦ by rw [Complex.reCLM_apply, hinner_ρ i ψ, mul_left_comm,
      ← inner_conj_symm (b i) ψ, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re,
      ← Complex.normSq_conj ⟪ψ, b i⟫_ℂ, inner_conj_symm]
  have hdiff0 : (fun i : ↑s ↦ (1 - lam i) * Complex.normSq ⟪b i, ψ⟫_ℂ) = 0 :=
    (hasSum_zero_iff_of_nonneg fun i ↦ mul_nonneg (sub_nonneg.mpr (hlam1 i))
      (Complex.normSq_nonneg _)).mp (by simpa [sub_mul, sub_self] using hparseval.sub hsum_lam_ψ)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ↑s, ⟪b i₀, ψ⟫_ℂ ≠ 0 := by
    by_contra hnone; push Not at hnone
    have hz : (fun i : ↑s ↦ Complex.normSq ⟪b i, ψ⟫_ℂ) = 0 := funext fun i ↦ by simp [hnone i]
    exact one_ne_zero (hparseval.unique (hz ▸ hasSum_zero))
  have hlam_i₀ : lam i₀ = 1 := by
    have hmul := congrFun hdiff0 i₀
    simp only [Pi.zero_apply, mul_eq_zero, Complex.normSq_eq_zero, hi₀, or_false] at hmul; linarith
  have hlam_zero : ∀ i : ↑s, i ≠ i₀ → lam i = 0 := fun i hi ↦ by
    have hle := sum_le_hasSum ({i₀, i} : Finset ↑s) (fun j _ ↦ hlam0 j) hlam_sum
    rw [Finset.sum_pair fun h ↦ hi h.symm, hlam_i₀] at hle; linarith [hlam0 i]
  have hnsq1 : Complex.normSq ⟪b i₀, ψ⟫_ℂ = 1 :=
    (hasSum_ite_eq i₀ _).unique (hsum_lam_ψ.congr_fun fun j ↦ by
      by_cases hj : j = i₀
      · subst hj; simp [hlam_i₀]
      · simp [hj, hlam_zero j hj])
  have hbi_self (i : ↑s) : ⟪b i, b i⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one i]; simp
  have hψ_repr : ψ = ⟪b i₀, ψ⟫_ℂ • b i₀ := by
    apply b.repr.injective; ext i
    rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, inner_smul_right]
    by_cases hi : i = i₀
    · subst hi; rw [hbi_self, mul_one]
    · have hle := sum_le_hasSum ({i₀, i} : Finset ↑s) (fun j _ ↦ Complex.normSq_nonneg _) hparseval
      rw [Finset.sum_pair fun h ↦ hi h.symm, hnsq1] at hle
      rw [Complex.normSq_eq_zero.mp (le_antisymm (by linarith) (Complex.normSq_nonneg ⟪b i, ψ⟫_ℂ)),
        b.orthonormal.inner_eq_zero hi, mul_zero]
  ext x; apply b.repr.injective; ext i
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, hinner_ρ i x, rankOne_apply,
    hψ_repr]; simp only [inner_smul_right, inner_smul_left]
  by_cases hi : i = i₀
  · subst hi; rw [hlam_i₀, Complex.ofReal_one, one_mul, hbi_self, mul_one, mul_assoc,
      mul_comm ⟪b i, x⟫_ℂ, ← mul_assoc, mul_comm ((starRingEnd ℂ) ⟪b i, ψ⟫_ℂ), Complex.mul_conj,
      hnsq1, Complex.ofReal_one, one_mul]
  · rw [hlam_zero i hi, Complex.ofReal_zero, zero_mul, b.orthonormal.inner_eq_zero hi,
      mul_zero, mul_zero]

/-- **Lemma 1 + Observation 3 (vacuum target, unequal case)**: if $\rho_1$ is not the vacuum
state ($m \neq 0$ or $T \neq \frac{1}{2}I_2$), then
$S_{\mathrm{cross}}(\rho_1 \parallel \rho(\infty)) = \infty$ (`⊤ : EReal`). -/
theorem opCrossEntropy_gaussianDensityOp_thermalOp_top_of_ne {ρ₁ : GaussianState 1}
    (hne : ρ₁.mean 0 ≠ 0 ∨
      ρ₁.cov ≠ (1 / 2 : ℝ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)) :
    opCrossEntropy (gaussianDensityOp ρ₁) (thermalOp ⊤) = ⊤ := by
  rw [thermalOp_top_eq_rankOne_vacuumState]
  have hvac_norm : ‖vacuumState 1‖ = 1 := by
    rw [vacuumState_def]; exact (fockBasis 1).orthonormal.norm_eq_one 0
  have hre_le : RCLike.re ⟪vacuumState 1, gaussianDensityOp ρ₁ (vacuumState 1)⟫_ℂ ≤ 1 := by
    have h0 := le_hasSum (hasSum_re_diag_gaussian1 ρ₁) 0
      fun m _ ↦ (isDensityOp_gaussianDensityOp ρ₁).isPositive.re_inner_nonneg_right _
    rwa [vacuumState_def]
  rcases lt_or_eq_of_le hre_le with hlt | heq
  · exact opCrossEntropy_rankOne_eq_top (isDensityOp_gaussianDensityOp ρ₁) hvac_norm hlt
  · exfalso
    have hiff := (gaussianDensityOp_eq_rankOne_vacuumState_iff ρ₁).mp
      (eq_rankOne_of_re_inner_eq_one (isDensityOp_gaussianDensityOp ρ₁) hvac_norm heq)
    rcases hne with hm | hcov <;> [exact hm hiff.1; exact hcov hiff.2]

/-! ### 3. Lemma 4 (Eq. 5.11–5.15), Observations 1–4, Eq. (5.16)–(5.22) -/

private theorem conjCLM_symm_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : H ≃ₗᵢ[ℂ] H) (A : H →L[ℂ] H) : conjCLM U (conjCLM U.symm A) = A := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  rw [conjCLM_apply, conjCLM_apply]
  simp only [LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.apply_symm_apply]

/-- **Lemma 4 operator disentanglement (Eq. 5.12–5.15)**: conjugating by the
unitary symmetry $U = W(\pmb{\ell})\Gamma(L)$ reduces $S(\rho \parallel \sigma)$ to
$S(\rho' \parallel \rho(t_1) \otimes \dots \otimes \rho(t_n))$ where
$\rho' = \mathrm{disentangleGaussian}\,\pmb{\ell}\,L\,\rho$. -/
theorem opRelativeEntropy_gaussianDensityOp_disentangle (ℓ : Fin n → ℂ)
    (L : Matrix.symplecticGroup (Fin n) ℝ) (ρ : GaussianState n) {t : Fin n → EReal}
    (ht : ∀ k : Fin n, (0 : EReal) < t k) :
    opRelativeEntropy (gaussianDensityOp ρ)
        (gaussianDensityOp (extendedStandardGaussianState ℓ L t ht)) =
      opRelativeEntropy (gaussianDensityOp (disentangleGaussian ℓ L ρ)) (prodThermalOp t) := by
  let U := (metaplecticUnitary L.1).trans (weylUnitary ℓ)
  have hconj_symm :
      conjCLM U (gaussianDensityOp (disentangleGaussian ℓ L ρ)) = gaussianDensityOp ρ := by
    rw [← conjCLM_disentangle_gaussianDensityOp ℓ L ρ, conjCLM_symm_apply]
  rw [gaussianDensityOp_extendedStandardGaussianState, ← hconj_symm, conjCLM_def, conjCLM_def,
    opRelativeEntropy_unitary_conj U (gaussianDensityOp (disentangleGaussian ℓ L ρ))
      (prodThermalOp t)]

/-- **Observation 1 operator marginal**: the $k$-th 1-mode partial-trace marginal of $\rho'$ is
`gaussianDensityOp (marginalGaussianState ρ' k)`. -/
theorem modeMarginalOp_gaussianDensityOp (ρ' : GaussianState n) (k : Fin n) :
    modeMarginalOp k (gaussianDensityOp ρ') = gaussianDensityOp (marginalGaussianState ρ' k) := by
  refine eq_gaussianDensityOp_of_opCharFun_eq
    (modeMarginalOp_mem_traceClass k (gaussianDensityOp_mem_traceClass ρ')) fun u ↦ ?_
  rw [opCharFun_modeMarginalOp k (gaussianDensityOp_mem_traceClass ρ') u,
    opCharFun_gaussianDensityOp, charFun_marginalGaussianState]

private theorem ereal_coe_sum {ι : Type*} (S : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ S, f i : ℝ) : EReal) = ∑ i ∈ S, (f i : EReal) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

/-- **Observations 3 & 4, Equation (5.16)**: operator-level relative entropy
$S(\rho \parallel \sigma)$ of two $n$-mode Gaussian density operators on `BosonFockSpace n`
with extended-real Williamson normal-mode parameters $s_k, t_k \in (0, \infty]$. -/
theorem opRelativeEntropy_gaussianDensityOp_extendedStandardForm_eq
    (m₁ ℓ : Fin n → ℂ) (L₁ L : Matrix.symplecticGroup (Fin n) ℝ)
    {s t : Fin n → EReal} (hs : ∀ k : Fin n, (0 : EReal) < s k)
    (ht : ∀ k : Fin n, (0 : EReal) < t k) :
    opRelativeEntropy (gaussianDensityOp (extendedStandardGaussianState m₁ L₁ s hs))
        (gaussianDensityOp (extendedStandardGaussianState ℓ L t ht)) =
      extendedGaussianRelativeEntropy s t
        (disentangleGaussian ℓ L (extendedStandardGaussianState m₁ L₁ s hs)).mean
        (disentangleGaussian ℓ L (extendedStandardGaussianState m₁ L₁ s hs)).cov := by
  let ρ := extendedStandardGaussianState m₁ L₁ s hs; let ρ' := disentangleGaussian ℓ L ρ
  let U := (metaplecticUnitary L.1).trans (weylUnitary ℓ)
  have hρ'_op : gaussianDensityOp ρ' = conjCLM U.symm (gaussianDensityOp ρ) :=
    (conjCLM_disentangle_gaussianDensityOp ℓ L ρ).symm
  have hfin : HasFiniteVonNeumannEntropy (gaussianDensityOp ρ') := by
    rw [hρ'_op, conjCLM_def]
    exact (hasFiniteVonNeumannEntropy_unitary_conj _ (gaussianDensityOp ρ)).mpr
      (hasFiniteVonNeumannEntropy_gaussianDensityOp ρ)
  have hent : opVonNeumannEntropy (gaussianDensityOp ρ') = extendedGaussianVonNeumannEntropy s := by
    rw [hρ'_op, conjCLM_def, opVonNeumannEntropy_unitary_conj _ (isDensityOp_gaussianDensityOp ρ),
      opVonNeumannEntropy_gaussianDensityOp_extendedStandardForm m₁ L₁ hs]
  rw [opRelativeEntropy_gaussianDensityOp_disentangle ℓ L ρ ht, prodThermalOp_eq_modeProdOp ht,
    opRelativeEntropy_modeProdOp (isDensityOp_gaussianDensityOp ρ')
      (fun k ↦ isDensityOp_thermalOp (ht k)) hfin, hent]
  simp_rw [modeMarginalOp_gaussianDensityOp ρ']
  by_cases htop : ∃ k : Fin n, t k = ⊤ ∧ (ρ'.mean k ≠ 0 ∨
      marginalCov ρ'.cov k ≠ (1 / 2 : ℝ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ))
  · rw [extendedGaussianRelativeEntropy_eq_top_of_exists_top htop]
    rcases htop with ⟨k, htk, hne⟩
    have hcross_k :
        opCrossEntropy (gaussianDensityOp (marginalGaussianState ρ' k)) (thermalOp (t k)) = ⊤ := by
      rw [htk]; exact opCrossEntropy_gaussianDensityOp_thermalOp_top_of_ne
        (by simpa [marginalGaussianState_mean, marginalGaussianState_cov] using hne)
    have hsum_top : ∑ j : Fin n,
        opCrossEntropy (gaussianDensityOp (marginalGaussianState ρ' j)) (thermalOp (t j)) = ⊤ :=
      top_le_iff.mp (hcross_k ▸ Finset.single_le_sum (fun j _ ↦ opCrossEntropy_nonneg
        (isDensityOp_gaussianDensityOp (marginalGaussianState ρ' j))
        (isDensityOp_thermalOp (ht j))) (Finset.mem_univ k))
    rw [hsum_top, ← EReal.coe_neg, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
  · rw [extendedGaussianRelativeEntropy_def, ite_eq_right_iff.mpr fun h ↦ (htop h).elim]
    have hterm (k : Fin n) :
        opCrossEntropy (gaussianDensityOp (marginalGaussianState ρ' k)) (thermalOp (t k)) =
          if t k < ⊤ then ((-gaussianCrossLogThermal (ρ'.mean k) (marginalCov ρ'.cov k)
            (t k).toReal : ℝ) : EReal) else 0 := by
      by_cases htk : t k < ⊤
      · rw [ite_eq_left_iff.mpr fun h ↦ (h htk).elim]
        have hcoe : ((t k).toReal : EReal) = t k := EReal.coe_toReal htk.ne (ht k).ne_bot
        have heq := opCrossEntropy_gaussianDensityOp_thermalOp_coe (marginalGaussianState ρ' k)
          (EReal.toReal_pos (ht k) htk.ne)
        rw [hcoe, marginalGaussianState_mean, marginalGaussianState_cov] at heq; exact heq
      · rw [ite_eq_right_iff.mpr fun h ↦ (htk h).elim]
        have hteq : t k = ⊤ := top_le_iff.mp (not_lt.mp htk)
        have hnot : ¬(ρ'.mean k ≠ 0 ∨
            marginalCov ρ'.cov k ≠ (1 / 2 : ℝ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)) :=
          fun h ↦ htop ⟨k, hteq, h⟩
        push Not at hnot; rw [hteq]
        exact opCrossEntropy_gaussianDensityOp_thermalOp_top_of_eq
          (by simpa [marginalGaussianState_mean] using hnot.1)
          (by simpa [marginalGaussianState_cov] using hnot.2)
    simp_rw [hterm]
    rw [← Finset.sum_filter, ← ereal_coe_sum, ← EReal.coe_neg, ← EReal.coe_add]
    congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [gaussianCrossLogThermal_def]; ring

private theorem standardGaussianState_eq_extendedStandardGaussianState
    (m : Fin n → ℂ) (M : Matrix.symplecticGroup (Fin n) ℝ) {r : Fin n → ℝ}
    (hr : ∀ k : Fin n, 0 < r k) :
    standardGaussianState m M r hr = extendedStandardGaussianState m M (fun k ↦ (r k : EReal))
      (fun k ↦ EReal.coe_pos.mpr (hr k)) := by
  refine GaussianState.ext
    (by rw [standardGaussianState_mean, extendedStandardGaussianState_mean]) ?_
  rw [standardGaussianState_cov, extendedStandardGaussianState_cov]
  congr 2; ext (i | i) (j | j) <;>
    simp [extendedThermalDiag_def, Matrix.williamsonDiag_def, extendedCothHalf_coe] <;>
    by_cases hij : i = j <;> simp [hij]

/-- **Equation (5.17)**: operator-level relative entropy
$S(\rho \parallel \sigma)$ of two $n$-mode Gaussian density operators on `BosonFockSpace n`
with extended source inverse temperatures $0 < s_k \le \infty$ (including vacuum modes
$s_k = \infty$) and finite target inverse temperatures $0 < t_k < \infty$. -/
theorem opRelativeEntropy_gaussianDensityOp_standardForm_eq
    (m₁ ℓ : Fin n → ℂ) (L₁ L : Matrix.symplecticGroup (Fin n) ℝ)
    {s : Fin n → EReal} {t : Fin n → ℝ}
    (hs : ∀ k : Fin n, (0 : EReal) < s k) (ht : ∀ k : Fin n, 0 < t k) :
    opRelativeEntropy (gaussianDensityOp (extendedStandardGaussianState m₁ L₁ s hs))
        (gaussianDensityOp (standardGaussianState ℓ L t ht)) =
      (extendedSrcGaussianRelativeEntropy s t
        (disentangleGaussian ℓ L (extendedStandardGaussianState m₁ L₁ s hs)).mean
        (disentangleGaussian ℓ L
          (extendedStandardGaussianState m₁ L₁ s hs)).cov : EReal) := by
  rw [standardGaussianState_eq_extendedStandardGaussianState ℓ L ht,
    opRelativeEntropy_gaussianDensityOp_extendedStandardForm_eq m₁ ℓ L₁ L hs
      (fun k ↦ EReal.coe_pos.mpr (ht k)),
    extendedGaussianRelativeEntropy_coe_right]

/-- **Main Relative Entropy Decomposition (Equation 5.22 and Remark 1)** on
`BosonFockSpace n`: for $n$-mode Gaussian states with $0 < s_k \le \infty$ (including vacuum source
modes $s_k = \infty$) and finite target inverse temperatures $0 < t_k < \infty$,
$S(\rho \parallel \sigma)$ decomposes into its classical Bernoulli and quantum marginal parts. -/
theorem opRelativeEntropy_gaussianDensityOp_eq_classical_add_quantum
    (m₁ ℓ : Fin n → ℂ) (L₁ L : Matrix.symplecticGroup (Fin n) ℝ)
    {s : Fin n → EReal} {t : Fin n → ℝ}
    (hs : ∀ k : Fin n, (0 : EReal) < s k) (ht : ∀ k : Fin n, 0 < t k) :
    opRelativeEntropy (gaussianDensityOp (extendedStandardGaussianState m₁ L₁ s hs))
        (gaussianDensityOp (standardGaussianState ℓ L t ht)) =
      ((extendedSrcGaussianRelEntropyClassicalPart s t +
        extendedSrcGaussianRelEntropyQuantumPart s t
          (disentangleGaussian ℓ L (extendedStandardGaussianState m₁ L₁ s hs)).mean
          (disentangleGaussian ℓ L
            (extendedStandardGaussianState m₁ L₁ s hs)).cov : ℝ) : EReal) := by
  rw [opRelativeEntropy_gaussianDensityOp_standardForm_eq,
    extendedSrcGaussianRelativeEntropy_eq_classical_add_quantum hs]

/-- Finite-temperature specialization of **Equation (5.17)**: operator-level
relative entropy $S(\rho \parallel \sigma)$ for $0 < s_k, t_k < \infty$. -/
theorem opRelativeEntropy_gaussianDensityOp_finiteStandardForm_eq
    (m₁ ℓ : Fin n → ℂ) (L₁ L : Matrix.symplecticGroup (Fin n) ℝ)
    {s t : Fin n → ℝ} (hs : ∀ k : Fin n, 0 < s k) (ht : ∀ k : Fin n, 0 < t k) :
    opRelativeEntropy (gaussianDensityOp (standardGaussianState m₁ L₁ s hs))
        (gaussianDensityOp (standardGaussianState ℓ L t ht)) =
      (gaussianRelativeEntropy s t
        (disentangleGaussian ℓ L (standardGaussianState m₁ L₁ s hs)).mean
        (disentangleGaussian ℓ L (standardGaussianState m₁ L₁ s hs)).cov : EReal) := by
  rw [standardGaussianState_eq_extendedStandardGaussianState m₁ L₁ hs,
    opRelativeEntropy_gaussianDensityOp_standardForm_eq m₁ ℓ L₁ L
      (fun k ↦ EReal.coe_pos.mpr (hs k)) ht,
    extendedSrcGaussianRelativeEntropy_coe]

/-- Finite-temperature specialization of **Equation (5.22) and Remark 1** for
$0 < s_k, t_k < \infty$. -/
theorem opRelativeEntropy_gaussianDensityOp_finite_eq_classical_add_quantum
    (m₁ ℓ : Fin n → ℂ) (L₁ L : Matrix.symplecticGroup (Fin n) ℝ)
    {s t : Fin n → ℝ} (hs : ∀ k : Fin n, 0 < s k) (ht : ∀ k : Fin n, 0 < t k) :
    opRelativeEntropy (gaussianDensityOp (standardGaussianState m₁ L₁ s hs))
        (gaussianDensityOp (standardGaussianState ℓ L t ht)) =
      ((gaussianRelEntropyClassicalPart s t +
        gaussianRelEntropyQuantumPart s t
          (disentangleGaussian ℓ L (standardGaussianState m₁ L₁ s hs)).mean
          (disentangleGaussian ℓ L
            (standardGaussianState m₁ L₁ s hs)).cov : ℝ) : EReal) := by
  rw [opRelativeEntropy_gaussianDensityOp_finiteStandardForm_eq,
    gaussianRelativeEntropy_eq_classical_add_quantum hs]

/-- **Arbitrary-pair Gaussian relative entropy formula**: for any two $n$-mode quantum Gaussian
states $\rho, \sigma$, there exist monotone Williamson parameters $s, t : \mathrm{Fin}\,n \to
(0, \infty]$ of $\rho$ and $\sigma$ respectively and a disentangling symmetry $(\pmb{\ell}, L)$
of $\sigma$ giving Eq. (5.16). -/
theorem exists_opRelativeEntropy_gaussianDensityOp_eq (ρ σ : GaussianState n) :
    ∃ (s t : Fin n → EReal) (hs : ∀ k : Fin n, (0 : EReal) < s k)
      (ht : ∀ k : Fin n, (0 : EReal) < t k)
      (ℓ : Fin n → ℂ) (L : Matrix.symplecticGroup (Fin n) ℝ),
      Monotone s ∧ Monotone t ∧
        (∃ L₁ : Matrix.symplecticGroup (Fin n) ℝ,
          ρ = extendedStandardGaussianState ρ.mean L₁ s hs) ∧
        σ = extendedStandardGaussianState ℓ L t ht ∧
        opRelativeEntropy (gaussianDensityOp ρ) (gaussianDensityOp σ) =
          extendedGaussianRelativeEntropy s t
            (disentangleGaussian ℓ L ρ).mean (disentangleGaussian ℓ L ρ).cov := by
  rcases exists_gaussianDensityOp_standardForm ρ with ⟨s, L₁, hs, hs_mono, hρ, _⟩
  rcases exists_gaussianDensityOp_standardForm σ with ⟨t, L, ht, ht_mono, hσ, _⟩
  refine ⟨s, t, hs, ht, σ.mean, L, hs_mono, ht_mono, ⟨L₁, hρ⟩, hσ, ?_⟩
  conv_lhs => rw [hρ, hσ]
  conv_rhs => rw [hρ]
  exact opRelativeEntropy_gaussianDensityOp_extendedStandardForm_eq ρ.mean σ.mean L₁ L hs ht

/-- **Non-vacuity sanity check**: there exist two genuinely coupled, displaced, non-uniform 2-mode
quantum Gaussian states $\rho, \sigma$ ($\rho$'s cross-mode covariance is nonzero,
$\mathbf{m}_1 \ne \mathbf{m}_2$, and $s_0 \ne s_1$) with finite von Neumann entropy and strictly
positive finite operator relative entropy $0 < S(\hat{\rho} \parallel \hat{\sigma}) < \infty$. -/
theorem exists_twoMode_entangled_opRelativeEntropy_pos :
    ∃ (ρ σ : GaussianState 2) (r : ℝ),
      ρ.cov (Sum.inl 0) (Sum.inr 1) ≠ 0 ∧ ρ.mean ≠ σ.mean ∧ 0 < r ∧
        HasFiniteVonNeumannEntropy (gaussianDensityOp ρ) ∧
        opRelativeEntropy (gaussianDensityOp ρ) (gaussianDensityOp σ) = (r : EReal) := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
  have hQ : Q.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  let L₁ : Matrix.symplecticGroup (Fin 2) ℝ :=
    ⟨Matrix.fromBlocks 1 0 Q 1, lowerShear_mem_symplecticGroup hQ⟩
  let s : Fin 2 → ℝ := ![1, 2]
  have hs : ∀ k : Fin 2, 0 < s k := fun k ↦ by fin_cases k <;> simp [s]
  let m₁ : Fin 2 → ℂ := ![1, Complex.I]
  let ρ : GaussianState 2 := standardGaussianState m₁ L₁ s hs
  let σ : GaussianState 2 := standardGaussianState 0 1 s hs
  have hL₁_inv : (L₁⁻¹ : Matrix.symplecticGroup (Fin 2) ℝ).1 =
      Matrix.fromBlocks 1 0 (-Q) 1 := by
    have hmul : (⟨Matrix.fromBlocks 1 0 (-Q) 1, lowerShear_mem_symplecticGroup hQ.neg⟩ :
        Matrix.symplecticGroup (Fin 2) ℝ) * L₁ = 1 := by
      ext (i | i) (j | j) <;> simp [L₁, Matrix.fromBlocks_multiply]
    have heq : (L₁⁻¹ : Matrix.symplecticGroup (Fin 2) ℝ) =
        ⟨Matrix.fromBlocks 1 0 (-Q) 1, lowerShear_mem_symplecticGroup hQ.neg⟩ := by
      apply mul_right_cancel (b := L₁); rw [inv_mul_cancel, hmul]
    exact congrArg Subtype.val heq
  have hL₁_inv_T : ((L₁⁻¹ : Matrix.symplecticGroup (Fin 2) ℝ).1)ᵀ =
      Matrix.fromBlocks 1 (-Q) 0 1 := by
    rw [hL₁_inv, Matrix.fromBlocks_transpose, transpose_one, transpose_zero, hQ.neg.eq]
  have hcov_mul : ρ.cov =
      Matrix.fromBlocks (thermalDiag0 s + (-Q) * thermalDiag0 s * (-Q)) ((-Q) * thermalDiag0 s)
        (thermalDiag0 s * (-Q)) (thermalDiag0 s) := by
    rw [standardGaussianState_cov, hL₁_inv_T, hL₁_inv, thermalDiag_def,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp
  have hc0 : 1 / 2 < cothHalf (s 0) := one_half_lt_cothHalf (hs 0)
  have hc1 : 1 / 2 < cothHalf (s 1) := one_half_lt_cothHalf (hs 1)
  have hcross : ρ.cov (Sum.inl 0) (Sum.inr 1) ≠ 0 := by
    rw [hcov_mul, Matrix.fromBlocks_apply₁₂, Matrix.mul_apply, Fin.sum_univ_two]
    simp [Q, thermalDiag0_def]; linarith
  have hmean : ρ.mean ≠ σ.mean := by
    intro h
    have h0 := congrFun h 0
    simp [ρ, σ, m₁] at h0
  let ρ' := disentangleGaussian 0 1 ρ
  have hρ'_mean : ρ'.mean = m₁ := by
    ext k; simp [ρ', ρ, disentangleGaussian_mean]
  have hρ'_cov : ρ'.cov = ρ.cov := by simp [ρ', disentangleGaussian_cov]
  have htr0 : (marginalCov ρ'.cov 0).trace = 2 * cothHalf (s 0) + cothHalf (s 1) := by
    rw [trace_marginalCov, hρ'_cov, hcov_mul]
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, Matrix.add_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply]
    simp [Q, thermalDiag0_def]; ring
  have htr1 : (marginalCov ρ'.cov 1).trace = 2 * cothHalf (s 1) + cothHalf (s 0) := by
    rw [trace_marginalCov, hρ'_cov, hcov_mul]
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, Matrix.add_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply]
    simp [Q, thermalDiag0_def]; ring
  have hm0 : Complex.normSq (ρ'.mean 0) = 1 := by simp [hρ'_mean, m₁]
  have hm1 : Complex.normSq (ρ'.mean 1) = 1 := by simp [hρ'_mean, m₁]
  have hr_pos : 0 < gaussianRelEntropyClassicalPart s s +
      gaussianRelEntropyQuantumPart s s ρ'.mean ρ'.cov := by
    rw [gaussianRelEntropyClassicalPart_def, gaussianRelEntropyQuantumPart_def,
      Fin.sum_univ_two, Fin.sum_univ_two, shannonBinRelEntropy_self, shannonBinRelEntropy_self,
      htr0, htr1, hm0, hm1]
    simp only [zero_div, add_zero, zero_add]
    have h0 : 0 < s 0 := hs 0
    have h1 : 0 < s 1 := hs 1
    nlinarith
  refine ⟨ρ, σ, gaussianRelEntropyClassicalPart s s +
    gaussianRelEntropyQuantumPart s s ρ'.mean ρ'.cov, hcross, hmean, hr_pos,
    hasFiniteVonNeumannEntropy_gaussianDensityOp ρ, ?_⟩
  exact opRelativeEntropy_gaussianDensityOp_finite_eq_classical_add_quantum m₁ 0 L₁ 1 hs hs

/-- **Boundary non-vacuity witness ($s_k = \infty$, $0 < t_k < \infty$)**: there exists a 2-mode
Gaussian state $\rho$ with one pure/vacuum normal mode ($s_1 = \infty$, $s_0 = 1$) and nonzero
cross-mode covariance, and a finite-temperature Gaussian target $\sigma$ ($0 < t_k < \infty$),
satisfying the classical + quantum decomposition of Eq. (5.22). -/
theorem exists_pureMode_gaussian_opRelativeEntropy_eq_classical_add_quantum :
    ∃ (m₁ ℓ : Fin 2 → ℂ) (L₁ L : Matrix.symplecticGroup (Fin 2) ℝ)
      (s : Fin 2 → EReal) (t : Fin 2 → ℝ)
      (hs : ∀ k : Fin 2, (0 : EReal) < s k) (ht : ∀ k : Fin 2, 0 < t k),
      s 1 = ⊤ ∧ s 0 < ⊤ ∧
        (extendedStandardGaussianState m₁ L₁ s hs).cov (Sum.inl 0) (Sum.inr 1) ≠ 0 ∧
        opRelativeEntropy (gaussianDensityOp (extendedStandardGaussianState m₁ L₁ s hs))
            (gaussianDensityOp (standardGaussianState ℓ L t ht)) =
          ((extendedSrcGaussianRelEntropyClassicalPart s t +
            extendedSrcGaussianRelEntropyQuantumPart s t
              (disentangleGaussian ℓ L (extendedStandardGaussianState m₁ L₁ s hs)).mean
              (disentangleGaussian ℓ L
                (extendedStandardGaussianState m₁ L₁ s hs)).cov : ℝ) : EReal) := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
  have hQ : Q.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  let L₁ : Matrix.symplecticGroup (Fin 2) ℝ :=
    ⟨Matrix.fromBlocks 1 0 Q 1, lowerShear_mem_symplecticGroup hQ⟩
  let s : Fin 2 → EReal := ![1, ⊤]
  let t : Fin 2 → ℝ := ![2, 3]
  have hs : ∀ k : Fin 2, (0 : EReal) < s k := fun k ↦ by fin_cases k <;> simp [s]
  have ht : ∀ k : Fin 2, 0 < t k := fun k ↦ by fin_cases k <;> simp [t]
  let m₁ : Fin 2 → ℂ := ![1, Complex.I]
  have hL₁_inv : (L₁⁻¹ : Matrix.symplecticGroup (Fin 2) ℝ).1 =
      Matrix.fromBlocks 1 0 (-Q) 1 := by
    have hmul : (⟨Matrix.fromBlocks 1 0 (-Q) 1, lowerShear_mem_symplecticGroup hQ.neg⟩ :
        Matrix.symplecticGroup (Fin 2) ℝ) * L₁ = 1 := by
      ext (i | i) (j | j) <;> simp [L₁, Matrix.fromBlocks_multiply]
    have heq : (L₁⁻¹ : Matrix.symplecticGroup (Fin 2) ℝ) =
        ⟨Matrix.fromBlocks 1 0 (-Q) 1, lowerShear_mem_symplecticGroup hQ.neg⟩ := by
      apply mul_right_cancel (b := L₁); rw [inv_mul_cancel, hmul]
    exact congrArg Subtype.val heq
  have hL₁_inv_T : ((L₁⁻¹ : Matrix.symplecticGroup (Fin 2) ℝ).1)ᵀ =
      Matrix.fromBlocks 1 (-Q) 0 1 := by
    rw [hL₁_inv, Matrix.fromBlocks_transpose, transpose_one, transpose_zero, hQ.neg.eq]
  have hdiag : extendedThermalDiag s = Matrix.fromBlocks
      (Matrix.diagonal (fun k ↦ extendedCothHalf (s k))) 0 0
      (Matrix.diagonal (fun k ↦ extendedCothHalf (s k))) := by
    ext (i | i) (j | j) <;>
      simp [extendedThermalDiag_def, Matrix.williamsonDiag_def]
  have hcross :
      (extendedStandardGaussianState m₁ L₁ s hs).cov (Sum.inl 0) (Sum.inr 1) ≠ 0 := by
    rw [extendedStandardGaussianState_cov, hL₁_inv_T, hL₁_inv, hdiag,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_apply₁₂]
    simp [Q, s, Matrix.vecMul_diagonal]
  refine ⟨m₁, 0, L₁, 1, s, t, hs, ht, rfl,
    by dsimp [s]; rw [← EReal.coe_one]; exact EReal.coe_lt_top 1, hcross,
    opRelativeEntropy_gaussianDensityOp_eq_classical_add_quantum m₁ 0 L₁ 1 hs ht⟩

end Papers.arxiv_2102_06708
