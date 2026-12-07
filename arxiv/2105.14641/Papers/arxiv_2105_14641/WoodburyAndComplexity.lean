module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Kumar, Mark F. Flanagan, Derrick
   Wing Kwan Ng, Le-Nam Tran, "On the Secrecy Rate under Statistical QoS Provisioning for
   RIS-Assisted MISO Wiretap Channel", arXiv:2105.14641 (v1), https://arxiv.org/abs/2105.14641.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2105_14641.Convergence
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Woodbury Pencil Decomposition, Complexity Analysis, and Non-Vacuity Witnesses

This module formalizes Section III.D (Efficient Implementation and Complexity Analysis, lines
573–617) and concrete non-vacuity verification of
`Draft_Vaibhav_v5.tex` (`arXiv:2105.14641v1`) under standard Lean
axioms.

## Main declarations

- `eveShiftedGram_inv_eq_woodbury`, `rayleighPencilMatrix_eq_woodbury_gram`,
  `rayleighPencilMatrix_eq_woodbury`, `exists_woodbury_pencil_omitted_term_counterexample`:
  rank-1 Woodbury inverse and pencil decomposition (Section III.D, lines 589–594), including the
  restored `-P\mathbf{Z}_e(\boldsymbol{\theta})/(1 + P\mathbf{z}_e\mathbf{z}_e^\dagger)` term
  and a counterexample to the literal line-593 formula without that term.
- `MulCounted`, `countedWoodburyPencil`, `countedBeamformerUpdate`, `countedQuadCoeffs`,
  `countedCoordUpdateParams`, `countedPhaseSweep`, `countedBcamStep`: multiplication-counted
  operational model of Algorithm 1's linear-algebraic and coordinate-wise arithmetic kernels
  (including explicit `\mathbf{z}_e`/`\mathbf{Z}_e` formation for the repaired Woodbury pencil),
  with exact functional correctness proofs (`*_val`) and extracted multiplication counts
  (`*_mulCount`).
- `wUpdateMulCount`, `phaseUpdateMulCount`, `phaseSweepMulCount`, `bcamIterMulCount`,
  `wUpdateMulCount_isBigO`, `phaseUpdateMulCount_isBigO`, `phaseSweepMulCount_isBigO`,
  `bcamIterMulCount_isBigO`: extracted complex multiplication counts and
  `\mathcal{O}(N^3 + N N_{\mathrm{ris}} + N_{\mathrm{ris}}^2)` per-iteration complexity bounds.
- `exists_nonVacuityWitness`, `exists_hasUniquePhaseCoordMax_witness`: concrete non-degenerate
  MISO-RIS witnesses (`N = 2`, `N_{\mathrm{ris}} = 2`, `P = 1`).

## Source correspondence

`Draft_Vaibhav_v5.tex`:
- Section III.D (lines 573–617): Woodbury pencil simplification and big-O multiplication counts.

## Formalization Notes

- Section III.D, line 593: the expansion of
  `(P\mathbf{Z}_e(\boldsymbol{\theta}) + \mathbf{I})^{-1}(P\mathbf{Z}_b(\boldsymbol{\theta}) +
  \mathbf{I})` omits the term
  `-\frac{P\mathbf{z}_e(\boldsymbol{\theta})^\dagger\mathbf{z}_e(\boldsymbol{\theta})}{1 +
  P\mathbf{z}_e(\boldsymbol{\theta})\mathbf{z}_e^\dagger(\boldsymbol{\theta})}` arising from
  multiplying the rank-1 Woodbury correction in line 589 against `\mathbf{I}`. Both the exact
  repaired identity (`rayleighPencilMatrix_eq_woodbury`) and a concrete counterexample to the
  unrepaired formula (`exists_woodbury_pencil_omitted_term_counterexample`) are proved below.
  Accordingly, `countedWoodburyPencil` and `wUpdateMulCount` explicitly include the
  `\mathbf{z}_e(\boldsymbol{\theta})` and `\mathbf{Z}_e(\boldsymbol{\theta})` formation costs
  required by the repaired Woodbury identity (remaining in `\mathcal{O}(N^3 + N N_{\mathrm{ris}})`).
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2105_14641

/-! ### Section III.D: Woodbury Pencil Simplification and Complexity Analysis -/

section ComplexityAndWoodbury

variable {N N_ris : ℕ}

private lemma effectiveRow_mul_conjTranspose_eq_smul (z : Fin N → ℂ) :
    effectiveRow z * (effectiveRow z)ᴴ =
      ((effectiveRow z * (effectiveRow z)ᴴ) 0 0) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp

private lemma effectiveRow_mul_conjTranspose_zero_re_nonneg (z : Fin N → ℂ) :
    0 ≤ ((effectiveRow z * (effectiveRow z)ᴴ) 0 0).re := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, effectiveRow_apply]
  rw [Complex.re_sum]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  change 0 ≤ (z j * starRingEnd ℂ (z j)).re
  rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith [mul_self_nonneg (z j).re, mul_self_nonneg (z j).im]

private lemma one_add_mul_effectiveRow_ne_zero {P : ℝ} (hP : 0 ≤ P) (z : Fin N → ℂ) :
    (1 : ℂ) + (P : ℂ) * (effectiveRow z * (effectiveRow z)ᴴ) 0 0 ≠ 0 := by
  intro h0
  have hre := congr_arg Complex.re h0
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.zero_re] at hre
  have hnn := effectiveRow_mul_conjTranspose_zero_re_nonneg z
  nlinarith

private lemma channelGramEve_mul_self (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ie_hat : Fin N_ris → ℂ) (h_ae_hat : Fin N → ℂ) (θ : Fin N_ris → ℂ) :
    channelGramEve H_ai h_ie_hat h_ae_hat θ * channelGramEve H_ai h_ie_hat h_ae_hat θ =
      ((effectiveRow (effectiveChannelEve H_ai h_ie_hat h_ae_hat θ) *
        (effectiveRow (effectiveChannelEve H_ai h_ie_hat h_ae_hat θ))ᴴ) 0 0) •
        channelGramEve H_ai h_ie_hat h_ae_hat θ := by
  set z_e := effectiveChannelEve H_ai h_ie_hat h_ae_hat θ
  rw [channelGramEve_def]
  calc ((effectiveRow z_e)ᴴ * effectiveRow z_e) * ((effectiveRow z_e)ᴴ * effectiveRow z_e)
      = (effectiveRow z_e)ᴴ * (effectiveRow z_e * (effectiveRow z_e)ᴴ) * effectiveRow z_e := by
          simp only [Matrix.mul_assoc]
    _ = (effectiveRow z_e)ᴴ *
          (((effectiveRow z_e * (effectiveRow z_e)ᴴ) 0 0) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) *
          effectiveRow z_e := by
          conv_lhs => rw [effectiveRow_mul_conjTranspose_eq_smul z_e]
    _ = ((effectiveRow z_e * (effectiveRow z_e)ᴴ) 0 0) •
          ((effectiveRow z_e)ᴴ * effectiveRow z_e) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]

/-- Rank-1 Woodbury matrix inverse identity
`(P\mathbf{Z}_e(\boldsymbol{\theta}) + \mathbf{I})^{-1} =
\mathbf{I} - \frac{P\mathbf{Z}_e(\boldsymbol{\theta})}
{1 + P\mathbf{z}_e(\boldsymbol{\theta})\mathbf{z}_e^\dagger(\boldsymbol{\theta})}`
(Section III.D, line 589). -/
theorem eveShiftedGram_inv_eq_woodbury (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ie_hat : Fin N_ris → ℂ) (h_ae_hat : Fin N → ℂ)
    {P : ℝ} (hP : 0 ≤ P) (θ : Fin N_ris → ℂ) :
    (eveShiftedGram H_ai h_ie_hat h_ae_hat P θ)⁻¹ =
      1 - ((P : ℂ) / (1 + (P : ℂ) *
        (effectiveRow (effectiveChannelEve H_ai h_ie_hat h_ae_hat θ) *
          (effectiveRow (effectiveChannelEve H_ai h_ie_hat h_ae_hat θ))ᴴ) 0 0)) •
        channelGramEve H_ai h_ie_hat h_ae_hat θ := by
  set z_e := effectiveChannelEve H_ai h_ie_hat h_ae_hat θ
  set Z_e := channelGramEve H_ai h_ie_hat h_ae_hat θ
  set s : ℂ := (effectiveRow z_e * (effectiveRow z_e)ᴴ) 0 0
  have hd : (1 : ℂ) + (P : ℂ) * s ≠ 0 := one_add_mul_effectiveRow_ne_zero hP z_e
  refine Matrix.inv_eq_right_inv ?_
  rw [eveShiftedGram_def, mul_sub, mul_one, add_mul, one_mul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, channelGramEve_mul_self]
  have hcombine :
      ((P : ℂ) • Z_e - (((P : ℂ) * ((P : ℂ) / (1 + (P : ℂ) * s))) • (s • Z_e) +
        ((P : ℂ) / (1 + (P : ℂ) * s)) • Z_e)) = 0 := by
    rw [smul_smul, ← add_smul, ← sub_smul]
    have hcoeff : (P : ℂ) - ((P : ℂ) * ((P : ℂ) / (1 + (P : ℂ) * s)) * s +
        (P : ℂ) / (1 + (P : ℂ) * s)) = 0 := by
      field_simp [hd]
      ring
    rw [hcoeff, zero_smul]
  calc ((P : ℂ) • Z_e + 1) -
        (((P : ℂ) * ((P : ℂ) / (1 + (P : ℂ) * s))) • (s • Z_e) +
          ((P : ℂ) / (1 + (P : ℂ) * s)) • Z_e)
      = 1 + ((P : ℂ) • Z_e - (((P : ℂ) * ((P : ℂ) / (1 + (P : ℂ) * s))) • (s • Z_e) +
          ((P : ℂ) / (1 + (P : ℂ) * s)) • Z_e)) := by
          abel
    _ = 1 := by rw [hcombine, add_zero]

/-- Exact Woodbury decomposition of the generalized Rayleigh pencil
`(P\mathbf{Z}_e(\boldsymbol{\theta}) + \mathbf{I})^{-1}
(P\mathbf{Z}_b(\boldsymbol{\theta}) + \mathbf{I})` in Gram-matrix form
(Section III.D, lines 591–594, with the omitted `-P\mathbf{Z}_e(\boldsymbol{\theta})` term
restored). -/
theorem rayleighPencilMatrix_eq_woodbury_gram (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    {P : ℝ} (hP : 0 ≤ P) (θ : Fin N_ris → ℂ) :
    rayleighPencilMatrix H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P θ =
      1 + (P : ℂ) • channelGramBob H_ai h_ib_hat h_ab_hat θ -
        ((1 + (P : ℂ) *
            (effectiveRow (effectiveChannelEve H_ai h_ie_hat h_ae_hat θ) *
              (effectiveRow (effectiveChannelEve H_ai h_ie_hat h_ae_hat θ))ᴴ) 0 0)⁻¹) •
          ((P : ℂ) • channelGramEve H_ai h_ie_hat h_ae_hat θ +
            (P : ℂ) ^ 2 • (channelGramEve H_ai h_ie_hat h_ae_hat θ *
              channelGramBob H_ai h_ib_hat h_ab_hat θ)) := by
  set Z_b := channelGramBob H_ai h_ib_hat h_ab_hat θ
  set Z_e := channelGramEve H_ai h_ie_hat h_ae_hat θ
  set d : ℂ := 1 + (P : ℂ) *
    (effectiveRow (effectiveChannelEve H_ai h_ie_hat h_ae_hat θ) *
      (effectiveRow (effectiveChannelEve H_ai h_ie_hat h_ae_hat θ))ᴴ) 0 0
  rw [rayleighPencilMatrix_def,
    eveShiftedGram_inv_eq_woodbury H_ai h_ie_hat h_ae_hat hP θ,
    bobShiftedGram_def, sub_mul, one_mul, mul_add, mul_one, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, smul_add, smul_smul, smul_smul]
  have hc1 : d⁻¹ * (P : ℂ) = (P : ℂ) / d := div_eq_inv_mul (P : ℂ) d |>.symm
  have hc2 : d⁻¹ * (P : ℂ) ^ 2 = (P : ℂ) / d * (P : ℂ) := by
    rw [div_eq_inv_mul]
    ring
  rw [hc1, hc2, add_comm (1 : Matrix (Fin N) (Fin N) ℂ) ((P : ℂ) • Z_b)]
  abel

/-- Factored scalar-inner-product Woodbury form of
`(P\mathbf{Z}_e(\boldsymbol{\theta}) + \mathbf{I})^{-1}
(P\mathbf{Z}_b(\boldsymbol{\theta}) + \mathbf{I})` isolating the `1 \times 1` scalars
`\mathbf{z}_e\mathbf{z}_e^\dagger` and `\mathbf{z}_e\mathbf{z}_b^\dagger`
(Section III.D, lines 593–598). -/
theorem rayleighPencilMatrix_eq_woodbury (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    {P : ℝ} (hP : 0 ≤ P) (θ : Fin N_ris → ℂ) :
    rayleighPencilMatrix H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P θ =
      1 + (P : ℂ) • channelGramBob H_ai h_ib_hat h_ab_hat θ -
        ((1 + (P : ℂ) *
            (effectiveRow (effectiveChannelEve H_ai h_ie_hat h_ae_hat θ) *
              (effectiveRow (effectiveChannelEve H_ai h_ie_hat h_ae_hat θ))ᴴ) 0 0)⁻¹) •
          ((P : ℂ) • channelGramEve H_ai h_ie_hat h_ae_hat θ +
            ((P : ℂ) ^ 2 *
              (effectiveRow (effectiveChannelEve H_ai h_ie_hat h_ae_hat θ) *
                (effectiveRow (effectiveChannelBob H_ai h_ib_hat h_ab_hat θ))ᴴ) 0 0) •
              ((effectiveRow (effectiveChannelEve H_ai h_ie_hat h_ae_hat θ))ᴴ *
                effectiveRow (effectiveChannelBob H_ai h_ib_hat h_ab_hat θ))) := by
  rw [rayleighPencilMatrix_eq_woodbury_gram H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat hP θ]
  congr 2
  set z_b := effectiveChannelBob H_ai h_ib_hat h_ab_hat θ
  set z_e := effectiveChannelEve H_ai h_ie_hat h_ae_hat θ
  have hprod : channelGramEve H_ai h_ie_hat h_ae_hat θ *
      channelGramBob H_ai h_ib_hat h_ab_hat θ =
      ((effectiveRow z_e * (effectiveRow z_b)ᴴ) 0 0) •
        ((effectiveRow z_e)ᴴ * effectiveRow z_b) := by
    rw [channelGramEve_def, channelGramBob_def]
    have h1x1 : effectiveRow z_e * (effectiveRow z_b)ᴴ =
        ((effectiveRow z_e * (effectiveRow z_b)ᴴ) 0 0) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      ext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp
    calc ((effectiveRow z_e)ᴴ * effectiveRow z_e) * ((effectiveRow z_b)ᴴ * effectiveRow z_b)
        = (effectiveRow z_e)ᴴ * (effectiveRow z_e * (effectiveRow z_b)ᴴ) * effectiveRow z_b := by
            simp only [Matrix.mul_assoc]
      _ = (effectiveRow z_e)ᴴ *
            (((effectiveRow z_e * (effectiveRow z_b)ᴴ) 0 0) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) *
            effectiveRow z_b := by
            conv_lhs => rw [h1x1]
      _ = ((effectiveRow z_e * (effectiveRow z_b)ᴴ) 0 0) •
            ((effectiveRow z_e)ᴴ * effectiveRow z_b) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  rw [hprod, smul_smul]

/-- Concrete counterexample (`N = 2`, `N_ris = 1`, `P = 1`) demonstrating that the literal
display in Section III.D, line 593—which omits
`-\frac{P\mathbf{Z}_e(\boldsymbol{\theta})}{1 +
P\mathbf{z}_e(\boldsymbol{\theta})\mathbf{z}_e^\dagger(\boldsymbol{\theta})}`—does not equal
`(P\mathbf{Z}_e(\boldsymbol{\theta}) + \mathbf{I})^{-1}
(P\mathbf{Z}_b(\boldsymbol{\theta}) + \mathbf{I})` even when `\mathbf{z}_b(\boldsymbol{\theta}) =
\mathbf{0}`. -/
theorem exists_woodbury_pencil_omitted_term_counterexample :
    ∃ (H_ai : Matrix (Fin 1) (Fin 2) ℂ) (h_ib_hat h_ie_hat : Fin 1 → ℂ)
      (h_ab_hat h_ae_hat : Fin 2 → ℂ) (P : ℝ) (θ : Fin 1 → ℂ),
      0 < P ∧ θ ∈ feasiblePhaseShifts 1 ∧
      rayleighPencilMatrix H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P θ ≠
        1 + (P : ℂ) • channelGramBob H_ai h_ib_hat h_ab_hat θ -
          ((P : ℂ) ^ 2 / (1 + (P : ℂ) *
            (effectiveRow (effectiveChannelEve H_ai h_ie_hat h_ae_hat θ) *
              (effectiveRow (effectiveChannelEve H_ai h_ie_hat h_ae_hat θ))ᴴ) 0 0)) •
            (channelGramEve H_ai h_ie_hat h_ae_hat θ *
              channelGramBob H_ai h_ib_hat h_ab_hat θ) := by
  refine ⟨0, 0, 0, 0, ![1, 0], 1, fun _ ↦ 1, zero_lt_one,
    mem_feasiblePhaseShifts_iff.mpr fun _ ↦ norm_one, ?_⟩
  intro heq
  have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) heq
  rw [rayleighPencilMatrix_eq_woodbury_gram _ _ _ _ _ zero_le_one] at h00
  have hzb : channelGramBob (0 : Matrix (Fin 1) (Fin 2) ℂ) 0 0 (fun _ ↦ 1) = 0 := by
    ext i j
    rw [channelGramBob_def]
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, effectiveRow_apply,
      effectiveChannelBob_apply]
  have hze00 : channelGramEve (0 : Matrix (Fin 1) (Fin 2) ℂ) 0 ![1, 0] (fun _ ↦ 1) 0 0 = 1 := by
    rw [channelGramEve_def]
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, effectiveRow_apply,
      effectiveChannelEve_apply]
  have hsee : (effectiveRow (effectiveChannelEve (0 : Matrix (Fin 1) (Fin 2) ℂ) 0 ![1, 0]
      (fun _ ↦ 1)) *
      (effectiveRow (effectiveChannelEve (0 : Matrix (Fin 1) (Fin 2) ℂ) 0 ![1, 0]
        (fun _ ↦ 1)))ᴴ) 0 0 = 1 := by
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, effectiveRow_apply,
      effectiveChannelEve_apply]
  rw [hzb, hsee] at h00
  simp only [smul_zero, Matrix.mul_zero, add_zero, Matrix.sub_apply,
    Matrix.one_apply_eq, Matrix.smul_apply, hze00, smul_eq_mul, mul_one, Complex.ofReal_one] at h00
  norm_num at h00

/-- A computation returning a value of type `α` paired with the exact count of scalar
arithmetic multiplications executed (`.1`, i.e., `mulCount`, and `.2`, i.e., computed value). -/
abbrev MulCounted (α : Type*) := ℕ × α

private def MulCounted.pure {α : Type*} (a : α) : MulCounted α := (0, a)

private def MulCounted.bind {α β : Type*} (x : MulCounted α) (f : α → MulCounted β) :
    MulCounted β :=
  let y := f x.2
  (x.1 + y.1, y.2)

private def countedMul (x y : ℂ) : MulCounted ℂ := (1, x * y)

private def countedRealMul (x y : ℝ) : MulCounted ℝ := (1, x * y)

private noncomputable def countedInv (x : ℂ) : MulCounted ℂ := (1, x⁻¹)

private noncomputable def countedNormSq (x : ℂ) : MulCounted ℝ := (1, ‖x‖ ^ 2)

private def countedDiagMulVecAux {m : ℕ} (d v : Fin m → ℂ) :
    (k : ℕ) → k ≤ m → MulCounted (Fin m → ℂ)
  | 0, _ => MulCounted.pure (fun _ ↦ 0)
  | k + 1, hk =>
    MulCounted.bind (countedDiagMulVecAux d v k (Nat.le_of_succ_le hk)) fun acc ↦
      MulCounted.bind (countedMul (d ⟨k, hk⟩) (v ⟨k, hk⟩)) fun prod ↦
        MulCounted.pure (Function.update acc ⟨k, hk⟩ prod)

private def countedDiagMulVec {m : ℕ} (d v : Fin m → ℂ) : MulCounted (Fin m → ℂ) :=
  countedDiagMulVecAux d v m le_rfl

private lemma countedDiagMulVecAux_mulCount {m : ℕ} (d v : Fin m → ℂ) :
    ∀ (k : ℕ) (hk : k ≤ m), (countedDiagMulVecAux d v k hk).1 = k
  | 0, _ => rfl
  | k + 1, hk => by
    simp [countedDiagMulVecAux, MulCounted.bind, MulCounted.pure, countedMul,
      countedDiagMulVecAux_mulCount d v k (Nat.le_of_succ_le hk)]

private lemma countedDiagMulVecAux_val {m : ℕ} (d v : Fin m → ℂ) :
    ∀ (k : ℕ) (hk : k ≤ m) (i : Fin m),
      (countedDiagMulVecAux d v k hk).2 i = if i.1 < k then d i * v i else 0
  | 0, _, i => by simp [countedDiagMulVecAux, MulCounted.pure]
  | k + 1, hk, i => by
    simp only [countedDiagMulVecAux, MulCounted.bind, MulCounted.pure, countedMul]
    by_cases hi : i = ⟨k, hk⟩
    · subst hi
      simp
    · have hne : i.1 ≠ k := fun h ↦ hi (Fin.ext h)
      rw [Function.update_of_ne hi,
        countedDiagMulVecAux_val d v k (Nat.le_of_succ_le hk) i]
      have hlt : i.1 < k + 1 ↔ i.1 < k := by omega
      simp [hlt]

private lemma countedDiagMulVec_mulCount {m : ℕ} (d v : Fin m → ℂ) :
    (countedDiagMulVec d v).1 = m :=
  countedDiagMulVecAux_mulCount d v m le_rfl

private lemma countedDiagMulVec_val {m : ℕ} (d v : Fin m → ℂ) :
    (countedDiagMulVec d v).2 = Matrix.diagonal d *ᵥ v := by
  ext i
  rw [countedDiagMulVec, countedDiagMulVecAux_val d v m le_rfl i]
  simp [i.isLt, Matrix.mulVec_diagonal]

private def countedDotAux {m : ℕ} (u v : Fin m → ℂ) :
    (k : ℕ) → k ≤ m → MulCounted ℂ
  | 0, _ => MulCounted.pure 0
  | k + 1, hk =>
    MulCounted.bind (countedDotAux u v k (Nat.le_of_succ_le hk)) fun acc ↦
      MulCounted.bind (countedMul (u ⟨k, hk⟩) (v ⟨k, hk⟩)) fun prod ↦
        MulCounted.pure (acc + prod)

private def countedDot {m : ℕ} (u v : Fin m → ℂ) : MulCounted ℂ :=
  countedDotAux u v m le_rfl

private lemma countedDotAux_mulCount {m : ℕ} (u v : Fin m → ℂ) :
    ∀ (k : ℕ) (hk : k ≤ m), (countedDotAux u v k hk).1 = k
  | 0, _ => rfl
  | k + 1, hk => by
    simp [countedDotAux, MulCounted.bind, MulCounted.pure, countedMul,
      countedDotAux_mulCount u v k (Nat.le_of_succ_le hk)]

private lemma countedDotAux_val {m : ℕ} (u v : Fin m → ℂ) :
    ∀ (k : ℕ) (hk : k ≤ m),
      (countedDotAux u v k hk).2 =
        ∑ i : Fin m, if i.1 < k then u i * v i else 0
  | 0, _ => by simp [countedDotAux, MulCounted.pure]
  | k + 1, hk => by
    simp only [countedDotAux, MulCounted.bind, MulCounted.pure, countedMul]
    rw [countedDotAux_val u v k (Nat.le_of_succ_le hk)]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨k, hk⟩ : Fin m))]
    have hk_term : (if (⟨k, hk⟩ : Fin m).1 < k then u ⟨k, hk⟩ * v ⟨k, hk⟩ else 0) = 0 := by
      simp
    rw [hk_term, zero_add, add_comm _ (u ⟨k, hk⟩ * v ⟨k, hk⟩)]
    rw [← Finset.add_sum_erase Finset.univ (fun i : Fin m ↦ if i.1 < k + 1 then u i * v i else 0)
      (Finset.mem_univ (⟨k, hk⟩ : Fin m))]
    simp only [lt_add_one, ↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : i.1 ≠ k := fun h ↦ Finset.ne_of_mem_erase hi (Fin.ext h)
    have hlt : i.1 < k + 1 ↔ i.1 < k := by omega
    simp [hlt]

private lemma countedDot_mulCount {m : ℕ} (u v : Fin m → ℂ) :
    (countedDot u v).1 = m :=
  countedDotAux_mulCount u v m le_rfl

private lemma countedDot_val {m : ℕ} (u v : Fin m → ℂ) :
    (countedDot u v).2 = u ⬝ᵥ v := by
  rw [countedDot, countedDotAux_val u v m le_rfl]
  simp [dotProduct]

private def countedVecMulMatAux {m n : ℕ} (v : Fin m → ℂ) (M : Matrix (Fin m) (Fin n) ℂ) :
    (k : ℕ) → k ≤ n → MulCounted (Fin n → ℂ)
  | 0, _ => MulCounted.pure (fun _ ↦ 0)
  | k + 1, hk =>
    MulCounted.bind (countedVecMulMatAux v M k (Nat.le_of_succ_le hk)) fun acc ↦
      MulCounted.bind (countedDot v (fun i ↦ M i ⟨k, hk⟩)) fun entry ↦
        MulCounted.pure (Function.update acc ⟨k, hk⟩ entry)

private def countedVecMulMat {m n : ℕ} (v : Fin m → ℂ) (M : Matrix (Fin m) (Fin n) ℂ) :
    MulCounted (Fin n → ℂ) :=
  countedVecMulMatAux v M n le_rfl

private lemma countedVecMulMatAux_mulCount {m n : ℕ} (v : Fin m → ℂ)
    (M : Matrix (Fin m) (Fin n) ℂ) :
    ∀ (k : ℕ) (hk : k ≤ n), (countedVecMulMatAux v M k hk).1 = k * m
  | 0, _ => by simp [countedVecMulMatAux, MulCounted.pure]
  | k + 1, hk => by
    simp only [countedVecMulMatAux, MulCounted.bind, MulCounted.pure, countedDot_mulCount,
      countedVecMulMatAux_mulCount v M k (Nat.le_of_succ_le hk)]
    ring

private lemma countedVecMulMatAux_val {m n : ℕ} (v : Fin m → ℂ)
    (M : Matrix (Fin m) (Fin n) ℂ) :
    ∀ (k : ℕ) (hk : k ≤ n) (j : Fin n),
      (countedVecMulMatAux v M k hk).2 j =
        if j.1 < k then v ⬝ᵥ (fun i ↦ M i j) else 0
  | 0, _, j => by simp [countedVecMulMatAux, MulCounted.pure]
  | k + 1, hk, j => by
    simp only [countedVecMulMatAux, MulCounted.bind, MulCounted.pure, countedDot_val]
    by_cases hj : j = ⟨k, hk⟩
    · subst hj
      simp
    · have hne : j.1 ≠ k := fun h ↦ hj (Fin.ext h)
      rw [Function.update_of_ne hj,
        countedVecMulMatAux_val v M k (Nat.le_of_succ_le hk) j]
      have hlt : j.1 < k + 1 ↔ j.1 < k := by omega
      simp [hlt]

private lemma countedVecMulMat_mulCount {m n : ℕ} (v : Fin m → ℂ) (M : Matrix (Fin m) (Fin n) ℂ) :
    (countedVecMulMat v M).1 = m * n := by
  rw [countedVecMulMat, countedVecMulMatAux_mulCount v M n le_rfl, mul_comm]

private lemma countedVecMulMat_val {m n : ℕ} (v : Fin m → ℂ) (M : Matrix (Fin m) (Fin n) ℂ) :
    (countedVecMulMat v M).2 = v ᵥ* M := by
  ext j
  rw [countedVecMulMat, countedVecMulMatAux_val v M n le_rfl j]
  simp [j.isLt]
  rfl

private def countedMatMulVecAux {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) (v : Fin n → ℂ) :
    (k : ℕ) → k ≤ m → MulCounted (Fin m → ℂ)
  | 0, _ => MulCounted.pure (fun _ ↦ 0)
  | k + 1, hk =>
    MulCounted.bind (countedMatMulVecAux M v k (Nat.le_of_succ_le hk)) fun acc ↦
      MulCounted.bind (countedDot (fun j ↦ M ⟨k, hk⟩ j) v) fun entry ↦
        MulCounted.pure (Function.update acc ⟨k, hk⟩ entry)

private def countedMatMulVec {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) (v : Fin n → ℂ) :
    MulCounted (Fin m → ℂ) :=
  countedMatMulVecAux M v m le_rfl

private lemma countedMatMulVecAux_mulCount {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ)
    (v : Fin n → ℂ) :
    ∀ (k : ℕ) (hk : k ≤ m), (countedMatMulVecAux M v k hk).1 = k * n
  | 0, _ => by simp [countedMatMulVecAux, MulCounted.pure]
  | k + 1, hk => by
    simp only [countedMatMulVecAux, MulCounted.bind, MulCounted.pure, countedDot_mulCount,
      countedMatMulVecAux_mulCount M v k (Nat.le_of_succ_le hk)]
    ring

private lemma countedMatMulVecAux_val {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) (v : Fin n → ℂ) :
    ∀ (k : ℕ) (hk : k ≤ m) (i : Fin m),
      (countedMatMulVecAux M v k hk).2 i =
        if i.1 < k then (fun j ↦ M i j) ⬝ᵥ v else 0
  | 0, _, i => by simp [countedMatMulVecAux, MulCounted.pure]
  | k + 1, hk, i => by
    simp only [countedMatMulVecAux, MulCounted.bind, MulCounted.pure, countedDot_val]
    by_cases hi : i = ⟨k, hk⟩
    · subst hi
      simp
    · have hne : i.1 ≠ k := fun h ↦ hi (Fin.ext h)
      rw [Function.update_of_ne hi,
        countedMatMulVecAux_val M v k (Nat.le_of_succ_le hk) i]
      have hlt : i.1 < k + 1 ↔ i.1 < k := by omega
      simp [hlt]

private lemma countedMatMulVec_mulCount {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) (v : Fin n → ℂ) :
    (countedMatMulVec M v).1 = m * n :=
  countedMatMulVecAux_mulCount M v m le_rfl

private lemma countedMatMulVec_val {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) (v : Fin n → ℂ) :
    (countedMatMulVec M v).2 = M *ᵥ v := by
  ext i
  rw [countedMatMulVec, countedMatMulVecAux_val M v m le_rfl i]
  simp [i.isLt]
  rfl

private def countedScaleVecAux {m : ℕ} (c : ℂ) (v : Fin m → ℂ) :
    (k : ℕ) → k ≤ m → MulCounted (Fin m → ℂ)
  | 0, _ => MulCounted.pure (fun _ ↦ 0)
  | k + 1, hk =>
    MulCounted.bind (countedScaleVecAux c v k (Nat.le_of_succ_le hk)) fun acc ↦
      MulCounted.bind (countedMul c (v ⟨k, hk⟩)) fun scaled ↦
        MulCounted.pure (Function.update acc ⟨k, hk⟩ scaled)

private def countedScaleVec {m : ℕ} (c : ℂ) (v : Fin m → ℂ) : MulCounted (Fin m → ℂ) :=
  countedScaleVecAux c v m le_rfl

private lemma countedScaleVecAux_mulCount {m : ℕ} (c : ℂ) (v : Fin m → ℂ) :
    ∀ (k : ℕ) (hk : k ≤ m), (countedScaleVecAux c v k hk).1 = k
  | 0, _ => rfl
  | k + 1, hk => by
    simp [countedScaleVecAux, MulCounted.bind, MulCounted.pure, countedMul,
      countedScaleVecAux_mulCount c v k (Nat.le_of_succ_le hk)]

private lemma countedScaleVecAux_val {m : ℕ} (c : ℂ) (v : Fin m → ℂ) :
    ∀ (k : ℕ) (hk : k ≤ m) (i : Fin m),
      (countedScaleVecAux c v k hk).2 i = if i.1 < k then c * v i else 0
  | 0, _, i => by simp [countedScaleVecAux, MulCounted.pure]
  | k + 1, hk, i => by
    simp only [countedScaleVecAux, MulCounted.bind, MulCounted.pure, countedMul]
    by_cases hi : i = ⟨k, hk⟩
    · subst hi
      simp
    · have hne : i.1 ≠ k := fun h ↦ hi (Fin.ext h)
      rw [Function.update_of_ne hi,
        countedScaleVecAux_val c v k (Nat.le_of_succ_le hk) i]
      have hlt : i.1 < k + 1 ↔ i.1 < k := by omega
      simp [hlt]

private lemma countedScaleVec_mulCount {m : ℕ} (c : ℂ) (v : Fin m → ℂ) :
    (countedScaleVec c v).1 = m :=
  countedScaleVecAux_mulCount c v m le_rfl

private lemma countedScaleVec_val {m : ℕ} (c : ℂ) (v : Fin m → ℂ) :
    (countedScaleVec c v).2 = c • v := by
  ext i
  rw [countedScaleVec, countedScaleVecAux_val c v m le_rfl i]
  simp [i.isLt]

private def countedOuterProductAux {n : ℕ} (u v : Fin n → ℂ) :
    (k : ℕ) → k ≤ n → MulCounted (Matrix (Fin n) (Fin n) ℂ)
  | 0, _ => MulCounted.pure 0
  | k + 1, hk =>
    MulCounted.bind (countedOuterProductAux u v k (Nat.le_of_succ_le hk)) fun acc ↦
      MulCounted.bind (countedScaleVec (u ⟨k, hk⟩) v) fun row ↦
        MulCounted.pure (Matrix.of fun r c ↦ if r = ⟨k, hk⟩ then row c else acc r c)

private def countedOuterProduct {n : ℕ} (u v : Fin n → ℂ) :
    MulCounted (Matrix (Fin n) (Fin n) ℂ) :=
  countedOuterProductAux u v n le_rfl

private lemma countedOuterProductAux_mulCount {n : ℕ} (u v : Fin n → ℂ) :
    ∀ (k : ℕ) (hk : k ≤ n), (countedOuterProductAux u v k hk).1 = k * n
  | 0, _ => by simp [countedOuterProductAux, MulCounted.pure]
  | k + 1, hk => by
    simp only [countedOuterProductAux, MulCounted.bind, MulCounted.pure, countedScaleVec_mulCount,
      countedOuterProductAux_mulCount u v k (Nat.le_of_succ_le hk)]
    ring

private lemma countedOuterProductAux_val {n : ℕ} (u v : Fin n → ℂ) :
    ∀ (k : ℕ) (hk : k ≤ n) (r c : Fin n),
      (countedOuterProductAux u v k hk).2 r c = if r.1 < k then u r * v c else 0
  | 0, _, r, c => by simp [countedOuterProductAux, MulCounted.pure]
  | k + 1, hk, r, c => by
    simp only [countedOuterProductAux, MulCounted.bind, MulCounted.pure, countedScaleVec_val,
      Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hr : r = ⟨k, hk⟩
    · subst hr
      simp
    · have hne : r.1 ≠ k := fun h ↦ hr (Fin.ext h)
      have hlt : r.1 < k + 1 ↔ r.1 < k := by omega
      simp [hr, countedOuterProductAux_val u v k (Nat.le_of_succ_le hk) r c, hlt]

private lemma countedOuterProduct_mulCount {n : ℕ} (u v : Fin n → ℂ) :
    (countedOuterProduct u v).1 = n ^ 2 := by
  rw [countedOuterProduct, countedOuterProductAux_mulCount u v n le_rfl, sq]

private lemma countedOuterProduct_val {n : ℕ} (u v : Fin n → ℂ) :
    (countedOuterProduct u v).2 = Matrix.vecMulVec u v := by
  ext r c
  rw [countedOuterProduct, countedOuterProductAux_val u v n le_rfl r c]
  simp [r.isLt]
  rfl

private def countedScaleMatAux {n : ℕ} (c : ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
    (k : ℕ) → k ≤ n → MulCounted (Matrix (Fin n) (Fin n) ℂ)
  | 0, _ => MulCounted.pure 0
  | k + 1, hk =>
    MulCounted.bind (countedScaleMatAux c M k (Nat.le_of_succ_le hk)) fun acc ↦
      MulCounted.bind (countedScaleVec c (fun j ↦ M ⟨k, hk⟩ j)) fun row ↦
        MulCounted.pure (Matrix.of fun r col ↦ if r = ⟨k, hk⟩ then row col else acc r col)

private def countedScaleMat {n : ℕ} (c : ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
    MulCounted (Matrix (Fin n) (Fin n) ℂ) :=
  countedScaleMatAux c M n le_rfl

private lemma countedScaleMatAux_mulCount {n : ℕ} (c : ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
    ∀ (k : ℕ) (hk : k ≤ n), (countedScaleMatAux c M k hk).1 = k * n
  | 0, _ => by simp [countedScaleMatAux, MulCounted.pure]
  | k + 1, hk => by
    simp only [countedScaleMatAux, MulCounted.bind, MulCounted.pure, countedScaleVec_mulCount,
      countedScaleMatAux_mulCount c M k (Nat.le_of_succ_le hk)]
    ring

private lemma countedScaleMatAux_val {n : ℕ} (c : ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
    ∀ (k : ℕ) (hk : k ≤ n) (r col : Fin n),
      (countedScaleMatAux c M k hk).2 r col = if r.1 < k then c * M r col else 0
  | 0, _, r, col => by simp [countedScaleMatAux, MulCounted.pure]
  | k + 1, hk, r, col => by
    simp only [countedScaleMatAux, MulCounted.bind, MulCounted.pure, countedScaleVec_val,
      Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hr : r = ⟨k, hk⟩
    · subst hr
      simp
    · have hne : r.1 ≠ k := fun h ↦ hr (Fin.ext h)
      have hlt : r.1 < k + 1 ↔ r.1 < k := by omega
      simp [hr, countedScaleMatAux_val c M k (Nat.le_of_succ_le hk) r col, hlt]

private lemma countedScaleMat_mulCount {n : ℕ} (c : ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
    (countedScaleMat c M).1 = n ^ 2 := by
  rw [countedScaleMat, countedScaleMatAux_mulCount c M n le_rfl, sq]

private lemma countedScaleMat_val {n : ℕ} (c : ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
    (countedScaleMat c M).2 = c • M := by
  ext r col
  rw [countedScaleMat, countedScaleMatAux_val c M n le_rfl r col]
  simp [r.isLt]

private def countedSumEraseMulAux {N_ris : ℕ} (u v : Fin N_ris → ℂ) (l : Fin N_ris) :
    (k : ℕ) → k ≤ N_ris → MulCounted ℂ
  | 0, _ => MulCounted.pure 0
  | k + 1, hk =>
    MulCounted.bind (countedSumEraseMulAux u v l k (Nat.le_of_succ_le hk)) fun acc ↦
      if (⟨k, hk⟩ : Fin N_ris) = l then
        MulCounted.pure acc
      else
        MulCounted.bind (countedMul (u ⟨k, hk⟩) (v ⟨k, hk⟩)) fun prod ↦
          MulCounted.pure (acc + prod)

private def countedSumEraseMul {N_ris : ℕ} (u v : Fin N_ris → ℂ) (l : Fin N_ris) : MulCounted ℂ :=
  countedSumEraseMulAux u v l N_ris le_rfl

private lemma countedSumEraseMulAux_mulCount {N_ris : ℕ} (u v : Fin N_ris → ℂ) (l : Fin N_ris) :
    ∀ (k : ℕ) (hk : k ≤ N_ris),
      (countedSumEraseMulAux u v l k hk).1 = if l.1 < k then k - 1 else k
  | 0, _ => by simp [countedSumEraseMulAux, MulCounted.pure]
  | k + 1, hk => by
    simp only [countedSumEraseMulAux, MulCounted.bind, MulCounted.pure]
    by_cases hkl : (⟨k, hk⟩ : Fin N_ris) = l
    · have hl : l.1 = k := (congrArg Fin.val hkl).symm
      have h1 : ¬ l.1 < k := by omega
      have h2 : l.1 < k + 1 := by omega
      simp [hkl, countedSumEraseMulAux_mulCount u v l k (Nat.le_of_succ_le hk), h1, h2]
    · have hne : l.1 ≠ k := fun h ↦ hkl (Fin.ext h.symm)
      have hlt : l.1 < k + 1 ↔ l.1 < k := by omega
      simp only [hkl, ↓reduceIte, countedMul,
        countedSumEraseMulAux_mulCount u v l k (Nat.le_of_succ_le hk), hlt]
      by_cases h : l.1 < k <;> simp [h]; omega

private lemma countedSumEraseMulAux_val {N_ris : ℕ} (u v : Fin N_ris → ℂ) (l : Fin N_ris) :
    ∀ (k : ℕ) (hk : k ≤ N_ris),
      (countedSumEraseMulAux u v l k hk).2 =
        ∑ m ∈ Finset.univ.erase l, if m.1 < k then u m * v m else 0
  | 0, _ => by simp [countedSumEraseMulAux, MulCounted.pure]
  | k + 1, hk => by
    simp only [countedSumEraseMulAux, MulCounted.bind, MulCounted.pure, countedMul]
    by_cases hkl : (⟨k, hk⟩ : Fin N_ris) = l
    · have hl : l.1 = k := (congrArg Fin.val hkl).symm
      simp only [hkl, ↓reduceIte, countedSumEraseMulAux_val u v l k (Nat.le_of_succ_le hk)]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hne : m.1 ≠ k := fun h ↦ Finset.ne_of_mem_erase hm (Fin.ext (h.trans hl.symm))
      have hlt : m.1 < k + 1 ↔ m.1 < k := by omega
      simp [hlt]
    · simp only [hkl, ↓reduceIte, countedSumEraseMulAux_val u v l k (Nat.le_of_succ_le hk)]
      have hm_mem : (⟨k, hk⟩ : Fin N_ris) ∈ Finset.univ.erase l :=
        Finset.mem_erase.mpr ⟨hkl, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase (Finset.univ.erase l) _ hm_mem]
      have hk0 : (if (⟨k, hk⟩ : Fin N_ris).1 < k then u ⟨k, hk⟩ * v ⟨k, hk⟩ else 0) = 0 := by
        simp
      rw [hk0, zero_add, add_comm _ (u ⟨k, hk⟩ * v ⟨k, hk⟩)]
      rw [← Finset.add_sum_erase (Finset.univ.erase l)
        (fun m : Fin N_ris ↦ if m.1 < k + 1 then u m * v m else 0) hm_mem]
      simp only [lt_add_one, ↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hne : m.1 ≠ k := fun h ↦ (Finset.mem_erase.mp hm).1 (Fin.ext h)
      have hlt : m.1 < k + 1 ↔ m.1 < k := by omega
      simp [hlt]

private lemma countedSumEraseMul_mulCount {N_ris : ℕ} (u v : Fin N_ris → ℂ) (l : Fin N_ris) :
    (countedSumEraseMul u v l).1 = N_ris - 1 := by
  rw [countedSumEraseMul, countedSumEraseMulAux_mulCount u v l N_ris le_rfl]
  simp [l.isLt]

private lemma countedSumEraseMul_val {N_ris : ℕ} (u v : Fin N_ris → ℂ) (l : Fin N_ris) :
    (countedSumEraseMul u v l).2 = ∑ m ∈ Finset.univ.erase l, u m * v m := by
  rw [countedSumEraseMul, countedSumEraseMulAux_val u v l N_ris le_rfl]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp [m.isLt]

/-- Counted computation of an effective channel vector
`\mathbf{z}(\boldsymbol{\theta}) = \hat{\mathbf{h}}_{i} \mathrm{diag}(\boldsymbol{\theta})
\mathbf{H}_{ai} + \hat{\mathbf{h}}_d`. -/
def countedEffectiveChannel (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_i_hat : Fin N_ris → ℂ) (h_d_hat : Fin N → ℂ) (θ : Fin N_ris → ℂ) :
    MulCounted (Fin N → ℂ) :=
  MulCounted.bind (countedDiagMulVec θ h_i_hat) fun weighted ↦
    MulCounted.bind (countedVecMulMat weighted H_ai) fun prod ↦
      MulCounted.pure (prod + h_d_hat)

theorem countedEffectiveChannelBob_val (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat : Fin N_ris → ℂ) (h_ab_hat : Fin N → ℂ) (θ : Fin N_ris → ℂ) :
    (countedEffectiveChannel H_ai h_ib_hat h_ab_hat θ).2 =
      effectiveChannelBob H_ai h_ib_hat h_ab_hat θ := by
  simp only [countedEffectiveChannel, MulCounted.bind, MulCounted.pure,
    countedDiagMulVec_val, countedVecMulMat_val, effectiveChannelBob_def]

theorem countedEffectiveChannelEve_val (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ie_hat : Fin N_ris → ℂ) (h_ae_hat : Fin N → ℂ) (θ : Fin N_ris → ℂ) :
    (countedEffectiveChannel H_ai h_ie_hat h_ae_hat θ).2 =
      effectiveChannelEve H_ai h_ie_hat h_ae_hat θ := by
  rw [effectiveChannelEve_def, ← effectiveChannelBob_def]
  exact countedEffectiveChannelBob_val H_ai h_ie_hat h_ae_hat θ

theorem countedEffectiveChannel_mulCount (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_i_hat : Fin N_ris → ℂ) (h_d_hat : Fin N → ℂ) (θ : Fin N_ris → ℂ) :
    (countedEffectiveChannel H_ai h_i_hat h_d_hat θ).1 = N_ris + N_ris * N := by
  simp [countedEffectiveChannel, MulCounted.bind, MulCounted.pure,
    countedDiagMulVec_mulCount, countedVecMulMat_mulCount]

/-- Counted computation of the repaired rank-1 Woodbury generalized Rayleigh pencil
`(P\mathbf{Z}_e(\boldsymbol{\theta}) + \mathbf{I})^{-1}
(P\mathbf{Z}_b(\boldsymbol{\theta}) + \mathbf{I})` (Section III.D, lines 589–608), explicitly
including the `\mathbf{z}_e(\boldsymbol{\theta})` and `\mathbf{Z}_e(\boldsymbol{\theta})`
formation steps required by `rayleighPencilMatrix_eq_woodbury`. -/
noncomputable def countedWoodburyPencil (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (θ : Fin N_ris → ℂ) : MulCounted (Matrix (Fin N) (Fin N) ℂ) :=
  MulCounted.bind (countedEffectiveChannel H_ai h_ib_hat h_ab_hat θ) fun z_b ↦
  MulCounted.bind (countedEffectiveChannel H_ai h_ie_hat h_ae_hat θ) fun z_e ↦
  MulCounted.bind (countedOuterProduct (star z_b) z_b) fun Z_b ↦
  MulCounted.bind (countedOuterProduct (star z_e) z_e) fun Z_e ↦
  MulCounted.bind (countedDot z_e (star z_e)) fun s_ee ↦
  MulCounted.bind (countedDot z_e (star z_b)) fun s_eb ↦
  MulCounted.bind (countedOuterProduct (star z_e) z_b) fun Z_eb ↦
  MulCounted.bind (countedScaleMat (P : ℂ) Z_b) fun PZ_b ↦
  MulCounted.bind (countedScaleMat (P : ℂ) Z_e) fun PZ_e ↦
  MulCounted.bind (countedMul (P : ℂ) (P : ℂ)) fun P_sq ↦
  MulCounted.bind (countedMul P_sq s_eb) fun coeff_eb ↦
  MulCounted.bind (countedScaleMat coeff_eb Z_eb) fun P2Z_eb ↦
  MulCounted.bind (countedMul (P : ℂ) s_ee) fun P_see ↦
  MulCounted.bind (countedInv (1 + P_see)) fun inv_d ↦
  MulCounted.bind (countedScaleMat inv_d (PZ_e + P2Z_eb)) fun corr ↦
  MulCounted.pure (1 + PZ_b - corr)

theorem countedWoodburyPencil_val (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    {P : ℝ} (hP : 0 ≤ P) (θ : Fin N_ris → ℂ) :
    (countedWoodburyPencil H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P θ).2 =
      rayleighPencilMatrix H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P θ := by
  rw [rayleighPencilMatrix_eq_woodbury H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat hP θ]
  dsimp only [countedWoodburyPencil, MulCounted.bind, MulCounted.pure, countedMul, countedInv]
  rw [countedEffectiveChannelBob_val H_ai h_ib_hat h_ab_hat θ,
    countedEffectiveChannelEve_val H_ai h_ie_hat h_ae_hat θ]
  simp only [countedOuterProduct_val, countedDot_val, countedScaleMat_val]
  have hZb : Matrix.vecMulVec (star (effectiveChannelBob H_ai h_ib_hat h_ab_hat θ))
      (effectiveChannelBob H_ai h_ib_hat h_ab_hat θ) =
      channelGramBob H_ai h_ib_hat h_ab_hat θ := by
    rw [channelGramBob_def, effectiveRow_conjTranspose_mul_self]
  have hZe : Matrix.vecMulVec (star (effectiveChannelEve H_ai h_ie_hat h_ae_hat θ))
      (effectiveChannelEve H_ai h_ie_hat h_ae_hat θ) =
      channelGramEve H_ai h_ie_hat h_ae_hat θ := by
    rw [channelGramEve_def, effectiveRow_conjTranspose_mul_self]
  have hZeb : Matrix.vecMulVec (star (effectiveChannelEve H_ai h_ie_hat h_ae_hat θ))
      (effectiveChannelBob H_ai h_ib_hat h_ab_hat θ) =
      (effectiveRow (effectiveChannelEve H_ai h_ie_hat h_ae_hat θ))ᴴ *
        effectiveRow (effectiveChannelBob H_ai h_ib_hat h_ab_hat θ) := by
    ext i j
    simp [Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, effectiveRow_apply]
  have hsee : effectiveChannelEve H_ai h_ie_hat h_ae_hat θ ⬝ᵥ
      star (effectiveChannelEve H_ai h_ie_hat h_ae_hat θ) =
      (effectiveRow (effectiveChannelEve H_ai h_ie_hat h_ae_hat θ) *
        (effectiveRow (effectiveChannelEve H_ai h_ie_hat h_ae_hat θ))ᴴ) 0 0 := by
    simp [dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, effectiveRow_apply]
  have hseb : effectiveChannelEve H_ai h_ie_hat h_ae_hat θ ⬝ᵥ
      star (effectiveChannelBob H_ai h_ib_hat h_ab_hat θ) =
      (effectiveRow (effectiveChannelEve H_ai h_ie_hat h_ae_hat θ) *
        (effectiveRow (effectiveChannelBob H_ai h_ib_hat h_ab_hat θ))ᴴ) 0 0 := by
    simp [dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, effectiveRow_apply]
  rw [hZb, hZe, hZeb, hsee, hseb, ← sq]

theorem countedWoodburyPencil_mulCount (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (θ : Fin N_ris → ℂ) :
    (countedWoodburyPencil H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P θ).1 =
      2 * (N_ris + N_ris * N) + 7 * N ^ 2 + 2 * N + 4 := by
  simp only [countedWoodburyPencil, MulCounted.bind, MulCounted.pure, countedMul, countedInv,
    countedEffectiveChannel_mulCount, countedOuterProduct_mulCount, countedDot_mulCount,
    countedScaleMat_mulCount]
  ring

/-- Complex multiplication count per beamforming update `\mathbf{w}_n`
(Section III.D, lines 580–608), extracted from `countedBeamformerUpdate` and explicitly
including `\mathbf{z}_e`/`\mathbf{Z}_e` formation for the repaired Woodbury pencil plus `N^3`
for the dominant eigendecomposition and `N` for `\sqrt{P}\mathbf{u}_{\max}`. -/
def wUpdateMulCount (N N_ris : ℕ) : ℕ :=
  2 * (N_ris + N_ris * N) + 7 * N ^ 2 + 3 * N + 4 + N ^ 3

theorem wUpdateMulCount_def (N N_ris : ℕ) :
    wUpdateMulCount N N_ris =
      2 * (N_ris + N_ris * N) + 7 * N ^ 2 + 3 * N + 4 + N ^ 3 := by
  unfold wUpdateMulCount; rfl

/-- Counted beamforming update `\mathbf{w}_n = \sqrt{P}\mathbf{u}_{\max}` combining the exact
repaired Woodbury pencil `countedWoodburyPencil` (whose value equals `rayleighPencilMatrix` by
`countedWoodburyPencil_val`), an `N^3`-cost dominant-eigenvector subroutine returning
`optimalUnitBeamformer` (verified to be a dominant unit eigenvector of `rayleighPencilMatrix` by
`optimalUnitBeamformer_isEigenvector` and `eigenvalue_le_maxGeneralizedEigenvalue`), and
`\sqrt{P}` scaling. -/
noncomputable def countedBeamformerUpdate [NeZero N] (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (hP : 0 < P) (θ : Fin N_ris → ℂ) : MulCounted (EuclideanSpace ℂ (Fin N)) :=
  MulCounted.bind (countedWoodburyPencil H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P θ) fun _ ↦
  let eig : MulCounted (EuclideanSpace ℂ (Fin N)) :=
    (N ^ 3, optimalUnitBeamformer H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ)
  MulCounted.bind eig fun u_max ↦
  MulCounted.bind (countedScaleVec (Real.sqrt P : ℂ) u_max.ofLp) fun w_raw ↦
  MulCounted.pure (WithLp.toLp 2 w_raw)

theorem countedBeamformerUpdate_val [NeZero N] (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (hP : 0 < P) (θ : Fin N_ris → ℂ) :
    (countedBeamformerUpdate H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ).2 =
      optimalBeamformer H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ := by
  simp only [countedBeamformerUpdate, MulCounted.bind, MulCounted.pure, countedScaleVec_val,
    optimalBeamformer_def]
  ext i
  simp

theorem countedBeamformerUpdate_mulCount [NeZero N] (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (hP : 0 < P) (θ : Fin N_ris → ℂ) :
    (countedBeamformerUpdate H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ).1 =
      wUpdateMulCount N N_ris := by
  simp only [countedBeamformerUpdate, MulCounted.bind, MulCounted.pure,
    countedWoodburyPencil_mulCount, countedScaleVec_mulCount, wUpdateMulCount_def]
  ring

/-- Quadratic-form coefficients `(a_b, b_b, c_b, a_e, b_e, c_e)` from Section III.B. -/
abbrev QuadFormCoeffs (N_ris : ℕ) :=
  (Fin N_ris → ℂ) × (Fin N_ris → ℂ) × ℝ × (Fin N_ris → ℂ) × (Fin N_ris → ℂ) × ℝ

/-- Counted computation of the Hermitian quadratic-form coefficients
`(\mathbf{a}_b, \mathbf{b}_b, c_b, \mathbf{a}_e, \mathbf{b}_e, c_e)` for fixed `\mathbf{w}`
(Section III.B, Eqs. (10) & (12)). -/
noncomputable def countedQuadCoeffs (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) : MulCounted (QuadFormCoeffs N_ris) :=
  MulCounted.bind (countedMatMulVec (H_ai.map star) (star w.ofLp)) fun Hw ↦
  MulCounted.bind (countedDiagMulVec (star h_ib_hat) Hw) fun a_b ↦
  MulCounted.bind (countedDiagMulVec (star h_ie_hat) Hw) fun a_e ↦
  MulCounted.bind (countedDot h_ab_hat w.ofLp) fun hw_b ↦
  MulCounted.bind (countedDot h_ae_hat w.ofLp) fun hw_e ↦
  MulCounted.bind (countedScaleVec hw_b a_b) fun b_b ↦
  MulCounted.bind (countedScaleVec hw_e a_e) fun b_e ↦
  MulCounted.bind (countedNormSq hw_b) fun c_b ↦
  MulCounted.bind (countedNormSq hw_e) fun c_e ↦
  MulCounted.pure (a_b, b_b, c_b, a_e, b_e, c_e)

theorem countedQuadCoeffs_val (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) :
    (countedQuadCoeffs H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w).2 =
      (quadCoeffVecBob H_ai h_ib_hat w,
       linearCoeffVecBob H_ai h_ib_hat h_ab_hat w,
       constCoeffBob h_ab_hat w,
       quadCoeffVecEve H_ai h_ie_hat w,
       linearCoeffVecEve H_ai h_ie_hat h_ae_hat w,
       constCoeffEve h_ae_hat w) := by
  simp only [countedQuadCoeffs, MulCounted.bind, MulCounted.pure, countedNormSq,
    countedMatMulVec_val, countedDiagMulVec_val, countedDot_val, countedScaleVec_val,
    quadCoeffVecBob_def, linearCoeffVecBob_def, constCoeffBob_def,
    quadCoeffVecEve_def, linearCoeffVecEve_def, constCoeffEve_def]

theorem countedQuadCoeffs_mulCount (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) :
    (countedQuadCoeffs H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w).1 =
      N_ris * N + 4 * N_ris + 2 * N + 2 := by
  simp only [countedQuadCoeffs, MulCounted.bind, MulCounted.pure, countedNormSq,
    countedMatMulVec_mulCount, countedDiagMulVec_mulCount, countedDot_mulCount,
    countedScaleVec_mulCount]
  ring

/-- Complex multiplication count to update one phase shift `\theta_l` via
`\alpha_{bl}, \beta_{bl}, \alpha_{el}, \beta_{el}` once
`\mathbf{a}_b, \mathbf{b}_b, c_b, \mathbf{a}_e, \mathbf{b}_e, c_e` are formed
(Section III.D, lines 609–611), extracted from `countedCoordUpdateParams`. -/
def phaseUpdateMulCount (N_ris : ℕ) : ℕ :=
  4 * N_ris + 6

theorem phaseUpdateMulCount_def (N_ris : ℕ) :
    phaseUpdateMulCount N_ris = 4 * N_ris + 6 := by
  unfold phaseUpdateMulCount; rfl

/-- Counted computation of the single-coordinate parameters
`(\alpha_{bl}, \beta_{bl}, \alpha_{el}, \beta_{el})` for RIS element `l`
(Section III.B, following Eq. (14)). -/
noncomputable def countedCoordUpdateParams (coeffs : QuadFormCoeffs N_ris)
    (θ : Fin N_ris → ℂ) (l : Fin N_ris) : MulCounted (ℂ × ℝ × ℂ × ℝ) :=
  let (a_b, b_b, c_b, a_e, b_e, c_e) := coeffs
  MulCounted.bind (countedSumEraseMul (star a_b) θ l) fun sumA_b ↦
  MulCounted.bind (countedSumEraseMul (star b_b) θ l) fun sumB_b ↦
  MulCounted.bind (countedSumEraseMul (star a_e) θ l) fun sumA_e ↦
  MulCounted.bind (countedSumEraseMul (star b_e) θ l) fun sumB_e ↦
  MulCounted.bind (countedMul (a_b l) sumA_b) fun p_b ↦
  MulCounted.bind (countedMul 2 (p_b + b_b l)) fun alpha_b ↦
  MulCounted.bind (countedNormSq (a_b l)) fun na_b ↦
  MulCounted.bind (countedNormSq sumA_b) fun ns_b ↦
  MulCounted.bind (countedRealMul 2 sumB_b.re) fun tb_b ↦
  MulCounted.bind (countedMul (a_e l) sumA_e) fun p_e ↦
  MulCounted.bind (countedMul 2 (p_e + b_e l)) fun alpha_e ↦
  MulCounted.bind (countedNormSq (a_e l)) fun na_e ↦
  MulCounted.bind (countedNormSq sumA_e) fun ns_e ↦
  MulCounted.bind (countedRealMul 2 sumB_e.re) fun tb_e ↦
  let beta_b := na_b + ns_b + tb_b + c_b + 1
  let beta_e := na_e + ns_e + tb_e + c_e + 1
  MulCounted.pure (alpha_b, beta_b, alpha_e, beta_e)

theorem countedCoordUpdateParams_val (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) (θ : Fin N_ris → ℂ) (l : Fin N_ris) :
    (countedCoordUpdateParams
        (countedQuadCoeffs H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w).2 θ l).2 =
      (coordComplexCoeffBob H_ai h_ib_hat h_ab_hat w θ l,
       coordRealConstBob H_ai h_ib_hat h_ab_hat w θ l,
       coordComplexCoeffEve H_ai h_ie_hat h_ae_hat w θ l,
       coordRealConstEve H_ai h_ie_hat h_ae_hat w θ l) := by
  rw [countedQuadCoeffs_val]
  simp only [countedCoordUpdateParams, MulCounted.bind, MulCounted.pure, countedMul,
    countedRealMul, countedNormSq, countedSumEraseMul_val,
    coordComplexCoeffBob_def, coordRealConstBob_def,
    coordComplexCoeffEve_def, coordRealConstEve_def]
  rfl

theorem countedCoordUpdateParams_mulCount (coeffs : QuadFormCoeffs N_ris)
    (θ : Fin N_ris → ℂ) (l : Fin N_ris) :
    (countedCoordUpdateParams coeffs θ l).1 = phaseUpdateMulCount N_ris := by
  have hpos : 1 ≤ N_ris := Nat.succ_le_of_lt l.pos
  simp only [countedCoordUpdateParams, MulCounted.bind, MulCounted.pure, countedMul,
    countedRealMul, countedNormSq, countedSumEraseMul_mulCount, phaseUpdateMulCount_def]
  omega

private noncomputable def optimalPhaseFromParams (α_b : ℂ) (β_b : ℝ) (α_e : ℂ) (β_e : ℝ) : ℂ :=
  Complex.exp
    (Complex.I * ↑(optimalTrigAngle ‖α_b‖ β_b (Complex.arg α_b) ‖α_e‖ β_e (Complex.arg α_e)))

private lemma optimalPhaseFromParams_eq (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) (θ : Fin N_ris → ℂ) (l : Fin N_ris) :
    optimalPhaseFromParams
      (coordComplexCoeffBob H_ai h_ib_hat h_ab_hat w θ l)
      (coordRealConstBob H_ai h_ib_hat h_ab_hat w θ l)
      (coordComplexCoeffEve H_ai h_ie_hat h_ae_hat w θ l)
      (coordRealConstEve H_ai h_ie_hat h_ae_hat w θ l) =
      optimalPhaseShift H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w θ l := by
  rw [optimalPhaseShift_def, optimalPhaseAngle_def]
  rfl

private noncomputable def countedPhaseSweepAux (coeffs : QuadFormCoeffs N_ris)
    (θ : Fin N_ris → ℂ) : (k : ℕ) → k ≤ N_ris → MulCounted (Fin N_ris → ℂ)
  | 0, _ => MulCounted.pure θ
  | k + 1, hk =>
    MulCounted.bind (countedPhaseSweepAux coeffs θ k (Nat.le_of_succ_le hk)) fun θ' ↦
    let l : Fin N_ris := ⟨k, hk⟩
    MulCounted.bind (countedCoordUpdateParams coeffs θ' l) fun params ↦
    let θ_l := optimalPhaseFromParams params.1 params.2.1 params.2.2.1 params.2.2.2
    MulCounted.pure (Function.update θ' l θ_l)

private lemma countedPhaseSweepAux_mulCount (coeffs : QuadFormCoeffs N_ris) (θ : Fin N_ris → ℂ) :
    ∀ (k : ℕ) (hk : k ≤ N_ris),
      (countedPhaseSweepAux coeffs θ k hk).1 = k * phaseUpdateMulCount N_ris
  | 0, _ => by simp [countedPhaseSweepAux, MulCounted.pure]
  | k + 1, hk => by
    simp only [countedPhaseSweepAux, MulCounted.bind, MulCounted.pure,
      countedCoordUpdateParams_mulCount,
      countedPhaseSweepAux_mulCount coeffs θ k (Nat.le_of_succ_le hk)]
    ring

private lemma countedPhaseSweepAux_val (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) (θ : Fin N_ris → ℂ) :
    ∀ (k : ℕ) (hk : k ≤ N_ris),
      (countedPhaseSweepAux
          (countedQuadCoeffs H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w).2 θ k hk).2 =
        phaseSweepAux H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w θ k hk
  | 0, _ => by simp [countedPhaseSweepAux, MulCounted.pure]
  | k + 1, hk => by
    have ih := countedPhaseSweepAux_val H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w θ k
      (Nat.le_of_succ_le hk)
    rw [phaseSweepAux_succ]
    simp only [countedPhaseSweepAux, MulCounted.bind, MulCounted.pure]
    rw [ih]
    have hparams := countedCoordUpdateParams_val H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w
      (phaseSweepAux H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w θ k (Nat.le_of_succ_le hk))
      ⟨k, hk⟩
    rw [hparams]
    dsimp only
    rw [optimalPhaseFromParams_eq]

/-- Counted full RIS phase-shift sweep across all `N_{\mathrm{ris}}` elements
(Algorithm 1, lines 4–7 & Section III.D, lines 609–613). -/
noncomputable def countedPhaseSweep (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) (θ : Fin N_ris → ℂ) : MulCounted (Fin N_ris → ℂ) :=
  MulCounted.bind (countedQuadCoeffs H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w) fun coeffs ↦
    countedPhaseSweepAux coeffs θ N_ris le_rfl

theorem countedPhaseSweep_val (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) (θ : Fin N_ris → ℂ) :
    (countedPhaseSweep H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w θ).2 =
      phaseSweep H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w θ := by
  rw [countedPhaseSweep, MulCounted.bind, phaseSweep_def]
  exact countedPhaseSweepAux_val H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w θ N_ris le_rfl

/-- Complex multiplication count per full RIS phase-shift sweep across `N_{\mathrm{ris}}`
elements (Section III.D, lines 609–613), extracted directly from `countedPhaseSweep`. -/
def phaseSweepMulCount (N N_ris : ℕ) : ℕ :=
  (N_ris * N + 4 * N_ris + 2 * N + 2) + N_ris * phaseUpdateMulCount N_ris

theorem phaseSweepMulCount_def (N N_ris : ℕ) :
    phaseSweepMulCount N N_ris =
      (N_ris * N + 4 * N_ris + 2 * N + 2) + N_ris * phaseUpdateMulCount N_ris := by
  unfold phaseSweepMulCount; rfl

theorem countedPhaseSweep_mulCount (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) (θ : Fin N_ris → ℂ) :
    (countedPhaseSweep H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w θ).1 =
      phaseSweepMulCount N N_ris := by
  simp only [countedPhaseSweep, MulCounted.bind, countedQuadCoeffs_mulCount,
    countedPhaseSweepAux_mulCount, phaseSweepMulCount_def]

/-- Counted outer iteration of Algorithm 1 (`countedBeamformerUpdate` followed by
`countedPhaseSweep`). -/
noncomputable def countedBcamStep [NeZero N] (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (hP : 0 < P) (state : EuclideanSpace ℂ (Fin N) × (Fin N_ris → ℂ)) :
    MulCounted (EuclideanSpace ℂ (Fin N) × (Fin N_ris → ℂ)) :=
  MulCounted.bind (countedBeamformerUpdate H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP state.2)
    fun w' ↦
  MulCounted.bind (countedPhaseSweep H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w' state.2)
    fun θ' ↦
  MulCounted.pure (w', θ')

theorem countedBcamStep_val [NeZero N] (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (hP : 0 < P) (state : EuclideanSpace ℂ (Fin N) × (Fin N_ris → ℂ)) :
    (countedBcamStep H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP state).2 =
      bcamStep H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP state := by
  simp only [countedBcamStep, MulCounted.bind, MulCounted.pure, bcamStep_def,
    countedBeamformerUpdate_val, countedPhaseSweep_val]

/-- Total complex multiplication count per iteration of Algorithm 1
(Section III.D, lines 614–616), extracted directly from `countedBcamStep`. -/
def bcamIterMulCount (N N_ris : ℕ) : ℕ :=
  wUpdateMulCount N N_ris + phaseSweepMulCount N N_ris

theorem bcamIterMulCount_def (N N_ris : ℕ) :
    bcamIterMulCount N N_ris = wUpdateMulCount N N_ris + phaseSweepMulCount N N_ris := by
  unfold bcamIterMulCount; rfl

theorem countedBcamStep_mulCount [NeZero N] (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (hP : 0 < P) (state : EuclideanSpace ℂ (Fin N) × (Fin N_ris → ℂ)) :
    (countedBcamStep H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP state).1 =
      bcamIterMulCount N N_ris := by
  simp only [countedBcamStep, MulCounted.bind, MulCounted.pure, countedBeamformerUpdate_mulCount,
    countedPhaseSweep_mulCount, bcamIterMulCount_def, add_zero]

/-- Per-`w`-update complexity `\mathcal{O}(N^3 + N N_{\mathrm{ris}})` (Section III.D, line 608),
including the `\mathbf{z}_e`/`\mathbf{Z}_e` formation terms of the repaired Woodbury pencil. -/
theorem wUpdateMulCount_isBigO :
    (fun p : ℕ × ℕ ↦ (wUpdateMulCount p.1 p.2 : ℝ)) =O[Filter.atTop]
      (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ 3 + (p.1 : ℝ) * (p.2 : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨16, Filter.eventually_atTop.mpr ⟨(1, 1), fun p hp ↦ ?_⟩⟩
  have hN1 : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hp.1
  have hR1 : (1 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast hp.2
  have hN_le_N2 : (p.1 : ℝ) ≤ (p.1 : ℝ) ^ 2 := by nlinarith
  have hN2_le_N3 : (p.1 : ℝ) ^ 2 ≤ (p.1 : ℝ) ^ 3 := by nlinarith
  have hN_le_N3 : (p.1 : ℝ) ≤ (p.1 : ℝ) ^ 3 := hN_le_N2.trans hN2_le_N3
  have hR_le_NR : (p.2 : ℝ) ≤ (p.1 : ℝ) * (p.2 : ℝ) := by nlinarith
  have h1_le_N3 : (1 : ℝ) ≤ (p.1 : ℝ) ^ 3 := hN1.trans hN_le_N3
  have hNR_nn : 0 ≤ (p.1 : ℝ) * (p.2 : ℝ) := by positivity
  have hN3_nn : 0 ≤ (p.1 : ℝ) ^ 3 := by positivity
  rw [wUpdateMulCount_def, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (by positivity)]
  push_cast
  nlinarith

/-- Per-element phase-shift parameter complexity `\mathcal{O}(N_{\mathrm{ris}})`
(Section III.D, lines 609–611). -/
theorem phaseUpdateMulCount_isBigO :
    (fun N_ris : ℕ ↦ (phaseUpdateMulCount N_ris : ℝ)) =O[Filter.atTop]
      (fun N_ris : ℕ ↦ (N_ris : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨10, Filter.eventually_atTop.mpr ⟨1, fun N_ris hN ↦ ?_⟩⟩
  have h1 : (1 : ℝ) ≤ (N_ris : ℝ) := by exact_mod_cast hN
  rw [phaseUpdateMulCount_def, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  push_cast
  linarith

/-- Per-sweep RIS phase-shift complexity `\mathcal{O}(N N_{\mathrm{ris}} + N_{\mathrm{ris}}^2)`
(Section III.D, lines 609–613). -/
theorem phaseSweepMulCount_isBigO :
    (fun p : ℕ × ℕ ↦ (phaseSweepMulCount p.1 p.2 : ℝ)) =O[Filter.atTop]
      (fun p : ℕ × ℕ ↦ (p.1 : ℝ) * (p.2 : ℝ) + (p.2 : ℝ) ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨15, Filter.eventually_atTop.mpr ⟨(1, 1), fun p hp ↦ ?_⟩⟩
  have hN1 : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hp.1
  have hR1 : (1 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast hp.2
  have hN_le_NR : (p.1 : ℝ) ≤ (p.1 : ℝ) * (p.2 : ℝ) := by nlinarith
  have hR_le_R2 : (p.2 : ℝ) ≤ (p.2 : ℝ) ^ 2 := by nlinarith
  have h1_le_R2 : (1 : ℝ) ≤ (p.2 : ℝ) ^ 2 := hR1.trans hR_le_R2
  have hNR_nn : 0 ≤ (p.1 : ℝ) * (p.2 : ℝ) := by positivity
  have hR2_nn : 0 ≤ (p.2 : ℝ) ^ 2 := by positivity
  rw [phaseSweepMulCount_def, phaseUpdateMulCount_def, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (by positivity)]
  push_cast
  nlinarith

/-- Overall per-iteration complexity
`\mathcal{O}(N^3 + N N_{\mathrm{ris}} + N_{\mathrm{ris}}^2)` of Algorithm 1
(Section III.D, line 616). -/
theorem bcamIterMulCount_isBigO :
    (fun p : ℕ × ℕ ↦ (bcamIterMulCount p.1 p.2 : ℝ)) =O[Filter.atTop]
      (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ 3 + (p.1 : ℝ) * (p.2 : ℝ) + (p.2 : ℝ) ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨20, Filter.eventually_atTop.mpr ⟨(1, 1), fun p hp ↦ ?_⟩⟩
  have hN1 : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hp.1
  have hR1 : (1 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast hp.2
  have hN_le_N2 : (p.1 : ℝ) ≤ (p.1 : ℝ) ^ 2 := by nlinarith
  have hN2_le_N3 : (p.1 : ℝ) ^ 2 ≤ (p.1 : ℝ) ^ 3 := by nlinarith
  have hN_le_N3 : (p.1 : ℝ) ≤ (p.1 : ℝ) ^ 3 := hN_le_N2.trans hN2_le_N3
  have hR_le_NR : (p.2 : ℝ) ≤ (p.1 : ℝ) * (p.2 : ℝ) := by nlinarith
  have h1_le_N3 : (1 : ℝ) ≤ (p.1 : ℝ) ^ 3 := hN1.trans hN_le_N3
  have hR_le_R2 : (p.2 : ℝ) ≤ (p.2 : ℝ) ^ 2 := by nlinarith
  have hNR_nn : 0 ≤ (p.1 : ℝ) * (p.2 : ℝ) := by positivity
  have hN3_nn : 0 ≤ (p.1 : ℝ) ^ 3 := by positivity
  have hR2_nn : 0 ≤ (p.2 : ℝ) ^ 2 := by positivity
  rw [bcamIterMulCount_def, wUpdateMulCount_def, phaseSweepMulCount_def, phaseUpdateMulCount_def,
    Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  push_cast
  nlinarith

end ComplexityAndWoodbury

/-! ### Concrete Non-Vacuity Verification (`N = 2`, `N_ris = 2`, `P = 1`) -/

section NonVacuityWitness

private noncomputable def witnessHai : Matrix (Fin 2) (Fin 2) ℂ := 1

private noncomputable def witnessHib : Fin 2 → ℂ := ![1, 1]

private noncomputable def witnessHie : Fin 2 → ℂ := ![0, 1]

private noncomputable def witnessHab : Fin 2 → ℂ := ![1, 0]

private noncomputable def witnessHae : Fin 2 → ℂ := ![0, 1]

private noncomputable def witnessTheta0 : Fin 2 → ℂ := ![1, 1]

private noncomputable def witnessW0 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]

private lemma witnessTheta0_mem : witnessTheta0 ∈ feasiblePhaseShifts 2 := by
  rw [mem_feasiblePhaseShifts_iff]
  intro l
  fin_cases l <;> simp [witnessTheta0]

private lemma witnessW0_norm_sq : ‖witnessW0‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [witnessW0, Fin.sum_univ_two]

private lemma witnessSinrRatio_w0 :
    sinrRatio witnessHai witnessHib witnessHie witnessHab witnessHae
      witnessW0 witnessTheta0 = 5 := by
  rw [sinrRatio_def]
  have hbob : effectiveChannelBob witnessHai witnessHib witnessHab witnessTheta0 ⬝ᵥ
      witnessW0.ofLp = 2 := by
    simp [effectiveChannelBob_apply, witnessHai, witnessHib, witnessHab, witnessTheta0, witnessW0,
      dotProduct, Fin.sum_univ_two]
    norm_num
  have heve : effectiveChannelEve witnessHai witnessHie witnessHae witnessTheta0 ⬝ᵥ
      witnessW0.ofLp = 0 := by
    simp [effectiveChannelEve_apply, witnessHai, witnessHie, witnessHae, witnessTheta0, witnessW0,
      dotProduct, Fin.sum_univ_two]
  rw [hbob, heve]
  norm_num

/-- Concrete non-vacuity witness (`N = 2`, `N_ris = 2`, `P = 1`) jointly satisfying the feasible
set constraints `(\mathbf{w}_0, \boldsymbol{\theta}_0) \in \mathcal{S}_w \times
\mathcal{S}_\theta`, strict secrecy SINR advantage `1 < f(\mathbf{w}_{\mathrm{opt}},
\boldsymbol{\theta}_0)`, strictly positive achievable secrecy rate `0 < R_s`, and strictly
positive statistical-QoS effective secrecy rate `0 < E_s`. -/
theorem exists_nonVacuityWitness {Ω : Type*} [MeasureTheory.MeasureSpace Ω]
    [MeasureTheory.IsProbabilityMeasure (MeasureTheory.volume : MeasureTheory.Measure Ω)] :
    ∃ (H_ai : Matrix (Fin 2) (Fin 2) ℂ) (h_ib_hat h_ie_hat : Fin 2 → ℂ)
      (h_ab_hat h_ae_hat : Fin 2 → ℂ) (w₀ : EuclideanSpace ℂ (Fin 2)) (θ₀ : Fin 2 → ℂ),
      (w₀, θ₀) ∈ feasibleBeamformers 2 1 ×ˢ feasiblePhaseShifts 2 ∧
      1 < sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
        (optimalBeamformer H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat 1 zero_lt_one θ₀) θ₀ ∧
      0 < achievableSecrecyRate H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
        (optimalBeamformer H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat 1 zero_lt_one θ₀) θ₀ ∧
      0 < effectiveSecrecyRate (Ω := Ω) 1 1 1
        (fun _ ↦ achievableSecrecyRate H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
          (optimalBeamformer H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat 1 zero_lt_one θ₀) θ₀) := by
  have hgt : 1 < sinrRatio witnessHai witnessHib witnessHie witnessHab witnessHae
      (optimalBeamformer witnessHai witnessHib witnessHie witnessHab witnessHae 1 zero_lt_one
        witnessTheta0)
      witnessTheta0 := by
    have hle := sinrRatio_le_optimalBeamformer_of_norm_sq_eq witnessHai witnessHib witnessHie
      witnessHab witnessHae 1 zero_lt_one witnessTheta0 witnessW0_norm_sq
    rw [witnessSinrRatio_w0] at hle
    linarith
  refine ⟨witnessHai, witnessHib, witnessHie, witnessHab, witnessHae, witnessW0, witnessTheta0,
    ⟨by rw [mem_feasibleBeamformers_iff, witnessW0_norm_sq], witnessTheta0_mem⟩, hgt, ?_, ?_⟩
  · rw [achievableSecrecyRate_def]
    exact Real.logb_pos (by norm_num) hgt
  · rw [effectiveSecrecyRate_const one_ne_zero one_ne_zero one_ne_zero, achievableSecrecyRate_def]
    exact Real.logb_pos (by norm_num) hgt

private lemma complex_eq_one_of_norm_one_and_le_norm_sq_two_add {z : ℂ} (hz : ‖z‖ = 1)
    (hle : 9 ≤ ‖(2 : ℂ) + z‖ ^ 2) : z = 1 := by
  have hnormsq : ‖(2 : ℂ) + z‖ ^ 2 = 5 + 4 * z.re := by
    rw [← Complex.normSq_eq_norm_sq]
    have hnz : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hz, one_pow]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.re_ofNat,
      Complex.im_ofNat] at hnz ⊢
    linarith
  have hre : z.re = 1 := by
    have hre_le : z.re ≤ 1 := hz ▸ Complex.re_le_norm z
    linarith
  have him : z.im = 0 := by
    have hnz : z.re ^ 2 + z.im ^ 2 = 1 := by
      have h := Complex.normSq_eq_norm_sq z
      rw [hz, one_pow, Complex.normSq_apply] at h
      linarith
    nlinarith
  exact Complex.ext hre him

private lemma unique_coord_max_at_witness :
    HasUniquePhaseCoordMax (Matrix.of ![![1, 0], ![1, 0]] : Matrix (Fin 2) (Fin 2) ℂ)
      ![1, 1] 0 ![1, 0] 0 (WithLp.toLp 2 ![1, 0]) ![1, 1] := by
  rw [hasUniquePhaseCoordMax_def]
  intro l z₁ z₂ hz₁ hz₂ hmax₁ hmax₂
  have hdot : ∀ u : ℂ,
      effectiveChannelBob (Matrix.of ![![1, 0], ![1, 0]] : Matrix (Fin 2) (Fin 2) ℂ)
          ![1, 1] ![1, 0] (Function.update (![1, 1] : Fin 2 → ℂ) l u) ⬝ᵥ
          (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℂ (Fin 2)).ofLp = (2 : ℂ) + u := by
    intro u
    fin_cases l <;>
      simp [effectiveChannelBob_apply, dotProduct, Fin.sum_univ_two] <;> ring
  have heve : ∀ u : ℂ,
      effectiveChannelEve (Matrix.of ![![1, 0], ![1, 0]] : Matrix (Fin 2) (Fin 2) ℂ) 0 0
          (Function.update (![1, 1] : Fin 2 → ℂ) l u) ⬝ᵥ
          (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℂ (Fin 2)).ofLp = 0 := by
    intro u
    simp [effectiveChannelEve_apply, dotProduct]
  have hratio : ∀ u : ℂ,
      sinrRatio (Matrix.of ![![1, 0], ![1, 0]] : Matrix (Fin 2) (Fin 2) ℂ) ![1, 1] 0 ![1, 0] 0
          (WithLp.toLp 2 ![1, 0]) (Function.update (![1, 1] : Fin 2 → ℂ) l u) =
        1 + ‖(2 : ℂ) + u‖ ^ 2 := by
    intro u
    rw [sinrRatio_def, hdot u, heve u]
    simp
  have h1 := hmax₁ 1 norm_one
  have h2 := hmax₂ 1 norm_one
  simp only [hratio 1, hratio z₁, hratio z₂] at h1 h2
  have hnorm9 : (9 : ℝ) = ‖(2 : ℂ) + 1‖ ^ 2 := by norm_num
  have hz₁1 := complex_eq_one_of_norm_one_and_le_norm_sq_two_add hz₁ (by linarith)
  have hz₂1 := complex_eq_one_of_norm_one_and_le_norm_sq_two_add hz₂ (by linarith)
  exact hz₁1.trans hz₂1.symm

/-- Concrete non-degenerate witness (`N = 2`, `N_{\mathrm{ris}} = 2`, `P = 1`) demonstrating that
`HasUniquePhaseCoordMax` and `IsBlockCoordinateMaximizer` are jointly satisfiable on genuine
MISO-RIS carriers. -/
theorem exists_hasUniquePhaseCoordMax_witness :
    ∃ (H_ai : Matrix (Fin 2) (Fin 2) ℂ) (h_ib_hat h_ie_hat : Fin 2 → ℂ)
      (h_ab_hat h_ae_hat : Fin 2 → ℂ) (w : EuclideanSpace ℂ (Fin 2)) (θ : Fin 2 → ℂ),
      (w, θ) ∈ feasibleBeamformers 2 1 ×ˢ feasiblePhaseShifts 2 ∧
      HasUniquePhaseCoordMax H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w θ ∧
      IsBlockCoordinateMaximizer H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat 1 w θ := by
  let H_ai : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![1, 0]]
  let w : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let θ : Fin 2 → ℂ := ![1, 1]
  refine ⟨H_ai, ![1, 1], 0, ![1, 0], 0, w, θ, ⟨?_, ?_⟩, unique_coord_max_at_witness, ?_⟩
  · rw [mem_feasibleBeamformers_iff, EuclideanSpace.norm_sq_eq]
    simp [w, Fin.sum_univ_two]
  · rw [mem_feasiblePhaseShifts_iff]
    intro l
    fin_cases l <;> simp [θ]
  · rw [isBlockCoordinateMaximizer_def]
    refine ⟨?_, ?_⟩
    · intro w' hw'
      have hbob_w' : ‖effectiveChannelBob H_ai ![1, 1] ![1, 0] θ ⬝ᵥ w'.ofLp‖ ^ 2 ≤ 9 := by
        have hdot : effectiveChannelBob H_ai ![1, 1] ![1, 0] θ ⬝ᵥ w'.ofLp = 3 * w'.ofLp 0 := by
          simp only [H_ai, θ, effectiveChannelBob_apply, dotProduct, Fin.sum_univ_two,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          ring
        have hw'0 : ‖w'.ofLp 0‖ ^ 2 ≤ 1 := by
          have hw'norm : ‖w'‖ ^ 2 ≤ 1 := mem_feasibleBeamformers_iff.mp hw'
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hw'norm
          nlinarith [sq_nonneg ‖w'.ofLp 1‖]
        rw [hdot, norm_mul, mul_pow]
        norm_num
        nlinarith
      have hbob_w : effectiveChannelBob H_ai ![1, 1] ![1, 0] θ ⬝ᵥ w.ofLp = 3 := by
        dsimp [H_ai, θ, w]
        simp [effectiveChannelBob_apply, dotProduct, Fin.sum_univ_two]
        norm_num
      have heve_w : effectiveChannelEve H_ai 0 0 θ ⬝ᵥ w.ofLp = 0 := by
        simp [effectiveChannelEve_apply, dotProduct]
      rw [sinrRatio_def, sinrRatio_def, hbob_w, heve_w]
      have hden : 1 ≤ 1 + ‖effectiveChannelEve H_ai 0 0 θ ⬝ᵥ w'.ofLp‖ ^ 2 := by
        linarith [sq_nonneg ‖effectiveChannelEve H_ai 0 0 θ ⬝ᵥ w'.ofLp‖]
      have hnum_nn : 0 ≤ 1 + ‖effectiveChannelBob H_ai ![1, 1] ![1, 0] θ ⬝ᵥ w'.ofLp‖ ^ 2 := by
        linarith [sq_nonneg ‖effectiveChannelBob H_ai ![1, 1] ![1, 0] θ ⬝ᵥ w'.ofLp‖]
      have hnum : 1 + ‖effectiveChannelBob H_ai ![1, 1] ![1, 0] θ ⬝ᵥ w'.ofLp‖ ^ 2 ≤ 10 := by
        linarith
      calc (1 + ‖effectiveChannelBob H_ai ![1, 1] ![1, 0] θ ⬝ᵥ w'.ofLp‖ ^ 2) /
            (1 + ‖effectiveChannelEve H_ai 0 0 θ ⬝ᵥ w'.ofLp‖ ^ 2)
          ≤ (1 + ‖effectiveChannelBob H_ai ![1, 1] ![1, 0] θ ⬝ᵥ w'.ofLp‖ ^ 2) / 1 :=
            div_le_div_of_nonneg_left hnum_nn zero_lt_one hden
        _ ≤ 10 := by linarith
        _ = (1 + ‖(3 : ℂ)‖ ^ 2) / (1 + ‖(0 : ℂ)‖ ^ 2) := by norm_num
    · intro l θ_l hθ_l
      have hdot : effectiveChannelBob H_ai ![1, 1] ![1, 0] (Function.update θ l θ_l) ⬝ᵥ w.ofLp =
          2 + θ_l := by
        dsimp [H_ai, θ, w]
        fin_cases l <;>
          simp [effectiveChannelBob_apply, dotProduct, Fin.sum_univ_two] <;> ring
      have heve_upd : effectiveChannelEve H_ai 0 0 (Function.update θ l θ_l) ⬝ᵥ w.ofLp = 0 := by
        simp [effectiveChannelEve_apply, dotProduct]
      have hbob_w : effectiveChannelBob H_ai ![1, 1] ![1, 0] θ ⬝ᵥ w.ofLp = 3 := by
        dsimp [H_ai, θ, w]
        simp [effectiveChannelBob_apply, dotProduct, Fin.sum_univ_two]
        norm_num
      have heve_w : effectiveChannelEve H_ai 0 0 θ ⬝ᵥ w.ofLp = 0 := by
        simp [effectiveChannelEve_apply, dotProduct]
      rw [sinrRatio_def, sinrRatio_def, hdot, heve_upd, hbob_w, heve_w]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        div_one]
      have hnorm : ‖(2 : ℂ) + θ_l‖ ≤ 3 := by
        calc ‖(2 : ℂ) + θ_l‖ ≤ ‖(2 : ℂ)‖ + ‖θ_l‖ := norm_add_le _ _
          _ = 3 := by rw [hθ_l]; norm_num
      have hsq : ‖(2 : ℂ) + θ_l‖ ^ 2 ≤ 9 := by
        nlinarith [norm_nonneg ((2 : ℂ) + θ_l)]
      have h9 : (‖(3 : ℂ)‖ ^ 2 : ℝ) = 9 := by norm_num
      linarith

end NonVacuityWitness

end Papers.arxiv_2105_14641
