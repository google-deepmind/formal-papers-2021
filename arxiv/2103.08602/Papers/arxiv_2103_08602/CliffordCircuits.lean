module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Albert T. Schmitz, Nicolas P. D. Sawaya,
Sonika Johri, and A.Y. Matsuura, "Graph Optimization Perspective for Low-Depth Trotter-Suzuki
Decomposition", arXiv:2103.08602 (v2), https://arxiv.org/abs/2103.08602.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_08602.PauliRotations

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elementary Clifford Gate Unitaries and Path Equivalence Modulo Pauli Operators

This module constructs the concrete multi-qubit Hilbert-space unitaries `pQubitUnitary`,
`hQubitUnitary`, `cxQubitUnitary`, and `gateListQubitUnitary` on `QuantumInformation.QubitSpace N`
realizing walks in `pauliFrameGraph N`, and proves the bolded endpoint equivalence theorem from
Section 3.3 of `arXiv:2103.08602v2` (`exists_pauli_gateListQubitUnitary_of_same_endpoint`): any two
walks in $\mathrm{PFG}_N$ connecting the same pair of Pauli frames map to Clifford unitaries that
are equal up to right-multiplication by a Pauli operator and a unit scalar phase.

## Main declarations

- `Papers.«arxiv-2103.08602».pauliHermitianOp_add_of_snd_eq_zero`,
  `Papers.«arxiv-2103.08602».pauliHermitianOp_add_of_fst_eq_zero`,
  `Papers.«arxiv-2103.08602».cliffordConj_of_pauliZ_pauliX`
- `Papers.«arxiv-2103.08602».pQubitUnitary`, `Papers.«arxiv-2103.08602».hQubitUnitary`,
  `Papers.«arxiv-2103.08602».cxQubitUnitary`, `Papers.«arxiv-2103.08602».PfgGate.toQubitUnitary`,
  `Papers.«arxiv-2103.08602».cliffordConj_pfgGate`
- `Papers.«arxiv-2103.08602».gateListQubitUnitary`,
  `Papers.«arxiv-2103.08602».cliffordConj_gateListQubitUnitary`,
  `Papers.«arxiv-2103.08602».exists_pauli_gateListQubitUnitary_of_same_endpoint`

## Source correspondence

- `circsynth_paper.tex` (`arXiv:2103.08602v2`):
  - Section 3.2, line 262: `pQubitUnitary`, `hQubitUnitary`, `cxQubitUnitary`,
    `cliffordConj_pfgGate`
  - Section 3.3, line 308: `gateListQubitUnitary`, `cliffordConj_gateListQubitUnitary`,
    `exists_pauli_gateListQubitUnitary_of_same_endpoint`
-/

public section

open scoped InnerProductSpace
open QuantumInformation

namespace Papers.arxiv_2103_08602

private lemma zmod_two_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z <;> [left; right] <;> rfl

@[simp]
private lemma zmod_two_one_add_one : (1 : ZMod 2) + 1 = 0 :=
  rfl

private lemma clm_mul_apply {N : ℕ} (A B : QubitSpace N →L[ℂ] QubitSpace N) (ψ : QubitSpace N) :
    (A * B) ψ = A (B ψ) :=
  rfl

/-- Pure-$Z$ Pauli operators compose strictly without sign or phase: if $p_X = q_X = 0$, then
$P_{p+q} = P_p \circ P_q$. -/
theorem pauliHermitianOp_add_of_snd_eq_zero {N : ℕ} {p q : PauliSpace N}
    (hp : p.2 = 0) (hq : q.2 = 0) (ψ : QubitSpace N) :
    pauliHermitianOp (p + q) ψ = pauliHermitianOp p (pauliHermitianOp q ψ) := by
  refine PiLp.ext fun x ↦ ?_
  simp only [pauliHermitianOp_apply, Prod.fst_add, Prod.snd_add, hp, hq, add_zero,
    Pi.zero_apply, zero_ne_one, ↓reduceIte, Pi.add_apply]
  rw [← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  rcases zmod_two_eq_zero_or_one (p.1 m) with hp1 | hp1 <;>
    rcases zmod_two_eq_zero_or_one (q.1 m) with hq1 | hq1 <;>
    cases x m <;> simp [hp1, hq1]

/-- Pure-$X$ Pauli operators compose strictly without sign or phase: if $p_Z = q_Z = 0$, then
$P_{p+q} = P_p \circ P_q$. -/
theorem pauliHermitianOp_add_of_fst_eq_zero {N : ℕ} {p q : PauliSpace N}
    (hp : p.1 = 0) (hq : q.1 = 0) (ψ : QubitSpace N) :
    pauliHermitianOp (p + q) ψ = pauliHermitianOp p (pauliHermitianOp q ψ) := by
  refine PiLp.ext fun x ↦ ?_
  simp only [pauliHermitianOp_apply, Prod.fst_add, Prod.snd_add, hp, hq, add_zero, Pi.zero_apply,
    Pi.add_apply]
  have h1 : ∀ r : Fin N → ZMod 2, (∏ m : Fin N, pauliSiteFactor 0 (r m) (x m)) = 1 :=
    fun r ↦ Finset.prod_eq_one fun m _ ↦ by
      rcases zmod_two_eq_zero_or_one (r m) with hr | hr <;> simp [hr]
  have h1' : (∏ m : Fin N, pauliSiteFactor 0 (q.2 m) (if p.2 m = 1 then !x m else x m)) = 1 :=
    Finset.prod_eq_one fun m _ ↦ by
      rcases zmod_two_eq_zero_or_one (q.2 m) with hr | hr <;> simp [hr]
  rw [h1, h1, h1', one_mul, one_mul, one_mul]
  refine congrArg ψ.ofLp (funext fun m ↦ ?_)
  rcases zmod_two_eq_zero_or_one (p.2 m) with hp2 | hp2 <;>
    rcases zmod_two_eq_zero_or_one (q.2 m) with hq2 | hq2 <;>
    cases x m <;> simp [hp2, hq2]

/-- Basis-reduction criterion for `CliffordConj`: a unitary $V$ satisfies `CliffordConj V γ` as
soon as it conjugates every single-qubit generator `pauliZ i` and `pauliX i` according to $\gamma$
up to $\pm 1$ signs. -/
theorem cliffordConj_of_pauliZ_pauliX {N : ℕ} {V : QubitSpace N ≃ₗᵢ[ℂ] QubitSpace N}
    {γ : SymplecticAut N}
    (hZ : ∀ i : Fin N, ∃ s : ZMod 2, ∀ ψ : QubitSpace N,
      V.symm (pauliHermitianOp (pauliZ i) (V ψ)) =
        ((-1 : ℂ) ^ s.val) • pauliHermitianOp (γ.1 (pauliZ i)) ψ)
    (hX : ∀ i : Fin N, ∃ s : ZMod 2, ∀ ψ : QubitSpace N,
      V.symm (pauliHermitianOp (pauliX i) (V ψ)) =
        ((-1 : ℂ) ^ s.val) • pauliHermitianOp (γ.1 (pauliX i)) ψ) :
    CliffordConj V γ := by
  let S : Set (PauliSpace N) := { p | ∃ s : ZMod 2, ∀ ψ : QubitSpace N,
    V.symm (pauliHermitianOp p (V ψ)) = ((-1 : ℂ) ^ s.val) • pauliHermitianOp (γ.1 p) ψ }
  have h0 : (0 : PauliSpace N) ∈ S := ⟨0, fun ψ ↦ by simp⟩
  have hadd : ∀ {p q : PauliSpace N}, p ∈ S → q ∈ S → p + q ∈ S := by
    rintro p q ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩
    rcases exists_sign_pauliHermitianOp_comp p q with ⟨a, ha⟩
    rcases exists_sign_pauliHermitianOp_comp (γ.1 p) (γ.1 q) with ⟨b, hb⟩
    rw [symplecticForm_symplecticAut, ← map_add] at hb
    refine ⟨s₁ + s₂ + a + b, fun ψ ↦ ?_⟩
    let c₁ : ℂ := (-1 : ℂ) ^ a.val * Complex.I ^ (symplecticForm p q).val
    let c₂ : ℂ := (-1 : ℂ) ^ b.val * Complex.I ^ (symplecticForm p q).val
    have hc₁_ne : c₁ ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ Complex.I_ne_zero)
    have hc₂_eq : c₂ = (-1 : ℂ) ^ (a + b).val * c₁ := by
      dsimp only [c₁, c₂]
      rw [← mul_assoc, neg_one_pow_zmod_mul]
      have hab : a + b + a = b := by
        calc
          a + b + a = b + (a + a) := by ring
          _ = b := by rw [CharTwo.add_self_eq_zero, add_zero]
      rw [hab]
    apply smul_right_injective (QubitSpace N) hc₁_ne
    have ha_app := DFunLike.congr_fun ha (V ψ)
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at ha_app
    have hb_app := DFunLike.congr_fun hb ψ
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hb_app
    calc
      c₁ • V.symm (pauliHermitianOp (p + q) (V ψ))
        = V.symm (c₁ • pauliHermitianOp (p + q) (V ψ)) := (map_smul V.symm _ _).symm
      _ = V.symm (pauliHermitianOp p (pauliHermitianOp q (V ψ))) := by rw [← ha_app]
      _ = V.symm (pauliHermitianOp p (V (V.symm (pauliHermitianOp q (V ψ))))) := by
          rw [V.apply_symm_apply]
      _ = ((-1 : ℂ) ^ (s₁ + s₂).val) • pauliHermitianOp (γ.1 p) (pauliHermitianOp (γ.1 q) ψ) := by
          rw [hs₂ ψ, map_smul, map_smul, map_smul, hs₁, smul_smul, neg_one_pow_zmod_mul,
            add_comm s₂ s₁]
      _ = ((-1 : ℂ) ^ (s₁ + s₂).val) • (c₂ • pauliHermitianOp (γ.1 (p + q)) ψ) := by rw [hb_app]
      _ = c₁ • (((-1 : ℂ) ^ (s₁ + s₂ + a + b).val) • pauliHermitianOp (γ.1 (p + q)) ψ) := by
          rw [hc₂_eq, smul_smul, smul_smul, ← mul_assoc, neg_one_pow_zmod_mul, mul_comm _ c₁,
            ← add_assoc]
  have hsmul : ∀ (c : ZMod 2) {p : PauliSpace N}, p ∈ S → c • p ∈ S := by
    intro c p hp
    rcases zmod_two_eq_zero_or_one c with rfl | rfl
    · simpa using h0
    · simpa using hp
  have hsum : ∀ (T : Finset (Fin N)) (f : Fin N → PauliSpace N),
      (∀ i ∈ T, f i ∈ S) → (∑ i ∈ T, f i) ∈ S := by
    intro T f hf; classical
    induction T using Finset.induction_on with
    | empty => simpa using h0
    | @insert i t hi ih =>
      rw [Finset.sum_insert hi]
      exact hadd (hf i (Finset.mem_insert_self i t))
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
  rw [cliffordConj_def]
  intro p
  rw [pauli_eq_sum_frame_expansion (originFrame N) p]
  refine hsum Finset.univ _ fun i _ ↦ ?_
  exact hadd (hsmul _ (hX i)) (hsmul _ (hZ i))

/-- Single-qubit phase gate unitary $\mathrm{P}_i = R_Z(\pi / 2)$ on `QubitSpace N`. -/
noncomputable def pQubitUnitary {N : ℕ} (i : Fin N) : QubitSpace N ≃ₗᵢ[ℂ] QubitSpace N :=
  pauliRotationUnitary (pauliZ i) (Real.pi / 2)

lemma pQubitUnitary_def {N : ℕ} (i : Fin N) :
    pQubitUnitary i = pauliRotationUnitary (pauliZ i) (Real.pi / 2) := by
  rfl

@[simp, grind =]
lemma pQubitUnitary_apply {N : ℕ} (i : Fin N) (ψ : QubitSpace N) :
    pQubitUnitary i ψ = pauliRotationCLM (pauliZ i) (Real.pi / 2) ψ := by
  rw [pQubitUnitary, pauliRotationUnitary_apply]

@[simp]
lemma pQubitUnitary_symm {N : ℕ} (i : Fin N) :
    (pQubitUnitary (N := N) i).symm = pauliRotationUnitary (pauliZ i) (-(Real.pi / 2)) := by
  rw [pQubitUnitary, pauliRotationUnitary_symm]

/-- `pQubitUnitary i` implements `pAut i`. -/
theorem cliffordConj_pQubitUnitary {N : ℕ} (i : Fin N) :
    CliffordConj (pQubitUnitary i) (pAut i) := by
  refine cliffordConj_of_pauliZ_pauliX (fun k ↦ ?_) (fun k ↦ ?_)
  · refine ⟨0, fun ψ ↦ ?_⟩
    have hpAut : (pAut i).1 (pauliZ k) = pauliZ k := by
      have h : (pAut i).1 (pauliZ k) = (pGate i (originFrame N)).s k :=
        symplecticAutBetweenFrames_apply_s (originFrame N) (pGate i (originFrame N)) k
      simpa using h
    have hcomm := pauliRotationCLM_mul_pauliHermitianCLM (pauliZ i) (pauliZ k) (-(Real.pi / 2))
    simp only [symplecticForm_pauliZ_left, pauliZ_snd, Pi.zero_apply, ZMod.val_zero, pow_zero,
      one_mul] at hcomm
    have happ := DFunLike.congr_fun hcomm (pauliRotationCLM (pauliZ i) (Real.pi / 2) ψ)
    simp only [clm_mul_apply, pauliHermitianCLM_apply] at happ
    have hcancel : pauliRotationCLM (pauliZ i) (-(Real.pi / 2))
        (pauliRotationCLM (pauliZ i) (Real.pi / 2) ψ) = ψ :=
      DFunLike.congr_fun (pauliRotationCLM_neg_mul_self (pauliZ i) (Real.pi / 2)) ψ
    rw [hcancel] at happ
    simpa [pQubitUnitary, hpAut] using happ
  · by_cases hki : k = i
    · subst hki
      refine ⟨1, fun ψ ↦ ?_⟩
      have hpAut : (pAut k).1 (pauliX k) = pauliY k := by
        have h : (pAut k).1 (pauliX k) = (pGate k (originFrame N)).sTilde k :=
          symplecticAutBetweenFrames_apply_sTilde (originFrame N) (pGate k (originFrame N)) k
        simpa [pauliY_eq_pauliZ_add_pauliX] using h
      have hcomm := pauliRotationCLM_mul_pauliHermitianCLM (pauliZ k) (pauliX k) (-(Real.pi / 2))
      simp only [symplecticForm_pauliZ_left, pauliX_snd, Pi.single_eq_same, ZMod.val_one, pow_one,
        neg_one_mul, neg_neg] at hcomm
      have happ := DFunLike.congr_fun hcomm (pauliRotationCLM (pauliZ k) (Real.pi / 2) ψ)
      simp only [clm_mul_apply, pauliHermitianCLM_apply] at happ
      have hdouble : pauliRotationCLM (pauliZ k) (Real.pi / 2)
          (pauliRotationCLM (pauliZ k) (Real.pi / 2) ψ) = (-Complex.I) • pauliZOp k ψ := by
        have hadd := DFunLike.congr_fun (pauliRotationCLM_add (pauliZ k) (Real.pi / 2)
          (Real.pi / 2)).symm ψ
        simp only [clm_mul_apply, add_halves] at hadd
        rw [hadd, pauliRotationCLM_eq_cos_sub_sin]
        simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
      have hXZ : pauliXOp k (pauliZOp k ψ) = (-Complex.I) • pauliYOp k ψ := by
        have h1 := DFunLike.congr_fun (pauliHermitianOp_comp_comm (pauliX k) (pauliZ k)) ψ
        simp only [symplecticForm_pauliX_left, pauliZ_fst, Pi.single_eq_same, ZMod.val_one,
          pow_one, neg_one_smul, LinearMap.comp_apply, LinearMap.neg_apply,
          pauliHermitianOp_pauliX, pauliHermitianOp_pauliZ] at h1
        have h2 := DFunLike.congr_fun (pauliZOp_comp_pauliXOp_same (n := N) k) ψ
        simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h2
        rw [h1, h2, neg_smul]
      rw [pQubitUnitary, pauliRotationUnitary_symm, pauliRotationUnitary_apply,
        pauliRotationUnitary_apply, happ, hdouble, pauliHermitianOp_pauliX, map_smul, hXZ,
        smul_smul, hpAut, pauliHermitianOp_pauliY, ZMod.val_one, pow_one]
      congr 1
      simp [Complex.I_mul_I]
    · refine ⟨0, fun ψ ↦ ?_⟩
      have hpAut : (pAut i).1 (pauliX k) = pauliX k := by
        have h : (pAut i).1 (pauliX k) = (pGate i (originFrame N)).sTilde k :=
          symplecticAutBetweenFrames_apply_sTilde (originFrame N) (pGate i (originFrame N)) k
        simpa [hki] using h
      have hcomm := pauliRotationCLM_mul_pauliHermitianCLM (pauliZ i) (pauliX k) (-(Real.pi / 2))
      have hsymp0 : symplecticForm (pauliZ i) (pauliX k) = 0 := by simp [Ne.symm hki]
      rw [hsymp0] at hcomm
      simp only [ZMod.val_zero, pow_zero, one_mul] at hcomm
      have happ := DFunLike.congr_fun hcomm (pauliRotationCLM (pauliZ i) (Real.pi / 2) ψ)
      simp only [clm_mul_apply, pauliHermitianCLM_apply] at happ
      have hcancel : pauliRotationCLM (pauliZ i) (-(Real.pi / 2))
          (pauliRotationCLM (pauliZ i) (Real.pi / 2) ψ) = ψ :=
        DFunLike.congr_fun (pauliRotationCLM_neg_mul_self (pauliZ i) (Real.pi / 2)) ψ
      rw [hcancel] at happ
      simpa [pQubitUnitary, hpAut] using happ

/-- Single-qubit Hadamard operator $\frac{1}{\sqrt{2}}(Z_i + X_i)$ on `QubitSpace N`. -/
private noncomputable def hLinearMap {N : ℕ} (i : Fin N) : QubitSpace N →ₗ[ℂ] QubitSpace N :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (pauliZOp i + pauliXOp i)

private lemma hLinearMap_apply {N : ℕ} (i : Fin N) (ψ : QubitSpace N) :
    hLinearMap i ψ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (pauliZOp i ψ + pauliXOp i ψ) :=
  rfl

private lemma inv_sqrt_two_mul_self_complex :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2⁻¹ : ℂ) := by
  have hreal : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2⁻¹ : ℝ) := by
    rw [← mul_inv, ← sq, Real.sq_sqrt (by positivity)]
  simpa using congrArg (Complex.ofReal : ℝ → ℂ) hreal

private lemma pauliXOp_apply_pauliZOp_same {N : ℕ} (k : Fin N) (φ : QubitSpace N) :
    pauliXOp k (pauliZOp k φ) = -pauliZOp k (pauliXOp k φ) := by
  have hc := DFunLike.congr_fun (pauliHermitianOp_comp_comm (pauliX k) (pauliZ k)) φ
  simp only [symplecticForm_pauliX_left, pauliZ_fst, Pi.single_eq_same, ZMod.val_one, pow_one,
    neg_one_smul, LinearMap.comp_apply, LinearMap.neg_apply, pauliHermitianOp_pauliX,
    pauliHermitianOp_pauliZ] at hc
  exact hc

private lemma hLinearMap_apply_self {N : ℕ} (i : Fin N) (ψ : QubitSpace N) :
    hLinearMap i (hLinearMap i ψ) = ψ := by
  rw [hLinearMap_apply i ψ, map_smul, hLinearMap_apply, smul_smul,
    inv_sqrt_two_mul_self_complex, map_add, map_add, pauliZOp_apply_pauliZOp,
    pauliXOp_apply_pauliXOp, pauliXOp_apply_pauliZOp_same]
  refine PiLp.ext fun x ↦ ?_
  simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.neg_apply, smul_eq_mul]
  ring

private lemma isSymmetric_hLinearMap {N : ℕ} (i : Fin N) : (hLinearMap (N := N) i).IsSymmetric := by
  intro ψ φ
  rw [hLinearMap_apply, hLinearMap_apply]
  simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
    Complex.conj_ofReal, isSymmetric_pauliZOp i ψ φ, isSymmetric_pauliXOp i ψ φ]

private lemma norm_hLinearMap {N : ℕ} (i : Fin N) (ψ : QubitSpace N) :
    ‖hLinearMap i ψ‖ = ‖ψ‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), ← isSymmetric_hLinearMap i (hLinearMap i ψ) ψ,
    hLinearMap_apply_self i ψ, ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]

/-- Single-qubit Hadamard unitary $\mathrm{H}_i$ on `QubitSpace N`. -/
noncomputable def hQubitUnitary {N : ℕ} (i : Fin N) : QubitSpace N ≃ₗᵢ[ℂ] QubitSpace N where
  toLinearEquiv := LinearEquiv.ofInvolutive (hLinearMap i) (hLinearMap_apply_self i)
  norm_map' := norm_hLinearMap i

@[simp, grind =]
lemma hQubitUnitary_apply {N : ℕ} (i : Fin N) (ψ : QubitSpace N) :
    hQubitUnitary i ψ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (pauliZOp i ψ + pauliXOp i ψ) := by
  rfl

@[simp] lemma hQubitUnitary_symm {N : ℕ} (i : Fin N) :
    (hQubitUnitary (N := N) i).symm = hQubitUnitary i :=
  LinearIsometryEquiv.ext fun _ ↦ rfl

/-- `hQubitUnitary i` implements `hAut i`. -/
theorem cliffordConj_hQubitUnitary {N : ℕ} (i : Fin N) :
    CliffordConj (hQubitUnitary i) (hAut i) := by
  refine cliffordConj_of_pauliZ_pauliX (fun k ↦ ⟨0, fun ψ ↦ ?_⟩) (fun k ↦ ⟨0, fun ψ ↦ ?_⟩)
  · by_cases hki : k = i
    · subst hki
      have hhAut : (hAut k).1 (pauliZ k) = pauliX k := by
        have h : (hAut k).1 (pauliZ k) = (hGate k (originFrame N)).s k :=
          symplecticAutBetweenFrames_apply_s (originFrame N) (hGate k (originFrame N)) k
        simpa using h
      change hLinearMap k (pauliHermitianOp (pauliZ k) (hLinearMap k ψ)) = _
      rw [hhAut, pauliHermitianOp_pauliZ, pauliHermitianOp_pauliX, hLinearMap_apply k ψ, map_smul,
        map_smul, hLinearMap_apply, smul_smul, inv_sqrt_two_mul_self_complex]
      simp only [map_add, pauliZOp_apply_pauliZOp, pauliXOp_apply_pauliZOp_same,
        pauliXOp_apply_pauliXOp]
      refine PiLp.ext fun x ↦ ?_
      simp only [ZMod.val_zero, pow_zero, one_smul, PiLp.smul_apply, PiLp.add_apply,
        PiLp.neg_apply, smul_eq_mul]
      ring
    · have hhAut : (hAut i).1 (pauliZ k) = pauliZ k := by
        have h : (hAut i).1 (pauliZ k) = (hGate i (originFrame N)).s k :=
          symplecticAutBetweenFrames_apply_s (originFrame N) (hGate i (originFrame N)) k
        simpa [hki] using h
      have hcommZ : ∀ φ : QubitSpace N, pauliZOp k (pauliZOp i φ) = pauliZOp i (pauliZOp k φ) :=
        fun φ ↦ by
          simpa using DFunLike.congr_fun (pauliHermitianOp_comp_comm (pauliZ k) (pauliZ i)) φ
      have hcommX : ∀ φ : QubitSpace N, pauliZOp k (pauliXOp i φ) = pauliXOp i (pauliZOp k φ) :=
        fun φ ↦ by
          have hc := DFunLike.congr_fun (pauliHermitianOp_comp_comm (pauliZ k) (pauliX i)) φ
          have hs0 : symplecticForm (pauliZ k) (pauliX i) = 0 := by simp [hki]
          rw [hs0] at hc
          simpa using hc
      have hcommH : pauliZOp k (hLinearMap i ψ) = hLinearMap i (pauliZOp k ψ) := by
        rw [hLinearMap_apply, hLinearMap_apply, map_smul, map_add, hcommZ, hcommX]
      change hLinearMap i (pauliHermitianOp (pauliZ k) (hLinearMap i ψ)) = _
      rw [hhAut, pauliHermitianOp_pauliZ, hcommH, hLinearMap_apply_self, ZMod.val_zero, pow_zero,
        one_smul]
  · by_cases hki : k = i
    · subst hki
      have hhAut : (hAut k).1 (pauliX k) = pauliZ k := by
        have h : (hAut k).1 (pauliX k) = (hGate k (originFrame N)).sTilde k :=
          symplecticAutBetweenFrames_apply_sTilde (originFrame N) (hGate k (originFrame N)) k
        simpa using h
      change hLinearMap k (pauliHermitianOp (pauliX k) (hLinearMap k ψ)) = _
      rw [hhAut, pauliHermitianOp_pauliX, pauliHermitianOp_pauliZ, hLinearMap_apply k ψ, map_smul,
        map_smul, hLinearMap_apply, smul_smul, inv_sqrt_two_mul_self_complex]
      rw [map_add, map_add, map_add, pauliXOp_apply_pauliXOp, pauliXOp_apply_pauliZOp_same k ψ,
        map_neg, pauliZOp_apply_pauliZOp, map_neg,
        pauliXOp_apply_pauliZOp_same k (pauliXOp k ψ), neg_neg, pauliXOp_apply_pauliXOp]
      refine PiLp.ext fun x ↦ ?_
      simp only [ZMod.val_zero, pow_zero, one_smul, PiLp.smul_apply, PiLp.add_apply,
        PiLp.neg_apply, smul_eq_mul]
      ring
    · have hhAut : (hAut i).1 (pauliX k) = pauliX k := by
        have h : (hAut i).1 (pauliX k) = (hGate i (originFrame N)).sTilde k :=
          symplecticAutBetweenFrames_apply_sTilde (originFrame N) (hGate i (originFrame N)) k
        simpa [hki] using h
      have hcommZ : ∀ φ : QubitSpace N, pauliXOp k (pauliZOp i φ) = pauliZOp i (pauliXOp k φ) :=
        fun φ ↦ by
          have hc := DFunLike.congr_fun (pauliHermitianOp_comp_comm (pauliX k) (pauliZ i)) φ
          have hs0 : symplecticForm (pauliX k) (pauliZ i) = 0 := by simp [hki]
          rw [hs0] at hc
          simpa using hc
      have hcommX : ∀ φ : QubitSpace N, pauliXOp k (pauliXOp i φ) = pauliXOp i (pauliXOp k φ) :=
        fun φ ↦ by
          simpa using DFunLike.congr_fun (pauliHermitianOp_comp_comm (pauliX k) (pauliX i)) φ
      have hcommH : pauliXOp k (hLinearMap i ψ) = hLinearMap i (pauliXOp k ψ) := by
        rw [hLinearMap_apply, hLinearMap_apply, map_smul, map_add, hcommZ, hcommX]
      change hLinearMap i (pauliHermitianOp (pauliX k) (hLinearMap i ψ)) = _
      rw [hhAut, pauliHermitianOp_pauliX, hcommH, hLinearMap_apply_self, ZMod.val_zero, pow_zero,
        one_smul]

/-- Controlled-NOT bitstring involution on `Fin N → Bool` with control `i` and target `j`. -/
private def cxBitMap {N : ℕ} (i j : Fin N) (x : Fin N → Bool) : Fin N → Bool :=
  if x i then bitFlip j x else x

private lemma cxBitMap_involutive {N : ℕ} (i j : Fin N) (hij : i ≠ j) :
    Function.Involutive (cxBitMap i j) := by
  intro x
  dsimp only [cxBitMap]
  cases hxi : x i
  · simp [hxi]
  · have hflip_i : bitFlip j x i = true := by simp [bitFlip_eval, hij, hxi]
    simp [hflip_i]

/-- Two-qubit controlled-NOT unitary $\mathrm{CX}_{ij}$ on `QubitSpace N`. -/
noncomputable def cxQubitUnitary {N : ℕ} (i j : Fin N) (hij : i ≠ j) :
    QubitSpace N ≃ₗᵢ[ℂ] QubitSpace N :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (cxBitMap_involutive i j hij).toPerm

@[simp] lemma cxQubitUnitary_apply {N : ℕ} (i j : Fin N) (hij : i ≠ j) (ψ : QubitSpace N)
    (x : Fin N → Bool) :
    (cxQubitUnitary i j hij ψ).ofLp x = ψ.ofLp (if x i then bitFlip j x else x) := by
  change ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (cxBitMap_involutive i j hij).toPerm) ψ).ofLp x =
    ψ.ofLp (cxBitMap i j x)
  simp [LinearIsometryEquiv.piLpCongrLeft_apply]

@[simp] lemma cxQubitUnitary_symm {N : ℕ} (i j : Fin N) (hij : i ≠ j) :
    (cxQubitUnitary i j hij).symm = cxQubitUnitary i j hij := by
  refine LinearIsometryEquiv.ext fun ψ ↦ PiLp.ext fun x ↦ ?_
  change ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    (cxBitMap_involutive i j hij).toPerm).symm ψ).ofLp x = _
  simp [LinearIsometryEquiv.piLpCongrLeft_symm]
  rfl

/-- `cxQubitUnitary i j hij` fixes the all-zero computational basis state `ket (fun _ ↦ false)`. -/
@[simp] theorem cxQubitUnitary_ket_false {N : ℕ} (i j : Fin N) (hij : i ≠ j) :
    cxQubitUnitary i j hij (ket (fun _ ↦ false)) = ket (fun _ ↦ false) := by
  refine PiLp.ext fun x ↦ ?_
  rw [cxQubitUnitary_apply, ket_apply, ket_apply]
  by_cases hxi : x i = true
  · have hx_ne : x ≠ (fun _ ↦ false) := fun h ↦ by subst h; simp at hxi
    have hbf_ne : bitFlip j x ≠ (fun _ ↦ false) := fun h ↦ by
      have hi := congrFun h i
      simp [bitFlip_eval, hij, hxi] at hi
    simp [hxi, hx_ne, hbf_ne]
  · simp [hxi]

/-- Exact `+1`-sign conjugation action of `cxQubitUnitary i j hij` on `pauliZ k`. -/
theorem cxQubitUnitary_conj_pauliZ {N : ℕ} (i j : Fin N) (hij : i ≠ j) (k : Fin N)
    (ψ : QubitSpace N) :
    (cxQubitUnitary i j hij).symm (pauliHermitianOp (pauliZ k) (cxQubitUnitary i j hij ψ)) =
      pauliHermitianOp ((cxAut i j hij).1 (pauliZ k)) ψ := by
  rw [cxQubitUnitary_symm]
  have hcxAut : (cxAut i j hij).1 (pauliZ k) = (cxGate i j hij (originFrame N)).s k :=
    symplecticAutBetweenFrames_apply_s (originFrame N) (cxGate i j hij (originFrame N)) k
  rw [hcxAut]
  by_cases hkj : k = j
  · subst hkj
    have hsj : (cxGate i k hij (originFrame N)).s k = pauliZ k + pauliZ i := by simp
    rw [hsj, pauliHermitianOp_add_of_snd_eq_zero (by simp) (by simp)]
    refine PiLp.ext fun x ↦ ?_
    simp only [cxQubitUnitary_apply, pauliHermitianOp_pauliZ, pauliZOp_apply]
    by_cases hxi : x i = true
    · have hbf_i : bitFlip k x i = true := by simp [bitFlip_eval, hij, hxi]
      have hbf_k : bitFlip k x k = !x k := by simp
      simp only [hxi, ↓reduceIte, hbf_i, hbf_k, bitFlip_bitFlip]
      cases x k <;> simp [bitSpin_false, bitSpin_true]
    · simp only [Bool.not_eq_true] at hxi
      simp [hxi, bitSpin_false]
  · have hsk : (cxGate i j hij (originFrame N)).s k = pauliZ k := by simp [hkj]
    rw [hsk]
    refine PiLp.ext fun x ↦ ?_
    simp only [cxQubitUnitary_apply, pauliHermitianOp_pauliZ, pauliZOp_apply]
    by_cases hxi : x i = true
    · have hbf_i : bitFlip j x i = true := by simp [bitFlip_eval, hij, hxi]
      have hbf_k : bitFlip j x k = x k := by simp [bitFlip_eval, hkj]
      simp [hxi, hbf_i, hbf_k]
    · simp [hxi]

/-- Exact `+1`-sign conjugation action of `cxQubitUnitary i j hij` on `pauliX k`. -/
theorem cxQubitUnitary_conj_pauliX {N : ℕ} (i j : Fin N) (hij : i ≠ j) (k : Fin N)
    (ψ : QubitSpace N) :
    (cxQubitUnitary i j hij).symm (pauliHermitianOp (pauliX k) (cxQubitUnitary i j hij ψ)) =
      pauliHermitianOp ((cxAut i j hij).1 (pauliX k)) ψ := by
  rw [cxQubitUnitary_symm]
  have hcxAut : (cxAut i j hij).1 (pauliX k) = (cxGate i j hij (originFrame N)).sTilde k :=
    symplecticAutBetweenFrames_apply_sTilde (originFrame N) (cxGate i j hij (originFrame N)) k
  rw [hcxAut]
  by_cases hki : k = i
  · subst hki
    have hT : (cxGate k j hij (originFrame N)).sTilde k = pauliX k + pauliX j := by simp
    rw [hT, pauliHermitianOp_add_of_fst_eq_zero (by simp) (by simp)]
    refine PiLp.ext fun x ↦ ?_
    simp only [cxQubitUnitary_apply, pauliHermitianOp_pauliX, pauliXOp_apply]
    cases hxk : x k
    · have hbf_k : bitFlip k x k = true := by simp [hxk]
      simp only [Bool.false_eq_true, ↓reduceIte, hbf_k]
    · have hjk : bitFlip j x k = true := by simp [bitFlip_eval, hij, hxk]
      have hbf_k : bitFlip k (bitFlip j x) k = false := by simp [hjk]
      simp only [↓reduceIte, hbf_k, Bool.false_eq_true, bitFlip_comm k j x]
  · have hT : (cxGate i j hij (originFrame N)).sTilde k = pauliX k := by simp [hki]
    rw [hT]
    refine PiLp.ext fun x ↦ ?_
    simp only [cxQubitUnitary_apply, pauliHermitianOp_pauliX, pauliXOp_apply]
    cases hxi : x i
    · have hbf_i : bitFlip k x i = false := by simp [bitFlip_eval, Ne.symm hki, hxi]
      simp only [Bool.false_eq_true, ↓reduceIte, hbf_i]
    · have h2 : bitFlip k (bitFlip j x) i = true := by
        simp [bitFlip_eval, Ne.symm hki, hij, hxi]
      simp only [↓reduceIte, h2, bitFlip_comm j k x, bitFlip_bitFlip]

/-- `cxQubitUnitary i j hij` implements `cxAut i j hij`. -/
theorem cliffordConj_cxQubitUnitary {N : ℕ} (i j : Fin N) (hij : i ≠ j) :
    CliffordConj (cxQubitUnitary i j hij) (cxAut i j hij) :=
  cliffordConj_of_pauliZ_pauliX
    (fun k ↦ ⟨0, fun ψ ↦ by simpa using cxQubitUnitary_conj_pauliZ i j hij k ψ⟩)
    (fun k ↦ ⟨0, fun ψ ↦ by simpa using cxQubitUnitary_conj_pauliX i j hij k ψ⟩)

/-- Concrete Hilbert-space unitary on `QubitSpace N` realizing an elementary generator
`g : PfgGate N`. -/
noncomputable def PfgGate.toQubitUnitary {N : ℕ} (g : PfgGate N) :
    QubitSpace N ≃ₗᵢ[ℂ] QubitSpace N :=
  match g with
  | .cx i j hij => cxQubitUnitary i j hij
  | .h i => hQubitUnitary i
  | .p i => pQubitUnitary i

@[simp, grind =] lemma PfgGate.toQubitUnitary_cx {N : ℕ} (i j : Fin N) (hij : i ≠ j) :
    (PfgGate.cx i j hij).toQubitUnitary = cxQubitUnitary i j hij := by rfl
@[simp, grind =] lemma PfgGate.toQubitUnitary_h {N : ℕ} (i : Fin N) :
    (PfgGate.h i).toQubitUnitary = hQubitUnitary i := by rfl
@[simp, grind =] lemma PfgGate.toQubitUnitary_p {N : ℕ} (i : Fin N) :
    (PfgGate.p i).toQubitUnitary = pQubitUnitary i := by rfl

/-- Every elementary generator `g : PfgGate N` satisfies
`CliffordConj g.toQubitUnitary g.toSymplecticAut`. -/
theorem cliffordConj_pfgGate {N : ℕ} (g : PfgGate N) :
    CliffordConj g.toQubitUnitary g.toSymplecticAut := by
  cases g <;>
    simp [cliffordConj_cxQubitUnitary, cliffordConj_hQubitUnitary, cliffordConj_pQubitUnitary]

/-- Sequential Clifford unitary on `QubitSpace N` realized by executing `gates : List (PfgGate N)`
in circuit order (`g` acts first, followed by `gs`). -/
noncomputable def gateListQubitUnitary {N : ℕ} :
    List (PfgGate N) → (QubitSpace N ≃ₗᵢ[ℂ] QubitSpace N)
  | [] => 1
  | g :: gs => gateListQubitUnitary gs * g.toQubitUnitary

@[simp, grind =] lemma gateListQubitUnitary_nil {N : ℕ} :
    gateListQubitUnitary ([] : List (PfgGate N)) = 1 := by rfl

@[simp, grind =] lemma gateListQubitUnitary_cons {N : ℕ} (g : PfgGate N) (gs : List (PfgGate N)) :
    gateListQubitUnitary (g :: gs) = gateListQubitUnitary gs * g.toQubitUnitary := by rfl

@[simp] lemma gateListQubitUnitary_append {N : ℕ} (gs₁ gs₂ : List (PfgGate N)) :
    gateListQubitUnitary (gs₁ ++ gs₂) = gateListQubitUnitary gs₂ * gateListQubitUnitary gs₁ := by
  induction gs₁ with
  | nil => simp
  | cons g gs ih => simp [ih, mul_assoc]

private lemma frameEquivSymplecticAut_apply_gate {N : ℕ} (g : PfgGate N) (B : PauliFrame N) :
    frameEquivSymplecticAut N (g.apply B) = frameEquivSymplecticAut N B * g.toSymplecticAut := by
  apply (existsUnique_symplecticAut_smul_eq (originFrame N) (g.apply B)).unique
  · exact frameEquivSymplecticAut_smul_originFrame (g.apply B)
  · rw [g.apply_eq_conj B]
    nth_rw 4 [← frameEquivSymplecticAut_smul_originFrame B]
    rw [← mul_smul]
    congr 1
    group

/-- Cumulative Clifford conjugation theorem along a $\mathrm{PFG}_N$ gate sequence: if `W`
implements `frameEquivSymplecticAut N B`, then `gateListQubitUnitary gates * W` implements
`frameEquivSymplecticAut N (applyGateList gates B)`. -/
theorem cliffordConj_gateListQubitUnitary_mul {N : ℕ} (gates : List (PfgGate N))
    {B : PauliFrame N} {W : QubitSpace N ≃ₗᵢ[ℂ] QubitSpace N}
    (hW : CliffordConj W (frameEquivSymplecticAut N B)) :
    CliffordConj (gateListQubitUnitary gates * W)
      (frameEquivSymplecticAut N (applyGateList gates B)) := by
  induction gates generalizing B W with
  | nil => simpa using hW
  | cons g gs ih =>
    have hstep : CliffordConj (g.toQubitUnitary * W) (frameEquivSymplecticAut N (g.apply B)) := by
      rw [frameEquivSymplecticAut_apply_gate]
      exact hW.mul (cliffordConj_pfgGate g)
    simpa [mul_assoc] using ih hstep

/-- Starting from `originFrame N`, `gateListQubitUnitary gates` implements
`frameEquivSymplecticAut N (applyGateList gates (originFrame N))`. -/
theorem cliffordConj_gateListQubitUnitary_originFrame {N : ℕ} (gates : List (PfgGate N)) :
    CliffordConj (gateListQubitUnitary gates)
      (frameEquivSymplecticAut N (applyGateList gates (originFrame N))) := by
  have hf0 : frameEquivSymplecticAut N (originFrame N) = 1 :=
    (existsUnique_symplecticAut_smul_eq (originFrame N) (originFrame N)).unique
      (frameEquivSymplecticAut_smul_originFrame _) (one_smul _ _)
  have h1 : CliffordConj (1 : QubitSpace N ≃ₗᵢ[ℂ] QubitSpace N)
      (frameEquivSymplecticAut N (originFrame N)) := hf0 ▸ cliffordConj_one
  simpa using cliffordConj_gateListQubitUnitary_mul gates h1

/-- General relative symplectic action of `gateListQubitUnitary gates` from any frame $B$:
`gateListQubitUnitary gates` implements
`(frameEquivSymplecticAut N B)⁻¹ * frameEquivSymplecticAut N (applyGateList gates B)`. -/
theorem cliffordConj_gateListQubitUnitary {N : ℕ} (gates : List (PfgGate N)) (B : PauliFrame N) :
    CliffordConj (gateListQubitUnitary gates)
      ((frameEquivSymplecticAut N B)⁻¹ * frameEquivSymplecticAut N (applyGateList gates B)) := by
  rcases exists_gateList_applyGateList_eq (originFrame N) B with ⟨g₀, hg₀⟩
  have hW : CliffordConj (gateListQubitUnitary g₀) (frameEquivSymplecticAut N B) := by
    rw [← hg₀]
    exact cliffordConj_gateListQubitUnitary_originFrame g₀
  have hmul := cliffordConj_gateListQubitUnitary_mul gates hW
  have hcancel := hW.inv.mul hmul
  simpa [mul_assoc] using hcancel

/-- Path-equivalence theorem in $\mathrm{PFG}_N$: any two gate sequences `gates₁` and `gates₂`
connecting the same pair of Pauli frames $B_1 \to B_2$ map to Clifford unitaries on `QubitSpace N`
that are equal up to right-multiplication by a Pauli operator and a unit scalar phase. -/
theorem exists_pauli_gateListQubitUnitary_of_same_endpoint {N : ℕ} {B₁ B₂ : PauliFrame N}
    {gates₁ gates₂ : List (PfgGate N)} (h₁ : applyGateList gates₁ B₁ = B₂)
    (h₂ : applyGateList gates₂ B₁ = B₂) :
    ∃ (r : PauliSpace N) (ω : ℂ), ‖ω‖ = 1 ∧
      ∀ ψ : QubitSpace N,
        gateListQubitUnitary gates₂ ψ =
          ω • gateListQubitUnitary gates₁ (pauliHermitianOp r ψ) := by
  have hc₁ := cliffordConj_gateListQubitUnitary gates₁ B₁
  have hc₂ := cliffordConj_gateListQubitUnitary gates₂ B₁
  rw [h₁] at hc₁
  rw [h₂] at hc₂
  exact (cliffordConj_same_iff_exists_pauli hc₁).mp hc₂

/-- Hilbert-space forward-backward conjugation law (Eq. 14 repaired): under
$B = V_B^\dagger B_0 V_B$ (Eq. 12), the backward action $V_B^\dagger V_g^\dagger A V_g V_B$ equals
the forward action $U (V_B^\dagger A V_B) U^\dagger$ of $U = V_B^\dagger V_g^\dagger V_B$. -/
theorem backward_conj_eq_forward_conj_unitary {N : ℕ}
    (V_B V_g : QubitSpace N ≃ₗᵢ[ℂ] QubitSpace N) (A : QubitSpace N →ₗ[ℂ] QubitSpace N)
    (ψ : QubitSpace N) :
    let U := V_B.symm * V_g.symm * V_B
    U (V_B.symm (A (V_B (U.symm ψ)))) = V_B.symm (V_g.symm (A (V_g (V_B ψ)))) := by
  intro U
  change V_B.symm (V_g.symm (V_B (V_B.symm (A (V_B (V_B.symm (V_g (V_B ψ)))))))) = _
  simp

/-- Hilbert-space counterexample to the literal conjugation order on `circsynth_paper.tex:271`
($V_g^{\mathrm{backward}} = (V_B V_g V_B^\dagger)^{\mathrm{forward}}$): for $N = 1$,
$V_B = \mathrm{H}_0 \mathrm{P}_0$, and the Hermitian gate $V_g = \mathrm{H}_0$, the forward action
of $U_{\mathrm{lit}} = V_B V_g V_B^\dagger$ on $V_B^\dagger Z_0 V_B$ is not even a scalar multiple
of the backward action $V_B^\dagger V_g^\dagger Z_0 V_g V_B$. -/
theorem not_backward_conj_eq_literal_forward_unitary :
    let V_B : QubitSpace 1 ≃ₗᵢ[ℂ] QubitSpace 1 := hQubitUnitary (0 : Fin 1) * pQubitUnitary 0
    let V_g : QubitSpace 1 ≃ₗᵢ[ℂ] QubitSpace 1 := hQubitUnitary (0 : Fin 1)
    let U_lit : QubitSpace 1 ≃ₗᵢ[ℂ] QubitSpace 1 := V_B * V_g * V_B.symm
    ¬ ∃ ω : ℂ, ∀ ψ : QubitSpace 1,
      U_lit (V_B.symm (pauliHermitianOp (pauliZ 0) (V_B (U_lit.symm ψ)))) =
        ω • V_B.symm (V_g.symm (pauliHermitianOp (pauliZ 0) (V_g (V_B ψ)))) := by
  intro V_B V_g U_lit ⟨ω, hω⟩
  have hVB : CliffordConj V_B (pAut (0 : Fin 1) * hAut 0) :=
    (cliffordConj_pQubitUnitary 0).mul (cliffordConj_hQubitUnitary 0)
  have hVg : CliffordConj V_g (hAut (0 : Fin 1)) := cliffordConj_hQubitUnitary 0
  have hhh : hAut (0 : Fin 1) * hAut 0 = 1 := by
    apply (existsUnique_symplecticAut_smul_eq (originFrame 1) (originFrame 1)).unique
    · rw [mul_smul]
      have h1 : hAut (0 : Fin 1) • originFrame 1 = hGate 0 (originFrame 1) :=
        symplecticAutBetweenFrames_smul (originFrame 1) (hGate 0 (originFrame 1))
      rw [h1]
      have h2 := hGate_eq_conj_hAut (0 : Fin 1) (hGate 0 (originFrame 1))
      rw [hGate_involutive] at h2
      have hγ : frameEquivSymplecticAut 1 (hGate (0 : Fin 1) (originFrame 1)) = hAut 0 :=
        (existsUnique_symplecticAut_smul_eq (originFrame 1) (hGate 0 (originFrame 1))).unique
          (frameEquivSymplecticAut_smul_originFrame _) h1
      rw [hγ] at h2
      have hsimp : hAut (0 : Fin 1) * hAut 0 * (hAut 0)⁻¹ = hAut 0 := by group
      rw [hsimp] at h2
      exact h2.symm
    · exact one_smul _ _
  have hhZ : (hAut (0 : Fin 1)).1 (pauliZ 0) = pauliX 0 := by
    have h : (hAut (0 : Fin 1)).1 (pauliZ 0) = (hGate 0 (originFrame 1)).s 0 :=
      symplecticAutBetweenFrames_apply_s (originFrame 1) (hGate 0 (originFrame 1)) 0
    simpa using h
  have hhX : (hAut (0 : Fin 1)).1 (pauliX 0) = pauliZ 0 := by
    have h : (hAut (0 : Fin 1)).1 (pauliX 0) = (hGate 0 (originFrame 1)).sTilde 0 :=
      symplecticAutBetweenFrames_apply_sTilde (originFrame 1) (hGate 0 (originFrame 1)) 0
    simpa using h
  have hpZ : (pAut (0 : Fin 1)).1 (pauliZ 0) = pauliZ 0 := by
    have h : (pAut (0 : Fin 1)).1 (pauliZ 0) = (pGate 0 (originFrame 1)).s 0 :=
      symplecticAutBetweenFrames_apply_s (originFrame 1) (pGate 0 (originFrame 1)) 0
    simpa using h
  have hpX : (pAut (0 : Fin 1)).1 (pauliX 0) = pauliZ 0 + pauliX 0 := by
    have h : (pAut (0 : Fin 1)).1 (pauliX 0) = (pGate 0 (originFrame 1)).sTilde 0 :=
      symplecticAutBetweenFrames_apply_sTilde (originFrame 1) (pGate 0 (originFrame 1)) 0
    simpa using h
  have hBackConj : CliffordConj (V_g * V_B) (pAut (0 : Fin 1) * hAut 0 * hAut 0) :=
    hVB.mul hVg
  have hBackZ : ((pAut (0 : Fin 1) * hAut 0 * hAut 0).1) (pauliZ 0) = pauliZ 0 := by
    rw [mul_assoc, hhh, mul_one, hpZ]
  rcases (cliffordConj_def _ _).mp hBackConj (pauliZ 0) with ⟨sB, hsB⟩
  rw [hBackZ] at hsB
  have hsymm_eq_inv : ∀ W : QubitSpace 1 ≃ₗᵢ[ℂ] QubitSpace 1, W.symm = W⁻¹ := fun _ ↦ rfl
  have hmul_apply : ∀ (A B : QubitSpace 1 ≃ₗᵢ[ℂ] QubitSpace 1) (ψ : QubitSpace 1),
      (A * B) ψ = A (B ψ) := fun _ _ _ ↦ rfl
  have hU_aux : ∀ A B : QubitSpace 1 ≃ₗᵢ[ℂ] QubitSpace 1,
      A * (A * B * A⁻¹)⁻¹ = A * (A * (B⁻¹ * A⁻¹)) := fun A B ↦ by group
  have hU_symm_conj : CliffordConj (V_B * U_lit.symm)
      ((pAut (0 : Fin 1) * hAut 0)⁻¹ * (hAut 0)⁻¹ *
        (pAut 0 * hAut 0) * (pAut 0 * hAut 0)) := by
    have hU : V_B * U_lit.symm = V_B * (V_B * (V_g⁻¹ * V_B⁻¹)) := by
      rw [hsymm_eq_inv U_lit]
      dsimp only [U_lit]
      rw [hsymm_eq_inv V_B]
      exact hU_aux V_B V_g
    rw [hU]
    have h1 := hVB.inv.mul hVg.inv
    have h2 := h1.mul hVB
    have h3 := h2.mul hVB
    simpa [mul_assoc] using h3
  have hsymp_mul : ∀ (a b : SymplecticAut 1) (q : PauliSpace 1),
      (a * b).1 q = a.1 (b.1 q) := fun _ _ _ ↦ rfl
  have hγZ : ((pAut (0 : Fin 1) * hAut 0).1) (pauliZ 0) = pauliZ 0 + pauliX 0 := by
    rw [hsymp_mul, hhZ, hpX]
  have hγX : ((pAut (0 : Fin 1) * hAut 0).1) (pauliX 0) = pauliZ 0 := by
    rw [hsymp_mul, hhX, hpZ]
  have hγY : ((pAut (0 : Fin 1) * hAut 0).1) (pauliZ 0 + pauliX 0) = pauliX 0 := by
    rw [map_add, hγZ, hγX]
    ext i <;> simp [CharTwo.add_self_eq_zero]
  have hγinvZ : ((pAut (0 : Fin 1) * hAut 0)⁻¹.1) (pauliZ 0) = pauliX 0 := by
    have h := congrArg (fun q ↦ (pAut (0 : Fin 1) * hAut 0)⁻¹.1 q) hγX
    have hcancel : ((pAut (0 : Fin 1) * hAut 0)⁻¹ * (pAut 0 * hAut 0)).1 (pauliX 0) = pauliX 0 := by
      rw [inv_mul_cancel]; rfl
    rw [hsymp_mul] at hcancel
    exact h.symm.trans hcancel
  have hhinv : (hAut (0 : Fin 1))⁻¹ = hAut 0 := by
    rw [inv_eq_iff_mul_eq_one, hhh]
  have hLitZ : (((pAut (0 : Fin 1) * hAut 0)⁻¹ * (hAut 0)⁻¹ *
      (pAut 0 * hAut 0) * (pAut 0 * hAut 0)).1) (pauliZ 0) = pauliX 0 := by
    rw [hhinv, hsymp_mul, hsymp_mul, hsymp_mul, hγZ, hγY, hhX, hγinvZ]
  rcases (cliffordConj_def _ _).mp hU_symm_conj (pauliZ 0) with ⟨sL, hsL⟩
  rw [hLitZ] at hsL
  let x₀ : Fin 1 → Bool := fun _ ↦ false
  have h0 := hω (ket x₀)
  have hsymm_mul : ∀ A B : QubitSpace 1 ≃ₗᵢ[ℂ] QubitSpace 1,
      (A * B).symm = B.symm * A.symm := fun A B ↦ by
    rw [hsymm_eq_inv, hsymm_eq_inv A, hsymm_eq_inv B, mul_inv_rev]
  have hlhs_eq : U_lit (V_B.symm (pauliHermitianOp (pauliZ 0) (V_B (U_lit.symm (ket x₀))))) =
      ((-1 : ℂ) ^ sL.val) • pauliHermitianOp (pauliX 0) (ket x₀) := by
    have hstep := hsL (ket x₀)
    rw [hsymm_mul V_B U_lit.symm, LinearIsometryEquiv.symm_symm, hmul_apply, hmul_apply] at hstep
    exact hstep
  have hrhs_eq : V_B.symm (V_g.symm (pauliHermitianOp (pauliZ 0) (V_g (V_B (ket x₀))))) =
      ((-1 : ℂ) ^ sB.val) • pauliHermitianOp (pauliZ 0) (ket x₀) := by
    have hstep := hsB (ket x₀)
    rw [hsymm_mul V_g V_B, hmul_apply, hmul_apply] at hstep
    exact hstep
  rw [hlhs_eq, hrhs_eq, pauliHermitianOp_pauliX, pauliHermitianOp_pauliZ,
    pauliXOp_ket, pauliZOp_ket] at h0
  have heval := congrFun (congrArg WithLp.ofLp h0) (bitFlip 0 x₀)
  have hne : bitFlip (0 : Fin 1) x₀ ≠ x₀ := by
    intro h
    exact Bool.noConfusion (congrFun h 0)
  simp only [PiLp.smul_apply, smul_eq_mul, ket_apply, ↓reduceIte, hne, mul_zero, mul_one] at heval
  exact pow_ne_zero sL.val (by norm_num : (-1 : ℂ) ≠ 0) heval

end Papers.arxiv_2103_08602
