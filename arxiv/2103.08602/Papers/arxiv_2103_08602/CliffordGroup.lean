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

public import Papers.arxiv_2103_08602.FrameGraph

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Pauli Unitaries, Signed-Frame Residual Operators, and the Clifford Factor Group

This module formalizes the Hilbert-space realization of the Clifford-to-symplectic correspondence
from Section 3.1 of `arXiv:2103.08602v2`:
1. Multi-qubit Pauli unitaries `pauliUnitary` on `QuantumInformation.QubitSpace N` and the
   product phase-and-sign law `exists_sign_pauliHermitianOp_comp`;
2. The Heisenberg Clifford conjugation relation `CliffordConj`
   ($V^\dagger P_p V = \pm P_{\gamma(p)}$), the right-multiplication Pauli sign identity
   `conj_mul_pauliUnitary` and `cliffordConj_mul_pauliUnitary` (Eq. 10), and the signed-frame
   residual Pauli sign laws `signedFrame_conj_pauliZ` and `signedFrame_conj_pauliX` (Eqs. 12–13);
3. Irreducibility of the Pauli operator algebra (`exists_unit_smul_of_commute_pauliZ_pauliX`),
   proving that the kernel of the Clifford-to-symplectic projection consists precisely of Pauli
   unitaries up to a unit scalar phase (`existsUnique_pauli_of_cliffordConj_one`), and that two
   Clifford unitaries induce the same symplectic automorphism if and only if they differ by right
   multiplication by a Pauli unitary up to a unit scalar phase
   (`cliffordConj_same_iff_exists_pauli`).

## Main declarations

- `Papers.«arxiv-2103.08602».pauliUnitary`,
  `Papers.«arxiv-2103.08602».exists_sign_pauliHermitianOp_comp`
- `Papers.«arxiv-2103.08602».CliffordConj`,
  `Papers.«arxiv-2103.08602».conj_mul_pauliUnitary`,
  `Papers.«arxiv-2103.08602».cliffordConj_mul_pauliUnitary`,
  `Papers.«arxiv-2103.08602».signedFrame_conj_pauliZ`,
  `Papers.«arxiv-2103.08602».signedFrame_conj_pauliX`
- `Papers.«arxiv-2103.08602».existsUnique_pauli_of_cliffordConj_one`,
  `Papers.«arxiv-2103.08602».cliffordConj_same_iff_exists_pauli`

## Source correspondence

- `circsynth_paper.tex` (`arXiv:2103.08602v2`):
  - Section 3.1, Eq. (10) and lines 221–227: `CliffordConj`, `conj_mul_pauliUnitary`,
    `cliffordConj_mul_pauliUnitary`, `existsUnique_pauli_of_cliffordConj_one`,
    `cliffordConj_same_iff_exists_pauli`
  - Section 3.1, Eqs. (12)–(13) (`\label{eq:frametoclif}`, `\label{eq:respauli}`) and lines
    246–258: `pauliHermitianOp_conj_s_residualPauli`,
    `pauliHermitianOp_conj_sTilde_residualPauli`, `signedFrame_conj_pauliZ`,
    `signedFrame_conj_pauliX`
-/

public section

open scoped InnerProductSpace
open QuantumInformation

namespace Papers.arxiv_2103_08602

private lemma zmod_two_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z <;> [left; right] <;> rfl

@[simp]
private lemma zmod_two_val_one : (1 : ZMod 2).val = 1 :=
  rfl

@[simp]
private lemma zmod_two_one_add_one : (1 : ZMod 2) + 1 = 0 :=
  rfl

/-! ### 1. Multi-Qubit Pauli Unitaries and Product Composition Law -/

/-- Every Hermitian Pauli operator preserves the Hilbert-space norm on `QubitSpace N`. -/
@[simp] theorem norm_pauliHermitianOp {N : ℕ} (p : PauliSpace N) (ψ : QubitSpace N) :
    ‖pauliHermitianOp p ψ‖ = ‖ψ‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), ← isSymmetric_pauliHermitianOp p (pauliHermitianOp p ψ) ψ,
    pauliHermitianOp_apply_pauliHermitianOp p ψ, ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]

/-- `pauliHermitianOp p` bundled as a $\mathbb{C}$-linear unitary on `QubitSpace N`. -/
noncomputable def pauliUnitary {N : ℕ} (p : PauliSpace N) :
    QubitSpace N ≃ₗᵢ[ℂ] QubitSpace N where
  toLinearEquiv := LinearEquiv.ofInvolutive (pauliHermitianOp p)
    (pauliHermitianOp_apply_pauliHermitianOp p)
  norm_map' := norm_pauliHermitianOp p

@[simp, grind =] lemma pauliUnitary_apply {N : ℕ} (p : PauliSpace N) (ψ : QubitSpace N) :
    pauliUnitary p ψ = pauliHermitianOp p ψ := by rfl

@[simp] lemma pauliUnitary_symm {N : ℕ} (p : PauliSpace N) :
    (pauliUnitary p).symm = pauliUnitary p :=
  LinearIsometryEquiv.ext fun _ ↦ rfl

@[simp] lemma pauliUnitary_inv {N : ℕ} (p : PauliSpace N) :
    (pauliUnitary p)⁻¹ = pauliUnitary p :=
  LinearIsometryEquiv.ext fun _ ↦ rfl

@[simp] lemma pauliUnitary_mul_self {N : ℕ} (p : PauliSpace N) :
    pauliUnitary p * pauliUnitary p = 1 :=
  LinearIsometryEquiv.ext fun ψ ↦ pauliHermitianOp_apply_pauliHermitianOp p ψ

@[simp] lemma pauliUnitary_zero {N : ℕ} :
    pauliUnitary (0 : PauliSpace N) = 1 :=
  LinearIsometryEquiv.ext fun ψ ↦ by
    change pauliHermitianOp 0 ψ = ψ
    simp

/-- Multiplication of $\pm 1$ powers indexed by `ZMod 2`. -/
lemma neg_one_pow_zmod_mul (a b : ZMod 2) :
    (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val = (-1 : ℂ) ^ (a + b).val := by
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one b with rfl | rfl <;> simp

private def pauliSiteSign (z₁ x₁ z₂ x₂ : ZMod 2) : ZMod 2 :=
  if (z₁, x₁, z₂, x₂) = (0, 1, 1, 0) ∨ (z₁, x₁, z₂, x₂) = (1, 1, 0, 1) ∨
      (z₁, x₁, z₂, x₂) = (1, 0, 1, 1) then 1 else 0

private lemma pauliSiteFactor_mul_eq (z₁ x₁ z₂ x₂ : ZMod 2) (b : Bool) :
    pauliSiteFactor z₁ x₁ b * pauliSiteFactor z₂ x₂ (if x₁ = 1 then !b else b) =
      ((-1 : ℂ) ^ (pauliSiteSign z₁ x₁ z₂ x₂).val * Complex.I ^ (z₁ * x₂ + x₁ * z₂).val) *
        pauliSiteFactor (z₁ + z₂) (x₁ + x₂) b := by
  rcases zmod_two_eq_zero_or_one z₁ with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one x₁ with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one z₂ with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one x₂ with rfl | rfl <;> cases b <;>
    simp [pauliSiteSign]

private lemma cond_not_cond_not' (a b : ZMod 2) (x : Bool) :
    (if b = 1 then !(if a = 1 then !x else x) else (if a = 1 then !x else x)) =
      (if a + b = 1 then !x else x) := by
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one b with rfl | rfl <;> cases x <;> rfl

/-- Product composition law for `pauliHermitianOp`: for all $p, q \in \mathcal{P}_N$, there exists
a sign bit $s \in \mathbb{F}_2$ such that $P_p \circ P_q = ((-1)^s i^{\lambda(p, q)}) P_{p+q}$. -/
theorem exists_sign_pauliHermitianOp_comp {N : ℕ} (p q : PauliSpace N) :
    ∃ s : ZMod 2, pauliHermitianOp p ∘ₗ pauliHermitianOp q =
      ((-1 : ℂ) ^ s.val * Complex.I ^ (symplecticForm p q).val) • pauliHermitianOp (p + q) := by
  have hI : ∀ a b : ZMod 2, Complex.I ^ a.val * Complex.I ^ b.val =
      (-1 : ℂ) ^ (a * b).val * Complex.I ^ (a + b).val := fun a b ↦ by
    rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
      rcases zmod_two_eq_zero_or_one b with rfl | rfl <;> simp
  have hprod : ∃ s : ZMod 2,
      (∏ i : Fin N, ((-1 : ℂ) ^ (pauliSiteSign (p.1 i) (p.2 i) (q.1 i) (q.2 i)).val *
        Complex.I ^ (p.1 i * q.2 i + p.2 i * q.1 i).val)) =
      (-1 : ℂ) ^ s.val * Complex.I ^ (symplecticForm p q).val := by
    rw [symplecticForm_def]
    suffices ∀ S : Finset (Fin N), ∃ s : ZMod 2,
        (∏ i ∈ S, ((-1 : ℂ) ^ (pauliSiteSign (p.1 i) (p.2 i) (q.1 i) (q.2 i)).val *
          Complex.I ^ (p.1 i * q.2 i + p.2 i * q.1 i).val)) =
        (-1 : ℂ) ^ s.val * Complex.I ^ (∑ i ∈ S, (p.1 i * q.2 i + p.2 i * q.1 i)).val from
      this Finset.univ
    intro S; classical
    induction S using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert a s ha ih =>
      rcases ih with ⟨s₂, hs₂⟩
      let s₁ := pauliSiteSign (p.1 a) (p.2 a) (q.1 a) (q.2 a)
      let ba := p.1 a * q.2 a + p.2 a * q.1 a
      let bs := ∑ i ∈ s, (p.1 i * q.2 i + p.2 i * q.1 i)
      refine ⟨s₁ + s₂ + ba * bs, ?_⟩
      rw [Finset.prod_insert ha, Finset.sum_insert ha, hs₂]
      calc
        ((-1 : ℂ) ^ s₁.val * Complex.I ^ ba.val) * ((-1 : ℂ) ^ s₂.val * Complex.I ^ bs.val)
          = ((-1 : ℂ) ^ s₁.val * (-1 : ℂ) ^ s₂.val) * (Complex.I ^ ba.val * Complex.I ^ bs.val) :=
            by ring
        _ = (-1 : ℂ) ^ (s₁ + s₂).val * ((-1 : ℂ) ^ (ba * bs).val * Complex.I ^ (ba + bs).val) := by
            rw [neg_one_pow_zmod_mul, hI]
        _ = ((-1 : ℂ) ^ (s₁ + s₂).val * (-1 : ℂ) ^ (ba * bs).val) *
              Complex.I ^ (ba + bs).val := by ring
        _ = (-1 : ℂ) ^ (s₁ + s₂ + ba * bs).val * Complex.I ^ (ba + bs).val := by
            rw [neg_one_pow_zmod_mul]
  rcases hprod with ⟨s, hs⟩
  refine ⟨s, ?_⟩
  ext ψ x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul,
    pauliHermitianOp_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply]
  have hshift :
      (fun i : Fin N ↦
        if q.2 i = 1 then !(if p.2 i = 1 then !x i else x i)
        else (if p.2 i = 1 then !x i else x i)) =
      (fun i : Fin N ↦ if p.2 i + q.2 i = 1 then !x i else x i) := by
    ext i
    exact cond_not_cond_not' (p.2 i) (q.2 i) (x i)
  have hfactors :
      (∏ i : Fin N, pauliSiteFactor (p.1 i) (p.2 i) (x i)) *
        (∏ i : Fin N, pauliSiteFactor (q.1 i) (q.2 i) (if p.2 i = 1 then !x i else x i)) =
      ((-1 : ℂ) ^ s.val * Complex.I ^ (symplecticForm p q).val) *
        (∏ i : Fin N, pauliSiteFactor (p.1 i + q.1 i) (p.2 i + q.2 i) (x i)) := by
    rw [← Finset.prod_mul_distrib, ← hs, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact pauliSiteFactor_mul_eq (p.1 i) (p.2 i) (q.1 i) (q.2 i) (x i)
  rw [hshift, ← mul_assoc, hfactors, mul_assoc]

/-! ### 2. Heisenberg Clifford Conjugation and Signed-Frame Residual Operators -/

/-- Heisenberg Clifford conjugation relation: a unitary $V$ on `QubitSpace N` implements the
symplectic automorphism $\gamma \in \mathrm{Sp}(2N, \mathbb{F}_2)$ if for all $p \in \mathcal{P}_N$
there is a sign bit $s \in \mathbb{F}_2$ such that $V^\dagger P_p V = (-1)^s P_{\gamma(p)}$. -/
def CliffordConj {N : ℕ} (V : QubitSpace N ≃ₗᵢ[ℂ] QubitSpace N) (γ : SymplecticAut N) : Prop :=
  ∀ p : PauliSpace N, ∃ s : ZMod 2, ∀ ψ : QubitSpace N,
    V.symm (pauliHermitianOp p (V ψ)) = ((-1 : ℂ) ^ s.val) • pauliHermitianOp (γ.1 p) ψ

lemma cliffordConj_def {N : ℕ} (V : QubitSpace N ≃ₗᵢ[ℂ] QubitSpace N) (γ : SymplecticAut N) :
    CliffordConj V γ ↔
      ∀ p : PauliSpace N, ∃ s : ZMod 2, ∀ ψ : QubitSpace N,
        V.symm (pauliHermitianOp p (V ψ)) = ((-1 : ℂ) ^ s.val) • pauliHermitianOp (γ.1 p) ψ :=
  Iff.rfl

/-- The identity unitary implements $1 \in \mathrm{Sp}(2N, \mathbb{F}_2)$. -/
theorem cliffordConj_one {N : ℕ} :
    CliffordConj (1 : QubitSpace N ≃ₗᵢ[ℂ] QubitSpace N) (1 : SymplecticAut N) :=
  fun p ↦ ⟨0, fun ψ ↦ by
    change pauliHermitianOp p ψ = ((-1 : ℂ) ^ (0 : ZMod 2).val) • pauliHermitianOp p ψ
    simp⟩

/-- Every Pauli unitary `pauliUnitary r` implements the trivial symplectic automorphism $1$. -/
theorem cliffordConj_pauliUnitary {N : ℕ} (r : PauliSpace N) :
    CliffordConj (pauliUnitary r) 1 := by
  intro p
  refine ⟨symplecticForm p r, fun ψ ↦ ?_⟩
  simpa using DFunLike.congr_fun (pauliHermitianOp_conj p r) ψ

/-- Composition law for `CliffordConj`: if $V_1$ implements $\gamma_1$ and $V_2$ implements
$\gamma_2$, then the operator product $V_2 * V_1$ implements $\gamma_1 * \gamma_2$ (since
$(V_2 V_1)^\dagger P_p (V_2 V_1) = V_1^\dagger (V_2^\dagger P_p V_2) V_1$). -/
theorem CliffordConj.mul {N : ℕ} {V₁ V₂ : QubitSpace N ≃ₗᵢ[ℂ] QubitSpace N}
    {γ₁ γ₂ : SymplecticAut N} (h₁ : CliffordConj V₁ γ₁) (h₂ : CliffordConj V₂ γ₂) :
    CliffordConj (V₂ * V₁) (γ₁ * γ₂) := by
  intro p
  rcases h₂ p with ⟨s₂, hs₂⟩
  rcases h₁ (γ₂.1 p) with ⟨s₁, hs₁⟩
  refine ⟨s₂ + s₁, fun ψ ↦ ?_⟩
  change V₁.symm (V₂.symm (pauliHermitianOp p (V₂ (V₁ ψ)))) =
    ((-1 : ℂ) ^ (s₂ + s₁).val) • pauliHermitianOp (γ₁.1 (γ₂.1 p)) ψ
  rw [hs₂ (V₁ ψ), map_smul, hs₁ ψ, smul_smul, neg_one_pow_zmod_mul]

/-- Inverse law for `CliffordConj`: if $V$ implements $\gamma$, then $V^{-1} = V^\dagger$
implements $\gamma^{-1}$. -/
theorem CliffordConj.inv {N : ℕ} {V : QubitSpace N ≃ₗᵢ[ℂ] QubitSpace N}
    {γ : SymplecticAut N} (h : CliffordConj V γ) :
    CliffordConj V⁻¹ γ⁻¹ := by
  intro p
  rcases h (γ⁻¹.1 p) with ⟨s, hs⟩
  refine ⟨s, fun ψ ↦ ?_⟩
  change V (pauliHermitianOp p (V.symm ψ)) = ((-1 : ℂ) ^ s.val) • pauliHermitianOp (γ⁻¹.1 p) ψ
  have hγ : γ.1 (γ⁻¹.1 p) = p := by
    have hmul : (γ * γ⁻¹).1 p = (1 : SymplecticAut N).1 p := by simp
    exact hmul
  have happ := congrArg (fun φ ↦ ((-1 : ℂ) ^ s.val) • V φ) (hs (V.symm ψ))
  rw [V.apply_symm_apply ψ, V.apply_symm_apply, hγ, map_smul, smul_smul, neg_one_pow_zmod_mul,
    CharTwo.add_self_eq_zero, ZMod.val_zero, pow_zero, one_smul] at happ
  exact happ.symm

/-- Forward conjugation corollary: if `CliffordConj V γ`, then $V P_{\gamma(p)} V^\dagger =
\pm P_p$. -/
theorem CliffordConj.conj_forward {N : ℕ} {V : QubitSpace N ≃ₗᵢ[ℂ] QubitSpace N}
    {γ : SymplecticAut N} (h : CliffordConj V γ) (p : PauliSpace N) :
    ∃ s : ZMod 2, ∀ ψ : QubitSpace N,
      V (pauliHermitianOp (γ.1 p) (V.symm ψ)) = ((-1 : ℂ) ^ s.val) • pauliHermitianOp p ψ := by
  rcases h.inv (γ.1 p) with ⟨s, hs⟩
  have hγ : γ⁻¹.1 (γ.1 p) = p := by
    have hmul : (γ⁻¹ * γ).1 p = (1 : SymplecticAut N).1 p := by simp
    exact hmul
  refine ⟨s, fun ψ ↦ ?_⟩
  have hsψ : V (pauliHermitianOp (γ.1 p) (V.symm ψ)) =
      ((-1 : ℂ) ^ s.val) • pauliHermitianOp (γ⁻¹.1 (γ.1 p)) ψ := hs ψ
  rwa [hγ] at hsψ

/-- Right-multiplying a Clifford unitary $V$ implementing $\gamma$ by a Pauli unitary $P_q$ flips
the Heisenberg conjugation sign of $P_p$ by $(-1)^{\lambda(p, \gamma^{-1}(q))}$:
$(V P_q)^\dagger P_p (V P_q) = (-1)^{\lambda(p, \gamma^{-1}(q))} V^\dagger P_p V$. -/
theorem conj_mul_pauliUnitary {N : ℕ} {V : QubitSpace N ≃ₗᵢ[ℂ] QubitSpace N}
    {γ : SymplecticAut N} (hV : CliffordConj V γ) (p q : PauliSpace N) (ψ : QubitSpace N) :
    (V * pauliUnitary q).symm (pauliHermitianOp p ((V * pauliUnitary q) ψ)) =
      ((-1 : ℂ) ^ (symplecticForm p (γ⁻¹.1 q)).val) • V.symm (pauliHermitianOp p (V ψ)) := by
  rcases hV p with ⟨s, hs⟩
  have hsymp : symplecticForm (γ.1 p) q = symplecticForm p (γ⁻¹.1 q) := by
    have hq : q = γ.1 (γ⁻¹.1 q) := by
      have hmul : (γ * γ⁻¹).1 q = (1 : SymplecticAut N).1 q := by simp
      exact hmul.symm
    conv_lhs => rw [hq]
    exact symplecticForm_symplecticAut γ p (γ⁻¹.1 q)
  change pauliHermitianOp q (V.symm (pauliHermitianOp p (V (pauliHermitianOp q ψ)))) =
    ((-1 : ℂ) ^ (symplecticForm p (γ⁻¹.1 q)).val) • V.symm (pauliHermitianOp p (V ψ))
  rw [hs (pauliHermitianOp q ψ), hs ψ, map_smul, smul_smul]
  have hconj := DFunLike.congr_fun (pauliHermitianOp_conj (γ.1 p) q) ψ
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hconj
  rw [hconj, smul_smul, hsymp, mul_comm ((-1 : ℂ) ^ s.val)]

/-- Right-multiplying a Clifford unitary by `pauliUnitary q` preserves its induced symplectic
automorphism. -/
theorem cliffordConj_mul_pauliUnitary {N : ℕ} {V : QubitSpace N ≃ₗᵢ[ℂ] QubitSpace N}
    {γ : SymplecticAut N} (hV : CliffordConj V γ) (q : PauliSpace N) :
    CliffordConj (V * pauliUnitary q) γ := by
  simpa using (cliffordConj_pauliUnitary q).mul hV

/-- Conjugating the $i$-th stabilizer $P_{s_i}$ by `pauliHermitianOp (residualPauli B)` multiplies
it by $(-1)^{\mathrm{sgn}(\underline{s}_i)}$. -/
theorem pauliHermitianOp_conj_s_residualPauli {N : ℕ} (B : SignedPauliFrame N) (i : Fin N) :
    pauliHermitianOp (residualPauli B) ∘ₗ pauliHermitianOp (B.frame.s i) ∘ₗ
      pauliHermitianOp (residualPauli B) =
        ((-1 : ℂ) ^ (B.signS i).val) • pauliHermitianOp (B.frame.s i) := by
  rw [pauliHermitianOp_conj, symplecticForm_s_residualPauli]

/-- Conjugating the $i$-th destabilizer $P_{\tilde{s}_i}$ by `pauliHermitianOp (residualPauli B)`
multiplies it by $(-1)^{\mathrm{sgn}(\underline{\tilde{s}}_i)}$. -/
theorem pauliHermitianOp_conj_sTilde_residualPauli {N : ℕ} (B : SignedPauliFrame N) (i : Fin N) :
    pauliHermitianOp (residualPauli B) ∘ₗ pauliHermitianOp (B.frame.sTilde i) ∘ₗ
      pauliHermitianOp (residualPauli B) =
        ((-1 : ℂ) ^ (B.signSTilde i).val) • pauliHermitianOp (B.frame.sTilde i) := by
  rw [pauliHermitianOp_conj, symplecticForm_sTilde_residualPauli]

/-- Signed-frame stabilizer conjugation law: if $V_B$ maps `originFrame N` stabilizers $P_{Z_i}$
to $+P_{s_i}$, then $V_{\underline{B}} = V_B P_{\mathrm{residualPauli}(\underline{B})}$ satisfies
$V_{\underline{B}}^\dagger P_{Z_i} V_{\underline{B}} =
(-1)^{\mathrm{sgn}(\underline{s}_i)} P_{s_i}$. -/
theorem signedFrame_conj_pauliZ {N : ℕ} (B : SignedPauliFrame N)
    (V : QubitSpace N ≃ₗᵢ[ℂ] QubitSpace N)
    (hZ : ∀ i : Fin N, ∀ ψ : QubitSpace N,
      V.symm (pauliHermitianOp (pauliZ i) (V ψ)) = pauliHermitianOp (B.frame.s i) ψ)
    (i : Fin N) (ψ : QubitSpace N) :
    (V * pauliUnitary (residualPauli B)).symm
        (pauliHermitianOp (pauliZ i) ((V * pauliUnitary (residualPauli B)) ψ)) =
      ((-1 : ℂ) ^ (B.signS i).val) • pauliHermitianOp (B.frame.s i) ψ := by
  change pauliHermitianOp (residualPauli B)
      (V.symm (pauliHermitianOp (pauliZ i) (V (pauliHermitianOp (residualPauli B) ψ)))) =
    ((-1 : ℂ) ^ (B.signS i).val) • pauliHermitianOp (B.frame.s i) ψ
  rw [hZ i (pauliHermitianOp (residualPauli B) ψ)]
  exact DFunLike.congr_fun (pauliHermitianOp_conj_s_residualPauli B i) ψ

/-- Signed-frame destabilizer conjugation law: if $V_B$ maps `originFrame N` destabilizers
$P_{X_i}$ to $+P_{\tilde{s}_i}$, then
$V_{\underline{B}} = V_B P_{\mathrm{residualPauli}(\underline{B})}$ satisfies
$V_{\underline{B}}^\dagger P_{X_i} V_{\underline{B}} =
(-1)^{\mathrm{sgn}(\underline{\tilde{s}}_i)} P_{\tilde{s}_i}$. -/
theorem signedFrame_conj_pauliX {N : ℕ} (B : SignedPauliFrame N)
    (V : QubitSpace N ≃ₗᵢ[ℂ] QubitSpace N)
    (hX : ∀ i : Fin N, ∀ ψ : QubitSpace N,
      V.symm (pauliHermitianOp (pauliX i) (V ψ)) = pauliHermitianOp (B.frame.sTilde i) ψ)
    (i : Fin N) (ψ : QubitSpace N) :
    (V * pauliUnitary (residualPauli B)).symm
        (pauliHermitianOp (pauliX i) ((V * pauliUnitary (residualPauli B)) ψ)) =
      ((-1 : ℂ) ^ (B.signSTilde i).val) • pauliHermitianOp (B.frame.sTilde i) ψ := by
  change pauliHermitianOp (residualPauli B)
      (V.symm (pauliHermitianOp (pauliX i) (V (pauliHermitianOp (residualPauli B) ψ)))) =
    ((-1 : ℂ) ^ (B.signSTilde i).val) • pauliHermitianOp (B.frame.sTilde i) ψ
  rw [hX i (pauliHermitianOp (residualPauli B) ψ)]
  exact DFunLike.congr_fun (pauliHermitianOp_conj_sTilde_residualPauli B i) ψ

/-! ### 3. Irreducibility of the Pauli Algebra and the Clifford Factor Group $C_N / \mathcal{P}'$ -/

private lemma pauliZOp_ket {N : ℕ} (i : Fin N) (x : Fin N → Bool) :
    pauliZOp i (ket x) = (bitSpin (x i) : ℂ) • ket x := by
  ext y
  simp only [pauliZOp_apply, PiLp.smul_apply, ket_apply, smul_eq_mul]
  by_cases hyx : y = x
  · subst hyx; simp
  · simp [hyx]

private lemma pauliXOp_ket {N : ℕ} (i : Fin N) (x : Fin N → Bool) :
    pauliXOp i (ket x) = ket (bitFlip i x) := by
  ext y
  simp only [pauliXOp_apply, ket_apply]
  have hiff : bitFlip i y = x ↔ y = bitFlip i x :=
    ⟨fun h ↦ by rw [← h, bitFlip_bitFlip], fun h ↦ by rw [h, bitFlip_bitFlip]⟩
  by_cases hy : y = bitFlip i x
  · simp [hy]
  · simp [hy, mt hiff.mp hy]

private lemma bitSpin_sub_ne_zero_of_ne {b₁ b₂ : Bool} (h : b₁ ≠ b₂) :
    (bitSpin b₁ : ℂ) - (bitSpin b₂ : ℂ) ≠ 0 := by
  cases b₁ <;> cases b₂
  · exact False.elim (h rfl)
  · norm_num [bitSpin_false, bitSpin_true]
  · norm_num [bitSpin_false, bitSpin_true]
  · exact False.elim (h rfl)

private lemma ket_expansion {N : ℕ} (ψ : QubitSpace N) :
    ψ = ∑ x : Fin N → Bool, (ψ.ofLp x) • ket x := by
  suffices ∀ (S : Finset (Fin N → Bool)) (y : Fin N → Bool),
      (∑ x ∈ S, (ψ.ofLp x) • ket x).ofLp y = if y ∈ S then ψ.ofLp y else 0 by
    ext y
    have h := (this Finset.univ y).symm
    simp only [Finset.mem_univ, ↓reduceIte] at h
    exact h
  intro S y; classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ket_apply, ih]
    by_cases hya : y = a
    · subst hya; simp [ha]
    · simp [hya]

/-- Schur irreducibility of the $N$-qubit Pauli algebra: any unitary $W$ on `QubitSpace N` that
commutes with `pauliZOp i` and `pauliXOp i` for every $i : \mathrm{Fin}\,N$ is a unit-modulus
scalar multiple of the identity. -/
theorem exists_unit_smul_of_commute_pauliZ_pauliX {N : ℕ}
    (W : QubitSpace N ≃ₗᵢ[ℂ] QubitSpace N)
    (hZ : ∀ i : Fin N, ∀ ψ : QubitSpace N, W (pauliZOp i ψ) = pauliZOp i (W ψ))
    (hX : ∀ i : Fin N, ∀ ψ : QubitSpace N, W (pauliXOp i ψ) = pauliXOp i (W ψ)) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ ∀ ψ : QubitSpace N, W ψ = ω • ψ := by
  have hdiag_zero : ∀ (x y : Fin N → Bool), y ≠ x → (W (ket x)).ofLp y = 0 := by
    intro x y hyx
    rcases Function.ne_iff.mp hyx with ⟨i, hi⟩
    have h1 := congrFun (congrArg WithLp.ofLp (hZ i (ket x))) y
    rw [pauliZOp_ket, map_smul, PiLp.smul_apply, smul_eq_mul, pauliZOp_apply] at h1
    have hsub : ((bitSpin (x i) : ℂ) - (bitSpin (y i) : ℂ)) * (W (ket x)).ofLp y = 0 := by
      linear_combination h1
    exact (mul_eq_zero.mp hsub).resolve_left (bitSpin_sub_ne_zero_of_ne hi.symm)
  have hW_ket : ∀ x : Fin N → Bool, W (ket x) = ((W (ket x)).ofLp x) • ket x := by
    intro x
    ext y
    rw [PiLp.smul_apply, ket_apply, smul_eq_mul]
    by_cases hyx : y = x
    · subst hyx; simp
    · simp [hdiag_zero x y hyx, hyx]
  have hflip : ∀ (i : Fin N) (z : Fin N → Bool),
      (W (ket (bitFlip i z))).ofLp (bitFlip i z) = (W (ket z)).ofLp z := by
    intro i z
    have hx := hX i (ket z)
    rw [pauliXOp_ket, hW_ket z, map_smul, pauliXOp_ket, hW_ket (bitFlip i z)] at hx
    have heval := congrFun (congrArg WithLp.ofLp hx) (bitFlip i z)
    simpa [ket_apply] using heval
  let x₀ : Fin N → Bool := fun _ ↦ false
  let ω : ℂ := (W (ket x₀)).ofLp x₀
  have hconst : ∀ x : Fin N → Bool, (W (ket x)).ofLp x = ω := by
    suffices ∀ (c : ℕ) (x : Fin N → Bool),
        (Finset.univ.filter (fun i : Fin N ↦ x i = true)).card = c → (W (ket x)).ofLp x = ω from
      fun x ↦ this _ x rfl
    intro c
    induction c with
    | zero =>
      intro x hc
      have hx : x = x₀ := by
        ext i
        have hnot : i ∉ Finset.univ.filter (fun j : Fin N ↦ x j = true) := by
          rw [Finset.card_eq_zero.mp hc]; simp
        cases hxi : x i
        · rfl
        · exact False.elim (hnot (by simp [hxi]))
      subst hx; rfl
    | succ c ih =>
      intro x hc
      rcases Finset.card_pos.mp (by omega :
          0 < (Finset.univ.filter (fun i : Fin N ↦ x i = true)).card) with ⟨i, hi⟩
      have hxi : x i = true := (Finset.mem_filter.mp hi).2
      have hcard : (Finset.univ.filter (fun j : Fin N ↦ bitFlip i x j = true)).card = c := by
        have hfeq : Finset.univ.filter (fun j : Fin N ↦ bitFlip i x j = true) =
            (Finset.univ.filter (fun j : Fin N ↦ x j = true)).erase i := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
            bitFlip_eval]
          by_cases hji : j = i
          · subst hji; simp [hxi]
          · simp [hji]
        rw [hfeq, Finset.card_erase_of_mem hi, hc]
        rfl
      have hbf := hflip i (bitFlip i x)
      rw [bitFlip_bitFlip] at hbf
      exact hbf.trans (ih (bitFlip i x) hcard)
  have hW_all : ∀ ψ : QubitSpace N, W ψ = ω • ψ := by
    intro ψ
    conv_lhs => rw [ket_expansion ψ]
    rw [map_sum]
    conv_rhs => rw [ket_expansion ψ, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [map_smul, hW_ket x, hconst x, smul_comm]
  have hnorm : ‖ω‖ = 1 := by
    have h1 : ‖W (ket x₀)‖ = ‖ket x₀‖ := W.norm_map (ket x₀)
    rw [hW_all (ket x₀), norm_smul, norm_ket, mul_one] at h1
    exact h1
  exact ⟨ω, hnorm, hW_all⟩

/-- Kernel of the Clifford-to-symplectic homomorphism: if a unitary $V$ satisfies
`CliffordConj V 1`, then $V$ is uniquely of the form $\omega \cdot P_r$ for a Pauli element
$r \in \mathcal{P}_N$ and a unit-modulus scalar $\omega \in \mathbb{C}$ ($|\omega| = 1$). -/
theorem existsUnique_pauli_of_cliffordConj_one {N : ℕ}
    {V : QubitSpace N ≃ₗᵢ[ℂ] QubitSpace N} (hV : CliffordConj V 1) :
    ∃! rw : PauliSpace N × ℂ, ‖rw.2‖ = 1 ∧
      ∀ ψ : QubitSpace N, V ψ = rw.2 • pauliHermitianOp rw.1 ψ := by
  obtain ⟨s, hs⟩ := Classical.axiomOfChoice hV
  let Bsig : SignedPauliFrame N :=
    { frame := originFrame N
      signS := fun i ↦ s (pauliZ i)
      signSTilde := fun i ↦ s (pauliX i) }
  let r := residualPauli Bsig
  let W := V * pauliUnitary r
  have hWZ : ∀ i : Fin N, ∀ ψ : QubitSpace N, W (pauliZOp i ψ) = pauliZOp i (W ψ) := by
    intro i ψ
    rw [← pauliHermitianOp_pauliZ]
    have h1 : W.symm (pauliHermitianOp (pauliZ i) (W ψ)) =
        ((-1 : ℂ) ^ (symplecticForm (pauliZ i) ((1 : SymplecticAut N)⁻¹.1 r)).val) •
          V.symm (pauliHermitianOp (pauliZ i) (V ψ)) :=
      conj_mul_pauliUnitary hV (pauliZ i) r ψ
    have hsymp : symplecticForm (pauliZ i) ((1 : SymplecticAut N)⁻¹.1 r) = s (pauliZ i) := by
      simpa [r, Bsig] using symplecticForm_s_residualPauli Bsig i
    have h1p : (1 : SymplecticAut N).1 (pauliZ i) = pauliZ i := rfl
    rw [hsymp, hs (pauliZ i) ψ, h1p, smul_smul, neg_one_pow_zmod_mul,
      CharTwo.add_self_eq_zero, ZMod.val_zero, pow_zero, one_smul] at h1
    have h2 := congrArg W h1
    rw [W.apply_symm_apply] at h2
    exact h2.symm
  have hWX : ∀ i : Fin N, ∀ ψ : QubitSpace N, W (pauliXOp i ψ) = pauliXOp i (W ψ) := by
    intro i ψ
    rw [← pauliHermitianOp_pauliX]
    have h1 : W.symm (pauliHermitianOp (pauliX i) (W ψ)) =
        ((-1 : ℂ) ^ (symplecticForm (pauliX i) ((1 : SymplecticAut N)⁻¹.1 r)).val) •
          V.symm (pauliHermitianOp (pauliX i) (V ψ)) :=
      conj_mul_pauliUnitary hV (pauliX i) r ψ
    have hsymp : symplecticForm (pauliX i) ((1 : SymplecticAut N)⁻¹.1 r) = s (pauliX i) := by
      simpa [r, Bsig] using symplecticForm_sTilde_residualPauli Bsig i
    have h1p : (1 : SymplecticAut N).1 (pauliX i) = pauliX i := rfl
    rw [hsymp, hs (pauliX i) ψ, h1p, smul_smul, neg_one_pow_zmod_mul,
      CharTwo.add_self_eq_zero, ZMod.val_zero, pow_zero, one_smul] at h1
    have h2 := congrArg W h1
    rw [W.apply_symm_apply] at h2
    exact h2.symm
  rcases exists_unit_smul_of_commute_pauliZ_pauliX W hWZ hWX with ⟨ω, hω, hW⟩
  have hV_eq : ∀ ψ : QubitSpace N, V ψ = ω • pauliHermitianOp r ψ := by
    intro ψ
    have := hW (pauliHermitianOp r ψ)
    simpa [W] using this
  refine ⟨(r, ω), ⟨hω, hV_eq⟩, ?_⟩
  rintro ⟨r', ω'⟩ ⟨hω', hV_eq'⟩
  dsimp only at hω' hV_eq'
  have hr_eq : r' = r := by
    have hsymp_all : ∀ q : PauliSpace N, symplecticForm q (r' + r) = 0 := by
      intro q
      let x₀ : Fin N → Bool := fun _ ↦ false
      have hVsymm : ∀ (p₀ : PauliSpace N) (c : ℂ), ‖c‖ = 1 →
          (∀ ψ, V ψ = c • pauliHermitianOp p₀ ψ) →
          ∀ ψ, V.symm ψ = starRingEnd ℂ c • pauliHermitianOp p₀ ψ := by
        intro p₀ c hc hVc ψ
        apply V.injective
        rw [V.apply_symm_apply, hVc, map_smul, pauliHermitianOp_apply_pauliHermitianOp, smul_smul]
        have hc2 : c * starRingEnd ℂ c = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc, one_pow, Complex.ofReal_one]
        rw [hc2, one_smul]
      have hlhs : V.symm (pauliHermitianOp q (V (ket x₀))) =
          ((-1 : ℂ) ^ (symplecticForm q r).val) • pauliHermitianOp q (ket x₀) := by
        rw [hVsymm r ω hω hV_eq, hV_eq (ket x₀), map_smul, map_smul, smul_smul]
        have hc1 : starRingEnd ℂ ω * ω = 1 := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hω, one_pow,
            Complex.ofReal_one]
        have hcr1 := DFunLike.congr_fun (pauliHermitianOp_conj q r) (ket x₀)
        simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hcr1
        rw [hc1, one_smul, hcr1]
      have hrhs : V.symm (pauliHermitianOp q (V (ket x₀))) =
          ((-1 : ℂ) ^ (symplecticForm q r').val) • pauliHermitianOp q (ket x₀) := by
        rw [hVsymm r' ω' hω' hV_eq', hV_eq' (ket x₀), map_smul, map_smul, smul_smul]
        have hc2 : starRingEnd ℂ ω' * ω' = 1 := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hω', one_pow,
            Complex.ofReal_one]
        have hcr2 := DFunLike.congr_fun (pauliHermitianOp_conj q r') (ket x₀)
        simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hcr2
        rw [hc2, one_smul, hcr2]
      have hboth : ((-1 : ℂ) ^ (symplecticForm q r').val) • pauliHermitianOp q (ket x₀) =
          ((-1 : ℂ) ^ (symplecticForm q r).val) • pauliHermitianOp q (ket x₀) :=
        hrhs.symm.trans hlhs
      have hq_ne : pauliHermitianOp q (ket x₀) ≠ 0 := by
        intro h0; have hn := congrArg norm h0; simp [norm_ket] at hn
      have hpow : (-1 : ℂ) ^ (symplecticForm q r').val = (-1 : ℂ) ^ (symplecticForm q r).val :=
        smul_left_injective ℂ hq_ne hboth
      rw [symplecticForm_add_right]
      rcases zmod_two_eq_zero_or_one (symplecticForm q r') with hq1 | hq1 <;>
        rcases zmod_two_eq_zero_or_one (symplecticForm q r) with hq2 | hq2
      · simp [hq1, hq2]
      · rw [hq1, hq2] at hpow; norm_num at hpow
      · rw [hq1, hq2] at hpow; norm_num at hpow
      · simp [hq1, hq2]
    have hsum0 : r' + r = 0 := (symplecticForm_eq_zero_iff (r' + r)).mp fun q ↦ by
      rw [symplecticForm_comm, hsymp_all q]
    calc
      r' = r' + (r + r) := by rw [add_self_eq_zero, add_zero]
      _ = (r' + r) + r := by rw [add_assoc]
      _ = r := by rw [hsum0, zero_add]
  subst hr_eq
  have hω_eq : ω' = ω := by
    let x₀ : Fin N → Bool := fun _ ↦ false
    have heq := (hV_eq' (ket x₀)).symm.trans (hV_eq (ket x₀))
    have hr_ne : pauliHermitianOp r (ket x₀) ≠ 0 := by
      intro h0; have hn := congrArg norm h0; simp [norm_ket] at hn
    exact smul_left_injective ℂ hr_ne heq
  exact Prod.ext rfl hω_eq

/-- Clifford factor group theorem ($C_N / \mathcal{P}' \cong \mathrm{Sp}(2N, \mathbb{F}_2)$):
given `CliffordConj V₁ γ`, a unitary $V_2$ satisfies `CliffordConj V₂ γ` for the same symplectic
automorphism $\gamma$ if and only if $V_2 = \omega \cdot (V_1 P_r)$ for some Pauli element
$r \in \mathcal{P}_N$ and unit-modulus scalar $\omega \in \mathbb{C}$ ($|\omega| = 1$). -/
theorem cliffordConj_same_iff_exists_pauli {N : ℕ}
    {V₁ V₂ : QubitSpace N ≃ₗᵢ[ℂ] QubitSpace N} {γ : SymplecticAut N} (h₁ : CliffordConj V₁ γ) :
    CliffordConj V₂ γ ↔
      ∃ (r : PauliSpace N) (ω : ℂ), ‖ω‖ = 1 ∧
        ∀ ψ : QubitSpace N, V₂ ψ = ω • V₁ (pauliHermitianOp r ψ) := by
  constructor
  · intro h₂
    have hquot : CliffordConj (V₁⁻¹ * V₂) 1 := by
      simpa using h₂.mul h₁.inv
    rcases (existsUnique_pauli_of_cliffordConj_one hquot).exists with ⟨⟨r, ω⟩, hω, hrw⟩
    refine ⟨r, ω, hω, fun ψ ↦ ?_⟩
    have happ := congrArg V₁ (hrw ψ)
    simpa [map_smul] using happ
  · rintro ⟨r, ω, hω, hV₂⟩
    have hω_conj : starRingEnd ℂ ω * ω = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hω, one_pow, Complex.ofReal_one]
    have hV₂_symm : ∀ ψ : QubitSpace N,
        V₂.symm ψ = starRingEnd ℂ ω • pauliHermitianOp r (V₁.symm ψ) := by
      intro ψ
      apply V₂.injective
      rw [V₂.apply_symm_apply, hV₂, map_smul, pauliHermitianOp_apply_pauliHermitianOp,
        map_smul, V₁.apply_symm_apply, smul_smul, mul_comm, hω_conj, one_smul]
    intro p
    rcases cliffordConj_mul_pauliUnitary h₁ r p with ⟨s, hs⟩
    refine ⟨s, fun ψ ↦ ?_⟩
    rw [hV₂ ψ, map_smul, map_smul, hV₂_symm, smul_smul, mul_comm ω, hω_conj, one_smul]
    exact hs ψ

end Papers.arxiv_2103_08602
