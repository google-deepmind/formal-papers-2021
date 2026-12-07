module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohit Lal Bera, Sergi Julià-Farré, Maciej
   Lewenstein, Manabendra Nath Bera, "Quantum Heat Engines with Carnot Efficiency at Maximum
   Power", arXiv:2106.01193 (v3), https://arxiv.org/abs/2106.01193, DOI:
   https://doi.org/10.1103/PhysRevResearch.4.013157. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2106_01193.CavityRamanReduction

/-!
# Bosonic Two-Mode Cavity Operators and Raman Interaction Hamiltonian

This module constructs the infinite-dimensional Hilbert space `ℓ²(ℕ × ℕ × Fin 2, ℂ)`, the
bounded Susskind–Glogower Raman shift operators `ramanForwardCLM` and `ramanBackwardCLM`, the
repaired effective interaction Hamiltonian `cavityInteractionHPrime` and its literal counterpart
`cavityInteractionHPrimeLiteral`, and the diagonal bare and bath-weighted energy operators for
Section IV of `arXiv:2106.01193v3`, under standard Lean axioms.

## Main declarations

- **Fock–atom space & basis**: `CavityTwoLevelIdx`, `CavityTwoLevelSpace`, `fockAtomKet`,
  `inner_fockAtomKet`, `norm_fockAtomKet`.
- **Bounded Susskind–Glogower Raman operators**: `ramanForwardCLM`, `ramanBackwardCLM`,
  `norm_ramanForwardCLM`, `norm_ramanBackwardCLM`, `adjoint_ramanForwardCLM`,
  `adjoint_ramanBackwardCLM`, `ramanForward_add_backward_eq_ramanEffRepaired`.
- **Effective interaction & energy operators**: `cavityInteractionHPrime`,
  `isSelfAdjoint_cavityInteractionHPrime`, `norm_cavityInteractionHPrime`,
  `cavityInteractionHPrimeLiteral`, `cavityInteractionHPrimeLiteral_eq_ramanSusskindEffLiteral`,
  `cavityBareEnergy`, `cavityBareEnergy_active_eq`, `cavityBathWeighted`,
  `cavityBathWeighted_active_eq`, `diagCLM`.

## Source correspondence

`QuantSup_PowerEff_PRR_V22.tex` (`arXiv:2106.01193v3`), Section IV
(`\label{sec:QObasedHE}`, lines 262–290).

## Formalization Notes

In Section IV (line 280), $H_I' = \hbar g (A_1 A_2^\dagger \sigma_{12} +
A_1^\dagger A_2 \sigma_{21})$ transposes $\sigma_{12}$ and $\sigma_{21}$ relative to
$\sigma_{ij} = |i\rangle\langle j|_S$; both repaired `cavityInteractionHPrime` and literal
`cavityInteractionHPrimeLiteral` are provided here for comparison in `ErrataCounterexamples`.
-/

public section

namespace Papers.arxiv_2106_01193

noncomputable section

open scoped ENNReal InnerProductSpace ComplexOrder Matrix

/-! ### 1. Infinite-Dimensional Two-Mode Fock × Atom Hilbert Space and Raman Operators -/

/-- Basis index `(n, m, s)` for two bosonic Fock modes and a two-level atom (`0` for `|1⟩_S`,
`1` for `|2⟩_S`). -/
abbrev CavityTwoLevelIdx : Type := ℕ × ℕ × Fin 2

/-- Infinite-dimensional Hilbert space `ℓ²(ℕ × ℕ × Fin 2, ℂ)` of two cavity modes and a two-level
working atom. -/
abbrev CavityTwoLevelSpace : Type := lp (fun _ : CavityTwoLevelIdx ↦ ℂ) 2

/-- Orthonormal Fock–atom number-state ket `|n, m, s⟩` in `CavityTwoLevelSpace`. -/
def fockAtomKet (n m : ℕ) (s : Fin 2) : CavityTwoLevelSpace := lp.single 2 (n, m, s) 1
theorem fockAtomKet_def (n m : ℕ) (s : Fin 2) :
    fockAtomKet n m s = lp.single 2 (n, m, s) 1 := by rfl
@[simp, grind =] theorem fockAtomKet_apply (n m : ℕ) (s : Fin 2) (idx : CavityTwoLevelIdx) :
    fockAtomKet n m s idx = if idx = (n, m, s) then 1 else 0 := by
  rw [fockAtomKet_def, lp.single_apply, Pi.single_apply]

/-- Orthonormality of the Fock–atom basis kets `fockAtomKet`. -/
theorem inner_fockAtomKet (n₁ m₁ : ℕ) (s₁ : Fin 2) (n₂ m₂ : ℕ) (s₂ : Fin 2) :
    ⟪fockAtomKet n₁ m₁ s₁, fockAtomKet n₂ m₂ s₂⟫_ℂ =
      if n₁ = n₂ ∧ m₁ = m₂ ∧ s₁ = s₂ then 1 else 0 := by
  rw [fockAtomKet_def, lp.inner_single_left, fockAtomKet_apply]
  by_cases h : (n₁, m₁, s₁) = (n₂, m₂, s₂)
  · rcases Prod.mk.inj h with ⟨rfl, h'⟩; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩; simp
  · simp [h, show ¬(n₁ = n₂ ∧ m₁ = m₂ ∧ s₁ = s₂) by rintro ⟨rfl, rfl, rfl⟩; exact h rfl]

@[simp, grind =] theorem norm_fockAtomKet (n m : ℕ) (s : Fin 2) : ‖fockAtomKet n m s‖ = 1 := by
  have hsq : ‖fockAtomKet n m s‖ ^ 2 = 1 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_fockAtomKet]; simp
  nlinarith [norm_nonneg (fockAtomKet n m s)]

private lemma sum_rpow_weightedPull_le {X : Type*} (w : X → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ x, ‖w x‖ ≤ C) (f : X → X) (hf : Set.InjOn f {x | w x ≠ 0})
    (ψ : lp (fun _ : X ↦ ℂ) 2) (S : Finset X) :
    ∑ x ∈ S, ‖w x * ψ (f x)‖ ^ (2 : ℝ≥0∞).toReal ≤ (C * ‖ψ‖) ^ (2 : ℝ≥0∞).toReal := by
  classical
  let T := S.filter (fun x ↦ w x ≠ 0)
  have h1 : ∑ x ∈ S, ‖w x * ψ (f x)‖ ^ (2 : ℝ≥0∞).toReal =
      ∑ x ∈ T, ‖w x * ψ (f x)‖ ^ (2 : ℝ≥0∞).toReal := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : w x = 0 <;> simp [hx]
  have hinj : Set.InjOn f ↑T :=
    fun x hx y hy ↦ hf (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  rw [Real.mul_rpow hC (norm_nonneg ψ), h1]
  calc ∑ x ∈ T, ‖w x * ψ (f x)‖ ^ (2 : ℝ≥0∞).toReal
      ≤ ∑ x ∈ T, C ^ (2 : ℝ≥0∞).toReal * ‖ψ (f x)‖ ^ (2 : ℝ≥0∞).toReal :=
        Finset.sum_le_sum fun x _ ↦ by
          rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (norm_nonneg _) (hw x) (by simp))
            (Real.rpow_nonneg (norm_nonneg _) _)
    _ = C ^ (2 : ℝ≥0∞).toReal * ∑ y ∈ T.image f, ‖ψ y‖ ^ (2 : ℝ≥0∞).toReal := by
        rw [← Finset.mul_sum, Finset.sum_image (f := fun y ↦ ‖ψ y‖ ^ (2 : ℝ≥0∞).toReal) hinj]
    _ ≤ C ^ (2 : ℝ≥0∞).toReal * ‖ψ‖ ^ (2 : ℝ≥0∞).toReal :=
        mul_le_mul_of_nonneg_left (lp.sum_rpow_le_norm_rpow (by simp) ψ _) (Real.rpow_nonneg hC _)

private def weightedPullCLM {X : Type*} (w : X → ℂ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ x, ‖w x‖ ≤ C)
    (f : X → X) (hf : Set.InjOn f {x | w x ≠ 0}) :
    lp (fun _ : X ↦ ℂ) 2 →L[ℂ] lp (fun _ : X ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ ⟨fun x ↦ w x * ψ (f x), memℓp_gen' (sum_rpow_weightedPull_le w hC hw f hf ψ)⟩
      map_add' := fun ψ φ ↦ by ext x; exact mul_add (w x) (ψ (f x)) (φ (f x))
      map_smul' := fun c ψ ↦ by ext x; exact mul_left_comm (w x) c (ψ (f x)) }
    C fun ψ ↦ lp.norm_le_of_forall_sum_le (by simp) (mul_nonneg hC (norm_nonneg ψ))
      (sum_rpow_weightedPull_le w hC hw f hf ψ)

private lemma norm_weightedPullCLM_le {X : Type*} (w : X → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hw : ∀ x, ‖w x‖ ≤ C) (f : X → X) (hf : Set.InjOn f {x | w x ≠ 0}) :
    ‖weightedPullCLM w C hC hw f hf‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC _

private def partialPullCLM {X : Type*} (p : X → Prop) [DecidablePred p] (f : X → X)
    (hf : Set.InjOn f {x | p x}) : lp (fun _ : X ↦ ℂ) 2 →L[ℂ] lp (fun _ : X ↦ ℂ) 2 :=
  weightedPullCLM (fun x ↦ if p x then 1 else 0) 1 zero_le_one
    (fun _ ↦ by split_ifs <;> simp) f fun x hx y hy hxy ↦
      hf (by by_contra h; simp [h] at hx) (by by_contra h; simp [h] at hy) hxy

private lemma norm_partialPullCLM_le {X : Type*} (p : X → Prop) [DecidablePred p] (f : X → X)
    (hf : Set.InjOn f {x | p x}) : ‖partialPullCLM p f hf‖ ≤ 1 :=
  norm_weightedPullCLM_le _ _ zero_le_one _ f _

private lemma real_smul_clm (r : ℝ) (T : CavityTwoLevelSpace →L[ℂ] CavityTwoLevelSpace) :
    r • T = (r : ℂ) • T := by
  ext ψ idx; rw [smul_apply, smul_apply, lp.coeFn_smul, lp.coeFn_smul]; simp [Complex.real_smul]

/-- Bounded forward Raman operator `A₁ A₂† σ₂₁` mapping `|n + 1, m, 0⟩ ↦ |n, m + 1, 1⟩`. -/
def ramanForwardCLM : CavityTwoLevelSpace →L[ℂ] CavityTwoLevelSpace :=
  partialPullCLM (fun idx ↦ idx.2.2 = 1 ∧ 1 ≤ idx.2.1) (fun idx ↦ (idx.1 + 1, idx.2.1 - 1, 0))
    fun ⟨n₁, m₁, s₁⟩ h₁ ⟨n₂, m₂, s₂⟩ h₂ h ↦ by
      rcases h₁ with ⟨hs₁, hm₁⟩; rcases h₂ with ⟨hs₂, hm₂⟩
      simp only [Prod.mk.injEq] at hs₁ hm₁ hs₂ hm₂ h
      have hn : n₁ = n₂ := by omega
      have hm : m₁ = m₂ := by omega
      have hs : s₁ = s₂ := hs₁.trans hs₂.symm
      exact Prod.ext hn (Prod.ext hm hs)

@[simp, grind =] theorem ramanForwardCLM_apply (ψ : CavityTwoLevelSpace) (idx : CavityTwoLevelIdx) :
    ramanForwardCLM ψ idx =
      if idx.2.2 = 1 ∧ 1 ≤ idx.2.1 then ψ (idx.1 + 1, idx.2.1 - 1, 0) else 0 := by
  change (if idx.2.2 = 1 ∧ 1 ≤ idx.2.1 then (1 : ℂ) else 0) * _ = _; split_ifs <;> simp

/-- Bounded backward Raman operator `A₁† A₂ σ₁₂` mapping `|n, m + 1, 1⟩ ↦ |n + 1, m, 0⟩`. -/
def ramanBackwardCLM : CavityTwoLevelSpace →L[ℂ] CavityTwoLevelSpace :=
  partialPullCLM (fun idx ↦ idx.2.2 = 0 ∧ 1 ≤ idx.1) (fun idx ↦ (idx.1 - 1, idx.2.1 + 1, 1))
    fun ⟨n₁, m₁, s₁⟩ h₁ ⟨n₂, m₂, s₂⟩ h₂ h ↦ by
      rcases h₁ with ⟨hs₁, hn₁⟩; rcases h₂ with ⟨hs₂, hn₂⟩
      simp only [Prod.mk.injEq] at hs₁ hn₁ hs₂ hn₂ h
      have hn : n₁ = n₂ := by omega
      have hm : m₁ = m₂ := by omega
      have hs : s₁ = s₂ := hs₁.trans hs₂.symm
      exact Prod.ext hn (Prod.ext hm hs)

@[simp, grind =] theorem ramanBackwardCLM_apply (ψ : CavityTwoLevelSpace)
    (idx : CavityTwoLevelIdx) :
    ramanBackwardCLM ψ idx =
      if idx.2.2 = 0 ∧ 1 ≤ idx.1 then ψ (idx.1 - 1, idx.2.1 + 1, 1) else 0 := by
  change (if idx.2.2 = 0 ∧ 1 ≤ idx.1 then (1 : ℂ) else 0) * _ = _; split_ifs <;> simp

@[simp, grind =] theorem ramanForwardCLM_fockAtomKet_succ (n m : ℕ) :
    ramanForwardCLM (fockAtomKet (n + 1) m 0) = fockAtomKet n (m + 1) 1 := by
  ext ⟨r, c, s⟩; fin_cases s <;> simp; cases c <;> simp
@[simp, grind =] theorem ramanForwardCLM_fockAtomKet_zero (m : ℕ) :
    ramanForwardCLM (fockAtomKet 0 m 0) = 0 := by ext ⟨r, c, s⟩; fin_cases s <;> simp
@[simp, grind =] theorem ramanForwardCLM_fockAtomKet_one (n m : ℕ) :
    ramanForwardCLM (fockAtomKet n m 1) = 0 := by ext ⟨r, c, s⟩; fin_cases s <;> simp
@[simp, grind =] theorem ramanBackwardCLM_fockAtomKet_succ (n m : ℕ) :
    ramanBackwardCLM (fockAtomKet n (m + 1) 1) = fockAtomKet (n + 1) m 0 := by
  ext ⟨r, c, s⟩; fin_cases s <;> simp; cases r <;> simp
@[simp, grind =] theorem ramanBackwardCLM_fockAtomKet_zero_one (n : ℕ) :
    ramanBackwardCLM (fockAtomKet n 0 1) = 0 := by ext ⟨r, c, s⟩; fin_cases s <;> simp
@[simp, grind =] theorem ramanBackwardCLM_fockAtomKet_zero (n m : ℕ) :
    ramanBackwardCLM (fockAtomKet n m 0) = 0 := by ext ⟨r, c, s⟩; fin_cases s <;> simp

/-- Operator-norm upper bounds `‖ramanForwardCLM‖ ≤ 1` and `‖ramanBackwardCLM‖ ≤ 1`. -/
theorem norm_ramanForwardCLM_le : ‖ramanForwardCLM‖ ≤ 1 := norm_partialPullCLM_le _ _ _
theorem norm_ramanBackwardCLM_le : ‖ramanBackwardCLM‖ ≤ 1 := norm_partialPullCLM_le _ _ _

@[simp, grind =] theorem norm_ramanForwardCLM : ‖ramanForwardCLM‖ = 1 :=
  le_antisymm norm_ramanForwardCLM_le (by simpa using ramanForwardCLM.le_opNorm (fockAtomKet 1 0 0))

@[simp, grind =] theorem norm_ramanBackwardCLM : ‖ramanBackwardCLM‖ = 1 :=
  le_antisymm norm_ramanBackwardCLM_le
    (by simpa using ramanBackwardCLM.le_opNorm (fockAtomKet 0 1 1))

/-- Hilbert-space adjoint identity `ramanForwardCLM† = ramanBackwardCLM`. -/
@[simp, grind =] theorem adjoint_ramanForwardCLM :
    ContinuousLinearMap.adjoint ramanForwardCLM = ramanBackwardCLM := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  have he₁ : Function.Injective (fun nm : ℕ × ℕ ↦ ((nm.1 + 1, nm.2, (0 : Fin 2)) :
      CavityTwoLevelIdx)) := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simp_all [Prod.ext_iff]
  have he₂ : Function.Injective (fun nm : ℕ × ℕ ↦ ((nm.1, nm.2 + 1, (1 : Fin 2)) :
      CavityTwoLevelIdx)) := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simp_all [Prod.ext_iff]
  have h1 : ∑' idx : CavityTwoLevelIdx, ⟪ramanBackwardCLM x idx, y idx⟫_ℂ =
      ∑' nm : ℕ × ℕ, ⟪x (nm.1, nm.2 + 1, 1), y (nm.1 + 1, nm.2, 0)⟫_ℂ := by
    rw [← he₁.tsum_eq (f := fun idx ↦ ⟪ramanBackwardCLM x idx, y idx⟫_ℂ)]
    · exact tsum_congr fun ⟨_, _⟩ ↦ by simp
    · rintro ⟨r, c, s⟩ hs; rw [Function.mem_support] at hs; fin_cases s
      · cases r with | zero => exact absurd (by simp) hs | succ k => exact ⟨(k, c), rfl⟩
      · exact absurd (by simp) hs
  have h2 : ∑' idx : CavityTwoLevelIdx, ⟪x idx, ramanForwardCLM y idx⟫_ℂ =
      ∑' nm : ℕ × ℕ, ⟪x (nm.1, nm.2 + 1, 1), y (nm.1 + 1, nm.2, 0)⟫_ℂ := by
    rw [← he₂.tsum_eq (f := fun idx ↦ ⟪x idx, ramanForwardCLM y idx⟫_ℂ)]
    · exact tsum_congr fun ⟨_, _⟩ ↦ by simp
    · rintro ⟨r, c, s⟩ hs; rw [Function.mem_support] at hs; fin_cases s
      · exact absurd (by simp) hs
      · cases c with | zero => exact absurd (by simp) hs | succ k => exact ⟨(r, k), rfl⟩
  exact h1.trans h2.symm

@[simp, grind =] theorem adjoint_ramanBackwardCLM :
    ContinuousLinearMap.adjoint ramanBackwardCLM = ramanForwardCLM := by
  rw [← adjoint_ramanForwardCLM, ContinuousLinearMap.adjoint_adjoint]

/-- Bridge connecting `ramanForwardCLM + ramanBackwardCLM` on `CavityTwoLevelSpace` to
`ramanEffRepaired` from `CavityRamanReduction`. -/
theorem ramanForward_add_backward_eq_ramanEffRepaired (Δ g₁ g₂ : ℝ) (ψ : CavityTwoLevelSpace) :
    ramanEffRepaired Δ susskindTheta susskindTheta g₁ g₂ (ψ : CavityTwoLevelIdx → ℂ) =
      (-((g₁ * g₂ / Δ : ℝ) : ℂ)) •
        (((ramanForwardCLM + ramanBackwardCLM) ψ : CavityTwoLevelSpace) :
          CavityTwoLevelIdx → ℂ) := by
  ext ⟨n, m, s⟩
  rw [ramanEffRepaired_def, twoLevelStateOfComponents_def, Pi.smul_apply, add_apply, lp.coeFn_add,
    Pi.add_apply]
  fin_cases s <;> [cases n; cases m] <;> simp

/-- Repaired effective two-level Raman interaction Hamiltonian
`H'_I = (ħ * g) • (ramanForwardCLM + ramanBackwardCLM)`. -/
def cavityInteractionHPrime (ħ g : ℝ) : CavityTwoLevelSpace →L[ℂ] CavityTwoLevelSpace :=
  (ħ * g) • (ramanForwardCLM + ramanBackwardCLM)
theorem cavityInteractionHPrime_def (ħ g : ℝ) :
    cavityInteractionHPrime ħ g = (ħ * g) • (ramanForwardCLM + ramanBackwardCLM) := by rfl
@[simp, grind =] theorem cavityInteractionHPrime_apply (ħ g : ℝ) (ψ : CavityTwoLevelSpace)
    (idx : CavityTwoLevelIdx) :
    cavityInteractionHPrime ħ g ψ idx =
      (ħ * g) • (ramanForwardCLM ψ idx + ramanBackwardCLM ψ idx) := by
  rw [cavityInteractionHPrime_def]; rfl

/-- Self-adjointness of `cavityInteractionHPrime ħ g` on `CavityTwoLevelSpace`. -/
theorem isSelfAdjoint_cavityInteractionHPrime (ħ g : ℝ) :
    IsSelfAdjoint (cavityInteractionHPrime ħ g) := by
  rw [cavityInteractionHPrime_def, real_smul_clm, ContinuousLinearMap.isSelfAdjoint_iff',
    ContinuousLinearMap.adjoint.map_smulₛₗ, map_add, adjoint_ramanForwardCLM,
    adjoint_ramanBackwardCLM, Complex.conj_ofReal, add_comm]

private lemma nat_pair_shift_inj_left {a b c d : ℕ} (h1 : 1 ≤ a) (h2 : 1 ≤ c)
    (ha : a - 1 = c - 1) (hb : b + 1 = d + 1) : a = c ∧ b = d :=
  ⟨by omega, by omega⟩

private lemma nat_pair_shift_inj_right {a b c d : ℕ} (h1 : 1 ≤ b) (h2 : 1 ≤ d)
    (ha : a + 1 = c + 1) (hb : b - 1 = d - 1) : a = c ∧ b = d :=
  ⟨by omega, by omega⟩

private lemma injOn_ramanActive :
    Set.InjOn (fun idx : ℕ × ℕ × Fin 2 ↦
        if idx.2.2 = 0 then (idx.1 - 1, idx.2.1 + 1, (1 : Fin 2))
        else (idx.1 + 1, idx.2.1 - 1, (0 : Fin 2)))
      {idx : ℕ × ℕ × Fin 2 | (idx.2.2 = 0 ∧ 1 ≤ idx.1) ∨ (idx.2.2 = 1 ∧ 1 ≤ idx.2.1)} := by
  rintro ⟨n₁, m₁, s₁⟩ (⟨hs₁, h1⟩ | ⟨hs₁, h1⟩) ⟨n₂, m₂, s₂⟩ (⟨hs₂, h2⟩ | ⟨hs₂, h2⟩) h
  · have hs₁' : s₁ = 0 := hs₁; have hs₂' : s₂ = 0 := hs₂
    subst hs₁'; subst hs₂'
    have h' : (n₁ - 1, m₁ + 1, (1 : Fin 2)) = (n₂ - 1, m₂ + 1, (1 : Fin 2)) := h
    rcases Prod.mk.inj h' with ⟨hn, hm⟩; rcases Prod.mk.inj hm with ⟨hm', _⟩
    rcases nat_pair_shift_inj_left h1 h2 hn hm' with ⟨rfl, rfl⟩; rfl
  · have hs₁' : s₁ = 0 := hs₁; have hs₂' : s₂ = 1 := hs₂
    subst hs₁'; subst hs₂'
    have h' : (n₁ - 1, m₁ + 1, (1 : Fin 2)) = (n₂ + 1, m₂ - 1, (0 : Fin 2)) := h
    exact absurd (Prod.mk.inj (Prod.mk.inj h').2).2 (by decide)
  · have hs₁' : s₁ = 1 := hs₁; have hs₂' : s₂ = 0 := hs₂
    subst hs₁'; subst hs₂'
    have h' : (n₁ + 1, m₁ - 1, (0 : Fin 2)) = (n₂ - 1, m₂ + 1, (1 : Fin 2)) := h
    exact absurd (Prod.mk.inj (Prod.mk.inj h').2).2 (by decide)
  · have hs₁' : s₁ = 1 := hs₁; have hs₂' : s₂ = 1 := hs₂
    subst hs₁'; subst hs₂'
    have h' : (n₁ + 1, m₁ - 1, (0 : Fin 2)) = (n₂ + 1, m₂ - 1, (0 : Fin 2)) := h
    rcases Prod.mk.inj h' with ⟨hn, hm⟩; rcases Prod.mk.inj hm with ⟨hm', _⟩
    rcases nat_pair_shift_inj_right h1 h2 hn hm' with ⟨rfl, rfl⟩; rfl

private lemma injOn_ramanLiteral :
    Set.InjOn (fun idx : ℕ × ℕ × Fin 2 ↦
        if idx.2.2 = 0 then (idx.1 + 1, idx.2.1 - 1, (1 : Fin 2))
        else (idx.1 - 1, idx.2.1 + 1, (0 : Fin 2)))
      {idx : ℕ × ℕ × Fin 2 | (idx.2.2 = 0 ∧ 1 ≤ idx.2.1) ∨ (idx.2.2 = 1 ∧ 1 ≤ idx.1)} := by
  rintro ⟨n₁, m₁, s₁⟩ (⟨hs₁, h1⟩ | ⟨hs₁, h1⟩) ⟨n₂, m₂, s₂⟩ (⟨hs₂, h2⟩ | ⟨hs₂, h2⟩) h
  · have hs₁' : s₁ = 0 := hs₁; have hs₂' : s₂ = 0 := hs₂
    subst hs₁'; subst hs₂'
    have h' : (n₁ + 1, m₁ - 1, (1 : Fin 2)) = (n₂ + 1, m₂ - 1, (1 : Fin 2)) := h
    rcases Prod.mk.inj h' with ⟨hn, hm⟩; rcases Prod.mk.inj hm with ⟨hm', _⟩
    rcases nat_pair_shift_inj_right h1 h2 hn hm' with ⟨rfl, rfl⟩; rfl
  · have hs₁' : s₁ = 0 := hs₁; have hs₂' : s₂ = 1 := hs₂
    subst hs₁'; subst hs₂'
    have h' : (n₁ + 1, m₁ - 1, (1 : Fin 2)) = (n₂ - 1, m₂ + 1, (0 : Fin 2)) := h
    exact absurd (Prod.mk.inj (Prod.mk.inj h').2).2 (by decide)
  · have hs₁' : s₁ = 1 := hs₁; have hs₂' : s₂ = 0 := hs₂
    subst hs₁'; subst hs₂'
    have h' : (n₁ - 1, m₁ + 1, (0 : Fin 2)) = (n₂ + 1, m₂ - 1, (1 : Fin 2)) := h
    exact absurd (Prod.mk.inj (Prod.mk.inj h').2).2 (by decide)
  · have hs₁' : s₁ = 1 := hs₁; have hs₂' : s₂ = 1 := hs₂
    subst hs₁'; subst hs₂'
    have h' : (n₁ - 1, m₁ + 1, (0 : Fin 2)) = (n₂ - 1, m₂ + 1, (0 : Fin 2)) := h
    rcases Prod.mk.inj h' with ⟨hn, hm⟩; rcases Prod.mk.inj hm with ⟨hm', _⟩
    rcases nat_pair_shift_inj_left h1 h2 hn hm' with ⟨rfl, rfl⟩; rfl

private theorem norm_ramanForward_add_backward : ‖ramanForwardCLM + ramanBackwardCLM‖ = 1 := by
  have heq : ramanForwardCLM + ramanBackwardCLM =
      partialPullCLM (fun idx ↦ (idx.2.2 = 0 ∧ 1 ≤ idx.1) ∨ (idx.2.2 = 1 ∧ 1 ≤ idx.2.1))
        (fun idx ↦ if idx.2.2 = 0 then (idx.1 - 1, idx.2.1 + 1, 1)
          else (idx.1 + 1, idx.2.1 - 1, 0)) injOn_ramanActive := by
    ext ψ ⟨n, m, s⟩
    change (ramanForwardCLM ψ (n, m, s) + ramanBackwardCLM ψ (n, m, s)) =
      (if (s = 0 ∧ 1 ≤ n) ∨ (s = 1 ∧ 1 ≤ m) then (1 : ℂ) else 0) * _
    fin_cases s <;> [cases n; cases m] <;> simp
  exact le_antisymm (heq ▸ norm_partialPullCLM_le _ _ _)
    (by simpa using (ramanForwardCLM + ramanBackwardCLM).le_opNorm (fockAtomKet 1 0 0))

/-- Operator norm `‖cavityInteractionHPrime ħ g‖ = ħ * g` for `0 ≤ ħ` and `0 ≤ g`. -/
theorem norm_cavityInteractionHPrime {ħ g : ℝ} (hħ : 0 ≤ ħ) (hg : 0 ≤ g) :
    ‖cavityInteractionHPrime ħ g‖ = ħ * g := by
  rw [cavityInteractionHPrime_def, norm_smul, norm_ramanForward_add_backward, mul_one,
    Real.norm_of_nonneg (mul_nonneg hħ hg)]

/-- Literal (unrepaired) L280 interaction Hamiltonian `ħ g (A₁ A₂† σ₁₂ + A₁† A₂ σ₂₁)`. -/
def cavityInteractionHPrimeLiteral (ħ g : ℝ) : CavityTwoLevelSpace →L[ℂ] CavityTwoLevelSpace :=
  (ħ * g) • partialPullCLM (X := CavityTwoLevelIdx)
    (fun idx ↦ (idx.2.2 = 0 ∧ 1 ≤ idx.2.1) ∨ (idx.2.2 = 1 ∧ 1 ≤ idx.1))
    (fun idx ↦ if idx.2.2 = 0 then (idx.1 + 1, idx.2.1 - 1, 1) else (idx.1 - 1, idx.2.1 + 1, 0))
    injOn_ramanLiteral

@[simp, grind =] theorem cavityInteractionHPrimeLiteral_apply (ħ g : ℝ) (ψ : CavityTwoLevelSpace)
    (idx : CavityTwoLevelIdx) :
    cavityInteractionHPrimeLiteral ħ g ψ idx =
      (ħ * g) • (if idx.2.2 = 0 then (if 1 ≤ idx.2.1 then ψ (idx.1 + 1, idx.2.1 - 1, 1) else 0)
        else (if 1 ≤ idx.1 then ψ (idx.1 - 1, idx.2.1 + 1, 0) else 0)) := by
  rcases idx with ⟨n, m, s⟩
  change (ħ * g) • ((if (s = 0 ∧ 1 ≤ m) ∨ (s = 1 ∧ 1 ≤ n) then (1 : ℂ) else 0) *
    ψ (if s = 0 then (n + 1, m - 1, 1) else (n - 1, m + 1, 0))) = _
  fin_cases s <;> split_ifs <;> simp_all

@[simp, grind =] theorem cavityInteractionHPrimeLiteral_fockAtomKet_zero_succ (ħ g : ℝ)
    (n m : ℕ) :
    cavityInteractionHPrimeLiteral ħ g (fockAtomKet n (m + 1) 0) =
      (ħ * g) • fockAtomKet (n + 1) m 1 := by
  ext ⟨r, c, s⟩; fin_cases s <;> simp; cases r <;> simp

@[simp, grind =] theorem cavityInteractionHPrimeLiteral_fockAtomKet_succ_one (ħ g : ℝ)
    (n m : ℕ) :
    cavityInteractionHPrimeLiteral ħ g (fockAtomKet (n + 1) m 1) =
      (ħ * g) • fockAtomKet n (m + 1) 0 := by
  ext ⟨r, c, s⟩; fin_cases s <;> simp; cases c <;> simp

@[simp, grind =] theorem cavityInteractionHPrimeLiteral_fockAtomKet_zero_zero (ħ g : ℝ)
    (n : ℕ) : cavityInteractionHPrimeLiteral ħ g (fockAtomKet n 0 0) = 0 := by
  ext ⟨r, c, s⟩; fin_cases s <;> simp

@[simp, grind =] theorem cavityInteractionHPrimeLiteral_fockAtomKet_zero_one (ħ g : ℝ)
    (m : ℕ) : cavityInteractionHPrimeLiteral ħ g (fockAtomKet 0 m 1) = 0 := by
  ext ⟨r, c, s⟩; fin_cases s <;> simp

/-- Bridge between `cavityInteractionHPrimeLiteral` and `ramanSusskindEffLiteral`. -/
theorem cavityInteractionHPrimeLiteral_eq_ramanSusskindEffLiteral (ħ g : ℝ)
    (ψ : CavityTwoLevelSpace) :
    ((cavityInteractionHPrimeLiteral ħ g ψ : CavityTwoLevelSpace) : CavityTwoLevelIdx → ℂ) =
      (ħ : ℂ) • ramanSusskindEffLiteral g (ψ : CavityTwoLevelIdx → ℂ) := by
  ext ⟨n, m, s⟩
  rw [Pi.smul_apply, ramanSusskindEffLiteral_def, twoLevelStateOfComponents_def,
    cavityInteractionHPrimeLiteral_apply]
  fin_cases s <;> [cases m; cases n] <;> simp [Complex.real_smul, mul_assoc]

/-- Eigenvalue of the bare composite Hamiltonian `H'_S + H_{B₁} + H_{B₂}` on `|n, m, s⟩`. -/
def cavityBareEnergy (ħ ω₁ ω₂ ω₀ : ℝ) (idx : CavityTwoLevelIdx) : ℝ :=
  ħ * ω₁ * idx.1 + ħ * ω₂ * idx.2.1 + if idx.2.2 = 0 then -(ħ * ω₀ / 2) else ħ * ω₀ / 2
theorem cavityBareEnergy_def (ħ ω₁ ω₂ ω₀ : ℝ) (idx : CavityTwoLevelIdx) :
    cavityBareEnergy ħ ω₁ ω₂ ω₀ idx =
      ħ * ω₁ * idx.1 + ħ * ω₂ * idx.2.1 +
        if idx.2.2 = 0 then -(ħ * ω₀ / 2) else ħ * ω₀ / 2 := by rfl
@[simp, grind =] theorem cavityBareEnergy_mk (ħ ω₁ ω₂ ω₀ : ℝ) (n m : ℕ) (s : Fin 2) :
    cavityBareEnergy ħ ω₁ ω₂ ω₀ (n, m, s) =
      ħ * ω₁ * n + ħ * ω₂ * m + if s = 0 then -(ħ * ω₀ / 2) else ħ * ω₀ / 2 := by rfl

/-- Under `ω₀ = ω₁ - ω₂`, `cavityBareEnergy` is equal across coupled doublets. -/
theorem cavityBareEnergy_active_eq {ħ ω₁ ω₂ ω₀ : ℝ} (hres : ω₀ = ω₁ - ω₂) (n m : ℕ) :
    cavityBareEnergy ħ ω₁ ω₂ ω₀ (n + 1, m, 0) =
      cavityBareEnergy ħ ω₁ ω₂ ω₀ (n, m + 1, 1) := by simp [cavityBareEnergy_mk, hres]; ring

/-- Eigenvalue of the weighted bath Hamiltonian `β₁ H_{B₁} + β₂ H_{B₂}` on `|n, m, s⟩`. -/
def cavityBathWeighted (β₁ β₂ ħ ω₁ ω₂ : ℝ) (idx : CavityTwoLevelIdx) : ℝ :=
  β₁ * ħ * ω₁ * idx.1 + β₂ * ħ * ω₂ * idx.2.1
theorem cavityBathWeighted_def (β₁ β₂ ħ ω₁ ω₂ : ℝ) (idx : CavityTwoLevelIdx) :
    cavityBathWeighted β₁ β₂ ħ ω₁ ω₂ idx =
      β₁ * ħ * ω₁ * idx.1 + β₂ * ħ * ω₂ * idx.2.1 := by rfl
@[simp, grind =] theorem cavityBathWeighted_mk (β₁ β₂ ħ ω₁ ω₂ : ℝ) (n m : ℕ) (s : Fin 2) :
    cavityBathWeighted β₁ β₂ ħ ω₁ ω₂ (n, m, s) =
      β₁ * ħ * ω₁ * n + β₂ * ħ * ω₂ * m := by rfl

/-- Under `β₁ * ω₁ = β₂ * ω₂`, `cavityBathWeighted` is equal across coupled doublets. -/
theorem cavityBathWeighted_active_eq {β₁ β₂ ħ ω₁ ω₂ : ℝ} (hβω : β₁ * ω₁ = β₂ * ω₂) (n m : ℕ) :
    cavityBathWeighted β₁ β₂ ħ ω₁ ω₂ (n + 1, m, 0) =
      cavityBathWeighted β₁ β₂ ħ ω₁ ω₂ (n, m + 1, 1) := by
  rw [cavityBathWeighted_mk, cavityBathWeighted_mk]; push_cast; linear_combination ħ * hβω

/-- Bounded Fock-diagonal multiplication operator `diagCLM d hd` on `CavityTwoLevelSpace`. -/
def diagCLM (d : CavityTwoLevelIdx → ℂ) (hd : BddAbove (Set.range fun idx ↦ ‖d idx‖)) :
    CavityTwoLevelSpace →L[ℂ] CavityTwoLevelSpace :=
  weightedPullCLM d (max hd.some 0) (le_max_right _ 0)
    (fun idx ↦ (hd.some_mem ⟨idx, rfl⟩).trans (le_max_left _ 0)) id (fun _ _ _ _ h ↦ h)
@[simp, grind =] theorem diagCLM_apply (d : CavityTwoLevelIdx → ℂ)
    (hd : BddAbove (Set.range fun idx ↦ ‖d idx‖)) (ψ : CavityTwoLevelSpace)
    (idx : CavityTwoLevelIdx) : diagCLM d hd ψ idx = d idx * ψ idx := by rfl

end

end Papers.arxiv_2106_01193
