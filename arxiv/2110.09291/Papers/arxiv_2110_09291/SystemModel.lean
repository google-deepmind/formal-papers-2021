module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiancheng An, Chao Xu, Derrick Wing Kwan
   Ng, Chau Yuen, Lu Gan, Lajos Hanzo, "Reconfigurable Intelligent Surface-Enhanced OFDM
   Communications via Delay Adjustable Metasurface", arXiv:2110.09291 (v1),
   https://arxiv.org/abs/2110.09291. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.WeightedRKHS
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Delay-Adjustable RIS-Enhanced OFDM System Model and Problem Formulation

Formalization of Sections II and III of *Reconfigurable Intelligent Surface-Enhanced OFDM
Communications via Delay Adjustable Metasurface* (`arXiv:2110.09291v1`).

## Main declarations

- `linearConv`: discrete linear convolution `(u * v)` of complex vectors of lengths `L₁` and `L₂`
  into `Fin (L₁ + L₂ - 1) → ℂ`, plus commutativity `linearConv_comm` and associativity
  `linearConv_assoc`.
- `damFilter`: impulse response `w_{k,m} = [0_{1×τ̄}, φ]ᵀ` of a delay-adjustable metasurface (DAM)
  element `(3)`, and `linearConv_damFilter` showing `h * w` shifts `h` by `τ` and scales by `φ`.
- `zeroPad`, `cyclicShiftMatrix`: zero-padded CIR `h_{k,m}` and cyclic delay permutation matrix
  `S_{k,m}` `(4)` (`line 98`) via `Matrix.circulant`, with unitarity and shift identities.
- `dftMatrix`: the `N × N` DFT matrix `(Matrix.unnormalizedDftMatrix N)ᴴ` whose `(n, l)` entry is
  `exp (-2πi n l / N)`, matching `f_nᴴ` in `(7)`–`(8)` and `Fig. 2`, together with the scaled
  Parseval identity `sum_norm_sq_dftMatrix_mulVec`.
- `compositeElementCIR`, `risCompositeCIR`, `compositeCIR`, `shiftedChannelMatrix`: individual and
  superimposed channel impulse responses `g_k` and `g̃` `(4)`–`(5)`, plus Kronecker-product matrix
  equivalence `risCompositeCIR_eq_blockShift_kronecker` and
  `compositeCIR_eq_shiftedChannelMatrix_mulVec`.
- `subcarrierCFR`, `achievableRate`: channel frequency response `d_n` `(7)` and OFDM achievable
  rate `R(p, φ, τ̄)` `(8)`.
- `PowerFeasible`, `ReflectionFeasible`, `DelayFeasible`, `ProblemP1Feasible`, `problemP1Obj`:
  feasibility constraints `(9b)`–`(9f)` and objective `(9a)` of joint optimization problem `(P1)`.

## Source correspondence

- `bare_jrnl_comsoc.tex` Section II: lines 86–115, equations `(1)`–`(8)`.
- `bare_jrnl_comsoc.tex` Section III: lines 116–126, problem `(P1)` equations `(9a)`–`(9f)`.

## Formalization Notes

None in the system model equations once zero-padding requires `L_k ≤ N` and cyclic shifts satisfy
`τ̄_{k,m} ≤ N` (which holds whenever `N_CP ≤ N` and `L_k + τ̄_{k,m} ≤ N_CP`).
-/

public section

open scoped BigOperators Matrix ComplexConjugate Kronecker

namespace Papers.arxiv_2110_09291

/-! ### Discrete Linear Convolution and DAM Element Filter -/

section Convolution

/-- Discrete linear convolution `u * v` of length-`L₁` and length-`L₂` complex signals, producing
a signal of length `L₁ + L₂ - 1` whenever `L₁, L₂ ≥ 1` (and empty when `L₁ + L₂ - 1 = 0`). -/
noncomputable def linearConv {L₁ L₂ : ℕ} (u : Fin L₁ → ℂ) (v : Fin L₂ → ℂ) :
    Fin (L₁ + L₂ - 1) → ℂ :=
  fun l ↦ ∑ i : Fin L₁, ∑ j : Fin L₂, if (i : ℕ) + (j : ℕ) = (l : ℕ) then u i * v j else 0

theorem linearConv_def {L₁ L₂ : ℕ} (u : Fin L₁ → ℂ) (v : Fin L₂ → ℂ) :
    linearConv u v =
      fun l : Fin (L₁ + L₂ - 1) ↦ ∑ i : Fin L₁, ∑ j : Fin L₂,
        if (i : ℕ) + (j : ℕ) = (l : ℕ) then u i * v j else 0 := by
  rfl

@[simp, grind =]
theorem linearConv_apply {L₁ L₂ : ℕ} (u : Fin L₁ → ℂ) (v : Fin L₂ → ℂ) (l : Fin (L₁ + L₂ - 1)) :
    linearConv u v l =
      ∑ i : Fin L₁, ∑ j : Fin L₂, if (i : ℕ) + (j : ℕ) = (l : ℕ) then u i * v j else 0 := by
  rfl

/-- Commutativity of discrete linear convolution up to length cast `(L₁ + L₂ - 1 = L₂ + L₁ - 1)`:
`(u * v)_l = (v * u)_l`. -/
theorem linearConv_comm {L₁ L₂ : ℕ} (u : Fin L₁ → ℂ) (v : Fin L₂ → ℂ)
    (l : Fin (L₁ + L₂ - 1)) :
    linearConv u v l = linearConv v u ⟨l.1, by omega⟩ := by
  simp only [linearConv_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : (i : ℕ) + (j : ℕ) = (l : ℕ)
  · have h' : (j : ℕ) + (i : ℕ) = (l : ℕ) := by omega
    simp [h, h', mul_comm]
  · have h' : (j : ℕ) + (i : ℕ) ≠ (l : ℕ) := by omega
    simp [h, h']

/-- Associativity of discrete linear convolution for positive-length signals:
`(u * v) * w` matches `u * (v * w)` entrywise. -/
theorem linearConv_assoc {L₁ L₂ L₃ : ℕ} (h₁ : 0 < L₁) (h₂ : 0 < L₂) (h₃ : 0 < L₃)
    (u : Fin L₁ → ℂ) (v : Fin L₂ → ℂ) (w : Fin L₃ → ℂ)
    (l : Fin ((L₁ + L₂ - 1) + L₃ - 1)) :
    linearConv (linearConv u v) w l =
      linearConv u (linearConv v w) ⟨l.1, by omega⟩ := by
  simp only [linearConv_apply]
  have expandLeft :
      ∑ a : Fin (L₁ + L₂ - 1), ∑ k : Fin L₃,
          (if (a : ℕ) + (k : ℕ) = (l : ℕ) then
            (∑ i : Fin L₁, ∑ j : Fin L₂,
              if (i : ℕ) + (j : ℕ) = (a : ℕ) then u i * v j else 0) * w k
          else 0) =
        ∑ i : Fin L₁, ∑ j : Fin L₂, ∑ k : Fin L₃,
          if (i : ℕ) + (j : ℕ) + (k : ℕ) = (l : ℕ) then u i * v j * w k else 0 := by
    trans ∑ a : Fin (L₁ + L₂ - 1), ∑ i : Fin L₁, ∑ j : Fin L₂, ∑ k : Fin L₃,
        if (i : ℕ) + (j : ℕ) = (a : ℕ) ∧ (a : ℕ) + (k : ℕ) = (l : ℕ)
        then u i * v j * w k else 0
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hswap :
          (∑ k : Fin L₃,
            if (a : ℕ) + (k : ℕ) = (l : ℕ) then
              (∑ i : Fin L₁, ∑ j : Fin L₂,
                if (i : ℕ) + (j : ℕ) = (a : ℕ) then u i * v j else 0) * w k
            else 0) =
          ∑ k : Fin L₃, ∑ i : Fin L₁, ∑ j : Fin L₂,
            if (i : ℕ) + (j : ℕ) = (a : ℕ) ∧ (a : ℕ) + (k : ℕ) = (l : ℕ)
            then u i * v j * w k else 0 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hak : (a : ℕ) + (k : ℕ) = (l : ℕ)
        · simp only [hak, ↓reduceIte, and_true, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs <;> simp
        · simp [hak]
      rw [hswap, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hij : (i : ℕ) + (j : ℕ) < L₁ + L₂ - 1 := by omega
      let a₀ : Fin (L₁ + L₂ - 1) := ⟨(i : ℕ) + (j : ℕ), hij⟩
      have hsingle : ∀ a : Fin (L₁ + L₂ - 1),
          (if (i : ℕ) + (j : ℕ) = (a : ℕ) ∧ (a : ℕ) + (k : ℕ) = (l : ℕ)
            then u i * v j * w k else 0) =
          (if a = a₀ then
            (if (i : ℕ) + (j : ℕ) + (k : ℕ) = (l : ℕ) then u i * v j * w k else 0)
          else 0) := fun a ↦ by
        by_cases ha : a = a₀
        · subst ha; simp [a₀]
        · have hne : (i : ℕ) + (j : ℕ) ≠ (a : ℕ) := fun heq ↦
            ha (Fin.ext heq.symm)
          simp [ha, hne]
      simp_rw [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have expandRight :
      ∑ i : Fin L₁, ∑ b : Fin (L₂ + L₃ - 1),
          (if (i : ℕ) + (b : ℕ) = (l : ℕ) then
            u i * (∑ j : Fin L₂, ∑ k : Fin L₃,
              if (j : ℕ) + (k : ℕ) = (b : ℕ) then v j * w k else 0)
          else 0) =
        ∑ i : Fin L₁, ∑ j : Fin L₂, ∑ k : Fin L₃,
          if (i : ℕ) + (j : ℕ) + (k : ℕ) = (l : ℕ) then u i * v j * w k else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    trans ∑ b : Fin (L₂ + L₃ - 1), ∑ j : Fin L₂, ∑ k : Fin L₃,
        if (j : ℕ) + (k : ℕ) = (b : ℕ) ∧ (i : ℕ) + (b : ℕ) = (l : ℕ)
        then u i * v j * w k else 0
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hib : (i : ℕ) + (b : ℕ) = (l : ℕ)
      · simp only [hib, ↓reduceIte, and_true, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs <;> simp [mul_assoc]
      · simp [hib]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hjk : (j : ℕ) + (k : ℕ) < L₂ + L₃ - 1 := by omega
      let b₀ : Fin (L₂ + L₃ - 1) := ⟨(j : ℕ) + (k : ℕ), hjk⟩
      have hsingle : ∀ b : Fin (L₂ + L₃ - 1),
          (if (j : ℕ) + (k : ℕ) = (b : ℕ) ∧ (i : ℕ) + (b : ℕ) = (l : ℕ)
            then u i * v j * w k else 0) =
          (if b = b₀ then
            (if (i : ℕ) + (j : ℕ) + (k : ℕ) = (l : ℕ) then u i * v j * w k else 0)
          else 0) := fun b ↦ by
        by_cases hb : b = b₀
        · subst hb
          have hcond : (j : ℕ) + (k : ℕ) = (b₀ : ℕ) := rfl
          by_cases hsum : (i : ℕ) + ((j : ℕ) + (k : ℕ)) = (l : ℕ)
          · have h1 : (i : ℕ) + (b₀ : ℕ) = (l : ℕ) := by omega
            have h2 : (i : ℕ) + (j : ℕ) + (k : ℕ) = (l : ℕ) := by omega
            simp [hcond, h1, h2]
          · have h1 : (i : ℕ) + (b₀ : ℕ) ≠ (l : ℕ) := by omega
            have h2 : (i : ℕ) + (j : ℕ) + (k : ℕ) ≠ (l : ℕ) := by omega
            simp [hcond, h1, h2]
        · have hne : (j : ℕ) + (k : ℕ) ≠ (b : ℕ) := fun heq ↦
            hb (Fin.ext heq.symm)
          simp [hb, hne]
      simp_rw [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [expandLeft]
  exact expandRight.symm

/-- Impulse response vector `w = [0_{1×τ̄}, φ]ᵀ` of length `τ̄ + 1` modeling a delay-adjustable
metasurface element with delay `τ̄` and reflection coefficient `φ` (`bare_jrnl_comsoc.tex`
eq. `(3)`). -/
def damFilter (τ : ℕ) (φ : ℂ) : Fin (τ + 1) → ℂ :=
  fun i ↦ if (i : ℕ) = τ then φ else 0

theorem damFilter_def (τ : ℕ) (φ : ℂ) :
    damFilter τ φ = fun i : Fin (τ + 1) ↦ if (i : ℕ) = τ then φ else 0 := by
  rfl

@[simp, grind =]
theorem damFilter_apply (τ : ℕ) (φ : ℂ) (i : Fin (τ + 1)) :
    damFilter τ φ i = if (i : ℕ) = τ then φ else 0 := by
  rfl

/-- Convolving a signal `h` of length `L` with `damFilter τ φ` shifts `h` by `τ` taps and
scales by `φ`, corresponding to `u * w * v = w * u * v` in `bare_jrnl_comsoc.tex` line 96. -/
theorem linearConv_damFilter {L τ : ℕ} (h : Fin L → ℂ) (φ : ℂ)
    (l : Fin (L + (τ + 1) - 1)) :
    linearConv h (damFilter τ φ) l =
      if hτ : τ ≤ (l : ℕ) then φ * h ⟨(l : ℕ) - τ, by omega⟩ else 0 := by
  simp only [linearConv_apply, damFilter_apply]
  have hinner : ∀ i : Fin L,
      (∑ j : Fin (τ + 1),
        if (i : ℕ) + (j : ℕ) = (l : ℕ) then h i * (if (j : ℕ) = τ then φ else 0) else 0) =
      if (i : ℕ) + τ = (l : ℕ) then φ * h i else 0 := fun i ↦ by
    let jτ : Fin (τ + 1) := ⟨τ, Nat.lt_succ_self τ⟩
    trans ∑ j : Fin (τ + 1), if j = jτ then
        (if (i : ℕ) + τ = (l : ℕ) then φ * h i else 0) else 0
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j = jτ
      · subst hj; simp [jτ, mul_comm]
      · have hjne : (j : ℕ) ≠ τ := fun heq ↦ hj (Fin.ext heq)
        simp [hj, hjne]
    · simp
  simp_rw [hinner]
  split_ifs with hτ
  · have hi₀ : (l : ℕ) - τ < L := by omega
    let i₀ : Fin L := ⟨(l : ℕ) - τ, hi₀⟩
    trans ∑ i : Fin L, if i = i₀ then φ * h i₀ else 0
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i = i₀
      · subst hi
        have heq : (i₀ : ℕ) + τ = (l : ℕ) := by simp [i₀]; omega
        simp [heq]
      · have hine : (i : ℕ) + τ ≠ (l : ℕ) := fun heq ↦ hi (Fin.ext (by simp [i₀]; omega))
        simp [hi, hine]
    · simp [i₀]
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hine : (i : ℕ) + τ ≠ (l : ℕ) := by omega
    simp [hine]

end Convolution

/-! ### Zero-Padding, Cyclic Delay Matrix, and Unnormalized DFT -/

section ChannelsAndTransforms

/-- Zero-pad a length-`L` vector to length `N` (putting `0` at indices `≥ L`). When `L ≤ N`,
this matches `h_{k,m} = [(u_{k,m} * v_{k,m})ᵀ, 0_{1×(N - L_k)}]ᵀ`. -/
@[expose] def zeroPad {L N : ℕ} (v : Fin L → ℂ) : Fin N → ℂ :=
  fun i ↦ if h : (i : ℕ) < L then v ⟨i.1, h⟩ else 0

theorem zeroPad_def {L N : ℕ} (v : Fin L → ℂ) :
    zeroPad v = fun i : Fin N ↦ if h : (i : ℕ) < L then v ⟨i.1, h⟩ else 0 := by
  rfl

@[simp, grind =]
theorem zeroPad_apply {L N : ℕ} (v : Fin L → ℂ) (i : Fin N) :
    zeroPad v i = if h : (i : ℕ) < L then v ⟨i.1, h⟩ else 0 := by
  rfl

theorem zeroPad_apply_lt {L N : ℕ} (v : Fin L → ℂ) {i : Fin N} (hi : (i : ℕ) < L) :
    zeroPad v i = v ⟨i.1, hi⟩ := by
  simp [zeroPad_apply, hi]

theorem zeroPad_apply_ge {L N : ℕ} (v : Fin L → ℂ) {i : Fin N} (hi : L ≤ (i : ℕ)) :
    zeroPad v i = 0 := by
  simp [zeroPad_apply, Nat.not_lt_of_ge hi]

/-- Cyclic delay matrix `S(N, τ) : Matrix (Fin N) (Fin N) ℂ` representing cyclic shift by `τ`
samples `(S v) i = v (i - τ)` (`bare_jrnl_comsoc.tex` line 98, eq. `(4)`). Defined via
`Matrix.circulant` on the `τ`-th standard basis vector. -/
noncomputable def cyclicShiftMatrix (N τ : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.circulant (fun i : Fin N ↦ if (i : ℕ) = τ % N then (1 : ℂ) else 0)

theorem cyclicShiftMatrix_def (N τ : ℕ) :
    cyclicShiftMatrix N τ =
      Matrix.circulant (fun i : Fin N ↦ if (i : ℕ) = τ % N then (1 : ℂ) else 0) := by
  rfl

theorem cyclicShiftMatrix_apply (N τ : ℕ) (i j : Fin N) :
    cyclicShiftMatrix N τ i j = if ((i - j : Fin N) : ℕ) = τ % N then 1 else 0 := by
  rfl

/-- Applying `cyclicShiftMatrix N τ` to a vector `v : Fin N → ℂ` shifts indices by `-τ`
modulo `N`: `(S(N, τ) *ᵥ v) i = v (i - (τ : Fin N))`. -/
@[simp, grind =]
theorem cyclicShiftMatrix_mulVec {N : ℕ} [NeZero N] (τ : ℕ) (v : Fin N → ℂ) (i : Fin N) :
    (cyclicShiftMatrix N τ *ᵥ v) i = v (i - ⟨τ % N, Nat.mod_lt τ (NeZero.pos N)⟩) := by
  let t : Fin N := ⟨τ % N, Nat.mod_lt τ (NeZero.pos N)⟩
  let j₀ : Fin N := i - t
  rw [Matrix.mulVec, dotProduct]
  trans ∑ j : Fin N, if j = j₀ then v j₀ else 0
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [cyclicShiftMatrix_apply]
    by_cases hj : j = j₀
    · subst hj
      have hsub : ((i - j₀ : Fin N) : ℕ) = τ % N := by
        have : i - (i - t) = t := sub_sub_cancel i t
        simp [j₀, this, t]
      simp [hsub]
    · have hne : ((i - j : Fin N) : ℕ) ≠ τ % N := by
        intro heq
        apply hj
        have ht : i - j = t := Fin.ext heq
        calc j = i - (i - j) := (sub_sub_cancel i j).symm
          _ = i - t := by rw [ht]
      simp [hj, hne]
  · simp [j₀, t]

/-- When `τ < N` and `v` is supported on `< L` with `L + τ ≤ N`, `cyclicShiftMatrix N τ *ᵥ v`
acts as an exact causal delay shift with zero wrap-around (`S_{k,m} h_{k,m}`). -/
theorem cyclicShiftMatrix_mulVec_of_zeroPad {N L τ : ℕ} [NeZero N]
    (hL : 0 < L) (hLN : L + τ ≤ N) (v : Fin L → ℂ) (i : Fin N) :
    (cyclicShiftMatrix N τ *ᵥ zeroPad v) i =
      if h : τ ≤ (i : ℕ) ∧ (i : ℕ) < L + τ then v ⟨(i : ℕ) - τ, by omega⟩ else 0 := by
  have hiN : (i : ℕ) < N := i.2
  have hτN : τ < N := by omega
  have hmod : τ % N = τ := Nat.mod_eq_of_lt hτN
  rw [cyclicShiftMatrix_mulVec]
  set t : Fin N := ⟨τ % N, Nat.mod_lt τ (NeZero.pos N)⟩
  have ht : (t : ℕ) = τ := hmod
  have hsub_val : ((i - t : Fin N) : ℕ) =
      if τ ≤ (i : ℕ) then (i : ℕ) - τ else N + (i : ℕ) - τ := by
    by_cases h1 : τ ≤ (i : ℕ)
    · have hle : t ≤ i := Fin.le_def.mpr (by rw [ht]; exact h1)
      rw [Fin.coe_sub_iff_le.mpr hle, ht, ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
    · have hlt : i < t := Fin.lt_def.mpr (by rw [ht]; omega)
      rw [Fin.coe_sub_iff_lt.mpr hlt, ht, ite_eq_right_iff.mpr fun h ↦ absurd h h1]
  rw [zeroPad_apply]
  by_cases hτi : τ ≤ (i : ℕ)
  · have hval : ((i - t : Fin N) : ℕ) = (i : ℕ) - τ := by
      rw [hsub_val, ite_eq_left_iff.mpr fun h ↦ absurd hτi h]
    by_cases hiL : (i : ℕ) < L + τ
    · have h1 : ((i - t : Fin N) : ℕ) < L := by rw [hval]; omega
      simp only [h1, hτi, hiL, and_self, dite_true]
      congr 1; exact Fin.ext hval
    · have h1 : ¬ ((i - t : Fin N) : ℕ) < L := by rw [hval]; omega
      simp only [h1, hiL, and_false, dite_false]
  · have hval : ((i - t : Fin N) : ℕ) = N + (i : ℕ) - τ := by
      rw [hsub_val, ite_eq_right_iff.mpr fun h ↦ absurd h hτi]
    have h1 : ¬ ((i - t : Fin N) : ℕ) < L := by rw [hval]; omega
    simp only [h1, hτi, false_and, dite_false]

/-- `cyclicShiftMatrix N τ` is a permutation (hence unitary) matrix over `ℂ`:
`(cyclicShiftMatrix N τ)ᴴ * cyclicShiftMatrix N τ = 1`. -/
theorem cyclicShiftMatrix_conjTranspose_mul_self (N τ : ℕ) [NeZero N] :
    (cyclicShiftMatrix N τ)ᴴ * cyclicShiftMatrix N τ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  let t : Fin N := ⟨τ % N, Nat.mod_lt τ (NeZero.pos N)⟩
  let r₀ : Fin N := i + t
  trans ∑ r : Fin N, if r = r₀ then (if i = j then (1 : ℂ) else 0) else 0
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Matrix.conjTranspose_apply, cyclicShiftMatrix_apply]
    by_cases hr : r = r₀
    · subst hr
      have hri : ((r₀ - i : Fin N) : ℕ) = τ % N := by
        have : r₀ - i = t := add_sub_cancel_left i t
        simp [this, t]
      by_cases hij : i = j
      · subst hij; simp [hri]
      · have hrj : r₀ - j ≠ t := fun h ↦ hij (by
          have h1 : (r₀ - j) + j = t + j := congrArg (· + j) h
          rw [sub_add_cancel] at h1
          have h2 : i + t = j + t := by simpa [r₀, add_comm t j] using h1
          exact add_right_cancel h2)
        have hrj' : ((r₀ - j : Fin N) : ℕ) ≠ τ % N := fun h ↦ hrj (Fin.ext h)
        simp [hri, hrj', hij]
    · have hne : ((r - i : Fin N) : ℕ) ≠ τ % N := fun h ↦ hr (by
        have ht : r - i = t := Fin.ext h
        calc r = (r - i) + i := (sub_add_cancel r i).symm
          _ = t + i := by rw [ht]
          _ = i + t := add_comm t i)
      split_ifs with h1 h2
      · exfalso; exact hne h1
      · simp
      · simp
      · simp
  · simp

/-- Norm preservation under cyclic shift:
`∑ i, ‖(cyclicShiftMatrix N τ *ᵥ v) i‖^2 = ∑ i, ‖v i‖^2`. -/
theorem sum_norm_sq_cyclicShiftMatrix_mulVec {N : ℕ} [NeZero N] (τ : ℕ) (v : Fin N → ℂ) :
    ∑ i : Fin N, ‖(cyclicShiftMatrix N τ *ᵥ v) i‖ ^ 2 = ∑ i : Fin N, ‖v i‖ ^ 2 := by
  let t : Fin N := ⟨τ % N, Nat.mod_lt τ (NeZero.pos N)⟩
  simp_rw [cyclicShiftMatrix_mulVec]
  exact Fintype.sum_equiv (Equiv.subRight t) _ _ fun _ ↦ rfl

/-- The `N × N` DFT matrix `F` whose `n`-th row `(F n l)` is `exp (-2πi n l / N)`
(`(Matrix.unnormalizedDftMatrix N)ᴴ` from `PaperLib.Analysis.Fourier.WeightedRKHS`), matching
`f_nᴴ` in `bare_jrnl_comsoc.tex` eqs. `(7)`–`(8)`, `Fig. 2`, and `Lemma 2`. -/
noncomputable def dftMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  (Matrix.unnormalizedDftMatrix N)ᴴ

theorem dftMatrix_def (N : ℕ) :
    dftMatrix N = (Matrix.unnormalizedDftMatrix N)ᴴ := by
  rfl

@[simp, grind =]
theorem dftMatrix_apply (N : ℕ) (n l : Fin N) :
    dftMatrix N n l =
      Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (l : ℂ) / (N : ℂ))) :=
  Matrix.unnormalizedDftMatrix_conjTranspose_apply N n l

/-- Every entry of `dftMatrix N` has unit modulus (`‖dftMatrix N n l‖ = 1`), matching `Fig. 2`
where a unit-modulus one-tap RIS channel has flat CFR amplitude `1`. -/
theorem norm_dftMatrix_apply (N : ℕ) (n l : Fin N) :
    ‖dftMatrix N n l‖ = 1 := by
  rw [dftMatrix_apply,
    show -(2 * Real.pi * Complex.I * (n : ℂ) * (l : ℂ) / (N : ℂ)) =
      ((-2 * Real.pi * (n : ℝ) * (l : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- `dftMatrix N` is symmetric (`(dftMatrix N)ᵀ = dftMatrix N`). -/
theorem dftMatrix_transpose (N : ℕ) : (dftMatrix N)ᵀ = dftMatrix N := by
  ext n l
  simp only [Matrix.transpose_apply, dftMatrix_apply]
  congr 2; ring

/-- Orthogonal scaling: `(dftMatrix N)ᴴ * dftMatrix N = N • 1` for `N ≥ 1`. -/
theorem conjTranspose_dftMatrix_mul {N : ℕ} (hN : 1 ≤ N) :
    (dftMatrix N)ᴴ * dftMatrix N = (N : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  rw [dftMatrix_def, Matrix.conjTranspose_conjTranspose]
  exact Matrix.unnormalizedDftMatrix_mul_conjTranspose hN

/-- Orthogonal scaling: `dftMatrix N * (dftMatrix N)ᴴ = N • 1` for `N ≥ 1`. -/
theorem dftMatrix_mul_conjTranspose {N : ℕ} (hN : 1 ≤ N) :
    dftMatrix N * (dftMatrix N)ᴴ = (N : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  rw [dftMatrix_def, Matrix.conjTranspose_conjTranspose]
  exact Matrix.conjTranspose_unnormalizedDftMatrix_mul hN

/-- Parseval identity for the unnormalized DFT matrix `dftMatrix N`:
`∑ n, ‖(dftMatrix N *ᵥ v) n‖ ^ 2 = N * ∑ l, ‖v l‖ ^ 2` (`N ≥ 1`). -/
theorem sum_norm_sq_dftMatrix_mulVec {N : ℕ} (hN : 1 ≤ N) (v : Fin N → ℂ) :
    ∑ n : Fin N, ‖(dftMatrix N *ᵥ v) n‖ ^ 2 = (N : ℝ) * ∑ l : Fin N, ‖v l‖ ^ 2 := by
  have hre : (∑ n : Fin N, ‖(dftMatrix N *ᵥ v) n‖ ^ 2 : ℝ) =
      (∑ n : Fin N, (star ((dftMatrix N *ᵥ v) n) * (dftMatrix N *ᵥ v) n)).re := by
    simp only [Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hdot : ∑ n : Fin N, star ((dftMatrix N *ᵥ v) n) * (dftMatrix N *ᵥ v) n =
      star v ⬝ᵥ (((dftMatrix N)ᴴ * dftMatrix N) *ᵥ v) := by
    calc ∑ n : Fin N, star ((dftMatrix N *ᵥ v) n) * (dftMatrix N *ᵥ v) n
      _ = star (dftMatrix N *ᵥ v) ⬝ᵥ (dftMatrix N *ᵥ v) := rfl
      _ = ((star v) ᵥ* (dftMatrix N)ᴴ) ⬝ᵥ (dftMatrix N *ᵥ v) := by
          rw [Matrix.star_mulVec]
      _ = star v ⬝ᵥ ((dftMatrix N)ᴴ *ᵥ (dftMatrix N *ᵥ v)) :=
          (Matrix.dotProduct_mulVec (star v) (dftMatrix N)ᴴ (dftMatrix N *ᵥ v)).symm
      _ = star v ⬝ᵥ (((dftMatrix N)ᴴ * dftMatrix N) *ᵥ v) := by
          rw [Matrix.mulVec_mulVec]
  rw [hre, hdot, conjTranspose_dftMatrix_mul hN, Matrix.smul_mulVec, Matrix.one_mulVec]
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Complex.re_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp [mul_left_comm, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

end ChannelsAndTransforms

/-! ### Composite Channel, OFDM Rate, and Problem (P1) -/

section SystemModelAndP1

/-- Composite CIR contributed by reflecting element `(k, m)`:
`φ k m • (cyclicShiftMatrix N (τ k m) *ᵥ zeroPad (h k m))` (`bare_jrnl_comsoc.tex` eq. `(4)`). -/
noncomputable def compositeElementCIR {K M N : ℕ} (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ)
    (φ : Fin K → Fin M → ℂ) (τ : Fin K → Fin M → ℕ)
    (k : Fin K) (m : Fin M) : Fin N → ℂ :=
  φ k m • (cyclicShiftMatrix N (τ k m) *ᵥ zeroPad (h k m))

theorem compositeElementCIR_def {K M N : ℕ} (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ)
    (φ : Fin K → Fin M → ℂ) (τ : Fin K → Fin M → ℕ)
    (k : Fin K) (m : Fin M) :
    compositeElementCIR L h φ τ k m =
      φ k m • (cyclicShiftMatrix N (τ k m) *ᵥ zeroPad (h k m)) := by
  rfl

@[simp, grind =]
theorem compositeElementCIR_apply {K M N : ℕ} (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ)
    (φ : Fin K → Fin M → ℂ) (τ : Fin K → Fin M → ℕ)
    (k : Fin K) (m : Fin M) (i : Fin N) :
    compositeElementCIR L h φ τ k m i =
      φ k m * (cyclicShiftMatrix N (τ k m) *ᵥ zeroPad (h k m)) i := by
  rfl

/-- Composite BS-RIS-UE CIR `g_k` via the `k`-th RIS (`bare_jrnl_comsoc.tex` eq. `(4)`):
`g_k = ∑_{m=1}^M φ_{k,m} S_{k,m} h_{k,m}`. -/
noncomputable def risCompositeCIR {K M N : ℕ} (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ)
    (φ : Fin K → Fin M → ℂ) (τ : Fin K → Fin M → ℕ) (k : Fin K) : Fin N → ℂ :=
  ∑ m : Fin M, compositeElementCIR (N := N) L h φ τ k m

theorem risCompositeCIR_def {K M N : ℕ} (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ)
    (φ : Fin K → Fin M → ℂ) (τ : Fin K → Fin M → ℕ) (k : Fin K) :
    risCompositeCIR (N := N) L h φ τ k =
      ∑ m : Fin M, compositeElementCIR (N := N) L h φ τ k m := by
  rfl

@[simp, grind =]
theorem risCompositeCIR_apply {K M N : ℕ} (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ)
    (φ : Fin K → Fin M → ℂ) (τ : Fin K → Fin M → ℕ) (k : Fin K) (i : Fin N) :
    risCompositeCIR L h φ τ k i =
      ∑ m : Fin M, compositeElementCIR L h φ τ k m i := by
  simp [risCompositeCIR_def]

/-- Matrix form `S_k * Φ_k * vec(H_k)` of `risCompositeCIR` (`bare_jrnl_comsoc.tex` eq. `(4)`),
where `Φ_k = diag(φ_k) ⊗ I_N` and `S_k` concatenates `S_{k,m}` horizontally. -/
theorem risCompositeCIR_eq_blockShift_kronecker {K M N : ℕ} (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ)
    (φ : Fin K → Fin M → ℂ) (τ : Fin K → Fin M → ℕ) (k : Fin K) :
    risCompositeCIR (N := N) L h φ τ k =
      ((Matrix.of fun (i : Fin N) (p : Fin M × Fin N) ↦ cyclicShiftMatrix N (τ k p.1) i p.2) *
        (Matrix.diagonal (φ k) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ))) *ᵥ
        fun p : Fin M × Fin N ↦ zeroPad (h k p.1) p.2 := by
  ext i
  rw [risCompositeCIR_apply, ← Matrix.mulVec_mulVec]
  simp only [compositeElementCIR_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.one_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hinner :
      (∑ m' : Fin M, ∑ j' : Fin N,
        ((if m = m' then φ k m else 0) * (if j = j' then (1 : ℂ) else 0)) *
          zeroPad (h k m') j') =
      φ k m * zeroPad (h k m) j := by
    trans ∑ m' : Fin M, if m = m' then
        (∑ j' : Fin N, if j = j' then φ k m * zeroPad (h k m) j else 0)
      else 0
    · refine Finset.sum_congr rfl fun m' _ ↦ ?_
      by_cases hm : m = m'
      · subst hm
        simp only [ite_true, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ]
      · simp [hm]
    · simp
  rw [hinner, mul_left_comm]

/-- Total composite CIR `g̃ = ∑_{k=1}^K g_k = ∑_{k,m} φ_{k,m} S_{k,m} h_{k,m}`
(`bare_jrnl_comsoc.tex` eq. `(5)`). -/
noncomputable def compositeCIR {K M N : ℕ} (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ)
    (φ : Fin K → Fin M → ℂ) (τ : Fin K → Fin M → ℕ) : Fin N → ℂ :=
  ∑ k : Fin K, risCompositeCIR (N := N) L h φ τ k

theorem compositeCIR_def {K M N : ℕ} (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ)
    (φ : Fin K → Fin M → ℂ) (τ : Fin K → Fin M → ℕ) :
    compositeCIR (N := N) L h φ τ = ∑ k : Fin K, risCompositeCIR (N := N) L h φ τ k := by
  rfl

@[simp, grind =]
theorem compositeCIR_apply {K M N : ℕ} (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ)
    (φ : Fin K → Fin M → ℂ) (τ : Fin K → Fin M → ℕ) (i : Fin N) :
    compositeCIR L h φ τ i =
      ∑ k : Fin K, ∑ m : Fin M, compositeElementCIR L h φ τ k m i := by
  simp [compositeCIR_def]

/-- Matrix `T(τ)` whose `(i, (k, m))` entry is `(S_{k,m} h_{k,m})_i` (`bare_jrnl_comsoc.tex`
Section IV-B, eq. `(16a)`). -/
noncomputable def shiftedChannelMatrix {K M N : ℕ} (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ) (τ : Fin K → Fin M → ℕ) :
    Matrix (Fin N) (Fin K × Fin M) ℂ :=
  Matrix.of fun i km ↦ (cyclicShiftMatrix N (τ km.1 km.2) *ᵥ zeroPad (h km.1 km.2)) i

theorem shiftedChannelMatrix_def {K M N : ℕ} (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ) (τ : Fin K → Fin M → ℕ) :
    shiftedChannelMatrix (N := N) L h τ =
      Matrix.of fun i km ↦ (cyclicShiftMatrix N (τ km.1 km.2) *ᵥ zeroPad (h km.1 km.2)) i := by
  rfl

@[simp, grind =]
theorem shiftedChannelMatrix_apply {K M N : ℕ} (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ) (τ : Fin K → Fin M → ℕ)
    (i : Fin N) (km : Fin K × Fin M) :
    shiftedChannelMatrix L h τ i km =
      (cyclicShiftMatrix N (τ km.1 km.2) *ᵥ zeroPad (h km.1 km.2)) i := by
  rfl

/-- Composite CIR equals `T(τ) *ᵥ φ` (`bare_jrnl_comsoc.tex` eqs. `(5)` and `(16a)`). -/
theorem compositeCIR_eq_shiftedChannelMatrix_mulVec {K M N : ℕ} (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ)
    (φ : Fin K → Fin M → ℂ) (τ : Fin K → Fin M → ℕ) :
    compositeCIR (N := N) L h φ τ =
      shiftedChannelMatrix (N := N) L h τ *ᵥ fun km : Fin K × Fin M ↦ φ km.1 km.2 := by
  ext i
  rw [compositeCIR_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  rw [compositeElementCIR_apply, shiftedChannelMatrix_apply, mul_comm]

/-- Channel frequency response (CFR) `d_n = f_nᴴ g̃` on subcarrier `n` (`bare_jrnl_comsoc.tex`
eq. `(7)`). -/
noncomputable def subcarrierCFR {K M N : ℕ} (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ)
    (φ : Fin K → Fin M → ℂ) (τ : Fin K → Fin M → ℕ) : Fin N → ℂ :=
  dftMatrix N *ᵥ compositeCIR L h φ τ

theorem subcarrierCFR_def {K M N : ℕ} (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ)
    (φ : Fin K → Fin M → ℂ) (τ : Fin K → Fin M → ℕ) :
    subcarrierCFR L h φ τ = dftMatrix N *ᵥ compositeCIR L h φ τ := by
  rfl

@[simp, grind =]
theorem subcarrierCFR_apply {K M N : ℕ} (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ)
    (φ : Fin K → Fin M → ℂ) (τ : Fin K → Fin M → ℕ) (n : Fin N) :
    subcarrierCFR L h φ τ n =
      ∑ i : Fin N, dftMatrix N n i * compositeCIR L h φ τ i := by
  rfl

/-- Matrix factorization `d = F * T(τ) * φ` of the frequency-domain CFR vector. -/
theorem subcarrierCFR_eq_dft_mul_shiftedChannelMatrix {K M N : ℕ} (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ)
    (φ : Fin K → Fin M → ℂ) (τ : Fin K → Fin M → ℕ) :
    subcarrierCFR L h φ τ =
      (dftMatrix N * shiftedChannelMatrix L h τ) *ᵥ
        fun km : Fin K × Fin M ↦ φ km.1 km.2 := by
  rw [subcarrierCFR_def, compositeCIR_eq_shiftedChannelMatrix_mulVec, Matrix.mulVec_mulVec]

/-- Achievable OFDM rate `R(p, φ, τ̄)` in bits/s/Hz (`bare_jrnl_comsoc.tex` eq. `(8)`):
`(1 / (N + N_CP)) * ∑ n, log_2 (1 + |d_n|^2 * p_n / (Γ σ^2))`. -/
noncomputable def achievableRate {K M N : ℕ} (Ncp : ℕ) (Γ σSq : ℝ) (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ)
    (p : Fin N → ℝ) (φ : Fin K → Fin M → ℂ) (τ : Fin K → Fin M → ℕ) : ℝ :=
  ((N + Ncp : ℝ)⁻¹) *
    ∑ n : Fin N, Real.logb 2 (1 + ‖subcarrierCFR L h φ τ n‖ ^ 2 * p n / (Γ * σSq))

theorem achievableRate_def {K M N : ℕ} (Ncp : ℕ) (Γ σSq : ℝ) (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ)
    (p : Fin N → ℝ) (φ : Fin K → Fin M → ℂ) (τ : Fin K → Fin M → ℕ) :
    achievableRate Ncp Γ σSq L h p φ τ =
      ((N + Ncp : ℝ)⁻¹) *
        ∑ n : Fin N, Real.logb 2 (1 + ‖subcarrierCFR L h φ τ n‖ ^ 2 * p n / (Γ * σSq)) := by
  rfl

/-- Sum-rate objective `(9a)` of problem `(P1)`, omitting the prefactor `1 / (N + N_CP)`. -/
noncomputable def problemP1Obj {K M N : ℕ} (Γ σSq : ℝ) (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ)
    (p : Fin N → ℝ) (φ : Fin K → Fin M → ℂ) (τ : Fin K → Fin M → ℕ) : ℝ :=
  ∑ n : Fin N, Real.logb 2 (1 + ‖subcarrierCFR L h φ τ n‖ ^ 2 * p n / (Γ * σSq))

theorem problemP1Obj_def {K M N : ℕ} (Γ σSq : ℝ) (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ)
    (p : Fin N → ℝ) (φ : Fin K → Fin M → ℂ) (τ : Fin K → Fin M → ℕ) :
    problemP1Obj Γ σSq L h p φ τ =
      ∑ n : Fin N, Real.logb 2 (1 + ‖subcarrierCFR L h φ τ n‖ ^ 2 * p n / (Γ * σSq)) := by
  rfl

theorem achievableRate_eq_inv_mul_problemP1Obj {K M N : ℕ} (Ncp : ℕ) (Γ σSq : ℝ) (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ)
    (p : Fin N → ℝ) (φ : Fin K → Fin M → ℂ) (τ : Fin K → Fin M → ℕ) :
    achievableRate Ncp Γ σSq L h p φ τ =
      ((N + Ncp : ℝ)⁻¹) * problemP1Obj Γ σSq L h p φ τ := by
  rfl

/-- Nonnegativity of `achievableRate` under nonnegative power allocations and positive noise/gap
parameters (`Γ > 0`, `σSq > 0`). -/
theorem achievableRate_nonneg {K M N : ℕ} (Ncp : ℕ) {Γ σSq : ℝ}
    (hΓ : 0 < Γ) (hσ : 0 < σSq) (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ)
    {p : Fin N → ℝ} (hp : ∀ n, 0 ≤ p n) (φ : Fin K → Fin M → ℂ) (τ : Fin K → Fin M → ℕ) :
    0 ≤ achievableRate Ncp Γ σSq L h p φ τ := by
  rw [achievableRate_def]
  refine mul_nonneg (inv_nonneg.mpr (by positivity)) (Finset.sum_nonneg fun n _ ↦ ?_)
  refine Real.logb_nonneg one_lt_two ?_
  have hterm : 0 ≤ ‖subcarrierCFR L h φ τ n‖ ^ 2 * p n / (Γ * σSq) :=
    div_nonneg (mul_nonneg (sq_nonneg _) (hp n)) (mul_pos hΓ hσ).le
  linarith

/-- Transmit power constraints `(9b)–(9c)`: `0 ≤ p_n` for all `n` and `∑ n, p_n ≤ P`. -/
@[expose] def PowerFeasible {N : ℕ} (P : ℝ) (p : Fin N → ℝ) : Prop :=
  (∀ n : Fin N, 0 ≤ p n) ∧ ∑ n : Fin N, p n ≤ P

@[grind =]
theorem powerFeasible_iff {N : ℕ} (P : ℝ) (p : Fin N → ℝ) :
    PowerFeasible P p ↔ (∀ n : Fin N, 0 ≤ p n) ∧ ∑ n : Fin N, p n ≤ P :=
  Iff.rfl

/-- Unit-modulus RIS reflection coefficient constraint `(9d)`: `‖φ k m‖ = 1`. -/
@[expose] def ReflectionFeasible {K M : ℕ} (φ : Fin K → Fin M → ℂ) : Prop :=
  ∀ k : Fin K, ∀ m : Fin M, ‖φ k m‖ = 1

@[grind =]
theorem reflectionFeasible_iff {K M : ℕ} (φ : Fin K → Fin M → ℂ) :
    ReflectionFeasible φ ↔ ∀ k : Fin K, ∀ m : Fin M, ‖φ k m‖ = 1 :=
  Iff.rfl

/-- Effective per-RIS delay upper bound `τ̄'_k = min τ̄_max (N_CP - L_k)` (`bare_jrnl_comsoc.tex`
line 206). Note that natural-number subtraction `Ncp - L k` agrees with the integer margin
whenever `L k ≤ Ncp`. -/
@[expose] def effectiveDelayBound (τMax Ncp L : ℕ) : ℕ :=
  min τMax (Ncp - L)

@[simp, grind =]
theorem effectiveDelayBound_apply (τMax Ncp L : ℕ) :
    effectiveDelayBound τMax Ncp L = min τMax (Ncp - L) := by
  rfl

/-- DAM discrete delay constraints `(9e)–(9f)`: `τ k m ≤ τMax` and `L k + τ k m ≤ Ncp`.
Nonnegativity `0 ≤ τ k m` holds automatically on `ℕ`. -/
@[expose] def DelayFeasible {K M : ℕ} (τMax Ncp : ℕ) (L : Fin K → ℕ) (τ : Fin K → Fin M → ℕ) :
    Prop :=
  ∀ k : Fin K, ∀ m : Fin M, τ k m ≤ τMax ∧ L k + τ k m ≤ Ncp

@[grind =]
theorem delayFeasible_iff {K M : ℕ} (τMax Ncp : ℕ) (L : Fin K → ℕ) (τ : Fin K → Fin M → ℕ) :
    DelayFeasible τMax Ncp L τ ↔
      ∀ k : Fin K, ∀ m : Fin M, τ k m ≤ τMax ∧ L k + τ k m ≤ Ncp :=
  Iff.rfl

/-- Equivalence between constraints `(9e)–(9f)` and the reduced bound `(18b)`
`τ k m ≤ effectiveDelayBound τMax Ncp (L k)` when `L k ≤ Ncp`. -/
theorem delayFeasible_iff_le_effectiveDelayBound {K M : ℕ} (τMax Ncp : ℕ)
    {L : Fin K → ℕ} (hL : ∀ k : Fin K, L k ≤ Ncp) (τ : Fin K → Fin M → ℕ) :
    DelayFeasible τMax Ncp L τ ↔
      ∀ k : Fin K, ∀ m : Fin M, τ k m ≤ effectiveDelayBound τMax Ncp (L k) := by
  simp only [delayFeasible_iff, effectiveDelayBound_apply, le_min_iff]
  refine forall₂_congr fun k m ↦ and_congr_right fun _ ↦ ?_
  have hk := hL k
  omega

/-- Combined feasibility predicate `(9b)–(9f)` for problem `(P1)`. -/
@[expose] def ProblemP1Feasible {K M N : ℕ} (P : ℝ) (τMax Ncp : ℕ) (L : Fin K → ℕ)
    (p : Fin N → ℝ) (φ : Fin K → Fin M → ℂ) (τ : Fin K → Fin M → ℕ) : Prop :=
  PowerFeasible P p ∧ ReflectionFeasible φ ∧ DelayFeasible τMax Ncp L τ

@[grind =]
theorem problemP1Feasible_iff {K M N : ℕ} (P : ℝ) (τMax Ncp : ℕ) (L : Fin K → ℕ)
    (p : Fin N → ℝ) (φ : Fin K → Fin M → ℂ) (τ : Fin K → Fin M → ℕ) :
    ProblemP1Feasible P τMax Ncp L p φ τ ↔
      PowerFeasible P p ∧ ReflectionFeasible φ ∧ DelayFeasible τMax Ncp L τ :=
  Iff.rfl

/-- Zero power allocation, unit phase shifts, and zero delays satisfy `(P1)` feasibility whenever
`0 ≤ P` and `L k ≤ Ncp` for all `k` (non-vacuity of the feasible region of `(P1)`). -/
theorem problemP1Feasible_zero {K M N : ℕ} {P : ℝ} (hP : 0 ≤ P) (τMax Ncp : ℕ)
    {L : Fin K → ℕ} (hL : ∀ k : Fin K, L k ≤ Ncp) :
    ProblemP1Feasible (M := M) (N := N) P τMax Ncp L
      (fun _ ↦ 0) (fun _ _ ↦ 1) (fun _ _ ↦ 0) :=
  ⟨⟨fun _ ↦ le_rfl, by simp [hP]⟩, fun _ _ ↦ by simp,
    fun k _ ↦ ⟨Nat.zero_le _, by simpa using hL k⟩⟩

end SystemModelAndP1

end Papers.arxiv_2110_09291
