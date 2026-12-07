module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Usman A.
   Khan, Mohammad Pirani, Themistoklis Charalambous, "Consensus-Based Distributed Estimation in
   the Presence of Heterogeneous, Time-Invariant Delays", arXiv:2104.00394 (v2),
   https://arxiv.org/abs/2104.00394. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.Basic
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Group.Constructions
public import Papers.arxiv_2104_00394.AugmentedMatrix

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Delay-Tolerant Distributed Estimation Companion Dynamics and Repaired Stability Criteria

This module formalizes the closed-loop block-companion error family and delay-dependent Schur
stability criteria for consensus-based distributed estimation under bounded, heterogeneous,
time-invariant link delays in `arXiv:2104.00394v2`:

1. **Delayed closed-loop companion family and uniform-delay spectral identity**:
   `delayClosedLoopCompanion` and `delayFreeClosedLoop`, proving exact characteristic polynomial
   factorization, Schur stability equivalence, and real spectral radius identity
   `ρ(\underline{\widehat{A}}) = ρ(\widehat{A}_{\overline{\tau}}) ^ (1 / (\overline{\tau} + 1))`
   under uniform link delays `∀ i j, τ i j = τBar`
   (`charpoly_delayClosedLoopCompanion_of_uniform`,
   `isSchurStable_delayClosedLoopCompanion_of_uniform_iff`,
   `spectralRadius_delayClosedLoopCompanion_of_uniform`).
2. **Heterogeneous-delay block-norm small-gain criteria**:
   `isSchurStable_blockCompanion_of_sum_bound` for general norm functionals, specialized to the
   induced `ℓ_∞` row operator norm
   (`isSchurStable_delayClosedLoopCompanion_of_sum_linfty_opNorm_lt_one`)
   and to LMI quadratic Lyapunov norms `√(x ⬝ᵥ (X *ᵥ x))`
   (`isSchurStable_delayClosedLoopCompanion_of_lyapunov_sum_lt_one`,
   `isSchurStable_delayFreeClosedLoop_of_posDef_stein`).
3. **Heterogeneous-delay sensor-level Perron-majorant criteria**:
   `sensorMajorantMatrix`, `isSchurStable_delayClosedLoopCompanion_of_perronRoot_majorant_lt_one`,
   and `isSchurStable_delayClosedLoopCompanion_of_exists_pos_majorant_lt` for sensor-block-diagonal
   feedback gains.

Operational matrix `ε`-convergence time `Θ(1 / (1 - ρ))` bounds (Lemma 2) are
established in `Papers.arxiv_2104_00394.ConvergenceRate`, and the four-sensor cycle witness
(Section IV) and closed-loop estimator bridges are established in
`Papers.arxiv_2104_00394.CycleWitness`.

## Main declarations

* `Papers.arxiv_2104_00394.delayClosedLoopCompanion`,
  `Papers.arxiv_2104_00394.delayFreeClosedLoop`.
* `Papers.arxiv_2104_00394.charpoly_delayClosedLoopCompanion_of_uniform`,
  `Papers.arxiv_2104_00394.isSchurStable_delayClosedLoopCompanion_of_uniform_iff`,
  `Papers.arxiv_2104_00394.spectralRadius_delayClosedLoopCompanion_of_uniform`.
* `Papers.arxiv_2104_00394.isSchurStable_blockCompanion_of_sum_bound`,
  `Papers.arxiv_2104_00394.isSchurStable_delayClosedLoopCompanion_of_sum_linfty_opNorm_lt_one`,
  `Papers.arxiv_2104_00394.isSchurStable_delayClosedLoopCompanion_of_lyapunov_sum_lt_one`,
  `Papers.arxiv_2104_00394.isSchurStable_delayFreeClosedLoop_of_posDef_stein`.
* `Papers.arxiv_2104_00394.sensorMajorantMatrix`,
  `Papers.arxiv_2104_00394.isSchurStable_delayClosedLoopCompanion_of_perronRoot_majorant_lt_one`,
  `Papers.arxiv_2104_00394.isSchurStable_delayClosedLoopCompanion_of_exists_pos_majorant_lt`.

## Source correspondence

Corresponds to `dist_delay12.tex` (`arXiv:2104.00394v2`):
* Section III, Eqs. `\eqref{eq_err1}`, `\eqref{eq_err_nodelay}`, `\eqref{eq_succ}`:
  `delayClosedLoopCompanion`, `delayFreeClosedLoop`,
  `isSchurStable_delayFreeClosedLoop_of_posDef_stein`.
* Section III.B, Theorem 1 (`\label{thm_tau*}`, `\eqref{eq_tau*}`):
  `charpoly_delayClosedLoopCompanion_of_uniform`,
  `isSchurStable_delayClosedLoopCompanion_of_uniform_iff`,
  `spectralRadius_delayClosedLoopCompanion_of_uniform`,
  `isSchurStable_blockCompanion_of_sum_bound`,
  `isSchurStable_delayClosedLoopCompanion_of_sum_linfty_opNorm_lt_one`,
  `isSchurStable_delayClosedLoopCompanion_of_lyapunov_sum_lt_one`,
  `sensorMajorantMatrix`,
  `isSchurStable_delayClosedLoopCompanion_of_perronRoot_majorant_lt_one`.

## Formalization notes

In `arXiv:2104.00394v2`, Section III.B Theorem 1 and Eq. `\eqref{eq_tau*}`
derive `ρ(\underline{\widehat{A}}) ≤ ρ(P ⊗ A^{\overline{\tau}+1} -`
`K \overline{D}_C (P ⊗ A^{\overline{\tau}+1}))^{1 / (\overline{\tau}+1)}`
for heterogeneous link delays `τ_{ij} ≤ \overline{\tau}` from Appendix Lemma 5, whereas the
proof of Lemma 5 only establishes the uniform-delay identity
(`τ_{ij} = r`) and the heterogeneous spectral-radius bound can fail for general signed matrices
(see `Papers.arxiv_2104_00394.exists_not_isSchurStable_delayAugmented_of_signed`). Under
uniform delays `τ i j = τBar`, Eq. `\eqref{eq_tau*}` holds with equality
(`spectralRadius_delayClosedLoopCompanion_of_uniform`), while for general heterogeneous delays
`τ i j ≤ τBar`, block-norm small-gain and sensor-level Perron-majorant bounds
(`isSchurStable_delayClosedLoopCompanion_of_sum_linfty_opNorm_lt_one`,
`isSchurStable_delayClosedLoopCompanion_of_lyapunov_sum_lt_one`,
`isSchurStable_delayClosedLoopCompanion_of_perronRoot_majorant_lt_one`) provide unconditional
sufficient conditions for closed-loop Schur stability.
-/

@[expose] public section

open Filter Polynomial
open scoped Kronecker Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2104_00394

/-! ### 1. Delayed Closed-Loop Companion Family and Repaired Stability Criteria -/

section ClosedLoopCompanion

/-- Delayed closed-loop block-companion matrix `A_cl` of size
`((τBar + 1) * N * n) × ((τBar + 1) * N * n)` for consensus matrix `P`, plant matrix `A`,
innovation gain `G`, link delays `τ`, and delay bound `τBar`. -/
def delayClosedLoopCompanion {N n : ℕ} (P : Matrix (Fin N) (Fin N) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (τ : Fin N → Fin N → ℕ) (τBar : ℕ) :
    Matrix (Fin (τBar + 1) × (Fin N × Fin n)) (Fin (τBar + 1) × (Fin N × Fin n)) ℝ :=
  blockCompanion fun r ↦ (1 - G) * (delaySplitMatrix P τ r.val ⊗ₖ (A ^ (r.val + 1)))

theorem delayClosedLoopCompanion_def {N n : ℕ} (P : Matrix (Fin N) (Fin N) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (τ : Fin N → Fin N → ℕ) (τBar : ℕ) :
    delayClosedLoopCompanion P A G τ τBar =
      blockCompanion fun r ↦ (1 - G) * (delaySplitMatrix P τ r.val ⊗ₖ (A ^ (r.val + 1))) :=
  rfl

@[simp, grind =]
theorem delayClosedLoopCompanion_apply {N n : ℕ} (P : Matrix (Fin N) (Fin N) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (τ : Fin N → Fin N → ℕ) (τBar : ℕ)
    (p q : Fin (τBar + 1) × (Fin N × Fin n)) :
    delayClosedLoopCompanion P A G τ τBar p q =
      blockCompanion (fun r ↦ (1 - G) * (delaySplitMatrix P τ r.val ⊗ₖ (A ^ (r.val + 1)))) p q :=
  rfl

/-- Delay-free closed-loop error matrix `(I - G) (P ⊗ A)` of size `(N * n) × (N * n)`. -/
def delayFreeClosedLoop {N n : ℕ} (P : Matrix (Fin N) (Fin N) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) :
    Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ :=
  (1 - G) * (P ⊗ₖ A)

theorem delayFreeClosedLoop_def {N n : ℕ} (P : Matrix (Fin N) (Fin N) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) :
    delayFreeClosedLoop P A G = (1 - G) * (P ⊗ₖ A) :=
  rfl

@[simp, grind =]
theorem delayFreeClosedLoop_apply {N n : ℕ} (P : Matrix (Fin N) (Fin N) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (p q : Fin N × Fin n) :
    delayFreeClosedLoop P A G p q = ((1 - G) * (P ⊗ₖ A)) p q :=
  rfl

/-! #### 1(a). Uniform-delay exact spectral identity -/

private lemma exists_mem_spectrum_complex {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : Matrix ι ι ℂ) : (spectrum ℂ M).Nonempty := by
  have hdeg : M.charpoly.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (Matrix.charpoly_monic M).ne_zero,
      Matrix.charpoly_natDegree_eq_dim]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root M.charpoly hdeg
  exact ⟨μ, Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hμ⟩

private lemma le_spectralRadius_of_mem_complex {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} {μ : ℂ} (hμ : μ ∈ spectrum ℂ M) :
    (‖μ‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ M := by
  rw [spectralRadius_eq_of_unital]
  exact le_iSup₂ (f := fun z (_ : z ∈ spectrum ℂ M) ↦ (‖z‖₊ : ℝ≥0∞)) μ hμ

/-- Under uniform link delays `∀ i j, τ i j = τBar`, the characteristic polynomial of
`delayClosedLoopCompanion P A G τ τBar` equals `p(X ^ (τBar + 1))` where `p` is the
characteristic polynomial of `(1 - G) * (P ⊗ₖ (A ^ (τBar + 1)))`. -/
theorem charpoly_delayClosedLoopCompanion_of_uniform {N n : ℕ}
    (P : Matrix (Fin N) (Fin N) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    {τ : Fin N → Fin N → ℕ} {τBar : ℕ} (hτ : ∀ i j, τ i j = τBar) :
    (delayClosedLoopCompanion P A G τ τBar).charpoly =
      ((1 - G) * (P ⊗ₖ (A ^ (τBar + 1)))).charpoly.comp
        ((Polynomial.X : ℝ[X]) ^ (τBar + 1)) := by
  have hblocks :
      (fun r : Fin (τBar + 1) ↦ (1 - G) * (delaySplitMatrix P τ r.val ⊗ₖ (A ^ (r.val + 1)))) =
        Pi.single (Fin.last τBar) ((1 - G) * (P ⊗ₖ (A ^ (τBar + 1)))) := by
    ext r p q
    by_cases hr : r = Fin.last τBar
    · subst hr
      have hsplit : delaySplitMatrix P τ τBar = P := by
        ext i j
        simp [delaySplitMatrix_apply, hτ i j]
      simp [hsplit]
    · have hne : r.val ≠ τBar := fun h ↦ hr (Fin.ext h)
      have hsplit : delaySplitMatrix P τ r.val = 0 := by
        ext i j
        simp [delaySplitMatrix_apply, hτ i j, hne.symm]
      simp [hr, hsplit]
  rw [delayClosedLoopCompanion_def, hblocks, charpoly_blockCompanion_single]
  simp

private lemma mem_spectrum_delayClosedLoopCompanion_of_uniform_iff {N n : ℕ}
    (P : Matrix (Fin N) (Fin N) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    {τ : Fin N → Fin N → ℕ} {τBar : ℕ} (hτ : ∀ i j, τ i j = τBar) (μ : ℂ) :
    μ ∈ spectrum ℂ ((delayClosedLoopCompanion P A G τ τBar).map Complex.ofRealHom) ↔
      μ ^ (τBar + 1) ∈
        spectrum ℂ (((1 - G) * (P ⊗ₖ (A ^ (τBar + 1)))).map Complex.ofRealHom) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.mem_spectrum_iff_isRoot_charpoly,
    Polynomial.IsRoot, Polynomial.IsRoot, Matrix.charpoly_map, Matrix.charpoly_map,
    charpoly_delayClosedLoopCompanion_of_uniform P A G hτ, Polynomial.map_comp,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_comp, Polynomial.eval_pow,
    Polynomial.eval_X]

/-- Under uniform link delays `∀ i j, τ i j = τBar`, `delayClosedLoopCompanion P A G τ τBar` is
Schur stable if and only if `(1 - G) * (P ⊗ₖ (A ^ (τBar + 1)))` is Schur stable. -/
theorem isSchurStable_delayClosedLoopCompanion_of_uniform_iff {N n : ℕ}
    (P : Matrix (Fin N) (Fin N) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    {τ : Fin N → Fin N → ℕ} {τBar : ℕ} (hτ : ∀ i j, τ i j = τBar) :
    (delayClosedLoopCompanion P A G τ τBar).IsSchurStable ↔
      ((1 - G) * (P ⊗ₖ (A ^ (τBar + 1)))).IsSchurStable := by
  rw [Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one,
    Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  refine ⟨fun hstab lam hlam ↦ ?_, fun hstab μ hμ ↦ ?_⟩
  · obtain ⟨ξ, hξ⟩ := IsAlgClosed.exists_pow_nat_eq lam (Nat.succ_pos τBar)
    have hξ_mem : ξ ∈ spectrum ℂ ((delayClosedLoopCompanion P A G τ τBar).map Complex.ofRealHom) :=
      (mem_spectrum_delayClosedLoopCompanion_of_uniform_iff P A G hτ ξ).mpr (hξ ▸ hlam)
    have hξ_lt : ‖ξ‖ < 1 := hstab ξ hξ_mem
    rw [← hξ, norm_pow]
    exact pow_lt_one₀ (norm_nonneg ξ) hξ_lt (Nat.succ_ne_zero τBar)
  · have hpow_lt : ‖μ ^ (τBar + 1)‖ < 1 :=
      hstab _ ((mem_spectrum_delayClosedLoopCompanion_of_uniform_iff P A G hτ μ).mp hμ)
    rw [norm_pow] at hpow_lt
    by_contra! hge
    exact hpow_lt.not_ge (one_le_pow₀ hge)

/-- Under uniform link delays `∀ i j, τ i j = τBar` with `0 < N` and `0 < n`, the real spectral
radius of `delayClosedLoopCompanion P A G τ τBar` equals
`ρ((1 - G) * (P ⊗ₖ (A ^ (τBar + 1)))) ^ (1 / (τBar + 1))`. -/
theorem spectralRadius_delayClosedLoopCompanion_of_uniform {N n : ℕ} (hN : 0 < N) (hn : 0 < n)
    (P : Matrix (Fin N) (Fin N) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    {τ : Fin N → Fin N → ℕ} {τBar : ℕ} (hτ : ∀ i j, τ i j = τBar) :
    realSpectralRadius (delayClosedLoopCompanion P A G τ τBar) =
      realSpectralRadius ((1 - G) * (P ⊗ₖ (A ^ (τBar + 1)))) ^
        ((1 : ℝ) / ((τBar : ℝ) + 1)) := by
  rw [realSpectralRadius_def, realSpectralRadius_def]
  have _ : Nonempty (Fin N × Fin n) := ⟨(⟨0, hN⟩, ⟨0, hn⟩)⟩
  have _ : Nonempty (Fin (τBar + 1) × (Fin N × Fin n)) := ⟨(0, ⟨0, hN⟩, ⟨0, hn⟩)⟩
  let _ : NormedRing (Matrix (Fin N × Fin n) (Fin N × Fin n) ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix (Fin N × Fin n) (Fin N × Fin n) ℂ) :=
    Matrix.linftyOpNormedAlgebra
  let _ : NormedRing
      (Matrix (Fin (τBar + 1) × (Fin N × Fin n)) (Fin (τBar + 1) × (Fin N × Fin n)) ℂ) :=
    Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ
      (Matrix (Fin (τBar + 1) × (Fin N × Fin n)) (Fin (τBar + 1) × (Fin N × Fin n)) ℂ) :=
    Matrix.linftyOpNormedAlgebra
  let Mℂ : Matrix (Fin N × Fin n) (Fin N × Fin n) ℂ :=
    ((1 - G) * (P ⊗ₖ (A ^ (τBar + 1)))).map Complex.ofRealHom
  let Mbarℂ : Matrix (Fin (τBar + 1) × (Fin N × Fin n)) (Fin (τBar + 1) × (Fin N × Fin n)) ℂ :=
    (delayClosedLoopCompanion P A G τ τBar).map Complex.ofRealHom
  let exp : ℝ := (1 : ℝ) / ((τBar : ℝ) + 1)
  have hexp_pos : 0 < exp := by
    dsimp [exp]
    positivity
  have hτ1_ne : ((τBar : ℝ) + 1) ≠ 0 := by positivity
  obtain ⟨μ, hμ_mem, hμ_eq⟩ := spectrum.exists_nnNorm_eq_spectralRadius_of_nonempty
    (exists_mem_spectrum_complex Mbarℂ)
  obtain ⟨lam, hlam_mem, hlam_eq⟩ := spectrum.exists_nnNorm_eq_spectralRadius_of_nonempty
    (exists_mem_spectrum_complex Mℂ)
  have hρM_eq : (spectralRadius ℂ Mℂ).toReal = ‖lam‖ := by
    rw [← hlam_eq, ENNReal.coe_toReal, coe_nnNorm]
  have hρBar_eq : (spectralRadius ℂ Mbarℂ).toReal = ‖μ‖ := by
    rw [← hμ_eq, ENNReal.coe_toReal, coe_nnNorm]
  have hcancel : ∀ x : ℝ, 0 ≤ x → (x ^ (τBar + 1)) ^ exp = x := fun x hx ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    have hmul : ((τBar + 1 : ℕ) : ℝ) * exp = 1 := by
      dsimp [exp]
      push_cast
      field_simp [hτ1_ne]
    rw [hmul, Real.rpow_one]
  refine le_antisymm ?_ ?_
  · have hpow := (mem_spectrum_delayClosedLoopCompanion_of_uniform_iff P A G hτ μ).mp hμ_mem
    have hle_lam : ‖μ ^ (τBar + 1)‖ ≤ ‖lam‖ := by
      have h1 : (‖μ ^ (τBar + 1)‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ Mℂ :=
        le_spectralRadius_of_mem_complex hpow
      rwa [← hlam_eq, ENNReal.coe_le_coe] at h1
    rw [norm_pow] at hle_lam
    rw [hρBar_eq, hρM_eq, ← hcancel ‖μ‖ (norm_nonneg μ)]
    exact Real.rpow_le_rpow (pow_nonneg (norm_nonneg μ) _) hle_lam hexp_pos.le
  · obtain ⟨ξ, hξ_pow⟩ := IsAlgClosed.exists_pow_nat_eq lam (Nat.succ_pos τBar)
    have hξ_mem : ξ ∈ spectrum ℂ Mbarℂ :=
      (mem_spectrum_delayClosedLoopCompanion_of_uniform_iff P A G hτ ξ).mpr (hξ_pow ▸ hlam_mem)
    have hle_μ : ‖ξ‖ ≤ ‖μ‖ := by
      have h1 : (‖ξ‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ Mbarℂ :=
        le_spectralRadius_of_mem_complex hξ_mem
      rwa [← hμ_eq, ENNReal.coe_le_coe] at h1
    have hlam_le : ‖lam‖ ≤ ‖μ‖ ^ (τBar + 1) := by
      rw [← hξ_pow, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg ξ) hle_μ (τBar + 1)
    rw [hρM_eq, hρBar_eq, ← hcancel ‖μ‖ (norm_nonneg μ)]
    exact Real.rpow_le_rpow (norm_nonneg lam) hlam_le hexp_pos.le

/-! #### 1(b). Heterogeneous-delay block-norm small-gain theorem -/

private lemma norm_func_sum_le {ι α : Type*} (ψ : (α → ℝ) → ℝ)
    (hψ_zero : ψ 0 = 0) (hψ_add : ∀ x y, ψ (x + y) ≤ ψ x + ψ y)
    (s : Finset ι) (f : ι → α → ℝ) :
    ψ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hψ_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hψ_add _ _).trans (add_le_add_right ih _)

private lemma exists_pos_mul_norm_le_of_seminorm {α : Type*} [Fintype α]
    [Nonempty α] (ψ : (α → ℝ) → ℝ)
    (hψ_nonneg : ∀ x, 0 ≤ ψ x) (hψ_eq_zero : ∀ x, ψ x = 0 → x = 0)
    (hψ_smul : ∀ (a : ℝ) (x : α → ℝ), ψ (a • x) = |a| * ψ x)
    (hψ_add : ∀ x y, ψ (x + y) ≤ ψ x + ψ y) :
    ∃ c > 0, ∀ x : α → ℝ, c * ‖x‖ ≤ ψ x := by
  classical
  have hψ_zero : ψ 0 = 0 := by simpa using hψ_smul 0 0
  have hψ_neg : ∀ x, ψ (-x) = ψ x := fun x ↦ by
    rw [← neg_one_smul ℝ x, hψ_smul, abs_neg, abs_one, one_mul]
  let L : ℝ := ∑ a : α, ψ (Pi.single a 1)
  have hL_nonneg : 0 ≤ L := Finset.sum_nonneg fun a _ ↦ hψ_nonneg _
  have hx_decomp (x : α → ℝ) : x = ∑ a : α, x a • Pi.single a (1 : ℝ) := by
    ext b
    simp [Pi.single_apply]
  have hψ_le (x : α → ℝ) : ψ x ≤ L * ‖x‖ := by
    calc ψ x = ψ (∑ a : α, x a • Pi.single a (1 : ℝ)) := by rw [← hx_decomp x]
      _ ≤ ∑ a : α, ψ (x a • Pi.single a (1 : ℝ)) := norm_func_sum_le ψ hψ_zero hψ_add Finset.univ _
      _ = ∑ a : α, |x a| * ψ (Pi.single a (1 : ℝ)) :=
          Finset.sum_congr rfl fun a _ ↦ hψ_smul (x a) _
      _ ≤ ∑ a : α, ‖x‖ * ψ (Pi.single a (1 : ℝ)) :=
          Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right
            (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x a) (hψ_nonneg _)
      _ = L * ‖x‖ := by rw [← Finset.mul_sum, mul_comm]
  have hψ_sub (x y : α → ℝ) : |ψ x - ψ y| ≤ L * ‖x - y‖ := by
    have h1 : ψ x - ψ y ≤ ψ (x - y) := by
      have := hψ_add (x - y) y
      rw [sub_add_cancel] at this
      linarith
    have h2 : ψ y - ψ x ≤ ψ (x - y) := by
      have := hψ_add (y - x) x
      rw [sub_add_cancel, ← neg_sub x y, hψ_neg] at this
      linarith
    exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans (hψ_le (x - y))
  have hψ_cont : Continuous ψ := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε / (L + 1), by positivity, fun y hy ↦ ?_⟩
    rw [Real.dist_eq]
    have hdist : ‖y - x‖ < ε / (L + 1) := by simpa [dist_eq_norm] using hy
    calc |ψ y - ψ x| ≤ L * ‖y - x‖ := hψ_sub y x
      _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hdist.le hL_nonneg
      _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith
  let S : Set (α → ℝ) := Metric.sphere 0 1
  obtain ⟨a₀⟩ := ‹Nonempty α›
  have hS_ne : S.Nonempty := ⟨Pi.single a₀ 1, by simp [S, Pi.norm_single]⟩
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := (isCompact_sphere (0 : α → ℝ) 1).exists_isMinOn
    hS_ne hψ_cont.continuousOn
  have hx₀_norm : ‖x₀‖ = 1 := by simpa [S] using hx₀_mem
  have hx₀_ne : x₀ ≠ 0 := fun h ↦ by simp [h] at hx₀_norm
  have hc_pos : 0 < ψ x₀ := lt_of_le_of_ne (hψ_nonneg x₀) (fun h ↦ hx₀_ne (hψ_eq_zero x₀ h.symm))
  refine ⟨ψ x₀, hc_pos, fun x ↦ ?_⟩
  by_cases hx : x = 0
  · subst hx
    simp [hψ_zero]
  · have hxn_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hu_mem : (‖x‖⁻¹ • x) ∈ S := by
      simp [S, norm_smul, inv_mul_cancel₀ hxn_pos.ne']
    have hle : ψ x₀ ≤ ψ (‖x‖⁻¹ • x) := hx₀_min hu_mem
    rw [hψ_smul, abs_of_pos (inv_pos.mpr hxn_pos)] at hle
    calc ψ x₀ * ‖x‖ ≤ (‖x‖⁻¹ * ψ x) * ‖x‖ := mul_le_mul_of_nonneg_right hle hxn_pos.le
      _ = ψ x := by field_simp [hxn_pos.ne']

private lemma isSchurStable_of_weighted_block_contraction {τBar : ℕ} {β α : Type*}
    [Fintype β] [DecidableEq β] [Fintype α] [DecidableEq α] [Nonempty β] [Nonempty α]
    (M : Matrix (Fin (τBar + 1) × (β × α)) (Fin (τBar + 1) × (β × α)) ℝ)
    (ψ : (α → ℝ) → ℝ)
    (hψ_nonneg : ∀ x, 0 ≤ ψ x) (hψ_eq_zero : ∀ x, ψ x = 0 → x = 0)
    (hψ_smul : ∀ (a : ℝ) (x : α → ℝ), ψ (a • x) = |a| * ψ x)
    (hψ_add : ∀ x y, ψ (x + y) ≤ ψ x + ψ y)
    (w : Fin (τBar + 1) × β → ℝ) (hw_pos : ∀ p, 0 < w p)
    (δ : ℝ) (hδ_nonneg : 0 ≤ δ) (hδ_lt_one : δ < 1)
    (hcontract : ∀ y : Fin (τBar + 1) × (β × α) → ℝ,
      ∀ p : Fin (τBar + 1) × β,
        w p * ψ (fun a ↦ (M *ᵥ y) (p.1, (p.2, a))) ≤
          δ * Finset.univ.sup' Finset.univ_nonempty
            (fun q : Fin (τBar + 1) × β ↦ w q * ψ (fun a ↦ y (q.1, (q.2, a))))) :
    M.IsSchurStable := by
  let Φ : (Fin (τBar + 1) × (β × α) → ℝ) → ℝ := fun y ↦
    Finset.univ.sup' Finset.univ_nonempty
      (fun q : Fin (τBar + 1) × β ↦ w q * ψ (fun a ↦ y (q.1, (q.2, a))))
  have hΦ_pow : ∀ (k : ℕ) (y : Fin (τBar + 1) × (β × α) → ℝ),
      Φ ((M ^ k) *ᵥ y) ≤ δ ^ k * Φ y := by
    intro k y
    induction k with
    | zero => simp [Φ]
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, pow_succ']
      calc Φ (M *ᵥ ((M ^ k) *ᵥ y))
          ≤ δ * Φ ((M ^ k) *ᵥ y) := Finset.sup'_le _ _ fun p _ ↦ hcontract _ p
        _ ≤ δ * (δ ^ k * Φ y) := mul_le_mul_of_nonneg_left ih hδ_nonneg
        _ = (δ * δ ^ k) * Φ y := (mul_assoc _ _ _).symm
  obtain ⟨c, hc_pos, hc_norm⟩ :=
    exists_pos_mul_norm_le_of_seminorm ψ hψ_nonneg hψ_eq_zero hψ_smul hψ_add
  rw [Matrix.isSchurStable_iff]
  refine tendsto_pi_nhds.mpr fun p ↦ tendsto_pi_nhds.mpr fun r ↦ ?_
  let q : Fin (τBar + 1) × β := (p.1, p.2.1)
  let C : ℝ := (c * w q)⁻¹ * Φ (Pi.single r 1)
  have hg0 : Tendsto (fun k : ℕ ↦ C * δ ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hδ_nonneg hδ_lt_one).const_mul C
  refine squeeze_zero_norm (fun k ↦ ?_) hg0
  let yk : Fin (τBar + 1) × (β × α) → ℝ := (M ^ k) *ᵥ Pi.single r 1
  have hentry : (M ^ k) p r = yk (p.1, (p.2.1, p.2.2)) := by
    simp [yk]
  let yk_q : α → ℝ := fun a ↦ yk (q.1, (q.2, a))
  have hnorm_entry : ‖(M ^ k) p r‖ ≤ ‖yk_q‖ := by
    rw [hentry, Real.norm_eq_abs]
    exact (by simpa [Real.norm_eq_abs] using norm_le_pi_norm yk_q p.2.2)
  have hcw_pos : 0 < c * w q := mul_pos hc_pos (hw_pos q)
  have hcw_inv_nn : 0 ≤ (c * w q)⁻¹ := inv_nonneg.mpr hcw_pos.le
  calc ‖(M ^ k) p r‖
      ≤ ‖yk_q‖ := hnorm_entry
    _ ≤ c⁻¹ * ψ yk_q := by
        rw [le_inv_mul_iff₀ hc_pos]
        exact hc_norm yk_q
    _ = (c * w q)⁻¹ * (w q * ψ yk_q) := by field_simp [hc_pos.ne', (hw_pos q).ne']
    _ ≤ (c * w q)⁻¹ * Φ yk := mul_le_mul_of_nonneg_left
        (Finset.le_sup' (f := fun q' : Fin (τBar + 1) × β ↦
          w q' * ψ (fun a ↦ yk (q'.1, (q'.2, a)))) (Finset.mem_univ q)) hcw_inv_nn
    _ ≤ (c * w q)⁻¹ * (δ ^ k * Φ (Pi.single r 1)) :=
        mul_le_mul_of_nonneg_left (hΦ_pow k (Pi.single r 1)) hcw_inv_nn
    _ = C * δ ^ k := by
        dsimp [C]
        ring

private lemma submatrix_pow_equiv {ι κ R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Semiring R] (e : κ ≃ ι) (A : Matrix ι ι R) (k : ℕ) :
    (A.submatrix e e) ^ k = (A ^ k).submatrix e e := by
  induction k with
  | zero =>
    ext p q
    simp [Matrix.one_apply, e.injective.eq_iff]
  | succ k ih =>
    rw [pow_succ, pow_succ, ih]
    ext p q
    simp only [Matrix.submatrix_apply, Matrix.mul_apply]
    exact Equiv.sum_comp e (fun l ↦ (A ^ k) (e p) l * A l (e q))

/-- **General heterogeneous-delay block-norm small-gain theorem**: for any norm functional `φ`
on `α → ℝ`, if `∀ r, φ (blocks r *ᵥ x) ≤ c r * φ x` with `0 ≤ c r` and `∑ r, c r < 1`, then
`blockCompanion blocks` is Schur stable. -/
theorem isSchurStable_blockCompanion_of_sum_bound {τBar : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] (blocks : Fin (τBar + 1) → Matrix α α ℝ)
    (φ : (α → ℝ) → ℝ)
    (hφ_nonneg : ∀ x, 0 ≤ φ x)
    (hφ_eq_zero : ∀ x, φ x = 0 → x = 0)
    (hφ_smul : ∀ (a : ℝ) (x : α → ℝ), φ (a • x) = |a| * φ x)
    (hφ_add : ∀ x y, φ (x + y) ≤ φ x + φ y)
    (c : Fin (τBar + 1) → ℝ) (hc_nonneg : ∀ r, 0 ≤ c r)
    (hbound : ∀ r x, φ (blocks r *ᵥ x) ≤ c r * φ x)
    (hsum : ∑ r, c r < 1) :
    (blockCompanion blocks).IsSchurStable := by
  rcases isEmpty_or_nonempty α with _ | _
  · exact Matrix.isSchurStable_of_isEmpty (blockCompanion blocks)
  · have hφ_zero : φ 0 = 0 := by simpa using hφ_smul 0 0
    set S : ℝ := ∑ r : Fin (τBar + 1), c r
    have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun r _ ↦ hc_nonneg r
    let γ : ℝ := (S + 1) / 2
    have hγ_pos : 0 < γ := by
      dsimp [γ]
      linarith
    have hS_lt_γ : S < γ := by
      dsimp [γ]
      linarith
    have hγ_lt_one : γ < 1 := by
      dsimp [γ]
      linarith
    let exp : ℝ := (1 : ℝ) / ((τBar : ℝ) + 1)
    have hexp_pos : 0 < exp := by
      dsimp [exp]
      positivity
    let δ : ℝ := γ ^ exp
    have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hγ_pos exp
    have hδ_lt_one : δ < 1 := Real.rpow_lt_one hγ_pos.le hγ_lt_one hexp_pos
    have hγ_eq : δ ^ (τBar : ℝ) * δ = γ := by
      have h1 : γ = δ ^ ((τBar : ℝ) + 1) := by
        dsimp [δ]
        rw [← Real.rpow_mul hγ_pos.le]
        have hmul : exp * ((τBar : ℝ) + 1) = 1 := by
          dsimp [exp]
          field_simp [(by positivity : (τBar : ℝ) + 1 ≠ 0)]
        rw [hmul, Real.rpow_one]
      rw [h1, Real.rpow_add hδ_pos, Real.rpow_one]
    let e : Fin (τBar + 1) × (Unit × α) ≃ Fin (τBar + 1) × α :=
      (Equiv.refl (Fin (τBar + 1))).prodCongr (Equiv.punitProd α)
    let M : Matrix (Fin (τBar + 1) × (Unit × α)) (Fin (τBar + 1) × (Unit × α)) ℝ :=
      (blockCompanion blocks).submatrix e e
    have hM_stab : M.IsSchurStable := by
      refine isSchurStable_of_weighted_block_contraction M φ
        hφ_nonneg hφ_eq_zero hφ_smul hφ_add
        (fun p : Fin (τBar + 1) × Unit ↦ δ ^ (p.1.val : ℝ))
        (fun p ↦ Real.rpow_pos_of_pos hδ_pos _)
        δ hδ_pos.le hδ_lt_one fun y p ↦ ?_
      rcases p with ⟨b, u⟩
      cases u
      let y_blk : Fin (τBar + 1) → α → ℝ := fun r a ↦ y (r, ((), a))
      let Φ_y : ℝ := Finset.univ.sup' Finset.univ_nonempty
        (fun q : Fin (τBar + 1) × Unit ↦ δ ^ (q.1.val : ℝ) * φ (fun a ↦ y (q.1, (q.2, a))))
      have hΦ_nonneg : 0 ≤ Φ_y :=
        le_trans (mul_nonneg (Real.rpow_pos_of_pos hδ_pos _).le (hφ_nonneg _))
          (Finset.le_sup' (f := fun q : Fin (τBar + 1) × Unit ↦
            δ ^ (q.1.val : ℝ) * φ (fun a ↦ y (q.1, (q.2, a)))) (Finset.mem_univ (0, ())))
      have hy_le : ∀ r : Fin (τBar + 1), δ ^ (r.val : ℝ) * φ (y_blk r) ≤ Φ_y := fun r ↦
        Finset.le_sup' (f := fun q : Fin (τBar + 1) × Unit ↦
          δ ^ (q.1.val : ℝ) * φ (fun a ↦ y (q.1, (q.2, a)))) (Finset.mem_univ (r, ()))
      by_cases hb : b = 0
      · subst hb
        have hrow0 : (fun a ↦ (M *ᵥ y) (0, ((), a))) =
            ∑ r : Fin (τBar + 1), blocks r *ᵥ y_blk r := by
          ext a
          simp only [M, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Fintype.sum_prod_type,
            Finset.sum_apply, y_blk]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.univ_unique, Finset.sum_singleton]
          change (∑ a' : α, blockCompanion blocks (0, a) (r, a') * y (r, ((), a'))) =
            ∑ a' : α, blocks r a a' * y (r, ((), a'))
          exact Finset.sum_congr rfl fun a' _ ↦ by rw [blockCompanion_apply_zero]
        have hδτ_pos : 0 < δ ^ (τBar : ℝ) := Real.rpow_pos_of_pos hδ_pos _
        have hφ_row0 : φ (fun a ↦ (M *ᵥ y) (0, ((), a))) ≤ ∑ r, c r * φ (y_blk r) := by
          rw [hrow0]
          exact (norm_func_sum_le φ hφ_zero hφ_add Finset.univ _).trans
            (Finset.sum_le_sum fun r _ ↦ hbound r (y_blk r))
        have hscaled : δ ^ (τBar : ℝ) * φ (fun a ↦ (M *ᵥ y) (0, ((), a))) ≤
            (δ ^ (τBar : ℝ) * δ) * Φ_y := by
          calc δ ^ (τBar : ℝ) * φ (fun a ↦ (M *ᵥ y) (0, ((), a)))
              ≤ δ ^ (τBar : ℝ) * ∑ r, c r * φ (y_blk r) :=
                mul_le_mul_of_nonneg_left hφ_row0 hδτ_pos.le
            _ = ∑ r, c r * (δ ^ (τBar : ℝ) * φ (y_blk r)) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun r _ ↦ by ring
            _ ≤ ∑ r, c r * (δ ^ (r.val : ℝ) * φ (y_blk r)) := by
                refine Finset.sum_le_sum fun r _ ↦
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (hφ_nonneg _))
                    (hc_nonneg r)
                exact Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_lt_one.le
                  (Nat.cast_le.mpr (Nat.lt_succ_iff.mp r.isLt))
            _ ≤ ∑ r, c r * Φ_y :=
                Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hy_le r) (hc_nonneg r)
            _ = S * Φ_y := (Finset.sum_mul _ _ _).symm
            _ ≤ γ * Φ_y := mul_le_mul_of_nonneg_right hS_lt_γ.le hΦ_nonneg
            _ = (δ ^ (τBar : ℝ) * δ) * Φ_y := by rw [hγ_eq]
        have hcancel : φ (fun a ↦ (M *ᵥ y) (0, ((), a))) ≤ δ * Φ_y := by nlinarith
        change δ ^ ((0 : Fin (τBar + 1)).val : ℝ) * φ (fun a ↦ (M *ᵥ y) (0, ((), a))) ≤ δ * Φ_y
        simpa using hcancel
      · have hb_pos : 0 < b.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hb)
        let b₀ : Fin (τBar + 1) := ⟨b.val - 1, by omega⟩
        have hb_succ : b.val = b₀.val + 1 := by
          dsimp [b₀]
          omega
        have hrow_b : (fun a ↦ (M *ᵥ y) (b, ((), a))) = y_blk b₀ := by
          ext a
          simp only [M, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Fintype.sum_prod_type,
            y_blk]
          rw [Finset.sum_eq_single b₀]
          · rw [Finset.univ_unique, Finset.sum_singleton]
            change (∑ a' : α, blockCompanion blocks (b, a) (b₀, a') * y (b₀, ((), a'))) =
              y (b₀, ((), a))
            rw [Finset.sum_eq_single a]
            · simp [blockCompanion_apply_succ_of_eq _ hb_succ]
            · intro a' _ ha'
              simp [blockCompanion_apply_succ_of_eq _ hb_succ, Ne.symm ha']
            · intro hmem
              exact absurd (Finset.mem_univ _) hmem
          · intro r _ hr
            have hne_succ : b.val ≠ r.val + 1 := fun heq ↦ hr (by
              ext
              dsimp [b₀]
              omega)
            rw [Finset.univ_unique, Finset.sum_singleton]
            change (∑ a' : α, blockCompanion blocks (b, a) (r, a') * y (r, ((), a'))) = 0
            refine Finset.sum_eq_zero fun a' _ ↦ ?_
            simp [blockCompanion_apply_of_ne _ (Fin.val_ne_of_ne hb) hne_succ]
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
        rw [hrow_b]
        have hb_cast : (b.val : ℝ) = (b₀.val : ℝ) + 1 := by exact_mod_cast hb_succ
        calc δ ^ (b.val : ℝ) * φ (y_blk b₀)
            = δ * (δ ^ (b₀.val : ℝ) * φ (y_blk b₀)) := by
              rw [hb_cast, Real.rpow_add hδ_pos, Real.rpow_one]
              ring
          _ ≤ δ * Φ_y := mul_le_mul_of_nonneg_left (hy_le b₀) hδ_pos.le
    rw [Matrix.isSchurStable_iff] at hM_stab ⊢
    refine tendsto_pi_nhds.mpr fun p ↦ tendsto_pi_nhds.mpr fun q ↦ ?_
    have hlim := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hM_stab (e.symm p)) (e.symm q)
    refine hlim.congr fun k ↦ ?_
    have hpow := congrFun (congrFun (submatrix_pow_equiv e (blockCompanion blocks) k)
      (e.symm p)) (e.symm q)
    simpa [M] using hpow

/-- **Heterogeneous-delay `ℓ_∞` operator-norm small-gain theorem**: if the sum of the induced `ℓ_∞`
row operator norms of `(1 - G) * (delaySplitMatrix P τ r ⊗ₖ A^{r+1})` over `0 ≤ r ≤ τBar` is
strictly less than `1`, then `delayClosedLoopCompanion P A G τ τBar` is Schur stable. -/
theorem isSchurStable_delayClosedLoopCompanion_of_sum_linfty_opNorm_lt_one {N n τBar : ℕ}
    (P : Matrix (Fin N) (Fin N) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (τ : Fin N → Fin N → ℕ)
    (hsum : ∑ r : Fin (τBar + 1),
      linftyRowNorm ((1 - G) * (delaySplitMatrix P τ r.val ⊗ₖ (A ^ (r.val + 1)))) < 1) :
    (delayClosedLoopCompanion P A G τ τBar).IsSchurStable := by
  refine isSchurStable_blockCompanion_of_sum_bound _ norm
    norm_nonneg (fun _ ↦ norm_eq_zero.mp)
    (fun a x ↦ by rw [norm_smul, Real.norm_eq_abs]) norm_add_le
    (fun r ↦ linftyRowNorm ((1 - G) * (delaySplitMatrix P τ r.val ⊗ₖ (A ^ (r.val + 1)))))
    (fun _ ↦ linftyRowNorm_nonneg _)
    (fun r x ↦ ?_) hsum
  rw [linftyRowNorm_eq_norm]
  exact Matrix.linfty_opNorm_mulVec _ x

private lemma symm_dotProduct_mulVec {α : Type*} [Fintype α] {X : Matrix α α ℝ}
    (hsymm : Xᵀ = X) (x y : α → ℝ) :
    y ⬝ᵥ (X *ᵥ x) = x ⬝ᵥ (X *ᵥ y) := by
  conv_lhs => rw [Matrix.dotProduct_mulVec, ← hsymm, Matrix.vecMul_transpose, dotProduct_comm]

private lemma quad_sub_mul_transpose_mul {α : Type*} [Fintype α]
    (M X : Matrix α α ℝ) (c : ℝ) (x : α → ℝ) :
    x ⬝ᵥ ((c • X - Mᵀ * X * M) *ᵥ x) =
      c * (x ⬝ᵥ (X *ᵥ x)) - (M *ᵥ x) ⬝ᵥ (X *ᵥ (M *ᵥ x)) := by
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Matrix.mul_assoc, ← Matrix.mulVec_mulVec x Mᵀ (X * M), ← Matrix.mulVec_mulVec x X M,
    Matrix.dotProduct_mulVec x Mᵀ (X *ᵥ (M *ᵥ x)), Matrix.vecMul_transpose M x]

private lemma posSemidef_quad_cauchy_schwarz {α : Type*} [Fintype α] {X : Matrix α α ℝ}
    (hX : X.PosSemidef) (x y : α → ℝ) :
    x ⬝ᵥ (X *ᵥ y) ≤ √(x ⬝ᵥ (X *ᵥ x)) * √(y ⬝ᵥ (X *ᵥ y)) := by
  have hsymm : Xᵀ = X := Matrix.isHermitian_iff_isSymm.mp hX.isHermitian
  have hxy_symm : y ⬝ᵥ (X *ᵥ x) = x ⬝ᵥ (X *ᵥ y) := symm_dotProduct_mulVec hsymm x y
  have ha : 0 ≤ x ⬝ᵥ (X *ᵥ x) := by simpa using hX.dotProduct_mulVec_nonneg x
  have hc : 0 ≤ y ⬝ᵥ (X *ᵥ y) := by simpa using hX.dotProduct_mulVec_nonneg y
  let a := x ⬝ᵥ (X *ᵥ x)
  let b := x ⬝ᵥ (X *ᵥ y)
  let c := y ⬝ᵥ (X *ᵥ y)
  have hquad : ∀ t : ℝ, 0 ≤ a - 2 * b * t + c * t ^ 2 := fun t ↦ by
    have hnn : 0 ≤ (x - t • y) ⬝ᵥ (X *ᵥ (x - t • y)) := by
      simpa using hX.dotProduct_mulVec_nonneg (x - t • y)
    have hexp : (x - t • y) ⬝ᵥ (X *ᵥ (x - t • y)) = a - 2 * b * t + c * t ^ 2 := by
      simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, hxy_symm, a, b, c]
      ring
    linarith
  rcases eq_or_lt_of_le hc with hc0 | hc_pos
  · have hb0 : b = 0 := by
      by_contra hb_ne
      have h1 := hquad ((a + 1) / (2 * b))
      have hc0' : c = 0 := hc0.symm
      rw [hc0', zero_mul, add_zero] at h1
      have hcancel : 2 * b * ((a + 1) / (2 * b)) = a + 1 := by field_simp [hb_ne]
      linarith
    dsimp [b] at hb0
    rw [hb0]
    positivity
  · have h1 := hquad (b / c)
    have hcancel : a - 2 * b * (b / c) + c * (b / c) ^ 2 = a - b ^ 2 / c := by
      field_simp [hc_pos.ne']
      ring
    rw [hcancel] at h1
    have hbsq : b ^ 2 ≤ a * c := by
      have : b ^ 2 / c ≤ a := by linarith
      exact (div_le_iff₀ hc_pos).mp this
    calc b ≤ |b| := le_abs_self b
      _ = √(b ^ 2) := (Real.sqrt_sq_eq_abs b).symm
      _ ≤ √(a * c) := Real.sqrt_le_sqrt hbsq
      _ = √a * √c := Real.sqrt_mul ha c

/-- **Heterogeneous-delay LMI Lyapunov small-gain theorem**: given a positive definite Lyapunov
matrix `X` and nonnegative contraction factors `c r` satisfying `c r ^ 2 • X - M_rᵀ * X * M_r ⪰ 0`
for each delay-split closed-loop block `M_r` with `∑ r, c r < 1`, the delayed closed-loop matrix
`delayClosedLoopCompanion P A G τ τBar` is Schur stable. -/
theorem isSchurStable_delayClosedLoopCompanion_of_lyapunov_sum_lt_one {N n τBar : ℕ}
    (P : Matrix (Fin N) (Fin N) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (τ : Fin N → Fin N → ℕ)
    (X : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (hX : X.PosDef)
    (c : Fin (τBar + 1) → ℝ) (hc_nonneg : ∀ r, 0 ≤ c r)
    (hLMI : ∀ r : Fin (τBar + 1),
      let M := (1 - G) * (delaySplitMatrix P τ r.val ⊗ₖ (A ^ (r.val + 1)))
      (c r ^ 2 • X - Mᵀ * X * M).PosSemidef)
    (hsum : ∑ r, c r < 1) :
    (delayClosedLoopCompanion P A G τ τBar).IsSchurStable := by
  let φ : (Fin N × Fin n → ℝ) → ℝ := fun x ↦ √(x ⬝ᵥ (X *ᵥ x))
  have hsymm : Xᵀ = X := Matrix.isHermitian_iff_isSymm.mp hX.isHermitian
  have hφ_nonneg : ∀ x, 0 ≤ φ x := fun _ ↦ Real.sqrt_nonneg _
  have hφ_eq_zero : ∀ x, φ x = 0 → x = 0 := fun x hx ↦ by
    have hnn : 0 ≤ x ⬝ᵥ (X *ᵥ x) := by simpa using hX.posSemidef.dotProduct_mulVec_nonneg x
    have h0 : x ⬝ᵥ (X *ᵥ x) = 0 := (Real.sqrt_eq_zero hnn).mp hx
    by_contra hne
    have hpos : 0 < x ⬝ᵥ (X *ᵥ x) := by simpa using hX.dotProduct_mulVec_pos hne
    linarith
  have hφ_smul : ∀ (a : ℝ) (x : Fin N × Fin n → ℝ), φ (a • x) = |a| * φ x := fun a x ↦ by
    dsimp [φ]
    have hquad : (a • x) ⬝ᵥ (X *ᵥ (a • x)) = a ^ 2 * (x ⬝ᵥ (X *ᵥ x)) := by
      simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring
    rw [hquad, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]
  have hφ_add : ∀ x y, φ (x + y) ≤ φ x + φ y := fun x y ↦ by
    dsimp [φ]
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hxy_symm : y ⬝ᵥ (X *ᵥ x) = x ⬝ᵥ (X *ᵥ y) := symm_dotProduct_mulVec hsymm x y
    have hcs := posSemidef_quad_cauchy_schwarz hX.posSemidef x y
    have hexp : (x + y) ⬝ᵥ (X *ᵥ (x + y)) =
        x ⬝ᵥ (X *ᵥ x) + 2 * (x ⬝ᵥ (X *ᵥ y)) + y ⬝ᵥ (X *ᵥ y) := by
      simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add, hxy_symm]
      ring
    have hsq : (√(x ⬝ᵥ (X *ᵥ x)) + √(y ⬝ᵥ (X *ᵥ y))) ^ 2 =
        x ⬝ᵥ (X *ᵥ x) + 2 * (√(x ⬝ᵥ (X *ᵥ x)) * √(y ⬝ᵥ (X *ᵥ y))) + y ⬝ᵥ (X *ᵥ y) := by
      have ha : 0 ≤ x ⬝ᵥ (X *ᵥ x) := by simpa using hX.posSemidef.dotProduct_mulVec_nonneg x
      have hc : 0 ≤ y ⬝ᵥ (X *ᵥ y) := by simpa using hX.posSemidef.dotProduct_mulVec_nonneg y
      ring_nf
      rw [Real.sq_sqrt ha, Real.sq_sqrt hc]
    linarith
  refine isSchurStable_blockCompanion_of_sum_bound _ φ
    hφ_nonneg hφ_eq_zero hφ_smul hφ_add c hc_nonneg (fun r x ↦ ?_) hsum
  dsimp [φ]
  have hpsd := hLMI r
  have hnn : 0 ≤ x ⬝ᵥ ((c r ^ 2 • X -
      ((1 - G) * (delaySplitMatrix P τ r.val ⊗ₖ (A ^ (r.val + 1))))ᵀ * X *
        ((1 - G) * (delaySplitMatrix P τ r.val ⊗ₖ (A ^ (r.val + 1))))) *ᵥ x) := by
    simpa using hpsd.dotProduct_mulVec_nonneg x
  rw [quad_sub_mul_transpose_mul] at hnn
  have hle : (((1 - G) * (delaySplitMatrix P τ r.val ⊗ₖ (A ^ (r.val + 1)))) *ᵥ x) ⬝ᵥ
      (X *ᵥ (((1 - G) * (delaySplitMatrix P τ r.val ⊗ₖ (A ^ (r.val + 1)))) *ᵥ x)) ≤
      c r ^ 2 * (x ⬝ᵥ (X *ᵥ x)) := by linarith
  calc √((((1 - G) * (delaySplitMatrix P τ r.val ⊗ₖ (A ^ (r.val + 1)))) *ᵥ x) ⬝ᵥ
        (X *ᵥ (((1 - G) * (delaySplitMatrix P τ r.val ⊗ₖ (A ^ (r.val + 1)))) *ᵥ x)))
      ≤ √(c r ^ 2 * (x ⬝ᵥ (X *ᵥ x))) := Real.sqrt_le_sqrt hle
    _ = √(c r ^ 2) * √(x ⬝ᵥ (X *ᵥ x)) := Real.sqrt_mul (sq_nonneg _) _
    _ = c r * √(x ⬝ᵥ (X *ᵥ x)) := by rw [Real.sqrt_sq (hc_nonneg r)]

/-- **Delay-free LMI stability criterion**: if there exists a positive definite matrix `X`
satisfying the discrete-time Lyapunov inequality `X - A_hatᵀ * X * A_hat ≻ 0` (i.e.
`(Matrix.steinLinearMap (delayFreeClosedLoop P A G) X).PosDef`), then `delayFreeClosedLoop P A G`
is Schur stable. -/
theorem isSchurStable_delayFreeClosedLoop_of_posDef_stein {N n : ℕ}
    (P : Matrix (Fin N) (Fin N) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (X : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (hX : X.PosDef)
    (hstein : (Matrix.steinLinearMap (delayFreeClosedLoop P A G) X).PosDef) :
    (delayFreeClosedLoop P A G).IsSchurStable :=
  Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mpr ⟨X, _, hX, hstein, rfl⟩

/-! #### 1(c). Heterogeneous-delay sensor-level Perron-majorant theorem -/

/-- Sensor-level `N × N` nonnegative majorant matrix
`H_{ij} = ∑_{r=0}^{\overline{τ}} β_{r,i} P_r(i, j)` combining per-sensor delay-layer operator
bounds `β r i` with the delay-partitioned consensus weights `delaySplitMatrix P τ r`. -/
def sensorMajorantMatrix {N τBar : ℕ} (P : Matrix (Fin N) (Fin N) ℝ)
    (τ : Fin N → Fin N → ℕ) (β : Fin (τBar + 1) → Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ ∑ r : Fin (τBar + 1), β r i * delaySplitMatrix P τ r.val i j

theorem sensorMajorantMatrix_def {N τBar : ℕ} (P : Matrix (Fin N) (Fin N) ℝ)
    (τ : Fin N → Fin N → ℕ) (β : Fin (τBar + 1) → Fin N → ℝ) :
    sensorMajorantMatrix P τ β =
      Matrix.of fun i j ↦ ∑ r : Fin (τBar + 1), β r i * delaySplitMatrix P τ r.val i j :=
  rfl

@[simp, grind =]
theorem sensorMajorantMatrix_apply {N τBar : ℕ} (P : Matrix (Fin N) (Fin N) ℝ)
    (τ : Fin N → Fin N → ℕ) (β : Fin (τBar + 1) → Fin N → ℝ) (i j : Fin N) :
    sensorMajorantMatrix P τ β i j =
      ∑ r : Fin (τBar + 1), β r i * delaySplitMatrix P τ r.val i j :=
  rfl

/-- `sensorMajorantMatrix P τ β` is entrywise nonnegative whenever `P` and `β` are. -/
theorem sensorMajorantMatrix_isEntrywiseNonneg {N τBar : ℕ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : P.IsEntrywiseNonneg) (τ : Fin N → Fin N → ℕ)
    {β : Fin (τBar + 1) → Fin N → ℝ} (hβ : ∀ r i, 0 ≤ β r i) :
    (sensorMajorantMatrix P τ β).IsEntrywiseNonneg := by
  intro i j
  rw [sensorMajorantMatrix_apply]
  exact Finset.sum_nonneg fun r _ ↦
    mul_nonneg (hβ r i) (delaySplitMatrix_isEntrywiseNonneg hP τ r.val i j)

private lemma sensor_block_kronecker_mulVec {N n : ℕ}
    (Q : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (G_i : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (hG : ∀ i₁ j₁ i₂ j₂, G (i₁, j₁) (i₂, j₂) = if i₁ = i₂ then G_i i₁ j₁ j₂ else 0)
    (w : Fin N × Fin n → ℝ) (i : Fin N) :
    (fun j ↦ (((1 - G) * (Q ⊗ₖ B)) *ᵥ w) (i, j)) =
      ∑ k : Fin N, Q i k • (((1 - G_i i) * B) *ᵥ fun l ↦ w (k, l)) := by
  ext j
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hentry : ∀ l : Fin n,
      ((1 - G) * (Q ⊗ₖ B)) (i, j) (k, l) = Q i k * ((1 - G_i i) * B) j l := fun l ↦ by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · simp only [Matrix.sub_apply, Matrix.one_apply, hG, ↓reduceIte, Prod.mk.injEq, true_and,
        Matrix.kronecker_apply, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      ring
    · intro i' _ hi'
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      have hne : (i, j) ≠ (i', m) := fun h ↦ hi' (Prod.mk.inj h).1.symm
      simp [Matrix.sub_apply, hne, hG, Ne.symm hi']
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  calc ∑ l : Fin n, ((1 - G) * (Q ⊗ₖ B)) (i, j) (k, l) * w (k, l)
      = ∑ l : Fin n, Q i k * ((1 - G_i i) * B) j l * w (k, l) :=
        Finset.sum_congr rfl fun l _ ↦ by rw [hentry l]
    _ = Q i k * ∑ l : Fin n, ((1 - G_i i) * B) j l * w (k, l) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ by ring

/-- **Heterogeneous-delay sensor-level Perron-majorant theorem**: for `0 < N`, `0 < n`,
entrywise nonnegative `P`, sensor-block-diagonal gain `G`, any norm functional `ψ` on `Fin n → ℝ`,
and per-sensor delay-layer operator bounds `β r i ≥ 0`, if the `N × N` majorant matrix
`H = sensorMajorantMatrix P τ β` satisfies `realSpectralRadius H < 1`, then
`delayClosedLoopCompanion P A G τ τBar` is Schur stable for any heterogeneous delays `τ`. -/
theorem isSchurStable_delayClosedLoopCompanion_of_perronRoot_majorant_lt_one
    {N n τBar : ℕ} (hN : 0 < N) (hn : 0 < n)
    (P : Matrix (Fin N) (Fin N) ℝ) (hP : P.IsEntrywiseNonneg)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (G_i : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (hG : ∀ i₁ j₁ i₂ j₂, G (i₁, j₁) (i₂, j₂) = if i₁ = i₂ then G_i i₁ j₁ j₂ else 0)
    (τ : Fin N → Fin N → ℕ)
    (ψ : (Fin n → ℝ) → ℝ)
    (hψ_nonneg : ∀ z, 0 ≤ ψ z)
    (hψ_eq_zero : ∀ z, ψ z = 0 → z = 0)
    (hψ_smul : ∀ (a : ℝ) (z : Fin n → ℝ), ψ (a • z) = |a| * ψ z)
    (hψ_add : ∀ z₁ z₂, ψ (z₁ + z₂) ≤ ψ z₁ + ψ z₂)
    (β : Fin (τBar + 1) → Fin N → ℝ) (hβ_nonneg : ∀ r i, 0 ≤ β r i)
    (hβ : ∀ r i z, ψ (((1 - G_i i) * (A ^ (r.val + 1))) *ᵥ z) ≤ β r i * ψ z)
    (hρ : realSpectralRadius (sensorMajorantMatrix P τ β) < 1) :
    (delayClosedLoopCompanion P A G τ τBar).IsSchurStable := by
  have _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hψ_zero : ψ 0 = 0 := by simpa using hψ_smul 0 0
  let H := sensorMajorantMatrix P τ β
  have hH_nn : H.IsEntrywiseNonneg := sensorMajorantMatrix_isEntrywiseNonneg hP τ hβ_nonneg
  have hH_nonneg : 0 ≤ realSpectralRadius H := realSpectralRadius_nonneg H
  let γ : ℝ := (realSpectralRadius H + 1) / 2
  have hγ_pos : 0 < γ := by
    dsimp [γ]
    linarith
  have hρ_lt_γ : realSpectralRadius H < γ := by
    dsimp [γ]
    linarith
  have hγ_lt_one : γ < 1 := by
    dsimp [γ]
    linarith
  obtain ⟨v, hv_pos, hHv_lt⟩ := exists_pos_mulVec_lt_of_realSpectralRadius_lt hH_nn hρ_lt_γ
  let exp : ℝ := (1 : ℝ) / ((τBar : ℝ) + 1)
  have hexp_pos : 0 < exp := by
    dsimp [exp]
    positivity
  let δ : ℝ := γ ^ exp
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hγ_pos exp
  have hδ_lt_one : δ < 1 := Real.rpow_lt_one hγ_pos.le hγ_lt_one hexp_pos
  have hγ_eq : δ ^ (τBar : ℝ) * δ = γ := by
    have h1 : γ = δ ^ ((τBar : ℝ) + 1) := by
      dsimp [δ]
      rw [← Real.rpow_mul hγ_pos.le]
      have hmul : exp * ((τBar : ℝ) + 1) = 1 := by
        dsimp [exp]
        field_simp [(by positivity : (τBar : ℝ) + 1 ≠ 0)]
      rw [hmul, Real.rpow_one]
    rw [h1, Real.rpow_add hδ_pos, Real.rpow_one]
  let M := delayClosedLoopCompanion P A G τ τBar
  refine isSchurStable_of_weighted_block_contraction M ψ
    hψ_nonneg hψ_eq_zero hψ_smul hψ_add
    (fun p : Fin (τBar + 1) × Fin N ↦ δ ^ (p.1.val : ℝ) / v p.2)
    (fun p ↦ div_pos (Real.rpow_pos_of_pos hδ_pos _) (hv_pos p.2))
    δ hδ_pos.le hδ_lt_one fun y p ↦ ?_
  rcases p with ⟨b, i⟩
  let y_blk : Fin (τBar + 1) → Fin N → Fin n → ℝ := fun r k l ↦ y (r, (k, l))
  let Φ_y : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun q : Fin (τBar + 1) × Fin N ↦
      (δ ^ (q.1.val : ℝ) / v q.2) * ψ (fun l ↦ y (q.1, (q.2, l))))
  have hΦ_nonneg : 0 ≤ Φ_y :=
    le_trans (mul_nonneg (div_nonneg (Real.rpow_pos_of_pos hδ_pos _).le (hv_pos i).le)
      (hψ_nonneg _))
      (Finset.le_sup' (f := fun q : Fin (τBar + 1) × Fin N ↦
        (δ ^ (q.1.val : ℝ) / v q.2) * ψ (fun l ↦ y (q.1, (q.2, l)))) (Finset.mem_univ (0, i)))
  have hy_le : ∀ (r : Fin (τBar + 1)) (k : Fin N),
      δ ^ (r.val : ℝ) * ψ (y_blk r k) ≤ Φ_y * v k := fun r k ↦ by
    have hsup : (δ ^ (r.val : ℝ) / v k) * ψ (y_blk r k) ≤ Φ_y :=
      Finset.le_sup' (f := fun q : Fin (τBar + 1) × Fin N ↦
        (δ ^ (q.1.val : ℝ) / v q.2) * ψ (fun l ↦ y (q.1, (q.2, l)))) (Finset.mem_univ (r, k))
    have hmul := mul_le_mul_of_nonneg_right hsup (hv_pos k).le
    have hcancel : (δ ^ (r.val : ℝ) / v k) * ψ (y_blk r k) * v k =
        δ ^ (r.val : ℝ) * ψ (y_blk r k) := by field_simp [(hv_pos k).ne']
    linarith
  by_cases hb : b = 0
  · subst hb
    have hrow0 : (fun j ↦ (M *ᵥ y) (0, (i, j))) =
        ∑ r : Fin (τBar + 1), ∑ k : Fin N,
          delaySplitMatrix P τ r.val i k •
            (((1 - G_i i) * (A ^ (r.val + 1))) *ᵥ y_blk r k) := by
      ext j
      simp only [M, delayClosedLoopCompanion_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, blockCompanion_apply_zero, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hblk := congrFun (sensor_block_kronecker_mulVec (delaySplitMatrix P τ r.val)
        (A ^ (r.val + 1)) G G_i hG (fun kl ↦ y (r, kl)) i) j
      simpa only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, y_blk] using hblk
    have hψ_row0 : ψ (fun j ↦ (M *ᵥ y) (0, (i, j))) ≤
        ∑ r : Fin (τBar + 1), ∑ k : Fin N,
          delaySplitMatrix P τ r.val i k * (β r i * ψ (y_blk r k)) := by
      rw [hrow0]
      refine (norm_func_sum_le ψ hψ_zero hψ_add Finset.univ _).trans
        (Finset.sum_le_sum fun r _ ↦ ?_)
      refine (norm_func_sum_le ψ hψ_zero hψ_add Finset.univ _).trans
        (Finset.sum_le_sum fun k _ ↦ ?_)
      have hPr_nn : 0 ≤ delaySplitMatrix P τ r.val i k :=
        delaySplitMatrix_isEntrywiseNonneg hP τ r.val i k
      rw [hψ_smul, abs_of_nonneg hPr_nn]
      exact mul_le_mul_of_nonneg_left (hβ r i (y_blk r k)) hPr_nn
    have hδτ_pos : 0 < δ ^ (τBar : ℝ) := Real.rpow_pos_of_pos hδ_pos _
    have hscaled : δ ^ (τBar : ℝ) * ψ (fun j ↦ (M *ᵥ y) (0, (i, j))) ≤
        (δ ^ (τBar : ℝ) * δ) * (Φ_y * v i) := by
      calc δ ^ (τBar : ℝ) * ψ (fun j ↦ (M *ᵥ y) (0, (i, j)))
          ≤ δ ^ (τBar : ℝ) * ∑ r, ∑ k,
              delaySplitMatrix P τ r.val i k * (β r i * ψ (y_blk r k)) :=
            mul_le_mul_of_nonneg_left hψ_row0 hδτ_pos.le
        _ = ∑ r, ∑ k,
              (β r i * delaySplitMatrix P τ r.val i k) * (δ ^ (τBar : ℝ) * ψ (y_blk r k)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ ≤ ∑ r, ∑ k,
              (β r i * delaySplitMatrix P τ r.val i k) * (δ ^ (r.val : ℝ) * ψ (y_blk r k)) := by
            refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
            have hcoef : 0 ≤ β r i * delaySplitMatrix P τ r.val i k :=
              mul_nonneg (hβ_nonneg r i) (delaySplitMatrix_isEntrywiseNonneg hP τ r.val i k)
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (hψ_nonneg _)) hcoef
            exact Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_lt_one.le
              (Nat.cast_le.mpr (Nat.lt_succ_iff.mp r.isLt))
        _ ≤ ∑ r, ∑ k, (β r i * delaySplitMatrix P τ r.val i k) * (Φ_y * v k) := by
            refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
            have hcoef : 0 ≤ β r i * delaySplitMatrix P τ r.val i k :=
              mul_nonneg (hβ_nonneg r i) (delaySplitMatrix_isEntrywiseNonneg hP τ r.val i k)
            exact mul_le_mul_of_nonneg_left (hy_le r k) hcoef
        _ = Φ_y * (H *ᵥ v) i := by
            rw [Finset.sum_comm]
            simp only [Matrix.mulVec, dotProduct, H, sensorMajorantMatrix_apply,
              Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
        _ ≤ Φ_y * (γ * v i) := mul_le_mul_of_nonneg_left (hHv_lt i).le hΦ_nonneg
        _ = (δ ^ (τBar : ℝ) * δ) * (Φ_y * v i) := by
            rw [← hγ_eq]
            ring
    have hψ_le : ψ (fun j ↦ (M *ᵥ y) (0, (i, j))) ≤ δ * (Φ_y * v i) := by
      nlinarith
    have hdiv := mul_le_mul_of_nonneg_right hψ_le (inv_nonneg.mpr (hv_pos i).le)
    have hvi : v i ≠ 0 := (hv_pos i).ne'
    calc (δ ^ ((0 : Fin (τBar + 1)).val : ℝ) / v i) * ψ (fun j ↦ (M *ᵥ y) (0, (i, j)))
        = ψ (fun j ↦ (M *ᵥ y) (0, (i, j))) * (v i)⁻¹ := by
          simp only [Fin.val_zero, CharP.cast_eq_zero, Real.rpow_zero, one_div]
          exact mul_comm _ _
      _ ≤ δ * (Φ_y * v i) * (v i)⁻¹ := hdiv
      _ = δ * Φ_y := by field_simp [hvi]
  · have hb_pos : 0 < b.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hb)
    let b₀ : Fin (τBar + 1) := ⟨b.val - 1, by omega⟩
    have hb_succ : b.val = b₀.val + 1 := by
      dsimp [b₀]
      omega
    have hrow_b : (fun j ↦ (M *ᵥ y) (b, (i, j))) = y_blk b₀ i := by
      ext j
      simp only [M, delayClosedLoopCompanion_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, y_blk]
      rw [Finset.sum_eq_single b₀]
      · rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j]
          · simp [blockCompanion_apply_succ_of_eq _ hb_succ]
          · intro l _ hl
            simp [blockCompanion_apply_succ_of_eq _ hb_succ, Ne.symm hl]
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
        · intro k _ hk
          refine Finset.sum_eq_zero fun l _ ↦ ?_
          have hpair : (i, j) ≠ (k, l) := fun h ↦ hk (Prod.mk.inj h).1.symm
          simp [blockCompanion_apply_succ_of_eq _ hb_succ, hpair]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      · intro r _ hr
        have hne_succ : b.val ≠ r.val + 1 := fun heq ↦ hr (by
          ext
          dsimp [b₀]
          omega)
        refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
        simp [blockCompanion_apply_of_ne _ (Fin.val_ne_of_ne hb) hne_succ]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rw [hrow_b]
    have hb_cast : (b.val : ℝ) = (b₀.val : ℝ) + 1 := by exact_mod_cast hb_succ
    have hsup : (δ ^ (b₀.val : ℝ) / v i) * ψ (y_blk b₀ i) ≤ Φ_y :=
      Finset.le_sup' (f := fun q : Fin (τBar + 1) × Fin N ↦
        (δ ^ (q.1.val : ℝ) / v q.2) * ψ (fun l ↦ y (q.1, (q.2, l)))) (Finset.mem_univ (b₀, i))
    calc (δ ^ (b.val : ℝ) / v i) * ψ (y_blk b₀ i)
        = δ * ((δ ^ (b₀.val : ℝ) / v i) * ψ (y_blk b₀ i)) := by
          rw [hb_cast, Real.rpow_add hδ_pos, Real.rpow_one]
          ring
      _ ≤ δ * Φ_y := mul_le_mul_of_nonneg_left hsup hδ_pos.le

/-- Corollary of the sensor-level Perron-majorant theorem using a positive subinvariant weight
vector `v > 0` with `(sensorMajorantMatrix P τ β *ᵥ v) i < v i` for all `i`. -/
theorem isSchurStable_delayClosedLoopCompanion_of_exists_pos_majorant_lt
    {N n τBar : ℕ} (hN : 0 < N) (hn : 0 < n)
    (P : Matrix (Fin N) (Fin N) ℝ) (hP : P.IsEntrywiseNonneg)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (G_i : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (hG : ∀ i₁ j₁ i₂ j₂, G (i₁, j₁) (i₂, j₂) = if i₁ = i₂ then G_i i₁ j₁ j₂ else 0)
    (τ : Fin N → Fin N → ℕ)
    (ψ : (Fin n → ℝ) → ℝ)
    (hψ_nonneg : ∀ z, 0 ≤ ψ z)
    (hψ_eq_zero : ∀ z, ψ z = 0 → z = 0)
    (hψ_smul : ∀ (a : ℝ) (z : Fin n → ℝ), ψ (a • z) = |a| * ψ z)
    (hψ_add : ∀ z₁ z₂, ψ (z₁ + z₂) ≤ ψ z₁ + ψ z₂)
    (β : Fin (τBar + 1) → Fin N → ℝ) (hβ_nonneg : ∀ r i, 0 ≤ β r i)
    (hβ : ∀ r i z, ψ (((1 - G_i i) * (A ^ (r.val + 1))) *ᵥ z) ≤ β r i * ψ z)
    (v : Fin N → ℝ) (hv_pos : ∀ i, 0 < v i)
    (hHv : ∀ i, (sensorMajorantMatrix P τ β *ᵥ v) i < v i) :
    (delayClosedLoopCompanion P A G τ τBar).IsSchurStable := by
  have hH_nn := sensorMajorantMatrix_isEntrywiseNonneg hP τ hβ_nonneg
  have hρ : realSpectralRadius (sensorMajorantMatrix P τ β) < 1 :=
    realSpectralRadius_lt_of_exists_pos_mulVec_lt hH_nn zero_lt_one hv_pos
      (fun i ↦ by simpa using hHv i)
  exact isSchurStable_delayClosedLoopCompanion_of_perronRoot_majorant_lt_one
    hN hn P hP A G G_i hG τ ψ hψ_nonneg hψ_eq_zero hψ_smul hψ_add β hβ_nonneg hβ hρ

end ClosedLoopCompanion

end Papers.arxiv_2104_00394
