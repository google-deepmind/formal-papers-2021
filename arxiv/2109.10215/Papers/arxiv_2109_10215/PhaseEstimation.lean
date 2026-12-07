module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Linden, Ronald de Wolf, "Average-Case
   Verification of the Quantum Fourier Transform Enables Worst-Case Phase Estimation",
   arXiv:2109.10215, https://arxiv.org/abs/2109.10215, DOI:
   https://doi.org/10.22331/q-2022-12-07-872. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.PMF
public import Papers.arxiv_2109_10215.FourierConcentration
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Probability.PMF.Event
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Worst-Case Phase Estimation from an Average-Case-Correct Inverse QFT

This module formalizes Sections 3.2 and 3.3 of Noah Linden and Ronald de Wolf, *Average-Case
Verification of the Quantum Fourier Transform Enables Worst-Case Phase Estimation*
(`arXiv:2109.10215`):

## Main definitions

* `Papers.arxiv_2109_10215.randomizedPhaseEstPMF`: output distribution of randomized phase
  estimation using a channel `C` on `phaseState n (θ + λ)` for uniformly random `n`-bit `λ`,
  measuring in the computational basis, and subtracting `λ (mod 1)`.
* `Papers.arxiv_2109_10215.randomizedPhaseEstCircuitPMF`: full two-register phase estimation
  circuit applying `controlledPowUnitary n U` to `(phaseState n λ) ⊗ |φ⟩`, tracing out the
  second register, applying `C`, measuring, and subtracting `λ`.
* `Papers.arxiv_2109_10215.basisProjector`: computational-basis projector
  `P_E = ∑_{m ∈ E} |m⟩⟨m|`.

## Main results

* `bound_nbits` (`th:boundnbits`, `main.tex:305-309`): for an exact `n`-bit phase `θ = k₀ / 2^n`,
  randomized phase estimation with a channel of average infidelity `≤ η` errs with probability
  at most `η`.
* `bound_nbits_superposition` (`main.tex:313-316`): for a superposition of an arbitrary finite
  orthonormal family of eigenstates with `n`-bit eigenphases, if perfect `F_N⁻¹` outputs an element
  of `G` with probability `p`, then channel `C` outputs an element of `G` with probability
  `≥ p (1 - η)`.
* `measuring_small_support`, `measuring_small_support_general`, `measuring_small_support_sharp`,
  `measuring_small_support_optimal` (`lem:measuringsmallsupport`, `main.tex:336-356`):
  `|ψ⟩⟨ψ| ≤ |T| ∑_{j ∈ T} |β_j|² |j⟩⟨j|`, a strictly positive equality witness achieving `|T|² / B`,
  and optimality of the factor `|T|`.
* `bound_general_window` (Eq. (5), `main.tex:387`): bad-window error probability bound
  `2 |S| η + 2 (1 - |S| η) |α_ρ|²`.
* `bound_general` (`th:bound1`, `main.tex:394-402`): for arbitrary `θ ∈ [0, 1)` and `K ≥ 2`,
  the probability that `circleDist θ (k / 2^n) > K / 2^n` is at most
  `4 K η + (1 / 2 - K η) (1 / K + 1 / (K - 1))`.
* `bound_general_K4_example` (`main.tex:404`): for `K = 4` and `η ≤ 0.015`, the bad-outcome
  probability is `< 0.497`.
-/

public section

namespace Papers.arxiv_2109_10215

open Matrix Finset Cslib.Quantum Cslib.Probability.PMF
open scoped MatrixOrder ComplexOrder Real

/-! ### Computational-basis projectors and randomized phase estimation PMFs -/

section Projectors

variable {ι : Type*} [DecidableEq ι]

/-- The computational-basis projector `P_E = ∑_{m ∈ E} |m⟩⟨m|`. -/
noncomputable def basisProjector (E : Finset ι) : Matrix ι ι ℂ :=
  ∑ m ∈ E, Matrix.single m m 1

/-- Every computational-basis projector is positive semidefinite. -/
theorem posSemidef_basisProjector (E : Finset ι) : (basisProjector E).PosSemidef := by
  unfold basisProjector
  refine posSemidef_sum E fun m _ ↦ ?_
  have h : Matrix.single m m (1 : ℂ) = Matrix.diagonal (fun i ↦ if i = m then (1 : ℂ) else 0) := by
    ext i j
    simp only [Matrix.single_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      by_cases him : i = m
      · subst him; simp
      · simp [him, Ne.symm him]
    · simp only [hij, ↓reduceIte]
      split_ifs with h1
      · exact absurd (h1.1.symm.trans h1.2) hij
      · rfl
  rw [h]
  exact Matrix.PosSemidef.diagonal fun i ↦ by split_ifs <;> simp

/-- Every computational-basis projector satisfies `P_E ≤ 1`. -/
theorem basisProjector_le_one [Finite ι] (E : Finset ι) :
    basisProjector E ≤ (1 : Matrix ι ι ℂ) := by
  let _ := Fintype.ofFinite ι
  rw [Matrix.le_iff]
  have hsub : (1 : Matrix ι ι ℂ) - basisProjector E = basisProjector Eᶜ := by
    rw [← Matrix.sum_single_one, basisProjector, basisProjector,
      ← Finset.sum_add_sum_compl E (fun m ↦ Matrix.single m m (1 : ℂ))]
    abel
  rw [hsub]
  exact posSemidef_basisProjector Eᶜ

/-- `Re(Tr(P_E ρ)) = ∑_{m ∈ E} POVM.basis.densityProb ρ m`. -/
theorem re_trace_basisProjector_mul [Fintype ι] (E : Finset ι) (ρ : Matrix ι ι ℂ) :
    (basisProjector E * ρ).trace.re = ∑ m ∈ E, POVM.basis.densityProb ρ m := by
  rw [basisProjector, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Matrix.trace_single_mul, one_smul, POVM.densityProb_basis]

/-- If `k ∉ E` and `ρ` is a density matrix, then `Re(Tr(P_E ρ)) ≤ 1 - POVM.basis.densityProb ρ k`
(`main.tex:360`). -/
theorem re_trace_basisProjector_mul_le_one_sub [Fintype ι] {E : Finset ι} {k : ι} (hk : k ∉ E)
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    (basisProjector E * ρ).trace.re ≤ 1 - POVM.basis.densityProb ρ k := by
  have hle : basisProjector (insert k E) ≤ (1 : Matrix ι ι ℂ) := basisProjector_le_one _
  have hdiff : ((1 : Matrix ι ι ℂ) - basisProjector (insert k E)).PosSemidef :=
    Matrix.le_iff.mp hle
  have hnonneg : 0 ≤ (((1 : Matrix ι ι ℂ) - basisProjector (insert k E)) * ρ).trace.re :=
    (Complex.nonneg_iff.mp (hdiff.trace_mul_nonneg hρ.posSemidef)).1
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hρ.trace_eq_one, Complex.sub_re,
    Complex.one_re, re_trace_basisProjector_mul, Finset.sum_insert hk,
    ← re_trace_basisProjector_mul] at hnonneg
  linarith

end Projectors

/-- Output distribution of randomized phase estimation (`main.tex:305-309, 394-402`):
sample `l ∈ ZMod (2^n)` uniformly (so `λ = l / 2^n`), apply `C` to `phaseState n (θ + λ)`,
measure in the computational basis getting `m`, and output `m - l ∈ ZMod (2^n)`. -/
noncomputable def randomizedPhaseEstPMF (n : ℕ)
    (C : QuantumChannel (ZMod (2 ^ n)) (ZMod (2 ^ n))) (θ : ℝ) : PMF (ZMod (2 ^ n)) :=
  (uniformOfFintype (ZMod (2 ^ n))).bind fun l ↦
    (POVM.basis.measureDensity
      (C (pureState (phaseState n (θ + (l.val : ℝ) / (2 ^ n : ℕ)))))
      (C.map_isDensityMatrix (isDensityMatrix_pureState (norm_phaseState n _)))).map
      (fun m ↦ m - l)

/-- Exact formula for the probability of a single outcome `k` under `randomizedPhaseEstPMF`. -/
theorem randomizedPhaseEstPMF_apply_toReal (n : ℕ)
    (C : QuantumChannel (ZMod (2 ^ n)) (ZMod (2 ^ n))) (θ : ℝ) (k : ZMod (2 ^ n)) :
    (randomizedPhaseEstPMF n C θ k).toReal =
      ((2 ^ n : ℕ) : ℝ)⁻¹ *
        ∑ l : ZMod (2 ^ n),
          POVM.basis.densityProb
            (C (pureState (phaseState n (θ + (l.val : ℝ) / (2 ^ n : ℕ))))) (k + l) := by
  have hbind :
      randomizedPhaseEstPMF n C θ k =
        ∑ l : ZMod (2 ^ n),
          ((2 ^ n : ℕ) : ENNReal)⁻¹ *
            ENNReal.ofReal
              (POVM.basis.densityProb
                (C (pureState (phaseState n (θ + (l.val : ℝ) / (2 ^ n : ℕ))))) (k + l)) := by
    rw [randomizedPhaseEstPMF, PMF.bind_apply, tsum_fintype]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [uniformOfFintype_apply, ZMod.card, PMF.map_apply, tsum_fintype]
    congr 1
    rw [Finset.sum_eq_single (k + l)]
    · simp [POVM.measureDensity_apply]
    · intro m _ hm
      have hne : k ≠ m - l := by
        intro h
        apply hm
        rw [h, sub_add_cancel]
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ (k + l)) h
  rw [hbind, ENNReal.toReal_sum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hnn :
        0 ≤ POVM.basis.densityProb
          (C (pureState (phaseState n (θ + (l.val : ℝ) / (2 ^ n : ℕ))))) (k + l) :=
      POVM.densityProb_nonneg _ (C.map_posSemidef (posSemidef_pureState _)) _
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal hnn]
  · intro l _
    exact ENNReal.mul_ne_top
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (Nat.two_pow_pos n).ne'))
      ENNReal.ofReal_ne_top

/-- Two phases producing the same shifted phase states yield identical output distributions under
`randomizedPhaseEstPMF`. -/
theorem randomizedPhaseEstPMF_congr_phaseState (n : ℕ)
    (C : QuantumChannel (ZMod (2 ^ n)) (ZMod (2 ^ n))) {θ₁ θ₂ : ℝ}
    (h : ∀ l : ZMod (2 ^ n),
      phaseState n (θ₁ + (l.val : ℝ) / (2 ^ n : ℕ)) =
        phaseState n (θ₂ + (l.val : ℝ) / (2 ^ n : ℕ))) :
    randomizedPhaseEstPMF n C θ₁ = randomizedPhaseEstPMF n C θ₂ := by
  change (uniformOfFintype (ZMod (2 ^ n))).bind (fun l ↦
      (POVM.basis.measureDensity
        (C (pureState (phaseState n (θ₁ + (l.val : ℝ) / (2 ^ n : ℕ)))))
        (C.map_isDensityMatrix (isDensityMatrix_pureState (norm_phaseState n _)))).map
        (fun m ↦ m - l)) =
    (uniformOfFintype (ZMod (2 ^ n))).bind (fun l ↦
      (POVM.basis.measureDensity
        (C (pureState (phaseState n (θ₂ + (l.val : ℝ) / (2 ^ n : ℕ)))))
        (C.map_isDensityMatrix (isDensityMatrix_pureState (norm_phaseState n _)))).map
        (fun m ↦ m - l))
  congr 1
  funext l
  simp only [h l]

/-- Event probability under `randomizedPhaseEstPMF` as an average over random shifts `l` of
shifted computational-basis projector traces. -/
theorem randomizedPhaseEstPMF_finset_toReal (n : ℕ)
    (C : QuantumChannel (ZMod (2 ^ n)) (ZMod (2 ^ n))) (θ : ℝ) (E : Finset (ZMod (2 ^ n))) :
    ((randomizedPhaseEstPMF n C θ).toOuterMeasure (E : Set (ZMod (2 ^ n)))).toReal =
      ((2 ^ n : ℕ) : ℝ)⁻¹ *
        ∑ l : ZMod (2 ^ n),
          (basisProjector (E.image (· + l)) *
            C (pureState (phaseState n (θ + (l.val : ℝ) / (2 ^ n : ℕ))))).trace.re := by
  rw [toOuterMeasure_apply_toReal]
  rw [← Finset.sum_subset (Finset.subset_univ E) (fun k _ hk ↦ by simp [hk])]
  trans ∑ k ∈ E, (randomizedPhaseEstPMF n C θ k).toReal
  · exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
  simp_rw [randomizedPhaseEstPMF_apply_toReal]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [re_trace_basisProjector_mul, Finset.sum_image (fun a _ b _ h ↦ add_right_cancel h)]

/-! ### Theorem 3 (`th:boundnbits`): exact `n`-bit phase case and superposition extension -/

/-- **Theorem 3 (`th:boundnbits`, `main.tex:305-309`)**: if `C` has average infidelity `≤ η` with
respect to `F_N⁻¹` and `θ = k₀ / 2^n` is an exact `n`-bit phase, then randomized phase estimation
fails to output `k₀` with probability at most `η`. -/
theorem bound_nbits (n : ℕ) (C : QuantumChannel (ZMod (2 ^ n)) (ZMod (2 ^ n))) {η : ℝ}
    (hη : avgInfidelity n C ≤ η) (k₀ : ZMod (2 ^ n)) :
    ((randomizedPhaseEstPMF n C ((k₀.val : ℝ) / (2 ^ n : ℕ))).toOuterMeasure
      {k | k ≠ k₀}).toReal ≤ η := by
  have hsucc :
      ((randomizedPhaseEstPMF n C ((k₀.val : ℝ) / (2 ^ n : ℕ))).toOuterMeasure {k₀}).toReal =
        1 - avgInfidelity n C := by
    rw [toOuterMeasure_apply_toReal,
      Finset.sum_eq_single k₀ (fun k _ hne ↦ by simp [hne])
        (fun h ↦ absurd (Finset.mem_univ k₀) h)]
    simp only [Set.mem_singleton_iff, ↓reduceIte, randomizedPhaseEstPMF_apply_toReal]
    have hps : ∀ l : ZMod (2 ^ n),
        phaseState n ((k₀.val : ℝ) / (2 ^ n : ℕ) + (l.val : ℝ) / (2 ^ n : ℕ)) =
          fourierBasis n (k₀ + l) := fun l ↦ by
      have h0 : phaseState n ((k₀.val : ℝ) / (2 ^ n : ℕ)) =
          ∑ k : ZMod (2 ^ n), (if k = k₀ then (1 : ℂ) else 0) • fourierBasis n k := by
        rw [phaseState_eq_fourierBasis]
        simp
      have h1 := phaseState_add_eq_sum_fourierBasis n ((k₀.val : ℝ) / (2 ^ n : ℕ)) l _ h0
      simpa using h1
    simp_rw [hps]
    have hreidx :
        (∑ l : ZMod (2 ^ n),
            POVM.basis.densityProb (C (pureState (fourierBasis n (k₀ + l)))) (k₀ + l)) =
          ∑ k : ZMod (2 ^ n),
            POVM.basis.densityProb (C (pureState (fourierBasis n k))) k :=
      Fintype.sum_equiv (Equiv.addLeft k₀) _ _ fun _ ↦ rfl
    rw [hreidx, ← one_sub_avgInfidelity_eq_avg_densityProb]
  have hcompl :
      ({k : ZMod (2 ^ n) | k ≠ k₀} : Set (ZMod (2 ^ n))) = ({k₀} : Set (ZMod (2 ^ n)))ᶜ := by
    ext k
    simp
  rw [hcompl]
  have htot := toOuterMeasure_toReal_add_compl
    (randomizedPhaseEstPMF n C ((k₀.val : ℝ) / (2 ^ n : ℕ))) {k₀}
  linarith

/-- Full two-register randomized phase-estimation circuit (`main.tex:219-231, 313-316`):
sample `l` uniformly, apply `controlledPowUnitary n U` to `(phaseState n (l / 2^n)) ⊗ |φ⟩`,
trace out the eigenstate register `κ`, apply channel `C`, measure in the computational basis, and
subtract `l`. -/
noncomputable def randomizedPhaseEstCircuitPMF {κ : Type*} [Fintype κ] [DecidableEq κ]
    (n : ℕ) (C : QuantumChannel (ZMod (2 ^ n)) (ZMod (2 ^ n))) (U : unitaryGroup κ ℂ)
    (φ : EuclideanSpace ℂ κ) (hφ : ‖φ‖ = 1) : PMF (ZMod (2 ^ n)) :=
  (uniformOfFintype (ZMod (2 ^ n))).bind fun l ↦
    let joint : EuclideanSpace ℂ (ZMod (2 ^ n) × κ) :=
      unitaryEquiv (controlledPowUnitary n U)
        (prodState (phaseState n ((l.val : ℝ) / (2 ^ n : ℕ))) φ)
    have hjoint : ‖joint‖ = 1 := by
      dsimp only [joint]
      rw [LinearIsometryEquiv.norm_map, norm_prodState, norm_phaseState, hφ, mul_one]
    let red : Matrix (ZMod (2 ^ n)) (ZMod (2 ^ n)) ℂ := partialTraceRight (pureState joint)
    have hred : IsDensityMatrix red := (isDensityMatrix_pureState hjoint).partialTraceRight
    (POVM.basis.measureDensity (C red) (C.map_isDensityMatrix hred)).map (fun m ↦ m - l)

/-- Explicit point-mass formula for `randomizedPhaseEstCircuitPMF`. -/
theorem randomizedPhaseEstCircuitPMF_apply {κ : Type*} [Fintype κ] [DecidableEq κ] (n : ℕ)
    (C : QuantumChannel (ZMod (2 ^ n)) (ZMod (2 ^ n))) (U : unitaryGroup κ ℂ)
    (φ : EuclideanSpace ℂ κ) (hφ : ‖φ‖ = 1) (k : ZMod (2 ^ n)) :
    randomizedPhaseEstCircuitPMF n C U φ hφ k =
      ∑ l : ZMod (2 ^ n),
        ((2 ^ n : ℕ) : ENNReal)⁻¹ *
          ENNReal.ofReal
            (POVM.basis.densityProb
              (C (partialTraceRight
                (pureState
                  (unitaryEquiv (controlledPowUnitary n U)
                    (prodState (phaseState n ((l.val : ℝ) / (2 ^ n : ℕ))) φ)))))
              (k + l)) := by
  rw [randomizedPhaseEstCircuitPMF, PMF.bind_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [uniformOfFintype_apply, ZMod.card, PMF.map_apply, tsum_fintype]
  congr 1
  rw [Finset.sum_eq_single (k + l)]
  · simp only [add_sub_cancel_right, ↓reduceIte]
    have hred :
        IsDensityMatrix
          (partialTraceRight
            (pureState
              (unitaryEquiv (controlledPowUnitary n U)
                (prodState (phaseState n ((l.val : ℝ) / (2 ^ n : ℕ))) φ)))) :=
      (isDensityMatrix_pureState (by
        rw [LinearIsometryEquiv.norm_map, norm_prodState, norm_phaseState, hφ,
          mul_one])).partialTraceRight
    change (POVM.basis.measureDensity (C _) (C.map_isDensityMatrix hred)) (k + l) = _
    rw [POVM.measureDensity_apply]
  · intro m _ hm
    have hne : k ≠ m - l := fun h ↦ hm (by rw [h, sub_add_cancel])
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ (k + l)) h

/-- Tracing out the second register after `controlledPowUnitary n U` on a superposition of
orthonormal eigenstates `φ = ∑_k c_k |φ_k⟩` yields the mixture
`∑_k |c_k|² |ψ(θ_k + λ)⟩⟨ψ(θ_k + λ)|`. -/
theorem partialTraceRight_controlledPowUnitary_superposition {α κ : Type*}
    [Fintype α] [Fintype κ] [DecidableEq κ] (n : ℕ) (U : unitaryGroup κ ℂ)
    (v : α → EuclideanSpace ℂ κ) (hv : Orthonormal ℂ v) (c : α → ℂ) (θ : α → ℝ)
    (heig : ∀ a, unitaryEquiv U (v a) = Complex.exp (2 * π * Complex.I * θ a) • v a)
    (lam : ℝ) :
    partialTraceRight
        (pureState
          (unitaryEquiv (controlledPowUnitary n U)
            (prodState (phaseState n lam) (∑ a, c a • v a)))) =
      ∑ a : α, (‖c a‖ ^ 2 : ℂ) • pureState (phaseState n (θ a + lam)) := by
  have hprod_sum :
      prodState (phaseState n lam) (∑ a : α, c a • v a) =
        ∑ a : α, c a • prodState (phaseState n lam) (v a) := by
    ext ⟨j, y⟩
    simp only [prodState_apply, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  have hstate :
      unitaryEquiv (controlledPowUnitary n U) (prodState (phaseState n lam) (∑ a, c a • v a)) =
        ∑ a : α, c a • prodState (phaseState n (θ a + lam)) (v a) := by
    rw [hprod_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_smul, controlledPowUnitary_prodState n U (v a) (θ a) lam (heig a)]
  classical
  rw [hstate]
  ext i j
  simp only [partialTraceRight_apply, pureState_apply, WithLp.ofLp_sum, Finset.sum_apply,
    WithLp.ofLp_smul, Pi.smul_apply, prodState_apply, smul_eq_mul, Matrix.sum_apply,
    Matrix.smul_apply, star_sum, star_mul']
  have hexpand :
      (∑ y : κ,
          (∑ a : α, c a * ((phaseState n (θ a + lam)).ofLp i * (v a).ofLp y)) *
            ∑ b : α,
              star (c b) * (star ((phaseState n (θ b + lam)).ofLp j) * star ((v b).ofLp y))) =
        ∑ a : α, ∑ b : α, ∑ y : κ,
          c a * ((phaseState n (θ a + lam)).ofLp i * (v a).ofLp y) *
            (star (c b) * (star ((phaseState n (θ b + lam)).ofLp j) * star ((v b).ofLp y))) := by
    have h1 :
        (∑ y : κ,
            (∑ a : α, c a * ((phaseState n (θ a + lam)).ofLp i * (v a).ofLp y)) *
              ∑ b : α,
                star (c b) * (star ((phaseState n (θ b + lam)).ofLp j) * star ((v b).ofLp y))) =
          ∑ y : κ, ∑ a : α, ∑ b : α,
            c a * ((phaseState n (θ a + lam)).ofLp i * (v a).ofLp y) *
              (star (c b) * (star ((phaseState n (θ b + lam)).ofLp j) * star ((v b).ofLp y))) := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
  rw [hexpand]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hinner : ∀ b : α,
      (∑ y : κ,
          c a * ((phaseState n (θ a + lam)).ofLp i * (v a).ofLp y) *
            (star (c b) * (star ((phaseState n (θ b + lam)).ofLp j) * star ((v b).ofLp y)))) =
        (if b = a then
          (‖c a‖ ^ 2 : ℂ) *
            ((phaseState n (θ a + lam)).ofLp i * star ((phaseState n (θ a + lam)).ofLp j))
        else 0) := by
    intro b
    have hfac :
        (∑ y : κ,
            c a * ((phaseState n (θ a + lam)).ofLp i * (v a).ofLp y) *
              (star (c b) * (star ((phaseState n (θ b + lam)).ofLp j) * star ((v b).ofLp y)))) =
          c a * star (c b) *
            ((phaseState n (θ a + lam)).ofLp i * star ((phaseState n (θ b + lam)).ofLp j)) *
            inner ℂ (v b) (v a) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp only [Pi.star_apply]
      ring
    rw [hfac, orthonormal_iff_ite.mp hv b a]
    split_ifs with hba
    · subst hba
      rw [mul_one, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      rfl
    · rw [mul_zero]
  simp_rw [hinner]
  simp

/-- **Superposition / mixture extension of Theorem 3 (`main.tex:313-316`)**: if
`|φ⟩ = ∑_a c_a |φ_a⟩` is a normalized superposition of an arbitrary finite orthonormal family of
eigenstates of `U` with `n`-bit eigenphases `k_a / 2^n` and `C` has average infidelity `≤ η`, then
for any set `G` of good outcomes whose ideal probability is `p = ∑_{k_a ∈ G} |c_a|²`, randomized
phase estimation with `C` outputs an element of `G` with probability at least `p (1 - η)`. -/
theorem bound_nbits_superposition {α κ : Type*} [Fintype α] [Fintype κ] [DecidableEq κ] (n : ℕ)
    (C : QuantumChannel (ZMod (2 ^ n)) (ZMod (2 ^ n))) {η : ℝ} (hη : avgInfidelity n C ≤ η)
    (U : unitaryGroup κ ℂ) (v : α → EuclideanSpace ℂ κ) (hv : Orthonormal ℂ v) (c : α → ℂ)
    (k : α → ZMod (2 ^ n))
    (heig : ∀ a, unitaryEquiv U (v a) =
      Complex.exp (2 * π * Complex.I * (((k a).val : ℝ) / (2 ^ n : ℕ))) • v a)
    (hnorm : ‖∑ a : α, c a • v a‖ = 1)
    (G : Finset (ZMod (2 ^ n))) :
    (∑ a ∈ Finset.univ.filter (fun a ↦ k a ∈ G), ‖c a‖ ^ 2) * (1 - η) ≤
      ((randomizedPhaseEstCircuitPMF n C U (∑ a, c a • v a) hnorm).toOuterMeasure
        (G : Set (ZMod (2 ^ n)))).toReal := by
  let φ := ∑ a : α, c a • v a
  have heig' : ∀ a : α,
      unitaryEquiv U (v a) =
        Complex.exp (2 * π * Complex.I * ((((k a).val : ℝ) / (2 ^ n : ℕ) : ℝ) : ℂ)) • v a :=
    fun a ↦ by simpa [Complex.ofReal_div] using heig a
  have hred_eq : ∀ l : ZMod (2 ^ n),
      partialTraceRight
          (pureState
            (unitaryEquiv (controlledPowUnitary n U)
              (prodState (phaseState n ((l.val : ℝ) / (2 ^ n : ℕ))) φ))) =
        ∑ a : α, (‖c a‖ ^ 2 : ℂ) • pureState (fourierBasis n (k a + l)) := fun l ↦ by
    rw [partialTraceRight_controlledPowUnitary_superposition n U v hv c
      (fun a ↦ ((k a).val : ℝ) / (2 ^ n : ℕ)) heig' ((l.val : ℝ) / (2 ^ n : ℕ))]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hps : phaseState n (((k a).val : ℝ) / (2 ^ n : ℕ) + (l.val : ℝ) / (2 ^ n : ℕ)) =
        fourierBasis n (k a + l) := by
      have h0 : phaseState n (((k a).val : ℝ) / (2 ^ n : ℕ)) =
          ∑ j : ZMod (2 ^ n), (if j = k a then (1 : ℂ) else 0) • fourierBasis n j := by
        rw [phaseState_eq_fourierBasis]
        simp
      simpa using phaseState_add_eq_sum_fourierBasis n (((k a).val : ℝ) / (2 ^ n : ℕ)) l _ h0
    rw [hps]
  have hprob :
      ((randomizedPhaseEstCircuitPMF n C U φ hnorm).toOuterMeasure
          (G : Set (ZMod (2 ^ n)))).toReal =
        ((2 ^ n : ℕ) : ℝ)⁻¹ *
          ∑ l : ZMod (2 ^ n),
            ∑ g ∈ G,
              ∑ a : α,
                ‖c a‖ ^ 2 *
                  POVM.basis.densityProb (C (pureState (fourierBasis n (k a + l)))) (g + l) := by
    rw [toOuterMeasure_apply_toReal]
    rw [← Finset.sum_subset (Finset.subset_univ G) (fun g _ hg ↦ by simp [hg])]
    trans ∑ g ∈ G, (randomizedPhaseEstCircuitPMF n C U φ hnorm g).toReal
    · exact Finset.sum_congr rfl fun g hg ↦ by simp [hg]
    have hsingle : ∀ g : ZMod (2 ^ n),
        (randomizedPhaseEstCircuitPMF n C U φ hnorm g).toReal =
          ((2 ^ n : ℕ) : ℝ)⁻¹ *
            ∑ l : ZMod (2 ^ n),
              ∑ a : α,
                ‖c a‖ ^ 2 *
                  POVM.basis.densityProb (C (pureState (fourierBasis n (k a + l)))) (g + l) := by
      intro g
      have hbind :
          randomizedPhaseEstCircuitPMF n C U φ hnorm g =
            ∑ l : ZMod (2 ^ n),
              ((2 ^ n : ℕ) : ENNReal)⁻¹ *
                ENNReal.ofReal
                  (POVM.basis.densityProb
                    (C (∑ a : α,
                      (‖c a‖ ^ 2 : ℂ) • pureState (fourierBasis n (k a + l)))) (g + l)) := by
        rw [randomizedPhaseEstCircuitPMF, PMF.bind_apply, tsum_fintype]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [uniformOfFintype_apply, ZMod.card, PMF.map_apply, tsum_fintype]
        congr 1
        rw [Finset.sum_eq_single (g + l)]
        · simp only [add_sub_cancel_right, ↓reduceIte, POVM.measureDensity_apply]
          rw [hred_eq l]
        · intro m _ hm
          have hne : g ≠ m - l := by
            intro h
            apply hm
            rw [h, sub_add_cancel]
          simp [hne]
        · intro h
          exact absurd (Finset.mem_univ (g + l)) h
      rw [hbind, ENNReal.toReal_sum]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hpsd : (C (∑ a : α,
            (‖c a‖ ^ 2 : ℂ) • pureState (fourierBasis n (k a + l)))).PosSemidef := by
          rw [← hred_eq l]
          exact C.map_posSemidef (posSemidef_partialTraceRight (posSemidef_pureState _))
        rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
          ENNReal.toReal_ofReal (POVM.densityProb_nonneg _ hpsd _)]
        congr 1
        rw [map_sum, POVM.densityProb_basis, Matrix.sum_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [map_smul, Matrix.smul_apply, smul_eq_mul, Complex.mul_re, ← Complex.ofReal_pow,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, POVM.densityProb_basis]
      · intro l _
        exact ENNReal.mul_ne_top
          (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr ((Nat.two_pow_pos n).ne')))
          ENNReal.ofReal_ne_top
    simp_rw [hsingle]
    rw [← Finset.mul_sum, Finset.sum_comm]
  rw [hprob]
  have hdrop : ∀ l : ZMod (2 ^ n),
      (∑ a ∈ Finset.univ.filter (fun a ↦ k a ∈ G), ‖c a‖ ^ 2 *
          POVM.basis.densityProb (C (pureState (fourierBasis n (k a + l)))) (k a + l)) ≤
        ∑ g ∈ G, ∑ a : α,
          ‖c a‖ ^ 2 *
            POVM.basis.densityProb (C (pureState (fourierBasis n (k a + l)))) (g + l) := fun l ↦ by
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    by_cases ha : k a ∈ G
    · simp only [ha, ↓reduceIte]
      refine Finset.single_le_sum (f := fun g : ZMod (2 ^ n) ↦
        ‖c a‖ ^ 2 * POVM.basis.densityProb (C (pureState (fourierBasis n (k a + l)))) (g + l))
        (fun g _ ↦ mul_nonneg (sq_nonneg _)
          (POVM.densityProb_nonneg _ (C.map_posSemidef (posSemidef_pureState _)) _))
        ha
    · simp only [ha, ↓reduceIte]
      exact Finset.sum_nonneg fun g _ ↦ mul_nonneg (sq_nonneg _)
        (POVM.densityProb_nonneg _ (C.map_posSemidef (posSemidef_pureState _)) _)
  calc (∑ a ∈ Finset.univ.filter (fun a ↦ k a ∈ G), ‖c a‖ ^ 2) * (1 - η)
      ≤ (∑ a ∈ Finset.univ.filter (fun a ↦ k a ∈ G), ‖c a‖ ^ 2) * (1 - avgInfidelity n C) := by
        have hGnonneg : 0 ≤ ∑ a ∈ Finset.univ.filter (fun a ↦ k a ∈ G), ‖c a‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        nlinarith
    _ = ((2 ^ n : ℕ) : ℝ)⁻¹ *
          ∑ l : ZMod (2 ^ n), ∑ a ∈ Finset.univ.filter (fun a ↦ k a ∈ G),
            ‖c a‖ ^ 2 *
              POVM.basis.densityProb (C (pureState (fourierBasis n (k a + l)))) (k a + l) := by
        rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Finset.mul_sum, mul_left_comm]
        congr 1
        have hreidx :
            (∑ l : ZMod (2 ^ n),
                POVM.basis.densityProb (C (pureState (fourierBasis n (k a + l)))) (k a + l)) =
              ∑ j : ZMod (2 ^ n),
                POVM.basis.densityProb (C (pureState (fourierBasis n j))) j :=
          Fintype.sum_equiv (Equiv.addLeft (k a)) _ _ fun _ ↦ rfl
        rw [hreidx, ← one_sub_avgInfidelity_eq_avg_densityProb]
    _ ≤ ((2 ^ n : ℕ) : ℝ)⁻¹ *
          ∑ l : ZMod (2 ^ n), ∑ g ∈ G, ∑ a : α,
            ‖c a‖ ^ 2 *
              POVM.basis.densityProb (C (pureState (fourierBasis n (k a + l)))) (g + l) := by
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ hdrop l) (by positivity)

/-! ### Lemma 4 (`lem:measuringsmallsupport`): small-support PSD bound and sharpness -/

/-- **General form of Lemma 4 (`lem:measuringsmallsupport`)**: for any finite index set `T`,
any vectors `e : α → EuclideanSpace ℂ ι`, and any coefficients `β : α → ℂ`,
`|∑_{j ∈ T} β_j e_j⟩⟨∑_{j ∈ T} β_j e_j| ≤ |T| ∑_{j ∈ T} |β_j|² |e_j⟩⟨e_j|`. -/
theorem measuring_small_support_general {α ι : Type*} [Finite ι] (T : Finset α)
    (e : α → EuclideanSpace ℂ ι) (β : α → ℂ) :
    pureState (∑ j ∈ T, β j • e j) ≤
      (#T : ℂ) • ∑ j ∈ T, (‖β j‖ ^ 2 : ℂ) • pureState (e j) := by
  let _ := Fintype.ofFinite ι
  rw [Matrix.le_iff]
  let ψ : EuclideanSpace ℂ ι := ∑ j ∈ T, β j • e j
  let M : Matrix ι ι ℂ := (#T : ℂ) • ∑ j ∈ T, (‖β j‖ ^ 2 : ℂ) • pureState (e j)
  have hM_psd : M.PosSemidef := by
    refine (posSemidef_sum T fun j _ ↦ ?_).smul ?_
    · refine (posSemidef_pureState (e j)).smul ?_
      rw [← Complex.ofReal_pow, Complex.nonneg_iff]
      exact ⟨sq_nonneg _, rfl⟩
    · rw [Complex.nonneg_iff]
      exact ⟨by simp, by simp⟩
  have hHerm : (M - pureState ψ).IsHermitian :=
    hM_psd.isHermitian.sub (posSemidef_pureState ψ).isHermitian
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hHerm, fun v ↦ ?_⟩
  let φ : EuclideanSpace ℂ ι := WithLp.toLp 2 v
  have hquad : ∀ u : EuclideanSpace ℂ ι,
      star v ⬝ᵥ (pureState u *ᵥ v) = ((‖inner ℂ φ u‖ ^ 2 : ℝ) : ℂ) := fun u ↦ by
    have h1 : star v ⬝ᵥ (pureState u *ᵥ v) = inner ℂ φ u * star (inner ℂ φ u) := by
      simp only [dotProduct, mulVec, pureState_apply, EuclideanSpace.inner_eq_star_dotProduct,
        Pi.star_apply, star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul, φ]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      ring
    rw [h1, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hM_quad :
      star v ⬝ᵥ (M *ᵥ v) =
        (((#T : ℝ) * ∑ j ∈ T, ‖β j‖ ^ 2 * ‖inner ℂ φ (e j)‖ ^ 2 : ℝ) : ℂ) := by
    simp only [M, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec,
      dotProduct_sum, hquad]
    push_cast
    rfl
  rw [Matrix.sub_mulVec, dotProduct_sub, hM_quad, hquad ψ, ← Complex.ofReal_sub,
    Complex.nonneg_iff]
  refine ⟨?_, rfl⟩
  have hinner : inner ℂ φ ψ = ∑ j ∈ T, β j * inner ℂ φ (e j) := by
    dsimp only [ψ]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_right]
  have hcs :
      ‖inner ℂ φ ψ‖ ^ 2 ≤ (#T : ℝ) * ∑ j ∈ T, ‖β j‖ ^ 2 * ‖inner ℂ φ (e j)‖ ^ 2 := by
    rw [hinner]
    calc ‖∑ j ∈ T, β j * inner ℂ φ (e j)‖ ^ 2
        ≤ (∑ j ∈ T, ‖β j * inner ℂ φ (e j)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ (#T : ℝ) * ∑ j ∈ T, ‖β j * inner ℂ φ (e j)‖ ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ = (#T : ℝ) * ∑ j ∈ T, ‖β j‖ ^ 2 * ‖inner ℂ φ (e j)‖ ^ 2 := by
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_mul, mul_pow]
  rw [Complex.ofReal_re]
  linarith

/-- **Lemma 4 (`lem:measuringsmallsupport`, `main.tex:336-341`)**: if `|ψ⟩ = ∑_{j ∈ T} β_j |j⟩`
(not necessarily normalized), then `|ψ⟩⟨ψ| ≤ |T| ∑_{j ∈ T} |β_j|² |j⟩⟨j|`. -/
theorem measuring_small_support {ι : Type*} [Finite ι] [DecidableEq ι] (T : Finset ι)
    (β : ι → ℂ) :
    pureState (∑ j ∈ T, β j • ket j) ≤
      (#T : ℂ) • ∑ j ∈ T, (‖β j‖ ^ 2 : ℂ) • pureState (ket j) :=
  measuring_small_support_general T ket β

/-- **Sharpness of Lemma 4 (`main.tex:353-355`)**: whenever `T` is nonempty and every `β_j ≠ 0`
for `j ∈ T`, there exists a unit vector `|φ⟩` attaining strictly positive equality in Lemma 4 with
both quadratic forms equal to `|T|² / B > 0` where `B = ∑_{j ∈ T} 1 / |β_j|²`. -/
theorem measuring_small_support_sharp {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (hT : T.Nonempty) (β : ι → ℂ) (hβ : ∀ j ∈ T, β j ≠ 0) :
    ∃ φ : EuclideanSpace ℂ ι, ‖φ‖ = 1 ∧
      0 < (star φ.ofLp ⬝ᵥ (pureState (∑ j ∈ T, β j • ket j) *ᵥ φ.ofLp)).re ∧
      star φ.ofLp ⬝ᵥ (pureState (∑ j ∈ T, β j • ket j) *ᵥ φ.ofLp) =
        star φ.ofLp ⬝ᵥ
          (((#T : ℂ) • ∑ j ∈ T, (‖β j‖ ^ 2 : ℂ) • pureState (ket j)) *ᵥ φ.ofLp) ∧
      star φ.ofLp ⬝ᵥ (pureState (∑ j ∈ T, β j • ket j) *ᵥ φ.ofLp) =
        (((#T : ℝ) ^ 2 / ∑ j ∈ T, (‖β j‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
  let B : ℝ := ∑ j ∈ T, (‖β j‖ ^ 2)⁻¹
  have hB_pos : 0 < B := by
    obtain ⟨j₀, hj₀⟩ := hT
    have h0 : 0 < (‖β j₀‖ ^ 2)⁻¹ := by
      have : 0 < ‖β j₀‖ := norm_pos_iff.mpr (hβ j₀ hj₀)
      positivity
    dsimp only [B]
    exact lt_of_lt_of_le h0
      (Finset.single_le_sum (f := fun j ↦ (‖β j‖ ^ 2)⁻¹) (fun j _ ↦ by positivity) hj₀)
  let φ : EuclideanSpace ℂ ι :=
    ((Real.sqrt B)⁻¹ : ℂ) • ∑ j ∈ T, (star (β j))⁻¹ • ket j
  have hφ_apply : ∀ j : ι,
      φ.ofLp j = if j ∈ T then ((Real.sqrt B)⁻¹ : ℂ) * (star (β j))⁻¹ else 0 := fun j ↦ by
    simp only [φ, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply, ket_apply,
      smul_eq_mul]
    by_cases hj : j ∈ T
    · simp only [hj, ↓reduceIte]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        simp [Ne.symm hkj]
      · intro h
        exact absurd hj h
    · simp only [hj, ↓reduceIte]
      have h0 : (∑ k ∈ T, (star (β k))⁻¹ * if j = k then (1 : ℂ) else 0) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hne : j ≠ k := fun h ↦ hj (h ▸ hk)
          simp [hne]
      rw [h0, mul_zero]
  have hφ_norm : ‖φ‖ = 1 := by
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp ?_
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ j : ι,
        ‖φ.ofLp j‖ ^ 2 = if j ∈ T then B⁻¹ * (‖β j‖ ^ 2)⁻¹ else 0 := fun j ↦ by
      rw [hφ_apply]
      split_ifs
      · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), norm_inv, norm_star, mul_pow, inv_pow, inv_pow,
          Real.sq_sqrt hB_pos.le]
      · simp
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hB_pos.ne'
  have hquad : ∀ u : EuclideanSpace ℂ ι,
      star φ.ofLp ⬝ᵥ (pureState u *ᵥ φ.ofLp) = ((‖inner ℂ φ u‖ ^ 2 : ℝ) : ℂ) := fun u ↦ by
    have h1 : star φ.ofLp ⬝ᵥ (pureState u *ᵥ φ.ofLp) = inner ℂ φ u * star (inner ℂ φ u) := by
      simp only [dotProduct, mulVec, pureState_apply, EuclideanSpace.inner_eq_star_dotProduct,
        Pi.star_apply, star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      ring
    rw [h1, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hinner_ket : ∀ j ∈ T, inner ℂ φ (ket j) = ((Real.sqrt B)⁻¹ : ℂ) * (β j)⁻¹ := fun j hj ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    rw [Finset.sum_eq_single j]
    · simp only [Pi.star_apply, hφ_apply j, hj, ↓reduceIte, ket_apply, one_mul, star_mul',
        star_inv₀, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
    · intro k _ hkj
      simp [ket_apply, hkj]
    · intro h
      exact absurd (Finset.mem_univ j) h
  have hinner_psi :
      inner ℂ φ (∑ j ∈ T, β j • ket j) = ((#T : ℝ) / Real.sqrt B : ℂ) := by
    rw [inner_sum]
    have hterm : ∀ j ∈ T, inner ℂ φ (β j • ket j) = ((Real.sqrt B)⁻¹ : ℂ) := fun j hj ↦ by
      rw [inner_smul_right, hinner_ket j hj, mul_left_comm, mul_inv_cancel₀ (hβ j hj), mul_one]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    push_cast
    rfl
  have hlhs_val :
      star φ.ofLp ⬝ᵥ (pureState (∑ j ∈ T, β j • ket j) *ᵥ φ.ofLp) =
        (((#T : ℝ) ^ 2 / B : ℝ) : ℂ) := by
    rw [hquad, hinner_psi]
    have hnorm_lhs : ‖((#T : ℝ) / Real.sqrt B : ℂ)‖ ^ 2 = (#T : ℝ) ^ 2 / B := by
      rw [← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
        Real.sq_sqrt hB_pos.le]
    rw [hnorm_lhs]
  have hrhs_val :
      star φ.ofLp ⬝ᵥ
          (((#T : ℂ) • ∑ j ∈ T, (‖β j‖ ^ 2 : ℂ) • pureState (ket j)) *ᵥ φ.ofLp) =
        (((#T : ℝ) ^ 2 / B : ℝ) : ℂ) := by
    simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec, dotProduct_sum,
      hquad]
    have hrhs_term : ∀ j ∈ T,
        (‖β j‖ ^ 2 : ℂ) * ((‖inner ℂ φ (ket j)‖ ^ 2 : ℝ) : ℂ) = ((B⁻¹ : ℝ) : ℂ) := fun j hj ↦ by
      rw [hinner_ket j hj, norm_mul, norm_inv, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, inv_pow, Real.sq_sqrt hB_pos.le]
      have hbn : ‖β j‖ ≠ 0 := norm_ne_zero_iff.mpr (hβ j hj)
      have hreal : ‖β j‖ ^ 2 * (B⁻¹ * (‖β j‖ ^ 2)⁻¹) = B⁻¹ := by
        field_simp [hbn]
      have hcast :
          ((‖β j‖ ^ 2 * (B⁻¹ * (‖β j‖ ^ 2)⁻¹) : ℝ) : ℂ) = ((B⁻¹ : ℝ) : ℂ) :=
        congrArg ((↑) : ℝ → ℂ) hreal
      simpa only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv] using hcast
    rw [Finset.sum_congr rfl hrhs_term, Finset.sum_const, nsmul_eq_mul]
    push_cast
    field_simp [hB_pos.ne']
  have hpos : 0 < (star φ.ofLp ⬝ᵥ (pureState (∑ j ∈ T, β j • ket j) *ᵥ φ.ofLp)).re := by
    rw [hlhs_val, Complex.ofReal_re]
    have hcard_pos : (0 : ℝ) < (#T : ℝ) := Nat.cast_pos.mpr hT.card_pos
    positivity
  exact ⟨φ, hφ_norm, hpos, hlhs_val.trans hrhs_val.symm, hlhs_val⟩

/-- **Optimality of the prefactor `|T|` in Lemma 4 (`main.tex:355-356`)**: whenever `T` is
nonempty and every `β_j ≠ 0` for `j ∈ T`, no real constant `c < |T|` can satisfy
`|ψ⟩⟨ψ| ≤ c ∑_{j ∈ T} |β_j|² |j⟩⟨j|`. -/
theorem measuring_small_support_optimal {ι : Type*} [Finite ι] [DecidableEq ι] (T : Finset ι)
    (hT : T.Nonempty) (β : ι → ℂ) (hβ : ∀ j ∈ T, β j ≠ 0) {c : ℝ}
    (hc : pureState (∑ j ∈ T, β j • ket j) ≤
      (c : ℂ) • ∑ j ∈ T, (‖β j‖ ^ 2 : ℂ) • pureState (ket j)) :
    (#T : ℝ) ≤ c := by
  let := Fintype.ofFinite ι
  obtain ⟨φ, _, hpos, heq, _⟩ := measuring_small_support_sharp T hT β hβ
  let S : Matrix ι ι ℂ := ∑ j ∈ T, (‖β j‖ ^ 2 : ℂ) • pureState (ket j)
  let q : ℝ := (star φ.ofLp ⬝ᵥ (S *ᵥ φ.ofLp)).re
  have heq_re :
      (star φ.ofLp ⬝ᵥ (pureState (∑ j ∈ T, β j • ket j) *ᵥ φ.ofLp)).re = (#T : ℝ) * q := by
    rw [heq]
    simp [S, q, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hq_pos : 0 < q := by
    have hcard_nonneg : (0 : ℝ) ≤ (#T : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hdiff_psd : ((c : ℂ) • S - pureState (∑ j ∈ T, β j • ket j)).PosSemidef :=
    Matrix.le_iff.mp hc
  have hnonneg :
      0 ≤ (star φ.ofLp ⬝ᵥ (((c : ℂ) • S - pureState (∑ j ∈ T, β j • ket j)) *ᵥ φ.ofLp)).re :=
    (hdiff_psd.dotProduct_mulVec_nonneg φ.ofLp).1
  have hle : (#T : ℝ) * q ≤ c * q := by
    simp only [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      at hnonneg
    linarith
  exact le_of_mul_le_mul_right hle hq_pos

/-! ### Theorem 5 (`th:bound1`): general phase estimation bound -/

/-- Two-term special case of Lemma 4 without normalization denominators:
`|u + v⟩⟨u + v| ≤ 2 |u⟩⟨u| + 2 |v⟩⟨v|`. -/
private theorem pureState_add_le {ι : Type*} [Finite ι] (u v : EuclideanSpace ℂ ι) :
    pureState (u + v) ≤ (2 : ℂ) • pureState u + (2 : ℂ) • pureState v := by
  have h := measuring_small_support_general (Finset.univ : Finset Bool)
    (fun b ↦ bif b then u else v) (fun _ ↦ 1)
  simpa [Fintype.sum_bool, smul_add] using h

/-- **Equation (5) (`eq:errmorethannbits`, `main.tex:387`)**: for any window `S = goodWindow n K θ`,
the randomized phase-estimation probability of landing outside `S` is at most
`2 |S| η + 2 (1 - |S| η) ∑_{k ∉ S} |α_k|²`. -/
theorem bound_general_window (n K : ℕ) (C : QuantumChannel (ZMod (2 ^ n)) (ZMod (2 ^ n)))
    {η : ℝ} (hη : avgInfidelity n C ≤ η) (θ : ℝ) :
    let S := goodWindow n K θ
    let tailProb := ∑ k ∈ Sᶜ, ‖fourierAmp n θ k‖ ^ 2
    ((randomizedPhaseEstPMF n C θ).toOuterMeasure (Sᶜ : Set (ZMod (2 ^ n)))).toReal ≤
      2 * (#S : ℝ) * η + 2 * (1 - (#S : ℝ) * η) * tailProb := by
  intro S tailProb
  rw [← Finset.coe_compl, randomizedPhaseEstPMF_finset_toReal]
  have hper_l : ∀ l : ZMod (2 ^ n),
      (basisProjector (Sᶜ.image (· + l)) *
          C (pureState (phaseState n (θ + (l.val : ℝ) / (2 ^ n : ℕ))))).trace.re ≤
        2 * (#S : ℝ) *
            (∑ k ∈ S, ‖fourierAmp n θ k‖ ^ 2 * pointwiseInfidelity n C (k + l)) +
          2 * tailProb := by
    intro l
    let ψS : EuclideanSpace ℂ (ZMod (2 ^ n)) :=
      ∑ k ∈ S, fourierAmp n θ k • fourierBasis n (k + l)
    let ψR : EuclideanSpace ℂ (ZMod (2 ^ n)) :=
      ∑ k ∈ Sᶜ, fourierAmp n θ k • fourierBasis n (k + l)
    have hdecomp : phaseState n (θ + (l.val : ℝ) / (2 ^ n : ℕ)) = ψS + ψR := by
      rw [phaseState_add_eq_sum_fourierBasis n θ l (fourierAmp n θ)
        (phaseState_eq_sum_fourierBasis n θ)]
      exact (Finset.sum_add_sum_compl S _).symm
    let Pbad : Matrix (ZMod (2 ^ n)) (ZMod (2 ^ n)) ℂ := basisProjector (Sᶜ.image (· + l))
    have hPbad_psd : Pbad.PosSemidef := posSemidef_basisProjector _
    have hPbad_le1 : Pbad ≤ (1 : Matrix (ZMod (2 ^ n)) (ZMod (2 ^ n)) ℂ) :=
      basisProjector_le_one _
    -- Step 1: apply the 2-term PSD inequality `|ψS + ψR⟩⟨ψS + ψR| ≤ 2 |ψS⟩⟨ψS| + 2 |ψR⟩⟨ψR|`.
    have hstep1 :
        (Pbad * C (pureState (phaseState n (θ + (l.val : ℝ) / (2 ^ n : ℕ))))).trace.re ≤
          2 * (Pbad * C (pureState ψS)).trace.re + 2 * (Pbad * C (pureState ψR)).trace.re := by
      have h1 := C.re_trace_mul_le hPbad_psd (hdecomp ▸ pureState_add_le ψS ψR)
      rw [map_add, map_smul, map_smul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Complex.add_re] at h1
      simpa only [smul_eq_mul, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
        sub_zero] using h1
    -- Step 2: apply Lemma 4 to `ψS` on the Fourier basis `{|(k+l)̂⟩}_{k ∈ S}`.
    have hstep2 :
        (Pbad * C (pureState ψS)).trace.re ≤
          (#S : ℝ) * ∑ k ∈ S, ‖fourierAmp n θ k‖ ^ 2 * pointwiseInfidelity n C (k + l) := by
      have hlem := measuring_small_support_general S (fun k ↦ fourierBasis n (k + l))
        (fourierAmp n θ)
      have h2 := C.re_trace_mul_le hPbad_psd hlem
      rw [map_smul, map_sum, Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_smul, Matrix.trace_sum,
        smul_eq_mul, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
        Complex.re_sum] at h2
      refine h2.trans ?_
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_) (Nat.cast_nonneg _)
      rw [map_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
        ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have hnotmem : k + l ∉ Sᶜ.image (· + l) := by
        simp only [Finset.mem_image, Finset.mem_compl]
        rintro ⟨k', hk', heq⟩
        exact hk' (add_right_cancel heq ▸ hk)
      have hle := re_trace_basisProjector_mul_le_one_sub hnotmem
        (C.map_isDensityMatrix (isDensityMatrix_pureState (norm_fourierBasis n (k + l))))
      rwa [← pointwiseInfidelity_eq_one_sub_densityProb] at hle
    -- Step 3: bound the rest term `Tr(P_bad C(|ψR⟩⟨ψR|)) ≤ Tr(|ψR⟩⟨ψR|) = ‖ψR‖² = tailProb`.
    have hstep3 : (Pbad * C (pureState ψR)).trace.re ≤ tailProb := by
      have h3 := C.re_trace_mul_le_trace hPbad_le1 (posSemidef_pureState ψR)
      have hnormR : (pureState ψR).trace.re = tailProb := by
        rw [trace_pureState, Complex.ofReal_re]
        have horth : Orthonormal ℂ (fun k : ZMod (2 ^ n) ↦ fourierBasis n (k + l)) := by
          rw [orthonormal_iff_ite]
          intro a b
          rw [orthonormal_iff_ite.mp (orthonormal_fourierBasis n) (a + l) (b + l)]
          simp
        rw [← @inner_self_eq_norm_sq ℂ, horth.inner_sum, map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [RCLike.conj_mul]
        norm_cast
      linarith
    linarith
  have hsum_main :
      ∑ k ∈ S, ‖fourierAmp n θ k‖ ^ 2 = 1 - tailProb := by
    have htot := sum_norm_sq_fourierAmp n θ
    rw [← Finset.sum_add_sum_compl S (fun k ↦ ‖fourierAmp n θ k‖ ^ 2)] at htot
    linarith
  have hNpos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.two_pow_pos n)
  calc ((2 ^ n : ℕ) : ℝ)⁻¹ *
          ∑ l : ZMod (2 ^ n),
            (basisProjector (Sᶜ.image (· + l)) *
              C (pureState (phaseState n (θ + (l.val : ℝ) / (2 ^ n : ℕ))))).trace.re
      ≤ ((2 ^ n : ℕ) : ℝ)⁻¹ *
          ∑ l : ZMod (2 ^ n),
            (2 * (#S : ℝ) *
                (∑ k ∈ S, ‖fourierAmp n θ k‖ ^ 2 * pointwiseInfidelity n C (k + l)) +
              2 * tailProb) := by
        gcongr with l _
        exact hper_l l
    _ = 2 * (#S : ℝ) *
            (∑ k ∈ S, ‖fourierAmp n θ k‖ ^ 2 *
              (((2 ^ n : ℕ) : ℝ)⁻¹ * ∑ l : ZMod (2 ^ n), pointwiseInfidelity n C (k + l))) +
          2 * tailProb := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
          ← Finset.mul_sum, Finset.sum_comm, mul_add]
        congr 1
        · rw [← mul_assoc, mul_comm (((2 ^ n : ℕ) : ℝ)⁻¹), mul_assoc, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Finset.mul_sum, mul_left_comm]
        · rw [← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]
    _ = 2 * (#S : ℝ) * ((∑ k ∈ S, ‖fourierAmp n θ k‖ ^ 2) * avgInfidelity n C) +
          2 * tailProb := by
        congr 2
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        congr 1
        rw [avgInfidelity_eq_avg_pointwise]
        congr 1
        exact Fintype.sum_equiv (Equiv.addLeft k) _ _ fun _ ↦ rfl
    _ ≤ 2 * (#S : ℝ) * ((∑ k ∈ S, ‖fourierAmp n θ k‖ ^ 2) * η) + 2 * tailProb := by
        have hSnonneg : 0 ≤ ∑ k ∈ S, ‖fourierAmp n θ k‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        gcongr
    _ = 2 * (#S : ℝ) * η + 2 * (1 - (#S : ℝ) * η) * tailProb := by
        rw [hsum_main]
        ring

/-- **Theorem 5 (`th:bound1`, `main.tex:394-402`)**: for any `n`-qubit channel `C` with average
infidelity `≤ η` w.r.t. `F_N⁻¹`, any phase `θ ∈ [0, 1)`, and any integer `K ≥ 2`, the probability
that randomized phase estimation outputs a residue `k` with `|θ - k / 2^n| > K / 2^n (mod 1)` is
at most `4 K η + (1 / 2 - K η) (1 / K + 1 / (K - 1))`. -/
theorem bound_general (n K : ℕ) (hK : 2 ≤ K)
    (C : QuantumChannel (ZMod (2 ^ n)) (ZMod (2 ^ n))) {η : ℝ} (hη : avgInfidelity n C ≤ η)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    ((randomizedPhaseEstPMF n C θ).toOuterMeasure
      {k | (K : ℝ) / (2 ^ n : ℕ) < circleDist θ ((k.val : ℝ) / (2 ^ n : ℕ))}).toReal ≤
        4 * (K : ℝ) * η + (1 / 2 - (K : ℝ) * η) * (1 / (K : ℝ) + 1 / ((K : ℝ) - 1)) := by
  have hη0 : 0 ≤ η := le_trans (avgInfidelity_nonneg n C) hη
  have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hinv_le : 1 / (K : ℝ) + 1 / ((K : ℝ) - 1) ≤ 3 / 2 := by
    have h1 : 1 / (K : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hK2
    have h2 : 1 / ((K : ℝ) - 1) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    linarith
  have hinv_pos : 0 < 1 / (K : ℝ) + 1 / ((K : ℝ) - 1) := by
    have hKpos : (0 : ℝ) < (K : ℝ) := by linarith
    have hK1pos : (0 : ℝ) < (K : ℝ) - 1 := by linarith
    positivity
  -- Case 1: `K * η ≥ 1 / 2`, where the RHS is already `≥ 2 > 1 ≥ Pr[...]`.
  by_cases hlarge : 1 / 2 ≤ (K : ℝ) * η
  · have hprob_le1 :
        ((randomizedPhaseEstPMF n C θ).toOuterMeasure
          {k | (K : ℝ) / (2 ^ n : ℕ) < circleDist θ ((k.val : ℝ) / (2 ^ n : ℕ))}).toReal ≤ 1 := by
      have hle := toOuterMeasure_le_one (randomizedPhaseEstPMF n C θ)
        {k | (K : ℝ) / (2 ^ n : ℕ) < circleDist θ ((k.val : ℝ) / (2 ^ n : ℕ))}
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rwa [ENNReal.ofReal_one])
    have hrhs_ge2 :
        2 ≤ 4 * (K : ℝ) * η + (1 / 2 - (K : ℝ) * η) * (1 / (K : ℝ) + 1 / ((K : ℝ) - 1)) := by
      nlinarith
    linarith
  -- Case 2: `K * η < 1 / 2`, so `1 - 2 K η > 0`.
  push Not at hlarge
  let S := goodWindow n K θ
  have hsub :
      {k : ZMod (2 ^ n) | (K : ℝ) / (2 ^ n : ℕ) < circleDist θ ((k.val : ℝ) / (2 ^ n : ℕ))} ⊆
        (Sᶜ : Set (ZMod (2 ^ n))) := by
    intro k hk
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Finset.mem_coe] at hk ⊢
    intro hkS
    exact not_lt_of_ge (circleDist_le_of_mem_goodWindow n K hθ0 hkS) hk
  have hmono :
      ((randomizedPhaseEstPMF n C θ).toOuterMeasure
          {k | (K : ℝ) / (2 ^ n : ℕ) < circleDist θ ((k.val : ℝ) / (2 ^ n : ℕ))}).toReal ≤
        ((randomizedPhaseEstPMF n C θ).toOuterMeasure (Sᶜ : Set (ZMod (2 ^ n)))).toReal :=
    ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (MeasureTheory.measure_mono hsub)
  -- Subcase 2a: `2^n ≤ 2 K`, so `S = univ` and the probability is `0`.
  by_cases hcov : 2 ^ n ≤ 2 * K
  · have hSc : Sᶜ = ∅ := by
      dsimp only [S]
      rw [goodWindow_eq_univ_of_le n K θ hcov, compl_univ]
    have hzero :
        ((randomizedPhaseEstPMF n C θ).toOuterMeasure (Sᶜ : Set (ZMod (2 ^ n)))).toReal = 0 := by
      rw [← Finset.coe_compl, hSc, Finset.coe_empty, MeasureTheory.measure_empty,
        ENNReal.toReal_zero]
    have hrhs_nonneg :
        0 ≤ 4 * (K : ℝ) * η + (1 / 2 - (K : ℝ) * η) * (1 / (K : ℝ) + 1 / ((K : ℝ) - 1)) := by
      nlinarith
    linarith
  -- Subcase 2b: `2 K < 2^n`, so `#S = 2 K` and we apply `bound_general_window` + `fewQFTstates`.
  push Not at hcov
  have hcard : (#S : ℝ) = 2 * (K : ℝ) := by
    exact_mod_cast card_goodWindow_of_le n K θ hcov.le
  have hwin := bound_general_window n K C hη θ
  dsimp only at hwin
  change ((randomizedPhaseEstPMF n C θ).toOuterMeasure (Sᶜ : Set (ZMod (2 ^ n)))).toReal ≤
      2 * (#S : ℝ) * η + 2 * (1 - (#S : ℝ) * η) * ∑ k ∈ Sᶜ, ‖fourierAmp n θ k‖ ^ 2 at hwin
  have htail := fewQFTstates n K hK hθ0 hθ1 (fourierAmp n θ) (phaseState_eq_sum_fourierBasis n θ)
  rw [hcard] at hwin
  have hcoeff : 0 ≤ 2 * (1 - 2 * (K : ℝ) * η) := by linarith
  have hstep :
      2 * (2 * (K : ℝ)) * η +
          2 * (1 - 2 * (K : ℝ) * η) * (∑ k ∈ Sᶜ, ‖fourierAmp n θ k‖ ^ 2) ≤
        2 * (2 * (K : ℝ)) * η +
          2 * (1 - 2 * (K : ℝ) * η) * ((1 / 4 : ℝ) * (1 / (K : ℝ) + 1 / ((K : ℝ) - 1))) := by
    gcongr
  have hring :
      2 * (2 * (K : ℝ)) * η +
          2 * (1 - 2 * (K : ℝ) * η) * ((1 / 4 : ℝ) * (1 / (K : ℝ) + 1 / ((K : ℝ) - 1))) =
        4 * (K : ℝ) * η + (1 / 2 - (K : ℝ) * η) * (1 / (K : ℝ) + 1 / ((K : ℝ) - 1)) := by
    ring
  linarith

/-- **Numerical instantiation of Theorem 5 (`main.tex:404`)**: for `K = 4` and `η ≤ 0.015`, the
bad-outcome probability is strictly less than `0.497` (so the good-outcome probability exceeds
`0.503`). -/
theorem bound_general_K4_example (n : ℕ)
    (C : QuantumChannel (ZMod (2 ^ n)) (ZMod (2 ^ n))) {η : ℝ}
    (hη : avgInfidelity n C ≤ η) (hη_small : η ≤ 0.015)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    ((randomizedPhaseEstPMF n C θ).toOuterMeasure
      {k | (4 : ℝ) / (2 ^ n : ℕ) < circleDist θ ((k.val : ℝ) / (2 ^ n : ℕ))}).toReal < 0.497 := by
  have h := bound_general n 4 (by norm_num) C hη hθ0 hθ1
  have hnum :
      4 * ((4 : ℕ) : ℝ) * η +
          (1 / 2 - ((4 : ℕ) : ℝ) * η) * (1 / ((4 : ℕ) : ℝ) + 1 / (((4 : ℕ) : ℝ) - 1)) < 0.497 := by
    push_cast
    linarith
  exact lt_of_le_of_lt h hnum

end Papers.arxiv_2109_10215
