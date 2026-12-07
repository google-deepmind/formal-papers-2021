module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Michał Białończyk, Fernando Javier Gómez-Ruiz, Adolfo del Campo,
"Uhlmann Fidelity and Fidelity Susceptibility for Integrable Spin Chains at Finite
Temperature: Exact Results", arXiv:2105.05055 (v2), https://arxiv.org/abs/2105.05055,
New J. Phys. 23, 093033 (2021), https://doi.org/10.1088/1367-2630/ac23f0.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2105_05055.GroundOverlap

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.FieldTheory.KummerExtension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Ising Symmetry-Breaking Gap, Ferromagnetic Exponential Decay, and Dynamical Gap Asymptotics

This module formalizes the global nonnegativity and strict off-zero positivity of the
transverse-field Ising symmetry-breaking gap $\Delta(g) = E_0^-(1, g) - E_0^+(1, g)$, its
exponential vanishing in the ferromagnetic phase $|g| < 1$, the critical asymptotic
$N \Delta(1) \to \pi / 2$ for even chain length $N = 2m$, and the comparison with the
positive-parity dynamical excitation gap from Section 2 (``,
``, ``) and Section 5.1
(``) of Białończyk, Gómez-Ruiz, and del Campo, *Uhlmann Fidelity and Fidelity
Susceptibility for Integrable Spin Chains at Finite Temperature: Exact Results*,
New J. Phys. 23, 093033 (2021) (`arXiv:2105.05055v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2105_05055.isingSymmetryGap_zero`,
  `Papers.arxiv_2105_05055.isingSymmetryGap_pos_of_ne_zero`,
  `Papers.arxiv_2105_05055.isingSymmetryGap_nonneg`,
  `Papers.arxiv_2105_05055.posGroundEnergy_le_negGroundEnergy`,
  `Papers.arxiv_2105_05055.isingSymmetryGap_eq_zero_iff`: vanishing of $\Delta(0) = 0$, strict
  positivity $\Delta(g) > 0$ for all $g \ne 0$ and $m \ge 1$, global nonnegativity
  $\Delta(g) \ge 0$, ground-state sector ordering $E_0^+(1, g) \le E_0^-(1, g)$, and
  characterization $\Delta(g) = 0 \iff g = 0$.
* `Papers.arxiv_2105_05055.isingSymmetryGap_le_of_abs_lt_one`,
  `Papers.arxiv_2105_05055.isBigO_isingSymmetryGap_of_abs_lt_one`,
  `Papers.arxiv_2105_05055.tendsto_isingSymmetryGap_zero_of_abs_lt_one`: explicit geometric bound
  $\Delta(g) \le 32 m |g|^{2m} / (1 - g^2)$ for $|g| < 1$, $O(m |g|^{2m})$ asymptotics, and
  exponential decay $\lim_{m \to \infty} \Delta(g) = 0$ in the ferromagnetic phase.
* `Papers.arxiv_2105_05055.tendsto_two_mul_mul_isingSymmetryGap_one`,
  `Papers.arxiv_2105_05055.tendsto_two_mul_mul_isingDynamicalGap_one`,
  `Papers.arxiv_2105_05055.tendsto_isingDynamicalGap_div_isingSymmetryGap_one`,
  `Papers.arxiv_2105_05055.isingDynamicalGap_le_pi_div`,
  `Papers.arxiv_2105_05055.isingDynamicalGap_lt_four_pi_div`: critical scaling
  $(2m)\Delta(1) \to \pi / 2$ and exact single-mode scaling $(2m)\,\mathrm{gap}(1) \to \pi$ with
  ratio $\mathrm{gap}(1) / \Delta(1) = 2 \cos^2(\pi / (8m)) \to 2$ and finite-$N$ bounds.
* `Papers.arxiv_2105_05055.isingPosExcitationGap`,
  `Papers.arxiv_2105_05055.isingPosFirstExcitedVec`,
  `Papers.arxiv_2105_05055.xyPosSectorHamiltonian_mulVec_isingPosFirstExcitedVec`,
  `Papers.arxiv_2105_05055.tendsto_two_mul_mul_isingPosExcitationGap_one`,
  `Papers.arxiv_2105_05055.tendsto_isingPosExcitationGap_div_isingSymmetryGap_one`,
  `Papers.arxiv_2105_05055.tendsto_isingSymmetryGap_div_isingPosExcitationGap_zero_of_abs_lt_one`:
  the physical two-quasiparticle positive-parity excitation gap $E_1^+(g) - E_0^+(g) =
  4\,\mathrm{gap}(g)$, its unit positive-parity eigenvector witness orthogonal to the ground state,
  repaired critical asymptotics $(2m)(E_1^+(1) - E_0^+(1)) \to 4\pi$ and ratio $\to 8$, and
  negligibility $\Delta(g) / (E_1^+(g) - E_0^+(g)) \to 0$ for $|g| < 1$.

## Source correspondence

* Section 2 (``, ``,
  ``): `isingSymmetryGap_zero`,
  `isingSymmetryGap_pos_of_ne_zero`, `isingSymmetryGap_nonneg`,
  `posGroundEnergy_le_negGroundEnergy`, `isingSymmetryGap_eq_zero_iff`,
  `isingSymmetryGap_le_of_abs_lt_one`, `isBigO_isingSymmetryGap_of_abs_lt_one`,
  `tendsto_isingSymmetryGap_zero_of_abs_lt_one`, `tendsto_two_mul_mul_isingSymmetryGap_one`,
  `tendsto_two_mul_mul_isingDynamicalGap_one`,
  `isingDynamicalGap_div_isingSymmetryGap_one_eq`,
  `tendsto_isingDynamicalGap_div_isingSymmetryGap_one`, `isingDynamicalGap_lt_pi_div`,
  `isingDynamicalGap_le_pi_div`, `isingDynamicalGap_lt_four_pi_div`, `isingPosExcitationGap`,
  `isingPosFirstExcitedVec`, `xyPosSectorHamiltonian_mulVec_isingPosFirstExcitedVec`,
  `tendsto_two_mul_mul_isingPosExcitationGap_one`,
  `tendsto_isingPosExcitationGap_div_isingSymmetryGap_one`.
* Section 2 & Section 5.1 (``): `tendsto_isingDynamicalGap`,
  `tendsto_isingPosExcitationGap`,
  `tendsto_isingSymmetryGap_div_isingDynamicalGap_zero_of_abs_lt_one`,
  `tendsto_isingSymmetryGap_div_isingPosExcitationGap_zero_of_abs_lt_one`.

## Formalization Notes

* In Section 2, the positive-parity dynamical gap is written as the single-quasiparticle formula
  $\mathrm{gap}(g) = \sqrt{g^2 - 2g \cos(\pi / N) + 1} = \epsilon_{\pi / N}(1, g)$, followed by the
  critical asymptotic $\mathrm{gap}(g = 1) \approx 4\pi / N$ and the statement that this gap is
  approximately eight times larger than $\Delta(1) \approx \pi / (2N)$. Literally,
  $\mathrm{gap}(1) = 2 \sin(\pi / (2N)) \sim \pi / N$ (`tendsto_two_mul_mul_isingDynamicalGap_one`,
  `isingDynamicalGap_lt_four_pi_div`), giving ratio $\mathrm{gap}(1) / \Delta(1) \to 2$
  (`tendsto_isingDynamicalGap_div_isingSymmetryGap_one`). In the positive-parity Hamiltonian
  $H^+(1, g) = \sum_{k \in \mathbf{k}^+} 2\epsilon_k (\gamma_k^\dagger \gamma_k +
  \gamma_{-k}^\dagger \gamma_{-k} - 1)$, parity preservation requires exciting the lowest pair
  $\gamma_{\pi / N}^\dagger \gamma_{-\pi / N}^\dagger$, whose actual excitation energy is
  $E_1^+(g) - E_0^+(g) = 4 \epsilon_{\pi / N}(1, g) = 4\,\mathrm{gap}(g)$ (`isingPosExcitationGap`,
  `xyPosSectorHamiltonian_mulVec_isingPosFirstExcitedVec`), which satisfies the stated $4\pi / N$
  asymptotic and ratio $8$ (`tendsto_two_mul_mul_isingPosExcitationGap_one`,
  `tendsto_isingPosExcitationGap_div_isingSymmetryGap_one`).
-/

public section
noncomputable section

open Filter Set
open scoped Asymptotics ComplexOrder InnerProductSpace Matrix Topology

namespace Papers.arxiv_2105_05055

/-! ### 1. Polynomial Logarithmic Derivatives and Integral Representation -/

section IntegralRepresentation

private theorem finset_prod_linear_logDeriv_first {ι : Type*} (s : Finset ι) (r : ι → ℂ) {z : ℂ}
    (hz : ∀ i ∈ s, z ≠ r i) :
    let P : Polynomial ℂ := ∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))
    P.eval z ≠ 0 ∧ P.derivative.eval z / P.eval z = ∑ i ∈ s, 1 / (z - r i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨hPs_ne, hPs_d1⟩ := ih (fun i hi ↦ hz i (Finset.mem_insert_of_mem hi))
    set Ps : Polynomial ℂ := ∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))
    set P : Polynomial ℂ := ∏ i ∈ insert a s, (Polynomial.X - Polynomial.C (r i))
    have hP_eq : P = (Polynomial.X - Polynomial.C (r a)) * Ps := Finset.prod_insert ha
    have hza : z - r a ≠ 0 := sub_ne_zero.mpr (hz a (Finset.mem_insert_self a s))
    have hPe : P.eval z = (z - r a) * Ps.eval z := by simp [hP_eq]
    have hd1 : P.derivative = Ps + (Polynomial.X - Polynomial.C (r a)) * Ps.derivative := by
      rw [hP_eq, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, one_mul]
    refine ⟨by rw [hPe]; exact mul_ne_zero hza hPs_ne, ?_⟩
    rw [Finset.sum_insert ha, ← hPs_d1, hPe, hd1]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    field_simp [hza, hPs_ne]

private theorem pos_poly_factorization {m : ℕ} (hm : 0 < m) :
    (Polynomial.X ^ (2 * m) + 1 : Polynomial ℂ) = ∏ j : Fin m,
      ((Polynomial.X - Polynomial.C (Complex.exp (Complex.I * (posMomentum m j : ℂ)))) *
        (Polynomial.X -
          Polynomial.C (Complex.exp (-Complex.I * (posMomentum m j : ℂ))))) := by
  have hm2 : 0 < 2 * m := by omega
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (2 * m : ℕ))
  let α : ℂ := Complex.exp (Real.pi * Complex.I / (2 * m : ℕ))
  have hm_ne : ((2 * m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm2.ne'
  have hm_c : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hα : α ^ (2 * m) = (-1 : ℂ) := by
    dsimp only [α]; rw [← Complex.exp_nat_mul]
    rw [show ((2 * m : ℕ) : ℂ) * (Real.pi * Complex.I / (2 * m : ℕ)) = Real.pi * Complex.I by
      field_simp [hm_ne], Complex.exp_pi_mul_I]
  have hprod := X_pow_sub_C_eq_prod (Complex.isPrimitiveRoot_exp (2 * m) hm2.ne') hm2 hα
  rw [map_neg, map_one, sub_neg_eq_add] at hprod; rw [hprod]
  have hsplit : Finset.range (2 * m) = Finset.range m ∪ Finset.Ico m (2 * m) := by
    ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range m) (Finset.Ico m (2 * m)) :=
    Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
  have hIco : (∏ i ∈ Finset.Ico m (2 * m), (Polynomial.X - Polynomial.C (ζ ^ i * α))) =
      ∏ j ∈ Finset.range m, (Polynomial.X - Polynomial.C (ζ ^ (2 * m - 1 - j) * α)) :=
    Finset.prod_bij (fun i _ ↦ 2 * m - 1 - i)
      (fun i hi ↦ Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hi; omega))
      (fun i₁ hi₁ i₂ hi₂ heq ↦ by rw [Finset.mem_Ico] at hi₁ hi₂; omega)
      (fun j hj ↦ ⟨2 * m - 1 - j, Finset.mem_Ico.mpr
        ⟨by rw [Finset.mem_range] at hj; omega, by rw [Finset.mem_range] at hj; omega⟩,
        by rw [Finset.mem_range] at hj; omega⟩)
      (fun i hi ↦ by
        rw [Finset.mem_Ico] at hi; rw [show 2 * m - 1 - (2 * m - 1 - i) = i by omega])
  rw [hsplit, Finset.prod_union hdisj, hIco, ← Finset.prod_mul_distrib,
    ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hr1 : ζ ^ (j : ℕ) * α = Complex.exp (Complex.I * (posMomentum m j : ℂ)) := by
    dsimp only [ζ, α]; rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1
    rw [posMomentum_def]; push_cast; field_simp [hm_ne]
  have hr2 :
      ζ ^ (2 * m - 1 - (j : ℕ)) * α = Complex.exp (-Complex.I * (posMomentum m j : ℂ)) := by
    dsimp only [ζ, α]; rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    have hcast : ((2 * m - 1 - (j : ℕ) : ℕ) : ℂ) = 2 * (m : ℂ) - 1 - (j : ℂ) := by
      have hj_lt : (j : ℕ) ≤ 2 * m - 1 := by have := j.isLt; omega
      rw [Nat.cast_sub hj_lt, Nat.cast_sub (by omega : 1 ≤ 2 * m)]; push_cast; ring
    rw [show ((2 * m - 1 - (j : ℕ) : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (2 * m : ℕ)) +
          Real.pi * Complex.I / (2 * m : ℕ) =
        2 * Real.pi * Complex.I + (-Complex.I * (posMomentum m j : ℂ)) by
      rw [hcast, posMomentum_def]; push_cast; field_simp [hm_ne, hm_c]; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
  rw [hr1, hr2]

private theorem neg_poly_factorization {m : ℕ} (hm : 0 < m) :
    (Polynomial.X ^ (2 * m) - 1 : Polynomial ℂ) = (Polynomial.X - 1) * (Polynomial.X + 1) *
      ∏ j : Fin (m - 1),
        ((Polynomial.X - Polynomial.C (Complex.exp (Complex.I * (negMomentum m j : ℂ)))) *
          (Polynomial.X -
            Polynomial.C (Complex.exp (-Complex.I * (negMomentum m j : ℂ))))) := by
  have hm2 : 0 < 2 * m := by omega
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (2 * m : ℕ))
  have hm_ne : ((2 * m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm2.ne'
  have hm_c : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hprod := X_pow_sub_C_eq_prod (Complex.isPrimitiveRoot_exp (2 * m) hm2.ne') hm2 (one_pow _)
  simp only [map_one, mul_one] at hprod; rw [hprod]
  have h0m : (∏ i ∈ Finset.range (2 * m), (Polynomial.X - Polynomial.C (ζ ^ i))) =
      (Polynomial.X - Polynomial.C (ζ ^ 0)) * (Polynomial.X - Polynomial.C (ζ ^ m)) *
        ((∏ i ∈ Finset.range (m - 1), (Polynomial.X - Polynomial.C (ζ ^ (i + 1)))) *
          (∏ i ∈ Finset.range (m - 1), (Polynomial.X - Polynomial.C (ζ ^ (2 * m - 1 - i))))) := by
    have hr1 : (∏ i ∈ Finset.range (2 * m), (Polynomial.X - Polynomial.C (ζ ^ i))) =
        (∏ i ∈ Finset.range (m + 1), (Polynomial.X - Polynomial.C (ζ ^ i))) *
          ∏ i ∈ Finset.range (m - 1), (Polynomial.X - Polynomial.C (ζ ^ (m + 1 + i))) := by
      conv_lhs => rw [show 2 * m = (m + 1) + (m - 1) by omega, Finset.prod_range_add]
    rw [hr1, Finset.prod_range_succ]
    have hr2 : (∏ i ∈ Finset.range m, (Polynomial.X - Polynomial.C (ζ ^ i))) =
        (Polynomial.X - Polynomial.C (ζ ^ 0)) *
          ∏ i ∈ Finset.range (m - 1), (Polynomial.X - Polynomial.C (ζ ^ (i + 1))) := by
      conv_lhs => rw [show m = 1 + (m - 1) by omega, Finset.prod_range_add, Finset.prod_range_one]
      exact congrArg (_ * ·) (Finset.prod_congr rfl fun i _ ↦ by rw [add_comm 1 i])
    have hr3 : (∏ i ∈ Finset.range (m - 1), (Polynomial.X - Polynomial.C (ζ ^ (m + 1 + i)))) =
        ∏ i ∈ Finset.range (m - 1), (Polynomial.X - Polynomial.C (ζ ^ (2 * m - 1 - i))) :=
      Finset.prod_bij (fun i _ ↦ m - 2 - i)
        (fun i hi ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at hi; omega))
        (fun i₁ hi₁ i₂ hi₂ heq ↦ by rw [Finset.mem_range] at hi₁ hi₂; omega)
        (fun j hj ↦ ⟨m - 2 - j, Finset.mem_range.mpr (by rw [Finset.mem_range] at hj; omega),
          by rw [Finset.mem_range] at hj; omega⟩)
        (fun i hi ↦ by rw [Finset.mem_range] at hi; congr 3; omega)
    rw [hr2, hr3]; ring
  have hzm : ζ ^ m = -1 := by
    dsimp only [ζ]; rw [← Complex.exp_nat_mul]
    rw [show (m : ℂ) * (2 * Real.pi * Complex.I / (2 * m : ℕ)) = Real.pi * Complex.I by
      push_cast; field_simp [hm_ne], Complex.exp_pi_mul_I]
  rw [h0m, pow_zero, hzm, map_one, map_neg, map_one, sub_neg_eq_add, mul_assoc, mul_assoc]
  congr 2; rw [← Finset.prod_mul_distrib, ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hr1 : ζ ^ ((j : ℕ) + 1) = Complex.exp (Complex.I * (negMomentum m j : ℂ)) := by
    dsimp only [ζ]; rw [← Complex.exp_nat_mul]; congr 1
    rw [negMomentum_def]; push_cast; field_simp [hm_ne]
  have hr2 :
      ζ ^ (2 * m - 1 - (j : ℕ)) = Complex.exp (-Complex.I * (negMomentum m j : ℂ)) := by
    dsimp only [ζ]; rw [← Complex.exp_nat_mul]
    have hj_lt : (j : ℕ) < m - 1 := j.isLt
    have hcast : ((2 * m - 1 - (j : ℕ) : ℕ) : ℂ) = 2 * (m : ℂ) - 1 - (j : ℂ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega : 1 ≤ 2 * m)]; push_cast; ring
    rw [show ((2 * m - 1 - (j : ℕ) : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (2 * m : ℕ)) =
        2 * Real.pi * Complex.I + (-Complex.I * (negMomentum m j : ℂ)) by
      rw [hcast, negMomentum_def]; push_cast; field_simp [hm_ne, hm_c]; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
  rw [hr1, hr2]

private lemma poisson_pair_identity {R : ℝ} (hR : 1 < R) (θ : ℝ) :
    let a : ℂ := Complex.exp (Complex.I * (θ : ℂ))
    let b : ℂ := Complex.exp (-Complex.I * (θ : ℂ))
    (R : ℂ) ≠ a ∧ (R : ℂ) ≠ b ∧ 0 < R ^ 2 + 1 - 2 * R * Real.cos θ ∧
      (R : ℂ) * (1 / ((R : ℂ) - a) + 1 / ((R : ℂ) - b)) - 1 =
        (((R ^ 2 - 1) / (R ^ 2 + 1 - 2 * R * Real.cos θ) : ℝ) : ℂ) := by
  intro a b
  set D : ℝ := R ^ 2 + 1 - 2 * R * Real.cos θ
  have hd_pos : 0 < D := by
    dsimp only [D]
    have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
    have hR0 : 0 < R := by linarith
    nlinarith [sq_pos_of_pos (sub_pos.mpr hR)]
  have ha_norm : ‖a‖ = 1 := by
    dsimp only [a]; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
  have hb_norm : ‖b‖ = 1 := by
    have harg : -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    dsimp only [b]; rw [harg]; exact Complex.norm_exp_ofReal_mul_I (-θ)
  have hRa : (R : ℂ) ≠ a := fun h ↦ by
    have hn := congrArg norm h
    rw [Complex.norm_of_nonneg (by linarith : 0 ≤ R), ha_norm] at hn; linarith
  have hRb : (R : ℂ) ≠ b := fun h ↦ by
    have hn := congrArg norm h
    rw [Complex.norm_of_nonneg (by linarith : 0 ≤ R), hb_norm] at hn; linarith
  have ha_val : a = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    dsimp only [a]; rw [mul_comm, Complex.exp_ofReal_mul_I]
  have hb_val : b = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    have harg : -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    dsimp only [b]; rw [harg, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]; push_cast; ring
  have hab_add : a + b = 2 * (Real.cos θ : ℂ) := by rw [ha_val, hb_val]; ring
  have hab_mul : a * b = 1 := by dsimp only [a, b]; rw [← Complex.exp_add]; simp
  have hD_c_eq : (D : ℂ) = (R : ℂ) ^ 2 + 1 - 2 * (R : ℂ) * (Real.cos θ : ℂ) := by
    dsimp only [D]
    simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_one,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hprod : ((R : ℂ) - a) * ((R : ℂ) - b) = (D : ℂ) := by
    rw [show ((R : ℂ) - a) * ((R : ℂ) - b) = (R : ℂ) ^ 2 - (a + b) * (R : ℂ) + a * b by ring,
      hab_add, hab_mul, hD_c_eq]
    ring
  have hRa_s : (R : ℂ) - a ≠ 0 := sub_ne_zero.mpr hRa
  have hRb_s : (R : ℂ) - b ≠ 0 := sub_ne_zero.mpr hRb
  have hd_c : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos.ne'
  have hrhs : (((R ^ 2 - 1) / D : ℝ) : ℂ) = ((R : ℂ) ^ 2 - 1) / (D : ℂ) := by
    rw [Complex.ofReal_div]; congr 1; simp
  refine ⟨hRa, hRb, hd_pos, ?_⟩
  rw [div_add_div _ _ hRa_s hRb_s, one_mul, mul_one, hprod,
    show (R : ℂ) - b + ((R : ℂ) - a) = 2 * (R : ℂ) - (a + b) by ring, hab_add, hrhs]
  field_simp [hd_c]
  rw [hD_c_eq]; ring

private theorem poisson_pos_sum {m : ℕ} (hm : 0 < m) {R : ℝ} (hR : 1 < R) :
    (∑ j : Fin m, (R ^ 2 - 1) / (R ^ 2 + 1 - 2 * R * Real.cos (posMomentum m j))) =
      2 * (m : ℝ) * R ^ (2 * m) / (R ^ (2 * m) + 1) - (m : ℝ) := by
  let r : Fin m ⊕ Fin m → ℂ := Sum.elim
    (fun j ↦ Complex.exp (Complex.I * (posMomentum m j : ℂ)))
    (fun j ↦ Complex.exp (-Complex.I * (posMomentum m j : ℂ)))
  have hP_eq : (Polynomial.X ^ (2 * m) + 1 : Polynomial ℂ) =
      ∏ i : Fin m ⊕ Fin m, (Polynomial.X - Polynomial.C (r i)) := by
    rw [Fintype.prod_sum_type, ← Finset.prod_mul_distrib, pos_poly_factorization hm]; rfl
  have hz : ∀ i ∈ (Finset.univ : Finset (Fin m ⊕ Fin m)), (R : ℂ) ≠ r i := by
    rintro (j | j) _
    · exact (poisson_pair_identity hR (posMomentum m j)).1
    · exact (poisson_pair_identity hR (posMomentum m j)).2.1
  obtain ⟨_, hd1⟩ := finset_prod_linear_logDeriv_first Finset.univ r hz
  rw [← hP_eq] at hd1
  have hPe : (Polynomial.X ^ (2 * m) + 1 : Polynomial ℂ).eval (R : ℂ) = (R : ℂ) ^ (2 * m) + 1 := by
    simp
  have hPd : (Polynomial.X ^ (2 * m) + 1 : Polynomial ℂ).derivative.eval (R : ℂ) =
      (2 * m : ℕ) * (R : ℂ) ^ (2 * m - 1) := by simp [Polynomial.derivative_X_pow]
  rw [hPe, hPd, Fintype.sum_sum_type, ← Finset.sum_add_distrib] at hd1
  have hpow : (R : ℂ) * (R : ℂ) ^ (2 * m - 1) = (R : ℂ) ^ (2 * m) := by
    rw [← pow_succ', show 2 * m - 1 + 1 = 2 * m by omega]
  have hmul : (R : ℂ) * ((2 * m : ℕ) * (R : ℂ) ^ (2 * m - 1) / ((R : ℂ) ^ (2 * m) + 1)) - (m : ℂ) =
      ∑ j : Fin m, (((R ^ 2 - 1) / (R ^ 2 + 1 - 2 * R * Real.cos (posMomentum m j)) : ℝ) : ℂ) := by
    rw [hd1, Finset.mul_sum]
    have hcard : (m : ℂ) = ∑ _j : Fin m, (1 : ℂ) := by simp
    rw [hcard, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ (poisson_pair_identity hR (posMomentum m j)).2.2.2
  have hlhs : (R : ℂ) * ((2 * m : ℕ) * (R : ℂ) ^ (2 * m - 1) / ((R : ℂ) ^ (2 * m) + 1)) - (m : ℂ) =
      ((2 * (m : ℝ) * R ^ (2 * m) / (R ^ (2 * m) + 1) - (m : ℝ) : ℝ) : ℂ) := by
    rw [show (R : ℂ) * ((2 * m : ℕ) * (R : ℂ) ^ (2 * m - 1) / ((R : ℂ) ^ (2 * m) + 1)) =
        (2 * m : ℕ) * ((R : ℂ) * (R : ℂ) ^ (2 * m - 1)) / ((R : ℂ) ^ (2 * m) + 1) by ring, hpow]
    push_cast; rfl
  rw [hlhs, ← Complex.ofReal_sum] at hmul
  exact (Complex.ofReal_inj.mp hmul).symm

private theorem poisson_neg_sum {m : ℕ} (hm : 0 < m) {R : ℝ} (hR : 1 < R) :
    (R ^ 2 - 1) / (2 * (R - 1) ^ 2) +
      (∑ j : Fin (m - 1), (R ^ 2 - 1) / (R ^ 2 + 1 - 2 * R * Real.cos (negMomentum m j))) +
      (R ^ 2 - 1) / (2 * (R + 1) ^ 2) =
      2 * (m : ℝ) * R ^ (2 * m) / (R ^ (2 * m) - 1) - (m : ℝ) := by
  let r : (Fin (m - 1) ⊕ Fin (m - 1)) ⊕ Bool → ℂ := Sum.elim
    (Sum.elim (fun j ↦ Complex.exp (Complex.I * (negMomentum m j : ℂ)))
      (fun j ↦ Complex.exp (-Complex.I * (negMomentum m j : ℂ))))
    (fun b ↦ if b then -1 else 1)
  have hP_eq : (Polynomial.X ^ (2 * m) - 1 : Polynomial ℂ) =
      ∏ i : (Fin (m - 1) ⊕ Fin (m - 1)) ⊕ Bool, (Polynomial.X - Polynomial.C (r i)) := by
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_bool, ← Finset.prod_mul_distrib,
      neg_poly_factorization hm]
    simp only [r, Sum.elim_inl, Sum.elim_inr, ↓reduceIte, Bool.false_eq_true, map_neg, map_one,
      sub_neg_eq_add]
    ring
  have hz : ∀ i ∈ (Finset.univ : Finset ((Fin (m - 1) ⊕ Fin (m - 1)) ⊕ Bool)),
      (R : ℂ) ≠ r i := by
    rintro ((j | j) | (_ | _)) _
    · exact (poisson_pair_identity hR (negMomentum m j)).1
    · exact (poisson_pair_identity hR (negMomentum m j)).2.1
    · exact fun h ↦ by have := Complex.ofReal_inj.mp h; linarith
    · exact fun h ↦ by have hre := congrArg Complex.re h; simp [r] at hre; linarith
  obtain ⟨_, hd1⟩ := finset_prod_linear_logDeriv_first Finset.univ r hz
  rw [← hP_eq] at hd1
  have hPe : (Polynomial.X ^ (2 * m) - 1 : Polynomial ℂ).eval (R : ℂ) = (R : ℂ) ^ (2 * m) - 1 := by
    simp
  have hPd : (Polynomial.X ^ (2 * m) - 1 : Polynomial ℂ).derivative.eval (R : ℂ) =
      (2 * m : ℕ) * (R : ℂ) ^ (2 * m - 1) := by simp [Polynomial.derivative_X_pow]
  rw [hPe, hPd, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_bool,
    ← Finset.sum_add_distrib] at hd1
  simp only [r, Sum.elim_inl, Sum.elim_inr, ↓reduceIte, Bool.false_eq_true, sub_neg_eq_add] at hd1
  have hpow : (R : ℂ) * (R : ℂ) ^ (2 * m - 1) = (R : ℂ) ^ (2 * m) := by
    rw [← pow_succ', show 2 * m - 1 + 1 = 2 * m by omega]
  have hR_sub_c : (R : ℂ) - 1 ≠ 0 := by exact_mod_cast (show R - 1 ≠ 0 by linarith)
  have hR_add_c : (R : ℂ) + 1 ≠ 0 := by exact_mod_cast (show R + 1 ≠ 0 by linarith)
  have hb0 : (R : ℂ) * (1 / ((R : ℂ) - 1)) - (1 / 2 : ℂ) =
      (((R ^ 2 - 1) / (2 * (R - 1) ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_one,
      Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow, Complex.ofReal_sub,
      Complex.ofReal_one]
    field_simp [hR_sub_c]; ring
  have hbpi : (R : ℂ) * (1 / ((R : ℂ) + 1)) - (1 / 2 : ℂ) =
      (((R ^ 2 - 1) / (2 * (R + 1) ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_one,
      Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow, Complex.ofReal_add,
      Complex.ofReal_one]
    field_simp [hR_add_c]; ring
  have hm_cast : ((m - 1 : ℕ) : ℂ) + 1 = (m : ℂ) := by
    rw [Nat.cast_sub hm, Nat.cast_one]; ring
  have hmul : (R : ℂ) * ((2 * m : ℕ) * (R : ℂ) ^ (2 * m - 1) / ((R : ℂ) ^ (2 * m) - 1)) - (m : ℂ) =
      ((((R ^ 2 - 1) / (2 * (R - 1) ^ 2) +
        (∑ j : Fin (m - 1), (R ^ 2 - 1) / (R ^ 2 + 1 - 2 * R * Real.cos (negMomentum m j))) +
        (R ^ 2 - 1) / (2 * (R + 1) ^ 2) : ℝ)) : ℂ) := by
    rw [hd1, mul_add, Finset.mul_sum, mul_add, ← hm_cast]
    have hcard : ((m - 1 : ℕ) : ℂ) = ∑ _j : Fin (m - 1), (1 : ℂ) := by simp
    have hsum_eq : (∑ x : Fin (m - 1), (R : ℂ) *
        (1 / ((R : ℂ) - Complex.exp (Complex.I * (negMomentum m x : ℂ))) +
          1 / ((R : ℂ) - Complex.exp (-Complex.I * (negMomentum m x : ℂ))))) -
        ((m - 1 : ℕ) : ℂ) =
        ∑ x : Fin (m - 1),
          (((R ^ 2 - 1) / (R ^ 2 + 1 - 2 * R * Real.cos (negMomentum m x)) : ℝ) : ℂ) := by
      rw [hcard, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ (poisson_pair_identity hR (negMomentum m j)).2.2.2
    simp only [Complex.ofReal_add, Complex.ofReal_sum]
    linear_combination hsum_eq + hb0 + hbpi
  have hlhs : (R : ℂ) * ((2 * m : ℕ) * (R : ℂ) ^ (2 * m - 1) / ((R : ℂ) ^ (2 * m) - 1)) - (m : ℂ) =
      ((2 * (m : ℝ) * R ^ (2 * m) / (R ^ (2 * m) - 1) - (m : ℝ) : ℝ) : ℂ) := by
    rw [show (R : ℂ) * ((2 * m : ℕ) * (R : ℂ) ^ (2 * m - 1) / ((R : ℂ) ^ (2 * m) - 1)) =
        (2 * m : ℕ) * ((R : ℂ) * (R : ℂ) ^ (2 * m - 1)) / ((R : ℂ) ^ (2 * m) - 1) by ring, hpow]
    push_cast; rfl
  rw [hlhs] at hmul
  exact (Complex.ofReal_inj.mp hmul).symm

private theorem poisson_alternating_diff {m : ℕ} (hm : 0 < m) {R : ℝ} (hR : 1 < R) :
    (R ^ 2 - 1) / (2 * (R - 1) ^ 2) +
      (∑ j : Fin (m - 1), (R ^ 2 - 1) / (R ^ 2 + 1 - 2 * R * Real.cos (negMomentum m j))) +
      (R ^ 2 - 1) / (2 * (R + 1) ^ 2) -
      (∑ j : Fin m, (R ^ 2 - 1) / (R ^ 2 + 1 - 2 * R * Real.cos (posMomentum m j))) =
      4 * (m : ℝ) * R ^ (2 * m) / (R ^ (4 * m) - 1) := by
  rw [poisson_neg_sum hm hR, poisson_pos_sum hm hR]
  have hR2m_gt : 1 < R ^ (2 * m) := one_lt_pow₀ hR (by omega)
  have hsub : R ^ (2 * m) - 1 ≠ 0 := by linarith
  have hadd : R ^ (2 * m) + 1 ≠ 0 := by linarith
  have h4m : R ^ (4 * m) - 1 = (R ^ (2 * m) - 1) * (R ^ (2 * m) + 1) := by
    rw [show 4 * m = 2 * m + 2 * m by omega, pow_add]; ring
  rw [h4m]; field_simp [hsub, hadd]; ring

private def modeDispersionSq (g θ : ℝ) : ℝ := (g - Real.cos θ) ^ 2 + Real.sin θ ^ 2

private lemma modeDispersionSq_eq (g θ : ℝ) :
    modeDispersionSq g θ = 1 + g ^ 2 - 2 * g * Real.cos θ := by
  dsimp only [modeDispersionSq]
  linarith [Real.cos_sq_add_sin_sq θ,
    show (g - Real.cos θ) ^ 2 + Real.sin θ ^ 2 =
      g ^ 2 - 2 * g * Real.cos θ + (Real.cos θ ^ 2 + Real.sin θ ^ 2) by ring]

private lemma sqrt_modeDispersionSq (g θ : ℝ) :
    Real.sqrt (modeDispersionSq g θ) = xyModeEnergy 1 g θ := by
  simp [modeDispersionSq, xyModeEnergy_def]

private lemma modeDispersionSq_pos_of_mem_Ioo (g : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    0 < modeDispersionSq g θ := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  dsimp only [modeDispersionSq]; positivity

private lemma modeDispersionSq_zero_pos {g : ℝ} (hg1 : g ≠ 1) : 0 < modeDispersionSq g 0 := by
  rw [modeDispersionSq, Real.cos_zero, Real.sin_zero]
  have hsq : 0 < (g - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hg1)
  linarith

private lemma modeDispersionSq_pi_pos {g : ℝ} (hg0 : 0 < g) : 0 < modeDispersionSq g Real.pi := by
  rw [modeDispersionSq, Real.cos_pi, Real.sin_pi]
  nlinarith

private def gapBalancedSum (m : ℕ) (g : ℝ) : ℝ :=
  (∑ j : Fin m, Real.sqrt (modeDispersionSq g (posMomentum m j))) -
    ((1 / 2) * Real.sqrt (modeDispersionSq g 0) +
      (∑ j : Fin (m - 1), Real.sqrt (modeDispersionSq g (negMomentum m j))) +
      (1 / 2) * Real.sqrt (modeDispersionSq g Real.pi))

private lemma isingSymmetryGap_ge_two_mul_gapBalancedSum (m : ℕ) {g : ℝ} (hg : 0 ≤ g) :
    2 * gapBalancedSum m g ≤ isingSymmetryGap m g := by
  rw [isingSymmetryGap_def, negGroundEnergy_def, posGroundEnergy_def, gapBalancedSum]
  simp_rw [sqrt_modeDispersionSq]
  have h0 : xyModeEnergy 1 g 0 = |g - 1| := by
    rw [xyModeEnergy_def, Real.cos_zero, Real.sin_zero,
      show (g - 1) ^ 2 + (1 * 0) ^ 2 = (g - 1) ^ 2 by ring, Real.sqrt_sq_eq_abs]
  have hpi : xyModeEnergy 1 g Real.pi = g + 1 := by
    rw [xyModeEnergy_def, Real.cos_pi, Real.sin_pi,
      show (g - -1) ^ 2 + (1 * 0) ^ 2 = (g + 1) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  rw [h0, hpi]
  have habs : 1 - g ≤ |g - 1| := by rw [abs_sub_comm]; exact le_abs_self (1 - g)
  linarith

private lemma isingSymmetryGap_eq_two_mul_gapBalancedSum (m : ℕ) {g : ℝ}
    (hg0 : 0 ≤ g) (hg1 : g ≤ 1) :
    isingSymmetryGap m g = 2 * gapBalancedSum m g := by
  rw [isingSymmetryGap_def, negGroundEnergy_def, posGroundEnergy_def, gapBalancedSum]
  simp_rw [sqrt_modeDispersionSq]
  have h0 : xyModeEnergy 1 g 0 = 1 - g := by
    rw [xyModeEnergy_def, Real.cos_zero, Real.sin_zero,
      show (g - 1) ^ 2 + (1 * 0) ^ 2 = (g - 1) ^ 2 by ring, Real.sqrt_sq_eq_abs,
      abs_of_nonpos (by linarith)]
    ring
  have hpi : xyModeEnergy 1 g Real.pi = g + 1 := by
    rw [xyModeEnergy_def, Real.cos_pi, Real.sin_pi,
      show (g - -1) ^ 2 + (1 * 0) ^ 2 = (g + 1) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  rw [h0, hpi]; ring

private def arctanRenorm (a t : ℝ) : ℝ :=
  Real.sqrt a * Real.arctan (t / Real.sqrt a) - Real.arctan t

private lemma hasDerivAt_arctanRenorm {a : ℝ} (ha : 0 < a) (t : ℝ) :
    HasDerivAt (arctanRenorm a) (t ^ 2 / (t ^ 2 + 1) - t ^ 2 / (t ^ 2 + a)) t := by
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hsa_ne : Real.sqrt a ≠ 0 := hsa.ne'
  have hsq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have hd1 : HasDerivAt (fun x : ℝ ↦ Real.sqrt a * Real.arctan (x / Real.sqrt a))
      (Real.sqrt a * ((1 / (1 + (t / Real.sqrt a) ^ 2)) * (1 / Real.sqrt a))) t := by
    have hlin : HasDerivAt (fun x : ℝ ↦ x / Real.sqrt a) (1 / Real.sqrt a) t := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const (Real.sqrt a)⁻¹
    exact (Real.hasDerivAt_arctan (t / Real.sqrt a)).comp t hlin |>.const_mul (Real.sqrt a)
  have hd := hd1.sub (Real.hasDerivAt_arctan t)
  refine hd.congr_deriv ?_
  have hta : t ^ 2 + a ≠ 0 := by positivity
  have ht1 : t ^ 2 + 1 ≠ 0 := by positivity
  have h1 : 1 + (t / Real.sqrt a) ^ 2 = (t ^ 2 + a) / a := by
    rw [div_pow, hsq]; field_simp [ha.ne']; ring
  rw [h1]; field_simp [hsa_ne, ha.ne', hta, ht1]; ring

private lemma tendsto_arctanRenorm_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (arctanRenorm a) atTop (𝓝 ((Real.pi / 2) * (Real.sqrt a - 1))) := by
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hatan : Tendsto Real.arctan atTop (𝓝 (Real.pi / 2)) :=
    Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have hdiv : Tendsto (fun t : ℝ ↦ t / Real.sqrt a) atTop atTop :=
    tendsto_id.atTop_mul_const (inv_pos.mpr hsa)
  have hlim := ((hatan.comp hdiv).const_mul (Real.sqrt a)).sub hatan
  have heq : Real.sqrt a * (Real.pi / 2) - Real.pi / 2 = (Real.pi / 2) * (Real.sqrt a - 1) := by
    ring
  rw [heq] at hlim
  exact hlim

private lemma continuous_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert b s hb ih =>
    simp only [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private def gapIntegrand (m : ℕ) (g t : ℝ) : ℝ :=
  t ^ 2 * ((1 / 2) * (1 / (t ^ 2 + modeDispersionSq g 0)) +
    (∑ j : Fin (m - 1), 1 / (t ^ 2 + modeDispersionSq g (negMomentum m j))) +
    (1 / 2) * (1 / (t ^ 2 + modeDispersionSq g Real.pi)) -
    (∑ j : Fin m, 1 / (t ^ 2 + modeDispersionSq g (posMomentum m j))))

private def gapAntideriv (m : ℕ) (g t : ℝ) : ℝ :=
  (∑ j : Fin m, arctanRenorm (modeDispersionSq g (posMomentum m j)) t) -
    ((1 / 2) * arctanRenorm (modeDispersionSq g 0) t +
      (∑ j : Fin (m - 1), arctanRenorm (modeDispersionSq g (negMomentum m j)) t) +
      (1 / 2) * arctanRenorm (modeDispersionSq g Real.pi) t)

private lemma continuous_gapIntegrand (m : ℕ) {g : ℝ} (hg0 : 0 < g) (hg1 : g ≠ 1) :
    Continuous (gapIntegrand m g) := by
  have ha0 : 0 < modeDispersionSq g 0 := modeDispersionSq_zero_pos hg1
  have hapi : 0 < modeDispersionSq g Real.pi := modeDispersionSq_pi_pos hg0
  have hc0 : Continuous (fun x : ℝ ↦ 1 / (x ^ 2 + modeDispersionSq g 0)) :=
    continuous_const.div (by fun_prop) fun x ↦ by positivity
  have hcpi : Continuous (fun x : ℝ ↦ 1 / (x ^ 2 + modeDispersionSq g Real.pi)) :=
    continuous_const.div (by fun_prop) fun x ↦ by positivity
  have hcneg : Continuous
      (fun x : ℝ ↦ ∑ j : Fin (m - 1), 1 / (x ^ 2 + modeDispersionSq g (negMomentum m j))) :=
    continuous_sum_finset Finset.univ fun j _ ↦ continuous_const.div (by fun_prop) fun x ↦
      (add_pos_of_nonneg_of_pos (sq_nonneg x)
        (modeDispersionSq_pos_of_mem_Ioo g (negMomentum_mem_Ioo m j))).ne'
  have hcpos : Continuous
      (fun x : ℝ ↦ ∑ j : Fin m, 1 / (x ^ 2 + modeDispersionSq g (posMomentum m j))) :=
    continuous_sum_finset Finset.univ fun j _ ↦ continuous_const.div (by fun_prop) fun x ↦
      (add_pos_of_nonneg_of_pos (sq_nonneg x)
        (modeDispersionSq_pos_of_mem_Ioo g (posMomentum_mem_Ioo m j))).ne'
  unfold gapIntegrand
  exact (continuous_pow 2).mul
    ((((continuous_const.mul hc0).add hcneg).add (continuous_const.mul hcpi)).sub hcpos)

private lemma integral_gapIntegrand_eq_gapAntideriv {m : ℕ} (hm : 0 < m) {g : ℝ}
    (hg0 : 0 < g) (hg1 : g ≠ 1) (B : ℝ) :
    (∫ t in (0 : ℝ)..B, gapIntegrand m g t) = gapAntideriv m g B := by
  have ha0 : 0 < modeDispersionSq g 0 := modeDispersionSq_zero_pos hg1
  have hapi : 0 < modeDispersionSq g Real.pi := modeDispersionSq_pi_pos hg0
  have hderiv (t : ℝ) : HasDerivAt (gapAntideriv m g) (gapIntegrand m g t) t := by
    have hpos : HasDerivAt
        (fun x ↦ ∑ j : Fin m, arctanRenorm (modeDispersionSq g (posMomentum m j)) x)
        (∑ j : Fin m, (t ^ 2 / (t ^ 2 + 1) -
          t ^ 2 / (t ^ 2 + modeDispersionSq g (posMomentum m j)))) t := by
      simpa only [Finset.sum_fn] using HasDerivAt.sum (u := Finset.univ)
        (A := fun (j : Fin m) x ↦ arctanRenorm (modeDispersionSq g (posMomentum m j)) x) fun j _ ↦
          hasDerivAt_arctanRenorm (modeDispersionSq_pos_of_mem_Ioo g (posMomentum_mem_Ioo m j)) t
    have hneg : HasDerivAt
        (fun x ↦ ∑ j : Fin (m - 1), arctanRenorm (modeDispersionSq g (negMomentum m j)) x)
        (∑ j : Fin (m - 1), (t ^ 2 / (t ^ 2 + 1) -
          t ^ 2 / (t ^ 2 + modeDispersionSq g (negMomentum m j)))) t := by
      simpa only [Finset.sum_fn] using HasDerivAt.sum (u := Finset.univ)
        (A := fun (j : Fin (m - 1)) x ↦ arctanRenorm (modeDispersionSq g (negMomentum m j)) x)
        fun j _ ↦ hasDerivAt_arctanRenorm
          (modeDispersionSq_pos_of_mem_Ioo g (negMomentum_mem_Ioo m j)) t
    have hd0 := (hasDerivAt_arctanRenorm ha0 t).const_mul (1 / 2 : ℝ)
    have hdpi := (hasDerivAt_arctanRenorm hapi t).const_mul (1 / 2 : ℝ)
    have hcomb := hpos.sub ((hd0.add hneg).add hdpi)
    refine hcomb.congr_deriv ?_
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul,
      nsmul_eq_mul, Nat.cast_sub hm, Nat.cast_one]
    simp only [gapIntegrand, mul_sub, mul_add, Finset.mul_sum, mul_one_div]
    ring
  have h0 : gapAntideriv m g 0 = 0 := by simp [gapAntideriv, arctanRenorm]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
    ((continuous_gapIntegrand m hg0 hg1).intervalIntegrable 0 B), h0, sub_zero]

private lemma tendsto_gapAntideriv_atTop {m : ℕ} (hm : 0 < m) {g : ℝ}
    (hg0 : 0 < g) (hg1 : g ≠ 1) :
    Tendsto (gapAntideriv m g) atTop (𝓝 ((Real.pi / 2) * gapBalancedSum m g)) := by
  have ha0 : 0 < modeDispersionSq g 0 := modeDispersionSq_zero_pos hg1
  have hapi : 0 < modeDispersionSq g Real.pi := modeDispersionSq_pi_pos hg0
  have hpos : Tendsto
      (fun t ↦ ∑ j : Fin m, arctanRenorm (modeDispersionSq g (posMomentum m j)) t) atTop
      (𝓝 (∑ j : Fin m, (Real.pi / 2) *
        (Real.sqrt (modeDispersionSq g (posMomentum m j)) - 1))) :=
    tendsto_sum_finset Finset.univ fun j _ ↦
      tendsto_arctanRenorm_atTop (modeDispersionSq_pos_of_mem_Ioo g (posMomentum_mem_Ioo m j))
  have hneg : Tendsto
      (fun t ↦ ∑ j : Fin (m - 1), arctanRenorm (modeDispersionSq g (negMomentum m j)) t) atTop
      (𝓝 (∑ j : Fin (m - 1), (Real.pi / 2) *
        (Real.sqrt (modeDispersionSq g (negMomentum m j)) - 1))) :=
    tendsto_sum_finset Finset.univ fun j _ ↦
      tendsto_arctanRenorm_atTop (modeDispersionSq_pos_of_mem_Ioo g (negMomentum_mem_Ioo m j))
  have hcomb := hpos.sub ((((tendsto_arctanRenorm_atTop ha0).const_mul (1 / 2 : ℝ)).add hneg).add
    ((tendsto_arctanRenorm_atTop hapi).const_mul (1 / 2 : ℝ)))
  have hlim_eq :
      (∑ j : Fin m, (Real.pi / 2) * (Real.sqrt (modeDispersionSq g (posMomentum m j)) - 1)) -
        ((1 / 2) * ((Real.pi / 2) * (Real.sqrt (modeDispersionSq g 0) - 1)) +
          (∑ j : Fin (m - 1),
            (Real.pi / 2) * (Real.sqrt (modeDispersionSq g (negMomentum m j)) - 1)) +
          (1 / 2) * ((Real.pi / 2) * (Real.sqrt (modeDispersionSq g Real.pi) - 1))) =
      (Real.pi / 2) * gapBalancedSum m g := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hm, Nat.cast_one,
      gapBalancedSum]
    ring
  rw [hlim_eq] at hcomb; exact hcomb

private def gapZhukovskyC (g t : ℝ) : ℝ := (t ^ 2 + 1 + g ^ 2) / (2 * g)

private def gapZhukovskyR (g t : ℝ) : ℝ :=
  gapZhukovskyC g t + Real.sqrt (gapZhukovskyC g t ^ 2 - 1)

private lemma four_mul_sq_mul_gapZhukovskyC_sq_sub_one {g : ℝ} (hg0 : 0 < g) (t : ℝ) :
    4 * g ^ 2 * (gapZhukovskyC g t ^ 2 - 1) = (t ^ 2 + (1 - g) ^ 2) * (t ^ 2 + (1 + g) ^ 2) := by
  dsimp only [gapZhukovskyC]; field_simp [hg0.ne']; ring

private lemma one_lt_gapZhukovskyC {g : ℝ} (hg0 : 0 < g) (hg1 : g ≠ 1) (t : ℝ) :
    1 < gapZhukovskyC g t := by
  have hsub : 0 < (g - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hg1)
  dsimp only [gapZhukovskyC]; rw [lt_div_iff₀ (by positivity)]; nlinarith [sq_nonneg t]

private lemma one_lt_gapZhukovskyR {g : ℝ} (hg0 : 0 < g) (hg1 : g ≠ 1) (t : ℝ) :
    1 < gapZhukovskyR g t := by
  dsimp only [gapZhukovskyR]
  linarith [one_lt_gapZhukovskyC hg0 hg1 t, Real.sqrt_nonneg (gapZhukovskyC g t ^ 2 - 1)]

private lemma gapZhukovskyR_sq_add_one {g : ℝ} (hg0 : 0 < g) (hg1 : g ≠ 1) (t : ℝ) :
    gapZhukovskyR g t ^ 2 + 1 = 2 * gapZhukovskyC g t * gapZhukovskyR g t := by
  have hC : 1 < gapZhukovskyC g t := one_lt_gapZhukovskyC hg0 hg1 t
  have hsq : Real.sqrt (gapZhukovskyC g t ^ 2 - 1) ^ 2 = gapZhukovskyC g t ^ 2 - 1 :=
    Real.sq_sqrt (by nlinarith)
  dsimp only [gapZhukovskyR]; linear_combination hsq

private lemma gapZhukovskyR_sq_sub_one {g : ℝ} (hg0 : 0 < g) (hg1 : g ≠ 1) (t : ℝ) :
    gapZhukovskyR g t ^ 2 - 1 =
      2 * gapZhukovskyR g t * Real.sqrt (gapZhukovskyC g t ^ 2 - 1) := by
  have hC : 1 < gapZhukovskyC g t := one_lt_gapZhukovskyC hg0 hg1 t
  have hsq : Real.sqrt (gapZhukovskyC g t ^ 2 - 1) ^ 2 = gapZhukovskyC g t ^ 2 - 1 :=
    Real.sq_sqrt (by nlinarith)
  dsimp only [gapZhukovskyR]; linear_combination -hsq

private lemma add_modeDispersionSq_eq_zhukovsky {g : ℝ} (hg0 : 0 < g) (hg1 : g ≠ 1) (t θ : ℝ) :
    t ^ 2 + modeDispersionSq g θ =
      (g / gapZhukovskyR g t) *
        (gapZhukovskyR g t ^ 2 + 1 - 2 * gapZhukovskyR g t * Real.cos θ) := by
  have hR : 0 < gapZhukovskyR g t := lt_trans zero_lt_one (one_lt_gapZhukovskyR hg0 hg1 t)
  rw [modeDispersionSq_eq, gapZhukovskyR_sq_add_one hg0 hg1 t]
  dsimp only [gapZhukovskyC]; field_simp [hg0.ne', hR.ne']; ring

private lemma gapIntegrand_eq_zhukovsky {m : ℕ} (hm : 0 < m) {g : ℝ} (hg0 : 0 < g) (hg1 : g ≠ 1)
    (t : ℝ) :
    gapIntegrand m g t =
      t ^ 2 * (gapZhukovskyR g t / (g * (gapZhukovskyR g t ^ 2 - 1))) *
        (4 * (m : ℝ) * gapZhukovskyR g t ^ (2 * m) / (gapZhukovskyR g t ^ (4 * m) - 1)) := by
  set R : ℝ := gapZhukovskyR g t
  have hR : 1 < R := one_lt_gapZhukovskyR hg0 hg1 t
  have hR0 : 0 < R := by linarith
  have hR2 : 0 < R ^ 2 - 1 := by nlinarith
  have hterm (θ : ℝ) : 1 / (t ^ 2 + modeDispersionSq g θ) =
      (R / (g * (R ^ 2 - 1))) * ((R ^ 2 - 1) / (R ^ 2 + 1 - 2 * R * Real.cos θ)) := by
    have hd : 0 < R ^ 2 + 1 - 2 * R * Real.cos θ := (poisson_pair_identity hR θ).2.2.1
    rw [add_modeDispersionSq_eq_zhukovsky hg0 hg1 t θ]
    change 1 / ((g / R) * (R ^ 2 + 1 - 2 * R * Real.cos θ)) = _
    field_simp [hg0.ne', hR0.ne', hR2.ne', hd.ne']
  have hc0 : (1 / 2) * ((R ^ 2 - 1) / (R ^ 2 + 1 - 2 * R * Real.cos 0)) =
      (R ^ 2 - 1) / (2 * (R - 1) ^ 2) := by
    rw [Real.cos_zero, show R ^ 2 + 1 - 2 * R * 1 = (R - 1) ^ 2 by ring, ← div_div]; ring
  have hcpi : (1 / 2) * ((R ^ 2 - 1) / (R ^ 2 + 1 - 2 * R * Real.cos Real.pi)) =
      (R ^ 2 - 1) / (2 * (R + 1) ^ 2) := by
    rw [Real.cos_pi, show R ^ 2 + 1 - 2 * R * -1 = (R + 1) ^ 2 by ring, ← div_div]; ring
  set K : ℝ := R / (g * (R ^ 2 - 1))
  unfold gapIntegrand
  simp_rw [hterm]
  rw [← Finset.mul_sum, ← Finset.mul_sum,
    show (1 / 2) * (K * ((R ^ 2 - 1) / (R ^ 2 + 1 - 2 * R * Real.cos 0))) =
      K * ((1 / 2) * ((R ^ 2 - 1) / (R ^ 2 + 1 - 2 * R * Real.cos 0))) by ring,
    show (1 / 2) * (K * ((R ^ 2 - 1) / (R ^ 2 + 1 - 2 * R * Real.cos Real.pi))) =
      K * ((1 / 2) * ((R ^ 2 - 1) / (R ^ 2 + 1 - 2 * R * Real.cos Real.pi))) by ring,
    hc0, hcpi, ← mul_add, ← mul_add, ← mul_sub, poisson_alternating_diff hm hR, ← mul_assoc]

private lemma gapIntegrand_nonneg {m : ℕ} (hm : 0 < m) {g : ℝ} (hg0 : 0 < g) (hg1 : g ≠ 1)
    (t : ℝ) : 0 ≤ gapIntegrand m g t := by
  rw [gapIntegrand_eq_zhukovsky hm hg0 hg1 t]
  have hR : 1 < gapZhukovskyR g t := one_lt_gapZhukovskyR hg0 hg1 t
  have hR2 : 0 < gapZhukovskyR g t ^ 2 - 1 := by nlinarith
  have hR4m : 0 < gapZhukovskyR g t ^ (4 * m) - 1 :=
    sub_pos.mpr (one_lt_pow₀ hR (by omega))
  positivity

private lemma gapIntegrand_pos_of_ne_zero {m : ℕ} (hm : 0 < m) {g : ℝ} (hg0 : 0 < g) (hg1 : g ≠ 1)
    {t : ℝ} (ht : t ≠ 0) : 0 < gapIntegrand m g t := by
  rw [gapIntegrand_eq_zhukovsky hm hg0 hg1 t]
  have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht
  have hR : 1 < gapZhukovskyR g t := one_lt_gapZhukovskyR hg0 hg1 t
  have hR2 : 0 < gapZhukovskyR g t ^ 2 - 1 := by nlinarith
  have hR4m : 0 < gapZhukovskyR g t ^ (4 * m) - 1 :=
    sub_pos.mpr (one_lt_pow₀ hR (by omega))
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  positivity

private lemma gapBalancedSum_pos {m : ℕ} (hm : 0 < m) {g : ℝ} (hg0 : 0 < g) (hg1 : g ≠ 1) :
    0 < gapBalancedSum m g := by
  have hcont := continuous_gapIntegrand m hg0 hg1
  have hI1_pos : 0 < ∫ t in (0 : ℝ)..1, gapIntegrand m g t :=
    intervalIntegral.integral_pos (by norm_num) hcont.continuousOn
      (fun t _ ↦ gapIntegrand_nonneg hm hg0 hg1 t)
      ⟨1, right_mem_Icc.mpr (by norm_num), gapIntegrand_pos_of_ne_zero hm hg0 hg1 one_ne_zero⟩
  have hle_lim : (∫ t in (0 : ℝ)..1, gapIntegrand m g t) ≤
      (Real.pi / 2) * gapBalancedSum m g := by
    refine ge_of_tendsto (tendsto_gapAntideriv_atTop hm hg0 hg1) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with B hB
    rw [← integral_gapIntegrand_eq_gapAntideriv hm hg0 hg1 B,
      ← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 1)
        (hcont.intervalIntegrable 1 B)]
    have htail : 0 ≤ ∫ t in (1 : ℝ)..B, gapIntegrand m g t :=
      intervalIntegral.integral_nonneg hB fun t _ ↦ gapIntegrand_nonneg hm hg0 hg1 t
    linarith
  have hpi : 0 < Real.pi / 2 := by positivity
  nlinarith

end IntegralRepresentation

/-! ### 2. Global Nonnegativity and Strict Off-Zero Positivity of $\Delta(g)$ -/

section GlobalPositivity

/-- At zero transverse field $g = 0$, every Ising quasiparticle mode energy equals $1$. -/
theorem xyModeEnergy_one_zero (k : ℝ) : xyModeEnergy 1 0 k = 1 := by
  rw [xyModeEnergy_def]
  have hcs : (0 - Real.cos k) ^ 2 + (1 * Real.sin k) ^ 2 = 1 := by
    linarith [Real.cos_sq_add_sin_sq k,
      show (0 - Real.cos k) ^ 2 + (1 * Real.sin k) ^ 2 =
        Real.cos k ^ 2 + Real.sin k ^ 2 by ring]
  rw [hcs, Real.sqrt_one]

/-- Positive-parity Ising ground-state energy at $g = 0$: $E_0^+(1, 0) = -2m = -N$. -/
theorem posGroundEnergy_one_zero (m : ℕ) : posGroundEnergy m 1 0 = -2 * (m : ℝ) := by
  simp [posGroundEnergy_def]

/-- Negative-parity Ising ground-state energy at $g = 0$ for $m \ge 1$:
$E_0^-(1, 0) = -2m = -N$. -/
theorem negGroundEnergy_one_zero (m : ℕ) (hm : 0 < m) :
    negGroundEnergy m 1 0 = -2 * (m : ℝ) := by
  simp only [negGroundEnergy_def, xyModeEnergy_one_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub hm, Nat.cast_one]
  ring

/-- At $g = 0$ and $m \ge 1$, the positive- and negative-parity ground states are degenerate:
$\Delta(0) = 0$. -/
theorem isingSymmetryGap_zero (m : ℕ) (hm : 0 < m) : isingSymmetryGap m 0 = 0 := by
  rw [isingSymmetryGap_def, negGroundEnergy_one_zero m hm, posGroundEnergy_one_zero, sub_self]

/-- Strict positivity of the Ising symmetry-breaking gap $\Delta(g) > 0$ for every nonzero
transverse field $g \ne 0$ and even chain length $N = 2m$ ($m \ge 1$). -/
theorem isingSymmetryGap_pos_of_ne_zero (m : ℕ) (hm : 0 < m) {g : ℝ} (hg : g ≠ 0) :
    0 < isingSymmetryGap m g := by
  have hpos_field {x : ℝ} (hx : 0 < x) : 0 < isingSymmetryGap m x := by
    by_cases hx1 : x = 1
    · subst hx1; exact isingSymmetryGap_one_pos m hm
    · linarith [isingSymmetryGap_ge_two_mul_gapBalancedSum m hx.le, gapBalancedSum_pos hm hx hx1]
  rcases lt_or_gt_of_ne hg with hlt | hgt
  · rw [← isingSymmetryGap_neg_field m g]
    exact hpos_field (neg_pos.mpr hlt)
  · exact hpos_field hgt

/-- Global nonnegativity $\Delta(g) = E_0^-(1, g) - E_0^+(1, g) \ge 0$ for all $g \in \mathbb{R}$
and $m \ge 1$, confirming that the ground state of the even-length periodic Ising chain always lies
in the positive-parity subspace. -/
theorem isingSymmetryGap_nonneg (m : ℕ) (hm : 0 < m) (g : ℝ) : 0 ≤ isingSymmetryGap m g := by
  by_cases hg : g = 0
  · rw [hg, isingSymmetryGap_zero m hm]
  · exact (isingSymmetryGap_pos_of_ne_zero m hm hg).le

/-- For all $g \in \mathbb{R}$ and $m \ge 1$, the positive-parity ground energy does not exceed the
negative-parity ground energy: $E_0^+(1, g) \le E_0^-(1, g)$. -/
theorem posGroundEnergy_le_negGroundEnergy (m : ℕ) (hm : 0 < m) (g : ℝ) :
    posGroundEnergy m 1 g ≤ negGroundEnergy m 1 g := by
  have h := isingSymmetryGap_nonneg m hm g
  rw [isingSymmetryGap_def] at h
  linarith

/-- For every $g \ne 0$ and $m \ge 1$, the positive-parity ground energy is strictly below the
negative-parity ground energy: $E_0^+(1, g) < E_0^-(1, g)$. -/
theorem posGroundEnergy_lt_negGroundEnergy_of_ne_zero (m : ℕ) (hm : 0 < m) {g : ℝ} (hg : g ≠ 0) :
    posGroundEnergy m 1 g < negGroundEnergy m 1 g := by
  have h := isingSymmetryGap_pos_of_ne_zero m hm hg
  rw [isingSymmetryGap_def] at h
  linarith

/-- For $m \ge 1$, the Ising symmetry-breaking gap vanishes if and only if $g = 0$. -/
theorem isingSymmetryGap_eq_zero_iff (m : ℕ) (hm : 0 < m) (g : ℝ) :
    isingSymmetryGap m g = 0 ↔ g = 0 :=
  ⟨fun h ↦ by_contra fun hg ↦ (isingSymmetryGap_pos_of_ne_zero m hm hg).ne' h,
    fun h ↦ h ▸ isingSymmetryGap_zero m hm⟩

end GlobalPositivity

/-! ### 3. Exponential Vanishing of $\Delta(g)$ in the Ferromagnetic Phase $|g| < 1$ -/

section FerromagneticDecay

private lemma gapIntegrand_le_of_pos_lt_one {m : ℕ} (hm : 0 < m) {g : ℝ}
    (hg0 : 0 < g) (hg1 : g < 1) (t : ℝ) :
    gapIntegrand m g t ≤ (16 * (m : ℝ) * g ^ (2 * m) / (1 - g ^ 2)) * (1 / (1 + t ^ 2)) := by
  set C : ℝ := gapZhukovskyC g t
  set R : ℝ := gapZhukovskyR g t
  have hg_ne1 : g ≠ 1 := hg1.ne
  have hC_gt1 : 1 < C := one_lt_gapZhukovskyC hg0 hg_ne1 t
  have hR_gt1 : 1 < R := one_lt_gapZhukovskyR hg0 hg_ne1 t
  have hR_pos : 0 < R := by linarith
  have h1mg2 : 0 < 1 - g ^ 2 := by nlinarith
  have ht1_pos : 0 < 1 + t ^ 2 := by positivity
  have hs_ge_0 : (1 - g ^ 2) / (2 * g) ≤ Real.sqrt (C ^ 2 - 1) := by
    refine Real.le_sqrt_of_sq_le ?_
    have h4 := four_mul_sq_mul_gapZhukovskyC_sq_sub_one hg0 t
    have hnum : (1 - g ^ 2) ^ 2 ≤ (t ^ 2 + (1 - g) ^ 2) * (t ^ 2 + (1 + g) ^ 2) := by
      have hfac : (1 - g ^ 2) ^ 2 = (1 - g) ^ 2 * (1 + g) ^ 2 := by ring
      rw [hfac]
      nlinarith [sq_nonneg t, sq_nonneg (1 - g), sq_nonneg (1 + g)]
    rw [div_pow, show (2 * g) ^ 2 = 4 * g ^ 2 by ring, div_le_iff₀ (by positivity)]
    linarith
  have hR_ge_inv : 1 / g ≤ R := by
    have hC_ge : (1 + g ^ 2) / (2 * g) ≤ C := by
      dsimp only [C, gapZhukovskyC]
      exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg t]) (by positivity)
    have hsum : (1 + g ^ 2) / (2 * g) + (1 - g ^ 2) / (2 * g) = 1 / g := by
      field_simp [hg0.ne']; ring
    dsimp only [R, gapZhukovskyR]
    linarith
  have hinv_le_g : 1 / R ≤ g := by
    rw [div_le_iff₀ hR_pos]; have := (div_le_iff₀ hg0).mp hR_ge_inv; linarith
  have hR_ge_t : (1 + t ^ 2) / (2 * g) ≤ R := by
    have hC_ge : (1 + t ^ 2) / (2 * g) ≤ C := by
      dsimp only [C, gapZhukovskyC]
      exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg g]) (by positivity)
    dsimp only [R, gapZhukovskyR]
    linarith [Real.sqrt_nonneg (C ^ 2 - 1)]
  have hR2_inv : 1 / R ^ 2 ≤ 4 * g ^ 2 / (1 + t ^ 2) := by
    have hsq : ((1 + t ^ 2) / (2 * g)) ^ 2 ≤ R ^ 2 :=
      pow_le_pow_left₀ (by positivity) hR_ge_t 2
    have h1t : 1 + t ^ 2 ≤ (1 + t ^ 2) ^ 2 := by nlinarith [sq_nonneg t]
    rw [div_le_div_iff₀ (sq_pos_of_pos hR_pos) ht1_pos, one_mul]
    rw [div_pow, show (2 * g) ^ 2 = 4 * g ^ 2 by ring,
      div_le_iff₀ (by positivity)] at hsq
    linarith
  have hR2m_inv : 1 / R ^ (2 * m) ≤ 4 * g ^ (2 * m) / (1 + t ^ 2) := by
    have hsplit : 2 * m = (2 * m - 2) + 2 := by omega
    have hpow1 : (1 / R) ^ (2 * m - 2) ≤ g ^ (2 * m - 2) :=
      pow_le_pow_left₀ (by positivity) hinv_le_g (2 * m - 2)
    rw [one_div_pow] at hpow1
    have hR_split : 1 / R ^ (2 * m) = (1 / R ^ (2 * m - 2)) * (1 / R ^ 2) := by
      conv_lhs => rw [hsplit]
      rw [pow_add, one_div_mul_one_div]
    have hg_split : g ^ (2 * m - 2) * (4 * g ^ 2 / (1 + t ^ 2)) =
        4 * g ^ (2 * m) / (1 + t ^ 2) := by
      have hg_pow : g ^ (2 * m - 2) * g ^ 2 = g ^ (2 * m) := by
        conv_rhs => rw [hsplit]
        rw [pow_add]
      rw [← mul_div_assoc, show g ^ (2 * m - 2) * (4 * g ^ 2) =
        4 * (g ^ (2 * m - 2) * g ^ 2) by ring, hg_pow]
    calc 1 / R ^ (2 * m)
        = (1 / R ^ (2 * m - 2)) * (1 / R ^ 2) := hR_split
      _ ≤ g ^ (2 * m - 2) * (4 * g ^ 2 / (1 + t ^ 2)) :=
          mul_le_mul hpow1 hR2_inv (by positivity) (by positivity)
      _ = 4 * g ^ (2 * m) / (1 + t ^ 2) := hg_split
  have hR4m_den : (1 - g ^ 2) * R ^ (4 * m) ≤ R ^ (4 * m) - 1 := by
    have hgR : 1 ≤ g * R := by have := (div_le_iff₀ hg0).mp hR_ge_inv; linarith
    have hg2R2 : 1 ≤ g ^ 2 * R ^ 2 := by
      calc (1 : ℝ) = 1 ^ 2 := by norm_num
        _ ≤ (g * R) ^ 2 := pow_le_pow_left₀ zero_le_one hgR 2
        _ = g ^ 2 * R ^ 2 := mul_pow g R 2
    have hR_pow : R ^ 2 ≤ R ^ (4 * m) := pow_le_pow_right₀ hR_gt1.le (by omega)
    have hg2R4m : 1 ≤ g ^ 2 * R ^ (4 * m) :=
      hg2R2.trans (mul_le_mul_of_nonneg_left hR_pow (sq_nonneg g))
    linarith
  have hR4m_pos : 0 < R ^ (4 * m) - 1 := sub_pos.mpr (one_lt_pow₀ hR_gt1 (by omega))
  have htail : R ^ (2 * m) / (R ^ (4 * m) - 1) ≤
      (4 * g ^ (2 * m) / (1 - g ^ 2)) * (1 / (1 + t ^ 2)) := by
    calc R ^ (2 * m) / (R ^ (4 * m) - 1)
        ≤ R ^ (2 * m) / ((1 - g ^ 2) * R ^ (4 * m)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hR4m_den
      _ = (1 / (1 - g ^ 2)) * (1 / R ^ (2 * m)) := by
          rw [show 4 * m = 2 * m + 2 * m by omega, pow_add]
          field_simp [h1mg2.ne', (pow_pos hR_pos (2 * m)).ne']
      _ ≤ (1 / (1 - g ^ 2)) * (4 * g ^ (2 * m) / (1 + t ^ 2)) :=
          mul_le_mul_of_nonneg_left hR2m_inv (by positivity)
      _ = (4 * g ^ (2 * m) / (1 - g ^ 2)) * (1 / (1 + t ^ 2)) := by
          field_simp [h1mg2.ne', ht1_pos.ne']
  have hpref : t ^ 2 * (R / (g * (R ^ 2 - 1))) ≤ 1 := by
    have ht_le : t ^ 2 ≤ 2 * g * Real.sqrt (C ^ 2 - 1) := by
      have h4 := four_mul_sq_mul_gapZhukovskyC_sq_sub_one hg0 t
      have hsq : (t ^ 2) ^ 2 ≤ (2 * g * Real.sqrt (C ^ 2 - 1)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by nlinarith), show (2 * g) ^ 2 = 4 * g ^ 2 by ring, h4]
        nlinarith [sq_nonneg t, sq_nonneg (1 - g), sq_nonneg (1 + g)]
      have hnn : 0 ≤ 2 * g * Real.sqrt (C ^ 2 - 1) := by positivity
      nlinarith [sq_nonneg t]
    have hR2_eq : R ^ 2 - 1 = 2 * R * Real.sqrt (C ^ 2 - 1) :=
      gapZhukovskyR_sq_sub_one hg0 hg_ne1 t
    have hR2_pos : 0 < R ^ 2 - 1 := by nlinarith
    rw [← mul_div_assoc, div_le_one (mul_pos hg0 hR2_pos), hR2_eq]; nlinarith
  rw [gapIntegrand_eq_zhukovsky hm hg0 hg_ne1 t]
  have h1 : 4 * (m : ℝ) * R ^ (2 * m) / (R ^ (4 * m) - 1) ≤
      (16 * (m : ℝ) * g ^ (2 * m) / (1 - g ^ 2)) * (1 / (1 + t ^ 2)) := by
    calc 4 * (m : ℝ) * R ^ (2 * m) / (R ^ (4 * m) - 1)
        = 4 * (m : ℝ) * (R ^ (2 * m) / (R ^ (4 * m) - 1)) := by ring
      _ ≤ 4 * (m : ℝ) * ((4 * g ^ (2 * m) / (1 - g ^ 2)) * (1 / (1 + t ^ 2))) :=
          mul_le_mul_of_nonneg_left htail (by positivity)
      _ = (16 * (m : ℝ) * g ^ (2 * m) / (1 - g ^ 2)) * (1 / (1 + t ^ 2)) := by ring
  calc t ^ 2 * (R / (g * (R ^ 2 - 1))) * (4 * (m : ℝ) * R ^ (2 * m) / (R ^ (4 * m) - 1))
      ≤ 1 * ((16 * (m : ℝ) * g ^ (2 * m) / (1 - g ^ 2)) * (1 / (1 + t ^ 2))) :=
        mul_le_mul hpref h1 (by positivity) (by positivity)
    _ = (16 * (m : ℝ) * g ^ (2 * m) / (1 - g ^ 2)) * (1 / (1 + t ^ 2)) := one_mul _

/-- Explicit geometric upper bound on the Ising symmetry-breaking gap in the ferromagnetic phase
$|g| < 1$: for every $m \ge 1$, $\Delta(g) \le \frac{32 m |g|^{2m}}{1 - g^2}$. -/
theorem isingSymmetryGap_le_of_abs_lt_one (m : ℕ) (hm : 0 < m) {g : ℝ} (hg : |g| < 1) :
    isingSymmetryGap m g ≤ 32 * (m : ℝ) * |g| ^ (2 * m) / (1 - g ^ 2) := by
  have hpos_case {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
      isingSymmetryGap m x ≤ 32 * (m : ℝ) * x ^ (2 * m) / (1 - x ^ 2) := by
    set K : ℝ := 16 * (m : ℝ) * x ^ (2 * m) / (1 - x ^ 2)
    have h1mx2 : 0 < 1 - x ^ 2 := by nlinarith
    have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
    have hcont := continuous_gapIntegrand m hx0 hx1.ne
    have hbound_B {B : ℝ} (hB : 0 ≤ B) : gapAntideriv m x B ≤ K * (Real.pi / 2) := by
      rw [← integral_gapIntegrand_eq_gapAntideriv hm hx0 hx1.ne B]
      have hcont_rhs : Continuous (fun t : ℝ ↦ K * (1 / (1 + t ^ 2))) :=
        continuous_const.mul (continuous_const.div (by fun_prop) fun t ↦ by positivity)
      have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hB
        (hcont.intervalIntegrable 0 B) (hcont_rhs.intervalIntegrable 0 B)
        fun t _ ↦ gapIntegrand_le_of_pos_lt_one hm hx0 hx1 t
      have hatan_int : (∫ t in (0 : ℝ)..B, K * (1 / (1 + t ^ 2))) = K * Real.arctan B := by
        have hd (t : ℝ) : HasDerivAt (fun u ↦ K * Real.arctan u) (K * (1 / (1 + t ^ 2))) t :=
          (Real.hasDerivAt_arctan t).const_mul K
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
          (hcont_rhs.intervalIntegrable 0 B), Real.arctan_zero, mul_zero, sub_zero]
      rw [hatan_int] at hmono
      exact hmono.trans (mul_le_mul_of_nonneg_left (Real.arctan_lt_pi_div_two B).le hK_nn)
    have hlim_le : (Real.pi / 2) * gapBalancedSum m x ≤ K * (Real.pi / 2) := by
      refine le_of_tendsto (tendsto_gapAntideriv_atTop hm hx0 hx1.ne) ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with B hB
      exact hbound_B hB
    have hpi : 0 < Real.pi / 2 := by positivity
    have h2S_le : 2 * gapBalancedSum m x ≤ 2 * K := by nlinarith
    rw [isingSymmetryGap_eq_two_mul_gapBalancedSum m hx0.le hx1.le]
    exact h2S_le.trans_eq (by dsimp only [K]; ring)
  by_cases hg0 : g = 0
  · subst hg0; rw [isingSymmetryGap_zero m hm, abs_zero, zero_pow (by omega)]; norm_num
  · rcases lt_or_gt_of_ne hg0 with hlt | hgt
    · have hneg_pos : 0 < -g := neg_pos.mpr hlt
      have hneg_lt1 : -g < 1 := by linarith [(abs_lt.mp hg).1]
      rw [← isingSymmetryGap_neg_field m g, ← abs_neg g, abs_of_pos hneg_pos,
        show g ^ 2 = (-g) ^ 2 by ring]
      exact hpos_case hneg_pos hneg_lt1
    · rw [abs_of_pos hgt]; exact hpos_case hgt (abs_lt.mp hg).2

/-- In the ferromagnetic phase $|g| < 1$, the Ising symmetry-breaking gap satisfies
$\Delta(g) = O(m |g|^{2m})$ as $m \to \infty$. -/
theorem isBigO_isingSymmetryGap_of_abs_lt_one {g : ℝ} (hg : |g| < 1) :
    (fun m : ℕ ↦ isingSymmetryGap m g) =O[atTop] (fun m : ℕ ↦ (m : ℝ) * |g| ^ (2 * m)) := by
  have h1mg2 : 0 < 1 - g ^ 2 := by
    have habs2 : |g| ^ 2 < 1 := by nlinarith [abs_nonneg g]
    rw [sq_abs] at habs2; linarith
  refine Asymptotics.IsBigO.of_bound (32 / (1 - g ^ 2)) ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [Real.norm_of_nonneg (isingSymmetryGap_nonneg m hm g), Real.norm_of_nonneg (by positivity)]
  linarith [isingSymmetryGap_le_of_abs_lt_one m hm hg,
    show 32 * (m : ℝ) * |g| ^ (2 * m) / (1 - g ^ 2) =
      32 / (1 - g ^ 2) * ((m : ℝ) * |g| ^ (2 * m)) by ring]

/-- In the ferromagnetic phase $|g| < 1$, the Ising symmetry-breaking gap vanishes in the
thermodynamic limit: $\lim_{m \to \infty} \Delta(g) = 0$. -/
theorem tendsto_isingSymmetryGap_zero_of_abs_lt_one {g : ℝ} (hg : |g| < 1) :
    Tendsto (fun m : ℕ ↦ isingSymmetryGap m g) atTop (𝓝 0) := by
  have hgeom : Tendsto (fun m : ℕ ↦ (m : ℝ) * |g| ^ (2 * m)) atTop (𝓝 0) := by
    simpa only [pow_mul] using
      tendsto_self_mul_const_pow_of_lt_one (sq_nonneg |g|) (by nlinarith [abs_nonneg g])
  exact (isBigO_isingSymmetryGap_of_abs_lt_one hg).trans_tendsto hgeom

end FerromagneticDecay

/-! ### 4. Critical Scaling, Dynamical Gap Discrepancy, and Two-Quasiparticle Excitation Gap -/

section CriticalAndDynamicalGap

/-- Critical symmetry-breaking gap asymptotic for chain length $N = 2m$:
$\lim_{m \to \infty} (2m)\,\Delta(1) = \pi / 2$. -/
theorem tendsto_two_mul_mul_isingSymmetryGap_one :
    Tendsto (fun m : ℕ ↦ (2 * (m : ℝ)) * isingSymmetryGap m 1) atTop (𝓝 (Real.pi / 2)) := by
  have htan_deriv : HasDerivAt Real.tan 1 0 := by
    convert Real.hasDerivAt_tan (by rw [Real.cos_zero]; norm_num) using 1
    rw [Real.cos_zero]; norm_num
  have hslope : Tendsto (fun x : ℝ ↦ Real.tan x / x) (𝓝[≠] 0) (𝓝 1) := by
    simpa [div_eq_inv_mul, Real.tan_zero] using htan_deriv.tendsto_slope_zero
  let x : ℕ → ℝ := fun m ↦ Real.pi / (4 * (2 * (m : ℝ)))
  have hx_tendsto : Tendsto x atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact tendsto_const_nhds.div_atTop (((tendsto_const_nhds (x := (2 : ℝ))).pos_mul_atTop
        (by norm_num) tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num))
    · filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      exact Set.mem_compl_singleton_iff.mpr (by dsimp only [x]; positivity)
  have hlim := (hslope.comp hx_tendsto).const_mul (Real.pi / 2)
  rw [mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [Function.comp_def, x]; rw [isingSymmetryGap_one m hm]
  field_simp [hm_ne, Real.pi_pos.ne']; ring

/-- Exact critical asymptotic of the literal single-mode dynamical gap formula
$\mathrm{gap}(1) = 2 \sin(\pi / (4m))$:
$\lim_{m \to \infty} (2m)\,\mathrm{gap}(1) = \pi$ (one-fourth of $4\pi$). -/
theorem tendsto_two_mul_mul_isingDynamicalGap_one :
    Tendsto (fun m : ℕ ↦ (2 * (m : ℝ)) * isingDynamicalGap m 1) atTop (𝓝 Real.pi) := by
  have hsin_deriv : HasDerivAt Real.sin 1 0 := by
    simpa [Real.cos_zero] using Real.hasDerivAt_sin 0
  have hslope : Tendsto (fun y : ℝ ↦ Real.sin y / y) (𝓝[≠] 0) (𝓝 1) := by
    simpa [div_eq_inv_mul, Real.sin_zero] using hsin_deriv.tendsto_slope_zero
  let y : ℕ → ℝ := fun m ↦ Real.pi / (4 * (m : ℝ))
  have hy_tendsto : Tendsto y atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact tendsto_const_nhds.div_atTop
        ((tendsto_const_nhds (x := (4 : ℝ))).pos_mul_atTop (by norm_num)
          tendsto_natCast_atTop_atTop)
    · filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      exact Set.mem_compl_singleton_iff.mpr (by dsimp only [y]; positivity)
  have hlim := (hslope.comp hy_tendsto).const_mul Real.pi
  rw [mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [Function.comp_def, y]; rw [isingDynamicalGap_one m hm]
  field_simp [hm_ne, Real.pi_pos.ne']; ring

/-- Exact finite-size ratio between the single-mode formula `isingDynamicalGap m 1` and
`isingSymmetryGap m 1` for $m \ge 1$:
$\mathrm{gap}(1) / \Delta(1) = 2 \cos^2(\pi / (8m))$. -/
theorem isingDynamicalGap_div_isingSymmetryGap_one_eq (m : ℕ) (hm : 0 < m) :
    isingDynamicalGap m 1 / isingSymmetryGap m 1 =
      2 * Real.cos (Real.pi / (4 * (2 * (m : ℝ)))) ^ 2 := by
  let θ : ℝ := Real.pi / (4 * (2 * (m : ℝ)))
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
  have hθ_lt : θ < Real.pi / 2 := by
    dsimp only [θ]
    calc Real.pi / (4 * (2 * (m : ℝ))) ≤ Real.pi / 8 :=
          div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
      _ < Real.pi / 2 := by linarith [Real.pi_pos]
  have hsin_ne : Real.sin θ ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])).ne'
  have hcos_ne : Real.cos θ ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩).ne'
  have h2θ : Real.pi / (4 * (m : ℝ)) = 2 * θ := by dsimp only [θ]; ring
  rw [isingDynamicalGap_one m hm, isingSymmetryGap_one m hm, h2θ]
  change 2 * Real.sin (2 * θ) / (2 * Real.tan θ) = 2 * Real.cos θ ^ 2
  rw [Real.sin_two_mul, Real.tan_eq_sin_div_cos]; field_simp [hsin_ne, hcos_ne]

/-- For every finite chain size $N = 2m$ ($m \ge 1$), the literal ratio
`isingDynamicalGap m 1 / isingSymmetryGap m 1` is strictly less than $2$. -/
theorem isingDynamicalGap_div_isingSymmetryGap_one_lt_two (m : ℕ) (hm : 0 < m) :
    isingDynamicalGap m 1 / isingSymmetryGap m 1 < 2 := by
  rw [isingDynamicalGap_div_isingSymmetryGap_one_eq m hm]
  let θ : ℝ := Real.pi / (4 * (2 * (m : ℝ)))
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hθ_lt_pi : θ < Real.pi := by
    dsimp only [θ]
    calc Real.pi / (4 * (2 * (m : ℝ))) ≤ Real.pi / 8 :=
          div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
      _ < Real.pi := by linarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (by dsimp only [θ]; positivity)
    hθ_lt_pi
  linarith [Real.cos_sq_add_sin_sq θ, sq_pos_of_pos hsin_pos]

/-- Asymptotic ratio of the literal single-mode dynamical gap to the critical symmetry-breaking gap:
$\lim_{m \to \infty} \mathrm{gap}(1) / \Delta(1) = 2$. -/
theorem tendsto_isingDynamicalGap_div_isingSymmetryGap_one :
    Tendsto (fun m : ℕ ↦ isingDynamicalGap m 1 / isingSymmetryGap m 1) atTop (𝓝 2) := by
  have hquot := tendsto_two_mul_mul_isingDynamicalGap_one.div
    tendsto_two_mul_mul_isingSymmetryGap_one (by positivity : Real.pi / 2 ≠ 0)
  rw [show Real.pi / (Real.pi / 2) = 2 by field_simp [Real.pi_pos.ne']] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  exact mul_div_mul_left (isingDynamicalGap m 1) (isingSymmetryGap m 1) (by positivity)

/-- Strict finite-size upper bound $\mathrm{gap}(1) < \pi / (2m) = \pi / N$ for all $m \ge 1$. -/
theorem isingDynamicalGap_lt_pi_div (m : ℕ) (hm : 0 < m) :
    isingDynamicalGap m 1 < Real.pi / (2 * (m : ℝ)) := by
  rw [isingDynamicalGap_one m hm]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  linarith [Real.sin_lt (by positivity : 0 < Real.pi / (4 * (m : ℝ))),
    show 2 * (Real.pi / (4 * (m : ℝ))) = Real.pi / (2 * (m : ℝ)) by ring]

/-- Non-strict finite-size upper bound $\mathrm{gap}(1) \le \pi / (2m) = \pi / N$ for all
$m \ge 1$. -/
theorem isingDynamicalGap_le_pi_div (m : ℕ) (hm : 0 < m) :
    isingDynamicalGap m 1 ≤ Real.pi / (2 * (m : ℝ)) :=
  (isingDynamicalGap_lt_pi_div m hm).le

/-- Counterexample bound disproving $4\pi / N$ scaling for the single-mode formula
`isingDynamicalGap` at every finite $m \ge 1$: $\mathrm{gap}(1) < \pi / (2m) < 4\pi / (2m)$. -/
theorem isingDynamicalGap_lt_four_pi_div (m : ℕ) (hm : 0 < m) :
    isingDynamicalGap m 1 < 4 * Real.pi / (2 * (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hpi_div : 0 < Real.pi / (2 * (m : ℝ)) := by positivity
  linarith [isingDynamicalGap_lt_pi_div m hm,
    show 4 * Real.pi / (2 * (m : ℝ)) = 4 * (Real.pi / (2 * (m : ℝ))) by ring]

/-- Physical two-quasiparticle excitation gap $E_1^+(g) - E_0^+(g) = 4\,\mathrm{gap}(g)$ within the
positive-parity Ising subspace ($\gamma = 1$, $N = 2m$), corresponding to exciting the lowest
Bogoliubov pair $\gamma_{\pi / N}^\dagger \gamma_{-\pi / N}^\dagger$. -/
def isingPosExcitationGap (m : ℕ) (g : ℝ) : ℝ := 4 * isingDynamicalGap m g

/-- Definitional expansion of `isingPosExcitationGap`. -/
theorem isingPosExcitationGap_def (m : ℕ) (g : ℝ) :
    isingPosExcitationGap m g = 4 * isingDynamicalGap m g := by rfl

/-- Closed-form positive-parity excitation gap at the critical point $g = 1$ ($m \ge 1$):
$E_1^+(1) - E_0^+(1) = 8 \sin(\pi / (4m))$. -/
theorem isingPosExcitationGap_one (m : ℕ) (hm : 0 < m) :
    isingPosExcitationGap m 1 = 8 * Real.sin (Real.pi / (4 * (m : ℝ))) := by
  rw [isingPosExcitationGap_def, isingDynamicalGap_one m hm]; ring

private def posFirstExcitedModeVec (m : ℕ) (hm : 0 < m) (g : ℝ) (j : Fin m) : Fin 2 ⊕ Fin 2 → ℂ :=
  Sum.elim
    (if j = ⟨0, hm⟩ then
      bogoliubovExcitedVec (isingBogoliubovAngle (posMomentum m j) g)
    else
      bogoliubovGroundVec (isingBogoliubovAngle (posMomentum m j) g))
    0

/-- Unit positive-parity first-excited state vector in the mode-graded positive-parity sector space
for $m \ge 1$, obtained by exciting the lowest-momentum Bogoliubov pair mode `⟨0, hm⟩` to
`bogoliubovExcitedVec` while keeping all remaining modes `j ≠ ⟨0, hm⟩` in `bogoliubovGroundVec`. -/
def isingPosFirstExcitedVec (m : ℕ) (hm : 0 < m) (g : ℝ) :
    EuclideanSpace ℂ (ParityTensorIdx (fun _ : Fin m ↦ Fin 2) (fun _ : Fin m ↦ Fin 2)) :=
  WithLp.toLp 2 fun c ↦
    ∏ j : Fin m,
      Sum.elim
        (if j = ⟨0, hm⟩ then
          bogoliubovExcitedVec (isingBogoliubovAngle (posMomentum m j) g)
        else
          bogoliubovGroundVec (isingBogoliubovAngle (posMomentum m j) g))
        0 (c j)

/-- Definitional expansion of `isingPosFirstExcitedVec`. -/
theorem isingPosFirstExcitedVec_def (m : ℕ) (hm : 0 < m) (g : ℝ) :
    isingPosFirstExcitedVec m hm g = WithLp.toLp 2 fun c ↦
      ∏ j : Fin m,
        Sum.elim
          (if j = ⟨0, hm⟩ then
            bogoliubovExcitedVec (isingBogoliubovAngle (posMomentum m j) g)
          else
            bogoliubovGroundVec (isingBogoliubovAngle (posMomentum m j) g))
          0 (c j) := by rfl

private lemma pi_prod_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (ψ₁ ψ₂ : ∀ i, α i → ℂ) :
    star (fun c : ∀ i, α i ↦ ∏ i, ψ₁ i (c i)) ⬝ᵥ (fun c : ∀ i, α i ↦ ∏ i, ψ₂ i (c i)) =
      ∏ i : ι, (star (ψ₁ i) ⬝ᵥ ψ₂ i) := by
  have hterm : (∑ c : ∀ i, α i, star (∏ i, ψ₁ i (c i)) * ∏ i, ψ₂ i (c i)) =
      ∑ c : ∀ i, α i, ∏ i, (star (ψ₁ i (c i)) * ψ₂ i (c i)) :=
    Finset.sum_congr rfl fun c _ ↦ by rw [star_prod, ← Finset.prod_mul_distrib]
  change (∑ c : ∀ i, α i, star (∏ i, ψ₁ i (c i)) * ∏ i, ψ₂ i (c i)) = _
  rw [hterm, ← Fintype.prod_sum (fun i (a : α i) ↦ star (ψ₁ i a) * ψ₂ i a)]
  rfl

/-- Unit Euclidean dot-product normalization of `isingPosFirstExcitedVec m hm g`. -/
@[simp]
theorem isingPosFirstExcitedVec_dotProduct_self (m : ℕ) (hm : 0 < m) (g : ℝ) :
    star (isingPosFirstExcitedVec m hm g).ofLp ⬝ᵥ (isingPosFirstExcitedVec m hm g).ofLp = 1 := by
  rw [isingPosFirstExcitedVec_def, WithLp.ofLp_toLp, pi_prod_dotProduct]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  by_cases hj : j = ⟨0, hm⟩
  · simp only [hj, ↓reduceIte, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Pi.star_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    exact bogoliubovExcitedVec_dotProduct_self _
  · simp only [hj, ↓reduceIte, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Pi.star_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    exact bogoliubovGroundVec_dotProduct_self _

/-- `isingPosFirstExcitedVec m hm g` has unit norm. -/
@[simp]
theorem norm_isingPosFirstExcitedVec (m : ℕ) (hm : 0 < m) (g : ℝ) :
    ‖isingPosFirstExcitedVec m hm g‖ = 1 := by
  have hin : ⟪isingPosFirstExcitedVec m hm g, isingPosFirstExcitedVec m hm g⟫_ℂ = 1 := by
    rw [PiLp.inner_apply, ← isingPosFirstExcitedVec_dotProduct_self m hm g, dotProduct]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [RCLike.inner_apply, Pi.star_apply, ← Complex.star_def, mul_comm]
  have hin_norm : (‖isingPosFirstExcitedVec m hm g‖ : ℂ) ^ 2 =
      ⟪isingPosFirstExcitedVec m hm g, isingPosFirstExcitedVec m hm g⟫_ℂ := by
    simp [inner_self_eq_norm_sq_to_K]
  have hsq : ‖isingPosFirstExcitedVec m hm g‖ ^ 2 = 1 := by
    rw [← Complex.ofReal_inj]; push_cast; rw [hin_norm, hin]
  nlinarith [norm_nonneg (isingPosFirstExcitedVec m hm g)]

/-- `isingPosFirstExcitedVec m hm g` lies in the $+1$ eigenspace of `posParityProj`. -/
@[simp]
theorem posParityProj_mulVec_isingPosFirstExcitedVec (m : ℕ) (hm : 0 < m) (g : ℝ) :
    posParityProj *ᵥ (isingPosFirstExcitedVec m hm g).ofLp =
      (isingPosFirstExcitedVec m hm g).ofLp := by
  ext c
  rw [posParityProj_def, Matrix.mulVec_diagonal, isingPosFirstExcitedVec_def, WithLp.ofLp_toLp]
  have hmode (j : Fin m) :
      (if (c j).isRight then (-1 : ℂ) else 1) * posFirstExcitedModeVec m hm g j (c j) =
        posFirstExcitedModeVec m hm g j (c j) := by
    rcases c j with a | b <;> simp [posFirstExcitedModeVec]
  have hsign : configParitySign c * (∏ j : Fin m, posFirstExcitedModeVec m hm g j (c j)) =
      ∏ j : Fin m, posFirstExcitedModeVec m hm g j (c j) := by
    rw [configParitySign_def, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ hmode j
  change (1 + configParitySign c) / 2 *
      (∏ j : Fin m, posFirstExcitedModeVec m hm g j (c j)) =
    ∏ j : Fin m, posFirstExcitedModeVec m hm g j (c j)
  linear_combination (1 / 2 : ℂ) * hsign

/-- Orthogonality between `isingPosFirstExcitedVec m hm g` and the positive-parity ground vector
`isingPosSectorGroundVec m g`. -/
@[simp]
theorem isingPosFirstExcitedVec_dotProduct_isingPosSectorGroundVec (m : ℕ) (hm : 0 < m) (g : ℝ) :
    star (isingPosFirstExcitedVec m hm g).ofLp ⬝ᵥ (isingPosSectorGroundVec m g).ofLp = 0 := by
  rw [isingPosFirstExcitedVec_def, isingPosSectorGroundVec_def, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
    pi_prod_dotProduct]
  refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, hm⟩ : Fin m)) ?_
  simp only [↓reduceIte, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.star_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  have horth := bogoliubovGroundVec_dotProduct_excitedVec
    (isingBogoliubovAngle (posMomentum m ⟨0, hm⟩) g)
  simpa [dotProduct, mul_comm] using congrArg star horth

/-- Inner-product orthogonality
`⟪isingPosFirstExcitedVec m hm g, isingPosSectorGroundVec m g⟫_ℂ = 0`. -/
@[simp]
theorem inner_isingPosFirstExcitedVec_isingPosSectorGroundVec (m : ℕ) (hm : 0 < m) (g : ℝ) :
    ⟪isingPosFirstExcitedVec m hm g, isingPosSectorGroundVec m g⟫_ℂ = 0 := by
  rw [PiLp.inner_apply, ← isingPosFirstExcitedVec_dotProduct_isingPosSectorGroundVec m hm g,
    dotProduct]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [RCLike.inner_apply, Pi.star_apply, ← Complex.star_def, mul_comm]

private lemma multiKroneckerSum_mulVec_pi_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (U : ∀ i, Matrix (α i) (α i) ℂ) (ψ : ∀ i, α i → ℂ)
    (E : ι → ℂ) (heig : ∀ i, U i *ᵥ ψ i = E i • ψ i) :
    Matrix.multiKroneckerSum U *ᵥ (fun c : ∀ i, α i ↦ ∏ i, ψ i (c i)) =
      (∑ i, E i) • (fun c : ∀ i, α i ↦ ∏ i, ψ i (c i)) := by
  ext c
  rw [Matrix.multiKroneckerSum_def, Matrix.sum_mulVec, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec, dotProduct]
  let f : α i → (∀ j, α j) := fun b ↦ Function.update c i b
  have hsub : (∑ d : ∀ j, α j, Matrix.subsystemLift i (U i) c d * (∏ j, ψ j (d j))) =
      ∑ d ∈ Finset.univ.image f, Matrix.subsystemLift i (U i) c d * (∏ j, ψ j (d j)) := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun d _ hd ↦ ?_).symm
    rw [Matrix.subsystemLift_apply]
    have hne : ¬ (∀ j, j ≠ i → c j = d j) := fun hall ↦ hd <|
      Finset.mem_image.mpr ⟨d i, Finset.mem_univ _, funext fun j ↦ by
        dsimp only [f]
        by_cases hji : j = i
        · subst hji; exact Function.update_self j (d j) c
        · rw [Function.update_of_ne hji, hall j hji]⟩
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne h), zero_mul]
  rw [hsub, Finset.sum_image (fun a _ b _ hab ↦ Function.update_injective c i hab)]
  have hbody : (∑ b : α i, Matrix.subsystemLift i (U i) c (f b) * (∏ j, ψ j (f b j))) =
      ∑ b : α i, (U i (c i) b * ψ i b) * (∏ j ∈ Finset.univ.erase i, ψ j (c j)) :=
    Finset.sum_congr rfl fun b _ ↦ by
      have hlift : Matrix.subsystemLift i (U i) c (f b) = U i (c i) b := by
        rw [Matrix.subsystemLift_apply, ite_eq_left_iff.mpr fun hnot ↦
          False.elim (hnot fun j hj ↦ (Function.update_of_ne hj b c).symm)]
        dsimp only [f]; rw [Function.update_self]
      have hprod : (∏ j, ψ j (f b j)) = ψ i b * ∏ j ∈ Finset.univ.erase i, ψ j (c j) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        congr 1
        · dsimp only [f]; rw [Function.update_self]
        · refine Finset.prod_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_erase] at hj; dsimp only [f]; rw [Function.update_of_ne hj.1]
      rw [hlift, hprod, mul_assoc]
  rw [hbody, ← Finset.sum_mul]
  have heig_ci : (∑ b : α i, U i (c i) b * ψ i b) = E i * ψ i (c i) := by
    simpa [Matrix.mulVec, dotProduct] using congr_fun (heig i) (c i)
  rw [heig_ci, mul_assoc, Finset.mul_prod_erase Finset.univ (fun j ↦ ψ j (c j)) (Finset.mem_univ i)]

/-- `isingPosFirstExcitedVec m hm g` is an exact eigenvector of `xyPosSectorHamiltonian m 1 g` with
eigenvalue $E_0^+(1, g) + 4\,\mathrm{gap}(g) = \mathrm{posGroundEnergy}\,m\,1\,g +
\mathrm{isingPosExcitationGap}\,m\,g$. -/
theorem xyPosSectorHamiltonian_mulVec_isingPosFirstExcitedVec (m : ℕ) (hm : 0 < m) (g : ℝ) :
    xyPosSectorHamiltonian m 1 g *ᵥ (isingPosFirstExcitedVec m hm g).ofLp =
      ((posGroundEnergy m 1 g + isingPosExcitationGap m g : ℝ) : ℂ) •
        (isingPosFirstExcitedVec m hm g).ofLp := by
  rw [xyPosSectorHamiltonian_def, isingPosFirstExcitedVec_def, WithLp.ofLp_toLp]
  let E : Fin m → ℂ := fun j ↦
    if j = ⟨0, hm⟩ then
      ((2 * xyModeEnergy 1 g (posMomentum m j) : ℝ) : ℂ)
    else
      ((-2 * xyModeEnergy 1 g (posMomentum m j) : ℝ) : ℂ)
  have hfrom {A B : Matrix (Fin 2) (Fin 2) ℂ} {v : Fin 2 → ℂ} {c : ℂ} (hv : A *ᵥ v = c • v) :
      Matrix.fromBlocks A 0 0 B *ᵥ Sum.elim v (0 : Fin 2 → ℂ) =
        c • Sum.elim v (0 : Fin 2 → ℂ) := by
    ext (a | b)
    · simpa [Matrix.mulVec, dotProduct] using congr_fun hv a
    · simp [Matrix.mulVec, dotProduct]
  have hmode (j : Fin m) :
      xyModeHamiltonian 1 g (posMomentum m j) *ᵥ posFirstExcitedModeVec m hm g j =
        E j • posFirstExcitedModeVec m hm g j := by
    rw [xyModeHamiltonian_def, parityModeMatrix_def]
    dsimp only [posFirstExcitedModeVec, E]
    rw [isingBogoliubovAngle_eq_xyBogoliubovAngle (posMomentum_mem_Ioo m j) g]
    by_cases hj : j = ⟨0, hm⟩
    · simp only [hj, ↓reduceIte]
      exact hfrom (xyModeHamiltonianPosBlock_mulVec_bogoliubovExcitedVec
        (cos_xyBogoliubovAngle_mul_xyModeEnergy 1 g _)
        (sin_xyBogoliubovAngle_mul_xyModeEnergy 1 g _))
    · simp only [hj, ↓reduceIte]
      exact hfrom (xyModeHamiltonianPosBlock_mulVec_bogoliubovGroundVec
        (cos_xyBogoliubovAngle_mul_xyModeEnergy 1 g _)
        (sin_xyBogoliubovAngle_mul_xyModeEnergy 1 g _))
  change Matrix.multiKroneckerSum (fun j : Fin m ↦ xyModeHamiltonian 1 g (posMomentum m j)) *ᵥ
      (fun c ↦ ∏ j : Fin m, posFirstExcitedModeVec m hm g j (c j)) =
    ((posGroundEnergy m 1 g + isingPosExcitationGap m g : ℝ) : ℂ) •
      (fun c ↦ ∏ j : Fin m, posFirstExcitedModeVec m hm g j (c j))
  rw [multiKroneckerSum_mulVec_pi_prod _ _ E hmode]
  congr 1
  have hsum_real : (∑ j : Fin m, (if j = ⟨0, hm⟩ then 2 * xyModeEnergy 1 g (posMomentum m j)
        else -2 * xyModeEnergy 1 g (posMomentum m j))) =
      posGroundEnergy m 1 g + isingPosExcitationGap m g := by
    have hpoint (j : Fin m) :
        (if j = ⟨0, hm⟩ then 2 * xyModeEnergy 1 g (posMomentum m j)
          else -2 * xyModeEnergy 1 g (posMomentum m j)) =
        -2 * xyModeEnergy 1 g (posMomentum m j) +
          if j = ⟨0, hm⟩ then 4 * xyModeEnergy 1 g (posMomentum m j) else 0 := by
      by_cases hj : j = ⟨0, hm⟩
      · simp [hj]; ring
      · simp [hj]
    simp_rw [hpoint]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (⟨0, hm⟩ : Fin m)]
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [← Finset.mul_sum, ← posGroundEnergy_def, ← isingDynamicalGap_eq_xyModeEnergy m hm g,
      ← isingPosExcitationGap_def]
  have hsum_c : (∑ j : Fin m, E j) =
      (((∑ j : Fin m, if j = ⟨0, hm⟩ then 2 * xyModeEnergy 1 g (posMomentum m j)
        else -2 * xyModeEnergy 1 g (posMomentum m j)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [E]; by_cases hj : j = ⟨0, hm⟩ <;> simp [hj]
  rw [hsum_c, hsum_real]

/-- Repaired critical excitation-gap asymptotic for chain length $N = 2m$:
$\lim_{m \to \infty} (2m)(E_1^+(1) - E_0^+(1)) = 4\pi$. -/
theorem tendsto_two_mul_mul_isingPosExcitationGap_one :
    Tendsto (fun m : ℕ ↦ (2 * (m : ℝ)) * isingPosExcitationGap m 1) atTop (𝓝 (4 * Real.pi)) := by
  refine (tendsto_two_mul_mul_isingDynamicalGap_one.const_mul 4).congr'
    (Eventually.of_forall fun m ↦ ?_)
  dsimp only; rw [isingPosExcitationGap_def]; ring

/-- Repaired critical gap ratio: the two-quasiparticle positive-parity excitation gap is
asymptotically eight times larger than the symmetry-breaking gap at $g = 1$:
$\lim_{m \to \infty} (E_1^+(1) - E_0^+(1)) / \Delta(1) = 8$. -/
theorem tendsto_isingPosExcitationGap_div_isingSymmetryGap_one :
    Tendsto (fun m : ℕ ↦ isingPosExcitationGap m 1 / isingSymmetryGap m 1) atTop (𝓝 8) := by
  have hlim := tendsto_isingDynamicalGap_div_isingSymmetryGap_one.const_mul 4
  rw [show (4 : ℝ) * 2 = 8 by norm_num] at hlim
  refine hlim.congr' (Eventually.of_forall fun m ↦ ?_)
  dsimp only; rw [isingPosExcitationGap_def, mul_div_assoc]

/-- Thermodynamic limit of the single-mode Ising dynamical gap for arbitrary $g \in \mathbb{R}$:
$\lim_{m \to \infty} \mathrm{gap}(g) = |1 - g|$. -/
theorem tendsto_isingDynamicalGap (g : ℝ) :
    Tendsto (fun m : ℕ ↦ isingDynamicalGap m g) atTop (𝓝 |1 - g|) := by
  have harg : Tendsto (fun m : ℕ ↦ Real.pi / (2 * (m : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_const_nhds (x := (2 : ℝ))).pos_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
  have hcos : Tendsto (fun m : ℕ ↦ Real.cos (Real.pi / (2 * (m : ℝ)))) atTop (𝓝 1) := by
    simpa [Function.comp_def, Real.cos_zero] using (Real.continuous_cos.tendsto 0).comp harg
  have hrad : Tendsto (fun m : ℕ ↦ g ^ 2 - 2 * g * Real.cos (Real.pi / (2 * (m : ℝ))) + 1)
      atTop (𝓝 ((1 - g) ^ 2)) := by
    have h := ((tendsto_const_nhds (x := g ^ 2)).sub (hcos.const_mul (2 * g))).add
      (tendsto_const_nhds (x := (1 : ℝ)))
    rw [show g ^ 2 - 2 * g * 1 + 1 = (1 - g) ^ 2 by ring] at h; exact h
  simpa [Function.comp_def, isingDynamicalGap_def, Real.sqrt_sq_eq_abs] using
    (Real.continuous_sqrt.tendsto ((1 - g) ^ 2)).comp hrad

/-- Thermodynamic limit of the two-quasiparticle positive-parity excitation gap for arbitrary
$g \in \mathbb{R}$: $\lim_{m \to \infty} (E_1^+(g) - E_0^+(g)) = 4 |1 - g|$. -/
theorem tendsto_isingPosExcitationGap (g : ℝ) :
    Tendsto (fun m : ℕ ↦ isingPosExcitationGap m g) atTop (𝓝 (4 * |1 - g|)) := by
  simpa only [isingPosExcitationGap_def] using (tendsto_isingDynamicalGap g).const_mul 4

/-- In the ferromagnetic phase $|g| < 1$, the symmetry-breaking gap is asymptotically negligible
compared with `isingDynamicalGap`: $\lim_{m \to \infty} \Delta(g) / \mathrm{gap}(g) = 0$. -/
theorem tendsto_isingSymmetryGap_div_isingDynamicalGap_zero_of_abs_lt_one {g : ℝ}
    (hg : |g| < 1) :
    Tendsto (fun m : ℕ ↦ isingSymmetryGap m g / isingDynamicalGap m g) atTop (𝓝 0) := by
  have hne : |1 - g| ≠ 0 := abs_ne_zero.mpr (by linarith [(abs_lt.mp hg).2])
  have h := (tendsto_isingSymmetryGap_zero_of_abs_lt_one hg).div (tendsto_isingDynamicalGap g) hne
  rw [zero_div] at h; exact h

/-- In the ferromagnetic phase $|g| < 1$, the symmetry-breaking gap is asymptotically negligible
compared with the physical positive-parity excitation gap:
$\lim_{m \to \infty} \Delta(g) / (E_1^+(g) - E_0^+(g)) = 0$. -/
theorem tendsto_isingSymmetryGap_div_isingPosExcitationGap_zero_of_abs_lt_one {g : ℝ}
    (hg : |g| < 1) :
    Tendsto (fun m : ℕ ↦ isingSymmetryGap m g / isingPosExcitationGap m g) atTop (𝓝 0) := by
  have hpos : 0 < 4 * |1 - g| := by
    have : 0 < 1 - g := by linarith [(abs_lt.mp hg).2]
    positivity
  have h :=
    (tendsto_isingSymmetryGap_zero_of_abs_lt_one hg).div (tendsto_isingPosExcitationGap g) hpos.ne'
  rw [zero_div] at h; exact h

end CriticalAndDynamicalGap

end Papers.arxiv_2105_05055
