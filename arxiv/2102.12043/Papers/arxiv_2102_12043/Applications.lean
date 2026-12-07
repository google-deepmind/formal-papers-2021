module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jahan Claes, Wim van Dam, "Instance
   Independence of Single Layer Quantum Approximate Optimization Algorithm on Mixed-Spin Models
   at Infinite Size", arXiv:2102.12043v3, https://arxiv.org/abs/2102.12043v3, DOI:
   https://doi.org/10.22331/q-2021-09-15-542. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12043.MainResults
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Fintype.Perm
import Mathlib.Topology.Order.IntermediateValue

/-!
# Mixture-Polynomial Form, Model Specializations, and Optimal Angles

This module formalizes Sections 3.1–3.2 (`sec:PriorResults`) and Section 4.10 of
Jahan Claes and Wim van Dam, *Instance Independence of Single Layer Quantum Approximate
Optimization Algorithm on Mixed-Spin Models at Infinite Size* (`arXiv:2102.12043`):

- `limitingEnergy_eq_montanari` and `tendsto_expected_first_moment_montanari`: the Montanari
  mixture-polynomial representation `2γ Im[ξ(cos(2β) + i sin(2β) exp(-2γ² ξ'(1)))]`
  (Eq. `eq:firstMomentResultMontanariForm`, lines 118–122 & Section 4.10, lines 563–611).
- `limitingEnergy_pure_spin`: general pure `d`-spin formula with `σ_d^2 = c_d^2 d!`
  (Section 4.10, lines 614–621).
- `limitingEnergy_pure_spin_half` and `pure_spin_source_exponent_counterexample`: repaired pure
  `d`-spin formula for `σ_q = δ_{d,q} √(d!/2)` together with a concrete counterexample to the
  factor-of-2 typo in `main.tex:159–160`.
- `hasLaw_sum_perm_stdGaussian`: equivalence `σ_q = c_q √(q!)` between ordered-subset couplings
  in `H` and summed permutation couplings in `H'` (Section 3.2, lines 213–232).
- `limitingEnergy_SK`, `limitingEnergy_SK_eq_sin_four`, `limitingEnergy_SK_ge_neg_inv_sqrt_four_e`,
  `limitingEnergy_SK_min_pos`, `limitingEnergy_SK_min_neg`: exact Sherrington–Kirkpatrick formula
  and global minimum `-1/√(4e)` attained at `(±π/8, ∓1/2)` (lines 192–199).
- `limitingEnergy_three_spin`, `existsUnique_three_spin_opt_gamma`,
  `limitingEnergy_three_spin_ge_neg_sqrt`, `limitingEnergy_three_spin_min_attained`,
  `three_spin_min_sign_counterexample`: exact pure 3-spin formula, unique positive critical point
  `γ_*` solving `exp(-6γ_*^2) = 18γ_*^2 - 3`, global minimum `-√(4γ_*^2 - 2/3)` attained at
  `(β_*, γ_*)` and `(-β_*, -γ_*)`, and sign witness for `main.tex:245`.
- `nondegenerate_witness_SK` and `nondegenerate_witness_three_spin`: unconditional non-degenerate
  witnesses inhabiting the abstract probability-space main theorems.
-/

public section

namespace Papers.arxiv_2102_12043

open scoped BigOperators
open Complex Filter MeasureTheory ProbabilityTheory Topology

/-! ### Montanari mixture-polynomial representation (Eq. `eq:firstMomentResultMontanariForm`) -/

private lemma I_pow_im_of_even {a : ℕ} (ha : Even a) : (Complex.I ^ a).im = 0 := by
  rcases ha with ⟨j, rfl⟩
  rw [← two_mul, pow_mul, Complex.I_sq]
  have hcast : ((-1 : ℂ) ^ j) = (((-1 : ℝ) ^ j : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.ofReal_im]

private lemma I_pow_im_of_odd {a : ℕ} (ha : Odd a) :
    (Complex.I ^ a).im = (-1 : ℝ) ^ ((a - 1) / 2) := by
  rcases ha with ⟨j, rfl⟩
  have hdiv : (2 * j + 1 - 1) / 2 = j := by omega
  rw [hdiv, pow_succ, pow_mul, Complex.I_sq]
  have hcast : ((-1 : ℂ) ^ j) = (((-1 : ℝ) ^ j : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Imaginary part of `(B + i A)^q` equals the alternating odd-index binomial sum
(Section 4.10, line 579). -/
theorem im_add_I_mul_pow (B A : ℝ) (q : ℕ) :
    (((B : ℂ) + Complex.I * (A : ℂ)) ^ q).im =
      ∑ a ∈ (Finset.Icc 0 q).filter Odd,
        (-1 : ℝ) ^ ((a - 1) / 2) * (Nat.choose q a : ℝ) * A ^ a * B ^ (q - a) := by
  rw [add_comm, add_pow, Complex.im_sum]
  have hrange : Finset.range (q + 1) = Finset.Icc 0 q := by
    ext a; simp only [Finset.mem_range, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hterm : (Complex.I * (A : ℂ)) ^ a * (B : ℂ) ^ (q - a) * ((Nat.choose q a : ℕ) : ℂ) =
      (((Nat.choose q a : ℝ) * A ^ a * B ^ (q - a) : ℝ) : ℂ) * Complex.I ^ a := by
    rw [mul_pow]; push_cast; ring
  rw [hterm, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  by_cases hodd : Odd a
  · simp only [hodd, ↓reduceIte, I_pow_im_of_odd hodd]
    ring
  · have hev : Even a := Nat.not_odd_iff_even.mp hodd
    simp only [hodd, ↓reduceIte, I_pow_im_of_even hev, mul_zero]

/-- **Montanari Mixture-Polynomial Representation (Eq. `eq:firstMomentResultMontanariForm`,
Section 3.1 lines 118–122 & Section 4.10 lines 563–611)**:
`limitingEnergy d σ β γ = 2 γ Im[ξ(cos(2β) + i sin(2β) exp(-2 γ^2 ξ'(1)))]`. -/
theorem limitingEnergy_eq_montanari (d : ℕ) (σ : ℕ → ℝ) (β γ : ℝ) :
    limitingEnergy d σ β γ =
      2 * γ * (mixturePoly d σ ((Real.cos (2 * β) : ℂ) +
        Complex.I * (Real.sin (2 * β) : ℂ) *
          Complex.exp ((-2 * γ ^ 2 * mixtureDerivOne d σ : ℝ) : ℂ))).im := by
  rw [limitingEnergy_eq_sum, mixturePoly_eq_sum, Complex.im_sum]
  congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  have hz : (Real.cos (2 * β) : ℂ) +
      Complex.I * (Real.sin (2 * β) : ℂ) *
        Complex.exp ((-2 * γ ^ 2 * mixtureDerivOne d σ : ℝ) : ℂ) =
      (Real.cos (2 * β) : ℂ) +
        Complex.I * ((Real.sin (2 * β) * Real.exp (-2 * γ ^ 2 * mixtureDerivOne d σ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp]
    push_cast
    ring
  rw [hz, im_add_I_mul_pow, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have haq : a ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2
  have hspec : (Nat.choose q a : ℝ) * (Nat.factorial a : ℝ) * (Nat.factorial (q - a) : ℝ) =
      (Nat.factorial q : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial haq
  have hchoose : (Nat.choose q a : ℝ) / (Nat.factorial q : ℝ) =
      1 / ((Nat.factorial a : ℝ) * (Nat.factorial (q - a) : ℝ)) := by
    have ha0 : (Nat.factorial a : ℝ) ≠ 0 := by positivity
    have hqa0 : (Nat.factorial (q - a) : ℝ) ≠ 0 := by positivity
    have hq0 : (Nat.factorial q : ℝ) ≠ 0 := by positivity
    field_simp
    linarith
  rw [mul_pow, ← Real.exp_nat_mul, ← mixtureDerivOne_eq_sum]
  have hexp : (a : ℝ) * (-2 * γ ^ 2 * mixtureDerivOne d σ) =
      -2 * γ ^ 2 * (a : ℝ) * mixtureDerivOne d σ := by ring
  rw [hexp]
  calc
    (σ q) ^ 2 *
        ((-1 : ℝ) ^ ((a - 1) / 2) / ((Nat.factorial a : ℝ) * (Nat.factorial (q - a) : ℝ)) *
          Real.exp (-2 * γ ^ 2 * (a : ℝ) * mixtureDerivOne d σ) *
          Real.sin (2 * β) ^ a * Real.cos (2 * β) ^ (q - a))
      = (σ q) ^ 2 * (1 / ((Nat.factorial a : ℝ) * (Nat.factorial (q - a) : ℝ))) *
          ((-1 : ℝ) ^ ((a - 1) / 2) *
            Real.sin (2 * β) ^ a * Real.exp (-2 * γ ^ 2 * (a : ℝ) * mixtureDerivOne d σ) *
            Real.cos (2 * β) ^ (q - a)) := by ring
    _ = (σ q) ^ 2 * ((Nat.choose q a : ℝ) / (Nat.factorial q : ℝ)) *
          ((-1 : ℝ) ^ ((a - 1) / 2) *
            Real.sin (2 * β) ^ a * Real.exp (-2 * γ ^ 2 * (a : ℝ) * mixtureDerivOne d σ) *
            Real.cos (2 * β) ^ (q - a)) := by rw [← hchoose]
    _ = _ := by ring

/-- **Main Theorem (`eq:firstMomentResultMontanariForm`)**: Infinite-size expected energy per
spin in Montanari mixture-polynomial form (Section 3.1, lines 118–122). -/
theorem tendsto_expected_first_moment_montanari (d : ℕ) (σ : ℕ → ℝ) (β γ : ℝ) :
    Tendsto (fun n : ℕ ↦
      ∫ J, qaoaRealExpect (qaoaState n (mixedSpinHamiltonian n d J) β γ)
        (scaledHamiltonian n d J) ∂(couplingMeasure n d σ))
      atTop
      (𝓝 (2 * γ * (mixturePoly d σ ((Real.cos (2 * β) : ℂ) +
        Complex.I * (Real.sin (2 * β) : ℂ) *
          Complex.exp ((-2 * γ ^ 2 * mixtureDerivOne d σ : ℝ) : ℂ))).im)) := by
  rw [← limitingEnergy_eq_montanari]
  exact tendsto_expected_first_moment d σ β γ

/-! ### Pure `d`-spin models and repair of the exponent typo in `main.tex:159–160` -/

/-- General pure `d`-spin formula with `σ_d^2 = c^2 d!` and `σ_q = 0` for `q ≠ d`
(Section 4.10, lines 614–621). -/
theorem limitingEnergy_pure_spin {d : ℕ} (hd : 1 ≤ d) {σ : ℕ → ℝ} (c : ℝ)
    (hzero : ∀ q ∈ Finset.Icc 1 d, q ≠ d → σ q = 0)
    (hd_sq : (σ d) ^ 2 = c ^ 2 * (Nat.factorial d : ℝ)) (β γ : ℝ) :
    limitingEnergy d σ β γ =
      2 * γ * c ^ 2 * (((Real.cos (2 * β) : ℂ) +
        Complex.I * (Real.sin (2 * β) : ℂ) *
          Complex.exp ((-2 * (d : ℝ) * c ^ 2 * γ ^ 2 : ℝ) : ℂ)) ^ d).im := by
  have hd_mem : d ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨hd, le_rfl⟩
  have hderiv : mixtureDerivOne d σ = (d : ℝ) * c ^ 2 := by
    rw [mixtureDerivOne_eq_sum, Finset.sum_eq_single d]
    · rw [hd_sq]
      have hfac : (Nat.factorial d : ℝ) = (d : ℝ) * (Nat.factorial (d - 1) : ℝ) := by
        have := Nat.mul_factorial_pred (by omega : d ≠ 0)
        exact_mod_cast this.symm
      have hne : (Nat.factorial (d - 1) : ℝ) ≠ 0 := by positivity
      rw [hfac]
      field_simp [hne]
    · intro q hq hqd
      rw [hzero q hq hqd]; simp
    · intro hnot; exact absurd hd_mem hnot
  rw [limitingEnergy_eq_montanari, hderiv, mixturePoly_eq_sum, Finset.sum_eq_single d]
  · rw [hd_sq]
    have hfac : (Nat.factorial d : ℝ) ≠ 0 := by positivity
    rw [mul_div_cancel_right₀ _ hfac, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    have hexp : -2 * γ ^ 2 * ((d : ℝ) * c ^ 2) = -2 * (d : ℝ) * c ^ 2 * γ ^ 2 := by ring
    rw [hexp]; ring
  · intro q hq hqd
    rw [hzero q hq hqd]; simp
  · intro hnot; exact absurd hd_mem hnot

/-- Pure `d`-spin standard-deviation profile `σ_q = δ_{d,q} √(d!/2)` (Section 3.2, line 155). -/
noncomputable def pureSpinSigma (d q : ℕ) : ℝ :=
  if q = d then Real.sqrt ((Nat.factorial d : ℝ) / 2) else 0

/-- Evaluation of `pureSpinSigma d` at `q = d`. -/
theorem pureSpinSigma_self (d : ℕ) :
    pureSpinSigma d d = Real.sqrt ((Nat.factorial d : ℝ) / 2) := by
  simp [pureSpinSigma]

/-- Evaluation of `pureSpinSigma d` at `q ≠ d`. -/
theorem pureSpinSigma_of_ne {d q : ℕ} (hq : q ≠ d) : pureSpinSigma d q = 0 := by
  simp [pureSpinSigma, hq]

/-- **Repaired Pure `d`-Spin Specialization (Section 3.2, lines 155–162)**:
For `σ_q = δ_{d,q} √(d!/2)` (so `c_d^2 = 1/2` and `ξ'(1) = d/2`), the exact infinite-size energy
equals both
`γ d! ∑_{a odd, a ≤ d} (-1)^{(a-1)/2} / (a! (d-a)!) exp(-γ^2 a d) sin^a(2β) cos^{d-a}(2β)`
and `γ Im[(cos(2β) + i sin(2β) exp(-γ^2 d))^d]`.
(Note: `main.tex:159–160` omits the factor of `1/2` from `σ_d^2 = d!/2` inside the exponent,
printing `-2γ^2 a d` and `-2γ^2 d` instead of `-γ^2 a d` and `-γ^2 d`.) -/
theorem limitingEnergy_pure_spin_half {d : ℕ} (hd : 1 ≤ d) (β γ : ℝ) :
    limitingEnergy d (pureSpinSigma d) β γ =
      γ * (Nat.factorial d : ℝ) * ∑ a ∈ (Finset.Icc 0 d).filter Odd,
        ((-1 : ℝ) ^ ((a - 1) / 2) / ((Nat.factorial a : ℝ) * (Nat.factorial (d - a) : ℝ))) *
          Real.exp (-γ ^ 2 * (a : ℝ) * (d : ℝ)) *
          (Real.sin (2 * β)) ^ a * (Real.cos (2 * β)) ^ (d - a) ∧
    limitingEnergy d (pureSpinSigma d) β γ =
      γ * (((Real.cos (2 * β) : ℂ) +
        Complex.I * (Real.sin (2 * β) : ℂ) *
          Complex.exp ((-γ ^ 2 * (d : ℝ) : ℝ) : ℂ)) ^ d).im := by
  have hsq : (pureSpinSigma d d) ^ 2 = (1 / Real.sqrt 2) ^ 2 * (Nat.factorial d : ℝ) := by
    rw [pureSpinSigma_self, Real.sq_sqrt (by positivity), div_pow, one_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have him : limitingEnergy d (pureSpinSigma d) β γ =
      γ * (((Real.cos (2 * β) : ℂ) +
        Complex.I * (Real.sin (2 * β) : ℂ) *
          Complex.exp ((-γ ^ 2 * (d : ℝ) : ℝ) : ℂ)) ^ d).im := by
    have h := limitingEnergy_pure_spin hd (1 / Real.sqrt 2)
      (fun q _ hqd ↦ pureSpinSigma_of_ne hqd) hsq β γ
    have hc2 : (1 / Real.sqrt 2 : ℝ) ^ 2 = (2 : ℝ)⁻¹ := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
    rw [hc2] at h
    have hexp : -2 * (d : ℝ) * (2 : ℝ)⁻¹ * γ ^ 2 = -γ ^ 2 * (d : ℝ) := by ring
    rw [hexp] at h
    convert h using 1
    ring
  refine ⟨?_, him⟩
  rw [him]
  have hz : (Real.cos (2 * β) : ℂ) +
      Complex.I * (Real.sin (2 * β) : ℂ) * Complex.exp ((-γ ^ 2 * (d : ℝ) : ℝ) : ℂ) =
      (Real.cos (2 * β) : ℂ) +
        Complex.I * ((Real.sin (2 * β) * Real.exp (-γ ^ 2 * (d : ℝ)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp]; push_cast; ring
  rw [hz, im_add_I_mul_pow, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have had : a ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2
  have hspec : (Nat.choose d a : ℝ) * (Nat.factorial a : ℝ) * (Nat.factorial (d - a) : ℝ) =
      (Nat.factorial d : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial had
  have hchoose : (Nat.choose d a : ℝ) =
      (Nat.factorial d : ℝ) / ((Nat.factorial a : ℝ) * (Nat.factorial (d - a) : ℝ)) := by
    have ha0 : (Nat.factorial a : ℝ) ≠ 0 := by positivity
    have hda0 : (Nat.factorial (d - a) : ℝ) ≠ 0 := by positivity
    field_simp
    linarith
  rw [mul_pow, ← Real.exp_nat_mul, hchoose]
  have hexp : (a : ℝ) * (-γ ^ 2 * (d : ℝ)) = -γ ^ 2 * (a : ℝ) * (d : ℝ) := by ring
  rw [hexp]
  ring

/-- **Source-Discrepancy Witness (`main.tex:159–160`)**: For `d = 2`, `σ = pureSpinSigma 2`
(i.e. `σ_2 = 1`, the standard SK model), `β = π / 8`, and `γ = 1`, the exact infinite-size energy
from Eq. `eq:firstMomentResult` equals `exp (-2)`, whereas the literal printed expression in
`main.tex:159–160` (`exp (-2 γ^2 d)` instead of `exp (-γ^2 d)`) evaluates to `exp (-4) ≠
  exp (-2)`. -/
theorem pure_spin_source_exponent_counterexample :
    limitingEnergy 2 (pureSpinSigma 2) (Real.pi / 8) 1 ≠
      (1 : ℝ) * (((Real.cos (2 * (Real.pi / 8)) : ℂ) +
        Complex.I * (Real.sin (2 * (Real.pi / 8)) : ℂ) *
          Complex.exp ((-2 * (1 : ℝ) ^ 2 * (2 : ℝ) : ℝ) : ℂ)) ^ 2).im := by
  have htrue := (limitingEnergy_pure_spin_half (d := 2) (by decide) (Real.pi / 8) 1).2
  rw [htrue]
  have hquad : ∀ x : ℝ,
      (((Real.cos (Real.pi / 4) : ℂ) +
        Complex.I * (Real.sin (Real.pi / 4) : ℂ) * Complex.exp ((x : ℝ) : ℂ)) ^ 2).im =
      Real.exp x := by
    intro x
    rw [← Complex.ofReal_exp, sq]
    simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    ring_nf
    linear_combination (Real.exp x / 2) * hsq
  have hpi : 2 * (Real.pi / 8) = Real.pi / 4 := by ring
  rw [hpi, one_mul, one_mul, hquad, hquad]
  intro heq
  have hlin := Real.exp_injective heq
  norm_num at hlin

/-! ### Distinct-index Gaussian sum equivalence `H` vs `H'` (Section 3.2, lines 213–232) -/

private lemma hasLaw_finsetSum_iid_stdGaussian {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} (hIndep : iIndepFun X P)
    (hLaw : ∀ i : ι, HasLaw (X i) (gaussianReal 0 1) P) :
    ∀ s : Finset ι, HasLaw (fun ω ↦ ∑ i ∈ s, X i ω) (gaussianReal 0 (s.card : NNReal)) P := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, gaussianReal_zero_var]
    refine ⟨aemeasurable_const, ?_⟩
    rw [Measure.map_const, measure_univ, one_smul]
  | insert a s ha ih =>
    have hsum_eq : (fun ω ↦ ∑ i ∈ insert a s, X i ω) =
        (fun ω ↦ ∑ i ∈ s, X i ω) + X a := by
      ext ω; simp [Finset.sum_insert ha, add_comm]
    have hind : IndepFun (∑ i ∈ s, X i) (X a) P :=
      hIndep.indepFun_finsetSum_of_notMem₀ (fun i ↦ (hLaw i).aemeasurable) ha
    have hind' : IndepFun (fun ω ↦ ∑ i ∈ s, X i ω) (X a) P := by
      convert hind using 1
      ext ω; simp
    have hmap := ProbabilityTheory.gaussianReal_add_gaussianReal_of_indepFun hind' ih (hLaw a)
    rw [zero_add] at hmap
    rw [Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, hsum_eq]
    exact ⟨ih.aemeasurable.add (hLaw a).aemeasurable, hmap⟩

/-- **Distinct-Index Gaussian Sum Equivalence (Section 3.2, lines 223–231)**:
Summing `q!` i.i.d. standard normal couplings `J'_{π} ~ N(0, 1)` indexed by permutations
`π ∈ Equiv.Perm (Fin q)` and scaling by `c_q` yields a centered Gaussian with variance
`σ_q^2 = c_q^2 q!` (i.e. `σ_q = c_q √(q!)`), matching `H` and `H'`. -/
theorem hasLaw_sum_perm_stdGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (q : ℕ) (c : ℝ)
    {J' : Equiv.Perm (Fin q) → Ω → ℝ}
    (hIndep : iIndepFun J' P)
    (hLaw : ∀ π : Equiv.Perm (Fin q), HasLaw (J' π) (gaussianReal 0 1) P) :
    HasLaw (fun ω ↦ c * ∑ π : Equiv.Perm (Fin q), J' π ω)
      (gaussianReal 0 (Real.toNNReal ((c * Real.sqrt (Nat.factorial q : ℝ)) ^ 2))) P := by
  have hsum := hasLaw_finsetSum_iid_stdGaussian hIndep hLaw Finset.univ
  have hcard : (Finset.univ : Finset (Equiv.Perm (Fin q))).card = Nat.factorial q := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [hcard] at hsum
  have hmul_meas : Measurable (fun x : ℝ ↦ c * x) := measurable_const.mul measurable_id
  have hmap : P.map (fun ω ↦ c * ∑ π : Equiv.Perm (Fin q), J' π ω) =
      (gaussianReal 0 (Nat.factorial q : NNReal)).map (c * ·) := by
    have hcomp : (fun ω ↦ c * ∑ π : Equiv.Perm (Fin q), J' π ω) =
        (fun x : ℝ ↦ c * x) ∘ (fun ω ↦ ∑ π : Equiv.Perm (Fin q), J' π ω) := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hmul_meas.aemeasurable hsum.aemeasurable,
      hsum.map_eq]
  rw [ProbabilityTheory.gaussianReal_map_const_mul, mul_zero] at hmap
  have hvar : (NNReal.mk (c ^ 2) (sq_nonneg c) * (Nat.factorial q : NNReal) : NNReal) =
      Real.toNNReal ((c * Real.sqrt (Nat.factorial q : ℝ)) ^ 2) := by
    apply NNReal.eq
    simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_natCast]
    rw [Real.coe_toNNReal _ (sq_nonneg _), mul_pow, Real.sq_sqrt (by positivity)]
  rw [hvar] at hmap
  exact ⟨hmul_meas.comp_aemeasurable hsum.aemeasurable, hmap⟩

/-! ### Sherrington–Kirkpatrick model (`d = 2`, `σ_2 = 1`, lines 192–199) -/

/-- Standard Sherrington–Kirkpatrick coupling profile `σ_2 = 1`, `σ_q = 0` for `q ≠ 2`
(Section 3.2, line 192). -/
def skSigma (q : ℕ) : ℝ := if q = 2 then 1 else 0

/-- Exact infinite-size depth-1 QAOA energy for the Sherrington–Kirkpatrick model
(Section 3.2, Eq. 12, line 195): `2 γ e^{-2 γ^2} sin(2β) cos(2β)`. -/
theorem limitingEnergy_SK (β γ : ℝ) :
    limitingEnergy 2 skSigma β γ =
      2 * γ * Real.exp (-2 * γ ^ 2) * Real.sin (2 * β) * Real.cos (2 * β) := by
  have hsq : (skSigma 2) ^ 2 = (1 / Real.sqrt 2) ^ 2 * (Nat.factorial 2 : ℝ) := by
    simp only [skSigma, ↓reduceIte, one_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Nat.factorial_two, Nat.cast_ofNat]
    norm_num
  have h := limitingEnergy_pure_spin (d := 2) (by decide) (1 / Real.sqrt 2)
    (fun q _ hq2 ↦ by simp [skSigma, hq2]) hsq β γ
  have hc2 : (1 / Real.sqrt 2 : ℝ) ^ 2 = (2 : ℝ)⁻¹ := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  rw [h, hc2, sq, ← Complex.ofReal_exp]
  simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  have hexp : (-2 * ((2 : ℕ) : ℝ) * (2 : ℝ)⁻¹ * γ ^ 2 : ℝ) = -2 * γ ^ 2 := by push_cast; ring
  rw [hexp]
  ring

/-- Double-angle form of the SK limiting energy (Section 3.2, Eq. 12, line 195):
`γ e^{-2 γ^2} sin(4β)`. -/
theorem limitingEnergy_SK_eq_sin_four (β γ : ℝ) :
    limitingEnergy 2 skSigma β γ = γ * Real.exp (-2 * γ ^ 2) * Real.sin (4 * β) := by
  rw [limitingEnergy_SK]
  conv_rhs => rw [show 4 * β = 2 * (2 * β) by ring, Real.sin_two_mul]
  ring

/-- **Global Minimum of Depth-1 QAOA on SK (Section 3.2, line 198)**: For all `(β, γ) ∈ ℝ^2`,
`limitingEnergy 2 skSigma β γ ≥ -1 / √(4 e)`. -/
theorem limitingEnergy_SK_ge_neg_inv_sqrt_four_e (β γ : ℝ) :
    -(Real.sqrt (4 * Real.exp 1))⁻¹ ≤ limitingEnergy 2 skSigma β γ := by
  rw [limitingEnergy_SK_eq_sin_four]
  have hbound : |γ * Real.exp (-2 * γ ^ 2) * Real.sin (4 * β)| ≤
      (Real.sqrt (4 * Real.exp 1))⁻¹ := by
    have hstep1 : |γ * Real.exp (-2 * γ ^ 2) * Real.sin (4 * β)| ≤
        |γ| * Real.exp (-2 * γ ^ 2) := by
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
        (Real.abs_sin_le_one _)
    refine hstep1.trans ?_
    have hsq : (|γ| * Real.exp (-2 * γ ^ 2)) ^ 2 ≤ ((Real.sqrt (4 * Real.exp 1))⁻¹) ^ 2 := by
      rw [mul_pow, sq_abs, inv_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
      have hineq : 4 * γ ^ 2 ≤ Real.exp (4 * γ ^ 2 - 1) := by
        linarith [Real.add_one_le_exp (4 * γ ^ 2 - 1)]
      have hexp_mul : Real.exp ((2 : ℕ) * (-2 * γ ^ 2)) * Real.exp (4 * γ ^ 2 - 1) =
          (Real.exp 1)⁻¹ := by
        rw [← Real.exp_add, ← Real.exp_neg]
        congr 1; push_cast; ring
      have hpos : 0 ≤ Real.exp ((2 : ℕ) * (-2 * γ ^ 2)) := (Real.exp_pos _).le
      have h4 : 4 * (γ ^ 2 * Real.exp ((2 : ℕ) * (-2 * γ ^ 2))) ≤ (Real.exp 1)⁻¹ := by
        calc
          4 * (γ ^ 2 * Real.exp ((2 : ℕ) * (-2 * γ ^ 2)))
            = Real.exp ((2 : ℕ) * (-2 * γ ^ 2)) * (4 * γ ^ 2) := by ring
          _ ≤ Real.exp ((2 : ℕ) * (-2 * γ ^ 2)) * Real.exp (4 * γ ^ 2 - 1) :=
              mul_le_mul_of_nonneg_left hineq hpos
          _ = (Real.exp 1)⁻¹ := hexp_mul
      rw [mul_inv]
      linarith
    exact le_of_sq_le_sq hsq (by positivity)
  linarith [neg_abs_le (γ * Real.exp (-2 * γ ^ 2) * Real.sin (4 * β))]

/-- Attainment of the SK global minimum `-1 / √(4 e)` at `(β_*, γ_*) = (π/8, -1/2)`
(Section 3.2, line 198). -/
theorem limitingEnergy_SK_min_pos :
    limitingEnergy 2 skSigma (Real.pi / 8) (-(1 / 2)) = -(Real.sqrt (4 * Real.exp 1))⁻¹ := by
  rw [limitingEnergy_SK_eq_sin_four, show 4 * (Real.pi / 8) = Real.pi / 2 by ring,
    Real.sin_pi_div_two, mul_one]
  have hexp : (-2 * (-(1 / 2 : ℝ)) ^ 2) = -(1 / 2 : ℝ) := by norm_num
  rw [hexp, Real.exp_neg, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
    mul_inv, Real.sqrt_eq_rpow, ← Real.exp_one_rpow (1 / 2 : ℝ)]
  ring

/-- Attainment of the SK global minimum `-1 / √(4 e)` at `(β_*, γ_*) = (-π/8, 1/2)`
(Section 3.2, line 198). -/
theorem limitingEnergy_SK_min_neg :
    limitingEnergy 2 skSigma (-(Real.pi / 8)) (1 / 2) = -(Real.sqrt (4 * Real.exp 1))⁻¹ := by
  rw [limitingEnergy_SK_eq_sin_four, show 4 * (-(Real.pi / 8)) = -(Real.pi / 2) by ring,
    Real.sin_neg, Real.sin_pi_div_two]
  have h := limitingEnergy_SK_min_pos
  rw [limitingEnergy_SK_eq_sin_four, show 4 * (Real.pi / 8) = Real.pi / 2 by ring,
    Real.sin_pi_div_two, mul_one] at h
  have hsq : (-(1 / 2 : ℝ)) ^ 2 = (1 / 2 : ℝ) ^ 2 := by ring
  rw [hsq] at h
  linarith

/-! ### Pure `3`-spin model (`d = 3`, `σ_3 = √3`, lines 234–246) and sign discrepancy witness -/

/-- Pure `3`-spin coupling profile `σ_3 = √3`, `σ_q = 0` for `q ≠ 3` (Section 3.2, line 236). -/
noncomputable def threeSpinSigma (q : ℕ) : ℝ := if q = 3 then Real.sqrt 3 else 0

/-- Exact infinite-size depth-1 QAOA energy for the pure `3`-spin model with `σ_3 = √3`
(Section 3.2, Eq. 16, line 239):
`3 γ e^{-3γ^2} sin(2β) cos^2(2β) - γ e^{-9γ^2} sin^3(2β)`. -/
theorem limitingEnergy_three_spin (β γ : ℝ) :
    limitingEnergy 3 threeSpinSigma β γ =
      3 * γ * Real.exp (-3 * γ ^ 2) * Real.sin (2 * β) * Real.cos (2 * β) ^ 2 -
        γ * Real.exp (-9 * γ ^ 2) * Real.sin (2 * β) ^ 3 := by
  have hsq : (threeSpinSigma 3) ^ 2 = (1 / Real.sqrt 2) ^ 2 * (Nat.factorial 3 : ℝ) := by
    simp only [threeSpinSigma, ↓reduceIte, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), div_pow,
      one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [Nat.factorial]
  have h := limitingEnergy_pure_spin (d := 3) (by decide) (1 / Real.sqrt 2)
    (fun q _ hq3 ↦ by simp [threeSpinSigma, hq3]) hsq β γ
  rw [h]
  have hc2 : (1 / Real.sqrt 2 : ℝ) ^ 2 = (2 : ℝ)⁻¹ := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  rw [hc2, ← Complex.ofReal_exp]
  have hexp : (-2 * ((3 : ℕ) : ℝ) * (2 : ℝ)⁻¹ * γ ^ 2 : ℝ) = -3 * γ ^ 2 := by push_cast; ring
  rw [hexp]
  have hz : (Real.cos (2 * β) : ℂ) +
      Complex.I * (Real.sin (2 * β) : ℂ) * ((Real.exp (-3 * γ ^ 2) : ℝ) : ℂ) =
      (Real.cos (2 * β) : ℂ) +
        Complex.I * ((Real.sin (2 * β) * Real.exp (-3 * γ ^ 2) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hz, im_add_I_mul_pow]
  have hfilt : (Finset.Icc 0 3).filter Odd = {1, 3} := by decide
  rw [hfilt, Finset.sum_pair (by decide : (1 : ℕ) ≠ 3)]
  norm_num [Nat.choose]
  rw [mul_pow, ← Real.exp_nat_mul]
  have hexp3 : ((3 : ℕ) : ℝ) * -(3 * γ ^ 2) = -(9 * γ ^ 2) := by push_cast; ring
  rw [hexp3]
  ring

/-- **Existence and Uniqueness of the Optimal `3`-Spin Parameter `γ_*` (Section 3.2, line 244)**:
There exists a unique positive real `γ_* > 0` satisfying `exp(-6 γ_*^2) = 18 γ_*^2 - 3`. -/
theorem existsUnique_three_spin_opt_gamma :
    ∃! γ₀ : ℝ, 0 < γ₀ ∧ Real.exp (-6 * γ₀ ^ 2) = 18 * γ₀ ^ 2 - 3 := by
  let f : ℝ → ℝ := fun x ↦ 18 * x - 3 - Real.exp (-6 * x)
  have hf_cont : Continuous f :=
    ((continuous_const.mul continuous_id).sub continuous_const).sub
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hf_strict : StrictMono f := by
    intro x y hxy
    dsimp only [f]
    have hexp : Real.exp (-6 * y) < Real.exp (-6 * x) :=
      Real.exp_lt_exp.mpr (by linarith)
    linarith
  have hfa : f (1 / 6) < 0 := by
    dsimp only [f]
    have hpos : 0 < Real.exp (-6 * (1 / 6 : ℝ)) := Real.exp_pos _
    linarith
  have hfb : 0 < f (2 / 9) := by
    dsimp only [f]
    have hlt : Real.exp (-6 * (2 / 9 : ℝ)) < 1 := by
      rw [Real.exp_lt_one_iff]; norm_num
    linarith
  have hmem : (0 : ℝ) ∈ Set.Icc (f (1 / 6)) (f (2 / 9)) := ⟨hfa.le, hfb.le⟩
  rcases intermediate_value_Icc (by norm_num : (1 / 6 : ℝ) ≤ 2 / 9) hf_cont.continuousOn hmem
    with ⟨x₀, hx₀_mem, hx₀_zero⟩
  have hx₀_pos : 0 < x₀ := by linarith [hx₀_mem.1]
  refine ⟨Real.sqrt x₀, ⟨Real.sqrt_pos.mpr hx₀_pos, ?_⟩, ?_⟩
  · rw [Real.sq_sqrt hx₀_pos.le]
    dsimp only [f] at hx₀_zero
    linarith
  · intro γ₁ ⟨hγ₁_pos, hγ₁_eq⟩
    have hf1 : f (γ₁ ^ 2) = 0 := by dsimp only [f]; linarith
    have hsq_eq : γ₁ ^ 2 = x₀ := hf_strict.injective (hf1.trans hx₀_zero.symm)
    rw [← Real.sqrt_sq hγ₁_pos.le, hsq_eq]

/-- **Global Minimum Bound for the Pure `3`-Spin Model (Section 3.2, lines 241–246)**:
For any `γ₀` solving `exp(-6 γ₀^2) = 18 γ₀^2 - 3` and every `(β, γ) ∈ ℝ^2`,
`limitingEnergy 3 threeSpinSigma β γ ≥ -√(4 γ₀^2 - 2/3)`. -/
theorem limitingEnergy_three_spin_ge_neg_sqrt {γ₀ : ℝ}
    (heq : Real.exp (-6 * γ₀ ^ 2) = 18 * γ₀ ^ 2 - 3) (β γ : ℝ) :
    -Real.sqrt (4 * γ₀ ^ 2 - 2 / 3) ≤ limitingEnergy 3 threeSpinSigma β γ := by
  have hx₀_gt : 1 / 6 < γ₀ ^ 2 := by
    have hpos : 0 < Real.exp (-6 * γ₀ ^ 2) := Real.exp_pos _
    linarith
  have hrad_pos : 0 < 4 * γ₀ ^ 2 - 2 / 3 := by linarith
  set s := Real.sin (2 * β)
  set r := Real.exp (-6 * γ ^ 2)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_le : r ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [sq_nonneg γ]
  have hs2_le : s ^ 2 ≤ 1 := by
    have := Real.sin_sq_le_one (2 * β)
    simpa only [s] using this
  have hE : limitingEnergy 3 threeSpinSigma β γ =
      γ * Real.exp (-3 * γ ^ 2) * (3 * s - (3 + r) * s ^ 3) := by
    rw [limitingEnergy_three_spin]
    have hcos2 : Real.cos (2 * β) ^ 2 = 1 - s ^ 2 := by
      have := Real.sin_sq_add_cos_sq (2 * β)
      linarith
    have hexp9 : Real.exp (-9 * γ ^ 2) = Real.exp (-3 * γ ^ 2) * r := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hcos2, hexp9]
    ring
  -- Step 1: algebraic bound `(3s - (3+r)s^3)^2 ≤ 4 / (3 + r)` for `s^2 ≤ 1`, `0 < r ≤ 1`
  have hpoly : (3 * s - (3 + r) * s ^ 3) ^ 2 ≤ 4 / (3 + r) := by
    have ha_pos : 0 < 3 + r := by linarith
    rw [le_div_iff₀ ha_pos]
    have hid : 4 - (3 * s - (3 + r) * s ^ 3) ^ 2 * (3 + r) =
        ((3 + r) * s ^ 2 - 1) ^ 2 * (4 - (3 + r) * s ^ 2) := by ring
    have hnonneg : 0 ≤ ((3 + r) * s ^ 2 - 1) ^ 2 * (4 - (3 + r) * s ^ 2) :=
      mul_nonneg (sq_nonneg _) (by nlinarith)
    linarith
  -- Step 2: `exp(6(γ^2 - γ₀^2)) ≥ 1 + 6(γ^2 - γ₀^2)` yields `4γ^2 / (3 e^{6γ^2} + 1) ≤ 4γ₀^2 - 2/3`
  have hgamma : 4 * γ ^ 2 * r / (3 + r) ≤ 4 * γ₀ ^ 2 - 2 / 3 := by
    have hdenom_pos : 0 < 3 + r := by linarith
    rw [div_le_iff₀ hdenom_pos]
    have hlin : 1 + 6 * (γ ^ 2 - γ₀ ^ 2) ≤ Real.exp (6 * γ ^ 2) * (18 * γ₀ ^ 2 - 3) := by
      have h1 := Real.add_one_le_exp (6 * (γ ^ 2 - γ₀ ^ 2))
      have hexp_split : Real.exp (6 * (γ ^ 2 - γ₀ ^ 2)) =
          Real.exp (6 * γ ^ 2) * Real.exp (-6 * γ₀ ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp_split, heq] at h1
      linarith
    have hr_inv : Real.exp (6 * γ ^ 2) * r = 1 := by
      rw [← Real.exp_add]; simp
    have hmul : (4 * γ₀ ^ 2 - 2 / 3) * (3 * Real.exp (6 * γ ^ 2) + 1) ≥ 4 * γ ^ 2 := by
      have h23 : (4 * γ₀ ^ 2 - 2 / 3) * (3 * Real.exp (6 * γ ^ 2)) =
          (2 / 3) * (Real.exp (6 * γ ^ 2) * (18 * γ₀ ^ 2 - 3)) := by ring
      linarith
    have hmul_r := mul_le_mul_of_nonneg_right hmul hr_pos.le
    calc
      4 * γ ^ 2 * r
        ≤ (4 * γ₀ ^ 2 - 2 / 3) * (3 * Real.exp (6 * γ ^ 2) + 1) * r := hmul_r
      _ = (4 * γ₀ ^ 2 - 2 / 3) * (3 * (Real.exp (6 * γ ^ 2) * r) + r) := by ring
      _ = (4 * γ₀ ^ 2 - 2 / 3) * (3 + r) := by rw [hr_inv]; ring
  -- Combine steps 1 and 2 to bound `(limitingEnergy)^2 ≤ 4 γ₀^2 - 2/3`
  have hEsq : (limitingEnergy 3 threeSpinSigma β γ) ^ 2 ≤ 4 * γ₀ ^ 2 - 2 / 3 := by
    rw [hE, mul_pow, mul_pow, ← Real.exp_nat_mul]
    have hexp6 : Real.exp ((2 : ℕ) * (-3 * γ ^ 2)) = r := by
      dsimp only [r]; congr 1; push_cast; ring
    rw [hexp6]
    have hstep : γ ^ 2 * r * (3 * s - (3 + r) * s ^ 3) ^ 2 ≤ γ ^ 2 * r * (4 / (3 + r)) :=
      mul_le_mul_of_nonneg_left hpoly (mul_nonneg (sq_nonneg _) hr_pos.le)
    calc
      γ ^ 2 * r * (3 * s - (3 + r) * s ^ 3) ^ 2
        ≤ γ ^ 2 * r * (4 / (3 + r)) := hstep
      _ = 4 * γ ^ 2 * r / (3 + r) := by ring
      _ ≤ 4 * γ₀ ^ 2 - 2 / 3 := hgamma
  have habs : |limitingEnergy 3 threeSpinSigma β γ| ≤ Real.sqrt (4 * γ₀ ^ 2 - 2 / 3) := by
    have hsq_rhs : (Real.sqrt (4 * γ₀ ^ 2 - 2 / 3)) ^ 2 = 4 * γ₀ ^ 2 - 2 / 3 :=
      Real.sq_sqrt hrad_pos.le
    exact le_of_sq_le_sq (by rw [sq_abs, hsq_rhs]; exact hEsq) (Real.sqrt_nonneg _)
  linarith [neg_abs_le (limitingEnergy 3 threeSpinSigma β γ)]

/-- **Exact Attainment of the Pure `3`-Spin Minimum (Section 3.2, lines 241–246)**:
With `γ₀ > 0` solving `exp(-6 γ₀^2) = 18 γ₀^2 - 3` and
`β₀ = -(1/4) arccos(1 - 1 / (9 γ₀^2))`, the limiting energy achieves its exact global minimum
`-√(4 γ₀^2 - 2/3)` at `(β₀, γ₀)` (and symmetrically at `(-β₀, -γ₀)`). -/
theorem limitingEnergy_three_spin_min_attained {γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    (heq : Real.exp (-6 * γ₀ ^ 2) = 18 * γ₀ ^ 2 - 3) :
    let β₀ : ℝ := -(1 / 4) * Real.arccos (1 - 1 / (9 * γ₀ ^ 2))
    limitingEnergy 3 threeSpinSigma β₀ γ₀ = -Real.sqrt (4 * γ₀ ^ 2 - 2 / 3) ∧
    limitingEnergy 3 threeSpinSigma (-β₀) (-γ₀) = -Real.sqrt (4 * γ₀ ^ 2 - 2 / 3) := by
  intro β₀
  have hx₀_gt : 1 / 6 < γ₀ ^ 2 := by
    have hpos : 0 < Real.exp (-6 * γ₀ ^ 2) := Real.exp_pos _
    linarith
  have hrad_pos : 0 < 4 * γ₀ ^ 2 - 2 / 3 := by linarith
  have harg_mem : 1 - 1 / (9 * γ₀ ^ 2) ∈ Set.Ioo (0 : ℝ) 1 := by
    have h9 : 3 / 2 < 9 * γ₀ ^ 2 := by linarith
    have hinv_lt : 1 / (9 * γ₀ ^ 2) < 2 / 3 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 3)]
      linarith
    have hinv_pos : 0 < 1 / (9 * γ₀ ^ 2) := by positivity
    exact ⟨by linarith, by linarith⟩
  have hcos4 : Real.cos (4 * β₀) = 1 - 1 / (9 * γ₀ ^ 2) := by
    dsimp only [β₀]
    rw [show 4 * (-(1 / 4) * Real.arccos (1 - 1 / (9 * γ₀ ^ 2))) =
      -Real.arccos (1 - 1 / (9 * γ₀ ^ 2)) by ring, Real.cos_neg,
      Real.cos_arccos (by linarith [harg_mem.1]) harg_mem.2.le]
  have hsin2_sq : Real.sin (2 * β₀) ^ 2 = 1 / (18 * γ₀ ^ 2) := by
    have hcos_dbl : Real.cos (4 * β₀) = 1 - 2 * Real.sin (2 * β₀) ^ 2 := by
      rw [show 4 * β₀ = 2 * (2 * β₀) by ring, Real.cos_two_mul']
      have := Real.sin_sq_add_cos_sq (2 * β₀)
      linarith
    have h2 : 2 * Real.sin (2 * β₀) ^ 2 = 1 / (9 * γ₀ ^ 2) := by linarith
    have hhalf : 1 / (18 * γ₀ ^ 2) = (1 / (9 * γ₀ ^ 2)) / 2 := by ring
    linarith
  have harc_pos : 0 < Real.arccos (1 - 1 / (9 * γ₀ ^ 2)) := by
    have hnn := Real.arccos_nonneg (1 - 1 / (9 * γ₀ ^ 2))
    refine lt_of_le_of_ne hnn fun h0 ↦ ?_
    have h1 := Real.cos_arccos (by linarith [harg_mem.1]) harg_mem.2.le
    rw [← h0, Real.cos_zero] at h1
    linarith [harg_mem.2]
  have harc_lt : Real.arccos (1 - 1 / (9 * γ₀ ^ 2)) < Real.pi / 2 := by
    have hle := Real.arccos_le_pi (1 - 1 / (9 * γ₀ ^ 2))
    by_contra hge
    push Not at hge
    have hcos_nonpos : Real.cos (Real.arccos (1 - 1 / (9 * γ₀ ^ 2))) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [Real.pi_pos])
    rw [Real.cos_arccos (by linarith [harg_mem.1]) harg_mem.2.le] at hcos_nonpos
    linarith [harg_mem.1]
  have hsin_neg : Real.sin (2 * β₀) < 0 := by
    dsimp only [β₀]
    rw [show 2 * (-(1 / 4) * Real.arccos (1 - 1 / (9 * γ₀ ^ 2))) =
      -(Real.arccos (1 - 1 / (9 * γ₀ ^ 2)) / 2) by ring, Real.sin_neg]
    have hpos : 0 < Real.sin (Real.arccos (1 - 1 / (9 * γ₀ ^ 2)) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    linarith
  have hE1 : limitingEnergy 3 threeSpinSigma β₀ γ₀ = -Real.sqrt (4 * γ₀ ^ 2 - 2 / 3) := by
    have hE_form : limitingEnergy 3 threeSpinSigma β₀ γ₀ =
        γ₀ * Real.exp (-3 * γ₀ ^ 2) * (2 * Real.sin (2 * β₀)) := by
      rw [limitingEnergy_three_spin]
      have hcos2 : Real.cos (2 * β₀) ^ 2 = 1 - Real.sin (2 * β₀) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq (2 * β₀)]
      have hexp9 : Real.exp (-9 * γ₀ ^ 2) = Real.exp (-3 * γ₀ ^ 2) * Real.exp (-6 * γ₀ ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hcos2, hexp9, heq]
      have hcube : Real.sin (2 * β₀) ^ 3 = Real.sin (2 * β₀) * Real.sin (2 * β₀) ^ 2 := by ring
      rw [hcube, hsin2_sq]
      have h18 : (18 * γ₀ ^ 2) ≠ 0 := by positivity
      field_simp [h18]
      ring
    have hE_neg : limitingEnergy 3 threeSpinSigma β₀ γ₀ ≤ 0 := by
      rw [hE_form]
      have h1 : 0 < γ₀ * Real.exp (-3 * γ₀ ^ 2) := mul_pos hγ₀ (Real.exp_pos _)
      nlinarith
    have hE_sq : (limitingEnergy 3 threeSpinSigma β₀ γ₀) ^ 2 = 4 * γ₀ ^ 2 - 2 / 3 := by
      rw [hE_form, mul_pow, mul_pow, mul_pow, ← Real.exp_nat_mul]
      have hexp6 : Real.exp ((2 : ℕ) * (-3 * γ₀ ^ 2)) = 18 * γ₀ ^ 2 - 3 := by
        rw [← heq]; congr 1; push_cast; ring
      rw [hexp6, hsin2_sq]
      have h18 : (18 * γ₀ ^ 2) ≠ 0 := by positivity
      field_simp [h18]
      ring
    have hneg_sq : (-limitingEnergy 3 threeSpinSigma β₀ γ₀) ^ 2 = 4 * γ₀ ^ 2 - 2 / 3 := by
      rw [neg_sq, hE_sq]
    have hpos_val : -limitingEnergy 3 threeSpinSigma β₀ γ₀ = Real.sqrt (4 * γ₀ ^ 2 - 2 / 3) := by
      rw [← hneg_sq, Real.sqrt_sq (by linarith)]
    linarith
  refine ⟨hE1, ?_⟩
  rw [← hE1, limitingEnergy_three_spin, limitingEnergy_three_spin]
  simp only [neg_sq, mul_neg, Real.sin_neg, Real.cos_neg]
  ring

/-- **Source-Discrepancy Witness (`main.tex:245`)**: At the minimizing parameters `(β_*, γ_*)`
of the pure `3`-spin model (`γ_* > 0`, `β_* = -(1/4) arccos(1 - 1/(9γ_*^2))`), the true
minimized energy `-√(4 γ_*^2 - 2/3)` is strictly negative, whereas the unsigned expression
`+√(4 γ_*^2 - 2/3)` printed in `main.tex:245` is strictly positive (corresponding to the global
maximum attained at `(-β_*, γ_*)`). -/
theorem three_spin_min_sign_counterexample {γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    (heq : Real.exp (-6 * γ₀ ^ 2) = 18 * γ₀ ^ 2 - 3) :
    let β₀ : ℝ := -(1 / 4) * Real.arccos (1 - 1 / (9 * γ₀ ^ 2))
    limitingEnergy 3 threeSpinSigma β₀ γ₀ < 0 ∧
    0 < Real.sqrt (4 * γ₀ ^ 2 - 2 / 3) ∧
    limitingEnergy 3 threeSpinSigma β₀ γ₀ ≠ Real.sqrt (4 * γ₀ ^ 2 - 2 / 3) ∧
    limitingEnergy 3 threeSpinSigma (-β₀) γ₀ = Real.sqrt (4 * γ₀ ^ 2 - 2 / 3) := by
  intro β₀
  have hmin := (limitingEnergy_three_spin_min_attained hγ₀ heq).1
  have hrad_pos : 0 < 4 * γ₀ ^ 2 - 2 / 3 := by
    have hpos : 0 < Real.exp (-6 * γ₀ ^ 2) := Real.exp_pos _
    linarith
  have hsqrt_pos : 0 < Real.sqrt (4 * γ₀ ^ 2 - 2 / 3) := Real.sqrt_pos.mpr hrad_pos
  have hodd : limitingEnergy 3 threeSpinSigma (-β₀) γ₀ =
      -limitingEnergy 3 threeSpinSigma β₀ γ₀ := by
    rw [limitingEnergy_three_spin, limitingEnergy_three_spin]
    simp only [mul_neg, Real.sin_neg, Real.cos_neg]
    ring
  refine ⟨by linarith, hsqrt_pos, by linarith, by rw [hodd, hmin, neg_neg]⟩

/-! ### Unconditional non-degenerate joint witnesses -/

/-- Unconditional non-degenerate witness inhabiting the SK model (`d = 2`, `σ = skSigma`,
`β = π/8`, `γ = -1/2`) for all `n` simultaneously, confirming nontrivial couplings at `n = 2`,
exact convergence of every `m`-th moment to `(-1/√(4e))^m ≠ 0`, concentration of measure, and
instance independence. -/
theorem nondegenerate_witness_SK :
    Nonempty (SpinSubset 2 2) ∧
    limitingEnergy 2 skSigma (Real.pi / 8) (-(1 / 2)) ≠ 0 ∧
    (∀ m : ℕ, Tendsto (fun n : ℕ ↦
      ∫ J, qaoaRealExpect (qaoaState n (mixedSpinHamiltonian n 2 J) (Real.pi / 8) (-(1 / 2)))
        ((scaledHamiltonian n 2 J) ^ m) ∂(couplingMeasure n 2 skSigma))
      atTop (𝓝 ((-(Real.sqrt (4 * Real.exp 1))⁻¹) ^ m))) ∧
    Tendsto (fun n : ℕ ↦
      variance (fun J ↦ qaoaRealExpect
        (qaoaState n (mixedSpinHamiltonian n 2 J) (Real.pi / 8) (-(1 / 2)))
        (scaledHamiltonian n 2 J)) (couplingMeasure n 2 skSigma))
      atTop (𝓝 0) := by
  refine ⟨⟨⟨Finset.univ, by decide, by decide⟩⟩, ?_, ?_, ?_⟩
  · rw [limitingEnergy_SK_min_pos]
    have hpos : 0 < (Real.sqrt (4 * Real.exp 1))⁻¹ := by positivity
    linarith
  · intro m
    rw [← limitingEnergy_SK_min_pos]
    exact tendsto_expected_mth_moment 2 skSigma (Real.pi / 8) (-(1 / 2)) m
  · exact tendsto_variance_expected_energy_zero 2 skSigma (Real.pi / 8) (-(1 / 2))

/-- Unconditional non-degenerate witness inhabiting the pure `3`-spin model (`d = 3`,
`σ = threeSpinSigma`) at its optimal parameters `(β_*, γ_*)`, confirming nontrivial `3`-body
couplings at `n = 3`, strictly negative optimal limiting energy, and full concentration of measure
plus instance independence. -/
theorem nondegenerate_witness_three_spin :
    ∃ (β₀ γ₀ : ℝ), 0 < γ₀ ∧ Real.exp (-6 * γ₀ ^ 2) = 18 * γ₀ ^ 2 - 3 ∧
      Nonempty (SpinSubset 3 3) ∧
      limitingEnergy 3 threeSpinSigma β₀ γ₀ = -Real.sqrt (4 * γ₀ ^ 2 - 2 / 3) ∧
      limitingEnergy 3 threeSpinSigma β₀ γ₀ < 0 ∧
      Tendsto (fun n : ℕ ↦
        variance (fun J ↦ qaoaRealExpect
          (qaoaState n (mixedSpinHamiltonian n 3 J) β₀ γ₀)
          (scaledHamiltonian n 3 J)) (couplingMeasure n 3 threeSpinSigma))
        atTop (𝓝 0) := by
  rcases existsUnique_three_spin_opt_gamma with ⟨γ₀, ⟨hγ₀, heq⟩, _⟩
  let β₀ : ℝ := -(1 / 4) * Real.arccos (1 - 1 / (9 * γ₀ ^ 2))
  have hmin := (limitingEnergy_three_spin_min_attained hγ₀ heq).1
  have hneg := (three_spin_min_sign_counterexample hγ₀ heq).1
  exact ⟨β₀, γ₀, hγ₀, heq, ⟨⟨Finset.univ, by decide, by decide⟩⟩, hmin, hneg,
    tendsto_variance_expected_energy_zero 3 threeSpinSigma β₀ γ₀⟩

end Papers.arxiv_2102_12043
