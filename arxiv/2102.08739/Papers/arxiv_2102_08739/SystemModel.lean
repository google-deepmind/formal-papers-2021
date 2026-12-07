module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingqing Wu, Xiaobo Zhou, Robert Schober,
   "IRS-Assisted Wireless Powered NOMA: Do We Really Need Different Phase Shifts in DL and UL?",
   arXiv:2102.08739 (v4), https://arxiv.org/abs/2102.08739. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Arg
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# IRS-Assisted Wireless Powered NOMA: System Model and Problem (P1)

Formalization of Section II (`System Model and Problem Formulation`, equations `(1)`--`(4)`) of
Qingqing Wu, Xiaobo Zhou, and Robert Schober, *IRS-Assisted Wireless Powered NOMA: Do We Really
Need Different Phase Shifts in DL and UL?* (arXiv:2102.08739v4), in Lean with standard axioms.

## Main declarations

- `Papers.«arxiv-2102.08739».IsUnitPhase` and `Papers.«arxiv-2102.08739».reflectMatrix`:
  unit-modulus IRS phase-shift vectors and diagonal reflection matrix, with angle representation
  `isUnitPhase_iff_exists_angles`.
- `Papers.«arxiv-2102.08739».cascadeChannel`, `Papers.«arxiv-2102.08739».effectiveChannel`,
  `Papers.«arxiv-2102.08739».effectiveChannel_eq_direct_add_reflect`,
  `Papers.«arxiv-2102.08739».harvestedEnergy`, and
  `Papers.«arxiv-2102.08739».harvestedEnergy_eq_effective`: cascade HAP--IRS--device channel,
  effective combined channel, and downlink harvested energy.
- `Papers.«arxiv-2102.08739».not_harvestedEnergy_eq_of_unconjugated_cascade`: concrete
  counterexample witnessing the conjugation typo in the definition of $\bm{q}_k$ on line 287.
- `Papers.«arxiv-2102.08739».userThroughput`, `Papers.«arxiv-2102.08739».sumThroughput`, and
  `Papers.«arxiv-2102.08739».sum_userThroughput_eq_sumThroughput`: uplink NOMA SIC user
  throughput and the telescoping sum-throughput identity.
- `Papers.«arxiv-2102.08739».IsP1Feasible`, `Papers.«arxiv-2102.08739».p1ValueSet`,
  `Papers.«arxiv-2102.08739».p1OptimalVal`, `Papers.«arxiv-2102.08739».IsOptimalP1`,
  `Papers.«arxiv-2102.08739».sumThroughput_le_upperBound_p1`, and
  `Papers.«arxiv-2102.08739».bddAbove_p1ValueSet`: optimization problem `(P1)`, feasibility,
  optimality, and uniform finite upper bound.

## Source correspondence

Corresponds to Section II (`System Model and Problem Formulation`, lines 258--319) of
`IRS_WPCN_NOMA2_two_column_arXive.tex` (`arXiv:2102.08739v4`):
- Section II-A, eq. `(1)` (`\label{eq3}`): `IsUnitPhase`, `reflectMatrix`, `cascadeChannel`,
  `effectiveChannel`, `harvestedEnergy`.
- Section II-A, eqs. `(2)`--`(3)` (`\label{eq6}`): `userThroughput`, `sumThroughput`,
  `sum_userThroughput_eq_sumThroughput`.
- Section II-B, eq. `(4)` (`\label{probm20}`): `IsP1Feasible`, `p1ValueSet`, `p1OptimalVal`,
  `IsOptimalP1`.

## Formalization notes

- **Line 287 ($\bm{q}_k$ conjugation)**: The source writes
  $\bm{q}_k = \bm{h}_{r,k}^H \mathrm{diag}(\bm{g})$ while taking $\bm{q}_k^H \bm{v}_0$ in
  eq. `(1)`. Interpreting $\bm{q}_k$ with entries $\overline{(\bm{h}_{r,k})_n} g_n$ and applying
  conjugate transpose $\bm{q}_k^H \bm{v}_0$ yields $\sum_n (\bm{h}_{r,k})_n \overline{g_n}
  (\bm{v}_0)_n$, which disagrees with $\bm{h}_{r,k}^H \mathrm{diag}(\bm{v}_0) \bm{g}$. The
  intended column vector is $\bm{q}_k = \mathrm{diag}(\bm{g})^H \bm{h}_{r,k}$ with entries
  $\overline{g_n} (\bm{h}_{r,k})_n$ (`cascadeChannel`), and
  `not_harvestedEnergy_eq_of_unconjugated_cascade` witnesses the discrepancy on $K = 1, N = 1$.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2102_08739

/-! ### Unit-Modulus IRS Phase-Shift Vectors and Reflection Matrix -/

/-- A complex vector in `EuclideanSpace ℂ (Fin N)` is a valid IRS phase-shift vector when every
coordinate has unit modulus. -/
def IsUnitPhase {N : ℕ} (v : EuclideanSpace ℂ (Fin N)) : Prop :=
  ∀ n : Fin N, ‖v n‖ = 1

lemma isUnitPhase_def {N : ℕ} (v : EuclideanSpace ℂ (Fin N)) :
    IsUnitPhase v = (∀ n : Fin N, ‖v n‖ = 1) := rfl

@[simp, grind =]
lemma isUnitPhase_iff {N : ℕ} (v : EuclideanSpace ℂ (Fin N)) :
    IsUnitPhase v ↔ ∀ n : Fin N, ‖v n‖ = 1 := Iff.rfl

/-- The all-ones vector is a unit-modulus IRS phase-shift vector. -/
theorem isUnitPhase_one {N : ℕ} :
    IsUnitPhase (WithLp.toLp 2 (fun _ : Fin N ↦ (1 : ℂ))) := by
  intro n
  simp

/-- Negation preserves the unit-modulus phase-shift property. -/
theorem IsUnitPhase.neg {N : ℕ} {v : EuclideanSpace ℂ (Fin N)} (hv : IsUnitPhase v) :
    IsUnitPhase (-v) := by
  intro n
  simp [hv n]

/-- Scaling by a unit-modulus complex number preserves the unit-modulus phase-shift property. -/
theorem IsUnitPhase.smul_unit {N : ℕ} {v : EuclideanSpace ℂ (Fin N)} (hv : IsUnitPhase v)
    {c : ℂ} (hc : ‖c‖ = 1) : IsUnitPhase (c • v) := by
  intro n
  simp [hc, hv n]

/-- A vector satisfies `IsUnitPhase` if and only if each coordinate has the form
`Complex.exp (θ n * Complex.I)` for some real phase angle `θ n`. -/
theorem isUnitPhase_iff_exists_angles {N : ℕ} (v : EuclideanSpace ℂ (Fin N)) :
    IsUnitPhase v ↔ ∃ θ : Fin N → ℝ, ∀ n, v n = Complex.exp (θ n * Complex.I) := by
  constructor
  · intro hv
    refine ⟨fun n ↦ (v n).arg, fun n ↦ ?_⟩
    have hmul := Complex.norm_mul_exp_arg_mul_I (v n)
    rw [hv n, Complex.ofReal_one, one_mul] at hmul
    exact hmul.symm
  · rintro ⟨θ, hθ⟩ n
    rw [hθ n]
    exact Complex.norm_exp_ofReal_mul_I (θ n)

/-- A vector satisfies `IsUnitPhase` if and only if each coordinate has the form
`Complex.exp (θ n * Complex.I)` with `θ n ∈ Set.Ico 0 (2 * Real.pi)`. -/
theorem isUnitPhase_iff_exists_angles_Ico {N : ℕ} (v : EuclideanSpace ℂ (Fin N)) :
    IsUnitPhase v ↔
      ∃ θ : Fin N → ℝ, (∀ n, 0 ≤ θ n ∧ θ n < 2 * Real.pi) ∧
        ∀ n, v n = Complex.exp (θ n * Complex.I) := by
  constructor
  · intro hv
    refine ⟨fun n ↦ if 0 ≤ (v n).arg then (v n).arg else (v n).arg + 2 * Real.pi, ?_, ?_⟩
    · intro n
      dsimp only
      have harg := Complex.arg_mem_Ioc (v n)
      split_ifs with h
      · exact ⟨h, lt_of_le_of_lt harg.2 (by linarith [Real.pi_pos])⟩
      · have hlt : (v n).arg < 0 := lt_of_not_ge h
        exact ⟨by linarith [harg.1], by linarith⟩
    · intro n
      dsimp only
      have hmul := Complex.norm_mul_exp_arg_mul_I (v n)
      rw [hv n, Complex.ofReal_one, one_mul] at hmul
      split_ifs with h
      · exact hmul.symm
      · push_cast
        rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
        exact hmul.symm
  · rintro ⟨θ, -, hθ⟩ n
    rw [hθ n]
    exact Complex.norm_exp_ofReal_mul_I (θ n)

/-- The diagonal IRS reflection matrix associated with a phase-shift vector `v`. -/
noncomputable def reflectMatrix {N : ℕ} (v : EuclideanSpace ℂ (Fin N)) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal v

lemma reflectMatrix_def {N : ℕ} (v : EuclideanSpace ℂ (Fin N)) :
    reflectMatrix v = Matrix.diagonal v := rfl

@[simp, grind =]
lemma reflectMatrix_apply {N : ℕ} (v : EuclideanSpace ℂ (Fin N)) (i j : Fin N) :
    reflectMatrix v i j = if i = j then v i else 0 := rfl

/-! ### Cascade Channel, Effective Channel, and Harvested Energy -/

/-- The cascade HAP--IRS--device channel vector with entries `star (g n) * hrk n`. -/
noncomputable def cascadeChannel {N : ℕ} (g hrk : EuclideanSpace ℂ (Fin N)) :
    EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 (fun n ↦ star (g n) * hrk n)

lemma cascadeChannel_def {N : ℕ} (g hrk : EuclideanSpace ℂ (Fin N)) :
    cascadeChannel g hrk = WithLp.toLp 2 (fun n ↦ star (g n) * hrk n) := rfl

@[simp, grind =]
lemma cascadeChannel_apply {N : ℕ} (g hrk : EuclideanSpace ℂ (Fin N)) (n : Fin N) :
    cascadeChannel g hrk n = star (g n) * hrk n := rfl

/-- The effective complex channel between the HAP and device `k` under IRS phase-shift vector
`v`, combining the direct link `star (hd k)` and the reflected link
`⟪cascadeChannel g (hr k), v⟫_ℂ`. -/
noncomputable def effectiveChannel {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (k : Fin K)
    (v : EuclideanSpace ℂ (Fin N)) : ℂ :=
  star (hd k) + ⟪cascadeChannel g (hr k), v⟫_ℂ

lemma effectiveChannel_def {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (k : Fin K)
    (v : EuclideanSpace ℂ (Fin N)) :
    effectiveChannel g hr hd k v = star (hd k) + ⟪cascadeChannel g (hr k), v⟫_ℂ := rfl

/-- The inner-product effective channel equals the direct-plus-reflection matrix formula
`star (hd k) + star (hr k).ofLp ⬝ᵥ (reflectMatrix v *ᵥ g.ofLp)`. -/
theorem effectiveChannel_eq_direct_add_reflect {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (k : Fin K)
    (v : EuclideanSpace ℂ (Fin N)) :
    effectiveChannel g hr hd k v =
      star (hd k) + star (hr k).ofLp ⬝ᵥ (reflectMatrix v *ᵥ g.ofLp) := by
  rw [effectiveChannel_def]
  congr 1
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, reflectMatrix_def, Matrix.mulVec_diagonal, Pi.star_apply,
    cascadeChannel_apply, star_mul, star_star]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  change v.ofLp n * (star ((hr k).ofLp n) * g.ofLp n) = star ((hr k).ofLp n) * (v.ofLp n * g.ofLp n)
  ring

/-- When the direct channel `hd` vanishes, scaling the IRS phase-shift vector by a unit-modulus
complex scalar leaves the effective channel magnitude unchanged. -/
theorem effectiveChannel_smul_unit {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (k : Fin K) (v : EuclideanSpace ℂ (Fin N))
    {c : ℂ} (hc : ‖c‖ = 1) :
    ‖effectiveChannel g hr 0 k (c • v)‖ = ‖effectiveChannel g hr 0 k v‖ := by
  simp only [effectiveChannel_def, Pi.zero_apply, star_zero, zero_add, inner_smul_right,
    norm_mul, hc, one_mul]

/-- Entrywise triangle-inequality upper bound on the effective channel magnitude under a
unit-modulus phase-shift vector. -/
theorem norm_effectiveChannel_le {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (k : Fin K)
    {v : EuclideanSpace ℂ (Fin N)} (hv : IsUnitPhase v) :
    ‖effectiveChannel g hr hd k v‖ ≤ ‖hd k‖ + ∑ n : Fin N, ‖hr k n‖ * ‖g n‖ := by
  rw [effectiveChannel_def]
  refine (norm_add_le _ _).trans ?_
  rw [norm_star]
  refine add_le_add le_rfl ?_
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
  simp only [Pi.star_apply, cascadeChannel_apply, star_mul, star_star, norm_mul, norm_star,
    hv n, one_mul]
  exact le_rfl

/-- Energy harvested at device `k` during downlink wireless power transfer of duration `τ₀`
and HAP transmit power `PA`. -/
noncomputable def harvestedEnergy {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    (PA τ₀ : ℝ) (v₀ : EuclideanSpace ℂ (Fin N)) (k : Fin K) : ℝ :=
  η k * PA * ‖star (hd k) + star (hr k).ofLp ⬝ᵥ (reflectMatrix v₀ *ᵥ g.ofLp)‖ ^ 2 * τ₀

lemma harvestedEnergy_def {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    (PA τ₀ : ℝ) (v₀ : EuclideanSpace ℂ (Fin N)) (k : Fin K) :
    harvestedEnergy g hr hd η PA τ₀ v₀ k =
      η k * PA * ‖star (hd k) + star (hr k).ofLp ⬝ᵥ (reflectMatrix v₀ *ᵥ g.ofLp)‖ ^ 2 * τ₀ := rfl

/-- The harvested energy expressed in terms of `effectiveChannel`. -/
theorem harvestedEnergy_eq_effective {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    (PA τ₀ : ℝ) (v₀ : EuclideanSpace ℂ (Fin N)) (k : Fin K) :
    harvestedEnergy g hr hd η PA τ₀ v₀ k =
      η k * PA * ‖effectiveChannel g hr hd k v₀‖ ^ 2 * τ₀ := by
  rw [harvestedEnergy_def, effectiveChannel_eq_direct_add_reflect]

/-- Witness to the conjugation discrepancy in the source definition of the cascade vector:
forming `qTilde` with entries `star (hr 0 n) * g n` and taking `⟪qTilde, v₀⟫_ℂ` disagrees with
the effective reflected channel gain `‖star (hd 0) + star (hr 0).ofLp ⬝ᵥ (reflectMatrix v₀ *ᵥ
g.ofLp)‖`. -/
theorem not_harvestedEnergy_eq_of_unconjugated_cascade :
    ∃ (g : EuclideanSpace ℂ (Fin 1)) (hr : Fin 1 → EuclideanSpace ℂ (Fin 1))
      (hd : Fin 1 → ℂ) (v₀ : EuclideanSpace ℂ (Fin 1)),
      IsUnitPhase v₀ ∧
      let qTilde : EuclideanSpace ℂ (Fin 1) :=
        WithLp.toLp 2 (fun n ↦ star (hr 0 n) * g n)
      ‖star (hd 0) + ⟪qTilde, v₀⟫_ℂ‖ ≠
        ‖star (hd 0) + star (hr 0).ofLp ⬝ᵥ (reflectMatrix v₀ *ᵥ g.ofLp)‖ := by
  refine ⟨WithLp.toLp 2 (fun _ ↦ Complex.I), fun _ ↦ WithLp.toLp 2 (fun _ ↦ 1),
    fun _ ↦ 1, WithLp.toLp 2 (fun _ ↦ Complex.I), ?_, ?_⟩
  · intro n
    simp
  · dsimp
    rw [PiLp.inner_apply, Fin.sum_univ_one]
    simp only [RCLike.inner_apply, dotProduct, Fin.sum_univ_one, reflectMatrix_def,
      Matrix.mulVec_diagonal]
    have hL : ‖star (1 : ℂ) + Complex.I * (starRingEnd ℂ) (star (1 : ℂ) * Complex.I)‖ = 2 := by
      simp [Complex.conj_I]
      norm_num
    have hR :
        ‖star (1 : ℂ) + star (fun _ : Fin 1 ↦ (1 : ℂ)) 0 * (Complex.I * Complex.I)‖ = 0 := by
      simp
    change ‖star (1 : ℂ) + Complex.I * (starRingEnd ℂ) (star (1 : ℂ) * Complex.I)‖ ≠
      ‖star (1 : ℂ) + star (fun _ : Fin 1 ↦ (1 : ℂ)) 0 * (Complex.I * Complex.I)‖
    rw [hL, hR]
    norm_num

/-! ### Uplink NOMA SIC Throughput and Sum Throughput -/

/-- Achievable uplink throughput (in bits/Hz) of device `k` under NOMA successive interference
cancellation in increasing index order, where devices `i > k` are treated as interference. -/
noncomputable def userThroughput {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (σSq τ₁ : ℝ)
    (p : Fin K → ℝ) (v₁ : EuclideanSpace ℂ (Fin N)) (k : Fin K) : ℝ :=
  τ₁ * Real.logb 2 (1 + (p k * ‖effectiveChannel g hr hd k v₁‖ ^ 2) /
    ((∑ i : Fin K with k < i, p i * ‖effectiveChannel g hr hd i v₁‖ ^ 2) + σSq))

lemma userThroughput_def {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (σSq τ₁ : ℝ)
    (p : Fin K → ℝ) (v₁ : EuclideanSpace ℂ (Fin N)) (k : Fin K) :
    userThroughput g hr hd σSq τ₁ p v₁ k =
      τ₁ * Real.logb 2 (1 + (p k * ‖effectiveChannel g hr hd k v₁‖ ^ 2) /
        ((∑ i : Fin K with k < i, p i * ‖effectiveChannel g hr hd i v₁‖ ^ 2) + σSq)) := rfl

/-- Zero uplink transmission duration yields zero achievable user throughput. -/
@[simp]
theorem userThroughput_zero_time {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (σSq : ℝ)
    (p : Fin K → ℝ) (v₁ : EuclideanSpace ℂ (Fin N)) (k : Fin K) :
    userThroughput g hr hd σSq 0 p v₁ k = 0 := by
  simp [userThroughput_def]

/-- Total achievable uplink sum throughput across all `K` devices. -/
noncomputable def sumThroughput {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (σSq τ₁ : ℝ)
    (p : Fin K → ℝ) (v₁ : EuclideanSpace ℂ (Fin N)) : ℝ :=
  τ₁ * Real.logb 2 (1 + (∑ k : Fin K, p k * ‖effectiveChannel g hr hd k v₁‖ ^ 2) / σSq)

lemma sumThroughput_def {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (σSq τ₁ : ℝ)
    (p : Fin K → ℝ) (v₁ : EuclideanSpace ℂ (Fin N)) :
    sumThroughput g hr hd σSq τ₁ p v₁ =
      τ₁ * Real.logb 2
        (1 + (∑ k : Fin K, p k * ‖effectiveChannel g hr hd k v₁‖ ^ 2) / σSq) := rfl

/-- Zero uplink transmission duration yields zero achievable sum throughput. -/
@[simp]
theorem sumThroughput_zero_time {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (σSq : ℝ)
    (p : Fin K → ℝ) (v₁ : EuclideanSpace ℂ (Fin N)) :
    sumThroughput g hr hd σSq 0 p v₁ = 0 := by
  simp [sumThroughput_def]

/-- The sum throughput is nonnegative whenever `0 ≤ τ₁`, `0 < σSq`, and `∀ k, 0 ≤ p k`. -/
theorem sumThroughput_nonneg {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) {σSq τ₁ : ℝ}
    {p : Fin K → ℝ} (v₁ : EuclideanSpace ℂ (Fin N))
    (hτ : 0 ≤ τ₁) (hσ : 0 < σSq) (hp : ∀ k, 0 ≤ p k) :
    0 ≤ sumThroughput g hr hd σSq τ₁ p v₁ := by
  rw [sumThroughput_def]
  have hsum : 0 ≤ ∑ k : Fin K, p k * ‖effectiveChannel g hr hd k v₁‖ ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hp k) (sq_nonneg _)
  have harg : 1 ≤ 1 + (∑ k : Fin K, p k * ‖effectiveChannel g hr hd k v₁‖ ^ 2) / σSq :=
    le_add_of_nonneg_right (div_nonneg hsum hσ.le)
  exact mul_nonneg hτ (Real.logb_nonneg one_lt_two harg)

/-- Telescoping NOMA SIC sum-rate identity: summing individual device throughputs equals the
joint uplink sum throughput when noise power `σSq > 0` and transmit powers are nonnegative. -/
theorem sum_userThroughput_eq_sumThroughput {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) {σSq : ℝ} (τ₁ : ℝ)
    {p : Fin K → ℝ} (v₁ : EuclideanSpace ℂ (Fin N)) (hσ : 0 < σSq) (hp : ∀ k, 0 ≤ p k) :
    ∑ k : Fin K, userThroughput g hr hd σSq τ₁ p v₁ k =
      sumThroughput g hr hd σSq τ₁ p v₁ := by
  let a : Fin K → ℝ := fun k ↦ p k * ‖effectiveChannel g hr hd k v₁‖ ^ 2
  have ha : ∀ k, 0 ≤ a k := fun k ↦ mul_nonneg (hp k) (sq_nonneg _)
  let tailSum : ℕ → ℝ := fun m ↦
    (∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ m ≤ i.1), a i) + σSq
  have htail_pos : ∀ m, 0 < tailSum m := fun m ↦
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ ha i) hσ
  have hfilter_lt : ∀ k : Fin K,
      Finset.univ.filter (fun i : Fin K ↦ k < i) =
        Finset.univ.filter (fun i : Fin K ↦ k.1 + 1 ≤ i.1) := by
    intro k
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Nat.succ_le_iff]
  have htail_step : ∀ k : Fin K, tailSum k.1 = a k + tailSum (k.1 + 1) := by
    intro k
    dsimp [tailSum]
    have hsplit : Finset.univ.filter (fun i : Fin K ↦ k.1 ≤ i.1) =
        insert k (Finset.univ.filter (fun i : Fin K ↦ k.1 + 1 ≤ i.1)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hk_not_mem : k ∉ Finset.univ.filter (fun i : Fin K ↦ k.1 + 1 ≤ i.1) := by
      simp
    rw [hsplit, Finset.sum_insert hk_not_mem, add_assoc]
  have hterm : ∀ k : Fin K,
      Real.logb 2 (1 + a k / ((∑ i : Fin K with k < i, a i) + σSq)) =
        Real.logb 2 (tailSum k.1) - Real.logb 2 (tailSum (k.1 + 1)) := by
    intro k
    have hlt : (∑ i : Fin K with k < i, a i) + σSq = tailSum (k.1 + 1) := by
      dsimp [tailSum]
      rw [hfilter_lt k]
    rw [hlt]
    have hpos1 := htail_pos (k.1 + 1)
    have hpos0 := htail_pos k.1
    have hfrac : 1 + a k / tailSum (k.1 + 1) = tailSum k.1 / tailSum (k.1 + 1) := by
      rw [htail_step k]
      field_simp [hpos1.ne']
      ring
    rw [hfrac, Real.logb_div hpos0.ne' hpos1.ne']
  have hsum_log : ∑ k : Fin K,
      Real.logb 2 (1 + a k / ((∑ i : Fin K with k < i, a i) + σSq)) =
        Real.logb 2 (tailSum 0) - Real.logb 2 (tailSum K) := by
    calc
      ∑ k : Fin K, Real.logb 2 (1 + a k / ((∑ i : Fin K with k < i, a i) + σSq))
          = ∑ k : Fin K, (Real.logb 2 (tailSum k.1) - Real.logb 2 (tailSum (k.1 + 1))) :=
        Finset.sum_congr rfl fun k _ ↦ hterm k
      _ = ∑ m ∈ Finset.range K,
            (Real.logb 2 (tailSum m) - Real.logb 2 (tailSum (m + 1))) :=
        Fin.sum_univ_eq_sum_range
          (fun m ↦ Real.logb 2 (tailSum m) - Real.logb 2 (tailSum (m + 1))) K
      _ = Real.logb 2 (tailSum 0) - Real.logb 2 (tailSum K) :=
        Finset.sum_range_sub' (fun m ↦ Real.logb 2 (tailSum m)) K
  have htail_zero : tailSum 0 = (∑ i : Fin K, a i) + σSq := by
    dsimp [tailSum]
    simp
  have htail_K : tailSum K = σSq := by
    dsimp [tailSum]
    have hempty : Finset.univ.filter (fun i : Fin K ↦ K ≤ i.1) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_le]
      exact i.isLt
    rw [hempty, Finset.sum_empty, zero_add]
  have hrhs : Real.logb 2 (tailSum 0) - Real.logb 2 (tailSum K) =
      Real.logb 2 (1 + (∑ i : Fin K, a i) / σSq) := by
    rw [← Real.logb_div (htail_pos 0).ne' (htail_pos K).ne', htail_zero, htail_K]
    congr 1
    field_simp [hσ.ne']
    ring
  calc
    ∑ k : Fin K, userThroughput g hr hd σSq τ₁ p v₁ k
        = ∑ k : Fin K, τ₁ * Real.logb 2 (1 + a k / ((∑ i : Fin K with k < i, a i) + σSq)) := rfl
    _ = τ₁ * ∑ k : Fin K, Real.logb 2 (1 + a k / ((∑ i : Fin K with k < i, a i) + σSq)) :=
      (Finset.mul_sum Finset.univ _ τ₁).symm
    _ = τ₁ * Real.logb 2 (1 + (∑ i : Fin K, a i) / σSq) := by rw [hsum_log, hrhs]
    _ = sumThroughput g hr hd σSq τ₁ p v₁ := rfl

/-! ### Problem `(P1)` Feasibility, Optimal Value, and Finite Upper Bound -/

/-- Feasibility predicate for the joint IRS phase-shift, time-allocation, and power-control
problem `(P1)`: energy causality, total time budget, nonnegativity, and unit-modulus phase
shifts in both downlink and uplink. -/
def IsP1Feasible {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    (PA Tmax τ₀ τ₁ : ℝ) (p : Fin K → ℝ) (v₀ v₁ : EuclideanSpace ℂ (Fin N)) : Prop :=
  (∀ k, p k * τ₁ ≤ η k * PA * ‖effectiveChannel g hr hd k v₀‖ ^ 2 * τ₀) ∧
    τ₀ + τ₁ ≤ Tmax ∧ 0 ≤ τ₀ ∧ 0 ≤ τ₁ ∧ (∀ k, 0 ≤ p k) ∧
    IsUnitPhase v₀ ∧ IsUnitPhase v₁

lemma isP1Feasible_def {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    (PA Tmax τ₀ τ₁ : ℝ) (p : Fin K → ℝ) (v₀ v₁ : EuclideanSpace ℂ (Fin N)) :
    IsP1Feasible g hr hd η PA Tmax τ₀ τ₁ p v₀ v₁ =
      ((∀ k, p k * τ₁ ≤ η k * PA * ‖effectiveChannel g hr hd k v₀‖ ^ 2 * τ₀) ∧
        τ₀ + τ₁ ≤ Tmax ∧ 0 ≤ τ₀ ∧ 0 ≤ τ₁ ∧ (∀ k, 0 ≤ p k) ∧
        IsUnitPhase v₀ ∧ IsUnitPhase v₁) := rfl

@[simp, grind =]
lemma isP1Feasible_iff {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    (PA Tmax τ₀ τ₁ : ℝ) (p : Fin K → ℝ) (v₀ v₁ : EuclideanSpace ℂ (Fin N)) :
    IsP1Feasible g hr hd η PA Tmax τ₀ τ₁ p v₀ v₁ ↔
      (∀ k, p k * τ₁ ≤ η k * PA * ‖effectiveChannel g hr hd k v₀‖ ^ 2 * τ₀) ∧
        τ₀ + τ₁ ≤ Tmax ∧ 0 ≤ τ₀ ∧ 0 ≤ τ₁ ∧ (∀ k, 0 ≤ p k) ∧
        IsUnitPhase v₀ ∧ IsUnitPhase v₁ := Iff.rfl

/-- Zero time allocation, zero transmit power, and all-ones phase shifts always form a feasible
point when `0 ≤ Tmax`. -/
theorem isP1Feasible_zero_witness {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    (PA : ℝ) {Tmax : ℝ} (hT : 0 ≤ Tmax) :
    IsP1Feasible g hr hd η PA Tmax 0 0 0
      (WithLp.toLp 2 (fun _ : Fin N ↦ (1 : ℂ)))
      (WithLp.toLp 2 (fun _ : Fin N ↦ (1 : ℂ))) := by
  refine ⟨fun _ ↦ by simp, by simpa using hT, le_rfl, le_rfl, fun _ ↦ le_rfl,
    isUnitPhase_one, isUnitPhase_one⟩

/-- Set of achievable sum throughputs over all feasible points of problem `(P1)`. -/
noncomputable def p1ValueSet {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    (PA σSq Tmax : ℝ) : Set ℝ :=
  {r : ℝ | ∃ (τ₀ τ₁ : ℝ) (p : Fin K → ℝ) (v₀ v₁ : EuclideanSpace ℂ (Fin N)),
    IsP1Feasible g hr hd η PA Tmax τ₀ τ₁ p v₀ v₁ ∧
    r = sumThroughput g hr hd σSq τ₁ p v₁}

lemma p1ValueSet_def {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    (PA σSq Tmax : ℝ) :
    p1ValueSet g hr hd η PA σSq Tmax =
      {r : ℝ | ∃ (τ₀ τ₁ : ℝ) (p : Fin K → ℝ) (v₀ v₁ : EuclideanSpace ℂ (Fin N)),
        IsP1Feasible g hr hd η PA Tmax τ₀ τ₁ p v₀ v₁ ∧
        r = sumThroughput g hr hd σSq τ₁ p v₁} := rfl

@[simp, grind =]
lemma mem_p1ValueSet_iff {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    (PA σSq Tmax r : ℝ) :
    r ∈ p1ValueSet g hr hd η PA σSq Tmax ↔
      ∃ (τ₀ τ₁ : ℝ) (p : Fin K → ℝ) (v₀ v₁ : EuclideanSpace ℂ (Fin N)),
        IsP1Feasible g hr hd η PA Tmax τ₀ τ₁ p v₀ v₁ ∧
        r = sumThroughput g hr hd σSq τ₁ p v₁ := Iff.rfl

/-- The achievable value set is nonempty (containing `0`) whenever `0 ≤ Tmax`. -/
theorem p1ValueSet_nonempty {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    (PA σSq : ℝ) {Tmax : ℝ} (hT : 0 ≤ Tmax) :
    (p1ValueSet g hr hd η PA σSq Tmax).Nonempty :=
  ⟨0, 0, 0, 0, WithLp.toLp 2 (fun _ : Fin N ↦ (1 : ℂ)),
    WithLp.toLp 2 (fun _ : Fin N ↦ (1 : ℂ)),
    isP1Feasible_zero_witness g hr hd η PA hT,
    (sumThroughput_zero_time g hr hd σSq 0 _).symm⟩

/-- Optimal value `sSup (p1ValueSet ...)` of problem `(P1)`. -/
noncomputable def p1OptimalVal {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    (PA σSq Tmax : ℝ) : ℝ :=
  sSup (p1ValueSet g hr hd η PA σSq Tmax)

lemma p1OptimalVal_def {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    (PA σSq Tmax : ℝ) :
    p1OptimalVal g hr hd η PA σSq Tmax = sSup (p1ValueSet g hr hd η PA σSq Tmax) := rfl

/-- Global optimality predicate for a tuple `(τ₀, τ₁, p, v₀, v₁)` in problem `(P1)`. -/
def IsOptimalP1 {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    (PA σSq Tmax τ₀ τ₁ : ℝ) (p : Fin K → ℝ) (v₀ v₁ : EuclideanSpace ℂ (Fin N)) : Prop :=
  IsP1Feasible g hr hd η PA Tmax τ₀ τ₁ p v₀ v₁ ∧
    ∀ τ₀' τ₁' p' v₀' v₁',
      IsP1Feasible g hr hd η PA Tmax τ₀' τ₁' p' v₀' v₁' →
      sumThroughput g hr hd σSq τ₁' p' v₁' ≤ sumThroughput g hr hd σSq τ₁ p v₁

lemma isOptimalP1_def {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    (PA σSq Tmax τ₀ τ₁ : ℝ) (p : Fin K → ℝ) (v₀ v₁ : EuclideanSpace ℂ (Fin N)) :
    IsOptimalP1 g hr hd η PA σSq Tmax τ₀ τ₁ p v₀ v₁ =
      (IsP1Feasible g hr hd η PA Tmax τ₀ τ₁ p v₀ v₁ ∧
        ∀ τ₀' τ₁' p' v₀' v₁',
          IsP1Feasible g hr hd η PA Tmax τ₀' τ₁' p' v₀' v₁' →
          sumThroughput g hr hd σSq τ₁' p' v₁' ≤ sumThroughput g hr hd σSq τ₁ p v₁) := rfl

@[simp, grind =]
lemma isOptimalP1_iff {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    (PA σSq Tmax τ₀ τ₁ : ℝ) (p : Fin K → ℝ) (v₀ v₁ : EuclideanSpace ℂ (Fin N)) :
    IsOptimalP1 g hr hd η PA σSq Tmax τ₀ τ₁ p v₀ v₁ ↔
      IsP1Feasible g hr hd η PA Tmax τ₀ τ₁ p v₀ v₁ ∧
        ∀ τ₀' τ₁' p' v₀' v₁',
          IsP1Feasible g hr hd η PA Tmax τ₀' τ₁' p' v₀' v₁' →
          sumThroughput g hr hd σSq τ₁' p' v₁' ≤ sumThroughput g hr hd σSq τ₁ p v₁ := Iff.rfl

/-- Any globally optimal tuple achieves `p1OptimalVal`. -/
theorem sumThroughput_eq_p1OptimalVal_of_isOptimalP1 {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    {PA σSq Tmax τ₀ τ₁ : ℝ} {p : Fin K → ℝ} {v₀ v₁ : EuclideanSpace ℂ (Fin N)}
    (hopt : IsOptimalP1 g hr hd η PA σSq Tmax τ₀ τ₁ p v₀ v₁) :
    sumThroughput g hr hd σSq τ₁ p v₁ = p1OptimalVal g hr hd η PA σSq Tmax := by
  rw [p1OptimalVal_def]
  have hmem : sumThroughput g hr hd σSq τ₁ p v₁ ∈ p1ValueSet g hr hd η PA σSq Tmax :=
    ⟨τ₀, τ₁, p, v₀, v₁, hopt.1, rfl⟩
  have hbdd : BddAbove (p1ValueSet g hr hd η PA σSq Tmax) :=
    ⟨sumThroughput g hr hd σSq τ₁ p v₁, by
      rintro r ⟨τ₀', τ₁', p', v₀', v₁', hfeas', rfl⟩
      exact hopt.2 τ₀' τ₁' p' v₀' v₁' hfeas'⟩
  exact (le_csSup hbdd hmem).antisymm (csSup_le ⟨_, hmem⟩ fun r ⟨τ₀', τ₁', p', v₀', v₁',
    hfeas', hr'⟩ ↦ hr'.symm ▸ hopt.2 τ₀' τ₁' p' v₀' v₁' hfeas')

/-- Explicit uniform finite upper bound on `sumThroughput` over all feasible points of `(P1)`. -/
theorem sumThroughput_le_upperBound_p1 {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    {PA σSq Tmax : ℝ} (hη : ∀ k, 0 ≤ η k) (hPA : 0 ≤ PA) (hσ : 0 < σSq) (hT : 0 ≤ Tmax)
    {τ₀ τ₁ : ℝ} {p : Fin K → ℝ} {v₀ v₁ : EuclideanSpace ℂ (Fin N)}
    (hfeas : IsP1Feasible g hr hd η PA Tmax τ₀ τ₁ p v₀ v₁) :
    sumThroughput g hr hd σSq τ₁ p v₁ ≤
      (∑ k : Fin K, η k * PA * (‖hd k‖ + ∑ n : Fin N, ‖hr k n‖ * ‖g n‖) ^ 4 * Tmax) /
        (σSq * Real.log 2) := by
  rcases hfeas with ⟨hec, hsumT, hτ₀, hτ₁, hp, hv₀, hv₁⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hbound_nonneg :
      0 ≤ (∑ k : Fin K, η k * PA * (‖hd k‖ + ∑ n : Fin N, ‖hr k n‖ * ‖g n‖) ^ 4 * Tmax) /
        (σSq * Real.log 2) := by
    refine div_nonneg (Finset.sum_nonneg fun k _ ↦ ?_) (mul_pos hσ hlog2).le
    exact mul_nonneg (mul_nonneg (mul_nonneg (hη k) hPA) (by positivity)) hT
  rcases hτ₁.eq_or_lt with rfl | hτ₁_pos
  · simp [hbound_nonneg]
  · let M : Fin K → ℝ := fun k ↦ ‖hd k‖ + ∑ n : Fin N, ‖hr k n‖ * ‖g n‖
    have hM_nonneg : ∀ k, 0 ≤ M k := fun k ↦
      add_nonneg (norm_nonneg _)
        (Finset.sum_nonneg fun n _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have hterm_le : ∀ k, p k * ‖effectiveChannel g hr hd k v₁‖ ^ 2 ≤
        (η k * PA * M k ^ 4 * Tmax) / τ₁ := by
      intro k
      have heff₀ : ‖effectiveChannel g hr hd k v₀‖ ^ 2 ≤ M k ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (effectiveChannel g hr hd k v₀), hM_nonneg k])
          (norm_effectiveChannel_le g hr hd k hv₀)
      have heff₁ : ‖effectiveChannel g hr hd k v₁‖ ^ 2 ≤ M k ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (effectiveChannel g hr hd k v₁), hM_nonneg k])
          (norm_effectiveChannel_le g hr hd k hv₁)
      have hτ₀_le : τ₀ ≤ Tmax := by linarith
      have hpτ₁ : p k * τ₁ ≤ η k * PA * M k ^ 2 * Tmax := by
        refine (hec k).trans ?_
        exact mul_le_mul (mul_le_mul_of_nonneg_left heff₀ (mul_nonneg (hη k) hPA)) hτ₀_le hτ₀
          (mul_nonneg (mul_nonneg (hη k) hPA) (sq_nonneg _))
      have hmul :
          p k * ‖effectiveChannel g hr hd k v₁‖ ^ 2 * τ₁ ≤ η k * PA * M k ^ 4 * Tmax := by
        calc
          p k * ‖effectiveChannel g hr hd k v₁‖ ^ 2 * τ₁
              = (p k * τ₁) * ‖effectiveChannel g hr hd k v₁‖ ^ 2 := by ring
          _ ≤ (η k * PA * M k ^ 2 * Tmax) * M k ^ 2 :=
            mul_le_mul hpτ₁ heff₁ (sq_nonneg _)
              (mul_nonneg (mul_nonneg (mul_nonneg (hη k) hPA) (sq_nonneg _)) hT)
          _ = η k * PA * M k ^ 4 * Tmax := by ring
      exact (le_div_iff₀ hτ₁_pos).2 hmul
    have hsum_le : ∑ k : Fin K, p k * ‖effectiveChannel g hr hd k v₁‖ ^ 2 ≤
        (∑ k : Fin K, η k * PA * M k ^ 4 * Tmax) / τ₁ := by
      rw [Finset.sum_div]
      exact Finset.sum_le_sum fun k _ ↦ hterm_le k
    let S : ℝ := ∑ k : Fin K, p k * ‖effectiveChannel g hr hd k v₁‖ ^ 2
    have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ mul_nonneg (hp k) (sq_nonneg _)
    have hlogb_le : Real.logb 2 (1 + S / σSq) ≤ (S / σSq) / Real.log 2 := by
      rw [Real.logb]
      refine div_le_div_of_nonneg_right ?_ hlog2.le
      have h1pos : 0 < 1 + S / σSq := by positivity
      linarith [Real.log_le_sub_one_of_pos h1pos]
    have hcancel : ∀ x : ℝ, τ₁ * (((x / τ₁) / σSq) / Real.log 2) = x / (σSq * Real.log 2) := by
      intro x
      field_simp [hτ₁_pos.ne', hσ.ne', hlog2.ne']
    calc
      sumThroughput g hr hd σSq τ₁ p v₁
          = τ₁ * Real.logb 2 (1 + S / σSq) := rfl
      _ ≤ τ₁ * ((S / σSq) / Real.log 2) := mul_le_mul_of_nonneg_left hlogb_le hτ₁_pos.le
      _ ≤ τ₁ * ((((∑ k : Fin K, η k * PA * M k ^ 4 * Tmax) / τ₁) / σSq) / Real.log 2) := by
        gcongr
      _ = (∑ k : Fin K, η k * PA * M k ^ 4 * Tmax) / (σSq * Real.log 2) := hcancel _

/-- The achievable value set of `(P1)` is bounded above when `0 ≤ PA`, `0 < σSq`, `0 ≤ Tmax`,
and `∀ k, 0 ≤ η k`. -/
theorem bddAbove_p1ValueSet {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    {PA σSq Tmax : ℝ} (hη : ∀ k, 0 ≤ η k) (hPA : 0 ≤ PA) (hσ : 0 < σSq) (hT : 0 ≤ Tmax) :
    BddAbove (p1ValueSet g hr hd η PA σSq Tmax) := by
  refine ⟨(∑ k : Fin K, η k * PA * (‖hd k‖ + ∑ n : Fin N, ‖hr k n‖ * ‖g n‖) ^ 4 * Tmax) /
    (σSq * Real.log 2), ?_⟩
  rintro r ⟨τ₀, τ₁, p, v₀, v₁, hfeas, rfl⟩
  exact sumThroughput_le_upperBound_p1 g hr hd η hη hPA hσ hT hfeas

/-- The optimal value of `(P1)` is nonnegative when `0 ≤ PA`, `0 < σSq`, `0 ≤ Tmax`, and
`∀ k, 0 ≤ η k`. -/
theorem p1OptimalVal_nonneg {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    {PA σSq Tmax : ℝ} (hη : ∀ k, 0 ≤ η k) (hPA : 0 ≤ PA) (hσ : 0 < σSq) (hT : 0 ≤ Tmax) :
    0 ≤ p1OptimalVal g hr hd η PA σSq Tmax := by
  rw [p1OptimalVal_def]
  have hmem : (0 : ℝ) ∈ p1ValueSet g hr hd η PA σSq Tmax :=
    ⟨0, 0, 0, WithLp.toLp 2 (fun _ : Fin N ↦ (1 : ℂ)),
      WithLp.toLp 2 (fun _ : Fin N ↦ (1 : ℂ)),
      isP1Feasible_zero_witness g hr hd η PA hT,
      (sumThroughput_zero_time g hr hd σSq 0 _).symm⟩
  exact le_csSup (bddAbove_p1ValueSet g hr hd η hη hPA hσ hT) hmem

/-- Every feasible tuple's sum throughput is bounded above by `p1OptimalVal`. -/
theorem sumThroughput_le_p1OptimalVal {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    {PA σSq Tmax τ₀ τ₁ : ℝ} (hη : ∀ k, 0 ≤ η k) (hPA : 0 ≤ PA) (hσ : 0 < σSq) (hT : 0 ≤ Tmax)
    {p : Fin K → ℝ} {v₀ v₁ : EuclideanSpace ℂ (Fin N)}
    (hfeas : IsP1Feasible g hr hd η PA Tmax τ₀ τ₁ p v₀ v₁) :
    sumThroughput g hr hd σSq τ₁ p v₁ ≤ p1OptimalVal g hr hd η PA σSq Tmax :=
  le_csSup (bddAbove_p1ValueSet g hr hd η hη hPA hσ hT) ⟨τ₀, τ₁, p, v₀, v₁, hfeas, rfl⟩

/-- Non-degeneracy witness: problem `(P1)` admits a feasible tuple with strictly positive
sum throughput for `K = 1, N = 1` under positive system parameters. -/
theorem exists_isP1Feasible_pos_sumThroughput :
    ∃ (g : EuclideanSpace ℂ (Fin 1)) (hr : Fin 1 → EuclideanSpace ℂ (Fin 1)) (hd : Fin 1 → ℂ)
      (η : Fin 1 → ℝ) (PA σSq Tmax τ₀ τ₁ : ℝ) (p : Fin 1 → ℝ)
      (v₀ v₁ : EuclideanSpace ℂ (Fin 1)),
      0 < PA ∧ 0 < σSq ∧ 0 < Tmax ∧ (∀ k, 0 < η k) ∧
        IsP1Feasible g hr hd η PA Tmax τ₀ τ₁ p v₀ v₁ ∧
        0 < sumThroughput g hr hd σSq τ₁ p v₁ := by
  let u : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℂ))
  refine ⟨u, fun _ ↦ u, 0, fun _ ↦ 1, 1, 1, 2, 1, 1, fun _ ↦ 1, u, u,
    one_pos, one_pos, two_pos, fun _ ↦ one_pos, ?_, ?_⟩
  · refine ⟨fun k ↦ ?_, by norm_num, zero_le_one, zero_le_one, fun _ ↦ zero_le_one,
      isUnitPhase_one, isUnitPhase_one⟩
    have heff : effectiveChannel u (fun _ : Fin 1 ↦ u) 0 k u = 1 := by
      simp [effectiveChannel_def, PiLp.inner_apply, u]
    simp [heff]
  · have heff : effectiveChannel u (fun _ : Fin 1 ↦ u) 0 (0 : Fin 1) u = 1 := by
      simp [effectiveChannel_def, PiLp.inner_apply, u]
    rw [sumThroughput_def, Fin.sum_univ_one]
    simp only [heff, norm_one, one_pow, mul_one, div_one, one_mul]
    rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.logb_self_eq_one one_lt_two]
    exact one_pos

/-- Non-degeneracy witness: problem `(P1)` admits a feasible tuple with nonzero direct channels
(`hd ≠ 0`), strictly positive user and sum throughputs, and nontrivial NOMA interference for
`K = 2, N = 2` under positive system parameters. -/
theorem exists_isP1Feasible_nontrivial_pos_sumThroughput :
    ∃ (g : EuclideanSpace ℂ (Fin 2)) (hr : Fin 2 → EuclideanSpace ℂ (Fin 2)) (hd : Fin 2 → ℂ)
      (η : Fin 2 → ℝ) (PA σSq Tmax τ₀ τ₁ : ℝ) (p : Fin 2 → ℝ)
      (v₀ v₁ : EuclideanSpace ℂ (Fin 2)),
      hd ≠ 0 ∧ 0 < PA ∧ 0 < σSq ∧ 0 < Tmax ∧ (∀ k, 0 < η k ∧ η k ≤ 1) ∧
        IsP1Feasible g hr hd η PA Tmax τ₀ τ₁ p v₀ v₁ ∧
        (∀ k, 0 < userThroughput g hr hd σSq τ₁ p v₁ k) ∧
        0 < sumThroughput g hr hd σSq τ₁ p v₁ := by
  let u : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (fun _ ↦ (1 : ℂ))
  let hr : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun _ ↦ u
  let hd : Fin 2 → ℂ := fun _ ↦ 1
  let η : Fin 2 → ℝ := fun _ ↦ 1
  let p : Fin 2 → ℝ := fun _ ↦ 9
  have hhd : hd ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have heff : ∀ k : Fin 2, effectiveChannel u hr hd k u = 3 := by
    intro k
    rw [effectiveChannel_def, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [cascadeChannel_apply, RCLike.inner_apply, starRingEnd_apply, u, hr, hd]
    norm_num
  have hnorm3 : ‖(3 : ℂ)‖ ^ 2 = 9 := by norm_num
  refine ⟨u, hr, hd, η, 1, 1, 2, 1, 1, p, u, u,
    hhd, one_pos, one_pos, two_pos, fun _ ↦ ⟨one_pos, le_rfl⟩, ?_, ?_, ?_⟩
  · refine ⟨fun k ↦ ?_, by norm_num, zero_le_one, zero_le_one, fun _ ↦ by norm_num,
      isUnitPhase_one, isUnitPhase_one⟩
    rw [heff k, hnorm3]
    norm_num [p, η]
  · rw [Fin.forall_fin_two]
    constructor
    · rw [userThroughput_def, Finset.sum_filter, Fin.sum_univ_two, heff 0, heff 1, hnorm3]
      simp only [p, one_mul]
      exact Real.logb_pos one_lt_two (by norm_num)
    · rw [userThroughput_def, Finset.sum_filter, Fin.sum_univ_two, heff 1, hnorm3]
      simp only [p, one_mul]
      exact Real.logb_pos one_lt_two (by norm_num)
  · rw [sumThroughput_def, Fin.sum_univ_two, heff 0, heff 1, hnorm3]
    simp only [p, one_mul]
    exact Real.logb_pos one_lt_two (by norm_num)

end Papers.arxiv_2102_08739
