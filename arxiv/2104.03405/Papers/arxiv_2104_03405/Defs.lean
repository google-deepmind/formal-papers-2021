module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Shulga, "Rational approximations to
   two irrational numbers", arXiv:2104.03405, https://arxiv.org/abs/2104.03405, DOI:
   https://doi.org/10.2140/moscow.2022.11.1. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.ContinuedFractions.Evaluation
public import PaperLib.Dynamics.Circle.Ostrowski
public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.NumberTheory.DiophantineApproximation.BestApproximation.Lagrange
public import Mathlib.NumberTheory.Real.GoldenRatio

import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# Core Definitions and Continued-Fraction Preliminaries for `arXiv:2104.03405v2`

Defines the constants $\tau, \phi, K, C$, the irrationality measure function
$\psi_\xi(t) = \min_{1 \le q \le t} \|q\xi\|$, the reciprocal difference
$d_{\alpha,\beta}(t) = \psi_\beta(t)^{-1} - \psi_\alpha(t)^{-1}$, and canonical continued-fraction
convergent and tail helpers on top of `Real.distInt`, `Real.convergent`, `Real.goldenRatio`,
`Dynamics.cfIter`, `Dynamics.cfPartQuotNat`, `Dynamics.convDen`, and `Dynamics.convDenPred`,
all proved under standard Lean axioms.

## Main declarations

- `tau`, `phi`, `moshK`, `shulgaC`: golden-ratio and Moshchevitin/Shulga constants and their
  algebraic identities and inequalities.
- `irrationalityMeasure`, `diffRecip`: irrationality measure function $\psi_\xi(t)$ and
  reciprocal difference $d_{\alpha,\beta}(t)$.
- `irrationalityMeasure_le_inv`, `irrationalityMeasure_eq_abs_convergent`,
  `inv_irrationalityMeasure_eq_cfIter`, `inv_irrationalityMeasure_eq_succ_add_div`:
  Dirichlet/Minkowski bound, convergent realization, and tail representations.
- `cfXi`, `cfXi_inv_eq`, `cfXi_ratio`: values $\xi_n = \psi_\xi(q_n)$ and ratio identity
  $\xi_{n-1} / \xi_n = \alpha_{n+1}$.

## Source correspondence

- `main.tex` (`arXiv:2104.03405v2`; ``,
  ``, ``, ``, ``, ``,
  ``, ``, ``): all definitions and core continued-fraction
  identities in Sections 1 and 2.

## Formalization Notes

None.
-/

public section

open Filter GenContFract Dynamics

namespace Papers.arxiv_2104_03405

/-! ### Constants and Algebraic Bounds -/

section Constants

/-- Golden ratio `τ = (√5 + 1) / 2` (`Real.goldenRatio`). -/
noncomputable def tau : ℝ := Real.goldenRatio

/-- Positive inverse golden ratio `φ = (√5 - 1) / 2 = τ⁻¹`. -/
noncomputable def phi : ℝ := (√5 - 1) / 2

/-- Moshchevitin's constant `K = √τ - 1`. -/
noncomputable def moshK : ℝ := √tau - 1

/-- Shulga's optimal constant `C = √5 * (1 - √φ)`. -/
noncomputable def shulgaC : ℝ := √5 * (1 - √phi)

/-- Definitional equality for `tau`. -/
theorem tau_def : tau = Real.goldenRatio := by rfl

/-- Definitional equality for `phi`. -/
theorem phi_def : phi = (√5 - 1) / 2 := by rfl

/-- Definitional equality for `moshK`. -/
theorem moshK_def : moshK = √tau - 1 := by rfl

/-- Definitional equality for `shulgaC`. -/
theorem shulgaC_def : shulgaC = √5 * (1 - √phi) := by rfl

/-- `tau = (1 + √5) / 2`. -/
theorem tau_eq : tau = (1 + √5) / 2 := by rw [tau_def, Real.goldenRatio]

/-- `0 < tau`. -/
theorem tau_pos : 0 < tau := by rw [tau_def]; exact Real.goldenRatio_pos

/-- `1 < tau`. -/
theorem one_lt_tau : 1 < tau := by rw [tau_def]; exact Real.one_lt_goldenRatio

/-- `tau < 2`. -/
theorem tau_lt_two : tau < 2 := by rw [tau_def]; exact Real.goldenRatio_lt_two

/-- `tau ^ 2 = tau + 1`. -/
theorem tau_sq : tau ^ 2 = tau + 1 := by rw [tau_def]; exact Real.goldenRatio_sq

/-- `tau⁻¹ = phi`. -/
theorem tau_inv_eq_phi : tau⁻¹ = phi := by
  rw [tau_def, phi_def, Real.inv_goldenRatio, Real.goldenConj]; ring

/-- `tau * phi = 1`. -/
theorem tau_mul_phi : tau * phi = 1 := by
  rw [← tau_inv_eq_phi, mul_inv_cancel₀ tau_pos.ne']

/-- `phi * tau = 1`. -/
theorem phi_mul_tau : phi * tau = 1 := by
  rw [mul_comm, tau_mul_phi]

/-- `phi = tau - 1`. -/
theorem phi_eq_tau_sub_one : phi = tau - 1 := by
  rw [tau_def, phi_def, Real.goldenRatio]; ring

/-- `tau + phi = √5`. -/
theorem tau_add_phi : tau + phi = √5 := by
  rw [tau_def, phi_def, Real.goldenRatio]; ring

/-- `0 < phi`. -/
theorem phi_pos : 0 < phi := by
  rw [← tau_inv_eq_phi]; exact inv_pos.mpr tau_pos

/-- `phi < 1`. -/
theorem phi_lt_one : phi < 1 := by
  rw [← tau_inv_eq_phi]; exact inv_lt_one_of_one_lt₀ one_lt_tau

/-- `1 / 2 < phi`. -/
theorem one_half_lt_phi : 1 / 2 < phi := by
  rw [← tau_inv_eq_phi, ← one_div]
  exact one_div_lt_one_div_of_lt tau_pos tau_lt_two

/-- `phi = (1 + phi)⁻¹`. -/
theorem phi_eq_inv_one_add_phi : phi = (1 + phi)⁻¹ := by
  have h1 : 1 + phi = tau := by linarith [phi_eq_tau_sub_one]
  rw [h1, tau_inv_eq_phi]

/-- `phi` is irrational. -/
theorem irrational_phi : Irrational phi := by
  rw [phi_eq_tau_sub_one, tau_def]
  simpa using Real.goldenRatio_irrational.sub_intCast 1

/-- `0 < moshK`. -/
theorem moshK_pos : 0 < moshK := by
  rw [moshK_def]
  have h1 : 1 < √tau := by
    rw [Real.lt_sqrt (by norm_num)]; linarith [one_lt_tau]
  linarith

/-- `shulgaC = moshK * (√tau + tau ^ (-3 / 2 : ℝ))`. -/
theorem shulgaC_eq_moshK_mul : shulgaC = moshK * (√tau + tau ^ (-3 / 2 : ℝ)) := by
  have hτ : 0 < tau := tau_pos
  have hs : 0 < √tau := Real.sqrt_pos.mpr hτ
  have hφ : √phi = (√tau)⁻¹ := by rw [← tau_inv_eq_phi, Real.sqrt_inv]
  have hrpow : tau ^ (-3 / 2 : ℝ) = (√tau)⁻¹ * tau⁻¹ := by
    have h1 : (-3 / 2 : ℝ) = (-1 / 2 : ℝ) + (-1 : ℝ) := by ring
    rw [h1, Real.rpow_add hτ, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hτ.le,
      ← Real.sqrt_eq_rpow, Real.rpow_neg_one]
  set s := √tau
  have hs2 : s ^ 2 = tau := Real.sq_sqrt hτ.le
  rw [shulgaC_def, moshK_def, hφ, hrpow, ← tau_add_phi, ← tau_inv_eq_phi]
  change (tau + tau⁻¹) * (1 - s⁻¹) = (s - 1) * (s + s⁻¹ * tau⁻¹)
  rw [← hs2]
  field_simp [hs.ne']

/-- `0 < shulgaC`. -/
theorem shulgaC_pos : 0 < shulgaC := by
  rw [shulgaC_def]
  have hlt : √phi < 1 := by simpa using Real.sqrt_lt_sqrt phi_pos.le phi_lt_one
  exact mul_pos (Real.sqrt_pos.mpr (by norm_num)) (sub_pos.mpr hlt)

/-- `moshK < shulgaC`. -/
theorem moshK_lt_shulgaC : moshK < shulgaC := by
  rw [shulgaC_eq_moshK_mul]
  have h1 : 1 < √tau := by rw [Real.lt_sqrt (by norm_num)]; linarith [one_lt_tau]
  have h2 : 0 < tau ^ (-3 / 2 : ℝ) := Real.rpow_pos_of_pos tau_pos _
  nlinarith [moshK_pos]

/-- `2 * shulgaC < 1`. -/
theorem two_mul_shulgaC_lt_one : 2 * shulgaC < 1 := by
  rw [shulgaC_def]
  have hs5 : (2 : ℝ) < √5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq : (2 * √5 - 1) ^ 2 < (2 * √5 * √phi) ^ 2 := by
    have hphi : √phi ^ 2 = phi := Real.sq_sqrt phi_pos.le
    have hs5sq : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have h31 : (31 : ℝ) < 14 * √5 := by nlinarith [show (31 : ℝ) ^ 2 < (14 * √5) ^ 2 by nlinarith]
    calc (2 * √5 - 1) ^ 2 = 4 * √5 ^ 2 - 4 * √5 + 1 := by ring
      _ = 21 - 4 * √5 := by rw [hs5sq]; ring
      _ < 10 * √5 - 10 := by linarith
      _ = 20 * phi := by rw [phi_def]; ring
      _ = 4 * √5 ^ 2 * √phi ^ 2 := by rw [hs5sq, hphi]; ring
      _ = (2 * √5 * √phi) ^ 2 := by ring
  have hlt : 2 * √5 - 1 < 2 * √5 * √phi :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  linarith

/-- `shulgaC < 1 / 2`. -/
theorem shulgaC_lt_half : shulgaC < 1 / 2 := by linarith [two_mul_shulgaC_lt_one]

/-- `shulgaC < phi`. -/
theorem shulgaC_lt_phi : shulgaC < phi := shulgaC_lt_half.trans one_half_lt_phi

/-- `1 < tau - shulgaC`. -/
theorem one_lt_tau_sub_shulgaC : 1 < tau - shulgaC := by
  linarith [phi_eq_tau_sub_one, shulgaC_lt_phi]

end Constants

/-! ### Irrationality Measure Function and Reciprocal Difference -/

section IrrationalityMeasure

private lemma one_le_floor_of_one_le {t : ℝ} (ht : 1 ≤ t) : 1 ≤ ⌊t⌋₊ :=
  Nat.le_floor (by exact_mod_cast ht)

/-- Irrationality measure function `ψ_ξ(t) = min_{1 ≤ q ≤ t} ‖q ξ‖` for `t ≥ 1` (`0` for
`t < 1`). -/
noncomputable def irrationalityMeasure (ξ t : ℝ) : ℝ :=
  if ht : 1 ≤ t then
    (Finset.Icc 1 ⌊t⌋₊).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, one_le_floor_of_one_le ht⟩⟩
      fun q ↦ Real.distInt (q * ξ)
  else 0

/-- Definitional formula for `irrationalityMeasure`. -/
theorem irrationalityMeasure_def (ξ t : ℝ) :
    irrationalityMeasure ξ t =
      if ht : 1 ≤ t then
        (Finset.Icc 1 ⌊t⌋₊).inf'
          ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_floor (by exact_mod_cast ht)⟩⟩
          fun q ↦ Real.distInt (q * ξ)
      else 0 := by rfl

/-- `irrationalityMeasure ξ t = 0` when `t < 1`. -/
@[simp, grind =]
theorem irrationalityMeasure_of_lt_one (ξ : ℝ) {t : ℝ} (ht : t < 1) :
    irrationalityMeasure ξ t = 0 := by
  rw [irrationalityMeasure_def]
  split_ifs with h
  · exact absurd (ht.trans_le h) (lt_irrefl _)
  · rfl

/-- `irrationalityMeasure ξ t ≤ Real.distInt (q * ξ)` for every integer `1 ≤ q ≤ t`. -/
theorem irrationalityMeasure_le_distInt (ξ : ℝ) {t : ℝ} (ht : 1 ≤ t) {q : ℕ}
    (hq1 : 1 ≤ q) (hqt : (q : ℝ) ≤ t) :
    irrationalityMeasure ξ t ≤ Real.distInt (q * ξ) := by
  rw [irrationalityMeasure_def]
  split_ifs
  exact Finset.inf'_le (fun r : ℕ ↦ Real.distInt ((r : ℝ) * ξ))
    (Finset.mem_Icc.mpr ⟨hq1, Nat.le_floor hqt⟩)

/-- For `1 ≤ t`, `irrationalityMeasure ξ t` is attained at some `1 ≤ q ≤ ⌊t⌋₊`. -/
theorem exists_nat_eq_irrationalityMeasure (ξ : ℝ) {t : ℝ} (ht : 1 ≤ t) :
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ t ∧ irrationalityMeasure ξ t = Real.distInt (q * ξ) := by
  have hfl : 1 ≤ ⌊t⌋₊ := one_le_floor_of_one_le ht
  obtain ⟨q, hqmem, hqeq⟩ :=
    Finset.exists_mem_eq_inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hfl⟩⟩
      fun r : ℕ ↦ Real.distInt ((r : ℝ) * ξ)
  rcases Finset.mem_Icc.mp hqmem with ⟨hq1, hqt⟩
  refine ⟨q, hq1, (Nat.le_floor_iff (by linarith)).mp hqt, ?_⟩
  rw [irrationalityMeasure_def]
  split_ifs
  exact hqeq

/-- `irrationalityMeasure ξ t` depends only on `⌊t⌋₊` for `1 ≤ t`. -/
theorem irrationalityMeasure_eq_floor (ξ : ℝ) {t : ℝ} (ht : 1 ≤ t) :
    irrationalityMeasure ξ t = irrationalityMeasure ξ (⌊t⌋₊ : ℝ) := by
  have hfl : (1 : ℝ) ≤ (⌊t⌋₊ : ℝ) := by exact_mod_cast one_le_floor_of_one_le ht
  refine le_antisymm ?_ ?_
  · obtain ⟨q, hq1, hqt, hq⟩ := exists_nat_eq_irrationalityMeasure ξ hfl
    rw [hq]
    have hqt' : (q : ℝ) ≤ t := hqt.trans (Nat.floor_le (by linarith))
    exact irrationalityMeasure_le_distInt ξ ht hq1 hqt'
  · obtain ⟨q, hq1, hqt, hq⟩ := exists_nat_eq_irrationalityMeasure ξ ht
    rw [hq]
    have hqt' : (q : ℝ) ≤ (⌊t⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor hqt
    exact irrationalityMeasure_le_distInt ξ hfl hq1 hqt'

/-- Nonnegativity of `irrationalityMeasure ξ t`. -/
theorem irrationalityMeasure_nonneg (ξ t : ℝ) : 0 ≤ irrationalityMeasure ξ t := by
  by_cases ht : 1 ≤ t
  · obtain ⟨_, _, _, h⟩ := exists_nat_eq_irrationalityMeasure ξ ht
    rw [h]; exact Real.distInt_nonneg _
  · rw [irrationalityMeasure_of_lt_one ξ (lt_of_not_ge ht)]

/-- Antitonicity of `irrationalityMeasure ξ` on `[1, ∞)`. -/
theorem irrationalityMeasure_antitone (ξ : ℝ) {t₁ t₂ : ℝ} (ht₁ : 1 ≤ t₁) (hle : t₁ ≤ t₂) :
    irrationalityMeasure ξ t₂ ≤ irrationalityMeasure ξ t₁ := by
  obtain ⟨q, hq1, hqt, hq⟩ := exists_nat_eq_irrationalityMeasure ξ ht₁
  rw [hq]
  exact irrationalityMeasure_le_distInt ξ (ht₁.trans hle) hq1 (hqt.trans hle)

/-- For irrational `ξ` and `1 ≤ t`, `0 < irrationalityMeasure ξ t`. -/
theorem irrationalityMeasure_pos {ξ : ℝ} (hξ : Irrational ξ) {t : ℝ} (ht : 1 ≤ t) :
    0 < irrationalityMeasure ξ t := by
  obtain ⟨q, hq1, _, hq⟩ := exists_nat_eq_irrationalityMeasure ξ ht
  rw [hq]
  refine lt_of_le_of_ne (Real.distInt_nonneg _) fun h0 ↦ ?_
  obtain ⟨m, hm⟩ := Real.distInt_eq_zero_iff.mp h0.symm
  exact hξ.ne_rat ((m : ℚ) / q) (by
    push_cast
    rw [eq_div_iff (by exact_mod_cast (by omega : q ≠ 0)), mul_comm, hm])

/-- Integer-shift invariance of `irrationalityMeasure`. -/
theorem irrationalityMeasure_add_intCast (ξ : ℝ) (m : ℤ) (t : ℝ) :
    irrationalityMeasure (ξ + m) t = irrationalityMeasure ξ t := by
  by_cases ht : 1 ≤ t
  · refine le_antisymm ?_ ?_
    · obtain ⟨q, hq1, hqt, hq⟩ := exists_nat_eq_irrationalityMeasure ξ ht
      rw [hq, show Real.distInt ((q : ℝ) * ξ) = Real.distInt ((q : ℝ) * (ξ + m)) by
        rw [mul_add, ← Int.cast_natCast q, ← Int.cast_mul, Real.distInt_add_intCast]]
      exact irrationalityMeasure_le_distInt (ξ + m) ht hq1 hqt
    · obtain ⟨q, hq1, hqt, hq⟩ := exists_nat_eq_irrationalityMeasure (ξ + m) ht
      rw [hq, show Real.distInt ((q : ℝ) * (ξ + m)) = Real.distInt ((q : ℝ) * ξ) by
        rw [mul_add, ← Int.cast_natCast q, ← Int.cast_mul, Real.distInt_add_intCast]]
      exact irrationalityMeasure_le_distInt ξ ht hq1 hqt
  · simp [irrationalityMeasure_of_lt_one _ (lt_of_not_ge ht)]

/-- Negation invariance of `irrationalityMeasure`. -/
theorem irrationalityMeasure_neg (ξ t : ℝ) :
    irrationalityMeasure (-ξ) t = irrationalityMeasure ξ t := by
  by_cases ht : 1 ≤ t
  · refine le_antisymm ?_ ?_
    · obtain ⟨q, hq1, hqt, hq⟩ := exists_nat_eq_irrationalityMeasure ξ ht
      rw [hq, ← Real.distInt_neg, ← mul_neg]
      exact irrationalityMeasure_le_distInt (-ξ) ht hq1 hqt
    · obtain ⟨q, hq1, hqt, hq⟩ := exists_nat_eq_irrationalityMeasure (-ξ) ht
      rw [hq, mul_neg, Real.distInt_neg]
      exact irrationalityMeasure_le_distInt ξ ht hq1 hqt
  · simp [irrationalityMeasure_of_lt_one _ (lt_of_not_ge ht)]

/-- Minkowski/Dirichlet upper bound: `ψ_ξ(t) ≤ 1 / t` for `t ≥ 1`. -/
theorem irrationalityMeasure_le_inv (ξ : ℝ) {t : ℝ} (ht : 1 ≤ t) :
    irrationalityMeasure ξ t ≤ 1 / t := by
  have hfl : 0 < ⌊t⌋₊ := one_le_floor_of_one_le ht
  obtain ⟨k, hk0, hkle, hkabs⟩ := Real.exists_nat_abs_mul_sub_round_le ξ hfl
  have hkt : (k : ℝ) ≤ t := (Nat.le_floor_iff (by linarith)).mp hkle
  have hlt : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
  calc irrationalityMeasure ξ t
      ≤ Real.distInt ((k : ℝ) * ξ) := irrationalityMeasure_le_distInt ξ ht hk0 hkt
    _ = |(k : ℝ) * ξ - round ((k : ℝ) * ξ)| := Real.distInt_def _
    _ ≤ 1 / ((⌊t⌋₊ : ℝ) + 1) := hkabs
    _ ≤ 1 / t := one_div_le_one_div_of_le (by linarith) hlt.le

/-- Reciprocal difference `d_{α,β}(t) = ψ_β(t)⁻¹ - ψ_α(t)⁻¹`. -/
noncomputable def diffRecip (α β t : ℝ) : ℝ :=
  (irrationalityMeasure β t)⁻¹ - (irrationalityMeasure α t)⁻¹

/-- Definitional formula for `diffRecip`. -/
theorem diffRecip_def (α β t : ℝ) :
    diffRecip α β t = (irrationalityMeasure β t)⁻¹ - (irrationalityMeasure α t)⁻¹ := by rfl

/-- `|diffRecip α β t| = |(irrationalityMeasure α t)⁻¹ - (irrationalityMeasure β t)⁻¹|`. -/
theorem abs_diffRecip_eq (α β t : ℝ) :
    |diffRecip α β t| = |(irrationalityMeasure α t)⁻¹ - (irrationalityMeasure β t)⁻¹| := by
  rw [diffRecip_def, abs_sub_comm]

/-- Negation symmetry `-diffRecip α β t = diffRecip β α t`. -/
theorem neg_diffRecip (α β t : ℝ) : -diffRecip α β t = diffRecip β α t := by
  rw [diffRecip_def, diffRecip_def]; ring

end IrrationalityMeasure

/-! ### Continued-Fraction Convergents, Tails, and Exact Formulas -/

section ContinuedFractionAPI

/-- Strict growth of `convDen` from index `1` onward for irrational `ξ`. -/
theorem convDen_lt_succ_of_pos {ξ : ℝ} (hξ : Irrational ξ) {n : ℕ} (hn : 1 ≤ n) :
    convDen ξ n < convDen ξ (n + 1) := by
  rcases n with _ | k
  · omega
  · rw [show k + 1 + 1 = k + 2 by omega, convDen_add_two]
    have h1 := one_le_cfPartQuotNat_succ hξ (k + 1)
    have hq : 1 ≤ convDen ξ (k + 1) := one_le_convDen hξ (k + 1)
    have hp : 1 ≤ convDen ξ k := one_le_convDen hξ k
    nlinarith

/-- Strict monotonicity of `n ↦ convDen ξ n` for `1 ≤ n`. -/
theorem convDen_lt_of_pos_lt {ξ : ℝ} (hξ : Irrational ξ) {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    convDen ξ m < convDen ξ n := by
  induction hmn with
  | refl => exact convDen_lt_succ_of_pos hξ hm
  | step hlt ih =>
    have hb : 1 ≤ _ := Nat.le_of_lt (hm.trans_lt hlt)
    exact lt_trans ih (convDen_lt_succ_of_pos hξ hb)

/-- Injectivity of `convDen ξ` on `{n | 1 ≤ n}`. -/
theorem convDen_inj_of_pos {ξ : ℝ} (hξ : Irrational ξ) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (heq : convDen ξ m = convDen ξ n) : m = n := by
  rcases lt_trichotomy m n with h | rfl | h
  · exact absurd heq (convDen_lt_of_pos_lt hξ hm h).ne
  · rfl
  · exact absurd heq.symm (convDen_lt_of_pos_lt hξ hn h).ne

/-- Every convergent denominator `convDen ξ n` tends to `∞`. -/
theorem tendsto_convDen {ξ : ℝ} (hξ : Irrational ξ) :
    Tendsto (fun n ↦ convDen ξ n) atTop atTop := by
  have h := Real.tendsto_den_convergent hξ
  simpa [den_convergent_eq_convDen hξ] using h

/-- `convDen ξ n` is monotone in `n`. -/
theorem convDen_mono {ξ : ℝ} (hξ : Irrational ξ) : Monotone (convDen ξ) := by
  intro m n hmn
  simpa [den_convergent_eq_convDen hξ] using Real.monotone_den_convergent ξ hmn

/-- For `t ≥ 1` and irrational `ξ`, there is a largest index `r` with `convDen ξ r ≤ t`,
satisfying `convDen ξ r ≤ t < convDen ξ (r + 1)`. -/
theorem exists_convDen_interval {ξ : ℝ} (hξ : Irrational ξ) {t : ℝ} (ht : 1 ≤ t) :
    ∃ r : ℕ, (convDen ξ r : ℝ) ≤ t ∧ t < (convDen ξ (r + 1) : ℝ) := by
  classical
  have hlim : ∃ N : ℕ, t < (convDen ξ N : ℝ) := by
    obtain ⟨M, hM⟩ := exists_nat_gt t
    obtain ⟨N, hN⟩ := (tendsto_convDen hξ).eventually_ge_atTop M |>.exists
    exact ⟨N, hM.trans_le (by exact_mod_cast hN)⟩
  have hN0 : Nat.find hlim ≠ 0 := fun h0 ↦ by
    have hN := Nat.find_spec hlim
    rw [h0, convDen_zero, Nat.cast_one] at hN
    linarith
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hN0
  have hr' : Nat.find hlim = r + 1 := hr
  have hr_le : ¬(t < (convDen ξ r : ℝ)) :=
    Nat.find_min hlim (hr ▸ Nat.lt_succ_self r)
  have hr_lt : t < (convDen ξ (r + 1) : ℝ) := hr' ▸ Nat.find_spec hlim
  exact ⟨r, le_of_not_gt hr_le, hr_lt⟩

/-- Every `n ≥ 1` has `1 < cfIter ξ (n + 1)` and exact continued fraction recurrence
`cfIter ξ (k + 1) = cfPartQuotNat ξ (k + 1) + (cfIter ξ (k + 2))⁻¹`. -/
theorem cfIter_succ_eq_add_inv {ξ : ℝ} (hξ : Irrational ξ) (k : ℕ) :
    cfIter ξ (k + 1) = (cfPartQuotNat ξ (k + 1) : ℝ) + (cfIter ξ (k + 2))⁻¹ := by
  have hpos : (0 : ℝ) ≤ cfIter ξ (k + 1) := by linarith [one_lt_cfIter_succ hξ k]
  have hfl : (⌊cfIter ξ (k + 1)⌋ : ℝ) = (cfPartQuotNat ξ (k + 1) : ℝ) := by
    rw [cfPartQuotNat_def, cfPartQuot_def, ← Int.cast_natCast,
      Int.toNat_of_nonneg (Int.floor_nonneg.mpr hpos)]
  have hfr : Int.fract (cfIter ξ (k + 1)) = (cfIter ξ (k + 2))⁻¹ := by
    rw [show cfIter ξ (k + 2) = (Int.fract (cfIter ξ (k + 1)))⁻¹ from cfIter_succ ξ (k + 1),
      inv_inv]
  linarith [Int.floor_add_fract (cfIter ξ (k + 1))]

/-- Tail `1`-based digit sequence `k ↦ if k = 0 then 0 else cfPartQuotNat ξ k` agrees with
`cfDigit (Int.fract ξ)`. -/
theorem cfDigit_fract_eq_cfPartQuotNat (ξ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    cfDigit (Int.fract ξ) k = cfPartQuotNat ξ k := by
  rcases k with _ | m
  · omega
  · rw [cfDigit_succ, cfPartQuotNat_succ]

/-- `cfDenSeq (cfDigit (Int.fract ξ)) n = convDen ξ n` for all `ξ : ℝ` and `n : ℕ`. -/
theorem cfDenSeq_cfDigit_fract (ξ : ℝ) (n : ℕ) :
    cfDenSeq (cfDigit (Int.fract ξ)) n = convDen ξ n := by
  rw [cfDenSeq_def, convDen_def]
  refine cfDen_congr fun j _ ↦ ?_
  rw [cfDigit_succ, cfPartQuotNat_succ]

/-- For irrational `ξ`, `Int.fract ξ = infEvalInt 0 (cfDigit (Int.fract ξ))`. -/
theorem fract_eq_infEvalInt_cfDigit {ξ : ℝ} (hξ : Irrational ξ) :
    Int.fract ξ = infEvalInt 0 (cfDigit (Int.fract ξ)) := by
  have hx : Int.fract ξ ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  exact eq_infEvalInt_of_one_le_cfDigit hx fun n hn ↦ by
    rw [cfDigit_fract_eq_cfPartQuotNat ξ hn]
    rcases n with _ | m
    · omega
    · exact one_le_cfPartQuotNat_succ hξ m

private lemma cfDenSeq_pred_eq_convDenPred (ξ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    cfDenSeq (cfDigit (Int.fract ξ)) (n - 1) = convDenPred ξ n := by
  rcases n with _ | k
  · omega
  · rw [Nat.succ_sub_one, convDenPred_succ, cfDenSeq_cfDigit_fract]

private lemma num_convergent_eq_add {ξ : ℝ} (hξ : Irrational ξ) {n : ℕ} (hn : 1 ≤ n) :
    (ξ.convergent n).num =
      ⌊ξ⌋ * (convDen ξ n : ℤ) + (cfNumSeq (cfDigit (Int.fract ξ)) n : ℤ) := by
  set x := Int.fract ξ
  set a := cfDigit x
  have hx_mem : x ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hx_irr : Irrational x := hξ.sub_intCast ⌊ξ⌋
  have ha : ∀ j, 1 ≤ j → 1 ≤ a j := fun j hj ↦ by
    dsimp only [a, x]
    rw [cfDigit_fract_eq_cfPartQuotNat ξ hj]
    rcases j with _ | m
    · omega
    · exact one_le_cfPartQuotNat_succ hξ m
  have hconv_add : ξ.convergent n = (⌊ξ⌋ : ℚ) + x.convergent n := by
    rcases n with _ | k
    · omega
    · rw [Real.convergent_succ, Real.convergent_succ, Int.floor_fract,
        Int.cast_zero, zero_add, Int.fract_fract]
  have hden_x : (x.convergent n).den = convDen ξ n := by
    rw [den_convergent_eq_convDen hx_irr n, convDen_def, convDen_def]
    exact cfDen_congr fun j _ ↦ by
      rw [cfPartQuotNat_succ, cfPartQuotNat_succ, Int.fract_fract]
  have hq_ge2 : (2 : ℝ) ≤ convDen ξ (n + 1) := by
    have h1 : 1 ≤ convDen ξ n := one_le_convDen hξ n
    have hlt : convDen ξ n < convDen ξ (n + 1) := convDen_lt_succ_of_pos hξ hn
    exact_mod_cast (by omega : 2 ≤ convDen ξ (n + 1))
  have hq_ne : convDen ξ n ≠ 0 := by have := one_le_convDen hξ n; omega
  have hq_pos : (0 : ℝ) < convDen ξ n := by exact_mod_cast one_le_convDen hξ n
  have hden_x1 : (x.convergent (n + 1)).den = convDen ξ (n + 1) := by
    rw [den_convergent_eq_convDen hx_irr (n + 1), convDen_def, convDen_def]
    exact cfDen_congr fun j _ ↦ by
      rw [cfPartQuotNat_succ, cfPartQuotNat_succ, Int.fract_fract]
  have herr1 : |(convDen ξ n : ℝ) * x - ((x.convergent n).num : ℝ)| < 1 / 2 := by
    have hsub := Real.abs_sub_convergent_le x n
    have hne : |x - (x.convergent n : ℝ)| ≠ 1 / ((convDen ξ n : ℝ) * convDen ξ (n + 1)) := by
      intro heq
      have hrat : ∃ r : ℚ, x = r := by
        rcases abs_cases (x - (x.convergent n : ℝ)) with ⟨hpos, _⟩ | ⟨hneg, _⟩
        · refine ⟨x.convergent n + 1 / ((convDen ξ n : ℚ) * convDen ξ (n + 1)), ?_⟩
          push_cast; linarith
        · refine ⟨x.convergent n - 1 / ((convDen ξ n : ℚ) * convDen ξ (n + 1)), ?_⟩
          push_cast; linarith
      obtain ⟨r, hr⟩ := hrat
      exact hx_irr.ne_rat r hr
    rw [hden_x, hden_x1] at hsub
    have hlt := lt_of_le_of_ne hsub hne
    have hmul : |(convDen ξ n : ℝ) * x - ((x.convergent n).num : ℝ)| =
        (convDen ξ n : ℝ) * |x - (x.convergent n : ℝ)| := by
      have h1 : (convDen ξ n : ℝ) * x - ((x.convergent n).num : ℝ) =
          (convDen ξ n : ℝ) * (x - (x.convergent n : ℝ)) := by
        rw [Rat.cast_def, hden_x, mul_sub, mul_div_cancel₀ _ hq_pos.ne']
      rw [h1, abs_mul, abs_of_pos hq_pos]
    rw [hmul]
    calc (convDen ξ n : ℝ) * |x - (x.convergent n : ℝ)|
        < (convDen ξ n : ℝ) * (1 / ((convDen ξ n : ℝ) * convDen ξ (n + 1))) :=
          mul_lt_mul_of_pos_left hlt hq_pos
      _ = 1 / (convDen ξ (n + 1) : ℝ) := by field_simp [hq_pos.ne']
      _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hq_ge2
  have herr2 : |(convDen ξ n : ℝ) * x - (cfNumSeq a n : ℝ)| < 1 / 2 := by
    have hsub := sub_cfNumSeq_div_cfDenSeq_eq_gaussMap hx_mem hn fun k hk _ ↦ ha k hk
    have ht_pos : 0 < gaussMap^[n] x := by
      have h1 : 1 ≤ cfDigit x (n + 1) := ha (n + 1) (by omega)
      exact (one_le_cfDigit_succ_iff hx_mem n).mp h1
    have ht_lt1 : gaussMap^[n] x < 1 := (iterate_gaussMap_mem_Ico hx_mem n).2
    have hqn1_ge1 : (1 : ℝ) ≤ cfDenSeq a (n - 1) := by
      exact_mod_cast one_le_cfDenSeq (a := a) (n := n - 1) fun j hj _ ↦ ha j hj
    have hq_ge1 : (1 : ℝ) ≤ convDen ξ n := by exact_mod_cast one_le_convDen hξ n
    rw [show cfDenSeq a n = convDen ξ n from cfDenSeq_cfDigit_fract ξ n] at hsub
    have hD : (convDen ξ n : ℝ) + gaussMap^[n] x * cfDenSeq a (n - 1) > 0 := by positivity
    have hmul : |(convDen ξ n : ℝ) * x - (cfNumSeq a n : ℝ)| =
        gaussMap^[n] x / ((convDen ξ n : ℝ) + gaussMap^[n] x * cfDenSeq a (n - 1)) := by
      have h1 : (convDen ξ n : ℝ) * x - (cfNumSeq a n : ℝ) =
          (convDen ξ n : ℝ) * (x - (cfNumSeq a n : ℝ) / convDen ξ n) := by
        field_simp [hq_pos.ne']
      rw [h1, hsub, abs_mul, abs_of_pos hq_pos, abs_div, abs_mul, abs_pow, abs_neg, abs_one,
        one_pow, one_mul, abs_of_pos ht_pos, abs_of_pos (mul_pos hq_pos hD)]
      field_simp [hq_pos.ne', hD.ne']
    rw [hmul, div_lt_iff₀ hD]
    nlinarith
  have hdiff : |(((x.convergent n).num : ℤ) - (cfNumSeq a n : ℤ) : ℝ)| < 1 := by
    calc |(((x.convergent n).num : ℤ) - (cfNumSeq a n : ℤ) : ℝ)|
        = |((convDen ξ n : ℝ) * x - (cfNumSeq a n : ℝ)) -
            ((convDen ξ n : ℝ) * x - ((x.convergent n).num : ℝ))| := by push_cast; ring_nf
      _ ≤ |(convDen ξ n : ℝ) * x - (cfNumSeq a n : ℝ)| +
            |(convDen ξ n : ℝ) * x - ((x.convergent n).num : ℝ)| := abs_sub _ _
      _ < 1 / 2 + 1 / 2 := add_lt_add herr2 herr1
      _ = 1 := by norm_num
  have hpeq : (x.convergent n).num = (cfNumSeq a n : ℤ) :=
    sub_eq_zero.mp (Int.abs_lt_one_iff.mp (by exact_mod_cast hdiff))
  have hrat_eq : ξ.convergent n =
      ((⌊ξ⌋ * (convDen ξ n : ℤ) + (cfNumSeq a n : ℤ) : ℤ) : ℚ) / (convDen ξ n : ℚ) := by
    rw [hconv_add]
    have hxq : x.convergent n = ((cfNumSeq a n : ℤ) : ℚ) / (convDen ξ n : ℚ) := by
      rw [← hpeq, ← hden_x]; exact (Rat.num_div_den (x.convergent n)).symm
    rw [hxq]
    have hq0 : (convDen ξ n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq_ne
    field_simp [hq0]
    push_cast; ring
  rw [hrat_eq]
  have hcop : Nat.Coprime
      (⌊ξ⌋ * (convDen ξ n : ℤ) + (cfNumSeq a n : ℤ)).natAbs (convDen ξ n) := by
    have hic := isCoprime_cfNumSeqInt_cfDenSeq ⌊ξ⌋ a n
    have ha0 : a 0 = 0 := cfDigit_zero x
    have hnum_eq : cfNumSeqInt ⌊ξ⌋ a n = ⌊ξ⌋ * (convDen ξ n : ℤ) + (cfNumSeq a n : ℤ) := by
      rw [cfNumSeqInt_def, cfNumSeq_def, ha0, zero_mul, zero_add]
      dsimp only [a, x]
      rw [cfDenSeq_cfDigit_fract]
    rw [hnum_eq] at hic
    dsimp only [a, x] at hic
    rw [cfDenSeq_cfDigit_fract] at hic
    exact Int.isCoprime_iff_gcd_eq_one.mp hic
  exact Rat.num_div_eq_of_coprime (by exact_mod_cast one_le_convDen hξ n) hcop

/-- Exact linear-form error of the `n`-th convergent:
`|q_n(ξ) * ξ - p_n(ξ)| = 1 / (q_n(ξ) * α_{n+1}(ξ) + q_{n-1}(ξ))`. -/
theorem abs_convDen_mul_sub_num_eq_inv {ξ : ℝ} (hξ : Irrational ξ) (n : ℕ) :
    |(convDen ξ n : ℝ) * ξ - (ξ.convergent n).num| =
      1 / ((convDen ξ n : ℝ) * cfIter ξ (n + 1) + convDenPred ξ n) := by
  cases n with
  | zero =>
    rw [convDen_zero, convDenPred_zero, Real.convergent_zero, Rat.num_intCast, Nat.cast_one,
      Nat.cast_zero, one_mul, one_mul, add_zero, show cfIter ξ 1 = (Int.fract ξ)⁻¹ by rfl,
      one_div, inv_inv, Int.self_sub_floor, abs_of_nonneg (Int.fract_nonneg _)]
  | succ k =>
    set n := k + 1
    set x := Int.fract ξ
    set a := cfDigit x
    have hx_mem : x ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    have ha : ∀ j, 1 ≤ j → 1 ≤ a j := fun j hj ↦ by
      dsimp only [a, x]
      rw [cfDigit_fract_eq_cfPartQuotNat ξ hj]
      rcases j with _ | m
      · omega
      · exact one_le_cfPartQuotNat_succ hξ m
    have hnum := num_convergent_eq_add hξ (show 1 ≤ n by omega)
    set qn := convDen ξ n
    have hq_ne : qn ≠ 0 := by have := one_le_convDen hξ n; omega
    have hq_pos : (0 : ℝ) < qn := by exact_mod_cast one_le_convDen hξ n
    have hlin : (qn : ℝ) * ξ - (ξ.convergent n).num =
        (qn : ℝ) * (x - (cfNumSeq a n : ℝ) / qn) := by
      have hq0 : (qn : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_ne
      rw [hnum]
      push_cast
      have hxdef : ξ = ⌊ξ⌋ + x := by linarith [Int.floor_add_fract ξ]
      calc (qn : ℝ) * ξ - (⌊ξ⌋ * (qn : ℝ) + cfNumSeq a n)
          = (qn : ℝ) * (⌊ξ⌋ + x) - (⌊ξ⌋ * (qn : ℝ) + cfNumSeq a n) := by rw [← hxdef]
        _ = (qn : ℝ) * (x - (cfNumSeq a n : ℝ) / qn) := by field_simp [hq0]; ring
    have hsub := sub_cfNumSeq_div_cfDenSeq_eq_gaussMap hx_mem (show 1 ≤ n by omega)
      fun j hj _ ↦ ha j hj
    rw [show cfDenSeq a n = qn from cfDenSeq_cfDigit_fract ξ n,
      show cfDenSeq a (n - 1) = convDenPred ξ n from cfDenSeq_pred_eq_convDenPred ξ (by omega)]
      at hsub
    have ht_eq : gaussMap^[n] x = (cfIter ξ (n + 1))⁻¹ := by
      rw [cfIter_succ_eq_inv_iterate_gaussMap, inv_inv]
    have hα_pos : 0 < cfIter ξ (n + 1) := by linarith [one_lt_cfIter_succ hξ n]
    have hqp_nonneg : (0 : ℝ) ≤ convDenPred ξ n := Nat.cast_nonneg _
    have hD1 : 0 < (qn : ℝ) + (cfIter ξ (n + 1))⁻¹ * convDenPred ξ n := by positivity
    have hD2 : 0 < (qn : ℝ) * cfIter ξ (n + 1) + convDenPred ξ n := by positivity
    rw [hlin, hsub, ht_eq, abs_mul, abs_of_pos hq_pos, abs_div, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, abs_of_pos (inv_pos.mpr hα_pos), abs_of_pos (mul_pos hq_pos hD1)]
    field_simp [hq_pos.ne', hα_pos.ne', hD1.ne', hD2.ne']

/-- If `convDen ξ r ≤ t < convDen ξ (r + 1)` (`1 ≤ t`), then
`irrationalityMeasure ξ t = |(convDen ξ r : ℝ) * ξ - (ξ.convergent r).num|`. -/
theorem irrationalityMeasure_eq_abs_convergent {ξ : ℝ} (hξ : Irrational ξ) {t : ℝ} (ht : 1 ≤ t)
    {r : ℕ} (hlo : (convDen ξ r : ℝ) ≤ t) (hhi : t < (convDen ξ (r + 1) : ℝ)) :
    irrationalityMeasure ξ t = |(convDen ξ r : ℝ) * ξ - (ξ.convergent r).num| := by
  obtain ⟨q, hq1, hqt, hmin⟩ := exists_nat_eq_irrationalityMeasure ξ ht
  have hq_lt : q < (ξ.convergent (r + 1)).den := by
    rw [den_convergent_eq_convDen hξ]
    exact_mod_cast lt_of_le_of_lt hqt hhi
  have hle : |(convDen ξ r : ℝ) * ξ - (ξ.convergent r).num| ≤ Real.distInt (q * ξ) := by
    rw [← den_convergent_eq_convDen hξ]
    exact Real.abs_den_convergent_mul_sub_num_le_distInt (hξ.not_of_terminatedAt r) hq1 hq_lt
  have hge : irrationalityMeasure ξ t ≤ |(convDen ξ r : ℝ) * ξ - (ξ.convergent r).num| :=
    le_trans (irrationalityMeasure_le_distInt ξ ht (one_le_convDen hξ r) hlo)
      (Real.distInt_le_abs_sub_int _ _)
  linarith

/-- Reciprocal formula `1 / ψ_ξ(t) = q_r(ξ) * α_{r+1}(ξ) + q_{r-1}(ξ)` for
`q_r(ξ) ≤ t < q_{r+1}(ξ)`. -/
theorem inv_irrationalityMeasure_eq_cfIter {ξ : ℝ} (hξ : Irrational ξ) {t : ℝ} (ht : 1 ≤ t)
    {r : ℕ} (hlo : (convDen ξ r : ℝ) ≤ t) (hhi : t < (convDen ξ (r + 1) : ℝ)) :
    (irrationalityMeasure ξ t)⁻¹ = (convDen ξ r : ℝ) * cfIter ξ (r + 1) + convDenPred ξ r := by
  rw [irrationalityMeasure_eq_abs_convergent hξ ht hlo hhi, abs_convDen_mul_sub_num_eq_inv hξ r,
    one_div, inv_inv]

/-- Second reciprocal formula `1 / ψ_ξ(t) = q_{r+1}(ξ) + q_r(ξ) / α_{r+2}(ξ)` for
`q_r(ξ) ≤ t < q_{r+1}(ξ)`. -/
theorem inv_irrationalityMeasure_eq_succ_add_div {ξ : ℝ} (hξ : Irrational ξ) {t : ℝ} (ht : 1 ≤ t)
    {r : ℕ} (hlo : (convDen ξ r : ℝ) ≤ t) (hhi : t < (convDen ξ (r + 1) : ℝ)) :
    (irrationalityMeasure ξ t)⁻¹ =
      (convDen ξ (r + 1) : ℝ) + (convDen ξ r : ℝ) / cfIter ξ (r + 2) := by
  rw [inv_irrationalityMeasure_eq_cfIter hξ ht hlo hhi, cfIter_succ_eq_add_inv hξ r,
    convDen_succ_eq ξ r]
  push_cast
  ring

/-- `ξ_n = ψ_ξ(q_n(ξ))`. -/
noncomputable def cfXi (ξ : ℝ) (n : ℕ) : ℝ :=
  irrationalityMeasure ξ (convDen ξ n : ℝ)

/-- Definitional equality for `cfXi`. -/
theorem cfXi_def (ξ : ℝ) (n : ℕ) : cfXi ξ n = irrationalityMeasure ξ (convDen ξ n : ℝ) := by rfl

/-- Positivity of `cfXi ξ n` for irrational `ξ`. -/
theorem cfXi_pos {ξ : ℝ} (hξ : Irrational ξ) (n : ℕ) : 0 < cfXi ξ n :=
  irrationalityMeasure_pos hξ (by exact_mod_cast one_le_convDen hξ n)

/-- Reciprocal of `cfXi ξ n` for `1 ≤ n` (`1 / ξ_n = q_n α_{n+1} + q_{n-1}`). -/
theorem cfXi_inv_eq {ξ : ℝ} (hξ : Irrational ξ) {n : ℕ} (hn : 1 ≤ n) :
    (cfXi ξ n)⁻¹ = (convDen ξ n : ℝ) * cfIter ξ (n + 1) + convDenPred ξ n := by
  have h1 : (1 : ℝ) ≤ convDen ξ n := by exact_mod_cast one_le_convDen hξ n
  have hlt : (convDen ξ n : ℝ) < convDen ξ (n + 1) := by
    exact_mod_cast convDen_lt_succ_of_pos hξ hn
  exact inv_irrationalityMeasure_eq_cfIter hξ h1 le_rfl hlt

/-- Second reciprocal form of `cfXi ξ n` for `1 ≤ n` (`1 / ξ_n = q_{n+1} + q_n / α_{n+2}`). -/
theorem cfXi_inv_eq_succ_add_div {ξ : ℝ} (hξ : Irrational ξ) {n : ℕ} (hn : 1 ≤ n) :
    (cfXi ξ n)⁻¹ = (convDen ξ (n + 1) : ℝ) + (convDen ξ n : ℝ) / cfIter ξ (n + 2) := by
  have h1 : (1 : ℝ) ≤ convDen ξ n := by exact_mod_cast one_le_convDen hξ n
  have hlt : (convDen ξ n : ℝ) < convDen ξ (n + 1) := by
    exact_mod_cast convDen_lt_succ_of_pos hξ hn
  exact inv_irrationalityMeasure_eq_succ_add_div hξ h1 le_rfl hlt

/-- Lower bound `(cfXi ξ 0)⁻¹ ≥ cfIter ξ 1` (exact equality when `convDen ξ 0 < convDen ξ 1`,
and `(cfIter ξ 2 + 1) > cfIter ξ 1` when `cfPartQuotNat ξ 1 = 1`). -/
theorem cfIter_one_le_cfXi_zero_inv {ξ : ℝ} (hξ : Irrational ξ) :
    cfIter ξ 1 ≤ (cfXi ξ 0)⁻¹ := by
  by_cases h1 : 1 < convDen ξ 1
  · have h := inv_irrationalityMeasure_eq_cfIter hξ (t := (convDen ξ 0 : ℝ))
      (by simp) le_rfl (by simpa using (Nat.cast_lt (α := ℝ)).mpr h1)
    rw [cfXi_def, h, convDen_zero, convDenPred_zero]
    simp
  · have hq1 : convDen ξ 1 = 1 := le_antisymm (not_lt.mp h1) (one_le_convDen hξ 1)
    have ha1 : cfPartQuotNat ξ 1 = 1 := by simpa [convDen_one] using hq1
    have h12 : (cfXi ξ 0)⁻¹ = cfIter ξ 2 + 1 := by
      rw [cfXi_def, convDen_zero, ← hq1, ← Nat.cast_one (R := ℝ), ← cfXi_def,
        cfXi_inv_eq hξ (n := 1) le_rfl, hq1, convDenPred_succ, convDen_zero]
      simp
    have hα1 : cfIter ξ 1 = 1 + (cfIter ξ 2)⁻¹ := by
      simpa [ha1] using cfIter_succ_eq_add_inv hξ 0
    have hα2 : 1 < cfIter ξ 2 := one_lt_cfIter_succ hξ 1
    have hinv : (cfIter ξ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hα2
    linarith

/-- General lower bound `(convDen ξ s : ℝ) * cfIter ξ (s + 1) + convDenPred ξ s ≤ (cfXi ξ s)⁻¹`
for all `s : ℕ` (with equality for `s ≥ 1`). -/
theorem mul_cfIter_add_pred_le_cfXi_inv {ξ : ℝ} (hξ : Irrational ξ) (s : ℕ) :
    (convDen ξ s : ℝ) * cfIter ξ (s + 1) + convDenPred ξ s ≤ (cfXi ξ s)⁻¹ := by
  cases s with
  | zero =>
    simpa [convDen_zero, convDenPred_zero] using cfIter_one_le_cfXi_zero_inv hξ
  | succ k =>
    exact (cfXi_inv_eq hξ (Nat.succ_pos k)).ge

/-- Ratio identity: when `1 ≤ n` and `convDen ξ (n - 1) < convDen ξ n`,
`cfXi ξ (n - 1) / cfXi ξ n = cfIter ξ (n + 1)`. -/
theorem cfXi_ratio {ξ : ℝ} (hξ : Irrational ξ) {n : ℕ} (hn : 1 ≤ n)
    (hlt : convDen ξ (n - 1) < convDen ξ n) :
    cfXi ξ (n - 1) / cfXi ξ n = cfIter ξ (n + 1) := by
  have h1 : (1 : ℝ) ≤ convDen ξ (n - 1) := by exact_mod_cast one_le_convDen hξ (n - 1)
  have hltR : (convDen ξ (n - 1) : ℝ) < convDen ξ (n - 1 + 1) := by
    rw [Nat.sub_add_cancel hn]; exact_mod_cast hlt
  have hinv_prev : (cfXi ξ (n - 1))⁻¹ =
      (convDen ξ (n - 1) : ℝ) * cfIter ξ (n - 1 + 1) + convDenPred ξ (n - 1) :=
    inv_irrationalityMeasure_eq_cfIter hξ h1 le_rfl hltR
  rw [Nat.sub_add_cancel hn] at hinv_prev
  have hinv_cur := cfXi_inv_eq hξ hn
  have hα := cfIter_succ_eq_add_inv hξ (n - 1)
  rw [Nat.sub_add_cancel hn, show n - 1 + 2 = n + 1 by omega] at hα
  have hq : convDen ξ n = cfPartQuotNat ξ n * convDen ξ (n - 1) + convDenPred ξ (n - 1) := by
    rcases n with _ | k
    · omega
    · simpa using convDen_succ_eq ξ k
  have hpred : convDenPred ξ n = convDen ξ (n - 1) := by
    rcases n with _ | k
    · omega
    · simp
  have hα_pos : 0 < cfIter ξ (n + 1) := by linarith [one_lt_cfIter_succ hξ n]
  have hmul : (cfXi ξ n)⁻¹ = cfIter ξ (n + 1) * (cfXi ξ (n - 1))⁻¹ := by
    rw [hinv_cur, hinv_prev, hpred, hq, hα]
    push_cast
    field_simp [hα_pos.ne']
    ring
  have hp1 := (cfXi_pos hξ (n - 1)).ne'
  have hp2 := (cfXi_pos hξ n).ne'
  rw [div_eq_iff hp2]
  have := congrArg (· * (cfXi ξ n * cfXi ξ (n - 1))) hmul
  field_simp [hp1, hp2] at this ⊢
  linarith

/-- Strict anti-monotonicity `cfXi ξ n < cfXi ξ (n - 1)` when `convDen ξ (n - 1) < convDen ξ n`. -/
theorem cfXi_lt_pred {ξ : ℝ} (hξ : Irrational ξ) {n : ℕ} (hn : 1 ≤ n)
    (hlt : convDen ξ (n - 1) < convDen ξ n) :
    cfXi ξ n < cfXi ξ (n - 1) := by
  have hrat := cfXi_ratio hξ hn hlt
  have h1 : 1 < cfIter ξ (n + 1) := one_lt_cfIter_succ hξ n
  have hpos := cfXi_pos hξ n
  rw [← hrat] at h1
  exact (one_lt_div hpos).mp h1

/-- For `n = 1` and `cfPartQuotNat ξ 1 = 1`, `cfXi ξ 1 = cfXi ξ 0`. -/
theorem cfXi_one_eq_zero_of_partQuot_one {ξ : ℝ} (h1 : cfPartQuotNat ξ 1 = 1) :
    cfXi ξ 1 = cfXi ξ 0 := by
  simp [cfXi_def, h1]

end ContinuedFractionAPI

end Papers.arxiv_2104_03405
