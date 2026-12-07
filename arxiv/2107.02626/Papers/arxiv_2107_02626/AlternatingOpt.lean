module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, Cunhua Pan,
   Ahmet Elbir, Van Nguyen, Pandelis Kourtessis, Symeon Chatzinotas, "Asymptotic Analysis of
   Max-Min Weighted SINR for IRS-Assisted MISO Systems with Hardware Impairments",
   arXiv:2107.02626 (v1), https://arxiv.org/abs/2107.02626. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_02626.SystemModel
public import Papers.arxiv_2107_02626.UplinkSINR
public import Papers.arxiv_2107_02626.ReceiverAndDE
public import Papers.arxiv_2107_02626.PowerOptimization

import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Uniform SINR Bounds, Alternating Optimization Convergence, and Joint Non-Vacuity Witness

This module formalizes the uniform upper bounds, alternating optimization convergence results
(Section IV), and a concrete intended-domain joint non-vacuity witness for Anastasios
Papazafeiropoulos, Cunhua Pan, Ahmet Elbir, Van Nguyen, Pandelis Kourtessis, and Symeon
Chatzinotas, *Asymptotic Analysis of Max-Min Weighted SINR for IRS-Assisted MISO Systems with
Hardware Impairments* (`arXiv:2107.02626v1`).

All definitions and proofs are carried out under standard Lean axioms on canonical complex and
real vector and matrix spaces (`Matrix m n ℂ`, `m → ℂ`, `k → ℝ`).

## Main declarations

- `instantaneousSINR_le_of_isFeasibleP1`, `minWeightedSINR_le_of_isFeasibleP1`: Explicit
  finite-$M$ uniform upper bounds on the instantaneous uplink SINR and minimum weighted SINR
  derived directly from the sum-power budget and unit-norm combiner constraints in `IsFeasibleP1`.
- `trace_effectiveCovariance_le_of_isUnitModulusPhase`,
  `deDeltaTrueFixedPoint_le_of_isUnitModulusPhase`, `deWeightedSINRUpperBound`,
  `deMinWeightedSINR_le_of_feasible`: Uniform deterministic-equivalent trace, fixed-point, and
  minimum weighted SINR upper bounds over all unit-modulus IRS phases $\boldsymbol{\phi}$ and
  sum-power-feasible power allocations $\mathbf{p}$.
- `alternating_optimization_converges`, `alternating_optimization_P1_converges`,
  `alternating_optimization_DE_converges`: Monotone convergence of alternating optimization for
  both the finite-$M$ problem $(\mathcal{P}1)$ and the deterministic-equivalent objective, proved
  directly from the sum-power budget without any external upper-bound hypothesis.
- `exists_intended_domain_joint_miso_irs_witness`: Concrete non-degenerate $M = 2, N = 2, K = 2$
  MISO-IRS system over $\mathbb{C}$ simultaneously satisfying all standing paper hypotheses,
  feasibility constraints, positive definiteness properties, and strict positivity of all
  instantaneous and deterministic-equivalent SINR quantities.

## Source correspondence

- Section III-A (Eqs. (9)–(11)):
  `instantaneousSINR_le_of_isFeasibleP1`, `minWeightedSINR_le_of_isFeasibleP1`.
- Section IV (alternating optimization of $(\mathcal{P}1)$ and the DE objective over receive
  combiners, uplink powers, and IRS phases): `trace_effectiveCovariance_le_of_isUnitModulusPhase`,
  `deDeltaTrueFixedPoint_le_of_isUnitModulusPhase`, `deWeightedSINRUpperBound`,
  `deMinWeightedSINR_le_of_feasible`, `alternating_optimization_converges`,
  `alternating_optimization_P1_converges`, `alternating_optimization_DE_converges`.
- Intended-domain joint satisfiability across Sections II–IV:
  `exists_intended_domain_joint_miso_irs_witness`.
-/

public section

namespace Papers.arxiv_2107_02626

open Matrix Complex BigOperators Filter ProbabilityTheory
open scoped ComplexOrder Topology MatrixOrder

/-! ## Section 1: Finite-$M$ Uniform Upper Bound from the Sum-Power Constraint -/

/-- Cauchy–Schwarz inequality for the complex Euclidean inner product:
$|\mathbf{v}^{\mathsf{H}}\mathbf{h}|^2 \le (\sum_a |v_a|^2)(\sum_a |h_a|^2)$. -/
private lemma norm_dotProduct_sq_le_sum_norm_sq {m : Type*} [Fintype m] (v h : m → ℂ) :
    ‖star v ⬝ᵥ h‖ ^ 2 ≤ (∑ a : m, ‖v a‖ ^ 2) * (∑ a : m, ‖h a‖ ^ 2) := by
  have htri : ‖star v ⬝ᵥ h‖ ≤ ∑ a : m, ‖v a‖ * ‖h a‖ := by
    calc
      ‖star v ⬝ᵥ h‖ = ‖∑ a : m, star (v a) * h a‖ := rfl
      _ ≤ ∑ a : m, ‖star (v a) * h a‖ := norm_sum_le _ _
      _ = ∑ a : m, ‖v a‖ * ‖h a‖ :=
        Finset.sum_congr rfl fun a _ ↦ by rw [norm_mul, norm_star]
  calc
    ‖star v ⬝ᵥ h‖ ^ 2 ≤ (∑ a : m, ‖v a‖ * ‖h a‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    _ ≤ (∑ a : m, ‖v a‖ ^ 2) * (∑ a : m, ‖h a‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a ↦ ‖v a‖) (fun a ↦ ‖h a‖)

/-- Uniform finite-$M$ upper bound on user $j$'s instantaneous uplink SINR under `IsFeasibleP1`:
$\gamma_j \le \frac{p_{\max}}{\beta_j \sigma^2} \|\mathbf{h}_j\|_2^2$. -/
theorem instantaneousSINR_le_of_isFeasibleP1 {m n k : Type*} [Fintype m] [Fintype k]
    [DecidableEq m] [DecidableEq k] {κUE κBS σSq pmax : ℝ}
    (hκUE : 0 ≤ κUE) (hκBS : 0 ≤ κBS) (hσ : 0 < σSq)
    {β : k → ℝ} (hβ : ∀ i, 0 < β i) (h : k → m → ℂ)
    {V : k → m → ℂ} {p : k → ℝ} {ϕ : n → ℂ}
    (hfeas : IsFeasibleP1 β pmax V p ϕ) (j : k) :
    instantaneousSINR κUE κBS σSq p h j (V j) ≤
      (pmax / (β j * σSq)) * (∑ a : m, ‖h j a‖ ^ 2) := by
  obtain ⟨hbud, hp, hV, _⟩ := (isFeasibleP1_iff β pmax V p ϕ).mp hfeas
  have hM_nn : (0 : ℝ) ≤ (Fintype.card m : ℝ) := Nat.cast_nonneg _
  have hcs : ‖star (V j) ⬝ᵥ h j‖ ^ 2 ≤ ∑ a : m, ‖h j a‖ ^ 2 := by
    have h1 := norm_dotProduct_sq_le_sum_norm_sq (V j) (h j)
    rwa [hV j, one_mul] at h1
  have hpj_le : p j / (Fintype.card m : ℝ) ≤ pmax / β j := by
    have hsingle : β j * p j ≤ ∑ i : k, β i * p i :=
      Finset.single_le_sum (fun i _ ↦ mul_nonneg (hβ i).le (hp i).le) (Finset.mem_univ j)
    have hmul : β j * (p j / (Fintype.card m : ℝ)) ≤ pmax := by
      calc
        β j * (p j / (Fintype.card m : ℝ)) = (1 / (Fintype.card m : ℝ)) * (β j * p j) := by ring
        _ ≤ (1 / (Fintype.card m : ℝ)) * (∑ i : k, β i * p i) :=
          mul_le_mul_of_nonneg_left hsingle (one_div_nonneg.mpr hM_nn)
        _ ≤ pmax := hbud
    exact (le_div_iff₀ (hβ j)).mpr (by linarith)
  have hnum_le : (p j / (Fintype.card m : ℝ)) * ‖star (V j) ⬝ᵥ h j‖ ^ 2 ≤
      (pmax / β j) * (∑ a : m, ‖h j a‖ ^ 2) :=
    mul_le_mul hpj_le hcs (sq_nonneg _)
      (le_trans (div_nonneg (hp j).le hM_nn) hpj_le)
  have hden_ge : σSq ≤ quadFormReal (interferencePlusNoiseMatrix κUE κBS σSq p h j) (V j) := by
    rw [lemma1_interference_plus_noise_power_eq, hV j, mul_one]
    have h1 : 0 ≤ ∑ i ∈ Finset.univ.erase j,
        (p i / (Fintype.card m : ℝ)) * ‖star (V j) ⬝ᵥ h i‖ ^ 2 :=
      Finset.sum_nonneg fun i _ ↦
        mul_nonneg (div_nonneg (hp i).le hM_nn) (sq_nonneg _)
    have h2 : 0 ≤ ∑ i : k,
        (κUE * (p i / (Fintype.card m : ℝ))) * ‖star (V j) ⬝ᵥ h i‖ ^ 2 :=
      Finset.sum_nonneg fun i _ ↦
        mul_nonneg (mul_nonneg hκUE (div_nonneg (hp i).le hM_nn)) (sq_nonneg _)
    have h3 : 0 ≤ ∑ i : k,
        (κBS * (p i / (Fintype.card m : ℝ))) * ∑ a : m, ‖h i a‖ ^ 2 * ‖V j a‖ ^ 2 :=
      Finset.sum_nonneg fun i _ ↦
        mul_nonneg (mul_nonneg hκBS (div_nonneg (hp i).le hM_nn))
          (Finset.sum_nonneg fun a _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
    linarith
  have hnum_nn : 0 ≤ (p j / (Fintype.card m : ℝ)) * ‖star (V j) ⬝ᵥ h j‖ ^ 2 :=
    mul_nonneg (div_nonneg (hp j).le hM_nn) (sq_nonneg _)
  rw [instantaneousSINR_def, quadFormReal_outerSelf]
  calc
    (p j / (Fintype.card m : ℝ)) * ‖star (V j) ⬝ᵥ h j‖ ^ 2 /
        quadFormReal (interferencePlusNoiseMatrix κUE κBS σSq p h j) (V j)
      ≤ ((pmax / β j) * (∑ a : m, ‖h j a‖ ^ 2)) / σSq :=
        div_le_div₀ (hnum_nn.trans hnum_le) hnum_le hσ hden_ge
    _ = (pmax / (β j * σSq)) * (∑ a : m, ‖h j a‖ ^ 2) := by ring

/-- Uniform finite-$M$ upper bound on the minimum weighted SINR under `IsFeasibleP1`:
$\min_j \frac{\gamma_j}{\eta_j} \le
\min_j \frac{p_{\max}}{\eta_j \beta_j \sigma^2} \|\mathbf{h}_j\|_2^2$. -/
theorem minWeightedSINR_le_of_isFeasibleP1 {m n k : Type*} [Fintype m] [Fintype k]
    [Nonempty k] [DecidableEq m] [DecidableEq k] {κUE κBS σSq pmax : ℝ}
    (hκUE : 0 ≤ κUE) (hκBS : 0 ≤ κBS) (hσ : 0 < σSq)
    {η β : k → ℝ} (hη : ∀ j, 0 < η j) (hβ : ∀ j, 0 < β j) (h : k → m → ℂ)
    {V : k → m → ℂ} {p : k → ℝ} {ϕ : n → ℂ}
    (hfeas : IsFeasibleP1 β pmax V p ϕ) :
    minWeightedSINR η (fun j ↦ instantaneousSINR κUE κBS σSq p h j (V j)) ≤
      Finset.univ.inf' Finset.univ_nonempty
        (fun j ↦ (pmax / (η j * β j * σSq)) * (∑ a : m, ‖h j a‖ ^ 2)) := by
  rw [Finset.le_inf'_iff]
  intro j _
  have hmin : minWeightedSINR η (fun i ↦ instantaneousSINR κUE κBS σSq p h i (V i)) ≤
      weightedSINR η (fun i ↦ instantaneousSINR κUE κBS σSq p h i (V i)) j := by
    rw [minWeightedSINR_def]
    exact Finset.inf'_le _ (Finset.mem_univ j)
  refine hmin.trans ?_
  rw [weightedSINR_def]
  calc
    instantaneousSINR κUE κBS σSq p h j (V j) / η j
      ≤ ((pmax / (β j * σSq)) * (∑ a : m, ‖h j a‖ ^ 2)) / η j :=
        div_le_div_of_nonneg_right
          (instantaneousSINR_le_of_isFeasibleP1 hκUE hκBS hσ hβ h hfeas j) (hη j).le
    _ = (pmax / (η j * β j * σSq)) * (∑ a : m, ‖h j a‖ ^ 2) := by ring

/-! ## Section 2: Uniform Deterministic-Equivalent Upper Bounds -/

/-- Frobenius trace identity: $\mathrm{Re}\,\mathrm{tr}(\mathbf{X}^{\mathsf{H}}\mathbf{X}) =
\sum_{a, b} |X_{a, b}|^2$. -/
private lemma trace_conjTranspose_mul_self_re {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix m n ℂ) :
    (Xᴴ * X).trace.re = ∑ a : m, ∑ b : n, ‖X a b‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  calc
    ∑ b : n, ((Xᴴ * X) b b).re
      = ∑ b : n, ∑ a : m, ‖X a b‖ ^ 2 := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Matrix.mul_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Matrix.conjTranspose_apply, mul_comm, Complex.star_def, Complex.mul_conj']
        norm_cast
    _ = ∑ a : m, ∑ b : n, ‖X a b‖ ^ 2 := Finset.sum_comm

/-- Trace submultiplicativity for positive semidefinite complex matrices:
$\mathrm{Re}\,\mathrm{tr}(\mathbf{A}\mathbf{B}) \le
\mathrm{Re}\,\mathrm{tr}(\mathbf{A}) \cdot \mathrm{Re}\,\mathrm{tr}(\mathbf{B})$. -/
private lemma trace_mul_re_le_mul_of_posSemidef {n : Type*} [Fintype n]
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A * B).trace.re ≤ A.trace.re * B.trace.re := by
  classical
  obtain ⟨X, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  obtain ⟨Y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  have htr : (star X * X * (star Y * Y)).trace = ((X * Yᴴ)ᴴ * (X * Yᴴ)).trace := by
    calc
      (star X * X * (star Y * Y)).trace
        = ((Xᴴ * X * Yᴴ) * Y).trace := by
          simp only [Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
      _ = (Y * (Xᴴ * X * Yᴴ)).trace := Matrix.trace_mul_comm _ _
      _ = ((X * Yᴴ)ᴴ * (X * Yᴴ)).trace := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
          simp only [Matrix.mul_assoc]
  rw [htr, Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose,
    trace_conjTranspose_mul_self_re, trace_conjTranspose_mul_self_re,
    trace_conjTranspose_mul_self_re]
  calc
    ∑ a : n, ∑ b : n, ‖(X * Yᴴ) a b‖ ^ 2
      ≤ ∑ a : n, ∑ b : n, (∑ c : n, ‖X a c‖ ^ 2) * (∑ c : n, ‖Y b c‖ ^ 2) := by
        refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
        have hentry : (X * Yᴴ) a b = star (fun c ↦ Y b c) ⬝ᵥ (fun c ↦ X a c) := by
          rw [Matrix.mul_apply, dotProduct]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Matrix.conjTranspose_apply, Pi.star_apply, mul_comm]
        rw [hentry, mul_comm (∑ c : n, ‖X a c‖ ^ 2)]
        exact norm_dotProduct_sq_le_sum_norm_sq (fun c ↦ Y b c) (fun c ↦ X a c)
    _ = (∑ a : n, ∑ c : n, ‖X a c‖ ^ 2) * (∑ b : n, ∑ c : n, ‖Y b c‖ ^ 2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm

/-- Monotonicity of $\mathbf{B} \mapsto \mathrm{Re}\,\mathrm{tr}(\mathbf{A}\mathbf{B})$ in the
Loewner order for PSD $\mathbf{A}$. -/
private lemma trace_mul_re_le_of_le {n : Type*} [Fintype n]
    {A B C : Matrix n n ℂ} (hA : A.PosSemidef) (hBC : B ≤ C) :
    (A * B).trace.re ≤ (A * C).trace.re := by
  have hnn : 0 ≤ (A * (C - B)).trace.re :=
    trace_mul_re_nonneg_of_posSemidef hA (Matrix.le_iff.mp hBC)
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at hnn
  linarith

/-- Positive semidefiniteness of `leaveOneOutRescaledCov`. -/
private lemma leaveOneOutRescaledCov_posSemidef' {M K : ℕ} {κUE : ℝ} (hκUE : 0 ≤ κUE)
    {p : Fin K → ℝ} (hp : ∀ i, 0 ≤ p i) {R : Fin K → Matrix (Fin M) (Fin M) ℂ}
    (hR : ∀ i, (R i).PosSemidef) (j i : Fin K) :
    (leaveOneOutRescaledCov κUE p R j i).PosSemidef := by
  rw [leaveOneOutRescaledCov_def]
  split_ifs
  · exact Matrix.PosSemidef.zero
  · exact (hR i).smul (RCLike.ofReal_nonneg.mpr (mul_nonneg (hp i) (by linarith)))

/-- Phase-independent trace upper bound for the effective channel covariance matrix $\mathbf{R}_k$
under any unit-modulus IRS phase vector $\boldsymbol{\phi}$:
$\mathrm{Re}\,\mathrm{tr}(\mathbf{R}_k) \le \beta_{\mathrm{d},k}\mathrm{Re}\,\mathrm{tr}
(\mathbf{R}_{\mathrm{BS},k}) + \alpha^2 \beta_{2,k}
\mathrm{Re}\,\mathrm{tr}(\widetilde{\mathbf{R}}_{\mathrm{IRS},k})
\mathrm{Re}\,\mathrm{tr}(\mathbf{H}_1^{\mathsf{H}}\mathbf{H}_1)$. -/
theorem trace_effectiveCovariance_le_of_isUnitModulusPhase {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (βd : ℝ) {β2 : ℝ} (α : ℝ) {mCF : ℝ} (hβ2 : 0 ≤ β2) (hm : mCF ^ 2 ≤ 1)
    (RBS : Matrix m m ℂ) (H1 : Matrix m n ℂ) {RIRS : Matrix n n ℂ} (hRIRS : RIRS.PosSemidef)
    {ϕ : n → ℂ} (hϕ : IsUnitModulusPhase ϕ) :
    (effectiveCovariance βd β2 RBS H1 (irsReflectionMatrix α ϕ) mCF RIRS).trace.re ≤
      βd * RBS.trace.re +
        α ^ 2 * β2 * (tildeRIRS mCF RIRS).trace.re * (H1ᴴ * H1).trace.re := by
  set Φ : Matrix n n ℂ := irsReflectionMatrix α ϕ
  have hcyc : (H1 * Φ * tildeRIRS mCF RIRS * Φᴴ * H1ᴴ).trace =
      (tildeRIRS mCF RIRS * ((H1 * Φ)ᴴ * (H1 * Φ))).trace := by
    rw [effectiveCovariance_irs_term_eq, Matrix.mul_assoc, Matrix.trace_mul_comm,
      Matrix.mul_assoc]
  have htr_gram : ((H1 * Φ)ᴴ * (H1 * Φ)).trace.re = α ^ 2 * (H1ᴴ * H1).trace.re := by
    have h1 : ((H1 * Φ)ᴴ * (H1 * Φ)).trace = ((H1ᴴ * H1) * (Φ * Φᴴ)).trace := by
      calc
        ((H1 * Φ)ᴴ * (H1 * Φ)).trace
          = (Φᴴ * (H1ᴴ * H1 * Φ)).trace := by
            rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = ((H1ᴴ * H1 * Φ) * Φᴴ).trace := Matrix.trace_mul_comm _ _
        _ = ((H1ᴴ * H1) * (Φ * Φᴴ)).trace := by simp only [Matrix.mul_assoc]
    rw [h1, irsReflectionMatrix_mul_conjTranspose_of_isUnitModulusPhase α hϕ, Matrix.mul_smul,
      Matrix.mul_one, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  have hprod_le : (tildeRIRS mCF RIRS * ((H1 * Φ)ᴴ * (H1 * Φ))).trace.re ≤
      (tildeRIRS mCF RIRS).trace.re * (α ^ 2 * (H1ᴴ * H1).trace.re) := by
    rw [← htr_gram]
    exact trace_mul_re_le_mul_of_posSemidef (tildeRIRS_posSemidef hm hRIRS)
      (Matrix.posSemidef_conjTranspose_mul_self (H1 * Φ))
  rw [effectiveCovariance_def, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, hcyc]
  have hmul := mul_le_mul_of_nonneg_left hprod_le hβ2
  linarith

/-- Uniform phase- and power-independent upper bound on `deDeltaTrueFixedPoint`:
for any unit-modulus $\boldsymbol{\phi}$ and nonnegative powers $\mathbf{p}$,
$\delta_j^{\mathrm{true}} \le \frac{1}{M \sigma^2}\bigl(\beta_{\mathrm{d},j}\mathrm{Re}\,
\mathrm{tr}(\mathbf{R}_{\mathrm{BS},j}) + \alpha^2 \beta_{2,j}
\mathrm{Re}\,\mathrm{tr}(\widetilde{\mathbf{R}}_{\mathrm{IRS},j})
\mathrm{Re}\,\mathrm{tr}(\mathbf{H}_1^{\mathsf{H}}\mathbf{H}_1)\bigr)$. -/
theorem deDeltaTrueFixedPoint_le_of_isUnitModulusPhase {M K : ℕ} (hM : 1 ≤ M)
    {n : Type*} [Fintype n] [DecidableEq n]
    (α : ℝ) {mCF κUE κBS σSq : ℝ} (hm : mCF ^ 2 ≤ 1)
    (hκUE : 0 ≤ κUE) (hκBS : 0 ≤ κBS) (hσ : 0 < σSq)
    {βd β2 : Fin K → ℝ} (hβd : ∀ i, 0 ≤ βd i) (hβ2 : ∀ i, 0 ≤ β2 i)
    (H1 : Matrix (Fin M) n ℂ)
    {RBS : Fin K → Matrix (Fin M) (Fin M) ℂ} (hRBS : ∀ i, (RBS i).PosSemidef)
    {RIRS : Fin K → Matrix n n ℂ} (hRIRS : ∀ i, (RIRS i).PosSemidef)
    {p : Fin K → ℝ} (hp : ∀ i, 0 ≤ p i)
    {ϕ : n → ℂ} (hϕ : IsUnitModulusPhase ϕ) (j : Fin K) :
    let R : Fin K → Matrix (Fin M) (Fin M) ℂ := fun i ↦
      effectiveCovariance (βd i) (β2 i) (RBS i) H1 (irsReflectionMatrix α ϕ) mCF (RIRS i)
    deDeltaTrueFixedPoint κUE κBS σSq p R j j ≤
      (1 / ((M : ℝ) * σSq)) *
        (βd j * (RBS j).trace.re +
          α ^ 2 * β2 j * (tildeRIRS mCF (RIRS j)).trace.re * (H1ᴴ * H1).trace.re) := by
  intro R
  have hR_psd : ∀ i : Fin K, (R i).PosSemidef := fun i ↦
    effectiveCovariance_posSemidef (hβd i) (hβ2 i) (hRBS i) H1 _ hm (hRIRS i)
  have hRt_psd : ∀ i : Fin K, (leaveOneOutRescaledCov κUE p R j i).PosSemidef :=
    leaveOneOutRescaledCov_posSemidef' hκUE hp hR_psd j
  have hS_psd : (detRxDistortionMatrix κBS p R).PosSemidef :=
    detRxDistortionMatrix_posSemidef hκBS hp hR_psd
  have he_nn : ∀ i : Fin K, 0 ≤ detEquivFixedPoint (leaveOneOutRescaledCov κUE p R j)
      (detRxDistortionMatrix κBS p R) σSq i :=
    detEquivFixedPoint_nonneg hM hRt_psd hS_psd hσ
  have hT_le := detEquivResolvent_le_inv_smul_one hRt_psd hS_psd hσ he_nn
  have htr_le : (R j * detEquivResolvent (leaveOneOutRescaledCov κUE p R j)
      (detRxDistortionMatrix κBS p R) σSq
      (detEquivFixedPoint (leaveOneOutRescaledCov κUE p R j)
        (detRxDistortionMatrix κBS p R) σSq)).trace.re ≤ σSq⁻¹ * (R j).trace.re := by
    have h1 := trace_mul_re_le_of_le (hR_psd j) hT_le
    rwa [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul,
      Complex.re_ofReal_mul] at h1
  have hR_tr_le := trace_effectiveCovariance_le_of_isUnitModulusPhase
    (βd j) α (hβ2 j) hm (RBS j) H1 (hRIRS j) hϕ
  rw [deDeltaTrueFixedPoint_def, deDeltaParam_def, Fintype.card_fin]
  calc
    (1 / (M : ℝ)) * (R j * detEquivResolvent (leaveOneOutRescaledCov κUE p R j)
        (detRxDistortionMatrix κBS p R) σSq
        (detEquivFixedPoint (leaveOneOutRescaledCov κUE p R j)
          (detRxDistortionMatrix κBS p R) σSq)).trace.re
      ≤ (1 / (M : ℝ)) * (σSq⁻¹ * (R j).trace.re) :=
        mul_le_mul_of_nonneg_left htr_le (one_div_nonneg.mpr (Nat.cast_nonneg M))
    _ = (1 / ((M : ℝ) * σSq)) * (R j).trace.re := by ring
    _ ≤ (1 / ((M : ℝ) * σSq)) *
        (βd j * (RBS j).trace.re +
          α ^ 2 * β2 j * (tildeRIRS mCF (RIRS j)).trace.re * (H1ᴴ * H1).trace.re) :=
        mul_le_mul_of_nonneg_left hR_tr_le (by positivity)

/-- Explicit uniform upper bound on the deterministic-equivalent minimum weighted SINR over all
unit-modulus IRS phases $\boldsymbol{\phi}$ and sum-power-feasible power allocations $\mathbf{p}$,
depending only on $(\alpha, m, \sigma^2, p_{\max}, \boldsymbol{\eta}, \boldsymbol{\beta},
\boldsymbol{\beta}_{\mathrm{d}}, \boldsymbol{\beta}_2, \mathbf{H}_1,
\mathbf{R}_{\mathrm{BS}}, \mathbf{R}_{\mathrm{IRS}})$. -/
noncomputable def deWeightedSINRUpperBound {M K : ℕ} [NeZero K] {n : Type*}
    [Fintype n] [DecidableEq n] (α mCF σSq pmax : ℝ)
    (η β βd β2 : Fin K → ℝ) (H1 : Matrix (Fin M) n ℂ)
    (RBS : Fin K → Matrix (Fin M) (Fin M) ℂ) (RIRS : Fin K → Matrix n n ℂ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun j : Fin K ↦
    (pmax / (η j * β j * σSq)) *
      (βd j * (RBS j).trace.re +
        α ^ 2 * β2 j * (tildeRIRS mCF (RIRS j)).trace.re * (H1ᴴ * H1).trace.re)

/-- Definitional unfolding of `deWeightedSINRUpperBound`. -/
theorem deWeightedSINRUpperBound_def {M K : ℕ} [NeZero K] {n : Type*}
    [Fintype n] [DecidableEq n] (α mCF σSq pmax : ℝ)
    (η β βd β2 : Fin K → ℝ) (H1 : Matrix (Fin M) n ℂ)
    (RBS : Fin K → Matrix (Fin M) (Fin M) ℂ) (RIRS : Fin K → Matrix n n ℂ) :
    deWeightedSINRUpperBound α mCF σSq pmax η β βd β2 H1 RBS RIRS =
      Finset.univ.inf' Finset.univ_nonempty fun j : Fin K ↦
        (pmax / (η j * β j * σSq)) *
          (βd j * (RBS j).trace.re +
            α ^ 2 * β2 j * (tildeRIRS mCF (RIRS j)).trace.re * (H1ᴴ * H1).trace.re) := by
  rfl

/-- Uniform upper bound on the deterministic-equivalent minimum weighted SINR over all
unit-modulus IRS phase vectors $\boldsymbol{\phi}$ and sum-power-feasible power allocations
$\mathbf{p}$. -/
theorem deMinWeightedSINR_le_of_feasible {M K : ℕ} (hM : 1 ≤ M) [NeZero K]
    {n : Type*} [Fintype n] [DecidableEq n]
    (α : ℝ) {mCF κUE κBS σSq pmax : ℝ} (hm : mCF ^ 2 ≤ 1)
    (hκUE : 0 ≤ κUE) (hκBS : 0 ≤ κBS) (hσ : 0 < σSq)
    {η β βd β2 : Fin K → ℝ} (hη : ∀ j, 0 < η j) (hβ : ∀ j, 0 < β j)
    (hβd : ∀ j, 0 ≤ βd j) (hβ2 : ∀ j, 0 ≤ β2 j)
    (H1 : Matrix (Fin M) n ℂ)
    {RBS : Fin K → Matrix (Fin M) (Fin M) ℂ} (hRBS : ∀ j, (RBS j).PosSemidef)
    {RIRS : Fin K → Matrix n n ℂ} (hRIRS : ∀ j, (RIRS j).PosSemidef)
    {p : Fin K → ℝ} (hp_pos : ∀ i, 0 < p i)
    (hp_bud : (1 / (M : ℝ)) * (∑ i : Fin K, β i * p i) ≤ pmax)
    {ϕ : n → ℂ} (hϕ : IsUnitModulusPhase ϕ) :
    let R : Fin K → Matrix (Fin M) (Fin M) ℂ := fun i ↦
      effectiveCovariance (βd i) (β2 i) (RBS i) H1 (irsReflectionMatrix α ϕ) mCF (RIRS i)
    minWeightedSINR η
        (fun j ↦ deSINR κUE p (deDeltaTrueFixedPoint κUE κBS σSq p R j) j) ≤
      deWeightedSINRUpperBound α mCF σSq pmax η β βd β2 H1 RBS RIRS := by
  intro R
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
  have hR_psd : ∀ i : Fin K, (R i).PosSemidef := fun i ↦
    effectiveCovariance_posSemidef (hβd i) (hβ2 i) (hRBS i) H1 _ hm (hRIRS i)
  rw [deWeightedSINRUpperBound_def, Finset.le_inf'_iff]
  intro j _
  have hmin : minWeightedSINR η
        (fun i ↦ deSINR κUE p (deDeltaTrueFixedPoint κUE κBS σSq p R i) i) ≤
      weightedSINR η
        (fun i ↦ deSINR κUE p (deDeltaTrueFixedPoint κUE κBS σSq p R i) i) j := by
    rw [minWeightedSINR_def]
    exact Finset.inf'_le _ (Finset.mem_univ j)
  refine hmin.trans ?_
  have hδ_nn : 0 ≤ deDeltaTrueFixedPoint κUE κBS σSq p R j j :=
    deDeltaTrueFixedPoint_nonneg hM hκUE hκBS hσ (fun i ↦ (hp_pos i).le) hR_psd j j
  have hδ_le := deDeltaTrueFixedPoint_le_of_isUnitModulusPhase hM α hm hκUE hκBS hσ
    hβd hβ2 H1 hRBS hRIRS (fun i ↦ (hp_pos i).le) hϕ j
  have hpj_le : p j ≤ ((M : ℝ) * pmax) / β j := by
    have hsingle : β j * p j ≤ ∑ i : Fin K, β i * p i :=
      Finset.single_le_sum (fun i _ ↦ mul_nonneg (hβ i).le (hp_pos i).le) (Finset.mem_univ j)
    have hmul : β j * p j ≤ (M : ℝ) * pmax := by
      have h1 := mul_le_mul_of_nonneg_left hp_bud hM_pos.le
      rw [← mul_assoc, mul_one_div_cancel hM_pos.ne', one_mul] at h1
      exact hsingle.trans h1
    exact (le_div_iff₀ (hβ j)).mpr (by linarith)
  have hsinr_le : deSINR κUE p (deDeltaTrueFixedPoint κUE κBS σSq p R j) j ≤
      (pmax / (β j * σSq)) *
        (βd j * (RBS j).trace.re +
          α ^ 2 * β2 j * (tildeRIRS mCF (RIRS j)).trace.re * (H1ᴴ * H1).trace.re) := by
    rw [deSINR_def]
    have h1 : 1 ≤ 1 + κUE * p j * deDeltaTrueFixedPoint κUE κBS σSq p R j j := by
      have := hp_pos j; nlinarith [mul_nonneg hκUE hδ_nn]
    have hfrac : deDeltaTrueFixedPoint κUE κBS σSq p R j j /
        (1 + κUE * p j * deDeltaTrueFixedPoint κUE κBS σSq p R j j) ≤
        deDeltaTrueFixedPoint κUE κBS σSq p R j j :=
      div_le_self hδ_nn h1
    calc
      p j * (deDeltaTrueFixedPoint κUE κBS σSq p R j j /
          (1 + κUE * p j * deDeltaTrueFixedPoint κUE κBS σSq p R j j))
        ≤ p j * deDeltaTrueFixedPoint κUE κBS σSq p R j j :=
          mul_le_mul_of_nonneg_left hfrac (hp_pos j).le
      _ ≤ (((M : ℝ) * pmax) / β j) * ((1 / ((M : ℝ) * σSq)) *
          (βd j * (RBS j).trace.re +
            α ^ 2 * β2 j * (tildeRIRS mCF (RIRS j)).trace.re * (H1ᴴ * H1).trace.re)) :=
          mul_le_mul hpj_le hδ_le hδ_nn ((hp_pos j).le.trans hpj_le)
      _ = (pmax / (β j * σSq)) *
          (βd j * (RBS j).trace.re +
            α ^ 2 * β2 j * (tildeRIRS mCF (RIRS j)).trace.re * (H1ᴴ * H1).trace.re) := by
          have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
          field_simp
  rw [weightedSINR_def]
  calc
    deSINR κUE p (deDeltaTrueFixedPoint κUE κBS σSq p R j) j / η j
      ≤ ((pmax / (β j * σSq)) *
          (βd j * (RBS j).trace.re +
            α ^ 2 * β2 j * (tildeRIRS mCF (RIRS j)).trace.re * (H1ᴴ * H1).trace.re)) / η j :=
        div_le_div_of_nonneg_right hsinr_le (hη j).le
    _ = (pmax / (η j * β j * σSq)) *
        (βd j * (RBS j).trace.re +
          α ^ 2 * β2 j * (tildeRIRS mCF (RIRS j)).trace.re * (H1ᴴ * H1).trace.re) := by ring

/-! ## Section 3: Alternating Optimization Convergence (Section IV) -/

/-- Monotone bounded sequence convergence: any non-decreasing real sequence bounded above by $B$
is monotone, bounded above, and converges to its supremum. -/
theorem alternating_optimization_converges {τ : ℕ → ℝ} {B : ℝ}
    (hmono : ∀ t : ℕ, τ t ≤ τ (t + 1)) (hbound : ∀ t : ℕ, τ t ≤ B) :
    Monotone τ ∧ BddAbove (Set.range τ) ∧
      Tendsto τ atTop (nhds (⨆ t : ℕ, τ t)) := by
  have hM : Monotone τ := monotone_nat_of_le_succ hmono
  have hB : BddAbove (Set.range τ) := ⟨B, Set.forall_mem_range.mpr hbound⟩
  exact ⟨hM, hB, tendsto_atTop_ciSup hM hB⟩

/-- Phase-independent squared-norm upper bound for the composite BS-UE channel
$\mathbf{h}_j(\boldsymbol{\phi}) = \mathbf{h}_{\mathrm{d},j} +
\mathbf{H}_1\boldsymbol{\Phi}(\boldsymbol{\phi})\widetilde{\boldsymbol{\Phi}}\mathbf{h}_{2,j}$
under any unit-modulus IRS phase vector $\boldsymbol{\phi}$:
$\|\mathbf{h}_j(\boldsymbol{\phi})\|_2^2 \le
2\|\mathbf{h}_{\mathrm{d},j}\|_2^2 +
2\alpha^2 \mathrm{Re}\,\mathrm{tr}(\mathbf{H}_1^{\mathsf{H}}\mathbf{H}_1)
\|\mathbf{h}_{2,j}\|_2^2$. -/
theorem sum_norm_sq_compositeChannel_le_of_isUnitModulusPhase {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (hd : m → ℂ) (H1 : Matrix m n ℂ) (α : ℝ) {ϕ : n → ℂ}
    (hϕ : IsUnitModulusPhase ϕ) (ϕtilde : n → ℝ) (h2 : n → ℂ) :
    ∑ a : m,
        ‖compositeChannel hd H1 (irsReflectionMatrix α ϕ) (irsPhaseErrorMatrix ϕtilde) h2 a‖ ^ 2 ≤
      2 * (∑ a : m, ‖hd a‖ ^ 2) +
        2 * α ^ 2 * (H1ᴴ * H1).trace.re * (∑ b : n, ‖h2 b‖ ^ 2) := by
  let Φ : Matrix n n ℂ := irsReflectionMatrix α ϕ
  let Φtilde : Matrix n n ℂ := irsPhaseErrorMatrix ϕtilde
  let w : n → ℂ := (Φ * Φtilde) *ᵥ h2
  have hw_norm : ∑ b : n, ‖w b‖ ^ 2 = α ^ 2 * ∑ b : n, ‖h2 b‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hwb : w b = (α : ℂ) * ϕ b * Complex.exp (Complex.I * (ϕtilde b : ℂ)) * h2 b := by
      dsimp only [w, Φ, Φtilde]
      rw [irsReflectionMatrix_def, irsPhaseErrorMatrix_def, Matrix.diagonal_mul_diagonal,
        Matrix.mulVec_diagonal]
    rw [hwb, norm_mul, norm_mul, norm_mul, Complex.norm_real,
      (isUnitModulusPhase_iff ϕ).mp hϕ b, mul_one,
      show Complex.I * (ϕtilde b : ℂ) = (ϕtilde b : ℂ) * Complex.I from mul_comm _ _,
      Complex.norm_exp_ofReal_mul_I, mul_one, mul_pow, Real.norm_eq_abs, sq_abs]
  have hmul_norm : ∑ a : m, ‖(H1 *ᵥ w) a‖ ^ 2 ≤
      (H1ᴴ * H1).trace.re * (∑ b : n, ‖w b‖ ^ 2) := by
    rw [trace_conjTranspose_mul_self_re, Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    have hcs : (∑ b : n, ‖H1 a b‖ * ‖w b‖) ^ 2 ≤
        (∑ b : n, ‖H1 a b‖ ^ 2) * (∑ b : n, ‖w b‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun b ↦ ‖H1 a b‖) (fun b ↦ ‖w b‖)
    have hle : ‖(H1 *ᵥ w) a‖ ≤ ∑ b : n, ‖H1 a b‖ * ‖w b‖ := by
      rw [Matrix.mulVec, dotProduct]
      exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun b _ ↦ norm_mul _ _)
    exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans hcs
  have hcomp_sum : ∑ a : m, ‖compositeChannel hd H1 Φ Φtilde h2 a‖ ^ 2 ≤
      2 * (∑ a : m, ‖hd a‖ ^ 2) + 2 * (∑ a : m, ‖(H1 *ᵥ w) a‖ ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    have hca : compositeChannel hd H1 Φ Φtilde h2 a = hd a + (H1 *ᵥ w) a := by
      rw [compositeChannel_def, Pi.add_apply, Matrix.mul_assoc, Matrix.mulVec_mulVec]
    rw [hca]
    have htri : ‖hd a + (H1 *ᵥ w) a‖ ≤ ‖hd a‖ + ‖(H1 *ᵥ w) a‖ := norm_add_le _ _
    have hsq : (‖hd a‖ + ‖(H1 *ᵥ w) a‖) ^ 2 ≤
        2 * ‖hd a‖ ^ 2 + 2 * ‖(H1 *ᵥ w) a‖ ^ 2 := by
      nlinarith [sq_nonneg (‖hd a‖ - ‖(H1 *ᵥ w) a‖)]
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq
  calc
    ∑ a : m, ‖compositeChannel hd H1 Φ Φtilde h2 a‖ ^ 2
      ≤ 2 * (∑ a : m, ‖hd a‖ ^ 2) + 2 * (∑ a : m, ‖(H1 *ᵥ w) a‖ ^ 2) := hcomp_sum
    _ ≤ 2 * (∑ a : m, ‖hd a‖ ^ 2) + 2 * ((H1ᴴ * H1).trace.re * (∑ b : n, ‖w b‖ ^ 2)) := by
        gcongr
    _ = 2 * (∑ a : m, ‖hd a‖ ^ 2) +
          2 * α ^ 2 * (H1ᴴ * H1).trace.re * (∑ b : n, ‖h2 b‖ ^ 2) := by
        rw [hw_norm]; ring

/-- Alternating optimization convergence for the finite-$M$ max-min weighted SINR problem
$(\mathcal{P}1)$ (Section IV) with full $(\mathbf{V}^{(t)}, \mathbf{p}^{(t)},
\boldsymbol{\phi}^{(t)})$ coupling through `compositeChannel`: any sequence of feasible iterates
$(\mathbf{V}^{(t)}, \mathbf{p}^{(t)}, \boldsymbol{\phi}^{(t)})$ satisfying `IsFeasibleP1` whose
minimum weighted SINR $\tau^{(t)}$ is non-decreasing is automatically bounded above by the
phase-independent power-budget ceiling and converges to its supremum. -/
theorem alternating_optimization_P1_converges {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    [Nonempty k] [DecidableEq m] [DecidableEq n] [DecidableEq k] {κUE κBS σSq pmax : ℝ}
    (hκUE : 0 ≤ κUE) (hκBS : 0 ≤ κBS) (hσ : 0 < σSq)
    {η β : k → ℝ} (hη : ∀ j, 0 < η j) (hβ : ∀ j, 0 < β j)
    (α : ℝ) (hd : k → m → ℂ) (H1 : Matrix m n ℂ) (ϕtilde : n → ℝ) (h2 : k → n → ℂ)
    (V : ℕ → k → m → ℂ) (p : ℕ → k → ℝ) (ϕ : ℕ → n → ℂ)
    (hfeas : ∀ t : ℕ, IsFeasibleP1 β pmax (V t) (p t) (ϕ t))
    (hinc : ∀ t : ℕ,
      let h : (n → ℂ) → k → m → ℂ := fun ψ j ↦
        compositeChannel (hd j) H1 (irsReflectionMatrix α ψ) (irsPhaseErrorMatrix ϕtilde) (h2 j)
      minWeightedSINR η (fun j ↦ instantaneousSINR κUE κBS σSq (p t) (h (ϕ t)) j (V t j)) ≤
        minWeightedSINR η
          (fun j ↦ instantaneousSINR κUE κBS σSq (p (t + 1)) (h (ϕ (t + 1))) j (V (t + 1) j))) :
    let h : (n → ℂ) → k → m → ℂ := fun ψ j ↦
      compositeChannel (hd j) H1 (irsReflectionMatrix α ψ) (irsPhaseErrorMatrix ϕtilde) (h2 j)
    let τ : ℕ → ℝ := fun t ↦
      minWeightedSINR η (fun j ↦ instantaneousSINR κUE κBS σSq (p t) (h (ϕ t)) j (V t j))
    let B : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j ↦
      (pmax / (η j * β j * σSq)) *
        (2 * (∑ a : m, ‖hd j a‖ ^ 2) +
          2 * α ^ 2 * (H1ᴴ * H1).trace.re * (∑ b : n, ‖h2 j b‖ ^ 2)))
    Monotone τ ∧ (∀ t : ℕ, τ t ≤ B) ∧ BddAbove (Set.range τ) ∧
      Tendsto τ atTop (nhds (⨆ t : ℕ, τ t)) ∧ (⨆ t : ℕ, τ t) ≤ B := by
  intro h τ B
  have hpmax : 0 ≤ pmax := by
    have h0 := ((isFeasibleP1_iff β pmax (V 0) (p 0) (ϕ 0)).mp (hfeas 0)).1
    have hpos : 0 ≤ (1 / (Fintype.card m : ℝ)) * ∑ i : k, β i * p 0 i :=
      mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun i _ ↦
          mul_nonneg (hβ i).le (((isFeasibleP1_iff β pmax (V 0) (p 0) (ϕ 0)).mp
            (hfeas 0)).2.1 i).le)
    exact hpos.trans h0
  have hbound : ∀ t : ℕ, τ t ≤ B := fun t ↦ by
    refine (minWeightedSINR_le_of_isFeasibleP1 hκUE hκBS hσ hη hβ (h (ϕ t)) (hfeas t)).trans ?_
    rw [Finset.le_inf'_iff]
    intro j _
    refine (Finset.inf'_le _ (Finset.mem_univ j)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_
      (div_nonneg hpmax (mul_nonneg (mul_nonneg (hη j).le (hβ j).le) hσ.le))
    exact sum_norm_sq_compositeChannel_le_of_isUnitModulusPhase
      (hd j) H1 α ((isFeasibleP1_iff β pmax (V t) (p t) (ϕ t)).mp (hfeas t)).2.2.2 ϕtilde
      (h2 j)
  obtain ⟨hM, hB, hlim⟩ := alternating_optimization_converges hinc hbound
  exact ⟨hM, hbound, hB, hlim, ciSup_le hbound⟩

/-- Fixed-channel specialization of `alternating_optimization_P1_converges` when the composite
channel family $\mathbf{h}$ is held fixed across iterations. -/
theorem alternating_optimization_P1_fixedChannel_converges {m n k : Type*} [Fintype m] [Fintype k]
    [Nonempty k] [DecidableEq m] [DecidableEq k] {κUE κBS σSq pmax : ℝ}
    (hκUE : 0 ≤ κUE) (hκBS : 0 ≤ κBS) (hσ : 0 < σSq)
    {η β : k → ℝ} (hη : ∀ j, 0 < η j) (hβ : ∀ j, 0 < β j) (h : k → m → ℂ)
    (V : ℕ → k → m → ℂ) (p : ℕ → k → ℝ) (ϕ : ℕ → n → ℂ)
    (hfeas : ∀ t : ℕ, IsFeasibleP1 β pmax (V t) (p t) (ϕ t))
    (hinc : ∀ t : ℕ,
      minWeightedSINR η (fun j ↦ instantaneousSINR κUE κBS σSq (p t) h j (V t j)) ≤
        minWeightedSINR η (fun j ↦ instantaneousSINR κUE κBS σSq (p (t + 1)) h j (V (t + 1) j))) :
    let τ : ℕ → ℝ := fun t ↦
      minWeightedSINR η (fun j ↦ instantaneousSINR κUE κBS σSq (p t) h j (V t j))
    let B : ℝ := Finset.univ.inf' Finset.univ_nonempty
      (fun j ↦ (pmax / (η j * β j * σSq)) * (∑ a : m, ‖h j a‖ ^ 2))
    Monotone τ ∧ (∀ t : ℕ, τ t ≤ B) ∧ BddAbove (Set.range τ) ∧
      Tendsto τ atTop (nhds (⨆ t : ℕ, τ t)) ∧ (⨆ t : ℕ, τ t) ≤ B := by
  intro τ B
  have hbound : ∀ t : ℕ, τ t ≤ B := fun t ↦
    minWeightedSINR_le_of_isFeasibleP1 hκUE hκBS hσ hη hβ h (hfeas t)
  obtain ⟨hM, hB, hlim⟩ := alternating_optimization_converges hinc hbound
  exact ⟨hM, hbound, hB, hlim, ciSup_le hbound⟩

/-- Alternating optimization convergence for the deterministic-equivalent max-min weighted SINR
objective (Section IV): any sequence of sum-power-feasible power vectors $\mathbf{p}^{(t)}$ and
unit-modulus IRS phase vectors $\boldsymbol{\phi}^{(t)}$ with non-decreasing DE objective
$\bar{\tau}^{(t)}$ is automatically bounded above by `deWeightedSINRUpperBound` and converges to
its supremum, with no external upper-bound hypothesis required. -/
theorem alternating_optimization_DE_converges {M K : ℕ} (hM : 1 ≤ M) [NeZero K]
    {n : Type*} [Fintype n] [DecidableEq n]
    (α : ℝ) {mCF κUE κBS σSq pmax : ℝ} (hm : mCF ^ 2 ≤ 1)
    (hκUE : 0 ≤ κUE) (hκBS : 0 ≤ κBS) (hσ : 0 < σSq)
    {η β βd β2 : Fin K → ℝ} (hη : ∀ j, 0 < η j) (hβ : ∀ j, 0 < β j)
    (hβd : ∀ j, 0 ≤ βd j) (hβ2 : ∀ j, 0 ≤ β2 j)
    (H1 : Matrix (Fin M) n ℂ)
    {RBS : Fin K → Matrix (Fin M) (Fin M) ℂ} (hRBS : ∀ j, (RBS j).PosSemidef)
    {RIRS : Fin K → Matrix n n ℂ} (hRIRS : ∀ j, (RIRS j).PosSemidef)
    (p : ℕ → Fin K → ℝ) (ϕ : ℕ → n → ℂ)
    (hp_pos : ∀ t j, 0 < p t j)
    (hp_bud : ∀ t, (1 / (M : ℝ)) * (∑ i : Fin K, β i * p t i) ≤ pmax)
    (hϕ : ∀ t, IsUnitModulusPhase (ϕ t))
    (hinc : ∀ t : ℕ,
      let R : (n → ℂ) → Fin K → Matrix (Fin M) (Fin M) ℂ := fun ψ i ↦
        effectiveCovariance (βd i) (β2 i) (RBS i) H1 (irsReflectionMatrix α ψ) mCF (RIRS i)
      minWeightedSINR η
        (fun j ↦ deSINR κUE (p t) (deDeltaTrueFixedPoint κUE κBS σSq (p t) (R (ϕ t)) j) j) ≤
      minWeightedSINR η
        (fun j ↦ deSINR κUE (p (t + 1))
          (deDeltaTrueFixedPoint κUE κBS σSq (p (t + 1)) (R (ϕ (t + 1))) j) j)) :
    let R : (n → ℂ) → Fin K → Matrix (Fin M) (Fin M) ℂ := fun ψ i ↦
      effectiveCovariance (βd i) (β2 i) (RBS i) H1 (irsReflectionMatrix α ψ) mCF (RIRS i)
    let τ : ℕ → ℝ := fun t ↦
      minWeightedSINR η
        (fun j ↦ deSINR κUE (p t) (deDeltaTrueFixedPoint κUE κBS σSq (p t) (R (ϕ t)) j) j)
    let B : ℝ := deWeightedSINRUpperBound α mCF σSq pmax η β βd β2 H1 RBS RIRS
    Monotone τ ∧ (∀ t : ℕ, τ t ≤ B) ∧ BddAbove (Set.range τ) ∧
      Tendsto τ atTop (nhds (⨆ t : ℕ, τ t)) ∧ (⨆ t : ℕ, τ t) ≤ B := by
  intro R τ B
  have hbound : ∀ t : ℕ, τ t ≤ B := fun t ↦
    deMinWeightedSINR_le_of_feasible hM α hm hκUE hκBS hσ hη hβ hβd hβ2 H1 hRBS hRIRS
      (hp_pos t) (hp_bud t) (hϕ t)
  obtain ⟨hM', hB, hlim⟩ := alternating_optimization_converges hinc hbound
  exact ⟨hM', hbound, hB, hlim, ciSup_le hbound⟩

/-! ## Section 4: Concrete Intended-Domain Joint Non-Vacuity Witness -/

/-- Positive definiteness of the correlated $2 \times 2$ IRS spatial correlation matrix
$\begin{pmatrix} 1 & 1/2 \\ 1/2 & 1 \end{pmatrix}$. -/
private lemma correlatedRIRS2_posDef :
    (!![(1 : ℂ), (1 / 2 : ℂ); (1 / 2 : ℂ), (1 : ℂ)]).PosDef := by
  have heq : (!![(1 : ℂ), (1 / 2 : ℂ); (1 / 2 : ℂ), (1 : ℂ)]) =
      ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        ((1 / 2 : ℝ) : ℂ) • outerSelf (fun _ : Fin 2 ↦ (1 : ℂ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [outerSelf_apply] <;> norm_num
  rw [heq]
  have h1 : (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosDef :=
    Matrix.PosDef.one.smul (RCLike.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2))
  have h2 : (((1 / 2 : ℝ) : ℂ) • outerSelf (fun _ : Fin 2 ↦ (1 : ℂ))).PosSemidef :=
    (outerSelf_posSemidef _).smul (RCLike.ofReal_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2))
  exact h1.add_posSemidef h2

/-- Concrete non-degenerate $M = 2, N = 2, K = 2$ MISO-IRS system over $\mathbb{C}$ simultaneously
satisfying all standing paper hypotheses, active sum-power budget, normalized LMMSE combiners in
`IsFeasibleP1`, positive definiteness of the interference-plus-noise and DE inverse resolvent
matrices, and strict positivity of all instantaneous and DE SINR quantities. -/
theorem exists_intended_domain_joint_miso_irs_witness :
    ∃ (α σSq κUE κBS mCF pmax : ℝ) (η β βd β2 p : Fin 2 → ℝ)
      (H1 : Matrix (Fin 2) (Fin 2) ℂ) (RBS RIRS : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
      (ϕ : Fin 2 → ℂ) (h V : Fin 2 → Fin 2 → ℂ),
      let R : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun j ↦
        effectiveCovariance (βd j) (β2 j) (RBS j) H1 (irsReflectionMatrix α ϕ) mCF (RIRS j)
      let δ : Fin 2 → Fin 2 → ℝ := fun j ↦ deDeltaTrueFixedPoint κUE κBS σSq p R j
      (0 < α ∧ α ≤ 1) ∧ 0 < σSq ∧ 0 < κUE ∧ 0 < κBS ∧
        (0 < mCF ∧ mCF ^ 2 ≤ 1) ∧ 0 < pmax ∧
        (∀ j, 0 < η j ∧ 0 < β j ∧ 0 < βd j ∧ 0 < β2 j ∧ 0 < p j) ∧
        (∀ j, (RBS j).PosDef ∧ (RBS j).trace = (Fintype.card (Fin 2) : ℂ)) ∧
        (∀ j, (RIRS j).PosDef ∧ (RIRS j).trace = (Fintype.card (Fin 2) : ℂ) ∧ RIRS j 0 1 ≠ 0) ∧
        IsUnit H1 ∧
        (IsUnitModulusPhase ϕ ∧ ϕ 0 ≠ ϕ 1) ∧
        ((1 / (Fintype.card (Fin 2) : ℝ)) * (∑ i : Fin 2, β i * p i) = pmax) ∧
        IsFeasibleP1 β pmax V p ϕ ∧
        (∀ j, V j = normalizedLMMSEReceiver κUE κBS σSq p h j) ∧
        (∀ j, (interferencePlusNoiseMatrix κUE κBS σSq p h j).PosDef) ∧
        (∀ j, (deResolventInvMatrix κUE κBS σSq p (δ j) R j).PosDef) ∧
        (∀ j, (deResolventTrueInvMatrix κUE κBS σSq p (δ j) R j).PosDef) ∧
        (∀ j, 0 < instantaneousSINR κUE κBS σSq p h j (V j)) ∧
        (∀ j, 0 < optimalSINR κUE κBS σSq p h j) ∧
        (∀ j, 0 < δ j j) ∧
        (∀ j, 0 < deSINR κUE p (δ j) j) ∧
        (∀ j, 0 < deWeightedSINR κUE η p (δ j) j) := by
  let α : ℝ := 1
  let σSq : ℝ := 1
  let κUE : ℝ := 1 / 100
  let κBS : ℝ := 1 / 100
  let mCF : ℝ := 1 / 2
  let pmax : ℝ := 1 / 2
  let η : Fin 2 → ℝ := ![1, 2]
  let β : Fin 2 → ℝ := ![1, 1]
  let βd : Fin 2 → ℝ := ![1, 1]
  let β2 : Fin 2 → ℝ := ![1, 1]
  let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let H1 : Matrix (Fin 2) (Fin 2) ℂ := 1
  let RBS : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
  let RIRS : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
    fun _ ↦ !![(1 : ℂ), (1 / 2 : ℂ); (1 / 2 : ℂ), (1 : ℂ)]
  let ϕ : Fin 2 → ℂ := ![1, Complex.I]
  let h : Fin 2 → Fin 2 → ℂ := ![ ![1, 0], ![0, 1] ]
  let V : Fin 2 → Fin 2 → ℂ := fun j ↦ normalizedLMMSEReceiver κUE κBS σSq p h j
  refine ⟨α, σSq, κUE, κBS, mCF, pmax, η, β, βd, β2, p, H1, RBS, RIRS, ϕ, h, V, ?_⟩
  intro R δ
  have hκUE_nn : 0 ≤ κUE := by norm_num [κUE]
  have hκBS_nn : 0 ≤ κBS := by norm_num [κBS]
  have hσ_pos : 0 < σSq := by norm_num [σSq]
  have hm_le : mCF ^ 2 ≤ 1 := by norm_num [mCF]
  have hη_pos : ∀ j : Fin 2, 0 < η j := fun j ↦ by fin_cases j <;> norm_num [η]
  have hβ_pos : ∀ j : Fin 2, 0 < β j := fun j ↦ by fin_cases j <;> norm_num [β]
  have hβd_pos : ∀ j : Fin 2, 0 < βd j := fun j ↦ by fin_cases j <;> norm_num [βd]
  have hβ2_pos : ∀ j : Fin 2, 0 < β2 j := fun j ↦ by fin_cases j <;> norm_num [β2]
  have hp_pos : ∀ j : Fin 2, 0 < p j := fun j ↦ by fin_cases j <;> norm_num [p]
  have hp_nn : ∀ j : Fin 2, 0 ≤ p j := fun j ↦ (hp_pos j).le
  have hRBS_pd : ∀ j : Fin 2, (RBS j).PosDef := fun _ ↦ Matrix.PosDef.one
  have hRIRS_pd : ∀ j : Fin 2, (RIRS j).PosDef := fun _ ↦ correlatedRIRS2_posDef
  have hR_pd : ∀ j : Fin 2, (R j).PosDef := fun j ↦ by
    dsimp only [R]
    rw [effectiveCovariance_def, effectiveCovariance_irs_term_eq]
    have h1 : ((βd j : ℂ) • RBS j).PosDef :=
      (hRBS_pd j).smul (RCLike.ofReal_pos.mpr (hβd_pos j))
    have h2 : ((β2 j : ℂ) • ((H1 * irsReflectionMatrix α ϕ) *
        tildeRIRS mCF (RIRS j) * (H1 * irsReflectionMatrix α ϕ)ᴴ)).PosSemidef :=
      ((tildeRIRS_posSemidef hm_le (hRIRS_pd j).posSemidef).mul_mul_conjTranspose_same _).smul
        (RCLike.ofReal_nonneg.mpr (hβ2_pos j).le)
    exact h1.add_posSemidef h2
  have hR_psd : ∀ j : Fin 2, (R j).PosSemidef := fun j ↦ (hR_pd j).posSemidef
  have hϕ_um : IsUnitModulusPhase ϕ := (isUnitModulusPhase_iff ϕ).mpr fun i ↦ by
    fin_cases i <;> simp [ϕ]
  have hϕ_nt : ϕ 0 ≠ ϕ 1 := by
    intro hEq
    have him := congrArg Complex.im hEq
    simp [ϕ] at him
  have hh_ne : ∀ j : Fin 2, h j ≠ 0 := fun j h0 ↦ by
    fin_cases j
    · have h00 := congr_fun h0 0; simp [h] at h00
    · have h11 := congr_fun h0 1; simp [h] at h11
  have hbud_eq : (1 / (Fintype.card (Fin 2) : ℝ)) * (∑ i : Fin 2, β i * p i) = pmax := by
    simp [Fin.sum_univ_two, β, p, pmax]; norm_num
  have hnorm_opt : ∀ j : Fin 2,
      (∑ a : Fin 2, ‖V j a‖ ^ 2 = 1) ∧
        instantaneousSINR κUE κBS σSq p h j (V j) = optimalSINR κUE κBS σSq p h j := fun j ↦
    proposition1_normalizedLMMSEReceiver_optimal hκUE_nn hκBS_nn hσ_pos hp_nn h j (hh_ne j)
  have hfeas : IsFeasibleP1 β pmax V p ϕ :=
    (isFeasibleP1_iff β pmax V p ϕ).mpr ⟨hbud_eq.le, hp_pos, fun j ↦ (hnorm_opt j).1, hϕ_um⟩
  have hopt_pos : ∀ j : Fin 2, 0 < optimalSINR κUE κBS σSq p h j := fun j ↦ by
    rw [optimalSINR_def]
    exact mul_pos (div_pos (hp_pos j) (by norm_num))
      (quadFormReal_pos_of_posDef (sigmaMatrix_posDef hκUE_nn hκBS_nn hσ_pos hp_nn h j) (hh_ne j))
  have hδ_nn : ∀ j i : Fin 2, 0 ≤ δ j i := fun j i ↦
    deDeltaTrueFixedPoint_nonneg (by omega) hκUE_nn hκBS_nn hσ_pos hp_nn hR_psd j i
  have hδ_pos : ∀ j : Fin 2, 0 < δ j j := fun j ↦ by
    dsimp only [δ]
    rw [deDeltaTrueFixedPoint_def]
    have hRt := leaveOneOutRescaledCov_posSemidef' hκUE_nn hp_nn hR_psd j
    have hS := detRxDistortionMatrix_posSemidef hκBS_nn hp_nn hR_psd
    have hT_pd := detEquivResolvent_posDef hRt hS hσ_pos
      (detEquivFixedPoint_nonneg (by omega) hRt hS hσ_pos)
    exact deDeltaParam_pos j (hR_pd j) hT_pd
  have hdeSINR_pos : ∀ j : Fin 2, 0 < deSINR κUE p (δ j) j := fun j ↦ by
    rw [deSINR_def]
    have hpj := hp_pos j
    have hδj := hδ_pos j
    exact mul_pos hpj (div_pos hδj (by positivity))
  refine ⟨⟨by norm_num [α], by norm_num [α]⟩, hσ_pos, by norm_num [κUE], by norm_num [κBS],
    ⟨by norm_num [mCF], hm_le⟩, by norm_num [pmax],
    fun j ↦ ⟨hη_pos j, hβ_pos j, hβd_pos j, hβ2_pos j, hp_pos j⟩,
    fun j ↦ ⟨hRBS_pd j, by simp [RBS]⟩,
    fun j ↦ ⟨hRIRS_pd j, by simp [RIRS, Matrix.trace, Matrix.diag, Fin.sum_univ_two]; norm_num,
      by simp [RIRS]⟩,
    isUnit_one, ⟨hϕ_um, hϕ_nt⟩, hbud_eq, hfeas, fun _ ↦ rfl,
    fun j ↦ interferencePlusNoiseMatrix_posDef hκUE_nn hκBS_nn hσ_pos hp_nn h j,
    fun j ↦ deResolventInvMatrix_posDef hκUE_nn hκBS_nn hσ_pos hp_nn (hδ_nn j) hR_psd j,
    fun j ↦ deResolventTrueInvMatrix_posDef hκUE_nn hκBS_nn hσ_pos hp_nn (hδ_nn j) hR_psd j,
    fun j ↦ by rw [(hnorm_opt j).2]; exact hopt_pos j,
    hopt_pos, hδ_pos, hdeSINR_pos,
    fun j ↦ by rw [deWeightedSINR_def]; exact div_pos (hdeSINR_pos j) (hη_pos j)⟩

end Papers.arxiv_2107_02626
