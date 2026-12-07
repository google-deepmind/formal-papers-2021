module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Na Tang, Hongying Tang, Tho Le-Ngoc,
   Baoqing Li, and Xiaobing Yuan, "Lifetime Maximization for UAV-Enabled Cognitive-NOMA IoT
   Networks: Joint Location, Power, and Decoding Order Optimization", arXiv:2110.01133 (v2),
   https://arxiv.org/abs/2110.01133. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_01133.Defs
public import PaperLib.Optimization.Convex.FenchelRockafellar

import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Calculus.Gradient

/-!
# Optimal Power Allocation, Convexity, and Lagrange Duality

Formalization of Section III (`Global Optimization Solution`) and Appendix A of
`arXiv:2110.01133v2` (`IEEEtran.tex`):

1. **Optimal power & recurrence**: `closedFormPower`, `powerCoeff_succ`,
   `lemma1_closedFormPower_eq`, `closedFormPower_le_of_qos`, `eq_closedFormPower_of_qos_eq`, and
   reduction to `IsFeasibleP2Loc`.
2. **Convexity & primal attainment**: `LocIdx`, `locConstraints`,
   `mem_ineqFeasibleSet_locConstraints_iff`, `convexOn_locConstraints`,
   `exists_isMinOn_P2Loc_of_nonempty`, `exists_min_P2Loc_of_feasible`.
3. **Lagrangian & dual boundedness**: `dualLagrangian`, `dualLagrangian_eq_ineqLagrangian`,
   `dualValEReal`, `lemma2_literal_bddAbove_counterexample`, `lemma2_bddBelow_iff_sum_eq_one`.
4. **KKT `qStar`, Slater duality, subgradients, & exhaustive search**: `qStar`, `dualFn`,
   `dualLagrangian_eq_dualFn_add_sq`, `isMin_dualLagrangian_qStar`,
   `hasGradientAt_dualLagrangian_qStar`, `exists_dualOptimal_of_hasSlaterCondition`,
   `dualNeg_subgradient`, `exists_perm_optVal_eq_globalInf`, `exists_perm_optVal_eq_globalSup_P1`.

## Main declarations

* `Papers.arxiv_2110_01133.closedFormPower`, `lemma1_closedFormPower_eq`,
  `closedFormPower_le_of_qos`, `eq_closedFormPower_of_qos_eq`,
  `isFeasibleP2Loc_iff_exists_isFeasibleP2`.
* `Papers.arxiv_2110_01133.LocIdx`, `locConstraints`, `convexOn_locConstraints`,
  `exists_isMinOn_P2Loc_of_nonempty`, `exists_min_P2Loc_of_feasible`.
* `Papers.arxiv_2110_01133.dualLagrangian`, `dualValEReal`, `qStar`, `dualFn`,
  `lemma2_literal_bddAbove_counterexample`, `lemma2_bddBelow_iff_sum_eq_one`,
  `isMin_dualLagrangian_qStar`, `hasGradientAt_dualLagrangian_qStar`.
* `Papers.arxiv_2110_01133.exists_dualOptimal_of_hasSlaterCondition`,
  `exists_primal_dual_optimal_of_hasSlaterCondition`, `dualDeltaLam`, `dualDeltaMu`,
  `dualDeltaV`, `dualNeg_subgradient`, `sum_lam_E_subgradients`,
  `exists_hasSlaterCondition_fin2`.
* `Papers.arxiv_2110_01133.permOptVal`, `isLeast_permOptVal_of_feasible`,
  `exists_perm_optVal_eq_globalInf`, `exists_perm_optVal_eq_globalSup_P1`.

## Source correspondence

Read against `IEEEtran.tex` (`arXiv:2110.01133v2`):

* Lemma 1 (`IEEEtran.tex:494–499`, Appendix A `IEEEtran.tex:1114–1138`, Eq. (18)):
  `closedFormPower`, `lemma1_closedFormPower_eq`, `eq_closedFormPower_of_qos_eq`.
* Problem (11)/(12)/(19): `locConstraints`, `convex_ineqFeasibleSet_locConstraints`,
  `exists_isMinOn_P2Loc_of_nonempty`, `exists_min_P2Loc_of_feasible`.
* Lagrangian (Eq. (23)), dual (Eq. (20)), Lemma 2: `dualLagrangian`, `dualValEReal`,
  `lemma2_literal_bddAbove_counterexample`, `lemma2_bddBelow_iff_sum_eq_one`.
* KKT solution (Eq. (21)), Slater strong duality, subgradients
  (`IEEEtran.tex:552–553`), Algorithms 1–2,
  and Problem (8): `qStar`, `hasGradientAt_dualLagrangian_qStar`,
  `exists_dualOptimal_of_hasSlaterCondition`, `dualNeg_subgradient`, `sum_lam_E_subgradients`,
  `exists_perm_optVal_eq_globalInf`, `exists_perm_optVal_eq_globalSup_P1`.

## Formalization Notes

* Lemma 2 (`IEEEtran.tex:523–529`) claims `f(λ, μ, v) < +∞` implies
  `∑ λ_m E_{π(m)} = 1`. In fact `f(λ, μ, v) < +∞` holds unconditionally, whereas
  `∑ λ_m E_{π(m)} = 1` characterizes `f > -∞` (`lemma2_literal_bddAbove_counterexample`,
  `lemma2_bddBelow_iff_sum_eq_one`).
-/

public section
noncomputable section

open scoped BigOperators Gradient InnerProductSpace

namespace Papers.arxiv_2110_01133

/-! ### 1. Optimal Closed-Form Transmit Power and Lemma 1 -/

section OptimalPower

/-- Closed-form transmit power allocation `p*_k = c_{π⁻¹(k)} (‖q - w_k‖² + H²)` achieving exact
QoS equality for all devices under decoding permutation `π`. -/
def closedFormPower {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq r_star : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) (π : Equiv.Perm (Fin K)) (k : Fin K) : ℝ :=
  powerCoeff K r_star sigmaSq ρ₀ (π.symm k) * distSq q (w k) H

/-- Defining formula for `closedFormPower`. -/
theorem closedFormPower_def {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2))
    (H ρ₀ sigmaSq r_star : ℝ) (q : EuclideanSpace ℝ (Fin 2)) (π : Equiv.Perm (Fin K)) :
    closedFormPower w H ρ₀ sigmaSq r_star q π =
      fun k ↦ powerCoeff K r_star sigmaSq ρ₀ (π.symm k) * distSq q (w k) H := by rfl

/-- Evaluation lemma for `closedFormPower`. -/
@[simp, grind =]
theorem closedFormPower_apply {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2))
    (H ρ₀ sigmaSq r_star : ℝ) (q : EuclideanSpace ℝ (Fin 2)) (π : Equiv.Perm (Fin K))
    (k : Fin K) : closedFormPower w H ρ₀ sigmaSq r_star q π k =
      powerCoeff K r_star sigmaSq ρ₀ (π.symm k) * distSq q (w k) H := by rfl

/-- Evaluation of `closedFormPower` at the `m`-th decoded device `π m`. -/
theorem closedFormPower_perm_apply {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2))
    (H ρ₀ sigmaSq r_star : ℝ) (q : EuclideanSpace ℝ (Fin 2)) (π : Equiv.Perm (Fin K))
    (m : Fin K) : closedFormPower w H ρ₀ sigmaSq r_star q π (π m) =
      powerCoeff K r_star sigmaSq ρ₀ m * distSq q (w (π m)) H := by
  simp only [closedFormPower_apply, Equiv.symm_apply_apply]

/-- `closedFormPower` is strictly positive under positive model parameters. -/
theorem closedFormPower_pos {K : ℕ} {w : Fin K → EuclideanSpace ℝ (Fin 2)}
    {H ρ₀ sigmaSq r_star : ℝ} (hH : 0 < H) (hρ : 0 < ρ₀) (hσ : 0 < sigmaSq) (hr : 0 < r_star)
    (q : EuclideanSpace ℝ (Fin 2)) (π : Equiv.Perm (Fin K)) (k : Fin K) :
    0 < closedFormPower w H ρ₀ sigmaSq r_star q π k :=
  mul_pos (powerCoeff_pos hr hσ hρ _) (distSq_pos hH)

/-- Geometric step ratio `c_m = 2^{r*} c_{m+1}` for adjacent decoding ranks. -/
theorem powerCoeff_succ {K : ℕ} {r_star sigmaSq ρ₀ : ℝ} (m : ℕ) (hm : m + 1 < K) :
    powerCoeff K r_star sigmaSq ρ₀ ⟨m, Nat.lt_of_succ_lt hm⟩ =
      (2 : ℝ) ^ r_star * powerCoeff K r_star sigmaSq ρ₀ ⟨m + 1, hm⟩ := by
  rw [powerCoeff_apply, powerCoeff_apply, show K - 1 - m = (K - 1 - (m + 1)) + 1 by omega,
    Nat.cast_add, Nat.cast_one, add_mul, one_mul, Real.rpow_add (by norm_num)]; ring

private lemma interferencePower_last {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H ρ₀ : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) (p : Fin K → ℝ) (π : Equiv.Perm (Fin K)) (m : Fin K)
    (hm : m.val + 1 = K) : interferencePower w H ρ₀ q p π m = 0 := by
  rw [interferencePower_apply]
  exact Finset.sum_eq_zero fun n _ ↦ by
    simp [show ¬ m < n from fun hlt ↦ by have : m.val < n.val := hlt; omega]

private lemma interferencePower_succ_split {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2))
    (H ρ₀ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) (p : Fin K → ℝ) (π : Equiv.Perm (Fin K))
    (m : Fin K) (hm : m.val + 1 < K) :
    interferencePower w H ρ₀ q p π m =
      p (π ⟨m.val + 1, hm⟩) * channelGain ρ₀ H q (w (π ⟨m.val + 1, hm⟩)) +
        interferencePower w H ρ₀ q p π ⟨m.val + 1, hm⟩ := by
  let m1 : Fin K := ⟨m.val + 1, hm⟩
  change _ = p (π m1) * channelGain ρ₀ H q (w (π m1)) + interferencePower w H ρ₀ q p π m1
  have hlt1 : m < m1 := Nat.lt_succ_self m.val
  rw [interferencePower_apply, interferencePower_apply,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m1),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m1),
    ite_eq_left_iff.mpr (fun h ↦ absurd hlt1 h),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl m1)), zero_add]
  congr 1; refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hne : n ≠ m1 := Finset.ne_of_mem_erase hn
  simp [show m < n ↔ m1 < n from
    ⟨fun h ↦ Nat.lt_of_le_of_ne (Nat.succ_le_of_lt h) fun h' ↦ hne (Fin.ext h'.symm),
     fun h ↦ lt_trans hlt1 h⟩]

private lemma closedFormPower_mul_channelGain {K : ℕ} {w : Fin K → EuclideanSpace ℝ (Fin 2)}
    {H ρ₀ sigmaSq r_star : ℝ} (hH : 0 < H) (q : EuclideanSpace ℝ (Fin 2))
    (π : Equiv.Perm (Fin K)) (m : Fin K) :
    closedFormPower w H ρ₀ sigmaSq r_star q π (π m) * channelGain ρ₀ H q (w (π m)) =
      powerCoeff K r_star sigmaSq ρ₀ m * ρ₀ := by
  rw [closedFormPower_perm_apply, channelGain_apply]
  have hd : distSq q (w (π m)) H ≠ 0 := (distSq_pos hH).ne'; field_simp [hd]

/-- Closed-form minimal power allocation `closedFormPower` satisfies the exact NOMA QoS
recurrence for every decoding rank `m : Fin K`. -/
theorem lemma1_closedFormPower_eq {K : ℕ} {w : Fin K → EuclideanSpace ℝ (Fin 2)}
    {H ρ₀ sigmaSq r_star : ℝ} (hH : 0 < H) (hρ : 0 < ρ₀)
    (q : EuclideanSpace ℝ (Fin 2)) (π : Equiv.Perm (Fin K)) (m : Fin K) :
    closedFormPower w H ρ₀ sigmaSq r_star q π (π m) * channelGain ρ₀ H q (w (π m)) =
      ((2 : ℝ) ^ r_star - 1) *
        (interferencePower w H ρ₀ q (closedFormPower w H ρ₀ sigmaSq r_star q π) π m +
          sigmaSq) := by
  suffices haux : ∀ d (m : Fin K), K - 1 - m.val = d →
      closedFormPower w H ρ₀ sigmaSq r_star q π (π m) * channelGain ρ₀ H q (w (π m)) =
        ((2 : ℝ) ^ r_star - 1) * (interferencePower w H ρ₀ q
          (closedFormPower w H ρ₀ sigmaSq r_star q π) π m + sigmaSq) from
    haux (K - 1 - m.val) m rfl
  intro d; induction d with
  | zero =>
    intro m hm
    rw [interferencePower_last w H ρ₀ q _ π m (by omega), zero_add,
      closedFormPower_mul_channelGain hH, powerCoeff_apply, hm]
    simp only [Nat.cast_zero, zero_mul, Real.rpow_zero, mul_one]
    have hρne : ρ₀ ≠ 0 := hρ.ne'; field_simp [hρne]
  | succ d ih =>
    intro m hm; have hm1 : m.val + 1 < K := by omega
    let m1 : Fin K := ⟨m.val + 1, hm1⟩
    have hih := ih m1 (by simp [m1]; omega)
    rw [interferencePower_succ_split w H ρ₀ q _ π m hm1]
    have hLHS : closedFormPower w H ρ₀ sigmaSq r_star q π (π m) *
        channelGain ρ₀ H q (w (π m)) = (2 : ℝ) ^ r_star * (closedFormPower w H ρ₀ sigmaSq
        r_star q π (π m1) * channelGain ρ₀ H q (w (π m1))) := by
      rw [closedFormPower_mul_channelGain hH, closedFormPower_mul_channelGain hH]
      have hpc := powerCoeff_succ (K := K) (r_star := r_star) (sigmaSq := sigmaSq) (ρ₀ := ρ₀)
        m.val hm1
      change powerCoeff K r_star sigmaSq ρ₀ ⟨m.val, _⟩ * ρ₀ =
        (2 : ℝ) ^ r_star * (powerCoeff K r_star sigmaSq ρ₀ m1 * ρ₀)
      rw [hpc]; ring
    change _ = ((2 : ℝ) ^ r_star - 1) * (_ + _ + sigmaSq); rw [hLHS, hih]; ring

/-- Any transmit power allocation satisfying the linearized NOMA QoS constraints dominates
`closedFormPower` componentwise when `r_star ≥ 0`. -/
theorem closedFormPower_le_of_qos {K : ℕ} {w : Fin K → EuclideanSpace ℝ (Fin 2)}
    {H ρ₀ sigmaSq r_star : ℝ} (hH : 0 < H) (hρ : 0 < ρ₀) (hr : 0 ≤ r_star)
    {q : EuclideanSpace ℝ (Fin 2)} {p : Fin K → ℝ} {π : Equiv.Perm (Fin K)}
    (hqos : ∀ m : Fin K,
      ((2 : ℝ) ^ r_star - 1) * (interferencePower w H ρ₀ q p π m + sigmaSq) ≤
        p (π m) * channelGain ρ₀ H q (w (π m))) :
    ∀ k : Fin K, closedFormPower w H ρ₀ sigmaSq r_star q π k ≤ p k := by
  suffices hperm : ∀ d (m : Fin K), K - 1 - m.val = d →
      closedFormPower w H ρ₀ sigmaSq r_star q π (π m) ≤ p (π m) from
    fun k ↦ by simpa using hperm (K - 1 - (π.symm k).val) (π.symm k) rfl
  intro d; induction d using Nat.strong_induction_on with | ind d ih =>
  rintro m rfl
  have hint : interferencePower w H ρ₀ q (closedFormPower w H ρ₀ sigmaSq r_star q π) π m ≤
      interferencePower w H ρ₀ q p π m := by
    rw [interferencePower_apply, interferencePower_apply]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    split_ifs with hlt
    · have : m.val < n.val := hlt
      exact mul_le_mul_of_nonneg_right (ih _ (by omega) n rfl) (channelGain_pos hρ hH).le
    · exact le_rfl
  have h1 := lemma1_closedFormPower_eq (w := w) (sigmaSq := sigmaSq) (r_star := r_star) hH
    hρ q π m
  have hmul := mul_le_mul_of_nonneg_left (add_le_add hint (le_refl sigmaSq))
    (sub_nonneg.mpr (Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) hr))
  exact le_of_mul_le_mul_right (by linarith [hqos m]) (channelGain_pos hρ hH)

/-- Uniqueness of the equality QoS power solution: any `p` solving the linearized QoS
recurrence with equality coincides with `closedFormPower`. -/
theorem eq_closedFormPower_of_qos_eq {K : ℕ} {w : Fin K → EuclideanSpace ℝ (Fin 2)}
    {H ρ₀ sigmaSq r_star : ℝ} (hH : 0 < H) (hρ : 0 < ρ₀)
    {q : EuclideanSpace ℝ (Fin 2)} {p : Fin K → ℝ} {π : Equiv.Perm (Fin K)}
    (hqos : ∀ m : Fin K,
      p (π m) * channelGain ρ₀ H q (w (π m)) =
        ((2 : ℝ) ^ r_star - 1) * (interferencePower w H ρ₀ q p π m + sigmaSq)) :
    p = closedFormPower w H ρ₀ sigmaSq r_star q π := by
  suffices hperm : ∀ d (m : Fin K), K - 1 - m.val = d →
      p (π m) = closedFormPower w H ρ₀ sigmaSq r_star q π (π m) from
    funext fun k ↦ by simpa using hperm (K - 1 - (π.symm k).val) (π.symm k) rfl
  intro d; induction d using Nat.strong_induction_on with | ind d ih =>
  rintro m rfl
  have hint : interferencePower w H ρ₀ q p π m =
      interferencePower w H ρ₀ q (closedFormPower w H ρ₀ sigmaSq r_star q π) π m := by
    rw [interferencePower_apply, interferencePower_apply]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    split_ifs with hlt
    · have : m.val < n.val := hlt; rw [ih _ (by omega) n rfl]
    · rfl
  have h1 := lemma1_closedFormPower_eq (w := w) (sigmaSq := sigmaSq) (r_star := r_star) hH
    hρ q π m
  have h2 := hqos m; rw [hint] at h2
  exact mul_right_cancel₀ (channelGain_pos hρ hH).ne' (h2.trans h1.symm)

/-- Exact equivalence between `IsFeasibleP2Loc` and `IsFeasibleP2Lin` at `closedFormPower`. -/
theorem isFeasibleP2Loc_iff_isFeasibleP2Lin_closedFormPower {K : ℕ}
    {w : Fin K → EuclideanSpace ℝ (Fin 2)} {H ρ₀ sigmaSq : ℝ} {E P_tilde : Fin K → ℝ}
    {P_c r_star : ℝ} (hH : 0 < H) (hρ : 0 < ρ₀) (hσ : 0 < sigmaSq) (hr : 0 < r_star)
    (ζ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) (π : Equiv.Perm (Fin K)) :
    IsFeasibleP2Loc w H ρ₀ sigmaSq E P_tilde P_c r_star ζ q π ↔
      IsFeasibleP2Lin w H ρ₀ sigmaSq E P_tilde P_c r_star ζ q
        (closedFormPower w H ρ₀ sigmaSq r_star q π) π := by
  rw [isFeasibleP2Loc_def, isFeasibleP2Lin_def]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨fun m ↦ ?_, fun m ↦ ?_,
      fun m ↦ (lemma1_closedFormPower_eq hH hρ q π m).ge, h3⟩,
    fun ⟨h1, h2, _, h3⟩ ↦ ⟨fun m ↦ ?_, fun m ↦ ?_, h3⟩⟩
  · rw [closedFormPower_perm_apply]; linarith [h1 m]
  · rw [closedFormPower_perm_apply]
    have hc := powerCoeff_pos hr hσ hρ m
    refine ⟨mul_nonneg hc.le (distSq_pos hH).le, ?_⟩
    have hbar := h2 m; rw [barPower_apply, le_div_iff₀ hc] at hbar; linarith
  · have hm := h1 m; rw [closedFormPower_perm_apply] at hm; linarith
  · have hm := (h2 m).2; rw [closedFormPower_perm_apply] at hm
    rw [barPower_apply, le_div_iff₀ (powerCoeff_pos hr hσ hρ m)]; linarith

/-- Reduced location problem `IsFeasibleP2Loc` is equivalent to `∃ p, IsFeasibleP2Lin ...`. -/
theorem isFeasibleP2Loc_iff_exists_isFeasibleP2Lin {K : ℕ}
    {w : Fin K → EuclideanSpace ℝ (Fin 2)} {H ρ₀ sigmaSq : ℝ} {E P_tilde : Fin K → ℝ}
    {P_c r_star : ℝ} (hH : 0 < H) (hρ : 0 < ρ₀) (hσ : 0 < sigmaSq) (hr : 0 < r_star)
    (ζ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) (π : Equiv.Perm (Fin K)) :
    IsFeasibleP2Loc w H ρ₀ sigmaSq E P_tilde P_c r_star ζ q π ↔
      ∃ p, IsFeasibleP2Lin w H ρ₀ sigmaSq E P_tilde P_c r_star ζ q p π := by
  refine ⟨fun h ↦
    ⟨_, (isFeasibleP2Loc_iff_isFeasibleP2Lin_closedFormPower hH hρ hσ hr ζ q π).mp h⟩, ?_⟩
  rintro ⟨p, hp⟩; rw [isFeasibleP2Lin_def] at hp; rcases hp with ⟨h1, h2, hqos, hsort⟩
  have hle := closedFormPower_le_of_qos hH hρ hr.le hqos
  rw [isFeasibleP2Loc_def]; refine ⟨fun m ↦ ?_, fun m ↦ ?_, hsort⟩
  · have hpm := hle (π m); rw [closedFormPower_perm_apply] at hpm; linarith [h1 m]
  · have hpm := hle (π m); rw [closedFormPower_perm_apply] at hpm
    rw [barPower_apply, le_div_iff₀ (powerCoeff_pos hr hσ hρ m)]; linarith [(h2 m).2]

/-- Reduced location problem `IsFeasibleP2Loc` is equivalent to `∃ p, IsFeasibleP2 ...`. -/
theorem isFeasibleP2Loc_iff_exists_isFeasibleP2 {K : ℕ}
    {w : Fin K → EuclideanSpace ℝ (Fin 2)} {H ρ₀ sigmaSq : ℝ} {E P_tilde : Fin K → ℝ}
    {P_c r_star : ℝ} (hH : 0 < H) (hρ : 0 < ρ₀) (hσ : 0 < sigmaSq) (hr : 0 < r_star)
    (ζ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) (π : Equiv.Perm (Fin K)) :
    IsFeasibleP2Loc w H ρ₀ sigmaSq E P_tilde P_c r_star ζ q π ↔
      ∃ p, IsFeasibleP2 w H ρ₀ sigmaSq E P_tilde P_c r_star ζ q p π := by
  rw [isFeasibleP2Loc_iff_exists_isFeasibleP2Lin hH hρ hσ hr]
  exact exists_congr fun p ↦ (isFeasibleP2_iff_isFeasibleP2Lin hH hρ hσ ζ q p π).symm

/-- For fixed `(q, p, π)` feasible for `IsFeasibleP2Lin`, the closed-form epigraph level
`max_m ((closedFormPower (π m) + P_c) / E (π m))` is `≤ ζ` and feasible for `IsFeasibleP2Loc`. -/
theorem closedFormPower_min_zeta {K : ℕ} (hK : 0 < K)
    {w : Fin K → EuclideanSpace ℝ (Fin 2)} {H ρ₀ sigmaSq : ℝ} {E P_tilde : Fin K → ℝ}
    {P_c r_star : ℝ} (hH : 0 < H) (hρ : 0 < ρ₀) (hσ : 0 < sigmaSq) (hr : 0 < r_star)
    (hE : ∀ k, 0 < E k) {ζ : ℝ} {q : EuclideanSpace ℝ (Fin 2)} {p : Fin K → ℝ}
    {π : Equiv.Perm (Fin K)}
    (hp : IsFeasibleP2Lin w H ρ₀ sigmaSq E P_tilde P_c r_star ζ q p π) :
    let ζ₀ := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩) fun m : Fin K ↦
      (closedFormPower w H ρ₀ sigmaSq r_star q π (π m) + P_c) / E (π m)
    ζ₀ ≤ ζ ∧ IsFeasibleP2Loc w H ρ₀ sigmaSq E P_tilde P_c r_star ζ₀ q π := by
  intro ζ₀
  have hloc := (isFeasibleP2Loc_iff_exists_isFeasibleP2Lin hH hρ hσ hr ζ q π).mpr ⟨p, hp⟩
  rw [isFeasibleP2Loc_def] at hloc ⊢
  refine ⟨Finset.sup'_le _ _ fun m _ ↦ ?_, fun m ↦ ?_, hloc.2.1, hloc.2.2⟩
  · rw [closedFormPower_perm_apply, div_le_iff₀ (hE (π m))]; linarith [hloc.1 m]
  · have hle : (closedFormPower w H ρ₀ sigmaSq r_star q π (π m) + P_c) / E (π m) ≤ ζ₀ :=
      Finset.le_sup' (fun m : Fin K ↦
        (closedFormPower w H ρ₀ sigmaSq r_star q π (π m) + P_c) / E (π m)) (Finset.mem_univ m)
    rw [closedFormPower_perm_apply, div_le_iff₀ (hE (π m))] at hle; linarith

end OptimalPower

/-! ### 2. Convexity and Primal Attainment of the Reduced Location Problem -/

section ConvexityAndAttainment

/-- Constraint index type for the reduced convex location problem `IsFeasibleP2Loc`. -/
abbrev LocIdx (K : ℕ) : Type := Fin K ⊕ Fin K ⊕ Fin (K - 1)

/-- Inequality constraint family `g_i(ζ, q) ≤ 0` encoding `IsFeasibleP2Loc`. -/
def locConstraints {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ)
    (E P_tilde : Fin K → ℝ) (P_c r_star : ℝ) (π : Equiv.Perm (Fin K)) :
    LocIdx K → (ℝ × EuclideanSpace ℝ (Fin 2)) → ℝ
  | Sum.inl m => fun x ↦
      P_c + powerCoeff K r_star sigmaSq ρ₀ m * distSq x.2 (w (π m)) H - x.1 * E (π m)
  | Sum.inr (Sum.inl m) => fun x ↦
      distSq x.2 (w (π m)) H - barPower K r_star sigmaSq ρ₀ P_tilde π m
  | Sum.inr (Sum.inr m) => fun x ↦
      2 * ⟪w (π ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩) -
          w (π ⟨m.val, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub m.isLt)⟩), x.2⟫_ℝ -
        (‖w (π ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩)‖ ^ 2 -
          ‖w (π ⟨m.val, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub m.isLt)⟩)‖ ^ 2)

/-- Defining equation for `locConstraints`. -/
theorem locConstraints_def {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ)
    (E P_tilde : Fin K → ℝ) (P_c r_star : ℝ) (π : Equiv.Perm (Fin K)) :
    locConstraints w H ρ₀ sigmaSq E P_tilde P_c r_star π =
      fun i x ↦ match i with
      | Sum.inl m =>
          P_c + powerCoeff K r_star sigmaSq ρ₀ m * distSq x.2 (w (π m)) H - x.1 * E (π m)
      | Sum.inr (Sum.inl m) =>
          distSq x.2 (w (π m)) H - barPower K r_star sigmaSq ρ₀ P_tilde π m
      | Sum.inr (Sum.inr m) =>
          2 * ⟪w (π ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩) -
              w (π ⟨m.val, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub m.isLt)⟩), x.2⟫_ℝ -
            (‖w (π ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩)‖ ^ 2 -
              ‖w (π ⟨m.val, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub m.isLt)⟩)‖ ^ 2) := by
  funext i x; rcases i with m | (m | m) <;> rfl

/-- Evaluation of `locConstraints` on the battery-lifetime epigraph block. -/
@[simp, grind =]
theorem locConstraints_inl {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ)
    (E P_tilde : Fin K → ℝ) (P_c r_star : ℝ) (π : Equiv.Perm (Fin K)) (m : Fin K)
    (x : ℝ × EuclideanSpace ℝ (Fin 2)) :
    locConstraints w H ρ₀ sigmaSq E P_tilde P_c r_star π (Sum.inl m) x =
      P_c + powerCoeff K r_star sigmaSq ρ₀ m * distSq x.2 (w (π m)) H - x.1 * E (π m) := by rfl

/-- Evaluation of `locConstraints` on the peak allowable power block. -/
@[simp, grind =]
theorem locConstraints_inr_inl {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ)
    (E P_tilde : Fin K → ℝ) (P_c r_star : ℝ) (π : Equiv.Perm (Fin K)) (m : Fin K)
    (x : ℝ × EuclideanSpace ℝ (Fin 2)) :
    locConstraints w H ρ₀ sigmaSq E P_tilde P_c r_star π (Sum.inr (Sum.inl m)) x =
      distSq x.2 (w (π m)) H - barPower K r_star sigmaSq ρ₀ P_tilde π m := by rfl

/-- Evaluation of `locConstraints` on the linearized decoding-order block. -/
@[simp, grind =]
theorem locConstraints_inr_inr {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ)
    (E P_tilde : Fin K → ℝ) (P_c r_star : ℝ) (π : Equiv.Perm (Fin K)) (m : Fin (K - 1))
    (x : ℝ × EuclideanSpace ℝ (Fin 2)) :
    locConstraints w H ρ₀ sigmaSq E P_tilde P_c r_star π (Sum.inr (Sum.inr m)) x =
      2 * ⟪w (π ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩) -
          w (π ⟨m.val, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub m.isLt)⟩), x.2⟫_ℝ -
        (‖w (π ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩)‖ ^ 2 -
          ‖w (π ⟨m.val, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub m.isLt)⟩)‖ ^ 2) := by rfl

/-- Equivalence between `TauCeti.ineqFeasibleSet Set.univ (locConstraints ...)` and
`IsFeasibleP2Loc`. -/
theorem mem_ineqFeasibleSet_locConstraints_iff {K : ℕ}
    (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ) (E P_tilde : Fin K → ℝ)
    (P_c r_star : ℝ) (π : Equiv.Perm (Fin K)) (x : ℝ × EuclideanSpace ℝ (Fin 2)) :
    x ∈ TauCeti.ineqFeasibleSet Set.univ
        (locConstraints w H ρ₀ sigmaSq E P_tilde P_c r_star π) ↔
      IsFeasibleP2Loc w H ρ₀ sigmaSq E P_tilde P_c r_star x.1 x.2 π := by
  rw [TauCeti.mem_ineqFeasibleSet_iff, isFeasibleP2Loc_def, isLinearDistSorted_def]
  simp only [Set.mem_univ, true_and]
  refine ⟨fun h ↦ ⟨fun m ↦ sub_nonpos.mp (by simpa using h (Sum.inl m)),
      fun m ↦ sub_nonpos.mp (by simpa using h (Sum.inr (Sum.inl m))),
      fun m hm ↦ sub_nonpos.mp (by simpa using h (Sum.inr (Sum.inr ⟨m, by omega⟩)))⟩,
    fun ⟨h1, h2, h3⟩ i ↦ ?_⟩
  rcases i with m | (m | m)
  · simpa [sub_nonpos] using h1 m
  · simpa [sub_nonpos] using h2 m
  · simpa [sub_nonpos] using h3 m.val (Nat.add_lt_of_lt_sub m.isLt)

private lemma convexOn_norm_sq_sub (w₀ : EuclideanSpace ℝ (Fin 2)) :
    ConvexOn ℝ Set.univ (fun q : EuclideanSpace ℝ (Fin 2) ↦ ‖q - w₀‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
  have hshift : a • x + b • y - w₀ = a • (x - w₀) + b • (y - w₀) := by
    have hw : w₀ = (a + b) • w₀ := by rw [hab, one_smul]
    nth_rw 1 [hw]; rw [add_smul]; module
  rw [hshift, norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
    Real.norm_of_nonneg hb, real_inner_smul_left, real_inner_smul_right]
  have hsq : 0 ≤ a * b * ‖(x - w₀) - (y - w₀)‖ ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  rw [norm_sub_sq_real] at hsq
  linarith [show (a * ‖x - w₀‖) ^ 2 + 2 * (a * (b * ⟪x - w₀, y - w₀⟫_ℝ)) + (b * ‖y - w₀‖) ^ 2 +
    a * b * (‖x - w₀‖ ^ 2 - 2 * ⟪x - w₀, y - w₀⟫_ℝ + ‖y - w₀‖ ^ 2) =
    a * ‖x - w₀‖ ^ 2 + b * ‖y - w₀‖ ^ 2 by
    linear_combination (a * ‖x - w₀‖ ^ 2 + b * ‖y - w₀‖ ^ 2) * hab]

private lemma powerCoeff_nonneg {K : ℕ} {r_star sigmaSq ρ₀ : ℝ}
    (hr : 0 ≤ r_star) (hσ : 0 ≤ sigmaSq) (hρ : 0 < ρ₀) (m : Fin K) :
    0 ≤ powerCoeff K r_star sigmaSq ρ₀ m := by
  rw [powerCoeff_apply]
  exact mul_nonneg (div_nonneg (mul_nonneg (sub_nonneg.mpr
    (Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) hr)) hσ) hρ.le)
    (Real.rpow_nonneg (by norm_num) _)

/-- Every constraint function `locConstraints ... i` is convex on `Set.univ` when `r_star ≥ 0`,
`sigmaSq ≥ 0`, and `ρ₀ > 0`. -/
theorem convexOn_locConstraints {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ)
    (E P_tilde : Fin K → ℝ) (P_c r_star : ℝ) (π : Equiv.Perm (Fin K))
    (hr : 0 ≤ r_star) (hσ : 0 ≤ sigmaSq) (hρ : 0 < ρ₀) (i : LocIdx K) :
    ConvexOn ℝ Set.univ (locConstraints w H ρ₀ sigmaSq E P_tilde P_c r_star π i) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
  rcases i with m | (m | m)
  · simp only [locConstraints_inl, distSq_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    set c := powerCoeff K r_star sigmaSq ρ₀ m
    have hq := (convexOn_norm_sq_sub (w (π m))).2 (Set.mem_univ x.2) (Set.mem_univ y.2)
      ha hb hab
    simp only [smul_eq_mul] at hq
    linarith [mul_le_mul_of_nonneg_left hq (powerCoeff_nonneg hr hσ hρ m),
      show a * (P_c + c * H ^ 2) + b * (P_c + c * H ^ 2) = P_c + c * H ^ 2 by
        linear_combination (P_c + c * H ^ 2) * hab]
  · simp only [locConstraints_inr_inl, distSq_apply, Prod.snd_add, Prod.smul_snd]
    have hq := (convexOn_norm_sq_sub (w (π m))).2 (Set.mem_univ x.2) (Set.mem_univ y.2)
      ha hb hab
    simp only [smul_eq_mul] at hq; set B := barPower K r_star sigmaSq ρ₀ P_tilde π m
    linarith [show a * (H ^ 2 - B) + b * (H ^ 2 - B) = H ^ 2 - B by
      linear_combination (H ^ 2 - B) * hab]
  · simp only [locConstraints_inr_inr, Prod.snd_add, Prod.smul_snd, inner_add_right,
      real_inner_smul_right]
    set C := ‖w (π ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩)‖ ^ 2 -
      ‖w (π ⟨m.val, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub m.isLt)⟩)‖ ^ 2
    linarith [show a * C + b * C = C by linear_combination C * hab]

/-- Convexity of the feasible set of the reduced UAV-location problem encoded by
`locConstraints`. -/
theorem convex_ineqFeasibleSet_locConstraints {K : ℕ}
    (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ) (E P_tilde : Fin K → ℝ)
    (P_c r_star : ℝ) (π : Equiv.Perm (Fin K))
    (hr : 0 ≤ r_star) (hσ : 0 ≤ sigmaSq) (hρ : 0 < ρ₀) :
    Convex ℝ (TauCeti.ineqFeasibleSet Set.univ
      (locConstraints w H ρ₀ sigmaSq E P_tilde P_c r_star π)) :=
  TauCeti.convex_ineqFeasibleSet convex_univ
    (convexOn_locConstraints w H ρ₀ sigmaSq E P_tilde P_c r_star π hr hσ hρ)

/-- Continuity of each constraint function in `locConstraints`. -/
theorem continuous_locConstraints {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2))
    (H ρ₀ sigmaSq : ℝ) (E P_tilde : Fin K → ℝ) (P_c r_star : ℝ) (π : Equiv.Perm (Fin K))
    (i : LocIdx K) :
    Continuous (locConstraints w H ρ₀ sigmaSq E P_tilde P_c r_star π i) := by
  rw [locConstraints_def]; rcases i with m | (m | m) <;> simp only [distSq_apply] <;> fun_prop

/-- Closedness of the feasible set encoded by `locConstraints` in `ℝ × EuclideanSpace ℝ (Fin 2)`.
-/
theorem isClosed_ineqFeasibleSet_locConstraints {K : ℕ}
    (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ) (E P_tilde : Fin K → ℝ)
    (P_c r_star : ℝ) (π : Equiv.Perm (Fin K)) :
    IsClosed (TauCeti.ineqFeasibleSet Set.univ
      (locConstraints w H ρ₀ sigmaSq E P_tilde P_c r_star π)) := by
  rw [show TauCeti.ineqFeasibleSet Set.univ
      (locConstraints w H ρ₀ sigmaSq E P_tilde P_c r_star π) =
      ⋂ i : LocIdx K, {x | locConstraints w H ρ₀ sigmaSq E P_tilde P_c r_star π i x ≤ 0} from
      by ext x; simp [TauCeti.mem_ineqFeasibleSet_iff]]
  exact isClosed_iInter fun i ↦ isClosed_le
    (continuous_locConstraints w H ρ₀ sigmaSq E P_tilde P_c r_star π i) continuous_const

/-- Primal attainment for the reduced UAV-location problem: whenever `K > 0`, parameters are
positive, and the feasible set is nonempty, the epigraph objective `ζ` attains its global
minimum. -/
theorem exists_isMinOn_P2Loc_of_nonempty {K : ℕ} (hK : 0 < K)
    {w : Fin K → EuclideanSpace ℝ (Fin 2)} {H ρ₀ sigmaSq : ℝ} {E P_tilde : Fin K → ℝ}
    {P_c r_star : ℝ} (hρ : 0 < ρ₀) (hσ : 0 < sigmaSq) (hr : 0 < r_star)
    (hE : ∀ k, 0 < E k) (π : Equiv.Perm (Fin K))
    (hne : (TauCeti.ineqFeasibleSet Set.univ
      (locConstraints w H ρ₀ sigmaSq E P_tilde P_c r_star π)).Nonempty) :
    ∃ xStar ∈ TauCeti.ineqFeasibleSet Set.univ
        (locConstraints w H ρ₀ sigmaSq E P_tilde P_c r_star π),
      IsMinOn Prod.fst (TauCeti.ineqFeasibleSet Set.univ
        (locConstraints w H ρ₀ sigmaSq E P_tilde P_c r_star π)) xStar := by
  let S := TauCeti.ineqFeasibleSet Set.univ (locConstraints w H ρ₀ sigmaSq E P_tilde P_c r_star π)
  obtain ⟨x₀, hx₀⟩ := hne
  let Kset : Set (ℝ × EuclideanSpace ℝ (Fin 2)) := S ∩ {x | x.1 ≤ x₀.1}
  let m₀ : Fin K := ⟨0, hK⟩; let c₀ : ℝ := powerCoeff K r_star sigmaSq ρ₀ m₀
  have hc₀ : 0 < c₀ := powerCoeff_pos hr hσ hρ m₀; have hE₀ : 0 < E (π m₀) := hE (π m₀)
  let a : ℝ := (P_c + c₀ * H ^ 2) / E (π m₀)
  let R : ℝ := Real.sqrt (max 0 ((x₀.1 * E (π m₀) - P_c) / c₀ - H ^ 2))
  have hsub : Kset ⊆ Set.Icc a x₀.1 ×ˢ Metric.closedBall (w (π m₀)) R := by
    intro x ⟨hxS, (hxle : x.1 ≤ x₀.1)⟩
    have hm₀ : P_c + c₀ * (‖x.2 - w (π m₀)‖ ^ 2 + H ^ 2) - x.1 * E (π m₀) ≤ 0 := by
      simpa [locConstraints_inl, distSq_apply, c₀] using
        (TauCeti.mem_ineqFeasibleSet_iff.mp hxS).2 (Sum.inl m₀)
    have hsq_nn : 0 ≤ ‖x.2 - w (π m₀)‖ ^ 2 := sq_nonneg _
    exact ⟨⟨by rw [div_le_iff₀ hE₀]; nlinarith, hxle⟩, by
      simpa [Metric.mem_closedBall, dist_eq_norm] using Real.le_sqrt_of_sq_le <|
        le_max_of_le_right <| by rw [le_sub_iff_add_le, le_div_iff₀ hc₀]; nlinarith⟩
  have hKset_cpt : IsCompact Kset :=
    (isCompact_Icc.prod (isCompact_closedBall _ _)).of_isClosed_subset
      ((isClosed_ineqFeasibleSet_locConstraints w H ρ₀ sigmaSq E P_tilde P_c r_star π).inter
        (isClosed_le continuous_fst continuous_const)) hsub
  obtain ⟨xStar, hxStar_mem, hxStar_min⟩ :=
    hKset_cpt.exists_isMinOn ⟨x₀, hx₀, show x₀.1 ≤ x₀.1 from le_rfl⟩ continuous_fst.continuousOn
  refine ⟨xStar, hxStar_mem.1, fun x hxS ↦ ?_⟩; change xStar.1 ≤ x.1
  by_cases hle : x.1 ≤ x₀.1
  · exact hxStar_min ⟨hxS, hle⟩
  · exact hxStar_mem.2.trans (le_of_not_ge hle)

/-- `IsFeasibleP2Loc` version of primal attainment (`exists_isMinOn_P2Loc_of_nonempty`). -/
theorem exists_min_P2Loc_of_feasible {K : ℕ} (hK : 0 < K)
    {w : Fin K → EuclideanSpace ℝ (Fin 2)} {H ρ₀ sigmaSq : ℝ} {E P_tilde : Fin K → ℝ}
    {P_c r_star : ℝ} (hρ : 0 < ρ₀) (hσ : 0 < sigmaSq) (hr : 0 < r_star)
    (hE : ∀ k, 0 < E k) (π : Equiv.Perm (Fin K))
    (hfeas : ∃ ζ₀ q₀, IsFeasibleP2Loc w H ρ₀ sigmaSq E P_tilde P_c r_star ζ₀ q₀ π) :
    ∃ ζStar qStar,
      IsFeasibleP2Loc w H ρ₀ sigmaSq E P_tilde P_c r_star ζStar qStar π ∧
      ∀ ζ q, IsFeasibleP2Loc w H ρ₀ sigmaSq E P_tilde P_c r_star ζ q π → ζStar ≤ ζ := by
  obtain ⟨ζ₀, q₀, h₀⟩ := hfeas
  obtain ⟨xStar, hxStar, hmin⟩ := exists_isMinOn_P2Loc_of_nonempty hK hρ hσ hr hE π
    ⟨(ζ₀, q₀), (mem_ineqFeasibleSet_locConstraints_iff w H ρ₀ sigmaSq E P_tilde P_c r_star
      π (ζ₀, q₀)).mpr h₀⟩
  exact ⟨xStar.1, xStar.2, (mem_ineqFeasibleSet_locConstraints_iff w H ρ₀ sigmaSq E P_tilde P_c
    r_star π xStar).mp hxStar, fun ζ q hzq ↦ hmin ((mem_ineqFeasibleSet_locConstraints_iff w H ρ₀
      sigmaSq E P_tilde P_c r_star π (ζ, q)).mpr hzq)⟩

private lemma fin2_slater_instance :
    ∃ (w : Fin 2 → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ) (E P_tilde : Fin 2 → ℝ)
      (P_c r_star : ℝ) (π : Equiv.Perm (Fin 2)),
      w 0 ≠ w 1 ∧ 0 < H ∧ 0 < ρ₀ ∧ 0 < sigmaSq ∧ (∀ k, 0 < E k) ∧ (∀ k, 0 < P_tilde k) ∧
      0 < P_c ∧ 0 < r_star ∧
      TauCeti.HasSlaterCondition Set.univ
        (locConstraints w H ρ₀ sigmaSq E P_tilde P_c r_star π) := by
  let w0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let w1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let w : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![w0, w1]
  let E : Fin 2 → ℝ := ![10, 10]; let P_tilde : Fin 2 → ℝ := ![1, 1]
  let π : Equiv.Perm (Fin 2) := Equiv.refl (Fin 2)
  let qHat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, 0]
  refine ⟨w, 1, 10, 1, E, P_tilde, 1 / 2, 1, π,
    fun h ↦ by have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) h
               norm_num [w, w0, w1] at h0,
    by norm_num, by norm_num, by norm_num, fun k ↦ by fin_cases k <;> norm_num [E],
    fun k ↦ by fin_cases k <;> norm_num [P_tilde], by norm_num, by norm_num, ?_⟩
  rw [TauCeti.hasSlaterCondition_iff]; refine ⟨(2, qHat), Set.mem_univ _, fun i ↦ ?_⟩
  have hsq0 : ‖qHat - w0‖ ^ 2 = (1 / 16 : ℝ) := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [qHat, w0, Fin.sum_univ_two]; norm_num
  have hsq1 : ‖qHat - w1‖ ^ 2 = (9 / 16 : ℝ) := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [qHat, w1, Fin.sum_univ_two]; norm_num
  rcases i with m | (m | m)
  · fin_cases m <;>
      (rw [locConstraints_inl, distSq_apply]; dsimp [π, w, E]
       (first | rw [hsq0] | rw [hsq1]); norm_num [powerCoeff_apply])
  · fin_cases m <;>
      (rw [locConstraints_inr_inl, distSq_apply, barPower_apply]; dsimp [π, w, P_tilde]
       (first | rw [hsq0] | rw [hsq1]); norm_num [powerCoeff_apply])
  · have hm0 : m = 0 := by omega
    subst hm0
    have hw0 : w0 = 0 := by ext j; fin_cases j <;> rfl
    have hnorm0 : ‖w0‖ ^ 2 = 0 := by rw [hw0, norm_zero]; norm_num
    have hnorm1 : ‖w1‖ ^ 2 = 1 := by rw [PiLp.norm_sq_eq_of_L2]; simp [w1, Fin.sum_univ_two]
    have hinner : ⟪w1 - w0, qHat⟫_ℝ = (1 / 4 : ℝ) := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [w0, w1, qHat]
    simp only [locConstraints_inr_inr, π, Equiv.refl_apply]
    change 2 * ⟪w1 - w0, qHat⟫_ℝ - (‖w1‖ ^ 2 - ‖w0‖ ^ 2) < 0
    rw [hinner, hnorm0, hnorm1]; norm_num

end ConvexityAndAttainment

/-! ### 3. Lagrangian (Eq. (23)) and Lemma 2 Counterexample -/

section LagrangianAndCounterexample

/-- Lagrange function `L(ζ, q, λ, μ, v)` of the reduced convex UAV-location problem. -/
def dualLagrangian {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ)
    (E P_tilde : Fin K → ℝ) (P_c r_star : ℝ) (π : Equiv.Perm (Fin K)) (ζ : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) (lam mu : Fin K → ℝ) (v : Fin (K - 1) → ℝ) : ℝ :=
  (1 - ∑ m : Fin K, lam m * E (π m)) * ζ +
    ∑ m : Fin K, (powerCoeff K r_star sigmaSq ρ₀ m * lam m + mu m) * ‖q - w (π m)‖ ^ 2 +
    ∑ m : Fin K, (lam m * (powerCoeff K r_star sigmaSq ρ₀ m * H ^ 2 + P_c) +
      mu m * (H ^ 2 - barPower K r_star sigmaSq ρ₀ P_tilde π m)) +
    2 * ∑ m : Fin (K - 1), v m *
      ⟪w (π ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩) -
        w (π ⟨m.val, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub m.isLt)⟩), q⟫_ℝ +
    ∑ m : Fin (K - 1), v m *
      (‖w (π ⟨m.val, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub m.isLt)⟩)‖ ^ 2 -
        ‖w (π ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩)‖ ^ 2)

/-- Defining formula for `dualLagrangian`. -/
theorem dualLagrangian_def {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ)
    (E P_tilde : Fin K → ℝ) (P_c r_star : ℝ) (π : Equiv.Perm (Fin K)) (ζ : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) (lam mu : Fin K → ℝ) (v : Fin (K - 1) → ℝ) :
    dualLagrangian w H ρ₀ sigmaSq E P_tilde P_c r_star π ζ q lam mu v =
      (1 - ∑ m : Fin K, lam m * E (π m)) * ζ +
        ∑ m : Fin K, (powerCoeff K r_star sigmaSq ρ₀ m * lam m + mu m) * ‖q - w (π m)‖ ^ 2 +
        ∑ m : Fin K, (lam m * (powerCoeff K r_star sigmaSq ρ₀ m * H ^ 2 + P_c) +
          mu m * (H ^ 2 - barPower K r_star sigmaSq ρ₀ P_tilde π m)) +
        2 * ∑ m : Fin (K - 1), v m *
          ⟪w (π ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩) -
            w (π ⟨m.val, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub m.isLt)⟩), q⟫_ℝ +
        ∑ m : Fin (K - 1), v m *
          (‖w (π ⟨m.val, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub m.isLt)⟩)‖ ^ 2 -
            ‖w (π ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩)‖ ^ 2) := by rfl

/-- Evaluation lemma for `dualLagrangian`. -/
@[simp, grind =]
theorem dualLagrangian_apply {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ)
    (E P_tilde : Fin K → ℝ) (P_c r_star : ℝ) (π : Equiv.Perm (Fin K)) (ζ : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) (lam mu : Fin K → ℝ) (v : Fin (K - 1) → ℝ) :
    dualLagrangian w H ρ₀ sigmaSq E P_tilde P_c r_star π ζ q lam mu v =
      (1 - ∑ m : Fin K, lam m * E (π m)) * ζ +
        ∑ m : Fin K, (powerCoeff K r_star sigmaSq ρ₀ m * lam m + mu m) * ‖q - w (π m)‖ ^ 2 +
        ∑ m : Fin K, (lam m * (powerCoeff K r_star sigmaSq ρ₀ m * H ^ 2 + P_c) +
          mu m * (H ^ 2 - barPower K r_star sigmaSq ρ₀ P_tilde π m)) +
        2 * ∑ m : Fin (K - 1), v m *
          ⟪w (π ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩) -
            w (π ⟨m.val, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub m.isLt)⟩), q⟫_ℝ +
        ∑ m : Fin (K - 1), v m *
          (‖w (π ⟨m.val, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub m.isLt)⟩)‖ ^ 2 -
            ‖w (π ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩)‖ ^ 2) := by rfl

/-- Exact identification of `dualLagrangian` with `TauCeti.ineqLagrangian` on `locConstraints`. -/
theorem dualLagrangian_eq_ineqLagrangian {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2))
    (H ρ₀ sigmaSq : ℝ) (E P_tilde : Fin K → ℝ) (P_c r_star : ℝ) (π : Equiv.Perm (Fin K))
    (ζ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) (lam mu : Fin K → ℝ) (v : Fin (K - 1) → ℝ) :
    dualLagrangian w H ρ₀ sigmaSq E P_tilde P_c r_star π ζ q lam mu v =
      TauCeti.ineqLagrangian Prod.fst
        (locConstraints w H ρ₀ sigmaSq E P_tilde P_c r_star π) (ζ, q)
        (Sum.elim lam (Sum.elim mu v)) := by
  rw [TauCeti.ineqLagrangian_def, Fintype.sum_sum_type, Fintype.sum_sum_type,
    dualLagrangian_apply]
  simp only [Sum.elim_inl, Sum.elim_inr, locConstraints_inl, locConstraints_inr_inl,
    locConstraints_inr_inr, distSq_apply]
  rw [show ∀ a b c d e : ℝ, a + b + c + d + e = (a + b + c) + (d + e) by intros; ring,
    show ∀ a b c d : ℝ, a + (b + (c + d)) = (a + b + c) + d by intros; ring]
  congr 1
  · rw [sub_mul, one_mul, Finset.sum_mul, sub_eq_add_neg]; simp only [add_assoc]; congr 1
    simp only [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  · rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun m _ ↦ by ring

/-- Extended-real dual function `⨅ (ζ, q), L(ζ, q, λ, μ, v)` of the reduced location problem. -/
def dualValEReal {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ)
    (E P_tilde : Fin K → ℝ) (P_c r_star : ℝ) (π : Equiv.Perm (Fin K))
    (lam mu : Fin K → ℝ) (v : Fin (K - 1) → ℝ) : EReal :=
  ⨅ x : ℝ × EuclideanSpace ℝ (Fin 2),
    (dualLagrangian w H ρ₀ sigmaSq E P_tilde P_c r_star π x.1 x.2 lam mu v : EReal)

/-- Defining formula for `dualValEReal`. -/
theorem dualVal_ereal_def {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ)
    (E P_tilde : Fin K → ℝ) (P_c r_star : ℝ) (π : Equiv.Perm (Fin K))
    (lam mu : Fin K → ℝ) (v : Fin (K - 1) → ℝ) :
    dualValEReal w H ρ₀ sigmaSq E P_tilde P_c r_star π lam mu v =
      ⨅ x : ℝ × EuclideanSpace ℝ (Fin 2), (dualLagrangian w H ρ₀ sigmaSq E P_tilde P_c r_star π
        x.1 x.2 lam mu v : EReal) := by rfl

/-- Evaluation lemma for `dualValEReal`. -/
@[simp, grind =]
theorem dualVal_ereal_apply {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ)
    (E P_tilde : Fin K → ℝ) (P_c r_star : ℝ) (π : Equiv.Perm (Fin K))
    (lam mu : Fin K → ℝ) (v : Fin (K - 1) → ℝ) :
    dualValEReal w H ρ₀ sigmaSq E P_tilde P_c r_star π lam mu v =
      ⨅ x : ℝ × EuclideanSpace ℝ (Fin 2), (dualLagrangian w H ρ₀ sigmaSq E P_tilde P_c r_star π
        x.1 x.2 lam mu v : EReal) := by rfl

/-- `dualValEReal` is unconditionally strictly below `⊤` for every choice of parameters and
multipliers. -/
theorem dualVal_ereal_lt_top {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ)
    (E P_tilde : Fin K → ℝ) (P_c r_star : ℝ) (π : Equiv.Perm (Fin K))
    (lam mu : Fin K → ℝ) (v : Fin (K - 1) → ℝ) :
    dualValEReal w H ρ₀ sigmaSq E P_tilde P_c r_star π lam mu v < ⊤ := by
  rw [dualVal_ereal_apply]
  exact lt_of_le_of_lt (iInf_le (fun x : ℝ × EuclideanSpace ℝ (Fin 2) ↦
    (dualLagrangian w H ρ₀ sigmaSq E P_tilde P_c r_star π x.1 x.2 lam mu v : EReal)) (0, 0))
    (EReal.coe_lt_top _)

/-- When `∑ m, lam m * E (π m) ≠ 1`, `dualLagrangian` is not bounded below on
`ℝ × EuclideanSpace ℝ (Fin 2)`. -/
theorem not_bddBelow_dualLagrangian_of_sum_ne_one {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2))
    (H ρ₀ sigmaSq : ℝ) (E P_tilde : Fin K → ℝ) (P_c r_star : ℝ) (π : Equiv.Perm (Fin K))
    (lam mu : Fin K → ℝ) (v : Fin (K - 1) → ℝ) (hsum : ∑ m : Fin K, lam m * E (π m) ≠ 1) :
    ¬ BddBelow (Set.range fun x : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      dualLagrangian w H ρ₀ sigmaSq E P_tilde P_c r_star π x.1 x.2 lam mu v) := by
  rintro ⟨lb, hlb⟩
  set a : ℝ := 1 - ∑ m : Fin K, lam m * E (π m)
  set c₀ : ℝ := dualLagrangian w H ρ₀ sigmaSq E P_tilde P_c r_star π 0 0 lam mu v
  have ha : a ≠ 0 := sub_ne_zero.mpr (Ne.symm hsum)
  let ζ : ℝ := (lb - c₀ - 1) / a
  have hle := hlb ⟨(ζ, 0), rfl⟩
  have heq : dualLagrangian w H ρ₀ sigmaSq E P_tilde P_c r_star π ζ 0 lam mu v = a * ζ + c₀ := by
    simp only [dualLagrangian_apply, a, c₀, mul_zero]; ring
  have hmul : a * ζ = lb - c₀ - 1 := mul_div_cancel₀ _ ha; linarith

/-- When `∑ m, lam m * E (π m) ≠ 1`, `dualValEReal` collapses to `⊥` (`-∞`). -/
theorem dualVal_ereal_eq_bot_of_sum_ne_one {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2))
    (H ρ₀ sigmaSq : ℝ) (E P_tilde : Fin K → ℝ) (P_c r_star : ℝ) (π : Equiv.Perm (Fin K))
    (lam mu : Fin K → ℝ) (v : Fin (K - 1) → ℝ) (hsum : ∑ m : Fin K, lam m * E (π m) ≠ 1) :
    dualValEReal w H ρ₀ sigmaSq E P_tilde P_c r_star π lam mu v = ⊥ := by
  rw [dualVal_ereal_apply, iInf_eq_bot]; intro b hb
  rcases eq_or_ne b ⊥ with rfl | hb_bot; · exact absurd hb (lt_irrefl ⊥)
  rcases eq_or_ne b ⊤ with rfl | hb_top; · exact ⟨(0, 0), EReal.coe_lt_top _⟩
  lift b to ℝ using ⟨hb_top, hb_bot⟩; by_contra! hall
  exact not_bddBelow_dualLagrangian_of_sum_ne_one w H ρ₀ sigmaSq E P_tilde P_c r_star π lam mu v
    hsum ⟨b, fun y ⟨x, hx⟩ ↦ hx ▸ EReal.coe_le_coe_iff.mp (hall x)⟩

/-- Strictly positive two-device counterexample with `w 0 ≠ w 1` and multipliers `λ = μ = v = 0`
satisfying `∑ m, λ m * E (π m) ≠ 1` for which `dualValEReal < ⊤` and `dualValEReal = ⊥`. -/
theorem lemma2_literal_bddAbove_counterexample :
    ∃ (w : Fin 2 → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ) (E P_tilde : Fin 2 → ℝ)
      (P_c r_star : ℝ) (π : Equiv.Perm (Fin 2)) (lam mu : Fin 2 → ℝ) (v : Fin 1 → ℝ),
      w 0 ≠ w 1 ∧ 0 < H ∧ 0 < ρ₀ ∧ 0 < sigmaSq ∧ (∀ k, 0 < E k) ∧ (∀ k, 0 < P_tilde k) ∧
      0 < P_c ∧ 0 < r_star ∧
      (∃ ζ₀ q₀, IsFeasibleP2Loc w H ρ₀ sigmaSq E P_tilde P_c r_star ζ₀ q₀ π) ∧
      (∀ m, 0 ≤ lam m) ∧ (∀ m, 0 ≤ mu m) ∧ (∀ m, 0 ≤ v m) ∧
      ∑ m : Fin 2, lam m * E (π m) ≠ 1 ∧
      dualValEReal w H ρ₀ sigmaSq E P_tilde P_c r_star π lam mu v < ⊤ ∧
      dualValEReal w H ρ₀ sigmaSq E P_tilde P_c r_star π lam mu v = ⊥ := by
  obtain ⟨w, H, ρ₀, sigmaSq, E, P_tilde, P_c, r_star, π,
      hw, hH, hρ, hσ, hE, hP, hPc, hr, hsl⟩ := fin2_slater_instance
  obtain ⟨x₀, hx₀⟩ := hsl.nonempty_ineqFeasibleSet
  exact ⟨w, H, ρ₀, sigmaSq, E, P_tilde, P_c, r_star, π, 0, 0, 0, hw, hH, hρ, hσ, hE, hP, hPc, hr,
    ⟨x₀.1, x₀.2, (mem_ineqFeasibleSet_locConstraints_iff w H ρ₀ sigmaSq E P_tilde P_c r_star
      π x₀).mp hx₀⟩,
    fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl, by simp,
    dualVal_ereal_lt_top _ _ _ _ _ _ _ _ _ _ _ _,
    dualVal_ereal_eq_bot_of_sum_ne_one _ _ _ _ _ _ _ _ _ _ _ _ (by simp)⟩

end LagrangianAndCounterexample

/-! ### 4. KKT Closed-Form `qStar`, Sharp Lemma 2, Slater Strong Duality, and Subgradients -/

section DualityAndKKT

/-- Closed-form stationary UAV location `q*` for fixed dual multipliers `(λ, μ, v)`. -/
def qStar {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (ρ₀ sigmaSq r_star : ℝ)
    (π : Equiv.Perm (Fin K)) (lam mu : Fin K → ℝ) (v : Fin (K - 1) → ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  (∑ m : Fin K, (powerCoeff K r_star sigmaSq ρ₀ m * lam m + mu m))⁻¹ •
    ((∑ m : Fin K, (powerCoeff K r_star sigmaSq ρ₀ m * lam m + mu m) • w (π m)) +
      ∑ m : Fin (K - 1), v m •
        (w (π ⟨m.val, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub m.isLt)⟩) -
          w (π ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩)))

/-- Defining formula for `qStar`. -/
theorem qStar_def {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (ρ₀ sigmaSq r_star : ℝ)
    (π : Equiv.Perm (Fin K)) (lam mu : Fin K → ℝ) (v : Fin (K - 1) → ℝ) :
    qStar w ρ₀ sigmaSq r_star π lam mu v =
      (∑ m : Fin K, (powerCoeff K r_star sigmaSq ρ₀ m * lam m + mu m))⁻¹ •
        ((∑ m : Fin K, (powerCoeff K r_star sigmaSq ρ₀ m * lam m + mu m) • w (π m)) +
          ∑ m : Fin (K - 1), v m •
            (w (π ⟨m.val, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub m.isLt)⟩) -
              w (π ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩))) := by rfl

/-- Evaluation lemma for `qStar`. -/
@[simp, grind =]
theorem qStar_apply {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (ρ₀ sigmaSq r_star : ℝ)
    (π : Equiv.Perm (Fin K)) (lam mu : Fin K → ℝ) (v : Fin (K - 1) → ℝ) :
    qStar w ρ₀ sigmaSq r_star π lam mu v =
      (∑ m : Fin K, (powerCoeff K r_star sigmaSq ρ₀ m * lam m + mu m))⁻¹ •
        ((∑ m : Fin K, (powerCoeff K r_star sigmaSq ρ₀ m * lam m + mu m) • w (π m)) +
          ∑ m : Fin (K - 1), v m •
            (w (π ⟨m.val, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub m.isLt)⟩) -
              w (π ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩))) := by rfl

/-- Lagrange dual function `f(λ, μ, v) = L(0, q*(λ, μ, v), λ, μ, v)` on the dual hyperplane
`∑ m, λ_m E_{π(m)} = 1`. -/
def dualFn {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ)
    (E P_tilde : Fin K → ℝ) (P_c r_star : ℝ) (π : Equiv.Perm (Fin K))
    (lam mu : Fin K → ℝ) (v : Fin (K - 1) → ℝ) : ℝ :=
  dualLagrangian w H ρ₀ sigmaSq E P_tilde P_c r_star π 0
    (qStar w ρ₀ sigmaSq r_star π lam mu v) lam mu v

/-- Defining formula for `dualFn`. -/
theorem dualFn_def {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ)
    (E P_tilde : Fin K → ℝ) (P_c r_star : ℝ) (π : Equiv.Perm (Fin K))
    (lam mu : Fin K → ℝ) (v : Fin (K - 1) → ℝ) :
    dualFn w H ρ₀ sigmaSq E P_tilde P_c r_star π lam mu v = dualLagrangian w H ρ₀ sigmaSq E
      P_tilde P_c r_star π 0 (qStar w ρ₀ sigmaSq r_star π lam mu v) lam mu v := by rfl

/-- Evaluation lemma for `dualFn`. -/
@[simp, grind =]
theorem dualFn_apply {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ)
    (E P_tilde : Fin K → ℝ) (P_c r_star : ℝ) (π : Equiv.Perm (Fin K))
    (lam mu : Fin K → ℝ) (v : Fin (K - 1) → ℝ) :
    dualFn w H ρ₀ sigmaSq E P_tilde P_c r_star π lam mu v = dualLagrangian w H ρ₀ sigmaSq E
      P_tilde P_c r_star π 0 (qStar w ρ₀ sigmaSq r_star π lam mu v) lam mu v := by rfl

/-- Completing-the-square identity for `dualLagrangian` around `qStar`. -/
theorem dualLagrangian_eq_dualFn_add_sq {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2))
    (H ρ₀ sigmaSq : ℝ) (E P_tilde : Fin K → ℝ) (P_c r_star : ℝ) (π : Equiv.Perm (Fin K))
    (ζ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) (lam mu : Fin K → ℝ) (v : Fin (K - 1) → ℝ)
    (hsum : ∑ m : Fin K, lam m * E (π m) = 1)
    (hden : ∑ m : Fin K, (powerCoeff K r_star sigmaSq ρ₀ m * lam m + mu m) ≠ 0) :
    dualLagrangian w H ρ₀ sigmaSq E P_tilde P_c r_star π ζ q lam mu v =
      dualFn w H ρ₀ sigmaSq E P_tilde P_c r_star π lam mu v +
        (∑ m : Fin K, (powerCoeff K r_star sigmaSq ρ₀ m * lam m + mu m)) *
          ‖q - qStar w ρ₀ sigmaSq r_star π lam mu v‖ ^ 2 := by
  set qS := qStar w ρ₀ sigmaSq r_star π lam mu v
  set a : Fin K → ℝ := fun m ↦ powerCoeff K r_star sigmaSq ρ₀ m * lam m + mu m
  set A : ℝ := ∑ m : Fin K, a m
  set d : Fin (K - 1) → EuclideanSpace ℝ (Fin 2) := fun m ↦
    w (π ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩) -
      w (π ⟨m.val, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub m.isLt)⟩)
  have hAq : A • qS = (∑ m : Fin K, a m • w (π m)) + ∑ m : Fin (K - 1), v m • (-d m) := by
    dsimp [qS, A, a, d]; rw [qStar_apply, smul_smul, mul_inv_cancel₀ hden, one_smul]
    congr 2; ext m; simp [neg_sub]
  have hdiff_norm :
      ∑ m : Fin K, a m * ‖q - w (π m)‖ ^ 2 - ∑ m : Fin K, a m * ‖qS - w (π m)‖ ^ 2 =
        A * ‖q - qS‖ ^ 2 + 2 * ⟪A • qS - ∑ m : Fin K, a m • w (π m), q - qS⟫_ℝ := by
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ m : Fin K, a m * ‖q - w (π m)‖ ^ 2 - a m * ‖qS - w (π m)‖ ^ 2 =
        a m * ‖q - qS‖ ^ 2 + 2 * ⟪a m • (qS - w (π m)), q - qS⟫_ℝ := fun m ↦ by
      rw [show q - w (π m) = (q - qS) + (qS - w (π m)) by abel, norm_add_sq_real,
        real_inner_smul_left, real_inner_comm (q - qS) (qS - w (π m))]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← sum_inner]
    congr 3; simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, A]
  have hdiff_lin :
      2 * ∑ m : Fin (K - 1), v m * ⟪d m, q⟫_ℝ - 2 * ∑ m : Fin (K - 1), v m * ⟪d m, qS⟫_ℝ =
        2 * ⟪-(∑ m : Fin (K - 1), v m • (-d m)), q - qS⟫_ℝ := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, inner_neg_left, sum_inner, ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← mul_sub, ← inner_sub_right, real_inner_smul_left, inner_neg_left]; ring
  have hcancel : 2 * ⟪A • qS - ∑ m : Fin K, a m • w (π m), q - qS⟫_ℝ +
      2 * ⟪-(∑ m : Fin (K - 1), v m • (-d m)), q - qS⟫_ℝ = 0 := by
    rw [← mul_add, ← inner_add_left, hAq, show ∀ x y : EuclideanSpace ℝ (Fin 2),
      (x + y) - x + -y = 0 by intros; abel, inner_zero_left, mul_zero]
  rw [dualFn_apply, dualLagrangian_apply, dualLagrangian_apply, hsum, sub_self, zero_mul,
    zero_mul, zero_add, zero_add]
  dsimp only [a, A, d] at hdiff_norm hdiff_lin hcancel; linarith

/-- Under `∑ m, lam m * E (π m) = 1`, non-negative multipliers, and positive parameters, the
quadratic coefficient `∑ m, (c_m * lam m + mu m)` is strictly positive. -/
theorem sum_powerCoeff_mul_add_pos {K : ℕ} {r_star sigmaSq ρ₀ : ℝ} {E : Fin K → ℝ}
    {π : Equiv.Perm (Fin K)} {lam mu : Fin K → ℝ}
    (hr : 0 < r_star) (hσ : 0 < sigmaSq) (hρ : 0 < ρ₀)
    (hlam : ∀ m, 0 ≤ lam m) (hmu : ∀ m, 0 ≤ mu m)
    (hsum : ∑ m : Fin K, lam m * E (π m) = 1) :
    0 < ∑ m : Fin K, (powerCoeff K r_star sigmaSq ρ₀ m * lam m + mu m) := by
  have hex : ∃ m₀ : Fin K, lam m₀ * E (π m₀) ≠ 0 := by
    by_contra! hall
    have h0 : ∑ m : Fin K, lam m * E (π m) = 0 := Finset.sum_eq_zero fun m _ ↦ hall m; linarith
  obtain ⟨m₀, hm₀⟩ := hex
  have hlam₀ : 0 < lam m₀ := lt_of_le_of_ne (hlam m₀) fun h0 ↦ hm₀ (by simp [← h0])
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m₀)]
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (mul_pos (powerCoeff_pos hr hσ hρ m₀) hlam₀) (hmu m₀))
    (Finset.sum_nonneg fun m _ ↦
      add_nonneg (mul_nonneg (powerCoeff_pos hr hσ hρ m).le (hlam m)) (hmu m))

/-- `dualValEReal` equals `(dualFn ... : EReal)` whenever `∑ m, λ_m E_{π(m)} = 1` and
`0 < ∑ m, (c_m λ_m + μ_m)`. -/
theorem dualVal_ereal_eq_dualFn {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2))
    (H ρ₀ sigmaSq : ℝ) (E P_tilde : Fin K → ℝ) (P_c r_star : ℝ) (π : Equiv.Perm (Fin K))
    (lam mu : Fin K → ℝ) (v : Fin (K - 1) → ℝ)
    (hsum : ∑ m : Fin K, lam m * E (π m) = 1)
    (hpos : 0 < ∑ m : Fin K, (powerCoeff K r_star sigmaSq ρ₀ m * lam m + mu m)) :
    dualValEReal w H ρ₀ sigmaSq E P_tilde P_c r_star π lam mu v =
      (dualFn w H ρ₀ sigmaSq E P_tilde P_c r_star π lam mu v : EReal) := by
  rw [dualVal_ereal_apply]
  refine le_antisymm ?_ (le_iInf fun ⟨ζ, q⟩ ↦ ?_)
  · simpa [dualFn_apply] using iInf_le (fun x : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      (dualLagrangian w H ρ₀ sigmaSq E P_tilde P_c r_star π x.1 x.2 lam mu v : EReal))
      (0, qStar w ρ₀ sigmaSq r_star π lam mu v)
  · rw [EReal.coe_le_coe_iff,
      dualLagrangian_eq_dualFn_add_sq w H ρ₀ sigmaSq E P_tilde P_c r_star π ζ q lam mu v
        hsum hpos.ne']
    linarith [mul_nonneg hpos.le (sq_nonneg ‖q - qStar w ρ₀ sigmaSq r_star π lam mu v‖)]

/-- Dual boundedness characterization: for `λ ≥ 0`, `μ ≥ 0`, and positive parameters, the
Lagrangian `L(ζ, q, λ, μ, v)` is bounded below if and only if `∑ m, λ_m E_{π(m)} = 1`. -/
theorem lemma2_bddBelow_iff_sum_eq_one {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2))
    (H ρ₀ sigmaSq : ℝ) (E P_tilde : Fin K → ℝ) (P_c r_star : ℝ) (π : Equiv.Perm (Fin K))
    (lam mu : Fin K → ℝ) (v : Fin (K - 1) → ℝ)
    (hρ : 0 < ρ₀) (hσ : 0 < sigmaSq) (hr : 0 < r_star)
    (hlam : ∀ m, 0 ≤ lam m) (hmu : ∀ m, 0 ≤ mu m) :
    BddBelow (Set.range fun x : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        dualLagrangian w H ρ₀ sigmaSq E P_tilde P_c r_star π x.1 x.2 lam mu v) ↔
      ∑ m : Fin K, lam m * E (π m) = 1 := by
  refine ⟨fun hbdd ↦ by_contra fun hne ↦ not_bddBelow_dualLagrangian_of_sum_ne_one w H ρ₀ sigmaSq
    E P_tilde P_c r_star π lam mu v hne hbdd, fun hsum ↦ ?_⟩
  have hpos := sum_powerCoeff_mul_add_pos hr hσ hρ hlam hmu hsum
  refine ⟨dualFn w H ρ₀ sigmaSq E P_tilde P_c r_star π lam mu v, ?_⟩
  rintro _ ⟨⟨ζ, q⟩, rfl⟩; dsimp only
  rw [dualLagrangian_eq_dualFn_add_sq w H ρ₀ sigmaSq E P_tilde P_c r_star π ζ q lam mu v
    hsum hpos.ne']
  linarith [mul_nonneg hpos.le (sq_nonneg ‖q - qStar w ρ₀ sigmaSq r_star π lam mu v‖)]

/-- Extended-real dual finiteness characterization: `dualValEReal ≠ ⊥` iff
`∑ m, λ_m E_{π(m)} = 1` for non-negative multipliers and positive parameters. -/
theorem dualVal_ereal_ne_bot_iff_sum_eq_one {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2))
    (H ρ₀ sigmaSq : ℝ) (E P_tilde : Fin K → ℝ) (P_c r_star : ℝ) (π : Equiv.Perm (Fin K))
    (lam mu : Fin K → ℝ) (v : Fin (K - 1) → ℝ)
    (hρ : 0 < ρ₀) (hσ : 0 < sigmaSq) (hr : 0 < r_star)
    (hlam : ∀ m, 0 ≤ lam m) (hmu : ∀ m, 0 ≤ mu m) :
    dualValEReal w H ρ₀ sigmaSq E P_tilde P_c r_star π lam mu v ≠ ⊥ ↔
      ∑ m : Fin K, lam m * E (π m) = 1 := by
  refine ⟨fun hne ↦ by_contra fun hne' ↦
    hne (dualVal_ereal_eq_bot_of_sum_ne_one w H ρ₀ sigmaSq E P_tilde P_c r_star π lam mu v hne'),
    fun hsum ↦ ?_⟩
  rw [dualVal_ereal_eq_dualFn w H ρ₀ sigmaSq E P_tilde P_c r_star π lam mu v hsum
    (sum_powerCoeff_mul_add_pos hr hσ hρ hlam hmu hsum)]
  exact EReal.coe_ne_bot _

/-- **Global minimization and uniqueness of `qStar`** for `dualLagrangian` on `Set.univ`. -/
theorem isMin_dualLagrangian_qStar {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2))
    (H ρ₀ sigmaSq : ℝ) (E P_tilde : Fin K → ℝ) (P_c r_star : ℝ) (π : Equiv.Perm (Fin K))
    (ζ : ℝ) (lam mu : Fin K → ℝ) (v : Fin (K - 1) → ℝ)
    (hsum : ∑ m : Fin K, lam m * E (π m) = 1)
    (hpos : 0 < ∑ m : Fin K, (powerCoeff K r_star sigmaSq ρ₀ m * lam m + mu m)) :
    IsMinOn (fun x : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        dualLagrangian w H ρ₀ sigmaSq E P_tilde P_c r_star π x.1 x.2 lam mu v)
      Set.univ (ζ, qStar w ρ₀ sigmaSq r_star π lam mu v) ∧
    ∀ x' : ℝ × EuclideanSpace ℝ (Fin 2),
      IsMinOn (fun x : ℝ × EuclideanSpace ℝ (Fin 2) ↦
          dualLagrangian w H ρ₀ sigmaSq E P_tilde P_c r_star π x.1 x.2 lam mu v)
        Set.univ x' → x'.2 = qStar w ρ₀ sigmaSq r_star π lam mu v := by
  set qS := qStar w ρ₀ sigmaSq r_star π lam mu v
  have hval : dualFn w H ρ₀ sigmaSq E P_tilde P_c r_star π lam mu v =
      dualLagrangian w H ρ₀ sigmaSq E P_tilde P_c r_star π ζ qS lam mu v := by
    rw [dualLagrangian_eq_dualFn_add_sq w H ρ₀ sigmaSq E P_tilde P_c r_star π ζ qS lam mu v
      hsum hpos.ne', sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero]
  refine ⟨fun ⟨ζ', q'⟩ _ ↦ ?_, fun ⟨ζ', q'⟩ hmin' ↦ ?_⟩
  · change dualLagrangian w H ρ₀ sigmaSq E P_tilde P_c r_star π ζ qS lam mu v ≤
      dualLagrangian w H ρ₀ sigmaSq E P_tilde P_c r_star π ζ' q' lam mu v
    rw [← hval, dualLagrangian_eq_dualFn_add_sq w H ρ₀ sigmaSq E P_tilde P_c r_star π ζ' q'
      lam mu v hsum hpos.ne']
    linarith [mul_nonneg hpos.le (sq_nonneg ‖q' - qS‖)]
  · have hle : dualLagrangian w H ρ₀ sigmaSq E P_tilde P_c r_star π ζ' q' lam mu v ≤
        dualLagrangian w H ρ₀ sigmaSq E P_tilde P_c r_star π ζ qS lam mu v :=
      hmin' (Set.mem_univ (ζ, qS))
    rw [← hval, dualLagrangian_eq_dualFn_add_sq w H ρ₀ sigmaSq E P_tilde P_c r_star π ζ' q'
      lam mu v hsum hpos.ne'] at hle
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by
      nlinarith [sq_nonneg ‖q' - qS‖])))

/-- Exact gradient of `q ↦ L(ζ, q, λ, μ, v)` at any `q : EuclideanSpace ℝ (Fin 2)`. -/
theorem hasGradientAt_dualLagrangian {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2))
    (H ρ₀ sigmaSq : ℝ) (E P_tilde : Fin K → ℝ) (P_c r_star : ℝ) (π : Equiv.Perm (Fin K))
    (ζ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) (lam mu : Fin K → ℝ) (v : Fin (K - 1) → ℝ) :
    HasGradientAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        dualLagrangian w H ρ₀ sigmaSq E P_tilde P_c r_star π ζ y lam mu v)
      ((2 : ℝ) • ((∑ m : Fin K, (powerCoeff K r_star sigmaSq ρ₀ m * lam m + mu m)) • q -
        (∑ m : Fin K, (powerCoeff K r_star sigmaSq ρ₀ m * lam m + mu m) • w (π m)) +
        ∑ m : Fin (K - 1), v m •
          (w (π ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩) -
            w (π ⟨m.val, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub m.isLt)⟩)))) q := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hq1 : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        ∑ m : Fin K, (powerCoeff K r_star sigmaSq ρ₀ m * lam m + mu m) * ‖y - w (π m)‖ ^ 2)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (∑ m : Fin K,
        (2 * (powerCoeff K r_star sigmaSq ρ₀ m * lam m + mu m)) • (q - w (π m)))) q := by
    rw [map_sum]; refine HasFDerivAt.fun_sum fun m _ ↦ ?_
    have hm := ((TauCeti.hasGradientAt_norm_sq_sub (w (π m)) q).hasFDerivAt).const_mul
      (powerCoeff K r_star sigmaSq ρ₀ m * lam m + mu m)
    rwa [← map_smul, smul_smul, mul_comm _ (2 : ℝ)] at hm
  have hl1 : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ 2 * ∑ m : Fin (K - 1), v m *
          ⟪w (π ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩) -
            w (π ⟨m.val, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub m.isLt)⟩), y⟫_ℝ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
        ((2 : ℝ) • ∑ m : Fin (K - 1), v m •
          (w (π ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩) -
            w (π ⟨m.val, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub m.isLt)⟩)))) q := by
    rw [map_smul, map_sum]
    refine HasFDerivAt.const_mul (HasFDerivAt.fun_sum fun m _ ↦ ?_) (2 : ℝ)
    rw [map_smul]
    exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) _).hasFDerivAt).const_mul (v m)
  set C : ℝ := (1 - ∑ m : Fin K, lam m * E (π m)) * ζ +
    ∑ m : Fin K, (lam m * (powerCoeff K r_star sigmaSq ρ₀ m * H ^ 2 + P_c) +
      mu m * (H ^ 2 - barPower K r_star sigmaSq ρ₀ P_tilde π m)) +
    ∑ m : Fin (K - 1), v m *
      (‖w (π ⟨m.val, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub m.isLt)⟩)‖ ^ 2 -
        ‖w (π ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩)‖ ^ 2)
  have hf_eq : (fun y : EuclideanSpace ℝ (Fin 2) ↦
      dualLagrangian w H ρ₀ sigmaSq E P_tilde P_c r_star π ζ y lam mu v) =
    fun y ↦ C + ∑ m : Fin K, (powerCoeff K r_star sigmaSq ρ₀ m * lam m + mu m) * ‖y - w (π m)‖ ^ 2
      + 2 * ∑ m : Fin (K - 1), v m * ⟪w (π ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩) -
          w (π ⟨m.val, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub m.isLt)⟩), y⟫_ℝ := by
    funext y; rw [dualLagrangian_apply]; dsimp [C]; ring
  have h1 :
      (∑ m : Fin K, (2 * (powerCoeff K r_star sigmaSq ρ₀ m * lam m + mu m)) • (q - w (π m))) =
      (2 : ℝ) • ((∑ m : Fin K, (powerCoeff K r_star sigmaSq ρ₀ m * lam m + mu m)) • q -
        ∑ m : Fin K, (powerCoeff K r_star sigmaSq ρ₀ m * lam m + mu m) • w (π m)) := by
    simp_rw [← smul_smul, smul_sub, Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.sum_smul]
  rw [hf_eq, smul_add, ← h1]
  convert ((hasFDerivAt_const C q).fun_add hq1).fun_add hl1 using 1; simp only [zero_add, map_add]

/-- **KKT stationarity `∇_q L = 0` at `qStar`** whenever `∑ m, (c_m λ_m + μ_m) ≠ 0`. -/
theorem hasGradientAt_dualLagrangian_qStar {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2))
    (H ρ₀ sigmaSq : ℝ) (E P_tilde : Fin K → ℝ) (P_c r_star : ℝ) (π : Equiv.Perm (Fin K))
    (ζ : ℝ) (lam mu : Fin K → ℝ) (v : Fin (K - 1) → ℝ)
    (hden : ∑ m : Fin K, (powerCoeff K r_star sigmaSq ρ₀ m * lam m + mu m) ≠ 0) :
    HasGradientAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        dualLagrangian w H ρ₀ sigmaSq E P_tilde P_c r_star π ζ y lam mu v)
      0 (qStar w ρ₀ sigmaSq r_star π lam mu v) := by
  convert hasGradientAt_dualLagrangian w H ρ₀ sigmaSq E P_tilde P_c r_star π ζ
    (qStar w ρ₀ sigmaSq r_star π lam mu v) lam mu v
  rw [qStar_apply, smul_smul, mul_inv_cancel₀ hden, one_smul, add_sub_cancel_left,
    ← Finset.sum_add_distrib, Finset.sum_eq_zero fun m _ ↦ by
      rw [← smul_add, sub_add_sub_cancel, sub_self, smul_zero], smul_zero]

/-- Weak duality for `dualLagrangian`: `L(ζ, q, λ, μ, v) ≤ ζ` for feasible `(ζ, q)`. -/
theorem dualLagrangian_le_primal {K : ℕ} {w : Fin K → EuclideanSpace ℝ (Fin 2)}
    {H ρ₀ sigmaSq : ℝ} {E P_tilde : Fin K → ℝ} {P_c r_star : ℝ} {π : Equiv.Perm (Fin K)}
    {ζ : ℝ} {q : EuclideanSpace ℝ (Fin 2)} {lam mu : Fin K → ℝ} {v : Fin (K - 1) → ℝ}
    (hfeas : IsFeasibleP2Loc w H ρ₀ sigmaSq E P_tilde P_c r_star ζ q π)
    (hlam : ∀ m, 0 ≤ lam m) (hmu : ∀ m, 0 ≤ mu m) (hv : ∀ m, 0 ≤ v m) :
    dualLagrangian w H ρ₀ sigmaSq E P_tilde P_c r_star π ζ q lam mu v ≤ ζ := by
  rw [dualLagrangian_eq_ineqLagrangian, TauCeti.ineqLagrangian_def]
  have hcon := (TauCeti.mem_ineqFeasibleSet_iff.mp ((mem_ineqFeasibleSet_locConstraints_iff w H ρ₀
    sigmaSq E P_tilde P_c r_star π (ζ, q)).mpr hfeas)).2
  have hsum : ∑ i : LocIdx K, (Sum.elim lam (Sum.elim mu v)) i *
      locConstraints w H ρ₀ sigmaSq E P_tilde P_c r_star π i (ζ, q) ≤ 0 := by
    refine Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos ?_ (hcon i)
    rcases i with m | (m | m); exacts [hlam m, hmu m, hv m]
  linarith

/-- Weak duality for `dualFn`: `f(λ, μ, v) ≤ ζ` for feasible `(ζ, q)` and dual feasible
`(λ ≥ 0, μ ≥ 0, v ≥ 0, ∑ λ_m E_{π(m)} = 1)`. -/
theorem dualFn_le_primal {K : ℕ} {w : Fin K → EuclideanSpace ℝ (Fin 2)}
    {H ρ₀ sigmaSq : ℝ} {E P_tilde : Fin K → ℝ} {P_c r_star : ℝ} {π : Equiv.Perm (Fin K)}
    (hρ : 0 < ρ₀) (hσ : 0 < sigmaSq) (hr : 0 < r_star)
    {ζ : ℝ} {q : EuclideanSpace ℝ (Fin 2)} {lam mu : Fin K → ℝ} {v : Fin (K - 1) → ℝ}
    (hfeas : IsFeasibleP2Loc w H ρ₀ sigmaSq E P_tilde P_c r_star ζ q π)
    (hlam : ∀ m, 0 ≤ lam m) (hmu : ∀ m, 0 ≤ mu m) (hv : ∀ m, 0 ≤ v m)
    (hsum : ∑ m : Fin K, lam m * E (π m) = 1) :
    dualFn w H ρ₀ sigmaSq E P_tilde P_c r_star π lam mu v ≤ ζ := by
  have hpos := sum_powerCoeff_mul_add_pos hr hσ hρ hlam hmu hsum
  have hlag := dualLagrangian_le_primal hfeas hlam hmu hv
  rw [dualLagrangian_eq_dualFn_add_sq w H ρ₀ sigmaSq E P_tilde P_c r_star π ζ q lam mu v
    hsum hpos.ne'] at hlag
  linarith [mul_nonneg hpos.le (sq_nonneg ‖q - qStar w ρ₀ sigmaSq r_star π lam mu v‖)]

/-- Slater strong duality for the reduced location problem: under `TauCeti.HasSlaterCondition`,
any primal minimizer `(ζ*, q*)` admits non-negative dual optimal multipliers `(λ*, μ*, v*)`
with `∑ m, λ*_m E_{π(m)} = 1`, `q* = qStar(λ*, μ*, v*)`, and `ζ* = f(λ*, μ*, v*)`. -/
theorem exists_dualOptimal_of_hasSlaterCondition {K : ℕ}
    {w : Fin K → EuclideanSpace ℝ (Fin 2)} {H ρ₀ sigmaSq : ℝ} {E P_tilde : Fin K → ℝ}
    {P_c r_star : ℝ} (hρ : 0 < ρ₀) (hσ : 0 < sigmaSq) (hr : 0 < r_star)
    {π : Equiv.Perm (Fin K)} {ζStar : ℝ} {qStar_ : EuclideanSpace ℝ (Fin 2)}
    (hsl : TauCeti.HasSlaterCondition Set.univ
      (locConstraints w H ρ₀ sigmaSq E P_tilde P_c r_star π))
    (hfeas : IsFeasibleP2Loc w H ρ₀ sigmaSq E P_tilde P_c r_star ζStar qStar_ π)
    (hmin : ∀ ζ q, IsFeasibleP2Loc w H ρ₀ sigmaSq E P_tilde P_c r_star ζ q π → ζStar ≤ ζ) :
    ∃ (lamStar muStar : Fin K → ℝ) (vStar : Fin (K - 1) → ℝ),
      (∀ m, 0 ≤ lamStar m) ∧ (∀ m, 0 ≤ muStar m) ∧ (∀ m, 0 ≤ vStar m) ∧
      (∑ m : Fin K, lamStar m * E (π m) = 1) ∧
      qStar_ = qStar w ρ₀ sigmaSq r_star π lamStar muStar vStar ∧
      ζStar = dualFn w H ρ₀ sigmaSq E P_tilde P_c r_star π lamStar muStar vStar ∧
      (∀ (lam mu : Fin K → ℝ) (v : Fin (K - 1) → ℝ),
        (∀ m, 0 ≤ lam m) → (∀ m, 0 ≤ mu m) → (∀ m, 0 ≤ v m) →
        (∑ m : Fin K, lam m * E (π m) = 1) →
        dualFn w H ρ₀ sigmaSq E P_tilde P_c r_star π lam mu v ≤
          dualFn w H ρ₀ sigmaSq E P_tilde P_c r_star π lamStar muStar vStar) := by
  have hf₀_conv : ConvexOn ℝ (Set.univ : Set (ℝ × EuclideanSpace ℝ (Fin 2))) Prod.fst :=
    ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ by simp only [smul_eq_mul, Prod.fst_add]; rfl⟩
  obtain ⟨Λ, hsad⟩ := TauCeti.exists_isLagrangianSaddleOn_of_hasSlaterCondition convex_univ
    hf₀_conv (convexOn_locConstraints w H ρ₀ sigmaSq E P_tilde P_c r_star π hr.le hσ.le hρ)
    hsl ((mem_ineqFeasibleSet_locConstraints_iff w H ρ₀ sigmaSq E P_tilde P_c r_star π
      (ζStar, qStar_)).mpr hfeas)
    fun ⟨ζ, q⟩ hzq ↦ hmin ζ q ((mem_ineqFeasibleSet_locConstraints_iff w H ρ₀ sigmaSq E P_tilde
      P_c r_star π (ζ, q)).mp hzq)
  rcases TauCeti.isLagrangianSaddleOn_iff_feasible_compl.mp hsad with ⟨_, hΛ_nn, hcompl, hlag_min⟩
  let lamStar : Fin K → ℝ := fun m ↦ Λ (Sum.inl m)
  let muStar : Fin K → ℝ := fun m ↦ Λ (Sum.inr (Sum.inl m))
  let vStar : Fin (K - 1) → ℝ := fun m ↦ Λ (Sum.inr (Sum.inr m))
  have hΛ_eq : Λ = Sum.elim lamStar (Sum.elim muStar vStar) := by
    funext i; rcases i with m | (m | m) <;> rfl
  have hlam_nn : ∀ m, 0 ≤ lamStar m := fun m ↦ hΛ_nn (Sum.inl m)
  have hmu_nn : ∀ m, 0 ≤ muStar m := fun m ↦ hΛ_nn (Sum.inr (Sum.inl m))
  have hv_nn : ∀ m, 0 ≤ vStar m := fun m ↦ hΛ_nn (Sum.inr (Sum.inr m))
  have hval_eq :
      dualLagrangian w H ρ₀ sigmaSq E P_tilde P_c r_star π ζStar qStar_ lamStar muStar vStar =
        ζStar := by
    rw [dualLagrangian_eq_ineqLagrangian, ← hΛ_eq, TauCeti.ineqLagrangian_def,
      Finset.sum_eq_zero fun i _ ↦ hcompl i, add_zero]
  have hbdd : BddBelow (Set.range fun x : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      dualLagrangian w H ρ₀ sigmaSq E P_tilde P_c r_star π x.1 x.2 lamStar muStar vStar) :=
    ⟨ζStar, fun _ ⟨⟨ζ, q⟩, h⟩ ↦ h ▸ by
      have hle := hlag_min (ζ, q) (Set.mem_univ _)
      rwa [hΛ_eq, ← dualLagrangian_eq_ineqLagrangian, ← dualLagrangian_eq_ineqLagrangian,
        hval_eq] at hle⟩
  have hsum := (lemma2_bddBelow_iff_sum_eq_one w H ρ₀ sigmaSq E P_tilde P_c r_star π
    lamStar muStar vStar hρ hσ hr hlam_nn hmu_nn).mp hbdd
  have hpos := sum_powerCoeff_mul_add_pos hr hσ hρ hlam_nn hmu_nn hsum
  have hdual_ge :
      ζStar ≤ dualFn w H ρ₀ sigmaSq E P_tilde P_c r_star π lamStar muStar vStar := by
    have hle := hlag_min (0, qStar w ρ₀ sigmaSq r_star π lamStar muStar vStar) (Set.mem_univ _)
    rw [hΛ_eq, ← dualLagrangian_eq_ineqLagrangian, ← dualLagrangian_eq_ineqLagrangian,
      hval_eq] at hle
    exact hle.trans_eq (dualFn_apply _ _ _ _ _ _ _ _ _ _ _ _).symm
  have hsq_eq := dualLagrangian_eq_dualFn_add_sq w H ρ₀ sigmaSq E P_tilde P_c r_star π
    ζStar qStar_ lamStar muStar vStar hsum hpos.ne'
  rw [hval_eq] at hsq_eq
  have hq_eq := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by
    nlinarith [mul_nonneg hpos.le
      (sq_nonneg ‖qStar_ - qStar w ρ₀ sigmaSq r_star π lamStar muStar vStar‖)])))
  have hζ_eq := le_antisymm hdual_ge (dualFn_le_primal hρ hσ hr hfeas hlam_nn hmu_nn hv_nn hsum)
  exact ⟨lamStar, muStar, vStar, hlam_nn, hmu_nn, hv_nn, hsum, hq_eq, hζ_eq,
    fun lam mu v hlam hmu hv hsum' ↦ hζ_eq ▸ dualFn_le_primal hρ hσ hr hfeas hlam hmu hv hsum'⟩

/-- Combined primal-dual attainment under Slater's condition for `K > 0`. -/
theorem exists_primal_dual_optimal_of_hasSlaterCondition {K : ℕ} (hK : 0 < K)
    {w : Fin K → EuclideanSpace ℝ (Fin 2)} {H ρ₀ sigmaSq : ℝ} {E P_tilde : Fin K → ℝ}
    {P_c r_star : ℝ} (hH : 0 < H) (hρ : 0 < ρ₀) (hσ : 0 < sigmaSq) (hr : 0 < r_star)
    (hE : ∀ k, 0 < E k) (π : Equiv.Perm (Fin K))
    (hsl : TauCeti.HasSlaterCondition Set.univ
      (locConstraints w H ρ₀ sigmaSq E P_tilde P_c r_star π)) :
    ∃ (ζStar : ℝ) (qStar_ : EuclideanSpace ℝ (Fin 2))
      (lamStar muStar : Fin K → ℝ) (vStar : Fin (K - 1) → ℝ),
      IsFeasibleP2Loc w H ρ₀ sigmaSq E P_tilde P_c r_star ζStar qStar_ π ∧
      IsFeasibleP2 w H ρ₀ sigmaSq E P_tilde P_c r_star ζStar qStar_
        (closedFormPower w H ρ₀ sigmaSq r_star qStar_ π) π ∧
      (∀ ζ q, IsFeasibleP2Loc w H ρ₀ sigmaSq E P_tilde P_c r_star ζ q π → ζStar ≤ ζ) ∧
      (∀ m, 0 ≤ lamStar m) ∧ (∀ m, 0 ≤ muStar m) ∧ (∀ m, 0 ≤ vStar m) ∧
      (∑ m : Fin K, lamStar m * E (π m) = 1) ∧
      qStar_ = qStar w ρ₀ sigmaSq r_star π lamStar muStar vStar ∧
      ζStar = dualFn w H ρ₀ sigmaSq E P_tilde P_c r_star π lamStar muStar vStar := by
  obtain ⟨x0, hx0⟩ := hsl.nonempty_ineqFeasibleSet
  obtain ⟨ζStar, qStar_, hfeas, hmin⟩ := exists_min_P2Loc_of_feasible hK hρ hσ hr hE π
    ⟨x0.1, x0.2, (mem_ineqFeasibleSet_locConstraints_iff w H ρ₀ sigmaSq E P_tilde P_c r_star
      π x0).mp hx0⟩
  obtain ⟨lamStar, muStar, vStar, hlam, hmu, hv, hsum, hq, hζ, _⟩ :=
    exists_dualOptimal_of_hasSlaterCondition hρ hσ hr hsl hfeas hmin
  have hP2 : IsFeasibleP2 w H ρ₀ sigmaSq E P_tilde P_c r_star ζStar qStar_
      (closedFormPower w H ρ₀ sigmaSq r_star qStar_ π) π :=
    (isFeasibleP2_iff_isFeasibleP2Lin hH hρ hσ ζStar qStar_ _ π).mpr
      ((isFeasibleP2Loc_iff_isFeasibleP2Lin_closedFormPower hH hρ hσ hr ζStar qStar_ π).mp hfeas)
  exact ⟨ζStar, qStar_, lamStar, muStar, vStar, hfeas, hP2, hmin, hlam, hmu, hv, hsum, hq, hζ⟩

/-- Explicit `λ`-component subgradient of `-dualFn`. -/
def dualDeltaLam {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq P_c r_star : ℝ)
    (π : Equiv.Perm (Fin K)) (lam mu : Fin K → ℝ) (v : Fin (K - 1) → ℝ) (m : Fin K) : ℝ :=
  -powerCoeff K r_star sigmaSq ρ₀ m *
      ‖qStar w ρ₀ sigmaSq r_star π lam mu v - w (π m)‖ ^ 2 -
    (powerCoeff K r_star sigmaSq ρ₀ m * H ^ 2 + P_c)

/-- Defining formula for `dualDeltaLam`. -/
theorem dualDeltaLam_def {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2))
    (H ρ₀ sigmaSq P_c r_star : ℝ) (π : Equiv.Perm (Fin K)) (lam mu : Fin K → ℝ)
    (v : Fin (K - 1) → ℝ) : dualDeltaLam w H ρ₀ sigmaSq P_c r_star π lam mu v = fun m ↦
      -powerCoeff K r_star sigmaSq ρ₀ m * ‖qStar w ρ₀ sigmaSq r_star π lam mu v - w (π m)‖ ^ 2 -
        (powerCoeff K r_star sigmaSq ρ₀ m * H ^ 2 + P_c) := by rfl

/-- Evaluation lemma for `dualDeltaLam`. -/
@[simp, grind =]
theorem dualDeltaLam_apply {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2))
    (H ρ₀ sigmaSq P_c r_star : ℝ) (π : Equiv.Perm (Fin K)) (lam mu : Fin K → ℝ)
    (v : Fin (K - 1) → ℝ) (m : Fin K) :
    dualDeltaLam w H ρ₀ sigmaSq P_c r_star π lam mu v m =
      -powerCoeff K r_star sigmaSq ρ₀ m * ‖qStar w ρ₀ sigmaSq r_star π lam mu v - w (π m)‖ ^ 2 -
        (powerCoeff K r_star sigmaSq ρ₀ m * H ^ 2 + P_c) := by rfl

/-- Explicit `μ`-component subgradient of `-dualFn`. -/
def dualDeltaMu {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ)
    (P_tilde : Fin K → ℝ) (r_star : ℝ) (π : Equiv.Perm (Fin K)) (lam mu : Fin K → ℝ)
    (v : Fin (K - 1) → ℝ) (m : Fin K) : ℝ :=
  -‖qStar w ρ₀ sigmaSq r_star π lam mu v - w (π m)‖ ^ 2 -
    (H ^ 2 - barPower K r_star sigmaSq ρ₀ P_tilde π m)

/-- Defining formula for `dualDeltaMu`. -/
theorem dualDeltaMu_def {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ)
    (P_tilde : Fin K → ℝ) (r_star : ℝ) (π : Equiv.Perm (Fin K)) (lam mu : Fin K → ℝ)
    (v : Fin (K - 1) → ℝ) : dualDeltaMu w H ρ₀ sigmaSq P_tilde r_star π lam mu v = fun m ↦
      -‖qStar w ρ₀ sigmaSq r_star π lam mu v - w (π m)‖ ^ 2 -
        (H ^ 2 - barPower K r_star sigmaSq ρ₀ P_tilde π m) := by rfl

/-- Evaluation lemma for `dualDeltaMu`. -/
@[simp, grind =]
theorem dualDeltaMu_apply {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ)
    (P_tilde : Fin K → ℝ) (r_star : ℝ) (π : Equiv.Perm (Fin K)) (lam mu : Fin K → ℝ)
    (v : Fin (K - 1) → ℝ) (m : Fin K) :
    dualDeltaMu w H ρ₀ sigmaSq P_tilde r_star π lam mu v m =
      -‖qStar w ρ₀ sigmaSq r_star π lam mu v - w (π m)‖ ^ 2 -
        (H ^ 2 - barPower K r_star sigmaSq ρ₀ P_tilde π m) := by rfl

/-- Explicit `v`-component subgradient of `-dualFn`. -/
def dualDeltaV {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (ρ₀ sigmaSq r_star : ℝ)
    (π : Equiv.Perm (Fin K)) (lam mu : Fin K → ℝ) (v : Fin (K - 1) → ℝ) (m : Fin (K - 1)) :
    ℝ :=
  -2 * ⟪w (π ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩) -
        w (π ⟨m.val, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub m.isLt)⟩),
      qStar w ρ₀ sigmaSq r_star π lam mu v⟫_ℝ +
    ‖w (π ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩)‖ ^ 2 -
    ‖w (π ⟨m.val, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub m.isLt)⟩)‖ ^ 2

/-- Defining formula for `dualDeltaV`. -/
theorem dualDeltaV_def {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (ρ₀ sigmaSq r_star : ℝ)
    (π : Equiv.Perm (Fin K)) (lam mu : Fin K → ℝ) (v : Fin (K - 1) → ℝ) :
    dualDeltaV w ρ₀ sigmaSq r_star π lam mu v = fun m ↦
      -2 * ⟪w (π ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩) -
            w (π ⟨m.val, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub m.isLt)⟩),
          qStar w ρ₀ sigmaSq r_star π lam mu v⟫_ℝ +
        ‖w (π ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩)‖ ^ 2 -
        ‖w (π ⟨m.val, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub m.isLt)⟩)‖ ^ 2 := by rfl

/-- Evaluation lemma for `dualDeltaV`. -/
@[simp, grind =]
theorem dualDeltaV_apply {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (ρ₀ sigmaSq r_star : ℝ)
    (π : Equiv.Perm (Fin K)) (lam mu : Fin K → ℝ) (v : Fin (K - 1) → ℝ) (m : Fin (K - 1)) :
    dualDeltaV w ρ₀ sigmaSq r_star π lam mu v m =
      -2 * ⟪w (π ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩) -
            w (π ⟨m.val, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub m.isLt)⟩),
          qStar w ρ₀ sigmaSq r_star π lam mu v⟫_ℝ +
        ‖w (π ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩)‖ ^ 2 -
        ‖w (π ⟨m.val, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub m.isLt)⟩)‖ ^ 2 := by rfl

private lemma dualLagrangian_zero_eq_neg_delta {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2))
    (H ρ₀ sigmaSq : ℝ) (E P_tilde : Fin K → ℝ) (P_c r_star : ℝ) (π : Equiv.Perm (Fin K))
    (lam mu lam' mu' : Fin K → ℝ) (v v' : Fin (K - 1) → ℝ) :
    dualLagrangian w H ρ₀ sigmaSq E P_tilde P_c r_star π 0
        (qStar w ρ₀ sigmaSq r_star π lam mu v) lam' mu' v' =
      -(∑ m : Fin K, dualDeltaLam w H ρ₀ sigmaSq P_c r_star π lam mu v m * lam' m +
        ∑ m : Fin K, dualDeltaMu w H ρ₀ sigmaSq P_tilde r_star π lam mu v m * mu' m +
        ∑ m : Fin (K - 1), dualDeltaV w ρ₀ sigmaSq r_star π lam mu v m * v' m) := by
  rw [dualLagrangian_apply]
  simp only [mul_zero, zero_add, dualDeltaLam_apply, dualDeltaMu_apply, dualDeltaV_apply]
  rw [neg_add (_ + _), show ∀ a b c d : ℝ, a + b + c + d = (a + b) + (c + d) by intros; ring]
  congr 1
  · rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  · rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by ring

/-- Dual subgradient inequality: on the dual feasible domain `∑ λ_m E_{π(m)} = 1`, `λ ≥ 0`,
`μ ≥ 0`, `(dualDeltaLam, dualDeltaMu, dualDeltaV)` is a subgradient of `-dualFn`. -/
theorem dualNeg_subgradient {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ)
    (E P_tilde : Fin K → ℝ) (P_c r_star : ℝ) (π : Equiv.Perm (Fin K))
    (hρ : 0 < ρ₀) (hσ : 0 < sigmaSq) (hr : 0 < r_star)
    {lam mu lam' mu' : Fin K → ℝ} {v v' : Fin (K - 1) → ℝ}
    (hlam' : ∀ m, 0 ≤ lam' m) (hmu' : ∀ m, 0 ≤ mu' m)
    (hsum' : ∑ m : Fin K, lam' m * E (π m) = 1) :
    -dualFn w H ρ₀ sigmaSq E P_tilde P_c r_star π lam' mu' v' ≥
      -dualFn w H ρ₀ sigmaSq E P_tilde P_c r_star π lam mu v +
        ∑ m : Fin K, dualDeltaLam w H ρ₀ sigmaSq P_c r_star π lam mu v m * (lam' m - lam m) +
        ∑ m : Fin K, dualDeltaMu w H ρ₀ sigmaSq P_tilde r_star π lam mu v m * (mu' m - mu m) +
        ∑ m : Fin (K - 1), dualDeltaV w ρ₀ sigmaSq r_star π lam mu v m * (v' m - v m) := by
  have hpos' := sum_powerCoeff_mul_add_pos hr hσ hρ hlam' hmu' hsum'
  set qS := qStar w ρ₀ sigmaSq r_star π lam mu v
  have hle' : dualFn w H ρ₀ sigmaSq E P_tilde P_c r_star π lam' mu' v' ≤
      dualLagrangian w H ρ₀ sigmaSq E P_tilde P_c r_star π 0 qS lam' mu' v' := by
    rw [dualLagrangian_eq_dualFn_add_sq w H ρ₀ sigmaSq E P_tilde P_c r_star π 0 qS lam' mu' v'
      hsum' hpos'.ne']
    linarith [mul_nonneg hpos'.le (sq_nonneg ‖qS - qStar w ρ₀ sigmaSq r_star π lam' mu' v'‖)]
  rw [dualLagrangian_zero_eq_neg_delta] at hle'
  have heq : dualFn w H ρ₀ sigmaSq E P_tilde P_c r_star π lam mu v =
      -(∑ m : Fin K, dualDeltaLam w H ρ₀ sigmaSq P_c r_star π lam mu v m * lam m +
        ∑ m : Fin K, dualDeltaMu w H ρ₀ sigmaSq P_tilde r_star π lam mu v m * mu m +
        ∑ m : Fin (K - 1), dualDeltaV w ρ₀ sigmaSq r_star π lam mu v m * v m) := by
    rw [dualFn_apply, dualLagrangian_zero_eq_neg_delta]
  simp only [mul_sub, Finset.sum_sub_distrib]; linarith

/-- Explicit subgradient identities for the split hyperplane constraints `1 - ∑ λ_m E_{π(m)} ≤ 0`
and `∑ λ_m E_{π(m)} - 1 ≤ 0`. -/
theorem sum_lam_E_subgradients {K : ℕ} (E : Fin K → ℝ) (π : Equiv.Perm (Fin K))
    (lam lam' : Fin K → ℝ) :
    (1 - ∑ m : Fin K, lam' m * E (π m) =
      (1 - ∑ m : Fin K, lam m * E (π m)) + ∑ m : Fin K, (-E (π m)) * (lam' m - lam m)) ∧
    (∑ m : Fin K, lam' m * E (π m) - 1 =
      (∑ m : Fin K, lam m * E (π m) - 1) + ∑ m : Fin K, E (π m) * (lam' m - lam m)) := by
  have hdiff : ∑ m : Fin K, E (π m) * (lam' m - lam m) =
      ∑ m : Fin K, lam' m * E (π m) - ∑ m : Fin K, lam m * E (π m) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun m _ ↦ by ring
  simp only [neg_mul, Finset.sum_neg_distrib, hdiff]; constructor <;> ring

/-- Concrete intended-domain Slater witness on `Fin 2` with distinct devices `w 0 ≠ w 1`. -/
theorem exists_hasSlaterCondition_fin2 :
    ∃ (w : Fin 2 → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ) (E P_tilde : Fin 2 → ℝ)
      (P_c r_star : ℝ) (π : Equiv.Perm (Fin 2)),
      w 0 ≠ w 1 ∧ 0 < H ∧ 0 < ρ₀ ∧ 0 < sigmaSq ∧ (∀ k, 0 < E k) ∧ (∀ k, 0 < P_tilde k) ∧
      0 < P_c ∧ 0 < r_star ∧
      TauCeti.HasSlaterCondition Set.univ
        (locConstraints w H ρ₀ sigmaSq E P_tilde P_c r_star π) :=
  fin2_slater_instance

end DualityAndKKT

/-! ### 5. Exhaustive Decoding-Order Search and Global Optimality (Algorithm 1 & Algorithm 2) -/

section GlobalOptimality

/-- Optimal objective value `sInf {ζ | ∃ q, IsFeasibleP2Loc ... ζ q π}` for fixed decoding
permutation `π`. -/
def permOptVal {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ)
    (E P_tilde : Fin K → ℝ) (P_c r_star : ℝ) (π : Equiv.Perm (Fin K)) : ℝ :=
  sInf {ζ : ℝ | ∃ q, IsFeasibleP2Loc w H ρ₀ sigmaSq E P_tilde P_c r_star ζ q π}

/-- Defining formula for `permOptVal`. -/
theorem permOptVal_def {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ)
    (E P_tilde : Fin K → ℝ) (P_c r_star : ℝ) (π : Equiv.Perm (Fin K)) :
    permOptVal w H ρ₀ sigmaSq E P_tilde P_c r_star π =
      sInf {ζ : ℝ | ∃ q, IsFeasibleP2Loc w H ρ₀ sigmaSq E P_tilde P_c r_star ζ q π} := by rfl

/-- Evaluation lemma for `permOptVal`. -/
@[simp, grind =]
theorem permOptVal_apply {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ)
    (E P_tilde : Fin K → ℝ) (P_c r_star : ℝ) (π : Equiv.Perm (Fin K)) :
    permOptVal w H ρ₀ sigmaSq E P_tilde P_c r_star π =
      sInf {ζ : ℝ | ∃ q, IsFeasibleP2Loc w H ρ₀ sigmaSq E P_tilde P_c r_star ζ q π} := by rfl

/-- Whenever `IsFeasibleP2Loc ... π` is feasible and `K > 0`, `permOptVal ... π` is attained by a
feasible `(permOptVal ... π, q*)` pair. -/
theorem isLeast_permOptVal_of_feasible {K : ℕ} (hK : 0 < K)
    {w : Fin K → EuclideanSpace ℝ (Fin 2)} {H ρ₀ sigmaSq : ℝ} {E P_tilde : Fin K → ℝ}
    {P_c r_star : ℝ} (hρ : 0 < ρ₀) (hσ : 0 < sigmaSq) (hr : 0 < r_star)
    (hE : ∀ k, 0 < E k) (π : Equiv.Perm (Fin K))
    (hfeas : ∃ ζ₀ q₀, IsFeasibleP2Loc w H ρ₀ sigmaSq E P_tilde P_c r_star ζ₀ q₀ π) :
    IsLeast {ζ : ℝ | ∃ q, IsFeasibleP2Loc w H ρ₀ sigmaSq E P_tilde P_c r_star ζ q π}
      (permOptVal w H ρ₀ sigmaSq E P_tilde P_c r_star π) ∧
    ∃ qStar, IsFeasibleP2Loc w H ρ₀ sigmaSq E P_tilde P_c r_star
      (permOptVal w H ρ₀ sigmaSq E P_tilde P_c r_star π) qStar π := by
  obtain ⟨ζStar, qStar, hqStar, hmin⟩ := exists_min_P2Loc_of_feasible hK hρ hσ hr hE π hfeas
  have hleast :
      IsLeast {ζ : ℝ | ∃ q, IsFeasibleP2Loc w H ρ₀ sigmaSq E P_tilde P_c r_star ζ q π} ζStar :=
    ⟨⟨qStar, hqStar⟩, fun ζ ⟨q, hzq⟩ ↦ hmin ζ q hzq⟩
  rw [permOptVal_apply, hleast.csInf_eq]; exact ⟨hleast, qStar, hqStar⟩

/-- Global optimality via exhaustive decoding-order search: whenever `IsFeasibleP2` is
feasible, optimizing over `Equiv.Perm (Fin K)` yields a decoding order `π*`, optimal epigraph
value `ζ*`, location `q*`, and closed-form power `p* = closedFormPower ... q* π*` attaining
the global infimum of `IsFeasibleP2` over all `(ζ, q, p, π)`. -/
theorem exists_perm_optVal_eq_globalInf {K : ℕ} (hK : 0 < K)
    {w : Fin K → EuclideanSpace ℝ (Fin 2)} {H ρ₀ sigmaSq : ℝ} {E P_tilde : Fin K → ℝ}
    {P_c r_star : ℝ} (hH : 0 < H) (hρ : 0 < ρ₀) (hσ : 0 < sigmaSq) (hr : 0 < r_star)
    (hE : ∀ k, 0 < E k)
    (hfeas : ∃ ζ₀ q₀ p₀ π₀, IsFeasibleP2 w H ρ₀ sigmaSq E P_tilde P_c r_star ζ₀ q₀ p₀ π₀) :
    ∃ (πStar : Equiv.Perm (Fin K)) (ζStar : ℝ) (qStar_ : EuclideanSpace ℝ (Fin 2)),
      let pStar := closedFormPower w H ρ₀ sigmaSq r_star qStar_ πStar
      IsFeasibleP2Loc w H ρ₀ sigmaSq E P_tilde P_c r_star ζStar qStar_ πStar ∧
      IsFeasibleP2 w H ρ₀ sigmaSq E P_tilde P_c r_star ζStar qStar_ pStar πStar ∧
      (∀ ζ q, IsFeasibleP2Loc w H ρ₀ sigmaSq E P_tilde P_c r_star ζ q πStar → ζStar ≤ ζ) ∧
      IsLeast {ζ : ℝ | ∃ q p π, IsFeasibleP2 w H ρ₀ sigmaSq E P_tilde P_c r_star ζ q p π}
        ζStar := by
  classical
  obtain ⟨ζ₀, q₀, p₀, π₀, hP2₀⟩ := hfeas
  let S_perm : Finset (Equiv.Perm (Fin K)) := Finset.univ.filter fun π ↦
    ∃ ζ q, IsFeasibleP2Loc w H ρ₀ sigmaSq E P_tilde P_c r_star ζ q π
  have hπ₀_mem : π₀ ∈ S_perm := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ζ₀, q₀,
    (isFeasibleP2Loc_iff_exists_isFeasibleP2 hH hρ hσ hr ζ₀ q₀ π₀).mpr ⟨p₀, hP2₀⟩⟩
  obtain ⟨πStar, hπStar_mem, hπStar_min⟩ :=
    S_perm.exists_min_image (permOptVal w H ρ₀ sigmaSq E P_tilde P_c r_star) ⟨π₀, hπ₀_mem⟩
  obtain ⟨hleastStar, qStar_, hqStar_⟩ :=
    isLeast_permOptVal_of_feasible hK hρ hσ hr hE πStar (Finset.mem_filter.mp hπStar_mem).2
  let ζStar := permOptVal w H ρ₀ sigmaSq E P_tilde P_c r_star πStar
  have hP2Star : IsFeasibleP2 w H ρ₀ sigmaSq E P_tilde P_c r_star ζStar qStar_
      (closedFormPower w H ρ₀ sigmaSq r_star qStar_ πStar) πStar :=
    (isFeasibleP2_iff_isFeasibleP2Lin hH hρ hσ ζStar qStar_ _ πStar).mpr
      ((isFeasibleP2Loc_iff_isFeasibleP2Lin_closedFormPower hH hρ hσ hr ζStar qStar_ πStar).mp
        hqStar_)
  refine ⟨πStar, ζStar, qStar_, hqStar_, hP2Star,
    fun ζ q hzq ↦ hleastStar.2 ⟨q, hzq⟩, ⟨⟨qStar_, _, πStar, hP2Star⟩, ?_⟩⟩
  rintro ζ ⟨q, p, π, hP2⟩
  have hloc := (isFeasibleP2Loc_iff_exists_isFeasibleP2 hH hρ hσ hr ζ q π).mpr ⟨p, hP2⟩
  exact (hπStar_min π (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ζ, q, hloc⟩)).trans
    ((isLeast_permOptVal_of_feasible hK hρ hσ hr hE π ⟨ζ, q, hloc⟩).1.2 ⟨q, hloc⟩)

/-- Global optimality for the max-min lifetime problem (`IsFeasibleP1`): whenever a strictly
positive lifetime is feasible for `IsFeasibleP1`, the exhaustive-search optimum attains the
global supremum `η* = (ζ*)⁻¹ > 0` with `closedFormPower`. -/
theorem exists_perm_optVal_eq_globalSup_P1 {K : ℕ} (hK : 0 < K)
    {w : Fin K → EuclideanSpace ℝ (Fin 2)} {H ρ₀ sigmaSq : ℝ} {E P_tilde : Fin K → ℝ}
    {P_c r_star : ℝ} (hH : 0 < H) (hρ : 0 < ρ₀) (hσ : 0 < sigmaSq) (hr : 0 < r_star)
    (hE : ∀ k, 0 < E k) (hPc : 0 < P_c)
    (hfeas : ∃ η₀ q₀ p₀ π₀,
      0 < η₀ ∧ IsFeasibleP1 w H ρ₀ sigmaSq E P_tilde P_c r_star η₀ q₀ p₀ π₀) :
    ∃ (πStar : Equiv.Perm (Fin K)) (ηStar : ℝ) (qStar_ : EuclideanSpace ℝ (Fin 2)),
      let pStar := closedFormPower w H ρ₀ sigmaSq r_star qStar_ πStar
      0 < ηStar ∧
      IsFeasibleP1 w H ρ₀ sigmaSq E P_tilde P_c r_star ηStar qStar_ pStar πStar ∧
      ∀ η q p π, IsFeasibleP1 w H ρ₀ sigmaSq E P_tilde P_c r_star η q p π → η ≤ ηStar := by
  obtain ⟨η₀, q₀, p₀, π₀, hη₀, hP1₀⟩ := hfeas
  obtain ⟨πStar, ζStar, qStar_, _, hP2Star, _, hleast⟩ :=
    exists_perm_optVal_eq_globalInf hK hH hρ hσ hr hE ⟨η₀⁻¹, q₀, p₀, π₀,
      (isFeasibleP1_iff_isFeasibleP2 hH hρ hE hPc hη₀ q₀ p₀ π₀).mp hP1₀⟩
  let m₀ : Fin K := ⟨0, hK⟩
  have hζStar_pos : 0 < ζStar := by
    have hp0 : 0 ≤ closedFormPower w H ρ₀ sigmaSq r_star qStar_ πStar (πStar m₀) :=
      (closedFormPower_pos hH hρ hσ hr qStar_ πStar _).le
    rw [isFeasibleP2_def] at hP2Star
    exact (mul_pos_iff_of_pos_right (hE (πStar m₀))).mp (by linarith [(hP2Star.1 m₀)])
  let ηStar := ζStar⁻¹
  have hηStar_pos : 0 < ηStar := inv_pos.mpr hζStar_pos
  have hP1Star : IsFeasibleP1 w H ρ₀ sigmaSq E P_tilde P_c r_star ηStar qStar_
      (closedFormPower w H ρ₀ sigmaSq r_star qStar_ πStar) πStar := by
    rw [isFeasibleP1_iff_isFeasibleP2 hH hρ hE hPc hηStar_pos]
    simpa [ηStar, inv_inv] using hP2Star
  refine ⟨πStar, ηStar, qStar_, hηStar_pos, hP1Star, fun η q p π hP1 ↦ ?_⟩
  by_cases hη : 0 < η
  · have hle := hleast.2 ⟨q, p, π, (isFeasibleP1_iff_isFeasibleP2 hH hρ hE hPc hη q p π).mp hP1⟩
    simpa [ηStar, inv_inv] using inv_anti₀ hζStar_pos hle
  · exact (le_of_not_gt hη).trans hηStar_pos.le

end GlobalOptimality

end Papers.arxiv_2110_01133
