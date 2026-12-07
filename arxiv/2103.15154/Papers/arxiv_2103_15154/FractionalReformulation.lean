module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Zhang, Linglong Dai, Xibi Chen,
   Changhao Liu, Fan Yang, Robert Schober, H. Vincent Poor, "Active RIS vs. Passive RIS: Which
   Will Prevail in 6G?", arXiv:2103.15154 (v8), https://arxiv.org/abs/2103.15154, DOI:
   https://doi.org/10.1109/TCOMM.2022.3231893. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Optimization.Fractional.ComplexQuadraticTransform
public import Papers.arxiv_2103_15154.SystemModel

/-!
# Fractional Programming Reformulation and Auxiliary Variable Updates

Formalizes Sections IV-B.1 and IV-B.2 of the active RIS joint beamforming and reflect precoding
scheme:
1. FP surrogate objective `fpInnerG` and `fpSumRate`, matching `Optimization.fpSumRateTerm`;
2. equivalence between `(P_o)` and the joint FP surrogate problem `(P_1)` over feasible
   `(Ψ, w)` and `ρ ∈ ℝ^K_+`, `ϖ ∈ ℂ^K` (**Lemma 5**);
3. `ρ` update (`rhoUpdatePaper` vs. sharp constrained repair `rhoUpdateSharp`) with an
   `M = N = K = 2` negative counterexample (`exists_rhoUpdatePaper_neg_counterexample`);
4. `ϖ` update (`varpiUpdate`), global optimality, uniqueness, and nonnegativity of `fpXi` after
   any `ϖ`-update (`fpXi_varpiUpdate_nonneg`).

## Main declarations

* `fpInnerG`, `fpSumRate`, `fpSumRate_eq_sum_fpSumRateTerm`
* `fpSumRate_le_log_two_mul_sumRate`, `fpSumRate_eq_log_two_mul_sumRate_iff`,
  `isGreatest_fpSumRate`, `isMaxOn_sumRate_iff_isMaxOn_fpSumRate_on`,
  `isMaxOn_sumRate_iff_isMaxOn_fpSumRate_diag`, `isMaxOn_sumRate_iff_isMaxOn_fpSumRate_diagVec`,
  `isMaxOn_sumRate_iff_isMaxOn_fpSumRate`
* `fpXi`, `rhoUpdatePaper`, `rhoUpdateSharp`, `rhoUpdateSharp_nonneg`,
  `rhoUpdateSharp_eq_paper_of_nonneg`, `isMaxOn_Ici_fpSumRate_rho`,
  `exists_rhoUpdatePaper_neg_counterexample`
* `varpiUpdate`, `isMax_fpSumRate_varpi`, `fpSumRate_varpiUpdate_eq_iff`, `fpXi_varpiUpdate_nonneg`

## Source correspondence

Corresponds to `ActiveRIS-double.tex` (`arXiv:2103.15154v8`):
* Section IV-B: Lemma 5 / `(P_1)` Eq. (12),
  inner surrogate `g` Eq. (13), `ρ` update Eq. (14), and `ϖ` update
  Eq. (15).

## Formalization Notes

* **Lemma 5 (`ρ_k ≥ 0` domain)**: `ActiveRIS-double.tex` defines `ℝ_+` as positive reals,
  whereas Lemma 5 and `rhoUpdateSharp` use nonnegative reals `{ρ | ∀ k, 0 ≤ ρ k}` so boundary
  points with zero SINR (`γ_k = 0`) and `ξ_k ≤ 0` are included; the negative counterexample
  `(1 - √5)/2 < 0` violates both `> 0` and `≥ 0`.
* **Eq. (14)**: the unconstrained formula `(ξ_k^2 + ξ_k √(ξ_k^2 + 4))/2`
  takes negative values whenever `ξ_k < 0`, violating Lemma 5's `ρ_k ≥ 0` constraint in `(P_1)`
  (`exists_rhoUpdatePaper_neg_counterexample`); repaired by `rhoUpdateSharp` (`max 0 ...`), which
  agrees with Eq. (14) whenever `0 ≤ ξ_k` (always true after any `ϖ`-update via
  `fpXi_varpiUpdate_nonneg`).
-/

public section

noncomputable section

open scoped ComplexOrder Matrix

namespace Papers.arxiv_2103_15154

/-! ### 1. Fractional programming surrogate (Eqs. (12)-(13)) -/

/-- Inner quadratic-transform surrogate `g(w, Ψ, ρ_k, ϖ_k)` for user `k`. -/
def fpInnerG (sys : ActiveRISSystem) (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (w : Fin sys.K → Fin sys.M → ℂ) (k : Fin sys.K) (rho_k : ℝ) (varpi_k : ℂ) : ℝ :=
  2 * Real.sqrt (1 + rho_k) * (star varpi_k * (star (equivChannel sys Ψ k) ⬝ᵥ w k)).re -
    ‖varpi_k‖ ^ 2 *
      (∑ j, ‖star (equivChannel sys Ψ k) ⬝ᵥ w j‖ ^ 2 +
        vecNormSq (Ψᴴ *ᵥ sys.f k) * sys.σvsq + sys.σsq)

lemma fpInnerG_def (sys : ActiveRISSystem) :
    fpInnerG sys =
      fun Ψ w k rho_k varpi_k ↦
        2 * Real.sqrt (1 + rho_k) *
          (star varpi_k * (star (equivChannel sys Ψ k) ⬝ᵥ w k)).re -
          ‖varpi_k‖ ^ 2 *
            (∑ j, ‖star (equivChannel sys Ψ k) ⬝ᵥ w j‖ ^ 2 +
              vecNormSq (Ψᴴ *ᵥ sys.f k) * sys.σvsq + sys.σsq) := by rfl

@[simp] lemma fpInnerG_apply (sys : ActiveRISSystem) (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (w : Fin sys.K → Fin sys.M → ℂ) (k : Fin sys.K) (rho_k : ℝ) (varpi_k : ℂ) :
    fpInnerG sys Ψ w k rho_k varpi_k =
      2 * Real.sqrt (1 + rho_k) *
        (star varpi_k * (star (equivChannel sys Ψ k) ⬝ᵥ w k)).re -
        ‖varpi_k‖ ^ 2 *
          (∑ j, ‖star (equivChannel sys Ψ k) ⬝ᵥ w j‖ ^ 2 +
            vecNormSq (Ψᴴ *ᵥ sys.f k) * sys.σvsq + sys.σsq) := by rfl

/-- Equivalent fractional-programming sum-rate objective `R'_sum(w, Ψ, ρ, ϖ)`. -/
def fpSumRate (sys : ActiveRISSystem) (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (w : Fin sys.K → Fin sys.M → ℂ) (rho : Fin sys.K → ℝ) (varpi : Fin sys.K → ℂ) : ℝ :=
  ∑ k, Real.log (1 + rho k) - ∑ k, rho k + ∑ k, fpInnerG sys Ψ w k (rho k) (varpi k)

lemma fpSumRate_def (sys : ActiveRISSystem) :
    fpSumRate sys =
      fun Ψ w rho varpi ↦
        ∑ k, Real.log (1 + rho k) - ∑ k, rho k + ∑ k, fpInnerG sys Ψ w k (rho k) (varpi k) := by
  rfl

@[simp] lemma fpSumRate_apply (sys : ActiveRISSystem) (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (w : Fin sys.K → Fin sys.M → ℂ) (rho : Fin sys.K → ℝ) (varpi : Fin sys.K → ℂ) :
    fpSumRate sys Ψ w rho varpi =
      ∑ k, Real.log (1 + rho k) - ∑ k, rho k + ∑ k, fpInnerG sys Ψ w k (rho k) (varpi k) := by
  rfl

private lemma norm_sq_add_userInterferencePlusNoise (sys : ActiveRISSystem)
    (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ) (w : Fin sys.K → Fin sys.M → ℂ) (k : Fin sys.K) :
    ‖star (equivChannel sys Ψ k) ⬝ᵥ w k‖ ^ 2 + userInterferencePlusNoise sys Ψ w k =
      ∑ j, ‖star (equivChannel sys Ψ k) ⬝ᵥ w j‖ ^ 2 +
        vecNormSq (Ψᴴ *ᵥ sys.f k) * sys.σvsq + sys.σsq := by
  rw [userInterferencePlusNoise_apply]
  have hsplit :
      ‖star (equivChannel sys Ψ k) ⬝ᵥ w k‖ ^ 2 +
          ∑ j ∈ Finset.univ.erase k, ‖star (equivChannel sys Ψ k) ⬝ᵥ w j‖ ^ 2 =
        ∑ j, ‖star (equivChannel sys Ψ k) ⬝ᵥ w j‖ ^ 2 :=
    Finset.add_sum_erase Finset.univ (fun j ↦ ‖star (equivChannel sys Ψ k) ⬝ᵥ w j‖ ^ 2)
      (Finset.mem_univ k)
  linarith

/-- Decomposition of `fpSumRate` as a user sum of `Optimization.fpSumRateTerm`. -/
theorem fpSumRate_eq_sum_fpSumRateTerm (sys : ActiveRISSystem)
    (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ) (w : Fin sys.K → Fin sys.M → ℂ)
    (rho : Fin sys.K → ℝ) (varpi : Fin sys.K → ℂ) :
    fpSumRate sys Ψ w rho varpi =
      ∑ k, Optimization.fpSumRateTerm (star (equivChannel sys Ψ k) ⬝ᵥ w k)
        (userInterferencePlusNoise sys Ψ w k) (rho k) (varpi k) := by
  rw [fpSumRate_apply, sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [fpInnerG_apply, Optimization.fpSumRateTerm_apply, norm_sq_add_userInterferencePlusNoise]
  ring

/-! ### 2. Equivalent FP reformulation (Lemma 5, Eq. (12)) -/

private lemma log_two_mul_sumRate_eq (sys : ActiveRISSystem)
    (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ) (w : Fin sys.K → Fin sys.M → ℂ) :
    Real.log 2 * sumRate sys Ψ w =
      ∑ k, Real.log (1 + ‖star (equivChannel sys Ψ k) ⬝ᵥ w k‖ ^ 2 /
        userInterferencePlusNoise sys Ψ w k) := by
  rw [sumRate_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [userSINR_apply, Real.logb, mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne']

/-- Global upper bound `fpSumRate ≤ ln(2) * sumRate` for `∀ k, -1 < rho k`. -/
theorem fpSumRate_le_log_two_mul_sumRate (sys : ActiveRISSystem)
    (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ) (w : Fin sys.K → Fin sys.M → ℂ)
    {rho : Fin sys.K → ℝ} (hρ : ∀ k, -1 < rho k) (varpi : Fin sys.K → ℂ) :
    fpSumRate sys Ψ w rho varpi ≤ Real.log 2 * sumRate sys Ψ w := by
  rw [fpSumRate_eq_sum_fpSumRateTerm, log_two_mul_sumRate_eq]
  exact Finset.sum_le_sum fun k _ ↦
    Optimization.fpSumRateTerm_le_log_sinr _ (userInterferencePlusNoise_pos sys Ψ w k) (hρ k) _

/-- Equality characterization in `fpSumRate_le_log_two_mul_sumRate` for `∀ k, -1 < rho k`. -/
theorem fpSumRate_eq_log_two_mul_sumRate_iff (sys : ActiveRISSystem)
    (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ) (w : Fin sys.K → Fin sys.M → ℂ)
    {rho : Fin sys.K → ℝ} (hρ : ∀ k, -1 < rho k) (varpi : Fin sys.K → ℂ) :
    fpSumRate sys Ψ w rho varpi = Real.log 2 * sumRate sys Ψ w ↔
      ∀ k, rho k = userSINR sys Ψ w k ∧
        varpi k =
          ((Real.sqrt (1 + rho k) : ℂ) * (star (equivChannel sys Ψ k) ⬝ᵥ w k)) /
            ((∑ j, ‖star (equivChannel sys Ψ k) ⬝ᵥ w j‖ ^ 2 +
              vecNormSq (Ψᴴ *ᵥ sys.f k) * sys.σvsq + sys.σsq : ℝ) : ℂ) := by
  rw [fpSumRate_eq_sum_fpSumRateTerm, log_two_mul_sumRate_eq]
  have hle : ∀ k ∈ (Finset.univ : Finset (Fin sys.K)),
      Optimization.fpSumRateTerm (star (equivChannel sys Ψ k) ⬝ᵥ w k)
          (userInterferencePlusNoise sys Ψ w k) (rho k) (varpi k) ≤
        Real.log (1 + ‖star (equivChannel sys Ψ k) ⬝ᵥ w k‖ ^ 2 /
          userInterferencePlusNoise sys Ψ w k) := fun k _ ↦
    Optimization.fpSumRateTerm_le_log_sinr _ (userInterferencePlusNoise_pos sys Ψ w k) (hρ k) _
  rw [Finset.sum_eq_sum_iff_of_le hle]
  constructor
  · intro heq k
    have hk := (Optimization.fpSumRateTerm_eq_log_sinr_iff _
      (userInterferencePlusNoise_pos sys Ψ w k) (hρ k) (varpi k)).mp (heq k (Finset.mem_univ k))
    rwa [← userSINR_apply, norm_sq_add_userInterferencePlusNoise] at hk
  · intro h k _
    have hk := h k
    rw [userSINR_apply, ← norm_sq_add_userInterferencePlusNoise] at hk
    exact (Optimization.fpSumRateTerm_eq_log_sinr_iff _
      (userInterferencePlusNoise_pos sys Ψ w k) (hρ k) (varpi k)).mpr hk

/-- For fixed `(Ψ, w)`, `ln(2) * sumRate sys Ψ w` is the joint maximum of `fpSumRate` over
`rho ≥ 0` and `varpi : Fin sys.K → ℂ`. -/
theorem isGreatest_fpSumRate (sys : ActiveRISSystem)
    (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ) (w : Fin sys.K → Fin sys.M → ℂ) :
    IsGreatest
      (Set.range fun p : {rho : Fin sys.K → ℝ // ∀ k, 0 ≤ rho k} × (Fin sys.K → ℂ) ↦
        fpSumRate sys Ψ w p.1.1 p.2)
      (Real.log 2 * sumRate sys Ψ w) := by
  let rho₀ : Fin sys.K → ℝ := fun k ↦ userSINR sys Ψ w k
  have hrho₀ : ∀ k, 0 ≤ rho₀ k := fun k ↦ userSINR_nonneg sys Ψ w k
  let varpi₀ : Fin sys.K → ℂ := fun k ↦
    ((Real.sqrt (1 + rho₀ k) : ℂ) * (star (equivChannel sys Ψ k) ⬝ᵥ w k)) /
      ((∑ j, ‖star (equivChannel sys Ψ k) ⬝ᵥ w j‖ ^ 2 +
        vecNormSq (Ψᴴ *ᵥ sys.f k) * sys.σvsq + sys.σsq : ℝ) : ℂ)
  refine ⟨⟨(⟨rho₀, hrho₀⟩, varpi₀), ?_⟩, ?_⟩
  · exact (fpSumRate_eq_log_two_mul_sumRate_iff sys Ψ w
      (fun k ↦ by linarith [hrho₀ k]) varpi₀).mpr fun k ↦ ⟨rfl, rfl⟩
  · rintro _ ⟨⟨⟨rho, hρ⟩, varpi⟩, rfl⟩
    exact fpSumRate_le_log_two_mul_sumRate sys Ψ w (fun k ↦ by linarith [hρ k]) varpi

/-- Equivalence between maximizing `sumRate` on an arbitrary feasible subset `S` and jointly
maximizing `fpSumRate` over `S × {rho | ∀ k, 0 ≤ rho k} × Set.univ` (generalized **Lemma 5**).
-/
theorem isMaxOn_sumRate_iff_isMaxOn_fpSumRate_on (sys : ActiveRISSystem)
    (S : Set (Matrix (Fin sys.N) (Fin sys.N) ℂ × (Fin sys.K → Fin sys.M → ℂ)))
    {Ψ₀ : Matrix (Fin sys.N) (Fin sys.N) ℂ} {w₀ : Fin sys.K → Fin sys.M → ℂ} :
    ((Ψ₀, w₀) ∈ S ∧
      IsMaxOn (fun p : Matrix (Fin sys.N) (Fin sys.N) ℂ × (Fin sys.K → Fin sys.M → ℂ) ↦
          sumRate sys p.1 p.2)
        S (Ψ₀, w₀)) ↔
      ∃ (rho₀ : Fin sys.K → ℝ) (varpi₀ : Fin sys.K → ℂ),
        (Ψ₀, w₀) ∈ S ∧
        (∀ k, 0 ≤ rho₀ k) ∧
        IsMaxOn
          (fun q : (Matrix (Fin sys.N) (Fin sys.N) ℂ × (Fin sys.K → Fin sys.M → ℂ)) ×
              (Fin sys.K → ℝ) × (Fin sys.K → ℂ) ↦
            fpSumRate sys q.1.1 q.1.2 q.2.1 q.2.2)
          {q | q.1 ∈ S ∧ ∀ k, 0 ≤ q.2.1 k}
          ((Ψ₀, w₀), rho₀, varpi₀) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  constructor
  · rintro ⟨hmem₀, hmax⟩
    rcases (isGreatest_fpSumRate sys Ψ₀ w₀).1 with ⟨⟨⟨rho₀, hrho₀⟩, varpi₀⟩, hopt⟩
    refine ⟨rho₀, varpi₀, hmem₀, hrho₀, ?_⟩
    rintro ⟨⟨Ψ, w⟩, rho, varpi⟩ ⟨hmem, hρ⟩
    change fpSumRate sys Ψ w rho varpi ≤ fpSumRate sys Ψ₀ w₀ rho₀ varpi₀
    dsimp only at hopt
    have h1 : fpSumRate sys Ψ w rho varpi ≤ Real.log 2 * sumRate sys Ψ w :=
      fpSumRate_le_log_two_mul_sumRate sys Ψ w (fun k ↦ by linarith [hρ k]) varpi
    have h2 : sumRate sys Ψ w ≤ sumRate sys Ψ₀ w₀ := hmax hmem
    have h3 : Real.log 2 * sumRate sys Ψ w ≤ Real.log 2 * sumRate sys Ψ₀ w₀ :=
      mul_le_mul_of_nonneg_left h2 hlog2.le
    linarith
  · rintro ⟨rho₀, varpi₀, hmem₀, hrho₀, hmax⟩
    refine ⟨hmem₀, fun ⟨Ψ, w⟩ hmem ↦ ?_⟩
    change sumRate sys Ψ w ≤ sumRate sys Ψ₀ w₀
    rcases (isGreatest_fpSumRate sys Ψ w).1 with ⟨⟨⟨rho, hρ⟩, varpi⟩, hopt⟩
    have h1 : fpSumRate sys Ψ w rho varpi ≤ fpSumRate sys Ψ₀ w₀ rho₀ varpi₀ :=
      hmax (a := ((Ψ, w), rho, varpi)) ⟨hmem, hρ⟩
    have h2 : fpSumRate sys Ψ₀ w₀ rho₀ varpi₀ ≤ Real.log 2 * sumRate sys Ψ₀ w₀ :=
      fpSumRate_le_log_two_mul_sumRate sys Ψ₀ w₀ (fun k ↦ by linarith [hrho₀ k]) varpi₀
    dsimp only at hopt
    have h3 : Real.log 2 * sumRate sys Ψ w ≤ Real.log 2 * sumRate sys Ψ₀ w₀ := by linarith
    exact (mul_le_mul_iff_right₀ hlog2).mp h3

/-- Diagonal active RIS **Lemma 5** (`(P_o) ↔ (P_1)`): equivalence between feasible maximization
of `sumRate` over diagonal reflection matrices `Ψ.IsDiag` (equivalently
`activeReflectionMatrix p θ` with `0 ≤ p` via `isDiag_iff_exists_activeReflectionMatrix`) and
joint maximization of `fpSumRate` over diagonal feasible `(Ψ, w)`, `ρ ≥ 0`, and `ϖ`. -/
theorem isMaxOn_sumRate_iff_isMaxOn_fpSumRate_diag (sys : ActiveRISSystem)
    {Ψ₀ : Matrix (Fin sys.N) (Fin sys.N) ℂ} {w₀ : Fin sys.K → Fin sys.M → ℂ} :
    ((IsFeasible sys Ψ₀ w₀ ∧ Ψ₀.IsDiag) ∧
      IsMaxOn (fun p : Matrix (Fin sys.N) (Fin sys.N) ℂ × (Fin sys.K → Fin sys.M → ℂ) ↦
          sumRate sys p.1 p.2)
        {p | IsFeasible sys p.1 p.2 ∧ p.1.IsDiag} (Ψ₀, w₀)) ↔
      ∃ (rho₀ : Fin sys.K → ℝ) (varpi₀ : Fin sys.K → ℂ),
        (IsFeasible sys Ψ₀ w₀ ∧ Ψ₀.IsDiag) ∧
        (∀ k, 0 ≤ rho₀ k) ∧
        IsMaxOn
          (fun q : (Matrix (Fin sys.N) (Fin sys.N) ℂ × (Fin sys.K → Fin sys.M → ℂ)) ×
              (Fin sys.K → ℝ) × (Fin sys.K → ℂ) ↦
            fpSumRate sys q.1.1 q.1.2 q.2.1 q.2.2)
          {q | (IsFeasible sys q.1.1 q.1.2 ∧ q.1.1.IsDiag) ∧ ∀ k, 0 ≤ q.2.1 k}
          ((Ψ₀, w₀), rho₀, varpi₀) :=
  isMaxOn_sumRate_iff_isMaxOn_fpSumRate_on sys {p | IsFeasible sys p.1 p.2 ∧ p.1.IsDiag}

/-- Vectorized diagonal active RIS **Lemma 5** matching `(P_3)` and `Alg1Trajectory`: equivalence
over `{ (ψ, w) | IsFeasible sys (diag(ψᴴ)) w }` between maximizing `sumRate` and jointly
maximizing `fpSumRate` over `(ψ, w)`, `ρ ≥ 0`, and `ϖ`. -/
theorem isMaxOn_sumRate_iff_isMaxOn_fpSumRate_diagVec (sys : ActiveRISSystem)
    {psi₀ : Fin sys.N → ℂ} {w₀ : Fin sys.K → Fin sys.M → ℂ} :
    (IsFeasible sys (Matrix.diagonal (star psi₀)) w₀ ∧
      IsMaxOn (fun p : (Fin sys.N → ℂ) × (Fin sys.K → Fin sys.M → ℂ) ↦
          sumRate sys (Matrix.diagonal (star p.1)) p.2)
        {p | IsFeasible sys (Matrix.diagonal (star p.1)) p.2} (psi₀, w₀)) ↔
      ∃ (rho₀ : Fin sys.K → ℝ) (varpi₀ : Fin sys.K → ℂ),
        IsFeasible sys (Matrix.diagonal (star psi₀)) w₀ ∧
        (∀ k, 0 ≤ rho₀ k) ∧
        IsMaxOn
          (fun q : ((Fin sys.N → ℂ) × (Fin sys.K → Fin sys.M → ℂ)) ×
              (Fin sys.K → ℝ) × (Fin sys.K → ℂ) ↦
            fpSumRate sys (Matrix.diagonal (star q.1.1)) q.1.2 q.2.1 q.2.2)
          {q | IsFeasible sys (Matrix.diagonal (star q.1.1)) q.1.2 ∧ ∀ k, 0 ≤ q.2.1 k}
          ((psi₀, w₀), rho₀, varpi₀) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  constructor
  · rintro ⟨hfeas₀, hmax⟩
    rcases (isGreatest_fpSumRate sys (Matrix.diagonal (star psi₀)) w₀).1 with
      ⟨⟨⟨rho₀, hrho₀⟩, varpi₀⟩, hopt⟩
    refine ⟨rho₀, varpi₀, hfeas₀, hrho₀, ?_⟩
    rintro ⟨⟨psi, w⟩, rho, varpi⟩ ⟨hfeas, hρ⟩
    change fpSumRate sys (Matrix.diagonal (star psi)) w rho varpi ≤
      fpSumRate sys (Matrix.diagonal (star psi₀)) w₀ rho₀ varpi₀
    dsimp only at hopt
    have h1 : fpSumRate sys (Matrix.diagonal (star psi)) w rho varpi ≤
        Real.log 2 * sumRate sys (Matrix.diagonal (star psi)) w :=
      fpSumRate_le_log_two_mul_sumRate sys _ w (fun k ↦ by linarith [hρ k]) varpi
    have h2 : sumRate sys (Matrix.diagonal (star psi)) w ≤
        sumRate sys (Matrix.diagonal (star psi₀)) w₀ := hmax hfeas
    have h3 : Real.log 2 * sumRate sys (Matrix.diagonal (star psi)) w ≤
        Real.log 2 * sumRate sys (Matrix.diagonal (star psi₀)) w₀ :=
      mul_le_mul_of_nonneg_left h2 hlog2.le
    linarith
  · rintro ⟨rho₀, varpi₀, hfeas₀, hrho₀, hmax⟩
    refine ⟨hfeas₀, fun ⟨psi, w⟩ hfeas ↦ ?_⟩
    change sumRate sys (Matrix.diagonal (star psi)) w ≤
      sumRate sys (Matrix.diagonal (star psi₀)) w₀
    rcases (isGreatest_fpSumRate sys (Matrix.diagonal (star psi)) w).1 with
      ⟨⟨⟨rho, hρ⟩, varpi⟩, hopt⟩
    have h1 : fpSumRate sys (Matrix.diagonal (star psi)) w rho varpi ≤
        fpSumRate sys (Matrix.diagonal (star psi₀)) w₀ rho₀ varpi₀ :=
      hmax (a := ((psi, w), rho, varpi)) ⟨hfeas, hρ⟩
    have h2 : fpSumRate sys (Matrix.diagonal (star psi₀)) w₀ rho₀ varpi₀ ≤
        Real.log 2 * sumRate sys (Matrix.diagonal (star psi₀)) w₀ :=
      fpSumRate_le_log_two_mul_sumRate sys _ w₀ (fun k ↦ by linarith [hrho₀ k]) varpi₀
    dsimp only at hopt
    have h3 : Real.log 2 * sumRate sys (Matrix.diagonal (star psi)) w ≤
        Real.log 2 * sumRate sys (Matrix.diagonal (star psi₀)) w₀ := by linarith
    exact (mul_le_mul_iff_right₀ hlog2).mp h3

/-- Full-budget-domain equivalence between maximizing `sumRate` on `{ (Ψ, w) | IsFeasible sys Ψ w }`
and jointly maximizing `fpSumRate` over `IsFeasible × (∀ k, 0 ≤ rho k) × univ` (covering general
non-diagonal steady-state matrices `(I_N - Φ H)⁻¹ Φ` in Section V; see
`isMaxOn_sumRate_iff_isMaxOn_fpSumRate_diag` and `isMaxOn_sumRate_iff_isMaxOn_fpSumRate_diagVec`
for the diagonal active RIS domain of `(P_o)` and `(P_3)`). -/
theorem isMaxOn_sumRate_iff_isMaxOn_fpSumRate (sys : ActiveRISSystem)
    {Ψ₀ : Matrix (Fin sys.N) (Fin sys.N) ℂ} {w₀ : Fin sys.K → Fin sys.M → ℂ} :
    (IsFeasible sys Ψ₀ w₀ ∧
      IsMaxOn (fun p : Matrix (Fin sys.N) (Fin sys.N) ℂ × (Fin sys.K → Fin sys.M → ℂ) ↦
          sumRate sys p.1 p.2)
        {p | IsFeasible sys p.1 p.2} (Ψ₀, w₀)) ↔
      ∃ (rho₀ : Fin sys.K → ℝ) (varpi₀ : Fin sys.K → ℂ),
        IsFeasible sys Ψ₀ w₀ ∧
        (∀ k, 0 ≤ rho₀ k) ∧
        IsMaxOn
          (fun q : (Matrix (Fin sys.N) (Fin sys.N) ℂ × (Fin sys.K → Fin sys.M → ℂ)) ×
              (Fin sys.K → ℝ) × (Fin sys.K → ℂ) ↦
            fpSumRate sys q.1.1 q.1.2 q.2.1 q.2.2)
          {q | IsFeasible sys q.1.1 q.1.2 ∧ ∀ k, 0 ≤ q.2.1 k}
          ((Ψ₀, w₀), rho₀, varpi₀) :=
  isMaxOn_sumRate_iff_isMaxOn_fpSumRate_on sys {p | IsFeasible sys p.1 p.2}

/-! ### 3. Algorithm 1 Step 1 (`ρ` update, Eq. (14)) and constrained repair -/

/-- Auxiliary real quantity `ξ_k = Re(ϖ_k^* h̄_k^H w_k)`. -/
def fpXi (sys : ActiveRISSystem) (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (w : Fin sys.K → Fin sys.M → ℂ) (varpi : Fin sys.K → ℂ) (k : Fin sys.K) : ℝ :=
  (star (varpi k) * (star (equivChannel sys Ψ k) ⬝ᵥ w k)).re

lemma fpXi_def (sys : ActiveRISSystem) :
    fpXi sys =
      fun Ψ w varpi k ↦ (star (varpi k) * (star (equivChannel sys Ψ k) ⬝ᵥ w k)).re := by rfl

@[simp] lemma fpXi_apply (sys : ActiveRISSystem) (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (w : Fin sys.K → Fin sys.M → ℂ) (varpi : Fin sys.K → ℂ) (k : Fin sys.K) :
    fpXi sys Ψ w varpi k = (star (varpi k) * (star (equivChannel sys Ψ k) ⬝ᵥ w k)).re := by rfl

/-- Closed-form unconstrained `ρ_k` update formula `(ξ_k^2 + ξ_k √(ξ_k^2 + 4)) / 2`. -/
def rhoUpdatePaper (sys : ActiveRISSystem) (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (w : Fin sys.K → Fin sys.M → ℂ) (varpi : Fin sys.K → ℂ) (k : Fin sys.K) : ℝ :=
  (fpXi sys Ψ w varpi k ^ 2 +
    fpXi sys Ψ w varpi k * Real.sqrt (fpXi sys Ψ w varpi k ^ 2 + 4)) / 2

lemma rhoUpdatePaper_def (sys : ActiveRISSystem) :
    rhoUpdatePaper sys =
      fun Ψ w varpi k ↦
        (fpXi sys Ψ w varpi k ^ 2 +
          fpXi sys Ψ w varpi k * Real.sqrt (fpXi sys Ψ w varpi k ^ 2 + 4)) / 2 := by rfl

@[simp] lemma rhoUpdatePaper_apply (sys : ActiveRISSystem) (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (w : Fin sys.K → Fin sys.M → ℂ) (varpi : Fin sys.K → ℂ) (k : Fin sys.K) :
    rhoUpdatePaper sys Ψ w varpi k =
      (fpXi sys Ψ w varpi k ^ 2 +
        fpXi sys Ψ w varpi k * Real.sqrt (fpXi sys Ψ w varpi k ^ 2 + 4)) / 2 := by rfl

/-- Sharp constrained `ρ_k` maximizer `max 0 ((ξ_k^2 + ξ_k √(ξ_k^2 + 4)) / 2)` over `ℝ≥0`. -/
def rhoUpdateSharp (sys : ActiveRISSystem) (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (w : Fin sys.K → Fin sys.M → ℂ) (varpi : Fin sys.K → ℂ) (k : Fin sys.K) : ℝ :=
  Optimization.lagrangianDualRhoOpt (fpXi sys Ψ w varpi k)

lemma rhoUpdateSharp_def (sys : ActiveRISSystem) :
    rhoUpdateSharp sys =
      fun Ψ w varpi k ↦ Optimization.lagrangianDualRhoOpt (fpXi sys Ψ w varpi k) := by rfl

@[simp] lemma rhoUpdateSharp_apply (sys : ActiveRISSystem) (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (w : Fin sys.K → Fin sys.M → ℂ) (varpi : Fin sys.K → ℂ) (k : Fin sys.K) :
    rhoUpdateSharp sys Ψ w varpi k = Optimization.lagrangianDualRhoOpt (fpXi sys Ψ w varpi k) := by
  rfl

/-- `rhoUpdateSharp` always satisfies the nonnegativity constraint `0 ≤ ρ_k`. -/
lemma rhoUpdateSharp_nonneg (sys : ActiveRISSystem) (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (w : Fin sys.K → Fin sys.M → ℂ) (varpi : Fin sys.K → ℂ) (k : Fin sys.K) :
    0 ≤ rhoUpdateSharp sys Ψ w varpi k :=
  Optimization.lagrangianDualRhoOpt_nonneg _

/-- Whenever `0 ≤ fpXi sys Ψ w varpi k` for all `k`, `rhoUpdateSharp` agrees with
`rhoUpdatePaper`. -/
theorem rhoUpdateSharp_eq_paper_of_nonneg (sys : ActiveRISSystem)
    (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ) (w : Fin sys.K → Fin sys.M → ℂ)
    (varpi : Fin sys.K → ℂ) (hξ : ∀ k, 0 ≤ fpXi sys Ψ w varpi k) :
    rhoUpdateSharp sys Ψ w varpi = rhoUpdatePaper sys Ψ w varpi := by
  funext k
  rw [rhoUpdateSharp_apply, Optimization.lagrangianDualRhoOpt_of_nonneg (hξ k),
    rhoUpdatePaper_apply]

/-- Global optimality of `rhoUpdateSharp` for `rho ↦ fpSumRate sys Ψ w rho varpi` over
`{rho | ∀ k, 0 ≤ rho k}` for arbitrary `(Ψ, w, varpi)`. -/
theorem isMaxOn_Ici_fpSumRate_rho (sys : ActiveRISSystem)
    (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ) (w : Fin sys.K → Fin sys.M → ℂ)
    (varpi : Fin sys.K → ℂ) :
    IsMaxOn (fun rho ↦ fpSumRate sys Ψ w rho varpi) {rho | ∀ k, 0 ≤ rho k}
      (rhoUpdateSharp sys Ψ w varpi) := by
  intro rho hrho
  change fpSumRate sys Ψ w rho varpi ≤ fpSumRate sys Ψ w (rhoUpdateSharp sys Ψ w varpi) varpi
  rw [fpSumRate_eq_sum_fpSumRateTerm, fpSumRate_eq_sum_fpSumRateTerm]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  simp only [Optimization.fpSumRateTerm_apply]
  have haux := Optimization.isMaxOn_Ici_lagrangianDualAux (fpXi sys Ψ w varpi k)
  have hk :
      Real.log (1 + rho k) - rho k + 2 * Real.sqrt (1 + rho k) * fpXi sys Ψ w varpi k ≤
        Real.log (1 + rhoUpdateSharp sys Ψ w varpi k) - rhoUpdateSharp sys Ψ w varpi k +
          2 * Real.sqrt (1 + rhoUpdateSharp sys Ψ w varpi k) * fpXi sys Ψ w varpi k :=
    haux (Set.mem_Ici.mpr (hrho k))
  rw [fpXi_apply] at hk
  linarith

/-- Concrete non-degenerate `ActiveRISSystem` (`M = N = K = 2`, linearly independent channels,
feasible `(Ψ, w)`) demonstrating negative `rhoUpdatePaper` when `ξ_k < 0`: for `ϖ = -1`,
`ξ_k = -1 < 0`, so `rhoUpdatePaper` gives `(1 - √5) / 2 < 0`, violating `0 ≤ ρ_k`, whereas
`rhoUpdateSharp ... k = 0` maximizes `fpSumRate` over `ρ ≥ 0`. -/
theorem exists_rhoUpdatePaper_neg_counterexample :
    ∃ (sys : ActiveRISSystem) (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ)
      (w : Fin sys.K → Fin sys.M → ℂ) (varpi : Fin sys.K → ℂ) (k : Fin sys.K),
      sys.M = 2 ∧ sys.N = 2 ∧ sys.K = 2 ∧ k.1 = 0 ∧
      IsFeasible sys Ψ w ∧ Ψ.IsDiag ∧
      fpXi sys Ψ w varpi k = -1 ∧
      rhoUpdatePaper sys Ψ w varpi k = (1 - Real.sqrt 5) / 2 ∧
      rhoUpdatePaper sys Ψ w varpi k < 0 ∧
      rhoUpdateSharp sys Ψ w varpi k = 0 ∧
      IsMaxOn (fun rho ↦ fpSumRate sys Ψ w rho varpi) {rho | ∀ j, 0 ≤ rho j}
        (rhoUpdateSharp sys Ψ w varpi) := by
  let sys : ActiveRISSystem :=
    { M := 2
      N := 2
      K := 2
      G := 1
      h := fun k m ↦ if k = m then 1 else 0
      f := fun k m ↦ if k = m then 1 else 0
      σsq := 1
      σvsq := 1
      pBsMax := 1
      pAMax := 4
      hσsq := one_pos
      hσvsq := one_pos
      hP_bs := one_pos
      hP_a := by norm_num }
  let Ψ : Matrix (Fin 2) (Fin 2) ℂ := 1
  let w : Fin 2 → Fin 2 → ℂ := fun k m ↦ if k = m then 1 / 2 else 0
  let varpi : Fin 2 → ℂ := fun _ ↦ -1
  have hfeas : IsFeasible sys Ψ w := by
    rw [isFeasible_iff]
    refine ⟨?_, ?_⟩
    · simp [sys, w, bsPower_apply, vecNormSq_apply, Fin.sum_univ_two]
      norm_num
    · simp [sys, Ψ, w, risPower_apply, frobNormSq_apply, vecNormSq_apply, Fin.sum_univ_two]
      norm_num
  have hxi : fpXi sys Ψ w varpi 0 = -1 := by
    simp [sys, Ψ, w, varpi, fpXi_apply, equivChannel_apply, dotProduct]
    norm_num
  have hpaper : rhoUpdatePaper sys Ψ w varpi 0 = (1 - Real.sqrt 5) / 2 := by
    rw [rhoUpdatePaper_apply, hxi]
    norm_num
    ring
  have hneg : rhoUpdatePaper sys Ψ w varpi 0 < 0 := by
    rw [hpaper]
    have hlt : (1 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  have hsharp : rhoUpdateSharp sys Ψ w varpi 0 = 0 := by
    rw [rhoUpdateSharp_apply, hxi]
    exact Optimization.lagrangianDualRhoOpt_of_nonpos (by norm_num)
  exact ⟨sys, Ψ, w, varpi, 0, rfl, rfl, rfl, rfl, hfeas, Matrix.isDiag_one, hxi, hpaper, hneg,
    hsharp, isMaxOn_Ici_fpSumRate_rho sys Ψ w varpi⟩

/-! ### 4. Algorithm 1 Step 2 (`ϖ` update, Eq. (15)) -/

/-- Optimal `ϖ_k` update for fixed `(w, Ψ, ρ)`. -/
def varpiUpdate (sys : ActiveRISSystem) (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (w : Fin sys.K → Fin sys.M → ℂ) (rho : Fin sys.K → ℝ) (k : Fin sys.K) : ℂ :=
  ((Real.sqrt (1 + rho k) : ℂ) * (star (equivChannel sys Ψ k) ⬝ᵥ w k)) /
    ((∑ j, ‖star (equivChannel sys Ψ k) ⬝ᵥ w j‖ ^ 2 +
      vecNormSq (Ψᴴ *ᵥ sys.f k) * sys.σvsq + sys.σsq : ℝ) : ℂ)

lemma varpiUpdate_def (sys : ActiveRISSystem) :
    varpiUpdate sys =
      fun Ψ w rho k ↦
        ((Real.sqrt (1 + rho k) : ℂ) * (star (equivChannel sys Ψ k) ⬝ᵥ w k)) /
          ((∑ j, ‖star (equivChannel sys Ψ k) ⬝ᵥ w j‖ ^ 2 +
            vecNormSq (Ψᴴ *ᵥ sys.f k) * sys.σvsq + sys.σsq : ℝ) : ℂ) := by rfl

@[simp] lemma varpiUpdate_apply (sys : ActiveRISSystem) (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (w : Fin sys.K → Fin sys.M → ℂ) (rho : Fin sys.K → ℝ) (k : Fin sys.K) :
    varpiUpdate sys Ψ w rho k =
      ((Real.sqrt (1 + rho k) : ℂ) * (star (equivChannel sys Ψ k) ⬝ᵥ w k)) /
        ((∑ j, ‖star (equivChannel sys Ψ k) ⬝ᵥ w j‖ ^ 2 +
          vecNormSq (Ψᴴ *ᵥ sys.f k) * sys.σvsq + sys.σsq : ℝ) : ℂ) := by rfl

private lemma fpSumRateTerm_le_varpiUpdate (sys : ActiveRISSystem)
    (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ) (w : Fin sys.K → Fin sys.M → ℂ)
    (rho : Fin sys.K → ℝ) (k : Fin sys.K) (y : ℂ) :
    Optimization.fpSumRateTerm (star (equivChannel sys Ψ k) ⬝ᵥ w k)
        (userInterferencePlusNoise sys Ψ w k) (rho k) y ≤
      Optimization.fpSumRateTerm (star (equivChannel sys Ψ k) ⬝ᵥ w k)
        (userInterferencePlusNoise sys Ψ w k) (rho k) (varpiUpdate sys Ψ w rho k) := by
  have hb : 0 < ‖star (equivChannel sys Ψ k) ⬝ᵥ w k‖ ^ 2 +
      userInterferencePlusNoise sys Ψ w k := by
    have h1 := userInterferencePlusNoise_pos sys Ψ w k
    have h2 : 0 ≤ ‖star (equivChannel sys Ψ k) ⬝ᵥ w k‖ ^ 2 := sq_nonneg _
    linarith
  rw [Optimization.fpSumRateTerm_eq_complexQuadraticTransformTerm,
    Optimization.fpSumRateTerm_eq_complexQuadraticTransformTerm]
  have hopt : varpiUpdate sys Ψ w rho k =
      ((Real.sqrt (1 + rho k) : ℂ) * (star (equivChannel sys Ψ k) ⬝ᵥ w k)) /
        ((‖star (equivChannel sys Ψ k) ⬝ᵥ w k‖ ^ 2 +
          userInterferencePlusNoise sys Ψ w k : ℝ) : ℂ) := by
    rw [varpiUpdate_apply, norm_sq_add_userInterferencePlusNoise]
  rw [hopt, Optimization.complexQuadraticTransformTerm_opt _ hb.ne']
  have hle := Optimization.complexQuadraticTransformTerm_le
    ((Real.sqrt (1 + rho k) : ℂ) * (star (equivChannel sys Ψ k) ⬝ᵥ w k)) hb y
  linarith

/-- Global optimality of `varpiUpdate` over `Fin sys.K → ℂ` for fixed `(Ψ, w, rho)`. -/
theorem isMax_fpSumRate_varpi (sys : ActiveRISSystem)
    (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ) (w : Fin sys.K → Fin sys.M → ℂ)
    (rho : Fin sys.K → ℝ) :
    IsMaxOn (fun varpi ↦ fpSumRate sys Ψ w rho varpi) Set.univ
      (varpiUpdate sys Ψ w rho) := by
  intro varpi _
  change fpSumRate sys Ψ w rho varpi ≤ fpSumRate sys Ψ w rho (varpiUpdate sys Ψ w rho)
  rw [fpSumRate_eq_sum_fpSumRateTerm, fpSumRate_eq_sum_fpSumRateTerm]
  exact Finset.sum_le_sum fun k _ ↦ fpSumRateTerm_le_varpiUpdate sys Ψ w rho k (varpi k)

/-- Uniqueness of the optimal `varpiUpdate` over `Fin sys.K → ℂ`. -/
theorem fpSumRate_varpiUpdate_eq_iff (sys : ActiveRISSystem)
    (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ) (w : Fin sys.K → Fin sys.M → ℂ)
    (rho : Fin sys.K → ℝ) (varpi : Fin sys.K → ℂ) :
    fpSumRate sys Ψ w rho varpi = fpSumRate sys Ψ w rho (varpiUpdate sys Ψ w rho) ↔
      varpi = varpiUpdate sys Ψ w rho := by
  rw [fpSumRate_eq_sum_fpSumRateTerm, fpSumRate_eq_sum_fpSumRateTerm]
  have hle : ∀ k ∈ (Finset.univ : Finset (Fin sys.K)),
      Optimization.fpSumRateTerm (star (equivChannel sys Ψ k) ⬝ᵥ w k)
          (userInterferencePlusNoise sys Ψ w k) (rho k) (varpi k) ≤
        Optimization.fpSumRateTerm (star (equivChannel sys Ψ k) ⬝ᵥ w k)
          (userInterferencePlusNoise sys Ψ w k) (rho k) (varpiUpdate sys Ψ w rho k) :=
    fun k _ ↦ fpSumRateTerm_le_varpiUpdate sys Ψ w rho k (varpi k)
  rw [Finset.sum_eq_sum_iff_of_le hle, funext_iff]
  refine forall_congr' fun k ↦ ?_
  have hb : 0 < ‖star (equivChannel sys Ψ k) ⬝ᵥ w k‖ ^ 2 +
      userInterferencePlusNoise sys Ψ w k := by
    have h1 := userInterferencePlusNoise_pos sys Ψ w k
    have h2 : 0 ≤ ‖star (equivChannel sys Ψ k) ⬝ᵥ w k‖ ^ 2 := sq_nonneg _
    linarith
  have hopt : varpiUpdate sys Ψ w rho k =
      ((Real.sqrt (1 + rho k) : ℂ) * (star (equivChannel sys Ψ k) ⬝ᵥ w k)) /
        ((‖star (equivChannel sys Ψ k) ⬝ᵥ w k‖ ^ 2 +
          userInterferencePlusNoise sys Ψ w k : ℝ) : ℂ) := by
    rw [varpiUpdate_apply, norm_sq_add_userInterferencePlusNoise]
  constructor
  · intro heq
    have h0 := heq (Finset.mem_univ k)
    rw [Optimization.fpSumRateTerm_eq_complexQuadraticTransformTerm,
      Optimization.fpSumRateTerm_eq_complexQuadraticTransformTerm,
      hopt, Optimization.complexQuadraticTransformTerm_opt _ hb.ne'] at h0
    have hqt : Optimization.complexQuadraticTransformTerm
        ((Real.sqrt (1 + rho k) : ℂ) * (star (equivChannel sys Ψ k) ⬝ᵥ w k))
        (‖star (equivChannel sys Ψ k) ⬝ᵥ w k‖ ^ 2 + userInterferencePlusNoise sys Ψ w k)
        (varpi k) =
        ‖(Real.sqrt (1 + rho k) : ℂ) * (star (equivChannel sys Ψ k) ⬝ᵥ w k)‖ ^ 2 /
          (‖star (equivChannel sys Ψ k) ⬝ᵥ w k‖ ^ 2 +
            userInterferencePlusNoise sys Ψ w k) := by linarith
    rw [Optimization.complexQuadraticTransformTerm_eq_iff _ hb] at hqt
    exact hqt.trans hopt.symm
  · intro heq _
    rw [heq]

/-- After updating `ϖ` via `varpiUpdate`, `fpXi` is always nonnegative (`0 ≤ fpXi`), so
subsequent `ρ` updates by `rhoUpdatePaper` coincide with `rhoUpdateSharp`. -/
theorem fpXi_varpiUpdate_nonneg (sys : ActiveRISSystem)
    (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ) (w : Fin sys.K → Fin sys.M → ℂ)
    (rho : Fin sys.K → ℝ) (k : Fin sys.K) :
    0 ≤ fpXi sys Ψ w (varpiUpdate sys Ψ w rho) k := by
  rw [fpXi_apply, varpiUpdate_apply, ← norm_sq_add_userInterferencePlusNoise]
  set a : ℂ := star (equivChannel sys Ψ k) ⬝ᵥ w k
  set s : ℝ := Real.sqrt (1 + rho k)
  set D : ℝ := ‖a‖ ^ 2 + userInterferencePlusNoise sys Ψ w k
  have hD : 0 < D := by
    dsimp [D]
    linarith [userInterferencePlusNoise_pos sys Ψ w k, sq_nonneg ‖a‖]
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hstar : star (((s : ℂ) * a) / (D : ℂ)) = ((s : ℂ) * star a) / (D : ℂ) := by simp
  have hmul : star (((s : ℂ) * a) / (D : ℂ)) * a = ((s / D : ℝ) : ℂ) * (star a * a) := by
    rw [hstar]
    push_cast
    ring
  rw [hmul, Complex.re_ofReal_mul]
  have hstara : (star a * a).re = ‖a‖ ^ 2 := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hstara]
  positivity

end Papers.arxiv_2103_15154
