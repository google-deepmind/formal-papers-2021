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

public import Papers.arxiv_2103_15154.SelfInterferenceModel
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Topology.Instances.Matrix

/-!
# Active RIS Power Scaling under Self-Interference (Eq. (32))

Formalizes the power-scaling analysis `Φ^{opt} = τ Φ` (`τ > 0`) in Section V-C:
1. scaled steady-state reflect power `siPowerTau`, vanishing at `τ = 0`, nonnegativity, quadratic
   scaling at `H = 0`, and continuity away from singular `I_N - τ Φ H`;
2. unconditional `C₂` feasibility `P_A(τ) ≤ P_A^max` for sufficiently small `τ > 0`
   (`exists_tau_pos_risPower_le`);
3. exact saturation `P_A(τ) = P_A^max` via the intermediate value theorem under upper reachability
   (`exists_tau_pos_risPower_eq_of_ge`) and when `H = 0, Φ ≠ 0`
   (`exists_tau_pos_risPower_eq_of_zero_si`);
4. non-degenerate `M = N = K = 2` counterexample (`exists_siPowerTau_lt_max_all_pos`) showing
   `P_A(τ) = P_A^max` need not have any solution `τ > 0` under passive negative self-interference.

## Main declarations

* `siPowerTau`, `siPowerTau_zero`, `siPowerTau_nonneg`, `siPowerTau_zero_si`,
  `continuousAt_siPowerTau`
* `exists_tau_pos_risPower_le`, `exists_tau_pos_risPower_eq_of_ge`,
  `exists_tau_pos_risPower_eq_of_zero_si`, `exists_siPowerTau_lt_max_all_pos`

## Source correspondence

Corresponds to `ActiveRIS-double.tex` (`arXiv:2103.15154v8`):
* Section V-C: power scaling factor `τ` in Eq. (32) and concluding
  paragraph.

## Formalization Notes

* **Eq. (32) and Section V-C concluding claim**: under self-interference `H`, the scaled
  steady-state power `P_A(τ)` need not attain `P_A^max` for any `τ > 0`, even when
  `I_N - τ Φ H` is invertible for all `τ > 0` (`exists_siPowerTau_lt_max_all_pos`). Power
  constraint `(C_2)` (`P_A(τ) ≤ P_A^max`) holds unconditionally for sufficiently small `τ > 0`
  (`exists_tau_pos_risPower_le`), while exact saturation `P_A(τ) = P_A^max` holds under upper
  reachability (`exists_tau_pos_risPower_eq_of_ge`, and for `H = 0, Φ ≠ 0` via
  `exists_tau_pos_risPower_eq_of_zero_si`).
-/

public section

noncomputable section

open scoped ComplexOrder Matrix

namespace Papers.arxiv_2103_15154

/-- Active RIS reflect power `P_A(τ)` under precoding matrix scaling `Φ^{opt} = τ Φ` and
self-interference `H`. -/
def siPowerTau (sys : ActiveRISSystem) (Φ H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (w : Fin sys.K → Fin sys.M → ℂ) (τ : ℝ) : ℝ :=
  risPower sys (siEquivPrecoding (τ • Φ) H) w

lemma siPowerTau_def (sys : ActiveRISSystem) :
    siPowerTau sys = fun Φ H w τ ↦ risPower sys (siEquivPrecoding (τ • Φ) H) w := by rfl

@[simp] lemma siPowerTau_apply (sys : ActiveRISSystem) (Φ H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (w : Fin sys.K → Fin sys.M → ℂ) (τ : ℝ) :
    siPowerTau sys Φ H w τ = risPower sys (siEquivPrecoding (τ • Φ) H) w := by rfl

/-- At `τ = 0`, the scaled active RIS reflect power vanishes: `P_A(0) = 0`. -/
theorem siPowerTau_zero (sys : ActiveRISSystem) (Φ H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (w : Fin sys.K → Fin sys.M → ℂ) :
    siPowerTau sys Φ H w 0 = 0 := by
  simp [siPowerTau_apply, siEquivPrecoding_apply, risPower_apply, vecNormSq_apply,
    frobNormSq_apply]

/-- Nonnegativity of `siPowerTau`. -/
theorem siPowerTau_nonneg (sys : ActiveRISSystem) (Φ H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (w : Fin sys.K → Fin sys.M → ℂ) (τ : ℝ) :
    0 ≤ siPowerTau sys Φ H w τ := by
  rw [siPowerTau_apply, risPower_apply]
  exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ vecNormSq_nonneg _)
    (mul_nonneg (frobNormSq_nonneg _) sys.hσvsq.le)

/-- Under zero self-interference (`H = 0`), `P_A(τ)` scales quadratically as `τ^2 * P_A(Φ)`. -/
theorem siPowerTau_zero_si (sys : ActiveRISSystem) (Φ : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (w : Fin sys.K → Fin sys.M → ℂ) (τ : ℝ) :
    siPowerTau sys Φ 0 w τ = τ ^ 2 * risPower sys Φ w := by
  rw [siPowerTau_apply, siEquivPrecoding_zero, risPower_apply, risPower_apply]
  have hvec (k : Fin sys.K) :
      vecNormSq ((τ • Φ) *ᵥ (sys.G *ᵥ w k)) = τ ^ 2 * vecNormSq (Φ *ᵥ (sys.G *ᵥ w k)) := by
    simp only [vecNormSq_apply, Matrix.smul_mulVec, Pi.smul_apply, Complex.real_smul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]
  have hfrob : frobNormSq (τ • Φ) = τ ^ 2 * frobNormSq Φ := by
    simp only [frobNormSq_apply, Matrix.smul_apply, Complex.real_smul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]
  simp_rw [hvec, hfrob, ← Finset.mul_sum]
  ring

private lemma continuous_matrix_entry {N : ℕ} (i j : Fin N) :
    Continuous (fun Ψ : Matrix (Fin N) (Fin N) ℂ ↦ Ψ i j) :=
  (continuous_apply j).comp (continuous_apply i)

private lemma continuous_risPower (sys : ActiveRISSystem) (w : Fin sys.K → Fin sys.M → ℂ) :
    Continuous (fun Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ ↦ risPower sys Ψ w) := by
  simp only [risPower_def, vecNormSq_def, frobNormSq_def]
  refine Continuous.add (continuous_finsetSum _ fun k _ ↦
    continuous_finsetSum _ fun i _ ↦ ?_) (Continuous.mul (continuous_finsetSum _ fun i _ ↦
      continuous_finsetSum _ fun j _ ↦ ?_) continuous_const)
  · have hm : Continuous (fun Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ ↦
        (Ψ *ᵥ (sys.G *ᵥ w k)) i) := by
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finsetSum _ fun j _ ↦
        (continuous_matrix_entry i j).mul continuous_const
    exact (hm.norm).pow 2
  · exact ((continuous_matrix_entry i j).norm).pow 2

private lemma continuous_one_sub_smul_mul {N : ℕ} (Φ H : Matrix (Fin N) (Fin N) ℂ) :
    Continuous (fun τ : ℝ ↦ (1 : Matrix (Fin N) (Fin N) ℂ) - (τ • Φ) * H) := by
  refine continuous_matrix fun i j ↦ ?_
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Complex.real_smul]
  refine continuous_const.sub (continuous_finsetSum _ fun l _ ↦ ?_)
  exact (Complex.continuous_ofReal.mul continuous_const).mul continuous_const

/-- Continuity of `τ ↦ siPowerTau sys Φ H w τ` at any `τ` where `1 - (τ • Φ) * H` is invertible. -/
theorem continuousAt_siPowerTau (sys : ActiveRISSystem) (Φ H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (w : Fin sys.K → Fin sys.M → ℂ) {τ : ℝ} (hunit : IsUnit (1 - (τ • Φ) * H)) :
    ContinuousAt (siPowerTau sys Φ H w) τ := by
  have hdet : (1 - (τ • Φ) * H).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero
  have hinv : ContinuousAt (fun t : ℝ ↦ (1 - (t • Φ) * H)⁻¹) τ :=
    (continuous_one_sub_smul_mul Φ H).continuousAt.matrix_inv hdet
  have hsmul : ContinuousAt (fun t : ℝ ↦ t • Φ) τ :=
    (continuous_matrix fun i j ↦ Complex.continuous_ofReal.mul continuous_const).continuousAt
  have hprec : ContinuousAt (fun t : ℝ ↦ siEquivPrecoding (t • Φ) H) τ := by
    refine continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ ?_
    simp only [siEquivPrecoding_apply, Matrix.mul_apply]
    refine tendsto_finsetSum _ fun l _ ↦ ?_
    exact ((continuous_matrix_entry i l).continuousAt.comp hinv).mul
      ((continuous_matrix_entry l j).continuousAt.comp hsmul)
  exact (continuous_risPower sys w).continuousAt.comp hprec

/-- Unconditional `C₂` feasibility via scaling factor `τ > 0`: for any system `sys`, precoding
`Φ`, self-interference matrix `H`, and beamformer `w`, there exists `τ > 0` such that
`I_N - τ Φ H` is invertible and `P_A(τ) ≤ P_A^max`. -/
theorem exists_tau_pos_risPower_le (sys : ActiveRISSystem) (Φ H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (w : Fin sys.K → Fin sys.M → ℂ) :
    ∃ τ > 0, IsUnit (1 - (τ • Φ) * H) ∧ siPowerTau sys Φ H w τ ≤ sys.pAMax := by
  have hunit0 : IsUnit (1 - ((0 : ℝ) • Φ) * H) := by
    simp only [zero_smul, zero_mul, sub_zero]
    exact isUnit_one
  have hdet_cont : ContinuousAt (fun τ : ℝ ↦ (1 - (τ • Φ) * H).det) 0 :=
    (continuous_one_sub_smul_mul Φ H).matrix_det.continuousAt
  have hdet0 : (1 - ((0 : ℝ) • Φ) * H).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp hunit0).ne_zero
  have hev_det : ∀ᶠ τ in nhds (0 : ℝ), (1 - (τ • Φ) * H).det ≠ 0 :=
    hdet_cont.eventually_ne hdet0
  have hpow_cont : ContinuousAt (siPowerTau sys Φ H w) 0 :=
    continuousAt_siPowerTau sys Φ H w hunit0
  have hpow0 : siPowerTau sys Φ H w 0 < sys.pAMax := by
    rw [siPowerTau_zero]
    exact sys.hP_a
  have hev_pow : ∀ᶠ τ in nhds (0 : ℝ), siPowerTau sys Φ H w τ < sys.pAMax :=
    hpow_cont.eventually_lt continuousAt_const hpow0
  rcases Metric.eventually_nhds_iff.mp (hev_det.and hev_pow) with ⟨δ, hδ, hprop⟩
  refine ⟨δ / 2, half_pos hδ, ?_, ?_⟩
  · have hdist : dist (δ / 2) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
      linarith
    have hne := (hprop hdist).1
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hne)
  · have hdist : dist (δ / 2) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
      linarith
    exact (hprop hdist).2.le

/-- Intermediate value theorem for exact power saturation `P_A(τ) = P_A^max`: if `1 - τ Φ H` is
invertible on `[0, τ₁]` (`0 < τ₁`) and `P_A^max ≤ P_A(τ₁)`, then there exists `τ > 0` with
`IsUnit (1 - τ Φ H)` and `P_A(τ) = P_A^max`. -/
theorem exists_tau_pos_risPower_eq_of_ge (sys : ActiveRISSystem)
    (Φ H : Matrix (Fin sys.N) (Fin sys.N) ℂ) (w : Fin sys.K → Fin sys.M → ℂ)
    {τ₁ : ℝ} (hτ₁ : 0 < τ₁) (hunit : ∀ τ ∈ Set.Icc 0 τ₁, IsUnit (1 - (τ • Φ) * H))
    (hge : sys.pAMax ≤ siPowerTau sys Φ H w τ₁) :
    ∃ τ > 0, IsUnit (1 - (τ • Φ) * H) ∧ siPowerTau sys Φ H w τ = sys.pAMax := by
  have hcont : ContinuousOn (siPowerTau sys Φ H w) (Set.Icc 0 τ₁) := fun τ hτ ↦
    (continuousAt_siPowerTau sys Φ H w (hunit τ hτ)).continuousWithinAt
  have hmem : sys.pAMax ∈ Set.Icc (siPowerTau sys Φ H w 0) (siPowerTau sys Φ H w τ₁) := by
    rw [siPowerTau_zero]
    exact ⟨sys.hP_a.le, hge⟩
  rcases intermediate_value_Icc hτ₁.le hcont hmem with ⟨τ, hτ, heq⟩
  have hpos : 0 < τ := by
    rcases lt_or_eq_of_le hτ.1 with hlt | hzero
    · exact hlt
    · exfalso
      rw [← hzero, siPowerTau_zero] at heq
      linarith [sys.hP_a]
  exact ⟨τ, hpos, hunit τ hτ, heq⟩

/-- Exact power saturation `P_A(τ) = P_A^max` in the zero self-interference regime (`H = 0`)
whenever `Φ ≠ 0`. -/
theorem exists_tau_pos_risPower_eq_of_zero_si (sys : ActiveRISSystem)
    {Φ : Matrix (Fin sys.N) (Fin sys.N) ℂ} (hΦ : Φ ≠ 0) (w : Fin sys.K → Fin sys.M → ℂ) :
    ∃ τ > 0, siPowerTau sys Φ 0 w τ = sys.pAMax := by
  have hΦ_entry : ∃ i j : Fin sys.N, Φ i j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hΦ (Matrix.ext hall)
  rcases hΦ_entry with ⟨i₀, j₀, hij⟩
  have hfrob_pos : 0 < frobNormSq Φ := by
    rw [frobNormSq_apply]
    have hinner : 0 < ∑ j, ‖Φ i₀ j‖ ^ 2 := by
      have hterm : 0 < ‖Φ i₀ j₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hij)
      have hle : ‖Φ i₀ j₀‖ ^ 2 ≤ ∑ j, ‖Φ i₀ j‖ ^ 2 :=
        Finset.single_le_sum (f := fun j ↦ ‖Φ i₀ j‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j₀)
      linarith
    have hle : ∑ j, ‖Φ i₀ j‖ ^ 2 ≤ ∑ i, ∑ j, ‖Φ i j‖ ^ 2 :=
      Finset.single_le_sum (f := fun i ↦ ∑ j, ‖Φ i j‖ ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
    linarith
  have hpow_pos : 0 < risPower sys Φ w := by
    rw [risPower_apply]
    have h1 : 0 ≤ ∑ k, vecNormSq (Φ *ᵥ (sys.G *ᵥ w k)) :=
      Finset.sum_nonneg fun _ _ ↦ vecNormSq_nonneg _
    have h2 : 0 < frobNormSq Φ * sys.σvsq := mul_pos hfrob_pos sys.hσvsq
    linarith
  let τ₁ : ℝ := Real.sqrt (sys.pAMax / risPower sys Φ w) + 1
  have hτ₁ : 0 < τ₁ := by positivity
  have hunit : ∀ τ ∈ Set.Icc 0 τ₁,
      IsUnit (1 - (τ • Φ) * (0 : Matrix (Fin sys.N) (Fin sys.N) ℂ)) := by
    intro τ _
    simp [isUnit_one]
  have hge : sys.pAMax ≤ siPowerTau sys Φ 0 w τ₁ := by
    rw [siPowerTau_zero_si]
    have hsq_ge : sys.pAMax / risPower sys Φ w ≤ τ₁ ^ 2 := by
      have hsub : Real.sqrt (sys.pAMax / risPower sys Φ w) ≤ τ₁ := by
        dsimp [τ₁]
        linarith
      calc
        sys.pAMax / risPower sys Φ w
            = (Real.sqrt (sys.pAMax / risPower sys Φ w)) ^ 2 :=
              (Real.sq_sqrt (div_nonneg sys.hP_a.le hpow_pos.le)).symm
        _ ≤ τ₁ ^ 2 := by
              nlinarith [Real.sqrt_nonneg (sys.pAMax / risPower sys Φ w)]
    calc
      sys.pAMax = (sys.pAMax / risPower sys Φ w) * risPower sys Φ w := by
        field_simp
      _ ≤ τ₁ ^ 2 * risPower sys Φ w :=
        mul_le_mul_of_nonneg_right hsq_ge hpow_pos.le
  rcases exists_tau_pos_risPower_eq_of_ge sys Φ 0 w hτ₁ hunit hge with ⟨τ, hpos, _, heq⟩
  exact ⟨τ, hpos, heq⟩

/-- Saturation counterexample (`M = N = K = 2`, passive negative feedback `H = -(1/10) I_2`,
`Φ = I_2`, `G = I_2 ≠ 0`, `∀ k n, sys.f k n ≠ 0`, `σ_v^2 = 1`, `P_A^max = 500`): `w` satisfies `C₁`,
`1 - τ Φ H` is invertible for every `τ > 0`, yet `P_A(τ) < 400 < 500 = P_A^max` for all `τ > 0`.
Thus `P_A(τ) = P_A^max` has no solution without an upper reachability condition, whereas `C₂`
(`P_A(τ) ≤ P_A^max`) holds for all `τ > 0`. -/
theorem exists_siPowerTau_lt_max_all_pos :
    ∃ (sys : ActiveRISSystem) (Φ H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
      (w : Fin sys.K → Fin sys.M → ℂ),
      sys.M = 2 ∧ sys.N = 2 ∧ sys.K = 2 ∧
      bsPower sys w ≤ sys.pBsMax ∧ sys.G ≠ 0 ∧ (∀ k n, sys.f k n ≠ 0) ∧
      sys.σvsq = 1 ∧ sys.pAMax = 500 ∧ Φ = 1 ∧ H = -(1 / 10 : ℂ) • 1 ∧
      ∀ τ : ℝ, 0 < τ →
        IsUnit (1 - (τ • Φ) * H) ∧
        siPowerTau sys Φ H w τ < 400 ∧
        siPowerTau sys Φ H w τ < sys.pAMax := by
  let sys : ActiveRISSystem :=
    { M := 2
      N := 2
      K := 2
      G := 1
      h := fun k m ↦ if k = m then 1 else 0
      f := fun k m ↦ if k = 0 then 1 else if m = 0 then 1 else -1
      σsq := 1
      σvsq := 1
      pBsMax := 2
      pAMax := 500
      hσsq := one_pos
      hσvsq := one_pos
      hP_bs := by norm_num
      hP_a := by norm_num }
  let Φ : Matrix (Fin sys.N) (Fin sys.N) ℂ := 1
  let H : Matrix (Fin sys.N) (Fin sys.N) ℂ := -(1 / 10 : ℂ) • 1
  let w : Fin sys.K → Fin sys.M → ℂ := fun k m ↦ if k = m then 1 else 0
  have hbs : bsPower sys w ≤ sys.pBsMax := by
    simp [sys, w, bsPower_apply, vecNormSq_apply, Fin.sum_univ_two]
    norm_num
  have hG_ne : sys.G ≠ 0 := by
    intro h0
    have h00 := congrArg (fun M : Matrix (Fin sys.N) (Fin sys.M) ℂ ↦ M 0 0) h0
    simp [sys] at h00
  have hf_ne : ∀ k n, sys.f k n ≠ 0 := by
    intro k n
    fin_cases k <;> fin_cases n <;> simp [sys]
  refine ⟨sys, Φ, H, w, rfl, rfl, rfl, hbs, hG_ne, hf_ne, rfl, rfl, rfl, rfl, fun τ hτ ↦ ?_⟩
  have hden_pos : 0 < 1 + τ / 10 := by linarith
  have hτ_smul : τ • Φ = (τ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    simp only [Φ, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  have hmat : 1 - (τ • Φ) * H = ((1 + τ / 10 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) = (1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
      (one_smul _ _).symm
    change 1 - (τ • Φ) * (-(1 / 10 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      ((1 + τ / 10 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    rw [hτ_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    nth_rw 1 [h1]
    rw [← sub_smul, show ((1 : ℂ) - (τ : ℂ) * -(1 / 10 : ℂ)) = ((1 + τ / 10 : ℝ) : ℂ) from by
      push_cast; ring]
  have hinv_mat :
      (1 - (τ • Φ) * H)⁻¹ = ((1 + τ / 10 : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hmat]
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      ← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_cancel₀ hden_pos.ne',
      Complex.ofReal_one, one_smul]
  have hunit : IsUnit (1 - (τ • Φ) * H) := by
    refine (Matrix.isUnit_iff_isUnit_det _).mpr ?_
    rw [hmat]
    simp only [sys, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
    exact Ne.isUnit (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hden_pos.ne'))
  set c : ℝ := τ / (1 + τ / 10)
  have hprec : siEquivPrecoding (τ • Φ) H =
      (c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [siEquivPrecoding_apply, hinv_mat, hτ_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      show (1 + τ / 10)⁻¹ * τ = c from by dsimp [c]; ring]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hvec_smul (k : Fin sys.K) :
      ((c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ (sys.G *ᵥ w k) = (c : ℂ) • w k := by
    have hG : sys.G = (1 : Matrix (Fin 2) (Fin 2) ℂ) := rfl
    rw [hG, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hfrob :
      frobNormSq ((c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 2 * c ^ 2 := by
    rw [frobNormSq_apply, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [h01, h10]
    ring
  have hpow : siPowerTau sys Φ H w τ = 4 * c ^ 2 := by
    rw [siPowerTau_apply, hprec, risPower_apply]
    simp_rw [hvec_smul]
    change (∑ k : Fin 2, vecNormSq ((c : ℂ) • w k)) +
        frobNormSq ((c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * 1 = 4 * c ^ 2
    rw [hfrob, Fin.sum_univ_two, vecNormSq_apply, vecNormSq_apply, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp [w, h01, h10]
    ring
  have hratio_nonneg : 0 ≤ c := div_nonneg hτ.le hden_pos.le
  have hratio_lt : c < 10 := by
    dsimp [c]
    rw [div_lt_iff₀ hden_pos]
    linarith
  have hsq_lt : 4 * c ^ 2 < 400 := by
    have : c ^ 2 < 10 ^ 2 := by nlinarith
    linarith
  refine ⟨hunit, ?_, ?_⟩
  · rw [hpow]
    exact hsq_lt
  · rw [hpow]
    change 4 * c ^ 2 < 500
    linarith

end Papers.arxiv_2103_15154
