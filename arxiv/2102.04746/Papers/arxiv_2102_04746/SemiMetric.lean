module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mats K. Brun, Elyes Ahmed, Jan Martin
   Nordbotten, Nils Christian Stenseth, "Modeling the process of speciation using a multi-scale
   framework including error estimates", arXiv:2102.04746 (v2),
   https://arxiv.org/abs/2102.04746. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2102_04746.Example1Interaction

/-!
# Energy Dual-Norm Zero Locus and Nonlinear Error Semi-Metric

Formalizes Remark 3.6 (characterization of the dual-norm zero locus, identity of indiscernibles
under injectivity/strict monotonicity of $u \mapsto \Phi^k(u) u$, unconditional combined-error
identity of indiscernibles, and an explicit counterexample to the triangle inequality for
$\mathcal{J}^k$ on $\Omega = (0, 1)^3$) of Mats K. Brun, Elyes Ahmed, Jan Martin Nordbotten, and
Nils Christian Stenseth, *Modeling the process of speciation using a multi-scale framework including
error estimates* (`arXiv:2102.04746v2`), under standard Lean axioms.

## Main declarations

- `energyDualNorm_eq_zero_iff`, `energyDualNorm_finset_sum_le`: dual-norm zero-locus
  characterization and finite-sum triangle inequality.
- `errorSemiMetric_eq_zero_iff_phi_eq`, `errorSemiMetric_eq_zero_iff_of_injective`,
  `errorSemiMetric_eq_zero_iff_of_strictMono`, `sqrt_energyNorm_sq_add_errorSemiMetric_eq_zero_iff`,
  `exists_errorSemiMetric_triangle_violation_unitCube3D`: Remark 3.6 semi-metric properties and
  triangle-inequality counterexample on `unitCube3D`.

## Source correspondence

- Section 3.3.3, Remark 3.6: `errorSemiMetric_eq_zero_iff_phi_eq`,
  `errorSemiMetric_eq_zero_iff_of_injective`, `errorSemiMetric_eq_zero_iff_of_strictMono`,
  `sqrt_energyNorm_sq_add_errorSemiMetric_eq_zero_iff`,
  `exists_errorSemiMetric_triangle_violation_unitCube3D`.

## Formalization notes

None (Remark 3.6 explicitly notes that $\mathcal{J}^k$ is a semi-metric that need not satisfy the
triangle inequality).
-/

public section
noncomputable section
namespace Papers.arxiv_2102_04746
open MeasureTheory Set Filter TopologicalSpace

variable {d : ℕ} {Ω : Opens (Euc d)}

/-! ### Semi-metric zero locus and failure of the triangle inequality -/

/-- The step-$k$ energy dual norm vanishes if and only if the functional is zero. -/
@[simp, grind =] theorem energyDualNorm_eq_zero_iff (c : StepCoeff d Ω) (ξ : HMinus1 d Ω) :
    energyDualNorm c ξ = 0 ↔ ξ = 0 := by
  rw [energyDualNorm_eq_energyNorm_rieszRep, energyNorm_eq_zero_iff]
  refine ⟨fun h => ?_, fun h => by rw [h, map_zero]⟩
  ext v; rw [← energyInner_energyRieszRep c ξ v, h, energyInner_zero_left, zero_apply]

/-- Finite-sum triangle inequality for `energyDualNorm`. -/
theorem energyDualNorm_finset_sum_le {α : Type*} (c : StepCoeff d Ω) (I : Finset α)
    (ξ : α → HMinus1 d Ω) :
    energyDualNorm c (∑ i ∈ I, ξ i) ≤ ∑ i ∈ I, energyDualNorm c (ξ i) := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, (energyDualNorm_eq_zero_iff c 0).mpr rfl]
  | insert a J ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (energyDualNorm_add_le c (ξ a) _).trans (add_le_add le_rfl ih)

/-- `errorSemiMetric c a u ψ` vanishes if and only if $\Phi^k(u) u = \Phi^k(\psi) \psi$ in
$H^{-1}(\Omega)$. -/
theorem errorSemiMetric_eq_zero_iff_phi_eq (c : StepCoeff d Ω) (a : NonlinearAssum c)
    (u ψ : H01 d Ω) :
    errorSemiMetric c a u ψ = 0 ↔ a.Φ u u = a.Φ ψ ψ := by
  rw [errorSemiMetric_def]
  refine ⟨fun h0 => ?_, fun heq => by
    rw [heq, sub_self, (energyDualNorm_eq_zero_iff c 0).mpr rfl]; simp⟩
  have h1 : 0 ≤ c.τ ^ 2 * energyDualNorm c (a.Φ u u - a.Φ ψ ψ) ^ 2 := by positivity
  have h2 : 0 ≤ 2 * c.τ * (a.Φ u u - a.Φ ψ ψ) (u - ψ) :=
    mul_nonneg (by linarith [c.τ_pos.le]) (a.monotone u ψ)
  have hsq0 : c.τ ^ 2 * energyDualNorm c (a.Φ u u - a.Φ ψ ψ) ^ 2 = 0 := by linarith
  have hτ2 : c.τ ^ 2 ≠ 0 := pow_ne_zero 2 c.τ_pos.ne'
  have hd0 : energyDualNorm c (a.Φ u u - a.Φ ψ ψ) = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq0).resolve_left hτ2)
  exact sub_eq_zero.mp ((energyDualNorm_eq_zero_iff c _).mp hd0)

/-- Identity of indiscernibles for `errorSemiMetric` whenever $u \mapsto \Phi^k(u) u$ is
injective. -/
theorem errorSemiMetric_eq_zero_iff_of_injective (c : StepCoeff d Ω) (a : NonlinearAssum c)
    (hinj : Function.Injective fun u : H01 d Ω => a.Φ u u) (u ψ : H01 d Ω) :
    errorSemiMetric c a u ψ = 0 ↔ u = ψ :=
  (errorSemiMetric_eq_zero_iff_phi_eq c a u ψ).trans ⟨fun h => hinj h, fun h => h ▸ rfl⟩

/-- Identity of indiscernibles for `errorSemiMetric` under strict monotonicity of
$u \mapsto \Phi^k(u) u$. -/
theorem errorSemiMetric_eq_zero_iff_of_strictMono (c : StepCoeff d Ω) (a : NonlinearAssum c)
    (hstrict : ∀ u ψ : H01 d Ω, u ≠ ψ → 0 < (a.Φ u u - a.Φ ψ ψ) (u - ψ)) (u ψ : H01 d Ω) :
    errorSemiMetric c a u ψ = 0 ↔ u = ψ := by
  refine errorSemiMetric_eq_zero_iff_of_injective c a (fun x y hxy => ?_) u ψ
  by_contra hne
  have hpos := hstrict x y hne
  dsimp only at hxy
  rw [hxy, sub_self, zero_apply] at hpos
  exact lt_irrefl 0 hpos

/-- Unconditional identity of indiscernibles for the combined step-$k$ error functional
$(\vertiii{u - \psi}_k^2 + \mathcal{J}^k(u, \psi))^{1/2}$. -/
@[grind =] theorem sqrt_energyNorm_sq_add_errorSemiMetric_eq_zero_iff (c : StepCoeff d Ω)
    (a : NonlinearAssum c) (u ψ : H01 d Ω) :
    Real.sqrt (energyNorm c (u - ψ) ^ 2 + errorSemiMetric c a u ψ) = 0 ↔ u = ψ := by
  have hnn : 0 ≤ energyNorm c (u - ψ) ^ 2 + errorSemiMetric c a u ψ :=
    add_nonneg (sq_nonneg _) (errorSemiMetric_nonneg c a u ψ)
  rw [Real.sqrt_eq_zero hnn]
  refine ⟨fun h0 => ?_, fun h => by subst h; simp⟩
  have he0 : energyNorm c (u - ψ) ^ 2 = 0 :=
    le_antisymm (by linarith [errorSemiMetric_nonneg c a u ψ]) (sq_nonneg _)
  exact sub_eq_zero.mp ((energyNorm_eq_zero_iff c _).mp (sq_eq_zero_iff.mp he0))

private lemma rankOneNonlinearAssum_Φ_apply₂ (c : StepCoeff 3 unitCube3D)
    (u v : H01 3 unitCube3D) :
    (rankOneNonlinearAssum c).Φ u v = rankOneInteractionOp u v :=
  DFunLike.congr_fun (congrFun (rankOneNonlinearAssum_Φ c) u) v

private lemma rankOneInteractionOp_smul_self {u : H01 3 unitCube3D}
    (hu : u ∈ H01Nonneg 3 unitCube3D) {k : ℝ} (hk : 0 ≤ k) :
    rankOneInteractionOp (k • u) (k • u) = (k ^ 2 * ex1MeanFunctional u ^ 2) • ex1MeanFunctional :=
  ContinuousLinearMap.ext fun w => by
    have hku : k • u ∈ H01Nonneg 3 unitCube3D := smul_mem_H01Nonneg hk hu
    simp only [rankOneInteractionOp_apply_of_mem_H01Nonneg hku, smul_apply,
      ex1MeanFunctional.map_smul, smul_eq_mul]
    ring

private lemma rankOneInteractionOp_self {u : H01 3 unitCube3D} (hu : u ∈ H01Nonneg 3 unitCube3D) :
    rankOneInteractionOp u u = (ex1MeanFunctional u ^ 2) • ex1MeanFunctional :=
  ContinuousLinearMap.ext fun w => by
    simp only [rankOneInteractionOp_apply_of_mem_H01Nonneg hu, smul_apply, smul_eq_mul]
    ring

private lemma rankOneInteractionOp_zero : rankOneInteractionOp 0 0 = 0 :=
  map_zero (rankOneInteractionOp 0)

private lemma errorSemiMetric_of_phi_eq (c : StepCoeff d Ω) (a : NonlinearAssum c)
    (M : HMinus1 d Ω) (u v : H01 d Ω) (α β : ℝ) (hα : a.Φ u u = α • M) (hβ : a.Φ v v = β • M) :
    errorSemiMetric c a u v =
      c.τ ^ 2 * (|α - β| * energyDualNorm c M) ^ 2 + 2 * c.τ * ((α - β) * M (u - v)) := by
  have hdiff : a.Φ u u - a.Φ v v = (α - β) • M :=
    (congrArg₂ HSub.hSub hα hβ).trans (sub_smul α β M).symm
  have happ : (a.Φ u u - a.Φ v v) (u - v) = (α - β) * M (u - v) :=
    (congrArg (fun ξ : HMinus1 d Ω => ξ (u - v)) hdiff).trans
      (by simp only [smul_apply, smul_eq_mul])
  have hdual : energyDualNorm c (a.Φ u u - a.Φ v v) = |α - β| * energyDualNorm c M :=
    (congrArg (energyDualNorm c) hdiff).trans (energyDualNorm_smul c (α - β) M)
  exact (errorSemiMetric_def c a u v).trans
    (congrArg₂ HAdd.hAdd (congrArg (fun t => c.τ ^ 2 * t ^ 2) hdual)
      (congrArg (fun t => 2 * c.τ * t) happ))

private lemma quadratic_error_lt {τ D m : ℝ} (hτ : 0 < τ) (hm : 0 < m) :
    (τ ^ 2 * ((4 * m ^ 2 - m ^ 2) * D) ^ 2 + 2 * τ * ((4 * m ^ 2 - m ^ 2) * m)) +
      (τ ^ 2 * ((m ^ 2 - 0) * D) ^ 2 + 2 * τ * ((m ^ 2 - 0) * m)) <
      τ ^ 2 * ((4 * m ^ 2 - 0) * D) ^ 2 + 2 * τ * ((4 * m ^ 2 - 0) * (2 * m)) := by
  have hm3 : 0 < m ^ 3 := pow_pos hm 3
  have hm4 : 0 ≤ m ^ 4 := by positivity
  nlinarith [mul_nonneg (sq_nonneg τ) (mul_nonneg hm4 (sq_nonneg D)), mul_pos hτ hm3]

private lemma errorSemiMetric_triangle_lt_of_quadratic (c : StepCoeff d Ω) (a : NonlinearAssum c)
    (M : HMinus1 d Ω) (u : H01 d Ω) (m : ℝ) (hm : 0 < m) (hMu : M u = m)
    (h2 : a.Φ ((2 : ℝ) • u) ((2 : ℝ) • u) = (4 * m ^ 2) • M)
    (h1 : a.Φ u u = (m ^ 2) • M) (h0 : a.Φ 0 0 = 0) :
    errorSemiMetric c a ((2 : ℝ) • u) u + errorSemiMetric c a u 0 <
      errorSemiMetric c a ((2 : ℝ) • u) 0 := by
  have h4m2 : 0 ≤ 4 * m ^ 2 - 0 := by nlinarith [sq_nonneg m]
  have h3m2 : 0 ≤ 4 * m ^ 2 - m ^ 2 := by nlinarith [sq_nonneg m]
  have h1m2 : 0 ≤ m ^ 2 - 0 := by nlinarith [sq_nonneg m]
  have h0_smul : a.Φ 0 0 = (0 : ℝ) • M := h0.trans (zero_smul ℝ M).symm
  have hM20 : M ((2 : ℝ) • u - 0) = 2 * m := by
    simp only [sub_zero, M.map_smul, hMu, smul_eq_mul]
  have hM21 : M ((2 : ℝ) • u - u) = m := by
    simp only [map_sub, M.map_smul, hMu, smul_eq_mul]; ring
  have hM10 : M (u - 0) = m := by simp only [sub_zero, hMu]
  have e21 : errorSemiMetric c a ((2 : ℝ) • u) u =
      c.τ ^ 2 * ((4 * m ^ 2 - m ^ 2) * energyDualNorm c M) ^ 2 +
        2 * c.τ * ((4 * m ^ 2 - m ^ 2) * m) :=
    (errorSemiMetric_of_phi_eq c a M _ _ _ _ h2 h1).trans (by rw [abs_of_nonneg h3m2, hM21])
  have e10 : errorSemiMetric c a u 0 =
      c.τ ^ 2 * ((m ^ 2 - 0) * energyDualNorm c M) ^ 2 + 2 * c.τ * ((m ^ 2 - 0) * m) :=
    (errorSemiMetric_of_phi_eq c a M _ _ _ _ h1 h0_smul).trans (by rw [abs_of_nonneg h1m2, hM10])
  have e20 : errorSemiMetric c a ((2 : ℝ) • u) 0 =
      c.τ ^ 2 * ((4 * m ^ 2 - 0) * energyDualNorm c M) ^ 2 +
        2 * c.τ * ((4 * m ^ 2 - 0) * (2 * m)) :=
    (errorSemiMetric_of_phi_eq c a M _ _ _ _ h2 h0_smul).trans (by rw [abs_of_nonneg h4m2, hM20])
  exact (congrArg₂ HAdd.hAdd e21 e10).trans_lt
    ((quadratic_error_lt c.τ_pos hm).trans_eq e20.symm)

private lemma ex1_triangle_violation_of_coeff (c : StepCoeff 3 unitCube3D) :
    ∃ u ∈ H01Nonneg 3 unitCube3D, ∃ v ∈ H01Nonneg 3 unitCube3D, ∃ w ∈ H01Nonneg 3 unitCube3D,
      errorSemiMetric c (rankOneNonlinearAssum c) u v +
        errorSemiMetric c (rankOneNonlinearAssum c) v w <
        errorSemiMetric c (rankOneNonlinearAssum c) u w := by
  obtain ⟨u₀, hu₀_cone, _, _, hu₀_mean, _⟩ := exists_ex1_positive_initial_witness
  have hm_eq : ex1MeanFunctional u₀ = 1 / 5 := hu₀_mean.trans ex1InitialState_abundance
  have h2 : (rankOneNonlinearAssum c).Φ ((2 : ℝ) • u₀) ((2 : ℝ) • u₀) =
      (4 * (1 / 5 : ℝ) ^ 2) • ex1MeanFunctional :=
    (rankOneNonlinearAssum_Φ_apply₂ c _ _).trans
      ((rankOneInteractionOp_smul_self hu₀_cone (by norm_num : (0 : ℝ) ≤ 2)).trans
        (congrArg (· • ex1MeanFunctional) (by rw [hm_eq]; norm_num)))
  have h1 : (rankOneNonlinearAssum c).Φ u₀ u₀ = ((1 / 5 : ℝ) ^ 2) • ex1MeanFunctional :=
    (rankOneNonlinearAssum_Φ_apply₂ c _ _).trans
      ((rankOneInteractionOp_self hu₀_cone).trans
        (congrArg (· • ex1MeanFunctional) (by rw [hm_eq])))
  have h0 : (rankOneNonlinearAssum c).Φ 0 0 = 0 :=
    (rankOneNonlinearAssum_Φ_apply₂ c 0 0).trans rankOneInteractionOp_zero
  exact ⟨(2 : ℝ) • u₀, smul_mem_H01Nonneg (by norm_num) hu₀_cone, u₀, hu₀_cone,
    0, zero_mem_H01Nonneg,
    errorSemiMetric_triangle_lt_of_quadratic c (rankOneNonlinearAssum c) ex1MeanFunctional u₀
      (1 / 5) (by norm_num) hm_eq h2 h1 h0⟩

/-- **Failure of the triangle inequality for `errorSemiMetric` on $\Omega = (0, 1)^3$**:
under the admissible rank-one nonlinear operator `rankOneNonlinearAssum` on $(0, 1)^3$, there
exist three non-negative states $u, v, w \in H_{0,+}^1(\Omega)$ such that
$\mathcal{J}^k(u, v) + \mathcal{J}^k(v, w) < \mathcal{J}^k(u, w)$. -/
theorem exists_errorSemiMetric_triangle_violation_unitCube3D :
    let c := ex1StepCoeff 0 le_rfl
    let a := rankOneNonlinearAssum c
    ∃ u ∈ H01Nonneg 3 unitCube3D, ∃ v ∈ H01Nonneg 3 unitCube3D, ∃ w ∈ H01Nonneg 3 unitCube3D,
      errorSemiMetric c a u v + errorSemiMetric c a v w < errorSemiMetric c a u w :=
  ex1_triangle_violation_of_coeff (ex1StepCoeff 0 le_rfl)

end Papers.arxiv_2102_04746
