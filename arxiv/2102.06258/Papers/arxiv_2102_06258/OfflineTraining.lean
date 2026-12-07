module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allen G. Hart, Kevin R. Olding, A. M. G.
   Cox, Olga Isupova, J. H. P. Dawes, "Using Echo State Networks to Approximate Value Functions
   for Control", arXiv:2102.06258 (v2), https://arxiv.org/abs/2102.06258. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2102_06258.Defs
public import Papers.arxiv_2102_06258.ErgodicTikhonov
public import Papers.arxiv_2102_06258.RandomESNApprox

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Probability.Kernel.Condexp
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.MetricSpace.Polish

/-!
# Bellman Value Operator and Offline ESN Training Theorems

This module formalizes the Bellman value operator `Φ`, the discounted value functional `V`,
the Bellman-residual / temporal-difference Pythagorean identity, and Theorems 3.4 and 3.6 of
*Using Echo State Networks to Approximate Value Functions for Control* (`arXiv:2102.06258v2`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `bellmanOperator`, `bellmanOperator_coeFn`, `contractingWith_bellmanOperator`: the Bellman value
  operator `Φ(H) = R + γ 𝔼[H ∘ T | ℱ₀]` on `L²(ℱ₀, μ)` and its `γ`-contraction property.
- `valueFunctional`, `summable_valueFunctional_terms`, `bellmanOperator_valueFunctional`,
  `valueFunctional_eq_fixedPoint`: the discounted value functional
  `V = ∑_{k=0}^∞ γ^k 𝔼[R ∘ T^k | ℱ₀]` and its identification with the unique Banach fixed point of
  `Φ`.
- `td_loss_eq_bellman_residual_add_condVar`, `integral_td_error_sq_eq_bellman_add_condVar`:
  orthogonal decomposition of the squared temporal-difference error into squared Bellman residual
  plus `γ²` times expected conditional variance.
- `IsDeterministicProcess`, `isDeterministicProcess_of_shift_measurable`: deterministic-shift
  predicate characterizing when the conditional-variance bias vanishes.
- `offline_q_learning_deterministic`, `offline_q_learning_deterministic_joint`: repaired
  Theorem 3.6 (per-realization and joint-probability forms under
  `γ = 0 ∨ IsDeterministicProcess μ`).
- `generalised_training_theorem`, `generalised_training_theorem_joint`: Theorem 3.4 deduced
  directly at `γ = 0` for all compactly supported stationary ergodic processes.
- `offline_q_learning_td_loss_optimal`, `offline_q_learning_bellman_residual`: general stochastic
  variants of Theorem 3.6 for all `γ ∈ [0, 1)` (optimality of sample TD loss and Bellman-residual
  regression via `bellmanFeature`).

## Source correspondence

- `main.tex:520-533, 602-604` (``): Theorem 3.4.
- `main.tex:625-656` (``): Bellman value operator `Φ`, value functional `V`, and fixed
  point equation `Φ(V) = V`.
- `main.tex:696-798` (``): Theorem 3.6. See
  `Papers/arxiv_2102_06258/README.md` (`## Formalization Notes`) and `Counterexamples.lean`
  regarding the conditional-variance term on stochastic processes.
-/

open MeasureTheory Filter Topology
open scoped NNReal ENNReal Matrix

namespace Papers.arxiv_2102_06258

public section

scoped instance instFactPastSigmaAlgebraLe (d : ℕ) :
    Fact (pastSigmaAlgebra d ≤ (inferInstance : MeasurableSpace (SeqSpace d))) :=
  ⟨pastSigmaAlgebra_le d⟩

/-! ### Part 1: Bellman value operator `Φ` and value functional `V` -/

private noncomputable abbrev shiftOp {d : ℕ} {μ : Measure (SeqSpace d)}
    (hstat : IsStationaryProcess μ) : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℝ (timeShift d) hstat.measurePreserving

private noncomputable abbrev shiftInvOp {d : ℕ} {μ : Measure (SeqSpace d)}
    (hstat : IsStationaryProcess μ) : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℝ (timeShift d).symm hstat.measurePreserving_symm

/-- The Bellman value operator `Φ(H) = R + γ E[H ∘ T | ℱ₀]` (`main.tex:635`, ``) on
the closed Hilbert subspace `L²(ℱ₀, μ) = lpMeas ℝ ℝ (pastSigmaAlgebra d) 2 μ`. -/
noncomputable def bellmanOperator {d : ℕ} (μ : Measure (SeqSpace d))
    (hstat : IsStationaryProcess μ) (γ : ℝ)
    (R_lp H : lpMeas ℝ ℝ (pastSigmaAlgebra d) 2 μ) : lpMeas ℝ ℝ (pastSigmaAlgebra d) 2 μ :=
  R_lp + γ • condExpL2 ℝ ℝ (pastSigmaAlgebra_le d)
    (Lp.compMeasurePreservingₗᵢ ℝ (timeShift d) hstat.measurePreserving H.1)

/-- Definitional equation for `bellmanOperator`. -/
theorem bellmanOperator_def {d : ℕ} (μ : Measure (SeqSpace d))
    (hstat : IsStationaryProcess μ) (γ : ℝ) (R_lp H : lpMeas ℝ ℝ (pastSigmaAlgebra d) 2 μ) :
    bellmanOperator μ hstat γ R_lp H = R_lp + γ • condExpL2 ℝ ℝ (pastSigmaAlgebra_le d)
      (Lp.compMeasurePreservingₗᵢ ℝ (timeShift d) hstat.measurePreserving H.1) := by rfl

/-- Pointwise almost-everywhere characterization of `bellmanOperator`:
`(Φ H)(z) = R(z) + γ μ[H ∘ T | ℱ₀](z)` `μ`-almost surely (`main.tex:635`). -/
theorem bellmanOperator_coeFn {d : ℕ} {μ : Measure (SeqSpace d)} [IsProbabilityMeasure μ]
    (hstat : IsStationaryProcess μ) (γ : ℝ) (R_lp H : lpMeas ℝ ℝ (pastSigmaAlgebra d) 2 μ) :
    ((bellmanOperator μ hstat γ R_lp H : Lp ℝ 2 μ) : SeqSpace d → ℝ) =ᵐ[μ]
      fun z ↦ (R_lp.1 : SeqSpace d → ℝ) z +
        γ * μ[fun y ↦ (H.1 : SeqSpace d → ℝ) (timeShift d y) | pastSigmaAlgebra d] z := by
  have hg := (Lp.memLp H.1).comp_measurePreserving hstat.measurePreserving
  let cH : Lp ℝ 2 μ := condExpL2 ℝ ℝ (pastSigmaAlgebra_le d) (shiftOp hstat H.1)
  have hcond : (cH : SeqSpace d → ℝ) =ᵐ[μ]
      μ[fun y ↦ (H.1 : SeqSpace d → ℝ) (timeShift d y) | pastSigmaAlgebra d] := by
    have hcomp : shiftOp hstat H.1 = hg.toLp _ := Lp.ext <| by
      filter_upwards [Lp.coeFn_compMeasurePreserving H.1 hstat.measurePreserving, hg.coeFn_toLp]
        with z h1 h2; exact h1.trans h2.symm
    dsimp only [cH]; rw [hcomp]; exact hg.condExpL2_ae_eq_condExp (pastSigmaAlgebra_le d)
  rw [bellmanOperator_def]
  filter_upwards [Lp.coeFn_add R_lp.1 (γ • cH), Lp.coeFn_smul γ cH, hcond] with z h1 h2 h3
  change ((R_lp.1 + γ • cH : Lp ℝ 2 μ) : SeqSpace d → ℝ) z = _
  rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3]

/-- The Bellman value operator `Φ` is a contraction on `L²(ℱ₀, μ)` with Lipschitz constant
`γ ∈ [0, 1)` (`main.tex:638`). -/
theorem contractingWith_bellmanOperator {d : ℕ} {μ : Measure (SeqSpace d)}
    (hstat : IsStationaryProcess μ) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (R_lp : lpMeas ℝ ℝ (pastSigmaAlgebra d) 2 μ) :
    ContractingWith ⟨γ, hγ0⟩ (bellmanOperator μ hstat γ R_lp) := by
  refine ⟨by exact_mod_cast hγ1, LipschitzWith.of_dist_le_mul fun H₁ H₂ ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, bellmanOperator_def, bellmanOperator_def,
    show (R_lp + γ • condExpL2 ℝ ℝ (pastSigmaAlgebra_le d) (shiftOp hstat H₁.1)) -
        (R_lp + γ • condExpL2 ℝ ℝ (pastSigmaAlgebra_le d) (shiftOp hstat H₂.1)) =
      γ • condExpL2 ℝ ℝ (pastSigmaAlgebra_le d) (shiftOp hstat (H₁.1 - H₂.1)) by
      rw [add_sub_add_left_eq_sub, map_sub, map_sub, smul_sub], norm_smul, Real.norm_of_nonneg hγ0]
  exact (mul_le_mul_of_nonneg_left (norm_condExpL2_le _ _) hγ0).trans_eq
    (by rw [LinearIsometry.norm_map]; rfl)

/-- The discounted value functional `V = ∑' k, γ^k E[R ∘ T^k | ℱ₀]` (`main.tex:640`) as an
element of `L²(ℱ₀, μ)`. -/
noncomputable def valueFunctional {d : ℕ} (μ : Measure (SeqSpace d))
    (hstat : IsStationaryProcess μ) (γ : ℝ) (R_lp : lpMeas ℝ ℝ (pastSigmaAlgebra d) 2 μ) :
    lpMeas ℝ ℝ (pastSigmaAlgebra d) 2 μ :=
  ∑' k : ℕ, (γ ^ k) • condExpL2 ℝ ℝ (pastSigmaAlgebra_le d)
    ((Lp.compMeasurePreservingₗᵢ ℝ (timeShift d) hstat.measurePreserving)^[k] R_lp.1)

/-- Definitional equation for `valueFunctional`. -/
theorem valueFunctional_def {d : ℕ} (μ : Measure (SeqSpace d))
    (hstat : IsStationaryProcess μ) (γ : ℝ) (R_lp : lpMeas ℝ ℝ (pastSigmaAlgebra d) 2 μ) :
    valueFunctional μ hstat γ R_lp = ∑' k : ℕ, (γ ^ k) • condExpL2 ℝ ℝ (pastSigmaAlgebra_le d)
      ((Lp.compMeasurePreservingₗᵢ ℝ (timeShift d) hstat.measurePreserving)^[k] R_lp.1) := by rfl

/-- The discounted value series is summable in `L²(ℱ₀, μ)` for `γ ∈ [0, 1)`. -/
theorem summable_valueFunctional_terms {d : ℕ} {μ : Measure (SeqSpace d)}
    (hstat : IsStationaryProcess μ) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (R_lp : lpMeas ℝ ℝ (pastSigmaAlgebra d) 2 μ) :
    Summable fun k : ℕ ↦ (γ ^ k) • condExpL2 ℝ ℝ (pastSigmaAlgebra_le d)
      ((Lp.compMeasurePreservingₗᵢ ℝ (timeShift d) hstat.measurePreserving)^[k] R_lp.1) := by
  refine Summable.of_norm_bounded (g := fun k : ℕ ↦ γ ^ k * ‖R_lp‖)
    ((summable_geometric_of_lt_one hγ0 hγ1).mul_right ‖R_lp‖) fun k ↦ ?_
  rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hγ0 k)]
  have hnorm : ‖(shiftOp hstat)^[k] R_lp.1‖ = ‖R_lp‖ := by
    induction k with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', LinearIsometry.norm_map, ih]
  exact mul_le_mul_of_nonneg_left ((norm_condExpL2_le _ _).trans_eq hnorm) (pow_nonneg hγ0 k)

private lemma condExpL2_comp_timeShift_condExpL2 {d : ℕ} {μ : Measure (SeqSpace d)}
    (hstat : IsStationaryProcess μ) (f : Lp ℝ 2 μ) :
    condExpL2 ℝ ℝ (pastSigmaAlgebra_le d)
        (shiftOp hstat (condExpL2 ℝ ℝ (pastSigmaAlgebra_le d) f : Lp ℝ 2 μ)) =
      condExpL2 ℝ ℝ (pastSigmaAlgebra_le d) (shiftOp hstat f) := by
  have hsymm : @Measurable (SeqSpace d) (SeqSpace d) (pastSigmaAlgebra d) (pastSigmaAlgebra d)
      (timeShift d).symm := by
    rw [measurable_iff_comap_le]; conv_lhs => rw [pastSigmaAlgebra_def]
    simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    refine iSup₂_le fun j hj ↦ ?_
    rw [show (fun z : SeqSpace d ↦ z j) ∘ (timeShift d).symm = fun z : SeqSpace d ↦ z (j - 1) by
      ext z i; simp [timeShift_symm_apply]]
    exact (measurable_past_eval d (by omega : j - 1 ≤ 0)).comap_le
  have hadj : ∀ x y : Lp ℝ 2 μ, inner ℝ (shiftOp hstat x) y = inner ℝ x (shiftInvOp hstat y) := by
    intro x y
    have hx : (shiftOp hstat x : SeqSpace d → ℝ) =ᵐ[μ] (x : SeqSpace d → ℝ) ∘ timeShift d :=
      Lp.coeFn_compMeasurePreserving x hstat.measurePreserving
    have hy : (shiftInvOp hstat y : SeqSpace d → ℝ) =ᵐ[μ] (y : SeqSpace d → ℝ) ∘ (timeShift d).symm
      := Lp.coeFn_compMeasurePreserving y hstat.measurePreserving_symm
    rw [L2.inner_def, L2.inner_def,
      integral_congr_ae (by filter_upwards [hx] with z hz; rw [hz, Function.comp_apply])]
    conv_rhs =>
      rw [integral_congr_ae (by filter_upwards [hy] with z hz; rw [hz, Function.comp_apply])]
    rw [show (fun z ↦ inner ℝ ((x : SeqSpace d → ℝ) (timeShift d z)) ((y : SeqSpace d → ℝ) z)) =
        (fun w ↦ inner ℝ ((x : SeqSpace d → ℝ) w) ((y : SeqSpace d → ℝ) ((timeShift d).symm w))) ∘
          timeShift d by ext; simp]
    exact (show MeasurePreserving (timeShift d).toMeasurableEquiv μ μ from
      hstat.measurePreserving).integral_comp' (g := fun w : SeqSpace d ↦
        inner ℝ ((x : SeqSpace d → ℝ) w) ((y : SeqSpace d → ℝ) ((timeShift d).symm w)))
  have hmem : ∀ g : lpMeas ℝ ℝ (pastSigmaAlgebra d) 2 μ,
      AEStronglyMeasurable[pastSigmaAlgebra d] (shiftInvOp hstat g.1 : SeqSpace d → ℝ) μ := by
    intro g; obtain ⟨gm, hgm_sm, hgm_ae⟩ := lpMeas.aestronglyMeasurable g
    exact (hgm_sm.comp_measurable hsymm).aestronglyMeasurable.congr
      ((hstat.measurePreserving_symm.quasiMeasurePreserving.ae_eq_comp hgm_ae.symm).trans
        (Lp.coeFn_compMeasurePreserving g.1 hstat.measurePreserving_symm).symm)
  let diff := condExpL2 ℝ ℝ (pastSigmaAlgebra_le d)
      (shiftOp hstat (condExpL2 ℝ ℝ (pastSigmaAlgebra_le d) f : Lp ℝ 2 μ)) -
    condExpL2 ℝ ℝ (pastSigmaAlgebra_le d) (shiftOp hstat f)
  refine sub_eq_zero.mp (Subtype.ext ((inner_self_eq_zero (𝕜 := ℝ)).mp ?_))
  change inner ℝ (_ - _) diff.1 = 0; rw [inner_sub_left,
    inner_condExpL2_eq_inner_fun (pastSigmaAlgebra_le d) _ diff.1
      (lpMeas.aestronglyMeasurable diff), hadj,
    inner_condExpL2_eq_inner_fun (pastSigmaAlgebra_le d) f (shiftInvOp hstat diff.1) (hmem diff),
    ← hadj, ← inner_condExpL2_eq_inner_fun (pastSigmaAlgebra_le d) (shiftOp hstat f) diff.1
      (lpMeas.aestronglyMeasurable diff), sub_self]

/-- **Fixed-point equation (`main.tex:644-656`).** The discounted value functional `V` satisfies
the Bellman equation `Φ(V) = V`. -/
theorem bellmanOperator_valueFunctional {d : ℕ} {μ : Measure (SeqSpace d)}
    (hstat : IsStationaryProcess μ) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (R_lp : lpMeas ℝ ℝ (pastSigmaAlgebra d) 2 μ) :
    bellmanOperator μ hstat γ R_lp (valueFunctional μ hstat γ R_lp) =
      valueFunctional μ hstat γ R_lp := by
  have hsum := summable_valueFunctional_terms hstat hγ0 hγ1 R_lp
  let L : lpMeas ℝ ℝ (pastSigmaAlgebra d) 2 μ →L[ℝ] lpMeas ℝ ℝ (pastSigmaAlgebra d) 2 μ :=
    γ • ((condExpL2 ℝ ℝ (pastSigmaAlgebra_le d)).comp
      ((shiftOp hstat).toContinuousLinearMap.comp (lpMeas ℝ ℝ (pastSigmaAlgebra d) 2 μ).subtypeL))
  have hL : ∀ H, L H = γ • condExpL2 ℝ ℝ (pastSigmaAlgebra_le d) (shiftOp hstat H.1) := fun _ ↦ rfl
  rw [bellmanOperator_def, ← hL, valueFunctional_def, L.map_tsum hsum]
  change R_lp + ∑' k : ℕ, L ((γ ^ k) • condExpL2 ℝ ℝ (pastSigmaAlgebra_le d)
      ((shiftOp hstat)^[k] R_lp.1)) =
    ∑' k : ℕ, (γ ^ k) • condExpL2 ℝ ℝ (pastSigmaAlgebra_le d) ((shiftOp hstat)^[k] R_lp.1)
  simp_rw [show ∀ k : ℕ, L ((γ ^ k) • condExpL2 ℝ ℝ (pastSigmaAlgebra_le d)
        ((shiftOp hstat)^[k] R_lp.1)) =
      (γ ^ (k + 1)) • condExpL2 ℝ ℝ (pastSigmaAlgebra_le d) ((shiftOp hstat)^[k + 1] R_lp.1) from
    fun k ↦ by rw [map_smul, hL, smul_smul, ← pow_succ, condExpL2_comp_timeShift_condExpL2 hstat,
      Function.iterate_succ_apply']]
  conv_rhs => rw [hsum.tsum_eq_zero_add]
  rw [pow_zero, one_smul, Function.iterate_zero, id_eq, condExpL2,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self R_lp]

/-- The discounted value functional `V` coincides with the unique Banach fixed point of `Φ`. -/
theorem valueFunctional_eq_fixedPoint {d : ℕ} {μ : Measure (SeqSpace d)}
    (hstat : IsStationaryProcess μ) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (R_lp : lpMeas ℝ ℝ (pastSigmaAlgebra d) 2 μ) :
    valueFunctional μ hstat γ R_lp =
      (contractingWith_bellmanOperator hstat hγ0 hγ1 R_lp).fixedPoint
        (bellmanOperator μ hstat γ R_lp) :=
  (contractingWith_bellmanOperator hstat hγ0 hγ1 R_lp).fixedPoint_unique
    (bellmanOperator_valueFunctional hstat hγ0 hγ1 R_lp)

/-! ### Part 2: Bellman–TD Pythagorean identity, determinism, and Theorems 3.4 & 3.6 -/

/-- **Bellman Residual–TD Loss Pythagorean Identity (`L²` form).** For every `H, R ∈ L²(ℱ₀, μ)`
and `γ ∈ ℝ`, the squared TD error splits orthogonally into the squared Bellman residual plus
`γ²` times the expected conditional variance of `H ∘ T` given `ℱ₀`. -/
theorem td_loss_eq_bellman_residual_add_condVar {d : ℕ} {μ : Measure (SeqSpace d)}
    (hstat : IsStationaryProcess μ) (γ : ℝ)
    (R_lp H : lpMeas ℝ ℝ (pastSigmaAlgebra d) 2 μ) :
    ‖H.1 - γ • Lp.compMeasurePreservingₗᵢ ℝ (timeShift d) hstat.measurePreserving H.1 -
        R_lp.1‖ ^ 2 = ‖H.1 - (bellmanOperator μ hstat γ R_lp H).1‖ ^ 2 +
        γ ^ 2 * ‖Lp.compMeasurePreservingₗᵢ ℝ (timeShift d) hstat.measurePreserving H.1 -
          (condExpL2 ℝ ℝ (pastSigmaAlgebra_le d)
            (Lp.compMeasurePreservingₗᵢ ℝ (timeShift d) hstat.measurePreserving H.1)).1‖ ^ 2 := by
  let a : Lp ℝ 2 μ := H.1 - (bellmanOperator μ hstat γ R_lp H).1
  let b : Lp ℝ 2 μ := γ • (shiftOp hstat H.1 -
    (condExpL2 ℝ ℝ (pastSigmaAlgebra_le d) (shiftOp hstat H.1)).1)
  have horth : inner ℝ a b = 0 := by
    dsimp only [b]; rw [real_inner_smul_right, real_inner_comm, inner_sub_left,
      inner_condExpL2_eq_inner_fun _ (shiftOp hstat H.1) a
        (lpMeas.aestronglyMeasurable (H - bellmanOperator μ hstat γ R_lp H)), sub_self, mul_zero]
  rw [show H.1 - γ • shiftOp hstat H.1 - R_lp.1 = a - b by
      dsimp only [a, b, bellmanOperator]; rw [Submodule.coe_add, Submodule.coe_smul, smul_sub]
      abel, norm_sub_sq_real, horth, mul_zero, sub_zero]
  congr 1; dsimp only [b]; rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

private lemma norm_sq_Lp_eq_integral_sq {d : ℕ} {μ : Measure (SeqSpace d)} (f : Lp ℝ 2 μ) :
    ‖f‖ ^ 2 = ∫ z, ((f : SeqSpace d → ℝ) z) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [sq])

/-- **Bellman Residual–TD Loss Pythagorean Identity (integral form).** -/
theorem integral_td_error_sq_eq_bellman_add_condVar {d : ℕ} {μ : Measure (SeqSpace d)}
    [IsProbabilityMeasure μ] (hstat : IsStationaryProcess μ) (γ : ℝ)
    (R_lp H : lpMeas ℝ ℝ (pastSigmaAlgebra d) 2 μ) :
    ∫ z, ((H.1 : SeqSpace d → ℝ) z - γ * (H.1 : SeqSpace d → ℝ) (timeShift d z) -
        (R_lp.1 : SeqSpace d → ℝ) z) ^ 2 ∂μ = ∫ z, ((H.1 : SeqSpace d → ℝ) z -
          ((bellmanOperator μ hstat γ R_lp H : Lp ℝ 2 μ) : SeqSpace d → ℝ) z) ^ 2 ∂μ +
        γ ^ 2 * ∫ z, ((H.1 : SeqSpace d → ℝ) (timeShift d z) -
          μ[fun y ↦ (H.1 : SeqSpace d → ℝ) (timeShift d y) | pastSigmaAlgebra d] z) ^ 2 ∂μ := by
  let P := condExpL2 ℝ ℝ (pastSigmaAlgebra_le d) (μ := μ)
  have hUH : (shiftOp hstat H.1 : SeqSpace d → ℝ) =ᵐ[μ] (H.1 : SeqSpace d → ℝ) ∘ timeShift d :=
    Lp.coeFn_compMeasurePreserving H.1 hstat.measurePreserving
  have hg := (Lp.memLp H.1).comp_measurePreserving hstat.measurePreserving
  have hP : ((P (shiftOp hstat H.1) : Lp ℝ 2 μ) : SeqSpace d → ℝ) =ᵐ[μ]
      μ[fun y ↦ (H.1 : SeqSpace d → ℝ) (timeShift d y) | pastSigmaAlgebra d] := by
    have hcomp : shiftOp hstat H.1 = hg.toLp _ := Lp.ext <| by
      filter_upwards [hUH, hg.coeFn_toLp] with z h1 h2; exact h1.trans h2.symm
    dsimp only [P]; rw [hcomp]; exact hg.condExpL2_ae_eq_condExp (pastSigmaAlgebra_le d)
  rw [← (norm_sq_Lp_eq_integral_sq (H.1 - γ • shiftOp hstat H.1 - R_lp.1)).trans
      (integral_congr_ae <| by
        filter_upwards [Lp.coeFn_sub (H.1 - γ • shiftOp hstat H.1) R_lp.1,
          Lp.coeFn_sub H.1 (γ • shiftOp hstat H.1), Lp.coeFn_smul γ (shiftOp hstat H.1), hUH] with
            z a b c d
        rw [a, Pi.sub_apply, b, Pi.sub_apply, c, Pi.smul_apply, smul_eq_mul, d,
          Function.comp_apply]),
    ← (norm_sq_Lp_eq_integral_sq (H.1 - (bellmanOperator μ hstat γ R_lp H).1)).trans
      (integral_congr_ae <| by
        filter_upwards [Lp.coeFn_sub H.1 (bellmanOperator μ hstat γ R_lp H).1] with z hz
        rw [hz, Pi.sub_apply]),
    ← (norm_sq_Lp_eq_integral_sq (shiftOp hstat H.1 - (P (shiftOp hstat H.1)).1)).trans
      (integral_congr_ae <| by
        filter_upwards [Lp.coeFn_sub (shiftOp hstat H.1) (P (shiftOp hstat H.1)).1, hUH, hP] with
          z a b c; rw [a, Pi.sub_apply, b, Function.comp_apply, c])]
  exact td_loss_eq_bellman_residual_add_condVar hstat γ R_lp H

/-- A two-sided process `μ` is deterministic if whenever it is stationary, every `ℱ₀`-measurable
`L²(μ)` functional remains `ℱ₀`-measurable after shifting one step forward in time. -/
def IsDeterministicProcess {d : ℕ} (μ : Measure (SeqSpace d)) : Prop :=
  ∀ (hstat : IsStationaryProcess μ) (H : lpMeas ℝ ℝ (pastSigmaAlgebra d) 2 μ),
    (condExpL2 ℝ ℝ (pastSigmaAlgebra_le d)
        (Lp.compMeasurePreservingₗᵢ ℝ (timeShift d) hstat.measurePreserving H.1) : Lp ℝ 2 μ) =
      Lp.compMeasurePreservingₗᵢ ℝ (timeShift d) hstat.measurePreserving H.1

/-- Definitional equation for `IsDeterministicProcess`. -/
theorem isDeterministicProcess_def {d : ℕ} (μ : Measure (SeqSpace d)) :
    IsDeterministicProcess μ =
      (∀ (hstat : IsStationaryProcess μ) (H : lpMeas ℝ ℝ (pastSigmaAlgebra d) 2 μ),
        (condExpL2 ℝ ℝ (pastSigmaAlgebra_le d)
            (Lp.compMeasurePreservingₗᵢ ℝ (timeShift d) hstat.measurePreserving H.1) : Lp ℝ 2 μ) =
          Lp.compMeasurePreservingₗᵢ ℝ (timeShift d) hstat.measurePreserving H.1) := by rfl

/-- Sufficient condition for determinism: if the forward shift `T` agrees `μ`-a.e. with an
`ℱ₀`-measurable map `f`, then `μ` is deterministic. -/
theorem isDeterministicProcess_of_shift_measurable {d : ℕ} {μ : Measure (SeqSpace d)}
    (h : ∃ f : SeqSpace d → SeqSpace d, Measurable[pastSigmaAlgebra d] f ∧
      (timeShift d : SeqSpace d → SeqSpace d) =ᵐ[μ] f) : IsDeterministicProcess μ := by
  obtain ⟨f, hf_meas, hf_ae⟩ := h; intro hstat H
  obtain ⟨g, hg_sm, hg_ae⟩ := lpMeas.aestronglyMeasurable H
  have hmem : shiftOp hstat H.1 ∈ lpMeas ℝ ℝ (pastSigmaAlgebra d) 2 μ :=
    mem_lpMeas_iff_aestronglyMeasurable.mpr <|
      ((hg_sm.mono (pastSigmaAlgebra_le d)).comp_measurable hf_meas).aestronglyMeasurable.congr <|
        ((by filter_upwards [hf_ae] with z hz; simp [hz] : (g ∘ f) =ᵐ[μ] (g ∘ timeShift d)).trans
          (hstat.measurePreserving.quasiMeasurePreserving.ae_eq_comp hg_ae.symm)).trans
          (Lp.coeFn_compMeasurePreserving H.1 hstat.measurePreserving).symm
  let x : lpMeas ℝ ℝ (pastSigmaAlgebra d) 2 μ := ⟨_, hmem⟩
  change (condExpL2 ℝ ℝ (pastSigmaAlgebra_le d) x.1 : Lp ℝ 2 μ) = x.1
  rw [condExpL2, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self x]

/-! #### Causal representatives, ESN `lpMeas` elements, and feature maps -/

/-- Every `pastSigmaAlgebra d`-measurable real functional is causal. -/
theorem isCausalFunctional_of_measurable_past {d : ℕ} {f : SeqSpace d → ℝ}
    (hf : Measurable[pastSigmaAlgebra d] f) : IsCausalFunctional f := by
  have hle : pastSigmaAlgebra d ≤ MeasurableSpace.comap (pastSeqMap d) inferInstance := by
    rw [pastSigmaAlgebra_def]; refine iSup₂_le fun j hj ↦ ?_
    rw [show (fun z : SeqSpace d ↦ z j) = (fun u : ℕ → EuclideanSpace ℝ (Fin d) ↦ u (-j).toNat) ∘
        pastSeqMap d by ext z i; simp [pastSeqMap_apply, Int.toNat_of_nonneg (by omega : 0 ≤ -j)],
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply (-j).toNat).comap_le
  rw [isCausalFunctional_iff]; intro z y hzy
  obtain ⟨T, _, hT⟩ := hle _ (hf (measurableSet_singleton (f z)))
  have hpast : pastSeqMap d z = pastSeqMap d y := by
    ext n i; simpa [pastSeqMap_apply] using congr_arg (· i) (hzy (-(n : ℤ)) (by omega))
  have hz_mem : z ∈ f ⁻¹' {f z} := rfl; rw [← hT, Set.mem_preimage, hpast] at hz_mem
  exact ((Set.mem_preimage.mp (by rwa [← hT] : y ∈ f ⁻¹' {f z})) : f y = f z).symm

/-- Package a causal measurable `L²(μ)` functional as an element of `lpMeas`. -/
noncomputable def toLpMeasOfCausal {d : ℕ} {μ : Measure (SeqSpace d)}
    {f : SeqSpace d → ℝ} (hf_causal : IsCausalFunctional f) (hf_meas : Measurable f)
    (hf_L2 : MemLp f 2 μ) : lpMeas ℝ ℝ (pastSigmaAlgebra d) 2 μ :=
  ⟨hf_L2.toLp f, mem_lpMeas_iff_aestronglyMeasurable.mpr
    ((measurable_past_of_isCausalFunctional hf_causal hf_meas).aestronglyMeasurable.congr
      hf_L2.coeFn_toLp.symm)⟩

private lemma exists_causal_measurable_rep {d : ℕ} {μ : Measure (SeqSpace d)}
    (H : lpMeas ℝ ℝ (pastSigmaAlgebra d) 2 μ) :
    ∃ f : SeqSpace d → ℝ,
      IsCausalFunctional f ∧ Measurable f ∧ MemLp f 2 μ ∧ (H.1 : SeqSpace d → ℝ) =ᵐ[μ] f := by
  obtain ⟨f, hf_sm, hf_ae⟩ := lpMeas.aestronglyMeasurable H
  exact ⟨f, isCausalFunctional_of_measurable_past hf_sm.measurable,
    hf_sm.measurable.mono (pastSigmaAlgebra_le d) le_rfl, (Lp.memLp H.1).ae_eq hf_ae, hf_ae⟩

/-- Every Procedure 1 state map `procFullState d N T₀ ω.1 ω.2` is in `L²(μ)` for compactly
supported probability processes. -/
theorem memLp_procFullState_of_supportedIn_isCompact {d N T₀ : ℕ} {μ : Measure (SeqSpace d)}
    [IsProbabilityMeasure μ] {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsCompact D) (hsupp : SupportedInSet μ D) (ω : ProcSampleSpace d N T₀) :
    MemLp (procFullState d N T₀ ω.1 ω.2) 2 μ := by
  obtain ⟨M, _, hM⟩ :=
    isAdmissibleProcess_iff.mp (isAdmissibleProcess_of_supportedIn_isCompact hD hsupp) T₀
  let C : ℝ := M + (∑ q : Fin N, ‖ω.1 q‖) * M + ∑ q : Fin N, |ω.2 q|
  have h1 : 0 ≤ ∑ q : Fin N, ‖ω.1 q‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have h2 : 0 ≤ ∑ q : Fin N, |ω.2 q| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  refine MemLp.of_bound (continuous_procFullState d N T₀ ω.1 ω.2).aestronglyMeasurable
    (Real.sqrt (esnDim d N T₀) * C) ?_
  filter_upwards [hM 0] with z hz; have hpw : ‖pastWindowVec d T₀ z‖ ≤ M := by simpa using hz
  have hhalf : ∀ r : Fin (halfDim d N T₀), |procHalfState d N T₀ ω.1 ω.2 z r| ≤ C := fun r ↦ by
    obtain ⟨s, rfl⟩ := (halfEquiv d N T₀).surjective r; cases s with
    | inl p =>
      rw [procHalfState_apply_inl]; have hp := PiLp.norm_apply_le (pastWindowVec d T₀ z) p
      rw [Real.norm_eq_abs] at hp; dsimp only [C]; nlinarith
    | inr q =>
      rw [procHalfState_apply_inr]; dsimp only [C]
      nlinarith [Finset.single_le_sum (fun j _ ↦ norm_nonneg (ω.1 j)) (Finset.mem_univ q),
        Finset.single_le_sum (fun j _ ↦ abs_nonneg (ω.2 j)) (Finset.mem_univ q),
        (abs_real_inner_le_norm (ω.1 q) (pastWindowVec d T₀ z)).trans
          (mul_le_mul_of_nonneg_left hpw (norm_nonneg _)),
        abs_add_le (inner ℝ (ω.1 q) (pastWindowVec d T₀ z)) (ω.2 q)]
  have hcoord : ∀ idx, |procFullState d N T₀ ω.1 ω.2 z idx| ≤ C := fun idx ↦ by
    have hrelu : ∀ x : ℝ, |Real.relu x| ≤ |x| := fun x ↦ by
      simpa [Real.relu_zero] using Real.abs_relu_sub_relu_le x 0
    obtain ⟨s, rfl⟩ := (doubleEquiv (halfDim d N T₀)).surjective idx; cases s with
    | inl r => rw [procFullState_apply_inl]; exact (hrelu _).trans (hhalf r)
    | inr r => rw [procFullState_apply_inr]; exact (hrelu _).trans (by rw [abs_neg]; exact hhalf r)
  rw [EuclideanSpace.norm_eq]; refine (Real.sqrt_le_sqrt <| (Finset.sum_le_sum fun idx _ ↦ by
    rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord idx) 2).trans_eq
    (by simp : ∑ _idx : Fin (esnDim d N T₀), C ^ 2 = (esnDim d N T₀ : ℝ) * C ^ 2)
    ).trans_eq (by rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hC_nn])

/-- The Procedure 1 linear ESN output functional `H_W` packaged in `L²(ℱ₀, μ)`. -/
noncomputable def procESNOutputLpMeas {d N T₀ : ℕ} {μ : Measure (SeqSpace d)}
    [IsProbabilityMeasure μ] {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsCompact D) (hsupp : SupportedInSet μ D)
    (ω : ProcSampleSpace d N T₀) (W : EuclideanSpace ℝ (Fin (esnDim d N T₀))) :
    lpMeas ℝ ℝ (pastSigmaAlgebra d) 2 μ :=
  toLpMeasOfCausal
    (f := esnOutputFunctional (procESNParams d N T₀ ω.1 ω.2)
      (procESN_hasCausalESP d N T₀ ω.1 ω.2) W) (by
      rw [esnOutputFunctional_def, esnFunctional_procESN_eq]
      exact isCausalFunctional_iff.mpr fun z y hzy ↦ congr_arg (inner ℝ W)
        (isCausalFunctional_iff.mp (isCausalFunctional_procFullState d N T₀ ω.1 ω.2) z y hzy))
    (by
      rw [esnOutputFunctional_def, esnFunctional_procESN_eq]
      exact (continuous_const.inner (continuous_procFullState d N T₀ ω.1 ω.2)).measurable)
    (by
      rw [esnOutputFunctional_def, esnFunctional_procESN_eq]
      exact (memLp_procFullState_of_supportedIn_isCompact hD hsupp ω).const_inner W)

/-- Temporal-difference feature vector `ψ_ω(z) = H_ω(z) - γ H_ω(T z)` for Procedure 1 ESNs. -/
noncomputable def tdFeature (d N T₀ : ℕ) (γ : ℝ)
    (ω : ProcSampleSpace d N T₀) (z : SeqSpace d) : EuclideanSpace ℝ (Fin (esnDim d N T₀)) :=
  procFullState d N T₀ ω.1 ω.2 z - γ • procFullState d N T₀ ω.1 ω.2 (timeShift d z)

/-- Definitional equation for `tdFeature`. -/
theorem tdFeature_def (d N T₀ : ℕ) (γ : ℝ) (ω : ProcSampleSpace d N T₀) (z : SeqSpace d) :
    tdFeature d N T₀ γ ω z =
      procFullState d N T₀ ω.1 ω.2 z - γ • procFullState d N T₀ ω.1 ω.2 (timeShift d z) := by rfl

private lemma tdFeature_zero (d N T₀ : ℕ) (ω : ProcSampleSpace d N T₀) :
    tdFeature d N T₀ 0 ω = procFullState d N T₀ ω.1 ω.2 := by ext z i; simp [tdFeature_def]

/-- Canonical `ℱ₀`-measurable Bellman-residual feature vector
`ψ_ω(z) = H_ω(z) - γ ∫ y, H_ω(T y) ∂(condExpKernel μ ℱ₀ z)`, which agrees `μ`-a.e. with
`H_ω(z) - γ μ[H_ω ∘ T | ℱ₀](z)` and is jointly measurable in `(ω, z)`. -/
noncomputable def bellmanFeature {d : ℕ} (μ : Measure (SeqSpace d)) [IsProbabilityMeasure μ]
    (N T₀ : ℕ) (γ : ℝ) (ω : ProcSampleSpace d N T₀) (z : SeqSpace d) :
    EuclideanSpace ℝ (Fin (esnDim d N T₀)) :=
  procFullState d N T₀ ω.1 ω.2 z -
    γ • ∫ y, procFullState d N T₀ ω.1 ω.2 (timeShift d y)
      ∂ProbabilityTheory.condExpKernel μ (pastSigmaAlgebra d) z

/-- `bellmanFeature` agrees `μ`-almost surely with `H_ω(z) - γ μ[H_ω ∘ T | ℱ₀](z)`. -/
theorem bellmanFeature_ae_eq_condExp {d N T₀ : ℕ} {μ : Measure (SeqSpace d)}
    [IsProbabilityMeasure μ] {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsCompact D) (hsupp : SupportedInSet μ D)
    (hstat : IsStationaryProcess μ) (γ : ℝ) (ω : ProcSampleSpace d N T₀) :
    bellmanFeature μ N T₀ γ ω =ᵐ[μ] fun z ↦ procFullState d N T₀ ω.1 ω.2 z -
        γ • μ[fun y ↦ procFullState d N T₀ ω.1 ω.2 (timeShift d y) | pastSigmaAlgebra d] z := by
  filter_upwards [ProbabilityTheory.condExp_ae_eq_integral_condExpKernel (pastSigmaAlgebra_le d)
    (((memLp_procFullState_of_supportedIn_isCompact hD hsupp ω).comp_measurePreserving
      hstat.measurePreserving).integrable one_le_two)] with z hz
  exact congrArg (fun v ↦ procFullState d N T₀ ω.1 ω.2 z - γ • v) hz.symm

section FeatureHelpers
variable {d : ℕ}

private lemma measurable_tdFeature_uncurry (N T₀ : ℕ) (γ : ℝ) :
    Measurable (Function.uncurry (tdFeature d N T₀ γ)) :=
  ((continuous_procFullState_joint d N T₀).sub ((continuous_const (y := γ)).smul
    ((continuous_procFullState_joint d N T₀).comp
      (continuous_fst.prodMk ((timeShift d).continuous.comp continuous_snd))))).measurable

private lemma memLp_tdFeature {N T₀ : ℕ} {μ : Measure (SeqSpace d)} [IsProbabilityMeasure μ]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D) (hsupp : SupportedInSet μ D)
    (hstat : IsStationaryProcess μ) (γ : ℝ) (ω : ProcSampleSpace d N T₀) :
    MemLp (tdFeature d N T₀ γ ω) 2 μ :=
  (memLp_procFullState_of_supportedIn_isCompact hD hsupp ω).sub
    (((memLp_procFullState_of_supportedIn_isCompact hD hsupp ω).comp_measurePreserving
      hstat.measurePreserving).const_smul γ)

private lemma measurable_bellmanFeature_uncurry (μ : Measure (SeqSpace d))
    [IsProbabilityMeasure μ] (N T₀ : ℕ) (γ : ℝ) :
    Measurable (Function.uncurry (bellmanFeature μ N T₀ γ)) := by
  let κ : ProbabilityTheory.Kernel (ProcSampleSpace d N T₀ × SeqSpace d) (SeqSpace d) :=
    ProbabilityTheory.Kernel.comap (ProbabilityTheory.condExpKernel μ (pastSigmaAlgebra d))
      Prod.snd (measurable_snd.mono le_rfl (pastSigmaAlgebra_le d))
  have hint_sm : StronglyMeasurable (fun p : ProcSampleSpace d N T₀ × SeqSpace d ↦
      ∫ y, procFullState d N T₀ p.1.1 p.1.2 (timeShift d y)
        ∂ProbabilityTheory.condExpKernel μ (pastSigmaAlgebra d) p.2) := by
    simpa [κ, ProbabilityTheory.Kernel.comap_apply] using
      (((continuous_procFullState_joint d N T₀).comp ((continuous_fst.comp continuous_fst).prodMk
        ((timeShift d).continuous.comp continuous_snd))).stronglyMeasurable
          : StronglyMeasurable fun q : (ProcSampleSpace d N T₀ × SeqSpace d) × SeqSpace d ↦
              procFullState d N T₀ q.1.1.1 q.1.1.2 (timeShift d q.2)).integral_kernel_prod_right'
        (κ := κ)
  exact (continuous_procFullState_joint d N T₀).measurable.sub (hint_sm.measurable.const_smul γ)

private lemma memLp_bellmanFeature {N T₀ : ℕ} {μ : Measure (SeqSpace d)} [IsProbabilityMeasure μ]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D) (hsupp : SupportedInSet μ D)
    (hstat : IsStationaryProcess μ) (γ : ℝ) (ω : ProcSampleSpace d N T₀) :
    MemLp (bellmanFeature μ N T₀ γ ω) 2 μ := by
  have hs := (memLp_procFullState_of_supportedIn_isCompact hD hsupp ω).comp_measurePreserving
    hstat.measurePreserving
  have hc : MemLp (μ[fun y ↦ procFullState d N T₀ ω.1 ω.2 (timeShift d y) | pastSigmaAlgebra d])
      2 μ := (Lp.memLp (condExpL2 _ ℝ (pastSigmaAlgebra_le d) (hs.toLp _) :
    Lp (EuclideanSpace ℝ (Fin (esnDim d N T₀))) 2 μ)).ae_eq
    (hs.condExpL2_ae_eq_condExp (pastSigmaAlgebra_le d))
  exact ((memLp_procFullState_of_supportedIn_isCompact hD hsupp ω).sub (hc.const_smul γ)).ae_eq
    (bellmanFeature_ae_eq_condExp hD hsupp hstat γ ω).symm

end FeatureHelpers

/-- Population temporal-difference loss `‖H - γ (H ∘ T) - R‖_{L²(μ)}²` on `L²(ℱ₀, μ)`. -/
noncomputable def tdPopLoss {d : ℕ} (μ : Measure (SeqSpace d)) (hstat : IsStationaryProcess μ)
    (γ : ℝ) (R_lp H : lpMeas ℝ ℝ (pastSigmaAlgebra d) 2 μ) : ℝ :=
  ‖H.1 - γ • Lp.compMeasurePreservingₗᵢ ℝ (timeShift d) hstat.measurePreserving H.1 - R_lp.1‖ ^ 2

/-- Definitional equation for `tdPopLoss`. -/
theorem tdPopLoss_def {d : ℕ} (μ : Measure (SeqSpace d)) (hstat : IsStationaryProcess μ)
    (γ : ℝ) (R_lp H : lpMeas ℝ ℝ (pastSigmaAlgebra d) 2 μ) :
    tdPopLoss μ hstat γ R_lp H =
      ‖H.1 - γ • Lp.compMeasurePreservingₗᵢ ℝ (timeShift d) hstat.measurePreserving H.1 -
        R_lp.1‖ ^ 2 := by rfl

private noncomputable abbrev procOut {d N T₀ : ℕ} (ω : ProcSampleSpace d N T₀)
    (W : EuclideanSpace ℝ (Fin (esnDim d N T₀))) : SeqSpace d → ℝ :=
  esnOutputFunctional (procESNParams d N T₀ ω.1 ω.2) (procESN_hasCausalESP d N T₀ ω.1 ω.2) W

section OfflineLearning
variable {d : ℕ} {μ : Measure (SeqSpace d)} [IsProbabilityMeasure μ]
  {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D) (hsupp : SupportedInSet μ D)
include hD hsupp

private noncomputable abbrev bellmanRes {N T₀ : ℕ} (hstat : IsStationaryProcess μ) (γ : ℝ)
    {R_target : SeqSpace d → ℝ} (hR_c : IsCausalFunctional R_target) (hR_m : Measurable R_target)
    (hR_L2 : MemLp R_target 2 μ) (ω : ProcSampleSpace d N T₀)
    (W : EuclideanSpace ℝ (Fin (esnDim d N T₀))) : ℝ :=
  ∫ y, (procOut ω W y - ((bellmanOperator μ hstat γ (toLpMeasOfCausal hR_c hR_m hR_L2)
    (procESNOutputLpMeas hD hsupp ω W) : Lp ℝ 2 μ) : SeqSpace d → ℝ) y) ^ 2 ∂μ

private lemma procESNOutputLpMeas_coeFn {N T₀ : ℕ} (ω : ProcSampleSpace d N T₀)
    (W : EuclideanSpace ℝ (Fin (esnDim d N T₀))) :
    ((procESNOutputLpMeas hD hsupp ω W).1 : SeqSpace d → ℝ) =ᵐ[μ] procOut ω W :=
  MemLp.coeFn_toLp (by
    rw [esnOutputFunctional_def, esnFunctional_procESN_eq]
    exact (memLp_procFullState_of_supportedIn_isCompact hD hsupp ω).const_inner W)

private lemma procESNOutputLpMeas_ae_inner {N T₀ : ℕ} (ω : ProcSampleSpace d N T₀)
    (W : EuclideanSpace ℝ (Fin (esnDim d N T₀))) :
    ((procESNOutputLpMeas hD hsupp ω W).1 : SeqSpace d → ℝ) =ᵐ[μ]
      fun z ↦ inner ℝ W (procFullState d N T₀ ω.1 ω.2 z) := by
  simpa [procOut, esnOutputFunctional_def, esnFunctional_procESN_eq] using
    procESNOutputLpMeas_coeFn hD hsupp ω W

private lemma norm_sq_procESN_sub_lpMeas {N T₀ : ℕ} (ω : ProcSampleSpace d N T₀)
    (W : EuclideanSpace ℝ (Fin (esnDim d N T₀))) {V : lpMeas ℝ ℝ (pastSigmaAlgebra d) 2 μ}
    {V_fun : SeqSpace d → ℝ} (hV : (V.1 : SeqSpace d → ℝ) =ᵐ[μ] V_fun) :
    ‖procESNOutputLpMeas hD hsupp ω W - V‖ ^ 2 = ∫ z, (procOut ω W z - V_fun z) ^ 2 ∂μ := by
  change ‖(procESNOutputLpMeas hD hsupp ω W).1 - V.1‖ ^ 2 = _; rw [norm_sq_Lp_eq_integral_sq]
  exact integral_congr_ae <| by
    filter_upwards [Lp.coeFn_sub (procESNOutputLpMeas hD hsupp ω W).1 V.1,
      procESNOutputLpMeas_coeFn hD hsupp ω W, hV] with z h1 h2 h3; rw [h1, Pi.sub_apply, h2, h3]

private lemma popLoss_tdFeature_eq_tdPopLoss {N T₀ : ℕ} (hstat : IsStationaryProcess μ) (γ : ℝ)
    {R_target : SeqSpace d → ℝ} (hR_c : IsCausalFunctional R_target) (hR_m : Measurable R_target)
    (hR_L2 : MemLp R_target 2 μ) (ω : ProcSampleSpace d N T₀)
    (W : EuclideanSpace ℝ (Fin (esnDim d N T₀))) :
    popLoss μ (tdFeature d N T₀ γ ω) R_target W =
      tdPopLoss μ hstat γ (toLpMeasOfCausal hR_c hR_m hR_L2)
        (procESNOutputLpMeas hD hsupp ω W) := by
  let H_lp := procESNOutputLpMeas hD hsupp ω W; let R_lp := toLpMeasOfCausal hR_c hR_m hR_L2
  have hH := procESNOutputLpMeas_ae_inner hD hsupp ω W
  rw [popLoss_def, tdPopLoss_def, norm_sq_Lp_eq_integral_sq]; refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (H_lp.1 - γ • shiftOp hstat H_lp.1) R_lp.1,
    Lp.coeFn_sub H_lp.1 (γ • shiftOp hstat H_lp.1), Lp.coeFn_smul γ (shiftOp hstat H_lp.1),
    Lp.coeFn_compMeasurePreserving H_lp.1 hstat.measurePreserving, hH,
    hstat.measurePreserving.quasiMeasurePreserving.ae_eq_comp hH, hR_L2.coeFn_toLp] with
      z h1 h2 h3 h4 h5 h6 h7
  have hR' : (R_lp.1 : SeqSpace d → ℝ) z = R_target z := h7
  have h4' : (shiftOp hstat H_lp.1 : SeqSpace d → ℝ) z = (H_lp.1 : SeqSpace d → ℝ) (timeShift d z)
    := h4
  have h6' : (H_lp.1 : SeqSpace d → ℝ) (timeShift d z) =
      inner ℝ W (procFullState d N T₀ ω.1 ω.2 (timeShift d z)) := h6
  rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, Pi.smul_apply, smul_eq_mul, h4', h6',
    h5, hR', tdFeature_def, inner_sub_right, real_inner_smul_right]

private lemma bellman_residual_approx_from_value (hstat : IsStationaryProcess μ)
    {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) {R_target : SeqSpace d → ℝ}
    (hR_c : IsCausalFunctional R_target) (hR_m : Measurable R_target) (hR_L2 : MemLp R_target 2 μ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (N T₀ : ℕ) (R M C_W : ℝ) (E : Set (ProcSampleSpace d N T₀))
      (W : ProcSampleSpace d N T₀ → EuclideanSpace ℝ (Fin (esnDim d N T₀))),
      0 < N ∧ 0 < R ∧ 0 < M ∧ 0 ≤ C_W ∧
      (∀ k : ℤ, ∀ᵐ z ∂μ, ‖pastWindowVec d T₀ ((timeShift d ^ k) z)‖ ≤ M) ∧
      IsOpen E ∧ (∀ ω, ‖W ω‖ ≤ C_W) ∧ 1 - δ < (procWeightMeasure d N T₀ R M).real E ∧
      ∀ ω ∈ E, bellmanRes hD hsupp hstat γ hR_c hR_m hR_L2 ω (W ω) < ε := by
  let R_lp := toLpMeasOfCausal hR_c hR_m hR_L2; let V_lp := valueFunctional μ hstat γ R_lp
  obtain ⟨V_fun, hV_c, hV_m, hV_L2, hV_ae⟩ := exists_causal_measurable_rep V_lp
  have hden : (0 : ℝ) < (1 + γ) ^ 2 := by nlinarith [hγ.1]
  obtain ⟨N, T₀, R, M, C_W, E, W, hN, hR, hM, hCW, hae_M, hE_open, _, hW_bd, hE_prob, hE_err⟩ :=
    general_ESN_approximation_theorem_sq hD hsupp hV_c hV_m hV_L2 (div_pos hε hden) hδ
  refine ⟨N, T₀, R, M, C_W, E, W, hN, hR, hM, hCW, hae_M, hE_open, hW_bd, hE_prob, fun ω hω ↦ ?_⟩
  let H_lp := procESNOutputLpMeas hD hsupp ω (W ω)
  rw [bellmanRes, ← norm_sq_procESN_sub_lpMeas hD hsupp ω (W ω) Filter.EventuallyEq.rfl]
  have hlip : ‖bellmanOperator μ hstat γ R_lp H_lp - V_lp‖ ≤ γ * ‖H_lp - V_lp‖ := by
    have h := (contractingWith_bellmanOperator hstat hγ.1 hγ.2 R_lp).dist_le_mul H_lp V_lp
    rwa [bellmanOperator_valueFunctional hstat hγ.1 hγ.2 R_lp, dist_eq_norm, dist_eq_norm] at h
  have htri : ‖H_lp - bellmanOperator μ hstat γ R_lp H_lp‖ ≤ (1 + γ) * ‖H_lp - V_lp‖ := by
    have h1 := (norm_add_le (H_lp - V_lp) (V_lp - bellmanOperator μ hstat γ R_lp H_lp)).trans_eq
      (by rw [norm_sub_rev V_lp])
    rw [show (H_lp - V_lp) + (V_lp - bellmanOperator μ hstat γ R_lp H_lp) =
      H_lp - bellmanOperator μ hstat γ R_lp H_lp by abel] at h1; linarith
  exact ((pow_le_pow_left₀ (norm_nonneg _) htri 2).trans_eq (mul_pow _ _ 2)).trans_lt
    ((mul_lt_mul_of_pos_left ((norm_sq_procESN_sub_lpMeas hD hsupp ω (W ω) hV_ae).symm ▸
      hE_err ω hω) hden).trans_eq (mul_div_cancel₀ ε hden.ne'))

private lemma offline_q_learning_deterministic_core (herg : IsErgodicProcess μ)
    {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) (hdet : γ = 0 ∨ IsDeterministicProcess μ)
    {R_target : SeqSpace d → ℝ} (hR_c : IsCausalFunctional R_target) (hR_m : Measurable R_target)
    (hR_L2 : MemLp R_target 2 μ) {ε δ : ℝ} (hε : 0 < ε) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (N T₀ : ℕ) (R M lamStar : ℝ), 0 < N ∧ 0 < R ∧ 0 < M ∧ 0 < lamStar ∧
      (∀ k : ℤ, ∀ᵐ z ∂μ, ‖pastWindowVec d T₀ ((timeShift d ^ k) z)‖ ≤ M) ∧
      (∀ᵐ z ∂μ, ∃ L₀ : ℕ, ∀ ℓ : ℕ, L₀ ≤ ℓ → 0 < ℓ → ∀ lam ∈ Set.Ioo (0 : ℝ) lamStar,
        1 - δ ≤ (procWeightMeasure d N T₀ R M).real {ω : ProcSampleSpace d N T₀ |
          bellmanRes hD hsupp herg.isStationaryProcess γ hR_c hR_m hR_L2 ω
            (empTikhonovMinimizer (tdFeature d N T₀ γ ω) R_target ℓ lam z) < ε}) ∧
      (∃ L₀ : ℕ, 1 - δ ≤ ((procWeightMeasure d N T₀ R M).prod μ).real
        {p : ProcSampleSpace d N T₀ × SeqSpace d |
          ∀ ℓ : ℕ, L₀ ≤ ℓ → 0 < ℓ → ∀ lam ∈ Set.Ioo (0 : ℝ) lamStar,
            bellmanRes hD hsupp herg.isStationaryProcess γ hR_c hR_m hR_L2 p.1
              (empTikhonovMinimizer (tdFeature d N T₀ γ p.1) R_target ℓ lam p.2) < ε}) := by
  let hstat := herg.isStationaryProcess
  obtain ⟨N, T₀, R, M, C_W, E, W, hN, hR, hM, _, hae_M, hE_open, hW_bd, hE_prob, hE_bell⟩ :=
    bellman_residual_approx_from_value hD hsupp hstat hγ hR_c hR_m hR_L2 (half_pos hε) hδ
  have hprob_ω := isProbabilityMeasure_procWeightMeasure d N T₀ hR M
  have htd_eq : ∀ ω W_vec, popLoss μ (tdFeature d N T₀ γ ω) R_target W_vec =
      bellmanRes hD hsupp hstat γ hR_c hR_m hR_L2 ω W_vec := fun ω W_vec ↦ by
    rw [popLoss_tdFeature_eq_tdPopLoss hD hsupp hstat γ hR_c hR_m hR_L2, tdPopLoss_def,
      bellmanRes, ← norm_sq_procESN_sub_lpMeas hD hsupp ω W_vec Filter.EventuallyEq.rfl,
      td_loss_eq_bellman_residual_add_condVar hstat γ]
    rcases hdet with rfl | hd
    · simp
    · rw [hd hstat (procESNOutputLpMeas hD hsupp ω W_vec), sub_self, norm_zero]; simp
  obtain ⟨lamStar, hlamStar, hae_z, hjoint⟩ :=
    fubini_tikhonov_bridge herg (measurable_tdFeature_uncurry N T₀ γ)
      (memLp_tdFeature hD hsupp hstat γ) hR_m hR_L2 hE_open.measurableSet hW_bd (half_pos hε)
      hE_prob fun ω hω ↦ (htd_eq ω (W ω)).symm ▸ hE_bell ω hω
  exact ⟨N, T₀, R, M, lamStar, hN, hR, hM, hlamStar, hae_M,
    by simpa only [htd_eq, add_halves] using hae_z, by simpa only [htd_eq, add_halves] using hjoint⟩

/-! #### Main offline learning theorems (Theorems 3.6 and 3.4 + stochastic generalizations) -/

/-- **Theorem 3.6 (Repaired Offline Q-Learning / Value-Function Approximation, per-realization
form, `main.tex:696-798`).** Under `γ = 0 ∨ IsDeterministicProcess μ`, the empirical Tikhonov TD
minimizer `W*_ℓ` achieves Bellman residual `< ε` with `procWeightMeasure`-probability `≥ 1 - δ`
for `μ`-almost every trajectory `z` and all sufficiently large `ℓ` and small `lam ∈ (0, λ*)`. -/
theorem offline_q_learning_deterministic (herg : IsErgodicProcess μ)
    {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) (hdet : γ = 0 ∨ IsDeterministicProcess μ)
    {R_target : SeqSpace d → ℝ} (hR_causal : IsCausalFunctional R_target)
    (hR_meas : Measurable R_target) (hR_L2 : MemLp R_target 2 μ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (N T₀ : ℕ) (R M : ℝ), 0 < N ∧ 0 < R ∧ 0 < M ∧
      (∀ k : ℤ, ∀ᵐ z ∂μ, ‖pastWindowVec d T₀ ((timeShift d ^ k) z)‖ ≤ M) ∧
      ∀ᵐ z ∂μ, ∃ (lamStar : ℝ) (L₀ : ℕ), 0 < lamStar ∧
        ∀ ℓ : ℕ, L₀ ≤ ℓ → 0 < ℓ → ∀ lam ∈ Set.Ioo (0 : ℝ) lamStar,
          1 - δ ≤ (procWeightMeasure d N T₀ R M).real {ω : ProcSampleSpace d N T₀ |
            let Wstar := empTikhonovMinimizer (tdFeature d N T₀ γ ω) R_target ℓ lam z
            ∫ y, (esnOutputFunctional (procESNParams d N T₀ ω.1 ω.2)
                (procESN_hasCausalESP d N T₀ ω.1 ω.2) Wstar y -
              ((bellmanOperator μ herg.isStationaryProcess γ
                (toLpMeasOfCausal hR_causal hR_meas hR_L2)
                (procESNOutputLpMeas hD hsupp ω Wstar) : Lp ℝ 2 μ) :
                SeqSpace d → ℝ) y) ^ 2 ∂μ < ε} := by
  obtain ⟨N, T₀, R, M, lamStar, hN, hR, hM, hlamStar, hae_M, hae_z, _⟩ :=
    offline_q_learning_deterministic_core hD hsupp herg hγ hdet hR_causal hR_meas hR_L2 hε hδ
  exact ⟨N, T₀, R, M, hN, hR, hM, hae_M, by
    filter_upwards [hae_z] with z ⟨L₀, hL₀⟩; exact ⟨lamStar, L₀, hlamStar, hL₀⟩⟩

/-- **Theorem 3.6 (Repaired Offline Q-Learning, joint-probability form with deterministic
`(λ*, L₀)`).** -/
theorem offline_q_learning_deterministic_joint (herg : IsErgodicProcess μ)
    {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) (hdet : γ = 0 ∨ IsDeterministicProcess μ)
    {R_target : SeqSpace d → ℝ} (hR_causal : IsCausalFunctional R_target)
    (hR_meas : Measurable R_target) (hR_L2 : MemLp R_target 2 μ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (N T₀ : ℕ) (R M lamStar : ℝ) (L₀ : ℕ), 0 < N ∧ 0 < R ∧ 0 < M ∧ 0 < lamStar ∧
      (∀ k : ℤ, ∀ᵐ z ∂μ, ‖pastWindowVec d T₀ ((timeShift d ^ k) z)‖ ≤ M) ∧
      1 - δ ≤ ((procWeightMeasure d N T₀ R M).prod μ).real
        {p : ProcSampleSpace d N T₀ × SeqSpace d |
          ∀ ℓ : ℕ, L₀ ≤ ℓ → 0 < ℓ → ∀ lam ∈ Set.Ioo (0 : ℝ) lamStar,
            let Wstar := empTikhonovMinimizer (tdFeature d N T₀ γ p.1) R_target ℓ lam p.2
            ∫ y, (esnOutputFunctional (procESNParams d N T₀ p.1.1 p.1.2)
                (procESN_hasCausalESP d N T₀ p.1.1 p.1.2) Wstar y -
              ((bellmanOperator μ herg.isStationaryProcess γ
                (toLpMeasOfCausal hR_causal hR_meas hR_L2)
                (procESNOutputLpMeas hD hsupp p.1 Wstar) : Lp ℝ 2 μ) :
                SeqSpace d → ℝ) y) ^ 2 ∂μ < ε} := by
  obtain ⟨N, T₀, R, M, lamStar, hN, hR, hM, hlamStar, hae_M, _, L₀, hjoint⟩ :=
    offline_q_learning_deterministic_core hD hsupp herg hγ hdet hR_causal hR_meas hR_L2 hε hδ
  exact ⟨N, T₀, R, M, lamStar, L₀, hN, hR, hM, hlamStar, hae_M, hjoint⟩

private lemma bellman_zero_integral_eq {N T₀ : ℕ} (hstat : IsStationaryProcess μ)
    {R_target : SeqSpace d → ℝ} (hR_c : IsCausalFunctional R_target) (hR_m : Measurable R_target)
    (hR_L2 : MemLp R_target 2 μ) (ω : ProcSampleSpace d N T₀)
    (W_vec : EuclideanSpace ℝ (Fin (esnDim d N T₀))) :
    bellmanRes hD hsupp hstat 0 hR_c hR_m hR_L2 ω W_vec =
      ∫ y, (procOut ω W_vec y - R_target y) ^ 2 ∂μ := by
  rw [bellmanRes, show bellmanOperator μ hstat 0 (toLpMeasOfCausal hR_c hR_m hR_L2)
    (procESNOutputLpMeas hD hsupp ω W_vec) = toLpMeasOfCausal hR_c hR_m hR_L2 by
    simp [bellmanOperator_def]]
  exact integral_congr_ae <| by
    filter_upwards [hR_L2.coeFn_toLp] with y hy
    change (_ - ((hR_L2.toLp R_target : SeqSpace d → ℝ) y)) ^ 2 = _; rw [hy]

/-- **Theorem 3.4 (Generalised Training Theorem, `main.tex:520-533`).** Deduced directly from
`offline_q_learning_deterministic` at `γ = 0` (`main.tex:602-604`), valid for ALL compactly
supported stationary ergodic processes (stochastic or deterministic). -/
theorem generalised_training_theorem (herg : IsErgodicProcess μ)
    {R_target : SeqSpace d → ℝ} (hR_causal : IsCausalFunctional R_target)
    (hR_meas : Measurable R_target) (hR_L2 : MemLp R_target 2 μ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (N T₀ : ℕ) (R M : ℝ), 0 < N ∧ 0 < R ∧ 0 < M ∧
      (∀ k : ℤ, ∀ᵐ z ∂μ, ‖pastWindowVec d T₀ ((timeShift d ^ k) z)‖ ≤ M) ∧
      ∀ᵐ z ∂μ, ∃ (lamStar : ℝ) (L₀ : ℕ), 0 < lamStar ∧
        ∀ ℓ : ℕ, L₀ ≤ ℓ → 0 < ℓ → ∀ lam ∈ Set.Ioo (0 : ℝ) lamStar,
          1 - δ ≤ (procWeightMeasure d N T₀ R M).real {ω : ProcSampleSpace d N T₀ |
            let Wstar := empTikhonovMinimizer (procFullState d N T₀ ω.1 ω.2) R_target ℓ lam z
            ∫ y, (esnOutputFunctional (procESNParams d N T₀ ω.1 ω.2)
              (procESN_hasCausalESP d N T₀ ω.1 ω.2) Wstar y - R_target y) ^ 2 ∂μ < ε} := by
  obtain ⟨N, T₀, R, M, hN, hR, hM, hae_M, hmain⟩ :=
    offline_q_learning_deterministic hD hsupp herg (γ := 0) ⟨le_rfl, zero_lt_one⟩ (Or.inl rfl)
      hR_causal hR_meas hR_L2 hε hδ
  refine ⟨N, T₀, R, M, hN, hR, hM, hae_M, ?_⟩
  filter_upwards [hmain] with z ⟨lamStar, L₀, hlamStar, hL₀⟩
  exact ⟨lamStar, L₀, hlamStar, fun ℓ hℓ hpos lam hlam ↦ by
    simpa only [tdFeature_zero d N T₀, bellman_zero_integral_eq hD hsupp herg.isStationaryProcess
      hR_causal hR_meas hR_L2] using hL₀ ℓ hℓ hpos lam hlam⟩

/-- **Theorem 3.4 (Generalised Training Theorem, joint-probability form with deterministic
`(λ*, L₀)`).** Deduced directly from `offline_q_learning_deterministic_joint` at `γ = 0`. -/
theorem generalised_training_theorem_joint (herg : IsErgodicProcess μ)
    {R_target : SeqSpace d → ℝ} (hR_causal : IsCausalFunctional R_target)
    (hR_meas : Measurable R_target) (hR_L2 : MemLp R_target 2 μ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (N T₀ : ℕ) (R M lamStar : ℝ) (L₀ : ℕ), 0 < N ∧ 0 < R ∧ 0 < M ∧ 0 < lamStar ∧
      (∀ k : ℤ, ∀ᵐ z ∂μ, ‖pastWindowVec d T₀ ((timeShift d ^ k) z)‖ ≤ M) ∧
      1 - δ ≤ ((procWeightMeasure d N T₀ R M).prod μ).real
        {p : ProcSampleSpace d N T₀ × SeqSpace d |
          ∀ ℓ : ℕ, L₀ ≤ ℓ → 0 < ℓ → ∀ lam ∈ Set.Ioo (0 : ℝ) lamStar,
            let Wstar := empTikhonovMinimizer (procFullState d N T₀ p.1.1 p.1.2) R_target ℓ lam p.2
            ∫ y, (esnOutputFunctional (procESNParams d N T₀ p.1.1 p.1.2)
              (procESN_hasCausalESP d N T₀ p.1.1 p.1.2) Wstar y - R_target y) ^ 2 ∂μ < ε} := by
  obtain ⟨N, T₀, R, M, lamStar, L₀, hN, hR, hM, hlamStar, hae_M, hjoint⟩ :=
    offline_q_learning_deterministic_joint hD hsupp herg (γ := 0) ⟨le_rfl, zero_lt_one⟩
      (Or.inl rfl) hR_causal hR_meas hR_L2 hε hδ
  exact ⟨N, T₀, R, M, lamStar, L₀, hN, hR, hM, hlamStar, hae_M, by
    simpa only [tdFeature_zero d N T₀, bellman_zero_integral_eq hD hsupp herg.isStationaryProcess
      hR_causal hR_meas hR_L2] using hjoint⟩

/-- **General Stochastic Theorem 3.6 (TD-loss optimality).** For ANY compactly supported
stationary ergodic process `μ` and ANY `γ ∈ [0, 1)`, the empirical Tikhonov TD minimizer `W*_ℓ`
achieves population TD loss within `ε` of `⨅ H ∈ L²(ℱ₀), ‖H - γ (H ∘ T) - R‖²` with
`procWeightMeasure`-probability `≥ 1 - δ`. -/
theorem offline_q_learning_td_loss_optimal (herg : IsErgodicProcess μ)
    {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) {R_target : SeqSpace d → ℝ}
    (hR_causal : IsCausalFunctional R_target) (hR_meas : Measurable R_target)
    (hR_L2 : MemLp R_target 2 μ) {ε δ : ℝ} (hε : 0 < ε) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (N T₀ : ℕ) (R M : ℝ), 0 < N ∧ 0 < R ∧ 0 < M ∧
      (∀ k : ℤ, ∀ᵐ z ∂μ, ‖pastWindowVec d T₀ ((timeShift d ^ k) z)‖ ≤ M) ∧
      ∀ᵐ z ∂μ, ∃ (lamStar : ℝ) (L₀ : ℕ), 0 < lamStar ∧
        ∀ ℓ : ℕ, L₀ ≤ ℓ → 0 < ℓ → ∀ lam ∈ Set.Ioo (0 : ℝ) lamStar,
          1 - δ ≤ (procWeightMeasure d N T₀ R M).real {ω : ProcSampleSpace d N T₀ |
            let Wstar := empTikhonovMinimizer (tdFeature d N T₀ γ ω) R_target ℓ lam z
            ∫ y, (esnOutputFunctional (procESNParams d N T₀ ω.1 ω.2)
                  (procESN_hasCausalESP d N T₀ ω.1 ω.2) Wstar y -
                γ * esnOutputFunctional (procESNParams d N T₀ ω.1 ω.2)
                  (procESN_hasCausalESP d N T₀ ω.1 ω.2) Wstar (timeShift d y) -
                R_target y) ^ 2 ∂μ < (⨅ H : lpMeas ℝ ℝ (pastSigmaAlgebra d) 2 μ,
                tdPopLoss μ herg.isStationaryProcess γ
                  (toLpMeasOfCausal hR_causal hR_meas hR_L2) H) + ε} := by
  let hstat := herg.isStationaryProcess; let R_lp := toLpMeasOfCausal hR_causal hR_meas hR_L2
  let optTD : ℝ := ⨅ H : lpMeas ℝ ℝ (pastSigmaAlgebra d) 2 μ, tdPopLoss μ hstat γ R_lp H
  obtain ⟨_, ⟨H_opt, rfl⟩, hH_opt⟩ := exists_lt_of_csInf_lt
    (⟨_, 0, rfl⟩ : (Set.range (tdPopLoss μ hstat γ R_lp)).Nonempty)
    (by linarith : optTD < optTD + ε / 4)
  obtain ⟨H_fun, hH_c, hH_m, hH_L2, hH_ae⟩ := exists_causal_measurable_rep H_opt
  let L_opt : Lp ℝ 2 μ := H_opt.1 - γ • shiftOp hstat H_opt.1 - R_lp.1
  obtain ⟨η, hη_pos, hη_bd⟩ := Metric.eventually_nhds_iff.mp
    ((show Continuous (fun t : ℝ ↦ (‖L_opt‖ + (1 + γ) * t) ^ 2) by fun_prop).tendsto 0 |>.eventually
      (by simpa using gt_mem_nhds (by linarith : ‖L_opt‖ ^ 2 < ‖L_opt‖ ^ 2 + ε / 4)))
  obtain ⟨N, T₀, R, M, C_W, E, W, hN, hR, hM, _, hae_M, hE_open, _, hW_bd, hE_prob, hE_err⟩ :=
    general_ESN_approximation_theorem_open hD hsupp hH_c hH_m hH_L2 (half_pos hη_pos) hδ
  have hprob_ω := isProbabilityMeasure_procWeightMeasure d N T₀ hR M
  have hE_loss : ∀ ω ∈ E, popLoss μ (tdFeature d N T₀ γ ω) R_target (W ω) < optTD + ε / 2 := by
    intro ω hω; let H_lp := procESNOutputLpMeas hD hsupp ω (W ω)
    rw [popLoss_tdFeature_eq_tdPopLoss hD hsupp hstat γ hR_causal hR_meas hR_L2, tdPopLoss_def]
    have hdist : ‖H_lp - H_opt‖ < η / 2 := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_procESN_sub_lpMeas hD hsupp ω (W ω) hH_ae]
      exact hE_err ω hω
    have hdiff : ‖(H_lp.1 - γ • shiftOp hstat H_lp.1 - R_lp.1) - L_opt‖ ≤
        (1 + γ) * ‖H_lp - H_opt‖ := by
      rw [show (H_lp.1 - γ • shiftOp hstat H_lp.1 - R_lp.1) - L_opt =
          (H_lp.1 - H_opt.1) - γ • shiftOp hstat (H_lp.1 - H_opt.1) by
        dsimp only [L_opt]; rw [map_sub, smul_sub]; abel]
      exact (norm_sub_le _ _).trans_eq (by
        rw [norm_smul, Real.norm_of_nonneg hγ.1, LinearIsometry.norm_map]
        change ‖H_lp - H_opt‖ + γ * ‖H_lp - H_opt‖ = _; ring)
    have hle : ‖H_lp.1 - γ • shiftOp hstat H_lp.1 - R_lp.1‖ ≤ ‖L_opt‖ + (1 + γ) * (η / 2) :=
      (by simpa [add_sub_cancel] using
        norm_add_le L_opt ((H_lp.1 - γ • shiftOp hstat H_lp.1 - R_lp.1) - L_opt)
        : ‖H_lp.1 - γ • shiftOp hstat H_lp.1 - R_lp.1‖ ≤ _).trans
        (add_le_add le_rfl (hdiff.trans (mul_le_mul_of_nonneg_left hdist.le (by linarith [hγ.1]))))
    have hlt := (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_lt (hη_bd (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hη_pos)]; linarith))
    change _ < _; exact hlt.trans (by change tdPopLoss μ hstat γ R_lp H_opt + ε / 4 < _; linarith)
  obtain ⟨lamStar, hlamStar, hae_z, _⟩ := fubini_tikhonov_bridge herg
    (measurable_tdFeature_uncurry N T₀ γ) (memLp_tdFeature hD hsupp hstat γ) hR_meas hR_L2
    hE_open.measurableSet hW_bd (half_pos hε) hE_prob hE_loss
  have hpop_eq : ∀ ω W_vec, popLoss μ (tdFeature d N T₀ γ ω) R_target W_vec =
      ∫ y, (procOut ω W_vec y - γ * procOut ω W_vec (timeShift d y) - R_target y) ^ 2 ∂μ :=
    fun ω W_vec ↦ by
      rw [popLoss_def]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
        simp [tdFeature_def, esnOutputFunctional_apply, esnFunctional_procESN_eq, inner_sub_right,
          real_inner_smul_right])
  refine ⟨N, T₀, R, M, hN, hR, hM, hae_M, ?_⟩; filter_upwards [hae_z] with z ⟨L₀, hL₀⟩
  exact ⟨lamStar, L₀, hlamStar, fun ℓ hℓ hpos lam hlam ↦ by
    simpa only [hpop_eq, show optTD + ε / 2 + ε / 2 = optTD + ε by ring] using
      hL₀ ℓ hℓ hpos lam hlam⟩

/-- **General Stochastic Theorem 3.6 (Bellman-residual regression).** For ANY compactly supported
stationary ergodic process `μ` and ANY `γ ∈ [0, 1)`, minimizing the empirical Tikhonov objective
with `bellmanFeature μ N T₀ γ ω` (which agrees `μ`-a.e. with `H_ω(z) - γ μ[H_ω ∘ T | ℱ₀](z)`)
achieves Bellman residual `< ε` with `procWeightMeasure`-probability `≥ 1 - δ`. -/
theorem offline_q_learning_bellman_residual (herg : IsErgodicProcess μ)
    {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) {R_target : SeqSpace d → ℝ}
    (hR_causal : IsCausalFunctional R_target) (hR_meas : Measurable R_target)
    (hR_L2 : MemLp R_target 2 μ) {ε δ : ℝ} (hε : 0 < ε) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (N T₀ : ℕ) (R M : ℝ), 0 < N ∧ 0 < R ∧ 0 < M ∧
      (∀ k : ℤ, ∀ᵐ z ∂μ, ‖pastWindowVec d T₀ ((timeShift d ^ k) z)‖ ≤ M) ∧
      ∀ᵐ z ∂μ, ∃ (lamStar : ℝ) (L₀ : ℕ), 0 < lamStar ∧
        ∀ ℓ : ℕ, L₀ ≤ ℓ → 0 < ℓ → ∀ lam ∈ Set.Ioo (0 : ℝ) lamStar,
          1 - δ ≤ (procWeightMeasure d N T₀ R M).real {ω : ProcSampleSpace d N T₀ |
            let Wstar := empTikhonovMinimizer (bellmanFeature μ N T₀ γ ω) R_target ℓ lam z
            ∫ y, (esnOutputFunctional (procESNParams d N T₀ ω.1 ω.2)
                (procESN_hasCausalESP d N T₀ ω.1 ω.2) Wstar y -
              ((bellmanOperator μ herg.isStationaryProcess γ
                (toLpMeasOfCausal hR_causal hR_meas hR_L2)
                (procESNOutputLpMeas hD hsupp ω Wstar) : Lp ℝ 2 μ) :
                SeqSpace d → ℝ) y) ^ 2 ∂μ < ε} := by
  let hstat := herg.isStationaryProcess
  obtain ⟨N, T₀, R, M, C_W, E, W, hN, hR, hM, _, hae_M, hE_open, hW_bd, hE_prob, hE_bell⟩ :=
    bellman_residual_approx_from_value hD hsupp hstat hγ hR_causal hR_meas hR_L2 (half_pos hε) hδ
  have hprob_ω := isProbabilityMeasure_procWeightMeasure d N T₀ hR M
  have hpop_eq : ∀ ω W_vec, popLoss μ (bellmanFeature μ N T₀ γ ω) R_target W_vec =
      bellmanRes hD hsupp hstat γ hR_causal hR_meas hR_L2 ω W_vec := fun ω W_vec ↦ by
    let R_lp := toLpMeasOfCausal hR_causal hR_meas hR_L2
    let H_lp := procESNOutputLpMeas hD hsupp ω W_vec
    have hs_int : Integrable (fun y ↦ procFullState d N T₀ ω.1 ω.2 (timeShift d y)) μ :=
      ((memLp_procFullState_of_supportedIn_isCompact hD hsupp ω).comp_measurePreserving
        hstat.measurePreserving).integrable one_le_two
    rw [popLoss_def, bellmanRes]; refine integral_congr_ae ?_
    filter_upwards [bellmanOperator_coeFn hstat γ R_lp H_lp, hR_L2.coeFn_toLp,
      condExp_congr_ae (m := pastSigmaAlgebra d) (hstat.measurePreserving.quasiMeasurePreserving
        |>.ae_eq_comp (procESNOutputLpMeas_ae_inner hD hsupp ω W_vec)),
      ProbabilityTheory.condExp_ae_eq_integral_condExpKernel (pastSigmaAlgebra_le d)
        ((innerSL ℝ W_vec).integrable_comp hs_int),
      hs_int.condExpKernel_ae (m := pastSigmaAlgebra d)] with z hbell hR hcc hck hki
    have hcomm := ((innerSL ℝ W_vec).integral_comp_comm hki).symm
    simp only [innerSL_apply_apply] at hcomm
    have hR' : (R_lp.1 : SeqSpace d → ℝ) z = R_target z := hR
    have hcc' : μ[fun y ↦ (H_lp.1 : SeqSpace d → ℝ) (timeShift d y) | pastSigmaAlgebra d] z =
        μ[fun y ↦ inner ℝ W_vec (procFullState d N T₀ ω.1 ω.2 (timeShift d y)) |
          pastSigmaAlgebra d] z := hcc
    have hck' : μ[fun y ↦ inner ℝ W_vec (procFullState d N T₀ ω.1 ω.2 (timeShift d y)) |
        pastSigmaAlgebra d] z = ∫ y, inner ℝ W_vec (procFullState d N T₀ ω.1 ω.2 (timeShift d y))
          ∂ProbabilityTheory.condExpKernel μ (pastSigmaAlgebra d) z := hck
    rw [hbell, hR', hcc', hck', bellmanFeature, inner_sub_right, real_inner_smul_right]
    simp only [hcomm, esnOutputFunctional_apply, esnFunctional_procESN_eq]; ring
  obtain ⟨lamStar, hlamStar, hae_z, _⟩ := fubini_tikhonov_bridge herg
    (measurable_bellmanFeature_uncurry μ N T₀ γ) (memLp_bellmanFeature hD hsupp hstat γ) hR_meas
    hR_L2 hE_open.measurableSet hW_bd (half_pos hε) hE_prob fun ω hω ↦
      (hpop_eq ω (W ω)).symm ▸ hE_bell ω hω
  refine ⟨N, T₀, R, M, hN, hR, hM, hae_M, ?_⟩; filter_upwards [hae_z] with z ⟨L₀, hL₀⟩
  exact ⟨lamStar, L₀, hlamStar, fun ℓ hℓ hpos lam hlam ↦ by
    simpa only [hpop_eq, add_halves] using hL₀ ℓ hℓ hpos lam hlam⟩

end OfflineLearning

end

end Papers.arxiv_2102_06258
