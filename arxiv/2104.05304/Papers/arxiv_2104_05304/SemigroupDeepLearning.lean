module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arian Bërdëllima, Gabriele Steidl, "On
   α-Firmly Nonexpansive Operators in r-Uniformly Convex Spaces", arXiv:2104.05304v3,
   https://arxiv.org/abs/2104.05304, DOI: https://doi.org/10.1007/s00025-021-01481-8. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.Topology.MetricSpace.Contracting
public import PaperLib.Analysis.PorousMedium.CrandallLiggett
public import Papers.arxiv_2104_05304.AlphaFirmlyNonexpansive
public import Papers.arxiv_2104_05304.FixedPointConvergence

/-!
# Deep Learning on $\ell^p$ and Nonlinear Semigroup Theory (`arXiv:2104.05304v3`)

This module formalizes Subsections 6.1 and 6.2 of Section 6 of
Arian Bërdëllima and Gabriele Steidl, *On $\alpha$-Firmly Nonexpansive Operators in $r$-Uniformly
Convex Spaces* (`arXiv:2104.05304v3`), proved under standard Lean axioms:

1. **Subsection 6.1 (Deep Learning on $\ell^p$)**: stable activations (`IsStableActivation`),
   $(1 / 2)$-averaged equivalence (`monotone_and_lipschitzWith_one_iff_isAlphaAveraged_half`),
   ReLU (`isStableActivation_relu`), $\ell^p$ lifting (`lpMapActivation`), and depth-$d$ neural
   networks (`layeredNeuralNet`, `neuralNetLayers`, `isAlphaFirmlyNonexpansive_lpAffineNeuralNet`).
2. **Subsection 6.2 (Semigroup Theory)**: contraction step `resolventStepMap`, Banach resolvent
   `nonexpansiveResolvent` ($R_0 x = x$), Proposition 6.1 (`\label{prop:resolvent}`,
   `isBruckFirmlyNonexpansive_nonexpansiveResolvent`,
   `isAlphaFirmlyNonexpansive_nonexpansiveResolvent`), $\mathrm{Fix}\,R_\lambda = \mathrm{Fix}\,F$
   (`fixedPoints_nonexpansiveResolvent_eq`), weak/metric-projection convergence of proximal
   resolvent iterates `(R_λ)^[n] x₀` to an element of $\mathrm{Fix}\,F$, Euler iterates
   `resolventEulerApprox`, and `PorousMedium.crandallLiggettSemigroup` (`nonexpansiveSemigroup`)
   with uniform convergence on $[0, M]$, strong continuity, semigroup law, and nonexpansivity.

## Source correspondence

* `fne_Berdellima--Steidl.tex`:
  - Subsection 6.1 (lines 1005–1030): `IsStableActivation`,
    `monotone_and_lipschitzWith_one_iff_isAlphaAveraged_half`, `isStableActivation_relu`,
    `lpMapActivation`, `isAlphaAveraged_lpMapActivation`,
    `isAlphaFirmlyNonexpansive_lpMapActivation`, `layeredNeuralNet`, `neuralNetLayers`,
    `layeredNeuralNet_eq_operatorFinComp`, `neuralNetAlpha`,
    `isAlphaFirmlyNonexpansive_layeredNeuralNet`, `isAlphaFirmlyNonexpansive_lpAffineNeuralNet`,
    `exists_isAlphaFirmlyNonexpansive_lpAffineNeuralNet`, `exists_lpAffineReLUNet_witness`.
  - Subsection 6.2 (lines 1034–1110):
    `resolventStepMap`, `contractingWith_resolventStepMap`, `nonexpansiveResolvent`,
    `nonexpansiveResolvent_zero`, `nonexpansiveResolvent_eq`, `eq_nonexpansiveResolvent_iff`,
    `lipschitzWith_one_nonexpansiveResolvent`, `isBruckFirmlyNonexpansive_nonexpansiveResolvent`,
    `isAlphaFirmlyNonexpansive_nonexpansiveResolvent`, `fixedPoints_nonexpansiveResolvent_eq`,
    `existsUnique_fixedPoint_weak_and_metricProj_tendsto_nonexpansiveResolvent`,
    `exists_isWeakSeqClusterPt_nonexpansiveResolvent`,
    `existsUnique_fixedPoint_tendsto_toWeakSpace_nonexpansiveResolvent`,
    `resolventEulerApprox`, `isAlphaFirmlyNonexpansive_resolventEulerApprox`,
    `isAccretiveResolvent_nonexpansiveResolvent`, `hasBoundedGeneratorAt_nonexpansiveResolvent`,
    `accretiveDomain_nonexpansiveResolvent`, `nonexpansiveSemigroup`,
    `tendsto_resolventEulerApprox`, `tendstoUniformlyOn_resolventEulerApprox_Icc`,
    `continuousOn_nonexpansiveSemigroup`, `tendsto_nonexpansiveSemigroup_nhdsWithin_Ioi_zero`,
    `nonexpansiveSemigroup_apply_nonexpansiveSemigroup`, `norm_nonexpansiveSemigroup_sub_le`,
    `nonexpansiveSemigroup_isStronglyContinuousNonexpansiveSemigroup`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_05304

open Filter Metric NormedSpace Real Set
open scoped ENNReal NNReal Topology

/-! ### Subsection 6.1: Stable activations, $\ell^p$ liftings, and layered neural networks -/

section DeepLearning

/-- A scalar activation `σ` is **stable** if it is monotone, $1$-Lipschitz, and `σ 0 = 0`. -/
def IsStableActivation (σ : ℝ → ℝ) : Prop := Monotone σ ∧ LipschitzWith 1 σ ∧ σ 0 = 0

/-- Definitional formula for `IsStableActivation`. -/
theorem isStableActivation_def (σ : ℝ → ℝ) :
    IsStableActivation σ = (Monotone σ ∧ LipschitzWith 1 σ ∧ σ 0 = 0) := by rfl

/-- Unfolding characterization of `IsStableActivation`. -/
@[simp, grind =] theorem isStableActivation_iff {σ : ℝ → ℝ} :
    IsStableActivation σ ↔ Monotone σ ∧ LipschitzWith 1 σ ∧ σ 0 = 0 := Iff.rfl

/-- Every stable scalar activation function satisfies `‖σ t‖ ≤ ‖t‖` for all `t : ℝ`. -/
theorem IsStableActivation.norm_apply_le_norm {σ : ℝ → ℝ} (hσ : IsStableActivation σ) (t : ℝ) :
    ‖σ t‖ ≤ ‖t‖ := by
  obtain ⟨_, hlip, h0⟩ := isStableActivation_iff.mp hσ
  simpa [dist_eq_norm, h0] using hlip.dist_le_mul t 0

private lemma lipschitzWith_one_two_mul_sub_id {σ : ℝ → ℝ} (hmono : Monotone σ)
    (hlip : LipschitzWith 1 σ) : LipschitzWith 1 (fun t : ℝ ↦ 2 * σ t - t) := by
  have bound_le {a b : ℝ} (hab : a ≤ b) : |(2 * σ b - b) - (2 * σ a - a)| ≤ b - a := by
    have h0 : 0 ≤ σ b - σ a := sub_nonneg.mpr (hmono hab)
    have hd : |σ b - σ a| ≤ |b - a| := by simpa [Real.dist_eq] using hlip.dist_le_mul b a
    rw [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr hab)] at hd
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [lipschitzWith_iff_dist_le_mul]; intro x y; simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  rcases le_total y x with hyx | hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]; exact bound_le hyx
  · rw [abs_sub_comm (2 * σ x - x), abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact bound_le hxy

/-- A scalar function `σ : ℝ → ℝ` is monotone and $1$-Lipschitz iff `σ` is $(1 / 2)$-averaged. -/
theorem monotone_and_lipschitzWith_one_iff_isAlphaAveraged_half {σ : ℝ → ℝ} :
    (Monotone σ ∧ LipschitzWith 1 σ) ↔ IsAlphaAveraged (1 / 2) σ := by
  constructor
  · rintro ⟨hmono, hlip⟩; rw [isAlphaAveraged_iff]
    refine ⟨⟨by norm_num, by norm_num⟩, fun t ↦ 2 * σ t - t,
      lipschitzWith_one_two_mul_sub_id hmono hlip, fun t ↦ by simp only [smul_eq_mul]; ring⟩
  · intro havg; refine ⟨?_, havg.lipschitzWith_one⟩
    obtain ⟨_, R, hR, hσR⟩ := isAlphaAveraged_iff.mp havg; intro a b hab
    have hd : |R b - R a| ≤ |b - a| := by simpa [Real.dist_eq] using hR.dist_le_mul b a
    rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hd
    have hdiff : σ b - σ a = ((b - a) + (R b - R a)) / 2 := by
      rw [hσR b, hσR a]; simp only [smul_eq_mul]; ring
    linarith [(abs_le.mp hd).1]

/-- Characterization of `IsStableActivation` via $(1 / 2)$-averagedness and `σ 0 = 0`. -/
theorem isStableActivation_iff_isAlphaAveraged_half {σ : ℝ → ℝ} :
    IsStableActivation σ ↔ IsAlphaAveraged (1 / 2) σ ∧ σ 0 = 0 := by
  rw [isStableActivation_iff, ← and_assoc, monotone_and_lipschitzWith_one_iff_isAlphaAveraged_half]

/-- The rectified linear unit `t ↦ max t 0` is a stable scalar activation function. -/
theorem isStableActivation_relu : IsStableActivation (fun t : ℝ ↦ max t 0) := by
  rw [isStableActivation_iff]; refine ⟨fun a b hab ↦ max_le_max_right 0 hab, ?_, max_self 0⟩
  simpa using (LipschitzWith.id.max (LipschitzWith.const (0 : ℝ)))

/-- Componentwise lifting of a stable scalar activation `σ` to `lp (fun _ : ι ↦ ℝ) p`. -/
def lpMapActivation {ι : Type*} (p : ℝ≥0∞) (σ : ℝ → ℝ) (hσ : IsStableActivation σ)
    (x : lp (fun _ : ι ↦ ℝ) p) : lp (fun _ : ι ↦ ℝ) p :=
  ⟨fun i ↦ σ (x i), (lp.memℓp x).mono' fun i ↦ hσ.norm_apply_le_norm (x i)⟩

/-- Definitional formula for `lpMapActivation`. -/
theorem lpMapActivation_def {ι : Type*} (p : ℝ≥0∞) (σ : ℝ → ℝ) (hσ : IsStableActivation σ)
    (x : lp (fun _ : ι ↦ ℝ) p) :
    lpMapActivation p σ hσ x =
      ⟨fun i ↦ σ (x i), (lp.memℓp x).mono' fun i ↦ hσ.norm_apply_le_norm (x i)⟩ := by rfl

/-- Coordinatewise evaluation of `lpMapActivation`. -/
@[simp, grind =] theorem lpMapActivation_apply {ι : Type*} (p : ℝ≥0∞) (σ : ℝ → ℝ)
    (hσ : IsStableActivation σ) (x : lp (fun _ : ι ↦ ℝ) p) (i : ι) :
    lpMapActivation p σ hσ x i = σ (x i) := by rfl

/-- At `0`, `lpMapActivation` maps `0` to `0`. -/
@[simp, grind =] theorem lpMapActivation_zero {ι : Type*} (p : ℝ≥0∞) (σ : ℝ → ℝ)
    (hσ : IsStableActivation σ) : lpMapActivation p σ hσ (0 : lp (fun _ : ι ↦ ℝ) p) = 0 := by
  ext i; exact (isStableActivation_iff.mp hσ).2.2

/-- For `1 ≤ p ≤ ∞`, `lpMapActivation p σ hσ` is $(1 / 2)$-averaged on `lp (fun _ : ι ↦ ℝ) p`. -/
theorem isAlphaAveraged_lpMapActivation {ι : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)] {σ : ℝ → ℝ}
    (hσ : IsStableActivation σ) : IsAlphaAveraged (1 / 2) (lpMapActivation (ι := ι) p σ hσ) := by
  obtain ⟨hmono, hlip, _⟩ := isStableActivation_iff.mp hσ
  have hR_scalar := lipschitzWith_one_two_mul_sub_id hmono hlip
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  let R_lp : lp (fun _ : ι ↦ ℝ) p → lp (fun _ : ι ↦ ℝ) p :=
    fun x ↦ (2 : ℝ) • lpMapActivation p σ hσ x - x
  rw [isAlphaAveraged_iff]
  refine ⟨⟨by norm_num, by norm_num⟩, R_lp, ?_, fun x ↦ by dsimp only [R_lp]; module⟩
  rw [lipschitzWith_iff_dist_le_mul]; intro x y; simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  refine lp.norm_mono hp0 fun i ↦ ?_
  change ‖(2 * σ (x i) - x i) - (2 * σ (y i) - y i)‖ ≤ ‖(x - y) i‖
  simpa [dist_eq_norm] using hR_scalar.dist_le_mul (x i) (y i)

/-- On `lp (fun _ : ι ↦ ℝ) p` equipped with `IsRUniformConvexWith`, `lpMapActivation` is
$(1 / 2)$-firmly nonexpansive. -/
theorem isAlphaFirmlyNonexpansive_lpMapActivation {ι : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {r c : ℝ} (hlp : IsRUniformConvexWith (lp (fun _ : ι ↦ ℝ) p) r c) {σ : ℝ → ℝ}
    (hσ : IsStableActivation σ) :
    IsAlphaFirmlyNonexpansive r c (1 / 2) (lpMapActivation (ι := ι) p σ hσ) :=
  (isAlphaAveraged_lpMapActivation hσ).isAlphaFirmlyNonexpansive hlp

/-- Clarkson regime (`2 ≤ p < ∞`): `lpMapActivation p σ hσ` is $(1 / 2)$-firmly nonexpansive. -/
theorem isAlphaFirmlyNonexpansive_lpMapActivation_clarkson {ι : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 ≤ p) (hp_top : p ≠ ∞) {σ : ℝ → ℝ} (hσ : IsStableActivation σ) :
    IsAlphaFirmlyNonexpansive p.toReal (4 / 2 ^ p.toReal) (1 / 2)
      (lpMapActivation (ι := ι) p σ hσ) :=
  isAlphaFirmlyNonexpansive_lpMapActivation (lp.isRUniformConvexWith hp hp_top) hσ

/-- Ball--Carlen--Lieb regime (`1 < p ≤ 2`): `lpMapActivation p σ hσ` is $(1 / 2)$-firmly
nonexpansive with `r = 2` and `c = 2 * (p.toReal - 1)`. -/
theorem isAlphaFirmlyNonexpansive_lpMapActivation_ballCarlenLieb {ι : Type*} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp1 : 1 < p) (hp2 : p ≤ 2) {σ : ℝ → ℝ} (hσ : IsStableActivation σ) :
    IsAlphaFirmlyNonexpansive 2 (2 * (p.toReal - 1)) (1 / 2)
      (lpMapActivation (ι := ι) p σ hσ) :=
  isAlphaFirmlyNonexpansive_lpMapActivation (lp.isRUniformConvexWith_two_ballCarlenLieb hp1 hp2) hσ

/-- Depth-$d$ feed-forward neural network `A_{d - 1} ∘ S ∘ ⋯ ∘ S ∘ A_0` (`id` at `0`, `A 0` at
`1`). -/
def layeredNeuralNet {X : Type*} : ∀ {d : ℕ}, (Fin d → X → X) → (X → X) → X → X
  | 0, _, _ => id
  | 1, A, _ => A 0
  | d + 2, A, S => A (Fin.last (d + 1)) ∘ S ∘ layeredNeuralNet (Fin.init A) S

/-- At depth `0`, `layeredNeuralNet` is `id`. -/
@[simp, grind =] theorem layeredNeuralNet_zero {X : Type*} (A : Fin 0 → X → X) (S : X → X) :
    layeredNeuralNet A S = id := by rfl

/-- At depth `1`, `layeredNeuralNet A S` equals `A 0`. -/
@[simp, grind =] theorem layeredNeuralNet_one {X : Type*} (A : Fin 1 → X → X) (S : X → X) :
    layeredNeuralNet A S = A 0 := by rfl

/-- Recursive step for `layeredNeuralNet` at depth `d + 2`. -/
@[simp, grind =] theorem layeredNeuralNet_succ_succ {X : Type*} {d : ℕ} (A : Fin (d + 2) → X → X)
    (S : X → X) :
    layeredNeuralNet A S = A (Fin.last (d + 1)) ∘ S ∘ layeredNeuralNet (Fin.init A) S := by rfl

/-- Interleaved `(2 * d - 1)`-tuple of operators `A_0, S, A_1, S, ..., S, A_{d - 1}`. -/
def neuralNetLayers {X : Type*} {d : ℕ} (A : Fin d → X → X) (S : X → X)
    (k : Fin (2 * d - 1)) : X → X :=
  if k.val % 2 = 0 then A ⟨k.val / 2, by omega⟩ else S

/-- Definitional formula for `neuralNetLayers`. -/
theorem neuralNetLayers_def {X : Type*} {d : ℕ} (A : Fin d → X → X) (S : X → X)
    (k : Fin (2 * d - 1)) :
    neuralNetLayers A S k = if k.val % 2 = 0 then A ⟨k.val / 2, by omega⟩ else S := by rfl

/-- Pointwise evaluation formula for `neuralNetLayers`. -/
@[simp, grind =] theorem neuralNetLayers_apply {X : Type*} {d : ℕ} (A : Fin d → X → X) (S : X → X)
    (k : Fin (2 * d - 1)) (x : X) :
    neuralNetLayers A S k x = (if k.val % 2 = 0 then A ⟨k.val / 2, by omega⟩ else S) x := by rfl

/-- `layeredNeuralNet A S` coincides with `operatorFinComp (neuralNetLayers A S)` for all `d`. -/
theorem layeredNeuralNet_eq_operatorFinComp {X : Type*} :
    ∀ {d : ℕ} (A : Fin d → X → X) (S : X → X),
      layeredNeuralNet A S = operatorFinComp (neuralNetLayers A S)
  | 0, A, S => (operatorFinComp_zero (neuralNetLayers A S)).symm
  | 1, A, S => by rw [layeredNeuralNet_one, operatorFinComp_one]; simp [neuralNetLayers_def]
  | d + 2, A, S => by
    rw [layeredNeuralNet_succ_succ, layeredNeuralNet_eq_operatorFinComp (Fin.init A) S]
    let L : Fin (2 * d + 3) → X → X := neuralNetLayers A S
    change A (Fin.last (d + 1)) ∘ S ∘ operatorFinComp (neuralNetLayers (Fin.init A) S) =
      operatorFinComp L
    rw [operatorFinComp_succ_last L, operatorFinComp_succ_last (Fin.init L)]
    have hlast1 : L (Fin.last (2 * d + 2)) = A (Fin.last (d + 1)) := by
      dsimp [L, neuralNetLayers]; split_ifs with hev
      · congr 1; apply Fin.ext; dsimp; omega
      · exfalso; omega
    have hlast2 : Fin.init L (Fin.last (2 * d + 1)) = S := by
      dsimp [Fin.init, L, neuralNetLayers]; split_ifs <;> [exfalso; rfl]; omega
    have hinit2 : Fin.init (Fin.init L) = neuralNetLayers (Fin.init A) S := by
      ext k x; dsimp [Fin.init, L, neuralNetLayers]
    rw [hlast1, hlast2, hinit2]

/-- Explicit $\alpha$-firmly nonexpansive parameter of a depth-$d$ (`d ≥ 1`) neural network. -/
noncomputable def neuralNetAlpha {d : ℕ} (hd : 0 < d) (r : ℝ) (α : Fin d → ℝ) (α_S : ℝ) : ℝ :=
  let α_max : ℝ := Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    (fun k : Fin (2 * d - 1) ↦ if k.val % 2 = 0 then α ⟨k.val / 2, by omega⟩ else α_S)
  (1 + (1 - α_max) / (((2 * d - 1 : ℕ) : ℝ) ^ (r - 1) * α_max))⁻¹

/-- Definitional formula for `neuralNetAlpha`. -/
theorem neuralNetAlpha_def {d : ℕ} (hd : 0 < d) (r : ℝ) (α : Fin d → ℝ) (α_S : ℝ) :
    neuralNetAlpha hd r α α_S =
      let α_max : ℝ := Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun k : Fin (2 * d - 1) ↦ if k.val % 2 = 0 then α ⟨k.val / 2, by omega⟩ else α_S)
      (1 + (1 - α_max) / (((2 * d - 1 : ℕ) : ℝ) ^ (r - 1) * α_max))⁻¹ := by rfl

/-- In an $r$-uniformly convex space, `layeredNeuralNet A S` (`d ≥ 1`) built from $\alpha_k$-firmly
nonexpansive layers `A k` and activation `S` is `(neuralNetAlpha hd r α α_S)`-firmly
nonexpansive. -/
theorem isAlphaFirmlyNonexpansive_layeredNeuralNet {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] {d : ℕ} (hd : 0 < d) {r c : ℝ} (hX : IsRUniformConvexWith X r c)
    {α : Fin d → ℝ} {α_S : ℝ} {A : Fin d → X → X} {S : X → X}
    (hA : ∀ k, IsAlphaFirmlyNonexpansive r c (α k) (A k))
    (hS : IsAlphaFirmlyNonexpansive r c α_S S) :
    IsAlphaFirmlyNonexpansive r c (neuralNetAlpha hd r α α_S) (layeredNeuralNet A S) := by
  rw [layeredNeuralNet_eq_operatorFinComp, neuralNetAlpha_def]
  refine isAlphaFirmlyNonexpansive_operatorFinComp (by omega : 0 < 2 * d - 1) hX fun k ↦ ?_
  rw [neuralNetLayers_def]; split_ifs
  · exact hA ⟨k.val / 2, by omega⟩
  · exact hS

/-- On `lp (fun _ : ℕ ↦ ℝ) p` equipped with `IsRUniformConvexWith`, a depth-$d$ (`d ≥ 1`) affine
neural network with $\alpha_k$-firmly nonexpansive affine layers and stable activation `σ` is
`(neuralNetAlpha hd r α (1 / 2))`-firmly nonexpansive. -/
theorem isAlphaFirmlyNonexpansive_lpAffineNeuralNet {p : ℝ≥0∞} [Fact (1 ≤ p)] {d : ℕ}
    (hd : 0 < d) {r c : ℝ} (hlp : IsRUniformConvexWith (lp (fun _ : ℕ ↦ ℝ) p) r c)
    {α : Fin d → ℝ} (A : Fin d → (lp (fun _ : ℕ ↦ ℝ) p →ᵃ[ℝ] lp (fun _ : ℕ ↦ ℝ) p))
    (hA : ∀ k, IsAlphaFirmlyNonexpansive r c (α k) (A k))
    {σ : ℝ → ℝ} (hσ : IsStableActivation σ) :
    IsAlphaFirmlyNonexpansive r c (neuralNetAlpha hd r α (1 / 2))
      (layeredNeuralNet (fun k ↦ ⇑(A k)) (lpMapActivation p σ hσ)) :=
  isAlphaFirmlyNonexpansive_layeredNeuralNet hd hlp hA
    (isAlphaFirmlyNonexpansive_lpMapActivation hlp hσ)

/-- Unified $\ell^p$ neural network theorem for all `1 < p < ∞` (`r = max 2 p.toReal`). -/
theorem exists_isAlphaFirmlyNonexpansive_lpAffineNeuralNet {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) {d : ℕ} (hd : 0 < d) {σ : ℝ → ℝ} (hσ : IsStableActivation σ) :
    ∃ c > 0, IsRUniformConvexWith (lp (fun _ : ℕ ↦ ℝ) p) (max 2 p.toReal) c ∧
      ∀ (α : Fin d → ℝ) (A : Fin d → (lp (fun _ : ℕ ↦ ℝ) p →ᵃ[ℝ] lp (fun _ : ℕ ↦ ℝ) p)),
        (∀ k, IsAlphaFirmlyNonexpansive (max 2 p.toReal) c (α k) (A k)) →
        IsAlphaFirmlyNonexpansive (max 2 p.toReal) c
          (neuralNetAlpha hd (max 2 p.toReal) α (1 / 2))
          (layeredNeuralNet (fun k ↦ ⇑(A k)) (lpMapActivation p σ hσ)) := by
  obtain ⟨c, hlp⟩ := lp.exists_isRUniformConvex (ι := ℕ) hp1 hp_top
  exact ⟨c, (isRUniformConvexWith_iff.mp hlp).2.1, hlp, fun _ A hA ↦
    isAlphaFirmlyNonexpansive_lpAffineNeuralNet hd hlp A hA hσ⟩

/-- Non-vacuity witness on `lp (fun _ : ℕ ↦ ℝ) p`: two nonzero-bias $(1 / 2)$-firmly nonexpansive
affine layers whose depth-$2$ ReLU network is $\alpha_{\mathrm{net}}$-firmly nonexpansive. -/
theorem exists_lpAffineReLUNet_witness {p : ℝ≥0∞} [Fact (1 ≤ p)] {r c : ℝ}
    (hlp : IsRUniformConvexWith (lp (fun _ : ℕ ↦ ℝ) p) r c) :
    ∃ A : Fin 2 → (lp (fun _ : ℕ ↦ ℝ) p →ᵃ[ℝ] lp (fun _ : ℕ ↦ ℝ) p),
      (∀ k, A k 0 ≠ 0) ∧ (∀ k, IsAlphaFirmlyNonexpansive r c (1 / 2) (A k)) ∧
      IsAlphaFirmlyNonexpansive r c
        (neuralNetAlpha (by decide : 0 < 2) r (fun _ ↦ (1 / 2 : ℝ)) (1 / 2))
        (layeredNeuralNet (fun k ↦ ⇑(A k))
          (lpMapActivation p (fun t ↦ max t 0) isStableActivation_relu)) := by
  let b : lp (fun _ : ℕ ↦ ℝ) p := lp.single p 0 1
  let L : lp (fun _ : ℕ ↦ ℝ) p →ᵃ[ℝ] lp (fun _ : ℕ ↦ ℝ) p :=
    ((1 / 2 : ℝ) • LinearMap.id (R := ℝ) (M := lp (fun _ : ℕ ↦ ℝ) p)).toAffineMap +
      AffineMap.const ℝ (lp (fun _ : ℕ ↦ ℝ) p) b
  have hL_apply (x : lp (fun _ : ℕ ↦ ℝ) p) : L x = (1 / 2 : ℝ) • x + b := rfl
  have hL_avg : IsAlphaAveraged (1 / 2) (⇑L) := isAlphaAveraged_iff.mpr
    ⟨⟨by norm_num, by norm_num⟩, fun _ ↦ (2 : ℝ) • b,
      (LipschitzWith.const ((2 : ℝ) • b)).weaken zero_le_one, fun x ↦ by rw [hL_apply]; module⟩
  have hb0 : L 0 ≠ 0 := fun h ↦ one_ne_zero (α := ℝ) (by
    simpa [hL_apply, b] using congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) p ↦ f 0) h)
  have hA : ∀ _ : Fin 2, IsAlphaFirmlyNonexpansive r c (1 / 2) (⇑L) :=
    fun _ ↦ hL_avg.isAlphaFirmlyNonexpansive hlp
  exact ⟨fun _ ↦ L, fun _ ↦ hb0, hA, isAlphaFirmlyNonexpansive_lpAffineNeuralNet
    (by decide : 0 < 2) hlp (fun _ ↦ L) hA isStableActivation_relu⟩

end DeepLearning

/-! ### Subsection 6.2: Resolvent of a nonexpansive operator and Crandall--Liggett semigroup -/

section SemigroupTheory

section ResolventDefs

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Contraction step mapping `(1 / (1 + lam)) • x + (lam / (1 + lam)) • F y`. -/
noncomputable def resolventStepMap (F : X → X) (x : X) (lam : ℝ) (y : X) : X :=
  (1 / (1 + lam)) • x + (lam / (1 + lam)) • F y

/-- Definitional formula for `resolventStepMap`. -/
theorem resolventStepMap_def (F : X → X) (x : X) (lam : ℝ) :
    resolventStepMap F x lam = fun y ↦ (1 / (1 + lam)) • x + (lam / (1 + lam)) • F y := by rfl

/-- Pointwise evaluation formula for `resolventStepMap`. -/
@[simp, grind =] theorem resolventStepMap_apply (F : X → X) (x : X) (lam : ℝ) (y : X) :
    resolventStepMap F x lam y = (1 / (1 + lam)) • x + (lam / (1 + lam)) • F y := by rfl

/-- For nonexpansive `F` and `0 < lam`, `resolventStepMap F x lam` is a strict contraction. -/
theorem contractingWith_resolventStepMap {F : X → X} (hF : LipschitzWith 1 F) (x : X) {lam : ℝ}
    (hlam : 0 < lam) :
    ContractingWith (⟨lam / (1 + lam), div_nonneg hlam.le (by linarith)⟩ : ℝ≥0)
      (resolventStepMap F x lam) := by
  have h1lam : 0 < 1 + lam := by linarith
  let K : ℝ≥0 := ⟨lam / (1 + lam), div_nonneg hlam.le h1lam.le⟩
  change ContractingWith K (resolventStepMap F x lam)
  refine ⟨Subtype.mk_lt_mk.mpr ((div_lt_one h1lam).mpr (by linarith)), ?_⟩
  rw [lipschitzWith_iff_dist_le_mul]; intro y₁ y₂
  simp only [K, dist_eq_norm, resolventStepMap_apply]
  have hsub : (1 / (1 + lam)) • x + (lam / (1 + lam)) • F y₁ -
      ((1 / (1 + lam)) • x + (lam / (1 + lam)) • F y₂) =
      (lam / (1 + lam)) • (F y₁ - F y₂) := by module
  rw [hsub, norm_smul, Real.norm_of_nonneg (div_nonneg hlam.le h1lam.le)]
  exact mul_le_mul_of_nonneg_left
    (by simpa [dist_eq_norm] using hF.dist_le_mul y₁ y₂) (div_nonneg hlam.le h1lam.le)

/-- On a Banach space, for nonexpansive `F` and `0 < lam`, `resolventStepMap F x lam` has a unique
fixed point. -/
theorem existsUnique_fixedPoint_resolventStepMap [CompleteSpace X] {F : X → X}
    (hF : LipschitzWith 1 F) (x : X) {lam : ℝ} (hlam : 0 < lam) :
    ∃! y : X, resolventStepMap F x lam y = y := by
  have hcontr := contractingWith_resolventStepMap hF x hlam
  exact ⟨ContractingWith.fixedPoint (resolventStepMap F x lam) hcontr,
    hcontr.fixedPoint_isFixedPt, fun _ hy ↦ hcontr.fixedPoint_unique hy⟩

/-- The resolvent `nonexpansiveResolvent F lam : X → X`: for `0 < lam`, the unique fixed point of
`resolventStepMap F x lam` when it exists, and `x` otherwise. -/
noncomputable def nonexpansiveResolvent (F : X → X) (lam : ℝ) (x : X) : X :=
  @dite X (0 < lam ∧ ∃! y : X, resolventStepMap F x lam y = y) (Classical.propDecidable _)
    (fun h ↦ h.2.choose) (fun _ ↦ x)

/-- Definitional formula for `nonexpansiveResolvent`. -/
theorem nonexpansiveResolvent_def (F : X → X) (lam : ℝ) (x : X) :
    nonexpansiveResolvent F lam x =
      @dite X (0 < lam ∧ ∃! y : X, resolventStepMap F x lam y = y) (Classical.propDecidable _)
        (fun h ↦ h.2.choose) (fun _ ↦ x) := by rfl

/-- For `lam ≤ 0`, `nonexpansiveResolvent F lam x = x`. -/
theorem nonexpansiveResolvent_of_nonpos (F : X → X) {lam : ℝ} (hlam : lam ≤ 0) (x : X) :
    nonexpansiveResolvent F lam x = x := by
  rw [nonexpansiveResolvent_def]; split_ifs with h
  · exact absurd h.1 (not_lt_of_ge hlam)
  · rfl

/-- At `lam = 0`, `nonexpansiveResolvent F 0 x = x`. -/
@[simp, grind =] theorem nonexpansiveResolvent_zero (F : X → X) (x : X) :
    nonexpansiveResolvent F 0 x = x := nonexpansiveResolvent_of_nonpos F le_rfl x

/-- Implicit Euler resolvent iterate `resolventEulerApprox F n t = (R_{t / n})^[n]`. -/
noncomputable def resolventEulerApprox (F : X → X) (n : ℕ) (t : ℝ) : X → X :=
  (nonexpansiveResolvent F (t / n))^[n]

/-- Definitional formula for `resolventEulerApprox`. -/
theorem resolventEulerApprox_def (F : X → X) (n : ℕ) (t : ℝ) :
    resolventEulerApprox F n t = (nonexpansiveResolvent F (t / n))^[n] := by rfl

/-- Pointwise evaluation formula for `resolventEulerApprox`. -/
@[simp, grind =] theorem resolventEulerApprox_apply (F : X → X) (n : ℕ) (t : ℝ) (x : X) :
    resolventEulerApprox F n t x = (nonexpansiveResolvent F (t / n))^[n] x := by rfl

private lemma resolventEulerApprox_zero_time (F : X → X) (n : ℕ) (x : X) :
    resolventEulerApprox F n 0 x = x := by
  have hz : nonexpansiveResolvent F ((0 : ℝ) / n) = id := by ext y; simp
  rw [resolventEulerApprox_apply, hz, Function.iterate_id, id_eq]

/-- Representation of `resolventEulerApprox F n t` via `operatorFinComp`. -/
theorem resolventEulerApprox_eq_operatorFinComp (F : X → X) (n : ℕ) (t : ℝ) :
    resolventEulerApprox F n t =
      operatorFinComp (fun _ : Fin n ↦ nonexpansiveResolvent F (t / n)) :=
  (operatorFinComp_const n (nonexpansiveResolvent F (t / n))).symm

/-- The Crandall--Liggett nonlinear semigroup generated by `nonexpansiveResolvent F`. -/
noncomputable def nonexpansiveSemigroup (F : X → X) (t : ℝ) (x : X) : X :=
  PorousMedium.crandallLiggettSemigroup (nonexpansiveResolvent F) t x

/-- Definitional formula for `nonexpansiveSemigroup`. -/
theorem nonexpansiveSemigroup_def (F : X → X) (t : ℝ) (x : X) :
    nonexpansiveSemigroup F t x =
      PorousMedium.crandallLiggettSemigroup (nonexpansiveResolvent F) t x := by rfl

/-- For `t ≤ 0`, `nonexpansiveSemigroup F t x = x`. -/
theorem nonexpansiveSemigroup_of_nonpos (F : X → X) {t : ℝ} (ht : t ≤ 0) (x : X) :
    nonexpansiveSemigroup F t x = x :=
  PorousMedium.crandallLiggettSemigroup_of_nonpos (nonexpansiveResolvent F) ht x

/-- At `t = 0`, `nonexpansiveSemigroup F 0 x = x`. -/
@[simp, grind =] theorem nonexpansiveSemigroup_zero (F : X → X) (x : X) :
    nonexpansiveSemigroup F 0 x = x :=
  PorousMedium.crandallLiggettSemigroup_zero (nonexpansiveResolvent F) x

end ResolventDefs

section CompleteResolvent

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private lemma resolventStepMap_nonexpansiveResolvent {F : X → X} (hF : LipschitzWith 1 F)
    {lam : ℝ} (hlam : 0 < lam) (x : X) :
    resolventStepMap F x lam (nonexpansiveResolvent F lam x) = nonexpansiveResolvent F lam x := by
  have hex := existsUnique_fixedPoint_resolventStepMap hF x hlam
  rw [nonexpansiveResolvent_def]; split_ifs with h
  · exact h.2.choose_spec.1
  · exact absurd ⟨hlam, hex⟩ h

/-- Explicit resolvent equation for `LipschitzWith 1 F` and `0 < lam`. -/
theorem nonexpansiveResolvent_eq {F : X → X} (hF : LipschitzWith 1 F) {lam : ℝ} (hlam : 0 < lam)
    (x : X) : nonexpansiveResolvent F lam x =
      (1 / (1 + lam)) • x + (lam / (1 + lam)) • F (nonexpansiveResolvent F lam x) := by
  simpa only [resolventStepMap_apply] using (resolventStepMap_nonexpansiveResolvent hF hlam x).symm

/-- Uniqueness characterization of `nonexpansiveResolvent F lam x` for `LipschitzWith 1 F` and
`0 < lam`. -/
theorem eq_nonexpansiveResolvent_iff {F : X → X} (hF : LipschitzWith 1 F) {lam : ℝ}
    (hlam : 0 < lam) {x y : X} :
    y = nonexpansiveResolvent F lam x ↔ y = (1 / (1 + lam)) • x + (lam / (1 + lam)) • F y := by
  refine ⟨by rintro rfl; exact nonexpansiveResolvent_eq hF hlam x, fun hy ↦ ?_⟩
  exact (existsUnique_fixedPoint_resolventStepMap hF x hlam).unique
    (by rw [resolventStepMap_apply]; exact hy.symm)
    (resolventStepMap_nonexpansiveResolvent hF hlam x)

private lemma one_add_smul_eq_iff_eq_nonexpansiveResolvent {F : X → X} (hF : LipschitzWith 1 F)
    {lam : ℝ} (hlam : 0 < lam) {x y : X} :
    (1 + lam) • y = x + lam • F y ↔ y = nonexpansiveResolvent F lam x := by
  have h1lam : 1 + lam ≠ 0 := by linarith
  rw [eq_nonexpansiveResolvent_iff hF hlam]; constructor
  · intro h; have hsmul := congrArg (fun z : X ↦ (1 / (1 + lam)) • z) h
    rwa [smul_smul, one_div_mul_cancel h1lam, one_smul, smul_add, smul_smul,
      one_div_mul_eq_div (1 + lam) lam] at hsmul
  · intro h; have hsmul := congrArg (fun z : X ↦ (1 + lam) • z) h
    rwa [smul_add, smul_smul, smul_smul, mul_one_div_cancel h1lam,
      mul_div_cancel₀ _ h1lam, one_smul] at hsmul

/-- For nonexpansive `F` and any `lam : ℝ`, `nonexpansiveResolvent F lam` is nonexpansive. -/
theorem lipschitzWith_one_nonexpansiveResolvent {F : X → X} (hF : LipschitzWith 1 F) (lam : ℝ) :
    LipschitzWith 1 (nonexpansiveResolvent F lam) := by
  rcases le_or_gt lam 0 with hlam | hlam
  · rw [funext (nonexpansiveResolvent_of_nonpos F hlam)]; exact LipschitzWith.id
  · have h1lam : 0 < 1 + lam := by linarith
    have hw1 : 0 < 1 / (1 + lam) := div_pos one_pos h1lam
    have hw2 : 0 ≤ lam / (1 + lam) := div_nonneg hlam.le h1lam.le
    rw [lipschitzWith_iff_dist_le_mul]; intro x y; simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    let rx := nonexpansiveResolvent F lam x; let ry := nonexpansiveResolvent F lam y
    have hdiff : rx - ry = (1 / (1 + lam)) • (x - y) + (lam / (1 + lam)) • (F rx - F ry) := by
      conv_lhs =>
        rw [show rx = _ from nonexpansiveResolvent_eq hF hlam x,
          show ry = _ from nonexpansiveResolvent_eq hF hlam y]
      module
    have hF_le : ‖F rx - F ry‖ ≤ ‖rx - ry‖ := by simpa [dist_eq_norm] using hF.dist_le_mul rx ry
    have htri := norm_add_le ((1 / (1 + lam)) • (x - y)) ((lam / (1 + lam)) • (F rx - F ry))
    rw [← hdiff, norm_smul, norm_smul, Real.norm_of_nonneg hw1.le, Real.norm_of_nonneg hw2] at htri
    have hmul := mul_le_mul_of_nonneg_left hF_le hw2
    have hsub : (1 - lam / (1 + lam)) * ‖rx - ry‖ ≤ (1 / (1 + lam)) * ‖x - y‖ := by linarith
    rw [show 1 - lam / (1 + lam) = 1 / (1 + lam) by field_simp [h1lam.ne']; ring] at hsub
    exact le_of_mul_le_mul_left hsub hw1

/-- Norm-difference bound for `nonexpansiveResolvent F lam`. -/
theorem norm_nonexpansiveResolvent_sub_le {F : X → X} (hF : LipschitzWith 1 F) (lam : ℝ)
    (x y : X) : ‖nonexpansiveResolvent F lam x - nonexpansiveResolvent F lam y‖ ≤ ‖x - y‖ := by
  simpa [dist_eq_norm] using (lipschitzWith_one_nonexpansiveResolvent hF lam).dist_le_mul x y

/-- For nonexpansive `F` and `0 < lam`, `nonexpansiveResolvent F lam` is Bruck firmly
nonexpansive. -/
theorem isBruckFirmlyNonexpansive_nonexpansiveResolvent {F : X → X} (hF : LipschitzWith 1 F)
    {lam : ℝ} (hlam : 0 < lam) : IsBruckFirmlyNonexpansive (nonexpansiveResolvent F lam) := by
  rw [isBruckFirmlyNonexpansive_iff]; intro w hw x y; rw [bruckPhi_one, bruckPhi_def]
  let rx := nonexpansiveResolvent F lam x; let ry := nonexpansiveResolvent F lam y
  let u := (1 - w) • x + w • rx; let v := (1 - w) • y + w • ry
  change ‖rx - ry‖ ≤ ‖u - v‖
  let d : ℝ := 1 + lam - w * lam
  have hd_pos : 0 < d := by dsimp [d]; nlinarith [mul_pos (sub_pos.mpr hw.2) hlam]
  let s : ℝ := (lam - w * lam) / d
  have hs_nonneg : 0 ≤ s := div_nonneg (by nlinarith [hw.2, hlam]) hd_pos.le
  have h1s_eq : 1 - s = 1 / d := by
    dsimp only [s]; rw [one_sub_div hd_pos.ne']; congr 1; dsimp only [d]; ring
  have h1s_pos : 0 < 1 - s := by rw [h1s_eq]; exact div_pos one_pos hd_pos
  have hray_eq (z rz : X) (hz : (1 + lam) • rz = z + lam • F rz) :
      rz = (1 - s) • ((1 - w) • z + w • rz) + s • F rz := by
    have hdrz : d • rz = ((1 - w) • z + w • rz) + (lam - w * lam) • F rz := calc
      d • rz = (1 - w) • ((1 + lam) • rz) + w • rz := by dsimp [d]; module
      _ = (1 - w) • (z + lam • F rz) + w • rz := by rw [hz]
      _ = ((1 - w) • z + w • rz) + (lam - w * lam) • F rz := by module
    have hinv := congrArg (fun q : X ↦ d⁻¹ • q) hdrz
    rw [inv_smul_smul₀ hd_pos.ne', smul_add, smul_smul] at hinv
    rwa [h1s_eq, one_div, show s = d⁻¹ * (lam - w * lam) by dsimp [s]; ring]
  have hrx := hray_eq x rx ((one_add_smul_eq_iff_eq_nonexpansiveResolvent hF hlam).mpr rfl)
  have hry := hray_eq y ry ((one_add_smul_eq_iff_eq_nonexpansiveResolvent hF hlam).mpr rfl)
  have hdiff : rx - ry = (1 - s) • (u - v) + s • (F rx - F ry) := by
    dsimp only [u, v]; conv_lhs => rw [hrx, hry]
    module
  have hF_le : ‖F rx - F ry‖ ≤ ‖rx - ry‖ := by simpa [dist_eq_norm] using hF.dist_le_mul rx ry
  have htri := norm_add_le ((1 - s) • (u - v)) (s • (F rx - F ry))
  rw [← hdiff, norm_smul, norm_smul, Real.norm_of_nonneg h1s_pos.le,
    Real.norm_of_nonneg hs_nonneg] at htri
  have hmul := mul_le_mul_of_nonneg_left hF_le hs_nonneg
  exact le_of_mul_le_mul_left (by linarith : (1 - s) * ‖rx - ry‖ ≤ (1 - s) * ‖u - v‖) h1s_pos

/-- On an $r$-uniformly convex Banach space, `nonexpansiveResolvent F lam` (`0 < lam`) is
$\alpha$-firmly nonexpansive for every `α ∈ [1 / 2, 1)`. -/
theorem isAlphaFirmlyNonexpansive_nonexpansiveResolvent {r c α lam : ℝ}
    (hX : IsRUniformConvexWith X r c) {F : X → X} (hF : LipschitzWith 1 F) (hlam : 0 < lam)
    (hα : α ∈ Set.Ico (1 / 2) 1) :
    IsAlphaFirmlyNonexpansive r c α (nonexpansiveResolvent F lam) :=
  (isBruckFirmlyNonexpansive_nonexpansiveResolvent hF hlam).isAlphaFirmlyNonexpansive hX hα

/-- For nonexpansive `F` and `0 < lam`, `nonexpansiveResolvent F lam` and `F` have the exact same
fixed-point set. -/
theorem fixedPoints_nonexpansiveResolvent_eq {F : X → X} (hF : LipschitzWith 1 F) {lam : ℝ}
    (hlam : 0 < lam) :
    Function.fixedPoints (nonexpansiveResolvent F lam) = Function.fixedPoints F := by
  ext x; simp only [Function.mem_fixedPoints, Function.IsFixedPt]; constructor
  · intro hx
    have h1 := (one_add_smul_eq_iff_eq_nonexpansiveResolvent hF hlam).mpr hx.symm
    have hsub : lam • (F x - x) = 0 := by
      rw [show lam • (F x - x) = (x + lam • F x) - (1 + lam) • x by module, h1, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left hlam.ne')
  · exact fun hx ↦
      ((one_add_smul_eq_iff_eq_nonexpansiveResolvent hF hlam).mp (by rw [hx]; module)).symm

/-- For nonexpansive `F`, every Euler iterate `resolventEulerApprox F n t` is nonexpansive. -/
theorem lipschitzWith_one_resolventEulerApprox {F : X → X} (hF : LipschitzWith 1 F) (n : ℕ)
    (t : ℝ) : LipschitzWith 1 (resolventEulerApprox F n t) := by
  rw [resolventEulerApprox_eq_operatorFinComp]
  exact lipschitzWith_one_operatorFinComp fun _ ↦
    lipschitzWith_one_nonexpansiveResolvent hF (t / n)

/-- In an $r$-uniformly convex Banach space, for nonexpansive `F`, `0 < t`, and `0 < n`,
`resolventEulerApprox F n t` is `((n : ℝ) ^ (r - 1) / ((n : ℝ) ^ (r - 1) + 1))`-firmly
nonexpansive. -/
theorem isAlphaFirmlyNonexpansive_resolventEulerApprox {r c t : ℝ} {n : ℕ}
    (hX : IsRUniformConvexWith X r c) {F : X → X} (hF : LipschitzWith 1 F) (ht : 0 < t)
    (hn : 0 < n) :
    IsAlphaFirmlyNonexpansive r c ((n : ℝ) ^ (r - 1) / ((n : ℝ) ^ (r - 1) + 1))
      (resolventEulerApprox F n t) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hstep := isAlphaFirmlyNonexpansive_nonexpansiveResolvent hX hF (div_pos ht hn_pos)
    ⟨le_rfl, by norm_num⟩
  have hcomp := isAlphaFirmlyNonexpansive_operatorFinComp hn hX (α := fun _ : Fin n ↦ (1 / 2 : ℝ))
    (T := fun _ : Fin n ↦ nonexpansiveResolvent F (t / n)) (fun _ ↦ hstep)
  rw [← resolventEulerApprox_eq_operatorFinComp] at hcomp
  let hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hnr_pos : 0 < (n : ℝ) ^ (r - 1) := Real.rpow_pos_of_pos hn_pos (r - 1)
  have hconst : (1 + (1 - Finset.univ.sup' hne (fun _ : Fin n ↦ (1 / 2 : ℝ))) /
      ((n : ℝ) ^ (r - 1) * Finset.univ.sup' hne (fun _ : Fin n ↦ (1 / 2 : ℝ))))⁻¹ =
      (n : ℝ) ^ (r - 1) / ((n : ℝ) ^ (r - 1) + 1) := by
    rw [Finset.sup'_const hne (1 / 2 : ℝ)]
    field_simp [hnr_pos.ne', (by linarith : 0 < (n : ℝ) ^ (r - 1) + 1).ne']; ring
  rwa [hconst] at hcomp

/-- Any pointwise limit `S : X → X` of `resolventEulerApprox F n t` as `n → ∞` is nonexpansive. -/
theorem lipschitzWith_one_of_tendsto_resolventEulerApprox {F S : X → X} (hF : LipschitzWith 1 F)
    {t : ℝ} (hlim : ∀ x : X, Tendsto (fun n : ℕ ↦ resolventEulerApprox F n t x) atTop (𝓝 (S x))) :
    LipschitzWith 1 S := by
  rw [lipschitzWith_iff_dist_le_mul]; intro x y; simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  refine le_of_tendsto (((hlim x).sub (hlim y)).norm) (Filter.Eventually.of_forall fun n ↦ ?_)
  simpa [dist_eq_norm] using (lipschitzWith_one_resolventEulerApprox hF n t).dist_le_mul x y

/-- For any nonexpansive `F : X → X` on a Banach space, `nonexpansiveResolvent F` forms an
accretive resolvent family (`PorousMedium.IsAccretiveResolvent`). -/
theorem isAccretiveResolvent_nonexpansiveResolvent {F : X → X} (hF : LipschitzWith 1 F) :
    PorousMedium.IsAccretiveResolvent (nonexpansiveResolvent F) := by
  rw [PorousMedium.isAccretiveResolvent_iff]
  refine ⟨fun lam _ x y ↦ norm_nonexpansiveResolvent_sub_le hF lam x y,
    fun lam mu hlam hmu x ↦ ?_⟩
  let y := nonexpansiveResolvent F mu x
  have hy : (1 + mu) • y = x + mu • F y :=
    (one_add_smul_eq_iff_eq_nonexpansiveResolvent hF hmu).mpr rfl
  refine (one_add_smul_eq_iff_eq_nonexpansiveResolvent hF hlam).mp ?_
  change (1 + lam) • y = ((lam / mu) • x + (1 - lam / mu) • y) + lam • F y
  rw [eq_sub_of_add_eq hy.symm, smul_sub, smul_smul, smul_smul, div_mul_cancel₀ _ hmu.ne',
    show lam / mu * (1 + mu) = lam / mu + lam by field_simp [hmu.ne']]
  module

/-- Every `x : X` has bounded generator norm `‖F x - x‖` for `nonexpansiveResolvent F`. -/
theorem hasBoundedGeneratorAt_nonexpansiveResolvent {F : X → X} (hF : LipschitzWith 1 F)
    (x : X) : PorousMedium.HasBoundedGeneratorAt (nonexpansiveResolvent F) x ‖F x - x‖ := by
  rw [PorousMedium.hasBoundedGeneratorAt_iff]; intro lam hlam
  let y := nonexpansiveResolvent F lam x
  have hy : (1 + lam) • y = x + lam • F y :=
    (one_add_smul_eq_iff_eq_nonexpansiveResolvent hF hlam).mpr rfl
  have h1lam : 0 < 1 + lam := by linarith
  have hsub : (1 + lam) • (y - x) = lam • ((F y - F x) + (F x - x)) := by
    rw [smul_sub, hy]; module
  have hF_le : ‖F y - F x‖ ≤ ‖y - x‖ := by simpa [dist_eq_norm] using hF.dist_le_mul y x
  have h1 : (1 + lam) * ‖y - x‖ = lam * ‖(F y - F x) + (F x - x)‖ := by
    rw [← Real.norm_of_nonneg h1lam.le, ← norm_smul, hsub, norm_smul, Real.norm_of_nonneg hlam.le]
  have h2 : lam * ‖(F y - F x) + (F x - x)‖ ≤ lam * (‖y - x‖ + ‖F x - x‖) :=
    mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by linarith)) hlam.le
  change ‖y - x‖ ≤ lam * ‖F x - x‖; linarith

/-- The accretive domain of `nonexpansiveResolvent F` is `Set.univ`. -/
theorem accretiveDomain_nonexpansiveResolvent {F : X → X} (hF : LipschitzWith 1 F) :
    PorousMedium.accretiveDomain (nonexpansiveResolvent F) = Set.univ := by
  ext x; simp only [PorousMedium.mem_accretiveDomain_iff, Set.mem_univ, iff_true]
  exact ⟨‖F x - x‖, hasBoundedGeneratorAt_nonexpansiveResolvent hF x⟩

/-- The closure of the accretive domain of `nonexpansiveResolvent F` is `Set.univ`. -/
theorem closure_accretiveDomain_nonexpansiveResolvent {F : X → X} (hF : LipschitzWith 1 F) :
    closure (PorousMedium.accretiveDomain (nonexpansiveResolvent F)) = Set.univ := by
  rw [accretiveDomain_nonexpansiveResolvent hF, closure_univ]

private lemma mem_closure_accretiveDomain {F : X → X} (hF : LipschitzWith 1 F) (x : X) :
    x ∈ closure (PorousMedium.accretiveDomain (nonexpansiveResolvent F)) :=
  subset_closure ⟨‖F x - x‖, hasBoundedGeneratorAt_nonexpansiveResolvent hF x⟩

/-- Pointwise convergence of `resolventEulerApprox F n t x` to `nonexpansiveSemigroup F t x`. -/
theorem tendsto_resolventEulerApprox {F : X → X} (hF : LipschitzWith 1 F) {t : ℝ} (ht : 0 ≤ t)
    (x : X) :
    Tendsto (fun n : ℕ ↦ resolventEulerApprox F n t x) atTop (𝓝 (nonexpansiveSemigroup F t x)) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp_rw [resolventEulerApprox_zero_time, nonexpansiveSemigroup_zero]; exact tendsto_const_nhds
  · exact (isAccretiveResolvent_nonexpansiveResolvent hF).tendsto_iter_resolvent_div
      (mem_closure_accretiveDomain hF x) ht_pos

/-- Quantitative $O(t / \sqrt{n})$ error bound between `nonexpansiveSemigroup F t x` and
`resolventEulerApprox F n t x` for `0 ≤ t` and `n ≠ 0`. -/
theorem norm_nonexpansiveSemigroup_sub_resolventEulerApprox_le {F : X → X}
    (hF : LipschitzWith 1 F) {t : ℝ} (ht : 0 ≤ t) {n : ℕ} (hn : n ≠ 0) (x : X) :
    ‖nonexpansiveSemigroup F t x - resolventEulerApprox F n t x‖ ≤ ‖F x - x‖ * t / √(n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [resolventEulerApprox_zero_time]; simp
  · have hbound := (isAccretiveResolvent_nonexpansiveResolvent hF)
      |>.norm_crandallLiggettSemigroup_sub_iter_le
        (hasBoundedGeneratorAt_nonexpansiveResolvent hF x) ht (div_pos ht_pos hn_pos) n
    have hrad : (t - (n : ℝ) * (t / n)) ^ 2 + (n : ℝ) * (t / n) ^ 2 = t ^ 2 / n := by
      field_simp [hn_pos.ne']; ring
    rw [nonexpansiveSemigroup_def, resolventEulerApprox_apply]
    exact hbound.trans_eq (by
      rw [hrad, Real.sqrt_div (sq_nonneg t), Real.sqrt_sq ht_pos.le, mul_div_assoc])

/-- Uniform convergence of `resolventEulerApprox` to `nonexpansiveSemigroup` on `[0, M]`. -/
theorem tendstoUniformlyOn_resolventEulerApprox_Icc {F : X → X} (hF : LipschitzWith 1 F)
    (M : ℝ) (x : X) :
    TendstoUniformlyOn (fun n t ↦ resolventEulerApprox F n t x)
      (fun t ↦ nonexpansiveSemigroup F t x) atTop (Set.Icc 0 M) := by
  rcases lt_or_ge M 0 with hM | hM
  · rw [Set.Icc_eq_empty (not_le.mpr hM)]; exact tendstoUniformlyOn_empty
  · have hlim_zero : Tendsto (fun n : ℕ ↦ ‖F x - x‖ * M / √(n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    filter_upwards [eventually_ne_atTop 0, hlim_zero.eventually (gt_mem_nhds hε)] with n hn hlt t ht
    rw [dist_eq_norm]
    exact ((norm_nonexpansiveSemigroup_sub_resolventEulerApprox_le hF ht.1 hn x).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 (norm_nonneg _))
        (Real.sqrt_nonneg _))).trans_lt hlt

/-- Uniform convergence of `resolventEulerApprox` to `nonexpansiveSemigroup` on `(0, M]`. -/
theorem tendstoUniformlyOn_resolventEulerApprox_Ioc {F : X → X} (hF : LipschitzWith 1 F)
    (M : ℝ) (x : X) :
    TendstoUniformlyOn (fun n t ↦ resolventEulerApprox F n t x)
      (fun t ↦ nonexpansiveSemigroup F t x) atTop (Set.Ioc 0 M) :=
  (tendstoUniformlyOn_resolventEulerApprox_Icc hF M x).mono Set.Ioc_subset_Icc_self

/-- Uniform convergence of `PorousMedium.crandallLiggettApprox` to `nonexpansiveSemigroup` on
`[0, M]`. -/
theorem tendstoUniformlyOn_crandallLiggettApprox_nonexpansiveResolvent_Icc {F : X → X}
    (hF : LipschitzWith 1 F) (M : ℝ) (x : X) :
    TendstoUniformlyOn
      (fun n t ↦ PorousMedium.crandallLiggettApprox (nonexpansiveResolvent F) t n x)
      (fun t ↦ nonexpansiveSemigroup F t x) atTop (Set.Icc 0 M) := by
  refine (tendstoUniformlyOn_resolventEulerApprox_Icc hF M x).congr ?_
  filter_upwards [eventually_ne_atTop 0] with n hn t ht
  dsimp only; rcases ht.1.eq_or_lt with rfl | ht_pos
  · rw [resolventEulerApprox_zero_time, PorousMedium.crandallLiggettApprox_of_nonpos _ le_rfl]
  · rw [resolventEulerApprox_apply, PorousMedium.crandallLiggettApprox_of_pos _ ht_pos hn]

/-- Time-Lipschitz bound `‖nonexpansiveSemigroup F t x - nonexpansiveSemigroup F s x‖ ≤
‖F x - x‖ * |t - s|` for `0 ≤ s` and `0 ≤ t`. -/
theorem norm_nonexpansiveSemigroup_sub_self_le {F : X → X} (hF : LipschitzWith 1 F) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (x : X) :
    ‖nonexpansiveSemigroup F t x - nonexpansiveSemigroup F s x‖ ≤ ‖F x - x‖ * |t - s| :=
  (isAccretiveResolvent_nonexpansiveResolvent hF).norm_crandallLiggettSemigroup_sub_self_le
    (hasBoundedGeneratorAt_nonexpansiveResolvent hF x) hs ht

/-- Strong continuity of `t ↦ nonexpansiveSemigroup F t x` on `[0, ∞)`. -/
theorem continuousOn_nonexpansiveSemigroup {F : X → X} (hF : LipschitzWith 1 F) (x : X) :
    ContinuousOn (fun t ↦ nonexpansiveSemigroup F t x) (Set.Ici 0) :=
  (isAccretiveResolvent_nonexpansiveResolvent hF).continuousOn_crandallLiggettSemigroup
    (mem_closure_accretiveDomain hF x)

/-- Strong right-continuity at `0` (`𝓝[≥] 0`). -/
theorem tendsto_nonexpansiveSemigroup_nhdsWithin_Ici_zero {F : X → X} (hF : LipschitzWith 1 F)
    (x : X) : Tendsto (fun t ↦ nonexpansiveSemigroup F t x) (𝓝[≥] 0) (𝓝 x) := by
  simpa only [nonexpansiveSemigroup_zero] using
    ((continuousOn_nonexpansiveSemigroup hF x).continuousWithinAt
      (le_rfl : (0 : ℝ) ∈ Set.Ici 0)).tendsto

/-- Strong right-continuity along strictly positive times (`𝓝[>] 0`). -/
theorem tendsto_nonexpansiveSemigroup_nhdsWithin_Ioi_zero {F : X → X} (hF : LipschitzWith 1 F)
    (x : X) : Tendsto (fun t ↦ nonexpansiveSemigroup F t x) (𝓝[>] 0) (𝓝 x) :=
  (tendsto_nonexpansiveSemigroup_nhdsWithin_Ici_zero hF x).mono_left
    (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)

/-- Semigroup property `T_s (T_t x) = T_{s + t} x` for all `0 ≤ s`, `0 ≤ t`, and `x : X`. -/
theorem nonexpansiveSemigroup_apply_nonexpansiveSemigroup {F : X → X} (hF : LipschitzWith 1 F)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : X) :
    nonexpansiveSemigroup F s (nonexpansiveSemigroup F t x) = nonexpansiveSemigroup F (s + t) x :=
  ((isAccretiveResolvent_nonexpansiveResolvent hF).crandallLiggettSemigroup_add
    (mem_closure_accretiveDomain hF x) hs ht).symm

/-- Nonexpansivity bound `‖nonexpansiveSemigroup F t x - nonexpansiveSemigroup F t y‖ ≤ ‖x - y‖`. -/
theorem norm_nonexpansiveSemigroup_sub_le {F : X → X} (hF : LipschitzWith 1 F) (t : ℝ)
    (x y : X) : ‖nonexpansiveSemigroup F t x - nonexpansiveSemigroup F t y‖ ≤ ‖x - y‖ :=
  (isAccretiveResolvent_nonexpansiveResolvent hF).norm_crandallLiggettSemigroup_sub_le
    (mem_closure_accretiveDomain hF x) (mem_closure_accretiveDomain hF y) t

/-- For every `t : ℝ`, `nonexpansiveSemigroup F t` is nonexpansive (`LipschitzWith 1`). -/
theorem lipschitzWith_one_nonexpansiveSemigroup {F : X → X} (hF : LipschitzWith 1 F) (t : ℝ) :
    LipschitzWith 1 (nonexpansiveSemigroup F t) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro x y
  simpa [dist_eq_norm] using norm_nonexpansiveSemigroup_sub_le hF t x y

/-- Bundled strongly continuous nonexpansive semigroup theorem for `nonexpansiveSemigroup F`:
(i) `lim_{t → 0⁺} T_t x = x`, (ii) `T_s (T_t x) = T_{s + t} x` (`0 ≤ s, t`), and
(iii) `‖T_t x - T_t y‖ ≤ ‖x - y‖` (`0 ≤ t`). -/
theorem nonexpansiveSemigroup_isStronglyContinuousNonexpansiveSemigroup {F : X → X}
    (hF : LipschitzWith 1 F) :
    (∀ x : X, Tendsto (fun t ↦ nonexpansiveSemigroup F t x) (𝓝[>] 0) (𝓝 x)) ∧
      (∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → ∀ x : X,
        nonexpansiveSemigroup F s (nonexpansiveSemigroup F t x) =
          nonexpansiveSemigroup F (s + t) x) ∧
      (∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ x y : X,
        ‖nonexpansiveSemigroup F t x - nonexpansiveSemigroup F t y‖ ≤ ‖x - y‖) :=
  ⟨tendsto_nonexpansiveSemigroup_nhdsWithin_Ioi_zero hF,
    fun _ _ hs ht x ↦ nonexpansiveSemigroup_apply_nonexpansiveSemigroup hF hs ht x,
    fun t _ x y ↦ norm_nonexpansiveSemigroup_sub_le hF t x y⟩

private lemma isQuasiAlphaFirmlyNonexpansive_half_nonexpansiveResolvent {r c : ℝ}
    (hX : IsRUniformConvexWith X r c) {F : X → X} (hF : LipschitzWith 1 F)
    (hFix : (Function.fixedPoints F).Nonempty) {lam : ℝ} (hlam : 0 < lam) :
    IsQuasiAlphaFirmlyNonexpansive r c (1 / 2) (nonexpansiveResolvent F lam) :=
  (isAlphaFirmlyNonexpansive_nonexpansiveResolvent hX hF hlam
    ⟨le_rfl, (by norm_num : (1 / 2 : ℝ) < 1)⟩).isQuasiAlphaFirmlyNonexpansive
    ((fixedPoints_nonexpansiveResolvent_eq hF hlam).symm ▸ hFix)

/-- Subsection 6.2 (lines 1089–1093, Opial branch via Corollary 5.5): in an $r$-uniformly convex
Banach space satisfying Opial's property, if `F : X → X` is nonexpansive with nonempty fixed-point
set and `0 < lam`, then for every `x₀ : X` the proximal resolvent iterates
`(nonexpansiveResolvent F lam)^[n] x₀` converge weakly (and their metric projections onto
`Function.fixedPoints F` converge strongly) to a unique `x_star ∈ Function.fixedPoints F`. -/
theorem existsUnique_fixedPoint_weak_and_metricProj_tendsto_nonexpansiveResolvent {r c : ℝ}
    (hX : IsRUniformConvexWith X r c) [HasOpial ℝ X] {F : X → X} (hF : LipschitzWith 1 F)
    (hFix : (Function.fixedPoints F).Nonempty) {lam : ℝ} (hlam : 0 < lam) (x₀ : X) :
    ∃! x_star : X, x_star ∈ Function.fixedPoints F ∧
      Tendsto (fun n ↦ toWeakSpace ℝ X ((nonexpansiveResolvent F lam)^[n] x₀))
        atTop (𝓝 (toWeakSpace ℝ X x_star)) ∧
      Tendsto (fun n ↦ metricProj (Function.fixedPoints F)
        ((nonexpansiveResolvent F lam)^[n] x₀)) atTop (𝓝 x_star) := by
  simpa only [fixedPoints_nonexpansiveResolvent_eq hF hlam] using
    existsUnique_fixedPoint_weak_and_metricProj_tendsto hX
      (lipschitzWith_one_nonexpansiveResolvent hF lam)
      (isQuasiAlphaFirmlyNonexpansive_half_nonexpansiveResolvent hX hF hFix hlam) x₀

/-- Subsection 6.2 (lines 1089–1093, general $r$-uniformly convex weak-cluster branch via
Corollary 5.8 part 1): for nonexpansive `F : X → X` with nonempty fixed-point set and `0 < lam`,
every weak sequential cluster point of `(nonexpansiveResolvent F lam)^[n] x₀` lies in
`Function.fixedPoints F` (and at least one such weak cluster point exists). -/
theorem exists_isWeakSeqClusterPt_nonexpansiveResolvent {r c : ℝ}
    (hX : IsRUniformConvexWith X r c) {F : X → X} (hF : LipschitzWith 1 F)
    (hFix : (Function.fixedPoints F).Nonempty) {lam : ℝ} (hlam : 0 < lam) (x₀ : X) :
    (∃ x_star ∈ Function.fixedPoints F,
        IsWeakSeqClusterPt (fun n ↦ (nonexpansiveResolvent F lam)^[n] x₀) x_star) ∧
      ∀ z, IsWeakSeqClusterPt (fun n ↦ (nonexpansiveResolvent F lam)^[n] x₀) z →
        z ∈ Function.fixedPoints F := by
  simpa only [fixedPoints_nonexpansiveResolvent_eq hF hlam] using
    (isQuasiAlphaFirmlyNonexpansive_half_nonexpansiveResolvent hX hF hFix
      hlam).exists_isWeakSeqClusterPt_and_mem_fixedPoints hX
      (lipschitzWith_one_nonexpansiveResolvent hF lam) x₀

/-- Subsection 6.2 (lines 1089–1093, Fréchet-smooth branch via Corollary 5.8 part 2): in an
$r$-uniformly convex Banach space with a Fréchet-differentiable norm, if `F : X → X` is
nonexpansive with nonempty fixed-point set and `0 < lam`, then for every `x₀ : X` the proximal
resolvent iterates `(nonexpansiveResolvent F lam)^[n] x₀` converge weakly to a unique fixed point
`x_star ∈ Function.fixedPoints F`. -/
theorem existsUnique_fixedPoint_tendsto_toWeakSpace_nonexpansiveResolvent {r c : ℝ}
    (hX : IsRUniformConvexWith X r c) [HasFrechetDiffNorm X] {F : X → X}
    (hF : LipschitzWith 1 F) (hFix : (Function.fixedPoints F).Nonempty) {lam : ℝ} (hlam : 0 < lam)
    (x₀ : X) :
    ∃! x_star : X, x_star ∈ Function.fixedPoints F ∧
      Tendsto (fun n ↦ toWeakSpace ℝ X ((nonexpansiveResolvent F lam)^[n] x₀))
        atTop (𝓝 (toWeakSpace ℝ X x_star)) := by
  simpa only [fixedPoints_nonexpansiveResolvent_eq hF hlam] using
    (isQuasiAlphaFirmlyNonexpansive_half_nonexpansiveResolvent hX hF hFix
      hlam).existsUnique_fixedPoint_tendsto_toWeakSpace hX
      (lipschitzWith_one_nonexpansiveResolvent hF lam) x₀

end CompleteResolvent

end SemigroupTheory

end Papers.arxiv_2104_05304
