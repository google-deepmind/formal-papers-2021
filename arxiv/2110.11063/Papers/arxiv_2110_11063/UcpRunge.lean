module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Covi, "Uniqueness for the
   Fractional Calderón Problem with Quasilocal Perturbations", arXiv:2110.11063v1 (submitted
   2021-10-21), https://arxiv.org/abs/2110.11063 (subsequently published in SIAM J. Math. Anal.,
   DOI: https://doi.org/10.1137/22m1478641). Original preprint copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_11063.LogStability
public import Papers.arxiv_2110_11063.Quasilocal
public import Papers.arxiv_2110_11063.WellPosedness

import TauCeti.Analysis.InnerProductSpace.Schmidt

/-!
# Unique Continuation and Qualitative / Quantitative Runge Approximation

This module formalizes Section 4 (unique continuation and qualitative Runge approximation for
finite-propagation and quasilocal perturbations) and Section 5 (quantitative Runge approximation
for `L²`-bounded quasilocal perturbations) of Giovanni Covi, *Uniqueness for the Fractional
Calderón Problem with Quasilocal Perturbations* (`arXiv:2110.11063v1`).

The finite-propagation results (`ucp_finite_propagation`, `dense_rungeSetTilde`,
`exists_runge_approx_finite_propagation`) are proved strictly under standard Lean axioms. The
quasilocal unique continuation and Runge approximation theorems (`ucp_quasilocal_of_exteriorShell`,
`ucp_quasilocal`, `dense_rungeSetL2`, `quantitative_runge_at_radius`,
`quantitative_runge_smooth_at_radius`, `quantitative_runge`) build on the radial logarithmic
stability estimate from `LogStability.lean`.

## Main declarations

* **Exterior-shell and open-exterior bridges**:
  `exteriorShell_eq_inter_exterior_closedNeighborhood`, `subset_exterior_iff_of_isOpen`,
  `exteriorShell_zero_of_subset_exterior`,
  `exteriorShell_subset_exterior_closedNeighborhood_hsSupport`.
* **Unique continuation properties**: `ucp_finite_propagation`, `ucp_quasilocal_of_exteriorShell`,
  `ucp_quasilocal`.
* **Qualitative Runge approximation**: `rungeSetTilde`, `rungeSubmoduleTilde`, `rungeSetL2`,
  `rungeSubmoduleL2`, `tildeToDomainLpCLM_poissonOp_sub_self_eq_of_disjoint`,
  `dense_rungeSetTilde`, `exists_runge_approx_finite_propagation`, `dense_rungeSetL2`,
  `exists_runge_approx_quasilocal`.
* **Quantitative Runge approximation**: `eventually_Qrunge_radius`, `quantitative_runge_at_radius`,
  `quantitative_runge_smooth_at_radius`, `quantitative_runge_of_eventually_pos`,
  `quantitative_runge`, `quantitative_runge_zero_decay_singularity_witness`.

## Source correspondence

* `MAIN.tex` (`arXiv:2110.11063v1`):
  * Section 4.1:
    * Theorem 4.1 (lines 430--436): `ucp_finite_propagation`.
    * Theorem 1.2 (lines 183--187 and 451--466): `ucp_quasilocal_of_exteriorShell`,
      `ucp_quasilocal`.
  * Section 4.2:
    * Proposition 4.5 (lines 486--503): `rungeSetTilde`,
      `rungeSubmoduleTilde`, `dense_rungeSetTilde`, `exists_runge_approx_finite_propagation`.
    * Proposition 4.6 (lines 505--515): `rungeSetL2`,
      `rungeSubmoduleL2`, `dense_rungeSetL2`, `exists_runge_approx_quasilocal`.
  * Section 5:
    * Theorem 5.1 (lines 521--567): `eventually_Qrunge_radius`,
      `quantitative_runge_at_radius`, `quantitative_runge_smooth_at_radius`,
      `quantitative_runge_of_eventually_pos`, `quantitative_runge`,
      `quantitative_runge_zero_decay_singularity_witness`.

## Formalization notes

* **Theorem 5.1 zero-decay singularity (`μ(R) = 0`, lines 521--567)**: when `μ(R) = 0` (for
  example, `Ψ = 0` with `μ ≡ 0`, witnessed by `quantitative_runge_zero_decay_singularity_witness`),
  the negative exponent `δ - 1 ∈ (-1, 0)` yields `μ(R)^{δ - 1} = 0^{δ - 1} = +∞` and the Step 3/5
  threshold `μ(R)^{1 - δ} = 0` cannot be inverted (whereas real-valued `Real.rpow` totalizes
  `0 ^ (δ - 1) = 0`). The unconditional theorem `quantitative_runge` states the control bound in
  `ℝ≥0∞` (`ENNReal.ofReal ‖f‖ ≤ (ENNReal.ofReal (μ R)) ^ (δ - 1) * ENNReal.ofReal ‖v.toLp‖`, which
  agrees with the real bound whenever `0 < μ R` and encodes `0 ^ (δ - 1) = ⊤` when `μ R = 0`),
  while `quantitative_runge_of_eventually_pos` recovers the exact real-valued inequality whenever
  `∀ᶠ r in atTop, 0 < μ r`.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_11063

open Filter FractionalSobolev MeasureTheory Metric PaperLib PaperLib.FractionalSobolev
  PaperLib.RealFracSobolev Set TauCeti TauCeti.RealFracSobolev TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Real Topology

/-! ### Part 1: Exterior-Shell and Open-Exterior Bridges -/

section GeometricBridges

/-- Bridge identity relating `exteriorShell Ω W r` to `W ∩ exterior (closedNeighborhood Ω r)`. -/
theorem exteriorShell_eq_inter_exterior_closedNeighborhood {E : Type*} [NormedAddCommGroup E]
    (Ω W : Set E) (r : ℝ) :
    exteriorShell Ω W r = W ∩ exterior (closedNeighborhood Ω r) := by
  ext x
  rw [mem_exteriorShell_iff, mem_inter_iff, mem_exterior_closedNeighborhood_iff]

/-- Symmetry of exterior containment for open sets: `Ω ⊆ exterior W ↔ W ⊆ exterior Ω`. -/
theorem subset_exterior_iff_of_isOpen {E : Type*} [TopologicalSpace E] {Ω W : Set E}
    (hΩ : IsOpen Ω) (hW : IsOpen W) :
    Ω ⊆ exterior W ↔ W ⊆ exterior Ω := by
  constructor
  · intro h x hxW
    rw [mem_exterior_iff]
    intro hxcl
    obtain ⟨y, hyW, hyΩ⟩ := mem_closure_iff.mp hxcl W hW hxW
    exact (mem_exterior_iff.mp (h hyΩ)) (subset_closure hyW)
  · intro h x hxΩ
    rw [mem_exterior_iff]
    intro hxcl
    obtain ⟨y, hyΩ, hyW⟩ := mem_closure_iff.mp hxcl Ω hΩ hxΩ
    exact (mem_exterior_iff.mp (h hyW)) (subset_closure hyΩ)

/-- When `W ⊆ exterior Ω`, the zero-radius exterior shell `exteriorShell Ω W 0` equals `W`. -/
theorem exteriorShell_zero_of_subset_exterior {E : Type*} [NormedAddCommGroup E]
    {Ω W : Set E} (hW : W ⊆ exterior Ω) :
    exteriorShell Ω W 0 = W := by
  rw [exteriorShell_eq_inter_exterior_closedNeighborhood, closedNeighborhood_zero,
    exterior_closure, inter_eq_left]
  exact hW

/-- For `u ∈ H̃^s(Ω)` (`0 ≤ s`), every exterior shell `exteriorShell Ω W r` is contained in
`exterior (closedNeighborhood (hsSupport hs u) r)`. -/
theorem exteriorShell_subset_exterior_closedNeighborhood_hsSupport
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {s : ℝ} (hs : 0 ≤ s) {Ω W : Set E}
    {u : RealFracSobolev E s} (hu : u ∈ tildeSubmodule E s Ω) (r : ℝ) :
    exteriorShell Ω W r ⊆ exterior (closedNeighborhood (hsSupport hs u) r) := by
  have hnbhd : closedNeighborhood (hsSupport hs u) r ⊆ closedNeighborhood Ω r := by
    rw [← closedNeighborhood_closure Ω r]
    exact closedNeighborhood_mono_set (hsSupport_subset_closure_of_mem_tildeSubmodule hs hu) r
  rw [exteriorShell_eq_inter_exterior_closedNeighborhood]
  exact inter_subset_right.trans (exterior_anti hnbhd)

end GeometricBridges

/-! ### Private Functional-Analytic and Logarithmic Helpers -/

section PrivateHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem restrictNegCLM_eq_zero_of_subset {s : ℝ} {U₁ U₂ : Set E} (h : U₁ ⊆ U₂)
    {T : NegFracSobolev E s} (hT : restrictNegCLM E s U₂ T = 0) :
    restrictNegCLM E s U₁ T = 0 := by
  ext v
  rw [restrictNegCLM_apply_coe, zero_apply]
  have h0 : restrictNegCLM E s U₂ T ⟨v.1, tildeSubmodule_mono h v.2⟩ = 0 := by
    rw [hT, zero_apply]
  simpa only [restrictNegCLM_apply_coe] using h0

private theorem eq_zero_of_mem_tildeSubmodule_empty {s : ℝ} {u : RealFracSobolev E s}
    (hu : u ∈ tildeSubmodule E s (∅ : Set E)) : u = 0 := by
  have h0 := mem_zeroOutsideSubmodule_iff.mp (tildeSubmodule_le_zeroOutsideSubmodule s ∅ hu)
  refine toLp_injective (Lp.ext ?_)
  filter_upwards [h0, Lp.coeFn_zero ℝ 2 (volume : Measure E)] with x hx hz
  rw [hx (notMem_empty x), toLp_zero, hz, Pi.zero_apply]

private theorem inner_restrictToDomainLp_eq_integral {Ω : Set E}
    (F : Lp ℝ 2 (volume.restrict Ω)) (f : Lp ℝ 2 (volume : Measure E)) :
    ⟪F, restrictToDomainLp Ω f⟫_ℝ = ∫ x in Ω, F x * f x ∂volume := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_restrictToDomainLp Ω f] with x hx
  change inner ℝ (F x) (restrictToDomainLp Ω f x) = F x * f x
  rw [RCLike.inner_apply, conj_trivial, hx, mul_comm]

private theorem restrictToDomainLp_eq_zero_of_disjoint {s : ℝ} {Ω W : Set E}
    (hΩ_meas : MeasurableSet Ω) (hdisj : Disjoint Ω W)
    {f : RealFracSobolev E s} (hf : f ∈ tildeSubmodule E s W) :
    restrictToDomainLp Ω f.toLp = 0 := by
  rw [restrictToDomainLp_eq_zero_iff_ae hΩ_meas]
  exact (mem_zeroOutsideSubmodule_iff.mp (tildeSubmodule_le_zeroOutsideSubmodule s W hf)).mono
    fun _ hx hxΩ ↦ hx (Set.disjoint_left.mp hdisj hxΩ)

private theorem abs_log_rpow_le_of_le_of_lt_one {a b σ : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) (hσ : 0 ≤ σ) :
    |Real.log a| ^ (-σ) ≤ |Real.log b| ^ (-σ) := by
  have hlog_a : Real.log a < 0 := Real.log_neg ha (lt_of_le_of_lt hab hb)
  have hlog_b : Real.log b < 0 := Real.log_neg (lt_of_lt_of_le ha hab) hb
  have habs_le : |Real.log b| ≤ |Real.log a| := by
    rw [abs_of_neg hlog_a, abs_of_neg hlog_b]
    exact neg_le_neg (Real.log_le_log ha hab)
  exact Real.rpow_le_rpow_of_nonpos (abs_pos.mpr hlog_b.ne) habs_le (neg_nonpos.mpr hσ)

private theorem abs_log_rpow_le_of_le_rpow {t u α σ : ℝ}
    (ht₀ : 0 < t) (ht₁ : t < 1) (hu₀ : 0 < u) (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hσ₀ : 0 < σ) (hσ₁ : σ < 1) (hle : u ≤ t ^ α) :
    u < 1 ∧ |Real.log u| ^ (-σ) ≤ α⁻¹ * |Real.log t| ^ (-σ) := by
  have hu₁ : u < 1 := lt_of_le_of_lt hle (Real.rpow_lt_one ht₀.le ht₁ hα₀)
  refine ⟨hu₁, ?_⟩
  have hlog_neg : Real.log t < 0 := Real.log_neg ht₀ ht₁
  have habs_ge : α * |Real.log t| ≤ |Real.log u| := by
    have hlog_u : Real.log u ≤ α * Real.log t :=
      (Real.log_le_log hu₀ hle).trans_eq (Real.log_rpow ht₀ α)
    rw [abs_of_neg hlog_neg, abs_of_neg (Real.log_neg hu₀ hu₁)]
    linarith
  calc |Real.log u| ^ (-σ)
      ≤ (α * |Real.log t|) ^ (-σ) :=
        Real.rpow_le_rpow_of_nonpos (mul_pos hα₀ (abs_pos.mpr hlog_neg.ne)) habs_ge
          (neg_nonpos.mpr hσ₀.le)
    _ = α ^ (-σ) * |Real.log t| ^ (-σ) := Real.mul_rpow hα₀.le (abs_nonneg _)
    _ ≤ α ^ (-(1 : ℝ)) * |Real.log t| ^ (-σ) :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_ge hα₀ hα₁ (by linarith))
          (Real.rpow_nonneg (abs_nonneg _) _)
    _ = α⁻¹ * |Real.log t| ^ (-σ) := by rw [Real.rpow_neg_one]

/-- Fundamental adjoint duality identity relating `homogSolOp` for `Ψ*` to `poissonOpSubSelfCLM`
for `Ψ`: `F (P_Ψ g - g) = -B_{Ψ*}(G₀(Ψ*) F, g)`. -/
private theorem homogSolOp_opAdjoint_poissonOp_sub_self [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    {Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s}
    (hΨ : Ψ ∈ B0Submodule E s) (hΨ0 : ZeroNotDirichletEigenvalue Ω Ψ)
    (F : DomainNegFracSobolev E s Ω) (g : RealFracSobolev E s) :
    F (poissonOpSubSelfCLM hs₀ hs₁ hΩ hΨ hΨ0 g) =
      -perturbationFormCLM (opAdjoint Ψ)
        (homogSolOp hs₀ hs₁ hΩ (opAdjoint_mem_B0Submodule hΨ)
          (hΨ0.opAdjoint hs₀ hs₁ hΩ hΨ) F).1 g := by
  let hΨa := opAdjoint_mem_B0Submodule hΨ
  let hΨa0 := hΨ0.opAdjoint hs₀ hs₁ hΩ hΨ
  set φ := homogSolOp hs₀ hs₁ hΩ hΨa hΨa0 F
  calc F (poissonOpSubSelfCLM hs₀ hs₁ hΩ hΨ hΨ0 g)
      = perturbationFormCLM (opAdjoint Ψ) φ.1
          (poissonOpSubSelfCLM hs₀ hs₁ hΩ hΨ hΨ0 g).1 :=
        (perturbationFormCLM_homogSolOp hs₀ hs₁ hΩ hΨa hΨa0 F _).symm
    _ = perturbationFormCLM (opAdjoint Ψ) φ.1 (poissonOp hs₀ hs₁ hΩ hΨ hΨ0 g - g) := by
        rw [coe_poissonOpSubSelfCLM]
    _ = perturbationFormCLM (opAdjoint Ψ) φ.1 (poissonOp hs₀ hs₁ hΩ hΨ hΨ0 g) -
          perturbationFormCLM (opAdjoint Ψ) φ.1 g := map_sub _ _ _
    _ = perturbationFormCLM Ψ (poissonOp hs₀ hs₁ hΩ hΨ hΨ0 g) φ.1 -
          perturbationFormCLM (opAdjoint Ψ) φ.1 g := by
        rw [perturbationFormCLM_opAdjoint]
    _ = 0 - perturbationFormCLM (opAdjoint Ψ) φ.1 g := by
        rw [perturbationFormCLM_poissonOp_eq_zero hs₀ hs₁ hΩ hΨ hΨ0 g φ.2]
    _ = -perturbationFormCLM (opAdjoint Ψ) φ.1 g := zero_sub _

private theorem restrictNegCLM_eq_zero_of_forall_smoothCompactSubmodule {s : ℝ} {W : Set E}
    {T : NegFracSobolev E s} (hT : ∀ g ∈ smoothCompactSubmodule E s W, T g = 0) :
    restrictNegCLM E s W T = 0 := by
  ext v
  rw [restrictNegCLM_apply_coe, zero_apply]
  have hclosed : IsClosed {w : RealFracSobolev E s | T w = 0} :=
    isClosed_eq T.continuous continuous_const
  let v₀ : RealFracSobolev E s := v.1
  have hv_cl : v₀ ∈ closure (smoothCompactSubmodule E s W : Set (RealFracSobolev E s)) := by
    have hv : v₀ ∈ tildeSubmodule E s W := v.2
    rwa [tildeSubmodule_def] at hv
  exact closure_minimal (fun g hg ↦ hT g hg) hclosed hv_cl

private theorem adjoint_restrictToDomainLp_apply_of_mem_tildeSubmodule {s : ℝ} {Ω : Set E}
    {u : RealFracSobolev E s} (hu : u ∈ tildeSubmodule E s Ω) :
    (restrictToDomainLp Ω).adjoint (restrictToDomainLp Ω u.toLp) = u.toLp := by
  refine ext_inner_right ℝ fun g ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, L2.inner_def, L2.inner_def]
  have hcongr : (∫ x in Ω, inner ℝ (restrictToDomainLp Ω u.toLp x) (restrictToDomainLp Ω g x)) =
      ∫ x in Ω, inner ℝ (u.toLp x) (g x) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_restrictToDomainLp Ω u.toLp, coeFn_restrictToDomainLp Ω g] with x h1 h2
    rw [h1, h2]
  rw [hcongr]
  refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
  filter_upwards [mem_zeroOutsideSubmodule_iff.mp
    (tildeSubmodule_le_zeroOutsideSubmodule s Ω hu)] with x hx hnot
  simp [hx hnot]

private theorem norm_restrictToDomainLp_le_one (Ω : Set E) :
    ‖restrictToDomainLp Ω‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    simpa only [one_mul] using norm_restrictToDomainLp_le Ω f

private theorem inner_l2Op_adjoint_eq_integral {s : ℝ} {Ω : Set E}
    (Ψ : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E))
    (u : RealFracSobolev E s) {v : RealFracSobolev E s} (hv : v ∈ tildeSubmodule E s Ω) :
    opAdjoint (l2OpToHsNegCLM E s Ψ) u v =
      ∫ x in Ω, (restrictToDomainLp Ω (Ψ.adjoint u.toLp)) x * v.toLp x ∂volume := by
  rw [opAdjoint_l2OpToHsNegCLM, l2OpToHsNegCLM_apply_apply,
    ← inner_restrictToDomainLp_eq_integral]
  rw [L2.inner_def, L2.inner_def]
  have hcongr : (∫ x in Ω, inner ℝ (restrictToDomainLp Ω (Ψ.adjoint u.toLp) x)
      (restrictToDomainLp Ω v.toLp x)) = ∫ x in Ω, inner ℝ ((Ψ.adjoint u.toLp) x) (v.toLp x) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_restrictToDomainLp Ω (Ψ.adjoint u.toLp),
      coeFn_restrictToDomainLp Ω v.toLp] with x h1 h2
    rw [h1, h2]
  rw [hcongr]
  refine (setIntegral_eq_integral_of_ae_compl_eq_zero ?_).symm
  filter_upwards [mem_zeroOutsideSubmodule_iff.mp
    (tildeSubmodule_le_zeroOutsideSubmodule s Ω hv)] with x hx hnot
  simp [hx hnot]

end PrivateHelpers

/-! ### Part 2: Unique Continuation Properties (Section 4.1) -/

section UniqueContinuation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Unique continuation property for finite-propagation perturbations**: for `[Nontrivial E]`,
`0 < s < 1`, open `W`, finite-propagation `Ψ : H^s(E) →L[ℝ] H^{-s}(E)`, and `u ∈ H̃^s(Ω)` such that
`((-Δ)^s u + Ψ u)|_W = 0` and
`(W ∩ exterior (closedNeighborhood Ω (propagation hs₀.le Ψ))).Nonempty`, one has `u = 0`. Proved
under standard Lean axioms. -/
theorem ucp_finite_propagation [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω W : Set E} (hW_open : IsOpen W)
    {Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s}
    (hΨ : HasFinitePropagation hs₀.le Ψ)
    {u : RealFracSobolev E s} (hu : u ∈ tildeSubmodule E s Ω)
    (hvan : restrictNegCLM E s W (perturbationFormCLM Ψ u) = 0)
    (hgeom : (W ∩ exterior (closedNeighborhood Ω (propagation hs₀.le Ψ))).Nonempty) :
    u = 0 := by
  set p : ℝ := propagation hs₀.le Ψ
  set W' : Set E := W ∩ exterior (closedNeighborhood Ω p)
  have hW'_open : IsOpen W' := hW_open.inter isOpen_exterior
  have hsupp_Ψ : negSupport hs₀.le (Ψ u) ⊆ closedNeighborhood Ω p :=
    (((hasPropagationBound_iff hs₀.le Ψ p).mp (hasPropagationBound_propagation hΨ)).2 u).trans <|
      by
        rw [← closedNeighborhood_closure Ω p]
        exact closedNeighborhood_mono_set
          (hsSupport_subset_closure_of_mem_tildeSubmodule hs₀.le hu) p
  have hdisj_Ψ : Disjoint (negSupport hs₀.le (Ψ u)) W' :=
    (disjoint_compl_right.mono_left hsupp_Ψ).mono_right
      (inter_subset_right.trans (exterior_closedNeighborhood_eq_compl Ω p).subset)
  have hΨ_zero : restrictNegCLM E s W' (Ψ u) = 0 :=
    (restrictNegCLM_eq_zero_iff_disjoint_negSupport hs₀.le hW'_open (Ψ u)).mpr hdisj_Ψ
  have hpert_zero : restrictNegCLM E s W' (perturbationFormCLM Ψ u) = 0 :=
    restrictNegCLM_eq_zero_of_subset inter_subset_left hvan
  have hΔ_zero : restrictNegCLM E s W' (fracDirichletFormCLM E s u) = 0 := by
    rw [perturbationFormCLM_def, add_apply, map_add, hΨ_zero, add_zero] at hpert_zero
    exact hpert_zero
  have hW'_ext : W' ⊆ (closure Ω)ᶜ := by
    rw [← exterior_def]
    exact inter_subset_right.trans (exterior_anti (subset_closedNeighborhood Ω p))
  exact eq_zero_of_fracDirichletForm_tilde_eq_zero hs₀ hs₁ hW'_open hgeom hW'_ext hu
    (by rwa [← restrictNegCLM_apply])

/-- **Exterior-shell unique continuation for quasilocal perturbations**: if `u ∈ H̃^s(Ω)` has
`(-Δ)^s u ∈ L²(Ω)` weakly and `((-Δ)^s u + Ψ u)|_{exteriorShell Ω W R₀} = 0` for some radius `R₀`,
where `Ω` is smooth bounded open, `W` is unbounded open, and `Ψ` is quasilocal with decay `μ`
satisfying `SatisfiesDecayCondition E s Ω W M μ` (`0 ≤ M`), then `u = 0`. -/
theorem ucp_quasilocal_of_exteriorShell [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω W : Set E} (hΩ_smooth : IsSmoothOpenSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hW_open : IsOpen W) (hW_unbdd : ¬ Bornology.IsBounded W)
    {Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s} {μ : ℝ → ℝ}
    (hΨ : IsQuasilocal hs₀.le Ψ μ)
    {M : ℝ} (hM : 0 ≤ M) (hdec : SatisfiesDecayCondition E s Ω W M μ)
    {u : RealFracSobolev E s} (hu : u ∈ tildeSubmodule E s Ω)
    (hf : ∃ f : Lp ℝ 2 (volume.restrict Ω), ∀ φ ∈ tildeSubmodule E s Ω,
      u.fracDirichletForm φ = ∫ x in Ω, f x * φ.toLp x ∂volume)
    {R₀ : ℝ}
    (hvan : restrictNegCLM E s (exteriorShell Ω W R₀) (perturbationFormCLM Ψ u) = 0) :
    u = 0 := by
  rcases Ω.eq_empty_or_nonempty with rfl | hΩ_ne
  · exact eq_zero_of_mem_tildeSubmodule_empty hu
  by_contra hu_ne
  obtain ⟨hμ_nn, hμ_tendsto, hΨ_bound⟩ := (isQuasilocal_iff hs₀.le Ψ μ).mp hΨ
  obtain ⟨f, hf_eq⟩ := hf
  have hf_ne : f ≠ 0 := by
    intro hf0
    have hsemi : u.fracSeminormSq = 0 := by
      rw [fracSeminormSq_def, hf_eq u hu, hf0, ← inner_restrictToDomainLp_eq_integral,
        inner_zero_left]
    obtain ⟨C, _, hC⟩ := exists_norm_sq_le_fracSeminormSq_on_tildeSubmodule hs₀ hs₁ hΩ_bdd
    have hsq : ‖u‖ ^ 2 ≤ 0 := by simpa only [hsemi, mul_zero] using hC u hu
    exact hu_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))
  have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf_ne
  set u₁ : RealFracSobolev E s := ‖f‖⁻¹ • u
  set v : Lp ℝ 2 (volume.restrict Ω) := ‖f‖⁻¹ • f
  have hu₁_mem : u₁ ∈ tildeSubmodule E s Ω := (tildeSubmodule E s Ω).smul_mem _ hu
  have hu₁_ne : u₁ ≠ 0 := smul_ne_zero (inv_ne_zero hf_pos.ne') hu_ne
  have hu₁_pos : 0 < ‖u₁‖ := norm_pos_iff.mpr hu₁_ne
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hf_pos.le), inv_mul_cancel₀ hf_pos.ne']
  have hu₁_eq : ∀ φ ∈ tildeSubmodule E s Ω,
      u₁.fracDirichletForm φ +
        ∫ x in Ω, ((0 : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume.restrict Ω))
          (restrictToDomainLp Ω u₁.toLp)) x * φ.toLp x ∂volume =
          ∫ x in Ω, v x * φ.toLp x ∂volume := fun φ hφ ↦ by
    have h0 : ∫ x in Ω, (0 : Lp ℝ 2 (volume.restrict Ω)) x * φ.toLp x ∂volume = 0 := by
      rw [← inner_restrictToDomainLp_eq_integral, inner_zero_left]
    rw [zero_apply, h0, add_zero, fracDirichletForm_smul_left, hf_eq φ hφ,
      ← inner_restrictToDomainLp_eq_integral, ← inner_restrictToDomainLp_eq_integral,
      real_inner_smul_left]
  have hvan₁ : restrictNegCLM E s (exteriorShell Ω W R₀) (perturbationFormCLM Ψ u₁) = 0 := by
    simp only [u₁, map_smul, hvan, smul_zero]
  have hmul_tendsto : Tendsto (fun r ↦ μ r * ‖u₁‖) atTop (𝓝 0) := by
    simpa only [zero_mul] using hμ_tendsto.mul_const ‖u₁‖
  have hev_le : ∀ᶠ r in atTop,
      ‖domainLpToNegCLM E s Ω v‖ ≤
        radialLogConst E s Ω W M r * |Real.log (μ r * ‖u₁‖)| ^ (-radialLogExp E s Ω W r) := by
    filter_upwards [eventually_ge_atTop (max 1 R₀),
      hmul_tendsto.eventually (Iio_mem_nhds zero_lt_one)] with r hr hμu_lt
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left 1 R₀) hr)
    have hr_R₀ : R₀ ≤ r := le_trans (le_max_right 1 R₀) hr
    set W_r : Set E := exteriorShell Ω W r
    have hpert_r : restrictNegCLM E s W_r (perturbationFormCLM Ψ u₁) = 0 :=
      restrictNegCLM_eq_zero_of_subset (exteriorShell_anti Ω W hr_R₀) hvan₁
    have hΔ_eq_neg : restrictNegCLM E s W_r (fracDirichletFormCLM E s u₁) =
        -restrictNegCLM E s W_r (Ψ u₁) := by
      rw [perturbationFormCLM_def, add_apply, map_add] at hpert_r
      exact eq_neg_of_add_eq_zero_left hpert_r
    set η : ℝ := ‖restrictNegCLM E s W_r (fracDirichletFormCLM E s u₁)‖
    have hη_le : η ≤ μ r * ‖u₁‖ := by
      calc η = ‖restrictNegCLM E s W_r (Ψ u₁)‖ := by dsimp only [η]; rw [hΔ_eq_neg, norm_neg]
        _ ≤ ‖restrictNegCLM E s (exterior (closedNeighborhood (hsSupport hs₀.le u₁) r)) (Ψ u₁)‖ :=
            norm_restrictNegCLM_mono
              (exteriorShell_subset_exterior_closedNeighborhood_hsSupport hs₀.le hu₁_mem r) (Ψ u₁)
        _ ≤ μ r * ‖u₁‖ := hΨ_bound u₁ r hr_pos
    have hη_lt : η < 1 := lt_of_le_of_lt hη_le hμu_lt
    have hη_pos : 0 < η := by
      dsimp only [η]; rw [restrictNegCLM_apply]
      exact fracDirichletForm_tilde_norm_pos_of_ne_zero hs₀ hs₁ (isOpen_exteriorShell hW_open r)
        (exteriorShell_nonempty_of_isBounded_not_isBounded hΩ_bdd hW_unbdd r)
        (exteriorShell_subset_compl_closure Ω W r) hu₁_mem hu₁_ne
    have hstab := logStability_perturbed_radial hs₀ hs₁ hΩ_smooth hΩ_bdd hΩ_ne hW_open hW_unbdd
      (Ψ := 0) hM (by simp [hM]) hv_norm hu₁_mem hu₁_eq hη_lt
    exact hstab.trans (mul_le_mul_of_nonneg_left
      (abs_log_rpow_le_of_le_of_lt_one hη_pos hη_le hμu_lt (radialLogExp_pos s Ω W r).le)
      (radialLogConst_pos s Ω W M r).le)
  have hrhs_tendsto : Tendsto (fun r ↦ radialLogConst E s Ω W M r *
      |Real.log (μ r * ‖u₁‖)| ^ (-radialLogExp E s Ω W r)) atTop (𝓝 0) :=
    tendsto_radialLog_mul_const hdec hμ_tendsto ((eventually_gt_atTop 0).mono fun r hr ↦ hμ_nn r hr)
      hu₁_pos
  have hnorm_le : ‖domainLpToNegCLM E s Ω v‖ ≤ 0 := ge_of_tendsto hrhs_tendsto hev_le
  have hvDual0 : domainLpToNegCLM E s Ω v = 0 :=
    norm_eq_zero.mp (le_antisymm hnorm_le (norm_nonneg _))
  have hv0 : v = 0 := domainLpToNegCLM_injective hΩ_smooth.isOpen (hvDual0.trans (map_zero _).symm)
  rw [hv0, norm_zero] at hv_norm
  norm_num at hv_norm

/-- **Unique continuation property for quasilocal perturbations**: for `[Nontrivial E]`,
`0 < s < 1`, smooth bounded open `Ω`, unbounded open `W`, quasilocal `Ψ : H^s(E) →L[ℝ] H^{-s}(E)`
with decay function `μ` satisfying `SatisfiesDecayCondition E s Ω W M μ` (`0 ≤ M`), and
`u ∈ H̃^s(Ω)` with `(-Δ)^s u ∈ L²(Ω)` weakly and `((-Δ)^s u + Ψ u)|_W = 0`, one has `u = 0`. -/
theorem ucp_quasilocal [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω W : Set E} (hΩ_smooth : IsSmoothOpenSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hW_open : IsOpen W) (hW_unbdd : ¬ Bornology.IsBounded W)
    {Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s} {μ : ℝ → ℝ}
    (hΨ : IsQuasilocal hs₀.le Ψ μ)
    {M : ℝ} (hM : 0 ≤ M) (hdec : SatisfiesDecayCondition E s Ω W M μ)
    {u : RealFracSobolev E s} (hu : u ∈ tildeSubmodule E s Ω)
    (hf : ∃ f : Lp ℝ 2 (volume.restrict Ω), ∀ φ ∈ tildeSubmodule E s Ω,
      u.fracDirichletForm φ = ∫ x in Ω, f x * φ.toLp x ∂volume)
    (hvan : restrictNegCLM E s W (perturbationFormCLM Ψ u) = 0) :
    u = 0 :=
  ucp_quasilocal_of_exteriorShell hs₀ hs₁ hΩ_smooth hΩ_bdd hW_open hW_unbdd hΨ hM hdec hu hf
    (R₀ := 0) (restrictNegCLM_eq_zero_of_subset (exteriorShell_subset_left Ω W 0) hvan)

end UniqueContinuation

/-! ### Part 3: Qualitative Runge Approximation Properties (Section 4.2) -/

section QualitativeRunge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The Runge approximation set `{P_Ψ f - f : f ∈ C_c^∞(W)}` in `H̃^s(Ω)`. -/
def rungeSetTilde [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    {Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s}
    (hΨ : Ψ ∈ B0Submodule E s) (hΨ0 : ZeroNotDirichletEigenvalue Ω Ψ)
    (W : Set E) : Set (tildeSubmodule E s Ω) :=
  {u : tildeSubmodule E s Ω |
    ∃ (f : E → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f),
      tsupport f ⊆ W ∧
        u = poissonOpSubSelfCLM hs₀ hs₁ hΩ hΨ hΨ0 (ofCompactSupport hf hc)}

theorem rungeSetTilde_def [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    {Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s}
    (hΨ : Ψ ∈ B0Submodule E s) (hΨ0 : ZeroNotDirichletEigenvalue Ω Ψ)
    (W : Set E) :
    rungeSetTilde hs₀ hs₁ hΩ hΨ hΨ0 W =
      {u : tildeSubmodule E s Ω |
        ∃ (f : E → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f),
          tsupport f ⊆ W ∧
            u = poissonOpSubSelfCLM hs₀ hs₁ hΩ hΨ hΨ0 (ofCompactSupport hf hc)} := by rfl

@[simp, grind =]
theorem mem_rungeSetTilde_iff [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    {Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s}
    (hΨ : Ψ ∈ B0Submodule E s) (hΨ0 : ZeroNotDirichletEigenvalue Ω Ψ)
    {W : Set E} {u : tildeSubmodule E s Ω} :
    u ∈ rungeSetTilde hs₀ hs₁ hΩ hΨ hΨ0 W ↔
      ∃ (f : E → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f),
        tsupport f ⊆ W ∧
          u = poissonOpSubSelfCLM hs₀ hs₁ hΩ hΨ hΨ0 (ofCompactSupport hf hc) := Iff.rfl

/-- Linear subspace of `H̃^s(Ω)` whose carrier is `rungeSetTilde`. -/
def rungeSubmoduleTilde [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    {Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s}
    (hΨ : Ψ ∈ B0Submodule E s) (hΨ0 : ZeroNotDirichletEigenvalue Ω Ψ)
    (W : Set E) : Submodule ℝ (tildeSubmodule E s Ω) :=
  (smoothCompactSubmodule E s W).map
    (poissonOpSubSelfCLM hs₀ hs₁ hΩ hΨ hΨ0).toLinearMap

theorem rungeSubmoduleTilde_def [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    {Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s}
    (hΨ : Ψ ∈ B0Submodule E s) (hΨ0 : ZeroNotDirichletEigenvalue Ω Ψ)
    (W : Set E) :
    rungeSubmoduleTilde hs₀ hs₁ hΩ hΨ hΨ0 W =
      (smoothCompactSubmodule E s W).map
        (poissonOpSubSelfCLM hs₀ hs₁ hΩ hΨ hΨ0).toLinearMap := by rfl

@[simp]
theorem coe_rungeSubmoduleTilde [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    {Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s}
    (hΨ : Ψ ∈ B0Submodule E s) (hΨ0 : ZeroNotDirichletEigenvalue Ω Ψ)
    (W : Set E) :
    (rungeSubmoduleTilde hs₀ hs₁ hΩ hΨ hΨ0 W : Set (tildeSubmodule E s Ω)) =
      rungeSetTilde hs₀ hs₁ hΩ hΨ hΨ0 W := by
  ext u
  simp only [SetLike.mem_coe, rungeSubmoduleTilde_def, Submodule.mem_map,
    mem_smoothCompactSubmodule_iff, ContinuousLinearMap.coe_coe, mem_rungeSetTilde_iff]
  constructor
  · rintro ⟨_, ⟨f, hf, hc, hsupp, rfl⟩, rfl⟩
    exact ⟨f, hf, hc, hsupp, rfl⟩
  · rintro ⟨f, hf, hc, hsupp, rfl⟩
    exact ⟨ofCompactSupport hf hc, ⟨f, hf, hc, hsupp, rfl⟩, rfl⟩

/-- The `L²(Ω)` Runge approximation set `{(P_Ψ f - f)|_Ω : f ∈ C_c^∞(W)}` in
`Lp ℝ 2 (volume.restrict Ω)`. -/
def rungeSetL2 [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    {Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s}
    (hΨ : Ψ ∈ B0Submodule E s) (hΨ0 : ZeroNotDirichletEigenvalue Ω Ψ)
    (W : Set E) : Set (Lp ℝ 2 (volume.restrict Ω)) :=
  {g : Lp ℝ 2 (volume.restrict Ω) |
    ∃ (f : E → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f),
      tsupport f ⊆ W ∧
        g = tildeToDomainLpCLM E s Ω
          (poissonOpSubSelfCLM hs₀ hs₁ hΩ hΨ hΨ0 (ofCompactSupport hf hc))}

theorem rungeSetL2_def [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    {Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s}
    (hΨ : Ψ ∈ B0Submodule E s) (hΨ0 : ZeroNotDirichletEigenvalue Ω Ψ)
    (W : Set E) :
    rungeSetL2 hs₀ hs₁ hΩ hΨ hΨ0 W =
      {g : Lp ℝ 2 (volume.restrict Ω) |
        ∃ (f : E → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f),
          tsupport f ⊆ W ∧
            g = tildeToDomainLpCLM E s Ω
              (poissonOpSubSelfCLM hs₀ hs₁ hΩ hΨ hΨ0 (ofCompactSupport hf hc))} := by rfl

@[simp, grind =]
theorem mem_rungeSetL2_iff [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    {Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s}
    (hΨ : Ψ ∈ B0Submodule E s) (hΨ0 : ZeroNotDirichletEigenvalue Ω Ψ)
    {W : Set E} {g : Lp ℝ 2 (volume.restrict Ω)} :
    g ∈ rungeSetL2 hs₀ hs₁ hΩ hΨ hΨ0 W ↔
      ∃ (f : E → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f),
        tsupport f ⊆ W ∧
          g = tildeToDomainLpCLM E s Ω
            (poissonOpSubSelfCLM hs₀ hs₁ hΩ hΨ hΨ0 (ofCompactSupport hf hc)) := Iff.rfl

/-- Linear subspace of `Lp ℝ 2 (volume.restrict Ω)` whose carrier is `rungeSetL2`. -/
def rungeSubmoduleL2 [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    {Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s}
    (hΨ : Ψ ∈ B0Submodule E s) (hΨ0 : ZeroNotDirichletEigenvalue Ω Ψ)
    (W : Set E) : Submodule ℝ (Lp ℝ 2 (volume.restrict Ω)) :=
  (rungeSubmoduleTilde hs₀ hs₁ hΩ hΨ hΨ0 W).map (tildeToDomainLpCLM E s Ω).toLinearMap

theorem rungeSubmoduleL2_def [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    {Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s}
    (hΨ : Ψ ∈ B0Submodule E s) (hΨ0 : ZeroNotDirichletEigenvalue Ω Ψ)
    (W : Set E) :
    rungeSubmoduleL2 hs₀ hs₁ hΩ hΨ hΨ0 W =
      (rungeSubmoduleTilde hs₀ hs₁ hΩ hΨ hΨ0 W).map
        (tildeToDomainLpCLM E s Ω).toLinearMap := by rfl

@[simp]
theorem coe_rungeSubmoduleL2 [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    {Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s}
    (hΨ : Ψ ∈ B0Submodule E s) (hΨ0 : ZeroNotDirichletEigenvalue Ω Ψ)
    (W : Set E) :
    (rungeSubmoduleL2 hs₀ hs₁ hΩ hΨ hΨ0 W : Set (Lp ℝ 2 (volume.restrict Ω))) =
      rungeSetL2 hs₀ hs₁ hΩ hΨ hΨ0 W := by
  ext g
  simp only [SetLike.mem_coe, rungeSubmoduleL2_def, Submodule.mem_map, ContinuousLinearMap.coe_coe,
    mem_rungeSetL2_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [← SetLike.mem_coe, coe_rungeSubmoduleTilde, mem_rungeSetTilde_iff] at hu
    obtain ⟨f, hf, hc, hsupp, rfl⟩ := hu
    exact ⟨f, hf, hc, hsupp, rfl⟩
  · rintro ⟨f, hf, hc, hsupp, rfl⟩
    refine ⟨poissonOpSubSelfCLM hs₀ hs₁ hΩ hΨ hΨ0 (ofCompactSupport hf hc), ?_, rfl⟩
    rw [← SetLike.mem_coe, coe_rungeSubmoduleTilde, mem_rungeSetTilde_iff]
    exact ⟨f, hf, hc, hsupp, rfl⟩

/-- When `Ω` is measurable and disjoint from `W`, the `L²(Ω)` restriction of `P_Ψ f - f` equals
`restrictToDomainLp Ω (P_Ψ f).toLp` for every `f ∈ H̃^s(W)`. -/
theorem tildeToDomainLpCLM_poissonOp_sub_self_eq_of_disjoint [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {Ω W : Set E} (hΩ_meas : MeasurableSet Ω)
    (hΩ : Bornology.IsBounded Ω) (hdisj : Disjoint Ω W)
    {Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s}
    (hΨ : Ψ ∈ B0Submodule E s) (hΨ0 : ZeroNotDirichletEigenvalue Ω Ψ)
    {f : RealFracSobolev E s} (hf : f ∈ tildeSubmodule E s W) :
    tildeToDomainLpCLM E s Ω (poissonOpSubSelfCLM hs₀ hs₁ hΩ hΨ hΨ0 f) =
      restrictToDomainLp Ω (poissonOp hs₀ hs₁ hΩ hΨ hΨ0 f).toLp := by
  rw [tildeToDomainLpCLM_apply, coe_poissonOpSubSelfCLM, toLp_sub, map_sub,
    restrictToDomainLp_eq_zero_of_disjoint hΩ_meas hdisj hf, sub_zero]

/-- **Qualitative Runge approximation in `H̃^s(Ω)` for finite-propagation perturbations**: for
`[Nontrivial E]`, `0 < s < 1`, bounded `Ω`, open `W`, finite-propagation `Ψ ∈ B₀(H^s, H^{-s})`
with `ZeroNotDirichletEigenvalue Ω Ψ`, and `(W ∩ exterior (closedNeighborhood Ω (propagation
hs₀.le Ψ))).Nonempty`, the Runge set `rungeSetTilde` is dense in `tildeSubmodule E s Ω`. Proved
under standard Lean axioms. -/
theorem dense_rungeSetTilde [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω W : Set E} (hΩ_bdd : Bornology.IsBounded Ω) (hW_open : IsOpen W)
    {Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s}
    (hΨ : Ψ ∈ B0Submodule E s) (hΨ0 : ZeroNotDirichletEigenvalue Ω Ψ)
    (hΨ_fin : HasFinitePropagation hs₀.le Ψ)
    (hgeom : (W ∩ exterior (closedNeighborhood Ω (propagation hs₀.le Ψ))).Nonempty) :
    Dense (rungeSetTilde hs₀ hs₁ hΩ_bdd hΨ hΨ0 W) := by
  set M := rungeSubmoduleTilde hs₀ hs₁ hΩ_bdd hΨ hΨ0 W
  rw [← coe_rungeSubmoduleTilde, Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro x hx_orth
  let F : DomainNegFracSobolev E s Ω := InnerProductSpace.toDual ℝ (tildeSubmodule E s Ω) x
  let hΨa := opAdjoint_mem_B0Submodule hΨ
  let hΨa0 := hΨ0.opAdjoint hs₀ hs₁ hΩ_bdd hΨ
  set φ : tildeSubmodule E s Ω := homogSolOp hs₀ hs₁ hΩ_bdd hΨa hΨa0 F
  have hvan_smooth : ∀ g ∈ smoothCompactSubmodule E s W,
      perturbationFormCLM (opAdjoint Ψ) φ.1 g = 0 := fun g hg ↦ by
    have hu_mem : poissonOpSubSelfCLM hs₀ hs₁ hΩ_bdd hΨ hΨ0 g ∈ M :=
      Submodule.mem_map_of_mem hg
    have hF0 : F (poissonOpSubSelfCLM hs₀ hs₁ hΩ_bdd hΨ hΨ0 g) = 0 := by
      change ⟪x, poissonOpSubSelfCLM hs₀ hs₁ hΩ_bdd hΨ hΨ0 g⟫_ℝ = 0
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal M x).mp hx_orth _ hu_mem
    have hdual := homogSolOp_opAdjoint_poissonOp_sub_self hs₀ hs₁ hΩ_bdd hΨ hΨ0 F g
    dsimp only [φ]
    linarith
  have hvan : restrictNegCLM E s W (perturbationFormCLM (opAdjoint Ψ) φ.1) = 0 :=
    restrictNegCLM_eq_zero_of_forall_smoothCompactSubmodule hvan_smooth
  have hgeom_adj :
      (W ∩ exterior (closedNeighborhood Ω (propagation hs₀.le (opAdjoint Ψ)))).Nonempty := by
    rwa [propagation_opAdjoint_eq hs₀.le Ψ]
  have hφ0 : φ.1 = 0 := ucp_finite_propagation hs₀ hs₁ hW_open
    (hasFinitePropagation_opAdjoint hΨ_fin) φ.2 hvan hgeom_adj
  have hF0 : F = 0 := by
    ext v
    rw [zero_apply, ← perturbationFormCLM_homogSolOp hs₀ hs₁ hΩ_bdd hΨa hΨa0 F v, hφ0, map_zero,
      zero_apply]
  exact (InnerProductSpace.toDual ℝ (tildeSubmodule E s Ω)).injective
    (hF0.trans (map_zero _).symm)

/-- Ergonomic `ε`-approximation form of `dense_rungeSetTilde`: every `v ∈ H̃^s(Ω)` can be
approximated within `ε > 0` in `H^s(E)` by `P_Ψ f - f` with `f ∈ C_c^∞(W)`. -/
theorem exists_runge_approx_finite_propagation [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω W : Set E} (hΩ_bdd : Bornology.IsBounded Ω) (hW_open : IsOpen W)
    {Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s}
    (hΨ : Ψ ∈ B0Submodule E s) (hΨ0 : ZeroNotDirichletEigenvalue Ω Ψ)
    (hΨ_fin : HasFinitePropagation hs₀.le Ψ)
    (hgeom : (W ∩ exterior (closedNeighborhood Ω (propagation hs₀.le Ψ))).Nonempty)
    {v : RealFracSobolev E s} (hv : v ∈ tildeSubmodule E s Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : E → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f),
      tsupport f ⊆ W ∧
        ‖poissonOp hs₀ hs₁ hΩ_bdd hΨ hΨ0 (ofCompactSupport hf hc) -
          ofCompactSupport hf hc - v‖ < ε := by
  obtain ⟨u, hdist, hu_mem⟩ := Metric.dense_iff.mp
    (dense_rungeSetTilde hs₀ hs₁ hΩ_bdd hW_open hΨ hΨ0 hΨ_fin hgeom) ⟨v, hv⟩ ε hε
  obtain ⟨f, hf, hc, hsupp, rfl⟩ := (mem_rungeSetTilde_iff hs₀ hs₁ hΩ_bdd hΨ hΨ0).mp hu_mem
  refine ⟨f, hf, hc, hsupp, ?_⟩
  rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, coe_poissonOpSubSelfCLM] at hdist
  exact hdist

/-- **Qualitative Runge approximation in `L²(Ω)` for quasilocal perturbations**: for
`[Nontrivial E]`, `0 < s < 1`, smooth bounded open `Ω`, unbounded open `W`, `L²`-quasilocal
`Ψ : L²(E) →L[ℝ] L²(E)` with `ZeroNotDirichletEigenvalue Ω (l2OpToHsNegCLM E s Ψ)` and decay
function `μ` satisfying `SatisfiesDecayCondition E s Ω W M μ` (`0 ≤ M`), the `L²(Ω)` Runge set
`rungeSetL2` is dense in `Lp ℝ 2 (volume.restrict Ω)`. -/
theorem dense_rungeSetL2 [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω W : Set E} (hΩ_smooth : IsSmoothOpenSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hW_open : IsOpen W) (hW_unbdd : ¬ Bornology.IsBounded W)
    {Ψ : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E)}
    (hΨ0 : ZeroNotDirichletEigenvalue Ω (l2OpToHsNegCLM E s Ψ))
    {μ : ℝ → ℝ} (hΨq : IsL2Quasilocal Ψ μ)
    {M : ℝ} (hM : 0 ≤ M) (hdec : SatisfiesDecayCondition E s Ω W M μ) :
    Dense (rungeSetL2 hs₀ hs₁ hΩ_bdd (l2OpToHsNegCLM_mem_B0Submodule Ψ) hΨ0 W) := by
  let hΨ_B0 := l2OpToHsNegCLM_mem_B0Submodule (E := E) (s := s) Ψ
  set N := rungeSubmoduleL2 hs₀ hs₁ hΩ_bdd hΨ_B0 hΨ0 W
  rw [← coe_rungeSubmoduleL2, Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro F hF_orth
  let Fdual : DomainNegFracSobolev E s Ω := domainLpToNegCLM E s Ω F
  let hΨa := opAdjoint_mem_B0Submodule hΨ_B0
  let hΨa0 := hΨ0.opAdjoint hs₀ hs₁ hΩ_bdd hΨ_B0
  set φ : tildeSubmodule E s Ω := homogSolOp hs₀ hs₁ hΩ_bdd hΨa hΨa0 Fdual
  have hvan_smooth : ∀ g ∈ smoothCompactSubmodule E s W,
      perturbationFormCLM (opAdjoint (l2OpToHsNegCLM E s Ψ)) φ.1 g = 0 := fun g hg ↦ by
    have hmem : tildeToDomainLpCLM E s Ω (poissonOpSubSelfCLM hs₀ hs₁ hΩ_bdd hΨ_B0 hΨ0 g) ∈
        N := Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hg)
    have hF0 : Fdual (poissonOpSubSelfCLM hs₀ hs₁ hΩ_bdd hΨ_B0 hΨ0 g) = 0 := by
      dsimp only [Fdual]
      rw [domainLpToNegCLM_apply_apply, ← tildeToDomainLpCLM_apply, real_inner_comm]
      exact (Submodule.mem_orthogonal N F).mp hF_orth _ hmem
    have hdual := homogSolOp_opAdjoint_poissonOp_sub_self hs₀ hs₁ hΩ_bdd hΨ_B0 hΨ0 Fdual g
    dsimp only [φ]
    linarith
  have hvan :
      restrictNegCLM E s W (perturbationFormCLM (opAdjoint (l2OpToHsNegCLM E s Ψ)) φ.1) = 0 :=
    restrictNegCLM_eq_zero_of_forall_smoothCompactSubmodule hvan_smooth
  have hf_weak : ∃ f : Lp ℝ 2 (volume.restrict Ω), ∀ v ∈ tildeSubmodule E s Ω,
      φ.1.fracDirichletForm v = ∫ x in Ω, f x * v.toLp x ∂volume := by
    refine ⟨F - restrictToDomainLp Ω (Ψ.adjoint φ.1.toLp), fun v hv ↦ ?_⟩
    have hform := homogSolOp_apply_form hs₀ hs₁ hΩ_bdd hΨa hΨa0 Fdual hv
    rw [perturbationFormCLM_apply, inner_l2Op_adjoint_eq_integral Ψ φ.1 hv] at hform
    have hF_int : Fdual ⟨v, hv⟩ = ∫ x in Ω, F x * v.toLp x ∂volume := by
      dsimp only [Fdual]
      rw [domainLpToNegCLM_apply_apply, inner_restrictToDomainLp_eq_integral]
    rw [← inner_restrictToDomainLp_eq_integral, inner_sub_left,
      inner_restrictToDomainLp_eq_integral, inner_restrictToDomainLp_eq_integral]
    linarith
  have hφ0 : φ.1 = 0 :=
    ucp_quasilocal hs₀ hs₁ hΩ_smooth hΩ_bdd hW_open hW_unbdd
      (isQuasilocal_opAdjoint hs₀.le (isQuasilocal_l2OpToHsNegCLM hs₀.le hΨq)) hM hdec φ.2
      hf_weak hvan
  have hFdual0 : Fdual = 0 := by
    ext v
    rw [zero_apply, ← perturbationFormCLM_homogSolOp hs₀ hs₁ hΩ_bdd hΨa hΨa0 Fdual v, hφ0,
      map_zero, zero_apply]
  exact domainLpToNegCLM_injective hΩ_smooth.isOpen (hFdual0.trans (map_zero _).symm)

/-- Ergonomic `ε`-approximation form of `dense_rungeSetL2`: every `g ∈ L²(Ω)` can be approximated
within `ε > 0` in `L²(Ω)` by `(P_Ψ f - f)|_Ω` with `f ∈ C_c^∞(W)`. -/
theorem exists_runge_approx_quasilocal [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω W : Set E} (hΩ_smooth : IsSmoothOpenSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hW_open : IsOpen W) (hW_unbdd : ¬ Bornology.IsBounded W)
    {Ψ : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E)}
    (hΨ0 : ZeroNotDirichletEigenvalue Ω (l2OpToHsNegCLM E s Ψ))
    {μ : ℝ → ℝ} (hΨq : IsL2Quasilocal Ψ μ)
    {M : ℝ} (hM : 0 ≤ M) (hdec : SatisfiesDecayCondition E s Ω W M μ)
    (g : Lp ℝ 2 (volume.restrict Ω)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : E → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f),
      tsupport f ⊆ W ∧
        ‖tildeToDomainLpCLM E s Ω
            (poissonOpSubSelfCLM hs₀ hs₁ hΩ_bdd (l2OpToHsNegCLM_mem_B0Submodule Ψ) hΨ0
              (ofCompactSupport hf hc)) - g‖ < ε := by
  obtain ⟨h, hdist, hh_mem⟩ := Metric.dense_iff.mp
    (dense_rungeSetL2 hs₀ hs₁ hΩ_smooth hΩ_bdd hW_open hW_unbdd hΨ0 hΨq hM hdec) g ε hε
  obtain ⟨f, hf, hc, hsupp, rfl⟩ :=
    (mem_rungeSetL2_iff hs₀ hs₁ hΩ_bdd (l2OpToHsNegCLM_mem_B0Submodule Ψ) hΨ0).mp hh_mem
  refine ⟨f, hf, hc, hsupp, ?_⟩
  rwa [Metric.mem_ball, dist_eq_norm] at hdist

end QualitativeRunge

/-! ### Part 4: Quantitative Runge Approximation (Section 5) -/

section QuantitativeRunge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Eventual radius selection for quantitative Runge approximation**: under
`SatisfiesDecayCondition E s Ω W M μ`, `μ → 0`, and eventual positivity `∀ᶠ r in atTop, 0 < μ r`,
for any `ε > 0`, `0 < δ < 1`, and `0 ≤ C`, every sufficiently large radius `R` satisfies `0 < R`,
`0 < μ R`, `μ R ^ (1 - δ) + C * μ R < 1`, and
`radialLogConst E s Ω W M R * |Real.log (μ R ^ (1 - δ) + C * μ R)| ^ (-radialLogExp E s Ω W R) < ε`.
-/
theorem eventually_Qrunge_radius {s : ℝ} {Ω W : Set E} {M : ℝ} {μ : ℝ → ℝ}
    (hdecay : SatisfiesDecayCondition E s Ω W M μ) (hμ_tendsto : Tendsto μ atTop (𝓝 0))
    (hμ_pos : ∀ᶠ r in atTop, 0 < μ r)
    {ε δ C : ℝ} (hε : 0 < ε) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hC : 0 ≤ C) :
    ∀ᶠ R in atTop,
      0 < R ∧
      0 < μ R ∧
      μ R ^ (1 - δ) + C * μ R < 1 ∧
      radialLogConst E s Ω W M R *
        |Real.log (μ R ^ (1 - δ) + C * μ R)| ^ (-radialLogExp E s Ω W R) < ε := by
  set α : ℝ := (1 - δ) / 2
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  have hα_lt_one : α < 1 := by dsimp only [α]; linarith
  have hC1_pos : 0 < C + 1 := by linarith
  set t₀ : ℝ := min (1 / 2) (min ((C + 1) ^ (-(1 / δ))) ((1 / 2 : ℝ) ^ (1 / α)))
  have ht₀_pos : 0 < t₀ := lt_min (by norm_num)
    (lt_min (Real.rpow_pos_of_pos hC1_pos _) (Real.rpow_pos_of_pos (by norm_num) _))
  filter_upwards [eventually_gt_atTop (0 : ℝ), hμ_pos,
    hμ_tendsto.eventually (Iio_mem_nhds ht₀_pos),
    ((satisfiesDecayCondition_iff).mp hdecay).eventually (Iio_mem_nhds (mul_pos hα_pos hε))]
    with R hR_pos hμR_pos hμR_lt hdec_R
  have hμR_lt_one : μ R < 1 := lt_trans (lt_of_lt_of_le hμR_lt (min_le_left _ _)) (by norm_num)
  have hμ_δ_le : μ R ^ δ ≤ (C + 1)⁻¹ :=
    (Real.rpow_le_rpow hμR_pos.le
      (lt_of_lt_of_le hμR_lt ((min_le_right _ _).trans (min_le_left _ _))).le hδ₀.le).trans_eq <| by
      rw [← Real.rpow_mul hC1_pos.le, show -(1 / δ) * δ = -1 by field_simp [hδ₀.ne'],
        Real.rpow_neg_one]
  have hCμ_le : C * μ R ≤ μ R ^ (1 - δ) := by
    have hsplit : μ R = μ R ^ δ * μ R ^ (1 - δ) := by
      rw [← Real.rpow_add hμR_pos]; ring_nf; rw [Real.rpow_one]
    have hCmul_le : C * μ R ^ δ ≤ 1 :=
      (mul_le_mul (by linarith) hμ_δ_le (Real.rpow_nonneg hμR_pos.le _) hC1_pos.le).trans_eq
        (mul_inv_cancel₀ hC1_pos.ne')
    calc C * μ R = (C * μ R ^ δ) * μ R ^ (1 - δ) := by
          conv_lhs => rw [hsplit]
          ring
      _ ≤ 1 * μ R ^ (1 - δ) := mul_le_mul_of_nonneg_right hCmul_le (by positivity)
      _ = μ R ^ (1 - δ) := one_mul _
  have hμ_α_le : μ R ^ α ≤ 1 / 2 :=
    (Real.rpow_le_rpow hμR_pos.le (lt_of_lt_of_le hμR_lt
      ((min_le_right _ _).trans (min_le_right _ _))).le hα_pos.le).trans_eq <| by
      rw [← Real.rpow_mul (by norm_num), show (1 / α) * α = 1 by field_simp [hα_pos.ne'],
        Real.rpow_one]
  have hsum_pos : 0 < μ R ^ (1 - δ) + C * μ R :=
    add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hμR_pos _) (mul_nonneg hC hμR_pos.le)
  have hsum_le : μ R ^ (1 - δ) + C * μ R ≤ μ R ^ α := by
    have hsplit2 : μ R ^ (1 - δ) = μ R ^ α * μ R ^ α := by
      rw [← Real.rpow_add hμR_pos]; congr 1; dsimp only [α]; ring
    calc μ R ^ (1 - δ) + C * μ R ≤ (2 * μ R ^ α) * μ R ^ α := by linarith [hsplit2]
      _ ≤ 1 * μ R ^ α := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = μ R ^ α := one_mul _
  obtain ⟨hsum_lt_one, hrpow_le⟩ := abs_log_rpow_le_of_le_rpow hμR_pos hμR_lt_one hsum_pos
    hα_pos hα_lt_one.le (radialLogExp_pos s Ω W R) (radialLogExp_lt_one s Ω W R) hsum_le
  refine ⟨hR_pos, hμR_pos, hsum_lt_one, ?_⟩
  calc radialLogConst E s Ω W M R *
          |Real.log (μ R ^ (1 - δ) + C * μ R)| ^ (-radialLogExp E s Ω W R)
      ≤ α⁻¹ * (radialLogConst E s Ω W M R * |Real.log (μ R)| ^ (-radialLogExp E s Ω W R)) := by
        linarith [mul_le_mul_of_nonneg_left hrpow_le (radialLogConst_pos s Ω W M R).le]
    _ < α⁻¹ * (α * ε) := mul_lt_mul_of_pos_left hdec_R (inv_pos.mpr hα_pos)
    _ = ε := by field_simp [hα_pos.ne']

/-- Finite Bessel inequality for a pairwise orthogonal family whose elements have norm at most `1`
(specifically unit vectors and zeros). -/
private theorem sum_inner_sq_le_norm_sq_of_pairwise_orth {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {w : ι → H} (horth : Pairwise fun i j ↦ ⟪w i, w j⟫_ℝ = 0)
    (hnorm : ∀ i, ‖w i‖ = 1 ∨ w i = 0) (y : H) (F : Finset ι) :
    ∑ i ∈ F, ⟪y, w i⟫_ℝ ^ 2 ≤ ‖y‖ ^ 2 := by
  classical
  set z : H := ∑ i ∈ F, ⟪y, w i⟫_ℝ • w i
  have hyz : ⟪y, z⟫_ℝ = ∑ i ∈ F, ⟪y, w i⟫_ℝ ^ 2 := by
    simp only [z, inner_sum, real_inner_smul_right, sq]
  have hzz : ⟪z, z⟫_ℝ = ∑ i ∈ F, ⟪y, w i⟫_ℝ ^ 2 := by
    simp only [z, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [horth hji, mul_zero, mul_zero])
      (fun hni ↦ (hni hi).elim)]
    rcases hnorm i with h1 | h0
    · rw [real_inner_self_eq_norm_sq, h1, one_pow, mul_one, sq]
    · simp [h0]
  have hnn : 0 ≤ ‖y - z‖ ^ 2 := sq_nonneg _
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_self_eq_norm_sq, real_inner_comm y z, hyz, hzz] at hnn
  linarith

/-- **Quantitative Runge approximation at a fixed radius `R`**: given a smooth bounded open domain
`Ω`, unbounded open `W`, `L²`-quasilocal `Ψ` with `‖Ψ‖ ≤ M` and `ZeroNotDirichletEigenvalue`, and
a radius `R > 0` with `0 < μ R` satisfying the smallness and logarithmic bounds for `C_adj :=
‖homogSolOp ... (opAdjoint (l2OpToHsNegCLM E s Ψ)) ...‖`, every `v ∈ H̃^s(Ω)` admits an exterior
source `f ∈ H̃^s(exteriorShell Ω W R)` with `‖P_Ψ f - v‖_{L²(Ω)} ≤ ε * ‖v‖` and
`‖f‖ ≤ (μ R) ^ (δ - 1) * ‖v.toLp‖`. -/
theorem quantitative_runge_at_radius [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω W : Set E} (hΩ_smooth : IsSmoothOpenSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hW_open : IsOpen W) (hW_unbdd : ¬ Bornology.IsBounded W)
    {Ψ : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E)} {M : ℝ}
    (hΨ_le : ‖Ψ‖ ≤ M)
    (hΨ0 : ZeroNotDirichletEigenvalue Ω (l2OpToHsNegCLM E s Ψ))
    {μ : ℝ → ℝ} (hΨq : IsL2Quasilocal Ψ μ)
    {R : ℝ} (hR : 0 < R) (hμ_pos : 0 < μ R) {ε δ : ℝ}
    (hsmall : (μ R) ^ (1 - δ) +
      ‖homogSolOp hs₀ hs₁ hΩ_bdd
        (opAdjoint_mem_B0Submodule (l2OpToHsNegCLM_mem_B0Submodule Ψ))
        (hΨ0.opAdjoint hs₀ hs₁ hΩ_bdd (l2OpToHsNegCLM_mem_B0Submodule Ψ))‖ * μ R < 1)
    (hlog : radialLogConst E s Ω W M R *
      |Real.log ((μ R) ^ (1 - δ) +
        ‖homogSolOp hs₀ hs₁ hΩ_bdd
          (opAdjoint_mem_B0Submodule (l2OpToHsNegCLM_mem_B0Submodule Ψ))
          (hΨ0.opAdjoint hs₀ hs₁ hΩ_bdd (l2OpToHsNegCLM_mem_B0Submodule Ψ))‖ * μ R)| ^
        (-radialLogExp E s Ω W R) < ε)
    {v : RealFracSobolev E s} (hv : v ∈ tildeSubmodule E s Ω) :
    ∃ f ∈ tildeSubmodule E s (exteriorShell Ω W R),
      ‖restrictToDomainLp Ω
          (poissonOp hs₀ hs₁ hΩ_bdd (l2OpToHsNegCLM_mem_B0Submodule Ψ) hΨ0 f).toLp -
        restrictToDomainLp Ω v.toLp‖ ≤ ε * ‖v‖ ∧
      ‖f‖ ≤ (μ R) ^ (δ - 1) * ‖v.toLp‖ := by
  classical
  let hΨ_B0 := l2OpToHsNegCLM_mem_B0Submodule (E := E) (s := s) Ψ
  let hΨa_B0 := opAdjoint_mem_B0Submodule hΨ_B0
  let hΨa0 := hΨ0.opAdjoint hs₀ hs₁ hΩ_bdd hΨ_B0
  set C_adj : ℝ := ‖homogSolOp hs₀ hs₁ hΩ_bdd hΨa_B0 hΨa0‖
  have hM : 0 ≤ M := (norm_nonneg Ψ).trans hΨ_le
  have hNε_pos : 0 < (μ R) ^ (1 - δ) := Real.rpow_pos_of_pos hμ_pos (1 - δ)
  set Nε : ℝ := (μ R) ^ (1 - δ)
  have hsum_pos : 0 < Nε + C_adj * μ R :=
    add_pos_of_pos_of_nonneg hNε_pos (mul_nonneg (norm_nonneg _) hμ_pos.le)
  have hε_pos : 0 < ε := lt_trans (mul_pos (radialLogConst_pos s Ω W M R)
    (Real.rpow_pos_of_pos (abs_pos.mpr (Real.log_neg hsum_pos hsmall).ne) _)) hlog
  rcases Ω.eq_empty_or_nonempty with rfl | hΩ_ne
  · have hv0 : v = 0 := eq_zero_of_mem_tildeSubmodule_empty hv
    refine ⟨0, (tildeSubmodule E s _).zero_mem, ?_, ?_⟩
    · simp [hv0]
    · simp [hv0]
  set W' : Set E := exteriorShell Ω W R
  have hdisj : Disjoint Ω W' :=
    Set.disjoint_left.mpr fun _ hxΩ hxW' ↦
      exteriorShell_subset_compl_closure Ω W R hxW' (subset_closure hxΩ)
  let A : tildeSubmodule E s W' →L[ℝ] Lp ℝ 2 (volume.restrict Ω) :=
    (tildeToDomainLpCLM E s Ω).comp
      ((poissonOpSubSelfCLM hs₀ hs₁ hΩ_bdd hΨ_B0 hΨ0).comp (tildeSubmodule E s W').subtypeL)
  have hA_apply : ∀ g : tildeSubmodule E s W',
      A g = restrictToDomainLp Ω (poissonOp hs₀ hs₁ hΩ_bdd hΨ_B0 hΨ0 g.1).toLp := fun g ↦
    tildeToDomainLpCLM_poissonOp_sub_self_eq_of_disjoint hs₀ hs₁ hΩ_smooth.isOpen.measurableSet
      hΩ_bdd hdisj hΨ_B0 hΨ0 g.2
  have hA_comp : IsCompactOperator A :=
    (isCompactOperator_tildeToDomainLpCLM hs₀ hΩ_bdd).comp_clm
      ((poissonOpSubSelfCLM hs₀ hs₁ hΩ_bdd hΨ_B0 hΨ0).comp (tildeSubmodule E s W').subtypeL)
  obtain ⟨ιset, φ, -, hA_orth⟩ := hA_comp.exists_hilbertBasis_pairwise_inner_eq_zero
  have hS_fin : {i : ιset | Nε < ‖A (φ i)‖}.Finite :=
    (φ.orthonormal.finite_setOf_le_norm_apply hA_comp hNε_pos).subset fun i hi ↦
      Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hi))
  set Sfin : Finset ιset := hS_fin.toFinset
  let w : ιset → Lp ℝ 2 (volume.restrict Ω) := fun i ↦ ‖A (φ i)‖⁻¹ • A (φ i)
  have hw_mul : ∀ i : ιset, ‖A (φ i)‖ • w i = A (φ i) := fun i ↦ by
    by_cases h0 : ‖A (φ i)‖ = 0
    · rw [h0, zero_smul, (norm_eq_zero.mp h0).symm]
    · simp only [w, smul_smul, mul_inv_cancel₀ h0, one_smul]
  have hw_orth : Pairwise fun i j : ιset ↦ ⟪w i, w j⟫_ℝ = 0 := fun i j hij ↦ by
    simp only [w, real_inner_smul_left, real_inner_smul_right, hA_orth hij, mul_zero]
  have hw_norm_or : ∀ i : ιset, ‖w i‖ = 1 ∨ w i = 0 := fun i ↦ by
    by_cases h0 : ‖A (φ i)‖ = 0
    · exact Or.inr (by simp [w, norm_eq_zero.mp h0])
    · refine Or.inl ?_
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ h0]
  have hw_norm_of_mem : ∀ i ∈ Sfin, ‖w i‖ = 1 := fun i hi ↦ by
    have hpos : 0 < ‖A (φ i)‖ := hNε_pos.trans (hS_fin.mem_toFinset.mp hi)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  set vL2 : Lp ℝ 2 (volume.restrict Ω) := restrictToDomainLp Ω v.toLp
  set f₀ : tildeSubmodule E s W' := ∑ i ∈ Sfin, (⟪vL2, w i⟫_ℝ / ‖A (φ i)‖) • φ i
  set rε : Lp ℝ 2 (volume.restrict Ω) := vL2 - A f₀
  have hAf₀ : A f₀ = ∑ i ∈ Sfin, ⟪vL2, w i⟫_ℝ • w i := by
    simp only [f₀, map_sum, map_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [div_eq_mul_inv, mul_smul]
  have hrε_orth_w : ∀ i ∈ Sfin, ⟪rε, w i⟫_ℝ = 0 := fun i hi ↦ by
    simp only [rε, hAf₀, inner_sub_left, sum_inner, real_inner_smul_left]
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [hw_orth hji, mul_zero])
      (fun hni ↦ (hni hi).elim), real_inner_self_eq_norm_sq, hw_norm_of_mem i hi, one_pow,
      mul_one, sub_self]
  have hrε_orth_Af₀ : ⟪rε, A f₀⟫_ℝ = 0 := by
    rw [hAf₀, inner_sum]
    exact Finset.sum_eq_zero fun i hi ↦ by rw [real_inner_smul_right, hrε_orth_w i hi, mul_zero]
  -- Norm estimate for `f₀`: `‖f₀‖ ≤ (μ R) ^ (δ - 1) * ‖v.toLp‖`.
  have hf₀_bound : ‖f₀.1‖ ≤ (μ R) ^ (δ - 1) * ‖v.toLp‖ := by
    have hf₀_sq : ‖f₀‖ ^ 2 = ∑ i ∈ Sfin, (⟪vL2, w i⟫_ℝ / ‖A (φ i)‖) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [f₀, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.sum_eq_single i
        (fun j _ hji ↦ by rw [φ.orthonormal.inner_eq_zero hji, mul_zero, mul_zero])
        (fun hni ↦ (hni hi).elim), real_inner_self_eq_norm_sq, φ.orthonormal.1 i, one_pow,
        mul_one, sq]
    have hinv_eq : Nε⁻¹ = (μ R) ^ (δ - 1) := by
      rw [show Nε⁻¹ = (μ R) ^ (-(1 - δ)) from (Real.rpow_neg hμ_pos.le (1 - δ)).symm]
      congr 1; ring
    have hsq_le : ‖f₀‖ ^ 2 ≤ ((μ R) ^ (δ - 1) * ‖v.toLp‖) ^ 2 := by
      rw [hf₀_sq, ← hinv_eq, ← norm_restrictToDomainLp_eq_norm_toLp hv, mul_pow]
      calc ∑ i ∈ Sfin, (⟪vL2, w i⟫_ℝ / ‖A (φ i)‖) ^ 2
          ≤ ∑ i ∈ Sfin, Nε⁻¹ ^ 2 * ⟪vL2, w i⟫_ℝ ^ 2 := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hlt : Nε < ‖A (φ i)‖ := hS_fin.mem_toFinset.mp hi
            have hinv_le : ‖A (φ i)‖⁻¹ ≤ Nε⁻¹ := inv_anti₀ hNε_pos hlt.le
            rw [div_eq_mul_inv, mul_pow, mul_comm (Nε⁻¹ ^ 2)]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) hinv_le 2) (sq_nonneg _)
        _ = Nε⁻¹ ^ 2 * ∑ i ∈ Sfin, ⟪vL2, w i⟫_ℝ ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ Nε⁻¹ ^ 2 * ‖vL2‖ ^ 2 :=
            mul_le_mul_of_nonneg_left
              (sum_inner_sq_le_norm_sq_of_pairwise_orth hw_orth hw_norm_or vL2 Sfin) (sq_nonneg _)
    exact le_of_sq_le_sq hsq_le (mul_nonneg (Real.rpow_nonneg hμ_pos.le _) (norm_nonneg _))
  refine ⟨f₀.1, f₀.2, ?_, hf₀_bound⟩
  rw [← hA_apply f₀, show A f₀ - vL2 = -rε by simp [rε], norm_neg]
  by_cases hr0 : rε = 0
  · rw [hr0, norm_zero]; exact mul_nonneg hε_pos.le (norm_nonneg v)
  have hr_pos : 0 < ‖rε‖ := norm_pos_iff.mpr hr0
  -- Dual bound `‖rε‖ ^ 2 ≤ ‖domainLpToNegCLM E s Ω rε‖ * ‖v‖`.
  have hr_sq_le : ‖rε‖ ^ 2 ≤ ‖domainLpToNegCLM E s Ω rε‖ * ‖v‖ := by
    have hinner : ‖rε‖ ^ 2 = domainLpToNegCLM E s Ω rε ⟨v, hv⟩ := by
      rw [← real_inner_self_eq_norm_sq, show ⟪rε, rε⟫_ℝ = ⟪rε, vL2 - A f₀⟫_ℝ from rfl,
        inner_sub_right, hrε_orth_Af₀, sub_zero, domainLpToNegCLM_apply_apply]
    rw [hinner]
    have hbd := (domainLpToNegCLM E s Ω rε).le_opNorm ⟨v, hv⟩
    rw [Real.norm_eq_abs, show ‖(⟨v, hv⟩ : tildeSubmodule E s Ω)‖ = ‖v‖ from rfl] at hbd
    exact (le_abs_self _).trans hbd
  -- Adjoint bound `‖A.adjoint rε‖ ≤ Nε * ‖rε‖`.
  have hadj_le : ‖A.adjoint rε‖ ≤ Nε * ‖rε‖ := by
    have hsum_w : Summable fun i : ιset ↦ ⟪rε, w i⟫_ℝ ^ 2 :=
      summable_of_sum_le (fun _ ↦ sq_nonneg _) fun F ↦
        sum_inner_sq_le_norm_sq_of_pairwise_orth hw_orth hw_norm_or rε F
    have htsum_w : ∑' i : ιset, ⟪rε, w i⟫_ℝ ^ 2 ≤ ‖rε‖ ^ 2 :=
      hsum_w.tsum_le_of_sum_le fun F ↦
        sum_inner_sq_le_norm_sq_of_pairwise_orth hw_orth hw_norm_or rε F
    have hparseval := φ.hasSum_norm_sq_inner (A.adjoint rε)
    have hterm_le : ∀ i : ιset,
        ‖⟪φ i, A.adjoint rε⟫_ℝ‖ ^ 2 ≤ Nε ^ 2 * ⟪rε, w i⟫_ℝ ^ 2 := fun i ↦ by
      rw [Real.norm_eq_abs, sq_abs, ContinuousLinearMap.adjoint_inner_right, ← hw_mul i,
        real_inner_smul_left, real_inner_comm rε (w i), mul_pow]
      by_cases hi : i ∈ Sfin
      · rw [hrε_orth_w i hi, zero_pow two_ne_zero, mul_zero, mul_zero]
      · have hle : ‖A (φ i)‖ ≤ Nε := not_lt.mp (fun hlt ↦ hi (hS_fin.mem_toFinset.mpr hlt))
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) hle 2) (sq_nonneg _)
    have hsq_le : ‖A.adjoint rε‖ ^ 2 ≤ (Nε * ‖rε‖) ^ 2 := by
      rw [mul_pow]
      calc ‖A.adjoint rε‖ ^ 2
          = ∑' i : ιset, ‖⟪φ i, A.adjoint rε⟫_ℝ‖ ^ 2 := hparseval.tsum_eq.symm
        _ ≤ ∑' i : ιset, Nε ^ 2 * ⟪rε, w i⟫_ℝ ^ 2 :=
            hparseval.summable.tsum_le_tsum hterm_le (hsum_w.mul_left _)
        _ = Nε ^ 2 * ∑' i : ιset, ⟪rε, w i⟫_ℝ ^ 2 := tsum_mul_left
        _ ≤ Nε ^ 2 * ‖rε‖ ^ 2 := mul_le_mul_of_nonneg_left htsum_w (sq_nonneg _)
    exact le_of_sq_le_sq hsq_le (mul_nonneg hNε_pos.le (norm_nonneg _))
  -- Normalize `rε` and solve the adjoint problem `((-Δ)^s + Ψ*) uε = r̂` in `Ω`.
  set rHat : Lp ℝ 2 (volume.restrict Ω) := ‖rε‖⁻¹ • rε
  have hrHat_norm : ‖rHat‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_cancel₀ hr_pos.ne']
  set uε : tildeSubmodule E s Ω :=
    homogSolOp hs₀ hs₁ hΩ_bdd hΨa_B0 hΨa0 (domainLpToNegCLM E s Ω rHat)
  have huε_norm : ‖uε.1‖ ≤ C_adj := by
    have h1 : ‖uε‖ ≤ C_adj * ‖domainLpToNegCLM E s Ω rHat‖ :=
      (homogSolOp hs₀ hs₁ hΩ_bdd hΨa_B0 hΨa0).le_opNorm _
    have h2 : ‖domainLpToNegCLM E s Ω rHat‖ ≤ 1 := by
      simpa only [hrHat_norm] using norm_domainLpToNegCLM_apply_le (E := E) (s := s) (Ω := Ω) rHat
    exact h1.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
  -- Step 4 exterior norm bound on `B_{Ψ*}(uε, ·)` over `W'`.
  have hpert_W' :
      ‖restrictNegCLM E s W' (perturbationFormCLM (opAdjoint (l2OpToHsNegCLM E s Ψ)) uε.1)‖ ≤
        Nε := by
    refine ContinuousLinearMap.opNorm_le_bound _ hNε_pos.le fun g ↦ ?_
    have hstep4 : ⟪A.adjoint rε, g⟫_ℝ =
        -‖rε‖ * perturbationFormCLM (opAdjoint (l2OpToHsNegCLM E s Ψ)) uε.1 g.1 := by
      have hscaled : rε = ‖rε‖ • rHat := by
        simp only [rHat, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
      calc ⟪A.adjoint rε, g⟫_ℝ = ⟪rε, A g⟫_ℝ := ContinuousLinearMap.adjoint_inner_left A g rε
        _ = ‖rε‖ * ⟪rHat, A g⟫_ℝ := by
            conv_lhs => rw [hscaled]
            rw [real_inner_smul_left]
        _ = ‖rε‖ * domainLpToNegCLM E s Ω rHat
              (poissonOpSubSelfCLM hs₀ hs₁ hΩ_bdd hΨ_B0 hΨ0 g.1) := by
            rw [domainLpToNegCLM_apply_apply]
            simp only [A, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
              Submodule.coe_subtype, tildeToDomainLpCLM_apply]
        _ = ‖rε‖ * (-perturbationFormCLM (opAdjoint (l2OpToHsNegCLM E s Ψ)) uε.1 g.1) := by
            rw [homogSolOp_opAdjoint_poissonOp_sub_self hs₀ hs₁ hΩ_bdd hΨ_B0 hΨ0]
        _ = -‖rε‖ * perturbationFormCLM (opAdjoint (l2OpToHsNegCLM E s Ψ)) uε.1 g.1 := by ring
    rw [restrictNegCLM_apply_coe, Real.norm_eq_abs]
    have habs : ‖rε‖ * |perturbationFormCLM (opAdjoint (l2OpToHsNegCLM E s Ψ)) uε.1 g.1| ≤
        (Nε * ‖rε‖) * ‖g‖ := by
      have heq : ‖rε‖ * |perturbationFormCLM (opAdjoint (l2OpToHsNegCLM E s Ψ)) uε.1 g.1| =
          |⟪A.adjoint rε, g⟫_ℝ| := by
        rw [hstep4, abs_mul, abs_neg, abs_of_pos hr_pos]
      rw [heq]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hadj_le (norm_nonneg g))
    exact le_of_mul_le_mul_left (habs.trans_eq (by ring)) hr_pos
  -- Quasilocal exterior bound on `Ψ* uε` over `W'`.
  have hΨa_W' :
      ‖restrictNegCLM E s W' (opAdjoint (l2OpToHsNegCLM E s Ψ) uε.1)‖ ≤ C_adj * μ R := by
    have hq_adj := (isQuasilocal_iff hs₀.le _ μ).mp
      (isQuasilocal_opAdjoint hs₀.le (isQuasilocal_l2OpToHsNegCLM hs₀.le hΨq))
    calc ‖restrictNegCLM E s W' (opAdjoint (l2OpToHsNegCLM E s Ψ) uε.1)‖
        ≤ ‖restrictNegCLM E s (exterior (closedNeighborhood (hsSupport hs₀.le uε.1) R))
            (opAdjoint (l2OpToHsNegCLM E s Ψ) uε.1)‖ :=
          norm_restrictNegCLM_mono
            (exteriorShell_subset_exterior_closedNeighborhood_hsSupport hs₀.le uε.2 R) _
      _ ≤ μ R * ‖uε.1‖ := hq_adj.2.2 uε.1 R hR
      _ ≤ μ R * C_adj := mul_le_mul_of_nonneg_left huε_norm hμ_pos.le
      _ = C_adj * μ R := mul_comm _ _
  -- Triangle inequality for `η := ‖(-Δ)^s uε‖_{H^{-s}(W')}`.
  set η : ℝ := ‖restrictNegCLM E s W' (fracDirichletFormCLM E s uε.1)‖
  have hη_le : η ≤ Nε + C_adj * μ R := by
    have hsplit : restrictNegCLM E s W' (fracDirichletFormCLM E s uε.1) =
        restrictNegCLM E s W' (perturbationFormCLM (opAdjoint (l2OpToHsNegCLM E s Ψ)) uε.1) -
          restrictNegCLM E s W' (opAdjoint (l2OpToHsNegCLM E s Ψ) uε.1) := by
      rw [perturbationFormCLM_def, add_apply, map_add, add_sub_cancel_right]
    dsimp only [η]
    rw [hsplit]
    exact (norm_sub_le _ _).trans (add_le_add hpert_W' hΨa_W')
  have hη_lt : η < 1 := lt_of_le_of_lt hη_le hsmall
  -- Compression of `Ψ.adjoint` to `L²(Ω)` with norm at most `M`.
  let Ψ_Ω : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume.restrict Ω) :=
    (restrictToDomainLp Ω).comp (Ψ.adjoint.comp (restrictToDomainLp Ω).adjoint)
  have hΨ_Ω_le : ‖Ψ_Ω‖ ≤ M := by
    have h1 : ‖restrictToDomainLp Ω‖ ≤ 1 := norm_restrictToDomainLp_le_one Ω
    have h2 : ‖(restrictToDomainLp Ω).adjoint‖ ≤ 1 := by
      rwa [ContinuousLinearMap.adjoint.norm_map]
    have h3 : ‖Ψ.adjoint‖ ≤ M := by rwa [ContinuousLinearMap.adjoint.norm_map]
    calc ‖Ψ_Ω‖ ≤ ‖restrictToDomainLp Ω‖ * ‖Ψ.adjoint.comp (restrictToDomainLp Ω).adjoint‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (‖Ψ.adjoint‖ * ‖(restrictToDomainLp Ω).adjoint‖) :=
          mul_le_mul h1 (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
      _ ≤ 1 * (M * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h3 h2 (norm_nonneg _) hM) zero_le_one
      _ = M := by ring
  have huε_weak : ∀ ψ ∈ tildeSubmodule E s Ω,
      uε.1.fracDirichletForm ψ +
        ∫ x in Ω, (Ψ_Ω (restrictToDomainLp Ω uε.1.toLp)) x * ψ.toLp x ∂volume =
          ∫ x in Ω, rHat x * ψ.toLp x ∂volume := fun ψ hψ ↦ by
    have hform := homogSolOp_apply_form hs₀ hs₁ hΩ_bdd hΨa_B0 hΨa0
      (domainLpToNegCLM E s Ω rHat) hψ
    rw [perturbationFormCLM_apply, inner_l2Op_adjoint_eq_integral Ψ uε.1 hψ,
      domainLpToNegCLM_apply_apply, inner_restrictToDomainLp_eq_integral] at hform
    have hcomp : Ψ_Ω (restrictToDomainLp Ω uε.1.toLp) =
        restrictToDomainLp Ω (Ψ.adjoint uε.1.toLp) := by
      change restrictToDomainLp Ω
        (Ψ.adjoint ((restrictToDomainLp Ω).adjoint (restrictToDomainLp Ω uε.1.toLp))) = _
      rw [adjoint_restrictToDomainLp_apply_of_mem_tildeSubmodule uε.2]
    rwa [hcomp]
  have huε_ne : uε.1 ≠ 0 := by
    intro huε0
    have hrHatDual0 : domainLpToNegCLM E s Ω rHat = 0 := by
      ext ψ
      rw [zero_apply, ← perturbationFormCLM_homogSolOp hs₀ hs₁ hΩ_bdd hΨa_B0 hΨa0 _ ψ, huε0,
        map_zero, zero_apply]
    have hrHat0 := domainLpToNegCLM_injective hΩ_smooth.isOpen
      (hrHatDual0.trans (map_zero _).symm)
    rw [hrHat0, norm_zero] at hrHat_norm
    norm_num at hrHat_norm
  have hη_pos : 0 < η := by
    dsimp only [η]; rw [restrictNegCLM_apply]
    exact fracDirichletForm_tilde_norm_pos_of_ne_zero hs₀ hs₁ (isOpen_exteriorShell hW_open R)
      (exteriorShell_nonempty_of_isBounded_not_isBounded hΩ_bdd hW_unbdd R)
      (exteriorShell_subset_compl_closure Ω W R) uε.2 huε_ne
  -- Apply radial logarithmic stability to `(Ψ_Ω, rHat, uε)`.
  have hstab := logStability_perturbed_radial hs₀ hs₁ hΩ_smooth hΩ_bdd hΩ_ne hW_open hW_unbdd
    hM hΨ_Ω_le hrHat_norm uε.2 huε_weak hη_lt
  have hrHat_dual_lt : ‖domainLpToNegCLM E s Ω rHat‖ < ε :=
    lt_of_le_of_lt (hstab.trans (mul_le_mul_of_nonneg_left
      (abs_log_rpow_le_of_le_of_lt_one hη_pos hη_le hsmall (radialLogExp_pos s Ω W R).le)
      (radialLogConst_pos s Ω W M R).le)) hlog
  have hrε_dual_le : ‖domainLpToNegCLM E s Ω rε‖ ≤ ε * ‖rε‖ := by
    have hscaled : rε = ‖rε‖ • rHat := by
      simp only [rHat, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
    conv_lhs => rw [hscaled]
    rw [map_smul, norm_smul, Real.norm_of_nonneg hr_pos.le, mul_comm ε]
    exact mul_le_mul_of_nonneg_left hrHat_dual_lt.le hr_pos.le
  -- Step 5: combine `‖rε‖ ^ 2 ≤ ‖rε‖_{H^{-s}(Ω)} * ‖v‖` with `‖rε‖_{H^{-s}(Ω)} ≤ ε * ‖rε‖`.
  have hfinal : ‖rε‖ * ‖rε‖ ≤ (ε * ‖v‖) * ‖rε‖ := by
    calc ‖rε‖ * ‖rε‖ = ‖rε‖ ^ 2 := (sq ‖rε‖).symm
      _ ≤ ‖domainLpToNegCLM E s Ω rε‖ * ‖v‖ := hr_sq_le
      _ ≤ (ε * ‖rε‖) * ‖v‖ := mul_le_mul_of_nonneg_right hrε_dual_le (norm_nonneg v)
      _ = (ε * ‖v‖) * ‖rε‖ := by ring
  exact le_of_mul_le_mul_right hfinal hr_pos

/-- **Smooth compactly supported quantitative Runge approximation at a fixed radius `R`**:
approximating the `H̃^s(exteriorShell Ω W R)` source from `quantitative_runge_at_radius` by a smooth
compactly supported function `f ∈ C_c^∞(exteriorShell Ω W R)` yields `‖P_Ψ f - v‖_{L²(Ω)} ≤
2 * ε * ‖v‖` and `‖f‖ ≤ 2 * (μ R) ^ (δ - 1) * ‖v.toLp‖`. -/
theorem quantitative_runge_smooth_at_radius [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω W : Set E} (hΩ_smooth : IsSmoothOpenSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hW_open : IsOpen W) (hW_unbdd : ¬ Bornology.IsBounded W)
    {Ψ : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E)} {M : ℝ}
    (hΨ_le : ‖Ψ‖ ≤ M)
    (hΨ0 : ZeroNotDirichletEigenvalue Ω (l2OpToHsNegCLM E s Ψ))
    {μ : ℝ → ℝ} (hΨq : IsL2Quasilocal Ψ μ)
    {R : ℝ} (hR : 0 < R) (hμ_pos : 0 < μ R) {ε δ : ℝ}
    (hsmall : (μ R) ^ (1 - δ) +
      ‖homogSolOp hs₀ hs₁ hΩ_bdd
        (opAdjoint_mem_B0Submodule (l2OpToHsNegCLM_mem_B0Submodule Ψ))
        (hΨ0.opAdjoint hs₀ hs₁ hΩ_bdd (l2OpToHsNegCLM_mem_B0Submodule Ψ))‖ * μ R < 1)
    (hlog : radialLogConst E s Ω W M R *
      |Real.log ((μ R) ^ (1 - δ) +
        ‖homogSolOp hs₀ hs₁ hΩ_bdd
          (opAdjoint_mem_B0Submodule (l2OpToHsNegCLM_mem_B0Submodule Ψ))
          (hΨ0.opAdjoint hs₀ hs₁ hΩ_bdd (l2OpToHsNegCLM_mem_B0Submodule Ψ))‖ * μ R)| ^
        (-radialLogExp E s Ω W R) < ε)
    {v : RealFracSobolev E s} (hv : v ∈ tildeSubmodule E s Ω) :
    ∃ (f : E → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f),
      tsupport f ⊆ exteriorShell Ω W R ∧
      ‖restrictToDomainLp Ω
          (poissonOp hs₀ hs₁ hΩ_bdd (l2OpToHsNegCLM_mem_B0Submodule Ψ) hΨ0
            (ofCompactSupport hf hc)).toLp -
        restrictToDomainLp Ω v.toLp‖ ≤ 2 * ε * ‖v‖ ∧
      ‖ofCompactSupport (s := s) hf hc‖ ≤ 2 * (μ R) ^ (δ - 1) * ‖v.toLp‖ := by
  let hΨ_B0 := l2OpToHsNegCLM_mem_B0Submodule (E := E) (s := s) Ψ
  by_cases hv0 : v = 0
  · have hz : ofCompactSupport (E := E) (s := s) (f := 0) contDiff_const
        HasCompactSupport.zero = 0 := by
      refine RealFracSobolev.ext (Lp.ext ?_)
      filter_upwards [ofCompactSupport_toLp_ae (s := s) (f := (0 : E → ℝ)) contDiff_const
        HasCompactSupport.zero, Lp.coeFn_zero ℝ 2 (volume : Measure E)] with x h1 h2
      rw [toLp_zero, h1, h2]
    exact ⟨0, contDiff_const, HasCompactSupport.zero, by simp, by simp [hv0, hz], by simp [hv0, hz]⟩
  obtain ⟨f₀, hf₀_mem, hf₀_err, hf₀_norm⟩ := quantitative_runge_at_radius hs₀ hs₁ hΩ_smooth hΩ_bdd
    hW_open hW_unbdd hΨ_le hΨ0 hΨq hR hμ_pos hsmall hlog hv
  have hsum_pos : 0 < (μ R) ^ (1 - δ) +
      ‖homogSolOp hs₀ hs₁ hΩ_bdd (opAdjoint_mem_B0Submodule hΨ_B0)
        (hΨ0.opAdjoint hs₀ hs₁ hΩ_bdd hΨ_B0)‖ * μ R :=
    add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hμ_pos _) (mul_nonneg (norm_nonneg _) hμ_pos.le)
  have hε_pos : 0 < ε := lt_trans (mul_pos (radialLogConst_pos s Ω W M R)
    (Real.rpow_pos_of_pos (abs_pos.mpr (Real.log_neg hsum_pos hsmall).ne) _)) hlog
  have hv_lp_pos : 0 < ‖v.toLp‖ := norm_pos_iff.mpr fun h0 ↦
    hv0 (toLp_injective (h0.trans toLp_zero.symm))
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let P := poissonOp hs₀ hs₁ hΩ_bdd hΨ_B0 hΨ0
  set η₀ : ℝ := min (ε * ‖v‖ / (‖P‖ + 1)) ((μ R) ^ (δ - 1) * ‖v.toLp‖)
  have hη₀_pos : 0 < η₀ := lt_min (div_pos (mul_pos hε_pos hv_pos) (by positivity))
    (mul_pos (Real.rpow_pos_of_pos hμ_pos _) hv_lp_pos)
  have hf₀_cl : f₀ ∈ closure (smoothCompactSubmodule E s (exteriorShell Ω W R) :
      Set (RealFracSobolev E s)) := by rwa [tildeSubmodule_def] at hf₀_mem
  obtain ⟨w, hw_mem, hdist⟩ := Metric.mem_closure_iff.mp hf₀_cl η₀ hη₀_pos
  obtain ⟨f, hf, hc, hsupp, rfl⟩ := mem_smoothCompactSubmodule_iff.mp hw_mem
  rw [dist_comm, dist_eq_norm] at hdist
  refine ⟨f, hf, hc, hsupp, ?_, ?_⟩
  · have hdiff :
        ‖restrictToDomainLp Ω (P (ofCompactSupport hf hc)).toLp -
          restrictToDomainLp Ω (P f₀).toLp‖ ≤ ε * ‖v‖ := by
      rw [← map_sub, ← toLp_sub, ← map_sub]
      calc ‖restrictToDomainLp Ω (P (ofCompactSupport hf hc - f₀)).toLp‖
          ≤ ‖(P (ofCompactSupport hf hc - f₀)).toLp‖ := norm_restrictToDomainLp_le Ω _
        _ ≤ ‖P (ofCompactSupport hf hc - f₀)‖ := norm_toLp_le _
        _ ≤ ‖P‖ * ‖ofCompactSupport hf hc - f₀‖ := P.le_opNorm _
        _ ≤ (‖P‖ + 1) * (ε * ‖v‖ / (‖P‖ + 1)) :=
            mul_le_mul (by linarith) (hdist.le.trans (min_le_left _ _)) (norm_nonneg _)
              (by positivity)
        _ = ε * ‖v‖ := mul_div_cancel₀ _ (by positivity)
    calc ‖restrictToDomainLp Ω (P (ofCompactSupport hf hc)).toLp -
            restrictToDomainLp Ω v.toLp‖
        = ‖(restrictToDomainLp Ω (P (ofCompactSupport hf hc)).toLp -
              restrictToDomainLp Ω (P f₀).toLp) +
            (restrictToDomainLp Ω (P f₀).toLp - restrictToDomainLp Ω v.toLp)‖ := by
          congr 1; abel
      _ ≤ ‖restrictToDomainLp Ω (P (ofCompactSupport hf hc)).toLp -
              restrictToDomainLp Ω (P f₀).toLp‖ +
            ‖restrictToDomainLp Ω (P f₀).toLp - restrictToDomainLp Ω v.toLp‖ :=
          norm_add_le _ _
      _ ≤ ε * ‖v‖ + ε * ‖v‖ := add_le_add hdiff hf₀_err
      _ = 2 * ε * ‖v‖ := by ring
  · calc ‖ofCompactSupport (s := s) hf hc‖
        = ‖(ofCompactSupport (s := s) hf hc - f₀) + f₀‖ := by congr 1; abel
      _ ≤ ‖ofCompactSupport (s := s) hf hc - f₀‖ + ‖f₀‖ := norm_add_le _ _
      _ ≤ (μ R) ^ (δ - 1) * ‖v.toLp‖ + (μ R) ^ (δ - 1) * ‖v.toLp‖ :=
          add_le_add (hdist.le.trans (min_le_right _ _)) hf₀_norm
      _ = 2 * (μ R) ^ (δ - 1) * ‖v.toLp‖ := by ring

/-- **Quantitative Runge approximation property (real-valued bound under eventual positivity)**:
for `[Nontrivial E]`, `0 < s < 1`, smooth bounded open `Ω`, unbounded open `W`, `L²`-quasilocal
`Ψ` with `‖Ψ‖ ≤ M`, `ZeroNotDirichletEigenvalue`, decay function `μ` satisfying
`SatisfiesDecayCondition` and eventual positivity `∀ᶠ r in atTop, 0 < μ r`, and any `ε > 0`,
`0 < δ < 1`, there exists `R > 0` with `0 < μ R` such that every `v ∈ H̃^s(Ω)` admits
`f ∈ H̃^s(exteriorShell Ω W R)` satisfying `‖P_Ψ f - v‖_{L²(Ω)} ≤ ε * ‖v‖` and
`‖f‖ ≤ (μ R) ^ (δ - 1) * ‖v.toLp‖`. -/
theorem quantitative_runge_of_eventually_pos [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω W : Set E} (hΩ_smooth : IsSmoothOpenSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hW_open : IsOpen W) (hW_unbdd : ¬ Bornology.IsBounded W)
    {Ψ : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E)} {M : ℝ}
    (hΨ_le : ‖Ψ‖ ≤ M)
    (hΨ0 : ZeroNotDirichletEigenvalue Ω (l2OpToHsNegCLM E s Ψ))
    {μ : ℝ → ℝ} (hΨq : IsL2Quasilocal Ψ μ) (hμ_pos : ∀ᶠ r in atTop, 0 < μ r)
    (hdec : SatisfiesDecayCondition E s Ω W M μ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    ∃ R > 0, 0 < μ R ∧ ∀ v ∈ tildeSubmodule E s Ω,
      ∃ f ∈ tildeSubmodule E s (exteriorShell Ω W R),
        ‖restrictToDomainLp Ω
            (poissonOp hs₀ hs₁ hΩ_bdd (l2OpToHsNegCLM_mem_B0Submodule Ψ) hΨ0 f).toLp -
          restrictToDomainLp Ω v.toLp‖ ≤ ε * ‖v‖ ∧
        ‖f‖ ≤ (μ R) ^ (δ - 1) * ‖v.toLp‖ := by
  obtain ⟨_, hμ_tendsto, _⟩ := (isL2Quasilocal_iff Ψ μ).mp hΨq
  let hΨ_B0 := l2OpToHsNegCLM_mem_B0Submodule (E := E) (s := s) Ψ
  obtain ⟨R, hR_pos, hμR_pos, hsmall, hlog⟩ :=
    (eventually_Qrunge_radius hdec hμ_tendsto hμ_pos hε hδ₀ hδ₁
      (norm_nonneg (homogSolOp hs₀ hs₁ hΩ_bdd (opAdjoint_mem_B0Submodule hΨ_B0)
        (hΨ0.opAdjoint hs₀ hs₁ hΩ_bdd hΨ_B0)))).exists
  exact ⟨R, hR_pos, hμR_pos, fun v hv ↦ quantitative_runge_at_radius hs₀ hs₁ hΩ_smooth hΩ_bdd
    hW_open hW_unbdd hΨ_le hΨ0 hΨq hR_pos hμR_pos hsmall hlog hv⟩

/-- **Quantitative Runge approximation property (Theorem 5.1, unconditional in `μ ≥ 0`)**:
for `[Nontrivial E]`, `0 < s < 1`, smooth bounded open `Ω`, unbounded open `W`, `L²`-quasilocal
`Ψ` with `‖Ψ‖ ≤ M`, `ZeroNotDirichletEigenvalue`, decay function `μ` satisfying
`SatisfiesDecayCondition`, and any `ε > 0`, `0 < δ < 1`, there exists `R > 0` such that every
`v ∈ H̃^s(Ω)` admits `f ∈ H̃^s(exteriorShell Ω W R)` satisfying
`‖P_Ψ f - v‖_{L²(Ω)} ≤ ε * ‖v‖` and the extended-real control bound
`ENNReal.ofReal ‖f‖ ≤ (ENNReal.ofReal (μ R)) ^ (δ - 1) * ENNReal.ofReal ‖v.toLp‖`
(which agrees verbatim with `‖f‖ ≤ (μ R) ^ (δ - 1) * ‖v.toLp‖` whenever `0 < μ R` and cleanly
encodes `(0 : ℝ≥0∞) ^ (δ - 1) = ⊤` when `μ R = 0`, where `Ψ` has finite propagation `≤ R`). -/
theorem quantitative_runge [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω W : Set E} (hΩ_smooth : IsSmoothOpenSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hW_open : IsOpen W) (hW_unbdd : ¬ Bornology.IsBounded W)
    {Ψ : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E)} {M : ℝ}
    (hΨ_le : ‖Ψ‖ ≤ M)
    (hΨ0 : ZeroNotDirichletEigenvalue Ω (l2OpToHsNegCLM E s Ψ))
    {μ : ℝ → ℝ} (hΨq : IsL2Quasilocal Ψ μ)
    (hdec : SatisfiesDecayCondition E s Ω W M μ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    ∃ R > 0, ∀ v ∈ tildeSubmodule E s Ω,
      ∃ f ∈ tildeSubmodule E s (exteriorShell Ω W R),
        ‖restrictToDomainLp Ω
            (poissonOp hs₀ hs₁ hΩ_bdd (l2OpToHsNegCLM_mem_B0Submodule Ψ) hΨ0 f).toLp -
          restrictToDomainLp Ω v.toLp‖ ≤ ε * ‖v‖ ∧
        ENNReal.ofReal ‖f‖ ≤ (ENNReal.ofReal (μ R)) ^ (δ - 1) * ENNReal.ofReal ‖v.toLp‖ := by
  by_cases hμ_pos : ∀ᶠ r in atTop, 0 < μ r
  · obtain ⟨R, hR_pos, hμR_pos, hrunge⟩ :=
      quantitative_runge_of_eventually_pos hs₀ hs₁ hΩ_smooth hΩ_bdd hW_open hW_unbdd
        hΨ_le hΨ0 hΨq hμ_pos hdec hε hδ₀ hδ₁
    refine ⟨R, hR_pos, fun v hv ↦ ?_⟩
    obtain ⟨f, hf_mem, hf_err, hf_norm⟩ := hrunge v hv
    refine ⟨f, hf_mem, hf_err, ?_⟩
    rw [ENNReal.ofReal_rpow_of_pos hμR_pos,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hμR_pos.le _)]
    exact ENNReal.ofReal_le_ofReal hf_norm
  · obtain ⟨hμ_nn, _, _⟩ := (isL2Quasilocal_iff Ψ μ).mp hΨq
    have hfreq : ∃ᶠ r in atTop, ¬ 0 < μ r := Filter.not_eventually.mp hμ_pos
    obtain ⟨R, hR_pos, hμR_le⟩ := ((eventually_gt_atTop (0 : ℝ)).and_frequently hfreq).exists
    have hμR_zero : μ R = 0 := le_antisymm (not_lt.mp hμR_le) (hμ_nn R hR_pos)
    have hq_hs := isQuasilocal_l2OpToHsNegCLM hs₀.le hΨq
    have hbound_R : HasPropagationBound hs₀.le (l2OpToHsNegCLM E s Ψ) R := by
      rw [hasPropagationBound_iff]
      refine ⟨hR_pos.le, fun u ↦ ?_⟩
      rw [negSupport_subset_iff_restrictNegCLM_compl_eq_zero hs₀.le isClosed_closedNeighborhood,
        ← exterior_closedNeighborhood_eq_compl]
      have hle := ((isQuasilocal_iff hs₀.le _ μ).mp hq_hs).2.2 u R hR_pos
      rw [hμR_zero, zero_mul] at hle
      exact norm_le_zero_iff.mp hle
    have hfin : HasFinitePropagation hs₀.le (l2OpToHsNegCLM E s Ψ) :=
      (hasFinitePropagation_iff hs₀.le _).mpr ⟨R, hbound_R⟩
    have hprop_le : propagation hs₀.le (l2OpToHsNegCLM E s Ψ) ≤ R :=
      propagation_le_of_hasPropagationBound hbound_R
    have hW'_open : IsOpen (exteriorShell Ω W R) := isOpen_exteriorShell hW_open R
    have hW'_ne : (exteriorShell Ω W R).Nonempty :=
      exteriorShell_nonempty_of_isBounded_not_isBounded hΩ_bdd hW_unbdd R
    have hW'_sub : exteriorShell Ω W R ⊆
        exterior (closedNeighborhood Ω (propagation hs₀.le (l2OpToHsNegCLM E s Ψ))) := by
      intro x hx
      rw [exteriorShell_eq_inter_exterior_closedNeighborhood] at hx
      exact exterior_anti (closedNeighborhood_mono_radius Ω hprop_le) hx.2
    have hgeom : (exteriorShell Ω W R ∩
        exterior (closedNeighborhood Ω (propagation hs₀.le (l2OpToHsNegCLM E s Ψ)))).Nonempty :=
      by rwa [inter_eq_left.mpr hW'_sub]
    have hdisj : Disjoint Ω (exteriorShell Ω W R) :=
      Set.disjoint_left.mpr fun x hxΩ hxW' ↦
        exteriorShell_subset_compl_closure Ω W R hxW' (subset_closure hxΩ)
    refine ⟨R, hR_pos, fun v hv ↦ ?_⟩
    by_cases hv0 : v = 0
    · refine ⟨0, (tildeSubmodule E s (exteriorShell Ω W R)).zero_mem, ?_, ?_⟩
      · simp [hv0]
      · simp
    · have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      obtain ⟨g, hg_cd, hg_cs, hg_supp, happrox⟩ := exists_runge_approx_finite_propagation hs₀ hs₁
        hΩ_bdd hW'_open (l2OpToHsNegCLM_mem_B0Submodule Ψ) hΨ0 hfin hgeom hv
        (mul_pos hε hv_norm_pos)
      let f : RealFracSobolev E s := ofCompactSupport hg_cd hg_cs
      have hf_mem : f ∈ tildeSubmodule E s (exteriorShell Ω W R) :=
        ofCompactSupport_mem_tildeSubmodule hg_cd hg_cs hg_supp
      refine ⟨f, hf_mem, ?_, ?_⟩
      · have hres_f : restrictToDomainLp Ω f.toLp = 0 :=
          restrictToDomainLp_eq_zero_of_disjoint hΩ_smooth.isOpen.measurableSet hdisj hf_mem
        have hdiff : restrictToDomainLp Ω
            (poissonOp hs₀ hs₁ hΩ_bdd (l2OpToHsNegCLM_mem_B0Submodule Ψ) hΨ0 f).toLp -
            restrictToDomainLp Ω v.toLp =
          restrictToDomainLp Ω
            ((poissonOp hs₀ hs₁ hΩ_bdd (l2OpToHsNegCLM_mem_B0Submodule Ψ) hΨ0 f - f) - v).toLp := by
          rw [toLp_sub, toLp_sub, map_sub, map_sub, hres_f, sub_zero]
        rw [hdiff]
        exact ((norm_restrictToDomainLp_le Ω _).trans (norm_toLp_le _)).trans happrox.le
      · have hv_lp_pos : 0 < ‖v.toLp‖ := norm_pos_iff.mpr (fun h0 ↦ hv0 (toLp_injective (by simpa)))
        rw [hμR_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by linarith),
          ENNReal.top_mul (ENNReal.ofReal_pos.mpr hv_lp_pos).ne']
        exact le_top

/-- **Zero-decay singularity witness for Theorem 5.1** (standard Lean axioms): the zero
perturbation `Ψ = 0` is `L²`-quasilocal with decay `μ ≡ 0` satisfying `SatisfiesDecayCondition`,
yet for every `R > 0` and `0 < δ < 1` the Step 3/5 denominator `μ R ^ (1 - δ)` vanishes and
`(ENNReal.ofReal (μ R)) ^ (δ - 1) = ⊤`, illustrating why the unguarded real-valued bound
`‖f‖ ≤ (μ R) ^ (δ - 1) * ‖v.toLp‖` requires eventual positivity
(`quantitative_runge_of_eventually_pos`) while the extended-real bound (`quantitative_runge`)
holds unconditionally. -/
theorem quantitative_runge_zero_decay_singularity_witness {s : ℝ} (Ω W : Set E) (M : ℝ)
    {δ : ℝ} (hδ₁ : δ < 1) :
    let Ψ : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E) := 0
    let μ : ℝ → ℝ := fun _ ↦ 0
    IsL2Quasilocal Ψ μ ∧ SatisfiesDecayCondition E s Ω W M μ ∧
    ∀ R > 0, μ R ^ (1 - δ) = 0 ∧ (ENNReal.ofReal (μ R)) ^ (δ - 1) = ⊤ := by
  refine ⟨(isL2Quasilocal_iff _ _).mpr ⟨fun _ _ ↦ le_rfl, tendsto_const_nhds, fun u r _ ↦ by
      simp⟩,
    satisfiesDecayCondition_of_eventually_zero s Ω W M (.of_forall fun _ ↦ rfl),
    fun _ _ ↦ ⟨Real.zero_rpow (by linarith), by
      rw [ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by linarith)]⟩⟩

end QuantitativeRunge

end Papers.arxiv_2110_11063
