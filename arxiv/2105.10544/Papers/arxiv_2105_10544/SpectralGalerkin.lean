module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo Esquivel, Arun Prakash, Guang Lin,
   "Flow-driven spectral chaos (FSC) method for long-time integration of second-order stochastic
   dynamical systems", arXiv:2105.10544, https://arxiv.org/abs/2105.10544, DOI:
   https://doi.org/10.1016/j.cam.2021.113674. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Papers.arxiv_2105_10544.FunctionSpaces

/-!
# Spectral Galerkin Discretization, Time Integration, and Moment Formulas

Formalizes Section 4 of Esquivel, Prakash, and Lin (`arXiv:2105.10544v2`): smoothness and
differentiation of stochastic spectral modes, the finite-dimensional $p$-discretized subspace
$\mathscr{Z}^{[P]} = \mathrm{span}\{\Psi_j\}_{j=0}^P$, truncated spectral expansion as orthogonal
projection with best-$L^2$ approximation and $L^2$ convergence, bounded-mass multiplication on
$L^2(\Xi, \mu; \mathbb{R})$, positive-definiteness and invertibility of the Galerkin mass matrices,
equivalence of residual orthogonality with the unnormalized and normalized modal ODE systems,
quadrature inner products with shifted Gauss--Legendre exactness, classical RK4 and
Newmark-$\beta$ integrators, and probability moment formulas with the variance partial-sum
truncation residual.

## Main declarations

* **Spectral modes & $p$-discretization**: `contDiffOn_dualModeCLM_comp`,
  `mem_temporalSubalgebra_dualModeCLM`, `iteratedDerivWithin_dualModeCLM_comp`,
  `derivWithin_dualModeCLM_comp`, `derivWithin_derivWithin_dualModeCLM_comp`, `rfsSubspace`,
  `mem_rfsSubspace_of_le`, `rfsSubspace_mono`, `instFiniteDimensionalRfsSubspace`,
  `instCompleteSpaceRfsSubspace`, `finrank_rfsSubspace`, `spectralTrunc`,
  `spectralTrunc_mem_rfsSubspace`, `dualModeCLM_spectralTrunc`, `inner_sub_spectralTrunc_eq_zero`,
  `sub_spectralTrunc_mem_orthogonal`, `spectralTrunc_eq_starProjection`,
  `spectralTrunc_eq_self_iff`, `norm_sub_spectralTrunc_le`, `tendsto_spectralTrunc_atTop`.
* **Galerkin projection & modal ODE systems**: `memLp_mul_of_bdd`, `mulMassCLM`,
  `coeFn_mulMassCLM`, `inner_mulMassCLM`, `integrable_mul_mul_of_bdd`, `galerkinMass`,
  `galerkinMass_eq_inner_mulMassCLM`, `galerkinMass_isSymm`, `galerkinMass_posDef`,
  `galerkinNormMass`, `det_galerkinNormMass_pos`, `isUnit_det_galerkinNormMass`, `modalCombine`,
  `galerkinResidual`, `SatisfiesGalerkinOrthogonality`, `SatisfiesUnnormalizedGalerkin`,
  `SatisfiesNormalizedGalerkin`, `satisfiesGalerkinOrthogonality_iff_unnormalized`,
  `satisfiesUnnormalizedGalerkin_iff_normalized`, `galerkin_tfae`, `galerkin_tfae_of_bddMass`.
* **Quadrature & time integration**: `quadratureInner`, `quadratureInner_comm`,
  `quadratureInner_add_left`, `quadratureInner_add_right`, `quadratureInner_smul_left`,
  `quadratureInner_smul_right`, `quadratureInner_self_nonneg`,
  `quadratureInner_gaussLegendre_eq_intervalIntegral`,
  `quadratureInner_gaussLegendre_eq_integral_uniformMeasure`, `classicalRK4Tableau`,
  `classicalRK4Tableau_isExplicit`, `classicalRK4Tableau_isNodeConsistent`,
  `classicalRK4Tableau_isOrderOne`, `classicalRK4Tableau_isOrderTwo`,
  `classicalRK4Tableau_isOrderThree`, `classicalRK4Tableau_orderFour_conditions`,
  `newmarkDispNext`, `newmarkVelNext`, `newmark_exact_quadratic`,
  `newmarkVelNext_half_exact_cubic`, `newmarkDispNext_sixth_exact_cubic`.
* **Probability moments & truncation residual**: `spectralMean`, `spectralVarSum`,
  `spectralVarSum_nonneg`, `integral_eq_dualModeCLM_zero`, `integral_spectralTrunc_eq`,
  `variance_spectralTrunc_eq_spectralVarSum`, `variance_sub_spectralVarSum_eq_norm_sq`,
  `variance_eq_spectralVarSum_iff`, `hasSum_variance_of_isCompleteRandomBasis`,
  `exists_variance_ne_spectralVarSum`, `exists_tensorProcess_variance_ne_spectralVarSum`.

## Source correspondence

* `body1.tex` (all declarations in `namespace ProbabilityTheory`):
  - Section 4.1:
    `contDiffOn_dualModeCLM_comp` through `tendsto_spectralTrunc_atTop`.
  - Section 4.1 (`\label{eq1SolSpeApp1040}`--`\label{eq1SolSpeApp1060b}`):
    `memLp_mul_of_bdd` through `galerkin_tfae_of_bddMass`.
  - Section 4.1 & 4.2 (`body1.tex`, lines 212--225; `\label{sec1DisTemFunSpa}`):
    `quadratureInner` through `newmarkDispNext_sixth_exact_cubic`.
  - Section 4.3: `spectralMean` through
    `exists_tensorProcess_variance_ne_spectralVarSum`.

## Formalization Notes

In Section 4.3 (`\eqref{eq1SolSpeApp1290}`, `body1.tex`, lines 246--249), the exact variance
$\mathrm{Var}[z](t) = \int (z(t,\cdot) - \mathbf{E}[z](t))^2\,\mathrm{d}\mu$ is equated with the
finite partial sum $\sum_{j=1}^P \langle \Psi_j, \Psi_j \rangle (z^j(t))^2$. In general, the
partial sum equals $\mathrm{Var}[z^{[P]}](t)$ (`variance_spectralTrunc_eq_spectralVarSum`) and
differs from $\mathrm{Var}[z](t)$ by $\|z(t,\cdot) - z^{[P]}(t,\cdot)\|_{L^2}^2$
(`variance_sub_spectralVarSum_eq_norm_sq`), so equality holds iff
$z(t,\cdot) \in \mathscr{Z}^{[P]}$ (`variance_eq_spectralVarSum_iff`). On $\mathcal{U}(340, 460)$
with the complete orthonormal Legendre basis `probLegendreLp`, the mode $z = \Psi_{P+1}$ has
variance $1$ while the order-$P$ partial sum equals $0$ for every $P \in \mathbb{N}$
(`exists_variance_ne_spectralVarSum`, `exists_tensorProcess_variance_ne_spectralVarSum`). For a
complete random orthogonal basis, the exact variance equals the infinite Parseval series over
$j \ge 1$ (`hasSum_variance_of_isCompleteRandomBasis`).
-/

@[expose] public section

open MeasureTheory Set TauCeti.Probability
open scoped InnerProductSpace Matrix Polynomial TensorProduct

open ProbabilityTheory

namespace Papers.arxiv_2105_10544

/-! ### 1. Stochastic Spectral Modes and $p$-Discretization -/

section SpectralModes
variable {Ξ : Type*} [MeasurableSpace Ξ] {μ : Measure Ξ}

/-- Each spectral mode `t ↦ dualModeCLM Ψ j (u t)` inherits `ContDiffOn ℝ n` regularity on
`temporalInterval T` from `u : ℝ → Lp ℝ 2 μ`. -/
theorem contDiffOn_dualModeCLM_comp (Ψ : ℕ → Lp ℝ 2 μ) (j : ℕ) {n : ℕ} {T : ℝ}
    {u : ℝ → Lp ℝ 2 μ} (hu : ContDiffOn ℝ n u (temporalInterval T)) :
    ContDiffOn ℝ n (fun t ↦ dualModeCLM Ψ j (u t)) (temporalInterval T) :=
  (dualModeCLM Ψ j).contDiff.comp_contDiffOn hu
/-- Restriction of a `ContDiffOn ℝ n` spectral mode to `temporalInterval T` lies in
`temporalSubalgebra n T` (`n = 2` gives membership in `C²([0, T]; ℝ)`). -/
theorem mem_temporalSubalgebra_dualModeCLM (Ψ : ℕ → Lp ℝ 2 μ) (j : ℕ) {n : ℕ} {T : ℝ}
    {u : ℝ → Lp ℝ 2 μ} (hu : ContDiffOn ℝ n u (temporalInterval T)) :
    (fun t : temporalInterval T ↦ dualModeCLM Ψ j (u t)) ∈ temporalSubalgebra n T :=
  mem_temporalSubalgebra_iff_exists_contDiffOn.mpr
    ⟨fun t ↦ dualModeCLM Ψ j (u t), contDiffOn_dualModeCLM_comp Ψ j hu, fun _ ↦ rfl⟩
/-- Iterated within-interval differentiation commutes with `dualModeCLM Ψ j` for `k ≤ n` (`0 < T`).
-/
theorem iteratedDerivWithin_dualModeCLM_comp (Ψ : ℕ → Lp ℝ 2 μ) (j : ℕ) {k n : ℕ} {T t : ℝ}
    (hT : 0 < T) (hkn : k ≤ n) {u : ℝ → Lp ℝ 2 μ} (hu : ContDiffOn ℝ n u (temporalInterval T))
    (ht : t ∈ temporalInterval T) :
    iteratedDerivWithin k (fun s ↦ dualModeCLM Ψ j (u s)) (temporalInterval T) t =
      dualModeCLM Ψ j (iteratedDerivWithin k u (temporalInterval T) t) := by
  have hk : ContDiffOn ℝ k u (temporalInterval T) := hu.of_le (by exact_mod_cast hkn)
  have h := (dualModeCLM Ψ j).iteratedFDerivWithin_comp_left (hk t ht)
    (uniqueDiffOn_temporalInterval hT) ht le_rfl
  change (iteratedFDerivWithin ℝ k (dualModeCLM Ψ j ∘ u) (temporalInterval T) t) (fun _ ↦ 1) =
    dualModeCLM Ψ j ((iteratedFDerivWithin ℝ k u (temporalInterval T) t) (fun _ ↦ 1))
  rw [h]; rfl
/-- First within-interval time derivative of the `j`-th spectral mode (`1 ≤ n`, `0 < T`). -/
theorem derivWithin_dualModeCLM_comp (Ψ : ℕ → Lp ℝ 2 μ) (j : ℕ) {n : ℕ} {T t : ℝ} (hT : 0 < T)
    (hn : 1 ≤ n) {u : ℝ → Lp ℝ 2 μ} (hu : ContDiffOn ℝ n u (temporalInterval T))
    (ht : t ∈ temporalInterval T) :
    derivWithin (fun s ↦ dualModeCLM Ψ j (u s)) (temporalInterval T) t =
      dualModeCLM Ψ j (derivWithin u (temporalInterval T) t) := by
  simpa only [iteratedDerivWithin_one] using
    iteratedDerivWithin_dualModeCLM_comp Ψ j hT hn hu ht
/-- Second within-interval time derivative of the `j`-th spectral mode (`2 ≤ n`, `0 < T`). -/
theorem derivWithin_derivWithin_dualModeCLM_comp (Ψ : ℕ → Lp ℝ 2 μ) (j : ℕ) {n : ℕ} {T t : ℝ}
    (hT : 0 < T) (hn : 2 ≤ n) {u : ℝ → Lp ℝ 2 μ} (hu : ContDiffOn ℝ n u (temporalInterval T))
    (ht : t ∈ temporalInterval T) :
    derivWithin (derivWithin (fun s ↦ dualModeCLM Ψ j (u s)) (temporalInterval T))
        (temporalInterval T) t =
      dualModeCLM Ψ j
        (derivWithin (derivWithin u (temporalInterval T)) (temporalInterval T) t) := by
  have h := iteratedDerivWithin_dualModeCLM_comp Ψ j hT hn hu ht
  simp only [iteratedDerivWithin_succ, iteratedDerivWithin_zero] at h; exact h

/-- The $p$-discretized subspace $\mathscr{Z}^{[P]} = \mathrm{span}\{\Psi_j\}_{j=0}^P$. -/
noncomputable def rfsSubspace (Ψ : ℕ → Lp ℝ 2 μ) (P : ℕ) : Submodule ℝ (Lp ℝ 2 μ) :=
  Submodule.span ℝ (Set.image Ψ (Finset.range (P + 1)))
theorem rfsSubspace_def (Ψ : ℕ → Lp ℝ 2 μ) (P : ℕ) :
    rfsSubspace Ψ P = Submodule.span ℝ (Set.image Ψ (Finset.range (P + 1))) := rfl
/-- Every basis mode `Ψ j` with `j ≤ P` belongs to `rfsSubspace Ψ P`. -/
theorem mem_rfsSubspace_of_le (Ψ : ℕ → Lp ℝ 2 μ) {j P : ℕ} (hj : j ≤ P) :
    Ψ j ∈ rfsSubspace Ψ P :=
  Submodule.subset_span ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩
/-- Monotonicity of `rfsSubspace Ψ P` with respect to truncation order `P`. -/
theorem rfsSubspace_mono (Ψ : ℕ → Lp ℝ 2 μ) {P₁ P₂ : ℕ} (hP : P₁ ≤ P₂) :
    rfsSubspace Ψ P₁ ≤ rfsSubspace Ψ P₂ :=
  Submodule.span_mono
    (Set.image_mono (Finset.coe_subset.mpr (Finset.range_mono (Nat.succ_le_succ hP))))
/-- Every $p$-discretized subspace `rfsSubspace Ψ P` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalRfsSubspace (Ψ : ℕ → Lp ℝ 2 μ) (P : ℕ) :
    FiniteDimensional ℝ (rfsSubspace Ψ P) :=
  FiniteDimensional.span_of_finite ℝ ((Finset.range (P + 1)).finite_toSet.image Ψ)
/-- Every $p$-discretized subspace `rfsSubspace Ψ P` is complete as a normed subspace. -/
instance instCompleteSpaceRfsSubspace (Ψ : ℕ → Lp ℝ 2 μ) (P : ℕ) :
    CompleteSpace (rfsSubspace Ψ P) :=
  FiniteDimensional.completeSpace ℝ (rfsSubspace Ψ P)

/-- Exact dimension `P + 1` of `rfsSubspace Ψ P` for any random orthogonal family `Ψ`. -/
theorem finrank_rfsSubspace [IsFiniteMeasure μ] {Ψ : ℕ → Lp ℝ 2 μ}
    (hΨ : IsRandomOrthogonalFamily Ψ) (P : ℕ) : Module.finrank ℝ (rfsSubspace Ψ P) = P + 1 := by
  have hlin : LinearIndependent ℝ (fun i : Fin (P + 1) ↦ Ψ i) :=
    (linearIndependent_of_isRandomOrthogonalFamily hΨ).comp Fin.val Fin.val_injective
  have hrange : Set.range (fun i : Fin (P + 1) ↦ Ψ i) = Set.image Ψ (Finset.range (P + 1)) := by
    ext x; simp only [Set.mem_range, Set.mem_image, Finset.mem_coe, Finset.mem_range]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.val, i.isLt, hi⟩, fun ⟨k, hk, hkx⟩ ↦ ⟨⟨k, hk⟩, hkx⟩⟩
  rw [rfsSubspace_def, ← hrange, finrank_span_eq_card hlin, Fintype.card_fin]

/-- Truncated order-`P` spectral expansion `f^{[P]} = ∑_{j=0}^P dualModeCLM Ψ j f • Ψ j`. -/
noncomputable def spectralTrunc (Ψ : ℕ → Lp ℝ 2 μ) (P : ℕ) (f : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  ∑ j ∈ Finset.range (P + 1), dualModeCLM Ψ j f • Ψ j
theorem spectralTrunc_def (Ψ : ℕ → Lp ℝ 2 μ) (P : ℕ) (f : Lp ℝ 2 μ) :
    spectralTrunc Ψ P f = ∑ j ∈ Finset.range (P + 1), dualModeCLM Ψ j f • Ψ j := rfl
/-- The truncated spectral expansion `spectralTrunc Ψ P f` belongs to `rfsSubspace Ψ P`. -/
theorem spectralTrunc_mem_rfsSubspace (Ψ : ℕ → Lp ℝ 2 μ) (P : ℕ) (f : Lp ℝ 2 μ) :
    spectralTrunc Ψ P f ∈ rfsSubspace Ψ P :=
  Submodule.sum_mem _ fun _ hj ↦
    Submodule.smul_mem _ _ (mem_rfsSubspace_of_le Ψ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))

/-- Action of `dualModeCLM Ψ i` on the truncated spectral expansion `spectralTrunc Ψ P f`. -/
theorem dualModeCLM_spectralTrunc [IsFiniteMeasure μ] {Ψ : ℕ → Lp ℝ 2 μ}
    (hΨ : IsRandomOrthogonalFamily Ψ) (i P : ℕ) (f : Lp ℝ 2 μ) :
    dualModeCLM Ψ i (spectralTrunc Ψ P f) = if i ≤ P then dualModeCLM Ψ i f else 0 := by
  rw [spectralTrunc_def, map_sum]
  have hterm : ∀ k ∈ Finset.range (P + 1),
      dualModeCLM Ψ i (dualModeCLM Ψ k f • Ψ k) = if i = k then dualModeCLM Ψ i f else 0 := by
    intro k _; rw [map_smul, smul_eq_mul, dualModeCLM_self_of_isRandomOrthogonalFamily hΨ i k]
    split_ifs with h; · (subst h; rw [mul_one])
    · rw [mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
  by_cases hi : i ≤ P
  · rw [ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)), ite_eq_left hi]
  · rw [ite_eq_right (by simpa [Finset.mem_range, Nat.lt_succ_iff] using hi), ite_eq_right hi]
/-- Orthogonality of `f - spectralTrunc Ψ P f` against every mode `Ψ j` with `j ≤ P`. -/
theorem inner_sub_spectralTrunc_eq_zero [IsFiniteMeasure μ] {Ψ : ℕ → Lp ℝ 2 μ}
    (hΨ : IsRandomOrthogonalFamily Ψ) {j P : ℕ} (hj : j ≤ P) (f : Lp ℝ 2 μ) :
    ⟪Ψ j, f - spectralTrunc Ψ P f⟫_ℝ = 0 := by
  rw [inner_sub_right, spectralTrunc_def, inner_sum]
  have hterm : ∀ k ∈ Finset.range (P + 1),
      ⟪Ψ j, dualModeCLM Ψ k f • Ψ k⟫_ℝ = if j = k then ⟪Ψ j, f⟫_ℝ else 0 := by
    intro k _; rw [inner_smul_right, inner_eq_ite_of_isRandomOrthogonalFamily hΨ j k]
    split_ifs with h
    · subst h; rw [dualModeCLM_apply,
        div_mul_cancel₀ _ (inner_self_pos_of_isRandomOrthogonalFamily hΨ j).ne']
    · rw [mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq,
    ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)), sub_self]
/-- The truncation residual `f - spectralTrunc Ψ P f` is orthogonal to `rfsSubspace Ψ P`. -/
theorem sub_spectralTrunc_mem_orthogonal [IsFiniteMeasure μ] {Ψ : ℕ → Lp ℝ 2 μ}
    (hΨ : IsRandomOrthogonalFamily Ψ) (P : ℕ) (f : Lp ℝ 2 μ) :
    f - spectralTrunc Ψ P f ∈ (rfsSubspace Ψ P)ᗮ := by
  rw [Submodule.mem_orthogonal]; intro w hw; rw [rfsSubspace_def] at hw
  refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
    (fun _ _ _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
    (fun a _ _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hw
  rcases hx with ⟨j, hj, rfl⟩
  exact inner_sub_spectralTrunc_eq_zero hΨ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) f

/-- For any random orthogonal family `Ψ`, `spectralTrunc Ψ P f` coincides with the orthogonal
projection `(rfsSubspace Ψ P).starProjection f`. -/
theorem spectralTrunc_eq_starProjection [IsFiniteMeasure μ] {Ψ : ℕ → Lp ℝ 2 μ}
    (hΨ : IsRandomOrthogonalFamily Ψ) (P : ℕ) (f : Lp ℝ 2 μ) :
    spectralTrunc Ψ P f = (rfsSubspace Ψ P).starProjection f :=
  (Submodule.eq_starProjection_of_mem_orthogonal (spectralTrunc_mem_rfsSubspace Ψ P f)
    (sub_spectralTrunc_mem_orthogonal hΨ P f)).symm
/-- Fixed-point characterization: `spectralTrunc Ψ P f = f` iff `f ∈ rfsSubspace Ψ P`. -/
theorem spectralTrunc_eq_self_iff [IsFiniteMeasure μ] {Ψ : ℕ → Lp ℝ 2 μ}
    (hΨ : IsRandomOrthogonalFamily Ψ) (P : ℕ) (f : Lp ℝ 2 μ) :
    spectralTrunc Ψ P f = f ↔ f ∈ rfsSubspace Ψ P := by
  rw [spectralTrunc_eq_starProjection hΨ P f, Submodule.starProjection_eq_self_iff]
/-- **Best-$L^2$ approximation optimality**: `spectralTrunc Ψ P f` minimizes `‖f - g‖` over
`g ∈ rfsSubspace Ψ P`. -/
theorem norm_sub_spectralTrunc_le [IsFiniteMeasure μ] {Ψ : ℕ → Lp ℝ 2 μ}
    (hΨ : IsRandomOrthogonalFamily Ψ) (P : ℕ) (f : Lp ℝ 2 μ) {g : Lp ℝ 2 μ}
    (hg : g ∈ rfsSubspace Ψ P) : ‖f - spectralTrunc Ψ P f‖ ≤ ‖f - g‖ := by
  have horth : ⟪f - spectralTrunc Ψ P f, spectralTrunc Ψ P f - g⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).mp (sub_spectralTrunc_mem_orthogonal hΨ P f) _
      (Submodule.sub_mem _ (spectralTrunc_mem_rfsSubspace Ψ P f) hg)
  have hpyth : ‖f - g‖ ^ 2 = ‖f - spectralTrunc Ψ P f‖ ^ 2 + ‖spectralTrunc Ψ P f - g‖ ^ 2 := by
    have hsplit : f - g = (f - spectralTrunc Ψ P f) + (spectralTrunc Ψ P f - g) := by abel
    rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero]
  nlinarith [sq_nonneg ‖spectralTrunc Ψ P f - g‖, norm_nonneg (f - spectralTrunc Ψ P f),
    norm_nonneg (f - g)]
/-- **$L^2$ convergence of truncated spectral expansions**: for a complete random orthogonal basis
`Ψ`, `spectralTrunc Ψ P f → f` in `Lp ℝ 2 μ` as `P → ∞`. -/
theorem tendsto_spectralTrunc_atTop [IsFiniteMeasure μ] {Ψ : ℕ → Lp ℝ 2 μ}
    (hΨ : IsCompleteRandomBasis Ψ) (f : Lp ℝ 2 μ) :
    Filter.Tendsto (fun P ↦ spectralTrunc Ψ P f) Filter.atTop (nhds f) :=
  (hasSum_dualModeCLM_smul hΨ f).tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
end SpectralModes

/-! ### 2. Bounded Mass Operator, Galerkin Mass Matrices, and Modal ODE Systems -/

section GalerkinProjection
variable {Ξ : Type*} [MeasurableSpace Ξ] {μ : Measure Ξ}

/-- Pointwise multiplication by an essentially bounded measurable mass preserves `MemLp · 2`. -/
theorem memLp_mul_of_bdd {m : Ξ → ℝ} (hm : AEStronglyMeasurable m μ) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ᵐ xi ∂μ, |m xi| ≤ M) (f : Lp ℝ 2 μ) : MemLp (fun xi ↦ m xi * f xi) 2 μ := by
  refine ((Lp.memLp f).const_mul M).of_le (hm.mul (Lp.aestronglyMeasurable f)) ?_
  filter_upwards [hbound] with xi hxi
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hM]
  exact mul_le_mul_of_nonneg_right hxi (abs_nonneg _)

/-- Concrete continuous linear multiplication operator `f ↦ (ξ ↦ m(ξ) f(ξ))` on `Lp ℝ 2 μ` for a
measurable, essentially bounded mass weight `m : Ξ → ℝ`. -/
noncomputable def mulMassCLM (m : Ξ → ℝ) (hm : AEStronglyMeasurable m μ) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ᵐ xi ∂μ, |m xi| ≤ M) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_mul_of_bdd hm hM hbound f).toLp (fun xi ↦ m xi * f xi)
      map_add' := fun f g ↦ by
        rw [Lp.ext_iff]
        filter_upwards [(memLp_mul_of_bdd hm hM hbound (f + g)).coeFn_toLp,
          (memLp_mul_of_bdd hm hM hbound f).coeFn_toLp,
          (memLp_mul_of_bdd hm hM hbound g).coeFn_toLp, Lp.coeFn_add f g,
          Lp.coeFn_add ((memLp_mul_of_bdd hm hM hbound f).toLp _)
            ((memLp_mul_of_bdd hm hM hbound g).toLp _)] with xi hfg hf hg hadd1 hadd2
        have hfg' : (((memLp_mul_of_bdd hm hM hbound (f + g)).toLp
            (fun x ↦ m x * (f + g : Lp ℝ 2 μ) x) : Lp ℝ 2 μ) : Ξ → ℝ) xi =
            m xi * (f + g : Lp ℝ 2 μ) xi := hfg
        rw [hfg', hadd2, Pi.add_apply, hf, hg, hadd1, Pi.add_apply, mul_add]
      map_smul' := fun c f ↦ by
        rw [Lp.ext_iff]
        filter_upwards [(memLp_mul_of_bdd hm hM hbound (c • f)).coeFn_toLp,
          (memLp_mul_of_bdd hm hM hbound f).coeFn_toLp, Lp.coeFn_smul c f,
          Lp.coeFn_smul c ((memLp_mul_of_bdd hm hM hbound f).toLp _)] with xi hcf hf hsm1 hsm2
        have hcf' : (((memLp_mul_of_bdd hm hM hbound (c • f)).toLp
            (fun x ↦ m x * (c • f : Lp ℝ 2 μ) x) : Lp ℝ 2 μ) : Ξ → ℝ) xi =
            m xi * (c • f : Lp ℝ 2 μ) xi := hcf
        rw [RingHom.id_apply, hcf', hsm2, Pi.smul_apply, hf, hsm1, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul]; ring }
    M fun f ↦ by
      change ‖(memLp_mul_of_bdd hm hM hbound f).toLp (fun xi ↦ m xi * f xi)‖ ≤ M * ‖f‖
      rw [Lp.norm_def, Lp.norm_def,
        eLpNorm_congr_ae ((memLp_mul_of_bdd hm hM hbound f).coeFn_toLp)]
      have hle : eLpNorm (fun xi ↦ m xi * f xi) 2 μ ≤ eLpNorm (fun xi ↦ M * f xi) 2 μ :=
        eLpNorm_mono_ae (hm.mul (Lp.aestronglyMeasurable f)) <| by
          filter_upwards [hbound] with xi hxi
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hM]
          exact mul_le_mul_of_nonneg_right hxi (abs_nonneg _)
      have hsmul : eLpNorm (fun xi ↦ M * f xi) 2 μ =
          ENNReal.ofReal M * eLpNorm (f : Ξ → ℝ) 2 μ := by
        change eLpNorm (M • (f : Ξ → ℝ)) 2 μ = _; rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hM]
      rw [hsmul] at hle
      have hfin : ENNReal.ofReal M * eLpNorm (f : Ξ → ℝ) 2 μ ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp f).eLpNorm_ne_top
      calc (eLpNorm (fun xi ↦ m xi * f xi) 2 μ).toReal
          ≤ (ENNReal.ofReal M * eLpNorm (f : Ξ → ℝ) 2 μ).toReal := ENNReal.toReal_mono hfin hle
        _ = M * (eLpNorm (f : Ξ → ℝ) 2 μ).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM]

/-- Almost-everywhere pointwise action of `mulMassCLM`. -/
theorem coeFn_mulMassCLM (m : Ξ → ℝ) (hm : AEStronglyMeasurable m μ) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ᵐ xi ∂μ, |m xi| ≤ M) (f : Lp ℝ 2 μ) :
    (mulMassCLM m hm hM hbound f : Ξ → ℝ) =ᵐ[μ] fun xi ↦ m xi * f xi :=
  (memLp_mul_of_bdd hm hM hbound f).coeFn_toLp
/-- `L²` inner-product representation of `mulMassCLM`. -/
theorem inner_mulMassCLM (m : Ξ → ℝ) (hm : AEStronglyMeasurable m μ) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ᵐ xi ∂μ, |m xi| ≤ M) (g f : Lp ℝ 2 μ) :
    ⟪g, mulMassCLM m hm hM hbound f⟫_ℝ = ∫ xi, g xi * (m xi * f xi) ∂μ := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_mulMassCLM m hm hM hbound f] with xi hxi; simp [hxi, mul_comm]
/-- Integrability of `xi ↦ g xi * (m xi * f xi)` for any bounded measurable mass `m`. -/
theorem integrable_mul_mul_of_bdd {m : Ξ → ℝ} (hm : AEStronglyMeasurable m μ) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ᵐ xi ∂μ, |m xi| ≤ M) (g f : Lp ℝ 2 μ) :
    Integrable (fun xi ↦ g xi * (m xi * f xi)) μ := by
  simpa only [Pi.mul_def] using (Lp.memLp g).integrable_mul (memLp_mul_of_bdd hm hM hbound f)

/-- Unnormalized `(P + 1) × (P + 1)` Galerkin mass matrix
`M_{ij}(t) = ⟨Ψ_i, m(t, ·) Ψ_j⟩` (`\eqref{eq1SolSpeApp1050}`). -/
noncomputable def galerkinMass {P : ℕ} (Ψ : ℕ → Lp ℝ 2 μ) (m : ℝ → Ξ → ℝ) (t : ℝ) :
    Matrix (Fin (P + 1)) (Fin (P + 1)) ℝ :=
  Matrix.of fun (i j : Fin (P + 1)) ↦ ∫ xi, Ψ i xi * (m t xi * Ψ j xi) ∂μ
theorem galerkinMass_def {P : ℕ} (Ψ : ℕ → Lp ℝ 2 μ) (m : ℝ → Ξ → ℝ) (t : ℝ) :
    galerkinMass (P := P) Ψ m t =
      Matrix.of fun (i j : Fin (P + 1)) ↦ ∫ xi, Ψ i xi * (m t xi * Ψ j xi) ∂μ := rfl
@[simp, grind =]
theorem galerkinMass_apply {P : ℕ} (Ψ : ℕ → Lp ℝ 2 μ) (m : ℝ → Ξ → ℝ) (t : ℝ)
    (i j : Fin (P + 1)) : galerkinMass Ψ m t i j = ∫ xi, Ψ i xi * (m t xi * Ψ j xi) ∂μ := rfl
/-- Connection between `galerkinMass` and the concrete bounded multiplication operator `mulMassCLM`.
-/
theorem galerkinMass_eq_inner_mulMassCLM {P : ℕ} (Ψ : ℕ → Lp ℝ 2 μ) {m : ℝ → Ξ → ℝ} {t M : ℝ}
    (hm : AEStronglyMeasurable (m t) μ) (hM : 0 ≤ M) (hbound : ∀ᵐ xi ∂μ, |m t xi| ≤ M)
    (i j : Fin (P + 1)) :
    galerkinMass Ψ m t i j = ⟪Ψ i, mulMassCLM (m t) hm hM hbound (Ψ j)⟫_ℝ :=
  (inner_mulMassCLM (m t) hm hM hbound (Ψ i) (Ψ j)).symm
/-- Symmetry of the unnormalized Galerkin mass matrix `galerkinMass Ψ m t`. -/
theorem galerkinMass_isSymm {P : ℕ} (Ψ : ℕ → Lp ℝ 2 μ) (m : ℝ → Ξ → ℝ) (t : ℝ) :
    (galerkinMass (P := P) Ψ m t).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, galerkinMass_apply]; congr 1; ext xi; ring

private lemma coeFn_finset_sum_smul {P : ℕ} (Ψ : ℕ → Lp ℝ 2 μ) (x : Fin (P + 1) → ℝ) :
    ((∑ i : Fin (P + 1), x i • Ψ i : Lp ℝ 2 μ) : Ξ → ℝ) =ᵐ[μ]
      fun xi ↦ ∑ i : Fin (P + 1), x i * Ψ i xi := by
  have h : ∀ s : Finset (Fin (P + 1)),
      ((∑ i ∈ s, x i • Ψ i : Lp ℝ 2 μ) : Ξ → ℝ) =ᵐ[μ] fun xi ↦ ∑ i ∈ s, x i * Ψ i xi := by
    classical
    intro s; induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero ℝ 2 μ
    | @insert a s ha ih =>
      have h1 : (∑ i ∈ insert a s, x i • Ψ i : Lp ℝ 2 μ) =
          x a • Ψ a + ∑ i ∈ s, x i • Ψ i := Finset.sum_insert ha
      have h2 : ∀ xi : Ξ, (∑ i ∈ insert a s, x i * Ψ i xi) =
          x a * Ψ a xi + ∑ i ∈ s, x i * Ψ i xi := fun _ ↦ Finset.sum_insert ha
      rw [h1]; filter_upwards [Lp.coeFn_add (x a • Ψ a) (∑ i ∈ s, x i • Ψ i),
        Lp.coeFn_smul (x a) (Ψ a), ih] with xi hadd hsm hs
      rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hs, h2 xi]
  exact h Finset.univ

/-- **Positive-definiteness of the unnormalized Galerkin mass matrix**: if `Ψ` is a random
orthogonal family, `m t ≥ m₀ > 0` almost everywhere, and each weighted product is integrable, then
`galerkinMass Ψ m t` is strictly positive definite. -/
theorem galerkinMass_posDef [IsFiniteMeasure μ] {Ψ : ℕ → Lp ℝ 2 μ}
    (hΨ : IsRandomOrthogonalFamily Ψ) {m : ℝ → Ξ → ℝ} {t m₀ : ℝ} {P : ℕ} (hm₀ : 0 < m₀)
    (hm_ge : ∀ᵐ xi ∂μ, m₀ ≤ m t xi)
    (hint : ∀ i j : Fin (P + 1), Integrable (fun xi ↦ Ψ i xi * (m t xi * Ψ j xi)) μ) :
    (galerkinMass (P := P) Ψ m t).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (galerkinMass_isSymm Ψ m t)) fun x hx ↦ ?_
  set g : Lp ℝ 2 μ := ∑ i : Fin (P + 1), x i • Ψ i
  have hg_ne : g ≠ 0 := fun hg0 ↦ hx (funext (Fintype.linearIndependent_iff.mp
    ((linearIndependent_of_isRandomOrthogonalFamily hΨ).comp Fin.val Fin.val_injective) x hg0))
  have hg_ae : (g : Ξ → ℝ) =ᵐ[μ] fun xi ↦ ∑ i : Fin (P + 1), x i * Ψ i xi :=
    coeFn_finset_sum_smul Ψ x
  have hsq_eq : ∫ xi, (∑ i : Fin (P + 1), x i * Ψ i xi) ^ 2 ∂μ = ⟪g, g⟫_ℝ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hg_ae] with xi hxi; simp [hxi, sq]
  have hsq_int : Integrable (fun xi ↦ (∑ i : Fin (P + 1), x i * Ψ i xi) ^ 2) μ := by
    refine ((Lp.memLp g).integrable_sq).congr ?_
    filter_upwards [hg_ae] with xi hxi; simp [hxi]
  have hsum_int : ∀ i : Fin (P + 1),
      Integrable (fun xi ↦ ∑ j : Fin (P + 1), (x i * x j) * (Ψ i xi * (m t xi * Ψ j xi))) μ :=
    fun i ↦ integrable_finsetSum _ fun j _ ↦ (hint i j).const_mul (x i * x j)
  have hfun : (fun xi ↦ m t xi * (∑ i : Fin (P + 1), x i * Ψ i xi) ^ 2) =
      fun xi ↦ ∑ i : Fin (P + 1), ∑ j : Fin (P + 1),
        (x i * x j) * (Ψ i xi * (m t xi * Ψ j xi)) := by
    ext xi; simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hquad_eq : star x ⬝ᵥ (galerkinMass Ψ m t *ᵥ x) =
      ∫ xi, m t xi * (∑ i : Fin (P + 1), x i * Ψ i xi) ^ 2 ∂μ := by
    calc star x ⬝ᵥ (galerkinMass Ψ m t *ᵥ x)
        = ∑ i : Fin (P + 1), ∑ j : Fin (P + 1),
            (x i * x j) * ∫ xi, Ψ i xi * (m t xi * Ψ j xi) ∂μ := by
          simp only [star_trivial, dotProduct, Matrix.mulVec, galerkinMass_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ i : Fin (P + 1),
            ∫ xi, ∑ j : Fin (P + 1), (x i * x j) * (Ψ i xi * (m t xi * Ψ j xi)) ∂μ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [integral_finsetSum _ fun j _ ↦ (hint i j).const_mul (x i * x j)]
          exact Finset.sum_congr rfl fun j _ ↦ (integral_const_mul _ _).symm
      _ = ∫ xi, ∑ i : Fin (P + 1), ∑ j : Fin (P + 1),
            (x i * x j) * (Ψ i xi * (m t xi * Ψ j xi)) ∂μ :=
          (integral_finsetSum _ fun i _ ↦ hsum_int i).symm
      _ = ∫ xi, m t xi * (∑ i : Fin (P + 1), x i * Ψ i xi) ^ 2 ∂μ := by rw [← hfun]
  have hm_int : Integrable (fun xi ↦ m t xi * (∑ i : Fin (P + 1), x i * Ψ i xi) ^ 2) μ := by
    rw [hfun]; exact integrable_finsetSum _ fun i _ ↦ hsum_int i
  have hmono : m₀ * ⟪g, g⟫_ℝ ≤ ∫ xi, m t xi * (∑ i : Fin (P + 1), x i * Ψ i xi) ^ 2 ∂μ := by
    rw [← hsq_eq, ← integral_const_mul]
    refine integral_mono_ae (hsq_int.const_mul m₀) hm_int ?_
    filter_upwards [hm_ge] with xi hxi; exact mul_le_mul_of_nonneg_right hxi (sq_nonneg _)
  rw [hquad_eq]; exact lt_of_lt_of_le (mul_pos hm₀ (real_inner_self_pos.mpr hg_ne)) hmono

/-- Normalized `(P + 1) × (P + 1)` Galerkin mass tensor
`m^i_j(t) = ⟨Ψ_i, m(t, ·) Ψ_j⟩ / ⟨Ψ_i, Ψ_i⟩` (`\eqref{eq1SolSpeApp1060}`). -/
noncomputable def galerkinNormMass {P : ℕ} (Ψ : ℕ → Lp ℝ 2 μ) (m : ℝ → Ξ → ℝ) (t : ℝ) :
    Matrix (Fin (P + 1)) (Fin (P + 1)) ℝ :=
  Matrix.of fun (i j : Fin (P + 1)) ↦ galerkinMass Ψ m t i j / ⟪Ψ i, Ψ i⟫_ℝ
theorem galerkinNormMass_def {P : ℕ} (Ψ : ℕ → Lp ℝ 2 μ) (m : ℝ → Ξ → ℝ) (t : ℝ) :
    galerkinNormMass (P := P) Ψ m t =
      Matrix.of fun (i j : Fin (P + 1)) ↦ galerkinMass Ψ m t i j / ⟪Ψ i, Ψ i⟫_ℝ := rfl
@[simp, grind =]
theorem galerkinNormMass_apply {P : ℕ} (Ψ : ℕ → Lp ℝ 2 μ) (m : ℝ → Ξ → ℝ) (t : ℝ)
    (i j : Fin (P + 1)) : galerkinNormMass Ψ m t i j = galerkinMass Ψ m t i j / ⟪Ψ i, Ψ i⟫_ℝ := rfl
/-- Diagonal row-scaling factorization of `galerkinNormMass`. -/
theorem galerkinNormMass_eq_diagonal_mul {P : ℕ} (Ψ : ℕ → Lp ℝ 2 μ) (m : ℝ → Ξ → ℝ) (t : ℝ) :
    galerkinNormMass (P := P) Ψ m t =
      Matrix.diagonal (fun i : Fin (P + 1) ↦ (⟪Ψ i, Ψ i⟫_ℝ)⁻¹) * galerkinMass (P := P) Ψ m t := by
  ext i j; simp [Matrix.diagonal_mul, div_eq_inv_mul]
/-- Strict positivity of the determinant of `galerkinNormMass Ψ m t`. -/
theorem det_galerkinNormMass_pos [IsFiniteMeasure μ] {Ψ : ℕ → Lp ℝ 2 μ}
    (hΨ : IsRandomOrthogonalFamily Ψ) {m : ℝ → Ξ → ℝ} {t m₀ : ℝ} {P : ℕ} (hm₀ : 0 < m₀)
    (hm_ge : ∀ᵐ xi ∂μ, m₀ ≤ m t xi)
    (hint : ∀ i j : Fin (P + 1), Integrable (fun xi ↦ Ψ i xi * (m t xi * Ψ j xi)) μ) :
    0 < (galerkinNormMass (P := P) Ψ m t).det := by
  rw [galerkinNormMass_eq_diagonal_mul, Matrix.det_mul, Matrix.det_diagonal]
  exact mul_pos (Finset.prod_pos fun i _ ↦ inv_pos.mpr
    (inner_self_pos_of_isRandomOrthogonalFamily hΨ i))
    (galerkinMass_posDef hΨ hm₀ hm_ge hint).det_pos
/-- **Invertibility of the normalized Galerkin mass matrix**: under coercive mass `m t ≥ m₀ > 0`
and integrability, `galerkinNormMass Ψ m t` has unit determinant. -/
theorem isUnit_det_galerkinNormMass [IsFiniteMeasure μ] {Ψ : ℕ → Lp ℝ 2 μ}
    (hΨ : IsRandomOrthogonalFamily Ψ) {m : ℝ → Ξ → ℝ} {t m₀ : ℝ} {P : ℕ} (hm₀ : 0 < m₀)
    (hm_ge : ∀ᵐ xi ∂μ, m₀ ≤ m t xi)
    (hint : ∀ i j : Fin (P + 1), Integrable (fun xi ↦ Ψ i xi * (m t xi * Ψ j xi)) μ) :
    IsUnit (galerkinNormMass (P := P) Ψ m t).det :=
  isUnit_iff_ne_zero.mpr (det_galerkinNormMass_pos hΨ hm₀ hm_ge hint).ne'

/-- Finite modal linear combination `∑ j : Fin (P + 1), c j • Ψ j` in `Lp ℝ 2 μ`. -/
def modalCombine {P : ℕ} (Ψ : ℕ → Lp ℝ 2 μ) (c : Fin (P + 1) → ℝ) : Lp ℝ 2 μ :=
  ∑ j : Fin (P + 1), c j • Ψ j
theorem modalCombine_def {P : ℕ} (Ψ : ℕ → Lp ℝ 2 μ) (c : Fin (P + 1) → ℝ) :
    modalCombine Ψ c = ∑ j : Fin (P + 1), c j • Ψ j := rfl
/-- Galerkin dynamic residual in `Lp ℝ 2 μ` for `\eqref{eq1SolSpeApp1040a}`:
`mOp t ü^{[P]}(t) + F(t, u^{[P]}(t), u̇^{[P]}(t)) - p(t)`. -/
noncomputable def galerkinResidual {P : ℕ} (T : ℝ) (Ψ : ℕ → Lp ℝ 2 μ)
    (mOp : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (F : ℝ → Lp ℝ 2 μ → Lp ℝ 2 μ → Lp ℝ 2 μ)
    (p : ℝ → Lp ℝ 2 μ) (u : Fin (P + 1) → ℝ → ℝ) (t : ℝ) : Lp ℝ 2 μ :=
  mOp t (modalCombine Ψ fun j ↦
      derivWithin (derivWithin (u j) (temporalInterval T)) (temporalInterval T) t) +
    F t (modalCombine Ψ fun j ↦ u j t)
      (modalCombine Ψ fun j ↦ derivWithin (u j) (temporalInterval T) t) - p t
theorem galerkinResidual_def {P : ℕ} (T : ℝ) (Ψ : ℕ → Lp ℝ 2 μ)
    (mOp : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (F : ℝ → Lp ℝ 2 μ → Lp ℝ 2 μ → Lp ℝ 2 μ)
    (p : ℝ → Lp ℝ 2 μ) (u : Fin (P + 1) → ℝ → ℝ) (t : ℝ) :
    galerkinResidual T Ψ mOp F p u t =
      mOp t (modalCombine Ψ fun j ↦
          derivWithin (derivWithin (u j) (temporalInterval T)) (temporalInterval T) t) +
        F t (modalCombine Ψ fun j ↦ u j t)
          (modalCombine Ψ fun j ↦ derivWithin (u j) (temporalInterval T) t) - p t := rfl

/-- Residual-orthogonality form of the Galerkin projection onto `rfsSubspace Ψ P`
(`\eqref{eq1SolSpeApp1040}` projected onto $\mathscr{Z}^{[P]}$). -/
def SatisfiesGalerkinOrthogonality {P : ℕ} (T : ℝ) (Ψ : ℕ → Lp ℝ 2 μ)
    (mOp : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (F : ℝ → Lp ℝ 2 μ → Lp ℝ 2 μ → Lp ℝ 2 μ)
    (p : ℝ → Lp ℝ 2 μ) (u₀ v₀ : Lp ℝ 2 μ) (u : Fin (P + 1) → ℝ → ℝ) : Prop :=
  0 < T ∧ (∀ j : Fin (P + 1), ContDiffOn ℝ 2 (u j) (temporalInterval T)) ∧
    (∀ t ∈ temporalInterval T, ∀ w ∈ rfsSubspace Ψ P,
      ⟪w, galerkinResidual T Ψ mOp F p u t⟫_ℝ = 0) ∧
    (∀ w ∈ rfsSubspace Ψ P, ⟪w, modalCombine Ψ (fun j ↦ u j 0) - u₀⟫_ℝ = 0) ∧
    (∀ w ∈ rfsSubspace Ψ P,
      ⟪w, modalCombine Ψ (fun j ↦ derivWithin (u j) (temporalInterval T) 0) - v₀⟫_ℝ = 0)
/-- Unnormalized deterministic modal ODE system (`\eqref{eq1SolSpeApp1050}`). -/
def SatisfiesUnnormalizedGalerkin {P : ℕ} (T : ℝ) (Ψ : ℕ → Lp ℝ 2 μ) (m : ℝ → Ξ → ℝ)
    (F : ℝ → Lp ℝ 2 μ → Lp ℝ 2 μ → Lp ℝ 2 μ) (p : ℝ → Lp ℝ 2 μ) (u₀ v₀ : Lp ℝ 2 μ)
    (u : Fin (P + 1) → ℝ → ℝ) : Prop :=
  0 < T ∧ (∀ j : Fin (P + 1), ContDiffOn ℝ 2 (u j) (temporalInterval T)) ∧
    (∀ t ∈ temporalInterval T, ∀ i : Fin (P + 1),
      (∑ j : Fin (P + 1), galerkinMass Ψ m t i j *
          derivWithin (derivWithin (u j) (temporalInterval T)) (temporalInterval T) t) +
        ⟪Ψ i, F t (modalCombine Ψ fun j ↦ u j t)
          (modalCombine Ψ fun j ↦ derivWithin (u j) (temporalInterval T) t)⟫_ℝ = ⟪Ψ i, p t⟫_ℝ) ∧
    (∀ i : Fin (P + 1), u i 0 = ⟪Ψ i, u₀⟫_ℝ / ⟪Ψ i, Ψ i⟫_ℝ ∧
      derivWithin (u i) (temporalInterval T) 0 = ⟪Ψ i, v₀⟫_ℝ / ⟪Ψ i, Ψ i⟫_ℝ)
/-- Normalized tensor-mode deterministic ODE system (`\eqref{eq1SolSpeApp1060}`). -/
def SatisfiesNormalizedGalerkin {P : ℕ} (T : ℝ) (Ψ : ℕ → Lp ℝ 2 μ) (m : ℝ → Ξ → ℝ)
    (F : ℝ → Lp ℝ 2 μ → Lp ℝ 2 μ → Lp ℝ 2 μ) (p : ℝ → Lp ℝ 2 μ) (u₀ v₀ : Lp ℝ 2 μ)
    (u : Fin (P + 1) → ℝ → ℝ) : Prop :=
  0 < T ∧ (∀ j : Fin (P + 1), ContDiffOn ℝ 2 (u j) (temporalInterval T)) ∧
    (∀ t ∈ temporalInterval T, ∀ i : Fin (P + 1),
      (∑ j : Fin (P + 1), galerkinNormMass Ψ m t i j *
          derivWithin (derivWithin (u j) (temporalInterval T)) (temporalInterval T) t) +
        dualModeCLM Ψ i (F t (modalCombine Ψ fun j ↦ u j t)
          (modalCombine Ψ fun j ↦ derivWithin (u j) (temporalInterval T) t)) =
        dualModeCLM Ψ i (p t)) ∧
    (∀ i : Fin (P + 1), u i 0 = dualModeCLM Ψ i u₀ ∧
      derivWithin (u i) (temporalInterval T) 0 = dualModeCLM Ψ i v₀)

private lemma forall_mem_rfsSubspace_inner_eq_zero_iff {P : ℕ} (Ψ : ℕ → Lp ℝ 2 μ) (r : Lp ℝ 2 μ) :
    (∀ w ∈ rfsSubspace Ψ P, ⟪w, r⟫_ℝ = 0) ↔ ∀ i : Fin (P + 1), ⟪Ψ i, r⟫_ℝ = 0 := by
  refine ⟨fun h i ↦ h (Ψ i) (mem_rfsSubspace_of_le Ψ (Nat.lt_succ_iff.mp i.isLt)), fun h w hw ↦ ?_⟩
  rw [rfsSubspace_def] at hw
  refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
    (fun _ _ _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
    (fun a _ _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hw
  rcases hx with ⟨j, hj, rfl⟩; exact h ⟨j, Finset.mem_range.mp hj⟩

private lemma inner_modalCombine_sub_eq_zero_iff [IsFiniteMeasure μ] {P : ℕ} {Ψ : ℕ → Lp ℝ 2 μ}
    (hΨ : IsRandomOrthogonalFamily Ψ) (c : Fin (P + 1) → ℝ) (g : Lp ℝ 2 μ) (i : Fin (P + 1)) :
    ⟪Ψ i, modalCombine Ψ c - g⟫_ℝ = 0 ↔ c i = ⟪Ψ i, g⟫_ℝ / ⟪Ψ i, Ψ i⟫_ℝ := by
  rw [inner_sub_right, sub_eq_zero, modalCombine_def, inner_sum]
  have hterm : ∀ j : Fin (P + 1),
      ⟪Ψ i, c j • Ψ j⟫_ℝ = if j = i then c i * ⟪Ψ i, Ψ i⟫_ℝ else 0 := fun j ↦ by
    rw [inner_smul_right, inner_eq_ite_of_isRandomOrthogonalFamily hΨ (i : ℕ) (j : ℕ)]
    split_ifs with h1 h2 h2
    · subst h2; rfl
    · exact (h2 (Fin.ext h1.symm)).elim
    · exact (h1 (congrArg Fin.val h2.symm)).elim
    · rw [mul_zero]
  have hsum : (∑ j : Fin (P + 1), ⟪Ψ i, c j • Ψ j⟫_ℝ) = c i * ⟪Ψ i, Ψ i⟫_ℝ := by
    rw [Finset.sum_congr rfl (fun j _ ↦ hterm j), Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ i)]
  rw [hsum, eq_div_iff (inner_self_pos_of_isRandomOrthogonalFamily hΨ i).ne']

/-- Equivalence between Galerkin residual orthogonality on `rfsSubspace Ψ P` and the unnormalized
modal ODE system `\eqref{eq1SolSpeApp1050}`. -/
theorem satisfiesGalerkinOrthogonality_iff_unnormalized [IsFiniteMeasure μ] {P : ℕ} {T : ℝ}
    {Ψ : ℕ → Lp ℝ 2 μ} (hΨ : IsRandomOrthogonalFamily Ψ) {m : ℝ → Ξ → ℝ}
    {mOp : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hmOp : ∀ t ∈ temporalInterval T, ∀ i j : Fin (P + 1),
      ⟪Ψ i, mOp t (Ψ j)⟫_ℝ = galerkinMass Ψ m t i j)
    {F : ℝ → Lp ℝ 2 μ → Lp ℝ 2 μ → Lp ℝ 2 μ} {p : ℝ → Lp ℝ 2 μ} {u₀ v₀ : Lp ℝ 2 μ}
    {u : Fin (P + 1) → ℝ → ℝ} :
    SatisfiesGalerkinOrthogonality T Ψ mOp F p u₀ v₀ u ↔
      SatisfiesUnnormalizedGalerkin T Ψ m F p u₀ v₀ u := by
  unfold SatisfiesGalerkinOrthogonality SatisfiesUnnormalizedGalerkin
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr ?_ ?_
  · refine forall₂_congr fun t ht ↦ ?_
    rw [forall_mem_rfsSubspace_inner_eq_zero_iff]; refine forall_congr' fun i ↦ ?_
    rw [galerkinResidual_def, inner_sub_right, inner_add_right, sub_eq_zero, modalCombine_def,
      map_sum, inner_sum]
    have hmass :
        (∑ j : Fin (P + 1),
          ⟪Ψ i, mOp t (derivWithin (derivWithin (u j) (temporalInterval T)) (temporalInterval T) t •
            Ψ j)⟫_ℝ) =
        ∑ j : Fin (P + 1), galerkinMass Ψ m t i j *
          derivWithin (derivWithin (u j) (temporalInterval T)) (temporalInterval T) t :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [map_smul, inner_smul_right, hmOp t ht i j, mul_comm]
    rw [hmass]
  · rw [forall_mem_rfsSubspace_inner_eq_zero_iff, forall_mem_rfsSubspace_inner_eq_zero_iff,
      ← forall_and]
    exact forall_congr' fun i ↦ by
      rw [inner_modalCombine_sub_eq_zero_iff hΨ, inner_modalCombine_sub_eq_zero_iff hΨ]

/-- Equivalence between the unnormalized modal ODE system `\eqref{eq1SolSpeApp1050}` and the
normalized tensor-mode ODE system `\eqref{eq1SolSpeApp1060}`. -/
theorem satisfiesUnnormalizedGalerkin_iff_normalized [IsFiniteMeasure μ] {P : ℕ} {T : ℝ}
    {Ψ : ℕ → Lp ℝ 2 μ} (hΨ : IsRandomOrthogonalFamily Ψ) {m : ℝ → Ξ → ℝ}
    {F : ℝ → Lp ℝ 2 μ → Lp ℝ 2 μ → Lp ℝ 2 μ} {p : ℝ → Lp ℝ 2 μ} {u₀ v₀ : Lp ℝ 2 μ}
    {u : Fin (P + 1) → ℝ → ℝ} :
    SatisfiesUnnormalizedGalerkin T Ψ m F p u₀ v₀ u ↔
      SatisfiesNormalizedGalerkin T Ψ m F p u₀ v₀ u := by
  unfold SatisfiesUnnormalizedGalerkin SatisfiesNormalizedGalerkin
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr ?_ (by simp only [dualModeCLM_apply])
  refine forall₂_congr fun t _ ↦ forall_congr' fun i ↦ ?_
  have hpos : ⟪Ψ i, Ψ i⟫_ℝ ≠ 0 := (inner_self_pos_of_isRandomOrthogonalFamily hΨ i).ne'
  simp only [galerkinNormMass_apply, dualModeCLM_apply, div_mul_eq_mul_div, ← Finset.sum_div,
    ← add_div]
  exact ⟨fun h ↦ by rw [h], fun h ↦ by
    have hm := congrArg (· * ⟪Ψ i, Ψ i⟫_ℝ) h
    rwa [div_mul_cancel₀ _ hpos, div_mul_cancel₀ _ hpos] at hm⟩

/-- **Three-way Galerkin equivalence**: residual orthogonality on `rfsSubspace Ψ P`, the
unnormalized modal ODE system `\eqref{eq1SolSpeApp1050}`, and the normalized tensor-mode ODE system
`\eqref{eq1SolSpeApp1060}` are mutually equivalent. -/
theorem galerkin_tfae [IsFiniteMeasure μ] {P : ℕ} {T : ℝ} {Ψ : ℕ → Lp ℝ 2 μ}
    (hΨ : IsRandomOrthogonalFamily Ψ) {m : ℝ → Ξ → ℝ} {mOp : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hmOp : ∀ t ∈ temporalInterval T, ∀ i j : Fin (P + 1),
      ⟪Ψ i, mOp t (Ψ j)⟫_ℝ = galerkinMass Ψ m t i j)
    {F : ℝ → Lp ℝ 2 μ → Lp ℝ 2 μ → Lp ℝ 2 μ} {p : ℝ → Lp ℝ 2 μ} {u₀ v₀ : Lp ℝ 2 μ}
    {u : Fin (P + 1) → ℝ → ℝ} :
    List.TFAE
      [SatisfiesGalerkinOrthogonality T Ψ mOp F p u₀ v₀ u,
       SatisfiesUnnormalizedGalerkin T Ψ m F p u₀ v₀ u,
       SatisfiesNormalizedGalerkin T Ψ m F p u₀ v₀ u] := by
  tfae_have 1 ↔ 2 := satisfiesGalerkinOrthogonality_iff_unnormalized hΨ hmOp
  tfae_have 2 ↔ 3 := satisfiesUnnormalizedGalerkin_iff_normalized hΨ
  tfae_finish
/-- Concrete bounded-mass specialization of `galerkin_tfae`, realizing the inertial operator via
`mulMassCLM` for a measurable bounded mass weight `m : ℝ → Ξ → ℝ`. -/
theorem galerkin_tfae_of_bddMass [IsFiniteMeasure μ] {P : ℕ} {T : ℝ} {Ψ : ℕ → Lp ℝ 2 μ}
    (hΨ : IsRandomOrthogonalFamily Ψ) {m : ℝ → Ξ → ℝ} {M : ℝ → ℝ}
    (hm : ∀ t, AEStronglyMeasurable (m t) μ) (hM : ∀ t, 0 ≤ M t)
    (hbound : ∀ t, ∀ᵐ xi ∂μ, |m t xi| ≤ M t)
    {F : ℝ → Lp ℝ 2 μ → Lp ℝ 2 μ → Lp ℝ 2 μ} {p : ℝ → Lp ℝ 2 μ} {u₀ v₀ : Lp ℝ 2 μ}
    {u : Fin (P + 1) → ℝ → ℝ} :
    List.TFAE
      [SatisfiesGalerkinOrthogonality T Ψ
          (fun t ↦ mulMassCLM (m t) (hm t) (hM t) (hbound t)) F p u₀ v₀ u,
       SatisfiesUnnormalizedGalerkin T Ψ m F p u₀ v₀ u,
       SatisfiesNormalizedGalerkin T Ψ m F p u₀ v₀ u] :=
  galerkin_tfae hΨ fun t _ i j ↦
    (galerkinMass_eq_inner_mulMassCLM Ψ (hm t) (hM t) (hbound t) i j).symm
end GalerkinProjection

/-! ### 3. Quadrature Inner Products, Classical RK4, and Newmark-$\beta$ Time Integration -/

section QuadratureAndTimeIntegration

/-- Discrete `Q`-point quadrature inner product `∑ i, f (ξ i) * g (ξ i) * w i`. -/
def quadratureInner {Ξ : Type*} {Q : ℕ} (w : Fin Q → ℝ) (ξ : Fin Q → Ξ) (f g : Ξ → ℝ) : ℝ :=
  ∑ i : Fin Q, f (ξ i) * g (ξ i) * w i
theorem quadratureInner_def {Ξ : Type*} {Q : ℕ} (w : Fin Q → ℝ) (ξ : Fin Q → Ξ) (f g : Ξ → ℝ) :
    quadratureInner w ξ f g = ∑ i : Fin Q, f (ξ i) * g (ξ i) * w i := rfl
/-- Symmetry of `quadratureInner`. -/
theorem quadratureInner_comm {Ξ : Type*} {Q : ℕ} (w : Fin Q → ℝ) (ξ : Fin Q → Ξ) (f g : Ξ → ℝ) :
    quadratureInner w ξ f g = quadratureInner w ξ g f :=
  Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Left additivity of `quadratureInner`. -/
theorem quadratureInner_add_left {Ξ : Type*} {Q : ℕ} (w : Fin Q → ℝ) (ξ : Fin Q → Ξ)
    (f₁ f₂ g : Ξ → ℝ) :
    quadratureInner w ξ (fun x ↦ f₁ x + f₂ x) g =
      quadratureInner w ξ f₁ g + quadratureInner w ξ f₂ g := by
  simp only [quadratureInner_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Right additivity of `quadratureInner`. -/
theorem quadratureInner_add_right {Ξ : Type*} {Q : ℕ} (w : Fin Q → ℝ) (ξ : Fin Q → Ξ)
    (f g₁ g₂ : Ξ → ℝ) :
    quadratureInner w ξ f (fun x ↦ g₁ x + g₂ x) =
      quadratureInner w ξ f g₁ + quadratureInner w ξ f g₂ := by
  simp only [quadratureInner_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Left scalar homogeneity of `quadratureInner`. -/
theorem quadratureInner_smul_left {Ξ : Type*} {Q : ℕ} (w : Fin Q → ℝ) (ξ : Fin Q → Ξ)
    (c : ℝ) (f g : Ξ → ℝ) :
    quadratureInner w ξ (fun x ↦ c * f x) g = c * quadratureInner w ξ f g := by
  simp only [quadratureInner_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Right scalar homogeneity of `quadratureInner`. -/
theorem quadratureInner_smul_right {Ξ : Type*} {Q : ℕ} (w : Fin Q → ℝ) (ξ : Fin Q → Ξ)
    (c : ℝ) (f g : Ξ → ℝ) :
    quadratureInner w ξ f (fun x ↦ c * g x) = c * quadratureInner w ξ f g := by
  simp only [quadratureInner_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Nonnegativity of `quadratureInner w ξ f f` for nonnegative quadrature weights `0 ≤ w i`. -/
theorem quadratureInner_self_nonneg {Ξ : Type*} {Q : ℕ} {w : Fin Q → ℝ} (hw : ∀ i, 0 ≤ w i)
    (ξ : Fin Q → Ξ) (f : Ξ → ℝ) : 0 ≤ quadratureInner w ξ f f :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_self_nonneg _) (hw i)

/-- **Gauss--Legendre exactness of `quadratureInner` on `[0, 1]`**: the `(M + 1)`-point shifted
Gauss--Legendre rule integrates `p * q` exactly whenever `p.natDegree + q.natDegree ≤ 2 * M + 1`.
-/
theorem quadratureInner_gaussLegendre_eq_intervalIntegral (M : ℕ) {p q : ℝ[X]}
    (hdeg : p.natDegree + q.natDegree ≤ 2 * M + 1) :
    quadratureInner (Quadrature.gaussLegendreUnitRule M).weights
        (Quadrature.gaussLegendreUnitRule M).nodes (fun x ↦ p.eval x) (fun x ↦ q.eval x) =
      ∫ x in (0 : ℝ)..1, p.eval x * q.eval x := by
  have hexact := Quadrature.isExactOfDegree_gaussLegendreUnitRule M (p * q)
    (Polynomial.natDegree_mul_le.trans hdeg)
  rw [Quadrature.UnitRule.eval_apply] at hexact
  calc quadratureInner (Quadrature.gaussLegendreUnitRule M).weights
          (Quadrature.gaussLegendreUnitRule M).nodes (fun x ↦ p.eval x) (fun x ↦ q.eval x)
      = ∑ j : Fin (M + 1), (Quadrature.gaussLegendreUnitRule M).weights j •
            (p * q).eval ((Quadrature.gaussLegendreUnitRule M).nodes j) := by
        rw [quadratureInner_def]
        exact Finset.sum_congr rfl fun j _ ↦ by simp only [smul_eq_mul, Polynomial.eval_mul]; ring
    _ = ∫ x in (0 : ℝ)..1, (p * q).eval x := hexact
    _ = ∫ x in (0 : ℝ)..1, p.eval x * q.eval x := by simp_rw [Polynomial.eval_mul]

/-- Exactness of the `(M + 1)`-point shifted Gauss--Legendre `quadratureInner` with respect to
`uniformMeasure 0 1`. -/
theorem quadratureInner_gaussLegendre_eq_integral_uniformMeasure (M : ℕ) {p q : ℝ[X]}
    (hdeg : p.natDegree + q.natDegree ≤ 2 * M + 1) :
    quadratureInner (Quadrature.gaussLegendreUnitRule M).weights
        (Quadrature.gaussLegendreUnitRule M).nodes (fun x ↦ p.eval x) (fun x ↦ q.eval x) =
      ∫ x, p.eval x * q.eval x ∂uniformMeasure 0 1 := by
  rw [integral_uniformMeasure zero_le_one, sub_zero, inv_one, one_smul]
  exact quadratureInner_gaussLegendre_eq_intervalIntegral M hdeg

/-- Classical explicit 4-stage, 4th-order Runge--Kutta (RK4) Butcher tableau with
`c = (0, 1/2, 1/2, 1)` and `b = (1/6, 1/3, 1/3, 1/6)`. -/
noncomputable def classicalRK4Tableau : ButcherTableau 4 where
  matrix := Matrix.of fun i j ↦
    match i.1, j.1 with | 1, 0 => 1 / 2 | 2, 1 => 1 / 2 | 3, 2 => 1 | _, _ => 0
  weights := fun i ↦ match i.1 with | 0 => 1 / 6 | 1 => 1 / 3 | 2 => 1 / 3 | _ => 1 / 6
  nodes := fun i ↦ match i.1 with | 0 => 0 | 1 => 1 / 2 | 2 => 1 / 2 | _ => 1
theorem classicalRK4Tableau_def :
    classicalRK4Tableau =
      ⟨Matrix.of fun i j ↦
          match i.1, j.1 with | 1, 0 => 1 / 2 | 2, 1 => 1 / 2 | 3, 2 => 1 | _, _ => 0,
       fun i ↦ match i.1 with | 0 => 1 / 6 | 1 => 1 / 3 | 2 => 1 / 3 | _ => 1 / 6,
       fun i ↦ match i.1 with | 0 => 0 | 1 => 1 / 2 | 2 => 1 / 2 | _ => 1⟩ := rfl
/-- The classical RK4 tableau is explicit (strictly lower-triangular). -/
theorem classicalRK4Tableau_isExplicit : classicalRK4Tableau.IsExplicit := by
  rw [ButcherTableau.isExplicit_iff]; intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [classicalRK4Tableau]
/-- The classical RK4 tableau is node-consistent (`c_i = ∑_j a_{ij}`). -/
theorem classicalRK4Tableau_isNodeConsistent : classicalRK4Tableau.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]; intro i; rw [Fin.sum_univ_four]
  fin_cases i <;> norm_num [classicalRK4Tableau]
/-- The classical RK4 tableau satisfies the order-1 Butcher condition. -/
theorem classicalRK4Tableau_isOrderOne : classicalRK4Tableau.IsOrderOne := by
  rw [ButcherTableau.isOrderOne_iff, Fin.sum_univ_four]; norm_num [classicalRK4Tableau]
/-- The classical RK4 tableau satisfies the order-2 Butcher conditions. -/
theorem classicalRK4Tableau_isOrderTwo : classicalRK4Tableau.IsOrderTwo := by
  rw [ButcherTableau.isOrderTwo_iff, Fin.sum_univ_four]
  exact ⟨classicalRK4Tableau_isOrderOne, by norm_num [classicalRK4Tableau]⟩
/-- The classical RK4 tableau satisfies the order-3 Butcher conditions. -/
theorem classicalRK4Tableau_isOrderThree : classicalRK4Tableau.IsOrderThree := by
  rw [ButcherTableau.isOrderThree_iff]
  refine ⟨classicalRK4Tableau_isOrderTwo, ?_, ?_⟩ <;>
    simp only [Fin.sum_univ_four] <;> norm_num [classicalRK4Tableau]
/-- The classical RK4 tableau satisfies all four classical fourth-order Butcher tree conditions. -/
theorem classicalRK4Tableau_orderFour_conditions :
    (∑ i : Fin 4, classicalRK4Tableau.weights i * classicalRK4Tableau.nodes i ^ 3) = 1 / 4 ∧
      (∑ i : Fin 4, ∑ j : Fin 4,
        classicalRK4Tableau.weights i * classicalRK4Tableau.nodes i *
          classicalRK4Tableau.matrix i j * classicalRK4Tableau.nodes j) = 1 / 8 ∧
      (∑ i : Fin 4, ∑ j : Fin 4,
        classicalRK4Tableau.weights i * classicalRK4Tableau.matrix i j *
          classicalRK4Tableau.nodes j ^ 2) = 1 / 12 ∧
      (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
        classicalRK4Tableau.weights i * classicalRK4Tableau.matrix i j *
          classicalRK4Tableau.matrix j k * classicalRK4Tableau.nodes k) = 1 / 24 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Fin.sum_univ_four] <;> norm_num [classicalRK4Tableau]

/-- Newmark-$\beta$ displacement update step
`u_{n+1} = u_n + Δt • v_n + Δt^2 • ((1/2 - β) • a_n + β • a_{n+1})`. -/
noncomputable def newmarkDispNext {V : Type*} [AddCommGroup V] [Module ℝ V] (β dt : ℝ)
    (u v a aNext : V) : V :=
  u + dt • v + dt ^ 2 • (((1 / 2 : ℝ) - β) • a + β • aNext)
theorem newmarkDispNext_def {V : Type*} [AddCommGroup V] [Module ℝ V] (β dt : ℝ)
    (u v a aNext : V) :
    newmarkDispNext β dt u v a aNext =
      u + dt • v + dt ^ 2 • (((1 / 2 : ℝ) - β) • a + β • aNext) := rfl
/-- Newmark-$\beta$ velocity update step `v_{n+1} = v_n + Δt • ((1 - γ) • a_n + γ • a_{n+1})`. -/
def newmarkVelNext {V : Type*} [AddCommGroup V] [Module ℝ V] (γ dt : ℝ) (v a aNext : V) : V :=
  v + dt • ((1 - γ) • a + γ • aNext)
theorem newmarkVelNext_def {V : Type*} [AddCommGroup V] [Module ℝ V] (γ dt : ℝ) (v a aNext : V) :
    newmarkVelNext γ dt v a aNext = v + dt • ((1 - γ) • a + γ • aNext) := rfl

private lemma deriv_cubic_poly (c₀ c₁ c₂ c₃ : ℝ) :
    deriv (fun s : ℝ ↦ c₀ + c₁ * s + c₂ * s ^ 2 + c₃ * s ^ 3) =
      (fun s : ℝ ↦ c₁ + 2 * c₂ * s + 3 * c₃ * s ^ 2) ∧
    deriv (deriv (fun s : ℝ ↦ c₀ + c₁ * s + c₂ * s ^ 2 + c₃ * s ^ 3)) =
      (fun s : ℝ ↦ 2 * c₂ + 6 * c₃ * s) := by
  have hd1 : deriv (fun s : ℝ ↦ c₀ + c₁ * s + c₂ * s ^ 2 + c₃ * s ^ 3) =
      fun s ↦ c₁ + 2 * c₂ * s + 3 * c₃ * s ^ 2 := by
    ext s
    have h1 : HasDerivAt (fun r : ℝ ↦ c₀ + c₁ * r) c₁ s := by
      simpa only [mul_one, id_eq] using ((hasDerivAt_id s).const_mul c₁).const_add c₀
    have h2 : HasDerivAt (fun r : ℝ ↦ c₂ * r ^ 2) (2 * c₂ * s) s := by
      convert (hasDerivAt_pow 2 s).const_mul c₂ using 1; ring
    have h3 : HasDerivAt (fun r : ℝ ↦ c₃ * r ^ 3) (3 * c₃ * s ^ 2) s := by
      convert (hasDerivAt_pow 3 s).const_mul c₃ using 1; ring
    exact ((h1.add h2).add h3).deriv
  have hd2 : deriv (deriv (fun s : ℝ ↦ c₀ + c₁ * s + c₂ * s ^ 2 + c₃ * s ^ 3)) =
      fun s ↦ 2 * c₂ + 6 * c₃ * s := by
    rw [hd1]; ext s
    have h1 : HasDerivAt (fun r : ℝ ↦ c₁ + 2 * c₂ * r) (2 * c₂) s := by
      simpa only [mul_one, id_eq] using ((hasDerivAt_id s).const_mul (2 * c₂)).const_add c₁
    have h2 : HasDerivAt (fun r : ℝ ↦ 3 * c₃ * r ^ 2) (6 * c₃ * s) s := by
      convert (hasDerivAt_pow 2 s).const_mul (3 * c₃) using 1; ring
    exact (h1.add h2).deriv
  exact ⟨hd1, hd2⟩

/-- Exactness of the Newmark-$\beta$ displacement and velocity updates on every quadratic
displacement trajectory `u(t) = c₀ + c₁ * t + c₂ * t ^ 2` (for arbitrary `β, γ`, including
`γ = 1 / 2`). -/
theorem newmark_exact_quadratic (β γ c₀ c₁ c₂ t dt : ℝ) :
    let u : ℝ → ℝ := fun s ↦ c₀ + c₁ * s + c₂ * s ^ 2
    newmarkDispNext β dt (u t) (deriv u t) (deriv (deriv u) t) (deriv (deriv u) (t + dt)) =
        u (t + dt) ∧
      newmarkVelNext γ dt (deriv u t) (deriv (deriv u) t) (deriv (deriv u) (t + dt)) =
        deriv u (t + dt) := by
  intro u
  have hu : u = fun s : ℝ ↦ c₀ + c₁ * s + c₂ * s ^ 2 + 0 * s ^ 3 := by ext s; dsimp [u]; ring
  obtain ⟨hd1, hd2⟩ := deriv_cubic_poly c₀ c₁ c₂ 0
  rw [hu, hd2, hd1, newmarkDispNext_def, newmarkVelNext_def]; simp only [smul_eq_mul]
  constructor <;> ring
/-- With `γ = 1 / 2`, `newmarkVelNext (1 / 2)` is exact on every cubic displacement trajectory. -/
theorem newmarkVelNext_half_exact_cubic (c₀ c₁ c₂ c₃ t dt : ℝ) :
    let u : ℝ → ℝ := fun s ↦ c₀ + c₁ * s + c₂ * s ^ 2 + c₃ * s ^ 3
    newmarkVelNext (1 / 2) dt (deriv u t) (deriv (deriv u) t) (deriv (deriv u) (t + dt)) =
      deriv u (t + dt) := by
  intro u; obtain ⟨hd1, hd2⟩ := deriv_cubic_poly c₀ c₁ c₂ c₃
  rw [show deriv (deriv u) = fun s ↦ 2 * c₂ + 6 * c₃ * s from hd2,
    show deriv u = fun s ↦ c₁ + 2 * c₂ * s + 3 * c₃ * s ^ 2 from hd1, newmarkVelNext_def]
  simp only [smul_eq_mul]; ring
/-- With `β = 1 / 6` (linear acceleration), `newmarkDispNext (1 / 6)` is exact on every cubic
displacement trajectory. -/
theorem newmarkDispNext_sixth_exact_cubic (c₀ c₁ c₂ c₃ t dt : ℝ) :
    let u : ℝ → ℝ := fun s ↦ c₀ + c₁ * s + c₂ * s ^ 2 + c₃ * s ^ 3
    newmarkDispNext (1 / 6) dt (u t) (deriv u t) (deriv (deriv u) t) (deriv (deriv u) (t + dt)) =
      u (t + dt) := by
  intro u; obtain ⟨hd1, hd2⟩ := deriv_cubic_poly c₀ c₁ c₂ c₃
  rw [show deriv (deriv u) = fun s ↦ 2 * c₂ + 6 * c₃ * s from hd2,
    show deriv u = fun s ↦ c₁ + 2 * c₂ * s + 3 * c₃ * s ^ 2 from hd1, newmarkDispNext_def]
  simp only [smul_eq_mul, u]; ring
end QuadratureAndTimeIntegration

/-! ### 4. Computation of Probability Moments and Variance Truncation Residual -/

section ProbabilityMoments
variable {Ξ : Type*} [MeasurableSpace Ξ] {μ : Measure Ξ}

/-- Spectral mean `z^0 = dualModeCLM Ψ 0 f` (`\eqref{eq1SolSpeApp1280}`). -/
noncomputable def spectralMean (Ψ : ℕ → Lp ℝ 2 μ) (f : Lp ℝ 2 μ) : ℝ := dualModeCLM Ψ 0 f
theorem spectralMean_def (Ψ : ℕ → Lp ℝ 2 μ) (f : Lp ℝ 2 μ) :
    spectralMean Ψ f = dualModeCLM Ψ 0 f := rfl
/-- Truncated order-`P` spectral variance partial sum
`∑_{j=1}^P ⟪Ψ_j, Ψ_j⟫_ℝ * (dualModeCLM Ψ j f)^2` (`\eqref{eq1SolSpeApp1290}`). -/
noncomputable def spectralVarSum (Ψ : ℕ → Lp ℝ 2 μ) (P : ℕ) (f : Lp ℝ 2 μ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 P, ⟪Ψ j, Ψ j⟫_ℝ * (dualModeCLM Ψ j f) ^ 2
theorem spectralVarSum_def (Ψ : ℕ → Lp ℝ 2 μ) (P : ℕ) (f : Lp ℝ 2 μ) :
    spectralVarSum Ψ P f = ∑ j ∈ Finset.Icc 1 P, ⟪Ψ j, Ψ j⟫_ℝ * (dualModeCLM Ψ j f) ^ 2 := rfl
/-- Nonnegativity of `spectralVarSum Ψ P f`. -/
theorem spectralVarSum_nonneg (Ψ : ℕ → Lp ℝ 2 μ) (P : ℕ) (f : Lp ℝ 2 μ) :
    0 ≤ spectralVarSum Ψ P f :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (real_inner_self_nonneg (x := Ψ j)) (sq_nonneg _)
/-- Exact expectation identity `\eqref{eq1SolSpeApp1280}`: on any probability space with a random
orthogonal family `Ψ`, `∫ x, f x ∂μ = dualModeCLM Ψ 0 f`. -/
theorem integral_eq_dualModeCLM_zero [IsProbabilityMeasure μ] {Ψ : ℕ → Lp ℝ 2 μ}
    (hΨ : IsRandomOrthogonalFamily Ψ) (f : Lp ℝ 2 μ) : ∫ x, f x ∂μ = dualModeCLM Ψ 0 f :=
  (dualModeCLM_zero_eq_integral hΨ f).symm
/-- The expectation of every truncated spectral expansion `spectralTrunc Ψ P f` equals the exact
zeroth mode `dualModeCLM Ψ 0 f`. -/
theorem integral_spectralTrunc_eq [IsProbabilityMeasure μ] {Ψ : ℕ → Lp ℝ 2 μ}
    (hΨ : IsRandomOrthogonalFamily Ψ) (P : ℕ) (f : Lp ℝ 2 μ) :
    ∫ x, spectralTrunc Ψ P f x ∂μ = dualModeCLM Ψ 0 f := by
  rw [integral_eq_dualModeCLM_zero hΨ (spectralTrunc Ψ P f), dualModeCLM_spectralTrunc hΨ 0 P f,
    ite_eq_left (Nat.zero_le P)]

private lemma variance_eq_norm_sq_sub_dualModeCLM_zero_sq [IsProbabilityMeasure μ]
    {Ψ : ℕ → Lp ℝ 2 μ} (hΨ : IsRandomOrthogonalFamily Ψ) (f : Lp ℝ 2 μ) :
    ProbabilityTheory.variance (f : Ξ → ℝ) μ = ‖f‖ ^ 2 - (dualModeCLM Ψ 0 f) ^ 2 := by
  rw [ProbabilityTheory.variance_eq_sub (Lp.memLp f), integral_eq_dualModeCLM_zero hΨ f]
  congr 1; rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [sq])

private lemma norm_sq_spectralTrunc [IsProbabilityMeasure μ] {Ψ : ℕ → Lp ℝ 2 μ}
    (hΨ : IsRandomOrthogonalFamily Ψ) (P : ℕ) (f : Lp ℝ 2 μ) :
    ‖spectralTrunc Ψ P f‖ ^ 2 = (dualModeCLM Ψ 0 f) ^ 2 + spectralVarSum Ψ P f := by
  rw [← real_inner_self_eq_norm_sq, spectralTrunc_def, sum_inner]
  have hterm : ∀ i ∈ Finset.range (P + 1),
      ⟪dualModeCLM Ψ i f • Ψ i, ∑ j ∈ Finset.range (P + 1), dualModeCLM Ψ j f • Ψ j⟫_ℝ =
        ⟪Ψ i, Ψ i⟫_ℝ * (dualModeCLM Ψ i f) ^ 2 := fun i hi ↦ by
    rw [inner_sum]
    have hinner : ∀ j ∈ Finset.range (P + 1),
        ⟪dualModeCLM Ψ i f • Ψ i, dualModeCLM Ψ j f • Ψ j⟫_ℝ =
          if i = j then ⟪Ψ i, Ψ i⟫_ℝ * (dualModeCLM Ψ i f) ^ 2 else 0 := fun j _ ↦ by
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        inner_eq_ite_of_isRandomOrthogonalFamily hΨ i j]
      split_ifs with h; · (subst h; ring)
      · rw [mul_zero, mul_zero]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq, ite_eq_left hi]
  rw [Finset.sum_congr rfl hterm]
  have hsplit : Finset.range (P + 1) = insert 0 (Finset.Icc 1 P) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Icc 1 P), hΨ.1, inner_rfsUnit_self μ,
    one_mul, spectralVarSum_def]

/-- **Exact variance of the order-`P` truncated expansion**: `Var[f^{[P]}] = spectralVarSum Ψ P f`.
-/
theorem variance_spectralTrunc_eq_spectralVarSum [IsProbabilityMeasure μ] {Ψ : ℕ → Lp ℝ 2 μ}
    (hΨ : IsRandomOrthogonalFamily Ψ) (P : ℕ) (f : Lp ℝ 2 μ) :
    ProbabilityTheory.variance (spectralTrunc Ψ P f : Ξ → ℝ) μ = spectralVarSum Ψ P f := by
  rw [variance_eq_norm_sq_sub_dualModeCLM_zero_sq hΨ (spectralTrunc Ψ P f),
    norm_sq_spectralTrunc hΨ P f, dualModeCLM_spectralTrunc hΨ 0 P f,
    ite_eq_left (Nat.zero_le P), add_sub_cancel_left]
/-- **Exact variance truncation residual**: `Var[f] - spectralVarSum Ψ P f` equals the squared
`L²` truncation error `‖f - spectralTrunc Ψ P f‖ ^ 2`. -/
theorem variance_sub_spectralVarSum_eq_norm_sq [IsProbabilityMeasure μ] {Ψ : ℕ → Lp ℝ 2 μ}
    (hΨ : IsRandomOrthogonalFamily Ψ) (P : ℕ) (f : Lp ℝ 2 μ) :
    ProbabilityTheory.variance (f : Ξ → ℝ) μ - spectralVarSum Ψ P f =
      ‖f - spectralTrunc Ψ P f‖ ^ 2 := by
  have horth : ⟪spectralTrunc Ψ P f, f - spectralTrunc Ψ P f⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal _ _).mp (sub_spectralTrunc_mem_orthogonal hΨ P f) _
      (spectralTrunc_mem_rfsSubspace Ψ P f)
  have hpyth : ‖f‖ ^ 2 = ‖spectralTrunc Ψ P f‖ ^ 2 + ‖f - spectralTrunc Ψ P f‖ ^ 2 := by
    have hsplit : f = spectralTrunc Ψ P f + (f - spectralTrunc Ψ P f) := by abel
    conv_lhs => rw [hsplit]
    rw [norm_add_sq_real, horth, mul_zero, add_zero]
  rw [variance_eq_norm_sq_sub_dualModeCLM_zero_sq hΨ f, hpyth, norm_sq_spectralTrunc hΨ P f]; ring
/-- **Characterization of exactness for `\eqref{eq1SolSpeApp1290}`**: `Var[f]` equals the order-`P`
partial sum `spectralVarSum Ψ P f` if and only if `f ∈ rfsSubspace Ψ P`. -/
theorem variance_eq_spectralVarSum_iff [IsProbabilityMeasure μ] {Ψ : ℕ → Lp ℝ 2 μ}
    (hΨ : IsRandomOrthogonalFamily Ψ) (P : ℕ) (f : Lp ℝ 2 μ) :
    ProbabilityTheory.variance (f : Ξ → ℝ) μ = spectralVarSum Ψ P f ↔ f ∈ rfsSubspace Ψ P := by
  rw [← sub_eq_zero, variance_sub_spectralVarSum_eq_norm_sq hΨ P f, sq_eq_zero_iff,
    norm_eq_zero, sub_eq_zero, eq_comm, spectralTrunc_eq_self_iff hΨ P f]
/-- **Parseval infinite-series variance identity**: for a complete random orthogonal basis `Ψ`, the
exact variance equals the unconditional sum of
`⟪Ψ (j + 1), Ψ (j + 1)⟫_ℝ * (dualModeCLM Ψ (j + 1) f)^2` over `j : ℕ`. -/
theorem hasSum_variance_of_isCompleteRandomBasis [IsProbabilityMeasure μ] {Ψ : ℕ → Lp ℝ 2 μ}
    (hΨ : IsCompleteRandomBasis Ψ) (f : Lp ℝ 2 μ) :
    HasSum (fun j : ℕ ↦ ⟪Ψ (j + 1), Ψ (j + 1)⟫_ℝ * (dualModeCLM Ψ (j + 1) f) ^ 2)
      (ProbabilityTheory.variance (f : Ξ → ℝ) μ) := by
  have hshift := (hasSum_nat_add_iff' (f := fun j ↦ ⟪Ψ j, Ψ j⟫_ℝ * (dualModeCLM Ψ j f) ^ 2) 1).mpr
    (hasSum_norm_sq_of_isCompleteRandomBasis hΨ f)
  rw [Finset.sum_range_one, hΨ.1.1, inner_rfsUnit_self μ, one_mul,
    ← variance_eq_norm_sq_sub_dualModeCLM_zero_sq hΨ.1 f] at hshift
  exact hshift
/-- **Discrepancy witness for `\eqref{eq1SolSpeApp1290}`**: on `uniformMeasure 340 460` with the
complete orthonormal Legendre basis `probLegendreLp 340 460`, for every truncation order `P : ℕ`
the mode `z = Ψ (P + 1)` satisfies `Var[z] = 1` while `spectralVarSum Ψ P z = 0`. -/
theorem exists_variance_ne_spectralVarSum (P : ℕ) :
    let μ := uniformMeasure (340 : ℝ) 460
    let Ψ := probLegendreLp 340 460 (by norm_num)
    IsProbabilityMeasure μ ∧ IsCompleteRandomBasis Ψ ∧
      ∃ z : Lp ℝ 2 μ,
        ProbabilityTheory.variance (z : ℝ → ℝ) μ = 1 ∧
        spectralVarSum Ψ P z = 0 ∧
        ProbabilityTheory.variance (z : ℝ → ℝ) μ ≠ spectralVarSum Ψ P z := by
  have hprob : IsProbabilityMeasure (uniformMeasure (340 : ℝ) 460) :=
    isProbabilityMeasure_uniformMeasure (by norm_num)
  have hbasis : IsCompleteRandomBasis (probLegendreLp 340 460 (by norm_num)) :=
    isCompleteRandomBasis_probLegendreLp 340 460 (by norm_num)
  have hvar : ProbabilityTheory.variance (probLegendreLp 340 460 (by norm_num) (P + 1) : ℝ → ℝ)
      (uniformMeasure (340 : ℝ) 460) = 1 := by
    rw [variance_eq_norm_sq_sub_dualModeCLM_zero_sq hbasis.1, norm_probLegendreLp,
      dualModeCLM_self_of_isRandomOrthogonalFamily hbasis.1 0 (P + 1),
      ite_eq_right (Nat.succ_ne_zero P).symm]; norm_num
  have hsum : spectralVarSum (probLegendreLp 340 460 (by norm_num)) P
      (probLegendreLp 340 460 (by norm_num) (P + 1)) = 0 := by
    rw [spectralVarSum_def]; refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_ne : j ≠ P + 1 := by have := (Finset.mem_Icc.mp hj).2; omega
    rw [dualModeCLM_self_of_isRandomOrthogonalFamily hbasis.1 j (P + 1), ite_eq_right hj_ne]; simp
  refine ⟨hprob, hbasis, probLegendreLp 340 460 (by norm_num) (P + 1), hvar, hsum, ?_⟩
  rw [hvar, hsum]; exact one_ne_zero
/-- Constant-in-time tensor-process witness in `↥(temporalSubalgebra 2 T) ⊗[ℝ] Lp ℝ 2 μ` for the
truncation discrepancy in `\eqref{eq1SolSpeApp1290}` at every time `t ∈ [0, T]`. -/
theorem exists_tensorProcess_variance_ne_spectralVarSum (T : ℝ) (P : ℕ) :
    let μ := uniformMeasure (340 : ℝ) 460
    let Ψ := probLegendreLp 340 460 (by norm_num)
    ∃ z : ↥(temporalSubalgebra 2 T) ⊗[ℝ] Lp ℝ 2 μ, ∀ t : temporalInterval T,
      ProbabilityTheory.variance (evalTensorProcess 2 T μ z t : ℝ → ℝ) μ = 1 ∧
        spectralVarSum Ψ P (evalTensorProcess 2 T μ z t) = 0 ∧
        ProbabilityTheory.variance (evalTensorProcess 2 T μ z t : ℝ → ℝ) μ ≠
          spectralVarSum Ψ P (evalTensorProcess 2 T μ z t) := by
  obtain ⟨_, _, w, hvar, hsum, hne⟩ := exists_variance_ne_spectralVarSum P
  refine ⟨(1 : ↥(temporalSubalgebra 2 T)) ⊗ₜ[ℝ] w, fun t ↦ ?_⟩
  have hev : evalTensorProcess 2 T (uniformMeasure (340 : ℝ) 460)
      ((1 : ↥(temporalSubalgebra 2 T)) ⊗ₜ[ℝ] w) t = w := by
    rw [evalTensorProcess_tmul]; exact one_smul ℝ w
  rw [hev]; exact ⟨hvar, hsum, hne⟩
end ProbabilityMoments

end Papers.arxiv_2105_10544
