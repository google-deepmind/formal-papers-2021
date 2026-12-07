module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Albeverio, Alexander K. Motovilov,
   "Optimal bounds on the speed of subspace evolution", arXiv:2111.05677v2,
   https://arxiv.org/abs/2111.05677, DOI: https://doi.org/10.1088/1751-8121/ac6bcf.
   Copyright © 2021 Sergio Albeverio, Alexander K. Motovilov (retained under CC BY 4.0,
   https://creativecommons.org/licenses/by/4.0/). Provided as-is without warranties
   (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Papers.arxiv_2111_05677.MaximalAngle
public import Papers.arxiv_2111_05677.ProjectionPath

/-!
# Energy Dispersion, Scalar-Shift Variance Identity, and Spectral-Width Bounds

This module formalizes state and subspace energy dispersions for (possibly unbounded) linear
operators on a complex Hilbert space `H`, the off-diagonal projection bounds relating `‖P₀ᗮ A f‖`
to the energy dispersion (including the one-dimensional pure-state equality), the scalar-shift
variance invariance identity for `T - c I`, and the spectral-width energy dispersion bounds for
bounded self-adjoint operators from Sections 1 and 3 of Sergio Albeverio and Alexander K. Motovilov,
*Optimal bounds on the speed of subspace evolution* (`arXiv:2111.05677v2`):

1. **State energy dispersion (`\label{DelE}`, eq. (1.4)) and subspace energy dispersion
   (`\label{DeltaIn}`, eq. (1.11); `\label{Delta}`, eq. (3.32); footnote `\label{pref2}`)**:
   `stateEnergyDispersion A f = √(‖A f‖ ^ 2 - ‖⟪A f, (f : H)⟫_ℂ‖ ^ 2)`, its real
   expectation form for symmetric and self-adjoint operators, phase invariance under unit scalars,
   `IsBoundedEnergyDispersion A P₀`, `subspaceEnergyDispersion A P₀`,
   subspace monotonicity, and vanishing characterizations on eigenvectors and eigen-like subspaces.
2. **Off-diagonal projection norm vs. energy dispersion (`\label{TPif}`, `\label{Py}`,
   `\label{TPif1}`, eqs. (3.35)–(3.37), and Remark 3.13 one-dimensional equality)**:
   `‖P₀ᗮ.starProjection (A f)‖ = √(‖A f‖ ^ 2 - ‖P₀.starProjection (A f)‖ ^ 2)`,
   `‖⟪y, f⟫_ℂ‖ ≤ ‖P₀.starProjection y‖` for unit `f ∈ P₀`,
   `‖P₀ᗮ.starProjection (A f)‖ ≤ stateEnergyDispersion A f`,
   homogeneous bounds by `subspaceEnergyDispersion A P₀ * ‖(f : H)‖`, and for `P₀ = ℂ ∙ ψ₀` with
   `‖(ψ₀ : H)‖ = 1`, exact equality
   `‖P₀ᗮ.starProjection (A f)‖ = stateEnergyDispersion A f = stateEnergyDispersion A ψ₀` and
   `subspaceEnergyDispersion A (Submodule.span ℂ {(ψ₀ : H)}) = stateEnergyDispersion A ψ₀`.
3. **Scalar-shift variance invariance (`\label{LTT}`, `\label{Id1}`, Proposition 3.15,
   eq. (3.40))**:
   for any linear operator `T`, scalar `c ∈ ℂ`, and unit vector `x ∈ T.domain`,
   `‖T x‖ ^ 2 - ‖⟪T x, (x : H)⟫_ℂ‖ ^ 2 =`
   `‖T x - c • (x : H)‖ ^ 2 - ‖⟪T x - c • (x : H), (x : H)⟫_ℂ‖ ^ 2`,
   together with its formulations for `T.subScalar c`, `T - c • id`, and bounded operators
   `T - c • ContinuousLinearMap.id ℂ H` and `T - algebraMap ℝ (H →L[ℂ] H) c`.
4. **Spectral-width variance bound (`\label{cMm}`, `\label{AMm}`, `\label{AAp}`, Lemma 3.16,
   eqs. (3.41)–(3.42)) and bounded self-adjoint subspace dispersion bound (`\label{Emima}`,
   `\label{DeltaB}`, `\label{EEmima}`, Theorem 3.18, eqs. (3.44), (3.47)–(3.48))**:
   `spectrumMin T = sInf (spectrum ℝ T)`,
   `spectrumMax T = sSup (spectrum ℝ T)`, compactness and nonemptiness of
   `spectrum ℝ T`, attainment of `IsLeast` and `IsGreatest`, the centered operator norm
   identity
   `‖T - algebraMap ℝ (H →L[ℂ] H) ((spectrumMin T + spectrumMax T) / 2)‖ =`
   `(spectrumMax T - spectrumMin T) / 2`, the variance bound
   `0 ≤ ‖T x‖ ^ 2 - (RCLike.re ⟪T x, x⟫_ℂ) ^ 2 ≤`
   `(1 / 4) * (spectrumMax T - spectrumMin T) ^ 2`
   for unit `x : H`, and the subspace dispersion bound
   `subspaceEnergyDispersion (T.toLinearMap.toPMap ⊤) P₀ ≤`
   `(spectrumMax T - spectrumMin T) / 2`.

All declarations live in `namespace Papers.arxiv_2111_05677`.

## Main declarations

* `stateEnergyDispersion`, `stateEnergyDispersion_def`,
  `stateEnergyDispersion_nonneg`, `sq_stateEnergyDispersion`,
  `isFormalAdjoint_im_inner_apply_self`,
  `isFormalAdjoint_norm_inner_apply_self_sq_eq_re_sq`,
  `isFormalAdjoint_stateEnergyDispersion_eq_sqrt_re`,
  `isFormalAdjoint_ofReal_stateEnergyDispersion_sq`,
  `stateEnergyDispersion_smul_of_norm_eq_one`,
  `stateEnergyDispersion_eq_norm_sub_inner_smul`,
  `stateEnergyDispersion_eq_zero_iff`.
* `IsBoundedEnergyDispersion`, `isBoundedEnergyDispersion_def`,
  `subspaceEnergyDispersion`, `subspaceEnergyDispersion_def`,
  `subspaceEnergyDispersion_nonneg`,
  `stateEnergyDispersion_le_subspaceEnergyDispersion`,
  `subspaceEnergyDispersion_le_iff`,
  `subspaceEnergyDispersion_mono`,
  `subspaceEnergyDispersion_eq_zero_iff`,
  `subspaceEnergyDispersion_eq_zero_of_forall_exists_smul`,
  `subspaceEnergyDispersion_eq_zero_of_isEigenSubspace`.
* `norm_starProjection_orthogonal_apply_eq_sqrt`,
  `norm_inner_le_norm_starProjection`,
  `norm_inner_apply_self_le_norm_starProjection`,
  `re_inner_apply_self_le_norm_starProjection`,
  `norm_starProjection_orthogonal_apply_le_stateEnergyDispersion`,
  `norm_starProjection_orthogonal_apply_le_subspaceEnergyDispersion`,
  `norm_starProjection_orthogonal_apply_le_subspaceEnergyDispersion_mul_norm`,
  `norm_starProjection_orthogonal_span_singleton_apply`,
  `stateEnergyDispersion_eq_of_mem_span_singleton`,
  `norm_starProjection_orthogonal_span_singleton_eq_stateEnergyDispersion`,
  `isBoundedEnergyDispersion_span_singleton`,
  `subspaceEnergyDispersion_span_singleton`.
* `norm_sq_sub_norm_inner_sq_eq_sub_smul`,
  `norm_apply_sq_sub_norm_inner_sq_eq_sub_smul`,
  `stateEnergyDispersion_subScalar`,
  `stateEnergyDispersion_sub_smul_id`,
  `isBoundedEnergyDispersion_subScalar_iff`,
  `subspaceEnergyDispersion_subScalar`,
  `norm_apply_sq_sub_norm_inner_sq_eq_sub_smul_id`,
  `norm_apply_sq_sub_norm_inner_sq_eq_sub_algebraMap`.
* `spectrumMin`, `spectrumMin_def`,
  `spectrumMax`, `spectrumMax_def`,
  `spectrumMin_mem_spectrum`,
  `spectrumMax_mem_spectrum`,
  `isLeast_spectrumMin`,
  `isGreatest_spectrumMax`,
  `spectrumMin_le_spectrumMax`,
  `norm_sub_algebraMap_spectrumMin_add_spectrumMax_div_two`,
  `norm_sub_smul_id_spectrumMin_add_spectrumMax_div_two`,
  `sub_re_inner_apply_self_sq_nonneg`,
  `norm_apply_sq_sub_re_inner_sq_le_quarter_spectrumMax_sub_spectrumMin_sq`,
  `norm_apply_sq_sub_norm_inner_sq_le_quarter_spectrumMax_sub_spectrumMin_sq`,
  `ofReal_norm_apply_sq_sub_inner_sq`,
  `stateEnergyDispersion_toPMap_top_le`,
  `isBoundedEnergyDispersion_toPMap_top`,
  `subspaceEnergyDispersion_toPMap_top_le_top`,
  `subspaceEnergyDispersion_toPMap_top_le`.

## Source correspondence

Cites `main.tex` (`arXiv:2111.05677v2`):
* `\label{DelE}` (eq. (1.4), lines 325–329):
  `stateEnergyDispersion`, `stateEnergyDispersion_def`,
  `sq_stateEnergyDispersion`,
  `isFormalAdjoint_stateEnergyDispersion_eq_sqrt_re`,
  `isFormalAdjoint_ofReal_stateEnergyDispersion_sq`.
* `\label{DeltaIn}` (eq. (1.11), lines 430–438), `\label{Delta}` (eq. (3.32), lines 1199–1204),
  and footnote `\label{pref2}` (lines 1212–1216):
  `IsBoundedEnergyDispersion`, `subspaceEnergyDispersion`,
  `subspaceEnergyDispersion_def`,
  `stateEnergyDispersion_le_subspaceEnergyDispersion`,
  `subspaceEnergyDispersion_eq_zero_iff`,
  `subspaceEnergyDispersion_eq_zero_of_isEigenSubspace`.
* `\label{TPif}`, `\label{Py}`, `\label{TPif1}` (eqs. (3.35)–(3.37), lines 1225–1241) and
  Remark 3.13 (lines 1270–1275):
  `norm_starProjection_orthogonal_apply_eq_sqrt`,
  `norm_inner_le_norm_starProjection`,
  `norm_inner_apply_self_le_norm_starProjection`,
  `re_inner_apply_self_le_norm_starProjection`,
  `norm_starProjection_orthogonal_apply_le_stateEnergyDispersion`,
  `norm_starProjection_orthogonal_span_singleton_eq_stateEnergyDispersion`,
  `isBoundedEnergyDispersion_span_singleton`,
  `subspaceEnergyDispersion_span_singleton`.
* `\label{LTT}`, `\label{Id1}` (Proposition 3.15, eq. (3.40), lines 1290–1300):
  `norm_apply_sq_sub_norm_inner_sq_eq_sub_smul`,
  `stateEnergyDispersion_subScalar`,
  `stateEnergyDispersion_sub_smul_id`,
  `norm_apply_sq_sub_norm_inner_sq_eq_sub_smul_id`.
* `\label{cMm}`, `\label{AMm}`, `\label{AAp}` (Lemma 3.16, eqs. (3.41)–(3.42), lines 1305–1331):
  `norm_sub_algebraMap_spectrumMin_add_spectrumMax_div_two`,
  `sub_re_inner_apply_self_sq_nonneg`,
  `norm_apply_sq_sub_re_inner_sq_le_quarter_spectrumMax_sub_spectrumMin_sq`,
  `norm_apply_sq_sub_norm_inner_sq_le_quarter_spectrumMax_sub_spectrumMin_sq`.
* `\label{Emima}`, `\label{DeltaB}`, `\label{EEmima}` (Theorem 3.18, eqs. (3.44), (3.47)–(3.48),
  lines 1342–1388):
  `spectrumMin`, `spectrumMax`,
  `isBoundedEnergyDispersion_toPMap_top`,
  `subspaceEnergyDispersion_toPMap_top_le_top`,
  `subspaceEnergyDispersion_toPMap_top_le`.

-/

@[expose] public section

noncomputable section

open Filter Topology Set
open scoped InnerProductSpace Pointwise

namespace Papers.arxiv_2111_05677

open LinearPMap

/-! ### Projection lower bound by an inner product with a unit vector in the subspace -/

section SubmoduleProjectionBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma starProjection_congr {K₁ K₂ : Submodule ℂ H}
    [K₁.HasOrthogonalProjection] [K₂.HasOrthogonalProjection] (h : K₁ = K₂) :
    K₁.starProjection = K₂.starProjection := by
  subst h
  rfl

/-- For any subspace `P₀` admitting an orthogonal projection, any unit vector `f ∈ P₀`
(`‖f‖ = 1`), and any `y : H`, `‖⟪y, f⟫_ℂ‖ ≤ ‖P₀.starProjection y‖` (`\label{Py}`, line 1230). -/
theorem norm_inner_le_norm_starProjection (P₀ : Submodule ℂ H) [P₀.HasOrthogonalProjection]
    {f : H} (hfP : f ∈ P₀) (hf1 : ‖f‖ = 1) (y : H) :
    ‖⟪y, f⟫_ℂ‖ ≤ ‖P₀.starProjection y‖ := by
  have hproj : P₀.starProjection f = f := P₀.starProjection_eq_self_iff.2 hfP
  have hinner : ⟪y, f⟫_ℂ = ⟪P₀.starProjection y, f⟫_ℂ := by
    conv_lhs => rw [← hproj]
    exact (P₀.inner_starProjection_left_eq_right y f).symm
  rw [hinner]
  calc ‖⟪P₀.starProjection y, f⟫_ℂ‖
      ≤ ‖P₀.starProjection y‖ * ‖f‖ := norm_inner_le_norm _ _
    _ = ‖P₀.starProjection y‖ := by rw [hf1, mul_one]

/-- Symmetric form of `norm_inner_le_norm_starProjection`: for any unit vector `f ∈ P₀`
and any `y : H`, `‖⟪f, y⟫_ℂ‖ ≤ ‖P₀.starProjection y‖`. -/
theorem norm_inner_le_norm_starProjection_right (P₀ : Submodule ℂ H) [P₀.HasOrthogonalProjection]
    {f : H} (hfP : f ∈ P₀) (hf1 : ‖f‖ = 1) (y : H) :
    ‖⟪f, y⟫_ℂ‖ ≤ ‖P₀.starProjection y‖ := by
  rw [norm_inner_symm]
  exact norm_inner_le_norm_starProjection P₀ hfP hf1 y

end SubmoduleProjectionBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ### Section 1 & Section 3: State energy dispersion and subspace energy dispersion -/

section EnergyDispersion

/-- The energy dispersion `ΔE = √(‖A f‖² - |⟪A f, f⟫|²)` of a partial linear operator
`A : H →ₗ.[ℂ] H` at a domain vector `f : A.domain` (`\label{DelE}`, eq. (1.4)). -/
def stateEnergyDispersion (A : H →ₗ.[ℂ] H) (f : A.domain) : ℝ :=
  √(‖A f‖ ^ 2 - ‖⟪A f, (f : H)⟫_ℂ‖ ^ 2)

/-- Definitional expansion of `stateEnergyDispersion`. -/
theorem stateEnergyDispersion_def (A : H →ₗ.[ℂ] H) (f : A.domain) :
    stateEnergyDispersion A f = √(‖A f‖ ^ 2 - ‖⟪A f, (f : H)⟫_ℂ‖ ^ 2) := rfl

/-- The state energy dispersion is always nonnegative. -/
theorem stateEnergyDispersion_nonneg (A : H →ₗ.[ℂ] H) (f : A.domain) :
    0 ≤ stateEnergyDispersion A f :=
  Real.sqrt_nonneg _

/-- At the zero domain vector, the state energy dispersion vanishes. -/
@[simp]
theorem stateEnergyDispersion_zero (A : H →ₗ.[ℂ] H) :
    stateEnergyDispersion A 0 = 0 := by
  simp [stateEnergyDispersion]

/-- For a unit vector `f ∈ A.domain` (`‖(f : H)‖ = 1`), `‖⟪A f, (f : H)⟫_ℂ‖ ≤ ‖A f‖` by the
Cauchy–Schwarz inequality. -/
theorem norm_inner_apply_self_le_norm_apply {A : H →ₗ.[ℂ] H} {f : A.domain}
    (hf : ‖(f : H)‖ = 1) : ‖⟪A f, (f : H)⟫_ℂ‖ ≤ ‖A f‖ := by
  calc ‖⟪A f, (f : H)⟫_ℂ‖ ≤ ‖A f‖ * ‖(f : H)‖ := norm_inner_le_norm _ _
    _ = ‖A f‖ := by rw [hf, mul_one]

/-- For a unit vector `f ∈ A.domain` (`‖(f : H)‖ = 1`), the variance radicand
`‖A f‖ ^ 2 - ‖⟪A f, (f : H)⟫_ℂ‖ ^ 2` is nonnegative. -/
theorem sub_norm_inner_apply_self_sq_nonneg {A : H →ₗ.[ℂ] H} {f : A.domain}
    (hf : ‖(f : H)‖ = 1) : 0 ≤ ‖A f‖ ^ 2 - ‖⟪A f, (f : H)⟫_ℂ‖ ^ 2 :=
  sub_nonneg.2 (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_apply_self_le_norm_apply hf) 2)

/-- For a unit vector `f ∈ A.domain` (`‖(f : H)‖ = 1`), the square of `stateEnergyDispersion A f`
equals `‖A f‖ ^ 2 - ‖⟪A f, (f : H)⟫_ℂ‖ ^ 2`. -/
theorem sq_stateEnergyDispersion {A : H →ₗ.[ℂ] H} {f : A.domain} (hf : ‖(f : H)‖ = 1) :
    stateEnergyDispersion A f ^ 2 = ‖A f‖ ^ 2 - ‖⟪A f, (f : H)⟫_ℂ‖ ^ 2 :=
  Real.sq_sqrt (sub_norm_inner_apply_self_sq_nonneg hf)

/-- The state energy dispersion is invariant under multiplication by a unit complex phase
`u ∈ ℂ` (`‖u‖ = 1`). -/
theorem stateEnergyDispersion_smul_of_norm_eq_one (A : H →ₗ.[ℂ] H) (f : A.domain)
    {u : ℂ} (hu : ‖u‖ = 1) :
    stateEnergyDispersion A (u • f) = stateEnergyDispersion A f := by
  have hnorm : ‖A (u • f)‖ = ‖A f‖ := by
    rw [A.map_smul, norm_smul, hu, one_mul]
  have hinner : ‖⟪A (u • f), ((u • f : A.domain) : H)⟫_ℂ‖ = ‖⟪A f, (f : H)⟫_ℂ‖ := by
    change ‖⟪A (u • f), u • (f : H)⟫_ℂ‖ = ‖⟪A f, (f : H)⟫_ℂ‖
    rw [A.map_smul, inner_smul_left, inner_smul_right, norm_mul, norm_mul,
      RCLike.norm_conj, hu, one_mul, one_mul]
  rw [stateEnergyDispersion_def, stateEnergyDispersion_def, hnorm, hinner]

/-- For a formally self-adjoint (symmetric) partial operator `A`, the expectation value
`⟪A f, (f : H)⟫_ℂ` has zero imaginary part. -/
theorem isFormalAdjoint_im_inner_apply_self {A : H →ₗ.[ℂ] H} (hA : A.IsFormalAdjoint A)
    (f : A.domain) : (⟪A f, (f : H)⟫_ℂ).im = 0 := by
  rw [hA f f]
  exact hA.im_inner_self_apply f

/-- For a formally self-adjoint partial operator `A`, `⟪A f, (f : H)⟫_ℂ` coincides with its real
part coerced to `ℂ`. -/
theorem isFormalAdjoint_coe_re_inner_apply_self {A : H →ₗ.[ℂ] H} (hA : A.IsFormalAdjoint A)
    (f : A.domain) : ((⟪A f, (f : H)⟫_ℂ).re : ℂ) = ⟪A f, (f : H)⟫_ℂ := by
  refine Complex.ext rfl ?_
  rw [Complex.ofReal_im, isFormalAdjoint_im_inner_apply_self hA f]

/-- For a formally self-adjoint partial operator `A`,
`‖⟪A f, (f : H)⟫_ℂ‖ = |RCLike.re ⟪A f, (f : H)⟫_ℂ|`. -/
theorem isFormalAdjoint_norm_inner_apply_self_eq_abs_re {A : H →ₗ.[ℂ] H}
    (hA : A.IsFormalAdjoint A) (f : A.domain) :
    ‖⟪A f, (f : H)⟫_ℂ‖ = |RCLike.re ⟪A f, (f : H)⟫_ℂ| := by
  rw [← isFormalAdjoint_coe_re_inner_apply_self hA f, Complex.norm_real]
  rfl

/-- For a formally self-adjoint partial operator `A`,
`‖⟪A f, (f : H)⟫_ℂ‖ ^ 2 = (RCLike.re ⟪A f, (f : H)⟫_ℂ) ^ 2`. -/
theorem isFormalAdjoint_norm_inner_apply_self_sq_eq_re_sq {A : H →ₗ.[ℂ] H}
    (hA : A.IsFormalAdjoint A) (f : A.domain) :
    ‖⟪A f, (f : H)⟫_ℂ‖ ^ 2 = (RCLike.re ⟪A f, (f : H)⟫_ℂ) ^ 2 := by
  rw [isFormalAdjoint_norm_inner_apply_self_eq_abs_re hA f, sq_abs]

/-- For a formally self-adjoint partial operator `A`, the state energy dispersion is
`√(‖A f‖ ^ 2 - (RCLike.re ⟪A f, (f : H)⟫_ℂ) ^ 2)` (`\label{DelE}`, eq. (1.4)). -/
theorem isFormalAdjoint_stateEnergyDispersion_eq_sqrt_re {A : H →ₗ.[ℂ] H}
    (hA : A.IsFormalAdjoint A) (f : A.domain) :
    stateEnergyDispersion A f = √(‖A f‖ ^ 2 - (RCLike.re ⟪A f, (f : H)⟫_ℂ) ^ 2) := by
  rw [stateEnergyDispersion_def, isFormalAdjoint_norm_inner_apply_self_sq_eq_re_sq hA f]

/-- For a formally self-adjoint partial operator `A` and unit vector `f ∈ A.domain`
(`‖(f : H)‖ = 1`), `(Complex.ofReal (stateEnergyDispersion A f)) ^ 2 =
(‖A f‖ : ℂ) ^ 2 - ⟪A f, (f : H)⟫_ℂ ^ 2` (`\label{DelE}`, eq. (1.4)). -/
theorem isFormalAdjoint_ofReal_stateEnergyDispersion_sq {A : H →ₗ.[ℂ] H}
    (hA : A.IsFormalAdjoint A) {f : A.domain} (hf : ‖(f : H)‖ = 1) :
    (Complex.ofReal (stateEnergyDispersion A f)) ^ 2 =
      (‖A f‖ : ℂ) ^ 2 - ⟪A f, (f : H)⟫_ℂ ^ 2 := by
  rw [← Complex.ofReal_pow, sq_stateEnergyDispersion hf,
    isFormalAdjoint_norm_inner_apply_self_sq_eq_re_sq hA f, Complex.ofReal_sub,
    Complex.ofReal_pow, Complex.ofReal_pow]
  congr 1
  exact congrArg (· ^ 2) (isFormalAdjoint_coe_re_inner_apply_self hA f)

private lemma im_inner_apply_self_of_isSelfAdjoint [CompleteSpace H] {A : H →ₗ.[ℂ] H}
    (hA : _root_.IsSelfAdjoint A) (f : A.domain) : (⟪A f, (f : H)⟫_ℂ).im = 0 :=
  isFormalAdjoint_im_inner_apply_self hA.isFormalAdjoint f

/-- For a self-adjoint operator `A`, `‖⟪A f, (f : H)⟫_ℂ‖ ^ 2 = (RCLike.re ⟪A f, (f : H)⟫_ℂ) ^ 2`. -/
theorem norm_inner_apply_self_sq_eq_re_sq_of_isSelfAdjoint [CompleteSpace H] {A : H →ₗ.[ℂ] H}
    (hA : _root_.IsSelfAdjoint A) (f : A.domain) :
    ‖⟪A f, (f : H)⟫_ℂ‖ ^ 2 = (RCLike.re ⟪A f, (f : H)⟫_ℂ) ^ 2 :=
  isFormalAdjoint_norm_inner_apply_self_sq_eq_re_sq hA.isFormalAdjoint f

/-- For a self-adjoint operator `A`,
`stateEnergyDispersion A f = √(‖A f‖ ^ 2 - (RCLike.re ⟪A f, (f : H)⟫_ℂ) ^ 2)`. -/
theorem stateEnergyDispersion_eq_sqrt_re_of_isSelfAdjoint [CompleteSpace H] {A : H →ₗ.[ℂ] H}
    (hA : _root_.IsSelfAdjoint A) (f : A.domain) :
    stateEnergyDispersion A f = √(‖A f‖ ^ 2 - (RCLike.re ⟪A f, (f : H)⟫_ℂ) ^ 2) :=
  isFormalAdjoint_stateEnergyDispersion_eq_sqrt_re hA.isFormalAdjoint f

/-- For a self-adjoint operator `A` and unit vector `f ∈ A.domain`,
`(Complex.ofReal (stateEnergyDispersion A f)) ^ 2 = (‖A f‖ : ℂ) ^ 2 - ⟪A f, (f : H)⟫_ℂ ^ 2`. -/
theorem ofReal_stateEnergyDispersion_sq_of_isSelfAdjoint [CompleteSpace H] {A : H →ₗ.[ℂ] H}
    (hA : _root_.IsSelfAdjoint A) {f : A.domain} (hf : ‖(f : H)‖ = 1) :
    (Complex.ofReal (stateEnergyDispersion A f)) ^ 2 =
      (‖A f‖ : ℂ) ^ 2 - ⟪A f, (f : H)⟫_ℂ ^ 2 :=
  isFormalAdjoint_ofReal_stateEnergyDispersion_sq hA.isFormalAdjoint hf

/-- Predicate asserting that the energy dispersion of `A` is bounded above on unit vectors of
`P₀ ⊓ A.domain` (`\label{Delta}`, eq. (3.32)). -/
def IsBoundedEnergyDispersion (A : H →ₗ.[ℂ] H) (P₀ : Submodule ℂ H) : Prop :=
  BddAbove ((fun f : A.domain ↦ stateEnergyDispersion A f) ''
    {f : A.domain | (f : H) ∈ P₀ ∧ ‖(f : H)‖ = 1})

/-- Definitional expansion of `IsBoundedEnergyDispersion`. -/
theorem isBoundedEnergyDispersion_def (A : H →ₗ.[ℂ] H) (P₀ : Submodule ℂ H) :
    IsBoundedEnergyDispersion A P₀ ↔
      BddAbove ((fun f : A.domain ↦ stateEnergyDispersion A f) ''
        {f : A.domain | (f : H) ∈ P₀ ∧ ‖(f : H)‖ = 1}) := Iff.rfl

/-- The subspace energy dispersion `ΔE_{P₀}` of `A` on a subspace `P₀`, defined as the supremum of
`stateEnergyDispersion A f` over all unit vectors `f ∈ P₀ ⊓ A.domain`
(`\label{DeltaIn}`, eq. (1.11); `\label{Delta}`, eq. (3.32)). -/
def subspaceEnergyDispersion (A : H →ₗ.[ℂ] H) (P₀ : Submodule ℂ H) : ℝ :=
  sSup ((fun f : A.domain ↦ stateEnergyDispersion A f) ''
    {f : A.domain | (f : H) ∈ P₀ ∧ ‖(f : H)‖ = 1})

/-- Definitional expansion of `subspaceEnergyDispersion`. -/
theorem subspaceEnergyDispersion_def (A : H →ₗ.[ℂ] H) (P₀ : Submodule ℂ H) :
    subspaceEnergyDispersion A P₀ =
      sSup ((fun f : A.domain ↦ stateEnergyDispersion A f) ''
        {f : A.domain | (f : H) ∈ P₀ ∧ ‖(f : H)‖ = 1}) := rfl

/-- The subspace energy dispersion `subspaceEnergyDispersion A P₀` is always nonnegative. -/
theorem subspaceEnergyDispersion_nonneg (A : H →ₗ.[ℂ] H) (P₀ : Submodule ℂ H) :
    0 ≤ subspaceEnergyDispersion A P₀ := by
  rw [subspaceEnergyDispersion_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨f, _, rfl⟩
  exact stateEnergyDispersion_nonneg A f

/-- On the trivial subspace `⊥`, `IsBoundedEnergyDispersion A ⊥` holds. -/
theorem isBoundedEnergyDispersion_bot (A : H →ₗ.[ℂ] H) :
    IsBoundedEnergyDispersion A ⊥ := by
  refine ⟨0, ?_⟩
  rintro _ ⟨f, ⟨hfP, hf1⟩, rfl⟩
  rw [Submodule.mem_bot] at hfP
  rw [hfP, norm_zero] at hf1
  exact False.elim (zero_ne_one hf1)

/-- On the trivial subspace `⊥`, the subspace energy dispersion is `0`. -/
@[simp]
theorem subspaceEnergyDispersion_bot (A : H →ₗ.[ℂ] H) :
    subspaceEnergyDispersion A ⊥ = 0 := by
  rw [subspaceEnergyDispersion_def]
  have hemp : {f : A.domain | (f : H) ∈ (⊥ : Submodule ℂ H) ∧ ‖(f : H)‖ = 1} = ∅ := by
    ext f
    simp only [mem_ofPred_eq, Submodule.mem_bot, mem_empty_iff_false, iff_false, not_and]
    intro h0
    rw [h0, norm_zero]
    exact zero_ne_one
  rw [hemp, image_empty, Real.sSup_empty]

/-- If `IsBoundedEnergyDispersion A P₀`, then every unit vector `f ∈ P₀ ⊓ A.domain` has state
energy dispersion at most `subspaceEnergyDispersion A P₀`. -/
theorem stateEnergyDispersion_le_subspaceEnergyDispersion {A : H →ₗ.[ℂ] H} {P₀ : Submodule ℂ H}
    (hBdd : IsBoundedEnergyDispersion A P₀) {f : A.domain}
    (hfP : (f : H) ∈ P₀) (hf1 : ‖(f : H)‖ = 1) :
    stateEnergyDispersion A f ≤ subspaceEnergyDispersion A P₀ :=
  le_csSup hBdd ⟨f, ⟨hfP, hf1⟩, rfl⟩

/-- A uniform upper bound on `stateEnergyDispersion A f` over all unit vectors `f ∈ P₀ ⊓ A.domain`
witnesses `IsBoundedEnergyDispersion A P₀`. -/
theorem isBoundedEnergyDispersion_of_forall_le {A : H →ₗ.[ℂ] H} {P₀ : Submodule ℂ H} (C : ℝ)
    (h : ∀ f : A.domain, (f : H) ∈ P₀ → ‖(f : H)‖ = 1 → stateEnergyDispersion A f ≤ C) :
    IsBoundedEnergyDispersion A P₀ := by
  refine ⟨C, ?_⟩
  rintro _ ⟨f, ⟨hfP, hf1⟩, rfl⟩
  exact h f hfP hf1

/-- Under `IsBoundedEnergyDispersion A P₀`, for any `C ≥ 0`, `subspaceEnergyDispersion A P₀ ≤ C`
if and only if `stateEnergyDispersion A f ≤ C` for all unit vectors `f ∈ P₀ ⊓ A.domain`. -/
theorem subspaceEnergyDispersion_le_iff {A : H →ₗ.[ℂ] H} {P₀ : Submodule ℂ H}
    (hBdd : IsBoundedEnergyDispersion A P₀) {C : ℝ} (hC : 0 ≤ C) :
    subspaceEnergyDispersion A P₀ ≤ C ↔
      ∀ f : A.domain, (f : H) ∈ P₀ → ‖(f : H)‖ = 1 → stateEnergyDispersion A f ≤ C := by
  constructor
  · intro hle f hfP hf1
    exact (stateEnergyDispersion_le_subspaceEnergyDispersion hBdd hfP hf1).trans hle
  · intro h
    rw [subspaceEnergyDispersion_def]
    by_cases hne :
        ((fun f : A.domain ↦ stateEnergyDispersion A f) ''
          {f : A.domain | (f : H) ∈ P₀ ∧ ‖(f : H)‖ = 1}).Nonempty
    · refine csSup_le hne ?_
      rintro _ ⟨f, ⟨hfP, hf1⟩, rfl⟩
      exact h f hfP hf1
    · rw [not_nonempty_iff_eq_empty.1 hne, Real.sSup_empty]
      exact hC

/-- If `C ≥ 0` bounds `stateEnergyDispersion A f` for all unit vectors `f ∈ P₀ ⊓ A.domain`, then
`subspaceEnergyDispersion A P₀ ≤ C`. -/
theorem subspaceEnergyDispersion_le_of_forall_le {A : H →ₗ.[ℂ] H} {P₀ : Submodule ℂ H}
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ f : A.domain, (f : H) ∈ P₀ → ‖(f : H)‖ = 1 → stateEnergyDispersion A f ≤ C) :
    subspaceEnergyDispersion A P₀ ≤ C :=
  (subspaceEnergyDispersion_le_iff (isBoundedEnergyDispersion_of_forall_le C h) hC).2 h

/-- Monotonicity of `IsBoundedEnergyDispersion`: if `P₀ ≤ P₁` and `A` has bounded energy dispersion
on `P₁`, then `A` has bounded energy dispersion on `P₀`. -/
theorem isBoundedEnergyDispersion_mono {A : H →ₗ.[ℂ] H} {P₀ P₁ : Submodule ℂ H}
    (hP : P₀ ≤ P₁) (hBdd : IsBoundedEnergyDispersion A P₁) :
    IsBoundedEnergyDispersion A P₀ := by
  refine BddAbove.mono (image_mono ?_) hBdd
  intro f hf
  exact ⟨hP hf.1, hf.2⟩

/-- Monotonicity of `subspaceEnergyDispersion`: if `P₀ ≤ P₁` and `IsBoundedEnergyDispersion A P₁`,
then `subspaceEnergyDispersion A P₀ ≤ subspaceEnergyDispersion A P₁`. -/
theorem subspaceEnergyDispersion_mono {A : H →ₗ.[ℂ] H} {P₀ P₁ : Submodule ℂ H}
    (hP : P₀ ≤ P₁) (hBdd : IsBoundedEnergyDispersion A P₁) :
    subspaceEnergyDispersion A P₀ ≤ subspaceEnergyDispersion A P₁ :=
  subspaceEnergyDispersion_le_of_forall_le (subspaceEnergyDispersion_nonneg A P₁)
    fun _ hfP hf1 ↦ stateEnergyDispersion_le_subspaceEnergyDispersion hBdd (hP hfP) hf1

end EnergyDispersion

/-! ### Section 3: Proposition 3.15 (`\label{LTT}`, `\label{Id1}`) and eigenvector
characterization -/

section ScalarShiftInvariance

/-- Vector-level scalar-shift variance identity: for any `y : H`, `c : ℂ`, and unit vector `x : H`
(`‖x‖ = 1`), `‖y‖ ^ 2 - ‖⟪y, x⟫_ℂ‖ ^ 2 = ‖y - c • x‖ ^ 2 - ‖⟪y - c • x, x⟫_ℂ‖ ^ 2`
(`\label{Id1}`, eq. (3.40)). -/
theorem norm_sq_sub_norm_inner_sq_eq_sub_smul (y : H) (c : ℂ) {x : H} (hx : ‖x‖ = 1) :
    ‖y‖ ^ 2 - ‖⟪y, x⟫_ℂ‖ ^ 2 = ‖y - c • x‖ ^ 2 - ‖⟪y - c • x, x⟫_ℂ‖ ^ 2 := by
  have hxx : ⟪x, x⟫_ℂ = 1 := by
    simp [inner_self_eq_norm_sq_to_K, hx]
  have h1 : ‖y - c • x‖ ^ 2 = ‖y‖ ^ 2 - 2 * RCLike.re (c * ⟪y, x⟫_ℂ) + ‖c‖ ^ 2 := by
    rw [@norm_sub_sq ℂ, inner_smul_right, norm_smul, hx, mul_one]
  have h2 : ‖⟪y - c • x, x⟫_ℂ‖ ^ 2 = ‖⟪y, x⟫_ℂ‖ ^ 2 - 2 * RCLike.re (c * ⟪y, x⟫_ℂ) + ‖c‖ ^ 2 := by
    rw [inner_sub_left, inner_smul_left, hxx, mul_one, @norm_sub_sq ℂ]
    have hre : RCLike.re ⟪⟪y, x⟫_ℂ, starRingEnd ℂ c⟫_ℂ = RCLike.re (c * ⟪y, x⟫_ℂ) := by
      simp only [RCLike.inner_apply, ← map_mul, RCLike.conj_re]
    rw [hre, RCLike.norm_conj]
  linarith

/-- **Proposition 3.15 (`\label{LTT}`, `\label{Id1}`, eq. (3.40))**: for any partial linear
operator `T : H →ₗ.[ℂ] H`, any scalar `c : ℂ`, and any unit vector `x ∈ T.domain`
(`‖(x : H)‖ = 1`),
`‖T x‖ ^ 2 - ‖⟪T x, (x : H)⟫_ℂ‖ ^ 2 =`
`‖T x - c • (x : H)‖ ^ 2 - ‖⟪T x - c • (x : H), (x : H)⟫_ℂ‖ ^ 2`. -/
theorem norm_apply_sq_sub_norm_inner_sq_eq_sub_smul (T : H →ₗ.[ℂ] H) (c : ℂ)
    {x : T.domain} (hx : ‖(x : H)‖ = 1) :
    ‖T x‖ ^ 2 - ‖⟪T x, (x : H)⟫_ℂ‖ ^ 2 =
      ‖T x - c • (x : H)‖ ^ 2 - ‖⟪T x - c • (x : H), (x : H)⟫_ℂ‖ ^ 2 :=
  norm_sq_sub_norm_inner_sq_eq_sub_smul (T x) c hx

/-- For any unit vector `x ∈ T.domain` (`‖(x : H)‖ = 1`) and scalar `c : ℂ`, the scalar-shifted
partial operator `T.subScalar c = T - c I` has the same state energy dispersion at `x` as `T`
(Proposition 3.15, `\label{LTT}`). -/
@[simp]
theorem stateEnergyDispersion_subScalar (T : H →ₗ.[ℂ] H) (c : ℂ)
    {x : T.domain} (hx : ‖(x : H)‖ = 1) :
    stateEnergyDispersion (T.subScalar c) ⟨(x : H), (T.subScalar_domain c).symm ▸ x.2⟩ =
      stateEnergyDispersion T x := by
  rw [stateEnergyDispersion_def, stateEnergyDispersion_def, subScalar_apply]
  exact congrArg Real.sqrt (norm_apply_sq_sub_norm_inner_sq_eq_sub_smul T c hx).symm

/-- Proposition 3.15 formulated with `T - c • (LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤`: for any unit
vector `x ∈ T.domain`, the state energy dispersion of
`T - c • (LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤` at `x` equals `stateEnergyDispersion T x`. -/
theorem stateEnergyDispersion_sub_smul_id (T : H →ₗ.[ℂ] H) (c : ℂ)
    {x : T.domain} (hx : ‖(x : H)‖ = 1) :
    stateEnergyDispersion (T - c • (LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤)
        ⟨(x : H), ⟨x.2, Submodule.mem_top⟩⟩ =
      stateEnergyDispersion T x := by
  rw [stateEnergyDispersion_def, stateEnergyDispersion_def]
  change √(‖T x - c • (x : H)‖ ^ 2 - ‖⟪T x - c • (x : H), (x : H)⟫_ℂ‖ ^ 2) =
    √(‖T x‖ ^ 2 - ‖⟪T x, (x : H)⟫_ℂ‖ ^ 2)
  exact congrArg Real.sqrt (norm_apply_sq_sub_norm_inner_sq_eq_sub_smul T c hx).symm

private lemma image_stateEnergyDispersion_subScalar (T : H →ₗ.[ℂ] H) (P₀ : Submodule ℂ H) (c : ℂ) :
    (fun f : (T.subScalar c).domain ↦ stateEnergyDispersion (T.subScalar c) f) ''
      {f : (T.subScalar c).domain | (f : H) ∈ P₀ ∧ ‖(f : H)‖ = 1} =
    (fun f : T.domain ↦ stateEnergyDispersion T f) ''
      {f : T.domain | (f : H) ∈ P₀ ∧ ‖(f : H)‖ = 1} := by
  ext r
  simp only [mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨f, ⟨hfP, hf1⟩, rfl⟩
    let f' : T.domain := ⟨(f : H), (T.subScalar_domain c) ▸ f.2⟩
    refine ⟨f', ⟨hfP, hf1⟩, ?_⟩
    exact (stateEnergyDispersion_subScalar T c (x := f') hf1).symm
  · rintro ⟨f, ⟨hfP, hf1⟩, rfl⟩
    refine ⟨⟨(f : H), (T.subScalar_domain c).symm ▸ f.2⟩, ⟨hfP, hf1⟩, ?_⟩
    exact stateEnergyDispersion_subScalar T c (x := f) hf1

/-- Scalar shifts `T.subScalar c` preserve `IsBoundedEnergyDispersion`. -/
@[simp]
theorem isBoundedEnergyDispersion_subScalar_iff (T : H →ₗ.[ℂ] H) (P₀ : Submodule ℂ H) (c : ℂ) :
    IsBoundedEnergyDispersion (T.subScalar c) P₀ ↔ IsBoundedEnergyDispersion T P₀ := by
  rw [isBoundedEnergyDispersion_def, isBoundedEnergyDispersion_def,
    image_stateEnergyDispersion_subScalar]

/-- Scalar shifts `T.subScalar c` leave the subspace energy dispersion unchanged. -/
@[simp]
theorem subspaceEnergyDispersion_subScalar (T : H →ₗ.[ℂ] H) (P₀ : Submodule ℂ H) (c : ℂ) :
    subspaceEnergyDispersion (T.subScalar c) P₀ = subspaceEnergyDispersion T P₀ := by
  rw [subspaceEnergyDispersion_def, subspaceEnergyDispersion_def,
    image_stateEnergyDispersion_subScalar]

/-- For any unit vector `f ∈ A.domain` (`‖(f : H)‖ = 1`), the state energy dispersion equals the
norm of the residual `A f - ⟪(f : H), A f⟫_ℂ • (f : H)`. -/
theorem stateEnergyDispersion_eq_norm_sub_inner_smul {A : H →ₗ.[ℂ] H} {f : A.domain}
    (hf : ‖(f : H)‖ = 1) :
    stateEnergyDispersion A f = ‖A f - ⟪(f : H), A f⟫_ℂ • (f : H)‖ := by
  have hff : ⟪(f : H), (f : H)⟫_ℂ = 1 := by
    simp [inner_self_eq_norm_sq_to_K, hf]
  have horth : ⟪A f - ⟪(f : H), A f⟫_ℂ • (f : H), (f : H)⟫_ℂ = 0 := by
    rw [inner_sub_left, inner_smul_left, hff, mul_one, inner_conj_symm, sub_self]
  rw [stateEnergyDispersion_def,
    norm_apply_sq_sub_norm_inner_sq_eq_sub_smul A ⟪(f : H), A f⟫_ℂ hf]
  simp [horth, Real.sqrt_sq (norm_nonneg _)]

/-- For a unit vector `f ∈ A.domain` (`‖(f : H)‖ = 1`), `stateEnergyDispersion A f = 0` if and only
if `f` is an eigenvector of `A` (with eigenvalue `⟪(f : H), A f⟫_ℂ`). -/
theorem stateEnergyDispersion_eq_zero_iff {A : H →ₗ.[ℂ] H} {f : A.domain}
    (hf : ‖(f : H)‖ = 1) :
    stateEnergyDispersion A f = 0 ↔ ∃ c : ℂ, A f = c • (f : H) := by
  rw [stateEnergyDispersion_eq_norm_sub_inner_smul hf, norm_eq_zero, sub_eq_zero]
  constructor
  · intro h
    exact ⟨⟪(f : H), A f⟫_ℂ, h⟩
  · rintro ⟨c, hc⟩
    have hff : ⟪(f : H), (f : H)⟫_ℂ = 1 := by
      simp [inner_self_eq_norm_sq_to_K, hf]
    have hc_eq : ⟪(f : H), A f⟫_ℂ = c := by
      rw [hc, inner_smul_right, hff, mul_one]
    rw [hc_eq, hc]

/-- Under `IsBoundedEnergyDispersion A P₀`, the subspace energy dispersion
`subspaceEnergyDispersion A P₀` vanishes if and only if every vector in `P₀ ⊓ A.domain` is mapped
by `A` to a scalar multiple of itself (footnote `\label{pref2}`, lines 1212–1216). -/
theorem subspaceEnergyDispersion_eq_zero_iff {A : H →ₗ.[ℂ] H} {P₀ : Submodule ℂ H}
    (hBdd : IsBoundedEnergyDispersion A P₀) :
    subspaceEnergyDispersion A P₀ = 0 ↔
      ∀ f : A.domain, (f : H) ∈ P₀ → ∃ c : ℂ, A f = c • (f : H) := by
  have hle0 : subspaceEnergyDispersion A P₀ = 0 ↔ subspaceEnergyDispersion A P₀ ≤ 0 :=
    ⟨fun h ↦ h.le, fun h ↦ le_antisymm h (subspaceEnergyDispersion_nonneg A P₀)⟩
  rw [hle0, subspaceEnergyDispersion_le_iff hBdd le_rfl]
  constructor
  · intro h f hfP
    by_cases hf0 : (f : H) = 0
    · refine ⟨0, ?_⟩
      have hf0' : f = 0 := Subtype.ext hf0
      simp [hf0']
    · have hnorm_pos : 0 < ‖(f : H)‖ := norm_pos_iff.2 hf0
      set g : A.domain := (‖(f : H)‖ : ℂ)⁻¹ • f
      have hgP : (g : H) ∈ P₀ := P₀.smul_mem _ hfP
      have hg1 : ‖(g : H)‖ = 1 := by
        change ‖(‖(f : H)‖ : ℂ)⁻¹ • (f : H)‖ = 1
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le,
          inv_mul_cancel₀ hnorm_pos.ne']
      have hg0 : stateEnergyDispersion A g = 0 :=
        le_antisymm (h g hgP hg1) (stateEnergyDispersion_nonneg A g)
      obtain ⟨c, hc⟩ := (stateEnergyDispersion_eq_zero_iff hg1).1 hg0
      refine ⟨c, ?_⟩
      have hfg : f = (‖(f : H)‖ : ℂ) • g := by
        ext
        change (f : H) = (‖(f : H)‖ : ℂ) • (‖(f : H)‖ : ℂ)⁻¹ • (f : H)
        rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hnorm_pos.ne'), one_smul]
      rw [hfg, A.map_smul, hc]
      change (‖(f : H)‖ : ℂ) • c • (g : H) = c • ((‖(f : H)‖ : ℂ) • (g : H))
      rw [smul_comm]
  · intro h f hfP hf1
    rw [(stateEnergyDispersion_eq_zero_iff hf1).2 (h f hfP)]

/-- If every vector in `P₀ ⊓ A.domain` is scaled by `A`, then `IsBoundedEnergyDispersion A P₀`
holds and `subspaceEnergyDispersion A P₀ = 0`. -/
theorem subspaceEnergyDispersion_eq_zero_of_forall_exists_smul {A : H →ₗ.[ℂ] H}
    {P₀ : Submodule ℂ H}
    (h : ∀ f : A.domain, (f : H) ∈ P₀ → ∃ c : ℂ, A f = c • (f : H)) :
    IsBoundedEnergyDispersion A P₀ ∧ subspaceEnergyDispersion A P₀ = 0 := by
  have hBdd : IsBoundedEnergyDispersion A P₀ :=
    isBoundedEnergyDispersion_of_forall_le 0 fun f hfP hf1 ↦
      ((stateEnergyDispersion_eq_zero_iff hf1).2 (h f hfP)).le
  exact ⟨hBdd, (subspaceEnergyDispersion_eq_zero_iff hBdd).2 h⟩

/-- If `P₀ ⊓ A.domain` is an eigenspace of `A` with eigenvalue `c : ℂ` (footnote `\label{pref2}`,
lines 1212–1216), then `IsBoundedEnergyDispersion A P₀` and `subspaceEnergyDispersion A P₀ = 0`. -/
theorem subspaceEnergyDispersion_eq_zero_of_isEigenSubspace {A : H →ₗ.[ℂ] H}
    {P₀ : Submodule ℂ H} (c : ℂ)
    (h : ∀ f : A.domain, (f : H) ∈ P₀ → A f = c • (f : H)) :
    IsBoundedEnergyDispersion A P₀ ∧ subspaceEnergyDispersion A P₀ = 0 :=
  subspaceEnergyDispersion_eq_zero_of_forall_exists_smul fun f hfP ↦ ⟨c, h f hfP⟩

end ScalarShiftInvariance

/-! ### Section 3: Off-diagonal projection norm vs. energy dispersion and 1D equality -/

section OffDiagonalProjectionBounds

variable (A : H →ₗ.[ℂ] H) (P₀ : Submodule ℂ H) [P₀.HasOrthogonalProjection]

/-- **Equation (3.35) (`\label{TPif}`, lines 1226–1229)**: for every `f ∈ A.domain`,
`‖P₀ᗮ.starProjection (A f)‖ = √(‖A f‖ ^ 2 - ‖P₀.starProjection (A f)‖ ^ 2)`. -/
theorem norm_starProjection_orthogonal_apply_eq_sqrt (f : A.domain) :
    ‖P₀ᗮ.starProjection (A f)‖ = √(‖A f‖ ^ 2 - ‖P₀.starProjection (A f)‖ ^ 2) := by
  have hpyth := P₀.norm_sq_eq_add_norm_sq_starProjection (A f)
  have hsub : ‖A f‖ ^ 2 - ‖P₀.starProjection (A f)‖ ^ 2 = ‖P₀ᗮ.starProjection (A f)‖ ^ 2 := by
    linarith
  rw [hsub, Real.sqrt_sq (norm_nonneg _)]

variable {A P₀}

/-- **Equation (3.36) (`\label{Py}`, lines 1230–1235)**: for any unit vector
`f ∈ P₀ ⊓ A.domain` (`(f : H) ∈ P₀` and `‖(f : H)‖ = 1`),
`‖⟪A f, (f : H)⟫_ℂ‖ ≤ ‖P₀.starProjection (A f)‖`. -/
theorem norm_inner_apply_self_le_norm_starProjection {f : A.domain}
    (hfP : (f : H) ∈ P₀) (hf1 : ‖(f : H)‖ = 1) :
    ‖⟪A f, (f : H)⟫_ℂ‖ ≤ ‖P₀.starProjection (A f)‖ :=
  norm_inner_le_norm_starProjection P₀ hfP hf1 (A f)

/-- Real-part form of equation (3.36) (`\label{Py}`, line 1234): for any unit vector
`f ∈ P₀ ⊓ A.domain`, `RCLike.re ⟪A f, (f : H)⟫_ℂ ≤ ‖P₀.starProjection (A f)‖`. -/
theorem re_inner_apply_self_le_norm_starProjection {f : A.domain}
    (hfP : (f : H) ∈ P₀) (hf1 : ‖(f : H)‖ = 1) :
    RCLike.re ⟪A f, (f : H)⟫_ℂ ≤ ‖P₀.starProjection (A f)‖ :=
  (Complex.re_le_norm _).trans (norm_inner_apply_self_le_norm_starProjection hfP hf1)

/-- **Equation (3.37) (`\label{TPif1}`, lines 1237–1241)**: for any unit vector
`f ∈ P₀ ⊓ A.domain` (`(f : H) ∈ P₀` and `‖(f : H)‖ = 1`),
`‖P₀ᗮ.starProjection (A f)‖ ≤ stateEnergyDispersion A f`. -/
theorem norm_starProjection_orthogonal_apply_le_stateEnergyDispersion {f : A.domain}
    (hfP : (f : H) ∈ P₀) (hf1 : ‖(f : H)‖ = 1) :
    ‖P₀ᗮ.starProjection (A f)‖ ≤ stateEnergyDispersion A f := by
  rw [norm_starProjection_orthogonal_apply_eq_sqrt A P₀ f, stateEnergyDispersion_def]
  refine Real.sqrt_le_sqrt (sub_le_sub_left ?_ _)
  exact pow_le_pow_left₀ (norm_nonneg _)
    (norm_inner_apply_self_le_norm_starProjection hfP hf1) 2

/-- Block-operator form of equation (3.37) (`\label{TPif1}`): for any unit vector
`x ∈ (offDiagSubToOrthPMap A P₀).domain` (`‖(x : P₀)‖ = 1`),
`‖offDiagSubToOrthPMap A P₀ x‖ ≤ stateEnergyDispersion A ⟨(x : P₀), x.2⟩`. -/
theorem norm_offDiagSubToOrthPMap_apply_le_stateEnergyDispersion
    {x : (offDiagSubToOrthPMap A P₀).domain} (hx : ‖(x : P₀)‖ = 1) :
    ‖offDiagSubToOrthPMap A P₀ x‖ ≤ stateEnergyDispersion A ⟨(x : P₀), x.2⟩ := by
  rw [← Submodule.norm_coe, coe_offDiagSubToOrthPMap_apply]
  exact norm_starProjection_orthogonal_apply_le_stateEnergyDispersion (x : P₀).2 hx

/-- Under `IsBoundedEnergyDispersion A P₀`, for any unit vector `f ∈ P₀ ⊓ A.domain`,
`‖P₀ᗮ.starProjection (A f)‖ ≤ subspaceEnergyDispersion A P₀` (`\label{VHPbf2}`, eq. (3.39)). -/
theorem norm_starProjection_orthogonal_apply_le_subspaceEnergyDispersion
    (hBdd : IsBoundedEnergyDispersion A P₀) {f : A.domain}
    (hfP : (f : H) ∈ P₀) (hf1 : ‖(f : H)‖ = 1) :
    ‖P₀ᗮ.starProjection (A f)‖ ≤ subspaceEnergyDispersion A P₀ :=
  (norm_starProjection_orthogonal_apply_le_stateEnergyDispersion hfP hf1).trans
    (stateEnergyDispersion_le_subspaceEnergyDispersion hBdd hfP hf1)

/-- Homogeneous off-diagonal bound on `P₀ ⊓ A.domain` (`\label{VHPbf2}`, eq. (3.39)): under
`IsBoundedEnergyDispersion A P₀`, for every `f ∈ A.domain` with `(f : H) ∈ P₀`,
`‖P₀ᗮ.starProjection (A f)‖ ≤ subspaceEnergyDispersion A P₀ * ‖(f : H)‖`. -/
theorem norm_starProjection_orthogonal_apply_le_subspaceEnergyDispersion_mul_norm
    (hBdd : IsBoundedEnergyDispersion A P₀) {f : A.domain} (hfP : (f : H) ∈ P₀) :
    ‖P₀ᗮ.starProjection (A f)‖ ≤ subspaceEnergyDispersion A P₀ * ‖(f : H)‖ := by
  by_cases hf0 : (f : H) = 0
  · have hf0' : f = 0 := Subtype.ext hf0
    simp [hf0']
  · have hnorm_pos : 0 < ‖(f : H)‖ := norm_pos_iff.2 hf0
    set g : A.domain := (‖(f : H)‖ : ℂ)⁻¹ • f
    have hgP : (g : H) ∈ P₀ := P₀.smul_mem _ hfP
    have hg1 : ‖(g : H)‖ = 1 := by
      change ‖(‖(f : H)‖ : ℂ)⁻¹ • (f : H)‖ = 1
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le,
        inv_mul_cancel₀ hnorm_pos.ne']
    have hfg : f = (‖(f : H)‖ : ℂ) • g := by
      ext
      change (f : H) = (‖(f : H)‖ : ℂ) • (‖(f : H)‖ : ℂ)⁻¹ • (f : H)
      rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hnorm_pos.ne'), one_smul]
    calc ‖P₀ᗮ.starProjection (A f)‖
        = ‖P₀ᗮ.starProjection (A ((‖(f : H)‖ : ℂ) • g))‖ := by rw [← hfg]
      _ = ‖(‖(f : H)‖ : ℂ) • P₀ᗮ.starProjection (A g)‖ := by
          rw [A.map_smul, ContinuousLinearMap.map_smul]
      _ = ‖P₀ᗮ.starProjection (A g)‖ * ‖(f : H)‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le, mul_comm]
      _ ≤ subspaceEnergyDispersion A P₀ * ‖(f : H)‖ :=
          mul_le_mul_of_nonneg_right
            (norm_starProjection_orthogonal_apply_le_subspaceEnergyDispersion hBdd hgP hg1)
            hnorm_pos.le

/-- Homogeneous off-diagonal bound on all of `A.domain` under domain invariance
(`\label{VHPbf1}`–`\label{VHPbf2}`, eqs. (3.38)–(3.39)): if `A.domain` is invariant under
`P₀.starProjection` and `IsBoundedEnergyDispersion A P₀`, then for every `f ∈ A.domain`,
`‖P₀ᗮ.starProjection (A ⟨P₀.starProjection (f : H), hdom (f : H) f.2⟩)‖ ≤
  subspaceEnergyDispersion A P₀ * ‖(f : H)‖`. -/
theorem norm_starProjection_orthogonal_apply_starProjection_le_subspaceEnergyDispersion_mul_norm
    (hdom : ∀ f ∈ A.domain, P₀.starProjection f ∈ A.domain)
    (hBdd : IsBoundedEnergyDispersion A P₀) (f : A.domain) :
    ‖P₀ᗮ.starProjection (A ⟨P₀.starProjection (f : H), hdom (f : H) f.2⟩)‖ ≤
      subspaceEnergyDispersion A P₀ * ‖(f : H)‖ := by
  calc ‖P₀ᗮ.starProjection (A ⟨P₀.starProjection (f : H), hdom (f : H) f.2⟩)‖
      ≤ subspaceEnergyDispersion A P₀ * ‖P₀.starProjection (f : H)‖ :=
        norm_starProjection_orthogonal_apply_le_subspaceEnergyDispersion_mul_norm hBdd
          (P₀.starProjection_apply_mem (f : H))
    _ ≤ subspaceEnergyDispersion A P₀ * ‖(f : H)‖ :=
        mul_le_mul_of_nonneg_left (P₀.norm_starProjection_apply_le (f : H))
          (subspaceEnergyDispersion_nonneg A P₀)

/-- For a unit vector `f ∈ A.domain` (`‖(f : H)‖ = 1`), the orthogonal projection of `A f` onto
`(Submodule.span ℂ {(f : H)})ᗮ` has norm equal to `stateEnergyDispersion A f`. -/
theorem norm_starProjection_orthogonal_span_singleton_apply {f : A.domain}
    (hf1 : ‖(f : H)‖ = 1) :
    ‖(Submodule.span ℂ {(f : H)})ᗮ.starProjection (A f)‖ = stateEnergyDispersion A f := by
  simp [Submodule.starProjection_orthogonal_val, Submodule.starProjection_singleton,
    hf1, stateEnergyDispersion_eq_norm_sub_inner_smul hf1]

/-- **One-dimensional pure-state energy dispersion invariance (Remark 3.13, lines 1270–1275)**:
if `ψ₀ : A.domain` is a unit vector (`‖(ψ₀ : H)‖ = 1`), then for every unit vector
`f ∈ A.domain` in the one-dimensional subspace `Submodule.span ℂ {(ψ₀ : H)}`,
`stateEnergyDispersion A f = stateEnergyDispersion A ψ₀`. -/
theorem stateEnergyDispersion_eq_of_mem_span_singleton {ψ₀ f : A.domain}
    (hψ₀ : ‖(ψ₀ : H)‖ = 1) (hfP : (f : H) ∈ Submodule.span ℂ {(ψ₀ : H)})
    (hf1 : ‖(f : H)‖ = 1) :
    stateEnergyDispersion A f = stateEnergyDispersion A ψ₀ := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hfP
  have hnorm_c : ‖c‖ = 1 := by
    calc ‖c‖ = ‖c‖ * ‖(ψ₀ : H)‖ := by rw [hψ₀, mul_one]
      _ = ‖c • (ψ₀ : H)‖ := (norm_smul c (ψ₀ : H)).symm
      _ = ‖(f : H)‖ := by rw [hc]
      _ = 1 := hf1
  have hfc : f = c • ψ₀ := Subtype.ext hc.symm
  rw [hfc, stateEnergyDispersion_smul_of_norm_eq_one A ψ₀ hnorm_c]

/-- **One-dimensional equality in equation (3.37) (Remark 3.13, lines 1270–1275)**:
when `P₀ = Submodule.span ℂ {(ψ₀ : H)}` for a unit vector `ψ₀ : A.domain` (`‖(ψ₀ : H)‖ = 1`),
every unit vector `f ∈ P₀ ⊓ A.domain` satisfies
`‖P₀ᗮ.starProjection (A f)‖ = stateEnergyDispersion A f` and
`stateEnergyDispersion A f = stateEnergyDispersion A ψ₀`. -/
theorem norm_starProjection_orthogonal_span_singleton_eq_stateEnergyDispersion
    {ψ₀ f : A.domain} (hψ₀ : ‖(ψ₀ : H)‖ = 1)
    (hfP : (f : H) ∈ Submodule.span ℂ {(ψ₀ : H)}) (hf1 : ‖(f : H)‖ = 1) :
    ‖(Submodule.span ℂ {(ψ₀ : H)})ᗮ.starProjection (A f)‖ = stateEnergyDispersion A f ∧
      stateEnergyDispersion A f = stateEnergyDispersion A ψ₀ := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hfP
  have hnorm_c : ‖c‖ = 1 := by
    calc ‖c‖ = ‖c‖ * ‖(ψ₀ : H)‖ := by rw [hψ₀, mul_one]
      _ = ‖c • (ψ₀ : H)‖ := (norm_smul c (ψ₀ : H)).symm
      _ = ‖(f : H)‖ := by rw [hc]
      _ = 1 := hf1
  have hc_ne : c ≠ 0 := by
    rintro rfl
    simp at hnorm_c
  have hspan : Submodule.span ℂ {(ψ₀ : H)} = Submodule.span ℂ {(f : H)} := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem]
      rw [Submodule.mem_span_singleton]
      refine ⟨c⁻¹, ?_⟩
      rw [← hc, inv_smul_smul₀ hc_ne]
    · rw [Submodule.span_singleton_le_iff_mem]
      exact hfP
  refine ⟨?_, stateEnergyDispersion_eq_of_mem_span_singleton hψ₀ hfP hf1⟩
  rw [starProjection_congr (congrArg Submodule.orthogonal hspan),
    norm_starProjection_orthogonal_span_singleton_apply hf1]

/-- For a one-dimensional subspace `Submodule.span ℂ {(ψ₀ : H)}` spanned by a unit vector
`ψ₀ ∈ A.domain` (`‖(ψ₀ : H)‖ = 1`), `IsBoundedEnergyDispersion A (Submodule.span ℂ {(ψ₀ : H)})`
holds automatically (Remark 3.13, lines 1270–1275). -/
theorem isBoundedEnergyDispersion_span_singleton (A : H →ₗ.[ℂ] H) {ψ₀ : A.domain}
    (hψ₀ : ‖(ψ₀ : H)‖ = 1) :
    IsBoundedEnergyDispersion A (Submodule.span ℂ {(ψ₀ : H)}) :=
  isBoundedEnergyDispersion_of_forall_le (stateEnergyDispersion A ψ₀) fun _ hfP hf1 ↦
    (stateEnergyDispersion_eq_of_mem_span_singleton hψ₀ hfP hf1).le

/-- **One-dimensional subspace energy dispersion identity (Remark 3.13, lines 1270–1275)**:
for a unit vector `ψ₀ ∈ A.domain` (`‖(ψ₀ : H)‖ = 1`), the subspace energy dispersion of
`Submodule.span ℂ {(ψ₀ : H)}` equals the state energy dispersion `stateEnergyDispersion A ψ₀`. -/
@[simp]
theorem subspaceEnergyDispersion_span_singleton (A : H →ₗ.[ℂ] H) {ψ₀ : A.domain}
    (hψ₀ : ‖(ψ₀ : H)‖ = 1) :
    subspaceEnergyDispersion A (Submodule.span ℂ {(ψ₀ : H)}) = stateEnergyDispersion A ψ₀ := by
  refine le_antisymm ?_ ?_
  · exact subspaceEnergyDispersion_le_of_forall_le (stateEnergyDispersion_nonneg A ψ₀)
      fun _ hfP hf1 ↦ (stateEnergyDispersion_eq_of_mem_span_singleton hψ₀ hfP hf1).le
  · exact stateEnergyDispersion_le_subspaceEnergyDispersion
      (isBoundedEnergyDispersion_span_singleton A hψ₀)
      (Submodule.mem_span_singleton_self (ψ₀ : H)) hψ₀

end OffDiagonalProjectionBounds

/-! ### Section 3: Bounded self-adjoint spectral-width bounds (Lemma 3.16 & Theorem 3.18) -/

section BoundedSpectralWidth

/-- Bounded-operator form of Proposition 3.15 (`\label{LTT}`, `\label{Id1}`, eq. (3.40)):
for any `T : H →L[ℂ] H`, `c : ℂ`, and unit vector `x : H` (`‖x‖ = 1`),
`‖T x‖ ^ 2 - ‖⟪T x, x⟫_ℂ‖ ^ 2 =
  ‖(T - c • ContinuousLinearMap.id ℂ H) x‖ ^ 2 -
    ‖⟪(T - c • ContinuousLinearMap.id ℂ H) x, x⟫_ℂ‖ ^ 2`. -/
theorem norm_apply_sq_sub_norm_inner_sq_eq_sub_smul_id (T : H →L[ℂ] H) (c : ℂ)
    {x : H} (hx : ‖x‖ = 1) :
    ‖T x‖ ^ 2 - ‖⟪T x, x⟫_ℂ‖ ^ 2 =
      ‖(T - c • ContinuousLinearMap.id ℂ H) x‖ ^ 2 -
        ‖⟪(T - c • ContinuousLinearMap.id ℂ H) x, x⟫_ℂ‖ ^ 2 := by
  simpa only [_root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.id_apply] using
    norm_sq_sub_norm_inner_sq_eq_sub_smul (T x) c hx

/-- The real algebra map `algebraMap ℝ (H →L[ℂ] H) c` coincides with
`(c : ℂ) • ContinuousLinearMap.id ℂ H`. -/
theorem algebraMap_real_eq_smul_id (c : ℝ) :
    algebraMap ℝ (H →L[ℂ] H) c = (c : ℂ) • ContinuousLinearMap.id ℂ H := by
  rw [Algebra.algebraMap_eq_smul_one, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl

/-- Real `algebraMap` form of Proposition 3.15 (`\label{LTT}`, `\label{Id1}`):
for any `T : H →L[ℂ] H`, `c : ℝ`, and unit vector `x : H` (`‖x‖ = 1`),
`‖T x‖ ^ 2 - ‖⟪T x, x⟫_ℂ‖ ^ 2 =
  ‖(T - algebraMap ℝ (H →L[ℂ] H) c) x‖ ^ 2 -
    ‖⟪(T - algebraMap ℝ (H →L[ℂ] H) c) x, x⟫_ℂ‖ ^ 2`. -/
theorem norm_apply_sq_sub_norm_inner_sq_eq_sub_algebraMap (T : H →L[ℂ] H) (c : ℝ)
    {x : H} (hx : ‖x‖ = 1) :
    ‖T x‖ ^ 2 - ‖⟪T x, x⟫_ℂ‖ ^ 2 =
      ‖(T - algebraMap ℝ (H →L[ℂ] H) c) x‖ ^ 2 -
        ‖⟪(T - algebraMap ℝ (H →L[ℂ] H) c) x, x⟫_ℂ‖ ^ 2 := by
  rw [algebraMap_real_eq_smul_id]
  exact norm_apply_sq_sub_norm_inner_sq_eq_sub_smul_id T (c : ℂ) hx

/-- If `T : H →L[ℂ] H` is self-adjoint and `c : ℝ`, then `T - algebraMap ℝ (H →L[ℂ] H) c` is
self-adjoint (`\label{cMm}`, line 1325). -/
theorem isSelfAdjoint_sub_algebraMap_real [CompleteSpace H] {T : H →L[ℂ] H}
    (hT : _root_.IsSelfAdjoint T) (c : ℝ) :
    _root_.IsSelfAdjoint (T - algebraMap ℝ (H →L[ℂ] H) c) :=
  hT.sub (IsSelfAdjoint.algebraMap (H →L[ℂ] H) (.all c))

/-- If `T : H →L[ℂ] H` is self-adjoint and `c : ℝ`, then
`T - (c : ℂ) • ContinuousLinearMap.id ℂ H` is self-adjoint. -/
theorem isSelfAdjoint_sub_ofReal_smul_id [CompleteSpace H] {T : H →L[ℂ] H}
    (hT : _root_.IsSelfAdjoint T) (c : ℝ) :
    _root_.IsSelfAdjoint (T - (c : ℂ) • ContinuousLinearMap.id ℂ H) := by
  rw [← algebraMap_real_eq_smul_id]
  exact isSelfAdjoint_sub_algebraMap_real hT c

/-- The lower spectral edge `E_min(T) = inf(spec(T))` of a bounded operator `T : H →L[ℂ] H`
(`\label{cMm}`, line 1313; `\label{Emima}`, eq. (3.44)). -/
def spectrumMin (T : H →L[ℂ] H) : ℝ :=
  sInf (spectrum ℝ T)

/-- Definitional expansion of `spectrumMin`. -/
theorem spectrumMin_def (T : H →L[ℂ] H) :
    spectrumMin T = sInf (spectrum ℝ T) := rfl

/-- The upper spectral edge `E_max(T) = sup(spec(T))` of a bounded operator `T : H →L[ℂ] H`
(`\label{cMm}`, line 1313; `\label{Emima}`, eq. (3.44)). -/
def spectrumMax (T : H →L[ℂ] H) : ℝ :=
  sSup (spectrum ℝ T)

/-- Definitional expansion of `spectrumMax`. -/
theorem spectrumMax_def (T : H →L[ℂ] H) :
    spectrumMax T = sSup (spectrum ℝ T) := rfl

private lemma isCompact_spectrum_real [CompleteSpace H] (T : H →L[ℂ] H) :
    IsCompact (spectrum ℝ T) :=
  spectrum.isCompact T

private lemma nonempty_spectrum_real [CompleteSpace H] [Nontrivial H] {T : H →L[ℂ] H}
    (hT : _root_.IsSelfAdjoint T) :
    (spectrum ℝ T).Nonempty :=
  ContinuousFunctionalCalculus.spectrum_nonempty T hT

/-- For any `r ∈ spectrum ℝ T`, `spectrumMin T ≤ r`. -/
theorem spectrumMin_le_of_mem_spectrum [CompleteSpace H] {T : H →L[ℂ] H} {r : ℝ}
    (hr : r ∈ spectrum ℝ T) : spectrumMin T ≤ r :=
  csInf_le (isCompact_spectrum_real T).bddBelow hr

/-- For any `r ∈ spectrum ℝ T`, `r ≤ spectrumMax T`. -/
theorem le_spectrumMax_of_mem_spectrum [CompleteSpace H] {T : H →L[ℂ] H} {r : ℝ}
    (hr : r ∈ spectrum ℝ T) : r ≤ spectrumMax T :=
  le_csSup (isCompact_spectrum_real T).bddAbove hr

/-- For a bounded self-adjoint operator `T` on a nontrivial Hilbert space, `spectrumMin T` belongs
to `spectrum ℝ T` (`\label{Emima}`, eq. (3.44)). -/
theorem spectrumMin_mem_spectrum [CompleteSpace H] [Nontrivial H] {T : H →L[ℂ] H}
    (hT : _root_.IsSelfAdjoint T) :
    spectrumMin T ∈ spectrum ℝ T :=
  (isCompact_spectrum_real T).sInf_mem (nonempty_spectrum_real hT)

/-- For a bounded self-adjoint operator `T` on a nontrivial Hilbert space, `spectrumMax T` belongs
to `spectrum ℝ T` (`\label{Emima}`, eq. (3.44)). -/
theorem spectrumMax_mem_spectrum [CompleteSpace H] [Nontrivial H] {T : H →L[ℂ] H}
    (hT : _root_.IsSelfAdjoint T) :
    spectrumMax T ∈ spectrum ℝ T :=
  (isCompact_spectrum_real T).sSup_mem (nonempty_spectrum_real hT)

/-- For a bounded self-adjoint operator `T` on a nontrivial Hilbert space, `spectrumMin T` is the
least element of `spectrum ℝ T` (`\label{Emima}`, eq. (3.44)). -/
theorem isLeast_spectrumMin [CompleteSpace H] [Nontrivial H] {T : H →L[ℂ] H}
    (hT : _root_.IsSelfAdjoint T) :
    IsLeast (spectrum ℝ T) (spectrumMin T) :=
  (isCompact_spectrum_real T).isLeast_sInf (nonempty_spectrum_real hT)

/-- For a bounded self-adjoint operator `T` on a nontrivial Hilbert space, `spectrumMax T` is the
greatest element of `spectrum ℝ T` (`\label{Emima}`, eq. (3.44)). -/
theorem isGreatest_spectrumMax [CompleteSpace H] [Nontrivial H] {T : H →L[ℂ] H}
    (hT : _root_.IsSelfAdjoint T) :
    IsGreatest (spectrum ℝ T) (spectrumMax T) :=
  (isCompact_spectrum_real T).isGreatest_sSup (nonempty_spectrum_real hT)

/-- For a bounded self-adjoint operator `T`, `spectrumMin T ≤ spectrumMax T`. -/
theorem spectrumMin_le_spectrumMax [CompleteSpace H] {T : H →L[ℂ] H}
    (hT : _root_.IsSelfAdjoint T) :
    spectrumMin T ≤ spectrumMax T := by
  obtain (hsub | hnt) := subsingleton_or_nontrivial H
  · have : Subsingleton (H →L[ℂ] H) := inferInstance
    simp [spectrumMin, spectrumMax, spectrum.of_subsingleton]
  · exact le_spectrumMax_of_mem_spectrum (spectrumMin_mem_spectrum hT)

/-- **Centered self-adjoint operator norm identity (`\label{cMm}`, line 1325)**:
for a bounded self-adjoint operator `T : H →L[ℂ] H` and `c = (spectrumMin T + spectrumMax T) / 2`,
the shifted operator `T_c = T - algebraMap ℝ (H →L[ℂ] H) c` has operator norm
`‖T_c‖ = (spectrumMax T - spectrumMin T) / 2`. -/
theorem norm_sub_algebraMap_spectrumMin_add_spectrumMax_div_two [CompleteSpace H]
    {T : H →L[ℂ] H} (hT : _root_.IsSelfAdjoint T) :
    ‖T - algebraMap ℝ (H →L[ℂ] H) ((spectrumMin T + spectrumMax T) / 2)‖ =
      (spectrumMax T - spectrumMin T) / 2 := by
  obtain (hsub | hnt) := subsingleton_or_nontrivial H
  · have : Subsingleton (H →L[ℂ] H) := inferInstance
    rw [Subsingleton.elim (T - algebraMap ℝ (H →L[ℂ] H) ((spectrumMin T + spectrumMax T) / 2)) 0,
      norm_zero]
    simp [spectrumMin, spectrumMax, spectrum.of_subsingleton]
  · set c : ℝ := (spectrumMin T + spectrumMax T) / 2
    set Tc : H →L[ℂ] H := T - algebraMap ℝ (H →L[ℂ] H) c
    have hTc : _root_.IsSelfAdjoint Tc := isSelfAdjoint_sub_algebraMap_real hT c
    have hspec : spectrum ℝ Tc = spectrum ℝ T - {c} :=
      (spectrum.sub_singleton_eq T c).symm
    have hbound : ∀ r ∈ spectrum ℝ Tc, |r| ≤ (spectrumMax T - spectrumMin T) / 2 := by
      intro r hr
      rw [hspec, Set.mem_sub] at hr
      rcases hr with ⟨s, hs, y, hy, rfl⟩
      rw [Set.mem_singleton_iff] at hy
      subst hy
      have hmin : spectrumMin T ≤ s := spectrumMin_le_of_mem_spectrum hs
      have hmax : s ≤ spectrumMax T := le_spectrumMax_of_mem_spectrum hs
      rw [abs_le]
      dsimp only [c]
      constructor <;> linarith
    refine le_antisymm ?_ ?_
    · rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum Tc hTc with hmem | hmem
      · simpa only [abs_norm] using hbound ‖Tc‖ hmem
      · simpa only [abs_neg, abs_norm] using hbound (-‖Tc‖) hmem
    · have hM : spectrumMax T - c ∈ spectrum ℝ Tc := by
        rw [hspec]
        exact Set.sub_mem_sub (spectrumMax_mem_spectrum hT) (Set.mem_singleton c)
      have hle := spectrum.norm_le_norm_of_mem hM
      rw [Real.norm_eq_abs] at hle
      have hdiff : spectrumMax T - c = (spectrumMax T - spectrumMin T) / 2 := by
        dsimp [c]; ring
      linarith [le_abs_self (spectrumMax T - c)]

/-- Centered self-adjoint operator norm identity (`\label{cMm}`, line 1325) written with
`ContinuousLinearMap.id`:
`‖T - (((spectrumMin T + spectrumMax T) / 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ H‖ =
  (spectrumMax T - spectrumMin T) / 2`. -/
theorem norm_sub_smul_id_spectrumMin_add_spectrumMax_div_two [CompleteSpace H]
    {T : H →L[ℂ] H} (hT : _root_.IsSelfAdjoint T) :
    ‖T - (((spectrumMin T + spectrumMax T) / 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ H‖ =
      (spectrumMax T - spectrumMin T) / 2 := by
  rw [← algebraMap_real_eq_smul_id]
  exact norm_sub_algebraMap_spectrumMin_add_spectrumMax_div_two hT

/-- For a bounded self-adjoint operator `T : H →L[ℂ] H` and any `x : H`, `⟪T x, x⟫_ℂ` has zero
imaginary part. -/
theorem im_inner_apply_self_clm [CompleteSpace H] {T : H →L[ℂ] H}
    (hT : _root_.IsSelfAdjoint T) (x : H) :
    (⟪T x, x⟫_ℂ).im = 0 :=
  im_inner_apply_self_of_isSelfAdjoint (isSelfAdjoint_toPMap_top hT) ⟨x, Submodule.mem_top⟩

/-- For a bounded self-adjoint operator `T : H →L[ℂ] H` and any `x : H`,
`((⟪T x, x⟫_ℂ).re : ℂ) = ⟪T x, x⟫_ℂ`. -/
theorem coe_re_inner_apply_self_clm [CompleteSpace H] {T : H →L[ℂ] H}
    (hT : _root_.IsSelfAdjoint T) (x : H) :
    ((⟪T x, x⟫_ℂ).re : ℂ) = ⟪T x, x⟫_ℂ :=
  isFormalAdjoint_coe_re_inner_apply_self (isSelfAdjoint_toPMap_top hT).isFormalAdjoint
    ⟨x, Submodule.mem_top⟩

/-- For a bounded self-adjoint operator `T : H →L[ℂ] H` and any `x : H`,
`‖⟪T x, x⟫_ℂ‖ ^ 2 = (RCLike.re ⟪T x, x⟫_ℂ) ^ 2`. -/
theorem norm_inner_apply_self_sq_eq_re_sq_clm [CompleteSpace H] {T : H →L[ℂ] H}
    (hT : _root_.IsSelfAdjoint T) (x : H) :
    ‖⟪T x, x⟫_ℂ‖ ^ 2 = (RCLike.re ⟪T x, x⟫_ℂ) ^ 2 :=
  norm_inner_apply_self_sq_eq_re_sq_of_isSelfAdjoint (isSelfAdjoint_toPMap_top hT)
    ⟨x, Submodule.mem_top⟩

/-- Complex coercion of `‖T x‖ ^ 2 - (RCLike.re ⟪T x, x⟫_ℂ) ^ 2` for a bounded self-adjoint
operator `T : H →L[ℂ] H`:
`(Complex.ofReal ‖T x‖) ^ 2 - ⟪T x, x⟫_ℂ ^ 2 =
  Complex.ofReal (‖T x‖ ^ 2 - (RCLike.re ⟪T x, x⟫_ℂ) ^ 2)`. -/
theorem ofReal_norm_apply_sq_sub_inner_sq [CompleteSpace H] {T : H →L[ℂ] H}
    (hT : _root_.IsSelfAdjoint T) (x : H) :
    (Complex.ofReal ‖T x‖) ^ 2 - ⟪T x, x⟫_ℂ ^ 2 =
      Complex.ofReal (‖T x‖ ^ 2 - (RCLike.re ⟪T x, x⟫_ℂ) ^ 2) := by
  rw [Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_pow]
  congr 1
  exact congrArg (· ^ 2) (coe_re_inner_apply_self_clm hT x).symm

/-- **Equation (3.42) (`\label{AAp}`, line 1323)**: for a bounded self-adjoint operator
`T : H →L[ℂ] H` and any unit vector `x : H` (`‖x‖ = 1`),
`‖T x‖ ^ 2 - (RCLike.re ⟪T x, x⟫_ℂ) ^ 2 =
  ‖(T - algebraMap ℝ (H →L[ℂ] H) ((spectrumMin T + spectrumMax T) / 2)) x‖ ^ 2 -
    ‖⟪(T - algebraMap ℝ (H →L[ℂ] H) ((spectrumMin T + spectrumMax T) / 2)) x, x⟫_ℂ‖ ^ 2`. -/
theorem norm_apply_sq_sub_re_inner_sq_eq_sub_algebraMap_midpoint [CompleteSpace H]
    {T : H →L[ℂ] H} (hT : _root_.IsSelfAdjoint T) {x : H} (hx : ‖x‖ = 1) :
    ‖T x‖ ^ 2 - (RCLike.re ⟪T x, x⟫_ℂ) ^ 2 =
      ‖(T - algebraMap ℝ (H →L[ℂ] H) ((spectrumMin T + spectrumMax T) / 2)) x‖ ^ 2 -
        ‖⟪(T - algebraMap ℝ (H →L[ℂ] H) ((spectrumMin T + spectrumMax T) / 2)) x, x⟫_ℂ‖ ^ 2 := by
  rw [← norm_inner_apply_self_sq_eq_re_sq_clm hT x]
  exact norm_apply_sq_sub_norm_inner_sq_eq_sub_algebraMap T
    ((spectrumMin T + spectrumMax T) / 2) hx

/-- **Lemma 3.16, left inequality (`\label{cMm}`, `\label{AMm}`, eq. (3.41))**:
for a bounded self-adjoint operator `T : H →L[ℂ] H` and any unit vector `x : H` (`‖x‖ = 1`),
`0 ≤ ‖T x‖ ^ 2 - (RCLike.re ⟪T x, x⟫_ℂ) ^ 2`. -/
theorem sub_re_inner_apply_self_sq_nonneg [CompleteSpace H] {T : H →L[ℂ] H}
    (hT : _root_.IsSelfAdjoint T) {x : H} (hx : ‖x‖ = 1) :
    0 ≤ ‖T x‖ ^ 2 - (RCLike.re ⟪T x, x⟫_ℂ) ^ 2 := by
  rw [← norm_inner_apply_self_sq_eq_re_sq_clm hT x]
  exact sub_norm_inner_apply_self_sq_nonneg
    (A := T.toLinearMap.toPMap ⊤) (f := ⟨x, Submodule.mem_top⟩) hx

/-- **Lemma 3.16, right inequality in norm form (`\label{cMm}`, `\label{AMm}`, eq. (3.41))**:
for a bounded self-adjoint operator `T : H →L[ℂ] H` and any unit vector `x : H` (`‖x‖ = 1`),
`‖T x‖ ^ 2 - ‖⟪T x, x⟫_ℂ‖ ^ 2 ≤ (1 / 4) * (spectrumMax T - spectrumMin T) ^ 2`. -/
theorem norm_apply_sq_sub_norm_inner_sq_le_quarter_spectrumMax_sub_spectrumMin_sq [CompleteSpace H]
    {T : H →L[ℂ] H} (hT : _root_.IsSelfAdjoint T) {x : H} (hx : ‖x‖ = 1) :
    ‖T x‖ ^ 2 - ‖⟪T x, x⟫_ℂ‖ ^ 2 ≤ (1 / 4) * (spectrumMax T - spectrumMin T) ^ 2 := by
  set c : ℝ := (spectrumMin T + spectrumMax T) / 2
  set Tc : H →L[ℂ] H := T - algebraMap ℝ (H →L[ℂ] H) c
  have h1 : ‖T x‖ ^ 2 - ‖⟪T x, x⟫_ℂ‖ ^ 2 = ‖Tc x‖ ^ 2 - ‖⟪Tc x, x⟫_ℂ‖ ^ 2 :=
    norm_apply_sq_sub_norm_inner_sq_eq_sub_algebraMap T c hx
  have h2 : ‖Tc x‖ ^ 2 - ‖⟪Tc x, x⟫_ℂ‖ ^ 2 ≤ ‖Tc x‖ ^ 2 :=
    sub_le_self _ (sq_nonneg _)
  have h3 : ‖Tc x‖ ≤ (spectrumMax T - spectrumMin T) / 2 := by
    calc ‖Tc x‖ ≤ ‖Tc‖ * ‖x‖ := Tc.le_opNorm x
      _ = ‖Tc‖ := by rw [hx, mul_one]
      _ = (spectrumMax T - spectrumMin T) / 2 :=
        norm_sub_algebraMap_spectrumMin_add_spectrumMax_div_two hT
  have h4 : ‖Tc x‖ ^ 2 ≤ (1 / 4) * (spectrumMax T - spectrumMin T) ^ 2 := by
    calc ‖Tc x‖ ^ 2 ≤ ((spectrumMax T - spectrumMin T) / 2) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h3 2
      _ = (1 / 4) * (spectrumMax T - spectrumMin T) ^ 2 := by ring
  linarith

/-- **Lemma 3.16, right inequality (`\label{cMm}`, `\label{AMm}`, eq. (3.41))**:
for a bounded self-adjoint operator `T : H →L[ℂ] H` and any unit vector `x : H` (`‖x‖ = 1`),
`‖T x‖ ^ 2 - (RCLike.re ⟪T x, x⟫_ℂ) ^ 2 ≤ (1 / 4) * (spectrumMax T - spectrumMin T) ^ 2`. -/
theorem norm_apply_sq_sub_re_inner_sq_le_quarter_spectrumMax_sub_spectrumMin_sq [CompleteSpace H]
    {T : H →L[ℂ] H} (hT : _root_.IsSelfAdjoint T) {x : H} (hx : ‖x‖ = 1) :
    ‖T x‖ ^ 2 - (RCLike.re ⟪T x, x⟫_ℂ) ^ 2 ≤ (1 / 4) * (spectrumMax T - spectrumMin T) ^ 2 := by
  rw [← norm_inner_apply_self_sq_eq_re_sq_clm hT x]
  exact norm_apply_sq_sub_norm_inner_sq_le_quarter_spectrumMax_sub_spectrumMin_sq hT hx

/-- **Lemma 3.16, combined two-sided inequality (`\label{cMm}`, `\label{AMm}`, eq. (3.41))**:
for a bounded self-adjoint operator `T : H →L[ℂ] H` and any unit vector `x : H` (`‖x‖ = 1`),
`0 ≤ ‖T x‖ ^ 2 - (RCLike.re ⟪T x, x⟫_ℂ) ^ 2 ≤ (1 / 4) * (spectrumMax T - spectrumMin T) ^ 2`. -/
theorem norm_apply_sq_sub_re_inner_sq_bounds [CompleteSpace H] {T : H →L[ℂ] H}
    (hT : _root_.IsSelfAdjoint T) {x : H} (hx : ‖x‖ = 1) :
    0 ≤ ‖T x‖ ^ 2 - (RCLike.re ⟪T x, x⟫_ℂ) ^ 2 ∧
      ‖T x‖ ^ 2 - (RCLike.re ⟪T x, x⟫_ℂ) ^ 2 ≤ (1 / 4) * (spectrumMax T - spectrumMin T) ^ 2 :=
  ⟨sub_re_inner_apply_self_sq_nonneg hT hx,
    norm_apply_sq_sub_re_inner_sq_le_quarter_spectrumMax_sub_spectrumMin_sq hT hx⟩

/-- For a bounded self-adjoint operator `T : H →L[ℂ] H` and any unit vector `x : H` (`‖x‖ = 1`),
the state energy dispersion of `T.toLinearMap.toPMap ⊤` at `x` is at most
`(spectrumMax T - spectrumMin T) / 2` (Lemma 3.16, `\label{cMm}`). -/
theorem stateEnergyDispersion_toPMap_top_le [CompleteSpace H] {T : H →L[ℂ] H}
    (hT : _root_.IsSelfAdjoint T) {x : H} (hx : ‖x‖ = 1) :
    stateEnergyDispersion (T.toLinearMap.toPMap ⊤) ⟨x, Submodule.mem_top⟩ ≤
      (spectrumMax T - spectrumMin T) / 2 := by
  rw [stateEnergyDispersion_def]
  have hle : ‖(T.toLinearMap.toPMap ⊤) ⟨x, Submodule.mem_top⟩‖ ^ 2 -
      ‖⟪(T.toLinearMap.toPMap ⊤) ⟨x, Submodule.mem_top⟩, x⟫_ℂ‖ ^ 2 ≤
      ((spectrumMax T - spectrumMin T) / 2) ^ 2 := by
    calc ‖T x‖ ^ 2 - ‖⟪T x, x⟫_ℂ‖ ^ 2
        ≤ (1 / 4) * (spectrumMax T - spectrumMin T) ^ 2 :=
          norm_apply_sq_sub_norm_inner_sq_le_quarter_spectrumMax_sub_spectrumMin_sq hT hx
      _ = ((spectrumMax T - spectrumMin T) / 2) ^ 2 := by ring
  have hnonneg : 0 ≤ (spectrumMax T - spectrumMin T) / 2 := by
    linarith [spectrumMin_le_spectrumMax hT]
  exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq hnonneg)

/-- For a bounded self-adjoint operator `T : H →L[ℂ] H` and any subspace `P₀ : Submodule ℂ H`,
`IsBoundedEnergyDispersion (T.toLinearMap.toPMap ⊤) P₀` holds
(`\label{DeltaB}`, `\label{EEmima}`, eqs. (3.47)–(3.48)). -/
theorem isBoundedEnergyDispersion_toPMap_top [CompleteSpace H] {T : H →L[ℂ] H}
    (hT : _root_.IsSelfAdjoint T) (P₀ : Submodule ℂ H) :
    IsBoundedEnergyDispersion (T.toLinearMap.toPMap ⊤) P₀ :=
  isBoundedEnergyDispersion_of_forall_le ((spectrumMax T - spectrumMin T) / 2)
    fun _ _ hf1 ↦ stateEnergyDispersion_toPMap_top_le hT hf1

/-- **Equation (3.47) (`\label{DeltaB}`, lines 1375–1382)**: for a bounded self-adjoint operator
`T : H →L[ℂ] H` and any subspace `P₀ : Submodule ℂ H`, the subspace energy dispersion on `P₀` is
at most the full-space energy dispersion on `⊤`. -/
theorem subspaceEnergyDispersion_toPMap_top_le_top [CompleteSpace H] {T : H →L[ℂ] H}
    (hT : _root_.IsSelfAdjoint T) (P₀ : Submodule ℂ H) :
    subspaceEnergyDispersion (T.toLinearMap.toPMap ⊤) P₀ ≤
      subspaceEnergyDispersion (T.toLinearMap.toPMap ⊤) ⊤ :=
  subspaceEnergyDispersion_mono le_top (isBoundedEnergyDispersion_toPMap_top hT ⊤)

/-- **Equation (3.48) (`\label{EEmima}`, lines 1385–1388)**: for any bounded self-adjoint operator
`T : H →L[ℂ] H` and any subspace `P₀ : Submodule ℂ H`,
`subspaceEnergyDispersion (T.toLinearMap.toPMap ⊤) P₀ ≤
  (spectrumMax T - spectrumMin T) / 2`. -/
theorem subspaceEnergyDispersion_toPMap_top_le [CompleteSpace H] {T : H →L[ℂ] H}
    (hT : _root_.IsSelfAdjoint T) (P₀ : Submodule ℂ H) :
    subspaceEnergyDispersion (T.toLinearMap.toPMap ⊤) P₀ ≤
      (spectrumMax T - spectrumMin T) / 2 := by
  have hnonneg : 0 ≤ (spectrumMax T - spectrumMin T) / 2 := by
    linarith [spectrumMin_le_spectrumMax hT]
  exact subspaceEnergyDispersion_le_of_forall_le hnonneg
    fun _ _ hf1 ↦ stateEnergyDispersion_toPMap_top_le hT hf1

end BoundedSpectralWidth

end Papers.arxiv_2111_05677

end
