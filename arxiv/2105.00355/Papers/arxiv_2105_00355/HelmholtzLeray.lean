module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nelson Faustino, "On fractional
   semidiscrete Dirac operators of L\'evy-Leblond type", arXiv:2105.00355,
   https://arxiv.org/abs/2105.00355, DOI: https://doi.org/10.1002/mana.202100234. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_00355.Postscripts
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Papers.arxiv_2105_00355.SemigroupHeat

/-!
# Postscripts (Sections 5.2–5.3 and Figure 3): Function Spaces and Helmholtz–Leray Projections

Formalization of Sections 5.2 ("Function spaces"), 5.3 ("Towards Helmholtz–Leray type
decompositions"), and Figure 3 of Nelson Faustino, *On fractional semidiscrete Dirac operators of
Lévy-Leblond type* (`arXiv:2105.00355v2`), under standard Lean axioms:

* Canonical weighted lattice spaces `LpLattice` ($\ell_q(h\mathbb{Z}^n; E)$) and Brillouin zone
  spaces `LpBrillouin` ($L_p(Q_h; E)$).
* Positive mapping bounds: Riemann–Lebesgue $\ell_1 \to L_\infty$ bound
  `norm_discreteFourier_le_l1` and bounded continuous linear map `discreteFourierL2ToLpCLM` from
  $\ell_2(h\mathbb{Z}^n)$ into $L_p(Q_h)$ for $1 \le p \le 2$.
* Formal statement of the Section 5.2 $\ell_q \to L_p$ isometric-isomorphism conjecture
  `DiscreteFourierLpIsometricIsoConjecture`, together with refutations for $(q, p) = (2, 1)$
  (`discreteFourier_not_isometry_l2_to_lp_one`) and $(q, p) = (1, 1)$
  (`discreteFourier_not_isometry_l1_to_l1`) for every $n \ge 1$ and $h > 0$.
* Discrete Teodorescu operator `discreteTeodorescu` ($T_h = D_h (-\Delta_h)^{-1}$), coincidence
  with $D_h (-\Delta_h)^{-1}$ for $n \ge 3$, and right-inverse property $D_h T_h = I$ on $\ell_1$
  for $n \ge 2$.
* Discrete Helmholtz–Leray projection `helmholtzLerayProj` ($P_h = I - T_h D_h$), vanishing on
  $\ell_1$ (and triviality of $\ker D_h \cap \ell_1$), and properties **P1–P4** on
  $\mathcal{S}(h\mathbb{Z}^n; \mathbb{C} \otimes \mathcal{C}\ell_{n,n})$.
* Abstract module-level Helmholtz–Leray projection `abstractTeodorescu` / `abstractLerayProj`
  modeling all five nodes of Figure 3, proving **P1–P4**, direct-sum decomposition
  $M = \ker D \oplus \mathrm{im}(D G D)$, and concrete nontrivial witnesses with
  $\ker D \neq \{0\}$ and $P \neq 0$.

## Source correspondence

* Section 5.2 (`LevyLeblond_Preprint.tex:1029-1052`): `LpLattice`, `LpBrillouin`,
  `norm_discreteFourier_le_l1`, `discreteFourierL2ToLpCLM`,
  `DiscreteFourierLpIsometricIsoConjecture`, `discreteFourier_not_isometry_l2_to_lp_one`,
  `discreteFourier_not_isometry_l1_to_l1`.
* Section 5.3 (`LevyLeblond_Preprint.tex:1053-1080`): `discreteTeodorescu`,
  `discreteTeodorescu_eq_dirac_invLap`, `discreteDiracSpatial_discreteTeodorescu`,
  `helmholtzLerayProj`, `helmholtzLerayProj_eq_zero_of_summable`,
  `ker_discreteDiracSpatial_eq_zero_of_summable`, `helmholtzLerayProj_idem`,
  `discreteDiracSpatial_helmholtzLerayProj`, `helmholtzLerayProj_eq_self_of_ker`,
  `helmholtzLerayProj_discreteDiracSpatial`.
* Figure 3 (`LevyLeblond_Preprint.tex:1081-1104`): `abstractTeodorescu`, `abstractLerayProj`,
  `abstractTeodorescu_right_inv`, `abstractLerayProj_idem`, `abstractLerayProj_comp_D_left`,
  `abstractLerayProj_eq_self_of_ker`, `abstractLerayProj_comp_D_right`,
  `abstractLerayProj_apply_D_of_ker`, `abstractLerayProj_directSum`,
  `abstractLerayProj_nontrivial_witness`, `abstractLerayProj_finDim_witness`.
-/

public section
open scoped ComplexConjugate Topology ENNReal NNReal
namespace Papers.arxiv_2105_00355

open MeasureTheory Filter Set

private abbrev Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev ClN (n : ℕ) := ClComplex n n
private abbrev Lat (n : ℕ) (h : ℝ) := latticeSubgroup n h

/-! ### Section 5.2: Lattice $\ell_q$ and Brillouin Zone $L_p$ Function Spaces -/

/-- Weighted lattice $\ell_q$ space $\ell_q(h\mathbb{Z}^n; E)$ with respect to `latticeMeasure`. -/
abbrev LpLattice (n : ℕ) (h : ℝ) (q : ℝ≥0∞) (E : Type*) [NormedAddCommGroup E] : Type _ :=
  MeasureTheory.Lp E q (latticeMeasure n h)

/-- Brillouin-zone $L_p$ space $L_p(Q_h; E)$ with respect to restricted Lebesgue measure. -/
abbrev LpBrillouin (n : ℕ) (h : ℝ) (p : ℝ≥0∞) (E : Type*) [NormedAddCommGroup E] : Type _ :=
  MeasureTheory.Lp E p (Measure.restrict MeasureTheory.volume (brillouinZone n h))

private theorem norm_cexp_I_mul_real (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  simp [Complex.norm_exp]

/-- Riemann–Lebesgue $\ell_1 \to L_\infty$ bound:
$\|\mathcal{F}_h \Phi(\xi)\| \le (2\pi)^{-n/2} \sum_{x \in h\mathbb{Z}^n} h^n \|\Phi(x)\|$. -/
theorem norm_discreteFourier_le_l1 {n : ℕ} {h : ℝ} (hh : 0 ≤ h) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {Φ : latticeSubgroup n h → E}
    (hΦ : Summable (fun x ↦ ‖Φ x‖)) (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖discreteFourier h Φ ξ‖ ≤
      (2 * Real.pi) ^ (-((n : ℝ) / 2)) * ∑' x : latticeSubgroup n h, h ^ n * ‖Φ x‖ := by
  rw [tsum_mul_left, ← mul_assoc, Real.rpow_neg Real.two_pi_pos.le, inv_mul_eq_div]
  by_cases hξ : ξ ∈ brillouinZone n h
  · rw [discreteFourier_of_mem Φ hξ, discreteFourierPeriodic_def, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (pow_nonneg hh n) (Real.rpow_nonneg Real.two_pi_pos.le _))]
    refine mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm (hΦ.congr fun x ↦ by
      rw [norm_smul, norm_cexp_I_mul_real, one_mul])).trans_eq (tsum_congr fun x ↦ by
      rw [norm_smul, norm_cexp_I_mul_real, one_mul])) (by positivity)
  · rw [discreteFourier_of_notMem Φ hξ, norm_zero]
    exact mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ norm_nonneg _)

/-- Bounded $\mathbb{C}$-linear discrete Fourier transform $\ell_2(h\mathbb{Z}^n) \to L_p(Q_h)$
for $1 \le p \le 2$ and $h > 0$, obtained by composing the Plancherel equivalence
`discreteFourierL2Equiv` with the finite-measure inclusion $L_2(Q_h) \hookrightarrow L_p(Q_h)$. -/
noncomputable def discreteFourierL2ToLpCLM (n : ℕ) {h : ℝ} (hh : 0 < h) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp2 : p ≤ 2) :
    L2Lattice n h →L[ℂ] LpBrillouin n h p (ClComplex n n) := by
  let μQ := Measure.restrict (volume : Measure (Rn n)) (brillouinZone n h)
  have : IsFiniteMeasure μQ := instIsFiniteMeasureRestrictBrillouinZone n h
  let inclLin : L2Brillouin n h →ₗ[ℂ] LpBrillouin n h p (ClN n) :=
    { toFun := fun g ↦ ((Lp.memLp g).mono_exponent hp2).toLp g
      map_add' := fun f g ↦ by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (f + g)).mono_exponent hp2),
          Lp.coeFn_add f g, Lp.coeFn_add (((Lp.memLp f).mono_exponent hp2).toLp f)
            (((Lp.memLp g).mono_exponent hp2).toLp g),
          MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent hp2),
          MemLp.coeFn_toLp ((Lp.memLp g).mono_exponent hp2)] with ξ h1 h2 h3 h4 h5
        rw [h1, h2, h3, Pi.add_apply, Pi.add_apply, h4, h5]
      map_smul' := fun c f ↦ by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (c • f)).mono_exponent hp2),
          Lp.coeFn_smul c f, Lp.coeFn_smul c (((Lp.memLp f).mono_exponent hp2).toLp f),
          MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent hp2)] with ξ h1 h2 h3 h4
        rw [h1, h2, RingHom.id_apply, h3, Pi.smul_apply, Pi.smul_apply, h4] }
  let C : ℝ := (μQ Set.univ ^ (1 / p.toReal - 1 / (2 : ℝ≥0∞).toReal)).toReal
  let inclCLM : L2Brillouin n h →L[ℂ] LpBrillouin n h p (ClN n) :=
    inclLin.mkContinuous C fun g ↦ by
      have hg : MemLp g p μQ := (Lp.memLp g).mono_exponent hp2
      change ‖hg.toLp g‖ ≤ C * ‖g‖
      rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hg.coeFn_toLp, ← ENNReal.toReal_mul, mul_comm]
      have hp1 : 1 ≤ p := Fact.out
      have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne'
        (hp2.trans_lt (by norm_num)).ne
      have hp_le2 : p.toReal ≤ 2 := by simpa using ENNReal.toReal_mono (by norm_num) hp2
      have hexp_nn : 0 ≤ 1 / p.toReal - 1 / (2 : ℝ≥0∞).toReal := by
        rw [ENNReal.toReal_ofNat]
        exact sub_nonneg.mpr (one_div_le_one_div_of_le hp_pos hp_le2)
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.memLp g).eLpNorm_lt_top.ne
        (ENNReal.rpow_ne_top_of_nonneg hexp_nn (measure_ne_top μQ Set.univ)))
        (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp2 (Lp.aestronglyMeasurable g))
  exact inclCLM.comp (discreteFourierL2Equiv n hh).toContinuousLinearEquiv.toContinuousLinearMap

/-- `discreteFourierL2ToLpCLM` agrees almost everywhere on $Q_h$ with `discreteFourierL2Equiv`. -/
theorem discreteFourierL2ToLpCLM_coeFn_ae (n : ℕ) {h : ℝ} (hh : 0 < h) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp2 : p ≤ 2) (f : L2Lattice n h) :
    (discreteFourierL2ToLpCLM n hh hp2 f : EuclideanSpace ℝ (Fin n) → ClComplex n n)
      =ᵐ[Measure.restrict volume (brillouinZone n h)]
    (discreteFourierL2Equiv n hh f : EuclideanSpace ℝ (Fin n) → ClComplex n n) :=
  MemLp.coeFn_toLp ((Lp.memLp (discreteFourierL2Equiv n hh f)).mono_exponent hp2)

/-- On the discrete Schwartz class $\mathcal{S}(h\mathbb{Z}^n)$, `discreteFourierL2ToLpCLM` agrees
almost everywhere on $Q_h$ with the pointwise discrete Fourier transform `discreteFourier`. -/
theorem discreteFourierL2ToLpCLM_schwartz (n : ℕ) {h : ℝ} (hh : 0 < h) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp2 : p ≤ 2) (Φ : SchwartzLattice n h (ClComplex n n)) :
    (discreteFourierL2ToLpCLM n hh hp2 (schwartzToL2Lattice n hh Φ) :
        EuclideanSpace ℝ (Fin n) → ClComplex n n)
      =ᵐ[Measure.restrict volume (brillouinZone n h)]
    discreteFourier h Φ :=
  (discreteFourierL2ToLpCLM_coeFn_ae n hh hp2 _).trans (coeFn_discreteFourierL2Equiv_schwartz hh Φ)

/-- Conjectured $\ell_q(h\mathbb{Z}^n) \to L_p(Q_h)$ isometric isomorphism property for the
discrete Fourier transform (`LevyLeblond_Preprint.tex:1043-1049`). -/
def DiscreteFourierLpIsometricIsoConjecture (n : ℕ) (h : ℝ) (q p : ℝ≥0∞)
    [Fact (1 ≤ q)] [Fact (1 ≤ p)] : Prop :=
  ∃ e : LpLattice n h q (ClComplex n n) ≃ₗᵢ[ℂ] LpBrillouin n h p (ClComplex n n),
    ∀ Φ : SchwartzLattice n h (ClComplex n n), ∀ hΦ : MemLp Φ q (latticeMeasure n h),
      (e (hΦ.toLp Φ) : EuclideanSpace ℝ (Fin n) → ClComplex n n)
        =ᵐ[Measure.restrict volume (brillouinZone n h)] discreteFourier h Φ

theorem DiscreteFourierLpIsometricIsoConjecture_def (n : ℕ) (h : ℝ) (q p : ℝ≥0∞)
    [Fact (1 ≤ q)] [Fact (1 ≤ p)] :
    DiscreteFourierLpIsometricIsoConjecture n h q p =
      (∃ e : LpLattice n h q (ClComplex n n) ≃ₗᵢ[ℂ] LpBrillouin n h p (ClComplex n n),
        ∀ Φ : SchwartzLattice n h (ClComplex n n), ∀ hΦ : MemLp Φ q (latticeMeasure n h),
          (e (hΦ.toLp Φ) : EuclideanSpace ℝ (Fin n) → ClComplex n n)
            =ᵐ[Measure.restrict volume (brillouinZone n h)] discreteFourier h Φ) := by rfl

@[simp, grind =] theorem DiscreteFourierLpIsometricIsoConjecture_iff (n : ℕ) (h : ℝ) (q p : ℝ≥0∞)
    [Fact (1 ≤ q)] [Fact (1 ≤ p)] :
    DiscreteFourierLpIsometricIsoConjecture n h q p ↔
      ∃ e : LpLattice n h q (ClComplex n n) ≃ₗᵢ[ℂ] LpBrillouin n h p (ClComplex n n),
        ∀ Φ : SchwartzLattice n h (ClComplex n n), ∀ hΦ : MemLp Φ q (latticeMeasure n h),
          (e (hΦ.toLp Φ) : EuclideanSpace ℝ (Fin n) → ClComplex n n)
            =ᵐ[Measure.restrict volume (brillouinZone n h)] discreteFourier h Φ := Iff.rfl

private theorem norm_one_clN (n : ℕ) : ‖(1 : ClN n)‖ = 1 := by
  rw [norm_clComplex_eq, dagConj_one, one_mul, scalarPart_one, Complex.one_re, Real.sqrt_one]

private theorem norm_one_add_cexp_I (ω : ℝ) (hω1 : -Real.pi ≤ ω) (hω2 : ω ≤ Real.pi) :
    ‖(1 : ℂ) + Complex.exp (Complex.I * (ω : ℂ))‖ = 2 * Real.cos (ω / 2) := by
  have hcos_nn : 0 ≤ Real.cos (ω / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hsq : ‖(1 : ℂ) + Complex.exp (Complex.I * (ω : ℂ))‖ ^ 2 = (2 * Real.cos (ω / 2)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have he : Complex.exp (Complex.I * (ω : ℂ)) = Real.cos ω + Complex.I * Real.sin ω := by
      rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
    rw [he]
    simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.add_im,
      Complex.one_im, Complex.mul_im, one_mul, zero_add]
    have htrig : Real.cos ω = 2 * Real.cos (ω / 2) ^ 2 - 1 := by
      have h2 := Real.cos_two_mul (ω / 2); rw [show 2 * (ω / 2) = ω by ring] at h2; exact h2
    have hpyth := Real.sin_sq_add_cos_sq ω
    nlinarith
  have hsr := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by linarith)] at hsr

private theorem latticeStep_ne_zero {n : ℕ} {h : ℝ} (hh : 0 < h) (j : Fin n) :
    latticeStep n h j ≠ 0 := fun h0 ↦
  hh.ne' <| by simpa [latticeStep_def] using congrArg (fun x : Lat n h ↦ (x : Rn n).ofLp j) h0

private theorem setIntegral_cos_half_brillouinZone {n : ℕ} (hn : 1 ≤ n) {h : ℝ} (hh : 0 < h) :
    ∫ ξ in brillouinZone n h, (2 * Real.cos (h * ξ.ofLp ⟨0, hn⟩ / 2)) =
      (4 / Real.pi) * (2 * Real.pi / h) ^ n := by
  let j₀ : Fin n := ⟨0, hn⟩
  let I : Set ℝ := Set.Ioc (-Real.pi / h) (Real.pi / h)
  let f : Fin n → ℝ → ℝ := fun j t ↦ if j = j₀ then 2 * Real.cos (h * t / 2) else 1
  have hprod (x : Fin n → ℝ) : 2 * Real.cos (h * x j₀ / 2) = ∏ j : Fin n, f j (x j) := by
    rw [Finset.prod_eq_single j₀ (fun j _ hj ↦ by simp [f, hj]) (by simp)]; simp [f]
  have hQ : brillouinZone n h = WithLp.ofLp ⁻¹' (Set.univ.pi fun _ : Fin n ↦ I) := by
    ext ξ; simp [mem_brillouinZone_iff, I, neg_div]
  have hmp : MeasurePreserving (WithLp.ofLp : Rn n → Fin n → ℝ) volume volume :=
    PiLp.volume_preserving_ofLp (Fin n)
  have hstep1 : ∫ ξ in brillouinZone n h, (2 * Real.cos (h * ξ.ofLp j₀ / 2)) =
      ∫ x in Set.univ.pi (fun _ : Fin n ↦ I), ∏ j : Fin n, f j (x j) := by
    rw [hQ, show (∫ ξ in WithLp.ofLp ⁻¹' (Set.univ.pi fun _ : Fin n ↦ I),
        2 * Real.cos (h * ξ.ofLp j₀ / 2)) =
        ∫ x in Set.univ.pi (fun _ : Fin n ↦ I), (2 * Real.cos (h * x j₀ / 2)) from
      hmp.setIntegral_preimage_emb (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurableEmbedding
        (fun x : Fin n → ℝ ↦ 2 * Real.cos (h * x j₀ / 2)) _]
    exact setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) fun x _ ↦ hprod x
  rw [hstep1, show (volume : Measure (Fin n → ℝ)).restrict (Set.univ.pi fun _ : Fin n ↦ I) =
      Measure.pi (fun _ : Fin n ↦ volume.restrict I) from by
        rw [MeasureTheory.volume_pi, Measure.restrict_pi_pi],
    MeasureTheory.integral_fintype_prod_eq_prod (μ := fun _ : Fin n ↦ volume.restrict I) f]
  have hpi_h : 0 < Real.pi / h := div_pos Real.pi_pos hh
  have hI0 : ∫ t in I, (2 * Real.cos (h * t / 2)) = 8 / h := by
    have hle : -Real.pi / h ≤ Real.pi / h := by rw [neg_div]; linarith
    rw [show ∫ t in I, (2 * Real.cos (h * t / 2)) = ∫ t in (-Real.pi / h)..(Real.pi / h),
        (2 * Real.cos (h * t / 2)) from (intervalIntegral.integral_of_le hle).symm]
    have hderiv (t : ℝ) : HasDerivAt (fun s ↦ (4 / h) * Real.sin (h * s / 2))
        (2 * Real.cos (h * t / 2)) t := by
      have h1 : HasDerivAt (fun s ↦ h * s / 2) (h / 2) t := by
        simpa using (hasDerivAt_id t |>.const_mul h).div_const 2
      have h2 := (Real.hasDerivAt_sin (h * t / 2)).comp t h1 |>.const_mul (4 / h)
      simpa only [Function.comp_def, show (4 / h) * (Real.cos (h * t / 2) * (h / 2)) =
        2 * Real.cos (h * t / 2) by field_simp [hh.ne']; ring] using h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      show h * (Real.pi / h) / 2 = Real.pi / 2 by field_simp [hh.ne'],
      show h * (-Real.pi / h) / 2 = -(Real.pi / 2) by field_simp [hh.ne'],
      Real.sin_neg, Real.sin_pi_div_two]
    ring
  have hI1 : ∫ _ in I, (1 : ℝ) = 2 * Real.pi / h := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by rw [neg_div]; linarith)]
    ring
  rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ ∫ t in I, f j t) (Finset.mem_univ j₀),
    Finset.prod_congr rfl (g := fun _ ↦ 2 * Real.pi / h) fun j hj ↦ by
      have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
      simp only [f, hne, ite_false, hI1],
    Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ,
    Fintype.card_fin]
  simp only [f, ite_true, hI0]
  have hpow : (2 * Real.pi / h) ^ n = (2 * Real.pi / h) * (2 * Real.pi / h) ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  rw [hpow]; field_simp [hh.ne', Real.pi_ne_zero]; ring

private theorem l1_norm_discreteFourier_ratio {n : ℕ} (hn : 1 ≤ n) {h : ℝ} (hh : 0 < h) :
    let j₀ : Fin n := ⟨0, hn⟩
    let Φ₀ : SchwartzLattice n h (ClN n) := schwartzSingle n h 0 1
    let Φ₁ : SchwartzLattice n h (ClN n) :=
      schwartzSingle n h 0 1 + schwartzSingle n h (latticeStep n h j₀) 1
    (∫ ξ in brillouinZone n h, ‖discreteFourier h Φ₀ ξ‖) =
      (h ^ n / (2 * Real.pi) ^ ((n : ℝ) / 2)) * (2 * Real.pi / h) ^ n ∧
    (∫ ξ in brillouinZone n h, ‖discreteFourier h Φ₁ ξ‖) =
      (4 / Real.pi) * (∫ ξ in brillouinZone n h, ‖discreteFourier h Φ₀ ξ‖) := by
  intro j₀ Φ₀ Φ₁
  let c : ℝ := h ^ n / (2 * Real.pi) ^ ((n : ℝ) / 2)
  have hc : 0 < c := div_pos (pow_pos hh n) (Real.rpow_pos_of_pos Real.two_pi_pos _)
  have hstep_ne : latticeStep n h j₀ ≠ 0 := latticeStep_ne_zero hh j₀
  have hF0 (ξ : Rn n) (hξ : ξ ∈ brillouinZone n h) : ‖discreteFourier h Φ₀ ξ‖ = c := by
    rw [discreteFourier_of_mem _ hξ, discreteFourierPeriodic_def,
      tsum_eq_single (0 : Lat n h) fun z hz ↦ by simp [Φ₀, schwartzSingle_apply, hz]]
    simp [Φ₀, schwartzSingle_apply, norm_smul, norm_one_clN, c, abs_of_pos hh,
      abs_of_pos (Real.rpow_pos_of_pos Real.two_pi_pos _)]
  have hF1 (ξ : Rn n) (hξ : ξ ∈ brillouinZone n h) :
      ‖discreteFourier h Φ₁ ξ‖ = c * (2 * Real.cos (h * ξ.ofLp j₀ / 2)) := by
    have hsum : ∑' x : Lat n h, Complex.exp (Complex.I * (@inner ℝ (Rn n) _ (x : Rn n) ξ : ℂ)) •
        (Φ₁ x) = ((1 : ℂ) + Complex.exp (Complex.I * ((h * ξ.ofLp j₀ : ℝ) : ℂ))) • (1 : ClN n) := by
      rw [tsum_eq_sum (s := ({0, latticeStep n h j₀} : Finset (Lat n h))) fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
        simp [Φ₁, schwartzSingle_apply, hz.1, hz.2]]
      rw [Finset.sum_pair hstep_ne.symm]
      have hinner : @inner ℝ (Rn n) _ (latticeStep n h j₀ : Rn n) ξ = h * ξ.ofLp j₀ := by
        rw [PiLp.inner_apply, Finset.sum_eq_single j₀ (fun i _ hij ↦ by simp [hij]) (by simp)]
        simp [mul_comm]
      simp [Φ₁, schwartzSingle_apply, hstep_ne, hstep_ne.symm, hinner, add_smul]
    rw [discreteFourier_of_mem _ hξ, discreteFourierPeriodic_def, hsum, norm_smul, norm_smul,
      Complex.norm_real, Real.norm_of_nonneg hc.le, norm_one_clN, mul_one]
    have hm := mem_brillouinZone_iff.mp hξ j₀
    have hω1 : -Real.pi ≤ h * ξ.ofLp j₀ := by
      have := mul_le_mul_of_nonneg_left hm.1.le hh.le
      rwa [mul_neg, mul_div_cancel₀ _ hh.ne'] at this
    have hω2 : h * ξ.ofLp j₀ ≤ Real.pi := by
      have := mul_le_mul_of_nonneg_left hm.2 hh.le
      rwa [mul_div_cancel₀ _ hh.ne'] at this
    rw [norm_one_add_cexp_I _ hω1 hω2]
  have hI0 : ∫ ξ in brillouinZone n h, ‖discreteFourier h Φ₀ ξ‖ = c * (2 * Real.pi / h) ^ n := by
    rw [setIntegral_congr_fun (measurableSet_brillouinZone n h) hF0, setIntegral_const,
      smul_eq_mul, mul_comm, Measure.real, volume_brillouinZone n hh,
      ENNReal.toReal_ofReal (by positivity)]
  refine ⟨hI0, ?_⟩
  rw [setIntegral_congr_fun (measurableSet_brillouinZone n h) hF1, integral_const_mul,
    setIntegral_cos_half_brillouinZone hn hh, hI0]; ring

private theorem lp_one_norm_of_ae_eq {n : ℕ} {h : ℝ} {f : LpBrillouin n h 1 (ClN n)}
    {g : Rn n → ClN n} (hg : (f : Rn n → ClN n) =ᵐ[Measure.restrict volume (brillouinZone n h)] g) :
    ‖f‖ = ∫ ξ in brillouinZone n h, ‖g ξ‖ := by
  rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm, ← integral_norm_eq_lintegral_eNorm
    (Lp.aestronglyMeasurable f)]
  · exact integral_congr_ae (hg.mono fun ξ hξ ↦ congrArg norm hξ)
  · exact Lp.aestronglyMeasurable f

private theorem memLp_schwartz_lattice {n : ℕ} {h : ℝ} (hh : 0 < h) (q : ℝ≥0∞)
    (Φ : SchwartzLattice n h (ClN n)) (hq1 : q = 1 ∨ q = 2) :
    MemLp (Φ : Lat n h → ClN n) q (latticeMeasure n h) := by
  rcases hq1 with rfl | rfl
  · rw [memLp_one_iff_integrable, latticeMeasure_def, integrable_smul_measure
      (ENNReal.ofReal_ne_zero_iff.mpr (pow_pos hh n)) ENNReal.ofReal_ne_top, integrable_count_iff]
    exact Φ.rapid_decay'.summable_norm hh
  · exact (memLp_two_latticeMeasure_iff_summable hh).mpr (Φ.rapid_decay'.summable_norm_sq hh)

/-- Refutation of the Section 5.2 $(q, p) = (2, 1)$ isometric-isomorphism conjecture for every
$n \ge 1$ and $h > 0$: norm ratios on $\delta_0$ vs. $\delta_0 + \delta_{h e_1}$ give $\sqrt{2}$
in $\ell_2(h\mathbb{Z}^n)$ versus $4/\pi \neq \sqrt{2}$ in $L_1(Q_h)$. -/
theorem discreteFourier_not_isometry_l2_to_lp_one {n : ℕ} (hn : 1 ≤ n) {h : ℝ} (hh : 0 < h) :
    ¬ DiscreteFourierLpIsometricIsoConjecture n h 2 1 := by
  rintro ⟨e, he⟩
  let j₀ : Fin n := ⟨0, hn⟩
  let Φ₀ : SchwartzLattice n h (ClN n) := schwartzSingle n h 0 1
  let Φ₁ : SchwartzLattice n h (ClN n) :=
    schwartzSingle n h 0 1 + schwartzSingle n h (latticeStep n h j₀) 1
  have hstep_ne : latticeStep n h j₀ ≠ 0 := latticeStep_ne_zero hh j₀
  have hm0 := memLp_schwartz_lattice hh 2 Φ₀ (Or.inr rfl)
  have hm1 := memLp_schwartz_lattice hh 2 Φ₁ (Or.inr rfl)
  have hL2_0 : ‖hm0.toLp Φ₀‖ ^ 2 = h ^ n := by
    rw [norm_sq_L2Lattice_eq hh, tsum_eq_single (0 : Lat n h) fun z hz ↦ by
      rw [L2Lattice.coeFn_toLp_apply hh]; simp [Φ₀, schwartzSingle_apply, hz],
      L2Lattice.coeFn_toLp_apply hh]
    simp [Φ₀, schwartzSingle_apply, norm_one_clN]
  have hL2_1 : ‖hm1.toLp Φ₁‖ ^ 2 = 2 * h ^ n := by
    rw [norm_sq_L2Lattice_eq hh, tsum_eq_sum (s := ({0, latticeStep n h j₀} : Finset (Lat n h)))
      fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
        rw [L2Lattice.coeFn_toLp_apply hh]; simp [Φ₁, schwartzSingle_apply, hz.1, hz.2],
      Finset.sum_pair hstep_ne.symm, L2Lattice.coeFn_toLp_apply hh, L2Lattice.coeFn_toLp_apply hh]
    simp [Φ₁, schwartzSingle_apply, hstep_ne, hstep_ne.symm, norm_one_clN]; ring
  have hratio := l1_norm_discreteFourier_ratio hn hh
  have he0 : ‖e (hm0.toLp Φ₀)‖ = ∫ ξ in brillouinZone n h, ‖discreteFourier h Φ₀ ξ‖ :=
    lp_one_norm_of_ae_eq (he Φ₀ hm0)
  have he1 : ‖e (hm1.toLp Φ₁)‖ = ∫ ξ in brillouinZone n h, ‖discreteFourier h Φ₁ ξ‖ :=
    lp_one_norm_of_ae_eq (he Φ₁ hm1)
  have hI0_pos : 0 < ∫ ξ in brillouinZone n h, ‖discreteFourier h Φ₀ ξ‖ := by
    rw [hratio.1]; positivity
  have hsq : ((4 / Real.pi) * ∫ ξ in brillouinZone n h, ‖discreteFourier h Φ₀ ξ‖) ^ 2 =
      2 * (∫ ξ in brillouinZone n h, ‖discreteFourier h Φ₀ ξ‖) ^ 2 := by
    rw [← hratio.2, ← he1, ← he0, e.norm_map, e.norm_map, hL2_1, hL2_0]
  have hpi_sq : (4 / Real.pi) ^ 2 = 2 := by
    have hpos2 : 0 < (∫ ξ in brillouinZone n h, ‖discreteFourier h Φ₀ ξ‖) ^ 2 :=
      sq_pos_of_pos hI0_pos
    rw [mul_pow] at hsq
    exact mul_right_cancel₀ hpos2.ne' hsq
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hgt : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
  have heq : Real.pi ^ 2 = 8 := by
    rw [div_pow] at hpi_sq; field_simp [Real.pi_ne_zero] at hpi_sq; linarith
  linarith

/-- Refutation of the Section 5.2 $(q, p) = (1, 1)$ isometric-isomorphism conjecture for every
$n \ge 1$ and $h > 0$: norm ratios on $\delta_0$ vs. $\delta_0 + \delta_{h e_1}$ give $2$ in
$\ell_1(h\mathbb{Z}^n)$ versus $4/\pi \neq 2$ in $L_1(Q_h)$. -/
theorem discreteFourier_not_isometry_l1_to_l1 {n : ℕ} (hn : 1 ≤ n) {h : ℝ} (hh : 0 < h) :
    ¬ DiscreteFourierLpIsometricIsoConjecture n h 1 1 := by
  rintro ⟨e, he⟩
  let j₀ : Fin n := ⟨0, hn⟩
  let Φ₀ : SchwartzLattice n h (ClN n) := schwartzSingle n h 0 1
  let Φ₁ : SchwartzLattice n h (ClN n) :=
    schwartzSingle n h 0 1 + schwartzSingle n h (latticeStep n h j₀) 1
  have hstep_ne : latticeStep n h j₀ ≠ 0 := latticeStep_ne_zero hh j₀
  have hm0 := memLp_schwartz_lattice hh 1 Φ₀ (Or.inl rfl)
  have hm1 := memLp_schwartz_lattice hh 1 Φ₁ (Or.inl rfl)
  have hnorm_l1 (Φ : SchwartzLattice n h (ClN n)) (hm : MemLp (Φ : Lat n h → ClN n) 1
      (latticeMeasure n h)) : ‖hm.toLp Φ‖ = h ^ n * ∑' x : Lat n h, ‖Φ x‖ := by
    rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm,
      lintegral_congr_ae (hm.coeFn_toLp.mono fun _ hx ↦ by rw [hx]), latticeMeasure_def,
      lintegral_smul_measure, smul_eq_mul, lintegral_count, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    · congr 1
      rw [ENNReal.tsum_toReal_eq fun _ ↦ eNorm_ne_top]
      exact tsum_congr fun x ↦ by simp [eNorm_eq_nnNorm]
    · exact Lp.aestronglyMeasurable (hm.toLp Φ)
  have hL1_0 : ‖hm0.toLp Φ₀‖ = h ^ n := by
    rw [hnorm_l1, tsum_eq_single (0 : Lat n h) fun z hz ↦ by simp [Φ₀, schwartzSingle_apply, hz]]
    simp [Φ₀, schwartzSingle_apply, norm_one_clN]
  have hL1_1 : ‖hm1.toLp Φ₁‖ = 2 * h ^ n := by
    rw [hnorm_l1, tsum_eq_sum (s := ({0, latticeStep n h j₀} : Finset (Lat n h))) fun z hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      simp [Φ₁, schwartzSingle_apply, hz.1, hz.2], Finset.sum_pair hstep_ne.symm]
    simp [Φ₁, schwartzSingle_apply, hstep_ne, hstep_ne.symm, norm_one_clN]; ring
  have hratio := l1_norm_discreteFourier_ratio hn hh
  have he0 : ‖e (hm0.toLp Φ₀)‖ = ∫ ξ in brillouinZone n h, ‖discreteFourier h Φ₀ ξ‖ :=
    lp_one_norm_of_ae_eq (he Φ₀ hm0)
  have he1 : ‖e (hm1.toLp Φ₁)‖ = ∫ ξ in brillouinZone n h, ‖discreteFourier h Φ₁ ξ‖ :=
    lp_one_norm_of_ae_eq (he Φ₁ hm1)
  have hI0_pos : 0 < ∫ ξ in brillouinZone n h, ‖discreteFourier h Φ₀ ξ‖ := by
    rw [hratio.1]; positivity
  have heq : (4 / Real.pi) * (∫ ξ in brillouinZone n h, ‖discreteFourier h Φ₀ ξ‖) =
      2 * (∫ ξ in brillouinZone n h, ‖discreteFourier h Φ₀ ξ‖) := by
    rw [← hratio.2, ← he1, ← he0, e.norm_map, e.norm_map, hL1_1, hL1_0]
  have hpi2 : 4 / Real.pi = 2 := mul_right_cancel₀ hI0_pos.ne' heq
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  field_simp [Real.pi_ne_zero] at hpi2; linarith

/-! ### Section 5.3: Discrete Teodorescu Operator and Helmholtz–Leray Projection -/

/-- Discrete Teodorescu operator $T_h = D_h (-\Delta_h)^{-1}$ defined via the Fourier multiplier
$(d_h(\xi)^2)^{-1} d_h(\xi)$ (`LevyLeblond_Preprint.tex:1067`). -/
noncomputable def discreteTeodorescu {n : ℕ} (h : ℝ)
    (Φ : latticeSubgroup n h → ClComplex n n) (x : latticeSubgroup n h) : ClComplex n n :=
  discreteFourierInv h (fun ξ ↦
    ((laplacianSymbol h ξ)⁻¹ : ℂ) • (diracSymbolSpatial h ξ * discreteFourier h Φ ξ)) x

theorem discreteTeodorescu_def {n : ℕ} (h : ℝ) (Φ : latticeSubgroup n h → ClComplex n n)
    (x : latticeSubgroup n h) :
    discreteTeodorescu h Φ x = discreteFourierInv h (fun ξ ↦
      ((laplacianSymbol h ξ)⁻¹ : ℂ) • (diracSymbolSpatial h ξ * discreteFourier h Φ ξ)) x := by rfl

@[simp, grind =] theorem discreteTeodorescu_apply {n : ℕ} (h : ℝ)
    (Φ : latticeSubgroup n h → ClComplex n n) (x : latticeSubgroup n h) :
    discreteTeodorescu h Φ x = discreteFourierInv h (fun ξ ↦
      ((laplacianSymbol h ξ)⁻¹ : ℂ) • (diracSymbolSpatial h ξ * discreteFourier h Φ ξ)) x := by rfl

private theorem integrableOn_discreteFourier_hl {n : ℕ} {h : ℝ} (hh : 0 ≤ h)
    {Φ : Lat n h → ClN n} (hΦ : Summable (fun y ↦ ‖Φ y‖)) :
    IntegrableOn (discreteFourier h Φ) (brillouinZone n h) :=
  Integrable.of_bound
    (((continuous_discreteFourierPeriodic_of_summable h hΦ).continuousOn.aestronglyMeasurable
      (measurableSet_brillouinZone n h)).congr <| by
      filter_upwards [ae_restrict_mem (measurableSet_brillouinZone n h)] with ξ hξ
      exact (discreteFourier_of_mem Φ hξ).symm)
    ((2 * Real.pi) ^ (-((n : ℝ) / 2)) * ∑' x : Lat n h, h ^ n * ‖Φ x‖)
    (.of_forall fun ξ ↦ norm_discreteFourier_le_l1 hh hΦ ξ)

/-- For $n \ge 3$, $h > 0$, and $\Phi \in \ell_1(h\mathbb{Z}^n)$, the discrete Teodorescu operator
coincides with $D_h (-\Delta_h)^{-1} \Phi$. -/
theorem discreteTeodorescu_eq_dirac_invLap {n : ℕ} (hn : 3 ≤ n) {h : ℝ} (hh : 0 < h)
    {Φ : latticeSubgroup n h → ClComplex n n} (hΦ : Summable (fun y ↦ ‖Φ y‖))
    (x : latticeSubgroup n h) :
    discreteTeodorescu h Φ x = discreteDiracSpatial h (fractionalLaplacian h (-1) Φ) x := by
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hmeas_lap : Measurable (fun ξ : Rn n ↦ laplacianSymbol h ξ ^ (-1 : ℝ)) := by
    have hcont : Continuous (laplacianSymbol (n := n) h) := by
      rw [show laplacianSymbol (n := n) h = fun ξ ↦
          ∑ j : Fin n, (4 / h ^ 2) * Real.sin (h * ξ.ofLp j / 2) ^ 2 from
        funext (laplacianSymbol_def h)]
      exact continuous_finsetSum _ fun j _ ↦ by
        have : Continuous (fun ξ : Rn n ↦ ξ.ofLp j) := PiLp.continuous_apply 2 _ j; fun_prop
    exact hcont.measurable.pow_const (-1)
  have hint : IntegrableOn (fun ξ ↦ ((laplacianSymbol h ξ ^ (-1 : ℝ) : ℝ) : ℂ) •
      discreteFourier h Φ ξ) (brillouinZone n h) := by
    let M : ℝ := (2 * Real.pi) ^ (-((n : ℝ) / 2)) * ∑' y : Lat n h, h ^ n * ‖Φ y‖
    refine ((integrableOn_laplacianSymbol_rpow hh (by linarith : -(n : ℝ) / 2 < -1)).const_mul
      M).mono' ((Complex.continuous_ofReal.measurable.comp hmeas_lap).aestronglyMeasurable.smul
        (integrableOn_discreteFourier_hl hh.le hΦ).aestronglyMeasurable) (.of_forall fun ξ ↦ ?_)
    rw [norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (laplacianSymbol_nonneg h ξ) _), mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_discreteFourier_le_l1 hh.le hΦ ξ)
      (Real.rpow_nonneg (laplacianSymbol_nonneg h ξ) _)
  rw [show fractionalLaplacian h (-1) Φ = discreteFourierInv h (fun ξ ↦
        ((laplacianSymbol h ξ ^ (-1 : ℝ) : ℝ) : ℂ) • discreteFourier h Φ ξ) from
      funext fun y ↦ fractionalLaplacian_apply h (-1) Φ y,
    discreteDiracSpatial_discreteFourierInv hh hint x, discreteTeodorescu_def]
  refine discreteFourierInv_congr_ae (.of_forall fun ξ ↦ ?_) x
  rw [mul_smul_comm, Real.rpow_neg_one, Complex.ofReal_inv]

/-- Right-inverse property $D_h T_h = I$ on $\ell_1(h\mathbb{Z}^n)$ for $n \ge 2$ and $h > 0$
(`LevyLeblond_Preprint.tex:1067`). -/
theorem discreteDiracSpatial_discreteTeodorescu {n : ℕ} (hn : 2 ≤ n) {h : ℝ} (hh : 0 < h)
    {Φ : latticeSubgroup n h → ClComplex n n} (hΦ : Summable (fun y ↦ ‖Φ y‖))
    (x : latticeSubgroup n h) :
    discreteDiracSpatial h (discreteTeodorescu h Φ) x = Φ x := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hint : IntegrableOn (fun ξ ↦ ((laplacianSymbol h ξ)⁻¹ : ℂ) •
      (diracSymbolSpatial h ξ * discreteFourier h Φ ξ)) (brillouinZone n h) :=
    (integrableOn_laplacianSymbol_rpow_mul_diracSymbolSpatial hn1 hh
      (σ := 1) (by linarith) (integrableOn_discreteFourier_hl hh.le hΦ).aestronglyMeasurable
      (fun ξ _ ↦ norm_discreteFourier_le_l1 hh.le hΦ ξ)).congr (.of_forall fun ξ ↦ by
        dsimp only; rw [Real.rpow_neg_one, Complex.ofReal_inv])
  rw [show discreteTeodorescu h Φ = discreteFourierInv h (fun ξ ↦ ((laplacianSymbol h ξ)⁻¹ : ℂ) •
        (diracSymbolSpatial h ξ * discreteFourier h Φ ξ)) from funext (discreteTeodorescu_def h Φ),
    discreteDiracSpatial_discreteFourierInv hh hint x]
  refine (discreteFourierInv_congr_ae ?_ x).trans (discreteFourierInv_discreteFourier_l1 hh hΦ x)
  filter_upwards [ae_restrict_mem (measurableSet_brillouinZone n h),
    ae_ne_zero_brillouinZone hn1 h] with ξ hξ hne
  have hpos := laplacianSymbol_pos_of_mem_brillouinZone_ne_zero hh hξ hne
  rw [mul_smul_comm, ← mul_assoc, diracSymbolSpatial_sq,
    IsScalarTower.algebraMap_apply ℝ ℂ (ClN n), Complex.coe_algebraMap, ← Algebra.smul_def,
    smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne'), one_smul]

/-- Discrete Helmholtz–Leray projection $P_h = I - T_h D_h = I - D_h (-\Delta_h)^{-1} D_h$
(`LevyLeblond_Preprint.tex:1067`). -/
noncomputable def helmholtzLerayProj {n : ℕ} (h : ℝ)
    (Φ : latticeSubgroup n h → ClComplex n n) (x : latticeSubgroup n h) : ClComplex n n :=
  Φ x - discreteTeodorescu h (discreteDiracSpatial h Φ) x

theorem helmholtzLerayProj_def {n : ℕ} (h : ℝ) (Φ : latticeSubgroup n h → ClComplex n n)
    (x : latticeSubgroup n h) :
    helmholtzLerayProj h Φ x = Φ x - discreteTeodorescu h (discreteDiracSpatial h Φ) x := by rfl

@[simp, grind =] theorem helmholtzLerayProj_apply {n : ℕ} (h : ℝ)
    (Φ : latticeSubgroup n h → ClComplex n n) (x : latticeSubgroup n h) :
    helmholtzLerayProj h Φ x = Φ x - discreteTeodorescu h (discreteDiracSpatial h Φ) x := by rfl

/-- On the full lattice $\ell_1(h\mathbb{Z}^n)$ ($n \ge 2$, $h > 0$), $T_h D_h = I$ and therefore
$P_h \Phi = 0$. -/
theorem helmholtzLerayProj_eq_zero_of_summable {n : ℕ} (hn : 2 ≤ n) {h : ℝ} (hh : 0 < h)
    {Φ : latticeSubgroup n h → ClComplex n n} (hΦ : Summable (fun y ↦ ‖Φ y‖))
    (x : latticeSubgroup n h) :
    helmholtzLerayProj h Φ x = 0 := by
  have hn1 : 1 ≤ n := by omega
  rw [helmholtzLerayProj_def, discreteTeodorescu_def]
  have hinv : discreteFourierInv h (fun ξ ↦ ((laplacianSymbol h ξ)⁻¹ : ℂ) •
      (diracSymbolSpatial h ξ * discreteFourier h (discreteDiracSpatial h Φ) ξ)) x = Φ x := by
    refine (discreteFourierInv_congr_ae ?_ x).trans (discreteFourierInv_discreteFourier_l1 hh hΦ x)
    filter_upwards [ae_restrict_mem (measurableSet_brillouinZone n h),
      ae_ne_zero_brillouinZone hn1 h] with ξ hξ hne
    have hpos := laplacianSymbol_pos_of_mem_brillouinZone_ne_zero hh hξ hne
    rw [discreteFourier_discreteDiracSpatial h hΦ ξ, ← mul_assoc, diracSymbolSpatial_sq,
      IsScalarTower.algebraMap_apply ℝ ℂ (ClN n), Complex.coe_algebraMap, ← Algebra.smul_def,
      smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne'), one_smul]
  rw [hinv, sub_self]

/-- On the full lattice $\ell_1(h\mathbb{Z}^n)$ ($n \ge 1$, $h > 0$), the discrete Dirac operator
$D_h$ has trivial kernel: $D_h \Phi = 0 \implies \Phi = 0$. -/
theorem ker_discreteDiracSpatial_eq_zero_of_summable {n : ℕ} (hn : 1 ≤ n) {h : ℝ} (hh : 0 < h)
    {Φ : latticeSubgroup n h → ClComplex n n} (hΦ : Summable (fun y ↦ ‖Φ y‖))
    (hker : ∀ y, discreteDiracSpatial h Φ y = 0) (x : latticeSubgroup n h) :
    Φ x = 0 := by
  have hae : discreteFourier h Φ =ᵐ[Measure.restrict volume (brillouinZone n h)] 0 := by
    filter_upwards [ae_restrict_mem (measurableSet_brillouinZone n h),
      ae_ne_zero_brillouinZone hn h] with ξ hξ hne
    have hD0 : diracSymbolSpatial h ξ * discreteFourier h Φ ξ = 0 := by
      rw [← discreteFourier_discreteDiracSpatial h hΦ ξ,
        show discreteDiracSpatial h Φ = 0 from funext hker]
      rw [discreteFourier_of_mem _ hξ, discreteFourierPeriodic_def]; simp
    have hmul := congrArg (diracSymbolSpatial h ξ * ·) hD0
    rw [mul_zero, ← mul_assoc, diracSymbolSpatial_sq,
      IsScalarTower.algebraMap_apply ℝ ℂ (ClN n), Complex.coe_algebraMap,
      ← Algebra.smul_def] at hmul
    exact (smul_eq_zero.mp hmul).resolve_left
      (Complex.ofReal_ne_zero.mpr (laplacianSymbol_pos_of_mem_brillouinZone_ne_zero hh hξ hne).ne')
  rw [← discreteFourierInv_discreteFourier_l1 hh hΦ x, discreteFourierInv_congr_ae hae x]
  simp

/-- **P1** (`LevyLeblond_Preprint.tex:1069`): Projection property $P_h^2 = P_h$ on
$\mathcal{S}(h\mathbb{Z}^n; \mathbb{C} \otimes \mathcal{C}\ell_{n,n})$ ($n \ge 2$, $h > 0$). -/
theorem helmholtzLerayProj_idem {n : ℕ} (hn : 2 ≤ n) {h : ℝ} (hh : 0 < h)
    (Φ : SchwartzLattice n h (ClComplex n n)) (x : latticeSubgroup n h) :
    helmholtzLerayProj h (helmholtzLerayProj h Φ) x = helmholtzLerayProj h Φ x := by
  have hsum : Summable (fun y ↦ ‖(Φ : Lat n h → ClN n) y‖) := Φ.rapid_decay'.summable_norm hh
  have h0 : helmholtzLerayProj h Φ = fun _ ↦ 0 :=
    funext fun y ↦ helmholtzLerayProj_eq_zero_of_summable hn hh hsum y
  rw [h0]
  exact helmholtzLerayProj_eq_zero_of_summable hn hh
    (by simp : Summable fun _ : Lat n h ↦ ‖(0 : ClN n)‖) x

/-- **P2** (`LevyLeblond_Preprint.tex:1070`): Null property $D_h P_h = 0$ on
$\mathcal{S}(h\mathbb{Z}^n; \mathbb{C} \otimes \mathcal{C}\ell_{n,n})$ ($n \ge 2$, $h > 0$). -/
theorem discreteDiracSpatial_helmholtzLerayProj {n : ℕ} (hn : 2 ≤ n) {h : ℝ} (hh : 0 < h)
    (Φ : SchwartzLattice n h (ClComplex n n)) (x : latticeSubgroup n h) :
    discreteDiracSpatial h (helmholtzLerayProj h Φ) x = 0 := by
  have hsum : Summable (fun y ↦ ‖(Φ : Lat n h → ClN n) y‖) := Φ.rapid_decay'.summable_norm hh
  have h0 : helmholtzLerayProj h Φ = 0 :=
    funext fun y ↦ helmholtzLerayProj_eq_zero_of_summable hn hh hsum y
  rw [h0, discreteDiracSpatial_def]; simp

/-- **P3** (`LevyLeblond_Preprint.tex:1071`): Direct sum property $P_h \Psi = \Psi$ for all
$\Psi \in \ker D_h \cap \mathcal{S}(h\mathbb{Z}^n)$ ($n \ge 2$, $h > 0$). -/
theorem helmholtzLerayProj_eq_self_of_ker {n : ℕ} (hn : 2 ≤ n) {h : ℝ} (hh : 0 < h)
    (Φ : SchwartzLattice n h (ClComplex n n)) (hker : ∀ y, discreteDiracSpatial h Φ y = 0)
    (x : latticeSubgroup n h) :
    helmholtzLerayProj h Φ x = Φ x := by
  have hsum : Summable (fun y ↦ ‖(Φ : Lat n h → ClN n) y‖) := Φ.rapid_decay'.summable_norm hh
  rw [helmholtzLerayProj_eq_zero_of_summable hn hh hsum x,
    ker_discreteDiracSpatial_eq_zero_of_summable (by omega) hh hsum hker x]

/-- **P4** (`LevyLeblond_Preprint.tex:1072`): $P_h (D_h \Psi) = 0$ on
$\mathcal{S}(h\mathbb{Z}^n; \mathbb{C} \otimes \mathcal{C}\ell_{n,n})$ ($n \ge 2$, $h > 0$;
in particular for all $\Psi \in \ker D_h$). -/
theorem helmholtzLerayProj_discreteDiracSpatial {n : ℕ} (hn : 2 ≤ n) {h : ℝ} (hh : 0 < h)
    (Φ : SchwartzLattice n h (ClComplex n n)) (x : latticeSubgroup n h) :
    helmholtzLerayProj h (discreteDiracSpatial h Φ) x = 0 :=
  helmholtzLerayProj_eq_zero_of_summable hn hh
    (summable_discreteDiracSpatial (Φ.rapid_decay'.summable_norm hh)) x

/-! ### Figure 3: Abstract Module-Level Helmholtz–Leray Projection -/

/-- Abstract Teodorescu operator $T = D \circ G$ associated with a linear operator $D$ and a right
inverse $G$ of $D^2$ (modeling all five operators in Figure 3,
`LevyLeblond_Preprint.tex:1081-1104`). -/
def abstractTeodorescu {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (D G : M →ₗ[R] M) : M →ₗ[R] M := D ∘ₗ G

theorem abstractTeodorescu_def {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (D G : M →ₗ[R] M) : abstractTeodorescu D G = D ∘ₗ G := by rfl

@[simp, grind =] theorem abstractTeodorescu_apply {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] (D G : M →ₗ[R] M) (x : M) : abstractTeodorescu D G x = D (G x) := by rfl

/-- Abstract Helmholtz–Leray projection $P = I - D \circ G \circ D$ (modeling $P_h$,
${}_\theta\mathcal{P}_{h,t}$, ${}_\theta\mathbb{P}_{h,t}^\beta$, ${}_\theta\mathbf{P}_{h,t}^\alpha$,
and ${}_\theta\mathcal{P}_t$ in Figure 3, `LevyLeblond_Preprint.tex:1081-1104`). -/
def abstractLerayProj {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (D G : M →ₗ[R] M) : M →ₗ[R] M := LinearMap.id - D ∘ₗ G ∘ₗ D

theorem abstractLerayProj_def {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (D G : M →ₗ[R] M) : abstractLerayProj D G = LinearMap.id - D ∘ₗ G ∘ₗ D := by rfl

@[simp, grind =] theorem abstractLerayProj_apply {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] (D G : M →ₗ[R] M) (x : M) :
    abstractLerayProj D G x = x - D (G (D x)) := by rfl

/-- Right-inverse property $D \circ T = \mathrm{id}$ from $D^2 \circ G = \mathrm{id}$. -/
theorem abstractTeodorescu_right_inv {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {D G : M →ₗ[R] M} (hG : (D ∘ₗ D) ∘ₗ G = LinearMap.id) :
    D ∘ₗ abstractTeodorescu D G = LinearMap.id := by
  rw [abstractTeodorescu_def, ← LinearMap.comp_assoc, hG]

/-- Abstract **P2** ($D \circ P = 0$): $P$ maps $M$ into $\ker D$. -/
theorem abstractLerayProj_comp_D_left {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {D G : M →ₗ[R] M} (hG : (D ∘ₗ D) ∘ₗ G = LinearMap.id) :
    D ∘ₗ abstractLerayProj D G = 0 := by
  ext x
  have hx : D (D (G (D x))) = D x := LinearMap.congr_fun hG (D x)
  simp [abstractLerayProj_apply, map_sub, hx]

/-- Abstract **P1** ($P^2 = P$): idempotence of the Helmholtz–Leray projection. -/
theorem abstractLerayProj_idem {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {D G : M →ₗ[R] M} (hG : (D ∘ₗ D) ∘ₗ G = LinearMap.id) :
    abstractLerayProj D G ∘ₗ abstractLerayProj D G = abstractLerayProj D G := by
  ext x
  have hDP : D (abstractLerayProj D G x) = 0 :=
    LinearMap.congr_fun (abstractLerayProj_comp_D_left hG) x
  rw [LinearMap.comp_apply, abstractLerayProj_apply, hDP, map_zero, map_zero, sub_zero]

/-- Abstract **P3** ($x \in \ker D \implies P x = x$). -/
theorem abstractLerayProj_eq_self_of_ker {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (D G : M →ₗ[R] M) {x : M} (hx : D x = 0) :
    abstractLerayProj D G x = x := by
  simp [abstractLerayProj_apply, hx]

/-- Abstract **P4** ($P \circ D = 0$): $P$ annihilates $\mathrm{im} D$ whenever
$D \circ G \circ D^2 = D$ (in particular whenever $G$ is a two-sided inverse of $D^2$). -/
theorem abstractLerayProj_comp_D_right {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {D G : M →ₗ[R] M} (hGl : D ∘ₗ G ∘ₗ (D ∘ₗ D) = D) :
    abstractLerayProj D G ∘ₗ D = 0 := by
  ext x
  have hx : D (G (D (D x))) = D x := LinearMap.congr_fun hGl x
  simp [abstractLerayProj_apply, hx]

/-- Abstract **P4** on $\ker D$ (`LevyLeblond_Preprint.tex:1072`): $P(D x) = 0$ for all
$x \in \ker D$. -/
theorem abstractLerayProj_apply_D_of_ker {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (D G : M →ₗ[R] M) {x : M} (hx : D x = 0) :
    abstractLerayProj D G (D x) = 0 := by
  simp [abstractLerayProj_apply, hx]

/-- Direct-sum decomposition $M = \ker D \oplus \mathrm{im}(D \circ G \circ D)$ induced by
the Helmholtz–Leray projection $P = I - D G D$. -/
theorem abstractLerayProj_directSum {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {D G : M →ₗ[R] M} (hG : (D ∘ₗ D) ∘ₗ G = LinearMap.id) :
    IsCompl (LinearMap.ker D) (LinearMap.range (D ∘ₗ G ∘ₗ D)) ∧
      ∀ x : M, x = abstractLerayProj D G x + (D ∘ₗ G ∘ₗ D) x ∧
        abstractLerayProj D G x ∈ LinearMap.ker D := by
  have hDGD_ker : ∀ x : M, D (D (G (D x))) = D x := fun x ↦ LinearMap.congr_fun hG (D x)
  refine ⟨⟨?_, ?_⟩, fun x ↦ ⟨by simp [abstractLerayProj_apply],
    LinearMap.congr_fun (abstractLerayProj_comp_D_left hG) x⟩⟩
  · rw [Submodule.disjoint_def]
    rintro y hy_ker ⟨z, rfl⟩
    have hz : D z = 0 := by
      have h1 : D (D (G (D z))) = 0 := hy_ker
      rwa [hDGD_ker z] at h1
    simp [hz]
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    have hmem : abstractLerayProj D G x + (D ∘ₗ G ∘ₗ D) x ∈
        LinearMap.ker D ⊔ LinearMap.range (D ∘ₗ G ∘ₗ D) :=
      Submodule.add_mem_sup (LinearMap.congr_fun (abstractLerayProj_comp_D_left hG) x) ⟨x, rfl⟩
    simpa [abstractLerayProj_apply] using hmem

/-- Non-vacuity witness for the abstract Helmholtz–Leray projection with right inverse
$D^2 G = \mathrm{id}$: on the discrete half-line sequence module $\mathbb{N} \to \mathbb{C}$ with
left shift $D$ and double right shift $G$, we have $D^2 G = \mathrm{id}$, $\ker D \neq \{0\}$,
and $P = I - D G D \neq 0$. -/
theorem abstractLerayProj_nontrivial_witness :
    ∃ (D G : (ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ)),
      (D ∘ₗ D) ∘ₗ G = LinearMap.id ∧
      (∃ x : ℕ → ℂ, x ≠ 0 ∧ D x = 0) ∧
      abstractLerayProj D G ≠ 0 := by
  let D : (ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ) :=
    { toFun := fun f k ↦ f (k + 1)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let G : (ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ) :=
    { toFun := fun f k ↦ if 2 ≤ k then f (k - 2) else 0
      map_add' := fun f g ↦ funext fun k ↦ by dsimp; split_ifs <;> simp
      map_smul' := fun c f ↦ funext fun k ↦ by dsimp; split_ifs <;> simp }
  have hG : (D ∘ₗ D) ∘ₗ G = LinearMap.id := by
    ext f k; simp [D, G]
  let e0 : ℕ → ℂ := fun k ↦ if k = 0 then 1 else 0
  have he0_ne : e0 ≠ 0 := fun h0 ↦ by have := congrFun h0 0; simp [e0] at this
  have hDe0 : D e0 = 0 := funext fun k ↦ by simp [D, e0]
  have hP_ne : abstractLerayProj D G ≠ 0 := fun h0 ↦ by
    have h1 := LinearMap.congr_fun h0 e0
    rw [abstractLerayProj_eq_self_of_ker D G hDe0] at h1
    exact he0_ne h1
  exact ⟨D, G, hG, ⟨e0, he0_ne, hDe0⟩, hP_ne⟩

/-- Finite-dimensional non-vacuity witness on $\mathbb{C} \times \mathbb{C}$ satisfying all four
properties **P1–P4** ($P^2 = P$, $D P = 0$, $P|_{\ker D} = \mathrm{id}$, $P D = 0$) with
$\ker D \neq \{0\}$ and $P \neq 0$. -/
theorem abstractLerayProj_finDim_witness :
    ∃ (D G : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ)),
      (D ∘ₗ D) ∘ₗ G ∘ₗ D = D ∧ D ∘ₗ G ∘ₗ (D ∘ₗ D) = D ∧
      (∃ x : ℂ × ℂ, x ≠ 0 ∧ D x = 0) ∧
      abstractLerayProj D G ≠ 0 ∧
      abstractLerayProj D G ∘ₗ abstractLerayProj D G = abstractLerayProj D G ∧
      D ∘ₗ abstractLerayProj D G = 0 ∧
      abstractLerayProj D G ∘ₗ D = 0 := by
  let D : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) :=
    { toFun := fun p ↦ (0, p.2)
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp }
  have h1 : (D ∘ₗ D) ∘ₗ D ∘ₗ D = D := by ext <;> simp [D]
  have h2 : D ∘ₗ D ∘ₗ (D ∘ₗ D) = D := by ext <;> simp [D]
  have hP_ne : abstractLerayProj D D ≠ 0 := fun h0 ↦ by
    have h := congrArg Prod.fst (LinearMap.congr_fun h0 (1, 0))
    simp [abstractLerayProj_apply, D] at h
  exact ⟨D, D, h1, h2, ⟨(1, 0), by simp, by simp [D]⟩, hP_ne,
    by ext <;> simp [abstractLerayProj_apply, D],
    by ext <;> simp [abstractLerayProj_apply, D],
    abstractLerayProj_comp_D_right h2⟩

end Papers.arxiv_2105_00355
