module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yating Niu, "Liouville type theorem of
   integral equation with anisotropic struture", arXiv:2107.03902,
   https://arxiv.org/abs/2107.03902. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_03902.MovingPlanes
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Section 2: Moving-Plane Reflection Identity and Symmetry Lemmas 2.1–2.3

This module completes the formalization of Section 2 (*Symmetry of solutions*, lines 198–390) of
Yating Niu, *Liouville type theorem of integral equation with anisotropic structure*
(`arXiv:2107.03902v2`), building on `Papers/arxiv-2107.03902/MovingPlanes.lean` under standard Lean
axioms:

- Measure-preserving reflection properties of `reflectCoord1` across the moving hyperplane
  $T_\lambda$ (`movingHyperplane`).
- **Lemma 2.1** (`\label{lem1}`, `lemma_2_1_reflection_identity`): moving-plane integral reflection
  identity for solutions of the Kelvin-transformed integral equation (2.4).
- Pointwise inequalities (2.5) (`\eqref{s4}`) and (2.6) (`\eqref{s5}`), Mean Value Theorem power
  estimate, and the moving-plane integral bound on $\Sigma_\lambda^-$.
- Asymptotic $L^{\frac{2n}{n+b-2}}(\mathbb{R}^n_+ \setminus B_r(0)) \cap
  L^\infty(\mathbb{R}^n_+ \setminus B_r(0))$ integrability of the Kelvin transform
  $v = \text{anisotropicKelvin } b\, u$ (lines 233–237).
- **Lemma 2.2** (`\label{lem2}`, `lemma_2_2_moving_plane_start`) and **Lemma 2.3** (`\label{lem3}`,
  `lemma_2_3_moving_plane_critical`) via the Hardy–Littlewood–Sobolev inequality.
-/

public section

namespace Papers.arxiv_2107_03902

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

variable {n : ℕ}

/-! ### Measure-Preserving Reflection Across $T_\lambda$ and Lemma 2.1 (`\label{lem1}`) -/

private noncomputable def reflectCoord1ZeroLinearMap [NeZero n] :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun := reflectCoord1 0
  map_add' x y := by
    ext i
    by_cases hi : i = 0
    · subst hi
      simp
      ring
    · simp [hi]
  map_smul' c x := by
    ext i
    by_cases hi : i = 0
    · subst hi
      simp
    · simp [hi]

private noncomputable def reflectCoord1ZeroLIE [NeZero n] :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toLinearEquiv :=
    LinearEquiv.ofInvolutive reflectCoord1ZeroLinearMap (reflectCoord1_involutive 0)
  norm_map' x := by
    have h0 : reflectCoord1 0 (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
      ext i
      by_cases hi : i = 0 <;> simp [hi]
    have h := norm_reflectCoord1_sub_reflectCoord1 0 x 0
    rw [h0, sub_zero, sub_zero] at h
    exact h

theorem reflectCoord1_eq_zero_add_single [NeZero n] (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    reflectCoord1 lam x = reflectCoord1 0 x + EuclideanSpace.single 0 (2 * lam) := by
  ext i
  by_cases hi : i = 0
  · subst hi
    simp
    ring
  · simp [hi]

theorem continuous_reflectCoord1 [NeZero n] (lam : ℝ) :
    Continuous (reflectCoord1 (n := n) lam) := by
  have hfun :
      reflectCoord1 (n := n) lam =
        (fun y ↦ y + EuclideanSpace.single 0 (2 * lam)) ∘ (reflectCoord1ZeroLIE (n := n)) := by
    ext x i
    exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i)
      (reflectCoord1_eq_zero_add_single lam x)
  rw [hfun]
  exact (continuous_id.add continuous_const).comp reflectCoord1ZeroLIE.continuous

/-- Homeomorphism induced by the involutive reflection `reflectCoord1 lam`. -/
noncomputable def reflectCoord1Homeomorph [NeZero n] (lam : ℝ) :
    EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) where
  toFun := reflectCoord1 lam
  invFun := reflectCoord1 lam
  left_inv := reflectCoord1_involutive lam
  right_inv := reflectCoord1_involutive lam
  continuous_toFun := continuous_reflectCoord1 lam
  continuous_invFun := continuous_reflectCoord1 lam

theorem measurableEmbedding_reflectCoord1 [NeZero n] (lam : ℝ) :
    MeasurableEmbedding (reflectCoord1 (n := n) lam) := by
  exact (reflectCoord1Homeomorph (n := n) lam).measurableEmbedding

theorem measurePreserving_reflectCoord1 [NeZero n] (lam : ℝ) :
    MeasurePreserving (reflectCoord1 (n := n) lam) volume volume := by
  have hfun :
      reflectCoord1 (n := n) lam =
        (fun y ↦ y + EuclideanSpace.single 0 (2 * lam)) ∘ (reflectCoord1ZeroLIE (n := n)) := by
    ext x i
    exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i)
      (reflectCoord1_eq_zero_add_single lam x)
  rw [hfun]
  exact (measurePreserving_add_right volume (EuclideanSpace.single 0 (2 * lam))).comp
    (reflectCoord1ZeroLIE (n := n)).measurePreserving

theorem measurableSet_upperHalfSpace [NeZero n] :
    MeasurableSet (upperHalfSpace n) :=
  isOpen_upperHalfSpace.measurableSet

theorem measurableSet_movingHalfSpace [NeZero n] (lam : ℝ) :
    MeasurableSet (movingHalfSpace (n := n) lam) := by
  rw [movingHalfSpace_def]
  exact measurableSet_upperHalfSpace.inter
    (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)).measurableSet

theorem volume_movingHyperplane [NeZero n] (lam : ℝ) :
    volume (movingHyperplane (n := n) lam) = 0 := by
  have hne : (EuclideanSpace.single (0 : Fin n) (1 : ℝ)) ≠ 0 := by
    intro h
    have : (EuclideanSpace.single (0 : Fin n) (1 : ℝ)) 0 = 0 := by simp [h]
    simp at this
  have hnull :
      volume {y : EuclideanSpace ℝ (Fin n) |
        inner ℝ y (EuclideanSpace.single (0 : Fin n) (1 : ℝ)) = lam} = 0 :=
    MeasureTheory.Measure.addHaar_setOf_inner_eq volume hne lam
  refine measure_mono_null (fun y hy ↦ ?_) hnull
  change inner ℝ y (EuclideanSpace.single (0 : Fin n) (1 : ℝ)) = lam
  rw [EuclideanSpace.inner_single_right, one_mul]
  exact (mem_movingHyperplane_iff.mp hy).2

theorem reflectCoord1_image_movingHalfSpace [NeZero n] (hn : 2 ≤ n) (lam : ℝ) :
    reflectCoord1 lam '' movingHalfSpace (n := n) lam =
      {y ∈ upperHalfSpace n | y 0 ≤ lam} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_movingHalfSpace_iff] at hx
    refine ⟨?_, ?_⟩
    · rw [mem_upperHalfSpace_iff, reflectCoord1_lastIdx hn]
      exact hx.1
    · rw [reflectCoord1_zero]
      linarith
  · rintro ⟨hy1, hy2⟩
    refine ⟨reflectCoord1 lam y, ?_, reflectCoord1_involutive lam y⟩
    rw [mem_movingHalfSpace_iff, reflectCoord1_lastIdx hn, reflectCoord1_zero]
    exact ⟨mem_upperHalfSpace_iff.mp hy1, by linarith⟩

theorem movingHalfSpace_union_image [NeZero n] (hn : 2 ≤ n) (lam : ℝ) :
    movingHalfSpace (n := n) lam ∪ reflectCoord1 lam '' movingHalfSpace lam =
      upperHalfSpace n := by
  rw [reflectCoord1_image_movingHalfSpace hn]
  ext y
  simp only [mem_union, mem_movingHalfSpace_iff, mem_ofPred_eq, mem_upperHalfSpace_iff]
  constructor
  · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
  · intro h1
    rcases le_total lam (y 0) with h2 | h2
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩

theorem movingHalfSpace_inter_image [NeZero n] (hn : 2 ≤ n) (lam : ℝ) :
    movingHalfSpace (n := n) lam ∩ reflectCoord1 lam '' movingHalfSpace lam =
      movingHyperplane lam := by
  rw [reflectCoord1_image_movingHalfSpace hn]
  ext y
  simp only [mem_inter_iff, mem_movingHalfSpace_iff, mem_ofPred_eq,
    mem_upperHalfSpace_iff, mem_movingHyperplane_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨_, h3⟩⟩
    exact ⟨h1, le_antisymm h3 h2⟩
  · rintro ⟨h1, rfl⟩
    exact ⟨⟨h1, le_rfl⟩, ⟨h1, le_rfl⟩⟩

theorem setIntegral_upperHalfSpace_eq_movingHalfSpace_add_reflectCoord1 [NeZero n]
    (hn : 2 ≤ n) (lam : ℝ) {Φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΦ : IntegrableOn Φ (upperHalfSpace n) volume) :
    IntegrableOn Φ (movingHalfSpace lam) volume ∧
      IntegrableOn (fun y ↦ Φ (reflectCoord1 lam y)) (movingHalfSpace lam) volume ∧
      (∫ y in upperHalfSpace n, Φ y) =
        ∫ y in movingHalfSpace lam, (Φ y + Φ (reflectCoord1 lam y)) := by
  have hS1 : MeasurableSet (movingHalfSpace (n := n) lam) := measurableSet_movingHalfSpace lam
  have hS2 : MeasurableSet (reflectCoord1 lam '' movingHalfSpace (n := n) lam) :=
    (measurableEmbedding_reflectCoord1 lam).measurableSet_image.mpr hS1
  have hunion := movingHalfSpace_union_image hn lam
  have hinter : volume (movingHalfSpace (n := n) lam ∩
      reflectCoord1 lam '' movingHalfSpace lam) = 0 := by
    rw [movingHalfSpace_inter_image hn lam]
    exact volume_movingHyperplane lam
  have haedisj : AEDisjoint volume (movingHalfSpace (n := n) lam)
      (reflectCoord1 lam '' movingHalfSpace lam) := hinter
  have hInt1 : IntegrableOn Φ (movingHalfSpace lam) volume :=
    hΦ.mono_set (movingHalfSpace_subset_upperHalfSpace lam)
  have hInt_img : IntegrableOn Φ (reflectCoord1 lam '' movingHalfSpace lam) volume := by
    refine hΦ.mono_set ?_
    rw [← hunion]
    exact subset_union_right
  have hInt2 : IntegrableOn (fun y ↦ Φ (reflectCoord1 lam y)) (movingHalfSpace lam) volume := by
    exact ((measurePreserving_reflectCoord1 lam).integrableOn_image
      (measurableEmbedding_reflectCoord1 lam)).mp hInt_img
  refine ⟨hInt1, hInt2, ?_⟩
  rw [← hunion, setIntegral_union₀ haedisj hS2.nullMeasurableSet hInt1 hInt_img,
    (measurePreserving_reflectCoord1 lam).setIntegral_image_emb
      (measurableEmbedding_reflectCoord1 lam) Φ (movingHalfSpace lam),
    ← integral_add hInt1 hInt2]

/-- **Lemma 2.1** (`\label{lem1}`, lines 244–264):
For $n \ge 3$, $b > 0$, $\lambda \in \mathbb{R}$, if $v$ satisfies the Kelvin-transformed integral
equation (2.4) (`SatisfiesKelvinIntegralEq b g v`), then for every $x \in \mathbb{R}^n_+$,
$$v(x) - v(x^\lambda) = \int_{\Sigma_\lambda} (K_b(x,y) - K_b(x^\lambda, y)) y_n^b
  \left[g(v(y)|y|^{n+b-2}) v(y)^{\tilde{\tau}} -
    g(v(y^\lambda)|y^\lambda|^{n+b-2}) v(y^\lambda)^{\tilde{\tau}}\right] dy.$$

*Source correspondence*: Lemma 2.1 (`\label{lem1}`), lines 244–264 of `arXiv:2107.03902v2`. -/
theorem lemma_2_1_reflection_identity [NeZero n] (hn : 3 ≤ n) (b lam : ℝ) (g : ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin n) → ℝ) (hv : SatisfiesKelvinIntegralEq b g v)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ upperHalfSpace n) :
    v x - v (reflectCoord1 lam x) =
      ∫ y in movingHalfSpace lam,
        (greenKernelK b x y - greenKernelK b (reflectCoord1 lam x) y) * y (lastIdx n) ^ b *
          (kelvinSourceTerm b g v y - kelvinSourceTerm b g v (reflectCoord1 lam y)) := by
  have hn2 : 2 ≤ n := by omega
  have hx_ref : reflectCoord1 lam x ∈ upperHalfSpace n :=
    reflectCoord1_mem_upperHalfSpace hn2 lam hx
  rw [satisfiesKelvinIntegralEq_def] at hv
  obtain ⟨hInt_x, hvx⟩ := hv x hx
  obtain ⟨hInt_xref, hvxref⟩ := hv (reflectCoord1 lam x) hx_ref
  obtain ⟨hInt_x1, hInt_x2, hdecomp_x⟩ :=
    setIntegral_upperHalfSpace_eq_movingHalfSpace_add_reflectCoord1 hn2 lam hInt_x
  obtain ⟨hInt_xr1, hInt_xr2, hdecomp_xr⟩ :=
    setIntegral_upperHalfSpace_eq_movingHalfSpace_add_reflectCoord1 hn2 lam hInt_xref
  have hsub := integral_sub (hInt_x1.add hInt_x2) (hInt_xr1.add hInt_xr2)
  rw [hvx, hvxref, hdecomp_x, hdecomp_xr]
  refine hsub.symm.trans ?_
  refine setIntegral_congr_fun (measurableSet_movingHalfSpace lam) fun y _ ↦ ?_
  dsimp only [Pi.add_apply, Pi.sub_apply]
  rw [reflectCoord1_lastIdx hn2 lam y,
    ← greenKernelK_reflectCoord1_left hn2 b lam x y,
    greenKernelK_reflectCoord1_both hn2 b lam x y]
  ring

/-! ### Pointwise Inequalities (2.5)–(2.6), MVT Bound, and Moving-Plane Integral Estimate -/

/-- **Inequality (2.5)** (`\eqref{s4}`, lines 273–284):
For $\lambda > 0$ and $y \in \Sigma_\lambda^-$ (`movingViolationSet lam v`) with
$v_\lambda(y) > 0$, if $g$ is non-increasing on $(0,+\infty)$, then
$$g(v(y)|y|^{n+b-2}) v(y)^{\tilde{\tau}} -
  g(v_\lambda(y)|y^\lambda|^{n+b-2}) v_\lambda(y)^{\tilde{\tau}}
  \le g(v(y)|y|^{n+b-2}) (v(y)^{\tilde{\tau}} - v_\lambda(y)^{\tilde{\tau}}).$$

*Source correspondence*: Equation (2.5) (`\eqref{s4}`), lines 273–284 of `arXiv:2107.03902v2`. -/
theorem kelvinSourceTerm_sub_le_on_movingViolationSet [NeZero n] (hn : 3 ≤ n)
    {b lam : ℝ} (hb : 0 < b) (hlam : 0 < lam) {g : ℝ → ℝ} (hg : AntitoneOn g (Ioi 0))
    {v : EuclideanSpace ℝ (Fin n) → ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ movingViolationSet lam v) (hv_ref_pos : 0 < reflectedFun lam v y) :
    kelvinSourceTerm b g v y - kelvinSourceTerm b g v (reflectCoord1 lam y) ≤
      g (v y * ‖y‖ ^ ((n : ℝ) + b - 2)) *
        (v y ^ critExp n b - reflectedFun lam v y ^ critExp n b) := by
  have hn2 : 2 ≤ n := by omega
  have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hexp : 0 < (n : ℝ) + b - 2 := by linarith
  obtain ⟨hy_half, hlt_v⟩ := mem_movingViolationSet_iff.mp hy
  have hy_up : y ∈ upperHalfSpace n := movingHalfSpace_subset_upperHalfSpace lam hy_half
  have hy_ref_up : reflectCoord1 lam y ∈ upperHalfSpace n :=
    reflectCoord1_mem_upperHalfSpace hn2 lam hy_up
  have hnorm_ref_pos : 0 < ‖reflectCoord1 lam y‖ := norm_pos_of_mem_upperHalfSpace hy_ref_up
  have hnorm_le : ‖reflectCoord1 lam y‖ ≤ ‖y‖ := norm_reflectCoord1_le_norm hlam.le hy_half
  have hrpow_le : ‖reflectCoord1 lam y‖ ^ ((n : ℝ) + b - 2) ≤ ‖y‖ ^ ((n : ℝ) + b - 2) :=
    Real.rpow_le_rpow hnorm_ref_pos.le hnorm_le hexp.le
  have harg1_pos : 0 < reflectedFun lam v y * ‖reflectCoord1 lam y‖ ^ ((n : ℝ) + b - 2) :=
    mul_pos hv_ref_pos (Real.rpow_pos_of_pos hnorm_ref_pos _)
  have harg_le :
      reflectedFun lam v y * ‖reflectCoord1 lam y‖ ^ ((n : ℝ) + b - 2) ≤
        v y * ‖y‖ ^ ((n : ℝ) + b - 2) :=
    mul_le_mul hlt_v.le hrpow_le (Real.rpow_nonneg hnorm_ref_pos.le _)
      (lt_trans hv_ref_pos hlt_v).le
  have harg2_pos : 0 < v y * ‖y‖ ^ ((n : ℝ) + b - 2) := lt_of_lt_of_le harg1_pos harg_le
  have hg_le :
      g (v y * ‖y‖ ^ ((n : ℝ) + b - 2)) ≤
        g (reflectedFun lam v y * ‖reflectCoord1 lam y‖ ^ ((n : ℝ) + b - 2)) :=
    hg harg1_pos harg2_pos harg_le
  have hv_ref_pow_nonneg : 0 ≤ reflectedFun lam v y ^ critExp n b :=
    Real.rpow_nonneg hv_ref_pos.le _
  rw [kelvinSourceTerm_apply, kelvinSourceTerm_apply, ← reflectedFun_apply lam v y]
  nlinarith

/-- **Inequality (2.6)** (`\eqref{s5}`, lines 285–292):
For $\lambda > 0$ and $y \in \Sigma_\lambda \setminus \Sigma_\lambda^-$ with $v(y) > 0$, under the
standing nonlinearity assumptions of Theorem 1.1 (`IsAdmissibleNonlinearity n b f`),
$$g(v(y)|y|^{n+b-2}) v(y)^{\tilde{\tau}} \le
  g(v_\lambda(y)|y^\lambda|^{n+b-2}) v_\lambda(y)^{\tilde{\tau}}.$$

*Source correspondence*: Equation (2.6) (`\eqref{s5}`), lines 285–292 of `arXiv:2107.03902v2`. -/
theorem kelvinSourceTerm_le_on_compl_movingViolationSet [NeZero n] (hn : 3 ≤ n)
    {b lam : ℝ} (hb : 0 < b) (hlam : 0 < lam) {f : ℝ → ℝ}
    (hf : IsAdmissibleNonlinearity n b f) {v : EuclideanSpace ℝ (Fin n) → ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hy_half : y ∈ movingHalfSpace lam)
    (hy_not : y ∉ movingViolationSet lam v) (hv_pos : 0 < v y) :
    kelvinSourceTerm b (quotientNonlinearity n b f) v y ≤
      kelvinSourceTerm b (quotientNonlinearity n b f) v (reflectCoord1 lam y) := by
  have hn2 : 2 ≤ n := by omega
  have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hexp : 0 < (n : ℝ) + b - 2 := by linarith
  have hv_le : v y ≤ reflectedFun lam v y := by
    by_contra hlt
    push Not at hlt
    exact hy_not (mem_movingViolationSet_iff.mpr ⟨hy_half, hlt⟩)
  have hv_ref_pos : 0 < reflectedFun lam v y := lt_of_lt_of_le hv_pos hv_le
  have hy_up : y ∈ upperHalfSpace n := movingHalfSpace_subset_upperHalfSpace lam hy_half
  have hy_ref_up : reflectCoord1 lam y ∈ upperHalfSpace n :=
    reflectCoord1_mem_upperHalfSpace hn2 lam hy_up
  have hnorm_ref_pos : 0 < ‖reflectCoord1 lam y‖ := norm_pos_of_mem_upperHalfSpace hy_ref_up
  have hnorm_le : ‖reflectCoord1 lam y‖ ≤ ‖y‖ := norm_reflectCoord1_le_norm hlam.le hy_half
  have hnorm_pos : 0 < ‖y‖ := lt_of_lt_of_le hnorm_ref_pos hnorm_le
  have hy_rpow_pos : 0 < ‖y‖ ^ ((n : ℝ) + b - 2) := Real.rpow_pos_of_pos hnorm_pos _
  have hy_ref_rpow_pos : 0 < ‖reflectCoord1 lam y‖ ^ ((n : ℝ) + b - 2) :=
    Real.rpow_pos_of_pos hnorm_ref_pos _
  obtain ⟨_, hf_mono, hg_anti⟩ := isAdmissibleNonlinearity_iff n b f |>.mp hf
  have hcancel1 :
      quotientNonlinearity n b f (v y * ‖y‖ ^ ((n : ℝ) + b - 2)) * v y ^ critExp n b =
        f (v y * ‖y‖ ^ ((n : ℝ) + b - 2)) / (‖y‖ ^ ((n : ℝ) + b - 2)) ^ critExp n b := by
    rw [quotientNonlinearity_apply, Real.mul_rpow hv_pos.le hy_rpow_pos.le]
    have hne : v y ^ critExp n b ≠ 0 := (Real.rpow_pos_of_pos hv_pos _).ne'
    field_simp [hne]
  have hcancel2 :
      quotientNonlinearity n b f (reflectedFun lam v y * ‖y‖ ^ ((n : ℝ) + b - 2)) *
        reflectedFun lam v y ^ critExp n b =
      f (reflectedFun lam v y * ‖y‖ ^ ((n : ℝ) + b - 2)) /
        (‖y‖ ^ ((n : ℝ) + b - 2)) ^ critExp n b := by
    rw [quotientNonlinearity_apply, Real.mul_rpow hv_ref_pos.le hy_rpow_pos.le]
    have hne : reflectedFun lam v y ^ critExp n b ≠ 0 :=
      (Real.rpow_pos_of_pos hv_ref_pos _).ne'
    field_simp [hne]
  have hstep1 :
      kelvinSourceTerm b (quotientNonlinearity n b f) v y ≤
        quotientNonlinearity n b f (reflectedFun lam v y * ‖y‖ ^ ((n : ℝ) + b - 2)) *
          reflectedFun lam v y ^ critExp n b := by
    rw [kelvinSourceTerm_apply, hcancel1, hcancel2]
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hy_rpow_pos.le _)
    exact hf_mono (mul_nonneg hv_pos.le hy_rpow_pos.le)
      (mul_nonneg hv_ref_pos.le hy_rpow_pos.le)
      (mul_le_mul_of_nonneg_right hv_le hy_rpow_pos.le)
  have hstep2 :
      quotientNonlinearity n b f (reflectedFun lam v y * ‖y‖ ^ ((n : ℝ) + b - 2)) *
        reflectedFun lam v y ^ critExp n b ≤
      kelvinSourceTerm b (quotientNonlinearity n b f) v (reflectCoord1 lam y) := by
    rw [kelvinSourceTerm_apply, ← reflectedFun_apply lam v y]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hv_ref_pos.le _)
    refine hg_anti (mul_pos hv_ref_pos hy_ref_rpow_pos) (mul_pos hv_ref_pos hy_rpow_pos) ?_
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hnorm_ref_pos.le hnorm_le hexp.le) hv_ref_pos.le
  exact hstep1.trans hstep2

/-- Strict version of inequality (2.6) (`\eqref{s5}`) used in Lemma 2.3 (line 354):
when $y \in \Sigma_\lambda$ with $y_1 > \lambda$ and $0 < v(y) < v_\lambda(y)$, if $f(t) > 0$ for
all $t > 0$, then
$$g(v(y)|y|^{n+b-2}) v(y)^{\tilde{\tau}} <
  g(v_\lambda(y)|y^\lambda|^{n+b-2}) v_\lambda(y)^{\tilde{\tau}}.$$ -/
theorem kelvinSourceTerm_lt_of_lt_on_movingHalfSpace [NeZero n] (hn : 3 ≤ n)
    {b lam : ℝ} (hb : 0 < b) (hlam : 0 < lam) {f : ℝ → ℝ}
    (hf : IsAdmissibleNonlinearity n b f) (hf_pos : ∀ t > 0, 0 < f t)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hy_half : y ∈ movingHalfSpace lam) (hy0 : lam < y 0)
    (hv_pos : 0 < v y) (hv_lt : v y < reflectedFun lam v y) :
    kelvinSourceTerm b (quotientNonlinearity n b f) v y <
      kelvinSourceTerm b (quotientNonlinearity n b f) v (reflectCoord1 lam y) := by
  have hn2 : 2 ≤ n := by omega
  have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hexp : 0 < (n : ℝ) + b - 2 := by linarith
  have hτ : 0 < critExp n b := critExp_pos hn hb
  have hv_ref_pos : 0 < reflectedFun lam v y := lt_trans hv_pos hv_lt
  have hy_up : y ∈ upperHalfSpace n := movingHalfSpace_subset_upperHalfSpace lam hy_half
  have hy_ref_up : reflectCoord1 lam y ∈ upperHalfSpace n :=
    reflectCoord1_mem_upperHalfSpace hn2 lam hy_up
  have hnorm_ref_pos : 0 < ‖reflectCoord1 lam y‖ := norm_pos_of_mem_upperHalfSpace hy_ref_up
  have hnorm_lt : ‖reflectCoord1 lam y‖ < ‖y‖ := norm_reflectCoord1_lt_norm hlam hy0
  have hnorm_pos : 0 < ‖y‖ := lt_trans hnorm_ref_pos hnorm_lt
  have hy_rpow_pos : 0 < ‖y‖ ^ ((n : ℝ) + b - 2) := Real.rpow_pos_of_pos hnorm_pos _
  have hy_ref_rpow_pos : 0 < ‖reflectCoord1 lam y‖ ^ ((n : ℝ) + b - 2) :=
    Real.rpow_pos_of_pos hnorm_ref_pos _
  obtain ⟨_, hf_mono, hg_anti⟩ := isAdmissibleNonlinearity_iff n b f |>.mp hf
  let t₁ := v y * ‖y‖ ^ ((n : ℝ) + b - 2)
  let t₂ := reflectedFun lam v y * ‖reflectCoord1 lam y‖ ^ ((n : ℝ) + b - 2)
  have ht₁_pos : 0 < t₁ := mul_pos hv_pos hy_rpow_pos
  have ht₂_pos : 0 < t₂ := mul_pos hv_ref_pos hy_ref_rpow_pos
  rcases le_or_gt t₁ t₂ with hle | hgt
  · have hf_le : f t₁ ≤ f t₂ := hf_mono ht₁_pos.le ht₂_pos.le hle
    have hft₂_pos : 0 < f t₂ := hf_pos t₂ ht₂_pos
    have hpow_lt :
        (‖reflectCoord1 lam y‖ ^ ((n : ℝ) + b - 2)) ^ critExp n b <
          (‖y‖ ^ ((n : ℝ) + b - 2)) ^ critExp n b :=
      Real.rpow_lt_rpow hy_ref_rpow_pos.le
        (Real.rpow_lt_rpow hnorm_ref_pos.le hnorm_lt hexp) hτ
    have h1 :
        kelvinSourceTerm b (quotientNonlinearity n b f) v y =
          f t₁ / (‖y‖ ^ ((n : ℝ) + b - 2)) ^ critExp n b := by
      rw [kelvinSourceTerm_apply, quotientNonlinearity_apply]
      dsimp [t₁]
      rw [Real.mul_rpow hv_pos.le hy_rpow_pos.le]
      have hne : v y ^ critExp n b ≠ 0 := (Real.rpow_pos_of_pos hv_pos _).ne'
      field_simp [hne]
    have h2 :
        kelvinSourceTerm b (quotientNonlinearity n b f) v (reflectCoord1 lam y) =
          f t₂ / (‖reflectCoord1 lam y‖ ^ ((n : ℝ) + b - 2)) ^ critExp n b := by
      rw [kelvinSourceTerm_apply, ← reflectedFun_apply lam v y, quotientNonlinearity_apply]
      dsimp [t₂]
      rw [Real.mul_rpow hv_ref_pos.le hy_ref_rpow_pos.le]
      have hne : reflectedFun lam v y ^ critExp n b ≠ 0 :=
        (Real.rpow_pos_of_pos hv_ref_pos _).ne'
      field_simp [hne]
    rw [h1, h2]
    calc
      f t₁ / (‖y‖ ^ ((n : ℝ) + b - 2)) ^ critExp n b ≤
          f t₂ / (‖y‖ ^ ((n : ℝ) + b - 2)) ^ critExp n b :=
        div_le_div_of_nonneg_right hf_le (Real.rpow_nonneg hy_rpow_pos.le _)
      _ < f t₂ / (‖reflectCoord1 lam y‖ ^ ((n : ℝ) + b - 2)) ^ critExp n b :=
        div_lt_div_of_pos_left hft₂_pos
          (Real.rpow_pos_of_pos hy_ref_rpow_pos _) hpow_lt
  · have hg_le : quotientNonlinearity n b f t₁ ≤ quotientNonlinearity n b f t₂ :=
      hg_anti ht₂_pos ht₁_pos hgt.le
    have hgt₁_pos : 0 < quotientNonlinearity n b f t₁ := by
      rw [quotientNonlinearity_apply]
      exact div_pos (hf_pos t₁ ht₁_pos) (Real.rpow_pos_of_pos ht₁_pos _)
    have hv_pow_lt : v y ^ critExp n b < reflectedFun lam v y ^ critExp n b :=
      Real.rpow_lt_rpow hv_pos.le hv_lt hτ
    rw [kelvinSourceTerm_apply, kelvinSourceTerm_apply, ← reflectedFun_apply lam v y]
    change quotientNonlinearity n b f t₁ * v y ^ critExp n b <
      quotientNonlinearity n b f t₂ * reflectedFun lam v y ^ critExp n b
    calc
      quotientNonlinearity n b f t₁ * v y ^ critExp n b <
          quotientNonlinearity n b f t₁ * reflectedFun lam v y ^ critExp n b :=
        mul_lt_mul_of_pos_left hv_pow_lt hgt₁_pos
      _ ≤ quotientNonlinearity n b f t₂ * reflectedFun lam v y ^ critExp n b :=
        mul_le_mul_of_nonneg_right hg_le (Real.rpow_nonneg hv_ref_pos.le _)

/-- **Mean Value Theorem Power Identity** (equation (2.7), lines 293–296):
For $\tau \ge 1$ and $0 \le a < c$, there exists $\xi \in (a, c)$ such that
$$c^\tau - a^\tau = \tau \xi^{\tau - 1} (c - a).$$ -/
theorem exists_rpow_sub_rpow_eq {τ a c : ℝ} (hτ : 1 ≤ τ) (ha : 0 ≤ a) (hac : a < c) :
    ∃ ξ ∈ Ioo a c, c ^ τ - a ^ τ = τ * ξ ^ (τ - 1) * (c - a) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ τ) (Icc a c) :=
    (Real.continuous_rpow_const (by linarith)).continuousOn
  have hderiv : ∀ t ∈ Ioo a c, HasDerivAt (fun s : ℝ ↦ s ^ τ) (τ * t ^ (τ - 1)) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_le_of_lt ha ht.1
    simpa [one_mul] using Real.hasDerivAt_rpow_const (x := t) (p := τ) (Or.inl ht_pos.ne')
  obtain ⟨ξ, hξ, hEq⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ s ^ τ)
    (fun t : ℝ ↦ τ * t ^ (τ - 1)) hac hcont hderiv
  refine ⟨ξ, hξ, ?_⟩
  have hne : c - a ≠ 0 := sub_ne_zero.mpr hac.ne'
  exact ((eq_div_iff hne).mp hEq).symm

/-- **Mean Value Theorem Power Inequality** (lines 295–301):
For $\tau \ge 1$ and $0 \le a \le c$,
$$c^\tau - a^\tau \le \tau c^{\tau - 1} (c - a).$$ -/
theorem rpow_sub_rpow_le_mul_rpow_sub {τ a c : ℝ} (hτ : 1 ≤ τ) (ha : 0 ≤ a) (hac : a ≤ c) :
    c ^ τ - a ^ τ ≤ τ * c ^ (τ - 1) * (c - a) := by
  rcases eq_or_lt_of_le hac with rfl | hlt
  · simp
  · obtain ⟨ξ, hξ, hEq⟩ := exists_rpow_sub_rpow_eq hτ ha hlt
    rw [hEq]
    have hξ_pos : 0 < ξ := lt_of_le_of_lt ha hξ.1
    refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hac)
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    exact Real.rpow_le_rpow hξ_pos.le hξ.2.le (sub_nonneg.mpr hτ)

/-! ### Openness of $\Sigma_\lambda^-$, Moving-Plane Integral Bound, and Kelvin Decay -/

theorem movingViolationSet_eq_inter_lt [NeZero n] (lam : ℝ)
    (v : EuclideanSpace ℝ (Fin n) → ℝ) :
    movingViolationSet lam v =
      {y ∈ upperHalfSpace n | lam < y 0 ∧ reflectedFun lam v y < v y} := by
  ext y
  rw [mem_movingViolationSet_iff, mem_movingHalfSpace_iff, mem_ofPred_eq, mem_upperHalfSpace_iff]
  constructor
  · rintro ⟨⟨hy_n, hy_0⟩, hlt⟩
    refine ⟨hy_n, lt_of_le_of_ne hy_0 ?_, hlt⟩
    intro heq
    have href : reflectCoord1 lam y = y := by
      ext i
      by_cases hi : i = 0
      · subst hi
        simp [← heq]
        ring
      · simp [hi]
    rw [reflectedFun_apply, href] at hlt
    exact lt_irrefl _ hlt
  · rintro ⟨hy_n, hy_0, hlt⟩
    exact ⟨⟨hy_n, hy_0.le⟩, hlt⟩

theorem continuousOn_reflectedFun [NeZero n] (hn : 2 ≤ n) (lam : ℝ)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContinuousOn v (upperHalfSpace n)) :
    ContinuousOn (reflectedFun lam v) (upperHalfSpace n) := by
  have hfun : reflectedFun lam v = v ∘ reflectCoord1 lam :=
    funext (reflectedFun_apply lam v)
  rw [hfun]
  exact hv.comp (continuous_reflectCoord1 lam).continuousOn
    (fun z hz ↦ reflectCoord1_mem_upperHalfSpace hn lam hz)

theorem isOpen_movingViolationSet [NeZero n] (hn : 2 ≤ n) (lam : ℝ)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContinuousOn v (upperHalfSpace n)) :
    IsOpen (movingViolationSet lam v) := by
  rw [movingViolationSet_eq_inter_lt]
  have href_cont : ContinuousOn (reflectedFun lam v) (upperHalfSpace n) :=
    continuousOn_reflectedFun hn lam hv
  have h1 : IsOpen {y : EuclideanSpace ℝ (Fin n) | lam < y 0} :=
    isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)
  have h2 : IsOpen (upperHalfSpace n ∩ (fun y ↦ v y - reflectedFun lam v y) ⁻¹' Ioi 0) :=
    (hv.sub href_cont).isOpen_inter_preimage isOpen_upperHalfSpace isOpen_Ioi
  convert h1.inter h2 using 1
  ext y
  simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ioi, sub_pos]
  tauto

theorem measurableSet_movingViolationSet [NeZero n] (hn : 2 ≤ n) (lam : ℝ)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContinuousOn v (upperHalfSpace n)) :
    MeasurableSet (movingViolationSet lam v) := by
  exact (isOpen_movingViolationSet hn lam hv).measurableSet

theorem movingViolationSet_eq_empty_of_measure_zero [NeZero n] (hn : 2 ≤ n) (lam : ℝ)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContinuousOn v (upperHalfSpace n))
    (hzero : volume (movingViolationSet lam v) = 0) :
    movingViolationSet lam v = ∅ := by
  exact ((isOpen_movingViolationSet hn lam hv).measure_eq_zero_iff volume).mp hzero

theorem integrableOn_movingHalfSpace_reflection_diff [NeZero n] (hn : 2 ≤ n) (b lam : ℝ)
    (g : ℝ → ℝ) (v : EuclideanSpace ℝ (Fin n) → ℝ) (hv : SatisfiesKelvinIntegralEq b g v)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ upperHalfSpace n) :
    IntegrableOn
      (fun y ↦ (greenKernelK b x y - greenKernelK b (reflectCoord1 lam x) y) *
        y (lastIdx n) ^ b *
        (kelvinSourceTerm b g v y - kelvinSourceTerm b g v (reflectCoord1 lam y)))
      (movingHalfSpace lam) volume := by
  have hx_ref : reflectCoord1 lam x ∈ upperHalfSpace n :=
    reflectCoord1_mem_upperHalfSpace hn lam hx
  rw [satisfiesKelvinIntegralEq_def] at hv
  obtain ⟨hInt_x, _⟩ := hv x hx
  obtain ⟨hInt_xref, _⟩ := hv (reflectCoord1 lam x) hx_ref
  obtain ⟨hInt_x1, hInt_x2, _⟩ :=
    setIntegral_upperHalfSpace_eq_movingHalfSpace_add_reflectCoord1 hn lam hInt_x
  obtain ⟨hInt_xr1, hInt_xr2, _⟩ :=
    setIntegral_upperHalfSpace_eq_movingHalfSpace_add_reflectCoord1 hn lam hInt_xref
  refine IntegrableOn.congr_fun ((hInt_x1.add hInt_x2).sub (hInt_xr1.add hInt_xr2))
    (fun y _ ↦ ?_) (measurableSet_movingHalfSpace lam)
  dsimp only [Pi.add_apply, Pi.sub_apply]
  rw [reflectCoord1_lastIdx hn lam y,
    ← greenKernelK_reflectCoord1_left hn b lam x y,
    greenKernelK_reflectCoord1_both hn b lam x y]
  ring

/-- **Moving-Plane Integral Inequality on $\Sigma_\lambda^-$** (lines 297–302 & 310–315):
Under the hypotheses of Lemma 2.2 (`\label{lem2}`), for all $\lambda > 0$ and
$x \in \Sigma_\lambda$,
$$\begin{aligned}
v(x) - v_\lambda(x)
&\le \int_{\Sigma_\lambda^-} (K_b(x,y) - K_b(x^\lambda, y)) y_n^b
  g(v(y)|y|^{n+b-2}) (v(y)^{\tilde{\tau}} - v_\lambda(y)^{\tilde{\tau}}) \, dy \\
&\le \tilde{\tau} \int_{\Sigma_\lambda^-} (K_b(x,y) - K_b(x^\lambda, y)) y_n^b
  g(v(y)|y|^{n+b-2}) v(y)^{\tilde{\tau}-1} (v(y) - v_\lambda(y)) \, dy \\
&\le \tilde{\tau} \int_{\Sigma_\lambda^-} K_b(x,y) y_n^b
  g(v(y)|y|^{n+b-2}) v(y)^{\tilde{\tau}-1} (v(y) - v_\lambda(y)) \, dy.
\end{aligned}$$

*Source correspondence*: Proof of Lemma 2.2 (`\label{lem2}`), lines 297–302 of
`arXiv:2107.03902v2`. -/
theorem sub_reflectedFun_le_setIntegral_movingViolationSet [NeZero n] (hn : 3 ≤ n)
    {b lam : ℝ} (hb : 0 < b) (hlam : 0 < lam) {f : ℝ → ℝ}
    (hf : IsAdmissibleNonlinearity n b f) {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : SatisfiesKelvinIntegralEq b (quotientNonlinearity n b f) v)
    (hv_cont : ContinuousOn v (upperHalfSpace n))
    (hv_pos : ∀ y ∈ upperHalfSpace n, 0 < v y)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ movingHalfSpace lam) :
    v x - reflectedFun lam v x ≤
      critExp n b *
        ∫ y in movingViolationSet lam v,
          greenKernelK b x y * y (lastIdx n) ^ b *
            quotientNonlinearity n b f (v y * ‖y‖ ^ ((n : ℝ) + b - 2)) *
            v y ^ (critExp n b - 1) * (v y - reflectedFun lam v y) := by
  have hn2 : 2 ≤ n := by omega
  have hx_up : x ∈ upperHalfSpace n := movingHalfSpace_subset_upperHalfSpace lam hx
  let g := quotientNonlinearity n b f
  have hS_meas : MeasurableSet (movingViolationSet lam v) :=
    measurableSet_movingViolationSet hn2 lam hv_cont
  have hS_sub : movingViolationSet lam v ⊆ movingHalfSpace lam :=
    movingViolationSet_subset_movingHalfSpace lam v
  have hΨ_int :
      IntegrableOn
        (fun y ↦ (greenKernelK b x y - greenKernelK b (reflectCoord1 lam x) y) *
          y (lastIdx n) ^ b *
          (kelvinSourceTerm b g v y - kelvinSourceTerm b g v (reflectCoord1 lam y)))
        (movingHalfSpace lam) volume :=
    integrableOn_movingHalfSpace_reflection_diff hn2 b lam g v hv hx_up
  have hunion :
      movingViolationSet lam v ∪ (movingHalfSpace lam \ movingViolationSet lam v) =
        movingHalfSpace lam :=
    union_sdiff_cancel hS_sub
  have hdisj : Disjoint (movingViolationSet lam v)
      (movingHalfSpace lam \ movingViolationSet lam v) :=
    disjoint_sdiff_self_right
  have hΨ_S : IntegrableOn
      (fun y ↦ (greenKernelK b x y - greenKernelK b (reflectCoord1 lam x) y) *
        y (lastIdx n) ^ b *
        (kelvinSourceTerm b g v y - kelvinSourceTerm b g v (reflectCoord1 lam y)))
      (movingViolationSet lam v) volume :=
    hΨ_int.mono_set hS_sub
  have hΨ_compl : IntegrableOn
      (fun y ↦ (greenKernelK b x y - greenKernelK b (reflectCoord1 lam x) y) *
        y (lastIdx n) ^ b *
        (kelvinSourceTerm b g v y - kelvinSourceTerm b g v (reflectCoord1 lam y)))
      (movingHalfSpace lam \ movingViolationSet lam v) volume :=
    hΨ_int.mono_set sdiff_subset
  have hae_ne_x : ∀ᵐ y ∂volume, y ≠ x :=
    compl_mem_ae_iff.mpr (measure_singleton x)
  have hcompl_nonpos :
      (∫ y in movingHalfSpace lam \ movingViolationSet lam v,
        (greenKernelK b x y - greenKernelK b (reflectCoord1 lam x) y) *
          y (lastIdx n) ^ b *
          (kelvinSourceTerm b g v y - kelvinSourceTerm b g v (reflectCoord1 lam y))) ≤ 0 := by
    refine setIntegral_nonpos_of_ae_restrict ?_
    filter_upwards [ae_restrict_of_ae hae_ne_x,
      ae_restrict_mem ((measurableSet_movingHalfSpace lam).diff hS_meas)] with y hyx hy
    obtain ⟨hy_half, hy_not⟩ := hy
    have hy_up : y ∈ upperHalfSpace n := movingHalfSpace_subset_upperHalfSpace lam hy_half
    have hK_nonneg : 0 ≤ greenKernelK b x y - greenKernelK b (reflectCoord1 lam x) y :=
      sub_nonneg.mpr (greenKernelK_reflectCoord1_le hn hb hx hy_half hyx.symm)
    have hyn_nonneg : 0 ≤ y (lastIdx n) ^ b :=
      Real.rpow_nonneg (mem_upperHalfSpace_iff.mp hy_up).le b
    have hsrc_nonpos :
        kelvinSourceTerm b g v y - kelvinSourceTerm b g v (reflectCoord1 lam y) ≤ 0 :=
      sub_nonpos.mpr (kelvinSourceTerm_le_on_compl_movingViolationSet hn hb hlam hf
        hy_half hy_not (hv_pos y hy_up))
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hK_nonneg hyn_nonneg) hsrc_nonpos
  -- Integrability of the majorant on movingViolationSet lam v
  have hInt_dom :
      IntegrableOn
        (fun y ↦ greenKernelK b x y * y (lastIdx n) ^ b * kelvinSourceTerm b g v y)
        (movingViolationSet lam v) volume := by
    rw [satisfiesKelvinIntegralEq_def] at hv
    exact (hv x hx_up).1.mono_set (hS_sub.trans (movingHalfSpace_subset_upperHalfSpace lam))
  have hRHS_meas :
      AEStronglyMeasurable
        (fun y ↦ greenKernelK b x y * y (lastIdx n) ^ b *
          g (v y * ‖y‖ ^ ((n : ℝ) + b - 2)) *
          v y ^ (critExp n b - 1) * (v y - reflectedFun lam v y))
        (volume.restrict (movingViolationSet lam v)) := by
    have hK_eq :
        (fun y ↦ (greenKernelK b x y * y (lastIdx n) ^ b * kelvinSourceTerm b g v y) *
          ((v y - reflectedFun lam v y) / v y)) =ᵐ[volume.restrict (movingViolationSet lam v)]
        (fun y ↦ greenKernelK b x y * y (lastIdx n) ^ b *
          g (v y * ‖y‖ ^ ((n : ℝ) + b - 2)) *
          v y ^ (critExp n b - 1) * (v y - reflectedFun lam v y)) := by
      filter_upwards [ae_restrict_mem hS_meas] with y hy
      have hy_up : y ∈ upperHalfSpace n :=
        movingHalfSpace_subset_upperHalfSpace lam (hS_sub hy)
      have hvy_pos : 0 < v y := hv_pos y hy_up
      have hpow_split : v y ^ critExp n b = v y ^ (critExp n b - 1) * v y := by
        calc
          v y ^ critExp n b = v y ^ (critExp n b - 1 + 1) := by ring_nf
          _ = v y ^ (critExp n b - 1) * v y ^ (1 : ℝ) := Real.rpow_add hvy_pos _ _
          _ = v y ^ (critExp n b - 1) * v y := by rw [Real.rpow_one]
      change (greenKernelK b x y * y (lastIdx n) ^ b * kelvinSourceTerm b g v y) *
          ((v y - reflectedFun lam v y) / v y) =
        greenKernelK b x y * y (lastIdx n) ^ b *
          g (v y * ‖y‖ ^ ((n : ℝ) + b - 2)) *
          v y ^ (critExp n b - 1) * (v y - reflectedFun lam v y)
      rw [kelvinSourceTerm_apply, hpow_split]
      have hne : v y ≠ 0 := hvy_pos.ne'
      field_simp [hne]
    refine AEStronglyMeasurable.congr ?_ hK_eq
    refine hInt_dom.aestronglyMeasurable.mul ?_
    have href_cont : ContinuousOn (reflectedFun lam v) (upperHalfSpace n) :=
      continuousOn_reflectedFun hn2 lam hv_cont
    have hquot_cont :
        ContinuousOn (fun y ↦ (v y - reflectedFun lam v y) / v y)
          (movingViolationSet lam v) := by
      have hsub_up : movingViolationSet lam v ⊆ upperHalfSpace n :=
        hS_sub.trans (movingHalfSpace_subset_upperHalfSpace lam)
      exact ((hv_cont.mono hsub_up).sub (href_cont.mono hsub_up)).div
        (hv_cont.mono hsub_up) fun y hy ↦ (hv_pos y (hsub_up hy)).ne'
    exact hquot_cont.aestronglyMeasurable hS_meas
  have hRHS_int :
      IntegrableOn
        (fun y ↦ greenKernelK b x y * y (lastIdx n) ^ b *
          g (v y * ‖y‖ ^ ((n : ℝ) + b - 2)) *
          v y ^ (critExp n b - 1) * (v y - reflectedFun lam v y))
        (movingViolationSet lam v) volume := by
    refine hInt_dom.mono' hRHS_meas ?_
    filter_upwards [ae_restrict_mem hS_meas] with y hy
    obtain ⟨hy_half, hlt_v⟩ := mem_movingViolationSet_iff.mp hy
    have hy_up : y ∈ upperHalfSpace n := movingHalfSpace_subset_upperHalfSpace lam hy_half
    have hy_ref_up : reflectCoord1 lam y ∈ upperHalfSpace n :=
      reflectCoord1_mem_upperHalfSpace hn2 lam hy_up
    have hvy_pos : 0 < v y := hv_pos y hy_up
    have hvref_pos : 0 < reflectedFun lam v y := by
      rw [reflectedFun_apply]
      exact hv_pos (reflectCoord1 lam y) hy_ref_up
    have hK_nn : 0 ≤ greenKernelK b x y := greenKernelK_nonneg hn hb x y
    have hyn_nn : 0 ≤ y (lastIdx n) ^ b :=
      Real.rpow_nonneg (mem_upperHalfSpace_iff.mp hy_up).le b
    have hnorm_pos : 0 < ‖y‖ := norm_pos_of_mem_upperHalfSpace hy_up
    have hg_nn : 0 ≤ g (v y * ‖y‖ ^ ((n : ℝ) + b - 2)) :=
      quotientNonlinearity_nonneg hn hb hf
        (mul_pos hvy_pos (Real.rpow_pos_of_pos hnorm_pos _))
    have hsub_nn : 0 ≤ v y - reflectedFun lam v y := sub_nonneg.mpr hlt_v.le
    have hsub_le : v y - reflectedFun lam v y ≤ v y := by linarith
    have hpow_split : v y ^ (critExp n b - 1) * v y = v y ^ critExp n b := by
      calc
        v y ^ (critExp n b - 1) * v y =
            v y ^ (critExp n b - 1) * v y ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = v y ^ (critExp n b - 1 + 1) := (Real.rpow_add hvy_pos _ _).symm
        _ = v y ^ critExp n b := by ring_nf
    have hval_nn :
        0 ≤ greenKernelK b x y * y (lastIdx n) ^ b *
          g (v y * ‖y‖ ^ ((n : ℝ) + b - 2)) *
          v y ^ (critExp n b - 1) * (v y - reflectedFun lam v y) := by positivity
    rw [Real.norm_of_nonneg hval_nn, kelvinSourceTerm_apply, ← hpow_split]
    calc
      greenKernelK b x y * y (lastIdx n) ^ b *
          g (v y * ‖y‖ ^ ((n : ℝ) + b - 2)) *
          v y ^ (critExp n b - 1) * (v y - reflectedFun lam v y) ≤
        greenKernelK b x y * y (lastIdx n) ^ b *
          g (v y * ‖y‖ ^ ((n : ℝ) + b - 2)) *
          v y ^ (critExp n b - 1) * v y := by
        refine mul_le_mul_of_nonneg_left hsub_le ?_
        positivity
      _ = greenKernelK b x y * y (lastIdx n) ^ b *
          (g (v y * ‖y‖ ^ ((n : ℝ) + b - 2)) * (v y ^ (critExp n b - 1) * v y)) := by ring
  rw [reflectedFun_apply, lemma_2_1_reflection_identity hn b lam g v hv hx_up,
    ← hunion, setIntegral_union hdisj ((measurableSet_movingHalfSpace lam).diff hS_meas)
      hΨ_S hΨ_compl]
  have hdrop_compl :
      (∫ y in movingViolationSet lam v,
        (greenKernelK b x y - greenKernelK b (reflectCoord1 lam x) y) *
          y (lastIdx n) ^ b *
          (kelvinSourceTerm b g v y - kelvinSourceTerm b g v (reflectCoord1 lam y))) +
      (∫ y in movingHalfSpace lam \ movingViolationSet lam v,
        (greenKernelK b x y - greenKernelK b (reflectCoord1 lam x) y) *
          y (lastIdx n) ^ b *
          (kelvinSourceTerm b g v y - kelvinSourceTerm b g v (reflectCoord1 lam y))) ≤
      ∫ y in movingViolationSet lam v,
        (greenKernelK b x y - greenKernelK b (reflectCoord1 lam x) y) *
          y (lastIdx n) ^ b *
          (kelvinSourceTerm b g v y - kelvinSourceTerm b g v (reflectCoord1 lam y)) := by
    linarith
  refine hdrop_compl.trans ?_
  rw [← MeasureTheory.integral_const_mul]
  refine setIntegral_mono_ae_restrict hΨ_S (hRHS_int.const_mul (critExp n b)) ?_
  filter_upwards [ae_restrict_of_ae hae_ne_x, ae_restrict_mem hS_meas] with y hyx hy
  obtain ⟨hy_half, hlt_v⟩ := mem_movingViolationSet_iff.mp hy
  have hy_up : y ∈ upperHalfSpace n := movingHalfSpace_subset_upperHalfSpace lam hy_half
  have hy_ref_up : reflectCoord1 lam y ∈ upperHalfSpace n :=
    reflectCoord1_mem_upperHalfSpace hn2 lam hy_up
  have hvy_pos : 0 < v y := hv_pos y hy_up
  have hvref_pos : 0 < reflectedFun lam v y := by
    rw [reflectedFun_apply]
    exact hv_pos (reflectCoord1 lam y) hy_ref_up
  have hK_diff_nn : 0 ≤ greenKernelK b x y - greenKernelK b (reflectCoord1 lam x) y :=
    sub_nonneg.mpr (greenKernelK_reflectCoord1_le hn hb hx hy_half hyx.symm)
  have hK_le : greenKernelK b x y - greenKernelK b (reflectCoord1 lam x) y ≤ greenKernelK b x y :=
    sub_le_self _ (greenKernelK_nonneg hn hb (reflectCoord1 lam x) y)
  have hyn_nn : 0 ≤ y (lastIdx n) ^ b :=
    Real.rpow_nonneg (mem_upperHalfSpace_iff.mp hy_up).le b
  have hnorm_pos : 0 < ‖y‖ := norm_pos_of_mem_upperHalfSpace hy_up
  have hg_nn : 0 ≤ g (v y * ‖y‖ ^ ((n : ℝ) + b - 2)) :=
    quotientNonlinearity_nonneg hn hb hf
      (mul_pos hvy_pos (Real.rpow_pos_of_pos hnorm_pos _))
  have hg_anti : AntitoneOn g (Ioi 0) :=
    ((isAdmissibleNonlinearity_iff n b f).mp hf).2.2
  have hsrc_le :
      kelvinSourceTerm b g v y - kelvinSourceTerm b g v (reflectCoord1 lam y) ≤
        g (v y * ‖y‖ ^ ((n : ℝ) + b - 2)) *
          (critExp n b * v y ^ (critExp n b - 1) * (v y - reflectedFun lam v y)) := by
    refine (kelvinSourceTerm_sub_le_on_movingViolationSet hn hb hlam hg_anti hy hvref_pos).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hg_nn
    exact rpow_sub_rpow_le_mul_rpow_sub (one_lt_critExp hn hb).le hvref_pos.le hlt_v.le
  calc
    (greenKernelK b x y - greenKernelK b (reflectCoord1 lam x) y) * y (lastIdx n) ^ b *
        (kelvinSourceTerm b g v y - kelvinSourceTerm b g v (reflectCoord1 lam y)) ≤
      (greenKernelK b x y - greenKernelK b (reflectCoord1 lam x) y) * y (lastIdx n) ^ b *
        (g (v y * ‖y‖ ^ ((n : ℝ) + b - 2)) *
          (critExp n b * v y ^ (critExp n b - 1) * (v y - reflectedFun lam v y))) :=
      mul_le_mul_of_nonneg_left hsrc_le (mul_nonneg hK_diff_nn hyn_nn)
    _ ≤ greenKernelK b x y * y (lastIdx n) ^ b *
        (g (v y * ‖y‖ ^ ((n : ℝ) + b - 2)) *
          (critExp n b * v y ^ (critExp n b - 1) * (v y - reflectedFun lam v y))) := by
      refine mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hK_le hyn_nn) ?_
      have hτ_pos : 0 ≤ critExp n b := (critExp_pos hn hb).le
      have hsub_nn : 0 ≤ v y - reflectedFun lam v y := sub_nonneg.mpr hlt_v.le
      positivity
    _ = critExp n b *
        (greenKernelK b x y * y (lastIdx n) ^ b *
          g (v y * ‖y‖ ^ ((n : ℝ) + b - 2)) *
          v y ^ (critExp n b - 1) * (v y - reflectedFun lam v y)) := by ring

/-- **Riesz Potential Upper Bound on $\Sigma_\lambda^-$** (lines 309–315):
If $g(v(y)|y|^{n+b-2}) \le M_g$ on $\Sigma_\lambda^-$ with $M_g \ge 0$, then for every
$x \in \Sigma_\lambda$,
$$v(x) - v_\lambda(x) \le \tilde{\tau} M_g C_{n,b}
  \int_{\Sigma_\lambda^-} \|x - y\|^{2 - n} v(y)^{\tilde{\tau}-1} (v(y) - v_\lambda(y)) \, dy.$$
Even without assuming integrability of the right-hand side separately, the nonnegative extended
bound via `TauCeti.rieszPotential` holds everywhere:
$$\|(v(x) - v_\lambda(x))_+\|_{\mathrm{enorm}} \le
  \mathrm{ENNReal.ofReal}(\tilde{\tau} M_g C_{n,b}) \cdot
  \mathrm{rieszPotential}\,\mathrm{volume}\,2\,
    (\mathbf{1}_{\Sigma_\lambda^-} \cdot v^{\tilde{\tau}-1} (v - v_\lambda))\,x.$$ -/
theorem enorm_sub_reflectedFun_le_rieszPotential [NeZero n] (hn : 3 ≤ n)
    {b lam M_g : ℝ} (hb : 0 < b) (hlam : 0 < lam) (hMg_nn : 0 ≤ M_g) {f : ℝ → ℝ}
    (hf : IsAdmissibleNonlinearity n b f) {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : SatisfiesKelvinIntegralEq b (quotientNonlinearity n b f) v)
    (hv_cont : ContinuousOn v (upperHalfSpace n))
    (hv_pos : ∀ y ∈ upperHalfSpace n, 0 < v y)
    (hMg : ∀ y ∈ movingViolationSet lam v,
      quotientNonlinearity n b f (v y * ‖y‖ ^ ((n : ℝ) + b - 2)) ≤ M_g)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖(movingViolationSet lam v).indicator (fun z ↦ v z - reflectedFun lam v z) x‖ₑ ≤
      ENNReal.ofReal (critExp n b * M_g * greenUpperBoundConst n b) *
        TauCeti.rieszPotential volume 2
          ((movingViolationSet lam v).indicator
            (fun y ↦ v y ^ (critExp n b - 1) * (v y - reflectedFun lam v y))) x := by
  have hn2 : 2 ≤ n := by omega
  let S := movingViolationSet lam v
  have hS_meas : MeasurableSet S := measurableSet_movingViolationSet hn2 lam hv_cont
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx]
    obtain ⟨hx_half, hx_lt⟩ := mem_movingViolationSet_iff.mp hx
    have hx_up : x ∈ upperHalfSpace n := movingHalfSpace_subset_upperHalfSpace lam hx_half
    have hx_cl : x ∈ closedUpperHalfSpace n := upperHalfSpace_subset_closedUpperHalfSpace hx_up
    have hdiff_pos : 0 < v x - reflectedFun lam v x := sub_pos.mpr hx_lt
    have hle_int := sub_reflectedFun_le_setIntegral_movingViolationSet
      hn hb hlam hf hv hv_cont hv_pos hx_half
    rw [Real.eNorm_of_nonneg hdiff_pos.le]
    refine (ENNReal.ofReal_le_ofReal hle_int).trans ?_
    have hτ_pos : 0 ≤ critExp n b := (critExp_pos hn hb).le
    have hC_pos : 0 ≤ greenUpperBoundConst n b := (greenUpperBoundConst_pos hn hb).le
    rw [ENNReal.ofReal_mul hτ_pos]
    have hInt_enorm :
        ENNReal.ofReal
          (∫ y in S,
            greenKernelK b x y * y (lastIdx n) ^ b *
              quotientNonlinearity n b f (v y * ‖y‖ ^ ((n : ℝ) + b - 2)) *
              v y ^ (critExp n b - 1) * (v y - reflectedFun lam v y)) ≤
        ∫⁻ y in S,
          ‖greenKernelK b x y * y (lastIdx n) ^ b *
            quotientNonlinearity n b f (v y * ‖y‖ ^ ((n : ℝ) + b - 2)) *
            v y ^ (critExp n b - 1) * (v y - reflectedFun lam v y)‖ₑ := by
      refine (ENNReal.ofReal_le_ofReal (Real.le_norm_self _)).trans ?_
      rw [← Real.eNorm_of_nonneg (norm_nonneg _), eNorm_norm]
      exact eNorm_integral_le_lintegral_eNorm _
    have hae_ne_x : ∀ᵐ y ∂volume, y ≠ x :=
      compl_mem_ae_iff.mpr (measure_singleton x)
    have hlint_le :
        (∫⁻ y in S,
          ‖greenKernelK b x y * y (lastIdx n) ^ b *
            quotientNonlinearity n b f (v y * ‖y‖ ^ ((n : ℝ) + b - 2)) *
            v y ^ (critExp n b - 1) * (v y - reflectedFun lam v y)‖ₑ) ≤
        ENNReal.ofReal (M_g * greenUpperBoundConst n b) *
          TauCeti.rieszPotential volume 2
            (S.indicator (fun y ↦ v y ^ (critExp n b - 1) * (v y - reflectedFun lam v y))) x := by
      rw [TauCeti.rieszPotential_def, finrank_euclideanSpace_fin,
        ← lintegral_indicator hS_meas, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [hae_ne_x] with y hyx
      by_cases hy : y ∈ S
      · rw [indicator_of_mem hy, indicator_of_mem hy]
        obtain ⟨hy_half, hy_lt⟩ := mem_movingViolationSet_iff.mp hy
        have hy_up : y ∈ upperHalfSpace n := movingHalfSpace_subset_upperHalfSpace lam hy_half
        have hy_cl : y ∈ closedUpperHalfSpace n := upperHalfSpace_subset_closedUpperHalfSpace hy_up
        have hvy_pos : 0 < v y := hv_pos y hy_up
        have hK_nn : 0 ≤ greenKernelK b x y := greenKernelK_nonneg hn hb x y
        have hyn_nn : 0 ≤ y (lastIdx n) ^ b :=
          Real.rpow_nonneg (mem_upperHalfSpace_iff.mp hy_up).le b
        have hnorm_pos : 0 < ‖y‖ := norm_pos_of_mem_upperHalfSpace hy_up
        have hg_nn : 0 ≤ quotientNonlinearity n b f (v y * ‖y‖ ^ ((n : ℝ) + b - 2)) :=
          quotientNonlinearity_nonneg hn hb hf
            (mul_pos hvy_pos (Real.rpow_pos_of_pos hnorm_pos _))
        have hsub_nn : 0 ≤ v y - reflectedFun lam v y := sub_nonneg.mpr hy_lt.le
        have hK_bound :
            greenKernelK b x y * y (lastIdx n) ^ b ≤
              greenUpperBoundConst n b * ‖x - y‖ ^ (2 - (n : ℝ)) :=
          greenKernelK_mul_lastIdx_rpow_le hn hb hx_cl hy_cl hyx.symm
        have hg_bound :
            quotientNonlinearity n b f (v y * ‖y‖ ^ ((n : ℝ) + b - 2)) ≤ M_g :=
          hMg y hy
        have hprod_le :
            greenKernelK b x y * y (lastIdx n) ^ b *
              quotientNonlinearity n b f (v y * ‖y‖ ^ ((n : ℝ) + b - 2)) *
              v y ^ (critExp n b - 1) * (v y - reflectedFun lam v y) ≤
            (M_g * greenUpperBoundConst n b) *
              ‖x - y‖ ^ (2 - (n : ℝ)) *
              (v y ^ (critExp n b - 1) * (v y - reflectedFun lam v y)) := by
          have h1 :
              greenKernelK b x y * y (lastIdx n) ^ b *
                quotientNonlinearity n b f (v y * ‖y‖ ^ ((n : ℝ) + b - 2)) ≤
              (greenUpperBoundConst n b * ‖x - y‖ ^ (2 - (n : ℝ))) * M_g :=
            mul_le_mul hK_bound hg_bound hg_nn (by positivity)
          have h2 : 0 ≤ v y ^ (critExp n b - 1) * (v y - reflectedFun lam v y) := by positivity
          calc
            greenKernelK b x y * y (lastIdx n) ^ b *
                quotientNonlinearity n b f (v y * ‖y‖ ^ ((n : ℝ) + b - 2)) *
                v y ^ (critExp n b - 1) * (v y - reflectedFun lam v y) =
              (greenKernelK b x y * y (lastIdx n) ^ b *
                quotientNonlinearity n b f (v y * ‖y‖ ^ ((n : ℝ) + b - 2))) *
                (v y ^ (critExp n b - 1) * (v y - reflectedFun lam v y)) := by ring
            _ ≤ ((greenUpperBoundConst n b * ‖x - y‖ ^ (2 - (n : ℝ))) * M_g) *
                (v y ^ (critExp n b - 1) * (v y - reflectedFun lam v y)) :=
              mul_le_mul_of_nonneg_right h1 h2
            _ = (M_g * greenUpperBoundConst n b) *
                ‖x - y‖ ^ (2 - (n : ℝ)) *
                (v y ^ (critExp n b - 1) * (v y - reflectedFun lam v y)) := by ring
        have hxy_pos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hyx.symm
        have hLHS_nn :
            0 ≤ greenKernelK b x y * y (lastIdx n) ^ b *
              quotientNonlinearity n b f (v y * ‖y‖ ^ ((n : ℝ) + b - 2)) *
              v y ^ (critExp n b - 1) * (v y - reflectedFun lam v y) := by positivity
        rw [Real.eNorm_of_nonneg hLHS_nn,
          Real.eNorm_of_nonneg (by positivity :
            0 ≤ v y ^ (critExp n b - 1) * (v y - reflectedFun lam v y)),
          ← eNorm_norm (x - y), Real.eNorm_of_nonneg hxy_pos.le,
          ENNReal.ofReal_rpow_of_pos hxy_pos,
          ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      · simp [hy]
    calc
      ENNReal.ofReal (critExp n b) *
          ENNReal.ofReal
            (∫ y in S,
              greenKernelK b x y * y (lastIdx n) ^ b *
                quotientNonlinearity n b f (v y * ‖y‖ ^ ((n : ℝ) + b - 2)) *
                v y ^ (critExp n b - 1) * (v y - reflectedFun lam v y)) ≤
        ENNReal.ofReal (critExp n b) *
          (ENNReal.ofReal (M_g * greenUpperBoundConst n b) *
            TauCeti.rieszPotential volume 2
              (S.indicator
                (fun y ↦ v y ^ (critExp n b - 1) * (v y - reflectedFun lam v y))) x) :=
        mul_le_mul_of_nonneg_left (hInt_enorm.trans hlint_le) zero_le
      _ = ENNReal.ofReal (critExp n b * M_g * greenUpperBoundConst n b) *
          TauCeti.rieszPotential volume 2
            (S.indicator
              (fun y ↦ v y ^ (critExp n b - 1) * (v y - reflectedFun lam v y))) x := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hτ_pos]
        ring_nf
  · rw [indicator_of_notMem hx, eNorm_zero]
    exact zero_le

/-! ### Hardy–Littlewood–Sobolev Moving-Plane Contraction (Lines 316–335 & 341–348) -/

/-- **Hardy–Littlewood–Sobolev and Generalized Hölder Moving-Plane Contraction** (lines 316–325 &
equation (2.8) `\eqref{s6}` on line 342):
For $n \ge 3$ and $b > 0$, with $q = 2n > \frac{n}{n-2}$, there exists a constant
$C_{\mathrm{MP}} > 0$ depending only on $n$ and $b$ such that whenever $v$ satisfies the Kelvin
integral equation (2.4) and $g(v(y)|y|^{n+b-2}) \le M_g$ on $\Sigma_\lambda^-$ ($M_g \ge 0$),
$$\|v - v_\lambda\|_{L^{2n}(\Sigma_\lambda^-)} \le
  \mathrm{ENNReal.ofReal}(C_{\mathrm{MP}} M_g)
  \|v^{\tilde{\tau}-1}\|_{L^{n/2}(\Sigma_\lambda^-)}
  \|v - v_\lambda\|_{L^{2n}(\Sigma_\lambda^-)}.$$

*Source correspondence*: Proof of Lemma 2.2 (`\label{lem2}`), lines 316–325, and equation (2.8)
(`\eqref{s6}`), line 342 of `arXiv:2107.03902v2`. -/
theorem exists_movingPlane_hls_contraction [NeZero n] (hn : 3 ≤ n) {b : ℝ} (hb : 0 < b) :
    ∃ C_MP > 0, ∀ {lam M_g : ℝ} (_hlam : 0 < lam) (_hMg_nn : 0 ≤ M_g) {f : ℝ → ℝ}
      (_hf : IsAdmissibleNonlinearity n b f) {v : EuclideanSpace ℝ (Fin n) → ℝ}
      (_hv : SatisfiesKelvinIntegralEq b (quotientNonlinearity n b f) v)
      (_hv_cont : ContinuousOn v (upperHalfSpace n))
      (_hv_pos : ∀ y ∈ upperHalfSpace n, 0 < v y)
      (_hMg : ∀ y ∈ movingViolationSet lam v,
        quotientNonlinearity n b f (v y * ‖y‖ ^ ((n : ℝ) + b - 2)) ≤ M_g),
      eLpNorm (fun x ↦ v x - reflectedFun lam v x) (2 * (n : ℝ≥0∞))
          (volume.restrict (movingViolationSet lam v)) ≤
        ENNReal.ofReal (C_MP * M_g) *
          eLpNorm (fun y ↦ v y ^ (critExp n b - 1)) ((n : ℝ≥0∞) / 2)
            (volume.restrict (movingViolationSet lam v)) *
          eLpNorm (fun x ↦ v x - reflectedFun lam v x) (2 * (n : ℝ≥0∞))
            (volume.restrict (movingViolationSet lam v)) := by
  have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  let q : ℝ≥0 := 2 * (n : ℝ≥0)
  let p : ℝ≥0 := 2 * (n : ℝ≥0) / 5
  let r₀ : ℝ≥0 := (n : ℝ≥0) / 2
  have hp : 1 < p := by
    rw [ ← NNReal.coe_lt_coe]
    dsimp [p]
    push_cast
    linarith
  have hpq : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - 2 / (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) := by
    rw [finrank_euclideanSpace_fin]
    dsimp [q, p]
    push_cast
    field_simp [hn_pos.ne']
    ring
  obtain ⟨C_HLS, hC_HLS⟩ :=
    TauCeti.exists_eLpNorm_rieszPotential_le
      (E := EuclideanSpace ℝ (Fin n)) (F := ℝ) volume two_pos hp hpq
  have hp_pos : (0 : ℝ≥0∞) < (p : ℝ≥0∞) := by
    exact_mod_cast ( zero_lt_one.trans hp )
  have hr₀_ne : r₀ ≠ 0 := by
    rw [← NNReal.coe_ne_zero]
    dsimp [r₀]
    push_cast
    positivity
  have hq_ne : q ≠ 0 := by
    rw [← NNReal.coe_ne_zero]
    dsimp [q]
    push_cast
    positivity
  have hp_ne : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hHolder : ENNReal.HolderTriple (r₀ : ℝ≥0∞) (q : ℝ≥0∞) (p : ℝ≥0∞) := by
    refine ⟨?_⟩
    rw [← ENNReal.coe_inv hr₀_ne, ← ENNReal.coe_inv hq_ne, ← ENNReal.coe_inv hp_ne,
      ← ENNReal.coe_add, ENNReal.coe_inj, ← NNReal.coe_inj]
    dsimp [r₀, q, p]
    push_cast
    field_simp [hn_pos.ne']
    ring
  let C_MP : ℝ := critExp n b * greenUpperBoundConst n b * ((C_HLS : ℝ) + 1)
  have hC_MP_pos : 0 < C_MP :=
    mul_pos (mul_pos (critExp_pos hn hb) (greenUpperBoundConst_pos hn hb)) (by positivity)
  refine ⟨C_MP, hC_MP_pos, ?_⟩
  intro lam M_g hlam hMg_nn f hf v hv hv_cont hv_pos hMg
  have hn2 : 2 ≤ n := by omega
  let S := movingViolationSet lam v
  have hS_meas : MeasurableSet S := measurableSet_movingViolationSet hn2 lam hv_cont
  have hS_sub : S ⊆ upperHalfSpace n :=
    (movingViolationSet_subset_movingHalfSpace lam v).trans
      (movingHalfSpace_subset_upperHalfSpace lam)
  let w : EuclideanSpace ℝ (Fin n) → ℝ :=
    S.indicator (fun z ↦ v z - reflectedFun lam v z)
  let φ : EuclideanSpace ℝ (Fin n) → ℝ :=
    S.indicator (fun y ↦ v y ^ (critExp n b - 1))
  have hφw :
      (φ • w) =
        S.indicator (fun y ↦ v y ^ (critExp n b - 1) * (v y - reflectedFun lam v y)) := by
    ext y
    by_cases hy : y ∈ S <;> simp [φ, w, hy]
  have hw_meas : AEStronglyMeasurable w volume := by
    rw [aestronglyMeasurable_indicator_iff hS_meas]
    exact ((hv_cont.sub (continuousOn_reflectedFun hn2 lam hv_cont)).mono
      hS_sub).aestronglyMeasurable hS_meas
  have hq_eq : (q : ℝ≥0∞) = 2 * (n : ℝ≥0∞) := by
    simp [q]
  have hq_pos : (0 : ℝ≥0∞) < (q : ℝ≥0∞) := ENNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hq_ne)
  have hr₀_eq : (r₀ : ℝ≥0∞) = (n : ℝ≥0∞) / 2 := by
    simp [r₀]
  rw [← hq_eq, ← hr₀_eq,
    ← eLpNorm_indicator_eq_eLpNorm_restrict (f := fun x ↦ v x - reflectedFun lam v x)
      hS_meas.nullMeasurableSet,
    ← eLpNorm_indicator_eq_eLpNorm_restrict (f := fun y ↦ v y ^ (critExp n b - 1))
      hS_meas.nullMeasurableSet]
  change eLpNorm w (q : ℝ≥0∞) volume ≤
    ENNReal.ofReal (C_MP * M_g) * eLpNorm φ (r₀ : ℝ≥0∞) volume * eLpNorm w (q : ℝ≥0∞) volume
  have hpoint :
      ∀ x, ‖w x‖ₑ ≤
        ENNReal.ofReal (critExp n b * M_g * greenUpperBoundConst n b) *
          TauCeti.rieszPotential volume 2 (φ • w) x := by
    intro x
    rw [hφw]
    exact enorm_sub_reflectedFun_le_rieszPotential hn hb hlam hMg_nn hf hv hv_cont hv_pos hMg x
  have hmono :
      eLpNorm w (q : ℝ≥0∞) volume ≤
        eLpNorm
          (fun x ↦ ENNReal.ofReal (critExp n b * M_g * greenUpperBoundConst n b) *
            TauCeti.rieszPotential volume 2 (φ • w) x)
          (q : ℝ≥0∞) volume := by
    refine eLpNorm_mono_eNorm hw_meas fun x ↦ ?_
    rw [eNorm_eq_self]
    exact hpoint x
  have hconst_pull :
      eLpNorm
        (fun x ↦ ENNReal.ofReal (critExp n b * M_g * greenUpperBoundConst n b) *
          TauCeti.rieszPotential volume 2 (φ • w) x)
        (q : ℝ≥0∞) volume =
      ENNReal.ofReal (critExp n b * M_g * greenUpperBoundConst n b) *
        eLpNorm (TauCeti.rieszPotential volume 2 (φ • w)) (q : ℝ≥0∞) volume :=
    eLpNorm_const_mul_ennreal_of_pos hq_pos
  have hhls := hC_HLS (φ • w)
  have hholder_step :
      eLpNorm (φ • w) (p : ℝ≥0∞) volume ≤
        eLpNorm φ (r₀ : ℝ≥0∞) volume * eLpNorm w (q : ℝ≥0∞) volume :=
    eLpNorm_smul_le_mul_eLpNorm_of_pos hp_pos (hpqr := hHolder)
  have hC_le :
      ENNReal.ofReal (critExp n b * M_g * greenUpperBoundConst n b) * (C_HLS : ℝ≥0∞) ≤
        ENNReal.ofReal (C_MP * M_g) := by
    have hτ_nn : 0 ≤ critExp n b := (critExp_pos hn hb).le
    have hD_nn : 0 ≤ greenUpperBoundConst n b := (greenUpperBoundConst_pos hn hb).le
    have hCH_eq : (C_HLS : ℝ≥0∞) = ENNReal.ofReal (C_HLS : ℝ) :=
      (ENNReal.ofReal_coe_nnreal).symm
    rw [hCH_eq, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp [C_MP]
    have hprod_nn : 0 ≤ critExp n b * greenUpperBoundConst n b * M_g := by positivity
    linarith
  calc
    eLpNorm w (q : ℝ≥0∞) volume ≤
        ENNReal.ofReal (critExp n b * M_g * greenUpperBoundConst n b) *
          eLpNorm (TauCeti.rieszPotential volume 2 (φ • w)) (q : ℝ≥0∞) volume :=
      hmono.trans_eq hconst_pull
    _ ≤ ENNReal.ofReal (critExp n b * M_g * greenUpperBoundConst n b) *
          ((C_HLS : ℝ≥0∞) * eLpNorm (φ • w) (p : ℝ≥0∞) volume) :=
      mul_le_mul_of_nonneg_left hhls zero_le
    _ ≤ ENNReal.ofReal (critExp n b * M_g * greenUpperBoundConst n b) *
          ((C_HLS : ℝ≥0∞) *
            (eLpNorm φ (r₀ : ℝ≥0∞) volume * eLpNorm w (q : ℝ≥0∞) volume)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hholder_step zero_le) zero_le
    _ = (ENNReal.ofReal (critExp n b * M_g * greenUpperBoundConst n b) * (C_HLS : ℝ≥0∞)) *
          eLpNorm φ (r₀ : ℝ≥0∞) volume * eLpNorm w (q : ℝ≥0∞) volume := by ring
    _ ≤ ENNReal.ofReal (C_MP * M_g) *
          eLpNorm φ (r₀ : ℝ≥0∞) volume * eLpNorm w (q : ℝ≥0∞) volume := by
      gcongr

end Papers.arxiv_2107_03902
