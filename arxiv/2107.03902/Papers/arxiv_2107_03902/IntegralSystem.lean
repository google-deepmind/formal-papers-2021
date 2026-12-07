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

public import Papers.arxiv_2107_03902.MovingPlaneLemmas
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Geometry.Euclidean.Inversion
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Section 4: Moving-Plane Reflection and Symmetry Lemmas 4.1–4.3 for the Integral System

This module formalizes the moving-plane lemmas of Section 4 (*Integral system*, lines 702–789) of
Yating Niu, *Liouville type theorem of integral equation with anisotropic structure*
(`arXiv:2107.03902v2`), building on `Papers/arxiv-2107.03902/Symmetry.lean` under standard Lean
axioms:

- **Lemma 4.1** (`\label{lem4}`, `lemma_4_1_system_reflection_identity`, lines 728–739): coupled
  moving-plane reflection integral identities for the Kelvin-transformed pair $(w, z)$ satisfying
  system (4.2).
- Cross-component moving-plane integral inequality on $\Sigma_\lambda^z$ and $\Sigma_\lambda^w$,
  cross-component Riesz potential upper bound, and cross-component Hardy–Littlewood–Sobolev /
  generalized Hölder inequality (lines 743–750).
- Coupled moving-plane contraction inequalities (4.3)–(4.4) (`\eqref{s15}`, `\eqref{s16}`,
  `exists_system_movingPlane_hls_contraction`, lines 751–760).
- Asymptotic $L^{\frac{2n}{n+b-2}}(\mathbb{R}^n_+ \setminus B_r(0)) \cap
  L^\infty(\mathbb{R}^n_+ \setminus B_r(0))$ decay of the Kelvin transforms
  $w = \text{anisotropicKelvin } b\, u$ and $z = \text{anisotropicKelvin } b\, v$ (line 727).
- **Lemma 4.2** (`\label{lem5}`, `lemma_4_2_system_moving_plane_start`, lines 740–770) and
  **Lemma 4.3** (`\label{lem6}`, `lemma_4_3_system_moving_plane_critical`, lines 771–789).
-/

public section

namespace Papers.arxiv_2107_03902

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

variable {n : ℕ}

/-! ### Single-Component Reflection Identity and Lemma 4.1 (`\label{lem4}`) -/

theorem integrableOn_movingHalfSpace_component_reflection_diff [NeZero n] (hn : 2 ≤ n)
    (b lam : ℝ) (h : ℝ → ℝ) (w z : EuclideanSpace ℝ (Fin n) → ℝ)
    (hw : ∀ x ∈ upperHalfSpace n,
      IntegrableOn (fun y ↦ greenKernelK b x y * y (lastIdx n) ^ b * kelvinSourceTerm b h z y)
        (upperHalfSpace n) volume ∧
      w x = ∫ y in upperHalfSpace n,
        greenKernelK b x y * y (lastIdx n) ^ b * kelvinSourceTerm b h z y)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ upperHalfSpace n) :
    IntegrableOn
      (fun y ↦ (greenKernelK b x y - greenKernelK b (reflectCoord1 lam x) y) *
        y (lastIdx n) ^ b *
        (kelvinSourceTerm b h z y - kelvinSourceTerm b h z (reflectCoord1 lam y)))
      (movingHalfSpace lam) volume := by
  have hx_ref : reflectCoord1 lam x ∈ upperHalfSpace n :=
    reflectCoord1_mem_upperHalfSpace hn lam hx
  obtain ⟨hInt_x, _⟩ := hw x hx
  obtain ⟨hInt_xref, _⟩ := hw (reflectCoord1 lam x) hx_ref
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

/-- Single-component reflection integral identity for one equation of the Kelvin-transformed
system (4.2) (lines 720–736). -/
theorem component_reflection_identity [NeZero n] (hn : 3 ≤ n) (b lam : ℝ) (h : ℝ → ℝ)
    (w z : EuclideanSpace ℝ (Fin n) → ℝ)
    (hw : ∀ x ∈ upperHalfSpace n,
      IntegrableOn (fun y ↦ greenKernelK b x y * y (lastIdx n) ^ b * kelvinSourceTerm b h z y)
        (upperHalfSpace n) volume ∧
      w x = ∫ y in upperHalfSpace n,
        greenKernelK b x y * y (lastIdx n) ^ b * kelvinSourceTerm b h z y)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ upperHalfSpace n) :
    w x - reflectedFun lam w x =
      ∫ y in movingHalfSpace lam,
        (greenKernelK b x y - greenKernelK b (reflectCoord1 lam x) y) * y (lastIdx n) ^ b *
          (kelvinSourceTerm b h z y - kelvinSourceTerm b h z (reflectCoord1 lam y)) := by
  have hn2 : 2 ≤ n := by omega
  have hx_ref : reflectCoord1 lam x ∈ upperHalfSpace n :=
    reflectCoord1_mem_upperHalfSpace hn2 lam hx
  obtain ⟨hInt_x, hwx⟩ := hw x hx
  obtain ⟨hInt_xref, hwxref⟩ := hw (reflectCoord1 lam x) hx_ref
  obtain ⟨hInt_x1, hInt_x2, hdecomp_x⟩ :=
    setIntegral_upperHalfSpace_eq_movingHalfSpace_add_reflectCoord1 hn2 lam hInt_x
  obtain ⟨hInt_xr1, hInt_xr2, hdecomp_xr⟩ :=
    setIntegral_upperHalfSpace_eq_movingHalfSpace_add_reflectCoord1 hn2 lam hInt_xref
  have hsub := integral_sub (hInt_x1.add hInt_x2) (hInt_xr1.add hInt_xr2)
  rw [reflectedFun_apply, hwx, hwxref, hdecomp_x, hdecomp_xr]
  refine hsub.symm.trans ?_
  refine setIntegral_congr_fun (measurableSet_movingHalfSpace lam) fun y _ ↦ ?_
  dsimp only [Pi.add_apply, Pi.sub_apply]
  rw [reflectCoord1_lastIdx hn2 lam y,
    ← greenKernelK_reflectCoord1_left hn2 b lam x y,
    greenKernelK_reflectCoord1_both hn2 b lam x y]
  ring

/-- **Lemma 4.1** (`\label{lem4}`, lines 728–739):
For $n \ge 3$, $b \in \mathbb{R}$, $\lambda \in \mathbb{R}$, if $(w, z)$ satisfies the
Kelvin-transformed integral system (4.2) (`SatisfiesKelvinIntegralSystem b h k w z`), then for
every $x \in \mathbb{R}^n_+$,
$$\begin{aligned}
w(x) - w_\lambda(x) &= \int_{\Sigma_\lambda} (K_b(x,y) - K_b(x^\lambda, y)) y_n^b
  \left[h(z(y)|y|^{n+b-2}) z(y)^{\tilde{\tau}} -
    h(z(y^\lambda)|y^\lambda|^{n+b-2}) z(y^\lambda)^{\tilde{\tau}}\right] dy, \\
z(x) - z_\lambda(x) &= \int_{\Sigma_\lambda} (K_b(x,y) - K_b(x^\lambda, y)) y_n^b
  \left[k(w(y)|y|^{n+b-2}) w(y)^{\tilde{\tau}} -
    k(w(y^\lambda)|y^\lambda|^{n+b-2}) w(y^\lambda)^{\tilde{\tau}}\right] dy.
\end{aligned}$$

*Source correspondence*: Lemma 4.1 (`\label{lem4}`), lines 728–739 of `arXiv:2107.03902v2`. -/
theorem lemma_4_1_system_reflection_identity [NeZero n] (hn : 3 ≤ n) (b lam : ℝ) (h k : ℝ → ℝ)
    (w z : EuclideanSpace ℝ (Fin n) → ℝ) (hwz : SatisfiesKelvinIntegralSystem b h k w z)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ upperHalfSpace n) :
    (w x - reflectedFun lam w x =
      ∫ y in movingHalfSpace lam,
        (greenKernelK b x y - greenKernelK b (reflectCoord1 lam x) y) * y (lastIdx n) ^ b *
          (kelvinSourceTerm b h z y - kelvinSourceTerm b h z (reflectCoord1 lam y))) ∧
    (z x - reflectedFun lam z x =
      ∫ y in movingHalfSpace lam,
        (greenKernelK b x y - greenKernelK b (reflectCoord1 lam x) y) * y (lastIdx n) ^ b *
          (kelvinSourceTerm b k w y - kelvinSourceTerm b k w (reflectCoord1 lam y))) := by
  rw [satisfiesKelvinIntegralSystem_def] at hwz
  exact ⟨component_reflection_identity hn b lam h w z hwz.1 hx,
    component_reflection_identity hn b lam k z w hwz.2 hx⟩

/-! ### Cross-Component Moving-Plane Integral Bound, Riesz Potential Bound, and HLS Contraction -/

/-- **Cross-Component Moving-Plane Integral Inequality** (lines 743–749):
Under the nonlinearity hypotheses on $f$ (`IsAdmissibleNonlinearity n b f`), if $(w, z)$ satisfies
the first equation of the Kelvin integral system (4.2) with
$h = \text{quotientNonlinearity } n\, b\, f$, then for all $\lambda > 0$ and $x \in \Sigma_\lambda$,
$$w(x) - w_\lambda(x) \le \tilde{\tau} \int_{\Sigma_\lambda^z} K_b(x,y) y_n^b
  h(z(y)|y|^{n+b-2}) z(y)^{\tilde{\tau}-1} (z(y) - z_\lambda(y)) \, dy.$$

*Source correspondence*: Proof of Lemma 4.2 (`\label{lem5}`), lines 743–749 of
`arXiv:2107.03902v2`. -/
theorem sub_reflectedFun_le_setIntegral_cross [NeZero n] (hn : 3 ≤ n)
    {b lam : ℝ} (hb : 0 < b) (hlam : 0 < lam) {f : ℝ → ℝ}
    (hf : IsAdmissibleNonlinearity n b f) {w z : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : ∀ x ∈ upperHalfSpace n,
      IntegrableOn
        (fun y ↦ greenKernelK b x y * y (lastIdx n) ^ b *
          kelvinSourceTerm b (quotientNonlinearity n b f) z y)
        (upperHalfSpace n) volume ∧
      w x = ∫ y in upperHalfSpace n,
        greenKernelK b x y * y (lastIdx n) ^ b *
          kelvinSourceTerm b (quotientNonlinearity n b f) z y)
    (hz_cont : ContinuousOn z (upperHalfSpace n))
    (hz_pos : ∀ y ∈ upperHalfSpace n, 0 < z y)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ movingHalfSpace lam) :
    w x - reflectedFun lam w x ≤
      critExp n b *
        ∫ y in movingViolationSet lam z,
          greenKernelK b x y * y (lastIdx n) ^ b *
            quotientNonlinearity n b f (z y * ‖y‖ ^ ((n : ℝ) + b - 2)) *
            z y ^ (critExp n b - 1) * (z y - reflectedFun lam z y) := by
  have hn2 : 2 ≤ n := by omega
  have hx_up : x ∈ upperHalfSpace n := movingHalfSpace_subset_upperHalfSpace lam hx
  let h := quotientNonlinearity n b f
  have hS_meas : MeasurableSet (movingViolationSet lam z) :=
    measurableSet_movingViolationSet hn2 lam hz_cont
  have hS_sub : movingViolationSet lam z ⊆ movingHalfSpace lam :=
    movingViolationSet_subset_movingHalfSpace lam z
  have hΨ_int :
      IntegrableOn
        (fun y ↦ (greenKernelK b x y - greenKernelK b (reflectCoord1 lam x) y) *
          y (lastIdx n) ^ b *
          (kelvinSourceTerm b h z y - kelvinSourceTerm b h z (reflectCoord1 lam y)))
        (movingHalfSpace lam) volume :=
    integrableOn_movingHalfSpace_component_reflection_diff hn2 b lam h w z hw hx_up
  have hunion :
      movingViolationSet lam z ∪ (movingHalfSpace lam \ movingViolationSet lam z) =
        movingHalfSpace lam :=
    union_sdiff_cancel hS_sub
  have hdisj : Disjoint (movingViolationSet lam z)
      (movingHalfSpace lam \ movingViolationSet lam z) :=
    disjoint_sdiff_self_right
  have hΨ_S : IntegrableOn
      (fun y ↦ (greenKernelK b x y - greenKernelK b (reflectCoord1 lam x) y) *
        y (lastIdx n) ^ b *
        (kelvinSourceTerm b h z y - kelvinSourceTerm b h z (reflectCoord1 lam y)))
      (movingViolationSet lam z) volume :=
    hΨ_int.mono_set hS_sub
  have hΨ_compl : IntegrableOn
      (fun y ↦ (greenKernelK b x y - greenKernelK b (reflectCoord1 lam x) y) *
        y (lastIdx n) ^ b *
        (kelvinSourceTerm b h z y - kelvinSourceTerm b h z (reflectCoord1 lam y)))
      (movingHalfSpace lam \ movingViolationSet lam z) volume :=
    hΨ_int.mono_set sdiff_subset
  have hae_ne_x : ∀ᵐ y ∂volume, y ≠ x :=
    compl_mem_ae_iff.mpr (measure_singleton x)
  have hcompl_nonpos :
      (∫ y in movingHalfSpace lam \ movingViolationSet lam z,
        (greenKernelK b x y - greenKernelK b (reflectCoord1 lam x) y) *
          y (lastIdx n) ^ b *
          (kelvinSourceTerm b h z y - kelvinSourceTerm b h z (reflectCoord1 lam y))) ≤ 0 := by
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
        kelvinSourceTerm b h z y - kelvinSourceTerm b h z (reflectCoord1 lam y) ≤ 0 :=
      sub_nonpos.mpr (kelvinSourceTerm_le_on_compl_movingViolationSet hn hb hlam hf
        hy_half hy_not (hz_pos y hy_up))
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hK_nonneg hyn_nonneg) hsrc_nonpos
  have hInt_dom :
      IntegrableOn
        (fun y ↦ greenKernelK b x y * y (lastIdx n) ^ b * kelvinSourceTerm b h z y)
        (movingViolationSet lam z) volume :=
    (hw x hx_up).1.mono_set (hS_sub.trans (movingHalfSpace_subset_upperHalfSpace lam))
  have hRHS_meas :
      AEStronglyMeasurable
        (fun y ↦ greenKernelK b x y * y (lastIdx n) ^ b *
          h (z y * ‖y‖ ^ ((n : ℝ) + b - 2)) *
          z y ^ (critExp n b - 1) * (z y - reflectedFun lam z y))
        (volume.restrict (movingViolationSet lam z)) := by
    have hK_eq :
        (fun y ↦ (greenKernelK b x y * y (lastIdx n) ^ b * kelvinSourceTerm b h z y) *
          ((z y - reflectedFun lam z y) / z y)) =ᵐ[volume.restrict (movingViolationSet lam z)]
        (fun y ↦ greenKernelK b x y * y (lastIdx n) ^ b *
          h (z y * ‖y‖ ^ ((n : ℝ) + b - 2)) *
          z y ^ (critExp n b - 1) * (z y - reflectedFun lam z y)) := by
      filter_upwards [ae_restrict_mem hS_meas] with y hy
      have hy_up : y ∈ upperHalfSpace n :=
        movingHalfSpace_subset_upperHalfSpace lam (hS_sub hy)
      have hzy_pos : 0 < z y := hz_pos y hy_up
      have hpow_split : z y ^ critExp n b = z y ^ (critExp n b - 1) * z y := by
        calc
          z y ^ critExp n b = z y ^ (critExp n b - 1 + 1) := by ring_nf
          _ = z y ^ (critExp n b - 1) * z y ^ (1 : ℝ) := Real.rpow_add hzy_pos _ _
          _ = z y ^ (critExp n b - 1) * z y := by rw [Real.rpow_one]
      change (greenKernelK b x y * y (lastIdx n) ^ b * kelvinSourceTerm b h z y) *
          ((z y - reflectedFun lam z y) / z y) =
        greenKernelK b x y * y (lastIdx n) ^ b *
          h (z y * ‖y‖ ^ ((n : ℝ) + b - 2)) *
          z y ^ (critExp n b - 1) * (z y - reflectedFun lam z y)
      rw [kelvinSourceTerm_apply, hpow_split]
      have hne : z y ≠ 0 := hzy_pos.ne'
      field_simp [hne]
    refine AEStronglyMeasurable.congr ?_ hK_eq
    refine hInt_dom.aestronglyMeasurable.mul ?_
    have href_cont : ContinuousOn (reflectedFun lam z) (upperHalfSpace n) :=
      continuousOn_reflectedFun hn2 lam hz_cont
    have hquot_cont :
        ContinuousOn (fun y ↦ (z y - reflectedFun lam z y) / z y)
          (movingViolationSet lam z) := by
      have hsub_up : movingViolationSet lam z ⊆ upperHalfSpace n :=
        hS_sub.trans (movingHalfSpace_subset_upperHalfSpace lam)
      exact ((hz_cont.mono hsub_up).sub (href_cont.mono hsub_up)).div
        (hz_cont.mono hsub_up) fun y hy ↦ (hz_pos y (hsub_up hy)).ne'
    exact hquot_cont.aestronglyMeasurable hS_meas
  have hRHS_int :
      IntegrableOn
        (fun y ↦ greenKernelK b x y * y (lastIdx n) ^ b *
          h (z y * ‖y‖ ^ ((n : ℝ) + b - 2)) *
          z y ^ (critExp n b - 1) * (z y - reflectedFun lam z y))
        (movingViolationSet lam z) volume := by
    refine hInt_dom.mono' hRHS_meas ?_
    filter_upwards [ae_restrict_mem hS_meas] with y hy
    obtain ⟨hy_half, hlt_z⟩ := mem_movingViolationSet_iff.mp hy
    have hy_up : y ∈ upperHalfSpace n := movingHalfSpace_subset_upperHalfSpace lam hy_half
    have hzy_pos : 0 < z y := hz_pos y hy_up
    have hK_nn : 0 ≤ greenKernelK b x y := greenKernelK_nonneg hn hb x y
    have hyn_nn : 0 ≤ y (lastIdx n) ^ b :=
      Real.rpow_nonneg (mem_upperHalfSpace_iff.mp hy_up).le b
    have hnorm_pos : 0 < ‖y‖ := norm_pos_of_mem_upperHalfSpace hy_up
    have hh_nn : 0 ≤ h (z y * ‖y‖ ^ ((n : ℝ) + b - 2)) :=
      quotientNonlinearity_nonneg hn hb hf
        (mul_pos hzy_pos (Real.rpow_pos_of_pos hnorm_pos _))
    have hsub_nn : 0 ≤ z y - reflectedFun lam z y := sub_nonneg.mpr hlt_z.le
    have hsub_le : z y - reflectedFun lam z y ≤ z y := by
      have hy_ref_up : reflectCoord1 lam y ∈ upperHalfSpace n :=
        reflectCoord1_mem_upperHalfSpace hn2 lam hy_up
      have hzref_pos : 0 < reflectedFun lam z y := by
        rw [reflectedFun_apply]
        exact hz_pos (reflectCoord1 lam y) hy_ref_up
      linarith
    have hpow_split : z y ^ (critExp n b - 1) * z y = z y ^ critExp n b := by
      calc
        z y ^ (critExp n b - 1) * z y =
            z y ^ (critExp n b - 1) * z y ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = z y ^ (critExp n b - 1 + 1) := (Real.rpow_add hzy_pos _ _).symm
        _ = z y ^ critExp n b := by ring_nf
    have hval_nn :
        0 ≤ greenKernelK b x y * y (lastIdx n) ^ b *
          h (z y * ‖y‖ ^ ((n : ℝ) + b - 2)) *
          z y ^ (critExp n b - 1) * (z y - reflectedFun lam z y) := by positivity
    rw [Real.norm_of_nonneg hval_nn, kelvinSourceTerm_apply, ← hpow_split]
    calc
      greenKernelK b x y * y (lastIdx n) ^ b *
          h (z y * ‖y‖ ^ ((n : ℝ) + b - 2)) *
          z y ^ (critExp n b - 1) * (z y - reflectedFun lam z y) ≤
        greenKernelK b x y * y (lastIdx n) ^ b *
          h (z y * ‖y‖ ^ ((n : ℝ) + b - 2)) *
          z y ^ (critExp n b - 1) * z y := by
        refine mul_le_mul_of_nonneg_left hsub_le ?_
        positivity
      _ = greenKernelK b x y * y (lastIdx n) ^ b *
          (h (z y * ‖y‖ ^ ((n : ℝ) + b - 2)) * (z y ^ (critExp n b - 1) * z y)) := by ring
  rw [component_reflection_identity hn b lam h w z hw hx_up,
    ← hunion, setIntegral_union hdisj ((measurableSet_movingHalfSpace lam).diff hS_meas)
      hΨ_S hΨ_compl]
  have hdrop_compl :
      (∫ y in movingViolationSet lam z,
        (greenKernelK b x y - greenKernelK b (reflectCoord1 lam x) y) *
          y (lastIdx n) ^ b *
          (kelvinSourceTerm b h z y - kelvinSourceTerm b h z (reflectCoord1 lam y))) +
      (∫ y in movingHalfSpace lam \ movingViolationSet lam z,
        (greenKernelK b x y - greenKernelK b (reflectCoord1 lam x) y) *
          y (lastIdx n) ^ b *
          (kelvinSourceTerm b h z y - kelvinSourceTerm b h z (reflectCoord1 lam y))) ≤
      ∫ y in movingViolationSet lam z,
        (greenKernelK b x y - greenKernelK b (reflectCoord1 lam x) y) *
          y (lastIdx n) ^ b *
          (kelvinSourceTerm b h z y - kelvinSourceTerm b h z (reflectCoord1 lam y)) := by
    linarith
  refine hdrop_compl.trans ?_
  rw [← MeasureTheory.integral_const_mul]
  refine setIntegral_mono_ae_restrict hΨ_S (hRHS_int.const_mul (critExp n b)) ?_
  filter_upwards [ae_restrict_of_ae hae_ne_x, ae_restrict_mem hS_meas] with y hyx hy
  obtain ⟨hy_half, hlt_z⟩ := mem_movingViolationSet_iff.mp hy
  have hy_up : y ∈ upperHalfSpace n := movingHalfSpace_subset_upperHalfSpace lam hy_half
  have hy_ref_up : reflectCoord1 lam y ∈ upperHalfSpace n :=
    reflectCoord1_mem_upperHalfSpace hn2 lam hy_up
  have hzy_pos : 0 < z y := hz_pos y hy_up
  have hzref_pos : 0 < reflectedFun lam z y := by
    rw [reflectedFun_apply]
    exact hz_pos (reflectCoord1 lam y) hy_ref_up
  have hK_diff_nn : 0 ≤ greenKernelK b x y - greenKernelK b (reflectCoord1 lam x) y :=
    sub_nonneg.mpr (greenKernelK_reflectCoord1_le hn hb hx hy_half hyx.symm)
  have hK_le : greenKernelK b x y - greenKernelK b (reflectCoord1 lam x) y ≤ greenKernelK b x y :=
    sub_le_self _ (greenKernelK_nonneg hn hb (reflectCoord1 lam x) y)
  have hyn_nn : 0 ≤ y (lastIdx n) ^ b :=
    Real.rpow_nonneg (mem_upperHalfSpace_iff.mp hy_up).le b
  have hnorm_pos : 0 < ‖y‖ := norm_pos_of_mem_upperHalfSpace hy_up
  have hh_nn : 0 ≤ h (z y * ‖y‖ ^ ((n : ℝ) + b - 2)) :=
    quotientNonlinearity_nonneg hn hb hf
      (mul_pos hzy_pos (Real.rpow_pos_of_pos hnorm_pos _))
  have hh_anti : AntitoneOn h (Ioi 0) :=
    ((isAdmissibleNonlinearity_iff n b f).mp hf).2.2
  have hsrc_le :
      kelvinSourceTerm b h z y - kelvinSourceTerm b h z (reflectCoord1 lam y) ≤
        h (z y * ‖y‖ ^ ((n : ℝ) + b - 2)) *
          (critExp n b * z y ^ (critExp n b - 1) * (z y - reflectedFun lam z y)) := by
    refine (kelvinSourceTerm_sub_le_on_movingViolationSet hn hb hlam hh_anti hy hzref_pos).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hh_nn
    exact rpow_sub_rpow_le_mul_rpow_sub (one_lt_critExp hn hb).le hzref_pos.le hlt_z.le
  calc
    (greenKernelK b x y - greenKernelK b (reflectCoord1 lam x) y) * y (lastIdx n) ^ b *
        (kelvinSourceTerm b h z y - kelvinSourceTerm b h z (reflectCoord1 lam y)) ≤
      (greenKernelK b x y - greenKernelK b (reflectCoord1 lam x) y) * y (lastIdx n) ^ b *
        (h (z y * ‖y‖ ^ ((n : ℝ) + b - 2)) *
          (critExp n b * z y ^ (critExp n b - 1) * (z y - reflectedFun lam z y))) :=
      mul_le_mul_of_nonneg_left hsrc_le (mul_nonneg hK_diff_nn hyn_nn)
    _ ≤ greenKernelK b x y * y (lastIdx n) ^ b *
        (h (z y * ‖y‖ ^ ((n : ℝ) + b - 2)) *
          (critExp n b * z y ^ (critExp n b - 1) * (z y - reflectedFun lam z y))) := by
      refine mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hK_le hyn_nn) ?_
      have hτ_pos : 0 ≤ critExp n b := (critExp_pos hn hb).le
      have hsub_nn : 0 ≤ z y - reflectedFun lam z y := sub_nonneg.mpr hlt_z.le
      positivity
    _ = critExp n b *
        (greenKernelK b x y * y (lastIdx n) ^ b *
          h (z y * ‖y‖ ^ ((n : ℝ) + b - 2)) *
          z y ^ (critExp n b - 1) * (z y - reflectedFun lam z y)) := by ring

/-- **Cross-Component Riesz Potential Upper Bound** (lines 744–749):
If $h(z(y)|y|^{n+b-2}) \le M_h$ on $\Sigma_\lambda^z$ with $M_h \ge 0$, then for every
$x \in \mathbb{R}^n$,
$$\|\mathbf{1}_{\Sigma_\lambda^w}(x)(w(x) - w_\lambda(x))\|_{\mathrm{enorm}} \le
  \mathrm{ENNReal.ofReal}(\tilde{\tau} M_h C_{n,b}) \cdot
  \mathrm{rieszPotential}\,\mathrm{volume}\,2\,
    (\mathbf{1}_{\Sigma_\lambda^z} \cdot z^{\tilde{\tau}-1} (z - z_\lambda))\,x.$$ -/
theorem enorm_sub_reflectedFun_le_rieszPotential_cross [NeZero n] (hn : 3 ≤ n)
    {b lam M_h : ℝ} (hb : 0 < b) (hlam : 0 < lam) (hMh_nn : 0 ≤ M_h) {f : ℝ → ℝ}
    (hf : IsAdmissibleNonlinearity n b f) {w z : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : ∀ x ∈ upperHalfSpace n,
      IntegrableOn
        (fun y ↦ greenKernelK b x y * y (lastIdx n) ^ b *
          kelvinSourceTerm b (quotientNonlinearity n b f) z y)
        (upperHalfSpace n) volume ∧
      w x = ∫ y in upperHalfSpace n,
        greenKernelK b x y * y (lastIdx n) ^ b *
          kelvinSourceTerm b (quotientNonlinearity n b f) z y)
    (hz_cont : ContinuousOn z (upperHalfSpace n))
    (hz_pos : ∀ y ∈ upperHalfSpace n, 0 < z y)
    (hMh : ∀ y ∈ movingViolationSet lam z,
      quotientNonlinearity n b f (z y * ‖y‖ ^ ((n : ℝ) + b - 2)) ≤ M_h)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖(movingViolationSet lam w).indicator (fun x ↦ w x - reflectedFun lam w x) x‖ₑ ≤
      ENNReal.ofReal (critExp n b * M_h * greenUpperBoundConst n b) *
        TauCeti.rieszPotential volume 2
          ((movingViolationSet lam z).indicator
            (fun y ↦ z y ^ (critExp n b - 1) * (z y - reflectedFun lam z y))) x := by
  have hn2 : 2 ≤ n := by omega
  let Sw := movingViolationSet lam w
  let Sz := movingViolationSet lam z
  have hSz_meas : MeasurableSet Sz := measurableSet_movingViolationSet hn2 lam hz_cont
  by_cases hx : x ∈ Sw
  · rw [indicator_of_mem hx]
    obtain ⟨hx_half, hx_lt⟩ := mem_movingViolationSet_iff.mp hx
    have hx_up : x ∈ upperHalfSpace n := movingHalfSpace_subset_upperHalfSpace lam hx_half
    have hx_cl : x ∈ closedUpperHalfSpace n := upperHalfSpace_subset_closedUpperHalfSpace hx_up
    have hdiff_pos : 0 < w x - reflectedFun lam w x := sub_pos.mpr hx_lt
    have hle_int := sub_reflectedFun_le_setIntegral_cross
      hn hb hlam hf hw hz_cont hz_pos hx_half
    rw [Real.eNorm_of_nonneg hdiff_pos.le]
    refine (ENNReal.ofReal_le_ofReal hle_int).trans ?_
    have hτ_pos : 0 ≤ critExp n b := (critExp_pos hn hb).le
    have hC_pos : 0 ≤ greenUpperBoundConst n b := (greenUpperBoundConst_pos hn hb).le
    rw [ENNReal.ofReal_mul hτ_pos]
    have hInt_enorm :
        ENNReal.ofReal
          (∫ y in Sz,
            greenKernelK b x y * y (lastIdx n) ^ b *
              quotientNonlinearity n b f (z y * ‖y‖ ^ ((n : ℝ) + b - 2)) *
              z y ^ (critExp n b - 1) * (z y - reflectedFun lam z y)) ≤
        ∫⁻ y in Sz,
          ‖greenKernelK b x y * y (lastIdx n) ^ b *
            quotientNonlinearity n b f (z y * ‖y‖ ^ ((n : ℝ) + b - 2)) *
            z y ^ (critExp n b - 1) * (z y - reflectedFun lam z y)‖ₑ := by
      refine (ENNReal.ofReal_le_ofReal (Real.le_norm_self _)).trans ?_
      rw [← Real.eNorm_of_nonneg (norm_nonneg _), eNorm_norm]
      exact eNorm_integral_le_lintegral_eNorm _
    have hae_ne_x : ∀ᵐ y ∂volume, y ≠ x :=
      compl_mem_ae_iff.mpr (measure_singleton x)
    have hlint_le :
        (∫⁻ y in Sz,
          ‖greenKernelK b x y * y (lastIdx n) ^ b *
            quotientNonlinearity n b f (z y * ‖y‖ ^ ((n : ℝ) + b - 2)) *
            z y ^ (critExp n b - 1) * (z y - reflectedFun lam z y)‖ₑ) ≤
        ENNReal.ofReal (M_h * greenUpperBoundConst n b) *
          TauCeti.rieszPotential volume 2
            (Sz.indicator (fun y ↦ z y ^ (critExp n b - 1) * (z y - reflectedFun lam z y))) x := by
      rw [TauCeti.rieszPotential_def, finrank_euclideanSpace_fin,
        ← lintegral_indicator hSz_meas, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [hae_ne_x] with y hyx
      by_cases hy : y ∈ Sz
      · rw [indicator_of_mem hy, indicator_of_mem hy]
        obtain ⟨hy_half, hy_lt⟩ := mem_movingViolationSet_iff.mp hy
        have hy_up : y ∈ upperHalfSpace n := movingHalfSpace_subset_upperHalfSpace lam hy_half
        have hy_cl : y ∈ closedUpperHalfSpace n := upperHalfSpace_subset_closedUpperHalfSpace hy_up
        have hzy_pos : 0 < z y := hz_pos y hy_up
        have hK_nn : 0 ≤ greenKernelK b x y := greenKernelK_nonneg hn hb x y
        have hyn_nn : 0 ≤ y (lastIdx n) ^ b :=
          Real.rpow_nonneg (mem_upperHalfSpace_iff.mp hy_up).le b
        have hnorm_pos : 0 < ‖y‖ := norm_pos_of_mem_upperHalfSpace hy_up
        have hh_nn : 0 ≤ quotientNonlinearity n b f (z y * ‖y‖ ^ ((n : ℝ) + b - 2)) :=
          quotientNonlinearity_nonneg hn hb hf
            (mul_pos hzy_pos (Real.rpow_pos_of_pos hnorm_pos _))
        have hsub_nn : 0 ≤ z y - reflectedFun lam z y := sub_nonneg.mpr hy_lt.le
        have hK_bound :
            greenKernelK b x y * y (lastIdx n) ^ b ≤
              greenUpperBoundConst n b * ‖x - y‖ ^ (2 - (n : ℝ)) :=
          greenKernelK_mul_lastIdx_rpow_le hn hb hx_cl hy_cl hyx.symm
        have hh_bound :
            quotientNonlinearity n b f (z y * ‖y‖ ^ ((n : ℝ) + b - 2)) ≤ M_h :=
          hMh y hy
        have hprod_le :
            greenKernelK b x y * y (lastIdx n) ^ b *
              quotientNonlinearity n b f (z y * ‖y‖ ^ ((n : ℝ) + b - 2)) *
              z y ^ (critExp n b - 1) * (z y - reflectedFun lam z y) ≤
            (M_h * greenUpperBoundConst n b) *
              ‖x - y‖ ^ (2 - (n : ℝ)) *
              (z y ^ (critExp n b - 1) * (z y - reflectedFun lam z y)) := by
          have h1 :
              greenKernelK b x y * y (lastIdx n) ^ b *
                quotientNonlinearity n b f (z y * ‖y‖ ^ ((n : ℝ) + b - 2)) ≤
              (greenUpperBoundConst n b * ‖x - y‖ ^ (2 - (n : ℝ))) * M_h :=
            mul_le_mul hK_bound hh_bound hh_nn (by positivity)
          have h2 : 0 ≤ z y ^ (critExp n b - 1) * (z y - reflectedFun lam z y) := by positivity
          calc
            greenKernelK b x y * y (lastIdx n) ^ b *
                quotientNonlinearity n b f (z y * ‖y‖ ^ ((n : ℝ) + b - 2)) *
                z y ^ (critExp n b - 1) * (z y - reflectedFun lam z y) =
              (greenKernelK b x y * y (lastIdx n) ^ b *
                quotientNonlinearity n b f (z y * ‖y‖ ^ ((n : ℝ) + b - 2))) *
                (z y ^ (critExp n b - 1) * (z y - reflectedFun lam z y)) := by ring
            _ ≤ ((greenUpperBoundConst n b * ‖x - y‖ ^ (2 - (n : ℝ))) * M_h) *
                (z y ^ (critExp n b - 1) * (z y - reflectedFun lam z y)) :=
              mul_le_mul_of_nonneg_right h1 h2
            _ = (M_h * greenUpperBoundConst n b) *
                ‖x - y‖ ^ (2 - (n : ℝ)) *
                (z y ^ (critExp n b - 1) * (z y - reflectedFun lam z y)) := by ring
        have hxy_pos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hyx.symm
        have hLHS_nn :
            0 ≤ greenKernelK b x y * y (lastIdx n) ^ b *
              quotientNonlinearity n b f (z y * ‖y‖ ^ ((n : ℝ) + b - 2)) *
              z y ^ (critExp n b - 1) * (z y - reflectedFun lam z y) := by positivity
        rw [Real.eNorm_of_nonneg hLHS_nn,
          Real.eNorm_of_nonneg (by positivity :
            0 ≤ z y ^ (critExp n b - 1) * (z y - reflectedFun lam z y)),
          ← eNorm_norm (x - y), Real.eNorm_of_nonneg hxy_pos.le,
          ENNReal.ofReal_rpow_of_pos hxy_pos,
          ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      · simp [hy]
    calc
      ENNReal.ofReal (critExp n b) *
          ENNReal.ofReal
            (∫ y in Sz,
              greenKernelK b x y * y (lastIdx n) ^ b *
                quotientNonlinearity n b f (z y * ‖y‖ ^ ((n : ℝ) + b - 2)) *
                z y ^ (critExp n b - 1) * (z y - reflectedFun lam z y)) ≤
        ENNReal.ofReal (critExp n b) *
          (ENNReal.ofReal (M_h * greenUpperBoundConst n b) *
            TauCeti.rieszPotential volume 2
              (Sz.indicator
                (fun y ↦ z y ^ (critExp n b - 1) * (z y - reflectedFun lam z y))) x) :=
        mul_le_mul_of_nonneg_left (hInt_enorm.trans hlint_le) zero_le
      _ = ENNReal.ofReal (critExp n b * M_h * greenUpperBoundConst n b) *
          TauCeti.rieszPotential volume 2
            (Sz.indicator
              (fun y ↦ z y ^ (critExp n b - 1) * (z y - reflectedFun lam z y))) x := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hτ_pos]
        ring_nf
  · rw [indicator_of_notMem hx, eNorm_zero]
    exact zero_le

/-- **Cross-Component Hardy–Littlewood–Sobolev Inequality** (lines 745–750):
For $n \ge 3$ and $b > 0$, with $q = 2n > \frac{n}{n-2}$, there exists a constant
$C_{\mathrm{MP}} > 0$ depending only on $n$ and $b$ such that whenever $(w, z)$ satisfies the
first equation of system (4.2) with $h = \text{quotientNonlinearity } n\, b\, f$ and
$h(z(y)|y|^{n+b-2}) \le M_h$ on $\Sigma_\lambda^z$ ($M_h \ge 0$),
$$\|w - w_\lambda\|_{L^{2n}(\Sigma_\lambda^w)} \le
  \mathrm{ENNReal.ofReal}(C_{\mathrm{MP}} M_h)
  \|z^{\tilde{\tau}-1}\|_{L^{n/2}(\Sigma_\lambda^z)}
  \|z - z_\lambda\|_{L^{2n}(\Sigma_\lambda^z)}.$$

*Source correspondence*: Proof of Lemma 4.2 (`\label{lem5}`), lines 745–750 of
`arXiv:2107.03902v2`. -/
theorem exists_cross_movingPlane_hls_le [NeZero n] (hn : 3 ≤ n) {b : ℝ} (hb : 0 < b) :
    ∃ C_MP > 0, ∀ {lam M_h : ℝ} (_hlam : 0 < lam) (_hMh_nn : 0 ≤ M_h) {f : ℝ → ℝ}
      (_hf : IsAdmissibleNonlinearity n b f) {w z : EuclideanSpace ℝ (Fin n) → ℝ}
      (_hw : ∀ x ∈ upperHalfSpace n,
        IntegrableOn
          (fun y ↦ greenKernelK b x y * y (lastIdx n) ^ b *
            kelvinSourceTerm b (quotientNonlinearity n b f) z y)
          (upperHalfSpace n) volume ∧
        w x = ∫ y in upperHalfSpace n,
          greenKernelK b x y * y (lastIdx n) ^ b *
            kelvinSourceTerm b (quotientNonlinearity n b f) z y)
      (_hw_cont : ContinuousOn w (upperHalfSpace n))
      (_hz_cont : ContinuousOn z (upperHalfSpace n))
      (_hz_pos : ∀ y ∈ upperHalfSpace n, 0 < z y)
      (_hMh : ∀ y ∈ movingViolationSet lam z,
        quotientNonlinearity n b f (z y * ‖y‖ ^ ((n : ℝ) + b - 2)) ≤ M_h),
      eLpNorm (fun x ↦ w x - reflectedFun lam w x) (2 * (n : ℝ≥0∞))
          (volume.restrict (movingViolationSet lam w)) ≤
        ENNReal.ofReal (C_MP * M_h) *
          eLpNorm (fun y ↦ z y ^ (critExp n b - 1)) ((n : ℝ≥0∞) / 2)
            (volume.restrict (movingViolationSet lam z)) *
          eLpNorm (fun x ↦ z x - reflectedFun lam z x) (2 * (n : ℝ≥0∞))
            (volume.restrict (movingViolationSet lam z)) := by
  have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  let q : ℝ≥0 := 2 * (n : ℝ≥0)
  let p : ℝ≥0 := 2 * (n : ℝ≥0) / 5
  let r₀ : ℝ≥0 := (n : ℝ≥0) / 2
  have hp : 1 < p := by
    rw [← NNReal.coe_lt_coe]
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
    exact_mod_cast (zero_lt_one.trans hp)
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
  intro lam M_h hlam hMh_nn f hf w z hw hw_cont hz_cont hz_pos hMh
  have hn2 : 2 ≤ n := by omega
  let Sw := movingViolationSet lam w
  let Sz := movingViolationSet lam z
  have hSw_meas : MeasurableSet Sw := measurableSet_movingViolationSet hn2 lam hw_cont
  have hSz_meas : MeasurableSet Sz := measurableSet_movingViolationSet hn2 lam hz_cont
  have hSw_sub : Sw ⊆ upperHalfSpace n :=
    (movingViolationSet_subset_movingHalfSpace lam w).trans
      (movingHalfSpace_subset_upperHalfSpace lam)
  let W : EuclideanSpace ℝ (Fin n) → ℝ :=
    Sw.indicator (fun x ↦ w x - reflectedFun lam w x)
  let Z : EuclideanSpace ℝ (Fin n) → ℝ :=
    Sz.indicator (fun x ↦ z x - reflectedFun lam z x)
  let φ : EuclideanSpace ℝ (Fin n) → ℝ :=
    Sz.indicator (fun y ↦ z y ^ (critExp n b - 1))
  have hφZ :
      (φ • Z) =
        Sz.indicator (fun y ↦ z y ^ (critExp n b - 1) * (z y - reflectedFun lam z y)) := by
    ext y
    by_cases hy : y ∈ Sz <;> simp [φ, Z, hy]
  have hW_meas : AEStronglyMeasurable W volume := by
    rw [aestronglyMeasurable_indicator_iff hSw_meas]
    exact ((hw_cont.sub (continuousOn_reflectedFun hn2 lam hw_cont)).mono
      hSw_sub).aestronglyMeasurable hSw_meas
  have hq_eq : (q : ℝ≥0∞) = 2 * (n : ℝ≥0∞) := by simp [q]
  have hq_pos : (0 : ℝ≥0∞) < (q : ℝ≥0∞) := ENNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hq_ne)
  have hr₀_eq : (r₀ : ℝ≥0∞) = (n : ℝ≥0∞) / 2 := by simp [r₀]
  rw [← hq_eq, ← hr₀_eq,
    ← eLpNorm_indicator_eq_eLpNorm_restrict (f := fun x ↦ w x - reflectedFun lam w x)
      hSw_meas.nullMeasurableSet,
    ← eLpNorm_indicator_eq_eLpNorm_restrict (f := fun x ↦ z x - reflectedFun lam z x)
      hSz_meas.nullMeasurableSet,
    ← eLpNorm_indicator_eq_eLpNorm_restrict (f := fun y ↦ z y ^ (critExp n b - 1))
      hSz_meas.nullMeasurableSet]
  change eLpNorm W (q : ℝ≥0∞) volume ≤
    ENNReal.ofReal (C_MP * M_h) * eLpNorm φ (r₀ : ℝ≥0∞) volume * eLpNorm Z (q : ℝ≥0∞) volume
  have hpoint :
      ∀ x, ‖W x‖ₑ ≤
        ENNReal.ofReal (critExp n b * M_h * greenUpperBoundConst n b) *
          TauCeti.rieszPotential volume 2 (φ • Z) x := by
    intro x
    rw [hφZ]
    exact enorm_sub_reflectedFun_le_rieszPotential_cross
      hn hb hlam hMh_nn hf hw hz_cont hz_pos hMh x
  have hmono :
      eLpNorm W (q : ℝ≥0∞) volume ≤
        eLpNorm
          (fun x ↦ ENNReal.ofReal (critExp n b * M_h * greenUpperBoundConst n b) *
            TauCeti.rieszPotential volume 2 (φ • Z) x)
          (q : ℝ≥0∞) volume := by
    refine eLpNorm_mono_eNorm hW_meas fun x ↦ ?_
    rw [eNorm_eq_self]
    exact hpoint x
  have hconst_pull :
      eLpNorm
        (fun x ↦ ENNReal.ofReal (critExp n b * M_h * greenUpperBoundConst n b) *
          TauCeti.rieszPotential volume 2 (φ • Z) x)
        (q : ℝ≥0∞) volume =
      ENNReal.ofReal (critExp n b * M_h * greenUpperBoundConst n b) *
        eLpNorm (TauCeti.rieszPotential volume 2 (φ • Z)) (q : ℝ≥0∞) volume :=
    eLpNorm_const_mul_ennreal_of_pos hq_pos
  have hhls := hC_HLS (φ • Z)
  have hholder_step :
      eLpNorm (φ • Z) (p : ℝ≥0∞) volume ≤
        eLpNorm φ (r₀ : ℝ≥0∞) volume * eLpNorm Z (q : ℝ≥0∞) volume :=
    eLpNorm_smul_le_mul_eLpNorm_of_pos hp_pos (hpqr := hHolder)
  have hC_le :
      ENNReal.ofReal (critExp n b * M_h * greenUpperBoundConst n b) * (C_HLS : ℝ≥0∞) ≤
        ENNReal.ofReal (C_MP * M_h) := by
    have hτ_nn : 0 ≤ critExp n b := (critExp_pos hn hb).le
    have hD_nn : 0 ≤ greenUpperBoundConst n b := (greenUpperBoundConst_pos hn hb).le
    have hCH_eq : (C_HLS : ℝ≥0∞) = ENNReal.ofReal (C_HLS : ℝ) :=
      (ENNReal.ofReal_coe_nnreal).symm
    rw [hCH_eq, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp [C_MP]
    have hprod_nn : 0 ≤ critExp n b * greenUpperBoundConst n b * M_h := by positivity
    linarith
  calc
    eLpNorm W (q : ℝ≥0∞) volume ≤
        ENNReal.ofReal (critExp n b * M_h * greenUpperBoundConst n b) *
          eLpNorm (TauCeti.rieszPotential volume 2 (φ • Z)) (q : ℝ≥0∞) volume :=
      hmono.trans_eq hconst_pull
    _ ≤ ENNReal.ofReal (critExp n b * M_h * greenUpperBoundConst n b) *
          ((C_HLS : ℝ≥0∞) * eLpNorm (φ • Z) (p : ℝ≥0∞) volume) :=
      mul_le_mul_of_nonneg_left hhls zero_le
    _ ≤ ENNReal.ofReal (critExp n b * M_h * greenUpperBoundConst n b) *
          ((C_HLS : ℝ≥0∞) *
            (eLpNorm φ (r₀ : ℝ≥0∞) volume * eLpNorm Z (q : ℝ≥0∞) volume)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hholder_step zero_le) zero_le
    _ = (ENNReal.ofReal (critExp n b * M_h * greenUpperBoundConst n b) * (C_HLS : ℝ≥0∞)) *
          eLpNorm φ (r₀ : ℝ≥0∞) volume * eLpNorm Z (q : ℝ≥0∞) volume := by ring
    _ ≤ ENNReal.ofReal (C_MP * M_h) *
          eLpNorm φ (r₀ : ℝ≥0∞) volume * eLpNorm Z (q : ℝ≥0∞) volume := by
      gcongr

/-- **Coupled Hardy–Littlewood–Sobolev Contraction Inequalities (4.3)–(4.4)** (`\eqref{s15}`,
`\eqref{s16}`, lines 751–760):
For $n \ge 3$ and $b > 0$, there exists a constant $C_{\mathrm{SYS}} > 0$ depending only on $n$ and
$b$ such that whenever $(w, z)$ satisfies the Kelvin-transformed integral system (4.2) with
$h = \text{quotientNonlinearity } n\, b\, f$ and $k = \text{quotientNonlinearity } n\, b\, g$,
$h(z(y)|y|^{n+b-2}) \le M_h$ on $\Sigma_\lambda^z$, and $k(w(y)|y|^{n+b-2}) \le M_k$ on
$\Sigma_\lambda^w$ ($M_h, M_k \ge 0$),
$$\begin{aligned}
\|w - w_\lambda\|_{L^{2n}(\Sigma_\lambda^w)} &\le
  \mathrm{ENNReal.ofReal}(C_{\mathrm{SYS}} M_h M_k)
  \|w^{\tilde{\tau}-1}\|_{L^{n/2}(\Sigma_\lambda^w)}
  \|z^{\tilde{\tau}-1}\|_{L^{n/2}(\Sigma_\lambda^z)}
  \|w - w_\lambda\|_{L^{2n}(\Sigma_\lambda^w)}, \\
\|z - z_\lambda\|_{L^{2n}(\Sigma_\lambda^z)} &\le
  \mathrm{ENNReal.ofReal}(C_{\mathrm{SYS}} M_h M_k)
  \|w^{\tilde{\tau}-1}\|_{L^{n/2}(\Sigma_\lambda^w)}
  \|z^{\tilde{\tau}-1}\|_{L^{n/2}(\Sigma_\lambda^z)}
  \|z - z_\lambda\|_{L^{2n}(\Sigma_\lambda^z)}.
\end{aligned}$$

*Source correspondence*: Equations (4.3)–(4.4) (`\eqref{s15}`, `\eqref{s16}`), lines 751–760 of
`arXiv:2107.03902v2`. -/
theorem exists_system_movingPlane_hls_contraction [NeZero n] (hn : 3 ≤ n) {b : ℝ} (hb : 0 < b) :
    ∃ C_SYS > 0, ∀ {lam M_h M_k : ℝ} (_hlam : 0 < lam) (_hMh_nn : 0 ≤ M_h) (_hMk_nn : 0 ≤ M_k)
      {f g : ℝ → ℝ} (_hf : IsAdmissibleNonlinearity n b f) (_hg : IsAdmissibleNonlinearity n b g)
      {w z : EuclideanSpace ℝ (Fin n) → ℝ}
      (_hwz : SatisfiesKelvinIntegralSystem b
        (quotientNonlinearity n b f) (quotientNonlinearity n b g) w z)
      (_hw_cont : ContinuousOn w (upperHalfSpace n))
      (_hz_cont : ContinuousOn z (upperHalfSpace n))
      (_hw_pos : ∀ y ∈ upperHalfSpace n, 0 < w y)
      (_hz_pos : ∀ y ∈ upperHalfSpace n, 0 < z y)
      (_hMh : ∀ y ∈ movingViolationSet lam z,
        quotientNonlinearity n b f (z y * ‖y‖ ^ ((n : ℝ) + b - 2)) ≤ M_h)
      (_hMk : ∀ y ∈ movingViolationSet lam w,
        quotientNonlinearity n b g (w y * ‖y‖ ^ ((n : ℝ) + b - 2)) ≤ M_k),
      (eLpNorm (fun x ↦ w x - reflectedFun lam w x) (2 * (n : ℝ≥0∞))
          (volume.restrict (movingViolationSet lam w)) ≤
        ENNReal.ofReal (C_SYS * M_h * M_k) *
          eLpNorm (fun y ↦ w y ^ (critExp n b - 1)) ((n : ℝ≥0∞) / 2)
            (volume.restrict (movingViolationSet lam w)) *
          eLpNorm (fun y ↦ z y ^ (critExp n b - 1)) ((n : ℝ≥0∞) / 2)
            (volume.restrict (movingViolationSet lam z)) *
          eLpNorm (fun x ↦ w x - reflectedFun lam w x) (2 * (n : ℝ≥0∞))
            (volume.restrict (movingViolationSet lam w))) ∧
      (eLpNorm (fun x ↦ z x - reflectedFun lam z x) (2 * (n : ℝ≥0∞))
          (volume.restrict (movingViolationSet lam z)) ≤
        ENNReal.ofReal (C_SYS * M_h * M_k) *
          eLpNorm (fun y ↦ w y ^ (critExp n b - 1)) ((n : ℝ≥0∞) / 2)
            (volume.restrict (movingViolationSet lam w)) *
          eLpNorm (fun y ↦ z y ^ (critExp n b - 1)) ((n : ℝ≥0∞) / 2)
            (volume.restrict (movingViolationSet lam z)) *
          eLpNorm (fun x ↦ z x - reflectedFun lam z x) (2 * (n : ℝ≥0∞))
            (volume.restrict (movingViolationSet lam z))) := by
  obtain ⟨C_MP, hC_MP_pos, hcross⟩ := exists_cross_movingPlane_hls_le (n := n) hn hb
  refine ⟨C_MP * C_MP, mul_pos hC_MP_pos hC_MP_pos, ?_⟩
  intro lam M_h M_k hlam hMh_nn hMk_nn f g hf hg w z hwz hw_cont hz_cont hw_pos hz_pos hMh hMk
  rw [satisfiesKelvinIntegralSystem_def] at hwz
  have h1 := hcross hlam hMh_nn hf hwz.1 hw_cont hz_cont hz_pos hMh
  have h2 := hcross hlam hMk_nn hg hwz.2 hz_cont hw_cont hw_pos hMk
  have hC_eq :
      ENNReal.ofReal (C_MP * M_h) * ENNReal.ofReal (C_MP * M_k) =
        ENNReal.ofReal (C_MP * C_MP * M_h * M_k) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  constructor
  · calc
      eLpNorm (fun x ↦ w x - reflectedFun lam w x) (2 * (n : ℝ≥0∞))
          (volume.restrict (movingViolationSet lam w)) ≤
        ENNReal.ofReal (C_MP * M_h) *
          eLpNorm (fun y ↦ z y ^ (critExp n b - 1)) ((n : ℝ≥0∞) / 2)
            (volume.restrict (movingViolationSet lam z)) *
          (ENNReal.ofReal (C_MP * M_k) *
            eLpNorm (fun y ↦ w y ^ (critExp n b - 1)) ((n : ℝ≥0∞) / 2)
              (volume.restrict (movingViolationSet lam w)) *
            eLpNorm (fun x ↦ w x - reflectedFun lam w x) (2 * (n : ℝ≥0∞))
              (volume.restrict (movingViolationSet lam w))) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 zero_le)
      _ = (ENNReal.ofReal (C_MP * M_h) * ENNReal.ofReal (C_MP * M_k)) *
          eLpNorm (fun y ↦ w y ^ (critExp n b - 1)) ((n : ℝ≥0∞) / 2)
            (volume.restrict (movingViolationSet lam w)) *
          eLpNorm (fun y ↦ z y ^ (critExp n b - 1)) ((n : ℝ≥0∞) / 2)
            (volume.restrict (movingViolationSet lam z)) *
          eLpNorm (fun x ↦ w x - reflectedFun lam w x) (2 * (n : ℝ≥0∞))
            (volume.restrict (movingViolationSet lam w)) := by ring
      _ = ENNReal.ofReal (C_MP * C_MP * M_h * M_k) *
          eLpNorm (fun y ↦ w y ^ (critExp n b - 1)) ((n : ℝ≥0∞) / 2)
            (volume.restrict (movingViolationSet lam w)) *
          eLpNorm (fun y ↦ z y ^ (critExp n b - 1)) ((n : ℝ≥0∞) / 2)
            (volume.restrict (movingViolationSet lam z)) *
          eLpNorm (fun x ↦ w x - reflectedFun lam w x) (2 * (n : ℝ≥0∞))
            (volume.restrict (movingViolationSet lam w)) := by rw [hC_eq]
  · calc
      eLpNorm (fun x ↦ z x - reflectedFun lam z x) (2 * (n : ℝ≥0∞))
          (volume.restrict (movingViolationSet lam z)) ≤
        ENNReal.ofReal (C_MP * M_k) *
          eLpNorm (fun y ↦ w y ^ (critExp n b - 1)) ((n : ℝ≥0∞) / 2)
            (volume.restrict (movingViolationSet lam w)) *
          (ENNReal.ofReal (C_MP * M_h) *
            eLpNorm (fun y ↦ z y ^ (critExp n b - 1)) ((n : ℝ≥0∞) / 2)
              (volume.restrict (movingViolationSet lam z)) *
            eLpNorm (fun x ↦ z x - reflectedFun lam z x) (2 * (n : ℝ≥0∞))
              (volume.restrict (movingViolationSet lam z))) :=
        h2.trans (mul_le_mul_of_nonneg_left h1 zero_le)
      _ = (ENNReal.ofReal (C_MP * M_h) * ENNReal.ofReal (C_MP * M_k)) *
          eLpNorm (fun y ↦ w y ^ (critExp n b - 1)) ((n : ℝ≥0∞) / 2)
            (volume.restrict (movingViolationSet lam w)) *
          eLpNorm (fun y ↦ z y ^ (critExp n b - 1)) ((n : ℝ≥0∞) / 2)
            (volume.restrict (movingViolationSet lam z)) *
          eLpNorm (fun x ↦ z x - reflectedFun lam z x) (2 * (n : ℝ≥0∞))
            (volume.restrict (movingViolationSet lam z)) := by ring
      _ = ENNReal.ofReal (C_MP * C_MP * M_h * M_k) *
          eLpNorm (fun y ↦ w y ^ (critExp n b - 1)) ((n : ℝ≥0∞) / 2)
            (volume.restrict (movingViolationSet lam w)) *
          eLpNorm (fun y ↦ z y ^ (critExp n b - 1)) ((n : ℝ≥0∞) / 2)
            (volume.restrict (movingViolationSet lam z)) *
          eLpNorm (fun x ↦ z x - reflectedFun lam z x) (2 * (n : ℝ≥0∞))
            (volume.restrict (movingViolationSet lam z)) := by rw [hC_eq]

/-! ### Kelvin-Transformed Integral System (4.1)–(4.2) and Lemma 4.2 (`\label{lem5}`) -/

/-- If $(u, v)$ is a positive solution of the integral system (1.2), then its Kelvin transforms
$w = \text{anisotropicKelvin } b\, u$ and $z = \text{anisotropicKelvin } b\, v$ satisfy the
Kelvin-transformed integral system (4.2) (lines 709–725). -/
theorem satisfiesKelvinIntegralSystem_anisotropicKelvin [NeZero n] (hn : 3 ≤ n) {b : ℝ}
    (hb : 0 < b) {f g : ℝ → ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (huv : IsPositiveIntegralSystemSolution b f g u v) :
    SatisfiesKelvinIntegralSystem b
      (quotientNonlinearity n b f) (quotientNonlinearity n b g)
      (anisotropicKelvin b u) (anisotropicKelvin b v) := by
  rw [isPositiveIntegralSystemSolution_def, isIntegralSystemSolution_def] at huv
  rcases huv with ⟨⟨_, _, _, hu_eq, hv_eq⟩, huv_pos⟩
  rw [satisfiesKelvinIntegralSystem_def]
  exact ⟨anisotropicKelvin_integral_eq hn hb f (fun x hx ↦ (huv_pos x hx).2) hu_eq,
    anisotropicKelvin_integral_eq hn hb g (fun x hx ↦ (huv_pos x hx).1) hv_eq⟩

end Papers.arxiv_2107_03902
