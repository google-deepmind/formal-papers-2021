module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamad T. Shahab, Daniel E. Miller, "Model
   Reference Adaptive Control with Linear-like Closed-loop Behavior", arXiv:2109.10611 (v2),
   https://arxiv.org/abs/2109.10611. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_10611.EstimatorControl
public import Papers.arxiv_2109_10611.SpectralBounds
import Papers.arxiv_2109_10611.Gluing
import Papers.arxiv_2109_10611.GoodModel
import Papers.arxiv_2109_10611.Perturbation
import Papers.arxiv_2109_10611.Setup

/-!
# Section IV: Main Result — Linear-Like Closed-Loop Behavior and $\ell_2$ Tracking Bound

This module completes Section IV of Shahab and Miller (`arXiv:2109.10611v2`) by proving the
noise-free ($w = 0$) square-summable tracking error bound Eq. (35) (Theorem 1, Part 2
and Remark 4), its asymptotic tracking corollary $\varepsilon(t_0 + d + k) \to 0$, and the full
combined Theorem 1 statement.

## Main declarations

- `Papers.arxiv_2109_10611.theorem1_noise_free_l2_tracking_bound`: noise-free ($w = 0$)
  square-summable tracking error bound Eq. (35) and Remark 4:
  $\sum_{k = 0}^{\infty} \varepsilon(t_0 + d + k)^2 \le c (\|x_0\|^2 + \|r\|_\infty^2)$.
- `Papers.arxiv_2109_10611.theorem1_noise_free_asymptotic_tracking`: asymptotic tracking
  $\lim_{k \to \infty} \varepsilon(t_0 + d + k) = 0$ in the noise-free case.
- `Papers.arxiv_2109_10611.theorem1_mrac_linear_like_bound`: combined Theorem 1
  pairing the exponential decay plus exogenous convolution bound Eq. (34) with the
  noise-free $\ell_2$ tracking error bound Eq. (35) under a single uniform constant $c > 0$.

## Source correspondence

- Section IV, Theorem 1 (lines 1400–1431,
  1850–1891): `Papers.arxiv_2109_10611.theorem1_noise_free_l2_tracking_bound`,
  `Papers.arxiv_2109_10611.theorem1_noise_free_asymptotic_tracking`,
  `Papers.arxiv_2109_10611.theorem1_mrac_linear_like_bound`.
- Remark 4 (lines 1456–1465): `Papers.arxiv_2109_10611.theorem1_noise_free_l2_tracking_bound`.

## Formalization notes

- `theorem1_noise_free_l2_tracking_bound`, `theorem1_noise_free_asymptotic_tracking`, and
  `theorem1_mrac_linear_like_bound` make explicit the paper's implicit order bounds ($1 \le n$,
  $1 \le d$, $1 \le n'$, $n' \le n$, where $n' \le n$ is stated in Section II) and causal
  pre-initial reference initialization ($r(s) = 0$ for $s < t_0$, and $y^*(s) = 0$ for
  $s < t_0 + d$ in Eq. (35)), while providing a uniform constant $c > 0$ across all
  valid deadzone thresholds $\delta \in (0, \infty]$.
-/

public section

open Filter Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator RealInnerProductSpace Topology

namespace Papers.arxiv_2109_10611

private lemma exists_errorFilterMat_pow_bound {n m d n' : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hn' : 1 ≤ n') {S_ab : Set (PlantParams n m)} (hSab : IsAdmissiblePlantSet S_ab)
    (ref : RefModelParams n' d) (hrefL : HasRootsInOpenUnitDisk (refPolyL ref))
    {σ : ℝ} (hσ : σ ∈ Set.Ioo (spectralRadiusBound S_ab ref) 1) :
    ∃ γ_l : ℝ, 1 ≤ γ_l ∧
      ∀ k : ℕ, matOpNorm (errorFilterMat ref ^ k) ≤ γ_l * σ ^ k := by
  obtain ⟨θ_ex, hθ_ex⟩ := hSab.2.1
  have hIco := (spectralRadiusBound_mem_Ico hn hd hn' hSab hrefL).1
  have hspec : ∀ μ ∈ spectrum ℂ ((errorFilterMat ref).map Complex.ofRealHom),
      ‖μ‖ ≤ spectralRadiusBound S_ab ref := by
    intro μ hμ
    have hL : Polynomial.aeval μ (refPolyL ref) = 0 := spectrum_errorFilterMat_subset hn' ref hμ
    refine le_csSup ?_ (Set.mem_union_right _ ⟨θ_ex, μ, hθ_ex, Or.inr hL, rfl⟩)
    refine ⟨1, ?_⟩
    rintro r (rfl | ⟨θ, ν, hθ, hroot, rfl⟩)
    · norm_num
    · rcases hroot with hB | hL'
      · exact ((hSab.2.2.1 θ hθ).2 ν hB).le
      · exact (hrefL ν hL').le
  obtain ⟨γ_l, hγ_l, hbound⟩ :=
    exists_uniform_pow_bound_of_isCompact isCompact_singleton hIco
      (by rintro _ rfl μ hμ; exact hspec μ hμ) hσ
  exact ⟨γ_l, hγ_l, fun k ↦ hbound (errorFilterMat ref) rfl k⟩

private lemma norm_thetaHat_sub_le_sum {n m d n' : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (n + m + d)))} {δ : WithTop ℝ}
    {ref : RefModelParams n' d} {t₀ : ℤ} {θ₀ : EuclideanSpace ℝ (Fin (n + m + d))}
    {y u : ℤ → ℝ} {θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))}
    (hSne : S.Nonempty) (hScl : IsClosed S) (hScv : Convex ℝ S) (hθ₀ : θ₀ ∈ S)
    (hest : SatisfiesEstimator S δ ref t₀ θ₀ y u θHat)
    {τ : ℤ} (hτ : t₀ ≤ τ) (K : ℕ) :
    ‖θHat (τ + K) - θHat τ‖ ≤
      ∑ r ∈ Finset.range K, ‖estimatorUpdateVec S δ ref y u θHat (τ + r)‖ := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hstep := norm_thetaHat_add_one_sub_le_norm_estimatorUpdateVec
      hSne hScl hScv hθ₀ hest (t := τ + K) (by omega)
    have hadd : τ + ((K + 1 : ℕ) : ℤ) = τ + (K : ℤ) + 1 := by push_cast; ring
    have htri : ‖θHat (τ + (K : ℤ) + 1) - θHat τ‖ ≤
        ‖θHat (τ + (K : ℤ) + 1) - θHat (τ + K)‖ + ‖θHat (τ + K) - θHat τ‖ := by
      simpa [sub_add_sub_cancel] using
        norm_add_le (θHat (τ + (K : ℤ) + 1) - θHat (τ + K)) (θHat (τ + K) - θHat τ)
    rw [hadd, Finset.sum_range_succ]
    linarith

private lemma sum_shift_norm_sq_le_Ico {p : ℕ} (f : ℤ → EuclideanSpace ℝ (Fin p))
    (t₀ : ℤ) (M d r : ℕ) (hr : r < d) :
    ∑ q ∈ Finset.range M, ‖f (t₀ + q + r)‖ ^ 2 ≤
      ∑ j ∈ Finset.Ico t₀ (t₀ + M + d), ‖f j‖ ^ 2 := by
  have hinj : Set.InjOn (fun q : ℕ ↦ t₀ + (q : ℤ) + (r : ℤ)) (Finset.range M : Set ℕ) := by
    intro q₁ _ q₂ _ heq
    dsimp only at heq
    omega
  have hsub : (Finset.range M).image (fun q : ℕ ↦ t₀ + (q : ℤ) + (r : ℤ)) ⊆
      Finset.Ico t₀ (t₀ + M + d) := by
    rw [Finset.image_subset_iff]
    intro q hq
    have hq_lt : q < M := Finset.mem_range.mp hq
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have himg : ∑ q ∈ Finset.range M, ‖f (t₀ + q + r)‖ ^ 2 =
      ∑ j ∈ (Finset.range M).image (fun q : ℕ ↦ t₀ + (q : ℤ) + (r : ℤ)), ‖f j‖ ^ 2 := by
    symm
    exact Finset.sum_image fun q₁ hq₁ q₂ hq₂ heq ↦ hinj hq₁ hq₂ heq
  rw [himg]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _

/-- **Theorem 1, Part 2 and Remark 4**: when $w = 0$ and the reference model
trajectory is causally initialized at rest ($r(s) = 0$ for $s < t_0$ and $y^*(s) = 0$ for
$s < t_0 + d$), for every $\lambda \in (\underline{\lambda}, 1)$ there exists $c > 0$ (uniform
over $\delta \in (0, \infty]$, $t_0 \in \mathbb{Z}$, $\theta \in \mathcal{S}_{ab}$,
$\theta_0 \in \mathcal{S}$, $r \in \boldsymbol{\ell}_\infty$, and $x_0$) such that the
post-delay tracking error is square-summable and satisfies
$$\sum_{k = 0}^{\infty} \varepsilon(t_0 + d + k)^2 \le c \left(\|x_0\|^2 + \|r\|_\infty^2\right).$$
-/
theorem theorem1_noise_free_l2_tracking_bound {n m d n' : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hn' : 1 ≤ n') (hn'n : n' ≤ n) {S_ab : Set (PlantParams n m)} (hSab : IsAdmissiblePlantSet S_ab)
    (ref : RefModelParams n' d) (hrefL : HasRootsInOpenUnitDisk (refPolyL ref))
    {S : Set (EuclideanSpace ℝ (Fin (n + m + d)))}
    (hS : IsAdmissiblePredictorSet hd (predictorParamSet S_ab ref) S)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (spectralRadiusBound S_ab ref) 1) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (t₀ : ℤ) (x₀ : EuclideanSpace ℝ (Fin ((n + d - 1) + (m + 2 * d - 1))))
        (θ₀ : EuclideanSpace ℝ (Fin (n + m + d))) (θ : PlantParams n m)
        (r w : ℤ → ℝ) (δ : WithTop ℝ)
        (y yStar u : ℤ → ℝ) (θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))),
        θ₀ ∈ S → θ ∈ S_ab → IsBoundedSeq r → (∀ s : ℤ, w s = 0) →
        IsValidDeadzone δ →
        initConditionVec n m d y u t₀ = x₀ →
        SatisfiesClosedLoop hd θ ref S δ t₀ θ₀ y yStar u r w θHat →
        (∀ s < t₀, r s = 0) →
        (∀ s < t₀ + d, yStar s = 0) →
        Summable (fun k : ℕ ↦ trackingError y yStar (t₀ + d + k) ^ 2) ∧
          ∑' k : ℕ, trackingError y yStar (t₀ + d + k) ^ 2 ≤
            c * (‖x₀‖ ^ 2 + linftyNorm r ^ 2) := by
  have hIco := (spectralRadiusBound_mem_Ico hn hd hn' hSab hrefL).1
  have hlam_pos : 0 < lam := lt_of_le_of_lt hIco.1 hlam.1
  have hlam_lt1 : lam < 1 := hlam.2
  have hlam_mem : lam ∈ Set.Ioo (0 : ℝ) 1 := ⟨hlam_pos, hlam_lt1⟩
  obtain ⟨c₁, hc₁, hrmk3⟩ := remark3_linfty_bound hn hd hn' hn'n hSab ref hrefL hS hlam
  obtain ⟨γ_l, hγ_l, hpow⟩ := exists_errorFilterMat_pow_bound hn hd hn' hSab ref hrefL hlam
  rcases (isAdmissiblePredictorSet_iff hd (predictorParamSet S_ab ref) S).mp hS with
    ⟨hS_comp, hS_conv, hS_sub, _⟩
  obtain ⟨θ_ex, hθ_ex⟩ := hSab.2.1
  have hSne : S.Nonempty := ⟨predictorParam θ_ex ref, hS_sub ⟨θ_ex, hθ_ex, rfl⟩⟩
  have hS_bdd : Bornology.IsBounded S := hS_comp.isBounded
  have h1sub_pos : 0 < 1 - lam := sub_pos.mpr hlam_lt1
  have h1sub_sq_pos : 0 < 1 - lam ^ 2 := by nlinarith [hlam_pos, hlam_lt1]
  let C_phi : ℝ := c₁ / (1 - lam)
  let K_phi : ℝ := max 1 C_phi
  let K_init : ℝ := Real.sqrt n' * K_phi
  let c₂ : ℝ := 4 * (γ_l * K_init) ^ 2 / (1 - lam ^ 2) +
    32 * (γ_l * C_phi) ^ 2 * (d : ℝ) ^ 2 * setNorm S ^ 2 / (1 - lam) ^ 2
  have hCphi_pos : 0 < C_phi := div_pos hc₁ h1sub_pos
  have hKphi_ge1 : 1 ≤ K_phi := le_max_left _ _
  have hCphi_le_Kphi : C_phi ≤ K_phi := le_max_right _ _
  have hKinit_pos : 0 < K_init := mul_pos (Real.sqrt_pos.mpr (by positivity)) (by linarith)
  have hc₂_pos : 0 < c₂ := by
    have hfirst : 0 < 4 * (γ_l * K_init) ^ 2 / (1 - lam ^ 2) := by positivity
    have hsecond : 0 ≤ 32 * (γ_l * C_phi) ^ 2 * (d : ℝ) ^ 2 * setNorm S ^ 2 / (1 - lam) ^ 2 := by
      positivity
    linarith
  refine ⟨c₂, hc₂_pos, ?_⟩
  intro t₀ x₀ θ₀ θ r w δ y yStar u θHat hθ₀ hθ hr_bdd hw0 hδ hx₀ hcl hr0 hyStar0
  have hw_fun : w = fun _ : ℤ ↦ (0 : ℝ) := funext hw0
  subst hw_fun
  have hθ_pred : predictorParam θ ref ∈ S := hS_sub ⟨θ, hθ, rfl⟩
  have hφ_bd : ∀ t ≥ t₀, ‖regressorVec n m d y u t‖ ≤ C_phi * (‖x₀‖ + linftyNorm r) := by
    intro t ht
    have hrmk := hrmk3 t₀ x₀ θ₀ θ r (fun _ ↦ 0) δ y yStar u θHat hθ₀ hθ hr_bdd isBoundedSeq_zero
      hδ hx₀ hcl hr0 t ht
    have hpow_le : lam ^ (t - t₀).toNat ≤ 1 := pow_le_one₀ hlam_pos.le hlam_lt1.le
    have hterm : lam ^ (t - t₀).toNat * ‖x₀‖ + linftyNorm (fun _ : ℤ ↦ (0 : ℝ)) + linftyNorm r ≤
        ‖x₀‖ + linftyNorm r := by
      rw [linftyNorm_zero, add_zero]
      nlinarith [norm_nonneg x₀]
    exact hrmk.trans (mul_le_mul_of_nonneg_left hterm hCphi_pos.le)
  have hxy_nn : 0 ≤ ‖x₀‖ + linftyNorm r := add_nonneg (norm_nonneg x₀) (linftyNorm_nonneg r)
  let τ₀ : ℤ := t₀ + d - 1
  have hinit_err : ‖errorStateVec n' y yStar τ₀‖ ≤ K_init * (‖x₀‖ + linftyNorm r) := by
    have hcoord : ∀ idx : Fin n',
        |(errorStateVec n' y yStar τ₀).ofLp idx| ≤ K_phi * (‖x₀‖ + linftyNorm r) := by
      intro idx
      rw [errorStateVec_apply, trackingError_def]
      have hs_lt : τ₀ - (idx.1 : ℤ) < t₀ + d := by
        dsimp [τ₀]
        omega
      rw [hyStar0 _ hs_lt, sub_zero]
      by_cases hs : τ₀ - (idx.1 : ℤ) ≤ t₀
      · let i : ℕ := (t₀ - (τ₀ - (idx.1 : ℤ))).toNat
        have hi_lt : i < n + d - 1 := by
          dsimp [i, τ₀]
          omega
        have harg : t₀ - (i : ℤ) = τ₀ - (idx.1 : ℤ) := by
          dsimp [i, τ₀]
          omega
        have hy_le := abs_y_le_norm_initConditionVec (n := n) (m := m) (d := d) y u t₀ hi_lt
        rw [harg, hx₀] at hy_le
        have hx_le : ‖x₀‖ ≤ K_phi * (‖x₀‖ + linftyNorm r) := by
          nlinarith [norm_nonneg x₀, linftyNorm_nonneg r]
        exact hy_le.trans hx_le
      · push Not at hs
        have hy_le := abs_y_le_norm_regressorVec (n := n) (m := m) (d := d) y u
          (τ₀ - (idx.1 : ℤ)) (i := 0) (by omega)
        simp only [Nat.cast_zero, sub_zero] at hy_le
        have hφ := hφ_bd (τ₀ - (idx.1 : ℤ)) (by omega)
        have hmul : C_phi * (‖x₀‖ + linftyNorm r) ≤ K_phi * (‖x₀‖ + linftyNorm r) :=
          mul_le_mul_of_nonneg_right hCphi_le_Kphi hxy_nn
        exact hy_le.trans (hφ.trans hmul)
    have hsq : ‖errorStateVec n' y yStar τ₀‖ ^ 2 ≤ (K_init * (‖x₀‖ + linftyNorm r)) ^ 2 := by
      rw [norm_sq_eq_sum_sq]
      calc ∑ idx : Fin n', ((errorStateVec n' y yStar τ₀).ofLp idx) ^ 2
          ≤ ∑ _idx : Fin n', (K_phi * (‖x₀‖ + linftyNorm r)) ^ 2 := by
            refine Finset.sum_le_sum fun idx _ ↦ ?_
            have h := hcoord idx
            nlinarith [abs_nonneg ((errorStateVec n' y yStar τ₀).ofLp idx), sq_abs
              ((errorStateVec n' y yStar τ₀).ofLp idx)]
        _ = (n' : ℝ) * (K_phi * (‖x₀‖ + linftyNorm r)) ^ 2 := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        _ = (K_init * (‖x₀‖ + linftyNorm r)) ^ 2 := by
            simp only [K_init, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ n')]
            ring
    nlinarith [norm_nonneg (errorStateVec n' y yStar τ₀), mul_nonneg hKinit_pos.le hxy_nn]
  have haux_bd : ∀ q : ℕ, |auxTrackingError ref y yStar (t₀ + d + q)| ≤
      (C_phi * (‖x₀‖ + linftyNorm r)) *
        ∑ r ∈ Finset.range d, ‖estimatorUpdateVec S δ ref y u θHat (t₀ + q + r)‖ := by
    intro q
    let t : ℤ := t₀ + d + q
    let φ := regressorVec n m d y u (t₀ + q)
    have htd : t - (d : ℤ) = t₀ + q := by dsimp [t]; ring
    by_cases hφ0 : φ = 0
    · have herr := hcl.auxTrackingError_eq_neg_inner_paramError_add hn'n hS hθ₀
        (t := t) (by dsimp [t]; omega)
      rw [htd, filteredDisturbance_zero, add_zero] at herr
      change auxTrackingError ref y yStar t = -⟪φ, paramError θ ref θHat (t₀ + q)⟫ at herr
      rw [herr, hφ0, inner_zero_left, neg_zero, abs_zero]
      refine mul_nonneg (mul_nonneg hCphi_pos.le hxy_nn) ?_
      exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    · have hHat_t1 : θHat (t - 1) ∈ S :=
        thetaHat_mem_of_satisfiesEstimator hSne hS_comp.isClosed hS_conv hθ₀ hcl.estimator
          (by dsimp [t]; omega)
      have hplant_t1 : ∀ k < d, SatisfiesPlant d θ y u (fun _ ↦ 0) ((t - 1) + 1 - k) := by
        intro k hk
        exact hcl.plant _ (by dsimp [t]; omega)
      have hφ_shift : regressorVec n m d y u ((t - 1) - d + 1) = φ := by
        have harg : (t - 1) - (d : ℤ) + 1 = t₀ + q := by dsimp [t]; ring
        rw [harg]
      have hρ1 : deadzoneSwitch S δ ref y u θHat (t - 1) = 1 := by
        refine (deadzoneSwitch_eq_one_iff_regressorVec_ne_zero_of_zero_noise hd hn'n hδ hS_bdd
          hθ_pred hHat_t1 hplant_t1).mpr ?_
        rwa [hφ_shift]
      have hupd := norm_estimatorUpdateVec S δ ref y u θHat (t - 1)
      have ht_arg : (t - 1) + 1 = t := by ring
      rw [hρ1, one_mul, ht_arg, hφ_shift] at hupd
      have hφ_pos : 0 < ‖φ‖ := norm_pos_iff.mpr hφ0
      have he_abs : |predictionError ref y u θHat t| =
          ‖φ‖ * ‖estimatorUpdateVec S δ ref y u θHat (t - 1)‖ := by
        rw [hupd, mul_div_cancel₀ _ hφ_pos.ne']
      have herr := hcl.auxTrackingError_eq_predictionError_add_inner_sub hS hθ₀
        (t := t) (by dsimp [t]; omega)
      rw [htd] at herr
      have hsub_le := norm_thetaHat_sub_le_sum hSne hS_comp.isClosed hS_conv hθ₀ hcl.estimator
        (τ := t₀ + q) (by omega) (d - 1)
      have htau_end : t₀ + (q : ℤ) + ((d - 1 : ℕ) : ℤ) = t - 1 := by
        dsimp [t]
        omega
      rw [htau_end] at hsub_le
      have hinner_le : |⟪φ, θHat (t - 1) - θHat (t₀ + q)⟫| ≤
          ‖φ‖ * ∑ r ∈ Finset.range (d - 1),
            ‖estimatorUpdateVec S δ ref y u θHat (t₀ + q + r)‖ := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        exact mul_le_mul_of_nonneg_left hsub_le (norm_nonneg φ)
      have hlast_eq : t - 1 = t₀ + (q : ℤ) + ((d - 1 : ℕ) : ℤ) := htau_end.symm
      have hsum_d : ‖estimatorUpdateVec S δ ref y u θHat (t - 1)‖ +
          ∑ r ∈ Finset.range (d - 1), ‖estimatorUpdateVec S δ ref y u θHat (t₀ + q + r)‖ =
          ∑ r ∈ Finset.range d, ‖estimatorUpdateVec S δ ref y u θHat (t₀ + q + r)‖ := by
        have hrange : Finset.range d = insert (d - 1) (Finset.range (d - 1)) := by
          ext r
          simp only [Finset.mem_range, Finset.mem_insert]
          omega
        rw [hrange, Finset.sum_insert Finset.notMem_range_self, ← hlast_eq]
      have herr_le : |auxTrackingError ref y yStar t| ≤
          ‖φ‖ * ∑ r ∈ Finset.range d, ‖estimatorUpdateVec S δ ref y u θHat (t₀ + q + r)‖ := by
        calc |auxTrackingError ref y yStar t|
            = |predictionError ref y u θHat t + ⟪φ, θHat (t - 1) - θHat (t₀ + q)⟫| := by
              rw [herr]
          _ ≤ |predictionError ref y u θHat t| + |⟪φ, θHat (t - 1) - θHat (t₀ + q)⟫| :=
              abs_add_le _ _
          _ ≤ ‖φ‖ * ‖estimatorUpdateVec S δ ref y u θHat (t - 1)‖ +
              ‖φ‖ * ∑ r ∈ Finset.range (d - 1),
                ‖estimatorUpdateVec S δ ref y u θHat (t₀ + q + r)‖ := by
              linarith [he_abs, hinner_le]
          _ = ‖φ‖ * (‖estimatorUpdateVec S δ ref y u θHat (t - 1)‖ +
              ∑ r ∈ Finset.range (d - 1),
                ‖estimatorUpdateVec S δ ref y u θHat (t₀ + q + r)‖) := by ring
          _ = ‖φ‖ * ∑ r ∈ Finset.range d,
              ‖estimatorUpdateVec S δ ref y u θHat (t₀ + q + r)‖ := by rw [hsum_d]
      have hφ_le : ‖φ‖ ≤ C_phi * (‖x₀‖ + linftyNorm r) := hφ_bd (t₀ + q) (by omega)
      exact herr_le.trans (mul_le_mul_of_nonneg_right hφ_le
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
  let a : ℕ → ℝ := fun k ↦ |trackingError y yStar (t₀ + d + k)|
  let b : ℕ → ℝ := fun q ↦ ∑ r ∈ Finset.range d, ‖estimatorUpdateVec S δ ref y u θHat (t₀ + q + r)‖
  let C₀ : ℝ := γ_l * K_init * (‖x₀‖ + linftyNorm r)
  let C₁ : ℝ := γ_l * C_phi * (‖x₀‖ + linftyNorm r)
  have ha_nn : ∀ k : ℕ, 0 ≤ a k := fun k ↦ abs_nonneg _
  have hb_nn : ∀ q : ℕ, 0 ≤ b q := fun q ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hC₀_nn : 0 ≤ C₀ := by positivity
  have hC₁_nn : 0 ≤ C₁ := by positivity
  have hconv : ∀ k : ℕ,
      a k ≤ C₀ * lam ^ k + C₁ * ∑ q ∈ Finset.range (k + 1), lam ^ (k - q) * b q := by
    intro k
    have hτs : τ₀ ≤ t₀ + d + k := by dsimp [τ₀]; omega
    have hduh := ltv_duhamel_solution (fun _ ↦ errorFilterMat ref) (errorStateVec n' y yStar)
      (fun j ↦ auxTrackingError ref y yStar (j + 1) • stdBasisVec n' ⟨0, by omega⟩)
      hτs (fun j _ ↦ errorStateVec_add_one hn' ref y yStar j)
    have hinit_norm :
        ‖Matrix.toEuclideanLin (stateTransitionMatrix (fun _ ↦ errorFilterMat ref)
          (t₀ + d + k) τ₀) (errorStateVec n' y yStar τ₀)‖ ≤ C₀ * lam ^ k := by
      rw [stateTransitionMatrix_const (errorFilterMat ref) hτs]
      have hexp : (t₀ + (d : ℤ) + (k : ℤ) - τ₀).toNat = k + 1 := by dsimp [τ₀]; omega
      rw [hexp]
      calc ‖matMulVec (errorFilterMat ref ^ (k + 1)) (errorStateVec n' y yStar τ₀)‖
          ≤ matOpNorm (errorFilterMat ref ^ (k + 1)) * ‖errorStateVec n' y yStar τ₀‖ :=
            norm_matMulVec_le _ _
        _ ≤ (γ_l * lam ^ (k + 1)) * (K_init * (‖x₀‖ + linftyNorm r)) := by
            exact mul_le_mul (hpow (k + 1)) hinit_err (norm_nonneg _) (by positivity)
        _ ≤ (γ_l * lam ^ k) * (K_init * (‖x₀‖ + linftyNorm r)) := by
            have hpow_le : lam ^ (k + 1) ≤ lam ^ k := by
              rw [pow_succ]
              nlinarith [pow_nonneg hlam_pos.le k, hlam_lt1]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow_le (by linarith)) (by positivity)
        _ = C₀ * lam ^ k := by dsimp [C₀]; ring
    have hsum_ico_eq :
        ∑ j ∈ Finset.Ico τ₀ (t₀ + d + k),
          ‖Matrix.toEuclideanLin (stateTransitionMatrix (fun _ ↦ errorFilterMat ref)
            (t₀ + d + k) (j + 1))
            (auxTrackingError ref y yStar (j + 1) • stdBasisVec n' ⟨0, by omega⟩)‖ ≤
          C₁ * ∑ q ∈ Finset.range (k + 1), lam ^ (k - q) * b q := by
      have hlen : t₀ + (d : ℤ) + (k : ℤ) = τ₀ + ((k + 1 : ℕ) : ℤ) := by dsimp [τ₀]; omega
      rw [hlen, int_sum_Ico_add_nat]
      calc ∑ q ∈ Finset.range (k + 1),
            ‖Matrix.toEuclideanLin (stateTransitionMatrix (fun _ ↦ errorFilterMat ref)
              (τ₀ + ((k + 1 : ℕ) : ℤ)) (τ₀ + q + 1))
              (auxTrackingError ref y yStar (τ₀ + q + 1) • stdBasisVec n' ⟨0, by omega⟩)‖
          ≤ ∑ q ∈ Finset.range (k + 1),
              γ_l * lam ^ (k - q) * |auxTrackingError ref y yStar (t₀ + d + q)| := by
            refine Finset.sum_le_sum fun q hq ↦ ?_
            have hq_lt : q < k + 1 := Finset.mem_range.mp hq
            have hq_le : τ₀ + (q : ℤ) + 1 ≤ τ₀ + ((k + 1 : ℕ) : ℤ) := by omega
            have harg1 : τ₀ + (q : ℤ) + 1 = t₀ + d + q := by dsimp [τ₀]; ring
            have hexp : (τ₀ + ((k + 1 : ℕ) : ℤ) - (τ₀ + (q : ℤ) + 1)).toNat = k - q := by
              dsimp [τ₀]; omega
            rw [stateTransitionMatrix_const (errorFilterMat ref) hq_le, hexp, harg1]
            calc ‖matMulVec (errorFilterMat ref ^ (k - q))
                  (auxTrackingError ref y yStar (t₀ + d + q) • stdBasisVec n' ⟨0, by omega⟩)‖
                ≤ matOpNorm (errorFilterMat ref ^ (k - q)) *
                    ‖auxTrackingError ref y yStar (t₀ + d + q) • stdBasisVec n' ⟨0, by omega⟩‖ :=
                  norm_matMulVec_le _ _
              _ ≤ (γ_l * lam ^ (k - q)) * |auxTrackingError ref y yStar (t₀ + d + q)| := by
                  rw [norm_smul, Real.norm_eq_abs, norm_stdBasisVec, mul_one]
                  exact mul_le_mul_of_nonneg_right (hpow (k - q)) (abs_nonneg _)
        _ ≤ ∑ q ∈ Finset.range (k + 1),
              γ_l * lam ^ (k - q) * ((C_phi * (‖x₀‖ + linftyNorm r)) * b q) := by
            refine Finset.sum_le_sum fun q _ ↦ ?_
            exact mul_le_mul_of_nonneg_left (haux_bd q) (by positivity)
        _ = C₁ * ∑ q ∈ Finset.range (k + 1), lam ^ (k - q) * b q := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            dsimp [C₁, b]
            ring
    have ha_le : a k ≤ ‖errorStateVec n' y yStar (t₀ + d + k)‖ := by
      have hcomp := abs_ofLp_le_norm (errorStateVec n' y yStar (t₀ + d + k)) ⟨0, by omega⟩
      simpa [a, errorStateVec_apply] using hcomp
    calc a k
        ≤ ‖errorStateVec n' y yStar (t₀ + d + k)‖ := ha_le
      _ = ‖Matrix.toEuclideanLin (stateTransitionMatrix (fun _ ↦ errorFilterMat ref)
            (t₀ + d + k) τ₀) (errorStateVec n' y yStar τ₀) +
          ∑ j ∈ Finset.Ico τ₀ (t₀ + d + k),
            Matrix.toEuclideanLin (stateTransitionMatrix (fun _ ↦ errorFilterMat ref)
              (t₀ + d + k) (j + 1))
              (auxTrackingError ref y yStar (j + 1) • stdBasisVec n' ⟨0, by omega⟩)‖ := by
          rw [hduh]
      _ ≤ ‖Matrix.toEuclideanLin (stateTransitionMatrix (fun _ ↦ errorFilterMat ref)
            (t₀ + d + k) τ₀) (errorStateVec n' y yStar τ₀)‖ +
          ∑ j ∈ Finset.Ico τ₀ (t₀ + d + k),
            ‖Matrix.toEuclideanLin (stateTransitionMatrix (fun _ ↦ errorFilterMat ref)
              (t₀ + d + k) (j + 1))
              (auxTrackingError ref y yStar (j + 1) • stdBasisVec n' ⟨0, by omega⟩)‖ :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
      _ ≤ C₀ * lam ^ k + C₁ * ∑ q ∈ Finset.range (k + 1), lam ^ (k - q) * b q :=
          add_le_add hinit_norm hsum_ico_eq
  have hpart : ∀ M : ℕ,
      ∑ k ∈ Finset.range M, trackingError y yStar (t₀ + d + k) ^ 2 ≤
        c₂ * (‖x₀‖ ^ 2 + linftyNorm r ^ 2) := by
    intro M
    have hyoung := sum_sq_le_of_exp_conv_bound hlam_mem hC₀_nn hC₁_nn ha_nn hb_nn hconv M
    have hb_sq_sum : ∑ q ∈ Finset.range M, b q ^ 2 ≤ 8 * (d : ℝ) ^ 2 * setNorm S ^ 2 := by
      have hpw : ∀ q : ℕ,
          b q ^ 2 ≤ (d : ℝ) * ∑ r ∈ Finset.range d,
            ‖estimatorUpdateVec S δ ref y u θHat (t₀ + q + r)‖ ^ 2 := by
        intro q
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range d)
          (fun _ ↦ (1 : ℝ)) (fun r ↦ ‖estimatorUpdateVec S δ ref y u θHat (t₀ + q + r)‖)
        simpa [b] using hcs
      have hsum_upd : ∑ j ∈ Finset.Ico t₀ (t₀ + M + d),
          ‖estimatorUpdateVec S δ ref y u θHat j‖ ^ 2 ≤ 8 * setNorm S ^ 2 := by
        have hest := sum_norm_estimatorUpdateVec_sq_le (n := n) (m := m) (d := d) (n' := n')
          hd hn'n hSne hS_comp.isClosed hS_conv hS_bdd hθ₀ hθ_pred hcl.estimator
          (τ := t₀) (t := t₀ + M + d) le_rfl (by omega)
          fun j hj k hk ↦ hcl.plant _ (by have := (Finset.mem_Ico.mp hj).1; omega)
        have hzero :
            ∑ j ∈ Finset.Ico t₀ (t₀ + M + d),
              deadzoneSwitch S δ ref y u θHat j *
                (filteredDisturbance θ ref (fun _ ↦ 0) (j - d + 1) ^ 2 /
                  ‖regressorVec n m d y u (j - d + 1)‖ ^ 2) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [filteredDisturbance_zero]
          ring
        rw [hzero, mul_zero, add_zero] at hest
        exact hest
      calc ∑ q ∈ Finset.range M, b q ^ 2
          ≤ ∑ q ∈ Finset.range M, ((d : ℝ) * ∑ r ∈ Finset.range d,
              ‖estimatorUpdateVec S δ ref y u θHat (t₀ + q + r)‖ ^ 2) :=
            Finset.sum_le_sum fun q _ ↦ hpw q
        _ = (d : ℝ) * ∑ r ∈ Finset.range d, ∑ q ∈ Finset.range M,
              ‖estimatorUpdateVec S δ ref y u θHat (t₀ + q + r)‖ ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_comm]
        _ ≤ (d : ℝ) * ∑ _r ∈ Finset.range d, (8 * setNorm S ^ 2) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r hr ↦ ?_) (by positivity)
            exact (sum_shift_norm_sq_le_Ico (estimatorUpdateVec S δ ref y u θHat)
              t₀ M d r (Finset.mem_range.mp hr)).trans hsum_upd
        _ = 8 * (d : ℝ) ^ 2 * setNorm S ^ 2 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            ring
    have hxy_sq : (‖x₀‖ + linftyNorm r) ^ 2 ≤ 2 * (‖x₀‖ ^ 2 + linftyNorm r ^ 2) := by
      have : 0 ≤ (‖x₀‖ - linftyNorm r) ^ 2 := sq_nonneg _
      linarith
    have hC₀_sq : 2 * C₀ ^ 2 / (1 - lam ^ 2) ≤
        (4 * (γ_l * K_init) ^ 2 / (1 - lam ^ 2)) * (‖x₀‖ ^ 2 + linftyNorm r ^ 2) := by
      have hnum : 2 * C₀ ^ 2 ≤ 4 * (γ_l * K_init) ^ 2 * (‖x₀‖ ^ 2 + linftyNorm r ^ 2) := by
        calc 2 * C₀ ^ 2 = 2 * (γ_l * K_init) ^ 2 * (‖x₀‖ + linftyNorm r) ^ 2 := by
              dsimp [C₀]; ring
          _ ≤ 2 * (γ_l * K_init) ^ 2 * (2 * (‖x₀‖ ^ 2 + linftyNorm r ^ 2)) :=
              mul_le_mul_of_nonneg_left hxy_sq (by positivity)
          _ = 4 * (γ_l * K_init) ^ 2 * (‖x₀‖ ^ 2 + linftyNorm r ^ 2) := by ring
      calc 2 * C₀ ^ 2 / (1 - lam ^ 2)
          ≤ (4 * (γ_l * K_init) ^ 2 * (‖x₀‖ ^ 2 + linftyNorm r ^ 2)) / (1 - lam ^ 2) :=
            div_le_div_of_nonneg_right hnum h1sub_sq_pos.le
        _ = (4 * (γ_l * K_init) ^ 2 / (1 - lam ^ 2)) * (‖x₀‖ ^ 2 + linftyNorm r ^ 2) := by ring
    have hC₁_sq : 2 * C₁ ^ 2 / (1 - lam) ^ 2 * ∑ q ∈ Finset.range M, b q ^ 2 ≤
        (32 * (γ_l * C_phi) ^ 2 * (d : ℝ) ^ 2 * setNorm S ^ 2 / (1 - lam) ^ 2) *
          (‖x₀‖ ^ 2 + linftyNorm r ^ 2) := by
      have hnum : 2 * C₁ ^ 2 * (8 * (d : ℝ) ^ 2 * setNorm S ^ 2) ≤
          32 * (γ_l * C_phi) ^ 2 * (d : ℝ) ^ 2 * setNorm S ^ 2 * (‖x₀‖ ^ 2 + linftyNorm r ^ 2) := by
        calc 2 * C₁ ^ 2 * (8 * (d : ℝ) ^ 2 * setNorm S ^ 2)
            = 16 * (γ_l * C_phi) ^ 2 * (d : ℝ) ^ 2 * setNorm S ^ 2 *
                (‖x₀‖ + linftyNorm r) ^ 2 := by dsimp [C₁]; ring
          _ ≤ 16 * (γ_l * C_phi) ^ 2 * (d : ℝ) ^ 2 * setNorm S ^ 2 *
                (2 * (‖x₀‖ ^ 2 + linftyNorm r ^ 2)) :=
              mul_le_mul_of_nonneg_left hxy_sq (by positivity)
          _ = 32 * (γ_l * C_phi) ^ 2 * (d : ℝ) ^ 2 * setNorm S ^ 2 *
                (‖x₀‖ ^ 2 + linftyNorm r ^ 2) := by ring
      calc 2 * C₁ ^ 2 / (1 - lam) ^ 2 * ∑ q ∈ Finset.range M, b q ^ 2
          ≤ 2 * C₁ ^ 2 / (1 - lam) ^ 2 * (8 * (d : ℝ) ^ 2 * setNorm S ^ 2) :=
            mul_le_mul_of_nonneg_left hb_sq_sum (by positivity)
        _ = (2 * C₁ ^ 2 * (8 * (d : ℝ) ^ 2 * setNorm S ^ 2)) / (1 - lam) ^ 2 := by ring
        _ ≤ (32 * (γ_l * C_phi) ^ 2 * (d : ℝ) ^ 2 * setNorm S ^ 2 *
              (‖x₀‖ ^ 2 + linftyNorm r ^ 2)) / (1 - lam) ^ 2 :=
            div_le_div_of_nonneg_right hnum (sq_nonneg _)
        _ = (32 * (γ_l * C_phi) ^ 2 * (d : ℝ) ^ 2 * setNorm S ^ 2 / (1 - lam) ^ 2) *
              (‖x₀‖ ^ 2 + linftyNorm r ^ 2) := by ring
    have ha_eq : ∀ k : ℕ, trackingError y yStar (t₀ + d + k) ^ 2 = a k ^ 2 := fun k ↦ by
      simp [a, sq_abs]
    simp_rw [ha_eq]
    calc ∑ k ∈ Finset.range M, a k ^ 2
        ≤ 2 * C₀ ^ 2 / (1 - lam ^ 2) +
            2 * C₁ ^ 2 / (1 - lam) ^ 2 * ∑ q ∈ Finset.range M, b q ^ 2 := hyoung
      _ ≤ (4 * (γ_l * K_init) ^ 2 / (1 - lam ^ 2)) * (‖x₀‖ ^ 2 + linftyNorm r ^ 2) +
            (32 * (γ_l * C_phi) ^ 2 * (d : ℝ) ^ 2 * setNorm S ^ 2 / (1 - lam) ^ 2) *
              (‖x₀‖ ^ 2 + linftyNorm r ^ 2) := add_le_add hC₀_sq hC₁_sq
      _ = c₂ * (‖x₀‖ ^ 2 + linftyNorm r ^ 2) := by dsimp [c₂]; ring
  exact ⟨summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hpart,
    Real.tsum_le_of_sum_range_le (fun _ ↦ sq_nonneg _) hpart⟩

/-- **Noise-free asymptotic tracking** (Eq. (35), Section IV): under the standing
assumptions of Theorem 1 with $w = 0$ and causal reference state ($r(s) = 0$ for $s < t_0$,
$y^*(s) = 0$ for $s < t_0 + d$), the tracking error converges to zero:
$\lim_{k \to \infty} \varepsilon(t_0 + d + k) = 0$. -/
theorem theorem1_noise_free_asymptotic_tracking {n m d n' : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hn' : 1 ≤ n') (hn'n : n' ≤ n) {S_ab : Set (PlantParams n m)} (hSab : IsAdmissiblePlantSet S_ab)
    (ref : RefModelParams n' d) (hrefL : HasRootsInOpenUnitDisk (refPolyL ref))
    {S : Set (EuclideanSpace ℝ (Fin (n + m + d)))}
    (hS : IsAdmissiblePredictorSet hd (predictorParamSet S_ab ref) S)
    {t₀ : ℤ} {θ₀ : EuclideanSpace ℝ (Fin (n + m + d))} {θ : PlantParams n m}
    {r w : ℤ → ℝ} {δ : WithTop ℝ} {y yStar u : ℤ → ℝ}
    {θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))}
    (hθ₀ : θ₀ ∈ S) (hθ : θ ∈ S_ab) (hr_bdd : IsBoundedSeq r) (hw0 : ∀ s : ℤ, w s = 0)
    (hδ : IsValidDeadzone δ)
    (hcl : SatisfiesClosedLoop hd θ ref S δ t₀ θ₀ y yStar u r w θHat)
    (hr0 : ∀ s < t₀, r s = 0) (hyStar0 : ∀ s < t₀ + d, yStar s = 0) :
    Tendsto (fun k : ℕ ↦ trackingError y yStar (t₀ + d + k)) atTop (𝓝 0) := by
  have hIco := (spectralRadiusBound_mem_Ico hn hd hn' hSab hrefL).1
  let lam : ℝ := (spectralRadiusBound S_ab ref + 1) / 2
  have hlam : lam ∈ Set.Ioo (spectralRadiusBound S_ab ref) 1 :=
    ⟨by dsimp [lam]; linarith [hIco.2], by dsimp [lam]; linarith [hIco.2]⟩
  obtain ⟨_, _, hl2⟩ :=
    theorem1_noise_free_l2_tracking_bound hn hd hn' hn'n hSab ref hrefL hS hlam
  have hsum := (hl2 t₀ (initConditionVec n m d y u t₀) θ₀ θ r w δ y yStar u θHat
    hθ₀ hθ hr_bdd hw0 hδ rfl hcl hr0 hyStar0).1
  have hsq_tend : Tendsto (fun k : ℕ ↦ trackingError y yStar (t₀ + d + k) ^ 2) atTop (𝓝 0) :=
    hsum.tendsto_atTop_zero
  rw [Metric.tendsto_atTop] at hsq_tend ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hsq_tend (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N, fun k hk ↦ ?_⟩
  have hlt := hN k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hlt
  rw [Real.dist_eq, sub_zero]
  nlinarith [sq_abs (trackingError y yStar (t₀ + d + k)),
    abs_nonneg (trackingError y yStar (t₀ + d + k))]

/-- **Theorem 1**: for every
$\lambda \in (\underline{\lambda}, 1)$, there exists a constant $c > 0$ (uniform over
$\delta \in (0, \infty]$, $t_0 \in \mathbb{Z}$, $\theta \in \mathcal{S}_{ab}$,
$r, w \in \boldsymbol{\ell}_\infty$, $\theta_0 \in \mathcal{S}$, and $x_0$) such that along
every closed-loop trajectory with causal reference input ($r(s) = 0$ for $s < t_0$):
1. for all $t \ge t_0$,
   $\|\phi(t)\| \le c \lambda^{t - t_0} \|x_0\| + \sum_{j = t_0}^t c \lambda^{t - j} (|r(j)| +
   |w(j)|)$; and
2. if moreover $w = 0$ and the reference model output is causally initialized
   ($y^*(s) = 0$ for $s < t_0 + d$), then
   $\sum_{k = 0}^{\infty} \varepsilon(t_0 + d + k)^2 \le c (\|x_0\|^2 + \|r\|_\infty^2)$. -/
theorem theorem1_mrac_linear_like_bound {n m d n' : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hn' : 1 ≤ n') (hn'n : n' ≤ n) {S_ab : Set (PlantParams n m)} (hSab : IsAdmissiblePlantSet S_ab)
    (ref : RefModelParams n' d) (hrefL : HasRootsInOpenUnitDisk (refPolyL ref))
    {S : Set (EuclideanSpace ℝ (Fin (n + m + d)))}
    (hS : IsAdmissiblePredictorSet hd (predictorParamSet S_ab ref) S)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (spectralRadiusBound S_ab ref) 1) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (t₀ : ℤ) (x₀ : EuclideanSpace ℝ (Fin ((n + d - 1) + (m + 2 * d - 1))))
        (θ₀ : EuclideanSpace ℝ (Fin (n + m + d))) (θ : PlantParams n m)
        (r w : ℤ → ℝ) (δ : WithTop ℝ)
        (y yStar u : ℤ → ℝ) (θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))),
        θ₀ ∈ S → θ ∈ S_ab → IsBoundedSeq r → IsBoundedSeq w →
        IsValidDeadzone δ →
        initConditionVec n m d y u t₀ = x₀ →
        SatisfiesClosedLoop hd θ ref S δ t₀ θ₀ y yStar u r w θHat →
        (∀ s < t₀, r s = 0) →
        (∀ t : ℤ, t₀ ≤ t →
          ‖regressorVec n m d y u t‖ ≤
            c * lam ^ (t - t₀).toNat * ‖x₀‖ +
              ∑ j ∈ Finset.Icc t₀ t, c * lam ^ (t - j).toNat * (|r j| + |w j|)) ∧
        ((∀ s : ℤ, w s = 0) → (∀ s < t₀ + d, yStar s = 0) →
          Summable (fun k : ℕ ↦ trackingError y yStar (t₀ + d + k) ^ 2) ∧
            ∑' k : ℕ, trackingError y yStar (t₀ + d + k) ^ 2 ≤
              c * (‖x₀‖ ^ 2 + linftyNorm r ^ 2)) := by
  have hIco := (spectralRadiusBound_mem_Ico hn hd hn' hSab hrefL).1
  have hlam_nn : 0 ≤ lam := hIco.1.trans hlam.1.le
  obtain ⟨c₁, hc₁, hbd1⟩ := theorem1_exp_conv_bound hn hd hn' hn'n hSab ref hrefL hS hlam
  obtain ⟨c₂, hc₂, hbd2⟩ :=
    theorem1_noise_free_l2_tracking_bound hn hd hn' hn'n hSab ref hrefL hS hlam
  refine ⟨max c₁ c₂, lt_of_lt_of_le hc₁ (le_max_left c₁ c₂), ?_⟩
  intro t₀ x₀ θ₀ θ r w δ y yStar u θHat hθ₀ hθ hr_bdd hw_bdd hδ hx₀ hcl hr0
  have hc₁_le : c₁ ≤ max c₁ c₂ := le_max_left c₁ c₂
  have hc₂_le : c₂ ≤ max c₁ c₂ := le_max_right c₁ c₂
  refine ⟨fun t ht ↦ ?_, fun hw0 hyStar0 ↦ ?_⟩
  · have h1 := hbd1 t₀ x₀ θ₀ θ r w δ y yStar u θHat hθ₀ hθ hr_bdd hw_bdd hδ hx₀ hcl hr0 t ht
    have hpow_le : c₁ * lam ^ (t - t₀).toNat * ‖x₀‖ ≤
        max c₁ c₂ * lam ^ (t - t₀).toNat * ‖x₀‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc₁_le (pow_nonneg hlam_nn _)) (norm_nonneg x₀)
    have hsum_le : ∑ j ∈ Finset.Icc t₀ t, c₁ * lam ^ (t - j).toNat * (|r j| + |w j|) ≤
        ∑ j ∈ Finset.Icc t₀ t, max c₁ c₂ * lam ^ (t - j).toNat * (|r j| + |w j|) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc₁_le (pow_nonneg hlam_nn _)) (by positivity)
    exact h1.trans (add_le_add hpow_le hsum_le)
  · have h2 := hbd2 t₀ x₀ θ₀ θ r w δ y yStar u θHat hθ₀ hθ hr_bdd hw0 hδ hx₀ hcl hr0 hyStar0
    refine ⟨h2.1, h2.2.trans ?_⟩
    exact mul_le_mul_of_nonneg_right hc₂_le (by positivity)

end Papers.arxiv_2109_10611
