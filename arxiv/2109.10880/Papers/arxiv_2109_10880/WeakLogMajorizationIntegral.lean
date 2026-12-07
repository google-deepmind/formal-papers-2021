module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih Yu Chang, Yimin Wei, "Generalized
   T-product Tensor Bernstein Bounds", arXiv:2109.10880, https://arxiv.org/abs/2109.10880.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_10880.MajorizationIntegralThms

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Weak Log-Majorization with Integral Average: Forward Implications

Formalizes the `[RCLike 𝕜]` spectral bridges and the forward implications `(1) ⟹ (2)` and
`(1) ⟹ (3)` of Theorem 7 of `arXiv:2109.10880v2`:

1. **Shared `[RCLike 𝕜]` spectral bridges and convexity monotonicity**:
   `tDet_eq_ofReal_prod_tSingVec`, `re_tDet_eq_prod_tSingVec`,
   `tSchattenNorm_one_tRpow_eq_sum_of_isTPSD`, `smul_tIdentity_tLe_iff_forall_le_tSingVec`,
   `antitone_expIntegralLog_vec`.
2. **Positive uniformly lower-bounded forward implications (`(0, ∞)`)**:
   `weakLogMaj_vector_rho_le_of_pos_bdd`, `weakLogMaj_vector_rho_add_le_of_pos_bdd`,
   `weakLogMajorized_integral_tUINorm_le_of_pos_bdd`, and
   `weakLogMajorized_integral_tUINorm_add_le_of_pos_bdd` with explicit `MonotoneOn · (Set.Ioi 0)`
   (repairing the omitted monotonicity assumption in `\label{thm:weak int average thm 7}`).
3. **Full TPSD forward implications (`[0, ∞)`)**: `weakLogMajorized_integral_tUINorm_le` and
   `weakLogMajorized_integral_tUINorm_add_le`, where continuity on `[0, ∞)` together with
   (`log`-)`convex`ity in `log x` forces monotonicity on `[0, ∞)` automatically.
-/

public section
noncomputable section

namespace Papers.arxiv_2109_10880

open Filter Finset Function MeasureTheory Topology
open scoped Matrix.Norms.L2Operator

/-! ### 1. Shared `[RCLike 𝕜]` Spectral Determinant, Trace-Norm, and Convexity Helpers -/

section Helpers

private def eigIdxEquiv' (p m : ℕ) : Fin (p * m) ≃ Fin p × Fin m :=
  (Fin.castOrderIso (by simp [Fintype.card_prod] :
    p * m = Fintype.card (Fin p × Fin m))).toEquiv.trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p × Fin m))))

/-- Determinant of a TPSD tensor over `[RCLike 𝕜]` equals the cast product of its T-singular
values. -/
theorem tDet_eq_ofReal_prod_tSingVec {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsTPSD C) :
    tDet C = ((∏ j : Fin (p * m), tSingVec C j : ℝ) : 𝕜) := by
  have hCherm : IsHermitian C := ((isTPSD_def C).mp hC).1
  have hM : (bcirc C).IsHermitian := hCherm.bcirc_isHermitian
  rw [tDet_def, hM.det_eq_prod_eigenvalues, tSingVec_of_isTPSD hC]
  push_cast
  exact (Equiv.prod_comp (eigIdxEquiv' p m) fun ij ↦ (hM.eigenvalues ij : 𝕜)).symm.trans
    (Finset.prod_congr rfl fun idx _ ↦ by
      simp only [eigIdxEquiv', Equiv.trans_apply, IsHermitian.tEigVec_def]
      congr 1
      rw [← Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hM]; rfl)

/-- Real part of `tDet C` for TPSD `C` over `[RCLike 𝕜]` equals `∏ j, tSingVec C j`. -/
theorem re_tDet_eq_prod_tSingVec {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsTPSD C) :
    RCLike.re (tDet C) = ∏ j : Fin (p * m), tSingVec C j := by
  rw [tDet_eq_ofReal_prod_tSingVec hC, RCLike.ofReal_re]

/-- Trace norm of `tRpow C (-q)` equals `∑ j, (tSingVec C j) ^ (-q)` for TPSD `C` over
`[RCLike 𝕜]`. -/
theorem tSchattenNorm_one_tRpow_eq_sum_of_isTPSD {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsTPSD C) (q : ℝ) :
    tSchattenNorm 1 le_rfl (tRpow C (-q)) = ∑ j : Fin (p * m), (tSingVec C j) ^ (-q) := by
  rw [tSchattenNorm_one_eq_tKyFanNorm, tKyFanNorm_def, tRpow_eq_tCfc hC (-q),
    tUINorm_tCfc_of_isTPSD (isSymmetricGauge_kyFanGaugeSeminorm (p * m) (p * m)) _ hC,
    kyFanGaugeSeminorm_apply]
  have hfilt : (univ.filter fun j : Fin (p * m) ↦ j.val < p * m) = univ := by ext j; simp
  rw [hfilt, TauCeti.sum_decSort]
  exact sum_congr rfl fun j _ ↦ abs_of_nonneg (Real.rpow_nonneg (tSingVec_nonneg C j) _)

/-- Tensor Loewner lower bound `δ • tIdentity ⪯ C` is equivalent to `∀ j, δ ≤ tSingVec C j` for
TPSD `C`. -/
theorem smul_tIdentity_tLe_iff_forall_le_tSingVec {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsTPSD C) (δ : ℝ) :
    tLe ((δ : 𝕜) • tIdentity) C ↔ ∀ j : Fin (p * m), δ ≤ tSingVec C j := by
  have hCherm : IsHermitian C := ((isTPSD_def C).mp hC).1
  have hM : (bcirc C).IsHermitian := hCherm.bcirc_isHermitian
  have hsa : IsSelfAdjoint (bcirc C) := Matrix.isHermitian_iff_isSelfAdjoint.mp hM
  have hcont : ContinuousOn (fun x : ℝ ↦ x) (spectrum ℝ (bcirc C)) :=
    continuous_id.continuousOn
  have hcongr : ContinuousOn (fun _ : ℝ ↦ δ) (spectrum ℝ (bcirc C)) :=
    continuous_const.continuousOn
  have hsub : bcirc C - (δ : 𝕜) • (1 : Matrix (Fin p × Fin m) (Fin p × Fin m) 𝕜) =
      cfc (fun x : ℝ ↦ x - δ) (bcirc C) := by
    rw [cfc_sub (fun x : ℝ ↦ x) (fun _ ↦ δ) (bcirc C) hcont hcongr, cfc_id' ℝ (bcirc C) hsa,
      cfc_const δ (bcirc C) hsa, Algebra.algebraMap_eq_smul_one]
    ext i j; simp [RCLike.real_smul_eq_coe_mul]
  have heig : ∀ j : Fin (p * m), hM.eigenvalues (eigIdxEquiv' p m j) = tSingVec C j := fun j ↦ by
    simp only [tSingVec_of_isTPSD hC, eigIdxEquiv', Equiv.trans_apply, IsHermitian.tEigVec_def]
    rw [← Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hM]; rfl
  rw [tLe_iff_bcirc_le, Matrix.le_iff, bcirc_smul, bcirc_tIdentity, hsub]
  constructor
  · intro hpsd j
    have hdiff_herm : (cfc (fun x : ℝ ↦ x - δ) (bcirc C)).IsHermitian :=
      Matrix.isHermitian_iff_isSelfAdjoint.mpr IsSelfAdjoint.cfc
    have hsp := cfc_map_spectrum (R := ℝ) (A := Matrix (Fin p × Fin m) (Fin p × Fin m) 𝕜)
      (p := IsSelfAdjoint) (f := fun x : ℝ ↦ x - δ) (a := bcirc C) hsa (hcont.sub hcongr)
    have hmem : hM.eigenvalues (eigIdxEquiv' p m j) - δ ∈
        spectrum ℝ (cfc (fun x : ℝ ↦ x - δ) (bcirc C)) := by
      rw [hsp]; refine ⟨hM.eigenvalues (eigIdxEquiv' p m j), ?_, rfl⟩
      rw [hM.spectrum_real_eq_range_eigenvalues]; exact ⟨_, rfl⟩
    rw [hdiff_herm.spectrum_real_eq_range_eigenvalues] at hmem
    obtain ⟨idx, hidx⟩ := hmem
    have hnn := hpsd.eigenvalues_nonneg idx
    rw [hidx, heig j] at hnn
    linarith
  · intro hall
    refine Matrix.posSemidef_cfc_of_nonneg fun x hx ↦ ?_
    rw [hM.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨ij, rfl⟩ := hx
    let j := (eigIdxEquiv' p m).symm ij
    have hij : eigIdxEquiv' p m j = ij := (eigIdxEquiv' p m).apply_symm_apply ij
    rw [← hij, heig j]
    exact sub_nonneg.mpr (hall j)

/-- Pointwise antitonicity of measurable bounded vectors is preserved under `expIntegralLog`. -/
theorem antitone_expIntegralLog_vec {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsFiniteMeasure ν] {r : ℕ} {w : Ω → Fin r → ℝ} (hw_anti : ∀ τ, Antitone (w τ))
    (hw_meas : ∀ j, AEStronglyMeasurable (fun τ ↦ w τ j) ν)
    {M : ℝ} (hw_bdd : ∀ᵐ τ ∂ν, ∀ j, 0 ≤ w τ j ∧ w τ j ≤ M) :
    Antitone fun j : Fin r ↦ expIntegralLog ν (fun τ ↦ w τ j) := fun i j hij ↦ by
  refine expIntegralLog_mono ν (hw_meas i) ?_ (Eventually.of_forall fun τ ↦ hw_anti τ hij)
  exact Integrable.of_bound (hw_meas i) (max M 0) (hw_bdd.mono fun τ hτ ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hτ i).1]
    exact (hτ i).2.trans (le_max_left M 0))

private lemma mono_comp_exp_of_pos {f : ℝ → ℝ} (hf_pos : ∀ t > 0, 0 < f t)
    (hf_mono : MonotoneOn f (Set.Ioi 0)) : Monotone fun u ↦ Real.log (f (Real.exp u)) :=
  fun u v huv ↦ Real.log_le_log (hf_pos _ (Real.exp_pos u))
    (hf_mono (Real.exp_pos u) (Real.exp_pos v) (Real.exp_le_exp.mpr huv))

private lemma mono_comp_exp_of_Ioi {g : ℝ → ℝ} (hg_mono : MonotoneOn g (Set.Ioi 0)) :
    Monotone fun u ↦ g (Real.exp u) :=
  fun u v huv ↦ hg_mono (Real.exp_pos u) (Real.exp_pos v) (Real.exp_le_exp.mpr huv)

private lemma continuousOn_Ici_nonneg_and_monotone_of_log_convex {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ici 0)) (hf_pos : ∀ x > 0, 0 < f x)
    (hf_conv : ConvexOn ℝ Set.univ (fun u ↦ Real.log (f (Real.exp u)))) :
    (∀ x ≥ 0, 0 ≤ f x) ∧ MonotoneOn f (Set.Ici 0) := by
  have hlim : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
    (hf_cont (0 : ℝ) (Set.mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
  have hf0_nn : 0 ≤ f 0 := ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun x hx ↦
    (hf_pos x hx).le)
  have hnn : ∀ x ≥ 0, 0 ≤ f x := fun x hx ↦ by
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · exact hf0_nn
    · exact (hf_pos x hx_pos).le
  have hmono_u := monotone_of_log_convexOn_exp_tendsto hf_pos hf_conv hlim
  have hmono_pos : MonotoneOn f (Set.Ioi 0) := fun x hx y hy hxy ↦ by
    have hlog := hmono_u (Real.log_le_log hx hxy)
    simp only [Real.exp_log hx, Real.exp_log hy] at hlog
    exact (Real.log_le_log_iff (hf_pos x hx) (hf_pos y hy)).mp hlog
  refine ⟨hnn, fun x hx y hy hxy ↦ ?_⟩
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rcases eq_or_lt_of_le hy with rfl | hy_pos
    · exact le_rfl
    · refine le_of_tendsto hlim ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hy_pos)] with t ht0 hty
      exact hmono_pos ht0 hy_pos hty.le
  · exact hmono_pos hx_pos (hx_pos.trans_le hxy) hxy

private lemma continuousOn_Ici_nonneg_and_monotone_of_convex {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Ici 0)) (hg_nn : ∀ x > 0, 0 ≤ g x)
    (hg_conv : ConvexOn ℝ Set.univ (fun u ↦ g (Real.exp u))) :
    (∀ x ≥ 0, 0 ≤ g x) ∧ MonotoneOn g (Set.Ici 0) := by
  have hlim : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) :=
    (hg_cont (0 : ℝ) (Set.mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
  have hg0_nn : 0 ≤ g 0 := ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun x hx ↦
    hg_nn x hx)
  have hnn : ∀ x ≥ 0, 0 ≤ g x := fun x hx ↦ by
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · exact hg0_nn
    · exact hg_nn x hx_pos
  have hmono_u := monotone_of_convexOn_exp_tendsto hg_conv hlim
  have hmono_pos : MonotoneOn g (Set.Ioi 0) := fun x hx y hy hxy ↦ by
    simpa only [Real.exp_log hx, Real.exp_log hy] using hmono_u (Real.log_le_log hx hxy)
  refine ⟨hnn, fun x hx y hy hxy ↦ ?_⟩
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rcases eq_or_lt_of_le hy with rfl | hy_pos
    · exact le_rfl
    · refine le_of_tendsto hlim ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hy_pos)] with t ht0 hty
      exact hmono_pos ht0 hy_pos hty.le
  · exact hmono_pos hx_pos (hx_pos.trans_le hxy) hxy

private lemma aestronglyMeasurable_comp_Ici {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {y : Ω → ℝ} (hy : AEStronglyMeasurable y ν) (hy_nn : ∀ᵐ τ ∂ν, 0 ≤ y τ)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0)) :
    AEStronglyMeasurable (fun τ ↦ f (y τ)) ν := by
  have hcont : Continuous fun x : ℝ ↦ f (max x 0) :=
    hf.comp_continuous (continuous_id.max continuous_const) fun x ↦ le_max_right x 0
  exact (hcont.comp_aestronglyMeasurable hy).congr (hy_nn.mono fun τ hτ ↦ by simp [max_eq_left hτ])

private lemma aestronglyMeasurable_rho_comp_Ici {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {r : ℕ} (ρ : Seminorm ℝ (Fin r → ℝ)) {w : Ω → Fin r → ℝ}
    (hw_meas : ∀ j, AEStronglyMeasurable (fun τ ↦ w τ j) ν)
    (hw_nn : ∀ᵐ τ ∂ν, ∀ j, 0 ≤ w τ j) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0)) :
    AEStronglyMeasurable (fun τ ↦ ρ (fun j ↦ f (w τ j))) ν := by
  have hc : ∀ j, AEStronglyMeasurable (fun τ ↦ f (w τ j)) ν := fun j ↦
    aestronglyMeasurable_comp_Ici (hw_meas j) (hw_nn.mono fun τ hτ ↦ hτ j) hf
  have heq : (fun τ j ↦ f (w τ j)) =
      ∑ j : Fin r, fun τ ↦ f (w τ j) • Pi.single j (1 : ℝ) := by
    classical
    ext τ k
    simp [Finset.sum_apply, Pi.single_apply]
  exact (continuous_seminorm_fin ρ).comp_aestronglyMeasurable
    (heq ▸ aestronglyMeasurable_sum univ fun j _ ↦ (hc j).smul_const (Pi.single j (1 : ℝ)))

private lemma symmetricGauge_le_const_mul_ones {r : ℕ} {ρ : Seminorm ℝ (Fin r → ℝ)}
    (hρ : ρ.IsSymmetricGauge) {v : Fin r → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ j, 0 ≤ v j ∧ v j ≤ C) :
    ρ v ≤ C * ρ (fun _ ↦ 1) := by
  have habs : |v| ≤ |C • (fun _ : Fin r ↦ (1 : ℝ))| := fun j ↦ by
    simp only [Pi.abs_apply, Pi.smul_apply, smul_eq_mul, mul_one,
      abs_of_nonneg (hv j).1, abs_of_nonneg hC, (hv j).2]
  have hle := hρ.apply_le_of_abs_le habs
  rwa [map_smul_eq_mul ρ, Real.norm_eq_abs, abs_of_nonneg hC] at hle

end Helpers

/-! ### 2. Positive Uniformly Lower-Bounded Forward Implications (`(0, ∞)`) -/

section PositiveBounded

/-- Vector-level log-convex weak log-majorization inequality for uniformly lower-bounded positive
measurable tuples (`\label{thm:weak int average thm 7}`, `(1) ⟹ (2)` with explicit
monotonicity). -/
theorem weakLogMaj_vector_rho_le_of_pos_bdd {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {r : ℕ} {ρ : Seminorm ℝ (Fin r → ℝ)} (hρ : ρ.IsSymmetricGauge)
    {x : Fin r → ℝ} (hx_pos : ∀ j, 0 < x j)
    {w : Ω → Fin r → ℝ} (hw_meas : ∀ j, AEStronglyMeasurable (fun τ ↦ w τ j) ν)
    {δ M : ℝ} (hδ : 0 < δ) (hw_bdd : ∀ᵐ τ ∂ν, ∀ j, δ ≤ w τ j ∧ w τ j ≤ M)
    (hmaj : TauCeti.IsLogMajorizedBy x (fun j ↦ expIntegralLog ν (fun τ ↦ w τ j)))
    {f : ℝ → ℝ} (hf_pos : ∀ t > 0, 0 < f t) (hf_mono : MonotoneOn f (Set.Ioi 0))
    (hf_conv : ConvexOn ℝ Set.univ (fun u ↦ Real.log (f (Real.exp u)))) :
    Integrable (fun τ ↦ Real.log (ρ (fun j ↦ f (w τ j)))) ν ∧
      (∀ᵐ τ ∂ν, 0 ≤ ρ (fun j ↦ f (w τ j))) ∧
      ρ (fun j ↦ f (x j)) ≤ expIntegralLog ν (fun τ ↦ ρ (fun j ↦ f (w τ j))) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have h0 : ∀ v : Fin 0 → ℝ, ρ v = 0 := fun v ↦ by rw [Subsingleton.elim v 0, map_zero]
    simp [h0]
  · rcases symmetricGauge_eq_zero_or_pos hρ with hzero | hρ_pos
    · simp [hzero]
    · have hf_cont : ContinuousOn f (Set.Ioi 0) :=
        continuousOn_Ioi_of_log_convexOn_exp hf_pos hf_conv
      let e : Fin r → ℝ := fun _ ↦ 1
      have hρe_pos : 0 < ρ e := hρ_pos e fun h ↦ one_ne_zero (congr_fun h ⟨0, hr⟩)
      obtain ⟨τ₀, hτ₀⟩ := hw_bdd.exists
      have hδM : δ ≤ M := (hτ₀ ⟨0, hr⟩).1.trans (hτ₀ ⟨0, hr⟩).2
      have hM_pos : 0 < M := hδ.trans_le hδM
      have hw_pos : ∀ᵐ τ ∂ν, ∀ j, 0 < w τ j ∧ w τ j ≤ max M 1 :=
        hw_bdd.mono fun τ hτ j ↦ ⟨hδ.trans_le (hτ j).1, (hτ j).2.trans (le_max_left M 1)⟩
      have hρfw_meas : AEStronglyMeasurable (fun τ ↦ ρ (fun j ↦ f (w τ j))) ν :=
        aestronglyMeasurable_rho_comp_Ioi ρ hw_meas (le_max_right M 1) hw_pos hf_cont
      have hfw_bdd : ∀ᵐ τ ∂ν, ∀ j, f δ ≤ f (w τ j) ∧ f (w τ j) ≤ f M :=
        hw_bdd.mono fun τ hτ j ↦ ⟨hf_mono hδ (hδ.trans_le (hτ j).1) (hτ j).1,
          hf_mono (hδ.trans_le (hτ j).1) hM_pos (hτ j).2⟩
      have hρfw_bdd : ∀ᵐ τ ∂ν, f δ * ρ e ≤ ρ (fun j ↦ f (w τ j)) ∧
          ρ (fun j ↦ f (w τ j)) ≤ f M * ρ e := hfw_bdd.mono fun τ hτ ↦ by
        refine ⟨?_, symmetricGauge_le_const_mul_ones hρ (hf_pos M hM_pos).le fun j ↦
          ⟨(hf_pos δ hδ).le.trans (hτ j).1, (hτ j).2⟩⟩
        have habs : |(f δ • e)| ≤ |fun j ↦ f (w τ j)| := fun j ↦ by
          simp only [Pi.abs_apply, Pi.smul_apply, smul_eq_mul, e, mul_one,
            abs_of_pos (hf_pos δ hδ), abs_of_pos ((hf_pos δ hδ).trans_le (hτ j).1), (hτ j).1]
        have hlo := hρ.apply_le_of_abs_le habs
        rwa [map_smul_eq_mul ρ, Real.norm_eq_abs, abs_of_pos (hf_pos δ hδ)] at hlo
      have hof := expIntegralLog_of_pos_bdd (M := f M * ρ e) ν hρfw_meas
        (mul_pos (hf_pos δ hδ) hρe_pos) hρfw_bdd
      refine ⟨hof.1, Eventually.of_forall fun τ ↦ apply_nonneg ρ _, ?_⟩
      let y : Fin r → ℝ := fun j ↦ expIntegralLog ν (fun τ ↦ w τ j)
      have hy_eq : ∀ j, y j = Real.exp (∫ τ, Real.log (w τ j) ∂ν) ∧
          Integrable (fun τ ↦ Real.log (w τ j)) ν := fun j ↦
        (expIntegralLog_of_pos_bdd (M := M) ν (hw_meas j) hδ
          (hw_bdd.mono fun τ hτ ↦ hτ j)).symm
      have hy_pos : ∀ j, 0 < y j := fun j ↦ by rw [(hy_eq j).1]; exact Real.exp_pos _
      have hlog_sub : TauCeti.WeaklySubmajorizedBy (Real.log ∘ x) (Real.log ∘ y) :=
        (isLogMajorizedBy_iff_weaklySubmajorizedBy_log hmaj.antitone_left hmaj.antitone_right
          hx_pos hy_pos).mp hmaj
      let φ : ℝ → ℝ := fun u ↦ Real.log (f (Real.exp u))
      have hφ_mono : MonotoneOn φ Set.univ :=
        (mono_comp_exp_of_pos hf_pos hf_mono).monotoneOn Set.univ
      have hφ_sub : TauCeti.WeaklySubmajorizedBy (φ ∘ (Real.log ∘ x)) (φ ∘ (Real.log ∘ y)) :=
        weaklySubmajorizedBy_comp_convex_monotone hlog_sub hf_conv hφ_mono
          (fun _ ↦ Set.mem_univ _) (fun _ ↦ Set.mem_univ _)
      have hexp_sub : TauCeti.WeaklySubmajorizedBy (fun j ↦ f (x j)) (fun j ↦ f (y j)) := by
        have h1 := weaklySubmajorizedBy_comp_convex_monotone hφ_sub convexOn_exp
          (Real.exp_monotone.monotoneOn Set.univ) (fun _ ↦ Set.mem_univ _)
          (fun _ ↦ Set.mem_univ _)
        convert h1 using 1 <;> ext j <;>
          simp only [comp_apply, φ, Real.exp_log (hx_pos j), Real.exp_log (hy_pos j),
            Real.exp_log (hf_pos _ (hx_pos j)), Real.exp_log (hf_pos _ (hy_pos j))]
      have hfw_meas : ∀ j, AEStronglyMeasurable (fun τ ↦ f (w τ j)) ν := fun j ↦
        aestronglyMeasurable_comp_Ioi (hw_meas j) (le_max_right M 1)
          (hw_pos.mono fun τ hτ ↦ hτ j) hf_cont
      have hfw_exp : ∀ j, expIntegralLog ν (fun τ ↦ f (w τ j)) =
          Real.exp (∫ τ, Real.log (f (w τ j)) ∂ν) ∧
          Integrable (fun τ ↦ Real.log (f (w τ j))) ν := fun j ↦
        (expIntegralLog_of_pos_bdd (M := f M) ν (hfw_meas j) (hf_pos δ hδ)
          (hfw_bdd.mono fun τ hτ ↦ hτ j)).symm
      have hjensen : ∀ j, f (y j) ≤ expIntegralLog ν (fun τ ↦ f (w τ j)) := fun j ↦ by
        have hφ_int' : Integrable (fun τ ↦ φ (Real.log (w τ j))) ν :=
          (hfw_exp j).2.congr (hw_bdd.mono fun τ hτ ↦ by
            simp only [φ, Real.exp_log (hδ.trans_le (hτ j).1)])
        have hj := hf_conv.map_integral_le (hf_conv.continuousOn isOpen_univ)
          isClosed_univ (Eventually.of_forall fun _ ↦ Set.mem_univ _) (hy_eq j).2 hφ_int'
        have hlog_y : Real.log (y j) = ∫ τ, Real.log (w τ j) ∂ν := by
          rw [(hy_eq j).1, Real.log_exp]
        have heq_int : ∫ τ, φ (Real.log (w τ j)) ∂ν = ∫ τ, Real.log (f (w τ j)) ∂ν :=
          integral_congr_ae (hw_bdd.mono fun τ hτ ↦ by
            simp only [φ, Real.exp_log (hδ.trans_le (hτ j).1)])
        rw [← Real.exp_log (hf_pos _ (hy_pos j)), (hfw_exp j).1, Real.exp_le_exp]
        rw [← hlog_y, Real.exp_log (hy_pos j)] at hj
        exact hj.trans_eq heq_int
      have hsub_final : TauCeti.WeaklySubmajorizedBy (fun j ↦ f (x j))
          (fun j ↦ expIntegralLog ν (fun τ ↦ f (w τ j))) :=
        hexp_sub.trans (TauCeti.WeaklySubmajorizedBy.of_le hjensen)
      have hstep1 := symmetricGauge_le_of_weaklySubmajorizedBy hρ (fun j ↦ (hf_pos _ (hx_pos j)).le)
        hsub_final
      have hstep2 := expIntegralLog_symmetricGauge_le ν hρ hfw_meas (hf_pos δ hδ) hfw_bdd
      exact hstep1.trans hstep2

/-- Vector-level convex-exponential weak log-majorization inequality for uniformly lower-bounded
positive measurable tuples (`\label{thm:weak int average thm 7}`, `(1) ⟹ (3)` with explicit
monotonicity). -/
theorem weakLogMaj_vector_rho_add_le_of_pos_bdd {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {r : ℕ} {ρ : Seminorm ℝ (Fin r → ℝ)} (hρ : ρ.IsSymmetricGauge)
    {x : Fin r → ℝ} (hx_pos : ∀ j, 0 < x j)
    {w : Ω → Fin r → ℝ} (hw_meas : ∀ j, AEStronglyMeasurable (fun τ ↦ w τ j) ν)
    {δ M : ℝ} (hδ : 0 < δ) (hw_bdd : ∀ᵐ τ ∂ν, ∀ j, δ ≤ w τ j ∧ w τ j ≤ M)
    (hmaj : TauCeti.IsLogMajorizedBy x (fun j ↦ expIntegralLog ν (fun τ ↦ w τ j)))
    {g : ℝ → ℝ} (hg_nn : ∀ t > 0, 0 ≤ g t) (hg_mono : MonotoneOn g (Set.Ioi 0))
    (hg_conv : ConvexOn ℝ Set.univ (fun u ↦ g (Real.exp u))) :
    Integrable (fun τ ↦ ρ (fun j ↦ g (w τ j))) ν ∧
      ρ (fun j ↦ g (x j)) ≤ ∫ τ, ρ (fun j ↦ g (w τ j)) ∂ν := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have h0 : ∀ v : Fin 0 → ℝ, ρ v = 0 := fun v ↦ by rw [Subsingleton.elim v 0, map_zero]
    simp [h0]
  · obtain ⟨τ₀, hτ₀⟩ := hw_bdd.exists
    have hδM : δ ≤ M := (hτ₀ ⟨0, hr⟩).1.trans (hτ₀ ⟨0, hr⟩).2
    let y : Fin r → ℝ := fun j ↦ expIntegralLog ν (fun τ ↦ w τ j)
    have hy_eq : ∀ j, y j = Real.exp (∫ τ, Real.log (w τ j) ∂ν) := fun j ↦
      (expIntegralLog_of_pos_bdd (M := M) ν (hw_meas j) hδ (hw_bdd.mono fun τ hτ ↦ hτ j)).2
    have hy_pos : ∀ j, 0 < y j := fun j ↦ by rw [hy_eq j]; exact Real.exp_pos _
    have hlog_sub : TauCeti.WeaklySubmajorizedBy (Real.log ∘ x) (Real.log ∘ y) :=
      (isLogMajorizedBy_iff_weaklySubmajorizedBy_log hmaj.antitone_left hmaj.antitone_right
        hx_pos hy_pos).mp hmaj
    let ψ : ℝ → ℝ := fun u ↦ g (Real.exp u)
    have hψ_nn : ∀ u, 0 ≤ ψ u := fun u ↦ hg_nn _ (Real.exp_pos u)
    have hψ_sub : TauCeti.WeaklySubmajorizedBy (ψ ∘ (Real.log ∘ x))
        (fun j ↦ ψ (∫ τ, Real.log (w τ j) ∂ν)) := by
      have h := weaklySubmajorizedBy_comp_convex_monotone hlog_sub hg_conv
        ((mono_comp_exp_of_Ioi hg_mono).monotoneOn Set.univ)
        (fun _ ↦ Set.mem_univ _) (fun _ ↦ Set.mem_univ _)
      convert h using 1
      ext j; simp only [comp_apply, ψ, hy_eq, Real.log_exp]
    have hw_log_meas : ∀ j, AEStronglyMeasurable (fun τ ↦ Real.log (w τ j)) ν := fun j ↦
      (Real.measurable_log.comp_aemeasurable (hw_meas j).aemeasurable).aestronglyMeasurable
    have hw_log_bdd : ∀ᵐ τ ∂ν, ∀ j, Real.log (w τ j) ∈ Set.Icc (Real.log δ) (Real.log M) :=
      hw_bdd.mono fun τ hτ j ↦
        ⟨Real.log_le_log hδ (hτ j).1, Real.log_le_log (hδ.trans_le (hτ j).1) (hτ j).2⟩
    have hbridge := vector_integral_submajorized_bridge ν hρ hw_log_meas
      (Real.log_le_log hδ hδM) hw_log_bdd hg_conv hψ_nn hψ_sub
    have heq_ae : (fun τ ↦ ρ (fun j ↦ ψ (Real.log (w τ j)))) =ᵐ[ν]
        fun τ ↦ ρ (fun j ↦ g (w τ j)) :=
      hw_bdd.mono fun τ hτ ↦ congrArg ρ (funext fun j ↦ by
        simp only [ψ, Real.exp_log (hδ.trans_le (hτ j).1)])
    have hlhs : ρ (ψ ∘ (Real.log ∘ x)) = ρ (fun j ↦ g (x j)) :=
      congrArg ρ (funext fun j ↦ by simp only [comp_apply, ψ, Real.exp_log (hx_pos j)])
    exact ⟨hbridge.1.congr heq_ae,
      by rw [← hlhs, ← integral_congr_ae heq_ae]; exact hbridge.2⟩

/-- Forward implication `(1) ⟹ (2)` of Theorem 7 for
TPD `C` and uniformly lower-bounded positive `D_τ`, with explicit `MonotoneOn f (Set.Ioi 0)`. -/
theorem weakLogMajorized_integral_tUINorm_le_of_pos_bdd {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsTPD C)
    {D : Ω → Tensor3D (Fin m) (Fin m) p 𝕜} (hD : ∀ τ, IsTPSD (D τ))
    (hD_meas : AEStronglyMeasurable (fun τ ↦ tSingVec (D τ)) ν)
    (hD_bdd : ∃ δ M : ℝ, 0 < δ ∧
      ∀ᵐ τ ∂ν, ∀ j : Fin (p * m), δ ≤ tSingVec (D τ) j ∧ tSingVec (D τ) j ≤ M)
    (hmaj : TauCeti.IsLogMajorizedBy (tSingVec C)
      (fun j ↦ expIntegralLog ν (fun τ ↦ tSingVec (D τ) j)))
    {ρ : Seminorm ℝ (Fin (p * m) → ℝ)} (hρ : ρ.IsSymmetricGauge)
    {f : ℝ → ℝ} (hf_pos : ∀ t > 0, 0 < f t) (hf_mono : MonotoneOn f (Set.Ioi 0))
    (hf_conv : ConvexOn ℝ Set.univ (fun u ↦ Real.log (f (Real.exp u)))) :
    Integrable (fun τ ↦ Real.log (tUINorm ρ (tCfc f (D τ)))) ν ∧
      (∀ᵐ τ ∂ν, 0 ≤ tUINorm ρ (tCfc f (D τ))) ∧
      tUINorm ρ (tCfc f C) ≤ expIntegralLog ν (fun τ ↦ tUINorm ρ (tCfc f (D τ))) := by
  obtain ⟨δ, M, hδ, hw_bdd⟩ := hD_bdd
  have hvec := weakLogMaj_vector_rho_le_of_pos_bdd ν hρ
    ((isTPD_iff_tSingVec_pos hC.isTPSD).mp hC)
    (fun j ↦ (continuous_apply j).comp_aestronglyMeasurable hD_meas) hδ hw_bdd hmaj
    hf_pos hf_mono hf_conv
  simp_rw [fun τ ↦ tUINorm_tCfc_of_isTPSD hρ f (hD τ), tUINorm_tCfc_of_isTPSD hρ f hC.isTPSD]
  exact hvec

/-- Forward implication `(1) ⟹ (3)` of Theorem 7 for
TPD `C` and uniformly lower-bounded positive `D_τ`, with explicit `MonotoneOn g (Set.Ioi 0)`. -/
theorem weakLogMajorized_integral_tUINorm_add_le_of_pos_bdd {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsTPD C)
    {D : Ω → Tensor3D (Fin m) (Fin m) p 𝕜} (hD : ∀ τ, IsTPSD (D τ))
    (hD_meas : AEStronglyMeasurable (fun τ ↦ tSingVec (D τ)) ν)
    (hD_bdd : ∃ δ M : ℝ, 0 < δ ∧
      ∀ᵐ τ ∂ν, ∀ j : Fin (p * m), δ ≤ tSingVec (D τ) j ∧ tSingVec (D τ) j ≤ M)
    (hmaj : TauCeti.IsLogMajorizedBy (tSingVec C)
      (fun j ↦ expIntegralLog ν (fun τ ↦ tSingVec (D τ) j)))
    {ρ : Seminorm ℝ (Fin (p * m) → ℝ)} (hρ : ρ.IsSymmetricGauge)
    {g : ℝ → ℝ} (hg_nn : ∀ t > 0, 0 ≤ g t) (hg_mono : MonotoneOn g (Set.Ioi 0))
    (hg_conv : ConvexOn ℝ Set.univ (fun u ↦ g (Real.exp u))) :
    Integrable (fun τ ↦ tUINorm ρ (tCfc g (D τ))) ν ∧
      tUINorm ρ (tCfc g C) ≤ ∫ τ, tUINorm ρ (tCfc g (D τ)) ∂ν := by
  obtain ⟨δ, M, hδ, hw_bdd⟩ := hD_bdd
  have hvec := weakLogMaj_vector_rho_add_le_of_pos_bdd ν hρ
    ((isTPD_iff_tSingVec_pos hC.isTPSD).mp hC)
    (fun j ↦ (continuous_apply j).comp_aestronglyMeasurable hD_meas) hδ hw_bdd hmaj
    hg_nn hg_mono hg_conv
  simp_rw [fun τ ↦ tUINorm_tCfc_of_isTPSD hρ g (hD τ), tUINorm_tCfc_of_isTPSD hρ g hC.isTPSD]
  exact hvec

end PositiveBounded

/-! ### 3. Full TPSD Forward Implications (`[0, ∞)`) -/

section FullTPSD

/-- Forward implication `(1) ⟹ (2)` of Theorem 7 for
arbitrary TPSD tensors `C, D_τ`, where continuity on `[0, ∞)` and `log`-convexity in `log x`
automatically supply nonnegativity and monotonicity on `[0, ∞)`. -/
theorem weakLogMajorized_integral_tUINorm_le {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsTPSD C)
    {D : Ω → Tensor3D (Fin m) (Fin m) p 𝕜} (hD : ∀ τ, IsTPSD (D τ))
    (hD_meas : AEStronglyMeasurable (fun τ ↦ tSingVec (D τ)) ν)
    (hD_bdd : ∃ M : ℝ, ∀ᵐ τ ∂ν, tOpNorm (D τ) ≤ M)
    (hmaj : TauCeti.IsLogMajorizedBy (tSingVec C)
      (fun j ↦ expIntegralLog ν (fun τ ↦ tSingVec (D τ) j)))
    {ρ : Seminorm ℝ (Fin (p * m) → ℝ)} (hρ : ρ.IsSymmetricGauge)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Ici 0)) (hf_pos : ∀ x > 0, 0 < f x)
    (hf_conv : ConvexOn ℝ Set.univ (fun u ↦ Real.log (f (Real.exp u)))) :
    tUINorm ρ (tCfc f C) ≤ expIntegralLog ν (fun τ ↦ tUINorm ρ (tCfc f (D τ))) := by
  obtain ⟨hf_nn, hf_mono⟩ :=
    continuousOn_Ici_nonneg_and_monotone_of_log_convex hf_cont hf_pos hf_conv
  obtain ⟨hw_meas, M, hM_nn, hw_bdd⟩ := tSingVec_bdd_nonneg ν hD_meas hD_bdd
  let δSeq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hδ_pos : ∀ n, 0 < δSeq n := fun n ↦ by positivity
  have hδ_le_one : ∀ n, δSeq n ≤ 1 := fun n ↦
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  have hδ_lim : Tendsto δSeq atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hshift : ∀ n : ℕ, ∃ ε ∈ Set.Ioc 0 (δSeq n),
      ∀ k : ℕ, (∏ j : Fin (p * m) with j.val < k, (tSingVec C j + ε)) ≤
        ∏ j : Fin (p * m) with j.val < k,
          Real.exp (∫ τ, Real.log (tSingVec (D τ) j + δSeq n) ∂ν) :=
    fun n ↦ exists_pos_shift_isLogMajorizedBy ν hw_meas hw_bdd hmaj.prod_le (hδ_pos n)
  let εSeq : ℕ → ℝ := fun n ↦ (hshift n).choose
  have hε_spec : ∀ n, εSeq n ∈ Set.Ioc 0 (δSeq n) ∧
      ∀ k : ℕ, (∏ j : Fin (p * m) with j.val < k, (tSingVec C j + εSeq n)) ≤
        ∏ j : Fin (p * m) with j.val < k,
          Real.exp (∫ τ, Real.log (tSingVec (D τ) j + δSeq n) ∂ν) :=
    fun n ↦ (hshift n).choose_spec
  have hstep : ∀ n : ℕ,
      ρ (fun j ↦ f (tSingVec C j + εSeq n)) ≤
        expIntegralLog ν (fun τ ↦ ρ (fun j ↦ f (tSingVec (D τ) j + δSeq n))) := fun n ↦ by
    have hεn := (hε_spec n).1
    have hplus_eq : ∀ j, expIntegralLog ν (fun τ ↦ tSingVec (D τ) j + δSeq n) =
        Real.exp (∫ τ, Real.log (tSingVec (D τ) j + δSeq n) ∂ν) := fun j ↦
      (expIntegralLog_of_pos_bdd (M := M + δSeq n) ν ((hw_meas j).add_const (δSeq n)) (hδ_pos n)
        (hw_bdd.mono fun τ hτ ↦ ⟨by linarith [(hτ j).1], by linarith [(hτ j).2]⟩)).2
    have hmaj_n : TauCeti.IsLogMajorizedBy (fun j ↦ tSingVec C j + εSeq n)
        (fun j ↦ expIntegralLog ν (fun τ ↦ tSingVec (D τ) j + δSeq n)) := by
      refine TauCeti.isLogMajorizedBy_iff.mpr ⟨fun _ _ h ↦ by linarith [tSingVec_antitone C h],
        antitone_expIntegralLog_vec ν (M := M + δSeq n)
          (fun τ _ _ h ↦ by linarith [tSingVec_antitone (D τ) h])
          (fun j ↦ (hw_meas j).add_const _)
          (hw_bdd.mono fun τ hτ j ↦ ⟨by linarith [(hτ j).1, hδ_pos n],
            by linarith [(hτ j).2]⟩),
        fun j ↦ show 0 ≤ tSingVec C j + εSeq n by linarith [tSingVec_nonneg C j, hεn.1],
        fun j ↦ expIntegralLog_nonneg ν _, fun k ↦ ?_⟩
      simpa only [hplus_eq] using (hε_spec n).2 k
    exact (weakLogMaj_vector_rho_le_of_pos_bdd ν hρ
      (fun j ↦ by linarith [tSingVec_nonneg C j, hεn.1])
      (fun j ↦ (hw_meas j).add_const _) (hδ_pos n) (M := M + δSeq n)
      (hw_bdd.mono fun τ hτ j ↦ ⟨by linarith [(hτ j).1], by linarith [(hτ j).2]⟩)
      hmaj_n hf_pos (hf_mono.mono Set.Ioi_subset_Ici_self) hf_conv).2.2
  let e : Fin (p * m) → ℝ := fun _ ↦ 1
  let B : ℝ := f (M + 1) * ρ e
  have hM1_nn : (0 : ℝ) ≤ M + 1 := by linarith
  have hB_nn : 0 ≤ B := mul_nonneg (hf_nn (M + 1) hM1_nn) (apply_nonneg ρ e)
  have hh_meas : AEStronglyMeasurable (fun τ ↦ ρ (fun j ↦ f (tSingVec (D τ) j))) ν :=
    aestronglyMeasurable_rho_comp_Ici ρ hw_meas (hw_bdd.mono fun τ hτ j ↦ (hτ j).1) hf_cont
  have hn_meas : ∀ n,
      AEStronglyMeasurable (fun τ ↦ ρ (fun j ↦ f (tSingVec (D τ) j + δSeq n))) ν := fun n ↦
    aestronglyMeasurable_rho_comp_Ici ρ (fun j ↦ (hw_meas j).add_const _)
      (hw_bdd.mono fun τ hτ j ↦ by linarith [(hτ j).1, hδ_pos n]) hf_cont
  have hh_bdd : ∀ᵐ τ ∂ν, 0 ≤ ρ (fun j ↦ f (tSingVec (D τ) j)) ∧
      ρ (fun j ↦ f (tSingVec (D τ) j)) ≤ B :=
    hw_bdd.mono fun τ hτ ↦ ⟨apply_nonneg ρ _,
      symmetricGauge_le_const_mul_ones hρ (hf_nn (M + 1) hM1_nn) fun j ↦
        ⟨hf_nn _ (hτ j).1, hf_mono (hτ j).1 hM1_nn (by linarith [(hτ j).2])⟩⟩
  have hn_bdd : ∀ n, ∀ᵐ τ ∂ν, 0 ≤ ρ (fun j ↦ f (tSingVec (D τ) j + δSeq n)) ∧
      ρ (fun j ↦ f (tSingVec (D τ) j + δSeq n)) ≤ B := fun n ↦
    hw_bdd.mono fun τ hτ ↦ ⟨apply_nonneg ρ _,
      symmetricGauge_le_const_mul_ones hρ (hf_nn (M + 1) hM1_nn) fun j ↦
        ⟨hf_nn _ (by linarith [(hτ j).1, hδ_pos n]),
          hf_mono (Set.mem_Ici.mpr (by linarith [(hτ j).1, hδ_pos n]))
            (Set.mem_Ici.mpr hM1_nn) (by linarith [(hτ j).2, hδ_le_one n])⟩⟩
  have h_lim : ∀ᵐ τ ∂ν,
      Tendsto (fun n ↦ ρ (fun j ↦ f (tSingVec (D τ) j + δSeq n))) atTop
        (𝓝 (ρ (fun j ↦ f (tSingVec (D τ) j)))) :=
    hw_bdd.mono fun τ hτ ↦ (continuous_seminorm_fin ρ).continuousAt.tendsto.comp <|
      tendsto_pi_nhds.mpr fun j ↦ by
        have ht : Tendsto (fun n ↦ tSingVec (D τ) j + δSeq n) atTop
            (𝓝[Set.Ici 0] (tSingVec (D τ) j)) :=
          tendsto_nhdsWithin_iff.mpr ⟨by simpa using tendsto_const_nhds.add hδ_lim,
            Eventually.of_forall fun n ↦ Set.mem_Ici.mpr (by linarith [(hτ j).1, hδ_pos n])⟩
        exact (hf_cont _ (hτ j).1).tendsto.comp ht
  have hε_lim : Tendsto εSeq atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ_lim
      (fun n ↦ (hε_spec n).1.1.le) (fun n ↦ (hε_spec n).1.2)
  have hL_lim : Tendsto (fun n ↦ ρ (fun j ↦ f (tSingVec C j + εSeq n))) atTop
      (𝓝 (ρ (fun j ↦ f (tSingVec C j)))) :=
    (continuous_seminorm_fin ρ).continuousAt.tendsto.comp <| tendsto_pi_nhds.mpr fun j ↦ by
      have ht : Tendsto (fun n ↦ tSingVec C j + εSeq n) atTop (𝓝[Set.Ici 0] (tSingVec C j)) :=
        tendsto_nhdsWithin_iff.mpr ⟨by simpa using tendsto_const_nhds.add hε_lim,
          Eventually.of_forall fun n ↦
            Set.mem_Ici.mpr (by linarith [tSingVec_nonneg C j, (hε_spec n).1.1])⟩
      exact (hf_cont _ (tSingVec_nonneg C j)).tendsto.comp ht
  simp_rw [fun τ ↦ tUINorm_tCfc_of_isTPSD hρ f (hD τ), tUINorm_tCfc_of_isTPSD hρ f hC]
  exact le_expIntegralLog_of_tendsto ν hh_meas hn_meas hB_nn hh_bdd hn_bdd h_lim hL_lim hstep

/-- Forward implication `(1) ⟹ (3)` of Theorem 7 for
arbitrary TPSD tensors `C, D_τ`, where continuity on `[0, ∞)` and convexity in `log x`
automatically supply nonnegativity and monotonicity on `[0, ∞)`. -/
theorem weakLogMajorized_integral_tUINorm_add_le {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsTPSD C)
    {D : Ω → Tensor3D (Fin m) (Fin m) p 𝕜} (hD : ∀ τ, IsTPSD (D τ))
    (hD_meas : AEStronglyMeasurable (fun τ ↦ tSingVec (D τ)) ν)
    (hD_bdd : ∃ M : ℝ, ∀ᵐ τ ∂ν, tOpNorm (D τ) ≤ M)
    (hmaj : TauCeti.IsLogMajorizedBy (tSingVec C)
      (fun j ↦ expIntegralLog ν (fun τ ↦ tSingVec (D τ) j)))
    {ρ : Seminorm ℝ (Fin (p * m) → ℝ)} (hρ : ρ.IsSymmetricGauge)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Set.Ici 0)) (hg_nn : ∀ x > 0, 0 ≤ g x)
    (hg_conv : ConvexOn ℝ Set.univ (fun u ↦ g (Real.exp u))) :
    Integrable (fun τ ↦ tUINorm ρ (tCfc g (D τ))) ν ∧
      tUINorm ρ (tCfc g C) ≤ ∫ τ, tUINorm ρ (tCfc g (D τ)) ∂ν := by
  obtain ⟨hg_nn', hg_mono⟩ :=
    continuousOn_Ici_nonneg_and_monotone_of_convex hg_cont hg_nn hg_conv
  obtain ⟨hw_meas, M, hM_nn, hw_bdd⟩ := tSingVec_bdd_nonneg ν hD_meas hD_bdd
  let e : Fin (p * m) → ℝ := fun _ ↦ 1
  let B : ℝ := g (M + 1) * ρ e
  have hM1_nn : (0 : ℝ) ≤ M + 1 := by linarith
  have hh_meas : AEStronglyMeasurable (fun τ ↦ ρ (fun j ↦ g (tSingVec (D τ) j))) ν :=
    aestronglyMeasurable_rho_comp_Ici ρ hw_meas (hw_bdd.mono fun τ hτ j ↦ (hτ j).1) hg_cont
  have hh_int : Integrable (fun τ ↦ ρ (fun j ↦ g (tSingVec (D τ) j))) ν :=
    Integrable.of_bound hh_meas B (hw_bdd.mono fun τ hτ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (apply_nonneg ρ _)]
      exact symmetricGauge_le_const_mul_ones hρ (hg_nn' (M + 1) hM1_nn) fun j ↦
        ⟨hg_nn' _ (hτ j).1, hg_mono (hτ j).1 hM1_nn (by linarith [(hτ j).2])⟩)
  let δSeq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hδ_pos : ∀ n, 0 < δSeq n := fun n ↦ by positivity
  have hδ_le_one : ∀ n, δSeq n ≤ 1 := fun n ↦
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  have hδ_lim : Tendsto δSeq atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hshift : ∀ n : ℕ, ∃ ε ∈ Set.Ioc 0 (δSeq n),
      ∀ k : ℕ, (∏ j : Fin (p * m) with j.val < k, (tSingVec C j + ε)) ≤
        ∏ j : Fin (p * m) with j.val < k,
          Real.exp (∫ τ, Real.log (tSingVec (D τ) j + δSeq n) ∂ν) :=
    fun n ↦ exists_pos_shift_isLogMajorizedBy ν hw_meas hw_bdd hmaj.prod_le (hδ_pos n)
  let εSeq : ℕ → ℝ := fun n ↦ (hshift n).choose
  have hε_spec : ∀ n, εSeq n ∈ Set.Ioc 0 (δSeq n) ∧
      ∀ k : ℕ, (∏ j : Fin (p * m) with j.val < k, (tSingVec C j + εSeq n)) ≤
        ∏ j : Fin (p * m) with j.val < k,
          Real.exp (∫ τ, Real.log (tSingVec (D τ) j + δSeq n) ∂ν) :=
    fun n ↦ (hshift n).choose_spec
  have hstep : ∀ n : ℕ,
      ρ (fun j ↦ g (tSingVec C j + εSeq n)) ≤
        ∫ τ, ρ (fun j ↦ g (tSingVec (D τ) j + δSeq n)) ∂ν := fun n ↦ by
    have hεn := (hε_spec n).1
    have hplus_eq : ∀ j, expIntegralLog ν (fun τ ↦ tSingVec (D τ) j + δSeq n) =
        Real.exp (∫ τ, Real.log (tSingVec (D τ) j + δSeq n) ∂ν) := fun j ↦
      (expIntegralLog_of_pos_bdd (M := M + δSeq n) ν ((hw_meas j).add_const (δSeq n)) (hδ_pos n)
        (hw_bdd.mono fun τ hτ ↦ ⟨by linarith [(hτ j).1], by linarith [(hτ j).2]⟩)).2
    have hmaj_n : TauCeti.IsLogMajorizedBy (fun j ↦ tSingVec C j + εSeq n)
        (fun j ↦ expIntegralLog ν (fun τ ↦ tSingVec (D τ) j + δSeq n)) := by
      refine TauCeti.isLogMajorizedBy_iff.mpr ⟨fun _ _ h ↦ by linarith [tSingVec_antitone C h],
        antitone_expIntegralLog_vec ν (M := M + δSeq n)
          (fun τ _ _ h ↦ by linarith [tSingVec_antitone (D τ) h])
          (fun j ↦ (hw_meas j).add_const _)
          (hw_bdd.mono fun τ hτ j ↦ ⟨by linarith [(hτ j).1, hδ_pos n],
            by linarith [(hτ j).2]⟩),
        fun j ↦ show 0 ≤ tSingVec C j + εSeq n by linarith [tSingVec_nonneg C j, hεn.1],
        fun j ↦ expIntegralLog_nonneg ν _, fun k ↦ ?_⟩
      simpa only [hplus_eq] using (hε_spec n).2 k
    exact (weakLogMaj_vector_rho_add_le_of_pos_bdd ν hρ
      (fun j ↦ by linarith [tSingVec_nonneg C j, hεn.1])
      (fun j ↦ (hw_meas j).add_const _) (hδ_pos n) (M := M + δSeq n)
      (hw_bdd.mono fun τ hτ j ↦ ⟨by linarith [(hτ j).1], by linarith [(hτ j).2]⟩)
      hmaj_n (fun t ht ↦ hg_nn' t ht.le) (hg_mono.mono Set.Ioi_subset_Ici_self) hg_conv).2
  have hn_meas : ∀ n,
      AEStronglyMeasurable (fun τ ↦ ρ (fun j ↦ g (tSingVec (D τ) j + δSeq n))) ν := fun n ↦
    aestronglyMeasurable_rho_comp_Ici ρ (fun j ↦ (hw_meas j).add_const _)
      (hw_bdd.mono fun τ hτ j ↦ by linarith [(hτ j).1, hδ_pos n]) hg_cont
  have hn_bound : ∀ n, ∀ᵐ τ ∂ν, ‖ρ (fun j ↦ g (tSingVec (D τ) j + δSeq n))‖ ≤ B := fun n ↦
    hw_bdd.mono fun τ hτ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (apply_nonneg ρ _)]
      exact symmetricGauge_le_const_mul_ones hρ (hg_nn' (M + 1) hM1_nn) fun j ↦
        ⟨hg_nn' _ (by linarith [(hτ j).1, hδ_pos n]),
          hg_mono (Set.mem_Ici.mpr (by linarith [(hτ j).1, hδ_pos n]))
            (Set.mem_Ici.mpr hM1_nn) (by linarith [(hτ j).2, hδ_le_one n])⟩
  have h_lim : ∀ᵐ τ ∂ν,
      Tendsto (fun n ↦ ρ (fun j ↦ g (tSingVec (D τ) j + δSeq n))) atTop
        (𝓝 (ρ (fun j ↦ g (tSingVec (D τ) j)))) :=
    hw_bdd.mono fun τ hτ ↦ (continuous_seminorm_fin ρ).continuousAt.tendsto.comp <|
      tendsto_pi_nhds.mpr fun j ↦ by
        have ht : Tendsto (fun n ↦ tSingVec (D τ) j + δSeq n) atTop
            (𝓝[Set.Ici 0] (tSingVec (D τ) j)) :=
          tendsto_nhdsWithin_iff.mpr ⟨by simpa using tendsto_const_nhds.add hδ_lim,
            Eventually.of_forall fun n ↦ Set.mem_Ici.mpr (by linarith [(hτ j).1, hδ_pos n])⟩
        exact (hg_cont _ (hτ j).1).tendsto.comp ht
  have hint_lim : Tendsto (fun n ↦ ∫ τ, ρ (fun j ↦ g (tSingVec (D τ) j + δSeq n)) ∂ν) atTop
      (𝓝 (∫ τ, ρ (fun j ↦ g (tSingVec (D τ) j)) ∂ν)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ B) hn_meas (integrable_const B)
      hn_bound h_lim
  have hε_lim : Tendsto εSeq atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ_lim
      (fun n ↦ (hε_spec n).1.1.le) (fun n ↦ (hε_spec n).1.2)
  have hL_lim : Tendsto (fun n ↦ ρ (fun j ↦ g (tSingVec C j + εSeq n))) atTop
      (𝓝 (ρ (fun j ↦ g (tSingVec C j)))) :=
    (continuous_seminorm_fin ρ).continuousAt.tendsto.comp <| tendsto_pi_nhds.mpr fun j ↦ by
      have ht : Tendsto (fun n ↦ tSingVec C j + εSeq n) atTop (𝓝[Set.Ici 0] (tSingVec C j)) :=
        tendsto_nhdsWithin_iff.mpr ⟨by simpa using tendsto_const_nhds.add hε_lim,
          Eventually.of_forall fun n ↦
            Set.mem_Ici.mpr (by linarith [tSingVec_nonneg C j, (hε_spec n).1.1])⟩
      exact (hg_cont _ (tSingVec_nonneg C j)).tendsto.comp ht
  simp_rw [fun τ ↦ tUINorm_tCfc_of_isTPSD hρ g (hD τ), tUINorm_tCfc_of_isTPSD hρ g hC]
  exact ⟨hh_int, le_of_tendsto_of_tendsto hL_lim hint_lim (Eventually.of_forall hstep)⟩

end FullTPSD

end Papers.arxiv_2109_10880
