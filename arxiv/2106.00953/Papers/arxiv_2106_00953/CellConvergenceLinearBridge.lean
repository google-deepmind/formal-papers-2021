module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongjian Wang, Jack Xin, Zhiwen Zhang,
   "Convergence analysis of a Lagrangian numerical scheme in computing effective diffusivity of
   3D time-dependent flows", arXiv:2106.00953 (v1), https://arxiv.org/abs/2106.00953. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00953.CellConvergenceZeroMeanOps

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.ContDiff.FaaDiBruno

/-!
# Linear-Bridge Girsanov Shift and Action Derivative Bounds

Constructs the linear-interpolation Girsanov bridge `bridgeShift` around any basepoint `q₀ : STVec`,
proves predictability, smoothness, uniform-in-`(N, q₀)` derivative bounds of order `O(1 / √N)` for
`bridgeShift`, Gaussian polynomial-exponential integrability, and the $L^p$ derivative bound
`norm_iteratedFDeriv_bridgeAction_bound` for the Radon–Nikodym weight `exp (-S z ξ)`.

## Main declarations

* `Papers.«arxiv-2106.00953».bridgeRefPath`, `Papers.«arxiv-2106.00953».bridgeShift`
* `Papers.«arxiv-2106.00953».schemePath2DFrom_bridgeShift`
* `Papers.«arxiv-2106.00953».norm_iteratedFDeriv_bridgeShift_le`
* `Papers.«arxiv-2106.00953».norm_iteratedFDeriv_bridgeAction_bound`

## Source correspondence

* Supporting linear-bridge Bismut–Elworthy–Li derivative machinery for Section 4.3
  (`thm:disc-to-cont`) of `TDFlows-JSCV6.tex` (`arXiv:2106.00953v1`).

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ContDiff ENNReal NNReal Real Topology

namespace Papers.arxiv_2106_00953

section LinearBridgeGirsanov

/-- Reference discrete trajectory starting from `q₀ : STVec` driven by noise `ξ`. -/
def bridgeRefPath (v : VelocityField 2) (σ : ℝ) (N : ℕ) (q₀ : STVec)
    (k : ℕ) (ξ : Fin N → Fin 2 → ℝ) : Fin 2 → ℝ :=
  schemePath2DFrom v σ (1 / (N : ℝ)) q₀.1 (extendFin N ξ) q₀.2 k

lemma measurable_bridgeRefPath (v : VelocityField 2) (σ : ℝ) (N : ℕ) (q₀ : STVec)
    (k : ℕ) :
    Measurable (bridgeRefPath v σ N q₀ k) :=
  (measurable_schemePath2DFrom v σ (1 / (N : ℝ)) q₀.1 q₀.2 k).comp (measurable_extendFin N)

private lemma bridgeRefPath_congr (v : VelocityField 2) (σ : ℝ) {N : ℕ} (q₀ : STVec)
    {ξ₁ ξ₂ : Fin N → Fin 2 → ℝ} (k : ℕ) (hk : k ≤ N)
    (hagree : ∀ i : Fin N, i.1 < k → ξ₁ i = ξ₂ i) :
    bridgeRefPath v σ N q₀ k ξ₁ = bridgeRefPath v σ N q₀ k ξ₂ := by
  induction k with
  | zero => simp [bridgeRefPath]
  | succ k ih =>
    have hkN : k < N := hk
    have hprev := ih hkN.le fun i hi ↦ hagree i (Nat.lt_succ_of_lt hi)
    have heq_k : ξ₁ ⟨k, hkN⟩ = ξ₂ ⟨k, hkN⟩ := hagree ⟨k, hkN⟩ (Nat.lt_succ_self k)
    simp only [bridgeRefPath, schemePath2DFrom_succ, extendFin_of_lt _ hkN]
    change liftStep2D v σ (1 / (N : ℝ)) (q₀.1 + (k : ℝ) * (1 / (N : ℝ))) (ξ₁ ⟨k, hkN⟩)
        (bridgeRefPath v σ N q₀ k ξ₁) =
      liftStep2D v σ (1 / (N : ℝ)) (q₀.1 + (k : ℝ) * (1 / (N : ℝ))) (ξ₂ ⟨k, hkN⟩)
        (bridgeRefPath v σ N q₀ k ξ₂)
    rw [hprev, heq_k]

/-- Predictable linear-interpolation Girsanov noise shift pinning the terminal position of
`schemePath2DFrom` starting from `q` to the reference path from `q₀`. -/
def bridgeShift (v : VelocityField 2) (σ : ℝ) (N : ℕ) (q₀ q : STVec)
    (k : Fin N) (ξ : Fin N → Fin 2 → ℝ) : Fin 2 → ℝ :=
  let dt : ℝ := 1 / (N : ℝ)
  let Zk := bridgeRefPath v σ N q₀ k.1 ξ
  let Xq := Zk + (1 - (k.1 : ℝ) / (N : ℝ)) • (q.2 - q₀.2)
  (1 / (σ * Real.sqrt (N : ℝ))) •
    (driftStep2D v dt (q₀.1 + (k.1 : ℝ) * dt) Zk -
      driftStep2D v dt (q.1 + (k.1 : ℝ) * dt) Xq - (q.2 - q₀.2))

lemma bridgeShift_self (v : VelocityField 2) (σ : ℝ) (N : ℕ) (q₀ : STVec)
    (k : Fin N) (ξ : Fin N → Fin 2 → ℝ) :
    bridgeShift v σ N q₀ q₀ k ξ = 0 := by
  have h0 : driftStep2D v (1 / (N : ℝ)) (q₀.1 + (k.1 : ℝ) * (1 / (N : ℝ)))
      (bridgeRefPath v σ N q₀ k.1 ξ) -
      driftStep2D v (1 / (N : ℝ)) (q₀.1 + (k.1 : ℝ) * (1 / (N : ℝ)))
        (bridgeRefPath v σ N q₀ k.1 ξ) = 0 := sub_self _
  have hx : q₀.2 - q₀.2 = 0 := sub_self _
  dsimp only [bridgeShift]
  rw [hx, smul_zero, add_zero, h0, sub_zero, smul_zero]

lemma isPredictableFin_bridgeShift (v : VelocityField 2) (σ : ℝ) (N : ℕ)
    (q₀ q : STVec) :
    IsPredictableFin N (bridgeShift v σ N q₀ q) := by
  rw [isPredictableFin_iff]
  intro k ξ₁ ξ₂ hagree
  dsimp only [bridgeShift]
  rw [bridgeRefPath_congr v σ q₀ k.1 k.isLt.le hagree]

lemma bridgeShift_congr (v : VelocityField 2) (σ : ℝ) (N : ℕ) (q₀ : STVec)
    (k : Fin N) {ξ₁ ξ₂ : Fin N → Fin 2 → ℝ} (hagree : ∀ i : Fin N, i.1 < k.1 → ξ₁ i = ξ₂ i) :
    (fun q : STVec ↦ bridgeShift v σ N q₀ q k ξ₁) =
      fun q : STVec ↦ bridgeShift v σ N q₀ q k ξ₂ :=
  funext fun q ↦ (isPredictableFin_iff.mp (isPredictableFin_bridgeShift v σ N q₀ q)) k ξ₁ ξ₂
    hagree

lemma schemePath2DFrom_bridgeShift (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0)
    {N : ℕ} (hN : 0 < N) (q₀ q : STVec) (ξ : Fin N → Fin 2 → ℝ) :
    ∀ k ≤ N,
      schemePath2DFrom v σ (1 / (N : ℝ)) q.1
          (extendFin N fun i ↦ ξ i + bridgeShift v σ N q₀ q i ξ) q.2 k =
        bridgeRefPath v σ N q₀ k ξ + (1 - (k : ℝ) / (N : ℝ)) • (q.2 - q₀.2) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsqrt_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
  have hscale : σ * Real.sqrt (1 / (N : ℝ)) * (1 / (σ * Real.sqrt (N : ℝ))) = 1 / (N : ℝ) := by
    have hsq_inv : Real.sqrt (1 / (N : ℝ)) = 1 / Real.sqrt (N : ℝ) := by
      rw [one_div, Real.sqrt_inv, one_div]
    rw [hsq_inv]
    calc σ * (1 / Real.sqrt (N : ℝ)) * (1 / (σ * Real.sqrt (N : ℝ)))
        = (σ / σ) * (1 / (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ))) := by ring
      _ = 1 / (N : ℝ) := by rw [div_self hσ, Real.mul_self_sqrt hNpos.le, one_mul]
  intro k hk
  induction k with
  | zero =>
    simp only [schemePath2DFrom_zero, bridgeRefPath, Nat.cast_zero, zero_div, sub_zero, one_smul]
    abel
  | succ k ih =>
    have hkN : k < N := hk
    have ihk := ih hkN.le
    rw [schemePath2DFrom_succ, extendFin_of_lt _ hkN, ihk]
    dsimp only [bridgeRefPath]
    rw [schemePath2DFrom_succ, extendFin_of_lt _ hkN]
    ext c
    simp only [liftStep2D_apply, liftStepDet2D_eq_add_drift, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, bridgeShift, bridgeRefPath, Pi.sub_apply]
    have hmul : σ * Real.sqrt (1 / (N : ℝ)) * (ξ ⟨k, hkN⟩ c + (1 / (σ * Real.sqrt (N : ℝ))) *
        (driftStep2D v (1 / (N : ℝ)) (q₀.1 + (k : ℝ) * (1 / (N : ℝ)))
            (schemePath2DFrom v σ (1 / (N : ℝ)) q₀.1 (extendFin N ξ) q₀.2 k) c -
          driftStep2D v (1 / (N : ℝ)) (q.1 + (k : ℝ) * (1 / (N : ℝ)))
            (schemePath2DFrom v σ (1 / (N : ℝ)) q₀.1 (extendFin N ξ) q₀.2 k +
              (1 - (k : ℝ) / (N : ℝ)) • (q.2 - q₀.2)) c -
          (q.2 c - q₀.2 c))) =
        σ * Real.sqrt (1 / (N : ℝ)) * ξ ⟨k, hkN⟩ c +
          (1 / (N : ℝ)) *
            (driftStep2D v (1 / (N : ℝ)) (q₀.1 + (k : ℝ) * (1 / (N : ℝ)))
                (schemePath2DFrom v σ (1 / (N : ℝ)) q₀.1 (extendFin N ξ) q₀.2 k) c -
              driftStep2D v (1 / (N : ℝ)) (q.1 + (k : ℝ) * (1 / (N : ℝ)))
                (schemePath2DFrom v σ (1 / (N : ℝ)) q₀.1 (extendFin N ξ) q₀.2 k +
                  (1 - (k : ℝ) / (N : ℝ)) • (q.2 - q₀.2)) c -
              (q.2 c - q₀.2 c)) := by
      rw [mul_add, ← mul_assoc, hscale]
    rw [hmul]
    have hcoeff : (1 - ((k + 1 : ℕ) : ℝ) / (N : ℝ)) =
        (1 - (k : ℝ) / (N : ℝ)) - 1 / (N : ℝ) := by
      push_cast
      field_simp [hNpos.ne']
      ring
    rw [hcoeff]
    ring

private def bridgeAffMap (N : ℕ) (q₀ : STVec) (k : Fin N) (z₀ : Fin 2 → ℝ) :
    STVec →ᴬ[ℝ] STVec :=
  let s : ℝ := 1 - (k.1 : ℝ) / (N : ℝ)
  let L : STVec →L[ℝ] STVec :=
    { toLinearMap :=
        { toFun := fun w ↦ (w.1, s • w.2)
          map_add' := fun w₁ w₂ ↦ by
            change (w₁.1 + w₂.1, s • (w₁.2 + w₂.2)) = (w₁.1 + w₂.1, s • w₁.2 + s • w₂.2)
            rw [smul_add]
          map_smul' := fun a w ↦ by
            change (a • w.1, s • (a • w.2)) = (a • w.1, a • (s • w.2))
            rw [smul_comm] }
      cont := continuous_fst.prodMk ((continuous_const (y := s)).smul continuous_snd) }
  { toFun := fun q ↦ L q + ((k.1 : ℝ) * (1 / (N : ℝ)), z₀ - s • q₀.2)
    linear := L.toLinearMap
    map_vadd' := fun q w ↦ by
      change L (w +ᵥ q) + ((k.1 : ℝ) * (1 / (N : ℝ)), z₀ - s • q₀.2) =
        L.toLinearMap w +ᵥ (L q + ((k.1 : ℝ) * (1 / (N : ℝ)), z₀ - s • q₀.2))
      rw [vadd_eq_add, vadd_eq_add, L.map_add]
      change L w + L q + ((k.1 : ℝ) * (1 / (N : ℝ)), z₀ - s • q₀.2) =
        L w + (L q + ((k.1 : ℝ) * (1 / (N : ℝ)), z₀ - s • q₀.2))
      abel
    cont := L.continuous.add continuous_const }

private lemma bridgeAffMap_apply (N : ℕ) (q₀ : STVec) (k : Fin N) (z₀ : Fin 2 → ℝ)
    (q : STVec) :
    bridgeAffMap N q₀ k z₀ q =
      (q.1 + (k.1 : ℝ) * (1 / (N : ℝ)),
        z₀ + (1 - (k.1 : ℝ) / (N : ℝ)) • (q.2 - q₀.2)) := by
  refine Prod.ext ?_ ?_
  · rfl
  · dsimp only [bridgeAffMap]
    change (1 - (k.1 : ℝ) / (N : ℝ)) • q.2 + (z₀ - (1 - (k.1 : ℝ) / (N : ℝ)) • q₀.2) =
      z₀ + (1 - (k.1 : ℝ) / (N : ℝ)) • (q.2 - q₀.2)
    rw [smul_sub]
    abel

private lemma norm_bridgeAffMap_contLinear_le {N : ℕ} (hN : 0 < N) (q₀ : STVec)
    (k : Fin N) (z₀ : Fin 2 → ℝ) :
    ‖(bridgeAffMap N q₀ k z₀).contLinear‖ ≤ 1 := by
  have hs_nn : 0 ≤ 1 - (k.1 : ℝ) / (N : ℝ) := by
    have hk : (k.1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast k.isLt.le
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    linarith [(div_le_one hNpos).mpr hk]
  have hs_le : 1 - (k.1 : ℝ) / (N : ℝ) ≤ 1 := by
    have hdiv : 0 ≤ (k.1 : ℝ) / (N : ℝ) := by positivity
    linarith
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
  rw [one_mul]
  have hw : (bridgeAffMap N q₀ k z₀).contLinear w = (w.1, (1 - (k.1 : ℝ) / (N : ℝ)) • w.2) := rfl
  rw [hw, Prod.norm_def, Prod.norm_def, norm_smul, Real.norm_eq_abs (1 - _), abs_of_nonneg hs_nn]
  exact max_le (le_max_left _ _)
    ((mul_le_of_le_one_left (norm_nonneg _) hs_le).trans (le_max_right _ _))

lemma contDiff_bridgeShift_joint (v : VelocityField 2) (σ : ℝ) (N : ℕ) (q₀ : STVec)
    (k : Fin N) :
    ContDiff ℝ ∞ fun p : STVec × (Fin N → Fin 2 → ℝ) ↦ bridgeShift v σ N q₀ p.1 k p.2 := by
  let Z : (Fin N → Fin 2 → ℝ) → Fin 2 → ℝ := bridgeRefPath v σ N q₀ k.1
  have hZ_cd : ContDiff ℝ ∞ fun p : STVec × (Fin N → Fin 2 → ℝ) ↦ Z p.2 := by
    have h1 := contDiff_schemePath2DFrom_extendFin v σ (1 / (N : ℝ)) N k.1
    exact h1.comp ((contDiff_const : ContDiff ℝ ∞ fun _ : STVec × (Fin N → Fin 2 → ℝ) ↦ q₀).prodMk
      contDiff_snd)
  have hconst : ContDiff ℝ ∞ fun p : STVec × (Fin N → Fin 2 → ℝ) ↦
      driftStep2D v (1 / (N : ℝ)) (q₀.1 + (k.1 : ℝ) * (1 / (N : ℝ))) (Z p.2) :=
    (contDiff_driftStep2D v (1 / (N : ℝ))).comp (contDiff_const.prodMk hZ_cd)
  have hxq : ContDiff ℝ ∞ fun p : STVec × (Fin N → Fin 2 → ℝ) ↦
      Z p.2 + (1 - (k.1 : ℝ) / (N : ℝ)) • (p.1.2 - q₀.2) :=
    hZ_cd.add ((contDiff_const (c := 1 - (k.1 : ℝ) / (N : ℝ))).smul
      ((contDiff_snd.comp contDiff_fst).sub contDiff_const))
  have hvar : ContDiff ℝ ∞ fun p : STVec × (Fin N → Fin 2 → ℝ) ↦
      driftStep2D v (1 / (N : ℝ)) (p.1.1 + (k.1 : ℝ) * (1 / (N : ℝ)))
        (Z p.2 + (1 - (k.1 : ℝ) / (N : ℝ)) • (p.1.2 - q₀.2)) :=
    (contDiff_driftStep2D v (1 / (N : ℝ))).comp
      ((((contDiff_fst.comp contDiff_fst).add contDiff_const)).prodMk hxq)
  have hdiff : ContDiff ℝ ∞ fun p : STVec × (Fin N → Fin 2 → ℝ) ↦
      (p.1.2 - q₀.2) :=
    (contDiff_snd.comp contDiff_fst).sub contDiff_const
  exact (contDiff_const (c := (1 / (σ * Real.sqrt (N : ℝ)) : ℝ))).smul
    ((hconst.sub hvar).sub hdiff)

lemma contDiff_bridgeShift_q (v : VelocityField 2) (σ : ℝ) (N : ℕ) (q₀ : STVec)
    (k : Fin N) (ξ : Fin N → Fin 2 → ℝ) :
    ContDiff ℝ ∞ fun q : STVec ↦ bridgeShift v σ N q₀ q k ξ :=
  (contDiff_bridgeShift_joint v σ N q₀ k).comp (contDiff_id.prodMk contDiff_const)

lemma norm_iteratedFDeriv_bridgeShift_le (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0) :
    ∃ Mh : ℕ → ℝ, (∀ r, 0 ≤ Mh r) ∧
      ∀ {N : ℕ}, 0 < N → ∀ (q₀ : STVec) (k : Fin N) (ξ : Fin N → Fin 2 → ℝ) (q : STVec),
        q ∈ Metric.ball q₀ 1 → ∀ r : ℕ,
          ‖iteratedFDeriv ℝ r (fun z : STVec ↦ bridgeShift v σ N q₀ z k ξ) q‖ ≤
            Mh r / Real.sqrt (N : ℝ) := by
  choose Bd hBd_nn hBd_le using fun r : ℕ ↦ exists_norm_iteratedFDeriv_driftStep2D_le v r
  let Mh : ℕ → ℝ := fun r ↦
    match r with
    | 0 => |σ|⁻¹ * (Bd 1 + 1)
    | 1 => |σ|⁻¹ * (Bd 1 + 1)
    | r + 2 => |σ|⁻¹ * Bd (r + 2)
  have hMh_nn : ∀ r, 0 ≤ Mh r := fun r ↦ by
    cases r with
    | zero => have := hBd_nn 1; positivity
    | succ r =>
      cases r with
      | zero => have := hBd_nn 1; positivity
      | succ r => have := hBd_nn (r + 2); positivity
  refine ⟨Mh, hMh_nn, fun {N} hN q₀ k ξ q hq r ↦ ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hdt_mem : (1 / (N : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hN) (by positivity)⟩
  let b : STVec → Fin 2 → ℝ := fun z ↦ driftStep2D v (1 / (N : ℝ)) z.1 z.2
  have hb_cd : ContDiff ℝ ∞ b := contDiff_driftStep2D v (1 / (N : ℝ))
  let aff := bridgeAffMap N q₀ k (bridgeRefPath v σ N q₀ k.1 ξ)
  have haff_L : ‖aff.contLinear‖ ≤ 1 := norm_bridgeAffMap_contLinear_le hN q₀ k _
  have haff_cd : ContDiff ℝ ∞ (fun z : STVec ↦ aff z) := by
    have heq : (fun z : STVec ↦ aff z) = fun z ↦
        aff.contLinear z + ((k.1 : ℝ) * (1 / (N : ℝ)),
          bridgeRefPath v σ N q₀ k.1 ξ - (1 - (k.1 : ℝ) / (N : ℝ)) • q₀.2) :=
      funext fun _ ↦ rfl
    rw [heq]
    exact aff.contLinear.contDiff.add contDiff_const
  have hcomp_deriv : ∀ (j : ℕ) (z : STVec), ‖iteratedFDeriv ℝ j (b ∘ aff) z‖ ≤ Bd j :=
    fun j z ↦ by
      have hTS : HasFTaylorSeriesUpTo (⊤ : ℕ∞) b (ftaylorSeries ℝ b) := hb_cd.ftaylorSeries
      have h1 : HasFTaylorSeriesUpTo (⊤ : ℕ∞) (b ∘ ⇑aff)
          (fun y n ↦ (ftaylorSeries ℝ b (aff y) n).compContinuousLinearMap
            fun _ ↦ aff.contLinear) :=
        hasFTaylorSeriesUpToOn_univ_iff.mp
          ((hTS.hasFTaylorSeriesUpToOn univ).comp_continuousAffineMap aff)
      rw [← h1.eq_iteratedFDeriv (by simp) z]
      refine ((ftaylorSeries ℝ b (aff z) j).norm_compContinuousLinearMap_le _).trans ?_
      rw [hTS.eq_iteratedFDeriv (by simp) (aff z), Finset.prod_const, Finset.card_fin]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) haff_L)).trans
        (hBd_le j (1 / (N : ℝ)) hdt_mem (aff z))
  let Lsnd : STVec →L[ℝ] Fin 2 → ℝ := ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ)
  have hLsnd_norm : ‖Lsnd‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by simpa [Lsnd] using norm_snd_le z
  let g : STVec → Fin 2 → ℝ := fun z ↦
    driftStep2D v (1 / (N : ℝ)) (q₀.1 + (k.1 : ℝ) * (1 / (N : ℝ)))
      (bridgeRefPath v σ N q₀ k.1 ξ) - (b (aff z)) - (Lsnd z - q₀.2)
  have hg_cd : ContDiff ℝ ∞ g :=
    (contDiff_const.sub (hb_cd.comp haff_cd)).sub (Lsnd.contDiff.sub contDiff_const)
  have hsh_eq : (fun z : STVec ↦ bridgeShift v σ N q₀ z k ξ) =
      (1 / (σ * Real.sqrt (N : ℝ))) • g := by
    ext z c
    dsimp only [bridgeShift, g, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, b, Lsnd]
    rw [bridgeAffMap_apply]
    rfl
  have hsc_abs : |1 / (σ * Real.sqrt (N : ℝ))| = |σ|⁻¹ / Real.sqrt (N : ℝ) := by
    rw [one_div, abs_inv, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_inv, div_eq_mul_inv]
  have hg_r1 : ∀ z : STVec, ‖iteratedFDeriv ℝ 1 g z‖ ≤ Bd 1 + 1 := fun z ↦ by
    have h1 : ContDiff ℝ ∞ fun z : STVec ↦
        driftStep2D v (1 / (N : ℝ)) (q₀.1 + (k.1 : ℝ) * (1 / (N : ℝ)))
          (bridgeRefPath v σ N q₀ k.1 ξ) - b (aff z) :=
      contDiff_const.sub (hb_cd.comp haff_cd)
    have h2 : ContDiff ℝ ∞ fun z : STVec ↦ Lsnd z - q₀.2 := Lsnd.contDiff.sub contDiff_const
    have hge : g = (fun z ↦ driftStep2D v (1 / (N : ℝ)) (q₀.1 + (k.1 : ℝ) * (1 / (N : ℝ)))
        (bridgeRefPath v σ N q₀ k.1 ξ) - b (aff z)) - fun z ↦ Lsnd z - q₀.2 := rfl
    rw [hge, iteratedFDeriv_sub_apply (h1.contDiffAt.of_le (by simp))
      (h2.contDiffAt.of_le (by simp))]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · have hba_cd : ContDiff ℝ ∞ fun z : STVec ↦ b (aff z) := hb_cd.comp haff_cd
      have hsub : (fun z : STVec ↦
            driftStep2D v (1 / (N : ℝ)) (q₀.1 + (k.1 : ℝ) * (1 / (N : ℝ)))
              (bridgeRefPath v σ N q₀ k.1 ξ) - b (aff z)) =
          (fun _ : STVec ↦ driftStep2D v (1 / (N : ℝ)) (q₀.1 + (k.1 : ℝ) * (1 / (N : ℝ)))
            (bridgeRefPath v σ N q₀ k.1 ξ)) - fun z : STVec ↦ b (aff z) := rfl
      rw [hsub, iteratedFDeriv_sub_apply (contDiff_const (n := (1 : ℕ∞ω))).contDiffAt
        (hba_cd.contDiffAt.of_le (by simp)),
        iteratedFDeriv_const_of_ne one_ne_zero, Pi.zero_apply, zero_sub, norm_neg]
      exact hcomp_deriv 1 z
    · have heq2 : (fun z : STVec ↦ Lsnd z - q₀.2) = fun z ↦ Lsnd z + (-q₀.2) := funext fun z ↦
        sub_eq_add_neg _ _
      rw [heq2]
      exact (norm_iteratedFDeriv_clm_add_const_le Lsnd (-q₀.2) le_rfl z).trans hLsnd_norm
  rw [hsh_eq, iteratedFDeriv_const_smul_apply (hg_cd.contDiffAt.of_le (by simp)), norm_smul,
    Real.norm_eq_abs, hsc_abs]
  cases r with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    have hg0 : g q₀ = 0 := by
      have h := congrFun hsh_eq q₀
      simp only [Pi.smul_apply, bridgeShift_self] at h
      have hne : (1 / (σ * Real.sqrt (N : ℝ))) ≠ 0 := by
        have := Real.sqrt_pos.mpr hNpos
        positivity
      exact (smul_eq_zero.mp h.symm).resolve_left hne
    have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (E := STVec)
      (fun z _ ↦ hg_cd.differentiable (by decide) z)
      (fun z _ ↦ by rw [← norm_iteratedFDeriv_one]; exact hg_r1 z)
      (mem_univ q₀) (mem_univ q)
    rw [hg0, sub_zero] at hmvt
    have hq_lt : ‖q - q₀‖ ≤ 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using hq.le
    have hg_bd : ‖g q‖ ≤ Bd 1 + 1 := hmvt.trans (mul_le_of_le_one_right (by linarith [hBd_nn 1])
      hq_lt)
    calc (|σ|⁻¹ / Real.sqrt (N : ℝ)) * ‖g q‖
        ≤ (|σ|⁻¹ / Real.sqrt (N : ℝ)) * (Bd 1 + 1) :=
          mul_le_mul_of_nonneg_left hg_bd (by positivity)
      _ = Mh 0 / Real.sqrt (N : ℝ) := by dsimp only [Mh]; ring
  | succ r =>
    cases r with
    | zero =>
      calc (|σ|⁻¹ / Real.sqrt (N : ℝ)) * ‖iteratedFDeriv ℝ 1 g q‖
          ≤ (|σ|⁻¹ / Real.sqrt (N : ℝ)) * (Bd 1 + 1) :=
            mul_le_mul_of_nonneg_left (hg_r1 q) (by positivity)
        _ = Mh 1 / Real.sqrt (N : ℝ) := by dsimp only [Mh]; ring
    | succ r =>
      have h1 : ContDiff ℝ ∞ fun z : STVec ↦
          driftStep2D v (1 / (N : ℝ)) (q₀.1 + (k.1 : ℝ) * (1 / (N : ℝ)))
            (bridgeRefPath v σ N q₀ k.1 ξ) - b (aff z) :=
        contDiff_const.sub (hb_cd.comp haff_cd)
      have h2 : ContDiff ℝ ∞ fun z : STVec ↦ Lsnd z - q₀.2 := Lsnd.contDiff.sub contDiff_const
      have hge : g = (fun z ↦ driftStep2D v (1 / (N : ℝ)) (q₀.1 + (k.1 : ℝ) * (1 / (N : ℝ)))
          (bridgeRefPath v σ N q₀ k.1 ξ) - b (aff z)) - fun z ↦ Lsnd z - q₀.2 := rfl
      have hls2 : ‖iteratedFDeriv ℝ (r + 2) (fun z : STVec ↦ Lsnd z - q₀.2) q‖ = 0 := by
        have hf1 : fderiv ℝ (fun z : STVec ↦ Lsnd z - q₀.2) = fun _ ↦ Lsnd := funext fun z ↦
          ((Lsnd.hasFDerivAt).sub_const q₀.2).fderiv
        rw [← norm_iteratedFDeriv_fderiv, hf1, iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
      have hba_cd : ContDiff ℝ ∞ fun z : STVec ↦ b (aff z) := hb_cd.comp haff_cd
      have hsub : (fun z : STVec ↦
            driftStep2D v (1 / (N : ℝ)) (q₀.1 + (k.1 : ℝ) * (1 / (N : ℝ)))
              (bridgeRefPath v σ N q₀ k.1 ξ) - b (aff z)) =
          (fun _ : STVec ↦ driftStep2D v (1 / (N : ℝ)) (q₀.1 + (k.1 : ℝ) * (1 / (N : ℝ)))
            (bridgeRefPath v σ N q₀ k.1 ξ)) - fun z : STVec ↦ b (aff z) := rfl
      rw [hge, iteratedFDeriv_sub_apply (h1.contDiffAt.of_le (by simp))
        (h2.contDiffAt.of_le (by simp)), norm_eq_zero.mp hls2, sub_zero, hsub,
        iteratedFDeriv_sub_apply (contDiff_const (n := ((r + 2 : ℕ) : ℕ∞ω))).contDiffAt
          (hba_cd.contDiffAt.of_le (by simp)),
        iteratedFDeriv_const_of_ne (by omega : r + 2 ≠ 0), Pi.zero_apply, zero_sub, norm_neg]
      calc (|σ|⁻¹ / Real.sqrt (N : ℝ)) * ‖iteratedFDeriv ℝ (r + 2) (fun z ↦ b (aff z)) q‖
          ≤ (|σ|⁻¹ / Real.sqrt (N : ℝ)) * Bd (r + 2) :=
            mul_le_mul_of_nonneg_left (hcomp_deriv (r + 2) q) (by positivity)
        _ = Mh (r + 2) / Real.sqrt (N : ℝ) := by dsimp only [Mh]; ring

lemma norm_iteratedFDeriv_bridgeShift_coord_le (v : VelocityField 2) (σ : ℝ)
    {Mh : ℕ → ℝ}
    (hbd : ∀ {N : ℕ}, 0 < N → ∀ (q₀ : STVec) (k : Fin N) (ξ : Fin N → Fin 2 → ℝ) (q : STVec),
      q ∈ Metric.ball q₀ 1 → ∀ r : ℕ,
        ‖iteratedFDeriv ℝ r (fun z : STVec ↦ bridgeShift v σ N q₀ z k ξ) q‖ ≤
          Mh r / Real.sqrt (N : ℝ))
    {N : ℕ} (hN : 0 < N) (q₀ : STVec) (k : Fin N) (c : Fin 2) (ξ : Fin N → Fin 2 → ℝ)
    (q : STVec) (hq : q ∈ Metric.ball q₀ 1) (r : ℕ) :
    ‖iteratedFDeriv ℝ r (fun z : STVec ↦ bridgeShift v σ N q₀ z k ξ c) q‖ ≤
      Mh r / Real.sqrt (N : ℝ) := by
  let P : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj c
  have hP : ‖P‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul]; exact norm_le_pi_norm x c
  change ‖iteratedFDeriv ℝ r (P ∘ fun z : STVec ↦ bridgeShift v σ N q₀ z k ξ) q‖ ≤ _
  exact (P.norm_iteratedFDeriv_comp_left
    (contDiff_bridgeShift_q v σ N q₀ k ξ).contDiffAt
    (by simp : (r : ℕ∞ω) ≤ (∞ : ℕ∞ω))).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hP).trans (hbd hN q₀ k ξ q hq r))

/-- Standard basis of `STVec = ℝ × (Fin 2 → ℝ)` indexed by `Fin 3`. -/
def basisST : Fin 3 → STVec
  | 0 => (1, 0)
  | 1 => (0, ![1, 0])
  | 2 => (0, ![0, 1])

private def coeffST : Fin 3 → STVec → ℝ
  | 0, w => w.1
  | 1, w => w.2 0
  | 2, w => w.2 1

private lemma stvec_eq_sum_basis (w : STVec) :
    w = ∑ a : Fin 3, coeffST a w • basisST a := by
  rw [Fin.sum_univ_three]
  refine Prod.ext (by simp [basisST, coeffST]) ?_
  ext c
  fin_cases c <;> simp [basisST, coeffST]

private lemma abs_coeffST_le (a : Fin 3) (w : STVec) : |coeffST a w| ≤ ‖w‖ := by
  fin_cases a
  · exact (Real.norm_eq_abs w.1).symm.trans_le (norm_fst_le w)
  · exact (Real.norm_eq_abs (w.2 0)).symm.trans_le ((norm_le_pi_norm w.2 0).trans (norm_snd_le w))
  · exact (Real.norm_eq_abs (w.2 1)).symm.trans_le ((norm_le_pi_norm w.2 1).trans (norm_snd_le w))

lemma norm_basisST_le (a : Fin 3) : ‖basisST a‖ ≤ 1 := by
  fin_cases a
  · dsimp only [basisST]; rw [Prod.norm_def]; simp
  · dsimp only [basisST]
    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _),
      pi_norm_le_iff_of_nonneg zero_le_one]
    intro c; fin_cases c <;> simp
  · dsimp only [basisST]
    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _),
      pi_norm_le_iff_of_nonneg zero_le_one]
    intro c; fin_cases c <;> simp

private lemma cmm_stvec_apply_eq_sum :
    ∀ {r : ℕ} (L : ContinuousMultilinearMap ℝ (fun _ : Fin r ↦ STVec) ℝ) (w : Fin r → STVec),
      L w = ∑ α : Fin r → Fin 3, (∏ i : Fin r, coeffST (α i) (w i)) *
        L (fun i ↦ basisST (α i))
  | 0, L, w => by
    have hw : w = fun i ↦ basisST (Fin.elim0 i) := Subsingleton.elim _ _
    rw [Fintype.sum_subsingleton _ Fin.elim0, Fin.prod_univ_zero, one_mul, hw]
  | r + 1, L, w => by
    let La : Fin 3 → ContinuousMultilinearMap ℝ (fun _ : Fin r ↦ STVec) ℝ := fun a ↦
      { toMultilinearMap :=
          { toFun := fun (u : Fin r → STVec) ↦ L (Fin.cons (basisST a) u)
            map_update_add' := fun (m : Fin r → STVec) i (x y : STVec) ↦ by
              have hcons : ∀ (u : Fin r → STVec) (z : STVec),
                  Fin.cons (α := fun _ ↦ STVec) (basisST a) (Function.update u i z) =
                    Function.update (Fin.cons (α := fun _ ↦ STVec) (basisST a) u) i.succ z :=
                fun u z ↦ funext fun j ↦ Fin.cases
                  (by simp [(Fin.succ_ne_zero i).symm])
                  (fun k ↦ by by_cases hk : k = i <;> simp [hk]) j
              rw [hcons m (x + y), L.map_update_add, hcons m x, hcons m y]
            map_update_smul' := fun (m : Fin r → STVec) i (c : ℝ) (x : STVec) ↦ by
              have hcons : ∀ (u : Fin r → STVec) (z : STVec),
                  Fin.cons (α := fun _ ↦ STVec) (basisST a) (Function.update u i z) =
                    Function.update (Fin.cons (α := fun _ ↦ STVec) (basisST a) u) i.succ z :=
                fun u z ↦ funext fun j ↦ Fin.cases
                  (by simp [(Fin.succ_ne_zero i).symm])
                  (fun k ↦ by by_cases hk : k = i <;> simp [hk]) j
              rw [hcons m (c • x), L.map_update_smul, hcons m x]; rfl }
        cont := L.cont.comp (continuous_pi fun j ↦
          Fin.cases continuous_const (fun k ↦ continuous_apply k) j) }
    let L0 : STVec →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ L (Fin.cons x (Fin.tail w))
        map_add' := fun x y ↦ by
          have h := L.map_update_add (Fin.cons 0 (Fin.tail w)) 0 x y
          simpa [Fin.update_cons_zero] using h
        map_smul' := fun c x ↦ by
          have h := L.map_update_smul (Fin.cons 0 (Fin.tail w)) 0 c x
          simpa [Fin.update_cons_zero] using h }
    have hw_cons : w = Fin.cons (w 0) (Fin.tail w) := (Fin.cons_self_tail w).symm
    have hhead : L w = ∑ a : Fin 3, coeffST a (w 0) * La a (Fin.tail w) := by
      conv_lhs => rw [hw_cons]
      change L0 (w 0) = _
      conv_lhs => rw [stvec_eq_sum_basis (w 0)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [map_smul, smul_eq_mul]
      rfl
    have hih : ∀ a : Fin 3, La a (Fin.tail w) =
        ∑ β : Fin r → Fin 3, (∏ i : Fin r, coeffST (β i) (Fin.tail w i)) *
          L (Fin.cons (basisST a) (fun i ↦ basisST (β i))) := fun a ↦
      cmm_stvec_apply_eq_sum (La a) (Fin.tail w)
    rw [hhead]
    simp_rw [hih, Finset.mul_sum]
    let e : (Fin (r + 1) → Fin 3) ≃ Fin 3 × (Fin r → Fin 3) :=
      { toFun := fun α ↦ (α 0, Fin.tail α)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun α ↦ Fin.cons_self_tail α
        right_inv := fun p ↦ Prod.ext (by simp) (by funext i; simp) }
    rw [← Fintype.sum_prod_type']
    rw [← Fintype.sum_equiv e _ (fun p ↦ coeffST p.1 (w 0) *
      ((∏ i : Fin r, coeffST (p.2 i) (Fin.tail w i)) *
        L (Fin.cons (basisST p.1) (fun i ↦ basisST (p.2 i))))) (fun _ ↦ rfl)]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have heq_b : Fin.cons (basisST (α 0)) (fun i : Fin r ↦ basisST (Fin.tail α i)) =
        fun i : Fin (r + 1) ↦ basisST (α i) := by
      funext i; exact Fin.cases rfl (fun k ↦ rfl) i
    have heq_p : coeffST (α 0) (w 0) * ∏ i : Fin r, coeffST (Fin.tail α i) (Fin.tail w i) =
        ∏ i : Fin (r + 1), coeffST (α i) (w i) := by
      rw [Fin.prod_univ_succ]
      rfl
    change coeffST (α 0) (w 0) * ((∏ i : Fin r, coeffST (Fin.tail α i) (Fin.tail w i)) *
        L (Fin.cons (basisST (α 0)) fun i ↦ basisST (Fin.tail α i))) = _
    rw [heq_b, ← heq_p, mul_assoc]

lemma norm_cmm_stvec_le_sum_basis {r : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin r ↦ STVec) ℝ) :
    ‖L‖ ≤ ∑ α : Fin r → Fin 3, |L (fun i ↦ basisST (α i))| := by
  refine ContinuousMultilinearMap.opNorm_le_bound
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun w ↦ ?_
  rw [Real.norm_eq_abs, cmm_stvec_apply_eq_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun α _ ↦ ?_
  rw [abs_mul, mul_comm (|L (fun i ↦ basisST (α i))|)]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [Finset.abs_prod]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ abs_coeffST_le (α i) (w i)

private lemma one_add_sum_le_prod_one_add {ι : Type*} (s : Finset ι) {x : ι → ℝ}
    (hx : ∀ i ∈ s, 0 ≤ x i) :
    1 + ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 + x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.prod_insert has]
    have ha : 0 ≤ x a := hx a (Finset.mem_insert_self a s)
    have hs : ∀ i ∈ s, 0 ≤ x i := fun i hi ↦ hx i (Finset.mem_insert_of_mem hi)
    have hsum : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg hs
    have ihs := ih hs
    calc 1 + (x a + ∑ i ∈ s, x i)
        ≤ 1 + x a + ∑ i ∈ s, x i + x a * ∑ i ∈ s, x i :=
          le_add_of_le_of_nonneg (by linarith) (mul_nonneg ha hsum)
      _ = (1 + x a) * (1 + ∑ i ∈ s, x i) := by ring
      _ ≤ (1 + x a) * ∏ i ∈ s, (1 + x i) :=
          mul_le_mul_of_nonneg_left ihs (by linarith)

lemma finset_prod_le_sum_pow {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) :
    ∏ i : ι, a i ≤ ∑ i : ι, a i ^ Fintype.card ι := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image (Finset.univ : Finset ι) a Finset.univ_nonempty
  calc ∏ i : ι, a i
      ≤ ∏ _i : ι, a i₀ := Finset.prod_le_prod₀ (fun i _ ↦ ha i) fun i _ ↦ hi₀ i (Finset.mem_univ i)
    _ = a i₀ ^ Fintype.card ι := by simp
    _ ≤ ∑ i : ι, a i ^ Fintype.card ι :=
        Finset.single_le_sum (fun i _ ↦ pow_nonneg (ha i) _) (Finset.mem_univ i₀)

lemma finset_sum_pow_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty) {x : ι → ℝ}
    (hx : ∀ i ∈ s, 0 ≤ x i) (l : ℕ) :
    (∑ i ∈ s, x i) ^ l ≤ (s.card : ℝ) ^ l * ∑ i ∈ s, x i ^ l := by
  cases l with
  | zero =>
    have h1 : (1 : ℝ) ≤ (s.card : ℝ) := by exact_mod_cast Finset.Nonempty.card_pos hs
    simp only [pow_zero, one_mul, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact h1
  | succ l =>
    obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image s x hs
    have hle : ∑ i ∈ s, x i ≤ (s.card : ℝ) * x i₀ := by
      simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul s x (x i₀) fun i hi ↦ hmax i hi
    have hxi₀ : 0 ≤ x i₀ := hx i₀ hi₀
    calc (∑ i ∈ s, x i) ^ (l + 1)
        ≤ ((s.card : ℝ) * x i₀) ^ (l + 1) := pow_le_pow_left₀ (Finset.sum_nonneg hx) hle (l + 1)
      _ = (s.card : ℝ) ^ (l + 1) * x i₀ ^ (l + 1) := mul_pow _ _ _
      _ ≤ (s.card : ℝ) ^ (l + 1) * ∑ i ∈ s, x i ^ (l + 1) :=
          mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun i hi ↦ pow_nonneg (hx i hi) (l + 1)) hi₀)
            (pow_nonneg (Nat.cast_nonneg _) (l + 1))

private lemma integrable_poly_mul_exp_gaussianReal (H : ℝ) (p : ℕ) :
    Integrable (fun r : ℝ ↦
        (1 + |r|) ^ p * (Real.exp (H * r) + Real.exp (-H * r))) (gaussianReal 0 1) := by
  have hm : AEStronglyMeasurable (fun r : ℝ ↦
      (1 + |r|) ^ p * (Real.exp (H * r) + Real.exp (-H * r))) (gaussianReal 0 1) :=
    by fun_prop
  let C : ℝ := (p.factorial : ℝ) * Real.exp 1
  have hdom : Integrable (fun r : ℝ ↦
      C * (Real.exp ((1 + H) * r) + Real.exp ((1 - H) * r) +
        Real.exp ((-1 + H) * r) + Real.exp ((-1 - H) * r))) (gaussianReal 0 1) :=
    ((((integrable_exp_mul_gaussianReal (1 + H)).add
      (integrable_exp_mul_gaussianReal (1 - H))).add
      (integrable_exp_mul_gaussianReal (-1 + H))).add
      (integrable_exp_mul_gaussianReal (-1 - H))).const_mul C
  refine hdom.mono' hm (Eventually.of_forall fun r ↦ ?_)
  have hp : (1 + |r|) ^ p ≤ (p.factorial : ℝ) * Real.exp (1 + |r|) := by
    have h1 := Real.pow_div_factorial_le_exp (1 + |r|) (by positivity) p
    have hfp : (0 : ℝ) < (p.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
    exact ((div_le_iff₀ hfp).mp h1).trans_eq (mul_comm _ _)
  have habs : Real.exp (1 + |r|) ≤ Real.exp 1 * (Real.exp r + Real.exp (-r)) := by
    rw [Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rcases le_total 0 r with hr | hr
    · rw [abs_of_nonneg hr]; exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos hr]; exact le_add_of_nonneg_left (Real.exp_pos _).le
  have hcomb : (Real.exp r + Real.exp (-r)) * (Real.exp (H * r) + Real.exp (-H * r)) =
      Real.exp ((1 + H) * r) + Real.exp ((1 - H) * r) +
        Real.exp ((-1 + H) * r) + Real.exp ((-1 - H) * r) := by
    have h1 : Real.exp r * Real.exp (H * r) = Real.exp ((1 + H) * r) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp r * Real.exp (-H * r) = Real.exp ((1 - H) * r) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 : Real.exp (-r) * Real.exp (H * r) = Real.exp ((-1 + H) * r) := by
      rw [← Real.exp_add]; congr 1; ring
    have h4 : Real.exp (-r) * Real.exp (-H * r) = Real.exp ((-1 - H) * r) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (Real.exp r + Real.exp (-r)) * (Real.exp (H * r) + Real.exp (-H * r))
        = Real.exp r * Real.exp (H * r) + Real.exp r * Real.exp (-H * r) +
            Real.exp (-r) * Real.exp (H * r) + Real.exp (-r) * Real.exp (-H * r) := by ring
      _ = _ := by rw [h1, h2, h3, h4]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc (1 + |r|) ^ p * (Real.exp (H * r) + Real.exp (-H * r))
      ≤ ((p.factorial : ℝ) * (Real.exp 1 * (Real.exp r + Real.exp (-r)))) *
          (Real.exp (H * r) + Real.exp (-H * r)) :=
        mul_le_mul_of_nonneg_right (hp.trans (mul_le_mul_of_nonneg_left habs (by positivity)))
          (by positivity)
    _ = C * ((Real.exp r + Real.exp (-r)) * (Real.exp (H * r) + Real.exp (-H * r))) := by
        dsimp only [C]; ring
    _ = C * (Real.exp ((1 + H) * r) + Real.exp ((1 - H) * r) +
          Real.exp ((-1 + H) * r) + Real.exp ((-1 - H) * r)) := by rw [hcomb]

lemma integrable_pi_fin_prod_poly_exp (N : ℕ) (H : ℝ) (p : ℕ) :
    Integrable (fun ξ : Fin N → Fin 2 → ℝ ↦ ∏ i : Fin N, ∏ c : Fin 2,
      ((1 + |ξ i c|) ^ p * (Real.exp (H * ξ i c) + Real.exp (-H * ξ i c))))
      (stdGaussianN N) :=
  integrable_pi_fin_prod N
    (f := fun r : ℝ ↦ (1 + |r|) ^ p * (Real.exp (H * r) + Real.exp (-H * r)))
    (integrable_poly_mul_exp_gaussianReal H p)

lemma norm_iteratedFDeriv_exp_zero (k : ℕ) :
    ‖iteratedFDeriv ℝ k Real.exp (0 : ℝ)‖ ≤ 1 := by
  have heq : ∀ n : ℕ, iteratedDeriv n Real.exp = Real.exp := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [iteratedDeriv_succ', Real.deriv_exp, ih]
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, heq k, Real.exp_zero, norm_one]

lemma iteratedFDeriv_finsetSum_at' {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Finset ι) {f : ι → E → F} {n : ℕ} {x : E}
    (hf : ∀ i ∈ s, ContDiffAt ℝ (n : ℕ∞ω) (f i) x) :
    iteratedFDeriv ℝ n (fun z ↦ ∑ i ∈ s, f i z) x = ∑ i ∈ s, iteratedFDeriv ℝ n (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    ext v; simp
  | insert a s has ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ContDiffAt ℝ (n : ℕ∞ω) (fun z ↦ ∑ i ∈ s, f i z) x :=
      ContDiffAt.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun z ↦ ∑ i ∈ insert a s, f i z) = f a + fun z ↦ ∑ i ∈ s, f i z :=
      funext fun z ↦ Finset.sum_insert has
    rw [heq, iteratedFDeriv_add_apply hfa hfs, Finset.sum_insert has,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

lemma norm_iteratedFDeriv_bridgeAction_bound (v : VelocityField 2) (σ : ℝ)
    {Mh : ℕ → ℝ} (hMh_nn : ∀ r, 0 ≤ Mh r)
    (hMh_bd : ∀ {N : ℕ}, 0 < N → ∀ (q₀ : STVec) (k : Fin N) (ξ : Fin N → Fin 2 → ℝ) (q : STVec),
      q ∈ Metric.ball q₀ 1 → ∀ r : ℕ,
        ‖iteratedFDeriv ℝ r (fun z : STVec ↦ bridgeShift v σ N q₀ z k ξ) q‖ ≤
          Mh r / Real.sqrt (N : ℝ))
    {N : ℕ} (hN : 0 < N) (q₀ : STVec) (j : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ q ∈ Metric.ball q₀ 1, ∀ (ξ : Fin N → Fin 2 → ℝ),
      let S : STVec → (Fin N → Fin 2 → ℝ) → ℝ := fun q ξ ↦
        ∑ k : Fin N, ∑ c : Fin 2,
          (ξ k c * bridgeShift v σ N q₀ q k ξ c + (bridgeShift v σ N q₀ q k ξ c) ^ 2 / 2)
      ‖iteratedFDeriv ℝ j (fun z ↦ Real.exp (-S z ξ)) q‖ ≤
        K * ∏ k : Fin N, ∏ c : Fin 2,
          ((1 + |ξ k c|) ^ j * (Real.exp (Mh 0 * ξ k c) + Real.exp (-Mh 0 * ξ k c))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsqrtN_ge : 1 ≤ Real.sqrt (N : ℝ) := by
    simpa [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN)
  let CQ : ℕ → ℝ := fun r ↦ ∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) * Mh i * Mh (r - i)
  let Ks : ℕ → ℝ := fun r ↦ (N : ℝ) * 2 * (Mh r + CQ r / 2 + 1)
  let Kmax : ℝ := 1 + ∑ r ∈ Finset.range (j + 1), Ks r
  let K : ℝ := (Fintype.card (OrderedFinpartition j) : ℝ) * Real.exp (j : ℝ) * Kmax ^ j + 1
  have hCQ_nn : ∀ r, 0 ≤ CQ r := fun r ↦ Finset.sum_nonneg fun i _ ↦ by
    have := hMh_nn i; have := hMh_nn (r - i); positivity
  have hKs_nn : ∀ r, 0 ≤ Ks r := fun r ↦ by
    have := hMh_nn r; have := hCQ_nn r; positivity
  have hKmax_ge : 1 ≤ Kmax := le_add_of_nonneg_right (Finset.sum_nonneg fun r _ ↦ hKs_nn r)
  refine ⟨K, by positivity, fun q hq ξ ↦ ?_⟩
  let S : STVec → (Fin N → Fin 2 → ℝ) → ℝ := fun z ξ ↦
    ∑ k : Fin N, ∑ c : Fin 2,
      (ξ k c * bridgeShift v σ N q₀ z k ξ c + (bridgeShift v σ N q₀ z k ξ c) ^ 2 / 2)
  have hS_cd : ContDiff ℝ ∞ fun z : STVec ↦ -S z ξ := by
    refine (ContDiff.sum fun k _ ↦ ContDiff.sum fun c _ ↦ ?_).neg
    have hhc : ContDiff ℝ ∞ fun z : STVec ↦ bridgeShift v σ N q₀ z k ξ c :=
      (ContinuousLinearMap.proj c : (Fin 2 → ℝ) →L[ℝ] ℝ).contDiff.comp
        (contDiff_bridgeShift_q v σ N q₀ k ξ)
    exact (contDiff_const.mul hhc).add ((hhc.pow 2).div_const 2)
  have hexp_bound : Real.exp (-S q ξ) ≤ ∏ k : Fin N, ∏ c : Fin 2,
      (Real.exp (Mh 0 * ξ k c) + Real.exp (-Mh 0 * ξ k c)) := by
    have h0_bd : ∀ (k : Fin N) (c : Fin 2), |bridgeShift v σ N q₀ q k ξ c| ≤ Mh 0 := fun k c ↦ by
      have h1 := norm_iteratedFDeriv_bridgeShift_coord_le v σ hMh_bd hN q₀ k c ξ q hq 0
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
      exact h1.trans (div_le_self (hMh_nn 0) hsqrtN_ge)
    dsimp only [S]
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun k _ ↦ ?_
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun c _ ↦ ?_
    have h1 : -(ξ k c * bridgeShift v σ N q₀ q k ξ c +
        (bridgeShift v σ N q₀ q k ξ c) ^ 2 / 2) ≤ Mh 0 * |ξ k c| := by
      have hm : -(ξ k c * bridgeShift v σ N q₀ q k ξ c) ≤ |ξ k c| * Mh 0 := calc
        -(ξ k c * bridgeShift v σ N q₀ q k ξ c) ≤ |ξ k c * bridgeShift v σ N q₀ q k ξ c| :=
          neg_le_abs _
        _ = |ξ k c| * |bridgeShift v σ N q₀ q k ξ c| := abs_mul _ _
        _ ≤ |ξ k c| * Mh 0 := mul_le_mul_of_nonneg_left (h0_bd k c) (abs_nonneg _)
      linarith [sq_nonneg (bridgeShift v σ N q₀ q k ξ c)]
    have h2 : Real.exp (Mh 0 * |ξ k c|) ≤ Real.exp (Mh 0 * ξ k c) + Real.exp (-Mh 0 * ξ k c) := by
      rcases le_total 0 (ξ k c) with hp | hn
      · rw [abs_of_nonneg hp]; exact le_add_of_nonneg_right (Real.exp_pos _).le
      · rw [abs_of_nonpos hn, mul_neg, ← neg_mul]
        exact le_add_of_nonneg_left (Real.exp_pos _).le
    exact (Real.exp_le_exp.mpr h1).trans h2
  have hS_bd : ∀ r ≤ j, ‖iteratedFDeriv ℝ r (fun z ↦ -S z ξ) q‖ ≤
      Ks r * (1 + ∑ k : Fin N, ∑ c : Fin 2, |ξ k c|) := fun r _hr ↦ by
    have hhc : ∀ k c, ContDiff ℝ ∞ fun z : STVec ↦ bridgeShift v σ N q₀ z k ξ c := fun k c ↦
      (ContinuousLinearMap.proj c : (Fin 2 → ℝ) →L[ℝ] ℝ).contDiff.comp
        (contDiff_bridgeShift_q v σ N q₀ k ξ)
    have hterm : ∀ k : Fin N, ∀ c : Fin 2,
        ‖iteratedFDeriv ℝ r (fun z : STVec ↦
            ξ k c * bridgeShift v σ N q₀ z k ξ c + (bridgeShift v σ N q₀ z k ξ c) ^ 2 / 2) q‖ ≤
          |ξ k c| * Mh r + CQ r / 2 := fun k c ↦ by
      have h1_cd : ContDiff ℝ ∞ fun z : STVec ↦ ξ k c * bridgeShift v σ N q₀ z k ξ c :=
        contDiff_const.mul (hhc k c)
      have h2_cd : ContDiff ℝ ∞ fun z : STVec ↦ (bridgeShift v σ N q₀ z k ξ c) ^ 2 / 2 :=
        ((hhc k c).pow 2).div_const 2
      change ‖iteratedFDeriv ℝ r
          ((fun z : STVec ↦ ξ k c * bridgeShift v σ N q₀ z k ξ c) +
            fun z : STVec ↦ (bridgeShift v σ N q₀ z k ξ c) ^ 2 / 2) q‖ ≤ _
      rw [iteratedFDeriv_add_apply (h1_cd.contDiffAt.of_le (by simp))
        (h2_cd.contDiffAt.of_le (by simp))]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · change ‖iteratedFDeriv ℝ r (ξ k c • fun z ↦ bridgeShift v σ N q₀ z k ξ c) q‖ ≤ _
        rw [iteratedFDeriv_const_smul_apply ((hhc k c).contDiffAt.of_le (by simp)), norm_smul,
          Real.norm_eq_abs]
        have hc1 := norm_iteratedFDeriv_bridgeShift_coord_le v σ hMh_bd hN q₀ k c ξ q hq r
        exact mul_le_mul_of_nonneg_left (hc1.trans (div_le_self (hMh_nn r) hsqrtN_ge))
          (abs_nonneg _)
      · have hsq_eq : (fun z : STVec ↦ (bridgeShift v σ N q₀ z k ξ c) ^ 2 / 2) =
            (1 / 2 : ℝ) • fun z ↦
              bridgeShift v σ N q₀ z k ξ c * bridgeShift v σ N q₀ z k ξ c := funext fun z ↦ by
          simp [sq]; ring
        rw [hsq_eq, iteratedFDeriv_const_smul_apply
          (((hhc k c).mul (hhc k c)).contDiffAt.of_le (by simp)), norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (by positivity)]
        have hm := norm_iteratedFDeriv_mul_le (hhc k c) (hhc k c) q
          (by simp : (r : ℕ∞ω) ≤ (∞ : ℕ∞ω))
        have hsum_le : ∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) *
              ‖iteratedFDeriv ℝ i (fun z ↦ bridgeShift v σ N q₀ z k ξ c) q‖ *
              ‖iteratedFDeriv ℝ (r - i) (fun z ↦ bridgeShift v σ N q₀ z k ξ c) q‖ ≤ CQ r := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hi1 := (norm_iteratedFDeriv_bridgeShift_coord_le v σ hMh_bd hN q₀ k c ξ q hq i).trans
            (div_le_self (hMh_nn i) hsqrtN_ge)
          have hi2 := (norm_iteratedFDeriv_bridgeShift_coord_le v σ hMh_bd hN q₀ k c ξ q hq
            (r - i)).trans (div_le_self (hMh_nn (r - i)) hsqrtN_ge)
          gcongr
          exact mul_nonneg (Nat.cast_nonneg _) (hMh_nn i)
        calc (1 / 2 : ℝ) * ‖iteratedFDeriv ℝ r (fun z ↦
              bridgeShift v σ N q₀ z k ξ c * bridgeShift v σ N q₀ z k ξ c) q‖
            ≤ (1 / 2 : ℝ) * CQ r := mul_le_mul_of_nonneg_left (hm.trans hsum_le) (by positivity)
          _ = CQ r / 2 := by ring
    have heq_neg : (fun z : STVec ↦ -S z ξ) = -(fun z : STVec ↦ S z ξ) := rfl
    rw [heq_neg, iteratedFDeriv_neg_apply, norm_neg]
    have hS_outer : (fun z : STVec ↦ S z ξ) = fun z ↦ ∑ k : Fin N, (fun w ↦
        ∑ c : Fin 2, (ξ k c * bridgeShift v σ N q₀ w k ξ c +
          (bridgeShift v σ N q₀ w k ξ c) ^ 2 / 2)) z := rfl
    rw [hS_outer, iteratedFDeriv_finsetSum_at' Finset.univ (fun k _ ↦
      (ContDiff.sum fun c _ ↦
        ((contDiff_const.mul (hhc k c)).add (((hhc k c).pow 2).div_const 2))).contDiffAt.of_le
        (by simp))]
    refine (norm_sum_le _ _).trans ?_
    have hinner_sum : ∀ k : Fin N,
        ‖iteratedFDeriv ℝ r (fun w ↦ ∑ c : Fin 2, (ξ k c * bridgeShift v σ N q₀ w k ξ c +
          (bridgeShift v σ N q₀ w k ξ c) ^ 2 / 2)) q‖ ≤
          ∑ c : Fin 2, (|ξ k c| * Mh r + CQ r / 2) := fun k ↦ by
      rw [iteratedFDeriv_finsetSum_at' Finset.univ (fun c _ ↦
        ((contDiff_const.mul (hhc k c)).add (((hhc k c).pow 2).div_const 2)).contDiffAt.of_le
          (by simp))]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ hterm k c)
    calc ∑ k : Fin N, ‖iteratedFDeriv ℝ r (fun w ↦ ∑ c : Fin 2,
          (ξ k c * bridgeShift v σ N q₀ w k ξ c + (bridgeShift v σ N q₀ w k ξ c) ^ 2 / 2)) q‖
        ≤ ∑ k : Fin N, ∑ c : Fin 2, (|ξ k c| * Mh r + CQ r / 2) :=
          Finset.sum_le_sum fun k _ ↦ hinner_sum k
      _ = Mh r * (∑ k : Fin N, ∑ c : Fin 2, |ξ k c|) + (N : ℝ) * 2 * (CQ r / 2) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_fin,
            nsmul_eq_mul]
          ring
      _ ≤ Ks r * (1 + ∑ k : Fin N, ∑ c : Fin 2, |ξ k c|) := by
          have hN_ge : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          have hN1 : (1 : ℝ) ≤ (N : ℝ) * 2 := by linarith
          have hs_nn : 0 ≤ ∑ k : Fin N, ∑ c : Fin 2, |ξ k c| :=
            Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
          have hm1 : Mh r ≤ Ks r := by
            have h1 : Mh r ≤ (N : ℝ) * 2 * Mh r := le_mul_of_one_le_left (hMh_nn r) hN1
            have h2 : (N : ℝ) * 2 * Mh r ≤ Ks r := by
              dsimp only [Ks]; have := hCQ_nn r; nlinarith
            linarith
          have hc1 : (N : ℝ) * 2 * (CQ r / 2) ≤ Ks r := by
            dsimp only [Ks]; have := hMh_nn r; nlinarith
          nlinarith
  have hprod_ge : ∀ k c, 1 ≤ 1 + |ξ k c| := fun k c ↦ by linarith [abs_nonneg (ξ k c)]
  have hsum_le_prod : 1 + ∑ k : Fin N, ∑ c : Fin 2, |ξ k c| ≤
      ∏ k : Fin N, ∏ c : Fin 2, (1 + |ξ k c|) := by
    let x : (Fin N × Fin 2) → ℝ := fun p ↦ |ξ p.1 p.2|
    have h1 := one_add_sum_le_prod_one_add Finset.univ (x := x) (fun p _ ↦ abs_nonneg _)
    rwa [Fintype.sum_prod_type, Fintype.prod_prod_type] at h1
  by_cases hj0 : j = 0
  · subst hj0
    dsimp only
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have heq0 : ∏ k : Fin N, ∏ c : Fin 2, ((1 + |ξ k c|) ^ 0 *
        (Real.exp (Mh 0 * ξ k c) + Real.exp (-Mh 0 * ξ k c))) =
        ∏ k : Fin N, ∏ c : Fin 2, (Real.exp (Mh 0 * ξ k c) + Real.exp (-Mh 0 * ξ k c)) := by
      simp
    rw [heq0]
    have hK1 : 1 ≤ K := by
      dsimp only [K]
      exact le_add_of_nonneg_left (by positivity)
    exact hexp_bound.trans (le_mul_of_one_le_left
      (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity) hK1)
  · have hexp_ca : ContDiffAt ℝ (j : ℕ∞ω) Real.exp (-S q ξ) :=
      (Real.contDiff_exp (n := (∞ : ℕ∞ω))).contDiffAt.of_le (by simp : (j : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    have hS_ca : ContDiffAt ℝ (j : ℕ∞ω) (fun z : STVec ↦ -S z ξ) q :=
      hS_cd.contDiffAt.of_le (by simp : (j : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    have hcomp := iteratedFDeriv_comp (g := Real.exp) (f := fun z : STVec ↦ -S z ξ) (x := q)
      hexp_ca hS_ca le_rfl
    dsimp only
    change ‖iteratedFDeriv ℝ j (Real.exp ∘ fun z ↦ -S z ξ) q‖ ≤ _
    rw [hcomp]
    have htri : ‖∑ c : OrderedFinpartition j,
        (c.compAlongOrderedFinpartitionL ℝ STVec ℝ ℝ)
          (iteratedFDeriv ℝ c.length Real.exp (-S q ξ))
          (fun i ↦ iteratedFDeriv ℝ (c.partSize i) (fun z ↦ -S z ξ) q)‖ ≤
        ∑ c : OrderedFinpartition j,
          ‖iteratedFDeriv ℝ c.length Real.exp (-S q ξ)‖ *
            ∏ i : Fin c.length, ‖iteratedFDeriv ℝ (c.partSize i) (fun z ↦ -S z ξ) q‖ :=
      (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun c _ ↦ c.norm_compAlongOrderedFinpartition_le _ _)
    refine htri.trans ?_
    have hexp_der : ∀ l : ℕ, ‖iteratedFDeriv ℝ l Real.exp (-S q ξ)‖ ≤
        Real.exp 1 * Real.exp (-S q ξ) := fun l ↦ by
      have heq_d : ∀ n : ℕ, iteratedDeriv n Real.exp = Real.exp := fun n ↦ by
        induction n with
        | zero => rfl
        | succ n ih => rw [iteratedDeriv_succ', Real.deriv_exp, ih]
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, heq_d l, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      exact le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_exp zero_le_one)
    have hterm_c : ∀ c : OrderedFinpartition j,
        ‖iteratedFDeriv ℝ c.length Real.exp (-S q ξ)‖ *
          ∏ i : Fin c.length, ‖iteratedFDeriv ℝ (c.partSize i) (fun z ↦ -S z ξ) q‖ ≤
        Real.exp 1 * (Kmax ^ j * (∏ k : Fin N, ∏ c' : Fin 2, (1 + |ξ k c'|) ^ j) *
          ∏ k : Fin N, ∏ c' : Fin 2, (Real.exp (Mh 0 * ξ k c') + Real.exp (-Mh 0 * ξ k c'))) :=
      fun c ↦ by
        have hi_bd : ∀ i : Fin c.length,
            ‖iteratedFDeriv ℝ (c.partSize i) (fun z ↦ -S z ξ) q‖ ≤
              Kmax * ∏ k : Fin N, ∏ c' : Fin 2, (1 + |ξ k c'|) := fun i ↦ by
          have hp_le : c.partSize i ≤ j := c.partSize_le i
          have h1 := hS_bd (c.partSize i) hp_le
          have hKs_le : Ks (c.partSize i) ≤ Kmax := by
            have hs := Finset.single_le_sum (fun r _ ↦ hKs_nn r)
              (Finset.mem_range.mpr (Nat.lt_succ_of_le hp_le))
            dsimp only [Kmax]; linarith
          calc ‖iteratedFDeriv ℝ (c.partSize i) (fun z ↦ -S z ξ) q‖
              ≤ Ks (c.partSize i) * (1 + ∑ k : Fin N, ∑ c' : Fin 2, |ξ k c'|) := h1
            _ ≤ Kmax * ∏ k : Fin N, ∏ c' : Fin 2, (1 + |ξ k c'|) :=
                mul_le_mul hKs_le hsum_le_prod (by positivity) (by positivity)
        have hprod_i : (∏ i : Fin c.length, ‖iteratedFDeriv ℝ (c.partSize i)
            (fun z ↦ -S z ξ) q‖) ≤
            Kmax ^ j * ∏ k : Fin N, ∏ c' : Fin 2, (1 + |ξ k c'|) ^ j := by
          have h1 : (∏ i : Fin c.length, ‖iteratedFDeriv ℝ (c.partSize i)
              (fun z ↦ -S z ξ) q‖) ≤
              (Kmax * ∏ k : Fin N, ∏ c' : Fin 2, (1 + |ξ k c'|)) ^ c.length := by
            calc ∏ i : Fin c.length, ‖iteratedFDeriv ℝ (c.partSize i) (fun z ↦ -S z ξ) q‖
                ≤ ∏ _i : Fin c.length, (Kmax * ∏ k : Fin N, ∏ c' : Fin 2, (1 + |ξ k c'|)) :=
                  Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hi_bd i
              _ = (Kmax * ∏ k : Fin N, ∏ c' : Fin 2, (1 + |ξ k c'|)) ^ c.length := by simp
          have hP_ge : 1 ≤ Kmax * ∏ k : Fin N, ∏ c' : Fin 2, (1 + |ξ k c'|) :=
            one_le_mul_of_one_le_of_one_le hKmax_ge
              ((le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦
                Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).trans hsum_le_prod)
          calc ∏ i : Fin c.length, ‖iteratedFDeriv ℝ (c.partSize i) (fun z ↦ -S z ξ) q‖
              ≤ (Kmax * ∏ k : Fin N, ∏ c' : Fin 2, (1 + |ξ k c'|)) ^ j :=
                h1.trans (pow_le_pow_right₀ hP_ge c.length_le)
            _ = Kmax ^ j * ∏ k : Fin N, ∏ c' : Fin 2, (1 + |ξ k c'|) ^ j := by
                rw [mul_pow, ← Finset.prod_pow]; simp_rw [← Finset.prod_pow]
        calc ‖iteratedFDeriv ℝ c.length Real.exp (-S q ξ)‖ *
              ∏ i : Fin c.length, ‖iteratedFDeriv ℝ (c.partSize i) (fun z ↦ -S z ξ) q‖
            ≤ (Real.exp 1 * Real.exp (-S q ξ)) *
                (Kmax ^ j * ∏ k : Fin N, ∏ c' : Fin 2, (1 + |ξ k c'|) ^ j) :=
              mul_le_mul (hexp_der c.length) hprod_i
                (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
          _ ≤ (Real.exp 1 * ∏ k : Fin N, ∏ c' : Fin 2,
                (Real.exp (Mh 0 * ξ k c') + Real.exp (-Mh 0 * ξ k c'))) *
                (Kmax ^ j * ∏ k : Fin N, ∏ c' : Fin 2, (1 + |ξ k c'|) ^ j) := by
              gcongr
          _ = Real.exp 1 * (Kmax ^ j * (∏ k : Fin N, ∏ c' : Fin 2, (1 + |ξ k c'|) ^ j) *
                ∏ k : Fin N, ∏ c' : Fin 2,
                  (Real.exp (Mh 0 * ξ k c') + Real.exp (-Mh 0 * ξ k c'))) := by ring
    have hexp_j : Real.exp 1 ≤ Real.exp (j : ℝ) :=
      Real.exp_le_exp.mpr (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj0)
    calc ∑ c : OrderedFinpartition j,
          ‖iteratedFDeriv ℝ c.length Real.exp (-S q ξ)‖ *
            ∏ i : Fin c.length, ‖iteratedFDeriv ℝ (c.partSize i) (fun z ↦ -S z ξ) q‖
        ≤ ∑ _c : OrderedFinpartition j,
            Real.exp 1 * (Kmax ^ j * (∏ k : Fin N, ∏ c' : Fin 2, (1 + |ξ k c'|) ^ j) *
              ∏ k : Fin N, ∏ c' : Fin 2,
                (Real.exp (Mh 0 * ξ k c') + Real.exp (-Mh 0 * ξ k c'))) :=
          Finset.sum_le_sum fun c _ ↦ hterm_c c
      _ = ((Fintype.card (OrderedFinpartition j) : ℝ) * Real.exp 1 * Kmax ^ j) *
            ((∏ k : Fin N, ∏ c' : Fin 2, (1 + |ξ k c'|) ^ j) *
              ∏ k : Fin N, ∏ c' : Fin 2,
                (Real.exp (Mh 0 * ξ k c') + Real.exp (-Mh 0 * ξ k c'))) := by
          simp [Finset.card_univ]; ring
      _ ≤ K * ((∏ k : Fin N, ∏ c' : Fin 2, (1 + |ξ k c'|) ^ j) *
            ∏ k : Fin N, ∏ c' : Fin 2,
              (Real.exp (Mh 0 * ξ k c') + Real.exp (-Mh 0 * ξ k c'))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          dsimp only [K]
          have : (Fintype.card (OrderedFinpartition j) : ℝ) * Real.exp 1 * Kmax ^ j ≤
              (Fintype.card (OrderedFinpartition j) : ℝ) * Real.exp (j : ℝ) * Kmax ^ j := by
            gcongr
          linarith
      _ = K * ∏ k : Fin N, ∏ c' : Fin 2,
            ((1 + |ξ k c'|) ^ j * (Real.exp (Mh 0 * ξ k c') + Real.exp (-Mh 0 * ξ k c'))) := by
          congr 1
          simp_rw [← Finset.prod_mul_distrib]

end LinearBridgeGirsanov

end Papers.arxiv_2106_00953
