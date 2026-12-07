module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohamad T. Shahab and Daniel E. Miller, "Model Reference Adaptive Control with Linear-like
Closed-loop Behavior", arXiv:2109.10611 (v2), https://arxiv.org/abs/2109.10611. Original paper
copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2109_10611.ExogConvolution
public import Papers.arxiv_2109_10611.GoodRunHelpers
public import Papers.arxiv_2109_10611.SpectralBounds
import Papers.arxiv_2109_10611.BetterModel
import Papers.arxiv_2109_10611.CrudeModel
import Papers.arxiv_2109_10611.EstimatorControl
import Papers.arxiv_2109_10611.GoodModel
import Papers.arxiv_2109_10611.Perturbation
import Papers.arxiv_2109_10611.Setup

/-!
# Section IV (Case 2): Uniform Exponential and Convolution Bound on Good Runs

This module formalizes the inner-interval perturbation sum estimate, the
Kreisselmeier LTV transition bound, and the uniform
Case 2 interval bound `exists_goodRun_threshold_and_bound`
across any contiguous interval $[k_a, k_b)$ contained in $S_{\mathrm{good}}$ for Theorem 1 of Shahab
and Miller (`arXiv:2109.10611v2`).

## Main declarations

- `Papers.arxiv_2109_10611.exists_goodRun_threshold_and_bound`: existence of threshold
  $\mathfrak{v} \in (0, 1]$ and constant $C_{\mathrm{good}} \ge 1$ bounding $\|\phi(t)\|$ across
  any contiguous interval $[k_a, k_b)$ contained in $S_{\mathrm{good}}$.

## Source correspondence

- Section IV, Proof of Theorem 1 (lines 1481–1836):
  `Papers.arxiv_2109_10611.exists_goodRun_threshold_and_bound`.

## Formalization notes

None (in Case 2, using the inner interval right endpoint $k_b - d - 2$ guarantees that every
shifted index $s - d + 1$ with $s \in [\tau + 2, t + d]$ lies strictly inside $[k_a, k_b)$ for all
$d \ge 1$).
-/

public section

open Filter Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator RealInnerProductSpace Topology

namespace Papers.arxiv_2109_10611

/-! ### Part 1: Inner Good-Run Perturbation & Transition Bounds -/

private lemma goodRun_delta_sum_bound {n m d n' : ℕ} (hd : 1 ≤ d) (hn' : 1 ≤ n') (hn'n : n' ≤ n)
    (θ : PlantParams n m) (ref : RefModelParams n' d)
    {S : Set (EuclideanSpace ℝ (Fin (n + m + d)))} (δ : WithTop ℝ)
    (hSne : S.Nonempty) (hScl : IsClosed S) (hScv : Convex ℝ S) (hSbdd : Bornology.IsBounded S)
    {t₀ : ℤ} {θ₀ : EuclideanSpace ℝ (Fin (n + m + d))}
    {y yStar u w : ℤ → ℝ} {θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))}
    (hθ₀ : θ₀ ∈ S) (hθ_pred : predictorParam θ ref ∈ S)
    (hcl_plant : ∀ s ≥ t₀ - d + 2, SatisfiesPlant d θ y u w s)
    (hest : SatisfiesEstimator S δ ref t₀ θ₀ y u θHat)
    {c₂ v : ℝ} (hc₂ : 1 ≤ c₂) (hv0 : 0 < v) (hv1 : v ≤ 1)
    (hΔ_pt : ∀ s ≥ t₀,
      matOpNorm (betterDeltaMat hd hn' S δ θ ref y yStar u θHat s) ≤
        c₂ * ∑ q ∈ Finset.Icc 2 (d + 1), ‖estimatorUpdateVec S δ ref y u θHat (s + q)‖)
    {k_a k_b : ℤ} (hka : t₀ ≤ k_a)
    (hgood_int : ∀ j ∈ Finset.Ico k_a k_b,
      isGoodPoint (n := n) (m := m) (d := d) ref θ y u w v j)
    {τ u_hi : ℤ} (hτL : k_a + d + 1 ≤ τ) (hτu : τ < u_hi) (huR : u_hi ≤ k_b - d - 2) :
    let γ₃ := (d : ℝ) ^ 3 * c₂ * (Real.sqrt (8 * setNorm S ^ 2 + 4 * ((d : ℝ) - 1)) + 2)
    ∑ j ∈ Finset.Ico τ u_hi,
      ‖(Matrix.toEuclideanLin
          (betterDeltaMat hd hn' S δ θ ref y yStar u θHat j)).toContinuousLinearMap‖ ≤
      0 + γ₃ * Real.sqrt ((u_hi - τ : ℤ) : ℝ) +
        (γ₃ * Real.sqrt v) * ((u_hi - τ : ℤ) : ℝ) := by
  classical
  intro γ₃
  set R_S : ℝ := setNorm S
  have h1 : ∑ j ∈ Finset.Ico τ u_hi,
        matOpNorm (betterDeltaMat hd hn' S δ θ ref y yStar u θHat j) ≤
      ∑ j ∈ Finset.Ico τ u_hi,
        c₂ * ∑ q ∈ Finset.Icc 2 (d + 1),
          ‖estimatorUpdateVec S δ ref y u θHat (j + q)‖ :=
    Finset.sum_le_sum fun j hj ↦ hΔ_pt j (by have := (Finset.mem_Ico.mp hj).1; omega)
  let S_nu := Finset.Ico (τ + 2) (u_hi + d + 1)
  have hswap_nu :
      ∑ j ∈ Finset.Ico τ u_hi,
        c₂ * ∑ q ∈ Finset.Icc 2 (d + 1),
          ‖estimatorUpdateVec S δ ref y u θHat (j + q)‖ ≤
      (d : ℝ) * c₂ * ∑ s ∈ S_nu, ‖estimatorUpdateVec S δ ref y u θHat s‖ := by
    rw [← Finset.mul_sum, Finset.mul_sum]
    have hcomm :
        ∑ j ∈ Finset.Ico τ u_hi, ∑ q ∈ Finset.Icc 2 (d + 1),
          ‖estimatorUpdateVec S δ ref y u θHat (j + q)‖ =
        ∑ s ∈ S_nu,
          ((Finset.Icc 2 (d + 1)).filter (fun q : ℕ ↦ s - (q : ℤ) ∈ Finset.Ico τ u_hi)).card *
            ‖estimatorUpdateVec S δ ref y u θHat s‖ := by
      have hlift :
          ∑ j ∈ Finset.Ico τ u_hi, ∑ q ∈ Finset.Icc 2 (d + 1),
            ‖estimatorUpdateVec S δ ref y u θHat (j + q)‖ =
          ∑ j ∈ Finset.Ico τ u_hi, ∑ s ∈ S_nu,
            if ∃ q ∈ Finset.Icc 2 (d + 1), j + (q : ℤ) = s then
              ‖estimatorUpdateVec S δ ref y u θHat s‖
            else 0 := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_ico := Finset.mem_Ico.mp hj
        have himg_eq :
            ∑ q ∈ Finset.Icc 2 (d + 1), ‖estimatorUpdateVec S δ ref y u θHat (j + q)‖ =
            ∑ s ∈ (Finset.Icc 2 (d + 1)).image (fun q : ℕ ↦ j + (q : ℤ)),
              ‖estimatorUpdateVec S δ ref y u θHat s‖ :=
          (Finset.sum_image (f := fun s ↦ ‖estimatorUpdateVec S δ ref y u θHat s‖)
            (fun a _ b _ hab ↦ by omega)).symm
        have hsub : (Finset.Icc 2 (d + 1)).image (fun q : ℕ ↦ j + (q : ℤ)) ⊆ S_nu := by
          intro s hs
          rcases Finset.mem_image.mp hs with ⟨q, hq, rfl⟩
          have hq' := Finset.mem_Icc.mp hq
          exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        rw [himg_eq]
        calc
          ∑ s ∈ (Finset.Icc 2 (d + 1)).image (fun q : ℕ ↦ j + (q : ℤ)),
              ‖estimatorUpdateVec S δ ref y u θHat s‖
            = ∑ s ∈ (Finset.Icc 2 (d + 1)).image (fun q : ℕ ↦ j + (q : ℤ)),
                if ∃ q ∈ Finset.Icc 2 (d + 1), j + (q : ℤ) = s then
                  ‖estimatorUpdateVec S δ ref y u θHat s‖ else 0 := by
                refine Finset.sum_congr rfl fun s hs ↦ ?_
                rcases Finset.mem_image.mp hs with ⟨q, hq, rfl⟩
                split_ifs with hnot
                · rfl
                · exact False.elim (hnot ⟨q, hq, rfl⟩)
          _ = ∑ s ∈ S_nu,
                if ∃ q ∈ Finset.Icc 2 (d + 1), j + (q : ℤ) = s then
                  ‖estimatorUpdateVec S δ ref y u θHat s‖ else 0 := by
                refine Finset.sum_subset hsub fun s _ hs_not ↦ ?_
                split_ifs with hex
                · rcases hex with ⟨q, hq, rfl⟩
                  exact False.elim (hs_not (Finset.mem_image.mpr ⟨q, hq, rfl⟩))
                · rfl
      rw [hlift, Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hfilter_eq :
          (Finset.Ico τ u_hi).filter (fun j ↦ ∃ q ∈ Finset.Icc 2 (d + 1), j + (q : ℤ) = s) =
          ((Finset.Icc 2 (d + 1)).filter (fun q : ℕ ↦ s - (q : ℤ) ∈ Finset.Ico τ u_hi)).image
            (fun q : ℕ ↦ s - (q : ℤ)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_Icc]
        constructor
        · rintro ⟨hj, q, ⟨hq1, hq2⟩, rfl⟩
          exact ⟨q, ⟨⟨hq1, hq2⟩, by omega, by omega⟩, by omega⟩
        · rintro ⟨q, ⟨⟨hq1, hq2⟩, h1, h2⟩, rfl⟩
          exact ⟨⟨h1, h2⟩, q, ⟨hq1, hq2⟩, by omega⟩
      have hfilt_sum :
          ∑ j ∈ Finset.Ico τ u_hi,
            (if ∃ q ∈ Finset.Icc 2 (d + 1), j + (q : ℤ) = s then
              ‖estimatorUpdateVec S δ ref y u θHat s‖ else 0) =
          ∑ _j ∈ (Finset.Ico τ u_hi).filter
            (fun j ↦ ∃ q ∈ Finset.Icc 2 (d + 1), j + (q : ℤ) = s),
            ‖estimatorUpdateVec S δ ref y u θHat s‖ :=
        (Finset.sum_filter
          (fun j ↦ ∃ q ∈ Finset.Icc 2 (d + 1), j + (q : ℤ) = s)
          (fun _ ↦ ‖estimatorUpdateVec S δ ref y u θHat s‖)).symm
      rw [hfilt_sum, hfilter_eq, Finset.sum_const, Finset.card_image_of_injective _
        (fun a b hab ↦ by omega), nsmul_eq_mul]
    rw [← Finset.mul_sum, hcomm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    have hcard_le : ((Finset.Icc 2 (d + 1)).filter
        (fun q : ℕ ↦ s - (q : ℤ) ∈ Finset.Ico τ u_hi)).card ≤ d := by
      have hc := Finset.card_filter_le (Finset.Icc 2 (d + 1))
        (fun q : ℕ ↦ s - (q : ℤ) ∈ Finset.Ico τ u_hi)
      rw [Nat.card_Icc] at hc
      omega
    have hcard_real : (((Finset.Icc 2 (d + 1)).filter
        (fun q : ℕ ↦ s - (q : ℤ) ∈ Finset.Ico τ u_hi)).card : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast hcard_le
    calc
      c₂ * ((((Finset.Icc 2 (d + 1)).filter
          (fun q : ℕ ↦ s - (q : ℤ) ∈ Finset.Ico τ u_hi)).card : ℝ) *
          ‖estimatorUpdateVec S δ ref y u θHat s‖)
        ≤ c₂ * ((d : ℝ) * ‖estimatorUpdateVec S δ ref y u θHat s‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hcard_real (norm_nonneg _)) (by linarith)
      _ = (d : ℝ) * c₂ * ‖estimatorUpdateVec S δ ref y u θHat s‖ := by ring
  let K_len : ℕ := (u_hi - τ).toNat
  have hKlen_pos : 1 ≤ K_len := by dsimp [K_len]; omega
  have hKlen_real : ((u_hi - τ : ℤ) : ℝ) = (K_len : ℝ) := by
    have : u_hi - τ = (K_len : ℤ) := by dsimp [K_len]; omega
    exact_mod_cast this
  have hSnu_card : S_nu.card ≤ d * K_len := by
    dsimp [S_nu]
    rw [Int.card_Ico]
    have h1 : (u_hi + (d : ℤ) + 1 - (τ + 2)).toNat = K_len + (d - 1) := by dsimp [K_len]; omega
    rw [h1]
    have hd_eq : (d - 1) + 1 = d := by omega
    have hk_eq : (K_len - 1) + 1 = K_len := by omega
    nlinarith
  have hprop1_nu := sum_norm_estimatorUpdateVec_sq_le hd hn'n hSne hScl hScv
    hSbdd hθ₀ hθ_pred hest (τ := τ + 2) (t := u_hi + d + 1)
    (by omega) (by omega)
    (fun j hj k hk ↦ hcl_plant (j + 1 - k) (by have := (Finset.mem_Ico.mp hj).1; omega))
  have hgood_sum :
      ∑ s ∈ S_nu, deadzoneSwitch S δ ref y u θHat s *
        (filteredDisturbance θ ref w (s - d + 1) ^ 2 /
          ‖regressorVec n m d y u (s - d + 1)‖ ^ 2) ≤
      ((d : ℝ) - 1) + v * (K_len : ℝ) := by
    have hterm_v : ∀ s ∈ S_nu,
        deadzoneSwitch S δ ref y u θHat s *
          (filteredDisturbance θ ref w (s - d + 1) ^ 2 /
            ‖regressorVec n m d y u (s - d + 1)‖ ^ 2) ≤ v := by
      intro s hs
      have hs_ico := Finset.mem_Ico.mp hs
      have hmem_good : s - (d : ℤ) + 1 ∈ Finset.Ico k_a k_b :=
        Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hgp := hgood_int (s - (d : ℤ) + 1) hmem_good
      have hφ_pos : 0 < ‖regressorVec n m d y u (s - d + 1)‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr hgp.1)
      have hdiv_le : filteredDisturbance θ ref w (s - d + 1) ^ 2 /
          ‖regressorVec n m d y u (s - d + 1)‖ ^ 2 ≤ v :=
        (div_le_iff₀ hφ_pos).mpr hgp.2.le
      calc
        deadzoneSwitch S δ ref y u θHat s *
            (filteredDisturbance θ ref w (s - d + 1) ^ 2 /
              ‖regressorVec n m d y u (s - d + 1)‖ ^ 2)
          ≤ 1 * v := mul_le_mul (deadzoneSwitch_le_one S δ ref y u θHat s)
              hdiv_le (by positivity) zero_le_one
        _ = v := one_mul v
    refine (Finset.sum_le_sum hterm_v).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_nu : (S_nu.card : ℝ) ≤ ((d : ℝ) - 1) + (K_len : ℝ) := by
      have hc : S_nu.card ≤ (d - 1) + K_len := by
        dsimp [S_nu]
        rw [Int.card_Ico]
        dsimp [K_len]
        omega
      have hc' : (S_nu.card : ℝ) ≤ (((d - 1 + K_len : ℕ) : ℝ)) := by exact_mod_cast hc
      have hcast_sub : (((d - 1 : ℕ) : ℝ)) = (d : ℝ) - 1 := by
        simpa using (Nat.cast_sub hd : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - ((1 : ℕ) : ℝ))
      push_cast at hc'
      rw [hcast_sub] at hc'
      linarith
    have hd_sub_nn : (0 : ℝ) ≤ (d : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hK_nn : (0 : ℝ) ≤ (K_len : ℝ) := by positivity
    calc
      (S_nu.card : ℝ) * v ≤ (((d : ℝ) - 1) + (K_len : ℝ)) * v :=
        mul_le_mul_of_nonneg_right hcard_nu hv0.le
      _ = ((d : ℝ) - 1) * v + v * (K_len : ℝ) := by ring
      _ ≤ ((d : ℝ) - 1) * 1 + v * (K_len : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left hv1 hd_sub_nn) le_rfl
      _ = ((d : ℝ) - 1) + v * (K_len : ℝ) := by ring
  have hsq_nu : ∑ s ∈ S_nu, ‖estimatorUpdateVec S δ ref y u θHat s‖ ^ 2 ≤
      (8 * R_S ^ 2 + 4 * ((d : ℝ) - 1)) + 4 * v * (K_len : ℝ) := by
    change ∑ s ∈ Finset.Ico (τ + 2) (u_hi + d + 1), _ ≤ _ at hprop1_nu
    dsimp [S_nu] at hgood_sum ⊢
    linarith
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hcs_nu : (∑ s ∈ S_nu, ‖estimatorUpdateVec S δ ref y u θHat s‖) ^ 2 ≤
      ((d : ℝ) ^ 2 * (K_len : ℝ)) *
        ((8 * R_S ^ 2 + 4 * ((d : ℝ) - 1)) + 4 * v * (K_len : ℝ)) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S_nu (fun _ ↦ (1 : ℝ))
      (fun s ↦ ‖estimatorUpdateVec S δ ref y u θHat s‖)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hcard_le2 : (S_nu.card : ℝ) ≤ (d : ℝ) ^ 2 * (K_len : ℝ) := by
      have hc1 : (S_nu.card : ℝ) ≤ (d : ℝ) * (K_len : ℝ) := by exact_mod_cast hSnu_card
      nlinarith [show (0 : ℝ) ≤ (K_len : ℝ) by positivity]
    have hA_nn : 0 ≤ (8 * R_S ^ 2 + 4 * ((d : ℝ) - 1)) + 4 * v * (K_len : ℝ) := by positivity
    exact hcs.trans (mul_le_mul hcard_le2 hsq_nu (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (by positivity))
  have hsqrt_nu : ∑ s ∈ S_nu, ‖estimatorUpdateVec S δ ref y u θHat s‖ ≤
      (d : ℝ) * Real.sqrt (K_len : ℝ) *
        (Real.sqrt (8 * R_S ^ 2 + 4 * ((d : ℝ) - 1)) +
          2 * Real.sqrt v * Real.sqrt (K_len : ℝ)) := by
    have hA_nn : 0 ≤ 8 * R_S ^ 2 + 4 * ((d : ℝ) - 1) := by nlinarith
    have hB_nn : 0 ≤ 4 * v * (K_len : ℝ) := by positivity
    have hsqrt_split : Real.sqrt ((8 * R_S ^ 2 + 4 * ((d : ℝ) - 1)) + 4 * v * (K_len : ℝ)) ≤
        Real.sqrt (8 * R_S ^ 2 + 4 * ((d : ℝ) - 1)) + 2 * Real.sqrt v * Real.sqrt (K_len : ℝ) := by
      have h1 : Real.sqrt ((8 * R_S ^ 2 + 4 * ((d : ℝ) - 1)) + 4 * v * (K_len : ℝ)) ≤
          Real.sqrt (8 * R_S ^ 2 + 4 * ((d : ℝ) - 1)) + Real.sqrt (4 * v * (K_len : ℝ)) := by
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        nlinarith [Real.sq_sqrt hA_nn, Real.sq_sqrt hB_nn,
          Real.sqrt_nonneg (8 * R_S ^ 2 + 4 * ((d : ℝ) - 1)),
          Real.sqrt_nonneg (4 * v * (K_len : ℝ))]
      have h4 : Real.sqrt (4 * v * (K_len : ℝ)) = 2 * Real.sqrt v * Real.sqrt (K_len : ℝ) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    have hprod_sqrt : Real.sqrt (((d : ℝ) ^ 2 * (K_len : ℝ)) *
        ((8 * R_S ^ 2 + 4 * ((d : ℝ) - 1)) + 4 * v * (K_len : ℝ))) =
        (d : ℝ) * Real.sqrt (K_len : ℝ) *
          Real.sqrt ((8 * R_S ^ 2 + 4 * ((d : ℝ) - 1)) + 4 * v * (K_len : ℝ)) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by linarith)]
    have h1 := Real.sqrt_le_sqrt hcs_nu
    rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _), hprod_sqrt] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hsqrt_split (by positivity))
  have hsqK_sq : Real.sqrt (K_len : ℝ) * Real.sqrt (K_len : ℝ) = (K_len : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  calc
    ∑ j ∈ Finset.Ico τ u_hi,
        ‖(Matrix.toEuclideanLin
            (betterDeltaMat hd hn' S δ θ ref y yStar u θHat j)).toContinuousLinearMap‖
      ≤ (d : ℝ) * c₂ * ∑ s ∈ S_nu, ‖estimatorUpdateVec S δ ref y u θHat s‖ := h1.trans hswap_nu
    _ ≤ (d : ℝ) * c₂ * ((d : ℝ) * Real.sqrt (K_len : ℝ) *
          (Real.sqrt (8 * R_S ^ 2 + 4 * ((d : ℝ) - 1)) +
            2 * Real.sqrt v * Real.sqrt (K_len : ℝ))) :=
        mul_le_mul_of_nonneg_left hsqrt_nu (by positivity)
    _ = (d : ℝ) ^ 2 * c₂ * Real.sqrt (8 * R_S ^ 2 + 4 * ((d : ℝ) - 1)) * Real.sqrt (K_len : ℝ) +
          (d : ℝ) ^ 2 * c₂ * 2 * Real.sqrt v *
            (Real.sqrt (K_len : ℝ) * Real.sqrt (K_len : ℝ)) := by ring
    _ ≤ (d : ℝ) ^ 3 * c₂ * (Real.sqrt (8 * R_S ^ 2 + 4 * ((d : ℝ) - 1)) + 2) *
          Real.sqrt (K_len : ℝ) +
          (d : ℝ) ^ 3 * c₂ * (Real.sqrt (8 * R_S ^ 2 + 4 * ((d : ℝ) - 1)) + 2) *
            Real.sqrt v * (K_len : ℝ) := by
        rw [hsqK_sq]
        have hc₂_pos : 0 < c₂ := by linarith
        have hsq_nn : 0 ≤ Real.sqrt (8 * R_S ^ 2 + 4 * ((d : ℝ) - 1)) := Real.sqrt_nonneg _
        have h2_le : (2 : ℝ) ≤ Real.sqrt (8 * R_S ^ 2 + 4 * ((d : ℝ) - 1)) + 2 := by linarith
        have hd_pow : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 3 := by nlinarith
        have hd2c : (d : ℝ) ^ 2 * c₂ ≤ (d : ℝ) ^ 3 * c₂ :=
          mul_le_mul_of_nonneg_right hd_pow hc₂_pos.le
        have hcoef_a : (d : ℝ) ^ 2 * c₂ * Real.sqrt (8 * R_S ^ 2 + 4 * ((d : ℝ) - 1)) ≤
            (d : ℝ) ^ 3 * c₂ * (Real.sqrt (8 * R_S ^ 2 + 4 * ((d : ℝ) - 1)) + 2) := by
          nlinarith
        have hcoef_b : (d : ℝ) ^ 2 * c₂ * 2 ≤
            (d : ℝ) ^ 3 * c₂ * (Real.sqrt (8 * R_S ^ 2 + 4 * ((d : ℝ) - 1)) + 2) := by
          calc
            (d : ℝ) ^ 2 * c₂ * 2 ≤ (d : ℝ) ^ 3 * c₂ * 2 :=
              mul_le_mul_of_nonneg_right hd2c (by norm_num)
            _ ≤ (d : ℝ) ^ 3 * c₂ * (Real.sqrt (8 * R_S ^ 2 + 4 * ((d : ℝ) - 1)) + 2) :=
              mul_le_mul_of_nonneg_left h2_le (by positivity)
        exact add_le_add
          (mul_le_mul_of_nonneg_right hcoef_a (Real.sqrt_nonneg _))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef_b (Real.sqrt_nonneg _))
            (by positivity))
    _ = 0 + γ₃ * Real.sqrt ((u_hi - τ : ℤ) : ℝ) +
          (γ₃ * Real.sqrt v) * ((u_hi - τ : ℤ) : ℝ) := by
        rw [hKlen_real]
        dsimp [γ₃, R_S]
        ring

private lemma goodRun_mid_augRegressorVec_bound {n m d n' : ℕ} (hd : 1 ≤ d) (hn' : 1 ≤ n')
    (hn'n : n' ≤ n) (θ : PlantParams n m) (ref : RefModelParams n' d)
    {S : Set (EuclideanSpace ℝ (Fin (n + m + d)))} (δ : WithTop ℝ)
    (hSne : S.Nonempty) (hScl : IsClosed S) (hScv : Convex ℝ S) (hSbdd : Bornology.IsBounded S)
    {t₀ : ℤ} {θ₀ : EuclideanSpace ℝ (Fin (n + m + d))}
    {y yStar u r w : ℤ → ℝ} {θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))}
    (hθ₀ : θ₀ ∈ S) (hθ_pred : predictorParam θ ref ∈ S)
    (hcl_plant : ∀ s ≥ t₀ - d + 2, SatisfiesPlant d θ y u w s)
    (hest : SatisfiesEstimator S δ ref t₀ θ₀ y u θHat)
    {c₂ v γ₄ σ_y lam C_env : ℝ}
    (hc₂ : 1 ≤ c₂) (hv1 : v ≤ 1) (hγ₄ : 1 ≤ γ₄)
    (hσy0 : 0 < σ_y) (hσy_lt : σ_y < lam) (hCenv : 0 < C_env)
    (hbetter : ∀ s ≥ t₀,
      augRegressorVec n m d n' y yStar u (s + 1) =
        matMulVec (augGoodModelMat θ ref + betterDeltaMat hd hn' S δ θ ref y yStar u θHat s)
            (augRegressorVec n m d n' y yStar u s) +
          betterExogVec hd hn' S δ θ ref y yStar u w θHat s ∧
      matOpNorm (betterDeltaMat hd hn' S δ θ ref y yStar u θHat s) ≤
        c₂ * ∑ q ∈ Finset.Icc 2 (d + 1), ‖estimatorUpdateVec S δ ref y u θHat (s + q)‖ ∧
      ‖betterExogVec hd hn' S δ θ ref y yStar u w θHat s‖ ≤
        c₂ * (1 + ∑ q ∈ Finset.Icc 2 (d + 1),
            ‖estimatorUpdateVec S δ ref y u θHat (s + q)‖) *
          exogEnvelope θ ref yStar w s)
    (henv_c : ∀ s : ℤ, t₀ - 1 ≤ s → exogEnvelope θ ref yStar w s ≤
      C_env * exogConvSum r w t₀ (s + d + max 3 (d + 1)) σ_y)
    {k_a k_b : ℤ} (hka : t₀ ≤ k_a)
    (hgood_int : ∀ j ∈ Finset.Ico k_a k_b,
      isGoodPoint (n := n) (m := m) (d := d) ref θ y u w v j)
    (htrans_inst : ∀ τ u_hi : ℤ, k_a + d + 1 ≤ τ → τ ≤ u_hi → u_hi ≤ k_b - d - 2 →
      matOpNorm (stateTransitionMatrix
        (fun s ↦ augGoodModelMat θ ref + betterDeltaMat hd hn' S δ θ ref y yStar u θHat s)
        u_hi τ) ≤ γ₄ * lam ^ (u_hi - τ).toNat)
    {u_mid : ℤ} (hu_lo : k_a + d + 1 ≤ u_mid) (hu_hi : u_mid ≤ k_b - d - 2) :
    let γ₅ := c₂ * (1 + (d : ℝ) * Real.sqrt (8 * setNorm S ^ 2 + 4 * (d : ℝ)))
    let C_mid := γ₄ * (1 + γ₅ * (C_env / (lam - σ_y)))
    ‖augRegressorVec n m d n' y yStar u u_mid‖ ≤
      C_mid * lam ^ (u_mid - (k_a + d + 1)).toNat *
          ‖augRegressorVec n m d n' y yStar u (k_a + d + 1)‖ +
        C_mid * exogConvSum r w t₀ (u_mid + d + max 3 (d + 1)) lam := by
  intro γ₅ C_mid
  set R_S : ℝ := setNorm S
  let k_L : ℤ := k_a + d + 1
  let k_R : ℤ := k_b - d - 2
  let D : ℕ := max 3 (d + 1)
  have hγ₅_pos : 0 < γ₅ := by
    have : 0 ≤ (d : ℝ) * Real.sqrt (8 * R_S ^ 2 + 4 * (d : ℝ)) := by positivity
    dsimp [γ₅]
    nlinarith
  have heta_bound : ∀ s ∈ Finset.Ico k_L k_R,
      ‖betterExogVec hd hn' S δ θ ref y yStar u w θHat s‖ ≤
        γ₅ * exogEnvelope θ ref yStar w s := by
    intro s hs
    have hs_ico := Finset.mem_Ico.mp hs
    have hbb := (hbetter s (by dsimp [k_L] at hs_ico; omega)).2.2
    have hprop1_s := sum_norm_estimatorUpdateVec_sq_le hd hn'n hSne hScl hScv
      hSbdd hθ₀ hθ_pred hest (τ := s + 2) (t := s + d + 2)
      (by dsimp [k_L] at hs_ico; omega) (by omega)
      (fun j hj k hk ↦ hcl_plant (j + 1 - k) (by
        have := (Finset.mem_Ico.mp hj).1; dsimp [k_L] at hs_ico; omega))
    have hsum_v :
        ∑ j ∈ Finset.Ico (s + 2) (s + d + 2),
          deadzoneSwitch S δ ref y u θHat j *
            (filteredDisturbance θ ref w (j - d + 1) ^ 2 /
              ‖regressorVec n m d y u (j - d + 1)‖ ^ 2) ≤ (d : ℝ) := by
      have hterm_1 : ∀ j ∈ Finset.Ico (s + 2) (s + d + 2),
          deadzoneSwitch S δ ref y u θHat j *
            (filteredDisturbance θ ref w (j - d + 1) ^ 2 /
              ‖regressorVec n m d y u (j - d + 1)‖ ^ 2) ≤ 1 := by
        intro j hj
        have hj_ico := Finset.mem_Ico.mp hj
        have hmem_good : j - (d : ℤ) + 1 ∈ Finset.Ico k_a k_b :=
          Finset.mem_Ico.mpr ⟨by dsimp [k_L] at hs_ico; omega, by dsimp [k_R] at hs_ico; omega⟩
        have hgp := hgood_int (j - (d : ℤ) + 1) hmem_good
        have hφ_pos : 0 < ‖regressorVec n m d y u (j - d + 1)‖ ^ 2 :=
          sq_pos_of_pos (norm_pos_iff.mpr hgp.1)
        have hdiv_le : filteredDisturbance θ ref w (j - d + 1) ^ 2 /
            ‖regressorVec n m d y u (j - d + 1)‖ ^ 2 ≤ v :=
          (div_le_iff₀ hφ_pos).mpr hgp.2.le
        exact (mul_le_mul (deadzoneSwitch_le_one S δ ref y u θHat j) (hdiv_le.trans hv1)
          (by positivity) zero_le_one).trans_eq (one_mul 1)
      refine (Finset.sum_le_sum hterm_1).trans ?_
      rw [Finset.sum_const, Int.card_Ico, nsmul_eq_mul, mul_one]
      have hc : (s + (d : ℤ) + 2 - (s + 2)).toNat = d := by omega
      exact_mod_cast (le_of_eq hc)
    have hnu_each : ∀ q ∈ Finset.Icc 2 (d + 1),
        ‖estimatorUpdateVec S δ ref y u θHat (s + q)‖ ≤
          Real.sqrt (8 * R_S ^ 2 + 4 * (d : ℝ)) := by
      intro q hq
      have hq_icc := Finset.mem_Icc.mp hq
      have hmem_ico : s + (q : ℤ) ∈ Finset.Ico (s + 2) (s + d + 2) :=
        Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hsing := Finset.single_le_sum
        (f := fun r ↦ ‖estimatorUpdateVec S δ ref y u θHat r‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) hmem_ico
      have hsq_le : ‖estimatorUpdateVec S δ ref y u θHat (s + q)‖ ^ 2 ≤
          8 * R_S ^ 2 + 4 * (d : ℝ) := by linarith
      have h1 := Real.sqrt_le_sqrt hsq_le
      rwa [Real.sqrt_sq (norm_nonneg _)] at h1
    have hsum_q : ∑ q ∈ Finset.Icc 2 (d + 1),
        ‖estimatorUpdateVec S δ ref y u θHat (s + q)‖ ≤
        (d : ℝ) * Real.sqrt (8 * R_S ^ 2 + 4 * (d : ℝ)) := by
      refine (Finset.sum_le_sum hnu_each).trans ?_
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      have hc : ((d + 1 + 1 - 2 : ℕ) : ℝ) = (d : ℝ) := by
        have : d + 1 + 1 - 2 = d := by omega
        exact_mod_cast this
      rw [hc]
    refine hbb.trans (mul_le_mul_of_nonneg_right ?_ (exogEnvelope_nonneg _ _ _ _ s))
    dsimp [γ₅]
    nlinarith
  have hduh := ltv_duhamel_solution
    (fun s ↦ augGoodModelMat θ ref + betterDeltaMat hd hn' S δ θ ref y yStar u θHat s)
    (augRegressorVec n m d n' y yStar u)
    (fun s ↦ betterExogVec hd hn' S δ θ ref y yStar u w θHat s)
    hu_lo (fun s hs ↦ (hbetter s (by
      have hs_lo := (Finset.mem_Ico.mp hs).1
      omega)).1)
  have hm_init :
      ‖matMulVec (stateTransitionMatrix
          (fun s ↦ augGoodModelMat θ ref + betterDeltaMat hd hn' S δ θ ref y yStar u θHat s)
          u_mid k_L) (augRegressorVec n m d n' y yStar u k_L)‖ ≤
      γ₄ * lam ^ (u_mid - k_L).toNat * ‖augRegressorVec n m d n' y yStar u k_L‖ := by
    calc
      _ ≤ matOpNorm (stateTransitionMatrix
            (fun s ↦ augGoodModelMat θ ref + betterDeltaMat hd hn' S δ θ ref y yStar u θHat s)
            u_mid k_L) * ‖augRegressorVec n m d n' y yStar u k_L‖ := norm_matMulVec_le _ _
      _ ≤ (γ₄ * lam ^ (u_mid - k_L).toNat) * ‖augRegressorVec n m d n' y yStar u k_L‖ :=
          mul_le_mul_of_nonneg_right
            (htrans_inst k_L u_mid le_rfl hu_lo hu_hi) (norm_nonneg _)
  have hm_conv :
      ‖∑ s ∈ Finset.Ico k_L u_mid,
          matMulVec (stateTransitionMatrix
            (fun r ↦ augGoodModelMat θ ref + betterDeltaMat hd hn' S δ θ ref y yStar u θHat r)
            u_mid (s + 1)) (betterExogVec hd hn' S δ θ ref y yStar u w θHat s)‖ ≤
      (γ₄ * γ₅ * (C_env / (lam - σ_y))) * exogConvSum r w t₀ (u_mid + d + D) lam := by
    have hstep_s : ∀ s ∈ Finset.Ico k_L u_mid,
        ‖matMulVec (stateTransitionMatrix
          (fun r ↦ augGoodModelMat θ ref + betterDeltaMat hd hn' S δ θ ref y yStar u θHat r)
          u_mid (s + 1)) (betterExogVec hd hn' S δ θ ref y yStar u w θHat s)‖ ≤
        (γ₄ * γ₅ * C_env) *
          (lam ^ (u_mid - 1 - s).toNat * exogConvSum r w t₀ (s + (d + D)) σ_y) := by
      intro s hs
      have hs_ico := Finset.mem_Ico.mp hs
      have hs_in_R : s ∈ Finset.Ico k_L k_R :=
        Finset.mem_Ico.mpr ⟨hs_ico.1, lt_of_lt_of_le hs_ico.2 hu_hi⟩
      have htr := htrans_inst (s + 1) u_mid (by dsimp [k_L] at hs_ico; omega)
        (by omega) hu_hi
      have hexp_eq : (u_mid - (s + 1)).toNat = (u_mid - 1 - s).toNat := by omega
      rw [hexp_eq] at htr
      have heta := (heta_bound s hs_in_R).trans
        (mul_le_mul_of_nonneg_left (henv_c s (by dsimp [k_L] at hs_ico; omega)) hγ₅_pos.le)
      have harg_s : s + (d : ℤ) + (D : ℤ) = s + ((d + D : ℕ) : ℤ) := by push_cast; ring
      rw [harg_s] at heta
      have htr_nn : 0 ≤ γ₄ * lam ^ (u_mid - 1 - s).toNat :=
        mul_nonneg (by linarith) (pow_nonneg (hσy0.trans hσy_lt).le _)
      calc
        _ ≤ matOpNorm (stateTransitionMatrix
              (fun r ↦ augGoodModelMat θ ref + betterDeltaMat hd hn' S δ θ ref y yStar u θHat r)
              u_mid (s + 1)) * ‖betterExogVec hd hn' S δ θ ref y yStar u w θHat s‖ :=
            norm_matMulVec_le _ _
        _ ≤ (γ₄ * lam ^ (u_mid - 1 - s).toNat) *
              (γ₅ * (C_env * exogConvSum r w t₀ (s + ((d + D : ℕ) : ℤ)) σ_y)) :=
            mul_le_mul htr heta (norm_nonneg _) htr_nn
        _ = (γ₄ * γ₅ * C_env) *
              (lam ^ (u_mid - 1 - s).toNat * exogConvSum r w t₀ (s + ((d + D : ℕ) : ℤ)) σ_y) := by
            ring
    have hsum_conv := sum_exp_mul_exogConvSum_le r w t₀ k_L u_mid (d + D) hσy0 hσy_lt
    have harg_u : u_mid + ((d + D : ℕ) : ℤ) = u_mid + (d : ℤ) + (D : ℤ) := by push_cast; ring
    rw [harg_u] at hsum_conv
    calc
      _ ≤ ∑ s ∈ Finset.Ico k_L u_mid,
            (γ₄ * γ₅ * C_env) *
              (lam ^ (u_mid - 1 - s).toNat * exogConvSum r w t₀ (s + ((d + D : ℕ) : ℤ)) σ_y) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum hstep_s)
      _ = (γ₄ * γ₅ * C_env) *
            ∑ s ∈ Finset.Ico k_L u_mid,
              lam ^ (u_mid - 1 - s).toNat * exogConvSum r w t₀ (s + ((d + D : ℕ) : ℤ)) σ_y :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (γ₄ * γ₅ * C_env) * ((1 / (lam - σ_y)) * exogConvSum r w t₀ (u_mid + d + D) lam) :=
          mul_le_mul_of_nonneg_left hsum_conv (by positivity)
      _ = (γ₄ * γ₅ * (C_env / (lam - σ_y))) * exogConvSum r w t₀ (u_mid + d + D) lam := by
          ring
  have hCmid_1 : γ₄ ≤ C_mid := by
    dsimp [C_mid]
    have : 0 ≤ γ₅ * (C_env / (lam - σ_y)) := by
      have : 0 < lam - σ_y := sub_pos.mpr hσy_lt
      positivity
    nlinarith
  have hCmid_2 : γ₄ * γ₅ * (C_env / (lam - σ_y)) ≤ C_mid := by
    dsimp [C_mid]
    nlinarith
  have hlam_pos : 0 < lam := hσy0.trans hσy_lt
  rw [hduh]
  exact (norm_add_le _ _).trans (add_le_add
    (hm_init.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCmid_1 (pow_nonneg hlam_pos.le _)) (norm_nonneg _)))
    (hm_conv.trans (mul_le_mul_of_nonneg_right hCmid_2
      (exogConvSum_nonneg _ _ _ _ hlam_pos.le))))

/-! ### Part 2: Main Case 2 Good-Run Uniform Interval Bound -/

/-- **Case 2 Good-Run Uniform Interval Bound (Eqs. (39)–(42), Section IV)**:
for every $\lambda \in (\underline{\lambda}, 1)$, there exist a threshold $\mathfrak{v} \in (0, 1]$
and a constant $C_{\mathrm{good}} \ge 1$ (depending only on $n, m, d, n', \mathcal{S}_{ab},
\mathrm{ref}, \mathcal{S}, \lambda$) such that along every closed-loop trajectory with causal
reference input ($r(s) = 0$ for $s < t_0$, $y^*(s) = 0$ for $s < t_0 + d$),
on any interval $[k_a, k_b) \subseteq [t_0, \infty)$ contained in $S_{\mathrm{good}}$,
$$\|\phi(t)\| \le C_{\mathrm{good}} \lambda^{t - k_a} \|\phi(k_a)\| +
C_{\mathrm{good}} \sum_{j=t_0}^{t + d + \max(3, d + 1)} \lambda^{t + d + \max(3, d + 1) - j}
(|r(j)| + |w(j)|)$$
for all $t \in [k_a, k_b]$. -/
theorem exists_goodRun_threshold_and_bound {n m d n' : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hn' : 1 ≤ n') (hn'n : n' ≤ n) {S_ab : Set (PlantParams n m)} (hSab : IsAdmissiblePlantSet S_ab)
    (ref : RefModelParams n' d) (hrefL : HasRootsInOpenUnitDisk (refPolyL ref))
    {S : Set (EuclideanSpace ℝ (Fin (n + m + d)))}
    (hS : IsAdmissiblePredictorSet hd (predictorParamSet S_ab ref) S)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (spectralRadiusBound S_ab ref) 1) :
    ∃ (v C_good : ℝ), 0 < v ∧ v ≤ 1 ∧ 1 ≤ C_good ∧
      ∀ (t₀ : ℤ) (x₀ : EuclideanSpace ℝ (Fin ((n + d - 1) + (m + 2 * d - 1))))
        (θ₀ : EuclideanSpace ℝ (Fin (n + m + d))) (θ : PlantParams n m)
        (r w : ℤ → ℝ) (δ : WithTop ℝ)
        (y yStar u : ℤ → ℝ) (θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))),
        θ₀ ∈ S → θ ∈ S_ab → IsBoundedSeq r → IsBoundedSeq w →
        IsValidDeadzone δ →
        initConditionVec n m d y u t₀ = x₀ →
        SatisfiesClosedLoop hd θ ref S δ t₀ θ₀ y yStar u r w θHat →
        (∀ s < t₀, r s = 0) →
        (∀ s < t₀ + d, yStar s = 0) →
        ∀ (k_a k_b : ℤ), t₀ ≤ k_a → k_a ≤ k_b →
          (∀ j ∈ Finset.Ico k_a k_b, isGoodPoint (n := n) (m := m) (d := d) ref θ y u w v j) →
          ∀ t ∈ Finset.Icc k_a k_b,
            ‖regressorVec n m d y u t‖ ≤
              C_good * lam ^ (t - k_a).toNat * ‖regressorVec n m d y u k_a‖ +
                C_good * exogConvSum r w t₀ (t + d + max 3 (d + 1)) lam := by
  have hS_ne : S.Nonempty := by
    obtain ⟨θ_ex, hθ_ex⟩ := hSab.2.1
    exact ⟨predictorParam θ_ex ref, (isAdmissiblePredictorSet_iff hd _ S).mp hS |>.2.2.1
      ⟨θ_ex, hθ_ex, rfl⟩⟩
  have hlam0_ge := (spectralRadiusBound_mem_Ico hn hd hn' hSab hrefL).1.1
  have hlam_pos : 0 < lam := lt_of_le_of_lt hlam0_ge hlam.1
  let σ : ℝ := (spectralRadiusBound S_ab ref + lam) / 2
  have hσ_mem : σ ∈ Set.Ioo (spectralRadiusBound S_ab ref) 1 :=
    ⟨by dsimp [σ]; linarith [hlam.1], by dsimp [σ]; linarith [hlam.1, hlam.2]⟩
  have hσ0 : 0 < σ := lt_of_le_of_lt hlam0_ge hσ_mem.1
  have hσ_lt_lam : σ < lam := by dsimp [σ]; linarith [hlam.1]
  let σ_y : ℝ := (σ + lam) / 2
  have hσy_mem : σ_y ∈ Set.Ioo (spectralRadiusBound S_ab ref) 1 :=
    ⟨by dsimp [σ_y, σ]; linarith [hlam.1], by dsimp [σ_y, σ]; linarith [hlam.1, hlam.2]⟩
  have hσy0 : 0 < σ_y := lt_of_le_of_lt hlam0_ge hσy_mem.1
  have hσy_lt_lam : σ_y < lam := by dsimp [σ_y, σ]; linarith [hlam.1]
  obtain ⟨γ₁, hγ₁, hpow_good⟩ := exists_augGoodModelMat_pow_bound hn hd hn' hSab hrefL hσ_mem
  obtain ⟨c₁, hc₁, hcrude_bound⟩ := exists_crudeModel_norm_bound hd hSab ref hS
  obtain ⟨c₂, hc₂, hbetter_bound⟩ := exists_betterModel_bound hn hd hn' hn'n hSab ref hS
  obtain ⟨C_env, hCenv_ge1, hexog_env⟩ :=
    exists_uniform_exog_conv_bounds hn hd hn' hSab ref hrefL hσy_mem
  have hCenv_pos : 0 < C_env := lt_of_lt_of_le zero_lt_one hCenv_ge1
  set R_S : ℝ := setNorm S
  have hRS_nonneg : 0 ≤ R_S := setNorm_nonneg hS_ne hS.1.isBounded
  let γ₃ : ℝ := (d : ℝ) ^ 3 * c₂ * (Real.sqrt (8 * R_S ^ 2 + 4 * ((d : ℝ) - 1)) + 2)
  have hγ₃_pos : 0 < γ₃ := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hsq : 0 ≤ Real.sqrt (8 * R_S ^ 2 + 4 * ((d : ℝ) - 1)) := Real.sqrt_nonneg _
    dsimp [γ₃]
    positivity
  let v : ℝ := min 1 ((1 / 2 : ℝ) * ((lam - σ) / (γ₃ * γ₁)) ^ 2)
  have hv_pos : 0 < v := by
    have : 0 < (1 / 2 : ℝ) * ((lam - σ) / (γ₃ * γ₁)) ^ 2 := by
      have : 0 < lam - σ := sub_pos.mpr hσ_lt_lam
      positivity
    exact lt_min zero_lt_one this
  have hv_le_one : v ≤ 1 := min_le_left _ _
  have hg₂_nonneg : 0 ≤ γ₃ * Real.sqrt v := by positivity
  have hg₂_lt : γ₃ * Real.sqrt v < (lam - σ) / γ₁ := by
    have hv_le2 : v ≤ (1 / 2 : ℝ) * ((lam - σ) / (γ₃ * γ₁)) ^ 2 := min_le_right _ _
    have hsqrt_le : Real.sqrt v ≤ Real.sqrt (1 / 2 : ℝ) * ((lam - σ) / (γ₃ * γ₁)) := by
      calc
        Real.sqrt v ≤ Real.sqrt ((1 / 2 : ℝ) * ((lam - σ) / (γ₃ * γ₁)) ^ 2) :=
          Real.sqrt_le_sqrt hv_le2
        _ = Real.sqrt (1 / 2 : ℝ) * Real.sqrt (((lam - σ) / (γ₃ * γ₁)) ^ 2) :=
          Real.sqrt_mul (by norm_num) _
        _ = Real.sqrt (1 / 2 : ℝ) * ((lam - σ) / (γ₃ * γ₁)) := by
          rw [Real.sqrt_sq (by have : 0 < lam - σ := sub_pos.mpr hσ_lt_lam; positivity)]
    have hhalf_lt : Real.sqrt (1 / 2 : ℝ) < 1 := by
      rw [Real.sqrt_lt' zero_lt_one]
      norm_num
    have hfrac_pos : 0 < (lam - σ) / γ₁ := div_pos (sub_pos.mpr hσ_lt_lam) (by linarith)
    calc
      γ₃ * Real.sqrt v ≤ γ₃ * (Real.sqrt (1 / 2 : ℝ) * ((lam - σ) / (γ₃ * γ₁))) :=
        mul_le_mul_of_nonneg_left hsqrt_le hγ₃_pos.le
      _ = Real.sqrt (1 / 2 : ℝ) * ((lam - σ) / γ₁) := by
        have hγ₃_ne : γ₃ ≠ 0 := hγ₃_pos.ne'
        have hγ₁_ne : γ₁ ≠ 0 := by linarith
        field_simp
      _ < 1 * ((lam - σ) / γ₁) := mul_lt_mul_of_pos_right hhalf_lt hfrac_pos
      _ = (lam - σ) / γ₁ := one_mul _
  obtain ⟨γ₄, hγ₄, htrans⟩ := norm_stateTransitionMatrix_add_le_of_sum_bound
    ((fun θ ↦ augGoodModelMat θ ref) '' S_ab) hσ0 hσ_mem.2 hγ₁
    (by rintro _ ⟨θ, hθ, rfl⟩ k; exact hpow_good θ hθ k)
    ⟨hσ_lt_lam, hlam.2⟩ le_rfl hγ₃_pos.le ⟨hg₂_nonneg, hg₂_lt⟩
  let D : ℕ := max 3 (d + 1)
  have hD_ge3 : 3 ≤ D := le_max_left 3 (d + 1)
  have hD_ge_d1 : d + 1 ≤ D := le_max_right 3 (d + 1)
  let γ₅ : ℝ := c₂ * (1 + (d : ℝ) * Real.sqrt (8 * R_S ^ 2 + 4 * (d : ℝ)))
  let C_short : ℝ := (c₁ / lam) ^ (2 * d + 3) *
    (1 + 2 * (2 * d + 3 : ℝ) * C_env * (1 / lam) ^ (3 * d + 2 + D))
  let C_crude_step : ℝ := (c₁ / lam) ^ (d + 2) *
    (1 + 5 * (d + 2 : ℝ) * C_env * (1 / lam) ^ (2 * d + 1 + D))
  let C_lift : ℝ := (1 + Real.sqrt ((n' * (d + 1) : ℕ) : ℝ)) * (d + 2 : ℝ) * C_short *
    (1 / lam) ^ (d + 1) + Real.sqrt ((n' * (d + 1) : ℕ) : ℝ) * C_env * (1 / lam) ^ (d + n' + d + D)
  let C_kL : ℝ := C_crude_step * C_lift + C_crude_step
  let C_mid : ℝ := γ₄ * (1 + γ₅ * (C_env / (lam - σ_y)))
  let C_good : ℝ :=
    max 1 (max C_short (C_crude_step * C_mid * C_kL + C_crude_step * C_mid + C_crude_step))
  refine ⟨v, C_good, hv_pos, hv_le_one, le_max_left _ _, ?_⟩
  intro t₀ x₀ θ₀ θ r w δ y yStar u θHat hθ₀ hθ hr_bdd hw_bdd hδ hx₀ hcl hr0 hyStar0
    k_a k_b hka hkab hgood_int t ht_icc
  have hlam_le1 : lam ≤ 1 := hlam.2.le
  have h1_le_inv_lam : (1 : ℝ) ≤ 1 / lam := one_le_one_div hlam_pos hlam_le1
  have h1_le_c1_div : (1 : ℝ) ≤ c₁ / lam := by
    rw [one_le_div hlam_pos]
    linarith
  obtain ⟨hy_c, hwy_c, hfw_c, henv_c⟩ := hexog_env θ hθ r w yStar t₀ hr0 hyStar0 hcl.refModel
  have hconv_lam : ∀ s : ℤ, exogConvSum r w t₀ s σ_y ≤ exogConvSum r w t₀ s lam := by
    intro s
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hσy0.le hσy_lt_lam.le _) (by positivity)
  have hcrude_b := hcrude_bound t₀ x₀ θ₀ θ r w δ y yStar u θHat hθ₀ hθ hr_bdd hw_bdd hδ hx₀ hcl
  have hbetter_b := hbetter_bound t₀ x₀ θ₀ θ r w δ y yStar u θHat hθ₀ hθ hr_bdd hw_bdd hδ hx₀ hcl
  rcases (isAdmissiblePredictorSet_iff hd (predictorParamSet S_ab ref) S).mp hS with
    ⟨hS_comp, hS_conv, hS_sub, hS_β0⟩
  have hθ_pred_mem : predictorParam θ ref ∈ S := hS_sub ⟨θ, hθ, rfl⟩
  have hθHat_mem : ∀ s : ℤ, t₀ ≤ s → θHat s ∈ S := fun s hs ↦
    thetaHat_mem_of_satisfiesEstimator hS_ne hS_comp.isClosed hS_conv hθ₀ hcl.estimator hs
  have hφ_step : ∀ s ≥ t₀,
      ‖regressorVec n m d y u (s + 1)‖ ≤
        c₁ * ‖regressorVec n m d y u s‖ +
          c₁ * (|weightedOutput ref yStar (s + d + 1)| + |w (s + 1)|) := by
    intro s hs
    have hcb := hcrude_b s hs
    exact crude_regressorVec_step hd θ ref c₁
      (hS_β0 (θHat (s + 1)) (hθHat_mem (s + 1) (by omega)))
      (hcl.plant (s + 1) (by omega))
      (hcl.refModel (s + d + 1) (by omega))
      (hcl.control (s + 1) (by omega))
      hcb.1 hcb.2.2.1 hcb.2.2.2.1
  have hφ_short : ∀ (s : ℤ) (K : ℕ), t₀ ≤ s → K ≤ 2 * d + 3 →
      ‖regressorVec n m d y u (s + K)‖ ≤
        C_short * lam ^ K * ‖regressorVec n m d y u s‖ +
          C_short * exogConvSum r w t₀ (s + K + d + D) lam := fun s K hs hK ↦
    crude_regressorVec_short_bound ref hc₁ hlam_pos hlam_le1 hCenv_ge1
      (fun s' ↦ (hwy_c s').trans (mul_le_mul_of_nonneg_left (hconv_lam s') hCenv_pos.le))
      hφ_step s K hs hK
  by_cases hlen : k_b - k_a ≤ 2 * d + 3
  · have ht_mem := Finset.mem_Icc.mp ht_icc
    let K : ℕ := (t - k_a).toNat
    have ht_eq : t = k_a + K := by omega
    have hK_le : K ≤ 2 * d + 3 := by omega
    have hsh := hφ_short k_a K hka hK_le
    rw [← ht_eq] at hsh
    have hC_le : C_short ≤ C_good := (le_max_left _ _).trans (le_max_right _ _)
    exact hsh.trans (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le (pow_nonneg hlam_pos.le _))
        (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hC_le (exogConvSum_nonneg _ _ _ _ hlam_pos.le)))
  · push Not at hlen
    let k_L : ℤ := k_a + d + 1
    let k_R : ℤ := k_b - d - 2
    have hL_le_R : k_L ≤ k_R := by dsimp [k_L, k_R]; omega
    have haug_step : ∀ s ≥ t₀,
        ‖augRegressorVec n m d n' y yStar u (s + 1)‖ ≤
          c₁ * ‖augRegressorVec n m d n' y yStar u s‖ +
            c₁ * (|weightedOutput ref yStar (s + d + 1)| + |w (s + 1)| +
              |weightedOutput ref yStar (s + d + 2)| + |w (s + 2)| +
              |filteredDisturbance θ ref w (s + 2)|) := by
      intro s hs
      have hcb := hcrude_b s hs
      rw [hcl.augRegressorVec_add_one_crude hn' hn'n hS hθ₀ hs]
      have h1 :
          ‖matMulVec (crudeMatA2 hd θ ref (θHat (s + 1)) (θHat (s + 2)))
                (augRegressorVec n m d n' y yStar u s) +
              weightedOutput ref yStar (s + d + 1) •
                crudeMatB5 hd θ ref (θHat (s + 1)) (θHat (s + 2)) +
              w (s + 1) • crudeMatB6 hd θ ref (θHat (s + 1)) (θHat (s + 2)) +
              weightedOutput ref yStar (s + d + 2) • crudeMatB7 hd θ ref (θHat (s + 2)) +
              w (s + 2) • crudeMatB8 hd θ ref (θHat (s + 2)) +
              filteredDisturbance θ ref w (s + 2) •
                stdBasisVec (augDim n m d n')
                  ⟨n + m + d, by
                    have hpos : 0 < n' * (d + 1) := by positivity
                    have hdim := augDim_def n m d n'
                    omega⟩‖ ≤
            ‖matMulVec (crudeMatA2 hd θ ref (θHat (s + 1)) (θHat (s + 2)))
                (augRegressorVec n m d n' y yStar u s)‖ +
              ‖weightedOutput ref yStar (s + d + 1) •
                crudeMatB5 hd θ ref (θHat (s + 1)) (θHat (s + 2))‖ +
              ‖w (s + 1) • crudeMatB6 hd θ ref (θHat (s + 1)) (θHat (s + 2))‖ +
              ‖weightedOutput ref yStar (s + d + 2) • crudeMatB7 hd θ ref (θHat (s + 2))‖ +
              ‖w (s + 2) • crudeMatB8 hd θ ref (θHat (s + 2))‖ +
              ‖filteredDisturbance θ ref w (s + 2) •
                stdBasisVec (augDim n m d n')
                  ⟨n + m + d, by
                    have hpos : 0 < n' * (d + 1) := by positivity
                    have hdim := augDim_def n m d n'
                    omega⟩‖ :=
        (norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add
            ((norm_add_le _ _).trans (add_le_add
              ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl))
          le_rfl)
      have hmA := (norm_matMulVec_le (crudeMatA2 hd θ ref (θHat (s + 1)) (θHat (s + 2)))
        (augRegressorVec n m d n' y yStar u s)).trans
        (mul_le_mul_of_nonneg_right hcb.2.1 (norm_nonneg _))
      have hmB5 : ‖weightedOutput ref yStar (s + d + 1) •
          crudeMatB5 hd θ ref (θHat (s + 1)) (θHat (s + 2))‖ ≤
          c₁ * |weightedOutput ref yStar (s + d + 1)| := by
        rw [norm_smul, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right hcb.2.2.2.2.1 (abs_nonneg _)
      have hmB6 : ‖w (s + 1) • crudeMatB6 hd θ ref (θHat (s + 1)) (θHat (s + 2))‖ ≤
          c₁ * |w (s + 1)| := by
        rw [norm_smul, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right hcb.2.2.2.2.2.1 (abs_nonneg _)
      have hmB7 : ‖weightedOutput ref yStar (s + d + 2) •
          crudeMatB7 hd θ ref (θHat (s + 2))‖ ≤
          c₁ * |weightedOutput ref yStar (s + d + 2)| := by
        rw [norm_smul, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right hcb.2.2.2.2.2.2.1 (abs_nonneg _)
      have hmB8 : ‖w (s + 2) • crudeMatB8 hd θ ref (θHat (s + 2))‖ ≤ c₁ * |w (s + 2)| := by
        rw [norm_smul, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right hcb.2.2.2.2.2.2.2 (abs_nonneg _)
      have hme : ‖filteredDisturbance θ ref w (s + 2) •
          stdBasisVec (augDim n m d n') ⟨n + m + d, by
            have hpos : 0 < n' * (d + 1) := by positivity
            rw [augDim_def]; omega⟩‖ ≤ c₁ * |filteredDisturbance θ ref w (s + 2)| := by
        rw [norm_smul, Real.norm_eq_abs, norm_stdBasisVec, mul_one]
        exact le_mul_of_one_le_left (abs_nonneg _) hc₁
      linarith
    have haug_short : ∀ (s : ℤ) (K : ℕ), t₀ ≤ s → K ≤ d + 2 →
        ‖augRegressorVec n m d n' y yStar u (s + K)‖ ≤
          C_crude_step * lam ^ K * ‖augRegressorVec n m d n' y yStar u s‖ +
            C_crude_step * exogConvSum r w t₀ (s + K + d + D) lam := fun s K hs hK ↦
      crude_augRegressorVec_short_bound θ ref hc₁ hlam_pos hlam_le1 hCenv_ge1
        (fun s' ↦ (hwy_c s').trans (mul_le_mul_of_nonneg_left (hconv_lam s') hCenv_pos.le))
        (fun s' hs' ↦ (hfw_c s' hs').trans (mul_le_mul_of_nonneg_left (hconv_lam _) hCenv_pos.le))
        haug_step s K hs hK
    have haug_ka : ‖augRegressorVec n m d n' y yStar u k_a‖ ≤
        C_lift * ‖regressorVec n m d y u k_a‖ +
          C_lift * exogConvSum r w t₀ (k_L + d + D) lam := by
      have hbase := norm_augRegressorVec_le_sum_future (m := m) (d := d) hn hn' hn'n y yStar u k_a
        hCenv_pos.le hlam_pos hlam_le1 (fun s ↦ (hy_c s).trans
          (mul_le_mul_of_nonneg_left (hconv_lam s) hCenv_pos.le))
      have hCshort_nn : 0 ≤ C_short := by
        dsimp [C_short]
        positivity
      have hsum_q : ∑ q ∈ Finset.range (d + 2), ‖regressorVec n m d y u (k_a + q)‖ ≤
          (d + 2 : ℝ) * C_short * ‖regressorVec n m d y u k_a‖ +
            (d + 2 : ℝ) * C_short * (1 / lam) ^ (d + 1) *
              exogConvSum r w t₀ (k_L + d + D) lam := by
        have hterm : ∀ q ∈ Finset.range (d + 2),
            ‖regressorVec n m d y u (k_a + q)‖ ≤
              C_short * ‖regressorVec n m d y u k_a‖ +
                C_short * (1 / lam) ^ (d + 1) * exogConvSum r w t₀ (k_L + d + D) lam := by
          intro q hq
          have hq_lt : q < d + 2 := Finset.mem_range.mp hq
          have hsh := hφ_short k_a q hka (by omega)
          have hpow1 : lam ^ q ≤ 1 := pow_le_one₀ hlam_pos.le hlam_le1
          have hdiff_q : (k_L + (d : ℤ) + (D : ℤ) - (k_a + (q : ℤ) + (d : ℤ) + (D : ℤ))).toNat ≤
              d + 1 := by dsimp [k_L]; omega
          have hmono : exogConvSum r w t₀ (k_a + q + d + D) lam ≤
              (1 / lam) ^ (d + 1) * exogConvSum r w t₀ (k_L + d + D) lam := by
            refine (exogConvSum_mono_right r w t₀ (t₁ := k_a + q + d + D)
              (t₂ := k_L + d + D) (by dsimp [k_L]; omega) hlam_pos).trans ?_
            refine mul_le_mul_of_nonneg_right ?_ (exogConvSum_nonneg _ _ _ _ hlam_pos.le)
            exact pow_le_pow_right₀ h1_le_inv_lam hdiff_q
          have hφ_le : C_short * lam ^ q * ‖regressorVec n m d y u k_a‖ ≤
              C_short * ‖regressorVec n m d y u k_a‖ :=
            mul_le_mul_of_nonneg_right
              ((mul_le_mul_of_nonneg_left hpow1 hCshort_nn).trans_eq (mul_one C_short))
              (norm_nonneg _)
          exact hsh.trans (add_le_add hφ_le
            ((mul_le_mul_of_nonneg_left hmono hCshort_nn).trans_eq (by ring)))
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_add]
        have hcast : (((d + 2 : ℕ) : ℝ)) = (d + 2 : ℝ) := by push_cast; ring
        rw [hcast]
        exact le_of_eq (by ring)
      have h1_le_inv_d1 : (1 : ℝ) ≤ (1 / lam) ^ (d + 1) := one_le_pow₀ h1_le_inv_lam
      have hfac_nn : 0 ≤ 1 + Real.sqrt ((n' * (d + 1) : ℕ) : ℝ) := by positivity
      have hdiff_d1 : (k_L + (d : ℤ) + (D : ℤ) - (k_a + (d : ℤ) + 1)).toNat ≤ d + D := by
        dsimp [k_L]; omega
      have hpow_comb :
          (1 / lam) ^ (d + n') * (1 / lam) ^ (d + D) = (1 / lam) ^ (d + n' + d + D) := by
        rw [← pow_add]
        congr 1
        omega
      calc
        ‖augRegressorVec n m d n' y yStar u k_a‖
          ≤ (1 + Real.sqrt ((n' * (d + 1) : ℕ) : ℝ)) *
              ∑ q ∈ Finset.range (d + 2), ‖regressorVec n m d y u (k_a + q)‖ +
              Real.sqrt ((n' * (d + 1) : ℕ) : ℝ) * C_env * (1 / lam) ^ (d + n') *
                exogConvSum r w t₀ (k_a + d + 1) lam := hbase
        _ ≤ (1 + Real.sqrt ((n' * (d + 1) : ℕ) : ℝ)) *
              ((d + 2 : ℝ) * C_short * ‖regressorVec n m d y u k_a‖ +
                (d + 2 : ℝ) * C_short * (1 / lam) ^ (d + 1) *
                  exogConvSum r w t₀ (k_L + d + D) lam) +
              Real.sqrt ((n' * (d + 1) : ℕ) : ℝ) * C_env * (1 / lam) ^ (d + n' + d + D) *
                exogConvSum r w t₀ (k_L + d + D) lam := by
            refine add_le_add (mul_le_mul_of_nonneg_left hsum_q hfac_nn) ?_
            have hmono_kL : exogConvSum r w t₀ (k_a + d + 1) lam ≤
                (1 / lam) ^ (d + D) * exogConvSum r w t₀ (k_L + d + D) lam := by
              refine (exogConvSum_mono_right r w t₀ (t₁ := k_a + d + 1)
                (t₂ := k_L + d + D) (by dsimp [k_L]; omega) hlam_pos).trans ?_
              refine mul_le_mul_of_nonneg_right ?_ (exogConvSum_nonneg _ _ _ _ hlam_pos.le)
              exact pow_le_pow_right₀ h1_le_inv_lam hdiff_d1
            calc
              Real.sqrt ((n' * (d + 1) : ℕ) : ℝ) * C_env * (1 / lam) ^ (d + n') *
                  exogConvSum r w t₀ (k_a + d + 1) lam
                ≤ Real.sqrt ((n' * (d + 1) : ℕ) : ℝ) * C_env * (1 / lam) ^ (d + n') *
                    ((1 / lam) ^ (d + D) * exogConvSum r w t₀ (k_L + d + D) lam) :=
                  mul_le_mul_of_nonneg_left hmono_kL (by positivity)
              _ = Real.sqrt ((n' * (d + 1) : ℕ) : ℝ) * C_env *
                    ((1 / lam) ^ (d + n') * (1 / lam) ^ (d + D)) *
                    exogConvSum r w t₀ (k_L + d + D) lam := by ring
              _ = Real.sqrt ((n' * (d + 1) : ℕ) : ℝ) * C_env * (1 / lam) ^ (d + n' + d + D) *
                    exogConvSum r w t₀ (k_L + d + D) lam := by rw [hpow_comb]
        _ = ((1 + Real.sqrt ((n' * (d + 1) : ℕ) : ℝ)) * (d + 2 : ℝ) * C_short) *
                ‖regressorVec n m d y u k_a‖ +
              C_lift * exogConvSum r w t₀ (k_L + d + D) lam := by
            dsimp [C_lift]
            ring
        _ ≤ C_lift * ‖regressorVec n m d y u k_a‖ +
              C_lift * exogConvSum r w t₀ (k_L + d + D) lam := by
            dsimp [C_lift]
            have hnonneg1 : 0 ≤ (1 + Real.sqrt ((n' * (d + 1) : ℕ) : ℝ)) *
                (d + 2 : ℝ) * C_short := by positivity
            have hnonneg2 : 0 ≤ Real.sqrt ((n' * (d + 1) : ℕ) : ℝ) *
                C_env * (1 / lam) ^ (d + n' + d + D) := by positivity
            have hcoef1 : (1 + Real.sqrt ((n' * (d + 1) : ℕ) : ℝ)) * (d + 2 : ℝ) * C_short ≤
                (1 + Real.sqrt ((n' * (d + 1) : ℕ) : ℝ)) * (d + 2 : ℝ) * C_short *
                  (1 / lam) ^ (d + 1) +
                  Real.sqrt ((n' * (d + 1) : ℕ) : ℝ) * C_env * (1 / lam) ^ (d + n' + d + D) := by
              have hle1 : (1 + Real.sqrt ((n' * (d + 1) : ℕ) : ℝ)) * (d + 2 : ℝ) * C_short ≤
                  (1 + Real.sqrt ((n' * (d + 1) : ℕ) : ℝ)) * (d + 2 : ℝ) * C_short *
                    (1 / lam) ^ (d + 1) :=
                le_mul_of_one_le_right hnonneg1 h1_le_inv_d1
              linarith
            exact add_le_add (mul_le_mul_of_nonneg_right hcoef1 (norm_nonneg _)) le_rfl
    have haug_kL : ‖augRegressorVec n m d n' y yStar u k_L‖ ≤
        C_kL * lam ^ (d + 1) * ‖regressorVec n m d y u k_a‖ +
          C_kL * exogConvSum r w t₀ (k_L + d + D) lam := by
      have hkL_eq : k_L = k_a + ((d + 1 : ℕ) : ℤ) := by dsimp [k_L]; omega
      have hsh_L := haug_short k_a (d + 1) hka (by omega)
      rw [← hkL_eq] at hsh_L
      have hCc_nn : 0 ≤ C_crude_step := by dsimp [C_crude_step]; positivity
      have hCl_nn : 0 ≤ C_lift := by dsimp [C_lift]; positivity
      have hCkL_1 : C_crude_step * C_lift ≤ C_kL := by
        dsimp [C_kL]
        linarith
      calc
        ‖augRegressorVec n m d n' y yStar u k_L‖
          ≤ C_crude_step * lam ^ (d + 1) * ‖augRegressorVec n m d n' y yStar u k_a‖ +
              C_crude_step * exogConvSum r w t₀ (k_L + d + D) lam := hsh_L
        _ ≤ C_crude_step * lam ^ (d + 1) *
              (C_lift * ‖regressorVec n m d y u k_a‖ +
                C_lift * exogConvSum r w t₀ (k_L + d + D) lam) +
              C_crude_step * exogConvSum r w t₀ (k_L + d + D) lam :=
            add_le_add (mul_le_mul_of_nonneg_left haug_ka (by positivity)) le_rfl
        _ ≤ (C_crude_step * C_lift) * lam ^ (d + 1) * ‖regressorVec n m d y u k_a‖ +
              (C_crude_step * C_lift + C_crude_step) *
                exogConvSum r w t₀ (k_L + d + D) lam := by
            have hpow_le1 : lam ^ (d + 1) ≤ 1 := pow_le_one₀ hlam_pos.le hlam_le1
            have hconv_nn : 0 ≤ exogConvSum r w t₀ (k_L + d + D) lam :=
              exogConvSum_nonneg r w t₀ (k_L + d + D) hlam_pos.le
            have hterm2 : C_crude_step * lam ^ (d + 1) *
                (C_lift * exogConvSum r w t₀ (k_L + d + D) lam) ≤
                C_crude_step * C_lift * exogConvSum r w t₀ (k_L + d + D) lam := by
              calc
                C_crude_step * lam ^ (d + 1) * (C_lift * exogConvSum r w t₀ (k_L + d + D) lam)
                  ≤ C_crude_step * 1 * (C_lift * exogConvSum r w t₀ (k_L + d + D) lam) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left hpow_le1 hCc_nn) le_rfl
                      (mul_nonneg hCl_nn hconv_nn) (mul_nonneg hCc_nn zero_le_one)
                _ = C_crude_step * C_lift * exogConvSum r w t₀ (k_L + d + D) lam := by ring
            linarith [show C_crude_step * lam ^ (d + 1) * (C_lift * ‖regressorVec n m d y u k_a‖) =
              (C_crude_step * C_lift) * lam ^ (d + 1) * ‖regressorVec n m d y u k_a‖ by ring]
        _ ≤ C_kL * lam ^ (d + 1) * ‖regressorVec n m d y u k_a‖ +
              C_kL * exogConvSum r w t₀ (k_L + d + D) lam :=
            add_le_add (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hCkL_1 (pow_nonneg hlam_pos.le _)) (norm_nonneg _))
              le_rfl
    have hmid_bound : ∀ u_mid ∈ Finset.Icc k_L k_R,
        ‖augRegressorVec n m d n' y yStar u u_mid‖ ≤
          C_mid * lam ^ (u_mid - k_L).toNat * ‖augRegressorVec n m d n' y yStar u k_L‖ +
            C_mid * exogConvSum r w t₀ (u_mid + d + D) lam := by
      intro u_mid hu_icc
      have hu_mem := Finset.mem_Icc.mp hu_icc
      exact goodRun_mid_augRegressorVec_bound hd hn' hn'n θ ref δ hS_ne hS_comp.isClosed
        hS_conv hS.1.isBounded hθ₀ hθ_pred_mem hcl.plant hcl.estimator hc₂ hv_le_one
        hγ₄ hσy0 hσy_lt_lam hCenv_pos (fun s hs ↦ hbetter_b s hs) henv_c hka hgood_int
        (fun τ u_hi hτL hτu huR ↦ htrans k_L k_R (augGoodModelMat θ ref) ⟨θ, hθ, rfl⟩ _
          (fun τ' u' h1 h2 h3 ↦ goodRun_delta_sum_bound hd hn' hn'n θ ref δ hS_ne
            hS_comp.isClosed hS_conv hS.1.isBounded hθ₀ hθ_pred_mem hcl.plant hcl.estimator
            hc₂ hv_pos hv_le_one (fun s hs ↦ (hbetter_b s hs).2.1) hka hgood_int h1 h2 h3)
          τ u_hi hτL hτu huR)
        hu_mem.1 hu_mem.2
    have hCc_ge1 : 1 ≤ C_crude_step := by
      dsimp [C_crude_step]
      have h1' : (1 : ℝ) ≤ (c₁ / lam) ^ (d + 2) := one_le_pow₀ h1_le_c1_div
      have h2' : (1 : ℝ) ≤ 1 + 5 * (d + 2 : ℝ) * C_env * (1 / lam) ^ (2 * d + 1 + D) := by
        have hpos2 : 0 ≤ 5 * (d + 2 : ℝ) * C_env * (1 / lam) ^ (2 * d + 1 + D) := by positivity
        linarith
      calc
        (1 : ℝ) = 1 * 1 := (one_mul 1).symm
        _ ≤ (c₁ / lam) ^ (d + 2) * (1 + 5 * (d + 2 : ℝ) * C_env * (1 / lam) ^ (2 * d + 1 + D)) :=
          mul_le_mul h1' h2' zero_le_one (by positivity)
    have hCmid_ge1 : 1 ≤ C_mid := by
      dsimp [C_mid]
      have hpos : 0 < lam - σ_y := sub_pos.mpr hσy_lt_lam
      have hnn : 0 ≤ γ₅ * (C_env / (lam - σ_y)) := by positivity
      calc
        (1 : ℝ) = 1 * 1 := by ring
        _ ≤ γ₄ * (1 + γ₅ * (C_env / (lam - σ_y))) :=
          mul_le_mul hγ₄ (by linarith) zero_le_one (by linarith)
    have hCkL_nn : 0 ≤ C_kL := by dsimp [C_kL]; positivity
    have hCc_nn : 0 ≤ C_crude_step := by positivity
    have hCl_nn : 0 ≤ C_lift := by dsimp [C_lift]; positivity
    have hCmid_nn : 0 ≤ C_mid := by positivity
    have ht_mem := Finset.mem_Icc.mp ht_icc
    by_cases ht_le_L : t ≤ k_L
    · let K : ℕ := (t - k_a).toNat
      have ht_eq : t = k_a + K := by omega
      have hK_le : K ≤ 2 * d + 3 := by dsimp [K, k_L] at *; omega
      have hsh := hφ_short k_a K hka hK_le
      rw [← ht_eq] at hsh
      have hC_le : C_short ≤ C_good := (le_max_left _ _).trans (le_max_right _ _)
      exact hsh.trans (add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le (pow_nonneg hlam_pos.le _))
          (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hC_le (exogConvSum_nonneg _ _ _ _ hlam_pos.le)))
    · push Not at ht_le_L
      by_cases ht_le_R : t ≤ k_R
      · have hmid := hmid_bound t (Finset.mem_Icc.mpr ⟨ht_le_L.le, ht_le_R⟩)
        have hexp_t : (t - k_a).toNat = (t - k_L).toNat + (d + 1) := by dsimp [k_L]; omega
        have hdiff_kL : (t + (d : ℤ) + (D : ℤ) - (k_L + (d : ℤ) + (D : ℤ))).toNat =
            (t - k_L).toNat := by omega
        have hmono_kL : exogConvSum r w t₀ (k_L + d + D) lam ≤
            (1 / lam) ^ (t - k_L).toNat * exogConvSum r w t₀ (t + d + D) lam := by
          have hm := exogConvSum_mono_right r w t₀ (by omega : k_L + d + D ≤ t + d + D) hlam_pos
          rwa [hdiff_kL] at hm
        have hcancel : lam ^ (t - k_L).toNat * (1 / lam) ^ (t - k_L).toNat = 1 := by
          rw [one_div, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hlam_pos.ne')]
        have hC_mid_kL : C_mid * C_kL ≤ C_crude_step * C_mid * C_kL := by
          calc
            C_mid * C_kL = 1 * (C_mid * C_kL) := (one_mul _).symm
            _ ≤ C_crude_step * (C_mid * C_kL) := mul_le_mul_of_nonneg_right hCc_ge1 (by positivity)
            _ = C_crude_step * C_mid * C_kL := by ring
        have hC_mid_le : C_mid ≤ C_crude_step * C_mid := by
          calc
            C_mid = 1 * C_mid := (one_mul _).symm
            _ ≤ C_crude_step * C_mid := mul_le_mul_of_nonneg_right hCc_ge1 hCmid_nn
        have hC_1 : C_mid * C_kL ≤ C_good := by
          have hle : C_mid * C_kL ≤
              C_crude_step * C_mid * C_kL + C_crude_step * C_mid + C_crude_step := by linarith
          exact hle.trans ((le_max_right _ _).trans (le_max_right _ _))
        have hC_2 : C_mid * C_kL + C_mid ≤ C_good := by
          have hle : C_mid * C_kL + C_mid ≤
              C_crude_step * C_mid * C_kL + C_crude_step * C_mid + C_crude_step := by linarith
          exact hle.trans ((le_max_right _ _).trans (le_max_right _ _))
        have hmid_sub :
            ‖augRegressorVec n m d n' y yStar u t‖ ≤
              (C_mid * C_kL) * lam ^ (t - k_a).toNat * ‖regressorVec n m d y u k_a‖ +
                (C_mid * C_kL + C_mid) * exogConvSum r w t₀ (t + d + D) lam := by
          have hs1 :
              C_mid * lam ^ (t - k_L).toNat * ‖augRegressorVec n m d n' y yStar u k_L‖ +
                  C_mid * exogConvSum r w t₀ (t + d + D) lam ≤
                C_mid * lam ^ (t - k_L).toNat *
                    (C_kL * lam ^ (d + 1) * ‖regressorVec n m d y u k_a‖ +
                      C_kL * exogConvSum r w t₀ (k_L + d + D) lam) +
                  C_mid * exogConvSum r w t₀ (t + d + D) lam :=
            add_le_add (mul_le_mul_of_nonneg_left haug_kL (by positivity)) le_rfl
          have ht1 :
              C_mid * lam ^ (t - k_L).toNat *
                  (C_kL * lam ^ (d + 1) * ‖regressorVec n m d y u k_a‖) =
                (C_mid * C_kL) * lam ^ (t - k_a).toNat * ‖regressorVec n m d y u k_a‖ := by
            rw [hexp_t, pow_add]
            ring
          have ht2 :
              C_mid * lam ^ (t - k_L).toNat * (C_kL * exogConvSum r w t₀ (k_L + d + D) lam) ≤
                (C_mid * C_kL) * exogConvSum r w t₀ (t + d + D) lam := by
            calc
              C_mid * lam ^ (t - k_L).toNat * (C_kL * exogConvSum r w t₀ (k_L + d + D) lam)
                ≤ C_mid * lam ^ (t - k_L).toNat *
                    (C_kL * ((1 / lam) ^ (t - k_L).toNat * exogConvSum r w t₀ (t + d + D) lam)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono_kL hCkL_nn)
                    (by positivity)
              _ = (C_mid * C_kL) * (lam ^ (t - k_L).toNat * (1 / lam) ^ (t - k_L).toNat) *
                    exogConvSum r w t₀ (t + d + D) lam := by ring
              _ = (C_mid * C_kL) * exogConvSum r w t₀ (t + d + D) lam := by
                  rw [hcancel, mul_one]
          have hs2 :
              C_mid * lam ^ (t - k_L).toNat *
                  (C_kL * lam ^ (d + 1) * ‖regressorVec n m d y u k_a‖ +
                    C_kL * exogConvSum r w t₀ (k_L + d + D) lam) +
                C_mid * exogConvSum r w t₀ (t + d + D) lam =
                C_mid * lam ^ (t - k_L).toNat *
                    (C_kL * lam ^ (d + 1) * ‖regressorVec n m d y u k_a‖) +
                  C_mid * lam ^ (t - k_L).toNat * (C_kL * exogConvSum r w t₀ (k_L + d + D) lam) +
                  C_mid * exogConvSum r w t₀ (t + d + D) lam := by ring
          have hs3 :
              (C_mid * C_kL) * lam ^ (t - k_a).toNat * ‖regressorVec n m d y u k_a‖ +
                  (C_mid * C_kL) * exogConvSum r w t₀ (t + d + D) lam +
                  C_mid * exogConvSum r w t₀ (t + d + D) lam =
                (C_mid * C_kL) * lam ^ (t - k_a).toNat * ‖regressorVec n m d y u k_a‖ +
                  (C_mid * C_kL + C_mid) * exogConvSum r w t₀ (t + d + D) lam := by ring
          exact hmid.trans (hs1.trans (hs2.trans_le
            ((add_le_add (add_le_add ht1.le ht2) le_rfl).trans_eq hs3)))
        exact (norm_regressorVec_le_norm_augRegressorVec n m d n' y yStar u t).trans
          (hmid_sub.trans (add_le_add
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hC_1 (pow_nonneg hlam_pos.le _)) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right hC_2 (exogConvSum_nonneg _ _ _ _ hlam_pos.le))))
      · push Not at ht_le_R
        let K_tail : ℕ := (t - k_R).toNat
        have ht_eq_R : t = k_R + K_tail := by omega
        have hKtail_le : K_tail ≤ d + 2 := by dsimp [K_tail, k_R] at *; omega
        have hsh_R := haug_short k_R K_tail (by dsimp [k_R, k_L] at *; omega) hKtail_le
        rw [← ht_eq_R] at hsh_R
        have hmid_R := hmid_bound k_R (Finset.mem_Icc.mpr ⟨hL_le_R, le_rfl⟩)
        have hdiff_kR : (t + (d : ℤ) + (D : ℤ) - (k_R + (d : ℤ) + (D : ℤ))).toNat = K_tail := by
          dsimp [K_tail]; omega
        have hmono_kR : exogConvSum r w t₀ (k_R + d + D) lam ≤
            (1 / lam) ^ K_tail * exogConvSum r w t₀ (t + d + D) lam := by
          have hm := exogConvSum_mono_right r w t₀ (by omega : k_R + d + D ≤ t + d + D) hlam_pos
          rwa [hdiff_kR] at hm
        have hcancel_R : lam ^ K_tail * (1 / lam) ^ K_tail = 1 := by
          rw [one_div, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hlam_pos.ne')]
        have hdiff_LR : (k_R + (d : ℤ) + (D : ℤ) - (k_L + (d : ℤ) + (D : ℤ))).toNat =
            (k_R - k_L).toNat := by omega
        have hmono_kL_R : exogConvSum r w t₀ (k_L + d + D) lam ≤
            (1 / lam) ^ (k_R - k_L).toNat * exogConvSum r w t₀ (k_R + d + D) lam := by
          have hm := exogConvSum_mono_right r w t₀
            (by omega : k_L + d + D ≤ k_R + d + D) hlam_pos
          rwa [hdiff_LR] at hm
        have hcancel_LR : lam ^ (k_R - k_L).toNat * (1 / lam) ^ (k_R - k_L).toNat = 1 := by
          rw [one_div, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hlam_pos.ne')]
        have hexp_all : (t - k_a).toNat = K_tail + ((k_R - k_L).toNat + (d + 1)) := by
          dsimp [K_tail, k_R, k_L]; omega
        have hC_1 : C_crude_step * C_mid * C_kL ≤ C_good := by
          have hle : C_crude_step * C_mid * C_kL ≤
              C_crude_step * C_mid * C_kL + C_crude_step * C_mid + C_crude_step := by
            linarith [mul_nonneg hCc_nn hCmid_nn]
          exact hle.trans ((le_max_right _ _).trans (le_max_right _ _))
        have hC_2 : C_crude_step * C_mid * C_kL + C_crude_step * C_mid + C_crude_step ≤ C_good :=
          (le_max_right _ _).trans (le_max_right _ _)
        have hkR_comb : ‖augRegressorVec n m d n' y yStar u k_R‖ ≤
            (C_mid * C_kL) * lam ^ ((k_R - k_L).toNat + (d + 1)) * ‖regressorVec n m d y u k_a‖ +
              (C_mid * C_kL + C_mid) * exogConvSum r w t₀ (k_R + d + D) lam := by
          have hs1 :
              C_mid * lam ^ (k_R - k_L).toNat * ‖augRegressorVec n m d n' y yStar u k_L‖ +
                  C_mid * exogConvSum r w t₀ (k_R + d + D) lam ≤
                C_mid * lam ^ (k_R - k_L).toNat *
                    (C_kL * lam ^ (d + 1) * ‖regressorVec n m d y u k_a‖ +
                      C_kL * exogConvSum r w t₀ (k_L + d + D) lam) +
                  C_mid * exogConvSum r w t₀ (k_R + d + D) lam :=
            add_le_add (mul_le_mul_of_nonneg_left haug_kL (by positivity)) le_rfl
          have ht1 :
              C_mid * lam ^ (k_R - k_L).toNat *
                  (C_kL * lam ^ (d + 1) * ‖regressorVec n m d y u k_a‖) =
                (C_mid * C_kL) * lam ^ ((k_R - k_L).toNat + (d + 1)) *
                  ‖regressorVec n m d y u k_a‖ := by
            rw [pow_add]
            ring
          have ht2 :
              C_mid * lam ^ (k_R - k_L).toNat * (C_kL * exogConvSum r w t₀ (k_L + d + D) lam) ≤
                (C_mid * C_kL) * exogConvSum r w t₀ (k_R + d + D) lam := by
            calc
              C_mid * lam ^ (k_R - k_L).toNat * (C_kL * exogConvSum r w t₀ (k_L + d + D) lam)
                ≤ C_mid * lam ^ (k_R - k_L).toNat *
                    (C_kL * ((1 / lam) ^ (k_R - k_L).toNat *
                      exogConvSum r w t₀ (k_R + d + D) lam)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono_kL_R hCkL_nn)
                    (by positivity)
              _ = (C_mid * C_kL) * (lam ^ (k_R - k_L).toNat * (1 / lam) ^ (k_R - k_L).toNat) *
                    exogConvSum r w t₀ (k_R + d + D) lam := by ring
              _ = (C_mid * C_kL) * exogConvSum r w t₀ (k_R + d + D) lam := by
                  rw [hcancel_LR, mul_one]
          have hs2 :
              C_mid * lam ^ (k_R - k_L).toNat *
                  (C_kL * lam ^ (d + 1) * ‖regressorVec n m d y u k_a‖ +
                    C_kL * exogConvSum r w t₀ (k_L + d + D) lam) +
                C_mid * exogConvSum r w t₀ (k_R + d + D) lam =
                C_mid * lam ^ (k_R - k_L).toNat *
                    (C_kL * lam ^ (d + 1) * ‖regressorVec n m d y u k_a‖) +
                  C_mid * lam ^ (k_R - k_L).toNat * (C_kL * exogConvSum r w t₀ (k_L + d + D) lam) +
                  C_mid * exogConvSum r w t₀ (k_R + d + D) lam := by ring
          have hs3 :
              (C_mid * C_kL) * lam ^ ((k_R - k_L).toNat + (d + 1)) * ‖regressorVec n m d y u k_a‖ +
                  (C_mid * C_kL) * exogConvSum r w t₀ (k_R + d + D) lam +
                  C_mid * exogConvSum r w t₀ (k_R + d + D) lam =
                (C_mid * C_kL) * lam ^ ((k_R - k_L).toNat + (d + 1)) *
                    ‖regressorVec n m d y u k_a‖ +
                  (C_mid * C_kL + C_mid) * exogConvSum r w t₀ (k_R + d + D) lam := by ring
          exact hmid_R.trans (hs1.trans (hs2.trans_le
            ((add_le_add (add_le_add ht1.le ht2) le_rfl).trans_eq hs3)))
        have htail_comb :
            ‖augRegressorVec n m d n' y yStar u t‖ ≤
              (C_crude_step * C_mid * C_kL) * lam ^ (t - k_a).toNat * ‖regressorVec n m d y u k_a‖ +
                (C_crude_step * C_mid * C_kL + C_crude_step * C_mid + C_crude_step) *
                  exogConvSum r w t₀ (t + d + D) lam := by
          generalize hA : C_crude_step = A at hsh_R hCc_nn ⊢
          generalize hB : C_mid = B at hkR_comb hCmid_nn ⊢
          generalize hC : C_kL = C at hkR_comb ⊢
          generalize hφ0 : ‖regressorVec n m d y u k_a‖ = φ0 at hkR_comb ⊢
          generalize hE1 : exogConvSum r w t₀ (k_R + d + D) lam = E1 at hkR_comb hmono_kR ⊢
          generalize hE2 : exogConvSum r w t₀ (t + d + D) lam = E2 at hsh_R hmono_kR ⊢
          set m₁ : ℕ := (k_R - k_L).toNat + (d + 1)
          have hB_nn : 0 ≤ B := hB ▸ hCmid_nn
          have hC_nn : 0 ≤ C := hC ▸ hCkL_nn
          have hA_nn : 0 ≤ A := hA ▸ hCc_nn
          have hs1 :
              A * lam ^ K_tail * ‖augRegressorVec n m d n' y yStar u k_R‖ + A * E2 ≤
                A * lam ^ K_tail * ((B * C) * lam ^ m₁ * φ0 + (B * C + B) * E1) + A * E2 :=
            add_le_add (mul_le_mul_of_nonneg_left hkR_comb
              (mul_nonneg hA_nn (pow_nonneg hlam_pos.le K_tail))) le_rfl
          have ht1 :
              A * lam ^ K_tail * ((B * C) * lam ^ m₁ * φ0) =
                (A * B * C) * lam ^ (t - k_a).toNat * φ0 := by
            rw [hexp_all, pow_add]
            ring
          have ht2 :
              A * lam ^ K_tail * ((B * C + B) * E1) ≤ (A * B * C + A * B) * E2 := by
            have hBC_nn : 0 ≤ B * C + B := add_nonneg (mul_nonneg hB_nn hC_nn) hB_nn
            calc
              A * lam ^ K_tail * ((B * C + B) * E1)
                ≤ A * lam ^ K_tail * ((B * C + B) * ((1 / lam) ^ K_tail * E2)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono_kR hBC_nn)
                    (mul_nonneg hA_nn (pow_nonneg hlam_pos.le K_tail))
              _ = (A * B * C + A * B) * (lam ^ K_tail * (1 / lam) ^ K_tail) * E2 := by ring
              _ = (A * B * C + A * B) * E2 := by rw [hcancel_R, mul_one]
          have hs2 :
              A * lam ^ K_tail * ((B * C) * lam ^ m₁ * φ0 + (B * C + B) * E1) + A * E2 =
                A * lam ^ K_tail * ((B * C) * lam ^ m₁ * φ0) +
                  A * lam ^ K_tail * ((B * C + B) * E1) + A * E2 := by ring
          have hs3 :
              (A * B * C) * lam ^ (t - k_a).toNat * φ0 + (A * B * C + A * B) * E2 + A * E2 =
                (A * B * C) * lam ^ (t - k_a).toNat * φ0 + (A * B * C + A * B + A) * E2 := by ring
          exact hsh_R.trans (hs1.trans (hs2.trans_le
            ((add_le_add (add_le_add ht1.le ht2) le_rfl).trans_eq hs3)))
        refine (norm_regressorVec_le_norm_augRegressorVec n m d n' y yStar u t).trans
          (htail_comb.trans ?_)
        refine add_le_add ?_
          (mul_le_mul_of_nonneg_right hC_2 (exogConvSum_nonneg _ _ _ _ hlam_pos.le))
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC_1 (pow_nonneg hlam_pos.le _)) (norm_nonneg _)

end Papers.arxiv_2109_10611
