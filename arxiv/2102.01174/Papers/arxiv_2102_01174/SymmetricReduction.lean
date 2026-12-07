module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mine Gokce Dogan, Yahya H. Ezzeldin,
   Christina Fragouli, "On optimal relay placement in directional networks", arXiv:2102.01174
   (v1), https://arxiv.org/abs/2102.01174. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2102_01174.Model
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Projection Reduction and Symmetry Lemma (Section IV.A and Appendix A)

Formalizes Section IV.A (Steps 1–2) and Appendix A (Lemma 1) of Dogan, Ezzeldin, and Fragouli,
*On optimal relay placement in directional networks* (`arXiv:2102.01174v2`).

## Main definitions
- `ValidTwoRelayPos`: validity predicate stating that the source, destination, and two relays
  occupy four pairwise distinct points in `EuclideanSpace ℝ (Fin 2)`.

## Main results
- `approxCapP3_swap_relays`: relay-index permutation invariance of LP P3.
- `approxCapP3_reverse_symmetry`: source-destination reversal invariance of LP P3.
- `approxCapP3_projectX_interior`, `reduce_validTwoRelayPos_to_proj_or_lt_cStar`: reduction of
  arbitrary valid 2D 2-relay topologies either to projected interior topologies or below `cStar`.
- `exists_optimal_P1_proj_zero_backflow`, `exists_optimal_P1_proj_step1`,
  `proj_step2_F20_tight`: Appendix A structural properties of optimal P1 solutions on projected
  topologies.
- `lemma1_symmetric_network`: Lemma 1, showing every projected asymmetric topology is dominated
  in approximate capacity by a projected symmetric topology with `β ∈ (0, 1/2)`.
- `exists_symm_or_lt_cStar`: combined reduction from arbitrary valid 2D topologies.
-/

public section

namespace Papers.arxiv_2102_01174

/-! ### 1. Valid 2-Relay Topologies and Graph Symmetries -/

/-- A 2-relay topology is valid if the source, both relays, and destination are pairwise
distinct points in the plane. -/
def ValidTwoRelayPos (d : ℝ) (p₁ p₂ : EuclideanSpace ℝ (Fin 2)) : Prop :=
  Pairwise (fun i j : Fin 4 => twoRelayPos d p₁ p₂ i ≠ twoRelayPos d p₁ p₂ j)

lemma validTwoRelayPos_iff (d : ℝ) (p₁ p₂ : EuclideanSpace ℝ (Fin 2)) :
    ValidTwoRelayPos d p₁ p₂ ↔
      Pairwise (fun i j : Fin 4 => twoRelayPos d p₁ p₂ i ≠ twoRelayPos d p₁ p₂ j) := Iff.rfl

private def swapIdx : Fin 4 → Fin 4
  | 0 => 0
  | 1 => 2
  | 2 => 1
  | 3 => 3

private lemma approxCapP3_swap_le (γ a d : ℝ) (p₁ p₂ : EuclideanSpace ℝ (Fin 2)) :
    approxCapP3 (topoLinkCap γ a (twoRelayPos d p₂ p₁)) ≤
      approxCapP3 (topoLinkCap γ a (twoRelayPos d p₁ p₂)) := by
  set ℓ₂ := topoLinkCap γ a (twoRelayPos d p₂ p₁)
  set ℓ₁ := topoLinkCap γ a (twoRelayPos d p₁ p₂)
  have hℓ : ∀ j i : Fin 4, ℓ₂ j i = ℓ₁ (swapIdx j) (swapIdx i) := by
    intro j i
    fin_cases j <;> fin_cases i <;>
      simp [ℓ₂, ℓ₁, topoLinkCap_def, swapIdx]
  apply approxCapP3_le_of_forall
  intro lam hlam
  let lam' : Fin 4 → Fin 4 → ℝ := fun j i => lam (swapIdx j) (swapIdx i)
  have hlam' : IsFeasibleSchedule3 lam' := by
    rw [isFeasibleSchedule3_iff] at hlam ⊢
    rcases hlam with ⟨hTx0, hTx1, hTx2, hRx1, hRx2, hRx3,
      h10, h20, h30, h21, h31, h12, h32⟩
    simp only [lam', swapIdx]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      h20, h10, h30, h12, h32, h21, h31⟩
  have hD : cutD ℓ₂ lam = cutD ℓ₁ lam' := by
    rw [cutD_def, cutD_def, hℓ 3 1, hℓ 3 2, hℓ 3 0]
    simp only [lam', swapIdx]
    ring
  have hE : cutE ℓ₂ lam = cutE ℓ₁ lam' := by
    rw [cutE_def, cutE_def, hℓ 1 0, hℓ 2 0, hℓ 3 0]
    simp only [lam', swapIdx]
    ring
  have hF : cutF ℓ₂ lam = cutG ℓ₁ lam' := by
    rw [cutF_def, cutG_def, hℓ 2 1, hℓ 3 1, hℓ 2 0, hℓ 3 0]
    simp only [lam', swapIdx]
    ring
  have hG : cutG ℓ₂ lam = cutF ℓ₁ lam' := by
    rw [cutG_def, cutF_def, hℓ 1 0, hℓ 3 2, hℓ 1 2, hℓ 3 0]
    simp only [lam', swapIdx]
    ring
  have hmin : minCut3 ℓ₂ lam = minCut3 ℓ₁ lam' := by
    rw [minCut3_def, minCut3_def, hD, hE, hF, hG, min_comm (cutG ℓ₁ lam') (cutF ℓ₁ lam')]
  rw [hmin]
  exact minCut3_le_approxCapP3 hlam'

/-- Swapping the labels of relays `1` and `2` leaves the approximate capacity of LP P3
unchanged. -/
theorem approxCapP3_swap_relays (γ a d : ℝ) (p₁ p₂ : EuclideanSpace ℝ (Fin 2)) :
    approxCapP3 (topoLinkCap γ a (twoRelayPos d p₂ p₁)) =
      approxCapP3 (topoLinkCap γ a (twoRelayPos d p₁ p₂)) :=
  le_antisymm (approxCapP3_swap_le γ a d p₁ p₂) (approxCapP3_swap_le γ a d p₂ p₁)

/-- Reversing node order (`0 ↔ 3, 1 ↔ 2`) and directed edge orientation on a `4 × 4` matrix. -/
private def revMat (M : Fin 4 → Fin 4 → ℝ) (j i : Fin 4) : ℝ :=
  M (Fin.rev i) (Fin.rev j)

private lemma isFeasibleSchedule3_revMat {lam : Fin 4 → Fin 4 → ℝ}
    (hlam : IsFeasibleSchedule3 lam) : IsFeasibleSchedule3 (revMat lam) := by
  rw [isFeasibleSchedule3_iff] at hlam ⊢
  rcases hlam with ⟨hTx0, hTx1, hTx2, hRx1, hRx2, hRx3, h10, h20, h30, h21, h31, h12, h32⟩
  have hrev :
      revMat lam 1 0 = lam 3 2 ∧ revMat lam 2 0 = lam 3 1 ∧ revMat lam 3 0 = lam 3 0 ∧
      revMat lam 2 1 = lam 2 1 ∧ revMat lam 3 1 = lam 2 0 ∧
      revMat lam 1 2 = lam 1 2 ∧ revMat lam 3 2 = lam 1 0 := by
    simp [revMat, Fin.rev]
  rcases hrev with ⟨r10, r20, r30, r21, r31, r12, r32⟩
  rw [r10, r20, r30, r21, r31, r12, r32]
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    h32, h31, h30, h21, h20, h12, h10⟩

private lemma isFeasibleP1_two_revMat {ℓ ℓ_rev lam F : Fin 4 → Fin 4 → ℝ}
    (h10 : ℓ_rev 1 0 = ℓ 3 2) (h32 : ℓ_rev 3 2 = ℓ 1 0)
    (h20 : ℓ_rev 2 0 = ℓ 3 1) (h31 : ℓ_rev 3 1 = ℓ 2 0)
    (h21 : ℓ_rev 2 1 = ℓ 2 1) (h12 : ℓ_rev 1 2 = ℓ 1 2) (h30 : ℓ_rev 3 0 = ℓ 3 0)
    (hP1 : IsFeasibleP1 2 ℓ lam F) :
    IsFeasibleP1 2 ℓ_rev (revMat lam) (revMat F) ∧ objP1 2 (revMat F) = objP1 2 F := by
  rw [isFeasibleP1_two_iff] at hP1 ⊢
  rcases hP1 with ⟨hlam, f10, f20, f30, f21, f31, f12, f32, hc1, hc2⟩
  have hr : ∀ M : Fin 4 → Fin 4 → ℝ,
      revMat M 1 0 = M 3 2 ∧ revMat M 2 0 = M 3 1 ∧ revMat M 3 0 = M 3 0 ∧
      revMat M 2 1 = M 2 1 ∧ revMat M 3 1 = M 2 0 ∧
      revMat M 1 2 = M 1 2 ∧ revMat M 3 2 = M 1 0 := fun M => by
    simp [revMat, Fin.rev]
  rcases hr lam with ⟨l10, l20, l30, l21, l31, l12, l32⟩
  rcases hr F with ⟨g10, g20, g30, g21, g31, g12, g32⟩
  refine ⟨⟨isFeasibleSchedule3_revMat hlam, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [g10, l10, h10]; exact f32
  · rw [g20, l20, h20]; exact f31
  · rw [g30, l30, h30]; exact f30
  · rw [g21, l21, h21]; exact f21
  · rw [g31, l31, h31]; exact f20
  · rw [g12, l12, h12]; exact f12
  · rw [g32, l32, h32]; exact f10
  · rw [g21, g31, g10, g12]; linarith
  · rw [g12, g32, g20, g21]; linarith
  · rw [objP1_two, objP1_two, g30, g31, g32]; linarith

/-- Source-destination graph reversal symmetry of LP P3: reversing node order `(0 ↔ 3, 1 ↔ 2)`
and directed edge orientation preserves the optimal approximate capacity. -/
theorem approxCapP3_reverse_symmetry {ℓ ℓ_rev : Fin 4 → Fin 4 → ℝ}
    (h10 : ℓ_rev 1 0 = ℓ 3 2) (h32 : ℓ_rev 3 2 = ℓ 1 0)
    (h20 : ℓ_rev 2 0 = ℓ 3 1) (h31 : ℓ_rev 3 1 = ℓ 2 0)
    (h21 : ℓ_rev 2 1 = ℓ 2 1) (h12 : ℓ_rev 1 2 = ℓ 1 2) (h30 : ℓ_rev 3 0 = ℓ 3 0) :
    approxCapP3 ℓ_rev = approxCapP3 ℓ := by
  rw [← approxCapP1_two_eq_approxCapP3, ← approxCapP1_two_eq_approxCapP3]
  apply le_antisymm
  · obtain ⟨lam, F, hF, hobj⟩ := exists_optimal_P1_two ℓ_rev
    obtain ⟨hF', hobj'⟩ := isFeasibleP1_two_revMat h32.symm h10.symm h31.symm h20.symm
      h21.symm h12.symm h30.symm hF
    rw [← hobj, ← hobj']
    exact objP1_two_le_approxCapP1 hF'
  · obtain ⟨lam, F, hF, hobj⟩ := exists_optimal_P1_two ℓ
    obtain ⟨hF', hobj'⟩ := isFeasibleP1_two_revMat h10 h32 h20 h31 h21 h12 h30 hF
    rw [← hobj, ← hobj']
    exact objP1_two_le_approxCapP1 hF'

private lemma approxCapP3_projPos_swap {γ a d β₁ β₂ : ℝ} (hd : 0 < d)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hsum : β₁ + β₂ < 1) :
    approxCapP3 (topoLinkCap γ a (projPos d β₂ β₁)) =
      approxCapP3 (topoLinkCap γ a (projPos d β₁ β₂)) := by
  apply approxCapP3_reverse_symmetry
  · rw [topoLinkCap_def, topoLinkCap_def, dist_projPos_10 hd hβ₂, dist_projPos_32 hd hβ₂]
  · rw [topoLinkCap_def, topoLinkCap_def, dist_projPos_32 hd hβ₁, dist_projPos_10 hd hβ₁]
  · rw [topoLinkCap_def, topoLinkCap_def,
      dist_projPos_20 hd (by linarith), dist_projPos_31 hd (by linarith)]
  · rw [topoLinkCap_def, topoLinkCap_def,
      dist_projPos_31 hd (by linarith), dist_projPos_20 hd (by linarith)]
  · rw [topoLinkCap_def, topoLinkCap_def,
      dist_projPos_21 hd (by linarith), dist_projPos_21 hd hsum]
    ring_nf
  · rw [topoLinkCap_def, topoLinkCap_def,
      dist_projPos_12 hd (by linarith), dist_projPos_12 hd hsum]
    ring_nf
  · rw [topoLinkCap_def, topoLinkCap_def, dist_projPos_30 hd, dist_projPos_30 hd]

/-! ### 2. Projection onto the Horizontal Axis and 2D Reduction (Section IV.A Step 1) -/

private lemma abs_sub_x_le_dist (p q : EuclideanSpace ℝ (Fin 2)) :
    |p 0 - q 0| ≤ dist p q := by
  have h := dist_projectX_le p q
  have hpx : dist (projectX p) (projectX q) = |p 0 - q 0| := by
    have h1 : projectX p = point2D (p 0) 0 := by
      ext i; fin_cases i <;> simp
    have h2 : projectX q = point2D (q 0) 0 := by
      ext i; fin_cases i <;> simp
    rw [h1, h2, dist_point2D_zero]
  rwa [hpx] at h

private lemma linkCap_le_of_x_sub {γ a r : ℝ} {p q : EuclideanSpace ℝ (Fin 2)}
    (hγ : 0 < γ) (ha : 0 < a) (hr : 0 < r) (hle : r ≤ p 0 - q 0) :
    linkCap γ a (dist p q) ≤ linkCap γ a r := by
  apply linkCap_antitone hγ ha hr
  have h := abs_sub_x_le_dist p q
  rw [abs_of_pos (by linarith)] at h
  exact le_trans hle h

/-- Section IV.A Step 1 (interior case): projecting a 2-relay topology with
`0 < p₁ 0 < p₂ 0 < d` onto the source-destination axis produces a projected topology
`projPos d β₁ β₂` (`β₁ = p₁ 0 / d`, `β₂ = 1 - p₂ 0 / d`) with at least the same approximate
capacity. -/
theorem approxCapP3_projectX_interior {γ a d : ℝ} {p₁ p₂ : EuclideanSpace ℝ (Fin 2)}
    (hd : 0 < d) (ha : 0 < a) (hγ : 0 < γ)
    (h01 : 0 < p₁ 0) (h12 : p₁ 0 < p₂ 0) (h2d : p₂ 0 < d) :
    let β₁ := p₁ 0 / d
    let β₂ := 1 - p₂ 0 / d
    0 < β₁ ∧ 0 < β₂ ∧ β₁ + β₂ < 1 ∧
      approxCapP3 (topoLinkCap γ a (twoRelayPos d p₁ p₂)) ≤
        approxCapP3 (topoLinkCap γ a (projPos d β₁ β₂)) := by
  intro β₁ β₂
  have hβ₁ : 0 < β₁ := div_pos h01 hd
  have hβ₂ : 0 < β₂ := by have := (div_lt_one hd).2 h2d; linarith
  have hsum : β₁ + β₂ < 1 := by have := div_lt_div_of_pos_right h12 hd; linarith
  refine ⟨hβ₁, hβ₂, hsum, ?_⟩
  have hβ₁d : β₁ * d = p₁ 0 := div_mul_cancel₀ _ hd.ne'
  have hβ₂d : (1 - β₂) * d = p₂ 0 := by
    have : 1 - β₂ = p₂ 0 / d := by ring
    rw [this, div_mul_cancel₀ _ hd.ne']
  have hβ₂d' : β₂ * d = d - p₂ 0 := by linarith [show β₂ * d = d - (1 - β₂) * d by ring]
  have h1m1 : (1 - β₁) * d = d - p₁ 0 := by linarith [show (1 - β₁) * d = d - β₁ * d by ring]
  have hmid : (1 - β₁ - β₂) * d = p₂ 0 - p₁ 0 := by
    linarith [show (1 - β₁ - β₂) * d = (1 - β₂) * d - β₁ * d by ring]
  apply approxCapP3_mono <;> rw [topoLinkCap_def, topoLinkCap_def]
  · rw [dist_projPos_10 hd hβ₁, hβ₁d, twoRelayPos_1, twoRelayPos_0]
    exact linkCap_le_of_x_sub hγ ha h01 (by simp)
  · rw [dist_projPos_20 hd (by linarith), hβ₂d, twoRelayPos_2, twoRelayPos_0]
    exact linkCap_le_of_x_sub hγ ha (by linarith) (by simp)
  · rw [dist_projPos_30 hd, twoRelayPos_3, twoRelayPos_0, dist_point2D_zero, sub_zero,
      abs_of_pos hd]
  · rw [dist_projPos_21 hd hsum, hmid, twoRelayPos_2, twoRelayPos_1]
    exact linkCap_le_of_x_sub hγ ha (by linarith) le_rfl
  · rw [dist_projPos_31 hd (by linarith), h1m1, twoRelayPos_3, twoRelayPos_1]
    exact linkCap_le_of_x_sub hγ ha (by linarith) (by simp)
  · rw [dist_projPos_12 hd hsum, hmid, twoRelayPos_1, twoRelayPos_2, dist_comm]
    exact linkCap_le_of_x_sub hγ ha (by linarith) le_rfl
  · rw [dist_projPos_32 hd hβ₂, hβ₂d', twoRelayPos_3, twoRelayPos_2]
    exact linkCap_le_of_x_sub hγ ha (by linarith) (by simp)

private lemma linkCap_half_lt_cStar {γ a d : ℝ} (hd : 0 < d) (ha : 0 < a) (hγ : 0 < γ)
    (hγd : 3 ^ a < γ / d ^ a) :
    linkCap γ a (d / 2) < cStar γ a d := by
  have h2lt3 : (2 : ℝ) ^ a < 3 ^ a := Real.rpow_lt_rpow (by norm_num) (by norm_num) ha
  have h2lt : (2 : ℝ) ^ a < γ / d ^ a := lt_trans h2lt3 hγd
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : 0 < γ / d ^ a := by positivity
  have hrew : γ / (d / 2) ^ a = 2 ^ a * (γ / d ^ a) := by
    rw [Real.div_rpow hd.le (by norm_num)]
    field_simp
  rw [cStar_def, linkCap_def, linkCap_def, hrew, Real.logb, Real.logb]
  have hmul : 2 ^ a * (γ / d ^ a) < (γ / d ^ a) ^ 2 := by nlinarith
  have hlog : Real.log (2 ^ a * (γ / d ^ a)) < Real.log ((γ / d ^ a) ^ 2) :=
    Real.log_lt_log (by positivity) hmul
  rw [Real.log_pow] at hlog
  push_cast at hlog
  have hdiv : Real.log (2 ^ a * (γ / d ^ a)) / Real.log 2 <
      (2 * Real.log (γ / d ^ a)) / Real.log 2 :=
    div_lt_div_of_pos_right hlog hlog2
  rw [mul_div_assoc] at hdiv
  exact hdiv

private lemma linkCap_lt_cStar {γ a d : ℝ} (ha : 0 < a) (hγd : 3 ^ a < γ / d ^ a) :
    linkCap γ a d < cStar γ a d := by
  have h1 : (1 : ℝ) < 3 ^ a := Real.one_lt_rpow (by norm_num) ha
  have hpos : 0 < linkCap γ a d := linkCap_pos (lt_trans h1 hγd)
  rw [cStar_def]
  linarith

private lemma approxCapP3_le_of_cutD_bound {ℓ : Fin 4 → Fin 4 → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h31 : ℓ 3 1 ≤ M) (h32 : ℓ 3 2 ≤ M) (h30 : ℓ 3 0 ≤ M) :
    approxCapP3 ℓ ≤ M := by
  apply approxCapP3_le_of_forall
  intro lam hlam
  rw [isFeasibleSchedule3_iff] at hlam
  rcases hlam with ⟨-, -, -, -, -, hRx3, -, -, hnn30, -, hnn31, -, hnn32⟩
  have hcut : cutD ℓ lam ≤ M := by
    rw [cutD_def]
    have h1 := mul_le_mul_of_nonneg_left h31 hnn31
    have h2 := mul_le_mul_of_nonneg_left h32 hnn32
    have h3 := mul_le_mul_of_nonneg_left h30 hnn30
    nlinarith
  rw [minCut3_def]
  exact le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) hcut

private lemma approxCapP3_le_of_cutE_bound {ℓ : Fin 4 → Fin 4 → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h10 : ℓ 1 0 ≤ M) (h20 : ℓ 2 0 ≤ M) (h30 : ℓ 3 0 ≤ M) :
    approxCapP3 ℓ ≤ M := by
  apply approxCapP3_le_of_forall
  intro lam hlam
  rw [isFeasibleSchedule3_iff] at hlam
  rcases hlam with ⟨hTx0, -, -, -, -, -, hnn10, hnn20, hnn30, -, -, -, -⟩
  have hcut : cutE ℓ lam ≤ M := by
    rw [cutE_def]
    have h1 := mul_le_mul_of_nonneg_left h10 hnn10
    have h2 := mul_le_mul_of_nonneg_left h20 hnn20
    have h3 := mul_le_mul_of_nonneg_left h30 hnn30
    nlinarith
  rw [minCut3_def]
  exact le_trans (le_trans (min_le_left _ _) (min_le_right _ _)) hcut

private lemma reduce_ordered_validTwoRelayPos {γ a d : ℝ} {p₁ p₂ : EuclideanSpace ℝ (Fin 2)}
    (hd : 0 < d) (ha : 1 < a) (hγ : 0 < γ) (hγd : 3 ^ a < γ / d ^ a)
    (hvalid : ValidTwoRelayPos d p₁ p₂) (hord : p₁ 0 ≤ p₂ 0) :
    approxCapP3 (topoLinkCap γ a (twoRelayPos d p₁ p₂)) < cStar γ a d ∨
      ∃ β₁ β₂ : ℝ, 0 < β₁ ∧ 0 < β₂ ∧ β₁ + β₂ < 1 ∧
        approxCapP3 (topoLinkCap γ a (twoRelayPos d p₁ p₂)) ≤
          approxCapP3 (topoLinkCap γ a (projPos d β₁ β₂)) := by
  have ha0 : 0 < a := by linarith
  have h1lt3 : (1 : ℝ) < 3 ^ a := Real.one_lt_rpow (by norm_num) ha0
  have hℓ4_pos : 0 < linkCap γ a d := linkCap_pos (lt_trans h1lt3 hγd)
  have hℓhalf_pos : 0 < linkCap γ a (d / 2) :=
    lt_of_lt_of_le hℓ4_pos (linkCap_antitone hγ ha0 (by linarith) (by linarith))
  have hhalf_lt : linkCap γ a (d / 2) < cStar γ a d := linkCap_half_lt_cStar hd ha0 hγ hγd
  have hfull_lt : linkCap γ a d < cStar γ a d := linkCap_lt_cStar ha0 hγd
  have h30_eq : topoLinkCap γ a (twoRelayPos d p₁ p₂) 3 0 = linkCap γ a d := by
    rw [topoLinkCap_def, twoRelayPos_3, twoRelayPos_0, dist_point2D_zero, sub_zero, abs_of_pos hd]
  by_cases hp2_le0 : p₂ 0 ≤ 0
  · left
    refine lt_of_le_of_lt (approxCapP3_le_of_cutD_bound hℓ4_pos.le ?_ ?_ h30_eq.le) hfull_lt
    · rw [topoLinkCap_def, twoRelayPos_3, twoRelayPos_1]
      exact linkCap_le_of_x_sub hγ ha0 hd (by simp; linarith)
    · rw [topoLinkCap_def, twoRelayPos_3, twoRelayPos_2]
      exact linkCap_le_of_x_sub hγ ha0 hd (by simp; linarith)
  push Not at hp2_le0
  by_cases hd_le_p1 : d ≤ p₁ 0
  · left
    refine lt_of_le_of_lt (approxCapP3_le_of_cutE_bound hℓ4_pos.le ?_ ?_ h30_eq.le) hfull_lt
    · rw [topoLinkCap_def, twoRelayPos_1, twoRelayPos_0]
      exact linkCap_le_of_x_sub hγ ha0 hd (by simp; linarith)
    · rw [topoLinkCap_def, twoRelayPos_2, twoRelayPos_0]
      exact linkCap_le_of_x_sub hγ ha0 hd (by simp; linarith)
  push Not at hd_le_p1
  by_cases hp1_le0 : p₁ 0 ≤ 0
  · by_cases hd_le_p2 : d ≤ p₂ 0
    · left
      have hℓ20 : topoLinkCap γ a (twoRelayPos d p₁ p₂) 2 0 ≤ linkCap γ a d := by
        rw [topoLinkCap_def, twoRelayPos_2, twoRelayPos_0]
        exact linkCap_le_of_x_sub hγ ha0 hd (by simp; linarith)
      have hℓ31 : topoLinkCap γ a (twoRelayPos d p₁ p₂) 3 1 ≤ linkCap γ a d := by
        rw [topoLinkCap_def, twoRelayPos_3, twoRelayPos_1]
        exact linkCap_le_of_x_sub hγ ha0 hd (by simp; linarith)
      have hℓ21 : topoLinkCap γ a (twoRelayPos d p₁ p₂) 2 1 ≤ linkCap γ a d := by
        rw [topoLinkCap_def, twoRelayPos_2, twoRelayPos_1]
        exact linkCap_le_of_x_sub hγ ha0 hd (by linarith)
      obtain ⟨lam, hlam, hopt⟩ := exists_optimal_P3 (topoLinkCap γ a (twoRelayPos d p₁ p₂))
      rw [← hopt, cStar_def]
      rw [isFeasibleSchedule3_iff] at hlam
      rcases hlam with ⟨hTx0, hTx1, -, -, -, -, h10, h20, h30, h21, h31, -, -⟩
      rcases eq_or_lt_of_le h10 with h10_eq | h10_pos
      · have hE : cutE (topoLinkCap γ a (twoRelayPos d p₁ p₂)) lam ≤ linkCap γ a d := by
          rw [cutE_def, ← h10_eq, zero_mul, zero_add, h30_eq]
          nlinarith [mul_le_mul_of_nonneg_left hℓ20 h20]
        have hmin : minCut3 (topoLinkCap γ a (twoRelayPos d p₁ p₂)) lam ≤
            cutE (topoLinkCap γ a (twoRelayPos d p₁ p₂)) lam := by
          rw [minCut3_def]; exact le_trans (min_le_left _ _) (min_le_right _ _)
        linarith
      · have hF : cutF (topoLinkCap γ a (twoRelayPos d p₁ p₂)) lam ≤
            (2 - lam 1 0) * linkCap γ a d := by
          rw [cutF_def, h30_eq]
          nlinarith [mul_le_mul_of_nonneg_left hℓ21 h21,
            mul_le_mul_of_nonneg_left hℓ31 h31, mul_le_mul_of_nonneg_left hℓ20 h20]
        have hmin : minCut3 (topoLinkCap γ a (twoRelayPos d p₁ p₂)) lam ≤
            cutF (topoLinkCap γ a (twoRelayPos d p₁ p₂)) lam := by
          rw [minCut3_def]; exact le_trans (min_le_right _ _) (min_le_left _ _)
        nlinarith
    · push Not at hd_le_p2
      right
      have hp1_ne : p₁ ≠ point2D 0 0 := by
        simpa [twoRelayPos_1, twoRelayPos_0] using
          (validTwoRelayPos_iff d p₁ p₂).1 hvalid (show (1 : Fin 4) ≠ 0 by decide)
      have hd10_pos : 0 < dist p₁ (point2D 0 0) := dist_pos.2 hp1_ne
      set δ := min (dist p₁ (point2D 0 0)) (p₂ 0) / 2 with hδ_def
      have hδ_pos : 0 < δ := by positivity
      have hδ_lt1 : δ < dist p₁ (point2D 0 0) := by
        linarith [min_le_left (dist p₁ (point2D 0 0)) (p₂ 0)]
      have hδ_lt2 : δ < p₂ 0 := by linarith [min_le_right (dist p₁ (point2D 0 0)) (p₂ 0)]
      set β₁ := δ / d
      set β₂ := 1 - p₂ 0 / d
      have hβ₁ : 0 < β₁ := div_pos hδ_pos hd
      have hβ₂ : 0 < β₂ := by have := (div_lt_one hd).2 hd_le_p2; linarith
      have hsum : β₁ + β₂ < 1 := by have := div_lt_div_of_pos_right hδ_lt2 hd; linarith
      refine ⟨β₁, β₂, hβ₁, hβ₂, hsum, ?_⟩
      have hβ₁d : β₁ * d = δ := div_mul_cancel₀ _ hd.ne'
      have h1mβ₂d : (1 - β₂) * d = p₂ 0 := by
        have : 1 - β₂ = p₂ 0 / d := by ring
        rw [this, div_mul_cancel₀ _ hd.ne']
      have hβ₂d : β₂ * d = d - p₂ 0 := by linarith [show β₂ * d = d - (1 - β₂) * d by ring]
      have h1mβ₁d : (1 - β₁) * d = d - δ := by linarith [show (1 - β₁) * d = d - β₁ * d by ring]
      have hmid : (1 - β₁ - β₂) * d = p₂ 0 - δ := by
        linarith [show (1 - β₁ - β₂) * d = (1 - β₂) * d - β₁ * d by ring]
      apply approxCapP3_mono <;> rw [topoLinkCap_def, topoLinkCap_def]
      · rw [dist_projPos_10 hd hβ₁, hβ₁d, twoRelayPos_1, twoRelayPos_0]
        exact linkCap_antitone hγ ha0 hδ_pos hδ_lt1.le
      · rw [dist_projPos_20 hd (by linarith), h1mβ₂d, twoRelayPos_2, twoRelayPos_0]
        exact linkCap_le_of_x_sub hγ ha0 hp2_le0 (by simp)
      · rw [dist_projPos_30 hd, twoRelayPos_3, twoRelayPos_0, dist_point2D_zero, sub_zero,
          abs_of_pos hd]
      · rw [dist_projPos_21 hd hsum, hmid, twoRelayPos_2, twoRelayPos_1]
        exact linkCap_le_of_x_sub hγ ha0 (by linarith) (by linarith)
      · rw [dist_projPos_31 hd (by linarith), h1mβ₁d, twoRelayPos_3, twoRelayPos_1]
        exact linkCap_le_of_x_sub hγ ha0 (by linarith) (by simp; linarith)
      · rw [dist_projPos_12 hd hsum, hmid, twoRelayPos_1, twoRelayPos_2, dist_comm]
        exact linkCap_le_of_x_sub hγ ha0 (by linarith) (by linarith)
      · rw [dist_projPos_32 hd hβ₂, hβ₂d, twoRelayPos_3, twoRelayPos_2]
        exact linkCap_le_of_x_sub hγ ha0 (by linarith) (by simp)
  · push Not at hp1_le0
    by_cases hd_le_p2 : d ≤ p₂ 0
    · right
      have hp2_ne : point2D d 0 ≠ p₂ := by
        simpa [twoRelayPos_3, twoRelayPos_2] using
          (validTwoRelayPos_iff d p₁ p₂).1 hvalid (show (3 : Fin 4) ≠ 2 by decide)
      have hd32_pos : 0 < dist (point2D d 0) p₂ := dist_pos.2 hp2_ne
      set δ := min (dist (point2D d 0) p₂) (d - p₁ 0) / 2 with hδ_def
      have hδ_pos : 0 < δ := by positivity
      have hδ_lt1 : δ < dist (point2D d 0) p₂ := by
        linarith [min_le_left (dist (point2D d 0) p₂) (d - p₁ 0)]
      have hδ_lt2 : δ < d - p₁ 0 := by
        linarith [min_le_right (dist (point2D d 0) p₂) (d - p₁ 0)]
      set β₁ := p₁ 0 / d
      set β₂ := δ / d
      have hβ₁ : 0 < β₁ := div_pos hp1_le0 hd
      have hβ₂ : 0 < β₂ := div_pos hδ_pos hd
      have hsum : β₁ + β₂ < 1 := by
        have := (div_lt_one hd).2 (show p₁ 0 + δ < d by linarith)
        linarith [add_div (p₁ 0) δ d]
      refine ⟨β₁, β₂, hβ₁, hβ₂, hsum, ?_⟩
      have hβ₁d : β₁ * d = p₁ 0 := div_mul_cancel₀ _ hd.ne'
      have hβ₂d : β₂ * d = δ := div_mul_cancel₀ _ hd.ne'
      have h1mβ₂d : (1 - β₂) * d = d - δ := by linarith [show (1 - β₂) * d = d - β₂ * d by ring]
      have h1mβ₁d : (1 - β₁) * d = d - p₁ 0 := by
        linarith [show (1 - β₁) * d = d - β₁ * d by ring]
      have hmid : (1 - β₁ - β₂) * d = d - p₁ 0 - δ := by
        linarith [show (1 - β₁ - β₂) * d = d - β₁ * d - β₂ * d by ring]
      apply approxCapP3_mono <;> rw [topoLinkCap_def, topoLinkCap_def]
      · rw [dist_projPos_10 hd hβ₁, hβ₁d, twoRelayPos_1, twoRelayPos_0]
        exact linkCap_le_of_x_sub hγ ha0 hp1_le0 (by simp)
      · rw [dist_projPos_20 hd (by linarith), h1mβ₂d, twoRelayPos_2, twoRelayPos_0]
        exact linkCap_le_of_x_sub hγ ha0 (by linarith) (by simp; linarith)
      · rw [dist_projPos_30 hd, twoRelayPos_3, twoRelayPos_0, dist_point2D_zero, sub_zero,
          abs_of_pos hd]
      · rw [dist_projPos_21 hd hsum, hmid, twoRelayPos_2, twoRelayPos_1]
        exact linkCap_le_of_x_sub hγ ha0 (by linarith) (by linarith)
      · rw [dist_projPos_31 hd (by linarith), h1mβ₁d, twoRelayPos_3, twoRelayPos_1]
        exact linkCap_le_of_x_sub hγ ha0 (by linarith) (by simp)
      · rw [dist_projPos_12 hd hsum, hmid, twoRelayPos_1, twoRelayPos_2, dist_comm]
        exact linkCap_le_of_x_sub hγ ha0 (by linarith) (by linarith)
      · rw [dist_projPos_32 hd hβ₂, hβ₂d, twoRelayPos_3, twoRelayPos_2]
        exact linkCap_antitone hγ ha0 hδ_pos hδ_lt1.le
    · push Not at hd_le_p2
      rcases eq_or_lt_of_le hord with heq | hlt
      · left
        have h30_half : topoLinkCap γ a (twoRelayPos d p₁ p₂) 3 0 ≤ linkCap γ a (d / 2) := by
          rw [h30_eq]; exact linkCap_antitone hγ ha0 (by linarith) (by linarith)
        rcases le_total (d / 2) (p₁ 0) with hge | hle
        · refine lt_of_le_of_lt (approxCapP3_le_of_cutE_bound hℓhalf_pos.le ?_ ?_ h30_half)
            hhalf_lt
          · rw [topoLinkCap_def, twoRelayPos_1, twoRelayPos_0]
            exact linkCap_le_of_x_sub hγ ha0 (by linarith) (by simp; linarith)
          · rw [topoLinkCap_def, twoRelayPos_2, twoRelayPos_0]
            exact linkCap_le_of_x_sub hγ ha0 (by linarith) (by simp; linarith)
        · refine lt_of_le_of_lt (approxCapP3_le_of_cutD_bound hℓhalf_pos.le ?_ ?_ h30_half)
            hhalf_lt
          · rw [topoLinkCap_def, twoRelayPos_3, twoRelayPos_1]
            exact linkCap_le_of_x_sub hγ ha0 (by linarith) (by simp; linarith)
          · rw [topoLinkCap_def, twoRelayPos_3, twoRelayPos_2]
            exact linkCap_le_of_x_sub hγ ha0 (by linarith) (by simp; linarith)
      · right
        obtain ⟨hβ₁, hβ₂, hsum, hle⟩ :=
          approxCapP3_projectX_interior hd ha0 hγ hp1_le0 hlt hd_le_p2
        exact ⟨p₁ 0 / d, 1 - p₂ 0 / d, hβ₁, hβ₂, hsum, hle⟩

/-- Complete Section IV.A Step 1 reduction: for every valid planar 2-relay topology under
`γ / d ^ a > 3 ^ a` and `a > 1`, either its approximate capacity is strictly below `cStar γ a d`
or it is upper-bounded by some projected interior topology `projPos d β₁ β₂`. -/
theorem reduce_validTwoRelayPos_to_proj_or_lt_cStar {γ a d : ℝ}
    {p₁ p₂ : EuclideanSpace ℝ (Fin 2)}
    (hd : 0 < d) (ha : 1 < a) (hγ : 0 < γ) (hγd : 3 ^ a < γ / d ^ a)
    (hvalid : ValidTwoRelayPos d p₁ p₂) :
    approxCapP3 (topoLinkCap γ a (twoRelayPos d p₁ p₂)) < cStar γ a d ∨
      ∃ β₁ β₂ : ℝ, 0 < β₁ ∧ 0 < β₂ ∧ β₁ + β₂ < 1 ∧
        approxCapP3 (topoLinkCap γ a (twoRelayPos d p₁ p₂)) ≤
          approxCapP3 (topoLinkCap γ a (projPos d β₁ β₂)) := by
  rcases le_total (p₁ 0) (p₂ 0) with hord | hord
  · exact reduce_ordered_validTwoRelayPos hd ha hγ hγd hvalid hord
  · have hvalid' : ValidTwoRelayPos d p₂ p₁ := by
      rw [validTwoRelayPos_iff] at hvalid ⊢
      intro i j hij
      have hswap_ne : swapIdx i ≠ swapIdx j := by
        intro h
        apply hij
        fin_cases i <;> fin_cases j <;> simp [swapIdx] at h ⊢
      have hne := hvalid hswap_ne
      have hpos : ∀ k : Fin 4, twoRelayPos d p₂ p₁ k = twoRelayPos d p₁ p₂ (swapIdx k) := by
        intro k; fin_cases k <;> simp [swapIdx]
      rw [hpos i, hpos j]
      exact hne
    have hres := reduce_ordered_validTwoRelayPos hd ha hγ hγd hvalid' hord
    rwa [approxCapP3_swap_relays] at hres

/-! ### 3. Appendix A and Lemma 1 (Reduction to Symmetric Networks) -/

private lemma proj_linkCap_order {γ a d β₁ β₂ : ℝ} (hd : 0 < d) (ha : 0 < a) (hγ : 0 < γ)
    (hγd : 1 < γ / d ^ a) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hsum : β₁ + β₂ < 1) :
    let ℓ := topoLinkCap γ a (projPos d β₁ β₂)
    0 < ℓ 3 0 ∧ ℓ 3 0 < ℓ 2 0 ∧ ℓ 2 0 < ℓ 1 0 ∧
    ℓ 3 0 < ℓ 3 1 ∧ ℓ 3 1 < ℓ 3 2 ∧
    ℓ 2 0 < ℓ 2 1 ∧ ℓ 3 1 < ℓ 2 1 ∧ ℓ 2 1 = ℓ 1 2 := by
  intro ℓ
  have h30 : ℓ 3 0 = linkCap γ a d := by
    simp only [ℓ, topoLinkCap_def]; rw [dist_projPos_30 hd]
  have h10 : ℓ 1 0 = linkCap γ a (β₁ * d) := by
    simp only [ℓ, topoLinkCap_def]; rw [dist_projPos_10 hd hβ₁]
  have h20 : ℓ 2 0 = linkCap γ a ((1 - β₂) * d) := by
    simp only [ℓ, topoLinkCap_def]; rw [dist_projPos_20 hd (by linarith)]
  have h31 : ℓ 3 1 = linkCap γ a ((1 - β₁) * d) := by
    simp only [ℓ, topoLinkCap_def]; rw [dist_projPos_31 hd (by linarith)]
  have h32 : ℓ 3 2 = linkCap γ a (β₂ * d) := by
    simp only [ℓ, topoLinkCap_def]; rw [dist_projPos_32 hd hβ₂]
  have h21 : ℓ 2 1 = linkCap γ a ((1 - β₁ - β₂) * d) := by
    simp only [ℓ, topoLinkCap_def]; rw [dist_projPos_21 hd hsum]
  have h12 : ℓ 1 2 = linkCap γ a ((1 - β₁ - β₂) * d) := by
    simp only [ℓ, topoLinkCap_def]; rw [dist_projPos_12 hd hsum]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h30]; exact linkCap_pos hγd
  · rw [h30, h20]; exact linkCap_strictAnti hγ ha (by nlinarith) (by nlinarith)
  · rw [h20, h10]; exact linkCap_strictAnti hγ ha (by nlinarith) (by nlinarith)
  · rw [h30, h31]; exact linkCap_strictAnti hγ ha (by nlinarith) (by nlinarith)
  · rw [h31, h32]; exact linkCap_strictAnti hγ ha (by nlinarith) (by nlinarith)
  · rw [h20, h21]; exact linkCap_strictAnti hγ ha (by nlinarith) (by nlinarith)
  · rw [h31, h21]; exact linkCap_strictAnti hγ ha (by nlinarith) (by nlinarith)
  · rw [h21, h12]

/-- Appendix A: on any projected interior topology `projPos d β₁ β₂`, there exists an optimal
LP P1 solution with zero backflow (`F 1 2 = 0`) and zero back-link activation (`lam 1 2 = 0`). -/
theorem exists_optimal_P1_proj_zero_backflow {γ a d β₁ β₂ : ℝ}
    (hd : 0 < d) (ha : 0 < a) (hγ : 0 < γ) (hγd : 1 < γ / d ^ a)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hsum : β₁ + β₂ < 1) :
    let ℓ := topoLinkCap γ a (projPos d β₁ β₂)
    ∃ lam F, IsFeasibleP1 2 ℓ lam F ∧ objP1 2 F = approxCapP1 2 ℓ ∧
      F 1 2 = 0 ∧ lam 1 2 = 0 := by
  intro ℓ
  obtain ⟨h30p, h30_20, h20_10, h30_31, h31_32, h20_21, h31_21, h21_12⟩ :=
    proj_linkCap_order hd ha hγ hγd hβ₁ hβ₂ hsum
  by_cases hβ₂_ge : 1 / 2 ≤ β₂
  · have h32_le_20 : ℓ 3 2 ≤ ℓ 2 0 := by
      simp only [ℓ, topoLinkCap_def]
      rw [dist_projPos_32 hd hβ₂, dist_projPos_20 hd (by linarith)]
      exact linkCap_antitone hγ ha (by nlinarith) (by nlinarith)
    have hopt_le : approxCapP1 2 ℓ ≤ ℓ 3 2 := by
      rw [approxCapP1_two_eq_approxCapP3]
      exact approxCapP3_le_of_cutD_bound (by linarith) h31_32.le le_rfl (by linarith)
    let lam : Fin 4 → Fin 4 → ℝ := fun j i =>
      match j, i with | 2, 0 => 1 | 3, 2 => 1 | _, _ => 0
    let F : Fin 4 → Fin 4 → ℝ := fun j i =>
      match j, i with | 2, 0 => ℓ 3 2 | 3, 2 => ℓ 3 2 | _, _ => 0
    have hP1 : IsFeasibleP1 2 ℓ lam F := by
      rw [isFeasibleP1_two_iff, isFeasibleSchedule3_iff]
      simp only [lam, F]
      refine ⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
        by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
        by linarith⟩,
        ⟨le_rfl, by simp⟩, ⟨by linarith, by linarith⟩, ⟨le_rfl, by simp⟩,
        ⟨le_rfl, by simp⟩, ⟨le_rfl, by simp⟩, ⟨le_rfl, by simp⟩,
        ⟨by linarith, by linarith⟩, trivial, by linarith⟩
    refine ⟨lam, F, hP1, le_antisymm (objP1_two_le_approxCapP1 hP1) ?_, rfl, rfl⟩
    rw [objP1_two]
    simp only [F]
    linarith
  push Not at hβ₂_ge
  by_cases hβ₁_ge : 1 / 2 ≤ β₁
  · have h10_le_31 : ℓ 1 0 ≤ ℓ 3 1 := by
      simp only [ℓ, topoLinkCap_def]
      rw [dist_projPos_10 hd hβ₁, dist_projPos_31 hd (by linarith)]
      exact linkCap_antitone hγ ha (by nlinarith) (by nlinarith)
    have hopt_le : approxCapP1 2 ℓ ≤ ℓ 1 0 := by
      rw [approxCapP1_two_eq_approxCapP3]
      exact approxCapP3_le_of_cutE_bound (by linarith) le_rfl h20_10.le (by linarith)
    let lam : Fin 4 → Fin 4 → ℝ := fun j i =>
      match j, i with | 1, 0 => 1 | 3, 1 => 1 | _, _ => 0
    let F : Fin 4 → Fin 4 → ℝ := fun j i =>
      match j, i with | 1, 0 => ℓ 1 0 | 3, 1 => ℓ 1 0 | _, _ => 0
    have hP1 : IsFeasibleP1 2 ℓ lam F := by
      rw [isFeasibleP1_two_iff, isFeasibleSchedule3_iff]
      simp only [lam, F]
      refine ⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
        by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
        by linarith⟩,
        ⟨by linarith, by linarith⟩, ⟨le_rfl, by simp⟩, ⟨le_rfl, by simp⟩,
        ⟨le_rfl, by simp⟩, ⟨by linarith, by linarith⟩, ⟨le_rfl, by simp⟩,
        ⟨le_rfl, by simp⟩, by linarith, trivial⟩
    refine ⟨lam, F, hP1, le_antisymm (objP1_two_le_approxCapP1 hP1) ?_, rfl, rfl⟩
    rw [objP1_two]
    simp only [F]
    linarith
  push Not at hβ₁_ge
  have h20_lt_32 : ℓ 2 0 < ℓ 3 2 := by
    simp only [ℓ, topoLinkCap_def]
    rw [dist_projPos_20 hd (by linarith), dist_projPos_32 hd hβ₂]
    exact linkCap_strictAnti hγ ha (by nlinarith) (by nlinarith)
  have h31_lt_10 : ℓ 3 1 < ℓ 1 0 := by
    simp only [ℓ, topoLinkCap_def]
    rw [dist_projPos_31 hd (by linarith), dist_projPos_10 hd hβ₁]
    exact linkCap_strictAnti hγ ha (by nlinarith) (by nlinarith)
  obtain ⟨lam, F, hP1, hopt⟩ := exists_optimal_P1_two ℓ
  rw [isFeasibleP1_two_iff] at hP1
  rcases hP1 with ⟨hlam, ⟨hF10_0, hF10_u⟩, ⟨hF20_0, hF20_u⟩, ⟨hF30_0, hF30_u⟩,
    ⟨hF21_0, hF21_u⟩, ⟨hF31_0, hF31_u⟩, ⟨hF12_0, hF12_u⟩, ⟨hF32_0, hF32_u⟩, hc1, hc2⟩
  set c := min (F 2 1) (F 1 2)
  have hc_nn : 0 ≤ c := le_min hF21_0 hF12_0
  have hc_21 : c ≤ F 2 1 := min_le_left _ _
  have hc_12 : c ≤ F 1 2 := min_le_right _ _
  set f := F 1 2 - c
  have hf_nn : 0 ≤ f := by linarith
  rcases eq_or_lt_of_le hf_nn with hf0 | hf_pos
  · let lam' : Fin 4 → Fin 4 → ℝ := fun j i =>
      match j, i with | 1, 2 => 0 | _, _ => lam j i
    let F' : Fin 4 → Fin 4 → ℝ := fun j i =>
      match j, i with | 2, 1 => F 2 1 - c | 1, 2 => 0 | _, _ => F j i
    have hlam' : IsFeasibleSchedule3 lam' := by
      rw [isFeasibleSchedule3_iff] at hlam ⊢
      rcases hlam with ⟨hTx0, hTx1, hTx2, hRx1, hRx2, hRx3,
        l10, l20, l30, l21, l31, l12, l32⟩
      simp only [lam']
      exact ⟨hTx0, hTx1, by linarith, by linarith, hRx2, hRx3,
        l10, l20, l30, l21, l31, le_rfl, l32⟩
    have hP1' : IsFeasibleP1 2 ℓ lam' F' := by
      rw [isFeasibleP1_two_iff]
      simp only [lam', F']
      refine ⟨hlam', ⟨hF10_0, hF10_u⟩, ⟨hF20_0, hF20_u⟩, ⟨hF30_0, hF30_u⟩,
        ⟨by linarith, by linarith⟩, ⟨hF31_0, hF31_u⟩, ⟨le_rfl, by simp⟩,
        ⟨hF32_0, hF32_u⟩, ?_, ?_⟩ <;> linarith
    refine ⟨lam', F', hP1', ?_, rfl, rfl⟩
    rw [← hopt, objP1_two, objP1_two]
    simp only [F']
  · have h21_eq_c : F 2 1 = c := by
      rcases le_total (F 2 1) (F 1 2) with h | h
      · exact (min_eq_left h).symm
      · have : c = F 1 2 := min_eq_right h
        linarith
    have h31_eq : F 3 1 = F 1 0 + f := by linarith
    have h20_eq : F 2 0 = F 3 2 + f := by linarith
    have hℓ10p : 0 < ℓ 1 0 := by linarith
    have hℓ20p : 0 < ℓ 2 0 := by linarith
    have hℓ31p : 0 < ℓ 3 1 := by linarith
    have hℓ32p : 0 < ℓ 3 2 := by linarith
    have hℓ21p : 0 < ℓ 2 1 := by linarith
    let F'' : Fin 4 → Fin 4 → ℝ := fun j i =>
      match j, i with
      | 1, 0 => F 1 0 + f
      | 2, 0 => F 3 2
      | 3, 0 => F 3 0
      | 2, 1 => f
      | 3, 1 => F 1 0
      | 1, 2 => 0
      | 3, 2 => F 2 0
      | _, _ => 0
    let lam'' : Fin 4 → Fin 4 → ℝ := fun j i =>
      match j, i with | 1, 2 => 0 | _, _ => F'' j i / ℓ j i
    have hlam_s := (isFeasibleSchedule3_iff lam).1 hlam
    rcases hlam_s with ⟨hTx0, hTx1, hTx2, hRx1, hRx2, hRx3,
      l10, l20, l30, l21, l31, l12, l32⟩
    have hd10 : F 1 0 / ℓ 1 0 ≤ lam 1 0 := (div_le_iff₀ hℓ10p).2 hF10_u
    have hd20 : F 2 0 / ℓ 2 0 ≤ lam 2 0 := (div_le_iff₀ hℓ20p).2 hF20_u
    have hd30 : F 3 0 / ℓ 3 0 ≤ lam 3 0 := (div_le_iff₀ h30p).2 hF30_u
    have hd31 : F 3 1 / ℓ 3 1 ≤ lam 3 1 := (div_le_iff₀ hℓ31p).2 hF31_u
    have hd32 : F 3 2 / ℓ 3 2 ≤ lam 3 2 := (div_le_iff₀ hℓ32p).2 hF32_u
    have hlam'' : IsFeasibleSchedule3 lam'' := by
      rw [isFeasibleSchedule3_iff]
      simp only [lam'', F'']
      have htx0 : (F 1 0 + f) / ℓ 1 0 + F 3 2 / ℓ 2 0 + F 3 0 / ℓ 3 0 ≤ 1 := by
        have h1 : f / ℓ 1 0 ≤ f / ℓ 2 0 :=
          div_le_div_of_nonneg_left hf_nn hℓ20p h20_10.le
        have h2 : (F 1 0 + f) / ℓ 1 0 + F 3 2 / ℓ 2 0 =
            F 1 0 / ℓ 1 0 + F 2 0 / ℓ 2 0 + (f / ℓ 1 0 - f / ℓ 2 0) := by
          rw [h20_eq]; ring
        linarith
      have htx1 : f / ℓ 2 1 + F 1 0 / ℓ 3 1 ≤ 1 := by
        have h1 : f / ℓ 2 1 ≤ f / ℓ 3 1 :=
          div_le_div_of_nonneg_left hf_nn hℓ31p h31_21.le
        have h2 : f / ℓ 3 1 + F 1 0 / ℓ 3 1 = F 3 1 / ℓ 3 1 := by
          rw [h31_eq]; ring
        linarith
      have htx2 : (0 : ℝ) + F 2 0 / ℓ 3 2 ≤ 1 := by
        have h1 : F 2 0 / ℓ 3 2 ≤ F 2 0 / ℓ 2 0 :=
          div_le_div_of_nonneg_left hF20_0 hℓ20p h20_lt_32.le
        linarith
      have hrx1 : (F 1 0 + f) / ℓ 1 0 + 0 ≤ 1 := by
        rw [← h31_eq]
        have h1 : F 3 1 / ℓ 1 0 ≤ F 3 1 / ℓ 3 1 :=
          div_le_div_of_nonneg_left hF31_0 hℓ31p h31_lt_10.le
        linarith
      have hrx2 : F 3 2 / ℓ 2 0 + f / ℓ 2 1 ≤ 1 := by
        have h1 : f / ℓ 2 1 ≤ f / ℓ 2 0 :=
          div_le_div_of_nonneg_left hf_nn hℓ20p h20_21.le
        have h2 : F 3 2 / ℓ 2 0 + f / ℓ 2 0 = F 2 0 / ℓ 2 0 := by
          rw [h20_eq]; ring
        linarith
      have hrx3 : F 3 0 / ℓ 3 0 + F 1 0 / ℓ 3 1 + F 2 0 / ℓ 3 2 ≤ 1 := by
        have h1 : f / ℓ 3 2 ≤ f / ℓ 3 1 :=
          div_le_div_of_nonneg_left hf_nn hℓ31p h31_32.le
        have h2 : F 1 0 / ℓ 3 1 + F 2 0 / ℓ 3 2 =
            F 3 1 / ℓ 3 1 + F 3 2 / ℓ 3 2 + (f / ℓ 3 2 - f / ℓ 3 1) := by
          rw [h31_eq, h20_eq]; ring
        linarith
      exact ⟨htx0, htx1, htx2, hrx1, hrx2, hrx3,
        div_nonneg (by linarith) hℓ10p.le, div_nonneg hF32_0 hℓ20p.le,
        div_nonneg hF30_0 h30p.le, div_nonneg hf_nn hℓ21p.le,
        div_nonneg hF10_0 hℓ31p.le, le_rfl, div_nonneg hF20_0 hℓ32p.le⟩
    have hP1'' : IsFeasibleP1 2 ℓ lam'' F'' := by
      rw [isFeasibleP1_two_iff]
      simp only [lam'', F'']
      refine ⟨hlam'',
        ⟨by linarith, by rw [div_mul_cancel₀ _ hℓ10p.ne']⟩,
        ⟨hF32_0, by rw [div_mul_cancel₀ _ hℓ20p.ne']⟩,
        ⟨hF30_0, by rw [div_mul_cancel₀ _ h30p.ne']⟩,
        ⟨hf_nn, by rw [div_mul_cancel₀ _ hℓ21p.ne']⟩,
        ⟨hF10_0, by rw [div_mul_cancel₀ _ hℓ31p.ne']⟩,
        ⟨le_rfl, by simp⟩,
        ⟨hF20_0, by rw [div_mul_cancel₀ _ hℓ32p.ne']⟩,
        by linarith, by linarith⟩
    refine ⟨lam'', F'', hP1'', ?_, rfl, rfl⟩
    rw [← hopt, objP1_two, objP1_two]
    simp only [F'']
    linarith

/-- Helper for Appendix A Step 1 (lines 751–789): given an optimal P1 solution with
`F 1 2 = 0`, `lam 1 2 = 0`, `lam 3 1 + lam 2 1 = 1`, and `lam 2 0 + lam 2 1 < 1`,
construct another optimal solution satisfying both `lam' 3 1 + lam' 2 1 = 1` and
`lam' 2 0 + lam' 2 1 = 1`. -/
private lemma proj_step1_balance_left {γ a d β₁ β₂ : ℝ}
    (hd : 0 < d) (ha : 0 < a) (hγ : 0 < γ) (hγd : 1 < γ / d ^ a)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hsum : β₁ + β₂ < 1)
    {lam F : Fin 4 → Fin 4 → ℝ}
    (hP1 : IsFeasibleP1 2 (topoLinkCap γ a (projPos d β₁ β₂)) lam F)
    (hF12 : F 1 2 = 0) (hlam12 : lam 1 2 = 0)
    (hTx1 : lam 3 1 + lam 2 1 = 1) (hRx2 : lam 2 0 + lam 2 1 < 1) :
    let ℓ := topoLinkCap γ a (projPos d β₁ β₂)
    ∃ lam' F', IsFeasibleP1 2 ℓ lam' F' ∧ objP1 2 F' = objP1 2 F ∧
      F' 1 2 = 0 ∧ lam' 1 2 = 0 ∧
      lam' 3 1 + lam' 2 1 = 1 ∧ lam' 2 0 + lam' 2 1 = 1 := by
  intro ℓ
  obtain ⟨h30p, h30_20, _, h30_31, h31_32, _, h31_21, _⟩ :=
    proj_linkCap_order hd ha hγ hγd hβ₁ hβ₂ hsum
  rw [isFeasibleP1_two_iff] at hP1
  rcases hP1 with ⟨hlam, ⟨hF10_0, hF10_u⟩, ⟨hF20_0, hF20_u⟩, ⟨hF30_0, hF30_u⟩,
    ⟨hF21_0, hF21_u⟩, ⟨hF31_0, hF31_u⟩, _, ⟨hF32_0, hF32_u⟩, hc1, hc2⟩
  rw [isFeasibleSchedule3_iff] at hlam
  rcases hlam with ⟨hTx0, _, hTx2, hRx1, _, hRx3,
    l10, l20, l30, l21, l31, _, l32⟩
  set Δ := lam 3 1 - lam 2 0
  have hΔ_pos : 0 < Δ := by linarith
  rcases le_or_gt Δ (lam 3 0) with hΔ_le | hΔ_gt
  · let lam' : Fin 4 → Fin 4 → ℝ := fun j i =>
      match j, i with
      | 1, 0 => lam 1 0
      | 2, 0 => lam 3 1
      | 3, 0 => lam 3 0 - Δ
      | 2, 1 => lam 2 1
      | 3, 1 => lam 3 1
      | 1, 2 => 0
      | 3, 2 => lam 3 2 + Δ
      | _, _ => 0
    set δ := max 0 (F 3 0 - (lam 3 0 - Δ) * ℓ 3 0)
    have hδ_nn : 0 ≤ δ := le_max_left _ _
    have hδ_le_F30 : δ ≤ F 3 0 := by
      apply max_le hF30_0
      have hnn : 0 ≤ (lam 3 0 - Δ) * ℓ 3 0 := mul_nonneg (by linarith) h30p.le
      linarith
    have hδ_le_cap : δ ≤ Δ * ℓ 3 0 := by
      apply max_le (mul_nonneg hΔ_pos.le h30p.le)
      have hring : (lam 3 0 - Δ) * ℓ 3 0 + Δ * ℓ 3 0 = lam 3 0 * ℓ 3 0 := by ring
      linarith
    have hδ_20 : δ ≤ Δ * ℓ 2 0 :=
      le_trans hδ_le_cap (mul_le_mul_of_nonneg_left h30_20.le hΔ_pos.le)
    have hδ_32 : δ ≤ Δ * ℓ 3 2 :=
      le_trans hδ_le_cap (mul_le_mul_of_nonneg_left (le_trans h30_31.le h31_32.le) hΔ_pos.le)
    let F' : Fin 4 → Fin 4 → ℝ := fun j i =>
      match j, i with
      | 1, 0 => F 1 0
      | 2, 0 => F 2 0 + δ
      | 3, 0 => F 3 0 - δ
      | 2, 1 => F 2 1
      | 3, 1 => F 3 1
      | 1, 2 => 0
      | 3, 2 => F 3 2 + δ
      | _, _ => 0
    have hlam' : IsFeasibleSchedule3 lam' := by
      rw [isFeasibleSchedule3_iff]
      simp only [lam']
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
        l10, l31, by linarith, l21, l31, le_rfl, by linarith⟩
    have hP1' : IsFeasibleP1 2 ℓ lam' F' := by
      rw [isFeasibleP1_two_iff]
      simp only [lam', F']
      have hcap20 : F 2 0 + δ ≤ lam 3 1 * ℓ 2 0 := by
        have hring : lam 2 0 * ℓ 2 0 + Δ * ℓ 2 0 = lam 3 1 * ℓ 2 0 := by
          simp only [Δ]; ring
        linarith
      have hcap32 : F 3 2 + δ ≤ (lam 3 2 + Δ) * ℓ 3 2 := by
        have hring : lam 3 2 * ℓ 3 2 + Δ * ℓ 3 2 = (lam 3 2 + Δ) * ℓ 3 2 := by ring
        linarith
      refine ⟨hlam', ⟨hF10_0, hF10_u⟩,
        ⟨by linarith, hcap20⟩,
        ⟨by linarith, by linarith [le_max_right (0 : ℝ) (F 3 0 - (lam 3 0 - Δ) * ℓ 3 0)]⟩,
        ⟨hF21_0, hF21_u⟩, ⟨hF31_0, hF31_u⟩, ⟨le_rfl, by simp⟩,
        ⟨by linarith, hcap32⟩, by linarith, by linarith⟩
    refine ⟨lam', F', hP1', ?_, rfl, rfl, ?_, ?_⟩
    · rw [objP1_two, objP1_two]; simp only [F']; ring
    · simp only [lam']; exact hTx1
    · simp only [lam']; exact hTx1
  · set s := lam 2 0 + lam 3 0
    set δ₁ := lam 3 1 - s
    have hδ₁_pos : 0 < δ₁ := by linarith
    let lam' : Fin 4 → Fin 4 → ℝ := fun j i =>
      match j, i with
      | 1, 0 => lam 1 0
      | 2, 0 => s
      | 3, 0 => 0
      | 2, 1 => 1 - s
      | 3, 1 => s
      | 1, 2 => 0
      | 3, 2 => lam 3 2 + lam 3 0 + δ₁
      | _, _ => 0
    set a' := F 3 0
    set b' := max 0 (F 3 1 - s * ℓ 3 1)
    have hb'_nn : 0 ≤ b' := le_max_left _ _
    have hb'_le_F31 : b' ≤ F 3 1 := by
      apply max_le hF31_0
      have hnn : 0 ≤ s * ℓ 3 1 := mul_nonneg (by linarith) (by linarith)
      linarith
    have hb'_le_cap : b' ≤ δ₁ * ℓ 3 1 := by
      apply max_le (mul_nonneg hδ₁_pos.le (by linarith))
      have hring : s * ℓ 3 1 + δ₁ * ℓ 3 1 = lam 3 1 * ℓ 3 1 := by
        simp only [δ₁]; ring
      linarith
    have ha'_20 : a' ≤ lam 3 0 * ℓ 2 0 :=
      le_trans hF30_u (mul_le_mul_of_nonneg_left h30_20.le l30)
    have ha'_32 : a' ≤ lam 3 0 * ℓ 3 2 :=
      le_trans hF30_u (mul_le_mul_of_nonneg_left (le_trans h30_31.le h31_32.le) l30)
    have hb'_21 : b' ≤ δ₁ * ℓ 2 1 :=
      le_trans hb'_le_cap (mul_le_mul_of_nonneg_left h31_21.le hδ₁_pos.le)
    have hb'_32 : b' ≤ δ₁ * ℓ 3 2 :=
      le_trans hb'_le_cap (mul_le_mul_of_nonneg_left h31_32.le hδ₁_pos.le)
    let F' : Fin 4 → Fin 4 → ℝ := fun j i =>
      match j, i with
      | 1, 0 => F 1 0
      | 2, 0 => F 2 0 + a'
      | 3, 0 => 0
      | 2, 1 => F 2 1 + b'
      | 3, 1 => F 3 1 - b'
      | 1, 2 => 0
      | 3, 2 => F 3 2 + a' + b'
      | _, _ => 0
    have hlam' : IsFeasibleSchedule3 lam' := by
      rw [isFeasibleSchedule3_iff]
      simp only [lam']
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
        l10, by linarith, le_rfl, by linarith, by linarith, le_rfl, by linarith⟩
    have hP1' : IsFeasibleP1 2 ℓ lam' F' := by
      rw [isFeasibleP1_two_iff]
      simp only [lam', F']
      have hcap20 : F 2 0 + a' ≤ s * ℓ 2 0 := by
        have hring : lam 2 0 * ℓ 2 0 + lam 3 0 * ℓ 2 0 = s * ℓ 2 0 := by
          simp only [s]; ring
        linarith
      have hcap21 : F 2 1 + b' ≤ (1 - s) * ℓ 2 1 := by
        have hring : lam 2 1 * ℓ 2 1 + δ₁ * ℓ 2 1 = (1 - s) * ℓ 2 1 := by
          have : lam 2 1 + δ₁ = 1 - s := by simp only [δ₁]; linarith
          calc lam 2 1 * ℓ 2 1 + δ₁ * ℓ 2 1 = (lam 2 1 + δ₁) * ℓ 2 1 := by ring
            _ = (1 - s) * ℓ 2 1 := by rw [this]
        linarith
      have hcap32 : F 3 2 + a' + b' ≤ (lam 3 2 + lam 3 0 + δ₁) * ℓ 3 2 := by
        have hring : lam 3 2 * ℓ 3 2 + lam 3 0 * ℓ 3 2 + δ₁ * ℓ 3 2 =
            (lam 3 2 + lam 3 0 + δ₁) * ℓ 3 2 := by ring
        linarith
      refine ⟨hlam', ⟨hF10_0, hF10_u⟩,
        ⟨by linarith, hcap20⟩,
        ⟨le_rfl, by simp⟩,
        ⟨by linarith, hcap21⟩,
        ⟨by linarith, by linarith [le_max_right (0 : ℝ) (F 3 1 - s * ℓ 3 1)]⟩,
        ⟨le_rfl, by simp⟩,
        ⟨by linarith, hcap32⟩,
        by linarith, by linarith⟩
    refine ⟨lam', F', hP1', ?_, rfl, rfl, ?_, ?_⟩
    · rw [objP1_two, objP1_two]; simp only [F']; ring
    · simp only [lam']; ring
    · simp only [lam']; ring

/-- Appendix A Step 1 (Eqs. (17) and (23)): on any projected interior topology `projPos d β₁ β₂`,
there exists an optimal LP P1 solution with `F 1 2 = 0`, `lam 1 2 = 0`,
`lam 3 1 + lam 2 1 = 1`, `lam 2 0 + lam 2 1 = 1`, `lam 3 1 = lam 2 0`, and
`lam 1 0 = lam 3 2 = 1 - lam 3 1 - lam 3 0`. -/
theorem exists_optimal_P1_proj_step1 {γ a d β₁ β₂ : ℝ}
    (hd : 0 < d) (ha : 0 < a) (hγ : 0 < γ) (hγd : 1 < γ / d ^ a)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hsum : β₁ + β₂ < 1) :
    let ℓ := topoLinkCap γ a (projPos d β₁ β₂)
    ∃ lam F, IsFeasibleP1 2 ℓ lam F ∧ objP1 2 F = approxCapP1 2 ℓ ∧
      F 1 2 = 0 ∧ lam 1 2 = 0 ∧
      lam 3 1 + lam 2 1 = 1 ∧ lam 2 0 + lam 2 1 = 1 ∧
      lam 3 1 = lam 2 0 ∧
      lam 1 0 = 1 - lam 3 1 - lam 3 0 ∧
      lam 3 2 = 1 - lam 3 1 - lam 3 0 := by
  intro ℓ
  obtain ⟨h30p, h30_20, h20_10, h30_31, h31_32, h20_21, h31_21, _⟩ :=
    proj_linkCap_order hd ha hγ hγd hβ₁ hβ₂ hsum
  obtain ⟨lam0, F0, hP1_0, hopt0, hF12_0, hlam12_0⟩ :=
    exists_optimal_P1_proj_zero_backflow hd ha hγ hγd hβ₁ hβ₂ hsum
  -- Step 1a: increase `lam 2 1` until `lam 3 1 + lam 2 1 = 1` or `lam 2 0 + lam 2 1 = 1`.
  have hP1_0' := (isFeasibleP1_two_iff ℓ lam0 F0).1 hP1_0
  rcases hP1_0' with ⟨hlam0, f10, f20, f30, f21, f31, f12, f32, hc1, hc2⟩
  have hlam0_s := (isFeasibleSchedule3_iff lam0).1 hlam0
  rcases hlam0_s with ⟨hTx0, hTx1, hTx2, hRx1, hRx2, hRx3,
    l10, l20, l30, l21, l31, l12, l32⟩
  set m := min (1 - lam0 3 1) (1 - lam0 2 0)
  have hm_ge : lam0 2 1 ≤ m := le_min (by linarith) (by linarith)
  let lam1 : Fin 4 → Fin 4 → ℝ := fun j i =>
    match j, i with | 2, 1 => m | _, _ => lam0 j i
  have hlam1 : IsFeasibleSchedule3 lam1 := by
    rw [isFeasibleSchedule3_iff]
    simp only [lam1]
    exact ⟨hTx0, by linarith [min_le_left (1 - lam0 3 1) (1 - lam0 2 0)], hTx2, hRx1,
      by linarith [min_le_right (1 - lam0 3 1) (1 - lam0 2 0)], hRx3,
      l10, l20, l30, by linarith, l31, l12, l32⟩
  have hP1_1 : IsFeasibleP1 2 ℓ lam1 F0 := by
    rw [isFeasibleP1_two_iff]
    simp only [lam1]
    refine ⟨hlam1, f10, f20, f30, ⟨f21.1, ?_⟩, f31, f12, f32, hc1, hc2⟩
    have hℓ21p : 0 ≤ ℓ 2 1 := by linarith
    exact le_trans f21.2 (mul_le_mul_of_nonneg_right hm_ge hℓ21p)
  -- Step 1b: balance `lam 3 1 + lam 2 1 = 1` and `lam 2 0 + lam 2 1 = 1`.
  have hbal : ∃ lam2 F2, IsFeasibleP1 2 ℓ lam2 F2 ∧ objP1 2 F2 = objP1 2 F0 ∧
      F2 1 2 = 0 ∧ lam2 1 2 = 0 ∧
      lam2 3 1 + lam2 2 1 = 1 ∧ lam2 2 0 + lam2 2 1 = 1 := by
    rcases le_total (1 - lam0 3 1) (1 - lam0 2 0) with hle | hle
    · have hm_eq : m = 1 - lam0 3 1 := min_eq_left hle
      have h1 : lam1 3 1 + lam1 2 1 = 1 := by simp only [lam1]; linarith
      rcases eq_or_lt_of_le (show lam1 2 0 + lam1 2 1 ≤ 1 by simp only [lam1]; linarith) with
        h2 | h2
      · exact ⟨lam1, F0, hP1_1, rfl, hF12_0, hlam12_0, h1, h2⟩
      · exact proj_step1_balance_left hd ha hγ hγd hβ₁ hβ₂ hsum hP1_1 hF12_0 hlam12_0 h1 h2
    · have hm_eq : m = 1 - lam0 2 0 := min_eq_right hle
      have h2 : lam1 2 0 + lam1 2 1 = 1 := by simp only [lam1]; linarith
      rcases eq_or_lt_of_le (show lam1 3 1 + lam1 2 1 ≤ 1 by simp only [lam1]; linarith) with
        h1 | h1
      · exact ⟨lam1, F0, hP1_1, rfl, hF12_0, hlam12_0, h1, h2⟩
      · set ℓ_rev := topoLinkCap γ a (projPos d β₂ β₁)
        have hr10 : ℓ_rev 1 0 = ℓ 3 2 := by
          simp only [ℓ_rev, ℓ, topoLinkCap_def]
          rw [dist_projPos_10 hd hβ₂, dist_projPos_32 hd hβ₂]
        have hr32 : ℓ_rev 3 2 = ℓ 1 0 := by
          simp only [ℓ_rev, ℓ, topoLinkCap_def]
          rw [dist_projPos_32 hd hβ₁, dist_projPos_10 hd hβ₁]
        have hr20 : ℓ_rev 2 0 = ℓ 3 1 := by
          simp only [ℓ_rev, ℓ, topoLinkCap_def]
          rw [dist_projPos_20 hd (by linarith), dist_projPos_31 hd (by linarith)]
        have hr31 : ℓ_rev 3 1 = ℓ 2 0 := by
          simp only [ℓ_rev, ℓ, topoLinkCap_def]
          rw [dist_projPos_31 hd (by linarith), dist_projPos_20 hd (by linarith)]
        have hr21 : ℓ_rev 2 1 = ℓ 2 1 := by
          simp only [ℓ_rev, ℓ, topoLinkCap_def]
          rw [dist_projPos_21 hd (by linarith), dist_projPos_21 hd hsum]
          congr 1; ring
        have hr12 : ℓ_rev 1 2 = ℓ 1 2 := by
          simp only [ℓ_rev, ℓ, topoLinkCap_def]
          rw [dist_projPos_12 hd (by linarith), dist_projPos_12 hd hsum]
          congr 1; ring
        have hr30 : ℓ_rev 3 0 = ℓ 3 0 := by
          simp only [ℓ_rev, ℓ, topoLinkCap_def]
          rw [dist_projPos_30 hd, dist_projPos_30 hd]
        obtain ⟨hP1_rev, hobj_rev⟩ :=
          isFeasibleP1_two_revMat hr10 hr32 hr20 hr31 hr21 hr12 hr30 hP1_1
        have hF12_rev : revMat F0 1 2 = 0 := by simpa [revMat, Fin.rev] using hF12_0
        have hlam12_rev : revMat lam1 1 2 = 0 := by simpa [revMat, Fin.rev, lam1] using hlam12_0
        have hTx1_rev : revMat lam1 3 1 + revMat lam1 2 1 = 1 := by
          simpa [revMat, Fin.rev] using h2
        have hRx2_rev : revMat lam1 2 0 + revMat lam1 2 1 < 1 := by
          simpa [revMat, Fin.rev] using h1
        obtain ⟨lam_r, F_r, hP1_r, hobj_r, hF12_r, hlam12_r, hTx1_r, hRx2_r⟩ :=
          proj_step1_balance_left hd ha hγ hγd hβ₂ hβ₁ (by linarith)
            hP1_rev hF12_rev hlam12_rev hTx1_rev hRx2_rev
        obtain ⟨hP1_back, hobj_back⟩ :=
          isFeasibleP1_two_revMat hr32.symm hr10.symm hr31.symm hr20.symm
            hr21.symm hr12.symm hr30.symm hP1_r
        refine ⟨revMat lam_r, revMat F_r, hP1_back, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hobj_back, hobj_r, hobj_rev]
        · simpa [revMat, Fin.rev] using hF12_r
        · simpa [revMat, Fin.rev] using hlam12_r
        · simpa [revMat, Fin.rev] using hRx2_r
        · simpa [revMat, Fin.rev] using hTx1_r
  -- Step 1c: saturate `lam 1 0` and `lam 3 2` to `1 - lam 3 1 - lam 3 0`.
  obtain ⟨lam2, F2, hP1_2, hobj2, hF12_2, hlam12_2, hTx1_2, hRx2_2⟩ := hbal
  have hP1_2' := (isFeasibleP1_two_iff ℓ lam2 F2).1 hP1_2
  rcases hP1_2' with ⟨hlam2, f10', f20', f30', f21', f31', f12', f32', hc1', hc2'⟩
  have hlam2_s := (isFeasibleSchedule3_iff lam2).1 hlam2
  rcases hlam2_s with ⟨hTx0', _, _, _, _, hRx3', l10', l20', l30', l21', l31', _, l32'⟩
  have heq_lam : lam2 3 1 = lam2 2 0 := by linarith
  let lam3 : Fin 4 → Fin 4 → ℝ := fun j i =>
    match j, i with
    | 1, 0 => 1 - lam2 3 1 - lam2 3 0
    | 3, 2 => 1 - lam2 3 1 - lam2 3 0
    | _, _ => lam2 j i
  have hlam3 : IsFeasibleSchedule3 lam3 := by
    rw [isFeasibleSchedule3_iff]
    simp only [lam3]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, l20', l30', l21', l31', by linarith, by linarith⟩
  have hP1_3 : IsFeasibleP1 2 ℓ lam3 F2 := by
    rw [isFeasibleP1_two_iff]
    simp only [lam3]
    refine ⟨hlam3,
      ⟨f10'.1, le_trans f10'.2 (mul_le_mul_of_nonneg_right (by linarith) (by linarith))⟩,
      f20', f30', f21', f31', f12',
      ⟨f32'.1, le_trans f32'.2 (mul_le_mul_of_nonneg_right (by linarith) (by linarith))⟩,
      hc1', hc2'⟩
  refine ⟨lam3, F2, hP1_3, ?_, hF12_2, hlam12_2, hTx1_2, hRx2_2, heq_lam, rfl, rfl⟩
  rw [hobj2, hopt0]

/-- Appendix A Step 2 (lines 809–864): for `β₁ < β₂` and any optimal P1 solution `(lam, F)`
satisfying the Step 1 equations, link `(2, 0)` is saturated (`F 2 0 = lam 2 0 * ℓ 2 0`), and
consequently `F 3 1 ≤ F 2 0` (with strict inequality `F 3 1 < F 2 0` whenever `lam 2 0 > 0`). -/
theorem proj_step2_F20_tight {γ a d β₁ β₂ : ℝ}
    (hd : 0 < d) (ha : 0 < a) (hγ : 0 < γ) (hγd : 1 < γ / d ^ a)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hsum : β₁ + β₂ < 1) (hβ : β₁ < β₂)
    {lam F : Fin 4 → Fin 4 → ℝ}
    (hP1 : IsFeasibleP1 2 (topoLinkCap γ a (projPos d β₁ β₂)) lam F)
    (hopt : objP1 2 F = approxCapP1 2 (topoLinkCap γ a (projPos d β₁ β₂)))
    (hF12 : F 1 2 = 0) (hlam12 : lam 1 2 = 0)
    (hTx1 : lam 3 1 + lam 2 1 = 1) (hRx2 : lam 2 0 + lam 2 1 = 1)
    (h10 : lam 1 0 = 1 - lam 3 1 - lam 3 0) (h32 : lam 3 2 = 1 - lam 3 1 - lam 3 0) :
    let ℓ := topoLinkCap γ a (projPos d β₁ β₂)
    F 2 0 = lam 2 0 * ℓ 2 0 ∧ F 3 1 ≤ F 2 0 ∧ (0 < lam 2 0 → F 3 1 < F 2 0) := by
  intro ℓ
  obtain ⟨h30p, h30_20, h20_10, h30_31, h31_32, h20_21, h31_21, _⟩ :=
    proj_linkCap_order hd ha hγ hγd hβ₁ hβ₂ hsum
  have h31_lt_20 : ℓ 3 1 < ℓ 2 0 := by
    simp only [ℓ, topoLinkCap_def]
    rw [dist_projPos_31 hd (by linarith), dist_projPos_20 hd (by linarith)]
    exact linkCap_strictAnti hγ ha (by nlinarith) (by nlinarith)
  have hP1' := (isFeasibleP1_two_iff ℓ lam F).1 hP1
  rcases hP1' with ⟨hlam, ⟨hF10_0, hF10_u⟩, ⟨hF20_0, hF20_u⟩, ⟨hF30_0, hF30_u⟩,
    ⟨hF21_0, hF21_u⟩, ⟨hF31_0, hF31_u⟩, _, ⟨hF32_0, hF32_u⟩, hc1, hc2⟩
  have hlam_s := (isFeasibleSchedule3_iff lam).1 hlam
  rcases hlam_s with ⟨-, -, -, -, -, -, l10, l20, l30, l21, l31, _, l32⟩
  set l0 := lam 2 0
  have h31_eq_l0 : lam 3 1 = l0 := by linarith
  have h21_eq : lam 2 1 = 1 - l0 := by linarith
  have h10_eq : lam 1 0 = 1 - l0 - lam 3 0 := by linarith
  have h32_eq : lam 3 2 = 1 - l0 - lam 3 0 := by linarith
  have hℓ10p : 0 < ℓ 1 0 := by linarith
  have hℓ20p : 0 < ℓ 2 0 := by linarith
  have hℓ31p : 0 < ℓ 3 1 := by linarith
  have hℓ32p : 0 < ℓ 3 2 := by linarith
  have hℓ21p : 0 < ℓ 2 1 := by linarith
  have hF20_tight : F 2 0 = l0 * ℓ 2 0 := by
    by_contra hne
    have hlt : F 2 0 < l0 * ℓ 2 0 := lt_of_le_of_ne hF20_u hne
    set b₁ := l0 * ℓ 2 0 - F 2 0
    have hb₁_pos : 0 < b₁ := by linarith
    rcases le_or_gt (F 3 2 + b₁) ((1 - l0 - lam 3 0) * ℓ 3 2) with hcase1 | hcase2
    · let F' : Fin 4 → Fin 4 → ℝ := fun j i =>
        match j, i with | 2, 0 => l0 * ℓ 2 0 | 3, 2 => F 3 2 + b₁ | _, _ => F j i
      have hP1_new : IsFeasibleP1 2 ℓ lam F' := by
        rw [isFeasibleP1_two_iff]
        simp only [F']
        refine ⟨hlam, ⟨hF10_0, hF10_u⟩, ⟨by linarith, le_rfl⟩, ⟨hF30_0, hF30_u⟩,
          ⟨hF21_0, hF21_u⟩, ⟨hF31_0, hF31_u⟩, ⟨by linarith, by rw [hF12, hlam12]; simp⟩,
          ⟨by linarith, by rw [h32_eq]; exact hcase1⟩, hc1, by linarith⟩
      have hle := objP1_two_le_approxCapP1 hP1_new
      rw [← hopt, objP1_two, objP1_two] at hle
      simp only [F'] at hle
      linarith
    · have hden_pos : 0 < ℓ 2 0 + ℓ 3 2 := by linarith
      set l0' := ((1 - lam 3 0) * ℓ 3 2 + F 2 0 - F 3 2) / (ℓ 2 0 + ℓ 3 2)
      set b₁' := l0' * ℓ 2 0 - F 2 0
      have hl0'_mul : l0' * (ℓ 2 0 + ℓ 3 2) = (1 - lam 3 0) * ℓ 3 2 + F 2 0 - F 3 2 :=
        div_mul_cancel₀ _ hden_pos.ne'
      have hF32_eq : F 3 2 + b₁' = (1 - l0' - lam 3 0) * ℓ 3 2 := by linarith
      have hl0'_lt : l0' < l0 := by
        have hdiff : (l0 - l0') * (ℓ 2 0 + ℓ 3 2) =
            F 3 2 + b₁ - (1 - l0 - lam 3 0) * ℓ 3 2 := by
          have : l0 * (ℓ 2 0 + ℓ 3 2) - l0' * (ℓ 2 0 + ℓ 3 2) =
              (l0 - l0') * (ℓ 2 0 + ℓ 3 2) := by ring
          rw [← this, hl0'_mul]; simp only [b₁]; ring
        have hpos : 0 < (l0 - l0') * (ℓ 2 0 + ℓ 3 2) := by linarith
        have := (mul_pos_iff_of_pos_right hden_pos).1 hpos
        linarith
      have hb₁'_pos : 0 < b₁' := by
        have hprod : b₁' * (ℓ 2 0 + ℓ 3 2) =
            ((1 - l0 - lam 3 0) * ℓ 3 2 - F 3 2) * ℓ 2 0 + b₁ * ℓ 3 2 := by
          calc b₁' * (ℓ 2 0 + ℓ 3 2)
              = (l0' * (ℓ 2 0 + ℓ 3 2)) * ℓ 2 0 - F 2 0 * (ℓ 2 0 + ℓ 3 2) := by ring
            _ = ((1 - lam 3 0) * ℓ 3 2 + F 2 0 - F 3 2) * ℓ 2 0 -
                  F 2 0 * (ℓ 2 0 + ℓ 3 2) := by rw [hl0'_mul]
            _ = ((1 - l0 - lam 3 0) * ℓ 3 2 - F 3 2) * ℓ 2 0 +
                  (l0 * ℓ 2 0 - F 2 0) * ℓ 3 2 := by ring
            _ = ((1 - l0 - lam 3 0) * ℓ 3 2 - F 3 2) * ℓ 2 0 + b₁ * ℓ 3 2 := rfl
        have hF32_le : F 3 2 ≤ (1 - l0 - lam 3 0) * ℓ 3 2 := by rwa [← h32_eq]
        have ht1 : 0 ≤ ((1 - l0 - lam 3 0) * ℓ 3 2 - F 3 2) * ℓ 2 0 :=
          mul_nonneg (by linarith) hℓ20p.le
        have ht2 : 0 < b₁ * ℓ 3 2 := mul_pos hb₁_pos hℓ32p
        have hpos : 0 < b₁' * (ℓ 2 0 + ℓ 3 2) := by linarith
        exact (mul_pos_iff_of_pos_right hden_pos).1 hpos
      have hl0'_pos : 0 < l0' := by
        have hpos : 0 < l0' * ℓ 2 0 := by linarith
        exact (mul_pos_iff_of_pos_right hℓ20p).1 hpos
      let lam' : Fin 4 → Fin 4 → ℝ := fun j i =>
        match j, i with
        | 1, 0 => 1 - l0' - lam 3 0
        | 2, 0 => l0'
        | 3, 0 => lam 3 0
        | 2, 1 => 1 - l0'
        | 3, 1 => l0'
        | 1, 2 => 0
        | 3, 2 => 1 - l0' - lam 3 0
        | _, _ => 0
      have hlam' : IsFeasibleSchedule3 lam' := by
        rw [isFeasibleSchedule3_iff]
        simp only [lam']
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith, l30, by linarith, by linarith, le_rfl, by linarith⟩
      have hcap10_inc : lam 1 0 * ℓ 1 0 ≤ (1 - l0' - lam 3 0) * ℓ 1 0 :=
        mul_le_mul_of_nonneg_right (by linarith) hℓ10p.le
      have hcap21_inc : lam 2 1 * ℓ 2 1 ≤ (1 - l0') * ℓ 2 1 :=
        mul_le_mul_of_nonneg_right (by linarith) hℓ21p.le
      rcases le_or_gt (F 3 1) (l0' * ℓ 3 1) with h31_le | h31_gt
      · let F' : Fin 4 → Fin 4 → ℝ := fun j i =>
          match j, i with
          | 2, 0 => l0' * ℓ 2 0
          | 3, 2 => F 3 2 + b₁'
          | _, _ => F j i
        have hP1_new : IsFeasibleP1 2 ℓ lam' F' := by
          rw [isFeasibleP1_two_iff]
          simp only [lam', F']
          refine ⟨hlam',
            ⟨hF10_0, le_trans hF10_u hcap10_inc⟩,
            ⟨by linarith, le_rfl⟩,
            ⟨hF30_0, hF30_u⟩,
            ⟨hF21_0, le_trans hF21_u hcap21_inc⟩,
            ⟨hF31_0, h31_le⟩,
            ⟨by linarith, by rw [hF12]; simp⟩,
            ⟨by linarith, hF32_eq.le⟩,
            hc1, by linarith⟩
        have hle := objP1_two_le_approxCapP1 hP1_new
        rw [← hopt, objP1_two, objP1_two] at hle
        simp only [F'] at hle
        linarith
      · let F' : Fin 4 → Fin 4 → ℝ := fun j i =>
          match j, i with
          | 1, 0 => F 2 1 + l0' * ℓ 3 1
          | 2, 0 => l0' * ℓ 2 0
          | 3, 0 => F 3 0
          | 2, 1 => F 2 1
          | 3, 1 => l0' * ℓ 3 1
          | 1, 2 => 0
          | 3, 2 => F 3 2 + b₁'
          | _, _ => 0
        have hl0'_31_nn : 0 ≤ l0' * ℓ 3 1 := mul_nonneg hl0'_pos.le hℓ31p.le
        have hP1_new : IsFeasibleP1 2 ℓ lam' F' := by
          rw [isFeasibleP1_two_iff]
          simp only [lam', F']
          refine ⟨hlam',
            ⟨by linarith, by linarith⟩,
            ⟨by linarith, le_rfl⟩,
            ⟨hF30_0, hF30_u⟩,
            ⟨hF21_0, le_trans hF21_u hcap21_inc⟩,
            ⟨hl0'_31_nn, le_rfl⟩,
            ⟨le_rfl, by simp⟩,
            ⟨by linarith, hF32_eq.le⟩,
            by ring, by linarith⟩
        have hle := objP1_two_le_approxCapP1 hP1_new
        rw [← hopt, objP1_two, objP1_two] at hle
        simp only [F'] at hle
        have hdrop : F 3 1 - l0' * ℓ 3 1 ≤ (l0 - l0') * ℓ 3 1 := by
          have hring : l0 * ℓ 3 1 - l0' * ℓ 3 1 = (l0 - l0') * ℓ 3 1 := by ring
          rw [h31_eq_l0] at hF31_u
          linarith
        have hgain : (l0 - l0') * ℓ 3 2 ≤ b₁' := by
          have hF32_le : F 3 2 ≤ (1 - l0 - lam 3 0) * ℓ 3 2 := by rwa [← h32_eq]
          have hring : (1 - l0' - lam 3 0) * ℓ 3 2 - (1 - l0 - lam 3 0) * ℓ 3 2 =
              (l0 - l0') * ℓ 3 2 := by ring
          linarith
        have hstrict : (l0 - l0') * ℓ 3 1 < (l0 - l0') * ℓ 3 2 :=
          mul_lt_mul_of_pos_left h31_32 (by linarith)
        linarith
  refine ⟨hF20_tight, ?_, ?_⟩
  · have hmul : l0 * ℓ 3 1 ≤ l0 * ℓ 2 0 := mul_le_mul_of_nonneg_left h31_lt_20.le l20
    rw [h31_eq_l0] at hF31_u
    linarith
  · intro hpos
    have : l0 * ℓ 3 1 < l0 * ℓ 2 0 := mul_lt_mul_of_pos_left h31_lt_20 hpos
    rw [h31_eq_l0] at hF31_u
    linarith

/-- Lower bound on the symmetric topology `symmPos d (1 / 3)`: scheduling the three hops
`0 → 1`, `1 → 2`, `2 → 3` with full activation `1` achieves capacity at least
`linkCap γ a (d / 3)`. -/
private lemma linkCap_third_le_symm_third {γ a d : ℝ} (hd : 0 < d) (ha : 0 < a) (hγ : 0 < γ)
    (hγd : 1 < γ / d ^ a) :
    linkCap γ a (d / 3) ≤ approxCapP3 (topoLinkCap γ a (symmPos d (1 / 3))) := by
  set ℓ := topoLinkCap γ a (symmPos d (1 / 3))
  have h10 : ℓ 1 0 = linkCap γ a (d / 3) := by
    simp only [ℓ, topoLinkCap_def, symmPos_def]; rw [dist_projPos_10 hd (by norm_num)]
    congr 1; ring
  have h21 : ℓ 2 1 = linkCap γ a (d / 3) := by
    simp only [ℓ, topoLinkCap_def, symmPos_def]; rw [dist_projPos_21 hd (by norm_num)]
    congr 1; ring
  have h32 : ℓ 3 2 = linkCap γ a (d / 3) := by
    simp only [ℓ, topoLinkCap_def, symmPos_def]; rw [dist_projPos_32 hd (by norm_num)]
    congr 1; ring
  have hpos : 0 < linkCap γ a (d / 3) :=
    lt_of_lt_of_le (linkCap_pos hγd) (linkCap_antitone hγ ha (by linarith) (by linarith))
  let lam : Fin 4 → Fin 4 → ℝ := fun j i =>
    match j, i with | 1, 0 => 1 | 2, 1 => 1 | 3, 2 => 1 | _, _ => 0
  have hlam : IsFeasibleSchedule3 lam := by
    rw [isFeasibleSchedule3_iff]
    simp only [lam]
    norm_num
  have hmin : linkCap γ a (d / 3) ≤ minCut3 ℓ lam := by
    rw [minCut3_def, cutD_def, cutE_def, cutF_def, cutG_def]
    simp only [lam, h10, h21, h32, zero_mul, one_mul, zero_add, add_zero, le_min_iff]
    exact ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, by linarith⟩⟩
  exact le_trans hmin (minCut3_le_approxCapP3 hlam)

/-- Helper for Lemma 1 when `β₁ < β₂ < 1 / 2`: moving relay 1 to `β₂` preserves feasibility of
the Step 1 optimal `(lam, F)` solution and achieves at least the same approximate capacity. -/
private lemma lemma1_lt_case {γ a d β₁ β₂ : ℝ}
    (hd : 0 < d) (ha : 0 < a) (hγ : 0 < γ) (hγd : 1 < γ / d ^ a)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hβ12 : β₁ < β₂) (hβ₂_half : β₂ < 1 / 2) :
    approxCapP3 (topoLinkCap γ a (projPos d β₁ β₂)) ≤
      approxCapP3 (topoLinkCap γ a (symmPos d β₂)) := by
  have hsum : β₁ + β₂ < 1 := by linarith
  set ℓ := topoLinkCap γ a (projPos d β₁ β₂)
  set ℓ' := topoLinkCap γ a (symmPos d β₂)
  obtain ⟨lam, F, hP1, hopt, hF12, hlam12, hTx1, hRx2, heq_lam, h10, h32⟩ :=
    exists_optimal_P1_proj_step1 hd ha hγ hγd hβ₁ hβ₂ hsum
  obtain ⟨hF20_tight, hF31_le, _⟩ :=
    proj_step2_F20_tight hd ha hγ hγd hβ₁ hβ₂ hsum hβ12 hP1 hopt hF12 hlam12 hTx1 hRx2 h10 h32
  have hP1' := (isFeasibleP1_two_iff ℓ lam F).1 hP1
  rcases hP1' with ⟨hlam, ⟨hF10_0, _⟩, ⟨hF20_0, hF20_u⟩, ⟨hF30_0, hF30_u⟩,
    ⟨hF21_0, hF21_u⟩, ⟨hF31_0, _⟩, _, ⟨hF32_0, hF32_u⟩, hc1, hc2⟩
  have hlam_s := (isFeasibleSchedule3_iff lam).1 hlam
  rcases hlam_s with ⟨-, -, -, -, -, -, -, -, -, l21, -, -, -⟩
  have hℓ'10 : ℓ' 1 0 = ℓ 3 2 := by
    simp only [ℓ', ℓ, topoLinkCap_def, symmPos_def]
    rw [dist_projPos_10 hd hβ₂, dist_projPos_32 hd hβ₂]
  have hℓ'20 : ℓ' 2 0 = ℓ 2 0 := by
    simp only [ℓ', ℓ, topoLinkCap_def, symmPos_def]
    rw [dist_projPos_20 hd (by linarith), dist_projPos_20 hd (by linarith)]
  have hℓ'30 : ℓ' 3 0 = ℓ 3 0 := by
    simp only [ℓ', ℓ, topoLinkCap_def, symmPos_def]
    rw [dist_projPos_30 hd, dist_projPos_30 hd]
  have hℓ'31 : ℓ' 3 1 = ℓ 2 0 := by
    simp only [ℓ', ℓ, topoLinkCap_def, symmPos_def]
    rw [dist_projPos_31 hd (by linarith), dist_projPos_20 hd (by linarith)]
  have hℓ'32 : ℓ' 3 2 = ℓ 3 2 := by
    simp only [ℓ', ℓ, topoLinkCap_def, symmPos_def]
    rw [dist_projPos_32 hd hβ₂, dist_projPos_32 hd hβ₂]
  have hℓ'21 : ℓ 2 1 ≤ ℓ' 2 1 := by
    simp only [ℓ', ℓ, topoLinkCap_def, symmPos_def]
    rw [dist_projPos_21 hd hsum, dist_projPos_21 hd (by linarith)]
    exact linkCap_antitone hγ ha (by nlinarith) (by nlinarith)
  have hP1_symm : IsFeasibleP1 2 ℓ' lam F := by
    rw [isFeasibleP1_two_iff]
    refine ⟨hlam,
      ⟨hF10_0, ?_⟩,
      ⟨hF20_0, by rwa [hℓ'20]⟩,
      ⟨hF30_0, by rwa [hℓ'30]⟩,
      ⟨hF21_0, le_trans hF21_u (mul_le_mul_of_nonneg_left hℓ'21 l21)⟩,
      ⟨hF31_0, ?_⟩,
      ⟨by linarith, by rw [hF12, hlam12]; simp⟩,
      ⟨hF32_0, by rwa [hℓ'32]⟩,
      hc1, hc2⟩
    · rw [hℓ'10]
      have hlam_eq : lam 1 0 = lam 3 2 := by linarith
      rw [hlam_eq]
      linarith
    · rw [hℓ'31, heq_lam]
      linarith
  rw [← approxCapP1_two_eq_approxCapP3, ← approxCapP1_two_eq_approxCapP3, ← hopt]
  exact objP1_two_le_approxCapP1 hP1_symm

/-- Lemma 1 (Section IV.A and Appendix A): for every projected asymmetric 2-relay topology
`projPos d β₁ β₂` with `0 < β₁`, `0 < β₂`, and `β₁ + β₂ < 1`, there exists a projected
symmetric topology `symmPos d β` with `0 < β < 1 / 2` achieving at least the same approximate
capacity. -/
theorem lemma1_symmetric_network {γ a d β₁ β₂ : ℝ}
    (hd : 0 < d) (ha : 0 < a) (hγ : 0 < γ) (hγd : 1 < γ / d ^ a)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hsum : β₁ + β₂ < 1) :
    ∃ β : ℝ, 0 < β ∧ β < 1 / 2 ∧
      approxCapP3 (topoLinkCap γ a (projPos d β₁ β₂)) ≤
        approxCapP3 (topoLinkCap γ a (symmPos d β)) := by
  have hhalf_le_third : linkCap γ a (d / 2) ≤ linkCap γ a (d / 3) :=
    linkCap_antitone hγ ha (by linarith) (by linarith)
  have hthird_le : linkCap γ a (d / 3) ≤ approxCapP3 (topoLinkCap γ a (symmPos d (1 / 3))) :=
    linkCap_third_le_symm_third hd ha hγ hγd
  have hhalf_pos : 0 < linkCap γ a (d / 2) :=
    lt_of_lt_of_le (linkCap_pos hγd) (linkCap_antitone hγ ha (by linarith) (by linarith))
  by_cases hβ₂_ge : 1 / 2 ≤ β₂
  · refine ⟨1 / 3, by norm_num, by norm_num, le_trans ?_ (le_trans hhalf_le_third hthird_le)⟩
    apply approxCapP3_le_of_cutD_bound hhalf_pos.le
    · rw [topoLinkCap_def, dist_projPos_31 hd (by linarith)]
      exact linkCap_antitone hγ ha (by linarith) (by nlinarith)
    · rw [topoLinkCap_def, dist_projPos_32 hd hβ₂]
      exact linkCap_antitone hγ ha (by linarith) (by nlinarith)
    · rw [topoLinkCap_def, dist_projPos_30 hd]
      exact linkCap_antitone hγ ha (by linarith) (by linarith)
  push Not at hβ₂_ge
  by_cases hβ₁_ge : 1 / 2 ≤ β₁
  · refine ⟨1 / 3, by norm_num, by norm_num, le_trans ?_ (le_trans hhalf_le_third hthird_le)⟩
    apply approxCapP3_le_of_cutE_bound hhalf_pos.le
    · rw [topoLinkCap_def, dist_projPos_10 hd hβ₁]
      exact linkCap_antitone hγ ha (by linarith) (by nlinarith)
    · rw [topoLinkCap_def, dist_projPos_20 hd (by linarith)]
      exact linkCap_antitone hγ ha (by linarith) (by nlinarith)
    · rw [topoLinkCap_def, dist_projPos_30 hd]
      exact linkCap_antitone hγ ha (by linarith) (by linarith)
  push Not at hβ₁_ge
  rcases lt_trichotomy β₁ β₂ with hlt | heq | hgt
  · exact ⟨β₂, hβ₂, hβ₂_ge, lemma1_lt_case hd ha hγ hγd hβ₁ hβ₂ hlt hβ₂_ge⟩
  · subst heq
    exact ⟨β₁, hβ₁, hβ₁_ge, by rw [symmPos_def]⟩
  · refine ⟨β₁, hβ₁, hβ₁_ge, ?_⟩
    rw [← approxCapP3_projPos_swap hd hβ₁ hβ₂ hsum]
    exact lemma1_lt_case hd ha hγ hγd hβ₂ hβ₁ hgt hβ₁_ge

/-- Combined Section IV.A Steps 1–2 reduction: for any valid planar 2-relay topology under
`γ / d ^ a > 3 ^ a` and `a > 1`, either its approximate capacity is strictly below `cStar γ a d`
or it is upper-bounded by a projected symmetric topology `symmPos d β` with `β ∈ (0, 1 / 2)`. -/
theorem exists_symm_or_lt_cStar {γ a d : ℝ} {p₁ p₂ : EuclideanSpace ℝ (Fin 2)}
    (hd : 0 < d) (ha : 1 < a) (hγ : 0 < γ) (hγd : 3 ^ a < γ / d ^ a)
    (hvalid : ValidTwoRelayPos d p₁ p₂) :
    approxCapP3 (topoLinkCap γ a (twoRelayPos d p₁ p₂)) < cStar γ a d ∨
      ∃ β : ℝ, 0 < β ∧ β < 1 / 2 ∧
        approxCapP3 (topoLinkCap γ a (twoRelayPos d p₁ p₂)) ≤
          approxCapP3 (topoLinkCap γ a (symmPos d β)) := by
  rcases reduce_validTwoRelayPos_to_proj_or_lt_cStar hd ha hγ hγd hvalid with hlt | hproj
  · exact Or.inl hlt
  · obtain ⟨β₁, β₂, hβ₁, hβ₂, hsum, hle⟩ := hproj
    have ha0 : 0 < a := by linarith
    have h1lt : 1 < γ / d ^ a := lt_trans (Real.one_lt_rpow (by norm_num) ha0) hγd
    obtain ⟨β, hβ0, hβhalf, hsymm⟩ :=
      lemma1_symmetric_network hd ha0 hγ h1lt hβ₁ hβ₂ hsum
    exact Or.inr ⟨β, hβ0, hβhalf, le_trans hle hsymm⟩

end Papers.arxiv_2102_01174
