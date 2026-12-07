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
public import Papers.arxiv_2102_01174.SymmetricReduction
public import Papers.arxiv_2102_01174.SymmetricProperties
public import Papers.arxiv_2102_01174.CategoryBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Results: Theorem 1, Corollary 1, Remark 3, and Discrepancy Witnesses

Combines the projection/symmetry reduction (`SymmetricReduction`), optimal symmetric schedule
properties (`SymmetricProperties`), and Category 1/2 bounds (`CategoryBounds`) to prove the
main theorems of Dogan, Ezzeldin, and Fragouli, *On optimal relay placement in directional
networks* (`arXiv:2102.01174v2`).

## Main results
- `main_theorem_strict_upper_bound`, `main_theorem_strict_upper_bound_P1`:
  strict upper bound `approxCapP3 < cStar` (and `approxCapP1 2 < cStar`) over all valid planar
  2-relay topologies when `γ / d ^ a > 3 ^ a` and `a > 1` (Theorem 1).
- `main_theorem_asymptotic_achievability`: as `β → 0⁺`, the symmetric placement
  `symmPos d β` converges to `cStar γ a d` (Theorem 1 & Corollary 1).
- `main_theorem`: combined optimality statement for Theorem 1.
- `corollary1_optimum_cap`, `corollary1_optimum_cap_P1`: the supremum approximate capacity over
  all valid planar 2-relay topologies equals `cStar γ a d = 2 * log₂(γ / d ^ a)` (Corollary 1).
- `remark3_line_network_outperforms`, `remark3_line_network_strictly_outperforms`:
  for `d ≥ γ ^ (1 / a) / 3` (with `γ / (d / 3) ^ a ≥ 1`), the equally spaced line network
  achieves at least (and for `>` strictly more than) `cStar γ a d` (Remark 3).
- `approxCapP3_exact_le_approx_add_two`, `remark1_one_bit_counterexample`:
  sharp 2-bit bound under `γ / d_{j,i} ^ a > 1` alone and explicit counterexample showing the
  1-bit claim in Remark 1 fails without a stronger SNR threshold (such as `≥ 3`).
- `appendixA_eq29_strict_counterexample`: explicit asymmetric topology (`β₁ = 2/5, β₂ = 9/20`)
  where every Step-1 optimal solution has `F 3 1 = F 2 0 = 0`, showing Eq. (29) requires `≤`
  rather than strict `<`.
- `nonvacuity_theorem1_witness`: concrete non-degenerate 2D network verifying all standing
  hypotheses of Theorem 1 and Corollary 1 jointly.
-/

public section

namespace Papers.arxiv_2102_01174

open Filter Topology

/-! ### 1. Theorem 1: Optimal Relay Placement for the 2-Relay Network -/

/-- A symmetric interior placement `symmPos d β` (`0 < β < 1 / 2`, `0 < d`) is a valid 2-relay
topology with all four nodes pairwise distinct. -/
theorem validTwoRelayPos_symmPos {d β : ℝ} (hd : 0 < d) (hβ0 : 0 < β) (hβhalf : β < 1 / 2) :
    ValidTwoRelayPos d (point2D (β * d) 0) (point2D ((1 - β) * d) 0) := by
  rw [validTwoRelayPos_iff]
  intro i j hij
  have hx : ∀ k : Fin 4, twoRelayPos d (point2D (β * d) 0) (point2D ((1 - β) * d) 0) k 0 =
      match k with
      | 0 => 0
      | 1 => β * d
      | 2 => (1 - β) * d
      | 3 => d := fun k => by
    fin_cases k
    · simp only [Fin.zero_eta, twoRelayPos_0, point2D_zero]
    · simp only [Fin.mk_one, twoRelayPos_1, point2D_zero]
    · simp only [Fin.reduceFinMk, twoRelayPos_2, point2D_zero]
    · simp only [Fin.reduceFinMk, twoRelayPos_3, point2D_zero]
  intro heq
  have hx_eq := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) heq
  rw [hx i, hx j] at hx_eq
  fin_cases i <;> fin_cases j <;> simp only at hx_eq hij <;> first | exact hij rfl | nlinarith

/-- Theorem 1 (strict upper bound, LP P3 form): for `d > 0`, `a > 1`, `γ > 0`, and
`γ / d ^ a > 3 ^ a`, every valid planar 2-relay topology has approximate capacity strictly
smaller than `cStar γ a d = 2 * log₂(γ / d ^ a)`. -/
theorem main_theorem_strict_upper_bound {γ a d : ℝ} {p₁ p₂ : EuclideanSpace ℝ (Fin 2)}
    (hd : 0 < d) (ha : 1 < a) (hγ : 0 < γ) (hγd : 3 ^ a < γ / d ^ a)
    (hvalid : ValidTwoRelayPos d p₁ p₂) :
    approxCapP3 (topoLinkCap γ a (twoRelayPos d p₁ p₂)) < cStar γ a d := by
  rcases exists_symm_or_lt_cStar hd ha hγ hγd hvalid with hlt | ⟨β, hβ0, hβhalf, hle⟩
  · exact hlt
  · have hP4 := approxCapP3_symm_eq_approxCapP4 hd ha hγ hγd hβ0 hβhalf
    have hlt4 := approxCapP4_lt_cStar hd (by linarith) hγ hγd hβ0 hβhalf
    linarith

/-- Theorem 1 (strict upper bound, LP P1 form): equivalent formulation in terms of LP P1. -/
theorem main_theorem_strict_upper_bound_P1 {γ a d : ℝ} {p₁ p₂ : EuclideanSpace ℝ (Fin 2)}
    (hd : 0 < d) (ha : 1 < a) (hγ : 0 < γ) (hγd : 3 ^ a < γ / d ^ a)
    (hvalid : ValidTwoRelayPos d p₁ p₂) :
    approxCapP1 2 (topoLinkCap γ a (twoRelayPos d p₁ p₂)) < cStar γ a d := by
  rw [approxCapP1_two_eq_approxCapP3]
  exact main_theorem_strict_upper_bound hd ha hγ hγd hvalid

private lemma tendsto_symmEll1_atTop {γ a d : ℝ} (hd : 0 < d) (ha : 0 < a) (hγ : 0 < γ) :
    Tendsto (fun β : ℝ => symmEll1 γ a d β) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have h1 : Tendsto (fun β : ℝ => β * d) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun β : ℝ => β * d) := continuous_id.mul continuous_const
      have ht : Tendsto (fun β : ℝ => β * d) (nhds 0) (nhds (0 * d)) := hc.tendsto 0
      simpa using ht.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with β hβ
      exact mul_pos hβ hd
  have h2 : Tendsto (fun x : ℝ => x ^ a) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : (0 : ℝ) ^ a = 0 := Real.zero_rpow ha.ne'
      have hc : ContinuousAt (fun x : ℝ => x ^ a) 0 :=
        Real.continuousAt_rpow_const 0 a (Or.inr ha.le)
      simpa [h0] using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact Real.rpow_pos_of_pos hx a
  have h3 : Tendsto (fun β : ℝ => (β * d) ^ a) (nhdsWithin 0 (Set.Ioi 0))
      (nhdsWithin 0 (Set.Ioi 0)) := h2.comp h1
  have h4 : Tendsto (fun β : ℝ => γ / (β * d) ^ a) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    have hinv : Tendsto (fun β : ℝ => ((β * d) ^ a)⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
      tendsto_inv_nhdsGT_zero.comp h3
    simpa [div_eq_mul_inv] using Filter.Tendsto.const_mul_atTop hγ hinv
  have h5 : Tendsto (fun β : ℝ => Real.log (γ / (β * d) ^ a))
      (nhdsWithin 0 (Set.Ioi 0)) atTop := Real.tendsto_log_atTop.comp h4
  have hlog2 : 0 < (Real.log 2)⁻¹ := inv_pos.2 (Real.log_pos (by norm_num))
  have h6 : Tendsto (fun β : ℝ => Real.log (γ / (β * d) ^ a) / Real.log 2)
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    simpa [div_eq_mul_inv] using Filter.Tendsto.atTop_mul_const hlog2 h5
  simpa only [symmEll1_def, linkCap_def, Real.logb] using h6

private lemma tendsto_symmEll2_zero {γ a d : ℝ} (hd : 0 < d) (hγ : 0 < γ) :
    Tendsto (fun β : ℝ => symmEll2 γ a d β) (nhdsWithin 0 (Set.Ioi 0)) (nhds (linkCap γ a d)) := by
  have hc : ContinuousAt (fun β : ℝ => Real.log (γ / ((1 - β) * d) ^ a) / Real.log 2) 0 := by
    have hden : ((1 - (0 : ℝ)) * d) ^ a ≠ 0 := by
      simp [(Real.rpow_pos_of_pos hd a).ne']
    have hq : γ / ((1 - (0 : ℝ)) * d) ^ a ≠ 0 := div_ne_zero hγ.ne' hden
    have hc1 : ContinuousAt (fun β : ℝ => ((1 - β) * d) ^ a) 0 := by
      refine ContinuousAt.rpow_const ?_ (Or.inl (by simp [hd.ne']))
      exact (continuousAt_const.sub continuousAt_id).mul continuousAt_const
    have hc2 : ContinuousAt (fun β : ℝ => γ / ((1 - β) * d) ^ a) 0 :=
      continuousAt_const.div hc1 hden
    exact (hc2.log hq).div_const (Real.log 2)
  have hlim : Tendsto (fun β : ℝ => Real.log (γ / ((1 - β) * d) ^ a) / Real.log 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log (γ / ((1 - (0 : ℝ)) * d) ^ a) / Real.log 2)) :=
    hc.tendsto.mono_left nhdsWithin_le_nhds
  simpa [symmEll2_def, linkCap_def, Real.logb] using hlim

private lemma tendsto_symmEll3_zero {γ a d : ℝ} (hd : 0 < d) (hγ : 0 < γ) :
    Tendsto (fun β : ℝ => symmEll3 γ a d β) (nhdsWithin 0 (Set.Ioi 0)) (nhds (linkCap γ a d)) := by
  have hc : ContinuousAt (fun β : ℝ => Real.log (γ / ((1 - 2 * β) * d) ^ a) / Real.log 2) 0 := by
    have hden : ((1 - 2 * (0 : ℝ)) * d) ^ a ≠ 0 := by
      simp [(Real.rpow_pos_of_pos hd a).ne']
    have hq : γ / ((1 - 2 * (0 : ℝ)) * d) ^ a ≠ 0 := div_ne_zero hγ.ne' hden
    have hc1 : ContinuousAt (fun β : ℝ => ((1 - 2 * β) * d) ^ a) 0 := by
      refine ContinuousAt.rpow_const ?_ (Or.inl (by simp [hd.ne']))
      exact (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).mul continuousAt_const
    have hc2 : ContinuousAt (fun β : ℝ => γ / ((1 - 2 * β) * d) ^ a) 0 :=
      continuousAt_const.div hc1 hden
    exact (hc2.log hq).div_const (Real.log 2)
  have hlim : Tendsto (fun β : ℝ => Real.log (γ / ((1 - 2 * β) * d) ^ a) / Real.log 2)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Real.log (γ / ((1 - 2 * (0 : ℝ)) * d) ^ a) / Real.log 2)) :=
    hc.tendsto.mono_left nhdsWithin_le_nhds
  simpa [symmEll3_def, linkCap_def, Real.logb] using hlim

/-- Theorem 1 & Corollary 1 (asymptotic achievability): as the two relays approach the source
and destination symmetrically (`β → 0⁺`), the approximate capacity converges to
`cStar γ a d = 2 * log₂(γ / d ^ a)`. -/
theorem main_theorem_asymptotic_achievability {γ a d : ℝ}
    (hd : 0 < d) (ha : 1 < a) (hγ : 0 < γ) (hγd : 3 ^ a < γ / d ^ a) :
    Tendsto (fun β : ℝ => approxCapP3 (topoLinkCap γ a (symmPos d β)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (cStar γ a d)) := by
  have ha0 : 0 < a := by linarith
  have hγd1 : 1 < γ / d ^ a := lt_trans (Real.one_lt_rpow (by norm_num) ha0) hγd
  have h1 : Tendsto (fun β : ℝ => symmEll1 γ a d β) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    tendsto_symmEll1_atTop hd ha0 hγ
  have h1_inv : Tendsto (fun β : ℝ => (symmEll1 γ a d β)⁻¹) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_inv_atTop_zero.comp h1
  have h2 : Tendsto (fun β : ℝ => symmEll2 γ a d β)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (linkCap γ a d)) := tendsto_symmEll2_zero hd hγ
  have h3 : Tendsto (fun β : ℝ => symmEll3 γ a d β)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (linkCap γ a d)) := tendsto_symmEll3_zero hd hγ
  have h3_div : Tendsto (fun β : ℝ => symmEll3 γ a d β * (symmEll1 γ a d β)⁻¹)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using h3.mul h1_inv
  have h23_div : Tendsto (fun β : ℝ => (symmEll2 γ a d β - symmEll3 γ a d β) *
      (symmEll1 γ a d β)⁻¹) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using (h2.sub h3).mul h1_inv
  have hnum : Tendsto (fun β : ℝ =>
      symmEll2 γ a d β * (2 - symmEll3 γ a d β * (symmEll1 γ a d β)⁻¹))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (cStar γ a d)) := by
    have h2sub : Tendsto (fun β : ℝ => 2 - symmEll3 γ a d β * (symmEll1 γ a d β)⁻¹)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 - 0)) := tendsto_const_nhds.sub h3_div
    have h := h2.mul h2sub
    simpa [cStar_def, mul_comm] using h
  have hden : Tendsto (fun β : ℝ =>
      1 + (symmEll2 γ a d β - symmEll3 γ a d β) * (symmEll1 γ a d β)⁻¹)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h23_div
  have hfrac : Tendsto (fun β : ℝ =>
      symmEll2 γ a d β * (2 - symmEll3 γ a d β * (symmEll1 γ a d β)⁻¹) /
        (1 + (symmEll2 γ a d β - symmEll3 γ a d β) * (symmEll1 γ a d β)⁻¹))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (cStar γ a d)) := by
    have h := hnum.div hden one_ne_zero
    rw [div_one] at h
    exact h
  have hev : ∀ᶠ β in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      symmEll2 γ a d β * (2 - symmEll3 γ a d β * (symmEll1 γ a d β)⁻¹) /
        (1 + (symmEll2 γ a d β - symmEll3 γ a d β) * (symmEll1 γ a d β)⁻¹) =
      approxCapP3 (topoLinkCap γ a (symmPos d β)) := by
    have hIoo : Set.Ioo (0 : ℝ) (1 / 3) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Ioo_mem_nhdsGT (by norm_num)
    filter_upwards [hIoo] with β hβ
    rw [approxCapP3_symm_lt_third hd ha hγ hγd hβ.1 hβ.2]
    have hℓ₁_pos : 0 < symmEll1 γ a d β := by
      have hℓ₄ : 0 < linkCap γ a d := linkCap_pos hγd1
      have hle : linkCap γ a d ≤ symmEll1 γ a d β := by
        rw [symmEll1_def]
        exact linkCap_antitone hγ ha0 (mul_pos hβ.1 hd) (by nlinarith [hβ.2])
      linarith
    have hnum_eq :
        symmEll2 γ a d β * (2 - symmEll3 γ a d β * (symmEll1 γ a d β)⁻¹) =
          symmEll2 γ a d β * (2 * symmEll1 γ a d β - symmEll3 γ a d β) /
            symmEll1 γ a d β := by
      field_simp [hℓ₁_pos.ne']
    have hden_eq :
        1 + (symmEll2 γ a d β - symmEll3 γ a d β) * (symmEll1 γ a d β)⁻¹ =
          (symmEll1 γ a d β + symmEll2 γ a d β - symmEll3 γ a d β) /
            symmEll1 γ a d β := by
      field_simp [hℓ₁_pos.ne']
      ring
    rw [hnum_eq, hden_eq, div_div_div_cancel_right₀ hℓ₁_pos.ne']
  exact hfrac.congr' hev

/-- Theorem 1 (combined optimality statement): under `γ / d ^ a > 3 ^ a` and `a > 1`, every
valid planar 2-relay topology has approximate capacity strictly below `cStar γ a d`, while
placing one relay arbitrarily close to the source and the other arbitrarily close to the
destination gets arbitrarily close to `cStar γ a d`. -/
theorem main_theorem {γ a d : ℝ}
    (hd : 0 < d) (ha : 1 < a) (hγ : 0 < γ) (hγd : 3 ^ a < γ / d ^ a) :
    (∀ p₁ p₂ : EuclideanSpace ℝ (Fin 2), ValidTwoRelayPos d p₁ p₂ →
      approxCapP3 (topoLinkCap γ a (twoRelayPos d p₁ p₂)) < cStar γ a d) ∧
    (∀ ε : ℝ, 0 < ε → ∃ β : ℝ, 0 < β ∧ β < 1 / 2 ∧
      ValidTwoRelayPos d (point2D (β * d) 0) (point2D ((1 - β) * d) 0) ∧
      cStar γ a d - ε < approxCapP3 (topoLinkCap γ a (symmPos d β))) := by
  refine ⟨fun p₁ p₂ hvalid => main_theorem_strict_upper_bound hd ha hγ hγd hvalid, ?_⟩
  intro ε hε
  have htend := main_theorem_asymptotic_achievability hd ha hγ hγd
  have hev1 : ∀ᶠ β in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      cStar γ a d - ε < approxCapP3 (topoLinkCap γ a (symmPos d β)) :=
    htend.eventually (Ioi_mem_nhds (by linarith))
  have hev2 : ∀ᶠ β in nhdsWithin (0 : ℝ) (Set.Ioi 0), β ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨β, hβ_lt, hβ_mem⟩ := (hev1.and hev2).exists
  exact ⟨β, hβ_mem.1, hβ_mem.2, validTwoRelayPos_symmPos hd hβ_mem.1 hβ_mem.2, hβ_lt⟩

/-! ### 2. Corollary 1: Exact Optimal Approximate Capacity `C⋆` -/

/-- Corollary 1 (LP P3 form): the supremum approximate capacity achievable over all valid planar
2-relay topologies is `cStar γ a d = 2 * log₂(γ / d ^ a)`. -/
theorem corollary1_optimum_cap {γ a d : ℝ}
    (hd : 0 < d) (ha : 1 < a) (hγ : 0 < γ) (hγd : 3 ^ a < γ / d ^ a) :
    sSup {v : ℝ | ∃ p₁ p₂ : EuclideanSpace ℝ (Fin 2),
      ValidTwoRelayPos d p₁ p₂ ∧ approxCapP3 (topoLinkCap γ a (twoRelayPos d p₁ p₂)) = v} =
      cStar γ a d := by
  set S : Set ℝ := {v : ℝ | ∃ p₁ p₂ : EuclideanSpace ℝ (Fin 2),
    ValidTwoRelayPos d p₁ p₂ ∧ approxCapP3 (topoLinkCap γ a (twoRelayPos d p₁ p₂)) = v}
  have hne : S.Nonempty := by
    refine ⟨approxCapP3 (topoLinkCap γ a (symmPos d (1 / 4))),
      point2D ((1 / 4) * d) 0, point2D ((1 - 1 / 4) * d) 0,
      validTwoRelayPos_symmPos hd (by norm_num) (by norm_num), ?_⟩
    rw [symmPos_def, projPos_def]
  have hbdd : BddAbove S := by
    refine ⟨cStar γ a d, ?_⟩
    rintro v ⟨p₁, p₂, hvalid, rfl⟩
    exact (main_theorem_strict_upper_bound hd ha hγ hγd hvalid).le
  apply le_antisymm
  · apply csSup_le hne
    rintro v ⟨p₁, p₂, hvalid, rfl⟩
    exact (main_theorem_strict_upper_bound hd ha hγ hγd hvalid).le
  · apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨β, hβ0, hβhalf, hvalid, hgt⟩ := (main_theorem hd ha hγ hγd).2 ε hε
    have hmem : approxCapP3 (topoLinkCap γ a (symmPos d β)) ∈ S :=
      ⟨point2D (β * d) 0, point2D ((1 - β) * d) 0, hvalid, by rw [symmPos_def, projPos_def]⟩
    have hle : approxCapP3 (topoLinkCap γ a (symmPos d β)) ≤ sSup S := le_csSup hbdd hmem
    linarith

/-- Corollary 1 (LP P1 form): equivalent supremum statement for LP P1 (`N = 2`). -/
theorem corollary1_optimum_cap_P1 {γ a d : ℝ}
    (hd : 0 < d) (ha : 1 < a) (hγ : 0 < γ) (hγd : 3 ^ a < γ / d ^ a) :
    sSup {v : ℝ | ∃ p₁ p₂ : EuclideanSpace ℝ (Fin 2),
      ValidTwoRelayPos d p₁ p₂ ∧ approxCapP1 2 (topoLinkCap γ a (twoRelayPos d p₁ p₂)) = v} =
      cStar γ a d := by
  have hset :
      {v : ℝ | ∃ p₁ p₂ : EuclideanSpace ℝ (Fin 2),
        ValidTwoRelayPos d p₁ p₂ ∧ approxCapP1 2 (topoLinkCap γ a (twoRelayPos d p₁ p₂)) = v} =
      {v : ℝ | ∃ p₁ p₂ : EuclideanSpace ℝ (Fin 2),
        ValidTwoRelayPos d p₁ p₂ ∧ approxCapP3 (topoLinkCap γ a (twoRelayPos d p₁ p₂)) = v} := by
    ext v
    simp only [Set.mem_ofPred_eq, approxCapP1_two_eq_approxCapP3]
  rw [hset]
  exact corollary1_optimum_cap hd ha hγ hγd

/-! ### 3. Remark 3: Line Network Outperforms `C⋆` for `d ≥ γ ^ (1 / a) / 3` -/

private lemma line_network_routing_lower_bound {γ a d : ℝ}
    (hd : 0 < d) (hcap_nn : 0 ≤ linkCap γ a (d / 3)) :
    linkCap γ a (d / 3) ≤ approxCapP3 (topoLinkCap γ a (symmPos d (1 / 3))) := by
  let lam : Fin 4 → Fin 4 → ℝ := fun j i =>
    match j, i with
    | 1, 0 => 1
    | 2, 1 => 1
    | 3, 2 => 1
    | _, _ => 0
  have hlam : IsFeasibleSchedule3 lam := by
    rw [isFeasibleSchedule3_iff]
    norm_num [lam]
  have h10 : topoLinkCap γ a (symmPos d (1 / 3)) 1 0 = linkCap γ a (d / 3) := by
    rw [topoLinkCap_symmPos_10 hd (by norm_num), symmEll1_def]; ring_nf
  have h32 : topoLinkCap γ a (symmPos d (1 / 3)) 3 2 = linkCap γ a (d / 3) := by
    rw [topoLinkCap_symmPos_32 hd (by norm_num), symmEll1_def]; ring_nf
  have h21 : topoLinkCap γ a (symmPos d (1 / 3)) 2 1 = linkCap γ a (d / 3) := by
    rw [topoLinkCap_symmPos_21 hd (by norm_num), symmEll3_def]; ring_nf
  have hmin : minCut3 (topoLinkCap γ a (symmPos d (1 / 3))) lam = linkCap γ a (d / 3) := by
    rw [minCut3_def, cutD_def, cutE_def, cutF_def, cutG_def]
    simp only [lam, zero_mul, one_mul, zero_add, add_zero, h10, h32, h21]
    have h2le : linkCap γ a (d / 3) ≤ linkCap γ a (d / 3) + linkCap γ a (d / 3) := by linarith
    rw [min_self, min_eq_left h2le, min_self]
  exact hmin ▸ minCut3_le_approxCapP3 hlam

private lemma linkCap_third_eq {γ a d : ℝ} (hd : 0 < d) (hγ : 0 < γ) :
    linkCap γ a (d / 3) = linkCap γ a d + Real.logb 2 (3 ^ a) := by
  rw [linkCap_def, linkCap_def, Real.logb, Real.logb, Real.logb]
  have h3a : (0 : ℝ) < 3 ^ a := Real.rpow_pos_of_pos (by norm_num) a
  have hda : (0 : ℝ) < d ^ a := Real.rpow_pos_of_pos hd a
  have hdiv : γ / (d / 3) ^ a = (γ / d ^ a) * 3 ^ a := by
    rw [Real.div_rpow hd.le (by norm_num)]
    field_simp [hda.ne', h3a.ne']
  rw [hdiv, Real.log_mul (div_pos hγ hda).ne' h3a.ne', add_div]

/-- Remark 3: when `d ≥ γ ^ (1 / a) / 3` (equivalently `γ / d ^ a ≤ 3 ^ a`) and the equally
spaced line-network hops have nonnegative capacity (`1 ≤ γ / (d / 3) ^ a`), the equally spaced
line network `symmPos d (1 / 3)` achieves approximate capacity at least `cStar γ a d`. -/
theorem remark3_line_network_outperforms {γ a d : ℝ}
    (hd : 0 < d) (ha : 0 < a) (hγ : 0 < γ)
    (hd_ge : γ ^ (1 / a) / 3 ≤ d)
    (h1 : 1 ≤ γ / (d / 3) ^ a) :
    cStar γ a d ≤ approxCapP3 (topoLinkCap γ a (symmPos d (1 / 3))) := by
  have hcap_nn : 0 ≤ linkCap γ a (d / 3) := by
    rw [linkCap_def, Real.logb]
    exact div_nonneg (Real.log_nonneg h1) (Real.log_nonneg (by norm_num))
  have hle_3a : γ / d ^ a ≤ 3 ^ a := by
    have h3d : γ ^ (1 / a) ≤ 3 * d := by linarith
    have hpow : (γ ^ (1 / a)) ^ a ≤ (3 * d) ^ a :=
      Real.rpow_le_rpow (Real.rpow_nonneg hγ.le _) h3d ha.le
    rw [← Real.rpow_mul hγ.le, one_div_mul_cancel ha.ne', Real.rpow_one,
      Real.mul_rpow (by norm_num) hd.le] at hpow
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hd a)).2 hpow
  have hlog_le : linkCap γ a d ≤ Real.logb 2 (3 ^ a) := by
    rw [linkCap_def, Real.logb, Real.logb]
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (div_pos hγ (Real.rpow_pos_of_pos hd a)) hle_3a)
      (Real.log_nonneg (by norm_num))
  have hcstar : cStar γ a d ≤ linkCap γ a (d / 3) := by
    rw [cStar_def, linkCap_third_eq hd hγ]
    linarith
  exact le_trans hcstar (line_network_routing_lower_bound hd hcap_nn)

/-- Strict version of Remark 3: when `d > γ ^ (1 / a) / 3` and `1 ≤ γ / (d / 3) ^ a`, the
equally spaced line network strictly outperforms `cStar γ a d`. -/
theorem remark3_line_network_strictly_outperforms {γ a d : ℝ}
    (hd : 0 < d) (ha : 0 < a) (hγ : 0 < γ)
    (hd_gt : γ ^ (1 / a) / 3 < d)
    (h1 : 1 ≤ γ / (d / 3) ^ a) :
    cStar γ a d < approxCapP3 (topoLinkCap γ a (symmPos d (1 / 3))) := by
  have hcap_nn : 0 ≤ linkCap γ a (d / 3) := by
    rw [linkCap_def, Real.logb]
    exact div_nonneg (Real.log_nonneg h1) (Real.log_nonneg (by norm_num))
  have hlt_3a : γ / d ^ a < 3 ^ a := by
    have h3d : γ ^ (1 / a) < 3 * d := by linarith
    have hpow : (γ ^ (1 / a)) ^ a < (3 * d) ^ a :=
      Real.rpow_lt_rpow (Real.rpow_nonneg hγ.le _) h3d ha
    rw [← Real.rpow_mul hγ.le, one_div_mul_cancel ha.ne', Real.rpow_one,
      Real.mul_rpow (by norm_num) hd.le] at hpow
    exact (div_lt_iff₀ (Real.rpow_pos_of_pos hd a)).2 hpow
  have hlog_lt : linkCap γ a d < Real.logb 2 (3 ^ a) := by
    rw [linkCap_def, Real.logb, Real.logb]
    exact div_lt_div_of_pos_right
      (Real.log_lt_log (div_pos hγ (Real.rpow_pos_of_pos hd a)) hlt_3a)
      (Real.log_pos (by norm_num))
  have hcstar : cStar γ a d < linkCap γ a (d / 3) := by
    rw [cStar_def, linkCap_third_eq hd hγ]
    linarith
  exact lt_of_lt_of_le hcstar (line_network_routing_lower_bound hd hcap_nn)

/-! ### 4. Remark 1 Sharp 2-Bit Bound and 1-Bit Counterexample (Case 1 Erratum) -/

/-- Sharp Remark 1 capacity gap for `N = 2` under `γ / d_{j,i} ^ a > 1` alone: replacing the
exact link capacity `log₂(1 + γ / d_{j,i} ^ a)` by `log₂(γ / d_{j,i} ^ a)` reduces the
approximate capacity by at most `2` bits (since cuts `(P3f)` and `(P3g)` sum up to `2` units
of activation time). Under the stronger condition `γ / d_{j,i} ^ a ≥ 3` (proved in `Model.lean`
as `approxCapP3_exact_le_approx_add_one`), the gap is at most `1` bit. -/
theorem approxCapP3_exact_le_approx_add_two {γ a : ℝ}
    {pos : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    (h1 : ∀ i j : Fin 4, i ≠ j → 1 < γ / dist (pos j) (pos i) ^ a) :
    approxCapP3 (exactTopoLinkCap γ a pos) ≤ approxCapP3 (topoLinkCap γ a pos) + 2 := by
  apply approxCapP3_le_of_forall
  intro lam hlam
  have hs := (isFeasibleSchedule3_iff lam).1 hlam
  rcases hs with ⟨hTx0, hTx1, hTx2, hRx1, hRx2, hRx3,
    ha10, ha20, ha30, ha21, ha31, ha12, ha32⟩
  have hbound : ∀ j i : Fin 4, j ≠ i →
      exactTopoLinkCap γ a pos j i ≤ topoLinkCap γ a pos j i + 1 := fun j i hne => by
    rw [exactTopoLinkCap_def, topoLinkCap_def]
    exact exactLinkCap_le_linkCap_add_one (h1 i j hne.symm)
  have hD : cutD (exactTopoLinkCap γ a pos) lam ≤ cutD (topoLinkCap γ a pos) lam + 2 := by
    rw [cutD_def, cutD_def]
    have h1' := mul_le_mul_of_nonneg_left (hbound 3 1 (by decide)) ha31
    have h2' := mul_le_mul_of_nonneg_left (hbound 3 2 (by decide)) ha32
    have h3' := mul_le_mul_of_nonneg_left (hbound 3 0 (by decide)) ha30
    linarith
  have hE : cutE (exactTopoLinkCap γ a pos) lam ≤ cutE (topoLinkCap γ a pos) lam + 2 := by
    rw [cutE_def, cutE_def]
    have h1' := mul_le_mul_of_nonneg_left (hbound 1 0 (by decide)) ha10
    have h2' := mul_le_mul_of_nonneg_left (hbound 2 0 (by decide)) ha20
    have h3' := mul_le_mul_of_nonneg_left (hbound 3 0 (by decide)) ha30
    linarith
  have hF : cutF (exactTopoLinkCap γ a pos) lam ≤ cutF (topoLinkCap γ a pos) lam + 2 := by
    rw [cutF_def, cutF_def]
    have h1' := mul_le_mul_of_nonneg_left (hbound 2 1 (by decide)) ha21
    have h2' := mul_le_mul_of_nonneg_left (hbound 3 1 (by decide)) ha31
    have h3' := mul_le_mul_of_nonneg_left (hbound 2 0 (by decide)) ha20
    have h4' := mul_le_mul_of_nonneg_left (hbound 3 0 (by decide)) ha30
    linarith
  have hG : cutG (exactTopoLinkCap γ a pos) lam ≤ cutG (topoLinkCap γ a pos) lam + 2 := by
    rw [cutG_def, cutG_def]
    have h1' := mul_le_mul_of_nonneg_left (hbound 1 0 (by decide)) ha10
    have h2' := mul_le_mul_of_nonneg_left (hbound 3 2 (by decide)) ha32
    have h3' := mul_le_mul_of_nonneg_left (hbound 1 2 (by decide)) ha12
    have h4' := mul_le_mul_of_nonneg_left (hbound 3 0 (by decide)) ha30
    linarith
  have hmin : minCut3 (exactTopoLinkCap γ a pos) lam ≤
      minCut3 (topoLinkCap γ a pos) lam + 2 := by
    rw [minCut3_def, minCut3_def]
    have hmin_add : ∀ x₁ y₁ x₂ y₂ : ℝ, x₁ ≤ x₂ + 2 → y₁ ≤ y₂ + 2 →
        min x₁ y₁ ≤ min x₂ y₂ + 2 := fun x₁ y₁ x₂ y₂ hx hy => by
      rcases le_total x₂ y₂ with h | h
      · rw [min_eq_left h]; exact le_trans (min_le_left _ _) hx
      · rw [min_eq_right h]; exact le_trans (min_le_right _ _) hy
    exact hmin_add _ _ _ _ (hmin_add _ _ _ _ hD hE) (hmin_add _ _ _ _ hF hG)
  linarith [minCut3_le_approxCapP3 (ℓ := topoLinkCap γ a pos) hlam]

/-- Counterexample to the literal 1-bit capacity-gap claim in Remark 1 under `γ / d_{j,i} ^ a > 1`
alone: for `d = 1`, `a = 2`, `γ = 11 / 10`, and symmetric relays at `β = 1 / 100`, every distinct
pair satisfies `γ / d_{j,i} ^ a > 1`, yet the exact LP P3 (equivalently LP P1) capacity exceeds
the approximate capacity by strictly more than `1` bit. -/
theorem remark1_one_bit_counterexample :
    ∃ (γ a d : ℝ) (p₁ p₂ : EuclideanSpace ℝ (Fin 2)),
      0 < d ∧ 1 < a ∧ 0 < γ ∧ ValidTwoRelayPos d p₁ p₂ ∧
      (∀ i j : Fin 4, i ≠ j →
        1 < γ / dist (twoRelayPos d p₁ p₂ j) (twoRelayPos d p₁ p₂ i) ^ a) ∧
      approxCapP1 2 (topoLinkCap γ a (twoRelayPos d p₁ p₂)) + 1 <
        approxCapP1 2 (exactTopoLinkCap γ a (twoRelayPos d p₁ p₂)) := by
  let γ : ℝ := 11 / 10
  let a : ℝ := 2
  let d : ℝ := 1
  let β : ℝ := 1 / 100
  let p₁ : EuclideanSpace ℝ (Fin 2) := point2D (β * d) 0
  let p₂ : EuclideanSpace ℝ (Fin 2) := point2D ((1 - β) * d) 0
  have hpos_eq : twoRelayPos d p₁ p₂ = symmPos d β := by
    rw [symmPos_def, projPos_def]
  have hd : 0 < d := by norm_num [d]
  have hβ0 : 0 < β := by norm_num [β]
  have hβhalf : β < 1 / 2 := by norm_num [β]
  have hvalid : ValidTwoRelayPos d p₁ p₂ := validTwoRelayPos_symmPos hd hβ0 hβhalf
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsnr : ∀ i j : Fin 4, i ≠ j →
      1 < γ / dist (twoRelayPos d p₁ p₂ j) (twoRelayPos d p₁ p₂ i) ^ a := by
    intro i j hij
    rw [hpos_eq]
    have hdist_le : dist (symmPos d β j) (symmPos d β i) ≤ 1 := by
      have hcoord : ∀ k : Fin 4, 0 ≤ symmPos d β k 0 ∧ symmPos d β k 0 ≤ 1 := by
        intro k
        fin_cases k <;> simp [symmPos_def, projPos_def, β, d] <;> norm_num
      have hy : ∀ k : Fin 4, symmPos d β k 1 = 0 := by
        intro k
        fin_cases k <;> simp [symmPos_def, projPos_def]
      have hd_eq : dist (symmPos d β j) (symmPos d β i) =
          |symmPos d β j 0 - symmPos d β i 0| := by
        rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, hy j, hy i]
        simp [Real.dist_eq, sq_abs, Real.sqrt_sq_eq_abs]
      rw [hd_eq, abs_le]
      exact ⟨by linarith [(hcoord j).1, (hcoord i).2], by linarith [(hcoord j).2, (hcoord i).1]⟩
    have hdist_pos : 0 < dist (symmPos d β j) (symmPos d β i) := by
      rw [dist_pos, ← hpos_eq]
      exact ((validTwoRelayPos_iff d p₁ p₂).1 hvalid) hij.symm
    have hpow_le : dist (symmPos d β j) (symmPos d β i) ^ a ≤ 1 := by
      simpa [a] using Real.rpow_le_rpow hdist_pos.le hdist_le (by norm_num : (0 : ℝ) ≤ 2)
    have hpow_pos : 0 < dist (symmPos d β j) (symmPos d β i) ^ a :=
      Real.rpow_pos_of_pos hdist_pos a
    rw [one_lt_div hpow_pos]
    linarith [show (1 : ℝ) < γ by norm_num [γ]]
  refine ⟨γ, a, d, p₁, p₂, hd, by norm_num [a], by norm_num [γ], hvalid, hsnr, ?_⟩
  rw [approxCapP1_two_eq_approxCapP3, approxCapP1_two_eq_approxCapP3, hpos_eq]
  have hlink_lt : ∀ r : ℝ, 98 / 100 ≤ r → linkCap γ a r ≤ 1 / 4 := by
    intro r hr
    have hrpos : 0 < r := by linarith
    rw [linkCap_def, Real.logb, div_le_iff₀ hlog2]
    have hbase : γ / r ^ a ≤ 11 / 10 / (98 / 100) ^ (2 : ℕ) := by
      have hsq : (98 / 100 : ℝ) ^ (2 : ℕ) ≤ r ^ a := by
        rw [show r ^ a = r ^ (2 : ℕ) by simp [a]]
        nlinarith
      exact div_le_div_of_nonneg_left (by norm_num [γ]) (by positivity) hsq
    have h4 : (γ / r ^ a) ^ (4 : ℕ) ≤ 2 := by
      have hnn : 0 ≤ γ / r ^ a := div_nonneg (by norm_num [γ]) (Real.rpow_nonneg hrpos.le a)
      have hpow4 : (γ / r ^ a) ^ (4 : ℕ) ≤ (11 / 10 / (98 / 100) ^ (2 : ℕ)) ^ (4 : ℕ) :=
        pow_le_pow_left₀ hnn hbase 4
      linarith [show (11 / 10 / (98 / 100) ^ (2 : ℕ) : ℝ) ^ (4 : ℕ) ≤ 2 by norm_num]
    have hlog4 : Real.log ((γ / r ^ a) ^ (4 : ℕ)) ≤ Real.log 2 :=
      Real.log_le_log (pow_pos (div_pos (by norm_num [γ]) (Real.rpow_pos_of_pos hrpos a)) 4) h4
    rw [Real.log_pow] at hlog4
    push_cast at hlog4
    linarith
  have happrox_le : approxCapP3 (topoLinkCap γ a (symmPos d β)) ≤ 1 / 2 := by
    apply approxCapP3_le_of_forall
    intro lam hlam
    have hs := (isFeasibleSchedule3_iff lam).1 hlam
    rcases hs with ⟨hTx0, hTx1, -, -, -, -, ha10, ha20, ha30, ha21, ha31, -, -⟩
    have hminF : minCut3 (topoLinkCap γ a (symmPos d β)) lam ≤
        cutF (topoLinkCap γ a (symmPos d β)) lam := by
      rw [minCut3_def]; exact le_trans (min_le_right _ _) (min_le_left _ _)
    rw [cutF_def] at hminF
    have h21 : topoLinkCap γ a (symmPos d β) 2 1 ≤ 1 / 4 := by
      rw [topoLinkCap_symmPos_21 hd hβhalf, symmEll3_def]
      exact hlink_lt _ (by norm_num [β, d])
    have h31 : topoLinkCap γ a (symmPos d β) 3 1 ≤ 1 / 4 := by
      rw [topoLinkCap_symmPos_31 hd hβhalf, symmEll2_def]
      exact hlink_lt _ (by norm_num [β, d])
    have h20 : topoLinkCap γ a (symmPos d β) 2 0 ≤ 1 / 4 := by
      rw [topoLinkCap_symmPos_20 hd hβhalf, symmEll2_def]
      exact hlink_lt _ (by norm_num [β, d])
    have h30 : topoLinkCap γ a (symmPos d β) 3 0 ≤ 1 / 4 := by
      rw [topoLinkCap_symmPos_30 hd, symmEll4_def]
      exact hlink_lt _ (by norm_num [d])
    nlinarith
  let lam : Fin 4 → Fin 4 → ℝ := fun j i =>
    match j, i with
    | 1, 0 => 1 / 10
    | 3, 2 => 1 / 10
    | 2, 0 => 9 / 10
    | 3, 1 => 9 / 10
    | 2, 1 => 1 / 10
    | _, _ => 0
  have hlam : IsFeasibleSchedule3 lam := by
    rw [isFeasibleSchedule3_iff]
    norm_num [lam]
  have hexact_ge_one : ∀ r : ℝ, 0 < r → r ≤ 1 → 1 ≤ exactLinkCap γ a r := by
    intro r hrpos hrle
    rw [exactLinkCap_def, Real.logb, le_div_iff₀ hlog2, one_mul]
    have hpow : r ^ a ≤ 1 := by
      simpa [a] using Real.rpow_le_rpow hrpos.le hrle (by norm_num : (0 : ℝ) ≤ 2)
    have hdiv : 11 / 10 ≤ γ / r ^ a := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hrpos a)]
      have hmul : (11 / 10 : ℝ) * r ^ a ≤ (11 / 10 : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hpow (by norm_num)
      linarith [show γ = 11 / 10 from rfl]
    exact Real.log_le_log (by norm_num) (by linarith)
  have hexact_short : 13 ≤ exactLinkCap γ a (1 / 100) := by
    rw [exactLinkCap_def, Real.logb, le_div_iff₀ hlog2]
    have hval : (2 : ℝ) ^ (13 : ℕ) ≤ 1 + γ / (1 / 100 : ℝ) ^ a := by
      rw [show (1 / 100 : ℝ) ^ a = (1 / 100 : ℝ) ^ (2 : ℕ) by simp [a]]
      norm_num [γ]
    have hlog := Real.log_le_log (by positivity) hval
    rw [Real.log_pow] at hlog
    push_cast at hlog
    exact hlog
  have h10 : 13 ≤ exactTopoLinkCap γ a (symmPos d β) 1 0 := by
    rw [exactTopoLinkCap_def, symmPos_def, dist_projPos_10 hd hβ0]
    simpa [β, d] using hexact_short
  have h32 : 13 ≤ exactTopoLinkCap γ a (symmPos d β) 3 2 := by
    rw [exactTopoLinkCap_def, symmPos_def, dist_projPos_32 hd hβ0]
    simpa [β, d] using hexact_short
  have h20 : 1 ≤ exactTopoLinkCap γ a (symmPos d β) 2 0 := by
    rw [exactTopoLinkCap_def, symmPos_def, dist_projPos_20 hd (by norm_num [β])]
    exact hexact_ge_one _ (by norm_num [β, d]) (by norm_num [β, d])
  have h31 : 1 ≤ exactTopoLinkCap γ a (symmPos d β) 3 1 := by
    rw [exactTopoLinkCap_def, symmPos_def, dist_projPos_31 hd (by norm_num [β])]
    exact hexact_ge_one _ (by norm_num [β, d]) (by norm_num [β, d])
  have h21 : 1 ≤ exactTopoLinkCap γ a (symmPos d β) 2 1 := by
    rw [exactTopoLinkCap_def, symmPos_def, dist_projPos_21 hd (by norm_num [β])]
    exact hexact_ge_one _ (by norm_num [β, d]) (by norm_num [β, d])
  have hmin_ge : (19 / 10 : ℝ) ≤ minCut3 (exactTopoLinkCap γ a (symmPos d β)) lam := by
    rw [minCut3_def, cutD_def, cutE_def, cutF_def, cutG_def]
    simp only [lam, zero_mul, add_zero, le_min_iff]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hexact_ge : (19 / 10 : ℝ) ≤ approxCapP3 (exactTopoLinkCap γ a (symmPos d β)) :=
    le_trans hmin_ge (minCut3_le_approxCapP3 hlam)
  linarith

/-! ### 5. Appendix A Eq. (29) Strict-Inequality Counterexample (Case 1 Erratum) -/

/-- Counterexample to the strict inequality `F_{3,1} < F_{2,0}` stated in Appendix A Eq. (29)
for `β₁ < β₂`: at `d = 1`, `a = 2`, `γ = 10` (satisfying `γ / d ^ a > 3 ^ a`), `β₁ = 2 / 5`,
and `β₂ = 9 / 20`, every Step-1 optimal solution (`λ_{3,1} = λ_{2,0}`) has `λ_{3,1} = λ_{2,0} = 0`
and hence `F 3 1 = 0 = F 2 0`. The repaired weak inequality `F 3 1 ≤ F 2 0` (proved in
`SymmetricReduction.proj_step2_F20_tight`) holds universally and suffices for Lemma 1. -/
theorem appendixA_eq29_strict_counterexample :
    ∃ (γ a d β₁ β₂ : ℝ),
      0 < d ∧ 1 < a ∧ 0 < γ ∧ 3 ^ a < γ / d ^ a ∧
      0 < β₁ ∧ 0 < β₂ ∧ β₁ < β₂ ∧ β₁ + β₂ < 1 ∧
      ∀ lam F : Fin 4 → Fin 4 → ℝ,
        IsFeasibleP1 2 (topoLinkCap γ a (projPos d β₁ β₂)) lam F →
        objP1 2 F = approxCapP1 2 (topoLinkCap γ a (projPos d β₁ β₂)) →
        lam 3 1 = lam 2 0 →
        F 3 1 = 0 ∧ F 2 0 = 0 ∧ ¬ (F 3 1 < F 2 0) := by
  let γ : ℝ := 10
  let a : ℝ := 2
  let d : ℝ := 1
  let β₁ : ℝ := 2 / 5
  let β₂ : ℝ := 9 / 20
  have hd : 0 < d := by norm_num [d]
  have ha : 1 < a := by norm_num [a]
  have ha0 : 0 < a := by linarith
  have hγ : 0 < γ := by norm_num [γ]
  have hγd : 3 ^ a < γ / d ^ a := by
    rw [show (3 : ℝ) ^ a = (3 : ℝ) ^ (2 : ℕ) by simp [a],
      show d ^ a = d ^ (2 : ℕ) by simp [a]]
    norm_num [γ, d]
  refine ⟨γ, a, d, β₁, β₂, hd, ha, hγ, hγd, by norm_num [β₁], by norm_num [β₂],
    by norm_num [β₁, β₂], by norm_num [β₁, β₂], ?_⟩
  set ℓ := topoLinkCap γ a (projPos d β₁ β₂)
  have h10 : ℓ 1 0 = linkCap γ a (2 / 5) := by
    rw [show ℓ = topoLinkCap γ a (projPos d β₁ β₂) from rfl, topoLinkCap_def,
      dist_projPos_10 hd (by norm_num [β₁])]; norm_num [β₁, d]
  have h32 : ℓ 3 2 = linkCap γ a (9 / 20) := by
    rw [show ℓ = topoLinkCap γ a (projPos d β₁ β₂) from rfl, topoLinkCap_def,
      dist_projPos_32 hd (by norm_num [β₂])]; norm_num [β₂, d]
  have h21 : ℓ 2 1 = linkCap γ a (3 / 20) := by
    rw [show ℓ = topoLinkCap γ a (projPos d β₁ β₂) from rfl, topoLinkCap_def,
      dist_projPos_21 hd (by norm_num [β₁, β₂])]; norm_num [β₁, β₂, d]
  have h31 : ℓ 3 1 = linkCap γ a (3 / 5) := by
    rw [show ℓ = topoLinkCap γ a (projPos d β₁ β₂) from rfl, topoLinkCap_def,
      dist_projPos_31 hd (by norm_num [β₁])]; norm_num [β₁, d]
  have h30 : ℓ 3 0 = linkCap γ a 1 := by
    rw [show ℓ = topoLinkCap γ a (projPos d β₁ β₂) from rfl, topoLinkCap_def,
      dist_projPos_30 hd]
  have hℓ32_pos : 0 < ℓ 3 2 := by
    rw [h32]
    apply linkCap_pos
    rw [show (9 / 20 : ℝ) ^ a = (9 / 20 : ℝ) ^ (2 : ℕ) by simp [a]]
    norm_num [γ]
  have hℓ32_le_10 : ℓ 3 2 ≤ ℓ 1 0 := by
    rw [h32, h10]; exact linkCap_antitone hγ ha0 (by norm_num) (by norm_num)
  have hℓ32_le_21 : ℓ 3 2 ≤ ℓ 2 1 := by
    rw [h32, h21]; exact linkCap_antitone hγ ha0 (by norm_num) (by norm_num)
  have hℓ31_lt_32 : ℓ 3 1 < ℓ 3 2 := by
    rw [h31, h32]; exact linkCap_strictAnti hγ ha0 (by norm_num) (by norm_num)
  have hℓ30_lt_32 : ℓ 3 0 < ℓ 3 2 := by
    rw [h30, h32]; exact linkCap_strictAnti hγ ha0 (by norm_num) (by norm_num)
  have hcap_ge : ℓ 3 2 ≤ approxCapP3 ℓ := by
    let lamR : Fin 4 → Fin 4 → ℝ := fun j i =>
      match j, i with
      | 1, 0 => 1
      | 2, 1 => 1
      | 3, 2 => 1
      | _, _ => 0
    have hlamR : IsFeasibleSchedule3 lamR := by
      rw [isFeasibleSchedule3_iff]; norm_num [lamR]
    have hminR : ℓ 3 2 ≤ minCut3 ℓ lamR := by
      rw [minCut3_def, cutD_def, cutE_def, cutF_def, cutG_def]
      simp only [lamR, zero_mul, one_mul, zero_add, add_zero, le_min_iff]
      exact ⟨⟨le_rfl, hℓ32_le_10⟩, ⟨hℓ32_le_21, by linarith⟩⟩
    exact le_trans hminR (minCut3_le_approxCapP3 hlamR)
  intro lam F hF hopt hsym
  have hF2 := (isFeasibleP1_two_iff ℓ lam F).1 hF
  rcases hF2 with ⟨hlam, -, hF20, -, -, hF31, -, -, -, -⟩
  have hs := (isFeasibleSchedule3_iff lam).1 hlam
  rcases hs with ⟨-, -, -, -, -, hRx3, -, _, h30n, -, h31n, -, h32n⟩
  have hcutD : ℓ 3 2 ≤ cutD ℓ lam := by
    have h1 := objP1_two_le_minCut3 hF
    have h2 : minCut3 ℓ lam ≤ cutD ℓ lam := by
      rw [minCut3_def]; exact le_trans (min_le_left _ _) (min_le_left _ _)
    rw [hopt, approxCapP1_two_eq_approxCapP3] at h1
    linarith
  rw [cutD_def] at hcutD
  have hlam31_zero : lam 3 1 = 0 := by nlinarith
  have hlam20_zero : lam 2 0 = 0 := by linarith
  have hF31_zero : F 3 1 = 0 := by
    rw [hlam31_zero, zero_mul] at hF31
    linarith
  have hF20_zero : F 2 0 = 0 := by
    rw [hlam20_zero, zero_mul] at hF20
    linarith
  exact ⟨hF31_zero, hF20_zero, by linarith⟩

/-! ### 6. Non-Vacuity Witness for Theorem 1 and Corollary 1 -/

/-- Non-vacuity witness: concrete planar 2-relay network (`d = 10`, `a = 2`, `γ = 1000`,
relays at `(2, 4)` and `(7, -3)`) jointly satisfying all standing hypotheses of Theorem 1
and Corollary 1, with strictly positive approximate capacity strictly below `cStar γ a d`. -/
theorem nonvacuity_theorem1_witness :
    ∃ (γ a d : ℝ) (p₁ p₂ : EuclideanSpace ℝ (Fin 2)),
      0 < d ∧ 1 < a ∧ 0 < γ ∧ 3 ^ a < γ / d ^ a ∧
      ValidTwoRelayPos d p₁ p₂ ∧
      0 < approxCapP3 (topoLinkCap γ a (twoRelayPos d p₁ p₂)) ∧
      approxCapP3 (topoLinkCap γ a (twoRelayPos d p₁ p₂)) < cStar γ a d := by
  let γ : ℝ := 1000
  let a : ℝ := 2
  let d : ℝ := 10
  let p₁ : EuclideanSpace ℝ (Fin 2) := point2D 2 4
  let p₂ : EuclideanSpace ℝ (Fin 2) := point2D 7 (-3)
  have hd : 0 < d := by norm_num [d]
  have ha : 1 < a := by norm_num [a]
  have hγ : 0 < γ := by norm_num [γ]
  have hγd : 3 ^ a < γ / d ^ a := by
    rw [show (3 : ℝ) ^ a = (3 : ℝ) ^ (2 : ℕ) by simp [a],
      show d ^ a = d ^ (2 : ℕ) by simp [a]]
    norm_num [γ, d]
  have hvalid : ValidTwoRelayPos d p₁ p₂ := by
    rw [validTwoRelayPos_iff]
    intro i j hij
    have hx : ∀ k : Fin 4, twoRelayPos d p₁ p₂ k 0 =
        match k with
        | 0 => 0
        | 1 => 2
        | 2 => 7
        | 3 => 10 := fun k => by
      fin_cases k
      · simp only [Fin.zero_eta, twoRelayPos_0, point2D_zero]
      · simp only [Fin.mk_one, twoRelayPos_1, p₁, point2D_zero]
      · simp only [Fin.reduceFinMk, twoRelayPos_2, p₂, point2D_zero]
      · simp only [Fin.reduceFinMk, twoRelayPos_3, d, point2D_zero]
    intro heq
    have hx_eq := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) heq
    rw [hx i, hx j] at hx_eq
    fin_cases i <;> fin_cases j <;> simp only at hx_eq hij <;>
      first | exact hij rfl | norm_num at hx_eq
  have hpos : 0 < approxCapP3 (topoLinkCap γ a (twoRelayPos d p₁ p₂)) := by
    let lamD : Fin 4 → Fin 4 → ℝ := fun j i => if j = 3 ∧ i = 0 then 1 else 0
    have hlamD : IsFeasibleSchedule3 lamD := by
      rw [isFeasibleSchedule3_iff]; norm_num [lamD]
    have h30 : topoLinkCap γ a (twoRelayPos d p₁ p₂) 3 0 = linkCap γ a d := by
      rw [topoLinkCap_def, twoRelayPos_3, twoRelayPos_0, dist_point2D_zero]
      simp [d]
    have hcap30 : 0 < linkCap γ a d := by
      apply linkCap_pos
      rw [show d ^ a = d ^ (2 : ℕ) by simp [a]]
      norm_num [γ, d]
    have hminD : minCut3 (topoLinkCap γ a (twoRelayPos d p₁ p₂)) lamD = linkCap γ a d := by
      rw [minCut3_def, cutD_def, cutE_def, cutF_def, cutG_def]
      simp [lamD, h30]
    exact lt_of_lt_of_le hcap30 (hminD ▸ minCut3_le_approxCapP3 hlamD)
  exact ⟨γ, a, d, p₁, p₂, hd, ha, hγ, hγd, hvalid, hpos,
    main_theorem_strict_upper_bound hd ha hγ hγd hvalid⟩

end Papers.arxiv_2102_01174
