module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jayadev S. Athreya, David Aulicino, Harry
   Richman, "Counting Tripods on the Torus", arXiv:2111.01891v1,
   https://arxiv.org/abs/2111.01891, DOI: https://doi.org/10.1007/s40598-022-00216-z. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.GeometryOfNumbers.PrimitiveCounting.HardyWright
public import Mathlib.Analysis.Complex.Isometry
public import Papers.arxiv_2111_01891.Defs
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete

/-!
# Planar Lifting Rigidity and Quotient Tripod Invariants

This module builds on `Papers.arxiv-2111.01891.Defs` to establish planar lifting and translation
rigidity along `torusMk Λ` and basic quotient invariants (`length`, `tripodPoint`, `image`,
`minLegLength`, `maxLegLength`).

## Main declarations

* **Rigidity & lifting**:
  `Papers.«arxiv-2111.01891».TorusTripod.exists_linearIsometry_tripodLegVec`,
  `Papers.«arxiv-2111.01891».TorusTripod.perm_of_isometryEquiv_metricTripodGraph`,
  `Papers.«arxiv-2111.01891».TorusTripod.exists_lift_immersedTripod`,
  `Papers.«arxiv-2111.01891».TorusTripod.lift_immersedTripod_unique`.
* **Quotient invariants**:
  `Papers.«arxiv-2111.01891».TorusTripod.length`,
  `Papers.«arxiv-2111.01891».TorusTripod.tripodPoint`,
  `Papers.«arxiv-2111.01891».TorusTripod.image`,
  `Papers.«arxiv-2111.01891».TorusTripod.minLegLength`,
  `Papers.«arxiv-2111.01891».TorusTripod.maxLegLength`.

## Source correspondence

Formalizes `\label{sec:intro}`, `\label{def:tripod}`, and `\label{sec:lifting}` of
`Tripods_on_the_Torus_v7.tex` (`arXiv:2111.01891v1`).

## Source notes

None.
-/

public section

open scoped EuclideanGeometry RealInnerProductSpace Real ComplexConjugate Topology

namespace Papers.arxiv_2111_01891

namespace TorusTripod

open EuclideanGeometry

section RigidityAndLifting

/-- Linear isometry realizing three unit vectors pairwise at angle `2π / 3`. -/
theorem exists_linearIsometry_tripodLegVec {u : Fin 3 → ℂ} (hnorm : ∀ i, ‖u i‖ = 1)
    (hinner : ∀ i j, i ≠ j → ⟪u i, u j⟫ = -(1 / 2)) :
    ∃ (Ψ : ℂ ≃ₗᵢ[ℝ] ℂ), ((∀ z, Ψ z = u 0 * z) ∨ (∀ z, Ψ z = u 0 * starRingEnd ℂ z)) ∧
      ∀ i, Ψ (tripodLegVec i) = u i := by
  have hsum : u 0 + u 1 + u 2 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp <| by
    rw [norm_add_sq_real, norm_add_sq_real, inner_add_left, hnorm 0, hnorm 1, hnorm 2,
      hinner 0 1 (by decide), hinner 0 2 (by decide), hinner 1 2 (by decide)]; ring)
  let c : ℂ := starRingEnd ℂ (u 0) * u 1
  have hcre : c.re = -(1 / 2) := by
    have hin : ⟪u 0, u 1⟫ = c.re := by rw [Complex.inner, mul_comm]
    linarith [hinner 0 1 (by decide)]
  have hcnorm : Complex.normSq c = 1 := by
    rw [Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_conj, hnorm 0, hnorm 1, mul_one, one_pow]
  have hcim_sq : c.im ^ 2 = (√3 / 2) ^ 2 := by
    rw [Complex.normSq_apply, hcre] at hcnorm; rw [div_pow, Real.sq_sqrt (by positivity)]; linarith
  have h0_conj : u 0 * starRingEnd ℂ (u 0) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm 0]; norm_num
  let a : Circle := ⟨u 0, by simp [Submonoid.unitSphere, hnorm 0]⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hcim_sq with hpos | hneg
  · have hu1 : u 1 = u 0 * tripodLegVec 1 := by
      have hc : c = torricelliRoot ^ 2 := by
        rw [torricelliRoot_sq]; apply Complex.ext <;> simp [hcre, hpos]
      rw [← one_mul (u 1), ← h0_conj, mul_assoc, show starRingEnd ℂ (u 0) * u 1 = c from rfl, hc,
        tripodLegVec_one]
    have hu2 : u 2 = u 0 * tripodLegVec 2 := by
      have hts := tripodLegVec_sum; rw [Fin.sum_univ_three, tripodLegVec_zero] at hts
      rw [show u 2 = -(u 0 + u 1) by linear_combination hsum, hu1,
        show -(u 0 + u 0 * tripodLegVec 1) = u 0 * -(1 + tripodLegVec 1) by ring,
        show -(1 + tripodLegVec 1) = tripodLegVec 2 by linear_combination -hts]
    refine ⟨rotation a, Or.inl fun _ ↦ rfl, fun i ↦ ?_⟩
    fin_cases i
    · change (a : ℂ) * 1 = u 0; rw [mul_one]
    · exact hu1.symm
    · exact hu2.symm
  · have hu1 : u 1 = u 0 * starRingEnd ℂ (tripodLegVec 1) := by
      have hc : c = (starRingEnd ℂ torricelliRoot) ^ 2 := by
        rw [conj_torricelliRoot_sq]; apply Complex.ext <;> simp [hcre, hneg]
      rw [← one_mul (u 1), ← h0_conj, mul_assoc, show starRingEnd ℂ (u 0) * u 1 = c from rfl, hc,
        tripodLegVec_one, map_pow]
    have hu2 : u 2 = u 0 * starRingEnd ℂ (tripodLegVec 2) := by
      have hts : (1 : ℂ) + starRingEnd ℂ (tripodLegVec 1) +
          starRingEnd ℂ (tripodLegVec 2) = 0 := by
        simpa [Fin.sum_univ_three, tripodLegVec_zero] using
          congrArg (starRingEnd ℂ) tripodLegVec_sum
      rw [show u 2 = -(u 0 + u 1) by linear_combination hsum, hu1,
        show -(u 0 + u 0 * starRingEnd ℂ (tripodLegVec 1)) =
          u 0 * -(1 + starRingEnd ℂ (tripodLegVec 1)) by ring,
        show -(1 + starRingEnd ℂ (tripodLegVec 1)) = starRingEnd ℂ (tripodLegVec 2) by
          linear_combination -hts]
    refine ⟨Complex.conjLIE.trans (rotation a), Or.inr fun _ ↦ rfl, fun i ↦ ?_⟩
    fin_cases i
    · change (a : ℂ) * starRingEnd ℂ 1 = u 0; rw [map_one, mul_one]
    · exact hu1.symm
    · exact hu2.symm

/-- Every origin-preserving isometry between metric tripod graphs with positive leg lengths
permutes the three legs cleanly and matches leg lengths accordingly. -/
theorem perm_of_isometryEquiv_metricTripodGraph {ℓ₁ ℓ₂ : Fin 3 → ℝ}
    (h₁ : ∀ i, 0 < ℓ₁ i) (h₂ : ∀ i, 0 < ℓ₂ i)
    (ψ : metricTripodGraph ℓ₁ ≃ᵢ metricTripodGraph ℓ₂)
    (h0 : ψ ⟨0, zero_mem_metricTripodGraph (fun i ↦ (h₁ i).le)⟩ =
      ⟨0, zero_mem_metricTripodGraph (fun i ↦ (h₂ i).le)⟩) :
    ∃ σ : Equiv.Perm (Fin 3), (∀ i, ℓ₁ i = ℓ₂ (σ i)) ∧
      ∀ i, ∀ t (ht : t ∈ Set.Icc 0 (ℓ₁ i)),
        (ψ ⟨(t : ℂ) * tripodLegVec i,
          mem_metricTripodGraph_iff.mpr ⟨i, t, ht, rfl⟩⟩).1 = (t : ℂ) * tripodLegVec (σ i) := by
  have hnorm_eq : ∀ x : metricTripodGraph ℓ₁, ‖(ψ x).1‖ = ‖x.1‖ := fun x ↦ by
    have hd := ψ.dist_eq x ⟨0, zero_mem_metricTripodGraph (fun i ↦ (h₁ i).le)⟩
    rwa [h0, Subtype.dist_eq, Subtype.dist_eq, dist_zero_right, dist_zero_right] at hd
  have hpt : ∀ i : Fin 3, ∀ t (ht : t ∈ Set.Ioc 0 (ℓ₁ i)), ∃! j : Fin 3, t ≤ ℓ₂ j ∧
      (ψ ⟨(t : ℂ) * tripodLegVec i, mem_metricTripodGraph_iff.mpr ⟨i, t, ⟨ht.1.le, ht.2⟩, rfl⟩⟩).1 =
        (t : ℂ) * tripodLegVec j := fun i t ht ↦ by
    let x : metricTripodGraph ℓ₁ :=
      ⟨(t : ℂ) * tripodLegVec i, mem_metricTripodGraph_iff.mpr ⟨i, t, ⟨ht.1.le, ht.2⟩, rfl⟩⟩
    obtain ⟨j, s, hs, hy⟩ := mem_metricTripodGraph_iff.mp (ψ x).2
    have hnorm := hnorm_eq x
    rw [hy, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1, norm_tripodLegVec, mul_one,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le, norm_tripodLegVec, mul_one] at hnorm
    subst hnorm
    exact ⟨j, ⟨hs.2, hy⟩, fun j' ⟨_, hy'⟩ ↦ ((smul_tripodLegVec_eq_iff ht.1.le ht.1.le).mp
      (hy'.symm.trans hy)).2.resolve_left ht.1.ne'⟩
  have hsame : ∀ i : Fin 3, ∀ t₁ (ht₁ : t₁ ∈ Set.Ioc 0 (ℓ₁ i)) t₂ (ht₂ : t₂ ∈ Set.Ioc 0 (ℓ₁ i))
      j₁ j₂, (ψ ⟨(t₁ : ℂ) * tripodLegVec i,
          mem_metricTripodGraph_iff.mpr ⟨i, t₁, ⟨ht₁.1.le, ht₁.2⟩, rfl⟩⟩).1 =
          (t₁ : ℂ) * tripodLegVec j₁ →
        (ψ ⟨(t₂ : ℂ) * tripodLegVec i,
          mem_metricTripodGraph_iff.mpr ⟨i, t₂, ⟨ht₂.1.le, ht₂.2⟩, rfl⟩⟩).1 =
          (t₂ : ℂ) * tripodLegVec j₂ → j₁ = j₂ := fun i t₁ ht₁ t₂ ht₂ j₁ j₂ hy₁ hy₂ ↦ by
    by_contra hj
    have hd := congrArg (· ^ 2) (ψ.dist_eq
      ⟨(t₁ : ℂ) * tripodLegVec i, mem_metricTripodGraph_iff.mpr ⟨i, t₁, ⟨ht₁.1.le, ht₁.2⟩, rfl⟩⟩
      ⟨(t₂ : ℂ) * tripodLegVec i, mem_metricTripodGraph_iff.mpr ⟨i, t₂, ⟨ht₂.1.le, ht₂.2⟩, rfl⟩⟩)
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm, hy₁, hy₂,
      ← Complex.real_smul, ← Complex.real_smul, norm_sub_sq_real, norm_smul,
      Real.norm_of_nonneg ht₁.1.le, norm_smul, Real.norm_of_nonneg ht₂.1.le, norm_tripodLegVec,
      norm_tripodLegVec, mul_one, mul_one, real_inner_smul_left, real_inner_smul_right,
      inner_tripodLegVec_eq_neg_half hj, ← sub_mul, ← Complex.ofReal_sub, norm_mul,
      Complex.norm_real, norm_tripodLegVec, mul_one, Real.norm_eq_abs, sq_abs] at hd
    nlinarith [ht₁.1, ht₂.1]
  let σ₀ : Fin 3 → Fin 3 := fun i ↦ Classical.choose (hpt i (ℓ₁ i) ⟨h₁ i, le_rfl⟩).exists
  have hσ₀_spec : ∀ i, ℓ₁ i ≤ ℓ₂ (σ₀ i) ∧
      (ψ ⟨(ℓ₁ i : ℂ) * tripodLegVec i,
        mem_metricTripodGraph_iff.mpr ⟨i, ℓ₁ i, ⟨(h₁ i).le, le_rfl⟩, rfl⟩⟩).1 =
        (ℓ₁ i : ℂ) * tripodLegVec (σ₀ i) :=
    fun i ↦ Classical.choose_spec (hpt i (ℓ₁ i) ⟨h₁ i, le_rfl⟩).exists
  have hσ_map : ∀ i, ∀ t (ht : t ∈ Set.Icc 0 (ℓ₁ i)),
      (ψ ⟨(t : ℂ) * tripodLegVec i,
        mem_metricTripodGraph_iff.mpr ⟨i, t, ht, rfl⟩⟩).1 = (t : ℂ) * tripodLegVec (σ₀ i) := by
    intro i t ht
    rcases eq_or_lt_of_le ht.1 with rfl | htpos
    · rw [show (⟨((0 : ℝ) : ℂ) * tripodLegVec i,
          mem_metricTripodGraph_iff.mpr ⟨i, 0, ⟨le_rfl, ht.2⟩, rfl⟩⟩ :
          metricTripodGraph ℓ₁) = ⟨0, zero_mem_metricTripodGraph (fun k ↦ (h₁ k).le)⟩ by ext; simp,
        h0]; simp
    · obtain ⟨j, ⟨_, hy⟩, _⟩ := hpt i t ⟨htpos, ht.2⟩
      rwa [hsame i t ⟨htpos, ht.2⟩ (ℓ₁ i) ⟨h₁ i, le_rfl⟩ j (σ₀ i) hy (hσ₀_spec i).2] at hy
  have h0_symm : ψ.symm ⟨0, zero_mem_metricTripodGraph (fun i ↦ (h₂ i).le)⟩ =
      ⟨0, zero_mem_metricTripodGraph (fun i ↦ (h₁ i).le)⟩ := ψ.symm_apply_eq.mpr h0.symm
  have hσ_inj : Function.Injective σ₀ := fun i₁ i₂ heq ↦ by
    let t := min (ℓ₁ i₁) (ℓ₁ i₂); have ht_pos : 0 < t := lt_min (h₁ i₁) (h₁ i₂)
    have hψeq : ψ ⟨(t : ℂ) * tripodLegVec i₁,
          mem_metricTripodGraph_iff.mpr ⟨i₁, t, ⟨ht_pos.le, min_le_left _ _⟩, rfl⟩⟩ =
        ψ ⟨(t : ℂ) * tripodLegVec i₂,
          mem_metricTripodGraph_iff.mpr ⟨i₂, t, ⟨ht_pos.le, min_le_right _ _⟩, rfl⟩⟩ := by
      ext; rw [hσ_map i₁ t ⟨ht_pos.le, min_le_left _ _⟩,
        hσ_map i₂ t ⟨ht_pos.le, min_le_right _ _⟩, heq]
    exact ((smul_tripodLegVec_eq_iff ht_pos.le ht_pos.le).mp
      (congrArg Subtype.val (ψ.injective hψeq))).2.resolve_left ht_pos.ne'
  let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective σ₀ (Finite.injective_iff_bijective.mp hσ_inj)
  refine ⟨σ, fun i ↦ le_antisymm (hσ₀_spec i).1 ?_, fun i t ht ↦ hσ_map i t ht⟩
  let j := σ i
  let y : metricTripodGraph ℓ₂ :=
    ⟨(ℓ₂ j : ℂ) * tripodLegVec j, mem_metricTripodGraph_iff.mpr ⟨j, ℓ₂ j, ⟨(h₂ j).le, le_rfl⟩, rfl⟩⟩
  obtain ⟨τ, s, hs, hsy⟩ := mem_metricTripodGraph_iff.mp (ψ.symm y).2
  have hn : ‖(ψ.symm y).1‖ = ‖y.1‖ := by
    have hd := ψ.symm.dist_eq y ⟨0, zero_mem_metricTripodGraph (fun i ↦ (h₂ i).le)⟩
    rwa [h0_symm, Subtype.dist_eq, Subtype.dist_eq, dist_zero_right, dist_zero_right] at hd
  rw [hsy, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1, norm_tripodLegVec, mul_one,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (h₂ j).le, norm_tripodLegVec, mul_one] at hn
  subst hn
  have hψ_symm : ψ ⟨(ℓ₂ j : ℂ) * tripodLegVec τ,
      mem_metricTripodGraph_iff.mpr ⟨τ, ℓ₂ j, hs, rfl⟩⟩ = y := by
    rw [← ψ.apply_symm_apply y]; congr 1; ext; exact hsy.symm
  have heq_j : (ℓ₂ j : ℂ) * tripodLegVec (σ₀ τ) = (ℓ₂ j : ℂ) * tripodLegVec j := by
    rw [← hσ_map τ (ℓ₂ j) hs]; exact congrArg Subtype.val hψ_symm
  have hτi : τ = i := hσ_inj (((smul_tripodLegVec_eq_iff (h₂ j).le (h₂ j).le).mp
    heq_j).2.resolve_left (h₂ j).ne')
  simpa [j, hτi] using hs.2

private lemma lift_Icc_of_isometry {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ]
    {r₀ : ℝ} (hsyst : ∀ v ∈ Λ, v ≠ 0 → r₀ ≤ ‖v‖)
    {a b : ℝ} (hab : a < b) (hba : b - a < r₀ / 4) {f : ℝ → FlatTorus Λ}
    (hf : ∀ s₁ ∈ Set.Icc a b, ∀ s₂ ∈ Set.Icc a b, dist (f s₁) (f s₂) = |s₁ - s₂|)
    {p₀ : ℂ} (hp₀ : torusMk Λ p₀ = f a) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ s ∈ Set.Icc a b, f s = torusMk Λ (p₀ + ((s - a : ℝ) : ℂ) * u) := by
  have hg_ex : ∀ s ∈ Set.Icc a b, ∃! z : ℂ, dist z p₀ < r₀ / 4 ∧ torusMk Λ z = f s := fun s hs ↦ by
    obtain ⟨z, hz, hzf⟩ := (image_ball_torusMk Λ p₀ (r₀ / 4)).symm ▸ (by
      rw [Metric.mem_ball, hp₀, hf s hs a ⟨le_rfl, hab.le⟩, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      linarith [hs.2] : f s ∈ Metric.ball (torusMk Λ p₀) (r₀ / 4))
    exact ⟨z, ⟨hz, hzf⟩, fun z' ⟨hz', hzf'⟩ ↦ injOn_torusMk_ball hsyst p₀
      (Metric.ball_subset_ball (by linarith) hz') (Metric.ball_subset_ball (by linarith) hz)
      (hzf'.trans hzf.symm)⟩
  let g : ℝ → ℂ := fun s ↦ if hs : s ∈ Set.Icc a b then Classical.choose (hg_ex s hs).exists else 0
  have hg_spec : ∀ s (hs : s ∈ Set.Icc a b), dist (g s) p₀ < r₀ / 4 ∧ torusMk Λ (g s) = f s :=
    fun s hs ↦ by dsimp only [g]; rw [dite_eq_left_of_eq_true (eq_true hs)]
                  exact Classical.choose_spec (hg_ex s hs).exists
  have hg_a : g a = p₀ := (hg_ex a ⟨le_rfl, hab.le⟩).unique (hg_spec a ⟨le_rfl, hab.le⟩)
    ⟨Metric.mem_ball_self (by linarith [sub_pos.mpr hab]), hp₀⟩
  have hg_isom : ∀ s₁ ∈ Set.Icc a b, ∀ s₂ ∈ Set.Icc a b, dist (g s₁) (g s₂) = |s₁ - s₂| :=
    fun s₁ hs₁ s₂ hs₂ ↦ by
      have hd := (isometryOn_torusMk_ball hsyst p₀).dist_eq
        ⟨g s₁, (hg_spec s₁ hs₁).1⟩ ⟨g s₂, (hg_spec s₂ hs₂).1⟩
      rw [Set.domRestrict_apply, Set.domRestrict_apply, Subtype.dist_eq] at hd
      change dist (torusMk Λ (g s₁)) (torusMk Λ (g s₂)) = dist (g s₁) (g s₂) at hd
      rw [(hg_spec s₁ hs₁).2, (hg_spec s₂ hs₂).2] at hd; exact hd.symm.trans (hf s₁ hs₁ s₂ hs₂)
  let u : ℂ := ((b - a)⁻¹ : ℂ) * (g b - g a); have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_mul, ← Complex.ofReal_sub, ← Complex.ofReal_inv, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hba_pos.le), ← dist_eq_norm,
      hg_isom b ⟨hab.le, le_rfl⟩ a ⟨le_rfl, hab.le⟩, abs_of_pos hba_pos,
      inv_mul_cancel₀ hba_pos.ne']
  refine ⟨u, hu_norm, fun s hs ↦ ?_⟩
  have hgs : ‖g s - g a‖ = s - a := by
    rw [← dist_eq_norm, hg_isom s hs a ⟨le_rfl, hab.le⟩, abs_of_nonneg (sub_nonneg.mpr hs.1)]
  have hgb : ‖g b - g a‖ = b - a := by
    rw [← dist_eq_norm, hg_isom b ⟨hab.le, le_rfl⟩ a ⟨le_rfl, hab.le⟩, abs_of_pos hba_pos]
  have hgsb : ‖g s - g b‖ = |s - b| := by rw [← dist_eq_norm, hg_isom s hs b ⟨hab.le, le_rfl⟩]
  have hin : ⟪g s - g a, g b - g a⟫ = (s - a) * (b - a) := by
    have hp := norm_sub_sq_real (g s - g a) (g b - g a)
    rw [show (g s - g a) - (g b - g a) = g s - g b by ring, hgs, hgb, hgsb, sq_abs] at hp; linarith
  have hinu : ⟪g s - g a, u⟫ = s - a := by
    rw [show u = (b - a)⁻¹ • (g b - g a) by simp only [u, Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_sub], real_inner_smul_right, hin]; field_simp [hba_pos.ne']
  have hsq : ‖(g s - g a) - ((s - a : ℝ) : ℂ) * u‖ ^ 2 = 0 := by
    rw [← Complex.real_smul, norm_sub_sq_real, norm_smul,
      Real.norm_of_nonneg (sub_nonneg.mpr hs.1), hu_norm, mul_one, real_inner_smul_right,
      hgs, hinu]; ring
  rw [← (hg_spec s hs).2,
    eq_add_of_sub_eq' (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))), hg_a]

/-- Lifting and rigidity for immersed tripods: every `ImmersedTripod Λ` over a discrete lattice
lifts along `torusMk Λ` to a planar Euclidean affine isometry `Φ : ℂ ≃ᵢ ℂ` of the form
`z ↦ p₀ + u * z` or `z ↦ p₀ + u * starRingEnd ℂ z` (`‖u‖ = 1`) mapping endpoints into `Λ`. -/
theorem exists_lift_immersedTripod {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ]
    (t : ImmersedTripod Λ) :
    ∃ (Φ : ℂ ≃ᵢ ℂ) (p₀ u : ℂ), ‖u‖ = 1 ∧
      ((∀ z, Φ z = p₀ + u * z) ∨ (∀ z, Φ z = p₀ + u * starRingEnd ℂ z)) ∧
      (∀ x : metricTripodGraph t.lengths, t.immersion x = torusMk Λ (Φ x.1)) ∧
      (∀ i : Fin 3, Φ (metricTripodEndpoint t.lengths i) ∈ Λ) := by
  obtain ⟨r₀, hr₀, hsyst⟩ := ZLattice.exists_pos_forall_mem_ne_zero_le_norm Λ
  let x₀ : metricTripodGraph t.lengths :=
    ⟨0, zero_mem_metricTripodGraph (fun i ↦ (t.lengths_pos i).le)⟩
  obtain ⟨p₀, hp₀⟩ := torusMk_surjective Λ (t.immersion x₀)
  obtain ⟨r₁, hr₁, hisom0⟩ := t.isLocalIsometry x₀
  have hleg : ∀ i : Fin 3, ∃ u : ℂ, ‖u‖ = 1 ∧
      ∀ s (hs : s ∈ Set.Icc 0 (t.lengths i)),
        t.immersion ⟨(s : ℂ) * tripodLegVec i,
          mem_metricTripodGraph_iff.mpr ⟨i, s, hs, rfl⟩⟩ = torusMk Λ (p₀ + (s : ℂ) * u) := by
    intro i; let L := t.lengths i; have hL : 0 < L := t.lengths_pos i
    let γ : Set.Icc 0 L → metricTripodGraph t.lengths := fun s ↦
      ⟨(s.1 : ℂ) * tripodLegVec i, mem_metricTripodGraph_iff.mpr ⟨i, s.1, s.2, rfl⟩⟩
    let f : ℝ → FlatTorus Λ := fun s ↦ if hs : s ∈ Set.Icc 0 L then t.immersion (γ ⟨s, hs⟩) else 0
    have hγ : Isometry γ := Isometry.of_dist_eq fun s₁ s₂ ↦ by
      rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, ← sub_mul, ← Complex.ofReal_sub,
        norm_mul, Complex.norm_real, norm_tripodLegVec, mul_one, Real.norm_eq_abs, Real.dist_eq]
    have hloc : ∀ c ∈ Set.Icc 0 L, ∃ δ > 0, δ ≤ r₀ / 16 ∧
        ∀ s₁ ∈ Set.Icc (max 0 (c - δ)) (min L (c + δ)),
          ∀ s₂ ∈ Set.Icc (max 0 (c - δ)) (min L (c + δ)), dist (f s₁) (f s₂) = |s₁ - s₂| := by
      intro c hc; obtain ⟨r, hr, hisom⟩ := t.isLocalIsometry (γ ⟨c, hc⟩)
      refine ⟨min (r / 2) (r₀ / 16), lt_min (half_pos hr) (by positivity), min_le_right _ _,
        fun s₁ hs₁ s₂ hs₂ ↦ ?_⟩
      have h1 : s₁ ∈ Set.Icc 0 L := ⟨(le_max_left _ _).trans hs₁.1, hs₁.2.trans (min_le_left _ _)⟩
      have h2 : s₂ ∈ Set.Icc 0 L := ⟨(le_max_left _ _).trans hs₂.1, hs₂.2.trans (min_le_left _ _)⟩
      have hball : ∀ s ∈ Set.Icc (max 0 (c - min (r / 2) (r₀ / 16)))
          (min L (c + min (r / 2) (r₀ / 16))), ∀ hsL : s ∈ Set.Icc 0 L,
          γ ⟨s, hsL⟩ ∈ Metric.ball (γ ⟨c, hc⟩) r := fun s hs _ ↦ by
        rw [Metric.mem_ball, hγ.dist_eq, Subtype.dist_eq, Real.dist_eq, abs_lt]
        have := (le_max_right 0 (c - min (r / 2) (r₀ / 16))).trans hs.1
        have := hs.2.trans (min_le_right L (c + min (r / 2) (r₀ / 16)))
        have := min_le_left (r / 2) (r₀ / 16); constructor <;> linarith
      have hd := hisom.dist_eq ⟨γ ⟨s₁, h1⟩, hball s₁ hs₁ h1⟩ ⟨γ ⟨s₂, h2⟩, hball s₂ hs₂ h2⟩
      rw [Set.domRestrict_apply, Set.domRestrict_apply, Subtype.dist_eq] at hd
      change dist (t.immersion (γ ⟨s₁, h1⟩)) (t.immersion (γ ⟨s₂, h2⟩)) =
        dist (γ ⟨s₁, h1⟩) (γ ⟨s₂, h2⟩) at hd
      rw [hγ.dist_eq, Subtype.dist_eq, Real.dist_eq] at hd
      dsimp only [f]
      rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)]; exact hd
    have h0L : (0 : ℝ) ∈ Set.Icc 0 L := ⟨le_rfl, hL.le⟩
    have hp₀_eq : torusMk Λ p₀ = f 0 := by
      have heq0 : γ ⟨0, h0L⟩ = x₀ := by ext; simp [γ, x₀]
      dsimp only [f]; rw [dite_eq_left_of_eq_true (eq_true h0L), heq0, hp₀]
    let S : Set ℝ := { b ∈ Set.Icc 0 L |
      ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ s ∈ Set.Icc 0 b, f s = torusMk Λ (p₀ + (s : ℂ) * u) }
    have h0S : (0 : ℝ) ∈ S := ⟨h0L, 1, by simp, fun s hs ↦ by
      rw [le_antisymm hs.2 hs.1, ← hp₀_eq]; simp⟩
    have hS_bdd : BddAbove S := ⟨L, fun _ hb ↦ hb.1.2⟩; let B := sSup S
    have hB0 : 0 ≤ B := le_csSup hS_bdd h0S; have hBL : B ≤ L := csSup_le ⟨0, h0S⟩ fun _ hb ↦ hb.1.2
    obtain ⟨δ, hδ_pos, hδ_le, hisoB⟩ := hloc B ⟨hB0, hBL⟩
    have hB_pos : 0 < B := by
      by_contra hle; have hB0_eq : B = 0 := le_antisymm (not_lt.mp hle) hB0
      let c := min L δ; have hc_pos : 0 < c := lt_min hL hδ_pos
      rw [show max 0 (B - δ) = 0 by rw [hB0_eq]; exact max_eq_left (by linarith),
        show min L (B + δ) = c by rw [hB0_eq, zero_add]] at hisoB
      obtain ⟨u, hu_norm, hu_eq⟩ := lift_Icc_of_isometry hsyst hc_pos
        (by linarith [min_le_right L δ]) hisoB hp₀_eq
      linarith [le_csSup hS_bdd ⟨⟨hc_pos.le, min_le_left _ _⟩, u, hu_norm, fun s hs ↦ by
        simpa [sub_zero] using hu_eq s hs⟩]
    obtain ⟨b, hbS, hb_gt⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩
      (show max (B / 2) (B - δ / 2) < B from max_lt (half_lt_self hB_pos) (by linarith))
    have hb_pos : 0 < b := lt_of_le_of_lt (le_max_left _ _) hb_gt |>.trans_le' (by positivity)
    have hbB : b ≤ B := le_csSup hS_bdd hbS; obtain ⟨hbL, u₁, hu₁_norm, hu₁_eq⟩ := hbS
    let a := max 0 (B - δ); let c := min L (B + δ)
    have hab : a < b :=
      max_lt hb_pos (lt_of_le_of_lt (by linarith) ((le_max_right _ _).trans_lt hb_gt))
    have hac : a < c := lt_min (hab.trans_le hbL.2) (lt_trans hab (hbB.trans_lt (by linarith)))
    have hca : c - a < r₀ / 4 := by
      have := min_le_right L (B + δ); have := le_max_right 0 (B - δ); linarith [hr₀]
    obtain ⟨u₂, hu₂_norm, hu₂_eq⟩ := lift_Icc_of_isometry hsyst hac hca hisoB
      (hu₁_eq a ⟨le_max_left _ _, hab.le⟩).symm
    have hu_eq : u₂ = u₁ := by
      let m := (a + b) / 2; have ham : a < m := by dsimp [m]; linarith
      have hmb : m < b := by dsimp [m]; linarith
      have h_tor : torusMk Λ ((p₀ + (a : ℂ) * u₁) + ((m - a : ℝ) : ℂ) * u₂) =
          torusMk Λ (p₀ + (m : ℂ) * u₁) :=
        (hu₂_eq m ⟨ham.le, hmb.le.trans (hbB.trans (le_min hBL (by linarith)))⟩).symm.trans
          (hu₁_eq m ⟨(le_max_left _ _).trans ham.le, hmb.le⟩)
      have h_ball : (p₀ + (a : ℂ) * u₁) + ((m - a : ℝ) : ℂ) * u₂ ∈
          Metric.ball (p₀ + (m : ℂ) * u₁) (r₀ / 2) := by
        rw [Metric.mem_ball, dist_eq_norm, show ((p₀ + (a : ℂ) * u₁) + ((m - a : ℝ) : ℂ) * u₂) -
            (p₀ + (m : ℂ) * u₁) = ((m - a : ℝ) : ℂ) * (u₂ - u₁) by push_cast; ring,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ham.le)]
        have hma : m - a ≤ δ / 2 := by have := le_max_right 0 (B - δ); dsimp [m]; linarith
        have hn : ‖u₂ - u₁‖ ≤ 2 := (norm_sub_le u₂ u₁).trans (by rw [hu₂_norm, hu₁_norm]; norm_num)
        nlinarith
      have hpt := injOn_torusMk_ball hsyst (p₀ + (m : ℂ) * u₁) h_ball
        (Metric.mem_ball_self (by positivity)) h_tor
      have h0 : ((m - a : ℝ) : ℂ) * (u₂ - u₁) = 0 := by
        have hpt' := congrArg (· - (p₀ + (m : ℂ) * u₁)) hpt
        rw [sub_self] at hpt'; push_cast at hpt' ⊢; linear_combination hpt'
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left
        (Complex.ofReal_ne_zero.mpr (sub_pos.mpr ham).ne'))
    subst hu_eq
    have hcS : c ∈ S := ⟨⟨(le_max_left 0 (B - δ)).trans hac.le, min_le_left _ _⟩, u₂, hu₂_norm,
      fun s hs ↦ by
        rcases le_or_gt s b with hsb | hbs
        · exact hu₁_eq s ⟨hs.1, hsb⟩
        · rw [hu₂_eq s ⟨(hab.trans hbs).le, hs.2⟩]; congr 1; push_cast; ring⟩
    have hBL_eq : B = L := le_antisymm hBL <| by
      by_contra hlt
      linarith [le_csSup hS_bdd hcS, lt_min (not_le.mp hlt) (by linarith : B < B + δ)]
    rw [show c = L from min_eq_left (by linarith)] at hcS; obtain ⟨_, u, hu_norm, hu_eq⟩ := hcS
    refine ⟨u, hu_norm, fun s hs ↦ ?_⟩
    have := hu_eq s hs; dsimp only [f] at this; rwa [dite_eq_left_of_eq_true (eq_true hs)] at this
  choose u hu_norm hu_lift using hleg
  have hu_inner : ∀ i j : Fin 3, i ≠ j → ⟪u i, u j⟫ = -(1 / 2) := fun i j hij ↦ by
    let Lmin := min (t.lengths 0) (min (t.lengths 1) (t.lengths 2))
    have hLmin : 0 < Lmin := lt_min (t.lengths_pos 0) (lt_min (t.lengths_pos 1) (t.lengths_pos 2))
    let s : ℝ := min (Lmin / 2) (min (r₁ / 2) (r₀ / 8))
    have hs : 0 < s := lt_min (half_pos hLmin) (lt_min (half_pos hr₁) (by positivity))
    have hs_len : ∀ k, s ≤ t.lengths k := fun k ↦ by
      have : Lmin ≤ t.lengths k := by fin_cases k <;> simp [Lmin]
      linarith [min_le_left (Lmin / 2) (min (r₁ / 2) (r₀ / 8))]
    have hs_r1 : s < r₁ :=
      (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr₁))
    have hs_r0 : s < r₀ / 4 :=
      (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith))
    have h_imm : dist (t.immersion ⟨(s : ℂ) * tripodLegVec i,
          mem_metricTripodGraph_iff.mpr ⟨i, s, ⟨hs.le, hs_len i⟩, rfl⟩⟩)
        (t.immersion ⟨(s : ℂ) * tripodLegVec j,
          mem_metricTripodGraph_iff.mpr ⟨j, s, ⟨hs.le, hs_len j⟩, rfl⟩⟩) =
        dist ((s : ℂ) * tripodLegVec i) ((s : ℂ) * tripodLegVec j) := hisom0.dist_eq
      ⟨⟨(s : ℂ) * tripodLegVec i, mem_metricTripodGraph_iff.mpr ⟨i, s, ⟨hs.le, hs_len i⟩, rfl⟩⟩,
        by rw [Metric.mem_ball, Subtype.dist_eq, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hs.le, norm_tripodLegVec, mul_one]; exact hs_r1⟩
      ⟨⟨(s : ℂ) * tripodLegVec j, mem_metricTripodGraph_iff.mpr ⟨j, s, ⟨hs.le, hs_len j⟩, rfl⟩⟩,
        by rw [Metric.mem_ball, Subtype.dist_eq, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hs.le, norm_tripodLegVec, mul_one]; exact hs_r1⟩
    have h_tor : dist (torusMk Λ (p₀ + (s : ℂ) * u i)) (torusMk Λ (p₀ + (s : ℂ) * u j)) =
        dist (p₀ + (s : ℂ) * u i) (p₀ + (s : ℂ) * u j) :=
      (isometryOn_torusMk_ball hsyst p₀).dist_eq
        ⟨p₀ + (s : ℂ) * u i, by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg hs.le, hu_norm i, mul_one]; exact hs_r0⟩
        ⟨p₀ + (s : ℂ) * u j, by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg hs.le, hu_norm j, mul_one]; exact hs_r0⟩
    rw [← hu_lift i s ⟨hs.le, hs_len i⟩, ← hu_lift j s ⟨hs.le, hs_len j⟩] at h_tor
    have hdist_eq := h_imm.symm.trans h_tor
    rw [dist_eq_norm, dist_eq_norm,
      show (p₀ + (s : ℂ) * u i) - (p₀ + (s : ℂ) * u j) = (s : ℂ) * (u i - u j) by ring,
      show (s : ℂ) * tripodLegVec i - (s : ℂ) * tripodLegVec j =
        (s : ℂ) * (tripodLegVec i - tripodLegVec j) by ring,
      norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le] at hdist_eq
    have hsq := congrArg (· ^ 2) (mul_left_cancel₀ hs.ne' hdist_eq)
    rw [norm_sub_sq_real, norm_sub_sq_real, hu_norm i, hu_norm j, norm_tripodLegVec,
      norm_tripodLegVec, inner_tripodLegVec_eq_neg_half hij] at hsq; linarith
  obtain ⟨Ψ, hΨ_form, hΨ_leg⟩ := exists_linearIsometry_tripodLegVec hu_norm hu_inner
  let Φ : ℂ ≃ᵢ ℂ := Ψ.toIsometryEquiv.trans (IsometryEquiv.addLeft p₀)
  refine ⟨Φ, p₀, u 0, hu_norm 0,
    hΨ_form.imp (fun h z ↦ by simp [Φ, h z]) (fun h z ↦ by simp [Φ, h z]), fun x ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨i, s, hs, hx⟩ := mem_metricTripodGraph_iff.mp x.2
    have hΨ_mul : Ψ ((s : ℂ) * tripodLegVec i) = (s : ℂ) * u i := by
      rw [← Complex.real_smul, map_smul, hΨ_leg i, Complex.real_smul]
    rw [show x = ⟨(s : ℂ) * tripodLegVec i, mem_metricTripodGraph_iff.mpr ⟨i, s, hs, rfl⟩⟩ from
        Subtype.ext hx, hu_lift i s hs]; simp [Φ, hΨ_mul]
  · rw [← torusMk_eq_zero_iff]
    have hΨ_mul : Ψ (metricTripodEndpoint t.lengths i) = (t.lengths i : ℂ) * u i := by
      rw [metricTripodEndpoint_def, ← Complex.real_smul, map_smul, hΨ_leg i, Complex.real_smul]
    rw [show torusMk Λ (Φ (metricTripodEndpoint t.lengths i)) =
        torusMk Λ (p₀ + (t.lengths i : ℂ) * u i) by simp [Φ, hΨ_mul],
      ← hu_lift i (t.lengths i) ⟨(t.lengths_pos i).le, le_rfl⟩]; exact t.endpoints_map_zero i

/-- Uniqueness (rigidity) of planar lifts of an immersed tripod up to lattice translation. -/
theorem lift_immersedTripod_unique {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ]
    {t : ImmersedTripod Λ} {Φ₁ Φ₂ : ℂ ≃ᵢ ℂ}
    (h₁ : ∀ x : metricTripodGraph t.lengths, t.immersion x = torusMk Λ (Φ₁ x.1))
    (h₂ : ∀ x : metricTripodGraph t.lengths, t.immersion x = torusMk Λ (Φ₂ x.1)) :
    ∃ v ∈ Λ, ∀ z : ℂ, Φ₂ z = Φ₁ z + v := by
  let g : ℂ → ℂ := fun z ↦ Φ₂ z - Φ₁ z
  have hg_mem : ∀ x ∈ metricTripodGraph t.lengths, g x ∈ Λ := fun x hx ↦ by
    rw [← torusMk_eq_zero_iff, map_sub, sub_eq_zero]; exact (h₂ ⟨x, hx⟩).symm.trans (h₁ ⟨x, hx⟩)
  have hx₀ : (0 : ℂ) ∈ metricTripodGraph t.lengths :=
    zero_mem_metricTripodGraph (fun i ↦ (t.lengths_pos i).le)
  have hconst : ∀ x ∈ metricTripodGraph t.lengths, g x = g 0 := fun x hx ↦
    (metricTripodGraph_isConnected (fun i ↦ (t.lengths_pos i).le)).isPreconnected.constant_of_mapsTo
      (SetLike.isDiscrete_iff_discreteTopology.mpr inferInstance)
      (Φ₂.continuous.sub Φ₁.continuous).continuousOn hg_mem hx hx₀
  refine ⟨g 0, hg_mem 0 hx₀, fun z ↦ ?_⟩
  let A₁ := Φ₁.toRealAffineIsometryEquiv; let A₂ := Φ₂.toRealAffineIsometryEquiv
  let L : ℂ →ₗ[ℝ] ℂ := A₂.linearIsometryEquiv.toLinearEquiv.toLinearMap -
    A₁.linearIsometryEquiv.toLinearEquiv.toLinearMap
  have hL_eval : ∀ w, L w = (Φ₂ w - Φ₂ 0) - (Φ₁ w - Φ₁ 0) := fun w ↦ by
    have h2 : A₂.linearIsometryEquiv w = Φ₂ w - Φ₂ 0 := by
      simpa [A₂, vsub_eq_sub] using A₂.map_vsub w 0
    have h1 : A₁.linearIsometryEquiv w = Φ₁ w - Φ₁ 0 := by
      simpa [A₁, vsub_eq_sub] using A₁.map_vsub w 0
    change (A₂.linearIsometryEquiv w : ℂ) - A₁.linearIsometryEquiv w = _; rw [h1, h2]
  have hL_zero : ∀ w ∈ metricTripodGraph t.lengths, L w = 0 := fun w hw ↦ by
    rw [hL_eval]; linear_combination hconst w hw
  have hL0 : L 1 = 0 := by
    have hLℓ := hL_zero _ (metricTripodEndpoint_mem_metricTripodGraph (t.lengths_pos 0).le)
    rw [metricTripodEndpoint_def, tripodLegVec_zero, mul_one,
      show ((t.lengths 0 : ℝ) : ℂ) = t.lengths 0 • (1 : ℂ) by simp, map_smul] at hLℓ
    exact (smul_eq_zero.mp hLℓ).resolve_left (t.lengths_pos 0).ne'
  have hL1 : L (torricelliRoot ^ 2) = 0 := by
    have hLℓ := hL_zero _ (metricTripodEndpoint_mem_metricTripodGraph (t.lengths_pos 1).le)
    rw [metricTripodEndpoint_def, tripodLegVec_one, ← Complex.real_smul, map_smul] at hLℓ
    exact (smul_eq_zero.mp hLℓ).resolve_left (t.lengths_pos 1).ne'
  have hLI : L Complex.I = 0 := by
    rw [show Complex.I = (2 / √3 : ℝ) • (torricelliRoot ^ 2 + (1 / 2 : ℝ) • (1 : ℂ)) by
          rw [Complex.real_smul, Complex.real_smul, mul_one, torricelliRoot_sq]
          apply Complex.ext <;> simp,
      map_smul, map_add, map_smul, hL1, hL0, smul_zero, add_zero, smul_zero]
  have hLz : L z = 0 := by
    rw [show z = z.re • (1 : ℂ) + z.im • Complex.I by
        rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im],
      map_add, map_smul, map_smul, hL0, hLI, smul_zero, smul_zero, add_zero]
  rw [hL_eval] at hLz; dsimp [g]; linear_combination hLz

end RigidityAndLifting

section Invariants

private lemma perm_lengths_of_tripodEquiv {Λ : Submodule ℤ ℂ} {t₁ t₂ : ImmersedTripod Λ}
    (h : TripodEquiv t₁ t₂) : ∃ σ : Equiv.Perm (Fin 3), ∀ i, t₁.lengths i = t₂.lengths (σ i) := by
  obtain ⟨ψ, h0, _⟩ := h
  exact ⟨_, (perm_of_isometryEquiv_metricTripodGraph
    t₁.lengths_pos t₂.lengths_pos ψ h0).choose_spec.1⟩

/-- Total length `ℓ(⅄) = ℓ₀ + ℓ₁ + ℓ₂` of a geometric tripod on `FlatTorus Λ`. -/
noncomputable def length {Λ : Submodule ℤ ℂ} (⅄ : TorusTripod Λ) : ℝ :=
  Quotient.lift (fun t : ImmersedTripod Λ ↦ ∑ i : Fin 3, t.lengths i) (fun _ _ h ↦ by
    obtain ⟨σ, hlen⟩ := perm_lengths_of_tripodEquiv h; simp_rw [hlen]; exact Equiv.sum_comp σ _) ⅄

/-- Representative formula for `TorusTripod.length`. -/
@[simp] theorem length_mk {Λ : Submodule ℤ ℂ} (t : ImmersedTripod Λ) :
    length (Quotient.mk (tripodEquivSetoid Λ) t) = ∑ i : Fin 3, t.lengths i := by rfl

/-- Total length is strictly positive. -/
theorem length_pos {Λ : Submodule ℤ ℂ} (⅄ : TorusTripod Λ) : 0 < ⅄.length := by
  induction ⅄ using Quotient.inductionOn with | h t =>
  rw [length_mk]; exact Finset.sum_pos (fun i _ ↦ t.lengths_pos i) Finset.univ_nonempty

/-- The Fermat/tripod point `I(0) ∈ FlatTorus Λ` of a geometric tripod. -/
noncomputable def tripodPoint {Λ : Submodule ℤ ℂ} (⅄ : TorusTripod Λ) : FlatTorus Λ :=
  Quotient.lift (fun t : ImmersedTripod Λ ↦
    t.immersion ⟨0, zero_mem_metricTripodGraph (fun i ↦ (t.lengths_pos i).le)⟩)
    (fun _ _ h ↦ by obtain ⟨_, h0, himm⟩ := h; rw [← himm, h0]) ⅄

/-- Representative formula for `TorusTripod.tripodPoint`. -/
@[simp] theorem tripodPoint_mk {Λ : Submodule ℤ ℂ} (t : ImmersedTripod Λ) :
    tripodPoint (Quotient.mk (tripodEquivSetoid Λ) t) =
      t.immersion ⟨0, zero_mem_metricTripodGraph (fun i ↦ (t.lengths_pos i).le)⟩ := by rfl

/-- The image `Set.range I ⊆ FlatTorus Λ` of a geometric tripod. -/
def image {Λ : Submodule ℤ ℂ} (⅄ : TorusTripod Λ) : Set (FlatTorus Λ) :=
  Quotient.lift (fun t : ImmersedTripod Λ ↦ Set.range t.immersion) (fun t₁ t₂ h ↦ by
    obtain ⟨ψ, _, himm⟩ := h
    rw [show t₁.immersion = t₂.immersion ∘ ψ from funext fun x ↦ (himm x).symm,
      Set.range_comp, ψ.surjective.range_eq, Set.image_univ]) ⅄

/-- Representative formula for `TorusTripod.image`. -/
@[simp] theorem image_mk {Λ : Submodule ℤ ℂ} (t : ImmersedTripod Λ) :
    image (Quotient.mk (tripodEquivSetoid Λ) t) = Set.range t.immersion := by rfl

/-- The tripod point lies in the tripod image. -/
theorem tripodPoint_mem_image {Λ : Submodule ℤ ℂ} (⅄ : TorusTripod Λ) :
    ⅄.tripodPoint ∈ ⅄.image := by
  induction ⅄ using Quotient.inductionOn with | h t => exact ⟨_, rfl⟩

/-- `0 ∈ FlatTorus Λ` lies in the tripod image. -/
theorem zero_mem_image {Λ : Submodule ℤ ℂ} (⅄ : TorusTripod Λ) : (0 : FlatTorus Λ) ∈ ⅄.image := by
  induction ⅄ using Quotient.inductionOn with | h t => exact ⟨_, t.endpoints_map_zero 0⟩

/-- Shortest leg length of a geometric tripod. -/
noncomputable def minLegLength {Λ : Submodule ℤ ℂ} (⅄ : TorusTripod Λ) : ℝ :=
  Quotient.lift (fun t : ImmersedTripod Λ ↦ Finset.univ.inf' Finset.univ_nonempty t.lengths)
    (fun t₁ t₂ h ↦ by
      obtain ⟨σ, hlen⟩ := perm_lengths_of_tripodEquiv h
      exact le_antisymm
        (Finset.le_inf' _ _ fun j _ ↦ (Finset.inf'_le _ (Finset.mem_univ _)).trans_eq
          (by rw [hlen (σ.symm j), σ.apply_symm_apply]))
        (Finset.le_inf' _ _ fun i _ ↦ by
          rw [hlen i]; exact Finset.inf'_le _ (Finset.mem_univ (σ i)))) ⅄

/-- Representative formula for `TorusTripod.minLegLength`. -/
@[simp] theorem minLegLength_mk {Λ : Submodule ℤ ℂ} (t : ImmersedTripod Λ) :
    minLegLength (Quotient.mk (tripodEquivSetoid Λ) t) =
      Finset.univ.inf' Finset.univ_nonempty t.lengths := by rfl

/-- Shortest leg length is strictly positive. -/
theorem minLegLength_pos {Λ : Submodule ℤ ℂ} (⅄ : TorusTripod Λ) : 0 < ⅄.minLegLength := by
  induction ⅄ using Quotient.inductionOn with | h t =>
  exact (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ t.lengths_pos i

/-- Longest leg length of a geometric tripod. -/
noncomputable def maxLegLength {Λ : Submodule ℤ ℂ} (⅄ : TorusTripod Λ) : ℝ :=
  Quotient.lift (fun t : ImmersedTripod Λ ↦ Finset.univ.sup' Finset.univ_nonempty t.lengths)
    (fun t₁ t₂ h ↦ by
      obtain ⟨σ, hlen⟩ := perm_lengths_of_tripodEquiv h
      exact le_antisymm
        (Finset.sup'_le _ _ fun i _ ↦ by
          rw [hlen i]; exact Finset.le_sup' _ (Finset.mem_univ (σ i)))
        (Finset.sup'_le _ _ fun j _ ↦ by
          rw [← σ.apply_symm_apply j, ← hlen]; exact Finset.le_sup' _ (Finset.mem_univ _))) ⅄

/-- Representative formula for `TorusTripod.maxLegLength`. -/
@[simp] theorem maxLegLength_mk {Λ : Submodule ℤ ℂ} (t : ImmersedTripod Λ) :
    maxLegLength (Quotient.mk (tripodEquivSetoid Λ) t) =
      Finset.univ.sup' Finset.univ_nonempty t.lengths := by rfl

/-- Shortest leg length is at most longest leg length. -/
theorem minLegLength_le_maxLegLength {Λ : Submodule ℤ ℂ} (⅄ : TorusTripod Λ) :
    ⅄.minLegLength ≤ ⅄.maxLegLength := by
  induction ⅄ using Quotient.inductionOn with | h t =>
  exact (Finset.inf'_le t.lengths (Finset.mem_univ 0)).trans
    (Finset.le_sup' t.lengths (Finset.mem_univ 0))

/-- Longest leg length is strictly less than total length. -/
theorem maxLegLength_lt_length {Λ : Submodule ℤ ℂ} (⅄ : TorusTripod Λ) :
    ⅄.maxLegLength < ⅄.length := by
  induction ⅄ using Quotient.inductionOn with | h t =>
  rw [maxLegLength_mk, length_mk, Finset.sup'_lt_iff]; intro i _
  let j : Fin 3 := if i = 0 then 1 else 0
  exact Finset.single_lt_sum (by fin_cases i <;> decide : j ≠ i) (Finset.mem_univ i)
    (Finset.mem_univ j) (t.lengths_pos j) (fun k _ _ ↦ (t.lengths_pos k).le)

end Invariants

end TorusTripod

end Papers.arxiv_2111_01891
