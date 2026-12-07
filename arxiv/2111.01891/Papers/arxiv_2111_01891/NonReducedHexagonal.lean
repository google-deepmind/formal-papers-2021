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

public import Papers.arxiv_2111_01891.EisensteinTripods
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import Papers.arxiv_2111_01891.MainCounting

/-!
# Quartic Growth of Non-Reduced Tripods on the Eisenstein Lattice

This module proves quartic lower bounds for non-reduced and non-reduced primitive tripods on the
Eisenstein lattice `ℤ + ℤ ζ₆` and its unit-covolume rescaling under standard Lean axioms. Building
on `Papers.arxiv_2111_01891.EisensteinTripods`, it uses 4D Gauss–Dirichlet and Hardy–Wright
asymptotics together with inclusion-exclusion on `2`- and `3`-multiples to obtain `R ^ 4` growth.

## Source correspondence

Formalizes `\label{theorem:MaximalReduced}`, Corollary 6.1 (lines 1276–1282), and the second half
of `\label{sec:NonRedTripods}` (`arXiv:2111.01891v1`).
-/

public section
open scoped EuclideanGeometry RealInnerProductSpace Real ComplexConjugate Topology Pointwise
namespace Papers.arxiv_2111_01891
namespace TorusTripod
open EuclideanGeometry MeasureTheory Filter

private local instance instIsAddHaarMeasureVolumeComplexProd :
    Measure.IsAddHaarMeasure (volume : Measure (ℂ × ℂ)) :=
  Measure.prod.instIsAddHaarMeasure volume volume

section QuarticLowerBounds
private lemma volume_real_omegaHalf_eq :
    volume.real omegaHalf = (1 / 4) * volume.real omegaStrict := by
  have hvol : volume omegaHalf = ENNReal.ofReal (1 / 4) * volume omegaStrict := by
    rw [volume_eq_volume_wedgeSet image_omegaHalf_eq,
      volume_eq_volume_wedgeSet image_omegaStrict_eq]
    change (volume.prod volume) (wedgeSet (1 / 2)) =
      ENNReal.ofReal (1 / 4) * (volume.prod volume) (wedgeSet 0)
    rw [Measure.prod_apply (measurableSet_wedgeSet (1 / 2)),
      Measure.prod_apply (measurableSet_wedgeSet 0),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; congr 1; ext u
    have hslice : Prod.mk u ⁻¹' wedgeSet (1 / 2) =
        ((1 / 2 : ℂ) * u) +ᵥ ((1 / 2 : ℝ) • (Prod.mk u ⁻¹' wedgeSet 0)) := by
      by_cases hsec : ‖u‖ ≤ 1 ∧ 0 ≤ u.im ∧ 0 < (u * torricelliRoot).im
      · obtain ⟨h1, h2, h3⟩ := hsec
        have huu : u * starRingEnd ℂ u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have haff : ∀ w : ℂ, coordA u ((1 / 2 : ℂ) * u + (1 / 2 : ℝ) • w) =
              (1 / 2) * ‖u‖ ^ 2 + (1 / 2) * coordA u w ∧
            coordB u ((1 / 2 : ℂ) * u + (1 / 2 : ℝ) • w) = (1 / 2) * coordB u w := fun w ↦ by
          have hm : ((1 / 2 : ℂ) * u + ((1 / 2 : ℝ) : ℂ) * w) * starRingEnd ℂ u =
              ((1 / 2 * ‖u‖ ^ 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * (w * starRingEnd ℂ u) := by
            rw [add_mul, mul_assoc, huu]; push_cast; ring
          constructor
          · simp only [Complex.real_smul]; rw [coordA_def, coordA_def, hm]
            simp [-Complex.ofReal_pow]; ring
          · simp only [Complex.real_smul]; rw [coordB_def, coordB_def, hm]
            simp [-Complex.ofReal_pow]; ring
        ext z; simp only [Set.mem_preimage, mem_wedgeSet_iff, h1, h2, h3, true_and,
          Set.mem_vadd_set, Set.mem_smul_set]
        refine ⟨fun ⟨ha, hb, hab⟩ ↦ ?_, ?_⟩
        · let w : ℂ := (2 : ℂ) * z - u
          have hw_eq : (1 / 2 : ℂ) * u + (1 / 2 : ℝ) • w = z := by dsimp [w]; push_cast; ring
          obtain ⟨hA, hB⟩ := haff w; rw [hw_eq] at hA hB
          exact ⟨(1 / 2 : ℝ) • w, ⟨w, ⟨by linarith, by linarith, by linarith⟩, rfl⟩, hw_eq⟩
        · rintro ⟨_, ⟨w, ⟨ha, hb, hab⟩, rfl⟩, rfl⟩
          obtain ⟨hA, hB⟩ := haff w; rw [vadd_eq_add, hA, hB]
          exact ⟨by linarith, by linarith, by linarith⟩
      · have he : ∀ c, Prod.mk u ⁻¹' wedgeSet c = ∅ := fun c ↦
          Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ hsec ⟨hz.1, hz.2.1, hz.2.2.1⟩
        rw [he (1 / 2), he 0, Set.smul_set_empty, Set.vadd_set_empty]
    rw [hslice, measure_vadd, Measure.addHaar_smul_of_nonneg volume (by positivity),
      Complex.finrank_real_complex]; norm_num
  rw [measureReal_def, measureReal_def, hvol, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
private lemma mem_smul_omegaStrict_iff {R : ℝ} (hR : 0 < R) {p : ℂ × ℂ} :
    p ∈ R • omegaStrict ↔ 0 < (starRingEnd ℂ p.1 * p.2).im ∧ AllAnglesLtTwoPiDivThree 0 p.1 p.2 ∧
      0 ≤ Complex.arg (torricelliPoint p.1 p.2) ∧
      Complex.arg (torricelliPoint p.1 p.2) < 2 * π / 3 ∧ ‖torricelliPoint p.1 p.2‖ ≤ R := by
  have hfwd : ∀ {r : ℝ} (hr : 0 < r) {q : ℂ × ℂ}, 0 < (starRingEnd ℂ q.1 * q.2).im →
      AllAnglesLtTwoPiDivThree 0 q.1 q.2 → 0 ≤ Complex.arg (torricelliPoint q.1 q.2) →
      Complex.arg (torricelliPoint q.1 q.2) < 2 * π / 3 →
      0 < (starRingEnd ℂ ((r : ℂ) * q.1) * ((r : ℂ) * q.2)).im ∧
      AllAnglesLtTwoPiDivThree 0 ((r : ℂ) * q.1) ((r : ℂ) * q.2) ∧
      0 ≤ Complex.arg (torricelliPoint ((r : ℂ) * q.1) ((r : ℂ) * q.2)) ∧
      Complex.arg (torricelliPoint ((r : ℂ) * q.1) ((r : ℂ) * q.2)) < 2 * π / 3 := by
    intro r hr q hzw hAng ha0 ha1
    obtain ⟨hpt, hs, ht1, ht2⟩ := torricelliCoords_smul (z := q.1) (w := q.2) hr
    have hzw' : 0 < (starRingEnd ℂ ((r : ℂ) * q.1) * ((r : ℂ) * q.2)).im := by
      rw [map_mul, Complex.conj_ofReal, show (r : ℂ) * starRingEnd ℂ q.1 * ((r : ℂ) * q.2) =
        ((r ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ q.1 * q.2) by push_cast; ring, Complex.im_ofReal_mul]
      positivity
    obtain ⟨cs, ct1, ct2⟩ := (allAnglesLtTwoPiDivThree_zero_iff_torricelliCoords hzw).mp hAng
    exact ⟨hzw', (allAnglesLtTwoPiDivThree_zero_iff_torricelliCoords hzw').mpr
      ⟨hs ▸ cs, ht1 ▸ ct1, ht2 ▸ ct2⟩, hpt ▸ (Complex.arg_real_mul _ hr).symm ▸ ha0,
      hpt ▸ (Complex.arg_real_mul _ hr).symm ▸ ha1⟩
  constructor
  · rintro ⟨q, hq, rfl⟩; obtain ⟨hzw, hAng, ha0, ha1, hnorm⟩ := mem_omegaStrict_iff.mp hq
    obtain ⟨h1, h2, h3, h4⟩ := hfwd hR hzw hAng ha0 ha1; refine ⟨h1, h2, h3, h4, ?_⟩
    simp only [Prod.smul_fst, Prod.smul_snd, Complex.real_smul]
    rw [(torricelliCoords_smul hR).1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
    nlinarith
  · rintro ⟨hzw, hAng, ha0, ha1, hnorm⟩; refine ⟨R⁻¹ • p, mem_omegaStrict_iff.mpr ?_,
      smul_inv_smul₀ hR.ne' p⟩
    have h := hfwd (inv_pos.mpr hR) hzw hAng ha0 ha1; refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, ?_⟩
    simp only [Prod.smul_fst, Prod.smul_snd, Complex.real_smul]
    rw [(torricelliCoords_smul (inv_pos.mpr hR)).1, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_pos.mpr hR).le]
    exact (inv_mul_le_iff₀ hR).mpr (by simpa using hnorm)
private lemma mem_smul_omegaHalf_iff {R : ℝ} (hR : 0 < R) {p : ℂ × ℂ} :
    p ∈ R • omegaHalf ↔ p ∈ R • omegaStrict ∧ 1 / 2 < torricelliCoordS p.1 p.2 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨q, hq, rfl⟩; obtain ⟨hq', hs⟩ := mem_omegaHalf_iff.mp hq; refine ⟨⟨q, hq', rfl⟩, ?_⟩
    simp only [Prod.smul_fst, Prod.smul_snd, Complex.real_smul]
    rwa [(torricelliCoords_smul hR).2.1]
  · rintro ⟨⟨q, hq, rfl⟩, hs⟩; refine ⟨q, mem_omegaHalf_iff.mpr ⟨hq, ?_⟩, rfl⟩
    simp only [Prod.smul_fst, Prod.smul_snd, Complex.real_smul] at hs
    rwa [(torricelliCoords_smul hR).2.1] at hs
private lemma tripodSet_eq_ncard_inter {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ] {R : ℝ} (hR : 0 < R)
    (P : TorusTripod Λ → Prop) (Q : ℂ × ℂ → Prop)
    (hPQ : ∀ q : CanonLiftPair Λ, P ((canonicalLiftEquiv Λ).symm q) ↔ Q q.1)
    (S : Set (TorusTripod Λ)) (hS : S = { ⅄ | P ⅄ ∧ ⅄.length ≤ R }) :
    S.ncard = ({ p : ℂ × ℂ | p ∈ ((Λ.prod Λ : Submodule ℤ (ℂ × ℂ)) : Set (ℂ × ℂ)) ∧
      Q p } ∩ R • omegaStrict).ncard := by
  subst hS; rw [← Set.ncard_image_of_injective _ (fun _ _ h ↦
    (canonicalLiftEquiv Λ).injective (Subtype.ext h) :
      Function.Injective (fun ⅄ : TorusTripod Λ ↦ ((canonicalLiftEquiv Λ ⅄).1 : ℂ × ℂ)))]
  congr 1; ext p; constructor
  · rintro ⟨⅄, ⟨hP, hlen⟩, rfl⟩; let q := canonicalLiftEquiv Λ ⅄
    rw [length_eq_norm_torricelliPoint] at hlen
    exact ⟨⟨⟨q.2.1, q.2.2.1⟩, (hPQ q).mp (by rwa [(canonicalLiftEquiv Λ).symm_apply_apply])⟩,
      (mem_smul_omegaStrict_iff hR).mpr ⟨q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2.1,
        q.2.2.2.2.2.2, hlen⟩⟩
  · rintro ⟨⟨hpL, hpQ⟩, hpO⟩
    obtain ⟨hzw, hAng, ha0, ha1, hnorm⟩ := (mem_smul_omegaStrict_iff hR).mp hpO
    let q : CanonLiftPair Λ := ⟨p, hpL.1, hpL.2, hzw, hAng, ha0, ha1⟩
    refine ⟨(canonicalLiftEquiv Λ).symm q, ⟨(hPQ q).mpr hpQ, ?_⟩, ?_⟩
    · rw [length_eq_norm_torricelliPoint, (canonicalLiftEquiv Λ).apply_symm_apply]; exact hnorm
    · dsimp only; rw [(canonicalLiftEquiv Λ).apply_symm_apply]
private noncomputable def scaleTorricelliCLE {k : ℕ} (hk : 0 < k) : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ) :=
  let hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  torricelliSwapCLE.trans <| LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q ↦ ((k : ℝ)⁻¹ • q.1, q.2)
      map_add' := fun a b ↦ by ext <;> simp [smul_add]
      map_smul' := fun r a ↦ by ext <;> simp [Complex.real_smul, mul_left_comm]
      invFun := fun q ↦ ((k : ℝ) • q.1, q.2)
      left_inv := fun q ↦ Prod.ext (smul_inv_smul₀ hk_ne q.1) rfl
      right_inv := fun q ↦ Prod.ext (inv_smul_smul₀ hk_ne q.1) rfl }
private lemma scaleTorricelliCLE_apply {k : ℕ} (hk : 0 < k) (p : ℂ × ℂ) :
    scaleTorricelliCLE hk p = ((k : ℝ)⁻¹ • (torricelliSwapCLE p).1, (torricelliSwapCLE p).2) := rfl
private lemma volume_real_image_scaleTorricelliCLE {k : ℕ} (hk : 0 < k) :
    volume.real (scaleTorricelliCLE hk '' omegaHalf) =
      (1 / (k : ℝ) ^ 2) * volume.real omegaHalf := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have himg : scaleTorricelliCLE hk '' omegaHalf =
      { q : ℂ × ℂ | ((k : ℝ) • q.1, q.2) ∈ wedgeSet (1 / 2) } := by
    ext q; refine ⟨fun ⟨p, hp, hq⟩ ↦ ?_, fun hq ↦ ?_⟩
    · have hu : torricelliSwapCLE p ∈ wedgeSet (1 / 2) :=
        image_omegaHalf_eq ▸ Set.mem_image_of_mem _ hp
      change ((k : ℝ) • q.1, q.2) ∈ wedgeSet (1 / 2)
      rwa [← hq, scaleTorricelliCLE_apply, smul_inv_smul₀ hk_pos.ne']
    · obtain ⟨p, hp, hpq⟩ := image_omegaHalf_eq.symm ▸ hq; refine ⟨p, hp, ?_⟩
      rw [scaleTorricelliCLE_apply, hpq]; exact Prod.ext (inv_smul_smul₀ hk_pos.ne' _) rfl
  have hmeas : MeasurableSet (scaleTorricelliCLE hk '' omegaHalf) := by
    rw [himg]; exact (measurableSet_wedgeSet (1 / 2)).preimage (by fun_prop)
  have hvol : volume (scaleTorricelliCLE hk '' omegaHalf) =
      ENNReal.ofReal (1 / (k : ℝ) ^ 2) * volume (wedgeSet (1 / 2)) := by
    rw [volume_swap_eq_lintegral _ hmeas,
      volume_swap_eq_lintegral _ (measurableSet_wedgeSet (1 / 2)),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; congr 1; ext z
    have hsl : Prod.mk z ⁻¹' (Prod.swap ⁻¹' (scaleTorricelliCLE hk '' omegaHalf)) =
        (k : ℝ)⁻¹ • (Prod.mk z ⁻¹' (Prod.swap ⁻¹' wedgeSet (1 / 2))) := by
      rw [himg]; ext u; simp only [Set.mem_preimage, Prod.swap, Set.mem_ofPred, Set.mem_smul_set]
      exact ⟨fun hw ↦ ⟨(k : ℝ) • u, hw, inv_smul_smul₀ hk_pos.ne' u⟩,
        fun ⟨w, hw, hu⟩ ↦ by rwa [← hu, smul_inv_smul₀ hk_pos.ne']⟩
    rw [hsl, Measure.addHaar_smul_of_nonneg volume (inv_nonneg.mpr hk_pos.le),
      Complex.finrank_real_complex, inv_pow, ← one_div]
  rw [measureReal_def, hvol, ← volume_eq_volume_wedgeSet image_omegaHalf_eq, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ← measureReal_def]
private def divSet (k : ℕ) : Set (ℂ × ℂ) :=
  { p : ℂ × ℂ | p.1 ∈ eisensteinLattice ∧ ∃ u₀ ∈ eisensteinLattice,
    torricelliPoint p.1 p.2 = k • u₀ }
private lemma image_scaleTorricelliCLE_divSet_inter {k : ℕ} (hk : 0 < k) (R : ℝ) :
    scaleTorricelliCLE hk '' (divSet k ∩ R • omegaHalf) =
      (((eisensteinLattice.prod eisensteinLattice : Submodule ℤ (ℂ × ℂ)) : Set (ℂ × ℂ)) ∩
        R • (scaleTorricelliCLE hk '' omegaHalf)) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'; ext q; constructor
  · rintro ⟨p, ⟨⟨hz, u₀, hu₀, hku⟩, ⟨w, hw, rfl⟩⟩, rfl⟩
    refine ⟨⟨?_, hz⟩, ⟨scaleTorricelliCLE hk w, Set.mem_image_of_mem _ hw,
      ((scaleTorricelliCLE hk).map_smul R w).symm⟩⟩
    change (k : ℝ)⁻¹ • torricelliPoint (R • w).1 (R • w).2 ∈ eisensteinLattice
    rw [hku, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hk_ne]; exact hu₀
  · rintro ⟨⟨hu₀, hz⟩, ⟨_, ⟨w, hw, rfl⟩, hsmul⟩⟩
    have hq_eq : q = scaleTorricelliCLE hk (R • w) :=
      hsmul.symm.trans ((scaleTorricelliCLE hk).map_smul R w).symm
    refine ⟨R • w, ⟨⟨by rw [hq_eq] at hz; exact hz, (k : ℝ)⁻¹ • torricelliPoint (R • w).1 (R • w).2,
      by rw [hq_eq] at hu₀; exact hu₀, by rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ hk_ne]⟩,
      ⟨w, hw, rfl⟩⟩, hq_eq.symm⟩
private lemma tendsto_divSet_ncard {k : ℕ} (hk : 0 < k) :
    Tendsto (fun R : ℝ ↦ ((divSet k ∩ R • omegaHalf).ncard : ℝ) / R ^ 4) atTop
      (𝓝 ((1 / (k : ℝ) ^ 2) * (volume.real omegaHalf /
        ZLattice.covolume (eisensteinLattice.prod eisensteinLattice) volume))) := by
  let L4 := eisensteinLattice.prod eisensteinLattice
  have hB : Bornology.IsBounded (scaleTorricelliCLE hk '' omegaHalf) :=
    (scaleTorricelliCLE hk).toContinuousLinearMap.lipschitzWith.isBounded_image
      (isBounded_omegaStrict.subset fun _ h ↦ (mem_omegaHalf_iff.mp h).1)
  have hF : volume (frontier (scaleTorricelliCLE hk '' omegaHalf)) = 0 :=
    MeasureTheory.volume_frontier_continuousLinearEquiv_eq_zero volume (scaleTorricelliCLE hk)
      (volume_frontier_preimage_wedge image_omegaHalf_eq)
  have hdim : Module.finrank ℝ (ℂ × ℂ) = 4 := by
    rw [Module.finrank_prod, Complex.finrank_real_complex]
  have ht := ZLattice.tendsto_ncard_inter_smul_div_pow L4 volume hB hF
  rw [hdim, volume_real_image_scaleTorricelliCLE hk, mul_div_assoc] at ht
  refine ht.congr fun R ↦ ?_
  rw [← image_scaleTorricelliCLE_divSet_inter hk R,
    Set.ncard_image_of_injective _ (scaleTorricelliCLE hk).injective]
private lemma divSet_two_inter_three : divSet 2 ∩ divSet 3 = divSet 6 := by
  ext p; refine ⟨fun ⟨⟨hz, u₂, hu₂, h2⟩, ⟨_, u₃, hu₃, h3⟩⟩ ↦ ⟨hz, u₂ - u₃,
    eisensteinLattice.sub_mem hu₂ hu₃, by
      simp only [nsmul_eq_mul] at h2 h3 ⊢; push_cast; linear_combination 3 * h2 - 2 * h3⟩,
    fun ⟨hz, u₀, hu₀, h6⟩ ↦ ⟨⟨hz, 3 • u₀, nsmul_mem hu₀ 3, by rw [← mul_nsmul]; exact h6⟩,
      ⟨hz, 2 • u₀, nsmul_mem hu₀ 2, by rw [← mul_nsmul]; exact h6⟩⟩⟩
private lemma finite_divSet_inter {k : ℕ} (hk : 0 < k) (R : ℝ) :
    (divSet k ∩ R • omegaHalf).Finite := by
  have hB : Bornology.IsBounded (scaleTorricelliCLE hk '' omegaHalf) :=
    (scaleTorricelliCLE hk).toContinuousLinearMap.lipschitzWith.isBounded_image
      (isBounded_omegaStrict.subset fun _ h ↦ (mem_omegaHalf_iff.mp h).1)
  refine Set.Finite.of_finite_image ?_ (scaleTorricelliCLE hk).injective.injOn
  rw [image_scaleTorricelliCLE_divSet_inter hk R]
  exact ZLattice.finite_inter_smul_of_isBounded (eisensteinLattice.prod eisensteinLattice) hB R
private lemma ncard_divSet_union_le_nonReduced {R : ℝ} (hR : 0 < R) :
    (((divSet 2 ∪ divSet 3) ∩ R • omegaHalf).ncard : ℝ) ≤
      (nonReducedTripodCount eisensteinLattice R : ℝ) := by
  change (((divSet 2 ∪ divSet 3) ∩ R • omegaHalf).ncard : ℝ) ≤
    ((nonReducedTripodSet eisensteinLattice R).ncard : ℝ)
  exact_mod_cast (by
    rw [← Set.ncard_image_of_injective (nonReducedTripodSet eisensteinLattice R)
      (fun _ _ h ↦ (canonicalLiftEquiv eisensteinLattice).injective (Subtype.ext h) :
        Function.Injective (fun ⅄ : TorusTripod eisensteinLattice ↦
          ((canonicalLiftEquiv eisensteinLattice ⅄).1 : ℂ × ℂ)))]
    refine Set.ncard_le_ncard (fun p ⟨hdiv, hhalf⟩ ↦ ?_)
      ((nonReducedTripodSet_finite eisensteinLattice R).image _)
    obtain ⟨hstrict, hs⟩ := (mem_smul_omegaHalf_iff hR).mp hhalf
    obtain ⟨hzw, hAng, ha0, ha1, hnorm⟩ := (mem_smul_omegaStrict_iff hR).mp hstrict
    obtain ⟨k, hk2, hz, u₀, hu₀, hku⟩ : ∃ k : ℕ, 2 ≤ k ∧ p.1 ∈ eisensteinLattice ∧
        ∃ u₀ ∈ eisensteinLattice, torricelliPoint p.1 p.2 = k • u₀ := by
      rcases hdiv with ⟨hz, u₀, hu₀, h2⟩ | ⟨hz, u₀, hu₀, h3⟩
      exacts [⟨2, le_rfl, hz, u₀, hu₀, h2⟩, ⟨3, by omega, hz, u₀, hu₀, h3⟩]
    let q : CanonLiftPair eisensteinLattice := ⟨p, hz,
      snd_mem_eisensteinLattice_of_torricelliPoint_mem hz (hku ▸ nsmul_mem hu₀ k),
      hzw, hAng, ha0, ha1⟩
    refine ⟨(canonicalLiftEquiv eisensteinLattice).symm q,
      ⟨(isNonReducedImmersed_eisenstein_of_half_lt (p := q) hk2 hu₀ hku hs).1, ?_⟩, ?_⟩
    · rw [length_eq_norm_torricelliPoint, (canonicalLiftEquiv eisensteinLattice).apply_symm_apply]
      exact hnorm
    · dsimp only; rw [(canonicalLiftEquiv eisensteinLattice).apply_symm_apply] :
      ((divSet 2 ∪ divSet 3) ∩ R • omegaHalf).ncard ≤
        (nonReducedTripodSet eisensteinLattice R).ncard)
private lemma tendsto_divSet_union_ncard :
    Tendsto (fun R : ℝ ↦ (((divSet 2 ∪ divSet 3) ∩ R • omegaHalf).ncard : ℝ) / R ^ 4) atTop
      (𝓝 ((1 / 12) * (volume.real omegaStrict /
        ZLattice.covolume (eisensteinLattice.prod eisensteinLattice) volume))) := by
  have ht := ((tendsto_divSet_ncard two_pos).add (tendsto_divSet_ncard (k := 3) (by omega))).sub
    (tendsto_divSet_ncard (k := 6) (by omega))
  have ht' : Tendsto (fun R : ℝ ↦ ((divSet 2 ∩ R • omegaHalf).ncard : ℝ) / R ^ 4 +
        ((divSet 3 ∩ R • omegaHalf).ncard : ℝ) / R ^ 4 -
        ((divSet 6 ∩ R • omegaHalf).ncard : ℝ) / R ^ 4) atTop
      (𝓝 ((1 / 12) * (volume.real omegaStrict /
        ZLattice.covolume (eisensteinLattice.prod eisensteinLattice) volume))) := by
    convert ht using 2; rw [volume_real_omegaHalf_eq]; push_cast; ring
  refine ht'.congr fun R ↦ ?_
  have h := Set.ncard_union_add_ncard_inter (divSet 2 ∩ R • omegaHalf) (divSet 3 ∩ R • omegaHalf)
    (finite_divSet_inter two_pos R) (finite_divSet_inter (by omega) R)
  rw [← Set.union_inter_distrib_right, ← Set.inter_inter_distrib_right, divSet_two_inter_three] at h
  have hcast : (((divSet 2 ∪ divSet 3) ∩ R • omegaHalf).ncard : ℝ) +
      ((divSet 6 ∩ R • omegaHalf).ncard : ℝ) =
      ((divSet 2 ∩ R • omegaHalf).ncard : ℝ) + ((divSet 3 ∩ R • omegaHalf).ncard : ℝ) := by
    exact_mod_cast h
  rw [show (((divSet 2 ∪ divSet 3) ∩ R • omegaHalf).ncard : ℝ) =
      ((divSet 2 ∩ R • omegaHalf).ncard : ℝ) + ((divSet 3 ∩ R • omegaHalf).ncard : ℝ) -
        ((divSet 6 ∩ R • omegaHalf).ncard : ℝ) by linarith]; ring
/-- Quartic lower bound for non-reduced tripods on the Eisenstein lattice `ℤ + ℤ ζ₆`. -/
theorem exists_pos_eventually_le_nonReducedTripodCount_eisenstein :
    ∃ C > 0, ∀ᶠ R : ℝ in atTop, C * R ^ 4 ≤ (nonReducedTripodCount eisensteinLattice R : ℝ) := by
  let M := volume.real omegaStrict /
    ZLattice.covolume (eisensteinLattice.prod eisensteinLattice) volume
  have hM : 0 < M := div_pos volume_real_omegaStrict_pos
    (ZLattice.covolume_pos (eisensteinLattice.prod eisensteinLattice) volume)
  refine ⟨(1 / 24) * M, by positivity, ?_⟩
  have hev := (tendsto_order.mp tendsto_divSet_union_ncard).1 ((1 / 24) * M) (by linarith)
  filter_upwards [hev, eventually_gt_atTop (0 : ℝ)] with R hlt hR
  exact ((lt_div_iff₀ (pow_pos hR 4)).mp hlt).le.trans (ncard_divSet_union_le_nonReduced hR)
/-- Quartic lower bound for non-reduced primitive tripods on the Eisenstein lattice `ℤ + ℤ ζ₆`. -/
theorem exists_pos_eventually_le_nonReducedPrimitiveTripodCount_eisenstein :
    ∃ C > 0, ∀ᶠ R : ℝ in atTop,
      C * R ^ 4 ≤ (nonReducedPrimitiveTripodCount eisensteinLattice R : ℝ) := by
  let L4 := eisensteinLattice.prod eisensteinLattice
  let M := volume.real omegaStrict / ZLattice.covolume L4 volume
  have hM : 0 < M := div_pos volume_real_omegaStrict_pos (ZLattice.covolume_pos L4 volume)
  have hdim : Module.finrank ℝ (ℂ × ℂ) = 4 := by
    rw [Module.finrank_prod, Complex.finrank_real_complex]
  have ht_tot : Tendsto (fun R : ℝ ↦ (totalTripodCount eisensteinLattice R : ℝ) / R ^ 4) atTop
      (𝓝 M) := (ZLattice.tendsto_ncard_inter_smul_div_pow L4 volume isBounded_omegaStrict
    (volume_frontier_preimage_wedge image_omegaStrict_eq)).congr' (by
      rw [hdim]; filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      have hcard := tripodSet_eq_ncard_inter hR (fun _ ↦ True) (fun _ ↦ True) (fun _ ↦ Iff.rfl)
        (totalTripodSet eisensteinLattice R) (by
          ext ⅄; change ⅄.length ≤ R ↔ True ∧ ⅄.length ≤ R; exact ⟨fun h ↦ ⟨trivial, h⟩, And.right⟩)
      have hsub : { p : ℂ × ℂ | p ∈ (L4 : Set (ℂ × ℂ)) ∧ True } ∩ R • omegaStrict =
          (L4 : Set (ℂ × ℂ)) ∩ R • omegaStrict := by ext; simp
      change _ = ((totalTripodSet eisensteinLattice R).ncard : ℝ) / R ^ 4; rw [hcard, hsub])
  have ht_prim : Tendsto (fun R : ℝ ↦ (primitiveTripodCount eisensteinLattice R : ℝ) / R ^ 4) atTop
      (𝓝 ((90 / π ^ 4) * M)) :=
    (ZLattice.tendsto_ncard_primitiveSet_inter_smul_div_pow_four L4 hdim volume
      isBounded_omegaStrict (volume_frontier_preimage_wedge image_omegaStrict_eq)).congr' (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
        have hcard := tripodSet_eq_ncard_inter hR IsPrimitive (fun p ↦ p ∈ ZLattice.primitiveSet L4)
          (fun q ↦ (isPrimitive_iff_mem_primitiveSet
            ((canonicalLiftEquiv eisensteinLattice).symm q)).trans
            (by rw [(canonicalLiftEquiv eisensteinLattice).apply_symm_apply]))
          (primitiveTripodSet eisensteinLattice R) rfl
        have hsub : { p : ℂ × ℂ | p ∈ (L4 : Set (ℂ × ℂ)) ∧ p ∈ ZLattice.primitiveSet L4 } ∩
            R • omegaStrict = ZLattice.primitiveSet L4 ∩ R • omegaStrict := by
          ext p; exact ⟨fun ⟨⟨_, hp⟩, ho⟩ ↦ ⟨hp, ho⟩,
            fun ⟨hp, ho⟩ ↦ ⟨⟨ZLattice.primitiveSet_subset _ hp, hp⟩, ho⟩⟩
        change _ = ((primitiveTripodSet eisensteinLattice R).ncard : ℝ) / R ^ 4; rw [hcard, hsub])
  have hc_pos : 0 < (1 / 12 + 90 / π ^ 4 - 1) * M := by
    have hpi4_lt : π ^ 4 < (3.1416 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ Real.pi_lt_d4 Real.pi_pos.le (by norm_num)
    have hnum : 0 < 1080 - 11 * π ^ 4 := by
      nlinarith [show (11 : ℝ) * 3.1416 ^ 4 < 1080 by norm_num]
    have hcoef : 0 < 1 / 12 + 90 / π ^ 4 - 1 := by
      rw [show (1 : ℝ) / 12 + 90 / π ^ 4 - 1 = (1080 - 11 * π ^ 4) / (12 * π ^ 4) by
        field_simp [Real.pi_pos.ne']; ring]; positivity
    exact mul_pos hcoef hM
  let C := (1 / 2) * ((1 / 12 + 90 / π ^ 4 - 1) * M); refine ⟨C, by positivity, ?_⟩
  have ht_comb := (tendsto_divSet_union_ncard.add ht_prim).sub ht_tot
  rw [show (1 / 12) * M + (90 / π ^ 4) * M - M = (1 / 12 + 90 / π ^ 4 - 1) * M by ring] at ht_comb
  filter_upwards [(tendsto_order.mp ht_comb).1 C (by dsimp [C]; linarith),
    eventually_gt_atTop (0 : ℝ)] with R hlt hR
  have hcard_ineq : (primitiveTripodCount eisensteinLattice R : ℝ) +
      (nonReducedTripodCount eisensteinLattice R : ℝ) ≤ (totalTripodCount eisensteinLattice R : ℝ) +
      (nonReducedPrimitiveTripodCount eisensteinLattice R : ℝ) := by
    change ((primitiveTripodSet eisensteinLattice R).ncard : ℝ) +
        ((nonReducedTripodSet eisensteinLattice R).ncard : ℝ) ≤
      ((totalTripodSet eisensteinLattice R).ncard : ℝ) +
        ((nonReducedPrimitiveTripodSet eisensteinLattice R).ncard : ℝ)
    exact_mod_cast (by
      have hu := Set.ncard_union_add_ncard_inter (primitiveTripodSet eisensteinLattice R)
        (nonReducedTripodSet eisensteinLattice R) (primitiveTripodSet_finite eisensteinLattice R)
        (nonReducedTripodSet_finite eisensteinLattice R)
      have hi : primitiveTripodSet eisensteinLattice R ∩ nonReducedTripodSet eisensteinLattice R =
          nonReducedPrimitiveTripodSet eisensteinLattice R := by
        ext ⅄; exact ⟨fun ⟨⟨hp, hl⟩, hnr, _⟩ ↦ ⟨hp, hnr, hl⟩,
          fun ⟨hp, hnr, hl⟩ ↦ ⟨⟨hp, hl⟩, hnr, hl⟩⟩
      have hle := Set.ncard_le_ncard (show primitiveTripodSet eisensteinLattice R ∪
          nonReducedTripodSet eisensteinLattice R ⊆ totalTripodSet eisensteinLattice R from by
        rintro ⅄ (⟨_, hl⟩ | ⟨_, hl⟩) <;> exact hl) (totalTripodSet_finite eisensteinLattice R)
      rw [hi] at hu; omega)
  have hdiv_le : (((divSet 2 ∪ divSet 3) ∩ R • omegaHalf).ncard : ℝ) / R ^ 4 +
      (primitiveTripodCount eisensteinLattice R : ℝ) / R ^ 4 -
      (totalTripodCount eisensteinLattice R : ℝ) / R ^ 4 ≤
      (nonReducedPrimitiveTripodCount eisensteinLattice R : ℝ) / R ^ 4 := by
    have hnr_le := ncard_divSet_union_le_nonReduced hR
    rw [← add_div, ← sub_div, div_le_div_iff_of_pos_right (pow_pos hR 4)]; linarith
  exact (lt_div_iff₀ (pow_pos hR 4)).mp (hlt.trans_le hdiv_le) |>.le
private lemma unimodularHexagonal_of_eisenstein
    (f : ∀ (Λ : Submodule ℤ ℂ), [DiscreteTopology Λ] → ℝ → ℕ)
    (hf : ∀ {c : ℂ} (_hc : c ≠ 0) (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ]
      [DiscreteTopology (complexScaleLattice c Λ)] (R : ℝ),
      f (complexScaleLattice c Λ) (‖c‖ * R) = f Λ R)
    (hbase : ∃ C > 0, ∀ᶠ R : ℝ in atTop, C * R ^ 4 ≤ (f eisensteinLattice R : ℝ)) :
    ∃ C > 0, ∀ᶠ R : ℝ in atTop,
      C * R ^ 4 ≤ (f (unimodularTauLattice torricelliRoot) R : ℝ) := by
  obtain ⟨C₀, hC₀, hev⟩ := hbase; let s : ℝ := Real.sqrt torricelliRoot.im
  have hs : 0 < s := Real.sqrt_pos.mpr torricelliRoot_im_pos
  let c : ℂ := ((s⁻¹ : ℝ) : ℂ); have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hs.ne')
  have hnorm_c : ‖c‖ = s⁻¹ := by simp [c, abs_of_pos hs]
  let _ : DiscreteTopology (complexScaleLattice c eisensteinLattice) :=
    discreteTopology_complexScaleLattice hc eisensteinLattice
  refine ⟨C₀ * s ^ 4, by positivity, ?_⟩
  filter_upwards [(Filter.tendsto_id.const_mul_atTop hs).eventually hev] with R hR
  dsimp only [id_eq] at hR
  have hEq : unimodularTauLattice torricelliRoot = complexScaleLattice c eisensteinLattice := by
    rw [unimodularTauLattice_eq_complexScaleLattice, ← eisensteinLattice_eq_tauLattice]
  have hf_eq : ∀ {Λ₁ Λ₂ : Submodule ℤ ℂ} [h₁ : DiscreteTopology Λ₁] [h₂ : DiscreteTopology Λ₂],
      Λ₁ = Λ₂ → f Λ₁ R = f Λ₂ R := by rintro Λ₁ Λ₂ h₁ h₂ rfl; rw [Subsingleton.elim h₁ h₂]
  rw [hf_eq hEq, show R = ‖c‖ * (s * R) by rw [hnorm_c, inv_mul_cancel_left₀ hs.ne'],
    hf hc eisensteinLattice (s * R)]
  exact (show C₀ * s ^ 4 * (‖c‖ * (s * R)) ^ 4 = C₀ * (s * R) ^ 4 by
    rw [show ‖c‖ * (s * R) = R by rw [hnorm_c, inv_mul_cancel_left₀ hs.ne']]; ring).le.trans hR
/-- Quartic lower bound for non-reduced tripods on the unit-covolume hexagonal lattice
`unimodularTauLattice torricelliRoot`. -/
theorem exists_pos_eventually_le_nonReducedTripodCount_unimodularHexagonal :
    ∃ C > 0, ∀ᶠ R : ℝ in atTop,
      C * R ^ 4 ≤ (nonReducedTripodCount (unimodularTauLattice torricelliRoot) R : ℝ) :=
  unimodularHexagonal_of_eisenstein (fun Λ _ R ↦ nonReducedTripodCount Λ R)
    (fun hc Λ _ _ R ↦ nonReducedTripodCount_complexScaleLattice hc Λ R)
    exists_pos_eventually_le_nonReducedTripodCount_eisenstein
/-- Quartic lower bound for non-reduced primitive tripods on the unit-covolume hexagonal lattice
`unimodularTauLattice torricelliRoot`. -/
theorem exists_pos_eventually_le_nonReducedPrimitiveTripodCount_unimodularHexagonal :
    ∃ C > 0, ∀ᶠ R : ℝ in atTop,
      C * R ^ 4 ≤ (nonReducedPrimitiveTripodCount (unimodularTauLattice torricelliRoot) R : ℝ) :=
  unimodularHexagonal_of_eisenstein (fun Λ _ R ↦ nonReducedPrimitiveTripodCount Λ R)
    (fun hc Λ _ _ R ↦ nonReducedPrimitiveTripodCount_complexScaleLattice hc Λ R)
    exists_pos_eventually_le_nonReducedPrimitiveTripodCount_eisenstein

/-- Exact quartic density of all tripods on the Eisenstein lattice `ℤ + ℤ ζ₆`:
`totalTripodCount eisensteinLattice R / R ^ 4 → √3 * π / 18` (reflecting
`covolume eisensteinLattice = √3 / 2`). -/
theorem tendsto_totalTripodCount_div_pow_four_eisenstein :
    Tendsto (fun R : ℝ ↦ (totalTripodCount eisensteinLattice R : ℝ) / R ^ 4) atTop
      (𝓝 (√3 * π / 18)) := by
  have h := tendsto_totalTripodCount_div_pow_four eisensteinLattice
  rw [covolume_eisensteinLattice] at h
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hc : (√3 * π / 24) / (√3 / 2) ^ 2 = √3 * π / 18 := by
    rw [div_pow, h3]; ring
  exact hc ▸ h

/-- Sharpness check for Section 6.1 (`Tripods_on_the_Torus_v7.tex`, lines 1254–1255 & 1274):
for `eisensteinLattice = ℤ + ℤ ζ₆` (of covolume `√3 / 2`), the limiting total tripod density
`√3 * π / 18` differs from `π / 12`. -/
theorem eisenstein_totalTripod_density_ne_pi_div_twelve :
    √3 * π / 18 ≠ π / 12 := by
  intro h
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hsqrt : √3 = 3 / 2 := by
    apply mul_right_cancel₀ hpi
    linarith
  have hsq := congrArg (· ^ 2) hsqrt
  rw [Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- Exact quartic density of all tripods on the unit-covolume hexagonal lattice
`unimodularTauLattice torricelliRoot`: `√3 * π / 24`. -/
theorem tendsto_totalTripodCount_div_pow_four_unimodularHexagonal :
    Tendsto (fun R : ℝ ↦
      (totalTripodCount (unimodularTauLattice torricelliRoot) R : ℝ) / R ^ 4) atTop
      (𝓝 (√3 * π / 24)) := by
  have _ := isZLattice_unimodularTauLattice torricelliRoot_im_pos
  have h := tendsto_totalTripodCount_div_pow_four (unimodularTauLattice torricelliRoot)
  rw [covolume_unimodularTauLattice torricelliRoot_im_pos, one_pow, div_one] at h
  exact h
end QuarticLowerBounds
end TorusTripod
end Papers.arxiv_2111_01891
