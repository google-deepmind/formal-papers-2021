module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Nevskii, "On Properties of a
   Regular Simplex Inscribed into a Ball", arXiv:2105.07700v1, https://arxiv.org/abs/2105.07700v1,
   DOI: https://doi.org/10.18255/1818-1015-2021-2-186-197. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07700.BarycentricBallVolume
public import Papers.arxiv_2105_07700.LegendreEstimate

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Lower Bound on $\|P\|_{B_n}$ (Eq. (11)) and Corollary 2

Section 3 (Eq. (11)) and Corollary 2 of Mikhail
Nevskii, *On Properties of a Regular Simplex Inscribed into a Ball* (`arXiv:2105.07700`):

* `opNorm_interpProjector_ball_ge_legendreInv` (Section 3, Eq. (11)):
  $\|P\|_{B_n} \ge \chi_n^{-1}(K_n) > C \sqrt{n}$.
* `corollary_2_ellipsoid_lower_bound` (Corollary 2):
  $\|P\|_E \ge \chi_n^{-1}(K_n) > C \sqrt{n}$ for every ellipsoid $E \subset \mathbb{R}^n$.

## Source correspondence

* Section 3 (Eq. (11)) and Corollary 2.

-/

public section

noncomputable section

open Finset MeasureTheory Module Metric
open scoped ENNReal InnerProductSpace Matrix Nat Real

namespace Papers.arxiv_2105_07700

-- ## Lower bound on $\|P\|_{B_n}$ (Eq. (11)) and Corollary 2

/-- **Main lower bound in Section 3** (Eq. (11)): For any $n \ge 1$, any
nondegenerate $n$-simplex $S$ with vertices in $B_n$, and the corresponding interpolation projector
$P : C(B_n) \to \Pi_1(\mathbb{R}^n)$,
$$\|P\|_{B_n} \ge \chi_n^{-1}(K_n) > C \sqrt{n},$$
where $C = \frac{\pi^{1/3}}{\sqrt{12e}\cdot 3^{1/6}}$ (`nevskiiConst`). -/
theorem opNorm_interpProjector_ball_ge_legendreInv {n : ℕ} (hn : 1 ≤ n)
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (hsB : ∀ j : Fin (n + 1), s.points j ∈ unitBall n) :
    let : CompactSpace (unitBall n) := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
    legendreInv n (volRatioK n) ≤ ‖interpProjector s (unitBall n) hsB‖ ∧
    nevskiiConst * Real.sqrt (n : ℝ) < legendreInv n (volRatioK n) := by
  intro _
  let hcompB : IsCompact (unitBall n) := isCompact_closedBall 0 1
  set t : ℝ := ‖interpProjector s (unitBall n) hsB‖
  have ht_eq : t = sSup (lebesgueFun s '' unitBall n) :=
    opNorm_interpProjector_eq_sSup s hcompB hsB
  -- Step 1: `1 ≤ t` since `lebesgueFun s (s.points 0) = 1` and `s.points 0 ∈ unitBall n`
  have ht1 : 1 ≤ t := by
    have hle := le_csSup (hcompB.image (continuous_lebesgueFun s)).bddAbove
      ⟨s.points 0, hsB 0, rfl⟩
    have hval0 : lebesgueFun s (s.points 0) = 1 := by
      rw [lebesgueFun_def]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1))),
        lagrangePoly_apply_self, abs_one]
      have her :
          ∑ j ∈ Finset.univ.erase (0 : Fin (n + 1)), |lagrangePoly s j (s.points 0)| = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [lagrangePoly_apply_ne s (Finset.ne_of_mem_erase hj), abs_zero]
      rw [her, add_zero]
    rw [ht_eq]
    linarith
  -- Step 2: `unitBall n ⊆ barycentricL1Ball s t`, hence `K_n ≤ χ_n(t)`
  have hsub : unitBall n ⊆ barycentricL1Ball s t := by
    intro x hx
    rw [mem_barycentricL1Ball_iff, ht_eq]
    exact le_csSup (hcompB.image (continuous_lebesgueFun s)).bddAbove ⟨x, hx, rfl⟩
  have hvol_s_pos : 0 < (volume s.closedInterior).toReal := by
    let F := minimalEllipsoidAff hn s
    have hmap : (unitBallRegSimplex n hn).map F.toAffineMap F.injective = s :=
      Affine.Simplex.ext (minimalEllipsoidAff_apply_vertex hn s)
    have himg : F '' (unitBallRegSimplex n hn).closedInterior = s.closedInterior := by
      have h1 := Affine.Simplex.closedInterior_map (unitBallRegSimplex n hn)
        (f := F.toAffineMap) F.injective
      change ((unitBallRegSimplex n hn).map F.toAffineMap F.injective).closedInterior =
        F '' (unitBallRegSimplex n hn).closedInterior at h1
      rw [hmap] at h1
      exact h1.symm
    rw [← himg, Measure.addHaar_image_affineEquiv volume F, ENNReal.toReal_mul,
      volume_unitBallRegSimplex hn]
    have hdet_ne : LinearMap.det F.linear.toLinearMap ≠ 0 := by
      have hcomp : F.linear.toLinearMap.comp F.linear.symm.toLinearMap = LinearMap.id := by
        ext x; simp
      have hmul :
          LinearMap.det F.linear.toLinearMap * LinearMap.det F.linear.symm.toLinearMap = 1 := by
        rw [← LinearMap.det_comp, hcomp, LinearMap.det_id]
      exact left_ne_zero_of_mul_eq_one hmul
    have habs_pos : 0 < |LinearMap.det F.linear.toLinearMap| := abs_pos.mpr hdet_ne
    rw [ENNReal.toReal_ofReal habs_pos.le]
    exact mul_pos habs_pos (sigma_pos hn)
  have hvol_ball_lt : volume (barycentricL1Ball s t) < ⊤ := by
    -- `barycentricL1Ball s t` is bounded since `s.points` span `ℝ^n`
    let pts_coord : Fin (n + 1) → EuclideanSpace ℝ (Fin n) :=
      Fin.lastCases 0 (fun i ↦ EuclideanSpace.single i 1)
    have hind_coord : AffineIndependent ℝ pts_coord := by
      let e : Fin n ≃ {i : Fin (n + 1) // i ≠ Fin.last n} :=
        { toFun := fun i ↦ ⟨i.castSucc, Fin.castSucc_ne_last i⟩
          invFun := fun j ↦ j.1.castPred j.2
          left_inv := fun i ↦ Fin.castPred_castSucc (Fin.castSucc_ne_last i)
          right_inv := fun j ↦ Subtype.ext (Fin.castSucc_castPred j.1 j.2) }
      rw [affineIndependent_iff_linearIndependent_vsub ℝ pts_coord (Fin.last n),
        ← linearIndependent_equiv e]
      change LinearIndependent ℝ (fun i : Fin n ↦ pts_coord (e i) -ᵥ pts_coord (Fin.last n))
      have heq_fn : (fun i : Fin n ↦ pts_coord (e i) -ᵥ pts_coord (Fin.last n)) =
          (fun i : Fin n ↦ EuclideanSpace.single i (1 : ℝ)) := by
        ext i
        simp [e, pts_coord, vsub_eq_sub]
      rw [heq_fn]
      exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).linearIndependent
    let s_coord : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n := ⟨pts_coord, hind_coord⟩
    obtain ⟨G, hG_pts, _⟩ := (existsUnique_affineEquiv_simplex s_coord s).1
    have hG_map : s_coord.map G.toAffineMap G.injective = s := Affine.Simplex.ext hG_pts
    have hlag_G (j : Fin (n + 1)) (z : EuclideanSpace ℝ (Fin n)) :
        lagrangePoly s j (G z) = lagrangePoly s_coord j z := by
      have h := lagrangePoly_map_affineEquiv s_coord G j z
      change lagrangePoly (s_coord.map G.toAffineMap G.injective) j (G z) = _ at h
      rwa [hG_map] at h
    have himg_G : G '' barycentricL1Ball s_coord t = barycentricL1Ball s t := by
      ext y
      simp only [Set.mem_image, mem_barycentricL1Ball_iff, lebesgueFun_def]
      constructor
      · rintro ⟨z, hz, rfl⟩
        simpa [hlag_G] using hz
      · intro hy
        refine ⟨G.symm y, ?_, G.apply_symm_apply y⟩
        have h1 : ∑ j : Fin (n + 1), |lagrangePoly s j (G (G.symm y))| ≤ t := by
          rw [G.apply_symm_apply y]
          exact hy
        simpa only [hlag_G] using h1
    rw [← himg_G, Measure.addHaar_image_affineEquiv volume G]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    have hbdd : barycentricL1Ball s_coord t ⊆ Metric.closedBall 0 ((n : ℝ) * t) := by
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      have hcoord_le (i : Fin n) : |x.ofLp i| ≤ t := by
        let w : Fin (n + 1) → ℝ := fun m ↦ stdBaryCoord n m x.ofLp
        have hw1 : ∑ m : Fin (n + 1), w m = 1 := sum_stdBaryCoord n x.ofLp
        have hcomb : Finset.univ.affineCombination ℝ s_coord.points w = x := by
          rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1, Fin.sum_univ_castSucc]
          ext m
          simp [w, s_coord, pts_coord, stdBaryCoord_def, PiLp.ofLp_single, Pi.single_apply,
            mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ]
        have hlag_i : lagrangePoly s_coord i.castSucc x = x.ofLp i := by
          have h1 : lagrangePoly s_coord i.castSucc
              (Finset.univ.affineCombination ℝ s_coord.points w) = w i.castSucc := by
            rw [lagrangePoly_def, FiniteElement.barycentricCoord_def]
            exact (FiniteElement.simplexAffineBasis s_coord).coord_apply_combination_of_mem
              (Finset.mem_univ i.castSucc) hw1
          rw [hcomb] at h1
          simpa [w, stdBaryCoord_def] using h1
        calc |x.ofLp i| = |lagrangePoly s_coord i.castSucc x| := by rw [hlag_i]
          _ ≤ ∑ j : Fin (n + 1), |lagrangePoly s_coord j x| :=
              Finset.single_le_sum (f := fun j ↦ |lagrangePoly s_coord j x|)
                (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i.castSucc)
          _ ≤ t := mem_barycentricL1Ball_iff.mp hx
      calc ‖x‖ ≤ ∑ i : Fin n, ‖x.ofLp i‖ := by
            rw [EuclideanSpace.norm_eq]
            calc Real.sqrt (∑ i : Fin n, ‖x.ofLp i‖ ^ 2)
                ≤ Real.sqrt ((∑ i : Fin n, ‖x.ofLp i‖) ^ 2) := by
                  apply Real.sqrt_le_sqrt
                  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ norm_nonneg _
              _ = ∑ i : Fin n, ‖x.ofLp i‖ :=
                  Real.sqrt_sq (Finset.sum_nonneg fun i _ ↦ norm_nonneg _)
        _ ≤ ∑ _i : Fin n, t := Finset.sum_le_sum fun i _ ↦ by
            simpa [Real.norm_eq_abs] using hcoord_le i
        _ = (n : ℝ) * t := by simp
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact lt_of_le_of_lt (measure_mono hbdd) (by
      rw [EuclideanSpace.volume_closedBall]
      exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top)
  have hvol_le : (volume (unitBall n)).toReal ≤ (volume (barycentricL1Ball s t)).toReal :=
    ENNReal.toReal_mono hvol_ball_lt.ne (measure_mono hsub)
  rw [volume_unitBall_eq_kappa hn, volume_barycentricL1Ball_eq_stdLegendre_mul hn s ht1] at hvol_le
  have hK_le : volRatioK n ≤ stdLegendre n t := by
    have hvol_E_le : (volume (minimalEllipsoid hn s)).toReal ≤ kappa n := by
      have hB_ell : IsEllipsoid (unitBall n) :=
        ⟨AffineEquiv.refl ℝ (EuclideanSpace ℝ (Fin n)), by simp⟩
      have hmin := (minimalEllipsoid_volume_le_and_unique hn s hB_ell hsB).1
      have hfin_B : volume (unitBall n) ≠ ⊤ := by
        have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
        rw [unitBall_def, EuclideanSpace.volume_closedBall]
        exact ne_of_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
          ENNReal.ofReal_lt_top)
      calc (volume (minimalEllipsoid hn s)).toReal
          ≤ (volume (unitBall n)).toReal := ENNReal.toReal_mono hfin_B hmin
        _ = kappa n := volume_unitBall_eq_kappa hn
    have hK_mul : volRatioK n * (volume s.closedInterior).toReal ≤
        stdLegendre n t * (volume s.closedInterior).toReal := by
      calc volRatioK n * (volume s.closedInterior).toReal
          = (volume (minimalEllipsoid hn s)).toReal :=
              (volume_minimalEllipsoid_eq_volRatioK_mul hn s).symm
        _ ≤ kappa n := hvol_E_le
        _ ≤ stdLegendre n t * (volume s.closedInterior).toReal := hvol_le
    exact le_of_mul_le_mul_right hK_mul hvol_s_pos
  have hK_ge1 : 1 ≤ volRatioK n := by
    have hsub_sE : s.closedInterior ⊆ minimalEllipsoid hn s :=
      simplex_closedInterior_subset_minimalEllipsoid hn s
    have hfin_E : volume (minimalEllipsoid hn s) ≠ ⊤ := by
      have hB_ell : IsEllipsoid (unitBall n) :=
        ⟨AffineEquiv.refl ℝ (EuclideanSpace ℝ (Fin n)), by simp⟩
      have hmin := (minimalEllipsoid_volume_le_and_unique hn s hB_ell hsB).1
      have hfin_B : volume (unitBall n) ≠ ⊤ := by
        have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
        rw [unitBall_def, EuclideanSpace.volume_closedBall]
        exact ne_of_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
          ENNReal.ofReal_lt_top)
      exact ne_of_lt (lt_of_le_of_lt hmin (lt_top_iff_ne_top.mpr hfin_B))
    have hle_vol : (volume s.closedInterior).toReal ≤
        volRatioK n * (volume s.closedInterior).toReal := by
      rw [← volume_minimalEllipsoid_eq_volRatioK_mul hn s]
      exact ENNReal.toReal_mono hfin_E (measure_mono hsub_sE)
    have h1_mul : 1 * (volume s.closedInterior).toReal ≤
        volRatioK n * (volume s.closedInterior).toReal := by
      rwa [one_mul]
    exact le_of_mul_le_mul_right h1_mul hvol_s_pos
  have hinv_le : legendreInv n (volRatioK n) ≤ t := by
    by_contra hlt
    push Not at hlt
    have hstrict := (lt_legendreInv_iff hn ht1 hK_ge1).mp hlt
    linarith
  have hC_lt : nevskiiConst * Real.sqrt (n : ℝ) < legendreInv n (volRatioK n) := by
    obtain ⟨hinv_ge1, hleg_eq⟩ := stdLegendre_legendreInv hn hK_ge1
    by_cases hC1 : nevskiiConst * Real.sqrt (n : ℝ) ≤ 1
    · rcases lt_or_eq_of_le hC1 with hC_lt1 | hC_eq1
      · exact lt_of_lt_of_le hC_lt1 hinv_ge1
      · have h1_lt_K : (1 : ℝ) < volRatioK n := by
          have h1_le := stdLegendre_le_centralBinom_mul_pow n (le_rfl : (1 : ℝ) ≤ 1)
          rw [stdLegendre_one] at h1_le
          have hlt_K := centralBinom_mul_nevskiiConst_lt_volRatioK hn
          rw [hC_eq1] at hlt_K
          linarith
        have hinv_ne1 : legendreInv n (volRatioK n) ≠ 1 := by
          intro heq1
          rw [heq1, stdLegendre_one] at hleg_eq
          linarith
        have h1_lt_inv : 1 < legendreInv n (volRatioK n) :=
          lt_of_le_of_ne hinv_ge1 (Ne.symm hinv_ne1)
        linarith
    · push Not at hC1
      rw [lt_legendreInv_iff hn hC1.le hK_ge1]
      calc stdLegendre n (nevskiiConst * Real.sqrt (n : ℝ))
          ≤ (1 / (2 : ℝ) ^ n) * ((2 * n).choose n : ℝ) *
              (nevskiiConst * Real.sqrt (n : ℝ)) ^ n :=
            stdLegendre_le_centralBinom_mul_pow n hC1.le
        _ < volRatioK n := centralBinom_mul_nevskiiConst_lt_volRatioK hn
  exact ⟨hinv_le, hC_lt⟩

/-- **Corollary 2**: With the universal constant $C =
\frac{\pi^{1/3}}{\sqrt{12e}\cdot 3^{1/6}} > 0$ (`nevskiiConst`), for every ellipsoid
$E \subset \mathbb{R}^n$ ($n \ge 1$) and every linear interpolation projector
$P : C(E) \to \Pi_1(\mathbb{R}^n)$ with nodes at the vertices of a nondegenerate simplex
$S \subset E$,
$$\|P\|_E \ge \chi_n^{-1}(K_n) > C \sqrt{n}.$$ -/
theorem corollary_2_ellipsoid_lower_bound {n : ℕ} (hn : 1 ≤ n)
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : IsEllipsoid E)
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (hsE : ∀ j : Fin (n + 1), s.points j ∈ E) :
    let : CompactSpace E := isCompact_iff_compactSpace.mp
      (by
        obtain ⟨F, rfl⟩ := hE
        exact (isCompact_closedBall 0 1).image F.continuous_of_finiteDimensional)
    legendreInv n (volRatioK n) ≤ ‖interpProjector s E hsE‖ ∧
    nevskiiConst * Real.sqrt (n : ℝ) < legendreInv n (volRatioK n) := by
  intro _
  let : CompactSpace (unitBall n) := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  obtain ⟨F, rfl⟩ := hE
  let s₀ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n :=
    s.map F.symm.toAffineMap F.symm.injective
  have hs₀B : ∀ j : Fin (n + 1), s₀.points j ∈ unitBall n := by
    intro j
    obtain ⟨y, hyB, hy_eq⟩ := hsE j
    change F.symm (s.points j) ∈ unitBall n
    rw [← hy_eq, AffineEquiv.symm_apply_apply]
    exact hyB
  have hmap : s₀.map F.toAffineMap F.injective = s := by
    refine Affine.Simplex.ext fun j ↦ ?_
    change F (F.symm (s.points j)) = s.points j
    exact F.apply_symm_apply (s.points j)
  have hnorm_eq : ‖interpProjector s (F '' unitBall n) hsE‖ =
      ‖interpProjector s₀ (unitBall n) hs₀B‖ := by
    have hinv := opNorm_interpProjector_map_affineEquiv s₀ (isCompact_closedBall 0 1) hs₀B F
    have hcongr : ‖interpProjector (s₀.map F.toAffineMap F.injective) (F '' unitBall n)
        (fun j ↦ ⟨s₀.points j, hs₀B j, rfl⟩)‖ =
        ‖interpProjector s (F '' unitBall n) hsE‖ := by
      simp only [hmap]
    rw [← hcongr]
    exact hinv
  rw [hnorm_eq]
  exact opNorm_interpProjector_ball_ge_legendreInv hn s₀ hs₀B

end Papers.arxiv_2105_07700
