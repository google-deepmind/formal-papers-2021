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

public import Papers.arxiv_2105_07700.VolumeConstants

/-!
# Extremal Property of a Regular Simplex Inscribed into a Ball

Section 4 of Mikhail Nevskii, *On Properties of a Regular Simplex Inscribed into a Ball*
(`arXiv:2105.07700`): conjectures `(H1)` and `(H2)` on the boundary ray-intersection points of
the minimal ellipsoid $E$ of a simplex $S \subset B_n$, Theorem 4 proving `(H1)` for $m = 1$,
the minimal projector norm $\theta_n(B_n)$, Theorem 5 reducing $\theta_n(B_n) = \|P'\|_{B_n}$ to
`(H1)` at $m = k(n)$, Corollary 3 establishing $\theta_n(B_n) = \|P'\|_{B_n}$ for $1 \le n \le 4$,
and the invariance remark for an arbitrary Euclidean ball $B(x^{(0)}; R)$.

## Main declarations

* `minimalEllipsoidRayPoint`, `minimalEllipsoidRayPoint_spec`: the intersection point $y \in
  \partial E$ of the ray from the face centroid $g$ through the complementary face centroid $h$.
* `ConjectureH1`, `ConjectureH2`: Nevskii's conjectures `(H1)` and `(H2)`.
* `theorem_4_conjectureH1_one` (Theorem 4): `(H1)` holds for $m = 1$.
* `minimalProjectorNorm`: $\theta_n(\Omega)$, the infimum of $\|P\|_\Omega$ over all
  nondegenerate $n$-simplices with vertices in $\Omega$.
* `theorem_5_minimal_norm_of_conjectureH1` (Theorem 5): if `(H1)` holds for $m = k(n)$, then
  $\theta_n(B_n) = \|P'\|_{B_n}$.
* `corollary_3_minimal_norm_le_four` (Corollary 3): $\theta_n(B_n) = \|P'\|_{B_n}$ for
  $1 \le n \le 4$.
* `minimalProjectorNorm_closedBall_of_conjectureH1`, `minimalProjectorNorm_closedBall_le_four`:
  arbitrary-ball versions of Theorem 5 and Corollary 3.

## Source correspondence

* Section 4: conjectures `(H1)` and `(H2)`, Theorem 4, $\theta_n(B_n)$, Theorem 5,
  Corollary 3, and the closing remark on replacing $B_n$ by an arbitrary Euclidean ball $B$.

-/

public section

noncomputable section

open Finset MeasureTheory Module Metric
open scoped ENNReal InnerProductSpace Matrix Nat

namespace Papers.arxiv_2105_07700

-- ## Ray-boundary intersection on the minimal ellipsoid and conjectures (H1), (H2)

/-- Given a nondegenerate $n$-simplex $S$ ($n \ge 1$) with minimal ellipsoid $E$ and a vertex
subset $I \subseteq \mathrm{Fin}(n + 1)$, `minimalEllipsoidRayPoint hn s I` is the unique
intersection point $y \in \partial E$ of the ray starting at the face centroid $g$ of $I$ in the
direction of the complementary face centroid $h$ of $I^c$. -/
def minimalEllipsoidRayPoint {n : ℕ} (hn : 1 ≤ n)
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (I : Finset (Fin (n + 1))) : EuclideanSpace ℝ (Fin n) :=
  let s₀ := unitBallRegSimplex n hn
  minimalEllipsoidAff hn s (raySpherePoint 0 (faceCentroid s₀ I) (complFaceCentroid s₀ I) 1)

private lemma minimalEllipsoidAff_faceCentroid {n : ℕ} (hn : 1 ≤ n)
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    {I : Finset (Fin (n + 1))} (hI1 : 1 ≤ I.card) :
    minimalEllipsoidAff hn s (faceCentroid (unitBallRegSimplex n hn) I) = faceCentroid s I := by
  let s₀ := unitBallRegSimplex n hn
  have hk_pos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr hI1
  have hw1 : ∑ j ∈ I, (1 / (I.card : ℝ)) = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, div_self hk_pos.ne']
  let w : Fin (n + 1) → ℝ := fun j ↦ if j ∈ I then 1 / (I.card : ℝ) else 0
  have hw_all : ∑ j : Fin (n + 1), w j = 1 := by
    simp only [w, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, hw1]
  have hcomb₀ : Finset.univ.affineCombination ℝ s₀.points w = faceCentroid s₀ I := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_all]
    simp only [w, ite_smul, zero_smul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter, faceCentroid_def, Finset.smul_sum]
  have hcomb : Finset.univ.affineCombination ℝ s.points w = faceCentroid s I := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_all]
    simp only [w, ite_smul, zero_smul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter, faceCentroid_def, Finset.smul_sum]
  rw [← hcomb₀, ← hcomb]
  change (minimalEllipsoidAff hn s).toAffineMap (Finset.univ.affineCombination ℝ s₀.points w) = _
  rw [Finset.univ.map_affineCombination _ _ hw_all (minimalEllipsoidAff hn s).toAffineMap]
  exact congr_arg (fun p ↦ Finset.univ.affineCombination ℝ p w)
    (funext fun j ↦ minimalEllipsoidAff_apply_vertex hn s j)

private lemma minimalEllipsoidAff_complFaceCentroid {n : ℕ} (hn : 1 ≤ n)
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    {I : Finset (Fin (n + 1))} (hIn : I.card ≤ n) :
    minimalEllipsoidAff hn s (complFaceCentroid (unitBallRegSimplex n hn) I) =
      complFaceCentroid s I := by
  let s₀ := unitBallRegSimplex n hn
  have hcompl_card : Iᶜ.card = n + 1 - I.card := by simp [Finset.card_compl]
  have hnk_pos : (0 : ℝ) < ((n + 1 - I.card : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let w : Fin (n + 1) → ℝ := fun j ↦ if j ∈ Iᶜ then 1 / ((n + 1 - I.card : ℕ) : ℝ) else 0
  have hw_all : ∑ j : Fin (n + 1), w j = 1 := by
    simp only [w, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, hcompl_card, nsmul_eq_mul, mul_one_div, div_self hnk_pos.ne']
  have hcomb₀ : Finset.univ.affineCombination ℝ s₀.points w = complFaceCentroid s₀ I := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_all]
    simp only [w, ite_smul, zero_smul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter, complFaceCentroid_def, Finset.smul_sum]
  have hcomb : Finset.univ.affineCombination ℝ s.points w = complFaceCentroid s I := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_all]
    simp only [w, ite_smul, zero_smul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter, complFaceCentroid_def, Finset.smul_sum]
  rw [← hcomb₀, ← hcomb]
  change (minimalEllipsoidAff hn s).toAffineMap (Finset.univ.affineCombination ℝ s₀.points w) = _
  rw [Finset.univ.map_affineCombination _ _ hw_all (minimalEllipsoidAff hn s).toAffineMap]
  exact congr_arg (fun p ↦ Finset.univ.affineCombination ℝ p w)
    (funext fun j ↦ minimalEllipsoidAff_apply_vertex hn s j)

/-- For $1 \le |I| \le n$, `minimalEllipsoidRayPoint hn s I` is the unique point on the boundary
$\partial E$ of the minimal ellipsoid of $S$ lying on the open ray from $g$ through $h$. -/
theorem minimalEllipsoidRayPoint_spec {n : ℕ} (hn : 1 ≤ n)
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    {I : Finset (Fin (n + 1))} (hI1 : 1 ≤ I.card) (hIn : I.card ≤ n) :
    minimalEllipsoidRayPoint hn s I ∈ frontier (minimalEllipsoid hn s) ∧
    (∃ t : ℝ, 0 < t ∧ minimalEllipsoidRayPoint hn s I =
      faceCentroid s I + t • (complFaceCentroid s I - faceCentroid s I)) ∧
    (∀ y : EuclideanSpace ℝ (Fin n),
      y ∈ frontier (minimalEllipsoid hn s) →
      (∃ t : ℝ, 0 < t ∧ y = faceCentroid s I + t • (complFaceCentroid s I - faceCentroid s I)) →
      y = minimalEllipsoidRayPoint hn s I) := by
  let F := minimalEllipsoidAff hn s
  let s₀ := unitBallRegSimplex n hn
  have hreg₀ := isRegularInscribedSimplex_unitBallRegSimplex hn
  have hs₀B : ∀ j : Fin (n + 1), s₀.points j ∈ unitBall n :=
    fun j ↦ hreg₀.vertex_mem_closedBall j
  have hspec₀ := raySpherePoint_spec s₀ zero_lt_one hreg₀.centroid_eq hs₀B hI1 hIn
  have himg_front : F '' frontier (unitBall n) = frontier (minimalEllipsoid hn s) :=
    F.toContinuousAffineEquiv.toHomeomorph.image_frontier _
  have hfront_ball : frontier (unitBall n) = Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [unitBall_def, frontier_closedBall (0 : EuclideanSpace ℝ (Fin n)) one_ne_zero]
  have hFg := minimalEllipsoidAff_faceCentroid hn s hI1
  have hFh := minimalEllipsoidAff_complFaceCentroid hn s hIn
  refine ⟨?_, ?_, ?_⟩
  · rw [← himg_front, hfront_ball]
    exact ⟨raySpherePoint 0 (faceCentroid s₀ I) (complFaceCentroid s₀ I) 1, hspec₀.1, rfl⟩
  · obtain ⟨t, ht_pos, ht_eq⟩ := hspec₀.2.1
    refine ⟨t, ht_pos, ?_⟩
    dsimp only [minimalEllipsoidRayPoint]
    rw [ht_eq, ← hFg, ← hFh]
    have hlin : F (complFaceCentroid s₀ I) - F (faceCentroid s₀ I) =
        F.linear (complFaceCentroid s₀ I - faceCentroid s₀ I) := by
      simpa [vsub_eq_sub] using (AffineMap.linear_apply_vsub F.toAffineMap _ _).symm
    rw [hlin]
    have hmap : F (faceCentroid s₀ I + t • (complFaceCentroid s₀ I - faceCentroid s₀ I)) =
        t • F.linear (complFaceCentroid s₀ I - faceCentroid s₀ I) + F (faceCentroid s₀ I) := by
      simpa [vadd_eq_add, map_smul,
        add_comm (t • (complFaceCentroid s₀ I - faceCentroid s₀ I))] using
        F.map_vadd (faceCentroid s₀ I) (t • (complFaceCentroid s₀ I - faceCentroid s₀ I))
    rw [hmap, add_comm]
  · intro y hy_front ⟨t, ht_pos, hy_eq⟩
    let u : EuclideanSpace ℝ (Fin n) := F.symm y
    have hu_sph : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rw [← himg_front, hfront_ball] at hy_front
      obtain ⟨u', hu', hFu'⟩ := hy_front
      have : u = u' := F.symm_apply_eq.mpr hFu'.symm
      rwa [this]
    have hu_ray : u = faceCentroid s₀ I + t • (complFaceCentroid s₀ I - faceCentroid s₀ I) := by
      apply F.injective
      have hFu : F u = y := F.apply_symm_apply y
      rw [hFu, hy_eq, ← hFg, ← hFh]
      have hlin : F (complFaceCentroid s₀ I) - F (faceCentroid s₀ I) =
          F.linear (complFaceCentroid s₀ I - faceCentroid s₀ I) := by
        simpa [vsub_eq_sub] using (AffineMap.linear_apply_vsub F.toAffineMap _ _).symm
      rw [hlin]
      have hmap : F (faceCentroid s₀ I + t • (complFaceCentroid s₀ I - faceCentroid s₀ I)) =
          t • F.linear (complFaceCentroid s₀ I - faceCentroid s₀ I) + F (faceCentroid s₀ I) := by
        simpa [vadd_eq_add, map_smul,
          add_comm (t • (complFaceCentroid s₀ I - faceCentroid s₀ I))] using
          F.map_vadd (faceCentroid s₀ I) (t • (complFaceCentroid s₀ I - faceCentroid s₀ I))
      rw [hmap, add_comm]
    have hu_eq := hspec₀.2.2 u hu_sph ⟨t, ht_pos, hu_ray⟩
    calc y = F u := (F.apply_symm_apply y).symm
      _ = minimalEllipsoidRayPoint hn s I := congr_arg F hu_eq

private lemma le_of_two_mul_le {m n : ℕ} (hm2 : 2 * m ≤ n) : m ≤ n := by omega

/-- **Conjecture `(H1)`** (Section 4): For a given $1 \le m \le n / 2$ and any nondegenerate
$n$-simplex $S \subset B_n$, there exists a subset $I$ of $m$ vertices of $S$ such that the
intersection point $y \in \partial E$ of the ray from the face centroid $g$ through the
complementary face centroid $h$ with the boundary of the minimal ellipsoid $E$ of $S$ lies in
$B_n$. -/
def ConjectureH1 (n m : ℕ) : Prop :=
  ∀ (hm1 : 1 ≤ m) (hm2 : 2 * m ≤ n)
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n),
    (∀ j : Fin (n + 1), s.points j ∈ unitBall n) →
    ∃ I : Finset (Fin (n + 1)), I.card = m ∧
      ∃ y ∈ frontier (minimalEllipsoid
          (Nat.le_trans hm1 (Nat.le_trans (Nat.le_mul_of_pos_left m two_pos) hm2)) s),
        (∃ t : ℝ, 0 < t ∧
          y = faceCentroid s I + t • (complFaceCentroid s I - faceCentroid s I)) ∧
        y ∈ unitBall n

/-- **Conjecture `(H2)`** (Section 4): Conjecture `(H1)` holds for all $1 \le m \le n / 2$. -/
def ConjectureH2 (n : ℕ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → 2 * m ≤ n → ConjectureH1 n m

/-- Definitional unfolding of `ConjectureH2`. -/
theorem ConjectureH2_def (n : ℕ) :
    ConjectureH2 n = (∀ m : ℕ, 1 ≤ m → 2 * m ≤ n → ConjectureH1 n m) := by
  unfold ConjectureH2; rfl

/-- Equivalence between `ConjectureH1 n m` and membership of `minimalEllipsoidRayPoint` in
`unitBall n`. -/
theorem conjectureH1_iff_rayPoint (n m : ℕ) :
    ConjectureH1 n m ↔
      (∀ (hm1 : 1 ≤ m) (hm2 : 2 * m ≤ n)
        (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n),
        (∀ j : Fin (n + 1), s.points j ∈ unitBall n) →
        ∃ I : Finset (Fin (n + 1)), I.card = m ∧
          minimalEllipsoidRayPoint
            (Nat.le_trans hm1 (Nat.le_trans (Nat.le_mul_of_pos_left m two_pos) hm2)) s I ∈
            unitBall n) := by
  constructor
  · intro h hm1 hm2 s hsB
    rcases h hm1 hm2 s hsB with ⟨I, hI, y, hy_front, hy_ray, hy_ball⟩
    have hy_eq := (minimalEllipsoidRayPoint_spec
      (Nat.le_trans hm1 (Nat.le_trans (Nat.le_mul_of_pos_left m two_pos) hm2)) s
      (hI.symm ▸ hm1) (hI.symm ▸ le_of_two_mul_le hm2)).2.2 y hy_front hy_ray
    exact ⟨I, hI, hy_eq ▸ hy_ball⟩
  · intro h hm1 hm2 s hsB
    rcases h hm1 hm2 s hsB with ⟨I, hI, hy_ball⟩
    have hspec := minimalEllipsoidRayPoint_spec
      (Nat.le_trans hm1 (Nat.le_trans (Nat.le_mul_of_pos_left m two_pos) hm2)) s
      (hI.symm ▸ hm1) (hI.symm ▸ le_of_two_mul_le hm2)
    exact ⟨I, hI, minimalEllipsoidRayPoint
      (Nat.le_trans hm1 (Nat.le_trans (Nat.le_mul_of_pos_left m two_pos) hm2)) s I,
      hspec.1, hspec.2.1, hy_ball⟩

-- ## Theorem 4: Proof of (H1) for m = 1

/-- **Theorem 4**: For $m = 1$, conjecture `(H1)` holds true. -/
theorem theorem_4_conjectureH1_one (n : ℕ) : ConjectureH1 n 1 := by
  intro _ hn2 s hsB
  have hn : 1 ≤ n := by omega
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := hn1_pos.ne'
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  let c : EuclideanSpace ℝ (Fin n) := FiniteElement.simplexBarycenter s
  have hc_sum : ∑ j : Fin (n + 1), s.points j = ((n : ℝ) + 1) • c := by
    dsimp only [c]
    rw [FiniteElement.simplexBarycenter_eq_sum s, smul_smul, mul_inv_cancel₀ hn1_ne, one_smul]
  -- There exists a vertex `x^{(j)}` satisfying `⟪c, x^{(j)} - c⟫_ℝ ≥ 0`
  have hex_j : ∃ j : Fin (n + 1), 0 ≤ ⟪c, s.points j - c⟫_ℝ := by
    by_contra hneg
    push Not at hneg
    have hsum_neg : ∑ j : Fin (n + 1), ⟪c, s.points j - c⟫_ℝ < 0 :=
      Finset.sum_neg (fun j _ ↦ hneg j) Finset.univ_nonempty
    have hsum_zero : ∑ j : Fin (n + 1), ⟪c, s.points j - c⟫_ℝ = 0 := by
      rw [← inner_sum]
      have hdiff : ∑ j : Fin (n + 1), (s.points j - c) = 0 := by
        rw [Finset.sum_sub_distrib, hc_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℝ (n + 1) c, Nat.cast_add, Nat.cast_one, sub_self]
      rw [hdiff, inner_zero_right]
    linarith
  obtain ⟨j, hj_inner⟩ := hex_j
  let I : Finset (Fin (n + 1)) := {j}
  have hI : I.card = 1 := Finset.card_singleton j
  let y : EuclideanSpace ℝ (Fin n) := (2 : ℝ) • c - s.points j
  -- Show `y = 2c - x^{(j)}` lies on the ray from `g = x^{(j)}` through `h`
  have hg_eq : faceCentroid s I = s.points j := by
    simp [faceCentroid_def, I]
  have hh_eq : complFaceCentroid s I =
      (1 / (n : ℝ)) • (((n : ℝ) + 1) • c - s.points j) := by
    have hsub_card : n + 1 - I.card = n := by rw [hI]; omega
    have hsum_compl : ∑ i ∈ Iᶜ, s.points i = ((n : ℝ) + 1) • c - s.points j := by
      have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin (n + 1))) s.points
        (Finset.mem_univ j)
      have herase : Finset.univ.erase j = Iᶜ := by ext i; simp [I]
      rw [herase, hc_sum] at h1
      exact eq_sub_of_add_eq' h1
    simp only [complFaceCentroid_def, hsum_compl, one_div]
    rw [hsub_card]
  have hy_ray : ∃ t : ℝ, 0 < t ∧
      y = faceCentroid s I + t • (complFaceCentroid s I - faceCentroid s I) := by
    refine ⟨2 * (n : ℝ) / ((n : ℝ) + 1), by positivity, ?_⟩
    rw [hg_eq, hh_eq]
    dsimp only [y]
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hn_ne, hn1_ne]
    ring
  -- Show `y ∈ frontier (minimalEllipsoid hn s)` via central reflection `u ↦ -u` on `unitBall n`
  have hy_front : y ∈ frontier (minimalEllipsoid hn s) := by
    let F := minimalEllipsoidAff hn s
    let s₀ := unitBallRegSimplex n hn
    have hreg₀ := isRegularInscribedSimplex_unitBallRegSimplex hn
    obtain ⟨_, hnorm₀, _, _⟩ := isRegularInscribedSimplex_iff.mp hreg₀
    have hc_eq : F 0 = c := minimalEllipsoid_center_eq_centroid hn s
    have hy_F : y = F (-s₀.points j) := by
      have hF_neg : F (-s₀.points j) - F 0 = -(F (s₀.points j) - F 0) := by
        have h1 := F.map_vadd 0 (-s₀.points j)
        have h2 := F.map_vadd 0 (s₀.points j)
        simp only [vadd_eq_add, add_zero, map_neg] at h1 h2
        rw [h1, h2]
        module
      rw [hc_eq, minimalEllipsoidAff_apply_vertex hn s j] at hF_neg
      dsimp only [y]
      calc (2 : ℝ) • c - s.points j
          = -(s.points j - c) + c := by module
        _ = (F (-s₀.points j) - c) + c := by rw [← hF_neg]
        _ = F (-s₀.points j) := by module
    have himg_front : F '' frontier (unitBall n) = frontier (minimalEllipsoid hn s) :=
      F.toContinuousAffineEquiv.toHomeomorph.image_frontier _
    have hfront_ball : frontier (unitBall n) = Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rw [unitBall_def, frontier_closedBall (0 : EuclideanSpace ℝ (Fin n)) one_ne_zero]
    rw [← himg_front, hfront_ball]
    refine ⟨-s₀.points j, ?_, hy_F.symm⟩
    simp only [Metric.mem_sphere, dist_zero_right, norm_neg]
    simpa using hnorm₀ j
  -- Show `y ∈ unitBall n`, i.e. `‖2c - x^{(j)}‖ ≤ 1`
  have hy_ball : y ∈ unitBall n := by
    rw [unitBall_def, Metric.mem_closedBall, dist_zero_right]
    have hx_norm : ‖s.points j‖ ≤ 1 := by
      simpa [unitBall_def, dist_zero_right] using hsB j
    have hy_sq : ‖y‖ ^ 2 ≤ 1 := by
      dsimp only [y]
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq]
      have hcomm : ⟪s.points j, c⟫_ℝ = ⟪c, s.points j⟫_ℝ := real_inner_comm _ _
      have hself_j : ⟪s.points j, s.points j⟫_ℝ = ‖s.points j‖ ^ 2 := real_inner_self_eq_norm_sq _
      have hself_c : ⟪c, c⟫_ℝ = ‖c‖ ^ 2 := real_inner_self_eq_norm_sq _
      have hinner_diff : ⟪c, s.points j - c⟫_ℝ = ⟪c, s.points j⟫_ℝ - ⟪c, c⟫_ℝ :=
        inner_sub_right c (s.points j) c
      rw [hcomm, hself_j]
      nlinarith [norm_nonneg (s.points j), hinner_diff, hself_c]
    nlinarith [norm_nonneg y]
  exact ⟨I, hI, y, hy_front, hy_ray, hy_ball⟩

-- ## Minimal projector norm $\theta_n$, Theorem 5, and Corollary 3

/-- The minimal norm $\theta_n(\Omega)$ of a linear interpolation projector
$P : C(\Omega) \to \Pi_1(\mathbb{R}^n)$ with nodes at the vertices of a nondegenerate
$n$-simplex $S \subset \Omega$. -/
def minimalProjectorNorm {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsCompact Ω) : ℝ :=
  let : CompactSpace Ω := isCompact_iff_compactSpace.mp hΩ
  sInf {r : ℝ | ∃ (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (hs : ∀ j : Fin (n + 1), s.points j ∈ Ω),
    r = ‖interpProjector s Ω hs‖}

/-- Definitional unfolding of `minimalProjectorNorm`. -/
theorem minimalProjectorNorm_def {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsCompact Ω) :
    minimalProjectorNorm Ω hΩ =
      let : CompactSpace Ω := isCompact_iff_compactSpace.mp hΩ
      sInf {r : ℝ | ∃ (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
        (hs : ∀ j : Fin (n + 1), s.points j ∈ Ω),
        r = ‖interpProjector s Ω hs‖} := by
  unfold minimalProjectorNorm; rfl

/-- **Theorem 5**: Suppose conjecture `(H1)` holds for
$m = k(n)$ (with $n \ge 1$). Then $\theta_n(B_n) = \|P'\|_{B_n}$, where $P'$ is the interpolation
projector with nodes at the vertices of a regular simplex $S'$ inscribed into $B_n$. -/
theorem theorem_5_minimal_norm_of_conjectureH1 {n : ℕ} (hn : 1 ≤ n)
    (hH1 : ConjectureH1 n (kIndex n))
    {s' : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n}
    (hs' : IsRegularInscribedSimplex s' 0 1)
    (hs'B : ∀ j : Fin (n + 1), s'.points j ∈ unitBall n) :
    let : CompactSpace (unitBall n) := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
    minimalProjectorNorm (unitBall n) (isCompact_closedBall 0 1) =
      ‖interpProjector s' (unitBall n) hs'B‖ := by
  intro _
  let hcompB : IsCompact (unitBall n) := isCompact_closedBall 0 1
  let S_norms : Set ℝ := {r : ℝ | ∃ (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (hs : ∀ j : Fin (n + 1), s.points j ∈ unitBall n),
    r = ‖interpProjector s (unitBall n) hs‖}
  have hbdd : BddBelow S_norms := by
    refine ⟨0, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact norm_nonneg _
  have hne : S_norms.Nonempty := ⟨‖interpProjector s' (unitBall n) hs'B‖, ⟨s', hs'B, rfl⟩⟩
  refine le_antisymm ?_ ?_
  · exact csInf_le hbdd ⟨s', hs'B, rfl⟩
  · refine le_csInf hne ?_
    rintro _ ⟨s, hsB, rfl⟩
    -- Distinguish `n = 1` (where `k(1) = 1` and `‖P'\|_{B_1} = 1 ≤ ‖P\|_{B_1}`) from `n ≥ 2`
    rcases eq_or_lt_of_le hn with rfl | hn2
    · have hnorm_reg1 : ‖interpProjector s' (unitBall 1) hs'B‖ = 1 := by
        have hreg1 := opNorm_interpProjector_regularSimplex le_rfl hs' hs'B
        have ha1 : aIndex 1 = 0 := by
          rw [aIndex_def]
          have hpos : ((0 : ℤ) : ℝ) ≤ ((1 : ℕ) + 1 : ℝ) / 2 - Real.sqrt ((1 : ℕ) + 1 : ℝ) / 2 := by
            have hs : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
            norm_num; linarith
          have hlt : ((1 : ℕ) + 1 : ℝ) / 2 - Real.sqrt ((1 : ℕ) + 1 : ℝ) / 2 <
              ((0 : ℤ) + 1 : ℝ) := by
            norm_num [Real.sqrt_nonneg 2]
          rw [Int.floor_eq_iff.mpr ⟨hpos, hlt⟩]; rfl
        rw [ha1] at hreg1
        simp only [psi_def] at hreg1
        have habs0 : |(1 : ℝ) - 2 * 0 / (1 + 1)| = 1 := by norm_num
        have habs1 : |(1 : ℝ) - 2 * (0 + 1) / (1 + 1)| = 0 := by
          rw [show (1 : ℝ) - 2 * (0 + 1) / (1 + 1) = 0 by norm_num, abs_zero]
        norm_num [habs0, habs1] at hreg1
        exact hreg1
      rw [hnorm_reg1, opNorm_interpProjector_eq_sSup s hcompB hsB]
      have h0_mem : s.points 0 ∈ unitBall 1 := hsB 0
      have hle_sup := le_csSup (hcompB.image (continuous_lebesgueFun s)).bddAbove
        ⟨s.points 0, h0_mem, rfl⟩
      have hval0 : lebesgueFun s (s.points 0) = 1 := by
        rw [lebesgueFun_def]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 2)),
          lagrangePoly_apply_self, abs_one]
        have herase : ∑ j ∈ Finset.univ.erase (0 : Fin 2), |lagrangePoly s j (s.points 0)| = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          rw [lagrangePoly_apply_ne s (Finset.ne_of_mem_erase hj), abs_zero]
        rw [herase, add_zero]
      linarith
    · have hk1 : 1 ≤ kIndex n := one_le_kIndex hn
      have hk2 : 2 * kIndex n ≤ n := two_mul_kIndex_le hn2
      rcases hH1 hk1 hk2 s hsB with ⟨I, hI, y, hy_front, hy_ray, hy_ball⟩
      let : CompactSpace (minimalEllipsoid hn s) :=
        isCompact_iff_compactSpace.mp (minimalEllipsoid_isCompact hn s)
      have hsE : ∀ j : Fin (n + 1), s.points j ∈ minimalEllipsoid hn s := by
        intro j
        exact simplex_closedInterior_subset_minimalEllipsoid hn s
          (Affine.Simplex.point_mem_closedInterior s j)
      have hcor1' : ‖interpProjector s (minimalEllipsoid hn s) hsE‖ =
          ‖interpProjector s' (unitBall n) hs'B‖ :=
        corollary_1_norm_minimalEllipsoid hn s hs' hsE hs'B
      have hrem := remark_max_points_minimalEllipsoid hn s hsE hI hy_front hy_ray
      rw [← hcor1', ← hrem, opNorm_interpProjector_eq_sSup s hcompB hsB]
      exact le_csSup (hcompB.image (continuous_lebesgueFun s)).bddAbove ⟨y, hy_ball, rfl⟩

/-- **Corollary 3**: If $1 \le n \le 4$, then $\theta_n(B_n) = \|P'\|_{B_n}$. -/
theorem corollary_3_minimal_norm_le_four {n : ℕ} (hn1 : 1 ≤ n) (hn4 : n ≤ 4)
    {s' : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n}
    (hs' : IsRegularInscribedSimplex s' 0 1)
    (hs'B : ∀ j : Fin (n + 1), s'.points j ∈ unitBall n) :
    let : CompactSpace (unitBall n) := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
    minimalProjectorNorm (unitBall n) (isCompact_closedBall 0 1) =
      ‖interpProjector s' (unitBall n) hs'B‖ := by
  intro _
  have hH1 : ConjectureH1 n (kIndex n) := by
    rw [kIndex_eq_one_of_le_four hn1 hn4]
    exact theorem_4_conjectureH1_one n
  exact theorem_5_minimal_norm_of_conjectureH1 hn1 hH1 hs' hs'B

-- ## Arbitrary Euclidean ball remark (Section 4, closing remark)

/-- Invariance of `minimalProjectorNorm` on a Euclidean ball $B(x^{(0)}; R)$ ($R > 0$) under
affine rescaling from $B_n$. -/
theorem minimalProjectorNorm_closedBall_eq_unitBall {n : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) :
    minimalProjectorNorm (Metric.closedBall x₀ R) (isCompact_closedBall x₀ R) =
      minimalProjectorNorm (unitBall n) (isCompact_closedBall 0 1) := by
  let hcompB : IsCompact (unitBall n) := isCompact_closedBall 0 1
  let hcompR : IsCompact (Metric.closedBall x₀ R) := isCompact_closedBall x₀ R
  let : CompactSpace (unitBall n) := isCompact_iff_compactSpace.mp hcompB
  let : CompactSpace (Metric.closedBall x₀ R) := isCompact_iff_compactSpace.mp hcompR
  let F : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun x ↦ x₀ + R • x
      invFun := fun y ↦ R⁻¹ • (y - x₀)
      left_inv := fun x ↦ by simp [smul_smul, inv_mul_cancel₀ hR.ne']
      right_inv := fun y ↦ by simp [smul_smul, mul_inv_cancel₀ hR.ne']
      linear := LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin n)) R hR.ne'
      map_vadd' := fun p v ↦ by
        simp only [vadd_eq_add, LinearEquiv.smulOfNeZero_apply]
        change x₀ + R • (v + p) = R • v + (x₀ + R • p)
        rw [smul_add]
        abel }
  have hF_ball : F '' unitBall n = Metric.closedBall x₀ R := by
    ext y
    simp only [Set.mem_image, unitBall_def, Metric.mem_closedBall, dist_eq_norm]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : ‖x‖ ≤ 1 := by simpa using hx
      have hFx : F x - x₀ = R • x := by simp [F]
      rw [hFx, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
      exact mul_le_of_le_one_right hR.le hx'
    · intro hy
      refine ⟨R⁻¹ • (y - x₀), ?_, ?_⟩
      · rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
        calc R⁻¹ * ‖y - x₀‖ ≤ R⁻¹ * R := mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hR.le)
          _ = 1 := inv_mul_cancel₀ hR.ne'
      · simp [F, smul_smul, mul_inv_cancel₀ hR.ne']
  simp only [minimalProjectorNorm]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨s, hs, rfl⟩
    let s₀ := s.map F.symm.toAffineMap F.symm.injective
    have hs₀ : ∀ j : Fin (n + 1), s₀.points j ∈ unitBall n := by
      intro j
      have hmem : F (s₀.points j) ∈ F '' unitBall n := by
        rw [hF_ball]
        have hpt : F (s₀.points j) = s.points j := F.apply_symm_apply (s.points j)
        rw [hpt]
        exact hs j
      obtain ⟨u, hu, hFu⟩ := hmem
      rwa [F.injective hFu] at hu
    refine ⟨s₀, hs₀, ?_⟩
    have hmap : s₀.map F.toAffineMap F.injective = s := by
      refine Affine.Simplex.ext fun j ↦ ?_
      exact F.apply_symm_apply (s.points j)
    rw [opNorm_interpProjector_eq_sSup s hcompR hs,
      opNorm_interpProjector_eq_sSup s₀ hcompB hs₀]
    congr 1
    ext v
    simp only [Set.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [← hF_ball] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      refine ⟨x, hx, ?_⟩
      simp only [lebesgueFun_def]
      refine Finset.sum_congr rfl fun j _ ↦ congr_arg abs ?_
      have hlag := lagrangePoly_map_affineEquiv s₀ F j x
      rw [hmap] at hlag
      exact hlag.symm
    · rintro ⟨x, hx, rfl⟩
      refine ⟨F x, hF_ball ▸ ⟨x, hx, rfl⟩, ?_⟩
      simp only [lebesgueFun_def]
      refine Finset.sum_congr rfl fun j _ ↦ congr_arg abs ?_
      have hlag := lagrangePoly_map_affineEquiv s₀ F j x
      rw [hmap] at hlag
      exact hlag
  · rintro ⟨s₀, hs₀, rfl⟩
    let s := s₀.map F.toAffineMap F.injective
    have hs : ∀ j : Fin (n + 1), s.points j ∈ Metric.closedBall x₀ R := by
      intro j
      rw [← hF_ball]
      exact ⟨s₀.points j, hs₀ j, rfl⟩
    refine ⟨s, hs, ?_⟩
    rw [opNorm_interpProjector_eq_sSup s hcompR hs,
      opNorm_interpProjector_eq_sSup s₀ hcompB hs₀]
    congr 1
    ext v
    simp only [Set.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨F x, hF_ball ▸ ⟨x, hx, rfl⟩, ?_⟩
      simp only [lebesgueFun_def]
      exact Finset.sum_congr rfl fun j _ ↦
        congr_arg abs (lagrangePoly_map_affineEquiv s₀ F j x)
    · rintro ⟨y, hy, rfl⟩
      rw [← hF_ball] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      refine ⟨x, hx, ?_⟩
      simp only [lebesgueFun_def]
      exact Finset.sum_congr rfl fun j _ ↦
        congr_arg abs (lagrangePoly_map_affineEquiv s₀ F j x).symm

/-- Arbitrary-ball version of **Theorem 5** (Section 4 closing remark): for any Euclidean ball
$B = B(x^{(0)}; R)$ ($R > 0$) and any regular $n$-simplex $S'$ inscribed in $B$, if `(H1)` holds
for $m = k(n)$, then $\theta_n(B) = \|P'\|_B$. -/
theorem minimalProjectorNorm_closedBall_of_conjectureH1 {n : ℕ} (hn : 1 ≤ n)
    (hH1 : ConjectureH1 n (kIndex n))
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R)
    {s' : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n}
    (hs' : IsRegularInscribedSimplex s' x₀ R)
    (hs'R : ∀ j : Fin (n + 1), s'.points j ∈ Metric.closedBall x₀ R) :
    let : CompactSpace (Metric.closedBall x₀ R) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall x₀ R)
    minimalProjectorNorm (Metric.closedBall x₀ R) (isCompact_closedBall x₀ R) =
      ‖interpProjector s' (Metric.closedBall x₀ R) hs'R‖ := by
  intro _
  let : CompactSpace (unitBall n) := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  have hs₀B : ∀ j : Fin (n + 1), (unitBallRegSimplex n hn).points j ∈ unitBall n :=
    fun j ↦ (isRegularInscribedSimplex_unitBallRegSimplex hn).vertex_mem_closedBall j
  have hreg₀ : ‖interpProjector (unitBallRegSimplex n hn) (unitBall n) hs₀B‖ =
      max (psi n (aIndex n)) (psi n ((aIndex n : ℝ) + 1)) :=
    opNorm_interpProjector_regularSimplex hn (isRegularInscribedSimplex_unitBallRegSimplex hn) hs₀B
  rw [minimalProjectorNorm_closedBall_eq_unitBall x₀ hR,
    theorem_5_minimal_norm_of_conjectureH1 hn hH1
      (isRegularInscribedSimplex_unitBallRegSimplex hn) hs₀B,
    hreg₀, opNorm_interpProjector_regularSimplex hn hs' hs'R]

/-- Arbitrary-ball version of **Corollary 3** (Section 4 closing remark): if $1 \le n \le 4$ and
$B = B(x^{(0)}; R)$ ($R > 0$), then $\theta_n(B) = \|P'\|_B$. -/
theorem minimalProjectorNorm_closedBall_le_four {n : ℕ} (hn1 : 1 ≤ n) (hn4 : n ≤ 4)
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R)
    {s' : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n}
    (hs' : IsRegularInscribedSimplex s' x₀ R)
    (hs'R : ∀ j : Fin (n + 1), s'.points j ∈ Metric.closedBall x₀ R) :
    let : CompactSpace (Metric.closedBall x₀ R) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall x₀ R)
    minimalProjectorNorm (Metric.closedBall x₀ R) (isCompact_closedBall x₀ R) =
      ‖interpProjector s' (Metric.closedBall x₀ R) hs'R‖ := by
  intro _
  have hH1 : ConjectureH1 n (kIndex n) := by
    rw [kIndex_eq_one_of_le_four hn1 hn4]
    exact theorem_4_conjectureH1_one n
  exact minimalProjectorNorm_closedBall_of_conjectureH1 hn1 hH1 hR hs' hs'R

end Papers.arxiv_2105_07700
