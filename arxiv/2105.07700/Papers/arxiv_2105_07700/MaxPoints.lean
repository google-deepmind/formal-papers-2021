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

public import Papers.arxiv_2105_07700.ProjectorNorm

/-!
# Maximum Points of the Lebesgue Function and Maximal Parallel Segments

Section 2 of Mikhail Nevskii, *On Properties of a Regular Simplex Inscribed into a Ball*
(`arXiv:2105.07700`): characterization of the $N = \binom{n+1}{k(n)}$ boundary points $y \in
\partial B$ maximizing $\lambda(x) = \sum_{j=1}^{n+1} |\lambda_j(x)|$ for a regular simplex
inscribed in a Euclidean ball $B$ (Theorem 1), and the maximal-length property of the segment
$[g, h]$ joining the centroids of complementary faces of any simplex (Theorem 2).

## Main declarations

* `faceCentroid` and `complFaceCentroid`: centers of gravity $g$ and $h$ of a $(k-1)$-face $G$
  and the complementary $(n-k)$-face $H$ of an $n$-simplex.
* `raySpherePoint`: intersection point $y$ of the ray from $g$ through $h$ with the boundary
  sphere $\partial B(x^{(0)}; R)$.
* `theorem_1_max_points_of_lambda` (Theorem 1): $\lambda(y) = \sum_{j=1}^{n+1} |\lambda_j(y)| =
  \|P\|_B$ for every $(k(n) - 1)$-face of a regular simplex inscribed in $B$.
* `theorem_2_max_length_segment` (Theorem 2): $[g, h]$ has maximal length among all segments in
  $S$ parallel to $h - g$, with facet-endpoint equality characterization.

## Source correspondence

* Section 2: equations (7), (8), (9), (10), Theorem 1, and Theorem 2.

-/

public section

noncomputable section

open Finset Module Metric
open scoped InnerProductSpace

namespace Papers.arxiv_2105_07700

-- ## Face centroids and ray-sphere intersection

/-- The center of gravity $g = \frac{1}{|I|} \sum_{j \in I} x^{(j)}$ of the face of $S$ spanned by
a subset of vertex indices $I \subseteq \mathrm{Fin}(n + 1)$. -/
@[expose] def faceCentroid {n : ℕ} (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (I : Finset (Fin (n + 1))) : EuclideanSpace ℝ (Fin n) :=
  (1 / (I.card : ℝ)) • ∑ j ∈ I, s.points j

/-- Definitional unfolding of `faceCentroid`. -/
theorem faceCentroid_def {n : ℕ} (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (I : Finset (Fin (n + 1))) :
    faceCentroid s I = (1 / (I.card : ℝ)) • ∑ j ∈ I, s.points j :=
  rfl

/-- The center of gravity $h = \frac{1}{n + 1 - |I|} \sum_{j \notin I} x^{(j)}$ of the
complementary face of $S$ containing the vertices not in $I$. -/
@[expose] def complFaceCentroid {n : ℕ} (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (I : Finset (Fin (n + 1))) : EuclideanSpace ℝ (Fin n) :=
  (1 / ((n + 1 - I.card : ℕ) : ℝ)) • ∑ j ∈ Iᶜ, s.points j

/-- Definitional unfolding of `complFaceCentroid`. -/
theorem complFaceCentroid_def {n : ℕ} (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (I : Finset (Fin (n + 1))) :
    complFaceCentroid s I = (1 / ((n + 1 - I.card : ℕ) : ℝ)) • ∑ j ∈ Iᶜ, s.points j :=
  rfl

/-- Barycentric decomposition of the simplex centroid (Section 2, Eq. (8)):
$c = \frac{k}{n + 1} g + \frac{n + 1 - k}{n + 1} h$. -/
theorem centroid_eq_weighted_faceCentroids {n : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    {I : Finset (Fin (n + 1))} (hI1 : 1 ≤ I.card) (hIn : I.card ≤ n) :
    s.centroid = ((I.card : ℝ) / ((n : ℝ) + 1)) • faceCentroid s I +
      (((n : ℝ) + 1 - (I.card : ℝ)) / ((n : ℝ) + 1)) • complFaceCentroid s I := by
  have hk_pos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnk_pos : (0 : ℝ) < ((n + 1 - I.card : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  have hcast : ((n + 1 - I.card : ℕ) : ℝ) = (n : ℝ) + 1 - (I.card : ℝ) := by
    rw [Nat.cast_sub (by omega : I.card ≤ n + 1)]
    push_cast; rfl
  change FiniteElement.simplexBarycenter s = _
  rw [FiniteElement.simplexBarycenter_eq_sum]
  dsimp only [faceCentroid, complFaceCentroid]
  have h1 : ((I.card : ℝ) / ((n : ℝ) + 1)) * (1 / (I.card : ℝ)) = 1 / ((n : ℝ) + 1) := by
    field_simp [hk_pos.ne', hn1_ne]
  have h2 : (((n : ℝ) + 1 - (I.card : ℝ)) / ((n : ℝ) + 1)) *
      (1 / ((n : ℝ) + 1 - (I.card : ℝ))) = 1 / ((n : ℝ) + 1) := by
    rw [← hcast]; field_simp [hnk_pos.ne', hn1_ne]
  rw [smul_smul, smul_smul, hcast, h1, h2, ← smul_add,
    Finset.sum_add_sum_compl I (fun j ↦ s.points j)]
  congr 1; field_simp [hn1_ne]

/-- Barycentric coordinates of `faceCentroid s I` with respect to $S$: $1 / |I|$ for $j \in I$ and
$0$ for $j \notin I$. -/
theorem lagrangePoly_faceCentroid {n : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    {I : Finset (Fin (n + 1))} (hI1 : 1 ≤ I.card) (j : Fin (n + 1)) :
    lagrangePoly s j (faceCentroid s I) = if j ∈ I then (1 / (I.card : ℝ)) else 0 := by
  have hk_pos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr (by omega)
  let w : Fin (n + 1) → ℝ := fun m ↦ if m ∈ I then 1 / (I.card : ℝ) else 0
  have hw1 : ∑ m : Fin (n + 1), w m = 1 := by
    simp only [w, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_one_div, div_self hk_pos.ne']
  have hcomb : Finset.univ.affineCombination ℝ s.points w = faceCentroid s I := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1]
    simp only [w, ite_smul, zero_smul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter, faceCentroid, Finset.smul_sum]
  rw [← hcomb, lagrangePoly_def, FiniteElement.barycentricCoord_def]
  exact (FiniteElement.simplexAffineBasis s).coord_apply_combination_of_mem (Finset.mem_univ j) hw1

/-- Barycentric coordinates of `complFaceCentroid s I` with respect to $S$: $0$ for $j \in I$
and $1 / (n + 1 - |I|)$ for $j \notin I$. -/
theorem lagrangePoly_complFaceCentroid {n : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    {I : Finset (Fin (n + 1))} (hIn : I.card ≤ n) (j : Fin (n + 1)) :
    lagrangePoly s j (complFaceCentroid s I) =
      if j ∈ I then 0 else (1 / ((n + 1 - I.card : ℕ) : ℝ)) := by
  have hcompl_card : Iᶜ.card = n + 1 - I.card := by
    simp [Finset.card_compl]
  have hnk_pos : (0 : ℝ) < ((n + 1 - I.card : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let w : Fin (n + 1) → ℝ := fun m ↦ if m ∈ Iᶜ then 1 / ((n + 1 - I.card : ℕ) : ℝ) else 0
  have hw1 : ∑ m : Fin (n + 1), w m = 1 := by
    simp only [w, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, hcompl_card, nsmul_eq_mul, mul_one_div, div_self hnk_pos.ne']
  have hcomb : Finset.univ.affineCombination ℝ s.points w = complFaceCentroid s I := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1]
    simp only [w, ite_smul, zero_smul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter, complFaceCentroid, Finset.smul_sum]
  rw [← hcomb, lagrangePoly_def, FiniteElement.barycentricCoord_def]
  have heq := (FiniteElement.simplexAffineBasis s).coord_apply_combination_of_mem
    (Finset.mem_univ j) hw1
  exact heq.trans (by by_cases hj : j ∈ I <;> simp [w, hj])

/-- Distance between `faceCentroid s I` and `complFaceCentroid s I` for a regular simplex
inscribed in $B(x^{(0)}; R)$ ($n \ge 1$):
$\|g - h\|^2 = \frac{(n + 1)^2}{n k (n + 1 - k)} R^2$. -/
theorem norm_sq_faceCentroid_sub_complFaceCentroid {n : ℕ} (hn : 1 ≤ n)
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n}
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hs : IsRegularInscribedSimplex s x₀ R)
    {I : Finset (Fin (n + 1))} (hI1 : 1 ≤ I.card) (hIn : I.card ≤ n) :
    ‖faceCentroid s I - complFaceCentroid s I‖ ^ 2 =
      ((n : ℝ) + 1) ^ 2 / ((n : ℝ) * (I.card : ℝ) * ((n : ℝ) + 1 - (I.card : ℝ))) * R ^ 2 := by
  obtain ⟨_, hnorm, _, _⟩ := isRegularInscribedSimplex_iff.mp hs
  have hinner := (hs.edge_sq_and_inner hn).1
  have hcent := hs.centroid_eq
  set k : ℝ := (I.card : ℝ)
  have hk_pos : 0 < k := Nat.cast_pos.mpr (by omega)
  have hnk_pos : 0 < (n : ℝ) + 1 - k := by
    have : k ≤ (n : ℝ) := Nat.cast_le.mpr hIn
    linarith
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  -- Use `c = (k / (n + 1)) • g + ((n + 1 - k) / (n + 1)) • h` and `c = x₀` to express
  -- `g - h = ((n + 1) / (n + 1 - k)) • (g - x₀)`!
  have hrel : faceCentroid s I - complFaceCentroid s I =
      (((n : ℝ) + 1) / ((n : ℝ) + 1 - k)) • (faceCentroid s I - x₀) := by
    have hc := centroid_eq_weighted_faceCentroids s hI1 hIn
    rw [hcent] at hc
    -- `x₀ = (k / (n + 1)) • g + ((n + 1 - k) / (n + 1)) • h`
    have h1 : (((n : ℝ) + 1 - k) / ((n : ℝ) + 1)) •
        (faceCentroid s I - complFaceCentroid s I) = faceCentroid s I - x₀ := by
      calc (((n : ℝ) + 1 - k) / ((n : ℝ) + 1)) • (faceCentroid s I - complFaceCentroid s I)
          = (1 : ℝ) • faceCentroid s I -
              ((k / ((n : ℝ) + 1)) • faceCentroid s I +
                (((n : ℝ) + 1 - k) / ((n : ℝ) + 1)) • complFaceCentroid s I) := by
            rw [smul_sub, ← sub_sub, ← sub_smul]
            congr 1; field_simp [hn1_ne]
        _ = faceCentroid s I - x₀ := by rw [one_smul, ← hc]
    calc faceCentroid s I - complFaceCentroid s I
        = (1 : ℝ) • (faceCentroid s I - complFaceCentroid s I) := (one_smul _ _).symm
      _ = ((((n : ℝ) + 1) / ((n : ℝ) + 1 - k)) *
            (((n : ℝ) + 1 - k) / ((n : ℝ) + 1))) • (faceCentroid s I - complFaceCentroid s I) := by
          congr 1; field_simp [hn1_ne, hnk_pos.ne']
      _ = (((n : ℝ) + 1) / ((n : ℝ) + 1 - k)) • (faceCentroid s I - x₀) := by
          rw [mul_smul, h1]
  -- Now compute `‖faceCentroid s I - x₀‖ ^ 2 = ((n + 1 - k) / (n * k)) * R ^ 2`
  have hg_sq : ‖faceCentroid s I - x₀‖ ^ 2 = (((n : ℝ) + 1 - k) / ((n : ℝ) * k)) * R ^ 2 := by
    have hg_diff : faceCentroid s I - x₀ = (1 / k) • ∑ j ∈ I, (s.points j - x₀) := by
      dsimp only [faceCentroid]
      calc (1 / k) • ∑ j ∈ I, s.points j - x₀
          = (1 / k) • ∑ j ∈ I, s.points j - (1 / k) • (k • x₀) := by
            rw [smul_smul, one_div_mul_cancel hk_pos.ne', one_smul]
        _ = (1 / k) • (∑ j ∈ I, s.points j - ∑ _j ∈ I, x₀) := by
            rw [← smul_sub, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
        _ = (1 / k) • ∑ j ∈ I, (s.points j - x₀) := by
            rw [Finset.sum_sub_distrib]
    rw [hg_diff, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hk_pos), mul_pow,
      ← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [inner_sum]
    have hdiag : ∀ i ∈ I, ∑ j ∈ I, ⟪s.points i - x₀, s.points j - x₀⟫_ℝ =
        ((n + 1 - k) / (n : ℝ)) * R ^ 2 := by
      intro i hi
      rw [← Finset.add_sum_erase _ _ hi, real_inner_self_eq_norm_sq, hnorm i]
      have herase : ∑ j ∈ I.erase i, ⟪s.points i - x₀, s.points j - x₀⟫_ℝ =
          (k - 1) * (-(1 / (n : ℝ)) * R ^ 2) := by
        rw [Finset.sum_congr rfl (fun j hj ↦ hinner i j (Finset.ne_of_mem_erase hj).symm),
          Finset.sum_const, Finset.card_erase_of_mem hi, nsmul_eq_mul,
          Nat.cast_sub hI1, Nat.cast_one]
      rw [herase]
      field_simp [hn_ne]
      ring
    rw [Finset.sum_congr rfl hdiag, Finset.sum_const, nsmul_eq_mul]
    change (1 / k) ^ 2 * (k * (((n + 1 - k) / (n : ℝ)) * R ^ 2)) = _
    field_simp [hk_pos.ne', hn_ne]
  rw [hrel, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by positivity) hnk_pos),
    mul_pow, hg_sq]
  field_simp [hk_pos.ne', hnk_pos.ne', hn_ne]

/-- The point $y = x^{(0)} + \frac{R}{\|h - g\|} (h - g)$ where the ray from $g$ through $h$
intersects the boundary sphere $\partial B(x^{(0)}; R)$ in the direction from $g$ to $h$. -/
@[expose] def raySpherePoint {n : ℕ} (x₀ g h : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  x₀ + (R / ‖h - g‖) • (h - g)

/-- When $x^{(0)} = \frac{k}{n + 1} g + \frac{n + 1 - k}{n + 1} h$ ($1 \le k \le n$, $g \ne h$)
and $R > 0$, `raySpherePoint x₀ g h R` lies on $\partial B(x^{(0)}; R)$, lies on the ray from $g$
in direction $h - g$, and is the unique such intersection point. -/
theorem raySpherePoint_spec {n : ℕ} (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R) (hcent : s.centroid = x₀)
    (hsB : ∀ j : Fin (n + 1), s.points j ∈ Metric.closedBall x₀ R)
    {I : Finset (Fin (n + 1))} (hI1 : 1 ≤ I.card) (hIn : I.card ≤ n) :
    let g := faceCentroid s I
    let h := complFaceCentroid s I
    let y := raySpherePoint x₀ g h R
    y ∈ Metric.sphere x₀ R ∧
    (∃ t : ℝ, 0 < t ∧ y = g + t • (h - g)) ∧
    (∀ z : EuclideanSpace ℝ (Fin n),
      z ∈ Metric.sphere x₀ R → (∃ t : ℝ, 0 < t ∧ z = g + t • (h - g)) → z = y) := by
  intro g h y
  have hgh_ne : h - g ≠ 0 := by
    intro h0
    have hgh : g = h := (sub_eq_zero.mp h0).symm
    obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
    have h1 := lagrangePoly_faceCentroid s hI1 j₀
    have h2 := lagrangePoly_complFaceCentroid s hIn j₀
    simp only [hj₀, ite_true] at h1 h2
    have h12 : (1 / (I.card : ℝ)) = 0 := by
      have hc := congr_arg (lagrangePoly s j₀) hgh
      linarith
    have hk_pos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr (by omega)
    exact (one_div_pos.mpr hk_pos).ne' h12
  have hnorm_pos : 0 < ‖h - g‖ := norm_pos_iff.mpr hgh_ne
  set k : ℝ := (I.card : ℝ)
  have hk_pos : 0 < k := Nat.cast_pos.mpr (by omega)
  have hnk_pos : 0 < (n : ℝ) + 1 - k := by
    have : k ≤ (n : ℝ) := Nat.cast_le.mpr hIn
    linarith
  have hn1_pos : 0 < (n : ℝ) + 1 := by positivity
  have hx₀_g : x₀ - g = (((n : ℝ) + 1 - k) / ((n : ℝ) + 1)) • (h - g) := by
    have hc := centroid_eq_weighted_faceCentroids s hI1 hIn
    rw [hcent] at hc
    have hcoeff : 1 - ((n : ℝ) + 1 - k) / ((n : ℝ) + 1) = k / ((n : ℝ) + 1) := by
      field_simp [hn1_pos.ne']; ring
    calc x₀ - g
        = ((k / ((n : ℝ) + 1)) • g + (((n : ℝ) + 1 - k) / ((n : ℝ) + 1)) • h) -
            (1 : ℝ) • g := by rw [← hc, one_smul]
      _ = (((n : ℝ) + 1 - k) / ((n : ℝ) + 1)) • (h - g) := by
          rw [← hcoeff]
          module
  have hy_sph : y ∈ Metric.sphere x₀ R := by
    rw [Metric.mem_sphere, dist_eq_norm]
    simp only [y, raySpherePoint, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_div,
      abs_of_pos hR, abs_of_pos hnorm_pos]
    exact div_mul_cancel₀ R hnorm_pos.ne'
  have ht_pos : 0 < ((n : ℝ) + 1 - k) / ((n : ℝ) + 1) + R / ‖h - g‖ := by positivity
  have hy_ray : y = g + (((n : ℝ) + 1 - k) / ((n : ℝ) + 1) + R / ‖h - g‖) • (h - g) := by
    calc y = g + (x₀ - g) + (R / ‖h - g‖) • (h - g) := by
          simp [y, raySpherePoint]
      _ = g + (((n : ℝ) + 1 - k) / ((n : ℝ) + 1) + R / ‖h - g‖) • (h - g) := by
          rw [hx₀_g, add_assoc, ← add_smul]
  refine ⟨hy_sph, ⟨_, ht_pos, hy_ray⟩, fun z hz ⟨t, ht, hzt⟩ ↦ ?_⟩
  rw [Metric.mem_sphere, dist_eq_norm] at hz
  have hz_sub : z - x₀ = (t - ((n : ℝ) + 1 - k) / ((n : ℝ) + 1)) • (h - g) := by
    calc z - x₀ = (g + t • (h - g)) - (g + (x₀ - g)) := by rw [hzt]; abel
      _ = t • (h - g) - (x₀ - g) := by abel
      _ = (t - ((n : ℝ) + 1 - k) / ((n : ℝ) + 1)) • (h - g) := by rw [hx₀_g, sub_smul]
  have hnorm_z : |t - ((n : ℝ) + 1 - k) / ((n : ℝ) + 1)| * ‖h - g‖ = R := by
    rw [hz_sub, norm_smul, Real.norm_eq_abs] at hz
    exact hz
  have hdiff_eq : t - ((n : ℝ) + 1 - k) / ((n : ℝ) + 1) = R / ‖h - g‖ := by
    rcases le_or_gt 0 (t - ((n : ℝ) + 1 - k) / ((n : ℝ) + 1)) with hnonneg | hneg
    · rw [abs_of_nonneg hnonneg] at hnorm_z
      exact (eq_div_iff hnorm_pos.ne').mpr hnorm_z
    · exfalso
      rw [abs_of_neg hneg] at hnorm_z
      have h1 : t < ((n : ℝ) + 1 - k) / ((n : ℝ) + 1) := by linarith
      have h2 : (((n : ℝ) + 1 - k) / ((n : ℝ) + 1) - t) * ‖h - g‖ = R := by linarith
      have hg_ball : ‖g - x₀‖ ≤ R := by
        have hg_mem : g ∈ Metric.closedBall x₀ R := by
          dsimp only [g, faceCentroid]
          rw [Finset.smul_sum]
          refine (convex_closedBall x₀ R).sum_mem (fun _ _ ↦ by positivity) ?_
            (fun j _ ↦ hsB j)
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, div_self hk_pos.ne']
        simpa [Metric.mem_closedBall, dist_eq_norm] using hg_mem
      have hg_norm : ‖x₀ - g‖ ≤ R := by rwa [norm_sub_rev]
      rw [hx₀_g, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos hnk_pos hn1_pos)] at hg_norm
      have ht_nonpos : t * ‖h - g‖ ≤ 0 := by nlinarith
      nlinarith [mul_pos ht hnorm_pos]
  rw [hzt, ← sub_add_cancel t (((n : ℝ) + 1 - k) / ((n : ℝ) + 1)), hdiff_eq,
    add_smul, ← add_assoc, add_right_comm g, ← hx₀_g, add_sub_cancel]
  rfl

-- ## Theorem 1: Maximum points of $\lambda(x)$ for a regular inscribed simplex

/-- **Theorem 1** (Eq. (6)): Let $S$ be a regular $n$-simplex inscribed in a
Euclidean ball $B = B(x^{(0)}; R)$ ($n \ge 1$, $R > 0$), and let $k = k(n)$. For any
$(k - 1)$-dimensional face $G$ of $S$ (spanned by $I \subseteq \mathrm{Fin}(n + 1)$ with
$|I| = k$), let $g$ and $h$ be the centers of gravity of $G$ and the complementary $(n - k)$-face
$H$, and let $y$ be the point where the ray from $g$ through $h$ intersects the boundary sphere
$\partial B$. Then
$\lambda(y) = \sum_{j=1}^{n+1} |\lambda_j(y)| = \|P\|_B$. -/
theorem theorem_1_max_points_of_lambda {n : ℕ} (hn : 1 ≤ n)
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n}
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hs : IsRegularInscribedSimplex s x₀ R)
    (hsB : ∀ j : Fin (n + 1), s.points j ∈ Metric.closedBall x₀ R)
    {I : Finset (Fin (n + 1))} (hI : I.card = kIndex n) :
    let g := faceCentroid s I
    let h := complFaceCentroid s I
    let y := raySpherePoint x₀ g h R
    lebesgueFun s y = ‖interpProjector s (Metric.closedBall x₀ R) hsB‖ := by
  intro g h y
  obtain ⟨hR, _, _, _⟩ := isRegularInscribedSimplex_iff.mp hs
  have hcent := hs.centroid_eq
  have hk_ge1 : 1 ≤ I.card := hI ▸ one_le_kIndex hn
  have hk_le_n : I.card ≤ n := by
    rw [hI]
    rcases eq_or_lt_of_le hn with rfl | hn2
    · rw [kIndex_eq_one_of_le_four le_rfl (by omega)]
    · have := two_mul_kIndex_le hn2; omega
  have hy_sph := (raySpherePoint_spec s hR hcent hsB hk_ge1 hk_le_n).1
  have hy_ball : y ∈ Metric.closedBall x₀ R := Metric.sphere_subset_closedBall hy_sph
  let cSign : Fin (n + 1) → ℝ := fun j ↦ if j ∈ I then -1 else 1
  let p : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ :=
    ∑ j : Fin (n + 1), cSign j • lagrangePoly s j
  have hp_apply (z : EuclideanSpace ℝ (Fin n)) :
      p z = ∑ j : Fin (n + 1), cSign j * lagrangePoly s j z := by
    dsimp only [p]
    induction (Finset.univ : Finset (Fin (n + 1))) using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      rfl
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      change cSign a • lagrangePoly s a z + (∑ j ∈ t, cSign j • lagrangePoly s j) z =
        cSign a * lagrangePoly s a z + ∑ j ∈ t, cSign j * lagrangePoly s j z
      rw [smul_eq_mul, ih]
  have hp_g : p g = -1 := by
    rw [hp_apply]
    have hsum_eq : ∑ j : Fin (n + 1), cSign j * lagrangePoly s j g =
        ∑ j : Fin (n + 1), cSign j * (if j ∈ I then 1 / (I.card : ℝ) else 0) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [lagrangePoly_faceCentroid s hk_ge1 j]
    rw [hsum_eq]
    have hk_pos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr (by omega)
    calc ∑ j : Fin (n + 1), cSign j * (if j ∈ I then 1 / (I.card : ℝ) else 0)
        = ∑ j : Fin (n + 1), if j ∈ I then (-1 : ℝ) * (1 / (I.card : ℝ)) else 0 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj : j ∈ I <;> simp [cSign, hj]
      _ = ∑ j ∈ I, (-1 : ℝ) * (1 / (I.card : ℝ)) := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = -1 := by
          rw [Finset.sum_const, nsmul_eq_mul]
          field_simp [hk_pos.ne']
  have hp_h : p h = 1 := by
    rw [hp_apply]
    have hsum_eq : ∑ j : Fin (n + 1), cSign j * lagrangePoly s j h =
        ∑ j : Fin (n + 1), cSign j * (if j ∈ I then 0 else 1 / ((n + 1 - I.card : ℕ) : ℝ)) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [lagrangePoly_complFaceCentroid s hk_le_n j]
    rw [hsum_eq]
    have hnk_pos : (0 : ℝ) < ((n + 1 - I.card : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcompl_card : Iᶜ.card = n + 1 - I.card := by simp [Finset.card_compl]
    calc ∑ j : Fin (n + 1), cSign j * (if j ∈ I then 0 else 1 / ((n + 1 - I.card : ℕ) : ℝ))
        = ∑ j : Fin (n + 1), if j ∉ I then (1 : ℝ) * (1 / ((n + 1 - I.card : ℕ) : ℝ)) else 0 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj : j ∈ I <;> simp [cSign, hj]
      _ = ∑ j ∈ Iᶜ, (1 : ℝ) * (1 / ((n + 1 - I.card : ℕ) : ℝ)) := by
          rw [← Finset.sum_filter]
          have hfilt : (Finset.univ.filter fun j : Fin (n + 1) ↦ j ∉ I) = Iᶜ := by
            ext j; simp
          rw [hfilt]
      _ = 1 := by
          rw [Finset.sum_const, hcompl_card, nsmul_eq_mul]
          field_simp [hnk_pos.ne']
  set k : ℝ := (I.card : ℝ)
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  have hp_x₀ : p x₀ = ((n : ℝ) + 1 - 2 * k) / ((n : ℝ) + 1) := by
    rw [← hcent, centroid_eq_weighted_faceCentroids s hk_ge1 hk_le_n]
    have hline := AffineMap.apply_lineMap p g h (((n : ℝ) + 1 - k) / ((n : ℝ) + 1))
    have hcoeff : 1 - ((n : ℝ) + 1 - k) / ((n : ℝ) + 1) = k / ((n : ℝ) + 1) := by
      field_simp [hn1_ne]; ring
    have hcomb_eq : AffineMap.lineMap g h (((n : ℝ) + 1 - k) / ((n : ℝ) + 1)) =
        (k / ((n : ℝ) + 1)) • g + (((n : ℝ) + 1 - k) / ((n : ℝ) + 1)) • h := by
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, ← hcoeff]
      module
    rw [hcomb_eq, AffineMap.lineMap_apply_ring', hp_g, hp_h] at hline
    rw [hline]
    field_simp [hn1_ne]; ring
  have hgh_ne : h - g ≠ 0 := by
    intro h0
    have hgh : g = h := (sub_eq_zero.mp h0).symm
    have h1 := congr_arg p hgh
    rw [hp_g, hp_h] at h1
    norm_num at h1
  have hnorm_pos : 0 < ‖h - g‖ := norm_pos_iff.mpr hgh_ne
  have hp_y : p y = ((n : ℝ) + 1 - 2 * k) / ((n : ℝ) + 1) + 2 * R / ‖g - h‖ := by
    have hline : p y = p x₀ + (R / ‖h - g‖) * (p h - p g) := by
      have hmap := p.map_vadd x₀ ((R / ‖h - g‖) • (h - g))
      simp only [vadd_eq_add] at hmap
      have hlin_gh : p.linear (h - g) = p h - p g := by
        simpa [vsub_eq_sub] using p.linear_apply_vsub h g
      rw [map_smul, smul_eq_mul, hlin_gh, add_comm] at hmap
      change p (x₀ + (R / ‖h - g‖) • (h - g)) = _
      exact hmap.trans (add_comm _ _)
    rw [hline, hp_x₀, hp_g, hp_h, norm_sub_rev]
    ring
  have hgh_sq : ‖faceCentroid s I - complFaceCentroid s I‖ ^ 2 =
      ((n : ℝ) + 1) ^ 2 / ((n : ℝ) * k * ((n : ℝ) + 1 - k)) * R ^ 2 :=
    norm_sq_faceCentroid_sub_complFaceCentroid hn hs hk_ge1 hk_le_n
  have hnk_pos : 0 < (n : ℝ) + 1 - k := by
    have : k ≤ (n : ℝ) := Nat.cast_le.mpr hk_le_n
    linarith
  have hk_pos : 0 < k := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hratio : 2 * R / ‖g - h‖ =
      2 * Real.sqrt n / ((n : ℝ) + 1) * Real.sqrt (k * ((n : ℝ) + 1 - k)) := by
    have hsq : (2 * R / ‖g - h‖) ^ 2 =
        (2 * Real.sqrt n / ((n : ℝ) + 1) * Real.sqrt (k * ((n : ℝ) + 1 - k))) ^ 2 := by
      rw [div_pow, mul_pow, hgh_sq, mul_pow, div_pow, mul_pow,
        Real.sq_sqrt hn_pos.le, Real.sq_sqrt (mul_nonneg hk_pos.le hnk_pos.le)]
      field_simp [hR.ne', hk_pos.ne', hnk_pos.ne', hn1_ne, hn_pos.ne']
    have h1 : 0 ≤ 2 * R / ‖g - h‖ := by positivity
    have h2 : 0 ≤ 2 * Real.sqrt n / ((n : ℝ) + 1) * Real.sqrt (k * ((n : ℝ) + 1 - k)) := by
      positivity
    nlinarith
  have hp_y_psi : p y = psi n k := by
    rw [hp_y, hratio]
    have habs : |1 - 2 * k / ((n : ℝ) + 1)| = ((n : ℝ) + 1 - 2 * k) / ((n : ℝ) + 1) := by
      have hk_half : k ≤ ((n : ℝ) + 1) / 2 := by
        have := kIndex_le_half_add_one hn
        dsimp only [k]; rw [hI]; exact this
      have hnonneg : 0 ≤ 1 - 2 * k / ((n : ℝ) + 1) := by
        rw [sub_nonneg, div_le_one (by positivity)]; linarith
      rw [abs_of_nonneg hnonneg]
      field_simp [hn1_ne]
    rw [psi_def]
    rw [habs, add_comm]
  have hpsi_norm : psi n k = ‖interpProjector s (Metric.closedBall x₀ R) hsB‖ := by
    rw [opNorm_interpProjector_regularSimplex hn hs hsB]
    dsimp only [k]; rw [hI]
    rw [kIndex_def]
    split_ifs with hge
    · rw [Nat.cast_add, Nat.cast_one, max_eq_right hge]
    · exact (max_eq_left (le_of_not_ge hge)).symm
  have hle1 : p y ≤ lebesgueFun s y := by
    rw [hp_apply, lebesgueFun_def]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    calc cSign j * lagrangePoly s j y
        ≤ |cSign j * lagrangePoly s j y| := le_abs_self _
      _ = |lagrangePoly s j y| := by
        rw [abs_mul]
        have hc_abs : |cSign j| = 1 := by dsimp only [cSign]; split_ifs <;> norm_num
        rw [hc_abs, one_mul]
  have hle2 : lebesgueFun s y ≤ ‖interpProjector s (Metric.closedBall x₀ R) hsB‖ := by
    rw [opNorm_interpProjector_eq_sSup s (isCompact_closedBall x₀ R) hsB]
    exact le_csSup ((isCompact_closedBall x₀ R).image (continuous_lebesgueFun s)).bddAbove
      ⟨y, hy_ball, rfl⟩
  linarith [hp_y_psi, hpsi_norm]

-- ## Theorem 2: Maximal length of the segment $[g, h]$ parallel to $h - g$

/-- Every endpoint of $[g, h]$ lies in the closed simplex $S$, and every $(n-1)$-dimensional
facet $G_j$ of $S$ contains either $g$ (when $j \notin I$) or $h$ (when $j \in I$). -/
theorem faceCentroids_mem_closedInterior_and_facets {n : ℕ} [NeZero n]
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    {I : Finset (Fin (n + 1))} (hI1 : 1 ≤ I.card) (hIn : I.card ≤ n) :
    faceCentroid s I ∈ s.closedInterior ∧
    complFaceCentroid s I ∈ s.closedInterior ∧
    (∀ j : Fin (n + 1),
      faceCentroid s I ∈ (s.faceOpposite j).closedInterior ∨
      complFaceCentroid s I ∈ (s.faceOpposite j).closedInterior) := by
  have hk_pos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnk_pos : (0 : ℝ) < ((n + 1 - I.card : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hg_mem : faceCentroid s I ∈ s.closedInterior := by
    refine ⟨fun j ↦ lagrangePoly s j (faceCentroid s I), sum_lagrangePoly_eq_one s _, fun j ↦ ?_,
      (Finset.affineCombination_eq_linear_combination _ _ _ (sum_lagrangePoly_eq_one s _)).trans
        (sum_lagrangePoly_smul_points_eq s _)⟩
    dsimp only
    rw [lagrangePoly_faceCentroid s hI1 j]
    split_ifs
    · exact ⟨by positivity, (div_le_one hk_pos).mpr (by exact_mod_cast hI1)⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hh_mem : complFaceCentroid s I ∈ s.closedInterior := by
    refine ⟨fun j ↦ lagrangePoly s j (complFaceCentroid s I), sum_lagrangePoly_eq_one s _,
      fun j ↦ ?_,
      (Finset.affineCombination_eq_linear_combination _ _ _ (sum_lagrangePoly_eq_one s _)).trans
        (sum_lagrangePoly_smul_points_eq s _)⟩
    dsimp only
    rw [lagrangePoly_complFaceCentroid s hIn j]
    split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · refine ⟨by positivity, (div_le_one hnk_pos).mpr ?_⟩
      exact_mod_cast (by omega : 1 ≤ n + 1 - I.card)
  refine ⟨hg_mem, hh_mem, fun j ↦ ?_⟩
  by_cases hj : j ∈ I
  · right
    have hcomb : Finset.univ.affineCombination ℝ s.points
        (fun m ↦ lagrangePoly s m (complFaceCentroid s I)) = complFaceCentroid s I :=
      (Finset.affineCombination_eq_linear_combination _ _ _ (sum_lagrangePoly_eq_one s _)).trans
        (sum_lagrangePoly_smul_points_eq s _)
    rw [← hcomb, Affine.Simplex.faceOpposite,
      s.affineCombination_mem_closedInterior_face_iff_nonneg _ (sum_lagrangePoly_eq_one s _)]
    refine ⟨fun m _ ↦ ?_, fun m hm ↦ ?_⟩
    · rw [lagrangePoly_complFaceCentroid s hIn m]
      split_ifs
      · exact le_rfl
      · positivity
    · have hm_eq : m = j := by simpa using hm
      subst hm_eq
      simp [lagrangePoly_complFaceCentroid s hIn m, hj]
  · left
    have hcomb : Finset.univ.affineCombination ℝ s.points
        (fun m ↦ lagrangePoly s m (faceCentroid s I)) = faceCentroid s I :=
      (Finset.affineCombination_eq_linear_combination _ _ _ (sum_lagrangePoly_eq_one s _)).trans
        (sum_lagrangePoly_smul_points_eq s _)
    rw [← hcomb, Affine.Simplex.faceOpposite,
      s.affineCombination_mem_closedInterior_face_iff_nonneg _ (sum_lagrangePoly_eq_one s _)]
    refine ⟨fun m _ ↦ ?_, fun m hm ↦ ?_⟩
    · rw [lagrangePoly_faceCentroid s hI1 m]
      split_ifs
      · positivity
      · exact le_rfl
    · have hm_eq : m = j := by simpa using hm
      subst hm_eq
      simp [lagrangePoly_faceCentroid s hI1 m, hj]

/-- **Theorem 2**: For any nondegenerate $n$-simplex $S$ in
$\mathbb{R}^n$ ($n \ge 1$) and any $1 \le k \le n$, let $g$ and $h$ be the centers of gravity of
a $(k-1)$-face $G$ and the complementary $(n-k)$-face $H$. Then $[g, h]$ is a segment in $S$
of maximal length among all segments $[u, v] \subseteq S$ parallel to $h - g$, and equality
$\|v - u\| = \|h - g\|$ (for $v - u = t(h - g)$ with $t \ge 0$) holds if and only if every
$(n-1)$-dimensional facet of $S$ contains at least one endpoint of $[u, v]$. -/
theorem theorem_2_max_length_segment {n : ℕ} [NeZero n]
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    {I : Finset (Fin (n + 1))} (hI1 : 1 ≤ I.card) (hIn : I.card ≤ n) :
    let g := faceCentroid s I
    let h := complFaceCentroid s I
    segment ℝ g h ⊆ s.closedInterior ∧
    (∀ {u v : EuclideanSpace ℝ (Fin n)} {t : ℝ},
      u ∈ s.closedInterior → v ∈ s.closedInterior → v - u = t • (h - g) →
      dist u v ≤ dist g h) ∧
    (∀ {u v : EuclideanSpace ℝ (Fin n)} {t : ℝ},
      u ∈ s.closedInterior → v ∈ s.closedInterior → 0 ≤ t → v - u = t • (h - g) →
      (dist u v = dist g h ↔ ∀ j : Fin (n + 1),
        u ∈ (s.faceOpposite j).closedInterior ∨ v ∈ (s.faceOpposite j).closedInterior)) := by
  intro g h
  obtain ⟨hg_mem, hh_mem, hfacets⟩ := faceCentroids_mem_closedInterior_and_facets s hI1 hIn
  have hconv : Convex ℝ s.closedInterior := by
    rintro x ⟨wx, hwx1, hwx01, rfl⟩ y ⟨wy, hwy1, hwy01, rfl⟩ a b ha hb hab
    refine ⟨a • wx + b • wy, ?_, fun j ↦ ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hwx1, hwy1, mul_one, hab]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Set.mem_Icc]
      refine ⟨by nlinarith [(hwx01 j).1, (hwy01 j).1], ?_⟩
      nlinarith [(hwx01 j).2, (hwy01 j).2]
    · rw [Finset.affineCombination_eq_linear_combination _ _ _ hwx1,
        Finset.affineCombination_eq_linear_combination _ _ _ hwy1,
        Finset.affineCombination_eq_linear_combination _ _ _ (by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, hwx1, hwy1, mul_one, hab])]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
        Finset.sum_add_distrib, ← Finset.smul_sum]
  have hseg : segment ℝ g h ⊆ s.closedInterior := hconv.segment_subset hg_mem hh_mem
  have hk_pos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnk_pos : (0 : ℝ) < ((n + 1 - I.card : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hgh_ne : h - g ≠ 0 := by
    intro h0
    have hgh : g = h := (sub_eq_zero.mp h0).symm
    obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
    have h1 := congr_arg (lagrangePoly s j₀) hgh
    have h1a := lagrangePoly_faceCentroid s hI1 j₀
    have h1b := lagrangePoly_complFaceCentroid s hIn j₀
    simp only [hj₀, ite_true] at h1a h1b
    rw [h1a, h1b] at h1
    exact (one_div_pos.mpr hk_pos).ne' h1
  have hgh_norm_pos : 0 < ‖h - g‖ := norm_pos_iff.mpr hgh_ne
  have hbary_step : ∀ {u v : EuclideanSpace ℝ (Fin n)} {t : ℝ},
      u ∈ s.closedInterior → v ∈ s.closedInterior → v - u = t • (h - g) →
      (∀ j : Fin (n + 1),
        lagrangePoly s j v - lagrangePoly s j u =
          t * (if j ∈ I then -(1 / (I.card : ℝ)) else 1 / ((n + 1 - I.card : ℕ) : ℝ))) ∧
      |t| ≤ 1 := by
    intro u v t hu hv huv
    obtain ⟨wu, hwu1, hwu01, rfl⟩ := hu
    obtain ⟨wv, hwv1, hwv01, rfl⟩ := hv
    have hlu (j : Fin (n + 1)) : lagrangePoly s j (Finset.univ.affineCombination ℝ s.points wu) =
        wu j :=
      (FiniteElement.simplexAffineBasis s).coord_apply_combination_of_mem (Finset.mem_univ j) hwu1
    have hlv (j : Fin (n + 1)) : lagrangePoly s j (Finset.univ.affineCombination ℝ s.points wv) =
        wv j :=
      (FiniteElement.simplexAffineBasis s).coord_apply_combination_of_mem (Finset.mem_univ j) hwv1
    have hdiff (j : Fin (n + 1)) : wv j - wu j =
        t * (if j ∈ I then -(1 / (I.card : ℝ)) else 1 / ((n + 1 - I.card : ℕ) : ℝ)) := by
      have hlin := (lagrangePoly s j).linear_apply_vsub
        (Finset.univ.affineCombination ℝ s.points wv)
        (Finset.univ.affineCombination ℝ s.points wu)
      have hlin_hg : (lagrangePoly s j).linear (h - g) =
          lagrangePoly s j h - lagrangePoly s j g := by
        simpa [vsub_eq_sub] using (lagrangePoly s j).linear_apply_vsub h g
      simp only [vsub_eq_sub] at hlin
      rw [huv, map_smul, smul_eq_mul, hlin_hg, hlv j, hlu j,
        lagrangePoly_complFaceCentroid s hIn j, lagrangePoly_faceCentroid s hI1 j] at hlin
      rw [← hlin]
      congr 1
      by_cases hj : j ∈ I <;> simp [hj]
    refine ⟨fun j ↦ by rw [hlv j, hlu j]; exact hdiff j, ?_⟩
    have hsum_I : ∑ j ∈ I, (wu j - wv j) = t := by
      have h1 : ∀ j ∈ I, wu j - wv j = t * (1 / (I.card : ℝ)) := by
        intro j hj
        have hd := hdiff j
        simp only [hj, ite_true] at hd
        linarith
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
      field_simp [hk_pos.ne']
    have ht_le1 : t ≤ 1 := by
      calc t = ∑ j ∈ I, (wu j - wv j) := hsum_I.symm
        _ ≤ ∑ j ∈ I, wu j := Finset.sum_le_sum fun j _ ↦ by linarith [(hwv01 j).1]
        _ ≤ ∑ j : Fin (n + 1), wu j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) fun j _ _ ↦ (hwu01 j).1
        _ = 1 := hwu1
    have hneg_t_le1 : -t ≤ 1 := by
      calc -t = ∑ j ∈ I, (wv j - wu j) := by
            rw [← hsum_I, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ ≤ ∑ j ∈ I, wv j := Finset.sum_le_sum fun j _ ↦ by linarith [(hwu01 j).1]
        _ ≤ ∑ j : Fin (n + 1), wv j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) fun j _ _ ↦ (hwv01 j).1
        _ = 1 := hwv1
    exact abs_le.mpr ⟨by linarith, ht_le1⟩
  refine ⟨hseg, fun {u v t} hu hv huv ↦ ?_, fun {u v t} hu hv ht0 huv ↦ ?_⟩
  · obtain ⟨_, habs⟩ := hbary_step hu hv huv
    rw [dist_eq_norm, dist_eq_norm, norm_sub_rev u v, huv, norm_smul, Real.norm_eq_abs,
      norm_sub_rev g h]
    exact mul_le_of_le_one_left (norm_nonneg _) habs
  · obtain ⟨hdiff_bary, habs⟩ := hbary_step hu hv huv
    have hdist_eq : dist u v = dist g h ↔ t = 1 := by
      rw [dist_eq_norm, dist_eq_norm, norm_sub_rev u v, huv, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht0, norm_sub_rev g h]
      constructor
      · intro heq
        have h1 : t * ‖h - g‖ = 1 * ‖h - g‖ := by linarith
        exact mul_right_cancel₀ hgh_norm_pos.ne' h1
      · intro ht1; rw [ht1, one_mul]
    rw [hdist_eq]
    obtain ⟨wu, hwu1, hwu01, rfl⟩ := hu
    obtain ⟨wv, hwv1, hwv01, rfl⟩ := hv
    have hlu (j : Fin (n + 1)) : lagrangePoly s j (Finset.univ.affineCombination ℝ s.points wu) =
        wu j :=
      (FiniteElement.simplexAffineBasis s).coord_apply_combination_of_mem (Finset.mem_univ j) hwu1
    have hlv (j : Fin (n + 1)) : lagrangePoly s j (Finset.univ.affineCombination ℝ s.points wv) =
        wv j :=
      (FiniteElement.simplexAffineBasis s).coord_apply_combination_of_mem (Finset.mem_univ j) hwv1
    have hfacet_iff (w : Fin (n + 1) → ℝ) (hw1 : ∑ m : Fin (n + 1), w m = 1)
        (hw01 : ∀ m, w m ∈ Set.Icc (0 : ℝ) 1) (j : Fin (n + 1)) :
        Finset.univ.affineCombination ℝ s.points w ∈ (s.faceOpposite j).closedInterior ↔
          w j = 0 := by
      rw [Affine.Simplex.faceOpposite,
        s.affineCombination_mem_closedInterior_face_iff_nonneg _ hw1]
      simp only [Finset.mem_compl, Finset.mem_singleton]
      refine ⟨fun h ↦ h.2 j (by simp), fun hj0 ↦ ⟨fun m _ ↦ (hw01 m).1, fun m hm ↦ ?_⟩⟩
      have hmj : m = j := Classical.not_not.mp hm
      exact hmj ▸ hj0
    simp_rw [hfacet_iff wu hwu1 hwu01, hfacet_iff wv hwv1 hwv01]
    constructor
    · rintro rfl j
      have hd := hdiff_bary j
      rw [hlv j, hlu j, one_mul] at hd
      by_cases hj : j ∈ I
      · right
        simp only [hj, ite_true] at hd
        have hsum_wu_I : ∑ m ∈ I, wu m = 1 := by
          have hsub : ∀ m ∈ I, wu m - wv m = 1 / (I.card : ℝ) := by
            intro m hm
            have hdm := hdiff_bary m
            rw [hlv m, hlu m, one_mul] at hdm
            simp only [hm, ite_true] at hdm
            linarith
          have hge1 : 1 ≤ ∑ m ∈ I, wu m := by
            calc (1 : ℝ) = ∑ m ∈ I, (1 / (I.card : ℝ)) := by
                  rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, div_self hk_pos.ne']
              _ = ∑ m ∈ I, (wu m - wv m) := Finset.sum_congr rfl (fun m hm ↦ (hsub m hm).symm)
              _ ≤ ∑ m ∈ I, wu m := Finset.sum_le_sum fun m _ ↦ by linarith [(hwv01 m).1]
          have hle1 : ∑ m ∈ I, wu m ≤ 1 := by
            calc ∑ m ∈ I, wu m ≤ ∑ m : Fin (n + 1), wu m :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
                    fun m _ _ ↦ (hwu01 m).1
              _ = 1 := hwu1
          linarith
        have hsum_wv_I : ∑ m ∈ I, wv m = 0 := by
          have hsub : ∀ m ∈ I, wu m - wv m = 1 / (I.card : ℝ) := by
            intro m hm
            have hdm := hdiff_bary m
            rw [hlv m, hlu m, one_mul] at hdm
            simp only [hm, ite_true] at hdm
            linarith
          have h1 : ∑ m ∈ I, (wu m - wv m) = 1 := by
            rw [Finset.sum_congr rfl hsub, Finset.sum_const, nsmul_eq_mul, mul_one_div,
              div_self hk_pos.ne']
          rw [Finset.sum_sub_distrib, hsum_wu_I] at h1
          linarith
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun m _ ↦ (hwv01 m).1)).mp hsum_wv_I j hj
      · left
        simp only [hj, ite_false] at hd
        have hcompl_card : Iᶜ.card = n + 1 - I.card := by simp [Finset.card_compl]
        have hsum_wv_Ic : ∑ m ∈ Iᶜ, wv m = 1 := by
          have hsub : ∀ m ∈ Iᶜ, wv m - wu m = 1 / ((n + 1 - I.card : ℕ) : ℝ) := by
            intro m hm
            have hm' : m ∉ I := Finset.mem_compl.mp hm
            have hdm := hdiff_bary m
            rw [hlv m, hlu m, one_mul] at hdm
            simp only [hm', ite_false] at hdm
            exact hdm
          have hge1 : 1 ≤ ∑ m ∈ Iᶜ, wv m := by
            calc (1 : ℝ) = ∑ m ∈ Iᶜ, (1 / ((n + 1 - I.card : ℕ) : ℝ)) := by
                  rw [Finset.sum_const, hcompl_card, nsmul_eq_mul, mul_one_div,
                    div_self hnk_pos.ne']
              _ = ∑ m ∈ Iᶜ, (wv m - wu m) := Finset.sum_congr rfl (fun m hm ↦ (hsub m hm).symm)
              _ ≤ ∑ m ∈ Iᶜ, wv m := Finset.sum_le_sum fun m _ ↦ by linarith [(hwu01 m).1]
          have hle1 : ∑ m ∈ Iᶜ, wv m ≤ 1 := by
            calc ∑ m ∈ Iᶜ, wv m ≤ ∑ m : Fin (n + 1), wv m :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Iᶜ)
                    fun m _ _ ↦ (hwv01 m).1
              _ = 1 := hwv1
          linarith
        have hsum_wu_Ic : ∑ m ∈ Iᶜ, wu m = 0 := by
          have hsub : ∀ m ∈ Iᶜ, wv m - wu m = 1 / ((n + 1 - I.card : ℕ) : ℝ) := by
            intro m hm
            have hm' : m ∉ I := Finset.mem_compl.mp hm
            have hdm := hdiff_bary m
            rw [hlv m, hlu m, one_mul] at hdm
            simp only [hm', ite_false] at hdm
            exact hdm
          have h1 : ∑ m ∈ Iᶜ, (wv m - wu m) = 1 := by
            rw [Finset.sum_congr rfl hsub, Finset.sum_const, hcompl_card, nsmul_eq_mul,
              mul_one_div, div_self hnk_pos.ne']
          rw [Finset.sum_sub_distrib, hsum_wv_Ic] at h1
          linarith
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun m _ ↦ (hwu01 m).1)).mp hsum_wu_Ic j
          (Finset.mem_compl.mpr hj)
    · intro hfac
      have hwu_Ic : ∀ j ∉ I, wu j = 0 := by
        intro j hj
        rcases hfac j with h0 | h0
        · exact h0
        · have hd := hdiff_bary j
          rw [hlv j, hlu j, h0, zero_sub] at hd
          simp only [hj, ite_false] at hd
          have hprod_nonneg : 0 ≤ t * (1 / ((n + 1 - I.card : ℕ) : ℝ)) := by positivity
          have hw_nonneg : 0 ≤ wu j := (hwu01 j).1
          linarith
      have hwv_I : ∀ j ∈ I, wv j = 0 := by
        intro j hj
        rcases hfac j with h0 | h0
        · have hd := hdiff_bary j
          rw [hlv j, hlu j, h0, sub_zero] at hd
          simp only [hj, ite_true] at hd
          have hprod_nonneg : 0 ≤ t * (1 / (I.card : ℝ)) := by positivity
          have hw_nonneg : 0 ≤ wv j := (hwv01 j).1
          linarith
        · exact h0
      have hsum_wu_I : ∑ j ∈ I, wu j = 1 := by
        rw [← hwu1, ← Finset.sum_add_sum_compl I wu]
        have hzero : ∑ j ∈ Iᶜ, wu j = 0 :=
          Finset.sum_eq_zero fun j hj ↦ hwu_Ic j (Finset.mem_compl.mp hj)
        rw [hzero, add_zero]
      have hsum_I : ∑ j ∈ I, (wu j - wv j) = t := by
        have h1 : ∀ j ∈ I, wu j - wv j = t * (1 / (I.card : ℝ)) := by
          intro j hj
          have hd := hdiff_bary j
          rw [hlv j, hlu j] at hd
          simp only [hj, ite_true] at hd
          linarith
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
        field_simp [hk_pos.ne']
      rw [← hsum_I, Finset.sum_sub_distrib, hsum_wu_I,
        Finset.sum_eq_zero (fun j hj ↦ hwv_I j hj), sub_zero]

end Papers.arxiv_2105_07700
