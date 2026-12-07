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

public import PaperLib.Analysis.IntegralEquation.HammersteinCollocation.Operators
public import PaperLib.NumericalAnalysis.FiniteElement.CrouzeixRaviart
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Centroid
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Foundations for Regular Simplices Inscribed in Euclidean Balls

Basic definitions, canonical regular simplex constructions, basic Lagrange polynomials, linear
interpolation projectors on subsets of $\mathbb{R}^n$, and the auxiliary function $\psi(t)$ and
index $k(n)$ from Mikhail Nevskii, *On Properties of a Regular Simplex Inscribed into a Ball*
(`arXiv:2105.07700`).

## Main declarations

* `unitBall`: the closed unit Euclidean ball $B_n \subset \mathbb{R}^n$.
* `IsRegularInscribedSimplex`: predicate that a nondegenerate $n$-simplex $S$ is regular and
  inscribed in the sphere $\partial B(x^{(0)}; R)$ with $R > 0$.
* `nevskiiRegSimplex` and `unitBallRegSimplex`: explicit regular simplices inscribed in a ball
  of radius $\sqrt{n/(n+1)}$ and in the unit ball $B_n$, respectively.
* `vertexMatrix`: the $(n + 1) \times (n + 1)$ vertex matrix $\mathbf{S}$ of a simplex.
* `lagrangePoly`: the $j$-th basic Lagrange polynomial $\lambda_j$ of a simplex.
* `interpProjector`: the linear interpolation projector $P : C(\Omega, \mathbb{R}) \to C(\Omega,
  \mathbb{R})$ with nodes at the vertices of $S$.
* `psi`, `aIndex`, `kIndex`: the norm-evaluation function $\psi(t)$, floor index $a(n)$, and
  maximizing integer index $k(n)$.

## Source correspondence

* Section 1: Euclidean balls, vertex matrix $\mathbf{S}$, basic Lagrange
  polynomials $\lambda_j$, interpolation projector $P$, $\psi(t)$ (Eq. (5)),
  and $a(n)$.
* Section 2: definition of $k(n)$, inequality $k(n) \le n / 2$ for $n \ge 2$,
  values $k(1) = k(2) = k(3) = k(4) = 1$, and the concrete regular simplex in the proof of
  Theorem 1.

-/

public section

noncomputable section

open Finset Module Metric
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2105_07700

-- ## Euclidean balls and regular inscribed simplices

/-- The $n$-dimensional closed unit Euclidean ball $B_n = B(0; 1) \subset \mathbb{R}^n$. -/
@[expose] def unitBall (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  Metric.closedBall 0 1

/-- Definitional unfolding of `unitBall`. -/
theorem unitBall_def (n : ℕ) :
    unitBall n = Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  rfl

/-- Membership in `unitBall n` is equivalent to having Euclidean norm at most `1`. -/
@[simp, grind =]
theorem mem_unitBall_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ unitBall n ↔ ‖x‖ ≤ 1 := by
  simp [unitBall_def]

/-- A nondegenerate $n$-simplex $S$ in $\mathbb{R}^n$ is a *regular simplex inscribed in the ball*
$B(x^{(0)}; R)$ ($R > 0$) if all vertices lie on the boundary sphere $\partial B(x^{(0)}; R)$ and
all pairwise distances between distinct vertices are equal to a common positive edge length $d$. -/
@[expose] def IsRegularInscribedSimplex {n : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ) : Prop :=
  0 < R ∧ (∀ j : Fin (n + 1), s.points j ∈ Metric.sphere x₀ R) ∧
    ∃ d : ℝ, 0 < d ∧ ∀ i j : Fin (n + 1), i ≠ j → dist (s.points i) (s.points j) = d

/-- Definitional unfolding of `IsRegularInscribedSimplex`. -/
theorem isRegularInscribedSimplex_def {n : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    IsRegularInscribedSimplex s x₀ R =
      (0 < R ∧ (∀ j : Fin (n + 1), s.points j ∈ Metric.sphere x₀ R) ∧
        ∃ d : ℝ, 0 < d ∧ ∀ i j : Fin (n + 1), i ≠ j → dist (s.points i) (s.points j) = d) :=
  rfl

/-- Characterization of `IsRegularInscribedSimplex` in terms of norms and pairwise distances. -/
theorem isRegularInscribedSimplex_iff {n : ℕ}
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n}
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} :
    IsRegularInscribedSimplex s x₀ R ↔
      0 < R ∧ (∀ j : Fin (n + 1), ‖s.points j - x₀‖ = R) ∧
        ∃ d : ℝ, 0 < d ∧ ∀ i j : Fin (n + 1), i ≠ j → ‖s.points i - s.points j‖ = d := by
  simp [IsRegularInscribedSimplex, dist_eq_norm]

/-- Every vertex of a regular simplex inscribed in $B(x^{(0)}; R)$ lies in the closed ball
$B(x^{(0)}; R)$. -/
theorem IsRegularInscribedSimplex.vertex_mem_closedBall {n : ℕ}
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n}
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hs : IsRegularInscribedSimplex s x₀ R) (j : Fin (n + 1)) :
    s.points j ∈ Metric.closedBall x₀ R :=
  Metric.sphere_subset_closedBall (hs.2.1 j)

/-- The closed simplex $S$ of a regular simplex inscribed in $B(x^{(0)}; R)$ is contained in
$B(x^{(0)}; R)$. -/
theorem IsRegularInscribedSimplex.closedInterior_subset_closedBall {n : ℕ}
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n}
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hs : IsRegularInscribedSimplex s x₀ R) :
    s.closedInterior ⊆ Metric.closedBall x₀ R := by
  rintro x ⟨w, hw1, hw01, rfl⟩
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1]
  have hconv : Convex ℝ (Metric.closedBall x₀ R) := convex_closedBall x₀ R
  have hmem := hconv.sum_mem (fun j _ ↦ (hw01 j).1) hw1 (fun j _ ↦ hs.vertex_mem_closedBall j)
  simpa only [Finset.centerMass_eq_of_sum_1 _ _ hw1, id_eq] using hmem

/-- The center of gravity (centroid) of a regular simplex inscribed in $B(x^{(0)}; R)$ coincides
with the center $x^{(0)}$ of the ball. -/
theorem IsRegularInscribedSimplex.centroid_eq {n : ℕ}
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n}
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hs : IsRegularInscribedSimplex s x₀ R) :
    s.centroid = x₀ := by
  obtain ⟨_, hnorm, d, _, hdist⟩ := isRegularInscribedSimplex_iff.mp hs
  let v : Fin (n + 1) → EuclideanSpace ℝ (Fin n) := fun j ↦ s.points j - x₀
  have hv_norm (j : Fin (n + 1)) : ‖v j‖ = R := hnorm j
  have hv_inner {i j : Fin (n + 1)} (hij : i ≠ j) : ⟪v i, v j⟫_ℝ = R ^ 2 - d ^ 2 / 2 := by
    have hd : ‖v i - v j‖ = d := by
      simpa [v, sub_sub_sub_cancel_right] using hdist i j hij
    have hsq : ‖v i - v j‖ ^ 2 = ‖v i‖ ^ 2 - 2 * ⟪v i, v j⟫_ℝ + ‖v j‖ ^ 2 :=
      norm_sub_sq_real (v i) (v j)
    rw [hd, hv_norm i, hv_norm j] at hsq
    linarith
  have hv_sum_orth (i j : Fin (n + 1)) : ⟪v i - v j, ∑ m : Fin (n + 1), v m⟫_ℝ = 0 := by
    rcases eq_or_ne i j with rfl | hij
    · simp
    · have hrow (a : Fin (n + 1)) :
          ⟪v a, ∑ m : Fin (n + 1), v m⟫_ℝ = R ^ 2 + (n : ℝ) * (R ^ 2 - d ^ 2 / 2) := by
        rw [inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
          real_inner_self_eq_norm_sq, hv_norm a]
        have herase : ∑ m ∈ Finset.univ.erase a, ⟪v a, v m⟫_ℝ =
            (n : ℝ) * (R ^ 2 - d ^ 2 / 2) := by
          rw [Finset.sum_congr rfl (fun m hm ↦ hv_inner (Finset.ne_of_mem_erase hm).symm)]
          simp [Finset.card_erase_of_mem (Finset.mem_univ a)]
          ring
        rw [herase]
      rw [inner_sub_left, hrow i, hrow j, sub_self]
  have hspan : Submodule.span ℝ
      (Set.range fun j : {j : Fin (n + 1) // j ≠ 0} ↦ v j.1 - v 0) = ⊤ := by
    have htop := s.affineSpan_eq_top (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))
    rw [← AffineSubspace.direction_top (k := ℝ) (V := EuclideanSpace ℝ (Fin n))
      (P := EuclideanSpace ℝ (Fin n)), ← htop, direction_affineSpan]
    have hrange : Set.range s.points = s.points '' Set.univ := Set.image_univ.symm
    rw [hrange,
      vectorSpan_image_eq_span_vsub_set_right_ne ℝ s.points (Set.mem_univ (0 : Fin (n + 1)))]
    congr 1; ext w
    simp [v, sub_sub_sub_cancel_right]
  have hsum_zero : ∑ m : Fin (n + 1), v m = 0 := by
    refine PiLp.ext fun i ↦ ?_
    have hmem : (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n)) ∈
        Submodule.span ℝ (Set.range fun j : {j : Fin (n + 1) // j ≠ 0} ↦ v j.1 - v 0) := by
      rw [hspan]; exact Submodule.mem_top
    have horth : ⟪(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n)),
        ∑ m : Fin (n + 1), v m⟫_ℝ = 0 := by
      refine Submodule.span_induction (fun u hu ↦ ?_) (by simp)
        (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
        (fun a x _ hx ↦ by rw [inner_smul_left, starRingEnd_apply, star_trivial, hx, mul_zero])
        hmem
      obtain ⟨⟨j, _⟩, rfl⟩ := hu
      exact hv_sum_orth j 0
    simpa [EuclideanSpace.inner_single_left] using horth
  have hcent : s.centroid - x₀ = 0 := by
    have h := s.centroid_vsub_eq x₀
    simp only [vsub_eq_sub] at h
    change ∑ m : Fin (n + 1), (s.points m - x₀) = 0 at hsum_zero
    rw [h, hsum_zero, smul_zero]
  exact sub_eq_zero.mp hcent

/-- Edge length and pairwise inner product formulas for a regular simplex inscribed in
$B(x^{(0)}; R)$ ($n \ge 1$). -/
theorem IsRegularInscribedSimplex.edge_sq_and_inner {n : ℕ} (hn : 1 ≤ n)
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n}
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hs : IsRegularInscribedSimplex s x₀ R) :
    (∀ i j : Fin (n + 1), i ≠ j →
      ⟪s.points i - x₀, s.points j - x₀⟫_ℝ = -(1 / (n : ℝ)) * R ^ 2) ∧
    (∀ i j : Fin (n + 1), i ≠ j →
      dist (s.points i) (s.points j) ^ 2 = 2 * ((n : ℝ) + 1) / n * R ^ 2) := by
  obtain ⟨_, hnorm, d, _, hdist⟩ := isRegularInscribedSimplex_iff.mp hs
  have hcent := hs.centroid_eq
  let v : Fin (n + 1) → EuclideanSpace ℝ (Fin n) := fun j ↦ s.points j - x₀
  have hv_sum : ∑ m : Fin (n + 1), v m = 0 := by
    have h := s.centroid_vsub_eq x₀
    rw [hcent, vsub_self, eq_comm, smul_eq_zero] at h
    rcases h with h0 | hsum
    · exfalso; exact absurd h0 (inv_ne_zero (by positivity))
    · exact hsum
  have hv_inner {i j : Fin (n + 1)} (hij : i ≠ j) : ⟪v i, v j⟫_ℝ = R ^ 2 - d ^ 2 / 2 := by
    have hd : ‖v i - v j‖ = d := by
      simpa [v, sub_sub_sub_cancel_right] using hdist i j hij
    have hsq : ‖v i - v j‖ ^ 2 = ‖v i‖ ^ 2 - 2 * ⟪v i, v j⟫_ℝ + ‖v j‖ ^ 2 :=
      norm_sub_sq_real (v i) (v j)
    rw [hd, hnorm i, hnorm j] at hsq
    linarith
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h0_inner : R ^ 2 + (n : ℝ) * (R ^ 2 - d ^ 2 / 2) = 0 := by
    have h0 : ⟪v 0, ∑ m : Fin (n + 1), v m⟫_ℝ = 0 := by rw [hv_sum, inner_zero_right]
    rw [inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1))),
      real_inner_self_eq_norm_sq, hnorm 0] at h0
    have herase : ∑ m ∈ Finset.univ.erase (0 : Fin (n + 1)), ⟪v 0, v m⟫_ℝ =
        (n : ℝ) * (R ^ 2 - d ^ 2 / 2) := by
      rw [Finset.sum_congr rfl (fun m hm ↦ hv_inner (Finset.ne_of_mem_erase hm).symm)]
      simp [Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin (n + 1)))]
      ring
    rw [herase] at h0
    exact h0
  have hd_sq : d ^ 2 = 2 * ((n : ℝ) + 1) / n * R ^ 2 := by
    field_simp [hn_ne] at h0_inner ⊢
    linarith
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · change ⟪v i, v j⟫_ℝ = _
    rw [hv_inner hij, hd_sq]
    field_simp [hn_ne]
    ring
  · rw [dist_eq_norm, hdist i j hij, hd_sq]

-- ## Canonical regular simplex models

/-- Vertices of Nevskii's concrete regular simplex in $\mathbb{R}^n$:
$x^{(1)} = e_1, \dots, x^{(n)} = e_n$, and
$x^{(n+1)} = \frac{1 - \sqrt{n+1}}{n} \sum_{i=1}^n e_i$. -/
@[expose] def nevskiiRegVertex (n : ℕ) (j : Fin (n + 1)) : EuclideanSpace ℝ (Fin n) :=
  Fin.lastCases
    (((1 - Real.sqrt ((n : ℝ) + 1)) / (n : ℝ)) • ∑ i : Fin n, EuclideanSpace.single i 1)
    (fun i ↦ EuclideanSpace.single i 1) j

/-- Coordinate evaluation of `nevskiiRegVertex n` for $j < n$. -/
@[simp]
theorem nevskiiRegVertex_castSucc (n : ℕ) (i : Fin n) :
    nevskiiRegVertex n i.castSucc = EuclideanSpace.single i 1 :=
  Fin.lastCases_castSucc i

/-- Coordinate evaluation of `nevskiiRegVertex n` for $j = n$. -/
@[simp]
theorem nevskiiRegVertex_last (n : ℕ) :
    nevskiiRegVertex n (Fin.last n) =
      ((1 - Real.sqrt ((n : ℝ) + 1)) / (n : ℝ)) • ∑ i : Fin n, EuclideanSpace.single i 1 :=
  Fin.lastCases_last

/-- Coordinate entry of `nevskiiRegVertex n (Fin.last n)`. -/
theorem nevskiiRegVertex_last_apply (n : ℕ) (i : Fin n) :
    nevskiiRegVertex n (Fin.last n) i = (1 - Real.sqrt ((n : ℝ) + 1)) / (n : ℝ) := by
  simp [nevskiiRegVertex_last]

/-- Center of the circumscribed ball of Nevskii's concrete regular simplex:
$x^{(0)} = \frac{1 - (n+1)^{-1/2}}{n} \sum_{i=1}^n e_i$. -/
@[expose] def nevskiiRegCenter (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  ((1 - 1 / Real.sqrt ((n : ℝ) + 1)) / (n : ℝ)) • ∑ i : Fin n, EuclideanSpace.single i 1

/-- Coordinate entry of `nevskiiRegCenter n`. -/
@[simp]
theorem nevskiiRegCenter_apply (n : ℕ) (i : Fin n) :
    nevskiiRegCenter n i = (1 - 1 / Real.sqrt ((n : ℝ) + 1)) / (n : ℝ) := by
  simp [nevskiiRegCenter]

/-- Nevskii's concrete vertices `nevskiiRegVertex n` are affinely independent for $n \ge 1$. -/
theorem affineIndependent_nevskiiRegVertex {n : ℕ} (hn : 1 ≤ n) :
    AffineIndependent ℝ (nevskiiRegVertex n) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (Fin.last n)]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  rw [linearIndependent_iff']
  intro s g hg k hk
  let i₀ : Fin n := k.1.castPred k.2
  have hk_eq : k.1 = i₀.castSucc := (Fin.castSucc_castPred k.1 k.2).symm
  have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i₀) hg
  simp only [PiLp.zero_apply, vsub_eq_sub] at hcoord
  have hterm (j : {j : Fin (n + 1) // j ≠ Fin.last n}) :
      nevskiiRegVertex n j.1 i₀ - nevskiiRegVertex n (Fin.last n) i₀ =
        (if j = k then (1 : ℝ) else 0) - (1 - Real.sqrt ((n : ℝ) + 1)) / (n : ℝ) := by
    let ij : Fin n := j.1.castPred j.2
    have hj_eq : j.1 = ij.castSucc := (Fin.castSucc_castPred j.1 j.2).symm
    rw [hj_eq, nevskiiRegVertex_castSucc, PiLp.single_apply,
      nevskiiRegVertex_last_apply]
    have hiff : i₀ = ij ↔ j = k := by
      constructor
      · intro h; ext; rw [hj_eq, hk_eq, h]
      · intro h
        have hval : (j.1 : ℕ) = (k.1 : ℕ) := congrArg (fun x ↦ (x.1 : ℕ)) h
        ext
        simpa [ij, i₀] using hval.symm
    by_cases hjk : j = k
    · have hij0 : i₀ = ij := hiff.mpr hjk
      simp [hjk, hij0]
    · have hij0 : i₀ ≠ ij := mt hiff.mp hjk
      simp [hjk, hij0]
  have hsum_apply (t : Finset {j : Fin (n + 1) // j ≠ Fin.last n}) (i : Fin n) :
      (∑ j ∈ t, g j • (nevskiiRegVertex n j.1 - nevskiiRegVertex n (Fin.last n))) i =
        ∑ j ∈ t, g j * (nevskiiRegVertex n j.1 i - nevskiiRegVertex n (Fin.last n) i) := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t' ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, PiLp.smul_apply,
        PiLp.sub_apply, smul_eq_mul, ih]
  rw [hsum_apply] at hcoord
  simp_rw [hterm, mul_sub, mul_ite, mul_one, mul_zero] at hcoord
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_ite_eq'] at hcoord
  simp only [hk, ite_true] at hcoord
  have hsum_all : (∑ j ∈ s, g j) * Real.sqrt ((n : ℝ) + 1) = 0 := by
    have htot : ∑ i : Fin n,
        (∑ j ∈ s, g j * (nevskiiRegVertex n j.1 i - nevskiiRegVertex n (Fin.last n) i)) = 0 := by
      simp_rw [← hsum_apply]
      simp only [vsub_eq_sub] at hg
      rw [hg]
      simp
    rw [Finset.sum_comm] at htot
    have hinner_sum (j : {j : Fin (n + 1) // j ≠ Fin.last n}) :
        ∑ i : Fin n, g j * (nevskiiRegVertex n j.1 i - nevskiiRegVertex n (Fin.last n) i) =
          g j * Real.sqrt ((n : ℝ) + 1) := by
      let ij : Fin n := j.1.castPred j.2
      have hj_eq : j.1 = ij.castSucc := (Fin.castSucc_castPred j.1 j.2).symm
      rw [← Finset.mul_sum]
      congr 1
      have hterm' (i : Fin n) :
          nevskiiRegVertex n j.1 i - nevskiiRegVertex n (Fin.last n) i =
            (if ij = i then (1 : ℝ) else 0) - (1 - Real.sqrt ((n : ℝ) + 1)) / (n : ℝ) := by
        rw [hj_eq, nevskiiRegVertex_castSucc, PiLp.single_apply,
          nevskiiRegVertex_last_apply]
        simp [eq_comm]
      simp_rw [hterm', Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn_ne]
      ring
    simp_rw [hinner_sum, ← Finset.sum_mul] at htot
    exact htot
  have hsum_g : ∑ j ∈ s, g j = 0 := (mul_eq_zero.mp hsum_all).resolve_right hsqrt_pos.ne'
  rw [hsum_g, zero_mul, sub_zero] at hcoord
  exact hcoord

/-- Nevskii's concrete regular $n$-simplex in $\mathbb{R}^n$ ($n \ge 1$) with vertices $e_1, \dots,
e_n$ and $\frac{1 - \sqrt{n+1}}{n} \sum_{i=1}^n e_i$. -/
@[expose] def nevskiiRegSimplex (n : ℕ) (hn : 1 ≤ n) :
    Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n where
  points := nevskiiRegVertex n
  independent := affineIndependent_nevskiiRegVertex hn

/-- Vertex evaluation of `nevskiiRegSimplex`. -/
@[simp]
theorem nevskiiRegSimplex_points (n : ℕ) (hn : 1 ≤ n) (j : Fin (n + 1)) :
    (nevskiiRegSimplex n hn).points j = nevskiiRegVertex n j :=
  rfl

/-- Nevskii's concrete regular simplex is regular with edge length $\sqrt{2}$ and inscribed in the
ball of center `nevskiiRegCenter n` and radius $\sqrt{n / (n + 1)}$. -/
theorem isRegularInscribedSimplex_nevskiiRegSimplex {n : ℕ} (hn : 1 ≤ n) :
    IsRegularInscribedSimplex (nevskiiRegSimplex n hn) (nevskiiRegCenter n)
      (Real.sqrt ((n : ℝ) / ((n : ℝ) + 1))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsqrt_sq : Real.sqrt ((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt hn1_pos.le
  rw [isRegularInscribedSimplex_iff]
  refine ⟨Real.sqrt_pos.mpr (div_pos hn_pos hn1_pos), fun j ↦ ?_, Real.sqrt 2,
    Real.sqrt_pos.mpr zero_lt_two, fun j₁ j₂ hj ↦ ?_⟩
  · change ‖nevskiiRegVertex n j - nevskiiRegCenter n‖ = Real.sqrt ((n : ℝ) / ((n : ℝ) + 1))
    have hsq_eq : ‖nevskiiRegVertex n j - nevskiiRegCenter n‖ ^ 2 = (n : ℝ) / ((n : ℝ) + 1) := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Fin.lastCases ?_ (fun i₀ ↦ ?_) j
      · simp only [PiLp.sub_apply, nevskiiRegVertex_last_apply, nevskiiRegCenter_apply,
          Real.norm_eq_abs, sq_abs, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        have hdiff : (1 - Real.sqrt ((n : ℝ) + 1)) / (n : ℝ) -
            (1 - 1 / Real.sqrt ((n : ℝ) + 1)) / (n : ℝ) =
              -(1 / Real.sqrt ((n : ℝ) + 1)) := by
          field_simp [hn_ne, Real.sqrt_ne_zero'.mpr hn1_pos]
          linarith [hsqrt_sq]
        rw [hdiff]
        field_simp [hn_ne, Real.sqrt_ne_zero'.mpr hn1_pos]
        linarith [hsqrt_sq]
      · simp only [PiLp.sub_apply, nevskiiRegVertex_castSucc, nevskiiRegCenter_apply,
          PiLp.single_apply, Real.norm_eq_abs, sq_abs]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        simp only [ite_true]
        have herase : ∑ i ∈ Finset.univ.erase i₀,
            ((if i = i₀ then (1 : ℝ) else 0) -
              (1 - 1 / Real.sqrt ((n : ℝ) + 1)) / (n : ℝ)) ^ 2 =
            ((n : ℝ) - 1) * ((1 - 1 / Real.sqrt ((n : ℝ) + 1)) / (n : ℝ)) ^ 2 := by
          rw [Finset.sum_congr rfl (fun i hi ↦ by
            rw [ite_eq_right (Finset.ne_of_mem_erase hi), zero_sub, neg_sq])]
          simp [Finset.card_erase_of_mem (Finset.mem_univ i₀), Nat.cast_sub hn]
        rw [herase]
        field_simp [hn_ne, Real.sqrt_ne_zero'.mpr hn1_pos]
        nlinarith [hsqrt_sq]
    have hnonneg : 0 ≤ ‖nevskiiRegVertex n j - nevskiiRegCenter n‖ := norm_nonneg _
    rw [← Real.sqrt_sq hnonneg, hsq_eq]
  · change ‖nevskiiRegVertex n j₁ - nevskiiRegVertex n j₂‖ = Real.sqrt 2
    have hsq_eq : ‖nevskiiRegVertex n j₁ - nevskiiRegVertex n j₂‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      revert hj
      refine Fin.lastCases ?_ (fun i₁ ↦ ?_) j₁ <;> refine Fin.lastCases ?_ (fun i₂ ↦ ?_) j₂
      · intro hj; exact absurd rfl hj
      · intro _
        simp only [PiLp.sub_apply, nevskiiRegVertex_last_apply, nevskiiRegVertex_castSucc,
          PiLp.single_apply, Real.norm_eq_abs, sq_abs]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₂)]
        simp only [ite_true]
        have herase : ∑ i ∈ Finset.univ.erase i₂,
            ((1 - Real.sqrt ((n : ℝ) + 1)) / (n : ℝ) -
              if i = i₂ then (1 : ℝ) else 0) ^ 2 =
            ((n : ℝ) - 1) * ((1 - Real.sqrt ((n : ℝ) + 1)) / (n : ℝ)) ^ 2 := by
          rw [Finset.sum_congr rfl (fun i hi ↦ by
            rw [ite_eq_right (Finset.ne_of_mem_erase hi), sub_zero])]
          simp [Finset.card_erase_of_mem (Finset.mem_univ i₂), Nat.cast_sub hn]
        rw [herase]
        field_simp [hn_ne]
        nlinarith [hsqrt_sq]
      · intro _
        simp only [PiLp.sub_apply, nevskiiRegVertex_last_apply, nevskiiRegVertex_castSucc,
          PiLp.single_apply, Real.norm_eq_abs, sq_abs]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)]
        simp only [ite_true]
        have herase : ∑ i ∈ Finset.univ.erase i₁,
            ((if i = i₁ then (1 : ℝ) else 0) -
              (1 - Real.sqrt ((n : ℝ) + 1)) / (n : ℝ)) ^ 2 =
            ((n : ℝ) - 1) * ((1 - Real.sqrt ((n : ℝ) + 1)) / (n : ℝ)) ^ 2 := by
          rw [Finset.sum_congr rfl (fun i hi ↦ by
            rw [ite_eq_right (Finset.ne_of_mem_erase hi), zero_sub, neg_sq])]
          simp [Finset.card_erase_of_mem (Finset.mem_univ i₁), Nat.cast_sub hn]
        rw [herase]
        field_simp [hn_ne]
        nlinarith [hsqrt_sq]
      · intro hj
        have hi12 : i₁ ≠ i₂ := fun h ↦ hj (congrArg Fin.castSucc h)
        simp only [PiLp.sub_apply, nevskiiRegVertex_castSucc, PiLp.single_apply,
          Real.norm_eq_abs, sq_abs]
        have hi2_mem : i₂ ∈ Finset.univ.erase i₁ :=
          Finset.mem_erase.mpr ⟨hi12.symm, Finset.mem_univ i₂⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
          ← Finset.add_sum_erase _ _ hi2_mem]
        simp only [ite_true, ite_eq_right hi12, ite_eq_right hi12.symm]
        have herase : ∑ i ∈ (Finset.univ.erase i₁).erase i₂,
            ((if i = i₁ then (1 : ℝ) else 0) - if i = i₂ then (1 : ℝ) else 0) ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hne2 : i ≠ i₂ := Finset.ne_of_mem_erase hi
          have hne1 : i ≠ i₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
          simp [hne1, hne2]
        rw [herase]
        norm_num
    rw [← Real.sqrt_sq (norm_nonneg _), hsq_eq]

/-- Canonical regular $n$-simplex inscribed in the unit Euclidean ball $B_n$ ($n \ge 1$), obtained
by translating `nevskiiRegSimplex n hn` to center `0` and scaling by $\sqrt{(n + 1) / n}$. -/
@[expose] def unitBallRegSimplex (n : ℕ) (hn : 1 ≤ n) :
    Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n :=
  let scale : ℝ := Real.sqrt (((n : ℝ) + 1) / (n : ℝ))
  let aff : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (LinearEquiv.smulOfNeZero ℝ _ scale (by positivity)).toAffineEquiv.toAffineMap.comp
      (AffineEquiv.constVAdd ℝ _ (-nevskiiRegCenter n)).toAffineMap
  (nevskiiRegSimplex n hn).map aff (by
    intro x y hxy
    have hlin := LinearEquiv.injective (LinearEquiv.smulOfNeZero ℝ _ scale (by positivity)) hxy
    simpa [aff] using hlin)

/-- `unitBallRegSimplex n hn` is a regular simplex inscribed in the unit ball `unitBall n`
($n \ge 1$). -/
theorem isRegularInscribedSimplex_unitBallRegSimplex {n : ℕ} (hn : 1 ≤ n) :
    IsRegularInscribedSimplex (unitBallRegSimplex n hn) 0 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hreg := isRegularInscribedSimplex_nevskiiRegSimplex hn
  obtain ⟨_, hnorm, d, hd, hdist⟩ := isRegularInscribedSimplex_iff.mp hreg
  set r := Real.sqrt ((n : ℝ) / ((n : ℝ) + 1))
  set scale := Real.sqrt (((n : ℝ) + 1) / (n : ℝ))
  have hscale_pos : 0 < scale := Real.sqrt_pos.mpr (div_pos (by positivity) hn_pos)
  have hscale_mul : scale * r = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    have hprod : ((n : ℝ) + 1) / (n : ℝ) * ((n : ℝ) / ((n : ℝ) + 1)) = 1 := by
      field_simp [hn_pos.ne']
    rw [hprod, Real.sqrt_one]
  rw [isRegularInscribedSimplex_iff]
  refine ⟨zero_lt_one, fun j ↦ ?_, scale * d, mul_pos hscale_pos hd, fun i j hij ↦ ?_⟩
  · simp only [unitBallRegSimplex, Affine.Simplex.map_points, Function.comp_apply,
      AffineMap.comp_apply, AffineEquiv.coe_toAffineMap, LinearEquiv.coe_toAffineEquiv,
      LinearEquiv.smulOfNeZero_apply, AffineEquiv.constVAdd_apply, vadd_eq_add, sub_zero,
      norm_smul, Real.norm_eq_abs, neg_add_eq_sub]
    rw [abs_of_pos hscale_pos, hnorm j, hscale_mul]
  · simp only [unitBallRegSimplex, Affine.Simplex.map_points, Function.comp_apply,
      AffineMap.comp_apply, AffineEquiv.coe_toAffineMap, LinearEquiv.coe_toAffineEquiv,
      LinearEquiv.smulOfNeZero_apply, AffineEquiv.constVAdd_apply, vadd_eq_add]
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hscale_pos, neg_add_eq_sub,
      neg_add_eq_sub, sub_sub_sub_cancel_right, hdist i j hij]

-- ## Vertex matrix, basic Lagrange polynomials, and interpolation projector

/-- The $(n + 1) \times (n + 1)$ vertex matrix $\mathbf{S}$ of an $n$-simplex $S$ in
$\mathbb{R}^n$, with $j$-th row $(x_1^{(j)}, \dots, x_n^{(j)}, 1)$. -/
@[expose] def vertexMatrix {n : ℕ} (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun j k ↦ Fin.lastCases 1 (fun i ↦ s.points j i) k

/-- Entry of `vertexMatrix s` in column `i.castSucc` ($i < n$). -/
@[simp]
theorem vertexMatrix_castSucc {n : ℕ} (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (j : Fin (n + 1)) (i : Fin n) :
    vertexMatrix s j i.castSucc = s.points j i := by
  simp [vertexMatrix]

/-- Entry of `vertexMatrix s` in the last column `Fin.last n`. -/
@[simp]
theorem vertexMatrix_last {n : ℕ} (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (j : Fin (n + 1)) :
    vertexMatrix s j (Fin.last n) = 1 := by
  simp [vertexMatrix]

/-- The $j$-th basic Lagrange polynomial $\lambda_j : \mathbb{R}^n \to^a[\mathbb{R}] \mathbb{R}$
corresponding to a nondegenerate $n$-simplex $S$ in $\mathbb{R}^n$. -/
@[expose] def lagrangePoly {n : ℕ} (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (j : Fin (n + 1)) : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ :=
  FiniteElement.barycentricCoord s j

/-- Definitional unfolding of `lagrangePoly`. -/
theorem lagrangePoly_def {n : ℕ} (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (j : Fin (n + 1)) :
    lagrangePoly s j = FiniteElement.barycentricCoord s j :=
  rfl

/-- Cardinality property $\lambda_j(x^{(j)}) = 1$. -/
@[simp, grind =]
theorem lagrangePoly_apply_self {n : ℕ} (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (j : Fin (n + 1)) :
    lagrangePoly s j (s.points j) = 1 := by
  simp [lagrangePoly_def]

/-- Cardinality property $\lambda_j(x^{(k)}) = 0$ for $j \neq k$. -/
@[simp]
theorem lagrangePoly_apply_ne {n : ℕ} (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    {j k : Fin (n + 1)} (hjk : j ≠ k) :
    lagrangePoly s j (s.points k) = 0 := by
  simp [lagrangePoly_def, hjk]

/-- Partition of unity $\sum_{j=1}^{n+1} \lambda_j(x) = 1$. -/
@[simp]
theorem sum_lagrangePoly_eq_one {n : ℕ} (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∑ j : Fin (n + 1), lagrangePoly s j x = 1 :=
  FiniteElement.sum_barycentricCoord s x

/-- Barycentric reconstruction $x = \sum_{j=1}^{n+1} \lambda_j(x) x^{(j)}$. -/
@[simp]
theorem sum_lagrangePoly_smul_points_eq {n : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∑ j : Fin (n + 1), lagrangePoly s j x • s.points j = x := by
  have hx := (FiniteElement.simplexAffineBasis s).affineCombination_coord_eq_self x
  have hw := sum_lagrangePoly_eq_one s x
  have hw' : ∑ j : Fin (n + 1), (FiniteElement.simplexAffineBasis s).coord j x = 1 := hw
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw'] at hx
  simpa only [lagrangePoly_def, FiniteElement.barycentricCoord_def,
    FiniteElement.simplexAffineBasis_apply] using hx

/-- Evaluation of $\lambda_j$ at the centroid of $S$ equals $(n + 1)^{-1}$. -/
theorem lagrangePoly_centroid {n : ℕ} (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (j : Fin (n + 1)) :
    lagrangePoly s j s.centroid = ((n : ℝ) + 1)⁻¹ :=
  FiniteElement.barycentricCoord_apply_simplexBarycenter s j

/-- The restriction of `lagrangePoly s j` to a subset $\Omega \subseteq \mathbb{R}^n$ as a
continuous real-valued function on $\Omega$. -/
@[expose] def lagrangeContinuousMap {n : ℕ} (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (j : Fin (n + 1)) : C(Ω, ℝ) where
  toFun x := lagrangePoly s j x.1
  continuous_toFun :=
    (lagrangePoly s j).continuous_of_finiteDimensional.comp continuous_subtype_val

/-- Pointwise evaluation of `lagrangeContinuousMap`. -/
@[simp, grind =]
theorem lagrangeContinuousMap_apply {n : ℕ} (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (j : Fin (n + 1)) (x : Ω) :
    lagrangeContinuousMap s Ω j x = lagrangePoly s j x.1 :=
  rfl

/-- The linear interpolation projector $P : C(\Omega, \mathbb{R}) \to_L C(\Omega, \mathbb{R})$
with interpolation nodes at the vertices $x^{(1)}, \dots, x^{(n+1)} \in \Omega$ of $S$:
$(Pf)(x) = \sum_{j=1}^{n+1} f(x^{(j)}) \lambda_j(x)$. -/
@[expose] def interpProjector {n : ℕ} (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (hs : ∀ j : Fin (n + 1), s.points j ∈ Ω) :
    C(Ω, ℝ) →L[ℝ] C(Ω, ℝ) :=
  IntegralEquation.lagrangeProjectorCLM (fun j ↦ ⟨s.points j, hs j⟩) (lagrangeContinuousMap s Ω)

/-- Pointwise Lagrange interpolation formula $(Pf)(x) = \sum_{j=1}^{n+1} f(x^{(j)}) \lambda_j(x)$.
-/
@[simp, grind =]
theorem interpProjector_apply {n : ℕ} (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (hs : ∀ j : Fin (n + 1), s.points j ∈ Ω)
    (f : C(Ω, ℝ)) (x : Ω) :
    interpProjector s Ω hs f x =
      ∑ j : Fin (n + 1), f ⟨s.points j, hs j⟩ * lagrangePoly s j x.1 := by
  simp [interpProjector]

/-- Interpolation property $(Pf)(x^{(k)}) = f(x^{(k)})$ at every simplex vertex. -/
theorem interpProjector_apply_vertex {n : ℕ} (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (hs : ∀ j : Fin (n + 1), s.points j ∈ Ω)
    (f : C(Ω, ℝ)) (k : Fin (n + 1)) :
    interpProjector s Ω hs f ⟨s.points k, hs k⟩ = f ⟨s.points k, hs k⟩ := by
  rw [interpProjector_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
    lagrangePoly_apply_self, mul_one]
  have hzero : ∑ j ∈ Finset.univ.erase k, f ⟨s.points j, hs j⟩ * lagrangePoly s j (s.points k) =
      0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [lagrangePoly_apply_ne s (Finset.ne_of_mem_erase hj), mul_zero]
  rw [hzero, add_zero]

/-- `interpProjector` is a projection ($P \circ P = P$). -/
@[simp]
theorem interpProjector_idempotent {n : ℕ} (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (hs : ∀ j : Fin (n + 1), s.points j ∈ Ω)
    (f : C(Ω, ℝ)) :
    interpProjector s Ω hs (interpProjector s Ω hs f) = interpProjector s Ω hs f := by
  ext x
  rw [interpProjector_apply, interpProjector_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [interpProjector_apply_vertex]

/-- Every function in the range of `interpProjector` is the restriction to $\Omega$ of a
degree-$\le 1$ polynomial (affine function $\mathbb{R}^n \to^a[\mathbb{R}] \mathbb{R}$). -/
theorem interpProjector_eq_affineMap {n : ℕ} (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (hs : ∀ j : Fin (n + 1), s.points j ∈ Ω)
    (f : C(Ω, ℝ)) :
    ∃ p : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ, ∀ x : Ω, interpProjector s Ω hs f x = p x.1 := by
  refine ⟨∑ j : Fin (n + 1), f ⟨s.points j, hs j⟩ • lagrangePoly s j, fun x ↦ ?_⟩
  rw [interpProjector_apply]
  induction (Finset.univ : Finset (Fin (n + 1))) using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    rfl
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change f ⟨s.points a, hs a⟩ * lagrangePoly s a x.1 +
        ∑ j ∈ t, f ⟨s.points j, hs j⟩ * lagrangePoly s j x.1 =
      f ⟨s.points a, hs a⟩ • lagrangePoly s a x.1 +
        (∑ j ∈ t, f ⟨s.points j, hs j⟩ • lagrangePoly s j) x.1
    rw [smul_eq_mul, ih]

-- ## Auxiliary function $\psi(t)$ and maximizing integer index $k(n)$

/-- The function $\psi(t) = \frac{2\sqrt{n}}{n+1} \sqrt{t(n+1-t)} + \left|1 - \frac{2t}{n+1}\right|$
on $0 \le t \le n + 1$. -/
@[expose] def psi (n : ℕ) (t : ℝ) : ℝ :=
  2 * Real.sqrt n / ((n : ℝ) + 1) * Real.sqrt (t * ((n : ℝ) + 1 - t)) +
    |1 - 2 * t / ((n : ℝ) + 1)|

/-- Definitional unfolding of `psi`. -/
theorem psi_def (n : ℕ) (t : ℝ) :
    psi n t = 2 * Real.sqrt n / ((n : ℝ) + 1) * Real.sqrt (t * ((n : ℝ) + 1 - t)) +
      |1 - 2 * t / ((n : ℝ) + 1)| :=
  rfl

/-- `psi n t` is always nonnegative. -/
theorem psi_nonneg (n : ℕ) (t : ℝ) : 0 ≤ psi n t := by
  unfold psi
  positivity

/-- Reflection symmetry $\psi(n + 1 - t) = \psi(t)$. -/
theorem psi_symm (n : ℕ) (t : ℝ) : psi n ((n : ℝ) + 1 - t) = psi n t := by
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  unfold psi
  congr 1
  · congr 2; ring
  · rw [← abs_neg]
    congr 1
    field_simp [hn1]
    ring

/-- The floor threshold $a(n) = \left\lfloor \frac{n + 1}{2} - \frac{\sqrt{n + 1}}{2} \right\rfloor$
as a natural number. -/
@[expose] def aIndex (n : ℕ) : ℕ :=
  Int.toNat ⌊((n : ℝ) + 1) / 2 - Real.sqrt ((n : ℝ) + 1) / 2⌋

/-- Definitional unfolding of `aIndex`. -/
theorem aIndex_def (n : ℕ) :
    aIndex n = Int.toNat ⌊((n : ℝ) + 1) / 2 - Real.sqrt ((n : ℝ) + 1) / 2⌋ :=
  rfl

/-- The integer $k(n) \in \{a(n), a(n) + 1\}$ maximizing $\psi(t)$ over integers. -/
@[expose] def kIndex (n : ℕ) : ℕ :=
  if psi n ((aIndex n : ℝ) + 1) ≥ psi n (aIndex n) then aIndex n + 1 else aIndex n

/-- Definitional unfolding of `kIndex`. -/
theorem kIndex_def (n : ℕ) :
    kIndex n = if psi n ((aIndex n : ℝ) + 1) ≥ psi n (aIndex n) then aIndex n + 1 else aIndex n :=
  rfl

private theorem aIndex_one : aIndex 1 = 0 := by
  unfold aIndex
  have hpos : ((0 : ℤ) : ℝ) ≤ ((1 : ℕ) + 1 : ℝ) / 2 - Real.sqrt ((1 : ℕ) + 1 : ℝ) / 2 := by
    have hs : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    norm_num; linarith
  have hlt : ((1 : ℕ) + 1 : ℝ) / 2 - Real.sqrt ((1 : ℕ) + 1 : ℝ) / 2 < ((0 : ℤ) + 1 : ℝ) := by
    norm_num [Real.sqrt_nonneg 2]
  rw [Int.floor_eq_iff.mpr ⟨hpos, hlt⟩]; rfl

private theorem aIndex_two : aIndex 2 = 0 := by
  unfold aIndex
  have hpos : ((0 : ℤ) : ℝ) ≤ ((2 : ℕ) + 1 : ℝ) / 2 - Real.sqrt ((2 : ℕ) + 1 : ℝ) / 2 := by
    have hs : Real.sqrt 3 ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    norm_num; linarith
  have hlt : ((2 : ℕ) + 1 : ℝ) / 2 - Real.sqrt ((2 : ℕ) + 1 : ℝ) / 2 < ((0 : ℤ) + 1 : ℝ) := by
    have hs : (1 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    norm_num; linarith
  rw [Int.floor_eq_iff.mpr ⟨hpos, hlt⟩]; rfl

private theorem aIndex_three : aIndex 3 = 1 := by
  unfold aIndex
  have heq : ((3 : ℕ) + 1 : ℝ) / 2 - Real.sqrt ((3 : ℕ) + 1 : ℝ) / 2 = 1 := by
    have hs4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num; linarith
  rw [heq]; norm_num

private theorem aIndex_four : aIndex 4 = 1 := by
  unfold aIndex
  have hlo : ((1 : ℤ) : ℝ) ≤ ((4 : ℕ) + 1 : ℝ) / 2 - Real.sqrt ((4 : ℕ) + 1 : ℝ) / 2 := by
    have hs : Real.sqrt 5 ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    norm_num; linarith
  have hhi : ((4 : ℕ) + 1 : ℝ) / 2 - Real.sqrt ((4 : ℕ) + 1 : ℝ) / 2 < ((1 : ℤ) + 1 : ℝ) := by
    have hs : (1 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    norm_num; linarith
  rw [Int.floor_eq_iff.mpr ⟨hlo, hhi⟩]; rfl

private theorem kIndex_one : kIndex 1 = 1 := by
  have hpsi1 : psi 1 ((0 : ℕ) + 1 : ℝ) ≥ psi 1 (0 : ℕ) := by
    unfold psi
    have habs0 : |(1 : ℝ) - 2 * 0 / (1 + 1)| = 1 := by norm_num
    have habs1 : |(1 : ℝ) - 2 * (0 + 1) / (1 + 1)| = 0 := by
      rw [show (1 : ℝ) - 2 * (0 + 1) / (1 + 1) = 0 by norm_num, abs_zero]
    norm_num [habs0, habs1]
  unfold kIndex; rw [aIndex_one]; split_ifs; rfl

/-- For every $n \ge 1$, $1 \le k(n)$. -/
theorem one_le_kIndex {n : ℕ} (hn : 1 ≤ n) : 1 ≤ kIndex n := by
  rcases le_or_gt n 3 with hn3 | hn4
  · interval_cases n
    · rw [kIndex_one]
    · have hpsi2 : psi 2 ((0 : ℕ) + 1 : ℝ) ≥ psi 2 (0 : ℕ) := by
        unfold psi
        have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        have habs0 : |(1 : ℝ) - 2 * 0 / (2 + 1)| = 1 := by norm_num
        have habs1 : |(1 : ℝ) - 2 * (0 + 1) / (2 + 1)| = 1 / 3 := by
          rw [abs_of_pos (by norm_num)]; norm_num
        norm_num [habs0, habs1]
        nlinarith [Real.sqrt_nonneg 2]
      unfold kIndex; rw [aIndex_two]; split_ifs; norm_num
    · unfold kIndex; rw [aIndex_three]; split_ifs <;> omega
  · unfold kIndex
    split_ifs with h
    · omega
    · have hge : (1 : ℝ) ≤ ((n : ℝ) + 1) / 2 - Real.sqrt ((n : ℝ) + 1) / 2 := by
        have hn4' : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
        have hsq : Real.sqrt ((n : ℝ) + 1) ≤ (n : ℝ) - 1 := by
          rw [Real.sqrt_le_left (by linarith)]
          nlinarith
        linarith
      have hfloor : (1 : ℤ) ≤ ⌊((n : ℝ) + 1) / 2 - Real.sqrt ((n : ℝ) + 1) / 2⌋ :=
        Int.le_floor.mpr (by exact_mod_cast hge)
      unfold aIndex
      omega

/-- For every $n \ge 2$, $2 k(n) \le n$ (i.e. $k(n) \le n / 2$). -/
theorem two_mul_kIndex_le {n : ℕ} (hn : 2 ≤ n) : 2 * kIndex n ≤ n := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hnonneg : 0 ≤ ((n : ℝ) + 1) / 2 - Real.sqrt ((n : ℝ) + 1) / 2 := by
    have hle : Real.sqrt ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := by
      rw [Real.sqrt_le_left hn1_pos.le]
      nlinarith
    linarith
  have ha_le : (aIndex n : ℝ) ≤ ((n : ℝ) + 1) / 2 - Real.sqrt ((n : ℝ) + 1) / 2 := by
    have hfl_nonneg : 0 ≤ ⌊((n : ℝ) + 1) / 2 - Real.sqrt ((n : ℝ) + 1) / 2⌋ :=
      Int.floor_nonneg.mpr hnonneg
    have hcast : ((⌊((n : ℝ) + 1) / 2 - Real.sqrt ((n : ℝ) + 1) / 2⌋.toNat : ℤ) : ℝ) =
        (⌊((n : ℝ) + 1) / 2 - Real.sqrt ((n : ℝ) + 1) / 2⌋ : ℝ) := by
      rw [Int.toNat_of_nonneg hfl_nonneg]
    have hfl_le : (⌊((n : ℝ) + 1) / 2 - Real.sqrt ((n : ℝ) + 1) / 2⌋ : ℝ) ≤
        ((n : ℝ) + 1) / 2 - Real.sqrt ((n : ℝ) + 1) / 2 := Int.floor_le _
    dsimp only [aIndex]
    rw [← Int.cast_natCast, hcast]
    exact hfl_le
  rcases eq_or_lt_of_le (show 2 ≤ n from hn) with rfl | hgt
  · unfold kIndex; rw [aIndex_two]; split_ifs <;> omega
  · rcases eq_or_lt_of_le (show 3 ≤ n from hgt) with rfl | hn4
    · have hpsi : ¬ (psi 3 ((1 : ℕ) + 1 : ℝ) ≥ psi 3 (1 : ℕ)) := by
        unfold psi
        have hs3 : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
        have h4' : Real.sqrt 4 = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        have habs1 : |(1 : ℝ) - 2 * 1 / (3 + 1)| = 1 / 2 := by
          rw [abs_of_pos (by norm_num)]; norm_num
        have habs2 : |(1 : ℝ) - 2 * (1 + 1) / (3 + 1)| = 0 := by
          rw [show (1 : ℝ) - 2 * (1 + 1) / (3 + 1) = 0 by norm_num, abs_zero]
        have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
        norm_num [habs1, habs2, h4']
        nlinarith [Real.sqrt_nonneg 3]
      unfold kIndex; rw [aIndex_three]; split_ifs; norm_num
    · have hsqrt2 : (2 : ℝ) < Real.sqrt ((n : ℝ) + 1) := by
        rw [Real.lt_sqrt (by norm_num)]
        exact_mod_cast (show 4 < n + 1 by omega)
      have hk_le : (kIndex n : ℝ) ≤ (aIndex n : ℝ) + 1 := by
        unfold kIndex
        split_ifs <;> push_cast <;> linarith
      have hlt_half : (kIndex n : ℝ) < ((n : ℝ) + 1) / 2 := by linarith
      have h2k : 2 * kIndex n < n + 1 := by
        exact_mod_cast (show 2 * (kIndex n : ℝ) < (n : ℝ) + 1 by linarith)
      omega

/-- For every $n \ge 1$, $k(n) \le (n + 1) / 2$. -/
theorem kIndex_le_half_add_one {n : ℕ} (hn : 1 ≤ n) :
    (kIndex n : ℝ) ≤ ((n : ℝ) + 1) / 2 := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [kIndex_one]; norm_num
  · have h := two_mul_kIndex_le hn2
    have h' : (2 : ℝ) * (kIndex n : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
    linarith

/-- Explicit values $k(1) = k(2) = k(3) = k(4) = 1$ (used in Corollary 3). -/
theorem kIndex_eq_one_of_le_four {n : ℕ} (hn1 : 1 ≤ n) (hn4 : n ≤ 4) :
    kIndex n = 1 := by
  rcases le_or_gt n 3 with hn3 | hn_gt3
  · interval_cases n
    · exact kIndex_one
    · have h1 := one_le_kIndex (n := 2) (by omega)
      have h2 := two_mul_kIndex_le (n := 2) (by omega)
      omega
    · have h1 := one_le_kIndex (n := 3) (by omega)
      have h2 := two_mul_kIndex_le (n := 3) (by omega)
      omega
  · have hn_eq4 : n = 4 := by omega
    subst hn_eq4
    have hpsi : ¬ (psi 4 ((1 : ℕ) + 1 : ℝ) ≥ psi 4 (1 : ℕ)) := by
      unfold psi
      have hs4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have habs1 : |(1 : ℝ) - 2 * 1 / (4 + 1)| = 3 / 5 := by
        rw [abs_of_pos (by norm_num)]; norm_num
      have habs2 : |(1 : ℝ) - 2 * (1 + 1) / (4 + 1)| = 1 / 5 := by
        rw [abs_of_pos (by norm_num)]; norm_num
      norm_num [habs1, habs2, hs4]
      have hs6 : Real.sqrt 6 < 5 / 2 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    unfold kIndex; rw [aIndex_four]; split_ifs; rfl

end Papers.arxiv_2105_07700
