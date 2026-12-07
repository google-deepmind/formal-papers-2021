module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuefeng Liu, Mitsuhiro T. Nakao, Shin'ichi
   Oishi, "Computer-assisted proof for the stationary solution existence of the Navier-Stokes
   equation over 3D domains", arXiv:2101.03727v2, https://arxiv.org/abs/2101.03727v2, DOI:
   https://doi.org/10.1016/j.cnsns.2021.106223. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_03727.NakaoInverseBound
public import Papers.arxiv_2101_03727.PlumAndGiraultRaviart
public import Papers.arxiv_2101_03727.VerificationEstimates

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# 3D Perforated Cuboid Example, VFEM Simplex Integral, and Remark 10 Comparison

Formalization in Lean under standard Lean axioms of Section 5 (Zhang barycentric mesh counts,
VFEM simplex monomial integral identity, the non-convex perforated 3D cuboid domain
`((0,1)² \ [0.25,0.5]²) × (0,0.5)`, Remark 10 Girault–Raviart vs. Newton–Kantorovich
comparison, and refutation of the Section 5.3 coarse-mesh constants under the repaired Section 4.2
bounds, lines 878–1057) of Xuefeng Liu, Mitsuhiro T. Nakao, and Shin'ichi Oishi,
*Computer-assisted proof for the stationary solution existence of the Navier--Stokes equation over
3D domains* (`arXiv:2101.03727v2`).

## Main declarations

* `Papers.arxiv_2101_03727.perforatedCuboidSet`,
  `Papers.arxiv_2101_03727.perforatedCuboidSet_def`,
  `Papers.arxiv_2101_03727.perforatedCuboidDomain`,
  `Papers.arxiv_2101_03727.perforatedCuboidDomain_def`,
  `Papers.arxiv_2101_03727.isBounded_perforatedCuboidSet`,
  `Papers.arxiv_2101_03727.nonempty_perforatedCuboidSet`: the 3D non-convex perforated cuboid
  domain `Ω_ex = ((0, 1)² \ [0.25, 0.5]²) × (0, 0.5)`.
* `Papers.arxiv_2101_03727.zhangBarycentricSubdivCount`,
  `Papers.arxiv_2101_03727.zhangBarycentricSubdivCount_def`,
  `Papers.arxiv_2101_03727.zhangBarycentricSubdivCount_thirty`: Zhang's barycentric
  4-subtetrahedron refinement count `20 * nCubes` (`600` tetrahedra for `30` cubes).
* `Papers.arxiv_2101_03727.simplex3MonomialIntegral`,
  `Papers.arxiv_2101_03727.simplex3MonomialIntegral_eq_factorial`: exact barycentric 3-simplex
  monomial integral `i! j! k! l! / (i + j + k + l + 3)!`.
* `Papers.arxiv_2101_03727.forcingDualNorm_le_poincare_mul_norm`,
  `Papers.arxiv_2101_03727.norm_stokesInvOp_le_proj_add_apriori`,
  `Papers.arxiv_2101_03727.benchmark_girault_raviart_vs_kantorovich`,
  `Papers.arxiv_2101_03727.section5_repaired_bounds_refutation`,
  `Papers.arxiv_2101_03727.exists_nondegenerate_verified_ns_witness`: Remark 10 forcing dual-norm
  and Galerkin bounds, numerical comparison of the preprint's reported parameters, formal
  refutation of those coarse-mesh parameters under the repaired Section 4.2 bounds, and
  unconditional non-degenerate witness for `verified_stationary_ns_existence_uniqueness`.

## Source correspondence

* `manuscript.tex` (`arXiv:2101.03727v2`):
  * Section 5.1 (lines 889–890) & Section 5.3 (line 940): `zhangBarycentricSubdivCount`,
    `zhangBarycentricSubdivCount_thirty`.
  * Section 5.2 (line 915): `simplex3MonomialIntegral`, `simplex3MonomialIntegral_eq_factorial`.
  * Section 5.3 (lines 925–928): `perforatedCuboidSet`, `isOpen_perforatedCuboidSet`,
    `perforatedCuboidDomain`, `isBounded_perforatedCuboidSet`, `nonempty_perforatedCuboidSet`.
  * Section 5.3 & Remark 10 (lines 1013, 1023, 1035–1057):
    `forcingDualNorm_le_poincare_mul_norm`, `norm_stokesInvOp_le_proj_add_apriori`,
    `benchmark_girault_raviart_vs_kantorovich`, `section5_repaired_bounds_refutation`.

## Formalization Notes

`benchmark_girault_raviart_vs_kantorovich` verifies the arithmetic inequalities satisfied by the
numeric constants reported in Section 5.3 and Remark 10 (`manuscript.tex`, lines 1013, 1023, 1054).
However, `section5_repaired_bounds_refutation` proves that under the repaired Section 4.2 formulas
(`nsNu1Bound`, `nsNu2Bound`, `nsNu3Bound`, `nsInverseNormBound`), the reported 600-tetrahedron mesh
constants at $\varepsilon = 0.25$ yield $\kappa > 1$, and any mesh constants at $\varepsilon = 0.25$
with $\kappa < 1$ satisfy $K \ge 1/\varepsilon = 4 > 2.2090$ and hence $K^2 G \delta > 1/2$ for the
reported $\delta = 0.05743$ and $G = 0.9502$.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2101_03727

/-! ### Section 1: 3D Perforated Cuboid Domain and Zhang Barycentric Mesh Counts -/

/-- The 3D non-convex perforated cuboid domain
`Ω_ex = ((0, 1)² \ [0.25, 0.5]²) × (0, 0.5) ⊆ ℝ³` from Section 5.3 (line 927). -/
def perforatedCuboidSet : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (0 : ℝ) 1 ∧
    ¬ (x 0 ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) ∧ x 1 ∈ Set.Icc (1 / 4 : ℝ) (1 / 2)) ∧
    x 2 ∈ Set.Ioo (0 : ℝ) (1 / 2)}

/-- Unfolding formula for `perforatedCuboidSet`. -/
theorem perforatedCuboidSet_def :
    perforatedCuboidSet =
      {x : EuclideanSpace ℝ (Fin 3) | x 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (0 : ℝ) 1 ∧
        ¬ (x 0 ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) ∧ x 1 ∈ Set.Icc (1 / 4 : ℝ) (1 / 2)) ∧
        x 2 ∈ Set.Ioo (0 : ℝ) (1 / 2)} := by
  unfold perforatedCuboidSet; rfl

/-- `perforatedCuboidSet` is an open subset of `ℝ³`. -/
theorem isOpen_perforatedCuboidSet : IsOpen perforatedCuboidSet := by
  have hx0 : IsOpen {x : EuclideanSpace ℝ (Fin 3) | x.ofLp 0 ∈ Set.Ioo (0 : ℝ) 1} :=
    isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0)
  have hx1 : IsOpen {x : EuclideanSpace ℝ (Fin 3) | x.ofLp 1 ∈ Set.Ioo (0 : ℝ) 1} :=
    isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1)
  have hhole : IsClosed {x : EuclideanSpace ℝ (Fin 3) |
      x.ofLp 0 ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) ∧ x.ofLp 1 ∈ Set.Icc (1 / 4 : ℝ) (1 / 2)} :=
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0)).inter
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1))
  have hx2 : IsOpen {x : EuclideanSpace ℝ (Fin 3) | x.ofLp 2 ∈ Set.Ioo (0 : ℝ) (1 / 2)} :=
    isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2)
  have hset : perforatedCuboidSet =
      {x : EuclideanSpace ℝ (Fin 3) | x.ofLp 0 ∈ Set.Ioo (0 : ℝ) 1} ∩
      {x : EuclideanSpace ℝ (Fin 3) | x.ofLp 1 ∈ Set.Ioo (0 : ℝ) 1} ∩
      {x : EuclideanSpace ℝ (Fin 3) |
        x.ofLp 0 ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) ∧ x.ofLp 1 ∈ Set.Icc (1 / 4 : ℝ) (1 / 2)}ᶜ ∩
      {x : EuclideanSpace ℝ (Fin 3) | x.ofLp 2 ∈ Set.Ioo (0 : ℝ) (1 / 2)} := by
    ext x
    simp only [perforatedCuboidSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff]
    tauto
  rw [hset]
  exact ((hx0.inter hx1).inter hhole.isOpen_compl).inter hx2

/-- Bundled `Opens` domain `Ω_ex = ((0, 1)² \ [0.25, 0.5]²) × (0, 0.5)`. -/
def perforatedCuboidDomain : Opens (EuclideanSpace ℝ (Fin 3)) :=
  ⟨perforatedCuboidSet, isOpen_perforatedCuboidSet⟩

/-- Unfolding formula for `perforatedCuboidDomain`. -/
theorem perforatedCuboidDomain_def :
    (perforatedCuboidDomain : Set (EuclideanSpace ℝ (Fin 3))) = perforatedCuboidSet := by
  unfold perforatedCuboidDomain; rfl

/-- `perforatedCuboidSet` is bounded in `ℝ³`. -/
theorem isBounded_perforatedCuboidSet : IsBounded perforatedCuboidSet := by
  rw [isBounded_iff_forall_norm_le]
  refine ⟨Real.sqrt 3, fun x hx ↦ ?_⟩
  rcases hx with ⟨hx0, hx1, _, hx2⟩
  refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg 3)
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have h0 : x 0 ^ 2 ≤ 1 := by nlinarith [hx0.1, hx0.2]
  have h1 : x 1 ^ 2 ≤ 1 := by nlinarith [hx1.1, hx1.2]
  have h2 : x 2 ^ 2 ≤ 1 := by nlinarith [hx2.1, hx2.2]
  linarith

/-- `perforatedCuboidSet` is nonempty (witnessed by `(1 / 8, 1 / 8, 1 / 4)`). -/
theorem nonempty_perforatedCuboidSet : perforatedCuboidSet.Nonempty := by
  refine ⟨WithLp.toLp 2 ![1 / 8, 1 / 8, 1 / 4], ?_⟩
  simp only [perforatedCuboidSet, Set.mem_ofPred_eq, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Set.mem_Ioo, Set.mem_Icc]
  norm_num

/-- Total number of sub-tetrahedra `20 * nCubes` produced by subdividing `nCubes` cubes into `5`
tetrahedra each (`𝒯^h`) and applying Zhang's barycentric 4-subtetrahedron refinement (`𝒯^h_{SV}`,
Section 5.1 & Section 5.3, lines 889–890 & 940). -/
def zhangBarycentricSubdivCount (nCubes : ℕ) : ℕ :=
  4 * (5 * nCubes)

/-- Unfolding formula for `zhangBarycentricSubdivCount`. -/
theorem zhangBarycentricSubdivCount_def (nCubes : ℕ) :
    zhangBarycentricSubdivCount nCubes = 4 * (5 * nCubes) := by
  unfold zhangBarycentricSubdivCount; rfl

/-- For the benchmark subdivision of `30` cubes (`15` in the `(x, y)` cross-section times `2`
layers in `z`), Zhang's refinement produces `600` tetrahedra (line 940). -/
theorem zhangBarycentricSubdivCount_thirty :
    zhangBarycentricSubdivCount 30 = 600 := by decide

/-! ### Section 2: Exact VFEM Barycentric Monomial Integral on the Standard 3-Simplex -/

section SimplexIntegral

private lemma beta_intervalIntegral_succ (m n : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ m * (1 - t) ^ (n + 1) =
      ((n + 1 : ℝ) / (m + 1 : ℝ)) * ∫ t in (0 : ℝ)..1, t ^ (m + 1) * (1 - t) ^ n := by
  have hu : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (n + 1))
        (-((n + 1 : ℝ) * (1 - x) ^ n)) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
      simpa using HasDerivAt.const_sub (1 : ℝ) (hasDerivAt_id x)
    have hpow := (hasDerivAt_pow (n + 1) (1 - x)).comp x h1
    refine hpow.congr_deriv ?_
    push_cast; ring
  have hv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ t ^ (m + 1) / (m + 1 : ℝ)) (x ^ m) x := fun x _ ↦ by
    have hm : (m + 1 : ℝ) ≠ 0 := by positivity
    convert ((hasDerivAt_pow (m + 1) x).div_const (m + 1 : ℝ)) using 1
    push_cast; field_simp [hm]
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  have hbnd : (1 - (1 : ℝ)) ^ (n + 1) * ((1 : ℝ) ^ (m + 1) / (m + 1 : ℝ)) -
      (1 - (0 : ℝ)) ^ (n + 1) * ((0 : ℝ) ^ (m + 1) / (m + 1 : ℝ)) = 0 := by
    simp [zero_pow (Nat.succ_ne_zero n), zero_pow (Nat.succ_ne_zero m)]
  rw [hbnd] at hibp
  have hlhs : ∫ x in (0 : ℝ)..1, (1 - x) ^ (n + 1) * x ^ m =
      ∫ t in (0 : ℝ)..1, t ^ m * (1 - t) ^ (n + 1) :=
    intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
  have hrhs : ∫ x in (0 : ℝ)..1, -((n + 1 : ℝ) * (1 - x) ^ n) * (x ^ (m + 1) / (m + 1 : ℝ)) =
      -((n + 1 : ℝ) / (m + 1 : ℝ)) * ∫ t in (0 : ℝ)..1, t ^ (m + 1) * (1 - t) ^ n := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    ring
  rw [hlhs, hrhs] at hibp
  linarith

private lemma beta_intervalIntegral_eq_factorial (m n : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ m * (1 - t) ^ n =
      (Nat.factorial m * Nat.factorial n : ℝ) / (Nat.factorial (m + n + 1) : ℝ) := by
  induction n generalizing m with
  | zero =>
    simp only [pow_zero, mul_one, add_zero, Nat.factorial_zero, Nat.cast_one]
    rw [integral_pow]
    simp only [zero_pow (Nat.succ_ne_zero m), one_pow, sub_zero, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hm : (m + 1 : ℝ) ≠ 0 := by positivity
    have hf : (Nat.factorial m : ℝ) ≠ 0 := by positivity
    field_simp [hm, hf]
  | succ n ih =>
    rw [beta_intervalIntegral_succ, ih (m + 1)]
    have hm : (m + 1 : ℝ) ≠ 0 := by positivity
    have hfac_m : (Nat.factorial (m + 1) : ℝ) = (m + 1 : ℝ) * (Nat.factorial m : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac_n : (Nat.factorial (n + 1) : ℝ) = (n + 1 : ℝ) * (Nat.factorial n : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hsum_idx : m + 1 + n + 1 = m + (n + 1) + 1 := by omega
    rw [hsum_idx, hfac_m, hfac_n]
    field_simp [hm]

private lemma beta_intervalIntegral_scaled {a : ℝ} (ha : 0 ≤ a) (m n : ℕ) :
    ∫ t in (0 : ℝ)..a, t ^ m * (a - t) ^ n =
      a ^ (m + n + 1) *
        ((Nat.factorial m * Nat.factorial n : ℝ) / (Nat.factorial (m + n + 1) : ℝ)) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [zero_pow (by omega : m + n + 1 ≠ 0)]
  · have hsub : ∫ t in (0 : ℝ)..a, t ^ m * (a - t) ^ n =
        a * ∫ s in (0 : ℝ)..1, (a * s) ^ m * (a - a * s) ^ n := by
      have h := intervalIntegral.integral_comp_mul_left
        (fun t : ℝ ↦ t ^ m * (a - t) ^ n) ha_pos.ne' (a := 0) (b := 1)
      simp only [mul_zero, mul_one] at h
      rw [h, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ha_pos.ne', one_mul]
    rw [hsub]
    have hcongr : ∫ s in (0 : ℝ)..1, (a * s) ^ m * (a - a * s) ^ n =
        a ^ (m + n) * ∫ s in (0 : ℝ)..1, s ^ m * (1 - s) ^ n := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have ha_sub : a - a * s = a * (1 - s) := by ring
      rw [ha_sub, mul_pow, mul_pow, pow_add]
      ring
    rw [hcongr, beta_intervalIntegral_eq_factorial, ← mul_assoc, ← pow_succ']

/-- Iterated barycentric monomial integral
`∫_0^1 ∫_0^{1-u} ∫_0^{1-u-v} u^i v^j w^k (1 - u - v - w)^l dw dv du` on the standard 3-simplex
(Section 5.2, line 915). -/
def simplex3MonomialIntegral (i j k l : ℕ) : ℝ :=
  ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..(1 - u), ∫ w in (0 : ℝ)..(1 - u - v),
    u ^ i * v ^ j * w ^ k * (1 - u - v - w) ^ l

/-- **Exact VFEM barycentric monomial integral identity on the standard 3-simplex (Section 5.2,
line 915)**:
`∫_{Δ³} u^i v^j w^k (1 - u - v - w)^l dw dv du = i! j! k! l! / (i + j + k + l + 3)!`
(so over a tetrahedron `K` of volume `|K| = (1 / 6) |det J|`, the integral equals
`6 |K| i! j! k! l! / (i + j + k + l + 3)!`). -/
theorem simplex3MonomialIntegral_eq_factorial (i j k l : ℕ) :
    simplex3MonomialIntegral i j k l =
      (Nat.factorial i * Nat.factorial j * Nat.factorial k * Nat.factorial l : ℝ) /
        (Nat.factorial (i + j + k + l + 3) : ℝ) := by
  dsimp [simplex3MonomialIntegral]
  have hinner1 : ∀ u ∈ Set.uIcc (0 : ℝ) 1, ∀ v ∈ Set.uIcc (0 : ℝ) (1 - u),
      (∫ w in (0 : ℝ)..(1 - u - v), u ^ i * v ^ j * w ^ k * (1 - u - v - w) ^ l) =
        u ^ i * v ^ j *
          ((1 - u - v) ^ (k + l + 1) *
            ((Nat.factorial k * Nat.factorial l : ℝ) / (Nat.factorial (k + l + 1) : ℝ))) := by
    intro u hu v hv
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    have hu1 : 0 ≤ 1 - u := by linarith [hu.2]
    rw [Set.uIcc_of_le hu1] at hv
    have huv : 0 ≤ 1 - u - v := by linarith [hv.2]
    have hfactor : ∀ w : ℝ, u ^ i * v ^ j * w ^ k * (1 - u - v - w) ^ l =
        (u ^ i * v ^ j) * (w ^ k * ((1 - u - v) - w) ^ l) := fun w ↦ by ring
    simp_rw [hfactor]
    rw [intervalIntegral.integral_const_mul, beta_intervalIntegral_scaled huv k l]
  have hinner2 : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      (∫ v in (0 : ℝ)..(1 - u), ∫ w in (0 : ℝ)..(1 - u - v),
        u ^ i * v ^ j * w ^ k * (1 - u - v - w) ^ l) =
        u ^ i * ((1 - u) ^ (j + (k + l + 1) + 1) *
          (((Nat.factorial j * Nat.factorial (k + l + 1) : ℝ) /
              (Nat.factorial (j + (k + l + 1) + 1) : ℝ)) *
            ((Nat.factorial k * Nat.factorial l : ℝ) / (Nat.factorial (k + l + 1) : ℝ)))) := by
    intro u hu
    rw [intervalIntegral.integral_congr (hinner1 u hu)]
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    have hu1 : 0 ≤ 1 - u := by linarith [hu.2]
    have hfactor : ∀ v : ℝ, u ^ i * v ^ j *
        ((1 - u - v) ^ (k + l + 1) *
          ((Nat.factorial k * Nat.factorial l : ℝ) / (Nat.factorial (k + l + 1) : ℝ))) =
        (u ^ i * ((Nat.factorial k * Nat.factorial l : ℝ) / (Nat.factorial (k + l + 1) : ℝ))) *
          (v ^ j * ((1 - u) - v) ^ (k + l + 1)) := fun v ↦ by ring
    simp_rw [hfactor]
    rw [intervalIntegral.integral_const_mul, beta_intervalIntegral_scaled hu1 j (k + l + 1)]
    ring
  rw [intervalIntegral.integral_congr hinner2]
  have hfactor3 : ∀ u : ℝ, u ^ i * ((1 - u) ^ (j + (k + l + 1) + 1) *
      (((Nat.factorial j * Nat.factorial (k + l + 1) : ℝ) /
          (Nat.factorial (j + (k + l + 1) + 1) : ℝ)) *
        ((Nat.factorial k * Nat.factorial l : ℝ) / (Nat.factorial (k + l + 1) : ℝ)))) =
      (((Nat.factorial j * Nat.factorial (k + l + 1) : ℝ) /
          (Nat.factorial (j + (k + l + 1) + 1) : ℝ)) *
        ((Nat.factorial k * Nat.factorial l : ℝ) / (Nat.factorial (k + l + 1) : ℝ))) *
        (u ^ i * (1 - u) ^ (j + (k + l + 1) + 1)) := fun u ↦ by ring
  simp_rw [hfactor3]
  rw [intervalIntegral.integral_const_mul,
    beta_intervalIntegral_eq_factorial i (j + (k + l + 1) + 1)]
  have hkl_ne : (Nat.factorial (k + l + 1) : ℝ) ≠ 0 := by positivity
  have hjkl_ne : (Nat.factorial (j + (k + l + 1) + 1) : ℝ) ≠ 0 := by positivity
  have hidx : i + (j + (k + l + 1) + 1) + 1 = i + j + k + l + 3 := by omega
  rw [hidx]
  field_simp [hkl_ne, hjkl_ne]

end SimplexIntegral

/-! ### Section 3: Remark 10 Comparison Between Girault--Raviart and Newton--Kantorovich -/

section Remark10Comparison

variable {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
  [hΩ : Fact (IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 3))))]

/-- Local `NormedAddCommGroup` shortcut on `SolenoidalSpace Ω`. -/
local instance instPCE10SolenoidalNormedAddCommGroup :
    NormedAddCommGroup (SolenoidalSpace Ω) := Submodule.normedAddCommGroup _

/-- Local `InnerProductSpace` shortcut on `SolenoidalSpace Ω`. -/
local instance instPCE10SolenoidalInnerProductSpace :
    InnerProductSpace ℝ (SolenoidalSpace Ω) := Submodule.innerProductSpace _

/-- Local `NormedSpace` shortcut on `SolenoidalSpace Ω`. -/
local instance instPCE10SolenoidalNormedSpace :
    NormedSpace ℝ (SolenoidalSpace Ω) := InnerProductSpace.toNormedSpace

/-- **Dual forcing norm bound `‖f‖_{V*} ≤ C_P ‖f‖_{L²(Ω)}` (Section 5.3, Remark 10, line 1041)**.
-/
theorem forcingDualNorm_le_poincare_mul_norm {Cp : ℝ} (hCp : 0 ≤ Cp)
    (hpoin : ∀ v : SolenoidalSpace Ω, ‖solenoidalToL2CLM v‖ ≤ Cp * ‖v‖) (f : L2Vec3 Ω) :
    forcingDualNorm f ≤ Cp * ‖f‖ := by
  rw [forcingDualNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hCp (norm_nonneg f)) fun v ↦ ?_
  rw [Real.norm_eq_abs, l2ToSolenoidalDualCLM_apply]
  calc |⟪f, solenoidalToL2CLM v⟫_ℝ|
      ≤ ‖f‖ * ‖solenoidalToL2CLM v‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖f‖ * (Cp * ‖v‖) := mul_le_mul_of_nonneg_left (hpoin v) (norm_nonneg f)
    _ = Cp * ‖f‖ * ‖v‖ := by ring

/-- **Galerkin + a priori decomposition of `‖Δ_s⁻¹ f‖_{V}` (Section 5.3, Remark 10, line 1047)**:
`‖Δ_s⁻¹ f‖_{V} ≤ ‖P_h (Δ_s⁻¹ f)‖_{V} + ‖(I - P_h)(Δ_s⁻¹ f)‖_{V}`. -/
theorem norm_stokesInvOp_le_proj_add_apriori (Vh : Submodule ℝ (SolenoidalSpace Ω))
    [Vh.HasOrthogonalProjection] (f : L2Vec3 Ω) :
    ‖stokesInvOp Ω f‖ ≤
      ‖Vh.orthogonalProjectionOnto (stokesInvOp Ω f)‖ +
        ‖stokesInvOp Ω f -
          (Vh.orthogonalProjectionOnto (stokesInvOp Ω f) : SolenoidalSpace Ω)‖ := by
  set u := stokesInvOp Ω f
  set uh : SolenoidalSpace Ω := (Vh.orthogonalProjectionOnto u : SolenoidalSpace Ω)
  have hsplit : u = uh + (u - uh) := by abel
  calc ‖u‖ = ‖uh + (u - uh)‖ := congrArg norm hsplit
    _ ≤ ‖uh‖ + ‖u - uh‖ := norm_add_le _ _
    _ = ‖Vh.orthogonalProjectionOnto u‖ + ‖u - uh‖ := by rw [Submodule.norm_coe]

end Remark10Comparison

/-- **Benchmark parameter verification for Section 5.3 & Remark 10 (lines 1013, 1023, 1054)**:
for the 3D perforated cuboid benchmark (`ε = 0.25`, `N ≤ 0.4751`, `‖f‖_{V*} ≤ 0.182`), the
Girault–Raviart condition fails (`N ‖f‖_{V*} / ε² > 1`), whereas the preprint's reported numerical
constants (`τ = 1.0016`, `ν₁ = 1.1663`, `ν₂ = 0.2768`, `ν₃ = 0.2916`, `C_{h,𝒜} = 0.3568`,
`K = 2.2090`, `δ = 0.05743`, `G = 0.9502`) satisfy the arithmetic inequalities `κ < 1` and
`K² G δ < 1 / 2` (see `section5_repaired_bounds_refutation` for why these reported constants fail
the repaired Section 4.2 bounds). -/
theorem benchmark_girault_raviart_vs_kantorovich :
    (1 : ℝ) < (4751 / 10000 : ℝ) * (182 / 1000) / (1 / 4) ^ 2 ∧
      nakaoKappa (10016 / 10000) (11663 / 10000) (2768 / 10000) (2916 / 10000)
        (3568 / 10000) < 1 ∧
      (2209 / 1000 : ℝ) ^ 2 * (9502 / 10000) * (5743 / 100000) < 1 / 2 := by
  rw [nakaoKappa_def]
  norm_num

/-- **Refutation of Section 5.3 coarse-mesh constants under the repaired Section 4.2 bounds**:
at `ε = 1 / 4`, `C_P = 0.0846`, `C_h = 0.08548`, `C_{h,𝒜} = 0.3568`, `τ = 1.0016`,
`‖uHat‖_∞ = 0.1466`, `‖∇uHat‖_∞ = 11.8763`, `δ = 0.05743`, and `G = 0.9502`:
1. Both with the reported `C_{h,𝒜} = 0.3568` and with exact `C_h / ε = 0.34192`, the repaired
   Section 4.2 formulas give `κ > 1` (contraction fails on the 600-tetrahedron mesh).
2. For *any* nonnegative constants `(Cp', Ch', τ', Uinf', DUinf')` satisfying `κ < 1` at
   `ε = 1 / 4`, `4 ≤ nsInverseNormBound (1 / 4) Cp' Ch' τ' Uinf' DUinf'` (strictly exceeding
   the reported `K = 2.2090`) and `K² G δ > 1 / 2` for every `K ≥ 4`. -/
theorem section5_repaired_bounds_refutation :
    let ε : ℝ := 1 / 4
    let Cp : ℝ := 846 / 10000
    let Ch : ℝ := 8548 / 100000
    let ChA : ℝ := 3568 / 10000
    let τ : ℝ := 10016 / 10000
    let Uinf : ℝ := 1466 / 10000
    let DUinf : ℝ := 118763 / 10000
    let δ : ℝ := 5743 / 100000
    let G : ℝ := 9502 / 10000
    (1 < nakaoKappa τ (nsNu1Bound ε Cp Ch Uinf DUinf) (nsNu2Bound Cp Uinf DUinf)
        (nsNu3Bound Ch Uinf DUinf) ChA) ∧
      (1 < nakaoKappa τ (nsNu1Bound ε Cp Ch Uinf DUinf) (nsNu2Bound Cp Uinf DUinf)
        (nsNu3Bound Ch Uinf DUinf) (Ch / ε)) ∧
      (∀ {Cp' Ch' τ' Uinf' DUinf' : ℝ},
        0 ≤ Cp' → 0 ≤ Ch' → 0 ≤ τ' → 0 ≤ Uinf' → 0 ≤ DUinf' →
        nakaoKappa τ' (nsNu1Bound ε Cp' Ch' Uinf' DUinf') (nsNu2Bound Cp' Uinf' DUinf')
          (nsNu3Bound Ch' Uinf' DUinf') (Ch' / ε) < 1 →
        4 ≤ nsInverseNormBound ε Cp' Ch' τ' Uinf' DUinf' ∧
          (2209 / 1000 : ℝ) < nsInverseNormBound ε Cp' Ch' τ' Uinf' DUinf' ∧
          (1 / 2 : ℝ) < nsInverseNormBound ε Cp' Ch' τ' Uinf' DUinf' ^ 2 * G * δ) ∧
      (∀ {K : ℝ}, 4 ≤ K → (1 / 2 : ℝ) < K ^ 2 * G * δ) := by
  intro ε Cp Ch ChA τ Uinf DUinf δ G
  have hsqrt3 : (1 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hν₃_gt : (319 / 100 : ℝ) < nsNu3Bound Ch Uinf DUinf := by
    rw [nsNu3Bound_def]
    dsimp only [Ch, Uinf, DUinf]
    nlinarith
  have hterm_nonneg : ∀ C : ℝ, 0 ≤ C →
      0 ≤ τ * nsNu1Bound ε Cp Ch Uinf DUinf * nsNu2Bound Cp Uinf DUinf * C := by
    intro C hC
    rw [nsNu1Bound_def, nsNu2Bound_def]
    dsimp only [ε, Cp, Ch, τ, Uinf, DUinf]
    positivity
  have hκ₁ : 1 < nakaoKappa τ (nsNu1Bound ε Cp Ch Uinf DUinf) (nsNu2Bound Cp Uinf DUinf)
      (nsNu3Bound Ch Uinf DUinf) ChA := by
    rw [nakaoKappa_def, add_mul]
    have h0 := hterm_nonneg ChA (by norm_num [ChA])
    have h1 : (1 : ℝ) < nsNu3Bound Ch Uinf DUinf * ChA := by
      dsimp only [ChA]; linarith
    linarith
  have hκ₂ : 1 < nakaoKappa τ (nsNu1Bound ε Cp Ch Uinf DUinf) (nsNu2Bound Cp Uinf DUinf)
      (nsNu3Bound Ch Uinf DUinf) (Ch / ε) := by
    rw [nakaoKappa_def, add_mul]
    have h0 := hterm_nonneg (Ch / ε) (by norm_num [Ch, ε])
    have h1 : (1 : ℝ) < nsNu3Bound Ch Uinf DUinf * (Ch / ε) := by
      dsimp only [Ch, ε]; linarith
    linarith
  have hK_ge : ∀ {K : ℝ}, 4 ≤ K → (1 / 2 : ℝ) < K ^ 2 * G * δ := by
    intro K hK
    have hsq : (16 : ℝ) ≤ K ^ 2 := by nlinarith
    dsimp only [G, δ]
    linarith
  refine ⟨hκ₁, hκ₂, ?_, hK_ge⟩
  intro Cp' Ch' τ' Uinf' DUinf' hCp' hCh' hτ' hU' hDU' hκ'
  have h4 : 4 ≤ nsInverseNormBound ε Cp' Ch' τ' Uinf' DUinf' := by
    have h := one_div_le_nsInverseNormBound (by norm_num : (0 : ℝ) < ε)
      hCp' hCh' hτ' hU' hDU' hκ'
    norm_num [ε] at h
    exact h
  exact ⟨h4, by linarith, hK_ge h4⟩

/-! ### Section 4: Unconditional Non-Degenerate End-to-End Verification Witness -/

section NondegenerateWitness

attribute [local instance]
  TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-- Local `NormedAddCommGroup` shortcut on `SobolevH10Vec Ω`. -/
local instance instPCENSobolevNormedAddCommGroup
    (Ω : Opens (EuclideanSpace ℝ (Fin 3))) :
    NormedAddCommGroup (TauCeti.PDE.SobolevH10Vec Ω) := inferInstance

/-- Local `InnerProductSpace` shortcut on `SobolevH10Vec Ω`. -/
local instance instPCENSobolevInnerProductSpace
    (Ω : Opens (EuclideanSpace ℝ (Fin 3))) :
    InnerProductSpace ℝ (TauCeti.PDE.SobolevH10Vec Ω) := inferInstance

/-- Local `NormedSpace` shortcut on `SobolevH10Vec Ω`. -/
local instance instPCENSobolevNormedSpace
    (Ω : Opens (EuclideanSpace ℝ (Fin 3))) :
    NormedSpace ℝ (TauCeti.PDE.SobolevH10Vec Ω) := inferInstance

/-- Local `NormedAddCommGroup` shortcut on `L2Vec3 Ω`. -/
local instance instPCENL2Vec3NormedAddCommGroup
    (Ω : Opens (EuclideanSpace ℝ (Fin 3))) : NormedAddCommGroup (L2Vec3 Ω) := inferInstance

/-- Local `InnerProductSpace` shortcut on `L2Vec3 Ω`. -/
local instance instPCENL2Vec3InnerProductSpace
    (Ω : Opens (EuclideanSpace ℝ (Fin 3))) : InnerProductSpace ℝ (L2Vec3 Ω) := inferInstance

/-- Local `NormedSpace` shortcut on `L2Vec3 Ω`. -/
local instance instPCENL2Vec3NormedSpace
    (Ω : Opens (EuclideanSpace ℝ (Fin 3))) : NormedSpace ℝ (L2Vec3 Ω) := inferInstance

variable {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
  [hΩ : Fact (IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 3))))]

/-- Local `NormedAddCommGroup` shortcut on `SolenoidalSpace Ω`. -/
local instance instPCENWSolenoidalNormedAddCommGroup :
    NormedAddCommGroup (SolenoidalSpace Ω) := Submodule.normedAddCommGroup _

/-- Local `InnerProductSpace` shortcut on `SolenoidalSpace Ω`. -/
local instance instPCENWSolenoidalInnerProductSpace :
    InnerProductSpace ℝ (SolenoidalSpace Ω) := Submodule.innerProductSpace _

/-- Local `NormedSpace` shortcut on `SolenoidalSpace Ω`. -/
local instance instPCENWSolenoidalNormedSpace :
    NormedSpace ℝ (SolenoidalSpace Ω) := InnerProductSpace.toNormedSpace

private theorem clm_id_isInvertible {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (ContinuousLinearMap.id ℝ E).IsInvertible :=
  ⟨ContinuousLinearEquiv.refl ℝ E, rfl⟩

private theorem norm_clm_id_inverse_le_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ‖(ContinuousLinearMap.id ℝ E).inverse‖ ≤ (1 : ℝ) := by
  have hinv : (ContinuousLinearMap.id ℝ E).inverse = ContinuousLinearMap.id ℝ E :=
    ContinuousLinearMap.inverse_equiv (ContinuousLinearEquiv.refl ℝ E)
  rw [hinv]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp

private theorem zero_solenoidal_comp_eq (i : Fin 3) :
    ((0 : SolenoidalSpace Ω).1.toSobolev i : TauCeti.W1p volume Ω 2) = 0 := by
  rw [Submodule.coe_zero, DirichletH10Vec.toSobolev_zero, PiLp.zero_apply, ZeroMemClass.coe_zero]

private theorem zero_solenoidal_value_bdd (i : Fin 3) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))),
      |(TauCeti.W1p.value ((0 : SolenoidalSpace Ω).1.toSobolev i : TauCeti.W1p volume Ω 2) :
        EuclideanSpace ℝ (Fin 3) → ℝ) x| ≤ (0 : ℝ) := by
  rw [zero_solenoidal_comp_eq, TauCeti.W1p.value_zero]
  filter_upwards [MeasureTheory.Lp.coeFn_zero ℝ 2
    (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))] with x hx
  rw [show ((0 : MeasureTheory.Lp ℝ 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))) :
      EuclideanSpace ℝ (Fin 3) → ℝ) x = 0 from hx, abs_zero]

private theorem zero_solenoidal_grad_bdd (i j : Fin 3) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))),
      |(TauCeti.PDE.w1pPartialDerivL (Ω := Ω) i
        ((0 : SolenoidalSpace Ω).1.toSobolev j : TauCeti.W1p volume Ω 2) :
        EuclideanSpace ℝ (Fin 3) → ℝ) x| ≤ (0 : ℝ) := by
  rw [zero_solenoidal_comp_eq, map_zero]
  filter_upwards [MeasureTheory.Lp.coeFn_zero ℝ 2
    (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))] with x hx
  rw [show ((0 : MeasureTheory.Lp ℝ 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))) :
      EuclideanSpace ℝ (Fin 3) → ℝ) x = 0 from hx, abs_zero]

private theorem nakaoGalerkinOp_zero_deriv_eq_id
    (Vh : Submodule ℝ (SolenoidalSpace Ω)) [Vh.HasOrthogonalProjection] :
    nakaoGalerkinOp Vh
      ((stokesLinearEquiv (Ω := Ω) one_ne_zero).symm.toContinuousLinearMap.comp
        (nsNonlinearDerivOp (Ω := Ω) 0)) = ContinuousLinearMap.id ℝ Vh := by
  have hderiv0 : ((stokesLinearEquiv (Ω := Ω) one_ne_zero).symm.toContinuousLinearMap.comp
      (nsNonlinearDerivOp (Ω := Ω) 0)) = 0 :=
    ContinuousLinearMap.ext fun w ↦ by simp [nsNonlinearDerivOp_apply]
  rw [hderiv0]
  exact ContinuousLinearMap.ext fun u ↦ by simp [nakaoGalerkinOp_apply]

private theorem witness_solenoidalToL2CLM_ne_zero
    {v₀ : SolenoidalSpace Ω} (hv₀ : v₀ ≠ 0) : solenoidalToL2CLM v₀ ≠ 0 := by
  intro h0
  have hinj := TauCeti.PDE.sobolevH10VecValueL_injective (Ω := Ω)
    (by simpa [solenoidalToL2CLM_apply] using h0 :
      TauCeti.PDE.sobolevH10VecValueL (Ω := Ω) v₀.1.toSobolev =
        TauCeti.PDE.sobolevH10VecValueL (Ω := Ω) 0)
  exact hv₀ (Subtype.ext (DirichletH10Vec.ext hinj))

private theorem witness_heig (v : SolenoidalSpace Ω) :
    (1 / (‖solenoidalToL2CLM (Ω := Ω)‖ + 1) ^ 2) * ‖solenoidalToL2CLM v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  set C : ℝ := ‖solenoidalToL2CLM (Ω := Ω)‖ + 1
  have hC_pos : 0 < C := by positivity
  have hnorm : ‖solenoidalToL2CLM v‖ ≤ C * ‖v‖ :=
    (solenoidalToL2CLM (Ω := Ω)).le_opNorm v |>.trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v))
  have hsq : ‖solenoidalToL2CLM v‖ ^ 2 ≤ (C * ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [one_div_mul_eq_div, div_le_iff₀ (sq_pos_of_pos hC_pos)]
  linarith [show (C * ‖v‖) ^ 2 = ‖v‖ ^ 2 * C ^ 2 by ring]

private theorem witness_hκ_est (Vh : Submodule ℝ (SolenoidalSpace Ω))
    [Vh.HasOrthogonalProjection] (a : L2Vec3 Ω) :
    ‖stokesInvOp Ω a - (Vh.orthogonalProjectionOnto (stokesInvOp Ω a) : SolenoidalSpace Ω)‖ ≤
      ‖stokesInvOp Ω‖ * ‖a‖ := by
  set u : SolenoidalSpace Ω := stokesInvOp Ω a
  set p : SolenoidalSpace Ω := (Vh.orthogonalProjectionOnto u : SolenoidalSpace Ω)
  have hp_mem : p ∈ Vh := (Vh.orthogonalProjectionOnto u).2
  have horth : u - p ∈ Vhᗮ := Submodule.sub_starProjection_mem_orthogonal u
  have hip : ⟪p, u - p⟫_ℝ = 0 := Submodule.inner_right_of_mem_orthogonal hp_mem horth
  have hsq : ‖u - p‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    have hsplit : u = p + (u - p) := by abel
    conv_rhs => rw [hsplit, norm_add_sq_real, hip, mul_zero, add_zero]
    linarith [sq_nonneg ‖p‖]
  exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).trans ((stokesInvOp Ω).le_opNorm a)

private theorem witness_hg_spec (f : L2Vec3 Ω) (v : SolenoidalSpace Ω) :
    ⟪-f, solenoidalToL2CLM v⟫_ℝ =
      convectiveBilinOp (Ω := Ω) 0 0 v - ⟪f, solenoidalToL2CLM v⟫_ℝ := by
  simp only [map_zero, zero_apply, zero_sub, inner_neg_left]

private theorem witness_hK_eq (Cp Ch : ℝ) :
    nsInverseNormBound 1 Cp Ch 1 0 0 = 1 := by
  rw [nsInverseNormBound_def, nsNu1Bound_def, nsNu2Bound_def, nsNu3Bound_def]
  simp only [mul_zero, add_zero, zero_mul, zero_div]
  rw [nakaoMatrix_zero_perturbation, matrixSpectralNorm2_one, div_one]

private theorem witness_hδ_le {Cp η : ℝ} (hCp : 0 ≤ Cp) (hη : 0 < η)
    (p₀ : HDivMat3 Ω) (pHat : HDivMat3 Ω) (v₀ : SolenoidalSpace Ω)
    (hp_field : pHat.field = η • p₀.field) (hp_div : pHat.div = η • p₀.div) :
    nsResidualBound 1 0 Cp 0 pHat (-(η • solenoidalToL2CLM v₀))
        (ContinuousLinearMap.id ℝ (L2Vec3 Ω)) ≤
      η * (‖p₀.field‖ + Cp * (‖solenoidalToL2CLM v₀‖ + ‖p₀.div‖)) := by
  rw [nsResidualBound_def]
  simp only [map_zero, zero_sub, norm_neg, one_mul, ContinuousLinearMap.id_apply, sub_self,
    norm_zero, mul_zero, add_zero, one_smul]
  have hf1 : ‖pHat.field‖ = η * ‖p₀.field‖ := by
    rw [hp_field, norm_smul, Real.norm_of_nonneg hη.le]
  have hf2 : ‖-(η • solenoidalToL2CLM v₀) - pHat.div‖ ≤
      η * (‖solenoidalToL2CLM v₀‖ + ‖p₀.div‖) := by
    calc ‖-(η • solenoidalToL2CLM v₀) - pHat.div‖
        = ‖-(η • solenoidalToL2CLM v₀) - η • p₀.div‖ := by rw [hp_div]
      _ ≤ ‖-(η • solenoidalToL2CLM v₀)‖ + ‖η • p₀.div‖ := norm_sub_le _ _
      _ = η * ‖solenoidalToL2CLM v₀‖ + η * ‖p₀.div‖ := by
          rw [norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg hη.le]
      _ = η * (‖solenoidalToL2CLM v₀‖ + ‖p₀.div‖) := by ring
  have hmul : Cp * ‖-(η • solenoidalToL2CLM v₀) - pHat.div‖ ≤
      Cp * (η * (‖solenoidalToL2CLM v₀‖ + ‖p₀.div‖)) :=
    mul_le_mul_of_nonneg_left hf2 hCp
  linarith

private theorem witness_huStar_ne {η : ℝ} (hη : 0 < η) {v₀ uStar : SolenoidalSpace Ω}
    (hv₀_l2 : solenoidalToL2CLM v₀ ≠ 0)
    (huStar : nsOperator 1 (η • solenoidalToL2CLM v₀) uStar = 0) :
    uStar ≠ 0 := by
  intro h0
  have happ := congrArg (fun ℓ : StrongDual ℝ (SolenoidalSpace Ω) ↦ ℓ v₀) huStar
  rw [h0, nsOperator_apply, zero_apply] at happ
  simp only [inner_zero_left, mul_zero, map_zero, zero_apply, add_zero, zero_sub] at happ
  have hpos : 0 < ⟪η • solenoidalToL2CLM v₀, solenoidalToL2CLM v₀⟫_ℝ := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    exact mul_pos hη (sq_pos_of_pos (norm_pos_iff.mpr hv₀_l2))
  linarith

/-- **Unconditional non-degenerate witness for `verified_stationary_ns_existence_uniqueness`**:
on any nonempty bounded open domain `Ω ⊆ ℝ³`, there exist a nontrivial finite-dimensional
subspace `Vh ≠ ⊥`, a nonzero flux `pHat : HDivMat3 Ω` (`pHat.field ≠ 0`, `pHat.div ≠ 0`), nonzero
forcing `f ≠ 0`, `g = -f ≠ 0`, `πh = id`, and verified constants `(ε = 1, lam1, C0h = 0, κh, τ = 1,
Uinf = 0, DUinf = 0)` satisfying all hypotheses of `verified_stationary_ns_existence_uniqueness` and
yielding a unique nonzero stationary Navier–Stokes solution `uStar ≠ 0` around `uHat = 0`. -/
theorem exists_nondegenerate_verified_ns_witness
    (hneb : (Ω : Set (EuclideanSpace ℝ (Fin 3))).Nonempty) :
    ∃ (Vh : Submodule ℝ (SolenoidalSpace Ω)) (_ : Vh.HasOrthogonalProjection)
      (uHat : SolenoidalSpace Ω) (pHat : HDivMat3 Ω) (f g : L2Vec3 Ω)
      (πh : L2Vec3 Ω →L[ℝ] L2Vec3 Ω) (lam1 C0h κh τ Uinf DUinf : ℝ),
      Vh ≠ ⊥ ∧ pHat.field ≠ 0 ∧ pHat.div ≠ 0 ∧ f ≠ 0 ∧ g ≠ 0 ∧
      0 < lam1 ∧ 0 ≤ C0h ∧ 0 ≤ κh ∧ 0 ≤ τ ∧ 0 ≤ Uinf ∧ 0 ≤ DUinf ∧
      (∀ v : SolenoidalSpace Ω, lam1 * ‖solenoidalToL2CLM v‖ ^ 2 ≤ ‖v‖ ^ 2) ∧
      (∀ a b : L2Vec3 Ω, ⟪a - πh a, πh b⟫_ℝ = 0) ∧
      (∀ v : SolenoidalSpace Ω,
        ‖solenoidalToL2CLM v - πh (solenoidalToL2CLM v)‖ ≤ C0h * ‖v‖) ∧
      (∀ a : L2Vec3 Ω,
        ‖stokesInvOp Ω (πh a) -
          (Vh.orthogonalProjectionOnto (stokesInvOp Ω (πh a)) : SolenoidalSpace Ω)‖ ≤
          κh * ‖πh a‖) ∧
      (∀ i : Fin 3,
        ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))),
          |(TauCeti.W1p.value (uHat.1.toSobolev i : TauCeti.W1p volume Ω 2) :
            EuclideanSpace ℝ (Fin 3) → ℝ) x| ≤ Uinf) ∧
      (∀ i j : Fin 3,
        ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))),
          |(TauCeti.PDE.w1pPartialDerivL (Ω := Ω) i
            (uHat.1.toSobolev j : TauCeti.W1p volume Ω 2) :
            EuclideanSpace ℝ (Fin 3) → ℝ) x| ≤ DUinf) ∧
      (∀ v : SolenoidalSpace Ω,
        ⟪g, solenoidalToL2CLM v⟫_ℝ =
          convectiveBilinOp uHat uHat v - ⟪f, solenoidalToL2CLM v⟫_ℝ) ∧
      (nakaoGalerkinOp Vh
        ((stokesLinearEquiv (Ω := Ω) one_ne_zero).symm.toContinuousLinearMap.comp
          (nsNonlinearDerivOp uHat))).IsInvertible ∧
      ‖(nakaoGalerkinOp Vh
        ((stokesLinearEquiv (Ω := Ω) one_ne_zero).symm.toContinuousLinearMap.comp
          (nsNonlinearDerivOp uHat))).inverse‖ ≤ τ ∧
      0 < nsInverseNormBound 1 (stokesPoincareConstOfEig lam1)
        (stokesAPrioriConst κh C0h) τ Uinf DUinf ∧
      nakaoKappa τ
        (nsNu1Bound 1 (stokesPoincareConstOfEig lam1) (stokesAPrioriConst κh C0h) Uinf DUinf)
        (nsNu2Bound (stokesPoincareConstOfEig lam1) Uinf DUinf)
        (nsNu3Bound (stokesAPrioriConst κh C0h) Uinf DUinf)
        (stokesAPrioriConst κh C0h / 1) < 1 ∧
      nsInverseNormBound 1 (stokesPoincareConstOfEig lam1)
        (stokesAPrioriConst κh C0h) τ Uinf DUinf ^ 2 *
        plumSpectralLipConst lam1 *
        nsResidualBound 1 C0h (stokesPoincareConstOfEig lam1) uHat pHat g πh ≤ 1 / 2 ∧
      ∃! uStar : SolenoidalSpace Ω,
        uStar ≠ 0 ∧
        uStar ∈ Metric.closedBall uHat (kantorovichVerificationRadius
          (nsInverseNormBound 1 (stokesPoincareConstOfEig lam1)
            (stokesAPrioriConst κh C0h) τ Uinf DUinf *
            nsResidualBound 1 C0h (stokesPoincareConstOfEig lam1) uHat pHat g πh)
          (nsInverseNormBound 1 (stokesPoincareConstOfEig lam1)
            (stokesAPrioriConst κh C0h) τ Uinf DUinf *
            plumSpectralLipConst lam1)) ∧
        nsOperator 1 f uStar = 0 := by
  obtain ⟨v₀, hv₀⟩ := @exists_ne (SolenoidalSpace Ω) (nontrivial_solenoidalSpace hneb) 0
  let Vh : Submodule ℝ (SolenoidalSpace Ω) := Submodule.span ℝ ({v₀} : Set (SolenoidalSpace Ω))
  have : FiniteDimensional ℝ Vh := FiniteDimensional.span_of_finite ℝ (Set.finite_singleton v₀)
  have hVh_proj : Vh.HasOrthogonalProjection := inferInstance
  have hVh_ne : Vh ≠ ⊥ := by
    intro hbot
    have hv_mem : v₀ ∈ Vh := Submodule.subset_span (Set.mem_singleton v₀)
    rw [hbot, Submodule.mem_bot] at hv_mem
    exact hv₀ hv_mem
  obtain ⟨p₀, _, _, hp₀_field, hp₀_div, _, _, _⟩ :=
    exists_nondegenerate_hdivMat3_witness (Ω := Ω) hneb
  have hv₀_l2_ne : solenoidalToL2CLM v₀ ≠ 0 := witness_solenoidalToL2CLM_ne_zero hv₀
  let lam1 : ℝ := 1 / (‖solenoidalToL2CLM (Ω := Ω)‖ + 1) ^ 2
  have hlam : 0 < lam1 := by positivity
  let Cp : ℝ := stokesPoincareConstOfEig lam1
  let κh : ℝ := ‖stokesInvOp Ω‖
  have hκh_nonneg : 0 ≤ κh := norm_nonneg _
  let πh : L2Vec3 Ω →L[ℝ] L2Vec3 Ω := ContinuousLinearMap.id ℝ (L2Vec3 Ω)
  have hπ_orth : ∀ a b : L2Vec3 Ω, ⟪a - πh a, πh b⟫_ℝ = 0 := fun a b ↦ by
    dsimp only [πh]; rw [ContinuousLinearMap.id_apply, sub_self, inner_zero_left]
  have hπ_err : ∀ v : SolenoidalSpace Ω,
      ‖solenoidalToL2CLM v - πh (solenoidalToL2CLM v)‖ ≤ 0 * ‖v‖ := fun v ↦ by
    dsimp only [πh]; rw [ContinuousLinearMap.id_apply, sub_self, norm_zero, zero_mul]
  let G : ℝ := plumSpectralLipConst lam1
  have hG_pos : 0 < G := plumSpectralLipConst_pos hlam
  let M : ℝ := ‖p₀.field‖ + Cp * (‖solenoidalToL2CLM v₀‖ + ‖p₀.div‖)
  have hM_pos : 0 < M := by
    have hp_pos : 0 < ‖p₀.field‖ := norm_pos_iff.mpr hp₀_field
    have htail : 0 ≤ Cp * (‖solenoidalToL2CLM v₀‖ + ‖p₀.div‖) :=
      mul_nonneg (stokesPoincareConstOfEig_nonneg lam1) (by positivity)
    linarith
  let η : ℝ := 1 / (2 * (G * M + 1))
  have hη_pos : 0 < η := by positivity
  let pHat : HDivMat3 Ω :=
    { field := η • p₀.field
      div := η • p₀.div
      div_eq := fun i ψ ↦ by
        simp only [PiLp.smul_apply, real_inner_smul_left, p₀.div_eq i ψ, Finset.mul_sum, mul_neg] }
  let f : L2Vec3 Ω := η • solenoidalToL2CLM v₀
  have hf_ne : f ≠ 0 := smul_ne_zero hη_pos.ne' hv₀_l2_ne
  have hTInv :
      (nakaoGalerkinOp Vh
        ((stokesLinearEquiv (Ω := Ω) one_ne_zero).symm.toContinuousLinearMap.comp
          (nsNonlinearDerivOp (Ω := Ω) 0))).IsInvertible := by
    rw [nakaoGalerkinOp_zero_deriv_eq_id]
    exact clm_id_isInvertible
  have hTNorm :
      ‖(nakaoGalerkinOp Vh
        ((stokesLinearEquiv (Ω := Ω) one_ne_zero).symm.toContinuousLinearMap.comp
          (nsNonlinearDerivOp (Ω := Ω) 0))).inverse‖ ≤ (1 : ℝ) := by
    rw [nakaoGalerkinOp_zero_deriv_eq_id]
    exact norm_clm_id_inverse_le_one
  let Ch : ℝ := stokesAPrioriConst κh 0
  have hκ : nakaoKappa 1
      (nsNu1Bound 1 Cp Ch 0 0) (nsNu2Bound Cp 0 0) (nsNu3Bound Ch 0 0) (Ch / 1) < 1 := by
    rw [nakaoKappa_def, nsNu1Bound_def, nsNu2Bound_def, nsNu3Bound_def]
    norm_num
  have hK_eq : nsInverseNormBound 1 Cp Ch 1 0 0 = 1 := witness_hK_eq Cp Ch
  have hK_pos : 0 < nsInverseNormBound 1 Cp Ch 1 0 0 := by rw [hK_eq]; norm_num
  have hδ_le : nsResidualBound 1 0 Cp 0 pHat (-f) πh ≤ η * M :=
    witness_hδ_le (stokesPoincareConstOfEig_nonneg lam1) hη_pos p₀ pHat v₀ rfl rfl
  have hKanto :
      nsInverseNormBound 1 Cp Ch 1 0 0 ^ 2 * G *
        nsResidualBound 1 0 Cp 0 pHat (-f) πh ≤ 1 / 2 := by
    rw [hK_eq, one_pow, one_mul]
    calc G * nsResidualBound 1 0 Cp 0 pHat (-f) πh
        ≤ G * (η * M) := mul_le_mul_of_nonneg_left hδ_le hG_pos.le
      _ = (G * M) / (2 * (G * M + 1)) := by dsimp only [η]; ring
      _ ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
  obtain ⟨uStar, ⟨huStar_mem, huStar_zero⟩, hu_uniq⟩ :=
    verified_stationary_ns_existence_uniqueness Vh 0 pHat f (-f) πh
      one_pos hlam le_rfl hκh_nonneg zero_le_one le_rfl le_rfl
      witness_heig hπ_orth hπ_err (fun a ↦ witness_hκ_est Vh a)
      zero_solenoidal_value_bdd zero_solenoidal_grad_bdd
      (witness_hg_spec f) hTInv hTNorm hK_pos hκ hKanto
  have huStar_ne : uStar ≠ 0 := witness_huStar_ne hη_pos hv₀_l2_ne huStar_zero
  refine ⟨Vh, hVh_proj, 0, pHat, f, -f, πh, lam1, 0, κh, 1, 0, 0,
    hVh_ne, smul_ne_zero hη_pos.ne' hp₀_field, smul_ne_zero hη_pos.ne' hp₀_div,
    hf_ne, neg_ne_zero.mpr hf_ne, hlam, le_rfl, hκh_nonneg, zero_le_one,
    le_rfl, le_rfl, witness_heig, hπ_orth, hπ_err, (fun a ↦ witness_hκ_est Vh a),
    zero_solenoidal_value_bdd, zero_solenoidal_grad_bdd, (witness_hg_spec f), hTInv, hTNorm,
    hK_pos, hκ, hKanto, uStar, ⟨huStar_ne, huStar_mem, huStar_zero⟩, ?_⟩
  rintro y ⟨_, hy⟩
  exact hu_uniq y hy

end NondegenerateWitness

end Papers.arxiv_2101_03727
