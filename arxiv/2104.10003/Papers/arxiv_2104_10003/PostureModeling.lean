module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Lauziere, Ryan Christensen, Hari
   Shroff, Radu Balan, "An Exact Hypergraph Matching Algorithm for Nuclear Identification in
   Embryonic Caenorhabditis elegans", arXiv:2104.10003 (v3), https://arxiv.org/abs/2104.10003,
   DOI: https://doi.org/10.1371/journal.pone.0277343. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_10003.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import PaperLib.Geometry.Euclidean.AnnularSector
public import PaperLib.Statistics.Multivariate.MahalanobisCalibration
public import TauCeti.Analysis.Matrix.SampleSecondMoment

import Mathlib.Tactic.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Model Fitting and 3D Posture Modeling (`arXiv:2104.10003v3`)

Formalizes Supporting Information *Model Fitting* (Eqs. (22)–(24)) and *Posture Modeling*
(*Sides*, *Pairs*, *Posture*, Eqs. (25)–(53)) under standard Lean axioms:

1. **Model fitting (Eqs. (22)–(24))**: `sampleFeatureMean{,Vec}`, `sampleFeatureScatter{,Vec}`
   linked to `TauCeti.sampleSecondMoment` / `Matrix.sampleCovariance` (`IsSymm`, `PosSemidef`),
   and `mahalanobisDissimilarity{,Family}` via `ProbabilityTheory.mahalanobisSq`.
2. **Time normalization (Eq. (25))**: `normalizedTime` mapping `[s, h]` to `[0, 1]`.
3. **3D posture & *Sides* (Eq. (26))**: `SeamCellPosture P`, `pairMidpoint`,
   `pairDistance`, `leftChordLength`, `rightChordLength`, and
   `qapObjective_sidesPairwiseCost_embeddingToMatrix`.
4. ***Pairs* & formula repairs (Eqs. (27)–(53))**: `pairDistanceRatio`, `midpointDistance`,
   `sideCosineSimilarity`, `lateralTwistAngle`, `axialTwistAngle`, plus literal vs. repaired
   `midpointBendAngle{Raw,}` (Eq. (52)) and `planarAngle{Raw,}` (Eq. (53))
   with non-degenerate `SeamCellPosture 3` witnesses.
5. ***Posture* sums & non-vacuity (Supp Fig. 3)**: posture-wide sums and `P = 10`
   (`n₁ = 20`, `k = 2`) geometric + positive-definite Mahalanobis witnesses.

## Source correspondence

`plos_latex_template.tex` (`arXiv:2104.10003v3`): lines 958–1103
(Supporting Information *Model Fitting* and *Posture Modeling*, Eqs. (22)–(53)).
See `Papers/arxiv_2104_10003/README.md` for formalization notes on Eq. (52) and Eq. (53).
-/

public section

namespace Papers.arxiv_2104_10003

open Matrix
open scoped RealInnerProductSpace

/-! ### 1. Model Fitting (Eqs. (22)–(24)) -/

section ModelFitting

open TauCeti
  (finiteMean_eq_inv_smul_sum sum_sub_finiteMean sampleSecondMoment sampleSecondMoment_apply
    posSemidef_sampleSecondMoment)

/-- Sample mean of feature coordinate `s` over `N` training samples (Eq. (22)). -/
noncomputable def sampleFeatureMean {N q : ℕ} (g : Fin N → Fin q → ℝ) (s : Fin q) : ℝ :=
  (∑ L : Fin N, g L s) / (N : ℝ)
theorem sampleFeatureMean_def {N q : ℕ} (g : Fin N → Fin q → ℝ) :
    sampleFeatureMean g = fun s ↦ (∑ L : Fin N, g L s) / (N : ℝ) := by rfl
@[simp, grind =] theorem sampleFeatureMean_apply {N q : ℕ} (g : Fin N → Fin q → ℝ) (s : Fin q) :
    sampleFeatureMean g s = (∑ L : Fin N, g L s) / (N : ℝ) := by rfl
theorem sampleFeatureMean_eq_finiteMean {N q : ℕ} (g : Fin N → Fin q → ℝ) (s : Fin q) :
    sampleFeatureMean g s = TauCeti.finiteMean ℝ (fun L ↦ g L s) := by
  rw [sampleFeatureMean_apply, finiteMean_eq_inv_smul_sum, Fintype.card_fin,
    smul_eq_mul, div_eq_inv_mul]
theorem sum_sub_sampleFeatureMean {N q : ℕ} (g : Fin N → Fin q → ℝ) (s : Fin q) :
    ∑ L : Fin N, (g L s - sampleFeatureMean g s) = 0 := by
  simpa [← sampleFeatureMean_eq_finiteMean] using sum_sub_finiteMean (R := ℝ) (g · s)

/-- Vector-valued empirical feature mean in `EuclideanSpace ℝ (Fin q)`. -/
noncomputable def sampleFeatureMeanVec {N q : ℕ} (g : Fin N → EuclideanSpace ℝ (Fin q)) :
    EuclideanSpace ℝ (Fin q) := WithLp.toLp 2 (sampleFeatureMean fun L s ↦ g L s)
theorem sampleFeatureMeanVec_def {N q : ℕ} (g : Fin N → EuclideanSpace ℝ (Fin q)) :
    sampleFeatureMeanVec g = WithLp.toLp 2 (sampleFeatureMean fun L s ↦ g L s) := by rfl
@[simp, grind =] theorem sampleFeatureMeanVec_apply {N q : ℕ}
    (g : Fin N → EuclideanSpace ℝ (Fin q)) (s : Fin q) :
    sampleFeatureMeanVec g s = (∑ L : Fin N, g L s) / (N : ℝ) := by rfl
theorem sampleFeatureMeanVec_eq_finiteMean {N q : ℕ} (g : Fin N → EuclideanSpace ℝ (Fin q)) :
    sampleFeatureMeanVec g = TauCeti.finiteMean ℝ g := by
  ext s
  rw [sampleFeatureMeanVec_apply, ← sampleFeatureMean_apply (fun L s' ↦ g L s') s,
    sampleFeatureMean_eq_finiteMean, finiteMean_eq_inv_smul_sum,
    finiteMean_eq_inv_smul_sum, Fintype.card_fin, PiLp.smul_apply, smul_eq_mul,
    smul_eq_mul]
  congr 1; simp [Finset.sum_apply]

/-- Unnormalized `q × q` sample scatter matrix (Eq. (23)). -/
noncomputable def sampleFeatureScatter {N q : ℕ} (g : Fin N → Fin q → ℝ) :
    Matrix (Fin q) (Fin q) ℝ := Matrix.of fun a b ↦
  ∑ L : Fin N, (g L a - sampleFeatureMean g a) * (g L b - sampleFeatureMean g b)
theorem sampleFeatureScatter_def {N q : ℕ} (g : Fin N → Fin q → ℝ) :
    sampleFeatureScatter g = Matrix.of fun a b ↦
      ∑ L : Fin N, (g L a - sampleFeatureMean g a) * (g L b - sampleFeatureMean g b) := by rfl
@[simp, grind =] theorem sampleFeatureScatter_apply {N q : ℕ} (g : Fin N → Fin q → ℝ)
    (a b : Fin q) : sampleFeatureScatter g a b =
      ∑ L : Fin N, (g L a - sampleFeatureMean g a) * (g L b - sampleFeatureMean g b) := by rfl
theorem sampleFeatureScatter_eq_card_smul_sampleSecondMoment {N q : ℕ} (hN : 0 < N)
    (g : Fin N → Fin q → ℝ) : sampleFeatureScatter g =
      (N : ℝ) • TauCeti.sampleSecondMoment (fun L a ↦ g L a - sampleFeatureMean g a) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  ext a b; rw [sampleFeatureScatter_apply, Matrix.smul_apply, sampleSecondMoment_apply,
    finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hN0, one_mul]; simp only [star_trivial]
theorem inv_card_smul_sampleFeatureScatter_eq_sampleSecondMoment {N q : ℕ}
    (g : Fin N → Fin q → ℝ) : (N : ℝ)⁻¹ • sampleFeatureScatter g =
      TauCeti.sampleSecondMoment (fun L a ↦ g L a - sampleFeatureMean g a) := by
  ext a b; rw [Matrix.smul_apply, sampleFeatureScatter_apply, sampleSecondMoment_apply,
    finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul, smul_eq_mul]
  simp only [star_trivial]
theorem sampleFeatureScatter_eq_card_smul_sampleCovariance {N q : ℕ} (hN : 0 < N)
    (g : Fin N → Fin q → ℝ) : sampleFeatureScatter g = (N : ℝ) • Matrix.sampleCovariance
        (Matrix.of fun a (L : Fin N) ↦ g L a - sampleFeatureMean g a) := by
  rw [Matrix.sampleCovariance_eq_sampleSecondMoment]
  exact sampleFeatureScatter_eq_card_smul_sampleSecondMoment hN g
theorem sampleFeatureScatter_isSymm {N q : ℕ} (g : Fin N → Fin q → ℝ) :
    (sampleFeatureScatter g).IsSymm := by
  ext a b; simp only [Matrix.transpose_apply, sampleFeatureScatter_apply, mul_comm]
theorem sampleFeatureScatter_posSemidef {N q : ℕ} (g : Fin N → Fin q → ℝ) :
    (sampleFeatureScatter g).PosSemidef := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hz : sampleFeatureScatter g = 0 := by ext a b; simp
    rw [hz]; exact Matrix.PosSemidef.zero
  · rw [sampleFeatureScatter_eq_card_smul_sampleSecondMoment hN g]
    exact (posSemidef_sampleSecondMoment _).smul (Nat.cast_nonneg N)

/-- Sample scatter matrix of `N` vector-valued observations in `EuclideanSpace ℝ (Fin q)`. -/
noncomputable def sampleFeatureScatterVec {N q : ℕ} (g : Fin N → EuclideanSpace ℝ (Fin q)) :
    Matrix (Fin q) (Fin q) ℝ := sampleFeatureScatter fun L s ↦ g L s
theorem sampleFeatureScatterVec_def {N q : ℕ} (g : Fin N → EuclideanSpace ℝ (Fin q)) :
    sampleFeatureScatterVec g = sampleFeatureScatter fun L s ↦ g L s := by rfl
@[simp, grind =] theorem sampleFeatureScatterVec_apply {N q : ℕ}
    (g : Fin N → EuclideanSpace ℝ (Fin q)) (a b : Fin q) : sampleFeatureScatterVec g a b =
      ∑ L : Fin N, (g L a - sampleFeatureMeanVec g a) * (g L b - sampleFeatureMeanVec g b) := by
  rfl
theorem sampleFeatureScatterVec_isSymm {N q : ℕ} (g : Fin N → EuclideanSpace ℝ (Fin q)) :
    (sampleFeatureScatterVec g).IsSymm := sampleFeatureScatter_isSymm _
theorem sampleFeatureScatterVec_posSemidef {N q : ℕ} (g : Fin N → EuclideanSpace ℝ (Fin q)) :
    (sampleFeatureScatterVec g).PosSemidef := sampleFeatureScatter_posSemidef _

/-- Squared Mahalanobis dissimilarity `(g - μ)ᵀ S⁻¹ (g - μ)`. -/
noncomputable def mahalanobisDissimilarity {q : ℕ} (μ : EuclideanSpace ℝ (Fin q))
    (S : Matrix (Fin q) (Fin q) ℝ) (g : EuclideanSpace ℝ (Fin q)) : ℝ :=
  ProbabilityTheory.mahalanobisSq μ S g
theorem mahalanobisDissimilarity_def {q : ℕ} (μ : EuclideanSpace ℝ (Fin q))
    (S : Matrix (Fin q) (Fin q) ℝ) :
    mahalanobisDissimilarity μ S = fun g ↦ ProbabilityTheory.mahalanobisSq μ S g := by rfl
@[simp, grind =] theorem mahalanobisDissimilarity_apply {q : ℕ} (μ : EuclideanSpace ℝ (Fin q))
    (S : Matrix (Fin q) (Fin q) ℝ) (g : EuclideanSpace ℝ (Fin q)) :
    mahalanobisDissimilarity μ S g = ProbabilityTheory.mahalanobisSq μ S g := by rfl
theorem mahalanobisDissimilarity_eq_dotProduct {q : ℕ} (μ : EuclideanSpace ℝ (Fin q))
    (S : Matrix (Fin q) (Fin q) ℝ) (g : EuclideanSpace ℝ (Fin q)) :
    mahalanobisDissimilarity μ S g = (g.ofLp - μ.ofLp) ⬝ᵥ (S⁻¹ *ᵥ (g.ofLp - μ.ofLp)) := by
  rw [mahalanobisDissimilarity_apply, ProbabilityTheory.mahalanobisSq_def,
    EuclideanSpace.inner_eq_star_dotProduct]; simp only [star_trivial]; rw [dotProduct_comm]; rfl
theorem mahalanobisDissimilarity_nonneg {q : ℕ} (μ : EuclideanSpace ℝ (Fin q))
    {S : Matrix (Fin q) (Fin q) ℝ} (hS : S.PosSemidef) (g : EuclideanSpace ℝ (Fin q)) :
    0 ≤ mahalanobisDissimilarity μ S g := ProbabilityTheory.mahalanobisSq_nonneg hS μ g
theorem mahalanobisDissimilarity_smul_inv_card {N q : ℕ} (hN : 0 < N)
    (μ : EuclideanSpace ℝ (Fin q)) (S : Matrix (Fin q) (Fin q) ℝ)
    (g : EuclideanSpace ℝ (Fin q)) : mahalanobisDissimilarity μ ((N : ℝ)⁻¹ • S) g =
      (N : ℝ) * mahalanobisDissimilarity μ S g := by
  have hpos : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hN)
  rw [mahalanobisDissimilarity_apply, mahalanobisDissimilarity_apply,
    ProbabilityTheory.mahalanobisSq_smul_left hpos μ S g, inv_inv]
theorem mahalanobisDissimilarity_sampleSecondMoment_eq {N q : ℕ} (hN : 0 < N)
    (train : Fin N → EuclideanSpace ℝ (Fin q)) (g : EuclideanSpace ℝ (Fin q)) :
    mahalanobisDissimilarity (sampleFeatureMeanVec train)
        (TauCeti.sampleSecondMoment fun L a ↦ train L a - sampleFeatureMeanVec train a) g =
      (N : ℝ) * mahalanobisDissimilarity (sampleFeatureMeanVec train)
        (sampleFeatureScatterVec train) g := by
  have hsc : (N : ℝ)⁻¹ • sampleFeatureScatterVec train =
      sampleSecondMoment fun L a ↦ train L a - sampleFeatureMeanVec train a := by
    rw [sampleFeatureScatterVec_def, inv_card_smul_sampleFeatureScatter_eq_sampleSecondMoment]
    simp only [sampleFeatureMeanVec_apply, sampleFeatureMean_apply]
  rw [← hsc]; exact mahalanobisDissimilarity_smul_inv_card hN _ _ g

/-- Hyperedge dissimilarity family built from degree-wise feature maps, means, and matrices. -/
noncomputable def mahalanobisDissimilarityFamily {n₁ n₂ : ℕ} (q : ℕ → ℕ)
    (feat : ∀ d, (Fin d → Fin n₁) → (Fin d → Fin n₂) → EuclideanSpace ℝ (Fin (q d)))
    (μ : ∀ d, (Fin d → Fin n₁) → EuclideanSpace ℝ (Fin (q d)))
    (S : ∀ d, (Fin d → Fin n₁) → Matrix (Fin (q d)) (Fin (q d)) ℝ) :
    DissimilarityFamily n₁ n₂ := fun d l l' ↦ mahalanobisDissimilarity (μ d l) (S d l) (feat d l l')
theorem mahalanobisDissimilarityFamily_def {n₁ n₂ : ℕ} (q : ℕ → ℕ)
    (feat : ∀ d, (Fin d → Fin n₁) → (Fin d → Fin n₂) → EuclideanSpace ℝ (Fin (q d)))
    (μ : ∀ d, (Fin d → Fin n₁) → EuclideanSpace ℝ (Fin (q d)))
    (S : ∀ d, (Fin d → Fin n₁) → Matrix (Fin (q d)) (Fin (q d)) ℝ) :
    mahalanobisDissimilarityFamily q feat μ S =
      fun d l l' ↦ mahalanobisDissimilarity (μ d l) (S d l) (feat d l l') := by rfl
@[simp, grind =] theorem mahalanobisDissimilarityFamily_apply {n₁ n₂ : ℕ} (q : ℕ → ℕ)
    (feat : ∀ d, (Fin d → Fin n₁) → (Fin d → Fin n₂) → EuclideanSpace ℝ (Fin (q d)))
    (μ : ∀ d, (Fin d → Fin n₁) → EuclideanSpace ℝ (Fin (q d)))
    (S : ∀ d, (Fin d → Fin n₁) → Matrix (Fin (q d)) (Fin (q d)) ℝ)
    (d : ℕ) (l : Fin d → Fin n₁) (l' : Fin d → Fin n₂) :
    mahalanobisDissimilarityFamily q feat μ S d l l' =
      mahalanobisDissimilarity (μ d l) (S d l) (feat d l l') := by rfl
theorem isNonnegDissimilarity_mahalanobis {n₁ n₂ : ℕ} (q : ℕ → ℕ)
    (feat : ∀ d, (Fin d → Fin n₁) → (Fin d → Fin n₂) → EuclideanSpace ℝ (Fin (q d)))
    (μ : ∀ d, (Fin d → Fin n₁) → EuclideanSpace ℝ (Fin (q d)))
    {S : ∀ d, (Fin d → Fin n₁) → Matrix (Fin (q d)) (Fin (q d)) ℝ}
    (hS : ∀ d l, (S d l).PosSemidef) :
    IsNonnegDissimilarity (mahalanobisDissimilarityFamily q feat μ S) := by
  rw [isNonnegDissimilarity_iff]
  exact fun d l l' ↦ mahalanobisDissimilarity_nonneg (μ d l) (hS d l) (feat d l l')
theorem isNonnegDissimilarity_mahalanobis_sampleScatter {n₁ n₂ : ℕ} (q N : ℕ → ℕ)
    (feat : ∀ d, (Fin d → Fin n₁) → (Fin d → Fin n₂) → EuclideanSpace ℝ (Fin (q d)))
    (train : ∀ d, (Fin d → Fin n₁) → Fin (N d) → EuclideanSpace ℝ (Fin (q d))) :
    IsNonnegDissimilarity (mahalanobisDissimilarityFamily q feat
      (fun d l ↦ sampleFeatureMeanVec (train d l))
      (fun d l ↦ sampleFeatureScatterVec (train d l))) :=
  isNonnegDissimilarity_mahalanobis q feat _ fun _ _ ↦ sampleFeatureScatterVec_posSemidef _
theorem hypergraphObjective_mahalanobis_nonneg {n₁ n₂ : ℕ} (q : ℕ → ℕ)
    (feat : ∀ d, (Fin d → Fin n₁) → (Fin d → Fin n₂) → EuclideanSpace ℝ (Fin (q d)))
    (μ : ∀ d, (Fin d → Fin n₁) → EuclideanSpace ℝ (Fin (q d)))
    {S : ∀ d, (Fin d → Fin n₁) → Matrix (Fin (q d)) (Fin (q d)) ℝ}
    (hS : ∀ d l, (S d l).PosSemidef) {X : Matrix (Fin n₁) (Fin n₂) ℝ}
    (hX : IsAssignmentMatrix X) :
    0 ≤ hypergraphObjective (mahalanobisDissimilarityFamily q feat μ S) X :=
  hypergraphObjective_nonneg (isNonnegDissimilarity_mahalanobis q feat μ hS) hX

end ModelFitting

/-! ### 2. Developmental Time Normalization (Eq. (25)) -/

section TimeNormalization

/-- Embryonic time normalization mapping `[s, h]` onto `[0, 1]` (Eq. (25)). -/
noncomputable def normalizedTime (s h t : ℝ) : ℝ := (t - s) / (h - s)
theorem normalizedTime_def (s h : ℝ) : normalizedTime s h = fun t ↦ (t - s) / (h - s) := by rfl
@[simp, grind =] theorem normalizedTime_apply (s h t : ℝ) :
    normalizedTime s h t = (t - s) / (h - s) := by rfl
theorem normalizedTime_start {s h : ℝ} (hsh : s < h) : normalizedTime s h s = 0 := by
  rw [normalizedTime_apply, div_eq_iff (sub_ne_zero.mpr hsh.ne')]; ring
theorem normalizedTime_hatch {s h : ℝ} (hsh : s < h) : normalizedTime s h h = 1 := by
  rw [normalizedTime_apply, div_self (sub_ne_zero.mpr hsh.ne')]
theorem normalizedTime_mem_Icc {s h t : ℝ} (hsh : s < h) (hst : s ≤ t) (hth : t ≤ h) :
    normalizedTime s h t ∈ Set.Icc (0 : ℝ) 1 := by
  have hden : 0 < h - s := sub_pos.mpr hsh; rw [normalizedTime_apply, Set.mem_Icc]
  exact ⟨div_nonneg (sub_nonneg.mpr hst) hden.le,
    div_le_one_of_le₀ (sub_le_sub_right hth s) hden.le⟩
theorem normalizedTime_mono {s h : ℝ} (hsh : s < h) : Monotone (normalizedTime s h) := fun _ _ hle ↦
  div_le_div_of_nonneg_right (sub_le_sub_right hle s) (sub_pos.mpr hsh).le

end TimeNormalization

/-! ### 3. 3D Seam-Cell Posture and *Sides* Model (Eq. (26)) -/

section PostureAndSides

/-- 3D bilateral seam-cell posture of `P` lateral pairs (`P = 10` for `n₁ = 20`, `P = 11` for
`n₁ = 22` with `Q` neuroblasts). -/
@[ext] structure SeamCellPosture (P : ℕ) where
  /-- Left-side seam-cell nuclei centroids ordered posterior to anterior. -/
  left : Fin P → EuclideanSpace ℝ (Fin 3)
  /-- Right-side seam-cell nuclei centroids ordered posterior to anterior. -/
  right : Fin P → EuclideanSpace ℝ (Fin 3)

/-- Pointwise spatial transformation of a 3D seam-cell posture. -/
def SeamCellPosture.map {P : ℕ} (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (p : SeamCellPosture P) : SeamCellPosture P := ⟨fun i ↦ f (p.left i), fun i ↦ f (p.right i)⟩
theorem SeamCellPosture.map_def {P : ℕ} (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (p : SeamCellPosture P) : p.map f = ⟨fun i ↦ f (p.left i), fun i ↦ f (p.right i)⟩ := by rfl
@[simp, grind =] theorem SeamCellPosture.map_left {P : ℕ}
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (p : SeamCellPosture P) (i : Fin P) :
    (p.map f).left i = f (p.left i) := by rfl
@[simp, grind =] theorem SeamCellPosture.map_right {P : ℕ}
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (p : SeamCellPosture P) (i : Fin P) :
    (p.map f).right i = f (p.right i) := by rfl

/-- Rigid translation of a 3D seam-cell posture by vector `a`. -/
def SeamCellPosture.translate {P : ℕ} (a : EuclideanSpace ℝ (Fin 3))
    (p : SeamCellPosture P) : SeamCellPosture P := p.map fun x ↦ x + a
theorem SeamCellPosture.translate_def {P : ℕ} (a : EuclideanSpace ℝ (Fin 3))
    (p : SeamCellPosture P) : p.translate a = p.map fun x ↦ x + a := by rfl
@[simp, grind =] theorem SeamCellPosture.translate_left {P : ℕ} (a : EuclideanSpace ℝ (Fin 3))
    (p : SeamCellPosture P) (i : Fin P) : (p.translate a).left i = p.left i + a := by rfl
@[simp, grind =] theorem SeamCellPosture.translate_right {P : ℕ} (a : EuclideanSpace ℝ (Fin 3))
    (p : SeamCellPosture P) (i : Fin P) : (p.translate a).right i = p.right i + a := by rfl

/-- Flattened `2 * P`-nuclei sequence `(L₀, R₀, L₁, R₁, …)` matching line 997. -/
def SeamCellPosture.toNuclei {P : ℕ} (p : SeamCellPosture P) :
    Fin (2 * P) → EuclideanSpace ℝ (Fin 3) := fun v ↦
  if v.val % 2 = 0 then p.left ⟨v.val / 2, by omega⟩ else p.right ⟨v.val / 2, by omega⟩
theorem SeamCellPosture.toNuclei_def {P : ℕ} (p : SeamCellPosture P) : p.toNuclei = fun v ↦
    if v.val % 2 = 0 then p.left ⟨v.val / 2, by omega⟩
    else p.right ⟨v.val / 2, by omega⟩ := by rfl
@[simp] theorem SeamCellPosture.toNuclei_even {P : ℕ} (p : SeamCellPosture P) (i : Fin P) :
    p.toNuclei ⟨2 * i.val, by omega⟩ = p.left i := by
  have hev : (2 * i.val) % 2 = 0 := by omega
  have hdiv : (2 * i.val) / 2 = i.val := by omega
  rw [SeamCellPosture.toNuclei_def p]; simp [hev, hdiv]
@[simp] theorem SeamCellPosture.toNuclei_odd {P : ℕ} (p : SeamCellPosture P) (i : Fin P) :
    p.toNuclei ⟨2 * i.val + 1, by omega⟩ = p.right i := by
  have hdiv : (2 * i.val + 1) / 2 = i.val := by omega
  rw [SeamCellPosture.toNuclei_def p]; simp [hdiv]

/-- Posture induced by a tuple map `φ : Fin (2 * P) → Fin n₂` into observed centroids `obs`. -/
def postureOfTuple {P n₂ : ℕ} (obs : Fin n₂ → EuclideanSpace ℝ (Fin 3))
    (φ : Fin (2 * P) → Fin n₂) : SeamCellPosture P :=
  ⟨fun i ↦ obs (φ ⟨2 * i.val, by omega⟩), fun i ↦ obs (φ ⟨2 * i.val + 1, by omega⟩)⟩
theorem postureOfTuple_def {P n₂ : ℕ} (obs : Fin n₂ → EuclideanSpace ℝ (Fin 3))
    (φ : Fin (2 * P) → Fin n₂) : postureOfTuple obs φ =
      ⟨fun i ↦ obs (φ ⟨2 * i.val, by omega⟩), fun i ↦ obs (φ ⟨2 * i.val + 1, by omega⟩)⟩ := by
  rfl
@[simp, grind =] theorem postureOfTuple_left {P n₂ : ℕ} (obs : Fin n₂ → EuclideanSpace ℝ (Fin 3))
    (φ : Fin (2 * P) → Fin n₂) (i : Fin P) :
    (postureOfTuple obs φ).left i = obs (φ ⟨2 * i.val, by omega⟩) := by rfl
@[simp, grind =] theorem postureOfTuple_right {P n₂ : ℕ} (obs : Fin n₂ → EuclideanSpace ℝ (Fin 3))
    (φ : Fin (2 * P) → Fin n₂) (i : Fin P) :
    (postureOfTuple obs φ).right i = obs (φ ⟨2 * i.val + 1, by omega⟩) := by rfl

/-- Posture induced by an injective assignment `σ : Fin (2 * P) ↪ Fin n₂` into `obs`. -/
def inducedPosture {P n₂ : ℕ} (obs : Fin n₂ → EuclideanSpace ℝ (Fin 3))
    (σ : Fin (2 * P) ↪ Fin n₂) : SeamCellPosture P := postureOfTuple obs σ
theorem inducedPosture_def {P n₂ : ℕ} (obs : Fin n₂ → EuclideanSpace ℝ (Fin 3))
    (σ : Fin (2 * P) ↪ Fin n₂) : inducedPosture obs σ = postureOfTuple obs σ := by rfl
@[simp, grind =] theorem inducedPosture_left {P n₂ : ℕ} (obs : Fin n₂ → EuclideanSpace ℝ (Fin 3))
    (σ : Fin (2 * P) ↪ Fin n₂) (i : Fin P) :
    (inducedPosture obs σ).left i = obs (σ ⟨2 * i.val, by omega⟩) := by rfl
@[simp, grind =] theorem inducedPosture_right {P n₂ : ℕ} (obs : Fin n₂ → EuclideanSpace ℝ (Fin 3))
    (σ : Fin (2 * P) ↪ Fin n₂) (i : Fin P) :
    (inducedPosture obs σ).right i = obs (σ ⟨2 * i.val + 1, by omega⟩) := by rfl

/-- Midpoint `M_i = (1 / 2) • (L_i + R_i)` of lateral seam-cell pair `i`. -/
noncomputable def pairMidpoint {P : ℕ} (p : SeamCellPosture P) (i : Fin P) :
    EuclideanSpace ℝ (Fin 3) := (1 / 2 : ℝ) • (p.left i + p.right i)
theorem pairMidpoint_def {P : ℕ} (p : SeamCellPosture P) :
    pairMidpoint p = fun i ↦ (1 / 2 : ℝ) • (p.left i + p.right i) := by rfl
@[simp, grind =] theorem pairMidpoint_apply {P : ℕ} (p : SeamCellPosture P) (i : Fin P) :
    pairMidpoint p i = (1 / 2 : ℝ) • (p.left i + p.right i) := by rfl
theorem pairMidpoint_translate {P : ℕ} (a : EuclideanSpace ℝ (Fin 3)) (p : SeamCellPosture P)
    (i : Fin P) : pairMidpoint (p.translate a) i = pairMidpoint p i + a := by
  rw [pairMidpoint_apply, pairMidpoint_apply, SeamCellPosture.translate_left,
    SeamCellPosture.translate_right]; match_scalars <;> ring

/-- Lateral pair distance `PD_i = ‖L_i - R_i‖` (Eq. (26)). -/
noncomputable def pairDistance {P : ℕ} (p : SeamCellPosture P) (i : Fin P) : ℝ :=
  ‖p.left i - p.right i‖
theorem pairDistance_def {P : ℕ} (p : SeamCellPosture P) :
    pairDistance p = fun i ↦ ‖p.left i - p.right i‖ := by rfl
@[simp, grind =] theorem pairDistance_apply {P : ℕ} (p : SeamCellPosture P) (i : Fin P) :
    pairDistance p i = ‖p.left i - p.right i‖ := by rfl
theorem pairDistance_nonneg {P : ℕ} (p : SeamCellPosture P) (i : Fin P) :
    0 ≤ pairDistance p i := norm_nonneg (p.left i - p.right i)
theorem pairDistance_pos_of_ne {P : ℕ} {p : SeamCellPosture P} {i : Fin P}
    (hne : p.left i ≠ p.right i) : 0 < pairDistance p i := norm_sub_pos_iff.mpr hne
theorem pairDistance_map_isometry {P : ℕ}
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hf : Isometry f)
    (p : SeamCellPosture P) (i : Fin P) : pairDistance (p.map f) i = pairDistance p i := by
  rw [pairDistance_apply, pairDistance_apply, SeamCellPosture.map_left, SeamCellPosture.map_right,
    ← dist_eq_norm, ← dist_eq_norm, hf.dist_eq]
theorem pairDistance_translate {P : ℕ} (a : EuclideanSpace ℝ (Fin 3)) (p : SeamCellPosture P)
    (i : Fin P) : pairDistance (p.translate a) i = pairDistance p i :=
  pairDistance_map_isometry (isometry_add_right a) p i

/-- Sequential left-side chord length `‖L_{i+1} - L_i‖` (line 1016). -/
noncomputable def leftChordLength {P : ℕ} (p : SeamCellPosture P) (i : Fin (P - 1)) : ℝ :=
  ‖p.left ⟨i.val + 1, by omega⟩ - p.left ⟨i.val, by omega⟩‖
theorem leftChordLength_def {P : ℕ} (p : SeamCellPosture P) : leftChordLength p =
    fun i ↦ ‖p.left ⟨i.val + 1, by omega⟩ - p.left ⟨i.val, by omega⟩‖ := by rfl
@[simp, grind =] theorem leftChordLength_apply {P : ℕ} (p : SeamCellPosture P) (i : Fin (P - 1)) :
    leftChordLength p i = ‖p.left ⟨i.val + 1, by omega⟩ - p.left ⟨i.val, by omega⟩‖ := by rfl
theorem leftChordLength_nonneg {P : ℕ} (p : SeamCellPosture P) (i : Fin (P - 1)) :
    0 ≤ leftChordLength p i :=
  norm_nonneg (p.left ⟨i.val + 1, by omega⟩ - p.left ⟨i.val, by omega⟩)
theorem leftChordLength_pos_of_ne {P : ℕ} {p : SeamCellPosture P} {i : Fin (P - 1)}
    (hne : p.left ⟨i.val + 1, by omega⟩ ≠ p.left ⟨i.val, by omega⟩) :
    0 < leftChordLength p i := norm_sub_pos_iff.mpr hne
theorem leftChordLength_map_isometry {P : ℕ}
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hf : Isometry f)
    (p : SeamCellPosture P) (i : Fin (P - 1)) :
    leftChordLength (p.map f) i = leftChordLength p i := by
  rw [leftChordLength_apply, leftChordLength_apply, SeamCellPosture.map_left,
    SeamCellPosture.map_left, ← dist_eq_norm, ← dist_eq_norm, hf.dist_eq]
theorem leftChordLength_translate {P : ℕ} (a : EuclideanSpace ℝ (Fin 3)) (p : SeamCellPosture P)
    (i : Fin (P - 1)) : leftChordLength (p.translate a) i = leftChordLength p i :=
  leftChordLength_map_isometry (isometry_add_right a) p i

/-- Sequential right-side chord length `‖R_{i+1} - R_i‖` (line 1016). -/
noncomputable def rightChordLength {P : ℕ} (p : SeamCellPosture P) (i : Fin (P - 1)) : ℝ :=
  ‖p.right ⟨i.val + 1, by omega⟩ - p.right ⟨i.val, by omega⟩‖
theorem rightChordLength_def {P : ℕ} (p : SeamCellPosture P) : rightChordLength p =
    fun i ↦ ‖p.right ⟨i.val + 1, by omega⟩ - p.right ⟨i.val, by omega⟩‖ := by rfl
@[simp, grind =] theorem rightChordLength_apply {P : ℕ} (p : SeamCellPosture P)
    (i : Fin (P - 1)) : rightChordLength p i =
      ‖p.right ⟨i.val + 1, by omega⟩ - p.right ⟨i.val, by omega⟩‖ := by rfl
theorem rightChordLength_nonneg {P : ℕ} (p : SeamCellPosture P) (i : Fin (P - 1)) :
    0 ≤ rightChordLength p i :=
  norm_nonneg (p.right ⟨i.val + 1, by omega⟩ - p.right ⟨i.val, by omega⟩)
theorem rightChordLength_pos_of_ne {P : ℕ} {p : SeamCellPosture P} {i : Fin (P - 1)}
    (hne : p.right ⟨i.val + 1, by omega⟩ ≠ p.right ⟨i.val, by omega⟩) :
    0 < rightChordLength p i := norm_sub_pos_iff.mpr hne
theorem rightChordLength_map_isometry {P : ℕ}
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hf : Isometry f)
    (p : SeamCellPosture P) (i : Fin (P - 1)) :
    rightChordLength (p.map f) i = rightChordLength p i := by
  rw [rightChordLength_apply, rightChordLength_apply, SeamCellPosture.map_right,
    SeamCellPosture.map_right, ← dist_eq_norm, ← dist_eq_norm, hf.dist_eq]
theorem rightChordLength_translate {P : ℕ} (a : EuclideanSpace ℝ (Fin 3)) (p : SeamCellPosture P)
    (i : Fin (P - 1)) : rightChordLength (p.translate a) i = rightChordLength p i :=
  rightChordLength_map_isometry (isometry_add_right a) p i

/-- Pairwise QAP dissimilarity tensor encoding the *Sides* model (Supporting Information) on
lateral edges `(2i, 2i + 1)` and sequential side edges `(2i, 2(i + 1))`,
`(2i + 1, 2(i + 1) + 1)`. -/
noncomputable def sidesPairwiseCost {P n₂ : ℕ} (obs : Fin n₂ → EuclideanSpace ℝ (Fin 3))
    (pairCost : Fin P → ℝ → ℝ) (leftCost rightCost : Fin (P - 1) → ℝ → ℝ)
    (a : Fin (2 * P)) (j : Fin n₂) (b : Fin (2 * P)) (l : Fin n₂) : ℝ :=
  (if a.val / 2 = b.val / 2 ∧ a.val % 2 = 0 ∧ b.val % 2 = 1 then
    pairCost ⟨a.val / 2, by omega⟩ (dist (obs j) (obs l)) else 0) +
  (if _h : a.val % 2 = 0 ∧ b.val % 2 = 0 ∧ b.val / 2 = a.val / 2 + 1 then
    leftCost ⟨a.val / 2, by have := b.isLt; omega⟩ (dist (obs j) (obs l)) else 0) +
  (if _h : a.val % 2 = 1 ∧ b.val % 2 = 1 ∧ b.val / 2 = a.val / 2 + 1 then
    rightCost ⟨a.val / 2, by have := b.isLt; omega⟩ (dist (obs j) (obs l)) else 0)
theorem sidesPairwiseCost_def {P n₂ : ℕ} (obs : Fin n₂ → EuclideanSpace ℝ (Fin 3))
    (pairCost : Fin P → ℝ → ℝ) (leftCost rightCost : Fin (P - 1) → ℝ → ℝ) :
    sidesPairwiseCost obs pairCost leftCost rightCost = fun a j b l ↦
      (if a.val / 2 = b.val / 2 ∧ a.val % 2 = 0 ∧ b.val % 2 = 1 then
        pairCost ⟨a.val / 2, by omega⟩ (dist (obs j) (obs l)) else 0) +
      (if _h : a.val % 2 = 0 ∧ b.val % 2 = 0 ∧ b.val / 2 = a.val / 2 + 1 then
        leftCost ⟨a.val / 2, by have := b.isLt; omega⟩ (dist (obs j) (obs l)) else 0) +
      (if _h : a.val % 2 = 1 ∧ b.val % 2 = 1 ∧ b.val / 2 = a.val / 2 + 1 then
        rightCost ⟨a.val / 2, by have := b.isLt; omega⟩ (dist (obs j) (obs l)) else 0) := by rfl
@[simp, grind =] theorem sidesPairwiseCost_apply {P n₂ : ℕ}
    (obs : Fin n₂ → EuclideanSpace ℝ (Fin 3)) (pairCost : Fin P → ℝ → ℝ)
    (leftCost rightCost : Fin (P - 1) → ℝ → ℝ) (a : Fin (2 * P)) (j : Fin n₂)
    (b : Fin (2 * P)) (l : Fin n₂) :
    sidesPairwiseCost obs pairCost leftCost rightCost a j b l =
      (if a.val / 2 = b.val / 2 ∧ a.val % 2 = 0 ∧ b.val % 2 = 1 then
        pairCost ⟨a.val / 2, by omega⟩ (dist (obs j) (obs l)) else 0) +
      (if _h : a.val % 2 = 0 ∧ b.val % 2 = 0 ∧ b.val / 2 = a.val / 2 + 1 then
        leftCost ⟨a.val / 2, by have := b.isLt; omega⟩ (dist (obs j) (obs l)) else 0) +
      (if _h : a.val % 2 = 1 ∧ b.val % 2 = 1 ∧ b.val / 2 = a.val / 2 + 1 then
        rightCost ⟨a.val / 2, by have := b.isLt; omega⟩ (dist (obs j) (obs l)) else 0) := by
  rfl

private lemma sum_prod_edge_dite {P m : ℕ} (e : Fin m → Fin (2 * P) × Fin (2 * P))
    (he : Function.Injective e) (p : Fin (2 * P) → Fin (2 * P) → Prop) [DecidableRel p]
    (hp : ∀ a b, p a b → (a, b) ∈ Set.range e) (hp' : ∀ i, p (e i).1 (e i).2)
    (g : ∀ a b, p a b → ℝ) :
    (∑ a : Fin (2 * P), ∑ b : Fin (2 * P), if h : p a b then g a b h else 0) =
      ∑ i : Fin m, g (e i).1 (e i).2 (hp' i) := by
  rw [← Fintype.sum_prod_type']; symm
  refine Finset.sum_of_injOn e (fun _ _ _ _ h ↦ he h)
    (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _))
    (fun ab _ hnot ↦ dite_eq_right_iff.mpr fun h ↦ False.elim <| by
      rcases hp ab.1 ab.2 h with ⟨i, hi⟩
      exact hnot ⟨i, Finset.mem_coe.mpr (Finset.mem_univ i), hi⟩)
    (fun i _ ↦ (dite_eq_left_iff.mpr fun h ↦ False.elim (h (hp' i))).symm)

private lemma sum_side_edge_eq {P n₂ : ℕ} (k : ℕ) (hk : k ≤ 1)
    (obs : Fin n₂ → EuclideanSpace ℝ (Fin 3)) (σ : Fin (2 * P) ↪ Fin n₂)
    (cost : Fin (P - 1) → ℝ → ℝ) :
    (∑ a : Fin (2 * P), ∑ b : Fin (2 * P),
        if h : a.val % 2 = k ∧ b.val % 2 = k ∧ b.val / 2 = a.val / 2 + 1 then
          cost ⟨a.val / 2, by have := b.isLt; omega⟩ (dist (obs (σ a)) (obs (σ b))) else 0) =
      ∑ i : Fin (P - 1),
        cost i ‖obs (σ ⟨2 * (i.val + 1) + k, by omega⟩) - obs (σ ⟨2 * i.val + k, by omega⟩)‖ := by
  let e : Fin (P - 1) → Fin (2 * P) × Fin (2 * P) :=
    fun i ↦ (⟨2 * i.val + k, by omega⟩, ⟨2 * (i.val + 1) + k, by omega⟩)
  have hs := sum_prod_edge_dite e
    (fun _ _ h ↦ Fin.ext (by have := congrArg (fun x ↦ x.1.val) h; dsimp [e] at this; omega))
    (fun a b ↦ a.val % 2 = k ∧ b.val % 2 = k ∧ b.val / 2 = a.val / 2 + 1)
    (fun a b ⟨_, _, _⟩ ↦ ⟨⟨a.val / 2, by have := b.isLt; omega⟩,
      Prod.ext (Fin.ext (by dsimp [e]; omega)) (Fin.ext (by dsimp [e]; omega))⟩)
    (fun i ↦ ⟨by dsimp [e]; omega, by dsimp [e]; omega, by dsimp [e]; omega⟩)
    (fun a b h ↦ cost ⟨a.val / 2, by have := b.isLt; omega⟩ (dist (obs (σ a)) (obs (σ b))))
  refine hs.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  have hdiv : (2 * i.val + k) / 2 = i.val := by omega
  dsimp only [e]; rw [dist_comm, dist_eq_norm]; simp [hdiv, Fin.eta]

/-- Exact evaluation of `qapObjective` for the *Sides* model on an injective assignment `σ`. -/
theorem qapObjective_sidesPairwiseCost_embeddingToMatrix {P n₂ : ℕ}
    (obs : Fin n₂ → EuclideanSpace ℝ (Fin 3)) (C : Matrix (Fin (2 * P)) (Fin n₂) ℝ)
    (pairCost : Fin P → ℝ → ℝ) (leftCost rightCost : Fin (P - 1) → ℝ → ℝ)
    (σ : Fin (2 * P) ↪ Fin n₂) :
    qapObjective C (sidesPairwiseCost obs pairCost leftCost rightCost)
        (embeddingToMatrix σ) =
      (∑ i : Fin P, pairCost i (pairDistance (inducedPosture obs σ) i)) +
        (∑ i : Fin (P - 1), leftCost i (leftChordLength (inducedPosture obs σ) i)) +
        (∑ i : Fin (P - 1), rightCost i (rightChordLength (inducedPosture obs σ) i)) +
        ∑ v : Fin (2 * P), C v (σ v) := by
  rw [qapObjective_embeddingToMatrix]; simp only [sidesPairwiseCost_apply, Finset.sum_add_distrib]
  have h1 : (∑ a : Fin (2 * P), ∑ b : Fin (2 * P),
      if a.val / 2 = b.val / 2 ∧ a.val % 2 = 0 ∧ b.val % 2 = 1 then
        pairCost ⟨a.val / 2, by omega⟩ (dist (obs (σ a)) (obs (σ b))) else 0) =
      ∑ i : Fin P, pairCost i (pairDistance (inducedPosture obs σ) i) := by
    let e : Fin P → Fin (2 * P) × Fin (2 * P) :=
      fun i ↦ (⟨2 * i.val, by omega⟩, ⟨2 * i.val + 1, by omega⟩)
    have hs := sum_prod_edge_dite e
      (fun _ _ h ↦ Fin.ext (by have := congrArg (fun x ↦ x.1.val) h; dsimp [e] at this; omega))
      (fun a b ↦ a.val / 2 = b.val / 2 ∧ a.val % 2 = 0 ∧ b.val % 2 = 1)
      (fun a b ⟨_, _, _⟩ ↦ ⟨⟨a.val / 2, by omega⟩,
        Prod.ext (Fin.ext (by dsimp [e]; omega)) (Fin.ext (by dsimp [e]; omega))⟩)
      (fun i ↦ ⟨by dsimp [e]; omega, by dsimp [e]; omega, by dsimp [e]; omega⟩)
      (fun a b _ ↦ pairCost ⟨a.val / 2, by omega⟩ (dist (obs (σ a)) (obs (σ b))))
    refine hs.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hdiv : (2 * i.val) / 2 = i.val := by omega
    rw [pairDistance_apply, dist_eq_norm]; simp [e, hdiv, Fin.eta]
  have h2 := sum_side_edge_eq 0 (by omega) obs σ leftCost
  have h3 := sum_side_edge_eq 1 (by omega) obs σ rightCost
  rw [h1, h2, h3]; rfl

end PostureAndSides

/-! ### 4. *Pairs* Geometric Features and Discrepancy Witnesses / Repairs (Eqs. (27)–(53)) -/

section PairsFeatures

/-- Euclidean 3D cross product lifted from `Matrix.crossProduct` on `.ofLp`. -/
noncomputable def cross3 (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (crossProduct u.ofLp v.ofLp)
theorem cross3_def (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u v = WithLp.toLp 2 (crossProduct u.ofLp v.ofLp) := by rfl
@[simp, grind =] theorem cross3_apply (u v : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    cross3 u v k = crossProduct u.ofLp v.ofLp k := by rfl
@[simp] theorem cross3_zero_right (u : EuclideanSpace ℝ (Fin 3)) : cross3 u 0 = 0 := by
  ext k; simp [cross3]
@[simp] theorem cross3_zero_left (v : EuclideanSpace ℝ (Fin 3)) : cross3 0 v = 0 := by
  ext k; simp [cross3]

/-- Euclidean unit normalization `‖v‖⁻¹ • v` (returning `0` at `v = 0`). -/
noncomputable def unitVec3 (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := ‖v‖⁻¹ • v
theorem unitVec3_def (v : EuclideanSpace ℝ (Fin 3)) : unitVec3 v = ‖v‖⁻¹ • v := by rfl
@[simp, grind =] theorem unitVec3_apply (v : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    unitVec3 v k = ‖v‖⁻¹ * v k := by rfl

/-- Angle in degrees `(180 / π) * arccos (⟪u, v⟫ / (‖u‖ * ‖v‖))` between 3D vectors. -/
noncomputable def angleDeg3 (u v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (180 / Real.pi) * Real.arccos (⟪u, v⟫ / (‖u‖ * ‖v‖))
theorem angleDeg3_def (u v : EuclideanSpace ℝ (Fin 3)) :
    angleDeg3 u v = (180 / Real.pi) * Real.arccos (⟪u, v⟫ / (‖u‖ * ‖v‖)) := by rfl
@[simp, grind =] theorem angleDeg3_apply (u v : EuclideanSpace ℝ (Fin 3)) :
    angleDeg3 u v = (180 / Real.pi) * Real.arccos (⟪u, v⟫ / (‖u‖ * ‖v‖)) := by rfl

/-- Signed dihedral twist fraction
`(1 / π) * atan2 (⟪(b₁ × b₂) × (b₂ × b₃), b₂⟫, ⟪b₁ × b₂, b₂ × b₃⟫)` for unit-normalized vectors
`b₁, b₂, b₃` along three edges. -/
noncomputable def dihedralTwist3 (v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  let b₁ := unitVec3 v₁; let b₂ := unitVec3 v₂; let b₃ := unitVec3 v₃
  let n₁ := cross3 b₁ b₂; let n₂ := cross3 b₂ b₃
  (1 / Real.pi) * Real.arctan2 ⟪cross3 n₁ n₂, b₂⟫ ⟪n₁, n₂⟫
theorem dihedralTwist3_def (v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 3)) : dihedralTwist3 v₁ v₂ v₃ =
    let b₁ := unitVec3 v₁; let b₂ := unitVec3 v₂; let b₃ := unitVec3 v₃
    let n₁ := cross3 b₁ b₂; let n₂ := cross3 b₂ b₃
    (1 / Real.pi) * Real.arctan2 ⟪cross3 n₁ n₂, b₂⟫ ⟪n₁, n₂⟫ := by rfl
@[simp, grind =] theorem dihedralTwist3_apply (v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 3)) :
    dihedralTwist3 v₁ v₂ v₃ = let b₁ := unitVec3 v₁; let b₂ := unitVec3 v₂; let b₃ := unitVec3 v₃
    let n₁ := cross3 b₁ b₂; let n₂ := cross3 b₂ b₃
    (1 / Real.pi) * Real.arctan2 ⟪cross3 n₁ n₂, b₂⟫ ⟪n₁, n₂⟫ := by rfl

private lemma cross3_smul_left (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 (c • u) v = c • cross3 u v := by
  ext k; simp only [cross3_apply, PiLp.smul_apply, smul_eq_mul, cross_apply]
  fin_cases k <;> (simp; ring)

private lemma cross3_smul_right (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u (c • v) = c • cross3 u v := by
  ext k; simp only [cross3_apply, PiLp.smul_apply, smul_eq_mul, cross_apply]
  fin_cases k <;> (simp; ring)

private lemma cross3_neg_right (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u (-v) = -cross3 u v := by
  simpa using cross3_smul_right (-1) u v

private lemma inner_div_norms_abs_le_one (u v : EuclideanSpace ℝ (Fin 3)) :
    |⟪u, v⟫ / (‖u‖ * ‖v‖)| ≤ 1 := by
  by_cases h : ‖u‖ * ‖v‖ = 0
  · simp [h]
  · have hpos : 0 < ‖u‖ * ‖v‖ :=
      lt_of_le_of_ne (mul_nonneg (norm_nonneg u) (norm_nonneg v)) (Ne.symm h)
    rw [abs_div, abs_of_pos hpos, div_le_one hpos]; exact abs_real_inner_le_norm u v

private lemma div_pi_arctan2_mem_Ioc (y x : ℝ) :
    (1 / Real.pi) * Real.arctan2 y x ∈ Set.Ioc (-1 : ℝ) 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos; have hat := Real.arctan2_mem_Ioc y x
  refine ⟨?_, ?_⟩
  · calc (-1 : ℝ) = (1 / Real.pi) * (-Real.pi) := by field_simp [hpi.ne']
      _ < (1 / Real.pi) * Real.arctan2 y x := mul_lt_mul_of_pos_left hat.1 (div_pos one_pos hpi)
  · calc (1 / Real.pi) * Real.arctan2 y x ≤ (1 / Real.pi) * Real.pi :=
          mul_le_mul_of_nonneg_left hat.2 (div_nonneg zero_le_one hpi.le)
      _ = 1 := by field_simp [hpi.ne']

private lemma angleDeg3_mem_Icc (u v : EuclideanSpace ℝ (Fin 3)) :
    angleDeg3 u v ∈ Set.Icc (0 : ℝ) 180 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨mul_nonneg (div_nonneg (by norm_num) hpi.le) (Real.arccos_nonneg _), ?_⟩
  calc (180 / Real.pi) * Real.arccos _ ≤ (180 / Real.pi) * Real.pi :=
        mul_le_mul_of_nonneg_left (Real.arccos_le_pi _) (div_nonneg (by norm_num) hpi.le)
    _ = 180 := div_mul_cancel₀ _ hpi.ne'

private lemma angleDeg3_smul_self {c : ℝ} (hc : 0 < c) {v : EuclideanSpace ℝ (Fin 3)}
    (hv0 : v ≠ 0) : angleDeg3 (c • v) v = 0 := by
  have hv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
  rw [angleDeg3_apply, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul,
    Real.norm_of_nonneg hc.le, mul_assoc c ‖v‖ ‖v‖, ← pow_two,
    mul_div_mul_left _ _ hc.ne', div_self (pow_ne_zero 2 hv), Real.arccos_one, mul_zero]

private lemma angleDeg3_neg_left (u v : EuclideanSpace ℝ (Fin 3)) :
    angleDeg3 (-u) v = 180 - angleDeg3 u v := by
  rw [angleDeg3_apply, angleDeg3_apply, inner_neg_left, norm_neg, neg_div, Real.arccos_neg]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp [hpi]

private lemma angleDeg3_neg_self {v : EuclideanSpace ℝ (Fin 3)} (hv0 : v ≠ 0) :
    angleDeg3 (-v) v = 180 := by
  have h0 : angleDeg3 v v = 0 := by simpa using angleDeg3_smul_self (c := 1) zero_lt_one hv0
  rw [angleDeg3_neg_left, h0, sub_zero]

private lemma vec3_ne_of_coord_ne {u v : EuclideanSpace ℝ (Fin 3)} (k : Fin 3) (h : u k ≠ v k) :
    u ≠ v := fun heq ↦ h (congrArg (fun w ↦ w k) heq)

/-- Pair distance ratio `PDR_i = PD_i / PD_{i+1}` (Eq. (27)). -/
noncomputable def pairDistanceRatio {P : ℕ} (p : SeamCellPosture P) (i : Fin (P - 1)) : ℝ :=
  pairDistance p ⟨i.val, by omega⟩ / pairDistance p ⟨i.val + 1, by omega⟩
theorem pairDistanceRatio_def {P : ℕ} (p : SeamCellPosture P) : pairDistanceRatio p =
    fun i ↦ pairDistance p ⟨i.val, by omega⟩ / pairDistance p ⟨i.val + 1, by omega⟩ := by rfl
@[simp, grind =] theorem pairDistanceRatio_apply {P : ℕ} (p : SeamCellPosture P)
    (i : Fin (P - 1)) : pairDistanceRatio p i =
      pairDistance p ⟨i.val, by omega⟩ / pairDistance p ⟨i.val + 1, by omega⟩ := by rfl
theorem pairDistanceRatio_nonneg {P : ℕ} (p : SeamCellPosture P) (i : Fin (P - 1)) :
    0 ≤ pairDistanceRatio p i := div_nonneg (pairDistance_nonneg p _) (pairDistance_nonneg p _)
theorem pairDistanceRatio_pos {P : ℕ} {p : SeamCellPosture P} {i : Fin (P - 1)}
    (h₀ : p.left ⟨i.val, by omega⟩ ≠ p.right ⟨i.val, by omega⟩)
    (h₁ : p.left ⟨i.val + 1, by omega⟩ ≠ p.right ⟨i.val + 1, by omega⟩) :
    0 < pairDistanceRatio p i := div_pos (pairDistance_pos_of_ne h₀) (pairDistance_pos_of_ne h₁)
theorem pairDistanceRatio_lt_one_of_lt {P : ℕ} {p : SeamCellPosture P} {i : Fin (P - 1)}
    (hinc : pairDistance p ⟨i.val, by omega⟩ < pairDistance p ⟨i.val + 1, by omega⟩) :
    pairDistanceRatio p i < 1 := by
  have hpos : 0 < pairDistance p ⟨i.val + 1, by omega⟩ :=
    lt_of_le_of_lt (pairDistance_nonneg p _) hinc
  rw [pairDistanceRatio_apply]; exact (div_lt_one hpos).mpr hinc
theorem pairDistanceRatio_map_isometry {P : ℕ}
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hf : Isometry f)
    (p : SeamCellPosture P) (i : Fin (P - 1)) :
    pairDistanceRatio (p.map f) i = pairDistanceRatio p i := by
  rw [pairDistanceRatio_apply (p.map f) i, pairDistanceRatio_apply p i,
    pairDistance_map_isometry hf p, pairDistance_map_isometry hf p]
theorem pairDistanceRatio_translate {P : ℕ} (a : EuclideanSpace ℝ (Fin 3)) (p : SeamCellPosture P)
    (i : Fin (P - 1)) : pairDistanceRatio (p.translate a) i = pairDistanceRatio p i :=
  pairDistanceRatio_map_isometry (isometry_add_right a) p i

/-- Midpoint distance `MD_i = ‖M_{i+1} - M_i‖` (Eq. (28)). -/
noncomputable def midpointDistance {P : ℕ} (p : SeamCellPosture P) (i : Fin (P - 1)) : ℝ :=
  ‖pairMidpoint p ⟨i.val + 1, by omega⟩ - pairMidpoint p ⟨i.val, by omega⟩‖
theorem midpointDistance_def {P : ℕ} (p : SeamCellPosture P) : midpointDistance p =
    fun i ↦ ‖pairMidpoint p ⟨i.val + 1, by omega⟩ - pairMidpoint p ⟨i.val, by omega⟩‖ := by rfl
@[simp, grind =] theorem midpointDistance_apply {P : ℕ} (p : SeamCellPosture P)
    (i : Fin (P - 1)) : midpointDistance p i =
      ‖pairMidpoint p ⟨i.val + 1, by omega⟩ - pairMidpoint p ⟨i.val, by omega⟩‖ := by rfl
theorem midpointDistance_nonneg {P : ℕ} (p : SeamCellPosture P) (i : Fin (P - 1)) :
    0 ≤ midpointDistance p i :=
  norm_nonneg (pairMidpoint p ⟨i.val + 1, by omega⟩ - pairMidpoint p ⟨i.val, by omega⟩)
theorem midpointDistance_pos {P : ℕ} {p : SeamCellPosture P} {i : Fin (P - 1)}
    (hne : pairMidpoint p ⟨i.val + 1, by omega⟩ ≠ pairMidpoint p ⟨i.val, by omega⟩) :
    0 < midpointDistance p i := norm_sub_pos_iff.mpr hne
theorem midpointDistance_translate {P : ℕ} (a : EuclideanSpace ℝ (Fin 3)) (p : SeamCellPosture P)
    (i : Fin (P - 1)) : midpointDistance (p.translate a) i = midpointDistance p i := by
  simp only [midpointDistance_apply, pairMidpoint_translate, add_sub_add_right_eq_sub]

/-- Side cosine similarity `ϕ_i` between consecutive right and left chords (Eq. (29)). -/
noncomputable def sideCosineSimilarity {P : ℕ} (p : SeamCellPosture P) (i : Fin (P - 1)) : ℝ :=
  ⟪p.right ⟨i.val + 1, by omega⟩ - p.right ⟨i.val, by omega⟩,
    p.left ⟨i.val + 1, by omega⟩ - p.left ⟨i.val, by omega⟩⟫ /
    (‖p.right ⟨i.val + 1, by omega⟩ - p.right ⟨i.val, by omega⟩‖ *
      ‖p.left ⟨i.val + 1, by omega⟩ - p.left ⟨i.val, by omega⟩‖)
theorem sideCosineSimilarity_def {P : ℕ} (p : SeamCellPosture P) :
    sideCosineSimilarity p = fun i ↦
      ⟪p.right ⟨i.val + 1, by omega⟩ - p.right ⟨i.val, by omega⟩,
        p.left ⟨i.val + 1, by omega⟩ - p.left ⟨i.val, by omega⟩⟫ /
        (‖p.right ⟨i.val + 1, by omega⟩ - p.right ⟨i.val, by omega⟩‖ *
          ‖p.left ⟨i.val + 1, by omega⟩ - p.left ⟨i.val, by omega⟩‖) := by rfl
@[simp, grind =] theorem sideCosineSimilarity_apply {P : ℕ} (p : SeamCellPosture P)
    (i : Fin (P - 1)) : sideCosineSimilarity p i =
      ⟪p.right ⟨i.val + 1, by omega⟩ - p.right ⟨i.val, by omega⟩,
        p.left ⟨i.val + 1, by omega⟩ - p.left ⟨i.val, by omega⟩⟫ /
        (‖p.right ⟨i.val + 1, by omega⟩ - p.right ⟨i.val, by omega⟩‖ *
          ‖p.left ⟨i.val + 1, by omega⟩ - p.left ⟨i.val, by omega⟩‖) := by rfl
theorem sideCosineSimilarity_mem_Icc {P : ℕ} {p : SeamCellPosture P} {i : Fin (P - 1)}
    (hl : p.left ⟨i.val + 1, by omega⟩ ≠ p.left ⟨i.val, by omega⟩)
    (hr : p.right ⟨i.val + 1, by omega⟩ ≠ p.right ⟨i.val, by omega⟩) :
    sideCosineSimilarity p i ∈ Set.Icc (-1 : ℝ) 1 := by
  have hpos : 0 < ‖p.right ⟨i.val + 1, by omega⟩ - p.right ⟨i.val, by omega⟩‖ *
      ‖p.left ⟨i.val + 1, by omega⟩ - p.left ⟨i.val, by omega⟩‖ :=
    mul_pos (norm_sub_pos_iff.mpr hr) (norm_sub_pos_iff.mpr hl)
  rw [sideCosineSimilarity_apply, Set.mem_Icc, ← abs_le, abs_div, abs_of_pos hpos,
    div_le_one hpos]
  exact abs_real_inner_le_norm _ _
theorem sideCosineSimilarity_mem_Icc_uncond {P : ℕ} (p : SeamCellPosture P) (i : Fin (P - 1)) :
    sideCosineSimilarity p i ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [sideCosineSimilarity_apply p i, Set.mem_Icc, ← abs_le]; exact inner_div_norms_abs_le_one _ _
theorem sideCosineSimilarity_translate {P : ℕ} (a : EuclideanSpace ℝ (Fin 3))
    (p : SeamCellPosture P) (i : Fin (P - 1)) :
    sideCosineSimilarity (p.translate a) i = sideCosineSimilarity p i := by
  simp only [sideCosineSimilarity_apply, SeamCellPosture.translate_left,
    SeamCellPosture.translate_right, add_sub_add_right_eq_sub]

/-- Lateral twist angle `ψ_i ∈ (-1, 1]` (Eqs. (30)–(39), lines 1047–1058). -/
noncomputable def lateralTwistAngle {P : ℕ} (p : SeamCellPosture P) (i : Fin (P - 1)) : ℝ :=
  dihedralTwist3 (p.left ⟨i.val + 1, by omega⟩ - p.left ⟨i.val, by omega⟩)
    (p.left ⟨i.val, by omega⟩ - p.right ⟨i.val, by omega⟩)
    (p.right ⟨i.val, by omega⟩ - p.right ⟨i.val + 1, by omega⟩)
theorem lateralTwistAngle_def {P : ℕ} (p : SeamCellPosture P) : lateralTwistAngle p =
    fun i ↦ dihedralTwist3 (p.left ⟨i.val + 1, by omega⟩ - p.left ⟨i.val, by omega⟩)
      (p.left ⟨i.val, by omega⟩ - p.right ⟨i.val, by omega⟩)
      (p.right ⟨i.val, by omega⟩ - p.right ⟨i.val + 1, by omega⟩) := by rfl
@[simp, grind =] theorem lateralTwistAngle_apply {P : ℕ} (p : SeamCellPosture P)
    (i : Fin (P - 1)) : lateralTwistAngle p i = dihedralTwist3
      (p.left ⟨i.val + 1, by omega⟩ - p.left ⟨i.val, by omega⟩)
      (p.left ⟨i.val, by omega⟩ - p.right ⟨i.val, by omega⟩)
      (p.right ⟨i.val, by omega⟩ - p.right ⟨i.val + 1, by omega⟩) := by rfl
theorem lateralTwistAngle_mem_Ioc {P : ℕ} (p : SeamCellPosture P) (i : Fin (P - 1)) :
    lateralTwistAngle p i ∈ Set.Ioc (-1 : ℝ) 1 := by
  rw [lateralTwistAngle_apply p i]; exact div_pi_arctan2_mem_Ioc _ _
theorem neg_one_lt_lateralTwistAngle {P : ℕ} (p : SeamCellPosture P) (i : Fin (P - 1)) :
    -1 < lateralTwistAngle p i := (lateralTwistAngle_mem_Ioc p i).1
theorem lateralTwistAngle_le_one {P : ℕ} (p : SeamCellPosture P) (i : Fin (P - 1)) :
    lateralTwistAngle p i ≤ 1 := (lateralTwistAngle_mem_Ioc p i).2
theorem lateralTwistAngle_translate {P : ℕ} (a : EuclideanSpace ℝ (Fin 3)) (p : SeamCellPosture P)
    (i : Fin (P - 1)) : lateralTwistAngle (p.translate a) i = lateralTwistAngle p i := by
  simp only [lateralTwistAngle_apply, SeamCellPosture.translate_left,
    SeamCellPosture.translate_right, add_sub_add_right_eq_sub]

/-- Axial twist angle `τ_i ∈ (-1, 1]` (Eqs. (41)–(50), lines 1062–1073). -/
noncomputable def axialTwistAngle {P : ℕ} (p : SeamCellPosture P) (i : Fin (P - 1)) : ℝ :=
  dihedralTwist3 (p.right ⟨i.val, by omega⟩ - p.left ⟨i.val, by omega⟩)
    (p.right ⟨i.val + 1, by omega⟩ - p.right ⟨i.val, by omega⟩)
    (p.left ⟨i.val + 1, by omega⟩ - p.right ⟨i.val + 1, by omega⟩)
theorem axialTwistAngle_def {P : ℕ} (p : SeamCellPosture P) : axialTwistAngle p =
    fun i ↦ dihedralTwist3 (p.right ⟨i.val, by omega⟩ - p.left ⟨i.val, by omega⟩)
      (p.right ⟨i.val + 1, by omega⟩ - p.right ⟨i.val, by omega⟩)
      (p.left ⟨i.val + 1, by omega⟩ - p.right ⟨i.val + 1, by omega⟩) := by rfl
@[simp, grind =] theorem axialTwistAngle_apply {P : ℕ} (p : SeamCellPosture P) (i : Fin (P - 1)) :
    axialTwistAngle p i = dihedralTwist3
      (p.right ⟨i.val, by omega⟩ - p.left ⟨i.val, by omega⟩)
      (p.right ⟨i.val + 1, by omega⟩ - p.right ⟨i.val, by omega⟩)
      (p.left ⟨i.val + 1, by omega⟩ - p.right ⟨i.val + 1, by omega⟩) := by rfl
theorem axialTwistAngle_mem_Ioc {P : ℕ} (p : SeamCellPosture P) (i : Fin (P - 1)) :
    axialTwistAngle p i ∈ Set.Ioc (-1 : ℝ) 1 := by
  rw [axialTwistAngle_apply p i]; exact div_pi_arctan2_mem_Ioc _ _
theorem neg_one_lt_axialTwistAngle {P : ℕ} (p : SeamCellPosture P) (i : Fin (P - 1)) :
    -1 < axialTwistAngle p i := (axialTwistAngle_mem_Ioc p i).1
theorem axialTwistAngle_le_one {P : ℕ} (p : SeamCellPosture P) (i : Fin (P - 1)) :
    axialTwistAngle p i ≤ 1 := (axialTwistAngle_mem_Ioc p i).2
theorem axialTwistAngle_translate {P : ℕ} (a : EuclideanSpace ℝ (Fin 3)) (p : SeamCellPosture P)
    (i : Fin (P - 1)) : axialTwistAngle (p.translate a) i = axialTwistAngle p i := by
  simp only [axialTwistAngle_apply, SeamCellPosture.translate_left,
    SeamCellPosture.translate_right, add_sub_add_right_eq_sub]

/-- Literal midpoint bend formula (Eq. (52), line 1078) using `M_{i+1} - M_i` and
`M_{i+2} - M_{i+1}`. -/
noncomputable def midpointBendAngleRaw {P : ℕ} (p : SeamCellPosture P) (i : Fin (P - 2)) : ℝ :=
  angleDeg3 (pairMidpoint p ⟨i.val + 1, by omega⟩ - pairMidpoint p ⟨i.val, by omega⟩)
    (pairMidpoint p ⟨i.val + 2, by omega⟩ - pairMidpoint p ⟨i.val + 1, by omega⟩)
theorem midpointBendAngleRaw_def {P : ℕ} (p : SeamCellPosture P) : midpointBendAngleRaw p =
    fun i ↦ angleDeg3 (pairMidpoint p ⟨i.val + 1, by omega⟩ - pairMidpoint p ⟨i.val, by omega⟩)
      (pairMidpoint p ⟨i.val + 2, by omega⟩ - pairMidpoint p ⟨i.val + 1, by omega⟩) := by rfl
@[simp, grind =] theorem midpointBendAngleRaw_apply {P : ℕ} (p : SeamCellPosture P)
    (i : Fin (P - 2)) : midpointBendAngleRaw p i = angleDeg3
      (pairMidpoint p ⟨i.val + 1, by omega⟩ - pairMidpoint p ⟨i.val, by omega⟩)
      (pairMidpoint p ⟨i.val + 2, by omega⟩ - pairMidpoint p ⟨i.val + 1, by omega⟩) := by rfl
theorem midpointBendAngleRaw_mem_Icc {P : ℕ} (p : SeamCellPosture P) (i : Fin (P - 2)) :
    midpointBendAngleRaw p i ∈ Set.Icc (0 : ℝ) 180 := by
  rw [midpointBendAngleRaw_apply p i]; exact angleDeg3_mem_Icc _ _
theorem midpointBendAngleRaw_translate {P : ℕ} (a : EuclideanSpace ℝ (Fin 3))
    (p : SeamCellPosture P) (i : Fin (P - 2)) :
    midpointBendAngleRaw (p.translate a) i = midpointBendAngleRaw p i := by
  simp only [midpointBendAngleRaw_apply, pairMidpoint_translate, add_sub_add_right_eq_sub]

/-- Repaired interior midpoint bend angle (Eq. (52) + line 1081, Figure 8A)
measured between `M_i - M_{i+1}` and `M_{i+2} - M_{i+1}` (`0°` = folded, `180°` = flat). -/
noncomputable def midpointBendAngle {P : ℕ} (p : SeamCellPosture P) (i : Fin (P - 2)) : ℝ :=
  angleDeg3 (pairMidpoint p ⟨i.val, by omega⟩ - pairMidpoint p ⟨i.val + 1, by omega⟩)
    (pairMidpoint p ⟨i.val + 2, by omega⟩ - pairMidpoint p ⟨i.val + 1, by omega⟩)
theorem midpointBendAngle_def {P : ℕ} (p : SeamCellPosture P) : midpointBendAngle p =
    fun i ↦ angleDeg3 (pairMidpoint p ⟨i.val, by omega⟩ - pairMidpoint p ⟨i.val + 1, by omega⟩)
      (pairMidpoint p ⟨i.val + 2, by omega⟩ - pairMidpoint p ⟨i.val + 1, by omega⟩) := by rfl
@[simp, grind =] theorem midpointBendAngle_apply {P : ℕ} (p : SeamCellPosture P)
    (i : Fin (P - 2)) : midpointBendAngle p i = angleDeg3
      (pairMidpoint p ⟨i.val, by omega⟩ - pairMidpoint p ⟨i.val + 1, by omega⟩)
      (pairMidpoint p ⟨i.val + 2, by omega⟩ - pairMidpoint p ⟨i.val + 1, by omega⟩) := by rfl
theorem midpointBendAngle_mem_Icc {P : ℕ} (p : SeamCellPosture P) (i : Fin (P - 2)) :
    midpointBendAngle p i ∈ Set.Icc (0 : ℝ) 180 := by
  rw [midpointBendAngle_apply p i]; exact angleDeg3_mem_Icc _ _
theorem midpointBendAngle_translate {P : ℕ} (a : EuclideanSpace ℝ (Fin 3)) (p : SeamCellPosture P)
    (i : Fin (P - 2)) : midpointBendAngle (p.translate a) i = midpointBendAngle p i := by
  simp only [midpointBendAngle_apply, pairMidpoint_translate, add_sub_add_right_eq_sub]

/-- Supplementary relation between the repaired interior and literal exterior bend angles. -/
theorem midpointBendAngle_add_midpointBendAngleRaw {P : ℕ} (p : SeamCellPosture P)
    (i : Fin (P - 2)) : midpointBendAngle p i + midpointBendAngleRaw p i = 180 := by
  rw [midpointBendAngle_apply, midpointBendAngleRaw_apply, angleDeg3_apply, angleDeg3_apply,
    ← neg_sub (pairMidpoint p ⟨i.val + 1, by omega⟩) (pairMidpoint p ⟨i.val, by omega⟩),
    inner_neg_left, norm_neg, neg_div, Real.arccos_neg]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp [hpi]; ring

theorem midpointBendAngle_eq_180_of_same_dir {P : ℕ} {p : SeamCellPosture P} {i : Fin (P - 2)}
    {c : ℝ} (hc : 0 < c)
    (hne : pairMidpoint p ⟨i.val + 2, by omega⟩ ≠ pairMidpoint p ⟨i.val + 1, by omega⟩)
    (hcol : pairMidpoint p ⟨i.val + 1, by omega⟩ - pairMidpoint p ⟨i.val, by omega⟩ =
      c • (pairMidpoint p ⟨i.val + 2, by omega⟩ - pairMidpoint p ⟨i.val + 1, by omega⟩)) :
    midpointBendAngle p i = 180 ∧ midpointBendAngleRaw p i = 0 := by
  have hraw : midpointBendAngleRaw p i = 0 := by
    rw [midpointBendAngleRaw_apply, hcol]; exact angleDeg3_smul_self hc (sub_ne_zero.mpr hne)
  exact ⟨by linarith [midpointBendAngle_add_midpointBendAngleRaw p i], hraw⟩

theorem midpointBendAngle_eq_zero_of_opposite_dir {P : ℕ} {p : SeamCellPosture P}
    {i : Fin (P - 2)} {c : ℝ} (hc : 0 < c)
    (hne : pairMidpoint p ⟨i.val + 2, by omega⟩ ≠ pairMidpoint p ⟨i.val + 1, by omega⟩)
    (hfold : pairMidpoint p ⟨i.val, by omega⟩ - pairMidpoint p ⟨i.val + 1, by omega⟩ =
      c • (pairMidpoint p ⟨i.val + 2, by omega⟩ - pairMidpoint p ⟨i.val + 1, by omega⟩)) :
    midpointBendAngle p i = 0 ∧ midpointBendAngleRaw p i = 180 := by
  have hrep : midpointBendAngle p i = 0 := by
    rw [midpointBendAngle_apply, hfold]; exact angleDeg3_smul_self hc (sub_ne_zero.mpr hne)
  exact ⟨hrep, by linarith [midpointBendAngle_add_midpointBendAngleRaw p i]⟩

/-- Non-degenerate flat collinear `SeamCellPosture 3` (`L_j = (-1, j, 0)`, `R_j = (1, j, 0)`). -/
noncomputable def flatCollinearPosture : SeamCellPosture 3 where
  left j := WithLp.toLp 2 ![-1, (j.val : ℝ), 0]
  right j := WithLp.toLp 2 ![1, (j.val : ℝ), 0]

theorem flatCollinearPosture_def :
    flatCollinearPosture =
      { left := fun j ↦ WithLp.toLp 2 ![-1, (j.val : ℝ), 0],
        right := fun j ↦ WithLp.toLp 2 ![1, (j.val : ℝ), 0] } := by
  rfl

/-- Non-degenerate folded-back `SeamCellPosture 3` (`M_0 = (0,0,0)`, `M_1 = (0,1,0)`,
`M_2 = (0,-1,0)`). -/
noncomputable def foldedBackPosture : SeamCellPosture 3 where
  left j := WithLp.toLp 2 ![-1, if j.val = 2 then -1 else (j.val : ℝ), 0]
  right j := WithLp.toLp 2 ![1, if j.val = 2 then -1 else (j.val : ℝ), 0]

theorem foldedBackPosture_def :
    foldedBackPosture =
      { left := fun j ↦ WithLp.toLp 2 ![-1, if j.val = 2 then -1 else (j.val : ℝ), 0],
        right := fun j ↦ WithLp.toLp 2 ![1, if j.val = 2 then -1 else (j.val : ℝ), 0] } := by
  rfl

theorem flatCollinearPosture_nondegenerate :
    (∀ j : Fin 3, flatCollinearPosture.left j ≠ flatCollinearPosture.right j) ∧
      pairMidpoint flatCollinearPosture 1 ≠ pairMidpoint flatCollinearPosture 0 ∧
      pairMidpoint flatCollinearPosture 2 ≠ pairMidpoint flatCollinearPosture 1 ∧
      pairMidpoint flatCollinearPosture 1 - pairMidpoint flatCollinearPosture 0 =
        pairMidpoint flatCollinearPosture 2 - pairMidpoint flatCollinearPosture 1 := by
  refine ⟨fun j ↦ vec3_ne_of_coord_ne 0 (by norm_num [flatCollinearPosture]),
    vec3_ne_of_coord_ne 1 (by norm_num [pairMidpoint_apply, flatCollinearPosture]),
    vec3_ne_of_coord_ne 1 (by norm_num [pairMidpoint_apply, flatCollinearPosture]), ?_⟩
  ext k; fin_cases k <;> (simp only [pairMidpoint_apply, flatCollinearPosture, PiLp.sub_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; norm_num)

/-- Disproof of the literal `180 = flat` interpretation of Eq. (52) (line 1081). -/
theorem midpointBendAngleRaw_flatCollinearPosture :
    midpointBendAngleRaw flatCollinearPosture 0 = 0 ∧
      midpointBendAngleRaw flatCollinearPosture 0 ≠ 180 ∧
      midpointBendAngle flatCollinearPosture 0 = 180 := by
  have hnd := flatCollinearPosture_nondegenerate
  have hi0 : (⟨(0 : Fin 1).val, by omega⟩ : Fin 3) = 0 := by decide
  have hi1 : (⟨(0 : Fin 1).val + 1, by omega⟩ : Fin 3) = 1 := by decide
  have hi2 : (⟨(0 : Fin 1).val + 2, by omega⟩ : Fin 3) = 2 := by decide
  have hne21 : pairMidpoint flatCollinearPosture ⟨(0 : Fin 1).val + 2, by omega⟩ ≠
      pairMidpoint flatCollinearPosture ⟨(0 : Fin 1).val + 1, by omega⟩ := by
    rw [hi2, hi1]; exact hnd.2.2.1
  have hcol : pairMidpoint flatCollinearPosture ⟨(0 : Fin 1).val + 1, by omega⟩ -
      pairMidpoint flatCollinearPosture ⟨(0 : Fin 1).val, by omega⟩ =
    (1 : ℝ) • (pairMidpoint flatCollinearPosture ⟨(0 : Fin 1).val + 2, by omega⟩ -
      pairMidpoint flatCollinearPosture ⟨(0 : Fin 1).val + 1, by omega⟩) := by
    rw [hi0, hi1, hi2, one_smul]; exact hnd.2.2.2
  have hp := midpointBendAngle_eq_180_of_same_dir zero_lt_one hne21 hcol
  exact ⟨hp.2, by linarith [hp.2], hp.1⟩

theorem foldedBackPosture_nondegenerate :
    (∀ j : Fin 3, foldedBackPosture.left j ≠ foldedBackPosture.right j) ∧
      pairMidpoint foldedBackPosture 1 ≠ pairMidpoint foldedBackPosture 0 ∧
      pairMidpoint foldedBackPosture 2 ≠ pairMidpoint foldedBackPosture 1 ∧
      pairMidpoint foldedBackPosture 0 - pairMidpoint foldedBackPosture 1 =
        (1 / 2 : ℝ) • (pairMidpoint foldedBackPosture 2 - pairMidpoint foldedBackPosture 1) := by
  refine ⟨fun j ↦ vec3_ne_of_coord_ne 0 (by norm_num [foldedBackPosture]),
    vec3_ne_of_coord_ne 1 (by norm_num [pairMidpoint_apply, foldedBackPosture]),
    vec3_ne_of_coord_ne 1 (by norm_num [pairMidpoint_apply, foldedBackPosture]), ?_⟩
  ext k; fin_cases k <;> (simp only [pairMidpoint_apply, foldedBackPosture, PiLp.sub_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; norm_num)

/-- Disproof of the literal `0 = folded` interpretation of Eq. (52) (line 1081). -/
theorem midpointBendAngleRaw_foldedBackPosture :
    midpointBendAngleRaw foldedBackPosture 0 = 180 ∧
      midpointBendAngleRaw foldedBackPosture 0 ≠ 0 ∧
      midpointBendAngle foldedBackPosture 0 = 0 := by
  have hnd := foldedBackPosture_nondegenerate
  have hi0 : (⟨(0 : Fin 1).val, by omega⟩ : Fin 3) = 0 := by decide
  have hi1 : (⟨(0 : Fin 1).val + 1, by omega⟩ : Fin 3) = 1 := by decide
  have hi2 : (⟨(0 : Fin 1).val + 2, by omega⟩ : Fin 3) = 2 := by decide
  have hne21 : pairMidpoint foldedBackPosture ⟨(0 : Fin 1).val + 2, by omega⟩ ≠
      pairMidpoint foldedBackPosture ⟨(0 : Fin 1).val + 1, by omega⟩ := by
    rw [hi2, hi1]; exact hnd.2.2.1
  have hfold : pairMidpoint foldedBackPosture ⟨(0 : Fin 1).val, by omega⟩ -
      pairMidpoint foldedBackPosture ⟨(0 : Fin 1).val + 1, by omega⟩ =
    (1 / 2 : ℝ) • (pairMidpoint foldedBackPosture ⟨(0 : Fin 1).val + 2, by omega⟩ -
      pairMidpoint foldedBackPosture ⟨(0 : Fin 1).val + 1, by omega⟩) := by
    rw [hi0, hi1, hi2]; exact hnd.2.2.2
  have hp := midpointBendAngle_eq_zero_of_opposite_dir (by norm_num) hne21 hfold
  exact ⟨hp.2, by linarith [hp.2], hp.1⟩

/-- Combined disproof and repair witness for Eq. (52) (line 1078 vs. line 1081). -/
theorem exists_nondegenerate_bend_errata_witness :
    ∃ pFlat pFold : SeamCellPosture 3,
      (∀ j : Fin 3, pFlat.left j ≠ pFlat.right j) ∧
      pairMidpoint pFlat 1 ≠ pairMidpoint pFlat 0 ∧ pairMidpoint pFlat 2 ≠ pairMidpoint pFlat 1 ∧
      midpointBendAngleRaw pFlat 0 = 0 ∧ midpointBendAngle pFlat 0 = 180 ∧
      (∀ j : Fin 3, pFold.left j ≠ pFold.right j) ∧
      pairMidpoint pFold 1 ≠ pairMidpoint pFold 0 ∧ pairMidpoint pFold 2 ≠ pairMidpoint pFold 1 ∧
      midpointBendAngleRaw pFold 0 = 180 ∧ midpointBendAngle pFold 0 = 0 :=
  ⟨flatCollinearPosture, foldedBackPosture,
    flatCollinearPosture_nondegenerate.1, flatCollinearPosture_nondegenerate.2.1,
    flatCollinearPosture_nondegenerate.2.2.1, midpointBendAngleRaw_flatCollinearPosture.1,
    midpointBendAngleRaw_flatCollinearPosture.2.2, foldedBackPosture_nondegenerate.1,
    foldedBackPosture_nondegenerate.2.1, foldedBackPosture_nondegenerate.2.2.1,
    midpointBendAngleRaw_foldedBackPosture.1, midpointBendAngleRaw_foldedBackPosture.2.2⟩

/-- Literal planar intersection formula (Eq. (53), line 1084), with `M_{i+1} - M_{i+1}`
and without `arccos`. -/
noncomputable def planarAngleRaw {P : ℕ} (p : SeamCellPosture P) (i : Fin (P - 2)) : ℝ :=
  let w := p.right ⟨i.val + 1, by omega⟩ - p.left ⟨i.val + 1, by omega⟩
  let u := cross3 w (pairMidpoint p ⟨i.val + 1, by omega⟩ - pairMidpoint p ⟨i.val, by omega⟩)
  let v := cross3 w (pairMidpoint p ⟨i.val + 1, by omega⟩ - pairMidpoint p ⟨i.val + 1, by omega⟩)
  (180 / Real.pi) * (⟪u, v⟫ / (‖u‖ * ‖v‖))
theorem planarAngleRaw_def {P : ℕ} (p : SeamCellPosture P) : planarAngleRaw p = fun i ↦
    let w := p.right ⟨i.val + 1, by omega⟩ - p.left ⟨i.val + 1, by omega⟩
    let u := cross3 w (pairMidpoint p ⟨i.val + 1, by omega⟩ - pairMidpoint p ⟨i.val, by omega⟩)
    let v := cross3 w (pairMidpoint p ⟨i.val + 1, by omega⟩ - pairMidpoint p ⟨i.val + 1, by omega⟩)
    (180 / Real.pi) * (⟪u, v⟫ / (‖u‖ * ‖v‖)) := by rfl
@[simp, grind =] theorem planarAngleRaw_apply {P : ℕ} (p : SeamCellPosture P) (i : Fin (P - 2)) :
    planarAngleRaw p i = let w := p.right ⟨i.val + 1, by omega⟩ - p.left ⟨i.val + 1, by omega⟩
    let u := cross3 w (pairMidpoint p ⟨i.val + 1, by omega⟩ - pairMidpoint p ⟨i.val, by omega⟩)
    let v := cross3 w (pairMidpoint p ⟨i.val + 1, by omega⟩ - pairMidpoint p ⟨i.val + 1, by omega⟩)
    (180 / Real.pi) * (⟪u, v⟫ / (‖u‖ * ‖v‖)) := by rfl
/-- The literal Eq. (53) formula vanishes identically on all postures. -/
theorem planarAngleRaw_eq_zero {P : ℕ} (p : SeamCellPosture P) (i : Fin (P - 2)) :
    planarAngleRaw p i = 0 := by rw [planarAngleRaw_apply p i]; simp

/-- Repaired planar intersection dihedral angle (Eq. (53)): replaces `M_{i+1} - M_{i+1}`
with `M_{i+2} - M_{i+1}`, restores `arccos`, and uses the interior-angle orientation
`M_i - M_{i+1}` (`0°` = folded, `180°` = flat, matching `midpointBendAngle` and
Supp Fig. 2G / 3G). -/
noncomputable def planarAngle {P : ℕ} (p : SeamCellPosture P) (i : Fin (P - 2)) : ℝ :=
  let w := p.right ⟨i.val + 1, by omega⟩ - p.left ⟨i.val + 1, by omega⟩
  angleDeg3 (cross3 w (pairMidpoint p ⟨i.val, by omega⟩ - pairMidpoint p ⟨i.val + 1, by omega⟩))
    (cross3 w (pairMidpoint p ⟨i.val + 2, by omega⟩ - pairMidpoint p ⟨i.val + 1, by omega⟩))
theorem planarAngle_def {P : ℕ} (p : SeamCellPosture P) : planarAngle p = fun i ↦
    let w := p.right ⟨i.val + 1, by omega⟩ - p.left ⟨i.val + 1, by omega⟩
    angleDeg3 (cross3 w (pairMidpoint p ⟨i.val, by omega⟩ - pairMidpoint p ⟨i.val + 1, by omega⟩))
      (cross3 w (pairMidpoint p ⟨i.val + 2, by omega⟩ - pairMidpoint p ⟨i.val + 1, by omega⟩)) := by
  rfl
@[simp, grind =] theorem planarAngle_apply {P : ℕ} (p : SeamCellPosture P) (i : Fin (P - 2)) :
    planarAngle p i = let w := p.right ⟨i.val + 1, by omega⟩ - p.left ⟨i.val + 1, by omega⟩
    angleDeg3 (cross3 w (pairMidpoint p ⟨i.val, by omega⟩ - pairMidpoint p ⟨i.val + 1, by omega⟩))
      (cross3 w (pairMidpoint p ⟨i.val + 2, by omega⟩ - pairMidpoint p ⟨i.val + 1, by omega⟩)) := by
  rfl
theorem planarAngle_mem_Icc {P : ℕ} (p : SeamCellPosture P) (i : Fin (P - 2)) :
    planarAngle p i ∈ Set.Icc (0 : ℝ) 180 := by
  rw [planarAngle_apply p i]; exact angleDeg3_mem_Icc _ _
theorem planarAngle_translate {P : ℕ} (a : EuclideanSpace ℝ (Fin 3)) (p : SeamCellPosture P)
    (i : Fin (P - 2)) : planarAngle (p.translate a) i = planarAngle p i := by
  simp only [planarAngle_apply, SeamCellPosture.translate_left, SeamCellPosture.translate_right,
    pairMidpoint_translate, add_sub_add_right_eq_sub]
theorem planarAngle_eq_incoming {P : ℕ} (p : SeamCellPosture P) (i : Fin (P - 2)) :
    let w := p.right ⟨i.val + 1, by omega⟩ - p.left ⟨i.val + 1, by omega⟩
    planarAngle p i = angleDeg3
      (cross3 w (pairMidpoint p ⟨i.val + 1, by omega⟩ - pairMidpoint p ⟨i.val, by omega⟩))
      (cross3 w (pairMidpoint p ⟨i.val + 1, by omega⟩ - pairMidpoint p ⟨i.val + 2, by omega⟩)) := by
  dsimp only; rw [planarAngle_apply]; dsimp only
  rw [← neg_sub (pairMidpoint p ⟨i.val + 1, by omega⟩) (pairMidpoint p ⟨i.val, by omega⟩),
    ← neg_sub (pairMidpoint p ⟨i.val + 1, by omega⟩) (pairMidpoint p ⟨i.val + 2, by omega⟩),
    cross3_neg_right, cross3_neg_right, angleDeg3_apply, angleDeg3_apply, inner_neg_neg,
    norm_neg, norm_neg]

/-- Flat collinear posture has repaired planar angle `180°` (matching `midpointBendAngle`). -/
theorem planarAngle_flatCollinearPosture :
    planarAngle flatCollinearPosture 0 = 180 ∧
      planarAngle flatCollinearPosture 0 = midpointBendAngle flatCollinearPosture 0 := by
  have hi0 : (⟨(0 : Fin 1).val, by omega⟩ : Fin 3) = 0 := by decide
  have hi1 : (⟨(0 : Fin 1).val + 1, by omega⟩ : Fin 3) = 1 := by decide
  have hi2 : (⟨(0 : Fin 1).val + 2, by omega⟩ : Fin 3) = 2 := by decide
  have h180 : planarAngle flatCollinearPosture 0 = 180 := by
    rw [planarAngle_apply]; dsimp only; rw [hi0, hi1, hi2]
    have hcol : pairMidpoint flatCollinearPosture 0 - pairMidpoint flatCollinearPosture 1 =
        -(pairMidpoint flatCollinearPosture 2 - pairMidpoint flatCollinearPosture 1) := by
      rw [← flatCollinearPosture_nondegenerate.2.2.2, neg_sub]
    have hne : cross3 (flatCollinearPosture.right 1 - flatCollinearPosture.left 1)
        (pairMidpoint flatCollinearPosture 2 - pairMidpoint flatCollinearPosture 1) ≠ 0 :=
      vec3_ne_of_coord_ne 2 (by
        simp [cross3_apply, cross_apply, pairMidpoint_apply, flatCollinearPosture]; norm_num)
    rw [hcol, cross3_neg_right]; exact angleDeg3_neg_self hne
  exact ⟨h180, h180.trans midpointBendAngleRaw_flatCollinearPosture.2.2.symm⟩

/-- Folded-back posture has repaired planar angle `0°` (matching `midpointBendAngle`). -/
theorem planarAngle_foldedBackPosture :
    planarAngle foldedBackPosture 0 = 0 ∧
      planarAngle foldedBackPosture 0 = midpointBendAngle foldedBackPosture 0 := by
  have hi0 : (⟨(0 : Fin 1).val, by omega⟩ : Fin 3) = 0 := by decide
  have hi1 : (⟨(0 : Fin 1).val + 1, by omega⟩ : Fin 3) = 1 := by decide
  have hi2 : (⟨(0 : Fin 1).val + 2, by omega⟩ : Fin 3) = 2 := by decide
  have h0 : planarAngle foldedBackPosture 0 = 0 := by
    rw [planarAngle_apply]; dsimp only; rw [hi0, hi1, hi2]
    have hne : cross3 (foldedBackPosture.right 1 - foldedBackPosture.left 1)
        (pairMidpoint foldedBackPosture 2 - pairMidpoint foldedBackPosture 1) ≠ 0 :=
      vec3_ne_of_coord_ne 2 (by
        simp [cross3_apply, cross_apply, pairMidpoint_apply, foldedBackPosture]; norm_num)
    rw [foldedBackPosture_nondegenerate.2.2.2, cross3_smul_right]
    exact angleDeg3_smul_self (by norm_num) hne
  exact ⟨h0, h0.trans midpointBendAngleRaw_foldedBackPosture.2.2.symm⟩

/-- Non-degenerate 90°-bent `SeamCellPosture 3` configuration (`M_0 = (0,0,0)`, `M_1 = (0,1,0)`,
`M_2 = (0,1,1)`). -/
noncomputable def bentRightAnglePosture : SeamCellPosture 3 where
  left j :=
    if j.val = 0 then WithLp.toLp 2 ![-1, 0, 0]
    else if j.val = 1 then WithLp.toLp 2 ![-1, 1, 0] else WithLp.toLp 2 ![-1, 1, 1]
  right j :=
    if j.val = 0 then WithLp.toLp 2 ![1, 0, 0]
    else if j.val = 1 then WithLp.toLp 2 ![1, 1, 0] else WithLp.toLp 2 ![1, 1, 1]

theorem bentRightAnglePosture_def :
    bentRightAnglePosture =
      { left := fun j ↦
          if j.val = 0 then WithLp.toLp 2 ![-1, 0, 0]
          else if j.val = 1 then WithLp.toLp 2 ![-1, 1, 0] else WithLp.toLp 2 ![-1, 1, 1],
        right := fun j ↦
          if j.val = 0 then WithLp.toLp 2 ![1, 0, 0]
          else if j.val = 1 then WithLp.toLp 2 ![1, 1, 0] else WithLp.toLp 2 ![1, 1, 1] } := by
  rfl

theorem bentRightAnglePosture_nondegenerate :
    (∀ j : Fin 3, bentRightAnglePosture.left j ≠ bentRightAnglePosture.right j) ∧
      pairMidpoint bentRightAnglePosture 1 ≠ pairMidpoint bentRightAnglePosture 0 ∧
      pairMidpoint bentRightAnglePosture 2 ≠ pairMidpoint bentRightAnglePosture 1 ∧
      cross3 (bentRightAnglePosture.right 1 - bentRightAnglePosture.left 1)
        (pairMidpoint bentRightAnglePosture 0 - pairMidpoint bentRightAnglePosture 1) ≠ 0 ∧
      cross3 (bentRightAnglePosture.right 1 - bentRightAnglePosture.left 1)
        (pairMidpoint bentRightAnglePosture 2 - pairMidpoint bentRightAnglePosture 1) ≠ 0 := by
  refine ⟨fun j ↦ ?_,
    vec3_ne_of_coord_ne 1 (by norm_num [pairMidpoint_apply, bentRightAnglePosture]),
    vec3_ne_of_coord_ne 2 (by norm_num [pairMidpoint_apply, bentRightAnglePosture]),
    vec3_ne_of_coord_ne 2 (by
      simp [cross3_apply, cross_apply, pairMidpoint_apply, bentRightAnglePosture]),
    vec3_ne_of_coord_ne 1 (by
      simp [cross3_apply, cross_apply, pairMidpoint_apply, bentRightAnglePosture])⟩
  fin_cases j <;> exact vec3_ne_of_coord_ne 0 (by norm_num [bentRightAnglePosture])

/-- Separation of literal `planarAngleRaw = 0` from repaired `planarAngle = 90` on a
non-degenerate 90°-bent posture. -/
theorem planarAngle_bentRightAnglePosture :
    planarAngleRaw bentRightAnglePosture 0 = 0 ∧
      planarAngle bentRightAnglePosture 0 = 90 ∧
      planarAngle bentRightAnglePosture 0 ≠ planarAngleRaw bentRightAnglePosture 0 := by
  have hraw := planarAngleRaw_eq_zero bentRightAnglePosture 0
  have hi0 : (⟨(0 : Fin 1).val, by omega⟩ : Fin 3) = 0 := by decide
  have hi1 : (⟨(0 : Fin 1).val + 1, by omega⟩ : Fin 3) = 1 := by decide
  have hi2 : (⟨(0 : Fin 1).val + 2, by omega⟩ : Fin 3) = 2 := by decide
  have hrep : planarAngle bentRightAnglePosture 0 = 90 := by
    rw [planarAngle_apply]; dsimp only; rw [hi0, hi1, hi2, angleDeg3_apply]
    have hinner :
        ⟪cross3 (bentRightAnglePosture.right 1 - bentRightAnglePosture.left 1)
            (pairMidpoint bentRightAnglePosture 0 - pairMidpoint bentRightAnglePosture 1),
          cross3 (bentRightAnglePosture.right 1 - bentRightAnglePosture.left 1)
            (pairMidpoint bentRightAnglePosture 2 - pairMidpoint bentRightAnglePosture 1)⟫ = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, vec3_dotProduct]
      simp [cross3_apply, cross_apply, pairMidpoint_apply, bentRightAnglePosture]
    rw [hinner, zero_div, Real.arccos_zero]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp [hpi]; norm_num
  exact ⟨hraw, hrep, by linarith [hraw, hrep]⟩

/-- Combined disproof and repair witness for Eq. (53) (line 1084), verifying `90°`
on the bent posture together with interior-angle consistency (`180°` flat, `0°` folded). -/
theorem exists_nondegenerate_planar_errata_witness :
    ∃ p pFlat pFold : SeamCellPosture 3,
      (∀ j : Fin 3, p.left j ≠ p.right j) ∧
      pairMidpoint p 1 ≠ pairMidpoint p 0 ∧ pairMidpoint p 2 ≠ pairMidpoint p 1 ∧
      cross3 (p.right 1 - p.left 1) (pairMidpoint p 0 - pairMidpoint p 1) ≠ 0 ∧
      cross3 (p.right 1 - p.left 1) (pairMidpoint p 2 - pairMidpoint p 1) ≠ 0 ∧
      planarAngleRaw p 0 = 0 ∧ planarAngle p 0 = 90 ∧
      planarAngleRaw pFlat 0 = 0 ∧ planarAngle pFlat 0 = 180 ∧
      planarAngleRaw pFold 0 = 0 ∧ planarAngle pFold 0 = 0 :=
  ⟨bentRightAnglePosture, flatCollinearPosture, foldedBackPosture,
    bentRightAnglePosture_nondegenerate.1, bentRightAnglePosture_nondegenerate.2.1,
    bentRightAnglePosture_nondegenerate.2.2.1, bentRightAnglePosture_nondegenerate.2.2.2.1,
    bentRightAnglePosture_nondegenerate.2.2.2.2, planarAngle_bentRightAnglePosture.1,
    planarAngle_bentRightAnglePosture.2.1, planarAngleRaw_eq_zero flatCollinearPosture 0,
    planarAngle_flatCollinearPosture.1, planarAngleRaw_eq_zero foldedBackPosture 0,
    planarAngle_foldedBackPosture.1⟩

end PairsFeatures

/-! ### 5. *Posture* Full-Posture Sums and `n₁ = 20, k = 2` Non-Vacuity (Supp Fig. 3) -/

section PostureSumsAndWitness

private lemma sum_fin_mem_Icc {n : ℕ} {f : Fin n → ℝ} {a b : ℝ} (h : ∀ i, f i ∈ Set.Icc a b) :
    ∑ i : Fin n, f i ∈ Set.Icc ((n : ℝ) * a) ((n : ℝ) * b) := by
  have hlo : ∑ _i : Fin n, a ≤ ∑ i : Fin n, f i := Finset.sum_le_sum fun i _ ↦ (h i).1
  have hhi : ∑ i : Fin n, f i ≤ ∑ _i : Fin n, b := Finset.sum_le_sum fun i _ ↦ (h i).2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlo hhi
  exact ⟨hlo, hhi⟩

private lemma sum_fin_mem_Ioc {n : ℕ} (hn : 0 < n) {f : Fin n → ℝ} {a b : ℝ}
    (h : ∀ i, f i ∈ Set.Ioc a b) : ∑ i : Fin n, f i ∈ Set.Ioc ((n : ℝ) * a) ((n : ℝ) * b) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hlo : ∑ _i : Fin n, a < ∑ i : Fin n, f i :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ (h i).1
  have hhi : ∑ i : Fin n, f i ≤ ∑ _i : Fin n, b := Finset.sum_le_sum fun i _ ↦ (h i).2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlo hhi
  exact ⟨hlo, hhi⟩

/-- Posture-wide sum of pair distance ratios (*Posture*, Supp Fig. 3A). -/
noncomputable def sumPairDistanceRatio {P : ℕ} (p : SeamCellPosture P) : ℝ :=
  ∑ i : Fin (P - 1), pairDistanceRatio p i
theorem sumPairDistanceRatio_def {P : ℕ} : (sumPairDistanceRatio : SeamCellPosture P → ℝ) =
    fun p ↦ ∑ i : Fin (P - 1), pairDistanceRatio p i := by rfl
@[simp, grind =] theorem sumPairDistanceRatio_apply {P : ℕ} (p : SeamCellPosture P) :
    sumPairDistanceRatio p = ∑ i : Fin (P - 1), pairDistanceRatio p i := by rfl
theorem sumPairDistanceRatio_nonneg {P : ℕ} (p : SeamCellPosture P) :
    0 ≤ sumPairDistanceRatio p := Finset.sum_nonneg fun i _ ↦ pairDistanceRatio_nonneg p i
theorem sumPairDistanceRatio_translate {P : ℕ} (a : EuclideanSpace ℝ (Fin 3))
    (p : SeamCellPosture P) : sumPairDistanceRatio (p.translate a) = sumPairDistanceRatio p := by
  simp only [sumPairDistanceRatio_apply (p.translate a), sumPairDistanceRatio_apply p,
    pairDistanceRatio_translate]

/-- Posture-wide sum of consecutive midpoint distances (*Posture*, Supp Fig. 3B). -/
noncomputable def sumMidpointDistance {P : ℕ} (p : SeamCellPosture P) : ℝ :=
  ∑ i : Fin (P - 1), midpointDistance p i
theorem sumMidpointDistance_def {P : ℕ} : (sumMidpointDistance : SeamCellPosture P → ℝ) =
    fun p ↦ ∑ i : Fin (P - 1), midpointDistance p i := by rfl
@[simp, grind =] theorem sumMidpointDistance_apply {P : ℕ} (p : SeamCellPosture P) :
    sumMidpointDistance p = ∑ i : Fin (P - 1), midpointDistance p i := by rfl
theorem sumMidpointDistance_nonneg {P : ℕ} (p : SeamCellPosture P) :
    0 ≤ sumMidpointDistance p := Finset.sum_nonneg fun i _ ↦ midpointDistance_nonneg p i
theorem sumMidpointDistance_translate {P : ℕ} (a : EuclideanSpace ℝ (Fin 3))
    (p : SeamCellPosture P) : sumMidpointDistance (p.translate a) = sumMidpointDistance p := by
  simp only [sumMidpointDistance_apply (p.translate a), sumMidpointDistance_apply p,
    midpointDistance_translate]

/-- Posture-wide sum of side cosine similarities (*Posture*, Supp Fig. 3C). -/
noncomputable def sumSideCosineSimilarity {P : ℕ} (p : SeamCellPosture P) : ℝ :=
  ∑ i : Fin (P - 1), sideCosineSimilarity p i
theorem sumSideCosineSimilarity_def {P : ℕ} : (sumSideCosineSimilarity : SeamCellPosture P → ℝ) =
    fun p ↦ ∑ i : Fin (P - 1), sideCosineSimilarity p i := by rfl
@[simp, grind =] theorem sumSideCosineSimilarity_apply {P : ℕ} (p : SeamCellPosture P) :
    sumSideCosineSimilarity p = ∑ i : Fin (P - 1), sideCosineSimilarity p i := by rfl
theorem sumSideCosineSimilarity_mem_Icc {P : ℕ} (p : SeamCellPosture P) :
    sumSideCosineSimilarity p ∈ Set.Icc (-((P - 1 : ℕ) : ℝ)) ((P - 1 : ℕ) : ℝ) := by
  have h := sum_fin_mem_Icc fun i ↦ sideCosineSimilarity_mem_Icc_uncond p i
  rw [mul_neg, mul_one] at h; exact h
theorem sumSideCosineSimilarity_translate {P : ℕ} (a : EuclideanSpace ℝ (Fin 3))
    (p : SeamCellPosture P) :
    sumSideCosineSimilarity (p.translate a) = sumSideCosineSimilarity p := by
  simp only [sumSideCosineSimilarity_apply (p.translate a), sumSideCosineSimilarity_apply p,
    sideCosineSimilarity_translate]

/-- Posture-wide sum of lateral twist angles (*Posture*, Supp Fig. 3D). -/
noncomputable def sumLateralTwistAngle {P : ℕ} (p : SeamCellPosture P) : ℝ :=
  ∑ i : Fin (P - 1), lateralTwistAngle p i
theorem sumLateralTwistAngle_def {P : ℕ} : (sumLateralTwistAngle : SeamCellPosture P → ℝ) =
    fun p ↦ ∑ i : Fin (P - 1), lateralTwistAngle p i := by rfl
@[simp, grind =] theorem sumLateralTwistAngle_apply {P : ℕ} (p : SeamCellPosture P) :
    sumLateralTwistAngle p = ∑ i : Fin (P - 1), lateralTwistAngle p i := by rfl
theorem sumLateralTwistAngle_mem_Ioc {P : ℕ} (hP : 1 < P) (p : SeamCellPosture P) :
    sumLateralTwistAngle p ∈ Set.Ioc (-((P - 1 : ℕ) : ℝ)) ((P - 1 : ℕ) : ℝ) := by
  have h := sum_fin_mem_Ioc (Nat.sub_pos_of_lt hP) fun i ↦ lateralTwistAngle_mem_Ioc p i
  rw [mul_neg, mul_one] at h; exact h
theorem sumLateralTwistAngle_translate {P : ℕ} (a : EuclideanSpace ℝ (Fin 3))
    (p : SeamCellPosture P) : sumLateralTwistAngle (p.translate a) = sumLateralTwistAngle p := by
  simp only [sumLateralTwistAngle_apply (p.translate a), sumLateralTwistAngle_apply p,
    lateralTwistAngle_translate]

/-- Posture-wide sum of axial twist angles (*Posture*, Supp Fig. 3E). -/
noncomputable def sumAxialTwistAngle {P : ℕ} (p : SeamCellPosture P) : ℝ :=
  ∑ i : Fin (P - 1), axialTwistAngle p i
theorem sumAxialTwistAngle_def {P : ℕ} : (sumAxialTwistAngle : SeamCellPosture P → ℝ) =
    fun p ↦ ∑ i : Fin (P - 1), axialTwistAngle p i := by rfl
@[simp, grind =] theorem sumAxialTwistAngle_apply {P : ℕ} (p : SeamCellPosture P) :
    sumAxialTwistAngle p = ∑ i : Fin (P - 1), axialTwistAngle p i := by rfl
theorem sumAxialTwistAngle_mem_Ioc {P : ℕ} (hP : 1 < P) (p : SeamCellPosture P) :
    sumAxialTwistAngle p ∈ Set.Ioc (-((P - 1 : ℕ) : ℝ)) ((P - 1 : ℕ) : ℝ) := by
  have h := sum_fin_mem_Ioc (Nat.sub_pos_of_lt hP) fun i ↦ axialTwistAngle_mem_Ioc p i
  rw [mul_neg, mul_one] at h; exact h
theorem sumAxialTwistAngle_translate {P : ℕ} (a : EuclideanSpace ℝ (Fin 3))
    (p : SeamCellPosture P) : sumAxialTwistAngle (p.translate a) = sumAxialTwistAngle p := by
  simp only [sumAxialTwistAngle_apply (p.translate a), sumAxialTwistAngle_apply p,
    axialTwistAngle_translate]

/-- Posture-wide sum of repaired midpoint bend angles (*Posture*, Supp Fig. 3F). -/
noncomputable def sumMidpointBendAngle {P : ℕ} (p : SeamCellPosture P) : ℝ :=
  ∑ i : Fin (P - 2), midpointBendAngle p i
theorem sumMidpointBendAngle_def {P : ℕ} : (sumMidpointBendAngle : SeamCellPosture P → ℝ) =
    fun p ↦ ∑ i : Fin (P - 2), midpointBendAngle p i := by rfl
@[simp, grind =] theorem sumMidpointBendAngle_apply {P : ℕ} (p : SeamCellPosture P) :
    sumMidpointBendAngle p = ∑ i : Fin (P - 2), midpointBendAngle p i := by rfl
theorem sumMidpointBendAngle_mem_Icc {P : ℕ} (p : SeamCellPosture P) :
    sumMidpointBendAngle p ∈ Set.Icc (0 : ℝ) (180 * ((P - 2 : ℕ) : ℝ)) := by
  have h := sum_fin_mem_Icc fun i ↦ midpointBendAngle_mem_Icc p i
  rw [mul_zero, mul_comm ((P - 2 : ℕ) : ℝ) 180] at h; exact h
theorem sumMidpointBendAngle_translate {P : ℕ} (a : EuclideanSpace ℝ (Fin 3))
    (p : SeamCellPosture P) : sumMidpointBendAngle (p.translate a) = sumMidpointBendAngle p := by
  simp only [sumMidpointBendAngle_apply (p.translate a), sumMidpointBendAngle_apply p,
    midpointBendAngle_translate]

/-- Posture-wide sum of repaired planar intersection angles (*Posture*, Supp Fig. 3G). -/
noncomputable def sumPlanarAngle {P : ℕ} (p : SeamCellPosture P) : ℝ :=
  ∑ i : Fin (P - 2), planarAngle p i
theorem sumPlanarAngle_def {P : ℕ} : (sumPlanarAngle : SeamCellPosture P → ℝ) =
    fun p ↦ ∑ i : Fin (P - 2), planarAngle p i := by rfl
@[simp, grind =] theorem sumPlanarAngle_apply {P : ℕ} (p : SeamCellPosture P) :
    sumPlanarAngle p = ∑ i : Fin (P - 2), planarAngle p i := by rfl
theorem sumPlanarAngle_mem_Icc {P : ℕ} (p : SeamCellPosture P) :
    sumPlanarAngle p ∈ Set.Icc (0 : ℝ) (180 * ((P - 2 : ℕ) : ℝ)) := by
  have h := sum_fin_mem_Icc fun i ↦ planarAngle_mem_Icc p i
  rw [mul_zero, mul_comm ((P - 2 : ℕ) : ℝ) 180] at h; exact h
theorem sumPlanarAngle_translate {P : ℕ} (a : EuclideanSpace ℝ (Fin 3))
    (p : SeamCellPosture P) : sumPlanarAngle (p.translate a) = sumPlanarAngle p := by
  simp only [sumPlanarAngle_apply (p.translate a), sumPlanarAngle_apply p,
    planarAngle_translate]

/-- Concrete non-degenerate 3D curved and twisted `P = 10` (`n₁ = 20`) seam-cell posture witness.
-/
noncomputable def wormPosture20 : SeamCellPosture 10 where
  left i := WithLp.toLp 2 ![-(i.val + 1 : ℝ), 2 * (i.val : ℝ), (i.val : ℝ) ^ 2]
  right i := WithLp.toLp 2 ![(i.val + 1 : ℝ), 2 * (i.val : ℝ), (i.val : ℝ) ^ 2 + (i.val : ℝ)]

theorem wormPosture20_def :
    wormPosture20 =
      { left := fun i ↦ WithLp.toLp 2 ![-(i.val + 1 : ℝ), 2 * (i.val : ℝ), (i.val : ℝ) ^ 2],
        right := fun i ↦
          WithLp.toLp 2 ![(i.val + 1 : ℝ), 2 * (i.val : ℝ), (i.val : ℝ) ^ 2 + (i.val : ℝ)] } := by
  rfl

/-- Concrete 7-dimensional *Posture* feature vector summarizing all seven full-posture sums. -/
noncomputable def postureSummaryFeatures {P : ℕ} (p : SeamCellPosture P) :
    EuclideanSpace ℝ (Fin 7) := WithLp.toLp 2
  ![sumPairDistanceRatio p, sumMidpointDistance p, sumSideCosineSimilarity p,
    sumLateralTwistAngle p, sumAxialTwistAngle p, sumMidpointBendAngle p, sumPlanarAngle p]
theorem postureSummaryFeatures_def {P : ℕ} :
    (postureSummaryFeatures : SeamCellPosture P → EuclideanSpace ℝ (Fin 7)) = fun p ↦
      WithLp.toLp 2 ![sumPairDistanceRatio p, sumMidpointDistance p, sumSideCosineSimilarity p,
        sumLateralTwistAngle p, sumAxialTwistAngle p, sumMidpointBendAngle p, sumPlanarAngle p] :=
  by rfl
theorem postureSummaryFeatures_apply {P : ℕ} (p : SeamCellPosture P) (k : Fin 7) :
    postureSummaryFeatures p k = ![sumPairDistanceRatio p, sumMidpointDistance p,
      sumSideCosineSimilarity p, sumLateralTwistAngle p, sumAxialTwistAngle p,
      sumMidpointBendAngle p, sumPlanarAngle p] k := by rfl
@[simp, grind =] theorem postureSummaryFeatures_apply_one {P : ℕ} (p : SeamCellPosture P) :
    postureSummaryFeatures p 1 = sumMidpointDistance p := by rfl

private lemma wormPosture20_left_ne_right (i : Fin 10) :
    wormPosture20.left i ≠ wormPosture20.right i :=
  vec3_ne_of_coord_ne 0 (by
    simp only [wormPosture20, Matrix.cons_val_zero]
    intro h; have : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _; linarith)

private lemma wormPosture20_toNuclei_injective : Function.Injective wormPosture20.toNuclei := by
  intro a b hab
  have hx := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hab
  have hy := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hab
  have ha0 : (0 : ℝ) ≤ (a.val / 2 : ℕ) := Nat.cast_nonneg _
  have hb0 : (0 : ℝ) ≤ (b.val / 2 : ℕ) := Nat.cast_nonneg _
  by_cases ha : a.val % 2 = 0 <;> by_cases hb : b.val % 2 = 0
  · simp only [SeamCellPosture.toNuclei, ha, ↓reduceIte, hb, wormPosture20,
      Matrix.cons_val_one, Matrix.cons_val_zero] at hy
    have hdiv : a.val / 2 = b.val / 2 :=
      by exact_mod_cast (by linarith : (↑(a.val / 2) : ℝ) = ↑(b.val / 2))
    exact Fin.ext (by omega)
  · simp only [SeamCellPosture.toNuclei, ha, ↓reduceIte, hb, wormPosture20,
      Matrix.cons_val_zero] at hx; exfalso; linarith
  · simp only [SeamCellPosture.toNuclei, ha, ↓reduceIte, hb, wormPosture20,
      Matrix.cons_val_zero] at hx; exfalso; linarith
  · simp only [SeamCellPosture.toNuclei, ha, ↓reduceIte, hb, wormPosture20,
      Matrix.cons_val_one, Matrix.cons_val_zero] at hy
    have hdiv : a.val / 2 = b.val / 2 :=
      by exact_mod_cast (by linarith : (↑(a.val / 2) : ℝ) = ↑(b.val / 2))
    exact Fin.ext (by omega)

private lemma wormPosture20_lateralTwist_zero_ne_zero :
    lateralTwistAngle wormPosture20 0 ≠ 0 := by
  rw [lateralTwistAngle_apply, dihedralTwist3_apply]; dsimp only
  set v₁ := wormPosture20.left ⟨(0 : Fin 9).val + 1, by omega⟩ -
    wormPosture20.left ⟨(0 : Fin 9).val, by omega⟩
  set v₂ := wormPosture20.left ⟨(0 : Fin 9).val, by omega⟩ -
    wormPosture20.right ⟨(0 : Fin 9).val, by omega⟩
  set v₃ := wormPosture20.right ⟨(0 : Fin 9).val, by omega⟩ -
    wormPosture20.right ⟨(0 : Fin 9).val + 1, by omega⟩
  have hv₁ : v₁ ≠ 0 := vec3_ne_of_coord_ne 1 (by norm_num [v₁, wormPosture20])
  have hv₂ : v₂ ≠ 0 := sub_ne_zero.mpr (wormPosture20_left_ne_right 0)
  have hv₃ : v₃ ≠ 0 := vec3_ne_of_coord_ne 1 (by norm_num [v₃, wormPosture20])
  intro h0; rcases mul_eq_zero.mp h0 with hpi0 | hat0
  · exact one_div_ne_zero Real.pi_ne_zero hpi0
  · rw [Real.arctan2_eq_zero_iff] at hat0; have hnum := hat0.2
    simp only [unitVec3, cross3_smul_left, cross3_smul_right, real_inner_smul_left,
      real_inner_smul_right] at hnum
    have hdot : ⟪cross3 (cross3 v₁ v₂) (cross3 v₂ v₃), v₂⟫ = -16 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, vec3_dotProduct]
      simp [v₁, v₂, v₃, wormPosture20, cross3_apply, cross_apply]; norm_num
    rw [hdot] at hnum
    have hv₁n : ‖v₁‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hv₁)
    have hv₂n : ‖v₂‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hv₂)
    have hv₃n : ‖v₃‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hv₃)
    exact absurd hnum (mul_ne_zero hv₂n (mul_ne_zero hv₃n (mul_ne_zero hv₂n
      (mul_ne_zero hv₂n (mul_ne_zero hv₁n (by norm_num))))))

private lemma wormPosture20_midpointDistance_pos (i : Fin 9) :
    0 < midpointDistance wormPosture20 i :=
  midpointDistance_pos (vec3_ne_of_coord_ne 1 (by
    simp only [pairMidpoint_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, wormPosture20,
      Matrix.cons_val_one, Matrix.cons_val_zero, Nat.cast_add, Nat.cast_one]; intro h; linarith))

private lemma wormPosture20_sumMidpointDistance_pos :
    0 < sumMidpointDistance wormPosture20 := by
  rw [sumMidpointDistance_apply]
  exact Finset.sum_pos (fun i _ ↦ wormPosture20_midpointDistance_pos i) Finset.univ_nonempty

private lemma wormPosture20_sumPairDistanceRatio_pos :
    0 < sumPairDistanceRatio wormPosture20 := by
  rw [sumPairDistanceRatio_apply]
  exact Finset.sum_pos
    (fun i _ ↦ pairDistanceRatio_pos (wormPosture20_left_ne_right ⟨i.val, by omega⟩)
      (wormPosture20_left_ne_right ⟨i.val + 1, by omega⟩))
    Finset.univ_nonempty

private lemma wormPosture20_sumMidpointBendAngle_mem :
    sumMidpointBendAngle wormPosture20 ∈ Set.Icc (0 : ℝ) 1440 := by
  have h1440 : (180 * ((10 - 2 : ℕ) : ℝ)) = 1440 := by norm_num
  have h := sumMidpointBendAngle_mem_Icc wormPosture20; rw [h1440] at h; exact h

private lemma wormPosture20_sumPlanarAngle_mem :
    sumPlanarAngle wormPosture20 ∈ Set.Icc (0 : ℝ) 1440 := by
  have h1440 : (180 * ((10 - 2 : ℕ) : ℝ)) = 1440 := by norm_num
  have h := sumPlanarAngle_mem_Icc wormPosture20; rw [h1440] at h; exact h

/-- Full `n₁ = 20` (`P = 10`, `k = 2`, `M = 10` branches) geometric non-vacuity witness. -/
theorem wormPosture20_nondegenerate :
    branchCount (2 * 10) 2 = 10 ∧
      (∀ m, 1 ≤ m → m ≤ 10 → branchBlockSize (2 * 10) 2 m = 2) ∧
      (assignmentMatrixSet 20 20).Nonempty ∧
      (∀ i : Fin 10, wormPosture20.left i ≠ wormPosture20.right i) ∧
      Function.Injective wormPosture20.toNuclei ∧
      (∀ i : Fin 10, 0 < pairDistance wormPosture20 i) ∧
      (∀ i : Fin 9, 0 < pairDistanceRatio wormPosture20 i) ∧
      (∀ i : Fin 9, 0 < midpointDistance wormPosture20 i) ∧
      (∀ i : Fin 9, sideCosineSimilarity wormPosture20 i ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∀ i : Fin 9, lateralTwistAngle wormPosture20 i ∈ Set.Ioc (-1 : ℝ) 1) ∧
      lateralTwistAngle wormPosture20 0 ≠ 0 ∧
      (∀ i : Fin 9, axialTwistAngle wormPosture20 i ∈ Set.Ioc (-1 : ℝ) 1) ∧
      (∀ i : Fin 8, midpointBendAngle wormPosture20 i ∈ Set.Icc (0 : ℝ) 180) ∧
      (∀ i : Fin 8, planarAngle wormPosture20 i ∈ Set.Icc (0 : ℝ) 180) ∧
      0 < sumPairDistanceRatio wormPosture20 ∧ 0 < sumMidpointDistance wormPosture20 ∧
      sumMidpointBendAngle wormPosture20 ∈ Set.Icc (0 : ℝ) 1440 ∧
      sumPlanarAngle wormPosture20 ∈ Set.Icc (0 : ℝ) 1440 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using branchCount_eq_div_of_dvd (n₁ := 2 * 10) (k := 2) (by norm_num) (by norm_num)
  · exact fun m hm1 hmM ↦ branchBlockSize_eq_of_dvd (by norm_num) (by norm_num) hm1 (by omega)
  · exact assignmentMatrixSet_nonempty_iff.mpr (le_refl 20)
  · exact wormPosture20_left_ne_right
  · exact wormPosture20_toNuclei_injective
  · exact fun i ↦ pairDistance_pos_of_ne (wormPosture20_left_ne_right i)
  · exact fun i ↦ pairDistanceRatio_pos (wormPosture20_left_ne_right ⟨i.val, by omega⟩)
      (wormPosture20_left_ne_right ⟨i.val + 1, by omega⟩)
  · exact wormPosture20_midpointDistance_pos
  · exact fun i ↦ sideCosineSimilarity_mem_Icc_uncond wormPosture20 i
  · exact fun i ↦ lateralTwistAngle_mem_Ioc wormPosture20 i
  · exact wormPosture20_lateralTwist_zero_ne_zero
  · exact fun i ↦ axialTwistAngle_mem_Ioc wormPosture20 i
  · exact fun i ↦ midpointBendAngle_mem_Icc wormPosture20 i
  · exact fun i ↦ planarAngle_mem_Icc wormPosture20 i
  · exact wormPosture20_sumPairDistanceRatio_pos
  · exact wormPosture20_sumMidpointDistance_pos
  · exact wormPosture20_sumMidpointBendAngle_mem
  · exact wormPosture20_sumPlanarAngle_mem

private def wormDim : ℕ → ℕ | 20 => 7 | _ => 1
private noncomputable def wormAltPosture : SeamCellPosture 10 :=
  wormPosture20.map fun x ↦ (2 : ℝ) • x
private noncomputable def wormFeat :
    ∀ d, (Fin d → Fin 20) → (Fin d → Fin 20) → EuclideanSpace ℝ (Fin (wormDim d))
  | 20, _, l' => postureSummaryFeatures (postureOfTuple (P := 10) wormPosture20.toNuclei l')
  | _, _, _ => 0
private noncomputable def wormTrain :
    ∀ d, (Fin d → Fin 20) → Fin 2 → EuclideanSpace ℝ (Fin (wormDim d))
  | 20, _, ⟨0, _⟩ => postureSummaryFeatures wormPosture20
  | 20, _, ⟨1, _⟩ => postureSummaryFeatures wormAltPosture
  | _, _, _ => 0
private noncomputable def wormMean (d : ℕ) (l : Fin d → Fin 20) :
    EuclideanSpace ℝ (Fin (wormDim d)) := sampleFeatureMeanVec (wormTrain d l)
private noncomputable def wormCov (d : ℕ) (l : Fin d → Fin 20) :
    Matrix (Fin (wormDim d)) (Fin (wormDim d)) ℝ :=
  ProbabilityTheory.covShrinkage (1 / 2 : ℝ) (sampleFeatureScatterVec (wormTrain d l)) 1
private lemma wormFeat_20_coord1 (_l l' : Fin 20 → Fin 20) : wormFeat 20 _l l' (1 : Fin 7) =
    sumMidpointDistance (postureOfTuple (P := 10) wormPosture20.toNuclei l') :=
  postureSummaryFeatures_apply_one _
private lemma wormTrain_zero_coord1 (_l : Fin 20 → Fin 20) :
    wormTrain 20 _l 0 (1 : Fin 7) = sumMidpointDistance wormPosture20 :=
  postureSummaryFeatures_apply_one _
private lemma wormTrain_one_coord1 (_l : Fin 20 → Fin 20) :
    wormTrain 20 _l 1 (1 : Fin 7) = sumMidpointDistance wormAltPosture :=
  postureSummaryFeatures_apply_one _

/-- Non-vacuous Mahalanobis dissimilarity family instance on `n₁ = 20` (`P = 10`, `k = 2`)
with strictly positive-definite shrinkage scatter matrices and positive degree-20 cost. -/
theorem wormPosture20_mahalanobis_nonvacuity :
    ∃ (q : ℕ → ℕ)
      (feat : ∀ d, (Fin d → Fin 20) → (Fin d → Fin 20) → EuclideanSpace ℝ (Fin (q d)))
      (μ : ∀ d, (Fin d → Fin 20) → EuclideanSpace ℝ (Fin (q d)))
      (S : ∀ d, (Fin d → Fin 20) → Matrix (Fin (q d)) (Fin (q d)) ℝ),
      let Z := mahalanobisDissimilarityFamily q feat μ S
      let σ : Fin 20 ↪ Fin 20 := (Equiv.refl (Fin 20)).toEmbedding
      (∀ d l, (S d l).PosDef) ∧ IsNonnegDissimilarity Z ∧
      0 ≤ hypergraphObjective Z (embeddingToMatrix σ) ∧
      (∀ m, 0 ≤ selectionRule Z 2 m σ) ∧ (∀ m, 0 ≤ aggregationRule Z 2 m σ) ∧
      0 < Z 20 id id := by
  have hPD : ∀ d l, (wormCov d l).PosDef := fun d l ↦
    ProbabilityTheory.PosSemidef.posDef_covShrinkage_right (by norm_num) (by norm_num)
      (sampleFeatureScatterVec_posSemidef _) Matrix.PosDef.one
  have hNonneg :
      IsNonnegDissimilarity (mahalanobisDissimilarityFamily wormDim wormFeat wormMean wormCov) :=
    isNonnegDissimilarity_mahalanobis wormDim wormFeat wormMean fun d l ↦ (hPD d l).posSemidef
  have hIdPosture : postureOfTuple (P := 10) wormPosture20.toNuclei id = wormPosture20 := by
    ext i k <;> simp [postureOfTuple, wormPosture20.toNuclei_even, wormPosture20.toNuclei_odd]
  have hAltMD : ∀ i : Fin 9, midpointDistance wormAltPosture i =
      2 * midpointDistance wormPosture20 i := by
    intro i
    have hmid : ∀ j : Fin 10,
        pairMidpoint wormAltPosture j = (2 : ℝ) • pairMidpoint wormPosture20 j := by
      intro j; simp only [pairMidpoint_apply, wormAltPosture, SeamCellPosture.map_left,
        SeamCellPosture.map_right]; match_scalars <;> ring
    rw [midpointDistance_apply, midpointDistance_apply, hmid, hmid, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (by norm_num)]
  have hSumAlt : sumMidpointDistance wormAltPosture = 2 * sumMidpointDistance wormPosture20 := by
    rw [sumMidpointDistance_apply, sumMidpointDistance_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hAltMD i
  have hNeq : wormFeat 20 id id ≠ wormMean 20 id := by
    intro heq
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin (wormDim 20)) ↦ v (1 : Fin 7)) heq
    have hsumPos : 0 < sumMidpointDistance wormPosture20 := wormPosture20_sumMidpointDistance_pos
    have hL : wormFeat 20 id id (1 : Fin 7) = sumMidpointDistance wormPosture20 := by
      rw [wormFeat_20_coord1, hIdPosture]
    have hR : wormMean 20 id (1 : Fin 7) = (3 / 2 : ℝ) * sumMidpointDistance wormPosture20 := by
      rw [wormMean, sampleFeatureMeanVec_apply (wormTrain 20 id) (1 : Fin 7),
        Fin.sum_univ_two, wormTrain_zero_coord1, wormTrain_one_coord1, hSumAlt]
      norm_num; ring
    linarith
  have hPos20 : 0 < mahalanobisDissimilarityFamily wormDim wormFeat wormMean wormCov 20 id id := by
    refine lt_of_le_of_ne (isNonnegDissimilarity_iff.mp hNonneg 20 id id) (Ne.symm ?_)
    rw [mahalanobisDissimilarityFamily_apply, mahalanobisDissimilarity_apply]
    exact mt (ProbabilityTheory.mahalanobisSq_eq_zero_iff (hPD 20 id) (wormMean 20 id)
      (wormFeat 20 id id)).mp hNeq
  let σ : Fin 20 ↪ Fin 20 := (Equiv.refl (Fin 20)).toEmbedding
  refine ⟨wormDim, wormFeat, wormMean, wormCov, hPD, hNonneg,
    hypergraphObjective_nonneg hNonneg (isAssignmentMatrix_embeddingToMatrix σ),
    fun m ↦ selectionRule_nonneg hNonneg 2 m σ,
    fun m ↦ aggregationRule_nonneg hNonneg 2 m σ, hPos20⟩

end PostureSumsAndWitness

end Papers.arxiv_2104_10003
