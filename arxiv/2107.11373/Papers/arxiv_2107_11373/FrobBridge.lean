/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenan Fan, Huang Fang, Michael P.
   Friedlander, "Cardinality-constrained structured data-fitting problems", arXiv:2107.11373v2
   (2021-07-23), https://arxiv.org/abs/2107.11373. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Topology.MetricSpace.HausdorffLp
public import Papers.arxiv_2107_11373.MatrixAtoms

/-!
# Frobenius Euclidean-Space Bridge for Matrix Primal-Dual Formulations

Isometric linear equivalence `toFrobLp` between `Matrix (Fin m) (Fin n) ℝ` (equipped with the
Frobenius norm and trace inner product) and `EuclideanSpace ℝ (Fin m × Fin n)`, together with
exact transfer lemmas for cones, atomic gauges, atomic cardinalities, atomic supports, support
functions, exposed atoms, and directed Hausdorff distances. This embeds `rankOneMatrixAtoms` and
`essConeSpectral` into the Hilbert space `EuclideanSpace ℝ (Fin m × Fin n)` so continuous linear
operators `M : EuclideanSpace ℝ (Fin m × Fin n) →L[ℝ] F` compose directly with `Defs.lean` and
`AtomIdentification.lean`.

## Main declarations

* `Papers.arxiv_2107_11373.toFrobLp`, `Papers.arxiv_2107_11373.ofFrobLp`: Frobenius linear
  isometric equivalence between `Matrix (Fin m) (Fin n) ℝ` and `EuclideanSpace ℝ (Fin m × Fin n)`.
* `Papers.arxiv_2107_11373.rankOneFrobAtoms`, `Papers.arxiv_2107_11373.essConeSpectralLp`:
  Frobenius Hilbert-space embeddings of `rankOneMatrixAtoms` and `essConeSpectral`.
* Transfer lemmas for `Convex.cone`, `Convex.atomicGauge`, `Convex.atomicCard`,
  `Convex.IsAtomicSupport`, `Convex.erealSupportFun`, `Convex.supportFun`,
  `Convex.exposedAtoms`, `Convex.approxExposedAtoms`, and `Metric.directedHausdorffDist`.

## Source correspondence

Read against `main.tex` (`arXiv:2107.11373v2`), Section 6.2
(`\label{sec:spectral}`, `main.tex:535`: matrix linear operators `M : ℝ^{m×n} → ℝ^{p×q}`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Bornology Filter Set Topology
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius Pointwise

namespace Papers.arxiv_2107_11373

/-- Canonical linear equivalence `Matrix (Fin m) (Fin n) ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m × Fin n)`
realizing the Frobenius inner product space structure on `m × n` real matrices. -/
def toFrobLp (m n : ℕ) : Matrix (Fin m) (Fin n) ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m × Fin n) where
  toFun X := WithLp.toLp 2 (fun p : Fin m × Fin n ↦ X p.1 p.2)
  map_add' X Y := by ext ⟨i, j⟩; rfl
  map_smul' r X := by ext ⟨i, j⟩; rfl
  invFun x := Matrix.of (fun i j ↦ x.ofLp (i, j))
  left_inv X := by ext i j; rfl
  right_inv x := by ext ⟨i, j⟩; rfl

/-- Inverse equivalence `EuclideanSpace ℝ (Fin m × Fin n) ≃ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ`. -/
abbrev ofFrobLp (m n : ℕ) : EuclideanSpace ℝ (Fin m × Fin n) ≃ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ :=
  (toFrobLp m n).symm

@[simp, grind =] theorem toFrobLp_ofLp_apply {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (p : Fin m × Fin n) : (toFrobLp m n X).ofLp p = X p.1 p.2 := by rfl

@[simp, grind =] theorem ofFrobLp_apply {m n : ℕ} (x : EuclideanSpace ℝ (Fin m × Fin n))
    (i : Fin m) (j : Fin n) : ofFrobLp m n x i j = x.ofLp (i, j) := by rfl

/-- `toFrobLp` preserves the real Frobenius inner product. -/
@[simp, grind =] theorem inner_toFrobLp {m n : ℕ} (X Y : Matrix (Fin m) (Fin n) ℝ) :
    ⟪toFrobLp m n X, toFrobLp m n Y⟫_ℝ = ⟪X, Y⟫_ℝ := by
  rw [PiLp.inner_apply, Matrix.frobenius_real_inner_eq_sum_mul, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    simp [RCLike.inner_apply, mul_comm]

/-- `toFrobLp` preserves the Frobenius norm. -/
@[simp, grind =] theorem norm_toFrobLp {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    ‖toFrobLp m n X‖ = ‖X‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_toFrobLp]

/-- `ofFrobLp` preserves the Frobenius norm. -/
@[simp, grind =] theorem norm_ofFrobLp {m n : ℕ} (x : EuclideanSpace ℝ (Fin m × Fin n)) :
    ‖ofFrobLp m n x‖ = ‖x‖ := by
  simpa using (norm_toFrobLp (ofFrobLp m n x)).symm

/-- `toFrobLp` is a `LinearIsometryEquiv` for the Frobenius norm. -/
def toFrobLinearIsometryEquiv (m n : ℕ) :
    Matrix (Fin m) (Fin n) ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m × Fin n) :=
  { toFrobLp m n with norm_map' := norm_toFrobLp }

/-- `toFrobLp` preserves metric distances. -/
@[simp, grind =] theorem dist_toFrobLp {m n : ℕ} (X Y : Matrix (Fin m) (Fin n) ℝ) :
    dist (toFrobLp m n X) (toFrobLp m n Y) = dist X Y :=
  (toFrobLinearIsometryEquiv m n).isometry.dist_eq X Y

/-- Linear equivalences commute with `Convex.cone`. -/
theorem cone_image_linearEquiv {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [AddCommGroup E₂] [Module ℝ E₂] (e : E₁ ≃ₗ[ℝ] E₂) (S : Set E₁) :
    Convex.cone (e '' S) = e '' Convex.cone S := by
  have hray : Convex.ray (e '' S) = e '' Convex.ray S := by
    ext y; simp only [Convex.mem_ray_iff, mem_image]
    constructor
    · rintro ⟨t, ht, _, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨t • a, ⟨t, ht, a, ha, rfl⟩, e.map_smul t a⟩
    · rintro ⟨_, ⟨t, ht, a, ha, rfl⟩, rfl⟩
      exact ⟨t, ht, e a, ⟨a, ha, rfl⟩, e.map_smul t a⟩
  rw [Convex.cone_def, Convex.cone_def, hray]
  exact ((e : E₁ →ₗ[ℝ] E₂).image_convexHull (Convex.ray S)).symm

/-- Linear equivalences preserve `Convex.atomicGauge`. -/
theorem atomicGauge_image_linearEquiv {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [AddCommGroup E₂] [Module ℝ E₂] (e : E₁ ≃ₗ[ℝ] E₂) (A : Set E₁) (x : E₁) :
    Convex.atomicGauge (e '' A) (e x) = Convex.atomicGauge A x := by
  classical
  let φ : A ≃ (e '' A) := Equiv.Set.image e A e.injective
  rw [Convex.atomicGauge_def, Convex.atomicGauge_def]
  congr 1; ext t; constructor
  · rintro ⟨c, hc, hsum, rfl⟩
    refine ⟨c.embDomain φ.symm.toEmbedding, fun a ↦ ?_, ?_, ?_⟩
    · by_cases ha : a ∈ Set.range φ.symm.toEmbedding
      · obtain ⟨b, rfl⟩ := ha
        rw [Finsupp.embDomain_apply_self]; exact hc b
      · rw [Finsupp.embDomain_of_notMem_range _ _ _ ha]
    · apply e.injective
      rw [Finsupp.sum_embDomain, ← hsum, map_finsuppSum]
      refine Finsupp.sum_congr fun b _ ↦ ?_
      rw [map_smul]
      exact congrArg (c b • ·) (congrArg Subtype.val (φ.apply_symm_apply b))
    · simp [Finsupp.sum_embDomain]
  · rintro ⟨c, hc, hsum, rfl⟩
    refine ⟨c.embDomain φ.toEmbedding, fun b ↦ ?_, ?_, ?_⟩
    · by_cases hb : b ∈ Set.range φ.toEmbedding
      · obtain ⟨a, rfl⟩ := hb
        rw [Finsupp.embDomain_apply_self]; exact hc a
      · rw [Finsupp.embDomain_of_notMem_range _ _ _ hb]
    · rw [Finsupp.sum_embDomain, ← hsum, map_finsuppSum]
      exact Finsupp.sum_congr fun a _ ↦ (e.map_smul _ _).symm
    · simp [Finsupp.sum_embDomain]

/-- Linear equivalences preserve `Convex.atomicCard`. -/
theorem atomicCard_image_linearEquiv {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [AddCommGroup E₂] [Module ℝ E₂] (e : E₁ ≃ₗ[ℝ] E₂) (A : Set E₁) (x : E₁) :
    Convex.atomicCard (e '' A) (e x) = Convex.atomicCard A x := by
  classical
  let φ : A ≃ (e '' A) := Equiv.Set.image e A e.injective
  rw [Convex.atomicCard_def, Convex.atomicCard_def]
  congr 1; ext k; constructor
  · rintro ⟨c, hc, hsum, rfl⟩
    refine ⟨c.embDomain φ.symm.toEmbedding, fun a ↦ ?_, ?_, ?_⟩
    · by_cases ha : a ∈ Set.range φ.symm.toEmbedding
      · obtain ⟨b, rfl⟩ := ha
        rw [Finsupp.embDomain_apply_self]; exact hc b
      · rw [Finsupp.embDomain_of_notMem_range _ _ _ ha]
    · apply e.injective
      rw [Finsupp.sum_embDomain, ← hsum, map_finsuppSum]
      refine Finsupp.sum_congr fun b _ ↦ ?_
      rw [map_smul]
      exact congrArg (c b • ·) (congrArg Subtype.val (φ.apply_symm_apply b))
    · simp [Finsupp.support_embDomain, Finset.card_map]
  · rintro ⟨c, hc, hsum, rfl⟩
    refine ⟨c.embDomain φ.toEmbedding, fun b ↦ ?_, ?_, ?_⟩
    · by_cases hb : b ∈ Set.range φ.toEmbedding
      · obtain ⟨a, rfl⟩ := hb
        rw [Finsupp.embDomain_apply_self]; exact hc a
      · rw [Finsupp.embDomain_of_notMem_range _ _ _ hb]
    · rw [Finsupp.sum_embDomain, ← hsum, map_finsuppSum]
      exact Finsupp.sum_congr fun a _ ↦ (e.map_smul _ _).symm
    · simp [Finsupp.support_embDomain, Finset.card_map]

/-- Linear equivalences preserve `Convex.IsAtomicSupport`. -/
theorem isAtomicSupport_image_linearEquiv_iff {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [AddCommGroup E₂] [Module ℝ E₂] (e : E₁ ≃ₗ[ℝ] E₂) {A S : Set E₁} {x : E₁} :
    Convex.IsAtomicSupport (e '' A) (e x) (e '' S) ↔ Convex.IsAtomicSupport A x S := by
  classical
  let φ : A ≃ (e '' A) := Equiv.Set.image e A e.injective
  rw [Convex.isAtomicSupport_iff, Convex.isAtomicSupport_iff, atomicGauge_image_linearEquiv]
  constructor
  · rintro ⟨hsub, hfin, c, hc, hsupp, hsum, hwt⟩
    have hSA : S ⊆ A := fun s hs ↦ by
      obtain ⟨a, ha, heq⟩ := hsub ⟨s, hs, rfl⟩
      exact e.injective heq ▸ ha
    refine ⟨hSA, hfin.of_finite_image e.injective.injOn, c.embDomain φ.symm.toEmbedding,
      fun a ↦ ?_, fun a ↦ ?_, ?_, ?_⟩
    · by_cases ha : a ∈ Set.range φ.symm.toEmbedding
      · obtain ⟨b, rfl⟩ := ha
        rw [Finsupp.embDomain_apply_self]; exact hc b
      · rw [Finsupp.embDomain_of_notMem_range _ _ _ ha]
    · have hc_eq : (c.embDomain φ.symm.toEmbedding) a = c (φ a) := by
        have hφ : φ.symm.toEmbedding (φ a) = a := φ.symm_apply_apply a
        conv_lhs => rw [← hφ, Finsupp.embDomain_apply_self]
      rw [hc_eq, ← hsupp (φ a)]
      exact ⟨fun hs ↦ ⟨a.1, hs, rfl⟩, fun ⟨s, hs, heq⟩ ↦ e.injective heq ▸ hs⟩
    · apply e.injective
      rw [Finsupp.sum_embDomain, ← hsum, map_finsuppSum]
      refine Finsupp.sum_congr fun b _ ↦ ?_
      rw [map_smul]
      exact congrArg (c b • ·) (congrArg Subtype.val (φ.apply_symm_apply b))
    · simpa [Finsupp.sum_embDomain] using hwt
  · rintro ⟨hSA, hfin, c, hc, hsupp, hsum, hwt⟩
    refine ⟨image_mono hSA, hfin.image e, c.embDomain φ.toEmbedding,
      fun b ↦ ?_, fun b ↦ ?_, ?_, ?_⟩
    · by_cases hb : b ∈ Set.range φ.toEmbedding
      · obtain ⟨a, rfl⟩ := hb
        rw [Finsupp.embDomain_apply_self]; exact hc a
      · rw [Finsupp.embDomain_of_notMem_range _ _ _ hb]
    · obtain ⟨a, ha, hab⟩ := b.2
      have hb_eq : b = φ.toEmbedding ⟨a, ha⟩ := by ext; exact hab.symm
      rw [hb_eq, Finsupp.embDomain_apply_self, ← hsupp ⟨a, ha⟩]
      exact ⟨fun ⟨s, hs, hs_eq⟩ ↦ e.injective hs_eq ▸ hs, fun hs ↦ ⟨a, hs, rfl⟩⟩
    · rw [Finsupp.sum_embDomain, ← hsum, map_finsuppSum]
      exact Finsupp.sum_congr fun a _ ↦ (e.map_smul _ _).symm
    · simpa [Finsupp.sum_embDomain] using hwt

/-- `toFrobLp` preserves `Convex.erealSupportFun`. -/
@[simp, grind =] theorem erealSupportFun_toFrobLp {m n : ℕ} (S : Set (Matrix (Fin m) (Fin n) ℝ))
    (Z : Matrix (Fin m) (Fin n) ℝ) :
    Convex.erealSupportFun (toFrobLp m n '' S) (toFrobLp m n Z) = Convex.erealSupportFun S Z := by
  rw [Convex.erealSupportFun_eq_iSup, Convex.erealSupportFun_eq_iSup, iSup_image]
  exact iSup_congr fun A ↦ iSup_congr fun _ ↦ by rw [inner_toFrobLp]

/-- `toFrobLp` preserves `Convex.supportFun`. -/
@[simp, grind =] theorem supportFun_toFrobLp {m n : ℕ} (S : Set (Matrix (Fin m) (Fin n) ℝ))
    (Z : Matrix (Fin m) (Fin n) ℝ) :
    Convex.supportFun (toFrobLp m n '' S) (toFrobLp m n Z) = Convex.supportFun S Z := by
  simp only [Convex.supportFun_def, Set.image_image, inner_toFrobLp]

/-- `toFrobLp` commutes with `Convex.exposedAtoms`. -/
theorem exposedAtoms_toFrobLp {m n : ℕ} (S : Set (Matrix (Fin m) (Fin n) ℝ))
    (Z : Matrix (Fin m) (Fin n) ℝ) :
    Convex.exposedAtoms (toFrobLp m n '' S) (toFrobLp m n Z) =
      toFrobLp m n '' Convex.exposedAtoms S Z := by
  ext x; constructor
  · rintro hx
    rw [Convex.mem_exposedAtoms_iff] at hx
    obtain ⟨⟨A, hAS, rfl⟩, heq⟩ := hx
    rw [inner_toFrobLp, erealSupportFun_toFrobLp] at heq
    exact ⟨A, Convex.mem_exposedAtoms_iff.2 ⟨hAS, heq⟩, rfl⟩
  · rintro ⟨A, hA, rfl⟩
    rw [Convex.mem_exposedAtoms_iff] at hA ⊢
    rw [inner_toFrobLp, erealSupportFun_toFrobLp]
    exact ⟨⟨A, hA.1, rfl⟩, hA.2⟩

/-- `toFrobLp` commutes with `Convex.approxExposedAtoms`. -/
theorem approxExposedAtoms_toFrobLp {m n : ℕ} (S : Set (Matrix (Fin m) (Fin n) ℝ))
    (Z : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ) :
    Convex.approxExposedAtoms (toFrobLp m n '' S) (toFrobLp m n Z) ε =
      toFrobLp m n '' Convex.approxExposedAtoms S Z ε := by
  ext x; constructor
  · rintro hx
    rw [Convex.mem_approxExposedAtoms_iff] at hx
    obtain ⟨⟨A, hAS, rfl⟩, hle⟩ := hx
    rw [inner_toFrobLp, erealSupportFun_toFrobLp] at hle
    exact ⟨A, Convex.mem_approxExposedAtoms_iff.2 ⟨hAS, hle⟩, rfl⟩
  · rintro ⟨A, hA, rfl⟩
    rw [Convex.mem_approxExposedAtoms_iff] at hA ⊢
    rw [inner_toFrobLp, erealSupportFun_toFrobLp]
    exact ⟨⟨A, hA.1, rfl⟩, hA.2⟩

/-- `toFrobLp` preserves `Metric.directedHausdorffDist`. -/
@[simp, grind =] theorem directedHausdorffDist_toFrobLp {m n : ℕ}
    (S₁ S₂ : Set (Matrix (Fin m) (Fin n) ℝ)) :
    Metric.directedHausdorffDist (toFrobLp m n '' S₁) (toFrobLp m n '' S₂) =
      Metric.directedHausdorffDist S₁ S₂ :=
  Metric.directedHausdorffDist_image_isometry (toFrobLinearIsometryEquiv m n).isometry S₁ S₂

/-- Asymmetric rank-1 matrix dictionary embedded in `EuclideanSpace ℝ (Fin m × Fin n)`. -/
def rankOneFrobAtoms (m n : ℕ) : Set (EuclideanSpace ℝ (Fin m × Fin n)) :=
  toFrobLp m n '' rankOneMatrixAtoms m n

theorem rankOneFrobAtoms_def (m n : ℕ) :
    rankOneFrobAtoms m n = toFrobLp m n '' rankOneMatrixAtoms m n := by rfl

/-- `rankOneFrobAtoms m n` is compact. -/
theorem isCompact_rankOneFrobAtoms (m n : ℕ) : IsCompact (rankOneFrobAtoms m n) :=
  (isCompact_rankOneMatrixAtoms m n).image (toFrobLinearIsometryEquiv m n).continuous

/-- `rankOneFrobAtoms m n` is bounded. -/
theorem isBounded_rankOneFrobAtoms (m n : ℕ) : IsBounded (rankOneFrobAtoms m n) :=
  (isCompact_rankOneFrobAtoms m n).isBounded

/-- `rankOneFrobAtoms m n` is centrosymmetric. -/
theorem isCentrosymmetric_rankOneFrobAtoms (m n : ℕ) :
    IsCentrosymmetric (rankOneFrobAtoms m n) := by
  intro x; constructor
  · rintro ⟨X, hX, rfl⟩
    exact ⟨-X, (isCentrosymmetric_rankOneMatrixAtoms m n X).1 hX, map_neg (toFrobLp m n) X⟩
  · intro hx
    obtain ⟨X, hX, hneg⟩ := hx
    have hxeq : x = toFrobLp m n (-X) := by rw [map_neg, neg_eq_iff_eq_neg.1 hneg.symm]
    exact hxeq ▸ ⟨-X, (isCentrosymmetric_rankOneMatrixAtoms m n X).1 hX, rfl⟩

/-- When `0 < m` and `0 < n`, `0 ∈ convexHull ℝ (rankOneFrobAtoms m n)`. -/
theorem zero_mem_convexHull_rankOneFrobAtoms {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (0 : EuclideanSpace ℝ (Fin m × Fin n)) ∈ convexHull ℝ (rankOneFrobAtoms m n) := by
  have himg : convexHull ℝ (toFrobLp m n '' rankOneMatrixAtoms m n) =
      toFrobLp m n '' convexHull ℝ (rankOneMatrixAtoms m n) :=
    ((toFrobLp m n : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ]
      EuclideanSpace ℝ (Fin m × Fin n)).image_convexHull (rankOneMatrixAtoms m n)).symm
  rw [rankOneFrobAtoms_def, himg]
  exact ⟨0, zero_mem_convexHull_rankOneMatrixAtoms hm hn, map_zero _⟩

/-- Spectral essential cone embedded in `EuclideanSpace ℝ (Fin m × Fin n)`. -/
def essConeSpectralLp {m n r : ℕ} (Uk : Matrix (Fin m) (Fin r) ℝ)
    (Vk : Matrix (Fin n) (Fin r) ℝ) : Set (EuclideanSpace ℝ (Fin m × Fin n)) :=
  toFrobLp m n '' essConeSpectral Uk Vk

theorem essConeSpectralLp_def {m n r : ℕ} (Uk : Matrix (Fin m) (Fin r) ℝ)
    (Vk : Matrix (Fin n) (Fin r) ℝ) :
    essConeSpectralLp Uk Vk = toFrobLp m n '' essConeSpectral Uk Vk := by rfl

/-- Every point of `essConeSpectralLp Uk Vk` has atomic cardinality at most `r`. -/
theorem essConeSpectralLp_card_le {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (Uk : Matrix (Fin m) (Fin r) ℝ) (Vk : Matrix (Fin n) (Fin r) ℝ)
    {x : EuclideanSpace ℝ (Fin m × Fin n)} (hx : x ∈ essConeSpectralLp Uk Vk) :
    Convex.atomicCard (rankOneFrobAtoms m n) x ≤ (r : ℕ∞) := by
  obtain ⟨X, hX, rfl⟩ := hx
  rw [rankOneFrobAtoms_def, atomicCard_image_linearEquiv]
  exact essConeSpectral_card_le hm hn Uk Vk hX

/-- Symmetric rank-1 PSD matrix dictionary embedded in `EuclideanSpace ℝ (Fin n × Fin n)`. -/
def symmRankOneFrobAtoms (n : ℕ) : Set (EuclideanSpace ℝ (Fin n × Fin n)) :=
  toFrobLp n n '' symmRankOneMatrixAtoms n

theorem symmRankOneFrobAtoms_def (n : ℕ) :
    symmRankOneFrobAtoms n = toFrobLp n n '' symmRankOneMatrixAtoms n := by rfl

/-- `symmRankOneFrobAtoms n` is compact. -/
theorem isCompact_symmRankOneFrobAtoms (n : ℕ) : IsCompact (symmRankOneFrobAtoms n) :=
  (isCompact_symmRankOneMatrixAtoms n).image (toFrobLinearIsometryEquiv n n).continuous

/-- Symmetric PSD spectral essential cone embedded in `EuclideanSpace ℝ (Fin n × Fin n)`. -/
def essConeSymmSpectralLp {n r : ℕ} (Vk : Matrix (Fin n) (Fin r) ℝ) :
    Set (EuclideanSpace ℝ (Fin n × Fin n)) :=
  toFrobLp n n '' essConeSymmSpectral Vk

theorem essConeSymmSpectralLp_def {n r : ℕ} (Vk : Matrix (Fin n) (Fin r) ℝ) :
    essConeSymmSpectralLp Vk = toFrobLp n n '' essConeSymmSpectral Vk := by rfl

/-- Every point of `essConeSymmSpectralLp Vk` (`0 < n`) has symmetric atomic cardinality at most
`r`. -/
theorem essConeSymmSpectralLp_card_le {n r : ℕ} (hn : 0 < n) (Vk : Matrix (Fin n) (Fin r) ℝ)
    {x : EuclideanSpace ℝ (Fin n × Fin n)} (hx : x ∈ essConeSymmSpectralLp Vk) :
    Convex.atomicCard (symmRankOneFrobAtoms n) x ≤ (r : ℕ∞) := by
  obtain ⟨X, hX, rfl⟩ := hx
  rw [symmRankOneFrobAtoms_def, atomicCard_image_linearEquiv]
  exact essConeSymmSpectral_card_le hn Vk hX

end Papers.arxiv_2107_11373

end
