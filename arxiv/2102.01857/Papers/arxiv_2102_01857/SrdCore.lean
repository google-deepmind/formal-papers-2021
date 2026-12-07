module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Giuliani, "A two-dimensional
   stabilized discontinuous Galerkin method on curvilinear embedded boundary grids",
   arXiv:2102.01857 (v2), https://arxiv.org/abs/2102.01857. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.DiscontinuousGalerkin.ModalBasis

/-!
# Core Algebra, Weighted Inner Products, and Modal Projections for State Redistribution

Foundational combinatorics, weighted inner-product spaces, and modal discontinuous Galerkin (DG)
projection operators for two-dimensional cut-cell state redistribution (`arXiv:2102.01857v2`,
`main.tex` §§4.1–4.3 and §5), built on the PaperLib primitives
`normalizedL2Inner`, `discreteNormalizedInner`, and `modalExpansion` from
`PaperLib.NumericalAnalysis.DiscontinuousGalerkin.ModalBasis`.

## Main declarations

* **Merging covers, overlap counts, volume threshold, and $3 \times 3$ central tile**:
  `IsMergingCover`, `overlapSet`, `overlapCount`, `sum_sum_overlapSet`,
  `sum_sum_inv_overlapCount_mul`, `SatisfiesVolumeThreshold`, `singleton_satisfies_volume_bound`,
  `centralTile2D`, `self_mem_centralTile2D`, `sum_vol_le_centralTile2D`.
* **Weighted neighborhood volumes and continuous / discrete weighted inner products**:
  `weightedNghdVol`, `weightedNghdVol_pos`, `weightedNghdVol_singleton`, `sum_weightedNghdVol`,
  `cellInner`, `nghdInner`, `nghdInner_of_singleton`,
  `cellInner_setIntegral_eq_normalizedL2Inner`, `weightedNghdInner`,
  `weightedNghdInner_of_singleton`, `discreteCellInt`,
  `cellInner_discreteCellInt_eq_discreteNormalizedInner`, `discreteWeightedNghdInner`,
  `discreteWeightedNghdInner_of_singleton`, `discreteWeightedNghdInner_eq_weightedNghdInner`,
  `literalDiscreteWeightedNghdInner`, `literal_eq_wL2_disc`.
* **Orthonormal bases, SRD projections, Pythagoras optimality, and vector systems**:
  `IsOrthonormalCellBasis`, `IsOrthonormalNghdBasis`, `cellInner_modalExpansion_basis`,
  `nghdInner_modalExpansion_basis`, `nghdInner_modalExpansion_self`, `srdCoarsenCoeff`,
  `srdNghdPoly`, `srdRefineCoeff`, `srdStepCoeff`,
  `srdCoarsenCoeff_modalExpansion_of_singleton`, `srdNghdPoly_modalExpansion_of_singleton`,
  `srdCoarsenLinearMap`, `srdRefineLinearMap`, `srdStepLinearMap`, `srdNghdErrSq`,
  `srdNghdErrSq_pythagoras`, `srdNghdPoly_best_approx`, `srdNghdErrSq_eq_iff`,
  `srdNghdErrSq_pythagoras_measure`, `srdNghdPoly_best_approx_measure`,
  `srdNghdErrSq_eq_iff_measure`, `srdStepSysCoeff`, `srdStepSysLinearMap`.

## Source correspondence

* `main.tex`:
  - `\label{sec:mhoods}`, `\label{eq:vmerge}` (lines 477–497): `IsMergingCover`, `overlapSet`,
    `overlapCount`, `SatisfiesVolumeThreshold`, `centralTile2D`, `sum_vol_le_centralTile2D`.
  - `\label{sec:ccbasis}`, `\label{eq:l2_disc}` (lines 533–541): `cellInner`,
    `cellInner_setIntegral_eq_normalizedL2Inner`, `discreteCellInt`,
    `cellInner_discreteCellInt_eq_discreteNormalizedInner`.
  - `\label{sec:wbasis}`, `\label{eq:wL2}`, `\label{eq:wL2_disc}` (lines 644–670):
    `weightedNghdVol`, `nghdInner`, `weightedNghdInner`, `discreteWeightedNghdInner`,
    `literalDiscreteWeightedNghdInner`, `literal_eq_wL2_disc`.
  - `\label{sec:srd2d}`, `\label{eq:qcoeffs}`, `\label{eq:step3}` (lines 407, 696–729):
    `IsOrthonormalCellBasis`, `IsOrthonormalNghdBasis`, `srdCoarsenCoeff`, `srdNghdPoly`,
    `srdRefineCoeff`, `srdStepCoeff`, `srdCoarsenLinearMap`, `srdRefineLinearMap`,
    `srdStepLinearMap`, `srdNghdErrSq`, `srdNghdErrSq_pythagoras`, `srdNghdPoly_best_approx`,
    `srdNghdErrSq_eq_iff`, `srdNghdErrSq_pythagoras_measure`,
    `srdNghdPoly_best_approx_measure`, `srdNghdErrSq_eq_iff_measure`, `srdStepSysCoeff`,
    `srdStepSysLinearMap`.

## Formalization notes

* In `main.tex` §4.3 (`\label{eq:wL2_disc}`, line 666), the printed discrete weighted neighborhood
  inner product inserts an extra factor $|K_{r,s}|$ in front of $\sum_q w_{r,s,q} f g$ even though
  the quadrature weights already satisfy $\sum_q w_{r,s,q} = |K_{r,s}|$ (line 668). Consequently,
  the literal formula (`literalDiscreteWeightedNghdInner`) fails unit normalization
  $\langle 1, 1 \rangle_{\hat{K}_{i,j}} = 1$ whenever $|K_{r,s}| \neq 1$, as proved on a concrete
  two-cell cut-cell witness in `literal_eq_wL2_disc`. Removing the duplicate $|K_{r,s}|$ factor in
  `discreteWeightedNghdInner` restores exact unit normalization and quadrature consistency with
  `weightedNghdInner`.
-/

public section

namespace Papers.arxiv_2102_01857

open MeasureTheory NumericalAnalysis.DiscontinuousGalerkin

/-! ### 1. Overlapping Merging Covers, Overlap Counts, Volume Threshold, and $3 \times 3$ Tile -/

/-- A neighborhood assignment `M : ι → Finset ι` is a merging cover if `∀ i, i ∈ M i`. -/
@[expose] def IsMergingCover {ι : Type*} (M : ι → Finset ι) : Prop := ∀ i, i ∈ M i
theorem isMergingCover_def {ι : Type*} (M : ι → Finset ι) : IsMergingCover M = ∀ i, i ∈ M i := rfl
@[simp, grind =] theorem isMergingCover_iff {ι : Type*} {M : ι → Finset ι} :
    IsMergingCover M ↔ ∀ i, i ∈ M i := Iff.rfl
theorem IsMergingCover.self_mem {ι : Type*} {M : ι → Finset ι} (hM : IsMergingCover M) (i : ι) :
    i ∈ M i := hM i
theorem IsMergingCover.nonempty {ι : Type*} {M : ι → Finset ι} (hM : IsMergingCover M) (i : ι) :
    (M i).Nonempty := ⟨i, hM i⟩
/-- The trivial singleton cover `i ↦ {i}` is a merging cover on any index type. -/
theorem isMergingCover_singleton {ι : Type*} :
    IsMergingCover (fun i : ι ↦ ({i} : Finset ι)) := by simp
/-- Positive witness on `Fin 2` for `IsMergingCover` given by `i ↦ {i}`. -/
theorem isMergingCover_fin2_pos_witness :
    IsMergingCover (fun i : Fin 2 ↦ ({i} : Finset (Fin 2))) := isMergingCover_singleton
/-- Negative witness on `Fin 2` for `IsMergingCover` given by `_ ↦ ∅`. -/
theorem isMergingCover_fin2_neg_witness :
    ¬ IsMergingCover (fun _ : Fin 2 ↦ (∅ : Finset (Fin 2))) := by simp
section OverlapCounts
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Set $W_i = \{j \in \iota \mid i \in M_j\}$ of neighborhood indices overlapping cell `i`. -/
@[expose] def overlapSet (M : ι → Finset ι) (i : ι) : Finset ι :=
  Finset.univ.filter (fun j ↦ i ∈ M j)
theorem overlapSet_def (M : ι → Finset ι) (i : ι) :
    overlapSet M i = Finset.univ.filter (fun j ↦ i ∈ M j) := rfl
@[simp, grind =] theorem mem_overlapSet_iff {M : ι → Finset ι} {i j : ι} :
    j ∈ overlapSet M i ↔ i ∈ M j := by simp [overlapSet_def]
/-- Cell `i` belongs to `overlapSet M i` whenever `M` is a merging cover. -/
theorem self_mem_overlapSet {M : ι → Finset ι} (hM : IsMergingCover M) (i : ι) :
    i ∈ overlapSet M i := mem_overlapSet_iff.mpr (hM i)
@[simp, grind =] theorem overlapSet_singleton (i : ι) :
    overlapSet (fun j : ι ↦ ({j} : Finset ι)) i = {i} := by ext j; simp [eq_comm]
/-- Overlap count $N_i = |W_i|$ counting how many merging neighborhoods contain cell `i`. -/
@[expose] def overlapCount (M : ι → Finset ι) (i : ι) : ℕ := (overlapSet M i).card
theorem overlapCount_def (M : ι → Finset ι) : overlapCount M = fun i ↦ (overlapSet M i).card := rfl
@[grind =] theorem overlapCount_apply (M : ι → Finset ι) (i : ι) :
    overlapCount M i = (overlapSet M i).card := rfl
theorem one_le_overlapCount_of_mem {M : ι → Finset ι} {i j : ι} (hij : i ∈ M j) :
    1 ≤ overlapCount M i := Finset.card_pos.mpr ⟨j, mem_overlapSet_iff.mpr hij⟩
/-- Under `IsMergingCover M`, every cell has overlap count at least `1`. -/
theorem one_le_overlapCount {M : ι → Finset ι} (hM : IsMergingCover M) (i : ι) :
    1 ≤ overlapCount M i := one_le_overlapCount_of_mem (hM i)
/-- Under `IsMergingCover M`, every cell has nonzero overlap count. -/
theorem overlapCount_ne_zero {M : ι → Finset ι} (hM : IsMergingCover M) (i : ι) :
    overlapCount M i ≠ 0 := by have h := one_le_overlapCount hM i; omega
/-- Under `IsMergingCover M`, `(overlapCount M i : ℝ)` is strictly positive. -/
theorem overlapCount_cast_pos {M : ι → Finset ι} (hM : IsMergingCover M) (i : ι) :
    (0 : ℝ) < (overlapCount M i : ℝ) := Nat.cast_pos.mpr (one_le_overlapCount hM i)
theorem overlapCount_cast_ne_zero {M : ι → Finset ι} (hM : IsMergingCover M) (i : ι) :
    (overlapCount M i : ℝ) ≠ 0 := (overlapCount_cast_pos hM i).ne'
theorem overlapCount_cast_ne_zero_of_mem {M : ι → Finset ι} {i j : ι} (hij : i ∈ M j) :
    (overlapCount M i : ℝ) ≠ 0 := (Nat.cast_pos.mpr (one_le_overlapCount_of_mem hij)).ne'
@[simp, grind =] theorem overlapCount_singleton (i : ι) :
    overlapCount (fun j : ι ↦ ({j} : Finset ι)) i = 1 := by simp [overlapCount_apply]
theorem sum_overlapSet_const (M : ι → Finset ι) (i : ι) (c : ℝ) :
    ∑ _j ∈ overlapSet M i, c = (overlapCount M i : ℝ) * c := by simp [overlapCount_apply]
theorem sum_overlapSet_inv_overlapCount {M : ι → Finset ι} (hM : IsMergingCover M) (i : ι) :
    ∑ _j ∈ overlapSet M i, (overlapCount M i : ℝ)⁻¹ = 1 := by
  rw [sum_overlapSet_const, mul_inv_cancel₀ (overlapCount_cast_ne_zero hM i)]
/-- Bipartite incidence double-sum swap between `j ∈ overlapSet M i` and `i ∈ M j`. -/
theorem sum_sum_overlapSet {α : Type*} [AddCommMonoid α] (M : ι → Finset ι) (F : ι → ι → α) :
    ∑ i, ∑ j ∈ overlapSet M i, F i j = ∑ j, ∑ i ∈ M j, F i j := by
  calc ∑ i, ∑ j ∈ overlapSet M i, F i j
      = ∑ i, ∑ j, if i ∈ M j then F i j else 0 :=
        Finset.sum_congr rfl fun i _ ↦ by rw [overlapSet_def, Finset.sum_filter]
    _ = ∑ j, ∑ i, if i ∈ M j then F i j else 0 := Finset.sum_comm
    _ = ∑ j, ∑ i ∈ M j, F i j :=
        Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_filter, Finset.filter_univ_mem]
/-- Partition-of-unity sum-swap identity recovering `∑ i, g i` under `IsMergingCover M`. -/
theorem sum_sum_inv_overlapCount_mul {M : ι → Finset ι} (hM : IsMergingCover M) (g : ι → ℝ) :
    ∑ j, ∑ i ∈ M j, (overlapCount M i : ℝ)⁻¹ * g i = ∑ i, g i := by
  rw [← sum_sum_overlapSet M (fun i _ ↦ (overlapCount M i : ℝ)⁻¹ * g i)]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [sum_overlapSet_const, ← mul_assoc, mul_inv_cancel₀ (overlapCount_cast_ne_zero hM i),
      one_mul]
theorem sum_sum_div_overlapCount {M : ι → Finset ι} (hM : IsMergingCover M) (g : ι → ℝ) :
    ∑ j, ∑ i ∈ M j, g i / (overlapCount M i : ℝ) = ∑ i, g i := by
  simpa only [div_eq_inv_mul] using sum_sum_inv_overlapCount_mul hM g
end OverlapCounts

/-- Merging-neighborhood volume threshold requiring every `M i` to have volume `≥ dx * dy / 2`. -/
@[expose] def SatisfiesVolumeThreshold {ι : Type*} (M : ι → Finset ι) (vol : ι → ℝ)
    (dx dy : ℝ) : Prop :=
  ∀ i, dx * dy / 2 ≤ ∑ r ∈ M i, vol r
theorem satisfiesVolumeThreshold_def {ι : Type*} (M : ι → Finset ι) (vol : ι → ℝ) (dx dy : ℝ) :
    SatisfiesVolumeThreshold M vol dx dy = ∀ i, dx * dy / 2 ≤ ∑ r ∈ M i, vol r := rfl
@[simp, grind =] theorem satisfiesVolumeThreshold_iff {ι : Type*}
    {M : ι → Finset ι} {vol : ι → ℝ} {dx dy : ℝ} :
    SatisfiesVolumeThreshold M vol dx dy ↔ ∀ i, dx * dy / 2 ≤ ∑ r ∈ M i, vol r := Iff.rfl
/-- A singleton neighborhood `M i = {i}` satisfies the bound whenever `dx * dy / 2 ≤ vol i`. -/
theorem singleton_satisfies_volume_bound {ι : Type*} {M : ι → Finset ι} {vol : ι → ℝ}
    {dx dy : ℝ} {i : ι} (hMi : M i = {i}) (hvol : dx * dy / 2 ≤ vol i) :
    dx * dy / 2 ≤ ∑ r ∈ M i, vol r := by simpa [hMi] using hvol
theorem satisfiesVolumeThreshold_singleton {ι : Type*} {vol : ι → ℝ} {dx dy : ℝ}
    (hvol : ∀ i, dx * dy / 2 ≤ vol i) :
    SatisfiesVolumeThreshold (fun i : ι ↦ ({i} : Finset ι)) vol dx dy := fun i ↦
  singleton_satisfies_volume_bound rfl (hvol i)
/-- Positive witness on `Fin 2` for `SatisfiesVolumeThreshold` with a merged cut cell. -/
theorem satisfiesVolumeThreshold_fin2_pos_witness :
    ∃ (M : Fin 2 → Finset (Fin 2)) (vol : Fin 2 → ℝ),
      IsMergingCover M ∧ (∀ i, 0 < vol i) ∧ SatisfiesVolumeThreshold M vol 1 1 :=
  ⟨![{0, 1}, {1}], ![1 / 4, 1], by simp [Fin.forall_fin_two],
    fun i ↦ by fin_cases i <;> norm_num, by
      simp only [satisfiesVolumeThreshold_iff, Fin.forall_fin_two]; norm_num⟩
/-- Negative witness on `Fin 2` for `SatisfiesVolumeThreshold` with an unmerged small cut cell. -/
theorem satisfiesVolumeThreshold_fin2_neg_witness :
    ∃ (M : Fin 2 → Finset (Fin 2)) (vol : Fin 2 → ℝ),
      IsMergingCover M ∧ (∀ i, 0 < vol i) ∧ ¬ SatisfiesVolumeThreshold M vol 1 1 :=
  ⟨fun i ↦ {i}, ![1 / 4, 1], isMergingCover_singleton, fun i ↦ by fin_cases i <;> norm_num, by
    simp only [satisfiesVolumeThreshold_iff, Fin.forall_fin_two]; norm_num⟩
/-- Active computational cells in the $3 \times 3$ central merging tile around `p : ℤ × ℤ`. -/
@[expose] def centralTile2D (active : Finset (ℤ × ℤ)) (p : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  active.filter (fun q ↦ |q.1 - p.1| ≤ 1 ∧ |q.2 - p.2| ≤ 1)
theorem centralTile2D_def (active : Finset (ℤ × ℤ)) (p : ℤ × ℤ) :
    centralTile2D active p = active.filter (fun q ↦ |q.1 - p.1| ≤ 1 ∧ |q.2 - p.2| ≤ 1) := rfl
@[simp, grind =] theorem mem_centralTile2D_iff {active : Finset (ℤ × ℤ)} {p q : ℤ × ℤ} :
    q ∈ centralTile2D active p ↔ q ∈ active ∧ |q.1 - p.1| ≤ 1 ∧ |q.2 - p.2| ≤ 1 := by
  simp [centralTile2D_def]
theorem centralTile2D_subset_active (active : Finset (ℤ × ℤ)) (p : ℤ × ℤ) :
    centralTile2D active p ⊆ active := Finset.filter_subset _ active
/-- Every active cell `p ∈ active` belongs to its own $3 \times 3$ central tile. -/
theorem self_mem_centralTile2D {active : Finset (ℤ × ℤ)} {p : ℤ × ℤ} (hp : p ∈ active) :
    p ∈ centralTile2D active p := by simp [hp]
/-- Enlarging `M_normal p ⊆ centralTile2D active p` to `centralTile2D` increases cell volume. -/
theorem sum_vol_le_centralTile2D {active : Finset (ℤ × ℤ)}
    {M_normal : ℤ × ℤ → Finset (ℤ × ℤ)} {vol : ℤ × ℤ → ℝ} {p : ℤ × ℤ}
    (hsub : M_normal p ⊆ centralTile2D active p) (hvol : ∀ q ∈ centralTile2D active p, 0 ≤ vol q) :
    ∑ q ∈ M_normal p, vol q ≤ ∑ q ∈ centralTile2D active p, vol q :=
  Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ ↦ hvol q hq

/-! ### 2. Weighted Neighborhood Volumes and Continuous / Repaired Discrete Inner Products -/

private lemma linear_map_add_fun {X : Type*} (L : (X → ℝ) →ₗ[ℝ] ℝ) (f g : X → ℝ) :
    L (fun x ↦ f x + g x) = L f + L g := L.map_add f g
private lemma linear_map_smul_fun {X : Type*} (L : (X → ℝ) →ₗ[ℝ] ℝ) (a : ℝ) (f : X → ℝ) :
    L (fun x ↦ a * f x) = a * L f := L.map_smul a f

section AbstractInnerProducts
variable {ι X : Type*}
section Basic
variable (cellInt : ι → (X → ℝ) → ℝ) (vol : ι → ℝ)
/-- Abstract volume-normalized cell inner-product pairing $|K_i|^{-1} \mathcal{I}_i(f g)$. -/
noncomputable def cellInner (i : ι) (f g : X → ℝ) : ℝ := (vol i)⁻¹ * cellInt i (fun x ↦ f x * g x)
theorem cellInner_def :
    cellInner cellInt vol = fun i f g ↦ (vol i)⁻¹ * cellInt i (fun x ↦ f x * g x) := by rfl
@[grind =] theorem cellInner_apply (i : ι) (f g : X → ℝ) :
    cellInner cellInt vol i f g = (vol i)⁻¹ * cellInt i (fun x ↦ f x * g x) := by rfl
theorem cellInner_symm (i : ι) (f g : X → ℝ) :
    cellInner cellInt vol i f g = cellInner cellInt vol i g f := by
  simp only [cellInner_apply, mul_comm (f _)]
end Basic
section Linear
variable (cellInt : ι → (X → ℝ) →ₗ[ℝ] ℝ) (vol : ι → ℝ)
theorem cellInner_add_left (i : ι) (f₁ f₂ g : X → ℝ) :
    cellInner (fun r ↦ cellInt r) vol i (f₁ + f₂) g =
      cellInner (fun r ↦ cellInt r) vol i f₁ g + cellInner (fun r ↦ cellInt r) vol i f₂ g := by
  simp [cellInner_apply, add_mul, linear_map_add_fun, mul_add]
theorem cellInner_add_right (i : ι) (f g₁ g₂ : X → ℝ) :
    cellInner (fun r ↦ cellInt r) vol i f (g₁ + g₂) =
      cellInner (fun r ↦ cellInt r) vol i f g₁ + cellInner (fun r ↦ cellInt r) vol i f g₂ := by
  rw [cellInner_symm, cellInner_add_left, cellInner_symm _ _ _ g₁, cellInner_symm _ _ _ g₂]
theorem cellInner_smul_left (i : ι) (a : ℝ) (f g : X → ℝ) :
    cellInner (fun r ↦ cellInt r) vol i (a • f) g =
      a * cellInner (fun r ↦ cellInt r) vol i f g := by
  simp [cellInner_apply, mul_assoc, linear_map_smul_fun, mul_left_comm]
theorem cellInner_smul_right (i : ι) (a : ℝ) (f g : X → ℝ) :
    cellInner (fun r ↦ cellInt r) vol i f (a • g) =
      a * cellInner (fun r ↦ cellInt r) vol i f g := by
  rw [cellInner_symm, cellInner_smul_left, cellInner_symm]
end Linear
theorem cellInner_self_nonneg {cellInt : ι → (X → ℝ) → ℝ} {vol : ι → ℝ} {i : ι} {f : X → ℝ}
    (hvol : 0 ≤ vol i) (hint : 0 ≤ cellInt i (fun x ↦ f x * f x)) :
    0 ≤ cellInner cellInt vol i f f := mul_nonneg (inv_nonneg.mpr hvol) hint
theorem cellInner_one_one {cellInt : ι → (X → ℝ) → ℝ} {vol : ι → ℝ} {i : ι}
    (hvol : vol i ≠ 0) (hone : cellInt i (fun _ ↦ 1) = vol i) :
    cellInner cellInt vol i 1 1 = 1 := by
  simp only [cellInner_apply, Pi.one_apply, mul_one, hone, inv_mul_cancel₀ hvol]
end AbstractInnerProducts

section NghdInnerProducts
variable {ι X : Type*} [Fintype ι] [DecidableEq ι]
/-- Overlap-weighted merging-neighborhood volume $|\hat{K}_i| = \sum_{r \in M_i} |K_r| / N_r$. -/
noncomputable def weightedNghdVol (M : ι → Finset ι) (vol : ι → ℝ) (i : ι) : ℝ :=
  ∑ r ∈ M i, vol r / (overlapCount M r : ℝ)
theorem weightedNghdVol_def (M : ι → Finset ι) (vol : ι → ℝ) :
    weightedNghdVol M vol = fun i ↦ ∑ r ∈ M i, vol r / (overlapCount M r : ℝ) := by rfl
@[simp, grind =] theorem weightedNghdVol_apply (M : ι → Finset ι) (vol : ι → ℝ) (i : ι) :
    weightedNghdVol M vol i = ∑ r ∈ M i, vol r / (overlapCount M r : ℝ) := by rfl
theorem weightedNghdVol_nonneg {M : ι → Finset ι} {vol : ι → ℝ} {i : ι}
    (hvol : ∀ r ∈ M i, 0 ≤ vol r) : 0 ≤ weightedNghdVol M vol i :=
  Finset.sum_nonneg fun r hr ↦ div_nonneg (hvol r hr) (Nat.cast_nonneg _)
/-- Strict positivity of `weightedNghdVol M vol i` for a merging cover with positive volumes. -/
theorem weightedNghdVol_pos {M : ι → Finset ι} {vol : ι → ℝ}
    (hM : IsMergingCover M) (hvol : ∀ r, 0 < vol r) (i : ι) : 0 < weightedNghdVol M vol i :=
  Finset.sum_pos (fun r _ ↦ div_pos (hvol r) (overlapCount_cast_pos hM r)) (hM.nonempty i)
theorem weightedNghdVol_ne_zero {M : ι → Finset ι} {vol : ι → ℝ}
    (hM : IsMergingCover M) (hvol : ∀ r, 0 < vol r) (i : ι) : weightedNghdVol M vol i ≠ 0 :=
  (weightedNghdVol_pos hM hvol i).ne'
/-- On `M i = {i}`, `weightedNghdVol M vol i = vol i / overlapCount M i`. -/
theorem weightedNghdVol_singleton {M : ι → Finset ι} (vol : ι → ℝ) {i : ι} (hMi : M i = {i}) :
    weightedNghdVol M vol i = vol i / (overlapCount M i : ℝ) := by simp [hMi]
/-- Total weighted neighborhood volume equals total cell volume under `IsMergingCover M`. -/
theorem sum_weightedNghdVol {M : ι → Finset ι} (hM : IsMergingCover M) (vol : ι → ℝ) :
    ∑ i, weightedNghdVol M vol i = ∑ i, vol i := by
  simpa only [weightedNghdVol_apply] using sum_sum_div_overlapCount hM vol

section Basic
variable (cellInt : ι → (X → ℝ) → ℝ) (M : ι → Finset ι) (vol : ι → ℝ)
/-- Abstract overlap-weighted neighborhood pairing
$|\hat{K}_i|^{-1} \sum_{r \in M_i} N_r^{-1} \mathcal{I}_r(f g)$. -/
noncomputable def nghdInner (i : ι) (f g : X → ℝ) : ℝ :=
  (weightedNghdVol M vol i)⁻¹ * ∑ r ∈ M i, (overlapCount M r : ℝ)⁻¹ * cellInt r (fun x ↦ f x * g x)
theorem nghdInner_def : nghdInner cellInt M vol = fun i f g ↦ (weightedNghdVol M vol i)⁻¹ *
    ∑ r ∈ M i, (overlapCount M r : ℝ)⁻¹ * cellInt r (fun x ↦ f x * g x) := by rfl
@[grind =] theorem nghdInner_apply (i : ι) (f g : X → ℝ) : nghdInner cellInt M vol i f g =
    (weightedNghdVol M vol i)⁻¹ *
      ∑ r ∈ M i, (overlapCount M r : ℝ)⁻¹ * cellInt r (fun x ↦ f x * g x) := by rfl
theorem nghdInner_symm (i : ι) (f g : X → ℝ) :
    nghdInner cellInt M vol i f g = nghdInner cellInt M vol i g f := by
  simp only [nghdInner_apply, mul_comm (f _)]
end Basic
section Linear
variable (cellInt : ι → (X → ℝ) →ₗ[ℝ] ℝ) (M : ι → Finset ι) (vol : ι → ℝ)
theorem nghdInner_add_left (i : ι) (f₁ f₂ g : X → ℝ) :
    nghdInner (fun r ↦ cellInt r) M vol i (f₁ + f₂) g =
      nghdInner (fun r ↦ cellInt r) M vol i f₁ g + nghdInner (fun r ↦ cellInt r) M vol i f₂ g := by
  simp [nghdInner_apply, add_mul, linear_map_add_fun, mul_add, Finset.sum_add_distrib]
theorem nghdInner_add_right (i : ι) (f g₁ g₂ : X → ℝ) :
    nghdInner (fun r ↦ cellInt r) M vol i f (g₁ + g₂) =
      nghdInner (fun r ↦ cellInt r) M vol i f g₁ + nghdInner (fun r ↦ cellInt r) M vol i f g₂ := by
  rw [nghdInner_symm, nghdInner_add_left, nghdInner_symm _ _ _ _ g₁, nghdInner_symm _ _ _ _ g₂]
theorem nghdInner_smul_left (i : ι) (a : ℝ) (f g : X → ℝ) :
    nghdInner (fun r ↦ cellInt r) M vol i (a • f) g =
      a * nghdInner (fun r ↦ cellInt r) M vol i f g := by
  simp [nghdInner_apply, mul_assoc, linear_map_smul_fun, Finset.mul_sum, mul_left_comm]
theorem nghdInner_smul_right (i : ι) (a : ℝ) (f g : X → ℝ) :
    nghdInner (fun r ↦ cellInt r) M vol i f (a • g) =
      a * nghdInner (fun r ↦ cellInt r) M vol i f g := by
  rw [nghdInner_symm, nghdInner_smul_left, nghdInner_symm]
end Linear
/-- Self-nonnegativity of `nghdInner` for nonnegative cell volumes and integrals of `f * f`. -/
theorem nghdInner_self_nonneg {cellInt : ι → (X → ℝ) → ℝ} {M : ι → Finset ι} {vol : ι → ℝ}
    {i : ι} {f : X → ℝ} (hvol : ∀ r ∈ M i, 0 ≤ vol r)
    (hint : ∀ r ∈ M i, 0 ≤ cellInt r (fun x ↦ f x * f x)) : 0 ≤ nghdInner cellInt M vol i f f :=
  mul_nonneg (inv_nonneg.mpr (weightedNghdVol_nonneg hvol))
    (Finset.sum_nonneg fun r hr ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (hint r hr))
/-- Unit normalization `nghdInner cellInt M vol i 1 1 = 1` for a merging cover with positive `vol`.
-/
theorem nghdInner_one_one {cellInt : ι → (X → ℝ) → ℝ} {M : ι → Finset ι} {vol : ι → ℝ} {i : ι}
    (hM : IsMergingCover M) (hvol : ∀ r, 0 < vol r)
    (hone : ∀ r ∈ M i, cellInt r (fun _ ↦ 1) = vol r) : nghdInner cellInt M vol i 1 1 = 1 := by
  rw [nghdInner_apply, show ∑ r ∈ M i, (overlapCount M r : ℝ)⁻¹ *
      cellInt r (fun x ↦ (1 : X → ℝ) x * (1 : X → ℝ) x) = weightedNghdVol M vol i from
    Finset.sum_congr rfl fun r hr ↦ by simp [hone r hr, div_eq_inv_mul],
    inv_mul_cancel₀ (weightedNghdVol_ne_zero hM hvol i)]
/-- Single-cell overlap-count cancellation: when `M i = {i}`, `nghdInner` equals `cellInner`. -/
theorem nghdInner_of_singleton (cellInt : ι → (X → ℝ) → ℝ) {M : ι → Finset ι} (vol : ι → ℝ)
    {i : ι} (hMi : M i = {i}) (f g : X → ℝ) :
    nghdInner cellInt M vol i f g = cellInner cellInt vol i f g := by
  have hi : i ∈ M i := by simp [hMi]
  have hN : (overlapCount M i : ℝ) ≠ 0 := overlapCount_cast_ne_zero_of_mem hi
  rw [nghdInner_apply, cellInner_apply, weightedNghdVol_singleton vol hMi, hMi,
    Finset.sum_singleton, inv_div, div_eq_mul_inv]
  calc (overlapCount M i : ℝ) * (vol i)⁻¹ *
          ((overlapCount M i : ℝ)⁻¹ * cellInt i (fun x ↦ f x * g x))
      = ((overlapCount M i : ℝ) * (overlapCount M i : ℝ)⁻¹) *
          ((vol i)⁻¹ * cellInt i (fun x ↦ f x * g x)) := by ring
    _ = (vol i)⁻¹ * cellInt i (fun x ↦ f x * g x) := by rw [mul_inv_cancel₀ hN, one_mul]
end NghdInnerProducts

section MeasureInnerProducts
variable {ι X : Type*} [MeasurableSpace X]
/-- On cell `i`, `cellInner` for set integration coincides with `normalizedL2Inner μ (K i)`. -/
theorem cellInner_setIntegral_eq_normalizedL2Inner (μ : Measure X) (K : ι → Set X) (i : ι)
    (f g : X → ℝ) :
    cellInner (fun r h ↦ ∫ x in K r, h x ∂μ) (fun r ↦ μ.real (K r)) i f g =
      normalizedL2Inner μ (K i) f g := by
  rw [cellInner_apply, normalizedL2Inner_apply]

section FiniteGrid
variable [Fintype ι] [DecidableEq ι]
section ExplicitM
variable (μ : Measure X) (K : ι → Set X) (M : ι → Finset ι)
/-- Continuous overlap-weighted merging-neighborhood inner product with respect to `μ` and `K`. -/
noncomputable def weightedNghdInner (i : ι) (f g : X → ℝ) : ℝ :=
  (weightedNghdVol M (fun r ↦ μ.real (K r)) i)⁻¹ *
    ∑ r ∈ M i, (overlapCount M r : ℝ)⁻¹ * ∫ x in K r, f x * g x ∂μ
theorem weightedNghdInner_def : weightedNghdInner μ K M =
    fun i f g ↦ (weightedNghdVol M (fun r ↦ μ.real (K r)) i)⁻¹ *
      ∑ r ∈ M i, (overlapCount M r : ℝ)⁻¹ * ∫ x in K r, f x * g x ∂μ := by rfl
@[grind =] theorem weightedNghdInner_apply (i : ι) (f g : X → ℝ) :
    weightedNghdInner μ K M i f g = (weightedNghdVol M (fun r ↦ μ.real (K r)) i)⁻¹ *
      ∑ r ∈ M i, (overlapCount M r : ℝ)⁻¹ * ∫ x in K r, f x * g x ∂μ := by rfl
theorem weightedNghdInner_symm (i : ι) (f g : X → ℝ) :
    weightedNghdInner μ K M i f g = weightedNghdInner μ K M i g f :=
  nghdInner_symm (fun r h ↦ ∫ x in K r, h x ∂μ) M (fun r ↦ μ.real (K r)) i f g
theorem weightedNghdInner_add_left (i : ι) {f₁ f₂ g : X → ℝ}
    (hf₁ : ∀ r ∈ M i, IntegrableOn (fun x ↦ f₁ x * g x) (K r) μ)
    (hf₂ : ∀ r ∈ M i, IntegrableOn (fun x ↦ f₂ x * g x) (K r) μ) :
    weightedNghdInner μ K M i (f₁ + f₂) g =
      weightedNghdInner μ K M i f₁ g + weightedNghdInner μ K M i f₂ g := by
  rw [weightedNghdInner_apply, weightedNghdInner_apply, weightedNghdInner_apply, ← mul_add,
    ← Finset.sum_add_distrib]; congr 1; refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [show (fun x ↦ (f₁ + f₂) x * g x) = fun x ↦ f₁ x * g x + f₂ x * g x from
    funext fun x ↦ add_mul (f₁ x) (f₂ x) (g x), integral_add (hf₁ r hr) (hf₂ r hr), mul_add]
theorem weightedNghdInner_add_right (i : ι) {f g₁ g₂ : X → ℝ}
    (hg₁ : ∀ r ∈ M i, IntegrableOn (fun x ↦ f x * g₁ x) (K r) μ)
    (hg₂ : ∀ r ∈ M i, IntegrableOn (fun x ↦ f x * g₂ x) (K r) μ) :
    weightedNghdInner μ K M i f (g₁ + g₂) =
      weightedNghdInner μ K M i f g₁ + weightedNghdInner μ K M i f g₂ := by
  rw [weightedNghdInner_symm, weightedNghdInner_add_left μ K M i
      (fun r hr ↦ by simpa only [mul_comm] using hg₁ r hr)
      (fun r hr ↦ by simpa only [mul_comm] using hg₂ r hr),
    weightedNghdInner_symm μ K M i g₁, weightedNghdInner_symm μ K M i g₂]
theorem weightedNghdInner_smul_left (i : ι) (a : ℝ) (f g : X → ℝ) :
    weightedNghdInner μ K M i (a • f) g = a * weightedNghdInner μ K M i f g := by
  rw [weightedNghdInner_apply, weightedNghdInner_apply, ← mul_left_comm]
  congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [show (fun x ↦ (a • f) x * g x) = fun x ↦ a * (f x * g x) from
    funext fun x ↦ mul_assoc a (f x) (g x), integral_const_mul, mul_left_comm]
theorem weightedNghdInner_smul_right (i : ι) (a : ℝ) (f g : X → ℝ) :
    weightedNghdInner μ K M i f (a • g) = a * weightedNghdInner μ K M i f g := by
  rw [weightedNghdInner_symm, weightedNghdInner_smul_left, weightedNghdInner_symm]
theorem weightedNghdInner_self_nonneg (i : ι) (f : X → ℝ) : 0 ≤ weightedNghdInner μ K M i f f :=
  nghdInner_self_nonneg (cellInt := fun r h ↦ ∫ x in K r, h x ∂μ)
    (fun _ _ ↦ measureReal_nonneg) fun _ _ ↦ integral_nonneg fun x ↦ mul_self_nonneg (f x)
end ExplicitM
/-- Unit normalization `weightedNghdInner μ K M i 1 1 = 1` for positive finite cell measures. -/
theorem weightedNghdInner_one_one {μ : Measure X} {K : ι → Set X} {M : ι → Finset ι}
    (hM : IsMergingCover M) (hK_pos : ∀ r, 0 < μ (K r)) (hK_fin : ∀ r, μ (K r) ≠ ⊤) (i : ι) :
    weightedNghdInner μ K M i 1 1 = 1 := by
  have hreal_pos : ∀ r, 0 < μ.real (K r) := fun r ↦ by
    rw [Measure.real_def]; exact ENNReal.toReal_pos (hK_pos r).ne' (hK_fin r)
  exact nghdInner_one_one (cellInt := fun r h ↦ ∫ x in K r, h x ∂μ) hM hreal_pos fun _ _ ↦ by simp
/-- Single-cell overlap-count cancellation reducing `weightedNghdInner` to `normalizedL2Inner`. -/
theorem weightedNghdInner_of_singleton (μ : Measure X) (K : ι → Set X) {M : ι → Finset ι}
    {i : ι} (hMi : M i = {i}) (f g : X → ℝ) :
    weightedNghdInner μ K M i f g = normalizedL2Inner μ (K i) f g := by
  rw [← cellInner_setIntegral_eq_normalizedL2Inner]
  exact nghdInner_of_singleton (fun r h ↦ ∫ x in K r, h x ∂μ) (fun r ↦ μ.real (K r)) hMi f g
end FiniteGrid
end MeasureInnerProducts

section DiscreteInnerProducts
variable {ι X : Type*} {Q : ι → Type*} [∀ r, Fintype (Q r)]
/-- Discrete quadrature linear functional $\sum_q w_{r,q} h(x_{r,q})$ on cell `r`. -/
def discreteCellInt (w : (r : ι) → Q r → ℝ) (pts : (r : ι) → Q r → X) (r : ι) :
    (X → ℝ) →ₗ[ℝ] ℝ where
  toFun h := ∑ q, w r q * h (pts r q)
  map_add' h₁ h₂ := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' a h := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
theorem discreteCellInt_def (w : (r : ι) → Q r → ℝ) (pts : (r : ι) → Q r → X) (r : ι) (h : X → ℝ) :
    discreteCellInt w pts r h = ∑ q, w r q * h (pts r q) := by rfl
@[simp, grind =] theorem discreteCellInt_apply (w : (r : ι) → Q r → ℝ) (pts : (r : ι) → Q r → X)
    (r : ι) (h : X → ℝ) : discreteCellInt w pts r h = ∑ q, w r q * h (pts r q) := by rfl
/-- On cell `i`, `cellInner` with `discreteCellInt` coincides with `discreteNormalizedInner`. -/
theorem cellInner_discreteCellInt_eq_discreteNormalizedInner (vol : ι → ℝ)
    (w : (r : ι) → Q r → ℝ) (pts : (r : ι) → Q r → X) (i : ι) (f g : X → ℝ) :
    cellInner (fun r ↦ discreteCellInt w pts r) vol i f g =
      discreteNormalizedInner (vol i) (w i) (pts i) f g := by
  simp only [cellInner_apply, discreteCellInt_apply, discreteNormalizedInner_apply, mul_assoc]

section FiniteGrid
variable [Fintype ι] [DecidableEq ι]
section ExplicitArgs
variable (M : ι → Finset ι) (vol : ι → ℝ) (w : (r : ι) → Q r → ℝ) (pts : (r : ι) → Q r → X)
/-- Repaired discrete weighted merging-neighborhood inner product without extra `vol r` factor. -/
noncomputable def discreteWeightedNghdInner (i : ι) (f g : X → ℝ) : ℝ :=
  (weightedNghdVol M vol i)⁻¹ *
    ∑ r ∈ M i, (overlapCount M r : ℝ)⁻¹ * ∑ q, w r q * (f (pts r q) * g (pts r q))
theorem discreteWeightedNghdInner_def : discreteWeightedNghdInner M vol w pts =
    fun i f g ↦ (weightedNghdVol M vol i)⁻¹ *
      ∑ r ∈ M i, (overlapCount M r : ℝ)⁻¹ * ∑ q, w r q * (f (pts r q) * g (pts r q)) := by rfl
@[grind =] theorem discreteWeightedNghdInner_apply (i : ι) (f g : X → ℝ) :
    discreteWeightedNghdInner M vol w pts i f g = (weightedNghdVol M vol i)⁻¹ *
      ∑ r ∈ M i, (overlapCount M r : ℝ)⁻¹ * ∑ q, w r q * (f (pts r q) * g (pts r q)) := by rfl
theorem discreteWeightedNghdInner_symm (i : ι) (f g : X → ℝ) :
    discreteWeightedNghdInner M vol w pts i f g = discreteWeightedNghdInner M vol w pts i g f :=
  nghdInner_symm (fun r ↦ discreteCellInt w pts r) M vol i f g
theorem discreteWeightedNghdInner_add_left (i : ι) (f₁ f₂ g : X → ℝ) :
    discreteWeightedNghdInner M vol w pts i (f₁ + f₂) g =
      discreteWeightedNghdInner M vol w pts i f₁ g +
        discreteWeightedNghdInner M vol w pts i f₂ g :=
  nghdInner_add_left (discreteCellInt w pts) M vol i f₁ f₂ g
theorem discreteWeightedNghdInner_add_right (i : ι) (f g₁ g₂ : X → ℝ) :
    discreteWeightedNghdInner M vol w pts i f (g₁ + g₂) =
      discreteWeightedNghdInner M vol w pts i f g₁ +
        discreteWeightedNghdInner M vol w pts i f g₂ :=
  nghdInner_add_right (discreteCellInt w pts) M vol i f g₁ g₂
theorem discreteWeightedNghdInner_smul_left (i : ι) (a : ℝ) (f g : X → ℝ) :
    discreteWeightedNghdInner M vol w pts i (a • f) g =
      a * discreteWeightedNghdInner M vol w pts i f g :=
  nghdInner_smul_left (discreteCellInt w pts) M vol i a f g
theorem discreteWeightedNghdInner_smul_right (i : ι) (a : ℝ) (f g : X → ℝ) :
    discreteWeightedNghdInner M vol w pts i f (a • g) =
      a * discreteWeightedNghdInner M vol w pts i f g :=
  nghdInner_smul_right (discreteCellInt w pts) M vol i a f g
/-- Literal printed discrete neighborhood formula carrying the extra `vol r` factor. -/
noncomputable def literalDiscreteWeightedNghdInner (i : ι) (f g : X → ℝ) : ℝ :=
  (weightedNghdVol M vol i)⁻¹ *
    ∑ r ∈ M i, (vol r / (overlapCount M r : ℝ)) * ∑ q, w r q * (f (pts r q) * g (pts r q))
theorem literalDiscreteWeightedNghdInner_def : literalDiscreteWeightedNghdInner M vol w pts =
    fun i f g ↦ (weightedNghdVol M vol i)⁻¹ * ∑ r ∈ M i, (vol r / (overlapCount M r : ℝ)) *
      ∑ q, w r q * (f (pts r q) * g (pts r q)) := by rfl
@[grind =] theorem literalDiscreteWeightedNghdInner_apply (i : ι) (f g : X → ℝ) :
    literalDiscreteWeightedNghdInner M vol w pts i f g = (weightedNghdVol M vol i)⁻¹ *
      ∑ r ∈ M i, (vol r / (overlapCount M r : ℝ)) *
        ∑ q, w r q * (f (pts r q) * g (pts r q)) := by rfl
end ExplicitArgs
theorem discreteWeightedNghdInner_self_nonneg {M : ι → Finset ι} {vol : ι → ℝ}
    {w : (r : ι) → Q r → ℝ} (pts : (r : ι) → Q r → X) {i : ι}
    (hvol : ∀ r ∈ M i, 0 ≤ vol r) (hw : ∀ r ∈ M i, ∀ q, 0 ≤ w r q) (f : X → ℝ) :
    0 ≤ discreteWeightedNghdInner M vol w pts i f f :=
  nghdInner_self_nonneg (cellInt := fun r ↦ discreteCellInt w pts r) hvol fun r hr ↦
    Finset.sum_nonneg fun q _ ↦ mul_nonneg (hw r hr q) (mul_self_nonneg (f (pts r q)))
/-- Unit normalization `discreteWeightedNghdInner M vol w pts i 1 1 = 1` when weights sum to `vol`.
-/
theorem discreteWeightedNghdInner_one_one {M : ι → Finset ι} {vol : ι → ℝ}
    {w : (r : ι) → Q r → ℝ} (pts : (r : ι) → Q r → X) {i : ι}
    (hM : IsMergingCover M) (hvol : ∀ r, 0 < vol r) (hw_sum : ∀ r ∈ M i, ∑ q, w r q = vol r) :
    discreteWeightedNghdInner M vol w pts i 1 1 = 1 :=
  nghdInner_one_one (cellInt := fun r ↦ discreteCellInt w pts r) hM hvol fun r hr ↦ by
    simpa using hw_sum r hr
/-- Single-cell overlap-count cancellation reducing `discreteWeightedNghdInner` to
`discreteNormalizedInner`. -/
theorem discreteWeightedNghdInner_of_singleton {M : ι → Finset ι} (vol : ι → ℝ)
    (w : (r : ι) → Q r → ℝ) (pts : (r : ι) → Q r → X) {i : ι} (hMi : M i = {i}) (f g : X → ℝ) :
    discreteWeightedNghdInner M vol w pts i f g =
      discreteNormalizedInner (vol i) (w i) (pts i) f g := by
  rw [← cellInner_discreteCellInt_eq_discreteNormalizedInner]
  exact nghdInner_of_singleton (fun r ↦ discreteCellInt w pts r) vol hMi f g
/-- Quadrature consistency between `discreteWeightedNghdInner` and `weightedNghdInner`. -/
theorem discreteWeightedNghdInner_eq_weightedNghdInner [MeasurableSpace X]
    (μ : Measure X) (K : ι → Set X) (M : ι → Finset ι) (vol : ι → ℝ)
    (w : (r : ι) → Q r → ℝ) (pts : (r : ι) → Q r → X) (i : ι) (f g : X → ℝ)
    (hvol : ∀ r ∈ M i, vol r = μ.real (K r))
    (hexact : ∀ r ∈ M i, ∑ q, w r q * (f (pts r q) * g (pts r q)) = ∫ x in K r, f x * g x ∂μ) :
    discreteWeightedNghdInner M vol w pts i f g = weightedNghdInner μ K M i f g := by
  rw [discreteWeightedNghdInner_apply, weightedNghdInner_apply,
    show weightedNghdVol M vol i = weightedNghdVol M (fun r ↦ μ.real (K r)) i from
      Finset.sum_congr rfl fun r hr ↦ by rw [hvol r hr]]
  congr 1; exact Finset.sum_congr rfl fun r hr ↦ by rw [hexact r hr]
end FiniteGrid
end DiscreteInnerProducts

/-- Concrete two-cell cut-cell witness on `Fin 2` (`vol 0 = 1/4 ≠ 1`, `vol 1 = 1`) where
`discreteWeightedNghdInner` gives `⟨1, 1⟩ = 1` while `literalDiscreteWeightedNghdInner` fails it. -/
theorem literal_eq_wL2_disc : ∃ (M : Fin 2 → Finset (Fin 2)) (vol : Fin 2 → ℝ)
    (w pts : Fin 2 → Fin 2 → ℝ), IsMergingCover M ∧ SatisfiesVolumeThreshold M vol 1 1 ∧
      (∀ r, 0 < vol r) ∧ vol 0 ≠ 1 ∧ (∀ r q, 0 < w r q) ∧ (∀ r, ∑ q, w r q = vol r) ∧
      discreteWeightedNghdInner M vol w pts 0 1 1 = 1 ∧
      literalDiscreteWeightedNghdInner M vol w pts 0 1 1 ≠ 1 := by
  let M : Fin 2 → Finset (Fin 2) := ![{0, 1}, {1}]
  let vol : Fin 2 → ℝ := ![1 / 4, 1]
  have hM : IsMergingCover M := by simp [M, Fin.forall_fin_two]
  have hvol : ∀ r, 0 < vol r := fun r ↦ by fin_cases r <;> norm_num [vol]
  have hw : ∀ r, ∑ _q : Fin 2, vol r / 2 = vol r := fun r ↦ by simp; ring
  refine ⟨M, vol, fun r _ ↦ vol r / 2, fun _ q ↦ (q : ℝ), hM,
    by simp only [satisfiesVolumeThreshold_iff, Fin.forall_fin_two, M, vol]; norm_num,
    hvol, by norm_num [vol], fun r _ ↦ half_pos (hvol r), hw,
    discreteWeightedNghdInner_one_one _ hM hvol (fun r _ ↦ hw r), ?_⟩
  have hN0 : overlapCount M 0 = 1 := by decide
  have hN1 : overlapCount M 1 = 2 := by decide
  have h01 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  rw [literalDiscreteWeightedNghdInner_apply, weightedNghdVol_apply]
  simp only [M, Matrix.cons_val_zero, Finset.sum_insert h01, Finset.sum_singleton, hN0, hN1,
    Pi.one_apply, mul_one, hw, vol, Matrix.cons_val_one]; norm_num

/-! ### 3. Modal DG Coarsening, Refining, Linear Maps, Pythagoras Optimality, and Vector Systems -/

section OrthonormalBases
section CellBasis
variable {ι κ X : Type*} [DecidableEq κ]
/-- Cellwise modal basis `φ` is orthonormal with respect to `cellInner cellInt vol`. -/
@[expose] def IsOrthonormalCellBasis (cellInt : ι → (X → ℝ) → ℝ) (vol : ι → ℝ)
    (φ : ι → κ → X → ℝ) : Prop :=
  ∀ i k l, cellInner cellInt vol i (φ i k) (φ i l) = if k = l then 1 else 0
theorem isOrthonormalCellBasis_def (cellInt : ι → (X → ℝ) → ℝ) (vol : ι → ℝ) (φ : ι → κ → X → ℝ) :
    IsOrthonormalCellBasis cellInt vol φ =
      ∀ i k l, cellInner cellInt vol i (φ i k) (φ i l) = if k = l then 1 else 0 := rfl
@[simp, grind =] theorem isOrthonormalCellBasis_iff
    {cellInt : ι → (X → ℝ) → ℝ} {vol : ι → ℝ} {φ : ι → κ → X → ℝ} :
    IsOrthonormalCellBasis cellInt vol φ ↔
      ∀ i k l, cellInner cellInt vol i (φ i k) (φ i l) = if k = l then 1 else 0 := Iff.rfl
theorem IsOrthonormalCellBasis.inner_eq {cellInt : ι → (X → ℝ) → ℝ} {vol : ι → ℝ}
    {φ : ι → κ → X → ℝ} (h : IsOrthonormalCellBasis cellInt vol φ) (i : ι) (k l : κ) :
    cellInner cellInt vol i (φ i k) (φ i l) = if k = l then 1 else 0 := h i k l
theorem IsOrthonormalCellBasis.inner_self {cellInt : ι → (X → ℝ) → ℝ} {vol : ι → ℝ}
    {φ : ι → κ → X → ℝ} (h : IsOrthonormalCellBasis cellInt vol φ) (i : ι) (k : κ) :
    cellInner cellInt vol i (φ i k) (φ i k) = 1 := by simpa using h i k k
/-- Coordinate extraction for an orthonormal cell basis in `cellInner`. -/
theorem cellInner_modalExpansion_basis [Fintype κ] (cellInt : ι → (X → ℝ) →ₗ[ℝ] ℝ) (vol : ι → ℝ)
    {φ : ι → κ → X → ℝ} (hOrtho : IsOrthonormalCellBasis (fun r ↦ cellInt r) vol φ)
    (c : κ → ℝ) (i : ι) (k : κ) :
    cellInner (fun r ↦ cellInt r) vol i (modalExpansion (φ i) c) (φ i k) = c k := by
  have hmul : (fun x ↦ modalExpansion (φ i) c x * φ i k x) =
      ∑ l, c l • fun x ↦ φ i l x * φ i k x := by
    ext x
    simp only [modalExpansion_apply, smul_eq_mul, Finset.sum_mul, Finset.sum_apply, Pi.smul_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [cellInner_apply, hmul, map_sum, Finset.mul_sum, show ∑ l,
      (vol i)⁻¹ * (cellInt i) (c l • fun x ↦ φ i l x * φ i k x) =
      ∑ l, c l * if l = k then 1 else 0 from Finset.sum_congr rfl fun l _ ↦ by
        have hi := hOrtho.inner_eq i l k; rw [cellInner_apply] at hi
        rw [map_smul, smul_eq_mul, mul_left_comm, hi]]; simp
end CellBasis
section NghdBasis
variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
/-- Neighborhood modal basis `φHat` is orthonormal with respect to `nghdInner cellInt M vol`. -/
@[expose] def IsOrthonormalNghdBasis (cellInt : ι → (X → ℝ) → ℝ) (M : ι → Finset ι) (vol : ι → ℝ)
    (φHat : ι → κ → X → ℝ) : Prop :=
  ∀ i k l, nghdInner cellInt M vol i (φHat i k) (φHat i l) = if k = l then 1 else 0
theorem isOrthonormalNghdBasis_def (cellInt : ι → (X → ℝ) → ℝ) (M : ι → Finset ι) (vol : ι → ℝ)
    (φHat : ι → κ → X → ℝ) : IsOrthonormalNghdBasis cellInt M vol φHat =
      ∀ i k l, nghdInner cellInt M vol i (φHat i k) (φHat i l) = if k = l then 1 else 0 := rfl
@[simp, grind =] theorem isOrthonormalNghdBasis_iff
    {cellInt : ι → (X → ℝ) → ℝ} {M : ι → Finset ι} {vol : ι → ℝ} {φHat : ι → κ → X → ℝ} :
    IsOrthonormalNghdBasis cellInt M vol φHat ↔
      ∀ i k l, nghdInner cellInt M vol i (φHat i k) (φHat i l) = if k = l then 1 else 0 := Iff.rfl
theorem IsOrthonormalNghdBasis.inner_eq {cellInt : ι → (X → ℝ) → ℝ} {M : ι → Finset ι}
    {vol : ι → ℝ} {φHat : ι → κ → X → ℝ}
    (h : IsOrthonormalNghdBasis cellInt M vol φHat) (i : ι) (k l : κ) :
    nghdInner cellInt M vol i (φHat i k) (φHat i l) = if k = l then 1 else 0 := h i k l
theorem IsOrthonormalNghdBasis.inner_self {cellInt : ι → (X → ℝ) → ℝ} {M : ι → Finset ι}
    {vol : ι → ℝ} {φHat : ι → κ → X → ℝ}
    (h : IsOrthonormalNghdBasis cellInt M vol φHat) (i : ι) (k : κ) :
    nghdInner cellInt M vol i (φHat i k) (φHat i k) = 1 := by simpa using h i k k
theorem isOrthonormalNghdBasis_singleton_iff
    (cellInt : ι → (X → ℝ) → ℝ) (vol : ι → ℝ) (φ : ι → κ → X → ℝ) :
    IsOrthonormalNghdBasis cellInt (fun i ↦ ({i} : Finset ι)) vol φ ↔
      IsOrthonormalCellBasis cellInt vol φ := by
  simp [nghdInner_of_singleton cellInt vol (rfl : ({_ } : Finset ι) = _)]
/-- A cell-independent basis `ψ` orthonormal on every cell is orthonormal on every merging
neighborhood of a merging cover with positive cell volumes. -/
theorem isOrthonormalNghdBasis_of_const_cell {cellInt : ι → (X → ℝ) → ℝ} {M : ι → Finset ι}
    {vol : ι → ℝ} {ψ : κ → X → ℝ} (hM : IsMergingCover M) (hvol : ∀ r, 0 < vol r)
    (hCell : IsOrthonormalCellBasis cellInt vol (fun _ ↦ ψ)) :
    IsOrthonormalNghdBasis cellInt M vol (fun _ ↦ ψ) := by
  intro i k l
  have hr : ∀ r : ι, cellInt r (fun x ↦ ψ k x * ψ l x) = vol r * if k = l then 1 else 0 :=
    fun r ↦ by
      have hc := hCell.inner_eq r k l; rw [cellInner_apply] at hc
      rw [← hc, ← mul_assoc, mul_inv_cancel₀ (hvol r).ne', one_mul]
  rw [nghdInner_apply]; simp_rw [hr]; split_ifs with hkl
  · rw [show ∑ r ∈ M i, (overlapCount M r : ℝ)⁻¹ * (vol r * 1) = weightedNghdVol M vol i from
      Finset.sum_congr rfl fun _ _ ↦ by ring, inv_mul_cancel₀ (weightedNghdVol_ne_zero hM hvol i)]
  · simp
end NghdBasis
/-- Nontrivial positive witness on `Fin 2`, `Fin 2`, `ℝ` for `IsOrthonormalCellBasis`. -/
theorem isOrthonormalCellBasis_fin2_pos_witness :
    ∃ (cellInt : Fin 2 → (ℝ → ℝ) → ℝ) (vol : Fin 2 → ℝ) (φ : Fin 2 → Fin 2 → ℝ → ℝ),
      (∀ i, 0 < vol i) ∧ IsOrthonormalCellBasis cellInt vol φ := by
  refine ⟨fun _ h ↦ (1 / 2) * h 0 + (1 / 2) * h 1, fun _ ↦ 1,
    fun _ ↦ ![fun _ ↦ 1, fun x ↦ 2 * x - 1], fun _ ↦ zero_lt_one, fun _ k l ↦ ?_⟩
  fin_cases k <;> fin_cases l <;> norm_num [cellInner_apply]
/-- Nontrivial negative witness on `Fin 2`, `Fin 2`, `ℝ` for `IsOrthonormalCellBasis`. -/
theorem isOrthonormalCellBasis_fin2_neg_witness :
    ∃ (cellInt : Fin 2 → (ℝ → ℝ) → ℝ) (vol : Fin 2 → ℝ) (φ : Fin 2 → Fin 2 → ℝ → ℝ),
      (∀ i, 0 < vol i) ∧ ¬ IsOrthonormalCellBasis cellInt vol φ :=
  ⟨fun _ h ↦ (1 / 2) * h 0 + (1 / 2) * h 1, fun _ ↦ 1, fun _ _ _ ↦ 1, fun _ ↦ zero_lt_one,
    fun h ↦ by have h01 := h 0 0 1; norm_num [cellInner_apply] at h01⟩
/-- Nontrivial positive witness on `Fin 2`, `Fin 2`, `ℝ` for `IsOrthonormalNghdBasis`. -/
theorem isOrthonormalNghdBasis_fin2_pos_witness :
    ∃ (cellInt : Fin 2 → (ℝ → ℝ) → ℝ) (M : Fin 2 → Finset (Fin 2))
      (vol : Fin 2 → ℝ) (φHat : Fin 2 → Fin 2 → ℝ → ℝ),
      IsMergingCover M ∧ (∀ i, 0 < vol i) ∧ IsOrthonormalNghdBasis cellInt M vol φHat := by
  let vol : Fin 2 → ℝ := ![1 / 2, 1]
  let cellInt : Fin 2 → (ℝ → ℝ) → ℝ := fun r h ↦ vol r * ((1 / 2) * h 0 + (1 / 2) * h 1)
  have hM : IsMergingCover (![{0, 1}, {1}] : Fin 2 → Finset (Fin 2)) := by simp [Fin.forall_fin_two]
  have hvol : ∀ i, 0 < vol i := fun i ↦ by fin_cases i <;> norm_num [vol]
  refine ⟨cellInt, ![{0, 1}, {1}], vol, fun _ ↦ ![fun _ ↦ 1, fun x ↦ 2 * x - 1], hM, hvol,
    isOrthonormalNghdBasis_of_const_cell hM hvol fun i k l ↦ ?_⟩
  fin_cases i <;> fin_cases k <;> fin_cases l <;> norm_num [cellInner_apply, cellInt, vol]
/-- Nontrivial negative witness on `Fin 2`, `Fin 2`, `ℝ` for `IsOrthonormalNghdBasis`. -/
theorem isOrthonormalNghdBasis_fin2_neg_witness :
    ∃ (cellInt : Fin 2 → (ℝ → ℝ) → ℝ) (M : Fin 2 → Finset (Fin 2))
      (vol : Fin 2 → ℝ) (φHat : Fin 2 → Fin 2 → ℝ → ℝ),
      IsMergingCover M ∧ (∀ i, 0 < vol i) ∧ ¬ IsOrthonormalNghdBasis cellInt M vol φHat :=
  ⟨fun _ h ↦ (1 / 2) * h 0 + (1 / 2) * h 1, fun i ↦ {i}, fun _ ↦ 1, fun _ _ _ ↦ 1,
    isMergingCover_singleton, fun _ ↦ zero_lt_one,
    fun h ↦ by have h01 := h 0 0 1; simp [nghdInner_of_singleton, cellInner_apply] at h01⟩
end OrthonormalBases

section ModalProjections
variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι]
private lemma nghdInner_sum_left (cellInt : ι → (X → ℝ) →ₗ[ℝ] ℝ) (M : ι → Finset ι) (vol : ι → ℝ)
    (i : ι) (s : Finset κ) (F : κ → X → ℝ) (g : X → ℝ) :
    nghdInner (fun r ↦ cellInt r) M vol i (fun x ↦ ∑ l ∈ s, F l x) g =
      ∑ l ∈ s, nghdInner (fun r ↦ cellInt r) M vol i (F l) g := by
  have hmul : (fun x ↦ (∑ l ∈ s, F l x) * g x) = ∑ l ∈ s, fun x ↦ F l x * g x := by
    ext x; simp [Finset.sum_mul]
  simp only [nghdInner_apply, hmul, map_sum, Finset.mul_sum]; exact Finset.sum_comm
/-- Coordinate extraction for an orthonormal neighborhood basis in `nghdInner`. -/
theorem nghdInner_modalExpansion_basis [Fintype κ] [DecidableEq κ]
    (cellInt : ι → (X → ℝ) →ₗ[ℝ] ℝ) (M : ι → Finset ι) (vol : ι → ℝ) {φHat : ι → κ → X → ℝ}
    (hOrtho : IsOrthonormalNghdBasis (fun r ↦ cellInt r) M vol φHat)
    (a : κ → ℝ) (i : ι) (k : κ) :
    nghdInner (fun r ↦ cellInt r) M vol i (modalExpansion (φHat i) a) (φHat i k) = a k := by
  rw [show modalExpansion (φHat i) a = fun x ↦ ∑ l, (a l • φHat i l) x by
      ext x; simp [modalExpansion_apply, mul_comm],
    nghdInner_sum_left]
  have hterm : ∀ l : κ, nghdInner (fun r ↦ cellInt r) M vol i (a l • φHat i l) (φHat i k) =
      a l * if l = k then 1 else 0 := fun l ↦ by rw [nghdInner_smul_left, hOrtho.inner_eq]
  rw [Finset.sum_congr rfl fun l _ ↦ hterm l]; simp
/-- Parseval identity on merging neighborhood `i` for an orthonormal neighborhood basis `φHat`. -/
theorem nghdInner_modalExpansion_self [Fintype κ] [DecidableEq κ]
    (cellInt : ι → (X → ℝ) →ₗ[ℝ] ℝ) (M : ι → Finset ι) (vol : ι → ℝ) {φHat : ι → κ → X → ℝ}
    (hOrtho : IsOrthonormalNghdBasis (fun r ↦ cellInt r) M vol φHat) (a b : κ → ℝ) (i : ι) :
    nghdInner (fun r ↦ cellInt r) M vol i
        (modalExpansion (φHat i) a) (modalExpansion (φHat i) b) =
      ∑ k, a k * b k := by
  rw [nghdInner_symm, show modalExpansion (φHat i) b = fun x ↦ ∑ k, (b k • φHat i k) x by
      ext x; simp [modalExpansion_apply, mul_comm],
    nghdInner_sum_left]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [nghdInner_smul_left, nghdInner_symm, nghdInner_modalExpansion_basis cellInt M vol hOrtho,
      mul_comm]
section CoarsenRefineDefs
variable (cellInt : ι → (X → ℝ) → ℝ) (M : ι → Finset ι) (vol : ι → ℝ)
/-- State-redistribution coarsening projection coefficient onto neighborhood basis `φHat i k`. -/
noncomputable def srdCoarsenCoeff (φHat : ι → κ → X → ℝ) (uHat : ι → X → ℝ) (i : ι) (k : κ) : ℝ :=
  (weightedNghdVol M vol i)⁻¹ *
    ∑ r ∈ M i, (overlapCount M r : ℝ)⁻¹ * cellInt r (fun x ↦ uHat r x * φHat i k x)
theorem srdCoarsenCoeff_def (φHat : ι → κ → X → ℝ) (uHat : ι → X → ℝ) :
    srdCoarsenCoeff cellInt M vol φHat uHat = fun i k ↦ (weightedNghdVol M vol i)⁻¹ *
      ∑ r ∈ M i, (overlapCount M r : ℝ)⁻¹ * cellInt r (fun x ↦ uHat r x * φHat i k x) := by rfl
@[grind =] theorem srdCoarsenCoeff_apply (φHat : ι → κ → X → ℝ) (uHat : ι → X → ℝ)
    (i : ι) (k : κ) : srdCoarsenCoeff cellInt M vol φHat uHat i k = (weightedNghdVol M vol i)⁻¹ *
      ∑ r ∈ M i, (overlapCount M r : ℝ)⁻¹ * cellInt r (fun x ↦ uHat r x * φHat i k x) := by rfl
theorem srdCoarsenCoeff_const_cell (φHat : ι → κ → X → ℝ) (g : X → ℝ) (i : ι) (k : κ) :
    srdCoarsenCoeff cellInt M vol φHat (fun _ ↦ g) i k =
      nghdInner cellInt M vol i g (φHat i k) := by rfl
/-- State-redistribution refining projection coefficient recombining `qPoly` onto cell `i`. -/
noncomputable def srdRefineCoeff (φ : ι → κ → X → ℝ) (qPoly : ι → X → ℝ) (i : ι) (k : κ) : ℝ :=
  (vol i)⁻¹ *
    ∑ j ∈ overlapSet M i, (overlapCount M i : ℝ)⁻¹ * cellInt i (fun x ↦ qPoly j x * φ i k x)
theorem srdRefineCoeff_def (φ : ι → κ → X → ℝ) (qPoly : ι → X → ℝ) :
    srdRefineCoeff cellInt M vol φ qPoly = fun i k ↦ (vol i)⁻¹ * ∑ j ∈ overlapSet M i,
      (overlapCount M i : ℝ)⁻¹ * cellInt i (fun x ↦ qPoly j x * φ i k x) := by rfl
@[grind =] theorem srdRefineCoeff_apply (φ : ι → κ → X → ℝ) (qPoly : ι → X → ℝ) (i : ι) (k : κ) :
    srdRefineCoeff cellInt M vol φ qPoly i k = (vol i)⁻¹ * ∑ j ∈ overlapSet M i,
      (overlapCount M i : ℝ)⁻¹ * cellInt i (fun x ↦ qPoly j x * φ i k x) := by rfl
theorem srdRefineCoeff_eq_sum_cellInner (φ : ι → κ → X → ℝ) (qPoly : ι → X → ℝ) (i : ι) (k : κ) :
    srdRefineCoeff cellInt M vol φ qPoly i k = (overlapCount M i : ℝ)⁻¹ *
      ∑ j ∈ overlapSet M i, cellInner cellInt vol i (qPoly j) (φ i k) := by
  rw [srdRefineCoeff_apply, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [cellInner_apply, mul_left_comm]
/-- Weighted neighborhood squared error of `P : X → ℝ` against piecewise `uHat : ι → X → ℝ`. -/
noncomputable def srdNghdErrSq (i : ι) (uHat : ι → X → ℝ) (P : X → ℝ) : ℝ :=
  (weightedNghdVol M vol i)⁻¹ *
    ∑ r ∈ M i, (overlapCount M r : ℝ)⁻¹ * cellInt r (fun x ↦ (P x - uHat r x) ^ 2)
theorem srdNghdErrSq_def : srdNghdErrSq cellInt M vol = fun i uHat P ↦
    (weightedNghdVol M vol i)⁻¹ *
      ∑ r ∈ M i, (overlapCount M r : ℝ)⁻¹ * cellInt r (fun x ↦ (P x - uHat r x) ^ 2) := by rfl
@[grind =] theorem srdNghdErrSq_apply (i : ι) (uHat : ι → X → ℝ) (P : X → ℝ) :
    srdNghdErrSq cellInt M vol i uHat P = (weightedNghdVol M vol i)⁻¹ *
      ∑ r ∈ M i, (overlapCount M r : ℝ)⁻¹ * cellInt r (fun x ↦ (P x - uHat r x) ^ 2) := by rfl
end CoarsenRefineDefs
/-- On `M i = {i}`, `srdCoarsenCoeff` reduces to `cellInner` by overlap-count cancellation. -/
theorem srdCoarsenCoeff_of_singleton (cellInt : ι → (X → ℝ) → ℝ) {M : ι → Finset ι} (vol : ι → ℝ)
    (φHat : ι → κ → X → ℝ) (uHat : ι → X → ℝ) {i : ι} (hMi : M i = {i}) (k : κ) :
    srdCoarsenCoeff cellInt M vol φHat uHat i k = cellInner cellInt vol i (uHat i) (φHat i k) := by
  rw [show srdCoarsenCoeff cellInt M vol φHat uHat i k =
      nghdInner cellInt M vol i (uHat i) (φHat i k) by
    simp [srdCoarsenCoeff_apply, nghdInner_apply, hMi], nghdInner_of_singleton cellInt vol hMi]
/-- Under `IsMergingCover M`, constant neighborhood functions reduce `srdRefineCoeff` to
`cellInner`. -/
theorem srdRefineCoeff_const_nghd (cellInt : ι → (X → ℝ) → ℝ) {M : ι → Finset ι}
    (hM : IsMergingCover M) (vol : ι → ℝ) (φ : ι → κ → X → ℝ) {qPoly : ι → X → ℝ} {P : X → ℝ}
    {i : ι} (hq : ∀ j ∈ overlapSet M i, qPoly j = P) (k : κ) :
    srdRefineCoeff cellInt M vol φ qPoly i k = cellInner cellInt vol i P (φ i k) := by
  rw [srdRefineCoeff_eq_sum_cellInner, show ∑ j ∈ overlapSet M i,
      cellInner cellInt vol i (qPoly j) (φ i k) =
      ∑ _j ∈ overlapSet M i, cellInner cellInt vol i P (φ i k) from
    Finset.sum_congr rfl fun j hj ↦ by rw [hq j hj], sum_overlapSet_const, ← mul_assoc,
    inv_mul_cancel₀ (overlapCount_cast_ne_zero hM i), one_mul]
section FiniteModes
variable [Fintype κ]
section PolyAndStep
variable (cellInt : ι → (X → ℝ) → ℝ) (M : ι → Finset ι) (vol : ι → ℝ)
/-- Reconstructed neighborhood polynomial $\hat{Q}_i(x) = \sum_k \hat\varphi_{i,k}(x) \hat{q}_{i,k}$
associated with `srdCoarsenCoeff`. -/
noncomputable def srdNghdPoly (φHat : ι → κ → X → ℝ) (uHat : ι → X → ℝ) (i : ι) (x : X) : ℝ :=
  modalExpansion (φHat i) (srdCoarsenCoeff cellInt M vol φHat uHat i) x
theorem srdNghdPoly_def (φHat : ι → κ → X → ℝ) (uHat : ι → X → ℝ) :
    srdNghdPoly cellInt M vol φHat uHat =
      fun i x ↦ modalExpansion (φHat i) (srdCoarsenCoeff cellInt M vol φHat uHat i) x := by rfl
@[simp, grind =] theorem srdNghdPoly_apply (φHat : ι → κ → X → ℝ) (uHat : ι → X → ℝ)
    (i : ι) (x : X) : srdNghdPoly cellInt M vol φHat uHat i x =
      modalExpansion (φHat i) (srdCoarsenCoeff cellInt M vol φHat uHat i) x := by rfl
theorem srdNghdPoly_eq_modalExpansion (φHat : ι → κ → X → ℝ) (uHat : ι → X → ℝ) (i : ι) :
    srdNghdPoly cellInt M vol φHat uHat i =
      modalExpansion (φHat i) (srdCoarsenCoeff cellInt M vol φHat uHat i) := by rfl
/-- Combined state-redistribution postprocessing step on base-grid modal coefficients `cHat`. -/
noncomputable def srdStepCoeff (φ φHat : ι → κ → X → ℝ) (cHat : ι → κ → ℝ) (i : ι) (k : κ) : ℝ :=
  srdRefineCoeff cellInt M vol φ
    (srdNghdPoly cellInt M vol φHat (fun r ↦ modalExpansion (φ r) (cHat r))) i k
theorem srdStepCoeff_def (φ φHat : ι → κ → X → ℝ) (cHat : ι → κ → ℝ) :
    srdStepCoeff cellInt M vol φ φHat cHat = srdRefineCoeff cellInt M vol φ
      (srdNghdPoly cellInt M vol φHat (fun r ↦ modalExpansion (φ r) (cHat r))) := by rfl
@[grind =] theorem srdStepCoeff_apply (φ φHat : ι → κ → X → ℝ) (cHat : ι → κ → ℝ) (i : ι) (k : κ) :
    srdStepCoeff cellInt M vol φ φHat cHat i k = srdRefineCoeff cellInt M vol φ
      (srdNghdPoly cellInt M vol φHat (fun r ↦ modalExpansion (φ r) (cHat r))) i k := by rfl
end PolyAndStep
/-- Single-cell coarsening identity recovering `cHat i k` when `M i = {i}` and `φHat i = φ i`. -/
theorem srdCoarsenCoeff_modalExpansion_of_singleton [DecidableEq κ]
    (cellInt : ι → (X → ℝ) →ₗ[ℝ] ℝ) {M : ι → Finset ι} (vol : ι → ℝ)
    {φ φHat : ι → κ → X → ℝ} (hOrtho : IsOrthonormalCellBasis (fun r ↦ cellInt r) vol φ)
    (cHat : ι → κ → ℝ) {i : ι} (hMi : M i = {i}) (hφ : φHat i = φ i) (k : κ) :
    srdCoarsenCoeff (fun r ↦ cellInt r) M vol φHat
        (fun r ↦ modalExpansion (φ r) (cHat r)) i k = cHat i k := by
  rw [srdCoarsenCoeff_of_singleton _ vol φHat _ hMi, hφ,
    cellInner_modalExpansion_basis cellInt vol hOrtho]
/-- Single-cell neighborhood polynomial identity recovering `modalExpansion (φ i) (cHat i)` on
`M i = {i}`. -/
theorem srdNghdPoly_modalExpansion_of_singleton [DecidableEq κ]
    (cellInt : ι → (X → ℝ) →ₗ[ℝ] ℝ) {M : ι → Finset ι} (vol : ι → ℝ)
    {φ φHat : ι → κ → X → ℝ} (hOrtho : IsOrthonormalCellBasis (fun r ↦ cellInt r) vol φ)
    (cHat : ι → κ → ℝ) {i : ι} (hMi : M i = {i}) (hφ : φHat i = φ i) :
    srdNghdPoly (fun r ↦ cellInt r) M vol φHat (fun r ↦ modalExpansion (φ r) (cHat r)) i =
      modalExpansion (φ i) (cHat i) := by
  ext x; rw [srdNghdPoly_apply, modalExpansion_apply, modalExpansion_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [srdCoarsenCoeff_modalExpansion_of_singleton cellInt vol hOrtho cHat hMi hφ, hφ]
section BundledLinearMaps
variable (cellInt : ι → (X → ℝ) →ₗ[ℝ] ℝ) (M : ι → Finset ι) (vol : ι → ℝ) (φ φHat : ι → κ → X → ℝ)
/-- Bundled `ℝ`-linear coarsening operator mapping `cHat` to `srdCoarsenCoeff`. -/
noncomputable def srdCoarsenLinearMap : (ι → κ → ℝ) →ₗ[ℝ] (ι → κ → ℝ) where
  toFun cHat := srdCoarsenCoeff (fun r ↦ cellInt r) M vol φHat
    (fun r ↦ modalExpansion (φ r) (cHat r))
  map_add' c₁ c₂ := by
    ext i k
    simp [srdCoarsenCoeff_apply, Pi.add_apply, modalExpansion_add, add_mul,
      linear_map_add_fun, mul_add, Finset.sum_add_distrib]
  map_smul' a c := by
    ext i k
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, srdCoarsenCoeff_apply,
      modalExpansion_smul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by simp only [mul_assoc, linear_map_smul_fun]; ring
theorem srdCoarsenLinearMap_def (cHat : ι → κ → ℝ) :
    srdCoarsenLinearMap cellInt M vol φ φHat cHat =
      srdCoarsenCoeff (fun r ↦ cellInt r) M vol φHat
        (fun r ↦ modalExpansion (φ r) (cHat r)) := by rfl
@[simp, grind =] theorem srdCoarsenLinearMap_apply (cHat : ι → κ → ℝ) :
    srdCoarsenLinearMap cellInt M vol φ φHat cHat =
      srdCoarsenCoeff (fun r ↦ cellInt r) M vol φHat
        (fun r ↦ modalExpansion (φ r) (cHat r)) := by rfl
/-- Bundled `ℝ`-linear refining operator mapping `qHat` to `srdRefineCoeff`. -/
noncomputable def srdRefineLinearMap : (ι → κ → ℝ) →ₗ[ℝ] (ι → κ → ℝ) where
  toFun qHat := srdRefineCoeff (fun r ↦ cellInt r) M vol φ
    (fun j ↦ modalExpansion (φHat j) (qHat j))
  map_add' q₁ q₂ := by
    ext i k
    simp [srdRefineCoeff_apply, Pi.add_apply, modalExpansion_add, add_mul,
      linear_map_add_fun, mul_add, Finset.sum_add_distrib]
  map_smul' a q := by
    ext i k
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, srdRefineCoeff_apply,
      modalExpansion_smul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [mul_assoc, linear_map_smul_fun]; ring
theorem srdRefineLinearMap_def (qHat : ι → κ → ℝ) :
    srdRefineLinearMap cellInt M vol φ φHat qHat =
      srdRefineCoeff (fun r ↦ cellInt r) M vol φ
        (fun j ↦ modalExpansion (φHat j) (qHat j)) := by rfl
@[simp, grind =] theorem srdRefineLinearMap_apply (qHat : ι → κ → ℝ) :
    srdRefineLinearMap cellInt M vol φ φHat qHat =
      srdRefineCoeff (fun r ↦ cellInt r) M vol φ
        (fun j ↦ modalExpansion (φHat j) (qHat j)) := by rfl
/-- Bundled `ℝ`-linear endomorphism for one full state-redistribution step. -/
noncomputable def srdStepLinearMap : (ι → κ → ℝ) →ₗ[ℝ] (ι → κ → ℝ) :=
  (srdRefineLinearMap cellInt M vol φ φHat).comp (srdCoarsenLinearMap cellInt M vol φ φHat)
theorem srdStepLinearMap_def : srdStepLinearMap cellInt M vol φ φHat =
    (srdRefineLinearMap cellInt M vol φ φHat).comp
      (srdCoarsenLinearMap cellInt M vol φ φHat) := by rfl
@[simp, grind =] theorem srdStepLinearMap_apply (cHat : ι → κ → ℝ) :
    srdStepLinearMap cellInt M vol φ φHat cHat =
      srdStepCoeff (fun r ↦ cellInt r) M vol φ φHat cHat := by rfl
end BundledLinearMaps
end FiniteModes

/-- Weighted Pythagoras identity decomposing `srdNghdErrSq` of any neighborhood expansion
`modalExpansion (φHat i) a` into `srdNghdErrSq` of `srdNghdPoly` plus `∑ k, (a k - q_{i,k}) ^ 2`. -/
theorem srdNghdErrSq_pythagoras [Fintype κ] [DecidableEq κ]
    (cellInt : ι → (X → ℝ) →ₗ[ℝ] ℝ) (M : ι → Finset ι) (vol : ι → ℝ) {φHat : ι → κ → X → ℝ}
    (hOrtho : IsOrthonormalNghdBasis (fun r ↦ cellInt r) M vol φHat)
    (uHat : ι → X → ℝ) (i : ι) (a : κ → ℝ) :
    srdNghdErrSq (fun r ↦ cellInt r) M vol i uHat (modalExpansion (φHat i) a) =
      srdNghdErrSq (fun r ↦ cellInt r) M vol i uHat
        (srdNghdPoly (fun r ↦ cellInt r) M vol φHat uHat i) +
          ∑ k, (a k - srdCoarsenCoeff (fun r ↦ cellInt r) M vol φHat uHat i k) ^ 2 := by
  let qCoeff : κ → ℝ := srdCoarsenCoeff (fun r ↦ cellInt r) M vol φHat uHat i
  let dCoeff : κ → ℝ := fun k ↦ a k - qCoeff k
  let Q : X → ℝ := modalExpansion (φHat i) qCoeff
  let D : X → ℝ := modalExpansion (φHat i) dCoeff
  have hP : modalExpansion (φHat i) a = fun x ↦ Q x + D x := by
    ext x; simp only [Q, D, modalExpansion_apply, smul_eq_mul, dCoeff, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hQD := nghdInner_modalExpansion_self cellInt M vol hOrtho qCoeff dCoeff i
  have huD : (weightedNghdVol M vol i)⁻¹ *
      ∑ r ∈ M i, (overlapCount M r : ℝ)⁻¹ * (cellInt r) (fun x ↦ uHat r x * D x) =
      ∑ k, qCoeff k * dCoeff k := by
    have hr : ∀ r : ι, (overlapCount M r : ℝ)⁻¹ * (cellInt r) (fun x ↦ uHat r x * D x) =
        ∑ k, dCoeff k * ((overlapCount M r : ℝ)⁻¹ *
          (cellInt r) (fun x ↦ uHat r x * φHat i k x)) := fun r ↦ by
      have hmul : (fun x ↦ uHat r x * D x) = ∑ k, dCoeff k • fun x ↦ uHat r x * φHat i k x := by
        ext x
        simp only [D, modalExpansion_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_apply,
          Pi.smul_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hmul, map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul]; ring
    simp_rw [hr]; rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [← Finset.mul_sum, ← mul_left_comm, ← srdCoarsenCoeff_apply, mul_comm]
  have hDD : nghdInner (fun r ↦ cellInt r) M vol i D D = ∑ k, (dCoeff k) ^ 2 := by
    simpa only [sq] using nghdInner_modalExpansion_self cellInt M vol hOrtho dCoeff dCoeff i
  have hcell : ∀ r : ι, (overlapCount M r : ℝ)⁻¹ *
        (cellInt r) (fun x ↦ ((Q x + D x) - uHat r x) ^ 2) =
      (overlapCount M r : ℝ)⁻¹ * (cellInt r) (fun x ↦ (Q x - uHat r x) ^ 2) +
      2 * ((overlapCount M r : ℝ)⁻¹ * (cellInt r) (fun x ↦ Q x * D x) -
        (overlapCount M r : ℝ)⁻¹ * (cellInt r) (fun x ↦ uHat r x * D x)) +
      (overlapCount M r : ℝ)⁻¹ * (cellInt r) (fun x ↦ D x * D x) := fun r ↦ by
    rw [show (fun x ↦ ((Q x + D x) - uHat r x) ^ 2) = (fun x ↦ (Q x - uHat r x) ^ 2) +
      ((2 : ℝ) • (fun x ↦ Q x * D x) - (2 : ℝ) • (fun x ↦ uHat r x * D x)) +
      (fun x ↦ D x * D x) by ext x; simp [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; ring,
      map_add, map_add, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  rw [hP, srdNghdErrSq_apply]; simp_rw [hcell]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    mul_add, mul_add, ← mul_left_comm, mul_sub, ← nghdInner_apply, hQD, huD, sub_self, mul_zero,
    add_zero]
  exact congrArg₂ (· + ·) rfl hDD
/-- Best-$L^2$ projection optimality of `srdNghdPoly` in an orthonormal neighborhood basis. -/
theorem srdNghdPoly_best_approx [Fintype κ] [DecidableEq κ]
    (cellInt : ι → (X → ℝ) →ₗ[ℝ] ℝ) (M : ι → Finset ι) (vol : ι → ℝ) {φHat : ι → κ → X → ℝ}
    (hOrtho : IsOrthonormalNghdBasis (fun r ↦ cellInt r) M vol φHat)
    (uHat : ι → X → ℝ) (i : ι) (a : κ → ℝ) :
    srdNghdErrSq (fun r ↦ cellInt r) M vol i uHat
        (srdNghdPoly (fun r ↦ cellInt r) M vol φHat uHat i) ≤
      srdNghdErrSq (fun r ↦ cellInt r) M vol i uHat (modalExpansion (φHat i) a) := by
  rw [srdNghdErrSq_pythagoras cellInt M vol hOrtho uHat i a]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
/-- Equality in `srdNghdPoly_best_approx` holds iff `∀ k, a k = srdCoarsenCoeff ... i k`. -/
theorem srdNghdErrSq_eq_iff [Fintype κ] [DecidableEq κ]
    (cellInt : ι → (X → ℝ) →ₗ[ℝ] ℝ) (M : ι → Finset ι) (vol : ι → ℝ) {φHat : ι → κ → X → ℝ}
    (hOrtho : IsOrthonormalNghdBasis (fun r ↦ cellInt r) M vol φHat)
    (uHat : ι → X → ℝ) (i : ι) (a : κ → ℝ) :
    srdNghdErrSq (fun r ↦ cellInt r) M vol i uHat (modalExpansion (φHat i) a) =
        srdNghdErrSq (fun r ↦ cellInt r) M vol i uHat
          (srdNghdPoly (fun r ↦ cellInt r) M vol φHat uHat i) ↔
      ∀ k, a k = srdCoarsenCoeff (fun r ↦ cellInt r) M vol φHat uHat i k := by
  rw [srdNghdErrSq_pythagoras cellInt M vol hOrtho uHat i a, add_eq_left,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]; simp [sub_eq_zero]

private lemma integrableOn_finset_sum [MeasurableSpace X] {α : Type*}
    {μ : Measure X} {s : Set X} (t : Finset α) {f : α → X → ℝ}
    (hf : ∀ k ∈ t, IntegrableOn (f k) s μ) :
    IntegrableOn (fun x ↦ ∑ k ∈ t, f k x) s μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hfun : (fun x ↦ ∑ k ∈ insert a t, f k x) =
        fun x ↦ f a x + ∑ k ∈ t, f k x := funext fun x ↦ Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma setIntegral_finset_sum [MeasurableSpace X] {α : Type*}
    {μ : Measure X} {s : Set X} (t : Finset α) {f : α → X → ℝ}
    (hf : ∀ k ∈ t, IntegrableOn (f k) s μ) :
    ∫ x in s, (∑ k ∈ t, f k x) ∂μ = ∑ k ∈ t, ∫ x in s, f k x ∂μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hfun : (fun x ↦ ∑ k ∈ insert a t, f k x) =
        fun x ↦ f a x + ∑ k ∈ t, f k x := funext fun x ↦ Finset.sum_insert ha
    rw [hfun, integral_add (hf a (Finset.mem_insert_self a t))
      (integrableOn_finset_sum t fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)),
      Finset.sum_insert ha, ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)]

private lemma integrableOn_mul_modalExpansion [MeasurableSpace X] [Fintype κ]
    {μ : Measure X} {s : Set X} {g : X → ℝ} {ψ : κ → X → ℝ}
    (hgψ : ∀ k, IntegrableOn (fun x ↦ g x * ψ k x) s μ) (b : κ → ℝ) :
    IntegrableOn (fun x ↦ g x * modalExpansion ψ b x) s μ := by
  have hfun : (fun x ↦ g x * modalExpansion ψ b x) =
      fun x ↦ ∑ k, b k * (g x * ψ k x) := by
    ext x; simp only [modalExpansion_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfun]
  exact integrableOn_finset_sum Finset.univ fun k _ ↦ (hgψ k).const_mul (b k)

private lemma setIntegral_mul_modalExpansion [MeasurableSpace X] [Fintype κ]
    {μ : Measure X} {s : Set X} {g : X → ℝ} {ψ : κ → X → ℝ}
    (hgψ : ∀ k, IntegrableOn (fun x ↦ g x * ψ k x) s μ) (b : κ → ℝ) :
    ∫ x in s, g x * modalExpansion ψ b x ∂μ =
      ∑ k, b k * ∫ x in s, g x * ψ k x ∂μ := by
  have hfun : (fun x ↦ g x * modalExpansion ψ b x) =
      fun x ↦ ∑ k, b k * (g x * ψ k x) := by
    ext x; simp only [modalExpansion_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfun, setIntegral_finset_sum Finset.univ fun k _ ↦ (hgψ k).const_mul (b k)]
  exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul (b k) (fun x ↦ g x * ψ k x)

private lemma integrableOn_modalExpansion_mul_modalExpansion [MeasurableSpace X] [Fintype κ]
    {μ : Measure X} {s : Set X} {ψ : κ → X → ℝ}
    (hψψ : ∀ k l, IntegrableOn (fun x ↦ ψ k x * ψ l x) s μ) (b c : κ → ℝ) :
    IntegrableOn (fun x ↦ modalExpansion ψ b x * modalExpansion ψ c x) s μ := by
  refine integrableOn_mul_modalExpansion (fun l ↦ ?_) c
  have hcomm : (fun x ↦ modalExpansion ψ b x * ψ l x) =
      fun x ↦ ψ l x * modalExpansion ψ b x := funext fun x ↦ mul_comm _ _
  rw [hcomm]
  exact integrableOn_mul_modalExpansion (fun k ↦ by
    simpa only [mul_comm] using hψψ k l) b

private lemma nghdInner_modalExpansion_self_measure [MeasurableSpace X] [Fintype κ] [DecidableEq κ]
    (μ : Measure X) (K : ι → Set X) (M : ι → Finset ι) {φHat : ι → κ → X → ℝ}
    (hOrtho : IsOrthonormalNghdBasis (fun r h ↦ ∫ x in K r, h x ∂μ) M
      (fun r ↦ μ.real (K r)) φHat)
    {i : ι} (hφφ : ∀ r ∈ M i, ∀ k l, IntegrableOn (fun x ↦ φHat i k x * φHat i l x) (K r) μ)
    (b c : κ → ℝ) :
    nghdInner (fun r h ↦ ∫ x in K r, h x ∂μ) M (fun r ↦ μ.real (K r)) i
        (modalExpansion (φHat i) b) (modalExpansion (φHat i) c) =
      ∑ k, b k * c k := by
  have hbasis : ∀ l : κ,
      nghdInner (fun r h ↦ ∫ x in K r, h x ∂μ) M (fun r ↦ μ.real (K r)) i
        (modalExpansion (φHat i) b) (φHat i l) = b l := by
    intro l
    rw [nghdInner_apply]
    have hsum : ∑ r ∈ M i, (overlapCount M r : ℝ)⁻¹ *
          ∫ x in K r, modalExpansion (φHat i) b x * φHat i l x ∂μ =
        ∑ k, b k * ∑ r ∈ M i, (overlapCount M r : ℝ)⁻¹ *
          ∫ x in K r, φHat i k x * φHat i l x ∂μ := by
      have hterm : ∀ r ∈ M i, (overlapCount M r : ℝ)⁻¹ *
            ∫ x in K r, modalExpansion (φHat i) b x * φHat i l x ∂μ =
          ∑ k, b k * ((overlapCount M r : ℝ)⁻¹ *
            ∫ x in K r, φHat i k x * φHat i l x ∂μ) := fun r hr ↦ by
        have hcomm : (fun x ↦ modalExpansion (φHat i) b x * φHat i l x) =
            fun x ↦ φHat i l x * modalExpansion (φHat i) b x := funext fun x ↦ mul_comm _ _
        rw [hcomm, setIntegral_mul_modalExpansion
          (fun k ↦ by simpa only [mul_comm] using hφφ r hr k l), Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by
          have hmul : (fun x ↦ φHat i l x * φHat i k x) =
              fun x ↦ φHat i k x * φHat i l x := funext fun x ↦ mul_comm _ _
          rw [hmul]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hsum, Finset.mul_sum]
    have hinner : ∑ k, (weightedNghdVol M (fun r ↦ μ.real (K r)) i)⁻¹ *
          (b k * ∑ r ∈ M i, (overlapCount M r : ℝ)⁻¹ *
            ∫ x in K r, φHat i k x * φHat i l x ∂μ) =
        ∑ k, b k * if k = l then 1 else 0 := Finset.sum_congr rfl fun k _ ↦ by
      rw [mul_left_comm, ← nghdInner_apply, hOrtho.inner_eq]
    rw [hinner]; simp
  rw [nghdInner_apply]
  have hsum : ∑ r ∈ M i, (overlapCount M r : ℝ)⁻¹ *
        ∫ x in K r, modalExpansion (φHat i) b x * modalExpansion (φHat i) c x ∂μ =
      ∑ k, c k * ∑ r ∈ M i, (overlapCount M r : ℝ)⁻¹ *
        ∫ x in K r, modalExpansion (φHat i) b x * φHat i k x ∂μ := by
    have hterm : ∀ r ∈ M i, (overlapCount M r : ℝ)⁻¹ *
          ∫ x in K r, modalExpansion (φHat i) b x * modalExpansion (φHat i) c x ∂μ =
        ∑ k, c k * ((overlapCount M r : ℝ)⁻¹ *
          ∫ x in K r, modalExpansion (φHat i) b x * φHat i k x ∂μ) := fun r hr ↦ by
      have hgψ : ∀ k, IntegrableOn (fun x ↦ modalExpansion (φHat i) b x * φHat i k x) (K r) μ :=
        fun k ↦ by
          have hcomm : (fun x ↦ modalExpansion (φHat i) b x * φHat i k x) =
              fun x ↦ φHat i k x * modalExpansion (φHat i) b x := funext fun x ↦ mul_comm _ _
          rw [hcomm]
          exact integrableOn_mul_modalExpansion (fun l ↦ by
            simpa only [mul_comm] using hφφ r hr l k) b
      rw [setIntegral_mul_modalExpansion hgψ c, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hsum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [mul_left_comm, ← nghdInner_apply, hbasis k, mul_comm]

/-- Continuous Bochner-integral weighted Pythagoras identity decomposing `srdNghdErrSq` of any
neighborhood modal expansion into `srdNghdErrSq` of `srdNghdPoly` plus the squared coefficient
error `∑ k, (a k - q_{i,k}) ^ 2`. -/
theorem srdNghdErrSq_pythagoras_measure [MeasurableSpace X] [Fintype κ] [DecidableEq κ]
    (μ : Measure X) (K : ι → Set X) (M : ι → Finset ι) {φHat : ι → κ → X → ℝ}
    (hOrtho : IsOrthonormalNghdBasis (fun r h ↦ ∫ x in K r, h x ∂μ) M
      (fun r ↦ μ.real (K r)) φHat)
    (uHat : ι → X → ℝ) (i : ι) (a : κ → ℝ)
    (hu2 : ∀ r ∈ M i, IntegrableOn (fun x ↦ uHat r x ^ 2) (K r) μ)
    (huφ : ∀ r ∈ M i, ∀ k, IntegrableOn (fun x ↦ uHat r x * φHat i k x) (K r) μ)
    (hφφ : ∀ r ∈ M i, ∀ k l, IntegrableOn (fun x ↦ φHat i k x * φHat i l x) (K r) μ) :
    srdNghdErrSq (fun r h ↦ ∫ x in K r, h x ∂μ) M (fun r ↦ μ.real (K r)) i uHat
        (modalExpansion (φHat i) a) =
      srdNghdErrSq (fun r h ↦ ∫ x in K r, h x ∂μ) M (fun r ↦ μ.real (K r)) i uHat
        (srdNghdPoly (fun r h ↦ ∫ x in K r, h x ∂μ) M (fun r ↦ μ.real (K r)) φHat uHat i) +
          ∑ k, (a k - srdCoarsenCoeff (fun r h ↦ ∫ x in K r, h x ∂μ) M
            (fun r ↦ μ.real (K r)) φHat uHat i k) ^ 2 := by
  let cellInt : ι → (X → ℝ) → ℝ := fun r h ↦ ∫ x in K r, h x ∂μ
  let vol : ι → ℝ := fun r ↦ μ.real (K r)
  let qCoeff : κ → ℝ := srdCoarsenCoeff cellInt M vol φHat uHat i
  let dCoeff : κ → ℝ := fun k ↦ a k - qCoeff k
  let Q : X → ℝ := modalExpansion (φHat i) qCoeff
  let D : X → ℝ := modalExpansion (φHat i) dCoeff
  have hP : modalExpansion (φHat i) a = fun x ↦ Q x + D x := by
    ext x; simp only [Q, D, modalExpansion_apply, dCoeff, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hQD := nghdInner_modalExpansion_self_measure μ K M hOrtho hφφ qCoeff dCoeff
  have hDD : nghdInner cellInt M vol i D D = ∑ k, (dCoeff k) ^ 2 := by
    simpa only [sq] using nghdInner_modalExpansion_self_measure μ K M hOrtho hφφ dCoeff dCoeff
  have huD : (weightedNghdVol M vol i)⁻¹ *
      ∑ r ∈ M i, (overlapCount M r : ℝ)⁻¹ * ∫ x in K r, uHat r x * D x ∂μ =
      ∑ k, qCoeff k * dCoeff k := by
    have hterm : ∀ r ∈ M i, (overlapCount M r : ℝ)⁻¹ * ∫ x in K r, uHat r x * D x ∂μ =
        ∑ k, dCoeff k * ((overlapCount M r : ℝ)⁻¹ *
          ∫ x in K r, uHat r x * φHat i k x ∂μ) := fun r hr ↦ by
      rw [setIntegral_mul_modalExpansion (huφ r hr) dCoeff, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [← Finset.mul_sum, ← mul_left_comm, ← srdCoarsenCoeff_apply, mul_comm]
  have hcell : ∀ r ∈ M i, (overlapCount M r : ℝ)⁻¹ *
        ∫ x in K r, ((Q x + D x) - uHat r x) ^ 2 ∂μ =
      (overlapCount M r : ℝ)⁻¹ * ∫ x in K r, (Q x - uHat r x) ^ 2 ∂μ +
      2 * ((overlapCount M r : ℝ)⁻¹ * ∫ x in K r, Q x * D x ∂μ -
        (overlapCount M r : ℝ)⁻¹ * ∫ x in K r, uHat r x * D x ∂μ) +
      (overlapCount M r : ℝ)⁻¹ * ∫ x in K r, D x * D x ∂μ := fun r hr ↦ by
    have hQQ : IntegrableOn (fun x ↦ Q x * Q x) (K r) μ :=
      integrableOn_modalExpansion_mul_modalExpansion (hφφ r hr) qCoeff qCoeff
    have hQDr : IntegrableOn (fun x ↦ Q x * D x) (K r) μ :=
      integrableOn_modalExpansion_mul_modalExpansion (hφφ r hr) qCoeff dCoeff
    have hDDr : IntegrableOn (fun x ↦ D x * D x) (K r) μ :=
      integrableOn_modalExpansion_mul_modalExpansion (hφφ r hr) dCoeff dCoeff
    have huQ : IntegrableOn (fun x ↦ uHat r x * Q x) (K r) μ :=
      integrableOn_mul_modalExpansion (huφ r hr) qCoeff
    have huDr : IntegrableOn (fun x ↦ uHat r x * D x) (K r) μ :=
      integrableOn_mul_modalExpansion (huφ r hr) dCoeff
    have hQu2 : IntegrableOn (fun x ↦ (Q x - uHat r x) ^ 2) (K r) μ := by
      have heq : (fun x ↦ (Q x - uHat r x) ^ 2) =
          fun x ↦ Q x * Q x - 2 * (uHat r x * Q x) + uHat r x ^ 2 := funext fun x ↦ by ring
      rw [heq]
      exact (hQQ.sub (huQ.const_mul 2)).add (hu2 r hr)
    have hcross : IntegrableOn (fun x ↦ 2 * (Q x * D x) - 2 * (uHat r x * D x)) (K r) μ :=
      (hQDr.const_mul 2).sub (huDr.const_mul 2)
    have h12 : IntegrableOn (fun x ↦ (Q x - uHat r x) ^ 2 +
        (2 * (Q x * D x) - 2 * (uHat r x * D x))) (K r) μ := hQu2.add hcross
    have hsplit : (fun x ↦ ((Q x + D x) - uHat r x) ^ 2) =
        fun x ↦ ((Q x - uHat r x) ^ 2 + (2 * (Q x * D x) - 2 * (uHat r x * D x))) +
          D x * D x := funext fun x ↦ by ring
    rw [hsplit, integral_add h12 hDDr, integral_add hQu2 hcross,
      integral_sub (hQDr.const_mul 2) (huDr.const_mul 2),
      integral_const_mul, integral_const_mul]
    ring
  change srdNghdErrSq cellInt M vol i uHat (modalExpansion (φHat i) a) =
    srdNghdErrSq cellInt M vol i uHat Q + ∑ k, (dCoeff k) ^ 2
  rw [hP, srdNghdErrSq_apply, Finset.sum_congr rfl hcell, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, mul_add, mul_add,
    ← mul_left_comm, mul_sub]
  change srdNghdErrSq cellInt M vol i uHat Q +
      2 * (nghdInner cellInt M vol i Q D - (weightedNghdVol M vol i)⁻¹ *
        ∑ r ∈ M i, (overlapCount M r : ℝ)⁻¹ * ∫ x in K r, uHat r x * D x ∂μ) +
      nghdInner cellInt M vol i D D =
    srdNghdErrSq cellInt M vol i uHat Q + ∑ k, (dCoeff k) ^ 2
  rw [hQD, huD, sub_self, mul_zero, add_zero, hDD]

/-- Continuous Bochner-integral best-$L^2$ projection optimality of `srdNghdPoly` in an
orthonormal neighborhood basis. -/
theorem srdNghdPoly_best_approx_measure [MeasurableSpace X] [Fintype κ] [DecidableEq κ]
    (μ : Measure X) (K : ι → Set X) (M : ι → Finset ι) {φHat : ι → κ → X → ℝ}
    (hOrtho : IsOrthonormalNghdBasis (fun r h ↦ ∫ x in K r, h x ∂μ) M
      (fun r ↦ μ.real (K r)) φHat)
    (uHat : ι → X → ℝ) (i : ι) (a : κ → ℝ)
    (hu2 : ∀ r ∈ M i, IntegrableOn (fun x ↦ uHat r x ^ 2) (K r) μ)
    (huφ : ∀ r ∈ M i, ∀ k, IntegrableOn (fun x ↦ uHat r x * φHat i k x) (K r) μ)
    (hφφ : ∀ r ∈ M i, ∀ k l, IntegrableOn (fun x ↦ φHat i k x * φHat i l x) (K r) μ) :
    srdNghdErrSq (fun r h ↦ ∫ x in K r, h x ∂μ) M (fun r ↦ μ.real (K r)) i uHat
        (srdNghdPoly (fun r h ↦ ∫ x in K r, h x ∂μ) M (fun r ↦ μ.real (K r)) φHat uHat i) ≤
      srdNghdErrSq (fun r h ↦ ∫ x in K r, h x ∂μ) M (fun r ↦ μ.real (K r)) i uHat
        (modalExpansion (φHat i) a) := by
  rw [srdNghdErrSq_pythagoras_measure μ K M hOrtho uHat i a hu2 huφ hφφ]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Equality in `srdNghdPoly_best_approx_measure` holds iff `∀ k, a k = srdCoarsenCoeff ... i k`. -/
theorem srdNghdErrSq_eq_iff_measure [MeasurableSpace X] [Fintype κ] [DecidableEq κ]
    (μ : Measure X) (K : ι → Set X) (M : ι → Finset ι) {φHat : ι → κ → X → ℝ}
    (hOrtho : IsOrthonormalNghdBasis (fun r h ↦ ∫ x in K r, h x ∂μ) M
      (fun r ↦ μ.real (K r)) φHat)
    (uHat : ι → X → ℝ) (i : ι) (a : κ → ℝ)
    (hu2 : ∀ r ∈ M i, IntegrableOn (fun x ↦ uHat r x ^ 2) (K r) μ)
    (huφ : ∀ r ∈ M i, ∀ k, IntegrableOn (fun x ↦ uHat r x * φHat i k x) (K r) μ)
    (hφφ : ∀ r ∈ M i, ∀ k l, IntegrableOn (fun x ↦ φHat i k x * φHat i l x) (K r) μ) :
    srdNghdErrSq (fun r h ↦ ∫ x in K r, h x ∂μ) M (fun r ↦ μ.real (K r)) i uHat
        (modalExpansion (φHat i) a) =
        srdNghdErrSq (fun r h ↦ ∫ x in K r, h x ∂μ) M (fun r ↦ μ.real (K r)) i uHat
          (srdNghdPoly (fun r h ↦ ∫ x in K r, h x ∂μ) M (fun r ↦ μ.real (K r)) φHat uHat i) ↔
      ∀ k, a k = srdCoarsenCoeff (fun r h ↦ ∫ x in K r, h x ∂μ) M
        (fun r ↦ μ.real (K r)) φHat uHat i k := by
  rw [srdNghdErrSq_pythagoras_measure μ K M hOrtho uHat i a hu2 huφ hφφ, add_eq_left,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [sub_eq_zero]
end ModalProjections

section VectorValuedSRD
variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] {m : ℕ}
section Coeff
variable (cellInt : ι → (X → ℝ) → ℝ) (M : ι → Finset ι) (vol : ι → ℝ) (φ φHat : ι → κ → X → ℝ)
/-- Componentwise state-redistribution postprocessing on `m`-component modal coefficients. -/
noncomputable def srdStepSysCoeff (cHat : ι → κ → Fin m → ℝ) (i : ι) (k : κ) (comp : Fin m) : ℝ :=
  srdStepCoeff cellInt M vol φ φHat (fun r l ↦ cHat r l comp) i k
theorem srdStepSysCoeff_def (cHat : ι → κ → Fin m → ℝ) :
    srdStepSysCoeff cellInt M vol φ φHat cHat =
      fun i k comp ↦ srdStepCoeff cellInt M vol φ φHat (fun r l ↦ cHat r l comp) i k := by rfl
@[simp, grind =] theorem srdStepSysCoeff_apply (cHat : ι → κ → Fin m → ℝ)
    (i : ι) (k : κ) (comp : Fin m) : srdStepSysCoeff cellInt M vol φ φHat cHat i k comp =
      srdStepCoeff cellInt M vol φ φHat (fun r l ↦ cHat r l comp) i k := by rfl
end Coeff
section Linear
variable (cellInt : ι → (X → ℝ) →ₗ[ℝ] ℝ) (M : ι → Finset ι) (vol : ι → ℝ) (φ φHat : ι → κ → X → ℝ)
/-- Bundled `ℝ`-linear operator applying state redistribution to each conserved variable. -/
noncomputable def srdStepSysLinearMap : (ι → κ → Fin m → ℝ) →ₗ[ℝ] (ι → κ → Fin m → ℝ) where
  toFun cHat := srdStepSysCoeff (fun r ↦ cellInt r) M vol φ φHat cHat
  map_add' c₁ c₂ := by
    ext i k comp; exact congr_fun (congr_fun ((srdStepLinearMap cellInt M vol φ φHat).map_add
      (fun r l ↦ c₁ r l comp) (fun r l ↦ c₂ r l comp)) i) k
  map_smul' a c := by
    ext i k comp; exact congr_fun (congr_fun ((srdStepLinearMap cellInt M vol φ φHat).map_smul
      a (fun r l ↦ c r l comp)) i) k
theorem srdStepSysLinearMap_def (cHat : ι → κ → Fin m → ℝ) :
    srdStepSysLinearMap cellInt M vol φ φHat cHat =
      srdStepSysCoeff (fun r ↦ cellInt r) M vol φ φHat cHat := by rfl
@[simp, grind =] theorem srdStepSysLinearMap_apply (cHat : ι → κ → Fin m → ℝ) :
    srdStepSysLinearMap cellInt M vol φ φHat cHat =
      srdStepSysCoeff (fun r ↦ cellInt r) M vol φ φHat cHat := by rfl
end Linear
end VectorValuedSRD

end Papers.arxiv_2102_01857
