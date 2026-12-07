module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marie Roald, Carla Schenker, Vince D.
   Calhoun, Tülay Adalı, Rasmus Bro, Jeremy E. Cohen, Evrim Acar, "An AO-ADMM approach to
   constraining PARAFAC2 on all modes", arXiv:2110.01278 (v3), https://arxiv.org/abs/2110.01278,
   DOI: https://doi.org/10.1137/21M1450033. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_01278.Defs
public import Papers.arxiv_2110_01278.ProximalPenalties

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Scale Indeterminacy and Homogeneous Regularization Scaling for PARAFAC2

Scale-indeterminacy of the unregularized PARAFAC2 loss, linear change-of-variables equivalence of
scaled regularization problems under homogeneous penalties (``), ridge-penalty
scaling equivalence on the constrained PARAFAC2 feasible set, and a non-degenerate ragged
two-component intended-domain witness.

## Main declarations

* `Papers.arxiv_2110_01278.parafac2DataLoss_scale_A_B`,
  `Papers.arxiv_2110_01278.parafac2DataLoss_scale_D_B`,
  `Papers.arxiv_2110_01278.mem_parafac2ConstraintSet_smul_iff`,
  `Papers.arxiv_2110_01278.tendsto_homogeneous_penalty_zero` — PARAFAC2 scale indeterminacy.
* `Papers.arxiv_2110_01278.regScalingObj₁`, `Papers.arxiv_2110_01278.regScalingObj₂`,
  `Papers.arxiv_2110_01278.regScalingEquiv`,
  `Papers.arxiv_2110_01278.regScalingObj₁_comp_equiv`,
  `Papers.arxiv_2110_01278.reg_scaling_module_isMinOn_iff`,
  `Papers.arxiv_2110_01278.reg_scaling_module_iInf_eq`,
  `Papers.arxiv_2110_01278.reg_scaling_equivalent` — linear change-of-variables equivalence of
  scaled homogeneous regularization problems.
* `Papers.arxiv_2110_01278.parafac2RidgeAD`,
  `Papers.arxiv_2110_01278.parafac2RidgeAD_smul`,
  `Papers.arxiv_2110_01278.parafac2DataLoss_scale_AD_B`,
  `Papers.arxiv_2110_01278.parafac2_ridge_reg_scaling`,
  `Papers.arxiv_2110_01278.exists_ragged_parafac2_scaling_instance` — constrained PARAFAC2
  ridge-scaling equivalence and ragged two-component intended-domain witness.

## Source correspondence

`arXiv:2110.01278v3` (`main.tex`):
* `` (lines 445–447): `parafac2DataLoss_scale_A_B`,
  `parafac2DataLoss_scale_D_B`, `mem_parafac2ConstraintSet_smul_iff`,
  `tendsto_homogeneous_penalty_zero`.
* `` and corollary (lines 455–466): `regScalingObj₁`, `regScalingObj₁_def`,
  `regScalingObj₂`, `regScalingObj₂_def`, `regScalingEquiv`, `regScalingObj₁_comp_equiv`,
  `reg_scaling_module_isMinOn_iff`, `reg_scaling_module_iInf_eq`, `reg_scaling_equivalent`,
  `parafac2RidgeAD`, `parafac2_ridge_reg_scaling`, `exists_ragged_parafac2_scaling_instance`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_01278

noncomputable section

open Filter Matrix
open scoped BigOperators Matrix.Norms.Frobenius NNReal Topology

/-! ### 1. Scale-Indeterminacy of Unregularized PARAFAC2 -/

/-- Rescaling `A` by `ε ≠ 0` and every slice factor `B_k` by `ε⁻¹` preserves `parafac2DataLoss`. -/
theorem parafac2DataLoss_scale_A_B {I K R : ℕ} {J : Fin K → ℕ}
    (X : (k : Fin K) → Matrix (Fin I) (Fin (J k)) ℝ) (A : Matrix (Fin I) (Fin R) ℝ)
    (B : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ) (d : Fin K → Fin R → ℝ)
    {ε : ℝ} (hε : ε ≠ 0) :
    parafac2DataLoss X (ε • A) (fun k ↦ ε⁻¹ • B k) d = parafac2DataLoss X A B d := by
  rw [parafac2DataLoss_def, parafac2DataLoss_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  suffices parafac2Slice (ε • A) (d k) (ε⁻¹ • B k) = parafac2Slice A (d k) (B k) by rw [this]
  ext i j; simp only [parafac2Slice_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [show (ε * A i r) * d k r * (ε⁻¹ * B k j r) = (ε * ε⁻¹) * (A i r * d k r * B k j r) by ring,
    mul_inv_cancel₀ hε, one_mul]

/-- Rescaling every diagonal vector `d_k` by `ε ≠ 0` and `B_k` by `ε⁻¹` preserves
`parafac2DataLoss`. -/
theorem parafac2DataLoss_scale_D_B {I K R : ℕ} {J : Fin K → ℕ}
    (X : (k : Fin K) → Matrix (Fin I) (Fin (J k)) ℝ) (A : Matrix (Fin I) (Fin R) ℝ)
    (B : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ) (d : Fin K → Fin R → ℝ)
    {ε : ℝ} (hε : ε ≠ 0) :
    parafac2DataLoss X A (fun k ↦ ε⁻¹ • B k) (fun k r ↦ ε * d k r) = parafac2DataLoss X A B d := by
  rw [parafac2DataLoss_def, parafac2DataLoss_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  suffices parafac2Slice A (fun r ↦ ε * d k r) (ε⁻¹ • B k) = parafac2Slice A (d k) (B k) by
    rw [this]
  ext i j; simp only [parafac2Slice_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [show A i r * (ε * d k r) * (ε⁻¹ * B k j r) = (ε * ε⁻¹) * (A i r * d k r * B k j r) by ring,
    mul_inv_cancel₀ hε, one_mul]

/-- Uniformly scaling every slice matrix `B_k` by `c ≠ 0` preserves `parafac2ConstraintSet J R`. -/
theorem mem_parafac2ConstraintSet_smul_iff {K R : ℕ} {J : Fin K → ℕ}
    {B : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ} {c : ℝ} (hc : c ≠ 0) :
    (fun k ↦ c • B k) ∈ parafac2ConstraintSet J R ↔ B ∈ parafac2ConstraintSet J R := by
  rw [mem_parafac2ConstraintSet_iff, mem_parafac2ConstraintSet_iff]
  refine forall₂_congr fun k₁ k₂ ↦ ?_
  simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  exact smul_right_inj (mul_ne_zero hc hc)

/-- Any positively homogeneous `B`-mode penalty of degree `d_B > 0` tends to `0` as `ε → 0⁺`. -/
theorem tendsto_homogeneous_penalty_zero {K R : ℕ} {J : Fin K → ℕ}
    (g_B : ((k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ) → ℝ)
    (B : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ) {d_B : ℝ} (hd_B : 0 < d_B)
    (hg_B : ∀ ε : ℝ, 0 < ε → g_B (fun k ↦ ε • B k) = ε ^ d_B * g_B B) :
    Tendsto (fun ε : ℝ ↦ g_B (fun k ↦ ε • B k)) (𝓝[>] 0) (𝓝 0) := by
  have hcont : ContinuousAt (fun ε : ℝ ↦ ε ^ d_B * g_B B) 0 :=
    (Real.continuous_rpow_const hd_B.le).continuousAt.mul continuousAt_const
  have hpow : Tendsto (fun ε : ℝ ↦ ε ^ d_B * g_B B) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hd_B.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine hpow.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε using (hg_B ε hε).symm

/-! ### 2. Equivalence of Scaled Regularization Problems -/

/-- First scaled regularization objective `f(u, v) + a * r_u(u) + r_v(v)` on `U × V`. -/
def regScalingObj₁ {U V : Type*} (f : U × V → ℝ) (r_u : U → ℝ) (r_v : V → ℝ) (a : ℝ)
    (p : U × V) : ℝ := f p + a * r_u p.1 + r_v p.2

/-- Definitional formula for `regScalingObj₁`. -/
theorem regScalingObj₁_def {U V : Type*} (f : U × V → ℝ) (r_u : U → ℝ) (r_v : V → ℝ) (a : ℝ) :
    regScalingObj₁ f r_u r_v a = fun p ↦ f p + a * r_u p.1 + r_v p.2 := by rfl

/-- Pointwise evaluation of `regScalingObj₁`. -/
@[simp] theorem regScalingObj₁_apply {U V : Type*} (f : U × V → ℝ) (r_u : U → ℝ) (r_v : V → ℝ)
    (a : ℝ) (p : U × V) : regScalingObj₁ f r_u r_v a p = f p + a * r_u p.1 + r_v p.2 := by rfl

/-- Second scaled regularization objective `f(u, v) + r_u(u) + a ^ (2 * (d_v / d_u)) * r_v(v)`. -/
def regScalingObj₂ {U V : Type*} (f : U × V → ℝ) (r_u : U → ℝ) (r_v : V → ℝ) (a d_u d_v : ℝ)
    (p : U × V) : ℝ := f p + r_u p.1 + a ^ (2 * (d_v / d_u)) * r_v p.2

/-- Definitional formula for `regScalingObj₂`. -/
theorem regScalingObj₂_def {U V : Type*} (f : U × V → ℝ) (r_u : U → ℝ) (r_v : V → ℝ)
    (a d_u d_v : ℝ) :
    regScalingObj₂ f r_u r_v a d_u d_v =
      fun p ↦ f p + r_u p.1 + a ^ (2 * (d_v / d_u)) * r_v p.2 := by rfl

/-- Pointwise evaluation of `regScalingObj₂`. -/
@[simp] theorem regScalingObj₂_apply {U V : Type*} (f : U × V → ℝ) (r_u : U → ℝ) (r_v : V → ℝ)
    (a d_u d_v : ℝ) (p : U × V) :
    regScalingObj₂ f r_u r_v a d_u d_v p =
      f p + r_u p.1 + a ^ (2 * (d_v / d_u)) * r_v p.2 := by rfl

/-- Explicit real-linear change-of-variables equivalence
`(u, v) ↦ (a ^ (-(1 / d_u)) • u, a ^ (2 / d_u) • v)` for `0 < a` and `d_u ≠ 0`. -/
def regScalingEquiv (U V : Type*) [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    (a d_u : ℝ) (ha : 0 < a) (hd_u : d_u ≠ 0) : (U × V) ≃ₗ[ℝ] (U × V) where
  toFun p := (a ^ (-(1 / d_u)) • p.1, a ^ (2 / d_u) • p.2)
  map_add' p q := by ext <;> simp [smul_add]
  map_smul' c p := by ext <;> simp [smul_comm c]
  invFun p := (a ^ (1 / d_u) • p.1, a ^ (-(2 / d_u)) • p.2)
  left_inv p := by
    have hpow : (a ^ (1 / d_u) * a ^ (-(1 / d_u))) ^ d_u = 1 := by
      rw [Real.mul_rpow (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg ha.le _),
        ← Real.rpow_mul ha.le, ← Real.rpow_mul ha.le, neg_mul, one_div_mul_cancel hd_u,
        Real.rpow_one, Real.rpow_neg_one, mul_inv_cancel₀ ha.ne']
    have h1 : a ^ (1 / d_u) * a ^ (-(1 / d_u)) = 1 := by
      have hnn := mul_nonneg (Real.rpow_nonneg ha.le (1 / d_u))
        (Real.rpow_nonneg ha.le (-(1 / d_u)))
      have hc := congr_arg (fun t : ℝ ↦ t ^ (1 / d_u)) hpow
      rwa [← Real.rpow_mul hnn, mul_one_div_cancel hd_u, Real.rpow_one, Real.one_rpow] at hc
    have h2 : a ^ (-(2 / d_u)) * a ^ (2 / d_u) = 1 := by
      rw [← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero]
    ext <;> simp only [smul_smul, h1, h2, one_smul]
  right_inv p := by
    have h1 : a ^ (-(1 / d_u)) * a ^ (1 / d_u) = 1 := by
      rw [← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero]
    have h2 : a ^ (2 / d_u) * a ^ (-(2 / d_u)) = 1 := by
      rw [← Real.rpow_add ha, add_neg_cancel, Real.rpow_zero]
    ext <;> simp only [smul_smul, h1, h2, one_smul]

/-- Forward evaluation of `regScalingEquiv`. -/
@[simp] theorem regScalingEquiv_apply (U V : Type*) [AddCommGroup U] [Module ℝ U] [AddCommGroup V]
    [Module ℝ V] (a d_u : ℝ) (ha : 0 < a) (hd_u : d_u ≠ 0) (p : U × V) :
    regScalingEquiv U V a d_u ha hd_u p = (a ^ (-(1 / d_u)) • p.1, a ^ (2 / d_u) • p.2) := by rfl

/-- Inverse evaluation of `regScalingEquiv`. -/
@[simp] theorem regScalingEquiv_symm_apply (U V : Type*) [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] (a d_u : ℝ) (ha : 0 < a) (hd_u : d_u ≠ 0) (p : U × V) :
    (regScalingEquiv U V a d_u ha hd_u).symm p =
      (a ^ (1 / d_u) • p.1, a ^ (-(2 / d_u)) • p.2) := by rfl

/-- Pointwise identity `regScalingObj₁ ∘ regScalingEquiv = regScalingObj₂` for scale-invariant `f`
and absolutely homogeneous penalties `r_u`, `r_v`. -/
theorem regScalingObj₁_comp_equiv {U V : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V]
    [Module ℝ V] (f : U × V → ℝ) (r_u : U → ℝ) (r_v : V → ℝ) {a d_u d_v : ℝ} (ha : 0 < a)
    (hd_u : d_u ≠ 0) (hf : ∀ (c : ℝ) (u : U) (v : V), 0 < c → f (c • u, (c ^ 2)⁻¹ • v) = f (u, v))
    (hr_u : ∀ (c : ℝ) (u : U), c ≠ 0 → r_u (c • u) = |c| ^ d_u * r_u u)
    (hr_v : ∀ (c : ℝ) (v : V), c ≠ 0 → r_v (c • v) = |c| ^ d_v * r_v v) (p : U × V) :
    regScalingObj₁ f r_u r_v a (regScalingEquiv U V a d_u ha hd_u p) =
      regScalingObj₂ f r_u r_v a d_u d_v p := by
  rcases p with ⟨u, v⟩
  simp only [regScalingEquiv_apply, regScalingObj₁_apply, regScalingObj₂_apply]
  set c₁ := a ^ (-(1 / d_u)); set c₂ := a ^ (2 / d_u)
  have hc₁ : 0 < c₁ := Real.rpow_pos_of_pos ha _
  have hc₂ : 0 < c₂ := Real.rpow_pos_of_pos ha _
  have hc₂_eq : c₂ = (c₁ ^ 2)⁻¹ := by
    simp only [c₁, c₂]
    rw [show (a ^ (-(1 / d_u))) ^ 2 = (a ^ (-(1 / d_u))) ^ ((2 : ℕ) : ℝ) by norm_num,
      ← Real.rpow_mul ha.le, ← Real.rpow_neg ha.le]
    congr 1; ring
  have hf_eq : f (c₁ • u, c₂ • v) = f (u, v) := hc₂_eq ▸ hf c₁ u v hc₁
  have hu_eq : a * r_u (c₁ • u) = r_u u := by
    rw [hr_u c₁ u hc₁.ne', abs_of_pos hc₁]; simp only [c₁]
    rw [← Real.rpow_mul ha.le, neg_mul, one_div_mul_cancel hd_u, Real.rpow_neg_one, ← mul_assoc,
      mul_inv_cancel₀ ha.ne', one_mul]
  have hv_eq : r_v (c₂ • v) = a ^ (2 * (d_v / d_u)) * r_v v := by
    rw [hr_v c₂ v hc₂.ne', abs_of_pos hc₂]; simp only [c₂, ← Real.rpow_mul ha.le]; congr 2; ring
  rw [hf_eq, hu_eq, hv_eq]

/-- Inverse pointwise identity `regScalingObj₂ ∘ regScalingEquiv.symm = regScalingObj₁`. -/
theorem regScalingObj₂_comp_equiv_symm {U V : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] (f : U × V → ℝ) (r_u : U → ℝ) (r_v : V → ℝ) {a d_u d_v : ℝ}
    (ha : 0 < a) (hd_u : d_u ≠ 0)
    (hf : ∀ (c : ℝ) (u : U) (v : V), 0 < c → f (c • u, (c ^ 2)⁻¹ • v) = f (u, v))
    (hr_u : ∀ (c : ℝ) (u : U), c ≠ 0 → r_u (c • u) = |c| ^ d_u * r_u u)
    (hr_v : ∀ (c : ℝ) (v : V), c ≠ 0 → r_v (c • v) = |c| ^ d_v * r_v v) (q : U × V) :
    regScalingObj₂ f r_u r_v a d_u d_v ((regScalingEquiv U V a d_u ha hd_u).symm q) =
      regScalingObj₁ f r_u r_v a q := by
  rw [← regScalingObj₁_comp_equiv f r_u r_v ha hd_u hf hr_u hr_v, LinearEquiv.apply_symm_apply]

/-- Constrained minimizer equivalence on any subset `S : Set (U × V)` under `regScalingEquiv`. -/
theorem reg_scaling_module_isMinOn_iff {U V : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] (f : U × V → ℝ) (r_u : U → ℝ) (r_v : V → ℝ) {a d_u d_v : ℝ}
    (ha : 0 < a) (hd_u : d_u ≠ 0)
    (hf : ∀ (c : ℝ) (u : U) (v : V), 0 < c → f (c • u, (c ^ 2)⁻¹ • v) = f (u, v))
    (hr_u : ∀ (c : ℝ) (u : U), c ≠ 0 → r_u (c • u) = |c| ^ d_u * r_u u)
    (hr_v : ∀ (c : ℝ) (v : V), c ≠ 0 → r_v (c • v) = |c| ^ d_v * r_v v)
    (S : Set (U × V)) (p : U × V) :
    IsMinOn (regScalingObj₂ f r_u r_v a d_u d_v) S p ↔
      IsMinOn (regScalingObj₁ f r_u r_v a) ((regScalingEquiv U V a d_u ha hd_u) '' S)
        (regScalingEquiv U V a d_u ha hd_u p) := by
  simp only [isMinOn_iff, Set.forall_mem_image,
    regScalingObj₁_comp_equiv f r_u r_v ha hd_u hf hr_u hr_v]

/-- Equality of value ranges, real `sInf`, and `EReal` global infima for `regScalingObj₁` and
`regScalingObj₂` over real modules `U` and `V`. -/
theorem reg_scaling_module_iInf_eq {U V : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] (f : U × V → ℝ) (r_u : U → ℝ) (r_v : V → ℝ) {a d_u d_v : ℝ}
    (ha : 0 < a) (hd_u : d_u ≠ 0)
    (hf : ∀ (c : ℝ) (u : U) (v : V), 0 < c → f (c • u, (c ^ 2)⁻¹ • v) = f (u, v))
    (hr_u : ∀ (c : ℝ) (u : U), c ≠ 0 → r_u (c • u) = |c| ^ d_u * r_u u)
    (hr_v : ∀ (c : ℝ) (v : V), c ≠ 0 → r_v (c • v) = |c| ^ d_v * r_v v) :
    Set.range (regScalingObj₁ f r_u r_v a) = Set.range (regScalingObj₂ f r_u r_v a d_u d_v) ∧
      sInf (Set.range (regScalingObj₁ f r_u r_v a)) =
        sInf (Set.range (regScalingObj₂ f r_u r_v a d_u d_v)) ∧
      (⨅ p : U × V, (regScalingObj₁ f r_u r_v a p : EReal)) =
        (⨅ p : U × V, (regScalingObj₂ f r_u r_v a d_u d_v p : EReal)) := by
  set e := regScalingEquiv U V a d_u ha hd_u
  have hrange :
      Set.range (regScalingObj₁ f r_u r_v a) = Set.range (regScalingObj₂ f r_u r_v a d_u d_v) := by
    ext y; refine ⟨?_, ?_⟩
    · rintro ⟨q, rfl⟩
      exact ⟨e.symm q, regScalingObj₂_comp_equiv_symm f r_u r_v ha hd_u hf hr_u hr_v q⟩
    · rintro ⟨p, rfl⟩
      exact ⟨e p, regScalingObj₁_comp_equiv f r_u r_v ha hd_u hf hr_u hr_v p⟩
  refine ⟨hrange, congr_arg sInf hrange, ?_⟩
  rw [← e.toEquiv.iInf_comp]
  exact iInf_congr fun p ↦ congr_arg _ (regScalingObj₁_comp_equiv f r_u r_v ha hd_u hf hr_u hr_v p)

/-- Equivalence of the unconstrained scaled regularization problems
`min_{u, v} [f(u, v) + a r_u(u) + r_v(v)]` and
`min_{u, v} [f(u, v) + r_u(u) + a ^ (2 d_v / d_u) r_v(v)]` on `ℝ^n × ℝ^m` for `a > 0` and
`d_u ≠ 0`, both for global minimizers under explicit power-law rescaling and for optimal values. -/
theorem reg_scaling_equivalent (n m : ℕ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (r_u : EuclideanSpace ℝ (Fin n) → ℝ) (r_v : EuclideanSpace ℝ (Fin m) → ℝ)
    (d_u d_v : ℝ) (hd_u : d_u ≠ 0)
    (hf : ∀ (c : ℝ) (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)),
      0 < c → f (c • u, (c ^ 2)⁻¹ • v) = f (u, v))
    (hr_u : ∀ (c : ℝ) (u : EuclideanSpace ℝ (Fin n)), c ≠ 0 → r_u (c • u) = |c| ^ d_u * r_u u)
    (hr_v : ∀ (c : ℝ) (v : EuclideanSpace ℝ (Fin m)), c ≠ 0 → r_v (c • v) = |c| ^ d_v * r_v v)
    (a : ℝ) (ha : 0 < a) :
    (∀ (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)),
        IsMinOn (regScalingObj₂ f r_u r_v a d_u d_v) Set.univ (u, v) ↔
          IsMinOn (regScalingObj₁ f r_u r_v a) Set.univ
            (a ^ (-(1 / d_u)) • u, a ^ (2 / d_u) • v)) ∧
      (∀ (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)),
        IsMinOn (regScalingObj₁ f r_u r_v a) Set.univ (u, v) ↔
          IsMinOn (regScalingObj₂ f r_u r_v a d_u d_v) Set.univ
            (a ^ (1 / d_u) • u, a ^ (-(2 / d_u)) • v)) ∧
      (⨅ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m),
          (regScalingObj₁ f r_u r_v a p : EReal)) =
        (⨅ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m),
          (regScalingObj₂ f r_u r_v a d_u d_v p : EReal)) := by
  set e := regScalingEquiv (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)) a d_u ha hd_u
  have himg : (e '' Set.univ) = Set.univ := Set.image_univ_of_surjective e.surjective
  refine ⟨fun u v ↦ ?_, fun u v ↦ ?_,
    (reg_scaling_module_iInf_eq f r_u r_v ha hd_u hf hr_u hr_v).2.2⟩
  · have h := reg_scaling_module_isMinOn_iff f r_u r_v ha hd_u hf hr_u hr_v Set.univ (u, v)
    rwa [himg, regScalingEquiv_apply] at h
  · have h :=
      reg_scaling_module_isMinOn_iff f r_u r_v ha hd_u hf hr_u hr_v Set.univ (e.symm (u, v))
    rw [himg, LinearEquiv.apply_symm_apply] at h; exact h.symm

/-! ### 3. Constrained PARAFAC2 Ridge-Scaling Corollary & Intended-Domain Witness -/

/-- Coupled squared Frobenius ridge penalty `‖A‖_F^2 + ∑_k ‖diagonal (d k)‖_F^2` on `(A, d)`. -/
def parafac2RidgeAD {I K R : ℕ} (p : Matrix (Fin I) (Fin R) ℝ × (Fin K → Fin R → ℝ)) : ℝ :=
  ‖p.1‖ ^ 2 + ∑ k : Fin K, ‖diagonal (p.2 k)‖ ^ 2

/-- Definitional formula for `parafac2RidgeAD`. -/
theorem parafac2RidgeAD_def {I K R : ℕ} :
    parafac2RidgeAD (I := I) (K := K) (R := R) =
      fun p : Matrix (Fin I) (Fin R) ℝ × (Fin K → Fin R → ℝ) ↦
        ‖p.1‖ ^ 2 + ∑ k : Fin K, ‖diagonal (p.2 k)‖ ^ 2 := by rfl

/-- Pointwise evaluation of `parafac2RidgeAD`. -/
@[simp] theorem parafac2RidgeAD_apply {I K R : ℕ}
    (p : Matrix (Fin I) (Fin R) ℝ × (Fin K → Fin R → ℝ)) :
    parafac2RidgeAD p = ‖p.1‖ ^ 2 + ∑ k : Fin K, ‖diagonal (p.2 k)‖ ^ 2 := by rfl

/-- The coupled ridge penalty `parafac2RidgeAD` is absolutely homogeneous of degree `2`. -/
theorem parafac2RidgeAD_smul {I K R : ℕ} (c : ℝ)
    (p : Matrix (Fin I) (Fin R) ℝ × (Fin K → Fin R → ℝ)) :
    parafac2RidgeAD (c • p) = |c| ^ (2 : ℝ) * parafac2RidgeAD p := by
  have hrpow : |c| ^ (2 : ℝ) = |c| ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hdiag : ∀ k : Fin K, diagonal ((c • p.2) k) = c • diagonal (p.2 k) := fun k ↦ by
    ext i j; simp [Matrix.diagonal_apply]
  rw [parafac2RidgeAD_apply, parafac2RidgeAD_apply, hrpow, Prod.smul_fst, Prod.smul_snd,
    norm_smul, Real.norm_eq_abs, mul_pow]
  have hsum : (∑ k : Fin K, ‖diagonal ((c • p.2) k)‖ ^ 2) =
      |c| ^ 2 * ∑ k : Fin K, ‖diagonal (p.2 k)‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hdiag k, norm_smul, Real.norm_eq_abs, mul_pow]
  rw [hsum]; ring

/-- Simultaneously scaling `A` and `d` by `c ≠ 0` while scaling `B` by `(c ^ 2)⁻¹` leaves
`parafac2DataLoss` invariant. -/
theorem parafac2DataLoss_scale_AD_B {I K R : ℕ} {J : Fin K → ℕ}
    (X : (k : Fin K) → Matrix (Fin I) (Fin (J k)) ℝ) (A : Matrix (Fin I) (Fin R) ℝ)
    (B : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ) (d : Fin K → Fin R → ℝ)
    {c : ℝ} (hc : c ≠ 0) :
    parafac2DataLoss X (c • A) ((c ^ 2)⁻¹ • B) (c • d) = parafac2DataLoss X A B d := by
  rw [parafac2DataLoss_def, parafac2DataLoss_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  suffices parafac2Slice (c • A) ((c • d) k) (((c ^ 2)⁻¹ • B) k) = parafac2Slice A (d k) (B k) by
    rw [this]
  ext i j; simp only [parafac2Slice_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [show (c * A i r) * (c * d k r) * ((c ^ 2)⁻¹ * B k j r) =
      (c ^ 2 * (c ^ 2)⁻¹) * (A i r * d k r * B k j r) by ring,
    mul_inv_cancel₀ (pow_ne_zero 2 hc), one_mul]

/-- On the PARAFAC2 constant-cross-product feasible set, scaling a coupled `(A, d)` ridge penalty
by `a > 0` is equivalent to scaling an absolutely `d_v`-homogeneous `B`-mode penalty `r_B` by
`a ^ d_v` via `((A, d), B) ↦ ((a ^ (-1 / 2) • A, a ^ (-1 / 2) • d), a • B)`. -/
theorem parafac2_ridge_reg_scaling {I K R : ℕ} {J : Fin K → ℕ}
    (X : (k : Fin K) → Matrix (Fin I) (Fin (J k)) ℝ)
    (r_B : ((k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ) → ℝ) (d_v : ℝ)
    (hr_B : ∀ (c : ℝ) (B' : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ),
      c ≠ 0 → r_B (c • B') = |c| ^ d_v * r_B B')
    (A : Matrix (Fin I) (Fin R) ℝ) (d : Fin K → Fin R → ℝ)
    (B : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ) {a : ℝ} (ha : 0 < a) :
    IsMinOn
        (fun q : (Matrix (Fin I) (Fin R) ℝ × (Fin K → Fin R → ℝ)) ×
            ((k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ) ↦
          parafac2DataLoss X q.1.1 q.2 q.1.2 + parafac2RidgeAD q.1 + a ^ d_v * r_B q.2)
        { q | q.2 ∈ parafac2ConstraintSet J R } ((A, d), B) ↔
      IsMinOn
        (fun q : (Matrix (Fin I) (Fin R) ℝ × (Fin K → Fin R → ℝ)) ×
            ((k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ) ↦
          parafac2DataLoss X q.1.1 q.2 q.1.2 + a * parafac2RidgeAD q.1 + r_B q.2)
        { q | q.2 ∈ parafac2ConstraintSet J R }
        ((a ^ (-(1 / 2 : ℝ)) • A, a ^ (-(1 / 2 : ℝ)) • d), a • B) := by
  let U := Matrix (Fin I) (Fin R) ℝ × (Fin K → Fin R → ℝ)
  let V := (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ
  set f : U × V → ℝ := fun q ↦ parafac2DataLoss X q.1.1 q.2 q.1.2
  set S : Set (U × V) := { q | q.2 ∈ parafac2ConstraintSet J R }
  have hd_u : (2 : ℝ) ≠ 0 := by norm_num
  have hf : ∀ (c : ℝ) (u : U) (v : V), 0 < c → f (c • u, (c ^ 2)⁻¹ • v) = f (u, v) :=
    fun c u v hc ↦ parafac2DataLoss_scale_AD_B X u.1 v u.2 hc.ne'
  have hr_u : ∀ (c : ℝ) (u : U), c ≠ 0 → parafac2RidgeAD (c • u) = |c| ^ (2 : ℝ) *
      parafac2RidgeAD u := fun c u _ ↦ parafac2RidgeAD_smul c u
  have hiff := reg_scaling_module_isMinOn_iff f parafac2RidgeAD r_B ha hd_u hf hr_u hr_B S
    ((A, d), B)
  set e := regScalingEquiv U V a 2 ha hd_u
  have hS : e '' S = S := by
    ext q; refine ⟨?_, ?_⟩
    · rintro ⟨p, hp, rfl⟩
      simp only [S, Set.mem_ofPred_eq, e, regScalingEquiv_apply, div_self hd_u, Real.rpow_one]
      exact (mem_parafac2ConstraintSet_smul_iff ha.ne').mpr hp
    · intro hq; refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
      simp only [S, Set.mem_ofPred_eq, e, regScalingEquiv_symm_apply, div_self hd_u,
        Real.rpow_neg_one]
      exact (mem_parafac2ConstraintSet_smul_iff (inv_ne_zero ha.ne')).mpr hq
  have hpt : e ((A, d), B) = ((a ^ (-(1 / 2 : ℝ)) • A, a ^ (-(1 / 2 : ℝ)) • d), a • B) := by
    simp only [e, regScalingEquiv_apply, div_self hd_u, Real.rpow_one]
    rfl
  rw [hS, hpt] at hiff
  simpa only [regScalingObj₂_def, regScalingObj₁_def, f, show 2 * (d_v / 2) = d_v by ring]
    using hiff

/-- Concrete rank-2 ragged (`J = ![3, 4]`, `I = 3`, `K = 2`) intended-domain PARAFAC2 witness
satisfying `parafac2ConstraintSet ![3, 4] 2`, non-zero cross-product, nontrivial slice evolution,
strictly positive ridge, Laplacian (`d_v = 2`), and TV (`d_v = 1`) penalties, and joint ridge
scaling equivalence. -/
theorem exists_ragged_parafac2_scaling_instance :
    let J : Fin 2 → ℕ := ![3, 4]
    ∃ (X : (k : Fin 2) → Matrix (Fin 3) (Fin (J k)) ℝ)
      (A : Matrix (Fin 3) (Fin 2) ℝ) (d : Fin 2 → Fin 2 → ℝ)
      (B : (k : Fin 2) → Matrix (Fin (J k)) (Fin 2) ℝ)
      (r_B₂ r_B₁ : ((k : Fin 2) → Matrix (Fin (J k)) (Fin 2) ℝ) → ℝ),
      B ∈ parafac2ConstraintSet J 2 ∧ (B 0)ᵀ * B 0 ≠ 0 ∧
      (∃ (j : ℕ) (hj₀ : j < J 0) (hj₁ : j < J 1) (r : Fin 2), B 0 ⟨j, hj₀⟩ r ≠ B 1 ⟨j, hj₁⟩ r) ∧
      0 < parafac2RidgeAD (A, d) ∧ 0 < r_B₂ B ∧
      (∀ (c : ℝ) (B' : (k : Fin 2) → Matrix (Fin (J k)) (Fin 2) ℝ),
        c ≠ 0 → r_B₂ (c • B') = |c| ^ (2 : ℝ) * r_B₂ B') ∧
      0 < r_B₁ B ∧
      (∀ (c : ℝ) (B' : (k : Fin 2) → Matrix (Fin (J k)) (Fin 2) ℝ),
        c ≠ 0 → r_B₁ (c • B') = |c| ^ (1 : ℝ) * r_B₁ B') ∧
      (∀ a : ℝ, 0 < a →
        (IsMinOn (fun q ↦ parafac2DataLoss X q.1.1 q.2 q.1.2 + parafac2RidgeAD q.1 +
            a ^ (2 : ℝ) * r_B₂ q.2) { q | q.2 ∈ parafac2ConstraintSet J 2 } ((A, d), B) ↔
          IsMinOn (fun q ↦ parafac2DataLoss X q.1.1 q.2 q.1.2 + a * parafac2RidgeAD q.1 +
            r_B₂ q.2) { q | q.2 ∈ parafac2ConstraintSet J 2 }
            ((a ^ (-(1 / 2 : ℝ)) • A, a ^ (-(1 / 2 : ℝ)) • d), a • B)) ∧
        (IsMinOn (fun q ↦ parafac2DataLoss X q.1.1 q.2 q.1.2 + parafac2RidgeAD q.1 +
            a ^ (1 : ℝ) * r_B₁ q.2) { q | q.2 ∈ parafac2ConstraintSet J 2 } ((A, d), B) ↔
          IsMinOn (fun q ↦ parafac2DataLoss X q.1.1 q.2 q.1.2 + a * parafac2RidgeAD q.1 +
            r_B₁ q.2) { q | q.2 ∈ parafac2ConstraintSet J 2 }
            ((a ^ (-(1 / 2 : ℝ)) • A, a ^ (-(1 / 2 : ℝ)) • d), a • B))) := by
  intro J
  let A : Matrix (Fin 3) (Fin 2) ℝ := fun i r ↦ if i.1 = r.1 then 1 else 0
  let d : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
  let B : (k : Fin 2) → Matrix (Fin (J k)) (Fin 2) ℝ
    | ⟨0, _⟩ => fun (j : Fin 3) (r : Fin 2) ↦ if j.1 = r.1 then 1 else 0
    | ⟨1, _⟩ => fun (j : Fin 4) (r : Fin 2) ↦ if j.1 = r.1 + 1 then 1 else 0
  let X : (k : Fin 2) → Matrix (Fin 3) (Fin (J k)) ℝ := fun k ↦ parafac2Slice A (d k) (B k)
  let W₃ : Matrix (Fin 3) (Fin 3) ℝ := fun u v ↦ if u = v then 0 else 1
  let r_B₂ : ((k : Fin 2) → Matrix (Fin (J k)) (Fin 2) ℝ) → ℝ := fun B' ↦
    dotProduct (fun j : Fin 3 ↦ B' 0 j 0) (graphLaplacianMatrix W₃ *ᵥ (fun j : Fin 3 ↦ B' 0 j 0))
  let r_B₁ : ((k : Fin 2) → Matrix (Fin (J k)) (Fin 2) ℝ) → ℝ := fun B' ↦
    tvPenalty (n := 2) (fun j : Fin 3 ↦ B' 0 j 0)
  have hB0 : (B 0)ᵀ * B 0 = 1 := by
    ext r s
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
    change (∑ x : Fin 3, B 0 x r * B 0 x s) = _
    fin_cases r <;> fin_cases s <;> simp [B, Fin.sum_univ_three]
  have hB1 : (B 1)ᵀ * B 1 = 1 := by
    ext r s
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
    change (∑ x : Fin 4, B 1 x r * B 1 x s) = _
    fin_cases r <;> fin_cases s <;> simp [B, Fin.sum_univ_four]
  have hB_mem : B ∈ parafac2ConstraintSet J 2 := by
    rw [mem_parafac2ConstraintSet_iff]
    intro k₁ k₂; fin_cases k₁ <;> fin_cases k₂ <;> simp [hB0, hB1]
  have hB0_ne : (B 0)ᵀ * B 0 ≠ 0 := by
    rw [hB0]; intro h0; have h00 := congr_fun (congr_fun h0 0) 0; norm_num at h00
  have hevolve : ∃ (j : ℕ) (hj₀ : j < J 0) (hj₁ : j < J 1) (r : Fin 2),
      B 0 ⟨j, hj₀⟩ r ≠ B 1 ⟨j, hj₁⟩ r := ⟨0, by decide, by decide, 0, by norm_num [B]⟩
  have hA_ne : A ≠ 0 := fun h0 ↦ by have h00 := congr_fun (congr_fun h0 0) 0; norm_num [A] at h00
  have hridge_pos : 0 < parafac2RidgeAD (A, d) := by
    rw [parafac2RidgeAD_apply]
    linarith [sq_pos_of_pos (norm_pos_iff.mpr hA_ne),
      Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ sq_nonneg ‖diagonal (d k)‖]
  have hr₂_pos : 0 < r_B₂ B := by
    have hsymm : W₃ᵀ = W₃ := by
      ext u v; change W₃ v u = W₃ u v; dsimp [W₃]; by_cases h : u = v <;> simp [h, eq_comm]
    dsimp only [r_B₂]; rw [dotProduct_graphLaplacianMatrix_mulVec hsymm]
    simp only [Fin.sum_univ_three]; norm_num [W₃, B]
  have hr₂_hom : ∀ (c : ℝ) (B' : (k : Fin 2) → Matrix (Fin (J k)) (Fin 2) ℝ),
      c ≠ 0 → r_B₂ (c • B') = |c| ^ (2 : ℝ) * r_B₂ B' :=
    fun c B' _ ↦ dotProduct_graphLaplacianMatrix_smul W₃ c (fun j : Fin 3 ↦ B' 0 j 0)
  have hr₁_pos : 0 < r_B₁ B := by
    dsimp only [r_B₁]; rw [tvPenalty_def, Fin.sum_univ_two]; norm_num [B]
  have hr₁_hom : ∀ (c : ℝ) (B' : (k : Fin 2) → Matrix (Fin (J k)) (Fin 2) ℝ),
      c ≠ 0 → r_B₁ (c • B') = |c| ^ (1 : ℝ) * r_B₁ B' :=
    fun c B' _ ↦ tvPenalty_smul c (fun j : Fin 3 ↦ B' 0 j 0)
  exact ⟨X, A, d, B, r_B₂, r_B₁, hB_mem, hB0_ne, hevolve, hridge_pos, hr₂_pos, hr₂_hom,
    hr₁_pos, hr₁_hom, fun a ha ↦ ⟨parafac2_ridge_reg_scaling X r_B₂ 2 hr₂_hom A d B ha,
      parafac2_ridge_reg_scaling X r_B₁ 1 hr₁_hom A d B ha⟩⟩

end

end Papers.arxiv_2110_01278
