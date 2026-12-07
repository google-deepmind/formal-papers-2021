module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiannis Galanos, "Genericity of a result in
   Nevanlinna Theory", arXiv:2111.11990, https://arxiv.org/abs/2111.11990. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.GDelta.Basic

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Basic

/-!
# Baire Category Theorems for Pointwise Continuous Maps on Topological Vector Spaces

This module formalizes the topological vector space Baire category criteria used to establish
genericity of unbounded families in complex function spaces.

## Main declarations

- `Papers.«arxiv-2111.11990».isBounded_range_iff_exists_norm_le`: characterization of bounded
  range for complex-valued maps via uniform norm bounds.
- `Papers.«arxiv-2111.11990».not_isBounded_range_iff_forall_nat_exists_lt`: characterization of
  unbounded range via arbitrarily large natural number norm lower bounds.
- `Papers.«arxiv-2111.11990».exists_submodule_eq_of_zero_add_smul`: construction of a complex
  submodule from a set closed under zero, addition, and complex scalar multiplication.
- `Papers.«arxiv-2111.11990».dense_and_isGδ_unbounded_of_subspace`: Galanos's nonlinear variation
  showing that if pointwise continuous maps `T : V → X → ℂ` have a linear subspace of bounded-range
  inputs and at least one unbounded-range input, then the unbounded-range locus is `Gδ` and dense.
- `Papers.«arxiv-2111.11990».dense_and_isGδ_unbounded_of_linear`: Siskaki's theorem for pointwise
  continuous linear maps `T : V →ₗ[ℂ] (X → ℂ)`, deduced as a corollary.

## Source correspondence

- `arXiv:2111.11990v2`, Section 2, Theorem 2.1 (Siskaki's theorem):
  `dense_and_isGδ_unbounded_of_linear`.
- `arXiv:2111.11990v2`, Section 2, Theorem 2.2 (Galanos's nonlinear variation):
  `dense_and_isGδ_unbounded_of_subspace`.
-/

@[expose] public section

namespace Papers.arxiv_2111_11990

open Filter
open scoped Topology

/-- A complex-valued map `u : X → ℂ` has bounded range if and only if `‖u x‖` is uniformly
bounded above by some real number `M`. -/
theorem isBounded_range_iff_exists_norm_le {X : Type*} (u : X → ℂ) :
    Bornology.IsBounded (Set.range u) ↔ ∃ M : ℝ, ∀ x : X, ‖u x‖ ≤ M := by
  simp only [isBounded_iff_forall_norm_le, Set.forall_mem_range]

/-- A complex-valued map `u : X → ℂ` has unbounded range if and only if for every natural number
`n`, there exists `x : X` with `(n : ℝ) < ‖u x‖`. -/
theorem not_isBounded_range_iff_forall_nat_exists_lt {X : Type*} (u : X → ℂ) :
    ¬ Bornology.IsBounded (Set.range u) ↔ ∀ n : ℕ, ∃ x : X, (n : ℝ) < ‖u x‖ := by
  rw [isBounded_range_iff_exists_norm_le]
  push Not
  refine ⟨fun h n ↦ h n, fun h M ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt M
  obtain ⟨x, hx⟩ := h n
  exact ⟨x, hn.trans hx⟩

/-- A subset of a complex vector space containing `0` and closed under addition and complex scalar
multiplication is the underlying set of a complex submodule. -/
theorem exists_submodule_eq_of_zero_add_smul {V : Type*} [AddCommGroup V] [Module ℂ V]
    {S : Set V} (h0 : (0 : V) ∈ S) (hadd : ∀ f ∈ S, ∀ g ∈ S, f + g ∈ S)
    (hsmul : ∀ (c : ℂ) {f : V}, f ∈ S → c • f ∈ S) :
    ∃ M : Submodule ℂ V, (M : Set V) = S :=
  ⟨{ carrier := S
     zero_mem' := h0
     add_mem' := fun hf hg ↦ hadd _ hf _ hg
     smul_mem' := fun c _ hf ↦ hsmul c hf }, rfl⟩

/-- If `T : V → X → ℂ` is pointwise continuous on a complex topological vector space `V`, the set
of inputs `f` where `T f` has bounded range forms a complex linear subspace of `V`, and at least
one input has unbounded range (`hne` automatically forces `X` to be nonempty so the theorem holds
for any index type `X`), then the set of inputs where `T f` has unbounded range is a dense `Gδ`
subset of `V`. -/
theorem dense_and_isGδ_unbounded_of_subspace
    {V X : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    (T : V → X → ℂ)
    (hcont : ∀ x : X, Continuous (fun f : V ↦ T f x))
    (hsub : ∃ S : Submodule ℂ V,
      (S : Set V) = {f : V | Bornology.IsBounded (Set.range (T f))})
    (hne : {f : V | ¬ Bornology.IsBounded (Set.range (T f))}.Nonempty) :
    IsGδ {f : V | ¬ Bornology.IsBounded (Set.range (T f))} ∧
      Dense {f : V | ¬ Bornology.IsBounded (Set.range (T f))} := by
  refine ⟨?_, ?_⟩
  · have hEq : {f : V | ¬ Bornology.IsBounded (Set.range (T f))} =
        ⋂ n : ℕ, ⋃ x : X, {f : V | (n : ℝ) < ‖T f x‖} := by
      ext f
      simp [not_isBounded_range_iff_forall_nat_exists_lt]
    rw [hEq]
    refine IsGδ.iInter_of_isOpen fun n ↦ isOpen_iUnion fun x ↦ ?_
    exact isOpen_Ioi.preimage (continuous_norm.comp (hcont x))
  · obtain ⟨S, hS⟩ := hsub
    obtain ⟨f, hf⟩ := hne
    have hfS : f ∉ S := by
      rw [← SetLike.mem_coe, hS]
      exact hf
    rw [dense_iff_inter_open]
    intro U hU_open hU_ne
    by_contra hdisj
    have hU_sub : ∀ v ∈ U, v ∈ S := by
      intro v hvU
      rw [← SetLike.mem_coe, hS]
      by_contra hv_unb
      exact hdisj ⟨v, hvU, hv_unb⟩
    obtain ⟨g, hgU⟩ := hU_ne
    have hgS : g ∈ S := hU_sub g hgU
    have hinvR : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hinvC : Tendsto (fun n : ℕ ↦ (n : ℂ)⁻¹) atTop (𝓝 (0 : ℂ)) := by
      have h := (Complex.continuous_ofReal.tendsto 0).comp hinvR
      simpa [Function.comp_def] using h
    have hseq : Tendsto (fun n : ℕ ↦ g + (n : ℂ)⁻¹ • f) atTop (𝓝 g) := by
      simpa only [zero_smul, add_zero] using
        (tendsto_const_nhds (x := g)).add (hinvC.smul (tendsto_const_nhds (x := f)))
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hseq.eventually (hU_open.mem_nhds hgU))
    let N : ℕ := max N₀ 1
    have hgNU : g + (N : ℂ)⁻¹ • f ∈ U := hN₀ N (le_max_left _ _)
    have hgNS : g + (N : ℂ)⁻¹ • f ∈ S := hU_sub _ hgNU
    have hinvf : (N : ℂ)⁻¹ • f ∈ S := by
      simpa using S.sub_mem hgNS hgS
    have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp (le_max_right _ _))
    have hf_eq : (N : ℂ) • ((N : ℂ)⁻¹ • f) = f := by
      rw [smul_smul, mul_inv_cancel₀ hN_ne, one_smul]
    exact hfS (hf_eq ▸ S.smul_mem (N : ℂ) hinvf)

/-- If `T : V →ₗ[ℂ] (X → ℂ)` is a pointwise continuous complex-linear map on a complex topological
vector space `V`, and `T f` has unbounded range for at least one `f : V` (`hne` automatically
forces `X` to be nonempty so the theorem holds for any index type `X`), then the set of inputs
where `T f` has unbounded range is a dense `Gδ` subset of `V`. -/
theorem dense_and_isGδ_unbounded_of_linear
    {V X : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    (T : V →ₗ[ℂ] (X → ℂ))
    (hcont : ∀ x : X, Continuous (fun f : V ↦ T f x))
    (hne : {f : V | ¬ Bornology.IsBounded (Set.range (T f))}.Nonempty) :
    IsGδ {f : V | ¬ Bornology.IsBounded (Set.range (T f))} ∧
      Dense {f : V | ¬ Bornology.IsBounded (Set.range (T f))} := by
  refine dense_and_isGδ_unbounded_of_subspace (fun f x ↦ T f x) hcont ?_ hne
  refine exists_submodule_eq_of_zero_add_smul ?_ ?_ ?_
  · rw [Set.mem_ofPred_eq, isBounded_range_iff_exists_norm_le]
    exact ⟨0, fun x ↦ by simp⟩
  · intro f hf g hg
    rw [Set.mem_ofPred_eq, isBounded_range_iff_exists_norm_le] at hf hg ⊢
    obtain ⟨Mf, hMf⟩ := hf
    obtain ⟨Mg, hMg⟩ := hg
    refine ⟨Mf + Mg, fun x ↦ ?_⟩
    simpa only [map_add, Pi.add_apply] using (norm_add_le (T f x) (T g x)).trans
      (add_le_add (hMf x) (hMg x))
  · intro c f hf
    rw [Set.mem_ofPred_eq, isBounded_range_iff_exists_norm_le] at hf ⊢
    obtain ⟨Mf, hMf⟩ := hf
    refine ⟨‖c‖ * Mf, fun x ↦ ?_⟩
    simpa only [map_smul, Pi.smul_apply, smul_eq_mul, norm_mul] using
      mul_le_mul_of_nonneg_left (hMf x) (norm_nonneg c)

end Papers.arxiv_2111_11990
