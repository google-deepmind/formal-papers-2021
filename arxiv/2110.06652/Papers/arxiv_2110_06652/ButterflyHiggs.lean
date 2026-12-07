module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Descombes, Boris Pioline, "On the
   existence of scaling multi-centered black holes", arXiv:2110.06652 (v3),
   https://arxiv.org/abs/2110.06652, DOI: https://doi.org/10.1007/s00023-022-01185-x. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_06652.ButterflyCoulomb
public import Papers.arxiv_2110_06652.NonAbelianHiggsCuts

/-!
# Non-Abelian Higgs-Branch Counterexample on the Butterfly Quiver

This module formalizes the Section 3.3 butterfly-quiver counterexample (Section 3.3,
Equations 3.14–3.15) from Pierre Descombes and Boris Pioline, *On the existence of scaling
multi-centered black holes* (`arXiv:2110.06652v3`), refuting `CycleArrowVanishingAssumption`
(Assumption 3.3) and the stronger non-Abelian Higgs-branch cut dimension inequality
Eq. (3.14) on non-biconnected quivers. All definitions and theorems in this module
are verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2110_06652.butterflyHiggsRep`: the $d = (2, 1, 1, 1, 1)$ complex quiver
  representation of `ButterflyNode p` from Section 3.3 (Equation 3.14).
* `Papers.arxiv_2110_06652.isPotentialSolution_butterflyHiggsRep`: F-term criticality of
  `butterflyHiggsRep p α u v` whenever $\sum_k \nu(w_k) u_k = 0$ and
  $\sum_k \nu(\bar{w}_k) v_k = 0$.
* `Papers.arxiv_2110_06652.subrep_eq_bot_or_top_butterflyHiggsRep`,
  `Papers.arxiv_2110_06652.isKingStable_butterflyHiggsRep`: simplicity (no proper nonzero
  subrepresentations) and King stability of `butterflyHiggsRep p α u v` for every stability
  parameter `ζ` orthogonal to `d`.
* `Papers.arxiv_2110_06652.isDTermSolution_butterflyHiggsRep`: exact Fayet–Iliopoulos D-term
  solution at `selfStabilityZeta (ButterflyNode p) (butterflyDim p)` when
  $\|\alpha\|^2 + 2 = \sum_k \|u_k\|^2 + p = \sum_k \|v_k\|^2 + p$.
* `Papers.arxiv_2110_06652.exists_generic_selfStable_butterfly_all_nonzero`,
  `Papers.arxiv_2110_06652.not_cycleArrowVanishingAssumption_butterfly`,
  `Papers.arxiv_2110_06652.exists_butterfly_higgs_violating_cut_dim_bound`: for every $p \ge 2$,
  a generic potential `ν ∈ genericPotentialSet (ButterflyNode p)` admits a King self-stable F-term
  and D-term solution with all arrows non-vanishing, refuting Assumption 3.3
  and violating Eq. (3.14) ($2p > 1$, lines 1468–1471).

## Source correspondence

* Section 3.3 (Assumption 3.3, Eq. (3.14), Figure 9,
  lines 1463–1523).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2110_06652

open Quiver Topology
open scoped BigOperators

/-! ### 1. Arrow Maps and Definition of the Butterfly Higgs Representation (Eq. 3.14) -/

/-- Projection map $\alpha (1, 0) : \mathbb{C}^2 \to \mathbb{C}^1$ on arrow $1 \to 2$. -/
def butterflyMap12 (α : ℂ) : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ) where
  toFun x _ := α * x 0
  map_add' x y := by ext _; simp [mul_add]
  map_smul' c x := by ext _; simp [smul_eq_mul]; ring

@[simp] theorem butterflyMap12_apply (α : ℂ) (x : Fin 2 → ℂ) (r : Fin 1) :
    butterflyMap12 α x r = α * x 0 := by rfl

/-- Inclusion map $\alpha (0, 1)^T : \mathbb{C}^1 \to \mathbb{C}^2$ on arrow $3 \to 1$. -/
def butterflyMap31 (α : ℂ) : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun x r := if r = 1 then α * x 0 else 0
  map_add' x y := by
    ext r; simp only [Pi.add_apply]
    by_cases hr : r = 1 <;> simp [hr, mul_add]
  map_smul' c x := by
    ext r; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    by_cases hr : r = 1 <;> simp [hr]; ring

@[simp] theorem butterflyMap31_apply (α : ℂ) (x : Fin 1 → ℂ) (r : Fin 2) :
    butterflyMap31 α x r = if r = 1 then α * x 0 else 0 := by rfl

/-- Projection map $\alpha (0, 1) : \mathbb{C}^2 \to \mathbb{C}^1$ on arrow $1 \to 4$. -/
def butterflyMap14 (α : ℂ) : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ) where
  toFun x _ := α * x 1
  map_add' x y := by ext _; simp [mul_add]
  map_smul' c x := by ext _; simp [smul_eq_mul]; ring

@[simp] theorem butterflyMap14_apply (α : ℂ) (x : Fin 2 → ℂ) (r : Fin 1) :
    butterflyMap14 α x r = α * x 1 := by rfl

/-- Inclusion map $\alpha (1, 0)^T : \mathbb{C}^1 \to \mathbb{C}^2$ on arrow $5 \to 1$. -/
def butterflyMap51 (α : ℂ) : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun x r := if r = 0 then α * x 0 else 0
  map_add' x y := by
    ext r; simp only [Pi.add_apply]
    by_cases hr : r = 0 <;> simp [hr, mul_add]
  map_smul' c x := by
    ext r; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    by_cases hr : r = 0 <;> simp [hr]; ring

@[simp] theorem butterflyMap51_apply (α : ℂ) (x : Fin 1 → ℂ) (r : Fin 2) :
    butterflyMap51 α x r = if r = 0 then α * x 0 else 0 := by rfl

/-- The $d = (2, 1, 1, 1, 1)$ representation of `ButterflyNode p` from Section 3.3, Equation 3.14
(Figure 9), scaled on the four central arrows by `α : ℂ` and taking scalar values
`u k` on `hom23 k` and `v k` on `hom45 k`. Setting `α = 1` gives Equation 3.14 verbatim; setting
`α = Real.sqrt (p - 1)` with unit-norm `u, v` lies in the same `GL(d)`-orbit and solves the
Fayet–Iliopoulos D-term equations at `selfStabilityZeta`. -/
def butterflyHiggsRep (p : ℕ) (α : ℂ) (u v : Fin p → ℂ) :
    TauCeti.dimensionRepSpace ℂ (ButterflyNode p) (butterflyDim p) := fun i j e ↦
  if h12 : i = ButterflyNode.v1 p ∧ j = ButterflyNode.v2 p then
    h12.1 ▸ h12.2 ▸ butterflyMap12 α
  else if h23 : i = ButterflyNode.v2 p ∧ j = ButterflyNode.v3 p then
    let e' : ButterflyNode.v2 p ⟶ ButterflyNode.v3 p := h23.1 ▸ h23.2 ▸ e
    h23.1 ▸ h23.2 ▸ (u e' • LinearMap.id)
  else if h31 : i = ButterflyNode.v3 p ∧ j = ButterflyNode.v1 p then
    h31.1 ▸ h31.2 ▸ butterflyMap31 α
  else if h14 : i = ButterflyNode.v1 p ∧ j = ButterflyNode.v4 p then
    h14.1 ▸ h14.2 ▸ butterflyMap14 α
  else if h45 : i = ButterflyNode.v4 p ∧ j = ButterflyNode.v5 p then
    let e' : ButterflyNode.v4 p ⟶ ButterflyNode.v5 p := h45.1 ▸ h45.2 ▸ e
    h45.1 ▸ h45.2 ▸ (v e' • LinearMap.id)
  else if h51 : i = ButterflyNode.v5 p ∧ j = ButterflyNode.v1 p then
    h51.1 ▸ h51.2 ▸ butterflyMap51 α
  else 0

@[simp] theorem butterflyHiggsRep_hom12 (p : ℕ) (α : ℂ) (u v : Fin p → ℂ) :
    butterflyHiggsRep p α u v (ButterflyNode.v1 p) (ButterflyNode.v2 p) (ButterflyNode.hom12 p) =
      butterflyMap12 α := by
  simp [butterflyHiggsRep]; rfl

@[simp] theorem butterflyHiggsRep_hom23 {p : ℕ} (α : ℂ) (u v : Fin p → ℂ) (k : Fin p) :
    butterflyHiggsRep p α u v (ButterflyNode.v2 p) (ButterflyNode.v3 p) (ButterflyNode.hom23 k) =
      u k • LinearMap.id := by
  simp [butterflyHiggsRep]

@[simp] theorem butterflyHiggsRep_hom31 (p : ℕ) (α : ℂ) (u v : Fin p → ℂ) :
    butterflyHiggsRep p α u v (ButterflyNode.v3 p) (ButterflyNode.v1 p) (ButterflyNode.hom31 p) =
      butterflyMap31 α := by
  simp [butterflyHiggsRep]; rfl

@[simp] theorem butterflyHiggsRep_hom14 (p : ℕ) (α : ℂ) (u v : Fin p → ℂ) :
    butterflyHiggsRep p α u v (ButterflyNode.v1 p) (ButterflyNode.v4 p) (ButterflyNode.hom14 p) =
      butterflyMap14 α := by
  simp [butterflyHiggsRep]; rfl

@[simp] theorem butterflyHiggsRep_hom45 {p : ℕ} (α : ℂ) (u v : Fin p → ℂ) (k : Fin p) :
    butterflyHiggsRep p α u v (ButterflyNode.v4 p) (ButterflyNode.v5 p) (ButterflyNode.hom45 k) =
      v k • LinearMap.id := by
  simp [butterflyHiggsRep]

@[simp] theorem butterflyHiggsRep_hom51 (p : ℕ) (α : ℂ) (u v : Fin p → ℂ) :
    butterflyHiggsRep p α u v (ButterflyNode.v5 p) (ButterflyNode.v1 p) (ButterflyNode.hom51 p) =
      butterflyMap51 α := by
  simp [butterflyHiggsRep]; rfl

private theorem butterflyMap12_comp_31 (α : ℂ) :
    (butterflyMap12 α).comp (butterflyMap31 α) = 0 := by
  ext x r; fin_cases r; simp

private theorem butterflyMap14_comp_51 (α : ℂ) :
    (butterflyMap14 α).comp (butterflyMap51 α) = 0 := by
  ext x r; fin_cases r; simp

private theorem butterflyMap_ne_zero {α : ℂ} (hα : α ≠ 0) :
    butterflyMap12 α ≠ 0 ∧ butterflyMap31 α ≠ 0 ∧
      butterflyMap14 α ≠ 0 ∧ butterflyMap51 α ≠ 0 := by
  refine ⟨fun h ↦ hα ?_, fun h ↦ hα ?_, fun h ↦ hα ?_, fun h ↦ hα ?_⟩
  · simpa using congrArg (fun f ↦ f (Pi.single 0 1) 0) h
  · simpa using congrArg (fun f ↦ f (Pi.single 0 1) 1) h
  · simpa using congrArg (fun f ↦ f (Pi.single 1 1) 0) h
  · simpa using congrArg (fun f ↦ f (Pi.single 0 1) 0) h

private theorem fin1_smul_id_ne_zero {c : ℂ} (hc : c ≠ 0) :
    (c • (LinearMap.id : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ))) ≠ 0 := by
  intro h0
  have h1 : (c • (LinearMap.id : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ)))
      (Pi.single (0 : Fin 1) (1 : ℂ)) (0 : Fin 1) = 0 := by rw [h0]; rfl
  simp only [LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply, Pi.single_eq_same,
    smul_eq_mul, mul_one] at h1
  exact hc h1

/-- Every arrow of `ButterflyNode p` is non-vanishing on `butterflyHiggsRep p α u v` whenever
`α ≠ 0`, `∀ k, u k ≠ 0`, and `∀ k, v k ≠ 0`. -/
theorem forall_arrow_ne_zero_butterflyHiggsRep {p : ℕ} {α : ℂ} {u v : Fin p → ℂ}
    (hα : α ≠ 0) (hu : ∀ k, u k ≠ 0) (hv : ∀ k, v k ≠ 0)
    (a : Total (ButterflyNode p)) :
    butterflyHiggsRep p α u v a.left a.right a.hom ≠ 0 := by
  have hmaps := butterflyMap_ne_zero hα
  rcases a with ⟨⟨⟨_ | _ | _ | _ | _ | ni, hi⟩⟩, ⟨⟨_ | _ | _ | _ | _ | nj, hj⟩⟩, e⟩
  all_goals try omega
  all_goals try exact Fin.elim0 e
  · rw [ButterflyNode.eq_hom12 e]; exact butterflyHiggsRep_hom12 p α u v ▸ hmaps.1
  · rw [ButterflyNode.eq_hom14 e]; exact butterflyHiggsRep_hom14 p α u v ▸ hmaps.2.2.1
  · exact (butterflyHiggsRep_hom23 (p := p) α u v e).symm ▸ fin1_smul_id_ne_zero (hu e)
  · rw [ButterflyNode.eq_hom31 e]; exact butterflyHiggsRep_hom31 p α u v ▸ hmaps.2.1
  · exact (butterflyHiggsRep_hom45 (p := p) α u v e).symm ▸ fin1_smul_id_ne_zero (hv e)
  · rw [ButterflyNode.eq_hom51 e]; exact butterflyHiggsRep_hom51 p α u v ▸ hmaps.2.2.2

/-! ### 2. F-Term Potential Criticality -/

private theorem complPath_rightCycle_12 {p : ℕ} (k : Fin p) :
    complPath (ButterflyNode.rightCycle k)
      (by simp : (⟨ButterflyNode.v1 p, ButterflyNode.v2 p, ButterflyNode.hom12 p⟩ :
        Total (ButterflyNode p)) ∈ (ButterflyNode.rightCycle k).arrows) =
      (ButterflyNode.hom23 k).toPath.cons (ButterflyNode.hom31 p) := by
  refine (eq_complPath_of_isCycle (ButterflyNode.rightCycle k)
    (a := ⟨ButterflyNode.v1 p, ButterflyNode.v2 p, ButterflyNode.hom12 p⟩)
    (by simp) ⟨by simp, ?_⟩ fun e ↦ ?_).symm
  · rw [← map_left_toTotalList]
    have hlist : (((ButterflyNode.hom12 p).toPath.comp
        ((ButterflyNode.hom23 k).toPath.cons (ButterflyNode.hom31 p))).toTotalList.map
        Total.left) = [ButterflyNode.v1 p, ButterflyNode.v2 p, ButterflyNode.v3 p] := by
      simp [Path.toTotalList_cons, Path.toTotalList_toPath]
    rw [hlist]; simp
  · simp only [ButterflyNode.rightCycle_arrows, Path.toTotalList_comp, Path.toTotalList_cons,
      Path.toTotalList_toPath, List.mem_append, List.mem_singleton, Finset.mem_insert,
      Finset.mem_singleton]

private theorem complPath_rightCycle_23 {p : ℕ} (k : Fin p) :
    complPath (ButterflyNode.rightCycle k)
      (by simp : (⟨ButterflyNode.v2 p, ButterflyNode.v3 p, ButterflyNode.hom23 k⟩ :
        Total (ButterflyNode p)) ∈ (ButterflyNode.rightCycle k).arrows) =
      (ButterflyNode.hom31 p).toPath.cons (ButterflyNode.hom12 p) := by
  refine (eq_complPath_of_isCycle (ButterflyNode.rightCycle k)
    (a := ⟨ButterflyNode.v2 p, ButterflyNode.v3 p, ButterflyNode.hom23 k⟩)
    (by simp) ⟨by simp, ?_⟩ fun e ↦ ?_).symm
  · rw [← map_left_toTotalList]
    have hlist : (((ButterflyNode.hom23 k).toPath.comp
        ((ButterflyNode.hom31 p).toPath.cons (ButterflyNode.hom12 p))).toTotalList.map
        Total.left) = [ButterflyNode.v2 p, ButterflyNode.v3 p, ButterflyNode.v1 p] := by
      simp [Path.toTotalList_cons, Path.toTotalList_toPath]
    rw [hlist]; simp
  · simp only [ButterflyNode.rightCycle_arrows, Path.toTotalList_comp, Path.toTotalList_cons,
      Path.toTotalList_toPath, List.mem_append, List.mem_singleton, Finset.mem_insert,
      Finset.mem_singleton]
    tauto

private theorem complPath_rightCycle_31 {p : ℕ} (k : Fin p) :
    complPath (ButterflyNode.rightCycle k)
      (by simp : (⟨ButterflyNode.v3 p, ButterflyNode.v1 p, ButterflyNode.hom31 p⟩ :
        Total (ButterflyNode p)) ∈ (ButterflyNode.rightCycle k).arrows) =
      (ButterflyNode.hom12 p).toPath.cons (ButterflyNode.hom23 k) := by
  refine (eq_complPath_of_isCycle (ButterflyNode.rightCycle k)
    (a := ⟨ButterflyNode.v3 p, ButterflyNode.v1 p, ButterflyNode.hom31 p⟩)
    (by simp) ⟨by simp, ?_⟩ fun e ↦ ?_).symm
  · rw [← map_left_toTotalList]
    have hlist : (((ButterflyNode.hom31 p).toPath.comp
        ((ButterflyNode.hom12 p).toPath.cons (ButterflyNode.hom23 k))).toTotalList.map
        Total.left) = [ButterflyNode.v3 p, ButterflyNode.v1 p, ButterflyNode.v2 p] := by
      simp [Path.toTotalList_cons, Path.toTotalList_toPath]
    rw [hlist]; simp
  · simp only [ButterflyNode.rightCycle_arrows, Path.toTotalList_comp, Path.toTotalList_cons,
      Path.toTotalList_toPath, List.mem_append, List.mem_singleton, Finset.mem_insert,
      Finset.mem_singleton]
    tauto

private theorem complPath_leftCycle_14 {p : ℕ} (k : Fin p) :
    complPath (ButterflyNode.leftCycle k)
      (by simp : (⟨ButterflyNode.v1 p, ButterflyNode.v4 p, ButterflyNode.hom14 p⟩ :
        Total (ButterflyNode p)) ∈ (ButterflyNode.leftCycle k).arrows) =
      (ButterflyNode.hom45 k).toPath.cons (ButterflyNode.hom51 p) := by
  refine (eq_complPath_of_isCycle (ButterflyNode.leftCycle k)
    (a := ⟨ButterflyNode.v1 p, ButterflyNode.v4 p, ButterflyNode.hom14 p⟩)
    (by simp) ⟨by simp, ?_⟩ fun e ↦ ?_).symm
  · rw [← map_left_toTotalList]
    have hlist : (((ButterflyNode.hom14 p).toPath.comp
        ((ButterflyNode.hom45 k).toPath.cons (ButterflyNode.hom51 p))).toTotalList.map
        Total.left) = [ButterflyNode.v1 p, ButterflyNode.v4 p, ButterflyNode.v5 p] := by
      simp [Path.toTotalList_cons, Path.toTotalList_toPath]
    rw [hlist]; simp
  · simp only [ButterflyNode.leftCycle_arrows, Path.toTotalList_comp, Path.toTotalList_cons,
      Path.toTotalList_toPath, List.mem_append, List.mem_singleton, Finset.mem_insert,
      Finset.mem_singleton]

private theorem complPath_leftCycle_45 {p : ℕ} (k : Fin p) :
    complPath (ButterflyNode.leftCycle k)
      (by simp : (⟨ButterflyNode.v4 p, ButterflyNode.v5 p, ButterflyNode.hom45 k⟩ :
        Total (ButterflyNode p)) ∈ (ButterflyNode.leftCycle k).arrows) =
      (ButterflyNode.hom51 p).toPath.cons (ButterflyNode.hom14 p) := by
  refine (eq_complPath_of_isCycle (ButterflyNode.leftCycle k)
    (a := ⟨ButterflyNode.v4 p, ButterflyNode.v5 p, ButterflyNode.hom45 k⟩)
    (by simp) ⟨by simp, ?_⟩ fun e ↦ ?_).symm
  · rw [← map_left_toTotalList]
    have hlist : (((ButterflyNode.hom45 k).toPath.comp
        ((ButterflyNode.hom51 p).toPath.cons (ButterflyNode.hom14 p))).toTotalList.map
        Total.left) = [ButterflyNode.v4 p, ButterflyNode.v5 p, ButterflyNode.v1 p] := by
      simp [Path.toTotalList_cons, Path.toTotalList_toPath]
    rw [hlist]; simp
  · simp only [ButterflyNode.leftCycle_arrows, Path.toTotalList_comp, Path.toTotalList_cons,
      Path.toTotalList_toPath, List.mem_append, List.mem_singleton, Finset.mem_insert,
      Finset.mem_singleton]
    tauto

private theorem complPath_leftCycle_51 {p : ℕ} (k : Fin p) :
    complPath (ButterflyNode.leftCycle k)
      (by simp : (⟨ButterflyNode.v5 p, ButterflyNode.v1 p, ButterflyNode.hom51 p⟩ :
        Total (ButterflyNode p)) ∈ (ButterflyNode.leftCycle k).arrows) =
      (ButterflyNode.hom14 p).toPath.cons (ButterflyNode.hom45 k) := by
  refine (eq_complPath_of_isCycle (ButterflyNode.leftCycle k)
    (a := ⟨ButterflyNode.v5 p, ButterflyNode.v1 p, ButterflyNode.hom51 p⟩)
    (by simp) ⟨by simp, ?_⟩ fun e ↦ ?_).symm
  · rw [← map_left_toTotalList]
    have hlist : (((ButterflyNode.hom51 p).toPath.comp
        ((ButterflyNode.hom14 p).toPath.cons (ButterflyNode.hom45 k))).toTotalList.map
        Total.left) = [ButterflyNode.v5 p, ButterflyNode.v1 p, ButterflyNode.v4 p] := by
      simp [Path.toTotalList_cons, Path.toTotalList_toPath]
    rw [hlist]; simp
  · simp only [ButterflyNode.leftCycle_arrows, Path.toTotalList_comp, Path.toTotalList_cons,
      Path.toTotalList_toPath, List.mem_append, List.mem_singleton, Finset.mem_insert,
      Finset.mem_singleton]
    tauto

private theorem not_mem_arrows_of_ne_three {p : ℕ} {a b c d : Total (ButterflyNode p)}
    (hab : a.left ≠ b.left) (hac : a.left ≠ c.left) (had : a.left ≠ d.left) :
    a ∉ ({b, c, d} : Finset (Total (ButterflyNode p))) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨fun h ↦ hab (congrArg Total.left h), fun h ↦ hac (congrArg Total.left h),
    fun h ↦ had (congrArg Total.left h)⟩

private theorem smul_comp_id_left {R M N : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] (c : R) (f : M →ₗ[R] N) :
    f.comp (c • LinearMap.id) = c • f := by
  ext; simp

private theorem id_smul_comp {R M N : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] (c : R) (f : M →ₗ[R] N) :
    (c • (LinearMap.id : N →ₗ[R] N)).comp f = c • f := by
  ext; simp

private theorem sum_smul_zero_of_eq {ι : Type*} {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (s : Finset ι) (ν : ι → ℂ) (u : ι → ℂ) (f : M) (hu : ∑ k ∈ s, ν k * u k = 0) :
    (∑ k ∈ s, ν k • (u k • f)) = 0 := by
  have h1 : (∑ k ∈ s, ν k • (u k • f)) = (∑ k ∈ s, ν k * u k) • f := by
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun k _ ↦ smul_smul (ν k) (u k) f
  rw [h1, hu, zero_smul]

/-- `butterflyHiggsRep p α u v` satisfies the F-term equations `IsPotentialSolution ν` whenever
$\sum_{k} \nu(w_k) u_k = 0$ and $\sum_{k} \nu(\bar{w}_k) v_k = 0$ (Section 3.3, lines 1463–1467). -/
theorem isPotentialSolution_butterflyHiggsRep {p : ℕ} (ν : SimpleCycle (ButterflyNode p) → ℂ)
    (α : ℂ) {u v : Fin p → ℂ}
    (hu : ∑ k : Fin p, ν (ButterflyNode.rightCycle k) * u k = 0)
    (hv : ∑ k : Fin p, ν (ButterflyNode.leftCycle k) * v k = 0) :
    IsPotentialSolution ν (butterflyHiggsRep p α u v) := by
  let φ := butterflyHiggsRep p α u v
  intro a
  change (∑ w : SimpleCycle (ButterflyNode p), ν w • cycleDeriv w a φ) = 0
  rw [← Equiv.sum_comp (ButterflyNode.sumEquivSimpleCycle p), Fintype.sum_sum_type]
  simp only [ButterflyNode.sumEquivSimpleCycle_inl, ButterflyNode.sumEquivSimpleCycle_inr]
  rcases a with ⟨⟨⟨_ | _ | _ | _ | _ | ni, hi⟩⟩, ⟨⟨_ | _ | _ | _ | _ | nj, hj⟩⟩, e⟩
  all_goals try omega
  all_goals try exact Fin.elim0 e
  · rw [ButterflyNode.eq_hom12 e]
    change (∑ k : Fin p, ν (ButterflyNode.rightCycle k) •
        cycleDeriv (ButterflyNode.rightCycle k)
          ⟨ButterflyNode.v1 p, ButterflyNode.v2 p, ButterflyNode.hom12 p⟩ φ) +
      (∑ k : Fin p, ν (ButterflyNode.leftCycle k) •
        cycleDeriv (ButterflyNode.leftCycle k)
          ⟨ButterflyNode.v1 p, ButterflyNode.v2 p, ButterflyNode.hom12 p⟩ φ) = 0
    have hL : ∀ k : Fin p,
        cycleDeriv (ButterflyNode.leftCycle k)
          ⟨ButterflyNode.v1 p, ButterflyNode.v2 p, ButterflyNode.hom12 p⟩ φ = 0 := fun k ↦
      cycleDeriv_of_not_mem _ (fun hm ↦ by
        simp only [ButterflyNode.leftCycle_arrows, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h <;> cases h) φ
    have hR : ∀ k : Fin p,
        cycleDeriv (ButterflyNode.rightCycle k)
          ⟨ButterflyNode.v1 p, ButterflyNode.v2 p, ButterflyNode.hom12 p⟩ φ =
          u k • butterflyMap31 α := fun k ↦ by
      rw [cycleDeriv_of_mem _ (by simp) φ, complPath_rightCycle_12,
        TauCeti.RepSpace.evalPath_cons, TauCeti.RepSpace.evalPath_toPath]
      have h31 := congrArg (·.comp
        (φ (ButterflyNode.v2 p) (ButterflyNode.v3 p) (ButterflyNode.hom23 k)))
        (butterflyHiggsRep_hom31 p α u v)
      have h23 := congrArg (butterflyMap31 α).comp (butterflyHiggsRep_hom23 (p := p) α u v k)
      exact h31.trans (h23.trans (smul_comp_id_left (u k) (butterflyMap31 α)))
    refine (congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun k _ ↦ congrArg (ν (ButterflyNode.rightCycle k) • ·) (hR k))
      (Finset.sum_congr rfl fun k _ ↦ congrArg (ν (ButterflyNode.leftCycle k) • ·) (hL k))).trans ?_
    simp only [smul_zero, Finset.sum_const_zero, add_zero]
    exact sum_smul_zero_of_eq Finset.univ (fun k ↦ ν (ButterflyNode.rightCycle k)) u
      (butterflyMap31 α) hu
  · rw [ButterflyNode.eq_hom14 e]
    change (∑ k : Fin p, ν (ButterflyNode.rightCycle k) •
        cycleDeriv (ButterflyNode.rightCycle k)
          ⟨ButterflyNode.v1 p, ButterflyNode.v4 p, ButterflyNode.hom14 p⟩ φ) +
      (∑ k : Fin p, ν (ButterflyNode.leftCycle k) •
        cycleDeriv (ButterflyNode.leftCycle k)
          ⟨ButterflyNode.v1 p, ButterflyNode.v4 p, ButterflyNode.hom14 p⟩ φ) = 0
    have hR : ∀ k : Fin p,
        cycleDeriv (ButterflyNode.rightCycle k)
          ⟨ButterflyNode.v1 p, ButterflyNode.v4 p, ButterflyNode.hom14 p⟩ φ = 0 := fun k ↦
      cycleDeriv_of_not_mem _ (fun hm ↦ by
        simp only [ButterflyNode.rightCycle_arrows, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h <;> cases h) φ
    have hL : ∀ k : Fin p,
        cycleDeriv (ButterflyNode.leftCycle k)
          ⟨ButterflyNode.v1 p, ButterflyNode.v4 p, ButterflyNode.hom14 p⟩ φ =
          v k • butterflyMap51 α := fun k ↦ by
      rw [cycleDeriv_of_mem _ (by simp) φ, complPath_leftCycle_14,
        TauCeti.RepSpace.evalPath_cons, TauCeti.RepSpace.evalPath_toPath]
      have h51 := congrArg (·.comp
        (φ (ButterflyNode.v4 p) (ButterflyNode.v5 p) (ButterflyNode.hom45 k)))
        (butterflyHiggsRep_hom51 p α u v)
      have h45 := congrArg (butterflyMap51 α).comp (butterflyHiggsRep_hom45 (p := p) α u v k)
      exact h51.trans (h45.trans (smul_comp_id_left (v k) (butterflyMap51 α)))
    refine (congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun k _ ↦ congrArg (ν (ButterflyNode.rightCycle k) • ·) (hR k))
      (Finset.sum_congr rfl fun k _ ↦ congrArg (ν (ButterflyNode.leftCycle k) • ·) (hL k))).trans ?_
    simp only [smul_zero, Finset.sum_const_zero, zero_add]
    exact sum_smul_zero_of_eq Finset.univ (fun k ↦ ν (ButterflyNode.leftCycle k)) v
      (butterflyMap51 α) hv
  · change (∑ k : Fin p, ν (ButterflyNode.rightCycle k) •
        cycleDeriv (ButterflyNode.rightCycle k)
          ⟨ButterflyNode.v2 p, ButterflyNode.v3 p, ButterflyNode.hom23 e⟩ φ) +
      (∑ k : Fin p, ν (ButterflyNode.leftCycle k) •
        cycleDeriv (ButterflyNode.leftCycle k)
          ⟨ButterflyNode.v2 p, ButterflyNode.v3 p, ButterflyNode.hom23 e⟩ φ) = 0
    have hR : ∀ k : Fin p,
        cycleDeriv (ButterflyNode.rightCycle k)
          ⟨ButterflyNode.v2 p, ButterflyNode.v3 p, ButterflyNode.hom23 e⟩ φ = 0 := fun k ↦ by
      by_cases hke : k = e
      · subst hke
        rw [cycleDeriv_of_mem _ (by simp) φ, complPath_rightCycle_23,
          TauCeti.RepSpace.evalPath_cons, TauCeti.RepSpace.evalPath_toPath]
        have h12 := congrArg (·.comp
          (φ (ButterflyNode.v3 p) (ButterflyNode.v1 p) (ButterflyNode.hom31 p)))
          (butterflyHiggsRep_hom12 p α u v)
        have h31 := congrArg (butterflyMap12 α).comp (butterflyHiggsRep_hom31 p α u v)
        exact h12.trans (h31.trans (butterflyMap12_comp_31 α))
      · refine cycleDeriv_of_not_mem _ (fun hm ↦ hke ?_) φ
        simp only [ButterflyNode.rightCycle_arrows, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · cases h
        · exact (eq_of_heq (Total.mk.inj h).2.2).symm
        · cases h
    have hL : ∀ k : Fin p,
        cycleDeriv (ButterflyNode.leftCycle k)
          ⟨ButterflyNode.v2 p, ButterflyNode.v3 p, ButterflyNode.hom23 e⟩ φ = 0 := fun k ↦
      cycleDeriv_of_not_mem _ (by
        rw [ButterflyNode.leftCycle_arrows]
        exact not_mem_arrows_of_ne_three (by simp) (by simp) (by simp)) φ
    simp_rw [hR, hL, smul_zero, Finset.sum_const_zero, add_zero]
  · rw [ButterflyNode.eq_hom31 e]
    change (∑ k : Fin p, ν (ButterflyNode.rightCycle k) •
        cycleDeriv (ButterflyNode.rightCycle k)
          ⟨ButterflyNode.v3 p, ButterflyNode.v1 p, ButterflyNode.hom31 p⟩ φ) +
      (∑ k : Fin p, ν (ButterflyNode.leftCycle k) •
        cycleDeriv (ButterflyNode.leftCycle k)
          ⟨ButterflyNode.v3 p, ButterflyNode.v1 p, ButterflyNode.hom31 p⟩ φ) = 0
    have hL : ∀ k : Fin p,
        cycleDeriv (ButterflyNode.leftCycle k)
          ⟨ButterflyNode.v3 p, ButterflyNode.v1 p, ButterflyNode.hom31 p⟩ φ = 0 := fun k ↦
      cycleDeriv_of_not_mem _ (by
        rw [ButterflyNode.leftCycle_arrows]
        exact not_mem_arrows_of_ne_three (by simp) (by simp) (by simp)) φ
    have hR : ∀ k : Fin p,
        cycleDeriv (ButterflyNode.rightCycle k)
          ⟨ButterflyNode.v3 p, ButterflyNode.v1 p, ButterflyNode.hom31 p⟩ φ =
          u k • butterflyMap12 α := fun k ↦ by
      rw [cycleDeriv_of_mem _ (by simp) φ, complPath_rightCycle_31,
        TauCeti.RepSpace.evalPath_cons, TauCeti.RepSpace.evalPath_toPath]
      have h23 := congrArg (·.comp
        (φ (ButterflyNode.v1 p) (ButterflyNode.v2 p) (ButterflyNode.hom12 p)))
        (butterflyHiggsRep_hom23 (p := p) α u v k)
      have h12 := congrArg (u k • LinearMap.id).comp (butterflyHiggsRep_hom12 p α u v)
      exact h23.trans (h12.trans (id_smul_comp (u k) (butterflyMap12 α)))
    refine (congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun k _ ↦ congrArg (ν (ButterflyNode.rightCycle k) • ·) (hR k))
      (Finset.sum_congr rfl fun k _ ↦ congrArg (ν (ButterflyNode.leftCycle k) • ·) (hL k))).trans ?_
    simp only [smul_zero, Finset.sum_const_zero, add_zero]
    exact sum_smul_zero_of_eq Finset.univ (fun k ↦ ν (ButterflyNode.rightCycle k)) u
      (butterflyMap12 α) hu
  · change (∑ k : Fin p, ν (ButterflyNode.rightCycle k) •
        cycleDeriv (ButterflyNode.rightCycle k)
          ⟨ButterflyNode.v4 p, ButterflyNode.v5 p, ButterflyNode.hom45 e⟩ φ) +
      (∑ k : Fin p, ν (ButterflyNode.leftCycle k) •
        cycleDeriv (ButterflyNode.leftCycle k)
          ⟨ButterflyNode.v4 p, ButterflyNode.v5 p, ButterflyNode.hom45 e⟩ φ) = 0
    have hR : ∀ k : Fin p,
        cycleDeriv (ButterflyNode.rightCycle k)
          ⟨ButterflyNode.v4 p, ButterflyNode.v5 p, ButterflyNode.hom45 e⟩ φ = 0 := fun k ↦
      cycleDeriv_of_not_mem _ (by
        rw [ButterflyNode.rightCycle_arrows]
        exact not_mem_arrows_of_ne_three (by simp) (by simp) (by simp)) φ
    have hL : ∀ k : Fin p,
        cycleDeriv (ButterflyNode.leftCycle k)
          ⟨ButterflyNode.v4 p, ButterflyNode.v5 p, ButterflyNode.hom45 e⟩ φ = 0 := fun k ↦ by
      by_cases hke : k = e
      · subst hke
        rw [cycleDeriv_of_mem _ (by simp) φ, complPath_leftCycle_45,
          TauCeti.RepSpace.evalPath_cons, TauCeti.RepSpace.evalPath_toPath]
        have h14 := congrArg (·.comp
          (φ (ButterflyNode.v5 p) (ButterflyNode.v1 p) (ButterflyNode.hom51 p)))
          (butterflyHiggsRep_hom14 p α u v)
        have h51 := congrArg (butterflyMap14 α).comp (butterflyHiggsRep_hom51 p α u v)
        exact h14.trans (h51.trans (butterflyMap14_comp_51 α))
      · refine cycleDeriv_of_not_mem _ (fun hm ↦ hke ?_) φ
        simp only [ButterflyNode.leftCycle_arrows, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · cases h
        · exact (eq_of_heq (Total.mk.inj h).2.2).symm
        · cases h
    simp_rw [hR, hL, smul_zero, Finset.sum_const_zero, add_zero]
  · rw [ButterflyNode.eq_hom51 e]
    change (∑ k : Fin p, ν (ButterflyNode.rightCycle k) •
        cycleDeriv (ButterflyNode.rightCycle k)
          ⟨ButterflyNode.v5 p, ButterflyNode.v1 p, ButterflyNode.hom51 p⟩ φ) +
      (∑ k : Fin p, ν (ButterflyNode.leftCycle k) •
        cycleDeriv (ButterflyNode.leftCycle k)
          ⟨ButterflyNode.v5 p, ButterflyNode.v1 p, ButterflyNode.hom51 p⟩ φ) = 0
    have hR : ∀ k : Fin p,
        cycleDeriv (ButterflyNode.rightCycle k)
          ⟨ButterflyNode.v5 p, ButterflyNode.v1 p, ButterflyNode.hom51 p⟩ φ = 0 := fun k ↦
      cycleDeriv_of_not_mem _ (by
        rw [ButterflyNode.rightCycle_arrows]
        exact not_mem_arrows_of_ne_three (by simp) (by simp) (by simp)) φ
    have hL : ∀ k : Fin p,
        cycleDeriv (ButterflyNode.leftCycle k)
          ⟨ButterflyNode.v5 p, ButterflyNode.v1 p, ButterflyNode.hom51 p⟩ φ =
          v k • butterflyMap14 α := fun k ↦ by
      rw [cycleDeriv_of_mem _ (by simp) φ, complPath_leftCycle_51,
        TauCeti.RepSpace.evalPath_cons, TauCeti.RepSpace.evalPath_toPath]
      have h45 := congrArg (·.comp
        (φ (ButterflyNode.v1 p) (ButterflyNode.v4 p) (ButterflyNode.hom14 p)))
        (butterflyHiggsRep_hom45 (p := p) α u v k)
      have h14 := congrArg (v k • LinearMap.id).comp (butterflyHiggsRep_hom14 p α u v)
      exact h45.trans (h14.trans (id_smul_comp (v k) (butterflyMap14 α)))
    refine (congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun k _ ↦ congrArg (ν (ButterflyNode.rightCycle k) • ·) (hR k))
      (Finset.sum_congr rfl fun k _ ↦ congrArg (ν (ButterflyNode.leftCycle k) • ·) (hL k))).trans ?_
    simp only [smul_zero, Finset.sum_const_zero, zero_add]
    exact sum_smul_zero_of_eq Finset.univ (fun k ↦ ν (ButterflyNode.leftCycle k)) v
      (butterflyMap14 α) hv

/-! ### 3. Simplicity and King Stability (Section 3.3) -/

private theorem subrep_step_butterfly {V : Type*} [Quiver V] {d : V → ℕ}
    (φ : TauCeti.dimensionRepSpace ℂ V d)
    (N : TauCeti.QuiverSubrep φ.toQuiverRep) {x y : V} (e : x ⟶ y) {z : Fin (d x) → ℂ}
    (hz : z ∈ N.toSubmodule x) : φ x y e z ∈ N.toSubmodule y := by
  have hm := N.map_mem e.toPath hz
  have h1 : (φ.toQuiverRep.map e.toPath) z =
      TauCeti.QuiverRep.mapₗ ℂ V φ.toQuiverRep e.toPath z := rfl
  rw [h1, TauCeti.RepSpace.mapₗ_toQuiverRep, TauCeti.RepSpace.evalPath_toPath] at hm
  exact hm

private theorem submodule_fin1_top_of_mem {S : Submodule ℂ (Fin 1 → ℂ)}
    (h1 : Pi.single (0 : Fin 1) (1 : ℂ) ∈ S) : S = ⊤ := by
  rw [eq_top_iff]
  intro w _
  have hw : w = w 0 • Pi.single (0 : Fin 1) (1 : ℂ) := by ext r; fin_cases r; simp
  rw [hw]; exact S.smul_mem (w 0) h1

private theorem submodule_fin2_top_of_mem {S : Submodule ℂ (Fin 2 → ℂ)}
    (h0 : Pi.single (0 : Fin 2) (1 : ℂ) ∈ S)
    (h1 : Pi.single (1 : Fin 2) (1 : ℂ) ∈ S) : S = ⊤ := by
  rw [eq_top_iff]
  intro w _
  have hw : w = w 0 • Pi.single (0 : Fin 2) (1 : ℂ) + w 1 • Pi.single (1 : Fin 2) (1 : ℂ) := by
    ext r; fin_cases r <;> simp
  rw [hw]; exact S.add_mem (S.smul_mem (w 0) h0) (S.smul_mem (w 1) h1)

private theorem smul_mem_eq_of_eq {m : ℕ} {S : Submodule ℂ (Fin m → ℂ)} {a : ℂ} (ha : a ≠ 0)
    {v w : Fin m → ℂ} (hv : v ∈ S) (hvw : v = a • w) : w ∈ S := by
  have h1 : a⁻¹ • v ∈ S := S.smul_mem a⁻¹ hv
  rw [hvw, smul_smul, inv_mul_cancel₀ ha, one_smul] at h1
  exact h1

private theorem butterflyMap12_single0 (α : ℂ) :
    butterflyMap12 α (Pi.single (0 : Fin 2) (1 : ℂ)) = α • Pi.single (0 : Fin 1) (1 : ℂ) := by
  ext r; fin_cases r; simp [butterflyMap12_apply]

private theorem butterflyMap31_single0 (α : ℂ) :
    butterflyMap31 α (Pi.single (0 : Fin 1) (1 : ℂ)) = α • Pi.single (1 : Fin 2) (1 : ℂ) := by
  ext r; fin_cases r <;> simp [butterflyMap31_apply]

private theorem butterflyMap14_single1 (α : ℂ) :
    butterflyMap14 α (Pi.single (1 : Fin 2) (1 : ℂ)) = α • Pi.single (0 : Fin 1) (1 : ℂ) := by
  ext r; fin_cases r; simp [butterflyMap14_apply]

private theorem butterflyMap51_single0 (α : ℂ) :
    butterflyMap51 α (Pi.single (0 : Fin 1) (1 : ℂ)) = α • Pi.single (0 : Fin 2) (1 : ℂ) := by
  ext r; fin_cases r <;> simp [butterflyMap51_apply]

private theorem butterflyMap12_eval (α : ℂ) (x : Fin 2 → ℂ) :
    butterflyMap12 α x = (α * x (0 : Fin 2)) • Pi.single (0 : Fin 1) (1 : ℂ) := by
  ext r; fin_cases r; simp [butterflyMap12_apply]

private theorem butterflyMap14_eval (α : ℂ) (x : Fin 2 → ℂ) :
    butterflyMap14 α x = (α * x (1 : Fin 2)) • Pi.single (0 : Fin 1) (1 : ℂ) := by
  ext r; fin_cases r; simp [butterflyMap14_apply]

private theorem fin1_eq_smul_single (x : Fin 1 → ℂ) :
    x = x (0 : Fin 1) • Pi.single (0 : Fin 1) (1 : ℂ) := by
  ext r; fin_cases r; simp

/-- Simplicity of `butterflyHiggsRep p α u v` (Figure 9, line 1467): whenever `α ≠ 0`,
`∃ k, u k ≠ 0`, and `∃ l, v l ≠ 0`, every nonzero vector generates the entire representation, so
the only subrepresentations are `⊥` and `⊤`. -/
theorem subrep_eq_bot_or_top_butterflyHiggsRep {p : ℕ} {α : ℂ} {u v : Fin p → ℂ}
    (hα : α ≠ 0) (hu : ∃ k, u k ≠ 0) (hv : ∃ l, v l ≠ 0)
    (N : TauCeti.QuiverSubrep (butterflyHiggsRep p α u v).toQuiverRep) :
    N = ⊥ ∨ N = ⊤ := by
  obtain ⟨k₀, hk₀⟩ := hu
  obtain ⟨l₀, hl₀⟩ := hv
  let φ := butterflyHiggsRep p α u v
  by_cases hbot : N = ⊥
  · exact Or.inl hbot
  · refine Or.inr ?_
    have hex_nz : ∃ (i : ButterflyNode p) (x : Fin (butterflyDim p i) → ℂ),
        x ∈ N.toSubmodule i ∧ x ≠ 0 := by
      by_contra hnone; push Not at hnone; apply hbot
      ext i x; simp only [TauCeti.QuiverSubrep.toSubmodule_bot, Submodule.mem_bot]
      exact ⟨fun hx ↦ hnone i x hx, fun h0 ↦ h0.symm ▸ (N.toSubmodule i).zero_mem⟩
    have step12 : Pi.single (0 : Fin 2) (1 : ℂ) ∈ N.toSubmodule (ButterflyNode.v1 p) →
        Pi.single (0 : Fin 1) (1 : ℂ) ∈ N.toSubmodule (ButterflyNode.v2 p) := fun h ↦ by
      have hm := subrep_step_butterfly φ N (ButterflyNode.hom12 p) h
      have hmap : φ (ButterflyNode.v1 p) (ButterflyNode.v2 p) (ButterflyNode.hom12 p)
          (Pi.single (0 : Fin 2) (1 : ℂ)) = α • Pi.single (0 : Fin 1) (1 : ℂ) :=
        (congrArg (fun f ↦ f (Pi.single (0 : Fin 2) (1 : ℂ)))
          (butterflyHiggsRep_hom12 p α u v)).trans (butterflyMap12_single0 α)
      exact smul_mem_eq_of_eq hα hm hmap
    have step23 : Pi.single (0 : Fin 1) (1 : ℂ) ∈ N.toSubmodule (ButterflyNode.v2 p) →
        Pi.single (0 : Fin 1) (1 : ℂ) ∈ N.toSubmodule (ButterflyNode.v3 p) := fun h ↦ by
      have hm := subrep_step_butterfly φ N (ButterflyNode.hom23 k₀) h
      have hmap : φ (ButterflyNode.v2 p) (ButterflyNode.v3 p) (ButterflyNode.hom23 k₀)
          (Pi.single (0 : Fin 1) (1 : ℂ)) = u k₀ • Pi.single (0 : Fin 1) (1 : ℂ) := by
        have h1 : φ (ButterflyNode.v2 p) (ButterflyNode.v3 p) (ButterflyNode.hom23 k₀) =
            u k₀ • LinearMap.id := butterflyHiggsRep_hom23 α u v k₀
        rw [h1]; rfl
      exact smul_mem_eq_of_eq hk₀ hm hmap
    have step31 : Pi.single (0 : Fin 1) (1 : ℂ) ∈ N.toSubmodule (ButterflyNode.v3 p) →
        Pi.single (1 : Fin 2) (1 : ℂ) ∈ N.toSubmodule (ButterflyNode.v1 p) := fun h ↦ by
      have hm := subrep_step_butterfly φ N (ButterflyNode.hom31 p) h
      have hmap : φ (ButterflyNode.v3 p) (ButterflyNode.v1 p) (ButterflyNode.hom31 p)
          (Pi.single (0 : Fin 1) (1 : ℂ)) = α • Pi.single (1 : Fin 2) (1 : ℂ) :=
        (congrArg (fun f ↦ f (Pi.single (0 : Fin 1) (1 : ℂ)))
          (butterflyHiggsRep_hom31 p α u v)).trans (butterflyMap31_single0 α)
      exact smul_mem_eq_of_eq hα hm hmap
    have step14 : Pi.single (1 : Fin 2) (1 : ℂ) ∈ N.toSubmodule (ButterflyNode.v1 p) →
        Pi.single (0 : Fin 1) (1 : ℂ) ∈ N.toSubmodule (ButterflyNode.v4 p) := fun h ↦ by
      have hm := subrep_step_butterfly φ N (ButterflyNode.hom14 p) h
      have hmap : φ (ButterflyNode.v1 p) (ButterflyNode.v4 p) (ButterflyNode.hom14 p)
          (Pi.single (1 : Fin 2) (1 : ℂ)) = α • Pi.single (0 : Fin 1) (1 : ℂ) :=
        (congrArg (fun f ↦ f (Pi.single (1 : Fin 2) (1 : ℂ)))
          (butterflyHiggsRep_hom14 p α u v)).trans (butterflyMap14_single1 α)
      exact smul_mem_eq_of_eq hα hm hmap
    have step45 : Pi.single (0 : Fin 1) (1 : ℂ) ∈ N.toSubmodule (ButterflyNode.v4 p) →
        Pi.single (0 : Fin 1) (1 : ℂ) ∈ N.toSubmodule (ButterflyNode.v5 p) := fun h ↦ by
      have hm := subrep_step_butterfly φ N (ButterflyNode.hom45 l₀) h
      have hmap : φ (ButterflyNode.v4 p) (ButterflyNode.v5 p) (ButterflyNode.hom45 l₀)
          (Pi.single (0 : Fin 1) (1 : ℂ)) = v l₀ • Pi.single (0 : Fin 1) (1 : ℂ) := by
        have h1 : φ (ButterflyNode.v4 p) (ButterflyNode.v5 p) (ButterflyNode.hom45 l₀) =
            v l₀ • LinearMap.id := butterflyHiggsRep_hom45 α u v l₀
        rw [h1]; rfl
      exact smul_mem_eq_of_eq hl₀ hm hmap
    have step51 : Pi.single (0 : Fin 1) (1 : ℂ) ∈ N.toSubmodule (ButterflyNode.v5 p) →
        Pi.single (0 : Fin 2) (1 : ℂ) ∈ N.toSubmodule (ButterflyNode.v1 p) := fun h ↦ by
      have hm := subrep_step_butterfly φ N (ButterflyNode.hom51 p) h
      have hmap : φ (ButterflyNode.v5 p) (ButterflyNode.v1 p) (ButterflyNode.hom51 p)
          (Pi.single (0 : Fin 1) (1 : ℂ)) = α • Pi.single (0 : Fin 2) (1 : ℂ) :=
        (congrArg (fun f ↦ f (Pi.single (0 : Fin 1) (1 : ℂ)))
          (butterflyHiggsRep_hom51 p α u v)).trans (butterflyMap51_single0 α)
      exact smul_mem_eq_of_eq hα hm hmap
    have seed : Pi.single (0 : Fin 2) (1 : ℂ) ∈ N.toSubmodule (ButterflyNode.v1 p) := by
      obtain ⟨i, x, hx, hnz⟩ := hex_nz
      rcases i with ⟨i⟩
      have case0 : i = 0 →
          Pi.single (0 : Fin 2) (1 : ℂ) ∈ N.toSubmodule (ButterflyNode.v1 p) := by
        rintro rfl
        have hx' : (x : Fin 2 → ℂ) ∈ N.toSubmodule (ButterflyNode.v1 p) := hx
        by_cases hx0 : x (0 : Fin 2) ≠ 0
        · have hm := subrep_step_butterfly φ N (ButterflyNode.hom12 p) hx'
          have hmap : φ (ButterflyNode.v1 p) (ButterflyNode.v2 p) (ButterflyNode.hom12 p) x =
              (α * x (0 : Fin 2)) • Pi.single (0 : Fin 1) (1 : ℂ) :=
            (congrArg (fun f ↦ f x) (butterflyHiggsRep_hom12 p α u v)).trans
              (butterflyMap12_eval α x)
          have hv2 : Pi.single (0 : Fin 1) (1 : ℂ) ∈ N.toSubmodule (ButterflyNode.v2 p) :=
            smul_mem_eq_of_eq (mul_ne_zero hα hx0) hm hmap
          exact step51 (step45 (step14 (step31 (step23 hv2))))
        · push Not at hx0
          have hx1 : x (1 : Fin 2) ≠ 0 := fun hx1 ↦
            hnz (funext fun r ↦ by fin_cases r <;> [exact hx0; exact hx1])
          have hm := subrep_step_butterfly φ N (ButterflyNode.hom14 p) hx'
          have hmap : φ (ButterflyNode.v1 p) (ButterflyNode.v4 p) (ButterflyNode.hom14 p) x =
              (α * x (1 : Fin 2)) • Pi.single (0 : Fin 1) (1 : ℂ) :=
            (congrArg (fun f ↦ f x) (butterflyHiggsRep_hom14 p α u v)).trans
              (butterflyMap14_eval α x)
          have hv4 : Pi.single (0 : Fin 1) (1 : ℂ) ∈ N.toSubmodule (ButterflyNode.v4 p) :=
            smul_mem_eq_of_eq (mul_ne_zero hα hx1) hm hmap
          exact step51 (step45 hv4)
      have case1 : i = 1 → Pi.single (0 : Fin 1) (1 : ℂ) ∈ N.toSubmodule (ButterflyNode.v2 p) := by
        rintro rfl
        let x' : Fin 1 → ℂ := x
        have hx' : x' ∈ N.toSubmodule (ButterflyNode.v2 p) := hx
        have hx0 : x' (0 : Fin 1) ≠ 0 := fun h0 ↦ hnz (funext fun r ↦ by fin_cases r; exact h0)
        exact smul_mem_eq_of_eq hx0 hx' (fin1_eq_smul_single x')
      have case2 : i = 2 → Pi.single (0 : Fin 1) (1 : ℂ) ∈ N.toSubmodule (ButterflyNode.v3 p) := by
        rintro rfl
        let x' : Fin 1 → ℂ := x
        have hx' : x' ∈ N.toSubmodule (ButterflyNode.v3 p) := hx
        have hx0 : x' (0 : Fin 1) ≠ 0 := fun h0 ↦ hnz (funext fun r ↦ by fin_cases r; exact h0)
        exact smul_mem_eq_of_eq hx0 hx' (fin1_eq_smul_single x')
      have case3 : i = 3 → Pi.single (0 : Fin 1) (1 : ℂ) ∈ N.toSubmodule (ButterflyNode.v4 p) := by
        rintro rfl
        let x' : Fin 1 → ℂ := x
        have hx' : x' ∈ N.toSubmodule (ButterflyNode.v4 p) := hx
        have hx0 : x' (0 : Fin 1) ≠ 0 := fun h0 ↦ hnz (funext fun r ↦ by fin_cases r; exact h0)
        exact smul_mem_eq_of_eq hx0 hx' (fin1_eq_smul_single x')
      have case4 : i = 4 → Pi.single (0 : Fin 1) (1 : ℂ) ∈ N.toSubmodule (ButterflyNode.v5 p) := by
        rintro rfl
        let x' : Fin 1 → ℂ := x
        have hx' : x' ∈ N.toSubmodule (ButterflyNode.v5 p) := hx
        have hx0 : x' (0 : Fin 1) ≠ 0 := fun h0 ↦ hnz (funext fun r ↦ by fin_cases r; exact h0)
        exact smul_mem_eq_of_eq hx0 hx' (fin1_eq_smul_single x')
      rcases i with ⟨_ | _ | _ | _ | _ | ni, hi⟩
      · exact case0 rfl
      · exact step51 (step45 (step14 (step31 (step23 (case1 rfl)))))
      · exact step51 (step45 (step14 (step31 (case2 rfl))))
      · exact step51 (step45 (case3 rfl))
      · exact step51 (case4 rfl)
      · omega
    have he0 := seed
    have hv2 := step12 he0
    have hv3 := step23 hv2
    have he1 := step31 hv3
    have hv4 := step14 he1
    have hv5 := step45 hv4
    apply TauCeti.QuiverSubrep.ext; rintro ⟨i⟩
    rcases i with ⟨_ | _ | _ | _ | _ | ni, hi⟩
    · exact submodule_fin2_top_of_mem he0 he1
    · exact submodule_fin1_top_of_mem hv2
    · exact submodule_fin1_top_of_mem hv3
    · exact submodule_fin1_top_of_mem hv4
    · exact submodule_fin1_top_of_mem hv5
    · omega

/-- King stability of `butterflyHiggsRep p α u v` for any stability parameter `ζ` with
`kingPairing ζ ⊤ = 0` (in particular `selfStabilityZeta`, Section 3.3, line 1467). -/
theorem isKingStable_butterflyHiggsRep {p : ℕ} {α : ℂ} {u v : Fin p → ℂ}
    (hα : α ≠ 0) (hu : ∃ k, u k ≠ 0) (hv : ∃ l, v l ≠ 0)
    {ζ : ButterflyNode p → ℝ}
    (hζ : TauCeti.kingPairing ζ
      (⊤ : TauCeti.QuiverSubrep (butterflyHiggsRep p α u v).toQuiverRep) = 0) :
    TauCeti.IsKingStable ζ (butterflyHiggsRep p α u v).toQuiverRep := by
  rw [TauCeti.isKingStable_iff]
  have hpos : 0 < (⊤ : TauCeti.QuiverSubrep (butterflyHiggsRep p α u v).toQuiverRep).totalDim := by
    rw [TauCeti.QuiverSubrep.totalDim_top]
    simp_rw [dimVector_toQuiverRep]
    exact Finset.sum_pos (fun i _ ↦ one_le_butterflyDim p i) Finset.univ_nonempty
  refine ⟨hpos, hζ, fun N hbot htop ↦ ?_⟩
  rcases subrep_eq_bot_or_top_butterflyHiggsRep hα hu hv N with rfl | rfl
  · exact (hbot.ne rfl).elim
  · exact (htop.ne rfl).elim

/-! ### 4. Fayet–Iliopoulos D-Term Solution at Self-Stability -/

private theorem selfStabilityZeta_butterfly (p : ℕ) (i : Fin 5) :
    selfStabilityZeta (ButterflyNode p) (butterflyDim p) ⟨i⟩ =
      match i with
      | 0 => 0 | 1 => 2 - (p : ℝ) | 2 => (p : ℝ) - 2
      | 3 => 2 - (p : ℝ) | 4 => (p : ℝ) - 2 := by
  rw [selfStabilityZeta_apply, ButterflyNode.sum_total, ButterflyNode.sum_total]
  fin_cases i <;> simp

private theorem arrowAdjoint_eq_toLin' {m n : ℕ} (f : (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ)) :
    arrowAdjoint f = Matrix.toLin' (LinearMap.toMatrix' f).conjTranspose := rfl

private theorem mul_conj_eq_normSq_coe (α : ℂ) : starRingEnd ℂ α * α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private theorem conj_mul_eq_normSq_coe (α : ℂ) : α * starRingEnd ℂ α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, mul_conj_eq_normSq_coe]

private theorem adjoint_comp_map12_add_map14 (α : ℂ) :
    (arrowAdjoint (butterflyMap12 α)).comp (butterflyMap12 α) +
      (arrowAdjoint (butterflyMap14 α)).comp (butterflyMap14 α) =
      ((‖α‖ ^ 2 : ℝ) : ℂ) • LinearMap.id := by
  apply LinearMap.toMatrix'.injective
  rw [map_add, map_smul, LinearMap.toMatrix'_id, arrowAdjoint_eq_toLin', arrowAdjoint_eq_toLin',
    ← Matrix.toLin'_toMatrix' (butterflyMap12 α), ← Matrix.toLin'_mul,
    ← Matrix.toLin'_toMatrix' (butterflyMap14 α), ← Matrix.toLin'_mul,
    LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_toLin',
    LinearMap.toMatrix'_toLin']
  ext r s; fin_cases r <;> fin_cases s <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, LinearMap.toMatrix'_apply,
      mul_conj_eq_normSq_coe]

private theorem map51_add_map31_comp_adjoint (α : ℂ) :
    (butterflyMap31 α).comp (arrowAdjoint (butterflyMap31 α)) +
      (butterflyMap51 α).comp (arrowAdjoint (butterflyMap51 α)) =
      ((‖α‖ ^ 2 : ℝ) : ℂ) • LinearMap.id := by
  apply LinearMap.toMatrix'.injective
  rw [map_add, map_smul, LinearMap.toMatrix'_id, arrowAdjoint_eq_toLin', arrowAdjoint_eq_toLin',
    ← Matrix.toLin'_toMatrix' (butterflyMap31 α), ← Matrix.toLin'_mul,
    ← Matrix.toLin'_toMatrix' (butterflyMap51 α), ← Matrix.toLin'_mul,
    LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_toLin',
    LinearMap.toMatrix'_toLin']
  ext r s; fin_cases r <;> fin_cases s <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, LinearMap.toMatrix'_apply,
      conj_mul_eq_normSq_coe]

private theorem map12_comp_adjoint (α : ℂ) :
    (butterflyMap12 α).comp (arrowAdjoint (butterflyMap12 α)) =
      ((‖α‖ ^ 2 : ℝ) : ℂ) • LinearMap.id := by
  apply LinearMap.toMatrix'.injective
  rw [map_smul, LinearMap.toMatrix'_id, arrowAdjoint_eq_toLin',
    ← Matrix.toLin'_toMatrix' (butterflyMap12 α), ← Matrix.toLin'_mul,
    LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_toLin']
  ext r s; fin_cases r; fin_cases s
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, LinearMap.toMatrix'_apply,
    conj_mul_eq_normSq_coe]

private theorem map14_comp_adjoint (α : ℂ) :
    (butterflyMap14 α).comp (arrowAdjoint (butterflyMap14 α)) =
      ((‖α‖ ^ 2 : ℝ) : ℂ) • LinearMap.id := by
  apply LinearMap.toMatrix'.injective
  rw [map_smul, LinearMap.toMatrix'_id, arrowAdjoint_eq_toLin',
    ← Matrix.toLin'_toMatrix' (butterflyMap14 α), ← Matrix.toLin'_mul,
    LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_toLin']
  ext r s; fin_cases r; fin_cases s
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, LinearMap.toMatrix'_apply,
    conj_mul_eq_normSq_coe]

private theorem adjoint_comp_map31 (α : ℂ) :
    (arrowAdjoint (butterflyMap31 α)).comp (butterflyMap31 α) =
      ((‖α‖ ^ 2 : ℝ) : ℂ) • LinearMap.id := by
  apply LinearMap.toMatrix'.injective
  rw [map_smul, LinearMap.toMatrix'_id, arrowAdjoint_eq_toLin',
    ← Matrix.toLin'_toMatrix' (butterflyMap31 α), ← Matrix.toLin'_mul,
    LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_toLin']
  ext r s; fin_cases r; fin_cases s
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, LinearMap.toMatrix'_apply,
    mul_conj_eq_normSq_coe]

private theorem adjoint_comp_map51 (α : ℂ) :
    (arrowAdjoint (butterflyMap51 α)).comp (butterflyMap51 α) =
      ((‖α‖ ^ 2 : ℝ) : ℂ) • LinearMap.id := by
  apply LinearMap.toMatrix'.injective
  rw [map_smul, LinearMap.toMatrix'_id, arrowAdjoint_eq_toLin',
    ← Matrix.toLin'_toMatrix' (butterflyMap51 α), ← Matrix.toLin'_mul,
    LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_toLin']
  ext r s; fin_cases r; fin_cases s
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, LinearMap.toMatrix'_apply,
    mul_conj_eq_normSq_coe]

private theorem adjoint_comp_scalar_id (c : ℂ) :
    (arrowAdjoint (c • (LinearMap.id : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ)))).comp (c • LinearMap.id) =
      ((‖c‖ ^ 2 : ℝ) : ℂ) • LinearMap.id ∧
    (c • (LinearMap.id : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ))).comp (arrowAdjoint (c • LinearMap.id)) =
      ((‖c‖ ^ 2 : ℝ) : ℂ) • LinearMap.id := by
  constructor
  · apply LinearMap.toMatrix'.injective
    rw [map_smul, LinearMap.toMatrix'_id, arrowAdjoint_eq_toLin',
      ← Matrix.toLin'_toMatrix' (c • LinearMap.id), ← Matrix.toLin'_mul,
      LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_toLin']
    ext r s; fin_cases r; fin_cases s
    simp [Matrix.mul_apply, mul_conj_eq_normSq_coe]
  · apply LinearMap.toMatrix'.injective
    rw [map_smul, LinearMap.toMatrix'_id, arrowAdjoint_eq_toLin',
      ← Matrix.toLin'_toMatrix' (c • LinearMap.id), ← Matrix.toLin'_mul,
      LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_toLin']
    ext r s; fin_cases r; fin_cases s
    simp [Matrix.mul_apply, conj_mul_eq_normSq_coe]

private theorem dterm_butterfly_v1 {p : ℕ} (inst : DecidableEq (ButterflyNode p))
    (α : ℂ) (u v : Fin p → ℂ) :
    (∑ a : Total (ButterflyNode p), if h : a.left = ButterflyNode.v1 p then
      h ▸ (arrowAdjoint (butterflyHiggsRep p α u v a.left a.right a.hom)).comp
        (butterflyHiggsRep p α u v a.left a.right a.hom) else 0) -
    (∑ a : Total (ButterflyNode p), if h : a.right = ButterflyNode.v1 p then
      h ▸ (butterflyHiggsRep p α u v a.left a.right a.hom).comp
        (arrowAdjoint (butterflyHiggsRep p α u v a.left a.right a.hom)) else 0) =
    ((selfStabilityZeta (ButterflyNode p) (butterflyDim p) (ButterflyNode.v1 p) : ℝ) : ℂ) •
      LinearMap.id := by
  have hL := ButterflyNode.sum_total (p := p) (fun a : Total (ButterflyNode p) ↦
    if h : a.left = ButterflyNode.v1 p then
      h ▸ (arrowAdjoint (butterflyHiggsRep p α u v a.left a.right a.hom)).comp
        (butterflyHiggsRep p α u v a.left a.right a.hom) else 0)
  have hR := ButterflyNode.sum_total (p := p) (fun a : Total (ButterflyNode p) ↦
    if h : a.right = ButterflyNode.v1 p then
      h ▸ (butterflyHiggsRep p α u v a.left a.right a.hom).comp
        (arrowAdjoint (butterflyHiggsRep p α u v a.left a.right a.hom)) else 0)
  refine (congrArg₂ (· - ·) hL hR).trans ?_
  rw [selfStabilityZeta_butterfly p 0]
  simp only [ButterflyNode.mk_eq_mk, Fin.isValue, one_ne_zero,
    (by decide : (2 : Fin 5) ≠ 0), (by decide : (3 : Fin 5) ≠ 0),
    (by decide : (4 : Fin 5) ≠ 0), ↓reduceDIte, Finset.sum_const_zero, add_zero, zero_add,
    Complex.ofReal_zero, zero_smul]
  change ((arrowAdjoint (butterflyHiggsRep p α u v (ButterflyNode.v1 p) (ButterflyNode.v2 p)
      (ButterflyNode.hom12 p))).comp
      (butterflyHiggsRep p α u v (ButterflyNode.v1 p) (ButterflyNode.v2 p)
        (ButterflyNode.hom12 p)) +
    (arrowAdjoint (butterflyHiggsRep p α u v (ButterflyNode.v1 p) (ButterflyNode.v4 p)
      (ButterflyNode.hom14 p))).comp
      (butterflyHiggsRep p α u v (ButterflyNode.v1 p) (ButterflyNode.v4 p)
        (ButterflyNode.hom14 p))) -
    ((butterflyHiggsRep p α u v (ButterflyNode.v3 p) (ButterflyNode.v1 p)
      (ButterflyNode.hom31 p)).comp
      (arrowAdjoint (butterflyHiggsRep p α u v (ButterflyNode.v3 p) (ButterflyNode.v1 p)
        (ButterflyNode.hom31 p))) +
    (butterflyHiggsRep p α u v (ButterflyNode.v5 p) (ButterflyNode.v1 p)
      (ButterflyNode.hom51 p)).comp
      (arrowAdjoint (butterflyHiggsRep p α u v (ButterflyNode.v5 p) (ButterflyNode.v1 p)
        (ButterflyNode.hom51 p)))) = 0
  simp only [butterflyHiggsRep_hom12, butterflyHiggsRep_hom14, butterflyHiggsRep_hom31,
    butterflyHiggsRep_hom51]
  have hid : ((arrowAdjoint (butterflyMap12 α)).comp (butterflyMap12 α) +
      (arrowAdjoint (butterflyMap14 α)).comp (butterflyMap14 α)) -
      ((butterflyMap31 α).comp (arrowAdjoint (butterflyMap31 α)) +
      (butterflyMap51 α).comp (arrowAdjoint (butterflyMap51 α))) = 0 := by
    rw [adjoint_comp_map12_add_map14, map51_add_map31_comp_adjoint, sub_self]
  exact hid

private theorem dterm_butterfly_v2 {p : ℕ} (inst : DecidableEq (ButterflyNode p))
    (α : ℂ) (u v : Fin p → ℂ)
    (hu : ‖α‖ ^ 2 + 2 = (∑ k : Fin p, ‖u k‖ ^ 2) + p) :
    (∑ a : Total (ButterflyNode p), if h : a.left = ButterflyNode.v2 p then
      h ▸ (arrowAdjoint (butterflyHiggsRep p α u v a.left a.right a.hom)).comp
        (butterflyHiggsRep p α u v a.left a.right a.hom) else 0) -
    (∑ a : Total (ButterflyNode p), if h : a.right = ButterflyNode.v2 p then
      h ▸ (butterflyHiggsRep p α u v a.left a.right a.hom).comp
        (arrowAdjoint (butterflyHiggsRep p α u v a.left a.right a.hom)) else 0) =
    ((selfStabilityZeta (ButterflyNode p) (butterflyDim p) (ButterflyNode.v2 p) : ℝ) : ℂ) •
      LinearMap.id := by
  have hL := ButterflyNode.sum_total (p := p) (fun a : Total (ButterflyNode p) ↦
    if h : a.left = ButterflyNode.v2 p then
      h ▸ (arrowAdjoint (butterflyHiggsRep p α u v a.left a.right a.hom)).comp
        (butterflyHiggsRep p α u v a.left a.right a.hom) else 0)
  have hR := ButterflyNode.sum_total (p := p) (fun a : Total (ButterflyNode p) ↦
    if h : a.right = ButterflyNode.v2 p then
      h ▸ (butterflyHiggsRep p α u v a.left a.right a.hom).comp
        (arrowAdjoint (butterflyHiggsRep p α u v a.left a.right a.hom)) else 0)
  refine (congrArg₂ (· - ·) hL hR).trans ?_
  rw [selfStabilityZeta_butterfly p 1]
  simp only [ButterflyNode.mk_eq_mk, Fin.isValue, zero_ne_one,
    (by decide : (2 : Fin 5) ≠ 1), (by decide : (3 : Fin 5) ≠ 1),
    (by decide : (4 : Fin 5) ≠ 1), ↓reduceDIte, Finset.sum_const_zero, add_zero, zero_add]
  change (∑ k : Fin p,
      (arrowAdjoint (butterflyHiggsRep p α u v (ButterflyNode.v2 p) (ButterflyNode.v3 p)
        (ButterflyNode.hom23 k))).comp
        (butterflyHiggsRep p α u v (ButterflyNode.v2 p) (ButterflyNode.v3 p)
          (ButterflyNode.hom23 k))) -
    (butterflyHiggsRep p α u v (ButterflyNode.v1 p) (ButterflyNode.v2 p)
      (ButterflyNode.hom12 p)).comp
      (arrowAdjoint (butterflyHiggsRep p α u v (ButterflyNode.v1 p) (ButterflyNode.v2 p)
        (ButterflyNode.hom12 p))) =
    (((2 : ℝ) - (p : ℝ) : ℝ) : ℂ) • LinearMap.id
  simp only [butterflyHiggsRep_hom23, butterflyHiggsRep_hom12]
  have hid : (∑ k : Fin p,
      (arrowAdjoint (u k • (LinearMap.id : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ)))).comp
        (u k • LinearMap.id)) -
      (butterflyMap12 α).comp (arrowAdjoint (butterflyMap12 α)) =
      (((2 : ℝ) - (p : ℝ) : ℝ) : ℂ) • LinearMap.id := by
    have hsum : (∑ k : Fin p,
        (arrowAdjoint (u k • (LinearMap.id : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ)))).comp
          (u k • LinearMap.id)) =
        ∑ k : Fin p, ((‖u k‖ ^ 2 : ℝ) : ℂ) • (LinearMap.id : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ)) :=
      Finset.sum_congr rfl fun k _ ↦ (adjoint_comp_scalar_id (u k)).1
    rw [hsum, map12_comp_adjoint, ← Finset.sum_smul, ← sub_smul]
    congr 1
    rw [← Complex.ofReal_sum, ← Complex.ofReal_sub]
    exact congrArg Complex.ofReal (by linarith)
  exact hid

private theorem dterm_butterfly_v3 {p : ℕ} (inst : DecidableEq (ButterflyNode p))
    (α : ℂ) (u v : Fin p → ℂ)
    (hu : ‖α‖ ^ 2 + 2 = (∑ k : Fin p, ‖u k‖ ^ 2) + p) :
    (∑ a : Total (ButterflyNode p), if h : a.left = ButterflyNode.v3 p then
      h ▸ (arrowAdjoint (butterflyHiggsRep p α u v a.left a.right a.hom)).comp
        (butterflyHiggsRep p α u v a.left a.right a.hom) else 0) -
    (∑ a : Total (ButterflyNode p), if h : a.right = ButterflyNode.v3 p then
      h ▸ (butterflyHiggsRep p α u v a.left a.right a.hom).comp
        (arrowAdjoint (butterflyHiggsRep p α u v a.left a.right a.hom)) else 0) =
    ((selfStabilityZeta (ButterflyNode p) (butterflyDim p) (ButterflyNode.v3 p) : ℝ) : ℂ) •
      LinearMap.id := by
  have hL := ButterflyNode.sum_total (p := p) (fun a : Total (ButterflyNode p) ↦
    if h : a.left = ButterflyNode.v3 p then
      h ▸ (arrowAdjoint (butterflyHiggsRep p α u v a.left a.right a.hom)).comp
        (butterflyHiggsRep p α u v a.left a.right a.hom) else 0)
  have hR := ButterflyNode.sum_total (p := p) (fun a : Total (ButterflyNode p) ↦
    if h : a.right = ButterflyNode.v3 p then
      h ▸ (butterflyHiggsRep p α u v a.left a.right a.hom).comp
        (arrowAdjoint (butterflyHiggsRep p α u v a.left a.right a.hom)) else 0)
  refine (congrArg₂ (· - ·) hL hR).trans ?_
  rw [selfStabilityZeta_butterfly p 2]
  simp only [ButterflyNode.mk_eq_mk, Fin.isValue,
    (by decide : (0 : Fin 5) ≠ 2), (by decide : (1 : Fin 5) ≠ 2),
    (by decide : (3 : Fin 5) ≠ 2), (by decide : (4 : Fin 5) ≠ 2),
    ↓reduceDIte, Finset.sum_const_zero, add_zero, zero_add]
  change (arrowAdjoint (butterflyHiggsRep p α u v (ButterflyNode.v3 p) (ButterflyNode.v1 p)
      (ButterflyNode.hom31 p))).comp
      (butterflyHiggsRep p α u v (ButterflyNode.v3 p) (ButterflyNode.v1 p)
        (ButterflyNode.hom31 p)) -
    (∑ k : Fin p,
      (butterflyHiggsRep p α u v (ButterflyNode.v2 p) (ButterflyNode.v3 p)
        (ButterflyNode.hom23 k)).comp
        (arrowAdjoint (butterflyHiggsRep p α u v (ButterflyNode.v2 p) (ButterflyNode.v3 p)
          (ButterflyNode.hom23 k)))) =
    (((p : ℝ) - 2 : ℝ) : ℂ) • LinearMap.id
  simp only [butterflyHiggsRep_hom31, butterflyHiggsRep_hom23]
  have hid : (arrowAdjoint (butterflyMap31 α)).comp (butterflyMap31 α) -
      (∑ k : Fin p,
        (u k • (LinearMap.id : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ))).comp
          (arrowAdjoint (u k • LinearMap.id))) =
      (((p : ℝ) - 2 : ℝ) : ℂ) • LinearMap.id := by
    have hsum : (∑ k : Fin p,
        (u k • (LinearMap.id : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ))).comp
          (arrowAdjoint (u k • LinearMap.id))) =
        ∑ k : Fin p, ((‖u k‖ ^ 2 : ℝ) : ℂ) • (LinearMap.id : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ)) :=
      Finset.sum_congr rfl fun k _ ↦ (adjoint_comp_scalar_id (u k)).2
    rw [hsum, adjoint_comp_map31, ← Finset.sum_smul, ← sub_smul]
    congr 1
    rw [← Complex.ofReal_sum, ← Complex.ofReal_sub]
    exact congrArg Complex.ofReal (by linarith)
  exact hid

private theorem dterm_butterfly_v4 {p : ℕ} (inst : DecidableEq (ButterflyNode p))
    (α : ℂ) (u v : Fin p → ℂ)
    (hv : ‖α‖ ^ 2 + 2 = (∑ k : Fin p, ‖v k‖ ^ 2) + p) :
    (∑ a : Total (ButterflyNode p), if h : a.left = ButterflyNode.v4 p then
      h ▸ (arrowAdjoint (butterflyHiggsRep p α u v a.left a.right a.hom)).comp
        (butterflyHiggsRep p α u v a.left a.right a.hom) else 0) -
    (∑ a : Total (ButterflyNode p), if h : a.right = ButterflyNode.v4 p then
      h ▸ (butterflyHiggsRep p α u v a.left a.right a.hom).comp
        (arrowAdjoint (butterflyHiggsRep p α u v a.left a.right a.hom)) else 0) =
    ((selfStabilityZeta (ButterflyNode p) (butterflyDim p) (ButterflyNode.v4 p) : ℝ) : ℂ) •
      LinearMap.id := by
  have hL := ButterflyNode.sum_total (p := p) (fun a : Total (ButterflyNode p) ↦
    if h : a.left = ButterflyNode.v4 p then
      h ▸ (arrowAdjoint (butterflyHiggsRep p α u v a.left a.right a.hom)).comp
        (butterflyHiggsRep p α u v a.left a.right a.hom) else 0)
  have hR := ButterflyNode.sum_total (p := p) (fun a : Total (ButterflyNode p) ↦
    if h : a.right = ButterflyNode.v4 p then
      h ▸ (butterflyHiggsRep p α u v a.left a.right a.hom).comp
        (arrowAdjoint (butterflyHiggsRep p α u v a.left a.right a.hom)) else 0)
  refine (congrArg₂ (· - ·) hL hR).trans ?_
  rw [selfStabilityZeta_butterfly p 3]
  simp only [ButterflyNode.mk_eq_mk, Fin.isValue,
    (by decide : (0 : Fin 5) ≠ 3), (by decide : (1 : Fin 5) ≠ 3),
    (by decide : (2 : Fin 5) ≠ 3), (by decide : (4 : Fin 5) ≠ 3),
    ↓reduceDIte, Finset.sum_const_zero, add_zero, zero_add]
  change (∑ k : Fin p,
      (arrowAdjoint (butterflyHiggsRep p α u v (ButterflyNode.v4 p) (ButterflyNode.v5 p)
        (ButterflyNode.hom45 k))).comp
        (butterflyHiggsRep p α u v (ButterflyNode.v4 p) (ButterflyNode.v5 p)
          (ButterflyNode.hom45 k))) -
    (butterflyHiggsRep p α u v (ButterflyNode.v1 p) (ButterflyNode.v4 p)
      (ButterflyNode.hom14 p)).comp
      (arrowAdjoint (butterflyHiggsRep p α u v (ButterflyNode.v1 p) (ButterflyNode.v4 p)
        (ButterflyNode.hom14 p))) =
    (((2 : ℝ) - (p : ℝ) : ℝ) : ℂ) • LinearMap.id
  simp only [butterflyHiggsRep_hom45, butterflyHiggsRep_hom14]
  have hid : (∑ k : Fin p,
      (arrowAdjoint (v k • (LinearMap.id : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ)))).comp
        (v k • LinearMap.id)) -
      (butterflyMap14 α).comp (arrowAdjoint (butterflyMap14 α)) =
      (((2 : ℝ) - (p : ℝ) : ℝ) : ℂ) • LinearMap.id := by
    have hsum : (∑ k : Fin p,
        (arrowAdjoint (v k • (LinearMap.id : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ)))).comp
          (v k • LinearMap.id)) =
        ∑ k : Fin p, ((‖v k‖ ^ 2 : ℝ) : ℂ) • (LinearMap.id : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ)) :=
      Finset.sum_congr rfl fun k _ ↦ (adjoint_comp_scalar_id (v k)).1
    rw [hsum, map14_comp_adjoint, ← Finset.sum_smul, ← sub_smul]
    congr 1
    rw [← Complex.ofReal_sum, ← Complex.ofReal_sub]
    exact congrArg Complex.ofReal (by linarith)
  exact hid

private theorem dterm_butterfly_v5 {p : ℕ} (inst : DecidableEq (ButterflyNode p))
    (α : ℂ) (u v : Fin p → ℂ)
    (hv : ‖α‖ ^ 2 + 2 = (∑ k : Fin p, ‖v k‖ ^ 2) + p) :
    (∑ a : Total (ButterflyNode p), if h : a.left = ButterflyNode.v5 p then
      h ▸ (arrowAdjoint (butterflyHiggsRep p α u v a.left a.right a.hom)).comp
        (butterflyHiggsRep p α u v a.left a.right a.hom) else 0) -
    (∑ a : Total (ButterflyNode p), if h : a.right = ButterflyNode.v5 p then
      h ▸ (butterflyHiggsRep p α u v a.left a.right a.hom).comp
        (arrowAdjoint (butterflyHiggsRep p α u v a.left a.right a.hom)) else 0) =
    ((selfStabilityZeta (ButterflyNode p) (butterflyDim p) (ButterflyNode.v5 p) : ℝ) : ℂ) •
      LinearMap.id := by
  have hL := ButterflyNode.sum_total (p := p) (fun a : Total (ButterflyNode p) ↦
    if h : a.left = ButterflyNode.v5 p then
      h ▸ (arrowAdjoint (butterflyHiggsRep p α u v a.left a.right a.hom)).comp
        (butterflyHiggsRep p α u v a.left a.right a.hom) else 0)
  have hR := ButterflyNode.sum_total (p := p) (fun a : Total (ButterflyNode p) ↦
    if h : a.right = ButterflyNode.v5 p then
      h ▸ (butterflyHiggsRep p α u v a.left a.right a.hom).comp
        (arrowAdjoint (butterflyHiggsRep p α u v a.left a.right a.hom)) else 0)
  refine (congrArg₂ (· - ·) hL hR).trans ?_
  rw [selfStabilityZeta_butterfly p 4]
  simp only [ButterflyNode.mk_eq_mk, Fin.isValue,
    (by decide : (0 : Fin 5) ≠ 4), (by decide : (1 : Fin 5) ≠ 4),
    (by decide : (2 : Fin 5) ≠ 4), (by decide : (3 : Fin 5) ≠ 4),
    ↓reduceDIte, Finset.sum_const_zero, add_zero, zero_add]
  change (arrowAdjoint (butterflyHiggsRep p α u v (ButterflyNode.v5 p) (ButterflyNode.v1 p)
      (ButterflyNode.hom51 p))).comp
      (butterflyHiggsRep p α u v (ButterflyNode.v5 p) (ButterflyNode.v1 p)
        (ButterflyNode.hom51 p)) -
    (∑ k : Fin p,
      (butterflyHiggsRep p α u v (ButterflyNode.v4 p) (ButterflyNode.v5 p)
        (ButterflyNode.hom45 k)).comp
        (arrowAdjoint (butterflyHiggsRep p α u v (ButterflyNode.v4 p) (ButterflyNode.v5 p)
          (ButterflyNode.hom45 k)))) =
    (((p : ℝ) - 2 : ℝ) : ℂ) • LinearMap.id
  simp only [butterflyHiggsRep_hom51, butterflyHiggsRep_hom45]
  have hid : (arrowAdjoint (butterflyMap51 α)).comp (butterflyMap51 α) -
      (∑ k : Fin p,
        (v k • (LinearMap.id : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ))).comp
          (arrowAdjoint (v k • LinearMap.id))) =
      (((p : ℝ) - 2 : ℝ) : ℂ) • LinearMap.id := by
    have hsum : (∑ k : Fin p,
        (v k • (LinearMap.id : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ))).comp
          (arrowAdjoint (v k • LinearMap.id))) =
        ∑ k : Fin p, ((‖v k‖ ^ 2 : ℝ) : ℂ) • (LinearMap.id : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ)) :=
      Finset.sum_congr rfl fun k _ ↦ (adjoint_comp_scalar_id (v k)).2
    rw [hsum, adjoint_comp_map51, ← Finset.sum_smul, ← sub_smul]
    congr 1
    rw [← Complex.ofReal_sum, ← Complex.ofReal_sub]
    exact congrArg Complex.ofReal (by linarith)
  exact hid

private theorem butterflyNode_cases {p : ℕ} (P : ButterflyNode p → Prop)
    (h0 : P (ButterflyNode.v1 p)) (h1 : P (ButterflyNode.v2 p))
    (h2 : P (ButterflyNode.v3 p)) (h3 : P (ButterflyNode.v4 p))
    (h4 : P (ButterflyNode.v5 p)) (w : ButterflyNode p) : P w := by
  rcases w with ⟨k⟩
  fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

/-- Fayet–Iliopoulos D-term equations for `butterflyHiggsRep p α u v` at
`selfStabilityZeta (ButterflyNode p) (butterflyDim p)`: satisfied whenever
$\|\alpha\|^2 + 2 = \sum_k \|u_k\|^2 + p$ and $\|\alpha\|^2 + 2 = \sum_k \|v_k\|^2 + p$. -/
theorem isDTermSolution_butterflyHiggsRep {p : ℕ} {α : ℂ} {u v : Fin p → ℂ}
    (hu : ‖α‖ ^ 2 + 2 = (∑ k : Fin p, ‖u k‖ ^ 2) + p)
    (hv : ‖α‖ ^ 2 + 2 = (∑ k : Fin p, ‖v k‖ ^ 2) + p) :
    IsDTermSolution (selfStabilityZeta (ButterflyNode p) (butterflyDim p))
      (butterflyHiggsRep p α u v) := by
  rw [isDTermSolution_def]
  intro inst
  refine butterflyNode_cases _ ?_ ?_ ?_ ?_ ?_
  · exact dterm_butterfly_v1 inst α u v
  · exact dterm_butterfly_v2 inst α u v hu
  · exact dterm_butterfly_v3 inst α u v hu
  · exact dterm_butterfly_v4 inst α u v hv
  · exact dterm_butterfly_v5 inst α u v hv

/-! ### 5. Refutation of Assumption 3.3 and Conditional Cut Bound (Eqs. (3.14)–(3.15)) -/

private theorem exists_unit_orthog_all_nonzero {p : ℕ} (hp : 2 ≤ p) {c : Fin p → ℂ}
    (hc0 : c ⟨0, by omega⟩ ≠ 0)
    (hcsum : ∑ k ∈ Finset.univ.erase ⟨0, by omega⟩, c k ≠ 0) :
    ∃ u : Fin p → ℂ,
      (∀ k : Fin p, u k ≠ 0) ∧
      (∑ k : Fin p, c k * u k = 0) ∧
      (∑ k : Fin p, ‖u k‖ ^ 2 = 1) := by
  let k₀ : Fin p := ⟨0, by omega⟩
  let S := ∑ k ∈ Finset.univ.erase k₀, c k
  let u₀ : Fin p → ℂ := fun k ↦ if k = k₀ then -S / c k₀ else 1
  have hu₀_nz : ∀ k : Fin p, u₀ k ≠ 0 := fun k ↦ by
    dsimp [u₀]; split_ifs with hk
    · exact div_ne_zero (neg_ne_zero.mpr hcsum) hc0
    · exact one_ne_zero
  have hu₀_orth : ∑ k : Fin p, c k * u₀ k = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
    have her : (∑ k ∈ Finset.univ.erase k₀, c k * u₀ k) = S := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp [u₀, Finset.ne_of_mem_erase hk]
    rw [her]
    have hu₀0 : u₀ k₀ = -S / c k₀ := by simp [u₀]
    rw [hu₀0, mul_div_cancel₀ _ hc0, neg_add_cancel]
  let Nsq : ℝ := ∑ k : Fin p, ‖u₀ k‖ ^ 2
  have hNsq_pos : 0 < Nsq := by
    refine Finset.sum_pos' (fun k _ ↦ sq_nonneg _) ⟨k₀, Finset.mem_univ k₀, ?_⟩
    exact sq_pos_of_pos (norm_pos_iff.mpr (hu₀_nz k₀))
  let R : ℝ := Real.sqrt Nsq
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hNsq_pos
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
  refine ⟨fun k ↦ u₀ k / (R : ℂ), fun k ↦ div_ne_zero (hu₀_nz k) hR_ne, ?_, ?_⟩
  · have hm : (∑ k : Fin p, c k * (u₀ k / (R : ℂ))) = (∑ k : Fin p, c k * u₀ k) / (R : ℂ) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ ↦ (mul_div_assoc _ _ _).symm
    rw [hm, hu₀_orth, zero_div]
  · have hterm (k : Fin p) : ‖u₀ k / (R : ℂ)‖ ^ 2 = ‖u₀ k‖ ^ 2 / Nsq := by
      rw [norm_div, Complex.norm_of_nonneg hR_pos.le, div_pow, Real.sq_sqrt hNsq_pos.le]
    simp_rw [hterm, ← Finset.sum_div]
    exact div_self hNsq_pos.ne'

/-- For every `2 ≤ p`, there exist a generic potential
`ν ∈ genericPotentialSet (ButterflyNode p)` and
`ν ∈ genericPotentialSetFor (ButterflyNode p) (butterflyDim p)`
and a $d = (2, 1, 1, 1, 1)$ representation `φ` of `ButterflyNode p` that simultaneously solves the
F-term equations `IsPotentialSolution ν φ`, solves the Fayet–Iliopoulos D-term equations
`IsDTermSolution (selfStabilityZeta (ButterflyNode p) (butterflyDim p)) φ`, is King self-stable,
and has **every** arrow map nonzero (Section 3.3, lines 1463–1468). -/
theorem exists_generic_selfStable_butterfly_all_nonzero {p : ℕ} (hp : 2 ≤ p) :
    ∃ (ν : SimpleCycle (ButterflyNode p) → ℂ)
      (φ : TauCeti.dimensionRepSpace ℂ (ButterflyNode p) (butterflyDim p)),
      ν ∈ genericPotentialSet (ButterflyNode p) ∧
      ν ∈ genericPotentialSetFor (ButterflyNode p) (butterflyDim p) ∧
      IsPotentialSolution ν φ ∧
      IsDTermSolution (selfStabilityZeta (ButterflyNode p) (butterflyDim p)) φ ∧
      TauCeti.IsKingStable (selfStabilityZeta (ButterflyNode p) (butterflyDim p)) φ.toQuiverRep ∧
      ∀ a : Total (ButterflyNode p), φ a.left a.right a.hom ≠ 0 := by
  let k₀ : Fin p := ⟨0, by omega⟩
  let U : Set (SimpleCycle (ButterflyNode p) → ℂ) :=
    {ν | ν (ButterflyNode.rightCycle k₀) ≠ 0 ∧
         (∑ k ∈ Finset.univ.erase k₀, ν (ButterflyNode.rightCycle k)) ≠ 0 ∧
         ν (ButterflyNode.leftCycle k₀) ≠ 0 ∧
         (∑ k ∈ Finset.univ.erase k₀, ν (ButterflyNode.leftCycle k)) ≠ 0}
  have hsum_cont (f : Fin p → SimpleCycle (ButterflyNode p)) :
      Continuous (fun ν : SimpleCycle (ButterflyNode p) → ℂ ↦
        ∑ k ∈ Finset.univ.erase k₀, ν (f k)) := by
    induction Finset.univ.erase k₀ using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons a s _ ih =>
      have hsum : (fun ν : SimpleCycle (ButterflyNode p) → ℂ ↦
          ∑ k ∈ Finset.cons a s ‹_›, ν (f k)) =
          fun ν ↦ ν (f a) + ∑ k ∈ s, ν (f k) := funext fun ν ↦ Finset.sum_cons _
      rw [hsum]
      exact (continuous_apply (f a)).add ih
  have hU_open : IsOpen U :=
    (isOpen_compl_singleton.preimage (continuous_apply _)).inter <|
    (isOpen_compl_singleton.preimage (hsum_cont ButterflyNode.rightCycle)).inter <|
    (isOpen_compl_singleton.preimage (continuous_apply _)).inter
      (isOpen_compl_singleton.preimage (hsum_cont ButterflyNode.leftCycle))
  have hU_nonempty : U.Nonempty := by
    refine ⟨fun _ ↦ 1, one_ne_zero, ?_, one_ne_zero, ?_⟩ <;>
    · rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ,
        Fintype.card_fin, nsmul_one]
      exact Nat.cast_ne_zero.mpr (by omega)
  have hG_dense : Dense
      (genericPotentialSet (ButterflyNode p) ∩
        genericPotentialSetFor (ButterflyNode p) (butterflyDim p)) :=
    (dense_genericPotentialSet (V := ButterflyNode p)).inter_of_isOpen_left
      (dense_genericPotentialSetFor (V := ButterflyNode p) (butterflyDim p))
      (isOpen_genericPotentialSet (V := ButterflyNode p))
  obtain ⟨ν, hνU, ⟨hνG, hνGd⟩⟩ := hG_dense.inter_open_nonempty U hU_open hU_nonempty
  rcases hνU with ⟨hr0, hrs, hl0, hls⟩
  obtain ⟨u, hu_nz, hu_orth, hu_norm⟩ := exists_unit_orthog_all_nonzero hp hr0 hrs
  obtain ⟨v, hv_nz, hv_orth, hv_norm⟩ := exists_unit_orthog_all_nonzero hp hl0 hls
  let αR : ℝ := Real.sqrt ((p : ℝ) - 1)
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hαR_pos : 0 < αR := Real.sqrt_pos.mpr hp1_pos
  let α : ℂ := (αR : ℂ)
  have hα_ne : α ≠ 0 := Complex.ofReal_ne_zero.mpr hαR_pos.ne'
  have hα_sq : ‖α‖ ^ 2 = (p : ℝ) - 1 := by
    rw [Complex.norm_of_nonneg hαR_pos.le, Real.sq_sqrt hp1_pos.le]
  let φ := butterflyHiggsRep p α u v
  refine ⟨ν, φ, hνG, hνGd, isPotentialSolution_butterflyHiggsRep ν α hu_orth hv_orth,
    isDTermSolution_butterflyHiggsRep (by linarith) (by linarith),
    isKingStable_butterflyHiggsRep hα_ne ⟨k₀, hu_nz k₀⟩ ⟨k₀, hv_nz k₀⟩
      (kingPairing_selfStabilityZeta_top φ),
    forall_arrow_ne_zero_butterflyHiggsRep hα_ne hu_nz hv_nz⟩

/-- **Refutation of Assumption 3.3** on the butterfly quiver: for every
`2 ≤ p`, `CycleArrowVanishingAssumption (ButterflyNode p) (butterflyDim p)` is false. -/
theorem not_cycleArrowVanishingAssumption_butterfly {p : ℕ} (hp : 2 ≤ p) :
    ¬ CycleArrowVanishingAssumption (ButterflyNode p) (butterflyDim p) := by
  intro hassum
  obtain ⟨ν, φ, _, hν, hpot, _, hstab, hnz⟩ := exists_generic_selfStable_butterfly_all_nonzero hp
  have huniv_cut : (Finset.univ : Finset (SimpleCycle (ButterflyNode p))) ⊆
      cutSupportedCycles (butterflyCut p) :=
    fun w _ ↦ (mem_cutSupportedCycles_iff (butterflyCut p) w).mpr ((isCut_iff (butterflyCut p)).mp
      (isCut_butterflyCut p) w)
  obtain ⟨a, _, ha0⟩ := hassum ν hν (butterflyCut p) Finset.univ huniv_cut ν (fun _ _ ↦ rfl)
    (fun u hu ↦ (hu (Finset.mem_univ u)).elim)
    (selfStabilityZeta (ButterflyNode p) (butterflyDim p)) φ hpot hstab
    (ButterflyNode.rightCycle ⟨0, by omega⟩) (Finset.mem_univ _)
  exact hnz a ha0

/-- Complete non-biconnected Higgs-branch counterexample (Section 3.3, lines 1463–1471): for every
`2 ≤ p`, `ButterflyNode p` is not biconnected, admits a generic potential and a King self-stable
F-term and D-term solution at $d = (2, 1, 1, 1, 1)$ with all arrows non-vanishing, and its cut
`butterflyCut p` violates Eq. (3.14) ($2p > 1$). -/
theorem exists_butterfly_higgs_violating_cut_dim_bound {p : ℕ} (hp : 2 ≤ p) :
    ¬ IsBiconnectedQuiver (ButterflyNode p) ∧
    IsCut (butterflyCut p) ∧
    ¬ CycleArrowVanishingAssumption (ButterflyNode p) (butterflyDim p) ∧
    (∃ (ν : SimpleCycle (ButterflyNode p) → ℂ)
       (φ : TauCeti.dimensionRepSpace ℂ (ButterflyNode p) (butterflyDim p)),
      ν ∈ genericPotentialSet (ButterflyNode p) ∧
      ν ∈ genericPotentialSetFor (ButterflyNode p) (butterflyDim p) ∧
      IsPotentialSolution ν φ ∧
      IsDTermSolution (selfStabilityZeta (ButterflyNode p) (butterflyDim p)) φ ∧
      TauCeti.IsKingStable (selfStabilityZeta (ButterflyNode p) (butterflyDim p)) φ.toQuiverRep ∧
      ∀ a : Total (ButterflyNode p), φ a.left a.right a.hom ≠ 0) ∧
    (∑ a ∈ Finset.univ \ butterflyCut p,
        (butterflyDim p a.left * butterflyDim p a.right : ℤ)) -
      (∑ i : ButterflyNode p, (butterflyDim p i : ℤ) ^ 2) + 1 <
      ∑ a ∈ butterflyCut p, (butterflyDim p a.left * butterflyDim p a.right : ℤ) := by
  refine ⟨not_isBiconnectedQuiver_butterflyNode p, isCut_butterflyCut p,
    not_cycleArrowVanishingAssumption_butterfly hp,
    exists_generic_selfStable_butterfly_all_nonzero hp, ?_⟩
  have hI : (∑ a ∈ butterflyCut p, (butterflyDim p a.left * butterflyDim p a.right : ℤ)) =
      2 * (p : ℤ) := by exact_mod_cast sum_butterflyCut_dim p
  have hIc : (∑ a ∈ Finset.univ \ butterflyCut p,
      (butterflyDim p a.left * butterflyDim p a.right : ℤ)) = 8 := by
    exact_mod_cast sum_compl_butterflyCut_dim p
  have hsq : (∑ i : ButterflyNode p, (butterflyDim p i : ℤ) ^ 2) = 8 := by
    exact_mod_cast sum_sq_butterflyDim p
  rw [hI, hIc, hsq]; omega

end Papers.arxiv_2110_06652
