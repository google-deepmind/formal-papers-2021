module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria-Florina Balcan, Siddharth Prasad,
   Tuomas Sandholm, Ellen Vitercik, "Improved Sample Complexity Bounds for Branch-and-Cut",
   arXiv:2111.11207 (v2), https://arxiv.org/abs/2111.11207. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_11207.BranchCutBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.2 Uncapped Inherited Continuum CG Cut-Wave Bounds

Pseudo-dimension and uniform sample-complexity bounds for `inheritedArbCGCutEngine` on
`BoundedBCNode n m α β` (`arxiv.tex`, Section 4.2, lines 225–226) without any per-node norm
cap. Unlike `rootBranchedArbCGCutEngine` (local-only cuts), `inheritedArbCGCutEngine` passes
each `w`-round cut wave to child subproblems, where constraint norms can grow as $2^{w\Delta}$
(`exists_inherited_cgWave_norm_growth`), yielding
$\mathrm{Pdim} = O(n^3 w^4 m + n^2 w^3 m \log(\alpha + \beta + n))$.

## Main declarations

- `hasPseudoDimLe_inheritedArbCGCutEngine`: `HasPseudoDimLe` bound
  $\lfloor 3024 c^2 (c n^3 w^4 m + (4 c + 1) n^2 w^3 m \log(\alpha + \beta + n)) \rfloor$.
- `pseudoDim_inheritedArbCGCutEngine_le`: `pseudoDim` form.
- `isUniformSampleComplexity_inheritedArbCGCutEngine`: uniform sample complexity corollary.

## Formalization Notes

See `BranchCutBounds.lean` and `README.md ## Formalization Notes` for the Section 4.2 continuum CG
cut-wave norm-growth analysis.
-/

public section

namespace Papers.arxiv_2111_11207

open Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

private lemma hasPseudoDimLe_image_comp_right {α α' : Type*} {ℱ : Set (α → ℝ)} {d : ℕ}
    (g : α' → α) (h : HasPseudoDimLe ℱ d) :
    HasPseudoDimLe ((fun f : α → ℝ ↦ f ∘ g) '' ℱ) d := by
  rw [hasPseudoDimLe_iff] at h ⊢
  intro x y hshat
  refine h (g ∘ x) y fun γ ↦ ?_
  obtain ⟨_, ⟨f, hf, rfl⟩, hiff⟩ := hshat γ
  exact ⟨f, hf, hiff⟩

private lemma pos_and_pos_of_pos_le_mul {Δ c n : ℕ} (hΔ : 0 < Δ) (hcn : Δ ≤ c * n) :
    1 ≤ c ∧ 1 ≤ n := by
  have hpos : 0 < c * n := lt_of_lt_of_le hΔ hcn
  exact ⟨Nat.pos_of_ne_zero fun hc ↦ by simp [hc] at hpos,
    Nat.pos_of_ne_zero fun hn ↦ by simp [hn] at hpos⟩

private lemma sum_natAbs_pi_single_int' {n : ℕ} (j : Fin n) (z : ℤ) :
    (∑ k : Fin n, ((Pi.single j z : Fin n → ℤ) k).natAbs) = z.natAbs := by
  rw [Fintype.sum_eq_single j]
  · simp
  · intro k hk; simp [hk]

private lemma inheritedArbCGCut_child_bounds {n w : ℕ}
    {branchVar : BCNode n → Option (Fin n)}
    {fathomFn : PartialTree (BCNode n) → TreePath (BCNode n) → Option (CGCutWave n) → Bool}
    {T : PartialTree (BCNode n)} {u : TreePath (BCNode n)} {wave : CGCutWave n}
    (hwave : wave ∈ realizableCGWaves w u.curr) {q' : BCNode n}
    (hq' : q' ∈ (inheritedArbCGCutEngine w branchVar fathomFn).children T u wave) :
    q'.constraints.length = u.curr.constraints.length + w + 1 ∧
      q'.matrixL1Norm ≤ 2 ^ w * u.curr.matrixL1Norm + 1 ∧
      q'.rhsL1Norm ≤ 2 ^ w * u.curr.rhsL1Norm + 1 := by
  rw [inheritedArbCGCutEngine_def] at hq'
  dsimp only at hq'
  set post := u.curr.addConstraints wave
  have hlen : post.constraints.length = u.curr.constraints.length + w :=
    constraints_length_addConstraints_of_mem_realizableCGWaves hwave
  have hA : post.matrixL1Norm ≤ 2 ^ w * u.curr.matrixL1Norm :=
    matrixL1Norm_addConstraints_of_mem_realizableCGWaves hwave
  have hB : post.rhsL1Norm ≤ 2 ^ w * u.curr.rhsL1Norm :=
    rhsL1Norm_addConstraints_of_mem_realizableCGWaves hwave
  cases hbv : branchVar post with
  | none => simp [hbv] at hq'
  | some j =>
    rw [hbv] at hq'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with rfl | rfl
    · refine ⟨by rw [BCNode.addConstraint_constraints_length, hlen], ?_, ?_⟩
      · rw [BCNode.matrixL1Norm_addConstraint, sum_natAbs_pi_single_int']; omega
      · rw [BCNode.rhsL1Norm_addConstraint]; dsimp only; omega
    · refine ⟨by rw [BCNode.addConstraint_constraints_length, hlen], ?_, ?_⟩
      · rw [BCNode.matrixL1Norm_addConstraint, sum_natAbs_pi_single_int']; omega
      · rw [BCNode.rhsL1Norm_addConstraint]; dsimp only; omega

/-- **Uncapped inherited continuum CG cut-wave bound (`HasPseudoDimLe` form, `arxiv.tex`
lines 225–226)**: on `BoundedBCNode n m α β`, for `1 ≤ m`, `1 ≤ w`, `2 ≤ α + β + n`, and
`Δ ≤ c * n`, `inheritedArbCGCutEngine` (with **zero** node-norm cap and child inheritance of
cuts) tracks the $2^{w\Delta}$ norm growth down the tree and satisfies
$\mathrm{Pdim} = O(n^3 w^4 m + n^2 w^3 m \log(\alpha + \beta + n))$. -/
theorem hasPseudoDimLe_inheritedArbCGCutEngine {n m w α β c Δ : ℕ}
    (hm : 1 ≤ m) (hw : 1 ≤ w) (habn : 2 ≤ α + β + n) (hΔ : Δ ≤ c * n)
    (branchVar : BCNode n → Option (Fin n))
    (fathomFn : PartialTree (BCNode n) → TreePath (BCNode n) → Option (CGCutWave n) → Bool)
    (cost : PartialTree (BCNode n) → ℝ)
    (n₁ n₂ : PartialTree (BCNode n) → TreePath (BCNode n) → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : PartialTree (BCNode n) → TreePath (BCNode n) → CGCutWave n → ℝ)
    (ha₁ : IsPathWiseActionFn a₁) (ha₂ : IsPathWiseActionFn a₂) :
    HasPseudoDimLe
      ((fun f : BCNode n → ℝ ↦ f ∘ Subtype.val) ''
        treeCostClass (inheritedArbCGCutEngine w branchVar fathomFn) cost n₁ n₂ a₁ a₂ Δ :
        Set (BoundedBCNode n m α β → ℝ))
      (Nat.floor ((3024 * (c : ℝ) ^ 2) *
        ((c : ℝ) * (n : ℝ) ^ 3 * (w : ℝ) ^ 4 * (m : ℝ) +
          (4 * (c : ℝ) + 1) * (n : ℝ) ^ 2 * (w : ℝ) ^ 3 * (m : ℝ) *
            Real.log ((α + β + n : ℕ) : ℝ)))) := by
  rcases Nat.eq_zero_or_pos Δ with rfl | hΔ_pos
  · refine (hasPseudoDimLe_image_comp_right (Subtype.val : BoundedBCNode n m α β → BCNode n)
      (hasPseudoDimLe_treeCostClass_zero_of_depth_zero _ cost n₁ n₂ a₁ a₂)).mono_dim
      (Nat.zero_le _)
  · obtain ⟨hc1, _⟩ := pos_and_pos_of_pos_le_mul hΔ_pos hΔ
    let E := inheritedArbCGCutEngine w branchVar fathomFn
    let K := m + Δ * (w + 1)
    let α' := 2 ^ (w * Δ) * (α + c * n)
    let β' := 2 ^ (w * Δ) * (β + c * n)
    let Ecap : TreeSearchEngine (BCNode n) (CGCutWave n) :=
      { actions := fun _ u ↦
          if u.curr.constraints.length ≤ K ∧ u.curr.matrixL1Norm ≤ α' ∧ u.curr.rhsL1Norm ≤ β' then
            (finite_realizableCGWaves w u.curr).toFinset
          else ∅
        children := E.children
        fathom := fathomFn }
    have hinv : ∀ (q : BCNode n) (lam mu : ℝ) (t : ℕ) (u : TreePath (BCNode n)),
        u ∈ ((treeSearchStep Ecap n₁ n₂ a₁ a₂ lam mu Δ)^[t] (PartialTree.singleton q)).nodes →
        u.curr.constraints.length ≤ q.constraints.length + u.depth * (w + 1) ∧
          u.curr.matrixL1Norm ≤ 2 ^ (w * u.depth) * (q.matrixL1Norm + u.depth) ∧
          u.curr.rhsL1Norm ≤ 2 ^ (w * u.depth) * (q.rhsL1Norm + u.depth) := by
      intro q lam mu t
      induction t with
      | zero =>
        intro u hu
        simp only [Function.iterate_zero, id_eq, PartialTree.singleton_nodes,
          Finset.mem_singleton] at hu
        subst hu
        simp
      | succ t ih =>
        intro v hv
        rw [Function.iterate_succ_apply'] at hv
        set T := (treeSearchStep Ecap n₁ n₂ a₁ a₂ lam mu Δ)^[t] (PartialTree.singleton q)
        rcases treeSearchStep_cases Ecap n₁ n₂ a₁ a₂ lam mu Δ T with
          ⟨_, h⟩ | ⟨u₀, _, h⟩ | ⟨u₀, _, hA, _, _, _, _, h⟩
        · rw [h] at hv; exact ih v hv
        · rw [h, PartialTree.nodes_fathomNode] at hv; exact ih v hv
        · rw [h, PartialTree.mem_nodes_expandNode_iff] at hv
          rcases hv with hvT | ⟨hu₀, q', hq', rfl⟩
          · exact ih v hvT
          · obtain ⟨hc_u, ha_u, hb_u⟩ := ih u₀ hu₀
            set wave := selectLinearMax (a₁ T u₀) (a₂ T u₀) (Ecap.actions T u₀) hA mu
            have hwave : wave ∈ Ecap.actions T u₀ :=
              selectLinearMax_mem (a₁ T u₀) (a₂ T u₀) (Ecap.actions T u₀) hA mu
            have hwave_mem : wave ∈ realizableCGWaves w u₀.curr := by
              dsimp only [Ecap] at hwave
              split_ifs at hwave
              · exact (Set.Finite.mem_toFinset _).mp hwave
              · simp at hwave
            dsimp only [Ecap, E] at hq'
            obtain ⟨hc_q, ha_q, hb_q⟩ := inheritedArbCGCut_child_bounds hwave_mem hq'
            simp only [TreePath.curr_snoc, TreePath.depth_snoc]
            have hpow_mul : 2 ^ w * 2 ^ (w * u₀.depth) = 2 ^ (w * (u₀.depth + 1)) := by
              rw [← pow_add, show w + w * u₀.depth = w * (u₀.depth + 1) by ring]
            have hpow1 : 1 ≤ 2 ^ (w * (u₀.depth + 1)) := Nat.one_le_pow _ 2 (by decide)
            refine ⟨by nlinarith, ?_, ?_⟩
            · calc q'.matrixL1Norm ≤ 2 ^ w * u₀.curr.matrixL1Norm + 1 := ha_q
                _ ≤ 2 ^ w * (2 ^ (w * u₀.depth) * (q.matrixL1Norm + u₀.depth)) + 1 := by
                    gcongr
                _ = 2 ^ (w * (u₀.depth + 1)) * (q.matrixL1Norm + u₀.depth) + 1 := by
                    rw [← mul_assoc, hpow_mul]
                _ ≤ 2 ^ (w * (u₀.depth + 1)) * (q.matrixL1Norm + u₀.depth) +
                      2 ^ (w * (u₀.depth + 1)) := by linarith
                _ = 2 ^ (w * (u₀.depth + 1)) * (q.matrixL1Norm + (u₀.depth + 1)) := by ring
            · calc q'.rhsL1Norm ≤ 2 ^ w * u₀.curr.rhsL1Norm + 1 := hb_q
                _ ≤ 2 ^ w * (2 ^ (w * u₀.depth) * (q.rhsL1Norm + u₀.depth)) + 1 := by
                    gcongr
                _ = 2 ^ (w * (u₀.depth + 1)) * (q.rhsL1Norm + u₀.depth) + 1 := by
                    rw [← mul_assoc, hpow_mul]
                _ ≤ 2 ^ (w * (u₀.depth + 1)) * (q.rhsL1Norm + u₀.depth) +
                      2 ^ (w * (u₀.depth + 1)) := by linarith
                _ = 2 ^ (w * (u₀.depth + 1)) * (q.rhsL1Norm + (u₀.depth + 1)) := by ring
    have heq_class :
        ((fun f : BCNode n → ℝ ↦ f ∘ Subtype.val) ''
          treeCostClass E cost n₁ n₂ a₁ a₂ Δ : Set (BoundedBCNode n m α β → ℝ)) =
        (fun f : BCNode n → ℝ ↦ f ∘ Subtype.val) '' treeCostClass Ecap cost n₁ n₂ a₁ a₂ Δ := by
      have hrun : ∀ (q : BoundedBCNode n m α β) (lam mu : ℝ),
          runTreeSearch E n₁ n₂ a₁ a₂ lam mu q.1 Δ =
          runTreeSearch Ecap n₁ n₂ a₁ a₂ lam mu q.1 Δ := by
        intro q lam mu
        refine runTreeSearch_eq_of_actions_eq_on_iterates E Ecap rfl
          (by dsimp only [E]; rw [inheritedArbCGCutEngine_def]) n₁ n₂ a₁ a₂ lam mu q.1 Δ
          fun t u hu _ ↦ ?_
        set T := (treeSearchStep Ecap n₁ n₂ a₁ a₂ lam mu Δ)^[t] (PartialTree.singleton q.1)
        have hu_T : u ∈ T.nodes := T.unfathomedLeaves_subset_nodes hu
        have hu_run : u ∈ (runTreeSearch Ecap n₁ n₂ a₁ a₂ lam mu q.1 Δ).nodes :=
          iterate_nodes_subset_runTreeSearch Ecap n₁ n₂ a₁ a₂ lam mu q.1 Δ t hu_T
        have hdep_le : u.depth ≤ Δ :=
          depth_le_of_mem_runTreeSearch Ecap n₁ n₂ a₁ a₂ lam mu q.1 Δ u hu_run
        obtain ⟨hc_u, ha_u, hb_u⟩ := hinv q.1 lam mu t u hu_T
        have hK_le : u.curr.constraints.length ≤ K := by
          have := Nat.mul_le_mul_right (w + 1) hdep_le
          dsimp only [K]; linarith [q.2.1]
        have hpow_le : 2 ^ (w * u.depth) ≤ 2 ^ (w * Δ) :=
          Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left w hdep_le)
        have hA_le : u.curr.matrixL1Norm ≤ α' := by
          calc u.curr.matrixL1Norm ≤ 2 ^ (w * u.depth) * (q.1.matrixL1Norm + u.depth) := ha_u
            _ ≤ 2 ^ (w * Δ) * (α + c * n) := Nat.mul_le_mul hpow_le (by linarith [q.2.2.1])
        have hB_le : u.curr.rhsL1Norm ≤ β' := by
          calc u.curr.rhsL1Norm ≤ 2 ^ (w * u.depth) * (q.1.rhsL1Norm + u.depth) := hb_u
            _ ≤ 2 ^ (w * Δ) * (β + c * n) := Nat.mul_le_mul hpow_le (by linarith [q.2.2.2])
        dsimp only [E, Ecap]
        rw [inheritedArbCGCutEngine_def]
        simp [hK_le, hA_le, hB_le]
      ext g; simp only [Set.mem_image, mem_treeCostClass_iff]
      constructor <;> rintro ⟨_, ⟨mu, hmu, lam, hlam, rfl⟩, rfl⟩ <;>
        refine ⟨_, ⟨mu, hmu, lam, hlam, rfl⟩, funext fun q ↦ congr_arg cost ?_⟩
      · exact (hrun q lam mu).symm
      · exact hrun q lam mu
    rw [heq_class]
    obtain ⟨hengE, hkE⟩ := inheritedArbCGCutEngine_spec w branchVar fathomFn
    have hengCap : IsPathWiseEngine Ecap := ⟨fun _ _ _ ↦ rfl, hengE.2⟩
    have hbCap : ∀ T u, (Ecap.actions T u).card ≤
        (4 * 2 ^ w * α' + 4 * 2 ^ w * β' + 4 * n + 5) ^ (w * (K + w)) := fun _ u ↦ by
      dsimp only [Ecap]
      split_ifs with h
      · exact card_realizableCGWaves_domain_le w h.2.1 h.2.2 h.1
      · simp
    have habn' : 2 ≤ α' + β' + n := by
      have h2wd : 1 ≤ 2 ^ (w * Δ) := Nat.one_le_pow _ 2 (by decide)
      dsimp only [α', β']; nlinarith
    have hcap := hasPseudoDimLe_of_cgActionBound hm hw habn' hΔ Ecap hengCap hbCap hkE
      cost n₁ n₂ hn₁ hn₂ a₁ a₂ ha₁ ha₂
    refine (hasPseudoDimLe_image_comp_right (Subtype.val : BoundedBCNode n m α β → BCNode n)
      hcap).mono_dim (Nat.floor_mono ?_)
    let S : ℕ := α + β + n
    let S₀ : ℕ := (α + c * n) + (β + c * n) + n
    let S' : ℕ := α' + β' + n
    have hS₀_le : S₀ ≤ S ^ (4 * c + 1) := by
      have hnS : n ≤ S := by dsimp only [S]; omega
      have h1 : S₀ ≤ (2 * c + 1) * S := by dsimp only [S₀, S]; nlinarith
      have h2 : 2 * c + 1 ≤ 4 * c := by omega
      have h3 : 4 * c ≤ 2 ^ (4 * c) := (Nat.lt_two_pow_self (n := 4 * c)).le
      have h4 : 2 ^ (4 * c) ≤ S ^ (4 * c) := Nat.pow_le_pow_left habn (4 * c)
      calc S₀ ≤ (2 * c + 1) * S := h1
        _ ≤ S ^ (4 * c) * S := Nat.mul_le_mul_right S (h2.trans (h3.trans h4))
        _ = S ^ (4 * c + 1) := (pow_succ S (4 * c)).symm
    have hS'_le : S' ≤ 2 ^ (w * Δ) * S ^ (4 * c + 1) := by
      have h2wd : 1 ≤ 2 ^ (w * Δ) := Nat.one_le_pow _ 2 (by decide)
      calc S' = 2 ^ (w * Δ) * (α + c * n) + 2 ^ (w * Δ) * (β + c * n) + n := rfl
        _ ≤ 2 ^ (w * Δ) * S₀ := by dsimp only [S₀]; nlinarith
        _ ≤ 2 ^ (w * Δ) * S ^ (4 * c + 1) := Nat.mul_le_mul_left _ hS₀_le
    have hlogS' : Real.log (S' : ℝ) ≤
        (c : ℝ) * (n : ℝ) * (w : ℝ) + (4 * (c : ℝ) + 1) * Real.log (S : ℝ) := by
      have hpos : (0 : ℝ) < (S' : ℝ) := by exact_mod_cast (show 0 < S' by omega)
      have h2pos : (0 : ℝ) < ((2 ^ (w * Δ) : ℕ) : ℝ) := by positivity
      have hSpos : (0 : ℝ) < ((S ^ (4 * c + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero (by positivity)
      have hlog_mul : Real.log (S' : ℝ) ≤
          Real.log ((2 ^ (w * Δ) : ℕ) : ℝ) + Real.log ((S ^ (4 * c + 1) : ℕ) : ℝ) := by
        rw [← Real.log_mul h2pos.ne' hSpos.ne']
        exact Real.log_le_log hpos (by exact_mod_cast hS'_le)
      have hlog2_le : Real.log 2 ≤ 1 := by
        have hlt := Real.exp_one_gt_d9
        exact (Real.log_le_log (by norm_num) (by linarith)).trans_eq (Real.log_exp 1)
      have hwΔ : ((w * Δ : ℕ) : ℝ) ≤ (c : ℝ) * (n : ℝ) * (w : ℝ) := by
        exact_mod_cast (show w * Δ ≤ c * n * w by nlinarith)
      rw [Nat.cast_pow, Real.log_pow, Nat.cast_pow, Real.log_pow] at hlog_mul
      push_cast at hlog_mul ⊢
      have hterm1 : ((w : ℝ) * (Δ : ℝ)) * Real.log 2 ≤ (c : ℝ) * (n : ℝ) * (w : ℝ) := by
        calc ((w : ℝ) * (Δ : ℝ)) * Real.log 2 ≤ ((w : ℝ) * (Δ : ℝ)) * 1 := by
              gcongr
          _ ≤ (c : ℝ) * (n : ℝ) * (w : ℝ) := by
              have : (w : ℝ) * (Δ : ℝ) = ((w * Δ : ℕ) : ℝ) := by push_cast; ring
              linarith
      linarith
    have hcoeff_nn : 0 ≤ (3024 * (c : ℝ) ^ 2) * ((n : ℝ) ^ 2 * (w : ℝ) ^ 3 * (m : ℝ)) := by
      positivity
    calc (3024 * (c : ℝ) ^ 2) *
          ((n : ℝ) ^ 2 * (w : ℝ) ^ 3 * (m : ℝ) * Real.log (S' : ℝ))
        = ((3024 * (c : ℝ) ^ 2) * ((n : ℝ) ^ 2 * (w : ℝ) ^ 3 * (m : ℝ))) *
            Real.log (S' : ℝ) := by ring
      _ ≤ ((3024 * (c : ℝ) ^ 2) * ((n : ℝ) ^ 2 * (w : ℝ) ^ 3 * (m : ℝ))) *
            ((c : ℝ) * (n : ℝ) * (w : ℝ) + (4 * (c : ℝ) + 1) * Real.log (S : ℝ)) :=
          mul_le_mul_of_nonneg_left hlogS' hcoeff_nn
      _ = (3024 * (c : ℝ) ^ 2) *
            ((c : ℝ) * (n : ℝ) ^ 3 * (w : ℝ) ^ 4 * (m : ℝ) +
              (4 * (c : ℝ) + 1) * (n : ℝ) ^ 2 * (w : ℝ) ^ 3 * (m : ℝ) *
                Real.log (S : ℝ)) := by ring

/-- **Uncapped inherited continuum CG cut-wave bound (`pseudoDim` form, `arxiv.tex`
lines 225–226)**: on `BoundedBCNode n m α β`,
$\mathrm{Pdim}(\{\mathrm{cost}_{\mu, \lambda}\}) =
O(n^3 w^4 m + n^2 w^3 m \log(\alpha + \beta + n))$. -/
theorem pseudoDim_inheritedArbCGCutEngine_le {n m w α β c Δ : ℕ}
    (hm : 1 ≤ m) (hw : 1 ≤ w) (habn : 2 ≤ α + β + n) (hΔ : Δ ≤ c * n)
    (branchVar : BCNode n → Option (Fin n))
    (fathomFn : PartialTree (BCNode n) → TreePath (BCNode n) → Option (CGCutWave n) → Bool)
    (cost : PartialTree (BCNode n) → ℝ)
    (n₁ n₂ : PartialTree (BCNode n) → TreePath (BCNode n) → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : PartialTree (BCNode n) → TreePath (BCNode n) → CGCutWave n → ℝ)
    (ha₁ : IsPathWiseActionFn a₁) (ha₂ : IsPathWiseActionFn a₂) :
    pseudoDim
      ((fun f : BCNode n → ℝ ↦ f ∘ Subtype.val) ''
        treeCostClass (inheritedArbCGCutEngine w branchVar fathomFn) cost n₁ n₂ a₁ a₂ Δ :
        Set (BoundedBCNode n m α β → ℝ)) ≤
      (Nat.floor ((3024 * (c : ℝ) ^ 2) *
        ((c : ℝ) * (n : ℝ) ^ 3 * (w : ℝ) ^ 4 * (m : ℝ) +
          (4 * (c : ℝ) + 1) * (n : ℝ) ^ 2 * (w : ℝ) ^ 3 * (m : ℝ) *
            Real.log ((α + β + n : ℕ) : ℝ))) : ℕ∞) :=
  pseudoDim_le_iff_hasPseudoDimLe.mpr
    (hasPseudoDimLe_inheritedArbCGCutEngine hm hw habn hΔ branchVar fathomFn
      cost n₁ n₂ hn₁ hn₂ a₁ a₂ ha₁ ha₂)

/-- Uniform sample complexity guarantee on `BoundedBCNode n m α β` for uncapped inherited
`inheritedArbCGCutEngine` (`arxiv.tex` line 226). -/
theorem isUniformSampleComplexity_inheritedArbCGCutEngine {n m w α β c Δ : ℕ}
    [MeasurableSpace (BoundedBCNode n m α β)]
    (hm : 1 ≤ m) (hw : 1 ≤ w) (habn : 2 ≤ α + β + n) (hΔ : Δ ≤ c * n)
    (branchVar : BCNode n → Option (Fin n))
    (fathomFn : PartialTree (BCNode n) → TreePath (BCNode n) → Option (CGCutWave n) → Bool)
    (cost : PartialTree (BCNode n) → ℝ)
    (n₁ n₂ : PartialTree (BCNode n) → TreePath (BCNode n) → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : PartialTree (BCNode n) → TreePath (BCNode n) → CGCutWave n → ℝ)
    (ha₁ : IsPathWiseActionFn a₁) (ha₂ : IsPathWiseActionFn a₂)
    (hsep : HasCountablePointwiseDense
      ((fun f : BCNode n → ℝ ↦ f ∘ Subtype.val) ''
        treeCostClass (inheritedArbCGCutEngine w branchVar fathomFn) cost n₁ n₂ a₁ a₂ Δ :
        Set (BoundedBCNode n m α β → ℝ)))
    (hmeas : ∀ f ∈ ((fun f : BCNode n → ℝ ↦ f ∘ Subtype.val) ''
      treeCostClass (inheritedArbCGCutEngine w branchVar fathomFn) cost n₁ n₂ a₁ a₂ Δ :
      Set (BoundedBCNode n m α β → ℝ)), Measurable f)
    {H ε δ : ℝ} (hH : 0 < H)
    (hbdd : ∀ f ∈ ((fun f : BCNode n → ℝ ↦ f ∘ Subtype.val) ''
      treeCostClass (inheritedArbCGCutEngine w branchVar fathomFn) cost n₁ n₂ a₁ a₂ Δ :
      Set (BoundedBCNode n m α β → ℝ)), ∀ q : BoundedBCNode n m α β, |f q| ≤ H)
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    IsUniformSampleComplexity
      ((fun f : BCNode n → ℝ ↦ f ∘ Subtype.val) ''
        treeCostClass (inheritedArbCGCutEngine w branchVar fathomFn) cost n₁ n₂ a₁ a₂ Δ :
        Set (BoundedBCNode n m α β → ℝ)) ε δ
      (uniformSampleBound H ε δ
        (Nat.floor ((3024 * (c : ℝ) ^ 2) *
          ((c : ℝ) * (n : ℝ) ^ 3 * (w : ℝ) ^ 4 * (m : ℝ) +
            (4 * (c : ℝ) + 1) * (n : ℝ) ^ 2 * (w : ℝ) ^ 3 * (m : ℝ) *
              Real.log ((α + β + n : ℕ) : ℝ))))) :=
  isUniformSampleComplexity_uniformSampleBound
    (hasPseudoDimLe_inheritedArbCGCutEngine hm hw habn hΔ branchVar fathomFn
      cost n₁ n₂ hn₁ hn₂ a₁ a₂ ha₁ ha₂)
    hsep hmeas hH hbdd hε hδ0 hδ1

end Papers.arxiv_2111_11207
