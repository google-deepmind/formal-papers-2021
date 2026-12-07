module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shailesh Trivedi,
   "Bounded point evaluation for operators with the wandering subspace property",
   arXiv:2109.10846 (v2), https://arxiv.org/abs/2109.10846.
   Original paper copyright (c) 2021 Shailesh Trivedi, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Bounded Point Evaluations for Operators with the Wandering Subspace Property

Formalization under standard Lean axioms of the general theory of bounded point evaluations and
the continuous evaluation operators $E_w$ from Section 2 of Shailesh Trivedi, *Bounded point
evaluation for operators with the wandering subspace property* (`arXiv:2109.10846v2`).

Let $T$ be a bounded $\mathbb{C}$-linear operator on a complex Hilbert space $H$ (without requiring
separability). A closed subspace $M \subseteq H$ is cyclic for $T$ when the closed linear span
$\bigvee_{n \in \mathbb{N}} T^n(M)$ equals $H$, and $T$ has the wandering subspace property when
$\ker T^*$ is cyclic for $T$. Modeling $\ker T^*$-valued polynomials
$\mathcal{P}(\mathbb{C}, \ker T^*)$ by finitely supported sequences
`ℕ →₀ ↥(LinearMap.ker T.adjoint.toLinearMap)`, we formalize:

1. **Cyclic subspaces and the wandering subspace property** (`cyclicSpan`, `IsCyclicSubspace`,
   `IsFinitelyCyclic`, `HasWanderingSubspaceProperty`), shift invariance
   `cyclicSpan_sub_smul_eq`, benchmark examples (`0` and `id`), and nontriviality of $\ker T^*$
   on nontrivial spaces.
2. **$\ker T^*$-valued polynomial evaluation** (`evalKerPoly`, `evalOpKerPoly`, and their bundled
   linear maps), shift identities under `Finsupp.mapDomain (· + 1)`, density of $\{p(T)\}$
   characterizing the wandering subspace property (`denseRange_evalOpKerPoly_iff`), and the
   inner-product identity against eigenvectors in $\ker(T^* - \overline{w} I)$.
3. **Bounded point evaluations and the continuous extension $E_w$**
   (`IsBoundedPointEvaluation`, `bpe`, `bpeEval`), agreement on polynomial evaluations and on
   $\ker T^*$, surjectivity, and uniqueness.
4. **Structural properties of $\mathrm{bpe}(T)$ and $E_w$**: $0 \in \mathrm{bpe}(T)$ and
   $\mathrm{bpe}(T) \subseteq \overline{\sigma_p(T^*)}$; invertibility of
   $E_w^* : \ker T^* \to \ker(T^* - \overline{w} I)$
   (`HasWanderingSubspaceProperty.adjointBpeEvalEquiv`);
   $\ker E_w = \overline{\mathrm{ran}(T - w I)}$; invertibility of $E_w E_w^*$ on $\ker T^*$ with
   $E_0 = P_{\ker T^*}$ and $E_0 E_0^* = I_{\ker T^*}$; and the intertwining law
   $E_w T^n x = w^n E_w x$.

## Main declarations

* `Papers.arxiv_2109_10846.cyclicSpan`, `Papers.arxiv_2109_10846.IsCyclicSubspace`,
  `Papers.arxiv_2109_10846.IsFinitelyCyclic`,
  `Papers.arxiv_2109_10846.HasWanderingSubspaceProperty`,
  `Papers.arxiv_2109_10846.cyclicSpan_sub_smul_eq`
* `Papers.arxiv_2109_10846.evalKerPoly`, `Papers.arxiv_2109_10846.evalOpKerPoly`,
  `Papers.arxiv_2109_10846.evalKerPolyLM`, `Papers.arxiv_2109_10846.evalOpKerPolyLM`,
  `Papers.arxiv_2109_10846.denseRange_evalOpKerPoly_iff`
* `Papers.arxiv_2109_10846.IsBoundedPointEvaluation`, `Papers.arxiv_2109_10846.bpe`,
  `Papers.arxiv_2109_10846.bpeEval`,
  `Papers.arxiv_2109_10846.HasWanderingSubspaceProperty.surjective_bpeEval`,
  `Papers.arxiv_2109_10846.HasWanderingSubspaceProperty.bpeEval_unique`
* `Papers.arxiv_2109_10846.zero_mem_bpe`,
  `Papers.arxiv_2109_10846.HasWanderingSubspaceProperty.bpe_subset_conj_eigenvalues_adjoint`,
  `Papers.arxiv_2109_10846.HasWanderingSubspaceProperty.range_adjoint_bpeEval`,
  `Papers.arxiv_2109_10846.HasWanderingSubspaceProperty.adjointBpeEvalEquiv`,
  `Papers.arxiv_2109_10846.HasWanderingSubspaceProperty.ker_bpeEval_eq_topologicalClosure_range`,
  `Papers.arxiv_2109_10846.HasWanderingSubspaceProperty.isUnit_bpeEval_comp_adjoint`,
  `Papers.arxiv_2109_10846.HasWanderingSubspaceProperty.bpeEval_zero_eq_orthogonalProjectionOnto`,
  `Papers.arxiv_2109_10846.HasWanderingSubspaceProperty.bpeEval_zero_comp_adjoint`,
  `Papers.arxiv_2109_10846.HasWanderingSubspaceProperty.bpeEval_pow_apply`

## Source correspondence

* Section 2 cyclic subspaces, wandering subspace property, and $\mathcal{P}(\mathbb{C}, \ker T^*)$
  (`arXiv:2109.10846v2`, `main.tex`, lines 417–426, eq. (2.1)):
  `cyclicSpan`, `IsCyclicSubspace`, `IsFinitelyCyclic`, `HasWanderingSubspaceProperty`,
  `evalKerPoly`, `evalOpKerPoly`, `denseRange_evalOpKerPoly_iff`,
  `inner_right_evalOpKerPoly`, `inner_left_evalOpKerPoly`.
* Definition 2.1 and continuous extension $E_w$ (`arXiv:2109.10846v2`, `main.tex`, lines 427–441):
  `IsBoundedPointEvaluation`, `bpe`, `bpeEval`,
  `HasWanderingSubspaceProperty.bpeEval_evalOpKerPoly`,
  `HasWanderingSubspaceProperty.bpeEval_coe_ker`,
  `HasWanderingSubspaceProperty.surjective_bpeEval`,
  `HasWanderingSubspaceProperty.bpeEval_unique`.
* Proposition 2.2 (`arXiv:2109.10846v2`, `main.tex`, lines 443–490):
  - `(i)`: `zero_mem_bpe`,
    `HasWanderingSubspaceProperty.bpe_subset_conj_eigenvalues_adjoint`.
  - `(ii)`: `HasWanderingSubspaceProperty.adjoint_bpeEval_mem_ker`,
    `HasWanderingSubspaceProperty.norm_le_norm_adjoint_bpeEval`,
    `HasWanderingSubspaceProperty.range_adjoint_bpeEval`,
    `HasWanderingSubspaceProperty.adjointBpeEvalEquiv`.
  - `(iii)`: `HasWanderingSubspaceProperty.ker_bpeEval_eq_topologicalClosure_range`.
  - `(iv)`: `HasWanderingSubspaceProperty.isUnit_bpeEval_comp_adjoint`,
    `HasWanderingSubspaceProperty.bpeEval_zero_eq_orthogonalProjectionOnto`,
    `HasWanderingSubspaceProperty.adjoint_bpeEval_zero_apply`,
    `HasWanderingSubspaceProperty.bpeEval_zero_comp_adjoint`.
  - `(v)`: `HasWanderingSubspaceProperty.bpeEval_pow_apply`,
    `HasWanderingSubspaceProperty.bpeEval_apply_apply`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_10846

open ContinuousLinearMap
open scoped InnerProductSpace Pointwise

/-! ### 1. Cyclic subspaces and the wandering subspace property -/

section Cyclic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The closed cyclic subspace $\bigvee_{n \in \mathbb{N}} T^n(M)$ generated by a submodule $M$
under iterates of a continuous linear operator $T$. -/
def cyclicSpan (T : H →L[ℂ] H) (M : Submodule ℂ H) : Submodule ℂ H :=
  (⨆ n : ℕ, M.map (T ^ n).toLinearMap).topologicalClosure

/-- Unfolding identity for `cyclicSpan`. -/
theorem cyclicSpan_def (T : H →L[ℂ] H) (M : Submodule ℂ H) :
    cyclicSpan T M = (⨆ n : ℕ, M.map (T ^ n).toLinearMap).topologicalClosure := by
  rfl

/-- A submodule $M \subseteq H$ is a cyclic subspace for $T$ if $M$ is closed and the closed linear
span of $\bigcup_{n \in \mathbb{N}} T^n(M)$ is all of $H$. -/
def IsCyclicSubspace (T : H →L[ℂ] H) (M : Submodule ℂ H) : Prop :=
  IsClosed (M : Set H) ∧ cyclicSpan T M = ⊤

/-- Unfolding equivalence for `IsCyclicSubspace`. -/
theorem isCyclicSubspace_def (T : H →L[ℂ] H) (M : Submodule ℂ H) :
    IsCyclicSubspace T M ↔ IsClosed (M : Set H) ∧ cyclicSpan T M = ⊤ := by
  rfl

/-- A continuous linear operator $T$ is finitely cyclic if it admits a finite-dimensional cyclic
subspace. -/
def IsFinitelyCyclic (T : H →L[ℂ] H) : Prop :=
  ∃ M : Submodule ℂ H, IsCyclicSubspace T M ∧ FiniteDimensional ℂ ↥M

/-- Unfolding equivalence for `IsFinitelyCyclic`. -/
theorem isFinitelyCyclic_def (T : H →L[ℂ] H) :
    IsFinitelyCyclic T ↔ ∃ M : Submodule ℂ H, IsCyclicSubspace T M ∧ FiniteDimensional ℂ ↥M := by
  rfl

private lemma iSup_map_add_smul_id_pow_le (S : H →L[ℂ] H) (c : ℂ) (M : Submodule ℂ H) :
    (⨆ n : ℕ, M.map ((S + c • ContinuousLinearMap.id ℂ H) ^ n).toLinearMap) ≤
      ⨆ n : ℕ, M.map (S ^ n).toLinearMap := by
  let W : Submodule ℂ H := ⨆ n : ℕ, M.map (S ^ n).toLinearMap
  have hS : ∀ v ∈ W, S v ∈ W := by
    have hmap : W.map S.toLinearMap ≤ W := by
      rw [Submodule.map_iSup]
      refine iSup_le fun n ↦ ?_
      rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
      refine Submodule.mem_iSup_of_mem (n + 1) ⟨m, hm, ?_⟩
      simp only [coe_coe, pow_succ', mul_apply_eq_comp]
    exact fun v hv ↦ hmap ⟨v, hv, rfl⟩
  have hpow : ∀ (n : ℕ) {m : H}, m ∈ M → ((S + c • ContinuousLinearMap.id ℂ H) ^ n) m ∈ W := by
    intro n
    induction n with
    | zero =>
      intro m hm
      exact Submodule.mem_iSup_of_mem 0 ⟨m, hm, by simp⟩
    | succ n ih =>
      intro m hm
      rw [pow_succ', mul_apply_eq_comp, add_apply, smul_apply, id_apply]
      exact W.add_mem (hS _ (ih hm)) (W.smul_mem c (ih hm))
  refine iSup_le fun n ↦ ?_
  rintro _ ⟨m, hm, rfl⟩
  exact hpow n hm

/-- Shifting an operator $T$ by a scalar multiple of the identity leaves its closed cyclic span
$\bigvee_{n \in \mathbb{N}} (T - w I)^n(M)$ unchanged. -/
theorem cyclicSpan_sub_smul_eq (T : H →L[ℂ] H) (w : ℂ) (M : Submodule ℂ H) :
    cyclicSpan (T - w • ContinuousLinearMap.id ℂ H) M = cyclicSpan T M := by
  rw [cyclicSpan_def, cyclicSpan_def]
  congr 1
  refine le_antisymm ?_ ?_
  · have h := iSup_map_add_smul_id_pow_le T (-w) M
    simpa [sub_eq_add_neg, neg_smul] using h
  · have h := iSup_map_add_smul_id_pow_le (T - w • ContinuousLinearMap.id ℂ H) w M
    simpa [sub_add_cancel] using h

private lemma topologicalClosure_bot_eq_bot :
    (⊥ : Submodule ℂ H).topologicalClosure = ⊥ := by
  have hbot : (⊥ : Submodule ℂ H) = LinearMap.ker (ContinuousLinearMap.id ℂ H).toLinearMap := by
    ext
    simp
  rw [hbot]
  exact (ContinuousLinearMap.id ℂ H).isClosed_ker.submodule_topologicalClosure_eq

end Cyclic

section Wandering

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A continuous linear operator $T$ on a complex Hilbert space has the wandering subspace property
if $\ker T^*$ is a cyclic subspace for $T$. -/
def HasWanderingSubspaceProperty (T : H →L[ℂ] H) : Prop :=
  IsCyclicSubspace T (LinearMap.ker T.adjoint.toLinearMap)

/-- Unfolding equivalence for `HasWanderingSubspaceProperty`. -/
theorem hasWanderingSubspaceProperty_def (T : H →L[ℂ] H) :
    HasWanderingSubspaceProperty T ↔
      IsCyclicSubspace T (LinearMap.ker T.adjoint.toLinearMap) := by
  rfl

/-- Since $\ker T^*$ is automatically closed, $T$ has the wandering subspace property if and only
if the closed cyclic span of $\ker T^*$ equals $\top$. -/
@[simp, grind =]
theorem hasWanderingSubspaceProperty_iff (T : H →L[ℂ] H) :
    HasWanderingSubspaceProperty T ↔
      cyclicSpan T (LinearMap.ker T.adjoint.toLinearMap) = ⊤ :=
  and_iff_right T.adjoint.isClosed_ker

/-- If $T$ has the wandering subspace property and $\ker T^*$ is finite-dimensional, then $T$ is
finitely cyclic. -/
theorem HasWanderingSubspaceProperty.isFinitelyCyclic {T : H →L[ℂ] H}
    (hT : HasWanderingSubspaceProperty T)
    [FiniteDimensional ℂ ↥(LinearMap.ker T.adjoint.toLinearMap)] :
    IsFinitelyCyclic T :=
  ⟨LinearMap.ker T.adjoint.toLinearMap, hT, inferInstance⟩

/-- The zero operator on any complex Hilbert space has the wandering subspace property. -/
theorem hasWanderingSubspaceProperty_zero :
    HasWanderingSubspaceProperty (0 : H →L[ℂ] H) := by
  rw [hasWanderingSubspaceProperty_iff, cyclicSpan_def, eq_top_iff]
  refine le_trans ?_ (Submodule.le_topologicalClosure _)
  refine le_iSup_of_le 0 ?_
  intro x _
  exact ⟨x, by simp, by simp⟩

/-- On a nontrivial complex Hilbert space, the identity operator does not have the wandering
subspace property because $\ker I^* = \{0\}$. -/
theorem not_hasWanderingSubspaceProperty_id [Nontrivial H] :
    ¬ HasWanderingSubspaceProperty (ContinuousLinearMap.id ℂ H) := by
  rw [hasWanderingSubspaceProperty_iff, cyclicSpan_def]
  have hker : LinearMap.ker (ContinuousLinearMap.id ℂ H).adjoint.toLinearMap = ⊥ := by
    simp [adjoint_id]
  rw [hker]
  have hsup : (⨆ n : ℕ, (⊥ : Submodule ℂ H).map ((ContinuousLinearMap.id ℂ H) ^ n).toLinearMap) =
      ⊥ := by simp
  rw [hsup, topologicalClosure_bot_eq_bot]
  exact bot_ne_top

/-- If $T$ has the wandering subspace property on a nontrivial Hilbert space $H$, then the
wandering subspace $\ker T^*$ is nontrivial. -/
theorem HasWanderingSubspaceProperty.nontrivial_ker_adjoint [Nontrivial H] {T : H →L[ℂ] H}
    (hT : HasWanderingSubspaceProperty T) :
    Nontrivial ↥(LinearMap.ker T.adjoint.toLinearMap) := by
  rw [Submodule.nontrivial_iff_ne_bot]
  intro hbot
  rw [hasWanderingSubspaceProperty_iff, cyclicSpan_def, hbot] at hT
  have hsup : (⨆ n : ℕ, (⊥ : Submodule ℂ H).map (T ^ n).toLinearMap) = ⊥ := by simp
  rw [hsup, topologicalClosure_bot_eq_bot] at hT
  exact bot_ne_top hT

/-! ### 2. $\ker T^*$-valued polynomials -/

/-- Pointwise evaluation $p(w) = \sum_n w^n x_n \in \ker T^*$ of a $\ker T^*$-valued polynomial
$p$ at a complex number $w$. -/
noncomputable def evalKerPoly (T : H →L[ℂ] H) (w : ℂ)
    (p : ℕ →₀ ↥(LinearMap.ker T.adjoint.toLinearMap)) :
    ↥(LinearMap.ker T.adjoint.toLinearMap) :=
  p.sum fun n x ↦ w ^ n • x

/-- Unfolding identity for `evalKerPoly`. -/
theorem evalKerPoly_def (T : H →L[ℂ] H) (w : ℂ)
    (p : ℕ →₀ ↥(LinearMap.ker T.adjoint.toLinearMap)) :
    evalKerPoly T w p = p.sum fun n x ↦ w ^ n • x := by
  rfl

/-- Operator evaluation $p(T) = \sum_n T^n x_n \in H$ of a $\ker T^*$-valued polynomial $p$. -/
noncomputable def evalOpKerPoly (T : H →L[ℂ] H)
    (p : ℕ →₀ ↥(LinearMap.ker T.adjoint.toLinearMap)) : H :=
  p.sum fun n x ↦ (T ^ n) (x : H)

/-- Unfolding identity for `evalOpKerPoly`. -/
theorem evalOpKerPoly_def (T : H →L[ℂ] H)
    (p : ℕ →₀ ↥(LinearMap.ker T.adjoint.toLinearMap)) :
    evalOpKerPoly T p = p.sum fun n x ↦ (T ^ n) (x : H) := by
  rfl

@[simp, grind =]
theorem evalKerPoly_zero (T : H →L[ℂ] H) (w : ℂ) :
    evalKerPoly T w 0 = 0 := by
  simp [evalKerPoly]

@[simp, grind =]
theorem evalKerPoly_add (T : H →L[ℂ] H) (w : ℂ)
    (p q : ℕ →₀ ↥(LinearMap.ker T.adjoint.toLinearMap)) :
    evalKerPoly T w (p + q) = evalKerPoly T w p + evalKerPoly T w q :=
  Finsupp.sum_add_index' (fun _ ↦ smul_zero _) (fun _ _ _ ↦ smul_add _ _ _)

@[simp, grind =]
theorem evalKerPoly_smul (T : H →L[ℂ] H) (w c : ℂ)
    (p : ℕ →₀ ↥(LinearMap.ker T.adjoint.toLinearMap)) :
    evalKerPoly T w (c • p) = c • evalKerPoly T w p := by
  rw [evalKerPoly, Finsupp.sum_smul_index' (fun _ ↦ smul_zero _), evalKerPoly, Finsupp.smul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  exact smul_comm (w ^ n) c (p n)

@[simp, grind =]
theorem evalKerPoly_single (T : H →L[ℂ] H) (w : ℂ) (n : ℕ)
    (x : ↥(LinearMap.ker T.adjoint.toLinearMap)) :
    evalKerPoly T w (Finsupp.single n x) = w ^ n • x :=
  Finsupp.sum_single_index (smul_zero _)

@[simp, grind =]
theorem evalKerPoly_zero_left (T : H →L[ℂ] H)
    (p : ℕ →₀ ↥(LinearMap.ker T.adjoint.toLinearMap)) :
    evalKerPoly T 0 p = p 0 := by
  rw [evalKerPoly, Finsupp.sum]
  by_cases h0 : 0 ∈ p.support
  · rw [← Finset.add_sum_erase _ _ h0]
    have hrest : ∑ n ∈ p.support.erase 0, (0 : ℂ) ^ n • p n = 0 := by
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      rw [zero_pow (Finset.ne_of_mem_erase hn), zero_smul]
    simp [hrest]
  · rw [Finsupp.notMem_support_iff.mp h0]
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    have hn0 : n ≠ 0 := fun h ↦ h0 (h ▸ hn)
    rw [zero_pow hn0, zero_smul]

@[simp, grind =]
theorem evalKerPoly_mapDomain_succ (T : H →L[ℂ] H) (w : ℂ)
    (p : ℕ →₀ ↥(LinearMap.ker T.adjoint.toLinearMap)) :
    evalKerPoly T w (p.mapDomain (· + 1)) = w • evalKerPoly T w p := by
  rw [evalKerPoly, Finsupp.sum_mapDomain_index_inj Nat.succ_injective, evalKerPoly,
    Finsupp.smul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  dsimp only
  rw [pow_succ', mul_smul]

@[simp, grind =]
theorem evalOpKerPoly_zero (T : H →L[ℂ] H) :
    evalOpKerPoly T 0 = 0 := by
  simp [evalOpKerPoly]

@[simp, grind =]
theorem evalOpKerPoly_add (T : H →L[ℂ] H)
    (p q : ℕ →₀ ↥(LinearMap.ker T.adjoint.toLinearMap)) :
    evalOpKerPoly T (p + q) = evalOpKerPoly T p + evalOpKerPoly T q :=
  Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp)

@[simp, grind =]
theorem evalOpKerPoly_smul (T : H →L[ℂ] H) (c : ℂ)
    (p : ℕ →₀ ↥(LinearMap.ker T.adjoint.toLinearMap)) :
    evalOpKerPoly T (c • p) = c • evalOpKerPoly T p := by
  rw [evalOpKerPoly, Finsupp.sum_smul_index' (fun _ ↦ by simp), evalOpKerPoly, Finsupp.smul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp

@[simp, grind =]
theorem evalOpKerPoly_single (T : H →L[ℂ] H) (n : ℕ)
    (x : ↥(LinearMap.ker T.adjoint.toLinearMap)) :
    evalOpKerPoly T (Finsupp.single n x) = (T ^ n) (x : H) :=
  Finsupp.sum_single_index (by simp)

@[simp, grind =]
theorem evalOpKerPoly_mapDomain_succ (T : H →L[ℂ] H)
    (p : ℕ →₀ ↥(LinearMap.ker T.adjoint.toLinearMap)) :
    evalOpKerPoly T (p.mapDomain (· + 1)) = T (evalOpKerPoly T p) := by
  rw [evalOpKerPoly, Finsupp.sum_mapDomain_index_inj Nat.succ_injective, evalOpKerPoly,
    Finsupp.sum, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [pow_succ', mul_apply_eq_comp]

/-- Pointwise evaluation $p \mapsto p(w)$ of $\ker T^*$-valued polynomials bundled as a
$\mathbb{C}$-linear map. -/
noncomputable def evalKerPolyLM (T : H →L[ℂ] H) (w : ℂ) :
    (ℕ →₀ ↥(LinearMap.ker T.adjoint.toLinearMap)) →ₗ[ℂ]
      ↥(LinearMap.ker T.adjoint.toLinearMap) where
  toFun := evalKerPoly T w
  map_add' := evalKerPoly_add T w
  map_smul' := evalKerPoly_smul T w

@[simp, grind =]
theorem coe_evalKerPolyLM (T : H →L[ℂ] H) (w : ℂ) :
    ⇑(evalKerPolyLM T w) = evalKerPoly T w := by
  rfl

/-- Unfolding identity for applying `evalKerPolyLM`. -/
theorem evalKerPolyLM_apply (T : H →L[ℂ] H) (w : ℂ)
    (p : ℕ →₀ ↥(LinearMap.ker T.adjoint.toLinearMap)) :
    evalKerPolyLM T w p = evalKerPoly T w p := by
  rfl

/-- Operator evaluation $p \mapsto p(T)$ of $\ker T^*$-valued polynomials bundled as a
$\mathbb{C}$-linear map into $H$. -/
noncomputable def evalOpKerPolyLM (T : H →L[ℂ] H) :
    (ℕ →₀ ↥(LinearMap.ker T.adjoint.toLinearMap)) →ₗ[ℂ] H where
  toFun := evalOpKerPoly T
  map_add' := evalOpKerPoly_add T
  map_smul' := evalOpKerPoly_smul T

@[simp, grind =]
theorem coe_evalOpKerPolyLM (T : H →L[ℂ] H) :
    ⇑(evalOpKerPolyLM T) = evalOpKerPoly T := by
  rfl

/-- Unfolding identity for applying `evalOpKerPolyLM`. -/
theorem evalOpKerPolyLM_apply (T : H →L[ℂ] H)
    (p : ℕ →₀ ↥(LinearMap.ker T.adjoint.toLinearMap)) :
    evalOpKerPolyLM T p = evalOpKerPoly T p := by
  rfl

/-- The range of $p \mapsto p(T)$ on $\mathcal{P}(\mathbb{C}, \ker T^*)$ equals the algebraic span
$\sum_{n \in \mathbb{N}} T^n(\ker T^*)$. -/
theorem range_evalOpKerPolyLM (T : H →L[ℂ] H) :
    LinearMap.range (evalOpKerPolyLM T) =
      ⨆ n : ℕ, (LinearMap.ker T.adjoint.toLinearMap).map (T ^ n).toLinearMap := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨p, rfl⟩
    rw [coe_evalOpKerPolyLM, evalOpKerPoly_def, Finsupp.sum]
    refine Submodule.sum_mem _ fun n _ ↦ ?_
    exact Submodule.mem_iSup_of_mem n ⟨(p n : H), (p n).2, rfl⟩
  · refine iSup_le fun n ↦ ?_
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨Finsupp.single n ⟨x, hx⟩, ?_⟩
    rw [evalOpKerPolyLM_apply, evalOpKerPoly_single]
    rfl

/-- The topological closure of the range of $p \mapsto p(T)$ equals the cyclic span of $\ker T^*$.
-/
theorem topologicalClosure_range_evalOpKerPolyLM (T : H →L[ℂ] H) :
    (LinearMap.range (evalOpKerPolyLM T)).topologicalClosure =
      cyclicSpan T (LinearMap.ker T.adjoint.toLinearMap) := by
  rw [range_evalOpKerPolyLM, cyclicSpan_def]

/-- The set $\{p(T) : p \in \mathcal{P}(\mathbb{C}, \ker T^*)\}$ is dense in $H$ if and only if $T$
has the wandering subspace property. -/
@[simp, grind =]
theorem denseRange_evalOpKerPoly_iff (T : H →L[ℂ] H) :
    DenseRange (evalOpKerPoly T) ↔ HasWanderingSubspaceProperty T := by
  rw [DenseRange, ← coe_evalOpKerPolyLM, ← LinearMap.coe_range,
    Submodule.dense_iff_topologicalClosure_eq_top, topologicalClosure_range_evalOpKerPolyLM,
    hasWanderingSubspaceProperty_iff]

private lemma inner_right_pow_apply_of_mem_ker_sub {T : H →L[ℂ] H} {w : ℂ} {h : H}
    (hh : h ∈ LinearMap.ker (T.adjoint - star w • ContinuousLinearMap.id ℂ H).toLinearMap)
    (n : ℕ) (x : H) :
    ⟪h, (T ^ n) x⟫_ℂ = ⟪h, w ^ n • x⟫_ℂ := by
  have h1 : T.adjoint h = star w • h := by
    change (T.adjoint - star w • ContinuousLinearMap.id ℂ H) h = 0 at hh
    rwa [sub_apply, smul_apply, id_apply, sub_eq_zero] at hh
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ← adjoint_inner_left, h1, inner_smul_left,
      starRingEnd_apply, star_star, ih, ← inner_smul_right, smul_smul, ← pow_succ']

/-- For any eigenvector $h \in \ker(T^* - \overline{w} I)$ and any $\ker T^*$-valued polynomial $p$,
$\langle h, p(T) \rangle = \langle h, p(w) \rangle$. -/
theorem inner_right_evalOpKerPoly {T : H →L[ℂ] H} {w : ℂ} {h : H}
    (hh : h ∈ LinearMap.ker (T.adjoint - star w • ContinuousLinearMap.id ℂ H).toLinearMap)
    (p : ℕ →₀ ↥(LinearMap.ker T.adjoint.toLinearMap)) :
    ⟪h, evalOpKerPoly T p⟫_ℂ = ⟪h, (evalKerPoly T w p : H)⟫_ℂ := by
  rw [evalOpKerPoly_def, evalKerPoly_def, Finsupp.sum, Finsupp.sum, Submodule.coe_sum,
    inner_sum, inner_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Submodule.coe_smul_of_tower, inner_right_pow_apply_of_mem_ker_sub hh n (p n : H)]

/-- Conjugate-symmetric form of `inner_right_evalOpKerPoly`: for
$h \in \ker(T^* - \overline{w} I)$, $\langle p(T), h \rangle = \langle p(w), h \rangle$. -/
theorem inner_left_evalOpKerPoly {T : H →L[ℂ] H} {w : ℂ} {h : H}
    (hh : h ∈ LinearMap.ker (T.adjoint - star w • ContinuousLinearMap.id ℂ H).toLinearMap)
    (p : ℕ →₀ ↥(LinearMap.ker T.adjoint.toLinearMap)) :
    ⟪evalOpKerPoly T p, h⟫_ℂ = ⟪(evalKerPoly T w p : H), h⟫_ℂ := by
  rw [← inner_conj_symm, inner_right_evalOpKerPoly hh p, inner_conj_symm]

/-! ### 3. Bounded point evaluations and the evaluation operator $E_w$ -/

/-- A complex number $w$ is a bounded point evaluation for $T$ if there exists a constant $c > 0$
such that $\|p(w)\| \le c \|p(T)\|$ for all $\ker T^*$-valued polynomials $p$. -/
def IsBoundedPointEvaluation (T : H →L[ℂ] H) (w : ℂ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ p : ℕ →₀ ↥(LinearMap.ker T.adjoint.toLinearMap),
    ‖evalKerPoly T w p‖ ≤ c * ‖evalOpKerPoly T p‖

/-- Unfolding equivalence for `IsBoundedPointEvaluation`. -/
theorem isBoundedPointEvaluation_def (T : H →L[ℂ] H) (w : ℂ) :
    IsBoundedPointEvaluation T w ↔
      ∃ c : ℝ, 0 < c ∧ ∀ p : ℕ →₀ ↥(LinearMap.ker T.adjoint.toLinearMap),
        ‖evalKerPoly T w p‖ ≤ c * ‖evalOpKerPoly T p‖ := by
  rfl

/-- The set $\mathrm{bpe}(T) \subseteq \mathbb{C}$ of all bounded point evaluations for $T$. -/
def bpe (T : H →L[ℂ] H) : Set ℂ :=
  {w : ℂ | IsBoundedPointEvaluation T w}

/-- Unfolding identity for `bpe`. -/
theorem bpe_def (T : H →L[ℂ] H) :
    bpe T = {w : ℂ | IsBoundedPointEvaluation T w} := by
  rfl

@[simp, grind =]
theorem mem_bpe_iff (T : H →L[ℂ] H) (w : ℂ) :
    w ∈ bpe T ↔ IsBoundedPointEvaluation T w := by
  rfl

/-- The continuous point-evaluation operator $E_w : H \to \ker T^*$ extending $p(T) \mapsto p(w)$
from the dense subspace $\{p(T) : p \in \mathcal{P}(\mathbb{C}, \ker T^*)\}$ when $T$ has the
wandering subspace property and $w \in \mathrm{bpe}(T)$, and `0` otherwise. -/
noncomputable def bpeEval (T : H →L[ℂ] H) (w : ℂ) :
    H →L[ℂ] ↥(LinearMap.ker T.adjoint.toLinearMap) :=
  @ite _ (HasWanderingSubspaceProperty T ∧ w ∈ bpe T) (Classical.propDecidable _)
    ((evalKerPolyLM T w).extendOfNorm (evalOpKerPolyLM T)) 0

/-- Unfolding identity for `bpeEval` when $T$ has the wandering subspace property and
$w \in \mathrm{bpe}(T)$. -/
theorem HasWanderingSubspaceProperty.bpeEval_eq_extendOfNorm {T : H →L[ℂ] H} {w : ℂ}
    (hT : HasWanderingSubspaceProperty T) (hw : w ∈ bpe T) :
    bpeEval T w = (evalKerPolyLM T w).extendOfNorm (evalOpKerPolyLM T) := by
  unfold bpeEval
  exact ite_eq_left_of_eq_true _ _ (eq_true ⟨hT, hw⟩)

theorem HasWanderingSubspaceProperty.bpeEval_evalOpKerPoly {T : H →L[ℂ] H} {w : ℂ}
    (hT : HasWanderingSubspaceProperty T) (hw : w ∈ bpe T)
    (p : ℕ →₀ ↥(LinearMap.ker T.adjoint.toLinearMap)) :
    bpeEval T w (evalOpKerPoly T p) = evalKerPoly T w p := by
  rw [hT.bpeEval_eq_extendOfNorm hw, ← evalOpKerPolyLM_apply, ← evalKerPolyLM_apply]
  refine LinearMap.extendOfNorm_eq (f := evalKerPolyLM T w) (e := evalOpKerPolyLM T) ?_ ?_ p
  · simpa using (denseRange_evalOpKerPoly_iff T).mpr hT
  · rcases hw with ⟨c, _, hc⟩
    exact ⟨c, hc⟩

theorem HasWanderingSubspaceProperty.bpeEval_coe_ker {T : H →L[ℂ] H} {w : ℂ}
    (hT : HasWanderingSubspaceProperty T) (hw : w ∈ bpe T)
    (x : ↥(LinearMap.ker T.adjoint.toLinearMap)) :
    bpeEval T w (x : H) = x := by
  have h := hT.bpeEval_evalOpKerPoly hw (Finsupp.single 0 x)
  simpa using h

/-- For $w \in \mathrm{bpe}(T)$, the point-evaluation operator $E_w : H \to \ker T^*$ is
surjective. -/
theorem HasWanderingSubspaceProperty.surjective_bpeEval {T : H →L[ℂ] H} {w : ℂ}
    (hT : HasWanderingSubspaceProperty T) (hw : w ∈ bpe T) :
    Function.Surjective (bpeEval T w) :=
  fun x ↦ ⟨(x : H), hT.bpeEval_coe_ker hw x⟩

/-- Uniqueness of the continuous extension $E_w$: any continuous linear map
$L : H \to \ker T^*$ satisfying $L(p(T)) = p(w)$ for all $\ker T^*$-valued polynomials $p$ equals
`bpeEval T w`. -/
theorem HasWanderingSubspaceProperty.bpeEval_unique {T : H →L[ℂ] H} {w : ℂ}
    (hT : HasWanderingSubspaceProperty T) (hw : w ∈ bpe T)
    (L : H →L[ℂ] ↥(LinearMap.ker T.adjoint.toLinearMap))
    (hL : ∀ p : ℕ →₀ ↥(LinearMap.ker T.adjoint.toLinearMap),
      L (evalOpKerPoly T p) = evalKerPoly T w p) :
    L = bpeEval T w := by
  rcases hw with ⟨c, hc0, hc⟩
  rw [hT.bpeEval_eq_extendOfNorm ⟨c, hc0, hc⟩]
  symm
  refine LinearMap.extendOfNorm_unique (f := evalKerPolyLM T w) (e := evalOpKerPolyLM T)
    ?_ c hc L ?_
  · simpa using (denseRange_evalOpKerPoly_iff T).mpr hT
  · exact LinearMap.ext fun p ↦ hL p

/-! ### 4. General properties of $\mathrm{bpe}(T)$ and $E_w$ -/

private lemma evalOpKerPoly_eq_coe_zero_add_apply_tail (T : H →L[ℂ] H)
    (p : ℕ →₀ ↥(LinearMap.ker T.adjoint.toLinearMap)) :
    evalOpKerPoly T p =
      (p 0 : H) + T ((p.erase 0).sum fun n x ↦ (T ^ (n - 1)) (x : H)) := by
  have hp : p = Finsupp.single 0 (p 0) + p.erase 0 := (Finsupp.single_add_erase 0 p).symm
  have hsingle : evalOpKerPoly T (Finsupp.single 0 (p 0)) = (p 0 : H) := by simp
  conv_lhs => rw [hp, evalOpKerPoly_add, hsingle]
  congr 1
  rw [evalOpKerPoly_def, Finsupp.sum, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact Finsupp.mem_support_iff.mp hn Finsupp.erase_same
  cases n with
  | zero => exact absurd rfl hn0
  | succ k => rw [Nat.add_sub_cancel, pow_succ', mul_apply_eq_comp]

private lemma inner_coe_ker_apply_eq_zero (T : H →L[ℂ] H)
    (x : ↥(LinearMap.ker T.adjoint.toLinearMap)) (z : H) :
    ⟪(x : H), T z⟫_ℂ = 0 := by
  have hx : T.adjoint (x : H) = 0 := x.2
  rw [← adjoint_inner_left, hx, inner_zero_left]

/-- Zero is always a bounded point evaluation for any bounded linear operator $T$, since
$p(0) \in \ker T^*$ is orthogonal to $\sum_{n \ge 1} T^n x_n \in \mathrm{ran}(T)$. -/
theorem zero_mem_bpe (T : H →L[ℂ] H) : (0 : ℂ) ∈ bpe T := by
  refine ⟨1, one_pos, fun p ↦ ?_⟩
  rw [one_mul, evalKerPoly_zero_left]
  set z : H := (p.erase 0).sum fun n x ↦ (T ^ (n - 1)) (x : H)
  have hdecomp : evalOpKerPoly T p = (p 0 : H) + T z :=
    evalOpKerPoly_eq_coe_zero_add_apply_tail T p
  have horth : ⟪(p 0 : H), T z⟫_ℂ = 0 := inner_coe_ker_apply_eq_zero T (p 0) z
  have hpyth : ‖(p 0 : H) + T z‖ ^ 2 = ‖(p 0 : H)‖ ^ 2 + ‖T z‖ ^ 2 := by
    have hsq := norm_add_sq (𝕜 := ℂ) (p 0 : H) (T z)
    simp only [horth, map_zero, mul_zero, add_zero] at hsq
    linarith
  have hle : ‖(p 0 : H)‖ ^ 2 ≤ ‖evalOpKerPoly T p‖ ^ 2 := by
    rw [hdecomp, hpyth]
    nlinarith [sq_nonneg ‖T z‖]
  have h0 : 0 ≤ ‖evalOpKerPoly T p‖ := norm_nonneg _
  nlinarith [Submodule.norm_coe (p 0)]

/-- For $w \in \mathrm{bpe}(T)$, the point-evaluation operator intertwines $T$ with scalar
multiplication by $w$: $E_w(T x) = w E_w x$. -/
theorem HasWanderingSubspaceProperty.bpeEval_apply_apply {T : H →L[ℂ] H} {w : ℂ}
    (hT : HasWanderingSubspaceProperty T) (hw : w ∈ bpe T) (x : H) :
    bpeEval T w (T x) = w • bpeEval T w x := by
  have hd : DenseRange (evalOpKerPoly T) := (denseRange_evalOpKerPoly_iff T).mpr hT
  have heq : ⇑((bpeEval T w).comp T) = ⇑(w • bpeEval T w) := by
    refine DenseRange.equalizer hd ((bpeEval T w).comp T).continuous
      (w • bpeEval T w).continuous (funext fun p ↦ ?_)
    simp only [Function.comp_apply, comp_apply, smul_apply, ← evalOpKerPoly_mapDomain_succ,
      hT.bpeEval_evalOpKerPoly hw, evalKerPoly_mapDomain_succ]
  exact congr_fun heq x

/-- Iterated intertwining identity for $E_w$: for all $n \in \mathbb{N}$ and $x \in H$,
$E_w(T^n x) = w^n E_w x$. -/
theorem HasWanderingSubspaceProperty.bpeEval_pow_apply {T : H →L[ℂ] H} {w : ℂ}
    (hT : HasWanderingSubspaceProperty T) (hw : w ∈ bpe T) (n : ℕ) (x : H) :
    bpeEval T w ((T ^ n) x) = w ^ n • bpeEval T w x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, hT.bpeEval_apply_apply hw, ih, smul_smul, pow_succ']

/-- For $w \in \mathrm{bpe}(T)$ and $x \in \ker T^*$, the adjoint vector $E_w^* x$ belongs to
$\ker(T^* - \overline{w} I)$. -/
theorem HasWanderingSubspaceProperty.adjoint_bpeEval_mem_ker {T : H →L[ℂ] H} {w : ℂ}
    (hT : HasWanderingSubspaceProperty T) (hw : w ∈ bpe T)
    (x : ↥(LinearMap.ker T.adjoint.toLinearMap)) :
    (bpeEval T w).adjoint x ∈
      LinearMap.ker (T.adjoint - star w • ContinuousLinearMap.id ℂ H).toLinearMap := by
  change (T.adjoint - star w • ContinuousLinearMap.id ℂ H) ((bpeEval T w).adjoint x) = 0
  rw [sub_apply, smul_apply, id_apply, sub_eq_zero]
  refine ext_inner_right ℂ fun y ↦ ?_
  rw [adjoint_inner_left, adjoint_inner_left, hT.bpeEval_apply_apply hw, inner_smul_right,
    inner_smul_left, starRingEnd_apply, star_star, adjoint_inner_left]

/-- The adjoint $E_w^* : \ker T^* \to H$ is expansive: $\|x\| \le \|E_w^* x\|$ for every
$x \in \ker T^*$. -/
theorem HasWanderingSubspaceProperty.norm_le_norm_adjoint_bpeEval {T : H →L[ℂ] H} {w : ℂ}
    (hT : HasWanderingSubspaceProperty T) (hw : w ∈ bpe T)
    (x : ↥(LinearMap.ker T.adjoint.toLinearMap)) :
    ‖x‖ ≤ ‖(bpeEval T w).adjoint x‖ := by
  by_cases hx : ‖x‖ = 0
  · rw [hx]
    exact norm_nonneg _
  · have hxpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
    have hcs := norm_inner_le_norm (𝕜 := ℂ) (x : H) ((bpeEval T w).adjoint x)
    rw [adjoint_inner_right, hT.bpeEval_coe_ker hw] at hcs
    have hnorm : ‖⟪x, x⟫_ℂ‖ = ‖x‖ ^ 2 := by
      simp [inner_self_eq_norm_sq_to_K]
    rw [hnorm, Submodule.norm_coe] at hcs
    nlinarith

/-- On a nontrivial Hilbert space, every bounded point evaluation of an operator $T$ with the
wandering subspace property is the complex conjugate of an eigenvalue of $T^*$. -/
theorem HasWanderingSubspaceProperty.bpe_subset_conj_eigenvalues_adjoint [Nontrivial H]
    {T : H →L[ℂ] H} (hT : HasWanderingSubspaceProperty T) :
    bpe T ⊆ star {μ : ℂ | Module.End.HasEigenvalue (T.adjoint : Module.End ℂ H) μ} := by
  intro w hw
  rw [Set.mem_star]
  have hnt : Nontrivial ↥(LinearMap.ker T.adjoint.toLinearMap) :=
    hT.nontrivial_ker_adjoint
  obtain ⟨x, hx0⟩ := @exists_ne _ hnt 0
  change Module.End.HasEigenvalue (T.adjoint : Module.End ℂ H) (star w)
  rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
  refine ⟨(bpeEval T w).adjoint x, ?_, ?_⟩
  · rw [Module.End.mem_eigenspace_iff]
    have hmem := hT.adjoint_bpeEval_mem_ker hw x
    change (T.adjoint - star w • ContinuousLinearMap.id ℂ H) ((bpeEval T w).adjoint x) = 0 at hmem
    rwa [sub_apply, smul_apply, id_apply, sub_eq_zero] at hmem
  · intro hv0
    have hle := hT.norm_le_norm_adjoint_bpeEval hw x
    rw [hv0, norm_zero] at hle
    exact hx0 (norm_le_zero_iff.mp hle)

/-- Inner-product evaluation formula for eigenvectors in $\ker(T^* - \overline{w} I)$:
$\langle u, z \rangle = \langle u, E_w z \rangle$. -/
theorem HasWanderingSubspaceProperty.inner_right_eq_inner_bpeEval_of_mem_ker {T : H →L[ℂ] H}
    {w : ℂ} (hT : HasWanderingSubspaceProperty T) (hw : w ∈ bpe T) {u : H}
    (hu : u ∈ LinearMap.ker (T.adjoint - star w • ContinuousLinearMap.id ℂ H).toLinearMap)
    (z : H) :
    ⟪u, z⟫_ℂ = ⟪u, (bpeEval T w z : H)⟫_ℂ := by
  have hd : DenseRange (evalOpKerPoly T) := (denseRange_evalOpKerPoly_iff T).mpr hT
  let φ₁ : H →L[ℂ] ℂ := innerSL ℂ u
  let φ₂ : H →L[ℂ] ℂ :=
    (innerSL ℂ u).comp ((LinearMap.ker T.adjoint.toLinearMap).subtypeL.comp (bpeEval T w))
  have heq : ⇑φ₁ = ⇑φ₂ := by
    refine DenseRange.equalizer hd φ₁.continuous φ₂.continuous (funext fun p ↦ ?_)
    simp only [φ₁, φ₂, Function.comp_apply, comp_apply, Submodule.coe_subtypeL,
      Submodule.coe_subtype, innerSL_apply_apply, hT.bpeEval_evalOpKerPoly hw]
    exact inner_right_evalOpKerPoly hu p
  exact congr_fun heq z

private lemma antilipschitzWith_adjoint_bpeEval {T : H →L[ℂ] H} {w : ℂ}
    (hT : HasWanderingSubspaceProperty T) (hw : w ∈ bpe T) :
    AntilipschitzWith 1 (bpeEval T w).adjoint := by
  refine AddMonoidHomClass.antilipschitz_of_bound (bpeEval T w).adjoint fun x ↦ ?_
  simpa using hT.norm_le_norm_adjoint_bpeEval hw x

/-- For $w \in \mathrm{bpe}(T)$, the range of $E_w^*$ equals the eigenspace
$\ker(T^* - \overline{w} I)$. -/
theorem HasWanderingSubspaceProperty.range_adjoint_bpeEval {T : H →L[ℂ] H} {w : ℂ}
    (hT : HasWanderingSubspaceProperty T) (hw : w ∈ bpe T) :
    LinearMap.range (bpeEval T w).adjoint.toLinearMap =
      LinearMap.ker (T.adjoint - star w • ContinuousLinearMap.id ℂ H).toLinearMap := by
  let R : Submodule ℂ H := LinearMap.range (bpeEval T w).adjoint.toLinearMap
  let Kw : Submodule ℂ H :=
    LinearMap.ker (T.adjoint - star w • ContinuousLinearMap.id ℂ H).toLinearMap
  have hle : R ≤ Kw := by
    rintro _ ⟨x, rfl⟩
    exact hT.adjoint_bpeEval_mem_ker hw x
  refine le_antisymm hle fun h hh ↦ ?_
  have hclosed : IsClosed (R : Set H) := by
    change IsClosed (Set.range (bpeEval T w).adjoint)
    exact ((antilipschitzWith_adjoint_bpeEval hT hw).isClosedEmbedding
      (bpeEval T w).adjoint.uniformContinuous).isClosed_range
  have hcomp : CompleteSpace R := hclosed.isComplete.completeSpace_coe
  have horth_proj : R.HasOrthogonalProjection := inferInstance
  set u : H := h - R.starProjection h
  have huKw : u ∈ Kw := Kw.sub_mem hh (hle (R.starProjection_apply_mem h))
  have huOrth : u ∈ Rᗮ := R.sub_starProjection_mem_orthogonal h
  have hEw_u : bpeEval T w u = 0 := by
    refine ext_inner_left ℂ fun x ↦ ?_
    rw [inner_zero_right, ← adjoint_inner_left]
    exact inner_eq_zero_symm.mp
      ((Submodule.mem_orthogonal' R u).mp huOrth ((bpeEval T w).adjoint x) ⟨x, rfl⟩)
  have hu0 : u = 0 := by
    have hin := hT.inner_right_eq_inner_bpeEval_of_mem_ker hw huKw u
    rw [hEw_u, ZeroMemClass.coe_zero, inner_zero_right, inner_self_eq_zero] at hin
    exact hin
  have hEq : h = R.starProjection h := sub_eq_zero.mp hu0
  rw [hEq]
  exact R.starProjection_apply_mem h

/-- For $w \in \mathrm{bpe}(T)$, the corestriction of $E_w^*$ defines a continuous linear
equivalence between $\ker T^*$ and $\ker(T^* - \overline{w} I)$. -/
noncomputable def HasWanderingSubspaceProperty.adjointBpeEvalEquiv {T : H →L[ℂ] H} {w : ℂ}
    (hT : HasWanderingSubspaceProperty T) (hw : w ∈ bpe T) :
    ↥(LinearMap.ker T.adjoint.toLinearMap) ≃L[ℂ]
      ↥(LinearMap.ker (T.adjoint - star w • ContinuousLinearMap.id ℂ H).toLinearMap) :=
  ContinuousLinearEquiv.ofBijective
    (((bpeEval T w).adjoint).codRestrict
      (LinearMap.ker (T.adjoint - star w • ContinuousLinearMap.id ℂ H).toLinearMap)
      (hT.adjoint_bpeEval_mem_ker hw))
    (by
      rw [LinearMap.ker_eq_bot]
      intro x y hxy
      have hval : (bpeEval T w).adjoint x = (bpeEval T w).adjoint y :=
        congr_arg Subtype.val hxy
      have hsub : (bpeEval T w).adjoint (x - y) = 0 := by
        rw [map_sub, sub_eq_zero]
        exact hval
      have hle := hT.norm_le_norm_adjoint_bpeEval hw (x - y)
      rw [hsub, norm_zero] at hle
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hle))
    (by
      rw [LinearMap.range_eq_top]
      rintro ⟨y, hy⟩
      have hy' : y ∈ LinearMap.range (bpeEval T w).adjoint.toLinearMap := by
        rwa [hT.range_adjoint_bpeEval hw]
      rcases hy' with ⟨x, rfl⟩
      exact ⟨x, rfl⟩)

theorem HasWanderingSubspaceProperty.coe_adjointBpeEvalEquiv_apply {T : H →L[ℂ] H} {w : ℂ}
    (hT : HasWanderingSubspaceProperty T) (hw : w ∈ bpe T)
    (x : ↥(LinearMap.ker T.adjoint.toLinearMap)) :
    (hT.adjointBpeEvalEquiv hw x : H) = (bpeEval T w).adjoint x := by
  rfl

private lemma adjoint_sub_smul_id (T : H →L[ℂ] H) (w : ℂ) :
    (T - w • ContinuousLinearMap.id ℂ H).adjoint =
      T.adjoint - star w • ContinuousLinearMap.id ℂ H := by
  ext x
  refine ext_inner_right ℂ fun y ↦ ?_
  rw [sub_apply, smul_apply, id_apply, adjoint_inner_left, sub_apply, smul_apply, id_apply,
    inner_sub_right, inner_sub_left, adjoint_inner_left, inner_smul_right, inner_smul_left,
    starRingEnd_apply, star_star]

/-- For $w \in \mathrm{bpe}(T)$, the kernel of the evaluation operator $E_w$ equals the closure of
the range of $T - w I$. -/
theorem HasWanderingSubspaceProperty.ker_bpeEval_eq_topologicalClosure_range {T : H →L[ℂ] H}
    {w : ℂ} (hT : HasWanderingSubspaceProperty T) (hw : w ∈ bpe T) :
    LinearMap.ker (bpeEval T w).toLinearMap =
      (LinearMap.range (T - w • ContinuousLinearMap.id ℂ H).toLinearMap).topologicalClosure := by
  let Kw : Submodule ℂ H :=
    LinearMap.ker (T.adjoint - star w • ContinuousLinearMap.id ℂ H).toLinearMap
  have hker_closed :
      (LinearMap.ker (bpeEval T w).toLinearMap).topologicalClosure =
        LinearMap.ker (bpeEval T w).toLinearMap :=
    (bpeEval T w).isClosed_ker.submodule_topologicalClosure_eq
  have horth :
      (LinearMap.ker (bpeEval T w).toLinearMap)ᗮ =
        (LinearMap.range (T - w • ContinuousLinearMap.id ℂ H).toLinearMap)ᗮ := by
    calc
      (LinearMap.ker (bpeEval T w).toLinearMap)ᗮ
          = (LinearMap.range (bpeEval T w).adjoint.toLinearMap).topologicalClosure :=
        (bpeEval T w).orthogonal_ker
      _ = Kw.topologicalClosure := by
        rw [hT.range_adjoint_bpeEval hw]
      _ = Kw :=
        (T.adjoint - star w •
          ContinuousLinearMap.id ℂ H).isClosed_ker.submodule_topologicalClosure_eq
      _ = LinearMap.ker (T - w • ContinuousLinearMap.id ℂ H).adjoint.toLinearMap := by
        rw [adjoint_sub_smul_id]
      _ = (LinearMap.range (T - w • ContinuousLinearMap.id ℂ H).toLinearMap)ᗮ :=
        (T - w • ContinuousLinearMap.id ℂ H).orthogonal_range.symm
  rw [← hker_closed, ← Submodule.orthogonal_orthogonal_eq_closure,
    ← Submodule.orthogonal_orthogonal_eq_closure, horth]

/-- Projecting onto $\ker(T^* - \overline{w} I)$ before applying $E_w$ reproduces every vector
$x \in \ker T^*$. -/
theorem HasWanderingSubspaceProperty.bpeEval_starProjection_ker_adjoint_sub {T : H →L[ℂ] H}
    {w : ℂ} (hT : HasWanderingSubspaceProperty T) (hw : w ∈ bpe T)
    (x : ↥(LinearMap.ker T.adjoint.toLinearMap)) :
    bpeEval T w
        ((LinearMap.ker
          (T.adjoint - star w • ContinuousLinearMap.id ℂ H).toLinearMap).starProjection
          (x : H)) = x := by
  let Kw : Submodule ℂ H :=
    LinearMap.ker (T.adjoint - star w • ContinuousLinearMap.id ℂ H).toLinearMap
  have hmem_orth : (x : H) - Kw.starProjection (x : H) ∈ Kwᗮ :=
    Kw.sub_starProjection_mem_orthogonal (x : H)
  have hKw_orth : Kwᗮ = LinearMap.ker (bpeEval T w).toLinearMap := by
    have hKw : Kw = (LinearMap.range (T - w • ContinuousLinearMap.id ℂ H).toLinearMap)ᗮ := by
      rw [ContinuousLinearMap.orthogonal_range, adjoint_sub_smul_id]
    rw [hKw, Submodule.orthogonal_orthogonal_eq_closure,
      hT.ker_bpeEval_eq_topologicalClosure_range hw]
  have hker : bpeEval T w ((x : H) - Kw.starProjection (x : H)) = 0 := by
    rwa [hKw_orth] at hmem_orth
  rw [map_sub, sub_eq_zero] at hker
  rw [← hker, hT.bpeEval_coe_ker hw x]

/-- For every $w \in \mathrm{bpe}(T)$, the operator $E_w E_w^*$ is an invertible bounded linear
operator on $\ker T^*$. -/
theorem HasWanderingSubspaceProperty.isUnit_bpeEval_comp_adjoint {T : H →L[ℂ] H} {w : ℂ}
    (hT : HasWanderingSubspaceProperty T) (hw : w ∈ bpe T) :
    IsUnit ((bpeEval T w).comp (bpeEval T w).adjoint) := by
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  refine ⟨?_, ?_⟩
  · rw [coe_comp, self_comp_adjoint_injective_iff]
    intro x y hxy
    have hle := hT.norm_le_norm_adjoint_bpeEval hw (x - y)
    rw [map_sub, hxy, sub_self, norm_zero] at hle
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
  · intro x
    let Kw : Submodule ℂ H :=
      LinearMap.ker (T.adjoint - star w • ContinuousLinearMap.id ℂ H).toLinearMap
    have hmem : Kw.starProjection (x : H) ∈ LinearMap.range (bpeEval T w).adjoint.toLinearMap := by
      rw [hT.range_adjoint_bpeEval hw]
      exact Kw.starProjection_apply_mem (x : H)
    rcases hmem with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    have hz' : (bpeEval T w).adjoint z = Kw.starProjection (x : H) := hz
    rw [comp_apply, hz']
    exact hT.bpeEval_starProjection_ker_adjoint_sub hw x

/-- At $w = 0$, the evaluation operator $E_0 : H \to \ker T^*$ coincides with the orthogonal
projection onto $\ker T^*$. -/
theorem HasWanderingSubspaceProperty.bpeEval_zero_eq_orthogonalProjectionOnto {T : H →L[ℂ] H}
    (hT : HasWanderingSubspaceProperty T) :
    bpeEval T 0 = (LinearMap.ker T.adjoint.toLinearMap).orthogonalProjectionOnto := by
  symm
  refine hT.bpeEval_unique (zero_mem_bpe T)
    (LinearMap.ker T.adjoint.toLinearMap).orthogonalProjectionOnto fun p ↦ ?_
  let K0 : Submodule ℂ H := LinearMap.ker T.adjoint.toLinearMap
  let z : H := (p.erase 0).sum fun n x ↦ (T ^ (n - 1)) (x : H)
  rw [evalOpKerPoly_eq_coe_zero_add_apply_tail T p, evalKerPoly_zero_left, map_add]
  have hp0 : K0.orthogonalProjectionOnto (p 0 : H) = p 0 := by
    ext
    simp
  have hTz_orth : T z ∈ K0ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro u hu
    rw [inner_eq_zero_symm]
    exact inner_coe_ker_apply_eq_zero T ⟨u, hu⟩ z
  have hTz : K0.orthogonalProjectionOnto (T z) = 0 := by
    ext
    simpa using K0.starProjection_apply_eq_zero_iff.mpr hTz_orth
  rw [hp0, hTz, add_zero]

/-- At $w = 0$, the adjoint $E_0^* : \ker T^* \to H$ is the canonical subspace inclusion. -/
theorem HasWanderingSubspaceProperty.adjoint_bpeEval_zero_apply {T : H →L[ℂ] H}
    (hT : HasWanderingSubspaceProperty T)
    (x : ↥(LinearMap.ker T.adjoint.toLinearMap)) :
    (bpeEval T 0).adjoint x = (x : H) := by
  rw [hT.bpeEval_zero_eq_orthogonalProjectionOnto, Submodule.adjoint_orthogonalProjectionOnto]
  rfl

/-- At $w = 0$, the composition $E_0 E_0^*$ equals the identity operator on $\ker T^*$. -/
theorem HasWanderingSubspaceProperty.bpeEval_zero_comp_adjoint {T : H →L[ℂ] H}
    (hT : HasWanderingSubspaceProperty T) :
    (bpeEval T 0).comp (bpeEval T 0).adjoint =
      ContinuousLinearMap.id ℂ ↥(LinearMap.ker T.adjoint.toLinearMap) := by
  ext x
  simp [hT.adjoint_bpeEval_zero_apply x, hT.bpeEval_coe_ker (zero_mem_bpe T) x]

end Wandering

end Papers.arxiv_2109_10846
