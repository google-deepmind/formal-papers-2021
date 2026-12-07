module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amélie Lambert, "A tight compact
   quadratically constrained convex relaxation of the Optimal Power Flow problem",
   arXiv:2105.00453v1, https://arxiv.org/abs/2105.00453. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_00453.Corollary1

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4 (Part 4): Algorithm 1 (`COPF`) Spatial Branch-and-Bound Soundness

Formalizes **Algorithm 1** (`COPF`, `CompactRelaxationsOfOPF.tex:502-517`)
of Amélie Lambert, *A tight compact quadratically constrained convex relaxation of the Optimal Power
Flow problem* (`arXiv:2105.00453v1`), inside `namespace Papers.arxiv_2105_00453`:

1. **Box-refined node relaxations**: `OPFProblem.InBoxOPFMcCormick`,
   `OPFProblem.IsBoxRelaxedOPFFeasible`, and `OPFProblem.boxRelaxedOPFOptVal` specializing at
   `(P.mcLower, P.mcUpper)` to `P.relaxedOPFOptVal`, with convexity and closedness of every node
   feasible region.
2. **Steps 1–2 (root relaxation tightness)**: `OPFProblem.copf_root_sound_of_isSDPDualOptimal` and
   `OPFProblem.copf_root_sound_of_hasSDPPrimalSlater` proving that solving `(SDP)`/(D) produces
   `(φ^*, γ'^*)` whose root-node lower bound equals `v(SDP) ≤ v(OPF)`.
3. **Step 3 (spatial branch-and-bound soundness & `2n` exactness)**:
   - `OPFProblem.copf_box_tightening_mono`: shrinking variable boxes monotonically tightens the
     node lower bound.
   - `OPFProblem.copf_node_valid` & `OPFProblem.copf_branch_partition_sound`: partitioning any box
     along coordinate `k₀` preserves valid lower bounds on all `(OPF)`-feasible solutions in the
     parent box.
   - `OPFProblem.copf_node_exact_of_sq`, `OPFProblem.copf_global_optimality_of_sq`, and
     `OPFProblem.copf_sq_violation_le`: enforcing the `2n` equalities `z_k = x_k^2` certifies
     exact `(OPF)` feasibility and global optimality, while the quadratic relaxation gap on `[l, u]`
     is bounded by `(u_k - l_k)^2 / 4`.

## Source correspondence

- Algorithm 1 (`CompactRelaxationsOfOPF.tex:502-517`):
  `OPFProblem.InBoxOPFMcCormick`, `OPFProblem.IsBoxRelaxedOPFFeasible`,
  `OPFProblem.boxRelaxedOPFOptVal`, `OPFProblem.convex_isBoxRelaxedOPFFeasible`,
  `OPFProblem.isClosed_isBoxRelaxedOPFFeasible`,
  `OPFProblem.copf_root_sound_of_isSDPDualOptimal`,
  `OPFProblem.copf_root_sound_of_hasSDPPrimalSlater`,
  `OPFProblem.copf_box_tightening_mono`, `OPFProblem.copf_node_valid`,
  `OPFProblem.copf_branch_partition_sound`, `OPFProblem.copf_node_exact_of_sq`,
  `OPFProblem.copf_global_optimality_of_sq`, `OPFProblem.copf_sq_violation_le`.

## Formalization Notes

None.
-/

public section

open Matrix PaperLib

namespace Papers.arxiv_2105_00453

section Algorithm1COPF

private lemma isQuadEnvelope_mem_Icc {l u x w : ℝ} (hlu : l ≤ u)
    (h : Optimization.IsQuadEnvelope l u x w) : l ≤ x ∧ x ≤ u := by
  rw [Optimization.isQuadEnvelope_iff] at h
  have hprod : (x - l) * (x - u) ≤ 0 := by linarith [h.1, h.2]
  constructor
  · by_contra! hlt
    have : 0 < (x - l) * (x - u) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    linarith
  · by_contra! hgt
    have : 0 < (x - l) * (x - u) := mul_pos (by linarith) (by linarith)
    linarith

private lemma isQuadEnvelope_mono_box {l₁ l₂ u₂ u₁ x w : ℝ}
    (hl : l₁ ≤ l₂) (hlu : l₂ ≤ u₂) (hu : u₂ ≤ u₁)
    (h : Optimization.IsQuadEnvelope l₂ u₂ x w) :
    Optimization.IsQuadEnvelope l₁ u₁ x w := by
  have hx := isQuadEnvelope_mem_Icc hlu h
  rw [Optimization.isQuadEnvelope_iff] at h ⊢
  refine ⟨h.1, ?_⟩
  have hid : ((l₁ + u₁) * x - l₁ * u₁) - ((l₂ + u₂) * x - l₂ * u₂) =
      (u₂ - x) * (l₂ - l₁) + (x - l₂) * (u₁ - u₂) + (l₂ - l₁) * (u₁ - u₂) := by ring
  have hdiff_nn : 0 ≤ ((l₁ + u₁) * x - l₁ * u₁) - ((l₂ + u₂) * x - l₂ * u₂) := by
    rw [hid]
    have a1 : 0 ≤ (u₂ - x) * (l₂ - l₁) := mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hl)
    have a2 : 0 ≤ (x - l₂) * (u₁ - u₂) := mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hu)
    have a3 : 0 ≤ (l₂ - l₁) * (u₁ - u₂) := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)
    linarith
  linarith [h.2]

private lemma isQuadEnvelope_gap_le {l u x w : ℝ}
    (h : Optimization.IsQuadEnvelope l u x w) :
    0 ≤ w - x ^ 2 ∧ w - x ^ 2 ≤ (u - l) ^ 2 / 4 := by
  rw [Optimization.isQuadEnvelope_iff] at h
  refine ⟨sub_nonneg.mpr h.1, ?_⟩
  have hid : (l + u) * x - l * u - x ^ 2 = (u - l) ^ 2 / 4 - (x - (l + u) / 2) ^ 2 := by ring
  linarith [h.2, sq_nonneg (x - (l + u) / 2)]

section BoxNoFintype

variable {Ng Nd : Type*}

/-- Box-refined McCormick convex envelope constraint at a spatial branch-and-bound node `[l, u]`.
-/
def OPFProblem.InBoxOPFMcCormick (_P : OPFProblem Ng Nd) (l u x z : XVar Ng Nd → ℝ) : Prop :=
  ∀ k : XVar Ng Nd, Optimization.IsQuadEnvelope (l k) (u k) (x k) (z k)

lemma OPFProblem.inBoxOPFMcCormick_def (P : OPFProblem Ng Nd) (l u x z : XVar Ng Nd → ℝ) :
    P.InBoxOPFMcCormick l u x z =
      (∀ k : XVar Ng Nd, Optimization.IsQuadEnvelope (l k) (u k) (x k) (z k)) := by rfl

@[simp, grind =] lemma OPFProblem.inBoxOPFMcCormick_iff (P : OPFProblem Ng Nd)
    (l u x z : XVar Ng Nd → ℝ) :
    P.InBoxOPFMcCormick l u x z ↔
      ∀ k : XVar Ng Nd, Optimization.IsQuadEnvelope (l k) (u k) (x k) (z k) := by rfl

theorem OPFProblem.inBoxOPFMcCormick_root_iff (P : OPFProblem Ng Nd) (x z : XVar Ng Nd → ℝ) :
    P.InBoxOPFMcCormick P.mcLower P.mcUpper x z ↔ P.InOPFMcCormick x z := by
  rw [P.inBoxOPFMcCormick_iff, P.inOPFMcCormick_iff]

theorem OPFProblem.convex_inBoxOPFMcCormick (P : OPFProblem Ng Nd) (l u : XVar Ng Nd → ℝ) :
    Convex ℝ {p : (XVar Ng Nd → ℝ) × (XVar Ng Nd → ℝ) | P.InBoxOPFMcCormick l u p.1 p.2} := by
  intro p hp q hq a b ha hb hab
  rw [Set.mem_ofPred_eq, OPFProblem.inBoxOPFMcCormick_iff] at hp hq ⊢
  intro k
  rw [Optimization.isQuadEnvelope_iff]
  have hpk := (Optimization.isQuadEnvelope_iff _ _ _ _).mp (hp k)
  have hqk := (Optimization.isQuadEnvelope_iff _ _ _ _).mp (hq k)
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · have hquad : (a * p.1 k + b * q.1 k) ^ 2 =
        (a + b) * (a * p.1 k ^ 2 + b * q.1 k ^ 2) - a * b * (p.1 k - q.1 k) ^ 2 := by ring
    rw [hquad, hab, one_mul]
    have hcomb : a * p.1 k ^ 2 + b * q.1 k ^ 2 ≤ a * p.2 k + b * q.2 k :=
      add_le_add (mul_le_mul_of_nonneg_left hpk.1 ha) (mul_le_mul_of_nonneg_left hqk.1 hb)
    have hnn : 0 ≤ a * b * (p.1 k - q.1 k) ^ 2 := by positivity
    linarith
  · have hcomb : a * p.2 k + b * q.2 k ≤
        a * ((l k + u k) * p.1 k - l k * u k) + b * ((l k + u k) * q.1 k - l k * u k) :=
      add_le_add (mul_le_mul_of_nonneg_left hpk.2 ha) (mul_le_mul_of_nonneg_left hqk.2 hb)
    have hrhs : a * ((l k + u k) * p.1 k - l k * u k) + b * ((l k + u k) * q.1 k - l k * u k) =
        (l k + u k) * (a * p.1 k + b * q.1 k) - (a + b) * (l k * u k) := by ring
    rw [hrhs, hab, one_mul] at hcomb
    exact hcomb

theorem OPFProblem.isClosed_inBoxOPFMcCormick (P : OPFProblem Ng Nd) (l u : XVar Ng Nd → ℝ) :
    IsClosed {p : (XVar Ng Nd → ℝ) × (XVar Ng Nd → ℝ) | P.InBoxOPFMcCormick l u p.1 p.2} := by
  have heq : {p : (XVar Ng Nd → ℝ) × (XVar Ng Nd → ℝ) | P.InBoxOPFMcCormick l u p.1 p.2} =
      ⋂ k : XVar Ng Nd,
        {p | p.1 k ^ 2 ≤ p.2 k} ∩ {p | p.2 k ≤ (l k + u k) * p.1 k - l k * u k} := by
    ext p
    simp [OPFProblem.inBoxOPFMcCormick_iff, Optimization.isQuadEnvelope_iff]
  rw [heq]
  refine isClosed_iInter fun k ↦ IsClosed.inter ?_ ?_
  · exact isClosed_le (((continuous_apply k).comp continuous_fst).pow 2)
      ((continuous_apply k).comp continuous_snd)
  · exact isClosed_le ((continuous_apply k).comp continuous_snd)
      ((continuous_const.mul ((continuous_apply k).comp continuous_fst)).sub continuous_const)

end BoxNoFintype

section BoxFintype

variable {Ng Nd : Type*} [Fintype Ng] [Fintype Nd] [Nonempty (Bus Ng Nd)]

/-- Feasibility predicate at a box node `[l, u]` of the spatial branch-and-bound Algorithm 1
(`COPF`, `CompactRelaxationsOfOPF.tex:502-517`). -/
def OPFProblem.IsBoxRelaxedOPFFeasible (P : OPFProblem Ng Nd) (l u : XVar Ng Nd → ℝ)
    (x : XVar Ng Nd → ℝ) (y : YVar Ng → ℝ) (z : XVar Ng Nd → ℝ) : Prop :=
  (∀ i : Ng, P.pMin i ≤ y (Sum.inl i) ∧ y (Sum.inl i) ≤ P.pMax i) ∧
  (∀ i : Ng, P.qMin i ≤ y (Sum.inr i) ∧ y (Sum.inr i) ≤ P.qMax i) ∧
  (∀ b : Bus Ng Nd, P.vMin b ≤ z (Sum.inl b) + z (Sum.inr b) ∧
    z (Sum.inl b) + z (Sum.inr b) ≤ P.vMax b) ∧
  (∀ r : Constr Ng Nd, P.compactIneqOne r x y z ≤ 0 ∧ P.compactIneqTwo r x y z ≤ 0) ∧
  P.InBoxOPFMcCormick l u x z

lemma OPFProblem.isBoxRelaxedOPFFeasible_def (P : OPFProblem Ng Nd) (l u : XVar Ng Nd → ℝ)
    (x : XVar Ng Nd → ℝ) (y : YVar Ng → ℝ) (z : XVar Ng Nd → ℝ) :
    P.IsBoxRelaxedOPFFeasible l u x y z =
      ((∀ i : Ng, P.pMin i ≤ y (Sum.inl i) ∧ y (Sum.inl i) ≤ P.pMax i) ∧
       (∀ i : Ng, P.qMin i ≤ y (Sum.inr i) ∧ y (Sum.inr i) ≤ P.qMax i) ∧
       (∀ b : Bus Ng Nd, P.vMin b ≤ z (Sum.inl b) + z (Sum.inr b) ∧
         z (Sum.inl b) + z (Sum.inr b) ≤ P.vMax b) ∧
       (∀ r : Constr Ng Nd, P.compactIneqOne r x y z ≤ 0 ∧ P.compactIneqTwo r x y z ≤ 0) ∧
       P.InBoxOPFMcCormick l u x z) := by rfl

@[simp, grind =] lemma OPFProblem.isBoxRelaxedOPFFeasible_iff (P : OPFProblem Ng Nd)
    (l u : XVar Ng Nd → ℝ) (x : XVar Ng Nd → ℝ) (y : YVar Ng → ℝ) (z : XVar Ng Nd → ℝ) :
    P.IsBoxRelaxedOPFFeasible l u x y z ↔
      (∀ i : Ng, P.pMin i ≤ y (Sum.inl i) ∧ y (Sum.inl i) ≤ P.pMax i) ∧
      (∀ i : Ng, P.qMin i ≤ y (Sum.inr i) ∧ y (Sum.inr i) ≤ P.qMax i) ∧
      (∀ b : Bus Ng Nd, P.vMin b ≤ z (Sum.inl b) + z (Sum.inr b) ∧
        z (Sum.inl b) + z (Sum.inr b) ≤ P.vMax b) ∧
      (∀ r : Constr Ng Nd, P.compactIneqOne r x y z ≤ 0 ∧ P.compactIneqTwo r x y z ≤ 0) ∧
      P.InBoxOPFMcCormick l u x z := by rfl

theorem OPFProblem.isBoxRelaxedOPFFeasible_root_iff (P : OPFProblem Ng Nd)
    (x : XVar Ng Nd → ℝ) (y : YVar Ng → ℝ) (z : XVar Ng Nd → ℝ) :
    P.IsBoxRelaxedOPFFeasible P.mcLower P.mcUpper x y z ↔ P.IsRelaxedOPFFeasible x y z := by
  rw [OPFProblem.isBoxRelaxedOPFFeasible_iff, OPFProblem.isRelaxedOPFFeasible_iff,
    P.inBoxOPFMcCormick_root_iff]

/-- Extended-real lower bound value at a box node `[l, u]` in Algorithm 1 (`COPF`). -/
noncomputable def OPFProblem.boxRelaxedOPFOptVal (P : OPFProblem Ng Nd) (φ : Constr Ng Nd → ℝ)
    (γ' l u : XVar Ng Nd → ℝ) : EReal :=
  sInf ((fun r : ℝ ↦ (r : EReal)) ''
    {r | ∃ x y z, P.IsBoxRelaxedOPFFeasible l u x y z ∧ P.paramObj φ γ' x y z = r})

lemma OPFProblem.boxRelaxedOPFOptVal_def (P : OPFProblem Ng Nd) (φ : Constr Ng Nd → ℝ)
    (γ' l u : XVar Ng Nd → ℝ) :
    P.boxRelaxedOPFOptVal φ γ' l u = sInf ((fun r : ℝ ↦ (r : EReal)) ''
      {r | ∃ x y z, P.IsBoxRelaxedOPFFeasible l u x y z ∧ P.paramObj φ γ' x y z = r}) := by rfl

theorem OPFProblem.boxRelaxedOPFOptVal_le_of_feasible {P : OPFProblem Ng Nd}
    {φ : Constr Ng Nd → ℝ} {γ' l u x : XVar Ng Nd → ℝ} {y : YVar Ng → ℝ}
    {z : XVar Ng Nd → ℝ} (h : P.IsBoxRelaxedOPFFeasible l u x y z) :
    P.boxRelaxedOPFOptVal φ γ' l u ≤ (P.paramObj φ γ' x y z : EReal) :=
  sInf_le ⟨P.paramObj φ γ' x y z, ⟨x, y, z, h, rfl⟩, rfl⟩

theorem OPFProblem.le_boxRelaxedOPFOptVal_iff {P : OPFProblem Ng Nd}
    {φ : Constr Ng Nd → ℝ} {γ' l u : XVar Ng Nd → ℝ} {v : EReal} :
    v ≤ P.boxRelaxedOPFOptVal φ γ' l u ↔
      ∀ x y z, P.IsBoxRelaxedOPFFeasible l u x y z → v ≤ (P.paramObj φ γ' x y z : EReal) := by
  rw [OPFProblem.boxRelaxedOPFOptVal_def, le_sInf_iff, Set.forall_mem_image]
  refine ⟨fun h x y z hf ↦ h ⟨x, y, z, hf, rfl⟩, ?_⟩
  rintro h _ ⟨x, y, z, hf, rfl⟩
  exact h x y z hf

theorem OPFProblem.boxRelaxedOPFOptVal_root_eq (P : OPFProblem Ng Nd)
    (φ : Constr Ng Nd → ℝ) (γ' : XVar Ng Nd → ℝ) :
    P.boxRelaxedOPFOptVal φ γ' P.mcLower P.mcUpper = P.relaxedOPFOptVal φ γ' := by
  rw [OPFProblem.boxRelaxedOPFOptVal_def, OPFProblem.relaxedOPFOptVal_def]
  simp_rw [P.isBoxRelaxedOPFFeasible_root_iff]

private lemma convex_Icc_combo' {lo hi x y a b : ℝ}
    (hx : lo ≤ x ∧ x ≤ hi) (hy : lo ≤ y ∧ y ≤ hi)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    lo ≤ a * x + b * y ∧ a * x + b * y ≤ hi := by
  have hlo : a * lo + b * lo = lo := by rw [← add_mul, hab, one_mul]
  have hhi : a * hi + b * hi = hi := by rw [← add_mul, hab, one_mul]
  exact ⟨by linarith [mul_le_mul_of_nonneg_left hx.1 ha, mul_le_mul_of_nonneg_left hy.1 hb],
    by linarith [mul_le_mul_of_nonneg_left hx.2 ha, mul_le_mul_of_nonneg_left hy.2 hb]⟩

/-- Convexity of the feasible region of any box-refined subproblem in Algorithm 1 (`COPF`). -/
theorem OPFProblem.convex_isBoxRelaxedOPFFeasible (P : OPFProblem Ng Nd)
    (l u : XVar Ng Nd → ℝ) :
    Convex ℝ
      {p : (XVar Ng Nd → ℝ) × (YVar Ng → ℝ) × (XVar Ng Nd → ℝ) |
        P.IsBoxRelaxedOPFFeasible l u p.1 p.2.1 p.2.2} := by
  intro p hp q hq a b ha hb hab
  rw [Set.mem_ofPred_eq, OPFProblem.isBoxRelaxedOPFFeasible_iff] at hp hq ⊢
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun b' ↦ ?_, fun r ↦ ⟨?_, ?_⟩, ?_⟩
  · simp only [Prod.smul_snd, Prod.smul_fst, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    exact convex_Icc_combo' (hp.1 i) (hq.1 i) ha hb hab
  · simp only [Prod.smul_snd, Prod.smul_fst, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    exact convex_Icc_combo' (hp.2.1 i) (hq.2.1 i) ha hb hab
  · simp only [Prod.smul_snd, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsum : a * p.2.2 (Sum.inl b') + b * q.2.2 (Sum.inl b') +
        (a * p.2.2 (Sum.inr b') + b * q.2.2 (Sum.inr b')) =
        a * (p.2.2 (Sum.inl b') + p.2.2 (Sum.inr b')) +
          b * (q.2.2 (Sum.inl b') + q.2.2 (Sum.inr b')) := by ring
    rw [hsum]
    exact convex_Icc_combo' (hp.2.2.1 b') (hq.2.2.1 b') ha hb hab
  · exact le_trans ((P.convexOn_compactIneqOne r).2 (Set.mem_univ p) (Set.mem_univ q) ha hb hab)
      (by simp only [smul_eq_mul]; nlinarith [(hp.2.2.2.1 r).1, (hq.2.2.2.1 r).1])
  · exact le_trans ((P.convexOn_compactIneqTwo r).2 (Set.mem_univ p) (Set.mem_univ q) ha hb hab)
      (by simp only [smul_eq_mul]; nlinarith [(hp.2.2.2.1 r).2, (hq.2.2.2.1 r).2])
  · exact P.convex_inBoxOPFMcCormick l u (x := (p.1, p.2.2)) (y := (q.1, q.2.2))
      (Set.mem_ofPred_eq.mpr hp.2.2.2.2) (Set.mem_ofPred_eq.mpr hq.2.2.2.2) ha hb hab

/-- Closedness of the feasible region of any box-refined subproblem in Algorithm 1 (`COPF`). -/
theorem OPFProblem.isClosed_isBoxRelaxedOPFFeasible (P : OPFProblem Ng Nd)
    (l u : XVar Ng Nd → ℝ) :
    IsClosed
      {p : (XVar Ng Nd → ℝ) × (YVar Ng → ℝ) × (XVar Ng Nd → ℝ) |
        P.IsBoxRelaxedOPFFeasible l u p.1 p.2.1 p.2.2} := by
  have heq :
      {p : (XVar Ng Nd → ℝ) × (YVar Ng → ℝ) × (XVar Ng Nd → ℝ) |
        P.IsBoxRelaxedOPFFeasible l u p.1 p.2.1 p.2.2} =
      (⋂ i : Ng, {p | P.pMin i ≤ p.2.1 (Sum.inl i)} ∩ {p | p.2.1 (Sum.inl i) ≤ P.pMax i}) ∩
      (⋂ i : Ng, {p | P.qMin i ≤ p.2.1 (Sum.inr i)} ∩ {p | p.2.1 (Sum.inr i) ≤ P.qMax i}) ∩
      (⋂ b : Bus Ng Nd,
        {p | P.vMin b ≤ p.2.2 (Sum.inl b) + p.2.2 (Sum.inr b)} ∩
        {p | p.2.2 (Sum.inl b) + p.2.2 (Sum.inr b) ≤ P.vMax b}) ∩
      (⋂ r : Constr Ng Nd,
        {p | P.compactIneqOne r p.1 p.2.1 p.2.2 ≤ 0} ∩
        {p | P.compactIneqTwo r p.1 p.2.1 p.2.2 ≤ 0}) ∩
      {p | P.InBoxOPFMcCormick l u p.1 p.2.2} := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      OPFProblem.isBoxRelaxedOPFFeasible_iff]
    tauto
  rw [heq]
  have hc_x : Continuous (fun p : (XVar Ng Nd → ℝ) × (YVar Ng → ℝ) × (XVar Ng Nd → ℝ) ↦ p.1) :=
    continuous_fst
  have hc_y : Continuous (fun p : (XVar Ng Nd → ℝ) × (YVar Ng → ℝ) × (XVar Ng Nd → ℝ) ↦ p.2.1) :=
    continuous_fst.comp continuous_snd
  have hc_z : Continuous (fun p : (XVar Ng Nd → ℝ) × (YVar Ng → ℝ) × (XVar Ng Nd → ℝ) ↦ p.2.2) :=
    continuous_snd.comp continuous_snd
  have hc_qd : Continuous
      (fun p : (XVar Ng Nd → ℝ) × (YVar Ng → ℝ) × (XVar Ng Nd → ℝ) ↦ quadPairDiff p.1 p.2.2) := by
    simp_rw [quadPairDiff_def]
    exact continuous_finsetSum _ fun k _ ↦
      (((continuous_apply k).comp hc_x).pow 2).sub ((continuous_apply k).comp hc_z)
  have hc_tr : ∀ M : Matrix (XVar Ng Nd) (XVar Ng Nd) ℝ, Continuous
      (fun x : XVar Ng Nd → ℝ ↦ Matrix.symmTraceInner M (Matrix.vecMulVec x x)) := fun M ↦ by
    simp only [Matrix.symmTraceInner_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.vecMulVec_apply]
    exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      continuous_const.mul (((continuous_apply j).comp continuous_id).mul
        ((continuous_apply i).comp continuous_id))
  refine IsClosed.inter (IsClosed.inter (IsClosed.inter (IsClosed.inter ?_ ?_) ?_) ?_) ?_
  · exact isClosed_iInter fun i ↦ IsClosed.inter
      (isClosed_le continuous_const ((continuous_apply (Sum.inl i)).comp hc_y))
      (isClosed_le ((continuous_apply (Sum.inl i)).comp hc_y) continuous_const)
  · exact isClosed_iInter fun i ↦ IsClosed.inter
      (isClosed_le continuous_const ((continuous_apply (Sum.inr i)).comp hc_y))
      (isClosed_le ((continuous_apply (Sum.inr i)).comp hc_y) continuous_const)
  · exact isClosed_iInter fun b ↦ IsClosed.inter
      (isClosed_le continuous_const
        (((continuous_apply (Sum.inl b)).comp hc_z).add
          ((continuous_apply (Sum.inr b)).comp hc_z)))
      (isClosed_le
        (((continuous_apply (Sum.inl b)).comp hc_z).add
          ((continuous_apply (Sum.inr b)).comp hc_z))
        continuous_const)
  · refine isClosed_iInter fun r ↦ IsClosed.inter ?_ ?_
    · have hcont : Continuous
          (fun p : (XVar Ng Nd → ℝ) × (YVar Ng → ℝ) × (XVar Ng Nd → ℝ) ↦
            P.compactIneqOne r p.1 p.2.1 p.2.2) := by
        simp only [OPFProblem.compactIneqOne_def, dotProduct]
        exact ((((hc_tr (P.quadMat r)).comp hc_x).add
          (continuous_finsetSum _ fun j _ ↦
            continuous_const.mul ((continuous_apply j).comp hc_y))).sub
          (continuous_const.mul hc_qd)).sub continuous_const
      exact isClosed_le hcont continuous_const
    · have hcont : Continuous
          (fun p : (XVar Ng Nd → ℝ) × (YVar Ng → ℝ) × (XVar Ng Nd → ℝ) ↦
            P.compactIneqTwo r p.1 p.2.1 p.2.2) := by
        simp only [OPFProblem.compactIneqTwo_def, dotProduct]
        exact ((((hc_tr (-P.quadMat r)).comp hc_x).sub
          (continuous_finsetSum _ fun j _ ↦
            continuous_const.mul ((continuous_apply j).comp hc_y))).sub
          (continuous_const.mul hc_qd)).add continuous_const
      exact isClosed_le hcont continuous_const
  · exact (P.isClosed_inBoxOPFMcCormick l u).preimage (hc_x.prodMk hc_z)

/-- Steps 1–2 of Algorithm 1 (`COPF`): given a dual optimum `d^*` of `(D)`, the root node
convex QCQP relaxation `(\overline{OPF}_{d^*.phi, d^*.gammaPrime})` has parameter feasibility and
root lower bound equal to `v(SDP) ≤ v(OPF)`. -/
theorem OPFProblem.copf_root_sound_of_isSDPDualOptimal (P : OPFProblem Ng Nd)
    (hC : ∀ i : Ng, 0 ≤ P.costQuad i) {d : OPFDualVars Ng Nd} (hd : P.IsSDPDualOptimal d) :
    P.IsBestRelaxParamFeasible d.phi d.gammaPrime ∧
      P.boxRelaxedOPFOptVal d.phi d.gammaPrime P.mcLower P.mcUpper = P.sdpOptVal ∧
      P.boxRelaxedOPFOptVal d.phi d.gammaPrime P.mcLower P.mcUpper ≤ P.opfOptVal := by
  obtain ⟨hfeas, _, _, _, hrel_sdp, _⟩ := P.corollary1_of_isSDPDualOptimal hC hd
  rw [P.boxRelaxedOPFOptVal_root_eq]
  exact ⟨hfeas, hrel_sdp, P.relaxedOPFOptVal_le_opfOptVal d.phi d.gammaPrime⟩

/-- Steps 1–2 of Algorithm 1 (`COPF`) under Primal Slater: produces parameters `(φ^*, γ'^*)`
from `(D)` whose root convex relaxation equals `v(SDP) ≤ v(OPF)`. -/
theorem OPFProblem.copf_root_sound_of_hasSDPPrimalSlater (P : OPFProblem Ng Nd)
    (hC : ∀ i : Ng, 0 ≤ P.costQuad i) (hslater : P.HasSDPPrimalSlater) :
    ∃ d : OPFDualVars Ng Nd, P.IsSDPDualOptimal d ∧
      P.IsBestRelaxParamFeasible d.phi d.gammaPrime ∧
      P.boxRelaxedOPFOptVal d.phi d.gammaPrime P.mcLower P.mcUpper = P.sdpOptVal ∧
      P.boxRelaxedOPFOptVal d.phi d.gammaPrime P.mcLower P.mcUpper ≤ P.opfOptVal := by
  obtain ⟨d, hd⟩ := P.exists_isSDPDualOptimal_of_hasSDPPrimalSlater hC hslater
  exact ⟨d, hd, P.copf_root_sound_of_isSDPDualOptimal hC hd⟩

/-- Monotonicity of node lower bounds under box tightening `[l₂, u₂] ⊆ [l₁, u₁]` in Step 3 of
Algorithm 1 (`COPF`). -/
theorem OPFProblem.copf_box_tightening_mono (P : OPFProblem Ng Nd)
    (φ : Constr Ng Nd → ℝ) (γ' : XVar Ng Nd → ℝ) {l₁ l₂ u₂ u₁ : XVar Ng Nd → ℝ}
    (hl : ∀ k, l₁ k ≤ l₂ k) (hlu : ∀ k, l₂ k ≤ u₂ k) (hu : ∀ k, u₂ k ≤ u₁ k) :
    P.boxRelaxedOPFOptVal φ γ' l₁ u₁ ≤ P.boxRelaxedOPFOptVal φ γ' l₂ u₂ := by
  rw [OPFProblem.le_boxRelaxedOPFOptVal_iff]
  intro x y z hf
  rw [OPFProblem.isBoxRelaxedOPFFeasible_iff] at hf
  have h1 : P.IsBoxRelaxedOPFFeasible l₁ u₁ x y z :=
    ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1,
      fun k ↦ isQuadEnvelope_mono_box (hl k) (hlu k) (hu k) (hf.2.2.2.2 k)⟩
  exact P.boxRelaxedOPFOptVal_le_of_feasible h1

/-- Node validity in Step 3 of Algorithm 1 (`COPF`): every `(OPF)`-feasible point in box `[l, u]`
gives an upper bound on `boxRelaxedOPFOptVal φ γ' l u`. -/
theorem OPFProblem.copf_node_valid (P : OPFProblem Ng Nd) (φ : Constr Ng Nd → ℝ)
    (γ' l u : XVar Ng Nd → ℝ) {e f : Bus Ng Nd → ℝ} {p q : Ng → ℝ}
    (hf : P.IsOPFFeasible e f p q)
    (hbox : ∀ k : XVar Ng Nd, l k ≤ Sum.elim e f k ∧ Sum.elim e f k ≤ u k) :
    P.boxRelaxedOPFOptVal φ γ' l u ≤ (P.opfObjective p : EReal) := by
  let x : XVar Ng Nd → ℝ := Sum.elim e f
  let y : YVar Ng → ℝ := Sum.elim p q
  let z : XVar Ng Nd → ℝ := fun k ↦ x k ^ 2
  have hfam : P.IsOPFFamilyFeasible x y z :=
    (P.isOPFFamilyFeasible_iff_isOPFFeasible x y z).mpr ⟨hf, fun _ ↦ rfl⟩
  have hobj := P.paramObj_eq_opfObjective_of_isOPFFamilyFeasible φ γ' hfam
  rw [OPFProblem.isOPFFamilyFeasible_iff] at hfam
  have hbox_feas : P.IsBoxRelaxedOPFFeasible l u x y z :=
    ⟨hfam.1, hfam.2.1, hfam.2.2.2.1, hfam.2.2.2.2,
      fun k ↦ Optimization.isQuadEnvelope_self ⟨(hbox k).1, (hbox k).2⟩⟩
  have hobj' : P.paramObj φ γ' x y z = P.opfObjective p := by
    simpa only [Function.comp_def, y, Sum.elim_inl] using hobj
  simpa only [hobj'] using
    P.boxRelaxedOPFOptVal_le_of_feasible (φ := φ) (γ' := γ') hbox_feas

/-- Spatial branching soundness in Step 3 of Algorithm 1 (`COPF`): splitting box `[l, u]` on
coordinate `k₀` at `m ∈ [l k₀, u k₀]` yields two child subproblems whose minimum lower bound is a
valid lower bound on `(OPF)` over `[l, u]`. -/
theorem OPFProblem.copf_branch_partition_sound (P : OPFProblem Ng Nd)
    (φ : Constr Ng Nd → ℝ) (γ' l u uLeft lRight : XVar Ng Nd → ℝ) (k₀ : XVar Ng Nd) {m : ℝ}
    (hm_lo : l k₀ ≤ m) (hm_hi : m ≤ u k₀)
    (hu_eq : uLeft k₀ = m ∧ ∀ k ≠ k₀, uLeft k = u k)
    (hl_eq : lRight k₀ = m ∧ ∀ k ≠ k₀, lRight k = l k)
    (hlu : ∀ k : XVar Ng Nd, l k ≤ u k) :
    (∀ k, l k ≤ uLeft k) ∧ (∀ k, lRight k ≤ u k) ∧
    ∀ {e f : Bus Ng Nd → ℝ} {p q : Ng → ℝ}, P.IsOPFFeasible e f p q →
      (∀ k : XVar Ng Nd, l k ≤ Sum.elim e f k ∧ Sum.elim e f k ≤ u k) →
      min (P.boxRelaxedOPFOptVal φ γ' l uLeft) (P.boxRelaxedOPFOptVal φ γ' lRight u) ≤
        (P.opfObjective p : EReal) := by
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun {e f p q} hf hbox ↦ ?_⟩
  · by_cases hk : k = k₀
    · subst hk; rw [hu_eq.1]; exact hm_lo
    · rw [hu_eq.2 k hk]; exact hlu k
  · by_cases hk : k = k₀
    · subst hk; rw [hl_eq.1]; exact hm_hi
    · rw [hl_eq.2 k hk]; exact hlu k
  · by_cases hle : Sum.elim e f k₀ ≤ m
    · refine (min_le_left _ _).trans (P.copf_node_valid φ γ' l uLeft hf fun k ↦ ?_)
      by_cases hk : k = k₀
      · subst hk; exact ⟨(hbox k).1, hu_eq.1.symm ▸ hle⟩
      · exact ⟨(hbox k).1, (hu_eq.2 k hk).symm ▸ (hbox k).2⟩
    · push Not at hle
      refine (min_le_right _ _).trans (P.copf_node_valid φ γ' lRight u hf fun k ↦ ?_)
      by_cases hk : k = k₀
      · subst hk; exact ⟨hl_eq.1.symm ▸ hle.le, (hbox k).2⟩
      · exact ⟨(hl_eq.2 k hk).symm ▸ (hbox k).1, (hbox k).2⟩

/-- Exact `(OPF)` recovery when enforcing the `2n` equalities `z_k = x_k^2` at any node of
Algorithm 1 (`COPF`, `CompactRelaxationsOfOPF.tex:228, 514`). -/
theorem OPFProblem.copf_node_exact_of_sq (P : OPFProblem Ng Nd) (φ : Constr Ng Nd → ℝ)
    (γ' l u : XVar Ng Nd → ℝ) {x : XVar Ng Nd → ℝ} {y : YVar Ng → ℝ} {z : XVar Ng Nd → ℝ}
    (hf : P.IsBoxRelaxedOPFFeasible l u x y z) (hsq : ∀ k : XVar Ng Nd, z k = x k ^ 2) :
    P.IsOPFFeasible (x ∘ Sum.inl) (x ∘ Sum.inr) (y ∘ Sum.inl) (y ∘ Sum.inr) ∧
      P.opfObjective (y ∘ Sum.inl) = P.paramObj φ γ' x y z := by
  rw [OPFProblem.isBoxRelaxedOPFFeasible_iff] at hf
  have hfam : P.IsOPFFamilyFeasible x y z :=
    (P.isOPFFamilyFeasible_iff x y z).mpr ⟨hf.1, hf.2.1, hsq, hf.2.2.1, hf.2.2.2.1⟩
  exact ⟨((P.isOPFFamilyFeasible_iff_isOPFFeasible x y z).mp hfam).1,
    (P.paramObj_eq_opfObjective_of_isOPFFamilyFeasible φ γ' hfam).symm⟩

/-- Global optimality certification in Algorithm 1 (`COPF`): if a node-feasible point `(x, y, z)`
satisfies the `2n` equalities `z_k = x_k^2` and its objective lower-bounds all `(OPF)`-feasible
solutions, then `(x ∘ inl, x ∘ inr, y ∘ inl, y ∘ inr)` is globally optimal for `(OPF)`. -/
theorem OPFProblem.copf_global_optimality_of_sq (P : OPFProblem Ng Nd)
    (φ : Constr Ng Nd → ℝ) (γ' l u : XVar Ng Nd → ℝ) {x : XVar Ng Nd → ℝ}
    {y : YVar Ng → ℝ} {z : XVar Ng Nd → ℝ} (hf : P.IsBoxRelaxedOPFFeasible l u x y z)
    (hsq : ∀ k : XVar Ng Nd, z k = x k ^ 2)
    (hlb : ∀ e f p q, P.IsOPFFeasible e f p q →
      (P.paramObj φ γ' x y z : EReal) ≤ (P.opfObjective p : EReal)) :
    P.IsOPFFeasible (x ∘ Sum.inl) (x ∘ Sum.inr) (y ∘ Sum.inl) (y ∘ Sum.inr) ∧
      (∀ e f p q, P.IsOPFFeasible e f p q →
        P.opfObjective (y ∘ Sum.inl) ≤ P.opfObjective p) ∧
      P.opfOptVal = (P.opfObjective (y ∘ Sum.inl) : EReal) := by
  obtain ⟨hopf, hobj⟩ := P.copf_node_exact_of_sq φ γ' l u hf hsq
  have hle : ∀ e f p q, P.IsOPFFeasible e f p q →
      P.opfObjective (y ∘ Sum.inl) ≤ P.opfObjective p := fun e f p q hopf' ↦ by
    rw [hobj]
    exact EReal.coe_le_coe_iff.mp (hlb e f p q hopf')
  have hopt : P.opfOptVal = (P.opfObjective (y ∘ Sum.inl) : EReal) :=
    le_antisymm (P.opfOptVal_le_of_feasible hopf)
      (OPFProblem.le_opfOptVal_iff.mpr fun e f p q hopf' ↦
        EReal.coe_le_coe_iff.mpr (hle e f p q hopf'))
  exact ⟨hopf, hle, hopt⟩

/-- Worst-case violation bound for the `2n` relaxed equalities `z_k = x_k^2` on box `[l, u]`:
`0 ≤ z_k - x_k^2 ≤ (u_k - l_k)^2 / 4`. -/
theorem OPFProblem.copf_sq_violation_le (P : OPFProblem Ng Nd) {l u x y z}
    (hf : P.IsBoxRelaxedOPFFeasible l u x y z) (k : XVar Ng Nd) :
    0 ≤ z k - x k ^ 2 ∧ z k - x k ^ 2 ≤ (u k - l k) ^ 2 / 4 := by
  rw [P.isBoxRelaxedOPFFeasible_iff] at hf
  exact isQuadEnvelope_gap_le (hf.2.2.2.2 k)

end BoxFintype

end Algorithm1COPF

end Papers.arxiv_2105_00453
