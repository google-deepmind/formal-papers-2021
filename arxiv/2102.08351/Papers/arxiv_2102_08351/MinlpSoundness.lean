module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jongeun Kim, Sven Leyffer, Prasanna
   Balaprakash, "Learning Symbolic Expressions: Mixed-Integer Formulations, Cuts, and
   Heuristics", arXiv:2102.08351 (v2), https://arxiv.org/abs/2102.08351. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2102_08351.MultiChoiceValueBounds

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# MINLP Evaluation Soundness, Table 3 Formulation Hierarchy, and Figure 1 Pendulum Witness

Formalizes evaluation exactness, Table 3 formulation relationships, and Figure 1 non-vacuity for
`main.tex` (Sections 1.1, 2.3, 2.5, 4.1, and Appendix A.2):

- `literal_sqrt_neg_branch_counterexample`: refutes literal `(19q)--(19s)` when `vLo < 0`.
- `minlp_eval_soundness`, `minlp_root_eval_eq`, `minlp_mseObjective_eq_symExpr_mse`,
  `bilinear_box_bounds`, `improvedVarBounds_of_eval_eq`, `operatorValueConstrs_of_eval_eq`, and
  `minlp_value_constrs_iff_eval_eq`: exact subtree evaluation and converse Big-`M` completeness.
- `SatisfiesImpN`, `SatisfiesImpR`, `SatisfiesImpS`, `SatisfiesCozN`, `SatisfiesCozF`,
  `impN_imp_cozN`, `cozN_and_improvedTree_iff_impN`, `improvedMINLP_imp_impR`,
  `improvedMINLP_imp_impS`, `improvedMINLP_imp_cozF`, and
  `impR_and_impS_iff_improvedMINLP_of_pos_data`: Table 3 hierarchy under standard Lean axioms.
- `fig1HeapTree` and `pendulum_fig1_witness`: unreduced and canonical reduced pendulum trees.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2102_08351

private lemma opSum_opSet_split_vars {d : ℕ} (y : AssignMap d) (n : ℕ) (P : Finset (ExprOp d)) :
    opSum y n (ExprOp.opSet P) = (opSum y n (ExprOp.binSet P ∪ ExprOp.unSet P) + y n .cst) +
      ∑ j : Fin d, y n (.var j) := by
  rw [opSum_bin_un_add_leaf, opSum_def y n (ExprOp.leafSet d), ExprOp.leafSet_eq_insert,
    Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h ↦ ExprOp.var.inj h), add_assoc]

private lemma isValidBinaryY_of_ite {d : ℕ} {N : FullHeapTree} {P : Finset (ExprOp d)}
    (p : ℕ → ExprOp d → Prop) [∀ n o, Decidable (p n o)]
    (hp : ∀ n o, p n o → (n, o) ∈ N.validPairs P) :
    IsValidBinaryY N P (fun n o ↦ if p n o then 1 else 0) :=
  isValidBinaryY_iff.mpr ⟨fun _ _ ↦ by
      split_ifs <;> [exact Optimization.isBinary_one; exact Optimization.isBinary_zero],
    zeroOutsideY_iff.mpr fun n o hnot ↦ ite_eq_right_iff.mpr fun h ↦ absurd (hp n o h) hnot⟩

private lemma satisfiesAtLeastOneVar_of_eq_one {d : ℕ} {N : FullHeapTree} {P : Finset (ExprOp d)}
    {y : AssignMap d} (hy : IsValidBinaryY N P y) (n : ℕ) (hn : n ∈ N.nodes) (j : Fin d)
    (hy1 : y n (.var j) = 1) : SatisfiesAtLeastOneVar N y :=
  satisfiesAtLeastOneVar_iff.mpr ((by simpa [hy1] using Finset.single_le_sum (fun k _ ↦
    hy.isValidRelaxY.nonneg n (.var k)) (Finset.mem_univ j) : 1 ≤ ∑ k : Fin d, y n (.var k)).trans
    (Finset.single_le_sum (f := fun m ↦ ∑ k : Fin d, y m (.var k)) (fun m _ ↦
      Finset.sum_nonneg fun k _ ↦ hy.isValidRelaxY.nonneg m (.var k)) hn))

private lemma depth1ImplCuts_of_pos {nData d : ℕ} {N : FullHeapTree} {x : Fin nData → Fin d → ℝ}
    {y : AssignMap d} (hx : ∀ i : Fin nData, ∀ j : Fin d, 0 < x i j) :
    SatisfiesDepth1ImplCuts N x y := by
  have hnz (j : Fin d) : j ∉ xZero x ∧ j ∉ xNega x :=
    ⟨fun h ↦ by obtain ⟨i, hi⟩ := mem_xZero.mp h; linarith [hx i j],
     fun h ↦ by obtain ⟨i, hi⟩ := mem_xNega.mp h; linarith [hx i j]⟩
  exact satisfiesDepth1ImplCuts_iff.mpr ⟨fun j hj ↦ absurd hj (hnz j).1,
    fun j hj ↦ absurd hj (hnz j).2, fun j hj ↦ (Finset.mem_union.mp hj).elim
      (fun h ↦ absurd h (hnz j).2) (fun h ↦ absurd h (hnz j).1)⟩

/-! ### 1. Principal-Branch Erratum Counterexample for Literal `(19q)--(19s)` -/

section LiteralSqrtCounterexample

/-- **Source erratum counterexample for literal `(19q)--(19s)`**: on `completeTree 1`,
`P = {.sqrt}`, `x = ![![4]]`, `v 0 1 = -2` satisfies `SatisfiesLiteralImprovedMINLP`, while
`eval = 2 ≠ -2`. -/
theorem literal_sqrt_neg_branch_counterexample :
    let N := FullHeapTree.completeTree 1; let P : Finset (ExprOp 1) := {.sqrt}
    let x : Fin 1 → Fin 1 → ℝ := ![![4]]; let c : ℕ → ℝ := fun _ ↦ 0
    let y : AssignMap 1 := fun n o ↦ if (n = 1 ∧ o = .sqrt) ∨ (n = 3 ∧ o = .var 0) then 1 else 0
    let v : Fin 1 → ℕ → ℝ := fun _ n ↦ if n = 1 then -2 else if n = 3 then 4 else 0
    SatisfiesLiteralImprovedMINLP N P x (-5) 5 (-10) 10 (1 / 10) y c v ∧
      (extractSymExpr N P y c 1).eval (x 0) = 2 ∧
      v 0 1 ≠ (extractSymExpr N P y c 1).eval (x 0) := by
  intro N P x c y v
  have hnodes (n : ℕ) : n ∈ N.nodes ↔ n = 1 ∨ n = 2 ∨ n = 3 := by
    rw [FullHeapTree.mem_completeTree_nodes]; omega
  have hnt (n : ℕ) : n ∈ N.nonterminals ↔ n = 1 := by
    rw [FullHeapTree.mem_nonterminals, hnodes n, hnodes (2 * n)]; omega
  have h3t : 3 ∈ N.terminals := by rw [FullHeapTree.mem_terminals, hnodes 3, hnodes 6]; omega
  have hsq : (.sqrt : ExprOp 1) ∈ ExprOp.opSet P :=
    ExprOp.mem_opSet_iff.mpr (Or.inl ⟨Finset.mem_singleton_self _, Or.inr rfl⟩)
  have hvar : (.var 0 : ExprOp 1) ∈ ExprOp.opSet P :=
    ExprOp.mem_opSet_iff.mpr (Or.inr (ExprOp.isLeaf_var 0))
  have hy : IsValidBinaryY N P y := isValidBinaryY_of_ite _ fun n o h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact FullHeapTree.mem_validPairs.mpr (Or.inl ⟨(hnt 1).mpr rfl, hsq⟩)
    · exact FullHeapTree.mem_validPairs.mpr (Or.inr ⟨h3t, ExprOp.mem_leafSet.mpr (by simp)⟩)
  have hB0 (n : ℕ) : opSum y n (ExprOp.binSet P) = 0 := Finset.sum_eq_zero fun o ho ↦ by
    obtain ⟨h1, h2⟩ := ExprOp.mem_binSet.mp ho; rw [Finset.mem_singleton.mp h1] at h2; cases h2
  have hU (n : ℕ) : opSum y n (ExprOp.unSet P) = if n = 1 then 1 else 0 := by
    have hun : ExprOp.unSet P = {.sqrt} := by ext o; cases o <;> simp [ExprOp.mem_unSet, P]
    rw [opSum_def, hun, Finset.sum_singleton]; dsimp only [y]; by_cases hn1 : n = 1 <;> simp [hn1]
  have hO (n : ℕ) : opSum y n (ExprOp.opSet P) = if n = 1 ∨ n = 3 then 1 else 0 := by
    rw [opSum_opSet_split_vars, opSum_union_disjoint (ExprOp.disjoint_binSet_unSet P), hB0, hU,
      Fin.sum_univ_one]
    dsimp only [y]; by_cases hn1 : n = 1 <;> by_cases hn3 : n = 3 <;> simp [hn1, hn3]
  have h1op : SatisfiesAtMostOneOp N P y :=
    satisfiesAtMostOneOp_iff.mpr fun n _ ↦ by rw [hO]; split_ifs <;> norm_num
  have heval : (extractSymExpr N P y c 1).eval (x 0) = 2 := by
    rw [extractSymExpr_eq_unary hy h1op c ((hnt 1).mpr rfl) hsq (by simp [y]) rfl,
      show 2 * 1 + 1 = 3 by rfl, extractSymExpr_eq_var hy h1op c ((hnodes 3).mpr (by simp)) 0
        hvar (by simp [y]), SymExpr.eval_sqrt, SymExpr.eval_var,
      show x 0 0 = 2 ^ 2 by dsimp only [x]; norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨satisfiesLiteralImprovedMINLP_iff.mpr ⟨hy,
      satisfiesBoxBounds_iff.mpr ⟨by norm_num, fun _ _ ↦ by dsimp only [c]; norm_num,
        fun _ _ _ ↦ by dsimp only [v]; split_ifs <;> norm_num⟩,
      satisfiesImprovedTree_iff.mpr ⟨h1op,
        satisfiesAtLeastOneVar_of_eq_one hy 3 ((hnodes 3).mpr (by simp)) 0 (by simp [y]),
        fun n hn ↦ by rw [(hnt n).mp hn, opSum_union_disjoint (ExprOp.disjoint_binSet_unSet P),
          hB0, hU, hO]; norm_num,
        fun n hn ↦ by rw [(hnt n).mp hn, hB0, hO]; norm_num⟩,
      (by rw [satisfiesImprovedVarBounds_iff]; intro i n hn; fin_cases i
          rw [Fin.sum_univ_one, opSum_union_disjoint (ExprOp.disjoint_binSet_unSet P), hB0, hU]
          rcases (hnodes n).mp hn with rfl | rfl | rfl <;> (dsimp only [v, x, y]; norm_num)),
      (by rw [satisfiesLiteralOperatorValueConstrs_def]
          have := Real.exp_pos 4; have := Real.exp_le_exp.mpr (by norm_num : (4 : ℝ) ≤ 10)
          have := Real.exp_pos (-2); have := Real.exp_le_exp.mpr (by norm_num : (-2 : ℝ) ≤ 10)
          refine ⟨fun i n hn ↦ by fin_cases i; rcases (hnodes n).mp hn with rfl | rfl | rfl <;>
              (dsimp only [v, c, y]; norm_num), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          all_goals (intro i n hn; fin_cases i; rw [(hnt n).mp hn]; dsimp only [v, y]; norm_num)
          all_goals exact ⟨by linarith, by linarith⟩),
      satisfiesImprovedRedundancy_iff.mpr ⟨fun n hn _ ↦ by rw [(hnt n).mp hn]; norm_num [y],
        fun n hn _ ↦ by rw [(hnt n).mp hn]; norm_num [y],
        satisfiesRightCstCut_iff.mpr fun n hn ↦ by rw [(hnt n).mp hn]; norm_num [y],
        satisfiesSharedRedundancyCuts_iff.mpr ⟨fun n hn ↦ by rw [(hnt n).mp hn]; norm_num [y],
          fun _ _ o o' ho ho' hp ↦ by
            rw [Finset.mem_singleton.mp ho, Finset.mem_singleton.mp ho'] at hp; exact hp.elim⟩⟩,
      depth1ImplCuts_of_pos fun i j ↦ by fin_cases i; fin_cases j; norm_num [x],
      fun _ ↦ by
        rw [satisfiesSymmetryBreaking_iff]; intro n _ hn; rw [(hnt n).mp hn]; norm_num [v, y]⟩,
    heval, by rw [heval]; dsimp only [v]; norm_num⟩

end LiteralSqrtCounterexample

/-! ### 2. Exact Subtree Evaluation Soundness and Converse Big-`M` Completeness -/

section EvaluationSoundness

variable {nData d : ℕ}

/-- Tight bilinear product bounds over `[vLo, vUp] × [vLo, vUp]` when `vLo ≤ 0 ≤ vUp`. -/
theorem bilinear_box_bounds {vLo vUp a b : ℝ} (hlo : vLo ≤ 0) (hup : 0 ≤ vUp)
    (ha : vLo ≤ a ∧ a ≤ vUp) (hb : vLo ≤ b ∧ b ≤ vUp) :
    min (vLo ^ 2) (min (vLo * vUp) (vUp ^ 2)) ≤ a * b ∧ a * b ≤ max (vLo ^ 2) (vUp ^ 2) := by
  have hmin : min (vLo ^ 2) (min (vLo * vUp) (vUp ^ 2)) ≤ vLo * vUp :=
    (min_le_right _ _).trans (min_le_left _ _)
  rcases le_total 0 a with _ | _ <;> rcases le_total 0 b with _ | _ <;>
    exact ⟨hmin.trans (by nlinarith [ha.1, ha.2, hb.1, hb.2]), by first
      | exact (by nlinarith [ha.1, ha.2, hb.1, hb.2] : a * b ≤ vUp ^ 2).trans
          (le_max_right _ _)
      | exact (by nlinarith [ha.1, ha.2, hb.1, hb.2] : a * b ≤ vLo ^ 2).trans
          (le_max_left _ _)⟩

private lemma op_mem_opSet_and_active_of_eq_one {N : FullHeapTree} {P : Finset (ExprOp d)}
    {y : AssignMap d} (hy : IsValidBinaryY N P y) (h1 : SatisfiesAtMostOneOp N P y)
    {n : ℕ} (hn : n ∈ N.nodes) {o : ExprOp d} (hyno : y n o = 1) :
    o ∈ ExprOp.opSet P ∧ isActiveNode y P n := by
  have hvp : (n, o) ∈ N.validPairs P := by
    by_contra hnot; linarith [(zeroOutsideY_iff.mp (isValidBinaryY_iff.mp hy).2) n o hnot]
  have ho : o ∈ ExprOp.opSet P :=
    (FullHeapTree.mem_validPairs.mp hvp).elim And.right (fun h ↦ Finset.mem_union_right _ h.2)
  exact ⟨ho, isActiveNode_iff.mpr (le_antisymm (satisfiesAtMostOneOp_iff.mp h1 n hn) (by
    simpa [opSum_def, hyno] using
      Finset.single_le_sum (fun o' _ ↦ hy.isValidRelaxY.nonneg n o') ho))⟩

private lemma nonvar_sum_eq_one_of_active {N : FullHeapTree} {P : Finset (ExprOp d)}
    {y : AssignMap d} (hy : IsValidBinaryY N P y) (h1 : SatisfiesAtMostOneOp N P y)
    {n : ℕ} (hn : n ∈ N.nodes) {o : ExprOp d} (ho : o ∈ ExprOp.opSet P) (hyno : y n o = 1)
    (hnot_var : ∀ j : Fin d, o ≠ .var j) :
    opSum y n (ExprOp.binSet P ∪ ExprOp.unSet P) + y n .cst = 1 := by
  have ha := (op_mem_opSet_and_active_of_eq_one hy h1 hn hyno).2
  have hv0 (j : Fin d) : y n (.var j) = 0 := by
    by_contra hne; exact hnot_var j ((existsUnique_op_of_active hy h1 hn ha).unique ⟨ho, hyno⟩
      ⟨ExprOp.mem_opSet_iff.mpr (Or.inr (ExprOp.isLeaf_var j)),
        (hy.isBinary n (.var j)).eq_one_of_ne_zero hne⟩)
  have hO1 := isActiveNode_iff.mp ha; rw [opSum_opSet_split_vars] at hO1
  simp only [hv0, Finset.sum_const_zero, add_zero] at hO1; exact hO1

private lemma varBounds_inactive_and_var {N : FullHeapTree} {P : Finset (ExprOp d)}
    {x : Fin nData → Fin d → ℝ} {vLo vUp : ℝ} {y : AssignMap d} {v : Fin nData → ℕ → ℝ}
    (hy : IsValidBinaryY N P y) (h1 : SatisfiesAtMostOneOp N P y)
    (hvbox : ∀ i : Fin nData, ∀ n ∈ N.nodes, vLo ≤ v i n ∧ v i n ≤ vUp)
    (hvar : SatisfiesImprovedVarBounds N P x vLo vUp y v) (i : Fin nData) {m : ℕ}
    (hm : m ∈ N.nodes) :
    (¬ isActiveNode y P m → v i m = 0) ∧ (∀ j : Fin d, y m (.var j) = 1 → v i m = x i j) := by
  have hdisj := (satisfiesImprovedVarBounds_iff_disjunction_of_binary hy h1 hvbox).mp hvar m hm
  refine ⟨fun hnot ↦ ?_, fun j hyj ↦ ?_⟩
  · rcases hdisj with ⟨j, hyj, _⟩ | ⟨_, hv0⟩ | ⟨_, _⟩
    · exact absurd (op_mem_opSet_and_active_of_eq_one hy h1 hm hyj).2 hnot
    · exact hv0 i
    · have hbu0 : opSum y m (ExprOp.binSet P ∪ ExprOp.unSet P) = 0 := Finset.sum_eq_zero
        fun o ho ↦ op_eq_zero_of_not_active hy h1 hm hnot (Finset.mem_union_left _ ho)
      linarith [op_eq_zero_of_not_active hy h1 hm hnot
        (ExprOp.mem_opSet_iff.mpr (Or.inr ExprOp.isLeaf_cst))]
  · obtain ⟨ho, ha⟩ := op_mem_opSet_and_active_of_eq_one hy h1 hm hyj
    rcases hdisj with ⟨j', hyj', hvj'⟩ | ⟨_, _⟩ | ⟨hbu1, _⟩
    · obtain rfl := ExprOp.var.inj ((existsUnique_op_of_active hy h1 hm ha).unique
        ⟨ExprOp.mem_opSet_iff.mpr (Or.inr (ExprOp.isLeaf_var j')), hyj'⟩ ⟨ho, hyj⟩)
      exact hvj' i
    · linarith [isActiveNode_iff.mp ha]
    · have hle1 := satisfiesAtMostOneOp_iff.mp h1 m hm; rw [opSum_opSet_split_vars, hbu1] at hle1
      linarith [Finset.single_le_sum (fun k _ ↦ hy.isValidRelaxY.nonneg m (.var k))
        (Finset.mem_univ j)]

/-- **Subtree evaluation soundness**: inactive nodes evaluate to `0` and active nodes evaluate to
`(extractSymExpr N P y c n).eval (x i)` with `domainValid ε (x i)`. -/
theorem minlp_eval_soundness {N : FullHeapTree} {P : Finset (ExprOp d)}
    {x : Fin nData → Fin d → ℝ} {cLo cUp vLo vUp ε : ℝ} {y : AssignMap d} {c : ℕ → ℝ}
    {v : Fin nData → ℕ → ℝ} (hy : IsValidBinaryY N P y)
    (hbox : SatisfiesBoxBounds N cLo cUp vLo vUp c v) (htree : SatisfiesImprovedTree N P y)
    (hvar : SatisfiesImprovedVarBounds N P x vLo vUp y v)
    (hop : SatisfiesOperatorValueConstrs N cLo cUp vLo vUp ε y c v)
    (hε : 0 < ε) (i : Fin nData) {n : ℕ} (hn : n ∈ N.nodes) :
    (¬ isActiveNode y P n → v i n = 0) ∧
      (isActiveNode y P n → v i n = (extractSymExpr N P y c n).eval (x i) ∧
        (extractSymExpr N P y c n).domainValid ε (x i)) := by
  let E (q : ℕ) := extractSymExpr N P y c q
  have h1 : SatisfiesAtMostOneOp N P y := (satisfiesImprovedTree_iff.mp htree).1
  have hvbox := (satisfiesBoxBounds_iff.mp hbox).2.2
  refine ⟨(varBounds_inactive_and_var hy h1 hvbox hvar i hn).1, ?_⟩
  suffices hmain : ∀ k : ℕ, ∀ m ∈ N.nodes, (N.nodes.sup id + 1) - m = k → isActiveNode y P m →
      v i m = (E m).eval (x i) ∧ (E m).domainValid ε (x i) from
    hmain ((N.nodes.sup id + 1) - n) n hn rfl
  intro k; induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro m hm _ hact
    obtain ⟨hlit, hprin⟩ := satisfiesOperatorValueConstrs_iff.mp hop
    rw [satisfiesLiteralOperatorValueConstrs_def] at hlit
    rcases hlit with ⟨hcst, hadd, hsub, hmul, hdiv, hsqrt, hexp, hlog, hsq⟩
    obtain ⟨o, ⟨ho, hymo⟩, _⟩ := existsUnique_op_of_active hy h1 hm hact
    have hnt_nl (hnl : o.isLeaf = false) : m ∈ N.nonterminals := by
      by_contra hnot_nt; linarith [(zeroOutsideY_iff.mp (isValidBinaryY_iff.mp hy).2) m o
        fun hvp ↦ (FullHeapTree.mem_validPairs.mp hvp).elim (fun h ↦ hnot_nt h.1) fun ⟨_, hl⟩ ↦ by
          rw [ExprOp.mem_leafSet, hnl] at hl; exact Bool.false_ne_true hl]
    have hbin (hb : o.isBinary = true) : E m = .binary o (E (2 * m)) (E (2 * m + 1)) ∧
        m ∈ N.nonterminals ∧
        (v i (2 * m) = (E (2 * m)).eval (x i) ∧ (E (2 * m)).domainValid ε (x i)) ∧
        (v i (2 * m + 1) = (E (2 * m + 1)).eval (x i) ∧ (E (2 * m + 1)).domainValid ε (x i)) := by
      have hnt := hnt_nl (ExprOp.isLeaf_eq_false_of_isBinary hb)
      obtain ⟨hmL, hmR⟩ := FullHeapTree.child_mem_of_nonterminal hnt
      have := N.pos_mem m hm; have : 2 * m + 1 ≤ N.nodes.sup id := Finset.le_sup (f := id) hmR
      obtain ⟨haL, haR⟩ := (active_children_of_improvedTree hy htree hnt ho hymo).1 hb
      exact ⟨extractSymExpr_eq_binary hy h1 c hnt ho hymo hb, hnt,
        ih _ (by omega) (2 * m) hmL rfl haL, ih _ (by omega) (2 * m + 1) hmR rfl haR⟩
    have hun (hu : o.isUnary = true) : E m = .unary o (E (2 * m + 1)) ∧ m ∈ N.nonterminals ∧
        v i (2 * m + 1) = (E (2 * m + 1)).eval (x i) ∧ (E (2 * m + 1)).domainValid ε (x i) := by
      have hnt := hnt_nl (ExprOp.isLeaf_eq_false_of_isUnary hu)
      obtain ⟨_, hmR⟩ := FullHeapTree.child_mem_of_nonterminal hnt
      have := N.pos_mem m hm; have : 2 * m + 1 ≤ N.nodes.sup id := Finset.le_sup (f := id) hmR
      exact ⟨extractSymExpr_eq_unary hy h1 c hnt ho hymo hu, hnt,
        ih _ (by omega) (2 * m + 1) hmR rfl
          ((active_children_of_improvedTree hy htree hnt ho hymo).2.1 hu).2⟩
    cases o with
    | var j =>
      dsimp only [E]
      rw [extractSymExpr_eq_var hy h1 c hm j ho hymo, SymExpr.eval_var, SymExpr.domainValid_var]
      exact ⟨(varBounds_inactive_and_var hy h1 hvbox hvar i hm).2 j hymo, trivial⟩
    | cst =>
      dsimp only [E]; have hb := hcst i m hm; simp only [hymo, sub_self, mul_zero] at hb
      rw [extractSymExpr_eq_cst hy h1 c hm ho hymo, SymExpr.eval_cst, SymExpr.domainValid_cst]
      exact ⟨by linarith, trivial⟩
    | add =>
      obtain ⟨he, hnt, ⟨hl1, hl2⟩, ⟨hr1, hr2⟩⟩ := hbin rfl; have hb := hadd i m hnt
      simp only [hymo, sub_self, mul_zero] at hb; change v i m = (E m).eval (x i) ∧ _
      rw [he, SymExpr.eval_add, SymExpr.domainValid_add, ← hl1, ← hr1]
      exact ⟨by linarith, trivial, hl2, hr2⟩
    | sub =>
      obtain ⟨he, hnt, ⟨hl1, hl2⟩, ⟨hr1, hr2⟩⟩ := hbin rfl; have hb := hsub i m hnt
      simp only [hymo, sub_self, mul_zero] at hb; change v i m = (E m).eval (x i) ∧ _
      rw [he, SymExpr.eval_sub, SymExpr.domainValid_sub, ← hl1, ← hr1]
      exact ⟨by linarith, trivial, hl2, hr2⟩
    | mul =>
      obtain ⟨he, hnt, ⟨hl1, hl2⟩, ⟨hr1, hr2⟩⟩ := hbin rfl; have hb := hmul i m hnt
      simp only [hymo, sub_self, mul_zero] at hb; change v i m = (E m).eval (x i) ∧ _
      rw [he, SymExpr.eval_mul, SymExpr.domainValid_mul, ← hl1, ← hr1]
      exact ⟨by linarith, trivial, hl2, hr2⟩
    | div =>
      obtain ⟨he, hnt, ⟨hl1, hl2⟩, ⟨hr1, hr2⟩⟩ := hbin rfl; have hb := hdiv i m hnt
      simp only [hymo, sub_self, mul_zero, mul_one] at hb
      have hne0 : v i (2 * m + 1) ≠ 0 := fun hz ↦ by
        have hR := hb.2.2.2; rw [hz] at hR; norm_num at hR; linarith
      change v i m = (E m).eval (x i) ∧ _
      rw [he, SymExpr.eval_div, SymExpr.domainValid_div, ← hl1, ← hr1]
      exact ⟨(eq_div_iff hne0).mpr (by linarith [hb.1, hb.2.1]), ⟨hb.2.2.1, hb.2.2.2⟩, hl2, hr2⟩
    | sqrt =>
      obtain ⟨he, hnt, hr1, hr2⟩ := hun rfl; have hb := hsqrt i m hnt
      have hnn := (satisfiesPrincipalSqrtBound_iff.mp hprin) i m hnt
      simp only [hymo, sub_self, mul_zero] at hb hnn; change v i m = (E m).eval (x i) ∧ _
      rw [he, SymExpr.eval_sqrt, SymExpr.domainValid_sqrt, ← hr1]
      exact ⟨by rw [show v i (2 * m + 1) = (v i m) ^ 2 by linarith [hb.1, hb.2.1],
        Real.sqrt_sq hnn], by linarith [hb.2.2], hr2⟩
    | exp =>
      obtain ⟨he, hnt, hr1, hr2⟩ := hun rfl; have hb := hexp i m hnt
      simp only [hymo, sub_self, mul_zero] at hb; change v i m = (E m).eval (x i) ∧ _
      rw [he, SymExpr.eval_exp, SymExpr.domainValid_exp, ← hr1]; exact ⟨by linarith, trivial, hr2⟩
    | log =>
      obtain ⟨he, hnt, hr1, hr2⟩ := hun rfl; have hb := hlog i m hnt
      simp only [hymo, sub_self, mul_zero] at hb; change v i m = (E m).eval (x i) ∧ _
      rw [he, SymExpr.eval_log, SymExpr.domainValid_log, ← hr1]
      exact ⟨by rw [show v i (2 * m + 1) = Real.exp (v i m) by linarith [hb.1, hb.2.1],
        Real.log_exp], by linarith [hb.2.2], hr2⟩
    | sq =>
      obtain ⟨he, hnt, hr1, hr2⟩ := hun rfl; have hb := hsq i m hnt
      simp only [hymo, sub_self, mul_zero] at hb; change v i m = (E m).eval (x i) ∧ _
      rw [he, SymExpr.eval_sq, SymExpr.domainValid_sq, ← hr1]; exact ⟨by linarith, trivial, hr2⟩

/-- **Root evaluation exactness** on `SatisfiesImprovedMINLP` when `0 < ε`. -/
theorem minlp_root_eval_eq {N : FullHeapTree} {P : Finset (ExprOp d)}
    {x : Fin nData → Fin d → ℝ} {cLo cUp vLo vUp ε : ℝ} {y : AssignMap d} {c : ℕ → ℝ}
    {v : Fin nData → ℕ → ℝ} (hminlp : SatisfiesImprovedMINLP N P x cLo cUp vLo vUp ε y c v)
    (hε : 0 < ε) (i : Fin nData) :
    v i 1 = (extractSymExpr N P y c 1).eval (x i) ∧
      (extractSymExpr N P y c 1).domainValid ε (x i) :=
  let ⟨hy, hbox, htree, hvar, hop, _, _, _⟩ := satisfiesImprovedMINLP_iff.mp hminlp
  (minlp_eval_soundness hy hbox htree hvar hop hε i N.one_mem).2
    (root_active_of_improvedTree hy htree)

/-- **Equivalence between MINLP objective `(6)` and symbolic regression MSE `(1)`**. -/
theorem minlp_mseObjective_eq_symExpr_mse {N : FullHeapTree} {P : Finset (ExprOp d)}
    {x : Fin nData → Fin d → ℝ} {z : Fin nData → ℝ} {cLo cUp vLo vUp ε : ℝ}
    {y : AssignMap d} {c : ℕ → ℝ} {v : Fin nData → ℕ → ℝ}
    (hminlp : SatisfiesImprovedMINLP N P x cLo cUp vLo vUp ε y c v) (hε : 0 < ε) :
    mseObjective nData z v =
      (1 / (nData : ℝ)) * ∑ i : Fin nData, (z i - (extractSymExpr N P y c 1).eval (x i)) ^ 2 := by
  rw [mseObjective_def]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [(minlp_root_eval_eq hminlp hε i).1]

/-- **Converse completeness of `(8a)--(8b)` (`SatisfiesImprovedVarBounds`)**. -/
theorem improvedVarBounds_of_eval_eq {N : FullHeapTree} {P : Finset (ExprOp d)}
    {x : Fin nData → Fin d → ℝ} {vLo vUp : ℝ} {y : AssignMap d} {c : ℕ → ℝ}
    {v : Fin nData → ℕ → ℝ} (hy : IsValidBinaryY N P y) (h1 : SatisfiesAtMostOneOp N P y)
    (hvbox : ∀ i : Fin nData, ∀ n ∈ N.nodes, vLo ≤ v i n ∧ v i n ≤ vUp)
    (hinact : ∀ i : Fin nData, ∀ n ∈ N.nodes, ¬ isActiveNode y P n → v i n = 0)
    (hact : ∀ i : Fin nData, ∀ n ∈ N.nodes,
      isActiveNode y P n → v i n = (extractSymExpr N P y c n).eval (x i)) :
    SatisfiesImprovedVarBounds N P x vLo vUp y v := by
  rw [satisfiesImprovedVarBounds_iff_disjunction_of_binary hy h1 hvbox]; intro n hn
  by_cases ha : isActiveNode y P n
  · obtain ⟨o, ⟨ho, hyno⟩, _⟩ := existsUnique_op_of_active hy h1 hn ha
    by_cases hvo : ∃ j : Fin d, o = .var j
    · obtain ⟨j, rfl⟩ := hvo; exact Or.inl ⟨j, hyno, fun i ↦ by
        rw [hact i n hn ha, extractSymExpr_eq_var hy h1 c hn j ho hyno, SymExpr.eval_var]⟩
    · exact Or.inr (Or.inr ⟨nonvar_sum_eq_one_of_active hy h1 hn ho hyno (fun j hj ↦ hvo ⟨j, hj⟩),
        fun i ↦ hvbox i n hn⟩)
  · exact Or.inr (Or.inl ⟨Finset.sum_eq_zero fun o ho ↦ op_eq_zero_of_not_active hy h1 hn ha ho,
      fun i ↦ hinact i n hn ha⟩)

/-- **Converse Big-`M` completeness of `(19e)--(19x)` (`SatisfiesOperatorValueConstrs`)**. -/
theorem operatorValueConstrs_of_eval_eq {N : FullHeapTree} {P : Finset (ExprOp d)}
    {x : Fin nData → Fin d → ℝ} {cLo cUp vLo vUp ε : ℝ} {y : AssignMap d} {c : ℕ → ℝ}
    {v : Fin nData → ℕ → ℝ} (hy : IsValidBinaryY N P y) (htree : SatisfiesImprovedTree N P y)
    (hbox : SatisfiesBoxBounds N cLo cUp vLo vUp c v) (hε : 0 < ε)
    (hact : ∀ i : Fin nData, ∀ n ∈ N.nodes, isActiveNode y P n →
      v i n = (extractSymExpr N P y c n).eval (x i) ∧
        (extractSymExpr N P y c n).domainValid ε (x i)) :
    SatisfiesOperatorValueConstrs N cLo cUp vLo vUp ε y c v := by
  let E (q : ℕ) := extractSymExpr N P y c q
  have h1 : SatisfiesAtMostOneOp N P y := (satisfiesImprovedTree_iff.mp htree).1
  obtain ⟨⟨hvc_lo, hc_lo0, h0_cup, hcup_vup⟩, hcbox, hvbox⟩ := satisfiesBoxBounds_iff.mp hbox
  have hvlo0 : vLo ≤ 0 := hvc_lo.trans hc_lo0; have hvup0 : 0 ≤ vUp := h0_cup.trans hcup_vup
  have hnt_box (i : Fin nData) {n : ℕ} (hnt : n ∈ N.nonterminals) :
      (vLo ≤ v i n ∧ v i n ≤ vUp) ∧ (vLo ≤ v i (2 * n) ∧ v i (2 * n) ≤ vUp) ∧
        (vLo ≤ v i (2 * n + 1) ∧ v i (2 * n + 1) ≤ vUp) :=
    let ⟨hnL, hnR⟩ := FullHeapTree.child_mem_of_nonterminal hnt
    ⟨hvbox i n (FullHeapTree.mem_nonterminals.mp hnt).1, hvbox i _ hnL, hvbox i _ hnR⟩
  have hbin_eq (i : Fin nData) {n : ℕ} (hnt : n ∈ N.nonterminals) {o : ExprOp d}
      (hb : o.isBinary = true) (h1v : y n o = 1) :
      v i n = (SymExpr.binary o (E (2 * n)) (E (2 * n + 1))).eval (x i) ∧
        (SymExpr.binary o (E (2 * n)) (E (2 * n + 1))).domainValid ε (x i) ∧
        (E (2 * n)).eval (x i) = v i (2 * n) ∧ (E (2 * n + 1)).eval (x i) = v i (2 * n + 1) := by
    obtain ⟨hnL, hnR⟩ := FullHeapTree.child_mem_of_nonterminal hnt
    have hn := (FullHeapTree.mem_nonterminals.mp hnt).1
    obtain ⟨ho, ha⟩ := op_mem_opSet_and_active_of_eq_one hy h1 hn h1v
    obtain ⟨haL, haR⟩ := (active_children_of_improvedTree hy htree hnt ho h1v).1 hb
    obtain ⟨hv, hd⟩ := hact i n hn ha; rw [extractSymExpr_eq_binary hy h1 c hnt ho h1v hb] at hv hd
    exact ⟨hv, hd, (hact i (2 * n) hnL haL).1.symm, (hact i (2 * n + 1) hnR haR).1.symm⟩
  have hun_eq (i : Fin nData) {n : ℕ} (hnt : n ∈ N.nonterminals) {o : ExprOp d}
      (hu : o.isUnary = true) (h1v : y n o = 1) :
      v i n = (SymExpr.unary o (E (2 * n + 1))).eval (x i) ∧
        (SymExpr.unary o (E (2 * n + 1))).domainValid ε (x i) ∧
        (E (2 * n + 1)).eval (x i) = v i (2 * n + 1) := by
    obtain ⟨_, hnR⟩ := FullHeapTree.child_mem_of_nonterminal hnt
    have hn := (FullHeapTree.mem_nonterminals.mp hnt).1
    obtain ⟨ho, ha⟩ := op_mem_opSet_and_active_of_eq_one hy h1 hn h1v
    obtain ⟨hv, hd⟩ := hact i n hn ha; rw [extractSymExpr_eq_unary hy h1 c hnt ho h1v hu] at hv hd
    exact ⟨hv, hd, (hact i (2 * n + 1) hnR
      ((active_children_of_improvedTree hy htree hnt ho h1v).2.1 hu).2).1.symm⟩
  rw [satisfiesOperatorValueConstrs_iff, satisfiesLiteralOperatorValueConstrs_def,
    satisfiesPrincipalSqrtBound_iff]
  refine ⟨⟨fun i n hn ↦ ?_, fun i n hnt ↦ ?_, fun i n hnt ↦ ?_, fun i n hnt ↦ ?_,
      fun i n hnt ↦ ?_, fun i n hnt ↦ ?_, fun i n hnt ↦ ?_, fun i n hnt ↦ ?_,
      fun i n hnt ↦ ?_⟩, fun i n hnt ↦ ?_⟩
  · rcases hy.isBinary n .cst with h0 | h1v
    · have := hvbox i n hn; have := hcbox n hn; simp only [h0, sub_zero, mul_one]
      exact ⟨by linarith, by linarith⟩
    · obtain ⟨ho, ha⟩ := op_mem_opSet_and_active_of_eq_one hy h1 hn h1v
      have hv := (hact i n hn ha).1; rw [extractSymExpr_eq_cst hy h1 c hn ho h1v] at hv
      simp only [hv, SymExpr.eval_cst, h1v, sub_self, mul_zero, le_refl, and_self]
  · obtain ⟨_, _, _⟩ := hnt_box i hnt; rcases hy.isBinary n .add with h0 | h1v
    · simp only [h0, sub_zero, mul_one]; exact ⟨by linarith, by linarith⟩
    · obtain ⟨hv, _, heL, heR⟩ := hbin_eq i hnt rfl h1v; rw [SymExpr.eval_add, heL, heR] at hv
      simp only [hv, h1v, sub_self, mul_zero, le_refl, and_self]
  · obtain ⟨_, _, _⟩ := hnt_box i hnt; rcases hy.isBinary n .sub with h0 | h1v
    · simp only [h0, sub_zero, mul_one]; exact ⟨by linarith, by linarith⟩
    · obtain ⟨hv, _, heL, heR⟩ := hbin_eq i hnt rfl h1v; rw [SymExpr.eval_sub, heL, heR] at hv
      simp only [hv, h1v, sub_self, mul_zero, le_refl, and_self]
  · obtain ⟨_, hbL, hbR⟩ := hnt_box i hnt; rcases hy.isBinary n .mul with h0 | h1v
    · have := bilinear_box_bounds hvlo0 hvup0 hbL hbR; simp only [h0, sub_zero, mul_one]
      exact ⟨by linarith, by linarith⟩
    · obtain ⟨hv, _, heL, heR⟩ := hbin_eq i hnt rfl h1v; rw [SymExpr.eval_mul, heL, heR] at hv
      simp only [hv, h1v, sub_self, mul_zero, le_refl, and_self]
  · obtain ⟨hbn, _, hbR⟩ := hnt_box i hnt; rcases hy.isBinary n .div with h0 | h1v
    · have := bilinear_box_bounds hvlo0 hvup0 hbn hbR; simp only [h0, sub_zero, mul_one, mul_zero]
      exact ⟨by linarith, by linarith, sq_nonneg _, sq_nonneg _⟩
    · obtain ⟨hv, hd, heL, heR⟩ := hbin_eq i hnt rfl h1v
      rw [SymExpr.eval_div, heL, heR] at hv; rw [SymExpr.domainValid_div, heL, heR] at hd
      have hne0 : v i (2 * n + 1) ≠ 0 := fun hz ↦ by
        have hR := hd.1.2; rw [hz] at hR; norm_num at hR; linarith
      simp only [show v i n * v i (2 * n + 1) = v i (2 * n) by rw [hv, div_mul_cancel₀ _ hne0],
        h1v, sub_self, mul_zero, mul_one]; exact ⟨le_rfl, le_rfl, hd.1.1, hd.1.2⟩
  · obtain ⟨hbn, _, _⟩ := hnt_box i hnt; rcases hy.isBinary n .sqrt with h0 | h1v
    · have hsq_up := (bilinear_box_bounds hvlo0 hvup0 hbn hbn).2; rw [← sq] at hsq_up
      have := sq_nonneg (v i n); simp only [h0, sub_zero, mul_one]
      exact ⟨by linarith, by linarith, by linarith⟩
    · obtain ⟨hv, hd, heR⟩ := hun_eq i hnt rfl h1v; rw [SymExpr.eval_sqrt, heR] at hv
      rw [SymExpr.domainValid_sqrt, heR] at hd
      simp only [show (v i n) ^ 2 = v i (2 * n + 1) by rw [hv, Real.sq_sqrt (by linarith [hd.1])],
        h1v, sub_self, mul_zero]; exact ⟨le_rfl, le_rfl, by linarith [hd.1]⟩
  · obtain ⟨_, _, hbR⟩ := hnt_box i hnt; rcases hy.isBinary n .exp with h0 | h1v
    · have := Real.exp_nonneg (v i (2 * n + 1)); have := Real.exp_le_exp.mpr hbR.2
      simp only [h0, sub_zero, mul_one]; exact ⟨by linarith, by linarith⟩
    · obtain ⟨hv, _, heR⟩ := hun_eq i hnt rfl h1v; rw [SymExpr.eval_exp, heR] at hv
      simp only [hv, h1v, sub_self, mul_zero, le_refl, and_self]
  · obtain ⟨hbn, _, _⟩ := hnt_box i hnt; rcases hy.isBinary n .log with h0 | h1v
    · have := Real.exp_nonneg (v i n); have := Real.exp_le_exp.mpr hbn.2
      simp only [h0, sub_zero, mul_one]; exact ⟨by linarith, by linarith, by linarith⟩
    · obtain ⟨hv, hd, heR⟩ := hun_eq i hnt rfl h1v; rw [SymExpr.eval_log, heR] at hv
      rw [SymExpr.domainValid_log, heR] at hd
      simp only [show Real.exp (v i n) = v i (2 * n + 1) by
        rw [hv, Real.exp_log (by linarith [hd.1])], h1v, sub_self, mul_zero]
      exact ⟨le_rfl, le_rfl, by linarith [hd.1]⟩
  · obtain ⟨_, _, hbR⟩ := hnt_box i hnt; rcases hy.isBinary n .sq with h0 | h1v
    · have hsq_up := (bilinear_box_bounds hvlo0 hvup0 hbR hbR).2; rw [← sq] at hsq_up
      have := sq_nonneg (v i (2 * n + 1)); simp only [h0, sub_zero, mul_one]
      exact ⟨by linarith, by linarith⟩
    · obtain ⟨hv, _, heR⟩ := hun_eq i hnt rfl h1v; rw [SymExpr.eval_sq, heR] at hv
      simp only [hv, h1v, sub_self, mul_zero, le_refl, and_self]
  · rcases hy.isBinary n .sqrt with h0 | h1v
    · simp only [h0, sub_zero, mul_one]; exact (hnt_box i hnt).1.1
    · obtain ⟨hv, _, _⟩ := hun_eq i hnt rfl h1v
      rw [SymExpr.eval_sqrt] at hv; simp only [h1v, sub_self, mul_zero, hv, Real.sqrt_nonneg]

/-- **Necessary and sufficient evaluation characterization** of the value-defining constraints. -/
theorem minlp_value_constrs_iff_eval_eq {N : FullHeapTree} {P : Finset (ExprOp d)}
    {x : Fin nData → Fin d → ℝ} {cLo cUp vLo vUp ε : ℝ} {y : AssignMap d} {c : ℕ → ℝ}
    {v : Fin nData → ℕ → ℝ} (hy : IsValidBinaryY N P y)
    (hbox : SatisfiesBoxBounds N cLo cUp vLo vUp c v) (htree : SatisfiesImprovedTree N P y)
    (hε : 0 < ε) :
    (SatisfiesImprovedVarBounds N P x vLo vUp y v ∧
      SatisfiesOperatorValueConstrs N cLo cUp vLo vUp ε y c v) ↔
      (∀ i : Fin nData, ∀ n ∈ N.nodes, (¬ isActiveNode y P n → v i n = 0) ∧
        (isActiveNode y P n → v i n = (extractSymExpr N P y c n).eval (x i) ∧
          (extractSymExpr N P y c n).domainValid ε (x i))) :=
  ⟨fun ⟨hvar, hop⟩ i _ hn ↦ minlp_eval_soundness hy hbox htree hvar hop hε i hn,
   fun heval ↦ ⟨improvedVarBounds_of_eval_eq hy (satisfiesImprovedTree_iff.mp htree).1
       (satisfiesBoxBounds_iff.mp hbox).2.2 (fun i n hn ↦ (heval i n hn).1)
       (fun i n hn ha ↦ ((heval i n hn).2 ha).1),
     operatorValueConstrs_of_eval_eq hy htree hbox hε (fun i n hn ↦ (heval i n hn).2)⟩⟩

end EvaluationSoundness

/-! ### 3. Section 4.1 Table 3 (`tab:formulations`) Formulation Hierarchy -/

section Table3Hierarchy

variable {nData d : ℕ}

/-- **Imp-N** (Table 3, Section 4.1): necessary improved tree and value constraints. -/
def SatisfiesImpN (N : FullHeapTree) (P : Finset (ExprOp d)) (x : Fin nData → Fin d → ℝ)
    (cLo cUp vLo vUp ε : ℝ) (y : AssignMap d) (c : ℕ → ℝ) (v : Fin nData → ℕ → ℝ) : Prop :=
  IsValidBinaryY N P y ∧ SatisfiesBoxBounds N cLo cUp vLo vUp c v ∧
  SatisfiesImprovedTree N P y ∧ SatisfiesImprovedVarBounds N P x vLo vUp y v ∧
  SatisfiesOperatorValueConstrs N cLo cUp vLo vUp ε y c v

@[simp] lemma satisfiesImpN_iff {N : FullHeapTree} {P : Finset (ExprOp d)}
    {x : Fin nData → Fin d → ℝ} {cLo cUp vLo vUp ε : ℝ} {y : AssignMap d} {c : ℕ → ℝ}
    {v : Fin nData → ℕ → ℝ} :
    SatisfiesImpN N P x cLo cUp vLo vUp ε y c v ↔ IsValidBinaryY N P y ∧
      SatisfiesBoxBounds N cLo cUp vLo vUp c v ∧ SatisfiesImprovedTree N P y ∧
      SatisfiesImprovedVarBounds N P x vLo vUp y v ∧
      SatisfiesOperatorValueConstrs N cLo cUp vLo vUp ε y c v := Iff.rfl

/-- **Imp-R** (Table 3, Section 4.1): `SatisfiesImpN` plus `SatisfiesImprovedRedundancy`. -/
def SatisfiesImpR (N : FullHeapTree) (P : Finset (ExprOp d)) (x : Fin nData → Fin d → ℝ)
    (cLo cUp vLo vUp ε : ℝ) (y : AssignMap d) (c : ℕ → ℝ) (v : Fin nData → ℕ → ℝ) : Prop :=
  SatisfiesImpN N P x cLo cUp vLo vUp ε y c v ∧ SatisfiesImprovedRedundancy N P y

@[simp] lemma satisfiesImpR_iff {N : FullHeapTree} {P : Finset (ExprOp d)}
    {x : Fin nData → Fin d → ℝ} {cLo cUp vLo vUp ε : ℝ} {y : AssignMap d} {c : ℕ → ℝ}
    {v : Fin nData → ℕ → ℝ} :
    SatisfiesImpR N P x cLo cUp vLo vUp ε y c v ↔
      SatisfiesImpN N P x cLo cUp vLo vUp ε y c v ∧ SatisfiesImprovedRedundancy N P y := Iff.rfl

/-- **Imp-S** (Table 3, Section 4.1): `SatisfiesImpN` plus `SatisfiesSymmetryBreaking` `(13)`. -/
def SatisfiesImpS (N : FullHeapTree) (P : Finset (ExprOp d)) (x : Fin nData → Fin d → ℝ)
    (cLo cUp vLo vUp ε : ℝ) (y : AssignMap d) (c : ℕ → ℝ) (v : Fin nData → ℕ → ℝ) : Prop :=
  SatisfiesImpN N P x cLo cUp vLo vUp ε y c v ∧
  (∀ h : 0 < nData, SatisfiesSymmetryBreaking N vLo vUp y v ⟨0, h⟩)

@[simp] lemma satisfiesImpS_iff {N : FullHeapTree} {P : Finset (ExprOp d)}
    {x : Fin nData → Fin d → ℝ} {cLo cUp vLo vUp ε : ℝ} {y : AssignMap d} {c : ℕ → ℝ}
    {v : Fin nData → ℕ → ℝ} :
    SatisfiesImpS N P x cLo cUp vLo vUp ε y c v ↔
      SatisfiesImpN N P x cLo cUp vLo vUp ε y c v ∧
        (∀ h : 0 < nData, SatisfiesSymmetryBreaking N vLo vUp y v ⟨0, h⟩) := Iff.rfl

/-- **Coz-N** (Table 3, Section 4.1): necessary Cozad--Sahinidis (2018) constraints. -/
def SatisfiesCozN (N : FullHeapTree) (P : Finset (ExprOp d)) (x : Fin nData → Fin d → ℝ)
    (cLo cUp vLo vUp ε : ℝ) (y : AssignMap d) (c : ℕ → ℝ) (v : Fin nData → ℕ → ℝ) : Prop :=
  IsValidBinaryY N P y ∧ SatisfiesBoxBounds N cLo cUp vLo vUp c v ∧
  SatisfiesCozadTree N P y ∧ SatisfiesCozadVarBounds N P x vLo vUp y v ∧
  SatisfiesOperatorValueConstrs N cLo cUp vLo vUp ε y c v

@[simp] lemma satisfiesCozN_iff {N : FullHeapTree} {P : Finset (ExprOp d)}
    {x : Fin nData → Fin d → ℝ} {cLo cUp vLo vUp ε : ℝ} {y : AssignMap d} {c : ℕ → ℝ}
    {v : Fin nData → ℕ → ℝ} :
    SatisfiesCozN N P x cLo cUp vLo vUp ε y c v ↔ IsValidBinaryY N P y ∧
      SatisfiesBoxBounds N cLo cUp vLo vUp c v ∧ SatisfiesCozadTree N P y ∧
      SatisfiesCozadVarBounds N P x vLo vUp y v ∧
      SatisfiesOperatorValueConstrs N cLo cUp vLo vUp ε y c v := Iff.rfl

/-- **Coz-F** (Table 3, Section 4.1): full Cozad--Sahinidis (2018) formulation. -/
def SatisfiesCozF (N : FullHeapTree) (P : Finset (ExprOp d)) (x : Fin nData → Fin d → ℝ)
    (cLo cUp vLo vUp ε : ℝ) (y : AssignMap d) (c : ℕ → ℝ) (v : Fin nData → ℕ → ℝ) : Prop :=
  SatisfiesCozN N P x cLo cUp vLo vUp ε y c v ∧ SatisfiesCozadRedundancy N P y ∧
  (∀ h : 0 < nData, SatisfiesSymmetryBreaking N vLo vUp y v ⟨0, h⟩)

@[simp] lemma satisfiesCozF_iff {N : FullHeapTree} {P : Finset (ExprOp d)}
    {x : Fin nData → Fin d → ℝ} {cLo cUp vLo vUp ε : ℝ} {y : AssignMap d} {c : ℕ → ℝ}
    {v : Fin nData → ℕ → ℝ} :
    SatisfiesCozF N P x cLo cUp vLo vUp ε y c v ↔
      SatisfiesCozN N P x cLo cUp vLo vUp ε y c v ∧ SatisfiesCozadRedundancy N P y ∧
        (∀ h : 0 < nData, SatisfiesSymmetryBreaking N vLo vUp y v ⟨0, h⟩) := Iff.rfl

private lemma improvedVarBounds_iff_cozadVarBounds_of_box {N : FullHeapTree}
    {P : Finset (ExprOp d)} {x : Fin nData → Fin d → ℝ} {cLo cUp vLo vUp : ℝ}
    {y : AssignMap d} {c : ℕ → ℝ} {v : Fin nData → ℕ → ℝ} (hy : IsValidBinaryY N P y)
    (h1 : SatisfiesAtMostOneOp N P y) (hbox : SatisfiesBoxBounds N cLo cUp vLo vUp c v) :
    SatisfiesImprovedVarBounds N P x vLo vUp y v ↔ SatisfiesCozadVarBounds N P x vLo vUp y v := by
  obtain ⟨⟨hvc_lo, hc_lo0, h0_cup, hcup_vup⟩, _, hvbox⟩ := satisfiesBoxBounds_iff.mp hbox
  refine ⟨fun hvar ↦ satisfiesCozadVarBounds_iff.mpr fun i n hn ↦ ?_, fun hcoz ↦ ?_⟩
  · have hvn := hvbox i n hn; obtain ⟨hin, hjv⟩ := varBounds_inactive_and_var hy h1 hvbox hvar i hn
    by_cases ha : isActiveNode y P n
    · have hvb (j : Fin d) : v i n ≤ x i j * y n (.var j) + vUp * (1 - y n (.var j)) ∧
          x i j * y n (.var j) + vLo * (1 - y n (.var j)) ≤ v i n := by
        rcases hy.isBinary n (.var j) with h0 | h1'
        · simp only [h0, mul_zero, zero_add, sub_zero, mul_one]; exact ⟨hvn.2, hvn.1⟩
        · simp only [h1', hjv j h1', mul_one, sub_self, mul_zero, add_zero, le_refl, and_self]
      rw [isActiveNode_iff.mp ha, mul_one, mul_one]
      exact ⟨hvn.2, hvn.1, fun j ↦ (hvb j).1, fun j ↦ (hvb j).2⟩
    · have hO0 : opSum y n (ExprOp.opSet P) = 0 :=
        Finset.sum_eq_zero fun o ho ↦ op_eq_zero_of_not_active hy h1 hn ha ho
      have hv0_j (j : Fin d) : y n (.var j) = 0 := op_eq_zero_of_not_active hy h1 hn ha
        (ExprOp.mem_opSet_iff.mpr (Or.inr (ExprOp.isLeaf_var j)))
      simp only [hO0, hin ha, hv0_j, mul_zero, zero_add, sub_zero, mul_one, le_refl, true_and]
      exact ⟨fun _ ↦ h0_cup.trans hcup_vup, fun _ ↦ hvc_lo.trans hc_lo0⟩
  · rw [satisfiesImprovedVarBounds_iff_disjunction_of_binary hy h1 hvbox]; intro n hn
    by_cases ha : isActiveNode y P n
    · obtain ⟨o, ⟨ho, hyno⟩, _⟩ := existsUnique_op_of_active hy h1 hn ha
      by_cases hvo : ∃ j : Fin d, o = .var j
      · obtain ⟨j, rfl⟩ := hvo; refine Or.inl ⟨j, hyno, fun i ↦ ?_⟩
        have hc := satisfiesCozadVarBounds_iff.mp hcoz i n hn
        have hc3 := hc.2.2.1 j; have hc4 := hc.2.2.2 j
        simp only [hyno, mul_one, sub_self, mul_zero, add_zero] at hc3 hc4; linarith
      · exact Or.inr (Or.inr ⟨nonvar_sum_eq_one_of_active hy h1 hn ho hyno (fun j hj ↦ hvo ⟨j, hj⟩),
          fun i ↦ hvbox i n hn⟩)
    · have hO0 : opSum y n (ExprOp.opSet P) = 0 :=
        Finset.sum_eq_zero fun o ho ↦ op_eq_zero_of_not_active hy h1 hn ha ho
      refine Or.inr (Or.inl ⟨hO0, fun i ↦ ?_⟩)
      have hc := satisfiesCozadVarBounds_iff.mp hcoz i n hn; have hc1 := hc.1; have hc2 := hc.2.1
      simp only [hO0, mul_zero] at hc1 hc2; linarith

/-- Every `SatisfiesImpN` solution is feasible for `SatisfiesCozN`. -/
theorem impN_imp_cozN {N : FullHeapTree} {P : Finset (ExprOp d)}
    {x : Fin nData → Fin d → ℝ} {cLo cUp vLo vUp ε : ℝ} {y : AssignMap d} {c : ℕ → ℝ}
    {v : Fin nData → ℕ → ℝ} (h : SatisfiesImpN N P x cLo cUp vLo vUp ε y c v) :
    SatisfiesCozN N P x cLo cUp vLo vUp ε y c v :=
  ⟨h.1, h.2.1, improvedTree_subset_cozadTree N P h.2.2.1,
    (improvedVarBounds_iff_cozadVarBounds_of_box h.1 (satisfiesImprovedTree_iff.mp h.2.2.1).1
      h.2.1).mp h.2.2.2.1, h.2.2.2.2⟩

/-- `SatisfiesCozN` restricted to `SatisfiesImprovedTree` coincides with `SatisfiesImpN`. -/
theorem cozN_and_improvedTree_iff_impN {N : FullHeapTree} {P : Finset (ExprOp d)}
    {x : Fin nData → Fin d → ℝ} {cLo cUp vLo vUp ε : ℝ} {y : AssignMap d} {c : ℕ → ℝ}
    {v : Fin nData → ℕ → ℝ} :
    (SatisfiesCozN N P x cLo cUp vLo vUp ε y c v ∧ SatisfiesImprovedTree N P y) ↔
      SatisfiesImpN N P x cLo cUp vLo vUp ε y c v :=
  ⟨fun ⟨⟨hy, hbox, _, hcoz_var, hop⟩, htree⟩ ↦
      ⟨hy, hbox, htree, (improvedVarBounds_iff_cozadVarBounds_of_box hy
        (satisfiesImprovedTree_iff.mp htree).1 hbox).mpr hcoz_var, hop⟩,
    fun h ↦ ⟨impN_imp_cozN h, h.2.2.1⟩⟩

/-- Every `SatisfiesImprovedMINLP` solution satisfies `SatisfiesImpR`. -/
theorem improvedMINLP_imp_impR {N : FullHeapTree} {P : Finset (ExprOp d)}
    {x : Fin nData → Fin d → ℝ} {cLo cUp vLo vUp ε : ℝ} {y : AssignMap d} {c : ℕ → ℝ}
    {v : Fin nData → ℕ → ℝ} (h : SatisfiesImprovedMINLP N P x cLo cUp vLo vUp ε y c v) :
    SatisfiesImpR N P x cLo cUp vLo vUp ε y c v :=
  let ⟨hy, hbox, htree, hvar, hop, hred, _, _⟩ := satisfiesImprovedMINLP_iff.mp h
  ⟨⟨hy, hbox, htree, hvar, hop⟩, hred⟩

/-- Every `SatisfiesImprovedMINLP` solution satisfies `SatisfiesImpS`. -/
theorem improvedMINLP_imp_impS {N : FullHeapTree} {P : Finset (ExprOp d)}
    {x : Fin nData → Fin d → ℝ} {cLo cUp vLo vUp ε : ℝ} {y : AssignMap d} {c : ℕ → ℝ}
    {v : Fin nData → ℕ → ℝ} (h : SatisfiesImprovedMINLP N P x cLo cUp vLo vUp ε y c v) :
    SatisfiesImpS N P x cLo cUp vLo vUp ε y c v :=
  let ⟨hy, hbox, htree, hvar, hop, _, _, hsym⟩ := satisfiesImprovedMINLP_iff.mp h
  ⟨⟨hy, hbox, htree, hvar, hop⟩, hsym⟩

/-- Every `SatisfiesImprovedMINLP` solution is feasible for `SatisfiesCozF`. -/
theorem improvedMINLP_imp_cozF {N : FullHeapTree} {P : Finset (ExprOp d)}
    {x : Fin nData → Fin d → ℝ} {cLo cUp vLo vUp ε : ℝ} {y : AssignMap d} {c : ℕ → ℝ}
    {v : Fin nData → ℕ → ℝ} (h : SatisfiesImprovedMINLP N P x cLo cUp vLo vUp ε y c v) :
    SatisfiesCozF N P x cLo cUp vLo vUp ε y c v :=
  let ⟨hy, hbox, htree, hvar, hop, hred, _, hsym⟩ := satisfiesImprovedMINLP_iff.mp h
  let ⟨_, _, h9c, hshared⟩ := satisfiesImprovedRedundancy_iff.mp hred
  ⟨impN_imp_cozN ⟨hy, hbox, htree, hvar, hop⟩, satisfiesCozadRedundancy_iff.mpr
    ⟨rightCstCut_imp_cozadRightCstCuts hy.isValidRelaxY htree h9c, hshared⟩, hsym⟩

/-- **Section 4.1 positive-variable remark (line 1548)**: when `∀ i j, 0 < x i j`,
`SatisfiesImpR ∧ SatisfiesImpS ↔ SatisfiesImprovedMINLP`. -/
theorem impR_and_impS_iff_improvedMINLP_of_pos_data {N : FullHeapTree} {P : Finset (ExprOp d)}
    {x : Fin nData → Fin d → ℝ} {cLo cUp vLo vUp ε : ℝ} {y : AssignMap d} {c : ℕ → ℝ}
    {v : Fin nData → ℕ → ℝ} (hx_pos : ∀ i : Fin nData, ∀ j : Fin d, 0 < x i j) :
    (SatisfiesImpR N P x cLo cUp vLo vUp ε y c v ∧
      SatisfiesImpS N P x cLo cUp vLo vUp ε y c v) ↔
      SatisfiesImprovedMINLP N P x cLo cUp vLo vUp ε y c v :=
  ⟨fun ⟨⟨⟨hy, hbox, htree, hvar, hop⟩, hred⟩, ⟨_, hsym⟩⟩ ↦ satisfiesImprovedMINLP_iff.mpr
      ⟨hy, hbox, htree, hvar, hop, hred, depth1ImplCuts_of_pos hx_pos, hsym⟩,
    fun h ↦ ⟨improvedMINLP_imp_impR h, improvedMINLP_imp_impS h⟩⟩

end Table3Hierarchy

/-! ### 4. Figure 1 (`Fig:Expr`) Pendulum Witness and Joint Non-Vacuity -/

section PendulumWitness

/-- Exact 9-node heap-indexed full binary tree `{1, 2, 3, 4, 5, 6, 7, 14, 15}` of **Figure 1**. -/
def fig1HeapTree : FullHeapTree :=
  ⟨{1, 2, 3, 4, 5, 6, 7, 14, 15}, by decide, by decide, by decide, by decide⟩

/-- Non-terminal node set `{1, 2, 3, 7}` of `fig1HeapTree`. -/
theorem fig1HeapTree_nonterminals : fig1HeapTree.nonterminals = {1, 2, 3, 7} := by
  ext n; simp only [FullHeapTree.mem_nonterminals, fig1HeapTree, Finset.mem_insert,
    Finset.mem_singleton]; omega

/-- Terminal leaf set `{4, 5, 6, 14, 15}` of `fig1HeapTree`. -/
theorem fig1HeapTree_terminals : fig1HeapTree.terminals = {4, 5, 6, 14, 15} := by
  ext n; simp only [FullHeapTree.mem_terminals, fig1HeapTree, Finset.mem_insert,
    Finset.mem_singleton]; omega

/-- Perfect-root partition on `fig1HeapTree`: `{2, 7} ⊆ perfectRoots` and `1, 3 ∉ perfectRoots`. -/
theorem fig1HeapTree_perfectRoots_split :
    2 ∈ fig1HeapTree.perfectRoots ∧ 7 ∈ fig1HeapTree.perfectRoots ∧
      1 ∉ fig1HeapTree.perfectRoots ∧ 3 ∉ fig1HeapTree.perfectRoots := by
  have hth (m : ℕ) (hm : m ∈ fig1HeapTree.nodes) (h2m : 2 * m ∉ fig1HeapTree.nodes) :
      fig1HeapTree.subtreeHeightAt m = 0 ∧ fig1HeapTree.isPerfectAt m :=
    ⟨FullHeapTree.subtreeHeightAt_eq_zero_of_not fun h ↦ h2m h.2,
      (FullHeapTree.isPerfectAt_iff_of_not fun h ↦ h2m h.2).mpr hm⟩
  have h4 := hth 4 (by decide) (by decide); have h5 := hth 5 (by decide) (by decide)
  have h6 := hth 6 (by decide) (by decide); have h14 := hth 14 (by decide) (by decide)
  have h15 := hth 15 (by decide) (by decide)
  have h7m : 7 ∈ fig1HeapTree.nodes ∧ 14 ∈ fig1HeapTree.nodes := by decide
  have hh7 : fig1HeapTree.subtreeHeightAt 7 = 1 := by
    rw [FullHeapTree.subtreeHeightAt_eq_of_mem h7m, show 2 * 7 = 14 by rfl,
      show 2 * 7 + 1 = 15 by rfl, h14.1, h15.1]; norm_num
  have hnp3 : ¬ fig1HeapTree.isPerfectAt 3 := by
    rw [FullHeapTree.isPerfectAt_iff_of_mem (by decide : 3 ∈ _ ∧ 6 ∈ _),
      show 2 * 3 = 6 by rfl, show 2 * 3 + 1 = 7 by rfl, h6.1, hh7]; omega
  simp only [FullHeapTree.mem_perfectRoots]
  exact ⟨⟨by decide, (FullHeapTree.isPerfectAt_iff_of_mem (by decide : 2 ∈ _ ∧ 4 ∈ _)).mpr
      ⟨h4.2, h5.2, by rw [h4.1, h5.1]⟩⟩,
    ⟨h7m.1, (FullHeapTree.isPerfectAt_iff_of_mem h7m).mpr ⟨h14.2, h15.2, by rw [h14.1, h15.1]⟩⟩,
    fun h ↦ hnp3 ((FullHeapTree.isPerfectAt_iff_of_mem (by decide : 1 ∈ _ ∧ 2 ∈ _)).mp h.2).2.1,
    fun h ↦ hnp3 h.2⟩

/-- Canonical MINLP node-value lifting evaluating active subtrees and assigning `0` elsewhere. -/
noncomputable def evalActiveV {nData d : ℕ} (N : FullHeapTree) (P : Finset (ExprOp d))
    (x : Fin nData → Fin d → ℝ) (y : AssignMap d) (c : ℕ → ℝ) (i : Fin nData) (n : ℕ) : ℝ := by
  classical
  exact if isActiveNode y P n then (extractSymExpr N P y c n).eval (x i) else 0

private lemma evalActiveV_eq_active {nData d : ℕ} {N : FullHeapTree} {P : Finset (ExprOp d)}
    {x : Fin nData → Fin d → ℝ} {y : AssignMap d} {c : ℕ → ℝ} {i : Fin nData} {n : ℕ} :
    (isActiveNode y P n → evalActiveV N P x y c i n = (extractSymExpr N P y c n).eval (x i)) ∧
      (¬ isActiveNode y P n → evalActiveV N P x y c i n = 0) := by
  classical
  exact ⟨fun ha ↦ ite_eq_left_iff.mpr fun h ↦ absurd ha h,
    fun hna ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hna⟩

/-- Candidate operator set `{+, -, *, /, \sqrt{}, (·)^2}` on `d = 3` variables. -/
def fig1Ops : Finset (ExprOp 3) := {.add, .sub, .mul, .div, .sqrt, .sq}
/-- Two-point input matrix with `L = var 0`, `g = var 1`, and candidate regressor `var 2`. -/
def fig1InputX : Fin 2 → Fin 3 → ℝ := ![![4, 1, -1], ![9, 4, 0]]
/-- Exact noiseless pendulum period observations `z = ![4π, 3π]`. -/
noncomputable def fig1ObsZ : Fin 2 → ℝ := ![4 * Real.pi, 3 * Real.pi]
/-- Active `(node, operator)` pairs of the unreduced Figure 1 tree `(2 * π) * \sqrt{L / g}`. -/
def fig1LiteralPairs : Finset (ℕ × ExprOp 3) :=
  {(1, .mul), (2, .mul), (3, .sqrt), (4, .cst), (5, .cst), (7, .div), (14, .var 0), (15, .var 1)}
/-- Literal unreduced Figure 1 assignment `(2 * π) * \sqrt{L / g}`. -/
def fig1LiteralY : AssignMap 3 := fun n o ↦ if (n, o) ∈ fig1LiteralPairs then 1 else 0
/-- Constant map `4 ↦ 2, 5 ↦ π` for the unreduced Figure 1 tree. -/
noncomputable def fig1LiteralC (n : ℕ) : ℝ := if n = 4 then 2 else if n = 5 then Real.pi else 0
/-- Node value table for the unreduced Figure 1 tree. -/
noncomputable def fig1LiteralV : Fin 2 → ℕ → ℝ :=
  evalActiveV fig1HeapTree fig1Ops fig1InputX fig1LiteralY fig1LiteralC
/-- Active `(node, operator)` pairs of the canonical reduced tree `(2π) * \sqrt{L / g}`. -/
def fig1ReducedPairs : Finset (ℕ × ExprOp 3) :=
  {(1, .mul), (2, .cst), (3, .sqrt), (7, .div), (14, .var 0), (15, .var 1)}
/-- Canonical reduced pendulum assignment `(2π) * \sqrt{L / g}`. -/
def fig1ReducedY : AssignMap 3 := fun n o ↦ if (n, o) ∈ fig1ReducedPairs then 1 else 0
/-- Constant map `2 ↦ 2π` for the reduced pendulum tree. -/
noncomputable def fig1ReducedC (n : ℕ) : ℝ := if n = 2 then 2 * Real.pi else 0
/-- Node value table for the reduced pendulum tree. -/
noncomputable def fig1ReducedV : Fin 2 → ℕ → ℝ :=
  evalActiveV fig1HeapTree fig1Ops fig1InputX fig1ReducedY fig1ReducedC

private lemma fig1_opSum_eq (y : AssignMap 3) (n : ℕ) :
    opSum y n (ExprOp.binSet fig1Ops) = y n .add + y n .sub + y n .mul + y n .div ∧
    opSum y n (ExprOp.binSet fig1Ops ∪ ExprOp.unSet fig1Ops) =
      (y n .add + y n .sub + y n .mul + y n .div) + (y n .sqrt + y n .sq) ∧
    opSum y n (ExprOp.opSet fig1Ops) = (y n .add + y n .sub + y n .mul + y n .div) +
      (y n .sqrt + y n .sq) + (y n .cst + y n (.var 0) + y n (.var 1) + y n (.var 2)) := by
  have hB : ExprOp.binSet fig1Ops = {.add, .sub, .mul, .div} := by
    ext o; cases o <;> simp [ExprOp.mem_binSet, fig1Ops]
  have hU : ExprOp.unSet fig1Ops = {.sqrt, .sq} := by
    ext o; cases o <;> simp [ExprOp.mem_unSet, fig1Ops]
  have hsB : opSum y n (ExprOp.binSet fig1Ops) = y n .add + y n .sub + y n .mul + y n .div := by
    rw [opSum_def, hB, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), Finset.sum_singleton]; ring
  have hsBU : opSum y n (ExprOp.binSet fig1Ops ∪ ExprOp.unSet fig1Ops) =
      (y n .add + y n .sub + y n .mul + y n .div) + (y n .sqrt + y n .sq) := by
    rw [opSum_union_disjoint (ExprOp.disjoint_binSet_unSet _), hsB, opSum_def, hU,
      Finset.sum_insert (by simp), Finset.sum_singleton]
  refine ⟨hsB, hsBU, ?_⟩; rw [opSum_opSet_split_vars, hsBU, Fin.sum_univ_three]; ring

private lemma fig1_nodes_cases {n : ℕ} (hn : n ∈ fig1HeapTree.nodes) :
    n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 14 ∨ n = 15 := by
  simp only [fig1HeapTree, Finset.mem_insert, Finset.mem_singleton] at hn; omega

private lemma fig1_nts_iff (n : ℕ) :
    n ∈ fig1HeapTree.nonterminals ↔ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 7 := by
  simp only [fig1HeapTree_nonterminals, Finset.mem_insert, Finset.mem_singleton]

private lemma fig1_validY_of_pairs (S : Finset (ℕ × ExprOp 3)) (y : AssignMap 3)
    (hy_eq : y = fun n o ↦ if (n, o) ∈ S then 1 else 0)
    (hS : S ⊆ insert (2, .cst) fig1LiteralPairs) : IsValidBinaryY fig1HeapTree fig1Ops y := by
  rw [hy_eq]; exact isValidBinaryY_of_ite _ fun n o hp ↦ by
    have hp' := hS hp; simp only [fig1LiteralPairs, Finset.mem_insert, Finset.mem_singleton] at hp'
    rcases hp' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [FullHeapTree.mem_validPairs] <;>
      simp [fig1HeapTree_nonterminals, fig1HeapTree_terminals, ExprOp.mem_opSet_iff, fig1Ops]

private lemma fig1_tree_of_pairs (S : Finset (ℕ × ExprOp 3)) (y : AssignMap 3)
    (hy_eq : y = fun n o ↦ if (n, o) ∈ S then 1 else 0) (c : ℕ → ℝ)
    (hy : IsValidBinaryY fig1HeapTree fig1Ops y) (hS : S ⊆ insert (2, .cst) fig1LiteralPairs)
    (hcore : (14, .var 0) ∈ S ∧ (15, .var 1) ∈ S ∧ (1, .mul) ∈ S ∧
      (3, .sqrt) ∈ S ∧ (7, .div) ∈ S)
    (h1op : SatisfiesAtMostOneOp fig1HeapTree fig1Ops y)
    (h7a : ∀ n ∈ fig1HeapTree.nonterminals,
      opSum y n (ExprOp.binSet fig1Ops ∪ ExprOp.unSet fig1Ops) =
        opSum y (2 * n + 1) (ExprOp.opSet fig1Ops))
    (h7b : ∀ n ∈ fig1HeapTree.nonterminals,
      opSum y n (ExprOp.binSet fig1Ops) = opSum y (2 * n) (ExprOp.opSet fig1Ops))
    (hcbox : ∀ n ∈ fig1HeapTree.nodes, -10 ≤ c n ∧ c n ≤ 10)
    (hact245 : ∀ i : Fin 2, ∀ n : ℕ, n = 2 ∨ n = 4 ∨ n = 5 → isActiveNode y fig1Ops n →
      (-20 ≤ (extractSymExpr fig1HeapTree fig1Ops y c n).eval (fig1InputX i) ∧
        (extractSymExpr fig1HeapTree fig1Ops y c n).eval (fig1InputX i) ≤ 20) ∧
      (extractSymExpr fig1HeapTree fig1Ops y c n).domainValid (1 / 4) (fig1InputX i))
    (he2_eval : ∀ i : Fin 2,
      (extractSymExpr fig1HeapTree fig1Ops y c 2).eval (fig1InputX i) = 2 * Real.pi) :
    SatisfiesImprovedTree fig1HeapTree fig1Ops y ∧
    SatisfiesImpN fig1HeapTree fig1Ops fig1InputX (-10) 10 (-20) 20 (1 / 4)
      y c (evalActiveV fig1HeapTree fig1Ops fig1InputX y c) ∧
    (∀ i : Fin 2, (extractSymExpr fig1HeapTree fig1Ops y c 1).eval (fig1InputX i) =
      2 * Real.pi * Real.sqrt (fig1InputX i 0 / fig1InputX i 1)) ∧
    mseObjective 2 fig1ObsZ (evalActiveV fig1HeapTree fig1Ops fig1InputX y c) = 0 := by
  have := Real.pi_gt_three; have := Real.pi_lt_four
  obtain ⟨h14, h15, hy1, hy3, hy7⟩ := hcore
  have hmem1 {n : ℕ} {o : ExprOp 3} (h : (n, o) ∈ S) : y n o = 1 := by
    rw [hy_eq]; exact ite_eq_left_iff.mpr fun hn ↦ absurd h hn
  have htree : SatisfiesImprovedTree fig1HeapTree fig1Ops y := satisfiesImprovedTree_iff.mpr
    ⟨h1op, satisfiesAtLeastOneVar_of_eq_one hy 14 (by decide) 0 (hmem1 h14), h7a, h7b⟩
  have hmul : (.mul : ExprOp 3) ∈ ExprOp.opSet fig1Ops :=
    ExprOp.mem_opSet_iff.mpr (Or.inl ⟨by simp [fig1Ops], Or.inl rfl⟩)
  have hdiv : (.div : ExprOp 3) ∈ ExprOp.opSet fig1Ops :=
    ExprOp.mem_opSet_iff.mpr (Or.inl ⟨by simp [fig1Ops], Or.inl rfl⟩)
  have hsqrt : (.sqrt : ExprOp 3) ∈ ExprOp.opSet fig1Ops :=
    ExprOp.mem_opSet_iff.mpr (Or.inl ⟨by simp [fig1Ops], Or.inr rfl⟩)
  have he14 := extractSymExpr_eq_var hy h1op c (by decide) 0
    (ExprOp.mem_opSet_iff.mpr (Or.inr (ExprOp.isLeaf_var 0))) (hmem1 h14)
  have he15 := extractSymExpr_eq_var hy h1op c (by decide) 1
    (ExprOp.mem_opSet_iff.mpr (Or.inr (ExprOp.isLeaf_var 1))) (hmem1 h15)
  have he7 : extractSymExpr fig1HeapTree fig1Ops y c 7 = .binary .div (.var 0) (.var 1) := by
    rw [extractSymExpr_eq_binary hy h1op c ((fig1_nts_iff 7).mpr (by simp)) hdiv (hmem1 hy7) rfl]
    exact congrArg₂ (SymExpr.binary .div) he14 he15
  have he3 : extractSymExpr fig1HeapTree fig1Ops y c 3 =
      .unary .sqrt (.binary .div (.var 0) (.var 1)) := by
    rw [extractSymExpr_eq_unary hy h1op c ((fig1_nts_iff 3).mpr (by simp)) hsqrt (hmem1 hy3) rfl]
    exact congrArg (SymExpr.unary .sqrt) he7
  have he1 : extractSymExpr fig1HeapTree fig1Ops y c 1 =
      .binary .mul (extractSymExpr fig1HeapTree fig1Ops y c 2)
        (.unary .sqrt (.binary .div (.var 0) (.var 1))) := by
    rw [extractSymExpr_eq_binary hy h1op c ((fig1_nts_iff 1).mpr (by simp)) hmul (hmem1 hy1) rfl]
    exact congrArg (SymExpr.binary .mul _) he3
  have he1_eval (i : Fin 2) : (extractSymExpr fig1HeapTree fig1Ops y c 1).eval (fig1InputX i) =
      2 * Real.pi * Real.sqrt (fig1InputX i 0 / fig1InputX i 1) := by
    rw [he1, SymExpr.eval_mul, he2_eval i]; simp
  have hsq0 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq1 : Real.sqrt (9 / 4 : ℝ) = 3 / 2 := by
    rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hact (i : Fin 2) (n : ℕ) (hn : n ∈ fig1HeapTree.nodes) (ha : isActiveNode y fig1Ops n) :
      (-20 ≤ (extractSymExpr fig1HeapTree fig1Ops y c n).eval (fig1InputX i) ∧
        (extractSymExpr fig1HeapTree fig1Ops y c n).eval (fig1InputX i) ≤ 20) ∧
      (extractSymExpr fig1HeapTree fig1Ops y c n).domainValid (1 / 4) (fig1InputX i) := by
    have hn_cases :
        n = 1 ∨ (n = 2 ∨ n = 4 ∨ n = 5) ∨ n = 3 ∨ n = 7 ∨ n = 14 ∨ n = 15 ∨ n = 6 := by
      rcases fig1_nodes_cases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
    rcases hn_cases with rfl | h245 | rfl | rfl | rfl | rfl | rfl
    · have hdom2 := (hact245 i 2 (Or.inl rfl) ((active_children_of_improvedTree hy htree
        ((fig1_nts_iff 1).mpr (by simp)) hmul (hmem1 hy1)).1 rfl).1).2
      refine ⟨?_, ?_⟩
      · rw [he1_eval i]; fin_cases i <;> (simp [fig1InputX, hsq0, hsq1]; constructor <;> linarith)
      · rw [he1, SymExpr.domainValid_mul]; refine ⟨trivial, hdom2, ?_⟩
        fin_cases i <;> (simp [fig1InputX]; norm_num)
    · exact hact245 i n h245 ha
    · rw [he3]; fin_cases i <;> (simp [fig1InputX, hsq0, hsq1]; norm_num)
    · rw [he7]; fin_cases i <;> (simp [fig1InputX]; norm_num)
    · rw [he14]; fin_cases i <;> (simp [fig1InputX]; norm_num)
    · rw [he15]; fin_cases i <;> (simp [fig1InputX]; norm_num)
    · rw [isActiveNode_iff, (fig1_opSum_eq _ _).2.2] at ha
      have h60 (o : ExprOp 3) : y 6 o = 0 := by
        rw [hy_eq]; exact ite_eq_right_iff.mpr fun hm ↦ by
          have := hS hm; simp [fig1LiteralPairs] at this
      simp [h60] at ha
  have hbox : SatisfiesBoxBounds fig1HeapTree (-10) 10 (-20) 20 c
      (evalActiveV fig1HeapTree fig1Ops fig1InputX y c) := satisfiesBoxBounds_iff.mpr
    ⟨by norm_num, hcbox, fun i n hn ↦ by
      dsimp only [evalActiveV]; split_ifs with ha <;> [exact (hact i n hn ha).1; norm_num]⟩
  have hvc := (minlp_value_constrs_iff_eval_eq hy hbox htree (by norm_num)).mpr fun i n hn ↦
    ⟨evalActiveV_eq_active.2, fun ha ↦ ⟨evalActiveV_eq_active.1 ha, (hact i n hn ha).2⟩⟩
  have hv1 (i : Fin 2) : evalActiveV fig1HeapTree fig1Ops fig1InputX y c i 1 =
      (extractSymExpr fig1HeapTree fig1Ops y c 1).eval (fig1InputX i) :=
    evalActiveV_eq_active.1 (root_active_of_improvedTree hy htree)
  refine ⟨htree, ⟨hy, hbox, htree, hvc.1, hvc.2⟩, he1_eval, ?_⟩
  rw [mseObjective_def, Fin.sum_univ_two, hv1 0, hv1 1, he1_eval 0, he1_eval 1]
  simp [fig1ObsZ, fig1InputX, hsq0, hsq1]; ring

/-- **Joint non-vacuity and Figure 1 (`Fig:Expr`) pendulum witness**. -/
theorem pendulum_fig1_witness :
    (SatisfiesImpN fig1HeapTree fig1Ops fig1InputX (-10) 10 (-20) 20 (1 / 4)
        fig1LiteralY fig1LiteralC fig1LiteralV ∧
      (∀ i : Fin 2, (extractSymExpr fig1HeapTree fig1Ops fig1LiteralY fig1LiteralC 1).eval
          (fig1InputX i) = 2 * Real.pi * Real.sqrt (fig1InputX i 0 / fig1InputX i 1)) ∧
      mseObjective 2 fig1ObsZ fig1LiteralV = 0 ∧
      ¬ SatisfiesImprovedRedundancy fig1HeapTree fig1Ops fig1LiteralY) ∧
    (SatisfiesImprovedMINLP fig1HeapTree fig1Ops fig1InputX (-10) 10 (-20) 20 (1 / 4)
        fig1ReducedY fig1ReducedC fig1ReducedV ∧
      SatisfiesSoundDepth2Cut fig1HeapTree fig1InputX (1 / 4) fig1ReducedY ∧
      (∀ i : Fin 2, (extractSymExpr fig1HeapTree fig1Ops fig1ReducedY fig1ReducedC 1).eval
          (fig1InputX i) = 2 * Real.pi * Real.sqrt (fig1InputX i 0 / fig1InputX i 1)) ∧
      mseObjective 2 fig1ObsZ fig1ReducedV = 0 ∧
      (xPosi fig1InputX).Nonempty ∧ (xNega fig1InputX).Nonempty ∧ (xZero fig1InputX).Nonempty ∧
      (∃ o ∈ fig1Ops, ∃ o' ∈ fig1Ops, ExprOp.isInverseUnaryPair o o')) := by
  have := Real.pi_gt_three; have := Real.pi_lt_four
  have hcst : (.cst : ExprOp 3) ∈ ExprOp.opSet fig1Ops :=
    ExprOp.mem_opSet_iff.mpr (Or.inr ExprOp.isLeaf_cst)
  have hmul : (.mul : ExprOp 3) ∈ ExprOp.opSet fig1Ops :=
    ExprOp.mem_opSet_iff.mpr (Or.inl ⟨by simp [fig1Ops], Or.inl rfl⟩)
  have hyL : IsValidBinaryY fig1HeapTree fig1Ops fig1LiteralY :=
    fig1_validY_of_pairs fig1LiteralPairs fig1LiteralY rfl (Finset.subset_insert _ _)
  have h1opL : SatisfiesAtMostOneOp fig1HeapTree fig1Ops fig1LiteralY :=
    satisfiesAtMostOneOp_iff.mpr fun n hn ↦ by
      rw [(fig1_opSum_eq _ _).2.2]
      rcases fig1_nodes_cases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [fig1LiteralY, fig1LiteralPairs]
  have he4 := extractSymExpr_eq_cst hyL h1opL fig1LiteralC (n := 4) (by decide) hcst
    (by norm_num [fig1LiteralY, fig1LiteralPairs])
  have he5 := extractSymExpr_eq_cst hyL h1opL fig1LiteralC (n := 5) (by decide) hcst
    (by norm_num [fig1LiteralY, fig1LiteralPairs])
  have he2L : extractSymExpr fig1HeapTree fig1Ops fig1LiteralY fig1LiteralC 2 =
      .binary .mul (.cst 2) (.cst Real.pi) := by
    rw [extractSymExpr_eq_binary hyL h1opL fig1LiteralC ((fig1_nts_iff 2).mpr (by simp)) hmul
      (by norm_num [fig1LiteralY, fig1LiteralPairs]) rfl]
    exact congrArg₂ (SymExpr.binary .mul) he4 he5
  obtain ⟨_, himpNL, he1L, hmseL⟩ := fig1_tree_of_pairs fig1LiteralPairs fig1LiteralY rfl
    fig1LiteralC hyL (Finset.subset_insert _ _) (by simp [fig1LiteralPairs]) h1opL
    (fun n hn ↦ by
      rw [(fig1_opSum_eq _ _).2.1, (fig1_opSum_eq _ _).2.2]
      rcases (fig1_nts_iff n).mp hn with rfl | rfl | rfl | rfl <;>
        norm_num [fig1LiteralY, fig1LiteralPairs])
    (fun n hn ↦ by
      rw [(fig1_opSum_eq _ _).1, (fig1_opSum_eq _ _).2.2]
      rcases (fig1_nts_iff n).mp hn with rfl | rfl | rfl | rfl <;>
        norm_num [fig1LiteralY, fig1LiteralPairs])
    (fun n hn ↦ by
      rcases fig1_nodes_cases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only [fig1LiteralC]; split_ifs <;> [norm_num; (constructor <;> linarith); norm_num]))
    (fun i n hn _ ↦ by
      rcases hn with rfl | rfl | rfl
      · rw [he2L]; simp; constructor <;> linarith
      · rw [he4]; simp [fig1LiteralC]; norm_num
      · rw [he5]; simp [fig1LiteralC]; constructor <;> linarith)
    (fun i ↦ by simp [he2L])
  have hnot_redL : ¬ SatisfiesImprovedRedundancy fig1HeapTree fig1Ops fig1LiteralY := fun hred ↦ by
    have h21d := (satisfiesSharedRedundancyCuts_iff.mp
      (satisfiesImprovedRedundancy_iff.mp hred).2.2.2).1 2 ((fig1_nts_iff 2).mpr (by simp))
    norm_num [fig1LiteralY, fig1LiteralPairs] at h21d
  have hyR : IsValidBinaryY fig1HeapTree fig1Ops fig1ReducedY :=
    fig1_validY_of_pairs fig1ReducedPairs fig1ReducedY rfl (by decide)
  have h1opR : SatisfiesAtMostOneOp fig1HeapTree fig1Ops fig1ReducedY :=
    satisfiesAtMostOneOp_iff.mpr fun n hn ↦ by
      rw [(fig1_opSum_eq _ _).2.2]
      rcases fig1_nodes_cases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [fig1ReducedY, fig1ReducedPairs]
  have he2R := extractSymExpr_eq_cst hyR h1opR fig1ReducedC (n := 2) (by decide) hcst
    (by norm_num [fig1ReducedY, fig1ReducedPairs])
  obtain ⟨htreeR, himpNR, he1R, hmseR⟩ := fig1_tree_of_pairs fig1ReducedPairs fig1ReducedY
    rfl fig1ReducedC hyR (by decide) (by simp [fig1ReducedPairs]) h1opR
    (fun n hn ↦ by
      rw [(fig1_opSum_eq _ _).2.1, (fig1_opSum_eq _ _).2.2]
      rcases (fig1_nts_iff n).mp hn with rfl | rfl | rfl | rfl <;>
        norm_num [fig1ReducedY, fig1ReducedPairs])
    (fun n hn ↦ by
      rw [(fig1_opSum_eq _ _).1, (fig1_opSum_eq _ _).2.2]
      rcases (fig1_nts_iff n).mp hn with rfl | rfl | rfl | rfl <;>
        norm_num [fig1ReducedY, fig1ReducedPairs])
    (fun n hn ↦ by
      rcases fig1_nodes_cases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only [fig1ReducedC]; split_ifs <;> [constructor <;> linarith; norm_num]))
    (fun i n hn ha ↦ by
      rcases hn with rfl | rfl | rfl
      · rw [he2R]; simp [fig1ReducedC]; constructor <;> linarith
      all_goals
        rw [isActiveNode_iff, (fig1_opSum_eq _ _).2.2] at ha
        norm_num [fig1ReducedY, fig1ReducedPairs] at ha)
    (fun i ↦ by rw [he2R]; simp [fig1ReducedC])
  have hredR : SatisfiesImprovedRedundancy fig1HeapTree fig1Ops fig1ReducedY := by
    rw [satisfiesImprovedRedundancy_iff]
    refine ⟨fun n hn _ ↦ ?_, fun n hn _ ↦ ?_, satisfiesRightCstCut_iff.mpr fun n hn ↦ ?_,
      satisfiesSharedRedundancyCuts_iff.mpr ⟨fun n hn ↦ ?_, fun n hn o o' _ _ hpair ↦ ?_⟩⟩
    · rcases (fig1_nts_iff n).mp hn with rfl | rfl | rfl | rfl <;>
        norm_num [fig1ReducedY, fig1ReducedPairs]
    · rcases (fig1_nts_iff n).mp hn with rfl | rfl | rfl | rfl <;>
        norm_num [fig1ReducedY, fig1ReducedPairs]
    · rcases (fig1_nts_iff n).mp hn with rfl | rfl | rfl | rfl <;>
        norm_num [fig1ReducedY, fig1ReducedPairs]
    · rcases (fig1_nts_iff n).mp hn with rfl | rfl | rfl | rfl <;>
        norm_num [fig1ReducedY, fig1ReducedPairs]
    · obtain ⟨hu, hu'⟩ := ExprOp.isInverseUnaryPair_imp_isUnary hpair
      have hnot3 (m : ℕ) (hm : m ≠ 3) (op : ExprOp 3) (hop_u : op.isUnary = true) :
          fig1ReducedY m op = 0 := ite_eq_right_iff.mpr fun hmem ↦ by
        simp only [fig1ReducedPairs, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h <;>
          first | exact absurd rfl hm | simp at hop_u
      rcases (fig1_nts_iff n).mp hn with rfl | rfl | rfl | rfl
      · rw [hnot3 1 (by omega) o hu, zero_add]; exact (hyR.isBinary 3 o').le_one
      · rw [hnot3 2 (by omega) o hu, zero_add]; exact (hyR.isBinary 5 o').le_one
      · rw [hnot3 7 (by omega) o' hu', add_zero]; exact (hyR.isBinary 3 o).le_one
      · rw [hnot3 7 (by omega) o hu, zero_add]; exact (hyR.isBinary 15 o').le_one
  have himplR : SatisfiesDepth1ImplCuts fig1HeapTree fig1InputX fig1ReducedY := by
    have hv2 (m : ℕ) : fig1ReducedY m (.var 2) = 0 := by simp [fig1ReducedY, fig1ReducedPairs]
    have hj2 (j : Fin 3) (hj : j ∈ xZero fig1InputX ∨ j ∈ xNega fig1InputX) : j = 2 := by
      fin_cases j <;> [exfalso; exfalso; rfl] <;>
        (rcases hj with hz | hn <;> [obtain ⟨i, hi⟩ := mem_xZero.mp hz;
          obtain ⟨i, hi⟩ := mem_xNega.mp hn] <;> fin_cases i <;> norm_num [fig1InputX] at hi)
    exact satisfiesDepth1ImplCuts_iff.mpr
      ⟨fun j hj n _ ↦ by rw [hj2 j (Or.inl hj), hv2, add_zero]; exact (hyR.isBinary n .div).le_one,
       fun j hj n _ ↦ by rw [hj2 j (Or.inr hj), hv2, add_zero]; exact (hyR.isBinary n .sqrt).le_one,
       fun j hj n _ ↦ by
         rw [(Finset.mem_union.mp hj).elim (hj2 j ∘ Or.inr) (hj2 j ∘ Or.inl), hv2, add_zero]
         exact (hyR.isBinary n .log).le_one⟩
  have hsymR (h : 0 < 2) :
      SatisfiesSymmetryBreaking fig1HeapTree (-20) 20 fig1ReducedY fig1ReducedV ⟨0, h⟩ := by
    rw [satisfiesSymmetryBreaking_iff]; intro n hpr hnt
    have hv := (satisfiesBoxBounds_iff.mp himpNR.2.1).2.2 0
    obtain ⟨hnL, hnR⟩ := FullHeapTree.child_mem_of_nonterminal hnt
    have := hv (2 * n) hnL; have := hv (2 * n + 1) hnR
    rcases (fig1_nts_iff n).mp hnt with rfl | rfl | rfl | rfl
    · exact absurd hpr fig1HeapTree_perfectRoots_split.2.2.1
    · have : fig1ReducedY 2 .add = 0 ∧ fig1ReducedY 2 .mul = 0 := by
        norm_num [fig1ReducedY, fig1ReducedPairs]
      change evalActiveV fig1HeapTree fig1Ops fig1InputX fig1ReducedY fig1ReducedC 0 4 -
        evalActiveV fig1HeapTree fig1Ops fig1InputX fig1ReducedY fig1ReducedC 0 5 ≥ _; linarith
    · exact absurd hpr fig1HeapTree_perfectRoots_split.2.2.2
    · have : fig1ReducedY 7 .add = 0 ∧ fig1ReducedY 7 .mul = 0 := by
        norm_num [fig1ReducedY, fig1ReducedPairs]
      change evalActiveV fig1HeapTree fig1Ops fig1InputX fig1ReducedY fig1ReducedC 0 14 -
        evalActiveV fig1HeapTree fig1Ops fig1InputX fig1ReducedY fig1ReducedC 0 15 ≥ _; linarith
  have hd2R : SatisfiesSoundDepth2Cut fig1HeapTree fig1InputX (1 / 4) fig1ReducedY := by
    rw [satisfiesSoundDepth2Cut_iff]; intro j k _ n hn _ _
    have hmul0 : fig1ReducedY (2 * n + 1) .mul = 0 := ite_eq_right_iff.mpr fun h ↦ by
      have := fig1HeapTree.pos_mem n hn; simp [fig1ReducedPairs] at h; omega
    rw [hmul0]; linarith [(hyR.isBinary n .sqrt).le_one,
      (hyR.isBinary (4 * n + 2) (.var j)).le_one, (hyR.isBinary (4 * n + 3) (.var k)).le_one]
  exact ⟨⟨himpNL, he1L, hmseL, hnot_redL⟩,
    satisfiesImprovedMINLP_iff.mpr
      ⟨hyR, himpNR.2.1, htreeR, himpNR.2.2.2.1, himpNR.2.2.2.2, hredR, himplR, hsymR⟩,
    hd2R, he1R, hmseR,
    ⟨0, mem_xPosi.mpr ⟨0, by norm_num [fig1InputX]⟩⟩,
    ⟨2, mem_xNega.mpr ⟨0, by norm_num [fig1InputX]⟩⟩,
    ⟨2, mem_xZero.mpr ⟨1, by norm_num [fig1InputX]⟩⟩,
    ⟨.sq, by simp [fig1Ops], .sqrt, by simp [fig1Ops], trivial⟩⟩

end PendulumWitness

end Papers.arxiv_2102_08351
