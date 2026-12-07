module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Theodore P. Papalexopoulos, Christian
   Tjandraatmadja, Ross Anderson, Juan Pablo Vielma, and David Belanger, "Constrained Discrete
   Black-Box Optimization using Mixed-Integer Programming", arXiv:2110.09569 (v3),
   https://arxiv.org/abs/2110.09569. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_09569.ConstrainedIsing
public import Papers.arxiv_2110_09569.NasBenchMilp
public import Papers.arxiv_2110_09569.OneHotNoGood
public import Papers.arxiv_2110_09569.ProblemSetting
public import Papers.arxiv_2110_09569.ReluMilp

/-!
# End-to-End `NN+MILP` Framework, Surrogate Architectures, and Domain Bridges

Formalizes the complete inner- and outer-loop `NN+MILP` acquisition framework, surrogate neural
network architectures (`Linear`, `FC(16)`, `FC(32)`, `FC(16,16)`), and joint end-to-end
instantiations for constrained Ising fine-balance optimization and NAS-Bench-101 architecture search
from `arXiv:2110.09569v3`.

## Main declarations

- **Flattened one-hot encoding and dimension cast**: `Papers.arxiv_2110_09569.castVec`,
  `Papers.arxiv_2110_09569.flatOneHot`, `Papers.arxiv_2110_09569.flatOneHot_injective`,
  `Papers.arxiv_2110_09569.isBinaryVec_flatOneHot`,
  `Papers.arxiv_2110_09569.isUnitIntervalVec_flatOneHot`.
- **Inner-loop `NN+MILP` acquisition formulation and guarantees**:
  `Papers.arxiv_2110_09569.IsNnMilpFeasible`, `Papers.arxiv_2110_09569.nnMilpFeasibleSet`,
  `Papers.arxiv_2110_09569.nnMilpObj`, `Papers.arxiv_2110_09569.surrogateEval`,
  `Papers.arxiv_2110_09569.isExactMilpFormulation_nnMilp`,
  `Papers.arxiv_2110_09569.isExactMilpFormulation_nnMilp_unitBox`,
  `Papers.arxiv_2110_09569.nnMilp_opt_isAcquisitionOpt`,
  `Papers.arxiv_2110_09569.exists_nnMilp_opt_of_nonempty`,
  `Papers.arxiv_2110_09569.exists_nnMilp_opt_of_nonempty_unitBox`,
  `Papers.arxiv_2110_09569.nnMilp_dualGap_guarantee`,
  `Papers.arxiv_2110_09569.nnMilp_outer_loop_noRepeat`.
- **Surrogate model architectures**: `Papers.arxiv_2110_09569.linearSpec`,
  `Papers.arxiv_2110_09569.fcOneLayerSpec`, `Papers.arxiv_2110_09569.fcTwoLayerSpec`,
  `Papers.arxiv_2110_09569.fc16Spec`, `Papers.arxiv_2110_09569.fc32Spec`,
  `Papers.arxiv_2110_09569.fc16x16Spec`.
- **Constrained Ising and NAS-Bench-101 joint bridges**:
  `Papers.arxiv_2110_09569.isingFineBalFc16_nnMilp_witness`,
  `Papers.arxiv_2110_09569.nnMilp_outer_loop_noRepeat_witness`,
  `Papers.arxiv_2110_09569.upperTriFinEquiv7`,
  `Papers.arxiv_2110_09569.nasBenchIndexEquiv`,
  `Papers.arxiv_2110_09569.packNasBenchVec`,
  `Papers.arxiv_2110_09569.packNasBenchFlat`,
  `Papers.arxiv_2110_09569.IsNasBenchNnMilpFeasible`,
  `Papers.arxiv_2110_09569.isMlpBigM_fc16_nasBench`,
  `Papers.arxiv_2110_09569.nasBench_fc16_nnMilp_exact_iff`,
  `Papers.arxiv_2110_09569.nasBench_fc16_cell_bridge`,
  `Papers.arxiv_2110_09569.witnessNasCell_fc16_nnMilp_witness`.

## Source correspondence

Corresponds to `ms.tex` (`arXiv:2110.09569v3`):

- Algorithm 2 (Section 2.1, `\label{alg:nn_milp}`, `ms.tex:191-204`) and Section 3.4
  (`\label{sec:algo_guarantees}`, `ms.tex:306-308`): `nnMilp_opt_isAcquisitionOpt`,
  `exists_nnMilp_opt_of_nonempty`, `nnMilp_dualGap_guarantee`, `nnMilp_outer_loop_noRepeat`,
  `nnMilp_outer_loop_noRepeat_witness`.
- Section 3.3 (`\label{sec:algo_opt}`, Eq. `\eqref{eq:inner_problem}`, `ms.tex:264-293`):
  `flatOneHot`, `IsNnMilpFeasible`, `nnMilpObj`, `surrogateEval`,
  `isExactMilpFormulation_nnMilp`, `isExactMilpFormulation_nnMilp_unitBox`.
- Section 4.1 (`ms.tex:315`) and Appendix E.3.2 (`\label{tab:architecture_runtimes}`, Table 2,
  `ms.tex:717-736`): `linearSpec`, `fcOneLayerSpec`, `fcTwoLayerSpec`, `fc16Spec`, `fc32Spec`,
  `fc16x16Spec`.
- Section 4.3 (`\label{sec:exp_constr}`, `ms.tex:365-384`): `isingFineBalFc16_nnMilp_witness`,
  `nnMilp_outer_loop_noRepeat_witness`.
- Section 6 (`\label{sec:nas}`, `ms.tex:425-443`) and Appendix G / G.2
  (`\label{sec:nasbench_formulation}`, `\label{sec:app_nasbench_form}`): `upperTriFinEquiv7`,
  `nasBenchIndexEquiv`, `packNasBenchVec`, `packNasBenchFlat`, `IsNasBenchNnMilpFeasible`,
  `isMlpBigM_fc16_nasBench`, `nasBench_fc16_nnMilp_exact_iff`, `nasBench_fc16_cell_bridge`,
  `witnessNasCell_fc16_nnMilp_witness`.
-/

@[expose] public section

open Matrix Optimization

namespace Papers.arxiv_2110_09569

/-! ### 1. Dimension Cast and Flattened One-Hot Encoding -/

section FlatOneHot

/-- Transport a coordinate vector `z : Fin n → ℝ` along a dimension equality `h : m = n`. -/
def castVec {m n : ℕ} (h : m = n) (z : Fin n → ℝ) : Fin m → ℝ :=
  fun i ↦ z (i.cast h)

lemma castVec_def {m n : ℕ} (h : m = n) (z : Fin n → ℝ) :
    castVec h z = fun i ↦ z (i.cast h) := rfl

@[simp, grind =]
lemma castVec_apply {m n : ℕ} (h : m = n) (z : Fin n → ℝ) (i : Fin m) :
    castVec h z i = z (i.cast h) := rfl

@[simp, grind =]
lemma castVec_rfl {n : ℕ} (z : Fin n → ℝ) : castVec rfl z = z := rfl

@[simp, grind =]
lemma castVec_symm_castVec {m n : ℕ} (h : m = n) (z : Fin n → ℝ) :
    castVec h.symm (castVec h z) = z := by
  subst h; rfl

@[grind =]
lemma castVec_castVec_symm {m n : ℕ} (h : m = n) (z : Fin m → ℝ) :
    castVec h (castVec h.symm z) = z := by
  subst h; rfl

/-- Dimension transport `castVec h` is injective. -/
theorem castVec_injective {m n : ℕ} (h : m = n) : Function.Injective (castVec h) := by
  subst h; exact Function.injective_id

/-- Dimension transport preserves unit-interval bounds `[0, 1]`. -/
theorem isUnitIntervalVec_castVec {m n : ℕ} (h : m = n) {z : Fin n → ℝ}
    (hz : IsUnitIntervalVec z) : IsUnitIntervalVec (castVec h z) := by
  subst h; exact hz

/-- Flattened one-hot encoding in `Fin d → ℝ` obtained by reindexing `oneHotEncode x` along an
equivalence `e : (Σ i, α i) ≃ Fin d`. -/
def flatOneHot {ι : Type*} {α : ι → Type*} [∀ i, DecidableEq (α i)] {d : ℕ}
    (e : (Σ i, α i) ≃ Fin d) (x : ∀ i, α i) : Fin d → ℝ :=
  oneHotEncode x ∘ e.symm

lemma flatOneHot_def {ι : Type*} {α : ι → Type*} [∀ i, DecidableEq (α i)] {d : ℕ}
    (e : (Σ i, α i) ≃ Fin d) (x : ∀ i, α i) :
    flatOneHot e x = oneHotEncode x ∘ e.symm := rfl

@[simp, grind =]
lemma flatOneHot_apply {ι : Type*} {α : ι → Type*} [∀ i, DecidableEq (α i)] {d : ℕ}
    (e : (Σ i, α i) ≃ Fin d) (x : ∀ i, α i) (j : Fin d) :
    flatOneHot e x j = oneHotEncode x (e.symm j) := rfl

@[simp, grind =]
lemma flatOneHot_comp_equiv {ι : Type*} {α : ι → Type*} [∀ i, DecidableEq (α i)] {d : ℕ}
    (e : (Σ i, α i) ≃ Fin d) (x : ∀ i, α i) :
    flatOneHot e x ∘ e = oneHotEncode x := by
  funext p
  simp [Function.comp_apply]

/-- The flattened one-hot encoding `flatOneHot e` is injective. -/
theorem flatOneHot_injective {ι : Type*} {α : ι → Type*} [∀ i, DecidableEq (α i)] {d : ℕ}
    (e : (Σ i, α i) ≃ Fin d) :
    Function.Injective (flatOneHot (α := α) e) := by
  intro x y hxy
  apply oneHotEncode_injective
  rw [← flatOneHot_comp_equiv e x, ← flatOneHot_comp_equiv e y, hxy]

/-- Every coordinate of `flatOneHot e x` is binary (`0` or `1`). -/
theorem isBinaryVec_flatOneHot {ι : Type*} {α : ι → Type*} [∀ i, DecidableEq (α i)] {d : ℕ}
    (e : (Σ i, α i) ≃ Fin d) (x : ∀ i, α i) :
    IsBinaryVec (flatOneHot e x) :=
  isBinaryVec_comp e.symm (isBinaryVec_oneHotEncode x)

/-- Every coordinate of `flatOneHot e x` lies in `[0, 1]`. -/
theorem isUnitIntervalVec_flatOneHot {ι : Type*} {α : ι → Type*} [∀ i, DecidableEq (α i)]
    {d : ℕ} (e : (Σ i, α i) ≃ Fin d) (x : ∀ i, α i) :
    ∀ j, 0 ≤ flatOneHot e x j ∧ flatOneHot e x j ≤ 1 :=
  (isBinaryVec_flatOneHot e x).isUnitIntervalVec

end FlatOneHot

/-! ### 2. `NN+MILP` Inner-Loop Acquisition MILP and Guarantees -/

section NnMilpInnerLoop

/-- Three-component `NN+MILP` acquisition MILP feasibility predicate:
1. `z ∘ e` is a valid one-hot binary vector whose decoded point lies in `Ω`;
2. `z ∘ e` satisfies the tightened RHS-2 no-good constraint for every `xBar ∈ X`;
3. `(castVec hin z, h, αv, y)` satisfies the multi-layer Big-$M$ ReLU MLP `IsMlpBigM`. -/
def IsNnMilpFeasible {ι : Type*} {α : ι → Type*} [Fintype ι] [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] {d k : ℕ} (e : (Σ i, α i) ≃ Fin d)
    (Ω : Set (∀ i, α i)) (X : Finset (∀ i, α i))
    (A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1)) (hin : A.width 0 = d)
    (θ : A.Parameters)
    (M₀ M₁ : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ)
    (z : Fin d → ℝ)
    (h : (i : Fin (k + 1)) → Fin (A.width i.castSucc) → ℝ)
    (αv : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ)
    (y : Fin (A.width (Fin.last (k + 1))) → ℝ) : Prop :=
  (∃ hz : IsOneHotVec (z ∘ e), oneHotEquiv.symm ⟨z ∘ e, hz⟩ ∈ Ω) ∧
    (∀ xBar ∈ X, SatisfiesNoGoodCut 2 (z ∘ e) (oneHotEncode xBar)) ∧
    IsMlpBigM A θ M₀ M₁ (castVec hin z) h αv y

lemma isNnMilpFeasible_def {ι : Type*} {α : ι → Type*} [Fintype ι] [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] {d k : ℕ} (e : (Σ i, α i) ≃ Fin d)
    (Ω : Set (∀ i, α i)) (X : Finset (∀ i, α i))
    (A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1)) (hin : A.width 0 = d)
    (θ : A.Parameters)
    (M₀ M₁ : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ)
    (z : Fin d → ℝ)
    (h : (i : Fin (k + 1)) → Fin (A.width i.castSucc) → ℝ)
    (αv : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ)
    (y : Fin (A.width (Fin.last (k + 1))) → ℝ) :
    IsNnMilpFeasible e Ω X A hin θ M₀ M₁ z h αv y =
      ((∃ hz : IsOneHotVec (z ∘ e), oneHotEquiv.symm ⟨z ∘ e, hz⟩ ∈ Ω) ∧
        (∀ xBar ∈ X, SatisfiesNoGoodCut 2 (z ∘ e) (oneHotEncode xBar)) ∧
        IsMlpBigM A θ M₀ M₁ (castVec hin z) h αv y) := rfl

@[simp, grind =]
lemma isNnMilpFeasible_iff {ι : Type*} {α : ι → Type*} [Fintype ι] [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] {d k : ℕ} {e : (Σ i, α i) ≃ Fin d}
    {Ω : Set (∀ i, α i)} {X : Finset (∀ i, α i)}
    {A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1)} {hin : A.width 0 = d}
    {θ : A.Parameters}
    {M₀ M₁ : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ}
    {z : Fin d → ℝ}
    {h : (i : Fin (k + 1)) → Fin (A.width i.castSucc) → ℝ}
    {αv : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ}
    {y : Fin (A.width (Fin.last (k + 1))) → ℝ} :
    IsNnMilpFeasible e Ω X A hin θ M₀ M₁ z h αv y ↔
      (∃ hz : IsOneHotVec (z ∘ e), oneHotEquiv.symm ⟨z ∘ e, hz⟩ ∈ Ω) ∧
        (∀ xBar ∈ X, SatisfiesNoGoodCut 2 (z ∘ e) (oneHotEncode xBar)) ∧
        IsMlpBigM A θ M₀ M₁ (castVec hin z) h αv y := Iff.rfl

/-- Feasible set of the `NN+MILP` inner-loop acquisition MILP in product form. -/
def nnMilpFeasibleSet {ι : Type*} {α : ι → Type*} [Fintype ι] [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] {d k : ℕ} (e : (Σ i, α i) ≃ Fin d)
    (Ω : Set (∀ i, α i)) (X : Finset (∀ i, α i))
    (A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1)) (hin : A.width 0 = d)
    (θ : A.Parameters)
    (M₀ M₁ : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ) :
    Set ((Fin d → ℝ) ×
      ((i : Fin (k + 1)) → Fin (A.width i.castSucc) → ℝ) ×
      ((l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ) ×
      (Fin (A.width (Fin.last (k + 1))) → ℝ)) :=
  {p | IsNnMilpFeasible e Ω X A hin θ M₀ M₁ p.1 p.2.1 p.2.2.1 p.2.2.2}

lemma nnMilpFeasibleSet_def {ι : Type*} {α : ι → Type*} [Fintype ι] [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] {d k : ℕ} (e : (Σ i, α i) ≃ Fin d)
    (Ω : Set (∀ i, α i)) (X : Finset (∀ i, α i))
    (A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1)) (hin : A.width 0 = d)
    (θ : A.Parameters)
    (M₀ M₁ : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ) :
    nnMilpFeasibleSet e Ω X A hin θ M₀ M₁ =
      {p | IsNnMilpFeasible e Ω X A hin θ M₀ M₁ p.1 p.2.1 p.2.2.1 p.2.2.2} := rfl

@[simp, grind =]
lemma mem_nnMilpFeasibleSet_iff {ι : Type*} {α : ι → Type*} [Fintype ι] [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] {d k : ℕ} {e : (Σ i, α i) ≃ Fin d}
    {Ω : Set (∀ i, α i)} {X : Finset (∀ i, α i)}
    {A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1)} {hin : A.width 0 = d}
    {θ : A.Parameters}
    {M₀ M₁ : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ}
    {p : (Fin d → ℝ) ×
      ((i : Fin (k + 1)) → Fin (A.width i.castSucc) → ℝ) ×
      ((l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ) ×
      (Fin (A.width (Fin.last (k + 1))) → ℝ)} :
    p ∈ nnMilpFeasibleSet e Ω X A hin θ M₀ M₁ ↔
      IsNnMilpFeasible e Ω X A hin θ M₀ M₁ p.1 p.2.1 p.2.2.1 p.2.2.2 := Iff.rfl

/-- Scalar MILP objective extracted from the output neuron of `y`. -/
def nnMilpObj {k : ℕ} {A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1)}
    (hout : A.width (Fin.last (k + 1)) = 1)
    (y : Fin (A.width (Fin.last (k + 1))) → ℝ) : ℝ :=
  y ⟨0, Nat.lt_of_lt_of_eq Nat.zero_lt_one hout.symm⟩

lemma nnMilpObj_def {k : ℕ} {A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1)}
    (hout : A.width (Fin.last (k + 1)) = 1)
    (y : Fin (A.width (Fin.last (k + 1))) → ℝ) :
    nnMilpObj hout y = y ⟨0, Nat.lt_of_lt_of_eq Nat.zero_lt_one hout.symm⟩ := rfl

@[simp, grind =]
lemma nnMilpObj_apply {k : ℕ} {A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1)}
    (hout : A.width (Fin.last (k + 1)) = 1)
    (y : Fin (A.width (Fin.last (k + 1))) → ℝ) :
    nnMilpObj hout y = y ⟨0, Nat.lt_of_lt_of_eq Nat.zero_lt_one hout.symm⟩ := rfl

/-- Scalar surrogate evaluation `fHat(x)` of a neural network `(A, θ)` on `x : ∀ i, α i` via its
flattened one-hot encoding `flatOneHot e x`. -/
def surrogateEval {ι : Type*} {α : ι → Type*} [∀ i, DecidableEq (α i)] {d k : ℕ}
    (e : (Σ i, α i) ≃ Fin d) (A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1))
    (hin : A.width 0 = d) (hout : A.width (Fin.last (k + 1)) = 1)
    (θ : A.Parameters) (x : ∀ i, α i) : ℝ :=
  (A.realize θ (castVec hin (flatOneHot e x)))
    ⟨0, Nat.lt_of_lt_of_eq Nat.zero_lt_one hout.symm⟩

lemma surrogateEval_def {ι : Type*} {α : ι → Type*} [∀ i, DecidableEq (α i)] {d k : ℕ}
    (e : (Σ i, α i) ≃ Fin d) (A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1))
    (hin : A.width 0 = d) (hout : A.width (Fin.last (k + 1)) = 1)
    (θ : A.Parameters) (x : ∀ i, α i) :
    surrogateEval e A hin hout θ x =
      (A.realize θ (castVec hin (flatOneHot e x)))
        ⟨0, Nat.lt_of_lt_of_eq Nat.zero_lt_one hout.symm⟩ := rfl

@[simp, grind =]
lemma surrogateEval_apply {ι : Type*} {α : ι → Type*} [∀ i, DecidableEq (α i)] {d k : ℕ}
    (e : (Σ i, α i) ≃ Fin d) (A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1))
    (hin : A.width 0 = d) (hout : A.width (Fin.last (k + 1)) = 1)
    (θ : A.Parameters) (x : ∀ i, α i) :
    surrogateEval e A hin hout θ x =
      (A.realize θ (castVec hin (flatOneHot e x)))
        ⟨0, Nat.lt_of_lt_of_eq Nat.zero_lt_one hout.symm⟩ := rfl

/-- Equivalent characterization of `IsNnMilpFeasible` replacing the `oneHotEquiv` decoding with
`∃ x ∈ Ω, oneHotEncode x = z ∘ e`. -/
theorem isNnMilpFeasible_iff_exists {ι : Type*} {α : ι → Type*} [Fintype ι]
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] {d k : ℕ}
    {e : (Σ i, α i) ≃ Fin d} {Ω : Set (∀ i, α i)} {X : Finset (∀ i, α i)}
    {A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1)} {hin : A.width 0 = d}
    {θ : A.Parameters} {M₀ M₁ : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ}
    {z : Fin d → ℝ} {h : (i : Fin (k + 1)) → Fin (A.width i.castSucc) → ℝ}
    {αv : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ}
    {y : Fin (A.width (Fin.last (k + 1))) → ℝ} :
    IsNnMilpFeasible e Ω X A hin θ M₀ M₁ z h αv y ↔
      (∃ x ∈ Ω, oneHotEncode x = z ∘ e) ∧
        (∀ xBar ∈ X, SatisfiesNoGoodCut 2 (z ∘ e) (oneHotEncode xBar)) ∧
        IsMlpBigM A θ M₀ M₁ (castVec hin z) h αv y := by
  simp only [isNnMilpFeasible_iff]
  refine and_congr_left' ?_
  constructor
  · rintro ⟨hz, hxMem⟩
    exact ⟨oneHotEquiv.symm ⟨z ∘ e, hz⟩, hxMem, oneHotEncode_oneHotEquiv_symm hz⟩
  · rintro ⟨x, hxMem, hxEq⟩
    have hz : IsOneHotVec (z ∘ e) := hxEq ▸ isOneHotVec_oneHotEncode x
    refine ⟨hz, ?_⟩
    have hdec : oneHotEquiv.symm ⟨z ∘ e, hz⟩ = x := by
      apply oneHotEncode_injective
      rw [oneHotEncode_oneHotEquiv_symm hz, hxEq]
    exact hdec ▸ hxMem

/-- Exactness of the three-component `NN+MILP` acquisition MILP: whenever `A` uses `Real.relu` at
all hidden layers and `(M₀, M₁)` bound all pre-activations along `Ω \ X`, `nnMilpFeasibleSet` is an
`IsExactMilpFormulation` for `surrogateEval` over `Ω \ X`. -/
theorem isExactMilpFormulation_nnMilp {ι : Type*} {α : ι → Type*} [Fintype ι]
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] {d k : ℕ}
    (e : (Σ i, α i) ≃ Fin d) (Ω : Set (∀ i, α i)) (X : Finset (∀ i, α i))
    (A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1)) (hin : A.width 0 = d)
    (hout : A.width (Fin.last (k + 1)) = 1) (θ : A.Parameters)
    (hact : ∀ l : Fin k, A.activation l = Real.relu)
    {M₀ M₁ : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ}
    (hpre : ∀ x ∈ Ω, x ∉ X →
      ∀ (l : Fin k) (j : Fin (A.width l.castSucc.succ)),
        ((θ l.castSucc).1 *ᵥ
          A.evalPrefix θ (castVec hin (flatOneHot e x)) l.castSucc.castSucc +
            (θ l.castSucc).2) j ≤ M₀ l j ∧
        -(((θ l.castSucc).1 *ᵥ
          A.evalPrefix θ (castVec hin (flatOneHot e x)) l.castSucc.castSucc +
            (θ l.castSucc).2) j) ≤ M₁ l j) :
    IsExactMilpFormulation (Ω \ (X : Set (∀ i, α i))) (surrogateEval e A hin hout θ)
      (nnMilpFeasibleSet e Ω X A hin θ M₀ M₁) (flatOneHot e)
      (fun p ↦ nnMilpObj hout p.2.2.2) := by
  rw [isExactMilpFormulation_iff]
  refine ⟨flatOneHot_injective e, ?_, ?_, ?_⟩
  · intro x
    simp only [Set.mem_sdiff, Finset.mem_coe, mem_nnMilpFeasibleSet_iff,
      isNnMilpFeasible_iff_exists, flatOneHot_comp_equiv]
    constructor
    · rintro ⟨hxΩ, hxX⟩
      obtain ⟨h, αv, hmlp⟩ := exists_isMlpBigM_of_bounds hact (hpre x hxΩ hxX)
      refine ⟨(h, αv, A.realize θ (castVec hin (flatOneHot e x))), ⟨x, hxΩ, rfl⟩, ?_, hmlp⟩
      exact ((forall_satisfiesNoGoodCut_two_iff_notMem Ω X x).mpr ⟨hxΩ, hxX⟩).2
    · rintro ⟨⟨h, αv, y⟩, ⟨x', hx'Ω, hx'Eq⟩, hcuts, _⟩
      obtain rfl : x = x' := (oneHotEncode_injective hx'Eq).symm
      exact (forall_satisfiesNoGoodCut_two_iff_notMem Ω X x).mp ⟨hx'Ω, hcuts⟩
  · intro z ⟨h, αv, y⟩ hmem
    rw [mem_nnMilpFeasibleSet_iff, isNnMilpFeasible_iff_exists] at hmem
    obtain ⟨x, _, hxEq⟩ := hmem.1
    refine ⟨x, ?_⟩
    funext j
    have hj := congrFun hxEq (e.symm j)
    simpa [flatOneHot_apply] using hj
  · intro x ⟨h, αv, y⟩ hmem
    rw [mem_nnMilpFeasibleSet_iff, isNnMilpFeasible_iff] at hmem
    have hy : y = A.realize θ (castVec hin (flatOneHot e x)) :=
      eq_realize_of_isMlpBigM hact hmem.2.2
    rw [nnMilpObj_apply, surrogateEval_apply, hy]

/-- Unit-box (`[0, 1]^d`) exactness of `NN+MILP` using interval-propagated Big-$M$ constants
`propPreBounds A θ 0 1`: requires no external pre-activation bound assumption because every
flattened one-hot vector lies in `[0, 1]^d`. -/
theorem isExactMilpFormulation_nnMilp_unitBox {ι : Type*} {α : ι → Type*} [Fintype ι]
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] {d k : ℕ}
    (e : (Σ i, α i) ≃ Fin d) (Ω : Set (∀ i, α i)) (X : Finset (∀ i, α i))
    (A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1)) (hin : A.width 0 = d)
    (hout : A.width (Fin.last (k + 1)) = 1) (θ : A.Parameters)
    (hact : ∀ l : Fin k, A.activation l = Real.relu) :
    IsExactMilpFormulation (Ω \ (X : Set (∀ i, α i))) (surrogateEval e A hin hout θ)
      (nnMilpFeasibleSet e Ω X A hin θ
        (fun l j ↦ (propPreBounds A θ 0 1 l).2 j)
        (fun l j ↦ -(propPreBounds A θ 0 1 l).1 j))
      (flatOneHot e) (fun p ↦ nnMilpObj hout p.2.2.2) := by
  refine isExactMilpFormulation_nnMilp e Ω X A hin hout θ hact fun x _ _ l j ↦ ?_
  have hbox : ∀ r : Fin (A.width 0), (0 : Fin (A.width 0) → ℝ) r ≤
      castVec hin (flatOneHot e x) r ∧
      castVec hin (flatOneHot e x) r ≤ (1 : Fin (A.width 0) → ℝ) r :=
    isUnitIntervalVec_castVec hin (isUnitIntervalVec_flatOneHot e x)
  have hbounds := (evalPrefix_mem_propBounds hact θ hbox).2.1 l j
  exact ⟨hbounds.2, neg_le_neg hbounds.1⟩

/-- Any global maximizer of `nnMilpObj` over `IsNnMilpFeasible` decodes uniquely to an optimal
solution `xStar` of the acquisition problem `IsAcquisitionOpt Ω X (surrogateEval ...) xStar`. -/
theorem nnMilp_opt_isAcquisitionOpt {ι : Type*} {α : ι → Type*} [Fintype ι]
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] {d k : ℕ}
    {e : (Σ i, α i) ≃ Fin d} {Ω : Set (∀ i, α i)} {X : Finset (∀ i, α i)}
    {A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1)} {hin : A.width 0 = d}
    {hout : A.width (Fin.last (k + 1)) = 1} {θ : A.Parameters}
    {M₀ M₁ : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ}
    (hExact : IsExactMilpFormulation (Ω \ (X : Set (∀ i, α i))) (surrogateEval e A hin hout θ)
      (nnMilpFeasibleSet e Ω X A hin θ M₀ M₁) (flatOneHot e)
      (fun p ↦ nnMilpObj hout p.2.2.2))
    {zStar : Fin d → ℝ} {hStar : (i : Fin (k + 1)) → Fin (A.width i.castSucc) → ℝ}
    {αStar : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ}
    {yStar : Fin (A.width (Fin.last (k + 1))) → ℝ}
    (hFeas : IsNnMilpFeasible e Ω X A hin θ M₀ M₁ zStar hStar αStar yStar)
    (hMax : IsMaxOn (fun p ↦ nnMilpObj hout p.2.2.2)
      (nnMilpFeasibleSet e Ω X A hin θ M₀ M₁) (zStar, hStar, αStar, yStar)) :
    ∃ xStar : ∀ i, α i, flatOneHot e xStar = zStar ∧
      IsAcquisitionOpt Ω X (surrogateEval e A hin hout θ) xStar ∧
      surrogateEval e A hin hout θ xStar = nnMilpObj hout yStar := by
  obtain ⟨xStar, hxS, hxEnc, hxMax, hxObj⟩ :=
    hExact.isMaxOn_of_milp_opt ((mem_nnMilpFeasibleSet_iff).mpr hFeas) hMax
  exact ⟨xStar, hxEnc, isAcquisitionOpt_iff_isBlackBoxOpt_sdiff.mpr ⟨hxS, hxMax⟩, hxObj⟩

/-- Direct-decoding variant of `nnMilp_opt_isAcquisitionOpt` when `flatOneHot e xStar = zStar`. -/
theorem nnMilp_opt_isAcquisitionOpt_of_eq {ι : Type*} {α : ι → Type*} [Fintype ι]
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] {d k : ℕ}
    {e : (Σ i, α i) ≃ Fin d} {Ω : Set (∀ i, α i)} {X : Finset (∀ i, α i)}
    {A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1)} {hin : A.width 0 = d}
    {hout : A.width (Fin.last (k + 1)) = 1} {θ : A.Parameters}
    {M₀ M₁ : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ}
    (hExact : IsExactMilpFormulation (Ω \ (X : Set (∀ i, α i))) (surrogateEval e A hin hout θ)
      (nnMilpFeasibleSet e Ω X A hin θ M₀ M₁) (flatOneHot e)
      (fun p ↦ nnMilpObj hout p.2.2.2))
    {zStar : Fin d → ℝ} {hStar : (i : Fin (k + 1)) → Fin (A.width i.castSucc) → ℝ}
    {αStar : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ}
    {yStar : Fin (A.width (Fin.last (k + 1))) → ℝ}
    (hFeas : IsNnMilpFeasible e Ω X A hin θ M₀ M₁ zStar hStar αStar yStar)
    {xStar : ∀ i, α i} (hDec : flatOneHot e xStar = zStar)
    (hMax : IsMaxOn (fun p ↦ nnMilpObj hout p.2.2.2)
      (nnMilpFeasibleSet e Ω X A hin θ M₀ M₁) (zStar, hStar, αStar, yStar)) :
    IsAcquisitionOpt Ω X (surrogateEval e A hin hout θ) xStar ∧
      surrogateEval e A hin hout θ xStar = nnMilpObj hout yStar := by
  obtain ⟨x', hEnc', hAcq', hObj'⟩ := nnMilp_opt_isAcquisitionOpt hExact hFeas hMax
  obtain rfl : x' = xStar := flatOneHot_injective e (hEnc'.trans hDec.symm)
  exact ⟨hAcq', hObj'⟩

/-- Existence of a global MILP acquisition optimum: whenever unsampled feasible points exist
(`(Ω \ ↑X).Nonempty`), `A` is ReLU, and `(M₀, M₁)` bound pre-activations over `Ω \ ↑X`, the
acquisition MILP attains a global maximum whose decoded point solves
`IsAcquisitionOpt Ω X (surrogateEval ...)`. -/
theorem exists_nnMilp_opt_of_nonempty {ι : Type*} {α : ι → Type*} [Fintype ι]
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] {d k : ℕ}
    (e : (Σ i, α i) ≃ Fin d) {Ω : Set (∀ i, α i)} {X : Finset (∀ i, α i)}
    (hNe : (Ω \ (X : Set (∀ i, α i))).Nonempty)
    (A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1)) (hin : A.width 0 = d)
    (hout : A.width (Fin.last (k + 1)) = 1) (θ : A.Parameters)
    (hact : ∀ l : Fin k, A.activation l = Real.relu)
    {M₀ M₁ : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ}
    (hpre : ∀ x ∈ Ω, x ∉ X →
      ∀ (l : Fin k) (j : Fin (A.width l.castSucc.succ)),
        ((θ l.castSucc).1 *ᵥ
          A.evalPrefix θ (castVec hin (flatOneHot e x)) l.castSucc.castSucc +
            (θ l.castSucc).2) j ≤ M₀ l j ∧
        -(((θ l.castSucc).1 *ᵥ
          A.evalPrefix θ (castVec hin (flatOneHot e x)) l.castSucc.castSucc +
            (θ l.castSucc).2) j) ≤ M₁ l j) :
    ∃ (xStar : ∀ i, α i) (zStar : Fin d → ℝ)
      (hStar : (i : Fin (k + 1)) → Fin (A.width i.castSucc) → ℝ)
      (αStar : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ)
      (yStar : Fin (A.width (Fin.last (k + 1))) → ℝ),
      flatOneHot e xStar = zStar ∧
      IsNnMilpFeasible e Ω X A hin θ M₀ M₁ zStar hStar αStar yStar ∧
      IsMaxOn (fun p ↦ nnMilpObj hout p.2.2.2)
        (nnMilpFeasibleSet e Ω X A hin θ M₀ M₁) (zStar, hStar, αStar, yStar) ∧
      IsAcquisitionOpt Ω X (surrogateEval e A hin hout θ) xStar ∧
      surrogateEval e A hin hout θ xStar = nnMilpObj hout yStar := by
  have hExact := isExactMilpFormulation_nnMilp e Ω X A hin hout θ hact hpre
  obtain ⟨xStar, hxAcq⟩ :=
    exists_isAcquisitionOpt_of_nonempty hNe (surrogateEval e A hin hout θ)
  have hxDiff : xStar ∈ Ω \ (X : Set (∀ i, α i)) := ⟨hxAcq.1, hxAcq.2.1⟩
  obtain ⟨⟨hStar, αStar, yStar⟩, hMem⟩ :=
    ((isExactMilpFormulation_iff.mp hExact).2.1 xStar).mp hxDiff
  have hMax : IsMaxOn (fun p ↦ nnMilpObj hout p.2.2.2)
      (nnMilpFeasibleSet e Ω X A hin θ M₀ M₁) (flatOneHot e xStar, hStar, αStar, yStar) := by
    intro p hp
    obtain ⟨x, ⟨hxDiff', -, hxObj⟩, -⟩ := hExact.existsUnique_decode hp
    have hxAcq' : x ∈ Ω ∧ x ∉ X := hxDiff'
    calc
      nnMilpObj hout p.2.2.2 = surrogateEval e A hin hout θ x := hxObj.symm
      _ ≤ surrogateEval e A hin hout θ xStar := hxAcq.2.2 x hxAcq'.1 hxAcq'.2
      _ = nnMilpObj hout yStar :=
        ((isExactMilpFormulation_iff.mp hExact).2.2.2 xStar (hStar, αStar, yStar) hMem).symm
  refine ⟨xStar, flatOneHot e xStar, hStar, αStar, yStar, rfl,
    mem_nnMilpFeasibleSet_iff.mp hMem, hMax, hxAcq, ?_⟩
  exact ((isExactMilpFormulation_iff.mp hExact).2.2.2 xStar (hStar, αStar, yStar) hMem).symm

/-- Unit-box specialization of `exists_nnMilp_opt_of_nonempty` using `propPreBounds A θ 0 1`,
requiring no external pre-activation bound assumption. -/
theorem exists_nnMilp_opt_of_nonempty_unitBox {ι : Type*} {α : ι → Type*} [Fintype ι]
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] {d k : ℕ}
    (e : (Σ i, α i) ≃ Fin d) {Ω : Set (∀ i, α i)} {X : Finset (∀ i, α i)}
    (hNe : (Ω \ (X : Set (∀ i, α i))).Nonempty)
    (A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1)) (hin : A.width 0 = d)
    (hout : A.width (Fin.last (k + 1)) = 1) (θ : A.Parameters)
    (hact : ∀ l : Fin k, A.activation l = Real.relu) :
    ∃ (xStar : ∀ i, α i) (zStar : Fin d → ℝ)
      (hStar : (i : Fin (k + 1)) → Fin (A.width i.castSucc) → ℝ)
      (αStar : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ)
      (yStar : Fin (A.width (Fin.last (k + 1))) → ℝ),
      flatOneHot e xStar = zStar ∧
      IsNnMilpFeasible e Ω X A hin θ
        (fun l j ↦ (propPreBounds A θ 0 1 l).2 j)
        (fun l j ↦ -(propPreBounds A θ 0 1 l).1 j) zStar hStar αStar yStar ∧
      IsMaxOn (fun p ↦ nnMilpObj hout p.2.2.2)
        (nnMilpFeasibleSet e Ω X A hin θ
          (fun l j ↦ (propPreBounds A θ 0 1 l).2 j)
          (fun l j ↦ -(propPreBounds A θ 0 1 l).1 j))
        (zStar, hStar, αStar, yStar) ∧
      IsAcquisitionOpt Ω X (surrogateEval e A hin hout θ) xStar ∧
      surrogateEval e A hin hout θ xStar = nnMilpObj hout yStar := by
  refine exists_nnMilp_opt_of_nonempty e hNe A hin hout θ hact fun x _ _ l j ↦ ?_
  have hbox : ∀ r : Fin (A.width 0), (0 : Fin (A.width 0) → ℝ) r ≤
      castVec hin (flatOneHot e x) r ∧
      castVec hin (flatOneHot e x) r ≤ (1 : Fin (A.width 0) → ℝ) r :=
    isUnitIntervalVec_castVec hin (isUnitIntervalVec_flatOneHot e x)
  have hbounds := (evalPrefix_mem_propBounds hact θ hbox).2.1 l j
  exact ⟨hbounds.2, neg_le_neg hbounds.1⟩

/-- Dual-bound suboptimality guarantee for `NN+MILP`: any feasible MILP point
`(zFeas, hFeas, αFeas, yFeas)` decoding to `xFeas` together with a dual upper bound `UB` satisfies
`xFeas ∈ Ω \ X` and
`surrogateEval ... xStar - surrogateEval ... xFeas ≤ UB - surrogateEval ... xFeas` for any
acquisition optimizer `xStar`. -/
theorem nnMilp_dualGap_guarantee {ι : Type*} {α : ι → Type*} [Fintype ι]
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] {d k : ℕ}
    {e : (Σ i, α i) ≃ Fin d} {Ω : Set (∀ i, α i)} {X : Finset (∀ i, α i)}
    {A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1)} {hin : A.width 0 = d}
    {hout : A.width (Fin.last (k + 1)) = 1} {θ : A.Parameters}
    {M₀ M₁ : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ}
    (hExact : IsExactMilpFormulation (Ω \ (X : Set (∀ i, α i))) (surrogateEval e A hin hout θ)
      (nnMilpFeasibleSet e Ω X A hin θ M₀ M₁) (flatOneHot e)
      (fun p ↦ nnMilpObj hout p.2.2.2))
    {zFeas : Fin d → ℝ} {hFeas : (i : Fin (k + 1)) → Fin (A.width i.castSucc) → ℝ}
    {αFeas : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ}
    {yFeas : Fin (A.width (Fin.last (k + 1))) → ℝ}
    (hMem : IsNnMilpFeasible e Ω X A hin θ M₀ M₁ zFeas hFeas αFeas yFeas)
    {xFeas : ∀ i, α i} (hDec : flatOneHot e xFeas = zFeas)
    {UB : ℝ}
    (hUB : ∀ p ∈ nnMilpFeasibleSet e Ω X A hin θ M₀ M₁, nnMilpObj hout p.2.2.2 ≤ UB) :
    xFeas ∈ Ω \ (X : Set (∀ i, α i)) ∧
      (∀ x ∈ Ω \ (X : Set (∀ i, α i)), surrogateEval e A hin hout θ x ≤ UB) ∧
      0 ≤ UB - surrogateEval e A hin hout θ xFeas ∧
      ∀ xStar, IsAcquisitionOpt Ω X (surrogateEval e A hin hout θ) xStar →
        surrogateEval e A hin hout θ xStar - surrogateEval e A hin hout θ xFeas ≤
          UB - surrogateEval e A hin hout θ xFeas := by
  have hMemSet : (zFeas, hFeas, αFeas, yFeas) ∈ nnMilpFeasibleSet e Ω X A hin θ M₀ M₁ :=
    (mem_nnMilpFeasibleSet_iff (p := (zFeas, hFeas, αFeas, yFeas))).mpr hMem
  have hSub := hExact.suboptimality_le_dualGap hMemSet hDec hUB
  refine ⟨hSub.1, hSub.2.1, hSub.2.2.1, fun xStar hxOpt ↦ ?_⟩
  have hMaxStar : IsMaxOn (surrogateEval e A hin hout θ) (Ω \ (X : Set (∀ i, α i))) xStar :=
    (isAcquisitionOpt_iff_isBlackBoxOpt_sdiff.mp hxOpt).2
  exact hSub.2.2.2 xStar ⟨hxOpt.1, hxOpt.2.1⟩ hMaxStar

/-- Outer-loop `NN+MILP` no-repeat and reward-bound theorem: starting from `n` distinct points in
`Ω` and a budget `N ≥ n`, if every step `t` with `n ≤ t < N` selects an exact `NN+MILP` acquisition
optimizer with interval-propagated Big-$M$ bounds `propPreBounds (A t) (θ t) 0 1`, then all `N`
queried points lie in `Ω`, `xSeq` never repeats a query (`(sampledSet xSeq N).card = N`), and
whenever `0 < N`, `bestObservedReward xSeq f N hN ≤ f xStar` for every global optimum `xStar`. -/
theorem nnMilp_outer_loop_noRepeat {ι : Type*} {α : ι → Type*} [Fintype ι]
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] {d : ℕ}
    (e : (Σ i, α i) ≃ Fin d) {Ω : Set (∀ i, α i)}
    {xSeq : ℕ → ∀ i, α i} (f : (∀ i, α i) → ℝ) {n : ℕ}
    (hInitMem : ∀ k < n, xSeq k ∈ Ω)
    (hInitInj : Set.InjOn xSeq (Finset.range n))
    (k : ℕ → ℕ)
    (A : (t : ℕ) → TauCeti.Neuromanifold.MLPSpec ℝ (k t + 1))
    (hin : ∀ t, (A t).width 0 = d)
    (hout : ∀ t, (A t).width (Fin.last (k t + 1)) = 1)
    (θ : ∀ t, (A t).Parameters)
    (hact : ∀ t (l : Fin (k t)), (A t).activation l = Real.relu)
    {N : ℕ} (hnN : n ≤ N)
    (hSol : ∀ t, n ≤ t → t < N → ∃ (z : Fin d → ℝ)
      (h : (i : Fin (k t + 1)) → Fin ((A t).width i.castSucc) → ℝ)
      (αv : (l : Fin (k t)) → Fin ((A t).width l.castSucc.succ) → ℝ)
      (y : Fin ((A t).width (Fin.last (k t + 1))) → ℝ),
      flatOneHot e (xSeq t) = z ∧
      IsNnMilpFeasible e Ω (sampledSet xSeq t) (A t) (hin t) (θ t)
        (fun l j ↦ (propPreBounds (A t) (θ t) 0 1 l).2 j)
        (fun l j ↦ -(propPreBounds (A t) (θ t) 0 1 l).1 j) z h αv y ∧
      IsMaxOn (fun p ↦ nnMilpObj (hout t) p.2.2.2)
        (nnMilpFeasibleSet e Ω (sampledSet xSeq t) (A t) (hin t) (θ t)
          (fun l j ↦ (propPreBounds (A t) (θ t) 0 1 l).2 j)
          (fun l j ↦ -(propPreBounds (A t) (θ t) 0 1 l).1 j))
        (z, h, αv, y)) :
    (∀ t < N, xSeq t ∈ Ω) ∧
      Set.InjOn xSeq (Finset.range N) ∧
      (sampledSet xSeq N).card = N ∧
      ∀ (hN : 0 < N) {xStar}, IsBlackBoxOpt Ω f xStar →
        bestObservedReward xSeq f N hN ≤ f xStar := by
  let fHat : ℕ → (∀ i, α i) → ℝ := fun t ↦ surrogateEval e (A t) (hin t) (hout t) (θ t)
  refine trajectory_noRepeat_of_budget f (fHat := fHat) hnN hInitMem hInitInj
    fun t hnt htN ↦ ?_
  obtain ⟨z, h, αv, y, hDec, hFeas, hMax⟩ := hSol t hnt htN
  have hExact := isExactMilpFormulation_nnMilp_unitBox e Ω (sampledSet xSeq t)
    (A t) (hin t) (hout t) (θ t) (hact t)
  exact (nnMilp_opt_isAcquisitionOpt_of_eq hExact hFeas hDec hMax).1

end NnMilpInnerLoop

/-! ### 3. Paper Surrogate Architectures (`Linear`, `FC(16)`, `FC(32)`, `FC(16,16)`) -/

section SurrogateArchitectures

/-- Affine surrogate model (`Linear`, no hidden layers) from `ℝ^d` to `ℝ^1`. -/
def linearSpec (d : ℕ) : TauCeti.Neuromanifold.MLPSpec ℝ 1 where
  width i := if i = 0 then d else 1
  activation _ := Real.relu

/-- Single-hidden-layer ReLU MLP specification with input dimension `d`, hidden width `width₁`,
and scalar output (`width₂ = 1`). -/
def fcOneLayerSpec (d width₁ : ℕ) : TauCeti.Neuromanifold.MLPSpec ℝ 2 where
  width i := if i = 0 then d else if i = 1 then width₁ else 1
  activation _ := Real.relu

/-- Two-hidden-layer ReLU MLP specification with input dimension `d`, hidden widths `width₁` and
`width₂`, and scalar output (`width₃ = 1`). -/
def fcTwoLayerSpec (d width₁ width₂ : ℕ) : TauCeti.Neuromanifold.MLPSpec ℝ 3 where
  width i := if i = 0 then d else if i = 1 then width₁ else if i = 2 then width₂ else 1
  activation _ := Real.relu

/-- Main paper surrogate architecture `FC(16)`: single hidden layer of `16` ReLU neurons. -/
def fc16Spec (d : ℕ) : TauCeti.Neuromanifold.MLPSpec ℝ 2 :=
  fcOneLayerSpec d 16

/-- Ablation surrogate architecture `FC(32)`: single hidden layer of `32` ReLU neurons. -/
def fc32Spec (d : ℕ) : TauCeti.Neuromanifold.MLPSpec ℝ 2 :=
  fcOneLayerSpec d 32

/-- Deeper ablation surrogate architecture `FC(16,16)`: two hidden layers of `16` ReLU neurons. -/
def fc16x16Spec (d : ℕ) : TauCeti.Neuromanifold.MLPSpec ℝ 3 :=
  fcTwoLayerSpec d 16 16

lemma linearSpec_def (d : ℕ) :
    linearSpec d = ⟨fun i ↦ if i = 0 then d else 1, fun _ ↦ Real.relu⟩ := rfl

lemma fcOneLayerSpec_def (d width₁ : ℕ) :
    fcOneLayerSpec d width₁ =
      ⟨fun i ↦ if i = 0 then d else if i = 1 then width₁ else 1, fun _ ↦ Real.relu⟩ := rfl

lemma fcTwoLayerSpec_def (d width₁ width₂ : ℕ) :
    fcTwoLayerSpec d width₁ width₂ =
      ⟨fun i ↦ if i = 0 then d else if i = 1 then width₁ else if i = 2 then width₂ else 1,
        fun _ ↦ Real.relu⟩ := rfl

lemma fc16Spec_def (d : ℕ) : fc16Spec d = fcOneLayerSpec d 16 := rfl
lemma fc32Spec_def (d : ℕ) : fc32Spec d = fcOneLayerSpec d 32 := rfl
lemma fc16x16Spec_def (d : ℕ) : fc16x16Spec d = fcTwoLayerSpec d 16 16 := rfl

@[simp] lemma linearSpec_width_zero (d : ℕ) : (linearSpec d).width 0 = d := rfl
@[simp] lemma linearSpec_width_last (d : ℕ) : (linearSpec d).width (Fin.last 1) = 1 := rfl
@[simp] lemma linearSpec_activation (d : ℕ) (l : Fin 0) :
    (linearSpec d).activation l = Real.relu := rfl

/-- Realization of `linearSpec d` agrees with the single affine map `(θ 0).1 *ᵥ x + (θ 0).2`. -/
theorem linearSpec_realize (d : ℕ) (θ : (linearSpec d).Parameters) (x : Fin d → ℝ) :
    (linearSpec d).realize θ x = (θ 0).1 *ᵥ x + (θ 0).2 :=
  (linearSpec d).realize_depth_one θ x

@[simp] lemma fcOneLayerSpec_width_zero (d width₁ : ℕ) :
    (fcOneLayerSpec d width₁).width 0 = d := rfl
@[simp] lemma fcOneLayerSpec_width_one (d width₁ : ℕ) :
    (fcOneLayerSpec d width₁).width 1 = width₁ := rfl
@[simp] lemma fcOneLayerSpec_width_last (d width₁ : ℕ) :
    (fcOneLayerSpec d width₁).width (Fin.last 2) = 1 := rfl
@[simp] lemma fcOneLayerSpec_activation (d width₁ : ℕ) (l : Fin 1) :
    (fcOneLayerSpec d width₁).activation l = Real.relu := rfl

@[simp] lemma fcTwoLayerSpec_width_zero (d width₁ width₂ : ℕ) :
    (fcTwoLayerSpec d width₁ width₂).width 0 = d := rfl
@[simp] lemma fcTwoLayerSpec_width_one (d width₁ width₂ : ℕ) :
    (fcTwoLayerSpec d width₁ width₂).width 1 = width₁ := rfl
@[simp] lemma fcTwoLayerSpec_width_two (d width₁ width₂ : ℕ) :
    (fcTwoLayerSpec d width₁ width₂).width 2 = width₂ := rfl
@[simp] lemma fcTwoLayerSpec_width_last (d width₁ width₂ : ℕ) :
    (fcTwoLayerSpec d width₁ width₂).width (Fin.last 3) = 1 := rfl
@[simp] lemma fcTwoLayerSpec_activation (d width₁ width₂ : ℕ) (l : Fin 2) :
    (fcTwoLayerSpec d width₁ width₂).activation l = Real.relu := rfl

@[simp] lemma fc16Spec_width_zero (d : ℕ) : (fc16Spec d).width 0 = d := rfl
@[simp] lemma fc16Spec_width_one (d : ℕ) : (fc16Spec d).width 1 = 16 := rfl
@[simp] lemma fc16Spec_width_last (d : ℕ) : (fc16Spec d).width (Fin.last 2) = 1 := rfl
@[simp] lemma fc16Spec_activation (d : ℕ) (l : Fin 1) :
    (fc16Spec d).activation l = Real.relu := rfl

@[simp] lemma fc32Spec_width_zero (d : ℕ) : (fc32Spec d).width 0 = d := rfl
@[simp] lemma fc32Spec_width_one (d : ℕ) : (fc32Spec d).width 1 = 32 := rfl
@[simp] lemma fc32Spec_width_last (d : ℕ) : (fc32Spec d).width (Fin.last 2) = 1 := rfl
@[simp] lemma fc32Spec_activation (d : ℕ) (l : Fin 1) :
    (fc32Spec d).activation l = Real.relu := rfl

@[simp] lemma fc16x16Spec_width_zero (d : ℕ) : (fc16x16Spec d).width 0 = d := rfl
@[simp] lemma fc16x16Spec_width_one (d : ℕ) : (fc16x16Spec d).width 1 = 16 := rfl
@[simp] lemma fc16x16Spec_width_two (d : ℕ) : (fc16x16Spec d).width 2 = 16 := rfl
@[simp] lemma fc16x16Spec_width_last (d : ℕ) : (fc16x16Spec d).width (Fin.last 3) = 1 := rfl
@[simp] lemma fc16x16Spec_activation (d : ℕ) (l : Fin 2) :
    (fc16x16Spec d).activation l = Real.relu := rfl

end SurrogateArchitectures

/-! ### 4. Constrained Ising + `FC(16)` Joint Witness (Section 4.3 + Appendix E.3.2 Table 2) -/

section IsingFc16Bridge

/-- Shared nonzero parameter template for `fc16Spec d`: each hidden neuron `r` reads coordinate
`target r` with weight `1` and bias `bias0`, and the output sums all 16 ReLU activations. -/
noncomputable def fc16UnitParams {d : ℕ} (target : Fin 16 → Fin d) (bias0 : ℝ) :
    (fc16Spec d).Parameters :=
  Fin.cases
    (Matrix.of fun (r : Fin ((fc16Spec d).width 1)) (c : Fin ((fc16Spec d).width 0)) ↦
      if c.1 = (target ⟨r.1, Nat.lt_of_lt_of_eq r.2 (fc16Spec_width_one d)⟩).1
      then (1 : ℝ) else 0,
      fun _ ↦ bias0)
    (fun _ ↦ (Matrix.of fun _ _ ↦ (1 : ℝ), fun _ ↦ (0 : ℝ)))

private theorem fc16UnitParams_ne_zero {d : ℕ} (target : Fin 16 → Fin d)
    (bias0 : ℝ) : fc16UnitParams target bias0 ≠ 0 := by
  intro h0
  let r0 : Fin ((fc16Spec d).width 1) :=
    ⟨0, Nat.lt_of_lt_of_eq (by decide) (fc16Spec_width_one d).symm⟩
  let c0 : Fin ((fc16Spec d).width 0) :=
    ⟨(target 0).1, Nat.lt_of_lt_of_eq (target 0).2 (fc16Spec_width_zero d).symm⟩
  have heq : (fc16UnitParams target bias0 0).1 r0 c0 = 0 := by
    have := congrFun (congrArg Prod.fst (congrFun h0 0)) r0
    exact congrFun this c0
  change (if c0.1 = (target ⟨r0.1, Nat.lt_of_lt_of_eq r0.2 (fc16Spec_width_one d)⟩).1
    then (1 : ℝ) else 0) = 0 at heq
  simp [r0, c0] at heq

private theorem fc16UnitParams_realize_eq {d : ℕ} (target : Fin 16 → Fin d) (bias0 : ℝ)
    (x : Fin d → ℝ) :
    ((fc16Spec d).realize (fc16UnitParams target bias0)
      (castVec (fc16Spec_width_zero d) x))
        ⟨0, Nat.lt_of_lt_of_eq Nat.zero_lt_one (fc16Spec_width_last d).symm⟩ =
      ∑ r : Fin 16, Real.relu (x (target r) + bias0) := by
  let θ := fc16UnitParams target bias0
  let i0 : Fin ((fc16Spec d).width (Fin.last 2)) :=
    ⟨0, Nat.lt_of_lt_of_eq Nat.zero_lt_one (fc16Spec_width_last d).symm⟩
  have hpref : ∀ r : Fin ((fc16Spec d).width 1),
      (fc16Spec d).evalPrefix θ (castVec (fc16Spec_width_zero d) x) (Fin.last 1).castSucc r =
      Real.relu (((θ 0).1 *ᵥ castVec (fc16Spec_width_zero d) x + (θ 0).2) r) := by
    intro r
    change (fc16Spec d).evalPrefix θ (castVec (fc16Spec_width_zero d) x) (0 : Fin 2).succ r = _
    have hz : (fc16Spec d).evalPrefix θ (castVec (fc16Spec_width_zero d) x) (0 : Fin 2).castSucc =
        castVec (fc16Spec_width_zero d) x := (fc16Spec d).evalPrefix_zero θ _
    rw [(fc16Spec d).evalPrefix_succ, (fc16Spec d).layerActivation_of_lt 0 (by decide),
      fc16Spec_activation, hz]
    rfl
  rw [(fc16Spec d).realize_succ]
  change ((θ 1).1 *ᵥ (fc16Spec d).evalPrefix θ (castVec (fc16Spec_width_zero d) x)
    (Fin.last 1).castSucc + (θ 1).2) i0 = _
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
  have hb0 : (θ 1).2 i0 = 0 := rfl
  rw [hb0, add_zero]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have h1 : (θ 1).1 i0 r = 1 := rfl
  rw [h1, one_mul, hpref r]
  let c0 : Fin ((fc16Spec d).width 0) :=
    ⟨(target r).1, Nat.lt_of_lt_of_eq (target r).2 (fc16Spec_width_zero d).symm⟩
  have hdot : ((θ 0).1 *ᵥ castVec (fc16Spec_width_zero d) x + (θ 0).2) r =
      x (target r) + bias0 := by
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, θ, fc16UnitParams, Fin.cases_zero,
      Matrix.of_apply]
    congr 1
    refine (Finset.sum_eq_single c0 ?_ ?_).trans ?_
    · intro c _ hne
      have hne' : c.1 ≠ (target ⟨r.1, Nat.lt_of_lt_of_eq r.2 (fc16Spec_width_one d)⟩).1 :=
        fun h ↦ hne (Fin.ext h)
      simp [hne']
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · have hceq : c0.1 = (target ⟨r.1, Nat.lt_of_lt_of_eq r.2 (fc16Spec_width_one d)⟩).1 := rfl
      have hcast : c0.cast (fc16Spec_width_zero d) = target r := Fin.ext rfl
      simp only [hceq, ↓reduceIte, one_mul, castVec_apply, hcast]
  rw [hdot]

private theorem fc16UnitParams_realize_pos {d : ℕ} (target : Fin 16 → Fin d) (bias0 : ℝ)
    {x : Fin d → ℝ} (hx : 0 < x (target 0) + bias0) :
    0 < ((fc16Spec d).realize (fc16UnitParams target bias0)
      (castVec (fc16Spec_width_zero d) x))
        ⟨0, Nat.lt_of_lt_of_eq Nat.zero_lt_one (fc16Spec_width_last d).symm⟩ := by
  rw [fc16UnitParams_realize_eq]
  have h0pos : 0 < Real.relu (x (target 0) + bias0) := by rwa [Real.relu_of_nonneg hx.le]
  have hle : Real.relu (x (target 0) + bias0) ≤ ∑ r : Fin 16, Real.relu (x (target r) + bias0) :=
    Finset.single_le_sum (fun r _ ↦ Real.relu_nonneg (x (target r) + bias0))
      (Finset.mem_univ (0 : Fin 16))
  exact lt_of_lt_of_le h0pos hle

/-- Canonical flattening equivalence `(Σ _ : Fin 4, Fin 2) ≃ Fin 8`. -/
def fin4x2EquivFin8 : (Σ _ : Fin 4, Fin 2) ≃ Fin 8 where
  toFun p := ⟨2 * p.1.1 + p.2.1, by omega⟩
  invFun j := ⟨⟨j.1 / 2, by omega⟩, ⟨j.1 % 2, by omega⟩⟩
  left_inv p := by rcases p with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl
  right_inv j := by fin_cases j <;> rfl

/-- Explicit nonzero parameters for `fc16Spec 8` used in the constrained Ising witness. -/
noncomputable def isingFc16Theta : (fc16Spec 8).Parameters :=
  fc16UnitParams
    (fun r ↦ fin4x2EquivFin8 ⟨⟨r.1 % 4, Nat.mod_lt r.1 (by decide)⟩, 1⟩) (-1 / 2)

/-- Joint fine-balanced Ising + `FC(16)` non-vacuity witness: on `Fin 4 → Fin 2` with
fine-balance subsets `S 0 = {0, 1}`, `S 1 = {2, 3}`, excluded point `X = {fun _ ↦ 0}`,
`fc16Spec 8` with nonzero parameters `isingFc16Theta`, and `propPreBounds`, the `NN+MILP` feasible
set is nonempty, `IsExactMilpFormulation` holds, and `exists_nnMilp_opt_of_nonempty_unitBox`
produces an optimal unsampled fine-balanced point `xStar ∈ ΩBal \ X` with strictly positive
surrogate value. -/
theorem isingFineBalFc16_nnMilp_witness :
    let S : Fin 2 → Finset (Fin 4) := fun r ↦ if r = 0 then {0, 1} else {2, 3}
    let ΩBal : Set (Fin 4 → Fin 2) :=
      {x | IsFineBalanced (k := 1) S (fun i ↦ oneHotEncode x ⟨i, 1⟩)}
    let X : Finset (Fin 4 → Fin 2) := {fun _ ↦ 0}
    let A := fc16Spec 8
    let hin := fc16Spec_width_zero 8
    let hout := fc16Spec_width_last 8
    let M₀ := fun l j ↦ (propPreBounds A isingFc16Theta 0 1 l).2 j
    let M₁ := fun l j ↦ -(propPreBounds A isingFc16Theta 0 1 l).1 j
    isingFc16Theta ≠ 0 ∧
      (nnMilpFeasibleSet fin4x2EquivFin8 ΩBal X A hin isingFc16Theta M₀ M₁).Nonempty ∧
      IsExactMilpFormulation (ΩBal \ (X : Set (Fin 4 → Fin 2)))
        (surrogateEval fin4x2EquivFin8 A hin hout isingFc16Theta)
        (nnMilpFeasibleSet fin4x2EquivFin8 ΩBal X A hin isingFc16Theta M₀ M₁)
        (flatOneHot fin4x2EquivFin8) (fun p ↦ nnMilpObj hout p.2.2.2) ∧
      ∃ (xStar : Fin 4 → Fin 2) (zStar : Fin 8 → ℝ)
        (hStar : (i : Fin 2) → Fin (A.width i.castSucc) → ℝ)
        (αStar : (l : Fin 1) → Fin (A.width l.castSucc.succ) → ℝ)
        (yStar : Fin (A.width (Fin.last 2)) → ℝ),
        flatOneHot fin4x2EquivFin8 xStar = zStar ∧
        IsNnMilpFeasible fin4x2EquivFin8 ΩBal X A hin isingFc16Theta M₀ M₁
          zStar hStar αStar yStar ∧
        IsMaxOn (fun p ↦ nnMilpObj hout p.2.2.2)
          (nnMilpFeasibleSet fin4x2EquivFin8 ΩBal X A hin isingFc16Theta M₀ M₁)
          (zStar, hStar, αStar, yStar) ∧
        xStar ∈ ΩBal \ (X : Set (Fin 4 → Fin 2)) ∧
        IsAcquisitionOpt ΩBal X
          (surrogateEval fin4x2EquivFin8 A hin hout isingFc16Theta) xStar ∧
        0 < surrogateEval fin4x2EquivFin8 A hin hout isingFc16Theta xStar := by
  dsimp only
  let S : Fin 2 → Finset (Fin 4) := fun r ↦ if r = 0 then {0, 1} else {2, 3}
  let ΩBal : Set (Fin 4 → Fin 2) :=
    {x | IsFineBalanced (k := 1) S (fun i ↦ oneHotEncode x ⟨i, 1⟩)}
  let X : Finset (Fin 4 → Fin 2) := {fun _ ↦ 0}
  let A := fc16Spec 8
  let hin := fc16Spec_width_zero 8
  let hout := fc16Spec_width_last 8
  let M₀ := fun l j ↦ (propPreBounds A isingFc16Theta 0 1 l).2 j
  let M₁ := fun l j ↦ -(propPreBounds A isingFc16Theta 0 1 l).1 j
  let x₁ : Fin 4 → Fin 2 := fun i ↦ if i = 0 ∨ i = 2 then 1 else 0
  have hx1Bal : x₁ ∈ ΩBal := by
    rw [Set.mem_ofPred_eq, isFineBalanced_iff]
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · simp only [oneHotEncode_apply]
      exact isBinary_ite _
    · obtain rfl : j = 0 := Subsingleton.elim j 0
      have h0 : (⟨2 * (0 : Fin 1).1, by omega⟩ : Fin 2) = 0 := rfl
      have h1 : (⟨2 * (0 : Fin 1).1 + 1, by omega⟩ : Fin 2) = 1 := rfl
      have hS0 : S 0 = {0, 1} := rfl
      have hS1 : S 1 = {2, 3} := rfl
      rw [h0, h1, hS0, hS1, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
      simp [oneHotEncode_apply, x₁]
  have hx1NotX : x₁ ∉ X := by
    simp only [X, Finset.mem_singleton]
    intro hEq
    have h0 := congrFun hEq 0
    simp [x₁] at h0
  have hNe : (ΩBal \ (X : Set (Fin 4 → Fin 2))).Nonempty := ⟨x₁, hx1Bal, hx1NotX⟩
  have hExact := isExactMilpFormulation_nnMilp_unitBox fin4x2EquivFin8 ΩBal X A hin hout
    isingFc16Theta (fc16Spec_activation 8)
  obtain ⟨xStar, zStar, hStar, αStar, yStar, hDec, hFeas, hMax, hAcq, _⟩ :=
    exists_nnMilp_opt_of_nonempty_unitBox fin4x2EquivFin8 hNe A hin hout isingFc16Theta
      (fc16Spec_activation 8)
  have hFeasNe : (nnMilpFeasibleSet fin4x2EquivFin8 ΩBal X A hin isingFc16Theta M₀ M₁).Nonempty :=
    ⟨(zStar, hStar, αStar, yStar), mem_nnMilpFeasibleSet_iff.mpr hFeas⟩
  have hPos : 0 < surrogateEval fin4x2EquivFin8 A hin hout isingFc16Theta xStar := by
    have h1pos : 0 < surrogateEval fin4x2EquivFin8 A hin hout isingFc16Theta x₁ := by
      rw [surrogateEval_apply]
      change 0 < ((fc16Spec 8).realize (fc16UnitParams _ (-1 / 2))
        (castVec (fc16Spec_width_zero 8) (flatOneHot fin4x2EquivFin8 x₁))) _
      refine fc16UnitParams_realize_pos _ (-1 / 2) ?_
      simp [flatOneHot_apply, oneHotEncode_apply, x₁]; norm_num
    exact lt_of_lt_of_le h1pos (hAcq.2.2 x₁ hx1Bal hx1NotX)
  exact ⟨fc16UnitParams_ne_zero _ _, hFeasNe, hExact, xStar, zStar, hStar, αStar,
    yStar, hDec, hFeas, hMax, ⟨hAcq.1, hAcq.2.1⟩, hAcq, hPos⟩

private lemma const_mem_isingOmegaBal (c : Fin 2) :
    (fun _ : Fin 4 ↦ c) ∈
      {x : Fin 4 → Fin 2 | IsFineBalanced (k := 1)
        (fun r ↦ if r = 0 then {0, 1} else {2, 3}) (fun i ↦ oneHotEncode x ⟨i, 1⟩)} := by
  rw [Set.mem_ofPred_eq, isFineBalanced_iff]
  refine ⟨fun _ ↦ isBinary_ite _, fun j ↦ ?_⟩
  obtain rfl : j = 0 := Subsingleton.elim j 0
  have h0 : (⟨2 * (0 : Fin 1).1, by omega⟩ : Fin 2) = 0 := rfl
  have h1 : (⟨2 * (0 : Fin 1).1 + 1, by omega⟩ : Fin 2) = 1 := rfl
  rw [h0, h1]
  simp [Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1),
    Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)]

/-- Concrete finite-domain non-vacuity witness for `nnMilp_outer_loop_noRepeat`: on the
`Fin 4 → Fin 2` fine-balanced domain `ΩBal` with `fc16Spec 8` (`isingFc16Theta`), starting from
`n = 1` initial point `xSeq 0 = (fun _ ↦ 0)` and running to budget `N = 2` (`1 ≤ t < 2`) with
`xSeq 1 = (fun _ ↦ 1)`, all hypotheses (`hInitMem`, `hInitInj`, and `hSol`) hold and
`nnMilp_outer_loop_noRepeat` yields feasibility, non-repetition, `(sampledSet xSeq 2).card = 2`,
and the optimal-reward upper bound for the Ising objective `f`. -/
theorem nnMilp_outer_loop_noRepeat_witness :
    let S : Fin 2 → Finset (Fin 4) := fun r ↦ if r = 0 then {0, 1} else {2, 3}
    let ΩBal : Set (Fin 4 → Fin 2) :=
      {x | IsFineBalanced (k := 1) S (fun i ↦ oneHotEncode x ⟨i, 1⟩)}
    let xSeq : ℕ → Fin 4 → Fin 2 := fun t ↦ if t = 0 then (fun _ ↦ 0) else (fun _ ↦ 1)
    let f : (Fin 4 → Fin 2) → ℝ := fun x ↦
      isingObj (fun _ _ a b ↦ if a && b then 1 else 0) (fun i ↦ decide (x i = 1))
    let k : ℕ → ℕ := fun _ ↦ 1
    let A : (t : ℕ) → TauCeti.Neuromanifold.MLPSpec ℝ (k t + 1) := fun _ ↦ fc16Spec 8
    let hin : ∀ t, (A t).width 0 = 8 := fun _ ↦ fc16Spec_width_zero 8
    let hout : ∀ t, (A t).width (Fin.last (k t + 1)) = 1 := fun _ ↦ fc16Spec_width_last 8
    let θ : ∀ t, (A t).Parameters := fun _ ↦ isingFc16Theta
    (∀ j < 1, xSeq j ∈ ΩBal) ∧
      Set.InjOn xSeq (Finset.range 1) ∧
      (∀ t, 1 ≤ t → t < 2 → ∃ (z : Fin 8 → ℝ)
        (h : (i : Fin (k t + 1)) → Fin ((A t).width i.castSucc) → ℝ)
        (αv : (l : Fin (k t)) → Fin ((A t).width l.castSucc.succ) → ℝ)
        (y : Fin ((A t).width (Fin.last (k t + 1))) → ℝ),
        flatOneHot fin4x2EquivFin8 (xSeq t) = z ∧
        IsNnMilpFeasible fin4x2EquivFin8 ΩBal (sampledSet xSeq t) (A t) (hin t) (θ t)
          (fun l j ↦ (propPreBounds (A t) (θ t) 0 1 l).2 j)
          (fun l j ↦ -(propPreBounds (A t) (θ t) 0 1 l).1 j) z h αv y ∧
        IsMaxOn (fun p ↦ nnMilpObj (hout t) p.2.2.2)
          (nnMilpFeasibleSet fin4x2EquivFin8 ΩBal (sampledSet xSeq t) (A t) (hin t) (θ t)
            (fun l j ↦ (propPreBounds (A t) (θ t) 0 1 l).2 j)
            (fun l j ↦ -(propPreBounds (A t) (θ t) 0 1 l).1 j))
          (z, h, αv, y)) ∧
      (∀ t < 2, xSeq t ∈ ΩBal) ∧
      Set.InjOn xSeq (Finset.range 2) ∧
      (sampledSet xSeq 2).card = 2 ∧
      (∀ (hN : 0 < 2) {xStar}, IsBlackBoxOpt ΩBal f xStar →
        bestObservedReward xSeq f 2 hN ≤ f xStar) ∧
      IsBlackBoxOpt ΩBal f (fun _ ↦ 1) := by
  dsimp only
  let S : Fin 2 → Finset (Fin 4) := fun r ↦ if r = 0 then {0, 1} else {2, 3}
  let ΩBal : Set (Fin 4 → Fin 2) :=
    {x | IsFineBalanced (k := 1) S (fun i ↦ oneHotEncode x ⟨i, 1⟩)}
  let xSeq : ℕ → Fin 4 → Fin 2 := fun t ↦ if t = 0 then (fun _ ↦ 0) else (fun _ ↦ 1)
  let f : (Fin 4 → Fin 2) → ℝ := fun x ↦
    isingObj (fun _ _ a b ↦ if a && b then 1 else 0) (fun i ↦ decide (x i = 1))
  let k : ℕ → ℕ := fun _ ↦ 1
  let A : (t : ℕ) → TauCeti.Neuromanifold.MLPSpec ℝ (k t + 1) := fun _ ↦ fc16Spec 8
  let hin : ∀ t, (A t).width 0 = 8 := fun _ ↦ fc16Spec_width_zero 8
  let hout : ∀ t, (A t).width (Fin.last (k t + 1)) = 1 := fun _ ↦ fc16Spec_width_last 8
  let θ : ∀ t, (A t).Parameters := fun _ ↦ isingFc16Theta
  have hInitMem : ∀ j < 1, xSeq j ∈ ΩBal := by
    intro j hj
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    exact const_mem_isingOmegaBal 0
  have hInitInj : Set.InjOn xSeq (Finset.range 1) := by
    intro a ha b hb _
    simp only [Finset.coe_range, Set.mem_Iio, Nat.lt_one_iff] at ha hb
    rw [ha, hb]
  have hSol : ∀ t, 1 ≤ t → t < 2 → ∃ (z : Fin 8 → ℝ)
      (h : (i : Fin (k t + 1)) → Fin ((A t).width i.castSucc) → ℝ)
      (αv : (l : Fin (k t)) → Fin ((A t).width l.castSucc.succ) → ℝ)
      (y : Fin ((A t).width (Fin.last (k t + 1))) → ℝ),
      flatOneHot fin4x2EquivFin8 (xSeq t) = z ∧
      IsNnMilpFeasible fin4x2EquivFin8 ΩBal (sampledSet xSeq t) (A t) (hin t) (θ t)
        (fun l j ↦ (propPreBounds (A t) (θ t) 0 1 l).2 j)
        (fun l j ↦ -(propPreBounds (A t) (θ t) 0 1 l).1 j) z h αv y ∧
      IsMaxOn (fun p ↦ nnMilpObj (hout t) p.2.2.2)
        (nnMilpFeasibleSet fin4x2EquivFin8 ΩBal (sampledSet xSeq t) (A t) (hin t) (θ t)
          (fun l j ↦ (propPreBounds (A t) (θ t) 0 1 l).2 j)
          (fun l j ↦ -(propPreBounds (A t) (θ t) 0 1 l).1 j))
        (z, h, αv, y) := by
    intro t ht1 ht2
    obtain rfl : t = 1 := by omega
    let x₁ : Fin 4 → Fin 2 := fun _ ↦ 1
    have hx1Bal : x₁ ∈ ΩBal := const_mem_isingOmegaBal 1
    have hx1NotSampled : x₁ ∉ sampledSet xSeq 1 := by
      rw [mem_sampledSet_iff]
      rintro ⟨j, hj, hEq⟩
      obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
      have h0 := congrFun hEq 0
      simp [xSeq, x₁] at h0
    have hExact := isExactMilpFormulation_nnMilp_unitBox fin4x2EquivFin8 ΩBal
      (sampledSet xSeq 1) (A 1) (hin 1) (hout 1) (θ 1) (fun l ↦ fc16Spec_activation 8 l)
    have hx1Diff : x₁ ∈ ΩBal \ (sampledSet xSeq 1 : Set (Fin 4 → Fin 2)) :=
      ⟨hx1Bal, hx1NotSampled⟩
    obtain ⟨⟨h, αv, y⟩, hMem⟩ := ((isExactMilpFormulation_iff.mp hExact).2.1 x₁).mp hx1Diff
    have hFeas : IsNnMilpFeasible fin4x2EquivFin8 ΩBal (sampledSet xSeq 1) (A 1) (hin 1) (θ 1)
        (fun l j ↦ (propPreBounds (A 1) (θ 1) 0 1 l).2 j)
        (fun l j ↦ -(propPreBounds (A 1) (θ 1) 0 1 l).1 j)
        (flatOneHot fin4x2EquivFin8 x₁) h αv y :=
      mem_nnMilpFeasibleSet_iff.mp hMem
    have hMax : IsMaxOn (fun p ↦ nnMilpObj (hout 1) p.2.2.2)
        (nnMilpFeasibleSet fin4x2EquivFin8 ΩBal (sampledSet xSeq 1) (A 1) (hin 1) (θ 1)
          (fun l j ↦ (propPreBounds (A 1) (θ 1) 0 1 l).2 j)
          (fun l j ↦ -(propPreBounds (A 1) (θ 1) 0 1 l).1 j))
        (flatOneHot fin4x2EquivFin8 x₁, h, αv, y) := by
      intro p hp
      obtain ⟨x, ⟨-, -, hxObj⟩, -⟩ := hExact.existsUnique_decode hp
      have hx1Obj : surrogateEval fin4x2EquivFin8 (A 1) (hin 1) (hout 1) (θ 1) x₁ =
          nnMilpObj (hout 1) y :=
        ((isExactMilpFormulation_iff.mp hExact).2.2.2 x₁ (h, αv, y) hMem).symm
      have hLe : surrogateEval fin4x2EquivFin8 (A 1) (hin 1) (hout 1) (θ 1) x ≤
          surrogateEval fin4x2EquivFin8 (A 1) (hin 1) (hout 1) (θ 1) x₁ := by
        rw [surrogateEval_apply, surrogateEval_apply]
        change ((fc16Spec 8).realize (fc16UnitParams _ (-1 / 2))
          (castVec (fc16Spec_width_zero 8) (flatOneHot fin4x2EquivFin8 x))) _ ≤
          ((fc16Spec 8).realize (fc16UnitParams _ (-1 / 2))
            (castVec (fc16Spec_width_zero 8) (flatOneHot fin4x2EquivFin8 x₁))) _
        rw [fc16UnitParams_realize_eq, fc16UnitParams_realize_eq]
        refine Finset.sum_le_sum fun r _ ↦ Real.relu_mono (add_le_add ?_ le_rfl)
        have hle1 := (isUnitIntervalVec_flatOneHot fin4x2EquivFin8 x
          (fin4x2EquivFin8 ⟨⟨r.1 % 4, Nat.mod_lt r.1 (by decide)⟩, 1⟩)).2
        simpa [flatOneHot_apply, oneHotEncode_apply, x₁] using hle1
      exact hxObj.symm.trans_le (hLe.trans hx1Obj.le)
    exact ⟨flatOneHot fin4x2EquivFin8 x₁, h, αv, y, rfl, hFeas, hMax⟩
  have hOuter := nnMilp_outer_loop_noRepeat fin4x2EquivFin8 (Ω := ΩBal) (xSeq := xSeq) f
    hInitMem hInitInj k A hin hout θ (fun t ↦ fc16Spec_activation 8) (by decide : 1 ≤ 2) hSol
  have hOpt : IsBlackBoxOpt ΩBal f (fun _ ↦ 1) := by
    refine ⟨const_mem_isingOmegaBal 1, fun x _ ↦ ?_⟩
    simp only [f, isingObj_apply]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte, decide_true, Bool.and_self]
      split_ifs <;> norm_num
    · simp only [hij, ↓reduceIte, le_refl]
  exact ⟨hInitMem, hInitInj, hSol, hOuter.1, hOuter.2.1, hOuter.2.2.1, hOuter.2.2.2, hOpt⟩

end IsingFc16Bridge

/-! ### 5. NAS-Bench-101 (`V = 7, M = 9, S = 3`) + `FC(16)` Bridge (Section 6) -/

section NasBenchFc16Bridge

/-- Row-start offset for flattening strict upper-triangular pairs of `Fin 7`. -/
def upperTriStart7 (i : ℕ) : ℕ :=
  if i = 0 then 0 else if i = 1 then 6 else if i = 2 then 11
  else if i = 3 then 15 else if i = 4 then 18 else 20

/-- Packing equivalence between upper-triangular arc indices `{p : Fin 7 × Fin 7 // p.1 < p.2}`
and `Fin 21`. -/
def upperTriFinEquiv7 : {p : Fin 7 × Fin 7 // p.1 < p.2} ≃ Fin 21 where
  toFun p :=
    ⟨upperTriStart7 p.1.1.1 + (p.1.2.1 - p.1.1.1 - 1), by
      have hi := p.1.1.isLt
      have hj := p.1.2.isLt
      have hij : p.1.1.1 < p.1.2.1 := p.2
      dsimp only [upperTriStart7]
      split_ifs <;> omega⟩
  invFun k :=
    let ib : ℕ × ℕ :=
      if k.1 < 6 then (0, 0) else if k.1 < 11 then (1, 6) else if k.1 < 15 then (2, 11)
      else if k.1 < 18 then (3, 15) else if k.1 < 20 then (4, 18) else (5, 20)
    ⟨(⟨ib.1, by dsimp only [ib]; split_ifs <;> omega⟩,
      ⟨ib.1 + 1 + (k.1 - ib.2), by dsimp only [ib]; split_ifs <;> omega⟩),
      by change ib.1 < ib.1 + 1 + (k.1 - ib.2); omega⟩
  left_inv := by
    rintro ⟨⟨i, j⟩, hij⟩
    fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;> rfl
  right_inv k := by
    fin_cases k <;> rfl

/-- Flattening equivalence `(Fin 21 ⊕ (Fin 7 × Fin 3) ⊕ Fin 7) ≃ Fin 49` for NAS-Bench-101
variables `(m, w, z)` (`V = 7, S = 3`). -/
def nasBenchIndexEquiv : (Fin 21 ⊕ (Fin 7 × Fin 3) ⊕ Fin 7) ≃ Fin 49 where
  toFun
    | Sum.inl a => ⟨a.1, by omega⟩
    | Sum.inr (Sum.inl (i, k)) => ⟨21 + 3 * i.1 + k.1, by omega⟩
    | Sum.inr (Sum.inr i) => ⟨42 + i.1, by omega⟩
  invFun r :=
    if h1 : r.1 < 21 then Sum.inl ⟨r.1, h1⟩
    else if h2 : r.1 < 42 then
      Sum.inr (Sum.inl (⟨(r.1 - 21) / 3, by omega⟩, ⟨(r.1 - 21) % 3, by omega⟩))
    else Sum.inr (Sum.inr ⟨r.1 - 42, by omega⟩)
  left_inv := by
    rintro (a | ⟨⟨i, k⟩ | i⟩)
    · simp
    · simp only [show ¬ (21 + 3 * i.1 + k.1 < 21) by omega, dite_false,
        show 21 + 3 * i.1 + k.1 < 42 by omega, dite_true]
      congr 2; ext <;> simp <;> omega
    · simp only [show ¬ (42 + i.1 < 21) by omega, show ¬ (42 + i.1 < 42) by omega,
        dite_false]
      congr 2; ext; simp
  right_inv r := by
    ext
    dsimp only
    split_ifs <;> simp <;> omega

/-- Pack NAS-Bench-101 variables `(m, w, z)` into `Fin 21 ⊕ (Fin 7 × Fin 3) ⊕ Fin 7 → ℝ`. -/
def packNasBenchVec (m : Fin 7 → Fin 7 → ℝ) (w : Fin 7 → Fin 3 → ℝ) (z : Fin 7 → ℝ) :
    (Fin 21 ⊕ (Fin 7 × Fin 3) ⊕ Fin 7) → ℝ
  | Sum.inl e => let p := (upperTriFinEquiv7.symm e).1; m p.1 p.2
  | Sum.inr (Sum.inl (i, k)) => w i k
  | Sum.inr (Sum.inr i) => z i

/-- Flat `Fin 49 → ℝ` packing of NAS-Bench-101 variables `(m, w, z)`. -/
def packNasBenchFlat (m : Fin 7 → Fin 7 → ℝ) (w : Fin 7 → Fin 3 → ℝ) (z : Fin 7 → ℝ) :
    Fin 49 → ℝ :=
  packNasBenchVec m w z ∘ nasBenchIndexEquiv.symm

lemma packNasBenchFlat_def (m : Fin 7 → Fin 7 → ℝ) (w : Fin 7 → Fin 3 → ℝ) (z : Fin 7 → ℝ) :
    packNasBenchFlat m w z = packNasBenchVec m w z ∘ nasBenchIndexEquiv.symm := rfl

@[simp, grind =]
lemma packNasBenchFlat_apply (m : Fin 7 → Fin 7 → ℝ) (w : Fin 7 → Fin 3 → ℝ) (z : Fin 7 → ℝ)
    (r : Fin 49) :
    packNasBenchFlat m w z r = packNasBenchVec m w z (nasBenchIndexEquiv.symm r) := rfl

@[simp, grind =]
lemma packNasBenchVec_edge (m : Fin 7 → Fin 7 → ℝ) (w : Fin 7 → Fin 3 → ℝ) (z : Fin 7 → ℝ)
    (i j : Fin 7) (hij : i < j) :
    packNasBenchVec m w z (Sum.inl (upperTriFinEquiv7 ⟨(i, j), hij⟩)) = m i j := by
  simp [packNasBenchVec]

@[simp, grind =]
lemma packNasBenchVec_op (m : Fin 7 → Fin 7 → ℝ) (w : Fin 7 → Fin 3 → ℝ) (z : Fin 7 → ℝ)
    (i : Fin 7) (k : Fin 3) :
    packNasBenchVec m w z (Sum.inr (Sum.inl (i, k))) = w i k := rfl

@[simp, grind =]
lemma packNasBenchVec_null (m : Fin 7 → Fin 7 → ℝ) (w : Fin 7 → Fin 3 → ℝ) (z : Fin 7 → ℝ)
    (i : Fin 7) :
    packNasBenchVec m w z (Sum.inr (Sum.inr i)) = z i := rfl

/-- Any NAS-Bench-101 MILP solution `(m, w, z)` satisfying `SatisfiesNasBenchMilp 7 9 3` packs to a
binary vector in `Fin 21 ⊕ (Fin 7 × Fin 3) ⊕ Fin 7 → ℝ`. -/
theorem isBinaryVec_packNasBenchVec {m : Fin 7 → Fin 7 → ℝ} {w : Fin 7 → Fin 3 → ℝ}
    {z : Fin 7 → ℝ} (hsat : SatisfiesNasBenchMilp 7 9 3 m w z) :
    IsBinaryVec (packNasBenchVec m w z) := by
  rw [satisfiesNasBenchMilp_iff, satisfiesNasBenchCore_iff] at hsat
  rintro (a | ⟨⟨i, k⟩ | i⟩)
  · simpa [packNasBenchVec] using hsat.2.1.1 (upperTriFinEquiv7.symm a).1.1
      (upperTriFinEquiv7.symm a).1.2 (upperTriFinEquiv7.symm a).2
  · exact hsat.2.1.2.1 i k
  · exact hsat.2.1.2.2.1 i

/-- Any NAS-Bench-101 MILP solution `(m, w, z)` packs to a binary vector in `Fin 49 → ℝ`. -/
theorem isBinaryVec_packNasBenchFlat {m : Fin 7 → Fin 7 → ℝ} {w : Fin 7 → Fin 3 → ℝ}
    {z : Fin 7 → ℝ} (hsat : SatisfiesNasBenchMilp 7 9 3 m w z) :
    IsBinaryVec (packNasBenchFlat m w z) :=
  isBinaryVec_comp nasBenchIndexEquiv.symm (isBinaryVec_packNasBenchVec hsat)

/-- Any NAS-Bench-101 MILP solution `(m, w, z)` packs into the unit box `[0, 1]^49`. -/
theorem isUnitIntervalVec_packNasBenchFlat {m : Fin 7 → Fin 7 → ℝ} {w : Fin 7 → Fin 3 → ℝ}
    {z : Fin 7 → ℝ} (hsat : SatisfiesNasBenchMilp 7 9 3 m w z) :
    IsUnitIntervalVec (packNasBenchFlat m w z) :=
  (isBinaryVec_packNasBenchFlat hsat).isUnitIntervalVec

/-- Joint NAS-Bench-101 (`V = 7, M = 9, S = 3`) + `FC(16)` acquisition MILP feasibility predicate:
repaired constraints `(1)–(7')` (`SatisfiesNasBenchMilp`), optional symmetry breaking `(8)`
(`useSymm = true → SatisfiesNasBenchSymmetry`), no-good cuts against `X`, and `IsMlpBigM` for
`fc16Spec 49` with `propPreBounds` on `[0, 1]^49`. -/
def IsNasBenchNnMilpFeasible (useSymm : Bool)
    (X : Finset ((Fin 21 ⊕ (Fin 7 × Fin 3) ⊕ Fin 7) → ℝ))
    (θ : (fc16Spec 49).Parameters)
    (m : Fin 7 → Fin 7 → ℝ) (w : Fin 7 → Fin 3 → ℝ) (z : Fin 7 → ℝ)
    (h : (i : Fin 2) → Fin ((fc16Spec 49).width i.castSucc) → ℝ)
    (αv : (l : Fin 1) → Fin ((fc16Spec 49).width l.castSucc.succ) → ℝ)
    (y : Fin ((fc16Spec 49).width (Fin.last 2)) → ℝ) : Prop :=
  SatisfiesNasBenchMilp 7 9 3 m w z ∧
    (useSymm = true → SatisfiesNasBenchSymmetry 7 z) ∧
    (∀ uBar ∈ X, SatisfiesNoGoodCut 1 (packNasBenchVec m w z) uBar) ∧
    IsMlpBigM (fc16Spec 49) θ
      (fun l j ↦ (propPreBounds (fc16Spec 49) θ 0 1 l).2 j)
      (fun l j ↦ -(propPreBounds (fc16Spec 49) θ 0 1 l).1 j)
      (castVec (fc16Spec_width_zero 49) (packNasBenchFlat m w z)) h αv y

lemma isNasBenchNnMilpFeasible_def (useSymm : Bool)
    (X : Finset ((Fin 21 ⊕ (Fin 7 × Fin 3) ⊕ Fin 7) → ℝ))
    (θ : (fc16Spec 49).Parameters)
    (m : Fin 7 → Fin 7 → ℝ) (w : Fin 7 → Fin 3 → ℝ) (z : Fin 7 → ℝ)
    (h : (i : Fin 2) → Fin ((fc16Spec 49).width i.castSucc) → ℝ)
    (αv : (l : Fin 1) → Fin ((fc16Spec 49).width l.castSucc.succ) → ℝ)
    (y : Fin ((fc16Spec 49).width (Fin.last 2)) → ℝ) :
    IsNasBenchNnMilpFeasible useSymm X θ m w z h αv y =
      (SatisfiesNasBenchMilp 7 9 3 m w z ∧
        (useSymm = true → SatisfiesNasBenchSymmetry 7 z) ∧
        (∀ uBar ∈ X, SatisfiesNoGoodCut 1 (packNasBenchVec m w z) uBar) ∧
        IsMlpBigM (fc16Spec 49) θ
          (fun l j ↦ (propPreBounds (fc16Spec 49) θ 0 1 l).2 j)
          (fun l j ↦ -(propPreBounds (fc16Spec 49) θ 0 1 l).1 j)
          (castVec (fc16Spec_width_zero 49) (packNasBenchFlat m w z)) h αv y) := rfl

@[simp, grind =]
lemma isNasBenchNnMilpFeasible_iff {useSymm : Bool}
    {X : Finset ((Fin 21 ⊕ (Fin 7 × Fin 3) ⊕ Fin 7) → ℝ)}
    {θ : (fc16Spec 49).Parameters}
    {m : Fin 7 → Fin 7 → ℝ} {w : Fin 7 → Fin 3 → ℝ} {z : Fin 7 → ℝ}
    {h : (i : Fin 2) → Fin ((fc16Spec 49).width i.castSucc) → ℝ}
    {αv : (l : Fin 1) → Fin ((fc16Spec 49).width l.castSucc.succ) → ℝ}
    {y : Fin ((fc16Spec 49).width (Fin.last 2)) → ℝ} :
    IsNasBenchNnMilpFeasible useSymm X θ m w z h αv y ↔
      SatisfiesNasBenchMilp 7 9 3 m w z ∧
        (useSymm = true → SatisfiesNasBenchSymmetry 7 z) ∧
        (∀ uBar ∈ X, SatisfiesNoGoodCut 1 (packNasBenchVec m w z) uBar) ∧
        IsMlpBigM (fc16Spec 49) θ
          (fun l j ↦ (propPreBounds (fc16Spec 49) θ 0 1 l).2 j)
          (fun l j ↦ -(propPreBounds (fc16Spec 49) θ 0 1 l).1 j)
          (castVec (fc16Spec_width_zero 49) (packNasBenchFlat m w z)) h αv y := Iff.rfl

/-- Faithfulness of `IsMlpBigM` with `fc16Spec 49` and `propPreBounds` on `[0, 1]^49` over any
valid NAS-Bench-101 MILP solution `(m, w, z)`. -/
theorem isMlpBigM_fc16_nasBench (θ : (fc16Spec 49).Parameters)
    {m : Fin 7 → Fin 7 → ℝ} {w : Fin 7 → Fin 3 → ℝ} {z : Fin 7 → ℝ}
    (hsat : SatisfiesNasBenchMilp 7 9 3 m w z)
    {y : Fin ((fc16Spec 49).width (Fin.last 2)) → ℝ} :
    (∃ h αv, IsMlpBigM (fc16Spec 49) θ
        (fun l j ↦ (propPreBounds (fc16Spec 49) θ 0 1 l).2 j)
        (fun l j ↦ -(propPreBounds (fc16Spec 49) θ 0 1 l).1 j)
        (castVec (fc16Spec_width_zero 49) (packNasBenchFlat m w z)) h αv y) ↔
      y = (fc16Spec 49).realize θ (castVec (fc16Spec_width_zero 49) (packNasBenchFlat m w z)) :=
  exists_isMlpBigM_iff_of_box (fc16Spec_activation 49)
    (isUnitIntervalVec_castVec (fc16Spec_width_zero 49) (isUnitIntervalVec_packNasBenchFlat hsat))

/-- Exact equivalence for the NAS-Bench-101 + `FC(16)` acquisition MILP avoiding previously
queried binary cell vectors `X`: feasibility holds for some `(h, αv)` iff `(m, w, z)` satisfies
`(1)–(7')` (and `(8)` if `useSymm = true`), avoids `X`, and `y` equals the exact neural-network
realization on `packNasBenchFlat m w z`. -/
theorem nasBench_fc16_nnMilp_exact_iff (useSymm : Bool)
    {X : Finset ((Fin 21 ⊕ (Fin 7 × Fin 3) ⊕ Fin 7) → ℝ)}
    (hX : ∀ uBar ∈ X, IsBinaryVec uBar) (θ : (fc16Spec 49).Parameters)
    {m : Fin 7 → Fin 7 → ℝ} {w : Fin 7 → Fin 3 → ℝ} {z : Fin 7 → ℝ}
    {y : Fin ((fc16Spec 49).width (Fin.last 2)) → ℝ} :
    (∃ h αv, IsNasBenchNnMilpFeasible useSymm X θ m w z h αv y) ↔
      SatisfiesNasBenchMilp 7 9 3 m w z ∧
        (useSymm = true → SatisfiesNasBenchSymmetry 7 z) ∧
        packNasBenchVec m w z ∉ X ∧
        y = (fc16Spec 49).realize θ
          (castVec (fc16Spec_width_zero 49) (packNasBenchFlat m w z)) := by
  constructor
  · rintro ⟨h, αv, hfeas⟩
    rw [isNasBenchNnMilpFeasible_iff] at hfeas
    rcases hfeas with ⟨hsat, hsym, hcuts, hmlp⟩
    refine ⟨hsat, hsym, ?_, eq_realize_of_isMlpBigM (fc16Spec_activation 49) hmlp⟩
    exact (forall_satisfiesNoGoodCut_one_iff_notMem (isBinaryVec_packNasBenchVec hsat) X hX).mp
      hcuts
  · rintro ⟨hsat, hsym, hnot, rfl⟩
    obtain ⟨h, αv, hmlp⟩ := (isMlpBigM_fc16_nasBench θ hsat).mpr rfl
    have hcuts := (forall_satisfiesNoGoodCut_one_iff_notMem
      (isBinaryVec_packNasBenchVec hsat) X hX).mpr hnot
    exact ⟨h, αv, isNasBenchNnMilpFeasible_iff.mpr ⟨hsat, hsym, hcuts, hmlp⟩⟩

/-- Cell-level bridge for NAS-Bench-101 (`V = 7, M = 9, S = 3`) + `FC(16)`: every valid cell
`C : NasCell 7 9 3` admits a symmetry-broken MILP representation `(m, w, z)` whose decoded
`toNasCell` is isomorphic (`NasCellIso`) to `C` and for which `IsMlpBigM` faithfully evaluates
`(fc16Spec 49).realize θ (packNasBenchFlat m w z)`. -/
theorem nasBench_fc16_cell_bridge (C : NasCell 7 9 3) (θ : (fc16Spec 49).Parameters) :
    ∃ (m : Fin 7 → Fin 7 → ℝ) (w : Fin 7 → Fin 3 → ℝ) (z : Fin 7 → ℝ)
      (hsat : SatisfiesNasBenchMilp 7 9 3 m w z)
      (h : (i : Fin 2) → Fin ((fc16Spec 49).width i.castSucc) → ℝ)
      (αv : (l : Fin 1) → Fin ((fc16Spec 49).width l.castSucc.succ) → ℝ),
      SatisfiesNasBenchSymmetry 7 z ∧
      Nonempty (NasCellIso (toNasCell m w z hsat) C) ∧
      IsMlpBigM (fc16Spec 49) θ
        (fun l j ↦ (propPreBounds (fc16Spec 49) θ 0 1 l).2 j)
        (fun l j ↦ -(propPreBounds (fc16Spec 49) θ 0 1 l).1 j)
        (castVec (fc16Spec_width_zero 49) (packNasBenchFlat m w z)) h αv
        ((fc16Spec 49).realize θ (castVec (fc16Spec_width_zero 49) (packNasBenchFlat m w z))) := by
  obtain ⟨m, w, z, hsat, hsym, hiso⟩ := exists_satisfiesNasBenchMilp_symmetry_nasCellIso C
  obtain ⟨h, αv, hmlp⟩ := (isMlpBigM_fc16_nasBench θ hsat).mpr rfl
  exact ⟨m, w, z, hsat, h, αv, hsym, hiso, hmlp⟩

/-- Explicit nonzero parameters for `fc16Spec 49` responding positively to the packed upper-
triangular NAS-Bench-101 adjacency entries. -/
noncomputable def nasBenchFc16Theta : (fc16Spec 49).Parameters :=
  fc16UnitParams (fun r ↦ nasBenchIndexEquiv (Sum.inl ⟨r.1, Nat.lt_trans r.2 (by decide)⟩)) 0

/-- Concrete NAS-Bench-101 + `FC(16)` instantiation on `witnessNasCell` (`witnessM`,
`witnessW`, `witnessZ`) avoiding a previously queried binary cell vector `X`:
`IsNasBenchNnMilpFeasible` is witnessed with `propPreBounds`, nonzero output `nnMilpObj`, and cell
isomorphism to `witnessNasCell`. -/
theorem witnessNasCell_fc16_nnMilp_witness :
    let directM : Fin 7 → Fin 7 → ℝ := fun i j ↦ if i = 0 ∧ j = 6 then 1 else 0
    let directW : Fin 7 → Fin 3 → ℝ := fun _ _ ↦ 0
    let directZ : Fin 7 → ℝ := fun i ↦ if 0 < i.1 ∧ i.1 < 6 then 1 else 0
    let X : Finset ((Fin 21 ⊕ (Fin 7 × Fin 3) ⊕ Fin 7) → ℝ) :=
      {packNasBenchVec directM directW directZ}
    (∀ uBar ∈ X, IsBinaryVec uBar) ∧
      ∃ (h : (i : Fin 2) → Fin ((fc16Spec 49).width i.castSucc) → ℝ)
        (αv : (l : Fin 1) → Fin ((fc16Spec 49).width l.castSucc.succ) → ℝ)
        (y : Fin ((fc16Spec 49).width (Fin.last 2)) → ℝ),
        IsNasBenchNnMilpFeasible true X nasBenchFc16Theta witnessM witnessW witnessZ h αv y ∧
        nnMilpObj (fc16Spec_width_last 49) y ≠ 0 ∧
        Nonempty (NasCellIso
          (toNasCell witnessM witnessW witnessZ witness_satisfiesNasBenchMilp_and_symmetry.1)
          witnessNasCell) := by
  dsimp only
  let directM : Fin 7 → Fin 7 → ℝ := fun i j ↦ if i = 0 ∧ j = 6 then 1 else 0
  let directW : Fin 7 → Fin 3 → ℝ := fun _ _ ↦ 0
  let directZ : Fin 7 → ℝ := fun i ↦ if 0 < i.1 ∧ i.1 < 6 then 1 else 0
  let X : Finset ((Fin 21 ⊕ (Fin 7 × Fin 3) ⊕ Fin 7) → ℝ) :=
    {packNasBenchVec directM directW directZ}
  have hXbin : ∀ uBar ∈ X, IsBinaryVec uBar := by
    intro uBar hu
    rw [Finset.mem_singleton] at hu
    subst hu
    rintro (a | ⟨⟨i, k⟩ | i⟩)
    · exact isBinary_ite _
    · exact isBinary_zero
    · exact isBinary_ite _
  have hNotX : packNasBenchVec witnessM witnessW witnessZ ∉ X := by
    rw [Finset.mem_singleton]
    intro hEq
    have h01 := congrFun hEq (Sum.inl (upperTriFinEquiv7 ⟨(0, 1), by decide⟩))
    have hm01 : witnessM 0 1 = 1 := rfl
    simp [packNasBenchVec_edge, hm01, directM] at h01
  obtain ⟨hsat, hsym⟩ := witness_satisfiesNasBenchMilp_and_symmetry
  obtain ⟨h, αv, hfeas⟩ :=
    (nasBench_fc16_nnMilp_exact_iff true hXbin nasBenchFc16Theta).mpr
      ⟨hsat, fun _ ↦ hsym, hNotX, rfl⟩
  have hPos : 0 < nnMilpObj (fc16Spec_width_last 49) ((fc16Spec 49).realize nasBenchFc16Theta
      (castVec (fc16Spec_width_zero 49) (packNasBenchFlat witnessM witnessW witnessZ))) := by
    rw [nnMilpObj_apply]
    change 0 < ((fc16Spec 49).realize (fc16UnitParams _ 0)
      (castVec (fc16Spec_width_zero 49) (packNasBenchFlat witnessM witnessW witnessZ))) _
    refine fc16UnitParams_realize_pos _ 0 ?_
    have hidx : (⟨0, by decide⟩ : Fin 21) = upperTriFinEquiv7 ⟨(0, 1), by decide⟩ := rfl
    have hm01 : witnessM 0 1 = 1 := rfl
    simp [packNasBenchFlat_apply, hidx, hm01]
  exact ⟨hXbin, h, αv, _, hfeas, hPos.ne', witness_toNasCell_iso⟩

end NasBenchFc16Bridge

end Papers.arxiv_2110_09569
