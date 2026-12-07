module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Zhou, Songfeng Lu, "Hash function
   based on controlled alternate quantum walks with memory", arXiv:2105.14788v2,
   https://arxiv.org/abs/2105.14788. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2105_14788.Recurrence
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical Time and Space Complexity Analysis of QHFM

This module formalizes the operation counts and asymptotic time and space complexity analysis in
Section 5 (Subsections 5.1–5.2, `main.tex:449-540`) of Qing Zhou and
Songfeng Lu, *Hash function based on controlled alternate quantum walks with memory*
(`arXiv:2105.14788v2`).

## Main definitions

- `Papers.arxiv_2105_14788.ArithCost`, `Papers.arxiv_2105_14788.ArithRun`: value-coupled
  arithmetic and memory execution model recording multiplications, additions, assignments,
  floor/modulo operations, retained live memory cells (`retSpace`), and peak live memory cells
  (`peakSpace`) alongside the computed mathematical value.
- `Papers.arxiv_2105_14788.initRun`, `nodeStepRun`, `cycleStepRun`, `walkRun`, `nodeProbRun`,
  `nodeBlockRun`, `qhfmRun`: counted three-stage classical simulation of QHFM.
- `Papers.arxiv_2105_14788.johnsonNeighbors`, `johnsonStep`, `johnsonWalk`, `johnsonRun`:
  explicit Johnson-graph `J(n, 1)` walk recurrence and counted execution model for the
  Cao18-195 baseline (`main.tex:536-540`).
- `Papers.arxiv_2105_14788.qhfmTotalOps`, `qhfmWalkSpace`, `qhfmTotalSpace`,
  `johnsonWalkOps`: exact operation-count and peak-memory bounds coupled to `qhfmRun` and
  `johnsonRun`.

## Main results

- `Papers.arxiv_2105_14788.initRun_cost`, `initRun_peakSpace`: initial state requires `8 * n`
  assignments and `8 * n` scalar cells (`main.tex:458`).
- `Papers.arxiv_2105_14788.nodeStepRun_cost`, `nodeStepRun_val`: each node update computes the
  exact recurrence using `16` multiplications and `8` additions (`main.tex:529`).
- `Papers.arxiv_2105_14788.qhfmRun_val`, `qhfmRun_cost`, `qhfmRun_peakSpace_le`: the counted
  classical simulator computes `qhfmHash n m l θ₀ θ₁ α msg` exactly using `16 M n + 9 n`
  multiplications, `8 M n + 7 n` additions, `8 (M + 1) n` assignments, `n` floor/modulo
  operations, and at most `16 n + 14` live scalar/word cells (`main.tex:529`).
- `Papers.arxiv_2105_14788.qhfmTime_isBigO_Mn`, `qhfmSpace_isBigO_n`,
  `qhfmTime_fixed_m_isBigO_ML`, `qhfmSpace_fixed_m_isBigO_L`: asymptotic `O(M n)` / `O(M L)`
  time and `O(n)` / `O(L)` operational peak-space complexity (`main.tex:529-531`).
- `Papers.arxiv_2105_14788.johnsonRun_val`, `johnsonRun_cost`, `johnsonRun_peakSpace_le`,
  `johnsonTime_isBigO_Mn2`, `johnsonSpace_isBigO_n`: `O(M n²)` time and `O(n)` space for the
  `J(n, 1)` Johnson-graph scheme (`main.tex:536-538`).
- `Papers.arxiv_2105_14788.qhfmTime_isLittleO_johnsonTime_fixed_M`,
  `Papers.arxiv_2105_14788.qhfmRun_time_isLittleO_johnsonRun_fixed_M`: strict asymptotic speed
  advantage of QHFM's `O(M n)` over the `J(n, 1)` walk's `O(M n²)` (`main.tex:536-540`).
- `Papers.arxiv_2105_14788.qhfm_end_to_end_witness`: concrete non-degenerate end-to-end
  witness on Table 1's `QHFM-195` with a 3-bit alternating message `[false, true, false]`.
-/

public section

namespace Papers.arxiv_2105_14788

/-! ### Value-coupled arithmetic and memory execution model -/

/-- Operation counts for classical simulation of QHFM: real multiplications, real additions,
amplitude/scalar assignments, and floor-modulo extractions. -/
@[ext]
structure ArithCost where
  /-- Number of real multiplications performed. -/
  muls : ℕ
  /-- Number of real additions performed. -/
  adds : ℕ
  /-- Number of scalar assignments performed. -/
  assigns : ℕ
  /-- Number of floor-and-modulo digest extractions performed. -/
  mods : ℕ
  deriving DecidableEq

/-- Zero operation cost. -/
def ArithCost.zero : ArithCost := ⟨0, 0, 0, 0⟩

/-- Sequential composition of operation counts. -/
def ArithCost.add (c₁ c₂ : ArithCost) : ArithCost :=
  ⟨c₁.muls + c₂.muls, c₁.adds + c₂.adds, c₁.assigns + c₂.assigns, c₁.mods + c₂.mods⟩

/-- Number of basic arithmetic operations (`muls + adds`). -/
def ArithCost.arithOps (c : ArithCost) : ℕ := c.muls + c.adds

/-- Total counted operations (`muls + adds + assigns + mods`). -/
def ArithCost.totalOps (c : ArithCost) : ℕ := c.muls + c.adds + c.assigns + c.mods

/-- Value-coupled counted computation returning `val : α` together with its exact `ArithCost`,
retained output cell count `retSpace`, and peak simultaneously live cell count `peakSpace`. -/
@[ext]
structure ArithRun (α : Type*) where
  /-- Computed mathematical value. -/
  val : α
  /-- Exact operation counts incurred to produce `val`. -/
  cost : ArithCost
  /-- Live scalar/word memory cells occupied by the returned value `val`. -/
  retSpace : ℕ
  /-- Peak number of simultaneously live scalar/word memory cells during execution. -/
  peakSpace : ℕ

/-- Pure zero-cost, zero-space computation. -/
def ArithRun.pure {α : Type*} (x : α) : ArithRun α := ⟨x, ArithCost.zero, 0, 0⟩

/-- Pure zero-cost computation returning a pre-allocated buffer of `cells` cells. -/
def ArithRun.pureWithSpace {α : Type*} (cells : ℕ) (x : α) : ArithRun α :=
  ⟨x, ArithCost.zero, cells, cells⟩

/-- Zero-cost reindexing/projection of the computed value without allocating new memory. -/
def ArithRun.mapVal {α β : Type*} (f : α → β) (r : ArithRun α) : ArithRun β :=
  ⟨f r.val, r.cost, r.retSpace, r.peakSpace⟩

/-- Scoped scratch allocation of `cells` cells held live throughout `r` and freed on exit. -/
def ArithRun.withScratch {α : Type*} (cells : ℕ) (r : ArithRun α) : ArithRun α :=
  ⟨r.val, r.cost, r.retSpace, cells + r.peakSpace⟩

/-- Sequential bind accumulating operation costs and tracking peak live memory while `r.val`
remains live during `f r.val`. -/
def ArithRun.bind {α β : Type*} (r : ArithRun α) (f : α → ArithRun β) : ArithRun β :=
  let r' := f r.val
  ⟨r'.val, ArithCost.add r.cost r'.cost, r'.retSpace,
    max r.peakSpace (r.retSpace + r'.peakSpace)⟩

/-- Primitive real multiplication (cost: 1 multiplication, 1 live cell). -/
def ArithRun.mul (x y : ℝ) : ArithRun ℝ := ⟨x * y, ⟨1, 0, 0, 0⟩, 1, 1⟩

/-- Primitive real addition (cost: 1 addition, 1 live cell). -/
def ArithRun.add (x y : ℝ) : ArithRun ℝ := ⟨x + y, ⟨0, 1, 0, 0⟩, 1, 1⟩

/-- Primitive scalar assignment (cost: 1 assignment, 1 live cell). -/
def ArithRun.assign {α : Type*} (x : α) : ArithRun α := ⟨x, ⟨0, 0, 1, 0⟩, 1, 1⟩

/-- Primitive floor-and-modulo digest extraction (cost: 1 modulo operation, 1 live cell). -/
noncomputable def ArithRun.floorMod (x : ℝ) (m : ℕ) : ArithRun ℕ :=
  ⟨Nat.floor x % 2 ^ m, ⟨0, 0, 0, 1⟩, 1, 1⟩

/-- Counted evaluation of `c₁ * a₁ + c₂ * a₂` stored into one amplitude cell, composed from
two primitive multiplications, one primitive addition, and one primitive assignment
(`main.tex:529`). -/
def ArithRun.mulAddAssign (c₁ a₁ c₂ a₂ : ℝ) : ArithRun ℝ :=
  ArithRun.bind (ArithRun.mul c₁ a₁) fun p₁ ↦
    ArithRun.bind (ArithRun.mul c₂ a₂) fun p₂ ↦
      ArithRun.bind (ArithRun.add p₁ p₂) ArithRun.assign

/-- Counted evaluation of a list of computations, summing operation costs and tracking live
element storage. -/
def ArithRun.mapList {α β : Type*} (f : α → ArithRun β) : List α → ArithRun (List β)
  | [] => ArithRun.pure []
  | a :: l =>
    let r₁ := f a
    let r₂ := ArithRun.mapList f l
    ⟨r₁.val :: r₂.val,
      ArithCost.add r₁.cost r₂.cost,
      r₁.retSpace + r₂.retSpace,
      max r₁.peakSpace (r₁.retSpace + r₂.peakSpace)⟩

/-- Value of `ArithRun.mapList` equals `List.map (fun a ↦ (f a).val)`. -/
theorem ArithRun.mapList_val {α β : Type*} (f : α → ArithRun β) (l : List α) :
    (ArithRun.mapList f l).val = l.map (fun a ↦ (f a).val) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ArithRun.mapList, ih]

/-- Cost of `ArithRun.mapList` when every element incurs uniform cost `c`. -/
theorem ArithRun.mapList_cost_uniform {α β : Type*} (f : α → ArithRun β) (c : ArithCost)
    (hf : ∀ a, (f a).cost = c) (l : List α) :
    (ArithRun.mapList f l).cost =
      ⟨l.length * c.muls, l.length * c.adds, l.length * c.assigns, l.length * c.mods⟩ := by
  rcases c with ⟨cm, ca, cs, cd⟩
  induction l with
  | nil => simp [ArithRun.mapList, ArithRun.pure, ArithCost.zero]
  | cons a l ih =>
    simp only [ArithRun.mapList, ArithCost.add, hf a, ih, List.length_cons]
    ext <;> ring

/-- Retained and peak space of `ArithRun.mapList` when every element has uniform `retSpace = s`
and `peakSpace = p` with `s ≤ p`. -/
theorem ArithRun.mapList_space_uniform {α β : Type*} (f : α → ArithRun β)
    (s p : ℕ) (hsp : s ≤ p) (hs : ∀ a, (f a).retSpace = s)
    (hp : ∀ a, (f a).peakSpace = p) (l : List α) :
    (ArithRun.mapList f l).retSpace = l.length * s ∧
      (ArithRun.mapList f l).peakSpace =
        if l = [] then 0 else (l.length - 1) * s + p := by
  induction l with
  | nil => simp [ArithRun.mapList, ArithRun.pure]
  | cons a l ih =>
    rcases ih with ⟨ihret, ihpeak⟩
    simp only [ArithRun.mapList, hs a, hp a, ihret, ihpeak, List.length_cons,
      List.cons_ne_nil, ↓reduceIte]
    refine ⟨by ring, ?_⟩
    cases l with
    | nil =>
      simp only [List.length_nil, ↓reduceIte, add_zero, Nat.add_sub_cancel, zero_mul]
      simpa using max_eq_left hsp
    | cons b l' =>
      simp only [List.cons_ne_nil, ↓reduceIte, List.length_cons, Nat.add_sub_cancel]
      have hle : p ≤ s + (l'.length * s + p) := by omega
      rw [max_eq_right hle]
      ring

/-! ### Stage 1: Initialization (`8n` assignments and `8n` cells, `main.tex:458`) -/

/-- Counted initialization of the `8n` real amplitudes `A₀^{x, j}` (`main.tex:458`). -/
noncomputable def initRun (n : ℕ) (α : ℝ) : ArithRun (ZMod n × Fin 8 → ℝ) :=
  ArithRun.mapVal (fun _ ↦ initialAmpReal n α)
    (ArithRun.mapList
      (fun i : Fin n ↦
        ArithRun.mapList
          (fun j : Fin 8 ↦ ArithRun.assign (initialAmpReal n α ((i.val : ZMod n), j)))
          (List.finRange 8))
      (List.finRange n))

/-- `initRun` outputs the exact initial amplitude table `initialAmpReal n α`. -/
theorem initRun_val (n : ℕ) (α : ℝ) :
    (initRun n α).val = initialAmpReal n α := by rfl

/-- `initRun` requires `8 * n` assignments and zero arithmetic operations (`main.tex:458`). -/
theorem initRun_cost (n : ℕ) (α : ℝ) :
    (initRun n α).cost = ⟨0, 0, 8 * n, 0⟩ := by
  unfold initRun
  simp only [ArithRun.mapVal]
  have hinner : ∀ i : Fin n,
      (ArithRun.mapList
        (fun j : Fin 8 ↦ ArithRun.assign (initialAmpReal n α ((i.val : ZMod n), j)))
        (List.finRange 8)).cost = ⟨0, 0, 8, 0⟩ := by
    intro i
    rw [ArithRun.mapList_cost_uniform _ ⟨0, 0, 1, 0⟩ (fun _ ↦ rfl)]
    simp
  rw [ArithRun.mapList_cost_uniform _ ⟨0, 0, 8, 0⟩ hinner]
  simp [mul_comm]

/-- `initRun` retains `8 * n` live scalar cells and peaks at `8 * n` cells (`main.tex:458`). -/
theorem initRun_space (n : ℕ) (α : ℝ) :
    (initRun n α).retSpace = 8 * n ∧ (initRun n α).peakSpace = 8 * n := by
  unfold initRun
  simp only [ArithRun.mapVal]
  have hinner : ∀ i : Fin n,
      (ArithRun.mapList
        (fun j : Fin 8 ↦ ArithRun.assign (initialAmpReal n α ((i.val : ZMod n), j)))
        (List.finRange 8)).retSpace = 8 ∧
      (ArithRun.mapList
        (fun j : Fin 8 ↦ ArithRun.assign (initialAmpReal n α ((i.val : ZMod n), j)))
        (List.finRange 8)).peakSpace = 8 := by
    intro i
    have hs := ArithRun.mapList_space_uniform
      (fun j : Fin 8 ↦ ArithRun.assign (initialAmpReal n α ((i.val : ZMod n), j)))
      1 1 le_rfl (fun _ ↦ rfl) (fun _ ↦ rfl) (List.finRange 8)
    simpa using hs
  have houter := ArithRun.mapList_space_uniform
    (fun i : Fin n ↦
      ArithRun.mapList
        (fun j : Fin 8 ↦ ArithRun.assign (initialAmpReal n α ((i.val : ZMod n), j)))
        (List.finRange 8))
    8 8 le_rfl (fun i ↦ (hinner i).1) (fun i ↦ (hinner i).2) (List.finRange n)
  rcases houter with ⟨hret, hpeak⟩
  simp only [List.length_finRange] at hret hpeak
  refine ⟨by simpa [mul_comm] using hret, ?_⟩
  rw [hpeak]
  cases n with
  | zero => simp
  | succ k => simp; omega

/-! ### Stage 2: One-step node and cycle updates (`16` muls + `8` adds per node, `main.tex:529`) -/

/-- Counted computation of the eight updated amplitudes `{A_t^{x, j} | j ∈ Fin 8}` at a single
position `x` (`main.tex:489-529`). -/
noncomputable def nodeStepRun {n : ℕ} (θ₀ θ₁ : ℝ) (b : Bool)
    (A : ZMod n × Fin 8 → ℝ) (x : ZMod n) : ArithRun (Fin 8 → ℝ) :=
  let a := if b then Real.cos θ₁ else Real.cos θ₀
  let s := if b then Real.sin θ₁ else Real.sin θ₀
  let d := -a
  let rs : List (ArithRun ℝ) :=
    [ if b then ArithRun.mulAddAssign a (A (x + 1, 2)) s (A (x + 1, 3))
      else ArithRun.mulAddAssign a (A (x + 1, 4)) s (A (x + 1, 5)),
      ArithRun.mulAddAssign s (A (x + 1, 0)) d (A (x + 1, 1)),
      ArithRun.mulAddAssign a (A (x + 1, 6)) s (A (x + 1, 7)),
      if b then ArithRun.mulAddAssign s (A (x + 1, 4)) d (A (x + 1, 5))
      else ArithRun.mulAddAssign s (A (x + 1, 2)) d (A (x + 1, 3)),
      ArithRun.mulAddAssign a (A (x - 1, 0)) s (A (x - 1, 1)),
      if b then ArithRun.mulAddAssign s (A (x - 1, 2)) d (A (x - 1, 3))
      else ArithRun.mulAddAssign s (A (x - 1, 4)) d (A (x - 1, 5)),
      if b then ArithRun.mulAddAssign a (A (x - 1, 4)) s (A (x - 1, 5))
      else ArithRun.mulAddAssign a (A (x - 1, 2)) s (A (x - 1, 3)),
      ArithRun.mulAddAssign s (A (x - 1, 6)) d (A (x - 1, 7)) ]
  ArithRun.mapVal (fun vs (j : Fin 8) ↦ vs.getD j.val 0) (ArithRun.mapList id rs)

/-- `nodeStepRun` computes the exact amplitudes of `classicalStepReal` at node `x`. -/
theorem nodeStepRun_val {n : ℕ} (θ₀ θ₁ : ℝ) (b : Bool)
    (A : ZMod n × Fin 8 → ℝ) (x : ZMod n) (j : Fin 8) :
    (nodeStepRun θ₀ θ₁ b A x).val j = classicalStepReal θ₀ θ₁ b A (x, j) := by
  cases b
  · rcases classicalStepReal_false_components θ₀ θ₁ A x with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
    fin_cases j <;>
      simp [nodeStepRun, ArithRun.mapVal, ArithRun.mapList_val, ArithRun.mulAddAssign,
        ArithRun.bind, ArithRun.mul, ArithRun.add, ArithRun.assign,
        h0, h1, h2, h3, h4, h5, h6, h7]
  · rcases classicalStepReal_true_components θ₀ θ₁ A x with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
    fin_cases j <;>
      simp [nodeStepRun, ArithRun.mapVal, ArithRun.mapList_val, ArithRun.mulAddAssign,
        ArithRun.bind, ArithRun.mul, ArithRun.add, ArithRun.assign,
        h0, h1, h2, h3, h4, h5, h6, h7]

private theorem mulAddAssign_cost (c₁ a₁ c₂ a₂ : ℝ) :
    (ArithRun.mulAddAssign c₁ a₁ c₂ a₂).cost = ⟨2, 1, 1, 0⟩ := by
  simp [ArithRun.mulAddAssign, ArithRun.bind, ArithRun.mul, ArithRun.add, ArithRun.assign,
    ArithCost.add]

private theorem mulAddAssign_space (c₁ a₁ c₂ a₂ : ℝ) :
    (ArithRun.mulAddAssign c₁ a₁ c₂ a₂).retSpace = 1 ∧
      (ArithRun.mulAddAssign c₁ a₁ c₂ a₂).peakSpace = 4 := by
  simp [ArithRun.mulAddAssign, ArithRun.bind, ArithRun.mul, ArithRun.add, ArithRun.assign]

/-- Each single-node update requires exactly `16` multiplications, `8` additions, and `8`
assignments (`main.tex:529`). -/
theorem nodeStepRun_cost {n : ℕ} (θ₀ θ₁ : ℝ) (b : Bool)
    (A : ZMod n × Fin 8 → ℝ) (x : ZMod n) :
    (nodeStepRun θ₀ θ₁ b A x).cost = ⟨16, 8, 8, 0⟩ := by
  cases b <;>
    simp [nodeStepRun, ArithRun.mapVal, ArithRun.mapList, ArithRun.pure, ArithCost.add,
      ArithCost.zero, mulAddAssign_cost]

/-- Each single-node update returns `8` amplitude cells and peaks at `11` live scalar cells. -/
theorem nodeStepRun_space {n : ℕ} (θ₀ θ₁ : ℝ) (b : Bool)
    (A : ZMod n × Fin 8 → ℝ) (x : ZMod n) :
    (nodeStepRun θ₀ θ₁ b A x).retSpace = 8 ∧
      (nodeStepRun θ₀ θ₁ b A x).peakSpace = 11 := by
  cases b <;>
    simp [nodeStepRun, ArithRun.mapVal, ArithRun.mapList, ArithRun.pure, mulAddAssign_space]

/-- Counted full-cycle update across all `n` nodes of `ZMod n`, holding the `8` coin
coefficients in scratch space (`main.tex:529`). -/
noncomputable def cycleStepRun {n : ℕ} (θ₀ θ₁ : ℝ) (b : Bool)
    (A : ZMod n × Fin 8 → ℝ) : ArithRun (ZMod n × Fin 8 → ℝ) :=
  ArithRun.withScratch 8
    (ArithRun.mapVal
      (fun rows (p : ZMod n × Fin 8) ↦ (rows.getD p.1.val (fun _ ↦ 0)) p.2)
      (ArithRun.mapList (fun i : Fin n ↦ nodeStepRun θ₀ θ₁ b A (i.val : ZMod n))
        (List.finRange n)))

/-- `cycleStepRun` computes `classicalStepReal` exactly on every `(x, j)`. -/
theorem cycleStepRun_val {n : ℕ} [NeZero n] (θ₀ θ₁ : ℝ) (b : Bool)
    (A : ZMod n × Fin 8 → ℝ) (x : ZMod n) (j : Fin 8) :
    (cycleStepRun θ₀ θ₁ b A).val (x, j) = classicalStepReal θ₀ θ₁ b A (x, j) := by
  unfold cycleStepRun
  simp only [ArithRun.withScratch, ArithRun.mapVal, ArithRun.mapList_val]
  have hxlt : x.val < n := ZMod.val_lt x
  have hlen : ((List.finRange n).map fun i : Fin n ↦
      (nodeStepRun θ₀ θ₁ b A (i.val : ZMod n)).val).length = n := by simp
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast, ZMod.natCast_zmod_val]
  exact nodeStepRun_val θ₀ θ₁ b A x j

/-- One full-cycle step incurs `16 * n` multiplications, `8 * n` additions, and `8 * n`
assignments (`main.tex:529`). -/
theorem cycleStepRun_cost {n : ℕ} (θ₀ θ₁ : ℝ) (b : Bool)
    (A : ZMod n × Fin 8 → ℝ) :
    (cycleStepRun θ₀ θ₁ b A).cost = ⟨16 * n, 8 * n, 8 * n, 0⟩ := by
  unfold cycleStepRun
  simp only [ArithRun.withScratch, ArithRun.mapVal]
  rw [ArithRun.mapList_cost_uniform _ ⟨16, 8, 8, 0⟩ (fun i ↦ nodeStepRun_cost θ₀ θ₁ b A _)]
  simp [mul_comm]

/-- One full-cycle step retains `8 * n` new amplitude cells and peaks at `8 + 8 * n + 3`
(`8` coin coefficients, `8 * n` new amplitudes, and `3` arithmetic temporaries). -/
theorem cycleStepRun_space {n : ℕ} (θ₀ θ₁ : ℝ) (b : Bool)
    (A : ZMod n × Fin 8 → ℝ) :
    (cycleStepRun θ₀ θ₁ b A).retSpace = 8 * n ∧
      (cycleStepRun θ₀ θ₁ b A).peakSpace ≤ 8 * n + 11 := by
  unfold cycleStepRun
  simp only [ArithRun.withScratch, ArithRun.mapVal]
  have hs := ArithRun.mapList_space_uniform
    (fun i : Fin n ↦ nodeStepRun θ₀ θ₁ b A (i.val : ZMod n))
    8 11 (by norm_num)
    (fun i ↦ (nodeStepRun_space θ₀ θ₁ b A _).1)
    (fun i ↦ (nodeStepRun_space θ₀ θ₁ b A _).2)
    (List.finRange n)
  rcases hs with ⟨hret, hpeak⟩
  simp only [List.length_finRange] at hret hpeak
  refine ⟨by simpa [mul_comm] using hret, ?_⟩
  rw [hpeak]
  cases n with
  | zero => simp
  | succ k => simp; omega

/-- Counted walk simulation over an `M`-bit binary message `msg`. -/
noncomputable def walkRun (n : ℕ) (θ₀ θ₁ α : ℝ) (msg : List Bool) :
    ArithRun (ZMod n × Fin 8 → ℝ) :=
  msg.foldl (fun r b ↦ ArithRun.bind r fun A ↦ cycleStepRun θ₀ θ₁ b A) (initRun n α)

/-- `walkRun` outputs the exact real amplitudes of `finalState n θ₀ θ₁ α msg`. -/
theorem walkRun_val (n : ℕ) [NeZero n] (θ₀ θ₁ α : ℝ) (msg : List Bool)
    (x : ZMod n) (j : Fin 8) :
    (walkRun n θ₀ θ₁ α msg).val (x, j) = classicalWalkSimReal n θ₀ θ₁ α msg (x, j) := by
  induction msg using List.reverseRecOn generalizing x j with
  | nil =>
    simp [walkRun, classicalWalkSimReal_nil, initRun_val]
  | append_singleton xs b ih =>
    rw [classicalWalkSimReal_concat]
    simp only [walkRun, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (cycleStepRun θ₀ θ₁ b (walkRun n θ₀ θ₁ α xs).val).val (x, j) =
      classicalStepReal θ₀ θ₁ b (classicalWalkSimReal n θ₀ θ₁ α xs) (x, j)
    rw [cycleStepRun_val]
    have hfun : (walkRun n θ₀ θ₁ α xs).val = classicalWalkSimReal n θ₀ θ₁ α xs := by
      funext ⟨y, k⟩
      exact ih y k
    rw [hfun]

/-- Exact operation cost of `walkRun`: `16 M n` multiplications, `8 M n` additions, and
`8 (M + 1) n` assignments (`main.tex:458, 529`). -/
theorem walkRun_cost (n : ℕ) (θ₀ θ₁ α : ℝ) (msg : List Bool) :
    (walkRun n θ₀ θ₁ α msg).cost =
      ⟨16 * msg.length * n, 8 * msg.length * n, 8 * (msg.length + 1) * n, 0⟩ := by
  induction msg using List.reverseRecOn with
  | nil =>
    simpa [walkRun] using initRun_cost n α
  | append_singleton xs b ih =>
    simp only [walkRun, List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
      List.length_singleton]
    change ArithCost.add (walkRun n θ₀ θ₁ α xs).cost (cycleStepRun θ₀ θ₁ b _).cost = _
    rw [ih, cycleStepRun_cost]
    simp only [ArithCost.add]
    ext <;> ring

/-- Operational memory space of `walkRun`: because old and new `8n` amplitude tables are
refreshed at every step (`main.tex:529`), `walkRun` retains `8 * n` cells and peaks at
`≤ 16 * n + 11` cells independently of message length `msg.length`. -/
theorem walkRun_space (n : ℕ) (θ₀ θ₁ α : ℝ) (msg : List Bool) :
    (walkRun n θ₀ θ₁ α msg).retSpace = 8 * n ∧
      (walkRun n θ₀ θ₁ α msg).peakSpace ≤ 16 * n + 11 := by
  induction msg using List.reverseRecOn with
  | nil =>
    simp only [walkRun, List.foldl_nil]
    rcases initRun_space n α with ⟨hret, hpeak⟩
    exact ⟨hret, by omega⟩
  | append_singleton xs b ih =>
    rcases ih with ⟨ihret, ihpeak⟩
    simp only [walkRun, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (ArithRun.bind (walkRun n θ₀ θ₁ α xs) fun A ↦ cycleStepRun θ₀ θ₁ b A).retSpace =
        8 * n ∧
      (ArithRun.bind (walkRun n θ₀ θ₁ α xs) fun A ↦ cycleStepRun θ₀ θ₁ b A).peakSpace ≤
        16 * n + 11
    have hstep := cycleStepRun_space θ₀ θ₁ b (walkRun n θ₀ θ₁ α xs).val
    simp only [ArithRun.bind, ihret, hstep.1]
    exact ⟨trivial, max_le ihpeak (by omega)⟩

/-! ### Stage 3: Hash extraction and full QHFM counted execution (`main.tex:529`) -/

/-- Counted computation of `p_x = ∑_{j ∈ Fin 8} (A j)²` composed from 8 primitive multiplications
and 7 primitive additions. -/
def nodeProbRun (A : Fin 8 → ℝ) : ArithRun ℝ :=
  ArithRun.bind (ArithRun.mul (A 0) (A 0)) fun q0 ↦
  ArithRun.bind (ArithRun.mul (A 1) (A 1)) fun q1 ↦
  ArithRun.bind (ArithRun.add q0 q1) fun s1 ↦
  ArithRun.bind (ArithRun.mul (A 2) (A 2)) fun q2 ↦
  ArithRun.bind (ArithRun.add s1 q2) fun s2 ↦
  ArithRun.bind (ArithRun.mul (A 3) (A 3)) fun q3 ↦
  ArithRun.bind (ArithRun.add s2 q3) fun s3 ↦
  ArithRun.bind (ArithRun.mul (A 4) (A 4)) fun q4 ↦
  ArithRun.bind (ArithRun.add s3 q4) fun s4 ↦
  ArithRun.bind (ArithRun.mul (A 5) (A 5)) fun q5 ↦
  ArithRun.bind (ArithRun.add s4 q5) fun s5 ↦
  ArithRun.bind (ArithRun.mul (A 6) (A 6)) fun q6 ↦
  ArithRun.bind (ArithRun.add s5 q6) fun s6 ↦
  ArithRun.bind (ArithRun.mul (A 7) (A 7)) fun q7 ↦
  ArithRun.add s6 q7

/-- `nodeProbRun A` computes `∑ j : Fin 8, (A j)²`. -/
theorem nodeProbRun_val (A : Fin 8 → ℝ) :
    (nodeProbRun A).val = ∑ j : Fin 8, (A j) ^ 2 := by
  rw [Fin.sum_univ_eight]
  simp only [nodeProbRun, ArithRun.bind, ArithRun.mul, ArithRun.add]
  ring

/-- `nodeProbRun A` incurs exactly 8 multiplications and 7 additions. -/
theorem nodeProbRun_cost (A : Fin 8 → ℝ) :
    (nodeProbRun A).cost = ⟨8, 7, 0, 0⟩ := by
  simp [nodeProbRun, ArithRun.bind, ArithRun.mul, ArithRun.add, ArithCost.add]

/-- `nodeProbRun A` returns `1` scalar probability and peaks at `15` live cells. -/
theorem nodeProbRun_space (A : Fin 8 → ℝ) :
    (nodeProbRun A).retSpace = 1 ∧ (nodeProbRun A).peakSpace = 15 := by
  simp [nodeProbRun, ArithRun.bind, ArithRun.mul, ArithRun.add]

/-- Counted computation of the `m`-bit node block `B_x` from `{A^{x, j} | j ∈ Fin 8}`:
8 squarings + 1 scaling multiplication by `10^l` (`9` muls), `7` additions, `1` floor/mod. -/
noncomputable def nodeBlockRun (m l : ℕ) (A : Fin 8 → ℝ) : ArithRun (List Bool) :=
  ArithRun.bind (nodeProbRun A) fun px ↦
    ArithRun.bind (ArithRun.mul px ((10 : ℝ) ^ l)) fun scaled ↦
      ArithRun.mapVal (Cslib.BitString.binaryWord m) (ArithRun.floorMod scaled m)

/-- `nodeBlockRun` retains `1` node-word slot and peaks at `15` live cells. -/
theorem nodeBlockRun_space (m l : ℕ) (A : Fin 8 → ℝ) :
    (nodeBlockRun m l A).retSpace = 1 ∧ (nodeBlockRun m l A).peakSpace = 15 := by
  simp [nodeBlockRun, ArithRun.bind, ArithRun.mapVal, ArithRun.mul, ArithRun.floorMod,
    nodeProbRun_space]

/-- Full three-stage counted classical execution of QHFM (`main.tex:450, 529`). -/
noncomputable def qhfmRun (n m l : ℕ) (θ₀ θ₁ α : ℝ) (msg : List Bool) :
    ArithRun (List Bool) :=
  ArithRun.bind (walkRun n θ₀ θ₁ α msg) fun A ↦
    ArithRun.mapVal List.flatten
      (ArithRun.mapList
        (fun i : Fin n ↦ nodeBlockRun m l (fun j ↦ A ((i.val : ZMod n), j)))
        (List.finRange n))

/-- Exact correctness: the counted classical execution `qhfmRun` produces `qhfmHash` verbatim. -/
theorem qhfmRun_val (n m l : ℕ) [NeZero n] (θ₀ θ₁ α : ℝ) (msg : List Bool) :
    (qhfmRun n m l θ₀ θ₁ α msg).val = qhfmHash n m l θ₀ θ₁ α msg := by
  rw [qhfmHash_eq_flatten]
  unfold qhfmRun
  simp only [ArithRun.bind, ArithRun.mapVal, ArithRun.mapList_val]
  congr 1
  refine List.map_congr_left fun i _ ↦ ?_
  rw [nodeBlock_eq]
  simp only [nodeBlockRun, ArithRun.bind, ArithRun.mapVal, ArithRun.mul, ArithRun.floorMod,
    nodeProbRun_val]
  have hprob :
      ∑ j : Fin 8, (walkRun n θ₀ θ₁ α msg).val ((i.val : ZMod n), j) ^ 2 =
        nodeProb n θ₀ θ₁ α msg (i.val : ZMod n) := by
    rw [nodeProb_eq_sum_classicalWalkSimReal_sq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [walkRun_val]
  rw [hprob]

/-- Exact operation counts of `qhfmRun` for an `M`-bit message on an `n`-node cycle
(`main.tex:529`). -/
theorem qhfmRun_cost (n m l : ℕ) (θ₀ θ₁ α : ℝ) (msg : List Bool) :
    (qhfmRun n m l θ₀ θ₁ α msg).cost =
      ⟨16 * msg.length * n + 9 * n,
       8 * msg.length * n + 7 * n,
       8 * (msg.length + 1) * n,
       n⟩ := by
  unfold qhfmRun
  simp only [ArithRun.bind, ArithRun.mapVal, ArithCost.add]
  have hblk : ∀ (A : ZMod n × Fin 8 → ℝ) (i : Fin n),
      (nodeBlockRun m l (fun j ↦ A ((i.val : ZMod n), j))).cost = ⟨9, 7, 0, 1⟩ := by
    intro A i
    simp [nodeBlockRun, nodeProbRun_cost, ArithRun.bind, ArithRun.mapVal, ArithRun.mul,
      ArithRun.floorMod, ArithCost.add]
  rw [ArithRun.mapList_cost_uniform _ ⟨9, 7, 0, 1⟩ (hblk _), walkRun_cost]
  simp only [List.length_finRange]
  ext <;> ring

/-- Operational memory space of `qhfmRun`: retains `n` digest block slots and peaks at
`≤ 16 * n + 14` simultaneously live scalar/word cells, uniformly in `msg`, `m`, `l`, `θ₀`,
`θ₁`, `α` (`main.tex:529`). -/
theorem qhfmRun_space (n m l : ℕ) (θ₀ θ₁ α : ℝ) (msg : List Bool) :
    (qhfmRun n m l θ₀ θ₁ α msg).retSpace = n ∧
      (qhfmRun n m l θ₀ θ₁ α msg).peakSpace ≤ 16 * n + 14 := by
  unfold qhfmRun
  have hw := walkRun_space n θ₀ θ₁ α msg
  have hblks := ArithRun.mapList_space_uniform
    (fun i : Fin n ↦
      nodeBlockRun m l (fun j ↦ (walkRun n θ₀ θ₁ α msg).val ((i.val : ZMod n), j)))
    1 15 (by norm_num)
    (fun i ↦ (nodeBlockRun_space m l _).1)
    (fun i ↦ (nodeBlockRun_space m l _).2)
    (List.finRange n)
  rcases hblks with ⟨hret, hpeak⟩
  simp only [List.length_finRange] at hret hpeak
  simp only [ArithRun.bind, ArithRun.mapVal, hw.1, hret, mul_one]
  refine ⟨trivial, max_le (by omega) ?_⟩
  rw [hpeak]
  cases n with
  | zero => simp
  | succ k => simp; omega

/-- Peak live space bound for `qhfmRun` (`main.tex:529`). -/
theorem qhfmRun_peakSpace_le (n m l : ℕ) (θ₀ θ₁ α : ℝ) (msg : List Bool) :
    (qhfmRun n m l θ₀ θ₁ α msg).peakSpace ≤ 16 * n + 14 :=
  (qhfmRun_space n m l θ₀ θ₁ α msg).2

/-! ### Asymptotic time and space complexity (Section 5.1, `main.tex:529-531`) -/

/-- Exact total operation count of `qhfmRun` as a function of message length `M` and cycle
length `n`. -/
def qhfmTotalOps (M n : ℕ) : ℕ := 32 * M * n + 25 * n

/-- Exact basic arithmetic operation count (`muls + adds`) of `qhfmRun`. -/
def qhfmArithOps (M n : ℕ) : ℕ := 24 * M * n + 16 * n

/-- `qhfmRun` incurs exact total operations `qhfmTotalOps msg.length n`. -/
theorem qhfmRun_totalOps (n m l : ℕ) (θ₀ θ₁ α : ℝ) (msg : List Bool) :
    (qhfmRun n m l θ₀ θ₁ α msg).cost.totalOps = qhfmTotalOps msg.length n := by
  rw [qhfmRun_cost]
  unfold ArithCost.totalOps qhfmTotalOps
  ring

/-- `qhfmRun` incurs exact basic arithmetic operations `qhfmArithOps msg.length n`. -/
theorem qhfmRun_arithOps (n m l : ℕ) (θ₀ θ₁ α : ℝ) (msg : List Bool) :
    (qhfmRun n m l θ₀ θ₁ α msg).cost.arithOps = qhfmArithOps msg.length n := by
  rw [qhfmRun_cost]
  unfold ArithCost.arithOps qhfmArithOps
  ring

/-- Operational peak-space upper bound for `walkRun`: `8n` old amplitudes, `8n` new amplitudes,
`8` coin coefficients, and `3` arithmetic temporaries (`main.tex:529`). -/
def qhfmWalkSpace (n : ℕ) : ℕ := 16 * n + 11

/-- Operational peak-space upper bound for `qhfmRun` (`main.tex:529`). -/
def qhfmTotalSpace (n : ℕ) : ℕ := 16 * n + 14

/-- `(walkRun ...).peakSpace` is bounded by `qhfmWalkSpace n`. -/
theorem walkRun_peakSpace_le_qhfmWalkSpace (n : ℕ) (θ₀ θ₁ α : ℝ) (msg : List Bool) :
    (walkRun n θ₀ θ₁ α msg).peakSpace ≤ qhfmWalkSpace n :=
  (walkRun_space n θ₀ θ₁ α msg).2

/-- `(qhfmRun ...).peakSpace` is bounded by `qhfmTotalSpace n`. -/
theorem qhfmRun_peakSpace_le_qhfmTotalSpace (n m l : ℕ) (θ₀ θ₁ α : ℝ) (msg : List Bool) :
    (qhfmRun n m l θ₀ θ₁ α msg).peakSpace ≤ qhfmTotalSpace n :=
  qhfmRun_peakSpace_le n m l θ₀ θ₁ α msg

/-- Time complexity of QHFM is `O(M n)` as `(M, n) → ∞`, proved directly for
`(qhfmRun ...).cost.totalOps` (`main.tex:529`). -/
theorem qhfmTime_isBigO_Mn (m l : ℕ) (θ₀ θ₁ α : ℝ) (msg : ℕ → List Bool)
    (hmsg : ∀ M, (msg M).length = M) :
    (fun p : ℕ × ℕ ↦ ((qhfmRun p.2 m l θ₀ θ₁ α (msg p.1)).cost.totalOps : ℝ)) =O[Filter.atTop]
      (fun p : ℕ × ℕ ↦ ((p.1 * p.2 : ℕ) : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 57 ?_
  filter_upwards [Filter.eventually_ge_atTop ((1 : ℕ), (1 : ℕ))] with p hp
  rcases p with ⟨M, n⟩
  have hM : 1 ≤ M := hp.1
  rw [qhfmRun_totalOps, hmsg M]
  have hbound : qhfmTotalOps M n ≤ 57 * (M * n) := by
    unfold qhfmTotalOps
    have h1 : 25 * n ≤ 25 * (M * n) := by
      have := Nat.mul_le_mul_right n hM
      linarith
    linarith
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hbound

/-- Operational space complexity of QHFM is `O(n)` as `n → ∞`, proved directly for
`(qhfmRun n m l θ₀ θ₁ α (msg n)).peakSpace` (`main.tex:529`). -/
theorem qhfmSpace_isBigO_n (m l : ℕ) (θ₀ θ₁ α : ℝ) (msg : ℕ → List Bool) :
    (fun n : ℕ ↦ ((qhfmRun n m l θ₀ θ₁ α (msg n)).peakSpace : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 30 ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
  have hpeak := qhfmRun_peakSpace_le n m l θ₀ θ₁ α (msg n)
  have hbound : (qhfmRun n m l θ₀ θ₁ α (msg n)).peakSpace ≤ 30 * n := by omega
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hbound

/-- Fixed-`m` time complexity is `O(M L)` where `L = n * m` is the digest bit length, proved
directly for `(qhfmRun ...).cost.totalOps` (`main.tex:531`). -/
theorem qhfmTime_fixed_m_isBigO_ML (m : ℕ) (hm : 0 < m) (l : ℕ) (θ₀ θ₁ α : ℝ)
    (msg : ℕ → List Bool) (hmsg : ∀ M, (msg M).length = M) :
    (fun p : ℕ × ℕ ↦ ((qhfmRun p.2 m l θ₀ θ₁ α (msg p.1)).cost.totalOps : ℝ)) =O[Filter.atTop]
      (fun p : ℕ × ℕ ↦ ((p.1 * (p.2 * m) : ℕ) : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 57 ?_
  filter_upwards [Filter.eventually_ge_atTop ((1 : ℕ), (1 : ℕ))] with p hp
  rcases p with ⟨M, n⟩
  have hM : 1 ≤ M := hp.1
  rw [qhfmRun_totalOps, hmsg M]
  have hmn : M * n ≤ M * (n * m) := by
    calc M * n = M * (n * 1) := by ring
      _ ≤ M * (n * m) := Nat.mul_le_mul_left M (Nat.mul_le_mul_left n hm)
  have hbound : qhfmTotalOps M n ≤ 57 * (M * (n * m)) := by
    unfold qhfmTotalOps
    have h1 : 25 * n ≤ 25 * (M * n) := by
      have := Nat.mul_le_mul_right n hM
      linarith
    linarith
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hbound

/-- Fixed-`m` operational space complexity is `O(L)` where `L = n * m`, proved directly for
`(qhfmRun n m l θ₀ θ₁ α (msg n)).peakSpace` (`main.tex:531`). -/
theorem qhfmSpace_fixed_m_isBigO_L (m : ℕ) (hm : 0 < m) (l : ℕ) (θ₀ θ₁ α : ℝ)
    (msg : ℕ → List Bool) :
    (fun n : ℕ ↦ ((qhfmRun n m l θ₀ θ₁ α (msg n)).peakSpace : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ ((n * m : ℕ) : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 30 ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
  have hpeak := qhfmRun_peakSpace_le n m l θ₀ θ₁ α (msg n)
  have hnm : n ≤ n * m := Nat.le_mul_of_pos_right n hm
  have hbound : (qhfmRun n m l θ₀ θ₁ α (msg n)).peakSpace ≤ 30 * (n * m) := by omega
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hbound

/-! ### Section 5.2: Operational Johnson-graph `J(n, 1)` scheme and comparison -/

/-- Adjacency relation on the Johnson graph `J(n, 1)` with `n` singleton vertices: two
distinct nodes `x ≠ y` are adjacent (`main.tex:536`). -/
def johnsonAdj (n : ℕ) (x y : Fin n) : Prop := x ≠ y

/-- Ordered list of all `n - 1` neighbors of node `x` in `J(n, 1)` (`main.tex:536`). -/
def johnsonNeighbors (n : ℕ) (x : Fin n) : List (Fin n) :=
  (List.finRange n).filter (· ≠ x)

/-- `johnsonNeighbors n x` has no duplicates. -/
theorem johnsonNeighbors_nodup (n : ℕ) (x : Fin n) : (johnsonNeighbors n x).Nodup :=
  (List.nodup_finRange n).filter _

/-- Membership in `johnsonNeighbors n x` characterizes `J(n, 1)` adjacency `y ≠ x`. -/
theorem mem_johnsonNeighbors (n : ℕ) (x y : Fin n) :
    y ∈ johnsonNeighbors n x ↔ johnsonAdj n x y := by
  simp [johnsonNeighbors, johnsonAdj, List.mem_filter, List.mem_finRange, ne_comm]

/-- Finset view of `johnsonNeighbors n x` is `Finset.univ.erase x`. -/
theorem toFinset_johnsonNeighbors (n : ℕ) (x : Fin n) :
    (johnsonNeighbors n x).toFinset = Finset.univ.erase x := by
  ext y
  simp [mem_johnsonNeighbors, johnsonAdj, ne_comm]

/-- Every vertex in `J(n, 1)` has degree `n - 1` (`main.tex:536`). -/
theorem length_johnsonNeighbors (n : ℕ) (x : Fin n) :
    (johnsonNeighbors n x).length = n - 1 := by
  rw [← List.toFinset_card_of_nodup (johnsonNeighbors_nodup n x), toFinset_johnsonNeighbors,
    Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_fin]

/-- One-step amplitude update on `J(n, 1)`: each node `x` takes a linear combination of the
amplitudes at the remaining `n - 1` nodes `y ∈ N_{J(n,1)}(x)` (`main.tex:536, 538`). -/
def johnsonStep {n : ℕ} (W : Bool → Fin n → Fin n → ℝ) (b : Bool)
    (A : Fin n → ℝ) (x : Fin n) : ℝ :=
  ∑ y ∈ Finset.univ.erase x, W b x y * A y

/-- `M`-step message-controlled amplitude evolution on `J(n, 1)`. -/
def johnsonWalk {n : ℕ} (W : Bool → Fin n → Fin n → ℝ) (init : Fin n → ℝ)
    (msg : List Bool) : Fin n → ℝ :=
  msg.foldl (fun A b ↦ johnsonStep W b A) init

/-- Counted initialization of `n` node amplitudes for the `J(n, 1)` scheme. -/
def johnsonInitRun (n : ℕ) (init : Fin n → ℝ) : ArithRun (Fin n → ℝ) :=
  ArithRun.mapVal (fun _ ↦ init)
    (ArithRun.mapList (fun x : Fin n ↦ ArithRun.assign (init x)) (List.finRange n))

/-- `johnsonInitRun` outputs `init`, incurs `n` assignments, and uses `n` scalar cells. -/
theorem johnsonInitRun_spec (n : ℕ) (init : Fin n → ℝ) :
    (johnsonInitRun n init).val = init ∧
      (johnsonInitRun n init).cost = ⟨0, 0, n, 0⟩ ∧
      (johnsonInitRun n init).retSpace = n ∧
      (johnsonInitRun n init).peakSpace = n := by
  refine ⟨rfl, ?_, ?_⟩
  · unfold johnsonInitRun
    simp only [ArithRun.mapVal]
    rw [ArithRun.mapList_cost_uniform _ ⟨0, 0, 1, 0⟩ (fun _ ↦ rfl)]
    simp
  · unfold johnsonInitRun
    simp only [ArithRun.mapVal]
    have hs := ArithRun.mapList_space_uniform
      (fun x : Fin n ↦ ArithRun.assign (init x)) 1 1 le_rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
      (List.finRange n)
    rcases hs with ⟨hret, hpeak⟩
    simp only [List.length_finRange] at hret hpeak
    refine ⟨by simpa using hret, ?_⟩
    rw [hpeak]
    cases n with
    | zero => simp
    | succ k => simp

/-- Counted neighbor-sum accumulator across a neighbor list `ys` in `J(n, 1)`. -/
def johnsonNodeAccRun {n : ℕ} (w : Fin n → ℝ) (A : Fin n → ℝ) :
    List (Fin n) → ArithRun ℝ → ArithRun ℝ
  | [], r => r
  | y :: ys, r =>
    johnsonNodeAccRun w A ys
      (ArithRun.bind r fun acc ↦
        ArithRun.bind (ArithRun.mul (w y) (A y)) fun prod ↦
          ArithRun.add acc prod)

private theorem johnsonNodeAccRun_val {n : ℕ} (w A : Fin n → ℝ)
    (ys : List (Fin n)) (r : ArithRun ℝ) :
    (johnsonNodeAccRun w A ys r).val = r.val + (ys.map fun y ↦ w y * A y).sum := by
  induction ys generalizing r with
  | nil => simp [johnsonNodeAccRun]
  | cons y ys ih =>
    simp only [johnsonNodeAccRun, ih, ArithRun.bind, ArithRun.mul, ArithRun.add,
      List.map_cons, List.sum_cons]
    ring

private theorem johnsonNodeAccRun_cost {n : ℕ} (w A : Fin n → ℝ)
    (ys : List (Fin n)) (r : ArithRun ℝ) :
    (johnsonNodeAccRun w A ys r).cost =
      ArithCost.add r.cost ⟨ys.length, ys.length, 0, 0⟩ := by
  induction ys generalizing r with
  | nil =>
    simp only [johnsonNodeAccRun, List.length_nil, ArithCost.add, add_zero]
  | cons y ys ih =>
    simp only [johnsonNodeAccRun, ih, ArithRun.bind, ArithRun.mul, ArithRun.add,
      ArithCost.add, List.length_cons]
    ext <;> ring

private theorem johnsonNodeAccRun_space {n : ℕ} (w A : Fin n → ℝ)
    (ys : List (Fin n)) (r : ArithRun ℝ)
    (hret : r.retSpace = 1) (hpeak : r.peakSpace ≤ 3) :
    (johnsonNodeAccRun w A ys r).retSpace = 1 ∧
      (johnsonNodeAccRun w A ys r).peakSpace ≤ 3 := by
  induction ys generalizing r with
  | nil => exact ⟨hret, hpeak⟩
  | cons y ys ih =>
    apply ih
    · simp [ArithRun.bind, ArithRun.mul, ArithRun.add]
    · simp [ArithRun.bind, ArithRun.mul, ArithRun.add, hret]
      omega

/-- Counted one-node update in `J(n, 1)` summing over all `n - 1` adjacent nodes
(`main.tex:536`). -/
def johnsonNodeStepRun {n : ℕ} (W : Bool → Fin n → Fin n → ℝ) (b : Bool)
    (A : Fin n → ℝ) (x : Fin n) : ArithRun ℝ :=
  ArithRun.bind
    (johnsonNodeAccRun (W b x) A (johnsonNeighbors n x) (ArithRun.pureWithSpace 1 0))
    ArithRun.assign

/-- `johnsonNodeStepRun` computes `johnsonStep W b A x` using `n - 1` multiplications,
`n - 1` additions, `1` assignment, `1` output cell, and `≤ 4` peak cells. -/
theorem johnsonNodeStepRun_spec {n : ℕ} (W : Bool → Fin n → Fin n → ℝ) (b : Bool)
    (A : Fin n → ℝ) (x : Fin n) :
    (johnsonNodeStepRun W b A x).val = johnsonStep W b A x ∧
      (johnsonNodeStepRun W b A x).cost = ⟨n - 1, n - 1, 1, 0⟩ ∧
      (johnsonNodeStepRun W b A x).retSpace = 1 ∧
      (johnsonNodeStepRun W b A x).peakSpace ≤ 4 := by
  unfold johnsonNodeStepRun johnsonStep
  have hval := johnsonNodeAccRun_val (W b x) A (johnsonNeighbors n x) (ArithRun.pureWithSpace 1 0)
  have hcost := johnsonNodeAccRun_cost (W b x) A (johnsonNeighbors n x) (ArithRun.pureWithSpace 1 0)
  have hspace := johnsonNodeAccRun_space (W b x) A (johnsonNeighbors n x)
    (ArithRun.pureWithSpace 1 0) rfl (by simp [ArithRun.pureWithSpace])
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [ArithRun.bind, ArithRun.assign]
    rw [hval]
    simp only [ArithRun.pureWithSpace, zero_add]
    rw [← toFinset_johnsonNeighbors n x]
    exact (List.sum_toFinset _ (johnsonNeighbors_nodup n x)).symm
  · simp only [ArithRun.bind, ArithRun.assign]
    rw [hcost]
    simp only [ArithRun.pureWithSpace, ArithCost.add, ArithCost.zero, zero_add,
      length_johnsonNeighbors]
    ext <;> simp
  · simp [ArithRun.bind, ArithRun.assign]
  · simp only [ArithRun.bind, ArithRun.assign]
    omega

private theorem mapList_peakSpace_le {α β : Type*} (f : α → ArithRun β) (s p : ℕ)
    (hs : ∀ a, (f a).retSpace = s) (hp : ∀ a, (f a).peakSpace ≤ p) (l : List α) :
    (ArithRun.mapList f l).retSpace = l.length * s ∧
      (ArithRun.mapList f l).peakSpace ≤ l.length * s + p := by
  induction l with
  | nil => simp [ArithRun.mapList, ArithRun.pure]
  | cons a l ih =>
    rcases ih with ⟨ihret, ihpeak⟩
    simp only [ArithRun.mapList, hs a, ihret, List.length_cons]
    refine ⟨by ring, max_le (le_trans (hp a) (by omega)) ?_⟩
    have : s + (l.length * s + p) = (l.length + 1) * s + p := by ring
    omega

/-- Counted full-graph step across all `n` vertices of `J(n, 1)` (`main.tex:536, 538`). -/
def johnsonStepRun {n : ℕ} (W : Bool → Fin n → Fin n → ℝ) (b : Bool)
    (A : Fin n → ℝ) : ArithRun (Fin n → ℝ) :=
  ArithRun.mapVal (fun vals (x : Fin n) ↦ vals.getD x.val 0)
    (ArithRun.mapList (fun x : Fin n ↦ johnsonNodeStepRun W b A x) (List.finRange n))

/-- `johnsonStepRun` computes `johnsonStep W b A`, incurs `n * (n - 1)` multiplications,
`n * (n - 1)` additions, and `n` assignments, and retains `n` cells. -/
theorem johnsonStepRun_spec {n : ℕ} (W : Bool → Fin n → Fin n → ℝ) (b : Bool)
    (A : Fin n → ℝ) :
    (johnsonStepRun W b A).val = johnsonStep W b A ∧
      (johnsonStepRun W b A).cost = ⟨n * (n - 1), n * (n - 1), n, 0⟩ ∧
      (johnsonStepRun W b A).retSpace = n := by
  refine ⟨?_, ?_, ?_⟩
  · funext x
    unfold johnsonStepRun
    simp only [ArithRun.mapVal, ArithRun.mapList_val]
    have hxlt : x.val < n := x.isLt
    have hlen : ((List.finRange n).map fun y : Fin n ↦ (johnsonNodeStepRun W b A y).val).length =
        n := by simp
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    simp only [List.getElem_map, List.getElem_finRange]
    exact (johnsonNodeStepRun_spec W b A ⟨x.val, hxlt⟩).1
  · unfold johnsonStepRun
    simp only [ArithRun.mapVal]
    rw [ArithRun.mapList_cost_uniform _ ⟨n - 1, n - 1, 1, 0⟩
      (fun x ↦ (johnsonNodeStepRun_spec W b A x).2.1)]
    simp
  · unfold johnsonStepRun
    simp only [ArithRun.mapVal]
    have hs := mapList_peakSpace_le (fun x : Fin n ↦ johnsonNodeStepRun W b A x) 1 4
      (fun x ↦ (johnsonNodeStepRun_spec W b A x).2.2.1)
      (fun x ↦ (johnsonNodeStepRun_spec W b A x).2.2.2)
      (List.finRange n)
    simpa using hs.1

private theorem johnsonStepRun_peakSpace_le {n : ℕ} (W : Bool → Fin n → Fin n → ℝ) (b : Bool)
    (A : Fin n → ℝ) :
    (johnsonStepRun W b A).peakSpace ≤ n + 4 := by
  unfold johnsonStepRun
  simp only [ArithRun.mapVal]
  have hs := mapList_peakSpace_le (fun x : Fin n ↦ johnsonNodeStepRun W b A x) 1 4
    (fun x ↦ (johnsonNodeStepRun_spec W b A x).2.2.1)
    (fun x ↦ (johnsonNodeStepRun_spec W b A x).2.2.2)
    (List.finRange n)
  simpa using hs.2

/-- Counted `M`-step message-controlled walk on the Johnson graph `J(n, 1)` (`main.tex:538`). -/
def johnsonWalkRun (n : ℕ) (W : Bool → Fin n → Fin n → ℝ) (init : Fin n → ℝ)
    (msg : List Bool) : ArithRun (Fin n → ℝ) :=
  msg.foldl (fun r b ↦ ArithRun.bind r fun A ↦ johnsonStepRun W b A) (johnsonInitRun n init)

/-- Exact value, operation counts, and `O(n)` operational space of `johnsonWalkRun`. -/
theorem johnsonWalkRun_spec (n : ℕ) (W : Bool → Fin n → Fin n → ℝ) (init : Fin n → ℝ)
    (msg : List Bool) :
    (johnsonWalkRun n W init msg).val = johnsonWalk W init msg ∧
      (johnsonWalkRun n W init msg).cost =
        ⟨msg.length * (n * (n - 1)), msg.length * (n * (n - 1)), (msg.length + 1) * n, 0⟩ ∧
      (johnsonWalkRun n W init msg).retSpace = n ∧
      (johnsonWalkRun n W init msg).peakSpace ≤ 2 * n + 4 := by
  induction msg using List.reverseRecOn with
  | nil =>
    simp only [johnsonWalkRun, johnsonWalk, List.foldl_nil, List.length_nil, zero_mul, zero_add,
      one_mul]
    have hinit := johnsonInitRun_spec n init
    exact ⟨hinit.1, hinit.2.1, hinit.2.2.1, by omega⟩
  | append_singleton xs b ih =>
    rcases ih with ⟨ihval, ihcost, ihret, ihpeak⟩
    simp only [johnsonWalkRun, johnsonWalk, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.length_append, List.length_singleton]
    have hstep := johnsonStepRun_spec W b (johnsonWalkRun n W init xs).val
    have hstep_peak := johnsonStepRun_peakSpace_le W b (johnsonWalkRun n W init xs).val
    change (ArithRun.bind (johnsonWalkRun n W init xs) fun A ↦ johnsonStepRun W b A).val = _ ∧
      (ArithRun.bind (johnsonWalkRun n W init xs) fun A ↦ johnsonStepRun W b A).cost = _ ∧
      (ArithRun.bind (johnsonWalkRun n W init xs) fun A ↦ johnsonStepRun W b A).retSpace = _ ∧
      (ArithRun.bind (johnsonWalkRun n W init xs) fun A ↦ johnsonStepRun W b A).peakSpace ≤ _
    simp only [ArithRun.bind]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hstep.1, ihval]
      rfl
    · rw [ihcost, hstep.2.1]
      simp only [ArithCost.add]
      ext <;> ring
    · exact hstep.2.2
    · rw [ihret]
      exact max_le ihpeak (by omega)

/-- Counted digest block extraction from one node amplitude in `J(n, 1)`: squaring (`p_x`),
scaling by `10^l`, and `floorMod` (`main.tex:538`). -/
noncomputable def johnsonBlockRun (m l : ℕ) (a : ℝ) : ArithRun (List Bool) :=
  ArithRun.bind (ArithRun.mul a a) fun p ↦
    ArithRun.bind (ArithRun.mul p ((10 : ℝ) ^ l)) fun scaled ↦
      ArithRun.mapVal (Cslib.BitString.binaryWord m) (ArithRun.floorMod scaled m)

/-- Full counted classical execution of the `J(n, 1)` Johnson-graph hash scheme (Cao18-195,
`main.tex:536-540`). -/
noncomputable def johnsonRun (n m l : ℕ) (W : Bool → Fin n → Fin n → ℝ)
    (init : Fin n → ℝ) (msg : List Bool) : ArithRun (List Bool) :=
  ArithRun.bind (johnsonWalkRun n W init msg) fun A ↦
    ArithRun.mapVal List.flatten
      (ArithRun.mapList (fun x : Fin n ↦ johnsonBlockRun m l (A x)) (List.finRange n))

/-- Exact value, operation counts, and `O(n)` operational space of `johnsonRun` (`main.tex:538`). -/
theorem johnsonRun_spec (n m l : ℕ) (W : Bool → Fin n → Fin n → ℝ)
    (init : Fin n → ℝ) (msg : List Bool) :
    (johnsonRun n m l W init msg).val =
        (List.finRange n).flatMap (fun x ↦
          Cslib.BitString.binaryWord m
            (Nat.floor ((johnsonWalk W init msg x) ^ 2 * (10 : ℝ) ^ l) % 2 ^ m)) ∧
      (johnsonRun n m l W init msg).cost =
        ⟨msg.length * (n * (n - 1)) + 2 * n,
         msg.length * (n * (n - 1)),
         (msg.length + 1) * n,
         n⟩ ∧
      (johnsonRun n m l W init msg).retSpace = n ∧
      (johnsonRun n m l W init msg).peakSpace ≤ 2 * n + 4 := by
  have hw := johnsonWalkRun_spec n W init msg
  have hblk_val : ∀ a : ℝ,
      (johnsonBlockRun m l a).val =
        Cslib.BitString.binaryWord m (Nat.floor (a ^ 2 * (10 : ℝ) ^ l) % 2 ^ m) := by
    intro a
    simp [johnsonBlockRun, ArithRun.bind, ArithRun.mapVal, ArithRun.mul, ArithRun.floorMod, sq]
  have hblk_cost : ∀ a : ℝ, (johnsonBlockRun m l a).cost = ⟨2, 0, 0, 1⟩ := by
    intro a
    simp [johnsonBlockRun, ArithRun.bind, ArithRun.mapVal, ArithRun.mul, ArithRun.floorMod,
      ArithCost.add]
  have hblk_space : ∀ a : ℝ,
      (johnsonBlockRun m l a).retSpace = 1 ∧ (johnsonBlockRun m l a).peakSpace = 3 := by
    intro a
    simp [johnsonBlockRun, ArithRun.bind, ArithRun.mapVal, ArithRun.mul, ArithRun.floorMod]
  unfold johnsonRun
  simp only [ArithRun.bind, ArithRun.mapVal, ArithRun.mapList_val, ArithCost.add]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.flatMap_def]
    congr 1
    refine List.map_congr_left fun x _ ↦ ?_
    simp [hblk_val, hw.1]
  · rw [ArithRun.mapList_cost_uniform _ ⟨2, 0, 0, 1⟩ (fun x ↦ hblk_cost _), hw.2.1]
    simp only [List.length_finRange]
    ext <;> ring
  · have hs := ArithRun.mapList_space_uniform
      (fun x : Fin n ↦ johnsonBlockRun m l ((johnsonWalkRun n W init msg).val x))
      1 3 (by norm_num) (fun x ↦ (hblk_space _).1) (fun x ↦ (hblk_space _).2)
      (List.finRange n)
    rcases hs with ⟨hret, hpeak⟩
    simp only [List.length_finRange, mul_one] at hret hpeak
    refine ⟨hret, max_le hw.2.2.2 ?_⟩
    rw [hw.2.2.1, hpeak]
    cases n with
    | zero => simp
    | succ k => simp; omega

/-- Exact total operation count of `johnsonRun` as a function of message length `M` and graph
size `n`. -/
def johnsonWalkOps (M n : ℕ) : ℕ :=
  2 * M * (n * (n - 1)) + (M + 1) * n + 3 * n

/-- `johnsonRun` incurs exact total operations `johnsonWalkOps msg.length n`. -/
theorem johnsonRun_totalOps (n m l : ℕ) (W : Bool → Fin n → Fin n → ℝ)
    (init : Fin n → ℝ) (msg : List Bool) :
    (johnsonRun n m l W init msg).cost.totalOps = johnsonWalkOps msg.length n := by
  rw [(johnsonRun_spec n m l W init msg).2.1]
  unfold ArithCost.totalOps johnsonWalkOps
  ring

/-- Time complexity of the `J(n, 1)` scheme is `O(M n²)` (`main.tex:538`). -/
theorem johnsonTime_isBigO_Mn2 (m l : ℕ) (W : ∀ n, Bool → Fin n → Fin n → ℝ)
    (init : ∀ n, Fin n → ℝ) (msg : ℕ → List Bool) (hmsg : ∀ M, (msg M).length = M) :
    (fun p : ℕ × ℕ ↦ ((johnsonRun p.2 m l (W p.2) (init p.2) (msg p.1)).cost.totalOps : ℝ))
      =O[Filter.atTop] (fun p : ℕ × ℕ ↦ ((p.1 * (p.2 * p.2) : ℕ) : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 7 ?_
  filter_upwards [Filter.eventually_ge_atTop ((1 : ℕ), (1 : ℕ))] with p hp
  rcases p with ⟨M, n⟩
  have hM : 1 ≤ M := hp.1
  have hn : 1 ≤ n := hp.2
  rw [johnsonRun_totalOps, hmsg M]
  have hbound : johnsonWalkOps M n ≤ 7 * (M * (n * n)) := by
    unfold johnsonWalkOps
    have h1 : M * (n * (n - 1)) ≤ M * (n * n) :=
      Nat.mul_le_mul_left M (Nat.mul_le_mul_left n (Nat.sub_le n 1))
    have h2 : n ≤ M * (n * n) := by
      calc n = 1 * (1 * n) := by ring
        _ ≤ M * (n * n) := Nat.mul_le_mul hM (Nat.mul_le_mul_right n hn)
    have h3 : M * n ≤ M * (n * n) :=
      Nat.mul_le_mul_left M (Nat.le_mul_of_pos_left n hn)
    nlinarith
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hbound

/-- Operational space complexity of the `J(n, 1)` scheme is `O(n)` (`main.tex:538`). -/
theorem johnsonSpace_isBigO_n (m l : ℕ) (W : ∀ n, Bool → Fin n → Fin n → ℝ)
    (init : ∀ n, Fin n → ℝ) (msg : ℕ → List Bool) :
    (fun n : ℕ ↦ ((johnsonRun n m l (W n) (init n) (msg n)).peakSpace : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 6 ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
  have hpeak := (johnsonRun_spec n m l (W n) (init n) (msg n)).2.2.2
  have hbound : (johnsonRun n m l (W n) (init n) (msg n)).peakSpace ≤ 6 * n := by omega
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hbound

/-- Comparison with Cao18-195 (`main.tex:538-540`): for any fixed message length `M ≥ 1`,
QHFM's operational operation count is strictly `o(M n²)` relative to the `J(n, 1)` Johnson-graph
scheme `johnsonRun` as `n → ∞`. -/
theorem qhfmRun_time_isLittleO_johnsonRun_fixed_M (M : ℕ) (hM : 0 < M) (m l : ℕ)
    (θ₀ θ₁ α : ℝ) (W : ∀ n, Bool → Fin n → Fin n → ℝ) (init : ∀ n, Fin n → ℝ)
    (msg : ℕ → List Bool) (hmsg : ∀ n, (msg n).length = M) :
    (fun n : ℕ ↦ ((qhfmRun n m l θ₀ θ₁ α (msg n)).cost.totalOps : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ ((johnsonRun n m l (W n) (init n) (msg n)).cost.totalOps : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((57 : ℝ) / c)
  filter_upwards [Filter.eventually_ge_atTop (max N₀ 2)] with n hn
  have hn2 : 2 ≤ n := le_trans (le_max_right N₀ 2) hn
  have hnN : N₀ ≤ n := le_trans (le_max_left N₀ 2) hn
  have hM_pos : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have h57 : (57 : ℝ) < c * (n : ℝ) := by
    have hlt : (57 : ℝ) / c < (n : ℝ) := lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hnN)
    have hlt' := (div_lt_iff₀ hc).mp hlt
    linarith
  rw [qhfmRun_totalOps, johnsonRun_totalOps, hmsg n]
  have hleft : (qhfmTotalOps M n : ℝ) ≤ 57 * ((M : ℝ) * (n : ℝ)) := by
    unfold qhfmTotalOps
    push_cast
    nlinarith
  have hright_nat : M * n * n ≤ johnsonWalkOps M n := by
    unfold johnsonWalkOps
    have h2 : n ≤ 2 * (n - 1) := by omega
    calc M * n * n = M * (n * n) := by ring
      _ ≤ M * (n * (2 * (n - 1))) := Nat.mul_le_mul_left M (Nat.mul_le_mul_left n h2)
      _ = 2 * M * (n * (n - 1)) := by ring
      _ ≤ 2 * M * (n * (n - 1)) + (M + 1) * n + 3 * n := by omega
  have hright : (M : ℝ) * (n : ℝ) * (n : ℝ) ≤ (johnsonWalkOps M n : ℝ) := by
    exact_mod_cast hright_nat
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hMn : 0 ≤ (M : ℝ) * (n : ℝ) := by positivity
  calc (qhfmTotalOps M n : ℝ)
      ≤ 57 * ((M : ℝ) * (n : ℝ)) := hleft
    _ ≤ (c * (n : ℝ)) * ((M : ℝ) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_of_lt h57) hMn
    _ = c * ((M : ℝ) * (n : ℝ) * (n : ℝ)) := by ring
    _ ≤ c * (johnsonWalkOps M n : ℝ) :=
        mul_le_mul_of_nonneg_left hright (le_of_lt hc)

/-- Comparison with Cao18-195 (`main.tex:538-540`) stated in terms of `qhfmTotalOps` and
`johnsonWalkOps` (both proved equal to the operational counts of `qhfmRun` and `johnsonRun`). -/
theorem qhfmTime_isLittleO_johnsonTime_fixed_M (M : ℕ) (hM : 0 < M) :
    (fun n : ℕ ↦ (qhfmTotalOps M n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ (johnsonWalkOps M n : ℝ)) := by
  have h := qhfmRun_time_isLittleO_johnsonRun_fixed_M M hM 8 8 0 0 0
    (fun _ _ _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ List.replicate M false)
    (fun _ ↦ List.length_replicate)
  simpa only [qhfmRun_totalOps, johnsonRun_totalOps, List.length_replicate] using h

/-- End-to-end non-degenerate intended-domain witness on Table 1's `QHFM-195` (`n = 15, m = 13,
l = 8, θ₀ = π/4, θ₁ = π/3, α = π/4`) with alternating 3-bit message `[false, true, false]`. -/
theorem qhfm_end_to_end_witness :
    let msg : List Bool := [false, true, false]
    (qhfmRun 15 13 8 (Real.pi / 4) (Real.pi / 3) (Real.pi / 4) msg).val = qhfm195.hash msg ∧
    (qhfm195.hash msg).length = 195 ∧
    (qhfmRun 15 13 8 (Real.pi / 4) (Real.pi / 3) (Real.pi / 4) msg).cost =
      ⟨855, 465, 480, 15⟩ ∧
    (qhfmRun 15 13 8 (Real.pi / 4) (Real.pi / 3) (Real.pi / 4) msg).peakSpace ≤ 254 ∧
    ‖finalState 15 (Real.pi / 4) (Real.pi / 3) (Real.pi / 4) msg‖ = 1 ∧
    ∑ x : ZMod 15, nodeProb 15 (Real.pi / 4) (Real.pi / 3) (Real.pi / 4) msg x = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [qhfm195_hash_eq]
    exact qhfmRun_val 15 13 8 (Real.pi / 4) (Real.pi / 3) (Real.pi / 4) [false, true, false]
  · exact (table1_digest_lengths [false, true, false]).2.2.2.2.1
  · simpa using
      qhfmRun_cost 15 13 8 (Real.pi / 4) (Real.pi / 3) (Real.pi / 4) [false, true, false]
  · exact qhfmRun_peakSpace_le 15 13 8 (Real.pi / 4) (Real.pi / 3) (Real.pi / 4)
      [false, true, false]
  · exact norm_finalState 15 (Real.pi / 4) (Real.pi / 3) (Real.pi / 4) [false, true, false]
  · exact sum_nodeProb 15 (Real.pi / 4) (Real.pi / 3) (Real.pi / 4) [false, true, false]

end Papers.arxiv_2105_14788
