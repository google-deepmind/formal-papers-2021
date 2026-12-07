module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jochen Schmid and Miltiadis Poursanidis, "Approximate solutions of convex semi-infinite
optimization problems in finitely many iterations", arXiv:2105.08417,
https://arxiv.org/abs/2105.08417. Original paper copyright (c) 2021 Jochen Schmid and
Miltiadis Poursanidis, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2105_08417.CoreAlgorithm

/-!
# Simultaneous Adaptive Discretization Algorithm: Finite Termination and Approximate Solutions

Formalization of Section 5 of Jochen Schmid and Miltiadis Poursanidis, *Approximate solutions of
convex semi-infinite optimization problems in finitely many iterations* (`arXiv:2105.08417`),
built over `Papers.arxiv_2105_08417.CoreAlgorithm`:

1. **Simultaneous adaptive discretization execution traces
   (`Papers.arxiv_2105_08417.IsSimultAlgoTrace`)**:
   execution traces running the `ε = 0` discretization `(YCheck, xCheck, yCheck, iCheck)` in
   parallel with the `εSeq k`-restricted discretization `(YHat, xHat, yHat, iHat)` under
   geometric margin reduction `εSeq k / r`, retention tolerance `ρ : WithTop ℝ≥0`, and objective
   gap tolerance `δStar`, together with unfolding, projection, positivity, and antitonicity APIs.
2. **Finite termination at a `δ`-approximate solution
   (`Papers.arxiv_2105_08417.simultAlgo_terminates_approxSol`,
   `Papers.arxiv_2105_08417.exists_isSimultAlgoTrace`)**:
   under strict convexity, valid algorithm parameters, strict feasibility, `0 < δ`, `0 < ε₀`,
   `1 < r`, and `⨆ k : ℕ, δBar k < δ / 2`, every simultaneous algorithm trace with termination
   tolerance `δ / 2` terminates at a finite index `kStar` with `xHat kStar` a `δ`-approximate
   solution of the nominal SIP; moreover, a terminating trace exists for every valid input
   configuration, illustrated on a concrete quadratic SIP on `[0, 2]`.

## Main declarations

- `Papers.arxiv_2105_08417.IsSimultAlgoTrace`, `Papers.arxiv_2105_08417.isSimultAlgoTrace_def`,
  `Papers.arxiv_2105_08417.isSimultAlgoTrace_iff`,
  `Papers.arxiv_2105_08417.IsSimultAlgoTrace.εSeq_zero`,
  `Papers.arxiv_2105_08417.IsSimultAlgoTrace.yCheck_zero`,
  `Papers.arxiv_2105_08417.IsSimultAlgoTrace.yHat_zero`,
  `Papers.arxiv_2105_08417.IsSimultAlgoTrace.checkApproxSol`,
  `Papers.arxiv_2105_08417.IsSimultAlgoTrace.checkAuxMax`,
  `Papers.arxiv_2105_08417.IsSimultAlgoTrace.iCheck_max`,
  `Papers.arxiv_2105_08417.IsSimultAlgoTrace.step_cases`,
  `Papers.arxiv_2105_08417.IsSimultAlgoTrace.term_cond`,
  `Papers.arxiv_2105_08417.IsSimultAlgoTrace.εSeq_nonneg`,
  `Papers.arxiv_2105_08417.IsSimultAlgoTrace.εSeq_pos`,
  `Papers.arxiv_2105_08417.IsSimultAlgoTrace.εSeq_succ_le`,
  `Papers.arxiv_2105_08417.IsSimultAlgoTrace.εSeq_antitone`,
  `Papers.arxiv_2105_08417.IsSimultAlgoTrace.antitoneOn_εSeq`,
  `Papers.arxiv_2105_08417.IsSimultAlgoTrace.εSeq_antitone_of_eq_top`.
- `Papers.arxiv_2105_08417.simultAlgo_terminates_approxSol`,
  `Papers.arxiv_2105_08417.exists_isSimultAlgoTrace`,
  `Papers.arxiv_2105_08417.exists_isSimultAlgoTrace_witness`.

## Source correspondence

Anchored to `main.tex` (Section 5, `arXiv:2105.08417v2`):
- Algorithm 5.1: `Papers.arxiv_2105_08417.IsSimultAlgoTrace`,
  `Papers.arxiv_2105_08417.IsSimultAlgoTrace.εSeq_pos`,
  `Papers.arxiv_2105_08417.IsSimultAlgoTrace.εSeq_antitone`.
- Theorem 5.2: `Papers.arxiv_2105_08417.simultAlgo_terminates_approxSol`,
  `Papers.arxiv_2105_08417.exists_isSimultAlgoTrace`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped NNReal

open PaperLib.Optimization

namespace Papers.arxiv_2105_08417

/-! ### 1. Simultaneous Algorithm Execution Traces and Margin Sequence API -/

section SimultaneousAlgorithmDefs

/-- Execution trace of the simultaneous adaptive discretization algorithm up to stopping index
`kEnd : ℕ∞`, coupling an unperturbed (`ε = 0`) core discretization sequence
`(YCheck, xCheck, yCheck, iCheck)` with an `εSeq k`-restricted discretization sequence
`(YHat, xHat, yHat, iHat)` under restriction ratio `r`, initial margin `ε₀`, and termination
objective gap tolerance `δStar`. -/
@[expose]
def IsSimultAlgoTrace {E Y I : Type*} (X : Set E) (f : E → ℝ) (g : I → E → Y → ℝ)
    (ρ : WithTop ℝ≥0) (r ε₀ δStar : ℝ) (δBar : ℕ → ℝ) (δUnder : ℕ → I → ℝ)
    (YCheck₀ YHat₀ : Finset Y) (xCheck xHat : ℕ → E) (yCheck yHat : ℕ → I → Y)
    (iCheck iHat : ℕ → I) (εSeq : ℕ → ℝ) (YCheck YHat : ℕ → Finset Y)
    (kEnd : ℕ∞) : Prop :=
  εSeq 0 = ε₀ ∧ YCheck 0 = YCheck₀ ∧ YHat 0 = YHat₀ ∧
    ∀ k : ℕ, (k : ℕ∞) ≤ kEnd →
      IsSipApproxSol X f g 0 (YCheck k : Set Y) (δBar k) (xCheck k) ∧
        (∀ i, IsAuxApproxMax g Set.univ i (xCheck k) (δUnder k i) (yCheck k i)) ∧
        (∀ i, g i (xCheck k) (yCheck k i) ≤ g (iCheck k) (xCheck k) (yCheck k (iCheck k))) ∧
        ((k : ℕ∞) < kEnd →
          (sipFeasibleSet X g (εSeq k) (YHat k : Set Y) = ∅ ∧
              εSeq (k + 1) = εSeq k / r ∧ YCheck (k + 1) = YCheck k ∧ YHat (k + 1) = YHat k) ∨
            ((sipFeasibleSet X g (εSeq k) (YHat k : Set Y)).Nonempty ∧
              IsSipApproxSol X f g (εSeq k) (YHat k : Set Y) (δBar k) (xHat k) ∧
              (∀ i, IsAuxApproxMax g Set.univ i (xHat k) (δUnder k i) (yHat k i)) ∧
              (∀ i, g i (xHat k) (yHat k i) ≤ g (iHat k) (xHat k) (yHat k (iHat k))) ∧
              f (xCheck k) + δStar < f (xHat k) ∧
              εSeq (k + 1) = εSeq k / r ∧ YHat (k + 1) = YHat k ∧
              YCheck (k + 1) =
                (let _ := Classical.decEq Y;
                  coreRetainSet g 0 ρ (xCheck k) (YCheck k) ∪ {yCheck k (iCheck k)})) ∨
            ((sipFeasibleSet X g (εSeq k) (YHat k : Set Y)).Nonempty ∧
              IsSipApproxSol X f g (εSeq k) (YHat k : Set Y) (δBar k) (xHat k) ∧
              (∀ i, IsAuxApproxMax g Set.univ i (xHat k) (δUnder k i) (yHat k i)) ∧
              (∀ i, g i (xHat k) (yHat k i) ≤ g (iHat k) (xHat k) (yHat k (iHat k))) ∧
              f (xHat k) ≤ f (xCheck k) + δStar ∧
              (∃ i, -(δUnder k i) < g i (xHat k) (yHat k i)) ∧
              εSeq (k + 1) = εSeq k ∧ YCheck (k + 1) = YCheck k ∧
              YHat (k + 1) =
                (let _ := Classical.decEq Y;
                  coreRetainSet g (εSeq k) ρ (xHat k) (YHat k) ∪ {yHat k (iHat k)}))) ∧
        ((k : ℕ∞) = kEnd →
          (sipFeasibleSet X g (εSeq k) (YHat k : Set Y)).Nonempty ∧
            IsSipApproxSol X f g (εSeq k) (YHat k : Set Y) (δBar k) (xHat k) ∧
            (∀ i, IsAuxApproxMax g Set.univ i (xHat k) (δUnder k i) (yHat k i)) ∧
            (∀ i, g i (xHat k) (yHat k i) ≤ g (iHat k) (xHat k) (yHat k (iHat k))) ∧
            f (xHat k) ≤ f (xCheck k) + δStar ∧
            (∀ i, g i (xHat k) (yHat k i) ≤ -(δUnder k i)))

/-- Definitional expansion of `Papers.arxiv_2105_08417.IsSimultAlgoTrace`. -/
theorem isSimultAlgoTrace_def {E Y I : Type*} (X : Set E) (f : E → ℝ) (g : I → E → Y → ℝ)
    (ρ : WithTop ℝ≥0) (r ε₀ δStar : ℝ) (δBar : ℕ → ℝ) (δUnder : ℕ → I → ℝ)
    (YCheck₀ YHat₀ : Finset Y) (xCheck xHat : ℕ → E) (yCheck yHat : ℕ → I → Y)
    (iCheck iHat : ℕ → I) (εSeq : ℕ → ℝ) (YCheck YHat : ℕ → Finset Y) (kEnd : ℕ∞) :
    IsSimultAlgoTrace X f g ρ r ε₀ δStar δBar δUnder YCheck₀ YHat₀ xCheck xHat yCheck yHat
        iCheck iHat εSeq YCheck YHat kEnd =
      (εSeq 0 = ε₀ ∧ YCheck 0 = YCheck₀ ∧ YHat 0 = YHat₀ ∧
        ∀ k : ℕ, (k : ℕ∞) ≤ kEnd →
          IsSipApproxSol X f g 0 (YCheck k : Set Y) (δBar k) (xCheck k) ∧
            (∀ i, IsAuxApproxMax g Set.univ i (xCheck k) (δUnder k i) (yCheck k i)) ∧
            (∀ i, g i (xCheck k) (yCheck k i) ≤ g (iCheck k) (xCheck k) (yCheck k (iCheck k))) ∧
            ((k : ℕ∞) < kEnd →
              (sipFeasibleSet X g (εSeq k) (YHat k : Set Y) = ∅ ∧
                  εSeq (k + 1) = εSeq k / r ∧ YCheck (k + 1) = YCheck k ∧
                  YHat (k + 1) = YHat k) ∨
                ((sipFeasibleSet X g (εSeq k) (YHat k : Set Y)).Nonempty ∧
                  IsSipApproxSol X f g (εSeq k) (YHat k : Set Y) (δBar k) (xHat k) ∧
                  (∀ i, IsAuxApproxMax g Set.univ i (xHat k) (δUnder k i) (yHat k i)) ∧
                  (∀ i, g i (xHat k) (yHat k i) ≤ g (iHat k) (xHat k) (yHat k (iHat k))) ∧
                  f (xCheck k) + δStar < f (xHat k) ∧
                  εSeq (k + 1) = εSeq k / r ∧ YHat (k + 1) = YHat k ∧
                  YCheck (k + 1) =
                    (let _ := Classical.decEq Y;
                      coreRetainSet g 0 ρ (xCheck k) (YCheck k) ∪ {yCheck k (iCheck k)})) ∨
                ((sipFeasibleSet X g (εSeq k) (YHat k : Set Y)).Nonempty ∧
                  IsSipApproxSol X f g (εSeq k) (YHat k : Set Y) (δBar k) (xHat k) ∧
                  (∀ i, IsAuxApproxMax g Set.univ i (xHat k) (δUnder k i) (yHat k i)) ∧
                  (∀ i, g i (xHat k) (yHat k i) ≤ g (iHat k) (xHat k) (yHat k (iHat k))) ∧
                  f (xHat k) ≤ f (xCheck k) + δStar ∧
                  (∃ i, -(δUnder k i) < g i (xHat k) (yHat k i)) ∧
                  εSeq (k + 1) = εSeq k ∧ YCheck (k + 1) = YCheck k ∧
                  YHat (k + 1) =
                    (let _ := Classical.decEq Y;
                      coreRetainSet g (εSeq k) ρ (xHat k) (YHat k) ∪ {yHat k (iHat k)}))) ∧
            ((k : ℕ∞) = kEnd →
              (sipFeasibleSet X g (εSeq k) (YHat k : Set Y)).Nonempty ∧
                IsSipApproxSol X f g (εSeq k) (YHat k : Set Y) (δBar k) (xHat k) ∧
                (∀ i, IsAuxApproxMax g Set.univ i (xHat k) (δUnder k i) (yHat k i)) ∧
                (∀ i, g i (xHat k) (yHat k i) ≤ g (iHat k) (xHat k) (yHat k (iHat k))) ∧
                f (xHat k) ≤ f (xCheck k) + δStar ∧
                (∀ i, g i (xHat k) (yHat k i) ≤ -(δUnder k i)))) := rfl

/-- Characterization of `Papers.arxiv_2105_08417.IsSimultAlgoTrace`. -/
@[simp, grind =]
theorem isSimultAlgoTrace_iff {E Y I : Type*} {X : Set E} {f : E → ℝ} {g : I → E → Y → ℝ}
    {ρ : WithTop ℝ≥0} {r ε₀ δStar : ℝ} {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ}
    {YCheck₀ YHat₀ : Finset Y} {xCheck xHat : ℕ → E} {yCheck yHat : ℕ → I → Y}
    {iCheck iHat : ℕ → I} {εSeq : ℕ → ℝ} {YCheck YHat : ℕ → Finset Y} {kEnd : ℕ∞} :
    IsSimultAlgoTrace X f g ρ r ε₀ δStar δBar δUnder YCheck₀ YHat₀ xCheck xHat yCheck yHat
        iCheck iHat εSeq YCheck YHat kEnd ↔
      εSeq 0 = ε₀ ∧ YCheck 0 = YCheck₀ ∧ YHat 0 = YHat₀ ∧
        ∀ k : ℕ, (k : ℕ∞) ≤ kEnd →
          IsSipApproxSol X f g 0 (YCheck k : Set Y) (δBar k) (xCheck k) ∧
            (∀ i, IsAuxApproxMax g Set.univ i (xCheck k) (δUnder k i) (yCheck k i)) ∧
            (∀ i, g i (xCheck k) (yCheck k i) ≤ g (iCheck k) (xCheck k) (yCheck k (iCheck k))) ∧
            ((k : ℕ∞) < kEnd →
              (sipFeasibleSet X g (εSeq k) (YHat k : Set Y) = ∅ ∧
                  εSeq (k + 1) = εSeq k / r ∧ YCheck (k + 1) = YCheck k ∧
                  YHat (k + 1) = YHat k) ∨
                ((sipFeasibleSet X g (εSeq k) (YHat k : Set Y)).Nonempty ∧
                  IsSipApproxSol X f g (εSeq k) (YHat k : Set Y) (δBar k) (xHat k) ∧
                  (∀ i, IsAuxApproxMax g Set.univ i (xHat k) (δUnder k i) (yHat k i)) ∧
                  (∀ i, g i (xHat k) (yHat k i) ≤ g (iHat k) (xHat k) (yHat k (iHat k))) ∧
                  f (xCheck k) + δStar < f (xHat k) ∧
                  εSeq (k + 1) = εSeq k / r ∧ YHat (k + 1) = YHat k ∧
                  YCheck (k + 1) =
                    (let _ := Classical.decEq Y;
                      coreRetainSet g 0 ρ (xCheck k) (YCheck k) ∪ {yCheck k (iCheck k)})) ∨
                ((sipFeasibleSet X g (εSeq k) (YHat k : Set Y)).Nonempty ∧
                  IsSipApproxSol X f g (εSeq k) (YHat k : Set Y) (δBar k) (xHat k) ∧
                  (∀ i, IsAuxApproxMax g Set.univ i (xHat k) (δUnder k i) (yHat k i)) ∧
                  (∀ i, g i (xHat k) (yHat k i) ≤ g (iHat k) (xHat k) (yHat k (iHat k))) ∧
                  f (xHat k) ≤ f (xCheck k) + δStar ∧
                  (∃ i, -(δUnder k i) < g i (xHat k) (yHat k i)) ∧
                  εSeq (k + 1) = εSeq k ∧ YCheck (k + 1) = YCheck k ∧
                  YHat (k + 1) =
                    (let _ := Classical.decEq Y;
                      coreRetainSet g (εSeq k) ρ (xHat k) (YHat k) ∪ {yHat k (iHat k)}))) ∧
            ((k : ℕ∞) = kEnd →
              (sipFeasibleSet X g (εSeq k) (YHat k : Set Y)).Nonempty ∧
                IsSipApproxSol X f g (εSeq k) (YHat k : Set Y) (δBar k) (xHat k) ∧
                (∀ i, IsAuxApproxMax g Set.univ i (xHat k) (δUnder k i) (yHat k i)) ∧
                (∀ i, g i (xHat k) (yHat k i) ≤ g (iHat k) (xHat k) (yHat k (iHat k))) ∧
                f (xHat k) ≤ f (xCheck k) + δStar ∧
                (∀ i, g i (xHat k) (yHat k i) ≤ -(δUnder k i))) :=
  Iff.rfl

section TraceAPI

variable {E Y I : Type*} {X : Set E} {f : E → ℝ} {g : I → E → Y → ℝ}
  {ρ : WithTop ℝ≥0} {r ε₀ δStar : ℝ} {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ}
  {YCheck₀ YHat₀ : Finset Y} {xCheck xHat : ℕ → E} {yCheck yHat : ℕ → I → Y}
  {iCheck iHat : ℕ → I} {εSeq : ℕ → ℝ} {YCheck YHat : ℕ → Finset Y} {kEnd : ℕ∞}

/-- Initial restriction margin `εSeq 0 = ε₀` of a simultaneous algorithm trace. -/
theorem IsSimultAlgoTrace.εSeq_zero
    (htrace : IsSimultAlgoTrace X f g ρ r ε₀ δStar δBar δUnder YCheck₀ YHat₀
      xCheck xHat yCheck yHat iCheck iHat εSeq YCheck YHat kEnd) : εSeq 0 = ε₀ :=
  htrace.1

/-- Initial nominal discretization `YCheck 0 = YCheck₀` of a simultaneous algorithm trace. -/
theorem IsSimultAlgoTrace.yCheck_zero
    (htrace : IsSimultAlgoTrace X f g ρ r ε₀ δStar δBar δUnder YCheck₀ YHat₀
      xCheck xHat yCheck yHat iCheck iHat εSeq YCheck YHat kEnd) : YCheck 0 = YCheck₀ :=
  htrace.2.1

/-- Initial restricted discretization `YHat 0 = YHat₀` of a simultaneous algorithm trace. -/
theorem IsSimultAlgoTrace.yHat_zero
    (htrace : IsSimultAlgoTrace X f g ρ r ε₀ δStar δBar δUnder YCheck₀ YHat₀
      xCheck xHat yCheck yHat iCheck iHat εSeq YCheck YHat kEnd) : YHat 0 = YHat₀ :=
  htrace.2.2.1

/-- Approximate nominal SIP solution property for `xCheck k` at step `k ≤ kEnd`. -/
theorem IsSimultAlgoTrace.checkApproxSol
    (htrace : IsSimultAlgoTrace X f g ρ r ε₀ δStar δBar δUnder YCheck₀ YHat₀
      xCheck xHat yCheck yHat iCheck iHat εSeq YCheck YHat kEnd)
    {k : ℕ} (hk : (k : ℕ∞) ≤ kEnd) :
    IsSipApproxSol X f g 0 (YCheck k : Set Y) (δBar k) (xCheck k) :=
  (htrace.2.2.2 k hk).1

/-- Auxiliary maximization property for `yCheck k i` at step `k ≤ kEnd`. -/
theorem IsSimultAlgoTrace.checkAuxMax
    (htrace : IsSimultAlgoTrace X f g ρ r ε₀ δStar δBar δUnder YCheck₀ YHat₀
      xCheck xHat yCheck yHat iCheck iHat εSeq YCheck YHat kEnd)
    {k : ℕ} (hk : (k : ℕ∞) ≤ kEnd) (i : I) :
    IsAuxApproxMax g Set.univ i (xCheck k) (δUnder k i) (yCheck k i) :=
  (htrace.2.2.2 k hk).2.1 i

/-- Strongest-violator index property for `iCheck k` at step `k ≤ kEnd`. -/
theorem IsSimultAlgoTrace.iCheck_max
    (htrace : IsSimultAlgoTrace X f g ρ r ε₀ δStar δBar δUnder YCheck₀ YHat₀
      xCheck xHat yCheck yHat iCheck iHat εSeq YCheck YHat kEnd)
    {k : ℕ} (hk : (k : ℕ∞) ≤ kEnd) (i : I) :
    g i (xCheck k) (yCheck k i) ≤ g (iCheck k) (xCheck k) (yCheck k (iCheck k)) :=
  (htrace.2.2.2 k hk).2.2.1 i

/-- Non-terminating transition disjunction (Cases 1–3) at step `k < kEnd`. -/
theorem IsSimultAlgoTrace.step_cases
    (htrace : IsSimultAlgoTrace X f g ρ r ε₀ δStar δBar δUnder YCheck₀ YHat₀
      xCheck xHat yCheck yHat iCheck iHat εSeq YCheck YHat kEnd)
    {k : ℕ} (hk : (k : ℕ∞) < kEnd) :
    (sipFeasibleSet X g (εSeq k) (YHat k : Set Y) = ∅ ∧
        εSeq (k + 1) = εSeq k / r ∧ YCheck (k + 1) = YCheck k ∧ YHat (k + 1) = YHat k) ∨
      ((sipFeasibleSet X g (εSeq k) (YHat k : Set Y)).Nonempty ∧
        IsSipApproxSol X f g (εSeq k) (YHat k : Set Y) (δBar k) (xHat k) ∧
        (∀ i, IsAuxApproxMax g Set.univ i (xHat k) (δUnder k i) (yHat k i)) ∧
        (∀ i, g i (xHat k) (yHat k i) ≤ g (iHat k) (xHat k) (yHat k (iHat k))) ∧
        f (xCheck k) + δStar < f (xHat k) ∧
        εSeq (k + 1) = εSeq k / r ∧ YHat (k + 1) = YHat k ∧
        YCheck (k + 1) =
          (let _ := Classical.decEq Y;
            coreRetainSet g 0 ρ (xCheck k) (YCheck k) ∪ {yCheck k (iCheck k)})) ∨
      ((sipFeasibleSet X g (εSeq k) (YHat k : Set Y)).Nonempty ∧
        IsSipApproxSol X f g (εSeq k) (YHat k : Set Y) (δBar k) (xHat k) ∧
        (∀ i, IsAuxApproxMax g Set.univ i (xHat k) (δUnder k i) (yHat k i)) ∧
        (∀ i, g i (xHat k) (yHat k i) ≤ g (iHat k) (xHat k) (yHat k (iHat k))) ∧
        f (xHat k) ≤ f (xCheck k) + δStar ∧
        (∃ i, -(δUnder k i) < g i (xHat k) (yHat k i)) ∧
        εSeq (k + 1) = εSeq k ∧ YCheck (k + 1) = YCheck k ∧
        YHat (k + 1) =
          (let _ := Classical.decEq Y;
            coreRetainSet g (εSeq k) ρ (xHat k) (YHat k) ∪ {yHat k (iHat k)})) :=
  (htrace.2.2.2 k hk.le).2.2.2.1 hk

/-- Termination condition (Case 4) at stopping index `k = kEnd`. -/
theorem IsSimultAlgoTrace.term_cond
    (htrace : IsSimultAlgoTrace X f g ρ r ε₀ δStar δBar δUnder YCheck₀ YHat₀
      xCheck xHat yCheck yHat iCheck iHat εSeq YCheck YHat kEnd)
    {k : ℕ} (hk : (k : ℕ∞) = kEnd) :
    (sipFeasibleSet X g (εSeq k) (YHat k : Set Y)).Nonempty ∧
      IsSipApproxSol X f g (εSeq k) (YHat k : Set Y) (δBar k) (xHat k) ∧
      (∀ i, IsAuxApproxMax g Set.univ i (xHat k) (δUnder k i) (yHat k i)) ∧
      (∀ i, g i (xHat k) (yHat k i) ≤ g (iHat k) (xHat k) (yHat k (iHat k))) ∧
      f (xHat k) ≤ f (xCheck k) + δStar ∧ (∀ i, g i (xHat k) (yHat k i) ≤ -(δUnder k i)) :=
  (htrace.2.2.2 k hk.le).2.2.2.2 hk

/-- Nonnegativity of `εSeq k` for `k ≤ kEnd` when `0 ≤ ε₀` and `0 < r`. -/
theorem IsSimultAlgoTrace.εSeq_nonneg
    (htrace : IsSimultAlgoTrace X f g ρ r ε₀ δStar δBar δUnder YCheck₀ YHat₀
      xCheck xHat yCheck yHat iCheck iHat εSeq YCheck YHat kEnd)
    (hε₀ : 0 ≤ ε₀) (hr : 0 < r) {k : ℕ} (hk : (k : ℕ∞) ≤ kEnd) : 0 ≤ εSeq k := by
  induction k with
  | zero => rw [htrace.εSeq_zero]; exact hε₀
  | succ k ih =>
    have hk_lt : (k : ℕ∞) < kEnd :=
      lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self k)) hk
    have hk_le : 0 ≤ εSeq k := ih hk_lt.le
    rcases htrace.step_cases hk_lt with h1 | h2 | h3
    · rw [h1.2.1]; exact div_nonneg hk_le hr.le
    · rw [h2.2.2.2.2.2.1]; exact div_nonneg hk_le hr.le
    · rw [h3.2.2.2.2.2.2.1]; exact hk_le

/-- Strict positivity of `εSeq k` for `k ≤ kEnd` when `0 < ε₀` and `0 < r`. -/
theorem IsSimultAlgoTrace.εSeq_pos
    (htrace : IsSimultAlgoTrace X f g ρ r ε₀ δStar δBar δUnder YCheck₀ YHat₀
      xCheck xHat yCheck yHat iCheck iHat εSeq YCheck YHat kEnd)
    (hε₀ : 0 < ε₀) (hr : 0 < r) {k : ℕ} (hk : (k : ℕ∞) ≤ kEnd) : 0 < εSeq k := by
  induction k with
  | zero => rw [htrace.εSeq_zero]; exact hε₀
  | succ k ih =>
    have hk_lt : (k : ℕ∞) < kEnd :=
      lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self k)) hk
    have hk_pos : 0 < εSeq k := ih hk_lt.le
    rcases htrace.step_cases hk_lt with h1 | h2 | h3
    · rw [h1.2.1]; exact div_pos hk_pos hr
    · rw [h2.2.2.2.2.2.1]; exact div_pos hk_pos hr
    · rw [h3.2.2.2.2.2.2.1]; exact hk_pos

/-- Single-step non-increasingness `εSeq (k + 1) ≤ εSeq k` for `k < kEnd` when `0 ≤ ε₀` and
`1 ≤ r`. -/
theorem IsSimultAlgoTrace.εSeq_succ_le
    (htrace : IsSimultAlgoTrace X f g ρ r ε₀ δStar δBar δUnder YCheck₀ YHat₀
      xCheck xHat yCheck yHat iCheck iHat εSeq YCheck YHat kEnd)
    (hε₀ : 0 ≤ ε₀) (hr : 1 ≤ r) {k : ℕ} (hk : (k : ℕ∞) < kEnd) :
    εSeq (k + 1) ≤ εSeq k := by
  have hk_nn : 0 ≤ εSeq k := htrace.εSeq_nonneg hε₀ (zero_lt_one.trans_le hr) hk.le
  rcases htrace.step_cases hk with h1 | h2 | h3
  · rw [h1.2.1]; exact div_le_self hk_nn hr
  · rw [h2.2.2.2.2.2.1]; exact div_le_self hk_nn hr
  · rw [h3.2.2.2.2.2.2.1]

/-- Antitonicity of the restriction margin sequence `εSeq` on `{k : ℕ | (k : ℕ∞) ≤ kEnd}` when
`0 ≤ ε₀` and `1 ≤ r`. -/
theorem IsSimultAlgoTrace.εSeq_antitone
    (htrace : IsSimultAlgoTrace X f g ρ r ε₀ δStar δBar δUnder YCheck₀ YHat₀
      xCheck xHat yCheck yHat iCheck iHat εSeq YCheck YHat kEnd)
    (hε₀ : 0 ≤ ε₀) (hr : 1 ≤ r) {k₁ k₂ : ℕ} (hk₁₂ : k₁ ≤ k₂) (hk₂ : (k₂ : ℕ∞) ≤ kEnd) :
    εSeq k₂ ≤ εSeq k₁ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk₁₂
  clear hk₁₂
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    have hlt : ((k₁ + d : ℕ) : ℕ∞) < kEnd :=
      lt_of_lt_of_le (Nat.cast_lt.mpr (by omega)) hk₂
    exact (htrace.εSeq_succ_le hε₀ hr hlt).trans (ih hlt.le)

/-- `AntitoneOn` form of restriction margin antitonicity on `{k : ℕ | (k : ℕ∞) ≤ kEnd}` when
`0 ≤ ε₀` and `1 ≤ r`. -/
theorem IsSimultAlgoTrace.antitoneOn_εSeq
    (htrace : IsSimultAlgoTrace X f g ρ r ε₀ δStar δBar δUnder YCheck₀ YHat₀
      xCheck xHat yCheck yHat iCheck iHat εSeq YCheck YHat kEnd)
    (hε₀ : 0 ≤ ε₀) (hr : 1 ≤ r) :
    AntitoneOn εSeq {k : ℕ | (k : ℕ∞) ≤ kEnd} :=
  fun _ _ _ hk₂ hk₁₂ ↦ htrace.εSeq_antitone hε₀ hr hk₁₂ hk₂

/-- Global antitonicity `Antitone εSeq` for an infinite simultaneous algorithm trace (`kEnd = ⊤`)
when `0 ≤ ε₀` and `1 ≤ r`. -/
theorem IsSimultAlgoTrace.εSeq_antitone_of_eq_top
    (htrace : IsSimultAlgoTrace X f g ρ r ε₀ δStar δBar δUnder YCheck₀ YHat₀
      xCheck xHat yCheck yHat iCheck iHat εSeq YCheck YHat kEnd)
    (hε₀ : 0 ≤ ε₀) (hr : 1 ≤ r) (htop : kEnd = ⊤) :
    Antitone εSeq :=
  fun _ _ hk₁₂ ↦ htrace.εSeq_antitone hε₀ hr hk₁₂ (htop ▸ le_top)

end TraceAPI

end SimultaneousAlgorithmDefs

/-! ### 2. Finite Termination and Non-Vacuity of the Simultaneous Algorithm -/

section SimultaneousTermination

private lemma tendsto_εSeq_subseq_zero {E Y I : Type*} {X : Set E} {f : E → ℝ}
    {g : I → E → Y → ℝ} {ρ : WithTop ℝ≥0} {r ε₀ δStar : ℝ} {δBar : ℕ → ℝ}
    {δUnder : ℕ → I → ℝ} {YCheck₀ YHat₀ : Finset Y} {xCheck xHat : ℕ → E}
    {yCheck yHat : ℕ → I → Y} {iCheck iHat : ℕ → I} {εSeq : ℕ → ℝ} {YCheck YHat : ℕ → Finset Y}
    (htrace : IsSimultAlgoTrace X f g ρ r ε₀ δStar δBar δUnder YCheck₀ YHat₀
      xCheck xHat yCheck yHat iCheck iHat εSeq YCheck YHat ⊤)
    (hε₀ : 0 < ε₀) (hr : 1 < r) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hdiv : ∀ l : ℕ, εSeq (φ l + 1) = εSeq (φ l) / r) :
    Tendsto (εSeq ∘ φ) atTop (𝓝 0) := by
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hle_pow : ∀ l : ℕ, εSeq (φ l) ≤ ε₀ * (1 / r) ^ l := by
    intro l
    induction l with
    | zero =>
      simp only [pow_zero, mul_one]
      calc εSeq (φ 0) ≤ εSeq 0 := htrace.εSeq_antitone hε₀.le hr.le (Nat.zero_le _) le_top
        _ = ε₀ := htrace.εSeq_zero
    | succ l ih =>
      have hsucc : φ l + 1 ≤ φ (l + 1) := hφ (Nat.lt_succ_self l)
      calc εSeq (φ (l + 1))
          ≤ εSeq (φ l + 1) := htrace.εSeq_antitone hε₀.le hr.le hsucc le_top
        _ = εSeq (φ l) / r := hdiv l
        _ ≤ (ε₀ * (1 / r) ^ l) / r := div_le_div_of_nonneg_right ih hr_pos.le
        _ = ε₀ * (1 / r) ^ (l + 1) := by rw [pow_succ]; ring
  have hpow_tend : Tendsto (fun l : ℕ ↦ ε₀ * (1 / r) ^ l) atTop (𝓝 0) := by
    have hlt : 1 / r < 1 := (div_lt_one hr_pos).mpr hr
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow_tend
    (fun l ↦ (htrace.εSeq_pos hε₀ hr_pos le_top).le) hle_pow

private lemma simultAlgo_eventually_hat_nonempty {E Y I : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace Y]
    {X : Set E} {f : E → ℝ} {g : I → E → Y → ℝ}
    {ρ : WithTop ℝ≥0} {r ε₀ δStar : ℝ} {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ}
    {YCheck₀ YHat₀ : Finset Y} {xCheck xHat : ℕ → E} {yCheck yHat : ℕ → I → Y}
    {iCheck iHat : ℕ → I} {εSeq : ℕ → ℝ} {YCheck YHat : ℕ → Finset Y}
    (hsc : IsSipStrictlyConvex X f g)
    (hstrict : (sipStrictFeasibleSet X g Set.univ).Nonempty)
    (hε₀ : 0 < ε₀) (hr : 1 < r)
    (htrace : IsSimultAlgoTrace X f g ρ r ε₀ δStar δBar δUnder YCheck₀ YHat₀
      xCheck xHat yCheck yHat iCheck iHat εSeq YCheck YHat ⊤) :
    ∃ k₁ : ℕ, ∀ k ≥ k₁, (sipFeasibleSet X g (εSeq k) (YHat k : Set Y)).Nonempty := by
  classical
  by_contra hnot
  push Not at hnot
  let step : ℕ → ℕ := fun m ↦ Nat.find (hnot m)
  have hstep_ge : ∀ m, m ≤ step m := fun m ↦ (Nat.find_spec (hnot m)).1
  have hstep_empty : ∀ m, sipFeasibleSet X g (εSeq (step m)) (YHat (step m) : Set Y) = ∅ :=
    fun m ↦ (Nat.find_spec (hnot m)).2
  let φ : ℕ → ℕ := Nat.rec (step 0) (fun _ prev ↦ step (prev + 1))
  have hφ_mono : StrictMono φ :=
    strictMono_nat_of_lt_succ fun l ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self (φ l)) (hstep_ge _)
  have hφ_empty : ∀ l, sipFeasibleSet X g (εSeq (φ l)) (YHat (φ l) : Set Y) = ∅ := fun l ↦ by
    cases l with
    | zero => exact hstep_empty 0
    | succ m => exact hstep_empty (φ m + 1)
  have hdiv : ∀ l : ℕ, εSeq (φ l + 1) = εSeq (φ l) / r := fun l ↦ by
    rcases htrace.step_cases (ENat.natCast_lt_top (φ l)) with h1 | h2 | h3
    · exact h1.2.1
    · exfalso; exact h2.1.ne_empty (hφ_empty l)
    · exfalso; exact h3.1.ne_empty (hφ_empty l)
  have htend : Tendsto (εSeq ∘ φ) atTop (𝓝 0) :=
    tendsto_εSeq_subseq_zero htrace hε₀ hr hφ_mono hdiv
  have : CompactSpace Y := hsc.compactSpace_param
  have : Finite I := hsc.finite_index
  obtain ⟨εStar, hεStar_pos, hεStar_ne⟩ := exists_pos_nonempty_sipFeasibleSet_of_strict
    isCompact_univ (fun x hx i ↦ hsc.to_isSipContinuousOn.continuousOn_g_right hx i) hstrict
  obtain ⟨l, hl⟩ := (htend.eventually (Iic_mem_nhds hεStar_pos)).exists
  have hne_hat : (sipFeasibleSet X g (εSeq (φ l)) (YHat (φ l) : Set Y)).Nonempty :=
    Set.Nonempty.mono (fun _ hx ↦ sipFeasibleSet_anti_indexSet (subset_univ _)
      (sipFeasibleSet_anti hl hx)) hεStar_ne
  exact hne_hat.ne_empty (hφ_empty l)

private lemma simultAlgo_eventually_not_case2 {E Y I : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace Y]
    {X : Set E} {f : E → ℝ} {g : I → E → Y → ℝ}
    {ρ : WithTop ℝ≥0} {r ε₀ δ : ℝ} {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ}
    {YCheck₀ YHat₀ : Finset Y} {xCheck xHat : ℕ → E} {yCheck yHat : ℕ → I → Y}
    {iCheck iHat : ℕ → I} {εSeq : ℕ → ℝ} {YCheck YHat : ℕ → Finset Y}
    (hsc : IsSipStrictlyConvex X f g)
    (hparam : IsCoreParamValid δBar δUnder ρ)
    (hstrict : (sipStrictFeasibleSet X g Set.univ).Nonempty)
    (hδ : 0 < δ) (hε₀ : 0 < ε₀) (hr : 1 < r)
    (hδBar : (⨆ k : ℕ, δBar k) < δ / 2)
    (htrace : IsSimultAlgoTrace X f g ρ r ε₀ (δ / 2) δBar δUnder YCheck₀ YHat₀
      xCheck xHat yCheck yHat iCheck iHat εSeq YCheck YHat ⊤)
    {k₁ : ℕ} (hk₁ : ∀ k ≥ k₁, (sipFeasibleSet X g (εSeq k) (YHat k : Set Y)).Nonempty) :
    ∃ k₂ : ℕ, ∀ k ≥ k₂, f (xHat k) ≤ f (xCheck k) + δ / 2 := by
  classical
  by_contra hnot
  push Not at hnot
  have hfreq : ∀ m : ℕ, ∃ k ≥ max m k₁, f (xCheck k) + δ / 2 < f (xHat k) :=
    fun m ↦ hnot (max m k₁)
  let nextIdx : ℕ → ℕ := fun m ↦ Nat.find (hfreq m)
  have hnext_ge : ∀ m, max m k₁ ≤ nextIdx m := fun m ↦ (Nat.find_spec (hfreq m)).1
  have hnext_lt : ∀ m, f (xCheck (nextIdx m)) + δ / 2 < f (xHat (nextIdx m)) :=
    fun m ↦ (Nat.find_spec (hfreq m)).2
  let φ : ℕ → ℕ := Nat.rec (nextIdx 0) (fun _ prev ↦ nextIdx (prev + 1))
  have hφ_mono : StrictMono φ :=
    strictMono_nat_of_lt_succ fun l ↦
      lt_of_lt_of_le (Nat.lt_succ_self (φ l)) ((le_max_left _ k₁).trans (hnext_ge (φ l + 1)))
  have hφ_ge_k1 : ∀ l : ℕ, k₁ ≤ φ l := fun l ↦ by
    cases l with
    | zero => exact (le_max_right 0 k₁).trans (hnext_ge 0)
    | succ m => exact (le_max_right (φ m + 1) k₁).trans (hnext_ge (φ m + 1))
  have hφ_gap : ∀ l : ℕ, f (xCheck (φ l)) + δ / 2 < f (xHat (φ l)) := fun l ↦ by
    cases l with
    | zero => exact hnext_lt 0
    | succ m => exact hnext_lt (φ m + 1)
  have hφ_min : ∀ l m : ℕ, φ l + 1 ≤ m → m < φ (l + 1) → f (xHat m) ≤ f (xCheck m) + δ / 2 := by
    intro l m hm_ge hm_lt
    by_contra hm_gt
    push Not at hm_gt
    exact Nat.find_min (hfreq (φ l + 1)) (m := m) hm_lt
      ⟨max_le hm_ge ((hφ_ge_k1 l).trans (by omega)), hm_gt⟩
  have hφ_case2 : ∀ l : ℕ,
      IsSipApproxSol X f g (εSeq (φ l)) (YHat (φ l) : Set Y) (δBar (φ l)) (xHat (φ l)) ∧
        εSeq (φ l + 1) = εSeq (φ l) / r ∧
        YCheck (φ l + 1) =
          (let _ := Classical.decEq Y;
            coreRetainSet g 0 ρ (xCheck (φ l)) (YCheck (φ l)) ∪ {yCheck (φ l) (iCheck (φ l))}) := by
    intro l
    rcases htrace.step_cases (ENat.natCast_lt_top (φ l)) with h1 | h2 | h3
    · exfalso; exact (hk₁ (φ l) (hφ_ge_k1 l)).ne_empty h1.1
    · exact ⟨h2.2.1, h2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2⟩
    · exfalso; linarith [h3.2.2.2.2.1, hφ_gap l]
  have hYCheck_eq : ∀ l : ℕ, YCheck (φ (l + 1)) = YCheck (φ l + 1) := by
    intro l
    have hconst : ∀ m : ℕ, φ l + 1 ≤ m → m ≤ φ (l + 1) → YCheck m = YCheck (φ l + 1) := by
      intro m hm_ge hm_le
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm_ge
      clear hm_ge
      induction d with
      | zero => rfl
      | succ d ih =>
        have hlt_l : φ l + 1 + d < φ (l + 1) := by omega
        have hk1_m : k₁ ≤ φ l + 1 + d := (hφ_ge_k1 l).trans (by omega)
        have hnot_gap : f (xHat (φ l + 1 + d)) ≤ f (xCheck (φ l + 1 + d)) + δ / 2 :=
          hφ_min l (φ l + 1 + d) (by omega) hlt_l
        have hstep_eq : YCheck (φ l + 1 + d + 1) = YCheck (φ l + 1 + d) := by
          rcases htrace.step_cases (ENat.natCast_lt_top (φ l + 1 + d)) with h1 | h2 | h3
          · exfalso; exact (hk₁ _ hk1_m).ne_empty h1.1
          · exfalso; linarith [h2.2.2.2.2.1, hnot_gap]
          · exact h3.2.2.2.2.2.2.2.1
        rw [show φ l + 1 + (d + 1) = φ l + 1 + d + 1 by omega, hstep_eq]
        exact ih (by omega)
    exact hconst (φ (l + 1)) (hφ_mono (Nat.lt_succ_self l)) le_rfl
  have hYCheck_ret : ∀ l : ℕ,
      coreRetainSet g 0 ρ (xCheck (φ l)) (YCheck (φ l)) ⊆ YCheck (φ (l + 1)) := by
    intro l z hz
    rw [hYCheck_eq l, (hφ_case2 l).2.2]
    exact Finset.mem_union_left _ hz
  have hYCheck_vio : ∀ l : ℕ, yCheck (φ l) (iCheck (φ l)) ∈ YCheck (φ (l + 1)) := by
    intro l
    rw [hYCheck_eq l, (hφ_case2 l).2.2]
    exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
  have hne0 : (sipFeasibleSet X g 0 Set.univ).Nonempty :=
    Set.Nonempty.mono sipStrictFeasibleSet_subset_sipFeasibleSet hstrict
  obtain ⟨xStar, hxStar_mem, hxStar_min, _, hxCheck_tend⟩ :=
    tendsto_unique_min_of_coreAlgo_zero_aux hsc (hparam.comp_strictMono hφ_mono) hne0
      (fun l ↦ htrace.checkApproxSol le_top) (fun l i ↦ htrace.checkAuxMax le_top i)
      (fun l i ↦ htrace.iCheck_max le_top i) hYCheck_ret hYCheck_vio
  have hbdd_X : BddBelow (f '' X) :=
    (hsc.isCompact.image_of_continuousOn hsc.continuousOn_f).bddBelow
  have hbdd0 : BddBelow (f '' sipFeasibleSet X g 0 Set.univ) :=
    hbdd_X.mono (image_mono sipFeasibleSet_subset)
  have hf_xStar : f xStar = sInf (f '' sipFeasibleSet X g 0 Set.univ) := by
    refine le_antisymm (le_csInf (hne0.image f) ?_) (csInf_le hbdd0 (mem_image_of_mem f hxStar_mem))
    rintro _ ⟨x, hx, rfl⟩
    exact hxStar_min hx
  have hf_check_tend : Tendsto (fun l ↦ f (xCheck (φ l))) atTop (𝓝 (f xStar)) := by
    have htend_within : Tendsto (xCheck ∘ φ) atTop (𝓝[X] xStar) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxCheck_tend
        (Filter.Eventually.of_forall fun l ↦
          sipFeasibleSet_subset (htrace.checkApproxSol (k := φ l) le_top).mem)
    exact (hsc.continuousOn_f.continuousWithinAt (sipFeasibleSet_subset hxStar_mem)).tendsto.comp
      htend_within
  have hε_tend : Tendsto (εSeq ∘ φ) atTop (𝓝 0) :=
    tendsto_εSeq_subseq_zero htrace hε₀ hr hφ_mono (fun l ↦ (hφ_case2 l).2.1)
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hε_within : Tendsto (εSeq ∘ φ) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hε_tend
      (Filter.Eventually.of_forall fun l ↦ htrace.εSeq_pos hε₀ hr_pos le_top)
  have hvals_tend :
      Tendsto (fun l ↦ sInf (f '' sipFeasibleSet X g (εSeq (φ l)) Set.univ))
        atTop (𝓝 (f xStar)) := by
    rw [hf_xStar]
    exact (tendsto_and_monotoneOn_sInf_sipFeasibleSet_paper hsc.to_isSipContinuousOn hsc.convex
      hstrict hsc.convexOn_g).1.comp hε_within
  have hbdd_δBar : BddAbove (Set.range δBar) := hparam.tendsto_deltaBar_zero.bddAbove_range
  let δ₀ : ℝ := min (δ / 4) (δ / 2 - ⨆ k : ℕ, δBar k)
  have hδ₀_pos : 0 < δ₀ := lt_min (div_pos hδ (by norm_num)) (sub_pos.mpr hδBar)
  have hδ₀_le : δ₀ ≤ δ / 2 - ⨆ k : ℕ, δBar k := min_le_right _ _
  have : CompactSpace Y := hsc.compactSpace_param
  have : Finite I := hsc.finite_index
  obtain ⟨εStar, hεStar_pos, hεStar_ne⟩ := exists_pos_nonempty_sipFeasibleSet_of_strict
    isCompact_univ (fun x hx i ↦ hsc.to_isSipContinuousOn.continuousOn_g_right hx i) hstrict
  have hev_eps : ∀ᶠ l in atTop, εSeq (φ l) ≤ εStar :=
    hε_tend.eventually (Iic_mem_nhds hεStar_pos)
  have hev_vals : ∀ᶠ l in atTop,
      sInf (f '' sipFeasibleSet X g (εSeq (φ l)) Set.univ) < f xStar + δ₀ / 2 :=
    hvals_tend.eventually (Iio_mem_nhds ((lt_add_iff_pos_right (f xStar)).mpr (half_pos hδ₀_pos)))
  have hev_check : ∀ᶠ l in atTop, f xStar - δ₀ / 2 < f (xCheck (φ l)) :=
    hf_check_tend.eventually (Ioi_mem_nhds ((sub_lt_self_iff (f xStar)).mpr (half_pos hδ₀_pos)))
  obtain ⟨l, hl_eps, hl_val, hl_check⟩ := (hev_eps.and (hev_vals.and hev_check)).exists
  have hne_full : (sipFeasibleSet X g (εSeq (φ l)) Set.univ).Nonempty :=
    Set.Nonempty.mono (sipFeasibleSet_anti hl_eps) hεStar_ne
  have hbdd_hat : BddBelow (f '' sipFeasibleSet X g (εSeq (φ l)) (YHat (φ l) : Set Y)) :=
    hbdd_X.mono (image_mono sipFeasibleSet_subset)
  have hhat_le :
      f (xHat (φ l)) ≤ sInf (f '' sipFeasibleSet X g (εSeq (φ l)) Set.univ) + δBar (φ l) :=
    (hφ_case2 l).1.le_sInf_add_of_subset (subset_univ _) hbdd_hat hne_full
  have hδBar_le : δBar (φ l) ≤ ⨆ k : ℕ, δBar k := le_ciSup hbdd_δBar (φ l)
  linarith [hφ_gap l]

private lemma simultAlgo_ne_top {E Y I : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace Y]
    {X : Set E} {f : E → ℝ} {g : I → E → Y → ℝ}
    {ρ : WithTop ℝ≥0} {r ε₀ δ : ℝ} {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ}
    {YCheck₀ YHat₀ : Finset Y} {xCheck xHat : ℕ → E} {yCheck yHat : ℕ → I → Y}
    {iCheck iHat : ℕ → I} {εSeq : ℕ → ℝ} {YCheck YHat : ℕ → Finset Y} {kEnd : ℕ∞}
    (hsc : IsSipStrictlyConvex X f g) (hparam : IsCoreParamValid δBar δUnder ρ)
    (hstrict : (sipStrictFeasibleSet X g Set.univ).Nonempty)
    (hδ : 0 < δ) (hε₀ : 0 < ε₀) (hr : 1 < r) (hδBar : (⨆ k : ℕ, δBar k) < δ / 2)
    (htrace : IsSimultAlgoTrace X f g ρ r ε₀ (δ / 2) δBar δUnder YCheck₀ YHat₀
      xCheck xHat yCheck yHat iCheck iHat εSeq YCheck YHat kEnd) :
    kEnd ≠ ⊤ := by
  intro htop
  subst htop
  obtain ⟨k₁, hk₁⟩ := simultAlgo_eventually_hat_nonempty hsc hstrict hε₀ hr htrace
  obtain ⟨k₂, hk₂⟩ := simultAlgo_eventually_not_case2 hsc hparam hstrict hδ hε₀ hr hδBar htrace hk₁
  let k₀ : ℕ := max k₁ k₂
  have hcase3 : ∀ k : ℕ,
      (sipFeasibleSet X g (εSeq (k₀ + k)) (YHat (k₀ + k) : Set Y)).Nonempty ∧
        IsSipApproxSol X f g (εSeq (k₀ + k)) (YHat (k₀ + k) : Set Y)
          (δBar (k₀ + k)) (xHat (k₀ + k)) ∧
        (∀ i, IsAuxApproxMax g Set.univ i (xHat (k₀ + k)) (δUnder (k₀ + k) i)
          (yHat (k₀ + k) i)) ∧
        (∀ i, g i (xHat (k₀ + k)) (yHat (k₀ + k) i) ≤
          g (iHat (k₀ + k)) (xHat (k₀ + k)) (yHat (k₀ + k) (iHat (k₀ + k)))) ∧
        f (xHat (k₀ + k)) ≤ f (xCheck (k₀ + k)) + δ / 2 ∧
        (∃ i, -(δUnder (k₀ + k) i) < g i (xHat (k₀ + k)) (yHat (k₀ + k) i)) ∧
        εSeq (k₀ + k + 1) = εSeq (k₀ + k) ∧ YCheck (k₀ + k + 1) = YCheck (k₀ + k) ∧
        YHat (k₀ + k + 1) =
          (let _ := Classical.decEq Y;
            coreRetainSet g (εSeq (k₀ + k)) ρ (xHat (k₀ + k)) (YHat (k₀ + k)) ∪
              {yHat (k₀ + k) (iHat (k₀ + k))}) := by
    intro k
    have hk_ge1 : k₁ ≤ k₀ + k := (le_max_left k₁ k₂).trans (Nat.le_add_right _ _)
    have hk_ge2 : k₂ ≤ k₀ + k := (le_max_right k₁ k₂).trans (Nat.le_add_right _ _)
    rcases htrace.step_cases (ENat.natCast_lt_top (k₀ + k)) with h1 | h2 | h3
    · exfalso; exact (hk₁ _ hk_ge1).ne_empty h1.1
    · exfalso; linarith [h2.2.2.2.2.1, hk₂ _ hk_ge2]
    · exact h3
  have hε_const : ∀ k : ℕ, εSeq (k₀ + k) = εSeq k₀ := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show k₀ + (k + 1) = k₀ + k + 1 by omega, (hcase3 k).2.2.2.2.2.2.1, ih]
  let εStar : ℝ := εSeq k₀
  have hεStar_pos : 0 < εStar := htrace.εSeq_pos hε₀ (zero_lt_one.trans hr) le_top
  have hnonterm : IsCoreAlgoNontermSeq X f g εStar ρ
      (fun k ↦ δBar (k₀ + k)) (fun k i ↦ δUnder (k₀ + k) i) (YHat k₀)
      (fun k ↦ xHat (k₀ + k)) (fun k i ↦ yHat (k₀ + k) i)
      (fun k ↦ iHat (k₀ + k)) (fun k ↦ YHat (k₀ + k)) := by
    rw [isCoreAlgoNontermSeq_iff]
    refine ⟨rfl, fun k ↦ ?_⟩
    rw [isCoreAlgoStep_iff]
    obtain ⟨_, hsol, haux, hiMax, _, hvio, _, _, hYHat⟩ := hcase3 k
    rw [hε_const k] at hsol hYHat
    refine ⟨hsol, haux, hiMax, hvio, ⟨{yHat (k₀ + k) (iHat (k₀ + k))}, Finset.mem_singleton_self _,
      ?_⟩⟩
    rw [show k₀ + (k + 1) = k₀ + k + 1 by omega]
    exact hYHat
  exact not_isCoreAlgoNontermSeq_of_pos hsc (hparam.shift k₀) hεStar_pos hnonterm

private lemma simultAlgo_approxSol_at_term {E Y I : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace Y]
    {X : Set E} {f : E → ℝ} {g : I → E → Y → ℝ}
    {ρ : WithTop ℝ≥0} {r ε₀ δ : ℝ} {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ}
    {YCheck₀ YHat₀ : Finset Y} {xCheck xHat : ℕ → E} {yCheck yHat : ℕ → I → Y}
    {iCheck iHat : ℕ → I} {εSeq : ℕ → ℝ} {YCheck YHat : ℕ → Finset Y} {kEnd : ℕ∞}
    (hsc : IsSipStrictlyConvex X f g) (hparam : IsCoreParamValid δBar δUnder ρ)
    (hstrict : (sipStrictFeasibleSet X g Set.univ).Nonempty)
    (hδBar : (⨆ k : ℕ, δBar k) < δ / 2)
    (htrace : IsSimultAlgoTrace X f g ρ r ε₀ (δ / 2) δBar δUnder YCheck₀ YHat₀
      xCheck xHat yCheck yHat iCheck iHat εSeq YCheck YHat kEnd)
    {kStar : ℕ} (hkEnd : kEnd = (kStar : ℕ∞)) :
    IsSipApproxSol X f g 0 Set.univ δ (xHat kStar) := by
  have hk_le : (kStar : ℕ∞) ≤ kEnd := hkEnd.symm.le
  have hcheck_sol : IsSipApproxSol X f g 0 (YCheck kStar : Set Y) (δBar kStar) (xCheck kStar) :=
    htrace.checkApproxSol hk_le
  obtain ⟨_, hhat_sol, hhat_aux, _, hf_le, hsign⟩ := htrace.term_cond hkEnd.symm
  have : CompactSpace Y := hsc.compactSpace_param
  have hhat_X : xHat kStar ∈ X := sipFeasibleSet_subset hhat_sol.mem
  have hhat_feas : xHat kStar ∈ sipFeasibleSet X g 0 Set.univ := by
    refine mem_sipFeasibleSet_iff.mpr ⟨hhat_X, fun y hy i ↦ ?_⟩
    have hcont_y : ContinuousOn (fun z ↦ g i (xHat kStar) z) Set.univ :=
      hsc.to_isSipContinuousOn.continuousOn_g_right hhat_X i
    have hle_add := (hhat_aux i).le_add_of_isCompact isCompact_univ hcont_y hy
    linarith [hsign i]
  have hne0 : (sipFeasibleSet X g 0 Set.univ).Nonempty :=
    Set.Nonempty.mono sipStrictFeasibleSet_subset_sipFeasibleSet hstrict
  have hbdd_X : BddBelow (f '' X) :=
    (hsc.isCompact.image_of_continuousOn hsc.continuousOn_f).bddBelow
  have hbdd_check : BddBelow (f '' sipFeasibleSet X g 0 (YCheck kStar : Set Y)) :=
    hbdd_X.mono (image_mono sipFeasibleSet_subset)
  have hcheck_le : f (xCheck kStar) ≤ sInf (f '' sipFeasibleSet X g 0 Set.univ) + δBar kStar :=
    hcheck_sol.le_sInf_add_of_subset (subset_univ _) hbdd_check hne0
  have hbdd_δBar : BddAbove (Set.range δBar) := hparam.tendsto_deltaBar_zero.bddAbove_range
  have hδBar_le : δBar kStar ≤ ⨆ k : ℕ, δBar k := le_ciSup hbdd_δBar kStar
  rw [isSipApproxSol_iff]
  exact ⟨hhat_feas, by linarith⟩

/-- **Finite termination of the simultaneous algorithm.** Under strict convexity, valid algorithm
parameters, strict feasibility, `0 < δ`, `0 < ε₀`, `1 < r`, and `⨆ k : ℕ, δBar k < δ / 2`, any
execution trace of the simultaneous algorithm with termination tolerance `δ / 2` terminates at some
finite index `kStar : ℕ` where `xHat kStar` is a `δ`-approximate solution of the original
semi-infinite optimization problem. -/
theorem simultAlgo_terminates_approxSol {E Y I : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace Y]
    {X : Set E} {f : E → ℝ} {g : I → E → Y → ℝ}
    {ρ : WithTop ℝ≥0} {r ε₀ δ : ℝ} {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ}
    {YCheck₀ YHat₀ : Finset Y} {xCheck xHat : ℕ → E} {yCheck yHat : ℕ → I → Y}
    {iCheck iHat : ℕ → I} {εSeq : ℕ → ℝ} {YCheck YHat : ℕ → Finset Y} {kEnd : ℕ∞}
    (hsc : IsSipStrictlyConvex X f g) (hparam : IsCoreParamValid δBar δUnder ρ)
    (hstrict : (sipStrictFeasibleSet X g Set.univ).Nonempty)
    (hδ : 0 < δ) (hε₀ : 0 < ε₀) (hr : 1 < r) (hδBar : (⨆ k : ℕ, δBar k) < δ / 2)
    (htrace : IsSimultAlgoTrace X f g ρ r ε₀ (δ / 2) δBar δUnder YCheck₀ YHat₀
      xCheck xHat yCheck yHat iCheck iHat εSeq YCheck YHat kEnd) :
    ∃ kStar : ℕ, kEnd = (kStar : ℕ∞) ∧ IsSipApproxSol X f g 0 Set.univ δ (xHat kStar) := by
  have hne_top : kEnd ≠ ⊤ := simultAlgo_ne_top hsc hparam hstrict hδ hε₀ hr hδBar htrace
  obtain ⟨kStar, hkEnd⟩ := WithTop.ne_top_iff_exists.mp hne_top
  exact ⟨kStar, hkEnd.symm,
    simultAlgo_approxSol_at_term hsc hparam hstrict hδBar htrace hkEnd.symm⟩

private lemma exists_simultAlgo_oracles {E Y I : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace Y]
    {X : Set E} {f : E → ℝ} {g : I → E → Y → ℝ}
    {ρ : WithTop ℝ≥0} {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ}
    (hsc : IsSipStrictlyConvex X f g) (hparam : IsCoreParamValid δBar δUnder ρ)
    (hstrict : (sipStrictFeasibleSet X g Set.univ).Nonempty) :
    ∃ (chooseXCheck : ℕ → Finset Y → E) (chooseYCheck : ℕ → Finset Y → I → Y)
      (chooseICheck : ℕ → Finset Y → I) (chooseXHat : ℕ → ℝ → Finset Y → E)
      (chooseYHat : ℕ → ℝ → Finset Y → I → Y) (chooseIHat : ℕ → ℝ → Finset Y → I),
      (∀ (k : ℕ) (Yc : Finset Y),
        IsSipApproxSol X f g 0 (Yc : Set Y) (δBar k) (chooseXCheck k Yc) ∧
        (∀ i, IsAuxApproxMax g Set.univ i (chooseXCheck k Yc) (δUnder k i)
          (chooseYCheck k Yc i)) ∧
        ∀ j, g j (chooseXCheck k Yc) (chooseYCheck k Yc j) ≤
          g (chooseICheck k Yc) (chooseXCheck k Yc)
            (chooseYCheck k Yc (chooseICheck k Yc))) ∧
      ∀ (k : ℕ) (ε : ℝ) (Yh : Finset Y),
        ((sipFeasibleSet X g ε (Yh : Set Y)).Nonempty →
          IsSipApproxSol X f g ε (Yh : Set Y) (δBar k) (chooseXHat k ε Yh)) ∧
        (∀ i, IsAuxApproxMax g Set.univ i (chooseXHat k ε Yh) (δUnder k i)
          (chooseYHat k ε Yh i)) ∧
        ∀ j, g j (chooseXHat k ε Yh) (chooseYHat k ε Yh j) ≤
          g (chooseIHat k ε Yh) (chooseXHat k ε Yh)
            (chooseYHat k ε Yh (chooseIHat k ε Yh)) := by
  classical
  have : CompactSpace Y := hsc.compactSpace_param
  have : Nonempty Y := hsc.nonempty_param
  have : Finite I := hsc.finite_index
  let _ : Fintype I := Fintype.ofFinite I
  obtain ⟨i₀⟩ := hsc.nonempty_index
  have hIne : (Finset.univ : Finset I).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  obtain ⟨x₀, hx₀_strict⟩ := id hstrict
  have hx₀_X : x₀ ∈ X := sipStrictFeasibleSet_subset hx₀_strict
  have hne_check : ∀ Yc : Finset Y, (sipFeasibleSet X g 0 (Yc : Set Y)).Nonempty :=
    fun Yc ↦ ⟨x₀, sipFeasibleSet_anti_indexSet (subset_univ _)
      (sipStrictFeasibleSet_subset_sipFeasibleSet hx₀_strict)⟩
  have hex_xCheck : ∀ (k : ℕ) (Yc : Finset Y),
      ∃ x, IsSipApproxSol X f g 0 (Yc : Set Y) (δBar k) x := fun k Yc ↦
    exists_isSipApproxSol_of_isCompact hsc.isCompact (hne_check Yc) hsc.continuousOn_f
      (fun i y _ ↦ hsc.to_isSipContinuousOn.continuousOn_g_left i y) (hparam.deltaBar_nonneg k)
  let chooseXCheck : ℕ → Finset Y → E := fun k Yc ↦ Classical.choose (hex_xCheck k Yc)
  have hchooseXCheck_sol : ∀ (k : ℕ) (Yc : Finset Y),
      IsSipApproxSol X f g 0 (Yc : Set Y) (δBar k) (chooseXCheck k Yc) :=
    fun k Yc ↦ Classical.choose_spec (hex_xCheck k Yc)
  have hex_aux : ∀ (k : ℕ) (x : E), x ∈ X → ∀ i : I,
      ∃ y, IsAuxApproxMax g Set.univ i x (δUnder k i) y := fun k x hx i ↦
    exists_isAuxApproxMax_of_isCompact i x isCompact_univ univ_nonempty
      (hsc.to_isSipContinuousOn.continuousOn_g_right hx i) (hparam.deltaUnder_nonneg k i)
  let chooseYCheck : ℕ → Finset Y → I → Y := fun k Yc i ↦
    Classical.choose (hex_aux k (chooseXCheck k Yc)
      (sipFeasibleSet_subset (hchooseXCheck_sol k Yc).mem) i)
  have hchooseYCheck_aux : ∀ (k : ℕ) (Yc : Finset Y) (i : I),
      IsAuxApproxMax g Set.univ i (chooseXCheck k Yc) (δUnder k i) (chooseYCheck k Yc i) :=
    fun k Yc i ↦ Classical.choose_spec (hex_aux k (chooseXCheck k Yc)
      (sipFeasibleSet_subset (hchooseXCheck_sol k Yc).mem) i)
  have hex_iCheck : ∀ (k : ℕ) (Yc : Finset Y), ∃ i ∈ (Finset.univ : Finset I),
      ∀ j ∈ (Finset.univ : Finset I),
        g j (chooseXCheck k Yc) (chooseYCheck k Yc j) ≤
          g i (chooseXCheck k Yc) (chooseYCheck k Yc i) :=
    fun k Yc ↦ Finset.exists_max_image Finset.univ
      (fun i ↦ g i (chooseXCheck k Yc) (chooseYCheck k Yc i)) hIne
  let chooseICheck : ℕ → Finset Y → I := fun k Yc ↦ Classical.choose (hex_iCheck k Yc)
  let chooseXHat : ℕ → ℝ → Finset Y → E := fun k ε Yh ↦
    if hne : (sipFeasibleSet X g ε (Yh : Set Y)).Nonempty then
      Classical.choose (exists_isSipApproxSol_of_isCompact hsc.isCompact hne hsc.continuousOn_f
        (fun i y _ ↦ hsc.to_isSipContinuousOn.continuousOn_g_left i y) (hparam.deltaBar_nonneg k))
    else x₀
  have hchooseXHat_sol : ∀ (k : ℕ) (ε : ℝ) (Yh : Finset Y),
      (sipFeasibleSet X g ε (Yh : Set Y)).Nonempty →
      IsSipApproxSol X f g ε (Yh : Set Y) (δBar k) (chooseXHat k ε Yh) := fun k ε Yh hne ↦ by
    dsimp only [chooseXHat]; split_ifs
    exact Classical.choose_spec (exists_isSipApproxSol_of_isCompact hsc.isCompact hne
      hsc.continuousOn_f (fun i y _ ↦ hsc.to_isSipContinuousOn.continuousOn_g_left i y)
      (hparam.deltaBar_nonneg k))
  have hchooseXHat_mem : ∀ (k : ℕ) (ε : ℝ) (Yh : Finset Y), chooseXHat k ε Yh ∈ X :=
    fun k ε Yh ↦ by
      by_cases hne : (sipFeasibleSet X g ε (Yh : Set Y)).Nonempty
      · exact sipFeasibleSet_subset (hchooseXHat_sol k ε Yh hne).mem
      · dsimp only [chooseXHat]; split_ifs; exact hx₀_X
  let chooseYHat : ℕ → ℝ → Finset Y → I → Y := fun k ε Yh i ↦
    Classical.choose (hex_aux k (chooseXHat k ε Yh) (hchooseXHat_mem k ε Yh) i)
  have hex_iHat : ∀ (k : ℕ) (ε : ℝ) (Yh : Finset Y), ∃ i ∈ (Finset.univ : Finset I),
      ∀ j ∈ (Finset.univ : Finset I),
        g j (chooseXHat k ε Yh) (chooseYHat k ε Yh j) ≤
          g i (chooseXHat k ε Yh) (chooseYHat k ε Yh i) :=
    fun k ε Yh ↦ Finset.exists_max_image Finset.univ
      (fun i ↦ g i (chooseXHat k ε Yh) (chooseYHat k ε Yh i)) hIne
  let chooseIHat : ℕ → ℝ → Finset Y → I := fun k ε Yh ↦ Classical.choose (hex_iHat k ε Yh)
  exact ⟨chooseXCheck, chooseYCheck, chooseICheck, chooseXHat, chooseYHat, chooseIHat,
    fun k Yc ↦ ⟨hchooseXCheck_sol k Yc, hchooseYCheck_aux k Yc,
      fun j ↦ (Classical.choose_spec (hex_iCheck k Yc)).2 j (Finset.mem_univ j)⟩,
    fun k ε Yh ↦ ⟨hchooseXHat_sol k ε Yh,
      fun i ↦ Classical.choose_spec (hex_aux k (chooseXHat k ε Yh) (hchooseXHat_mem k ε Yh) i),
      fun j ↦ (Classical.choose_spec (hex_iHat k ε Yh)).2 j (Finset.mem_univ j)⟩⟩

/-- **Existence and non-vacuity of terminating simultaneous algorithm traces.** For arbitrary
initial finite discretizations `YCheck₀ YHat₀ : Finset Y` and any data satisfying the hypotheses of
`Papers.arxiv_2105_08417.simultAlgo_terminates_approxSol`, there exists a finite terminating
simultaneous
algorithm trace whose terminal iterate `xHat kStar` is a `δ`-approximate solution of the nominal
semi-infinite optimization problem. -/
theorem exists_isSimultAlgoTrace {E Y I : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace Y]
    {X : Set E} {f : E → ℝ} {g : I → E → Y → ℝ}
    {ρ : WithTop ℝ≥0} {r ε₀ δ : ℝ} {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ}
    (YCheck₀ YHat₀ : Finset Y)
    (hsc : IsSipStrictlyConvex X f g) (hparam : IsCoreParamValid δBar δUnder ρ)
    (hstrict : (sipStrictFeasibleSet X g Set.univ).Nonempty)
    (hδ : 0 < δ) (hε₀ : 0 < ε₀) (hr : 1 < r) (hδBar : (⨆ k : ℕ, δBar k) < δ / 2) :
    ∃ (xCheck xHat : ℕ → E) (yCheck yHat : ℕ → I → Y) (iCheck iHat : ℕ → I)
      (εSeq : ℕ → ℝ) (YCheck YHat : ℕ → Finset Y) (kStar : ℕ),
      IsSimultAlgoTrace X f g ρ r ε₀ (δ / 2) δBar δUnder YCheck₀ YHat₀
        xCheck xHat yCheck yHat iCheck iHat εSeq YCheck YHat (kStar : ℕ∞) ∧
        IsSipApproxSol X f g 0 Set.univ δ (xHat kStar) := by
  classical
  obtain ⟨chooseXCheck, chooseYCheck, chooseICheck, chooseXHat, chooseYHat, chooseIHat,
    hCheck, hHat⟩ := exists_simultAlgo_oracles hsc hparam hstrict
  let nextState : ℕ → ℝ × Finset Y × Finset Y → ℝ × Finset Y × Finset Y := fun k st ↦
    let ε := st.1
    let Yc := st.2.1
    let Yh := st.2.2
    let xc := chooseXCheck k Yc
    let yc := chooseYCheck k Yc
    let ic := chooseICheck k Yc
    let xh := chooseXHat k ε Yh
    let yh := chooseYHat k ε Yh
    let ih := chooseIHat k ε Yh
    if (sipFeasibleSet X g ε (Yh : Set Y)).Nonempty then
      if f xc + δ / 2 < f xh then
        (ε / r, (let _ := Classical.decEq Y; coreRetainSet g 0 ρ xc Yc ∪ {yc ic}), Yh)
      else if ∃ i, -(δUnder k i) < g i xh (yh i) then
        (ε, Yc, (let _ := Classical.decEq Y; coreRetainSet g ε ρ xh Yh ∪ {yh ih}))
      else (ε, Yc, Yh)
    else (ε / r, Yc, Yh)
  let state : ℕ → ℝ × Finset Y × Finset Y := Nat.rec (ε₀, YCheck₀, YHat₀) nextState
  let εSeq : ℕ → ℝ := fun k ↦ (state k).1
  let YCheck : ℕ → Finset Y := fun k ↦ (state k).2.1
  let YHat : ℕ → Finset Y := fun k ↦ (state k).2.2
  let xCheck : ℕ → E := fun k ↦ chooseXCheck k (YCheck k)
  let yCheck : ℕ → I → Y := fun k ↦ chooseYCheck k (YCheck k)
  let iCheck : ℕ → I := fun k ↦ chooseICheck k (YCheck k)
  let xHat : ℕ → E := fun k ↦ chooseXHat k (εSeq k) (YHat k)
  let yHat : ℕ → I → Y := fun k ↦ chooseYHat k (εSeq k) (YHat k)
  let iHat : ℕ → I := fun k ↦ chooseIHat k (εSeq k) (YHat k)
  let terminatesAt : ℕ → Prop := fun k ↦
    (sipFeasibleSet X g (εSeq k) (YHat k : Set Y)).Nonempty ∧
      f (xHat k) ≤ f (xCheck k) + δ / 2 ∧ ∀ i, g i (xHat k) (yHat k i) ≤ -(δUnder k i)
  have htrace_of : ∀ kEnd : ℕ∞,
      (∀ k : ℕ, (k : ℕ∞) < kEnd → ¬ terminatesAt k) →
      (∀ k : ℕ, (k : ℕ∞) = kEnd → terminatesAt k) →
      IsSimultAlgoTrace X f g ρ r ε₀ (δ / 2) δBar δUnder YCheck₀ YHat₀
        xCheck xHat yCheck yHat iCheck iHat εSeq YCheck YHat kEnd := by
    intro kEnd hnot_term hterm
    refine ⟨rfl, rfl, rfl, fun k _ ↦ ⟨(hCheck k (YCheck k)).1,
      (hCheck k (YCheck k)).2.1, (hCheck k (YCheck k)).2.2, ?_, ?_⟩⟩
    · intro hk_lt
      have hnt := hnot_term k hk_lt
      have hsucc : state (k + 1) = nextState k (state k) := rfl
      by_cases hne : (sipFeasibleSet X g (εSeq k) (YHat k : Set Y)).Nonempty
      · have hne' : (sipFeasibleSet X g (state k).1 ↑(state k).2.2).Nonempty := hne
        by_cases hgap : f (xCheck k) + δ / 2 < f (xHat k)
        · have hgap' : f (chooseXCheck k (state k).2.1) + δ / 2 <
              f (chooseXHat k (state k).1 (state k).2.2) := hgap
          have hnext_eq : state (k + 1) =
              (εSeq k / r,
                (let _ := Classical.decEq Y;
                  coreRetainSet g 0 ρ (xCheck k) (YCheck k) ∪ {yCheck k (iCheck k)}),
                YHat k) := by
            rw [hsucc]; dsimp only [nextState]; simp only [hne', hgap', ↓reduceIte]; rfl
          refine Or.inr (Or.inl ⟨hne, (hHat k (εSeq k) (YHat k)).1 hne,
            (hHat k (εSeq k) (YHat k)).2.1, (hHat k (εSeq k) (YHat k)).2.2, hgap, ?_, ?_, ?_⟩)
          · change (state (k + 1)).1 = _; rw [hnext_eq]
          · change (state (k + 1)).2.2 = _; rw [hnext_eq]
          · change (state (k + 1)).2.1 = _; rw [hnext_eq]
        · have hvio : ∃ i, -(δUnder k i) < g i (xHat k) (yHat k i) := by
            by_contra hno_v; push Not at hno_v
            exact hnt ⟨hne, not_lt.mp hgap, hno_v⟩
          have hgap' : ¬ f (chooseXCheck k (state k).2.1) + δ / 2 <
              f (chooseXHat k (state k).1 (state k).2.2) := hgap
          have hvio' : ∃ i, -(δUnder k i) <
              g i (chooseXHat k (state k).1 (state k).2.2)
                (chooseYHat k (state k).1 (state k).2.2 i) := hvio
          have hnext_eq : state (k + 1) =
              (εSeq k, YCheck k,
                (let _ := Classical.decEq Y;
                  coreRetainSet g (εSeq k) ρ (xHat k) (YHat k) ∪ {yHat k (iHat k)})) := by
            rw [hsucc]; dsimp only [nextState]; simp only [hne', hgap', hvio', ↓reduceIte]; rfl
          refine Or.inr (Or.inr ⟨hne, (hHat k (εSeq k) (YHat k)).1 hne,
            (hHat k (εSeq k) (YHat k)).2.1, (hHat k (εSeq k) (YHat k)).2.2, not_lt.mp hgap, hvio,
            ?_, ?_, ?_⟩)
          · change (state (k + 1)).1 = _; rw [hnext_eq]
          · change (state (k + 1)).2.1 = _; rw [hnext_eq]
          · change (state (k + 1)).2.2 = _; rw [hnext_eq]
      · have hne' : ¬ (sipFeasibleSet X g (state k).1 ↑(state k).2.2).Nonempty := hne
        have hnext_eq : state (k + 1) = (εSeq k / r, YCheck k, YHat k) := by
          rw [hsucc]; dsimp only [nextState]; simp only [hne', ↓reduceIte]; rfl
        refine Or.inl ⟨Set.not_nonempty_iff_eq_empty.mp hne, ?_, ?_, ?_⟩
        · change (state (k + 1)).1 = _; rw [hnext_eq]
        · change (state (k + 1)).2.1 = _; rw [hnext_eq]
        · change (state (k + 1)).2.2 = _; rw [hnext_eq]
    · intro hk_eq
      obtain ⟨hne, hf_le, hsign⟩ := hterm k hk_eq
      exact ⟨hne, (hHat k (εSeq k) (YHat k)).1 hne, (hHat k (εSeq k) (YHat k)).2.1,
        (hHat k (εSeq k) (YHat k)).2.2, hf_le, hsign⟩
  have hex_term : ∃ k : ℕ, terminatesAt k := by
    by_contra hnever; push Not at hnever
    have htop : IsSimultAlgoTrace X f g ρ r ε₀ (δ / 2) δBar δUnder YCheck₀ YHat₀
        xCheck xHat yCheck yHat iCheck iHat εSeq YCheck YHat ⊤ :=
      htrace_of ⊤ (fun k _ ↦ hnever k) (fun k hk ↦ (ENat.natCast_ne_top k hk).elim)
    obtain ⟨kStar, hkStar_top, _⟩ :=
      simultAlgo_terminates_approxSol hsc hparam hstrict hδ hε₀ hr hδBar htop
    exact ENat.top_ne_natCast kStar hkStar_top
  let kStar : ℕ := Nat.find hex_term
  have htrace_fin : IsSimultAlgoTrace X f g ρ r ε₀ (δ / 2) δBar δUnder YCheck₀ YHat₀
      xCheck xHat yCheck yHat iCheck iHat εSeq YCheck YHat (kStar : ℕ∞) :=
    htrace_of (kStar : ℕ∞)
      (fun k hk ↦ Nat.find_min hex_term (Nat.cast_lt.mp hk))
      (fun k hk ↦ by obtain rfl := Nat.cast_injective hk; exact Nat.find_spec hex_term)
  obtain ⟨kOut, hkOut_eq, happrox⟩ :=
    simultAlgo_terminates_approxSol hsc hparam hstrict hδ hε₀ hr hδBar htrace_fin
  obtain rfl : kStar = kOut := Nat.cast_injective hkOut_eq
  exact ⟨xCheck, xHat, yCheck, yHat, iCheck, iHat, εSeq, YCheck, YHat, kStar,
    htrace_fin, happrox⟩

/-- Concrete non-vacuity witness for `Papers.arxiv_2105_08417.exists_isSimultAlgoTrace` and
`Papers.arxiv_2105_08417.simultAlgo_terminates_approxSol` on `X = [0, 2]`, `Y = [0, 1]`,
`f x = x ^ 2`, and `g i x y = if i = 0 then y - x else -y - x`, producing a terminating
simultaneous algorithm trace and a `1 / 4`-approximate SIP solution. -/
theorem exists_isSimultAlgoTrace_witness :
    let Ycarrier := ↥(Set.Icc (0 : ℝ) 1)
    let X : Set ℝ := Set.Icc (0 : ℝ) 2
    let f : ℝ → ℝ := fun x ↦ x ^ 2
    let g : Fin 2 → ℝ → Ycarrier → ℝ :=
      fun i x y ↦ if i = 0 then (y : ℝ) - x else -(y : ℝ) - x
    let ρ : WithTop ℝ≥0 := ((1 : ℝ≥0) : WithTop ℝ≥0)
    let δBar : ℕ → ℝ := fun _ ↦ 0
    let δUnder : ℕ → Fin 2 → ℝ := fun k _ ↦ (1 / 2 : ℝ) ^ (k + 1)
    ∃ (xCheck xHat : ℕ → ℝ) (yCheck yHat : ℕ → Fin 2 → Ycarrier) (iCheck iHat : ℕ → Fin 2)
      (εSeq : ℕ → ℝ) (YCheck YHat : ℕ → Finset Ycarrier) (kStar : ℕ),
      IsSimultAlgoTrace X f g ρ 2 1 (1 / 8) δBar δUnder ∅ ∅
        xCheck xHat yCheck yHat iCheck iHat εSeq YCheck YHat (kStar : ℕ∞) ∧
        IsSipApproxSol X f g 0 Set.univ (1 / 4) (xHat kStar) := by
  intro Ycarrier X f g ρ δBar δUnder
  have hsc : IsSipStrictlyConvex X f g := by
    have : CompactSpace Ycarrier := isCompact_iff_compactSpace.mp isCompact_Icc
    have : Nonempty Ycarrier := ⟨⟨0, le_rfl, zero_le_one⟩⟩
    refine ⟨⟨0, by norm_num, by norm_num⟩, isCompact_Icc, convex_Icc 0 2, inferInstance,
      inferInstance, inferInstance, inferInstance, (continuous_pow 2).continuousOn, ?_, ?_, ?_⟩
    · refine ⟨convex_Icc 0 2, fun x₁ _ x₂ _ hne a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul, f]
      have hpos : 0 < a * b * (x₁ - x₂) ^ 2 :=
        mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
      have hid : a * x₁ ^ 2 + b * x₂ ^ 2 - (a * x₁ + b * x₂) ^ 2 = a * b * (x₁ - x₂) ^ 2 := by
        calc a * x₁ ^ 2 + b * x₂ ^ 2 - (a * x₁ + b * x₂) ^ 2
            = a * (1 - a) * x₁ ^ 2 + b * (1 - b) * x₂ ^ 2 - 2 * a * b * x₁ * x₂ := by ring
          _ = a * b * x₁ ^ 2 + b * a * x₂ ^ 2 - 2 * a * b * x₁ * x₂ := by
              rw [show 1 - a = b by linarith, show 1 - b = a by linarith]
          _ = a * b * (x₁ - x₂) ^ 2 := by ring
      linarith
    · intro i
      by_cases hi : i = 0
      · simp only [g, hi, ↓reduceIte]
        exact ((continuous_subtype_val.comp continuous_snd).sub continuous_fst).continuousOn
      · simp only [g, hi, ↓reduceIte]
        exact (((continuous_subtype_val.comp continuous_snd).neg).sub continuous_fst).continuousOn
    · intro i z
      refine ⟨convex_Icc 0 2, fun x₁ _ x₂ _ a b _ _ hab ↦ ?_⟩
      have hz_eq : (z : ℝ) = a * (z : ℝ) + b * (z : ℝ) := by
        rw [← add_mul, hab, one_mul]
      by_cases hi : i = 0
      · simp only [smul_eq_mul, g, hi, ↓reduceIte]
        linarith
      · simp only [smul_eq_mul, g, hi, ↓reduceIte]
        linarith
  have hparam : IsCoreParamValid δBar δUnder ρ := by
    refine ⟨fun _ ↦ le_rfl, fun _ _ ↦ by dsimp [δUnder]; positivity, fun _ ↦ ?_,
      Or.inl ⟨0, fun _ _ ↦ rfl⟩⟩
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  have hstrict : (sipStrictFeasibleSet X g Set.univ).Nonempty := by
    refine ⟨3 / 2, mem_sipStrictFeasibleSet_iff.mpr ⟨⟨by norm_num, by norm_num⟩, fun z _ i ↦ ?_⟩⟩
    dsimp [g]
    split_ifs <;> linarith [z.2.1, z.2.2]
  have hδBar : (⨆ k : ℕ, δBar k) < (1 / 4 : ℝ) / 2 := by
    have hsup : (⨆ k : ℕ, δBar k) = 0 := ciSup_const
    linarith
  have hres := exists_isSimultAlgoTrace (∅ : Finset Ycarrier) (∅ : Finset Ycarrier)
    hsc hparam hstrict (by norm_num : (0 : ℝ) < 1 / 4) one_pos one_lt_two hδBar
  simpa only [show (1 / 4 : ℝ) / 2 = 1 / 8 by norm_num] using hres

end SimultaneousTermination

end Papers.arxiv_2105_08417
